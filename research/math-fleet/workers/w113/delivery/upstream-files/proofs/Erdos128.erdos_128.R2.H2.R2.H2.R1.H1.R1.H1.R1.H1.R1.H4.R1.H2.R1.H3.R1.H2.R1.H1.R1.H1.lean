import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
def t6271 := AffineClosure.negative t5987 l5987
def l6271 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t6272 := AffineClosure.positive t6271 l6271
def l6272 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,1]
def t6273 := AffineClosure.positive t6272 l6272
def l6273 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t6274 := AffineClosure.positive t6273 l6273
def l6274 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t6275 := AffineClosure.positive t6274 l6274
def l6275 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t6276 := AffineClosure.positive t6275 l6275
def l6276 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t6277 := AffineClosure.positive t6276 l6276
def l6277 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,1]
def t6278 := AffineClosure.positive t6277 l6277
def l6278 : Linear 13 := ![1,-1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t6279 := AffineClosure.positive t6278 l6278
def l6279 : Linear 13 := ![-1,1,-1,-1,1,-1,1,-1,1,-1,1,1,1]
def t6280 := AffineClosure.positive t6279 l6279
def l6280 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6281 := AffineClosure.positive t6280 l6280
def l6281 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t6282 := AffineClosure.positive t6281 l6281
def t6283 := AffineClosure.negative t6281 l6281
def t6284 := AffineClosure.negative t6280 l6280
def t6285 := AffineClosure.negative t6279 l6279
def l6285 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t6286 := AffineClosure.positive t6285 l6285
def t6287 := AffineClosure.negative t6285 l6285
def l6287 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t6288 := AffineClosure.positive t6287 l6287
def t6289 := AffineClosure.negative t6287 l6287
def t6290 := AffineClosure.negative t6278 l6278
def l6290 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t6291 := AffineClosure.positive t6290 l6290
def l6291 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6292 := AffineClosure.positive t6291 l6291
def t6293 := AffineClosure.negative t6291 l6291
def t6294 := AffineClosure.negative t6290 l6290
def l6294 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t6295 := AffineClosure.positive t6294 l6294
def l6295 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t6296 := AffineClosure.positive t6295 l6295
def t6297 := AffineClosure.negative t6295 l6295
def t6298 := AffineClosure.negative t6294 l6294
def t6299 := AffineClosure.negative t6277 l6277
def l6299 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t6300 := AffineClosure.positive t6299 l6299
def l6300 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6301 := AffineClosure.positive t6300 l6300
def l6301 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t6302 := AffineClosure.positive t6301 l6301
def t6303 := AffineClosure.negative t6301 l6301
def t6304 := AffineClosure.negative t6300 l6300
def l6304 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t6305 := AffineClosure.positive t6304 l6304
def t6306 := AffineClosure.negative t6304 l6304
def t6307 := AffineClosure.negative t6299 l6299
def l6307 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t6308 := AffineClosure.positive t6307 l6307
def t6309 := AffineClosure.negative t6307 l6307
def l6309 : Linear 13 := ![1,-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1]
def t6310 := AffineClosure.positive t6309 l6309
def t6311 := AffineClosure.negative t6309 l6309
def l6311 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t6312 := AffineClosure.positive t6311 l6311
def t6313 := AffineClosure.negative t6311 l6311
def t6314 := AffineClosure.negative t6276 l6276
def l6314 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t6315 := AffineClosure.positive t6314 l6314
def l6315 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,1]
def t6316 := AffineClosure.positive t6315 l6315
def l6316 : Linear 13 := ![1,1,1,-1,-1,1,-1,1,-1,-1,-1,-1,1]
def t6317 := AffineClosure.positive t6316 l6316
def l6317 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t6318 := AffineClosure.positive t6317 l6317
def t6319 := AffineClosure.negative t6317 l6317
def t6320 := AffineClosure.negative t6316 l6316
def t6321 := AffineClosure.negative t6315 l6315
def l6321 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t6322 := AffineClosure.positive t6321 l6321
def t6323 := AffineClosure.negative t6321 l6321
def l6323 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t6324 := AffineClosure.positive t6323 l6323
def t6325 := AffineClosure.negative t6323 l6323
def t6326 := AffineClosure.negative t6314 l6314
def l6326 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t6327 := AffineClosure.positive t6326 l6326
def l6327 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t6328 := AffineClosure.positive t6327 l6327
def l6328 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6329 := AffineClosure.positive t6328 l6328
def t6330 := AffineClosure.negative t6328 l6328
def t6331 := AffineClosure.negative t6327 l6327
def l6331 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,1,-1,1]
def t6332 := AffineClosure.positive t6331 l6331
def l6332 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,1]
def t6333 := AffineClosure.positive t6332 l6332
def l6333 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t6334 := AffineClosure.positive t6333 l6333
def t6335 := AffineClosure.negative t6333 l6333
def t6336 := AffineClosure.negative t6332 l6332
def t6337 := AffineClosure.negative t6331 l6331
def l6337 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t6338 := AffineClosure.positive t6337 l6337
def l6338 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t6339 := AffineClosure.positive t6338 l6338
def l6339 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,1]
def t6340 := AffineClosure.positive t6339 l6339
def t6341 := AffineClosure.negative t6339 l6339
def t6342 := AffineClosure.negative t6338 l6338
def t6343 := AffineClosure.negative t6337 l6337
def t6344 := AffineClosure.negative t6326 l6326
def l6344 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t6345 := AffineClosure.positive t6344 l6344
def t6346 := AffineClosure.negative t6344 l6344
def t6347 := AffineClosure.negative t6275 l6275
def l6347 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t6348 := AffineClosure.positive t6347 l6347
def t6349 := AffineClosure.negative t6347 l6347
def l6349 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,-1,1,1]
def t6350 := AffineClosure.positive t6349 l6349
def l6350 : Linear 13 := ![-1,-1,1,1,-1,1,1,-1,1,-1,-1,1,-1]
def t6351 := AffineClosure.positive t6350 l6350
def l6351 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t6352 := AffineClosure.positive t6351 l6351
def l6352 : Linear 13 := ![1,1,1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t6353 := AffineClosure.positive t6352 l6352
def t6354 := AffineClosure.negative t6352 l6352
def t6355 := AffineClosure.negative t6351 l6351
def t6356 := AffineClosure.negative t6350 l6350
def l6356 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,1,1,1,-1]
def t6357 := AffineClosure.positive t6356 l6356
def l6357 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6358 := AffineClosure.positive t6357 l6357
def l6358 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,-1,1,1]
def t6359 := AffineClosure.positive t6358 l6358
def t6360 := AffineClosure.negative t6358 l6358
def t6361 := AffineClosure.negative t6357 l6357
def t6362 := AffineClosure.negative t6356 l6356
def l6362 : Linear 13 := ![1,1,-1,1,-1,-1,1,-1,-1,1,-1,1,1]
def t6363 := AffineClosure.positive t6362 l6362
def l6363 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t6364 := AffineClosure.positive t6363 l6363
def t6365 := AffineClosure.negative t6363 l6363
def t6366 := AffineClosure.negative t6362 l6362
def l6366 : Linear 13 := ![-1,-1,-1,1,1,1,1,1,-1,1,-1,-1,1]
def t6367 := AffineClosure.positive t6366 l6366
def l6367 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t6368 := AffineClosure.positive t6367 l6367
def t6369 := AffineClosure.negative t6367 l6367
def t6370 := AffineClosure.negative t6366 l6366
def t6371 := AffineClosure.negative t6349 l6349
def l6371 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6372 := AffineClosure.positive t6371 l6371
def l6372 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t6373 := AffineClosure.positive t6372 l6372
def t6374 := AffineClosure.negative t6372 l6372
def l6374 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t6375 := AffineClosure.positive t6374 l6374
def t6376 := AffineClosure.negative t6374 l6374
def t6377 := AffineClosure.negative t6371 l6371
def l6377 : Linear 13 := ![-1,-1,-1,1,1,1,1,1,-1,1,-1,-1,1]
def t6378 := AffineClosure.positive t6377 l6377
def l6378 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t6379 := AffineClosure.positive t6378 l6378
def t6380 := AffineClosure.negative t6378 l6378
def t6381 := AffineClosure.negative t6377 l6377
def t6382 := AffineClosure.negative t6274 l6274
def l6382 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,1]
def t6383 := AffineClosure.positive t6382 l6382
def l6383 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t6384 := AffineClosure.positive t6383 l6383
def l6384 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t6385 := AffineClosure.positive t6384 l6384
def t6386 := AffineClosure.negative t6384 l6384
def l6386 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t6387 := AffineClosure.positive t6386 l6386
def t6388 := AffineClosure.negative t6386 l6386
def l6388 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,1,1,1,-1]
def t6389 := AffineClosure.positive t6388 l6388
def l6389 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6390 := AffineClosure.positive t6389 l6389
def t6391 := AffineClosure.negative t6389 l6389
def t6392 := AffineClosure.negative t6388 l6388
def t6393 := AffineClosure.negative t6383 l6383
def t6394 := AffineClosure.negative t6382 l6382
def l6394 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6395 := AffineClosure.positive t6394 l6394
def l6395 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t6396 := AffineClosure.positive t6395 l6395
def t6397 := AffineClosure.negative t6395 l6395
def t6398 := AffineClosure.negative t6394 l6394
end W113Vega13.C00

namespace W113Vega13.C00.N6282
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6282
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6282.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x2eaff5cd22f33624af7df66,0x110101020001,[.raw 2 0x35ddffd 12 0x13b02013501330130020108]⟩,⟨2,0x2660419697070ba1379f430,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d02013a020104]⟩,⟨2,0xb43af492883299103ddfaee,0x110101021100,[.raw 2 0x35ddf5f 8 0x13a02012e022204]⟩,⟨2,0x9cef9d7d82ba125b28758f8,0x110101010002,[.raw 2 0x35dddff 8 0x13b020134020104]⟩,⟨2,0x16aeb6e6649b782a5440750,0x110101020011,[.raw 2 0x35ddff5 25 0x53b0539053314240a230221061d0219191101350133013006]⟩,⟨2,0x269ac352b906698b54a129a,0x1001010101112,[.raw 2 0x1f77757 8 0x134020104013b02]⟩,⟨2,0x3ffccd06d3a664649c8bd2c,0x110101001112,[.raw 2 0x35ddf57 8 0x138020104012d02]⟩,⟨2,0x58290885f107760e3d32310,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x14d1f245a9cba2c0bf29caa,0x1200100111100,[.raw 2 0x1fdf55f 29 0x1438283719350534053319321e2f2d2b01273224061a060e5a19012c02]⟩,⟨2,0x39bb61f1ad7cae112209fc0,0x100100121100,[.raw 2 0x37df75f 10 0x12b020132012e012c06]⟩,⟨2,0x4af9fbcb3e9ed0477a7f488,0x110020001111,[.raw 2 0x35fff55 12 0x1330201350130012c022408]⟩,⟨2,0x4f428bde787cd2c9b22a374,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020138020104]⟩,⟨2,0x4224ef40880a315cd7f3668,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13501330130022408012c02]⟩,⟨2,0x17ba52c7e2e3f8c4be57a6,0x110101001211,[.raw 2 0x35ddf75 8 0x138020104013502]⟩,⟨2,0x9f3a949265801b24c1b9b44,0x1001010121100,[.raw 2 0x1f7775f 25 0x1350133013006053b0539053314240a230221061d02191911]⟩,⟨2,0x89b1a0ba740ee4a9801d9c,0x110101001201,[.raw 2 0x35ddf7d 8 0x138020135020104]⟩,⟨2,0x26ed38c26175189fca231a,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x156491af70d5ddb23bd64ee,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013302]⟩,⟨2,0x56888f4cbd3977d52eebc8,0x1201100111000,[.raw 2 0x1f5f57f 8 0x137020904013102]⟩,⟨2,0x135f95282e2a2392cf851d4,0x110010020111,[.raw 2 0x35f7fd5 25 0x53b053914351e3305320531052b0a24061d04191915013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6282.length) := [(0x102ce9db0a93d9eb758622,13,39),(0x18158453e3d49eab1188e758,13,55),(0x1dbcd6d628669a97c03ed24,14,22),(0x23cfb93f2e58c818ab5e87c,14,29),(0x87ce6c546f7d68c97d046c,14,39),(0x200d85a4415c60324d2365c,14,47),(0x22edcbc7c1d67632e8978ce0,14,51),(0x485c4da554ed2c426a6eca,15,39),(0x7ba07719ce8fc4aaf570aba,15,55),(0xbfc1095fd1da4c6aedac18,16,22),(0x2dc5a9b6ee843893f007fc,18,20),(0xd423ada245ea3ecf0a26e0e,18,51),(0x5f2fd0103f78f93e00a4cfe,18,57),(0x859071f95345a834c527760,19,35),(0x153afdf30a87b5bbedb5fcc,19,53),(0x288cb755c05f848c3ad4ae4,20,25),(0x4387f7c0d8e854d57518d8c,20,30),(0x6b346a90f2a5d4be3b142d8,20,32),(0x20516002740604e40b7dd6,20,38),(0x244d4dd842762f6b23bbbc,20,39),(0x14d7f3bc8de2468b8153d6,20,40),(0x91a99641efb0df0b22577e,20,54),(0xbcda1db3153ea1f840f297c,20,55),(0x93e0aba3a70cb9e707d58c,21,39),(0x66928089f5bb9f3776f7150,22,47),(0x112c2c0ae1bbf1b6cd0c413a,22,51),(0x53102598af1c5827a5fb22c,25,25),(0x15abb6e21c33278b8168ca94,25,45),(0x21533d5934c4e05f9482428,25,55),(0xae80ca96e9f0db92cdc85a8,26,43),(0x708c4f34d43e445eb7bdefa,26,51),(0x814bfa09bf197ad2cbd3ec4,26,53),(0x220c942dc89dd0dd84948d36,26,55),(0x8d96f3fc4b74b025f31a42,27,39),(0x23d59b6781d2b034afcfdd4,29,29),(0xf5e761b360b7384f62f6ae,29,39),(0x2a671bbb038a83d8f28de4,29,42),(0x92ea95f79d66f5c06c17e30,29,57),(0x1e2b512cc8e2252f982d8cc8,29,59),(0xe5fddb171e74e4f9632bec,30,43),(0x4e37d6def4217eda53b07e,30,52),(0x2e44be55b9600dc7336c3f6,30,55),(0xf1cc4b5bb46dc703a1764be,31,51),(0x2966a7742fba5c231712c4,32,42),(0x30e3d76ae76501784c23e92,32,43),(0xb23d4d41a92a3f96c27f068,32,55),(0x62dfb4f5e4123174d0d2f3c,32,56),(0x15641800b98aa419f5a276e,33,39),(0x1294a63e0224279acfecb718,33,55),(0x3b86545ee5c1ad6f943b966,33,57),(0x4f5c69706a35a5a2a7baabc,36,38),(0xb8afe0c695e0a7deac636,38,39),(0x4e9da9e31f86dd665f5ffb,38,48),(0x41be9875d0f92a9d4470bcc,38,52),(0x80995b80e695143160f411,38,55),(0x1a1af513710c388e3007047,38,56),(0xad07a2480651bf80dfc87a,39,50),(0x4fdb7876b84a9cd55bcb5f3,39,53),(0xb781c1de995bd02e757704,39,57),(0x253cd895816064de071d695,40,44),(0x27b71b37b58ad655408074,40,55),(0x4e4a8e9585289b19138bed9,41,48),(0x86bc2a6aec80d29120ba03,42,49),(0x109bf4ea5c72b893e1b052b,42,51),(0x2fe67a7a70a2d3e147e8b,42,58),(0x1cbb7ed21ca461cfd2778443,43,43),(0x1357b543c93caceedab70b5d,47,47),(0x45406ff283cbda6a96381725,50,56),(0x12febaf844f30bb142d47dc,52,53),(0x1d14acc94d6b55678e73cdc7,56,57),(0x5e82964a64269fd5b359487,57,57)]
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
theorem conclusion : AffineWireTree.Solves t6282 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6282

namespace W113Vega13.C00.N6283
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6283
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6283.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xd451a393be3f670ece1e92,0x2110101010001,[.raw 2 0x35dddfd 10 0x1390138012d06013b02]⟩,⟨2,0x129d21acab4036e29726a6,0x110121010001,[.raw 2 0x35dddfd 12 0x13a012d012c022408013b02]⟩,⟨2,0x70e668318ce703d2d20858,0x110101021100,[.raw 2 0x35ddf5f 23 0x13a020a3b053905330f2d0a240a22041d021a04191913]⟩,⟨2,0x77cf21d21f7348a1643298,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13501330130022408012c02]⟩,⟨2,0x69877b67d24297a74dfd5a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x838106b6511098bff22ee,0x110020001111,[.raw 2 0x35fff55 12 0x1330201350130012c022408]⟩,⟨2,0x6801fa77e94e423120c092,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d02013a020104]⟩,⟨2,0xa8b43e8dc948c5028562a6,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020138020104]⟩,⟨2,0x5ed382ce8ff34259804538,0x1001010201110,[.raw 2 0x1f77f57 31 0x13b0219397d3801c82d192c022a0129022803c22403902346205a1d02de17]⟩,⟨2,0x1cc971345e64b9ef7a58f8,0x110101001112,[.raw 2 0x35ddf57 8 0x138020104012d02]⟩,⟨2,0x29bf732d482b196796bdec,0x100100121100,[.raw 2 0x37df75f 10 0x12b020132012e012c06]⟩,⟨2,0x49f287b089c189b9890032,0x110121001110,[.raw 2 0x35ddf57 12 0x13b013a012c022408012d02]⟩,⟨2,0x6c7b818108016033de95f4,0x1200100111100,[.raw 2 0x1fdf55f 27 0x53b0538143705350a32052f142b1424021a0211060e2817012c02]⟩,⟨2,0x3a25712d99760e20742ca0,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6283.length) := [(0xf97b3cf555c58788fd83e2,13,55),(0x1c25a5d505c333d18e2670,14,22),(0x1789f9114301fc9113a042e,14,51),(0x11e23cfe35fa2a633f57446,14,56),(0x29185218f9552fbbfbaea6,15,55),(0x1c793bc4747f097a2403c7e,15,56),(0x4caa4acbda112147274aa,16,56),(0x7c96fedf398c7ba1f7e340,17,29),(0xcd14e91c67247038a66550,18,50),(0x14c47d072894569e041eaf6,18,57),(0x78086e521c38c5724a6cb2,21,57),(0x2f97a5e9a6f53e3448d9d2,22,46),(0x9828a2f482d4e85f130cc0,22,50),(0x7e87c222c9d8d3ea9797de,22,51),(0x627ba16090398d22644836,22,53),(0x5e2ee325cf531dee01d4e2,22,54),(0x3238b1e74c923d54e1b94,22,56),(0x16fce4f221b97e2ffe84b8,22,57),(0x5c466c69882f8809d5c5c0,22,58),(0x2b25942b8f2e3501c5b5b20,24,34),(0x55860dfa40f1544476d14,24,35),(0x115ada4b43cacdeca613b40,24,55),(0xd5fa9522d0e908ccdf23e4,24,59),(0xf231da67705c26421395c,25,29),(0x1e750d822b2fc369f33965e,25,45),(0xdff8d1e8f49df84ded78a0,25,53),(0x2973b521b4901d21dfed4a0,26,55),(0x80c00633bdd37b061f5bfc,29,29),(0x10740e291ea5cff8997b764,29,31),(0x8c8767c1d10136f5b6b1d8,29,32),(0x1862d7396ff770370e9fc6,29,38),(0xb8e23f9e1e1dfc479fcc,29,40),(0x2282602f919205a742598,29,42),(0x11f5339472f866a2804d9e,29,54),(0x2385b45551fc3dcbdd0a4a,29,56),(0x2a298a8fda22a2d572a190,29,57),(0x21b11e8017a0d0e306b81f8,30,36),(0xa37ff5c31f36a8bf8f9090,31,56),(0x1d0dd927989fed3bd52140,32,32),(0xa561addc929aa7ea88ecc,32,36),(0x1fa9365fbb3e3fff518348,32,37),(0x94b0e056cfc1f3ef6ffea,32,42),(0x11ad74f2ffd7e42790d67dc,32,45),(0xc8964d435b9a70f4fbc390,32,48),(0xb27c73bd28a617516a5bfc,32,50),(0x240db89517f5312cd45e75e,32,55),(0xfa602430e710731471c47c,33,36),(0xe7f4ed3a248325ba253492,33,55),(0xf7ef465312b73d19547d50,33,56),(0x1ce2b75099ccdfd563fc7ac,34,53),(0x24c6f97f11032c56e44990,35,38),(0x941b76b9a89205a7947970,36,38),(0x14e6201bb4f2f0674f1196,36,41),(0x73c04058d2c9d96c502ee,38,55),(0x50b4a7e8547ae5a1a81475,38,56),(0x268147a9c85836c3351dd6,39,44),(0x99232b50a8c0a5560252e,39,49),(0x1930bc8244cc83ed23738b,39,50),(0x5244fc3c2e3b7d542ec588,39,53),(0x3873b5ca50a2a4e8ded459,40,44),(0x36ec2f1276d5f067791248,40,45),(0x1f3b0d96fff8ec3e66e7e4,40,48),(0x114df832fe81519df97790,40,56),(0xcf5dfe79da2b10bf71095,40,57),(0x118927180c7f999593bb21,40,58),(0x6232464bedb0b9b91460d,42,49),(0x23240dd61b0d7b69572343,42,58),(0x3fa666b495e9876e5f2690,46,47),(0x24b6ede05f004af888f7a6,46,54),(0x164350d5be72ad9a14f7c30,47,47),(0x11f0ebca2fd29070970d0e0,51,52),(0x129b59b23cc22c8aeacf954,51,54),(0xdaedb4c1fe5b488535c426,53,55),(0x4edcca515bf844b23db598,53,59),(0xb8ed9e659ebc4d1a5756d,54,54),(0x7363045060af5ab9ba0c76,54,57),(0x22a02b932b3a91161c3b2cc,57,57),(0x602880f17b194f6bc85cfe,59,59)]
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
theorem conclusion : AffineWireTree.Solves t6283 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6283

namespace W113Vega13.C00.N6284
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6284
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6284.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x16038d1e6e760f20343cc,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020138020104]⟩,⟨2,0x80a05bd9fd347cea9a48,0x1211011000011,[.raw 2 0x1d75ff5 35 0x2de3a03a93932380196367d337d2e03a92c112808270a1f3c1601e60e09fb19012b02]⟩,⟨2,0x10e2295c9d3000b17ff60,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013a02]⟩,⟨2,0x7c444d5739809505c0b2,0x1001010110200,[.raw 2 0x1f775ff 8 0x135020138020104]⟩,⟨2,0x51bbb48560dff1e0a2d0,0x1001020110100,[.raw 2 0x1f7f5df 12 0x1350201330130012c022408]⟩,⟨2,0xa5814a10ea5ada617776,0x110101011102,[.raw 2 0x35ddd5f 17 0xa38052d042102200218020d0f0d013a02]⟩,⟨2,0x407bff615eb4ec0d1746,0x1001020111100,[.raw 2 0x1f7f55f 12 0x1350133013006012c022404]⟩,⟨2,0x194a710192b947313b2,0x200100111100,[.raw 2 0x3fdf55f 35 0x12b0202de3a03a93932380196367d337d2e03a92c112808270a1f3c1601e60e09fb19]⟩,⟨2,0x63f50b4801900bafad54,0x1210010000111,[.raw 2 0x1df7fd5 18 0x13a01390138013501330a0130012c012b06]⟩,⟨2,0x8817b5652ed7bc0dc668,0x1200100111100,[.raw 2 0x1fdf55f 29 0x1438283719350534053319321e2f2d2b01273224061a060e5a19012c02]⟩,⟨2,0x129c850fb54ce419a9a22,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13501330130022408012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6284.length) := [(0x11d4904c0a223e2333f7c,13,48),(0x92ed940d40357afe31c2,13,54),(0x2fb496c79f7e898b6ef6c,13,58),(0x61787319de0e9aef2af2,14,50),(0x31c3d313eaf1cd01227e,14,51),(0x1d364ea319ecaba696dbe,14,56),(0x13c07c4d905b49392d01c,15,55),(0x11ae6a898c8396b140888,15,56),(0x1a3b85b38cb30bb44310,17,55),(0x1ed9ed15b07a6f1e2b58,18,50),(0x181615b0efa75a0da0a8,20,24),(0x13e4d1abaffa1bfe77ee0,20,26),(0x17b419cb8ef0a32f4df3c,20,31),(0x2bbba4d5b65779dada2,20,39),(0x136c6724c1f9d974c1f92,20,51),(0x17256523282e0c33ebd2,21,50),(0x6da5d73a4df623aa1748,21,55),(0x2ef0d9080035e01c6c9c,22,24),(0x2c95e60129555630324c,22,50),(0xbf1440a42067e4243d1a,22,53),(0x7c80b91559c8be5d2df0,22,54),(0x8d87cc29d0b36e67f7ac,24,29),(0x32725d4df2e340734e,24,43),(0x24bda8d2bbcde40e5f940,24,48),(0x2b6046be5242b90b89370,24,55),(0x2d9af51512d9c397a4b72,24,56),(0x2e06c5d1047b73500a7d0,24,58),(0x813b989e55979827ab22,25,48),(0xe00f3d0478b1052ecd9e,25,50),(0x14f9d863d0d56081063f6,25,55),(0x2d588d5682277d08cffb0,25,58),(0x1e989c51e4d401442ed8,26,48),(0x92be73e44b8380baaa2e,26,50),(0x51ca1f013d37e6261578a,26,55),(0xd68b4e2acf7be0c5e2fa,26,58),(0x6a2a63682ccb6061e19a,27,56),(0x3f75afe0e6097ab61890,29,30),(0x7a015359b9ec39b3e054,29,32),(0x1fe96f27db084a25cfab0,29,43),(0x5fcf8a5469d6ab1b599e2,29,48),(0x20a10050133df88c2ee7c,29,51),(0x24174fb17786f41b72854,31,56),(0x13d9215fdf9aebf46090,32,32),(0x15c0d4a545f16136ae,32,39),(0x10371b8ca0a870b4ab4c,32,40),(0x24942a49e0863c9c96ed0,32,48),(0x33d2dc0a2108cea951e76,32,55),(0x24a334d5b0465e5bfbee6,33,55),(0xa27d187fc8a7bc773294,33,56),(0x84bd4b218f74b1787c06,33,57),(0x3c53faf1da9d2b7c20b6,35,38),(0x12f9ac44ffaee678dd8,35,40),(0x1c50996def61f53a7234,36,39),(0x19277ba4a23fdeaa4ba,38,39),(0x20962df01d880189bfd6,38,48),(0xdf01eddff8cb20bcdd4,38,50),(0x12d7916d0f1cf6fc5ed,38,56),(0x23298b2dd1a67d6d362a,38,58),(0xd88ff033b6b4484bf3,39,39),(0x1f7a94111a7ad05cdf97,39,44),(0x1e6060a5b45b65fd3e1a,39,50),(0x356c4485daa60129d8dd,39,51),(0x77036d63c4d6c6cc4144,39,53),(0x46f1256a762624dba8f7,39,56),(0x2ebb69f452115d994f40,39,57),(0x18657af9488350e38560,40,50),(0x1341fda4635943fc7569,40,51),(0x25c6cc9a05061c408a33,41,48),(0x5177a510eb312e4178e,42,55),(0x647d47c24dd1019748884,44,44),(0x26a3bd61591a045e80520,46,54),(0x14dd6f2066b1ebce37448,49,56),(0x51cc727cd879f4cf942d6,51,54),(0x2e552830ef35ee0d2f41b,51,56),(0x1fc0d7081e864ffe941e4,51,57),(0x1a2ea3657ea306311f63,53,54),(0x1645fe042976416db043a,53,58),(0x1ab982f61b10737a0a675,54,54),(0x31323291120c6410edbed,54,57),(0x11f799d498d4b0ff3eddd,56,57),(0x228b7803171bdb65c95e4,57,57)]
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
theorem conclusion : AffineWireTree.Solves t6284 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6284

namespace W113Vega13.C00.N6286
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6286
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6286.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x251283d,0x1001010112000,[.raw 2 0x1f775ff 8 0x13a020138020104]⟩,⟨2,0x14d55c99,0x1001020111000,[.raw 2 0x1f7f57f 21 0x13a0219352331012a012946240a21141f0e1b7811]⟩,⟨2,0x600354b,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x157c33c7,0x100100121100,[.raw 2 0x37df75f 10 0x12b020132012e012c06]⟩,⟨2,0x5986ef5,0x1100101010012,[.raw 2 0x17dddf7 12 0x12f02240401390132012c06]⟩,⟨2,0x35f6d23,0x1101001010012,[.raw 2 0x177ddf7 12 0x12f0201390132012c022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6286.length) := [(0x6ed91,0,0),(0xddc8b,0,1),(0xdd26b,0,2),(0xddcd5,0,3),(0xdd681,0,4),(0xdd8f7,0,5),(0xddacc,0,6),(0xdd9c3,0,7),(0xdd617,0,8),(0xdd4cd,0,9),(0xdd8b0,0,10),(0xdd500,0,11),(0xdd7b6,0,12),(0x6eef7,1,1),(0xdd18b,1,2),(0xdde4b,1,3),(0xdd740,1,4),(0xdd960,1,5),(0xdddab,1,6),(0xdda58,1,7),(0xdd432,1,8),(0xdd381,1,9),(0xddac6,1,10),(0xdd208,1,11),(0xdd755,1,12),(0x2cdb8c9,1,39),(0x1683b07b,1,48),(0x5d5a2ca4,1,56),(0x6ee42,2,2),(0xdd1e9,2,3),(0xdd67d,2,4),(0xdd409,2,5),(0xdd48b,2,6),(0xdd755,2,7),(0xdd9fd,2,8),(0xddceb,2,9),(0xdd55d,2,10),(0xddc29,2,11),(0xdd928,2,12),(0x7bdb5e92,2,57),(0x6ef34,3,3),(0xdd7eb,3,4),(0xdd9ae,3,5),(0xddda1,3,6),(0xdd99e,3,7),(0xdd379,3,8),(0xdd327,3,9),(0xddb69,3,10),(0xdd1d3,3,11),(0xdd6ff,3,12),(0x6ea42,4,4),(0xdd451,4,5),(0xdda4b,4,6),(0xddadb,4,7),(0xdd74b,4,8),(0xdda63,4,9),(0xdd82d,4,10),(0xdd827,4,11),(0xdd9e0,4,12),(0x6ea4d,5,5),(0xddc33,5,6),(0xddbec,5,7),(0xdd6f6,5,8),(0xdd874,5,9),(0xdd89e,5,10),(0xdd625,5,11),(0xdd9d5,5,12),(0x6ed5d,6,6),(0xdd623,6,7),(0xdd3a6,6,8),(0xdd296,6,9),(0xdda7e,6,10),(0xdd3a2,6,11),(0xdd468,6,12),(0x6ea39,7,7),(0xdd69c,7,8),(0xdd376,7,9),(0xdd7dc,7,10),(0xdd627,7,11),(0xdd485,7,12),(0x6edc5,8,8),(0xdd8ea,8,9),(0xdd4b2,8,10),(0xdda7f,8,11),(0xdd7d5,8,12),(0x6ec6d,9,9),(0xdd623,9,10),(0xdda6b,9,11),(0xdd607,9,12),(0x6ecb6,10,10),(0xdd617,10,11),(0xdd6c3,10,12),(0x246a5bbb,10,58),(0x6ed0a,11,11),(0xdd88e,11,12),(0x6eade,12,12),(0x22f52c7e,12,29),(0x13ea65aa,13,56),(0xb39865e,16,57),(0xc442bd6,17,57),(0x1303dad5,20,25),(0xe5dd4d5,20,36),(0xe0232d,20,39),(0x45b32f4,20,43),(0xf060d7f,20,44),(0x7d2b9f6,20,47),(0x200b95fc,20,49),(0x85811b7,20,53),(0x1b35cd46,20,55),(0x4fe68a7,20,57),(0x148ad52f,21,29),(0x11bd9e1e,21,48),(0x1ba7ff9f,21,57),(0x4b7805,22,22),(0x102ddd0f,22,36),(0xdbadf34,22,46),(0x243921db,22,50),(0x7111395,22,58),(0x9f44e99,24,48),(0x44d854c,24,55),(0x19120276,25,48),(0x814be95,25,56),(0x1873c115,25,58),(0x2cd08c3,28,56),(0xc744945,29,29),(0x2baecbf9,29,36),(0x6267ce6,29,37),(0x14f7de,29,40),(0x10f08e9a,29,46),(0x14141137,29,48),(0x28973bd,29,49),(0x14c857a0,29,50),(0x67cee56,29,56),(0x448baa85,29,58),(0xda3d14e,30,56),(0xb272301,32,48),(0x1e5d136,32,55),(0x72c26f7,32,57),(0x1225f93,33,48),(0x2d766dfb,33,55),(0xa4f13807,35,46),(0x160934b7,35,51),(0x33c6aaf6,35,58),(0x41564f6,36,39),(0x51b98576,36,48),(0x5588d39e,36,56),(0x685391ff,36,57),(0x37668df5,36,58),(0x516e19f,39,50),(0x1567707,40,58),(0x48a09,41,56),(0x3953a6a1,43,48),(0x3ac8f586,43,56),(0xc2f3da8,43,57),(0x9b420c4d,46,55),(0xee50ade,47,50),(0xe22d068,47,57),(0x454a49c0,48,49),(0x2a44deb4,48,50),(0x193c36dd,48,53),(0x332a05c0,50,50),(0x7f9f9ee8,50,55),(0x3679fcea,50,57),(0x2ef044c9,50,58),(0xee8a11d,53,55),(0x1edec841,54,58),(0x581944,55,56),(0x142d1a18,55,58),(0x3a37aa5,56,57),(0x428767e2,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x4c8f1,![14,-18,-2,11,21,-12,7,-9,-40,4,32,-5,21]),(0x12f689d,![0,0,3,-1,4,4,-4,-4,1,-2,2,-2,-3]),(0xaf5a3,![38,19,-40,20,-15,-1,14,24,9,-20,0,-20,15]),(0x4c8ff,![24,39,-28,40,5,14,38,9,-29,-24,26,-35,-7]),(0x8dc53,![0,4,23,-2,36,37,-26,-40,-8,-23,3,-4,-29]),(0xf8f21,![32,5,-16,5,2,-2,24,16,-8,-13,25,-40,15])]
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
theorem conclusion : AffineWireTree.Solves t6286 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6286

namespace W113Vega13.C00.N6288
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6288
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6288.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xf8c4146131f082537b6ea2e8,0x110101010002,[.raw 2 0x35dddff 8 0x13b020134020104]⟩,⟨2,0xa8103c3f9ca8aecc7f6b8cca,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2a0646ceb4381c4c9d2acc3a,0x100100121100,[.raw 2 0x37df75f 10 0x12b020132012e012c06]⟩,⟨2,0x366754335c104ca5c65f8724,0x1200100111100,[.raw 2 0x1fdf55f 29 0xf3a19383737283505330a320f2f0f2b012714240421081a4b19012c02]⟩,⟨2,0x8bfe24c4601f7cba68de28ac,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020138020104]⟩,⟨2,0x4167ea02b3eb06044b201afe,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13501330130022408012c02]⟩,⟨2,0x474461444aec049e663fe1e0,0x1001010111200,[.raw 2 0x1f7757f 10 0x1350133013006013a02]⟩,⟨2,0x589c4916d30fd808ed1f5e2c,0x110101001112,[.raw 2 0x35ddf57 8 0x138020104012d02]⟩,⟨2,0x32492df10f9d926f43ea95b6,0x110101020011,[.raw 2 0x35ddff5 12 0x13b02010401350133013006]⟩,⟨2,0x7907179a4c83c49151c8b78,0x110101021011,[.raw 2 0x35ddf75 12 0x13b01330130020108013502]⟩,⟨2,0x216c2e85c9e74177788c1814,0x1001010121110,[.raw 2 0x1f77757 12 0x13501330130020108013b02]⟩,⟨2,0x59d753bcc6ef42bc4352628e,0x1001010121100,[.raw 2 0x1f7775f 12 0x1350133013006013b020104]⟩,⟨2,0x1ab07e6392b599d8bc6bfc78,0x110101001201,[.raw 2 0x35ddf7d 8 0x138020135020104]⟩,⟨2,0x16583f55cd28792b38382234,0x210010001111,[.raw 2 0x3df7f55 30 0x13302643b193941374b353c303c2f232b022a0527101d1019021101a519]⟩,⟨2,0x63fcd9d4010242cbd455858,0x110020001111,[.raw 2 0x35fff55 12 0x1330201350130012c022408]⟩,⟨2,0x3f79e1cc6037e2b92b3fa6bc,0x110010020111,[.raw 2 0x35f7fd5 12 0x13b01350133020108013002]⟩,⟨2,0x4f56e2ccf7df54bcbc55867e,0x1001011020011,[.raw 2 0x1f75ff5 35 0x12e02193b19393237323501af330196327d2b0127042601fa225020461d0a1403db1b]⟩,⟨2,0x2fbc9c192d8543d7f1b9ea4,0x1001010110210,[.raw 2 0x1f775f7 8 0x135020104013802]⟩,⟨2,0x2df3f2db20d1505355e98fc4,0x110100121100,[.raw 2 0x35df75f 35 0x193b19393237323501af330196327d2b0127042601fa225020461d0a1403db1b012e02]⟩,⟨2,0x8a10e08433049ea60fa4cd70,0x1101001010012,[.raw 2 0x177ddf7 12 0x12f0201390132012c022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6288.length) := [(0x98f6d4753231721a01143794,13,54),(0x33af864b6be4665f60b55bf0,13,55),(0x6596f3c5024f97e851c03e8c,14,20),(0x2e88f5b1134360653864996da,14,51),(0xdd49405543eb8e5e9e3281c,15,22),(0x3bc2b848e19521b1bac26f10,15,55),(0xb0fac803200a401100ae5da6,16,50),(0x11b70e0b545c2530719326600,18,46),(0xb4f233999ac8a1ac44e7dd70,18,50),(0x6a0f3467a4e6be1281244bc,20,21),(0x795ce56c38d528b4bdbbca8,20,32),(0x38d116ae767a957c024e7f4,20,38),(0x7f6dfd3a683052d16ac33dc,20,40),(0x3a1f09eab945978e808335e,20,54),(0x6625927eb48c57c002122c88,20,56),(0x3d5f5e0c6cb23ac478a68cac,22,22),(0x49544ad602899256041c9d2,22,38),(0x58f04e847a2d2e5c99a9691e,22,51),(0x1a13dfbc6930e3cb70edb31c,23,29),(0x852b556a9e8da7bd435a89e,23,44),(0x11a82de0743a4fb0cc8c99276,23,51),(0x5620ce68871d539271c883a,24,47),(0x68eacb478333635115ce18b4,25,25),(0x69334cea3c9de2e6c4a3ac0,25,28),(0x61f9baaec6639b572f287ab0,25,29),(0x84bd262259fea0ff62160a4,25,43),(0x176b44dbdabf0feebaad495fe,25,57),(0x50f819ede7b5bdfe4238288,26,26),(0x2d6638d0209c5d0b5d1b54d28,26,35),(0x1f387f14dddee18f1d2d59dd6,26,55),(0x601f0de145e9e15d421fe22,26,57),(0x27915eb4c091ff226a5be468,29,39),(0x50ed8edc0cf97ac767b523e6,29,48),(0x25b2085c263ce6be4a14c2d1a,29,59),(0x745b104810bf6728d486360,30,30),(0x88b8db8e73d03addde3e132c,30,57),(0x2b2450a0d5514539919c16d0,31,31),(0x18b5e750945660b4393b783c,31,39),(0xde2412b17dff3b803c669752,31,51),(0x27784556e0c1afc4e71a190,32,39),(0x5a5652a608f66ed3f87cec0,32,42),(0x105a018bf14267197e250ab3c,32,48),(0x78d5e066ad788d2d78e30276,32,50),(0x26cb98fee1ebeabeb0bedbb1c,32,55),(0x1ffbf76e360d511f53347ab0e,32,57),(0x24ed3fc1f59c4445ce045056c,32,58),(0x4ca4377fd9bb5eed5ba50fe,33,39),(0xcf6964b465f6ab1de04d170c,33,55),(0x12313e72dc7796a3405ccb060,33,56),(0x5b95bef85766f4e1f566f48,35,42),(0x3945bb85e8abed94a25f2d68,36,38),(0x1433583c87bf6592b2e5eb10,36,39),(0x855dd7b800710a1a002fc7a,36,41),(0x33229fadd50d2b589b121237,38,48),(0x28d214187e85b45553580b3c,38,55),(0x477a7ac31c8267ff06d85ead,38,57),(0x15f82292f79c3b1ca1ebc0f,39,39),(0x20230cee84a6048c87b5e01a,39,46),(0x2dd1a1a4e83faa3ddbd0821c,39,49),(0x1d976f7af58c4999bdb32592,39,50),(0x428228f34407fcb399ec6d3e,39,53),(0x3f6c3e6c98c0be7a6d4feec,39,59),(0x27f73655d663f0a44661a4ac,40,59),(0x1e98783a5c37acad122743b8,41,48),(0x246eb4a9d0123020a1e5496,42,44),(0x6e8370ec5e8e09d10d4606d,42,49),(0x12420162b22b83c7019ad6d4,42,50),(0x1ba5da5306a3f20005793cf,42,51),(0x18d4b9d76a3310bf84cb72f1,42,53),(0x24705e468c246251c3d50d39,50,50),(0xb7ddbb7c34e06fb0c3979787,53,57),(0x33c17d7d6e98e75f973b0c42,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t6288 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6288

namespace W113Vega13.C00.N6289
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6289
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6289.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x10bee1d0deeef8806102b0,0x1200100111100,[.raw 2 0x1fdf55f 29 0x53b053a053819370a3505320a2b0a240221021a0211040e2319012c02]⟩,⟨2,0x21d8ac8d28555e5816644,0x1001010111002,[.raw 2 0x1f7757f 10 0x1330130012d06013a02]⟩,⟨2,0x16042435e0d3618ed8774c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x13a9f5d107a9bfa837dfdc,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13501330130022408012c02]⟩,⟨2,0x2071df9807ad26f0b51244,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020138020104]⟩,⟨2,0x3446fb7d1053dd9310758e,0x1001010111200,[.raw 2 0x1f7757f 10 0x1350133013006013a02]⟩,⟨2,0x1ae4b64b63dd16dfb5c2c2,0x1001010201110,[.raw 2 0x1f77f57 23 0x13b02053805370a2d052c14240a230420041d02150f13]⟩,⟨2,0x16904e84d389460bd2560e,0x100100121100,[.raw 2 0x37df75f 10 0x12b020132012e012c06]⟩,⟨2,0x2056e221a1a627456ddf1a,0x110101210001,[.raw 2 0x35dddfd 23 0x53805370a2d052c14240a230420041d02150f13013b02]⟩,⟨2,0x1c9d0ae25ff9a5b26d93ba,0x110101001112,[.raw 2 0x35ddf57 8 0x138020104012d02]⟩,⟨2,0x148cb2048de19f2a20bd0,0x1001011020011,[.raw 2 0x1f75ff5 29 0x12e02053905380f370f3514330a32052b14220e200a1d0414020f3719]⟩,⟨2,0xf217fa49913d990320968,0x110100121100,[.raw 2 0x35df75f 29 0x53905380f370f3514330a32052b14220e200a1d0414020f3719012e02]⟩,⟨2,0x7cc842828b58ce1dbd11c,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x25a6bc4ddd54aaf181cbe,0x1101001010012,[.raw 2 0x177ddf7 12 0x12f0201390132012c022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6289.length) := [(0x5a8e98a97b7d168dc4caee,13,54),(0xfc363964cb64e30d0b490,15,50),(0x56bd42e797be3d5c834cfc,15,56),(0x621952509186f71f609d0,16,50),(0x1b0156c24b8865ffd54a76,16,56),(0x578d53fa10c5370904295c,17,36),(0x1e820a9411d318ef2b8014,18,50),(0x179ceca585b838a4d06e82,19,50),(0x37cff40f3a825508778dc,20,39),(0x33f70d17a90bf22a1bc706,20,51),(0x479784ee28258057d6d40,21,29),(0x14ffdae174ea4b5ed1313c,21,36),(0x1a61099252383391be99c8,22,32),(0x69f77d6b55bde463fa6982,22,46),(0x5d3a12e692368140623cdc,22,50),(0x23d0441296fa7d8e01b1d8,22,53),(0x1f79712ecd696c54a50ea8,23,36),(0x414527eca2591be3b8e954,24,35),(0x36fa649c117ec4274fc0e,24,39),(0x4ca01ce23e5771acf848ba,24,48),(0x550cf058483ae8e8f87d8,24,55),(0x1ea653011dd5924cd505e4,24,57),(0x3b26224681efbb33808016,24,59),(0x308e9b1271ee487d9d91c,25,25),(0xa7557fe2b02809e4b3f80,25,29),(0x1fe3ffaa3718ca41304f40,25,45),(0x2da6644c5945c8e6e63340,25,46),(0xf6b2d9b1e88408124f2d8,25,48),(0x26f7ebe85321516173782c,26,36),(0x80ebcda48331c7b7a68d40,26,55),(0x158550482e6f42350191c,28,29),(0x153cfd3fa014e175f7e7f8,28,36),(0x1ca359b82468e96f30c66,28,50),(0x6cf7f8d1e19cbbc631fbc,29,29),(0x593d7c2905d0b06e1368e,29,38),(0x1bece4d98626f6b4d6db2,29,39),(0x8e5b6ed90062b1fa11dfa,29,45),(0x41b0fa20fdd71117d105c8,29,53),(0x33f090c3dff56848ee7948,30,36),(0x1012999dabe0f0d78d7bd4,31,36),(0x38323c82830581cef95eb4,31,56),(0x35df20bbc0f67899f337b0,32,36),(0x1bb1eab6fbfb2f4f63b4,32,42),(0x8117a7967d1d2b116f524a,32,45),(0x9d24131f4112971f1393b0,32,48),(0x28f9b391b0b9956270a764,32,50),(0x20f31d3ceabe35fef79842,32,56),(0x13861c63e8a3d13c75898e,32,57),(0x1dd2276c4e84b7cc5d90b4,32,58),(0xe749cf4d58094c353a666,33,50),(0x7940baf22301b9edd842d4,33,55),(0x103bb4b977f26e8e30688c0,34,53),(0xb2a60e02db50c280352f86,35,53),(0x5b675837bee2f101048ee,36,38),(0xe9ccb56db96185385bd12,36,39),(0x29b62997efbc4f774fc04,36,42),(0x24d605f548a8cb7b99a6,38,48),(0x11c930a62829b4bf51a645,38,55),(0x1041d4695e5334c380ad,39,39),(0x4fceca7a776fc0943232b,39,46),(0xb0ae35ff45b495c5ac5c8,39,49),(0x3b553c1fd2e88274bec73,39,51),(0x1397c3c4b30e6b67b6ef78,39,53),(0x12ea19d23a962b1a39d1cd,40,44),(0x4d417004f1d5aa94d32ed,40,45),(0x519e6c5da5ccc161822d6,40,48),(0x7942bfa743dd8f63f52fd,40,50),(0x37c63ac6fe9ea24285c9c,40,56),(0x42df9cb108bd5166332cd,41,48),(0x180082140103584d5adae,42,56),(0xc0fa45bde3bceb69fd652e,45,45),(0xaba3a155e0042bd52d6c2b,46,55),(0x1309e0c53fe78a3abe91777,49,56),(0x86a26ae4abac1744812357,50,55),(0x2878744247affb81cf925e,53,55),(0x662fb62a3d0e5aac91b7ac,53,57),(0x24dea5b439002015815fa8,54,55),(0x956100ab3a74a45afa0fc3,56,56)]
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
theorem conclusion : AffineWireTree.Solves t6289 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6289

namespace W113Vega13.C00.N6292
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6292
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6292.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x13618f02,0x110101021001,[.raw 2 0x35ddf7d 8 0x13a020135020104]⟩,⟨2,0x2777d56,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13501330130022408012c02]⟩,⟨2,0xc04703c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x20cb168,0x1001010120110,[.raw 2 0x1f777d7 8 0x135020104013a02]⟩,⟨2,0xfc4c91,0x1200100111100,[.raw 2 0x1fdf55f 29 0x233705361435143405331e321e2f372b01273c240421080e5f19012c02]⟩,⟨2,0x7a7b0c,0x1001010120100,[.raw 2 0x1f777df 8 0x13502013a020104]⟩,⟨2,0x25466d3,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0xc9d54a5,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x21deb96,0x1001010121010,[.raw 2 0x1f77777 14 0x138013301300601390132013106]⟩,⟨2,0x27c6887,0x201101010001,[.raw 2 0x3f5ddfd 27 0x139020f380a370a36193314320f3101271e2302190810020e3217]⟩,⟨2,0x2adc4d3,0x1001011020011,[.raw 2 0x1f75ff5 23 0x12e020539053705350a3305320a220620021d02141413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6292.length) := [(0x30a17,0,0),(0x61545,0,1),(0x61570,0,2),(0x6148b,0,3),(0x6158f,0,4),(0x617e4,0,5),(0x61710,0,6),(0x615b2,0,7),(0x6162c,0,8),(0x61812,0,9),(0x614ac,0,10),(0x61583,0,11),(0x61376,0,12),(0x30b04,1,1),(0x6144d,1,2),(0x6116a,1,3),(0x6170c,1,4),(0x6174b,1,5),(0x618d9,1,6),(0x6143d,1,7),(0x6125b,1,8),(0x61bf3,1,9),(0x611d7,1,10),(0x61684,1,11),(0x61583,1,12),(0x26d17017,1,53),(0x6641d47c,1,56),(0x30cbd,2,2),(0x61493,2,3),(0x61329,2,4),(0x6134a,2,5),(0x61be8,2,6),(0x611fe,2,7),(0x61bdf,2,8),(0x61441,2,9),(0x615b6,2,10),(0x616fb,2,11),(0x61556,2,12),(0x30ad7,3,3),(0x61468,3,4),(0x61403,3,5),(0x61af7,3,6),(0x6131d,3,7),(0x61a8a,3,8),(0x6164c,3,9),(0x619bd,3,10),(0x61760,3,11),(0x613fb,3,12),(0x438bff9,3,39),(0x9d169b35,3,50),(0x15f9f4a0,3,53),(0xf6c00431,3,55),(0x64a59403,3,56),(0x30c0f,4,4),(0x617c3,4,5),(0x6126b,4,6),(0x6181d,4,7),(0x611ef,4,8),(0x617a7,4,9),(0x612f1,4,10),(0x6147c,4,11),(0x616d9,4,12),(0x3097a,5,5),(0x615a6,5,6),(0x6153e,5,7),(0x61763,5,8),(0x61357,5,9),(0x615a0,5,10),(0x61451,5,11),(0x618fe,5,12),(0x306f6,6,6),(0x6196c,6,7),(0x61382,6,8),(0x60eec,6,9),(0x6170e,6,10),(0x6164f,6,11),(0x6157c,6,12),(0x309ce,7,7),(0x6146b,7,8),(0x61a6f,7,9),(0x614be,7,10),(0x6158d,7,11),(0x61702,7,12),(0x308c2,8,8),(0x615c0,8,9),(0x6155e,8,10),(0x619d1,8,11),(0x61541,8,12),(0x30773,9,9),(0x6170c,9,10),(0x61229,9,11),(0x617d3,9,12),(0x30d61,10,10),(0x617f7,10,11),(0x61440,10,12),(0x30a46,11,11),(0x615a5,11,12),(0x308af,12,12),(0x19f1e60,14,54),(0x809f2e4,20,35),(0x9dcc907,20,49),(0x14e9d3ee,24,36),(0x58fc72f,25,53),(0x13d31c30,29,32),(0x2d4e2f5f,29,36),(0x9778467,29,44),(0x2d8f56e,29,49),(0x1c8e3364,29,54),(0x3398859,29,55),(0x28b3e,29,58),(0x24123a93,31,56),(0x6b671bf8,32,36),(0x4073ec,32,39),(0x20c6b68e,32,52),(0x103a0595,32,57),(0x7b71a8,33,39),(0xab68e3f,33,55),(0x1f53b374,34,48),(0x5284fc05,35,43),(0xba65358,35,48),(0x85361f2e,35,50),(0xf30e3c4,35,52),(0x4ce788c1,35,53),(0x10d3e2b8,35,54),(0x2bcd92f,35,56),(0x6c32177c,35,57),(0x332b859,36,43),(0x241f001c,36,51),(0x3a463f80,36,53),(0xa8a33fde,36,56),(0x221ca66,39,43),(0xa54dd5,39,46),(0x11eb951,39,48),(0xd46f61,39,53),(0x27e7d1,39,54),(0x2f1ba34,39,56),(0x5a259,42,48),(0xa3c4b,42,54),(0x243c98b7,43,52),(0xbf050c3,43,55),(0x3b86c3e7,43,56),(0x3e1e5118,44,50),(0x315d74a6,44,54),(0x55a0710,45,48),(0x9249c44,45,54),(0x1a1b5368,47,52),(0x143698c8,47,53),(0x37114517,47,56),(0x4ae2251,47,57),(0x4890e4c1,48,50),(0x2aef69bd,48,53),(0x22496c62,48,55),(0x43270cb5,48,56),(0x2713d1a3,49,57),(0x5e13c522,50,55),(0xe3c0fb0,50,57),(0x29f48602,52,53),(0x5238bbc6,52,56),(0xe7e98ed,53,55),(0x789cb1f,53,57),(0x8b5b356,54,55),(0x52fa1625,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xb02b7,![10,21,34,-17,-9,19,7,-19,6,-3,-40,-1,-6]),(0x1ffae4a,![4,-2,0,-1,2,4,1,-4,-3,-1,3,-3,-1]),(0x9c2af,![9,18,16,37,-2,6,-40,9,-10,-31,1,-17,17]),(0x1f1368,![2,34,-40,-34,33,11,-23,24,-36,23,-28,-19,14]),(0x11965e,![6,-13,-34,25,-1,12,-11,-3,-6,4,40,-4,-5]),(0x1414b3,![26,-6,-3,2,1,-25,-5,-10,-28,1,-2,13,40]),(67778,![9,24,-12,-8,7,-27,-9,15,31,-40,16,-17,12]),(0x6527e,![2,12,18,9,-9,9,-40,26,-25,-15,-1,9,-11]),(0x61530,![3,-36,-10,10,40,27,-31,-12,16,-22,-39,-14,15])]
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
theorem conclusion : AffineWireTree.Solves t6292 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6292

namespace W113Vega13.C00.N6293
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6293
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6293.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x13f0f40ee837614ceeb86,0x1002100111100,[.raw 2 0x1fdf55f 14 0x13a01390133013201300a012c02]⟩,⟨2,0x127f76ee6c0c829213608,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x19e03c7079de253ed2db8,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13501330130022408012c02]⟩,⟨2,0x160cc0f8faee9de4878b4,0x1001010200110,[.raw 2 0x1f77fd7 23 0x13a02053605330532052c1e240a230220061c02191413]⟩,⟨2,0x87328bdf88347699cc96,0x1002010100110,[.raw 2 0x1ff77d7 14 0x13a020139013301320130012c0a]⟩,⟨2,0x10ba18b22afebd664841c,0x1001010100210,[.raw 2 0x1f777f7 27 0x13a020f3905360534053314320531052e052c02210420041f1917]⟩,⟨2,0x9bd7e432e2e0a2f3037c,0x1002010101110,[.raw 2 0x1ff7757 14 0x13a013301300601390132012c06]⟩,⟨2,0x2199b0d12b11601d25e80,0x110101011201,[.raw 2 0x35ddd7d 27 0xf3905360534053314320531052e052c02210420041f1917013a02]⟩,⟨2,0x52cd9b3c03f92f772af8,0x102101011001,[.raw 2 0x37ddd7d 14 0x1390133013006013a0132012c06]⟩,⟨2,0xb1b929bf3663d73a16d0,0x112101011001,[.raw 2 0x35ddd7d 14 0x139013301320130012c0a013a02]⟩,⟨2,0x11ec19f18014097840122,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x980532ea036090ae1038,0x110020001111,[.raw 2 0x35fff55 12 0x1330201350130012c022408]⟩,⟨2,0x1ddacf929fa1a5a2986e6,0x1001011020011,[.raw 2 0x1f75ff5 23 0x12e020539053705350a3305320a220620021d02141413]⟩,⟨2,0xc1e2d652116857cddfe0,0x1210010101110,[.raw 2 0x1df7757 27 0xf380a370a36193314320f3101271e2302190810020e3217013902]⟩,⟨2,0xc95bbbe2a33e2d6cdaae,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x95d4b9fcf7c65bed8e2,0x110010020111,[.raw 2 0x35f7fd5 14 0x13901380133013201310a013002]⟩,⟨2,0x3a5b3c45827a10545910,0x100100121100,[.raw 2 0x37df75f 10 0x12b020132012e012c06]⟩,⟨2,0x4cf6feab2897a3a728c,0x110100121100,[.raw 2 0x35df75f 23 0x539053705350a3305320a220620021d02141413012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6293.length) := [(0x59dc532bcaed3f9ab4cc,3,38),(0x3f3804658ac5a9bbd6d30,13,51),(0x40096aee002c1a26eeee4,13,54),(0x32c3bf884a37a1dbc4b34,14,51),(0x102c7b29fd1103fe2dbd0,15,36),(0x5454f39b6042e3dc848a,16,51),(0xebef75d6019f3bcb4ea0,16,54),(0x986a472acbb913299908,18,32),(0x1e4e4b3c9e8b51708c71e,18,50),(0x13e9ef3e216ab59319e42,19,54),(0x40f44ef34cdd6da93d8fc,20,48),(0x33b202306c4076a16a8ba,20,56),(0xa1b2158e37d543749094,21,32),(0x46bc33feffdb140b3450,21,49),(0x2ea72aeead1d97c866c78,21,50),(0x2c6a375183992a085ed8,22,38),(0x23d7fc915881effbf967e,22,45),(0x3d02f3dc74168f9cd3984,22,50),(0x1358eda4efd24b6511988,22,51),(0x36a75b09d87bba57e95a4,22,53),(0x954d34ce04e2425a29dc4,22,54),(0xe9e8606a353723ca5774,23,45),(0x7232a3a37c540d0540c4e,24,48),(0x91d53445f549387c2d12a,24,51),(0x97c5767160a8429535018,24,55),(0xf60a340bfb2b61de1ffc,25,45),(0x16086c8ca5339858526b2,25,46),(0x20aab6096585190daa4c4,25,50),(0x535f611df5c200708541c,25,57),(0x15f674f21ac0c32c8797e8,26,36),(0x25c1cb953757881194ed8,26,51),(0x28215b18da893ee5af6,28,40),(0xfca8642177a78cb01bd0,28,45),(0x21367a742b2cae969cb8,29,39),(0x2a16a7451f340784d37e,29,40),(0x273da698928c786a9354e,29,46),(0x281eb4eb4d07aa79d4666,29,48),(0x28ad67e43fda6e0944d0,29,54),(0xc4d57258b3ca21b6c970,29,55),(0x66459203020d966db4b32,30,50),(0x2a5bd392db9ec2a278de,31,45),(0x486f7d1272c98f82c5bee,31,46),(0x63cfdc7797d0cbc3de6a,31,56),(0x17827c2415d468fba8420,32,32),(0x75ee106b0876602d96960,32,36),(0xd60b0ecc1a9705f425e,32,42),(0xce77632b9f00632bb308,32,50),(0x482fe314c6cc798cf7842,32,52),(0x73c6d7fc42bf20624e4ce,32,54),(0x7bb88c4fc4dfcd11b3fea,32,57),(0xba3ff49690fdffed3e4fc,33,36),(0x91b9c4f6b846bea3278e,33,46),(0x41cfbb87095738a9352be,33,55),(0x11eecaff68a3c98815ae4,35,40),(0x8b066f4027347bc800d12,35,52),(0x1d58b55c10e394946f500,36,38),(0xa05659a11c5dd4748534,36,40),(0x28793442fb041660c894,36,41),(0x9a15aaad5b96f1cc07ef,38,48),(0x2d2639cb87b20e65e2cb,39,44),(0xaa4dc87cab4eefaec951,39,51),(0x61962ce5ce90619c4f08,39,58),(0x3f082f00070ef9a08162,40,44),(0x51d49888957c8f37d4c9,40,45),(0x3234e3452708e0e49ff9,40,51),(0x3cc279433364a7ed626e,42,49),(0x3281ba56ee980090b9ea6,46,46),(0xbe1c59b805115f97bf8a7,46,56),(0xa3219d0f76045f00cb1bf,47,54),(0x32a5cb5fee44745ae021d,48,56),(0xa202f7597d5bd4dfad344,50,55),(0xc1a498945c76ec01f0c3b,54,55),(0x974b3b097096d9bab5951,54,56),(0x184629668cc84f3da3a578,58,58)]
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
theorem conclusion : AffineWireTree.Solves t6293 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6293

namespace W113Vega13.C00.N6296
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6296
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6296.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x7624e91f3ab94b897143c,0x1001020111000,[.raw 2 0x1f7f57f 21 0x13a023c31012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x30a05b629be136d6fe4de,0x1001010121000,[.raw 2 0x1f7777f 27 0x13a02233514322331052f052b012a28241e21101d021904135f17]⟩,⟨2,0x13ea08f01d1bf78038390,0x1200100111100,[.raw 2 0x1fdf55f 29 0x53b05391437053505340532052f142b142402210411040e2819012c02]⟩,⟨2,0x391884a630de5f9193ffe,0x1012010000111,[.raw 2 0x1df7fd5 10 0x13b020130012c012b06]⟩,⟨2,0xfae316a848a085467592,0x2011010000111,[.raw 2 0x3d77fd5 8 0x13b020137020604]⟩,⟨2,0x356fc849b0ebee72a802,0x1001201111000,[.raw 2 0x1f7d57f 12 0x13002013b012c012b022408]⟩,⟨2,0xdea9558de3e69d9029a4,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x3a100892e41d547a8042,0x100100211100,[.raw 2 0x37dfd5f 14 0x12b02013b0130012c022402230a]⟩,⟨2,0x158d6707a4abb06538834,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x5f7c28bda7f84fbcdc5a,0x100100111200,[.raw 2 0x37df57f 8 0x12b02013b020604]⟩,⟨2,0x1ae33e227738e04a4298a,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13b0130012b06012c02]⟩,⟨2,0x292bb88b6cc3afdd0656c,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x11b0902813b937a7d5158,0x1210010000111,[.raw 2 0x1df7fd5 14 0x13b01370131060130012c012b06]⟩,⟨2,0x49ab94f13c7691b00b6d8,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013b02]⟩,⟨2,0x1673ee80095b18e7f1632,0x102101111000,[.raw 2 0x37dd57f 10 0x130012c012b06013b02]⟩,⟨2,0x3a8841446e67ad4104d0,0x110020001111,[.raw 2 0x35fff55 12 0x1330201350130012c022408]⟩,⟨2,0xa2bdd2bb36910ab79146,0x1001010120100,[.raw 2 0x1f777df 21 0x13502053905360f330a3014240220061d02190f11]⟩,⟨2,0x15c57a518b044ff055b88,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c31012a012946240a210a1f0e1b0a187811013a02]⟩,⟨2,0x2338e49364e331a9810,0x110101020111,[.raw 2 0x35ddfd5 27 0x233514322331052f052b012a28241e21101d021904135f17013a02]⟩,⟨2,0x3769b89176c98c85ce260,0x110101021011,[.raw 2 0x35ddf75 21 0x53905360f330a3014240220061d02190f11013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6296.length) := [(0xf60a855ac442f63d74d30,1,32),(0x365490c6ea4ce9d4dd252,14,47),(0x1983d37b39b89d03fdba,17,56),(0x7e5afdc457786e49aa348,18,36),(0x554e2c14731ca475a31e6,18,55),(0x5c588a8ff00501ee0dd04,20,35),(0x2f026a051f952f39f4cbe,20,43),(0x1816042ea04581db0250,21,51),(0x742c66b6b9e4676eb7638,22,29),(0x1316fc67dc0ae009a5f9c,22,35),(0x1191d7daf02c1ed3db3058,22,36),(0x1349aaad3159204cdf48f4,22,45),(0x15189dcf1fdfba097e4278,22,57),(0x31ca290926d4cd3fbce68,23,36),(0x25ff3907071be6e62d9d8,23,55),(0x336a2dbe1877817301be0,23,57),(0x921aac1e0f99998bf0e2,24,55),(0x263e76c773799579f5ca,24,56),(0x41397493076937fe9834,25,25),(0x266117b38eb6594c7a624,25,29),(0xef4f359cde6ec09d89208,25,36),(0x6cbd5f3ffc6f3ce4fb864,25,48),(0x9f10551b0856cb7bbd2b6,25,58),(0x205bcc64a9e8840fa2648,26,29),(0xcb9982a5605ef69829a3c,26,35),(0xbb9764f45f5d9b2f58bcc,26,55),(0x5dd6b746c3dbf39a59960,28,29),(0x177de2986ca09e23d8eee0,28,36),(0x9db0a6d589c084b24afa,28,56),(0xfc14762afb4b33369698,28,57),(0x446667ddec62a5953f564,28,58),(0x247f5f47d072c3d309428,29,29),(0x35fe5198141ce07bbef0,29,30),(0x20805d7ad667953035f6c,29,33),(0x14c01bb1b8241a44bafc0c,29,35),(0x205fa5c7e075beb5657fe,29,44),(0x115f33e81e4831442f464,31,35),(0x8fbae080b12d95ed41722,31,44),(0x1073c7b23e15c07ecc4f44,32,48),(0x506be2033e15f8678660,32,55),(0x209838bd25aa921afac3b6,33,55),(0x14c09a5eb9200109b46138,33,57),(0x492c5788ab23b4d1bd538,36,39),(0x1b63d4547e6d345e0d2c,38,55),(0x6e3a96f3c08e51e7bf6,39,39),(0x39d014d5ee79cba4eda,39,42),(0x16f4cffcf9e0fc240b13e,39,43),(0xd00c2f0b2150b6d379eb,39,47),(0x9ab32a6b91acdc6f00e1,39,53),(0x22227a3a2199bafea7144,39,59),(0xea71cdcea055e494ed2c,40,51),(0x416055a3bfba198655f0,40,55),(0x119e00e6e0de928bf8cef,41,48),(0x460be5b5f172acceee76,42,52),(0x5c6abbed7d3fa17688af,42,59),(0x3a8fa5a270320e922be67,43,50),(0x82388f12f176fac08e03c,43,53),(0x3a8cfcd6bf7d451242de0,43,58),(0x1b8af35866266cc77f02d,43,59),(0x53bc349ec6269110f8fdb,44,44),(0x89bf0bfd8180bc41987e0,45,58),(0x132b64f3963f4aea93a4a8,47,47),(0x6b7b66c052b2ab37bde7a,48,55),(0x829d92bb6f8f5c119d61d,48,56),(0x5b40f834afd753796aca8,50,51),(0x472483c983957f9aa27e7,50,52),(0x15872807cde72e38b4b7fb,51,57),(0xf8a626bffffcf6e743376,52,53),(0x4c8ccba5c726dd9ae29f9,52,57),(0x255fc52ab147d838610d90,55,58),(0x13100af7ee61de42dcacdf,58,58),(0x4b87cc02395eca2d45d0e,59,59)]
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
theorem conclusion : AffineWireTree.Solves t6296 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6296

namespace W113Vega13.C00.N6297
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6297
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6297.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x65549f91096496bf5f6596,0x1001010121000,[.raw 2 0x1f7777f 27 0x13a02233514322331052f052b012a28241e21101d021904135f17]⟩,⟨2,0x1b5165a740f7b1e64c4c5e8,0x1001020111000,[.raw 2 0x1f7f57f 21 0x13a023c31012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x7ed2ccdf0f03b809b2cdb4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x657e85b775dfe38ad2635c,0x1000120111100,[.raw 2 0x1fdf55f 21 0x5390536053505331e240220021906181411012c02]⟩,⟨2,0x237c64b8c92180fb74f35a,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x10fb9078ad4fd87c79fa01e,0x100101211000,[.raw 2 0x37ddd7f 29 0x13b02053814350f330a32052f052d012a14240a22081d101608154119]⟩,⟨2,0x1259ea3cc4d390bc501150,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013302]⟩,⟨2,0x62136c30669e7222ec4eae,0x1011010200111,[.raw 2 0x1d77fd5 29 0x53814350f330a32052f052d012a14240a22081d101608154119013b02]⟩,⟨2,0x35de9123438d1d5ccd6f4e,0x1010010201110,[.raw 2 0x1df7f57 29 0x139022d3b0f352d340531052f0a2d052b012a142404201a1d02193719]⟩,⟨2,0x969c354c7803c2a6e712c8,0x110101020111,[.raw 2 0x35ddfd5 27 0x233514322331052f052b012a28241e21101d021904135f17013a02]⟩,⟨2,0x3082a2107fc2230db8dbc,0x110020001111,[.raw 2 0x35fff55 12 0x1330201350130012c022408]⟩,⟨2,0x2ba74e988229002d5d3842,0x1001010120100,[.raw 2 0x1f777df 21 0x13502053b0a39053605330a240221061d02170f11]⟩,⟨2,0x88cc6bddafec7c44696aee,0x101101210001,[.raw 2 0x375ddfd 29 0x2d3b0f352d340531052f0a2d052b012a142404201a1d02193719013902]⟩,⟨2,0x7a749caa8da7609b369a46,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x2b104158a811d786e9e114,0x110101021011,[.raw 2 0x35ddf75 21 0x53b0a39053605330a240221061d02170f11013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6297.length) := [(0x8cf75f85d2be6d0eca1104,13,29),(0x3ae65ac5d7adc4d100fbb0,13,54),(0x2a5796db025459a04e3c8,14,29),(0x86a8ca499a42db0adbd7c,14,39),(0x58b19e831aa111feb35662,14,51),(0xd11080440bface9aa996d6,17,47),(0x97da9fb7e3d1808ce04e4e,17,55),(0x24df0a09a48056782c1388,18,59),(0x624548c53f38287c6333cc,19,29),(0x122242f97dbe9475418e394,20,50),(0x1175ccc103f5056f21020a0,20,53),(0x4afcdec7ae948ed6d0cdac,20,57),(0x164129b19c53d0ef2ba3f14,21,29),(0x18e04ed477001176708097c,22,29),(0x2c92a5cdc63b3de2c594a38,22,36),(0x3382adb075335e09f10ec02,22,45),(0x7beb8ecca7acabf44979bc,22,46),(0x6c526e1610bbd682254f6e,22,50),(0xcc142d85f87c46f6d7006e,22,51),(0x46e67672efe8f1e62f23374,22,57),(0xfd6963b023d2b59f82516,23,45),(0x37179cfca9ff64714f94,23,59),(0x2d8560d41cd4825df6ee87c,24,35),(0xb41b726e4783a0f00de758,24,55),(0xab55350875bc54335e72a0,25,48),(0x1a514121dce438fa27d928,25,52),(0x6a285c5a9e251a7566d4dc,25,55),(0x29ea61d873d50e6c4c0376,25,58),(0x5e97b281d48fc6e5de4910,25,59),(0x7a3646e8259851edc21f50,26,45),(0x13de0962b10e70fc0fd54b4,26,50),(0x11e3c7b505dbd3c178bcb36,26,55),(0x2fbf45090c7552853a9fb8,28,29),(0x7fb0d9b870f93429c62214,28,36),(0x161831b3e975da32d34fc,29,29),(0xb0d5a68db9e5e356fe67ec,29,32),(0x6bfd90e8416c302584c2ec,29,33),(0x1d2da7b50ddb20cd03fbe,29,42),(0x82ac76b97b9ac94db395ac,29,50),(0xa6c592e4da6c09385d8d26,31,44),(0x2efc5afcb16a2f3556115e,31,54),(0x16a9f97e449f6f70b8839a0,32,43),(0x1138b19a16f28e85a0b6a6e,32,48),(0x77c8bb471bf475ddddacb0,32,55),(0xec48645bbff7f701a06b8,33,35),(0x3d0f0f7941f6b0c2e6a4c6,33,47),(0x3465296656ccf4c730ba70,33,54),(0x5437fabee61513c07d15940,33,55),(0x3cf3b8ac28c2ad4792d081a,33,57),(0xe8bb041c70105ab71549fa,36,39),(0x7e31638713380ff67d12d8,36,40),(0x221ce92f8b8ac08f00e5,38,43),(0x14953ffab9801d3a9f743,38,55),(0x188c336618d2f185fe84e,39,39),(0x23fd2cc60eb4def154bd6e,39,49),(0x279a3c59e155ce9b91cf0f,39,53),(0x2bddf8c3630a2e9f99e2ce,40,54),(0x2351d2c256425e79adcf67,40,59),(0x1af430969614310ca428c0,41,48),(0x42a41f1f2555b73a8ecc3,41,52),(0x11719f6365901fda05897d,41,54),(0x35bd1ee9ebf4d7a9d43d15,42,43),(0x1fccf546e94e62b89c47d3,42,52),(0x63e37060ece5e2afef9261d,45,58),(0x2cfcc023a2240a8223fde0c,47,47),(0x3c5ae0659a04e8a706e7510,48,53),(0x467c28076fd6c9af187a890,49,52),(0x79dcdb723681e2a5f4964e,49,54),(0x4ae575318800ff403975b6,50,50),(0x69639a682dd37ad24ffb9b,51,54),(0x64b6d32c53b526cd09fc7d,54,54),(0x26900ab4a3904fe16b80804,54,59),(0x6859e0e1e52a2c39b639ac,55,55),(0x7037dc663d532a9c3906443,55,58),(0x2efb902412904c22751b75,55,59),(0x1a93481a51b223932bf4f56,58,58),(0x147f9f81eaaa1d5f952337d,59,59)]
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
theorem conclusion : AffineWireTree.Solves t6297 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6297

namespace W113Vega13.C00.N6298
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6298
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6298.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x36d255c37f3ee9418,0x1000120111100,[.raw 2 0x1fdf55f 23 0x53905370535053405330a2e1e24042006181913012c02]⟩,⟨2,0x1d9b5f70c5b1f1b8e,0x1200100111100,[.raw 2 0x1fdf55f 25 0xa3a053919370a350534052b042102180211020e1e15012c02]⟩,⟨2,0x51cc0b80c18b19f4a,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x12db288faf008658c,0x1001010111002,[.raw 2 0x1f7757f 10 0x1330130012d06013a02]⟩,⟨2,0x6cdc09f8a907a369a,0x1001010111200,[.raw 2 0x1f7757f 10 0x1350133013006013a02]⟩,⟨2,0x24995d892ad06c1d2,0x100100211100,[.raw 2 0x37dfd5f 14 0x12b02013a01390130012d012c0a]⟩,⟨2,0x4474536a5929c504,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0x28dc22f711ea8914e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1f079806ed6c1b55a,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d02013a0133013006]⟩,⟨2,0x256121e8a84a78ff6,0x110101001112,[.raw 2 0x35ddf57 10 0x13a0133013006012d02]⟩,⟨2,0x210daad76b3695da2,0x1010010201110,[.raw 2 0x1df7f57 14 0x13902013a0130012d012c012b0a]⟩,⟨2,0x466476d02bdbaef5c,0x101101210001,[.raw 2 0x375ddfd 14 0x13a0130012d012c012b0a013902]⟩,⟨2,0x12cde69ce2b50aa6,0x1001010120100,[.raw 2 0x1f777df 21 0x13502053905360f330a3014240220061d02190f11]⟩,⟨2,0x1e78eca0ef3931618,0x1001010201101,[.raw 2 0x1f77f5d 25 0x134020a3a05390f38053705300a2c14240a230620041d1415]⟩,⟨2,0x161d8872efbe0c7e,0x1010010200111,[.raw 2 0x1df7fd5 14 0x13a0139012d060130012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6298.length) := [(0x571737346739fb1f6,3,40),(0x16669b9343048dfe8,10,51),(0x41fcf6814bdb95dac,14,54),(0x5a63adf3094c254ae,17,55),(0x156910f397745ef7c,22,32),(0x315cdb757dde9f728,22,46),(0xa9af0a0686fbefb82,22,53),(0x655d8a0fd0834c3e6,22,54),(0x7fccda877da9d4a32,22,56),(0x7930f2be351f6974,24,29),(0x6b117a0a72284c734,24,35),(0x1923e7b22030e763a6,24,57),(0xa34d1770c0c5e7e56,25,48),(0xd6ccdb356ac3c92c4,25,55),(0x3e44bc0a7cf5f598,28,32),(0x61f2e9dc3a22fb78,28,36),(0x806f161f762596060,29,32),(0x97e80dc83936e903c,29,45),(0x87d1e3ae25a7224c6,29,46),(0x6a78599ef0ce93694,29,48),(0x9e52bcffdf75b4f84,29,50),(0x2029bb10027dd2408,29,53),(0x642d8e983d13e5016,29,54),(0xd7b61572a46bcb310,29,56),(0x19a764adc3b5b8e934,29,57),(0xb7ed7d94972f6af44,31,58),(0x45a4a3128a23e18dc,32,34),(0xf82ac566d0a74a20,32,35),(0x6a69962d851261c4,32,43),(0x93c5ab4fc6bf4abc0,32,48),(0x763354a1b0fefed9a,32,52),(0x41bcd5ca8b656c8c4,32,55),(0x16176927ebf9d930ac,33,55),(0xb4a8fec76ddff8a4a,33,57),(0x1cfb8676424f897f96,35,45),(0xd2a67c36092b43a3e,35,46),(0x11ae9164da0f4981ae,35,53),(0x12b33fe7a7acb6e57c,36,36),(0x1cf25590c83fcc956,36,39),(0x44454c97ce1bd87e,36,40),(0x2acd81d3485bb1940a,36,52),(0xc97552950d740a9d0,36,55),(0xbd446e7f94ef621a0,36,58),(0x2baa9b0b1a005c1,38,58),(0xabd199a8184d9658,39,43),(0x21af3ff04afcabce1,39,53),(0xa0bdcb0e0fd4e45,39,54),(0x30738f77a153b3b1,39,57),(0x133953386302880af,39,58),(0x6fb5dd6c54e6deee,40,48),(0x30e702d64807ab5e,42,54),(0x1fe33a5b196993e16,43,50),(0xa05f0459ede614d34,43,53),(0x1aa056226267f3ca21,43,55),(0x154a149412a44c694,44,52),(0x1d781d1004d2cf175c,45,45),(0x3005a4a75b255003,45,48),(0x339aea5e32a8267b3,45,52),(0x7b012b2fa660822c,45,55),(0x12fb60eb9bc4f7dc25,47,54),(0x1c74898232ee68363,47,56),(0x12aa666130a44ce10f,48,50),(0xdb09981b0eed9b8a4,48,56),(0xbd32546f90eba0e80,49,52),(0x1f5172773f52d3a973,49,58),(0x658491b8cba80a908,50,51),(0x11e3a30d317a70cef1,50,55),(0x3cfd1e1bcd907cc7d,50,56),(0x4e7dbda2ee00afc74,51,51),(0x35b5edf08d67aba4,52,53),(0x16dc1ba083b2a8a0ae,53,55),(0xdb4a598c5700a8909,54,55),(0xad92cdabb58907a46,54,57),(0x51b95ad52ba80e33f,55,55),(0xb94b3a2b6d89302e4,55,58),(0x835bb2581d200a24,56,56),(0x4e838825bb60a3601a,57,57)]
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
theorem conclusion : AffineWireTree.Solves t6298 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6298

namespace W113Vega13.C00.N6302
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6302
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6302.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xf24591103da8d2d87534f4,0x112101010001,[.raw 2 0x35dddfd 10 0x1380132012c06013a02]⟩,⟨2,0x925fcc8c95c7052e773874,0x110101010201,[.raw 2 0x35dddfd 10 0x1380132013106013a02]⟩,⟨2,0xe04b445ca8d4dc64ef395a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x9e362601ab7279f9edb1c8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x841c9624b48d144ed07564,0x100100121100,[.raw 2 0x37df75f 10 0x12b020132012e012c06]⟩,⟨2,0x17e168f057d0742ca0f1f2a,0x100100111200,[.raw 2 0x37df57f 8 0x12b020137020c04]⟩,⟨2,0x273582488ddef7999260894,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x12d02013a0139012c022408]⟩,⟨2,0x5a056ce8e56317b3d7bd06,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13501330130022408012c02]⟩,⟨2,0x2686cd6a501471d0a6767a,0x110100121100,[.raw 2 0x35df75f 10 0x132012c012b06012e02]⟩,⟨2,0x156b68fbbb145f2709e337a,0x1002010101110,[.raw 2 0x1ff7757 10 0x13a0201380132012c06]⟩,⟨2,0x7834e90d43a2372cbeada6,0x110101021110,[.raw 2 0x35ddf57 8 0x139020104012d02]⟩,⟨2,0x3f3eda04e8fef4ca321e06,0x102101010001,[.raw 2 0x37dddfd 10 0x13802013a0132012c06]⟩,⟨2,0x139ceca2ccf83270733ac3a,0x101201010001,[.raw 2 0x377ddfd 12 0x13802013a0132012c022408]⟩,⟨2,0x425ff2b66b1edb4ef09b60,0x1010210101110,[.raw 2 0x1df7757 12 0x13a0132012c022408013802]⟩,⟨2,0x29928642eb684e7b0acbfa,0x1012010101110,[.raw 2 0x1df7757 10 0x13a0132012c06013802]⟩,⟨2,0x8f1f23d9470178d72dce56,0x1001011020011,[.raw 2 0x1f75ff5 10 0x12e020132012c012b06]⟩,⟨2,0x6cc6c883c1b9b60723f97a,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0x768cd1541328836ec02b4a,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6302.length) := [(0x92dcab754a1401ec3796fa,12,39),(0x260c1a1006927344b5ddec,13,29),(0x8a0b9bd270260461da813c8,13,36),(0xefd20c3d961d1cb18b51e0,13,54),(0x315c6713c566ea2e903ab78,14,51),(0x8c93b779e2cfb66bbe0e378,15,36),(0x19929edb100e71dea67e532,15,54),(0x253085a7196bb2ca8ab4e9c,16,50),(0x1a889d37ef1b4e996b39b90,17,36),(0x3e9c0f83d66fe4ab3fd36a2,18,57),(0x1cf7ae41e17ee9e335a1434,19,36),(0x38ffabfc8cf7f437e7a73b8,22,54),(0x7bca0fa3bdd30469ac1596,22,57),(0x3c7d063dabe40ede9d9cfdc,24,35),(0x1afd94fe6b11cf95aaba332,25,45),(0x9cbe1695297edf2cc6c1d3c,26,36),(0x29c273c4f3d6ad13cf19d14,26,54),(0xf404b1c9a4851f484431c,28,54),(0x593312be0ea9b8e8cea0e8,28,57),(0x136251a06383e6f674bacac,29,29),(0x2c4e1434a211ed4a042780,29,32),(0xff3e0d58399a65583f9cbc,29,36),(0xac6e1a1e6caf53d08caaa8,29,37),(0x1f6a0b5c90b95a87cd549c,29,40),(0x55e138340a9d92f090a916e,29,45),(0x14c4b9146d8cb50e2ed4dd6,29,57),(0xfd5c457ae2fb37971c7c40,32,36),(0x3c2e979bc65ad3fc2805b9c,32,48),(0x1e7145c54389806dc3f60f4,33,36),(0xb6fcd3236aabd4b84becc4,33,54),(0x984e6974def77265becd528,34,46),(0xa15c02be926bd08d9b8082,34,50),(0x1ec969dc718196c86766395a,34,53),(0x1e2f45271e0e8afacbbbb6e2,34,57),(0xfc430b70816d7cd46bb2414,35,50),(0x8084ba99b615c08db1b840,36,38),(0x1135877ac322b3043822f24,36,39),(0x2b71c9b8444905d87cad5f,38,48),(0x8fd9aca377ffdcb6646e22,38,54),(0x382c08e8af40e5127d38a,39,39),(0xaa04efec1e62a8d601cd,39,46),(0x32ef4eb622855ef4b0c319,39,50),(0xda85a278834dc42c0c13f8,39,55),(0x205d5f2127c5e6c0d3b5b6,40,44),(0x2cc4d504ac864d317e59d3,40,45),(0x2e6b2141c6b8d8ebd83944,40,51),(0x3369929b5512d23c34544,42,49),(0x5ce55446685c7460c5d4ee,42,57),(0xace2a4ac302d4047e682a8,43,50),(0x6dd5fa5dd03d277864c014,44,46),(0x2fe0383e3019cf0496d8e07,44,55),(0x65a0489066d8a7645b9822b,45,45),(0x1fbe1763a9ab2c4a7a530e0,45,46),(0x14176babfcd42d32e3d64073,45,48),(0x7d46ef17f07b642ef2d4dd9,45,51),(0x5c6896c0da1cbc7d629b5f,45,58),(0x4ddf960df97582b8a00de0,46,52),(0xa4aabc3e9613e8d097ff3ee,47,47),(0x100eaf199639a1eaadab347,47,56),(0x36af0d11acfc48084e8939f,48,48),(0xcc28feefaba2f3c43d8061,48,53),(0x406f7f4a8a69c8f0685b826,49,52),(0x24333c8b934a54826c4bc09,49,55),(0x3836e9a55d0b9cbb8ac550,50,51),(0xe6138dafc7e5b20977f489,51,51),(0xfd27d86d377f0d3b3360ed,51,52),(0x35892636604518e160d7940,51,54),(0xdec33a15394cd8cc18601,52,53),(0xbe149a5ee1bbd407c526f6,52,55),(0xd7a4d38e40a22b6636c2bd,53,56),(0x468ab799dfaa9efb115af2a,53,58),(0x716eecdc6011609f95e26c,55,55),(0x2f6091544f10c2591a18753,56,56),(0x989546a535d69657411ebe0,58,58)]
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
theorem conclusion : AffineWireTree.Solves t6302 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6302

namespace W113Vega13.C00.N6303
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6303
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6303.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x5bda2,0x110101020001,[.raw 2 0x35ddffd 12 0x13a02013501330130020108]⟩,⟨2,84684,0x110101010002,[.raw 2 0x35dddff 8 0x13a020134020104]⟩,⟨2,9893,0x110101021100,[.raw 2 0x35ddf5f 8 0x13902012d020104]⟩,⟨2,65386,0x1001010101112,[.raw 2 0x1f77757 8 0x134020104013a02]⟩,⟨2,55040,0x100100111200,[.raw 2 0x37df57f 8 0x12b020137020c04]⟩,⟨2,16831,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x26262,0x100100121100,[.raw 2 0x37df75f 10 0x12b020132012e012c06]⟩,⟨2,13586,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1a939,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d020139020104]⟩,⟨2,12810,0x1001011020011,[.raw 2 0x1f75ff5 10 0x12e020132012c012b06]⟩,⟨2,0x1884e,0x1101001011002,[.raw 2 0x177dd7f 10 0x1360201370224022206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6303.length) := [(6365,0,0),(12633,0,1),(12558,0,2),(12574,0,3),(12461,0,4),(12605,0,5),(12587,0,6),(12635,0,7),(12535,0,8),(12609,0,9),(12804,0,10),(12673,0,11),(12605,0,12),(6411,1,1),(12751,1,2),(12681,1,3),(12864,1,4),(12534,1,5),(12554,1,6),(12706,1,7),(12632,1,8),(12622,1,9),(12233,1,10),(12612,1,11),(12718,1,12),(0x11f7aa,1,43),(0x21d007,1,49),(0x3bc74,1,52),(0x3558f,1,55),(21184,1,56),(6336,2,2),(12874,2,3),(12789,2,4),(12644,2,5),(12583,2,6),(12685,2,7),(12632,2,8),(12589,2,9),(12274,2,10),(12717,2,11),(12801,2,12),(6122,3,3),(12595,3,4),(12568,3,5),(12493,3,6),(12853,3,7),(12806,3,8),(12783,3,9),(12650,3,10),(12379,3,11),(12383,3,12),(0x2837ff,3,43),(0x4d844,3,53),(0x7b254,3,54),(6181,4,4),(12575,4,5),(12550,4,6),(12764,4,7),(12625,4,8),(12670,4,9),(12591,4,10),(12684,4,11),(12700,4,12),(6349,5,5),(12650,5,6),(12659,5,7),(12715,5,8),(12698,5,9),(12773,5,10),(12540,5,11),(12565,5,12),(6307,6,6),(12764,6,7),(12740,6,8),(12736,6,9),(12793,6,10),(12558,6,11),(12486,6,12),(6216,7,7),(12561,7,8),(12528,7,9),(12475,7,10),(12734,7,11),(12796,7,12),(0x1a740,7,36),(6314,8,8),(12606,8,9),(12625,8,10),(12724,8,11),(12751,8,12),(6294,9,9),(12601,9,10),(12716,9,11),(12736,9,12),(6552,10,10),(12677,10,11),(12513,10,12),(0x785746,10,36),(95736,10,39),(0x2beb4,10,54),(6233,11,11),(12450,11,12),(6243,12,12),(77862,13,54),(0x4f528,16,36),(4278,20,39),(0x2d5ef,20,43),(0x190c4,20,47),(0x360b8,20,54),(0x282ff,20,56),(4096,21,39),(11797,23,39),(0x9c25d,24,35),(21901,24,39),(605,25,39),(0x847b1,25,43),(0x60cb5,25,45),(11563,27,39),(1956,29,39),(0x82cbd,29,58),(23497,32,39),(6758,33,39),(95922,34,39),(0x25a238,34,46),(0x47e61,34,53),(0x97213,34,57),(0x335587,35,36),(0x285e74,35,43),(0x44ade,35,46),(0x5a480,35,47),(0x112ca5,35,50),(0x37207,35,51),(0xb082f,35,52),(0x67838,35,53),(0x209af6,35,54),(0x41a0f4,35,55),(0x17af0e,36,44),(0x26de58,36,46),(0x17de9a,36,48),(0x19a195,36,51),(0x388b5d,36,53),(0x34e892,36,57),(1485,39,50),(27741,39,55),(0x5a399,43,43),(0x90106,43,48),(0x67073,44,44),(0x238967,44,46),(0xbdce6,44,47),(91567,44,51),(0x279e6d,46,48),(0xe77f4,46,52),(0x59dae,46,54),(0xc54a6,47,48),(0x66ee9,47,57),(0x4c1d9,49,51),(0x46982,50,54),(0x4fc10,50,56),(0xce1e4,51,52),(0xd3616,51,53),(0x17a456,51,54),(0x3e779,51,56),(0xeb846,51,58),(0xb988c,52,53),(0xd3c1c,52,57),(0x1d14cb,53,56),(0x2ec2e,54,57),(0x20bb88,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(424,![5,11,39,-17,-7,2,22,-40,-11,-11,9,-10,2]),(4815,![9,-27,-21,-4,-12,10,10,-9,0,0,40,1,-11]),(637,![2,-3,-15,40,8,9,16,-22,-15,-15,-8,23,27])]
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
theorem conclusion : AffineWireTree.Solves t6303 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6303

namespace W113Vega13.C00.N6305
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6305
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6305.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x9dfd09e946bdee3c6fa00,0x1011011020011,[.raw 2 0x1d75ff5 10 0x132012e012c06012b02]⟩,⟨2,0xcb2311a7d8d144cc4657cc,0x101001020011,[.raw 2 0x377dff5 8 0x13a020132020704]⟩,⟨2,0x5a1c3f4946677d00666a0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x269a09dd552fc95dcfa122,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x4293d8332c1d6b82942258,0x100100111200,[.raw 2 0x37df57f 8 0x12b020137020c04]⟩,⟨2,0x150b1f5407ad9f220a3a0c,0x1001010121100,[.raw 2 0x1f7775f 16 0x1350133013006013a0132012c022408]⟩,⟨2,0x16d14cc641e91a40c637b8,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13501330130022408012c02]⟩,⟨2,0x42de3a02d2055f9a8ea63c,0x1001011020011,[.raw 2 0x1f75ff5 10 0x12e020132012c012b06]⟩,⟨2,0x1555f6d56ca07d3a526b1e,0x1000120110100,[.raw 2 0x1fdf5df 12 0x13502240401330130012c06]⟩,⟨2,0x1e146e5fe5e1ee25d76244,0x110101011102,[.raw 2 0x35ddd5f 34 0x18238233746361934233301a5323c31232d012801262c211c202a1f029d1b013902]⟩,⟨2,0x1146572dada4a8f3556002,0x1101001011002,[.raw 2 0x177dd7f 10 0x1360201370224022206]⟩,⟨2,0xf4d80851814a254159bba,0x110020001111,[.raw 2 0x35fff55 12 0x1330201350130012c022408]⟩,⟨2,0x1fe56f7ffe6e4e7dc75844,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0x10416e2f5b1e92258f2f80,0x110010001112,[.raw 2 0x35f7f57 23 0x133020f39193805360f320a3014240220021906151e13]⟩,⟨2,0x3cfac773bb7423e41545dc,0x1001010100012,[.raw 2 0x1f777f7 34 0x13902018238233746361934233301a5323c31232d012801262c211c202a1f029d1b]⟩,⟨2,0x8a1ca740781fbbc4ef14,0x1001100111002,[.raw 2 0x1f5f57f 14 0x13901380133013201300a013102]⟩,⟨2,0x1eeaddbde4e4a95041c4dc,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x3a8da798ecc139748b07e,0x1100101011002,[.raw 2 0x17ddd7f 10 0x1360224040137022204]⟩,⟨2,0x13c2c893897ca891a6b11c,0x1001010101012,[.raw 2 0x1f77777 14 0x139013301300601380132013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6305.length) := [(0x24e346727f8430f464131c,3,24),(0xf9e80f2358540c3ce8120,3,40),(0x5822cd62fb24313e97944e,13,54),(0x5eedc73813e68eaedf0a38,14,51),(0x39cc3800477a2d8d3bb6f8,16,36),(0x13a5849966839f847c11a10,16,54),(0x92239d682a414cc96ba3cc,20,54),(0x8a0ca2a2e9a54c05e66b00,21,57),(0x50ddc0a2c4d7acab3c5cae,23,48),(0x8941267b4f03786898f108,23,51),(0x12696d4d44053473b7a314,24,24),(0x250ba46220dee89507b86,24,40),(0x2a4de8795187bd317ad7f2,24,48),(0xa29eac7efa2da7daaa9fda,24,55),(0x3466922aca22df06fbc3ca,25,48),(0x88b311d9188a83550df14,25,54),(0x13543135684160de59e910,25,55),(0xb13bf098ab5ab3f9ee5e06,25,56),(0x15c58aa64e45d25b44b8cb0,25,57),(0x1717aefd64ae878e9accd78,26,36),(0x7143f37055fb2dfee2d966,26,57),(0x2795dba61801b87ea4592d4,27,36),(0xc13fe532414517e19fc0fc,27,55),(0x923e9bb3ca2c60724dd264,28,36),(0x8ce128f9e8a8113616dd52,28,48),(0xc501467c1356adeef202d0,28,50),(0xafddcced543759866aa0f0,28,55),(0x1bd403da7f4ee653721bb3c,29,36),(0x190601d6393fd2d175f076,29,48),(0xc1c2514106d4413b8f4454,29,55),(0xe60a8acf1305aa315ff85e,29,57),(0x6df4f4bcead03d51fa5df8,29,58),(0x3cda610d5fd1d1a7b789c0,30,54),(0x871482f129e69ca6bfd534,31,51),(0x2f157c6b3eff466297b6e,32,39),(0x26628b452c3fe7cbd1a5e,32,40),(0xb4aad957b1f98af4c715a8,32,56),(0x14d36ac5291492e6ce298f4,33,54),(0x9ea240aa6e4643d2890d0e,33,57),(0x7cfbb144542dfb072e14f2,33,58),(0x139d4e213e2a28347d5aac,35,39),(0x1ce965daddbfeb23489746,36,38),(0x45ba61464a9d219cb3d2ea,36,39),(0x20f763975d3eb7e663357e,36,41),(0x4d1ccb8231cba84b3ab5242,36,43),(0x356274f8df2413c0ecb5,38,40),(0x16e8485ecffe3b0d8dcdab,38,48),(0x18fd3ad72220bb7fa89585,38,50),(0x362c175aa8ca997f9e8c6,38,55),(0xdadc5276aaafc6195627,39,39),(0xd2d033b746c79850204a6,39,43),(0x15a972cfd69a779b2b6bc,39,49),(0x94dac4036967f15872b03,39,50),(0x3b85417bacf0fd207775d4,39,55),(0x2f04087531e33f59a1ef42,39,57),(0x2b3f266cce8e6be56da433,39,58),(0x1ec2b65a018fbe539d6a27,40,45),(0x9f6d7e56914287d7926f2,40,51),(0x1c37d417c96c1ad0dda35,40,53),(0x31d2d187afac534669a2a,41,55),(0x1dc1ee5a9e028d70cd87cf,42,50),(0xea06304d7b0d7b6bf4b4f,42,51),(0xf1ec017a20a6849997f24f,43,50),(0x2f5de0b0b12a179715fe7a,44,55),(0x231029b3ab2eaaf1fe86d,46,54),(0x74c69dbbba45cf5466ff68,46,56),(0x19127c3f9674bed85832be,47,57),(0x973b4e3af8188e8b4b0727,50,52),(0x1cc3281ba313dc5e1fbc6bd,52,53),(0x1a47e9863db1663b4c20c7,54,58),(0x98ee5cac8874cab71f5d55,55,55),(0xf6f577a45895c93428fbe1,57,58),(0x2277c748a0367f5bdf0c2b1,58,58)]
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
theorem conclusion : AffineWireTree.Solves t6305 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6305

namespace W113Vega13.C00.N6306
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6306
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6306.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x25b6558ae7a815e3c18ca,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013a02]⟩,⟨2,0x63b6b7c5ae231a0c4f44,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x12f02013a012c012b06]⟩,⟨2,0x4f279d67ba9269c0ace,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xd62a0d0ab1d85c48b576,0x100100111200,[.raw 2 0x37df57f 8 0x12b020137020c04]⟩,⟨2,0x3e1d522419a9425a757e,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x17e24cc5b04aa47093106,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13a012e012b06012c02]⟩,⟨2,0x6611bad52e2e2481973a,0x101201010011,[.raw 2 0x377ddf5 8 0x138020104013a02]⟩,⟨2,0x1ef5e0cbbf2ce020e49e4,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x12e02013a012c012b06]⟩,⟨2,0x10624992fead17fc96154,0x101201010001,[.raw 2 0x377ddfd 8 0x13802013a020104]⟩,⟨2,0xb563399e1db3758f0792,0x1010210101100,[.raw 2 0x1df775f 8 0x13a020138020104]⟩,⟨2,0xd56b466f5ab139a3208a,0x1001011020011,[.raw 2 0x1f75ff5 10 0x12e020132012c012b06]⟩,⟨2,0x4f86ae686db387aa954,0x1011011000211,[.raw 2 0x1d75ff5 8 0x137020c04012b02]⟩,⟨2,0xeffe195a6fcb59462508,0x1001020110100,[.raw 2 0x1f7f5df 12 0x1350201330130012c022408]⟩,⟨2,0x1628e5e92dd9ecb4bd9aa,0x1001020111100,[.raw 2 0x1f7f55f 12 0x1350133013006012c022404]⟩,⟨2,0x6746c7d64bfb0ca4a6fc,0x1010010101112,[.raw 2 0x1df7757 12 0x13901330132020608013802]⟩,⟨2,0x2f01dad2fff61399bf6a0,0x1001010100012,[.raw 2 0x1f777f7 34 0x13902018238233746361934233301a5323c31232d012801262c211c202a1f029d1b]⟩,⟨2,0xf57b237ee03c952d0808,0x110101011102,[.raw 2 0x35ddd5f 34 0x18238233746361934233301a5323c31232d012801262c211c202a1f029d1b013902]⟩,⟨2,0x12468cd8ef31cfb816378,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013902]⟩,⟨2,0x2719a5badeb383c1ef4,0x1101001011002,[.raw 2 0x177dd7f 10 0x1360201370224022206]⟩,⟨2,0x38e190fce8f712ed48a,0x110020001111,[.raw 2 0x35fff55 12 0x1330201350130012c022408]⟩,⟨2,0x85f09a4e4faa0c40004a,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0xa52ae5fb6f2a63319ed6,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6306.length) := [(0x6f4620314b6ff40c89d42,13,54),(0x6438fb1c1719b2ab4b120,14,36),(0x13c19111e5fd6b68b023c,14,43),(0xed7785980b1f55f9378a,14,47),(0x2d26d6b52102c9c6df7b2,14,51),(0x30ef1987762f3a1547c38,16,36),(0x38413319345f648d49b6a,16,54),(0x3cbc49f37161a59288e0,19,54),(0x328c8c126cdef62a01300,20,36),(0x258d98a4ce6b4a87fc52,20,48),(0x4d383be70a5f88f4eee28,20,50),(0x53ef0ce59f75a5abf82,20,51),(0xb7442ef1512ed2ef668c,23,29),(0x71ab0ab18a520cc0dd464,24,36),(0x6a3ee12529d0f557a5f22,24,48),(0x30d0b22bbbe1b98a3a2d0,24,50),(0x3485e3ba66f210854bb08,24,51),(0x42644cb6ccbd66be54304,24,58),(0x8c6bbe4eed304457fcb2,25,44),(0x4f897fa1fadb96328fbda,25,48),(0x274cec714b4d8680c640,25,56),(0x33543a7fa614f1dffad20,25,57),(0x6d0a405d4fc8ac2cdde2c,26,36),(0x9eaee4d0e6bfd934ce538,26,54),(0x56f0a36fbb0203176de70,26,57),(0x57104077eb8b627e1998e,27,57),(0x1a185b791b07d0acb09cc,29,31),(0x4603789df8b9177368dde,29,48),(0x5bdea18d658856b1786c2,29,54),(0x49ecc1f5e7734da6ece22,29,55),(0x1c4949c0a8c85357c7aa2,29,56),(0x555c17a725d366816bc0,29,57),(0x3bbadff64c6a4b261bae0,29,58),(0x260987f6cc276fa8aceae,30,57),(0xf86a48760b20f53d9fbc,31,47),(0x4650f2e06d13439e29a14,31,51),(0x148b98a201dd413f57834,31,55),(0x134037b7196d6a587bb2a,32,48),(0x3cec27bd2b6a5d53616e4,32,54),(0x36b1512d0f80144c9f064,32,56),(0x99081a10cce72c53a59ec,33,36),(0x3b51485f608aa4b71fa6,33,39),(0x7c478fa4b796860189a62,33,54),(0x528033de8a136742793ca,33,56),(0x1296927bc30de09b5394,33,57),(0x52fddd30c7e0293de53e,35,39),(0x615d349d4a37effca47a,36,39),(0xb8430221217e131c8b8ce,36,43),(0xfa088adc54e64919447,38,48),(0x231fc40778ddf2ec356,39,39),(0x30c44972fae4de9860e2,39,47),(0x4246efa12bd363007ebe,39,49),(0x89bc4b1c64bc6aa4da1f,39,55),(0xc7595d37f66872f63b55,39,57),(0x32b4eeabcc0446954f,40,45),(0x7ad1c1d739211583ed1d,40,48),(0x5fe75a447e24ca20d25,41,54),(0x6b764fdbb491040944a1,43,58),(0x11c6d08a696acf54bdbbb,44,48),(0x1035fcf2147dd827594b76,45,45),(0x10fbe542fa350d1515645,46,55),(0x10b36798e1e27ca214d5a,47,47),(0x1f81ba7bb9ddf99709baf,48,55),(0x693ba3b8bdc699b4ac593,49,56),(0x708bf725e44144fd2aa2c,50,58),(0x1d352cd1e99d3adbd667b5,51,58),(0x4724f9caf3a4450469d90,53,54),(0x92553237a13447fd0d964,55,55)]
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
theorem conclusion : AffineWireTree.Solves t6306 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6306

namespace W113Vega13.C00.N6308
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6308
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6308.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x691d95c2d9f426993b3b0,0x101001010021,[.raw 2 0x377ddfd 19 0x13902053805320a24021f021904140210140f]⟩,⟨2,0xdd33e170df979b8bde0e,0x101001020011,[.raw 2 0x377dff5 32 0x13902553832370a3355322d2e232d02286e2412200a1f101d2418220f01dc1b]⟩,⟨2,0x3ba9c196bfb149cb50d0e,0x1001010121100,[.raw 2 0x1f7775f 42 0xa39143805370f360a350533052d052c0a23042010182d1705390a3805360531052d1e240220081d1411]⟩,⟨2,0x29a05a03c4a1ba1ede52a,0x1000120111100,[.raw 2 0x1fdf55f 25 0xa3805360a350533052e052b28240220061802171e15012c02]⟩,⟨2,0x6564bad2e16590c20f042,0x101001010012,[.raw 2 0x377ddf7 12 0x1390201340132012c022408]⟩,⟨2,0x570dcdf41c2d57349df8,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x4c2a4197597058a0899ba,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x40563d665947c32d58a00,0x100100111200,[.raw 2 0x37df57f 8 0x12b020137020c04]⟩,⟨2,0x16a61cd895f53e6770584,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x994986dc256fcf8092e6,0x1011011000211,[.raw 2 0x1d75ff5 8 0x137020c04012b02]⟩,⟨2,0x4475d67ca2b9365e93d44,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x2d1d253d98c978a30ef66,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0x654fc0ae980208d37c0ac,0x1010010101120,[.raw 2 0x1df775f 21 0x138025f39193401276424081f1c1d121808137311]⟩,⟨2,0x312b9e6fa7256ea4ffa7c,0x110020001111,[.raw 2 0x35fff55 12 0x1330201350130012c022408]⟩,⟨2,0x13cfb3e2729af151ac21e,0x1001011020011,[.raw 2 0x1f75ff5 10 0x12e020132012c012b06]⟩,⟨2,0x279a7d1c6b195888c6c4c,0x1100101011002,[.raw 2 0x17ddd7f 10 0x1360224040137022204]⟩,⟨2,0x485ace51edb5e654dcf8,0x1100100111200,[.raw 2 0x17df57f 8 0x12b020c04013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6308.length) := [(0x6919a9201426e103b9710,3,40),(0x416a1c0bcb11dcdeabcf0,13,51),(0x17b459167042fd2968f8c,13,54),(0xc0f1d0e724c3fcc108bf8,14,57),(0x26cba1bcfb5a1b3781710,15,36),(0x7019cf154d6e05cb46db6,15,51),(0x2cc4a085237c9bd3b3c6a0,16,36),(0x105297e7f5cfc065f1ee60,16,52),(0x11fdcdadc9ca960cae2380,16,54),(0x17e913bc5fecc8e7494d0,18,36),(0xf15b42a585c30c7a6fcc,20,52),(0x77ec189867b11d580bcea,20,55),(0x8dfe190aef3798adc4e7e,21,43),(0x5a51f0384b3a1a8b2bfb6,21,52),(0x7a63817605ae075398f10,21,57),(0x8cbf0f8b75b4a6a6394aa,22,56),(0x2f381980b96a976e28ff0,23,32),(0xe40f7e0b7ade817aebf78,23,45),(0xb4767d041d24a3c3d230,24,32),(0x6483ff5138c3dc6489c8,24,45),(0x1feed1fb934c8b58c3984,24,52),(0x444e93d91fb293ce4a2de,24,53),(0x382bc2e5892dc2a80a630,24,55),(0x3db6946cab8d3202d91ae,25,52),(0x5e26d056f6a1f6a8fd00,25,55),(0x21712946908ec17ccc491c,26,36),(0x27c5fd35ccbd4bf8f2e7e,26,52),(0x819c4173f9a610d2b09ae,26,56),(0x19efc36eb39c4fe96aebe4,27,36),(0x17882a039bffcd2956ec80,28,36),(0x40d8d87d3e7a1d91a1fc8,28,45),(0x66f08494fe24e419803e,28,50),(0x3a0e9ad1593f007281a1e,28,56),(0xca4aded5c70c12326bbc,29,29),(0x39d039646d05f8c275dac,30,56),(0xe4d3829e9ea5cc46764e,31,51),(0x442f16b92c5397b8c488e,31,54),(0x1f5c4b24fa802153153e8,32,32),(0xfb296b63eabce1518205e,32,43),(0x2ac4a84e46bc2fd2edd4c,32,45),(0x3a95d21abfad16e1e062e,32,48),(0x8c717e697aa346c395ce6,32,56),(0x1a3592bbe99a3342ca16,33,45),(0x1a55f5e5072bb77a425e0,33,52),(0x3e6863dc851ab4ca613ea,33,54),(0x46ac765385b0952b7cb48,36,39),(0x22bf4d048341d3a90c2e4,36,40),(0x317b85b84ea21f6b54112,36,42),(0xc059a13f8c0890462b6,39,39),(0x1a4e4c8da75d64c708557,39,50),(0x11292fd87d86189fb9412,39,52),(0x53781b2d79329b19aaf4,39,54),(0x2eaf8b9d52b3655cfc7e3,39,55),(0x175dc7863c91b95898e69,39,56),(0x101f4ea38d9a0e4879b40,40,45),(0x2a8538c2b3f6831a5a80,40,48),(0x2bb68e253fa71de3b74a3,40,50),(0x2fc66fae531b838e63ad,40,54),(0x33ceca1f9d68f15065c72,40,55),(0x19de87c43967ba48496e7,40,57),(0x15b7d8ee61ed5a0806454,42,55),(0x18f19fd8c84718bfacaea,42,56),(0x1723c77af61e74841fcda,42,57),(0xadeca4d3aa7bc32ff0dcb,43,49),(0x102182316f00e6b3b9f953,43,50),(0xedd824238b116c80d9a2f,43,56),(0xf098581f45a835b8ae385,44,50),(0xa1e9d76a2beb15af019f1,45,55),(0xbc5c73cd473993790010d,48,48),(0x246db5414f8d2d772c5f2e,49,51),(0xedba39293a481416ce23b,50,57),(0x13cbc3d369b105781be6a8,52,53),(0x1ae51338d3c352c9bceaf9,52,56),(0x88e7bbf192df437d433fe,54,54),(0x25e0ae25add484e5dc1fb0,55,55)]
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
theorem conclusion : AffineWireTree.Solves t6308 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6308

namespace W113Vega13.C00.N6310
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6310
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6310.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x23816,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013902]⟩,⟨2,0x1d71a,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x12f020139012c012b06]⟩,⟨2,0x324e0,0x1000120111100,[.raw 2 0x1fdf55f 10 0x139012e012b06012c02]⟩,⟨2,30291,0x1010010201110,[.raw 2 0x1df7f57 27 0x13802233a05340a30052d282c412b012a14240c1d021b08174117]⟩,⟨2,89849,0x101101210001,[.raw 2 0x375ddfd 27 0x233a05340a30052d282c412b012a14240c1d021b08174117013802]⟩,⟨2,86401,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,28492,0x2010110101100,[.raw 2 0x3dd775f 6 0x13902012f02]⟩,⟨2,39768,0x110010001112,[.raw 2 0x35f7f57 30 0x1330201cd3a23342330032a01dc2408212c1d1e18081708140812028417]⟩,⟨2,29423,0x1001001210001,[.raw 2 0x1f7ddfd 19 0x13a020533052d052b041e021d021402100f0f]⟩,⟨2,36066,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x281c1,0x1001010120100,[.raw 2 0x1f777df 21 0x13502053805360f330a3014240220061d02190f11]⟩,⟨2,2394,0x110110201100,[.raw 2 0x35d7f5f 12 0x139012c012b06013a020104]⟩,⟨2,20947,0x110101021011,[.raw 2 0x35ddf75 21 0x53805360f330a3014240220061d02190f11013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6310.length) := [(8584,0,0),(16515,0,1),(17514,0,2),(17292,0,3),(17162,0,4),(16970,0,5),(17366,0,6),(17353,0,7),(17377,0,8),(17447,0,9),(17034,0,10),(16953,0,11),(16650,0,12),(9518,1,1),(16844,1,2),(16160,1,3),(17343,1,4),(17242,1,5),(16925,1,6),(16535,1,7),(16582,1,8),(16952,1,9),(15531,1,10),(18854,1,11),(18318,1,12),(0x48df5,1,29),(80915,1,54),(9217,2,2),(16089,2,3),(16752,2,4),(17066,2,5),(17562,2,6),(17535,2,7),(17032,2,8),(16772,2,9),(15600,2,10),(17063,2,11),(17752,2,12),(9535,3,3),(17372,3,4),(17151,3,5),(17044,3,6),(16714,3,7),(17460,3,8),(17538,3,9),(19412,3,10),(16001,3,11),(17225,3,12),(0x4d44b,3,29),(14888,3,42),(0x17bb21,3,44),(0xdb8c0,3,45),(8867,4,4),(17036,4,5),(16440,4,6),(17229,4,7),(16874,4,8),(16816,4,9),(18142,4,10),(16783,4,11),(17430,4,12),(8609,5,5),(17456,5,6),(16989,5,7),(17314,5,8),(17466,5,9),(16640,5,10),(17587,5,11),(16936,5,12),(8700,6,6),(17487,6,7),(17478,6,8),(17328,6,9),(17412,6,10),(16911,6,11),(15906,6,12),(8787,7,7),(17307,7,8),(17105,7,9),(16579,7,10),(16950,7,11),(16867,7,12),(0x41abfd,7,58),(8781,8,8),(17403,8,9),(17745,8,10),(16717,8,11),(16144,8,12),(8596,9,9),(18121,9,10),(16591,9,11),(16488,9,12),(9355,10,10),(16491,10,11),(16900,10,12),(9079,11,11),(17667,11,12),(0x239ce7,11,58),(9513,12,12),(0x21ceb,13,43),(17956,15,36),(0x2f4e6,15,43),(0x40ac2,16,43),(59107,17,58),(97779,18,58),(57819,22,36),(36745,22,43),(0x371f3,23,43),(31740,24,45),(0x1a6c1,24,58),(0x24a90,27,58),(0x4abca,28,36),(0x235ac,28,43),(14326,28,58),(5906,29,29),(0x1e1c63,29,36),(26515,29,39),(0x44ab3,29,44),(57223,29,48),(0x5936a,29,54),(0x7c0d6,29,56),(0x118c33,29,58),(0x2d809,31,43),(0x205e8,32,43),(59783,32,52),(0xe312c,34,36),(0x12d0f0,36,43),(0x14c3aa,36,45),(0x2b793,36,50),(0x19e85d,36,51),(0x47d3d,36,53),(0x98d25,36,54),(0x953ab,36,56),(75832,39,46),(4907,39,51),(27814,39,55),(7617,40,43),(21574,42,51),(13730,42,56),(0xddb28,43,54),(0x1f102,43,56),(0x1212f3,43,57),(0x225cf0,44,51),(0x8d968,44,58),(0x42c7f,45,46),(0x3f6c8,45,48),(0xf3158,45,55),(0x2cb71,45,56),(0x102d93,45,58),(0x23f18,46,53),(0xbeb2e,46,54),(0x1b458c,46,57),(0x1dca7a,47,51),(0x16b18b,47,58),(0x6211d,51,54),(0x178379,52,56),(0x2a8fd,53,56),(0x1e835,54,56),(0x1129f2,54,58),(0x1a896c,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(767,![2,-28,-23,29,32,-15,-13,8,3,3,40,-23,-7]),(2074,![0,3,-2,0,0,1,-3,-4,-1,-1,3,2,3]),(454,![4,-11,30,6,4,-11,-15,3,-15,-15,-6,-15,40]),(450,![7,-21,-36,4,29,-11,39,-27,11,11,-40,7,35]),(0x342d6,![1,-1,0,0,2,-1,-4,2,1,0,0,-2,1]),(980,![11,-40,1,26,-13,2,18,3,18,15,25,-28,-28]),(0x1bb6f,![1,-1,3,-4,-1,0,1,3,1,-1,-3,0,-3]),(253,![11,-13,34,-40,-8,-2,10,29,5,-8,-33,-5,-26]),(235,![29,24,-2,-26,-29,27,-3,3,-7,-38,40,-35,12])]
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
theorem conclusion : AffineWireTree.Solves t6310 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6310

namespace W113Vega13.C00.N6312
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6312
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6312.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x59494d7acc3d81c9483cc5a,0x1001010100120,[.raw 2 0x1f777df 21 0x13b02053805360f330a3014240220061d02190f11]⟩,⟨2,0x4588e61d68e2f0593904ec,0x1001010200110,[.raw 2 0x1f77fd7 31 0x13b020a3805370f360a33052d01287824462308210620041d161c02195a1b]⟩,⟨2,0x7d19254c8f288f6bf067f24,0x1001010100210,[.raw 2 0x1f777f7 29 0x13b0205390a370f3605330532052d052b142402210420021d021b1419]⟩,⟨2,0x4863bc7817ea686a7c4fec0,0x2010110101100,[.raw 2 0x3dd775f 6 0x13902012f02]⟩,⟨2,0x5822be5e159317f7d7d7916,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x12d02013a020604]⟩,⟨2,0x2b0935dfbdbc5d306c2bed6,0x100100121100,[.raw 2 0x37df75f 10 0x12b020132012e012c06]⟩,⟨2,0x3daaa87b3c6370fb96fc43c,0x100100111200,[.raw 2 0x37df57f 8 0x12b020137020c04]⟩,⟨2,0x48275ed3828e182079d8ea0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x19f3c61ef4fa615f9386c0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x23047105e0000094138cb24,0x1000120111100,[.raw 2 0x1fdf55f 21 0x5380536053505331e240220021906181411012c02]⟩,⟨2,0x26121817a21675eeba13580,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013902]⟩,⟨2,0x1842e17a418caae97361d96,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x12e020139012c012b06]⟩,⟨2,0x1ecf12edc46e83d69f1c712,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x12f020139012c012b06]⟩,⟨2,0x243fd47ec8f345667cd1178,0x1001010120100,[.raw 2 0x1f777df 21 0x13502053805360f330a3014240220061d02190f11]⟩,⟨2,0x24442410c5de849ca85a482,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0x2e208bf8d1b0c62164d2004,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x3333c96e1977936bae5c72e,0x110101011201,[.raw 2 0x35ddd7d 29 0x5390a370f3605330532052d052b142402210420021d021b1419013b02]⟩,⟨2,0xbdff78244f9c41517aa426,0x1010120101100,[.raw 2 0x1ddf75f 10 0x13902012e012c012b06]⟩,⟨2,0x11ee07b97ef8f49f4721f20,0x110010001121,[.raw 2 0x35f7f5d 21 0x133020f3b05380f30052f14240220061d02191411]⟩,⟨2,0x12b6c28796b43cda841aba4,0x110020001111,[.raw 2 0x35fff55 12 0x1330201350130012c022408]⟩,⟨2,0x134d7425cbafb2ada366a20,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x1ba0f9b207a553139b9846,0x1001121110000,[.raw 2 0x1f5d5ff 12 0x1350130012c022408013302]⟩,⟨2,0x145afae462b0cb43296cacc,0x1010110101200,[.raw 2 0x1dd777f 10 0x139020137012f012b06]⟩,⟨2,0x32cc7ffd8ddad4baf6bc190,0x110121001110,[.raw 2 0x35ddf57 8 0x13a020604012d02]⟩,⟨2,0x5cb30f1f0731b191de0ec2,0x1000110100210,[.raw 2 0x1fd77f7 25 0x13b0224040f3719360a350a340f3305320a20081d02141e13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6312.length) := [(0x394e5d1b3a103015000f7a0,3,40),(0xa96e00717b8938e22b6f16,13,51),(0x1bb7179113eef421e949f598,13,54),(0x164479c58d1733a9c3a8bf36,14,51),(0x109cc976318ddfdc3df08e8,16,33),(0x7e3b827744b0b07ae2bf520,16,50),(0x9915de70d2f99bdf2a32c4c,16,51),(0xd535806e87af0cd7eae3e40,16,54),(0x466ca3a008ae94eacbdbb34,16,58),(0x9b0c5a1e677dd1a2d5d864a,17,43),(0x346d97854dd6cff1648e054,17,54),(0xa60d0826dbc72a3356e7ac,18,32),(0x10a2bde7725fcbd2c2a43d42,19,54),(0x89c98e04736f391896354c,20,20),(0x134d95824a3ec0f5955b124,20,29),(0x391fd88314a99811d3cdc22,20,57),(0x2e827f70b063fda67b30780,20,58),(0x50d04f5d894997be3136a4c,22,46),(0xb6c25b5c91dc97d2ff7d802,22,58),(0xa863189b243ee02fc04c5c,23,29),(0x2c80747f84ddc2895543ea28,24,34),(0x4ca8400e37c8e4a5bd174e,24,40),(0x1523253594e45f2f2b0bc384,24,56),(0xe11766fb4b899d39e722080,25,45),(0x8bba5e4b215cf03a2dd53fc,25,53),(0x2fc75f742645851f7c72644,26,45),(0x4e883ecf108714c95486ca0,26,50),(0x4d93780ebd171e0f07ade56,26,54),(0x332e0449d2c9248ea5f5c0,27,56),(0x4629678c737e9809d1da0fc,28,36),(0x4fd7c082c13693bf3158d22,28,57),(0x1478fb9873cb817994a7980,29,39),(0x867d6240c274f70902d096,29,40),(0xb3776aaf3e458214b85586,29,41),(0x62490c258cb92d13d09e0a0,29,46),(0x25904599be9fa237b824484,31,32),(0xaab4172b21c5a08c93f1a38,31,49),(0x5ec0aabd581956c46523e0,32,32),(0x9c3b9a394b10236cc70a76,32,42),(0x3890a5078e3bd426385dd32,32,43),(0x2b0752216145983d35f10f2,32,52),(0x3b3923480bcad903b269f128,33,36),(0x70dad3945f218ca55828604,33,47),(0x31d8702cebb1cd54b29b69a,35,38),(0x64fc013f9faadb424edbc74,36,38),(0x227847dc617f453c48bf3d8,36,39),(0x496607df9bd1d5ac21a0b98,36,42),(0x71fc525dad843667ad98b7,38,43),(0x10d29e67a12a818c364079c,38,48),(0x38a604f64d3e9be7eac7f,39,39),(0x1415e75768b7084011320dc,39,48),(0x27ad560d73dbba3b23396ca,39,54),(0x28d1544b13049e3b4ea3f1f,39,55),(0xb1648147b8b2ef1451b523,39,58),(0x40f7e02901ca5bfe1bb70b0,39,59),(0x8f07794d941f382b1eade7,40,48),(0x123fe6f85c9833749bfbe64,40,50),(0x25e832c4c6f51c5681fbb3e,40,55),(0x1281aed146cbbfcfc44aa6d,40,57),(0x6a9600c68f356f8faecf28,40,58),(0x5622492da0a56ce8b3eb8f,41,50),(0xcf0ad0a419a82ddfa2fd7d,41,52),(0x6dd00f447564fd58fdc43a,41,55),(0x62818363298ebcc467bd45,42,55),(0x16cb066eea8100d8de8138d,42,56),(0x141180232b82a844f0e50c,42,58),(0x2cff5ebad13c0417cc12210,42,59)]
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
theorem conclusion : AffineWireTree.Solves t6312 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6312

namespace W113Vega13.C00.N6313
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6313
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6313.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,72534,0x2010110101100,[.raw 2 0x3dd775f 6 0x13902012f02]⟩,⟨2,93894,0x100100111200,[.raw 2 0x37df57f 8 0x12b020137020c04]⟩,⟨2,29039,0x100100121100,[.raw 2 0x37df75f 25 0x12b02053b05390a380a37053205300f2e052d041d060d1e15]⟩,⟨2,46969,0x210110101100,[.raw 2 0x3dd775f 10 0x139012c012b06012f02]⟩,⟨2,55098,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,26260,0x1000120111100,[.raw 2 0x1fdf55f 21 0x5380536053505331e240220021906181411012c02]⟩,⟨2,0x20b23,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x12d02013a020604]⟩,⟨2,19118,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x12f020139012c012b06]⟩,⟨2,0x28978,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013902]⟩,⟨2,0x19219,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0x2f7fc,0x110101021001,[.raw 2 0x35ddf7d 8 0x13b020135020104]⟩,⟨2,50681,0x1001010120110,[.raw 2 0x1f777d7 8 0x135020104013b02]⟩,⟨2,8728,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6313.length) := [(11018,0,0),(22299,0,1),(22468,0,2),(22601,0,3),(22078,0,4),(22634,0,5),(23022,0,6),(22297,0,7),(22338,0,8),(22863,0,9),(22504,0,10),(22380,0,11),(22228,0,12),(11455,1,1),(22843,1,2),(22120,1,3),(21965,1,4),(22449,1,5),(22907,1,6),(22316,1,7),(22575,1,8),(22458,1,9),(21719,1,10),(22685,1,11),(22437,1,12),(0xaa966,1,58),(11361,2,2),(22101,2,3),(22196,2,4),(22364,2,5),(22508,2,6),(22439,2,7),(22584,2,8),(22287,2,9),(21874,2,10),(22610,2,11),(22538,2,12),(11286,3,3),(22817,3,4),(22331,3,5),(21851,3,6),(22528,3,7),(22382,3,8),(22223,3,9),(22879,3,10),(22261,3,11),(22513,3,12),(4056,3,39),(0x9e58f,3,45),(15531,3,58),(11200,4,4),(22646,4,5),(22752,4,6),(22299,4,7),(22265,4,8),(22842,4,9),(22922,4,10),(22210,4,11),(22220,4,12),(11169,5,5),(22048,5,6),(22503,5,7),(22442,5,8),(22171,5,9),(22334,5,10),(22396,5,11),(22516,5,12),(10652,6,6),(22801,6,7),(22521,6,8),(21584,6,9),(21962,6,10),(22478,6,11),(22908,6,12),(11144,7,7),(22367,7,8),(22626,7,9),(22477,7,10),(22423,7,11),(22215,7,12),(11268,8,8),(22366,8,9),(22222,8,10),(22516,8,11),(22418,8,12),(10954,9,9),(22457,9,10),(22363,9,11),(22653,9,12),(0xf7d9b,9,43),(11728,10,10),(22118,10,11),(22236,10,12),(11278,11,11),(22506,11,12),(11141,12,12),(50359,14,36),(77340,14,43),(0x2954c,17,43),(30849,19,43),(77773,21,54),(24996,22,43),(0x27815,24,48),(0x292d1,25,43),(6670,25,45),(0x2da4f,25,53),(98544,26,43),(0x2eeda,29,32),(0x97860,29,36),(6404,29,39),(0x69911,29,48),(0x94275,29,52),(0x273ca,29,56),(0x725f5,29,57),(85858,29,59),(0x29f96,32,54),(1453,33,39),(0xcae17,34,36),(0xe0a32,34,46),(50198,34,55),(0xa274f,34,58),(0xce5de,34,59),(0x4a8746,35,36),(0x171d26,35,43),(0xb61db,35,53),(0x6e94e,35,54),(0x62fe9,35,55),(89638,36,39),(0x19bc44,36,50),(14829,36,51),(0x26218a,36,53),(0x6a5fe,36,54),(0xf1530,36,57),(38858,39,43),(73357,39,48),(52348,39,55),(74148,39,56),(21356,42,51),(11181,42,54),(52027,42,55),(0x41b29,43,47),(0xa67c7,43,53),(0x1a83ee,44,47),(0x631b3,44,48),(0xbd619,44,55),(0x7dc30,45,48),(0x43cff,45,54),(0xa2871,45,55),(0x3dd1f,45,56),(26940,46,47),(0x2e8b4,46,52),(0x135613,47,47),(0x36f0f,47,53),(0x5ee2f,48,52),(0x1328bf,48,53),(0x4e8cf,49,54),(0x583dd,50,54),(0x497eb,51,58),(0x1a783a,52,53),(45026,52,54),(0x250a41,52,56),(0x6b3f4,52,58),(0x2fe3c,52,59),(0x44213,54,54),(0x422b4,54,59),(0x5f59c,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1904,![1,-29,-22,20,19,0,-13,0,-9,5,40,-12,-8]),(42818,![1,-1,-1,-4,3,4,2,2,-3,-2,-2,-2,-4]),(281,![20,8,-3,-13,16,-11,-40,13,1,-25,-4,-2,15])]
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
theorem conclusion : AffineWireTree.Solves t6313 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6313

namespace W113Vega13.C00.N6318
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6318
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6318.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x187a462adf0a48c0,0x1001010121100,[.raw 2 0x1f7775f 21 0x13501330130060539053714240220061d020d140d]⟩,⟨2,0x1844b9dd8fb4d4a2,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x3e5e3704ea23ebb0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x7c95b196f0b0339e,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0x6f494f98dc58af60,0x1001020111000,[.raw 2 0x1f7f57f 21 0x13a0219352331012a012946240a21141f0e1b7811]⟩,⟨2,0x29fb1054839f14c6,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013302]⟩,⟨2,0xedcd3c1ab82057c8,0x1001010121000,[.raw 2 0x1f7777f 24 0x13a0223393c35012a012946243a210e201c1d0e0e019b13]⟩,⟨2,0xb3251db43a5e9c98,0x1200100111000,[.raw 2 0x1fdf57f 8 0x13802012c020204]⟩,⟨2,0x95791dfa2a85fd80,0x1000120111100,[.raw 2 0x1fdf55f 25 0x53a0539053805350532052e0a240220041f04181415012c02]⟩,⟨2,0x111449d5f7dab76f8,0x1001010101102,[.raw 2 0x1f7775f 17 0x134020539053714240220061d020d140d]⟩,⟨2,0x64740600c7c35748,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b02013901320130022c08]⟩,⟨2,0x28a1314c91d4b042,0x110010020111,[.raw 2 0x35f7fd5 21 0x5390a371935143305311424081d020f1911013002]⟩,⟨2,0x105fc68846eb59178,0x1101001010021,[.raw 2 0x177ddfd 10 0x12f0201360133013006]⟩,⟨2,0xb12f12b1143ad50,0x110101020111,[.raw 2 0x35ddfd5 24 0x23393c35012a012946243a210e201c1d0e0e019b13013a02]⟩,⟨2,0x486c883eb9758728,0x110001021011,[.raw 2 0x35fdf75 23 0x1370203c2350b2a042902de242821461d01dc1805d50f]⟩,⟨2,0x4ae5070bca2b18,0x1000010200111,[.raw 2 0x1ff7fd5 25 0x1390201e13a02290b27022614215a205a1d6e1c141a03f413]⟩,⟨2,0x2f0c1f26d50bdff0,0x100100121100,[.raw 2 0x37df75f 10 0x12b020132012e012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6318.length) := [(0x1808f6027e575782,3,39),(0xc38ace3c6758e33a,3,40),(0x377ebe55ee187d84a,12,55),(0x84df02790faaf70,14,22),(0x939ffa8026b81508,14,50),(0x194c1d266b9b808d6,14,55),(0x26372ee1e1e6e8fa4,14,58),(0xeb4e09eeff4ec866,16,55),(0x1924f5cd9cd2de60,17,57),(0x1f77a0444271db770,18,57),(0xab77f8ba4bb00ffa,20,48),(0x444cfd7f24be4628,20,55),(0x300f05409f625bf0,21,22),(0x6570c4adbf93f190,21,29),(0x27d9f7624276cea18,22,50),(0x3e4873e51dc1925cc,22,57),(0x3c01765789140368,22,58),(0xc47effeaac5f938c,23,58),(0x1d0754b488b799a80,24,35),(0xb81f07f68602450c,24,48),(0x1fb33b0a00a86bbc8,24,52),(0x24ba561750445decc,24,56),(0xf91491090e270c84,24,57),(0x1b077da76edaf5ace,25,48),(0x10e4b819ee822ab60,25,52),(0x60980c374bf2d6f4,25,58),(0xb77a880d44a1ade0,29,29),(0x18601fb5cef83010,29,40),(0x33cc16b736d3f59d8,29,45),(0x16790700ad4d9d6fc,29,57),(0x1e62ba6edd41549c0,30,52),(0x12d6189401550fdc0,31,36),(0x2adc58aada3f3f588,31,52),(0x1a4aa4d195120e0d8,31,54),(0x1d9ca682474221018,31,55),(0x157a89f1657208c40,32,43),(0x203127c82a2815d04,32,48),(0x13e74f0bd20235398,32,52),(0x2905023074c0b6b6c,33,56),(0x9f17bbf4d620b910,35,47),(0x3565757d85b8e9db0,36,54),(0x39109db4b8664d89,38,48),(0x48401d17d0abf760,38,52),(0x343fad974acec004,39,43),(0x24b3166232f23b9f,39,51),(0x5285fbc3a487986c,39,54),(0x39809e8b78d2675,39,55),(0x1a0a729967d649d4,40,50),(0x5c72c1cb7faa407,40,51),(0x14672f1dfacb37a8,40,52),(0x26b9cd6ff8b5e580,40,54),(0x471bdd2cce20bb52,40,58),(0x158118aa955f8996,41,48),(0x31cc521880efe9330,43,56),(0x1c6f4cdc6e3938e80,43,57),(0x4e3e39d5c5dc12d20,45,56),(0x185c3d82d5ec7ae1c,46,56),(0x17a0d9964e17378e2,46,58),(0x39811d0cd60c58dd8,47,50),(0x2369025315ad94a62,48,54),(0xe7a55361bf801cc,48,58),(0x110b4ceaa503772d0,50,50),(0x1686308bce6845d0,50,55),(0x4386a082faffebb94,50,56),(0x1e5460f94f341f6da,50,58),(0x3315ab847e4c93c68,51,57),(0x18596fec6b31db014,52,54),(0x35ced1d6de304bdf0,52,57),(0x2ac8a74ac0d464648,55,55),(0x4b4fbb1143169384e,55,56),(0x245fe44c89d21a6f6,55,58),(0x1243faba62be0fe98,56,56),(0x15a1cb694d4b5932e,56,57),(0x68cc8cb0fc749b3a0,57,58),(0x32eface61ba293bde,58,58)]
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
theorem conclusion : AffineWireTree.Solves t6318 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6318

namespace W113Vega13.C00.N6319
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6319
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6319.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,92688,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13501330130022408012c02]⟩,⟨2,69760,0x1001010111200,[.raw 2 0x1f7757f 10 0x1350133013006013a02]⟩,⟨2,0x27af0,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b02013901320130022c08]⟩,⟨2,0x1be09,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0x193f5,0x1001010121100,[.raw 2 0x1f7775f 21 0x13501330130060539053714240220061d020d140d]⟩,⟨2,67071,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,43251,0x1001010111002,[.raw 2 0x1f7757f 10 0x1330130012d06013a02]⟩,⟨2,61217,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,85830,0x110001021011,[.raw 2 0x35fdf75 21 0x13702643a019635012a042932240a1d641802930f]⟩,⟨2,13302,0x100100121100,[.raw 2 0x37df75f 10 0x12b020132012e012c06]⟩,⟨2,0x1f92b,0x1101001010021,[.raw 2 0x177ddfd 10 0x12f0201360133013006]⟩,⟨2,25641,0x110101001112,[.raw 2 0x35ddf57 10 0x13a0133013006012d02]⟩,⟨2,29913,0x111101211000,[.raw 2 0x355dd7f 27 0xa38053705350a30142c0820021d041c021804140a091e17013902]⟩,⟨2,1860,0x1000010200111,[.raw 2 0x1ff7fd5 27 0x139020a38053705350a30142c0820021d041c021804140a091e17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6319.length) := [(2574,0,0),(6322,0,1),(6361,0,2),(5612,0,3),(5745,0,4),(6394,0,5),(6282,0,6),(5359,0,7),(4808,0,8),(6115,0,9),(5421,0,10),(6468,0,11),(5933,0,12),(2751,1,1),(5577,1,2),(5284,1,3),(6203,1,4),(5344,1,5),(6046,1,6),(5693,1,7),(7104,1,8),(5693,1,9),(5713,1,10),(5992,1,11),(5483,1,12),(2839,2,2),(6631,2,3),(5820,2,4),(5462,2,5),(5515,2,6),(6282,2,7),(6594,2,8),(5742,2,9),(6608,2,10),(5495,2,11),(6058,2,12),(2753,3,3),(5621,3,4),(5130,3,5),(5970,3,6),(4681,3,7),(7312,3,8),(5657,3,9),(5981,3,10),(7338,3,11),(5971,3,12),(0x249d8,3,32),(0x18b64f,3,35),(53052,3,50),(0xbb290,3,58),(3017,4,4),(6388,4,5),(5899,4,6),(6050,4,7),(4759,4,8),(6011,4,9),(5406,4,10),(5807,4,11),(5856,4,12),(2767,5,5),(5632,5,6),(5818,5,7),(6666,5,8),(5684,5,9),(5605,5,10),(6168,5,11),(5758,5,12),(2928,6,6),(6217,6,7),(6409,6,8),(6000,6,9),(6285,6,10),(5090,6,11),(5901,6,12),(2293,7,7),(6252,7,8),(6008,7,9),(5312,7,10),(7289,7,11),(5980,7,12),(2149,8,8),(6489,8,9),(6687,8,10),(5145,8,11),(6312,8,12),(2852,9,9),(5730,9,10),(5782,9,11),(5568,9,12),(2944,10,10),(6545,10,11),(5724,10,12),(0x10bf8f,10,48),(0x25ba4,10,52),(0x234bfb,10,55),(2206,11,11),(6139,11,12),(2820,12,12),(0x132afd,12,52),(0xf2280,12,54),(0x42d4a,12,55),(68354,14,48),(23130,14,54),(0x488d1,14,55),(0x1a6e6,16,55),(0x42a01,22,36),(0x5496f,22,45),(56805,22,55),(0x4a973,22,57),(0x57949,24,35),(0x7c06b,24,56),(31499,24,58),(0x9554e,29,35),(13005,29,40),(30938,29,44),(0x2874b,29,45),(0x64bde,29,55),(52410,29,56),(0x562f8,29,57),(28339,32,51),(0x6a58a,33,56),(0x918bc,35,48),(0x108048,36,52),(0xc4cb0,36,54),(0xc6ac1,36,55),(0x8b1df,36,56),(27585,38,52),(37592,39,43),(23418,39,50),(24124,39,54),(9618,40,43),(34986,40,48),(19274,40,52),(31638,40,54),(11205,40,55),(3529,41,55),(0xc33c5,43,56),(0x4710d,43,58),(0x8de34,44,50),(0x12ef4d,45,48),(0x2c523,45,55),(0x5a2d1,45,56),(34311,45,57),(0x24b88,46,50),(0x3d8f3,46,52),(0x4aa1d,46,56),(0xb5a1d,48,50),(57916,48,56),(0xdf0d5,49,52),(0x3716d,50,53),(0xa0bae,50,56),(0xd2bcd,51,52),(0x45448,51,54),(0x5def3,51,55),(0x4117e,51,57),(0x1a225,51,58),(0x78931,52,53),(0xfe5b1,52,54),(0xaa323,52,56),(0x1475a3,54,58),(0x1ce253,55,56),(0xc0230,55,58),(0x46814,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(315,![40,-22,-28,7,16,-21,-22,29,40,-13,11,-29,-6]),(509,![7,16,-13,-18,7,-9,-25,-23,-3,25,32,-1,40]),(1022,![13,1,-28,-40,33,18,-6,8,-33,3,-35,-6,-7]),(1561,![1,-19,5,-36,9,-18,5,-32,40,-7,-16,38,-7]),(946,![6,-26,13,20,8,3,-40,1,-21,-18,-6,28,13])]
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
theorem conclusion : AffineWireTree.Solves t6319 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6319

namespace W113Vega13.C00.N6320
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6320
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6320.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,19112,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,33960,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13501330130022408012c02]⟩,⟨2,0x1d212,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,90730,0x1001010121100,[.raw 2 0x1f7775f 23 0x13501330130060538053705320a311424081d0219190f]⟩,⟨2,0x1cd3f,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,9604,0x110021000111,[.raw 2 0x35fdfd5 14 0x131020139013801360134012e0a]⟩,⟨2,0x1d3a5,0x1001120111000,[.raw 2 0x1f5f57f 14 0x139013801360134012e0a013102]⟩,⟨2,86025,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,38193,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x1cc36,0x110101211000,[.raw 2 0x35ddd7f 14 0x139022402230601360134012f06]⟩,⟨2,23022,0x1102001010011,[.raw 2 0x17fddf5 10 0x12f0201390136013406]⟩,⟨2,54150,0x1101001010021,[.raw 2 0x177ddfd 10 0x12f0201360133013006]⟩,⟨2,41767,0x1001010200111,[.raw 2 0x1f77fd5 14 0x1360134012f0601390224022306]⟩,⟨2,75824,0x110101020011,[.raw 2 0x35ddff5 23 0x538053705320a311424081d0219190f01350133013006]⟩,⟨2,52689,0x110001021011,[.raw 2 0x35fdf75 23 0x1370203c2350b2a042902de242821461d01dc1805d50f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6320.length) := [(6177,0,0),(11580,0,1),(13176,0,2),(12805,0,3),(11854,0,4),(11761,0,5),(12371,0,6),(13010,0,7),(12011,0,8),(11774,0,9),(12580,0,10),(12675,0,11),(12154,0,12),(0x384b7,0,55),(6165,1,1),(13340,1,2),(12621,1,3),(11868,1,4),(12579,1,5),(13261,1,6),(11928,1,7),(11867,1,8),(12334,1,9),(11834,1,10),(12791,1,11),(11874,1,12),(5828,2,2),(11715,2,3),(12172,2,4),(12373,2,5),(11305,2,6),(12304,2,7),(12403,2,8),(12394,2,9),(11450,2,10),(12493,2,11),(12246,2,12),(5763,3,3),(12113,3,4),(12514,3,5),(12204,3,6),(11987,3,7),(12604,3,8),(12813,3,9),(12549,3,10),(12040,3,11),(12143,3,12),(0x1ee8e8,3,50),(6151,4,4),(12647,4,5),(13051,4,6),(11520,4,7),(12459,4,8),(12782,4,9),(13334,4,10),(11853,4,11),(12620,4,12),(6191,5,5),(12446,5,6),(12307,5,7),(12188,5,8),(12195,5,9),(11687,5,10),(12330,5,11),(12189,5,12),(5575,6,6),(11987,6,7),(12524,6,8),(12095,6,9),(11663,6,10),(12082,6,11),(13119,6,12),(5816,7,7),(12403,7,8),(12480,7,9),(13754,7,10),(12305,7,11),(13130,7,12),(6133,8,8),(12203,8,9),(12589,8,10),(12178,8,11),(12389,8,12),(5930,9,9),(11980,9,10),(12259,9,11),(12642,9,12),(5949,10,10),(11683,10,11),(11842,10,12),(6392,11,11),(11989,11,12),(5476,12,12),(51260,12,43),(0x1475d3,12,55),(81389,13,48),(0x40a17,14,55),(99803,21,54),(19541,21,55),(0x34daa,22,55),(0x19e50,25,48),(65396,25,56),(0x63774,29,35),(0x40d87,29,44),(41281,29,45),(68562,29,54),(0x6bb7b,29,55),(0x3efbc,29,56),(48595,31,55),(0x8b762,32,48),(81496,32,54),(0x4fc26,32,56),(0x42f01,33,54),(0xa5836,33,56),(0x69abc,35,36),(0x1489d8,35,43),(0x6517b,35,48),(0x2873e6,35,51),(0x7e149,35,57),(0x9ddef,36,45),(0xa3ba4,36,48),(0x21cf88,36,51),(0x1193c1,36,52),(71901,36,53),(0x299f7e,36,54),(0x2693b8,36,55),(0x40143,36,56),(0x323f49,36,57),(0x1d73f,37,48),(2766,38,52),(2056,39,50),(11586,39,51),(504,40,52),(2773,40,55),(17142,42,54),(56205,43,46),(69867,43,54),(0x2f13f,43,56),(0x11c12e,44,50),(0x129bc1,44,55),(0x6dd94,44,57),(0x344b7,45,45),(0x19e925,45,48),(0xaf0f3,45,52),(0x56093,45,56),(0x107103,46,52),(45729,46,55),(0x364d5,47,56),(0x610d8,48,50),(0x8007a,48,54),(0xe0d43,48,56),(77963,50,52),(20944,50,54),(0xdc813,50,56),(0x14c622,51,52),(0x147e39,52,54),(0xf5f4a,52,56),(0x7263d,52,57),(64922,53,56),(0x1d844,54,54),(0x274ea,55,55),(0x8dce5,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(473,![14,9,-6,-16,-21,12,-9,-40,4,11,33,2,32]),(184,![14,-37,-19,4,14,-17,-8,24,11,-2,40,-24,6]),(1471,![21,29,-37,-13,19,-2,-40,8,10,-2,-25,-7,7]),(698,![20,-1,-15,-32,-10,8,24,0,9,31,0,-8,-40]),(119,![40,-3,23,-5,-39,-18,-23,22,-8,-13,1,28,-9])]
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
theorem conclusion : AffineWireTree.Solves t6320 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6320

namespace W113Vega13.C00.N6322
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6322
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6322.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1dac176,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x29c6bda,0x1001020111000,[.raw 2 0x1f7f57f 21 0x139023c31012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x18a82a0,0x1001010121000,[.raw 2 0x1f7777f 27 0x13902233514322331052f052b012a28241e21101d021904135f17]⟩,⟨2,0x883a20f,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0xd5ea8e6,0x1101001010021,[.raw 2 0x177ddfd 10 0x12f0201360133013006]⟩,⟨2,0xed89708,0x1001010121100,[.raw 2 0x1f7775f 31 0x13501330130060f37053605320a310a2f052d46240a230220101d020d3c17]⟩,⟨2,0x868850f,0x100100111200,[.raw 2 0x37df57f 8 0x12b020138020c04]⟩,⟨2,0x3405ae3,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013302]⟩,⟨2,0x16ba038,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x213cd86,0x10110101120,[.raw 2 0x3dd775f 10 0x1360133013006012f02]⟩,⟨2,0x734b57,0x10110121100,[.raw 2 0x3dd775f 27 0xa390538053605330532052d0a240420021f021d02180f17012f02]⟩,⟨2,0x1429f0d,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c31012a012946240a210a1f0e1b0a187811013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6322.length) := [(21537,0,0),(45765,0,1),(43326,0,2),(42440,0,3),(43090,0,4),(43485,0,5),(41914,0,6),(44477,0,7),(41991,0,8),(43222,0,9),(43836,0,10),(44173,0,11),(44043,0,12),(21858,1,1),(42355,1,2),(42339,1,3),(43809,1,4),(42619,1,5),(42849,1,6),(43332,1,7),(43597,1,8),(44289,1,9),(44649,1,10),(43028,1,11),(44668,1,12),(21613,2,2),(43272,2,3),(43250,2,4),(43806,2,5),(44686,2,6),(43343,2,7),(44751,2,8),(44393,2,9),(43224,2,10),(42587,2,11),(43270,2,12),(20553,3,3),(43118,3,4),(43874,3,5),(45282,3,6),(43001,3,7),(45395,3,8),(46445,3,9),(42182,3,10),(42207,3,11),(44034,3,12),(21549,4,4),(43694,4,5),(43616,4,6),(43927,4,7),(43696,4,8),(43694,4,9),(43266,4,10),(43313,4,11),(43437,4,12),(21795,5,5),(44088,5,6),(42998,5,7),(44111,5,8),(43648,5,9),(43108,5,10),(43449,5,11),(43163,5,12),(22094,6,6),(43199,6,7),(43360,6,8),(42430,6,9),(42714,6,10),(43997,6,11),(42519,6,12),(21545,7,7),(43543,7,8),(43960,7,9),(43993,7,10),(43394,7,11),(44129,7,12),(21246,8,8),(41835,8,9),(43032,8,10),(44455,8,11),(42379,8,12),(20188,9,9),(43906,9,10),(44917,9,11),(42384,9,12),(21775,10,10),(43779,10,11),(44149,10,12),(21261,11,11),(44010,11,12),(21843,12,12),(0xae1d11,12,29),(0x5b4a9a39,12,43),(0xbea31f7f,12,54),(0x8b48d5c9,12,55),(0x99407c98,12,57),(0x7a04d98,14,52),(0x1847739b,16,52),(0x1fb68e29,20,35),(0x12667351,21,52),(0x44aa701,22,35),(0x2b953fa4,22,36),(0x474991ee,29,35),(0x2960d5ed,29,36),(0xeebc5,29,40),(0x10720b23,29,45),(0x141ac23a,32,36),(0x4a8b5ba,32,43),(0x215d7199,32,57),(0x116f5f87,33,35),(0x6ee55cc,34,55),(0xad5420de,35,43),(0x354c0e7b,35,47),(0x3442d97,35,50),(0xf2ff56,35,51),(0x1e5f3368,35,55),(0x9903a379,35,56),(0x22b1736,35,57),(0x6948573,36,39),(0xcb02f3ae,36,43),(0x3806a17e,36,50),(0x38fbe19e,36,51),(0xdb4e2171,36,52),(0x4f646a96,36,55),(0x2b24cf59,36,56),(0x2058af4d,36,57),(0x7cdcd67,37,48),(0xcd9587,37,52),(0xa19309,38,52),(0x1a12fb,39,47),(0x2e9739f,39,50),(0x1cd090,39,52),(0x1f7182f,39,54),(0x3c34b2,39,55),(0x3d10da2,39,56),(0x3ad59c,40,47),(0x33c44c6,40,48),(0x4f8af6,40,50),(0x1dc5e4d,40,54),(0x2e565bd,40,55),(0x93c630,40,56),(0x35acf7,42,57),(0x154a5490,43,49),(0x10cc7ddc,43,50),(0x157a3d43,43,55),(0xa054122,43,57),(0x2029f600,45,48),(0x4d6925b,45,57),(0x1a946e65,47,50),(0x6b421b2,47,51),(0x22f64efe,47,57),(0x5996053,48,51),(0x8cabd57d,49,52),(0x22e37f2e,50,52),(0x8093bf6,51,55),(0x2709e444,52,52),(0x18f33d0,52,53),(0x34975e77,52,54),(0xc8e6e35e,52,57),(0x4bf48de9,53,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x44b78,![21,1,2,38,-1,-6,-10,5,-4,-40,7,14,-14]),(0x383a7,![22,40,-36,-4,-17,9,-26,8,1,-5,29,-11,23]),(0x275b9,![40,-8,-35,-19,-7,-4,-1,9,23,17,32,-33,-1]),(0x11e385,![30,16,-3,-6,20,-23,-18,-17,-26,-1,7,20,40]),(0x5c16c,![7,-40,13,-6,30,0,2,-30,15,16,-12,1,-4]),(0x11dbed,![40,5,-20,-16,-3,-3,-10,-8,8,11,8,0,2]),(0xa9fa9,![14,40,-15,20,-25,3,-8,32,-31,-31,3,15,-29]),(0x8876e,![40,28,-32,-24,-8,-11,-32,24,-7,0,40,-16,8]),(0x5630f,![23,-18,-9,-35,2,-11,18,-20,29,40,-16,-6,20]),(0x3e033,![38,-18,11,27,39,-19,-11,-40,-19,-13,16,17,20])]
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
theorem conclusion : AffineWireTree.Solves t6322 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6322

namespace W113Vega13.C00.N6324
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6324
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6324.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xfe09bbb,0x1101001010021,[.raw 2 0x177ddfd 10 0x12f0201360133013006]⟩,⟨2,0x1bd815f,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x128ddb0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x65ffae2,0x100100111200,[.raw 2 0x37df57f 8 0x12b020138020c04]⟩,⟨2,0x72b8811,0x1001010121100,[.raw 2 0x1f7775f 27 0x135013301300605390a370536052f052d1e240220061d020d1e13]⟩,⟨2,0x35326d0,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201390133013006]⟩,⟨2,0x267033f,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13501330130022408012c02]⟩,⟨2,0xf6702,0x10110101120,[.raw 2 0x3dd775f 10 0x1360133013006012f02]⟩,⟨2,0x138ba78,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x899c584,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0x3c9b37d,0x112010000111,[.raw 2 0x35f7fd5 10 0x13a012c012b06013002]⟩,⟨2,0xe2f7e6,0x110101020011,[.raw 2 0x35ddff5 27 0x5390a370536052f052d1e240220061d020d1e1301350133013006]⟩,⟨2,0x2cb3955,0x1012010000111,[.raw 2 0x1df7fd5 10 0x13a020130012c012b06]⟩,⟨2,0xf468cd,0x110101000211,[.raw 2 0x35ddff5 10 0x1390201350133013006]⟩,⟨2,0x2998137,0x110101001112,[.raw 2 0x35ddf57 10 0x1390133013006012d02]⟩,⟨2,0xa66c7a,0x110101201110,[.raw 2 0x35ddf57 30 0x5f3941371e363c30412b0427322304200e1e02191016021301a519012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6324.length) := [(0xc57bb,0,0),(0x18b3e8,0,1),(0x18b413,0,2),(0x18b5d3,0,3),(0x18b1b8,0,4),(0x18b3fe,0,5),(0x18b5da,0,6),(0x18b256,0,7),(0x18b09c,0,8),(0x18b220,0,9),(0x18af5c,0,10),(0x18b32a,0,11),(0x18b41a,0,12),(0xc5835,1,1),(0x18b2dd,1,2),(0x18b1d5,1,3),(0x18b468,1,4),(0x18af90,1,5),(0x18b170,1,6),(0x18b18c,1,7),(0x18b4ea,1,8),(0x18b4a8,1,9),(0x18b4c8,1,10),(0x18b32a,1,11),(0x18b246,1,12),(0xc5798,2,2),(0x18ae50,2,3),(0x18b363,2,4),(0x18b31c,2,5),(0x18b2ef,2,6),(0x18b1cf,2,7),(0x18b5b5,2,8),(0x18b458,2,9),(0x18b583,2,10),(0x18b1d7,2,11),(0x18b1b9,2,12),(0xc5686,3,3),(0x18b435,3,4),(0x18b194,3,5),(0x18b1a1,3,6),(0x18b15f,3,7),(0x18b749,3,8),(0x18b570,3,9),(0x18b771,3,10),(0x18b127,3,11),(0x18b175,3,12),(0x2ef4c61e,3,36),(0xc58f9,4,4),(0x18b3e9,4,5),(0x18b364,4,6),(0x18b334,4,7),(0x18b0ed,4,8),(0x18b15a,4,9),(0x18b17a,4,10),(0x18b252,4,11),(0x18b3c0,4,12),(0xc57e8,5,5),(0x18b124,5,6),(0x18b223,5,7),(0x18b51b,5,8),(0x18b4e2,5,9),(0x18b448,5,10),(0x18b422,5,11),(0x18b0e7,5,12),(0xc5778,6,6),(0x18b3e6,6,7),(0x18b378,6,8),(0x18b262,6,9),(0x18b52a,6,10),(0x18b264,6,11),(0x18b1ec,6,12),(0xc58df,7,7),(0x18b458,7,8),(0x18b47f,7,9),(0x18b2d4,7,10),(0x18b372,7,11),(0x18b184,7,12),(0xc574d,8,8),(0x18af71,8,9),(0x18af62,8,10),(0x18b2ce,8,11),(0x18b4b6,8,12),(0xc57e8,9,9),(0x18b0a2,9,10),(0x18b250,9,11),(0x18b41f,9,12),(0xc5780,10,10),(0x18b2ec,10,11),(0x18b504,10,12),(0xc5971,11,11),(0x18b16a,11,12),(0x85b9bca6,11,55),(0xc5a1d,12,12),(0xf151549d,12,43),(0x38757ee,12,45),(0x81dc4258,12,54),(0x923742d3,12,58),(0xf73ab3,14,55),(0x78a92ec,18,55),(0x4e1b2f5,20,57),(0x1ff6a1d9,24,35),(0xe265a22,29,35),(0x2a83a301,29,36),(0xb9bac72,29,44),(0x9af899d,29,57),(0x4401813c,34,36),(0x98c150f,34,45),(0x1ed29380,34,54),(0x2097aa96,34,55),(0x45861e1,34,58),(0x3acc8825,35,54),(0x40d9d6dd,35,55),(0x5156a56,36,39),(0x27cadf6,36,40),(0xbc0c9fe,36,43),(0x12f615ee,36,44),(0x6f1883c3,36,51),(0x991c3313,36,52),(0xfe0d92,38,43),(0x64210a,39,43),(0x5338896,39,52),(0x2c4e0bb,39,54),(0x427f254,39,56),(0x15ef30a,39,58),(0x60d2ca,40,43),(0x43ced67,40,48),(0x156d21,40,52),(0x1978a02,40,54),(0x1cfc85d,40,55),(0x16315f9,40,58),(0x26c2e76,42,55),(0x87fe63e,44,45),(0x2f6735e6,44,52),(0x102eeeba,44,54),(0x2894ae66,44,55),(0x2d9b83b9,44,58),(0x49f51e82,45,45),(0x52fc4fa,45,47),(0x3148ccb8,45,48),(0x353e11b7,45,52),(0x2f91703f,45,55),(0x4282801a,45,57),(0x3c284e58,45,58),(0x1287941f,47,50),(0x86d45a9,47,54),(0x287b5c17,47,55),(0x17c6b88,47,58),(0x27f081b6,50,51),(0x2137ceb,51,51),(0x4c85b490,51,52),(0x44579410,51,55),(0x7dc2ff6,51,56),(0x2f35a3f8,51,57),(0x1a4ad9cf,51,58),(0x2533abe5,52,53),(0x2bbb26ca,52,54),(0x1153e3d6,52,55),(0xda012cf,52,58),(0x3b03b909,54,57),(0x10becd35,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1e89be6,![2,-3,-2,4,-3,0,4,4,1,1,1,-4,-2]),(0x1fd85f,![1,10,0,12,6,-13,0,-13,5,2,15,-23,40]),(0x340a3,![25,-18,-24,-40,14,-19,-15,-9,35,24,34,-4,-15]),(0x804bc8,![1,-3,4,3,1,-4,-4,1,-1,0,0,2,0]),(17712,![13,-34,40,31,10,-39,-37,9,-5,-1,5,18,-3]),(68511,![34,18,-6,-10,-8,22,-40,32,-19,-33,18,-19,3])]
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
theorem conclusion : AffineWireTree.Solves t6324 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6324

namespace W113Vega13.C00.N6325
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6325
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6325.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x3b797,0x1101001010021,[.raw 2 0x177ddfd 10 0x12f0201360133013006]⟩,⟨2,48584,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1fb66,0x1001010121100,[.raw 2 0x1f7775f 27 0x135013301300605390a370536052f052d1e240220061d020d1e13]⟩,⟨2,71646,0x100100111200,[.raw 2 0x37df57f 8 0x12b020138020c04]⟩,⟨2,47773,0x1001010111002,[.raw 2 0x1f7757f 10 0x1330130012d06013902]⟩,⟨2,30813,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,3437,0x110010001112,[.raw 2 0x35f7f57 10 0x1330201390130012d06]⟩,⟨2,0x1ed4e,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,46809,0x110101020011,[.raw 2 0x35ddff5 27 0x5390a370536052f052d1e240220061d020d1e1301350133013006]⟩,⟨2,8117,0x110020001111,[.raw 2 0x35fff55 12 0x1330201350130012c022408]⟩,⟨2,81103,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13501330130022408012c02]⟩,⟨2,12626,0x1011010200111,[.raw 2 0x1d77fd5 35 0x1fa39323601fa351932192f322d012a092932220a1d01e6160a15140e058a1b013a02]⟩,⟨2,42027,0x1011012000111,[.raw 2 0x1d77fd5 8 0x138020c04013a02]⟩,⟨2,2200,0x110101000211,[.raw 2 0x35ddff5 10 0x1390201350133013006]⟩,⟨2,65418,0x110101211000,[.raw 2 0x35ddd7f 14 0x13a0132012c0601360134012f06]⟩,⟨2,39660,0x110101001112,[.raw 2 0x35ddf57 10 0x1390133013006012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6325.length) := [(829,0,0),(2228,0,1),(1050,0,2),(728,0,3),(1391,0,4),(1680,0,5),(771,0,6),(1459,0,7),(1383,0,8),(1220,0,9),(1300,0,10),(1206,0,11),(1692,0,12),(170,1,1),(390,1,2),(1210,1,3),(603,1,4),(1608,1,5),(1803,1,6),(2283,1,7),(2151,1,8),(1970,1,9),(2870,1,10),(522,1,11),(674,1,12),(1051,2,2),(2214,2,3),(877,2,4),(953,2,5),(2213,2,6),(1849,2,7),(1298,2,8),(1498,2,9),(1376,2,10),(1500,2,11),(970,2,12),(1234,3,3),(1175,3,4),(1079,3,5),(1639,3,6),(1137,3,7),(1140,3,8),(1248,3,9),(992,3,10),(1974,3,11),(1402,3,12),(0x7c9be,3,50),(1072,4,4),(1333,4,5),(1876,4,6),(926,4,7),(1620,4,8),(1635,4,9),(1737,4,10),(1313,4,11),(1131,4,12),(821,5,5),(1099,5,6),(1394,5,7),(1539,5,8),(1463,5,9),(1686,5,10),(1168,5,11),(1441,5,12),(653,6,6),(936,6,7),(829,6,8),(1014,6,9),(301,6,10),(1949,6,11),(1765,6,12),(910,7,7),(999,7,8),(1061,7,9),(819,7,10),(1389,7,11),(1695,7,12),(608,8,8),(1217,8,9),(1067,8,10),(1551,8,11),(1746,8,12),(595,9,9),(982,9,10),(1594,9,11),(1708,9,12),(315,10,10),(1734,10,11),(2148,10,12),(0x1fa6d0,10,36),(718,11,11),(988,11,12),(474,12,12),(0x11f734,12,24),(11674,12,29),(0x190c7f,12,43),(0x12ede4,12,50),(39986,12,52),(0x1bae74,12,54),(0x3e5cbf,12,55),(82824,14,36),(0x3e49d,14,55),(60566,16,50),(5679,16,52),(0x23cbe,20,57),(0x2ea42,24,35),(0x38650,24,58),(0x47a53,29,35),(0x9f2d2,29,36),(0x1b44e,29,44),(0x34285,29,45),(0x249b9,29,58),(0x224c71,34,36),(74397,34,54),(0x26dbfc,34,55),(5620,35,36),(0x1c4a4,35,54),(29270,36,39),(0x1e8c9,36,43),(0x6c366,36,44),(0x1c7d9a,36,51),(0x1b5105,36,52),(0x2a8a8,36,53),(4856,39,50),(95820,39,52),(51972,39,54),(40118,39,56),(43800,40,48),(4669,40,54),(15815,40,55),(8469,40,56),(0x6d366,43,58),(0x6e099,44,54),(0x161712,44,55),(0x43c80,45,45),(0x69e73,45,47),(0x6eb00,45,48),(0x3b91c,45,50),(0x1e87f7,45,52),(0x2334e,45,55),(0x221e4,45,56),(0x9e7e2,46,52),(0x39dda,47,50),(0x508c8,47,55),(62292,48,51),(0x29088,50,51),(0x331f0,50,52),(0x11f5ad,50,58),(0x1de606,51,52),(0xaf275,51,55),(0x35028,51,57),(0x73b15,51,58),(0x9acd7,52,53),(0x147b89,52,54),(0x77d90,52,55),(0x4e525,54,57),(0x6da67,55,57),(0x82acd,55,58),(0xd0b7c,56,58),(0x1185bf,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(383,![9,-40,-11,13,-17,-3,24,17,16,15,34,-13,-23]),(152,![22,26,-40,-16,-8,24,-33,-5,18,6,30,-12,7]),(39002,![1,-1,-2,-1,-1,1,0,-1,3,2,4,-1,-2]),(1166,![14,18,-17,-40,18,8,-12,0,-3,-3,-8,-12,9]),(67829,![1,0,2,1,0,-1,-2,-1,1,0,2,-2,4]),(515,![15,16,10,-4,-40,0,-6,37,-4,-4,3,-13,-3])]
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
theorem conclusion : AffineWireTree.Solves t6325 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6325

namespace W113Vega13.C00.N6329
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6329
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6329.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x7e311eef9a82cd45ddcdca82,0x1001010100210,[.raw 2 0x1f777f7 8 0x13802013a020004]⟩,⟨2,0x42a64f4ac0b98d1629349774,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x33f38dc70418dc8591fd0ca0,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013302]⟩,⟨2,0xfe966c6954c65a1382f9d6e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x21bacbe0d61bc4eea25b55e2,0x1001010121000,[.raw 2 0x1f7777f 29 0x13902053623350f321e310a2f052d012a2824202102200e1d04135f19]⟩,⟨2,0x2675b606009c0e41509fb106,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x5abe3029621acd4311d3b948,0x1001020110001,[.raw 2 0x1f7f5fd 16 0x12d02013a013801330130012c02240c]⟩,⟨2,0x1921dfe1594aadfdc8cb74a6,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d02013a020104]⟩,⟨2,0x2e6329cdcb8a16c432e3bf2a,0x110101011201,[.raw 2 0x35ddd7d 8 0x13a020004013802]⟩,⟨2,0x2d62ee5e50d69fad3292c83a,0x1001010101201,[.raw 2 0x1f7777d 10 0x13402013a0136012f06]⟩,⟨2,0x26dbcac2df783dee207552cc,0x10110101120,[.raw 2 0x3dd775f 10 0x1360133013006012f02]⟩,⟨2,0x222a3401d4a4ffe92cff13e0,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x10384be6a343a1e94a1d0f7e,0x110020001111,[.raw 2 0x35fff55 25 0x133020a390f3705300f2e052c052514240620021d02191915]⟩,⟨2,0xe0bf362bcab5497aa665d82,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0x3c4f09a2dab3302a44eeb178,0x100100121100,[.raw 2 0x37df75f 10 0x12b020132012e012c06]⟩,⟨2,0x13ed96ed2f3a5bc317e8e78c,0x10110121100,[.raw 2 0x3dd775f 25 0x1e3a1439233605340a3305320f2d0421021c04172815012f02]⟩,⟨2,0xcd9864e2c5770744e99982,0x110100121100,[.raw 2 0x35df75f 25 0xa39053714331432142b052514220a20081d020e3215012e02]⟩,⟨2,0x198a569e26dead57f84e8c70,0x1101001010021,[.raw 2 0x177ddfd 10 0x12f0201360133013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6329.length) := [(0x7ca24ce3c9d27275bce12ad6,13,50),(0x2e4a7edbb76cfbf7c97a3690,13,57),(0x36a8a1a2015bdbfa76a45408,14,29),(0xf8951ef2867fd048377d303e,14,51),(0x3362855d344fea8ee438174c,15,52),(0xd54908b4f50c9c159c341a8a,16,50),(0xf84aaec38c6588b59a9b69b6,16,51),(0x11897f13b32334f478d1d5bc,16,52),(0x845e83d828c41494b6db82c,18,32),(0x100abfa50c8221f30a268acfc,18,50),(0x266a77941231e46d59c3ae98,18,51),(0x1283282be05d0f45c07bbc0fe,18,57),(0x498c9db17284b00519452348,19,50),(0x48408eb02a44b393d2d4af1c,19,57),(0x40b8413cfb48a1117172829a,20,50),(0x584eaa2c33e1051762360e0,20,57),(0xe73deab7d2161575c346dbc,21,29),(0x2753136fe3a1202de321ca88,22,36),(0x1a8c1eb634d70418b70aa539c,22,57),(0xf24c6be5b3b162e31e7aba,23,40),(0x446d1c13f67f7e2e8c7b2128,23,57),(0x127bb50875c05b20853d1b980,24,35),(0x3bcd891646d1c31d933d0f24,25,29),(0x23c9f1b50af2911e43166fe,25,40),(0x478b077c22c835a7908be684,25,55),(0x23ee3e35573ee5a64453942c,26,36),(0x1763c2666a4b7f1fd27cc0d4,26,50),(0x53a456463c081876a1ba8cf0,26,57),(0x9395291d4499c7fb8784c7fc,27,35),(0x261172d9fc47549c983b125c,27,36),(0x734f8c468aa3d555ea75470,28,32),(0x135f3b77e5fa43ada51ecac50,28,36),(0x7e98e99717e9f2a14751ed3c,29,35),(0x794b4f0a1addd1686d8dbd2,29,39),(0xa6eeb55813406bc309ca790,29,41),(0xa500001694c2e2a1b2b84d4,29,42),(0x1fd5af471d27382a382a74dc,29,47),(0x5882a68e513fbe3b5dd29658,30,55),(0x1be50cd2443b53f29ffdf0c88,31,36),(0x8e966b4ae1794355be0144,31,40),(0x572331048487a88f107a6b34,31,44),(0xb24b54c30a27564c4419f22,31,54),(0xaf483f0d692da36fe4e71846,32,48),(0x2b2b1775fdc96c5457734a520,33,36),(0x2a8102d690c1f803bbbc8fb6,33,50),(0x5e82983a6cf5213b3c89522,35,38),(0x2a4042311c0713b0644c26c8a,35,55),(0x5d83aac1101d412a8322dde7e,35,58),(0x2118edc3ca6b183f943972d8,36,38),(0x26357c18b10092936d7d9c6,36,40),(0xa8f4091d01947779c70882,39,39),(0x3d460f9be5e6e9392c3706f,39,43),(0x15aa295edc548b9588f42875,39,48),(0x5d2a3ba40ff8101e449293c,39,54),(0x19971d63c1498adf754c2f40,39,56),(0xfe10799d48c1f86da9d1020,40,46),(0x9c74ef11dcb0490119ffd63,40,48),(0xcf197c354ca2c7298dbc2d9,40,49),(0x17d0e72aaa84887d871304a,40,52),(0x4206450a03fc8a08f7250d1,40,54),(0xc78994497a9b0d401d4e895,40,58),(0x1260a02047bf93b1663584ec,41,52),(0x2013c6daf6519386169582f9,41,57),(0x1aced695b872c625c1ba5bde,42,52),(0x7d53b7c3ae2ea989197f9f7,42,55),(0xf304263b366b45c426d239f,42,58),(0xe7696c11cd0656a3bcc1d730,43,43),(0x2b2064af195cf6257b92f08d5,47,47),(0x6d4a635dce92ae17edffeb63,47,50),(0xa70f5684833f35e66d98a24b,48,54),(0x21287172a6fe1e1da664b072,49,52),(0x64b563dc5881e37ddc829bdd,50,50),(0x4bfaff4706875f345bde7b23,54,55),(0x16f04245b81aa6011e0ee9cca,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t6329 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6329

namespace W113Vega13.C00.N6330
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6330
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6330.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x254f3b11a893d68e8e0,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x7fe00eff0caf91e180,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x80c00940e8e1de9e1e,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013302]⟩,⟨2,0x8ee402e5043519732a,0x1000120111100,[.raw 2 0x1fdf55f 25 0x143905380f3505340f320a2e0a2b3224081f02112815012c02]⟩,⟨2,0x2b70cb169567652e358,0x1001010121000,[.raw 2 0x1f7777f 29 0x13902053623350f321e310a2f052d012a2824202102200e1d04135f19]⟩,⟨2,0x1b10b15e73839344aa0,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13a02012a012901280127012614214620141a01af11]⟩,⟨2,0x27c01d25f6b0cde66a,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0xe228c8801ba97f148,0x110020001111,[.raw 2 0x35fff55 25 0x133020a390f3705300f2e052c052514240620021d02191915]⟩,⟨2,0xa3ae10bbc7d4ad786a,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0xb7c272a296d16bc432,0x1010010200111,[.raw 2 0x1df7fd5 14 0x13a01320131060130012c012b06]⟩,⟨2,0x6c0d20d4b360a04f7e,0x10110101120,[.raw 2 0x3dd775f 10 0x1360133013006012f02]⟩,⟨2,0x3ef5798ad1754eaf46,0x100100121100,[.raw 2 0x37df75f 10 0x12b020132012e012c06]⟩,⟨2,0xb4cacac20910fd118e,0x1101001010021,[.raw 2 0x177ddfd 10 0x12f0201360133013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6330.length) := [(0x855eefc0ccd3b8a30dac,3,36),(0xadda84d40f313b40f8,12,22),(0xb37e04ad2691468fe8,13,51),(0x260404241fdd6661a2a,13,52),(0x3354ad0cecda50a9b88,13,57),(0x9b08df80e01c5ff5f4,14,29),(0x16da794633db73ab648,14,52),(0x48e1199576993028b0e,14,56),(0x21ac211577c5616854a,15,57),(0x1e551bdaf7e0ac46610,16,50),(0x3437b7aa4cb54b4ed2,16,57),(0x1da8e0d78625e287020,18,43),(0x2e800f6037b8ceefeca,18,57),(0x60c44bcba2291895a4,18,58),(0x27db70d08727bf70f5a,19,50),(0x3065daa342ac2594bce,20,58),(0x2323b145557b87d9798,21,55),(0x2ff7d98613f8880bfd8,21,57),(0x2d4eda3fd44b43900a8,22,50),(0x121cbe259b226f6c82e,22,57),(0x6a6c5347cc714842a70,24,58),(0x28d1f5f629707fd025a,25,48),(0x17ac58caa57604b3018,25,51),(0x1bc940a069de4339e62,26,50),(0x3967072c4895643721a,26,57),(0x2be36bfb1226bde4ad6,28,50),(0x11b8b04f04a11cd8974,29,29),(0x1d29fc536563a9d5210,29,32),(0x1ae3adf7903804aa6,29,40),(0x175776c8ad5972b26e,29,42),(0xf5f440c70442392c52,29,45),(0x5b19e6a097a9b5408a6,29,47),(0xe9918a5635afaf14dfc,29,49),(0x416879fd9a7bce00edc,29,50),(0x98d4cfa81208ef7f9d2,29,58),(0x1b4844fb425c850e48,32,39),(0x68a7c87199d7e859fd4,32,48),(0x9c3fdad2aa41f54ead2,32,55),(0x1592aef03db871e45b2,32,57),(0x30d8ebe8f5d53d2440,33,39),(0x44f1bee90f3c14a70ce,33,50),(0x4a1bbc28de9bb7dd78,33,57),(0x3c544062d252d154414,33,58),(0x55838e00565fbc2eca,35,39),(0xf5dc023de5e514877ca,35,51),(0x491e7bc67abed9af66,35,52),(0x1e30b65921a4bd4b7f8,36,36),(0xf3a96bdecf3acd7ba7e,36,51),(0x20a9e43b6a1fed702680,36,58),(0x15074e5ec2786080138,37,52),(0x182b7eb71da3d5d7cc,39,46),(0x1e454f21b67cfbfad4,39,52),(0x2b9a451867e7f484aa,39,56),(0x889dea3e75e92f9ece,39,57),(0x71b7fdc04ec10a82d,40,50),(0xd54f5f6b16af889d6,40,56),(0x536e3ad598c7c36e14,40,57),(0x31fced9ead17539b46,41,48),(0x872f3a3fd6b88f7a4,41,50),(0x44c2fc182d5808d72d6,43,43),(0x40fe0c257b41c67abe,43,47),(0x7bc28804d499e889027,45,48),(0x779e32079868bac6c4f,47,47),(0xd7c25cca46654fe5107,47,50),(0x40c59be7404790597d,47,51),(0x5e1e1d7065691e03f9c,47,52),(0x7b458f732b67ce42f98,47,56),(0x2f458ecc95c0a266616,47,58),(0xbd85febe6eb34164eb,48,54),(0x137e61d5c90b3755daa,48,55),(0x281d0959a9f332922c6,48,58),(0x8ff28d759f4aef551c2,49,51),(0x7fc1762e31100a46394,49,52),(0x4f1a7dc61e8c8b71802,50,50),(0x90c1014a2fa71c1eff6,50,51),(0xa1b126a9f707fe61ce9,51,58),(0x9eb6ab15c231c4b0017,52,58),(0x98db3d8372d30bfa3a8,54,55),(0xfdec2e09cce8c01dc98,58,58)]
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
theorem conclusion : AffineWireTree.Solves t6330 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6330

namespace W113Vega13.C00.N6334
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6334
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6334.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x34475,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,37820,0x1012010000111,[.raw 2 0x1df7fd5 10 0x13c020130012c012b06]⟩,⟨2,12595,0x110010001211,[.raw 2 0x35f7f75 10 0x1330201390135013006]⟩,⟨2,4626,0x110020001111,[.raw 2 0x35fff55 12 0x1330201350130012c022408]⟩,⟨2,16926,0x100100111200,[.raw 2 0x37df57f 8 0x12b02013c020604]⟩,⟨2,85725,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13c02012b020604]⟩,⟨2,21958,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13c0130012b06012c02]⟩,⟨2,25890,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,65111,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201390133013006]⟩,⟨2,20901,0x1001010111002,[.raw 2 0x1f7757f 10 0x1330130012d06013902]⟩,⟨2,0x264ef,0x1001010111200,[.raw 2 0x1f7757f 10 0x1350133013006013902]⟩,⟨2,60740,0x1101001010021,[.raw 2 0x177ddfd 10 0x12f0201360133013006]⟩,⟨2,12277,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,12151,0x101101210001,[.raw 2 0x375ddfd 18 0x1390130012d012c012b0a013b0133013006]⟩,⟨2,49929,0x110101001112,[.raw 2 0x35ddf57 10 0x1390133013006012d02]⟩,⟨2,86385,0x10110101120,[.raw 2 0x3dd775f 10 0x1360133013006012f02]⟩,⟨2,0x1c4d2,0x1010010201110,[.raw 2 0x1df7f57 18 0x13b013301300601390130012d012c012b0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6334.length) := [(2509,0,0),(4879,0,1),(4373,0,2),(5720,0,3),(4596,0,4),(4593,0,5),(5785,0,6),(5279,0,7),(4946,0,8),(4693,0,9),(5371,0,10),(4095,0,11),(5306,0,12),(2948,1,1),(4722,1,2),(3533,1,3),(4867,1,4),(4338,1,5),(5836,1,6),(4638,1,7),(4407,1,8),(4172,1,9),(5386,1,10),(4806,1,11),(5449,1,12),(2956,2,2),(4953,2,3),(4689,2,4),(5506,2,5),(3958,2,6),(4460,2,7),(4630,2,8),(5157,2,9),(3580,2,10),(5552,2,11),(4685,2,12),(3386,3,3),(4574,3,4),(4067,3,5),(5099,3,6),(4649,3,7),(5854,3,8),(6509,3,9),(3655,3,10),(5587,3,11),(3778,3,12),(0x56f927,3,36),(0x28c14,3,55),(0x15d511,3,58),(2078,4,4),(4063,4,5),(6349,4,6),(5235,4,7),(5940,4,8),(4467,4,9),(6291,4,10),(4151,4,11),(4498,4,12),(2642,5,5),(4398,5,6),(5180,5,7),(5135,5,8),(5636,5,9),(4190,5,10),(5216,5,11),(3837,5,12),(2547,6,6),(3814,6,7),(3879,6,8),(3890,6,9),(4500,6,10),(5536,6,11),(6107,6,12),(2637,7,7),(4184,7,8),(5607,7,9),(4728,7,10),(4672,7,11),(4849,7,12),(2584,8,8),(4336,8,9),(4625,8,10),(5435,8,11),(4717,8,12),(2957,9,9),(4206,9,10),(4118,9,11),(5224,9,12),(3314,10,10),(4530,10,11),(5173,10,12),(2490,11,11),(4879,11,12),(2497,12,12),(0x47fc5,12,43),(0x194c6,13,51),(0x5ccb4,14,51),(0x21d8d,14,56),(27890,15,51),(0x3fb03,21,51),(0x6c5c8,22,36),(0x5d33f,24,51),(0x5ff47,24,59),(0x2311d,25,58),(0x2479f,27,51),(0x58625,29,36),(0x8214d,29,46),(0x3dd0d,29,55),(0x94ee3,29,58),(0x7d053,29,59),(0x4da3c,32,51),(0x32b01,32,56),(17047,33,39),(0x4f81f,33,51),(87782,33,55),(0x70d34,33,58),(0x91c8c,34,46),(0x2e9b1,35,36),(0x44628,35,58),(0x493822,36,52),(0x31b658,36,57),(0x8a251,36,60),(5626,38,56),(10208,38,59),(1357,39,43),(8857,39,46),(37207,39,54),(57279,39,59),(5129,40,46),(21748,40,56),(0x46097,43,43),(0xedbcd,43,47),(0x40c3d,43,48),(9621,43,58),(0x134cc7,43,59),(12030,44,46),(0x127924,44,52),(0x37d0b,44,60),(0x63461,46,47),(0x2487c4,46,59),(50846,46,60),(0x13a04c,47,48),(14645,47,52),(0x7abd4,47,60),(0x10b6d4,48,55),(0xcff62,48,58),(0x51efc,50,56),(0xf5e9f,51,59),(0xf373e,51,60),(38494,52,55),(0x1c6210,52,56),(0x242cd0,52,58),(0x1bc41,54,59),(0x275b7,55,56),(0x8ffd8,56,60),(0x378fc,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(276,![26,-6,-40,-4,-20,40,23,30,-11,-27,-25,5,-19]),(176,![6,2,-22,-37,9,-7,-10,15,6,-1,40,-18,-10]),(434,![15,-27,-16,40,3,-3,-17,23,-1,39,4,-21,-3]),(798,![33,3,-2,-31,-1,-27,5,-8,-7,40,-27,25,-17]),(578,![34,-17,-40,2,-7,19,-6,28,4,-2,-1,-11,-13]),(687,![12,6,-12,13,40,13,-38,-17,-27,-8,-17,14,19]),(471,![2,17,-25,-4,20,-15,22,-4,-1,-32,40,-13,21]),(1625,![40,26,-11,-29,-8,-34,31,0,-34,38,-25,9,18]),(1763,![17,-12,-7,40,10,-21,21,-21,25,-2,-13,19,-9])]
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
theorem conclusion : AffineWireTree.Solves t6334 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6334

namespace W113Vega13.C00.N6335
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6335
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6335.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x93e29e63e538bea0d27ae18,0x1001010200110,[.raw 2 0x1f77fd7 10 0x13802013c020a020006]⟩,⟨2,0x6b903fb1853d47e2106e16,0x110020001111,[.raw 2 0x35fff55 29 0x13302193c0a3b28370f360f30322e012801260a240420061d04194b19]⟩,⟨2,0x221a7dd07ad14f9fb4c4cbe,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0x62733163fabcae057d03658,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x14737796b420e828450b336,0x110010001121,[.raw 2 0x35f7f5d 23 0x13302053c0a3b0f381430052e0a240221061d02131913]⟩,⟨2,0xe074642de3ce2c41bcc92c,0x1011010200111,[.raw 2 0x1d77fd5 26 0x373b3735372d052a16211c1d061a48160615060f01fa15013c02]⟩,⟨2,0x3f466f810e13456a912430a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1711b7c4f2c37bf7c548884,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201390133013006]⟩,⟨2,0x1f1045c5578584f6418eee4,0x1001010111002,[.raw 2 0x1f7757f 10 0x1330130012d06013902]⟩,⟨2,0x31b84396814fc639c6f866e,0x1000120111100,[.raw 2 0x1fdf55f 27 0xf3c053b0a3505340a330a320a2e1e24021f08180a0c2317012c02]⟩,⟨2,0x5d09ef80286927d2b4a2ece,0x1001010111200,[.raw 2 0x1f7757f 10 0x1350133013006013902]⟩,⟨2,0x39e1ff40da3a66b58a0b916,0x1201001010011,[.raw 2 0x1f7ddf5 12 0x12f02013c01370133020a08]⟩,⟨2,0x2d45dafeafad3d6698f80f8,0x110101000112,[.raw 2 0x35ddfd7 10 0x1390201330130012d06]⟩,⟨2,0x9529bf71cb398817a2974,0x110101000211,[.raw 2 0x35ddff5 10 0x1390201350133013006]⟩,⟨2,0xa7b1be96c79132438ba056,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x82d0e83d19bdf834b85e70,0x1001121110000,[.raw 2 0x1f5d5ff 29 0x193c0a3b28370f360f30322e012801260a240420061d04194b19013302]⟩,⟨2,0x250470e8668f0aff3559ef4,0x101101210001,[.raw 2 0x375ddfd 33 0x373c0f390f352834192d0a2b012a04201a1d041b041904124b19013b0133013006]⟩,⟨2,0x162b087bee9da67500e539a,0x1101001010021,[.raw 2 0x177ddfd 10 0x12f0201360133013006]⟩,⟨2,0x2be30d72e05cc64ae6b3cb8,0x10110101120,[.raw 2 0x3dd775f 10 0x1360133013006012f02]⟩,⟨2,0x15f48031d80d6df8c143098,0x1010010201110,[.raw 2 0x1df7f57 33 0x13b0133013006373c0f390f352834192d0a2b012a04201a1d041b041904124b19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6335.length) := [(0x4cf747a2dd95657eb909a8,3,38),(0x49dcd1786b54755cfb9083c,12,33),(0x63621aac72d5d651632ac0,13,22),(0x724bb36f9998b1969c1b81c,13,48),(0xde037be2e90c3200aa42294,14,51),(0xb1b4b4ebfd513ef3bff61ba,15,50),(0x3921ea97b5256d6899188e,15,51),(0x209f64a5986ae72f0708120,15,52),(0x9d86eb3b18ba66d09f75af4,16,50),(0x111059976ea26cfb8e1b0d4,16,51),(0x6986d8ac41c420ad5c7107a,17,59),(0x5b995f24e2a69e19e79792c,22,24),(0x6260ec5110a1f72a20ba8d4,22,46),(0xc39bc6469e989e81684ea4e,22,58),(0xc0c509a905ae8c32877a19c,24,47),(0x1599667bdbb4b1fc83845802,24,48),(0xbf577bd0569201f5eb3a154,24,59),(0xda4ff33d5b103b603065dd2,24,60),(0x13fa5ad346d0bd47ec2e9ec,25,29),(0x2045480a565606b3fa90eb6,25,44),(0x50be5a7856d91527596294c,25,55),(0x1e96d7640da033af7bf432e,25,58),(0x107c56fb62d41f902509a160,26,51),(0xe00e961c4651e1a02ddc94,26,58),(0x95f65120b1c6d3eda5b0d96,26,59),(0xf5fd6a4febdc1a826dcba9a,27,59),(0xb27c6bae545f1683e340428,28,36),(0x657d8f1fbb9eb183e17b20c,28,60),(0x97be7884f83ff80ee509e6,29,38),(0xf3f2152a790e1e9d21afbc,29,40),(0xeba29f0d5fd586df5d40cc,29,45),(0x11c0db4770cc5dbc16ac94c,29,46),(0x9652b8b6612e1bd33d8633a,29,47),(0x8431233f51146a81c449efc,29,48),(0x3c68dafd5552f49c5d69410,31,31),(0x491ae3f5f592eab35a47f40,31,36),(0x704a06b0537f9663813eec6,31,51),(0x1eff4f68976b27fce64559a,31,55),(0x630b04039e9525517e1f222,31,57),(0x6a14d889a22b6a81fb6284,32,36),(0x1095d81fd81e9258afadb2c,32,40),(0x12874e84e33047032e0ee162,32,60),(0x2c531c2f0fe98fcbb66a6,33,39),(0xab4d3f9780dfd10ec0e05f8,33,55),(0x103b3c945d9b127156aec452,33,59),(0x4571db1c0558abdca07e60,36,39),(0x4c474561fdc093ac982fa4,36,42),(0xb5ad1b4d01ec94cdb2a004,38,51),(0xcf0ffef4ca26a2a30d88a1,38,57),(0x612b4b4d559a5689a6b8d3,38,60),(0x12143116db66dcc95686ec3,39,46),(0xbc1cda5e5efe2913e07ee0,39,56),(0x8c27b28e29923b36abe7db,39,59),(0x2ca3be5e816e6ffdf18561,40,45),(0x13a27efeac614f6815d1d31,40,46),(0x3160f123f1278852d35ded0,40,52),(0x24e651701c779f2d6b9702,40,60),(0x15d0646f52f988a3f4d4cc0,41,52),(0x7c7a4c1a89a2ccfb1fec4c,42,51),(0x86a5ba902350608491b0516,43,43),(0x5f7b746955826b9ccffcf54,43,50),(0xf941d274834259e70b46511,45,45),(0xc566cc55cbd6a8080285842,46,58),(0x3a58bab70d46a616c1fe50e3,47,47),(0x1ed57a819378a2030727c1dc,47,50),(0xe47b8bd2de9a95ff2dc56a7,48,58),(0x32def911e6163ffd8d55e9c8,52,60),(0x108c6787c0798b3513d022b4,54,55),(0x150207dfddeccff00c29da89,55,57),(0xa72ab6e1361bae461732cfe,55,60),(0x207542d0c702c6146dd76c65,56,56),(0xcff0188b95db89f95960fa1,58,58)]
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
theorem conclusion : AffineWireTree.Solves t6335 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6335

namespace W113Vega13.C00.N6336
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6336
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6336.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xa30f8677076c8bcd50cf6,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201390133013006]⟩,⟨2,0x74397505f4bf4da93600,0x1001210111000,[.raw 2 0x1f7757f 12 0x13b013a0138022408013902]⟩,⟨2,0x275a002c15e3a2f5898bc,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xd97f3a1f17791f398da4,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13b0138013206012c02]⟩,⟨2,0x1f071d26c3e2707deb460,0x1001010111200,[.raw 2 0x1f7757f 10 0x1350133013006013902]⟩,⟨2,0x49202e4de74090c7dd54c,0x1001010200110,[.raw 2 0x1f77fd7 14 0x13802013b0132012c022402230a]⟩,⟨2,0x660a261330e5b6282370,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2efd3a2e2e0dab27ff040,0x1001010100210,[.raw 2 0x1f777f7 10 0x13802013b0132013106]⟩,⟨2,0x310081b215883ca9a991e,0x1002010100110,[.raw 2 0x1ff77d7 10 0x13802013b0132012c06]⟩,⟨2,0x2b7060caaa66ed1da1ae0,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0x46822b3ec1257dd7f57e2,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x26f574ddbdbd2369bb00,0x110010001211,[.raw 2 0x35f7f75 10 0x1330201390135013006]⟩,⟨2,0x145695ad99efc87c8af6,0x110020001111,[.raw 2 0x35fff55 12 0x1330201350130012c022408]⟩,⟨2,0x15a711460dd58fea920a4,0x110101011201,[.raw 2 0x35ddd7d 10 0x13b0132013106013802]⟩,⟨2,0x61c391fdc0c9106e8e8b6,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x95923fe666324fca4aec,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013302]⟩,⟨2,0x2a8966fd5eacf730ae0e8,0x112101011001,[.raw 2 0x35ddd7d 10 0x13b0132012c06013802]⟩,⟨2,0x40ca8a06045e9b9ddd2fe,0x1101001010021,[.raw 2 0x177ddfd 10 0x12f0201360133013006]⟩,⟨2,0x3090ffac66caf56628164,0x100100121100,[.raw 2 0x37df75f 10 0x12b020132012e012c06]⟩,⟨2,0x260df342e7d3db1f31cbc,0x10110101120,[.raw 2 0x3dd775f 10 0x1360133013006012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6336.length) := [(0x3927aa76b6996113bbd474,12,46),(0xe6ae22938ebee72d1a98e,14,51),(0x42b08e3fdb4b99cb5c0b0,14,54),(0x128a663dafaba91aed1d72,16,50),(0xb2824980cc904c991551c,16,51),(0xee5321a5ba510d78b6388,16,59),(0x1af9eb1f7680d852eab1e,18,45),(0x103787a71853e10704dc72,18,58),(0x340de8c26d1fe679070ec,18,59),(0x29bc3da03c9e4b318ae9e8,22,36),(0x43df471bfa6f097090970,22,53),(0x22c59e0ea07ecda9e603cc,22,58),(0x89047c7d4279eee9c0fdc,23,36),(0x10e77338854aaf1ba1b678,24,36),(0x4dbe7087b1c1cc0e6a70,24,39),(0x9cad1e55031be6364734e,25,55),(0x693f9b689f41e87609e74,26,47),(0x121aa5b03836cc95ca384,26,51),(0xff9bebdcaba5f933c9e04,28,36),(0x9d2ab18c24d115b3b5166,28,45),(0x406666d7876a5b33f9e4,29,40),(0xc1a92b81c98d8dcbd8126,29,46),(0x36f98c205be58dd97aa78,29,47),(0x2e058f27475bfe7659a5e,29,49),(0x5b69a2daaeb070f1c65bc,31,36),(0x4ca06bab6ab92f42d1e0e,31,55),(0x9246039c6dcb09677a07c,32,36),(0x9472180334d77c8276c6,32,40),(0x16a0b54748da431d5c4e0,32,50),(0x11cc069d2ef35c609cc010,33,36),(0x1bb1bd3479cb063305699a,35,45),(0xd91d317429a4b6bf582b0,35,50),(0x7968fea48af704275ba008,35,53),(0x306208e8cfa47552a0b31e,35,55),(0x574ee855c1ede269e63586,35,59),(0x3f5524e3defaeb1aa7c78c,36,52),(0x1b4e4836fadf8842ece9a,38,57),(0x8987ab97632b3a0f47e6,39,46),(0x8881efef3d8760ef40b4,39,48),(0x9c7c47d332cce8c2ec8e,39,50),(0x5bcfc223a09df11a8b33,39,54),(0x70289c4dcaaa0685fd5a,39,58),(0x54fca8ab46105e301ab5,39,59),(0xf378994b43e1496d7b2f,40,45),(0xb9da93bf6e6aa5d61bcc,40,48),(0x10cd635f9ce21c8244f7,40,50),(0xc3fc34ef06914b2064e4,40,54),(0xbedb0fd8aeba3e80b14a,40,58),(0x698cb083150b343baf68b,43,43),(0x187017d0c844fcfac4d4b4,43,48),(0x253de6669e5de3c9fdb412,43,50),(0x2abe759a30f0eeac279a6,43,52),(0x10a572c82807b8d8707a4,43,56),(0xfd6aaf0db3bb2348d2fb4,44,44),(0x5516fc960de753b1c72a6,44,57),(0x6976e62c80bee244ce014,45,45),(0x2e9edb07261a62e38a87d,45,52),(0x133b65d297a9d5af522c1b,46,51),(0x23b82c2523ddc6ba5fdd4f,47,47),(0x4368ee106da2dfff39ae5a,47,50),(0x12d4e1ea7d6790c4f096e4,47,58),(0x15d537ca7b028d3b859692,47,59),(0x27a19ed183afebb6dba3d,48,55),(0x3a97a4ce50162c2fd5b57c,48,58),(0x663fa816c0c6c76956235,49,57),(0x4d0230883bf01ba6b9235,50,58),(0x117a358cc8a93d9de62707,51,51),(0x15efa894eb1b387afb15c,51,56),(0x35de6a40aa4bbc43d9f94,53,57),(0xac24344d6b2c7f2f3f799,54,55),(0x3b91a2b74e01f2f15fb742,56,56),(0x9f7c9eb164c097c6edf31,57,58)]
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
theorem conclusion : AffineWireTree.Solves t6336 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6336

namespace W113Vega13.C00.N6340
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6340
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6340.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x4702bd,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1350224020306012c02]⟩,⟨2,0x6f8388d,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13b0130012b06012c02]⟩,⟨2,0x305246,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x9fcf40a,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x860cac9,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020139020304]⟩,⟨2,0x4b77f1,0x1011011000211,[.raw 2 0x1d75ff5 10 0x13b0131013006012b02]⟩,⟨2,0x82eccc9,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1f4c005,0x1001010111200,[.raw 2 0x1f7757f 8 0x135020304013902]⟩,⟨2,0x2ca7799,0x1010010201110,[.raw 2 0x1df7f57 25 0x13c02053a0537052d052c052b0220021d021c021902120f15]⟩,⟨2,0x7eaba98,0x1010010101120,[.raw 2 0x1df775f 29 0x13c020a3a05380530052f052e052d0a2c0a2b0a24081d021814031919]⟩,⟨2,0xa1dc16,0x1012010000111,[.raw 2 0x1df7fd5 10 0x13b020130012c012b06]⟩,⟨2,0x1a965b3,0x1011010000211,[.raw 2 0x1d77ff5 10 0x13b0201310130012b06]⟩,⟨2,0x349a080,0x101101010021,[.raw 2 0x375ddfd 29 0xa3a05380530052f052e052d0a2c0a2b0a24081d021814031919013c02]⟩,⟨2,0x30e6d8b,0x110101001112,[.raw 2 0x35ddf57 8 0x139020304012d02]⟩,⟨2,0x405f6da,0x1101001010021,[.raw 2 0x177ddfd 8 0x12f020136020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6340.length) := [(91456,0,0),(0x2c7fc,0,1),(0x2cb38,0,2),(0x2ca5a,0,3),(0x2c974,0,4),(0x2c9bd,0,5),(0x2c7c7,0,6),(0x2cbc8,0,7),(0x2ce0f,0,8),(0x2ca2c,0,9),(0x2ca39,0,10),(0x2c8b8,0,11),(0x2c9a9,0,12),(91296,1,1),(0x2cc80,1,2),(0x2ca22,1,3),(0x2cb80,1,4),(0x2cb55,1,5),(0x2c847,1,6),(0x2c782,1,7),(0x2cc25,1,8),(0x2c728,1,9),(0x2cb15,1,10),(0x2cbda,1,11),(0x2c909,1,12),(91394,2,2),(0x2c9f0,2,3),(0x2ca56,2,4),(0x2c8d3,2,5),(0x2ca79,2,6),(0x2ca34,2,7),(0x2c868,2,8),(0x2cae9,2,9),(0x2c949,2,10),(0x2c9a6,2,11),(0x2cc28,2,12),(91420,3,3),(0x2ca74,3,4),(0x2ca1f,3,5),(0x2ca4f,3,6),(0x2ca1e,3,7),(0x2ca3a,3,8),(0x2ca21,3,9),(0x2ca05,3,10),(0x2ca2a,3,11),(0x14fddc4f2,3,12),(0x3da661f0,3,36),(0xa27d265,3,40),(0x656a1eda,3,50),(91522,4,4),(0x2c855,4,5),(0x2ca9b,4,6),(0x2c8a4,4,7),(0x2cad3,4,8),(0x2cb36,4,9),(0x2cc33,4,10),(0x2c9a2,4,11),(0x2cad5,4,12),(91233,5,5),(0x2ccd4,5,6),(0x2cc09,5,7),(0x2ca33,5,8),(0x2cdcc,5,9),(0x2cd24,5,10),(0x2c82b,5,11),(0x2c913,5,12),(91484,6,6),(0x2c885,6,7),(0x2ca74,6,8),(0x2c811,6,9),(0x2cbbe,6,10),(0x2cc73,6,11),(0x2c786,6,12),(91808,7,7),(0x2cb30,7,8),(0x2c991,7,9),(0x2c78b,7,10),(0x2c9be,7,11),(0x2c978,7,12),(90777,8,8),(0x2ca3d,8,9),(0x2c4b4,8,10),(0x2cabb,8,11),(0x2ce75,8,12),(90918,9,9),(0x2c733,9,10),(0x2ccd8,9,11),(0x2c95c,9,12),(91106,10,10),(0x2ce1f,10,11),(0x2cac8,10,12),(0x4b6ebf51,10,51),(91237,11,11),(0x2c953,11,12),(91381,12,12),(0x3c642f,12,29),(0xf1c1e5e,12,56),(0x18d2b108,12,60),(0x1b870e54,13,58),(0x87e44dd,14,51),(0x4e7e132,15,51),(0x494ad36,17,61),(0x2ecf55a,18,61),(0x971f3b4,21,51),(0xce2c4ef,22,51),(0xb604dd7,24,51),(0x13b07ebb,24,52),(0x1565a5f8,24,58),(0xd8fc7,24,59),(0x197bd961,24,61),(0x15e4619e,25,61),(0x7baf8d3,29,36),(0x16cf52d,29,38),(0x1daa1df8,29,46),(0x3982e11,29,50),(0x5b14f0,29,52),(0x7cbc62d,29,53),(0x3064c59,30,61),(0xcd0e47c,31,51),(0x701b7a3,33,51),(0x6a5de2a0,34,46),(0x4e602be6,34,61),(0x222bde1b,36,50),(0x5801ad72,36,58),(0x47754010,36,59),(0x22c2bec,38,60),(0x19d7064,39,46),(0x1537f4,39,50),(0xf8f73c,39,52),(0x1fad98e,39,58),(0x1b0169b,39,59),(0xb640ca,39,61),(0x4d6758e,40,45),(0x1b0664f,40,46),(0xa036c9,40,48),(0x1bd0f1c,40,54),(0xa0c6f8,40,56),(0x337e95d8,43,47),(0x31150860,43,48),(0x26011bcb,43,50),(0x1f8c85dc,43,58),(0x140bf0c5,43,59),(0x29b4fe6c,43,60),(0xe10c60e,44,45),(0x3d9fa07e,44,61),(0x402d53b1,45,47),(0x3d72fd9,45,60),(0xfe6665e,46,47),(0x196ad4a4,46,48),(0x77b7c8ef,46,59),(0x9a96330,46,60),(0xab3c5ce,47,47),(0x75959ca,47,48),(0x7889283,47,50),(0x989e14c,47,58),(0x295cc98b,48,48),(0xbf372c9,50,51),(0x19ca1f98,50,56),(0x2069716b,52,56),(0x1451edd6,52,61),(0x1315d6d2,53,60),(0x16bab260,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x977af,![12,-4,-4,0,12,26,-5,-8,-34,-28,-40,27,13]),(0x495ec,![4,30,24,0,31,-40,-28,-39,18,-11,-7,-4,40]),(88195,![32,-20,2,0,-14,-6,-30,40,24,6,-37,-24,14]),(0x164e3c,![21,35,-24,0,-6,-21,29,13,-40,35,-6,-13,28])]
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
theorem conclusion : AffineWireTree.Solves t6340 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6340

namespace W113Vega13.C00.N6341
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6341
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6341.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x856a9a00740a06c3e6a76c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4cd28799c924b59e3e1174,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13802013d02240223020a08]⟩,⟨2,0x56a7f7e1c9a8e98fd5587c,0x1001010100210,[.raw 2 0x1f777f7 10 0x13802013d0132013106]⟩,⟨2,0x4ef04ebf1c7359146dba6,0x1011011000211,[.raw 2 0x1d75ff5 10 0x13b0131013006012b02]⟩,⟨2,0x196b811400005dfe696d8,0x100100111200,[.raw 2 0x37df57f 10 0x12b02013b0131013006]⟩,⟨2,0x3662f37d4efa87452ab1f4,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1350224020306012c02]⟩,⟨2,0x696de6c4099e6ad1fa3f46,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13d0138013206012c02]⟩,⟨2,0x4c66860c16abdd00bae52,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x3eac6b11c29960a666f34e,0x1002010100110,[.raw 2 0x1ff77d7 8 0x13802013d020a04]⟩,⟨2,0x634244b09884efec0cdde,0x112010000111,[.raw 2 0x35f7fd5 10 0x13b012c012b06013002]⟩,⟨2,0x88a0f00a8220bcf89af34,0x1001011020011,[.raw 2 0x1f75ff5 8 0x12e02012b020a04]⟩,⟨2,0x1dcdb6696fe515845a2518,0x1012010000111,[.raw 2 0x1df7fd5 10 0x13b020130012c012b06]⟩,⟨2,0xd4e6b0095f2cd21034128,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1571008f0b631307ef5300,0x110010001112,[.raw 2 0x35f7f57 10 0x1330201390130012d06]⟩,⟨2,0x5e7761f8d0007b5f15b996,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x3d00bc26fc643d3f2bf5e0,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020139020304]⟩,⟨2,0x1a54278195c779f6e18c0c,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013902]⟩,⟨2,0x7894a42f3cd26bc9e64e,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x27001529f0464883aced70,0x110101011201,[.raw 2 0x35ddd7d 10 0x13d0132013106013802]⟩,⟨2,0xb4e42d94db2bd845d743a,0x1011010000211,[.raw 2 0x1d77ff5 10 0x13b0201310130012b06]⟩,⟨2,0x183d90fe23a4ee4adc5cb8,0x1010010201110,[.raw 2 0x1df7f57 25 0x13c02053a0537052d052c052b0220021d021c021902120f15]⟩,⟨2,0x43888707e5c745aa32257e,0x110020001111,[.raw 2 0x35fff55 12 0x1330201350130012c022408]⟩,⟨2,0x1ca3a305a87ad53abcf89a,0x101101012001,[.raw 2 0x375ddfd 6 0x13d02013c02]⟩,⟨2,0x18d12c7cb3ef1241d70652,0x101101010201,[.raw 2 0x375ddfd 25 0x233d143b2d3a1e350a340f2d0126042108200a1d3c15013c02]⟩,⟨2,0x1fb7b87580fe0fcb00c990,0x10110101120,[.raw 2 0x3dd775f 8 0x136020304012f02]⟩,⟨2,0x316eb21f7858f3c59140a,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c02013d0138013206]⟩,⟨2,0x2b7ba3480eb1129369c6dc,0x110101000112,[.raw 2 0x35ddfd7 8 0x13902012d020304]⟩,⟨2,0x21846ecfc27b55ca061584,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201350224020306]⟩,⟨2,0x5a4ebc79bdf0e03829b2dc,0x1101001010021,[.raw 2 0x177ddfd 8 0x12f020136020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6341.length) := [(0x92615a259073b8d427e6e2,13,51),(0xc2154f24e1da84cfed1992,13,59),(0x11c3c70415f496a8b57de5c,14,51),(0x2435fc3c69ed4dc65f549e,15,50),(0x56bd4183778b8ccce70330,15,51),(0xa10732b0914ea1b065f3c0,16,46),(0x14b47a6c3eec509892445ba,16,50),(0xfa837a120a2875dffde430,16,51),(0x78565c5c382808226890c2,16,61),(0x1585e0df4026a4fd4eaa52,17,60),(0x36bfbe6fcd46b3bb3ef88,18,53),(0x22602802a68146b1e061348,22,36),(0x13b726e4e4eab69ee2d92,22,53),(0x4d3c55311f48f8fab8c8ae,24,47),(0x26352a31ccf00f38fb78232,24,48),(0xc81887dc3c6d6e6ea5eeb8,24,60),(0x579136a477b1325e70274,26,36),(0xe737b6d8fe6096d2637fdc,26,45),(0x118bed5c3c0740eb93c9fd8,26,60),(0x3803267abdd37422ff4124,27,60),(0x6102b0cf994eea24678ec,29,29),(0x6394ff547dd83fb86c44c8,29,32),(0xb8af7ba093cabf148db14,29,38),(0x1e64fc81d42d8dd9532d81c,29,46),(0xdd02e928aba40f143ffeca,29,48),(0x148c7696ee792fd920ae62,30,58),(0x8e0f165571b36719493fb4,31,36),(0x112713352a2f5233a0ff8fc,32,35),(0x31718a258127c40e868284,32,40),(0x7d152da903d1f9a3755dc4,32,58),(0x53de20be7db39f1807b7f4c,33,36),(0x17dd404bd428f9c9b9d944,34,53),(0x19cd55cba2c941aacd68f0,36,42),(0x615ab166d82fbca1c5d98,38,48),(0x38dd9886c6b0f48f34e33e,38,58),(0x75481bd289d430286be759,38,60),(0x627e4987532175518fbd2,39,52),(0x6f39277da32cd68baaeea,39,54),(0x2ebe0025995f220f1bd6e,39,58),(0x1165d0f3d14dfb2e45013f,39,59),(0x17a7cd9cea6cb002399eae,39,61),(0x5f2e1b4641983821edc908,40,45),(0x2b111748619ea6d230d666,40,46),(0x471a4e9497a3e73e312d6,40,48),(0x77cc847f09056c0a4eaf8,40,50),(0x9c39f41b211682642d358,40,54),(0x31ee9e008454c9b33a73fb,40,61),(0x21ed244d5a49f6d60953a89,43,43),(0x376858aada6b90327e657f,43,47),(0x1c5e08ee671898924f64b2a,43,50),(0x1578c46dc134ea9a20d6f0a,43,58),(0xd424dd1e66361b2e4e0ca7,44,44),(0xf8bd62c0b77669daf24f08,46,47),(0x49892c99c6a9db2d24844a,46,59),(0x2508dfec1009743d063533e,47,47),(0x1b9b4c78481673211cbf1be,47,50),(0xf834d6e415d141c1d1c748,49,58),(0x7046286094f40a5655bf94,52,54),(0x4049a1b2af878508a283f5,52,55),(0x33cb1445bedae6910e124a8,53,58),(0x3e6b71a9e704290ca385d3e,54,55),(0x13e7fc1f06e45dc9bfc510,56,56),(0x5a9c220a349d9c48abdb0d,58,58)]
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
theorem conclusion : AffineWireTree.Solves t6341 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6341

namespace W113Vega13.C00.N6342
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6342
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6342.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1ff76,0x1002010100110,[.raw 2 0x1ff77d7 12 0x13802013c01330130020a08]⟩,⟨2,43594,0x1001010200110,[.raw 2 0x1f77fd7 16 0x13802013c0133013002240223020a0c]⟩,⟨2,43438,0x100100111200,[.raw 2 0x37df57f 8 0x12b02013b020604]⟩,⟨2,46474,0x1002010101110,[.raw 2 0x1ff7757 12 0x1380133013006013c020a04]⟩,⟨2,60498,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1d585,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201390133013006]⟩,⟨2,17480,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13b0130012b06012c02]⟩,⟨2,37616,0x1001011020011,[.raw 2 0x1f75ff5 8 0x12e02012b020a04]⟩,⟨2,87035,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13501330130022408012c02]⟩,⟨2,63162,0x110101011201,[.raw 2 0x35ddd7d 12 0x13c01330132020608013802]⟩,⟨2,93446,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,19585,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,69729,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013302]⟩,⟨2,2726,0x1001121110000,[.raw 2 0x1f5d5ff 12 0x1350130012c022408013302]⟩,⟨2,369,0x1010210101110,[.raw 2 0x1df7757 12 0x13601330130020c08013c02]⟩,⟨2,0x23952,0x1101001010021,[.raw 2 0x177ddfd 10 0x12f0201360133013006]⟩,⟨2,17970,0x110101001112,[.raw 2 0x35ddf57 10 0x1390133013006012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6342.length) := [(810,0,0),(2347,0,1),(3349,0,2),(2583,0,3),(2103,0,4),(3339,0,5),(2886,0,6),(2292,0,7),(2988,0,8),(1948,0,9),(2282,0,10),(3147,0,11),(1599,0,12),(1307,1,1),(3056,1,2),(2548,1,3),(2916,1,4),(2854,1,5),(1787,1,6),(2043,1,7),(2251,1,8),(2603,1,9),(1761,1,10),(3314,1,11),(2466,1,12),(954,2,2),(2610,2,3),(3230,2,4),(1682,2,5),(2563,2,6),(2445,2,7),(2755,2,8),(2859,2,9),(2999,2,10),(2390,2,11),(3225,2,12),(1316,3,3),(2624,3,4),(2592,3,5),(2607,3,6),(2593,3,7),(2617,3,8),(2575,3,9),(2579,3,10),(2594,3,11),(2607,3,12),(0xece7e,3,36),(0x19d4a,3,40),(0xa779b,3,45),(0x15e491,3,48),(0x2a82a1,3,51),(0xea587,3,60),(1215,4,4),(2776,4,5),(1719,4,6),(2665,4,7),(2328,4,8),(2696,4,9),(1509,4,10),(2742,4,11),(2949,4,12),(812,5,5),(3727,5,6),(2667,5,7),(3310,5,8),(2456,5,9),(3953,5,10),(2088,5,11),(2655,5,12),(1356,6,6),(3886,6,7),(1523,6,8),(3195,6,9),(2994,6,10),(1693,6,11),(2771,6,12),(1041,7,7),(3511,7,8),(1741,7,9),(3660,7,10),(3095,7,11),(1344,7,12),(559,8,8),(3540,8,9),(1955,8,10),(2010,8,11),(3471,8,12),(839,9,9),(2755,9,10),(3462,9,11),(1569,9,12),(1346,10,10),(1975,10,11),(2131,10,12),(994,11,11),(4016,11,12),(733,12,12),(0x2bfff,12,24),(0x2bf089,12,45),(0x115208,12,46),(0x1a875c,12,48),(0x69c4b,12,50),(0x6597f5,12,51),(0xe5c09,12,54),(11293,13,52),(0x303da,13,58),(2185,13,59),(0x1adfd,13,60),(0x5d062,16,50),(8556,22,38),(17883,22,46),(0x6f776,24,35),(31708,24,48),(41131,24,51),(0x29b35,29,36),(2808,29,38),(7925,29,40),(0x2042e,29,46),(0xbce31,32,36),(7729,32,40),(0x226e5,32,47),(0x13aa9d,34,46),(0x6427b,34,53),(0x1c29c1,35,36),(30924,35,38),(0x86916,35,50),(0x73d8a,35,52),(0x27f5e,35,53),(0x1b5be9,35,60),(0x6172a,36,45),(0x1fc74f,36,50),(0x2a5630,36,51),(0x95e46,36,53),(0x1284dd,36,54),(0x38dea,36,59),(0x511a96,36,60),(7785,38,58),(11738,39,50),(8493,39,54),(6516,39,59),(31333,40,45),(17967,40,46),(11717,40,48),(25996,40,54),(14555,43,48),(0x4e5d6,43,51),(0x7382d,44,44),(0x32e6c,45,48),(0xbb9c6,46,47),(0x5344d,46,51),(0x7c953,47,48),(0xdcd84,47,50),(0x266e9,47,60),(0x41476,48,48),(0x1511a5,48,50),(0x18871c,48,60),(0x63893,50,56),(0x31b77,51,52),(0xac333,51,58),(0x12ad92,52,54),(0x8a189,53,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(431,![5,-26,-9,0,-26,23,39,27,-2,-1,40,-24,-20]),(1686,![30,-40,-19,0,39,15,-17,-22,-34,4,21,26,-13]),(582,![27,20,-29,0,18,-40,15,-5,18,3,29,-12,17]),(459,![22,3,-7,0,-9,7,-26,35,-38,35,-11,-32,40])]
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
theorem conclusion : AffineWireTree.Solves t6342 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6342

namespace W113Vega13.C00.N6343
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6343
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6343.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,100,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x23867,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13501330130022408012c02]⟩,⟨2,0x447e4,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13802013b0132012c020008]⟩,⟨2,0x19e91,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,77614,0x1201001010011,[.raw 2 0x1f7ddf5 14 0x12f02013b013701330132012c0a]⟩,⟨2,86024,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,45832,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201390133013006]⟩,⟨2,21369,0x1001010111002,[.raw 2 0x1f7757f 10 0x1330130012d06013902]⟩,⟨2,51483,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,18303,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,25483,0x110101211001,[.raw 2 0x35ddd7d 12 0x13b0132012c020008013802]⟩,⟨2,41656,0x110101001112,[.raw 2 0x35ddf57 10 0x1390133013006012d02]⟩,⟨2,7584,0x110101201110,[.raw 2 0x35ddf57 25 0xf3b053a053905360532012714230621021d04161e15012d02]⟩,⟨2,31518,0x100100121100,[.raw 2 0x37df75f 10 0x12b020132012e012c06]⟩,⟨2,1917,0x110120101100,[.raw 2 0x35df75f 14 0x13b013701330132012c0a012e02]⟩,⟨2,58928,0x1101001010021,[.raw 2 0x177ddfd 10 0x12f0201360133013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6343.length) := [(712,0,0),(1204,0,1),(848,0,2),(718,0,3),(1108,0,4),(730,0,5),(640,0,6),(1200,0,7),(1449,0,8),(870,0,9),(850,0,10),(591,0,11),(1224,0,12),(523,1,1),(884,1,2),(850,1,3),(1054,1,4),(904,1,5),(838,1,6),(1104,1,7),(1263,1,8),(936,1,9),(906,1,10),(773,1,11),(1146,1,12),(540,2,2),(1116,2,3),(979,2,4),(1132,2,5),(1063,2,6),(938,2,7),(896,2,8),(1010,2,9),(1012,2,10),(1052,2,11),(1019,2,12),(593,3,3),(965,3,4),(1144,3,5),(1273,3,6),(852,3,7),(680,3,8),(1110,3,9),(1066,3,10),(1264,3,11),(831,3,12),(0x1983f,3,39),(28463,3,40),(0x22bad,3,48),(521,4,4),(955,4,5),(885,4,6),(1025,4,7),(1031,4,8),(957,4,9),(1012,4,10),(884,4,11),(1037,4,12),(572,5,5),(1209,5,6),(886,5,7),(698,5,8),(1106,5,9),(1064,5,10),(1228,5,11),(875,5,12),(662,6,6),(817,6,7),(630,6,8),(1151,6,9),(1094,6,10),(1359,6,11),(811,6,12),(3470,6,51),(568,7,7),(1238,7,8),(936,7,9),(932,7,10),(818,7,11),(1145,7,12),(677,8,8),(876,8,9),(861,8,10),(603,8,11),(1214,8,12),(524,9,9),(1066,9,10),(1190,9,11),(870,9,12),(502,10,10),(1107,10,11),(934,10,12),(36399,10,40),(0x1220ac,10,52),(698,11,11),(800,11,12),(542,12,12),(0xbec81,12,29),(0x388d7,12,45),(0x359635,12,46),(0x2c67dd,12,51),(0x107c46,12,52),(0x1bdd9,15,51),(22385,16,51),(14998,18,51),(0x5cd77,21,51),(0x38223,22,24),(56214,22,45),(3462,22,50),(0x192c5,22,53),(3860,24,35),(0x1d919a,24,36),(93545,24,48),(0x3fe84,24,59),(0x69a88,29,36),(1993,29,38),(7064,29,40),(0x1fc82,29,49),(41909,29,50),(0x492b0,29,52),(0x4dcde,29,59),(0x162970,32,36),(24804,32,40),(14056,32,51),(0x6dc9c,32,59),(0xf993c,34,46),(0xa3973,34,50),(48370,35,45),(0x671f5,35,50),(0x255ba3,35,55),(0x14ece9,36,51),(0x126bda,36,52),(0xf41e5,36,55),(0xe6b0d,36,58),(8165,38,58),(10013,39,46),(52340,39,50),(21030,39,58),(36355,40,45),(1843,40,46),(44754,40,48),(13369,40,50),(0xc8ec5,45,48),(32602,46,58),(0x5bc25,46,59),(0xa44ad,47,48),(0x12bfaf,47,50),(31511,47,56),(0x33090,48,48),(0x638ad,48,53),(0xcb01e,48,56),(0x14ba77,50,50),(0x819d6,50,52),(0x3f170,50,58),(0xb737b,50,59),(0x105adb,51,52),(0x97774,51,59),(0x17b6d3,52,59),(0x42cd8,53,59),(0x19786,54,58),(0xab517,56,56),(0x1d2d4,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(85301,![3,-4,1,-1,-2,1,3,1,1,-1,2,-2,-2]),(98870,![4,-3,-1,1,3,1,-2,-1,-3,-1,-2,2,1]),(211,![40,20,-10,-28,8,-24,-36,23,38,-15,-13,-39,22]),(32391,![1,-1,-3,2,0,1,-1,2,-2,4,3,-2,1])]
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
theorem conclusion : AffineWireTree.Solves t6343 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6343

namespace W113Vega13.C00.N6345
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6345
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6345.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x14d817499de565240,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x13bed23b72f54cf20,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13501330130022408012c02]⟩,⟨2,0x6b633a409055b8e0,0x1001010100112,[.raw 2 0x1f777d7 10 0x1360134012f06013802]⟩,⟨2,0x39dd6f6f65e2873a,0x1001010102110,[.raw 2 0x1f777d7 6 0x13902013802]⟩,⟨2,0x1d24bb74b4b93cd4,0x1001010120110,[.raw 2 0x1f777d7 27 0x14390f36143505320a2f052e0a2b0221021d0219040d2317013802]⟩,⟨2,0x13639d1735c663d86,0x1001010101120,[.raw 2 0x1f7775f 10 0x1390201380136012f06]⟩,⟨2,0x29b0b812eac6a1e4,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xa775c5c6c485a20,0x1011011020011,[.raw 2 0x1d75ff5 10 0x132012e012c06012b02]⟩,⟨2,0x7c10f9d2958ce210,0x110101021001,[.raw 2 0x35ddf7d 27 0x1380214390f36143505320a2f052e0a2b0221021d0219040d2317]⟩,⟨2,0x9c103b0744d0cc66,0x110101010021,[.raw 2 0x35dddfd 10 0x1380136012f06013902]⟩,⟨2,0x68c86ab3864545ae,0x110101012001,[.raw 2 0x35dddfd 6 0x13802013902]⟩,⟨2,0x22eb81676bf9c984,0x110101011002,[.raw 2 0x35ddd7f 10 0x1380201360134012f06]⟩,⟨2,0x5840d3fe31162a78,0x10110121100,[.raw 2 0x3dd775f 14 0x13801360135013301300a012f02]⟩,⟨2,0x237bfd4bf9631230,0x1001011020011,[.raw 2 0x1f75ff5 10 0x12e020132012c012b06]⟩,⟨2,0x63eab2ec973fe62c,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0x10df68aead20473b8,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x221cab79d9269c64,0x1101001020011,[.raw 2 0x177dff5 14 0x12f02013801360135013301300a]⟩,⟨2,0x111ebdae62e14b7b4,0x1101001010021,[.raw 2 0x177ddfd 10 0x12f0201360133013006]⟩,⟨2,0x41c56c11fe007048,0x100100121100,[.raw 2 0x37df75f 10 0x12b020132012e012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6345.length) := [(0x353f7996de55d580,3,40),(0x4ffc15fe56fd6bbc,12,50),(0x197d94d6d0b3560c30,12,51),(0x98bb1929940c32b36,12,57),(0x1922d94b7c9c30ac4,13,48),(0x8a0133aaf82b388,13,57),(0x7e13014123b8514,22,39),(0x2257db80f33a42384,22,45),(0xf5ba050baf5483a8,24,35),(0x70c82a44dc6374c10,24,36),(0x21f380bd909207244,25,43),(0x20ed337dbf6c5754,25,45),(0x9f1392c28c2ef9fc,25,56),(0x788b90b60978bf14,26,45),(0x2b07a0428bc07bbe0,29,36),(0x7c48b2957f1254c,29,38),(0xbab84880aeb4fc,29,39),(0x8a7be9b6cf6b8bd8,29,43),(0x11697bf7bd626fff0,29,45),(0x2eb4199b533edc04,29,53),(0x931e55f0fe821a8,31,35),(0x2a9744b77572f9268,32,35),(0x69417eb12f533694,32,52),(0x452352ec704c70760,33,35),(0x1461f1ad2b40a07230,33,36),(0x36ac10628aa32bc0,33,39),(0x436a27494ca580,33,40),(0x4101f2d5dc8896814,34,46),(0xea91e6306855b8e38,35,43),(0x535a3810232be4680,35,46),(0x295bca00acb4943e4,35,49),(0x1a737f8293371a0338,35,52),(0xa5866e74dfd4fa03c,35,55),(0x81967fff98f0fb600,36,45),(0x66934f4677f15e9f4,36,50),(0x3b0a745bd81e73d50,36,52),(0x221209dc9f89e2f354,36,53),(0x391d5d2368e91de24,36,54),(0x1dbeac72a04cabb20,36,55),(0x4bab1d977afd6bc0,38,52),(0x1353463a765ae8eb,38,57),(0xd4a0c1aa6ec0904,39,48),(0x1183f38ec7fadca8,39,50),(0x36071902fe0da03c,39,52),(0x94a9f57f8bc9b3d4,39,54),(0x34493f9ac2c19750,40,48),(0x41a1692368d2196e,40,50),(0x19add6969ba31ce8,40,54),(0x46419e927e62df22,40,56),(0x55d8af7a0450d6842,43,43),(0x23b22c2e8e0a2b002,43,47),(0x76168e6207317f84,43,49),(0x6390220c423a21bee,44,46),(0x637bc372ca2c3253a,44,49),(0x8b11e3e0e1658d60a,45,46),(0x32508669954d1d48e,45,48),(0x15510e5fb50740656,45,50),(0x57101e895392cf400,46,47),(0x5efb46aefa93a0cde,46,51),(0x3b909d87ac24cd8ae,47,47),(0x67fb9369738df7786,47,50),(0x1921f2cc72b1d3e8c,48,48),(0x51f6ddf156ea21625,48,57),(0x3815897360e62b778,49,49),(0x3eeba272a9a9b6ea8,49,54),(0x1b456a9725137084c,50,51),(0x65625fad5b42537c4,51,51),(0x7e46be5b9ae4534f4,51,52),(0x1a1d381f0ab9f731c,51,56),(0x9bfd423b8fef4b212,52,54),(0x9821de1a700bb2ce,53,57),(0x7c4c00a20d36ecd2,54,55),(0x584e261dd5dd9ca3e,57,57)]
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
theorem conclusion : AffineWireTree.Solves t6345 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6345

namespace W113Vega13.C00.N6346
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6346
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6346.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x23254,0x1001010101112,[.raw 2 0x1f77757 8 0x134020104013902]⟩,⟨2,10525,0x1001210101110,[.raw 2 0x1f77757 12 0x13701330130020108013902]⟩,⟨2,0x1ce10,0x110101010002,[.raw 2 0x35dddff 8 0x139020134020104]⟩,⟨2,87027,0x110101020001,[.raw 2 0x35ddffd 12 0x13902013501330130020108]⟩,⟨2,36434,0x110101021001,[.raw 2 0x35ddf7d 8 0x138020135020104]⟩,⟨2,0x2f600,0x1101001010021,[.raw 2 0x177ddfd 10 0x12f0201360133013006]⟩,⟨2,0x1fba5,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,32415,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13501330130022408012c02]⟩,⟨2,0x27920,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,61790,0x1001011020011,[.raw 2 0x1f75ff5 10 0x12e020132012c012b06]⟩,⟨2,23479,0x10110121100,[.raw 2 0x3dd775f 14 0x13801360135013301300a012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6346.length) := [(4428,0,0),(8705,0,1),(6694,0,2),(7707,0,3),(8403,0,4),(6371,0,5),(8357,0,6),(8259,0,7),(6741,0,8),(8544,0,9),(7164,0,10),(7397,0,11),(8339,0,12),(4064,1,1),(6559,1,2),(7664,1,3),(7888,1,4),(6468,1,5),(9204,1,6),(9000,1,7),(7058,1,8),(8809,1,9),(7539,1,10),(7002,1,11),(7542,1,12),(0x79896,1,46),(4259,2,2),(7665,2,3),(6928,2,4),(8781,2,5),(7398,2,6),(7411,2,7),(8556,2,8),(6946,2,9),(8292,2,10),(7759,2,11),(6791,2,12),(3825,3,3),(7733,3,4),(7676,3,5),(7629,3,6),(7684,3,7),(7645,3,8),(7691,3,9),(7667,3,10),(7648,3,11),(7664,3,12),(0x16d316,3,47),(85067,3,48),(0x43a18e,3,52),(0xe2be9,3,56),(3832,4,4),(6785,4,5),(8742,4,6),(8690,4,7),(7322,4,8),(8415,4,9),(7814,4,10),(7183,4,11),(7566,4,12),(4551,5,5),(6882,5,6),(7034,5,7),(8732,5,8),(6679,5,9),(8398,5,10),(8001,5,11),(6989,5,12),(4080,6,6),(7762,6,7),(6625,6,8),(8139,6,9),(6230,6,10),(7765,6,11),(8260,6,12),(3740,7,7),(6766,7,8),(8017,7,9),(6473,7,10),(7860,7,11),(8414,7,12),(4172,8,8),(6807,8,9),(8003,8,10),(8136,8,11),(7537,8,12),(4204,9,9),(6894,9,10),(7589,9,11),(8387,9,12),(3845,10,10),(8239,10,11),(8133,10,12),(3768,11,11),(7238,11,12),(3899,12,12),(0xea279,12,51),(0x5814e,13,52),(74182,14,51),(0x3e4b5,17,51),(97537,25,32),(0x36d6b,25,46),(51394,26,47),(0x9c6e9,29,35),(0xce022,29,36),(13141,29,39),(10180,29,45),(0x36d8c,29,46),(0x7cfc3,29,57),(0x3e2a7,31,35),(21211,31,51),(48862,32,36),(39031,33,35),(19788,33,36),(37952,33,39),(0x35ff7,33,45),(0x1b0ca,33,47),(7774,33,51),(0xb68a6,34,46),(83720,35,35),(0x1bdb2a,35,43),(0x2cdaf,35,47),(0xc67b3,35,48),(0x38601,35,49),(0x349ede,35,52),(0x87e65,36,43),(0x1df86c,36,48),(0x1e4df1,36,50),(0x343d40,36,51),(0x24d289,36,53),(0x22d01,36,54),(1328,39,43),(7115,39,48),(36866,39,52),(0x1a515,39,54),(21446,40,48),(0x69d2c,43,43),(0x1279ce,43,47),(0x47e82,43,49),(71778,43,50),(0x3c6e6,43,52),(0x85a69,43,54),(0xd69e1,44,46),(0x558c0,44,50),(20197,44,54),(0x7bd52,44,57),(10511,45,57),(0x1ff413,46,47),(0x1641b2,46,51),(0x2a1c3,46,52),(0xc4f04,46,54),(0xfcad8,46,55),(0x96d46,47,48),(0xa9dcf,47,50),(0x555dc,47,53),(0x5d746,47,54),(0x59ee5,48,48),(0x15ad12,49,51),(0x65af1,49,54),(0x57b9c,50,52),(54318,50,55),(0x4fde4,51,52),(0x3e6ee,51,56),(0xa93f9,52,53),(0x1e7bf6,52,54),(0x72dc6,54,57),(0x54e3f,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(617,![20,-16,-29,0,-1,-12,-40,-12,6,8,36,-2,36]),(99,![3,-36,-18,0,-31,-6,36,40,17,17,39,-23,-29]),(0x190b8,![2,-1,-1,0,3,-1,0,1,3,-4,-1,-2,-1]),(144,![35,34,-31,0,22,-40,29,24,-30,31,-21,-11,16])]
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
theorem conclusion : AffineWireTree.Solves t6346 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6346

namespace W113Vega13.C00.N6348
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6348
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6348.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1c695f658ffda,0x1001020111000,[.raw 2 0x1f7f57f 21 0x136023c31012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x4f5b692a43a74,0x1001010121000,[.raw 2 0x1f7777f 27 0x1360223322831052f1e2e232b012a14240c21121d021514025017]⟩,⟨2,0x6aedab35dabe0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x14bcfa155b9f6,0x1001010112000,[.raw 2 0x1f775ff 8 0x136020135020204]⟩,⟨2,0x3c3e0afa21f14,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x250bdeade5b70,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0x9c1e8561a900,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x10f95395ab976,0x110101020111,[.raw 2 0x35ddfd5 27 0x23322831052f1e2e232b012a14240c21121d021514025017013602]⟩,⟨2,0x1f31172fb0cca,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c31012a012946240a210a1f0e1b0a187811013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6348.length) := [(0x5c6426c710668,1,35),(0x3f2c3746f93ec,2,39),(0x172be40eb4aa20,2,47),(0x60952dc39b050,12,33),(0x5925279a4352c,12,51),(0x1fe7d3681dae0,13,50),(0xbfebd6003200,13,52),(0x23b669739b350,14,14),(0x1a348e52e5540,14,50),(0xa0fe5ec10fbd0,14,53),(0x59a483703ba0,15,50),(0x81981712dee70,15,53),(0x59ba675f68cec,16,50),(0x62ece5141e20,16,52),(0x5d2d483829620,16,53),(0x4ed08f305e1e4,17,50),(0x19cafee2d58e8,17,53),(0x18b410b1708bc,18,50),(0x61c8f7534590,20,21),(0xc0f74a1582b0,20,29),(0x61c8f7534590,20,32),(0x1182d98299ee78,20,35),(0x61bbd3404cd0c,20,49),(0xbe1152c9ac58,21,29),(0x6a700f0226b10,22,34),(0x17208a1a496908,22,36),(0x16c96b7d9ed7c,22,45),(0x58ae03ffafc6c,22,50),(0x4de883d1c1d0,24,29),(0x336b2b347208,24,37),(0x7bd07c790d80,24,39),(0x1078ddb614d10,24,42),(0x100a1bb10ca33c,24,54),(0x10d0a8b34a1f68,25,35),(0x5f2e124dc49f4,25,50),(0xc82212520448,26,50),(0x2a88a159dbfbc,26,53),(0x418bbc832ce40,29,29),(0xed32b9bb3670,29,32),(0x591107e7487c,29,42),(0x8b35e1b208c0,29,45),(0x3c2e42885dc34,29,48),(0xa70bcc765c422,29,54),(0x874bcc8e40f8c,31,53),(0x530861385dad0,32,36),(0xb961f6ae247c8,32,48),(0x6686b5fec5250,32,50),(0xe87357a0022d4,32,53),(0x228abdd9fb5240,33,34),(0x1f69f4cdb388,33,42),(0x326b7f471c994,33,45),(0x6a05ea6fcdbbc,33,53),(0x226cbc1cd32d4c,34,43),(0xbe7436b799f18,34,48),(0x12b8a306ac77d0,35,36),(0x3c7002057ce8c8,35,43),(0x49123d890ac7c,35,48),(0x1e17e1145cbc70,35,52),(0x20f2c866165a98,36,43),(0x42a7795be5400c,36,48),(0xbaf54e7664878,36,52),(0x103ad1e1a426,38,53),(0x247578c8fe26,39,46),(0x5c06e9556076,39,47),(0xbcd37ed643b8,40,54),(0x1efd744ddbbe,41,52),(0xb42bc58acc71a,43,48),(0x6e9f1121b8fca,45,48),(0xf7503cb24b50,45,52),(0x5104107132beb,45,54),(0x3b195f34040384,46,53),(0x3e8d82e2c01454,46,54),(0x16280d7fc238b2,47,47),(0xeea6ac1163efe,47,49),(0x1cca54aee1de00,47,50),(0x8ebb619458940,48,49),(0x3099fbfa25a6a,49,52),(0xa43d1b0748464,49,53),(0x690a780ac060c,50,50),(0x1969ba64551616,50,54),(0xf75561de6bdea,51,54),(0xa2339c8722601,53,54),(0xf12ed884b2dc2,54,54)]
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
theorem conclusion : AffineWireTree.Solves t6348 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6348

namespace W113Vega13.C00.N6353
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6353
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6353.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3e59e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,36559,0x1001010110002,[.raw 2 0x1f775ff 19 0x12d02053805360a35053406210214020e190f]⟩,⟨2,71585,0x1001010111002,[.raw 2 0x1f7757f 10 0x1330130012d06013602]⟩,⟨2,0x21ec0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,38232,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,81113,0x1011011020011,[.raw 2 0x1d75ff5 10 0x132012e012c06012b02]⟩,⟨2,0x36f83,0x100101011002,[.raw 2 0x37ddd7f 21 0x13902053a05360a2d0a22021602150414020e1411]⟩,⟨2,44643,0x110101001112,[.raw 2 0x35ddf57 19 0x53805360a35053406210214020e190f012d02]⟩,⟨2,2771,0x1001011020011,[.raw 2 0x1f75ff5 10 0x12e020132012c012b06]⟩,⟨2,53585,0x1001010210011,[.raw 2 0x1f77df5 12 0x12d02010401380132012c06]⟩,⟨2,52023,0x100100121100,[.raw 2 0x37df75f 10 0x12b020132012e012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6353.length) := [(13416,0,0),(26926,0,1),(27042,0,2),(26973,0,3),(26819,0,4),(26664,0,5),(27182,0,6),(26448,0,7),(27028,0,8),(26754,0,9),(27032,0,10),(27048,0,11),(27186,0,12),(13454,1,1),(26756,1,2),(26927,1,3),(27029,1,4),(26993,1,5),(26794,1,6),(27022,1,7),(26761,1,8),(26904,1,9),(26848,1,10),(26874,1,11),(26850,1,12),(13923,2,2),(25825,2,3),(26263,2,4),(27381,2,5),(27228,2,6),(26512,2,7),(27185,2,8),(26808,2,9),(26574,2,10),(26434,2,11),(26604,2,12),(13651,3,3),(27228,3,4),(27550,3,5),(26763,3,6),(27137,3,7),(26800,3,8),(26825,3,9),(27263,3,10),(26527,3,11),(26373,3,12),(38956,3,24),(0x9dfa5,3,55),(13551,4,4),(27031,4,5),(26954,4,6),(26840,4,7),(26870,4,8),(26699,4,9),(27192,4,10),(26936,4,11),(26848,4,12),(12776,5,5),(26542,5,6),(27057,5,7),(26626,5,8),(27317,5,9),(26737,5,10),(27850,5,11),(27839,5,12),(13147,6,6),(27398,6,7),(26609,6,8),(27381,6,9),(26544,6,10),(27100,6,11),(26732,6,12),(13391,7,7),(27240,7,8),(26477,7,9),(27168,7,10),(26774,7,11),(27064,7,12),(13401,8,8),(27184,8,9),(26724,8,10),(26983,8,11),(26776,8,12),(13274,9,9),(27071,9,10),(26539,9,11),(26907,9,12),(0x37ad8,9,46),(13436,10,10),(26996,10,11),(26852,10,12),(13122,11,11),(26320,11,12),(13065,12,12),(0x4d824,13,53),(0x1fab2,13,57),(5592,16,50),(67514,16,57),(75642,20,24),(0x1bf98,20,32),(0x189b5,20,35),(0xcb693,20,43),(0x37cb2,20,46),(0x4eb46,20,51),(27085,20,58),(84395,21,47),(31288,22,47),(75975,24,25),(0x89bf9,24,34),(38843,24,39),(0xafb80,24,44),(0xac0d3,24,45),(0x7e4f9,24,47),(0xe0e55,24,53),(0x1c906,24,56),(61932,25,48),(0x1d2c0,25,50),(47459,29,29),(0x200c5,29,32),(12743,29,36),(15810,29,39),(0x4cb30,29,44),(0x7b8fe,29,46),(0x1cfbe,29,49),(0x56b61,29,53),(0x283a7,29,55),(0x2d3b2,29,56),(0x508b4,29,57),(78929,32,55),(0xbd46e,34,43),(0x3b2dd,34,50),(0x247012,34,58),(0x18c684,36,48),(0x10c71c,36,50),(0x749c9,36,51),(61196,39,46),(31359,39,50),(25591,39,51),(18228,39,53),(18137,39,54),(18548,39,57),(0x14c11d,43,45),(0x1d5c0b,43,48),(0x896d9,43,50),(0x5b60d,43,52),(0x2dfa3,43,53),(0x48849,43,56),(0x231220,43,57),(0x24b65d,45,46),(0xed002,45,50),(0x7b338,46,47),(0x66be5,46,48),(0x1ec289,46,53),(0x37884,46,55),(25917,47,52),(0x110433,48,50),(0x7b042,50,57),(0x5dd0b,51,51),(0x6bd52,51,53),(0xda7ed,51,55),(0x755e3,51,57),(81581,55,58),(0xa5019,56,56),(0x6bcfe,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(147,![18,-10,40,-23,-19,-1,0,-23,0,15,-10,-8,0]),(99729,![1,0,-2,-2,0,4,0,0,0,-1,0,-3,-3]),(97,![10,-1,-18,-17,-2,40,3,-1,3,-8,3,-27,-29]),(2191,![3,2,-40,34,17,8,-9,1,-8,3,16,-2,-3]),(255,![5,-22,0,-26,10,36,9,2,-15,-1,15,-23,-40]),(929,![3,21,2,-16,17,29,-13,-30,-40,-7,-15,15,25]),(83,![19,-5,9,-4,6,-13,-40,32,-22,32,-16,11,-15])]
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
theorem conclusion : AffineWireTree.Solves t6353 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6353

namespace W113Vega13.C00.N6354
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6354
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6354.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1d9ab214001a22bc40c,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b02143a05370f3519321e2c1423021d0a190e150210020d3717]⟩,⟨2,0x5574604c7c99d2d6312,0x200100111100,[.raw 2 0x3fdf55f 25 0x12b02143a05370f35052c1423021d021502100c0e0c0d3715]⟩,⟨2,0x3a75d996b579bc21a32,0x1000120111100,[.raw 2 0x1fdf55f 14 0x13a01320131012e012b0a012c02]⟩,⟨2,0x2badc7783777f974858,0x101201010011,[.raw 2 0x377ddf5 31 0xf3a0a380a3605330a2f142e142b0e1d021b021a02192817013a0132013106]⟩,⟨2,0x1e5fc3aed307e206100,0x100100121100,[.raw 2 0x37df75f 10 0x12b020132012e012c06]⟩,⟨2,0x1b43866a30e5175d9fe,0x1001010210001,[.raw 2 0x1f77dfd 29 0x12d02373837363735032746233c20081e10160e140813028401028417]⟩,⟨2,0x58ae26713db0046a6c2,0x1001010110002,[.raw 2 0x1f775ff 19 0x12d02053805360a35053406210214020e190f]⟩,⟨2,0x37edce0a8cac96f07b2,0x2101001010011,[.raw 2 0x377ddf5 10 0x12f02013a0132013106]⟩,⟨2,0x1610eacb4834c032cf2,0x1201001010011,[.raw 2 0x1f7ddf5 14 0x12f02013a01320131012c012b0a]⟩,⟨2,0x8447e38ba66b4ce7f6,0x1001010111002,[.raw 2 0x1f7757f 10 0x1330130012d06013602]⟩,⟨2,0x21f8dab237a3853aa2c,0x1211011000011,[.raw 2 0x1d75ff5 25 0x143a05370f35052c1423021d021502100c0e0c0d3715012b02]⟩,⟨2,0x76215a2651f31b1f86,0x110021010111,[.raw 2 0x35fddd5 8 0x131020404013a02]⟩,⟨2,0x3c17108ba7463c7eab8,0x110201000111,[.raw 2 0x35fdfd5 8 0x13602013a020404]⟩,⟨2,0x1835ba72bbb409f8d6,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0x104b2cf24ef71d5757a,0x110101001012,[.raw 2 0x35ddf77 8 0x13502012d020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6354.length) := [(0x5345a5686584c9c90cc,13,47),(0x31079c30de1b9b187fa,13,48),(0x6fdc17f41b2ab3fc5ca,13,57),(0x28a3b8ee15702d15628,14,20),(0x193cab5756d6f1fa24,14,39),(0xff9b96383355520cc2a,14,46),(0x7cebf9bae535c5c5df2,14,47),(0x12f71c6b2fcfe10b8f7a,14,51),(0x970b5d2dc6b2c62d092,15,50),(0xb8cc1080513746a962,15,57),(0x1338bfaadb81fc313e8,17,29),(0x12f55a745052e042b1c,17,47),(0xa203890628a15fa5e66,18,46),(0x19f579d553582ec1dbc,18,51),(0x2ebabc9e6705f7b4de0,20,22),(0x1123dbd60bee3773416,20,56),(0x4f2178b10fc058b54b0,21,29),(0x8cc7981acc6b3c287a0,22,24),(0x11efb058d1c30375fd8,22,33),(0xb163a78654d9f4e4564,22,46),(0x4190b2479e123e55c5c,23,29),(0x2db0bcd15bf00560,24,50),(0x96455b77e70fa63fce0,24,53),(0x72705940993cf7820d8,24,55),(0x1eb020b26813da30fc8,24,56),(0x8bd10d3f57e040283b2,24,58),(0x1200300c277be7a88d0,25,29),(0x12c8ab6efce1f4c7f9c0,25,35),(0x48131b3f0057f1e962,25,48),(0x31afd42ea409b273e3a,25,50),(0x5d43919d2110f98d39c,25,58),(0x3ec4bf43aa87efb0f90,26,29),(0x17ec9f001912b5704f70,26,35),(0xa58da277a16104d878,26,47),(0x831e26ebd5f1c728c4c,26,50),(0x11e6b19f0874147554b6,26,56),(0x6d790603315b8548da8,27,56),(0x1831aac2e9f55bbd410,28,29),(0x455ab31589cc0c07e02,28,46),(0x2bef21b357fe1802cc,29,29),(0x3e8328335e0bdc09fc0,29,33),(0x32f726c8e57c32ac84,29,38),(0x240ae9a6010891c070,29,39),(0x6594d3c721d7e0d8fe4,29,48),(0x168aa3b8015eed8eea,30,50),(0xab710e000c1fa2431e,31,51),(0x3d3cc05d5dc13d1fdd0,32,32),(0x3f1ce43afeafb1ad0e0,32,35),(0x11bb6469770b854e7da,32,43),(0x614c1132f81670b7d8e,32,48),(0x851ec069cab0e106358,32,58),(0x1174248c45bd07af6064,33,47),(0x173e73136b0aa3b5a78,33,51),(0x81f403b415234f0d8f8,33,53),(0x17eb68b726f0c308a86,33,56),(0x881766417179f906d52,33,58),(0x1fcfcf5c446907cbc76,35,40),(0x2a3f549137189ce287,38,50),(0x158111c478edc22c732,38,58),(0x71b1619ddb63e5db55,39,46),(0xc5bc12a888ee0871e,39,47),(0x302432b47b2e4e4abe,39,51),(0xf7a441b34184bd6927,39,56),(0xbbe9adf2b9e2623b25,40,46),(0xfcb46df7158cf301f7,40,50),(0xf4b30c32e915cb0120,40,51),(0xa31ebf4b8915b29d53,40,57),(0xb5124f093352132f9,41,50),(0x24bcf8cac34f2b25e8,41,57),(0x132a6e5043a5618a1844,43,43),(0x2d82358b58030d591bd,43,45),(0xf7fc90ff98ed5762f3a,43,55),(0x55ec05495cfdbcfc7cc,45,45),(0x28d67f0b84435c4fa616,46,58),(0xd9ebf4105d8faeb9b02,47,47),(0x3423d0b3eee2dbc32dd,48,48),(0x1f2329a014e582c82c37,51,53)]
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
theorem conclusion : AffineWireTree.Solves t6354 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6354

namespace W113Vega13.C00.N6355
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6355
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6355.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x29860,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,28442,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b0201390135012d020608]⟩,⟨2,0x2d078,0x100101011021,[.raw 2 0x37ddd7d 10 0x135012e012b06013902]⟩,⟨2,12743,0x1001010110120,[.raw 2 0x1f775df 10 0x139012e012b06013502]⟩,⟨2,20732,0x1001210110100,[.raw 2 0x1f775df 32 0x1aa39283864376431462d1e2b012a46240c20361d0c1901901802a719013502]⟩,⟨2,0x2e0c2,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x199d7,0x110101001112,[.raw 2 0x35ddf57 19 0x53805360a35053406210214020e190f012d02]⟩,⟨2,41147,0x1001010110002,[.raw 2 0x1f775ff 19 0x12d02053805360a35053406210214020e190f]⟩,⟨2,50188,0x1001010111002,[.raw 2 0x1f7757f 10 0x1330130012d06013602]⟩,⟨2,20101,0x1001010210001,[.raw 2 0x1f77dfd 28 0x12d026e3937386e35372b03271e211e20081e16190816081301cd17]⟩,⟨2,71968,0x1011011020011,[.raw 2 0x1d75ff5 10 0x132012e012c06012b02]⟩,⟨2,91446,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,15184,0x110201001011,[.raw 2 0x35fdf75 32 0x1350201aa39283864376431462d1e2b012a46240c20361d0c1901901802a719]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6355.length) := [(2825,0,0),(7241,0,1),(6284,0,2),(6583,0,3),(6496,0,4),(5828,0,5),(7445,0,6),(5627,0,7),(7646,0,8),(6288,0,9),(7259,0,10),(6418,0,11),(6548,0,12),(2895,1,1),(6861,1,2),(6350,1,3),(6395,1,4),(7089,1,5),(5570,1,6),(7030,1,7),(5231,1,8),(6597,1,9),(5808,1,10),(6623,1,11),(6561,1,12),(2896,2,2),(6533,2,3),(7028,2,4),(7253,2,5),(6258,2,6),(6745,2,7),(5983,2,8),(5675,2,9),(6651,2,10),(6148,2,11),(6546,2,12),(3883,3,3),(6321,3,4),(5296,3,5),(6219,3,6),(6378,3,7),(6814,3,8),(7390,3,9),(6400,3,10),(7065,3,11),(7001,3,12),(0x2e0fe8,3,43),(0x1d8b2e,3,53),(0x143ffd,3,55),(3103,4,4),(6021,4,5),(6652,4,6),(5955,4,7),(6694,4,8),(6942,4,9),(6509,4,10),(6834,4,11),(6672,4,12),(3292,5,5),(7427,5,6),(5431,5,7),(7086,5,8),(6163,5,9),(6890,5,10),(6283,5,11),(6500,5,12),(2733,6,6),(7732,6,7),(5268,6,8),(6373,6,9),(5671,6,10),(6296,6,11),(5977,6,12),(2788,7,7),(8182,7,8),(6756,7,9),(7108,7,10),(6479,7,11),(6311,7,12),(2717,8,8),(6646,8,9),(5547,8,10),(6382,8,11),(5777,8,12),(3222,9,9),(6665,9,10),(6510,9,11),(6603,9,12),(0x4f3eb,9,55),(2912,10,10),(6527,10,11),(6347,10,12),(3281,11,11),(6812,11,12),(3596,12,12),(3786,13,50),(78074,16,50),(29357,17,55),(0x70161,20,51),(78441,20,55),(19212,24,38),(3651,24,39),(0xc0806,24,44),(19293,24,51),(0x174ca2,24,53),(0x31cfe,24,55),(0x484b9,24,56),(76566,29,29),(97660,29,32),(0x7a2d9,29,36),(2692,29,38),(2492,29,39),(0x8efcf,29,44),(0xcff06,29,46),(0x4e6b8,29,51),(0x5dfe3,29,53),(0x43b32,29,56),(0x87391,32,34),(0x2be1a,32,43),(0x15640c,32,53),(2608,32,57),(0x23593,33,55),(0xbb1a2,35,43),(0x319c3,35,46),(0x453f9,36,50),(92946,39,46),(9429,39,47),(22439,39,50),(14753,39,51),(8264,40,43),(240,40,46),(0x27aad2,43,45),(0x7d97a,43,46),(0x192517,43,48),(0x11c3b9,43,50),(0xc030b,43,53),(0xde55f,43,55),(0x30e610,45,46),(0xadd9f,45,48),(0x1489f0,45,50),(0xbe5aa,46,48),(0x106f58,46,50),(0x14aca0,46,53),(0x23d46,46,56),(1152,47,47),(0x6a208,47,51),(0x81b79,47,55),(0xc7b93,48,50),(0x6f27e,50,55),(0xc4fe9,50,57),(0xbef7c,51,51),(0x7054a,51,53),(0xf65b4,51,55),(0x26b84,51,56),(43000,52,55),(0xe83af,52,57),(0x2ae37,53,55),(0x107111,54,56),(0x4512f,55,56),(0xe0e37,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(37,![14,-18,40,-16,-27,-13,-1,-11,0,27,-14,13,0]),(440,![3,-3,-10,40,4,-27,-10,4,5,19,-1,13,13]),(11,![7,-18,-15,-2,-10,-11,11,28,33,5,-3,-12,-40]),(41941,![3,-2,-1,0,1,2,-3,3,-4,0,-2,0,-1]),(307,![29,-25,-7,4,7,23,-35,35,-40,0,-23,0,-7]),(0x8c6d9,![4,2,-3,-2,-1,-3,2,1,-2,0,2,0,1]),(69374,![0,2,4,-3,-3,0,0,-2,0,1,-3,1,2]),(48333,![0,3,-2,-1,3,4,-1,-4,-2,-2,2,-2,2]),(0x18cb7,![1,3,-1,4,1,-2,-1,0,-1,1,-2,1,2])]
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
theorem conclusion : AffineWireTree.Solves t6355 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6355

namespace W113Vega13.C00.N6359
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6359
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6359.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,84398,0x1001010111002,[.raw 2 0x1f7757f 10 0x1330130012d06013602]⟩,⟨2,0x4d483,0x200100111100,[.raw 2 0x3fdf55f 38 0x12b0205a33b05a33801e13501af343233322f322e05a32c0b2a1f282627141602a20e10ff1b]⟩,⟨2,73013,0x100100121100,[.raw 2 0x37df75f 8 0x12b020138020604]⟩,⟨2,25661,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,12971,0x1011011020011,[.raw 2 0x1d75ff5 8 0x138020604012b02]⟩,⟨2,67112,0x1211011000011,[.raw 2 0x1d75ff5 38 0x5a33b05a33801e13501af343233322f322e05a32c0b2a1f282627141602a20e10ff1b012b02]⟩,⟨2,47080,0x211011000011,[.raw 2 0x3d75ff5 28 0x12c02193b0a382837283437322d2f782b022706180c10060f01a517]⟩,⟨2,70599,0x1200100111100,[.raw 2 0x1fdf55f 28 0x193b0a382837283437322d2f782b022706180c10060f01a517012c02]⟩,⟨2,0x22ca7,0x110101010012,[.raw 2 0x35dddf7 31 0x413b41381936233537330a3101290284240a2232204e1d181902c019013402]⟩,⟨2,0x228f3,0x110101000112,[.raw 2 0x35ddfd7 10 0x1360201330130012d06]⟩,⟨2,48,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,18511,0x110101021110,[.raw 2 0x35ddf57 8 0x13a020104012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6359.length) := [(2362,0,0),(6219,0,1),(6075,0,2),(3601,0,3),(3446,0,4),(5162,0,5),(4236,0,6),(3623,0,7),(2991,0,8),(3364,0,9),(3135,0,10),(5731,0,11),(4283,0,12),(2341,1,1),(4820,1,2),(3366,1,3),(5015,1,4),(6059,1,5),(1755,1,6),(4240,1,7),(3924,1,8),(2299,1,9),(4884,1,10),(4920,1,11),(2888,1,12),(2646,2,2),(3216,2,3),(4531,2,4),(4952,2,5),(2379,2,6),(4837,2,7),(3762,2,8),(2956,2,9),(4545,2,10),(5265,2,11),(3207,2,12),(2525,3,3),(4909,3,4),(4198,3,5),(5619,3,6),(4419,3,7),(6086,3,8),(5740,3,9),(4669,3,10),(3249,3,11),(4699,3,12),(0x25b293,3,45),(0xb822a,3,53),(2028,4,4),(4171,4,5),(5404,4,6),(4210,4,7),(4181,4,8),(4967,4,9),(4258,4,10),(4468,4,11),(5246,4,12),(2780,5,5),(3796,5,6),(4021,5,7),(2316,5,8),(2922,5,9),(3314,5,10),(5428,5,11),(4227,5,12),(2558,6,6),(5295,6,7),(6719,6,8),(6048,6,9),(6009,6,10),(2517,6,11),(4653,6,12),(2052,7,7),(5245,7,8),(5163,7,9),(4309,7,10),(4371,7,11),(4736,7,12),(2167,8,8),(6470,8,9),(4691,8,10),(4023,8,11),(6291,8,12),(3347,9,9),(5660,9,10),(2902,9,11),(5313,9,12),(1971,10,10),(4472,10,11),(5225,10,12),(2588,11,11),(3239,11,12),(2098,12,12),(0xc9f7b,12,53),(0xc4dd5,13,53),(0x35915,14,53),(12289,17,53),(0x6310d,20,49),(0x63141,20,52),(64173,20,54),(4834,22,39),(6391,24,32),(0x4d8cd,24,34),(0x1a28a2,24,35),(47604,24,39),(0xa585f,24,45),(0x5a77b,24,50),(0xe873e,24,53),(70418,24,57),(16711,25,57),(0x1d6eb,26,53),(11404,29,39),(68740,29,55),(65216,31,53),(0x19195,31,57),(0x31b70,32,43),(0xae03f,32,53),(7902,33,39),(0x4be3f,33,53),(0x2dd607,34,58),(0x19121f,35,52),(68346,36,43),(12965,36,48),(0x9a94a,36,50),(0x215bc,36,57),(31941,39,46),(25335,39,50),(4578,39,52),(15638,39,53),(12787,39,54),(42726,39,56),(39004,39,58),(8058,39,59),(0x2ee18,43,43),(0xf6aff,43,45),(0xe6dfd,43,48),(0x1c7cb,43,50),(0x7459f,43,54),(50735,44,52),(0x17cdfa,45,46),(0x56a20,45,48),(0x107702,45,56),(0x24f12,45,57),(0x84499,45,58),(0x94716,45,59),(0x56296,46,53),(0x5fb56,46,55),(0x14d3b3,46,57),(0x25c50,48,50),(0x3e739,50,55),(0x61854,50,59),(0xa973d,51,52),(0x18eeb,51,59),(0x1d24b,52,56),(0x4b86e,52,57),(0xe8139,52,59),(85984,53,59),(0x25aaa,55,56),(0x64b11,55,58),(0x4291b,56,59),(0x4ea1a,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(226,![18,-19,23,-35,-17,-3,1,8,40,18,-6,-1,-32]),(52121,![1,0,3,-1,0,1,-2,-1,0,-4,-1,1,0]),(2446,![2,-17,35,-22,-16,-40,3,14,25,9,-2,14,1]),(702,![25,-39,-20,-11,20,14,-32,12,40,-3,31,-24,-31]),(1227,![16,9,-24,4,13,-34,-9,40,-28,5,5,3,0]),(143,![20,29,27,-32,-3,16,-40,-2,-21,-34,-2,24,-26]),(267,![7,-10,-18,40,11,-2,-11,7,-38,-15,25,-2,27]),(1691,![9,-17,-15,9,3,40,3,-12,11,-10,-2,-20,-15]),(258,![20,31,25,-11,-14,30,-18,-18,-40,-39,-31,27,-5])]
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
theorem conclusion : AffineWireTree.Solves t6359 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6359

namespace W113Vega13.C00.N6360
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6360
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6360.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x256aa,0x200100111100,[.raw 2 0x3fdf55f 25 0x12b020a38143705350534142c01270a230416020e060d2d15]⟩,⟨2,0x3151c,0x1001010111002,[.raw 2 0x1f7757f 10 0x1330130012d06013602]⟩,⟨2,85637,0x110101021100,[.raw 2 0x35ddf5f 8 0x13a02012e022204]⟩,⟨2,0x211c5,0x100100121100,[.raw 2 0x37df75f 8 0x12b020138020604]⟩,⟨2,52078,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201360133013006]⟩,⟨2,0x46899,0x1102001010011,[.raw 2 0x17fddf5 6 0x12f02013b02]⟩,⟨2,28261,0x110101001112,[.raw 2 0x35ddf57 10 0x1360133013006012d02]⟩,⟨2,54213,0x110101021110,[.raw 2 0x35ddf57 8 0x13a020104012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6360.length) := [(16096,0,0),(32167,0,1),(32229,0,2),(32246,0,3),(32164,0,4),(32454,0,5),(32385,0,6),(32444,0,7),(32267,0,8),(32184,0,9),(32213,0,10),(32104,0,11),(32270,0,12),(16052,1,1),(31714,1,2),(32377,1,3),(32509,1,4),(32679,1,5),(32450,1,6),(32573,1,7),(31920,1,8),(31867,1,9),(32536,1,10),(32135,1,11),(31931,1,12),(0xb8f86,1,52),(0x691ab,1,59),(15562,2,2),(32173,2,3),(32601,2,4),(33305,2,5),(33040,2,6),(33093,2,7),(31834,2,8),(31421,2,9),(32458,2,10),(31753,2,11),(31059,2,12),(16296,3,3),(32470,3,4),(32150,3,5),(31897,3,6),(32062,3,7),(32113,3,8),(32102,3,9),(32535,3,10),(32374,3,11),(32756,3,12),(16161,4,4),(31937,4,5),(31777,4,6),(32046,4,7),(32028,4,8),(32532,4,9),(32455,4,10),(32564,4,11),(32724,4,12),(15687,5,5),(31785,5,6),(31548,5,7),(32890,5,8),(33061,5,9),(31859,5,10),(32642,5,11),(33082,5,12),(16181,6,6),(31969,6,7),(32966,6,8),(32909,6,9),(31772,6,10),(32411,6,11),(32393,6,12),(15906,7,7),(32601,7,8),(32994,7,9),(31973,7,10),(32676,7,11),(32494,7,12),(16353,8,8),(31782,8,9),(32014,8,10),(31709,8,11),(31987,8,12),(15899,9,9),(32437,9,10),(32016,9,11),(31068,9,12),(16295,10,10),(32669,10,11),(32669,10,12),(16156,11,11),(31628,11,12),(16348,12,12),(0x31470,16,43),(0x38e68,18,43),(0x3cb14,20,50),(0x1b219,20,59),(0x3982d,22,59),(0xbf4a5,24,35),(12816,24,39),(71084,24,45),(12519,24,52),(0x7a9c9,24,53),(0x70909,24,55),(0x4fcf8,25,57),(0x24931,29,35),(15304,29,39),(77097,29,51),(0x5505f,29,54),(0xfe748,29,55),(0x1b7cf,29,59),(71247,33,57),(78620,33,59),(0x31767d,34,46),(0x6978f,34,50),(0xcd6ec,34,51),(0x9dc78,34,58),(0x1e6933,35,43),(0x163d00,35,45),(0x171cd7,35,48),(0x49fa49,35,53),(0x21f8ae,36,52),(0x1c6a84,36,53),(10234,36,55),(0x7ee89,36,57),(15493,39,43),(99241,39,46),(23119,39,51),(9484,39,52),(62824,39,53),(79,39,54),(0x24e89,43,43),(53081,43,47),(0xc8e08,43,48),(0x50775,43,50),(0x2a618,43,51),(0x9ed63,43,52),(0xb40f5,43,53),(0x394dc,43,55),(0x10fd45,45,45),(0x14283d,45,46),(0x323e81,45,48),(0xd1e44,45,51),(0x71ef3,46,52),(0x2802a0,46,53),(0x8d3da,46,55),(0x1330e7,46,57),(0x32514,46,59),(0x26b16,48,51),(50993,48,53),(0xd9a7f,48,59),(0x29c31,50,50),(0x487d8,50,53),(0xedc4c,50,57),(0x237cf,50,59),(0x120561,51,52),(0x10edd0,51,53),(0x1e3472,51,55),(0xccb76,52,56),(0x955f9,52,58),(0x1134ae,53,56),(0x1ad5e1,53,57),(32804,54,54),(0x1bb28,54,55),(0x66292,54,59),(48709,55,55),(86952,55,56),(0xd50fa,55,58),(0x8a5ec,57,58),(0x968b7,58,59),(0xcff18,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(636,![4,17,40,-3,-12,-35,-20,-25,17,31,-10,18,27]),(653,![5,-8,17,-29,-21,4,31,12,24,19,-29,-6,-40]),(2139,![5,-7,-6,3,-16,13,11,-8,37,-22,-17,-30,40])]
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
theorem conclusion : AffineWireTree.Solves t6360 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6360

namespace W113Vega13.C00.N6361
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6361
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6361.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2967e2305cc5d37088e,0x1011011020011,[.raw 2 0x1d75ff5 8 0x138020604012b02]⟩,⟨2,0x105de2e60f14ed865766,0x200100111100,[.raw 2 0x3fdf55f 38 0x12b0201af3a323901963801963701af353233322e642c07280d2701c82301a00e500d06d21b]⟩,⟨2,0x44dc57bb64eca415b9c,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b02013a0132012c020608]⟩,⟨2,0x3da35d0151b9486a586e,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020135020204]⟩,⟨2,0x2c6bc47436f6d5d3123c,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013a02]⟩,⟨2,0x10c89d1e206f263949ba,0x1001010111002,[.raw 2 0x1f7757f 10 0x1330130012d06013602]⟩,⟨2,0x864fb2e3c247b7b11b0,0x100100121100,[.raw 2 0x37df75f 8 0x12b020138020604]⟩,⟨2,0x2c78455dc7f376e22d30,0x1211011000011,[.raw 2 0x1d75ff5 38 0x1af3a323901963801963701af353233322e642c07280d2701c82301a00e500d06d21b012b02]⟩,⟨2,0xb8f322075c2e52aaea8,0x1001011020011,[.raw 2 0x1f75ff5 10 0x12e020132012c012b06]⟩,⟨2,0x2599fceefafb9394b94,0x110101000112,[.raw 2 0x35ddfd7 10 0x1360201330130012d06]⟩,⟨2,0x1ce19390d8261ea17504,0x1200100111100,[.raw 2 0x1fdf55f 27 0x53a1e3705340f331e32192f2d2b01271423081804104617012c02]⟩,⟨2,0x15e916d35cccdba0e43c,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0xbc0afc62e0d4432c348,0x110101001012,[.raw 2 0x35ddf77 8 0x13502012d020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6361.length) := [(0x73f17b84a33ed4e8bf68,13,53),(0x12348644a42b94aac114,14,14),(0x3fbb3ab170d17e9ef424,14,24),(0x1e088aedaa3337dc786,14,39),(0x44652589bf6e01d4065c,14,51),(0x190979ba97ae9e17530,14,54),(0x6c553f4d51da2fa727a,14,55),(0x21fbc4f72569fbc2f128,15,48),(0x133bd15cd54190bbf76e,15,50),(0x188c52d0829c61b07410,16,47),(0x716f55a13a61abdf5d3a,16,50),(0x36e669c6f4e31645c02c,16,51),(0x2076450e4fdc52fc17b0,16,52),(0x1e9d77d99aa6f7d7a3a2,17,50),(0x23f66767e3c75dd19aba,18,56),(0x15a47f0ecb82a9cfa1e,20,49),(0x29273f7598cbd91ed5c8,20,51),(0x8cbe5a049a2ca8410,21,39),(0x15dbd5a8fe4a1ed370c6,21,57),(0xdc91cd82c591831df58,22,24),(0x3439333cbc1a55ecd80e,22,51),(0x26645725bdf926bfb37a,22,55),(0xb0a5db96690d27f7542,22,56),(0x386f5e9123b4eea48d2e,23,56),(0x24b9168b2fec3f93654a,23,57),(0x67eae44927782cd5f68,24,39),(0x16c96eb85c1bca3660c,24,40),(0x80a05ff986576450e,24,42),(0x4bfaf5aa90d3ddc54d46,24,52),(0xc8559e844a3eb5ef83f8,24,53),(0xf72b9bc9009be571c960,24,58),(0x6966a4dad107428dc7f4,25,50),(0x58e4b8fbbe3ea153bfde,25,57),(0x11430ce042deb34742cc2,25,58),(0x290a029944be78104498,26,43),(0xd7bd5abd6b648d2f2be,26,50),(0x1b2319a2a8077b568806,26,56),(0xd197b02178b66353598,26,57),(0x348828b5ab6a4cc551be,26,58),(0x5207ac66a26a1d822a80,27,54),(0x4552f3be5f6b69210bfa,29,46),(0x329cd68d9dd551426ccc,30,58),(0x1ded9e8869b2093b67a6,31,53),(0x39311aeea28a56a6ae7c,31,54),(0x5bba72c9bd9042d2716,31,55),(0x28dfb08b528dbeda61b8,31,56),(0x3db14c70f571f0c3149c,31,57),(0x308c35ef479bbf14aa8a,31,58),(0x2cd78908aa19f781aab4,32,32),(0x49392086ab4888a499da,32,48),(0x113e14c0b71119484da,32,50),(0x13f9a6b032a7f29dcdae,33,51),(0x4aff9e44f63b771c4842,33,55),(0xa2aeeea2b5ac833a6858,33,57),(0x789406781e652b814342,33,58),(0xbb278fdc52144e12771,38,57),(0xe614cc54dce2ba185fb,38,58),(0xd48d25b95a13602e982,39,46),(0x4601e78e2904a9a430,39,49),(0xb4c226ea0f717d46222,39,54),(0x1542654a3a4a174afe5,39,56),(0x96e281955b2dd1f7461,39,57),(0x214a42d2bf3790797b5,40,57),(0x145475194da2a3e0daf,41,48),(0x1318ca67cef0cd9888f,41,57),(0x108dcaec275d0632a81,42,57),(0xac36f9d3ad37655c2529,43,43),(0x49f254c279ce37ac6d86,43,47),(0xc2415f5ce3a5b19f4d81,43,48),(0x44b1db6e86a792320ab8,43,50),(0xdddfcda027be8e851ecf,47,47),(0x6bb728ec68f4ea90ee55,47,50),(0x521c499018e1ecd86a97,47,51),(0x178bee0c16986a2d1bec,51,51),(0x1111032da08521e89d986,51,53),(0x18f433de454c010a233,51,55),(0x33cfd98c60e26818582a,52,55),(0x8c21b15e0c645e94110,52,56),(0x1d57d31766c4675de30e,55,55)]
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
theorem conclusion : AffineWireTree.Solves t6361 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6361

namespace W113Vega13.C00.N6364
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6364
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6364.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x11be6d5286de59bdb78e5e4,0x110201010001,[.raw 2 0x35fddfd 17 0x13b02053a0539021e021d041802140a0d]⟩,⟨2,0x7cae538877e44245f57e78,0x110101010002,[.raw 2 0x35dddff 27 0x13b020f3a0a39053514340a2b021e041b0a1a0419041606143c17]⟩,⟨2,0xf317c996e5af2271118c0,0x110101011002,[.raw 2 0x35ddd7f 12 0x13b01330130060139020904]⟩,⟨2,0x9e57d18796f86f3e892ede,0x200100111100,[.raw 2 0x3fdf55f 32 0x12b027d3b01af3a01af3901af38323501af2c022a09280e275a0e6e0d06d217]⟩,⟨2,0x570261321ffff4af8e29ec,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b02013901320130022c08]⟩,⟨2,0x17f9de69dd6c5c55b0a090,0x1200100111100,[.raw 2 0x1fdf55f 32 0x1e3a14391e3732321e2f0a2d642b01270818021106100c0f040e01911b012c02]⟩,⟨2,0x1cf06b122c82aa19e8146a,0x1211011000011,[.raw 2 0x1d75ff5 32 0x7d3b01af3a01af3901af38323501af2c022a09280e275a0e6e0d06d217012b02]⟩,⟨2,0xea9be745b786aec892b94,0x1001010111002,[.raw 2 0x1f7757f 10 0x1330130012d06013602]⟩,⟨2,0x96ae09f9241005d7f75d6,0x210101010001,[.raw 2 0x3ddddfd 29 0x13b020f3a0f390f381933192f0a2d0f2c282b03271e23041a0c184119]⟩,⟨2,0x671d3b47b2532a69201962,0x1001011020011,[.raw 2 0x1f75ff5 10 0x12e020132012c012b06]⟩,⟨2,0x10dd6b51493e5646682aee,0x1001010110002,[.raw 2 0x1f775ff 21 0x12d02053a0a360535053404210220021f02141911]⟩,⟨2,0xb36398ee5e6995adf33014,0x1001010210001,[.raw 2 0x1f77dfd 17 0x12d02053a05390420021e021d02140a0d]⟩,⟨2,0x483c6fecb99d6c90053982,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x45f9bedb8b30c1c26550e4,0x1001010101112,[.raw 2 0x1f77757 27 0xf3a0a39053514340a2b021e041b0a1a0419041606143c17013b02]⟩,⟨2,0x4d405775bd35136cf9e760,0x1011010020011,[.raw 2 0x1d77ff5 8 0x13802012b020604]⟩,⟨2,0x4df14e5b1b387460f3afaa,0x110101001112,[.raw 2 0x35ddf57 21 0x53a0a360535053404210220021f02141911012d02]⟩,⟨2,0x3eee60b3c42dd7292fe66,0x100100121100,[.raw 2 0x37df75f 8 0x12b020138020604]⟩,⟨2,0x1054082ec4a32c2c4ba3d8,0x1010100121100,[.raw 2 0x1ddf75f 10 0x13202012e012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6364.length) := [(0x16f96bf53179442c3620b58,13,24),(0x29df2ae0e197d754b2ef58,13,29),(0x21e3c947540934cec674094,13,58),(0x173274161383c260987640,14,14),(0x14829790f7240b00729832a,14,51),(0x40dc5e312775d45c2b817e,14,55),(0x75673f6968d449e2ae8988,14,57),(0x1dece845f700dd47105fd6,14,58),(0x11e7af628f785ae68752c5c,15,43),(0x6bbfa907c51289dc75ae94,15,58),(0x7f6d29e00891cbddc4ec,16,24),(0x24421daedcb9f648d3c09a,16,50),(0x108715cdba368285aa67fb6,16,56),(0x2c93519229315707081e122,17,43),(0x3eac3b74ca37424906a40a,19,43),(0x6b3f8a85def5f0c6f253fe,19,47),(0x37bcddc322c521deb02e30,20,32),(0x199b8135f1ef9779ee59c,20,39),(0x5c8f2a71d4a5519c9391c2,20,46),(0x275839b21fab9943a92ed8,20,49),(0x5bdfd7ba2e688f1bff0e56,21,58),(0x2cad185271592d3642b2c0,22,22),(0xc0ba8a42f17845575867c8,22,35),(0x4b08f36df4b88c6a2b9cc,23,32),(0xc74325420696b11f3ebcc,24,25),(0x7685dcc41d2a90a58bf40,24,32),(0xa097b50385503b13b6df0,24,38),(0x33398d554df3e043c10532,24,39),(0x605a09d36508539dfc294,24,41),(0x397fb8c0441a95f40daa28,25,25),(0x4cebf078aa42593939364c,25,26),(0xa8bbe9fe16b309e96bbac,25,29),(0x4d1a1f0fe37a2232f7bdc,25,48),(0x20c87c3bd84e2750f07f3c,26,26),(0x2d7bbf41f53ffed70b88e8,26,57),(0x1198d795c57b84a4998b676,26,58),(0x423083eebd61ce2398031e,27,49),(0x752ecd2f8b951f36f49338,27,59),(0x608ee0bee7080a7d3c02c0,28,32),(0x46dc26037abd939b9ffebc,29,29),(0x313c9da7ce348f7a2ef8c8,29,31),(0x16a21953896c906bd3b574,29,38),(0x154048e2cb6086b73b7bb4,29,39),(0x13729cf59d26188516722d8,29,46),(0x5d8724a63c7619a1709aa0,29,55),(0x1339f793c56d92d9202eb3e,31,51),(0x1548ae5f8d63795244e41b2,31,56),(0xf8791ffd83491e7999984,32,39),(0x1084107c52aaf8fd1caed2,32,42),(0xc9838f85c5e42ca0172fa8,32,48),(0x649fce66f699c9f30655c,33,39),(0x33cfa22380276155d18f72,33,53),(0x1244a9f0a3914f506bc35ba,33,55),(0x11d1caac8b4b576483ee6fe,33,58),(0x414d568303c19be998b32e,38,52),(0x50202c6c2a7538dcf9901c,38,53),(0x4662a8b0a80b0a0d407b54,38,57),(0x137d14af28da8d1a8c96a1,38,58),(0x5b3223df8d2952896a0d3,39,39),(0x2a4d196543e5d9d81ae484,39,46),(0x1dfd0afde8ee90174a676a,39,49),(0x1c6e4e43525d98e05bd09d,39,50),(0x16b6ea32193529807dbc39,39,54),(0x184c22def13900baeef72d,40,52),(0x21ba832a2be0171ac00e47,40,56),(0x9da21c9d718fb9be1534c,40,58),(0x3cda6feeba90976804212e,40,59),(0x2380b388c84b80868f390f,41,46),(0xea437b1ca8bec7e355f9a,41,58),(0x1390115d205299cd31380,42,46),(0x2623c92c247a757615fb2,42,47),(0x1d372ff1e5aa010d75fe36,42,49),(0x3860750a979b560f114eea,42,56),(0x175bd30ac6463fc1c7f4df,42,59)]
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
theorem conclusion : AffineWireTree.Solves t6364 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6364

namespace W113Vega13.C00.N6365
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6365
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6365.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x29ace44ba090c4b1c,0x1011011020011,[.raw 2 0x1d75ff5 8 0x138020604012b02]⟩,⟨2,0xabfcf62dd3252541b0,0x2110101010001,[.raw 2 0x35dddfd 10 0x1370132012c06013b02]⟩,⟨2,0xd8b93d8e533236e4ec,0x1211011000011,[.raw 2 0x1d75ff5 39 0x1e13a01e13903db3801fa3701e13503db2c042a12281c2701fa2301e60e01aa0d0ea119012b02]⟩,⟨2,0x1d6b99f8e4edb15646,0x200100111100,[.raw 2 0x3fdf55f 39 0x12b0201e13a01e13903db3801fa3701e13503db2c042a12281c2701fa2301e60e01aa0d0ea119]⟩,⟨2,0x8a22b598ea1e5c827c,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b02013901320130022c08]⟩,⟨2,0x41f41886dd167ec37c,0x1001010111002,[.raw 2 0x1f7757f 10 0x1330130012d06013602]⟩,⟨2,0x5e38fa852acda24d24,0x1001010210001,[.raw 2 0x1f77dfd 26 0x12d02373b37393735032708213420081e161d08160813019615]⟩,⟨2,0xda995bd43b18813c68,0x1001010110002,[.raw 2 0x1f775ff 21 0x12d02053a0a360535053404210220021f02141911]⟩,⟨2,0x647ac75d2a20ec9d54,0x1001010201110,[.raw 2 0x1f77f57 31 0x13b024b39193819377d3501c82d192c032a0129012832247820281d01fa19]⟩,⟨2,0xb0f59553dd26acc374,0x1200100111100,[.raw 2 0x1fdf55f 32 0x1e3a14391e3732321e2f0a2d642b01270818021106100c0f040e01911b012c02]⟩,⟨2,0x1c67fa64d7a275238c,0x1001011020011,[.raw 2 0x1f75ff5 10 0x12e020132012c012b06]⟩,⟨2,0x4b746dc06a2b2b7d9c,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0x7eea3aa6006e7c70,0x110101001112,[.raw 2 0x35ddf57 21 0x53a0a360535053404210220021f02141911012d02]⟩,⟨2,0x47d6de51bc74a001b6,0x100100121100,[.raw 2 0x37df75f 8 0x12b020138020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6365.length) := [(0x18511642d829fb20296,14,55),(0x6d12ce5fc2b0d66980,15,50),(0xab4ea7cb984e303398,15,55),(0x22861e0f8fb54efab4,15,58),(0x145918d0b237072714,16,50),(0xc7a14f0319504266,16,55),(0xeaf5638270858510c6,16,56),(0x967e44ede01fdf9cb4,17,55),(0x3373867b4f014e3d76,18,55),(0x159181d53d927fd521c,18,56),(0xd0562f50bca3f95428,19,50),(0x2df9cad4c9ceeb894a4,20,46),(0x9a40ffcfd2fa5603c4,20,49),(0x624e8347be88548b8,22,24),(0xf45261f1974c7e53c8,22,56),(0x2c2ce55c854e2910148,23,45),(0x10e751b2729752a8c2,23,56),(0xe13cdb3eeefb872f8,24,25),(0x24400507e1eff25ae8,24,29),(0x28c04a8f38669afb80,24,34),(0x248e92d76a9750ed04,24,39),(0x58e7b618f43e9360c,24,41),(0x1332e783a26520ee6c,24,42),(0xbc5bd03d1a2421b718,24,53),(0xca65708a234bff208c,25,45),(0xb9c553abe9424fad94,25,48),(0x4770e7d69c3095dba0,26,45),(0x594ee565ea939650ac,26,50),(0x918b94c667480e2450,26,56),(0x9b8e616d18083d4118,26,57),(0x16b65d6c27a87c8969c,26,58),(0x2083c1c3231dba37004,27,44),(0x67473acc93334e40e0,27,54),(0x2e8992e5c680ebe5d4,28,55),(0x9c4867becae431fdac,29,29),(0xcc2cc20bb29968014c,29,30),(0x5b19a41120ba62462,29,38),(0x1d550e71a941a4df77e,29,46),(0x1cc0fe9eaf3aaf71598,29,55),(0xaae92b0aba14ea88d0,30,50),(0x140b8652281adf5cd40,31,52),(0x251982b5514386eab14,31,53),(0x4f94c7a6870dd21018,31,56),(0x59b8c04385dbecead8,32,32),(0xae044204c39d14e44,32,40),(0x3d396455f93e0f0a4,32,42),(0x134cf102b5cf54dc118,32,45),(0x30e2d3bb323e0603494,32,48),(0x1fd122608e7eb15118,33,45),(0xf8e873e87dbcb461bc,33,53),(0x57eff1a6e710d8f3e2,33,55),(0x71ae729be307d7b9a,38,44),(0x33749df2e3139d4bb0,38,52),(0x71a6a4e1e5dfb00cac,38,53),(0x2152be5405fe265e14,38,54),(0x73f2f89814c4196e2,40,50),(0x2a0de3111a69b8eca5,40,56),(0x2e1d0b84e34b880fe,41,50),(0x7565f4b928896a960,42,50),(0x45db7c230a9d323e496,43,43),(0x22a4835a59527fecb92,43,47),(0x2e44f62b49a2f462497,43,50),(0x204a4223f6f6dbb52c7,43,58),(0x25ea5c743b1f6053ca,45,48),(0x3e446a0779846516eca,46,58),(0xf115b4ee91ef3dc0e4,47,58),(0x65aba65dca47b9518c,48,48),(0x1d08d793891513397d2,49,54),(0x1bf5d3b0084536ae5ce,50,57),(0x2ae1243b333adff6fa,51,51),(0xa319f5fce996ba68e8,51,53),(0x1ad4f3087f79c0bf4fb,51,55),(0x9f0fc332f52e63c5db,53,56),(0x164a72de53baff440ec,55,58),(0xe61578a7bc18a0550,56,57),(0x12e75ba9d78071a96f,56,58),(0x181db62780f0ea7f11a,57,59),(0x1a7bd74eb2369473d6e,59,59)]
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
theorem conclusion : AffineWireTree.Solves t6365 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6365

namespace W113Vega13.C00.N6368
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6368
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6368.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x21190835ecf1f6ed9d15c6,0x110001020011,[.raw 2 0x35fdff5 22 0x13c02012a01290128012701261421141a461801af11]⟩,⟨2,0x6bbdff70086146a5395b4,0x100100211100,[.raw 2 0x37dfd5f 32 0x12b027d3c193b193a193801c835193001e12d022808271e196e151e14039019]⟩,⟨2,0x1d914c4b4a43a575702e5e,0x200100111100,[.raw 2 0x3fdf55f 34 0x12b02323c193b4b3802ac371933192f192d02ac2c01280e276416140e3c0d04d81b]⟩,⟨2,0x1305bb712dd7d3265326ec,0x111021000011,[.raw 2 0x357dff5 27 0x12c020a3c0a3b0a3905370533053214240220021f0e1802102317]⟩,⟨2,0x11ed2acf985fd3b84498a,0x211011000011,[.raw 2 0x3d75ff5 27 0x12c02053b05390a3814370a34053314320f2f2d2b012702103217]⟩,⟨2,0x1ffc15558f32c5b961bbde,0x1000120111100,[.raw 2 0x1fdf55f 27 0xa3c0a3b0a3905370533053214240220021f0e1802102317012c02]⟩,⟨2,0x26cce081c1f40cd5614674,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x61fb933cd53a4d1985352e,0x210001010011,[.raw 2 0x3dfddf5 32 0x13c027d377d3401af33192f7d2d01962b022a01281127321d50180a1202c519]⟩,⟨2,0x18c60367b019dfa42c4506,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0x666033dbb283bea8dc74e,0x101101211000,[.raw 2 0x375dd7f 12 0x130012c012b060139020a04]⟩,⟨2,0x893ed3ffec2b239f39bb8,0x1001010111002,[.raw 2 0x1f7757f 17 0x13b013801350134012d012b020d013602]⟩,⟨2,0x1ec1ac55e6127f53e2fbe6,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020135020204]⟩,⟨2,0x4912e90af2bb5d6d6b2b0,0x1001011020011,[.raw 2 0x1f75ff5 8 0x12e02012b020a04]⟩,⟨2,0x215bd68cd7b5382ae6f170,0x1010010200111,[.raw 2 0x1df7fd5 12 0x139020a040130012c012b06]⟩,⟨2,0xa79c430ce9317a8fa0736,0x100100121100,[.raw 2 0x37df75f 27 0x12b02053c193b0a3a19380f350f32192e021f061d0415080e3c17]⟩,⟨2,0x8ac46b6e386778462880c,0x1101001020011,[.raw 2 0x177dff5 21 0x12f02053c053b0f3a0a3505330220061802161411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6368.length) := [(0x49f8c4333d2d83bc950a8,13,52),(0x5d83994f7893e7a146bdd8,13,53),(0xea9b8c3f49eb4ac42c16e,13,55),(0x1ea0a9aa1060a0dc146044,14,14),(0x323652d1e135d028ee4d6,14,39),(0x1fd95c350319ade926f942,14,51),(0x357101b50f740b642b7f14,14,53),(0x1ca46ac258caa9d5f723ea,15,53),(0x2a642ae6ac1bdc19e44afa,15,55),(0x5f759155a13cf70f6a5ea,15,57),(0x13d7aaedb7cc1258968f08,16,22),(0xe4c7d0f7a28d764e18b36,16,50),(0x21ab5fd3029e6613a1ec84,16,51),(0x2d5d7c87ef4c5288f4754,16,54),(0xf936abc584797c085d42,16,55),(0x6b8ade3707b4ab7424f7a,17,39),(0x4cbec5e4d6dbb6ecc364b2,17,43),(0x2a1db8943207c5fa004c66,19,43),(0x20e50f8e3076793cc6d554,20,31),(0x26713ca2e4050a643dd8,20,40),(0x32d60b6bbd1e54151eb0,20,42),(0x4206abbc24dd6eefc80742,20,57),(0x498f9f024fb93cefe8a1c,21,39),(0x659b89a7019dbdc6b176a0,21,44),(0x16cb9be7cdb816d95dda28,22,22),(0x1efb7803afa00113128f82,22,51),(0x3b713c93db62e5c4dd4446,22,53),(0x342025fb07b1b4a7ec7fc2,22,57),(0x219f7766fd11f61a919d08,23,24),(0x261b695e2b126a19c8248,24,24),(0x190b20e5a2cb6b8b6cfcc,24,32),(0x6a7dabd3156f5fdf550e,24,39),(0x84a052933891fe5834a6,24,40),(0x8431fc177523231b94072,24,42),(0x6cdc163283e0ee707513c2,26,52),(0x68343f11b5edae94e95dda,26,55),(0x9ec7ee5c3d60af4aaed0a,26,57),(0x121855b6e4ecdcac126740,27,31),(0x42f230e37f9940e0edec6,29,39),(0xc66f4eb02f74d136dbb6,29,40),(0x19076a4fb0ddb13732b2a,29,42),(0x3a071a56663f0a422f69aa,29,55),(0x61c28d151750162d929818,31,51),(0x1c0decc808081fb49d1152,31,52),(0x1d0089c578262d9665319a,33,45),(0x2c781c11995b10665b1b24,33,52),(0x69c09def2230b67eafa912,33,53),(0x49c46ff026592b4e477914,33,55),(0x30d6b12399ca111976b99c,33,57),(0xf68109bdac91cdcdf2dd2,36,42),(0xae1e84ea2bf347d72a81c,38,43),(0x599b3eb13fed2ea7d8c97,38,45),(0xb3f102f10c15ea756bac9,38,52),(0x9be5e9a25374825b52a4,38,53),(0x4d75180b1f4b3b616f1,39,39),(0x17ac3984f86e3f7d9d72e,39,46),(0x5f2a688db84a3de28fd16,39,48),(0xcf84e1897d07b6481de2d,39,54),(0x404598b85c6c0306668d4,40,46),(0xd971d859ba40fccb4e48a,40,48),(0x112daa71bd7a3f462d6dc,40,50),(0x503a0e30bb9edd5d032bf,40,53),(0x5d2a9c7b6dee9903eaa4,40,56),(0x381cc7f0687c7b6c83c73,40,58),(0x83a6c8f1f7d035afba0b7,40,60),(0x33c5620b700075c6e823e,41,48),(0x1a09ed1b064c06f0b54bf2,41,52),(0xd16b230621e5c1eb9253e,41,53),(0xc40624169f6067c06720f,41,57),(0x3b3b43413d6ab5260f842,41,60),(0x2a16fd46f557b6eb948c1,42,51),(0x673390b19bf12da2b2a95,42,56),(0x56a1674f860ee714ea26f,42,58),(0x16303f96ab0701294ec430,42,60),(0x77e72cc5a394ece960d2e9,47,47),(0x159c9a96b2cff644733372,58,58)]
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
theorem conclusion : AffineWireTree.Solves t6368 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6368

namespace W113Vega13.C00.N6369
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6369
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6369.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x182bb5dc419213b066e9790,0x1000120111100,[.raw 2 0x1fdf55f 33 0x463b143a3239233746333732322e282b012701aa240a203a18041001eb1b012c02]⟩,⟨2,0xe7446cb08b9f6b4ebf7a1a,0x111021000011,[.raw 2 0x357dff5 33 0x12c02463b143a3239233746333732322e282b012701aa240a203a18041001eb1b]⟩,⟨2,0x34c7ce1f65f44a11a5da260,0x200100111100,[.raw 2 0x3fdf55f 34 0x12b02193b7d3802c53719351933192f02c52c01280e2764235a161e0e3c0d058a1b]⟩,⟨2,0x9582b70eb9bd2cd2dda870,0x100100211100,[.raw 2 0x37dfd5f 32 0x12b02053b193a05392d380f375a351e303c2d142c032746230819261501961b]⟩,⟨2,0x50bfdb8a1863f441a674dc8,0x110201010011,[.raw 2 0x35fddf5 10 0x13a0135012f06013c02]⟩,⟨2,0x2fac3506463b7bc961eed2e,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020135020204]⟩,⟨2,0x1e098e76e07f2ade61f0a54,0x1001010101102,[.raw 2 0x1f7775f 10 0x13402013a0135012f06]⟩,⟨2,0x4d0dc1195f72627791cf5e,0x1211011000011,[.raw 2 0x1d75ff5 34 0x193b7d3802c53719351933192f02c52c01280e2764235a161e0e3c0d058a1b012b02]⟩,⟨2,0x40fcce83d2b6049cb530e2,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0xb9b407cc55fc9498fa49ea,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0xc8a61a1434679516449c3a,0x100100121100,[.raw 2 0x37df75f 25 0x12b020a3b053a0f380a3505320f2e0220021d0215040e1e15]⟩,⟨2,0x875ed8380b2725ac141752,0x110101001112,[.raw 2 0x35ddf57 8 0x135020204012d02]⟩,⟨2,0xba804873b1e2bd95c4a70,0x1010010200111,[.raw 2 0x1df7fd5 12 0x139020a040130012c012b06]⟩,⟨2,0x4981274458e6ca6fcb37c0,0x1101001020011,[.raw 2 0x177dff5 10 0x12f02013a0133013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6369.length) := [(0xb94d3604f0c941832e8018,2,39),(0xa3f1456b8b8151259481476,13,53),(0x51fa319ecf020adbe64d4b2,13,55),(0x192403ea1963edf05847c3c,14,14),(0x240dec4b78b0b84fa39cac,14,39),(0x60654cc1087f8f2364bfc26,14,51),(0x9ef0e279ad5d37d4e49a46,15,52),(0x40fcfb4094241cf307d658,16,50),(0x565879ae8f35f20af51d5e,16,51),(0x1dbe7c3c0b45160ffd2320,18,32),(0x40bf4dd1f1deffc1c434028,18,43),(0x565879ae8f35f20af51d5e,18,50),(0x5255cc67efd6c5251f4d18c,18,56),(0x268352c3dbb284db8bcbdf6,18,59),(0x178d4c609f59c7780d79148,19,35),(0x8446969f430da6eedb6b40,20,22),(0x18daecdcbfbf76cd71afb6,20,39),(0x3ab55500c7a5645a5cc36,21,39),(0x1a8c237e54ebe62925fa79a,21,53),(0xa974953b131cb1f99b338,22,25),(0xc3f3f7469dd013c4322ada,22,56),(0x1891b63d7b68f084288e700,22,57),(0x287e3302dd377eb574719b4,22,59),(0x258444358cd17aa183e5d3c,23,35),(0x1170f458f2a02f9635ea684,24,52),(0x29c69f9f0a751f583ef3cf0,24,55),(0x20889836a9fd07caa9ed9a0,25,29),(0x49ae97ed18be9a8bfaa2240,25,35),(0x5690428642deecf40ca4420,25,45),(0x2f4e761a1344c5a104a0c,25,52),(0xcb5ae6e322c009ffc27a1e4,26,35),(0x310f39b485bcd0eb4cf2f2,26,50),(0x19465c626494a65eeed944e,26,51),(0x224ce97f58b32737e72fac4,26,53),(0x4dcbc67d1ca2ea0c8b0a2a0,26,55),(0x12611da7c1a7993cc8582b0,27,53),(0x40f5ebdc66b589439e3044,28,59),(0xcb51a4b93890b97e72f60,29,42),(0xda127e1ae3032916458f52,29,44),(0x5fcae66bf37affb73a786e,29,53),(0x2d99199aad804aa456ab520,29,55),(0x26d61218eb9b29a101a28c6,30,52),(0x4ade30931e31836d26d93e,32,39),(0x1871b570a0907b67a0bf48,32,42),(0x4e4025bb5260a3ee6a53538,32,43),(0x5d2ab635b2478725998d7a8,32,45),(0x267d7ce7caf6ef43866a706,32,48),(0xbe940050ddd9da5693dd84,32,57),(0x4425b697da3a4b6bb0dfb4,32,60),(0x50a93c6fc5d0dd2d2df7444,33,35),(0x1129828ce3799a16af9c36,33,39),(0x392db50639229f0fbcff01c,33,52),(0xce96651d80b97d4c26712c0,33,53),(0x5a5e87e614c354f5d2a3a54,33,55),(0x8c0b8b2114def28bde7cd0,33,57),(0x3c39a915690226f24af002,38,48),(0x9480c51a1d82e210bb5f0d,38,52),(0x5c6640d081a50be1f8f77c,38,53),(0x21c39d38804c4eb0c831e3,38,55),(0xeb2d9432e52e953be8a6d3,38,60),(0x5b0d0ae1bf7f61b1df7941,39,46),(0x103bf0790903557cbb0f0b,39,48),(0x2211e6e7a6f072b816fbf6,39,59),(0x149cab466ddb426eed0a34,40,46),(0xd2542d78ccef0d0124da,40,48),(0x31bae03396318ae9e512e9,40,50),(0x1f07a29991b5a88c9c34d7,40,56),(0xf476bb341b51e5c7507fb,40,58),(0xd29e0f628973a083e5cc8,40,59),(0x2a6bc2b798441d7070759,42,59),(0x42fd6abbdc6316cfa5b0509,43,43),(0x3d2b9bfdb11a566d5ffa523,43,50),(0x81ed28de4c1f78861f38d1,45,50),(0x1f0cd4d462ca36de56fbf64,46,52),(0x5f43f1cffe749fe26c0e77e,47,47),(0x45c4550c672297a964946a7,50,57),(0x2452e1445e584663612eb04,51,51),(0xf080c93e57afe491493931,52,58)]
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
theorem conclusion : AffineWireTree.Solves t6369 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6369

namespace W113Vega13.C00.N6370
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6370
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6370.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x385d8,0x200100111100,[.raw 2 0x3fdf55f 25 0x12b020a38143705350534142c01270a230416020e060d2d15]⟩,⟨2,17651,0x100100211100,[.raw 2 0x37dfd5f 31 0x12b02323a4b39643819377d357d30322d642c012804270196233c15029319]⟩,⟨2,63536,0x1200100111100,[.raw 2 0x1fdf55f 25 0x5390f370f33143205300f2f0a2d1e2b012702182815012c02]⟩,⟨2,17097,0x211011000011,[.raw 2 0x3d75ff5 25 0x12c0205390f370f33143205300f2f0a2d1e2b012702182815]⟩,⟨2,45663,0x1001010111002,[.raw 2 0x1f7757f 10 0x1330130012d06013602]⟩,⟨2,0x1af12,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201360133013006]⟩,⟨2,30713,0x1001011020011,[.raw 2 0x1f75ff5 10 0x12e020132012c012b06]⟩,⟨2,63763,0x110101001112,[.raw 2 0x35ddf57 10 0x1360133013006012d02]⟩,⟨2,96220,0x1211011000011,[.raw 2 0x1d75ff5 25 0xa38143705350534142c01270a230416020e060d2d15012b02]⟩,⟨2,63585,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,37919,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0x1af4b,0x110101010012,[.raw 2 0x35dddf7 10 0x13a0135012f06013402]⟩,⟨2,67442,0x1010010200111,[.raw 2 0x1df7fd5 14 0x1390132012c060130012c012b06]⟩,⟨2,44775,0x1101001020011,[.raw 2 0x177dff5 10 0x12f02013a0133013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6370.length) := [(1623,0,0),(2535,0,1),(2023,0,2),(2877,0,3),(3702,0,4),(3069,0,5),(2685,0,6),(1852,0,7),(2190,0,8),(2636,0,9),(1512,0,10),(2857,0,11),(2548,0,12),(1155,1,1),(2154,1,2),(2922,1,3),(2967,1,4),(3003,1,5),(3034,1,6),(2709,1,7),(2618,1,8),(3103,1,9),(2467,1,10),(2314,1,11),(2711,1,12),(0xb236b,1,52),(1959,2,2),(2312,2,3),(2249,2,4),(2878,2,5),(2076,2,6),(2035,2,7),(3761,2,8),(1985,2,9),(2695,2,10),(2992,2,11),(2279,2,12),(1869,3,3),(2131,3,4),(3108,3,5),(3076,3,6),(3241,3,7),(1639,3,8),(2577,3,9),(2673,3,10),(2310,3,11),(3083,3,12),(0x378ac,3,39),(0x13206c,3,55),(2115,4,4),(2994,4,5),(1799,4,6),(1816,4,7),(1659,4,8),(2214,4,9),(2234,4,10),(2839,4,11),(2272,4,12),(2057,5,5),(1978,5,6),(2269,5,7),(1115,5,8),(1669,5,9),(2678,5,10),(2384,5,11),(2697,5,12),(1710,6,6),(3779,6,7),(2383,6,8),(3323,6,9),(3021,6,10),(2446,6,11),(3101,6,12),(1922,7,7),(2752,7,8),(3614,7,9),(3092,7,10),(1969,7,11),(3600,7,12),(2239,8,8),(2618,8,9),(3263,8,10),(3411,8,11),(2158,8,12),(1753,9,9),(3008,9,10),(2455,9,11),(3084,9,12),(1576,10,10),(2169,10,11),(3442,10,12),(0x6ed75,10,51),(1638,11,11),(1977,11,12),(1469,12,12),(51706,20,32),(0x2cf55,20,35),(0x18816,20,50),(78778,20,52),(28660,20,58),(9329,22,39),(0x939ab,24,35),(7584,24,39),(5123,24,40),(0x8c867,24,44),(86294,24,45),(0x62c72,24,50),(58916,24,52),(0x637e7,24,53),(0x1fa1c,24,55),(58016,29,44),(0x688f3,29,53),(0x2029d,31,59),(0xe357d,32,53),(46961,32,56),(0x183239,34,50),(0x624ab,35,48),(3513,38,53),(0x1c4cf,39,46),(9483,39,51),(4223,39,57),(16035,39,58),(0x1d5ff,39,59),(0x95da8,43,45),(0xbad54,43,48),(31678,43,55),(0x4424a,44,46),(0x95172,45,46),(0x5af00,45,50),(0x2b900,45,51),(0x53a63,45,56),(0x31e41,45,58),(0xcc2cb,46,52),(0x1464f9,46,53),(0x1ebfbc,46,56),(0x10967e,46,59),(0x7f7f8,48,55),(0x383cf,48,57),(14382,49,56),(0x4c427,49,59),(0x2143b,50,51),(0x4543c,50,59),(0xd5eff,51,52),(0xefccd,51,53),(0xc9ba7,51,59),(0xb3af3,52,53),(0xaec9b,52,56),(15722,52,59),(88719,53,53),(0xa19d7,53,55),(0x1a99f8,53,56),(0x1fcff,53,58),(0x1b1bc,53,59),(0x8a211,55,56),(0xa71dd,55,59),(19848,56,56),(75945,56,58),(0x4aa65,56,59),(0x307d7,58,59),(26249,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(476,![10,26,-3,6,18,4,-19,-29,-24,-27,-40,18,28]),(64308,![3,-2,-3,0,2,4,-2,1,0,-3,0,-2,-3]),(506,![1,-5,11,-40,25,-23,-21,-22,32,-1,2,15,-17]),(1070,![40,37,11,-12,-23,-32,-26,29,-36,-18,37,15,-15]),(677,![29,7,-4,4,40,33,-26,-38,-38,-29,-31,9,-7]),(559,![6,-3,6,40,5,-23,-11,4,3,-20,5,0,28]),(172,![28,2,-10,2,-6,-40,14,-10,18,11,-40,34,-19]),(842,![13,12,-40,4,19,-9,16,20,-28,26,1,-15,15])]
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
theorem conclusion : AffineWireTree.Solves t6370 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6370

namespace W113Vega13.C00.N6373
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6373
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6373.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x7091cc896ad05e39c942,0x100100211100,[.raw 2 0x37dfd5f 28 0x12b024b3919374b351930192e7d2d01280427322432150a1401af17]⟩,⟨2,0xfdc637fd40fa13678034,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x53e290088856dcc4141a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1eae79b15e5034f555a2,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x902b880dd4e7c37d73f6,0x1101001010021,[.raw 2 0x177ddfd 8 0x12f020137022404]⟩,⟨2,0x7e55725646eeab3e9af4,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0xd1f9444832c0c16ab0a,0x110010001112,[.raw 2 0x35f7f57 10 0x1330201360130012d06]⟩,⟨2,0xa10cf6d3f07c79df8d1a,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0x32bc1bc2cae747e7d58a,0x110101000112,[.raw 2 0x35ddfd7 10 0x1360201330130012d06]⟩,⟨2,0x413fb2181347dae0ad64,0x100100121100,[.raw 2 0x37df75f 10 0x12b020132012e012c06]⟩,⟨2,0x4a6b224142f7376eace6,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d020138020104]⟩,⟨2,0x83d7af77e98a3eb08a62,0x1001010110002,[.raw 2 0x1f775ff 29 0x12d020f380a3732363235233405330a32052f142e0f2b01270c216419]⟩,⟨2,0x3a1fce07385d356af6c2,0x1001010111002,[.raw 2 0x1f7757f 10 0x1330130012d06013602]⟩,⟨2,0x33a6597b7434b4f32d00,0x1001110101102,[.raw 2 0x1f5775f 21 0x193523340a2d012a0a240421021d10182d11013902]⟩,⟨2,0x1c7cae115a0691feaee4,0x10110121100,[.raw 2 0x3dd775f 12 0x1380137012d022408012f02]⟩,⟨2,0x1253e02e4386d6c809c8,0x110101021110,[.raw 2 0x35ddf57 8 0x138020104012d02]⟩,⟨2,0x9df30dbe742192cb5e1e,0x110001020011,[.raw 2 0x35fdff5 22 0x13902012a01290128012701261421141a461801af11]⟩,⟨2,0xa6f9c98849a33bd9b208,0x110001010012,[.raw 2 0x35fddf7 21 0x13902193523340a2d012a0a240421021d10182d11]⟩,⟨2,0x2fc07e26c9d38aab0f74,0x1011011200011,[.raw 2 0x1d75ff5 28 0x4b3919374b351930192e7d2d01280427322432150a1401af17012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6373.length) := [(0x250ca585d1a29f5855776,13,53),(0x6c09bfd119690f2baeec,14,14),(0x83c1d8ae2958f2a23398,14,24),(0x4ca3523400475e9bfb88,14,29),(0x1ef1a6c7e3b1b6182805e,14,51),(0x1358322f29bfc76f9ee70,15,52),(0xb6ee4c8f2e01a99ebc40,16,43),(0x32184810a677152ed544,16,47),(0x14cf4486efb7f68eda2ec,16,50),(0x7e2c16c970c10f07ce86,16,51),(0x4af7d9355a7fbded2efa,16,57),(0x18ca3495a7252a9d4557e,17,43),(0x3bb5fab9253e6a858158,18,24),(0x7ef0d3f9a61cfd851f62,18,50),(0xcc3f7c5178c34f29aeb8,20,36),(0x17c81adeadba51f0127e,20,49),(0x2bde3ea3c7c06ebb2bafe,20,52),(0xb92c0e851c9a31cda738,20,53),(0x1eddb30392f2022d4f634,20,57),(0x176f00367a0a4297bf2f0,22,36),(0x281a97351b7cc9716fe3c,23,45),(0x228d0fc40022e947db06,24,39),(0x13c9a81c5233db6615ec,24,40),(0x2940927dccdff8d8f39a,24,42),(0xd2f904c2e71b56478cb2,24,52),(0x18e855fd7734fca41698,25,45),(0x1d6f5d3b656f76e010f8a,25,55),(0x2b113da7c6fa59f09c9a,26,43),(0x118bd875c5d62c63a48dc,26,45),(0x9d854c3e331779f6430e,26,52),(0x20600e8e190deea18a574,26,53),(0x67c16b12a3212b354314,27,27),(0x270546f8241df8a773e4,27,36),(0xccb33746fdbcd4e9830a,27,53),(0x23cbe4470ab359b957d0,27,54),(0x7b91d3cd9f156fef2f4,29,40),(0x358e1c7a05f77b44c668,29,56),(0xb4c4924e4c400af5afd2,30,52),(0x68243cbc5376ecb2b7ea,31,51),(0x1299195c01896d60c660a,31,52),(0x186b1775960a20fd5875e,31,53),(0x1488fc062c202b68add84,32,48),(0x3dd9b24e7a9f980818f6,32,55),(0x18e0fa0cf0d5f1ff1a38e,33,45),(0x2c2d64393af9e53f99d9a,33,53),(0x90f4a837c2951d22792,36,39),(0xeb7487485e8e138081a,36,41),(0x65043a5c51eeab3caf14,36,42),(0x10ddd77e8d2b024a06bf,38,52),(0x2e026a36b5b7f81c5d45,38,53),(0x283dd085d9cb72df1ee2,39,46),(0x32ed4a1f9588c1880cfc,39,48),(0x28f1e7c1fde0de94b089,39,50),(0x139d191c95c8b34da227,39,52),(0x78f77aaa5bd147ff1540,39,54),(0x4394757ecec28390c3d9,39,55),(0x172e8713964a7c960838,40,46),(0x30777491f65b4713ad16,40,48),(0xbc49a59fc32e1ee7ca6,40,50),(0x531f4ff53df130b5b96,40,53),(0xeb3eb5efbf6f4ea2b8c,40,55),(0x373d67d997aef2d278b6,40,57),(0x17c6cb1b7ce1349d67f3,41,52),(0x11d79124fcd61226d6c9,41,53),(0x6e29ccd885fc5be6ae9,41,57),(0x1be068791da404afd92d,42,54),(0x24ec4adf373c1557ee28,42,55),(0x459c2644c28297a9fa5f,42,57),(0x4146e6208872c9609ec5b,43,43),(0x511e22d3613a9c19e9285,47,47),(0x290738f3d220986526721,47,50),(0xe95e1e2661f60617cede,50,57),(0xbad44b347ded7b824d99,51,51)]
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
theorem conclusion : AffineWireTree.Solves t6373 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6373

namespace W113Vega13.C00.N6375
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6375
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6375.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x4ca5eac3ed5ff2b8039604,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x183956e00622f874a85692,0x100100121100,[.raw 2 0x37df75f 10 0x12b020132012e012c06]⟩,⟨2,0x23fb8094259244a6dd8f3e,0x102001010011,[.raw 2 0x37fddf5 10 0x13a0201390132012c06]⟩,⟨2,0x13c0d35dcb44063d2377d0,0x101001020011,[.raw 2 0x377dff5 23 0x13a02143705332832142e142d01263224061f060f3c13]⟩,⟨2,0x4621304c449c4d7d13e86,0x101001010021,[.raw 2 0x377ddfd 10 0x13a0201370224020c06]⟩,⟨2,0xf9fcde82280fd3acbd8ca,0x1001010210001,[.raw 2 0x1f77dfd 36 0x12d02503701a03601a0354b3201a02b0d27019623222126204219041602130210039a1b]⟩,⟨2,0x461769a071ff6c9ef0bfc,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d020138020104]⟩,⟨2,0x1e6c5ed5b7272b2f834a44,0x1001010110002,[.raw 2 0x1f775ff 29 0x12d02053a0a380537283628351e3405330a320f2e0a2b01270c215519]⟩,⟨2,0x112d5e01203289f1010066,0x110101021100,[.raw 2 0x35ddf5f 8 0x13802012d020104]⟩,⟨2,0x24a0f015d98b10b58e968,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c02013a0139013206]⟩,⟨2,0x13f52ebe6f4565dad485b0,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13a0139013206012c02]⟩,⟨2,0x7e5c97a40a2f19e73432c,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x3f8efa51eb97f6b37980e,0x10110121100,[.raw 2 0x3dd775f 12 0x1380137012d022408012f02]⟩,⟨2,0x18ae67c1373201042a626,0x1011011020011,[.raw 2 0x1d75ff5 10 0x132012e012c06012b02]⟩,⟨2,0x36e8347b6136a3662d86e,0x112001010011,[.raw 2 0x35fddf5 10 0x13a0132012c06013902]⟩,⟨2,0x1787d5918cfba673d0414a,0x110201010011,[.raw 2 0x35fddf5 12 0x13a0132012c022408013902]⟩,⟨2,0x13a33582829ee8743b15d6,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0x6b41d1af45b4756c71eda,0x110010001112,[.raw 2 0x35f7f57 10 0x1330201360130012d06]⟩,⟨2,0x16a7e1a856bce9741f82fe,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x22025a7a8957092517e5a,0x110001010211,[.raw 2 0x35fddf5 10 0x13a0132013106013902]⟩,⟨2,0x7930ce36b67ff95bf9850,0x110011000211,[.raw 2 0x35f5ff5 10 0x13102013a0139013206]⟩,⟨2,0x20f3778f7ae630ec3690e,0x1001010120011,[.raw 2 0x1f777f5 8 0x12d020104013802]⟩,⟨2,0xfb178db3bbfbaee1093c,0x1011010101102,[.raw 2 0x1d7775f 12 0x1340132012c06013a022404]⟩,⟨2,0xad6e6988964f66c67231e,0x100101010021,[.raw 2 0x37dddfd 10 0x13a0224040137020c04]⟩,⟨2,0x48733efa97d55bff2da2e,0x100101010012,[.raw 2 0x37dddf7 12 0x13a02240401340132012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6375.length) := [(0x76d9329a4096b7b2e32b4c,13,53),(0x273178cab7f02932d90f18,14,14),(0x32604541298659902fb266,14,51),(0xa191088ed4fd967c6888a,15,51),(0x67277808371d92d80a8538,15,52),(0x29b97b0d5dd2574412642,15,53),(0x2f336fcfa46e58698d8e9a,16,50),(0x2240cba6ab63e89c807af0,16,52),(0x2b66709e870d2f8e6878a4,16,58),(0x7cbfbd8422ab368c91bfe,17,43),(0x175f1f91c71528d3c47b10,18,36),(0x4a7eda72d536143083d86a,18,50),(0x122eb1937363daab60db2c,18,58),(0x4522160ad3fdd78ed3d500,19,43),(0x289dab37b5bd757e5760a6,20,52),(0x39c9c5c73300c6bd2cc0,21,39),(0x34aec74488682979c254e8,21,55),(0x28a8bc22c8641d31a488d4,21,57),(0x3677ed358b550061b4ea8e,23,45),(0x14ce5761504eb5aa02a54,24,39),(0x5b8b5a84f92b8b5d6d2,24,42),(0x2b277664f07a5b9b3da3c6,24,52),(0x1e16772b4000516e83b40,25,25),(0x67731cf599069625c4e79c,25,34),(0x83d7ea447d4973107eaeee,25,45),(0xb2aa7c741fb426f7b3804,25,48),(0xb8ea25585c6f5e4b30c00,26,36),(0x417516bfc79a3483cd9eec,26,43),(0xacc4f17004927bc32faf22,26,53),(0xfd20c6b7e27b7e586276,27,52),(0x94856a6015af9eb59dc44,27,57),(0x56e8151d8f3d2bfa88a888,28,45),(0x3ccff311d6128db2515f6,28,50),(0x18532e07226dd24753bfc,29,32),(0x2e965b4c8d19e6e0d3ac4,29,40),(0x134a70e038a4bcd209401e,31,53),(0x3a54af46f59acd5dcefb90,32,34),(0x79e78ef2e23df62a910ffe,32,43),(0x3f4e5507c29c9d57d4273e,32,48),(0x99270478c75a004127dfb2,33,53),(0x51cd070b3ac8416e4ad6,36,40),(0x6d0b716695ff09aa6acc2,36,41),(0x2373ea221a12417b5d9fe4,36,42),(0xb5a8a3cf7f75b1c1abc45,38,50),(0x8e345bb65c4753ba9a813,38,53),(0x37ad2395495226d90fbbb,39,46),(0xb91d5d9fe1e6cb805511b,39,48),(0xf9ab52cb98daf9ffbc53,39,50),(0x58013fc93d0e57f297827,39,54),(0x123d5cea8a639b2a1226,39,56),(0x1295901feb536ca0ef3a5,40,45),(0x1566d025bacbc400dac57f,40,46),(0x9bcef75c436fffe57b7da,40,50),(0x4358b0a610e93d3ec40b9,40,53),(0xb0a328862d70e09b5747d,40,56),(0x38489bf1f6d56f13aa3b8,40,58),(0xd06ad6f660f358617fc3,41,45),(0x7fc4812be88d35dbc5233,41,53),(0x53bf332e74584eb3435b,41,58),(0x3daef9d81b9121a67d2bb,42,46),(0x144ec543ca54f68a6de96,42,49),(0xb81d92cdde155da2bb2b3,42,55),(0xce99205c5fdaaf61eab2f,42,56),(0x87cffa96aed58d495bb4b,42,58),(0x14f78032630f5f05eb2d26d,47,47),(0x9a88676285cc8df981238a,48,55),(0x4065d0dda40c5645e64dd0,51,51)]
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
theorem conclusion : AffineWireTree.Solves t6375 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6375

namespace W113Vega13.C00.N6376
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6376
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6376.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x34aa960526ead029ba,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xe3a8e7334cbaa235a,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x12f02013a012c012b06]⟩,⟨2,0x54a1cb84f166fedcb2,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013a02]⟩,⟨2,0x49cebb65b16849f62a,0x100100121100,[.raw 2 0x37df75f 10 0x12b020132012e012c06]⟩,⟨2,0x1ea510ef9b700f8e92,0x1001010111002,[.raw 2 0x1f7757f 10 0x1330130012d06013602]⟩,⟨2,0xfcfd2eb522e03a6b6,0x2010110101100,[.raw 2 0x3dd775f 6 0x13a02012f02]⟩,⟨2,0x292fbfd0f3cee39b64,0x1001010110002,[.raw 2 0x1f775ff 29 0x12d020f380a3732363235233405330a32052f142e0f2b01270c216419]⟩,⟨2,0x3cbe02ad2cb15e7ae,0x1101001020011,[.raw 2 0x177dff5 12 0x12f0201380137012d022408]⟩,⟨2,0x3a173ab34fb7266426,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13a012e012b06012c02]⟩,⟨2,0x4c8dc54b44722d9c6,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x3825720f5cb315287a,0x110101021100,[.raw 2 0x35ddf5f 8 0x13802012d020104]⟩,⟨2,0x2bbf3e768f949153a4,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0x246bb9aa2ca09e978,0x10110121100,[.raw 2 0x3dd775f 12 0x1380137012d022408012f02]⟩,⟨2,0x1a7e745be6c45c455a,0x110101001112,[.raw 2 0x35ddf57 29 0xf380a3732363235233405330a32052f142e0f2b01270c216419012d02]⟩,⟨2,0x9b131cbe598fc0fe,0x110101021110,[.raw 2 0x35ddf57 8 0x138020104012d02]⟩,⟨2,0x83c8bf30118a5abaa,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x34eb10ef2001d44ae,0x110101001012,[.raw 2 0x35ddf77 8 0x13502012d020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6376.length) := [(0x13a37f0fc391dab85d6,3,45),(0xad316ef0a4d16dd0ee,13,53),(0x378e60f137e6107e22,14,47),(0xb60ea0d8b56309680,15,43),(0x2f200b724b6aaa40ba,15,47),(0x64d480604010e63ce,15,50),(0x2cb6fdea54862b4e94,15,53),(0x2192b2e7bbc076f578,16,43),(0x7a781de43f6f7d7384,16,50),(0x8086089b7cefd58d6c,16,52),(0x6734a81304ba921eb6,17,43),(0x263721ccffd5dbf382,19,43),(0x19c13bab20fce6c1dc,21,29),(0xcc55c985bb80bf578,24,24),(0x116b5d670c4a94b088,24,29),(0x5dec7196e530a50790,24,43),(0x13957dd758305466226,24,50),(0xaaeccdb7b5a5825c58,24,52),(0xbb8a8e67f2ef594e52,24,53),(0x38c2c779f9119d7672,24,57),(0xb369dd2758bcb85970,25,43),(0x12ee6a2ab719ba68544,25,45),(0x4f2828df5e69b9511c,25,53),(0x39f799292bd0fed8ba,26,43),(0xe93d6000d850b36932,26,53),(0x3b57071c90ce2df808,29,31),(0x1b23ce1eaaa65f46b8,29,32),(0x2b924002edbd898e46,29,48),(0x3eb4adf414ffd464b8,29,50),(0x81075fc4aafb318f46,29,52),(0x7abc4c55ff7de1e0a,29,54),(0x25a3af5cf2f28273e,29,55),(0x695bfa0eac00465c56,29,56),(0x427ee137233ad145e8,29,58),(0x4f5179a34028c7844c,30,43),(0x68987308889bae506a,32,48),(0x8540fb497e9e985da,32,55),(0x5aaa9adc068f2a32a0,33,53),(0x869fd7a782e9ce858,36,47),(0x17d49c059590751157,37,55),(0x2fc2f580cb311d4a1,38,52),(0x4d01393e47ac65333f,39,46),(0xc68e211684e50e681,39,52),(0x6d0666b1b826d30ad,39,54),(0xf36baa5109c8b61b9,39,55),(0x27e03cd5aa286a233,40,48),(0xf8bdcb5f12babd3c7,40,50),(0x86d7a907b90fe2407,40,53),(0xe10d1d484a9aa3e6a,40,56),(0x13058c0ed7606ee307,41,53),(0x5cab6e0e3a4dabf5,41,55),(0x70bddd1a9a96b2c58,42,43),(0x93930f65449f094a9,42,55),(0x208427ec941abb8d8e2,45,45),(0x5afc07508d1aa23ba71,45,46),(0x2492c23153539939397,45,48),(0x1057b20c8ad98541365,45,55),(0x42fe740e37e480d94d,45,56),(0xeab52ef302c46614b,46,47),(0x224be53ae39ebf8daca,46,53),(0x20b51ed5d6fc8022fa6,47,47),(0x19202537cf8b717ec2c,47,56),(0x3772877fd41d663fd5,48,48),(0x1a41a4cce3bface4490,48,55),(0x589d21e433a0c0abf5,50,50),(0xdab76fe5ff09bd16a9,50,51),(0xea4f110b6968a046,50,53),(0x708c47b71d9a7064fe,50,58),(0x118b518fd5801c3c1d7,51,51),(0x1dc2e03cbfe66d37b52,51,52),(0xa356b6de4b518d631,52,56),(0xc6e9efa1b688e996ee,54,54),(0x26db0ba5cfdf90fc439,54,57),(0xcdf795df7337d4e2cb,55,58),(0x54aff4eb95bf6941ca,56,57)]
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
theorem conclusion : AffineWireTree.Solves t6376 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6376

namespace W113Vega13.C00.N6379
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6379
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6379.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x2592185731b2daea6b28,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x29907bd1a593ceceddf8,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xf886592c73cba7f39d0,0x100100211100,[.raw 2 0x37dfd5f 21 0x12b0205390a380a350f320f2c0525041906151e11]⟩,⟨2,0x18fc3d0f5c12eb1fc5a0,0x1001010100120,[.raw 2 0x1f777df 25 0x13a0205390f3505330532052e052b0221041d0219020f1415]⟩,⟨2,0xb15233ceb66490440,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x9544da8eb5904a298,0x1001010210001,[.raw 2 0x1f77dfd 21 0x12d02373a373501270a2120200a1e0a160a136911]⟩,⟨2,0x1e921feef937a4b89c70,0x1001010110002,[.raw 2 0x1f775ff 21 0x12d02053a05360f350534042102200218020e1411]⟩,⟨2,0x5b329f378eb71096900,0x1001010111002,[.raw 2 0x1f7757f 10 0x1330130012d06013602]⟩,⟨2,0x1e21945ed8a38f46dde8,0x110101011021,[.raw 2 0x35ddd7d 25 0x5390f3505330532052e052b0221041d0219020f1415013a02]⟩,⟨2,0x123813e3e8063238d350,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0x298858f0628db52bd68,0x1011011020011,[.raw 2 0x1d75ff5 10 0x132012e012c06012b02]⟩,⟨2,0x6f719e8fc55dda579b0,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0xcf8257bc62efb7aa968,0x100100121100,[.raw 2 0x37df75f 10 0x12b020132012e012c06]⟩,⟨2,0x42100fba0fddd1bfb78,0x110101211001,[.raw 2 0x35ddd7d 17 0x19380535052d01280a210c201e0d013a02]⟩,⟨2,0x4d68a9d063f478a7200,0x1101001010021,[.raw 2 0x177ddfd 8 0x12f020137022404]⟩,⟨2,0x7840e8c55fa44133ae8,0x110101001112,[.raw 2 0x35ddf57 21 0x53a05360f350534042102200218020e1411012d02]⟩,⟨2,0x550512ceb2949d94de8,0x110101201110,[.raw 2 0x35ddf57 21 0x373a373501270a2120200a1e0a160a136911012d02]⟩,⟨2,0x709ad1704f6b7ff52f8,0x101011200011,[.raw 2 0x3775ff5 12 0x138012c012b020608013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6379.length) := [(0x2263bc90481c0faa0aa0,13,24),(0x16adcd3769cbdde0a1b0,13,46),(0xbbb0577bcdcb5af5752,13,50),(0x42a08dc49b6d3ef5e228,13,51),(0x625d2ab0a1266c152a10,13,53),(0x5682a923bbcef77e540,14,31),(0x1c41f756391e19302980,14,36),(0x55cd8ffdfb0fa65dfe0,14,49),(0x2b748e2d9e21e1c73358,14,51),(0x1326e92de5364f60d770,15,47),(0x3f8717270d63495ee0c0,15,50),(0x302140f9474c39472a68,15,52),(0xc963563e8de33fb28a0,16,46),(0x3e4ec148448757a4bf0,16,47),(0x2f32f4f20c157fbb9b50,16,50),(0x1ff76c0703009c28ee00,16,51),(0x1ae93f52f9c3d4895f8,17,58),(0x28bfcfa7dfad68d004da,18,50),(0x3edb0dfc8def2048d7a0,20,46),(0xcbe45adb09b658e6c68,20,53),(0x7b14de37e605d801e5e0,21,58),(0xa943f7c1cd84bcfb120,22,36),(0xa26231c506e97b24740,22,46),(0x54a1fbe0e6c25e7d890,22,51),(0x107ce8ecb6e29c4b6db8,22,53),(0x4d94800c595c94e2a0,23,29),(0x5398b0dfb13cf415be0,24,39),(0x191a04eafd3610c0e9c,24,40),(0x62ed20df2118bdab1b38,24,51),(0x5e1e593530ed8a426748,24,53),(0x3f90ed9491396468e990,25,45),(0x37a1bb5e829b1ae9d2e0,25,50),(0x79ccddbc66f58e9f350,26,45),(0x122b69fdb0d680504900,26,56),(0x524479187ef81377440,27,27),(0x277ebdb53f2890e36780,27,44),(0x38a29699ab2eeeb1cf50,28,36),(0x2877d2f6afe991012860,29,29),(0x409abea37ba228b5d960,29,31),(0x3836ab7ba58b0c505b40,29,36),(0x1f8d3b8aad6184f97a8,29,40),(0x6ef3d942107b9b6c430,29,53),(0x90ed1d8fec3a1f75ec68,29,57),(0x54a1fbe0e6c25e7d890,30,50),(0xc5c57b159d7c729c1f0,32,32),(0x1bb901764589bee0dd8,32,54),(0xcdd0f083314d56bf788,32,58),(0x1993a05aecdb92c5ff50,33,36),(0x771043ce99e6af9c1d18,33,53),(0x2472744a5bd325ac310,33,56),(0x5e2d9710b8479ae2158,38,48),(0x30db8f847c84d5024bc,38,52),(0x127fe5d597b109a7ee38,38,53),(0x2311cbd9318e0ceff60,38,54),(0x352a758334e30d59ed4,39,58),(0x622e0bb5549d13ae3b6,40,45),(0xbe9d9bbd0b3c794bfb6,40,46),(0x514ab391c7e78a4e825,40,50),(0x1d38712ca107b066b4c,40,52),(0x155331811dd2e9b817e,40,53),(0x68bbbeb381f3d19f7da,40,55),(0x109757d5f007f52301a,40,57),(0x4563b785a7d43bd8ed0,42,49),(0xa32be8e0a09b7aeb69ec,43,43),(0x696419ef5a64a746dd1c,43,47),(0x6421f195f01d57012d50,43,50),(0x15985455b223da5c6388,45,57),(0x6becb2660bcbb6589c5c,46,51),(0x11671446a268113e7d370,47,47),(0x1e6b5fba3cb08c58c1af,47,50),(0xc3a5c7b1a3b7fdaed1c,48,57),(0x1d063b857adc74dab38,49,54),(0x4e3c5a1d4a15d2562a8c,51,51),(0x148385ff19a3d35726db8,51,53)]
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
theorem conclusion : AffineWireTree.Solves t6379 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6379

namespace W113Vega13.C00.N6380
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6380
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6380.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x9215bd70fc994cce00c,0x100100121100,[.raw 2 0x37df75f 10 0x12b020132012e012c06]⟩,⟨2,0x19e9373c81e5a17143fc,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xaf068f70d42576bdfc0,0x100100211100,[.raw 2 0x37dfd5f 21 0x12b0205390a380a350f320f2c0525041906151e11]⟩,⟨2,0x1eabb9497ccab38935c0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x8f7504ceb8a3b18a338,0x1101001010021,[.raw 2 0x177ddfd 8 0x12f020137022404]⟩,⟨2,0x34da173d79906c1ca34,0x1011011020011,[.raw 2 0x1d75ff5 10 0x132012e012c06012b02]⟩,⟨2,0x1755782d94878a77d4f4,0x110101011002,[.raw 2 0x35ddd7f 8 0x13a020138020204]⟩,⟨2,0x3402ab7b6d9ceac2dc,0x1001011020011,[.raw 2 0x1f75ff5 10 0x12e020132012c012b06]⟩,⟨2,0x190ff87bb2b959799518,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020135020204]⟩,⟨2,0x305af3315000152dd50,0x1001010111002,[.raw 2 0x1f7757f 10 0x1330130012d06013602]⟩,⟨2,0xec3c6ab468b6361e2c,0x1001010210001,[.raw 2 0x1f77dfd 27 0x12d02053805370a360a3505320a2b01270a230421042004191e17]⟩,⟨2,0x48b11e7316c99fd0400,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x7b1fdf500e5b9d73dbc,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0x643193dda711e62e538,0x110101001112,[.raw 2 0x35ddf57 8 0x135020204012d02]⟩,⟨2,0x18c464daa1f8238e738,0x110101201110,[.raw 2 0x35ddf57 27 0x53805370a360a3505320a2b01270a230421042004191e17012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6380.length) := [(0x1ab3802a90db25c25e48,13,51),(0x112b0ec632bede1d2c58,13,52),(0x273dc6ba593e4368a57c,13,53),(0x30114753b381dd76cae8,13,56),(0x232cb80cd1545b440140,14,24),(0xa06ab918ecd0be80210,14,51),(0x205fb508c83b95128af0,14,54),(0x16fbe34bb789ce2ee52c,15,53),(0x8f1d0a0dd1edc4cc644,15,56),(0x3c3602438c37d2c151e4,16,50),(0x145b185a6c067b79dcc0,18,50),(0x8402cfb1d017ce9e610,19,43),(0x17b85bacb3b8e7a5badc,20,46),(0x9576857d479a9214900,22,36),(0x658f0c6dfb379060298,22,46),(0x1bee5415125737c68298,23,55),(0x1f07e783809c391e258,24,24),(0x15e27e7bdd01fa96fc0,24,39),(0x32e6c8a9afa1db906a4,24,40),(0xd4828ba8ee0d3e5788,24,47),(0x3f4427b72c5fc2e69dac,24,51),(0x1c5faad2746849d8dc8,24,52),(0x633978566efe95063060,24,53),(0x14bc743fcb11a0589a9c,25,45),(0x22100eb9a3c4a3b5bade,25,50),(0x394e045c6d88059d1d6c,25,56),(0x158ead62e24e538a6ffa,26,50),(0x68f0d6a35ffd36c8278,26,56),(0x4ad714aca0170e5a728,27,54),(0x2cea25346acc3b41130,27,55),(0x1ed675788b07b8f53ee8,28,36),(0x1f38f157c6f2a25094c0,29,29),(0x340a31fb2537b8ab0138,29,31),(0x5bea4815ec31fccc558,29,32),(0x2550a49743868760858,29,46),(0x1389f32c6b485dc46fbc,29,48),(0x5b875eaa8d21008e0cc,29,53),(0x67c6e8c46a2beb5a72f8,29,57),(0xe17f83323d84b41af70,32,32),(0x1ae1ff96a552c880a770,32,56),(0x2bd83155ddd2838454cc,33,56),(0x13eaae27666529a0d68,38,52),(0x682392f3c85d93b2c30,38,53),(0x7473f130111d6776e0c,39,46),(0x254d3f03353541222c6,39,51),(0x23f66afbb90d05ed168,39,52),(0xc2ff66dbced44188,39,53),(0x253b231a8580c69d7be,39,54),(0x31b58efb2555a9dc3b0,39,55),(0x7afabd8dd1990b1773e,40,46),(0x23f972cc64f723ac388,40,50),(0x71236038d69cf12c82,40,51),(0x663337ce68ce8f001c,40,55),(0x2fc5e67efaed0d7e7e0,42,55),(0x7b96e9f064e2222e4c70,43,43),(0x766abc5f239515d85a48,43,47),(0x86d401b685da38a74bde,43,48),(0x6cadea64c164b7ba6cc8,43,50),(0x576b088c3cb6279bd658,45,45),(0x72c6c4fd1570f2b75d30,46,47),(0x17f9cc248d45d21ebeb2,46,55),(0x8bd43ccaee365ebeb8ac,47,47),(0x861c491ede0dc630d29a,47,50),(0x510c4ea07eac50c92dbe,47,51),(0x24fca51314bdaca4814,48,50),(0x1e28bf521dad5bdba802,48,57),(0x8b02b38c8643b057e02,49,52),(0x750abbc0bf0f1053c2a,49,56),(0x453f1f0f9b077cc89520,50,50),(0x298871590e00b2f8f91b,50,53),(0x482d5246416f24e1eff0,50,56),(0x63de3d19e2bf2967c1bd,50,57),(0x75d178842907ff61c44c,51,51),(0xc2f4c7d3ebab61245c10,51,53),(0xc3c03cd7d3006dcee2ce,53,58),(0x41e86c2a34d02e97d10c,54,54),(0x1cb83dd1dd551118d3a,58,58)]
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
theorem conclusion : AffineWireTree.Solves t6380 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6380

namespace W113Vega13.C00.N6381
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6381
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6381.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x7d7ab62cbc1305e468,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x128bdc3a6fab5509bbc,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x7c96e647385e42cff0,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b0201380132012c020608]⟩,⟨2,0x12bf2d7fec28050ca2c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x492cf39bb69762a2d0,0x1001011020011,[.raw 2 0x1f75ff5 10 0x12e020132012c012b06]⟩,⟨2,0xa53f22d6d3952ec9b0,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201360133013006]⟩,⟨2,0x932421e81e716ea5a0,0x1001010111002,[.raw 2 0x1f7757f 10 0x1330130012d06013602]⟩,⟨2,0x975e2035edea3caa68,0x1101001010021,[.raw 2 0x177ddfd 8 0x12f020137022404]⟩,⟨2,0xb5d38874c6ee1dc91c,0x110101001112,[.raw 2 0x35ddf57 10 0x1360133013006012d02]⟩,⟨2,0x683b8a35156176f58c,0x100100121100,[.raw 2 0x37df75f 10 0x12b020132012e012c06]⟩,⟨2,0x933c11df68d532f530,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x6dd00d8492ee34bde0,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0x36db9f449cde434628,0x1001010110102,[.raw 2 0x1f775df 8 0x12d020204013502]⟩,⟨2,0x38d03f174eee1d0f8,0x110101201110,[.raw 2 0x35ddf57 27 0x53805370a360a3505320a2b01270a230421042004191e17012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6381.length) := [(0x122bf2759258598b468,13,46),(0x1d348474cf801d4c6f0,13,53),(0x1b41a447385b372d590,14,24),(0x65ae95318fb0c8954,14,57),(0x52f2a54aa655e63170,15,45),(0x340ad285ae7bb557cbc,16,50),(0x7e16bffb089bf6e368,16,52),(0x790fefdc982bb5811e,17,57),(0x204fc678b0e9ea72d9c,20,46),(0x10e93593d7bfaa3728,20,52),(0xb63b4d0a4c8584e9da,21,55),(0x266d345c5b312680a08,22,46),(0x6ca75fd7c1751840fc,22,50),(0xd7959880d0b4e1d2a8,22,51),(0x4260853ccce8ddfb10,23,29),(0x13c68ddd0957fd98d2a,23,55),(0x1a6abb3ae23cbba9c4,24,39),(0xa346fde5399c68c08,24,40),(0x12b11e8cc1bab3e9aa4,24,44),(0x78b8206a8cb8fec940,24,48),(0x1eb023c9aba49a5417c,24,52),(0x49a16c4b04a78153bd6,24,53),(0x53a240126a9ee10428,25,48),(0x3744e9335c2cdc6bbe,25,55),(0x168b658f0d5b1e7c6ec,25,56),(0x18c073894f9edb9ec74,26,50),(0x121bd8c34bdcc16df34,26,53),(0x10c319b14ad0e7a51a8,26,56),(0x188ceb1524d0f1582be,27,57),(0x43b8356ca98226b7b2,28,55),(0x683606934d7d7c0180,29,29),(0x362340292131825248,29,31),(0x9626d81f94c042aed0,29,32),(0x13fc6f9b20a7e3da248,29,45),(0x2d62e5b87f4f85c3398,29,46),(0x52b167f12856b1d754,30,48),(0xa36ea662a508098ba2,30,55),(0x1da2d2043446540d9d4,31,44),(0x3591861611804cd304a,31,57),(0x5dd22cbf15cd8b1790,32,32),(0x376a0b07d7455401110,32,48),(0xcc58a894cfd031d168,32,55),(0x140dc467418be6ca156,32,57),(0x28ae93fd5607a7161f8,33,53),(0xec7ce7a943368d173c,33,56),(0x4e1a60c06adce26b43c,35,43),(0x191f952ca1572f50556,35,50),(0x5a88394adeb08ae7484,36,52),(0x3e3d17c7e472f86337,38,53),(0x110ff84965bc7ac9f9,38,55),(0x6ab3eca138f9dcd7,38,57),(0x747a4c9a8a2aaf8b9b,39,46),(0x4b1d84cd28553a1226,39,52),(0x2e7dd016f6fd644b9f,39,55),(0x73cf92abb91c2844d1,39,57),(0x1fb235f161eab07c92,40,45),(0x64577a9c2c922e0ea3,40,46),(0x362d9360f328090cdb,40,50),(0x70b28d5b8baaf77fbf,40,53),(0x24b9897fe6dd8e24a6,40,55),(0xca6f07c7a4bd370e2,41,55),(0x1a310e0991dddc7585,42,55),(0x2d69e6a43554f24d4,42,57),(0x49b32a5a6f13ef8485c,43,43),(0x2415af697d4bd831bde,43,47),(0x462457a955b43678496,43,48),(0x7094c841ac2e631d5ea,43,50),(0x50a3e3a4efada739cee,43,56),(0x702f07607b4cb8812b8,45,45),(0x340f78fb1ba85173470,45,50),(0x5fe91568d201b178f59,46,56),(0x67118f8c0876b187108,47,47),(0x6553efb045cb39c15ea,47,50),(0x4b63f60cf3915b73e0a,47,51),(0x1df1e85290dacf1cb94,49,57),(0x34f0c7864efd9f452b3,50,50),(0x5e541bf0ed33de3df0e,50,56),(0x50b5b733aa0117fd90e,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t6381 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6381

namespace W113Vega13.C00.N6385
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6385
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6385.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x8f5b6c3e9bf8d0cc7ad6,0x110101020001,[.raw 2 0x35ddffd 10 0x1360201370202020106]⟩,⟨2,0x3971241fbb02bbf83c4,0x110101020011,[.raw 2 0x35ddff5 25 0xa360a3405330a240221021d02190216021319130137020204]⟩,⟨2,0x51d10dd27ddfa57e2704,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x21cfb73b265af2fe677e,0x1001010121100,[.raw 2 0x1f7775f 25 0x1370202040a360a3405330a240221021d0219021602131913]⟩,⟨2,0x4d5a1fba834548936380,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0x18fb89fbc94b5945607a,0x1001020111000,[.raw 2 0x1f7f57f 21 0x137023c31012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x1183ac378e38d131ff5e,0x1001010120001,[.raw 2 0x1f777fd 12 0x12d02013401330130020208]⟩,⟨2,0x310e2f0e9a1b1e1080a6,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013302]⟩,⟨2,0x323b942ab3eed2930df4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x8a4aa43429fafec80a2,0x100100121100,[.raw 2 0x37df75f 10 0x12b020132012e012c06]⟩,⟨2,0x12674c1935bb1f6256c6,0x1001010121101,[.raw 2 0x1f7775d 12 0x1330130012d020208013402]⟩,⟨2,0x301108bddec24e7b4c00,0x110101021110,[.raw 2 0x35ddf57 12 0x13401330130020208012d02]⟩,⟨2,0xe1d5b985ea871bdb6f8,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x3f387a2e1a8189dd645a,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c31012a012946240a210a1f0e1b0a187811013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6385.length) := [(0x3a126f97464346c88363a,0,55),(0x810a382ebec54c048e5a,2,39),(0x1dbcee8c386c202a3fea,9,42),(0x3fe36dfe5089757cbc60,14,29),(0x27178d7b94d85797ccee,16,43),(0x33927db611e7cab206e8,17,43),(0x6b111ed4dd08cb35abd0,18,35),(0x2bc6230aa1206bf31f82,18,54),(0x15df67c794e97573cf2c,18,55),(0x271e47a53b688e75c7ea,19,43),(0x1e41c116f91efbf1ff248,20,35),(0xcb7eac1cc80385f0adc,20,47),(0x115be0c9d91c430e374ac,22,34),(0x16b80257ef702e033c118,22,35),(0x21f6157fb590143fee2,22,45),(0x1255b423c44b0b35313fa,22,47),(0xc36ed639011cd3f9a1cc,22,50),(0xd9c24bccd09373864c64,22,51),(0x10f9776b34031fe5496be,22,52),(0x91198e613924179a7874,22,53),(0x1867ffbde22d7c4324d8a,22,54),(0xbede22d88db3a5042070,22,55),(0xcb5b41737cce54c6e6e,23,55),(0x1331ecbb6c916234dea4,24,25),(0x3d189b50555490cfe114,24,55),(0x1a60113f63f1b9b3e62c,25,25),(0x16935e8b7e182bd9e8ec,25,31),(0xad29296cfbb996d22752,25,43),(0x48d1b02350fb8c365580,25,46),(0xd3073bfda3fe171ab09e,26,43),(0x32bb99c334009760ae3e,26,55),(0x11cba9cd0c05c7a924dc,29,32),(0x2315d9db24d76aced4d3c,29,35),(0xd7addc6a356229f1b74,29,39),(0xecb4e4725cc79f1c03ce,29,49),(0x595184af79738bad4150,29,50),(0x10c90a17978f18da3d238,29,52),(0x12896f0ebc87996ce4a3a,29,54),(0x607a3684d26ef31ce2e0,31,52),(0xcdf2aa7f505881e74b08,32,34),(0x6b77c2981a38ec84047c,32,36),(0x43ca3a7646f84349f94,32,42),(0x52a24fd7c6cc0623db00,32,43),(0x24fd12205ef61701c794,32,53),(0x136d45e19a30027287be0,33,36),(0x4e1df7cdce76b574922,33,39),(0x333dc0ea868e6e90fca1e,35,53),(0x25eced32b16cea1c464e,36,39),(0x1819a84bc6452637dc954,36,44),(0x2f1ada8e1ffd873e0919c,36,51),(0x53c9e67611f6cd700,39,39),(0xe92b89a745534a7c57,39,42),(0x235765f1d80f35cc0648,39,48),(0x1afd0cc645b95a67f0b8,39,50),(0x3c9917eeef72054d3b2,39,52),(0xcde52658e4140dd40cf,39,53),(0x757aa9655cd7ed10371,39,54),(0x2169ce8320c5a76f049,42,44),(0xcd2ca3f657c3c1341bd,42,51),(0xc6d3c884840642526d9,42,55),(0xf585625ccd9e4048a8c8,43,43),(0x171ef22dbdbc9ae72627b,43,47),(0x190ffc33716636d45325b,43,50),(0x1f50414b626917df0f1ea,43,52),(0x7ecbe1323cc2ff25eda3,45,48),(0x2956589a08c418b29132a,47,47),(0xbd3a224ddcb3edf05754,47,51),(0x814e8aded78127806baa,47,53),(0x18f7782f3ea56eeeb9cb9,48,52),(0x38c46bf04ae9b45316e9b,48,54),(0x380c1642e19b6a4a6c380,48,55),(0x25088070581039cb3770e,50,53),(0x163f34b90becc2e6b4cfa,51,51),(0x15ed11f1002396d6b94ba,51,53),(0x1186fb3b535b08137b924,52,53),(0x181f62e8ff8441fb97f47,53,54),(0x15e29ec3b1a36d4c25562,53,55),(0x30fac9b499648ffa6b7f6,54,54)]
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
theorem conclusion : AffineWireTree.Solves t6385 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6385

namespace W113Vega13.C00.N6387
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6387
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6387.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,62108,0x110101000112,[.raw 2 0x35ddfd7 10 0x1370201330130012d06]⟩,⟨2,92130,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,16781,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x2be16,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2b053,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,61331,0x1001010120001,[.raw 2 0x1f777fd 12 0x12d02013401330130020208]⟩,⟨2,58079,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201370133013006]⟩,⟨2,78245,0x110010001112,[.raw 2 0x35f7f57 10 0x1330201370130012d06]⟩,⟨2,13899,0x110101021110,[.raw 2 0x35ddf57 12 0x13401330130020208012d02]⟩,⟨2,10306,0x1001010121001,[.raw 2 0x1f7777d 12 0x1330130012d060134020204]⟩,⟨2,45757,0x110101020010,[.raw 2 0x35ddff7 21 0x13402053805350533052d02200418021602150a11]⟩,⟨2,0x3226b,0x101001020011,[.raw 2 0x377dff5 8 0x138020132020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6387.length) := [(4349,0,0),(9450,0,1),(10591,0,2),(8711,0,3),(9754,0,4),(9823,0,5),(9428,0,6),(9358,0,7),(9719,0,8),(9986,0,9),(9816,0,10),(9108,0,11),(9070,0,12),(4492,1,1),(9749,1,2),(9801,1,3),(9806,1,4),(9471,1,5),(9384,1,6),(9466,1,7),(9969,1,8),(9158,1,9),(9952,1,10),(9488,1,11),(9362,1,12),(3819,2,2),(11204,2,3),(9547,2,4),(9155,2,5),(9909,2,6),(9991,2,7),(8801,2,8),(9499,2,9),(9061,2,10),(9951,2,11),(10073,2,12),(3851,3,3),(9321,3,4),(9887,3,5),(9241,3,6),(9231,3,7),(9905,3,8),(9801,3,9),(9691,3,10),(9185,3,11),(9181,3,12),(0xf7768,3,35),(35795,3,39),(0xa71a8,3,50),(4699,4,4),(9400,4,5),(9628,4,6),(9614,4,7),(9442,4,8),(9566,4,9),(9470,4,10),(9602,4,11),(9588,4,12),(4631,5,5),(9668,5,6),(9696,5,7),(9615,5,8),(9286,5,9),(9635,5,10),(9759,5,11),(9822,5,12),(4691,6,6),(9332,6,7),(9798,6,8),(9358,6,9),(9628,6,10),(9514,6,11),(9444,6,12),(4627,7,7),(9654,7,8),(9352,7,9),(9524,7,10),(9558,7,11),(9652,7,12),(4401,8,8),(10038,8,9),(9019,8,10),(9679,8,11),(9982,8,12),(4279,9,9),(9744,9,10),(9942,9,11),(9828,9,12),(4509,10,10),(9676,10,11),(9872,10,12),(4591,11,11),(9148,11,12),(4402,12,12),(0x16a1db,12,56),(94594,14,22),(57653,14,52),(0x313d4,15,54),(35218,20,21),(0x3ec82,20,35),(0x54323,20,49),(0x275ff,20,55),(64885,21,44),(0x38918,22,24),(0xf5a32,22,45),(0x85dc4,22,50),(0xeadf3,22,51),(0xe8dd0,22,52),(80938,22,53),(0xb3022,22,56),(82715,23,54),(0x7269b,24,35),(0x2dc31,24,54),(0x56ef0,25,54),(0x1dfc8,26,54),(0x23efb,29,55),(0x1f85d,31,54),(9037,33,39),(32474,33,54),(0x1f2dbd,34,35),(0x5f054,34,53),(0xc7062,34,55),(0x2b1b7,35,45),(0x7465c,35,51),(24516,35,53),(0x17e476,35,56),(50395,36,39),(0x4c2b6,36,43),(0x1c5e36,36,45),(0xcc1d0,36,51),(0x10dd09,36,54),(21872,39,46),(98853,39,48),(17797,39,49),(0x24bda,39,50),(60613,39,55),(16455,39,56),(15415,40,48),(13894,42,51),(29638,43,48),(0xb37b8,43,50),(0x7d8ae,43,52),(0x2c49d,44,55),(0x1f4c27,45,48),(0x72285,45,52),(79407,45,53),(0xb6971,46,54),(0xd1296,48,50),(0x68a9d,48,51),(0x2f2bd,50,50),(0x9dd03,50,53),(0x2491ee,50,54),(0xf42f3,51,53),(0x132172,51,55),(0x1f223,52,53),(0x2814b,52,54),(0x4feb4,52,55),(0x24a521,52,56),(35857,53,53),(0x102630,53,56),(0xf2ba8,54,54),(0xff507,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(44501,![1,0,-1,0,-1,2,0,2,2,0,-1,-2,-4]),(286,![6,-7,-11,-34,-28,-31,25,40,22,8,15,-15,27]),(521,![3,1,-4,3,0,-1,1,1,-1,-1,-1,1,1]),(125,![28,9,-40,29,-4,-8,7,9,-14,-5,-14,11,11]),(236,![14,-24,4,14,5,-13,-8,-5,30,-40,19,9,-3]),(708,![8,2,-6,6,0,-8,0,-14,-15,-17,-10,20,40]),(1400,![4,17,25,-40,-12,3,-8,-9,6,-9,-8,3,0]),(1395,![20,17,-4,-7,-27,-40,18,26,-7,18,22,-4,9])]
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
theorem conclusion : AffineWireTree.Solves t6387 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6387

namespace W113Vega13.C00.N6390
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6390
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6390.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x4c5396f296087b2ba,0x120101011000,[.raw 2 0x37ddd7f 21 0x13a02053705340a2d052b041602150214020e0f11]⟩,⟨2,0x2d83cc2c4c683f530,0x110101021000,[.raw 2 0x35ddf7f 25 0x13a020a370a340f2d0a2b081a0219021802150214040e1915]⟩,⟨2,0x4513aefd52b4ca240,0x110101000112,[.raw 2 0x35ddfd7 10 0x1370201330130012d06]⟩,⟨2,0xd6152a4a779eb006,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x33cc12325b773cb1a,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0x30cf4615fa84c0794,0x110010001112,[.raw 2 0x35f7f57 10 0x1330201370130012d06]⟩,⟨2,0x356ec7d8e4984920c,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x2cdeff460f379334,0x1001010121001,[.raw 2 0x1f7777d 12 0x1330130012d060134020204]⟩,⟨2,0xd0a3c228d0568b84,0x1000120111100,[.raw 2 0x1fdf55f 10 0x138012e012b06012c02]⟩,⟨2,0x1faedb9c7d8e9dea2,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020138012f012c06]⟩,⟨2,0x26430ad9e962dd60a,0x100100121100,[.raw 2 0x37df75f 21 0x12b02053a053605340a2e021804160215020d0f11]⟩,⟨2,0xb6858754d312cdb6,0x1001010111002,[.raw 2 0x1f7757f 10 0x1330130012d06013702]⟩,⟨2,0x1dbbfd517ba7dcfdc,0x1021010100111,[.raw 2 0x1f777d5 21 0x53705340a2d052b041602150214020e0f11013a02]⟩,⟨2,0x129558b4f48dba2c0,0x110101020010,[.raw 2 0x35ddff7 12 0x1340201330130012d020208]⟩,⟨2,0x3a5bb26194b8a096e,0x1001010120001,[.raw 2 0x1f777fd 10 0x12d02013a0202020106]⟩,⟨2,0x482da72513253b3d8,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013802]⟩,⟨2,0x174d1f6639893a1ae,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x12f020138012c012b06]⟩,⟨2,0x23bcb157a575647e,0x2010110101100,[.raw 2 0x3dd775f 6 0x13802012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6390.length) := [(0x33a62c9e29a384960,2,39),(0x7784cc00ecc6ed40,9,39),(0x4dc3437a386e3bfa4,13,53),(0x32c6fea2d779c5684,14,29),(0x17d50023f3dcad35a,14,47),(0x530288253b7b585a2,14,51),(0x1c9e336cabeaad8b8,16,22),(0x27d5c2b0e3fb39f94,16,53),(0x7489b2b26e051d0ca,16,55),(0x3f5bb6d0bd85f2cb4,17,34),(0x118b97a6ed149eee40,17,43),(0x3b8b1e0201077bb3a,17,47),(0x7b911520ccc4d41d8,17,52),(0x1696a79e3e48a2304,18,34),(0x8edbfac62b4104bd0,18,47),(0x79fd827fbaed513c,18,51),(0x5dd0d640ec2d42b30,18,52),(0x8a4c4ae838b7c93de,18,58),(0xb37722cb787ef4a0,20,22),(0x96d4d6d00c223ee4,20,24),(0x63cdebc94a8d81420,20,54),(0x378e45ff3c0a68c80,20,56),(0x2f68342f2ec994ee2,20,57),(0x24d7f2eb37d308cec,20,58),(0x51e91345b160d84f0,21,29),(0x97e29d4a0365ebde,21,39),(0x32747c7770752549c,21,43),(0x12cbef06f5cc19168,22,29),(0x1824e3c8e0f3996e30,22,34),(0x15d6e9de27196baf0,22,39),(0x15239553c04b1786bc,22,45),(0x12bbbb5fcb8ce7d6a,22,47),(0x366a997edc1ed19a8,22,51),(0xdab266feb016ab23e,22,53),(0x78fcb8e906d6a79aa,22,57),(0x1465f4043e17aa0ca4,23,45),(0xbf542f148d6149b9c,23,58),(0x68ebfea028b92a64,24,31),(0x807b348e752672baa,24,55),(0x212b3e918808f2704,24,56),(0xf56624dbfd212f6,25,42),(0xb7eb81141c65a2eda,25,44),(0x898684f84bde8ac2a,25,45),(0x63d1817889bc632a,26,39),(0x6fee37717e598d426,26,51),(0x4d5643bf80c3432c,27,31),(0x625c7239c4846314c,27,36),(0x9479374fdb6254d08,27,55),(0x13a34eb811b0c0ce0,28,29),(0x1f54d76feef542528,29,31),(0x262beedecb289d8c,29,39),(0x723307fb21a00c372,29,53),(0xd14675e2e3d8e2afe,29,58),(0x9df0cdad170bb9088,31,45),(0x1edb7dd14492b5c78,32,43),(0x193377517c2a6a2d2,32,47),(0xcbcdb896b9658d9ac,32,52),(0x10dce27aecd68ee99c,33,51),(0x140b0f351ce09f078,33,58),(0x6bf9210ee28e03b0,39,46),(0x10cd86d5a0327309d,39,48),(0xe2e7190b7deca9d4,39,55),(0x15774927fc864f94,40,51),(0x9a094aaacb6d516e,40,58),(0xabde6be56ab4e2a4,41,48),(0xbb071c4a3e0de0fa,41,55),(0xcbca5f54c5725ac8,42,43),(0x16e7a3d6ab283e2f0,42,46),(0x10361dc5bf85b6189,42,55),(0x144edbeb6335d6d892,45,48),(0x1a32d08570cea0844e,47,47),(0xba2010036130d46d2,50,53),(0x7e23372a9924dd386,51,51),(0x7a2acfed28f54aa1c,51,53)]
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
theorem conclusion : AffineWireTree.Solves t6390 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6390

namespace W113Vega13.C00.N6391
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6391
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6391.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x48abc4e027a0bf3883daa,0x110101010002,[.raw 2 0x35dddff 10 0x13602013a0133013006]⟩,⟨2,0xc8c3ff9bf3fd4e7607c0,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x286a308fa9fa01c0e02d4,0x1001010120001,[.raw 2 0x1f777fd 12 0x12d02013401330130020208]⟩,⟨2,0x22f73c80f920eacfe2482,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x166f09aed7413ceda1360,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020138012f012c06]⟩,⟨2,0x4e76ac2f9979b9e46132,0x1001010200111,[.raw 2 0x1f77fd5 21 0x13a0201380136013401330230012c012b02230211]⟩,⟨2,0x859abc5448e28ac883a,0x100100121100,[.raw 2 0x37df75f 27 0x12b020a39053805360a3405320531192e052d06160215020d1e17]⟩,⟨2,0x14b12aa570f00ab1ba040,0x1001010121001,[.raw 2 0x1f7777d 12 0x1330130012d060134020204]⟩,⟨2,0x1479d0d569cac6b25f680,0x110010001121,[.raw 2 0x35f7f5d 10 0x13302013a0134013006]⟩,⟨2,0x2cc3fe9799c36bed43f98,0x110101211000,[.raw 2 0x35ddd7f 21 0x1380136013401330230012c012b02230211013a02]⟩,⟨2,0x18b6531c33ef2cab8b80a,0x1000120111100,[.raw 2 0x1fdf55f 10 0x138012e012b06012c02]⟩,⟨2,0x108bc16e9f51bf62f0df4,0x1001010101112,[.raw 2 0x1f77757 10 0x13a0133013006013602]⟩,⟨2,0x12eb17b886f199663d0ce,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0x261cc36416bee1af6c2c,0x110101001112,[.raw 2 0x35ddf57 10 0x1370133013006012d02]⟩,⟨2,0x4de03e7209bfa7940dba,0x1001010100121,[.raw 2 0x1f777dd 10 0x13a0201340133013006]⟩,⟨2,0x17fc6c67caaa855052c84,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013802]⟩,⟨2,0x1a30f80d45eb33d16cf54,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x12f020138012c012b06]⟩,⟨2,0xc8d0d25f284741520f36,0x110010200111,[.raw 2 0x35f7fd5 8 0x131022204013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6391.length) := [(0x9eb3bb6f0d9fa98386a4,2,39),(0x9b4b9ac02319d950159c,3,40),(0x20fde694acce21c3d3e4,14,22),(0x98730d905afb86bdb0b0,14,29),(0x1de5ec47e90f925a8bdf4,14,51),(0x11c0317f98ea82f009730,14,55),(0x323cdbcb23a9d6e86cf5a,14,58),(0x1d51d47b270bb88677378,15,51),(0x1ab51f8758add280b728,16,22),(0xca1f1279c6dfe2156996,16,43),(0x6255d3fa9f05077681030,17,47),(0x2d1075162578849420ff6,18,47),(0xabf742890ebeb665bf88,18,51),(0xe9428a34c9fbf859d1c2e,18,52),(0x7a819b0a6dcdda24617c,18,57),(0x1f64a9bbae6e684329494,20,50),(0xa1a8db8006a6bec22ec0,20,56),(0x2172b8627957fea18efe2,21,44),(0x6e5ca82b470a145ac458,22,22),(0x952788d1c602d90491aa,22,39),(0x487949e45b68f1b17fdc6,22,45),(0x3eaf4d8e0cad066014ade,22,47),(0x9c46570fe7212601c7794,22,51),(0x177dbeaf2853cedd954f4,22,53),(0x69e704dccb9c72b96484,23,44),(0x7c0469f376189633b6e3c,23,45),(0x315eb5c72f77b93061074,24,25),(0xd62929c0c0f3b3a67370,24,35),(0x112143c62983da57af6cc8,24,36),(0x4e1f6008640f79354f950,24,55),(0x15dc0bbd5b85cdbf40b54,24,58),(0x48856eb6a7e7d43d52d4,25,25),(0x8f0a73adfaca137ac4fa,25,44),(0x978a2ce6ee0549841fee,25,46),(0x74cfd48e106f58e9ee822,26,43),(0x48b3bd99016ea9055188,26,47),(0x1f89bd2a146b434eb8e42,26,51),(0x2a1eec584ca2ef4a07c9a,26,58),(0x7588c52809fd09ea1694,27,52),(0x12603373924598664089a,28,53),(0x295cd5174c46f4ed361c,29,39),(0x9033a7055c222f7ad03c,29,53),(0x75fb44ca051301ce5d2f6,29,54),(0x45900cf9df2154314df46,29,56),(0x4044df32a50f620e7f1dc,31,44),(0x4375c7ce3884feacb6fc8,31,45),(0x5e98d9ac7492ccb46437e,31,49),(0x2f48dcd5928830978f540,31,52),(0x306ed7579d7902ecacfde,31,54),(0x78e97b6edd6ae9fe75fc,32,39),(0x9cfc7f913a2da8e54d706,32,43),(0x45fe7cce767e9992042e,33,39),(0x780da07c820ea5ab7542,33,51),(0x1bee8d3f137b2feaae824,33,53),(0x3c3a232a187aa5e238aac,34,50),(0x8c7fcee81c0c59245e2e,35,39),(0xe3999c735fe7bec51b18,38,48),(0x254671d83c107b3c921d,39,46),(0x73f296ac63a9d0fdfbdd,39,50),(0x1ca8fad0d86d4566d839,39,54),(0x4cce9ed7082c9d7b2fba,39,57),(0x44241de6457c5258563a,40,48),(0x3d490be1d8c4fe871b0c,40,53),(0x70c3036b68a4bcdf80e9,40,54),(0x1085521c51e2f0818d9be,43,47),(0x6b8c20b494ac69513b15,43,50),(0x665f6cc037f827267b05,46,58),(0x115cea9819aca48981e77a,47,47),(0x115b142e441a4bb82acdfb,50,53),(0x831cb79567156de03838,50,58),(0x16afb9e3432bb26701e38e,51,53),(0x22132d23b365fdcffa98e1,52,55),(0x9634f26a4695754fcce25,52,58),(0x23508fb9cfbe149c981b5,53,57)]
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
theorem conclusion : AffineWireTree.Solves t6391 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6391

namespace W113Vega13.C00.N6392
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6392
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6392.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x4e9c5a69dd0a99d85b3af2,0x110101010002,[.raw 2 0x35dddff 12 0x13602013901330130020908]⟩,⟨2,0xe5576142f60988c293bee,0x110101011002,[.raw 2 0x35ddd7f 12 0x13601330130060139020904]⟩,⟨2,0x2be9b4c79a380709657a6a,0x1001010101112,[.raw 2 0x1f77757 12 0x13901330130020908013602]⟩,⟨2,0x2d6988f163b6f0bc39007a,0x1000120111100,[.raw 2 0x1fdf55f 21 0x53905380535053405330220021906180f11012c02]⟩,⟨2,0x9ae0ce623f44cc7fe9a4e,0x111021000011,[.raw 2 0x357dff5 21 0x12c02053905380535053405330220021906180f11]⟩,⟨2,0x4703b914b30f8f18daa516,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0x280a6e958e0fd7bcd82b16,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0xd9c80c27bcb630a49b32,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0xfb1193dcf43322210966c,0x110101001112,[.raw 2 0x35ddf57 10 0x1370133013006012d02]⟩,⟨2,0xef1fe02ac41f6d49d6f2e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2d38fa1eadd947b98ed4d6,0x110101211000,[.raw 2 0x35ddd7f 23 0x1380136013401330230012c012b022302110139020904]⟩,⟨2,0x11c1d459b4a5b14caeb04c,0x1001010121001,[.raw 2 0x1f7777d 12 0x1330130012d060134020204]⟩,⟨2,0xa4d8b83d6c62d2ce4e604,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1d44f060e334f56b11bd6e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x8fb6b7af421820413dc2,0x1010010200111,[.raw 2 0x1df7fd5 25 0xf39053805360a34052d02200616020e14110130012c012b06]⟩,⟨2,0x17539734e8969aa3176db4,0x110101020010,[.raw 2 0x35ddff7 12 0x1340201330130012d020208]⟩,⟨2,0x9d460e60c6f6fc31db87e,0x1001010200111,[.raw 2 0x1f77fd5 23 0x13902090401380136013401330230012c012b02230211]⟩,⟨2,0x7155f31b3c73bb9e349d8,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201370133013006]⟩,⟨2,0x26f5a7261c75606186b7a2,0x1001010120001,[.raw 2 0x1f777fd 12 0x12d02013401330130020208]⟩,⟨2,0x15df4e8b20d162246f6f2,0x110010200111,[.raw 2 0x35f7fd5 8 0x131022204013002]⟩,⟨2,0x2bb6747ad4a04f098a93c,0x1011011020011,[.raw 2 0x1d75ff5 10 0x132012e012c06012b02]⟩,⟨2,0x2166f40e7b2d2e85e18ee4,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x12f020138012c012b06]⟩,⟨2,0x1d34b4e085e2c66b904c10,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6392.length) := [(0x22f7fb407692313bfdd6be,2,39),(0x20646bfb8c2e57b7411cce,3,40),(0x279ea3ff2117c977e8a688,13,53),(0xb64227d837e91eaac50ac,14,20),(0x1685f6f0710ae3ce7c0ae,14,39),(0xc5c52d0db91b49443768d8,14,51),(0x30a70ea0f9012e9625427a,14,57),(0x5f2fb9b3e758d42b26afb6,16,50),(0x6d5c88b7a416eab62d2ba,16,51),(0xb9b4eb1bdf042eefb960a,17,43),(0x760f85e93561e0698e6cc0,17,47),(0x3f57de855b5097bc5c114c,18,47),(0x359e671f42422ce583728c,18,51),(0x9c9fcdcaf933564ea843fe,18,52),(0x1436f8a0f0d3b924e7e542,20,50),(0x11d812b22ce1f71efdda68,20,54),(0xc321ce1110d07f9de60e2,20,55),(0x74ef607fcc35d8d333c3c,21,24),(0xa1e06702a7815d407f27e2,21,44),(0x885732e86a341427ce052,21,45),(0x13a3f213cc057f101f4e10,21,57),(0xc92c643d8abd475c40a64,22,39),(0x50730591f50d752968e79a,22,47),(0xd9db22796394570b2d4a0,22,53),(0x23a2e006cf567b640add4c,23,24),(0x293bdaf0ae40478849fe5a,23,44),(0x8614eff98699c38c4e4978,23,45),(0x310b262c3e825f9cd87fc,24,27),(0x129f475d6d58678e229fcc,24,31),(0x22718a1d1131fab4bdb960,24,56),(0x466b1191c32b40d1eda6a2,24,57),(0x7187bc0f4fef8333967ce6,26,43),(0x9e5fb9dd7bc90c8e222dae,26,51),(0xc6239ccd5939959451a804,26,57),(0x12594df92ffaf1a8ae5dcc,27,27),(0xee24f95fb5ff0b7cf4534,27,46),(0x8a698c136c72fadd4c59be,27,52),(0x313800a2db31b03f0a8a8a,27,54),(0x5f26523bcf47fc7daa998,27,56),(0x625db567e1debb48ad442,29,38),(0x1fb96a1a7fdd59c2623b0,29,39),(0x529e21251d176ce200816e,29,48),(0x1941c54201087c1797a3e8,29,52),(0x7890de502f371b64248614,29,53),(0x3500283b51671044b268bc,29,56),(0x2e759efe264403af3dbeb4,31,51),(0x58688d2bfc4ea06f4424ea,31,54),(0x102b8e828e7950b2163e72,32,39),(0xe3bb30f0a041ad9adf0ff8,32,43),(0x3aff34a12b1ae692d9a714,32,53),(0x701b5327ff752a62aa0c0,32,57),(0x17a7bc0b62a35feafe714,33,39),(0x7514ea249b10e8c3bd455c,33,51),(0x165429673462875da6880,33,53),(0x332c90b254c5323c830344,33,57),(0xcee0ae97cbc1f52b14b,38,44),(0x3a3f5ff88ca9b736481200,38,48),(0x15af38eff811cb29735537,38,57),(0x76b4c72c68b3c08d23e9a,39,46),(0x54cc1030b3cc3b9d65297,39,47),(0x108218bae2ad702a6eaa42,39,51),(0x141a2b68382d500a3156b,40,46),(0x10ee68a9f5da6c8ed9648f,40,51),(0xfb3b0746aa474b4e14c25,40,54),(0x2cbcde270c7f5646d88bc,42,52),(0x1874b669ba0db8cb53b4ea5,47,47),(0x11af3fcc054e8c131496941,50,53),(0x6d0d94b737fd389817653e,51,53),(0x1a2cedde17831fc73caefbc,52,55)]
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
theorem conclusion : AffineWireTree.Solves t6392 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6392

namespace W113Vega13.C00.N6393
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6393
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6393.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2f4ad,0x110101010021,[.raw 2 0x35dddfd 23 0x5350a340531052d14240a230221061d02161913013602]⟩,⟨2,59342,0x1001010120001,[.raw 2 0x1f777fd 21 0x12d0205360a3405330530042102200218020e0f11]⟩,⟨2,6738,0x1001010121001,[.raw 2 0x1f7777d 12 0x1330130012d060134020204]⟩,⟨2,0x29f55,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x18b70,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,79951,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,60748,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,99666,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,3865,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x2bc8d,0x1001010101120,[.raw 2 0x1f7775f 23 0x1360205350a340531052d14240a230221061d02161913]⟩,⟨2,43547,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6393.length) := [(10601,0,0),(20685,0,1),(21209,0,2),(21268,0,3),(20862,0,4),(21229,0,5),(20335,0,6),(21349,0,7),(20582,0,8),(19064,0,9),(21258,0,10),(19950,0,11),(20884,0,12),(0x263b57,0,52),(10347,1,1),(21602,1,2),(19985,1,3),(20781,1,4),(21248,1,5),(20510,1,6),(20020,1,7),(20651,1,8),(20707,1,9),(20255,1,10),(21485,1,11),(20717,1,12),(10319,2,2),(21253,2,3),(20182,2,4),(20139,2,5),(20791,2,6),(20711,2,7),(19451,2,8),(21123,2,9),(20882,2,10),(21442,2,11),(21742,2,12),(0x67328,2,36),(8609,2,40),(9640,3,3),(20709,3,4),(20874,3,5),(21564,3,6),(20896,3,7),(21400,3,8),(20964,3,9),(20333,3,10),(21275,3,11),(19739,3,12),(0xf3570,3,45),(0x22fb42,3,53),(10250,4,4),(20193,4,5),(21449,4,6),(21044,4,7),(20875,4,8),(21926,4,9),(20854,4,10),(21054,4,11),(20723,4,12),(9922,5,5),(21467,5,6),(21144,5,7),(20218,5,8),(22016,5,9),(20872,5,10),(21184,5,11),(21037,5,12),(10037,6,6),(21015,6,7),(21416,6,8),(19320,6,9),(21175,6,10),(19589,6,11),(20652,6,12),(10987,7,7),(21646,7,8),(19020,7,9),(21460,7,10),(19466,7,11),(19849,7,12),(10863,8,8),(21560,8,9),(21397,8,10),(19829,8,11),(20213,8,12),(10414,9,9),(20025,9,10),(20771,9,11),(21041,9,12),(0x1db8d,9,52),(10491,10,10),(20212,10,11),(19937,10,12),(10742,11,11),(22077,11,12),(10503,12,12),(0x283b6,13,45),(0x1f48c,14,44),(70722,20,45),(0xaaa62,22,35),(2909,22,38),(6865,22,39),(0x48be3,22,45),(44677,22,50),(0x469c0,22,51),(79856,23,45),(0x1627e3,24,35),(0x1fb8f3,24,36),(3257,24,40),(0xae0a2,24,44),(0x2c3af,24,45),(61521,24,52),(0x26e6f,24,53),(58458,26,45),(36241,26,53),(0x19ce6,27,52),(20596,28,43),(68335,29,32),(0x9bca6,29,36),(6371,29,38),(3818,29,43),(0x29b15,29,44),(0xc1bba,29,45),(0x841a2,29,49),(0xa4bdc,29,52),(0x23930,29,53),(0x11a395,32,36),(9770,32,43),(35960,32,53),(0xce22b,34,50),(0xeeccc,35,43),(0x8fba2,35,48),(0x1cb11,35,50),(0xe99da,35,53),(0x164a7d,35,54),(0x94264,36,46),(0x2439fe,36,51),(12227,39,46),(9284,39,47),(76825,39,48),(38708,39,50),(6369,40,46),(1467,40,48),(5131,42,46),(9892,42,50),(29972,42,51),(0x2eed7,43,43),(0xc70be,43,48),(0x6694e,43,50),(3152,43,53),(0x4131d,45,45),(0x236de,45,46),(0xf6992,45,48),(0x45f3e,45,50),(0xce8c5,45,53),(0x7663e,46,53),(57144,47,51),(0x7dae8,47,53),(0x11024d,48,50),(0x112192,50,53),(0x299da,50,54),(0x2a948,51,51),(0x6767e,51,53),(0x274d5,51,54),(0x5ff58,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(555,![17,-16,-16,6,0,-4,18,40,24,-25,23,-36,-27]),(878,![9,-20,20,-40,0,7,14,-4,13,1,-14,17,-24]),(48129,![0,3,0,-4,1,-4,-2,1,2,-1,0,-1,2]),(369,![19,10,-18,-6,-24,-32,31,18,-15,40,5,16,1]),(298,![32,4,25,-3,-14,-2,0,13,-37,-40,4,11,15])]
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
theorem conclusion : AffineWireTree.Solves t6393 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6393

namespace W113Vega13.C00.N6396
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6396
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6396.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x408b1da783377e0,0x120101011001,[.raw 2 0x37ddd7d 8 0x136020135020c04]⟩,⟨2,0x4973e450fe1b18,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13702013102]⟩,⟨2,0x1e586d4c5d04af4,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13702012c02]⟩,⟨2,0x3055b26e1b71a38,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0x1cfccc28b45b138,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0xe68ad84f12ed60,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013302]⟩,⟨2,0xdaa3ffec20bc78,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x1dd2174f993ded0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x13e62d6bd940524,0x100100121100,[.raw 2 0x37df75f 10 0x12b020132012e012c06]⟩,⟨2,0x1da5dac0bee4d0,0x110101021110,[.raw 2 0x35ddf57 14 0x13701340133013101300a012d02]⟩,⟨2,0x173b8a4cdaa2530,0x1021010100110,[.raw 2 0x1f777d7 8 0x135020c04013602]⟩,⟨2,0x18588b1f356e5cc,0x1001010120001,[.raw 2 0x1f777fd 14 0x12d02013701340133013101300a]⟩,⟨2,0xaf9ccc26be85b8,0x1101001010021,[.raw 2 0x177ddfd 12 0x12f02013501330130022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6396.length) := [(0x1146e12d9f69810,0,43),(0x1bb5ba9071ba1bd8,0,45),(0x2078e03ef6e9547c,0,52),(0xd804fd7968d90b4,3,51),(0x77aeca6417ccc60,12,22),(0x11c3eac4b5a1dec2,12,36),(0x201aaf3ac6f059e8,12,47),(0xef38908d3b8364,14,47),(0xe556096bf6d708,14,53),(0x1692c3b7e3b0196,16,36),(0x4f772ba5a178918,18,50),(0x3a591724247eef8,18,52),(0xb6cb2058db7568,19,43),(0x20dcb2567f77d8,22,24),(0x64eeb5515ba658,22,39),(0x305116e91f44ffc,22,43),(0x4272fc2df4a7048,22,45),(0xe99a7463aecdc48,22,51),(0x4c10a839be2e818,22,52),(0x17354c7614368396,24,36),(0xdabe5fa03be5888,24,48),(0x9cf641ca11c7348,25,45),(0x4376bfc95e5f4a0,27,35),(0x6259da014084aa8,29,35),(0x1fcebb5e4971100,29,43),(0x4738a1de26f046c,29,45),(0x6ae5df2409841e0,29,46),(0x778219395f31dac,29,52),(0x5818c01bab2feac,31,52),(0x3443f32e206c1c,33,39),(0x708a5609f8080e0,33,43),(0x5ad44fa72f4775c,34,50),(0x13eaa6155b4190dc,34,55),(0xb5d931048c54456,35,36),(0x8281d58345aa58,35,39),(0x11f4fb161f37f7e4,35,55),(0xec5f845052200bc,36,36),(0x5e8dbd9f9d3953,36,39),(0x9188b2c2e792230,36,43),(0x105c18a41f358999,36,46),(0x323ccd9510b3b7e9,36,49),(0xd951f040cd5ee55,36,50),(0x3177af8093654d22,36,51),(0x113ca9da95fe4b67,36,52),(0x27cf042fcaf0f673,36,53),(0x8b894181d9c54c,39,47),(0x1ed68295281f42,39,48),(0xc0ca62788c720a,39,53),(0x1436faca77b6e4a,39,55),(0x553694ee170a66,40,48),(0x6a3ed4201f4c9c,42,49),(0x621e24588247f6,42,53),(0x8709bee0e28400e,43,43),(0x7e8813840cd98a0,43,47),(0x19b4aaa1cdc4bde,43,48),(0x585b1b1d5e21346,44,46),(0x33702891292ca34,44,53),(0x38f5c5537245880,45,45),(0x16ed1078bf3f92,45,46),(0x2351930ff1cda286,45,48),(0x30f7cf47da58b532,45,51),(0x719a58d20e05394,45,53),(0xec4e3851679ff70,45,54),(0xcdbfc6cec70ec0a,46,51),(0xe3f059a1457818,46,54),(0x69df9912bb9dde0,47,47),(0x4c8c8220ab6bd60,47,50),(0xa0d430913efefd6,47,51),(0x2bef5522767ef1e,47,52),(0xf141157fbda868,47,54),(0x11f7bd3d0d367138,48,50),(0x2aa4d8afc0a0f812,48,52),(0x2cdc1983e8fbb4c,49,53),(0x618fa4005dfa918,50,51),(0x114872b8d7918f0a,51,51),(0x271ac0f2834ae32c,51,52),(0xd162e7dc9445ac8,51,54),(0x1faaed71c2be30ac,51,55),(0x111c4647a0d78970,52,54)]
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
theorem conclusion : AffineWireTree.Solves t6396 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6396

namespace W113Vega13.C00.N6397
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6397
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6397.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x205f6c7a4ffdcfe44028,0x120101011001,[.raw 2 0x37ddd7d 8 0x136020135020c04]⟩,⟨2,0x5da8c4f246fcd80ac06,0x110101021001,[.raw 2 0x35ddf7d 12 0x136020135012e012b020c08]⟩,⟨2,0x494a424fef0c32d7066,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0xc6c5ca6a00c28645bb2,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0x16a1a442b84dfed14294,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x4fa4aaf40b966df9b08,0x110010001121,[.raw 2 0x35f7f5d 12 0x1330201350130012f022408]⟩,⟨2,0xda486623de79615d2b6,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x141699ec45e1b506874,0x1011010200111,[.raw 2 0x1d77fd5 31 0xa350a330f32052f052e0a2d012a021d021a06160215281701370130012b06]⟩,⟨2,0x1b47bb04a68451b42b7a,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0x681b3f81b5cabf268ca,0x1021010100110,[.raw 2 0x1f777d7 8 0x135020c04013602]⟩,⟨2,0x1f3396f05178bc0d3ac,0x100100121100,[.raw 2 0x37df75f 29 0x12b020f371936143519320a30322e052d021d02160414060e060d3c19]⟩,⟨2,0xd2b6e04f06d03387564,0x110101020010,[.raw 2 0x35ddff7 12 0x1340201330130012d020208]⟩,⟨2,0x2bcef492f45414cf1da,0x1011011020011,[.raw 2 0x1d75ff5 29 0xf371936143519320a30322e052d021d02160414060e060d3c19012b02]⟩,⟨2,0x19095fa7ed5a963692a,0x10110101120,[.raw 2 0x3dd775f 12 0x13501330130022408012f02]⟩,⟨2,0x2ca7e05bc4cbe079a3a,0x1101001010021,[.raw 2 0x177ddfd 12 0x12f02013501330130022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6397.length) := [(0x355d295e6fe7fd74aa58,0,24),(0x280cbd6111b9b07fd73d6,0,45),(0x2608d78cb6dafb6d3784c,0,55),(0x53ef441d9854172ec68,2,39),(0x1f3fca12cbb7f18ba0,3,24),(0x213cb571efe25f90621a,3,43),(0x12ed991907efe5bf98f4,3,45),(0x836e5dc98438d41b936a,3,50),(0x276344a00196a6704b8c,12,22),(0x20d62074c354620af270,12,31),(0x87781d5ab026c7e24454,12,33),(0x274eeb44efe9d2d017fc,14,36),(0x20549bcabe059fa385c,14,47),(0x70303556e7ceb69deec,14,51),(0xe8503c4bfd72e86f134,14,55),(0xf4916887a7d710ec4cc,15,51),(0xd5b8b7af59c2d399e04,16,47),(0x12a5f2b392ec2b55513c,16,48),(0x1dd7f07aa9f5c977fe24,18,43),(0x2d1075a0603690a8837c,18,47),(0x54196a33169762e417c0,18,50),(0x10f8f3618af4f80cf3c4,18,52),(0x303723b2a559fa027600,18,53),(0x139691ad7e4149ed8ebe,20,50),(0x40c18a7208046e06a0a,22,39),(0x1c9cc2a89068a974a4a2,22,43),(0x7d2776638870441566,22,45),(0x12104f5c6bafd0ef3f6c,22,47),(0x1d8f53bf784f7b866ffc,22,52),(0x2a1de2eb43ebb9e2bf40,22,53),(0x36298945175d66b9289c,22,55),(0xaad65013b213b06b172c,24,36),(0x22c9e95f9dfd57cf33c0,24,43),(0x1aa1465862482ce4b7be,24,46),(0x1e63741aca6969e106d8,24,48),(0x1b2732defaddfe48a56e,24,55),(0x179555badfaf903f95d0,26,43),(0xc132ef24b82d3b76a6,26,51),(0x3124ac3fb8c4635eab38,27,53),(0xee05e8ac83296ff2292,27,55),(0x13326ff7ae8ff99b945e,28,43),(0x17509b0b7e884f847434,29,32),(0x15325b9c5629cba83a74,29,35),(0x23899aff4b0525cf1b8,29,46),(0x29e3c24d7de8b5d352dc,29,47),(0x1c5fe039040874118dc8,29,48),(0xc6c102964eca3ae050,29,50),(0x2a6041bb3b2056a85e74,29,52),(0x6107bf8d07365f94abe,29,55),(0xd2a00040f43efec5b8,31,43),(0x476c9674863e0d5aa790,31,52),(0x810d1976955c1219f790,32,36),(0x950ac44a4ebc7066ccc0,33,36),(0x5c05c610e628bc359e,33,39),(0x34e4da852d3fcffa2ec6,33,43),(0x246213684bba1f0740fa,33,45),(0x26c6bbaa6a6538adb2d0,33,51),(0x2d838cbfb154a7559b28,33,55),(0x180979a26e54ae5a0ba,36,39),(0xfb3eaa187a859e8e256,36,46),(0x163534d992ec30e54260a,36,53),(0x23e4f3524af766054aa,39,43),(0x1f64bfc0501fd23bb7a,39,47),(0x1e6c8dfa859624ce53,39,48),(0x1b1107b015b19a382f3,39,50),(0x147e4ebe4c5c1461bc1,40,47),(0x4bf2f39239d302107a9,40,48),(0x30a4a59d9669e16d4706,43,43),(0x486ef7df84f16c8a509a,43,48),(0xbea696b081298ed14963,45,48),(0x480f197756f84d028c60,47,47),(0x22b11035079a213663e4,47,51),(0xd526189c198f4c3b7789,48,52),(0x26a23f17431be4da8ac4,50,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x263a4d66546e93822c,![16,3,-38,38,38,-24,-40,9,0,10,9,-18,-9]),(0x3883a86136d06453878,![2,3,1,-1,0,1,-4,1,0,-3,-3,0,4])]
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
theorem conclusion : AffineWireTree.Solves t6397 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6397

namespace W113Vega13.C00.N6398
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6398
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6398.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x28c239a0c183d061815fda50f49d4ef9f72081426,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x29a335055db3a2ad7186aa315294bb8e2ec200c2c,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013302]⟩,⟨2,0x1fb344cfbec24fbe4d29abc7858d911896e0ff732,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0x297ab0debd225777f8fbe16be918bbe625edba546,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x136084d8e701e5f3a4b39144be41f5c08651b3eac,0x110010001121,[.raw 2 0x35f7f5d 31 0x133023736193405323c30052f32240a2304210c1d0619021602150413501b]⟩,⟨2,0x47cb2ad24123128aa5836d48757dd8d2ff0a246f6,0x1001010101120,[.raw 2 0x1f7775f 12 0x13601330130060134020004]⟩,⟨2,0xfd38f51e9bac52a8d09e18cd986c5f19a70f8dce,0x1001010100120,[.raw 2 0x1f777df 12 0x13602013401330130020008]⟩,⟨2,0x555fb32882fb329ae1f19b2e3e935b88d3d9b2f7a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x52841febf5e46f63a24bb254addf4bc5c0cbe916,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2f465c59b1de45adf3604f4bcd322ae708ae26c8,0x1001101110020,[.raw 2 0x1f5d5ff 31 0x3736193405323c30052f32240a2304210c1d0619021602150413501b013302]⟩,⟨2,0x1e2be366baa7e2bc37083f3867ea765a6a6c6a02c,0x1001010120001,[.raw 2 0x1f777fd 21 0x12d0205360a340a330a30042102200218020e0f11]⟩,⟨2,0x7d0e87f17441983535a848ff7e057c2309b68480,0x1001010121001,[.raw 2 0x1f7777d 12 0x1330130012d060134020204]⟩,⟨2,0x10d79016b8900cd2bd3b8027e4bf77b1e5deea4ae,0x110101010021,[.raw 2 0x35dddfd 12 0x13402000401360133013006]⟩,⟨2,0x34fa0d3a256a9d29aae2ff9f618642345ea20f696,0x110101011021,[.raw 2 0x35ddd7d 12 0x13401330130020008013602]⟩,⟨2,0x804910bb219774ac53e11134eafad0b5e98c7996,0x1101001010021,[.raw 2 0x177ddfd 12 0x12f02013501330130022408]⟩,⟨2,0x12e13f9ed56e4c8d6a5141f3bdeda5ab49abb9f0,0x10110101120,[.raw 2 0x3dd775f 12 0x13501330130022408012f02]⟩,⟨2,0x744f7fe992fb1ff276006b767b546d70623a3a1e,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6398.length) := [(0x35c5710f1c7b290c53e806751fc284b7cd375ad2,0,38),(0x18613773cebfd632e97f62216e06760f96d83874,0,40),(0x49da45ecfa000174c7929299c5dd27b15e44441f08,0,45),(0x97f57d5226d2aab90d35d17ae543d7a57c28ef238a,0,52),(0x1cd2621969168549025fd2af16260b5c84a97bf34,2,39),(0x1aafca9cf25ebcb86b68f449a308e516fca274698,3,50),(0x6422eed5c941bac68d6986bf2307e15319ba8a000,12,33),(0xd3bedc78d16513ac2682dcb8949d31b261dfa734,14,44),(0x23fe7429f80ad775885740811036830b9068126cc,14,46),(0x69cda93d6e6ee1b2de18b64af9866d9fd7cf25dc,14,54),(0x5df3f619bc45150b8979f47fb9610d9503b71a1bc,16,51),(0x3cb1777b4c298f7c5199b3a53badff700f240287c,18,45),(0x7ffdcb2089a1f7be4115b24b9e64264877ab4b670,18,50),(0x567e53b1108aee708396ceafbcabc736e8bfba5d8,18,51),(0x27051d78266dca8b66f6ada85aa9a475996b6617a,18,53),(0x784c981834fffc7e001d6f3d900991ccbe32cd0,21,51),(0x1265578c7e30a7a11a6ef95a0ad99df36313ddb0,22,38),(0x1231ceb00accc5d04d0272d1debd4d96fceffa88,22,40),(0x238663bbd5044387e3db8d9f9cbe92f9239f88ad6,22,43),(0xa135d9c7cb3fcf6e23ff05fbbc26e7411fbd6e13a,22,45),(0x1dec92e1f90e6376385c1564cc5e103f02db6bde8,22,52),(0x15a224b1ac98d53b7d48d043f0e0fe8da2e27e3dc,23,51),(0x3a87623146bbf854ea7113d19759ba215b8ed4b2cc,24,35),(0x3687f1f7a0a9fbd60b662a55be7723ddaa256985b8,24,36),(0x5d136d3c20edf2daa150b0a11949d0333eedd6fc,24,40),(0x7cbb9996047fc75088caba2d4d6440650c0e9ffdc,24,44),(0x6dce972181312451508a2d187ac35f11c7f47b306,24,45),(0x124177c13d3d390bd964c8fd6cb0b60fd574c378,24,47),(0x53b1859117afb6d2e19e2269cba725411b369661a,24,52),(0x7820a3862ddeab43d94a46a0b7813dcf12e43af6,25,50),(0x2cd1f33ac9a58b12cb1d2ad734a781e48050727e,27,45),(0x3d2b935a70da73d0ea0da757d5f09eabde690a66,29,38),(0x4b6fda94b3613d649fd562677911b8e588dd99ba,29,40),(0x494917ba0e50df830f8b377594b57d90f064779a0,29,43),(0x58dd78d4919c86e93362af69ab6e2cfebff152edc,29,45),(0x780f328df90ef40cc7825c59b15992b355c94da6,29,47),(0xd3eef4bddcaeb36147eb7ace4507d42a08e794304,29,49),(0xac6d3c91a81d94cf37496e3a97a363f30d59fd0b4,29,52),(0x261239314f154d66f3b64295db752b8e3418f0606,29,54),(0x640480e2d25b42b7531b45c34b7f08042c151a120,31,45),(0x3111bd47afaebc60d076b6059e12580b6e9da506a,31,50),(0x3d66fb071aa6f0b4a307cd634913437fa27e2ad7c,31,51),(0xd67de56d1cb19051ca9bf07e07c8716aaf9942384,32,36),(0x2a31678c22b0076b4169b8b7acba53a4e0aa52e96,32,54),(0x10b87cccacad2e67f7eb6da1dbbbd855fe0f6efb18,33,36),(0x2ce85d432a04ca9323ec71650c2fec62d5202ebc,33,39),(0x2292adf67b487966a52e5ca83a43802c151ad052,33,40),(0x2176bbc251d7f5f5a406e08c26d1d0fd9222a952e,35,43),(0x561051b0e448178560ad40848832b836063d251ba,35,50),(0xf5d023463c9a2f77957bbacaf18265aad964adfa,36,50),(0xc5381051571836cc6302d3f4296a38ef3663f1144,36,51),(0x20be0d5953dce4bdb822a51ea9164c15d4ef435c32,36,53),(0xed2802ed1bc7532674d2a94d9c6141ba1abc999a,39,50),(0x20a6d25e743bb9d3c970bb2e63cbf37e5aec08a06,40,48),(0x806cd3906e5fcdbbe5396ce8752c14ad5538dbb1,42,51),(0x27b85cfa8532f52122d6fc8196eef49ad7aea190f,43,43),(0xdb441e17b64cf109534c086078294cc7cb397584e,43,47),(0x2246553efda2101ffb9fb7cea377aa345a787ff62e,43,48),(0xcde957cc395e129ee27ee2e0467f4e21da2b42714,43,50),(0x4da4c26bf8e7bf4dabaa92d0ba06a0dac77109d89,45,54),(0xbc69c6988cc2abe1e2b79e506f3c2f2f5fb3f5f6,47,50),(0xe96c06a9bac252cc9e36ae318910e19eb648e68a,47,52),(0x1529e23e452d6808a706a925df54cf0566d26dffa0,50,51),(0x1442179174d60baca0d3a5f5a5cbfa1d546de7619,50,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x49153e471b5336ce1098adbc2209c09571cf384,![8,-14,21,-40,-5,-4,18,4,9,-18,-5,11,-13]),(0x1ecc85f4400d760b04e48b0b0a0f90d511a799c,![4,3,7,-32,-39,9,0,30,-25,40,24,-27,23]),(0x97dc25064ed44e8b015a900a4b36f88459558774,![4,2,-2,-2,2,-2,1,-2,-4,3,-3,4,2]),(0xfa381ebc32cb09e57a7947cf0c93599ca21d04,![12,-3,19,-26,-24,-1,30,24,19,-9,15,-40,-15]),(0x10b79ea708dbad9d1c149251f7a8768be8e2a39c,![15,-1,-15,-1,25,-40,15,2,17,-5,5,7,2]),(0x53798e034098f249878325deff5364f1d1c6a54,![6,2,10,-14,-3,26,-1,-40,-18,-5,-2,35,2]),(0x804f3dd584b6e72496fedf44005aad14be1c5d4,![15,-3,-24,32,28,-12,-17,-14,-9,-5,10,6,40]),(0x3c95bb37615e14d673f1a41df208af166086f39d8,![4,1,-2,-4,0,-3,2,1,-1,0,0,1,0]),(0x8d9b99e9a36e8947281105832dc372670b71364,![5,8,15,-6,-29,19,-18,23,-40,25,2,-18,35]),(0x53dba15474f94b727547c1607db444461f87d1dc4,![4,0,3,3,-2,-1,-3,3,-2,-4,1,2,-3])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 187
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t6398 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6398

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve6398 : AffineWireTree.Solves t6398 goal := N6398.conclusion
theorem solve6397 : AffineWireTree.Solves t6397 goal := N6397.conclusion
theorem solve6396 : AffineWireTree.Solves t6396 goal := N6396.conclusion
theorem solve6395 : AffineWireTree.Solves t6395 goal := AffineWireTree.combine t6395 l6395 goal solve6396 solve6397
theorem solve6394 : AffineWireTree.Solves t6394 goal := AffineWireTree.combine t6394 l6394 goal solve6395 solve6398
theorem solve6393 : AffineWireTree.Solves t6393 goal := N6393.conclusion
theorem solve6392 : AffineWireTree.Solves t6392 goal := N6392.conclusion
theorem solve6391 : AffineWireTree.Solves t6391 goal := N6391.conclusion
theorem solve6390 : AffineWireTree.Solves t6390 goal := N6390.conclusion
theorem solve6389 : AffineWireTree.Solves t6389 goal := AffineWireTree.combine t6389 l6389 goal solve6390 solve6391
theorem solve6388 : AffineWireTree.Solves t6388 goal := AffineWireTree.combine t6388 l6388 goal solve6389 solve6392
theorem solve6387 : AffineWireTree.Solves t6387 goal := N6387.conclusion
theorem solve6386 : AffineWireTree.Solves t6386 goal := AffineWireTree.combine t6386 l6386 goal solve6387 solve6388
theorem solve6385 : AffineWireTree.Solves t6385 goal := N6385.conclusion
theorem solve6384 : AffineWireTree.Solves t6384 goal := AffineWireTree.combine t6384 l6384 goal solve6385 solve6386
theorem solve6383 : AffineWireTree.Solves t6383 goal := AffineWireTree.combine t6383 l6383 goal solve6384 solve6393
theorem solve6382 : AffineWireTree.Solves t6382 goal := AffineWireTree.combine t6382 l6382 goal solve6383 solve6394
theorem solve6381 : AffineWireTree.Solves t6381 goal := N6381.conclusion
theorem solve6380 : AffineWireTree.Solves t6380 goal := N6380.conclusion
theorem solve6379 : AffineWireTree.Solves t6379 goal := N6379.conclusion
theorem solve6378 : AffineWireTree.Solves t6378 goal := AffineWireTree.combine t6378 l6378 goal solve6379 solve6380
theorem solve6377 : AffineWireTree.Solves t6377 goal := AffineWireTree.combine t6377 l6377 goal solve6378 solve6381
theorem solve6376 : AffineWireTree.Solves t6376 goal := N6376.conclusion
theorem solve6375 : AffineWireTree.Solves t6375 goal := N6375.conclusion
theorem solve6374 : AffineWireTree.Solves t6374 goal := AffineWireTree.combine t6374 l6374 goal solve6375 solve6376
theorem solve6373 : AffineWireTree.Solves t6373 goal := N6373.conclusion
theorem solve6372 : AffineWireTree.Solves t6372 goal := AffineWireTree.combine t6372 l6372 goal solve6373 solve6374
theorem solve6371 : AffineWireTree.Solves t6371 goal := AffineWireTree.combine t6371 l6371 goal solve6372 solve6377
theorem solve6370 : AffineWireTree.Solves t6370 goal := N6370.conclusion
theorem solve6369 : AffineWireTree.Solves t6369 goal := N6369.conclusion
theorem solve6368 : AffineWireTree.Solves t6368 goal := N6368.conclusion
theorem solve6367 : AffineWireTree.Solves t6367 goal := AffineWireTree.combine t6367 l6367 goal solve6368 solve6369
theorem solve6366 : AffineWireTree.Solves t6366 goal := AffineWireTree.combine t6366 l6366 goal solve6367 solve6370
theorem solve6365 : AffineWireTree.Solves t6365 goal := N6365.conclusion
theorem solve6364 : AffineWireTree.Solves t6364 goal := N6364.conclusion
theorem solve6363 : AffineWireTree.Solves t6363 goal := AffineWireTree.combine t6363 l6363 goal solve6364 solve6365
theorem solve6362 : AffineWireTree.Solves t6362 goal := AffineWireTree.combine t6362 l6362 goal solve6363 solve6366
theorem solve6361 : AffineWireTree.Solves t6361 goal := N6361.conclusion
theorem solve6360 : AffineWireTree.Solves t6360 goal := N6360.conclusion
theorem solve6359 : AffineWireTree.Solves t6359 goal := N6359.conclusion
theorem solve6358 : AffineWireTree.Solves t6358 goal := AffineWireTree.combine t6358 l6358 goal solve6359 solve6360
theorem solve6357 : AffineWireTree.Solves t6357 goal := AffineWireTree.combine t6357 l6357 goal solve6358 solve6361
theorem solve6356 : AffineWireTree.Solves t6356 goal := AffineWireTree.combine t6356 l6356 goal solve6357 solve6362
theorem solve6355 : AffineWireTree.Solves t6355 goal := N6355.conclusion
theorem solve6354 : AffineWireTree.Solves t6354 goal := N6354.conclusion
theorem solve6353 : AffineWireTree.Solves t6353 goal := N6353.conclusion
theorem solve6352 : AffineWireTree.Solves t6352 goal := AffineWireTree.combine t6352 l6352 goal solve6353 solve6354
theorem solve6351 : AffineWireTree.Solves t6351 goal := AffineWireTree.combine t6351 l6351 goal solve6352 solve6355
theorem solve6350 : AffineWireTree.Solves t6350 goal := AffineWireTree.combine t6350 l6350 goal solve6351 solve6356
theorem solve6349 : AffineWireTree.Solves t6349 goal := AffineWireTree.combine t6349 l6349 goal solve6350 solve6371
theorem solve6348 : AffineWireTree.Solves t6348 goal := N6348.conclusion
theorem solve6347 : AffineWireTree.Solves t6347 goal := AffineWireTree.combine t6347 l6347 goal solve6348 solve6349
theorem solve6346 : AffineWireTree.Solves t6346 goal := N6346.conclusion
theorem solve6345 : AffineWireTree.Solves t6345 goal := N6345.conclusion
theorem solve6344 : AffineWireTree.Solves t6344 goal := AffineWireTree.combine t6344 l6344 goal solve6345 solve6346
theorem solve6343 : AffineWireTree.Solves t6343 goal := N6343.conclusion
theorem solve6342 : AffineWireTree.Solves t6342 goal := N6342.conclusion
theorem solve6341 : AffineWireTree.Solves t6341 goal := N6341.conclusion
theorem solve6340 : AffineWireTree.Solves t6340 goal := N6340.conclusion
theorem solve6339 : AffineWireTree.Solves t6339 goal := AffineWireTree.combine t6339 l6339 goal solve6340 solve6341
theorem solve6338 : AffineWireTree.Solves t6338 goal := AffineWireTree.combine t6338 l6338 goal solve6339 solve6342
theorem solve6337 : AffineWireTree.Solves t6337 goal := AffineWireTree.combine t6337 l6337 goal solve6338 solve6343
theorem solve6336 : AffineWireTree.Solves t6336 goal := N6336.conclusion
theorem solve6335 : AffineWireTree.Solves t6335 goal := N6335.conclusion
theorem solve6334 : AffineWireTree.Solves t6334 goal := N6334.conclusion
theorem solve6333 : AffineWireTree.Solves t6333 goal := AffineWireTree.combine t6333 l6333 goal solve6334 solve6335
theorem solve6332 : AffineWireTree.Solves t6332 goal := AffineWireTree.combine t6332 l6332 goal solve6333 solve6336
theorem solve6331 : AffineWireTree.Solves t6331 goal := AffineWireTree.combine t6331 l6331 goal solve6332 solve6337
theorem solve6330 : AffineWireTree.Solves t6330 goal := N6330.conclusion
theorem solve6329 : AffineWireTree.Solves t6329 goal := N6329.conclusion
theorem solve6328 : AffineWireTree.Solves t6328 goal := AffineWireTree.combine t6328 l6328 goal solve6329 solve6330
theorem solve6327 : AffineWireTree.Solves t6327 goal := AffineWireTree.combine t6327 l6327 goal solve6328 solve6331
theorem solve6326 : AffineWireTree.Solves t6326 goal := AffineWireTree.combine t6326 l6326 goal solve6327 solve6344
theorem solve6325 : AffineWireTree.Solves t6325 goal := N6325.conclusion
theorem solve6324 : AffineWireTree.Solves t6324 goal := N6324.conclusion
theorem solve6323 : AffineWireTree.Solves t6323 goal := AffineWireTree.combine t6323 l6323 goal solve6324 solve6325
theorem solve6322 : AffineWireTree.Solves t6322 goal := N6322.conclusion
theorem solve6321 : AffineWireTree.Solves t6321 goal := AffineWireTree.combine t6321 l6321 goal solve6322 solve6323
theorem solve6320 : AffineWireTree.Solves t6320 goal := N6320.conclusion
theorem solve6319 : AffineWireTree.Solves t6319 goal := N6319.conclusion
theorem solve6318 : AffineWireTree.Solves t6318 goal := N6318.conclusion
theorem solve6317 : AffineWireTree.Solves t6317 goal := AffineWireTree.combine t6317 l6317 goal solve6318 solve6319
theorem solve6316 : AffineWireTree.Solves t6316 goal := AffineWireTree.combine t6316 l6316 goal solve6317 solve6320
theorem solve6315 : AffineWireTree.Solves t6315 goal := AffineWireTree.combine t6315 l6315 goal solve6316 solve6321
theorem solve6314 : AffineWireTree.Solves t6314 goal := AffineWireTree.combine t6314 l6314 goal solve6315 solve6326
theorem solve6313 : AffineWireTree.Solves t6313 goal := N6313.conclusion
theorem solve6312 : AffineWireTree.Solves t6312 goal := N6312.conclusion
theorem solve6311 : AffineWireTree.Solves t6311 goal := AffineWireTree.combine t6311 l6311 goal solve6312 solve6313
theorem solve6310 : AffineWireTree.Solves t6310 goal := N6310.conclusion
theorem solve6309 : AffineWireTree.Solves t6309 goal := AffineWireTree.combine t6309 l6309 goal solve6310 solve6311
theorem solve6308 : AffineWireTree.Solves t6308 goal := N6308.conclusion
theorem solve6307 : AffineWireTree.Solves t6307 goal := AffineWireTree.combine t6307 l6307 goal solve6308 solve6309
theorem solve6306 : AffineWireTree.Solves t6306 goal := N6306.conclusion
theorem solve6305 : AffineWireTree.Solves t6305 goal := N6305.conclusion
theorem solve6304 : AffineWireTree.Solves t6304 goal := AffineWireTree.combine t6304 l6304 goal solve6305 solve6306
theorem solve6303 : AffineWireTree.Solves t6303 goal := N6303.conclusion
theorem solve6302 : AffineWireTree.Solves t6302 goal := N6302.conclusion
theorem solve6301 : AffineWireTree.Solves t6301 goal := AffineWireTree.combine t6301 l6301 goal solve6302 solve6303
theorem solve6300 : AffineWireTree.Solves t6300 goal := AffineWireTree.combine t6300 l6300 goal solve6301 solve6304
theorem solve6299 : AffineWireTree.Solves t6299 goal := AffineWireTree.combine t6299 l6299 goal solve6300 solve6307
theorem solve6298 : AffineWireTree.Solves t6298 goal := N6298.conclusion
theorem solve6297 : AffineWireTree.Solves t6297 goal := N6297.conclusion
theorem solve6296 : AffineWireTree.Solves t6296 goal := N6296.conclusion
theorem solve6295 : AffineWireTree.Solves t6295 goal := AffineWireTree.combine t6295 l6295 goal solve6296 solve6297
theorem solve6294 : AffineWireTree.Solves t6294 goal := AffineWireTree.combine t6294 l6294 goal solve6295 solve6298
theorem solve6293 : AffineWireTree.Solves t6293 goal := N6293.conclusion
theorem solve6292 : AffineWireTree.Solves t6292 goal := N6292.conclusion
theorem solve6291 : AffineWireTree.Solves t6291 goal := AffineWireTree.combine t6291 l6291 goal solve6292 solve6293
theorem solve6290 : AffineWireTree.Solves t6290 goal := AffineWireTree.combine t6290 l6290 goal solve6291 solve6294
theorem solve6289 : AffineWireTree.Solves t6289 goal := N6289.conclusion
theorem solve6288 : AffineWireTree.Solves t6288 goal := N6288.conclusion
theorem solve6287 : AffineWireTree.Solves t6287 goal := AffineWireTree.combine t6287 l6287 goal solve6288 solve6289
theorem solve6286 : AffineWireTree.Solves t6286 goal := N6286.conclusion
theorem solve6285 : AffineWireTree.Solves t6285 goal := AffineWireTree.combine t6285 l6285 goal solve6286 solve6287
theorem solve6284 : AffineWireTree.Solves t6284 goal := N6284.conclusion
theorem solve6283 : AffineWireTree.Solves t6283 goal := N6283.conclusion
theorem solve6282 : AffineWireTree.Solves t6282 goal := N6282.conclusion
theorem solve6281 : AffineWireTree.Solves t6281 goal := AffineWireTree.combine t6281 l6281 goal solve6282 solve6283
theorem solve6280 : AffineWireTree.Solves t6280 goal := AffineWireTree.combine t6280 l6280 goal solve6281 solve6284
theorem solve6279 : AffineWireTree.Solves t6279 goal := AffineWireTree.combine t6279 l6279 goal solve6280 solve6285
theorem solve6278 : AffineWireTree.Solves t6278 goal := AffineWireTree.combine t6278 l6278 goal solve6279 solve6290
theorem solve6277 : AffineWireTree.Solves t6277 goal := AffineWireTree.combine t6277 l6277 goal solve6278 solve6299
theorem solve6276 : AffineWireTree.Solves t6276 goal := AffineWireTree.combine t6276 l6276 goal solve6277 solve6314
theorem solve6275 : AffineWireTree.Solves t6275 goal := AffineWireTree.combine t6275 l6275 goal solve6276 solve6347
theorem solve6274 : AffineWireTree.Solves t6274 goal := AffineWireTree.combine t6274 l6274 goal solve6275 solve6382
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
    have v6271 : Valid t6271 x := by
      refine push_valid 38 t5987 ⟨negLinear l5987, true⟩ x v5987 ?_
      change 0 < evalLinear (negLinear l5987) x
      rw [evalLinear_neg, e5987]
      exact neg_pos.mpr (hneg 3207 (by decide))
    have e6271 : evalLinear l6271 x = signedMass w 3271 := eval_mask w 3271 l6271 (by decide +kernel)
    have v6272 : Valid t6272 x := by
      refine push_valid 38 t6271 ⟨l6271, false⟩ x v6271 ?_
      change 0 ≤ evalLinear l6271 x
      rw [e6271]
      exact hpos 3271 (by decide)
    have e6272 : evalLinear l6272 x = signedMass w 5436 := eval_mask w 5436 l6272 (by decide +kernel)
    have v6273 : Valid t6273 x := by
      refine push_valid 38 t6272 ⟨l6272, false⟩ x v6272 ?_
      change 0 ≤ evalLinear l6272 x
      rw [e6272]
      exact hpos 5436 (by decide)
    have e6273 : evalLinear l6273 x = signedMass w 3215 := eval_mask w 3215 l6273 (by decide +kernel)
    have v6274 : Valid t6274 x := by
      refine push_valid 38 t6273 ⟨l6273, false⟩ x v6273 ?_
      change 0 ≤ evalLinear l6273 x
      rw [e6273]
      exact hpos 3215 (by decide)
    exact solve6274 x (fun j => hw.nonneg _) (weights_mass w hw) v6274
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := W113Vega13.PhysicalCase.solution
