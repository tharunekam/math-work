import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
def t7441 := AffineClosure.negative t5985 l5985
def l7441 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,1]
def t7442 := AffineClosure.positive t7441 l7441
def l7442 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t7443 := AffineClosure.positive t7442 l7442
def l7443 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t7773 := AffineClosure.negative t7443 l7443
def l7773 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t7774 := AffineClosure.positive t7773 l7773
def l7774 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t7830 := AffineClosure.negative t7774 l7774
def l7830 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,1,-1,-1]
def t7831 := AffineClosure.positive t7830 l7830
def l7831 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,1,-1,1,-1,-1]
def t7832 := AffineClosure.positive t7831 l7831
def l7832 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t7833 := AffineClosure.positive t7832 l7832
def l7833 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,-1]
def t7834 := AffineClosure.positive t7833 l7833
def t7835 := AffineClosure.negative t7833 l7833
def l7835 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t7836 := AffineClosure.positive t7835 l7835
def t7837 := AffineClosure.negative t7835 l7835
def t7838 := AffineClosure.negative t7832 l7832
def l7838 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t7839 := AffineClosure.positive t7838 l7838
def l7839 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t7840 := AffineClosure.positive t7839 l7839
def t7841 := AffineClosure.negative t7839 l7839
def l7841 : Linear 13 := ![1,-1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t7842 := AffineClosure.positive t7841 l7841
def l7842 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t7843 := AffineClosure.positive t7842 l7842
def l7843 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,1]
def t7844 := AffineClosure.positive t7843 l7843
def l7844 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t7845 := AffineClosure.positive t7844 l7844
def t7846 := AffineClosure.negative t7844 l7844
def t7847 := AffineClosure.negative t7843 l7843
def t7848 := AffineClosure.negative t7842 l7842
def l7848 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,1]
def t7849 := AffineClosure.positive t7848 l7848
def t7850 := AffineClosure.negative t7848 l7848
def l7850 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t7851 := AffineClosure.positive t7850 l7850
def t7852 := AffineClosure.negative t7850 l7850
def t7853 := AffineClosure.negative t7841 l7841
def l7853 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,1]
def t7854 := AffineClosure.positive t7853 l7853
def l7854 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t7855 := AffineClosure.positive t7854 l7854
def t7856 := AffineClosure.negative t7854 l7854
def l7856 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,-1]
def t7857 := AffineClosure.positive t7856 l7856
def l7857 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t7858 := AffineClosure.positive t7857 l7857
def t7859 := AffineClosure.negative t7857 l7857
def t7860 := AffineClosure.negative t7856 l7856
def l7860 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,-1]
def t7861 := AffineClosure.positive t7860 l7860
def l7861 : Linear 13 := ![-1,-1,-1,1,1,1,1,1,-1,1,-1,-1,1]
def t7862 := AffineClosure.positive t7861 l7861
def l7862 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,1]
def t7863 := AffineClosure.positive t7862 l7862
def l7863 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t7864 := AffineClosure.positive t7863 l7863
def t7865 := AffineClosure.negative t7863 l7863
def t7866 := AffineClosure.negative t7862 l7862
def t7867 := AffineClosure.negative t7861 l7861
def t7868 := AffineClosure.negative t7860 l7860
def l7868 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t7869 := AffineClosure.positive t7868 l7868
def t7870 := AffineClosure.negative t7868 l7868
def t7871 := AffineClosure.negative t7853 l7853
def l7871 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,1,-1,1]
def t7872 := AffineClosure.positive t7871 l7871
def l7872 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t7873 := AffineClosure.positive t7872 l7872
def l7873 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t7874 := AffineClosure.positive t7873 l7873
def t7875 := AffineClosure.negative t7873 l7873
def t7876 := AffineClosure.negative t7872 l7872
def l7876 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t7877 := AffineClosure.positive t7876 l7876
def t7878 := AffineClosure.negative t7876 l7876
def t7879 := AffineClosure.negative t7871 l7871
def t7880 := AffineClosure.negative t7838 l7838
def t7881 := AffineClosure.negative t7831 l7831
def l7881 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t7882 := AffineClosure.positive t7881 l7881
def l7882 : Linear 13 := ![1,-1,-1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t7883 := AffineClosure.positive t7882 l7882
def l7883 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,-1]
def t7884 := AffineClosure.positive t7883 l7883
def t7885 := AffineClosure.negative t7883 l7883
def t7886 := AffineClosure.negative t7882 l7882
def l7886 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t7887 := AffineClosure.positive t7886 l7886
def l7887 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t7888 := AffineClosure.positive t7887 l7887
def t7889 := AffineClosure.negative t7887 l7887
def t7890 := AffineClosure.negative t7886 l7886
def t7891 := AffineClosure.negative t7881 l7881
def l7891 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,1]
def t7892 := AffineClosure.positive t7891 l7891
def l7892 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t7893 := AffineClosure.positive t7892 l7892
def l7893 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t7894 := AffineClosure.positive t7893 l7893
def l7894 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t7895 := AffineClosure.positive t7894 l7894
def t7896 := AffineClosure.negative t7894 l7894
def t7897 := AffineClosure.negative t7893 l7893
def l7897 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t7898 := AffineClosure.positive t7897 l7897
def l7898 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t7899 := AffineClosure.positive t7898 l7898
def t7900 := AffineClosure.negative t7898 l7898
def t7901 := AffineClosure.negative t7897 l7897
def t7902 := AffineClosure.negative t7892 l7892
def l7902 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t7903 := AffineClosure.positive t7902 l7902
def t7904 := AffineClosure.negative t7902 l7902
def t7905 := AffineClosure.negative t7891 l7891
def l7905 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t7906 := AffineClosure.positive t7905 l7905
def l7906 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t7907 := AffineClosure.positive t7906 l7906
def t7908 := AffineClosure.negative t7906 l7906
def t7909 := AffineClosure.negative t7905 l7905
def l7909 : Linear 13 := ![-1,-1,-1,1,1,1,1,1,-1,1,-1,-1,1]
def t7910 := AffineClosure.positive t7909 l7909
def t7911 := AffineClosure.negative t7909 l7909
end W113Vega13.C00

namespace W113Vega13.C00.N7834
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7834
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7834.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2da2fc9adbbc850cf384,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x234414c140062d17ec14,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x2fd17af1173bc553a18a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1ac8d106ba725a677158,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x4acff2a0885fb7be6232,0x110121001110,[.raw 2 0x35ddf57 8 0x132020604012d02]⟩,⟨2,0x40afeb1ba1fb763f7f22,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x2a73de1ded4a0a25601c,0x1011011200011,[.raw 2 0x1d75ff5 34 0x1af374b33643101962f01962e022903280a271e1d01961946151e1403a919012b02]⟩,⟨2,0x238bd216b3e00cc6b5d2,0x110010000112,[.raw 2 0x35f7fd7 21 0x1300205350f310a24021d02170214021202111411]⟩,⟨2,0x544003d3017addf4a46,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x27c1b8f4278e53e5e1a2,0x1120101010001,[.raw 2 0x17dddfd 6 0x12f02013402]⟩,⟨2,0x34dfe0e23696df2d162e,0x10010001112,[.raw 2 0x3df7f57 27 0x13702142f232d052b012a0620021d061b02190c13101208115f17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7834.length) := [(0x17bd6c9fcef31ba51d92,6,39),(0x637489490a4841b7747c,12,19),(0x5631b214d3f2406b8780,13,54),(0x169e42b6536a614dd664,14,17),(0x12689da14d4e696c2604,14,24),(0x255ec0a80a4e973c00a,14,39),(0x72b8a6dee39153bede84,14,43),(0x278999ddfa9354968c86,14,51),(0x825fc4610f05184f4082,14,54),(0x55417ca61f2f7215eb52,16,43),(0x70baebe78926b81f0ede,16,47),(0x67913ab908239b4a47ce,16,54),(0x8d43c28da59f1cbadb0,17,29),(0x2b15ebc95ea036e103e,17,39),(0x1a376c4898419c56fdca,17,43),(0x2f283c7caa57253c4696,17,48),(0x1bd380bb1b42de72ffe4,18,29),(0x172695bea2747b578d24,19,29),(0x8ab9664f0770c08791a,19,53),(0x25b5ac8191336447ec94,20,25),(0xc395055580256d352278,20,36),(0x79e2d84a60293689e402,20,43),(0x28a87f97f75c52c21800,21,25),(0x769ca3fdce4711112c,21,39),(0xba9152c2c94fad72920,21,55),(0x36158554525c8252a9e4,22,36),(0x278999ddfa9354968c86,22,53),(0xcb377ad6c0f9ee4bc9f6,22,55),(0x195925f77c36f6f501c0,23,49),(0x17a6908a90b8da0e4348,24,24),(0xa40ab4098c65dfec78c,24,25),(0x382a662fb4dc71abe78,24,38),(0x6536acf5fa794029af2,24,40),(0x2e82ced45d0dde73902c,24,44),(0x1e768b5b49fdeaadf374,24,45),(0x67ec2cfb86224652d6c0,24,51),(0x3ae1959e7f05706032f0,25,25),(0x7a5a360b590546688ee4,25,29),(0x92d072e28f6ad2c3958,25,32),(0x65a5ee427effbc350c6,25,39),(0x77ba1adbac548d3b2da4,25,49),(0xf902e447566c3f7bcb16,25,53),(0x210cb07120f2c385a98c,26,53),(0xe707fa2a444fba8b198,26,55),(0xbf7640120426e9cff70,27,29),(0x1123a584769a2c6ffa90,27,39),(0x16f4eeb90ae99738d9bbc,27,55),(0x71ef750129c34cb6ee8,29,29),(0xaf6ee4386dca3425da30,29,31),(0x1198411232fbbd4f16c0,29,32),(0x10726ba69d3781ae5a20,29,38),(0x6a57042c3771e6c9708,29,42),(0x10957d9ee1a308f9b1bd6,29,44),(0x668ad81d8e5ef6981532,29,47),(0x7a8fb1511c5e596a526c,30,46),(0x7e635cf96f912680629a,30,55),(0x220f7f97cf31e2c74c6,31,51),(0x2ee39af890d206732508,32,32),(0xf0307ff3e1b1f19cb188,32,36),(0x206645c79d3083ffa50c,32,43),(0x174110227183680685e6,32,46),(0x1b0cfbcaa7c8eff90da,33,51),(0x50ac50ad310baeddc2a6,36,38),(0x677e31e3cae6fc334c4,36,41),(0x1a16ad9081056de478d,38,39),(0x1544a3f0b586ae888f05,38,49),(0x1ecf6eeabf215ae12d00,38,51),(0x1a473441127c843fb913,38,55),(0x13fae4ad075f55fe23,39,39),(0x797e0f6efc33552085,39,42),(0xfb63489819067654f2b,39,49),(0xf4f71174c9094db2d8f,40,49),(0x220aa8817b4dad1ddce8,40,55),(0x521dcf8529d1695f144,42,43),(0x38017746fb5f7a296c2,42,55),(0xae45220d1bffb5675df6,43,46),(0x20d955fba4d6a1a711d9,46,46),(0xb3b5fcb4de533174f594,47,47),(0x592cca7aa4b5c93b9aa9,48,54),(0x1cd2815683753181696,49,53),(0x9b7875c49eb48417e0a5,54,54)]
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
theorem conclusion : AffineWireTree.Solves t7834 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7834

namespace W113Vega13.C00.N7836
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7836
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7836.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x3f9a49e,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1370136012b06012c02]⟩,⟨2,0x7fef0d9,0x110121001110,[.raw 2 0x35ddf57 8 0x132020604012d02]⟩,⟨2,0xd046b64,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1370136012c06012b02]⟩,⟨2,0x4d1a8ca,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d020138020104]⟩,⟨2,0x35c6f2a,0x10110201110,[.raw 2 0x3dd7f57 12 0x13402240401370131013006]⟩,⟨2,0x6abd0b7,0x110010000112,[.raw 2 0x35f7fd7 21 0x1300205350f310a24021d02170214021202111411]⟩,⟨2,0x80375ac,0x110101021100,[.raw 2 0x35ddf5f 8 0x13802012d020104]⟩,⟨2,0x171b357,0x1101001210001,[.raw 2 0x177ddfd 12 0x13701310130060134022404]⟩,⟨2,0x1e9b745,0x1120101010001,[.raw 2 0x17dddfd 6 0x12f02013402]⟩,⟨2,0x205f7dc,0x1001010210011,[.raw 2 0x1f77df5 10 0x12d020104012e020604]⟩,⟨2,0x4b932a,0x1001010120011,[.raw 2 0x1f777f5 8 0x12d020104013802]⟩,⟨2,0x5043293,0x210010000111,[.raw 2 0x3df7fd5 10 0x1300201370132013106]⟩,⟨2,0x10f4299,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7836.length) := [(0x33d25,0,0),(0x67dde,0,1),(0x67c75,0,2),(0x67a5c,0,3),(0x67d8d,0,4),(0x67e95,0,5),(0x67a58,0,6),(0x67e23,0,7),(0x67b86,0,8),(0x67bd0,0,9),(0x67a88,0,10),(0x677d9,0,11),(0x67a83,0,12),(0x33f84,1,1),(0x67c09,1,2),(0x679be,1,3),(0x67c7b,1,4),(0x67bbd,1,5),(0x67b1c,1,6),(0x6774d,1,7),(0x67cb6,1,8),(0x679f0,1,9),(0x67a2c,1,10),(0x67e1b,1,11),(0x67fcb,1,12),(0xdf70341,1,46),(0x1a60f1a0,1,51),(0x33deb,2,2),(0x67d83,2,3),(0x6795a,2,4),(0x67827,2,5),(0x67ce3,2,6),(0x6799e,2,7),(0x67979,2,8),(0x67f2a,2,9),(0x67be1,2,10),(0x6828f,2,11),(0x67df3,2,12),(0x2706c19,2,39),(0x34000,3,3),(0x67a83,3,4),(0x678c0,3,5),(0x67c3c,3,6),(0x67c09,3,7),(0x677f2,3,8),(0x68023,3,9),(0x67cbc,3,10),(0x680b2,3,11),(0x1e0f10826,3,12),(0x1e5dae2,3,29),(0x4d9057de,3,46),(0x18e03b3,3,47),(0x2ea1ee96,3,49),(0x2c6a6ef,3,55),(0x33ca0,4,4),(0x678f8,4,5),(0x67d61,4,6),(0x67ba8,4,7),(0x67c8e,4,8),(0x67cf0,4,9),(0x67bed,4,10),(0x67ecc,4,11),(0x67ee0,4,12),(0x33c85,5,5),(0x67c55,5,6),(0x67c55,5,7),(0x67ec7,5,8),(0x67c92,5,9),(0x67ae9,5,10),(0x67e19,5,11),(0x6810a,5,12),(0x33d82,6,6),(0x67ddb,6,7),(0x67c70,6,8),(0x67c74,6,9),(0x67b60,6,10),(0x678d1,6,11),(0x67aa5,6,12),(0x8e18c168,6,29),(0x2483a03,6,39),(0x49ff89d5,6,46),(0x33e2a,7,7),(0x67fd3,7,8),(0x676ee,7,9),(0x67f61,7,10),(0x6780d,7,11),(0x679c9,7,12),(0x3406a,8,8),(0x679fa,8,9),(0x67b78,8,10),(0x6738f,8,11),(0x67cd5,8,12),(0x33c54,9,9),(0x67eaa,9,10),(0x67dcf,9,11),(0x67778,9,12),(0x33dd5,10,10),(0x67a6b,10,11),(0x67a8b,10,12),(0x34040,11,11),(0x6778d,11,12),(0x29a2c619,11,29),(0x202835,11,54),(0x33dd4,12,12),(0x239dfbbe,12,36),(0x4f6926db,12,50),(0x2d9590bb,12,53),(0xef791c,13,29),(0x2568886c,13,54),(0x100c441,14,39),(0x3c7cd02,17,29),(0x6edd8c,17,39),(0x49b901a,17,51),(0x9d48e0c,18,29),(0xabd240,18,49),(0x13a8ae4,18,54),(0x37b3922,19,54),(0x233674,21,39),(0x91a3826,21,50),(0x4b224c9,24,29),(0x72e9b61,24,36),(0x6d0edf,24,39),(0x2ce5ce13,24,49),(0x20153270,24,51),(0x125fc01a,24,53),(0x25d82af9,24,54),(0x7a92d60,25,29),(0x1b364d,25,39),(0x133bf8c4,25,51),(0x1480e1d8,25,54),(0x9a179b,26,54),(0xd882bea,27,54),(0x37440d,29,31),(0x1bca6648,29,44),(0x22a875eb,29,50),(0xfc17ea1,29,56),(0xc567de5,31,51),(0x1aef89df,31,54),(0x51d2dbff,36,49),(0x6aaabe41,36,52),(0x6b5566,39,45),(0xe6d609,39,48),(0x16d0b0f,39,49),(0x19cce54,39,53),(0xe0b65c,40,49),(0x113e80e5,45,50),(0x1facd1b2,45,54),(0x74a592e2,46,50),(0x45e79a8b,46,56),(0xb7429b4,47,49),(0x10b9c174,49,49),(0x6d8eecb8,49,51),(0x1260beab,50,52),(0x803ce97,50,56),(0x1b58b17f,51,51),(0x6742d6ed,51,53),(0x31713f6a,51,54),(0x5c94bb08,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2a805,![3,-25,-15,1,-8,1,13,32,18,4,19,-40,-26]),(60206,![29,-23,-37,-4,-37,-37,22,-1,13,5,15,40,28]),(0x2137728,![0,1,-1,0,0,4,1,0,-1,-2,2,-3,-3]),(0xb55f9,![10,24,-15,-40,5,13,-11,6,25,-13,-22,-23,33]),(0x28b0f4,![17,-10,13,6,16,-6,-6,-40,15,-38,3,12,4]),(0x41c62,![10,-40,-38,-7,-13,-9,21,38,27,-20,18,-20,4]),(0xce94b,![2,13,-12,-27,-1,-19,-18,24,10,31,-32,4,40]),(0x3afca,![10,-21,-14,8,-22,-4,-10,7,-29,12,3,40,-7]),(0x94d22,![7,-8,-27,-22,-9,6,4,28,38,-5,4,-40,13]),(0x23467,![3,-3,-6,-2,4,-40,9,9,7,18,-9,17,23])]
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
theorem conclusion : AffineWireTree.Solves t7836 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7836

namespace W113Vega13.C00.N7837
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7837
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7837.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x4c2b3,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1370136012c06012b02]⟩,⟨2,0x1b7ea,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1370136012b06012c02]⟩,⟨2,0x24f88,0x110121001110,[.raw 2 0x35ddf57 8 0x132020604012d02]⟩,⟨2,39215,0x1001010210011,[.raw 2 0x1f77df5 23 0x5380536052d0a2b021d04190214020d0f11012e020604]⟩,⟨2,0x228cd,0x110010000112,[.raw 2 0x35f7fd7 21 0x1300205350f310a24021d02170214021202111411]⟩,⟨2,0x19067,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,81664,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013802]⟩,⟨2,59064,0x210010000111,[.raw 2 0x3df7fd5 10 0x1300201370132013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7837.length) := [(5103,0,0),(10163,0,1),(10036,0,2),(9973,0,3),(10095,0,4),(9910,0,5),(10054,0,6),(10017,0,7),(9960,0,8),(9989,0,9),(10213,0,10),(10164,0,11),(9994,0,12),(5046,1,1),(10027,1,2),(10016,1,3),(10244,1,4),(9995,1,5),(10097,1,6),(9926,1,7),(10135,1,8),(10142,1,9),(10014,1,10),(10073,1,11),(9973,1,12),(0x19f832,1,43),(0x90632,1,55),(5016,2,2),(10089,2,3),(10034,2,4),(10116,2,5),(10142,2,6),(10051,2,7),(10169,2,8),(10151,2,9),(10096,2,10),(10121,2,11),(10087,2,12),(5080,3,3),(10007,3,4),(10193,3,5),(10105,3,6),(10140,3,7),(10118,3,8),(10092,3,9),(10059,3,10),(10068,3,11),(10146,3,12),(0x14d066,3,47),(0x304292,3,49),(0x147c68,3,51),(0x8ba81,3,56),(4969,4,4),(9962,4,5),(10059,4,6),(10129,4,7),(9972,4,8),(9971,4,9),(10236,4,10),(10167,4,11),(10040,4,12),(5103,5,5),(10112,5,6),(10153,5,7),(10171,5,8),(10101,5,9),(10054,5,10),(10069,5,11),(10167,5,12),(5029,6,6),(10065,6,7),(10059,6,8),(10070,6,9),(10011,6,10),(10028,6,11),(10076,6,12),(0x1807c3,6,52),(5071,7,7),(10115,7,8),(10121,7,9),(10033,7,10),(10024,7,11),(10148,7,12),(0x2e9584,7,54),(5030,8,8),(10076,8,9),(10032,8,10),(10041,8,11),(10114,8,12),(5051,9,9),(10009,9,10),(10024,9,11),(10118,9,12),(4981,10,10),(9969,10,11),(10010,10,12),(5007,11,11),(10039,11,12),(0x9df18,11,29),(0x17fd2a,11,54),(5088,12,12),(0x1bfafc,12,56),(0x24065,13,29),(4821,13,39),(0x32ca5,13,54),(0x4ee31,13,56),(10161,14,39),(76591,14,50),(0x3d42a,14,54),(0x249a2,15,49),(0x317c2,15,54),(0x58594,17,29),(17954,17,39),(0x68c3e,17,56),(10430,18,24),(0x4a27f,19,54),(79004,23,29),(0x36113,23,54),(0x2172d,24,24),(38248,24,31),(0xc3cac,24,36),(22900,24,39),(0x48503,24,49),(0x920ac,24,51),(0x52ede,24,54),(0x7cc78,24,56),(0x72e81,25,29),(21196,25,39),(0x5ff5c,25,49),(0x85191,25,53),(0xa00fe,25,56),(0x57776,26,54),(0x1d2b6,27,54),(0x7f8eb,29,31),(1402,29,37),(8168,29,38),(4477,29,39),(10063,29,40),(96134,29,44),(47000,29,55),(31795,31,39),(68239,31,52),(43047,32,32),(0xcd023,32,36),(0x53a69,32,43),(57392,32,49),(32284,32,52),(43517,32,53),(0x118a38,35,43),(0x13ba5d,36,46),(0x3409c,36,47),(0x2ba6b1,36,49),(0x1ceba2,36,53),(1728,38,53),(3929,39,48),(2170,39,50),(6413,39,51),(0x7256c,43,46),(0x9b8a7,44,52),(0x7dac3,45,49),(0xbd8c0,46,50),(0x47d7f,46,52),(0xb04f2,47,50),(0xc4e42,49,51),(0x4210a,50,53),(0x84a56,50,54),(0xba46d,50,56),(0x182856,51,53),(0x49a0f,52,53),(0x312ce,53,54),(0xa162e,54,56),(0x20b02,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(83367,![1,2,3,0,0,-1,0,-3,0,0,-4,3,2]),(21171,![2,-3,1,1,-2,-4,2,4,3,3,-3,-1,-2])]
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
theorem conclusion : AffineWireTree.Solves t7837 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7837

namespace W113Vega13.C00.N7840
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7840
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7840.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x565aed6a40d91b4f627e,0x110010000112,[.raw 2 0x35f7fd7 21 0x1300205350f310a24021d02170214021202111411]⟩,⟨2,0x9d3e8528e328e74fc180,0x210010000111,[.raw 2 0x3df7fd5 12 0x13002013601320131020c08]⟩,⟨2,0x323cb29e5e2836ac4ab4,0x210010001111,[.raw 2 0x3df7f55 12 0x13201310130060136020c04]⟩,⟨2,0x8991d7b623e7ddc39be,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x259e5fd1a295fecf741c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x15aaa83ca8b49d1fc65c,0x100100211100,[.raw 2 0x37dfd5f 35 0x12b0201af3801af354b3301af314b2f4b2e192d06280e2778191e163c151e1403db1b]⟩,⟨2,0x522a13d05a4a1ab534a6,0x110101020011,[.raw 2 0x35ddff5 15 0x1e3801293c240a210c1d550b013702]⟩,⟨2,0xf65481c682faf35c9cc,0x111021000011,[.raw 2 0x357dff5 8 0x12c020137022404]⟩,⟨2,0x37a6b79b25cec7f4bcc0,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137022404012c02]⟩,⟨2,0x96f46022b091903c934,0x1101111002,[.raw 2 0x3f5d57f 14 0x136013501320231080130020c04]⟩,⟨2,0x27290db3b29bf2591ce2,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x12d020132020604]⟩,⟨2,0x6ce808757ad1adb4768,0x110001020011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0x14036ac54807efb2cda8,0x1001010210001,[.raw 2 0x1f77dfd 21 0x12d020538053505310f2e052b0127062106191411]⟩,⟨2,0x6a48f37698dbbc6baa,0x1120101010001,[.raw 2 0x17dddfd 6 0x12f02013402]⟩,⟨2,0x15004f56dab70c63de0a,0x111001020011,[.raw 2 0x357dff5 23 0xf380537053405330531061d0211020e19110137022404]⟩,⟨2,0x3404c6e27c13ebb95e9e,0x110121001110,[.raw 2 0x35ddf57 8 0x132020604012d02]⟩,⟨2,0x82d0be232934dd18fc2a,0x120001010011,[.raw 2 0x37fddf5 30 0x138027d3532337d31322f4b2e0128042705263218141628140a0e029319]⟩,⟨2,0x3a937f3bc3e6d543c228,0x100101210001,[.raw 2 0x37dddfd 14 0x136013101300224080134020c04]⟩,⟨2,0xe90752ecc9740b1bfc,0x1100101210001,[.raw 2 0x17dddfd 14 0x136013101300224020c0a013402]⟩,⟨2,0xedff994bf218a517592,0x1011011200011,[.raw 2 0x1d75ff5 35 0x1af3801af354b3301af314b2f4b2e192d06280e2778191e163c151e1403db1b012b02]⟩,⟨2,0x54212daa2610fbecbba,0x101001210001,[.raw 2 0x377ddfd 14 0x136013101300601340224020c06]⟩,⟨2,0x1b04b65efd0597f1227c,0x1110010000112,[.raw 2 0x15f7fd7 14 0x130020c04013601350132023108]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7840.length) := [(0x53943f650bb12e325a92,3,40),(0x18029a6482fce82746e08,12,19),(0x146eef5963752e0074a4,13,14),(0x16d0bdf65164672f8b64,13,31),(0x2ed5805c7f4eec6f00a4,14,14),(0x74a007f345a846be73c,14,31),(0x3ca4b89ff3f9e19df0e,14,51),(0x4c0abdd87db1a3d2253e,15,46),(0x1ce4dca2ab0464995c2,15,50),(0x10471af2f2f75a7cc7d0,16,33),(0xf65d2a46dc3f789052,16,43),(0x31d58f3e9d114e89ee88,17,18),(0xde20024e9eefd3db11c,17,39),(0xab73847cecdcad5a366e,17,43),(0xfeba3ea21e5fbc414f4,17,46),(0x887b0f7ac65301c2295c,17,47),(0x561b10b303bc6e3d2e18,18,29),(0x9252879564062f2aca42,18,56),(0x1073556f8fc545dd9680,19,19),(0x752b136f651ed27c1d7e,19,46),(0xcbe16365b49d3faf63ee,19,49),(0xc445210fd669889cf2a4,20,36),(0x191209559d7f2889454,20,39),(0x603eb0ca0917c0fba25c,21,25),(0xc0c0eb0b88b8bd40924,21,39),(0x18fa2b80bdddc67e7ef0,21,50),(0x6fbcce2e40ed0054b6a2,21,51),(0x5420b3eabe84c06f68ac,22,50),(0x35a4d94f39ea23fb4308,22,51),(0xd838a7091ac11b5ecd6,24,42),(0x2236bfa4845966e4e804,24,46),(0x129aae982e8bb57d18d68,25,53),(0x5bcb61b7b23b207bee42,26,56),(0x98c7fb0fbdb5d9bb1c24,29,36),(0x120df4ac3ebfa6c10b1a,29,39),(0x155beac0b1c969236152,29,47),(0x8427480aaaf52f013c40,29,54),(0x37d08c3d55b89f509e5a,30,53),(0xbd9d8b8419720bcf330,31,31),(0x2178f8e163483cf2840,31,38),(0x6575cac537dc8bb945b4,31,50),(0x26cfd8fa269ee8341756,31,53),(0x2ac78c857decf511a18e,31,56),(0x3a82f2357c4998bcb982,32,43),(0x35dce2caf8419c81c68,32,50),(0xd0bbe4b957e70dc91e0,33,39),(0x211b373022be64f4e49c,33,51),(0x28e82a90444326803376c,33,56),(0x2d74cb5eea85d6070950,36,38),(0x712332a54c9e6e8a960,36,42),(0x24dce6f8676f8a1fe9a,38,48),(0x73cfdc246cb67ecd2db,38,53),(0x1ac59327f55655ac942,39,39),(0x15b0fffe5c349c4d046,39,42),(0x20c3250f43af16ba5308,39,46),(0x2f211d1e0826d23de69,39,47),(0x39096a4b6df6f9ba1a25,39,49),(0x2fb07cf8f3d5dafa30e4,39,53),(0x389cf6d0cc13470b1a0d,40,49),(0x472c2d93523ac571c128,40,53),(0xe93dad1d79f3ae3f152,40,56),(0x10fa8800594ef0c27ff5,41,46),(0x23575f14e166b080d76b,41,49),(0x18f1fbcad3e219fdd5e,41,53),(0x33647a684a7979389ce6,41,56),(0x27d9e480ec9a1b1e1d1b,42,50),(0x69ae4b6ddc43936d2c5,42,53),(0x3bba079ee9e7c003ea57,42,56),(0x18c82f2e0e32f33d65d83,53,53),(0x1aa8110454b9c173536e,54,54)]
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
theorem conclusion : AffineWireTree.Solves t7840 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7840

namespace W113Vega13.C00.N7845
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7845
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7845.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x20226e55a00f8a6fcc1514,0x210010000111,[.raw 2 0x3df7fd5 12 0x13002013601320131020c08]⟩,⟨2,0xfeed9573fda035ba78742,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137022404012c02]⟩,⟨2,0x434a0acfeeb01dfef68ba,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xa1f25c2f91e4da2ed4e32,0x110010000112,[.raw 2 0x35f7fd7 21 0x1300205350f310a24021d02170214021202111411]⟩,⟨2,0x962ae7597801cafad7852,0x110010001112,[.raw 2 0x35f7f57 16 0x1320131013006013601350131020c08]⟩,⟨2,0x818134ed1ad69161e927e,0x1001020111010,[.raw 2 0x1f7f577 31 0x13c0201e1394b360196354b2f022a01270226321f1e171e1102ac0602de17]⟩,⟨2,0x746b97ec5437cc65d6b92,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x7601330d2991a5d9f5bb2,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b0201c83a19336431042a0229042732241e1f501d50191e16029317]⟩,⟨2,0x89fa6d643016b3815e0ca,0x110121000101,[.raw 2 0x35ddfdd 31 0x1e1394b360196354b2f022a01270226321f1e171e1102ac0602de17013c02]⟩,⟨2,0x2561310d773ab82718ec4,0x1010010201111,[.raw 2 0x1df7f55 21 0x53a053105300a2402210219041602100f11013602]⟩,⟨2,0x99f9b1713fff7d7f0c95c,0x1001010211010,[.raw 2 0x1f77d77 29 0x13c022839143619351931052f372e1e2404210c150c13021150064619]⟩,⟨2,0x828a834f175c73ae768c,0x1011010200011,[.raw 2 0x1d77ff5 23 0xf3a05350a330531021d0219021404130f11012b020604]⟩,⟨2,0x967392a074dcf2dcacfe,0x21010101110,[.raw 2 0x3f77757 6 0x13402012f02]⟩,⟨2,0x10d2fb7cfacdaa00e5173e,0x1020010101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0x5033e5a7462c8de34ab42,0x1010010201100,[.raw 2 0x1df7f5f 31 0x13a020a360535143405330a31052e282b0a1f0a1d041c061b10191813551b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7845.length) := [(0x250d42fed9c245c0ff9fa4,1,24),(0x2e41c1a9dfaf9522e8090,1,38),(0x2d5e1d32318ff1a7a58c2,3,41),(0x1298d32fc572a7dc5e8124,6,39),(0x638b55d77d8bd6110d61c,13,29),(0x74b7fbd894139aa01ebfc,13,33),(0x63fc61bb76f2845a47e59e,13,49),(0x151d5161809afbfdc7e80,14,14),(0x179910b2c9ffacc75f64e,14,39),(0x2613dfdd072df5676cadd0,14,51),(0xede1dd02f78bc8ec41b84,15,58),(0x5141568aba148df66968c,17,39),(0x34abcc4bff385b4e38686c,17,43),(0x224680bc0eef98eaf93b8,17,60),(0x2d52fcaeae9dc11d6ca768,18,36),(0x177fdf51246a3cab8bd4e8,18,43),(0x3f209e5f5ecb3a503b5e0e,18,49),(0x2a1fb07704912c869d1c,19,60),(0x80908a591d52759cd860,20,36),(0x144b467cd45a34a749a94e,20,60),(0xf3fab76fe6613547284bc,21,50),(0x461d5a9be00d8f4b9ced8,22,36),(0x8c02a51c5d5b7e46e4e3a,22,50),(0x10e07b80f7172fb5b84ee,22,59),(0x3511ed61bdfe2f408968e2,23,53),(0x1b0977ef2b214485a9f794,24,29),(0x1f1265335b3f05afa40ce,24,43),(0x1cbe29d0fb09a7b169d484,24,58),(0x4c035fda3f72dbc13f934,24,60),(0xa21158a28e78dd9a7656,25,49),(0x2c7f9a358974e47cc11440,25,53),(0x9efcc9e28624eb1399830,25,56),(0x3f753e866b3f54eff43f22,26,58),(0x125e3555b81eb137e0a078,26,59),(0x188337745b36b2d0cc8c2c,26,60),(0x9e0f248c3ba8cfe853bf6,28,50),(0x30d38d6fbd2be40790468,29,29),(0x9aee51d9f217a6d8a0ea4,29,31),(0xfd50be45d89fee7aaf48,29,38),(0x99a9e8e26820be126aabe,29,50),(0x22b9d11f063d3a6536a182,29,54),(0x49a827c26a732ed0a8ee14,30,49),(0x44372a0cb884bca601857c,30,53),(0x2438cb03d8a010bfa6f9d6,30,58),(0x15d26074a55db717225888,31,51),(0x19b0e117be7788b4316b00,31,57),(0x145dfb91236bdb530298ee,31,58),(0xac10537b29d01ec15f1e4,32,43),(0x48a48dc25d42ac5c3c43e,32,49),(0xc714cb08c12d9fb715ca,33,39),(0x6dfc09146098a6b59392,33,40),(0x14c363ac4eb4206ee0425e,33,47),(0x54f823d9795b3ca602c1c6,33,50),(0x610968d5bee2d8be917b2,36,46),(0x279238a5c5d8a79f6036,38,46),(0x4cf4567561c36428f40e7,38,53),(0x546c9df622d71aadbe89f,38,58),(0x84a2eacd068946ac5ed,39,39),(0x4d1b38acab1a6926e6b2f,39,48),(0x2335ee8bffe34795e2b0b,39,49),(0x4e1839137d8ac6075545f,39,53),(0xc4856ab910bcf09669ec,39,54),(0x3b24f6251c9c01a5ba0c4,39,57),(0x284e2c001c08140bc5f3b,40,46),(0x46e6d689d876e61e9c761,40,49),(0x2c4ff759317ea355cb3e3,40,53),(0x33469afc73c337aeed1f6,40,58),(0xdc90b24898c3097a83f7,41,50),(0xeb99ddc6de78d12f4c40,42,60),(0x22c8dc1ed7732aae698368,43,46),(0x13227e55ad0a91ef312797,43,47),(0x450788ee2e4f317fb876c,44,53),(0x197eb9800238c88be6a01d,46,54),(0x3e64de11f67e9a38fd01fd,47,49),(0x349f35a45f9388af4f75a3,51,53),(0x135aa161ee0e189aebb9f3,51,57),(0x4a9773ad689388720ee0d5,59,59)]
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
theorem conclusion : AffineWireTree.Solves t7845 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7845

namespace W113Vega13.C00.N7846
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7846
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7846.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xd975ec8a1d934dfecda,0x210010000111,[.raw 2 0x3df7fd5 12 0x13002013601320131020c08]⟩,⟨2,0x516165cf41bb01b9916,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x776d9a6449407c2e790,0x210010001111,[.raw 2 0x3df7f55 12 0x13201310130060136020c04]⟩,⟨2,0x694be00798b8fb55e94,0x110010000102,[.raw 2 0x35f7fdf 23 0x1390205380f310a240221021d0217021402131e011413]⟩,⟨2,0x3eaff67a059d359b82a,0x110010000112,[.raw 2 0x35f7fd7 27 0x13002053c05381e3114240221041d021804170414021302122817]⟩,⟨2,0x9299a123af6cbd59054,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x981a7b857e6df5a6c58,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137022404012c02]⟩,⟨2,0x81ce8d613fca8534c50,0x1001010111200,[.raw 2 0x1f7757f 8 0x13702013c020104]⟩,⟨2,0x4e019658d5b8505b208,0x110101000102,[.raw 2 0x35ddfdf 12 0x13c0201320131012d020108]⟩,⟨2,0x130b560c86dbe5a2e8f6,0x110101001112,[.raw 2 0x35ddf57 12 0x13c01320131020108012d02]⟩,⟨2,0x7be8b00bfbf56a654d8,0x1001010111012,[.raw 2 0x1f77577 12 0x1320131012d020108013c02]⟩,⟨2,0x117c3456411a3a047286,0x1020010101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0x3ce986fe1729ee9d2ee,0x10110201100,[.raw 2 0x3dd7f5f 22 0x13a01360135013201310a013601310130020c02010a]⟩,⟨2,0x4dc232f3e50184c6ea2,0x10110201110,[.raw 2 0x3dd7f57 14 0x134022404013601310130020c08]⟩,⟨2,0x75c6115f1abe24e41c,0x1001010110012,[.raw 2 0x1f775f7 12 0x12d020104013c0132013106]⟩,⟨2,0x692312a3c8db438974,0x1010010201100,[.raw 2 0x1df7f5f 32 0x13a02053c14360a3528340a330f31462b121f101d081c081b1a192c1301961b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7846.length) := [(0x2855bc5fce054c21cfb4,1,13),(0x48a57dbead93179c7da4,1,17),(0x34dd61e61946e7d7bbac,1,25),(0x2c3528ee958b8c139b8,1,38),(0x9c5acec9919bd0629c0,2,39),(0x3dc86eea191367606d8,3,40),(0x269482ff45447e61680,6,39),(0x19bddb8272f742f51bf8,13,49),(0x5f9636e0bc912610190,13,51),(0x3fded20e00f135ded2,14,39),(0x1c03a69c57e5fe1a6438,14,51),(0x12ca800b1279c9c5b0da,14,59),(0x167c91b387ae5108f656,15,49),(0x1e524bd9b20d8eccdcc2,15,58),(0xaa8bcd4857e78b1f9de,16,43),(0xe728a0e69c57b0d4aa8,17,17),(0x11bf8cebd12daa2a9584,17,49),(0x71d0270c664f298936,17,59),(0x14347e20f5c0ad1b99a,18,43),(0x5c870e472ff58a446c2,18,49),(0x13f36a99f5ea0845e7de,19,43),(0x5dca9c07805d28e95d0,20,25),(0xf38b2d7e1fe8d183d92,20,43),(0x1e4e28da35772f7ad50,20,54),(0x41c132511f86899e7f4a,22,50),(0x29660b087e3dfc60620,23,29),(0x1081bda662c0646707aa,23,58),(0x2b03e990bfe8716d3c20,24,29),(0x6204d29660429a5417a,24,43),(0x48f2d33879a30cc3628c,24,58),(0x11f29c39fac95cac3d98,25,25),(0x2282b6f64b51f74520ae,25,46),(0x28daae0f9472b31cc73c,25,51),(0xd2e6eee52c8aa3fbbec,25,52),(0x2114b8047cd9e181f72,25,53),(0x387fe5babcaee83f6b12,26,58),(0x6bc6e74cb0b0c5be36,26,59),(0x23e261c26359f7056958,28,50),(0xfa21fcc6c8f10428854,29,29),(0x1155ad92d3e99dc204f0,29,31),(0x13d09eac99fd86e70264,29,32),(0x4d65e38142e40c4f46,29,38),(0x661b3918ffc9b48edfe,29,57),(0x2a6e3f842de8022078ca,30,58),(0x2ff15557abff840818b4,31,36),(0xdaee2183f2ab747d0,31,39),(0x5c7c05f9d541692bffe,31,51),(0x1fdbee2b17ca754ee0e6,31,53),(0x5e9bb9ca39165d4bee4,31,60),(0xf070dd9fb79e0aed186,32,46),(0x18312d35f693b98ab3a4,32,49),(0x1cbea02a3944aac5aa,33,39),(0x34a706048ad9cb38675e,33,50),(0x1a5c80d12fdaf471fde6,33,58),(0x105ab1f5d1acff1eeb10,33,59),(0x6e6b9224574b1899c0,36,40),(0x5443daf8ed1b1fdd0fc,38,50),(0x148b521289301938e1,38,51),(0x2b777a93cc58b22df27,38,53),(0xed21c80d2d284f2204,38,58),(0x1cf80e04ab5bd1f07da,39,50),(0x38f182bed5a4ea9373,39,53),(0xb435d66a0d37034ed5,39,55),(0x20120e1ca94ad827a8c,39,56),(0x38aac8a68e33b6d72e7,39,60),(0x63bd5a91b96817ad0f2,40,49),(0x299e5a3759e730e4f05,41,49),(0x2e1e94156877a7ba40f,41,58),(0x180ee07f16288eefe81,42,58),(0x4620429e84fb76caf5ba,43,43),(0x159d91c5a59d5e3f5196,44,51),(0xde363b99589ee8eb82e,47,53),(0x2926bfadd33d8ce21dc8,51,55),(0xc3e85a0abf2e0767a42,51,57),(0x39328a82cd95407ee719,53,54),(0x176ff812a48a6c584a03,59,59)]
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
theorem conclusion : AffineWireTree.Solves t7846 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7846

namespace W113Vega13.C00.N7847
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7847
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7847.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xc8442c7bf129fe82a,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x26ce8f4f9d8f0c0e96,0x110010001102,[.raw 2 0x35f7f5f 16 0x139020304013601350131020c02010a]⟩,⟨2,0x432dd2b0b24364780,0x110010001112,[.raw 2 0x35f7f57 14 0x130020304013601350131020c08]⟩,⟨2,0x7c741ce6e08839cff4,0x210010000111,[.raw 2 0x3df7fd5 10 0x130020136020c020306]⟩,⟨2,0xf284561d2b49704ac,0x210010001101,[.raw 2 0x3df7f5d 12 0x1390203040136020c020106]⟩,⟨2,0x169bda4b8c8a6412dc,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xfc95a42ebcda7bf9a,0x100100211100,[.raw 2 0x37dfd5f 31 0x12b024b3b01963a19334b2f032a012906273224141f3c1d5a193216029319]⟩,⟨2,0x4d267fb1e8804057f4,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137022404012c02]⟩,⟨2,0x1e6c27c3ef212b0518,0x21010101110,[.raw 2 0x3f77757 6 0x13402012f02]⟩,⟨2,0x13c4cfab19d610bc2c,0x1010101112,[.raw 2 0x3f77757 12 0x13b01380130020108012f02]⟩,⟨2,0x1a6b94d269450a0016,0x1020010101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0x346473c27cfea65fba,0x1010010201110,[.raw 2 0x1df7f57 31 0x13a020104233b233923360a2d232b012a04200a1d041c081b0e1716137d19]⟩,⟨2,0xcc8818a77a080251e,0x110121000011,[.raw 2 0x35ddff5 8 0x12c022404013702]⟩,⟨2,0xa4405002608f2dda6,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13702012c022404]⟩,⟨2,0xb73cd7ea3dcf6578a,0x1120101010001,[.raw 2 0x17dddfd 6 0x12f02013402]⟩,⟨2,0xce88832b2b3a97236,0x110121001110,[.raw 2 0x35ddf57 8 0x132020604012d02]⟩,⟨2,0x1813aafb50057cea60,0x1110101010002,[.raw 2 0x15dddff 12 0x12f02013b01380130020108]⟩,⟨2,0x9a5e0792e7ae7c488,0x1110101010012,[.raw 2 0x15dddf7 12 0x12f020104013b0138013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7847.length) := [(0xb7ac1f03772ca7db48,1,17),(0x562c273ef44b2448fc,1,19),(0x7b1ba3a2d499123d24,1,25),(0x2f5ae28402cb463aa0,1,38),(0x110813d901467c2d2e,1,39),(0x3ff4bdbbe20271105a,2,39),(0x1884c46a7362a80cb8,13,50),(0xb84ec4b8d92991354,14,25),(0x599afdcbc2889aee,14,39),(0x1998af45050c75c83c,14,50),(0x4480098649876f3810,15,36),(0x4a60961921c737dd02,15,58),(0x1ee3dc9022b126a08c,15,59),(0x394417880468dc3d0c,17,43),(0x9fbf67e64e62d0a08,18,43),(0x4deade5c0836f44f00,19,43),(0x93e188b6b5d9271e8,20,36),(0x80797be38fc585bc5a,21,50),(0x30c5079440fa433b6e,21,58),(0x120c13c38e6da5b450,22,25),(0x129b4c0e7c744143352,22,50),(0x29fe8b2592f075a6b4,22,58),(0x85ac0a63b47069482,22,59),(0x15331ee214b795fd7a,23,58),(0x205decf86df65a7fac,24,24),(0x4d861c4965089fc0c0,24,29),(0x176b5c3a89fcd46ae40,24,36),(0x71d3b71b95351774fa,24,43),(0x2cbcae21e149e19b62,24,50),(0xb8007f9120fc1c17fe,24,58),(0x619c762f930f3098d0,25,26),(0x3c292e7d4356673bfc,25,33),(0x1dbb159daef7625a66,25,48),(0x1b3e043e05c149b8a8c,25,53),(0x8657b7a6306dedfed4,26,51),(0x10dcae8fc0913bb0690,26,58),(0x31b5ef997b333b65c2,26,59),(0x4713407709189edd78,27,59),(0xb192d7e0f0e1dfe042,28,59),(0x7b4e79ea7597be440,29,29),(0xc28b27e7086f361490,29,36),(0x4dff776e4c276ea9b4,29,50),(0x88be6a9a0766a88cc,30,53),(0x796304ef446af65c6e,30,58),(0x99215a540ee676dae6,30,59),(0x9775e12b8d69087f4e,31,57),(0x76f31406b9963b3d76,31,58),(0x1486261c1206d99ae4c,33,36),(0x1ede78e82039dd380be,33,50),(0x1c49521725e488c0c68,36,47),(0xeb4a1f1a3bca968f1,38,50),(0x18833152c77a0ef6b,38,53),(0x85a2b74b6847af48f,38,58),(0x1333694207805730f0,38,59),(0xd5ea646512360bca,39,39),(0x1ee6f8fa48a7d94093,39,48),(0x9b27a6ca495fcba0c,39,53),(0x1cf198104de04210c3,39,54),(0x67259ed7a67e179a2,40,50),(0x76a899f3cb3962f70,40,53),(0x5877da096dbd38341,40,59),(0x10979a4cadf69f339d,42,59),(0x17eda8b87a2124b23f6,43,43),(0x552b663662430c65e9,44,53),(0x238ef5421d71e78dee,49,51),(0x34dea91def166b72c45,50,53),(0x9b8961fd9015fca470,50,57),(0x671def40c2c625060,51,51),(0xc5e9bfa4331202f09a,51,57),(0xc5e782dd044af14a2b,53,53),(0x30ee837678f8e8d8ec8,53,54),(0x22f25b60c43c6adff7,53,57),(0x1d08e7a7fd991597bba,53,58),(0x251e9b6b5cd6efd62f,57,59)]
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
theorem conclusion : AffineWireTree.Solves t7847 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7847

namespace W113Vega13.C00.N7849
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7849
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7849.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x3c58014abcee41886cc,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1302b7de9bf3d1f6763a,0x110101020011,[.raw 2 0x35ddff5 19 0x53b0533142402210220041d0219140f013702]⟩,⟨2,0x581668bb39f20ce05fe0,0x110010000112,[.raw 2 0x35f7fd7 21 0x1300205350f310a24021d02170214021202111411]⟩,⟨2,0x82ace561ae34f79dffac,0x110201010011,[.raw 2 0x35fddf5 19 0x53b0533142402210220041d0219140f013802]⟩,⟨2,0x26c94c817dbcd745c87c,0x100100211100,[.raw 2 0x37dfd5f 38 0x12b0202f73b4b3903f4357d3401963303db3101fa2e10281d27281d02a2197815281408811b]⟩,⟨2,0x4629233d667ba2168128,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x8293d1d910004f0f2f0,0x110010001112,[.raw 2 0x35f7f57 14 0x130020304013601350131020c08]⟩,⟨2,0x2e1c1b4905b53ab1592e,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x92008d023900b4931fc4,0x210010000111,[.raw 2 0x3df7fd5 10 0x130020136020c020306]⟩,⟨2,0x3da404725212ecbe24,0x1210010000111,[.raw 2 0x1df7fd5 10 0x130020c040136020304]⟩,⟨2,0x1230f72fc912c25f3676,0x1210010001111,[.raw 2 0x1df7f55 10 0x130020c020306013602]⟩,⟨2,0x2912ec8f81b292d42bb8,0x2110001010011,[.raw 2 0x35fddf5 6 0x13b02013802]⟩,⟨2,0x6853a9d055ef830efa2a,0x1001010121100,[.raw 2 0x1f7775f 19 0x13702053b0533142402210220041d0219140f]⟩,⟨2,0x1b98878a8904bbea5524,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x2994b3f075d7281a7fde,0x1001010210011,[.raw 2 0x1f77df5 10 0x12d020104012e020604]⟩,⟨2,0x1006d31a686813b38ae8,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x12d020132020604]⟩,⟨2,0xdd2db3576f8291e420c,0x1010010201111,[.raw 2 0x1df7f55 14 0x134013101300224020c0a013602]⟩,⟨2,0x15a02c8fab353d4d145a,0x1101001210001,[.raw 2 0x177ddfd 27 0x53b0f390a3605330f310a23021904130411140c1e150134022404]⟩,⟨2,0x37c6e355e2b18d14c23e,0x110121001110,[.raw 2 0x35ddf57 8 0x132020604012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7849.length) := [(0x28effa0e5abc7942d252,3,40),(0x1bcb763f7d3ced58d13c,6,39),(0x70d1eed584f8d4cbe40,13,49),(0x10d6a46c6d007a4d52198,13,57),(0x2cadcfed510c051ea77c,14,25),(0x2d971fc1d7476003920,14,39),(0x51dc48295f491d6b1754,14,51),(0x29eb134a90c8bf385b4,14,57),(0x215924e4d9b32297e63a,16,46),(0x2c20f3c4d52dbda31572,16,59),(0xfac8641703a1854a7c0,17,39),(0x1025bf84b9beb02bd318,17,51),(0x1496eae63548ea0cb85d8,18,59),(0x340c8d3e483431131ca8,19,52),(0x16bed70e2560c4075173c,19,59),(0x244ef0287e57467c3e200,20,36),(0x10a0b7a6bb184cb1f07e0,20,51),(0x737a97bdf5ce8a2504a,21,39),(0x502e637aee38dd16144c,21,50),(0x4175f9b4de1430d53544,22,25),(0x17d2545f9dfe323c059d0,22,50),(0x43a5a5658fcc5c1f2834,22,59),(0x5ad7ed83f4735ce8a7e,24,39),(0x1364861fa9177e239914,24,49),(0xf772edb0ee2af6a43d0,24,51),(0x129e32f559447a58e9df6,24,56),(0xab644413de69b7ca0654,24,57),(0x3410ba6f6657990d1784,25,48),(0x1d80e09a8064f16f3b92,25,49),(0xffc5795444554d4f4dc0,25,52),(0x21c57aa3ddad948d636ca,25,53),(0x245668524ad45618ed90,25,57),(0x10c739058cbc214a5dd52,26,49),(0x21c7a49cfa68bd94d978,26,51),(0x6801d5909d42b68e0ba,26,57),(0x8b3345757ad03478cc26,26,59),(0x3320aa92d7edc31246b0,29,29),(0x460190e99d614ed394128,29,36),(0x163b6fa382895c7bf84c,29,39),(0x1f95bbb1d89c256342fc0,29,49),(0x1b11ddc9a1da53d763972,29,51),(0x164b139d6c288c70afc0,29,58),(0xebaa884542b8918fb678,30,49),(0x4d26ee5f3903fc428718,30,53),(0x17df00b1a7d11b526ba78,31,50),(0x37daa0f48cd93242cd50,31,52),(0xefc300bcf53206119812,31,59),(0xdde87532de79710c1bc,32,39),(0xea3b903de095de9ec688,32,46),(0x74d5c412f0331d52c634,33,51),(0x1f151ad01d934e003642,33,57),(0x12d5162ab2c0dcfddc37c,33,59),(0xa54c7ba732130281b6c,38,49),(0xdf3d2151652adfc5ddd,38,53),(0x1a6a5b66020a457271c,38,57),(0xc1116fbe965bf7fe05,39,39),(0x21e691f7427872ab4feb,39,53),(0x189af91b549ae296fabb,39,55),(0x13e12462e35c23cf0e84,39,59),(0x2fc8ae6e4823a3f23edc,40,49),(0x2a0e49644ca465667e93,40,53),(0x7f1779ebd1709cbe55c,41,46),(0x2f223453a003608ac848,41,49),(0x1a18589ac5c8dfef9726,42,50),(0x107248fb67be31bb3f0f,42,52),(0xf2f472a739baf326f77,42,59),(0x1a391273d3d15637b225d,43,43),(0x95677db6dc83e779423e,43,46),(0x50b8e59e43269f78aea1,47,50),(0xb4305937b75f04785065,50,57),(0xc89c3bcaaa69d00e5fd8,52,57),(0x1b79fce73b0113baad40c,53,57),(0x27e805751465d1a5aa750,54,58)]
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
theorem conclusion : AffineWireTree.Solves t7849 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7849

namespace W113Vega13.C00.N7851
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7851
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7851.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,72916,0x1001010121100,[.raw 2 0x1f7775f 8 0x13702013c022404]⟩,⟨2,62351,0x1002110101100,[.raw 2 0x1fd775f 6 0x13802013c02]⟩,⟨2,99083,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x31606,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,26409,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b021e3514332331142f052e02271423021e121902160215280a3c19]⟩,⟨2,39584,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x21e8c,0x110201010011,[.raw 2 0x35fddf5 8 0x13c022404013802]⟩,⟨2,67115,0x110101020011,[.raw 2 0x35ddff5 8 0x13c022404013702]⟩,⟨2,169,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,54278,0x10110201110,[.raw 2 0x3dd7f57 19 0x134022404013a0139013601310223040c020d]⟩,⟨2,28612,0x112001010011,[.raw 2 0x35fddf5 6 0x13c02013802]⟩,⟨2,80615,0x1001010210011,[.raw 2 0x1f77df5 10 0x12d020104012e020604]⟩,⟨2,17386,0x110010000112,[.raw 2 0x35f7fd7 21 0x1300205350f310a24021d02170214021202111411]⟩,⟨2,0x1af07,0x210010000111,[.raw 2 0x3df7fd5 12 0x13002013601320131020c08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7851.length) := [(904,0,0),(572,0,1),(2176,0,2),(1750,0,3),(3475,0,4),(2259,0,5),(1669,0,6),(2419,0,7),(2918,0,8),(3147,0,9),(997,0,10),(2331,0,11),(1905,0,12),(1307,1,1),(3010,1,2),(2320,1,3),(2717,1,4),(3129,1,5),(2341,1,6),(2523,1,7),(2750,1,8),(2837,1,9),(881,1,10),(2719,1,11),(2135,1,12),(0xb39f1,1,46),(702,2,2),(2528,2,3),(3141,2,4),(1443,2,5),(1399,2,6),(3485,2,7),(2984,2,8),(2819,2,9),(1473,2,10),(2673,2,11),(3055,2,12),(0x1f3279,2,49),(1104,3,3),(2189,3,4),(2519,3,5),(2195,3,6),(2467,3,7),(2574,3,8),(2559,3,9),(2133,3,10),(2425,3,11),(0x3a4b99,3,12),(0x3fd34,3,55),(0x3c9ea,3,57),(1471,4,4),(3020,4,5),(2900,4,6),(1026,4,7),(887,4,8),(960,4,9),(2630,4,10),(2188,4,11),(1812,4,12),(0x371ea9,4,49),(936,5,5),(1842,5,6),(2752,5,7),(3073,5,8),(2630,5,9),(1798,5,10),(2502,5,11),(2396,5,12),(695,6,6),(3092,6,7),(3581,6,8),(3178,6,9),(1544,6,10),(2468,6,11),(2744,6,12),(0x99770,6,50),(0x5a6cf,6,51),(0x31502,6,57),(1237,7,7),(1137,7,8),(1932,7,9),(3114,7,10),(2080,7,11),(2770,7,12),(832,8,8),(1425,8,9),(4127,8,10),(2011,8,11),(1748,8,12),(818,9,9),(3898,9,10),(1862,9,11),(2423,9,12),(694,10,10),(2602,10,11),(2182,10,12),(1311,11,11),(2546,11,12),(1131,12,12),(0x294947,12,36),(5824,12,39),(0x20db19,12,50),(43510,12,57),(0x1d1e9,14,50),(0x71bfe,15,49),(0x27642,20,36),(9690,21,49),(0x420a0,24,36),(12885,24,39),(1012,24,57),(0x65644,25,49),(0x7d162,25,50),(0x72dda,25,53),(0x51d56,26,49),(0x1a4d5,29,57),(0xbc07a,32,36),(0x25c7d,32,43),(0x2e4ff,32,46),(0x4e81a,32,49),(0x188e7,32,50),(77152,32,58),(0x23b50,32,59),(0x173bca,33,36),(41354,33,39),(0x57a08,33,49),(38360,33,50),(0x9ec0e,33,51),(0x20682,33,57),(0xdb884,35,53),(34633,35,58),(0x43dbe,36,43),(0x2a621a,36,46),(0x229de6,36,53),(0x45576f,36,55),(0x11fa59,36,60),(1128,39,39),(28748,39,46),(41840,39,53),(91024,39,55),(0x29064,43,43),(0x35c99,43,46),(0x243da,43,55),(0x51a76,46,55),(0x636c1,47,51),(0x2bdcc,48,49),(0x52638,49,53),(0x41211,49,55),(0xb1de5,50,52),(0x12b5c9,50,53),(0x12a32f,50,57),(0xc5335,50,60),(0x2a7a0,51,53),(0x9c271,51,55),(0x675c0,51,60),(0x9d4f0,53,57),(0x1a4cbe,55,57),(0x10aced,55,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(45650,![0,1,-1,-1,1,4,-4,-2,1,-1,0,-2,-3]),(814,![6,30,12,0,40,-4,-16,-1,-25,-29,-24,28,24]),(210,![22,21,29,6,-31,21,31,-23,-40,-32,37,-10,-3]),(786,![36,25,-40,31,11,-31,9,5,6,-6,12,5,-36]),(41,![27,1,8,7,-10,-5,-27,36,-2,-9,-4,-40,17]),(850,![14,8,9,0,-20,-18,40,-19,-4,0,25,4,5]),(151,![40,40,-30,-3,21,-23,-25,7,-3,-20,13,-1,36]),(55463,![1,0,-3,0,2,0,0,-4,4,-1,1,1,-4]),(181,![5,-5,-31,-1,24,-1,-1,-40,36,-6,10,13,-37]),(487,![8,-40,-9,-4,-6,-23,-10,10,6,10,12,6,9])]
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
theorem conclusion : AffineWireTree.Solves t7851 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7851

namespace W113Vega13.C00.N7852
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7852
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7852.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x21215b307d3f2113988c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1165c8a669710e4be362,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b021e3514332331142f052e02271423021e121902160215280a3c19]⟩,⟨2,0x78b383816522e9521ba,0x1000210101100,[.raw 2 0x1ff775f 22 0x13c02012a01290128012701261421461d141a01af11]⟩,⟨2,0x3d4f94494b4f7a086224,0x1000120101100,[.raw 2 0x1fdf75f 17 0x13c02053b0533022102200219040d0a0d]⟩,⟨2,0x1b7dd1bff060e990324,0x1010210101100,[.raw 2 0x1df775f 8 0x13c020a04013a02]⟩,⟨2,0x14407cc1a4b4af727380,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x13c0205333c230620021e0e1d021c041a021602150413040d2d17]⟩,⟨2,0x59ff35c80c836671a1e,0x1210101110,[.raw 2 0x3f77757 8 0x13b020104012f02]⟩,⟨2,0xa0547dffa1f7b25c8e4,0x110101010112,[.raw 2 0x35dddd7 29 0x535052f052b02210220021d0219020e0a020a010f15013c0133013106]⟩,⟨2,0xd03f19034d4583b6c0a,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x254587fd575053e5dcde,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0xef4f5d2618192117d24,0x1110201010001,[.raw 2 0x15fddfd 8 0x12f02013b020104]⟩,⟨2,0x10d3db462cf171eb2536,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13702012c022404]⟩,⟨2,0x189e8240b00d2374d3e,0x111001210011,[.raw 2 0x357ddf5 27 0x5333c230620021e0e1d021c041a021602150413040d2d17013c02]⟩,⟨2,0x9c5ee68a64137c4b5a0,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013c02]⟩,⟨2,0x27e4d166f6fdeb6df6a,0x110010000102,[.raw 2 0x35f7fdf 21 0x13902053c0a310221021d02170214021314010f11]⟩,⟨2,0x11311e81f59eb14acde,0x110010000112,[.raw 2 0x35f7fd7 29 0x13002193c0f353c31052f042102200c1d0a1708140413061204115519]⟩,⟨2,0x16f375d2810e6d733754,0x1001010101002,[.raw 2 0x1f7777f 29 0x13c01330131060535052f052b02210220021d0219020e0a020a010f15]⟩,⟨2,0x3f6b03588aff19e0e18,0x110010001102,[.raw 2 0x35f7f5f 25 0x13901320131060a3c0531052b061d021902150a0c0a010a11]⟩,⟨2,0x16327f094f9b319a1e4c,0x210010000111,[.raw 2 0x3df7fd5 12 0x13002013601320131020c08]⟩,⟨2,0x644a4216bc4e0d6026c,0x111201010001,[.raw 2 0x357ddfd 25 0xf3b19391931192f01261e1d041c041b04185513013c020104]⟩,⟨2,0xd5066d9b8c243fe564,0x1010101102,[.raw 2 0x3f7775f 12 0x13b0131013006012f020104]⟩,⟨2,0x1ad9519fde11b9d4192,0x1010010101102,[.raw 2 0x1df775f 12 0x13c01310130020a08013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7852.length) := [(0x7e99cf7e0cc6560a20c8,1,15),(0x121407db1706fdf24bc0,1,16),(0x82944a1a4e55a9a423b0,1,17),(0x1a7fb3f4c544d5000ec,1,20),(0x19e98a05a524ac80c9d4,1,22),(0x964ed0447b30579737c,1,38),(0x142afef6cf67513cec6,2,39),(0x27b2edf7a69b7b00424,6,39),(0x100753bc548646bc486c,12,26),(0xaddabd48f07047094494,13,48),(0x84ce345227906ea1babc,13,49),(0x1848549db1e0723170e8,13,50),(0x2238aedab6ab6de98d68,14,14),(0x58286ed762b08b58e0a2,15,48),(0x93b0bc340098c6e0deec,15,49),(0x45566ee54a9990a586e2,16,50),(0xd2f510770c3a0ec7c4,17,25),(0x7069bc8037cec9ffde8,17,29),(0x26c80d5c570f8ef56692,17,54),(0x1a1fc40380111c80e360,18,52),(0xe0f2503d4f7e380a4e4,19,43),(0x1f5de6de59be4da3a54c,21,29),(0x1c921a945164ef250dc,21,53),(0x43c0924f809e822f40a4,21,60),(0x5885c3a22cf2a5a40a5c,24,35),(0x555c22accfad254d4cd4,24,46),(0x9a2ce44201e436b9870,25,46),(0x77561b5f0c1b38038d68,25,52),(0x10ee6f70853cd6a04610,25,59),(0x6824ffbef61a7b8732aa,26,49),(0x1770715b8eeec2d8f484,29,29),(0x49727e913f889b1a62cc,29,54),(0xd5ace890fe13d6edd10,30,33),(0x12ffa153f1d511c839dc,30,49),(0x3154c22d1fd3102ad10e,30,52),(0xdf0799ba666697b341c,30,60),(0xc471f2663319a48f95a,31,49),(0x6b3208ab823c3a06c62,31,50),(0x1518b4fedcbbe469de7c,31,57),(0x4ca27033c0f4c336da0,32,39),(0x5bc3c901dbca72b41a92,32,46),(0x150c2055b1e5233caf6,33,39),(0x225ba9b640fd8acae99a,33,44),(0x13cffb4d3f74c47cec6,33,47),(0x37150a6c9905346eae16,33,49),(0x5ace70ca2d8285d09e6,33,57),(0xa6529b2af07606f0ae2,38,60),(0x6ae6a5f4ffe5bbe7ae9,39,52),(0x7ab9d046774024b60,39,53),(0x5a86954e9d1b2e78365,39,55),(0x16eb2fcc83c59a9ddd7,39,60),(0xd360a6e7e34b91cf506,40,49),(0x1d7afdc8a73d88d0cbb,40,50),(0xa883bc30591d7d5b01,40,52),(0x5a06e4a1ee983e9883a,40,57),(0x6755c002156f258adb8,41,49),(0x3797131050e91af203f,41,60),(0x60e76b8383cb4e85cc,42,53),(0x6ae46f77976ba18b3e74,43,43),(0x42c80f96e8d400563a60,43,46),(0xc37818a134de41096bd2,44,52),(0xb39aa8689dd82bbb0cdc,46,53),(0xf44e3982063a6b3e49f,49,52),(0x20cbc942603de326a137,50,50),(0xa93b3a3e618016fa7da,50,51),(0xe180aecc587784841d4,51,52),(0x5cfb326b9ea4d98324b3,51,55),(0x27527499b3f9f4e6ad78,53,53),(0xd06e353a6c58f2b79088,53,59),(0x21e2f0ada225fb528f49,54,59)]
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
theorem conclusion : AffineWireTree.Solves t7852 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7852

namespace W113Vega13.C00.N7855
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7855
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7855.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1b28f,0x1211011000011,[.raw 2 0x1d75ff5 30 0x7d3b7d3a01e1337d3001e12f012a05280e275a195a0e0a0d05d517012b02]⟩,⟨2,11664,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x49ed9,0x200100111100,[.raw 2 0x3fdf55f 30 0x12b027d3b7d3a01e1337d3001e12f012a05280e275a195a0e0a0d05d517]⟩,⟨2,35477,0x1011011200011,[.raw 2 0x1d75ff5 33 0x2933a1935193419334b2f02c52e192d072903270a1d01a019641504bf19012b02]⟩,⟨2,25781,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13702012c022404]⟩,⟨2,49992,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137022404012c02]⟩,⟨2,0x238aa,0x1001010110002,[.raw 2 0x1f775ff 12 0x12d02013b0135012e020608]⟩,⟨2,0x29075,0x110101001112,[.raw 2 0x35ddf57 12 0x13b0135012e020608012d02]⟩,⟨2,71401,0x210010000111,[.raw 2 0x3df7fd5 26 0x13002643b32394b3632314b2f192d642b032807271418029315]⟩,⟨2,11050,0x21010101110,[.raw 2 0x3f77757 6 0x13402012f02]⟩,⟨2,14405,0x1101001011012,[.raw 2 0x177dd77 12 0x13b020135012e012d020608]⟩,⟨2,52543,0x1120101010001,[.raw 2 0x17dddfd 6 0x12f02013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7855.length) := [(3957,0,0),(8964,0,1),(9195,0,2),(7026,0,3),(9215,0,4),(9816,0,5),(7663,0,6),(9115,0,7),(7571,0,8),(8836,0,9),(7193,0,10),(7600,0,11),(8284,0,12),(4092,1,1),(8121,1,2),(9246,1,3),(8271,1,4),(7752,1,5),(8857,1,6),(8103,1,7),(8959,1,8),(8266,1,9),(9105,1,10),(8938,1,11),(8564,1,12),(4390,2,2),(9711,2,3),(7865,2,4),(7050,2,5),(9268,2,6),(7768,2,7),(9128,2,8),(8626,2,9),(9124,2,10),(9129,2,11),(8743,2,12),(0x1ba223,2,57),(3766,3,3),(8044,3,4),(9903,3,5),(8053,3,6),(9325,3,7),(7831,3,8),(9157,3,9),(7519,3,10),(7906,3,11),(8652,3,12),(4818,4,4),(8728,4,5),(8010,4,6),(8484,4,7),(8164,4,8),(8083,4,9),(8217,4,10),(8104,4,11),(8215,4,12),(0x670f8,4,49),(3764,5,5),(8733,5,6),(7952,5,7),(9087,5,8),(7459,5,9),(9769,5,10),(8986,5,11),(8633,5,12),(4370,6,6),(8642,6,7),(8524,6,8),(9167,6,9),(8126,6,10),(8557,6,11),(8411,6,12),(0x5573d9,6,46),(0x1bf2cb,6,58),(4113,7,7),(8811,7,8),(7975,7,9),(9192,7,10),(8803,7,11),(8683,7,12),(4194,8,8),(9011,8,9),(8081,8,10),(8406,8,11),(8402,8,12),(4351,9,9),(8938,9,10),(9007,9,11),(8568,9,12),(3920,10,10),(8107,10,11),(8457,10,12),(0x9fbb0,10,49),(4237,11,11),(8444,11,12),(4382,12,12),(0x9b1a5,12,43),(0xefe64,12,51),(0x13dabe,12,57),(0x9bd97,12,59),(0x2d214,14,51),(0x5b117,14,58),(0x54c64,16,53),(41113,24,25),(0x74123,24,35),(9776,24,39),(37878,24,46),(0x615fb,24,58),(24629,25,29),(64229,25,57),(0x1949a2,29,36),(0x3b90e,29,44),(0x5164c,29,50),(0x29caa,29,51),(48477,29,53),(0x2c158,29,54),(82953,29,57),(0x296d4,29,58),(0x1e22c,29,59),(36628,30,53),(0x4a861,31,53),(0x5fa84,32,36),(0x3e541,32,46),(0x33da8,32,51),(47822,32,53),(0x4441e,32,57),(0x2f924,32,59),(16270,33,46),(12719,33,58),(77801,36,53),(0x4d0296,36,55),(47,39,39),(59625,39,50),(46748,39,53),(11915,39,59),(7857,40,53),(0x23dea0,43,46),(0x75aeb,43,57),(49914,45,49),(0xacd8f,46,50),(90396,46,52),(0x1127b6,46,53),(0x15d460,46,55),(79766,47,53),(0x4bed0,47,57),(0x26efb,47,58),(0x4abca,48,58),(0x5ebc0,48,59),(0x84d48,49,50),(0x99605,49,51),(0x8169b,49,52),(0x3999c,49,55),(0x1302eb,49,57),(0x93504,50,53),(0xa581b,50,58),(0xef729,50,59),(0x529ce,51,52),(0x201859,51,55),(0x2eef1,53,53),(0x2e2f0,53,58),(0x23df7,54,57),(0x4c1f0,54,58),(0xaa135,55,57),(0x1a0c6,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(21011,![0,2,-2,-1,4,2,-3,0,-2,-3,3,-1,2]),(1616,![10,-4,11,14,-5,-25,-14,3,0,-11,-4,18,40]),(1467,![7,-4,-40,-4,22,29,-25,15,-10,-31,9,-12,0]),(1010,![39,-21,-27,38,4,-40,13,-22,18,-18,29,17,3]),(5513,![1,-1,3,4,-2,1,-2,1,-2,-1,-1,-2,3]),(23,![12,-8,27,40,-16,8,-16,9,-20,-9,-5,-21,28])]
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
theorem conclusion : AffineWireTree.Solves t7855 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7855

namespace W113Vega13.C00.N7858
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7858
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7858.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1e6f90ea7c9eff30f74046,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x95e5b12024fab0901b7d0,0x1000210101100,[.raw 2 0x1ff775f 22 0x13d02012a01290128012701261421461d141a01af11]⟩,⟨2,0x218eb5d802da4b9aabd1c2,0x1000120101100,[.raw 2 0x1fdf75f 23 0x13d02053c14330530052b01260821021d0a19020d1e13]⟩,⟨2,0x933de40ab44d180527536,0x1011011200011,[.raw 2 0x1d75ff5 31 0x193b02933a1933322f02ac2e082902270a1d0196190a16641504bf17012b02]⟩,⟨2,0x527a3407aaf39da4e3f92,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1dbf467c890abe9861618,0x21010101110,[.raw 2 0x3f77757 6 0x13402012f02]⟩,⟨2,0x71ec96538e062df956a28,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13d020533052c1e230820081d021a021904160413020d1e15]⟩,⟨2,0x1df8f6e91ea0a50d65a64a,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x7e01e7f80ef146583b5c0,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13702012c022404]⟩,⟨2,0x24c95e6c46883c0e94ab2,0x210010000111,[.raw 2 0x3df7fd5 10 0x130020136020c020306]⟩,⟨2,0xa573412992f7db0e12e6a,0x210010001111,[.raw 2 0x3df7f55 10 0x1300203040136020c04]⟩,⟨2,0x12634cc6d4e6afedd0066,0x110010000121,[.raw 2 0x35f7fdd 6 0x13002013902]⟩,⟨2,0x65451f58c3cd9153033fc,0x1110010000112,[.raw 2 0x15f7fd7 31 0x130020c04143c0539053819361e352831052e142b0221021d041702123219]⟩,⟨2,0x3c97de0221c20353d09be,0x1120101010001,[.raw 2 0x17dddfd 6 0x12f02013402]⟩,⟨2,0x8bb89da1f0962023740b0,0x1001010101002,[.raw 2 0x1f7777f 27 0x13d0133013106053b0530052f0421021d021902110a020a010f13]⟩,⟨2,0xf927fb5572158c53cb474,0x110101010112,[.raw 2 0x35dddd7 27 0x53b0530052f0421021d021902110a020a010f13013d0133013106]⟩,⟨2,0x27c42402248cbb1ad440c,0x110121000011,[.raw 2 0x35ddff5 8 0x12c022404013702]⟩,⟨2,0x80a639577365535993f70,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013d02]⟩,⟨2,0x2973c9844ca2432d1d890,0x100101210001,[.raw 2 0x37dddfd 14 0x136013101300224080134020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7858.length) := [(0x26a10d927992b7915a8e28,1,14),(0x40f529e42f67d1e69d15a,1,38),(0x59e02a501b4cf55df221e,1,39),(0x6d08f3e3b31d81f11770a,2,39),(0x4cb7791ea7d09fe98da322,13,48),(0x57c335180bc3d0daa64932,13,49),(0x3c743cd5ec65a20f6de306,13,58),(0x11f6a82b7105025adbaae8,14,14),(0x1a8c515ede0fb25b7a000,14,39),(0x166100368e612b4a35c56,14,48),(0x15795bf7fbe6b7ffa51e24,15,48),(0x3ae100bcbc2e0958e329d2,15,49),(0x15aaf7fbb99a6d70f10514,16,50),(0x82bbe7631bd2e68e0d560,16,55),(0x19bc6727700e9585e27f7c,17,29),(0x7110d79d5ad6a3b823cec,17,57),(0x2b48536bfd7928968efcd4,19,55),(0x7863aa5baf57d0c403cb8,20,25),(0x1c4625cc580f069969af2c,20,61),(0xd5f1f80656282a95a92f4,21,29),(0x1fa34261183cff86e7c44e,21,57),(0x159138c2ab67eab960d912,22,43),(0x2a3de40fd8f39e2e578f9c,22,48),(0x12efc23de57e8d4275de34,22,60),(0xe192872bbe2bd5c8b0bd0,22,61),(0x14265289c1b4c361b8fe82,23,49),(0x97d0b76c8c228c4884ffc,24,35),(0x46179105c1b76e8d14b3f6,24,46),(0x196410ad07ed759f6d7762,24,49),(0x2b8c00be1bbc0d2678376,24,61),(0x2d56bbd3e1a7a8e188715c,25,46),(0x1f59edbfd4b2b6d126b5d4,25,49),(0x21eef98ae9ea08958bc868,25,52),(0x2a74d20c2bceeacd65777a,26,49),(0x16ef7cccd60656eeca15fe,26,51),(0x1451a56301ab61545c3db8,29,29),(0x4fd3e1e26319b3efe8744,29,32),(0x61210e1ff1ea33e31d1f2,29,46),(0x49b3208a10d088ec855e,29,53),(0x1b0f3cfbac264bdd42be28,29,54),(0x1815e4e676770d1a4f9bc,29,59),(0xb3cc8d934ca5491a369f6,30,46),(0x23b7b4908ffeac0c6bbea,32,39),(0x53bd9ea973c9376480a430,32,46),(0x1d085f4071a57b77fd6ffa,32,57),(0xf8261a6cea1d408f3cd7a,32,60),(0x1356eac8e221dcbb3a53a,33,39),(0x5c6c0692ad6ae4be83b22,33,46),(0xb1ab704bcaad6a409b32,33,47),(0x1d38a644c07671168062,38,43),(0xf51871397bbf1e1c2c5f,38,46),(0x6049bc071b60811457a34,38,48),(0x9b9cd595fca64decceac3,38,61),(0x43e5ee0dc0d45972eda7c,39,52),(0x97055e40afa9f2f51f6d,39,55),(0x394856375494f84eb0164,39,57),(0x109f3920b271f73e58756,40,48),(0x177acb61ffc7c90ce1eef,40,49),(0x3c742995c58579b603a85,40,60),(0x478bd3c84e9bf1eeb0f56,41,43),(0x82131cad8dfc23b0775c,41,46),(0x3645fe666c640a0e5ef73,41,49),(0x41f2dd9a8da79fe6b1b3,41,60),(0xa9919bd5a01c5e75c4bc,42,43),(0x5a7af3f8791d3a1a075d8,42,53),(0xb201bb6c320a1730be91,43,47),(0x1b9e3c097ef290b0a63ed2,51,52),(0x8fc5e1a5386b3f45e0a15,52,54),(0x2ae3a2288b3b21c2343c0c,53,53),(0x2edb19953e1927a7d3ce6,58,58),(0x363dcb6d6bd426ff77c7d,59,59),(0x38d33e18abfc4e3e99d972,59,60),(0x38f2676c9932d7f1ac7a8a,60,60)]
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
theorem conclusion : AffineWireTree.Solves t7858 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7858

namespace W113Vega13.C00.N7859
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7859
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7859.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1625ac3def782304,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xd6858022c6b6428,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x646acbfa9c6df60,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x113a71343b4085a4,0x1011011200011,[.raw 2 0x1d75ff5 31 0x193b02933a1933322f02ac2e082902270a1d0196190a16641504bf17012b02]⟩,⟨2,0x399af1122c949a0,0x100100211100,[.raw 2 0x37dfd5f 31 0x12b02193b02933a1933322f02ac2e082902270a1d0196190a16641504bf17]⟩,⟨2,0x378016782d86a14,0x1002110101100,[.raw 2 0x1fd775f 6 0x13802013d02]⟩,⟨2,0x1fa3ec3a09c1ca68,0x1020110101100,[.raw 2 0x1fd775f 17 0x13b013a0137012e0224020c020d013d02]⟩,⟨2,0x121115e3a9e5a674,0x1001010121100,[.raw 2 0x1f7775f 8 0x13702013d022404]⟩,⟨2,0x654fdb998edbd40,0x210010000111,[.raw 2 0x3df7fd5 10 0x130020136020c020306]⟩,⟨2,0xe3c829e64d257e4,0x110020000111,[.raw 2 0x35fffd5 12 0x13002013a01370136022408]⟩,⟨2,0xe862a17bc209134,0x110010001112,[.raw 2 0x35f7f57 14 0x130020304013601350131020c08]⟩,⟨2,0x80116ea41841cbc,0x1120101010001,[.raw 2 0x17dddfd 6 0x12f02013402]⟩,⟨2,0x1617bd55d3cb851c,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x1092175d7924c5b8,0x110101020011,[.raw 2 0x35ddff5 8 0x13d022404013702]⟩,⟨2,0x9427ae1147aecb8,0x110201010011,[.raw 2 0x35fddf5 8 0x13d022404013802]⟩,⟨2,0x3b3a7fcfb5271c0,0x1001010210011,[.raw 2 0x1f77df5 10 0x12d020104012e020604]⟩,⟨2,0x26a792429308058,0x121001010011,[.raw 2 0x377ddf5 17 0x13d02013b013a0137012e0224020c020d]⟩,⟨2,0x4422f423fc8ca6c,0x1121001010011,[.raw 2 0x177ddf5 17 0x13d020c04013c013b0137012e0224020b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7859.length) := [(0x5ed1f46d5f61688,1,13),(0x2149b61697d5ecc8,2,39),(0x5944466a592a6cd0,6,46),(0x991dade028d823f0,10,36),(0x563ca0c674f023c8,12,16),(0x397c6fbcce4ea420,12,25),(0x27bd753a71af0860,12,47),(0x14bd8334434a802c,13,48),(0x593a4c414d6886c,13,49),(0x380b6213f1dbc2d4,14,48),(0x52a639d19bfc108,15,36),(0x52c10f9c57e0a238,15,48),(0x869ca36a8181df28,15,49),(0x2e07731cf9dae238,16,36),(0x10624808216fed64,16,43),(0xb13e79b77f80c3c,16,48),(0x35a48c6b4bbcc74,17,60),(0x7333f040012287c8,20,36),(0x9ff781c224e2158,20,49),(0x3be935480c3880d4,21,60),(0xbde3a133e4ce864,22,49),(0x7e3663efd02ddec,24,48),(0x3359aff1ee24a384,24,49),(0x3da9c9e016e7b164,24,51),(0x1a3d2c552b8db5f4,24,60),(0x17bd09c9ba173164,25,46),(0x6a0135cb1491f354,25,49),(0x86ea6cf2e4cc2648,25,53),(0x5a9f138d4b60869c,25,57),(0x628b12e9ef708bc,25,58),(0x47c6bef4a85510e4,26,48),(0x4ea776388b93f3b6,26,49),(0x15aca45ca6bb4b98,29,29),(0x6ad6eaafc09017ac,29,60),(0x342a69e26e5b004,32,43),(0x38969bb4d1a636c8,32,60),(0x33ef9e0cb105e220,33,36),(0xb2d263cb1edda18,33,46),(0x764d25600310544,33,47),(0x10d20b3ae75bd00,33,51),(0x70c083e4209694c,33,60),(0x9202f2ed8810b2a8,35,53),(0x31774484fa415fc50,36,46),(0x108d06b7eae05b8fc,36,52),(0x3b6676ca51652244,36,53),(0x21f44745884a66330,36,55),(0x6ea6141240f60dbc,36,58),(0x5bf8080bf6b5cd5,38,49),(0xe0192f3d25f06c8,39,52),(0x3231821a895171e,39,53),(0x4e8c738136fddee,39,55),(0x666f879124fdf3a,39,57),(0x2800926804024d2,43,46),(0xe0312e2c7c59ab6c,43,52),(0x87b5ddaf1eb762fc,43,61),(0x14ab1270a1292ae6,46,54),(0xceaf98e64a22ba8,47,50),(0x5c21591604d39410,47,53),(0xc423391cc33ef750,47,57),(0xa04580bcbdd824b8,48,55),(0x16937e8e1d29a74c0,48,58),(0x993ee16a9af6b30,49,53),(0x33fbfd6258f8b3ed,49,55),(0x335aad4507bb533c,49,58),(0x5b9d5317981ab570,51,53),(0x2afc4710005f040,51,55),(0x5b527d4842b2c964,51,61),(0x2c4c5f0ff5dc7c42,52,60),(0x1e40a67973365ca8,53,54),(0x1366c5d74b7dc7cc4,55,56),(0x1b9f8065ce8591c4,56,59),(0x9dfdcc13f66dffd4,58,58),(0x4b33d48e1d8e3024,59,59),(0x5fea1913a27a37bc,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t7859 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7859

namespace W113Vega13.C00.N7864
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7864
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7864.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x1545ae1b49f79454e4c07a,0x1001010121000,[.raw 2 0x1f7777f 21 0x140020a3c053b0a21021d021b02190215020d1911]⟩,⟨2,0x8b955d9a700d346a10114,0x1001020111000,[.raw 2 0x1f7f57f 23 0x140021e3c1e3b01290a21241f021d0a1b0c190c0e7313]⟩,⟨2,0x2f9a7a464b633b6cac842,0x1200100111100,[.raw 2 0x1fdf55f 8 0x13c020304012c02]⟩,⟨2,0xcdd7ab74dfb02df037b30,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b02013c013a012c06]⟩,⟨2,0x1508489f5505a54ec9f42,0x1011011200011,[.raw 2 0x1d75ff5 31 0x193b02933a1933322f02ac2e082902270a1d0196190a16641504bf17012b02]⟩,⟨2,0x16a82a4391267487cbb6fc,0x1001010211000,[.raw 2 0x1f77d7f 31 0x14002193c32353231323001962e032a022728210a1d32190a136406019619]⟩,⟨2,0x553260ccf519b3e8deee4,0x1011011020011,[.raw 2 0x1d75ff5 10 0x13f013e013506012b02]⟩,⟨2,0xee4cf1597845f603de114,0x100100211100,[.raw 2 0x37dfd5f 31 0x12b02193b02933a1933322f02ac2e082902270a1d0196190a16641504bf17]⟩,⟨2,0x1a250afbe057303d0d61c4,0x210010001111,[.raw 2 0x3df7f55 12 0x130020304013c013a013606]⟩,⟨2,0x4b5014a1eb50b0431136,0x210010000111,[.raw 2 0x3df7fd5 12 0x13002013c013a0136020308]⟩,⟨2,0x5658447a88dabe96bf128,0x110010000121,[.raw 2 0x35f7fdd 6 0x13002013902]⟩,⟨2,0x74665b06d0001a264afae,0x110010001112,[.raw 2 0x35f7f57 16 0x130020304013c013a0136013501310a]⟩,⟨2,0x302a762fb3333171c6d70,0x1011010200011,[.raw 2 0x1d77ff5 23 0x23c013b023a013901350233013102230211012b020604]⟩,⟨2,0x15b8adb0b96c4bba85428,0x1010121110,[.raw 2 0x3f77757 10 0x13d0139013006012f02]⟩,⟨2,0xa45e250b1648fa30d6f44,0x100100121100,[.raw 2 0x37df75f 10 0x12b02013f013e013506]⟩,⟨2,0x8a38a52ab668d8942a6ba,0x20110101100,[.raw 2 0x3fd775f 8 0x13b020304013f02]⟩,⟨2,0x2260b22beebd403e83848,0x1110010000112,[.raw 2 0x15f7fd7 16 0x13c013a013006013601350131020308]⟩,⟨2,0x62cfadae2f5abfc62b0e,0x110121000111,[.raw 2 0x35ddfd5 23 0x1e3c1e3b01290a21241f021d0a1b0c190c0e7313014002]⟩,⟨2,0x36ec18bd2cb2ac2e5eae4,0x1001010210011,[.raw 2 0x1f77df5 27 0x14400a3f053c0f350a330a241422061a0a1904133215012e020604]⟩,⟨2,0x49e5fe46f5c524443da8e,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x12d020132020604]⟩,⟨2,0x4105ac2da047d94324aca,0x1011010200001,[.raw 2 0x1d77ffd 20 0x13c013b013a013301310a01390130012b020608]⟩,⟨2,0x4052a34940e0741f73e72,0x110010200101,[.raw 2 0x35f7fdd 37 0x1fa3e7d3c05a33b7d3608b33110e63001fa2e03a92b162a1628062602ac230cd919013902]⟩,⟨2,0xce272429784a156a0b60,0x1100101210001,[.raw 2 0x17dddfd 12 0x13c0131012c022408013402]⟩,⟨2,0x146b6c307a3ed5f2f87a8,0x110101200101,[.raw 2 0x35ddfdd 36 0x233c1e3b46364b35019b316930232f7d2e042a0c21061f01dc0601be1901400139013006]⟩,⟨2,0x64e554c5935fabc798af6,0x1110101020001,[.raw 2 0x15ddffd 10 0x12f02013d0139013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7864.length) := [(0x749fe9b88dd2cf72398b0,2,39),(0x39c6734cfc24f906d9202,6,39),(0x4b541fb6c237e5da2d8856,13,58),(0xc8406ecae9138be487370,14,29),(0x244bb2b03897afcd6942e,14,39),(0x30de76530daa6c69198bea,14,51),(0x19f1e24327f4d52cedd68c,15,58),(0x481b53aadf0022db7a9d8,16,33),(0x1a0b80ba8a888908e1cd00,16,50),(0x1a3eecee4a214b1663d0a2,16,64),(0x5044a462ec0035c7cc732,17,39),(0x2421d758790e2706596e5e,17,60),(0x15169039048dd2a79ad84a,19,60),(0x4d17d4819cf5aea7d2dfe,19,63),(0x66fb937402b5abeb4f1a0,20,25),(0x2087ac4b43dfd5801a680,20,60),(0x1294493ab6d4035c66f796,21,53),(0x86a832a4b09b66dd2ece8,21,57),(0x413c4462b1f037db2dbc0,22,36),(0x30f697581749576cc6af9e,22,53),(0x10b0cbdc19bc6d4660d02c,23,49),(0xdc2d653b5cbbdc477b890,24,46),(0xc08d4c55c48b48293a6a4,24,48),(0xe60460b72095cc4b8244e,24,51),(0x15d27c35601aef6e687050,25,29),(0x44116d3b95b694de0af0f6,25,52),(0x4b90f6b49e7c8dc545f24,25,53),(0x2822ebbcc885fc9f7e7bfa,25,56),(0x1dfd9f4f986c0ea97b2a16,25,57),(0x2df1e85744a7de9a05dc4a,25,58),(0x3c0d40b7a62a499988e574,26,60),(0xed868247850fe288e00cc,27,48),(0x281ece02514b97f7067e24,29,29),(0x556cbccfd3adf9579a5210,29,60),(0x1d006e317aa4af5e35fa4,29,63),(0x17ba1b2985eb9c297d1bec,30,46),(0xc84098fbf2a63040571a,30,49),(0xb9d8f672a27b3806fd3ba,30,58),(0x10bfc88ad7b3bf0c1902c4,32,46),(0x11e5f1626efbb41736f84a,32,49),(0x661c2ca571f1138024b4e,32,57),(0x92c43b52b070e8a2aa86,33,39),(0x3c60a7c532f757aa807bdc,33,46),(0x10939cf416b2dc2350e788,33,49),(0x3d3b5490611a141e627266,33,58),(0xa8e9e4a15ba7d6d5bb035,38,46),(0x6cef4447899e36743673f,38,49),(0x40c3ef1edbc8b29244c36,38,51),(0x45d59ae74c69541b9d950,38,57),(0x7c265e0f4b3f0c04c9bd,38,58),(0xe92fe0ac0baa0a271e40f,39,53),(0x190f5a9de275219b57e01,39,57),(0x3e3a55920ce94d89fee84,39,61),(0x47c99de7e10608435827c,40,48),(0x6772f74713af7e9ef589a,40,53),(0x38c92ab68152d8ec4889c,40,58),(0x44ebcd0cd49b5a4c758a7,40,64),(0x75699479bf2a72584c4db,41,46),(0xd62d5a8337fae8d4d97de,41,49),(0xaa9109d457b90b6e150a0,41,53),(0x40589ab21326851dea6f2,41,57),(0x962583faf78bbe8bc2fd,41,64),(0x1d1c53e3c58065028fd40,51,53),(0x4130ff6275582cbc6d89b,51,59),(0x3481d6a5adb5df509b3145,52,53),(0x8539cf2c70cab311b17af,52,59),(0x7faa01bdce192a258895b7,60,63)]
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
theorem conclusion : AffineWireTree.Solves t7864 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7864

namespace W113Vega13.C00.N7865
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7865
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7865.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x7ef10901fa87bd4ee148,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020140020304]⟩,⟨2,0x1ca4623fd80c0fccd1bc,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304014002]⟩,⟨2,0x88772466a5f697362af8,0x1011011020011,[.raw 2 0x1d75ff5 10 0x13f013e013506012b02]⟩,⟨2,0xe924a14a9766b60def84,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b02013c013a012c06]⟩,⟨2,0x10542af619457b3a28608,0x110101001112,[.raw 2 0x35ddf57 8 0x140020304012d02]⟩,⟨2,0xd74f9213f76231cded7c,0x1001010111200,[.raw 2 0x1f7757f 6 0x13702014002]⟩,⟨2,0xe16c0b7310d7458f2d4,0x110101000112,[.raw 2 0x35ddfd7 8 0x14002012d020304]⟩,⟨2,0xa2cc62da969d0b3bc324,0x20110101100,[.raw 2 0x3fd775f 8 0x13b020304013f02]⟩,⟨2,0x888700ab1ff54c969a9c,0x1001010210001,[.raw 2 0x1f77dfd 17 0x12d020240013e01390132012e0223020d]⟩,⟨2,0x40979d96c1eed93fd8,0x1010121100,[.raw 2 0x3f7775f 8 0x13d02013f022404]⟩,⟨2,0x151ca73a08c297bf75f4,0x1010121110,[.raw 2 0x3f77757 10 0x13d0139013006012f02]⟩,⟨2,0x4ffc8414754d7ca1598,0x21010101110,[.raw 2 0x3f77757 6 0x13402012f02]⟩,⟨2,0x2fe2799ddc8655b4a800,0x210010000111,[.raw 2 0x3df7fd5 12 0x13002013c013a0136020308]⟩,⟨2,0x5b49a4acbaaad59ef3fc,0x210010001111,[.raw 2 0x3df7f55 12 0x130020304013c013a013606]⟩,⟨2,0x18cb1728c0195cadd9c4,0x110020000111,[.raw 2 0x35fffd5 28 0x1300203c23e643904290727042602de24281f461d6e186e1706b915]⟩,⟨2,0x358bb7950f8211560a34,0x110010000112,[.raw 2 0x35f7fd7 29 0x13002053b0a3905380f351e31052f0221021d04170214081202113219]⟩,⟨2,0x6efbc3850d8d65be237c,0x1120101010001,[.raw 2 0x17dddfd 6 0x12f02013402]⟩,⟨2,0x1f6f84b56540605c3ca4,0x1121001010011,[.raw 2 0x177ddf5 8 0x13f02013b020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7865.length) := [(0xf710b16e535cf1e3cc1c,13,49),(0x2713771cc1299ec2f10e4,13,58),(0x2ec4ca635acabe6d812dc,14,50),(0xa158f5c544f0041cd330,14,51),(0x138c68dbb819b46f58064,15,46),(0xff380c99c9ca8c8f7010,15,49),(0x127724a3d9e9b41a6e8f0,15,58),(0x705031d167acd5147fa0,16,53),(0x1a41312f1f78a7b8bb6e4,22,50),(0xcfe253ac919a09147de0,22,58),(0x65de2f1910fdb1f94d6c,22,61),(0x12ad9674554baac1d3798,23,46),(0x1831910efddda13adbb00,24,49),(0xa3bd5e0c0a97770e5878,24,58),(0x9c23f04f7db058075d9c,24,60),(0x48b9a2e2599028ad52c0,24,63),(0x7eb1239fdfdb5e0bec40,25,25),(0x770359b9d49470782438,25,35),(0x24e0aed8d54e3ca3707e8,25,49),(0x2d1726e838234fb531228,25,51),(0x225eb937be40c9f6939c8,25,52),(0x32a8c8a83940682b2e348,25,59),(0x288fea32c1cfb39de26,26,51),(0x222a735a0898e7b93dc,26,58),(0x1c264452bfd5f5347ac2c,26,60),(0x7de984dcbecdd13900a8,29,29),(0x3db833aec3b24c6d28d8,29,33),(0xe49e9e9768966b6626b8,31,46),(0xfe36902cbaa975fa35f4,32,43),(0x76db1e31bfc84278d0e0,32,46),(0xcc9d1e62c4c4ee3a092c,32,53),(0x1262052b8993d3a65148c,32,57),(0xd48484865a0fffcd5b54,33,46),(0x383e652a57911e21b3f0,33,50),(0x1c3d08630e9d744e94164,33,58),(0x4484c4a56b3c01119f28,35,53),(0xedbca5ab988de9845c04,36,59),(0x31d2a6d96a8065c8774f,38,51),(0x2ef9191ae8eb6ebb6dce,38,57),(0x166ba319c3681cbf734,39,39),(0x408d51c7a2fecec1212,39,43),(0x39700a6b1c3f6d23d0ba,39,53),(0x14488724191064293764,39,56),(0x101824752f1ed36bff66,39,57),(0x5907ba1115c49f963de0,39,61),(0x774935f18c56d85de32a,39,64),(0x136c3b84eda7affb44a4,40,46),(0x11e42c4be7033abc026,40,49),(0x16408689baa91f77bda4,40,58),(0xf2de8895ecb1b9f5a06,41,49),(0x3f919de2a55e6c29fc162,43,46),(0x11557bee374847a986fec,45,49),(0x2d7186a0bc883518bdeea,45,51),(0x2196126196a4a7e31e02c,46,50),(0x4a605d598655be1059478,46,59),(0x4d83b5edb3dcac673f476,46,61),(0x2fa11daddb71e0873a632,46,62),(0x8044c3f47a97db472528,47,47),(0x20f794fdc5017084fe388,48,53),(0x1cd2903d598a939b8c88c,49,61),(0x5a3a8d400cc61e15c8277,51,55),(0xb9870e71525aa3cf4e94,52,61),(0x23ab0ea73cb0a1e63a260,53,58),(0x850e660955594ed6470,55,55),(0x2ae202cac2349fd7afd28,55,57),(0x1b7ad1dfacd65ed8138c4,55,60),(0x102c48811f9d3bc0bff54,57,57),(0x193edf61fec7f5a2b8892,57,60),(0xc02a8072ea3f35395be2,57,62),(0x106ac22dfdadae70b1898,57,63),(0x10a6188fa33ec06a22a68,59,59),(0x15d090265af93266c11a4,60,60),(0x63d4d04b5228749fb6fa2,60,63),(0x10cbfc372fb569a59d4f0,63,63)]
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
theorem conclusion : AffineWireTree.Solves t7865 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7865

namespace W113Vega13.C00.N7866
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7866
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7866.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x8e1ad5d6dfe197f6babdaa,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137022404012c02]⟩,⟨2,0x12fa2e868da0264a4b90140,0x1010121110,[.raw 2 0x3f77757 10 0x13d0139013006012f02]⟩,⟨2,0xe7e5ce8c1df9ef46de3981e,0x210101100,[.raw 2 0x3ff775f 27 0x13f020f2f04210a1d021a0814041302120211020e060d140c2d17]⟩,⟨2,0x1f9a1e9ddf37ddfd07af44f6,0x120101100,[.raw 2 0x3fdf75f 22 0x13f0202290128012701261421141a0a0e3c0d01af11]⟩,⟨2,0x1b1cdb1548a83c63b0080228,0x1000210101100,[.raw 2 0x1ff775f 24 0x13f020c04012a01290128012701261421461d141a01af11]⟩,⟨2,0x354866acff55fd3d522f4b12,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xb9b67636d4d7b4aae1b182c,0x210101110,[.raw 2 0x3ff7757 40 0x13f0139013006193801963302933105a32f7d2e0428012601d21d0196183214321101960e079d19]⟩,⟨2,0x130a6af8643abfd19b28fdce,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c02013c0132013106]⟩,⟨2,0xc748b6097e9cf073854af4a,0x1010101102,[.raw 2 0x3f7775f 29 0x143f053d0538053314310f30041d02160211020e141501390130012f06]⟩,⟨2,0x2535cbc12728456a6b3421ee,0x110201100,[.raw 2 0x3fd7f5f 31 0x13f02323c19391931322f022701fa230a211a20281d38162413380d01f019]⟩,⟨2,0xc99cc1ee6a26288368cd92c,0x1011011200011,[.raw 2 0x1d75ff5 31 0x193b02933a1933322f02ac2e082902270a1d0196190a16641504bf17012b02]⟩,⟨2,0x1220dc30f902804f42caeeda,0x1001010101002,[.raw 2 0x1f7777f 29 0x13f01330131020c080a3c053508210220021d021b02190215020d1913]⟩,⟨2,0x6ece133bf543d72fe7db5f2,0x100200111100,[.raw 2 0x37ff55f 27 0x12b020f3f053b233a19381935192f0127121d0c19020e280c4117]⟩,⟨2,0x1f327101d35b4ce73e9a6d7e,0x1001010210001,[.raw 2 0x1f77dfd 12 0x12d0201390130012e020608]⟩,⟨2,0xe852038f28311b8a3670be,0x1011010200001,[.raw 2 0x1d77ffd 18 0x13b01330131020c0801390130012b020608]⟩,⟨2,0xcd0c723ea6175d9680517ae,0x1110101010002,[.raw 2 0x15dddff 27 0x12f02233f143905340a3319312330061d041a02160411040e1e17]⟩,⟨2,0xe5886de9f9ededc92daab12,0x1110201010001,[.raw 2 0x15fddfd 25 0x12f02233f143905340a330a30061d041a02140411040e1e15]⟩,⟨2,0x10b39a8292d448ebd84f37d8,0x1001010201011,[.raw 2 0x1f77f75 31 0x13f0139013301310130020c0c0a3c053b0a20021d021b02190215020d1911]⟩,⟨2,0x3663ba45c47ab1896754a12,0x1001010210011,[.raw 2 0x1f77df5 12 0x1390130012d06012e020604]⟩,⟨2,0x165fb385563694330a317e3e,0x110010000121,[.raw 2 0x35f7fdd 6 0x13002013902]⟩,⟨2,0xf1e194c41b9d3122a54a02c,0x1110010000112,[.raw 2 0x15f7fd7 36 0x130020c0401af3f0f390196310c21421d161c041b0c1a0219101708150213061101e61b]⟩,⟨2,0xb2777eadfa2bcbfa7fab3ac,0x110101010112,[.raw 2 0x35dddd7 29 0xa3c053508210220021d021b02190215020d1913013f01330131020c08]⟩,⟨2,0x6930d23f5e5fece4e82db1c,0x11010201110,[.raw 2 0x3d77f57 12 0x13402013c0131012c022408]⟩,⟨2,0xd70c2f4524dbe4e34f57114,0x1100101210001,[.raw 2 0x17dddfd 12 0x13c0131012c022408013402]⟩,⟨2,0x1277293f78eeb19fed38098,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7866.length) := [(0x4d330605406bf0adc67e3b04,13,58),(0x31e7199097a1756fced18db4,14,14),(0x13caf45ca2254b2300a902a8,14,29),(0x27d9293a90c2c67b0a59886,14,39),(0xc3bbafebf1cb245be09b454,16,50),(0x17b6e18da5e989cc01ecbe94,17,29),(0x80de2388f09e9362c91ee1a,17,57),(0x46d59bbf95136e73b7c0b372,17,60),(0x1598c451bf703c7bed3dd710,19,55),(0x181c0b0d3dc19528e694f76a,19,60),(0x4076b90949f86c8c5c00e842,20,59),(0x109e5ef05db9975012b1cca4,21,29),(0x22e5b05973b98133bebf42a,21,53),(0x606ec4a01ee8b851ee7673a,21,58),(0x1558e9eb3fce203f07ed99d4,21,63),(0x96c07a3ae133b5ce9b79e8c,22,25),(0xa6d042f6350c3d8b8b1e938,22,26),(0x238c9d27e1d96033ee24a6d2,22,50),(0x2ba5df0589d27c97ef3a389a,23,49),(0x8d5715a8d19927acfd429c,24,25),(0x38deb3606d2aa875d1f57ac8,24,35),(0xe69c53c8f4e54625d12d0de,24,49),(0x1e02d7e5c60491d19d252a20,25,52),(0x6ddb3300c18c9c83eb66cac,25,58),(0x443bd5616d280c2f8278181a,25,61),(0x1333c497cb18540444d31b70,26,26),(0x371a617035a8a462069b6dde,26,49),(0x2c6403e222070f0bd86cc4,28,61),(0x13e3101b4383502d77ace530,28,63),(0x33ab97dbd2f429977e736e9c,29,29),(0xff5b14a8ee866a1083e7884,29,32),(0x67bde04c5e1c1a26c6c3f1bc,29,54),(0x1a898008bfbef4bffe81a3b8,29,59),(0x9b6ef00bec0e23190f39340,30,33),(0x2118fee376d3c8de910faa06,30,52),(0x61dd74a983c834bf86341cf4,30,61),(0x1c7e257a58e7614bd27e3b4c,31,58),(0xad88a82972e0f790ddbcc48,32,32),(0x150be603e8b261087190be8,32,33),(0x3c354fa92e786fca61b2e9a,32,39),(0x10e4986019aa6381723fc24,32,43),(0x13450b35bb0a9f9ef2bc8a1a,32,63),(0x2d64cb0db5b5be2828c962a,33,39),(0x209e5025a8cd69dcb1c0fba,33,40),(0x1c1aecbff556fe319406b294,33,49),(0x476f82df7f1d6fb7a397cc2,35,38),(0x9f73ebe8d6bae1550a58c68,38,46),(0x4f271678d015f0d07aa45d9,38,48),(0xc5a5c3d825e65b243bf192c,38,49),(0x107a232f666e21f0e482ce88,38,63),(0x2766504a946ba155e58ef3,39,39),(0x69a0c31ea48c7901afe53f2,39,53),(0xd78f2da9bd82a400143f9fd,39,57),(0xe68c152553396953098fe26,39,61),(0x81d2883de123cff262429d4,40,48),(0xd69455aff216c749477df0b,40,49),(0x15189679930c5329162a359,40,61),(0x269a90208b4b4fcffd9e1cd,41,46),(0x7f82af7b3588725ce5fa29f,41,49),(0x3f88e815a76901d89255648,41,58),(0x1acc93d783cc801a665dc70,41,61),(0x50c8c130be2ae4eab1d9e93,41,63),(0x1ce6ef32def8c91f631179e,42,53),(0x15c09a7513ab8a3687f22aa,42,57),(0x74b8882f1a44ae56d7ab7,42,61),(0x2f72c9c3d0e14e9aac45908,42,63),(0xad8361a33545db65f2b97a55,51,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 116
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t7866 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7866

namespace W113Vega13.C00.N7867
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7867
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7867.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xa15f1775444971d8d2,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x3147d22d932991063e,0x1001010110002,[.raw 2 0x1f775ff 12 0x12d02013e01320131020608]⟩,⟨2,0x1638fdad44c8e53e996,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xbca9e86cf9876ada96,0x1001010210001,[.raw 2 0x1f77dfd 17 0x12d02013e01390132012e02230406020d]⟩,⟨2,0x3d5216f3299519aa5a,0x10110201100,[.raw 2 0x3dd7f5f 18 0x13b0132013106013c013901310130012c0a]⟩,⟨2,0x2471759031f0d98172,0x1001010210011,[.raw 2 0x1f77df5 12 0x1390130012d06012e020604]⟩,⟨2,0xd18a8b8f69a7ac8a40,0x1001010111200,[.raw 2 0x1f7757f 8 0x13702013e020604]⟩,⟨2,0x3621e45008eb6a3de8,0x110101000112,[.raw 2 0x35ddfd7 12 0x13e02060401320131012d06]⟩,⟨2,0x1270f340d38694aea8a,0x110101001112,[.raw 2 0x35ddf57 12 0x13e01320131020608012d02]⟩,⟨2,0x681e25104793f5643e,0x21010101110,[.raw 2 0x3f77757 6 0x13402012f02]⟩,⟨2,0x435ca54af5e150447a,0x10110200100,[.raw 2 0x3dd7fdf 12 0x13b02013901310130020b08]⟩,⟨2,0x98dc82df31b2803c3a,0x210010000111,[.raw 2 0x3df7fd5 12 0x13002013601320131020c08]⟩,⟨2,0x4cd95ec9853bf0ac6,0x110020000111,[.raw 2 0x35fffd5 12 0x13002013a01370136022408]⟩,⟨2,0x2edd8c96bfd615c8c4,0x110010000112,[.raw 2 0x35f7fd7 25 0x130020a3914351e31052f052e021d06170214061204113215]⟩,⟨2,0x50163e806d95706e4c,0x1120101010001,[.raw 2 0x17dddfd 6 0x12f02013402]⟩,⟨2,0x1a8776617b6d724f0e,0x110101201110,[.raw 2 0x35ddf57 17 0x13e01390132012e02230406020d012d02]⟩,⟨2,0xd95799c83333d0cc0,0x1110101020001,[.raw 2 0x15ddffd 10 0x12f02013d0139013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7867.length) := [(0x5c53e384350b874896,6,39),(0x1104dfe889dd5b40bd2,13,51),(0x7772c10defa319bcb0,13,57),(0x9cfd6f73223bbcd9de,13,62),(0x302990c279216a1bf1a,14,50),(0x2077a9f5e9fa15bfe6,14,57),(0x48af6c0de17f8df716,14,58),(0x5e4b4e47b7024c340e,14,62),(0xd089d02ebefcae530c,15,46),(0x1488e54dd89d8a52dac,15,58),(0x94bb1ab8c589fa28ce,16,49),(0x133ed14c83c4ea6ad2c,16,58),(0x310e8c58a42c2fa32e,16,61),(0xc275892beb1939cc9e,16,62),(0x8ca91a96d043a7b05c,18,58),(0x4049e0e2ed99a739cc,20,61),(0x311f7f26ef21d2f2ce,21,51),(0x79cb52b993466b6f36,22,43),(0x58dc4fcea52485cf2e,22,50),(0x2ec78beab9a0c8a70a,22,61),(0x3d3bc8cf09a784191e,24,49),(0x6de9da386fc930c674,24,51),(0x35d7ac917e8d05e9c26,24,58),(0x3af15b4b4a7b66afe2,24,60),(0x4d7091de30c54f1b80,24,62),(0x40f86fd8050b80e158,25,25),(0x255849ece6cb5939958,25,52),(0x20f9d3b466806a228be,25,61),(0x17fa663aba1d9e0b21a,26,60),(0x22d9c5b3a15ae4e1e,26,62),(0x5e3a5c3379ebb6fade,27,58),(0x1c35deed3adfc4556c,29,29),(0xfd09fa4589bca7cd7a,29,57),(0x1354e05837869c37d5c,31,58),(0x19f35702baec209ae6a,31,62),(0x12670f019c82d69df88,32,36),(0x12c48644d21a4fa3344,32,46),(0x1c7da8d881a2f5c7620,32,50),(0x2e8692d40bf562e2b9c,32,57),(0x8168c4fa761d438b76,32,59),(0x2b2211c4bbcdd48e702,33,46),(0x15819e77f73fda1397a,33,50),(0x99135cad9209d0faaa,33,57),(0x1049b322a66bff0b1ecc,36,46),(0x3371dd7246ec69810f,38,58),(0x4537842dd1e7a0b30,39,39),(0x221c3818074a607d10,39,53),(0x16807f86a25d87641d,39,54),(0x1983de6b0c60522003,39,56),(0x4d384c83a486b0d810,39,61),(0xb38c42f79773fd1c92,39,62),(0x11fc6ce3dd6922d725,40,58),(0x3a9bca940db69c771,40,61),(0x162a6f05255694b1f2,41,49),(0x4bad953dbfee1973b0c,43,46),(0x90a13402428a4ee5b9,43,49),(0xd2327220584b3893b2,43,55),(0x2e58bcd4b05f033b67,45,49),(0x2f82bbedab7e51bda2f,45,51),(0x317ad036ce9caae2c0c,46,47),(0x13b20bc0cee1da438ba5,46,61),(0x23d61a6d97236f12560,47,47),(0x105c61b0956302bc272,47,50),(0xa89873022c16907bfa,47,51),(0x2239fa92d09d98670b7,49,51),(0xda094c4889e932f1d1,50,62),(0x2b65978164e7b63f8d9,51,53),(0x74342884d56429bd26e,51,55),(0x133a10edfe6378eb1b0,51,61),(0x2e97b88d667461f35b4,54,54),(0x5ce29bda8b58a996ce7,55,57),(0x2bc60144588c9697af6,55,60),(0x31b4cc119115e627032,57,60),(0x2d832fae4eb7be68990,59,59),(0x316fcbe962f5f563903,60,60)]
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
theorem conclusion : AffineWireTree.Solves t7867 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7867

namespace W113Vega13.C00.N7869
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7869
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7869.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xe4597d8f5e2097c86e3714,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13702012c022404]⟩,⟨2,0x46dc791360b82bed264352,0x1211011000011,[.raw 2 0x1d75ff5 35 0x4b3e01af3d643a01af334b3164304b2c04280b27281928126e0e018c0d07841b012b02]⟩,⟨2,0xae6d3ec8123705f9ccae24,0x1000120101100,[.raw 2 0x1fdf75f 19 0x13e02053705330220021f021d0219020d0a0f]⟩,⟨2,0xa054b71072f8457e6e9f54,0x1000210101100,[.raw 2 0x1ff775f 22 0x13e02012a01290128012701261421461d141a01af11]⟩,⟨2,0xa70d18fcbd207111a17d1e,0x200100111100,[.raw 2 0x3fdf55f 35 0x12b024b3e01af3d643a01af334b3164304b2c04280b27281928126e0e018c0d07841b]⟩,⟨2,0x1d06b132adb1d6e9bb5dfa,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c02013c0132013106]⟩,⟨2,0x5a2e0eac77a8d6c996de68,0x100100211100,[.raw 2 0x37dfd5f 34 0x12b02323d323b02de3a19341933323102ac2e0e2901273223018c19018c15068719]⟩,⟨2,0x286e082d225ce37adb147e,0x1011011200011,[.raw 2 0x1d75ff5 34 0x323d323b02de3a19341933323102ac2e0e2901273223018c19018c15068719012b02]⟩,⟨2,0x80087b1ee9609da08713de,0x1001010101002,[.raw 2 0x1f7777f 25 0x13e01330131060a3c053b0a21021d021b02190215020d1911]⟩,⟨2,0x2a69b8fdf4f18557a8f21c,0x100200111100,[.raw 2 0x37ff55f 27 0x12b020a3e373d1e3b3c3a193501271a1d0c1916180a170c0e7317]⟩,⟨2,0xf97ad7ea250fd7a57e7f1e,0x1001010210001,[.raw 2 0x1f77dfd 12 0x12d0201390130012e020608]⟩,⟨2,0x75be0aab4e5abde2610472,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13e0205340a333223022108200a1d021c021a0219021602150613040d2d1b]⟩,⟨2,0x5821190d2eda8b6edd5d4e,0x210010000111,[.raw 2 0x3df7fd5 12 0x13002013601320131020c08]⟩,⟨2,0x6c9c0f90ca4fdf88a6e08c,0x110010000112,[.raw 2 0x35f7fd7 29 0x13002053d053b05390a3519310221021d021804170214061202112819]⟩,⟨2,0xc1ccf3ffef05d0a6612e06,0x110101010112,[.raw 2 0x35dddd7 25 0xa3c053b0a21021d021b02190215020d1911013e0133013106]⟩,⟨2,0x3d17a26989bdc3ddab3c36,0x110101210100,[.raw 2 0x35ddddf 29 0xa3c053b0a20021d021b02190215020d1911013e01390133013101300a]⟩,⟨2,0x4736cb7a5d750a0bed3256,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013e02]⟩,⟨2,0x11d11924298d0cc86fda0e,0x110121000011,[.raw 2 0x35ddff5 8 0x12c022404013702]⟩,⟨2,0x124b6e33d3577dc100a9ee,0x1110010000112,[.raw 2 0x15f7fd7 14 0x130020c04013601350132023108]⟩,⟨2,0x605628608cfc9039ae1e8,0x1100101210001,[.raw 2 0x17dddfd 31 0xf3e143d0a3c053b0a360a311430142f0f2b0420021f0e190a12371b013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7869.length) := [(0xe30977490826f34d6c6bba,1,39),(0x1e846fb39253dd272e66a9c,13,48),(0xdc600a4ad093615ea4d804,13,49),(0x63d6c0a432bedcb247872,13,58),(0x821ace7a66bc8329b04608,13,61),(0x89f6926c044c9d3f012cf4,14,14),(0x3f31e77a17d40543f1c788,14,29),(0x24be0a055ba45aebc0e8de,14,39),(0xd280aee59572527127eb8e,14,48),(0x7e6ad9c88b6d800acb7a0a,14,61),(0x19f682afffaff10551b18ca,15,43),(0x268c56e479520a86626c06e,15,49),(0x11887cc7009ae595682eff2,15,51),(0x10b941b3e6e39dc8c9e68d4,16,48),(0x1cd1feda29f7a987824bae,16,50),(0xc75fe0d3fa7d8f35c6ce6a,16,55),(0x31123c8f994182a697498e,16,58),(0x4eee0ce6bc29a244e67f6a,17,60),(0x728a6ee8204693b31dccc8,18,52),(0x58984e4c63d5a367864276,19,55),(0xaec3f3b0ee85399910a14a,19,60),(0x88a893e52d22ddad5109de,20,48),(0x73f050ca2405d37f2ab84c,21,29),(0x9c81d5322517605a2933fe,21,50),(0x8a2ef84abbe204808c417c,21,51),(0x68ae1f0ed9c1ddd8aaf28a,22,50),(0xea8acdeea58145df796c,22,57),(0x18d2e607c49c3f24866260,22,58),(0x634f354db651872cc9ef14,23,52),(0x131e3e60081e9189b2e2d60,24,35),(0x9a0bbc59c6ae7e68e5ae30,24,46),(0xd4e18e6c810f9969d24db8,24,48),(0xf3478edaee51b96ae6985e,24,61),(0x1a824a13fc047d0d0cfd80e,25,46),(0x1727a474477ab693cb93312,25,49),(0x13248f181c6bb9555de6be0,25,52),(0x143b5c577f6e6d6099067fe,25,55),(0x19e457e10faa2f4ea2c0196,25,58),(0x10797a297bfc1e14449f8aa,26,49),(0x11c0582b719c3eb40664ada,26,51),(0xef551ab95a74d2d88f3d40,26,57),(0xdd8d437b911dd7c631ce10,26,61),(0xc61f08388b088439552b10,29,29),(0x414c914f04d5fbf12c96d40,29,54),(0x18ab87409c9f3409443162,29,59),(0xecfa450d9b1d13e30c4c5e,30,46),(0xd6e01bf02c23d548c14c34,30,58),(0x2595169eee6ec00217b76e,32,39),(0xcf12f4eb8c4c4c900c8a14,32,46),(0x515cedfaa7410ceae21c80,32,50),(0xc7bb0785c8b289493463dc,32,57),(0x20696ba5f04fafbcd1d6434,33,46),(0x25d75e6021230a6413ff470,33,61),(0x1b841bc58c688d9e51fe77,38,46),(0x233bc1c314f211c2f389c8,38,61),(0x37cea2787493228d62feed,38,62),(0x10ef6e9ce765b2f4ca838d,39,53),(0x2b5067974ce3131e290c80,39,57),(0x35527dcff94ce4d7ccfc77,39,59),(0x1f0f54779f4eead219ee2f,39,60),(0x356f4fe1e57addf2b8027,40,52),(0x319a5415f9d65a2d04a77b,40,58),(0x1adf0a9feda18aab7581e,41,46),(0x71f090c61fb99e235d8677,41,49),(0x2c6288b30f565ac0d1a664,41,62),(0x3c116e43106f0b1bcb96db,42,53),(0xb4fc8c27048750cfd32208,49,57),(0x10906670eea5b824e96116b,53,53),(0x2ae16be4c8814f436f982d,53,59),(0x16a5e5a20c792cea5ae6b23,58,58),(0x2076bb6ae191d4e985fba7b,59,59),(0x6c3e5e1e9a54a7ee1d4d1b,60,60)]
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
theorem conclusion : AffineWireTree.Solves t7869 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7869

namespace W113Vega13.C00.N7870
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7870
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7870.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x1ab396d3e923cc595f8a,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c02013c0132013106]⟩,⟨2,0x55beab53d4912a5b97fe,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x9a6a6461e12cdde5466a,0x100100211100,[.raw 2 0x37dfd5f 34 0x12b02323d323b02de3a19341933323102ac2e0e2901273223018c19018c15068719]⟩,⟨2,0x3cb28f8f4bf8c5e19e62,0x1011011200011,[.raw 2 0x1d75ff5 34 0x323d323b02de3a19341933323102ac2e0e2901273223018c19018c15068719012b02]⟩,⟨2,0xebc84f938193b98b09a4,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137022404012c02]⟩,⟨2,0x708c8c6f8cc7ced99c5c,0x1001010121100,[.raw 2 0x1f7775f 8 0x13702013e022404]⟩,⟨2,0x676cdb4c41bbcb74b5f4,0x20110101100,[.raw 2 0x3fd775f 12 0x13b0132013106013e020c04]⟩,⟨2,0x12b3b2d6b473de985fa18,0x1001010210001,[.raw 2 0x1f77dfd 12 0x12d0201390130012e020608]⟩,⟨2,0x57c26f26284a32c3d3d8,0x1001010210011,[.raw 2 0x1f77df5 12 0x1390130012d06012e020604]⟩,⟨2,0x2d75c29f667b270165cc,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13702012c022404]⟩,⟨2,0x746ac381349eaafec43c,0x112001010011,[.raw 2 0x35fddf5 6 0x13e02013802]⟩,⟨2,0xb16608f4508c4cdc294c,0x110201010011,[.raw 2 0x35fddf5 8 0x13e022404013802]⟩,⟨2,0x2bf549cbca6939ec6a0,0x111001020011,[.raw 2 0x357dff5 8 0x13e020137022404]⟩,⟨2,0xff4ea52a3a6950f4264,0x210010000111,[.raw 2 0x3df7fd5 12 0x13002013601320131020c08]⟩,⟨2,0x1be097a7921581968a80,0x210010001111,[.raw 2 0x3df7f55 12 0x13201310130060136020c04]⟩,⟨2,0x247730f470404ae1dacc,0x110020000111,[.raw 2 0x35fffd5 12 0x13002013a01370136022408]⟩,⟨2,0x9427547911918b772fce,0x110010000112,[.raw 2 0x35f7fd7 29 0x13002053d053b05390a3519310221021d021804170214061202112819]⟩,⟨2,0x3058e641f4db1a7858e2,0x110010001112,[.raw 2 0x35f7f57 38 0x1320131013006693d233c233b6936018235028431192f022a181d181934180a11040e029d1b]⟩,⟨2,0x57bb1b8340fa9c12c396,0x121001010011,[.raw 2 0x377ddf5 17 0x13e02013b013a0137012e0224020c020d]⟩,⟨2,0xae4a87e632c43dea936,0x1121001010011,[.raw 2 0x177ddf5 12 0x13e020c04013b0132013106]⟩,⟨2,0x1632e49506899e9be860,0x110101020011,[.raw 2 0x35ddff5 8 0x13e022404013702]⟩,⟨2,0x6ed0551eb7ce40352d00,0x110121000011,[.raw 2 0x35ddff5 8 0x12c022404013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7870.length) := [(0x9a3463cefccde9138052,1,39),(0x121fa061fb19ba45e522,2,39),(0xa68c44f86148813ef8,3,32),(0xbcabe5325c47db3c8cc8,6,39),(0x1401bae9d35fc8b09a3c4,13,43),(0x3954b6445c72710e2c714,13,49),(0x1b02e3f5065e52e283050,13,51),(0x32cfa3dff024f2f902f3a,13,61),(0x113d7793788dfcc83c68,14,39),(0x3c22662ee4c106ff2f950,14,48),(0x3428baa8a8357794f3602,15,43),(0x286fd166dfad697e72066,15,49),(0x184468bf8727cd19f7f70,15,61),(0xffd456adf2f9fcada544,16,48),(0xd9bdd98441b03d3e9a8e,16,50),(0x1c5698591d73255884b6c,20,61),(0x9e8b035716330271451a,21,58),(0xcd37877792ee546497e0,22,25),(0x1bbb34560f4e4ba110a8,22,48),(0x215555ef01e37a0618198,22,50),(0x159f9822101ce793dc9bc,22,58),(0x2edebcf3c3d7aa5cf5d8,24,24),(0x3e240825e5d088226360,24,51),(0xee58401e64e27b742760,24,61),(0x126a81af642370231a9a0,25,46),(0x2ac833cf746e80efb4e80,25,49),(0xfa5a691cafccb83ace14,25,52),(0x27d8f4f5879877c2ef214,25,53),(0x177aa3b3763a2987fc360,25,61),(0x7dab2608e4731a99b758,26,48),(0x12212af4d3279b980cfc2,26,49),(0x1201e4dd11afa4f8106d8,29,43),(0xc275e89d06e4a3f36928,29,51),(0x1064188125afdc25b1bb8,29,54),(0x16d7c14edc146ea47a8a8,29,61),(0xa6611bf38aaccd960fc,31,52),(0xbf81cc8ef2deb18410b4,31,58),(0x1314d26dcdada9afe638,32,39),(0x198db36ac35fc72a1a64c,32,46),(0x1a4bab6c323b0e8ca8f90,32,50),(0x7515d1193a54d88f336a,32,61),(0xd0cafd9c311e03570728,33,35),(0x272d91f7af717d303b40a,33,49),(0xd1cd7f7b8473bede41fc,33,51),(0x281da49a75b8fecbc26,33,58),(0x2d9b0817387d24a1288b2,33,61),(0x21a2b4aebf55d7c5c267,38,49),(0x311109ba28461619edec,38,58),(0xc3bc32eadbc12fdf47,39,39),(0x6f6a6fdca7597cec74f,39,48),(0x403285a3dd7aaf7be0a,39,53),(0x1be707b8149a2a73735,39,55),(0x2cdc8fd8d27cd0670f61,39,59),(0x535e20f50657455337b,39,60),(0x1f9fd47b2f3082d2f919,40,49),(0x425491eef26d5109bc30,40,53),(0x2b0678d623ba60d4caa,40,58),(0x4d317c7170c67c96fffa,41,49),(0x6eb86cdb4b6b1a509584,48,58),(0x11bc788c66c332b240321,50,61),(0x464f1599a2817bf98128,53,58),(0x2fb3b46bd3f50e55edbe,53,59),(0x2bb6ef9b1c5629fa3ef22,54,57),(0x44bd781993ca376ab99ae,55,56),(0x177b457bef0120140fe24,56,59),(0xbea30620fe06efbdc43c,57,61),(0x10a7a378e8ceb071165af,58,59),(0x32b7ea8161631e177e05e,59,59),(0x5d407ee8ecd25d9e517,59,61),(0xe7a2f1f05ebf5727d1ec,60,60)]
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
theorem conclusion : AffineWireTree.Solves t7870 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7870

namespace W113Vega13.C00.N7874
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7874
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7874.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,80639,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x380bc,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,21504,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b02143b1e3514332331142f192e02271423021e1219021602153c19]⟩,⟨2,65454,0x1011011020011,[.raw 2 0x1d75ff5 6 0x13b02012b02]⟩,⟨2,0x19d50,0x110201010011,[.raw 2 0x35fddf5 8 0x13d022404013802]⟩,⟨2,3414,0x110101020011,[.raw 2 0x35ddff5 8 0x13d022404013702]⟩,⟨2,60855,0x1001010210011,[.raw 2 0x1f77df5 10 0x12d020104012e020604]⟩,⟨2,0x19fb1,0x1001010121100,[.raw 2 0x1f7775f 8 0x13702013d022404]⟩,⟨2,91674,0x112001010011,[.raw 2 0x35fddf5 6 0x13d02013802]⟩,⟨2,0x2b5fe,0x210010000111,[.raw 2 0x3df7fd5 10 0x130020136020c020306]⟩,⟨2,16492,0x110010000112,[.raw 2 0x35f7fd7 27 0x130020a39053814351e31052f0220021d04170214081202113217]⟩,⟨2,40519,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x12d020132020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7874.length) := [(5936,0,0),(11575,0,1),(11217,0,2),(11549,0,3),(11723,0,4),(11249,0,5),(12043,0,6),(10797,0,7),(12090,0,8),(11027,0,9),(11901,0,10),(11845,0,11),(10877,0,12),(6266,1,1),(10662,1,2),(11492,1,3),(12358,1,4),(11608,1,5),(10436,1,6),(11822,1,7),(11261,1,8),(11602,1,9),(10910,1,10),(11982,1,11),(11566,1,12),(0xae7a3,1,47),(0x199bd0,1,49),(6365,2,2),(11488,2,3),(10360,2,4),(11916,2,5),(11672,2,6),(12154,2,7),(10839,2,8),(11756,2,9),(11886,2,10),(10660,2,11),(12294,2,12),(5759,3,3),(11544,3,4),(11542,3,5),(11532,3,6),(11510,3,7),(11511,3,8),(11536,3,9),(11474,3,10),(11508,3,11),(11562,3,12),(25123,3,39),(0x48aa10,3,48),(6325,4,4),(11374,4,5),(10904,4,6),(11172,4,7),(12039,4,8),(11210,4,9),(10986,4,10),(12324,4,11),(10980,4,12),(5402,5,5),(12370,5,6),(11062,5,7),(11347,5,8),(11888,5,9),(11586,5,10),(12426,5,11),(12418,5,12),(5490,6,6),(11984,6,7),(11731,6,8),(10902,6,9),(12080,6,10),(10104,6,11),(10862,6,12),(0x75e27,6,50),(5996,7,7),(10899,7,8),(12670,7,9),(11170,7,10),(11718,7,11),(12234,7,12),(6226,8,8),(11007,8,9),(11569,8,10),(11499,8,11),(10538,8,12),(6189,9,9),(11064,9,10),(10764,9,11),(11535,9,12),(6099,10,10),(11156,10,11),(11452,10,12),(5630,11,11),(11114,11,12),(6275,12,12),(0x8b8be9,12,36),(0x41538,12,48),(0x239aee,12,51),(0x6be32,12,58),(0x1abad,13,49),(0xa093b,15,49),(0x2af9e,21,50),(92130,24,36),(0x58106,24,49),(0x1e8bd,25,46),(0x20e92,25,49),(0xde0e5,25,53),(0x2ee75,26,49),(0x2e649,29,51),(6844,32,39),(54482,32,46),(0x3f3d4,32,49),(0x15e62e,33,36),(23818,33,39),(0xb7dd7,33,49),(0xd0aa4,33,51),(0xcdb19,35,43),(0x2922e,35,50),(0xa36e0,35,53),(62693,36,43),(0x127b39,36,46),(0x10ec19,36,50),(0x236588,36,53),(0x46e920,36,55),(0x1e82f9,36,57),(0x31d0f3,36,61),(11667,38,50),(8335,38,53),(20612,39,50),(21507,39,52),(77385,39,53),(58994,39,55),(65058,39,57),(4921,40,50),(861,40,53),(24846,43,48),(67941,45,50),(0x3c2d8,46,50),(0x3226b,46,54),(3583,46,55),(0x3d246,46,57),(0xad28b,46,58),(0x6fe08,47,50),(0x20fee,47,51),(97341,47,57),(0x6ee83,48,55),(0x3b404,48,57),(12714,48,61),(0x1c8c9,49,55),(0x25a0b1,49,57),(41428,49,58),(0xf1c35,49,59),(0x19137f,50,53),(0x37d40,51,55),(0x5b28c,51,57),(0x10a05d,51,59),(0x5284d,51,61),(0x521dc,55,56),(0xbf2da,57,58),(0x5090a,57,60),(0x39672,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(6724,![0,4,-2,0,3,1,-3,-2,-1,-3,-1,4,2]),(99,![0,40,-22,0,32,13,-26,-19,-13,-27,-9,37,22]),(994,![9,-7,-11,0,3,31,-40,21,0,-16,-3,-32,-18]),(104,![25,-19,-26,0,9,-40,-27,22,14,21,-10,16,9]),(1110,![34,-5,-27,0,8,-7,19,-35,30,-27,23,1,-40]),(1523,![6,-40,8,0,-5,9,-30,26,2,3,-10,-21,-19]),(866,![7,21,-40,0,38,-11,-24,4,20,8,-27,12,-27]),(1317,![16,-27,-4,0,9,1,13,-30,33,-40,11,3,-13])]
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
theorem conclusion : AffineWireTree.Solves t7874 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7874

namespace W113Vega13.C00.N7875
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7875
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7875.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x935e1f907478bbbb4380,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x7b63e787ce32e125b2b6,0x1000210101100,[.raw 2 0x1ff775f 22 0x13d02012a01290128012701261421461d141a01af11]⟩,⟨2,0x73bc727d819bbfaa5e62,0x1000120101100,[.raw 2 0x1fdf75f 19 0x13d02053705330220021f021d0219020d0a0f]⟩,⟨2,0x77b8b98031ca4ce7080,0x1011011020011,[.raw 2 0x1d75ff5 6 0x13b02012b02]⟩,⟨2,0xc9009a697eadfbc3918,0x1011011200011,[.raw 2 0x1d75ff5 29 0x143b1e3514332331142f192e02271423021e1219021602153c19012b02]⟩,⟨2,0x54593ace2e64427ee0e2,0x1001010101002,[.raw 2 0x1f7777f 35 0x13d013301310601fa3b02ac3a1935192f092a012701e6210a1d0a190a150a0e04d817]⟩,⟨2,0x2479ef5529bd196cf8ee,0x1001010201001,[.raw 2 0x1f77f7d 38 0x13d01330131065f3b01c33a053505300a2f042720215420241d24192615201002840102ac1b]⟩,⟨2,0x5b7775d7c944a17c2d38,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x21c357dbe985e5494340,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13d020533052c1e230820081d021a021904160413020d1e15]⟩,⟨2,0x349ab5cfd8e0901b6312,0x110101010112,[.raw 2 0x35dddd7 35 0x1fa3b02ac3a1935192f092a012701e6210a1d0a190a150a0e04d817013d0133013106]⟩,⟨2,0x22956683ec4af7b2f310,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13702012c022404]⟩,⟨2,0x2f9a20676f986a68ff12,0x210010000111,[.raw 2 0x3df7fd5 10 0x130020136020c020306]⟩,⟨2,0x57f046571008ff7e3ce,0x210010001111,[.raw 2 0x3df7f55 10 0x1300203040136020c04]⟩,⟨2,0x26e303c4431a870b93c4,0x110010000112,[.raw 2 0x35f7fd7 27 0x13002053d0a3919352831052f0220041d061704140a1204114117]⟩,⟨2,0xeecf870dc88670e49b6,0x110010001112,[.raw 2 0x35f7f57 37 0x130020304048d3d01af3a03db3101962f192d042a0127028e1d3c19321846150a0e04f119]⟩,⟨2,0x362ac83abddb0c18195e,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013d02]⟩,⟨2,0x2cd55483ee4801f48fe,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x67e4e1ad9c7ad970e12,0x1021011010011,[.raw 2 0x1f75df5 6 0x13b02012e02]⟩,⟨2,0xecf3f1b9450ae3ce554,0x100101210001,[.raw 2 0x37dddfd 14 0x13a0131012c0224080134020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7875.length) := [(0x112c3ce34873a219eb76,3,40),(0x2ef10f0a569e5f1e9de8,12,13),(0xe4ef5e1ee334fa964cb8,12,16),(0x25a6b7c57ed70c4b9ae6,12,39),(0x521a282c2223d7b7847c,13,48),(0x55d670e91f15fc74944e,13,49),(0x9af000b6e6ef2bdd11ac,14,14),(0x5ca7119d5bdf2a1139bc,14,29),(0x6ad382ff17c5e3369a,14,39),(0x9dfad33c9c25cf8ad9c,14,48),(0x1009ecf98d3d5d6ec55bc,15,48),(0x10f8e45db3cfd46274ecc,15,49),(0x14c5f203d1d6843950aec,16,50),(0xa1487fed3a4504867b8c,16,55),(0xc62edc22fca871ddf1e8,17,57),(0xb21c34847ed5321e6c44,17,58),(0xb4b4d18a19bf97e7cb2,19,55),(0x51d52eeba006b138854,20,25),(0x4625b3243c8af9d79340,20,35),(0x1f84152826be648af050,20,49),(0x7fbe4d3793367ca45d4,20,52),(0xbb1bfd498092aeda7b38,20,58),(0x33d91e7f490c52543aa0,21,29),(0x9a202b25dc580ebde324,21,50),(0x443fe9da15626e136e82,21,57),(0x3ef762608f7f072d0ec4,21,61),(0x117661734b42439106d6,22,57),(0xd5a89273818fe73dfa90,24,46),(0x860c806f8c6a449687d8,24,48),(0x608a2b655145e60ac7b2,24,49),(0x9250ea86c89b84760042,25,46),(0xc4968b02cdc824f17b3a,25,52),(0xaf5510dccd9003d1630e,25,55),(0x77ae043396f280bbc5e4,26,48),(0x1691d15775c307d86cb44,26,49),(0x3e2279ee59eb6565dbf0,26,51),(0x2706d23a8e262aa3f692,28,52),(0xd55bf88ced2e9edb3ef4,29,29),(0x9edb1afa95d57e3f2540,29,49),(0xc420f20fbaa749075110,29,52),(0x1afb2568447e5dfa3695c,29,58),(0x66ebdd853055d321b5a,32,39),(0xda3569e8da5b5ebe1fc6,32,46),(0x2c5325f07459dd4303dc,32,50),(0x2bb68ca19e9609389444,32,57),(0xe51361579448342811a,33,39),(0x31fc9a7b5849e1bcd82a,33,47),(0x33d2c05a03f4342cf61c,33,49),(0x32d2cbc5f6be6bd6f04e,33,51),(0x1c8dbffc7240393c3c30,33,60),(0x16aba6f1f4521a51ca1,38,57),(0x25fc357c6d5cd64d0c33,38,61),(0x2523ae28e4fdc3ede386,39,52),(0x9960dd78933e3d96226,39,53),(0x95af9a90a77ad1c660a,39,57),(0x106f7e84b9b4cd171c2b,39,58),(0xcba26b7a988d8d58bad,39,59),(0x2fe8a53ff48a8a4b805,40,48),(0xea7cd1ef35e007c8a2c,40,49),(0x5c9a58725432093afb1,40,52),(0x36121137ac32d2104c3a,41,49),(0x15dee09cc8e4a126f2ad,41,61),(0x8ae818c235112cc7062,42,52),(0x9e4fd724d770b47281d,42,58),(0x8e6180b32c335c89a5e,42,61),(0x1123085fb9bdb8bdbfe49,49,50),(0xbea232eba46da421a8a,51,52),(0x2f62283379219bffc832,52,53),(0x17f296042e84632aa52b9,53,53),(0xe72f52d11f000dd0a33d,53,54),(0x1200bfdfb2575b70ee90d,53,56),(0xe468aa2da8495c25648,53,60),(0xfd236d40bd448403cff0,58,58)]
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
theorem conclusion : AffineWireTree.Solves t7875 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7875

namespace W113Vega13.C00.N7877
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7877
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7877.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x48f95d1f1800a3df3e1f2,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137022404012c02]⟩,⟨2,0x1671d455020af2353f3f0,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x34f6b9d3e433e1e51c000,0x110010000112,[.raw 2 0x35f7fd7 27 0x130020a39053814351e31052f0220021d04170214081202113217]⟩,⟨2,0x2f543f333514b7b6af336,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x290a4de487f2f50652c3e,0x210010000111,[.raw 2 0x3df7fd5 10 0x130020136020c020306]⟩,⟨2,0xdd7e711684626b6cfc10,0x210010001111,[.raw 2 0x3df7f55 10 0x1300203040136020c04]⟩,⟨2,0xf06bdd73655dcbed5d28,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x3c1ac0f17b564790df4a,0x1001010201110,[.raw 2 0x1f77f57 29 0x13d02143a143505311430372f502e01281020081f0a1d0c1c2e197319]⟩,⟨2,0x4fae02656162ea063accc,0x2001010101110,[.raw 2 0x3f77757 6 0x13d02012f02]⟩,⟨2,0x4461c49b7fca91acd172,0x1021011010011,[.raw 2 0x1f75df5 6 0x13b02012e02]⟩,⟨2,0x1535d35cc58ebef772fbc,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0xd63506b75b874f4e3c10,0x110101210001,[.raw 2 0x35dddfd 29 0x143a143505311430372f502e01281020081f0a1d0c1c2e197319013d02]⟩,⟨2,0xa187aed42a545c0aefa6,0x110121001110,[.raw 2 0x35ddf57 8 0x132020604012d02]⟩,⟨2,0x3b99a7a435750e52ae2a,0x110101201110,[.raw 2 0x35ddf57 10 0x12e0206020106012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7877.length) := [(0x1d329fa15e28e8f654fbe,3,40),(0x1f82f0f0e8beb460f714e,6,39),(0x11bd09ff87c6e9b4413678,12,13),(0x3e1c4edcefafe1ae74e86,13,47),(0x251ed3fa24225a8d8fc2e,13,49),(0x4023bb463715f78107104,13,51),(0x472a76c33e355375cffc,14,39),(0x19cc2590132f7a047b76c,14,44),(0x7f844c5f5e137988583e,14,48),(0x2736f32f35d2e9793606a,14,51),(0x6506da0a999491cc104f0,15,49),(0x8f113600276081437943c,16,47),(0x233abd13a7a41ed4e719a,16,49),(0x1d42ca686aef76575bdf0,16,58),(0x4215def8a67e0f1217bf4,17,49),(0x1c9a5ae0c9d4c6b2712c8,17,57),(0x85d0052c0b4b8523b7ee,19,47),(0x1535b2ce3a12f12222160,20,58),(0x1ccd87a0942fdfc45b48a,21,50),(0x3fbca127b517e8c1ad7f0,22,36),(0x97bb30443ee0afadedeb0,22,50),(0x166b4064e44c677939a48,24,24),(0x10e37cd13106be7d274b0,24,25),(0x2bac0032bfdf5859da6b40,24,36),(0x1f8699b378d309d8f610,24,40),(0x24fe1537c6a5ff7848efa,24,43),(0x2e61d2976470d020bb08e,24,45),(0xed4575a28bed8066301dc,24,51),(0x6ca9c75843d075532b274,24,57),(0x82cdd50c358b405f35f74,24,60),(0x33156d9c341385ad8f1e8,25,29),(0x3467783e9105e26471630,25,46),(0x1c5ee55e3397ad2bd18b4,25,47),(0xd34c4f627836aca5db2d6,25,49),(0x9fca314a17f52a2d14a2e,25,53),(0x186d0ad79b7fab32b7c0e,25,60),(0x50815dada5b748503c622,26,47),(0x5e94c1214c52bf0b6b8de,26,60),(0xc84d245b21805194f074,27,60),(0x1b9ee647bc75f0b600b4c,29,36),(0x419d10e717b699a178e2,29,39),(0x221e9f76de5ef4462f1c,29,40),(0x737e5938016096201ffc2,29,47),(0x1c41ff2e48336e9f7909e,29,50),(0x4cac02b513944f8640014,29,54),(0x547556062c050d65fc43a,29,57),(0x46da3752996fce7c6e86c,30,53),(0x33f907f8b9ce20db9946a,31,48),(0x34e38d8fdb878f222e514,31,60),(0xea4a8298095c65c008bc,32,32),(0x4fd366013658fd4a65d4,32,40),(0x1d2fc16527f887fa5d9a6,32,46),(0x1f59180844260daa6cbbcc,33,36),(0x309d792a0544464b81fb4,33,47),(0x13c4d2476951ad2baaf66,36,38),(0xcef6f910598843078164a,36,52),(0xb44333f9293dbd29b0f0,38,46),(0xc2a7d60248f29ebd2e92,38,49),(0xd758cb6aa3f42f16e148,38,50),(0xc4a2d814cc114dbdb30,38,53),(0xa7a8a44dcfe57220bd03,38,60),(0x96c4ab044ce5e21e6160,40,46),(0x2760a4e12346c00bcec50,40,49),(0x8210d7b440741fa19634,40,51),(0x1e19138aabe6c8c62a773,40,53),(0x60ea74ac5eeb0953929b,41,49),(0x1a7195fcbd189e59ce9a,41,60),(0x264ccaceaad7c6d546ed,42,51),(0x412e7a9163409ac5e78e,42,60),(0xb3d62e940ffde494cfead,43,47),(0x52816b9117d2134eda0ae,43,57),(0x7aa9d4abd6efc01ebee39,44,53),(0x1aee678b50288906ece2fe,46,58),(0x5b4f04a8fa5ef781780fd,47,51),(0x59ff9654938b5889ea1d3,47,57),(0x35063f03912f5ad555370,53,60),(0x8adde428440d0c4b47b99,55,57),(0x8d01821dfd09628b76467,57,58)]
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
theorem conclusion : AffineWireTree.Solves t7877 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7877

namespace W113Vega13.C00.N7878
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7878
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7878.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1c058d741534c87d64e0,0x210010000111,[.raw 2 0x3df7fd5 10 0x130020136020c020306]⟩,⟨2,0x11189c1644e0db708b6c,0x210010001111,[.raw 2 0x3df7f55 10 0x1300203040136020c04]⟩,⟨2,0x147f171ae2ed6d1e5220,0x110010000112,[.raw 2 0x35f7fd7 27 0x130020a39053814351e31052f0220021d04170214081202113217]⟩,⟨2,0x126a4b441fca7275c88c,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137022404012c02]⟩,⟨2,0xe97d56e5b2cff19cd2c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xbf6008e313170139a64,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x44d81bdc64cc081e91c,0x200100110100,[.raw 2 0x3fdf5df 10 0x13a02012c020c020306]⟩,⟨2,0x58e588eb3add5f4228,0x1011011020011,[.raw 2 0x1d75ff5 6 0x13b02012b02]⟩,⟨2,0xee057f92ee35862f5e4,0x1001010101112,[.raw 2 0x1f77757 12 0x13801310130020108013d02]⟩,⟨2,0x4a6319389b7e887df04,0x1001010121110,[.raw 2 0x1f77757 8 0x137020104013d02]⟩,⟨2,0x6a9760841d9e568a684,0x1001210101100,[.raw 2 0x1f7775f 8 0x13802013d020104]⟩,⟨2,0xac52934ca889ab75b18,0x120101010001,[.raw 2 0x37dddfd 27 0x13d020f3c05390a37053405330531052e021d0414040e1e031e17]⟩,⟨2,0x5dd7609dc4306f319e4,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x61fcb36f5cf02fdd100,0x110201010001,[.raw 2 0x35fddfd 8 0x13d020138020104]⟩,⟨2,0x74335014b0776b3f8bc,0x110121001110,[.raw 2 0x35ddf57 8 0x132020604012d02]⟩,⟨2,0x32ebfd28d805361a69c,0x1011011201011,[.raw 2 0x1d75f75 37 0x5d53c193b058a393235193401963306d23104a62c1a28042702a21f01dc160adf19013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7878.length) := [(0xc4781796d1bd051aac,2,39),(0x225ed197cda4e83b3ab8,3,40),(0x89df9b5842cf302ee8d0,12,13),(0x3b5560c819b9fd1c30d8,12,19),(0x210149debd037924cd48,13,48),(0xe3da12b2a0657177c04,13,57),(0x63644a6ada10f46bc18,14,39),(0x1ab95d12d02a72dab370,14,48),(0x2f7ad424fc5dbf013b8e,14,51),(0x244d2b9c125ebc0828c8,15,50),(0x7642c017c6229f36312,15,60),(0x1291eb36ad90f825d33c,16,43),(0x3168eb81646a0fdd5e98,16,58),(0x10b3b952f784496c1322,16,60),(0x9b11439c3ff1695da30,17,43),(0x7e396b4931c0e8bb6ed4,17,57),(0x1c4b12a4e8150200b34c,17,58),(0xda19c9dfa8ed2c1c8ee,19,51),(0x2524df738bdea16cb274,20,50),(0x47e7d878f2eb948342dc,21,50),(0x285dbd71f41cae6a2150,22,50),(0x176486a3f43a38bf4a0c,23,50),(0x38ff5580ab23e3e2c2f8,23,60),(0x717701142a76128116a8,24,36),(0x5af1940dc469ca26354,24,50),(0x5774e0d1de2963317772,24,51),(0x37cec42bd9739d94544,24,52),(0x1dd4feb1085d42549698,24,56),(0x332293486815a22a4094,24,60),(0x11dd7854b478322a2e78,25,29),(0x10ea36563d132022dac0,25,33),(0x3d6b70a0d221dbd227cc,25,52),(0x8d849910479f1e28be08,25,53),(0x2441a4e0d6eeea1eb180,25,55),(0x2ff1042ab0292635f6fc,26,49),(0x23c66751e7938e5dbb08,26,60),(0xf1ada5bfb17992b8d72,28,60),(0xec194417f1d2baf69a88,29,36),(0x3d801a3fbf608df10c,29,39),(0x2c13d5b725619347ace8,29,47),(0x4951c649bf6b486cacb4,29,51),(0x50eb54b6793e6c069d28,29,54),(0x37a4f7840e438b6a9fc,29,57),(0xa0aa12c45b95949962c,30,60),(0x3af00017fd37bf0b2c0,32,36),(0xd41e2382d313d0898,32,39),(0x2157016d510793b83db4,32,46),(0x3283c1c42ff1a3d3bc,33,39),(0x5fcc5ec941cb4b2846e4,33,50),(0x3188230df2546f17d5ea,33,60),(0x2c9f0e930be5204d480,36,38),(0x147a89912639420e6f28,36,52),(0x46a3b2cfd11572c948c,38,49),(0x2c36a70bf02e24093a8,38,53),(0x617212ddec26fd48790,39,52),(0x32b2bc3c35678cf7024,39,53),(0x1198b94b5e987eb224a,39,58),(0x66625a540e9e27aad86,40,49),(0xa61364e9fb1e771c2ea,40,53),(0x10698b5ecfefd7c56b50,41,49),(0x1044a7394aa8a771fde,41,51),(0x33f032f7fce1103d9c7,41,60),(0x5941a0aecd834735d10,42,49),(0x3810b5a4c8e9c14a24,42,51),(0x5b2a7be4fc25ceae674,42,60),(0x11b73f25d6b4d39b15c7,43,60),(0x25f5f5d93f7b24e0c170,45,51),(0x56456e8b93a4e1e0301c,46,54),(0x11e0efdb241977adc1f0,46,58),(0x12615330105cf6ad969d,47,51),(0x193c17dd111816aa3690,47,57),(0xc97804ee3b2dadce3ff6,50,53),(0x19de6472b3878cfa4114,52,54),(0x2c5d129ecd08e8e327e2,53,54),(0x251be8020e36ed6b7a99,53,60),(0x8daa1d54574e5f2194,57,58)]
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
theorem conclusion : AffineWireTree.Solves t7878 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7878

namespace W113Vega13.C00.N7879
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7879
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7879.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2cf006109fb5b0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xd35555762ead00,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137022404012c02]⟩,⟨2,0x2ff1088d7a2c20,0x1001010210001,[.raw 2 0x1f77dfd 29 0x12d020a3b05390a3505310a2e0227142432230e210220041d04193219]⟩,⟨2,0x1b684c7a8a720,0x1010100112,[.raw 2 0x3f777d7 33 0x413b053a19372d3519340a33193105300a1d021b021a18190c0e411b012f020304]⟩,⟨2,0x2301d0b3557500,0x1210101110,[.raw 2 0x3f77757 14 0x13b013901370135012c0a012f02]⟩,⟨2,0x39e7453ffb3108,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13702012c022404]⟩,⟨2,0x1a32a526a68f90,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x4ef551c938580a,0x1211011010011,[.raw 2 0x1d75df5 22 0x12a01290128012701261421141a460d01af11013b02]⟩,⟨2,0x106639d7203a0e,0x1011011210011,[.raw 2 0x1d75df5 37 0x1af3501af2f0929072809265a21029820461d03fe1902ac16018c1401d20d09fb19013b02]⟩,⟨2,0x2c519be97c4a70,0x110101201110,[.raw 2 0x35ddf57 29 0xa3b05390a3505310a2e0227142432230e210220041d04193219012d02]⟩,⟨2,0x4c35687b8804c0,0x1110201010001,[.raw 2 0x15fddfd 14 0x12f02013b013901370135012c0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7879.length) := [(0x69999be6bcff40,3,14),(0x1c1fc86b2f64f48,3,15),(0x168b39e8a53228,3,33),(0x147c43d72de41a0,6,29),(0xc33bc19b6157e0,6,39),(0x24c6c0eb6b73e30,6,51),(0x6f3f8a2332c3d0,12,25),(0x1bbe0e277306bd0,12,26),(0x674b0e827d02150,12,48),(0x68dca895e97ba8,12,55),(0xa25fee33688fac,13,49),(0xb00c02c5b49928,14,48),(0xa87653b382e92c,14,49),(0xfaeede0ba9fd34,15,49),(0xbfc75eef17bfe4,16,50),(0x6d18fc98b924c,17,50),(0x244800e2bd520,20,55),(0x959fe8e30700b0,21,49),(0x111f627a480438,21,53),(0x724a1c9d7992f0,22,53),(0xcfe607d3b13be0,23,53),(0x2835aa943ef020,24,24),(0x102193ab49721a0,24,45),(0x105ff41046c480,24,47),(0xc07fa5b37b1940,24,57),(0x11b7da084fd820,25,29),(0x1de0e58dbcb30b4,25,49),(0x20553a02837f0,25,51),(0x571f2d146a58f8,25,53),(0xe047c076d7b25c,25,59),(0x3daf68c9f2b628,26,53),(0x18c90b53d81dd12,26,59),(0x8b841dee0e9554,27,59),(0x221c1ea3a640370,29,36),(0x3266bdc135490,29,39),(0x3fd20efcbf3958,29,54),(0xc79492f75d6b14,29,59),(0x10e028b9d97c4a0,30,53),(0x92a2b68b5ab94c,31,49),(0x5ef8b794d59028,31,51),(0x2520aa0808af50,31,53),(0x5f8fd66db36b0,32,32),(0x1a777df38e1c4d0,32,36),(0x40035d2f59e078,32,46),(0x8c10aae6433f40,32,49),(0x3a67578ceb384c,32,50),(0x53834e8e53c858,32,52),(0xc3f8f9e7856eb8,32,53),(0xa2368b47b148a0,32,57),(0x241097380fd3ee2,32,59),(0x137e2dee9c9c780,33,36),(0x1f9be5698ddd620,33,49),(0x8f01dd60cd798,33,51),(0xdb702af5758fc,33,59),(0x27a43553250a2c0,36,46),(0x2dc95b23cc7e210,36,47),(0x9599db32dffdb70,36,55),(0x2d6f0bed1e996e8,36,58),(0x144510309f9e24,38,49),(0x10e88e1aab6428,38,52),(0x1bc152e96fc2da,38,59),(0x3940777e76aab0,39,48),(0xc9ee2877dad40,39,52),(0x1f029c3766c57e,40,49),(0xd8544b68baa5c,40,59),(0x3dfa322635c24,42,53),(0xe4becea4ac79e0,44,44),(0x283d2804c7744ec,44,52),(0x161b96b2eac84b4,45,55),(0x1b403a7dff24d20,47,47),(0x19cef55c1d8fc1c,47,55),(0x1b22d93f3241ec8,48,49),(0x22450afe5982a9,48,59),(0x6c48ca31255a2,50,58),(0x1863df9d386b7ac,51,55),(0xedf7ba2b7569dc,52,54),(0xb7485e0302eda4,53,53),(0x44da8e91dea7fd,53,59),(0x2f04489a846ae74,55,57),(0x21937dcbedc5a80,57,57),(0xacf72a09b3b528,57,58)]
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
theorem conclusion : AffineWireTree.Solves t7879 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7879

namespace W113Vega13.C00.N7880
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7880
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7880.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x219b2,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,24117,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2b8c5,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,43376,0x100100211100,[.raw 2 0x37dfd5f 30 0x12b02323719354b34323119304b2f192d0128042728190a160a15019619]⟩,⟨2,0x2a72b,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0x1f9ed,0x110101001112,[.raw 2 0x35ddf57 12 0x13701320131020208012d02]⟩,⟨2,0x1928b,0x110101000112,[.raw 2 0x35ddfd7 12 0x13702020401320131012d06]⟩,⟨2,79047,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,24549,0x210010000111,[.raw 2 0x3df7fd5 12 0x13002013601320131020c08]⟩,⟨2,45746,0x110201000011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,25648,0x1001010111002,[.raw 2 0x1f7757f 12 0x1320131012d060137020204]⟩,⟨2,27564,0x1120101010001,[.raw 2 0x17dddfd 6 0x12f02013402]⟩,⟨2,7496,0x100101210001,[.raw 2 0x37dddfd 14 0x136013101300224080134020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7880.length) := [(3799,0,0),(8033,0,1),(7377,0,2),(7689,0,3),(8196,0,4),(7993,0,5),(7739,0,6),(7521,0,7),(7590,0,8),(7564,0,9),(8035,0,10),(7797,0,11),(7843,0,12),(3565,1,1),(7340,1,2),(7726,1,3),(7457,1,4),(7468,1,5),(7828,1,6),(8258,1,7),(7917,1,8),(7895,1,9),(8018,1,10),(7430,1,11),(7636,1,12),(0x29ab5,1,53),(3509,2,2),(7788,2,3),(8321,2,4),(7872,2,5),(7517,2,6),(8152,2,7),(7923,2,8),(7567,2,9),(8612,2,10),(7564,2,11),(7725,2,12),(3878,3,3),(7725,3,4),(7716,3,5),(7715,3,6),(7752,3,7),(7747,3,8),(7735,3,9),(7728,3,10),(7762,3,11),(7723,3,12),(0x49cea,3,52),(31284,3,53),(3421,4,4),(7319,4,5),(7927,4,6),(7885,4,7),(7776,4,8),(8142,4,9),(6955,4,10),(7653,4,11),(7670,4,12),(3734,5,5),(7787,5,6),(7960,5,7),(7803,5,8),(7929,5,9),(7514,5,10),(7634,5,11),(7617,5,12),(3811,6,6),(7787,6,7),(7749,6,8),(7615,6,9),(7976,6,10),(7674,6,11),(0x3ffa90,6,12),(0x84d1d,6,29),(0x5fd62,6,51),(0x24c14a,6,52),(0x3086df,6,55),(3619,7,7),(7559,7,8),(7617,7,9),(7462,7,10),(8060,7,11),(7818,7,12),(0x4491d,7,52),(3846,8,8),(7706,8,9),(7629,8,10),(7867,8,11),(7774,8,12),(3762,9,9),(8011,9,10),(7797,9,11),(7776,9,12),(3392,10,10),(7918,10,11),(7716,10,12),(3786,11,11),(7707,11,12),(3837,12,12),(0xb61f0,12,13),(0xad2e5,12,17),(0x55a4a,12,25),(0x3bb7e,12,33),(0xb5105,12,43),(0x1b2046,12,48),(0x236dbf,12,49),(0x2376b6,12,50),(20306,13,24),(0x93b16,13,49),(0x7fda6,13,51),(77272,13,55),(23627,14,39),(0x1ce11,14,50),(0x46609,14,53),(0x3ab7f,15,49),(84472,20,48),(0x52c52,24,35),(16919,24,38),(41921,24,39),(84127,24,46),(0x931ed,24,47),(0x81249,24,49),(0x9dfd4,24,50),(38158,24,51),(0x5c0cf,24,52),(0x7dbad,24,55),(39404,25,29),(30760,25,46),(0x7c193,25,49),(0x2849c,25,51),(2299,29,38),(67320,30,52),(0x72101,32,43),(90996,32,46),(0xabc95,32,49),(0x47415,32,50),(0xf3465,32,55),(13842,33,39),(0x192e9,33,46),(0xd2d25,33,55),(0x22f5f,35,43),(0x11e97d,35,52),(0x150247,36,52),(1795,38,49),(16786,38,50),(4696,38,51),(25896,39,53),(0x5a0b9,43,46),(7852,43,52),(0x4fab6,46,48),(0x1c461,46,50),(0x36ebc,46,52),(0x506ae,47,50),(0x10df6a,48,49),(0x211015,48,50),(34432,48,52),(89294,48,53),(0x831e0,48,55),(0x19e994,49,49),(0x310c96,49,50),(0x5bc56,49,53),(0xf3dbf,50,50),(0x1d1ee,50,52),(0x1bed8,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(901,![16,6,34,-1,-34,-12,11,-9,-4,13,-40,5,-2]),(595,![16,-40,-13,1,-23,-19,0,35,13,13,7,-19,-7]),(72941,![2,-1,3,0,0,1,-4,1,0,-4,0,-2,4]),(57239,![2,2,-1,2,1,-4,0,2,-2,1,1,2,3])]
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
theorem conclusion : AffineWireTree.Solves t7880 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7880

namespace W113Vega13.C00.N7884
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7884
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7884.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x24a40,0x110101001112,[.raw 2 0x35ddf57 10 0x1370202020106012d02]⟩,⟨2,0x3b3bc,0x200100111100,[.raw 2 0x3fdf55f 25 0x12b022337193301270e19041404120410120e120d1e0c6915]⟩,⟨2,75771,0x110101002011,[.raw 2 0x35ddff5 10 0x1370201040138020c04]⟩,⟨2,24447,0x1120101010001,[.raw 2 0x17dddfd 6 0x12f02013402]⟩,⟨2,99268,0x1010121100,[.raw 2 0x3f7775f 8 0x13802012f020104]⟩,⟨2,16845,0x1001020111100,[.raw 2 0x1f7f55f 10 0x138020c04012c022404]⟩,⟨2,2272,0x110101201100,[.raw 2 0x35ddf5f 10 0x12e020604012d020104]⟩,⟨2,15636,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201370202020106]⟩,⟨2,0x19280,0x100101012001,[.raw 2 0x37dddfd 8 0x136020134020c04]⟩,⟨2,61226,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1380224020c06012c02]⟩,⟨2,21728,0x21010101110,[.raw 2 0x3f77757 6 0x13402012f02]⟩,⟨2,459,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,54686,0x1211011000011,[.raw 2 0x1d75ff5 25 0x2337193301270e19041404120410120e120d1e0c6915012b02]⟩,⟨2,0x1882e,0x1001010210011,[.raw 2 0x1f77df5 10 0x12d020104012e020604]⟩,⟨2,31521,0x1011011200011,[.raw 2 0x1d75ff5 30 0x1fa371933192f0429012701fa23781964156414280d320a048d17012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7884.length) := [(21610,0,0),(41062,0,1),(40840,0,2),(41040,0,3),(43423,0,4),(41341,0,5),(41469,0,6),(42093,0,7),(41867,0,8),(41581,0,9),(41646,0,10),(41438,0,11),(41403,0,12),(20612,1,1),(40987,1,2),(41255,1,3),(41636,1,4),(42368,1,5),(42120,1,6),(42827,1,7),(42539,1,8),(41980,1,9),(42371,1,10),(41651,1,11),(41943,1,12),(84024,1,29),(0x1e7381,1,36),(0xf9769,1,47),(0x3a4992,1,48),(20263,2,2),(40892,2,3),(41528,2,4),(42451,2,5),(42210,2,6),(43252,2,7),(42733,2,8),(42060,2,9),(42536,2,10),(41511,2,11),(42008,2,12),(87088,2,39),(0x8b0cb,2,50),(20601,3,3),(41500,3,4),(42245,3,5),(42106,3,6),(43050,3,7),(42515,3,8),(42086,3,9),(42350,3,10),(41661,3,11),(42042,3,12),(21683,4,4),(41499,4,5),(41542,4,6),(41361,4,7),(41470,4,8),(41534,4,9),(41588,4,10),(41535,4,11),(41425,4,12),(21350,5,5),(42317,5,6),(41177,5,7),(41974,5,8),(41877,5,9),(42261,5,10),(41894,5,11),(41971,5,12),(21031,6,6),(41761,6,7),(41962,6,8),(41970,6,9),(42044,6,10),(41905,6,11),(42035,6,12),(0x377c64,6,55),(20727,7,7),(41406,7,8),(42099,7,9),(41386,7,10),(42670,7,11),(42186,7,12),(20805,8,8),(41974,8,9),(41794,8,10),(42179,8,11),(42088,8,12),(21011,9,9),(41923,9,10),(42085,9,11),(42037,9,12),(20973,10,10),(42013,10,11),(42034,10,12),(20942,11,11),(42082,11,12),(0x7c817,12,12),(0x83cca,12,24),(0x38f1fb,12,51),(0xb40a8,12,53),(0xf78d2,12,54),(41024,13,25),(21682,13,51),(87182,14,51),(0x1bcf6,14,55),(36795,17,50),(72329,20,32),(73938,20,36),(21187,21,50),(0x277c2,24,32),(0x7dda6,24,50),(42026,24,52),(81352,24,53),(0x2248d,24,55),(74162,24,56),(0x3d29c,25,29),(95855,25,53),(0xc2c8d,25,56),(98986,29,29),(17064,29,32),(0x5b4fd,29,36),(9260,29,39),(0x2b612,29,50),(45787,29,52),(0x58c8f,29,53),(0x840aa,29,55),(0x4ecf9,32,36),(0x63652,32,43),(0x1907b,32,46),(0x22e2f,33,51),(0x24165,33,55),(0x66706,35,54),(0xedf12,36,36),(0x459a0,36,43),(0xaab4d,36,46),(0x28d10b,36,49),(0xd746c,36,53),(559,39,39),(4232,39,46),(53690,39,50),(14408,39,52),(4828,39,56),(62601,43,43),(18521,43,46),(0x36df9,45,56),(0x5e534,46,54),(0x1e81db,46,56),(0x32a0d,47,53),(0x106de3,47,55),(0x4efae,48,48),(11582,48,49),(97589,48,52),(78131,48,53),(0x1761bf,48,55),(0x7960c,49,50),(0xcf0ce,49,53),(0x239b5,49,54),(0xe72bb,50,55),(0x16e1ff,51,56),(0x4b79f,52,54),(0x113e3f,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(61642,![0,1,-3,3,4,0,-4,-1,-2,-1,4,0,3]),(640,![16,28,40,30,-2,-9,-3,-33,-19,-1,-13,13,2]),(1172,![13,-4,-3,4,-4,-40,-15,31,-5,8,-17,14,6]),(17144,![4,-2,0,-1,-2,3,-2,1,-4,-4,-1,0,0])]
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
theorem conclusion : AffineWireTree.Solves t7884 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7884

namespace W113Vega13.C00.N7885
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7885
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7885.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x398c8,0x200100111100,[.raw 2 0x3fdf55f 28 0x12b027d3801c8377d334b2d02280d27321a3219640e01820d05bc15]⟩,⟨2,0x38da4,0x110101001112,[.raw 2 0x35ddf57 10 0x1370202020106012d02]⟩,⟨2,71918,0x100101012001,[.raw 2 0x37dddfd 8 0x136020134020c04]⟩,⟨2,16903,0x100101011002,[.raw 2 0x37ddd7f 21 0x136020530052d052b021d0216041502140a0c0f11]⟩,⟨2,0x1b0b3,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201370202020106]⟩,⟨2,265,0x1001010210011,[.raw 2 0x1f77df5 10 0x12d020104012e020604]⟩,⟨2,0x2121f,0x1210111100,[.raw 2 0x3f7755f 25 0x53705360a340530052b0220021d021b04190a181415013802]⟩,⟨2,0x289df,0x1211011000011,[.raw 2 0x1d75ff5 28 0x7d3801c8377d334b2d02280d27321a3219640e01820d05bc15012b02]⟩,⟨2,29476,0x210010000111,[.raw 2 0x3df7fd5 30 0x13002193832367d35022903270a210a200a1d28180a140a13141201e119]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7885.length) := [(4622,0,0),(9227,0,1),(8708,0,2),(7748,0,3),(9068,0,4),(9184,0,5),(9392,0,6),(9078,0,7),(7992,0,8),(9370,0,9),(8242,0,10),(8180,0,11),(9475,0,12),(3730,1,1),(9195,1,2),(10261,1,3),(6771,1,4),(8667,1,5),(8145,1,6),(9139,1,7),(9167,1,8),(6947,1,9),(9535,1,10),(9437,1,11),(9804,1,12),(0x3bd1a,1,32),(0x143932,1,48),(19991,1,49),(4917,2,2),(9746,2,3),(7845,2,4),(8191,2,5),(8478,2,6),(8434,2,7),(9494,2,8),(8284,2,9),(8631,2,10),(9431,2,11),(9553,2,12),(0xa751f,2,50),(0xc036b,2,54),(3709,3,3),(9175,3,4),(8369,3,5),(9090,3,6),(8846,3,7),(9926,3,8),(9350,3,9),(8971,3,10),(8617,3,11),(8959,3,12),(3066,4,4),(8592,4,5),(9746,4,6),(10296,4,7),(8724,4,8),(8965,4,9),(9763,4,10),(8387,4,11),(10275,4,12),(3745,5,5),(9606,5,6),(10125,5,7),(8565,5,8),(11095,5,9),(7679,5,10),(8703,5,11),(7906,5,12),(3676,6,6),(8636,6,7),(8027,6,8),(7611,6,9),(9002,6,10),(9272,6,11),(7729,6,12),(0x126fc4,6,29),(0x1209bd,6,51),(0xea802,6,52),(0x131b5e,6,55),(3935,7,7),(7832,7,8),(8370,7,9),(8765,7,10),(8415,7,11),(8787,7,12),(5136,8,8),(7632,8,9),(9900,8,10),(9560,8,11),(8801,8,12),(3037,9,9),(9976,9,10),(8802,9,11),(8699,9,12),(4431,10,10),(8994,10,11),(7698,10,12),(0xd07c0,10,50),(4417,11,11),(9288,11,12),(3687,12,12),(24127,13,29),(0x45c0c,13,51),(0x54280,13,56),(34778,14,25),(489,14,39),(0x1a53d,14,50),(0x29b69,14,52),(0x3587a,14,55),(40692,16,24),(0x6fd5c,20,32),(85268,21,53),(0x308cd,24,25),(0x1f2ee,24,35),(0x3265c,24,36),(24800,24,39),(1497,24,41),(0x25826,24,45),(0x1872e,24,46),(0x88807,24,51),(0xcf8f9,24,52),(0x3963e,24,53),(0x86d83,24,55),(0x3efc0,24,56),(96966,25,29),(0x52032,25,47),(0x1bb1a,25,49),(0x6056b,25,52),(0x1a5a3,25,53),(2462,29,32),(623,29,50),(0x4f65a,29,52),(0x2d30f,29,53),(0x23f62,29,54),(60325,32,36),(0x3d0b7,32,43),(0xd154d,32,54),(0x32ce8,32,56),(967,33,39),(0x86026,33,46),(75054,33,51),(0x4945a,33,56),(0xe01a5,36,52),(6486,38,52),(39974,39,48),(5759,39,49),(14178,39,52),(88032,46,54),(0x4d295,47,54),(0x7089f,48,50),(0x3474b,48,51),(0x14520f,48,52),(9696,48,54),(0xd8133,48,55),(0x123270,49,50),(0x20c66,49,53),(0x2eb18,49,54),(0x53b92,50,52),(97013,50,55),(0x40c1b,52,53),(52467,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(96061,![2,0,-1,2,-2,-4,0,3,1,1,1,-1,1]),(952,![27,11,-5,-27,3,7,-8,20,-40,9,-22,-13,24]),(61417,![0,2,3,3,-2,-2,1,-1,1,-1,-1,1,4]),(486,![18,11,-24,16,9,-39,-13,18,-9,40,-12,6,3]),(191,![15,-27,2,-12,-40,-10,-20,38,-5,-18,7,5,14]),(729,![0,23,-5,-40,3,16,5,6,-22,15,-1,-18,40]),(489,![13,-8,-10,15,38,38,-38,-24,-30,-40,9,7,-12]),(411,![4,-10,-40,1,22,-7,2,14,-1,24,18,-14,-12]),(2267,![7,-23,-30,-9,26,40,6,-7,-38,4,-1,-11,-18]),(580,![24,14,-40,12,17,-32,-33,26,-22,25,13,-3,37]),(490,![6,-17,0,-40,-30,-2,12,33,-4,14,-8,-9,6]),(63,![0,33,15,-34,40,-16,-11,7,3,19,-24,1,-34])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t7885 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7885

namespace W113Vega13.C00.N7888
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7888
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7888.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xffedc8ebb1777fc97578c,0x110101021100,[.raw 2 0x35ddf5f 8 0x13902012d020104]⟩,⟨2,0xf9a25d3b847d250051b74,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x5d9d8981f98b574f2eedc,0x110101021110,[.raw 2 0x35ddf57 8 0x139020104012d02]⟩,⟨2,0x3723be82c8db392858b64,0x210010000111,[.raw 2 0x3df7fd5 30 0x13002193832366435192f012804270a200a1d28180a141e130a1201e119]⟩,⟨2,0x469a18baf8c1e9aaf7668,0x1120101010001,[.raw 2 0x17dddfd 6 0x12f02013402]⟩,⟨2,0x59026056be91edd73e15c,0x100101011002,[.raw 2 0x37ddd7f 31 0x136021e370f300f2f0f2e142d012a0a240221081d02181a160c150214641b]⟩,⟨2,0x8fed6f47bfb58c4cc88e8,0x100101012001,[.raw 2 0x37dddfd 8 0x136020134020c04]⟩,⟨2,0x17d09f4eabb69972011c8,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x4a35c2cb415ded406dabc,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1451b5a0e4e24a2f27018,0x1010121110,[.raw 2 0x3f77757 10 0x1370136013406012f02]⟩,⟨2,0x666160ea447e4d947f758,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7888.length) := [(0xb2f0ed71e7e4d4c0527de8,12,12),(0x61fdefba9c00a61343ea8,12,13),(0x747f849cfd2fb829d6a28,12,16),(0xeb34b17b208d931f6d918,12,20),(0x35b01508d2b635373b5120,12,26),(0x50b92530b2c200347b82bc,12,53),(0x285d885f616927391ff5e8,12,56),(0x1922fc03a2fa2e3b2c9bc8,13,51),(0x2930c6af5b72afbf7193c,13,54),(0x5054f42161ab9c4942f10,14,14),(0x2e0882934203c4467eb70,14,29),(0x33addbb0e9415ebf3c01c,14,48),(0x1c08dd34f4213d9d2aae0,15,54),(0xa567a6bd5d4469823904,16,56),(0xade6799d20d5d87eca7bc,17,46),(0xbc5e3f5979a394808b1d8,19,54),(0xe140b7eea5d0b6db7a950,19,55),(0x270e434d5e623563d8800,20,24),(0xc0950c1f06aee29e482d0,20,47),(0x130ed43859ae535076e998,20,50),(0x10d2aaf11bee0288c53c08,20,53),(0x2210afd50a7d66e0a9a5fc,20,55),(0x74c0e90748dac30cb9d5c,21,29),(0xd09b60fb1a2754a49300,21,39),(0x10a3478699109abafcfc94,21,57),(0x321057e841694ce74f1a8,22,24),(0x12963477cd4575905b19b4,22,50),(0x120825de4b7e4a00b87d4c,22,51),(0x9aedc7d1d488d26b5b50,22,55),(0x941fc6998d151fb086b60,23,51),(0x1c2f7845431df67b24bb8,24,25),(0x2875a91a542a9e808b390,24,39),(0x11ba7364c7d761e233054,24,40),(0x1030f30b7d32004feeef4c,24,51),(0xbdf503e06870a2af4ec10,24,56),(0x20f6c3331c778704e191c8,25,25),(0x1198399f59eb7b88aea0e4,25,29),(0x1ead3e884d37503790b98,25,36),(0x2e2a45ff40f86a56c52334,25,46),(0x153e7c431b44aaeabfe444,26,43),(0xc8f476088a074bd0dd77c,26,46),(0x10d6568494955bba282b8c,26,51),(0x3c0c11d30e8326e7e60358,26,54),(0xf22792dad4c78bb3b6f4,29,29),(0x2767c8199581631b2c9c4,29,31),(0x3abd1e8a8f88e54597264,29,32),(0xb53080f169e4ca71fead2,29,33),(0x1126d0e77fdf9cea840cf,29,38),(0x3a51d274aa8ba0c664898,29,39),(0x12c839df174c5ec254eca,29,47),(0x22c8e93d187398028dc2c2,29,54),(0x98ce63e086fbf31a11df0,29,56),(0x7c9870e90ca01cdad71eb,29,57),(0x1182ef193df2925d789ee0,30,36),(0xbd4d51ea7f54ce40d5bf4,31,48),(0x1376ac3d094539871a0cc,31,57),(0x390269470f321a2f242cc0,32,46),(0x99d5067673f0c85bc7ec4,32,52),(0x104dbef3b9b6a30004cf8,33,48),(0xf12f0ac630e7bab841c8,33,54),(0x45a7fcc88c074c396e3a4,36,38),(0x1c3c2070ce8736a27aec8,36,39),(0x2d41b28346b6332ce168,38,51),(0x27abb40e15bd3ec66dd72,38,54),(0xc5026fc2668e7a01a22,39,39),(0x4895a9f621a7a20064732,39,48),(0xc7ab9f20562c05c6d5c6,39,52),(0xc7477f296b844e92c854,39,55),(0x7db4330fae4697226ec8,40,54),(0x58a1b697fb9b2cebc740,40,57),(0x58e25358d1248cdd89a70,41,54),(0xa53866f5cbec8052a71a,42,57),(0xc06939a2e4afad2e9d58c,43,43),(0x1cdb17511f853782546776,46,52),(0x10f2ffc3ceaf468082cfb0,47,47),(0x13ba691ffb3193af3caa52,47,56),(0x21445d7d4ae4a84d9c9acc,47,57),(0x7de22385c4fcb719d390,50,50),(0x307928de4bba8f02209b1a,50,56),(0x995dda9c867c4eed83ec,53,53),(0x11358abbf1bd60e45ea520,53,56)]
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
theorem conclusion : AffineWireTree.Solves t7888 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7888

namespace W113Vega13.C00.N7889
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7889
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7889.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x13528c7beacc401f648,0x110101011102,[.raw 2 0x35ddd5f 12 0x1360134012f020208013902]⟩,⟨2,0xd481cc69ee89243948,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013902]⟩,⟨2,0xf784d9f2a227ee1c6e,0x100101012001,[.raw 2 0x37dddfd 8 0x136020134020c04]⟩,⟨2,0x25803892b02feffc6f8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x223fe42791a80a8ae6,0x100101011002,[.raw 2 0x37ddd7f 31 0x136021e370f300f2f0f2e142d012a0a240221081d02181a160c150214641b]⟩,⟨2,0x1edcb48ad9e0cedc032,0x110101011002,[.raw 2 0x35ddd7f 12 0x1360134012f060139020204]⟩,⟨2,0x17d3370f9b3fcf2c0fc,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xfeb636a97e57670b4a,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x3d6aff3d54f40aae0a,0x1010121110,[.raw 2 0x3f77757 10 0x1370136013406012f02]⟩,⟨2,0x351d82a7f7d865705a,0x1011011200011,[.raw 2 0x1d75ff5 12 0x1390134012f020608012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7889.length) := [(0x285969f3896b74cd134,6,21),(0x39c3f5f28386a1e63c,6,27),(0xe8ad32ee6031647cf08,6,29),(0x5fcd1e5bb759eb733e,10,39),(0x71d9d3d621cc8f5924,12,12),(0x51d0e5cd0a870a8eb4,12,13),(0x6f9b504234c27165512,12,53),(0x72173c1a9ce986a1d6e,12,56),(0x6acde9ce62e537fc10,13,20),(0x17b0c7b8928d7bbe76a,13,47),(0x14bebbb80d964744b24,13,50),(0x3afc21b3eae31f2bb2,13,51),(0x6a8a863d02ac744ec9c,13,54),(0x1d6babc959281c4fcf4,14,14),(0x169940585ca27982eb8,14,20),(0x2956926498a6aaa72,14,39),(0x33a0006be77a7098c94,14,47),(0x27eefb4ccd09fb2ba44,14,50),(0x23f2b41532aa290b69a,14,51),(0x442e6b539e44ba1560c,15,54),(0x1b6dc176128c2294684,16,24),(0x487816d51d578c07e10,16,56),(0x1dcef9e1a56a5a4006a,17,55),(0x4ea7a6c8d339eb7a90,18,24),(0x14cdfc8ae2aeacdb978,19,55),(0x238938b03cb8e036338,20,24),(0x1694c09c81527d1834,20,38),(0x74186ab339029b00cae,20,47),(0x92c84f130508176839e,20,50),(0x55a3c6e10caea813ec0,20,56),(0xdfc96bc781df487824,21,32),(0x244e9eb64b402a71c,21,39),(0xeaf8507af1dcf78668,22,24),(0x12ec5556309ed77c92e,22,48),(0x18f13ded68703a76230,23,29),(0x3e50a9350716c6f846,24,39),(0x20dd4294edd4c4db3c,24,40),(0x4f04a109a8f5c70094c,24,51),(0x279d2b15802c7ad39d8,24,53),(0x54aecf7ac25bd24fd2e,24,54),(0x293e37063a62bc5741a,24,56),(0x5be864934cf7e417b00,24,57),(0x1517b9a0f96529ffaf0,25,25),(0x13f9eb80e79804a109c,25,29),(0x2171dace76084b22690,25,36),(0x1405498828fc52d3b0,29,29),(0x29d653a0291b28520c,29,31),(0x116ec9858e49f049664,29,33),(0x916727cf983411f08,29,38),(0x4fb44f79af742c7bdc,29,39),(0x368a993c004d15bbe6,29,49),(0x2633130cee5076bffee,29,54),(0x112b8a2248474052ca2,29,56),(0x7319c70f2871aafe860,32,36),(0xd9c100a4b8ad20dcc,32,39),(0x6d79aea18d958b1396c,32,46),(0x1b5fd10f44201ac30b2,32,52),(0x2084b8cea131ef22512,32,54),(0x1a8dec0d21bf59f2d9c,33,43),(0x1a87ecd349a4eb2b25a,33,53),(0xa91dec65b1d8d98e1a2,33,54),(0x4572d388ce5bea6c24,36,38),(0x9fbea113d33d1e7a3e,38,54),(0xc70458866b4bec9d0,39,47),(0x1b6bf307242dc19a58,39,48),(0xc779f74ab57c9156d,39,55),(0x8934df39338010493,40,48),(0x21136bf3ba4196764a,42,48),(0x297f0e1339a10f3fc65,43,43),(0x29d86d66d6568c4620,46,46),(0x17b63f48035a09d6275,47,51),(0x9f7b05ee3c42a279ddf,47,54),(0x698c8beb20fff86f2b2,47,57),(0x5e48d82ebf6efc5283b,48,57),(0xe1cc73f7ad0473e120,51,51),(0xe9f1c74e96733016824,51,56),(0x25351661b6689128b9f,53,56),(0x8da2059f6ad15ae0f40,54,56),(0x51d244e937ec0cb950,55,55),(0x3549c678082711b0c4a,55,57),(0x66b5a2c2e530ab0ea9,56,56),(0x9f05c2063a96cb11670,56,57)]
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
theorem conclusion : AffineWireTree.Solves t7889 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7889

namespace W113Vega13.C00.N7890
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7890
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7890.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,64966,0x110101011002,[.raw 2 0x35ddd7f 14 0x136020a04013801310130020108]⟩,⟨2,0x418e9,0x110201011011,[.raw 2 0x35fdd75 10 0x136020a020106013802]⟩,⟨2,0x498cf,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,61855,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,37669,0x1001010120110,[.raw 2 0x1f777d7 8 0x137020136020a04]⟩,⟨2,86697,0x1001010210011,[.raw 2 0x1f77df5 10 0x12d020104012e020604]⟩,⟨2,40288,0x1210101100,[.raw 2 0x3f7775f 12 0x1380136013406012f020104]⟩,⟨2,38839,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,99463,0x1011010102110,[.raw 2 0x1d777d7 8 0x134020c04013602]⟩,⟨2,439,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7890.length) := [(4664,0,0),(9270,0,1),(9212,0,2),(9098,0,3),(9178,0,4),(9187,0,5),(9385,0,6),(9189,0,7),(9183,0,8),(9083,0,9),(9346,0,10),(9202,0,11),(9115,0,12),(4743,1,1),(9012,1,2),(8988,1,3),(9320,1,4),(9121,1,5),(9569,1,6),(9271,1,7),(9261,1,8),(9431,1,9),(9120,1,10),(9014,1,11),(9015,1,12),(74150,1,33),(0x6a3ae,1,47),(0x3dee40,1,48),(4768,2,2),(9452,2,3),(8972,2,4),(9257,2,5),(8913,2,6),(9108,2,7),(9202,2,8),(8849,2,9),(9604,2,10),(9440,2,11),(9388,2,12),(4559,3,3),(8924,3,4),(9125,3,5),(9479,3,6),(9478,3,7),(9368,3,8),(9135,3,9),(9186,3,10),(9186,3,11),(9158,3,12),(0x3f685,3,47),(4743,4,4),(9227,4,5),(9535,4,6),(9443,4,7),(9205,4,8),(9539,4,9),(8616,4,10),(9010,4,11),(9049,4,12),(0x39fe8,4,49),(0x60bbdf,4,54),(4668,5,5),(9276,5,6),(9326,5,7),(9229,5,8),(9222,5,9),(9021,5,10),(9107,5,11),(9133,5,12),(4337,6,6),(8776,6,7),(9093,6,8),(9281,6,9),(9441,6,10),(9329,6,11),(9386,6,12),(0x4a0d2,6,29),(0x1b5916,6,48),(0x13b6fd,6,56),(4521,7,7),(9060,7,8),(9312,7,9),(9147,7,10),(9359,7,11),(9389,7,12),(4636,8,8),(9181,8,9),(9434,8,10),(9284,8,11),(9310,8,12),(4858,9,9),(8750,9,10),(9096,9,11),(9179,9,12),(4996,10,10),(9306,10,11),(9225,10,12),(4646,11,11),(9237,11,12),(4620,12,12),(68946,12,24),(0x8fe63,12,33),(0x822d6,12,47),(19808,13,14),(7001,13,29),(96217,13,51),(0x52459,13,56),(75040,21,48),(0xe3196,24,35),(0x10d7cb,24,36),(40470,24,39),(0x94ff4,24,45),(40587,24,49),(0x870fa,24,51),(39343,24,52),(0x344b0,25,29),(0x2026c,25,33),(0x4c72b,25,48),(0x75c31,25,53),(0x2f66b,25,55),(958,29,39),(0x22c0f,29,48),(23196,29,50),(158,29,53),(0x1e48c,29,54),(0xfeb49,32,36),(0x9bce3,32,46),(0x80e14,32,49),(47714,32,51),(0xc6b97,32,56),(0x824c5,33,35),(0x87ffb,33,36),(19585,33,39),(0x6b26a,33,51),(49326,33,53),(0x6ae9a,34,54),(50853,35,48),(0x56603,35,54),(0xd2152,36,48),(0x235465,36,49),(0x657a4,36,54),(0x2b217e,36,55),(9332,38,52),(3763,38,56),(58994,39,47),(11294,39,48),(14861,39,55),(0x46ccf,45,54),(0x55ceb,46,52),(0x1679ae,46,54),(0xc002e,46,55),(0x195f20,47,48),(0x10cc01,47,49),(0x235047,47,54),(0xfe9cb,48,48),(0x134b7c,48,49),(0xd7896,48,52),(0x9d48c,49,49),(0xa596e,49,54),(0x230e07,49,55),(0x25b54,51,52),(0x284c8,52,52),(0xd30f0,52,53),(0x135670,52,54),(0x8ba7e,54,54),(0xaec56,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1104,![7,15,-13,23,17,7,-40,-27,-12,0,12,12,13]),(1263,![19,0,4,-19,9,40,-4,-14,-4,-32,-1,-27,-24]),(40695,![2,-4,-4,2,-1,0,-3,3,2,2,2,-4,-1]),(1180,![9,40,-23,-9,-4,-11,29,-21,17,10,39,-13,-6]),(47210,![3,1,0,-2,1,-2,-1,1,1,-2,-1,-1,4]),(88,![2,-15,27,8,-31,-4,-4,-4,5,-30,40,12,8])]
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
theorem conclusion : AffineWireTree.Solves t7890 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7890

namespace W113Vega13.C00.N7895
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7895
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7895.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x6ddccbcd04a8f634b5336a,0x210010000111,[.raw 2 0x3df7fd5 24 0x1300203c23504290b2702de242821461d6e186e1205d511]⟩,⟨2,0x270f90cb4e1e4c5b35b046,0x110020000111,[.raw 2 0x35fffd5 25 0x130022d3a053705320327282402200a1d14191e180e175015]⟩,⟨2,0x49e9b5c8105f4e12a2eaa,0x110010000112,[.raw 2 0x35f7fd7 19 0x130020a310a24011d011b0118011401120a0f]⟩,⟨2,0x400abbea3592f9525407d6,0x200100111100,[.raw 2 0x3fdf55f 32 0x12b02053a2d3923355a33412f0427081f081d1c19081704121c0e040d01be1b]⟩,⟨2,0x5ae7b3ea112aa8a4288444,0x110120001110,[.raw 2 0x35dff57 8 0x13202012d020604]⟩,⟨2,0x4e63dde12575e733cf4c76,0x1000120111100,[.raw 2 0x1fdf55f 19 0x5390535053014240220021906180f0f012c02]⟩,⟨2,0x1838eddc7c4ea63ac1be0e,0x1211011000011,[.raw 2 0x1d75ff5 32 0x53a2d3923355a33412f0427081f081d1c19081704121c0e040d01be1b012b02]⟩,⟨2,0xba0210d20ed36db7af4d2,0x2011010000111,[.raw 2 0x3d77fd5 8 0x138020135022404]⟩,⟨2,0x38731e774b8413ef2c8134,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x12d020132020604]⟩,⟨2,0x33c0ad3944fd1f5632946,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x65c9176a2abfae428053d2,0x120001011001,[.raw 2 0x37fdd7d 24 0x13a0203c2360b2a042902de242821461d6e186e1405d511]⟩,⟨2,0x1d490e6bdef5314cf0a69a,0x110001021001,[.raw 2 0x35fdf7d 30 0x13a02463819371e361e305f2b042764240c211e1d321936180213018219]⟩,⟨2,0x11b451d13006a6e326486,0x1011011020011,[.raw 2 0x1d75ff5 32 0x7d3a32396438193719361932032702266424321d46192818320601af1b012b02]⟩,⟨2,0x31570e7b1a6f9c35009a2,0x1021010100110,[.raw 2 0x1f777d7 25 0x136021e3a052f052e1424041f061d04180217021402122815]⟩,⟨2,0x23a04e734e3ac8e5435d2,0x1120101010001,[.raw 2 0x17dddfd 6 0x12f02013402]⟩,⟨2,0x327c056360a02c1080710,0x100101211001,[.raw 2 0x37ddd7d 12 0x131012c012b022408013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7895.length) := [(0x3a8d2c657b0793b241e674,2,39),(0x19480dac2403067ed906cc,6,39),(0x60579ed7502f495ca93a78,13,51),(0x17bd3760b7c4ebf9a47b782,13,57),(0x88307716edc1e37ef91610,14,48),(0x860785aafd9be2f609a98,14,57),(0x2b2ee9ab15e1ef2136cd3c,15,29),(0xd58c63437e59cc234238,15,43),(0x2529a74bf005995ec2e37a,15,49),(0xf8cf50c5f496c236695ce,15,57),(0x30939ccdb05a08d577d4ec,16,29),(0x22d0478308e6daec5636e46,16,43),(0xb8af8239e64c2b59ec285a,16,57),(0x4b27641aa67db6c6567e20,17,29),(0x8aabc255d1d9be4f7d7d52,17,43),(0x5dc61a6f4197d15b3b7212,17,53),(0x6e30834a2cb34241d63344,18,29),(0x228d7cea28ade9bdd340d4,18,57),(0x2509cacbce2abbe5e960b0,19,29),(0x6ce45686f4d3a2d6938170,19,53),(0x51dce59221b229e1d8e110,19,55),(0x7037334b507cfccd4fafac,19,57),(0x5abdcb99ccd77036f0604,20,24),(0xd59a0e3df79d772215eb0a,20,43),(0x256b03c3083878636906e0,20,46),(0x289cd564927ea2350cf7a0,21,25),(0x9e3a9ade56255ead852b34,21,36),(0x11a27999372094d8eb3da,21,39),(0xa3728dc77b26e73bc6e820,23,36),(0x1fbadfe8b77f916a20ed4e,23,46),(0x661fbe5237c205f6117d8,24,24),(0xc257b4c50fff96a4d10f7c,24,36),(0x171ea668dd5736dafce6456,24,49),(0x77e445d047427e70574370,24,57),(0x17bc4eace7ea22463b17f8,25,25),(0x674bf2753e21cf82a0496c,25,32),(0xae4f996da57f69f5ae38e4,25,54),(0x63786d5b2797ebba61ef4,26,46),(0x13aac550b540906fcbae02,26,55),(0x912ac1491e4a1f28118fc,29,30),(0x1cccd9cb11f9f3115d3448,29,31),(0x6043716ef725738f8ec26,29,40),(0x2517e3b46e5147d6ff958,29,42),(0x49d188cd98bbb052925e50,29,43),(0x10fa9ee1f3c686ee0c9ff2,30,46),(0xadb54c2df6b8ca026b374a,31,54),(0x1b4f86c7b8d39617653e8c,32,36),(0x2f45dc1d61eb77d15cf882,32,46),(0x7f2280a2ba84d1a6e3ccbe,32,58),(0x3771e542afe7b32703e6,33,39),(0x909fe805c15c23f24a73a4,33,46),(0x43f4531c9b0c09d4450268,33,55),(0x1dca5d9575785e9e65fea8,36,38),(0x1d0a39909f8622d2e4a96a,36,42),(0xa0e5ca0c9b1caa5dea79b,38,46),(0xa84170d980ea2a1e1280d,38,49),(0xb1c66de62b63aca58c6b,38,58),(0x174eab019057135fdd643,39,39),(0x8e9cc5e9054a63825309,39,42),(0x179d2d390ca063ed3f0345,39,46),(0x266a3f5844e1d7de801a6,39,48),(0x43c6d1e57db1e1d60c913b,39,56),(0x6f69e1b7dc5daf6978e36,40,46),(0xb82e09e6772bbcd008a78,40,52),(0x1fa5ba3e39a1d9bfd84f37,40,57),(0x781ddb6649a857c24df1f,41,49),(0x66ba0c59fa2bcbf2c389b,41,52),(0x331de97078278b7e61937,41,58),(0x3067c5214b98a2a907a9,42,58),(0x129c6e4e239a609366c773,45,52),(0x20c2d2e9c7717ca5007f035,49,54),(0xe0d1a9628acfa280eaf772,49,55),(0x64bddb8d3e1ebfff913ad7,51,52),(0x57cd67a5419b7fd42a1053,51,56),(0xf62cbd27b1df6e73aa3fdb,53,53),(0x760e966078461660ab9ddd,53,55)]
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
theorem conclusion : AffineWireTree.Solves t7895 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7895

namespace W113Vega13.C00.N7896
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7896
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7896.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x4425da9,0x1000120111100,[.raw 2 0x1fdf55f 19 0x5390535053014240220021906180f0f012c02]⟩,⟨2,0x7154e4c,0x210010000111,[.raw 2 0x3df7fd5 24 0x1300203c23504290b2702de242821461d6e186e1205d511]⟩,⟨2,0x3616050,0x110010000112,[.raw 2 0x35f7fd7 34 0x13002193a193904bf31192e042a012703c224281f641d5a180a171e14281204bf1b]⟩,⟨2,0x38afd93,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0xafa5f35,0x1211011000011,[.raw 2 0x1d75ff5 31 0x193914352d33232f052c0227041f041d0e19041702120e0e020d641b012b02]⟩,⟨2,0x287d4ba,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2253717,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x12d020132020604]⟩,⟨2,0x315c37a,0x110120001110,[.raw 2 0x35dff57 8 0x13202012d020604]⟩,⟨2,0xc10cec7,0x110121001110,[.raw 2 0x35ddf57 8 0x132020604012d02]⟩,⟨2,0x2810e1,0x1120101010001,[.raw 2 0x17dddfd 6 0x12f02013402]⟩,⟨2,0x72f454a,0x1001010210011,[.raw 2 0x1f77df5 27 0xa3905370a330a2d0f2b021d0a190218041402131e15012e020604]⟩,⟨2,0x3316cb6,0x110001211001,[.raw 2 0x35fdd7d 21 0x53905350f330f3105301424082002190f11013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7896.length) := [(0x482ee,0,0),(0x90019,0,1),(0x90085,0,2),(0x9035e,0,3),(0x900be,0,4),(0x9065f,0,5),(0x9065c,0,6),(0x903d2,0,7),(0x90146,0,8),(0x90145,0,9),(0x906cc,0,10),(0x8fee6,0,11),(0x8ff3c,0,12),(0x483fc,1,1),(0x905b3,1,2),(0x9014a,1,3),(0x905cf,1,4),(0x900cf,1,5),(0x8ff29,1,6),(0x901bc,1,7),(0x90351,1,8),(0x90408,1,9),(0x8ff3b,1,10),(0x90609,1,11),(0x905be,1,12),(0x4cafcfd5,1,55),(0x6e3cd877,1,56),(0x4828b,2,2),(0x90304,2,3),(0x904f2,2,4),(0x8ff94,2,5),(0x9006e,2,6),(0x90192,2,7),(0x90424,2,8),(0x903a4,2,9),(0x8ff9e,2,10),(0x9074c,2,11),(0x9065d,2,12),(0x4825c,3,3),(0x90313,3,4),(0x901e8,3,5),(0x90311,3,6),(0x9023e,3,7),(0x903f1,3,8),(0x9029d,3,9),(0x902d3,3,10),(0x903bd,3,11),(0x9031f,3,12),(0x4b5e1758,3,46),(0x4823c,4,4),(0x901b6,4,5),(0x900e8,4,6),(0x9018f,4,7),(0x9034a,4,8),(0x901b5,4,9),(0x90196,4,10),(0x905ca,4,11),(0x904ed,4,12),(0x4852b,5,5),(0x90636,5,6),(0x9037c,5,7),(0x8ffce,5,8),(0x90112,5,9),(0x907c8,5,10),(0x8fbee,5,11),(0x8fdbd,5,12),(0x4829a,6,6),(0x9047d,6,7),(0x902ac,6,8),(0x9032b,6,9),(0x90606,6,10),(0x8fd4e,6,11),(0x8fe87,6,12),(0x3ab24ae1,6,29),(0x11062686a,6,46),(0x8915322,6,51),(0x19af3fe6,6,53),(0x48257,7,7),(0x90223,7,8),(0x9042b,7,9),(0x90397,7,10),(0x90155,7,11),(0x901f7,7,12),(0x481aa,8,8),(0x90303,8,9),(0x90106,8,10),(0x9070c,8,11),(0x905a5,8,12),(0x482a8,9,9),(0x90147,9,10),(0x9045d,9,11),(0x90465,9,12),(0x48387,10,10),(0x8fd54,10,11),(0x8fe71,10,12),(0x484e8,11,11),(0x90885,11,12),(0x483d8,12,12),(0xde1ef81,13,57),(0xf9dcf3e,14,29),(0xabdf60,14,39),(0x29bb69,17,39),(0xc44e0f7,17,57),(0x512aa5a,18,29),(0x1e19a446,18,57),(0x2d99ce9,20,49),(0x6f4fff3,23,29),(0x297c4323,23,57),(0x18aeac4,24,39),(0x2374ec26,24,46),(0x50de20f3,24,49),(0x1a8d988a,24,57),(0x50cdc1a,24,58),(0x5bfe0d4,25,52),(0x583b9af,25,53),(0x2192a50,27,51),(0x96ed039,29,31),(0x2f16dde,29,32),(0x1e6b830b,29,36),(0x1077ef1,29,40),(0x239698fb,29,43),(0xa45774c,29,47),(0x9ef1020,29,48),(0xf8d234,29,49),(0x257bda03,29,53),(0x7a5881,31,39),(0xc37af0,31,46),(0x16763450,32,46),(0x2da6b3e,32,57),(0xce69e14,33,46),(0x2d3db4b,33,51),(0x9b99cf45,36,46),(0x335d2525,36,52),(0x54de296e,36,53),(0x776d07bb,36,56),(0xdf7359,38,57),(0x465b2cf,39,48),(0x73231c,39,49),(0x1f2a0f,39,53),(0x18a233e6,43,55),(0x39541b0f,45,57),(0x622c0929,46,50),(0x8ff7fa59,46,53),(0x37766315,47,57),(0x6104d3f3,48,53),(0xc201e0b0,48,57),(0x5b1914b9,49,51),(0x49d59e7,49,52),(0x8050f5bc,49,53),(0x5e32e65,49,54),(0x585a7a5f,49,55),(0x12fec8f,49,57),(0x8c0c7af,50,56),(0x1a5f04b,50,58),(0x29cc8897,51,52),(0x3b58414e,51,56),(0x6e3373d,51,58),(0x17cf5de9,52,55),(0x392cc86f,52,56),(0xed1c349,53,57),(0x323e2442,53,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x283759a,![2,-4,-3,2,-2,0,1,4,2,0,1,-2,-3]),(0x3a407,![10,7,-11,-28,16,40,-11,-5,-18,-24,19,-26,-14]),(0xf9f15,![1,9,13,-15,11,-6,-40,12,33,23,-16,-25,-7]),(0x631a4,![24,-40,-25,6,-23,16,31,12,-7,-6,29,-25,-22]),(0x2c2dc07,![0,2,1,-2,2,2,1,-1,1,-2,0,-4,1]),(0x536d19c,![2,-1,1,-1,1,1,-4,0,-1,0,0,-1,-3]),(31591,![5,-16,1,29,18,-1,2,-35,-3,-40,10,23,5]),(0x4e1d5,![19,-5,-16,0,-7,40,23,1,-20,-7,24,-39,-33]),(0x377c89,![14,-15,8,-11,13,5,-40,-6,4,-16,-1,2,-20])]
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
theorem conclusion : AffineWireTree.Solves t7896 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7896

namespace W113Vega13.C00.N7899
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7899
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7899.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xf12ac0263d8ffe102c8,0x110101001112,[.raw 2 0x35ddf57 6 0x13a02012d02]⟩,⟨2,0xc060a48ee9315a7e6b2,0x110101021110,[.raw 2 0x35ddf57 8 0x13b020104012d02]⟩,⟨2,0x1a731da5cde8bbc22302,0x120101011001,[.raw 2 0x37ddd7d 12 0x13b01330131022408013602]⟩,⟨2,0x13091d1b1d9db2cf1526,0x1001010110002,[.raw 2 0x1f775ff 6 0x12d02013a02]⟩,⟨2,0x14930cb2615f2fab8c06,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x3e7cd785ee3f2d7766c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x16ba8bf575fc5e68522a,0x210010000111,[.raw 2 0x3df7fd5 25 0x130020a3b323501271e240a1d0a18041704130a1204105515]⟩,⟨2,0x4680bee27a6c2cc4b9e,0x110101021100,[.raw 2 0x35ddf5f 8 0x13b02012d020104]⟩,⟨2,0x6267e77535f44a46cec,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xb29206aeee4b679fdc,0x1120101010001,[.raw 2 0x17dddfd 6 0x12f02013402]⟩,⟨2,0x476004501a50eb76d72,0x1021010100110,[.raw 2 0x1f777d7 12 0x13602013b01330131022408]⟩,⟨2,0x12c7ccb5ec01f54afdc,0x1101001210001,[.raw 2 0x177ddfd 14 0x13901310130020c080134022404]⟩,⟨2,0x1070cb2a8fb62d4ac48,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7899.length) := [(0x9f051b01e421a9ab89a,1,39),(0x2d8913db309b9acee44,2,39),(0xb3dc770e2c309577ebe4,3,24),(0x1adf8fecf82ce6cf38ca,13,51),(0xff22cc8f1d7ba4d09ba,14,56),(0xfa39a2cab409f674c0c,17,29),(0x1a33eca7922ed7fa77c2,17,56),(0x9f1038178af87992948,18,24),(0x7c073f3fc6c5c1611ca,18,53),(0x323ce42596298f3feb94,18,55),(0x2d77d7d668d06258266,18,59),(0x28b7c68ff80cb70c72c,20,36),(0xd36b0b1ace5dce50d98,20,43),(0xe3dc00360343edea044,20,53),(0x13f6496e28b072293bb6,21,57),(0x20631c57ef2a5196b88,22,53),(0x1b6923600dc80cf743ee,23,51),(0x56359367cba150f51c4,24,29),(0x36e9e93e0e8deb5ad758,24,46),(0x3784677c03c56d184860,24,49),(0xae145f02fcff32ca9ba,24,53),(0x10f6e8f91a6e8cf2a9a,24,55),(0x1e026ddee8f44f80b0da,24,58),(0xbd226ad683b219165c,25,25),(0x547dd748b0c9424035cc,25,36),(0xd6e3172c02e74c4ecd0,25,51),(0x26534d43b9ad62ba6796,25,54),(0x3d92ed9870a49d57d984,25,57),(0xd02d64875b40d03c162,26,46),(0x5d28c928d52403ef532,26,50),(0x20a30e9d4f98b4f0814,26,51),(0x227ba9e649f3faae301a,26,55),(0x325a3be2599a368e2f4,29,31),(0xecfe750e8f83bb020d8,29,33),(0xc6f9f8597ae8d28453c,29,43),(0xe4f9385697a9e24e480,29,49),(0xb5717c409162af4a60a,29,57),(0x47665add480bb80c751e,29,59),(0x1b9812ea3ad23771c1dc,31,51),(0x203ae3016052fb47fdf4,31,54),(0x1e2d955df1b3a01fa778,31,59),(0x646159609f48927b6d54,32,36),(0x1dfb0a1580cffc37a84a,32,46),(0x103d973304a21e223e90,33,46),(0x44380f57e42dc14e8d9a,33,50),(0x114db3c69c5ca184a58a,33,53),(0x2feb91271031ddd4b47e,33,55),(0x13788a12a9da4627347c,36,38),(0xa4ec2ca0c1b6f28aa4a,36,39),(0x249ee79a1b333f7a4446,36,54),(0x68b20c417e4fbaff37,38,49),(0x17bb6062c8e5cd2b288,38,51),(0x39072b291bf5f4aa73,39,39),(0x9391049b912e547c6b3,39,43),(0x1d7e30e8412aba20073,39,54),(0x15af5b7efb45957de55e,39,56),(0x7a60a9c2cc914602607,39,57),(0x16d80b096dfe94ba168,39,58),(0x9700c12d5333207549e,39,59),(0x2582b2c690a1696a0d4,40,51),(0xd5d8213193c191d278,40,59),(0x82ac98424019e80d3bb1,43,43),(0x60fee02f0398d3fc33,43,46),(0x188f551fd0a956fbae63,43,56),(0x5f755e923ae496a5d874,46,52),(0x5b0421ab6545fe0401de,46,53),(0x14b93b75e8a602452044,49,51),(0x70baf3b37e60f8b362d,49,53),(0x90941165f6c0735ed794,49,54),(0x4faa443ac61f52d07c6b,49,55),(0x52f7c697ef79b82e0377,49,57),(0x3a95b68e2406d5817053,49,59),(0x2dc682f5a889db6a2adc,50,53),(0xa2d14b790b6b89826be7,50,56),(0x1d2fee4a160c9eb0f76b,51,52),(0x4e49d0526b302bdbdc9d,53,53),(0x1a02c31be5f3539fd710,55,56),(0x3144c49d0bb17f7996db,55,58),(0xc6e0f36b4b9bb7cf59e,58,59)]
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
theorem conclusion : AffineWireTree.Solves t7899 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7899

namespace W113Vega13.C00.N7900
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7900
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7900.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x10b99979,0x110101001112,[.raw 2 0x35ddf57 6 0x13a02012d02]⟩,⟨2,0xc2829c2,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xd49df10,0x1001010110002,[.raw 2 0x1f775ff 6 0x12d02013a02]⟩,⟨2,0xa3d5b91,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x24ef8d4,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013b02]⟩,⟨2,0x4e2d351,0x1120101010001,[.raw 2 0x17dddfd 6 0x12f02013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7900.length) := [(0xc309c,0,0),(0x1862c3,0,1),(0x1869cc,0,2),(0x186ece,0,3),(0x1867a8,0,4),(0x186b24,0,5),(0x18653e,0,6),(0x186b0f,0,7),(0x186b9c,0,8),(0x186925,0,9),(0x18667b,0,10),(0x186908,0,11),(0x1867b3,0,12),(0xc3399,1,1),(0x186b40,1,2),(0x186a34,1,3),(0x1867fa,1,4),(0x186a5e,1,5),(0x186892,1,6),(0x1867d0,1,7),(0x1869ac,1,8),(0x186a52,1,9),(0x186727,1,10),(0x186780,1,11),(0x186a26,1,12),(0xc3403,2,2),(0x186377,2,3),(0x1869b9,2,4),(0x186ac9,2,5),(0x186b38,2,6),(0x1860d1,2,7),(0x186568,2,8),(0x186625,2,9),(0x186914,2,10),(0x186a1a,2,11),(0x186725,2,12),(0xc304b,3,3),(0x1868da,3,4),(0x186a54,3,5),(0x1865a8,3,6),(0x18664e,3,7),(0x186495,3,8),(0x186356,3,9),(0x1869c8,3,10),(0x1868f8,3,11),(0x18667e,3,12),(0x799cb5,3,24),(0x74c3f27f,3,56),(0xc325e,4,4),(0x186823,4,5),(0x186a10,4,6),(0x186bcc,4,7),(0x1867f5,4,8),(0x1867a0,4,9),(0x1867a8,4,10),(0x18660e,4,11),(0x186d92,4,12),(0xc3169,5,5),(0x186e6e,5,6),(0x186690,5,7),(0x1867cc,5,8),(0x186937,5,9),(0x186ab2,5,10),(0x186776,5,11),(0x186af4,5,12),(0xc31ce,6,6),(0x1865b1,6,7),(0x186641,6,8),(0x18667c,6,9),(0x186810,6,10),(0x1865b6,6,11),(0x18695f,6,12),(0x41c8a118,6,20),(0x8f1ba3d7,6,29),(0x2ba174b,6,39),(0x5b2e575f,6,46),(0xc3320,7,7),(0x186a00,7,8),(0x186a79,7,9),(0x186894,7,10),(0x186da9,7,11),(0x185ddc,7,12),(0xc33a4,8,8),(0x186766,8,9),(0x18680d,8,10),(0x186807,8,11),(0x186762,8,12),(0xc34e5,9,9),(0x186675,9,10),(0x1866e8,9,11),(0x186797,9,12),(0xc33f1,10,10),(0x186830,10,11),(0x186798,10,12),(0xc3236,11,11),(0x186da7,11,12),(0xc303f,12,12),(0x3a69da4,14,50),(0x72dfd8e,14,55),(0x11f4396,20,24),(0x6e16d0b,20,32),(0xdcf9b0c,20,48),(0xa1b00dc,24,29),(0x1c44e86,24,39),(0x412d4d70,24,46),(0x26eff3cf,24,49),(0x27c882d,24,52),(0x2a811a76,24,55),(0x371a9893,24,59),(0x4b5bb,25,29),(0x157c19a3,25,51),(0x7210c7c,25,55),(0x796ff33,25,56),(0x929e0d6,29,32),(0x3550c83,29,36),(0x7351fa,29,44),(0x193618ed,29,48),(0x13a2c810,29,50),(0x531ac66,29,57),(0x1e70878,32,46),(0x361ca38,32,50),(0x1685bf01,32,59),(0x2c2d56f5,33,46),(0x10fdca65,33,50),(0x52f0b35d,36,52),(0x822a0b9a,36,53),(0x23364db2,36,56),(0x1c00cf6,38,49),(0x4052a2f,39,48),(0x15eba0,39,52),(0x1a8f9d,39,53),(0x16508fee,43,50),(0x3cf48cd7,43,55),(0x1dff3798,44,51),(0x11842ba5,46,48),(0xbec4cfa,46,50),(0xc02d573,46,52),(0xca5d2e3,46,53),(0x4da52605,47,50),(0x1cc420fe,47,55),(0x6140175,48,50),(0x1011cdbc,48,55),(0x24c9199,48,59),(0x31cd9ace,49,51),(0x3c6277c,49,54),(0x9e9d01ea,49,55),(0x37c031e3,49,57),(0x15479870,50,50),(0x1b492503,50,53),(0x5933c01e,50,56),(0x13b8d8f9,51,51),(0x182f8e52,51,52),(0x2e136308,52,53),(0xcba0fe5,52,59),(0x2869192,53,56),(0x49bb3624,53,59),(0x3ecb20f1,55,55),(0x37afafd4,55,56),(0x335b4ced,55,57),(0x251f7229,55,59),(0x76d0b5f3,56,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xc2114,![6,-3,4,35,-5,-40,26,20,15,14,-4,4,2]),(0x745ca,![0,12,40,12,-13,-28,14,-26,-4,28,-11,13,11]),(21484,![14,9,-4,-22,-40,-4,27,32,-12,-4,4,-19,37]),(0x91094e,![2,1,1,0,-1,1,-2,-1,-4,-1,0,1,-1]),(0x2356f68,![2,2,4,3,2,-2,-1,-4,1,-1,-2,0,-1]),(0xbcc35,![3,-13,-7,17,4,-40,5,8,23,31,15,6,11]),(0xacd4f,![31,25,15,-25,0,-19,-16,20,-16,-2,6,-38,40]),(0x71401,![40,22,-33,-34,13,-20,16,-24,-9,3,8,20,-32]),(0x1d350,![9,-14,-24,-21,-29,40,19,24,-27,-19,20,-15,-26]),(0x5209e74,![3,-1,1,3,-3,-4,2,1,1,1,3,0,-2]),(0x1e253f,![7,24,-15,-37,-4,-17,8,18,2,40,-7,-14,4]),(0x1068df5,![4,-1,-2,-2,2,-1,-2,-2,0,-1,0,1,-2]),(0x12aeee,![7,-17,-40,-40,6,32,-12,29,-7,-18,-8,-20,9]),(23392,![19,-20,-37,20,-1,-40,-13,38,25,18,0,18,-26]),(0x2e35e4a,![3,1,2,0,-3,-2,-3,2,-4,-2,2,1,1])]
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
theorem conclusion : AffineWireTree.Solves t7900 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7900

namespace W113Vega13.C00.N7901
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7901
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7901.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 34 → CachedRows.Data := ![⟨2,0x1324dbc2f3afe266d98f358,0x1001020111000,[.raw 2 0x1f7f57f 29 0x13a01320131062330012a01265a240a2104200e1f121b0e19040e7315]⟩,⟨2,0x7455e811365b721bd500a6,0x1001010121100,[.raw 2 0x1f7775f 25 0x13a0132013102020805370533142402210220041d0219140f]⟩,⟨2,0x1d764854caedf6fb8fe2822,0x1001010120000,[.raw 2 0x1f777ff 20 0x13a02012a01290128012701265a21141a01af0f]⟩,⟨2,0x1421d704297512f17c6da8,0x1001020110000,[.raw 2 0x1f7f5ff 22 0x13a02012a01290128012701261421461f141a01af11]⟩,⟨2,0x29e91c702323d9a0cf3932,0x110101021011,[.raw 2 0x35ddf75 25 0x537053314321431142402210220041d02191413013a020204]⟩,⟨2,0x1d942c3cac96dc3bf2fa6a,0x110021000111,[.raw 2 0x35fdfd5 25 0x1300206040f3a0f320a310a24021d02180217021402121413]⟩,⟨2,0x1550cbb82de9dc76b8321ce,0x210010000111,[.raw 2 0x3df7fd5 24 0x1300203c23504290b2702de242821461d6e186e1205d511]⟩,⟨2,0x4528d6a6380576a89b923a,0x210010001111,[.raw 2 0x3df7f55 12 0x13201310130060139020c04]⟩,⟨2,0xe291ec6fdaaa0410e729ac,0x110101020011,[.raw 2 0x35ddff5 25 0x5370533142402210220041d0219140f013a01320131020208]⟩,⟨2,0x9a3c70f5c09527d33c0620,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13802012b020604]⟩,⟨2,0x294fbcdf7eb5952fb87834,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1380201390132013106]⟩,⟨2,0x1d84a8f4d504c6e2336fe,0x1021010000111,[.raw 2 0x1f77fd5 27 0x138020f3a05370f3214310a2e052c14240420021e041d0a061417]⟩,⟨2,0x5948cbcada1d78628807a6,0x1210010000111,[.raw 2 0x1df7fd5 12 0x130020c0401390132013106]⟩,⟨2,0x6b9df44e0a7dba54f8adc6,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x12d020132020604]⟩,⟨2,0x1b0ddd76ddaa8edfae0010,0x100100211100,[.raw 2 0x37dfd5f 40 0x12b0202933a02ac3702ac3403c23305d53102932c072812270dd6243c1d461902e8153c140ac61b]⟩,⟨2,0x14a2ffd057cba84ec71d24a,0x1001010210000,[.raw 2 0x1f77dff 23 0x13a0205310f2e0421041f021e02190216021504131413]⟩,⟨2,0x4af511838837ac772473dc,0x1000120111100,[.raw 2 0x1fdf55f 14 0x13a01320131022402020a012c02]⟩,⟨2,0xeb528e59c8b7389e61cd80,0x110010000112,[.raw 2 0x35f7fd7 19 0x130020a310a24011d011b0118011401120a0f]⟩,⟨2,0x531f93c3da0fdb6f11c674,0x1001201110001,[.raw 2 0x1f7d5fd 12 0x13901380131022408013202]⟩,⟨2,0x87a1357927c4059cfbbc0,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013802]⟩,⟨2,0x5ec0f7bf2d4f6ff7f48138,0x2100101111000,[.raw 2 0x37dd57f 8 0x135022404013802]⟩,⟨2,0x51d0b61432896d284490e2,0x1200101111000,[.raw 2 0x1fdd57f 27 0x135022404053805340a3305310a300a2b021d021b0218040e1915]⟩,⟨2,0x463416456e37d15396460a,0x100100121100,[.raw 2 0x37df75f 23 0x12b020f3a0538053705310221041f021d02140a060a13]⟩,⟨2,0x1d3964a75bbb34a510460ec,0x120101010011,[.raw 2 0x37dddf5 29 0x5370533142402210220041d0219140f013a013801320131012e02060c]⟩,⟨2,0x6889cc7c4910b4beff54bc,0x100101210001,[.raw 2 0x37dddfd 33 0x13901310130022408053a0a381437193405320a31052b01270a24061806162d17]⟩,⟨2,0x4137b6ca1bca715aa1a486,0x110210001110,[.raw 2 0x35f7f57 12 0x13202013901380131022408]⟩,⟨2,0x3db0bd184f201483ae2b74,0x1120101010001,[.raw 2 0x17dddfd 6 0x12f02013402]⟩,⟨2,0x26a737b79a5da80b1d91f2,0x1101001210001,[.raw 2 0x177ddfd 29 0xa3a0a39053519310f30052f052e052b0a240413060e1e170134022404]⟩,⟨2,0x41a2cbb1210b1d0cef5d24,0x11010200111,[.raw 2 0x3d77fd5 18 0x139013801340131013002240c0135022404]⟩,⟨2,0xaaec1defde9affa47eeeca,0x1021010101100,[.raw 2 0x1f7775f 29 0x13a013801320131012e02060c05370533142402210220041d0219140f]⟩,⟨2,0x4716a26d95bc9c1abc4aa,0x1001001211011,[.raw 2 0x1f7dd75 32 0x13102010404f13a02933003c22e0b2a042902de246e206e1f461b281805d515]⟩,⟨2,0x3da666d7d5ee0a7ea7447c,0x1010010201101,[.raw 2 0x1df7f5d 22 0x13a0138013202310130012e02240206100139020104]⟩,⟨2,0x38e4b3e5c23ac5e3821ec,0x10110201110,[.raw 2 0x3dd7f57 29 0x1340224040a3a0a39053519310f30052f052e052b0a240413060e1e17]⟩,⟨2,0x2232a009a30a9132351d70,0x101001210011,[.raw 2 0x377ddf5 24 0x13901310130020108013a013801320131012e022402060e]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7901.length) := [(0x131a3a6e4ed1bb2a8b2d430,14,14),(0x7ad64a4aea4c8b0c5381d0,14,48),(0x3627fe941b6b53fe52910c,16,22),(0x910d5d0d29177bd4ae5922,16,46),(0x220d180240de1cc95011b68,17,17),(0x59bf625e199cd45304b110,17,19),(0x1430ca014c727b1d662b52,17,53),(0x806b1c9dbf7b3ca03c6708,18,55),(0x16f5f45d4407e9ee0e4bc9a,19,53),(0x40c29e84006f2e2e2edc08a,19,55),(0x532b23dac312a93f39fb8,20,39),(0xcfd4c9c759d0191c1c1674,21,31),(0x18912057c82ffb09d3cbde,21,39),(0x991c18f6cd12008d3a25dc,22,22),(0x916b4dc06d1d0ec96b19cc,22,25),(0xf2f22d67715fe1c0c72f0c,22,26),(0x4f936cfc4034c873a9900,23,25),(0x4151a1657c14ec4198e47a,23,58),(0xed8b335022455445a71a,24,39),(0x5e4104295d73bc1f3d4798a,24,58),(0x106d052ec379e5820a7848c,25,27),(0x832459a3ea6323e8efbde,25,42),(0x1918a0933a4b7fcd4617b5a,26,46),(0x1c09cd15bb681b1e1f9cc82,26,53),(0x32704b5dcccb2a67a924c42,26,55),(0x468ffd6245a91f9f1bbfb4,26,58),(0x28632d748c8a86cd4f4d38,27,39),(0x350d2946a36d670857aaf62,27,58),(0x16a602948d19124c07c1570,29,29),(0xfa3e4566e7d87951603e14,29,32),(0x13fd257af54efd06943408,29,42),(0x10202d39ebef806672f9e54,29,57),(0x287f83d71c2f67160168e8,31,31),(0x7150230384a884c720512,31,39),(0x6130544beb437c8a587d0,31,40),(0xc0177cd2c85620b65a482,31,42),(0x10e797adf4a30f1345133ca,31,44),(0x53ee9c073170f3131de443e,33,46),(0x3bec34eb676fd176a82d09a,33,55),(0x198144416e03878dd2fb8d2,36,38),(0xa25a6b149d71be2da87eca,36,39),(0x62a31f5f792b00754027fe,36,40),(0x5a4c9fd62009659b4dd2d4,38,46),(0x473ad824d62d4fa3b2221f,38,49),(0x8fc345933cd140de0017,39,42),(0x1f8b305855f8c59a760886,39,43),(0x41772c8edadfa9c0646723,39,46),(0x3d21885c13297c2d1f8e9c,39,52),(0x683e3a75c408c999573e20,40,49),(0x5169c50960ff4b47735cfe,40,51),(0x6d8f35fedda4fedca0f642,40,56),(0x58e2e1f955a3c0c6f730ae,41,46),(0xcefb5c645c534a19d61705,41,49),(0x6c2661e108ece59945d6f8,42,50),(0x4285f3896bd8d92b0f70ab,42,52),(0x36f0966504373b3221cc28,42,56),(0x9f81b0dc6b03099ae527f5,42,58)]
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
theorem conclusion : AffineWireTree.Solves t7901 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7901

namespace W113Vega13.C00.N7903
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7903
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7903.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2cf0c5c0d8aa0afeda,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x552a953978c0627270,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2a82ee2fb1be3a39f0,0x120101011001,[.raw 2 0x37ddd7d 10 0x1390132013106013602]⟩,⟨2,0xd7508798213178c01a,0x210010000111,[.raw 2 0x3df7fd5 31 0x1300201af3801af3701fa35032811271e21461d01aa181e13018c1206d215]⟩,⟨2,0x6b013eea273e9e6d3a,0x110010000112,[.raw 2 0x35f7fd7 19 0x130020a310a24011d011b0118011401120a0f]⟩,⟨2,0x14fd5d0417031ba7e3c,0x120101010001,[.raw 2 0x37dddfd 8 0x139020134020c04]⟩,⟨2,0x3149a6a7b437f56830,0x1001101111002,[.raw 2 0x1f5d57f 19 0xa310a24011d011b0118011401120a0f013002]⟩,⟨2,0x29bc0ea49d4d0685a8,0x1021010101110,[.raw 2 0x1f77757 8 0x134020c04013902]⟩,⟨2,0xbcb5f060562102830,0x110121001110,[.raw 2 0x35ddf57 8 0x132020604012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7903.length) := [(0x9343511461fd79823b0,1,12),(0x275b1b4175442a3a30,1,17),(0x15657b966d2e5240a4,1,39),(0xe920deb358909295e8,1,46),(0x3a5da96ea2f16fa4ac,2,17),(0x85e6c0280d639be04a,2,39),(0x3960993518290b8df9a,2,53),(0x728b4ab45f3edec7ea6,2,56),(0x3dd854c6c721deaa34,6,29),(0x1f1df57e20eb932b778,6,36),(0x7b88ed727442925bb8,13,29),(0x85686ecb79ad1a8ac8,14,33),(0xab5fd41c0cf8ab701a,14,52),(0x41b06fba08454f91e2,15,49),(0x6dbcd02edfbe99a10c,17,43),(0xc1f8fc14b7d1ebbd4c,17,54),(0x233114acf39ceb91dc,18,52),(0xe18e9f107fa7c390,19,33),(0x11d6977f36ee66585a,20,39),(0x2a69683c545a83fb21a,20,49),(0xa72095a0c542d7ffb2,22,24),(0xd5a7c590fcf111b9e,22,56),(0x97cdb04fa61155c582,24,25),(0x82b65a63ba89456200,24,29),(0x25fe27d5e9bbe21b14,24,31),(0x9be9e9b15d7c240636,24,33),(0x5d29c83a60a635afd82,24,36),(0x10fe02e922347e7b6e,24,46),(0x2ebf859b941791ecbd4,24,48),(0x10ed815d74a20b8ee23,24,49),(0xdc7f9739caa08e8175,24,55),(0x22e9b0c3f714ceca651,24,56),(0xfe8fff90da12a4c11f,24,57),(0x5d083b7ae67fda1ca4,25,29),(0x9d5f980cea7cd6084,25,33),(0x29f47cd21db8f5f9644,25,36),(0x1a5bb19b75bed40dee6,25,48),(0x20afb69004274337c46,27,52),(0x31dea4471c92609a55a,27,55),(0x6241c4ab2af44d679c,29,33),(0x24c65e7c6abfccb2e,29,49),(0xd698f6b483ba9926a0,29,55),(0x359233c78c282445a42,29,56),(0x48ab4f795a66507e22,29,57),(0x9753c65e52159bcec8,31,52),(0x61f80c372c765ce0fa,31,54),(0xcb0c3ff7056b6121ee,31,55),(0x28988e80c114ad22ef4,32,36),(0xf41cecd0fb3410e150,32,48),(0x54ba2a965f6be0764a,33,47),(0x5e736e2a57688fb3ba,33,48),(0x14abf2f53190df57982,33,51),(0x2e755b2dfadb5c17c0,33,55),(0x20a9e0a145a549fec56,33,56),(0x3a172edd36f6d3ea7be,34,49),(0x12fd7eaac86a74f330,36,38),(0x73313b17404ec158268,36,50),(0x12b959cbf5f4fc92f3fa,36,52),(0x13090636ccc0f2489ec2,36,55),(0xc51536dbf1349725e22,36,56),(0x93a5adf2748aefd8e,39,46),(0x3d886db5e6a508aff,40,49),(0x838221ba80ba945490,43,46),(0xd32cb9a19c4aebeadc,43,53),(0x2d586cb97077c7c7d70,43,55),(0x15f1454f15278dabe27,45,49),(0x16dde205503606b10f4,46,50),(0x759ee9c4c8862add4,46,56),(0xdacb273bcf91714a6b,48,48),(0x454d244f1bc157b6226,48,52),(0x31ae25afc188427efd6,48,55),(0x2578771e7d94e208543,48,56),(0xcc0c4d40c3790e1223,48,57),(0x73c197aafceb2e85f5a,49,52),(0x32808630b6234a54b95,49,53),(0xa6629cac6e0af2611df,49,55),(0x9ce02050205c581a339,49,56),(0x2c0ce99ef5f5bdae334,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1ec1ba047089033d414,![4,1,-1,-1,0,-2,1,0,-3,-2,1,1,1]),(0x642c8e0edf698295bc,![3,-2,1,-1,1,-3,3,4,2,0,-2,-3,-4]),(0x139e7406573b7634,![22,-40,-33,21,2,-32,-32,4,-3,5,38,8,-2]),(0x22e2516a1b8617c908,![1,1,-2,2,-4,4,0,0,-2,-1,1,-2,-3])]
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
theorem conclusion : AffineWireTree.Solves t7903 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7903

namespace W113Vega13.C00.N7904
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7904
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7904.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x6691d4defa2c28,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x3dd9b88ff9f4a2,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2941d374adce26,0x210010000111,[.raw 2 0x3df7fd5 31 0x1300201af3801af3701fa35032811271e21461d01aa181e13018c1206d215]⟩,⟨2,0x6373e57023d6a6,0x110010000112,[.raw 2 0x35f7fd7 19 0x130020a310a24011d011b0118011401120a0f]⟩,⟨2,0xbc52c30b87db28,0x110101010021,[.raw 2 0x35dddfd 19 0x5370533142402210220041d0219140f013902]⟩,⟨2,0xa452a0ad7b18e,0x1001010210001,[.raw 2 0x1f77dfd 29 0x12d021e3923380a37053405301e2e01271e240c21081d0c150a063c19]⟩,⟨2,0x612c74374b60ca,0x1001010101120,[.raw 2 0x1f7775f 19 0x1390205370533142402210220041d0219140f]⟩,⟨2,0xb13f706e2c6f8,0x1201101111000,[.raw 2 0x1f5d57f 31 0x1af3801af3701fa35032811271e21461d01aa181e13018c1206d215013002]⟩,⟨2,0x1297e633be4e34,0x1001101111002,[.raw 2 0x1f5d57f 19 0xa310a24011d011b0118011401120a0f013002]⟩,⟨2,0xd4c04bd35cee0,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x9d96c693f984c,0x1011010200111,[.raw 2 0x1d77fd5 31 0x1e360a300a2f142d0a2b012a0a240421061d041a021812160815551b013802]⟩,⟨2,0x1232b955911f74,0x100101211001,[.raw 2 0x37ddd7d 25 0xf380f310f30052e052b0a24021f021d041702131915013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7904.length) := [(0x14478d4896ae052,2,56),(0x19bc903b672a54,6,14),(0x3e03eeb6cd5ba4,6,27),(0xed1b4dd3632ea8,6,31),(0xca867d72b1f490,13,36),(0x2d881174b9149c,14,14),(0xbbf2de7cffbde2,14,50),(0x29e901b5fc11e6,14,52),(0xac0a7ee70d7dc6,14,55),(0x238e0c477c3d50,15,36),(0x5728811cb980e4,15,49),(0x142627b2a233f66,18,55),(0x23243ce259b8dc,23,52),(0x2d300f93bbf558,24,25),(0x512d73e287385c,24,30),(0x237c3300a724818,24,36),(0x47fd5e3f7d270,24,39),(0x835b71a460856,24,40),(0xd0f81eb4b6e4a,24,41),(0x961326536e1e8c,24,46),(0x3f3c94ecc006b4,24,47),(0x121849522c9f424,24,48),(0x8d173620b24b02,24,51),(0x5e08f09c2f1806,24,55),(0x149f3fe103f67b6,24,56),(0x59b76c66fce200,25,29),(0x253fcbc8063a30,25,33),(0x12460d7f7d2e2f4,25,36),(0x73ad4c128c3c8,25,48),(0x1904fbe5080ea4,27,55),(0x52b9fe3f7d94bc,29,29),(0xc3c17a77a08170,29,36),(0xcbf56e617e756,29,38),(0x1ec06f906da46,29,39),(0x101d9f679a32996,29,47),(0xd865505fd64d0c,29,51),(0x1e7bf30c065bbe,29,55),(0x13fe052f4ec7a3a,29,56),(0x64d3887ed325ae,31,48),(0xb95de4c3290508,31,50),(0x11a58ea7ee7a0d6,31,52),(0x30fe484cc7091ec,32,36),(0xc3937ea3a33da,32,42),(0x3947466b57b732,32,46),(0xab7143428a1f5e,32,57),(0x5c3e674f197390,33,45),(0xcbac0feaad97c0,33,47),(0x26d85baeb9e534,33,51),(0x3e6b0428070302,33,55),(0x17556892abd3e1a,33,56),(0x312f01952d6b2a,36,40),(0x256ceacb0f544c8,36,52),(0x5820561ae7c076c,36,55),(0x138493a91a570f,38,49),(0x1b368a92b3155,39,54),(0x2e755a3487b581,40,49),(0x61ec9f5f4b9e00,43,43),(0xfcab3871e55ae0,43,56),(0x16ff4f92e4282e9,45,49),(0x1e59f0cee30fb89,46,46),(0xc79e00b31bab3d,46,49),(0x5ea6f100684691,46,53),(0x10b55e437181afa,46,54),(0x139a90df6459f6a,46,55),(0xacaef336afd469,46,56),(0x45166bff74a4c55,46,57),(0x2f2ee9cbdc2b3ff,47,50),(0x1fc8ab4240c7ac2,48,48),(0x31b896e7f504ecb,48,49),(0xc3ac1b58faa67,48,53),(0x22d0b449ac2265d,48,55),(0xf4d199c359b536,48,56),(0x8b09656b98916b,49,49),(0x607fd6e73ad574,49,52),(0x21a162992cf2a7c,49,55),(0x254c94ff30f64a1,49,56),(0x529066b536ee842,49,57),(0x12521f1d371b576,51,52),(0x2c2ad8f48dc645b,55,57),(0x38930ab2317553a,57,57)]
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
theorem conclusion : AffineWireTree.Solves t7904 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7904

namespace W113Vega13.C00.N7907
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7907
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7907.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1bb7a,0x110101021100,[.raw 2 0x35ddf5f 8 0x13902012d020104]⟩,⟨2,32616,0x110101021110,[.raw 2 0x35ddf57 8 0x139020104012d02]⟩,⟨2,0x230d7,0x120101011001,[.raw 2 0x37ddd7d 6 0x13802013602]⟩,⟨2,0x20b89,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x21262,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2646c,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d020139020104]⟩,⟨2,21280,0x1110201010011,[.raw 2 0x15fddf5 8 0x12f020104013702]⟩,⟨2,1642,0x1120101010001,[.raw 2 0x17dddfd 6 0x12f02013402]⟩,⟨2,86406,0x1210101100,[.raw 2 0x3f7775f 8 0x13702012f020104]⟩,⟨2,63324,0x210010000111,[.raw 2 0x3df7fd5 21 0x1300214381e3501270a24021d0a18081302123711]⟩,⟨2,45095,0x110010000112,[.raw 2 0x35f7fd7 28 0x130020537019631012a0182240a1f181d16180c140c12020e019615]⟩,⟨2,27755,0x1021010100110,[.raw 2 0x1f777d7 6 0x13602013802]⟩,⟨2,38193,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7907.length) := [(2461,0,0),(4803,0,1),(5394,0,2),(4397,0,3),(4652,0,4),(5062,0,5),(5339,0,6),(4473,0,7),(4892,0,8),(4837,0,9),(5046,0,10),(5154,0,11),(5081,0,12),(2147,1,1),(4875,1,2),(6238,1,3),(5521,1,4),(6413,1,5),(4016,1,6),(4566,1,7),(4331,1,8),(4248,1,9),(4121,1,10),(4699,1,11),(5176,1,12),(0x15eef6,1,36),(0x130d2d,1,46),(0x10e1e0,1,53),(0x441fd,1,54),(0xe7f50,1,57),(2108,2,2),(5302,2,3),(5324,2,4),(4114,2,5),(4652,2,6),(5361,2,7),(5164,2,8),(5251,2,9),(5122,2,10),(5108,2,11),(4113,2,12),(0x166f95,2,50),(0x7beb4,2,53),(2120,3,3),(4874,3,4),(5280,3,5),(5185,3,6),(4367,3,7),(4656,3,8),(4809,3,9),(4591,3,10),(5837,3,11),(5463,3,12),(0x3862b,3,24),(0xa34fe,3,29),(0x16eb6c,3,54),(2333,4,4),(5478,4,5),(4955,4,6),(4685,4,7),(4614,4,8),(4559,4,9),(4808,4,10),(5016,4,11),(5903,4,12),(2230,5,5),(4416,5,6),(5525,5,7),(4762,5,8),(4739,5,9),(4622,5,10),(5368,5,11),(5209,5,12),(2722,6,6),(5249,6,7),(5327,6,8),(5216,6,9),(5561,6,10),(4071,6,11),(4725,6,12),(33039,6,29),(1878,7,7),(5485,7,8),(5464,7,9),(5077,7,10),(5125,7,11),(3790,7,12),(1961,8,8),(6427,8,9),(5088,8,10),(4370,8,11),(5011,8,12),(2001,9,9),(5117,9,10),(4379,9,11),(4844,9,12),(2567,10,10),(4770,10,11),(4703,10,12),(2388,11,11),(5893,11,12),(1805,12,12),(0x19f4e9,12,48),(0x2b901a,12,50),(0x2e5fd,20,48),(0x1a8e1,22,50),(0x173c62,24,36),(19914,24,39),(0xdf552,24,49),(0x5f464,24,51),(0x6ebb7,24,53),(99085,24,55),(0x2133a,25,29),(0x118b0e,25,36),(88197,25,46),(0x4fc6b,25,51),(73103,25,53),(0x59534,25,55),(9748,26,53),(76485,29,29),(0x9a19c,29,36),(0x78e33,29,50),(0x7747c,29,53),(44180,29,55),(0x2ec43,29,57),(67634,33,51),(73649,33,53),(0x3ad363,36,43),(0x4a94e4,36,49),(0x119e9f,36,52),(0x13a9c1,36,53),(0x41100e,36,54),(0x52428,36,55),(0x2a6a0e,36,57),(11243,39,43),(19963,39,48),(33044,39,54),(15492,39,57),(0x53c5e,43,49),(0x9433b,43,53),(0xaf0b9,43,55),(1740,46,48),(0x95b3f,46,50),(0x1fe266,46,57),(7365,48,50),(0x52799,48,51),(0x8df5b,48,57),(0x3a41a,49,50),(0x8cd1b,49,51),(0x1da8ed,49,53),(0x121d64,49,54),(0xf872c,49,57),(0x82d12,50,55),(0x169a50,51,55),(0xb7464,51,57),(78508,52,55),(0x122782,53,54),(0x1c46c3,54,55),(0x2cb64,55,55),(0x9e9ec,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(282,![21,5,-23,40,15,-10,-28,1,-6,-7,12,-7,7]),(127,![25,-33,24,-10,-25,-40,0,21,-6,-6,27,1,28]),(1283,![10,18,-21,-7,13,-24,40,-22,7,5,24,3,1]),(3317,![2,1,-2,-2,2,0,1,0,-40,37,-1,0,2]),(18883,![1,-2,-3,2,2,-2,-1,4,0,0,-2,0,-2]),(1674,![14,-16,-30,17,21,-19,-8,40,-2,-2,-16,0,-21]),(685,![10,36,-15,40,24,16,-39,-21,-29,-29,-11,26,31]),(733,![10,35,-3,-19,-8,-40,11,27,-2,-2,13,5,34]),(236,![0,35,-28,-12,21,-12,18,-31,14,14,6,25,-40])]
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
theorem conclusion : AffineWireTree.Solves t7907 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7907

namespace W113Vega13.C00.N7908
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7908
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7908.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xa1036ab,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x475cb86,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x40f91f5,0x110101011002,[.raw 2 0x35ddd7f 8 0x138020139020204]⟩,⟨2,0x4cc26a,0x100101211100,[.raw 2 0x37ddd5f 12 0x12b02060401390134012f06]⟩,⟨2,0x9a6094f,0x1001010100112,[.raw 2 0x1f777d7 8 0x139020204013802]⟩,⟨2,0x32edf8b,0x1110201010011,[.raw 2 0x15fddf5 8 0x12f020104013702]⟩,⟨2,0x53c838d,0x210010000111,[.raw 2 0x3df7fd5 21 0x1300214381e3501270a24021d0a18081302123711]⟩,⟨2,0x23eecb1,0x110010000112,[.raw 2 0x35f7fd7 31 0x1300205390537019631052f012a78240c1f181d16180c140a120211019619]⟩,⟨2,0x3701fab,0x1210101100,[.raw 2 0x3f7775f 8 0x13702012f020104]⟩,⟨2,0x5541df7,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x917ed38,0x110101011102,[.raw 2 0x35ddd5f 23 0x538053705310530052f042102200218020e0f13013902]⟩,⟨2,0x7e58f5,0x1021010100110,[.raw 2 0x1f777d7 6 0x13602013802]⟩,⟨2,0xf560c8,0x1001010210011,[.raw 2 0x1f77df5 10 0x12d020104012e020604]⟩,⟨2,0x3e5d69,0x120101011001,[.raw 2 0x37ddd7d 6 0x13802013602]⟩,⟨2,0xd9d858,0x1001010100012,[.raw 2 0x1f777f7 23 0x139020538053705310530052f042102200218020e0f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7908.length) := [(0x336b1,0,0),(0x66acb,0,1),(0x670a0,0,2),(0x66e4e,0,3),(0x6707a,0,4),(0x67406,0,5),(0x66e8b,0,6),(0x66f03,0,7),(0x6748c,0,8),(0x66c2e,0,9),(0x66cc4,0,10),(0x66e61,0,11),(0x669ff,0,12),(0x33482,1,1),(0x670ae,1,2),(0x67556,1,3),(0x670a8,1,4),(0x67208,1,5),(0x67136,1,6),(0x66817,1,7),(0x673ca,1,8),(0x67288,1,9),(0x6711f,1,10),(0x67086,1,11),(0x66f71,1,12),(0x298b8c9,1,24),(0x4c52ccb,1,47),(0x333ac,2,2),(0x67067,2,3),(0x67578,2,4),(0x66fe0,2,5),(0x67031,2,6),(0x66d41,2,7),(0x66fd3,2,8),(0x674ad,2,9),(0x66b78,2,10),(0x66f2d,2,11),(0x66ddd,2,12),(0x40e3aaf7,2,36),(0x330a0,3,3),(0x66dad,3,4),(0x66e8f,3,5),(0x6708f,3,6),(0x673ea,3,7),(0x66a51,3,8),(0x672b7,3,9),(0x66c70,3,10),(0x672fb,3,11),(0x670be,3,12),(0x32ef5ded,3,24),(0xac136226,3,47),(0x473122f0,3,54),(0x33593,4,4),(0x66f80,4,5),(0x66dd9,4,6),(0x672e3,4,7),(0x66e12,4,8),(0x66a94,4,9),(0x67218,4,10),(0x66fa7,4,11),(0x67093,4,12),(0x21a847d0,4,49),(0x74af9018,4,57),(0x33781,5,5),(0x66b79,5,6),(0x6740d,5,7),(0x66e4e,5,8),(0x66b6a,5,9),(0x66eda,5,10),(0x66e03,5,11),(0x66c67,5,12),(0x336e8,6,6),(0x672e0,6,7),(0x671cb,6,8),(0x67167,6,9),(0x671c1,6,10),(0x6706a,6,11),(0x66d18,6,12),(0x3c6e6fe6,6,29),(0x2a552bf2,6,54),(0x335ef,7,7),(0x6738d,7,8),(0x66f47,7,9),(0x66d5b,7,10),(0x66cae,7,11),(0x66e26,7,12),(0x33321,8,8),(0x67138,8,9),(0x66f1c,8,10),(0x66f03,8,11),(0x6768d,8,12),(0x336e9,9,9),(0x6767e,9,10),(0x672b9,9,11),(0x67479,9,12),(0x336a0,10,10),(0x671dd,10,11),(0x67033,10,12),(0x33884,11,11),(0x6729e,11,12),(0x33467,12,12),(0x21a2544c,12,25),(0x317a1de0,12,48),(0x136301e3,12,49),(0x1f922281,12,52),(0x261ddb8,13,50),(0xe3aee37,13,57),(0x82c4a72,14,50),(0x907e662,14,52),(0xeebd435,20,48),(0x54f04a,24,35),(0x6753871e,24,36),(0x10e0d74,24,39),(0x490e684,24,43),(0x17c1cdc,24,46),(0x9e25016,24,48),(0x92dbedb,24,50),(0x235aa85b,24,53),(0x18406bfc,24,57),(0x219483fc,29,36),(0x63d81e9,29,47),(0x574dca1,29,49),(0xace0f80,29,53),(0x7a677c7,29,56),(0x37e02614,32,36),(0x15e8af0,32,46),(0x82caf4,32,53),(0x2b018253,32,55),(0x9dd75ff,32,57),(0x3ce8fcfc,33,36),(0x4c9661,33,39),(0x359045d7,33,50),(0x1d94584b,33,53),(0x52a0256,33,57),(0x2e5e42fc,36,47),(0x31b585c5,36,48),(0x40cf46f8,36,49),(0x2cdcb44d,36,53),(0x85ed83fa,36,54),(0x1b00039,39,48),(0x1502782,39,54),(0x1031e716,43,49),(0x118aea8f,43,53),(0xff34dd5,47,49),(0x167bd492,48,50),(0x373710c,48,54),(0x19e7823,48,55),(0x221c4e51,49,50),(0xdf942b4,49,51),(0x153c4da5,49,53),(0x956b797,49,54),(0x364d44c4,50,56),(0x2827c113,52,53),(0x1e6e8822,52,55),(0x15990542,53,56),(0x45b45b64,54,55),(0x1058d46f,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x127507,![12,-12,-19,5,-5,-28,15,40,17,18,6,-16,-18]),(0x176cd79,![2,2,-3,4,2,-1,-3,0,-1,-1,0,0,2]),(0x31dca,![22,-26,37,28,-30,-7,12,5,-14,-22,40,-12,30]),(0x9ab66,![32,-18,1,-9,10,29,-14,18,-6,-40,-25,-27,-22]),(0x23297,![13,40,1,-37,-12,-15,4,26,-21,-15,2,8,17]),(0x18c510,![17,6,-40,17,15,-31,-10,23,15,29,-1,-9,-32]),(0x639f7,![27,18,2,40,-3,-8,-6,7,-19,-20,15,-12,26]),(0x5276976,![0,1,-1,-1,-1,-4,2,0,2,1,1,2,4]),(0x161cfe,![11,18,23,-37,-22,-16,-21,40,-29,7,1,3,-6]),(0x7bf72,![20,0,-26,-19,20,13,19,-10,-40,27,-23,-7,27])]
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
theorem conclusion : AffineWireTree.Solves t7908 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7908

namespace W113Vega13.C00.N7910
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7910
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7910.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3514de0330c54fa,0x2001010100110,[.raw 2 0x3f777d7 10 0x1380201320131012f06]⟩,⟨2,0x20814ee7b1f31080,0x1001010200110,[.raw 2 0x1f77fd7 21 0x1380205330531192e01280a240a2102200a191e11]⟩,⟨2,0x1706cace92d533c4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x22b3c0d1adf5ef8,0x2110101011001,[.raw 2 0x35ddd7d 10 0x1320131012f06013802]⟩,⟨2,0x952654d3b11914c,0x110121011001,[.raw 2 0x35ddd7d 27 0x55392d37323305320a312830322f01285a241e2102205017013802]⟩,⟨2,0x1a8f7608ca46060c,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x1fa123b16fbd3b36,0x1210101100,[.raw 2 0x3f7775f 8 0x13702012f020104]⟩,⟨2,0x7040e27f6328c34,0x210010000111,[.raw 2 0x3df7fd5 26 0x1300203c23504280b2702de242821461d6e182813461205d513]⟩,⟨2,0x2b11f15d2706530,0x110020000111,[.raw 2 0x35fffd5 24 0x1300203c23904290b2702de242821461d6e186e1705d511]⟩,⟨2,0x118fa10d699758c,0x110020001111,[.raw 2 0x35fff55 29 0x1320131013006373932382d370530322f012650240220121d0c195015]⟩,⟨2,0x82405ce94e1bcf8,0x1110201010011,[.raw 2 0x15fddf5 8 0x12f020104013702]⟩,⟨2,0x9465a5deea901d4,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7910.length) := [(0xcb46e55addb6168,3,13),(0x9371c76e2fd9a188,10,31),(0x228aac9096524718,10,55),(0x44af69ebc5b07516,12,50),(0x3b2fb3fb3d87df46,13,49),(0x60c42f623ce41ae0,14,36),(0x54f5b9b308bfdd2,14,48),(0x9c46b7c2e6b5a92,14,50),(0x34e6a91535e1145a,14,57),(0x3c7c497528afdac6,15,49),(0x7078aa71170ce18,16,24),(0xb9b3cd2f70b40ac,17,57),(0x546f33098c31880,20,47),(0x3082c84e6e2f1a1a,20,50),(0x12f27dc14d3145ac,21,36),(0xfc8bf31804ad5be,21,55),(0x7f11609f89928a0,22,47),(0x1ccfa299fe00d8e6,22,57),(0x243a2e34780741e2,23,48),(0x1c4458ff9fd2bffd8,24,36),(0x1b11f7ba724ebbae,24,46),(0x648e5df3c37232f8,24,48),(0xa7803a23a156477c,24,49),(0x70652756eda80750,24,51),(0xd38093a915c4120,24,53),(0x22f222f2c16f8ede,24,56),(0xdc74c43f3061e7e,24,57),(0x11a521391cade8c8,25,46),(0x4a307f2a50223214,25,49),(0x3ed2e6be31ca2a0,26,48),(0x16b0a6556c60052,27,49),(0xb651816d85c08e2,27,57),(0x2e044161acd53604,28,47),(0xee76307f92bd6c,29,29),(0x1d4b0180a6369936,29,47),(0x3aaf1aea93edade6,29,51),(0x3150d328427d7eda,29,55),(0x37cca7ae93b5762c,29,57),(0x10d2b01ab786f636,31,47),(0x6a9736bc538edba2,31,48),(0x1613230172a21a98,32,32),(0x9793ee0a698a2d6,32,43),(0x3dfff39ded043dc0,32,46),(0x422ec5795af5fc1c,32,55),(0x113843b7920743c00,33,36),(0x570fc89617dd4c,33,39),(0x49b8e3b717ecd0c4,33,53),(0x11e2305ad48809fc,33,56),(0x15bf0ebc9ef3fd7a,33,57),(0x11c0d349c6af7322,36,38),(0x2c3381d147f3530a,36,55),(0x11de4591e0e23e2,38,49),(0x776be1f913335eb,38,51),(0x6c3b62f86c4ac44,38,57),(0x16ffd7e5986c14e,39,47),(0x187e3734fdd10a6,39,50),(0x11f224917aed4d4,39,52),(0x12230ae6c4fa17a,40,47),(0x6ad9486e7162234,40,48),(0x821fba9a2558491,40,49),(0x1a8df212b8ce684,40,55),(0x93895af8f67bc,41,49),(0x1a5edd8f863a42b,42,47),(0x55bf53103b748552,44,55),(0x80c36c61a9adf4b5,45,46),(0x2420934adce65cd1,46,47),(0x5da138e716e556c,47,55),(0xbd2cac91a03de77b,48,48),(0x72e9c818b1ae8069,48,49),(0x11fc494f5170c24d,50,50),(0x7da230b5c30af2de,50,53),(0x6839e4f9b5989b3b,50,56),(0x378acce812221535,51,51),(0x73cdcfbb669c359b,51,55),(0x7de2ec262d44a3ef,54,56),(0xb4705cdb3534c35c,55,55),(0x17ef84b9b4293f77d,55,57),(0x51028674a374df5,56,56)]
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
theorem conclusion : AffineWireTree.Solves t7910 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7910

namespace W113Vega13.C00.N7911
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7911
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7911.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xa0da56ff28,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x497959524588,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x66fbf6e9308,0x1001010110002,[.raw 2 0x1f775ff 12 0x12d02013901320131020608]⟩,⟨2,0x1495697242f8,0x1001010111002,[.raw 2 0x1f7757f 12 0x1320131012d060139020604]⟩,⟨2,0xd89bf7cf888,0x110101000112,[.raw 2 0x35ddfd7 12 0x13902060401320131012d06]⟩,⟨2,0x1b89b88b75f8,0x110101001112,[.raw 2 0x35ddf57 12 0x13901320131020608012d02]⟩,⟨2,0x405a2adfd378,0x1001010200110,[.raw 2 0x1f77fd7 21 0x1380205330531192e01280a240a2102200a191e11]⟩,⟨2,0x79cf8b40060,0x1210101100,[.raw 2 0x3f7775f 8 0x13702012f020104]⟩,⟨2,0xaefadcfa1c8,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0xd73103f2910,0x1110201010011,[.raw 2 0x15fddf5 8 0x12f020104013702]⟩,⟨2,0x9d9a75cc3a0,0x110010000112,[.raw 2 0x35f7fd7 19 0x1300205390f310a24021d041702140211140f]⟩,⟨2,0x46404413d78,0x210010000111,[.raw 2 0x3df7fd5 26 0x1300203c23504280b2702de242821461d6e182813461205d513]⟩,⟨2,0x122764a9cd0,0x210010001111,[.raw 2 0x3df7f55 31 0x132013101300637382d373735502f052c1e2b01271e240220121d0c195517]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7911.length) := [(0x1467295b4fec0,4,53),(0x209134b10f680,6,6),(0x5befaa606d0,6,14),(0x666ea1fd4690,6,29),(0x2432909fc2c50,6,55),(0x174a41bf69a48,7,52),(0x3583e517b08dc,12,12),(0xc15508f09b18,12,33),(0x1e70cc1bfc14,12,56),(0x4417af5058e2,14,47),(0x10454a9d738b0,14,50),(0x9c447984948c,15,49),(0xd2daf9a95b8,16,50),(0x13e496075d9e,19,47),(0x13805892014e,20,47),(0x18c7b5eeb610,22,50),(0x1d78e87a1c2c,23,47),(0x1e4162b4410,24,32),(0x48f5bbde7200,24,35),(0x4400f71417110,24,36),(0x233003177e8,24,39),(0x408d2d22e8,24,40),(0x84f305609118,24,46),(0x5162cee1df70,24,47),(0x29bd755db338,24,49),(0x10a87033a8910,24,51),(0xade164137448,24,52),(0xb1cbcaa90f68,24,53),(0x203b05197a20,25,47),(0x208d3537d4d4,26,49),(0x3445a62dad8c,27,47),(0x2622b77c8ada,29,47),(0x230772b27e3c,31,47),(0x19ab174f0f98,31,49),(0xaf24cd34e70,32,32),(0x11d77796b0d00,32,36),(0x190f5d57140,32,43),(0x481487947620,32,45),(0xcfe772b68080,32,46),(0x235e4a826f9c,32,49),(0x52b1e54b4198,32,51),(0x4766c157390,32,55),(0x4ede60e2c20,33,33),(0x4cd789f85f90,33,36),(0x4013bc5de00,33,39),(0x2f2d83d6592c,33,50),(0x817a2231059c,33,56),(0x6c07883f4c0,33,57),(0xf23c9ba1b10,36,38),(0x4a7561fded638,36,48),(0x623bcdd7398,38,51),(0x321ebaae28,38,52),(0x43aa4026fd8,38,55),(0xf7d21a5adc,39,47),(0x9389bc9be4,39,50),(0x7f4ad08b28c,40,49),(0x1268c3cf0b8,40,51),(0x275278473f7,42,47),(0xfa99a566c8,43,53),(0x2fc0c4488898,45,51),(0x2d9615c1cd10,45,52),(0x27b67be16460,45,53),(0x8c8d8d5e4b54,46,48),(0x393f35a910c,47,57),(0x9a818102e340,48,48),(0x142e9d5dfd754,48,49),(0x2087d0cf7e48,48,56),(0x364b07791b1,49,49),(0x7461f04d2251,50,50),(0x3813acf45e78,50,53),(0x5824c3ae72bc,50,57),(0xb81785b3a7b8,51,51),(0x4e5003b01e8,51,53),(0xfa99a566c8,52,53),(0x4e5003b01e8,52,55),(0x5e1be8fb1c94,55,55),(0x1e33d1972697f,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t7911 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7911

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve7911 : AffineWireTree.Solves t7911 goal := N7911.conclusion
theorem solve7910 : AffineWireTree.Solves t7910 goal := N7910.conclusion
theorem solve7909 : AffineWireTree.Solves t7909 goal := AffineWireTree.combine t7909 l7909 goal solve7910 solve7911
theorem solve7908 : AffineWireTree.Solves t7908 goal := N7908.conclusion
theorem solve7907 : AffineWireTree.Solves t7907 goal := N7907.conclusion
theorem solve7906 : AffineWireTree.Solves t7906 goal := AffineWireTree.combine t7906 l7906 goal solve7907 solve7908
theorem solve7905 : AffineWireTree.Solves t7905 goal := AffineWireTree.combine t7905 l7905 goal solve7906 solve7909
theorem solve7904 : AffineWireTree.Solves t7904 goal := N7904.conclusion
theorem solve7903 : AffineWireTree.Solves t7903 goal := N7903.conclusion
theorem solve7902 : AffineWireTree.Solves t7902 goal := AffineWireTree.combine t7902 l7902 goal solve7903 solve7904
theorem solve7901 : AffineWireTree.Solves t7901 goal := N7901.conclusion
theorem solve7900 : AffineWireTree.Solves t7900 goal := N7900.conclusion
theorem solve7899 : AffineWireTree.Solves t7899 goal := N7899.conclusion
theorem solve7898 : AffineWireTree.Solves t7898 goal := AffineWireTree.combine t7898 l7898 goal solve7899 solve7900
theorem solve7897 : AffineWireTree.Solves t7897 goal := AffineWireTree.combine t7897 l7897 goal solve7898 solve7901
theorem solve7896 : AffineWireTree.Solves t7896 goal := N7896.conclusion
theorem solve7895 : AffineWireTree.Solves t7895 goal := N7895.conclusion
theorem solve7894 : AffineWireTree.Solves t7894 goal := AffineWireTree.combine t7894 l7894 goal solve7895 solve7896
theorem solve7893 : AffineWireTree.Solves t7893 goal := AffineWireTree.combine t7893 l7893 goal solve7894 solve7897
theorem solve7892 : AffineWireTree.Solves t7892 goal := AffineWireTree.combine t7892 l7892 goal solve7893 solve7902
theorem solve7891 : AffineWireTree.Solves t7891 goal := AffineWireTree.combine t7891 l7891 goal solve7892 solve7905
theorem solve7890 : AffineWireTree.Solves t7890 goal := N7890.conclusion
theorem solve7889 : AffineWireTree.Solves t7889 goal := N7889.conclusion
theorem solve7888 : AffineWireTree.Solves t7888 goal := N7888.conclusion
theorem solve7887 : AffineWireTree.Solves t7887 goal := AffineWireTree.combine t7887 l7887 goal solve7888 solve7889
theorem solve7886 : AffineWireTree.Solves t7886 goal := AffineWireTree.combine t7886 l7886 goal solve7887 solve7890
theorem solve7885 : AffineWireTree.Solves t7885 goal := N7885.conclusion
theorem solve7884 : AffineWireTree.Solves t7884 goal := N7884.conclusion
theorem solve7883 : AffineWireTree.Solves t7883 goal := AffineWireTree.combine t7883 l7883 goal solve7884 solve7885
theorem solve7882 : AffineWireTree.Solves t7882 goal := AffineWireTree.combine t7882 l7882 goal solve7883 solve7886
theorem solve7881 : AffineWireTree.Solves t7881 goal := AffineWireTree.combine t7881 l7881 goal solve7882 solve7891
theorem solve7880 : AffineWireTree.Solves t7880 goal := N7880.conclusion
theorem solve7879 : AffineWireTree.Solves t7879 goal := N7879.conclusion
theorem solve7878 : AffineWireTree.Solves t7878 goal := N7878.conclusion
theorem solve7877 : AffineWireTree.Solves t7877 goal := N7877.conclusion
theorem solve7876 : AffineWireTree.Solves t7876 goal := AffineWireTree.combine t7876 l7876 goal solve7877 solve7878
theorem solve7875 : AffineWireTree.Solves t7875 goal := N7875.conclusion
theorem solve7874 : AffineWireTree.Solves t7874 goal := N7874.conclusion
theorem solve7873 : AffineWireTree.Solves t7873 goal := AffineWireTree.combine t7873 l7873 goal solve7874 solve7875
theorem solve7872 : AffineWireTree.Solves t7872 goal := AffineWireTree.combine t7872 l7872 goal solve7873 solve7876
theorem solve7871 : AffineWireTree.Solves t7871 goal := AffineWireTree.combine t7871 l7871 goal solve7872 solve7879
theorem solve7870 : AffineWireTree.Solves t7870 goal := N7870.conclusion
theorem solve7869 : AffineWireTree.Solves t7869 goal := N7869.conclusion
theorem solve7868 : AffineWireTree.Solves t7868 goal := AffineWireTree.combine t7868 l7868 goal solve7869 solve7870
theorem solve7867 : AffineWireTree.Solves t7867 goal := N7867.conclusion
theorem solve7866 : AffineWireTree.Solves t7866 goal := N7866.conclusion
theorem solve7865 : AffineWireTree.Solves t7865 goal := N7865.conclusion
theorem solve7864 : AffineWireTree.Solves t7864 goal := N7864.conclusion
theorem solve7863 : AffineWireTree.Solves t7863 goal := AffineWireTree.combine t7863 l7863 goal solve7864 solve7865
theorem solve7862 : AffineWireTree.Solves t7862 goal := AffineWireTree.combine t7862 l7862 goal solve7863 solve7866
theorem solve7861 : AffineWireTree.Solves t7861 goal := AffineWireTree.combine t7861 l7861 goal solve7862 solve7867
theorem solve7860 : AffineWireTree.Solves t7860 goal := AffineWireTree.combine t7860 l7860 goal solve7861 solve7868
theorem solve7859 : AffineWireTree.Solves t7859 goal := N7859.conclusion
theorem solve7858 : AffineWireTree.Solves t7858 goal := N7858.conclusion
theorem solve7857 : AffineWireTree.Solves t7857 goal := AffineWireTree.combine t7857 l7857 goal solve7858 solve7859
theorem solve7856 : AffineWireTree.Solves t7856 goal := AffineWireTree.combine t7856 l7856 goal solve7857 solve7860
theorem solve7855 : AffineWireTree.Solves t7855 goal := N7855.conclusion
theorem solve7854 : AffineWireTree.Solves t7854 goal := AffineWireTree.combine t7854 l7854 goal solve7855 solve7856
theorem solve7853 : AffineWireTree.Solves t7853 goal := AffineWireTree.combine t7853 l7853 goal solve7854 solve7871
theorem solve7852 : AffineWireTree.Solves t7852 goal := N7852.conclusion
theorem solve7851 : AffineWireTree.Solves t7851 goal := N7851.conclusion
theorem solve7850 : AffineWireTree.Solves t7850 goal := AffineWireTree.combine t7850 l7850 goal solve7851 solve7852
theorem solve7849 : AffineWireTree.Solves t7849 goal := N7849.conclusion
theorem solve7848 : AffineWireTree.Solves t7848 goal := AffineWireTree.combine t7848 l7848 goal solve7849 solve7850
theorem solve7847 : AffineWireTree.Solves t7847 goal := N7847.conclusion
theorem solve7846 : AffineWireTree.Solves t7846 goal := N7846.conclusion
theorem solve7845 : AffineWireTree.Solves t7845 goal := N7845.conclusion
theorem solve7844 : AffineWireTree.Solves t7844 goal := AffineWireTree.combine t7844 l7844 goal solve7845 solve7846
theorem solve7843 : AffineWireTree.Solves t7843 goal := AffineWireTree.combine t7843 l7843 goal solve7844 solve7847
theorem solve7842 : AffineWireTree.Solves t7842 goal := AffineWireTree.combine t7842 l7842 goal solve7843 solve7848
theorem solve7841 : AffineWireTree.Solves t7841 goal := AffineWireTree.combine t7841 l7841 goal solve7842 solve7853
theorem solve7840 : AffineWireTree.Solves t7840 goal := N7840.conclusion
theorem solve7839 : AffineWireTree.Solves t7839 goal := AffineWireTree.combine t7839 l7839 goal solve7840 solve7841
theorem solve7838 : AffineWireTree.Solves t7838 goal := AffineWireTree.combine t7838 l7838 goal solve7839 solve7880
theorem solve7837 : AffineWireTree.Solves t7837 goal := N7837.conclusion
theorem solve7836 : AffineWireTree.Solves t7836 goal := N7836.conclusion
theorem solve7835 : AffineWireTree.Solves t7835 goal := AffineWireTree.combine t7835 l7835 goal solve7836 solve7837
theorem solve7834 : AffineWireTree.Solves t7834 goal := N7834.conclusion
theorem solve7833 : AffineWireTree.Solves t7833 goal := AffineWireTree.combine t7833 l7833 goal solve7834 solve7835
theorem solve7832 : AffineWireTree.Solves t7832 goal := AffineWireTree.combine t7832 l7832 goal solve7833 solve7838
theorem solve7831 : AffineWireTree.Solves t7831 goal := AffineWireTree.combine t7831 l7831 goal solve7832 solve7881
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
    have v7441 : Valid t7441 x := by
      refine push_valid 38 t5985 ⟨negLinear l5985, true⟩ x v5985 ?_
      change 0 < evalLinear (negLinear l5985) x
      rw [evalLinear_neg, e5985]
      exact neg_pos.mpr (hneg 4819 (by decide))
    have e7441 : evalLinear l7441 x = signedMass w 7505 := eval_mask w 7505 l7441 (by decide +kernel)
    have v7442 : Valid t7442 x := by
      refine push_valid 38 t7441 ⟨l7441, false⟩ x v7441 ?_
      change 0 ≤ evalLinear l7441 x
      rw [e7441]
      exact hpos 7505 (by decide)
    have e7442 : evalLinear l7442 x = signedMass w 3207 := eval_mask w 3207 l7442 (by decide +kernel)
    have v7443 : Valid t7443 x := by
      refine push_valid 38 t7442 ⟨l7442, false⟩ x v7442 ?_
      change 0 ≤ evalLinear l7442 x
      rw [e7442]
      exact hpos 3207 (by decide)
    have e7443 : evalLinear l7443 x = signedMass w 3462 := eval_mask w 3462 l7443 (by decide +kernel)
    have v7773 : Valid t7773 x := by
      refine push_valid 38 t7443 ⟨negLinear l7443, true⟩ x v7443 ?_
      change 0 < evalLinear (negLinear l7443) x
      rw [evalLinear_neg, e7443]
      exact neg_pos.mpr (hneg 3462 (by decide))
    have e7773 : evalLinear l7773 x = signedMass w 3470 := eval_mask w 3470 l7773 (by decide +kernel)
    have v7774 : Valid t7774 x := by
      refine push_valid 38 t7773 ⟨l7773, false⟩ x v7773 ?_
      change 0 ≤ evalLinear l7773 x
      rw [e7773]
      exact hpos 3470 (by decide)
    have e7774 : evalLinear l7774 x = signedMass w 4476 := eval_mask w 4476 l7774 (by decide +kernel)
    have v7830 : Valid t7830 x := by
      refine push_valid 38 t7774 ⟨negLinear l7774, true⟩ x v7774 ?_
      change 0 < evalLinear (negLinear l7774) x
      rw [evalLinear_neg, e7774]
      exact neg_pos.mpr (hneg 4476 (by decide))
    have e7830 : evalLinear l7830 x = signedMass w 1710 := eval_mask w 1710 l7830 (by decide +kernel)
    have v7831 : Valid t7831 x := by
      refine push_valid 38 t7830 ⟨l7830, false⟩ x v7830 ?_
      change 0 ≤ evalLinear l7830 x
      rw [e7830]
      exact hpos 1710 (by decide)
    exact solve7831 x (fun j => hw.nonneg _) (weights_mass w hw) v7831
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1.H2 := W113Vega13.PhysicalCase.solution
