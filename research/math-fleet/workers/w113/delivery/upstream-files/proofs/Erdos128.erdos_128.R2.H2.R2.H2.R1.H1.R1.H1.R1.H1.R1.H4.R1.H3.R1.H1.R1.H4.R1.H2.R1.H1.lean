import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
def t8832 := AffineClosure.negative t0 l0
def l8832 : Linear 13 := ![1,1,-1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t8833 := AffineClosure.positive t8832 l8832
def l8833 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t8834 := AffineClosure.positive t8833 l8833
def l8834 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t8835 := AffineClosure.positive t8834 l8834
def l8835 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t9031 := AffineClosure.negative t8835 l8835
def l9031 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t9703 := AffineClosure.negative t9031 l9031
def l9703 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t9704 := AffineClosure.positive t9703 l9703
def l9704 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t9728 := AffineClosure.negative t9704 l9704
def l9728 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t9729 := AffineClosure.positive t9728 l9728
def l9729 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t9730 := AffineClosure.positive t9729 l9729
def l9730 : Linear 13 := ![1,-1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t9731 := AffineClosure.positive t9730 l9730
def l9731 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,-1,1,-1,1,1]
def t9732 := AffineClosure.positive t9731 l9731
def l9732 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t9733 := AffineClosure.positive t9732 l9732
def l9733 : Linear 13 := ![1,1,1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t9734 := AffineClosure.positive t9733 l9733
def l9734 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,-1,1,-1,1,1]
def t9735 := AffineClosure.positive t9734 l9734
def t9736 := AffineClosure.negative t9734 l9734
def l9736 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,-1]
def t9737 := AffineClosure.positive t9736 l9736
def l9737 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t9738 := AffineClosure.positive t9737 l9737
def t9739 := AffineClosure.negative t9737 l9737
def t9740 := AffineClosure.negative t9736 l9736
def l9740 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,-1]
def t9741 := AffineClosure.positive t9740 l9740
def l9741 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t9742 := AffineClosure.positive t9741 l9741
def l9742 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,1]
def t9743 := AffineClosure.positive t9742 l9742
def t9744 := AffineClosure.negative t9742 l9742
def l9744 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t9745 := AffineClosure.positive t9744 l9744
def t9746 := AffineClosure.negative t9744 l9744
def t9747 := AffineClosure.negative t9741 l9741
def l9747 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,1,-1,-1,-1,-1]
def t9748 := AffineClosure.positive t9747 l9747
def l9748 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,1,-1,-1]
def t9749 := AffineClosure.positive t9748 l9748
def t9750 := AffineClosure.negative t9748 l9748
def l9750 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t9751 := AffineClosure.positive t9750 l9750
def t9752 := AffineClosure.negative t9750 l9750
def t9753 := AffineClosure.negative t9747 l9747
def t9754 := AffineClosure.negative t9740 l9740
def t9755 := AffineClosure.negative t9733 l9733
def t9756 := AffineClosure.negative t9732 l9732
def l9756 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t9757 := AffineClosure.positive t9756 l9756
def l9757 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t9758 := AffineClosure.positive t9757 l9757
def t9759 := AffineClosure.negative t9757 l9757
def t9760 := AffineClosure.negative t9756 l9756
def t9761 := AffineClosure.negative t9731 l9731
def l9761 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,-1]
def t9762 := AffineClosure.positive t9761 l9761
def l9762 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t9763 := AffineClosure.positive t9762 l9762
def l9763 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t9764 := AffineClosure.positive t9763 l9763
def t9765 := AffineClosure.negative t9763 l9763
def t9766 := AffineClosure.negative t9762 l9762
def l9766 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t9767 := AffineClosure.positive t9766 l9766
def t9768 := AffineClosure.negative t9766 l9766
def l9768 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t9769 := AffineClosure.positive t9768 l9768
def l9769 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,1]
def t9770 := AffineClosure.positive t9769 l9769
def t9771 := AffineClosure.negative t9769 l9769
def t9772 := AffineClosure.negative t9768 l9768
def t9773 := AffineClosure.negative t9761 l9761
def l9773 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t9774 := AffineClosure.positive t9773 l9773
def t9775 := AffineClosure.negative t9773 l9773
def t9776 := AffineClosure.negative t9730 l9730
def l9776 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t9777 := AffineClosure.positive t9776 l9776
def l9777 : Linear 13 := ![-1,1,-1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t9778 := AffineClosure.positive t9777 l9777
def t9779 := AffineClosure.negative t9777 l9777
def l9779 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t9780 := AffineClosure.positive t9779 l9779
def l9780 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t9781 := AffineClosure.positive t9780 l9780
def l9781 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t9782 := AffineClosure.positive t9781 l9781
def l9782 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t9783 := AffineClosure.positive t9782 l9782
def t9784 := AffineClosure.negative t9782 l9782
def t9785 := AffineClosure.negative t9781 l9781
def l9785 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t9786 := AffineClosure.positive t9785 l9785
def t9787 := AffineClosure.negative t9785 l9785
def t9788 := AffineClosure.negative t9780 l9780
def t9789 := AffineClosure.negative t9779 l9779
def t9790 := AffineClosure.negative t9776 l9776
def l9790 : Linear 13 := ![-1,-1,1,-1,-1,-1,1,1,1,-1,1,-1,-1]
def t9791 := AffineClosure.positive t9790 l9790
def l9791 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t9792 := AffineClosure.positive t9791 l9791
def l9792 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,-1]
def t9793 := AffineClosure.positive t9792 l9792
def l9793 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t9794 := AffineClosure.positive t9793 l9793
def l9794 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t9795 := AffineClosure.positive t9794 l9794
def t9796 := AffineClosure.negative t9794 l9794
def t9797 := AffineClosure.negative t9793 l9793
def l9797 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,1,-1]
def t9798 := AffineClosure.positive t9797 l9797
def t9799 := AffineClosure.negative t9797 l9797
def t9800 := AffineClosure.negative t9792 l9792
def l9800 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t9801 := AffineClosure.positive t9800 l9800
def t9802 := AffineClosure.negative t9800 l9800
def t9803 := AffineClosure.negative t9791 l9791
def l9803 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t9804 := AffineClosure.positive t9803 l9803
def t9805 := AffineClosure.negative t9803 l9803
def t9806 := AffineClosure.negative t9790 l9790
def t9807 := AffineClosure.negative t9729 l9729
end W113Vega13.C00

namespace W113Vega13.C00.N9735
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9735
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9735.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x89eeecfb973ce29159aa94,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020139022404]⟩,⟨2,0xbe66fc2cd8e3f7ab60ec34,0x1010010000211,[.raw 2 0x1df7ff5 21 0x13702053105300220021d0218021202110a030a11]⟩,⟨2,0xbd53e549924d786ce5a134,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,0x2888ca2f9ff3413128cd68,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x20b46e4441f3e1374caaa8,0x1021011000011,[.raw 2 0x1f75ff5 27 0x12b020a39053705360a3505310a2c1e2428221020081d06182d17]⟩,⟨2,0x6cdb6b3e8e2e1148bdc28,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9735.length) := [(0x51506eba7617db85869200,3,25),(0x16d1735649c969ed6eeb548,15,36),(0xbb1390ca810775f39d9eb6,16,49),(0x4eb341377ce0e474004c70,17,29),(0x175f2f19709c6d4fe9d356,17,39),(0x20a86376b16bdf7daca290,18,24),(0x1e2a4672b42ff978ca2f0,18,25),(0x11b0c4f41c8aee60e08672,18,55),(0x25b2e02aaa45fd32dda420,19,56),(0x1ac8fcf6b07f477357d9bf2,19,57),(0x343dd4f58195cb05f65fe8,21,29),(0x106c369b94baa0a8045ef20,21,44),(0x25ffcd3f938f76bab066f8,22,44),(0xd629079c7c301a9ca9ee06,22,49),(0x448b88a4c02580939c2fc4,23,34),(0x111a5f354fe1685976a45b4,23,35),(0x494920563c01d2795c6338,24,24),(0x285cedcb58392d991bf15c,24,34),(0x26c4a8562ca401498f55a,24,39),(0x89573d3692cc71cc73ac,24,40),(0x49718b59eaf9b9a3dbb424,24,53),(0x1bb108361240704a0d36a9a,24,57),(0x3570e1e75cb9375c825e78,25,25),(0x59d92fb7cd30ab67591428,25,28),(0x71de2355367b0d4cd495ac,25,29),(0xe206d781e985b3d314b50,25,32),(0x2660248aae35d9a305ef98,25,33),(0x2ca663504f9f8c7f7577820,25,35),(0x14700986eef2aeec1117c76,25,44),(0x592cd3e91e2435e3d42048,26,29),(0x35a46949d6a86a22bd6f1ac,26,34),(0x1457e2a0f198fd15812d358,26,36),(0xc9af63e450455b7bf6d56e,26,44),(0x1ad1de38e5ff5db442c6e2a,26,49),(0x94c23f4d42e6fcf16107e0,27,29),(0x1a462e2e999162ef66cda0,27,49),(0xb3ca7f65de377d4cfbb10,28,35),(0x4e69b99803912935728466,28,44),(0xefa0e2220de058602cdc06,28,49),(0x160e50583e78f260ab17cc,29,30),(0x6751fab247d3826418c388,29,31),(0xfb0db39f270cefc6939944,29,32),(0x12abd6d5ea3478ad147fe0,29,38),(0x995595f22bc0092bf6c3e,29,42),(0xf3f257a204d4a019fd541c,29,48),(0x48d18830a60e0be7930c4,29,56),(0x8019556f51f60fbcc0b1c,30,35),(0x548162763c0ff35858262c,31,44),(0x27995c0faa77e508e45994,31,55),(0x10b8a4e68f408bd5606aa3c,31,57),(0x10da86363ea5d4a9e194c70,32,32),(0x1f4cdc0a1ebf641f7591cc,32,34),(0x9ccf96baa44a0d97d9cb0,32,39),(0x1967e51610c342a27a71cb4,32,44),(0x1ff2a19114ffd31cbd141d4,32,48),(0x5dd487bfb636ec44f1f88c,33,34),(0x3b6e6a49a3bb25d78312a88,33,36),(0x1f4fc54ef60636781dcff30,33,44),(0xf2402e2942b54da1733ea0,33,49),(0x13848f80eab4486d66d13e,34,40),(0xf31272741e33ee1ff9a5fa,34,45),(0x53b7dfa9276a9fa57b98d82,34,53),(0x1fb7753bbb53698081b548,35,40),(0x6b61ef383cba6b6c638634,36,38),(0xb2d7e10ade42ade1e44680,36,42),(0x16e167a401f7eac6c3ee4a,38,48),(0x34c14fc91d8f14bccbd27d,38,49),(0x11e06d0d80c4e34753ae,39,39),(0x261612b6475b5c8af1406c,39,43),(0x45049089b1933716920ff2,39,48),(0x6bb63805fdd869dc1dbeb,39,49),(0xf16157a4dc2d0542f3f8c,39,53),(0x42f3345c760b3cbe7a045c,40,44),(0xfaf24e58f799705ea83da,40,49),(0x3834c6f6e44b74b70d1bc,41,48),(0x9ca95331b96c628ad92e8,41,53),(0x452aa59af082f2c940f5ad,44,53),(0x57d600dc52f1d0b69c0884f,48,55),(0x83e854ef757cfef7bf231a,48,57),(0x12e8b0a565225cb8541307d,49,54),(0xc921db1cd21c6704c6f137,50,55),(0x11371116511e84a75b239b8,53,55),(0x1a3f1294dbef1ab95c142c0,53,57),(0x182275299d4dbae0d973800,54,54),(0x259f998f81cc8aa24b097b3,55,56),(0x42a804a5061f7a09df8ca1,56,57)]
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
theorem conclusion : AffineWireTree.Solves t9735 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9735

namespace W113Vega13.C00.N9738
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9738
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9738.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x1bb19b2f662625dcfee86,0x10010000211,[.raw 2 0x3df7ff5 22 0x13a02012a01290128012701261421141a461101af11]⟩,⟨2,0xaaf622deb738907b537d4,0x10010000112,[.raw 2 0x3df7fd7 22 0x13a02012a0129022801271421141a3c120a1101af11]⟩,⟨2,0x23e5343f292ea277ffa3a,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x17e9022235e77fbcb6160,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,0x1a2a0ff1d98470f6858f8,0x10020000111,[.raw 2 0x3dfffd5 31 0x13a021936019631322d0328022764241e1d1419321832120a106403019619]⟩,⟨2,0x202ef0fa107d38a33104e,0x1011011000012,[.raw 2 0x1d75ff7 6 0x12b02013302]⟩,⟨2,0x63a1027b41b912befb1b4,0x10010101210,[.raw 2 0x3df7777 19 0x13b02053a05370531021d021804120211050f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9738.length) := [(0xbbbb2e2001c8efedefc,13,13),(0xf88585f7723759e34c44,13,16),(0x7e39a102d55816eeb944,13,24),(0x28ea30b979352f1288ad0,13,25),(0xde0ef5942e91515508b0,13,33),(0x1a25951836844c3d28362,13,44),(0x53fa1fe97423422183c78,13,54),(0x4840d2ad565cc8318c450,14,29),(0x142103ae8598dead5affc8,14,34),(0xe411ee56070b894b48c84,14,44),(0x2f451b82880d9626cca24,15,24),(0x37a53fb92569f32c3f104,15,33),(0x2919de45fc0aa5153ddd8,15,44),(0x28e9db872c40b20c0508c,15,49),(0x2148ef1098653f25adacc,15,53),(0x2af4d2162973aa35dd0c0,15,56),(0x1b64bce3344fe1812b5a0,15,58),(0x1cf6a7d1252bab5b52b0,16,24),(0x1a2de847c9935fc7e8c96,16,55),(0x21c6ec98060bd7d1607e,17,39),(0x3400e4af04f6a93c86e6c,17,54),(0x73ff0c4bee166491b8c4,18,39),(0x15ed1afc412256f8c1880,18,40),(0x7e4cd88d873c8a88e336,18,41),(0x722b593049e3704458440,18,59),(0xd87066c6dd2d4333936a,19,54),(0x8107e0dc096c2f798318,20,49),(0x3fdbfd40c0a3127b11e86,20,58),(0x54b30a745d464817b618c,21,49),(0x971f050c83b5b6991f314,22,24),(0x2d9b73b42fee1ad57e4c4,22,36),(0x26ce47b11fe86d67583d4,22,49),(0x3c40810e13b194cafaed0,22,58),(0x12fcd14d1354b18986f30,23,29),(0x4291de2130ca7e4b5b598,23,34),(0x253fc19d2b4d64f559e34,24,29),(0x1bdc4cb737fb3ff849f18,24,33),(0xbefe47aa32c7909aa034,24,38),(0x52692964765b1237cad8,24,41),(0x3005e3d1b1af5d03a67c,24,42),(0x3a05f4a6923b31ec717ac,24,54),(0x2412dfd54e8342456b8ec,25,29),(0x1e9b87f49cc18cf3b3f4,25,40),(0x2a884e236ee5615e6afbc,25,44),(0xde49a8b55c7b545ab15a,25,45),(0x6cb2a1096941e37bad1c8,26,36),(0xb36f3f765fa44f05c0716,26,49),(0x4c9240ac93d139986f40c,26,58),(0x6b5f71f598cea9261b44,27,29),(0xf79c740ad02fc384e460,29,31),(0x729d1b3f09371d071eb44,29,33),(0xcb95d0f8eb18e44cb5ac,29,38),(0x301d5eb1740ed1175c96,29,41),(0x71d0204873a1f3b036c4,29,42),(0x15a3cadfda91f2e830934,31,55),(0x35d15c8535a3c4e77b016,32,44),(0x2bf7e107582a0319bf55e,32,53),(0x63ae237bcbf96bf3b3f8,32,57),(0xdcf11e83de2b2216fedf0,33,36),(0xc7566ffb3833afeeaf58a,33,44),(0xfd36ae5acd199d722dd78,33,49),(0x572d4c141799bd2f14,33,58),(0x1ac8db4c3006fe3c42dc,34,42),(0x8d69baec7973871f652c,35,40),(0x41a0b18dfdc68038aa818,36,38),(0x230731041a23fc54572c2,36,41),(0x2e49556f941db7dfec8e4,36,42),(0x7ae87a6b73a0702f1430,38,44),(0x335924ea7585787a80f19,38,49),(0x59f446d0f98ff2ed281c,38,59),(0x13d45474cf80888a344ea,40,44),(0x1d95620ee6fa1f88a251,40,45),(0x1710d1f2f73aebac537b2,40,59),(0x8050b0763f1ecb0790dd,41,45),(0x956ae3eb1ad21787270f,41,53),(0x4dedd1d4e4db37272499,41,54),(0x39f954ba7f5fc97d7554,41,56),(0x72dcf3143f484bb1015a,42,44),(0x2a753da2511f0f6b9adc5,42,49),(0x41f189abec3459934b52,42,54),(0x2611c8cb3f78b2ba1716,44,51),(0x10e3a3f95d4b2c5f2988b,53,55),(0x7998933419c0df137c609,53,59),(0x649f4cf7b7f060b738a5f,55,59),(0x11eecd8fbfd0b98a73ae97,56,59)]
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
theorem conclusion : AffineWireTree.Solves t9738 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9738

namespace W113Vega13.C00.N9739
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9739
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9739.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2e4bb261fd82f705e0eb0,0x210010101110,[.raw 2 0x3df7757 10 0x1310222020306013b02]⟩,⟨2,0x1793999f5f332152e5bd4,0x10010000112,[.raw 2 0x3df7fd7 22 0x13a02012a0129022801271421141a3c120a1101af11]⟩,⟨2,0x15e4721b08e90dd493d18,0x10010000211,[.raw 2 0x3df7ff5 22 0x13a02012a01290128012701261421141a461101af11]⟩,⟨2,0x8283cb21e90f932c3704,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,0x18b658e923118b38da832,0x1021010001011,[.raw 2 0x1f77f75 30 0x12c024b3b7d3a193719310329022764225a200a1d14190a181e1101af19]⟩,⟨2,0x777212dabef7fd1f2828,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x26356350614e93b061e6,0x1011020001011,[.raw 2 0x1d7ff75 23 0x12c02053b053905330f310a2202200219041802120a13]⟩,⟨2,0x29fe6fe1f5386782f794,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013202]⟩,⟨2,0x56b35eb4a50c5ea82e60,0x20010000111,[.raw 2 0x3ff7fd5 27 0x13a02323b19364b2c0228032732223c20141d14190a18640c7d17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9739.length) := [(0x27611dcf04624e3a3052,1,41),(0x3b88056d2778d6baaf228,3,32),(0x22224fd5b47cdfc2f0f40,3,38),(0x1eaacc6a25dbd55f5074a,3,41),(0xae5e62c343cf33dc8574,13,24),(0x20d4dea95f519c2ac11b6,13,54),(0x5fdc93a6d85906755b4cc,14,44),(0x2715af0d036808070ee48,17,29),(0x7ced5d3ce90c2eacb7a,17,39),(0x82e61e563603b43ed4a8,18,35),(0x135deb7147332462d7a4,18,39),(0xd863a98fcc96d4a121c6,18,44),(0x87696121b1394bb5b798,20,24),(0x28ddbb8e24df8513aac66,20,49),(0x2ef403cf63c6f159baf0c,21,49),(0x2e710978320ac4ab80b38,22,24),(0x142b3cbfe8058dc49abc,23,44),(0x766ce1176eef2ca2a0ec,24,26),(0x4c13aca2bc301a555b44,24,29),(0x22f4f8e8baf718272faf4,24,30),(0xd0582daa4d79532054fc,24,32),(0x809bf83944b26e04d108,24,33),(0x21b474484a89bc7ebcc0,24,38),(0x1360e05d80cdada7036e,24,39),(0x261d6fcf55606c3685c8,24,41),(0x39373836325a7caefc6c,24,54),(0x6bda9b38889bd0a34148,25,26),(0xab6fca02607773efbdb0,25,30),(0x1f22406c1c635601e316,25,40),(0x1d1ff8db6466add55492,25,41),(0x16b9c6ee61af1b7776bc8,25,48),(0x49ff0977543719a1702a,25,53),(0xd12a811f2578b5fd2998,25,54),(0x30199ed7c150c97a4d6c8,26,49),(0x7773eb93581e3d7205b8c,26,58),(0x2e4b04e6a92244c5b3cf6,27,49),(0x3a470360b1a281cbfa1aa,27,58),(0xf50776a7cca1ea169fa8,28,34),(0x1a47f4c13d79650275d74,29,29),(0x2ad11d69e0e6a07aa4a0,29,32),(0xf165c368a64b588d7020,29,33),(0x305e37db61285078dca2,29,38),(0x127eeca7b8ff163e067c,29,41),(0x1ca6e8f12bfed94b5de2,29,42),(0x46258759fa4d484904e86,29,55),(0x471a376e09dcbc2de4e4,29,56),(0x2db5680aee993eeb4489c,29,59),(0xc82e743eb2c5de661de4,30,32),(0x5b55f1bed7cdf0e36b270,30,34),(0x92224df669ea46e307c34,30,35),(0x5ce823b4d83daa2ef70e2,30,49),(0x4e2ff60218359627faa9c,31,34),(0x52baf74387af3e6ed6890,31,44),(0x1095eed17f7a067e4724,31,58),(0x4b7a28fc73c025b0ad62a,32,45),(0x1c2e077d6f2d9e7dfa56e,32,48),(0x5051d5a3e13f64d8ebcb6,32,49),(0x4e322c83651580d97e8c4,32,53),(0x323d2a9dd01ec6e4557c2,32,57),(0xcf5b49333dcc94b12e5fc,33,36),(0x47aa231dcd1f57a0c4dd0,33,49),(0x96107f7e0e70c4306bf4,34,40),(0x10d97a3123e2cfad9f4034,34,48),(0xb7b572b4471c826ad432,35,40),(0x186cd14585a2754c93ec4,36,38),(0x12f163199ceb7974b137c,36,42),(0x50963356ccb522b713d9,38,49),(0x4f0871a462a6c2e53ca9,38,54),(0xd7a6afbd4791603f0,39,39),(0x3d398da702e5a41ae0ef,39,48),(0x329066210c71074ed03,39,57),(0x8e8232ea2c5f08a1faf6,39,59),(0x6f1f3fa0276e43687c3d,40,44),(0x5f7821eb56766a1366b5,40,57),(0x450bdedb1b81a6801be8,41,49),(0x2fb88e9365db2370cd4e,41,54),(0xce1a045cffd21643e153,41,58),(0xc86432abebff744c0a2,42,44),(0x5e9c14ad31c3226b18bc,42,49),(0x30862d7719610b611efae,44,55),(0x611ff57a46dd5f0c15a38,54,55),(0x262adcda22706c735be94,54,59),(0x2c3e7da783037870c8065,57,57)]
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
theorem conclusion : AffineWireTree.Solves t9739 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9739

namespace W113Vega13.C00.N9743
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9743
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9743.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x15f42ea27ae92362cba4ca,0x2010010000111,[.raw 2 0x3df7fd5 6 0x13702013a02]⟩,⟨2,0x36c57e9afd7a4558e8f14,0x210010000111,[.raw 2 0x3df7fd5 13 0x13d013c013501300209013a02]⟩,⟨2,0x5caf118dcb53cedf7279c8,0x1010010000211,[.raw 2 0x1df7ff5 27 0x137020a3b193a05390538053505310f300620041d041806111e17]⟩,⟨2,0x19fb440bfa89964bac20fe,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,0x11bc62643150e4f43b550c,0x110120000110,[.raw 2 0x35dffd7 17 0x13c020535052c02200419021702110a0d]⟩,⟨2,0x9b90dc8be93d267274f8c,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9743.length) := [(0x45d47469c9d8124d017c38,14,57),(0x1376b61570b9cd787bac44,15,60),(0x32774a89926da2b79c9014,17,24),(0x10dc285120d34aef2beea,17,39),(0x6f605f82a1fae9d037662c,18,36),(0x69b62477fd566e75bb715c,18,61),(0x1f4ced048aec6523f5cc30,20,48),(0x152ceed25d53dab43fbeb4,20,49),(0x3e4f10f6f7c02109b1b04e,20,59),(0x3803122e70f5b62c016214,21,57),(0x3c31e8163018e26b9d50,22,25),(0x13d7a1a3121be61b6dcc34,22,34),(0x2528554588d3725e8ed5a4,22,60),(0x1a08c8a9cd18af0156fb14,24,24),(0xab4b8c9724404895394d8,24,27),(0x302bdc84fad778a433ef30,24,28),(0x2ee88d7662e5d79867df30,24,30),(0x13ce0552849ac79c8b44,24,32),(0x15e48a3682bfbe71309ad0,24,33),(0x40ef9d43c72c16bbd25e,24,38),(0x112fee3802ae2e93fc7400,24,51),(0x2ff06f2c9d6e8c07c5e9ea,24,56),(0x118228e018e9f7bba7c7d4,25,25),(0x9fb820e779cecfd243274,25,26),(0x18c9d526f223e47e27cf0c,25,32),(0x140985cee954abdc553628,25,33),(0xc6a17abdf3a22967f308,25,38),(0x3e43ed631a9e501f8f4aa8,25,44),(0x1e91427f2963f63477d8ae,25,54),(0xc5a8c5d9507b2bf10e58c,25,61),(0x36b101b5f4af64b5791a0,26,29),(0x5b38e48d18db0a0db657cc,26,34),(0x55d2286274ca88d3f7c8f0,26,35),(0x5d282e6b1c7e047ed076d6,26,44),(0x58a94894610b0d782aa28a,26,49),(0x61a7c403e160e60fd46d32,26,61),(0x654865501dc3b5f196eaec,27,34),(0x1e65165fe6cc7369249da0,27,60),(0xa87f790789b0e7a1720ea4,28,35),(0x8049c5664b35c374d1381a,28,44),(0x396f581f904cb9a59f6864,28,49),(0x18a805874b76f50a545b5a,29,29),(0x5b3383db6abc9c783da930,29,32),(0x2e47949a57a6fe6921e09,29,38),(0x15dc3c970887fdb2f2b60f,29,48),(0xc73cd55f0988f5f093ff1,29,52),(0x258da7947152eef00f1396,29,56),(0x11e8f32f0eeaf890bb23d1,29,59),(0x244780f9dab4b803ceede4,30,32),(0x4766cd13d5425ac303ec14,30,35),(0x10022aa8a6d360ce739752,30,49),(0x4fb3922859dbaf2afafbb4,31,44),(0xd7b9c7b99e1daf96dcf22,31,57),(0x6549352e42fa5a43d1ad2a,31,61),(0x14a0e3b957af74f686b478,32,32),(0xc03849a76e6f953dde78,32,39),(0x26baec0eb4ef84f24ccfa,32,44),(0x9ba0e250a939cfeabdc06,32,49),(0x58e1c9973058e848851786,32,59),(0xcb1b3f5e8e1467ca8d78,33,49),(0xc5bf6fb90f5c9aa9da814,33,57),(0x8465c4ddb828ad14b88ace,33,60),(0x8c1563cd13c861cc80660,34,40),(0x2255dbeb0a847b06db78c,34,42),(0x69fe6d37abc4581934e56,35,38),(0x43086a490d38a1975b0e,35,40),(0xca4feec951b0e9c6e486a,36,39),(0x5e1abdd27ad334ced516,36,42),(0x88684f661ed2852396d17,38,49),(0x6f32153b393ed506c6e04,38,54),(0x2d25bf4aebabce67948a7,39,49),(0x1a9da071da491a56ce212,39,51),(0xddeabc7ced948f3e680e,39,54),(0x132a38f130db0bf77a8539,39,56),(0x13afc50f06f5a8500c49b4,39,58),(0x2407283d24fbda4c43ebd,39,59),(0xbd358caac5f2d003c6807,40,57),(0x2002ee76022754b84140c,41,44),(0xcb31fa505143b0a16705,42,57),(0xb4b5775435b009a65f2e6,42,60),(0x5494be6159e097d7b300d5,44,46),(0x497964fc458938dc6ca3b,44,48),(0x156110ee85645fb34e2218,44,51),(0x75fd35199ea2e249e17835,48,61),(0xb8d0ce4840f681254d3eeb,51,61),(0xb8a5a7e0a9a7e8ce323ada,56,61)]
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
theorem conclusion : AffineWireTree.Solves t9743 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9743

namespace W113Vega13.C00.N9745
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9745
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9745.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2b5da80063349ab7047570,0x1010010000112,[.raw 2 0x1df7fd7 27 0x13702143d0a3b053a05360f3505330620041e0c1d0a1912123217]⟩,⟨2,0x7afc37434b747a8c236c94,0x1010010000211,[.raw 2 0x1df7ff5 21 0x13702053d053a0a380220021e021c021802111411]⟩,⟨2,0x115c7080c470e523bd07cc4,0x2010010000111,[.raw 2 0x3df7fd5 6 0x13702013a02]⟩,⟨2,0x453c00b15e6490469e7150,0x10010002111,[.raw 2 0x3df7fd5 6 0x13b02013a02]⟩,⟨2,0x1086967f366f6f5e9f1882,0x1020010000111,[.raw 2 0x1ff7fd5 30 0x13702193e323d323a322d322c0228032764234620461d0a190a1801c819]⟩,⟨2,0xbfaf2ab94707a0fca768c4,0x110021010011,[.raw 2 0x35fddf5 23 0x53e05350531052d0a240220041d04190a11013d020c04]⟩,⟨2,0x1d09493adefb04c793b692,0x1110201010011,[.raw 2 0x15fddf5 21 0x53e05370a240220041d021902120a0c0a11013d02]⟩,⟨2,0x9b79d7e1a794a96c15cef0,0x110120000110,[.raw 2 0x35dffd7 17 0x13c020535052c02200419021702110a0d]⟩,⟨2,0x97e8c1feaa0dfe8789a920,0x1011011000012,[.raw 2 0x1d75ff7 6 0x12b02013302]⟩,⟨2,0x71d6050ddcce88aa69c204,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9745.length) := [(0x20f749b3d873aa4416f10c,13,25),(0x11af17203f51926aaf5325c,13,35),(0x3dbe2c6808431d5c605b1c,13,49),(0x27c3a56d0f2094d406bb8e,13,62),(0x494bf47b18b1d6bcc34940,14,60),(0x14ede566960053b4ba97142,14,62),(0xba44b5b364e02c0ff20830,15,60),(0xaec2622d73850113b71c,17,39),(0x444a9a3b5ebe28cf90c6e8,18,24),(0xb5bc188d49cf2628ca6b54,18,25),(0xe01828a5d470197335b2c0,18,36),(0x30a02b7c46665e50225afa,18,58),(0x1a795dc6bf7853100ff16aa,19,62),(0xc2e6b01922767a9f14e076,20,55),(0x112b9757f295b127148143e,20,61),(0x558b7d9ecbfeef523358a6,21,49),(0x690fb8533a90b3314958e8,21,57),(0xb9c60c50c63ecfdd1f38b4,22,25),(0x145a023ca4feccdafa056c,22,49),(0xfeeceec7f96723c47e2782,22,57),(0xba726f04b2b1817db415f0,24,51),(0x954896376d6c64d387c14e,24,53),(0xa24696d55d4da153fb5474,24,61),(0x2973c41c858ee4b6663c8,25,25),(0xaacd59e80e2b8970df6748,25,33),(0x5a8c46f4a52554dbd32db4,25,35),(0x108b8134d276c1f14f37da,25,55),(0x21e5353b12c2c8429aa6774,25,56),(0x7f67b00f32ebf44f8f8410,26,34),(0x30a337646750c491ee15088,26,35),(0xb992ad4859de63a9430026,26,62),(0x4e4c36ace149dce632e4e0,27,29),(0xcdc2e25712d971ab497090,29,31),(0x7a3aacf125e1e98fe9dfe4,29,32),(0x21d196ca2abe55786b609e,29,40),(0x630e3abae2864e42cf066,29,41),(0x12beba6ffbde0100b30302,29,42),(0x47c550dbd1d695a68bd44a,29,46),(0x5fb23c5c7c19a7cd7ec880,29,49),(0x19036f944d5cb4fa7a89d20,29,51),(0x1b92b2c24954aef486cc8fe,29,56),(0x2b4d707868d3d77c6cfc4b4,30,35),(0x15253667e517b528b8155c,30,55),(0x9dbc88fd60e403381c3804,31,35),(0x67fcd7b68e57731f5823d2,31,44),(0x1075242959101ded66c092e,31,62),(0x8e2dd6e7afd27d23f68e64,32,32),(0x192c49653c5021e37fddf68,32,48),(0x1593d39937102d4d78415aa,32,49),(0x182ba94f48048c4b6bb9a2,32,53),(0x20da716945b9b7ed3809f1c,32,56),(0x44b84e823a60eea79959928,32,59),(0xa54f02e22a337210e75f90,33,34),(0x208ddb380d1ae5a9b054438,33,36),(0x1fdda07710dda35bea9df3e,33,62),(0x345bcaed29315d5e0c42c6,34,42),(0xaaa844c5d3d6133ff1202a,34,51),(0xd292d13c2e45369cd75708,35,40),(0x65b6cb27b0a27d44549ec,35,41),(0xca0b1e888947675b6187c0,36,40),(0x2b8dc22403a987aca9e162,36,42),(0xe3e220a7ce2047c2d3ae5,38,49),(0x93a8a6b969b2ba97aba44,38,61),(0x455ec5bcb2cca5d65b51e,39,49),(0x19a52421527261a463a73f,39,54),(0x20b4ea7f38d318fdeedb74,39,61),(0xe903d73208a7a429062b0,40,45),(0x19ffcd7b273fb843552953,40,59),(0xea12b472918dcca97ba70,41,56),(0x36eb477371e0f17ef62d91,41,59),(0x271775eb8fe2b12263cc62,42,60),(0x1e2f2b195458de8fd464efc,43,59),(0x38736dcec0d2d29865f9d39,44,48),(0x38a855055b8fc6817cec0b9,44,53),(0x34bba71babbdf6f51bb653e,44,59),(0x3025f8f17756b52b0d501f8,48,55),(0x4599a9c7612113cacc3a845,51,62),(0x18b5e53e6bb7023e9cf0707,55,59),(0xedd1b2d01185f94dd53f79,55,60),(0x143d8cc45848275782462a,55,61),(0xe824bba21be2d4edfba857,56,62),(0xf163a6a93341cff66086b0,57,59)]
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
theorem conclusion : AffineWireTree.Solves t9745 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9745

namespace W113Vega13.C00.N9746
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9746
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9746.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x144bbfad2555598fbe572ee,0x11021000011,[.raw 2 0x3d7dff5 27 0x13e0131012c06053c0a360a350a311e24041906180612040f1913]⟩,⟨2,0x26edc1ffd9f83b26ed4c7f0,0x11011000021,[.raw 2 0x3d75ffd 12 0x13e0131012c060136022404]⟩,⟨2,0xedcb6ac34587e1f2930f9c,0x2010010000111,[.raw 2 0x3df7fd5 6 0x13702013a02]⟩,⟨2,0x7b1f366392819762f5879a,0x1010010000112,[.raw 2 0x1df7fd7 27 0x13702143d0a3b053a05360f3505330620041e0c1d0a1912123217]⟩,⟨2,0x100b2b6f321d5d4cc7133f0,0x110120001110,[.raw 2 0x35dff57 16 0x13c013b013a06013e0131012d020c08]⟩,⟨2,0x1026ce66c2fc3737f438fa2,0x110010001112,[.raw 2 0x35f7f57 25 0x53c0f3b05360a350531021d0219041202101413013e020c04]⟩,⟨2,0x1548a203be2d59f4a8623f0,0x110210001110,[.raw 2 0x35f7f57 12 0x13c013b013a06013e020c04]⟩,⟨2,0x1fe707a82f34501efda7e,0x1110010201110,[.raw 2 0x15f7f57 23 0x53605350531052c0a230220021906100a0c1413013e02]⟩,⟨2,0xce32b81909b466813d3ca4,0x1012010001011,[.raw 2 0x1df7f75 27 0x12c023c3e0f3c0a3805370a3537314622081d08182011020d5517]⟩,⟨2,0x623da6dbedf9fdd978f546,0x1020010000111,[.raw 2 0x1ff7fd5 36 0x137024b3d7d3a323101962d7d2c032807270196233222019620018c1d0a19141803a91b]⟩,⟨2,0xd2f59c3b7631d6b3f38ba8,0x10012000111,[.raw 2 0x3df7fd5 25 0xf3e143b05390f371431052b02200219021204111e15013a02]⟩,⟨2,0x3a681b2a122278a7d5d054,0x1110010000112,[.raw 2 0x15f7fd7 25 0xa3c1937053619350a310a220813020d280c2d13013e020304]⟩,⟨2,0x46b208e9595ebf28f88ce,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,0x1dc31c1c5dbc3da96132264,0x1010020000111,[.raw 2 0x1dfffd5 29 0x137020f3d053c053b1e3a053905331931192d0a240220061d02191919]⟩,⟨2,0xca557ccae6668e1bd1331a,0x1021010001011,[.raw 2 0x1f77f75 23 0x12c020a3e05370a310a220420021d0211020f0a0c0f13]⟩,⟨2,0x14cd19217e21fd515743172,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013202]⟩,⟨2,0x3ae403750c427c0e722e76,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0xa45009ae1d203f380c0c5e,0x1100100111120,[.raw 2 0x17df55f 12 0x136022404013e0131012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9746.length) := [(0x40c3509de70748fa8b0320,13,54),(0xdd1de7d3029a2bdd88c50,15,26),(0x73cf8617a0d30032a33220,15,32),(0x14d583e7fe8cb3d7ebe7434,15,33),(0x69d10d4423bb86b740eff80,15,54),(0x9f84cac112d23240f08eb0e,15,59),(0x23ecccc15d0bbea70a32ce0,16,24),(0x5bb121198cc384e9ecaa58,16,54),(0xdcafb7df0750de85a6b758,17,17),(0x1c1a77f0d050547b7215b10,17,19),(0x3c565852975ed1281cb56c,17,39),(0x3a408e24f61863ec407978,18,18),(0x18e7b41a3061910dc7c1f90,18,58),(0x41e91375ad6de07ba62c5c,19,29),(0x43615250d36a19a7462aee,20,49),(0x186d6d090aa23fe5cb0eff8,20,53),(0x16e5718565df220a249164e,20,60),(0x170578366d06069b8c40fd0,21,25),(0x1c8f72a7991b7da44d26b6c,21,49),(0x51c42a27ed324985286f634,22,25),(0x1cdbcc56969d6d3602455c,23,44),(0x6a2e460490065048c6ac5c,24,24),(0x129036dabbe5c610bf0564,24,28),(0x89f9559cbd375f5d2aad56,24,61),(0x16186902fd737cd32cd5f70,25,29),(0x21469025dfc042eac239a4,25,38),(0xd384ed63112c85477ab56c,25,43),(0x3cdbca9987d4884f88de02e,26,54),(0x6aae62176db74142fe3f4c8,26,60),(0x396e5b46385ca04412d19d2,27,60),(0x642b478d27f666649377b6,28,60),(0x7d0b7177f6d7f529ade198,29,30),(0xd315f9364c3b9706fedd8,29,31),(0x2ab3ce86ccf6b99e170a76,29,41),(0x1781f5265c21c39383b3ae,29,42),(0x482884bd2180796eb787994,29,49),(0x4736e33fff668a12b2a97bc,29,51),(0x1eb34424ba5e1f53f5cca5e,29,56),(0x2d8f3e59980bca036612148,30,32),(0x554534104eebb04e18fdc5c,30,34),(0x3e9abac401352572e47f782,30,55),(0xaf5ddd5fcdbcbb0e02283c,30,60),(0x7be86d3a7c7ce84296c4c4,31,32),(0x9b6376616659544093fc698,31,44),(0x22cbb91bc228edb99e05156,31,54),(0x5dfffc77db5f04beb21fb8,31,55),(0xd2b7f860ea9ab66f1b0cbc,32,33),(0x33d98636d1dcc2ca6b71fe,32,40),(0x14c0566a3944192ca7704c,32,41),(0x1353e458d539536857e339e,32,57),(0x31f5765fd47cb27169de5e0,32,59),(0x1caceaaca19350170ed6190,33,49),(0x2d9d21d2bc367db2402487a,33,55),(0x1103d02ef9b217eaa9b7f82,34,40),(0xb166a877347b51aac8374e,36,38),(0xd00d2a0d54218fca592c7c,36,40),(0x1ca50f3003ba2fbdf3b951a,36,41),(0xadc400810086825a804ac4,36,42),(0x5d51dc3d7fc1f34e02e57b,38,59),(0x231d5766dc8ba2d8cfcde9,38,61),(0x3fcb7449f9784efd13e1a6,38,62),(0xf054099c7544be08b15bf,39,48),(0x5ccf7a71f4070dc36a1456,39,49),(0x6a001dd0d1fb116b57de6d,39,53),(0x25543e99cffe84daf3f32f,39,54),(0x1267bee348c041443c953d,39,55),(0x2a53afa3b303719d5a0834,39,56),(0x7b5376e3a5949d7a0d0e9b,40,44),(0x6f9667e38a5a0904ebc024,40,45),(0x91b0b0251d842e8c243fa5,41,54),(0x2e4e4985c71a717a5151d0,41,59),(0x1c20a7c4c339dc2d2ba2be,41,62),(0x5a3793a51da41eee84829b,42,44),(0x8a66137809e267934a7749,42,60)]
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
theorem conclusion : AffineWireTree.Solves t9746 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9746

namespace W113Vega13.C00.N9749
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9749
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9749.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x604635db25c49decff54b88,0x10110201100,[.raw 2 0x3dd7f5f 51 0x2ac3e7d3d193c643b1939323501962c022803275a2028181e1203f419143c05370f360a350f311e23021d02191613040d4115]⟩,⟨2,0x1eb55d22f6016d7752ca29f2,0x111021000011,[.raw 2 0x357dff5 38 0x53e053a05350f3105300a2c041d021904120f13053c053705360a310a2d2824022008181911]⟩,⟨2,0x43461f359ea145797baf5688,0x1020010101110,[.raw 2 0x1ff7757 31 0x13e013c01360131012c02240c053e053c05350531061d021802120a0c0a11]⟩,⟨2,0x1ab7540f680aede56bff83ea,0x1110010000112,[.raw 2 0x15f7fd7 21 0x137020b04053e0a3d0f3c0535061d021702110f0f]⟩,⟨2,0x986117f7ff71e717f41bd3c,0x2010010000111,[.raw 2 0x3df7fd5 6 0x13702013a02]⟩,⟨2,0x3033b7d36eaeaac698be33c,0x1010010000112,[.raw 2 0x1df7fd7 27 0x13702193d053c053a14380535053001280220041d061c0a123217]⟩,⟨2,0x1152f43e60653d780ac61bc0,0x1012010001011,[.raw 2 0x1df7f75 10 0x12c02013e013a013806]⟩,⟨2,0x4e93f1062c4204f2dc1bc62,0x10210100100,[.raw 2 0x3df77df 12 0x13e02013a0138012c022408]⟩,⟨2,0x40d118a50bc9948fb38a17be,0x1010020000111,[.raw 2 0x1dfffd5 31 0x13702373d0a3c463a0538233537310a300f2d02280420181d0a1910184b1b]⟩,⟨2,0x3459329c3427a7f6352bcc22,0x210101110,[.raw 2 0x3ff7757 21 0x13d02053e053c05350531061d021802121e0c0a11]⟩,⟨2,0x10518cc05df5fa2b98b7091a,0x10010001211,[.raw 2 0x3df7f75 17 0x13b020f3e0538053704130c11040d190d]⟩,⟨2,0x16977db33651bdfebcfff566,0x10012000111,[.raw 2 0x3df7fd5 27 0x143e1e3c193b233919381937233102200217021504114b17013a02]⟩,⟨2,0x31b32cd9efc22f0578bb04,0x110110200110,[.raw 2 0x35d7fd7 40 0x4a63e01af3d01e1364b3502ac3303db3101c8301529042701aa1d14180a1301fa1009c91b013c02]⟩,⟨2,0xd19a5dc40e6457758447610,0x110112000110,[.raw 2 0x35d7fd7 6 0x12f02013c02]⟩,⟨2,0x2d86cffb33f237174747dc82,0x1000120111100,[.raw 2 0x1fdf55f 38 0x53c053705360a310a2d2824022008181911053e053a05350f3105300a2c041d021904120f13]⟩,⟨2,0x22434ae421e4e3dc5862a1c,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0xce1b0033827731fb7c18446,0x1021010001011,[.raw 2 0x1f77f75 19 0x12c020f3e053805370a2004130211040d190f]⟩,⟨2,0x119ebf9e8ab9a51593802dac,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0xf84b81a0287702a54a01cfa,0x110121001001,[.raw 2 0x35ddf7d 23 0x13a0139013506053e05370a360531021d041904180f0f]⟩,⟨2,0x4f236b7abdc520e33cef9ea,0x1101001210011,[.raw 2 0x177ddf5 51 0x143c05370f360a350f311e23021d02191613040d411502ac3e7d3d193c643b1939323501962c022803275a2028181e1203f419]⟩,⟨2,0x608a57ffaf82d6272afb27e,0x1100100211110,[.raw 2 0x17dfd57 27 0x136022404143e0f3c053a05350f3105300a2c041d021904120f15]⟩,⟨2,0x156f1a9369dc27a118fcc3e,0x11011200001,[.raw 2 0x3d75ffd 27 0x143e0f3c053a05350f3105300a2c041d021904120f150136022404]⟩,⟨2,0xe6240975c4688d79d11902,0x1020011001011,[.raw 2 0x1ff5f75 31 0x13c0131012c022408323e0a3c1e360f35101d021802120611040d0a0c2315]⟩,⟨2,0x1b7d1a3aab6989e4d3cb3402,0x1101001010211,[.raw 2 0x177ddf5 34 0x138020c0402ac3e7d3d193c643b1939323501962c022803275a2028181e1203f419]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9749.length) := [(0x1b8fa8195bd7b75a63253a90,13,13),(0xb02cb260b6c70cbcc7032c4,13,25),(0x202b6dd76ca85ef1ca0dbedc,13,56),(0xe78b2b2d202ce87a4c2bc24,14,25),(0x2bef7b89f86c61d5dd432124,14,54),(0x2b2e90aa237816910caa13f4,15,15),(0xbe9af6287648ce501a583fc,15,32),(0x253fe427a27eed676387f74,15,33),(0x42807679003fdcc312a18124,15,61),(0x502fd748dc5f6fcf99528f0,16,16),(0xd7ec32ecd35b89196db8c40,17,19),(0x2eae0b4a061f2683b8f28f2,17,39),(0x12efd415184a54ce6687e6c8,17,54),(0x901331daf2fc211b73cce88,18,39),(0x454c89280968c1b5310551c4,19,19),(0x531accde9b455d78999cdda8,20,24),(0x25a1cf44d572b2b4aa4501d4,20,61),(0x8c969945bbd13b7b7efbbade,22,49),(0x3f692d8dcc1ab5ac3817531a,22,61),(0x633a27136b3109b4b2a5afc,23,24),(0x12d81c84970d07e743b79050,24,25),(0x1953b37107b5dfca74acdf10,24,32),(0x1d646ca0723b000c6719959c,25,26),(0x52a56f9e817ea7a95f04f77a,25,54),(0xa9539f97642336869032c68,26,44),(0xdbce4589ce573ee3f189e05a,26,55),(0xc910b4c47833757fbb8abc4,27,29),(0x4805c58264d35b9fb9c6d2fc,27,49),(0x1206f5f1bdbe2ee74b9bf8b0,28,49),(0x644b9c051163552aeff82098,28,53),(0x4b95ed13300a1727e908f66c,29,29),(0xb9f438d5b41c70ca7e9c8e8,29,38),(0x4da39501bc19ef503cbe4f4,29,40),(0x3cb0113ded6b2742196e524,29,42),(0x30294fd7266fa75fd083111e,29,57),(0x9b15ec6974978beccc09efd6,30,49),(0xbba25523c718c9d78eeef3e,30,53),(0x10d13cb5afed4665f8e26510,31,44),(0x4c2ae654ccfe1152293846,32,38),(0x5a4bfe82c116207377864,32,40),(0x2af27a178f8c7bb08193088c,32,53),(0xa2a37d1df2d8cc5f8fab71c,34,40),(0x5482303f7f957e82f4df790,36,41),(0x1f23dc9c86067c02802cc85,38,49),(0x53a16e36fac6e9a40e02c72,38,54),(0x105380b134d00558602aa203,38,60),(0x144773610659c4c001879cde,38,61),(0x438248ca5ad5437617d4583,39,48),(0xb79bcd7a4bd6dd31575c1b5,39,49),(0x7ccc814de188d5391d212dd,39,53),(0x133b35d21ccceedb750d49e3,39,55),(0xe63573aee30e32170052d27,39,60),(0x7650c100362b9adbc9ae315,39,62),(0x48df90de0fa60e8f6b2dac7,40,53),(0xc5edff96dc3ac011b718b6f,40,59),(0x1fc214817ab77598d84239df,40,60),(0xb598a28b82a1df879b43f0,40,61),(0x1d1b8de36a95848a2a92acb,40,62),(0x8857e9eab083c1db199089f,41,49),(0x12600cd9558bc085af34b4a6,41,53),(0x6ab2ccc371a95cbb165fbfd,41,55),(0x25488c771730723aeeeabb5f,41,60),(0x1e4fa8996753835b53f5ab8f,41,61),(0x11d5fa78c589d4733ed4ab5e,41,62),(0xaa10bdec71e5c50fce56508,42,44),(0xfd6cbf187104ad3298f4cdd,42,49),(0x4109c44baa42fc2ba38c9d4,42,61),(0xd2f00259c762db271d50d7,42,62)]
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
theorem conclusion : AffineWireTree.Solves t9749 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9749

namespace W113Vega13.C00.N9751
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9751
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9751.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xd200d1fe968b1d6b04adb68,0x1000110101120,[.raw 2 0x1fd775f 27 0x13d020c04053f0f3c0537053605350f31052d1423121d02182315]⟩,⟨2,0xcf60530c319947849da3138,0x1010020000111,[.raw 2 0x1dfffd5 31 0x13702373d0a3c2d3a05380a3550310a30282d02280420181d10180a124b1b]⟩,⟨2,0xdecce26ce13733ceabede38,0x2010010000111,[.raw 2 0x3df7fd5 6 0x13702013a02]⟩,⟨2,0x12b6d6fbd421c848d73876fe,0x1010010000112,[.raw 2 0x1df7fd7 27 0x13702193d053c053a14380535053001280220041d061c0a123217]⟩,⟨2,0x1401578c034b27850e6d1b34,0x110101000211,[.raw 2 0x35ddff5 25 0x13202053f0f3c0537053605350f31052d1423041d10182315]⟩,⟨2,0x19440bae113ab3e2323f217e,0x1000110121100,[.raw 2 0x1fd775f 42 0xf3f053c05370535053332240620081910182d13053f0f3c0537053605350f31052d1423121d02182315]⟩,⟨2,0x225620e97d784dd9d3d3aae,0x1001010121100,[.raw 2 0x1f7775f 42 0x53f0f3c0537053605350f31052d1423041d10182315053f053e0537053528240a2304200c1d04191e13]⟩,⟨2,0x447007598711a93235d98c8,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,0x11440229671065340238889c,0x10010002111,[.raw 2 0x3df7fd5 6 0x13b02013a02]⟩,⟨2,0x7a7f506db3fdd267f11349e,0x111001020011,[.raw 2 0x357dff5 42 0x53f0f3c0537053605350f31052d1423121d021823150f3f053c05370535053332240620081910182d13]⟩,⟨2,0x12c87365735ce6d33df7fd66,0x111001010021,[.raw 2 0x357ddfd 27 0x53f0f3c0537053605350f31052d1423121d02182315013d020c04]⟩,⟨2,0x61aeca58aacd0a76cafac0c,0x110010001102,[.raw 2 0x35f7f5f 27 0x13502053d0a3c05390a370220041d021902180214061302111417]⟩,⟨2,0x1136d279f4de18926ca82018,0x1011011000012,[.raw 2 0x1d75ff7 6 0x12b02013302]⟩,⟨2,0x8124fc9aca4e8130aaf8144,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013202]⟩,⟨2,0x41bc8c50f754e0820d3afc4,0x110112000110,[.raw 2 0x35d7fd7 6 0x12f02013c02]⟩,⟨2,0x10babe86da54fae9da39dd8,0x110020001101,[.raw 2 0x35fff5d 29 0x1350201af3f0229172705bc241421462001d21d02f21901e61805ee13]⟩,⟨2,0x12fc0644bdc6c7c955a9f726,0x110020100110,[.raw 2 0x35ff7d7 25 0x131022204053e053c0a3905350531021d061802120a0c0a13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9751.length) := [(0x7860af50ce3711f2cc2b34,14,25),(0x1414ac85b4c972e8249935c4,14,63),(0x355468c17966d26e7cd7a04,15,32),(0x1710cc1bc534dfb50ce9f980,15,49),(0x2f83b810738614ccebd0d1c,15,51),(0x53aef9f50b26e5d805906c8,15,53),(0x5b10ea1dd2f2a2aec8e9e78,16,32),(0x72ab03fb04d55f7f40bfac0,16,51),(0x5387efcef385020ab82554d6,16,53),(0x7efedbaeaefe61161fe88e0,17,24),(0x40ca5662d37ddcb5abae16a,17,39),(0x28f4a1fb9731785f7371b0,18,41),(0xb0538562b26a1f7a0c759f0,19,19),(0x188a986c9d7c732452189aa,19,41),(0x3f906c33b0d31285282fcf2,19,54),(0x29924f4b24caef89b77b0928,20,48),(0x7b560f51a936b800bed6e0a,20,49),(0x3c756b9a2388db998bd7186,20,53),(0x16611b582316ae4440e5f284,20,61),(0x4bf529346eb16c87431aec8,21,29),(0x1237f95152169dcc2da4fbe8,22,25),(0x1fedf682835d641490b112b2,22,57),(0x169329d9ff536c69f9934840,22,61),(0x41ec39cc26c9db5d28f1b87a,23,61),(0x1915625a1dae5546a97350e0,24,24),(0x11d9e2e839bface62d8b6580,24,32),(0x1650c2bfa4230522ba841c6,24,38),(0x1c90e301e768a3b0759d89a,24,42),(0xc0f14b90da903c9577369c8,25,26),(0x49025ec0226657508034024,25,33),(0x1f226d804def07473ba158,25,42),(0x4eb4cf1feb6c85ddb576120,25,53),(0x5123e2ad9eb23dcdc6dc398,26,32),(0x4635a3cd8afc4ec80803d98,26,60),(0x6b4dfcf7894a9e721463d516,26,63),(0x3008ef5c32971d05f905fcac,27,55),(0x13054fca382c863d35fdfc02,27,57),(0x16746fb72828c95e27c5f49e,27,60),(0x2aeb08e60b9ee69301c69c18,28,57),(0x1336c624e1093ecf3068cb78,29,29),(0x9a23924fcf4bb4189d74700,29,32),(0x87256c6822760c6f63539e,29,38),(0x89e7a15b569ccb078026e,29,41),(0x171b4478b86937ec53287566,29,57),(0x1d0eccf1ee2df1a61ff46e8e,30,55),(0x2725b2e3fb57097a4850aea4,31,32),(0x3fb18bd1df336f989d95e578,31,44),(0xdb8047945bd12d26f1edcf6,31,60),(0x82b35505cf0ea81f0170af8,32,33),(0x8fa206c39647ebdfb5b38ca,32,51),(0x174ad46d45f4c5fcaba1d4b0,33,35),(0x1febe56116fe51f48e924afa,33,49),(0x74447ae5a5400681f5179ae,33,61),(0xe1b4f4f7970e144e162c532,33,63),(0x5e34877a406f85387ce673e,34,38),(0x7060722c1ca2fc36d51df24,34,40),(0x1c3884b8c7bed8b5c9e2d18,35,41),(0x6f04dc5514ef2c99694439e,36,39),(0x16aa5a7eb8f83d702d2a83e,36,40),(0x984126763a315c2227b7516,36,42),(0x330b5081712bf14f764c897,38,49),(0x3d477ecc3052e978ea155eb,38,61),(0x35593a9eb104c9a0b087d6f,39,49),(0x708a195751a29f8502ff6f,39,61),(0xb30e2a4de3cc43157e1f81d,40,60),(0x28d07a4b1e971b00e47bcbd,40,61),(0x5632ce6d6406f8077e412e1,41,49),(0x7bcb0665ce34a9e8c8382d2,41,53),(0x4713533306560d84badca8,41,56),(0x69585d672cf96c009c6905e,41,60),(0x459e9cf05e4a2076e8e273b,42,49),(0x83ae0450d5e21ac8504c8c,42,58),(0x522f5cf4f8c289ed02edc35,42,61),(0x1f7fd1c605484aa7855b931,42,63),(0xf6df79c263737159171c086,54,54)]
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
theorem conclusion : AffineWireTree.Solves t9751 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9751

namespace W113Vega13.C00.N9752
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9752
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9752.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x37040c2e4752ac1137369e9a,0x11012000011,[.raw 2 0x3d77ff5 27 0x13f0131012c06193c05370a3605331931462402120e11040f3213]⟩,⟨2,0xf061c376d9c4851c4c93e5e,0x11021000011,[.raw 2 0x3d7dff5 27 0x13f0131012c06053605350a31052d1424041802130212020f0f13]⟩,⟨2,0x3a8bd368f683f2596a0d19f6,0x110010001112,[.raw 2 0x35f7f57 29 0xf3e0f3d373b193646350f310129041f061d061306106e17013f020c04]⟩,⟨2,0x1b27dfa9f40e1d347d382758,0x111021000011,[.raw 2 0x357dff5 38 0x143f0a3a0f352331192c0a22021d021806131913053c053705360a310a2d2824022008181911]⟩,⟨2,0x4cae82d97ccf8ef8a24f7ea,0x1110010001112,[.raw 2 0x15f7f57 22 0x503e5037503501280a210a1a2a100a0e01b911013f02]⟩,⟨2,0x23ade6094c8ee390c049ea50,0x11011000021,[.raw 2 0x3d75ffd 12 0x13f0131012c060136022404]⟩,⟨2,0xb941d34e0d46bd364ff6cb2,0x1010010000112,[.raw 2 0x1df7fd7 27 0x13702053f233d053a1e3805350531052d0128021d0e1c10124b17]⟩,⟨2,0x5c05ab8669c7890ef9a8e2,0x1010010001112,[.raw 2 0x1df7f57 51 0x1963e7d3c02c53b03903719357d2c0227032601fa24142014181e11281004f11b143f0a3a0f350a310a22021d021806131911]⟩,⟨2,0x11b97cbadf82f34070757804,0x1020010000111,[.raw 2 0x1ff7fd5 31 0x13702193f323d4b3a19354b2c01280127032601962328203c1d0a1801af19]⟩,⟨2,0x659f9720ba6d792aa4860178,0x1010020000111,[.raw 2 0x1dfffd5 31 0x13702193f01823d01873a28381935019b315a2d0528241d081c1a1801af17]⟩,⟨2,0x21b00c1c49a14ad6ca922c7a,0x1100120111100,[.raw 2 0x17df55f 27 0x53605350a31052d1424041802130212020f0f13013f0131012c06]⟩,⟨2,0x22ec8b123de0d53b0e5dd470,0x1000120111100,[.raw 2 0x1fdf55f 38 0x53c053705360a310a2d2824022008181911143f0a3a0f352331192c0a22021d021806131913]⟩,⟨2,0x87ba514a646c05899f7e892,0x1021010001011,[.raw 2 0x1f77f75 23 0x12c020a3f05370a310a220420021d0211020f0a0c0f13]⟩,⟨2,0x186a4fdb2c02a936b78b9f5c,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013202]⟩,⟨2,0x1374faac558eb0d20c48d530,0x110020100110,[.raw 2 0x35ff7d7 25 0x131022204053e053c0a3905350531021d061802120a0c0a13]⟩,⟨2,0x71612152c5f49c164a29bc8,0x11010200011,[.raw 2 0x3d77ff5 29 0x13f0131012c022208193c05370a3605331931462402120e11040f3213]⟩,⟨2,0x2e59ce6261f4a2770d5463e4,0x1101001011012,[.raw 2 0x177dd77 33 0x13e02693f3c395f3755350a31022a012705251e2401a0221a20021d1c18019b1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9752.length) := [(0x2652e4ac7c8c9583a2f2e4e0,13,62),(0x4eb21587c929cac48edd4e2,14,49),(0x2b34eedf67f81db3b3f365c0,15,15),(0x7c1f569a8f23732d30875b8,15,29),(0x3b0e9112b25b82d912a9b67c,15,33),(0x6b8218e3b78daa22b6b7d6be,15,59),(0x1218ce9deded1b4f2227e80,15,61),(0x4d9558ff4bd8e66df8373b4,16,26),(0x368bd93bd3a3cdb80f896fe6,16,51),(0x9aaae294bd578569134f0a46,16,54),(0x98bbbc3ff3fa893e5a1b560,17,19),(0x297e8c948d9a71145c3d34e8,17,29),(0x4cce968531da854954f3ec2,17,39),(0x14a7d041ddadd9160efbd464,17,58),(0x56076c850955d4a561d9d48,18,39),(0xd0c6080cc2022f20a158faa,18,54),(0x35b3a59f238e540368ebbfbe,18,58),(0xc9bd3181f96c1030cba8fc8,19,19),(0x24641357e0ceea0caacf1b08,19,24),(0x1944609b649799052658eb24,19,54),(0x44eb5182cbae5826412ab12c,20,24),(0x2890e613c8e3e3187eb0b178,20,25),(0x430ac95e316afda6d7998bc,20,36),(0x4cfdaa9e17202504ca393852,20,61),(0x971d8cd446f15cddbcb4fd8,21,25),(0x603144f4cc16792bc8d92108,21,49),(0x51bb072b40e7858134a97d2c,22,25),(0x40390f07495f53c5447f4e88,22,49),(0x54cfdfe6e6798587250aa794,22,61),(0x1ee61233efcc45efcd855f34,24,24),(0x1b015b94e2596cc2c2c40c,24,41),(0x2bbfca00755780ee52405c74,25,29),(0x2e0c61c5162927b2656ad7c,25,40),(0x4189d921375332f96d816a2,25,55),(0x10a7cc63935220e753129f16,26,44),(0x4460db394ceded25a5a1cc1c,27,49),(0x6b06ad0a97004b4ef786cade,28,49),(0x383154b84e8c32922dc3d58c,29,30),(0x2a359476eec8fc564792a164,29,31),(0x2a73fc11c1e2e5dcc4644ee,29,38),(0x1b0d69b2c8899b957677ad4,29,40),(0x25252fcbfb11dbe1f57d0f6,29,41),(0x4a9ede996c1afd0b4467636,29,42),(0x5c70f1a5a941a183f3d908b0,29,51),(0x202b2504d81e3fab477625bc,30,32),(0x2d4cab6c9ac88378267639c,30,59),(0xcc06359b41cdd56ff16f202c,31,34),(0xe67804354fdfca33b0fa776c,31,44),(0x4eac32201a3521ef29d0cb0,32,32),(0x20eb7b12c11103e6d8b78fac,32,33),(0x6800c76537598a2054d5738,32,40),(0x3e77500498e6c39230800dc6,33,61),(0xd042823313e3c18ca33b342,34,38),(0x13fc365c47f12be091a5cb92,34,40),(0x950b85095ce7a21efa4d1dc,34,41),(0xe2dea22b5c374fbe17d1fe,34,42),(0xda6400aeab09377737a825e,35,40),(0x18a9f5aa6901f54db8a2eedc,36,41),(0x396baa81f39a41e2318d8ba,38,60),(0x1356c269292faf9920bb4eda,38,61),(0x99208d2b08dbba86c12b62,38,63),(0x1e908e4e8241a98412ae4c7a,39,49),(0xbad1bbbe2d1b58bc072f380,39,53),(0x1b22aa828040f084815247e4,39,55),(0x409b6af67a66f52e95f1234,39,56),(0xf508c8db43eaf7fda8d7c11,39,63),(0x123a930b968256ea64062a30,40,44),(0x8e0135f61a978fdf228a65c,40,45),(0x62ef5848066b93b88505691,40,60),(0xae4f031f9f79883c8e6a973,40,61),(0x17b7be124ddf56604f559394,41,55),(0x234be47481a527a032772fca,41,63),(0x3bb50d2916394f51a70ce3b,42,44),(0xf89529cae5fa50001e2009f,42,61),(0x5986b311856966d53e7bf1a7,54,62)]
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
theorem conclusion : AffineWireTree.Solves t9752 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9752

namespace W113Vega13.C00.N9753
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9753
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9753.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x7a7b7d3002cad651a663ae5e0,0x111001020011,[.raw 2 0x357dff5 36 0x13d013c013b01360231012d0223021d0511053c053705360a310a2d2824022008181911]⟩,⟨2,0x12f3ddf08b423c6e4ee6cbfca,0x1010010000211,[.raw 2 0x1df7ff5 27 0x137020a3b193a05390538053505310f300620041d041806111e17]⟩,⟨2,0x6aae72963ae331779ea49a1c4,0x2010010000111,[.raw 2 0x3df7fd5 6 0x13702013a02]⟩,⟨2,0x4bb7d899421e2429aa5b3a56,0x10010002111,[.raw 2 0x3df7fd5 6 0x13b02013a02]⟩,⟨2,0x995893b3fee8c484d50863db0,0x10010001112,[.raw 2 0x3df7f57 23 0x13b02143d05310f3005251e2402200418061308122313]⟩,⟨2,0x2bfc47f24f72f151b90c5995c,0x110101020011,[.raw 2 0x35ddff5 38 0x13d013c013b01360231012d0a240223021d0513013d013c013b01360231012d022302180511]⟩,⟨2,0x56eb78ca5aab75a6712b308ce,0x1000110121100,[.raw 2 0x1fd775f 36 0x53c053705360a310a2d2824022008181911013d013c013b01360231012d0223021d0511]⟩,⟨2,0x2d074dd21cf58d8b1d64428f0,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013202]⟩,⟨2,0x52e92dcd4d7370d025e3c1e2a,0x110101000211,[.raw 2 0x35ddff5 21 0x13202013d013c013b01360231012d022302180511]⟩,⟨2,0x230e5dd82fbef60e14ac970fc,0x110110200110,[.raw 2 0x35d7fd7 8 0x12f022204013c02]⟩,⟨2,0x2cba27617a4c814d0efc41932,0x110112000110,[.raw 2 0x35d7fd7 6 0x12f02013c02]⟩,⟨2,0x1a2430ca31d9301e4562fab9c,0x1011011000012,[.raw 2 0x1d75ff7 6 0x12b02013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9753.length) := [(0x315b8c7a3ed47cf928422385c,13,34),(0x805f7e402fc48764d5f324c,14,34),(0xd9e22abe91f1490740d744b38,14,36),(0x12ce48421a5555fee08df2614,14,49),(0x1824772779803013b1228b628,14,57),(0x32ee0fb0719757f821c5a4fee,15,53),(0x11bb5be8b014ee3111c438c86a,16,49),(0x709dd77d317a9a41e7c315d06,16,53),(0xcd7bd1ff3d47035637039e2a4,16,54),(0x77b9f7a590632ac5a46f01fa6,16,55),(0x66a0fba11962721c451d9130,16,61),(0x3b9618608ea642bbfe9c7fe54,17,24),(0x983c278e5f1ee48b565d685c,18,25),(0x3ff7cd873defa1c73b949a0cc,18,58),(0x3fddfc8cdbd2c1e4062378bac,19,19),(0x46b2f52545b05088c45a3c508,19,29),(0x9bc1b9e23fd244108eb167b2e,20,48),(0x28030d9c3314dc091e85052bc,20,49),(0x4426c07a99cd0b8c717fa6726,21,44),(0x6e99ac1859329e50e46b340c0,22,35),(0xce85af2eee5f9268705cc7f4a,22,44),(0x2319085e3ac4d2dfec6d4c46a,22,55),(0x7e082a8844eae870b5f8fe4c8,24,24),(0x1476eab0f45413b3f7be763ca,24,39),(0x4a0f02239d047a0b5d24d4392,24,48),(0xa0ca1873d112ea7837693b388,24,53),(0x41654639a2c2573f16c802bc4,25,48),(0xc1bfe3f3f19e2749d92d65aac,25,53),(0x821f34a607d410673e95aa53e,25,56),(0xe8da6d95aacdc928cbda4a88,26,35),(0x14da8f5ab23bc45cf0dbe3fb98,26,49),(0x9c11af5991c509e5e40fdc29e,26,55),(0x16fc862d14f043f32797b4d54,27,32),(0x293b41ffdc2a4c8a35d881448,27,36),(0x92302f06b63ce8cc50cf8a8e8,28,44),(0x1e5c66241fb4a502b30dc8578,28,60),(0xa17d4f9072539855fd1363f9c,29,29),(0x53ac4a36304a3465b7a069c98,29,32),(0x1081db73456217fc7746f8af8,29,39),(0x810f655772026f14281b9406,29,41),(0x649a08e4efb827f7cc580686,29,42),(0x1f6d59d8ec01f015782333b488,29,55),(0x1c7bd40ccc2cf330ad7a7d1b4,29,57),(0x3eef9c40df5f60b60edb2e2fc,31,32),(0xaac2f539202610436c5525290,31,44),(0x8ab743be181d5ad413488083c,32,33),(0x50eedc654d034ac61f97a488,32,39),(0x934aa6de5e57c6da9bc9fbe30,32,48),(0x17d37e24976742b1fb919a00c,32,51),(0xe1f6f80462b986540eb835596,32,59),(0xf61867f98792c18ea19f502b4,33,34),(0x1474328407c39ecf09b784b708,33,35),(0x4029186d443452006c6a5a650,33,36),(0xbd46a6ba3c1cbb6f69f922e06,33,44),(0x1daf7a789a44ae342ff7c1645e,33,49),(0x253084d91fc249b9afb066f3c,33,55),(0x2e6b2cb85a30eef8f3d4df494,33,59),(0x1221852245fdd39bb8b289f3c,34,38),(0x15bdc4023fcaee729af41895e,34,40),(0x3068bb4d2c8a6222d9381be10,34,42),(0x6cc8f7c4c857ba7e2b5e20682,35,41),(0x5432d64a64faf0268e5149360,36,38),(0x4effd94a0581f2b35e094e3de,36,40),(0x6efcac9aa19db97abbbad60d2,36,42),(0x681e582fe93df0534f3a96ed,38,48),(0x20be92257fe34b196a3ef7b55,38,49),(0x39f9d99abb35850bc2c0433,39,39),(0x154e55a5afd576890fa7f47c3,39,48),(0x1ef98b69043a9cfb026d4efd6,39,49),(0x351fc0dd294e88a197a745be,39,57),(0x28e6b42a2bf50ff30a670fe05,39,60),(0x17e2cf9bf834a7b48d38e0f47,39,61),(0x1a00aed93b1b180ba3d3f7ab,40,60),(0x51f2e0327f995caf3859b023,41,54),(0x3c42681d0bb956754b8b7de4,41,55),(0x21fe0b87a0ef45ea21cbb3154,41,60),(0xa37d2419321d082cbae6c02f,42,44),(0x44c0b37feaa438602fef9bdcd,42,49),(0x5b3373b8f40ac22369bc3e15,42,57),(0x35bfaa175086471b883e2f9cb9,44,46)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 123
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9753 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9753

namespace W113Vega13.C00.N9754
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9754
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9754.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x32bfd5f434b8828dab0d60,0x1010010000211,[.raw 2 0x1df7ff5 21 0x13702053105300220021d0218021202110a030a11]⟩,⟨2,0x1abc0212fd0df70c23d4c5c,0x2010010000111,[.raw 2 0x3df7fd5 6 0x13702013a02]⟩,⟨2,0x5831d4ce0fd75c1d9c4428,0x210010001111,[.raw 2 0x3df7f55 10 0x1330131012c06013b02]⟩,⟨2,0xb7c7ce0aa704c5292522d4,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,0x98edac21cd552f4bbd06a4,0x1021010001011,[.raw 2 0x1f77f75 40 0x12c0209b03b01c83902f7380adf3701c83501c83104d830072a26290af82001a01d01e61815a519]⟩,⟨2,0x5ce9dad2f8ea62ace236f0,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0xdc97e7768890a994ff3d5c,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013202]⟩,⟨2,0x28169224963ed1f64d2708,0x110121000001,[.raw 2 0x35ddffd 25 0x13b013901350605360531052c0220021a021904180a010f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9754.length) := [(0x4ddf86954dbd26c7d5d260,13,54),(0x60fd064a014cf1846fad8e,14,49),(0x1050a10ec08c19b0bd15114,15,54),(0x36efd7cf2b9be4a44a1a8c,15,55),(0x587fd09a86fc64fe3108b28,17,36),(0x4e19a89f4bed2883af3d6,17,49),(0x1ae5be6b78f4653c3a9f38,18,25),(0x94f19f3ea4739c2e1132c0,18,36),(0x3d6d1ff90e16f14e7251a64,18,44),(0x47927d59eb8ecee75623b30,18,59),(0x249210ecaced7ed5343d64,20,29),(0x2abd6b1701750b3a325519c,20,55),(0x5b34d3fe4ca6d5e5262be8,21,29),(0x42850f2a3a0dcee25af02b8,21,34),(0x1908850624572399c5fbd88,21,36),(0x1ebf12dae0628b2cb524c90,21,44),(0x834a25bc7c7b792192df00,21,49),(0x1448951871433ef9cefee0,22,24),(0xe0445c0e2390f33279d790,22,34),(0x4a80ef8a0e634f0c64131a2,22,49),(0x143a6615872226d61e869b4,23,44),(0xd21dffd1c58ed8fda7fc50,24,29),(0x14dc2bbb01d56a1fd949f68,24,32),(0x272e414b1de67b47a50b5e,24,39),(0xb5919cb7893ad0e0ca0b7,24,42),(0x54b009714d427abf9a24ca,24,48),(0xfed01d07ba44ac3d07dfe1,24,50),(0x171c8159255af41c8b128ca,24,52),(0x70a7eb1649e8aaf2dfe208,24,54),(0x4292dcdae633539782b626,24,56),(0xe449ba8957d431edcfd0b0,25,25),(0xc82a936a3b9c6606a870c0,25,32),(0x141fe4c74ca3dee1ed811e,25,33),(0x13ee53ae186fab54e55221c,25,54),(0x4b565502998c280493fdc8,26,32),(0x3fc8622aab20e3b8b8bfcd8,26,34),(0x362f976ca139f27683a4ab6,26,44),(0x99c337f3b7c31f7333e0a,26,55),(0x7f1e892876b2d9455a914,27,29),(0x2af73a50ba28af33d95f540,28,34),(0x188d24cecb030f361e54a4,28,44),(0x1592e6fa4431d914eef6aaa,28,49),(0xd787632e686d46d93473bc,29,29),(0x14fe4124308d56e02b5344c,29,32),(0x2c7bd3566a3aa4d0d44a54,29,33),(0x15da07b690e872febb66b3,29,42),(0x110d72fb6246aba039270b4,29,48),(0x1dd790727f49491befe7d4b,29,50),(0xc49c624db5f038717ec37a,29,52),(0x45d6c1c62eab1d3a80e28dc,29,55),(0x5683ff177d4744e76023f4,31,44),(0x17ff14c4049ae5d887ef0c2,31,49),(0x25e18c1981fe57442760d48,31,59),(0x55cd8962b08a2cdb11a8a8,32,32),(0x5d250ab17b6db7a7ea5b42,32,33),(0x1bb96e891c5a27ac2d6667c,32,45),(0x8dc2f2a7cc546811fd928,32,57),(0x1377f059e6b93ea3ed191be,33,34),(0x3cd515420bbfad089dd403a,33,36),(0x1b1583662fbf0e446adf1e,33,44),(0x4ee4dcdf363787a6176a566,33,49),(0x5880aaeb7cbd1f272e4f38,33,54),(0x124d3ec3ac291755103b2,33,55),(0x33ebdfb8a6c110c64ddc0c,34,40),(0x4aa16d565a0fe75791721c,34,53),(0x3f463bf5635cf4ef080420,35,40),(0x89824e1c60672631aa419c,36,40),(0x69c21887f88e49d11fcf0c,36,42),(0xfde87608988276f795a08,38,48),(0x9c692e5ced97b82cea4bb,38,49),(0x2214d20ea367911b483b71,39,49),(0x4df801c312bde683e633dc,39,59),(0x5172483530c6d882446d24,40,44),(0x49247a0cde52c6f53b4a7a,40,57),(0x1c6a5dcea15b12cc72d844,41,53),(0x97b38e589625ea11ecb96,42,44),(0x4f0eba8fd18a51491a3422,42,49),(0x134eae67be6de9fe8a0bec,42,55),(0x8538959e9e0381352636e,42,57),(0x6326aafe88c9dc1a21cdefe,44,56),(0x4b3c99df53f924d291fd3be,48,59),(0xaeb93acb2acbf9b48bca0,54,54),(0x241669ab427a32cd3dcd5f2,55,55),(0xbb7afdb6f80ccb6b731a97e,56,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t9754 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9754

namespace W113Vega13.C00.N9755
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9755
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9755.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x2c77c4e542b24c43f57cd8,0x1010010000211,[.raw 2 0x1df7ff5 21 0x13702053105300220021d0218021202110a030a11]⟩,⟨2,0x147622e11737fc81e016f8,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,0x7d868995238a06d3dde3c,0x1021011000011,[.raw 2 0x1f75ff5 25 0x12b020f380a370f360a350a33053114220e200a1d06182d15]⟩,⟨2,0xde8b4b9cdc6084e54e918,0x110020001101,[.raw 2 0x35fff5d 27 0x1350228380536283102271e240e21161d281922180c1302115f17]⟩,⟨2,0xf52fc897cc195e93debcc,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0xad03db6f2e6fc79255f34,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013202]⟩,⟨2,0x2e16b588ecbb3525a19fc,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9755.length) := [(0x15bb69f60f23bb9d8ea50,3,25),(0x4ceb5059d7c82ebedff3f8,3,32),(0x7985f8c5e2734318d4ac,3,38),(0x2ef7d32ae44241303d060,13,18),(0x78fc5a189943dd5b2ff14,13,54),(0x20da85f7bd10849f085790,14,36),(0x11227146ce36baba43bec0,16,49),(0x5c64c5aeadc1be48a327c,16,55),(0xeb8d833bb9c87d6422a78,17,19),(0x1fa64250ea7f58b3f4e7b8,17,24),(0x1affa9b1c322d33832c5a0,17,29),(0x64784bead341bb06e3a6b8,17,36),(0x44c8c9f818a53307e2e24,17,39),(0x530592086ba76d60f8e8b8,17,49),(0x1b8bc8c4d8a0021e769b48,18,18),(0x60912a3bedfa258c88328,18,49),(0x56b244517e5d84ef28c3c,19,43),(0x55febb1420265720f08ae8,19,55),(0x1ddea63cb3ac39ba7d158,20,29),(0x1e59108f28009f40840c0,21,24),(0x1393e5e71e15a8b224e368,21,29),(0x83aef21de8f3cef164d18,21,36),(0x96eab4f817a49c1a68988,21,48),(0x6d2a275680e4edf230308,21,54),(0x1d73178e535e5dbaabe1e0,21,56),(0x16724c1cf4c2651a274d18,22,48),(0x1ef37471697d9569bba5e8,22,49),(0x42341bd023c8b182c2c90,22,54),(0x19868c21ccbf1fa376e5e8,23,29),(0x5d584c9af2ce1099f9d14,23,44),(0x49e908dd3a8ac7b8c1be80,23,56),(0x10524e843e6cb41016c55c,24,29),(0x22999ed35cf85dce0c94a0,24,32),(0x3d72308b1db96342249c,24,38),(0x255fb4abd2a8e2c703648,24,39),(0x35bacab5f95928cbb36f70,24,55),(0x1cbf459685753a726e3b88,25,25),(0x454f4b922fe60d0472788,25,30),(0x197ee01bf6910835ba0e38,25,32),(0x39e7ab8e524abf9e7dcc0,25,33),(0x38ff097e1fb8a77f26ba74,25,44),(0x3c93068723517baed111bc,26,44),(0x3309399efcde8217abac28,26,54),(0x1a513eacc25c0881553d8c,27,29),(0x2095d3ff42de9a68b36fe8,27,55),(0x14d452085071137923bd24,28,29),(0x5c40d732a51cac930e0ab2,28,49),(0x30eea19021f3dbd9a48e4c,28,54),(0x49b446214f033324e79d20,28,56),(0x2ae023adb14ff5922b0a24,29,32),(0x1c3f946e1f833f597956b4,29,33),(0x22818fe1381abb2a3cb52,29,42),(0x81dbe8f8c5645e24b0a18,30,32),(0x151ce9df6757af72c47e2c,30,54),(0x25b0f1f028b2ebb3c94ff4,31,55),(0x26296e8fea04fb416f001c,31,56),(0xa1048399bfdb48c8118b8,32,32),(0x3c432dd64511abdd3390b0,32,45),(0x4b2ade91d2e0850b37364,32,48),(0x1389b20fc7d6b5c5c1ce6,32,49),(0x15d3328ebcb9d4f3cb1644,32,51),(0xa4e34e523bba8ac88c04c,32,54),(0x1dc646f72d796e13069524,32,56),(0xc82dd9c208f65fe120a8,33,33),(0x25d561805cf4c8df8da118,33,36),(0x70a408cdfc84426eff1492,33,49),(0x1bed3b91598de0705e6b3c,33,54),(0x301667a846d873d00657fc,33,56),(0x57fdc954408ec0b952f8c,36,38),(0xb5447f109503cf9fc5684,36,42),(0x7e17500664319815b54d0,38,48),(0xa5089f7a8ab318b348a95,39,49),(0x5b88a4ba5dad2b8e47632,40,44),(0x38870466413cb34452ac2,40,49),(0x33886abdc3cc43cfa564a,40,54),(0x3d25cdca3aac8dda59b60,41,48),(0x422c09b3851aeb96e9848,41,53),(0x1b3b412659500df33b3ae,42,44),(0x6f94da31a2432ef4592e,42,48),(0x2caa4556e19cbd151a581,42,49),(0x85e8470b3e5521e5ddd0,42,53),(0x2b6145fd93f3b2b6c9fc6e,48,56),(0x51dd4018590cb10a32d7ca,51,55),(0xb3ff64b4e327fb5cbf52e,53,53),(0x574eb761ee08d1805456f2,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t9755 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9755

namespace W113Vega13.C00.N9758
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9758
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9758.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,45428,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,0x50bf8,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13402013702]⟩,⟨2,0x4c4db,0x110101002110,[.raw 2 0x35ddfd7 6 0x13902012d02]⟩,⟨2,0x3e56c,0x1011021000011,[.raw 2 0x1d7dff5 27 0x12b020a3705360a3505330f31052d1e240a22021d021906181417]⟩,⟨2,55948,0x100120111100,[.raw 2 0x37df55f 27 0xa3705360a3505330f31052d1e240a22021d021906181417012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9758.length) := [(10633,0,0),(21325,0,1),(21498,0,2),(20830,0,3),(21622,0,4),(20794,0,5),(20852,0,6),(21700,0,7),(21479,0,8),(21510,0,9),(20854,0,10),(21379,0,11),(21448,0,12),(10630,1,1),(21078,1,2),(21628,1,3),(21033,1,4),(21645,1,5),(21664,1,6),(20826,1,7),(21070,1,8),(21091,1,9),(21665,1,10),(21140,1,11),(21120,1,12),(10558,2,2),(21428,2,3),(20967,2,4),(21888,2,5),(21881,2,6),(20766,2,7),(20908,2,8),(20913,2,9),(21925,2,10),(20681,2,11),(21039,2,12),(10953,3,3),(21199,3,4),(21115,3,5),(21100,3,6),(20904,3,7),(21413,3,8),(21426,3,9),(21231,3,10),(21827,3,11),(21429,3,12),(0x54edd,3,29),(10546,4,4),(21787,4,5),(21830,4,6),(21065,4,7),(20881,4,8),(20982,4,9),(21694,4,10),(20701,4,11),(21085,4,12),(0xac5ec9,4,34),(0x7f8fd,4,53),(10120,5,5),(20235,5,6),(21758,5,7),(21854,5,8),(21826,5,9),(20434,5,10),(22100,5,11),(21693,5,12),(10107,6,6),(21761,6,7),(21869,6,8),(21817,6,9),(20417,6,10),(22090,6,11),(21683,6,12),(0xfc8d0,6,29),(10759,7,7),(21021,7,8),(20976,7,9),(21485,7,10),(20753,7,11),(20955,7,12),(10485,8,8),(20973,8,9),(21762,8,10),(20893,8,11),(21050,8,12),(10472,9,9),(21721,9,10),(20882,9,11),(21005,9,12),(10346,10,10),(21885,10,11),(21671,10,12),(0x2e267c,10,36),(10526,11,11),(20973,11,12),(10539,12,12),(0x801c8,12,25),(0x8f9d4f,12,36),(0x502541,12,48),(0x2b71a4,12,53),(0x4daabd,12,54),(0x183e44,12,56),(0x5b1a3,14,36),(37746,15,53),(0x261a9,18,29),(15974,21,29),(0x33650,21,44),(0x5059d,22,49),(0x33977,23,34),(0x26d9a,23,44),(0x34101,24,34),(14065,24,52),(0x713a3,24,53),(65113,24,54),(0x43039,24,56),(0x46fb7,25,29),(29380,25,32),(5634,25,39),(0x6f903,25,44),(0xaa3d3,25,49),(0x2235a,25,57),(62712,29,31),(0x38e3f,29,32),(0x1b41c,29,33),(37664,29,46),(0x602ba,29,48),(0x6f7c7,29,53),(0x3e188,29,57),(93916,31,44),(0x255089,32,36),(0xbccae,32,44),(0x61979,32,48),(0x112704,32,49),(0x47388,32,53),(0x3e221,32,56),(0x8a1c9,33,34),(0xb672e,33,36),(0x38f4b,33,44),(0x69111,33,49),(0xbf351,34,45),(0x310fdb,34,48),(0x159f1b,34,51),(0x252de1,34,53),(0x403f8,34,55),(0x15929f,34,56),(0x188416,35,49),(0x190ba,36,38),(11988,36,40),(74552,36,42),(0x286fc3,36,52),(0x666cd,36,53),(0xd345d,36,57),(18189,38,54),(13350,39,48),(169,39,54),(98032,43,44),(0x717a5,44,46),(0x1028a3,44,50),(0x1121ec,44,53),(0x7b4a1,44,56),(0x9a24b,45,53),(0x7c6c8,48,57),(0x166d21,49,50),(0x106d2f,49,52),(0x5f448,49,54),(0x1a8c9d,49,56),(0x122b8e,49,57),(0x1f6ba,52,53),(0x12bb35,52,56),(0x3a52c,53,53),(0xf0104,54,57),(23727,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(46210,![0,1,2,0,4,1,-1,-2,-2,-2,4,-4,-1]),(88331,![1,1,-1,0,-4,3,3,-2,0,0,0,-3,-1]),(1434,![6,7,40,-8,13,-9,-9,-27,-4,-4,21,-29,7]),(642,![17,-15,-25,8,-21,40,40,-19,-22,-22,32,-29,-17]),(808,![19,-19,-3,-40,8,-2,-2,31,-2,-2,-8,-23,-5])]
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
theorem conclusion : AffineWireTree.Solves t9758 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9758

namespace W113Vega13.C00.N9759
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9759
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9759.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x19729ea8,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13402013702]⟩,⟨2,0xe589b3e,0x110101001112,[.raw 2 0x35ddf57 8 0x132020304013902]⟩,⟨2,0xbd88681,0x1011021000011,[.raw 2 0x1d7dff5 29 0x12b0205390f37053605350f331e310a2d052c28240a22021d08181e19]⟩,⟨2,0x3331c6d,0x1011020001011,[.raw 2 0x1d7ff75 29 0x12c021e390f370f330a3223310f2f1e24042004190618021704112819]⟩,⟨2,0x4c3ed2d,0x1001020110001,[.raw 2 0x1f7f5fd 26 0x1390237376e31372c03276e241e211e1f081e1e18080d01cd15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9759.length) := [(0x34e26,0,0),(0x69cb2,0,1),(0x69e15,0,2),(0x69d55,0,3),(0x69bf8,0,4),(0x69bef,0,5),(0x69b5d,0,6),(0x69bd4,0,7),(0x69d85,0,8),(0x69d97,0,9),(0x69cb2,0,10),(0x69d8c,0,11),(0x69c30,0,12),(0x34e50,1,1),(0x698df,1,2),(0x69ac7,1,3),(0x69c0e,1,4),(0x69e15,1,5),(0x69ea7,1,6),(0x69eee,1,7),(0x69c34,1,8),(0x69c00,1,9),(0x69aa0,1,10),(0x69cd2,1,11),(0x69d26,1,12),(0x34f14,2,2),(0x69b76,2,3),(0x69c34,2,4),(0x69725,2,5),(0x69f54,2,6),(0x69d05,2,7),(0x69d42,2,8),(0x69d2a,2,9),(0x69ae4,2,10),(0x69f8d,2,11),(0x6a317,2,12),(0x7b2eb3f,2,44),(0x34dc6,3,3),(0x69d76,3,4),(0x69b35,3,5),(0x69ef6,3,6),(0x69d6d,3,7),(0x69bb4,3,8),(0x69b74,3,9),(0x69c10,3,10),(0x69cf9,3,11),(0x69f8f,3,12),(0x34c59,4,4),(0x69b73,4,5),(0x69a6e,4,6),(0x69e07,4,7),(0x69fa3,4,8),(0x69fbf,4,9),(0x6997a,4,10),(0x6a176,4,11),(0x69bbd,4,12),(0xbc718256,4,34),(0x35058,5,5),(0x69d70,5,6),(0x69f9e,5,7),(0x69bfd,5,8),(0x69c17,5,9),(0x69a9c,5,10),(0x69c33,5,11),(0x69a46,5,12),(0x34c00,6,6),(0x69b0b,6,7),(0x69f06,6,8),(0x69f10,6,9),(0x69d3f,6,10),(0x69d63,6,11),(0x6980b,6,12),(0x34dab,7,7),(0x69b80,7,8),(0x69b8e,7,9),(0x69f25,7,10),(0x69964,7,11),(0x698fc,7,12),(0x34d22,8,8),(0x69a49,8,9),(0x69e7d,8,10),(0x699a5,8,11),(0x69ee6,8,12),(0x34d2f,9,9),(0x69e63,9,10),(0x699af,9,11),(0x69eee,9,12),(0x34c87,10,10),(0x6a134,10,11),(0x69e99,10,12),(0x2513303d1,10,36),(0x34bf4,11,11),(0x69d56,11,12),(0x34d2b,12,12),(0x394b02dc,12,33),(0x1459f46ab,12,48),(0x1d97c6c0b,12,54),(0x158d6d5f0,12,56),(0xf3bff1,13,29),(0x113392,14,29),(0x47357f8c,15,36),(0x53c5f4c,15,49),(0x755f1548,17,36),(0x27d1348a,19,55),(0x10418dd1,20,36),(0x4cd7f75,20,48),(0x527c58,20,49),(0x840ef05,20,53),(0x11942cc8,21,36),(0x129b6633,21,44),(0x1d654bea,21,49),(0x2670427,22,29),(0x22298a33,22,49),(0x2c8cc916,23,44),(0x10a8dc56,24,36),(0x2d953bc,24,48),(0x1dfdb08,24,50),(0xf0cb9ff,24,53),(0x20fa3c6e,24,54),(0x5523b71,24,56),(0x13461cae,25,29),(0xa0712a45,25,34),(0x78faf6,25,39),(0x2837e4d,25,43),(0xdc55661,25,57),(0x573ae03,26,29),(0x1f46d1ff,26,49),(0xc13c1b7,27,44),(0x183d22d1,27,49),(0x5463e73,29,33),(0x226a9001,29,46),(0xadd6823,29,48),(0x4990928,29,52),(0x1401da67,29,53),(0x4ff9254,29,54),(0x179deb03,32,34),(0x151a0e5f,32,44),(0xc89f5bc,32,48),(0x1d1eb229,32,49),(0xf0330f1,32,50),(0xea86edb,32,53),(0x46c7c051,32,56),(0x183056bc,33,34),(0x22120229,33,36),(0xe04358,33,44),(0xea6e455,33,49),(0x590b41f6,34,35),(0x2eec976c,34,51),(0xba931340,34,53),(0x6eab23,35,57),(0x1424481,36,38),(0x1bc13,36,40),(0x3980aa5,36,42),(0x7432d550,36,50),(0xaf434854,36,52),(0x679735e6,36,53),(0x76ebc9,39,53),(0x72ccfc,39,54),(0x10a209b4,43,48),(0x481f824e,44,50),(0x2d773d0a,44,51),(0x4353708f,44,53),(0x1b15c421,44,56),(0x902844d,44,57),(0x19fc429,48,57),(0x14da3346,49,51),(0x244624d7,49,54),(0x55d6fbd7,49,56),(0x27bf6bf7,52,54),(0x61de6c26,52,56),(0x37a01706,53,54),(0x1f04f422,55,55),(0x5306b474,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x118fa4,![4,8,14,0,34,8,7,-20,-23,-23,32,-40,-1]),(0xad64a,![1,-36,-24,30,26,-7,-22,10,-22,-22,24,40,-16]),(91932,![8,-19,39,7,4,-40,-1,-18,7,7,7,12,29]),(0x3a5953,![10,-18,-28,-22,11,-8,40,18,-16,-16,-13,0,40])]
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
theorem conclusion : AffineWireTree.Solves t9759 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9759

namespace W113Vega13.C00.N9760
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9760
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9760.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x5d7ee,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13402013702]⟩,⟨2,0x5ebfb,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,0x1f5c8,0x1011021000011,[.raw 2 0x1d7dff5 29 0x12b02053814370a360f350f332d310530192d46241422061d0e183219]⟩,⟨2,61571,0x100120111100,[.raw 2 0x37df55f 29 0x53814370a360f350f332d310530192d46241422061d0e183219012b02]⟩,⟨2,38925,0x110020001101,[.raw 2 0x35fff5d 17 0x135020538052f021d0419021802140a0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9760.length) := [(4923,0,0),(8340,0,1),(9511,0,2),(9312,0,3),(8672,0,4),(8837,0,5),(8413,0,6),(9233,0,7),(9094,0,8),(9108,0,9),(8991,0,10),(9553,0,11),(8266,0,12),(0x4236c,0,49),(4655,1,1),(8285,1,2),(8778,1,3),(9884,1,4),(9551,1,5),(9887,1,6),(9077,1,7),(8622,1,8),(8660,1,9),(9677,1,10),(8241,1,11),(9812,1,12),(4056,2,2),(9162,2,3),(8184,2,4),(10020,2,5),(9712,2,6),(9365,2,7),(8862,2,8),(8854,2,9),(9430,2,10),(8592,2,11),(8039,2,12),(0x1d72d1,2,34),(0x231c0b,2,36),(0x969455,2,49),(4383,3,3),(9517,3,4),(9045,3,5),(9100,3,6),(9025,3,7),(8810,3,8),(8828,3,9),(9639,3,10),(8837,3,11),(9121,3,12),(3656,4,4),(9830,4,5),(9961,4,6),(8948,4,7),(9743,4,8),(9741,4,9),(7975,4,10),(9041,4,11),(8327,4,12),(0x47106c,4,34),(0xde7a1,4,49),(4060,5,5),(8223,5,6),(8996,5,7),(9310,5,8),(9268,5,9),(8783,5,10),(9786,5,11),(9860,5,12),(4243,6,6),(8944,6,7),(9310,6,8),(9320,6,9),(8638,6,10),(9653,6,11),(10137,6,12),(4503,7,7),(9127,7,8),(9110,7,9),(9028,7,10),(9082,7,11),(9084,7,12),(4318,8,8),(8590,8,9),(9828,8,10),(8564,8,11),(9278,8,12),(4279,9,9),(9801,9,10),(8527,9,11),(9257,9,12),(3871,10,10),(9952,10,11),(8665,10,12),(4100,11,11),(8613,11,12),(0xc5c6a,11,44),(0xc13f7,11,49),(4600,12,12),(0x9f829b,12,36),(0x4da803,12,48),(0x6a3a7,12,53),(58176,13,44),(72269,14,36),(0x41919,15,49),(17831,17,29),(95025,17,36),(0x27189,18,29),(0x3cd67,18,44),(65804,19,24),(88435,19,49),(0x1b5cf,20,48),(16461,20,54),(0x45a2a,21,34),(0x538d1,21,36),(78293,22,34),(0x46c86,22,44),(0x8b6e9,22,49),(0xf4ff1,24,34),(11034,24,48),(0x2c918,24,50),(0x24071,24,53),(0x3d61a,24,54),(0x9e1fe,24,56),(0x4ffe8,25,29),(47662,25,32),(0xe338f,25,35),(0xaf756,25,44),(0xc3ca0,25,56),(0x1f546,27,34),(38177,27,49),(28731,28,44),(0x26bf8,28,49),(0x2c621,29,30),(0x225fc,29,32),(5730,29,42),(0x6674d,29,46),(80896,29,48),(0x8f1b9,29,51),(0x2ed78,29,53),(0xfcdfc,29,56),(0x41752,32,34),(0x31cf5a,32,36),(0xb3bf0,32,44),(0x1d61e,32,48),(43646,32,52),(0x15ad71,33,34),(0x71c1c,33,44),(0x6042c,33,49),(0x2e0797,34,48),(0xb66b8,34,52),(0x3f4322,34,53),(0x3b7858,35,35),(70604,36,38),(53016,36,42),(0x13c55b,36,50),(0x34765d,36,52),(7552,40,44),(0x1a3cbf,44,45),(0x200403,44,46),(0x14fe15,44,56),(0x379573,48,56),(0x1c1ef,49,51),(49240,50,52),(0x1b8ec,52,52),(0xac556,52,54),(0x325a5c,53,56),(4823,54,54),(0x153283,54,56),(0x5367a1,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(681,![2,9,7,9,40,2,2,-6,-20,-20,18,-30,-11]),(0x37a25,![1,-1,-4,-1,0,1,1,4,-1,-1,-2,-1,-3]),(63,![23,5,10,-10,-40,25,29,-22,1,1,2,-39,-15]),(129,![40,-36,26,2,-5,-12,-28,3,-5,-5,11,11,-28]),(348,![8,-26,-14,-14,27,14,14,3,-24,-24,40,-28,2]),(20399,![2,-1,4,-2,-4,0,0,-2,2,2,2,-3,-1]),(756,![9,-3,40,-7,38,-33,-33,-5,-4,-4,9,14,22])]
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
theorem conclusion : AffineWireTree.Solves t9760 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9760

namespace W113Vega13.C00.N9764
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9764
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9764.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x241c759c29fbb9f54b08d0,0x120101010001,[.raw 2 0x37dddfd 23 0x13902053405310a2c142302200218041402110a011413]⟩,⟨2,0x15506cdfb25e5d1f6f8968,0x110101010002,[.raw 2 0x35dddff 21 0x139020a370a30052c02190212041102100a0c0f11]⟩,⟨2,0x2a46c5a694f27b163328b8,0x10010001112,[.raw 2 0x3df7f57 23 0x137020a390536142202190218041304120411040e1913]⟩,⟨2,0xc901e0c004a2612b7e938,0x110120001110,[.raw 2 0x35dff57 23 0x13802030405390536052d0a23041902180211020e0f11]⟩,⟨2,0xb0c9c4dd4c21fcb2a186c,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013202]⟩,⟨2,0xc122f351a1475622d363c,0x1001010101112,[.raw 2 0x1f77757 21 0xa370a30052c02190212041102100a0c0f11013902]⟩,⟨2,0xe1a55f4fb129e0da8b5fc,0x1011020001011,[.raw 2 0x1d7ff75 29 0x12c020539413823364133503101280a220e2028191218061218116919]⟩,⟨2,0x7e0cac25ae2e9d844bb80,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0xe0e003d0fcc650f4fa48,0x1011011000012,[.raw 2 0x1d75ff7 6 0x12b02013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9764.length) := [(0x68d63ac1232a859dc96408,1,14),(0xa61c441472c36f0d42b8,1,42),(0x385cfd2ed8e522b902992c,1,52),(0x4cbea1bee742e462fe38,3,38),(0x30107ee6aa749e4da388c8,12,19),(0xa7e92c8afacf60d86145d0,12,31),(0x2fcc1a07b95b9a92088720,12,33),(0x462589e26ed509ed320b0,12,39),(0x3c151f2ff64110d399848,12,42),(0x18606aa461ea3223ee1f50,13,18),(0x748455cf347e28808101e,13,48),(0xbc17150d9bd69ae5ea40,15,49),(0xb16a0b36211925b126688,15,51),(0x190778e718e7e5d972ec10,15,56),(0xa7ad1e6462249e5c01d70,17,20),(0xb322ef26949bb7b9fe960,17,24),(0x3b925f7cc62cdc6651088,17,25),(0x15015fa7dfb09c85386a60,17,29),(0x2aa6fc39a7d631e7ffd478,17,44),(0x317cbf593e282394231524,17,56),(0x7ef7b141bc7ee96f13f8,18,24),(0xf863cf9775d3104e65ac0,18,32),(0x708f8fc53ae2dfb714ed80,18,35),(0x2a5260bd01c9a349aea4,18,44),(0x425174985d6041f7fff93c,18,57),(0x9eb4827ef9c01e74fdb28,19,24),(0x9f6ca74f3aabc9944c490,19,25),(0x1b12c3847cf2e5c996a4d0,19,29),(0xac6433a5c53a240f28b28,19,34),(0xcb34b229f3aaacd135c84,19,52),(0x32c26f7e5024d92d1088cc,19,56),(0x2d78c5b92d14011da3832c,19,57),(0x1f4ef9169755a920ea50,20,39),(0xacc0306894266b5420168,23,24),(0x35fc0f20ae4c018a4a0708,23,35),(0x2a66558909800d41c6858,24,29),(0x352e397eca50ed5ad74190,24,31),(0x1efbb061fe1ca8030df00,24,39),(0x9675a6dbed3739cf215e0,25,25),(0x257076fbb1f367c17a21d8,25,35),(0x234a534d6eb9b30de85da4,25,52),(0x50877d0a7666e225fd868c,25,57),(0x9ed2117f452bf345c2fd48,26,35),(0x35390136f92dd3f6d5a8d0,26,49),(0x265e8abd65168eba20f8c8,27,35),(0x2364fb396734f3eef4ec74,27,49),(0xd251de4fcf1ff8a763d4,29,42),(0x4561c4fe3485ab7805ff94,29,54),(0x651b7e859a8f4417c26ec4,29,56),(0x1e860a614629cf5b4b486c,29,57),(0x38d7d07af1d26a76433554,30,57),(0x86f0e12cd9e4f251a81c8,31,32),(0x152b4a5479460ea049be00,31,35),(0x10b6f338a5e06dd98d4800,31,44),(0x3d5434015a3753aee86c3c,31,49),(0x88dc3d354ae5d80a611c,32,39),(0x818a4ab5079b501fe15dc,32,51),(0x310ebc11f99ad8349abda8,32,53),(0x1c862a7aeba492877d29f8,32,54),(0x29856be50cada5fd62e118,32,55),(0x5f6ce722c3a85fce7e7c6c,33,49),(0x495f7b48d28eaca14a79c,33,56),(0x1bc0b0030ce4619b7abc28,35,39),(0x9da4844d855aaa1b668,35,40),(0xba985625127a2d8088654,35,42),(0x4a66a16a18eaff95bb4ca2,35,48),(0xb403ace51821be6d549ac,36,38),(0x51f5f11fd3d9ca477200,39,39),(0x5acd18fd58ef22417c274,39,54),(0x2b722155ceb2a9b500736,40,49),(0x79831ce9b0640aaeea5d0,42,44),(0x432483e1f65464c91a8f6,42,49),(0x5d310afcd4014551052ec,42,56),(0x30b17c2fbaf3b7179ee4d,44,48),(0xbf189f70709905ff9b65d0,44,53),(0x6adfed3c3e7c7a6e224e18,44,54),(0xf528ff9bdc61fa6a995f4,45,45),(0x24312735f9c2d28a4ac65f,48,52),(0x2cf65b05fc6aa92e99e0ae,49,51),(0x353a62b3fb1527e949b46e,53,55),(0x616b32fb8208734ab698f4,55,55),(0x7f84265e7859cd1c48c08,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t9764 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9764

namespace W113Vega13.C00.N9765
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9765
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9765.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x3de8a,0x10010001112,[.raw 2 0x3df7f57 21 0x13702053605350a22021d0219021304110a0c0a11]⟩,⟨2,97751,0x1000210101110,[.raw 2 0x1ff7757 21 0x139022404053605350a23061d021802110a0c0a0f]⟩,⟨2,0x41514,0x1002010101110,[.raw 2 0x1ff7757 19 0x13902053605350a23061d021802110a0c0a0f]⟩,⟨2,0x37f1e,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,0x251ad,0x1011011000012,[.raw 2 0x1d75ff7 6 0x12b02013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9765.length) := [(976,0,0),(2180,0,1),(1922,0,2),(1707,0,3),(1925,0,4),(2447,0,5),(2457,0,6),(2094,0,7),(2455,0,8),(2347,0,9),(2357,0,10),(1627,0,11),(1940,0,12),(1650,1,1),(3121,1,2),(2526,1,3),(1178,1,4),(2438,1,5),(2456,1,6),(968,1,7),(2474,1,8),(2089,1,9),(2052,1,10),(676,1,11),(0xe7ee34,1,12),(0x26342c,1,49),(1357,2,2),(1987,2,3),(977,2,4),(2721,2,5),(2722,2,6),(1091,2,7),(2730,2,8),(2325,2,9),(2248,2,10),(277,2,11),(1765,2,12),(0x36d0dc,2,34),(676,3,3),(1162,3,4),(2891,3,5),(2885,3,6),(1636,3,7),(2888,3,8),(2500,3,9),(2463,3,10),(486,3,11),(0xf0ebf,3,12),(0x830c0,3,24),(1205,4,4),(2496,4,5),(2500,4,6),(3156,4,7),(2489,4,8),(2115,4,9),(2365,4,10),(2320,4,11),(2051,4,12),(26980,4,17),(0x1790fd,4,34),(0x9cceb,4,52),(24293,4,53),(884,5,5),(1748,5,6),(1984,5,7),(1743,5,8),(2034,5,9),(1946,5,10),(2747,5,11),(2435,5,12),(876,6,6),(1955,6,7),(1734,6,8),(2043,6,9),(1961,6,10),(2756,6,11),(2405,6,12),(1713,7,7),(1974,7,8),(2230,7,9),(2342,7,10),(3462,7,11),(2309,7,12),(871,8,8),(2028,8,9),(1958,8,10),(2744,8,11),(2413,8,12),(956,9,9),(1942,9,10),(2497,9,11),(2339,9,12),(1008,10,10),(2653,10,11),(2335,10,12),(1135,11,11),(1846,11,12),(998,12,12),(0x31b96,12,16),(0x5d76f,12,18),(0x532e3,12,29),(0x7190b,12,30),(0x105ed6,12,36),(0x65c1a,12,51),(0x6f2ac,12,55),(0x2684a,13,34),(0x47d7d,13,35),(54137,14,35),(95553,16,32),(0x21283,16,49),(0x2088f,16,54),(28261,17,32),(0x236fd,17,36),(0xb4f85,17,56),(14548,18,24),(0x8bc85,18,54),(0x46d02,19,34),(0x250cf,19,49),(0x9d9c5,19,56),(0x508a1,20,49),(0x842e4,23,35),(0x2a451,24,29),(0x2b56f,24,32),(0x20205e,24,36),(0xc0b84,24,44),(0xa0678,24,49),(0x1ab36,24,50),(0x2cba7,24,55),(0xfb3b1,24,57),(15643,25,29),(0x27283,25,34),(0x2837b,25,56),(0x19ea1,26,49),(0x28340,29,29),(0xbe2fd,29,35),(0xbcde6,29,54),(0x6cb44,29,56),(0x362da,31,35),(0x25710,32,32),(58076,32,36),(0x59d7c,32,51),(0x74028,32,53),(0x88895,32,54),(0x3028d,32,55),(0x4ef87,32,56),(0x71a04,32,57),(0x22d88,33,49),(0xfbfd3,34,51),(0x12edc6,34,52),(0xae893,34,54),(0x1c047,35,40),(0x2d2c26,36,52),(0x303645,36,53),(0x18c0eb,36,54),(0xafb42,44,51),(0x34484,44,52),(0x1a8760,44,53),(0xc5d57,44,54),(0xb4e05,49,50),(21513,49,52),(0x2be027,49,55),(0xbcec7,49,56),(0x1a92d,49,57),(0x44775,50,56),(0xc4f6b,51,56),(0x118600,52,56),(0xcff52,52,57),(0x1e80f4,53,57),(0xd342c,54,56),(0x98f61,55,55),(0x33bcf,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(154,![19,7,27,40,10,-20,-20,-2,-20,-20,-18,32,17]),(1164,![3,38,37,21,-29,3,3,-40,3,-1,-6,-36,-3]),(292,![8,19,24,28,40,-26,-26,-11,-26,12,3,35,7]),(556,![10,40,29,14,33,-9,-9,-15,-9,-17,-1,-23,0])]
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
theorem conclusion : AffineWireTree.Solves t9765 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9765

namespace W113Vega13.C00.N9767
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9767
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9767.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x3abc84af6ae5084e15a690,0x10010001112,[.raw 2 0x3df7f57 21 0x13702053605350a22021d0219021304110a0c0a11]⟩,⟨2,0x5da73959eda0a3f98ac168,0x10010201100,[.raw 2 0x3df7f5f 22 0x13902012a01290128012701261421141a461301af11]⟩,⟨2,0x3f8308e8507cbca039a9a8,0x1020010101100,[.raw 2 0x1ff775f 24 0x139020c04012a01290128012701261421461d141a01af11]⟩,⟨2,0xa1f7bbe0a0ec004fc8966,0x20010101100,[.raw 2 0x3ff775f 27 0x1390205340a2b04210a1d0214041302120211040f020d1e0c2317]⟩,⟨2,0xbe7271f633f3c414164ce,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,0xdbdcc6086cdbab9654b20,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013202]⟩,⟨2,0xbfe2da6a02ee4e0727c1c,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x17d12aac7d4554c686ca0c,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0xe74e4c3689d086c8ecd80,0x1101101210011,[.raw 2 0x175ddf5 22 0x12a01290128012701261421141a461301af11013902]⟩,⟨2,0x4a4e720bd0b1fb9de0c338,0x20010001111,[.raw 2 0x3ff7f55 19 0x137020a390531041d021802130212140c050f]⟩,⟨2,0x3a909aaf15e81687814e20,0x10020101100,[.raw 2 0x3dff75f 27 0x13902053705350f31052c0a24041d02190618041304120a0c0a17]⟩,⟨2,0x9a0874e4d0896c661ff26,0x110020001101,[.raw 2 0x35fff5d 23 0x1350205390531052c0a24021d02190218021302110513]⟩,⟨2,0x100c6da04e10eb77d8c908,0x110110200110,[.raw 2 0x35d7fd7 8 0x12f022204013802]⟩,⟨2,0x1782a38d8dd310af6ce7ce,0x110112000110,[.raw 2 0x35d7fd7 6 0x12f02013802]⟩,⟨2,0xd0f4e0e64c60e9c02d53e,0x1121101110000,[.raw 2 0x175d5ff 19 0xa390531041d021802130212140c050f013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9767.length) := [(0x229d18558f204e158f6a16,3,38),(0x6b90547010dd739eb4580,12,16),(0x163ae0267cad64fb1b0bc,12,39),(0x155da00169e7b6096bd044,13,26),(0x2c2942f53dd1fbbedee14c,13,33),(0x2c52889ccd04fbf0e68860,14,16),(0x30bc8ab1afaea69b62c478,14,29),(0x103e95a94607508d28b7e4,15,16),(0x12e7202194eb91f39bdafc,15,26),(0x12d3b1965f53d55eb52984,15,33),(0x2ec25b670dd7cd1336fb4,15,44),(0x21fdcaf4cc59a2c921f74,17,38),(0x7f84f3ed01f9b4c6350,17,41),(0x80e7ee4438555bb911704,18,54),(0x913202ca07f5d0ff518d18,19,19),(0x326d98400e286f518927d0,19,24),(0x33e686af3f745ccc4fbb2c,19,25),(0x2074828cae86a6545bd7c,19,42),(0x3feba05f06633ad1eb3386,19,48),(0x4aae079066a19aa45d4e36,19,49),(0x23db5686c900a3f14a58a4,19,53),(0x113240ea36d014182ec498,20,24),(0x32316e21b0a664cca8ccf0,21,24),(0x8960d234cf2b4a40dd13b6,21,44),(0x46108027a1c77409c09128,21,49),(0x24392f32b713d233b0ffb0,22,24),(0x3c96e2cbe312bc7c6ef0fe,22,49),(0xc6d6bb3dde18412b6e740,23,29),(0x525023df822bfa3751042,23,54),(0xa7c6edec3e1fe95d959c8,23,57),(0x4d17573aa317a93eb52a28,24,26),(0xce36928d968037f4059d4,24,28),(0xd94c7f63bf2c6cc439a50,24,29),(0x4de6c470ce82ccb302d830,24,32),(0x676d1c2bf655935ac3d308,24,33),(0x8d65baec37f2a0b2ea7d4,24,38),(0x3fdd5090ac8e1f6d5006e,24,39),(0xc8baa4eff31927307e61e,24,41),(0x77febed7c0541b8dfa840,24,42),(0x210c86818cea9a7ab79ec4,25,25),(0x94788798faa7922ea180,25,39),(0xce5052bbad47be909745c,25,48),(0x467a6b2c5b4db0e8b7c60,26,26),(0xe13ce48bb6a1698013eaf4,26,49),(0x36e64a69289774a8f8f31a,26,53),(0x2c10d026a18256852dd2a4,27,29),(0x5f3dff94e82a47f5a0cb44,28,49),(0x80b857228d1e0e980bca2,28,53),(0x406b31fa11c5e6b01e3a20,29,29),(0x1152ef34dc8757b564ca64,29,31),(0x435760fd11bd8c4efd82c,29,38),(0x31c343e98fb3280559a992,29,53),(0x42d7c6157740b7a31ea33a,29,54),(0x18b43795b173d6c993c06,32,49),(0x4f3e5ba8755d263119ad0,32,54),(0x232718c98b351d577e24b0,33,33),(0x13cd3f824dd46eabf0a07f6,33,49),(0x17b4fc494909d607dddf28,33,55),(0x15ca46fe6eecbda53f3778,33,57),(0x8b5fd5cbd12e2ffcf7cac,36,39),(0x1efd7c8daba5d14480905c,36,40),(0x200a85ff33fa4e86d4ceae,36,42),(0x143f1677ea00ede9dd7a63,38,44),(0x170509aabbf70efcbf7b36,38,49),(0x1c8d3d0576768741058795,39,49),(0xddd2fb4d2ea75b557deb2,39,51),(0x23c4180a6d1addd9f7ab4,39,54),(0xc02896fcfadb3a40b7200,39,56),(0x2d36159e499fad4e85542,39,57),(0xefb4089a0c09aa99f72ab,40,56),(0x13d9bce1623ee4a97a761d,41,49),(0x1a39c319917174439bb2ad,41,53),(0xc931b9de174319de0b753,41,56),(0x23cefabf58c76d70df552,42,44),(0x20ad0435aa977c69d4f439,42,49),(0x789916b6a723ad7343d0c1,44,52),(0x5f07410d694b2cb10e4ba,48,48)]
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
theorem conclusion : AffineWireTree.Solves t9767 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9767

namespace W113Vega13.C00.N9770
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9770
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9770.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2308ea0d7455638fca6c8b846,0x111021000011,[.raw 2 0x357dff5 48 0xf3605355a3119300a2d2d2c052514231422141d061818124b190a3b0a38053705330f31052d32240a23121802102815]⟩,⟨2,0x2ca589c3b26068fcefd4d6fb8,0x111001020011,[.raw 2 0x357dff5 25 0x13a020a3b0a38053705330f31052d32240a23121802102815]⟩,⟨2,0x133940c29219f4fc361086,0x10010101102,[.raw 2 0x3df775f 27 0x1e385037323623350534012a5a235a220c200c1808117317013902]⟩,⟨2,0x1ffaff7ac0b725ed2671e68ea,0x10010001112,[.raw 2 0x3df7f57 29 0x137020f3b193605350a302822021d0418081306120e11020e040d2d19]⟩,⟨2,0x36b3cbabaef6095655281cec4,0x10010001211,[.raw 2 0x3df7f75 25 0x137020a3b0a3605340a3105301422021d041802130c111415]⟩,⟨2,0x9429dd5ccadf2f9f97fa754a,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,0x47961e5d9c962ff66d4f8114,0x1021010001011,[.raw 2 0x1f77f75 27 0x12c020a3b0a3605340a31053014220820021d0418021304111417]⟩,⟨2,0x4e606d2398aecd83f58fc2da,0x1011020001011,[.raw 2 0x1d7ff75 32 0x12c02053b2d364b3301aa310129052419220f20031d1119331810131412781b]⟩,⟨2,0x9fa67fba397d0c9e62dfb774,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013202]⟩,⟨2,0x18022415b6d7d8f751c112910,0x1000110121100,[.raw 2 0x1fd775f 25 0xa3b0a38053705330f31052d32240a23121802102815013a02]⟩,⟨2,0x66e43c2481e1a96c791c5f2c,0x110020001101,[.raw 2 0x35fff5d 25 0x13502053b053101271e2402200a1d10190c1802100a032315]⟩,⟨2,0x6688647aa96072da4a53dd1e,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x9b97799fea49d6ffe320318c,0x110110200110,[.raw 2 0x35d7fd7 8 0x12f022204013802]⟩,⟨2,0xda2242e96434b393c08fc75c,0x1110001010012,[.raw 2 0x15fddf7 29 0x13b020538143714360a350f331e300127061d0c1802140a1202112d19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9770.length) := [(0xe940af9f47e864cde6540d04,1,38),(0x23e54cda3e9386d9c967d8124,1,42),(0xfb5bf5074254b229e23d3fa2,3,38),(0x4b0fea3d35096baee02e67c02,14,49),(0x3b44885025a8f4c46f12fb732,14,55),(0x452b3a416c02456935a91c240,16,34),(0x3234227f155359a93de31de18,16,53),(0x2d5ec3ad852b345bd1cffbab6,16,59),(0x466796238158c54dc3a0b7724,17,24),(0xcbfcbe46f2cde01955e84a94,17,25),(0x76ce5115c4a482f366ab79ba,17,39),(0x33a040a61495cbe07b865e426,17,49),(0x1700f6f47e4f79922849e38f2,18,49),(0x490b133b69c90b9a6511cb55b,18,54),(0x3c0fd0ff1c12b74af7e1c9b3c,19,29),(0x76adbcb6c52ffdad6d99776c,19,49),(0xbdf085c6678338433ce6d0aa,19,52),(0x423a9f93f9e638c11c001ba70,19,59),(0x35c20e4793260f0ccfd0930ae,20,48),(0x16cadcaa250f490bdbb4582dd,20,54),(0x21f77a56ea22dc54400e8ba8,21,44),(0x475b0382e7267b807984e242,21,55),(0x99082e8ce9aa80641c45ea92,22,55),(0x1eb4a74b36c039f217acb352c,23,44),(0xe8710aaa9c49330e7f0de174,24,24),(0x9ef69b4dc845574821ef0c2,24,39),(0x42a21c0fd2366f3b75672211e,24,48),(0x2cb924d154a7a14514a297a4d,24,54),(0x1c05e4bc2463e7c7149705c8,25,29),(0x5023e7e1656cf586489f67a8e,25,48),(0x35dca93938e1370113b8accd4,25,52),(0x40316d26986e43bfbe4beba0,25,53),(0x2c5282787a7a59266ca5f1554,25,58),(0x1b93f7145d78b5a9c45a3c4b0,26,54),(0xa9942020cff9a712a9c35b12,26,59),(0x2e213a6cb68ef3b46d0357595,27,54),(0x1cf4d9e08bffd3ce6cb65af6a,28,49),(0xc719b781d36efd8314662adc,28,59),(0x5d94e5cda8eb4b959794b990,29,29),(0x1f93b5ac4e066cd03a3c8d244,29,32),(0x40b4accac6bf310e34df7fd0,29,33),(0x756566e38e4c464c134aec9c,29,39),(0x5a662e8a7a07cc8369183e748,29,50),(0x2018c0c4b8caa9dacde9eb89d,29,54),(0x15928ad895dea0755da28f724,29,56),(0x6842a10ed0cd813c501aa6948,30,35),(0x1c123a634840938eff80cd6ee,30,49),(0xbd74ccbd44815620d4e4388a8,31,34),(0xd5e09bf0f002865642b733ba,31,44),(0x32d8245c9df5ce2e9a7410718,31,54),(0x26277f1decde95976480207ac,33,34),(0x1cc062e809674a3aa0b549034,33,35),(0x5c1218c3b1bbc14ec9f8896fe,33,49),(0x7a454546625f76e5d67bb0354,33,55),(0x10a3699e0aececf2298d1ad94,34,42),(0x11f4bfa1b121c766bf38ac746,35,40),(0x54494dbf3d93f18f90f6ec3e,35,41),(0x280e31b91749d2ab8a988bcea,36,38),(0x173e96748cb4a98a9fb961902,36,42),(0x6796080cde23a7797b4f257ce,36,53),(0x8951e898bf55b6347a7a2322,38,55),(0x248a5fccbd9e9bc9ba1bd472,38,56),(0xf0660cefff29a3e9d71ea,39,39),(0x10847057a964f9f11810c5caa,39,49),(0x73edfcde010f16af6e23e61a,39,52),(0xbddc23e733f930371b073424,39,56),(0x6fcac8a629a56fd9100e9fad,40,49),(0x26f22e3ea6786c994c2958af,40,54),(0x70e7739596708382754b7718,40,56),(0x281a65b9fb77bbff4d692f70,41,56),(0x2c2f68e60e1146c7c0bf759b,41,59),(0x2a9c2c8241c0fdedf8e7ec6f,42,44),(0x70b5a1a19f63c46b5fbb7212,42,49),(0x39d164c6485a0e31d21a0de35,44,54),(0x2b3af83281a0102efe80ffc6f,48,59),(0x391e8d9bd66cbf342569acc79,52,55),(0x2f3ab51b7089890d2996aedff,53,59),(0x4ba41617583e84a0820d172f6,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 121
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9770 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9770

namespace W113Vega13.C00.N9771
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9771
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9771.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2f66f67edca6e158068c6,0x10010001112,[.raw 2 0x3df7f57 23 0x137020a3a0f360a3514220219021808130811140c1913]⟩,⟨2,0x1c44e9c482e59e9e14436,0x110201010011,[.raw 2 0x35fddf5 10 0x13a022404013b020c04]⟩,⟨2,0x1663019b6774950b93b1e,0x112001010011,[.raw 2 0x35fddf5 8 0x13a02013b020c04]⟩,⟨2,0xdf625f90f9d70d059872,0x10010101102,[.raw 2 0x3df775f 27 0x1e385037323623350534012a5a235a220c200c1808117317013902]⟩,⟨2,0xab37cca2e495781afde,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,0x61912e8a58abd82328d8,0x1002110101100,[.raw 2 0x1fd775f 8 0x13b020c04013a02]⟩,⟨2,0x8017fc76f878670cb7c2,0x1001210101100,[.raw 2 0x1f7775f 10 0x13b020c04013a022404]⟩,⟨2,0x8d277cb9d0f6a733bde0,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013202]⟩,⟨2,0xc4ce637064c3539c1afc,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x8f654c190ffa604c58a6,0x1011011000012,[.raw 2 0x1d75ff7 6 0x12b02013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9771.length) := [(0x554b38562b33dd8f53ed0,1,52),(0x2538c57c9f542ab54c4a96,4,53),(0x3789ec0c0a8cff78de1d4,12,19),(0x304e25d2f4a868b31e0c0,12,24),(0x550416a08c26964cc8b54,12,26),(0x43a8f08ef8a17b843a358,12,29),(0x1f0187ece8a102af3b24c,12,30),(0x7b376eae3c7082fca39c,12,33),(0x7ec3632574fbc2a5d054,15,18),(0x12e60121c06642f979440,15,36),(0x12b3039de0ac2163d747e,15,51),(0x1d2f14dca8b4604fcfa86,16,49),(0x32fe89ecd18ee665da50,17,24),(0x240dcc946ac6675d1d3c,17,36),(0x1ba4dffe8546f391112ca,17,44),(0x2cfb16ccee9257ad7bf8e,17,49),(0x2cc095060451178d3c64,17,55),(0xf3332548c636ba0bcc40,18,32),(0x64e57fe3ca681b8e442d4,18,34),(0x38e3c66807f7f3ef1f6de,18,54),(0x13b396ffd9a90fdbda432,18,58),(0xa362a48a212f786ea110,19,25),(0x2be7a50b57fefd9aefaf0,19,29),(0x6a944ade5b142641a9dcc,19,34),(0x22ff6355be7f7dc0464c2,19,49),(0x1b73f7ee95962e1b332da,19,54),(0x1b6f2fa9d206c62bfa72a,19,58),(0x3c92236b6a4c81f85eb08,20,56),(0x140f2aa4ff624ab02a7c,22,55),(0x206a75d3288e47bda6d8,23,36),(0xeb4555406e030b3b7e76,23,56),(0xae6a0b38985ee4a0e064,24,24),(0x28ffd5e7dc9471a0eedc,24,39),(0x16e31f90d80b443885dea,24,48),(0x17e525db94a5945448230,24,54),(0x1a1c4f1216f4936cc2388,24,56),(0x513f7fa2bee64e7596958,24,59),(0x911fa4748b08b57b652c,25,25),(0x19f042be4f45305550120,25,34),(0x2c8da8969f277725d1798,25,53),(0x1717f51a98460dda2846,25,54),(0x42fa9776c798449038c7c,26,35),(0xb1085af49106004c68b4,26,36),(0x3e6c0d83dfcfc4224c2ee,26,49),(0x76ec942977c64b45c388,26,54),(0x3197bc619f794af440f08,27,34),(0x204e7f186a6d941ef205e,27,49),(0x46c56b3ed15f8e2701404,28,35),(0x46c9ec40c2d7940a3e73a,28,49),(0x9c096490b3f0b4ef3638,29,29),(0x1c1f9dc054372ac09e40,29,42),(0x2b2016733054e9c579d2,29,49),(0x1339831fa05a2e2f4c15c,29,53),(0x34ae7cf1a11ccd1ab150c,29,54),(0x2bc8e2199d1c0552b91f8,30,35),(0x3ab478d0faa59a9952c2,32,39),(0x92b33c411d9027d57864,32,50),(0x142eaf1bf244f7bc8f298,32,51),(0x20ad8db1aad5a3a6726aa,32,53),(0x7280ed45ab6c185556c42,32,55),(0x23a647331f83d817636ba,32,59),(0x1f9a30dfa19abbb4931cc,33,36),(0x26d6eb1591d6602ddd4ca,33,49),(0x167b5ce62f9dd88938e10,33,54),(0xd7ed8b7ae32c196652ca,34,42),(0x9259ed9f3009352e5176,36,38),(0x12ab1d6ac2e4e76f4dec8,36,42),(0x2e0cd8006a23266eafd6,38,49),(0x60d6437cfcfcbad51615,39,44),(0x435337e7b3bde45066f0,39,49),(0x35e573bf9f82abd74bc5,39,54),(0x378ab97f99f016abec4e,39,55),(0x2322bdf8266628d83500,40,56),(0x3d1bcc1b531e6787cc97,41,56),(0xad44d4a0c41d49057140,42,44),(0xfc1aecbe53006b1413f6,42,49),(0xebf74bf234ec54b846b63,44,53),(0xf04a08d9ae75ffbc800e,44,59),(0x92625e4a5ec298da1d1,45,53),(0x367ae35535afda66d664a,52,59),(0x1689a52036e9a209d89b0,54,59),(0x11bd34473ffda060704409,55,55)]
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
theorem conclusion : AffineWireTree.Solves t9771 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9771

namespace W113Vega13.C00.N9772
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9772
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9772.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x14847a1dd556468d63d4f8bc,0x10210101100,[.raw 2 0x3df775f 23 0xa3a0536053105300a2c0a220620021d02180f13013902]⟩,⟨2,0x19b636a6fe9fbc903fbb60b6,0x11021000011,[.raw 2 0x3d7dff5 27 0xa3a0a3805360f3105300a2c0a23081d02180f13013a020b020406]⟩,⟨2,0x5b4eeffa03a215dd94c0e4de,0x1000210101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0xe6e126c7f6e622ea8e24722,0x10010101102,[.raw 2 0x3df775f 33 0x143a23384137553641350f340f331430018c2350221c200c18141601c81b013902]⟩,⟨2,0x148e079841eace4d2e7a68e6,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13a0205303c230620021e0e1d021c021a04160413060d2d15]⟩,⟨2,0x2e88cbd1035e92870df2a076,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013a02]⟩,⟨2,0xccf6616fe2248c04826e894,0x111021000011,[.raw 2 0x357dff5 31 0xf3605355a3119300a2d2d2c052514231422141d061818124b19013a020404]⟩,⟨2,0x5501756796a3cbf61f45eda,0x1000210101110,[.raw 2 0x1ff7757 21 0x13a020104053605350a23061d021802110a0c0a0f]⟩,⟨2,0x10af84336e907ffd16c8191e,0x10110201100,[.raw 2 0x3dd7f5f 25 0xa3a0536053105300a2c0a220620021d02180f130139022304]⟩,⟨2,0xa07fa3d7e80ae759afbb92,0x10010001112,[.raw 2 0x3df7f57 21 0x13702053605350a23021d0218041302110a0c0a11]⟩,⟨2,0x11b0f74e389a38435ed4de88,0x110010001102,[.raw 2 0x35f7f5f 21 0x135020a3a053805340220041d021902130a010a11]⟩,⟨2,0x1a8a3cff2390c9c528e9b7f8,0x1000120111100,[.raw 2 0x1fdf55f 31 0x13a0204040f3605355a3119300a2d2d2c052514231422141d061818124b19]⟩,⟨2,0x525a3bdef202c984e583f0a,0x1100120101100,[.raw 2 0x17df75f 31 0x13a020b040538233705360a31052c01260a230220121d0e190618020d2d19]⟩,⟨2,0x48ea7fb9ec6ad4cc5b69832,0x1101021010011,[.raw 2 0x177ddf5 27 0x1390131012d060a3a0536053105300a2c0a220620021d02180f13]⟩,⟨2,0x1307c5b411497fce8fde5c52,0x1001010211001,[.raw 2 0x1f77d7d 19 0x12d020f3a053705311423081d02110a0c050f]⟩,⟨2,0x15c89b750a0dfa1d048d6afe,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013202]⟩,⟨2,0x452680d13a90089194eac80e,0x10020001111,[.raw 2 0x3dfff55 19 0x137020a3a05310a23041d02180212020d050f]⟩,⟨2,0x731ff931d613858d48115b4,0x120010100110,[.raw 2 0x37f77d7 25 0x131022204053805370536052c0220041d02180211140c0a13]⟩,⟨2,0x155315216e05cc743ce10d40,0x1010020001111,[.raw 2 0x1dfff55 21 0x137020c040a3a0a31052d0a23061d02180212050f]⟩,⟨2,0xe151c351dca29dc7184bc9a,0x1100100111102,[.raw 2 0x17df55f 25 0x133020c040a3a0a3805360f3105300a2c0a23081d02180f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9772.length) := [(0xd87da25091516212ca5e446,1,38),(0x1cce3e2eb06692f74bf4a5f8,1,42),(0x56a2fa98fa7b8c34f0803cc,13,13),(0x2539ebbbb07a0a648e88b84,13,14),(0x59bb98759ac0ae36105579c2,13,56),(0x1373adebc9ad2e6046b5754,14,26),(0x422fbeb2463d9a3799ffa6,14,44),(0x27c9fcd704df1f72f62e5d7e,14,49),(0xe555bea7e498d6d956c0672,14,52),(0x7fd8c90fb74c6f494f91b80,15,15),(0x320754a0207f919b71b79cf8,15,16),(0x7e6576ca1308cc3991bcff2,15,51),(0x40ac78ec30d463a8927326c,15,53),(0x1d898fdf49a04d3cb1cd313e,16,53),(0x2653aa11ab52e1197ed6854c,17,19),(0x196bbf94cbb923ebd847a43c,17,26),(0x6bd9b9cf18badee8ae706f8,17,32),(0x88c9b70422770a88689b6d4,17,38),(0x27ae09ba70c9a82f9763656,17,39),(0x23f6a8c3906a14980603690,17,41),(0x136765ee132c23f08e1154e4,19,29),(0xb24907492e5aa8fde13b5a8,19,34),(0xb341871c9c18b458620bab0,19,48),(0x6895f340062095405e6d9c3c,20,58),(0x189dfbd63d5c77bbb67bccb0,22,25),(0x157609a7a16a32c80a7df85a,22,49),(0x6469df6f2e465241b532564c,23,34),(0xf2246f7150393d60218943c,24,24),(0x18048871498a564b2bb98064,24,28),(0x293f2f574f1e948bc2f6b03c,24,32),(0x3cfce1bc7689af55823807a,24,39),(0x794697b53795dbdc620858,24,42),(0x2b52dfa6763c6040e6f5d514,24,48),(0x2e14b0db4bedad5c9c9e0cc4,25,48),(0x32e8a920422e976fa87481d2,25,52),(0x1150cac730dd7cddaa5bc7468,26,35),(0x65002e3453300e78e295b960,28,29),(0x59f96a95f58bffcfde55f57c,29,29),(0x1deb6b7fdc757e4d89bcad68,29,32),(0x446c783a7852c48a4100aec,29,39),(0x515da294d8980fefd39d694,29,42),(0x5d4aeeb3065d789624407294,29,48),(0x1dac1dbca84ff0d5773a27ec,30,32),(0x13d3edd3d587aff9044a3d600,31,35),(0x238a741fe65145f286dd3c12,31,44),(0x371eb69cf1d5a5d003d5efd2,31,52),(0x1808a0d5a707673b360534a8,32,33),(0x276f3b1fb75e001061344f4,32,39),(0x289f51800d044609ff79d52,34,41),(0xe23c598226ee88952c1e7f8,34,42),(0x15c75c863206e8eefc17f1f2,35,40),(0x14e150d3526657624f6e9372,35,41),(0xca6c600fd92b3025a4eb5,38,49),(0x32d93361ff8eae6b1850756,38,51),(0x2219429a3e3028874e3c7376,38,55),(0x12dad212496b5f6449c77aa7,38,56),(0x132ab22fee86d8710efb3e0b,38,58),(0x4730dc3f657efd5ed6f1e32,39,48),(0x1afd250a043c4569dcf40287,39,49),(0x4ba1cb6527e77221fa62721,39,52),(0x5681719b4a2d02dafeef6e0,39,55),(0xfb8935ebd550b3b8614405d,39,56),(0x13729b1dee14ff740f2daa4f,40,49),(0x7d641075cc7b214563d608c,40,53),(0xab4a6d4e3ba950cba5d0d6,40,55),(0xdabbd24364c99dd8d2315ff,40,56),(0x179d4fa87996a53ab95de14c,40,58),(0x102f9ca76ff1177ccb499f32,41,56),(0xf92b23fa37015622c2a99c8,41,58),(0xb484133f4b8bdeac8b7a62e,42,49),(0x2d657380f0b99575e846c47f,44,54),(0x2cef4ca2f4544f35d67b36cb,54,54)]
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
theorem conclusion : AffineWireTree.Solves t9772 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9772

namespace W113Vega13.C00.N9774
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9774
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9774.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xecb224f96209bb22b116a,0x1001010101112,[.raw 2 0x1f77757 10 0x130020c020306013802]⟩,⟨2,0x2ea957c41f2bfd7c9cbcce,0x120101010001,[.raw 2 0x37dddfd 23 0x13802053405310a2c142302200218041402110a011413]⟩,⟨2,0x19117549d4e173358f8648,0x110101010002,[.raw 2 0x35dddff 10 0x138020130020c020306]⟩,⟨2,0x35b7c51ac6c1f84d8af1c6,0x210010001111,[.raw 2 0x3df7f55 8 0x135020104013702]⟩,⟨2,0x4ddef12f0154cc9535562,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,0x28348bd136e71ae105b3e,0x1021010001011,[.raw 2 0x1f77f75 27 0x12c020a380a370f340a3105300a240a220e200219021802131e17]⟩,⟨2,0x14771d19babc74be39c96e,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013202]⟩,⟨2,0x372c21c8fad24d5e3d836,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x9a8f8f422ae595daff412,0x1011011000012,[.raw 2 0x1d75ff7 6 0x12b02013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9774.length) := [(0x86c8964d79d6fe02dc5c60,1,14),(0x49bebdfdd2d0b62205bdc0,3,15),(0x85595ac0254d39f826824,12,39),(0x27fd8b78f578e50b4dc06e,13,51),(0x2036683dd73207801c034,15,33),(0x2310bd7f23b4265fba57c,15,36),(0x926cd21b36cc181a2d90c,15,48),(0x2b672a08a3345beffcaf98,15,51),(0x2be3e4faae1e555c1f160,16,17),(0x2f1a4879ad2f6d1b535a0,16,54),(0x3fbee261986e0f8810128,17,20),(0x38d4cf6004a7b6b90ae5c,17,34),(0x77ea38f335415586dbaca,17,49),(0x67d3b0623f227caeea9b44,17,55),(0x131a5cc379bd9e788f886c,18,24),(0x105f1ef490828438b6fac,18,25),(0x2a383094ace9d697bc59b4,18,32),(0xc3317d1d4c85aedbfdf958,18,35),(0x693c0ee12b4146302b7b36,18,44),(0x130bd4493fb0c1bd100a94,18,49),(0x1f786943eeb72abf11708c,19,29),(0x4ef1570c7a823d73d80346,19,52),(0x29c78b6fbe1857117377d0,19,55),(0x2e1f1ffcade60e35a38b8,19,56),(0x112af873e2a5ec3e7c19c,20,39),(0x14a1d0c7f720733784ddf0,20,54),(0x1863a0a42c9e8c84fce508,21,34),(0x160cfcdf0929c3822adf24,21,44),(0x80fd8f869d394e49531e4,22,35),(0x796ab1bd793bf0a6d4fa68,22,49),(0x2943a18fee40e66f09bbe0,23,35),(0x708db7aff5538fa3d5c60,24,29),(0x1396ff45ac79337fd0e6b0,24,31),(0x15b5477ed0bdd983402f78,24,33),(0x76bc053ecf54024a066ba,24,39),(0xd7f4b770827f8f8f3e268,24,48),(0xb82aeb1b567cae41f8c8a,24,50),(0x18fe3743fcc30a57064bd0,25,25),(0x2a86602f5220e9ef9012c,25,32),(0x2ac02407ebc753812b8362,25,45),(0x36cbde5388716baebe0cec,25,51),(0x23f3610561884d069ab810,25,53),(0xe5775da84d5c7d338a1fc,25,56),(0x22932d3c3b8773828f2e24,26,35),(0x3c278c8a2b0ef13ec0065a,27,49),(0x6d0796e6a47e938d8e1c6,28,49),(0x338e948b0ec7352a868ec,29,29),(0x1897e85291f655b9545d8,29,50),(0x43fd808d3aee9b4eb2414,29,53),(0x2c2c984a767954c6a9cb3a,29,54),(0x1f7a993fe7aa33188f0ad4,29,55),(0x173877d97d8dcca029d556,29,56),(0xbce65ff8932741343dcbc,31,34),(0x33b81cd93bc49bec740c6a,31,44),(0x595e89022c84eb9a1664ce,31,49),(0x2c12e2c7bc256ef96cf718,31,56),(0x16c82219b05033fb81dbc,32,39),(0x2f30bc392590d31f92b5be,32,48),(0x1f9d742efaafd9a44fac12,32,53),(0x161052e8fc77bb6df23ae2,32,54),(0x595ad216b434b11860104,33,34),(0x7a303b6188585d475a1974,33,36),(0x7f45fa5f4aa7e4ada09fda,33,49),(0x4d7016fbe6ea45b515dc58,33,55),(0x74ca8bf34aabe3e4842ec,34,42),(0x7823a8e95148b540b6b04e,34,48),(0x1db9dc10840968ba97f264,35,39),(0x41f39f22a40837ece9324,35,42),(0xae26902624792df3e8226,36,38),(0x6fc16a6921b3d9dce723e,36,41),(0x3b1a570ed95b206d4c353,38,44),(0x61e74072380200a52e9,39,39),(0x20ab3443732a0b779f025,39,44),(0x33120d58734239103453b,39,54),(0x7028bfd1f24b3acbf3f2,39,55),(0x3acc0e89396b591cf6065,40,44),(0xd533aeef681004a893c4a,42,44),(0x8b3c758595e205120cbf0,42,49),(0x46301065b0e06db328caaa,44,53),(0xe9ef791c4272cfa0c7b0c,44,54),(0x796368a22ee1bc99e0131d,45,53),(0x2ea8c119adfba0d33b48e8,48,52),(0x1643b65a9f3ee329eb35246,50,55)]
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
theorem conclusion : AffineWireTree.Solves t9774 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9774

namespace W113Vega13.C00.N9775
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9775
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9775.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x1477bf797e01ca,0x1002010101110,[.raw 2 0x1ff7757 21 0x138020537053605350534052d0220061d02110f11]⟩,⟨2,0xb81cca6ca0caa,0x210010001111,[.raw 2 0x3df7f55 8 0x135020104013702]⟩,⟨2,0x9f3a0f474ca7c,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,0x175f38797289c,0x112101010001,[.raw 2 0x35dddfd 21 0x537053605350534052d0220061d02110f11013802]⟩,⟨2,0x5eac200e5f48a,0x1011011000012,[.raw 2 0x1d75ff7 6 0x12b02013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9775.length) := [(0x30b1cb724b1d4a,3,53),(0x1f943f3f4552ea,3,54),(0x1f27a13e273a78,4,13),(0x19deee979ae4d4,4,25),(0x36be2c509901a8,4,36),(0x31937516fedf94,12,16),(0x1b41d79e52f3c8,12,18),(0x2a13390dfc4f30,12,19),(0x1303f9128efc34,12,25),(0x9423f847d82c30,12,29),(0x6a2327f1bd5f0,12,30),(0x33580849e703ec,12,33),(0x1122258108cdf8c,12,56),(0xf39ee2037cd4,13,25),(0x42b98b7cf0470,13,55),(0x5f3913e0710930,14,34),(0xe2b0ac715db7c,15,36),(0x2bd7f9d388f4c,16,24),(0x8e2d57dd62d54,16,53),(0xf76b8298e4308,17,34),(0x8627629861122,18,54),(0x393a7929ebae4,21,55),(0x83e265b22cbc2,22,49),(0x91d60f4518df0,22,55),(0x2b907586b6f28,24,29),(0xc16e90bbd2998,24,32),(0xde16513e7c434,24,33),(0x3e3ce6711239a0,24,34),(0x16284000eef2cc,24,36),(0x207db34fbe902e,24,44),(0xa1fdce7e8b03c,24,49),(0x6a011c0800b38,24,50),(0x2009559f3da9a,24,52),(0x3027079a147988,24,56),(0x42554199059cc8,25,34),(0x1f134edc8b88ca,25,44),(0x47c4d6e325a28,25,45),(0xf8e1212d940f6,25,53),(0xd1e8b9d79350c,25,54),(0x1713b023fb4782,26,49),(0x1f8558ae2cbc20,27,49),(0x10e118152716a0,29,29),(0x7756930c0c5ea0,29,34),(0x50e8069be6854,29,49),(0x20903db298838e,29,54),(0x4463f0f1339fc,29,55),(0x92a2f521de5c0,30,54),(0x49e33f5ff5968,32,32),(0x254def2cbfe3f0,32,34),(0x54aa0d7371b43c,32,35),(0x7356538b296c58,32,36),(0x241182fb2e9876,32,44),(0x6a6c68fb98e1e,32,49),(0x2a727869cb0754,32,53),(0xa53f9a2d6230c,32,54),(0x1f58cfa5b7cd60,32,55),(0x1c3e9140f2690e,32,56),(0x4e2858f22fbb8,33,36),(0x35417f2d2a329e,33,49),(0x806cd18903f00,33,55),(0x7f9a86394e2d1e,34,51),(0x21ecf4aab987ca,34,52),(0x58a23c6dda7632,34,53),(0x52a829d2e9426e,34,54),(0x12ef5ef4a87f28,35,35),(0x717f9161bac2bc,35,44),(0xa2d7fe7dfa02c,35,45),(0x1d48b4feeba21c,36,51),(0x11a46dc74991ac6,36,52),(0x9fb377316378fa,36,53),(0x3dc87b6ab31e9c,36,54),(0x11ca4514c44d4,40,54),(0x16b1e3c02ef38,40,55),(0x2958470e1395f8,44,52),(0xac5e3c306d35e5,44,53),(0x2544dc092cf255,44,54),(0x462bb3485025e,44,55),(0x12cf61f68495d8,45,45),(0x31a3a7d999c9fa,45,53),(0xf9f81f8990187,48,49),(0x2331e60411505,49,51),(0x3481615b3a0b57,49,52),(0x29d6fe68c9167c,49,53),(0x2365d293b8a684,52,56),(0x333699645c86d3,53,55),(0x1c0a945773e828,53,56),(0x1589ab2993a508,54,55)]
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
theorem conclusion : AffineWireTree.Solves t9775 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9775

namespace W113Vega13.C00.N9778
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9778
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9778.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x3d3c6,0x1021011000011,[.raw 2 0x1f75ff5 19 0x12b020537053405330a220620021d02180f0f]⟩,⟨2,0x313fb,0x1011021000011,[.raw 2 0x1d7dff5 25 0x12b02053705330a310530052d0a240220021d041802120a15]⟩,⟨2,0x56afa,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,7589,0x210011000110,[.raw 2 0x3df5fd7 19 0x131020537053405330a22021d021806120f0f]⟩,⟨2,24968,0x110010001121,[.raw 2 0x35f7f5d 10 0x1330131012c06013502]⟩,⟨2,79645,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013202]⟩,⟨2,80187,0x1011010001021,[.raw 2 0x1d77f7d 10 0x12c0201350133013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9778.length) := [(22430,0,0),(46985,0,1),(46760,0,2),(45860,0,3),(46262,0,4),(46950,0,5),(47363,0,6),(46614,0,7),(46435,0,8),(46457,0,9),(46482,0,10),(46752,0,11),(45983,0,12),(0x3fa23,0,55),(23145,1,1),(46252,1,2),(46732,1,3),(46455,1,4),(46596,1,5),(46257,1,6),(46685,1,7),(46769,1,8),(46584,1,9),(46610,1,10),(46482,1,11),(46538,1,12),(22492,2,2),(46474,2,3),(46775,2,4),(47161,2,5),(46500,2,6),(46819,2,7),(46258,2,8),(47142,2,9),(46452,2,10),(46033,2,11),(47129,2,12),(0x19cac2,2,29),(0x201e34,2,55),(22985,3,3),(46435,3,4),(46715,3,5),(46693,3,6),(46624,3,7),(46673,3,8),(46748,3,9),(46243,3,10),(46730,3,11),(46896,3,12),(0x24848,3,35),(22746,4,4),(46362,4,5),(47413,4,6),(46722,4,7),(46721,4,8),(46846,4,9),(46707,4,10),(46645,4,11),(46599,4,12),(0x3987b,4,29),(0x32306,4,48),(23029,5,5),(46613,5,6),(46394,5,7),(46586,5,8),(46561,5,9),(46558,5,10),(46668,5,11),(46811,5,12),(22484,6,6),(46557,6,7),(47220,6,8),(46054,6,9),(46349,6,10),(46841,6,11),(46420,6,12),(0x50e01,6,29),(23186,7,7),(46407,7,8),(46461,7,9),(46533,7,10),(46547,7,11),(46575,7,12),(22833,8,8),(46841,8,9),(46647,8,10),(46074,8,11),(46821,8,12),(22936,9,9),(46688,9,10),(46812,9,11),(45662,9,12),(0xac075,9,51),(23141,10,10),(46651,10,11),(46961,10,12),(23084,11,11),(46761,11,12),(22454,12,12),(0x2d53af,12,48),(0x10c494,12,55),(36663,13,48),(22967,14,29),(0x2bd77,14,55),(68757,15,48),(0x37c0b,15,55),(9558,17,25),(0x4bb6f,17,48),(0x76109,17,49),(0x91b89,17,52),(79574,18,18),(0x29eb3,18,25),(8277,18,44),(0x8d9bf,18,53),(96650,21,29),(0x3ced1,21,48),(0x27548,23,29),(37339,23,34),(0x46d04,23,55),(0x5808e,24,50),(0x85738,24,51),(0x570d1,24,52),(55602,25,29),(0x45b73,25,32),(0x66a36,25,35),(0x884ae,25,48),(0x44fb0,25,52),(0x3a5f2,25,55),(0x51b0d,26,55),(0x1a388,28,51),(30168,29,32),(71682,29,33),(0xa08e2,29,46),(0x18bf4,29,50),(0x3a4ed,32,32),(0x25217b,32,36),(87220,32,45),(0x7690d,32,48),(0x3c1a6,32,49),(0x710e9,32,51),(18701,32,55),(0x64711,33,34),(0xbb0d0,33,35),(0x2dab5,33,52),(0x411aa,33,55),(0x100316,34,36),(0xb7044,34,45),(0x1e9b5,34,48),(0x5c415d,34,49),(0x134f62,34,51),(0x20289e,35,44),(0x24f966,35,45),(14455,36,40),(0x5ca8a4,36,52),(11987,38,48),(34673,40,44),(43555,42,51),(0x18617a,44,49),(0xab8b3,45,48),(0xde846,45,55),(28353,46,55),(0x1bfe25,48,52),(0x143719,49,50),(0xda105,49,52),(0x97ea4,50,50),(0x1aee0,50,51),(0xa246d,51,51),(0x81e59,51,52),(0xa5c27,51,55),(0xa193a,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(924,![11,-26,-19,6,-40,8,5,19,30,6,10,3,-14]),(1062,![18,-4,-10,40,8,5,19,-4,-36,-10,27,-29,-35]),(1256,![30,2,40,13,-25,-37,17,-9,-1,6,5,4,19]),(2488,![40,-11,-31,7,16,0,-21,0,-4,16,-7,-12,35]),(929,![20,-6,19,12,17,-4,-40,-2,21,-25,2,12,-23])]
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
theorem conclusion : AffineWireTree.Solves t9778 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9778

namespace W113Vega13.C00.N9783
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9783
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9783.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x109eb35187974137a8b506,0x1010010000211,[.raw 2 0x1df7ff5 21 0x13b02053105300220021d0218021202110a030a11]⟩,⟨2,0x484ddff4a61d31e9a9486,0x110010000121,[.raw 2 0x35f7fdd 8 0x138020135020304]⟩,⟨2,0x77499173f64d5bc3572f0,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,0x1182e0fb7b573de382dc,0x11010000211,[.raw 2 0x3d77ff5 21 0x13a02053b05390531052d1e240a23022008111411]⟩,⟨2,0x56ece941d1025efb1ca7e,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013202]⟩,⟨2,0xe7cde9d77797469850f4,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x58dff2eb00ac26a90d64a,0x1110010001210,[.raw 2 0x15f7f77 6 0x13602013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9783.length) := [(0x3f9cae69d8cdc034b1960,3,38),(0x50d19632b0f6e34966386,3,40),(0x914a4ba4205ddf6016d6c,14,36),(0x3d25e4807b8cb06925f3c,17,24),(0x12d6af38b6c433fb4574c0,17,49),(0x1aee4845917f4d7a66d932,17,53),(0x179bf95c254c9fa5a6aa8,18,18),(0xaafc3ad497442e82be4e0,18,37),(0x1f44e101113c80372d898,20,29),(0x12f9c62b24fa421ac3c688,20,49),(0x1f76263d2c0b7bb77a0a4,21,24),(0x8ff8997f75dd9adfe0d34,21,29),(0xe8c728a474531706eb174,21,49),(0x179ea9e28e731d76dae4a4,22,34),(0x30fac38e14f92a61ad3ec,22,49),(0x18e2d3839a9fdbc9ddce30,23,36),(0x2b8fb87264c97e209c4c,23,40),(0xaa70421bfa74be57a4436,23,44),(0x12fffe92cce21d87c2a54,23,53),(0x54dd1f2de234dd7b43b18,24,29),(0xe2399734441256f2a9de4,24,32),(0x15c6099aa75e678ba5a96,24,39),(0x10292df47b81c90aab11bc,24,52),(0x248bf33db90a5912b0cce,24,53),(0x4a82cccc9d88b0f2d2548,24,59),(0x989c67dcb1f2ed3adb1a0,25,25),(0x57492af987c14370ffdcc,25,35),(0x18d40b42d3d77ef311fb40,25,44),(0x3a419b89285cf4d66c700,25,45),(0xf14fc6177444368421f4c,26,34),(0xf0427f58a721a352e4af6,26,44),(0x8e2bf747746552eb3053c,26,53),(0x78e7aa86bbdb85a031174,28,34),(0xcdb5c08070d3c289dd1da,28,44),(0x18b446321859f3bd330dca,28,49),(0x4a983aa10beeb8fe5ff30,28,53),(0x8d47c552a7e3c24c1179c,29,29),(0x11ba476e22d9f6990e3acc,29,32),(0x320ef69f34438c9b42e0c,29,33),(0x64f41845d1399b199688,29,38),(0x758121bd90d7a70eca9c,29,42),(0x718c67077eacca470f56a,29,47),(0x2e40dd98b6ef30ee3caa0,29,58),(0x4d89dcbe07e75810caf8e,29,59),(0xdd85393655f1fa0321404,30,32),(0x676b51eb272c0b5aab194,30,44),(0x5d1d02821defb44362e40,30,53),(0x264e6d2ddc1326c4bf704,31,36),(0x9f86cab924292ac3efc14,31,53),(0x1ac68c14173cbb7e9dad64,31,59),(0x1142b8cc6248fea88c32c,32,32),(0x10ad329221c09e3977ad80,32,34),(0x1c340e3e3ff88249d840,32,40),(0x24235b924e28ecadb8f38,32,44),(0x37caaa44c93b18ca8a8daa,32,45),(0x1383d4e4a5117bb32a9352,32,49),(0x7bda6f1b8ff6d896e5458,33,34),(0xa5f5a274ac5c3e85b8e0,33,36),(0x4cdd59455c2e75e0dfa1c,33,49),(0xb36f4e506614565f32b1c,33,54),(0x1520b4a80f91a7de2a8852,34,55),(0xd87697c69e2c67ebfe0d0,34,57),(0x20e41da4e83e710460eb0,36,38),(0x25dec5438ff7787dc424,36,40),(0x21425a9d4f8beac592acc,36,42),(0x31ebaa893a583e7edef30a,36,43),(0x36fbbcc519137d873e3ec0,36,59),(0x29892a04baf305f433bb0,38,48),(0x7ed9c9575af8914118de,38,49),(0xfc20415dfa007e34ccec,38,53),(0x5f6254631217415fbc00,39,48),(0x208cb9dc40ed95ebfa710,39,49),(0x2d0fd2926a18baa7fb465,40,44),(0x2c0bd4127d76346e1158,40,53),(0x25c37766d0c33d08f4056,41,48),(0x8772b9388d9d010e020,41,57),(0x1a66f72c9ff1aa611f21,42,49),(0x33edc6cae494af73b55c21,44,48),(0x1ad974e9e26b772ee875dd,48,54),(0x20e2dc5c58fa3aceebdf00,48,59),(0x22d173ae9f30e9509f3dd0,51,53),(0xa05ac0920ee34be9c541b,53,57),(0x11334a567e8c7c087f7e01,54,55),(0x2e39cd87383ee6390fbfa6,54,57),(0x938ed67fe91ee5cb51a9a,57,59)]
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
theorem conclusion : AffineWireTree.Solves t9783 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9783

namespace W113Vega13.C00.N9784
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9784
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9784.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xe741abd51c5f0cd3d64,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13402013b02]⟩,⟨2,0xd4b20856574efec0b96,0x210010000111,[.raw 2 0x3df7fd5 8 0x13802013b020c04]⟩,⟨2,0x7033478bfcbf4e8985c,0x110020000111,[.raw 2 0x35fffd5 21 0x138020a3b05360a2b0a2402200219041802170f11]⟩,⟨2,0x145f37599a937b1b8e8,0x1210010000111,[.raw 2 0x1df7fd5 8 0x138020c04013b02]⟩,⟨2,0x8b8f6f12353ba6ccdd6,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,0x380c278a3626f5fbe84,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013202]⟩,⟨2,0x8c6374c644a3c145f94,0x1011021000011,[.raw 2 0x1d7dff5 25 0x12b020f3b0f38053605330531052d14240220021906181415]⟩,⟨2,0x18dbd91b31514fe371a,0x100120111100,[.raw 2 0x37df55f 25 0xf3b0f38053605330531052d14240220021906181415012b02]⟩,⟨2,0x51f92b0be38a01e50,0x100100111102,[.raw 2 0x37df55f 6 0x13302012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9784.length) := [(0x36418e858e75dbe7106,13,48),(0x7881945b85b5bed5230,13,51),(0x7178ae60a57ebb1ee14,13,56),(0x436064635a8e6d4c7ae,13,58),(0x55f24f08aab17df4b90,14,53),(0x5f2f0e0e39a7771f414,15,33),(0x5a75ebb6b4c6421c2fc,15,54),(0x15bd50c9d8f34cb0637c,15,56),(0xdde0a6351e927b59526,15,58),(0x13d3442c17a3421ff06e,16,56),(0x6945d4874185ca1234,17,17),(0x22112d6036b83bc267ae,17,53),(0x349262cfcf8d7a1dbfa2,17,54),(0x34dc4f8147349295fe4,18,18),(0x7f7bf44f9c6ae87be18,18,29),(0x15579ccc5a7edba5462a,18,59),(0x89a6dcb1ebf31b8468,19,29),(0x3340f0e87603a08d8c4,20,32),(0x282229a7b8d313b24084,20,36),(0x23e6d9dbadc237349ce,20,49),(0x361b1e72da41d94aec0,20,56),(0x176b576dfb60194cd5ee,20,58),(0x2080d5abe51208448708,21,36),(0x1cca4b789c42aeb147ce,21,49),(0x120956145115251a5c,21,53),(0x747a9a2bb348106e490,21,58),(0xa840562114d62294756,22,44),(0x8a655fc644dcda3ebae,22,54),(0x10cba21abad2a318ec18,23,36),(0x114f97e386c96652ff7a,23,44),(0x91c6a5efaa917629554,24,32),(0x42a9030c5757ec95286,24,52),(0xb90630d224331626690,25,25),(0x800506d1ab2a6fd580,25,29),(0x1711d81750602609456c,25,32),(0x1a1b472343cb75ab130,25,33),(0x4c95f3a3b32852158072,25,44),(0x8a5d076cac6d75e2b72,25,58),(0x1db602acc6214eb0d50,26,32),(0x2db2f9bbb133cd575330,26,34),(0x94f599e4d526a532a78,26,35),(0x1c9cef7d5a02f22f46ce,26,53),(0x1563ed1b414224b20eca,26,54),(0x801b96b76ce86b4d652,26,56),(0xf8ddddbbe637167888,28,29),(0x105540c8c8a8d6121c84,28,44),(0x27aefcfed05817f0f04,29,32),(0x6e6d19f7d03eb220d28,29,33),(0x14b5162f183447b2d8fe,29,46),(0x6bdceb4aa42f171ed52,29,48),(0xf2e01439be2ab519c2,29,51),(0x1409cd1c50302cb16170,30,35),(0xf6998e1b0ef029b32ba,31,44),(0xc40a7e269829204e784,32,32),(0x4b2048c161efa63514c,32,33),(0x186792b44de21c79de3a,32,44),(0x224815ffbaef25fae688,33,34),(0x3888b23c6cefeb817a70,33,36),(0x24e1d20932b3799a9430,33,44),(0x2b2e74b4958ca83a288c,33,49),(0xcf422da23a38fa18df4,33,53),(0x7aa9bdc73c6f582f3c0,33,58),(0x7569838144e3785eac6,35,40),(0x312f094189ab85c558,35,41),(0x215030543d53acb392f4,35,59),(0x849b2b39a61937018a2,36,38),(0x3e61e7bea1c040e01c0,36,40),(0x31fddf35b12def0bf66,36,41),(0x172ab66f1d3b5a05a2c,38,53),(0x4d6e2b030804e0dd938,38,58),(0x178411eed04ff21bf59,40,44),(0xea74080e5b78ab36c0,40,48),(0x385395b15ecc091b65,40,57),(0xa96968ac380c982459,41,51),(0xec879d48c6fcf34409,41,56),(0x1dc2d2c69cd461ba530,42,53),(0xedb3917d82cad5e1e,42,54),(0x6f5534ad850b17220f8,43,58),(0x8116ff9ffaaed3355cf,49,52),(0x2c43009fdcfa26f9326c,49,58),(0x1b088a3eef390bb432df,52,54),(0x1a422118d2f6e1e2cfd4,53,55),(0xd8520f44144ed35d21e,58,58)]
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
theorem conclusion : AffineWireTree.Solves t9784 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9784

namespace W113Vega13.C00.N9786
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9786
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9786.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2adbb53f5699b85fcd0de0,0x210010000111,[.raw 2 0x3df7fd5 8 0x13802013a020904]⟩,⟨2,0x28bf39138aa27e2da5908,0x110020000111,[.raw 2 0x35fffd5 19 0x13802053a05350a31052c021c041804170f0f]⟩,⟨2,0x6ebee580675d17bf6b74a,0x1010010000211,[.raw 2 0x1df7ff5 21 0x13b02053105300220021d0218021202110a030a11]⟩,⟨2,0x2d4661ca1b206a85be55b2,0x2010010000111,[.raw 2 0x3df7fd5 8 0x13b02013a020904]⟩,⟨2,0x654f6a7351c81324a585a,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,0x38c0250f12fcaf6d9b772,0x1011010001021,[.raw 2 0x1d77f7d 10 0x12c0201350133013106]⟩,⟨2,0x10887556c18d4a595e4a64,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x1619f1858ef65a544bebe8,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013202]⟩,⟨2,0x1549e04c5dbafcbff7c9a6,0x1110010001210,[.raw 2 0x15f7f77 6 0x13602013702]⟩,⟨2,0x25b1d5262fc2a800c8ce0,0x1011011000012,[.raw 2 0x1d75ff7 6 0x12b02013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9786.length) := [(0x13f420af1b87a0a55b41c,13,25),(0xbdddab41c9544484cba60,13,29),(0x919d82f14e4c06bb5d750,13,32),(0xa06f9b28655b3e81b0c8,14,29),(0x87b1d507836adc3bd719c,14,53),(0x2edb154164921979a12a4,15,25),(0x1ecd0f3abfd8cd68376bf4,15,32),(0xf997f844b030a126516b8,17,24),(0x1b7ea03cd40d6645d17384,17,29),(0x1c5b0f363f846231e95bc,17,39),(0x1988ea33b3e85ea5602862,17,53),(0x1386455ce29ecf533b9c02,17,54),(0x2c9856171a24764723836c,17,58),(0xdce822d8a0721a5ac77c,18,29),(0x92b2f62eec96bdf15ca506,18,58),(0xe212f6727aa719fa17a40,19,29),(0xb8dcab1c5ebfa9a29e800,20,24),(0x1448e96c4c5a29727443da,20,59),(0x1f44d87b3c654d74ce6a24,21,24),(0xecbb340348cb6f1c3402e,21,44),(0x378f899c7a696534580ec,21,49),(0x4220634b625ad756368df4,22,49),(0x4756e4482ba73cb2a6ff4,24,24),(0x32ecb88cf1f4c4b4856410,24,33),(0x1bc8329eefdab8ec73766,24,39),(0x2a03ceed3cf987e6063ca,24,42),(0xf8c782a2ed9b0e1d5d6c0,25,25),(0x1420591e6613bd63d3e244,25,32),(0x1e9a3469055d0b005e865c,25,33),(0x1a4ef011f316ee0657968,25,40),(0x3bc9f9710d8c32f85d0,25,41),(0x3f2b36cb80f9fcea5095a,25,44),(0x2af4e3fa30ddcb2f803e8,26,29),(0x41f768bc90beb8be154e4,26,32),(0x8917b12a1976d0fd82d5f4,26,34),(0x41b4972419f14b19f4c9d4,26,35),(0x116d5e5b4540df947b253c,26,44),(0x57de4cae7f367215f258a,26,45),(0x35a1f64d0d77f7765b5690,26,53),(0x21c4701150282f8bd4bd32,26,54),(0x786dfb3a73c3f8487120c,28,29),(0x114a5fc917acf9e5bb4644,28,49),(0x2f2e9980879cd8988ad484,29,32),(0x12558989d7027cbbea0bdc,29,33),(0x7e98394e2e6e79a43d2de,29,42),(0x31b5350d69d609adf3a708,29,51),(0x2348fd642e9feee5532cd8,30,32),(0x289c25b48eb6f80a6e736e,30,59),(0x43fb342815ef037b099038,31,36),(0x2d9bb00a03df8985944682,31,44),(0x289ac3d09a2f8fedf0b74,31,53),(0x2f4a6632547bcaaa018a0e,31,59),(0xd36c62eb547d8f76edd58,32,32),(0x36e9cb9de213a89a48f36,32,40),(0x27117783d4b9fbc4de5ea4,32,44),(0x421d46a95da9034164540c,33,34),(0x6b6726cd6df60b1a06f93c,33,44),(0x85f1260fdf34831dc742a8,33,49),(0x23016b5a99617662869300,33,53),(0x98af714b4a47fb9baebc2,33,54),(0x834778317c16647436ee0,33,58),(0x2e300672c4b9b87770104,35,40),(0x1369ac5b75c922d327491c,36,40),(0x4ca157c609565d61186d0,36,41),(0x3d5b01ebc058424b99e95,38,48),(0xb666856510b7d2890899,38,49),(0xf89336d323d5fb7141503,39,48),(0x6731d2f4d53bdd9f89780,39,49),(0x94f6e803162729c6757d9,39,58),(0x561a27151cc08a877d0aa,39,59),(0x12508f4d193b38f55c2201,40,44),(0xe18345c2d825b565ed626,40,48),(0x2d6c214adf361c84418c3,40,49),(0xe76a39e7f8ffb7742a317,41,44),(0xad0f89dfe4fa1fdfc1e49,41,48),(0x378cc072ee0a90ad2665a,41,55),(0x80fb5d714859c097fd5fd,41,59),(0x1fee8796bd72209b1bdba,42,44),(0xbac92e1e2d63dac11f4de,42,49),(0x23b6d33c560d2654a70d6,42,53),(0x6e0ca65caf06e2bb1c922,42,58),(0x2f0af622d5388cfc4c30cb,54,55)]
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
theorem conclusion : AffineWireTree.Solves t9786 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9786

namespace W113Vega13.C00.N9787
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9787
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9787.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xa873c9660d3cb186d70,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13402013b02]⟩,⟨2,0xb287b31f225ff2848b0,0x210010000111,[.raw 2 0x3df7fd5 29 0x138021e3b1e3a05360a35142c0a250a22021d021806121011040d5f19]⟩,⟨2,0x213a36145a9a23b4588,0x1210010000111,[.raw 2 0x1df7fd5 8 0x138020c04013b02]⟩,⟨2,0x41f8ff706b23fbb722,0x110020000111,[.raw 2 0x35fffd5 36 0x138024b3b7d3a01963501e13101c82c012804261e20141e141d14196e1801a01704d81b]⟩,⟨2,0x8da0d3f1c5eb173299e,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,0xcedc8e56b0f14f7558,0x2011010000111,[.raw 2 0x3d77fd5 6 0x13402013a02]⟩,⟨2,0xa76bfe41fdc0f5774e,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x97fc29a5fd581163950,0x1011021000011,[.raw 2 0x1d7dff5 25 0x12b020f3b0f38053605330531052d14240220021906181415]⟩,⟨2,0x6cd0add01169336843e,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013202]⟩,⟨2,0x13447c5a740535e2f2c,0x1010200111,[.raw 2 0x3f77fd5 21 0x130020f3a052c0a2b0a220620021d020f0a0c1411]⟩,⟨2,0x12e05c7a9d4b37dcf98,0x100100111102,[.raw 2 0x37df55f 6 0x13302012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9787.length) := [(0x158e062e3f7a1225672,13,48),(0xb4da557906bf3effd18,14,53),(0x491e8fd49a684c7caf4,15,32),(0x107c5fe353a5ff05c3dc,15,36),(0x14f6620ec4d3c5b41a5c,15,56),(0x1928040d29a9a29e274,17,24),(0x1a252e3f76ac3755b480,17,53),(0x17d8b72c42293bcf0d6c,17,54),(0xb165bbde40eff522420,18,29),(0x210f51e9c8b57fedce66,18,58),(0x30b326c340392fa90c6,18,59),(0x3e8fd28d4533e5ee354,20,36),(0xe6f596369d87ca147a,20,52),(0x1413df1eaf841d02c09e,20,56),(0x97346f4ebfc3397fe4,21,29),(0x2ca71170a5b38ac8619c,21,36),(0x17caedb5111c4e82638c,21,49),(0x376a6cfc60e484cee62,21,53),(0x3190e533be56ab2ea22,22,44),(0x69ae6dfc38c4a620aa0,22,49),(0xe98b62d8c85b4687256,23,44),(0x1b55bf199ec27c0e930,24,24),(0xb7092869afc0327ac0c,24,32),(0x1aaf1f4122a4e346954a,24,50),(0x3057a23a3be0ae31464,24,52),(0x1c4dc309743ca2f4f874,24,53),(0xc7b1321482bb28ad310,24,54),(0x60cccfac96e86e9bc5c,25,25),(0x5de2587f0f674a34bc4,25,29),(0x13b5b60b6dd1fab6a340,25,32),(0x2b5f515390b9c9635784,25,35),(0x3c395e0a344ef183a4bc,25,44),(0x46195fee73e44b6964e,25,48),(0x3f06203299c5d068da54,26,34),(0x4949dd11e1c3d5dbf68,26,44),(0x166d598d8d94222d04b6,26,54),(0x2ac632adde1af405582,27,53),(0x20b7cb40762636155a2,28,44),(0x7cdae3d7f8246c80b64,29,32),(0x3b0d42609788f5c34c8,29,33),(0xa865a77eb2db32da6,29,40),(0x82818c603f9d5ff926,29,42),(0x95bbb4c8751b23a41e6,29,46),(0x3cff43287123ce828b0,29,55),(0xe44d0a7bc823a8aebcc,30,44),(0x48be6540bc06cbf38,31,44),(0x17bc5c0ecafdcd7f4854,32,32),(0x195ea9f04bf22fb239bc,32,36),(0x4e13dac569a13338,32,41),(0x388729c259f75f3f0a00,32,44),(0xc54cf1eca484048070,33,34),(0xc41e8a78c3f9aa21c34,33,36),(0x20c770a8694fccc9f258,33,44),(0x1027f61c873cc6cc3d12,33,49),(0x22ebe05edbadd3b3a93e,33,53),(0x2e2e38ffde9b28bd1bc2,33,56),(0x1106c8f6545695c2940,34,39),(0x3b2f8ef6a547a80d4fa,34,57),(0x5d4c5e8a914262fa780,35,57),(0x3fbc5e80a1d74317d5ee,35,59),(0x1eb516cd63770675f1a,36,38),(0x1e671eff1de1825bf48,36,40),(0x22fb91e20cecd1e9374,36,41),(0x1cc55ef4fbbad452092,38,48),(0x22c2e7722631b31da5c,38,56),(0x4f2200599ab2fe5322,39,48),(0x335fc5ebfabf339b9ab,40,44),(0x210c9c3ed976bb4e33b,40,48),(0xb577ad83eaa47fe2c8,41,48),(0x1ae811981b48acc7b4d,41,56),(0x12701937f3c395a966cf,45,45),(0x89a97aefe1d8fcca14d,48,53),(0x6805c5a0c12f0e6693b,48,58),(0x278c4f354e8affda768e,49,50),(0xe5b23897c158fcb6d1c,49,52),(0x1c31362ef699c37282aa,52,52),(0x13a8cf8b2127c4173751,52,54),(0x14c295776c61db691aa3,53,55),(0x2527c3f789e45bfb3d4,54,54),(0x8d8c17e9f2d872fe2a,57,57),(0xcb323657f5889afa77c,57,58)]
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
theorem conclusion : AffineWireTree.Solves t9787 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9787

namespace W113Vega13.C00.N9788
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9788
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9788.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x46ca2,0x110010000121,[.raw 2 0x35f7fdd 8 0x138020135020304]⟩,⟨2,0x54f87,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,77379,0x1011010001021,[.raw 2 0x1d77f7d 10 0x12c0201350133013106]⟩,⟨2,0x1f1ad,0x1021010001011,[.raw 2 0x1f77f75 19 0x12c02053905380420021d021902110a0c0a0f]⟩,⟨2,69186,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013202]⟩,⟨2,52218,0x1110010001210,[.raw 2 0x15f7f77 6 0x13602013702]⟩,⟨2,35818,0x1011011000012,[.raw 2 0x1d75ff7 6 0x12b02013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9788.length) := [(1130,0,0),(2697,0,1),(2762,0,2),(2016,0,3),(2176,0,4),(1689,0,5),(1923,0,6),(2986,0,7),(2827,0,8),(3058,0,9),(2502,0,10),(1940,0,11),(2643,0,12),(1419,1,1),(2969,1,2),(1875,1,3),(2465,1,4),(2545,1,5),(1698,1,6),(2129,1,7),(2565,1,8),(2297,1,9),(2029,1,10),(2957,1,11),(2664,1,12),(1586,2,2),(1776,2,3),(2473,2,4),(2745,2,5),(1505,2,6),(1877,2,7),(2549,2,8),(2108,2,9),(1879,2,10),(3321,2,11),(2763,2,12),(1980,3,3),(2815,3,4),(2768,3,5),(3529,3,6),(1901,3,7),(2390,3,8),(1994,3,9),(3087,3,10),(2683,3,11),(0xd750f3,3,12),(0x81ece,3,32),(0x38b0dc,3,35),(1243,4,4),(2263,4,5),(2422,4,6),(2255,4,7),(2677,4,8),(2440,4,9),(2632,4,10),(2622,4,11),(2704,4,12),(62473,4,53),(722,5,5),(2125,5,6),(2573,5,7),(3222,5,8),(2919,5,9),(2948,5,10),(2211,5,11),(2838,5,12),(1904,6,6),(3196,6,7),(2373,6,8),(2893,6,9),(3306,6,10),(1324,6,11),(2055,6,12),(1820,7,7),(1829,7,8),(2928,7,9),(2411,7,10),(1309,7,11),(1664,7,12),(1069,8,8),(1858,8,9),(2091,8,10),(3219,8,11),(2464,8,12),(1238,9,9),(2167,9,10),(2038,9,11),(1936,9,12),(1327,10,10),(2368,10,11),(2154,10,12),(1865,11,11),(3346,11,12),(1344,12,12),(56567,12,29),(0x6af9ce,12,36),(0x3446de,12,48),(14,13,29),(0x1f043,13,44),(0x29f90,13,53),(0x99b6f,14,53),(80697,15,53),(0x5eefd,17,36),(23322,17,48),(59943,17,53),(0x19800,18,29),(0x27668,18,32),(0xa3033,18,35),(0x5f4d5,18,43),(0x5bc56,18,50),(0x37efa,18,52),(0x4bd4e,21,29),(0x5f5e8,22,49),(12568,23,57),(0x41bf2,24,32),(0x2ee5d,24,44),(0x5319f,24,50),(45502,24,52),(0x52e73,24,53),(0x38237,24,57),(18600,25,29),(0x64e86,25,35),(70569,25,44),(52213,25,53),(0x19ea1,25,57),(0x2361b,26,53),(0x196a3,29,32),(0x3195e,29,33),(0x48b3e,29,36),(0x4b355,29,43),(0x3623e,29,50),(0x7639d,29,51),(0x5b36d,29,55),(0x243e4,31,57),(0x1a6c0d,32,34),(0x167faf,32,36),(5329,32,39),(0xe3978,32,49),(0x699bd,32,54),(0x3abb4,33,49),(0x499a6,33,57),(0x23d544,34,43),(0x1272e8,34,52),(0x28c56c,35,36),(0x2b291f,35,45),(0x92048,35,48),(0x2f6b1,35,49),(0x2a7aa,35,53),(0x2463fb,36,43),(0x3e66c,36,52),(0x6d2dd,36,57),(0x1f1a3f,44,45),(0x170f5b,44,49),(0x5c9b7,44,57),(0x3a21a,48,49),(0x375a8,48,53),(0xf6a4f,48,57),(0x70263,49,49),(0x9e301,49,50),(0x16420c,49,52),(0x8e57e,49,53),(0x3d705,49,55),(0xfb85b,50,54),(0xe75d0,50,57),(0x184cb6,52,54),(0x4994a,53,55),(0x42c19,53,56),(0xe6045,54,55),(0xe8cc0,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(97365,![0,1,4,-2,-2,-1,-3,-2,1,4,-2,2,1]),(0x1d7ff,![1,-2,-1,0,-3,-3,1,2,4,1,0,-2,2]),(11,![25,4,-1,-40,-10,9,-1,30,-19,11,-17,-22,-18]),(1011,![5,21,29,-23,0,1,-40,-22,10,-9,-18,31,16]),(265,![36,-1,-9,-25,3,40,12,3,-33,-15,-23,5,-20])]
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
theorem conclusion : AffineWireTree.Solves t9788 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9788

namespace W113Vega13.C00.N9789
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9789
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9789.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x1356b29335272ac,0x1011010000211,[.raw 2 0x1d77ff5 10 0x1340201380133013106]⟩,⟨2,0x58e409e03ba5c6,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201380133013106]⟩,⟨2,0x7db5f2a189ca22,0x110010002111,[.raw 2 0x35f7fd5 10 0x1330131012c06013802]⟩,⟨2,0x637bc6a5c0bb3e,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013802]⟩,⟨2,0x12dd63a584d0644,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,0x7e433ac769be80,0x1110010001120,[.raw 2 0x15f7f5f 19 0x136020f380f3014240a230221061d0219140f]⟩,⟨2,0x529327cae78a6e,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013202]⟩,⟨2,0x32fd3ebce41650,0x100102111100,[.raw 2 0x37df55f 10 0x1380133013106012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9789.length) := [(0x2b1b9f6bd91e64c,12,18),(0x5a74d83df46a4a8,12,48),(0x8bbd20230c1d1c,13,29),(0x13290d2ce777e54,17,53),(0xfffbca7718dbf0,17,54),(0x2f93281a5fb2c,18,42),(0x2052e987999559c,18,52),(0x3ead135b544016,18,53),(0x1e800dbbc89b48,19,34),(0x171f16f64e31ae2,20,49),(0xf25328503f7780,21,29),(0x1cb6ef5793564ca,21,49),(0x2ccc3592a7add32,22,49),(0x25bb884057351b4,23,36),(0x6c326a10aacea4,23,49),(0x7f35787ec22c7c,24,32),(0x21115bc3c33fd8,24,35),(0x4c36f0bb37f8fa,24,43),(0x8d856b9c8aae7e,24,49),(0x56734a6048818a,24,50),(0x254e1b864180c36,24,52),(0x49ed96b6a5306e,24,56),(0x8ce47b36e26c04,25,25),(0x4fcd874a57ca58,25,32),(0x161d3ee0b2205f8,25,35),(0x4438a21f2d760b4,25,36),(0x267100cc4a3628c,25,44),(0xbe5436e5f9b6ca,25,45),(0x23ba4b1cd663a94,25,49),(0x1db8863f6a49448,26,54),(0x3315b66413e6fc,28,29),(0x3b218b8f4d56a8,29,32),(0x8a28d250b5465c,29,33),(0xa160acdb744606,29,45),(0x25adcdc6a119c18,29,46),(0xd710a3ecbb5c9c,29,51),(0x1e6c9fdfaee5d9a,29,52),(0x1d190721a402d70,29,55),(0x146c5c8cadce650,30,34),(0x2b509d5d423975c,31,36),(0xa371d67766c34,31,52),(0x12968d93dbeeb08,32,32),(0x2175cc729dcac74,32,34),(0xb2cec2755d2c0f8,32,36),(0x25b91364527eb78,32,44),(0x3317ebfe61c74fc,32,45),(0x1442b861b2b34ca,32,48),(0x3f2ffcbac6121f0,32,49),(0x6ee06ebbb977500,33,34),(0x2f305177a8898c,33,36),(0x13e5a84c5bfd8b0,33,44),(0x223d008e1bbfc1c,33,49),(0x250e5352ac635f8,33,54),(0x261d5214d66de04,34,35),(0x92e615dc52c2cc8,34,48),(0x28b1ec355514e0,34,51),(0x23797a310d0f0f0,34,53),(0x442a086a079acee,34,56),(0x1350cd8724832cf0,35,45),(0x57759eb4889cbe6,35,51),(0x2cfbbd9d9d1740,35,53),(0x3f15d2f4206504,35,54),(0x7d567e0c5ff59c,36,40),(0x19d7af8d3db6a6,36,43),(0x169c8276c083826,36,46),(0x12b29e194f4b0e8,36,48),(0x1df47a6664394c14,36,52),(0x375ae65ed3e5bc8,36,55),(0x1031605190d61a9,37,48),(0x678024d1398fcc,40,44),(0x2ed8283c9ce43b,40,48),(0xb3823ee7dc6561,43,44),(0xb20e0d58d0a2d36,44,45),(0x25b56d856e0c319,44,46),(0x46832306205cfea,44,52),(0xf3ed38631504d7,45,53),(0xf5db63a981bcfce,48,52),(0x16d3341f6eef591,48,54),(0x50d32b26384e3e7,50,54),(0xebff219e2df45,51,52),(0x1c3d4faffb4128b,51,53),(0x401e933c0840048,52,54),(0xc61556748ef8fe,54,54),(0xb5eec13218baf3,56,56)]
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
theorem conclusion : AffineWireTree.Solves t9789 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9789

namespace W113Vega13.C00.N9795
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9795
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9795.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3c09fdb122530f816eaf0,0x1010010000112,[.raw 2 0x1df7fd7 23 0x13b02053a053605310530052d0220021d061214030f13]⟩,⟨2,0x26b762ff584bf841f91dc,0x10010001112,[.raw 2 0x3df7f57 23 0x13902053b053705360a22021304120211020d0a0b0f13]⟩,⟨2,0x1abe475c82cd02ca2053c,0x1110010000112,[.raw 2 0x15f7fd7 10 0x13b020b040136020304]⟩,⟨2,0x2259d93f9aef07c2d7904,0x1010010000211,[.raw 2 0x1df7ff5 21 0x13b02053105300220021d0218021202110a030a11]⟩,⟨2,0x4d510f8a5e84214adf6f2,0x10010001211,[.raw 2 0x3df7f75 23 0x139020a3b053a05370a360531142202130e11040d1913]⟩,⟨2,0x94dd72527181f38d44ba,0x110010001211,[.raw 2 0x35f7f75 25 0x1330131012c060a3b0537053605350a23021d021806110f11]⟩,⟨2,0x23e689a0f2574715d48b6,0x1021010001011,[.raw 2 0x1f77f75 25 0x12c020a3b053a05370a36053114220a2002130411040d1915]⟩,⟨2,0x5781531252c93b7dce26c,0x110210001110,[.raw 2 0x35f7f57 10 0x13a0203040136020c04]⟩,⟨2,0x108873cc1dcee367aab1c,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,0x4c2f57fe1ba044067380c,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x825abcd8fc6c207742ea,0x110120001110,[.raw 2 0x35dff57 27 0x13a020304053b0a3705360a2d0a23041902120211020d0a0b1415]⟩,⟨2,0x6690036b364004c862d38,0x11011000012,[.raw 2 0x3d75ff7 12 0x1360131012c060133020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9795.length) := [(0x5409fdad10770f580caec,3,38),(0x809fd9fdd8413765bdfc,11,39),(0x186b40688786230c05064,13,17),(0xc5160410b98eea4086c,13,19),(0x7997a35009e333ac5e840,13,26),(0x2d3656137f7dbf39b938,13,29),(0xe60533a26501a060b594,15,16),(0x310a221e66e38d29026a8,15,26),(0xe60533a26501a060b594,15,29),(0x38e1aa2a26d07b8df3ef0,15,32),(0xfe671b8ba7f6873ab2e4,15,33),(0x1a4dc958b587c0ebda3a4,15,57),(0x4cb8af26f198916288a0,16,51),(0x377477e661430f3d99f84,17,17),(0xb765f8f6e5de097a0e8da,17,53),(0x6108a5b25907c4bb83fa,18,39),(0xbf7577d01c3f9f78e1aa,19,59),(0x2c9f259b330cc00287d8c,20,24),(0x51067bb878e396cd0a5e0,20,45),(0x6f8dde03ff9fe006539de,20,49),(0x435ea395ed7344bdf530,22,25),(0x5c3ca3f47e730c8517df4,22,49),(0x9d454e3eba9a506f46030,23,44),(0x2fba0b40f36138135db08,24,26),(0x96bf6f9ab7080fea8268,24,32),(0x3764769d2d1788a832896,24,57),(0x69455ffab2666d426012c,25,32),(0xcc844ed5c4dd646a83a68,25,44),(0x3f7dce04059ccecee334,26,29),(0x1d190b98c16dee34d98894,26,35),(0x457e75f8b078d34e6126a,26,49),(0xa957e70fe7229f74923e0,26,53),(0x1a79d7f0fb82ae238ccf6,26,57),(0x1b0402423b7c067c84782e,26,58),(0xead468a46a0994931ef9c,26,59),(0x1b475583a7b3d5b69beb0,27,44),(0x737d7aa4c4e879e0f7478,27,58),(0x5cf82ed7fb22c9e809c,28,58),(0x10de004062105af315230,29,30),(0x203ae3e11f70d78192dd4,29,32),(0x84674b6baf8cff35c88c,29,33),(0xd86841459b4ace7f0c4a,29,41),(0x7ea6e75b821568119cb20,29,46),(0x3a994cfebfff3b6d073aa,29,51),(0x66a89867cd945ea7a4b9c,30,32),(0x1cd4beca2b9e6b3c9121c,30,34),(0xfd5e8209ab5403d1400e4,31,34),(0x8b99b12d512408b8beab6,31,44),(0x10e55e8f4605e2127e4bb2,31,59),(0xe0b76660888c5527baa4,32,32),(0x10625995c7dd16532dabc,32,33),(0x8fab5aa1511fe5313d9d2,32,57),(0x706d68456f8e913e33a3c,33,49),(0x4ffc89d075e7bd602ff5e,33,58),(0x8a05d708a84eb25c6b1d2,33,59),(0xd79fa3e36a0a7e6667a4,34,38),(0x15e0052dcc490af0d7f80,34,41),(0x540762aa8cbfe897b65a,35,40),(0x11f929de90cc03018f04c,35,41),(0x144d853dc712f67ed918e,36,38),(0x14b21294a10f5208528b4,36,40),(0x451a7b960390e3b9245c,38,44),(0x196ac619949c1641b99b,38,45),(0x7042afaa919682344f1,38,51),(0x5b3c209850ccf0f7ae23,38,57),(0xaf6322eddc7c9ba6b18,39,45),(0x1e92e8ff5cf257c0a9ef6,39,49),(0x1e0ad196e985db111da5,39,51),(0x1c5dadf29a0c60e5bca41,39,58),(0x3e967ad702beb3d7ae60,40,55),(0x44b2a750a09a5d0847d3,41,51),(0x397e05d3db0d51269f97,41,57),(0x1c10c3e94a0284934f6d,41,58),(0x3f6ea055c4e8d29bf80b,42,44),(0x6f2fd54798cdabbeae92,42,49),(0x1a26e1070557fa59c9714,42,53),(0x8da9c338c60456d5d0be,42,58),(0x13380845f4d60ae92ff69,42,59),(0x13cad92a75b792e561f0d0,44,51)]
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
theorem conclusion : AffineWireTree.Solves t9795 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9795

namespace W113Vega13.C00.N9796
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9796
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9796.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x30974daf76dc22dd7e28,0x10010002111,[.raw 2 0x3df7fd5 8 0x13902013b020c04]⟩,⟨2,0x411a6fcd64c6565f6bb6,0x10010001112,[.raw 2 0x3df7f57 10 0x139020136020c020b06]⟩,⟨2,0x148e3282923504107a5d4,0x110010001112,[.raw 2 0x35f7f57 12 0x1330131012c060136020c04]⟩,⟨2,0x1c6db74ba0c75f0fa63c0,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13402013b02]⟩,⟨2,0x109745d7599ab2c52abf8,0x110010201110,[.raw 2 0x35f7f57 12 0x13102220203060136020c04]⟩,⟨2,0x215a0969fcb75bf6a308,0x110210001110,[.raw 2 0x35f7f57 10 0x13a0203040136020c04]⟩,⟨2,0x91aeadcd3887fd1f1c3c,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,0x9f4508b75491b2779fb0,0x1021010001011,[.raw 2 0x1f77f75 29 0x12c02193705350f330a311e231e220620081d0411020d280c0a042319]⟩,⟨2,0x1102062ae403b6e692e0a,0x11011000012,[.raw 2 0x3d75ff7 12 0x1360131012c060133020c04]⟩,⟨2,0x1400bf2ba9909db2c768,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9796.length) := [(0x5d81beda61d3aaedfcf94,4,26),(0x56d8941d42796f817714,4,42),(0x4e1b2ee5264dea410b71c,12,17),(0x6fd6b8dec4c49eb00eb94,12,26),(0xc052e8faa4d0dc333fee,12,42),(0x829b405c42e740356d4c,13,33),(0xf7e91018591cb3f1a53a,13,49),(0x16464ca8ed659828d09e8,13,53),(0x3f4bbae694def55c4db56,13,56),(0x43fd18816c76dc99d3ca,13,57),(0x20c02ad7e7213dbdbe2f8,14,53),(0xc2015280caa98ec04d76,14,58),(0x12b06c5e2549abb7492dc,15,32),(0x8ec42570abf0a2a61198,15,33),(0x537f778807bebcd7c8e6,15,49),(0x13d89776712c7f60402a0,15,53),(0x17602629fb53b1de0c728,15,56),(0x36674e903292169d0e782,15,57),(0x187cceab31bd6b24e0190,16,58),(0x67e8d389aa54a9497be4,17,44),(0x270c5a3b1205160997d70,17,58),(0x167f2986ad0793edfa160,20,49),(0x2712dbcf7464cac7edba2,21,56),(0x793534351c146099d484,21,57),(0x2c29a216457168ef3ed38,22,49),(0x1da2b8c9f3c179b78eb88,22,57),(0x13e08bb48bf4e26e048de,22,58),(0x28eea049b0576be323e80,23,44),(0xc5c031030c596887a464,24,24),(0x161ff06ca57fec5218dac,24,44),(0x80e753572b372b835d92,24,53),(0x1190b2291a2b8ec9c6118,25,29),(0x69d8c5cdf6b974ecfdcb8,25,34),(0xd03b5be477eeca33d7c2,25,45),(0x2aac3b29e3a3d9409b5d2,25,53),(0x37670f5371d49fd6fd1c0,25,55),(0x53d0c3c9d64b97b47af24,26,35),(0x1ba534b12e2d344dff414,26,49),(0x3164ab5ea2b0bf96ca384,26,58),(0x39589beb97fdbe9591c,27,34),(0x6d962e046fa6d46b2ce2,27,44),(0x970b8432838b51e6f5b4,29,36),(0x1a868ccc9192320c409a,29,41),(0x1a8d20eed75d62e96a1de,29,46),(0xcbf8d7bb503f7ca49642,29,49),(0x120f133057184d21e69c8,31,34),(0x1d1ca314f5296873ccd6c,32,36),(0x525e8124af387695fdc,32,40),(0xee22d46c5943a9faea,32,41),(0x27a8c31b00987a4e99e16,32,49),(0x1e339dd592cbc20aba38e,32,51),(0x4fa8be7b11165dd0d9a80,32,57),(0x2cdf69d0bcb345cb82c22,32,58),(0x3124d40cbd3fdbd34f94c,33,34),(0x2cb1e250adf7cc58d9252,33,49),(0x8bd5b6e0e4127632ec8e,33,56),(0x2a0dc7e9909c47a3ceee0,33,58),(0x9972818d3cf2a8e3f092,34,41),(0x642c4736b638c8b8d95c,34,42),(0xd6e6a1b9ed8f6d49c4c,35,38),(0x1cfa4ceba9e89f7e6c3e,35,41),(0x3a1346ace3bb4a51954e,36,40),(0x5d46f22a0414b48a27d86,36,54),(0xa44bd68e685bec89efab2,36,55),(0x1a8c8dd4452e27084ae1,38,44),(0x27d888473bea3966ca09,38,49),(0x29fcb23923d36dfdfe28,39,49),(0x4267413b260b30224fd4,40,45),(0x191167193e8f3f4be7a1,40,57),(0x188a57c163bf88137772,41,55),(0x6d506f072918f7141f122,44,51),(0x92c989633b62efe16ed8,44,55),(0x6c1654d23d9d754459446,51,53),(0x1f7d385a1b7d21bef0f0d,52,53),(0xe35863de82ff7333f5f03,52,57),(0xc558a53d78a4795805d26,52,58),(0x3e7de86fab1c11e7c8dfa,53,55),(0x42c64e70596bd25f9d76f,54,55),(0x703bdabcbb186a335d48,55,55),(0x13d958b853055037494ed,55,56),(0x1acfecc55f430267ec079,57,57),(0x36b57c4e8ac21afc03ad2,58,58)]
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
theorem conclusion : AffineWireTree.Solves t9796 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9796

namespace W113Vega13.C00.N9798
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9798
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9798.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x6e57844a34b487e62a4,0x1110010001112,[.raw 2 0x15f7f57 8 0x138020b04013602]⟩,⟨2,0x2a4ab0860599ac90ec72,0x11021000011,[.raw 2 0x3d7dff5 14 0x1360131012c06013b020c020406]⟩,⟨2,0x14fccec6d7dfa86db118,0x10010001112,[.raw 2 0x3df7f57 10 0x139020136020c020b06]⟩,⟨2,0x7ef1caa7a7358acaa86,0x1010010001112,[.raw 2 0x1df7f57 8 0x138020136020b04]⟩,⟨2,0x1336349fee944a595a2e,0x110010201110,[.raw 2 0x35f7f57 12 0x13102220203060136020c04]⟩,⟨2,0x3a8f3ed1f8c665c3016,0x10010001121,[.raw 2 0x3df7f5d 8 0x139020135020b04]⟩,⟨2,0x1f53014474bb8450693e,0x1100210101100,[.raw 2 0x17f775f 29 0x13b020c04053a05390a3805370536053502200c1d0219021802141917]⟩,⟨2,0xf05f250998aee856166,0x10110200100,[.raw 2 0x3dd7fdf 12 0x137022204013a020b020106]⟩,⟨2,0xb244e14e0edb2c7b90c,0x100210101100,[.raw 2 0x37f775f 21 0x13b02053a0a3805370a350534061d0212020f0f11]⟩,⟨2,0x8d7c282ceb33d6f408,0x110010201101,[.raw 2 0x35f7f5d 14 0x1370133012c0223020b0a013502]⟩,⟨2,0xa1d6ca7413de9df9d0e,0x1100120111100,[.raw 2 0x17df55f 14 0x13b020c02040601360131012c06]⟩,⟨2,0x292ad7c2675f5ce639b4,0x10020001111,[.raw 2 0x3dfff55 23 0x13902233b193719350a231e2204180a120411160d2d13]⟩,⟨2,0xb9ee11aea88675c6ef2,0x11021010011,[.raw 2 0x3d7ddf5 33 0x53a41390a370f310a2d0a2c02260a230420221d1c190618020d551b013b020c04]⟩,⟨2,0xeab743e794dc65c2ac0,0x1011201010011,[.raw 2 0x1d7ddf5 21 0x53a0a3805370a350534061d0212020f0f11013b02]⟩,⟨2,0xed45b621d325d5dc7ca,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9798.length) := [(0x112562b206ca9b3f1300,12,16),(0x2560627272a9791235a,12,42),(0x27de75c6237a96eb75e0,13,17),(0x12eda651453176b9a336,14,44),(0x323f449a8db5295aa836,14,49),(0x15e8a871a51bc8e014f0,14,53),(0xf400e14769d6a650a0c,15,16),(0x5f55e78423606d845320,15,34),(0x6b3f06810296ebe8984,15,51),(0x3b525ecab81f4b4d7914,15,56),(0x2727f32d6603d632d9a4,16,24),(0x1f3f0ba4d993f2c419d0,17,17),(0x2255ca698a80bdd6ea64,17,24),(0xe47b11b64ded4a33838,17,29),(0x2f4a6851f190aa2ae6b6,17,44),(0x17aa3072c1d01f72a928,19,29),(0x76f3dcf3fde1ea8bc08,19,34),(0x5e37c6a6fe3249c17e6a,19,52),(0x469603fdac56d488d1e0,20,58),(0x83e022a69d1ec21d2b48,21,53),(0x879cf2a21f297916c9ea,21,57),(0x8d01c18f0038e7c062,21,58),(0x5b3e1dd23a9e0aef9d6a,22,49),(0x1ac64172c79b2d598d94,23,34),(0x3115c154dbcdc30e7f08,23,35),(0x304bd595087e0c3f169a,23,55),(0xa2602f2cf4d7ed9def4,24,24),(0x16aa074f12b45dc1e4d4,24,26),(0x5dbb97e21360e4d7d0c,24,59),(0xae17fbb5dd1a728e018,25,25),(0x1be7ac29451a580c82a4,25,29),(0x1d37dfa77d91c8fa9fc0,25,52),(0x9bef34755aa65d70740,25,55),(0x5b1b4d8a2b10b2f67c8c,25,58),(0x4351d31e1878b2bfca88,26,35),(0x10842e13f824224353e0,26,49),(0x13f9c190eb9b850d586,28,49),(0x34521580d60cf0dae7de,28,55),(0x358a5ba3b47b6520234,29,30),(0x143aa4ed6cca7a17af8,29,31),(0x27ffd7283160b3dace90,29,33),(0x905ce4378cd3a214ec2,29,49),(0x173c67d0f83ce55d8b8e,29,50),(0x2187960c52947507d42c,29,59),(0xada232d3d4adecb2a0,30,52),(0x1ac6d0fc3f65614d8fd2,30,55),(0x6cd2bf8e901a1e4fb9dc,31,34),(0x6dd0ecd636130e3dad48,31,35),(0x359b30fe83bbf0b1014a,31,44),(0x217d519f71abb90514d0,31,52),(0x11e24480c5edbea1f420,31,55),(0x115c6abb9ea6bf7041d4,32,32),(0xd8eadacf76c02ebcac8,32,33),(0x234cc4071740dfb50a46,32,53),(0x3ea88e1ce16f5d63c21c,33,49),(0x10b3a9c5ceea76c13816,33,52),(0x13fdd7b2b1a49392324c,34,41),(0x4f09b353af4ba64fe66,38,49),(0x17061fa850057ffd5bf0,38,57),(0x1533cf202b8e815859b,38,58),(0x5ba88ac7bb90f801626,38,59),(0x69653dc9358758c4ec8,39,49),(0x10dbbdb77e56f7952dd,39,55),(0x5b74b732091fb4a2bf,39,58),(0x188ff3fae1d989c223d,40,57),(0xf8cab91a56192020eb3,40,58),(0x3fa03020c3c29c15079,41,55),(0x383c543ba95369c04a3,42,53),(0x3b82a3a14f1825f527,42,55),(0x394ba8a6337ca300411f,43,55),(0x59205ac3ca88681d873a,44,51),(0x4072b53a7bc7a63b31f2,51,53),(0x822ad0e7d2a29857594,52,59),(0x3565a4a7001bf48c1648,53,54),(0x1f6fc24778e7f998387d,55,58),(0x7e808f7e79049ea51e4a,56,56),(0x2f2400da83a2e6b86cc2,57,57)]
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
theorem conclusion : AffineWireTree.Solves t9798 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9798

namespace W113Vega13.C00.N9799
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9799
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9799.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2761afd0ad22fd72f0dbb8,0x1010010001112,[.raw 2 0x1df7f57 8 0x138020136020b04]⟩,⟨2,0xf6c9448cf8df9cb9dc1248,0x10010001112,[.raw 2 0x3df7f57 10 0x139020136020c020b06]⟩,⟨2,0x10055fa26e2ce04e320dd7a,0x20110101100,[.raw 2 0x3fd775f 12 0x1370222020306013b020b04]⟩,⟨2,0x660917bb9cd370d378d548,0x110010201110,[.raw 2 0x35f7f57 12 0x13102220203060136020c04]⟩,⟨2,0x59bc02417d76621a2f1832,0x10110200100,[.raw 2 0x3dd7fdf 12 0x137022204013a020b020106]⟩,⟨2,0x274bf54cd8436c7e60f70,0x110010201101,[.raw 2 0x35f7f5d 14 0x1370133012c0223020b0a013502]⟩,⟨2,0x66aeab7628bf79a3af58b4,0x11011000012,[.raw 2 0x3d75ff7 12 0x1360131012c060133020c04]⟩,⟨2,0x7301ccc6315edb9a94248c,0x1021001010011,[.raw 2 0x1f7ddf5 12 0x13b0201370222020b020308]⟩,⟨2,0x2ce94e2257c442ac2f7b52,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013202]⟩,⟨2,0x1077b4f418b79e8db8d0a4,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x11c0546aaa94721e021511e,0x10020001111,[.raw 2 0x3dfff55 12 0x1390201370135012d040b08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9799.length) := [(0x112620ec2d35759a4bc031c,3,38),(0x21e9ca18de40d442803c920,12,29),(0x8e73b2552d8d10c3488e6c,13,13),(0x1ce7fbe4c8bd8e23a40b6a,13,52),(0x1158862f5f368cbcd3a9b24,13,59),(0x42e652d6c00b2d4071a0d4,14,29),(0x1f0a6737fdc0aa9e95de598,14,44),(0x15728eb5b0ef1023575e49c,14,49),(0xd90eb1a2c72aaa54373462,14,53),(0x2e032c49f176fc85b06914,15,24),(0x531d5ad7d9b4e57681fe38,15,51),(0x10702d13f03817f39cbaae,15,57),(0x5913278ad66be50afe9f78,16,17),(0x67dff351e188c2969ef8c,16,32),(0x1086b0a4430b09f88012cca,16,52),(0x11861ad1149bb7d0f476f80,17,24),(0x89880f64f31f287b7b9d1c,17,29),(0x6b1c3b0bbd3e0cebfaea76,17,49),(0x67a6332b37def9edf50b26,17,53),(0x35f5195479c99ad7f53558,19,19),(0x12078626f32c875da8da38,19,24),(0x199c22100ab96543406818e,19,59),(0xcd632e6a0f74673230ed0,21,36),(0x73899d0687957fae2a2d44,21,49),(0x12d438953971ae86864eeb4,22,24),(0xf1001a05e0b54d314427dc,22,49),(0xef4e578c9bdb8c1367bbc6,22,57),(0x2444fcaf9050f7ca5101f4,23,34),(0xd1b60022b00c62498a3280,23,35),(0x6b0dd3517260a098ee302c,24,26),(0x354e4c4611811546941eb8,24,32),(0x1630fdfe75c88eb0a182688,24,35),(0xcee800ec8ecc49fbd7f1c8,24,51),(0x47b19db4bc2cf62bd69ef34,24,59),(0xe7602d39870f27bb315ac,25,25),(0x11bd5827e0111b880c43518,25,48),(0x3ad481d51f0361095cf2a4,25,54),(0x27e2222205b2324facc1b4,25,55),(0x4b832c6e1e2ae75fc69dd4,26,34),(0x27595386f3d9bff2cae4a7a,26,49),(0x108b7cc0dc7ee0c4769d6de,28,55),(0x17a3b1b39ce91b62e57128,29,29),(0xcf130552f54d2706c13658,29,50),(0x11589be3dfb54fddfe2f4fe,29,52),(0x118ff1c3f3d75c27eb41e6,29,55),(0x4be8925d8d4c06e159337e,29,59),(0x3ca937bd7e21dae2aa5a07c,30,34),(0xd2665238444165040c44fc,30,55),(0x2e53d21b9e3535e4b4b3738,31,34),(0x18083b090d0510558e5c6,32,39),(0x29980ab1842293325b3626e,32,57),(0xf1e8d83b80e45383d700c,33,44),(0x2dbe41d4a265e641d11cfb2,33,49),(0x15ea9ac2ec7947d5a2cd392,33,59),(0x71ce32980c4eb8e29b3c38,34,41),(0xf2000d74453a23245951c,34,42),(0x234b342e92595398baefd6,35,39),(0x4099cce9040ada2e611b76,36,38),(0x36a8c07f330afcd2b16e64,36,42),(0x3f491ee27e99b855e48045a,36,59),(0x6768aa9fa8f7e005cabb9a,38,49),(0x4f7766ae7fa076f778d19,38,51),(0x154bfe065e2ebe755ee84c,38,57),(0x1c65bea2c1155a1a55ba78,39,49),(0x23cdde478500c69af29722,39,51),(0x48f077d9fc6d2eddd8cbe,39,55),(0x23d7c0999c0a408eabec0,39,58),(0x3f32c8a0e2f8ba11b2059,40,44),(0x79b7269da3d476f1b0470,40,45),(0x84fbc48c8f87d58a6996c,40,54),(0xa628ce457097ec0ff8805,40,55),(0x2df95883efa21f8f756fea,40,58),(0x3145fe1754514cf3eee901,41,51),(0xb10ea36dda34bad0e41ed,42,44),(0xa0bb0f03511ed62332cbc,42,45),(0x2748f6c0102ba5fd102613,42,49),(0x26098e311c1eabcf2313ed,42,53),(0x13aeabfbcef662fcec87660,44,55),(0x32687ad78b0e0cb470ae792,53,55),(0x21284b34ec85faa07eab82e,56,56),(0x16d24427916a8dcfc69e0f1,57,57)]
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
theorem conclusion : AffineWireTree.Solves t9799 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9799

namespace W113Vega13.C00.N9801
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9801
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9801.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x6ed7f4d2f57b51c,0x110010000112,[.raw 2 0x35f7fd7 21 0x13a020a380a360535052c02200217041202111411]⟩,⟨2,0x1001aacaa7e7da64,0x210010000111,[.raw 2 0x3df7fd5 8 0x13a020139020304]⟩,⟨2,0x113f23a3e4f980c,0x2010010001111,[.raw 2 0x3df7f55 6 0x13802013902]⟩,⟨2,0x130517fcff30f30,0x110020000111,[.raw 2 0x35fffd5 33 0x13a0232393237019635019631642d0428012732240a1d3218321703900302c519]⟩,⟨2,0xe8be298b5dadc0,0x110010000211,[.raw 2 0x35f7ff5 21 0x13a020538053705360535052c0220021a06110f11]⟩,⟨2,0x7527aa94ac4dbce,0x1012010001011,[.raw 2 0x1df7f75 23 0x12c02053a05390536053105300220021d021804110f13]⟩,⟨2,0x433279cdbc1134a,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013202]⟩,⟨2,0x2a2a3d56f07d586,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,0x104481e9759fcb0,0x1121010000011,[.raw 2 0x1777ff5 23 0x13a0139012c060538053705360535052c0820021a0f0f]⟩,⟨2,0x5a3512244d89ed2,0x11011000012,[.raw 2 0x3d75ff7 12 0x1360131012c060133020c04]⟩,⟨2,0x693a40643d243c6,0x1001020110011,[.raw 2 0x1f7f5f5 14 0x13a0135012d060137020b020306]⟩,⟨2,0xbac37a5c84b7f0,0x1111020000011,[.raw 2 0x157fff5 27 0x13a0139012c060537053605330a310a240220041904181e030f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9801.length) := [(0x22f5c17692cdaff4,3,32),(0x1975afca9ab6a1e,3,55),(0x5219be8ebe4669ba,3,56),(0x11573f2740b71240,4,32),(0x6781f133cf60620,13,35),(0x37dea49ab0a6b3e,13,51),(0x120252a3eb58b8e4,13,56),(0x15903895c3ff12c,15,29),(0xdba107f4dca810,15,32),(0xf2394fd75fecd44,15,35),(0xfaee19be5e626d6,15,51),(0xc2fcd28e1f522f2,15,53),(0x2eb9160dcc611b60,16,56),(0x400269982d90fc6,17,44),(0x5ca6917eb1e628e,17,49),(0x149f0867e4ca5118,17,53),(0x1a1d63b18fd5deec,17,57),(0x1334a7b4f15cabbc,18,44),(0xda0a57cc219bfb2,18,56),(0x1b2ac724199e7f2e,18,57),(0xb6745f4b5900f94,19,58),(0x2f5705ac0733fde4,21,36),(0x145d20d03109d718,21,44),(0x27197918e2f280,22,29),(0x20b843c445444b54,22,49),(0x79739368b14609c,23,34),(0x184bf660b9cab952,23,44),(0x4ce0b33c48080d8,24,29),(0xc3256b31c8f4d0,24,32),(0x1566f8d633faec3a,24,48),(0x1e3ab6dde9a00f6,24,50),(0x20e1fc3f733808c2,24,52),(0x1264cb9caf2fc6da,24,56),(0x99660f4535fe040,24,58),(0x3f4c6d13ff9a004,25,25),(0x77c249ae0f69e24,25,29),(0xbd8aadb8aa52dc4,25,35),(0xa038a74597f1a2e,25,45),(0x33b0648266ac98c0,26,34),(0x12aa1488ea2dee4,26,44),(0xeec14b7aa5d3952,26,53),(0x97c2abcddb05410,26,58),(0xb99daf899b4868,27,34),(0xae0df67ddd5ebf6,27,58),(0x84da3b7d099a5a8,28,34),(0xdeeef14bbb1374c,28,44),(0x192acb051b31548,29,41),(0x5558179dc1dfa8,29,42),(0x116091a74c895084,29,51),(0x7feeba1a051528c,29,52),(0xfd89b283d754ad4,29,54),(0x3b33285ea3368b46,29,56),(0x1c761391cef1a44,30,34),(0x113eec1ed89a53ca,30,55),(0x20f176fa427859e,31,58),(0x113cb5b6ff164e0,32,32),(0x97af03bcc8b602e,32,45),(0x1bbbbedcf3e5abbc,32,49),(0x10beb9faa57f58ea,33,44),(0x3d48f5805d8f7d8,33,53),(0x156ced3946720c74,33,57),(0x236582ed7a1ef1e,34,39),(0x6cb293a8e19c102,34,40),(0x63c63df2eb96459c,35,45),(0x1448b9c8eb40e082,36,52),(0x727173e6b33f8a58,36,55),(0x1bf13f50a0920ad,38,53),(0x457a9946b8746,41,53),(0xe0efb99d9752bb,42,53),(0x6bba5628da5e67a6,45,55),(0x88070b4332e67caa,45,56),(0x15074b0eb5ede32b,48,49),(0x3cbd2d9fc3a1617c,48,57),(0x5334f62a2973efc,48,58),(0x3d2629cee8158ce2,49,50),(0x9378bd6df127c111,49,52),(0x115c6831698a6324,49,55),(0x37ee9db6215f50a,50,57),(0xcf8b579970ad72a,51,57)]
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
theorem conclusion : AffineWireTree.Solves t9801 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9801

namespace W113Vega13.C00.N9802
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9802
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9802.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x57f95d33dbcc027d8f6,0x11012000011,[.raw 2 0x3d77ff5 16 0x1360131012c06013a01330131020c08]⟩,⟨2,0x18e09ce32f811691e11,0x1010010001211,[.raw 2 0x1df7f75 23 0x13802053905370533053105300a23041d021804110f13]⟩,⟨2,0x111830e8b8c0fef998d,0x1010010001112,[.raw 2 0x1df7f57 8 0x138020136020b04]⟩,⟨2,0x14caad42f87277066ea,0x2010010001111,[.raw 2 0x3df7f55 6 0x13802013902]⟩,⟨2,0x357fe83e1f84d4fd584,0x110010002111,[.raw 2 0x35f7fd5 10 0x1330131012c06013a02]⟩,⟨2,0x2d68235726840a967a,0x110010001112,[.raw 2 0x35f7f57 12 0x1330131012c060136020c04]⟩,⟨2,0xff91c2c62910f6f018,0x1010010201110,[.raw 2 0x1df7f57 14 0x13a013801310222080136020b04]⟩,⟨2,0xc69a782d95d1b2d90e,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x1c84253b04afd45897e,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,0x2816f42a3af9172ff4,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013a0133013106]⟩,⟨2,0x4bcc0049ae727b6d04,0x1001010211001,[.raw 2 0x1f77d7d 12 0x12d02013a01320131022208]⟩,⟨2,0x11be304bf090b75e9aa,0x110101200110,[.raw 2 0x35ddfd7 12 0x13a01320131022208012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9802.length) := [(0x5d0533b34a1d50c73e08,1,52),(0xb470112d299018dd5d8,4,32),(0x4832e0f4fb0ec09898e,13,48),(0x14ad4fd979822415a8a,13,53),(0x3227542f4cc29f63980,13,56),(0x5b17cd3fcf49d7848da,14,44),(0x21f5070ca4d8d0138c0,15,29),(0x166612b470acbb2d9ec,15,33),(0x372aced1378cadc9860,15,35),(0x20c5646939253cb9304,15,53),(0x210d0dbbe760498703b,15,56),(0x33b9bd4eafdc5d9848f,16,56),(0x4982c1d13ccf96746ec,17,17),(0x522eeab1ee69db9b856,17,53),(0x355e13dddcfc895893e,19,52),(0xb7c1f72dfaa2d80f72,19,56),(0x4fe6b8df1a94878e396,19,57),(0x7b3fe7987af1e2e8032,20,49),(0x5356d1ceef547166378,21,34),(0x12cca3ee5b9aca9ce410,21,36),(0xe1c41fdb8be5bd0af2,21,44),(0xfa749fa882d3ea3d74a,21,49),(0x1781db28ecb13721d14,23,34),(0x41154b99b4b556740da,23,44),(0x32d0f84d55e153cbe34,23,49),(0x13cf1f7eb4529b6ad74,24,24),(0x6c8c10890df2a0cde0,24,29),(0xe11e7813ca9e044270,24,32),(0x353f7b18fbd01b98c7a,24,48),(0x1c2258cb6f9ab708a60,24,52),(0x913861028786d63e74e,24,55),(0xc2318da10cf83732bc,25,25),(0x501f611977d8791abc0,25,29),(0x192755a9f71f1ffd0c8,25,35),(0x51f7fb1ba632f1237a0,25,44),(0x8529edfb2a9a5ae486a,25,45),(0x37d9fcc3fd21485d474,25,55),(0x1b36d314ec19ab3edd08,26,34),(0xd0729efc0fd21e918c8,26,44),(0x79e2da12d2b185c47a4,26,49),(0x404ac5e11a46dd5b61,26,56),(0x87281607a2f3400f764,28,34),(0x30adaf967d503eff6f6,28,49),(0x2f951431a465e027470,29,31),(0x11ddad6b20d7ebee19c,29,36),(0x2ca01c6ca09e9ce72,29,42),(0x50aae190c191a843a58,29,46),(0x93d520904731c52fce4,29,47),(0x1ae203d453698fa5bc4,29,51),(0x58b7916726509acd054,30,34),(0x451407dce66f7d493c0,30,49),(0x4dd64613b69ccf8192,30,55),(0xbb341acd1f4acdf4ac4,31,34),(0x1da291000c507889b18,31,55),(0x1a54fc22e3174de22e4,32,32),(0xd90f9ba1ba0dcd4d948,32,36),(0x4fe5959329be0f82dc0,32,58),(0x250a965412c33e6e234,33,34),(0x6d84c14ac987769d0ba,33,49),(0x558f54c8a282afc1ba7,33,56),(0x928591be0a46e3f504,33,57),(0x1c52e077db6f12136e,34,40),(0xbc3c32ae9b7a0ee1b0,36,40),(0xebbcd768858a089362,36,42),(0xdb7a9fb55e99bee1d5,38,44),(0x481914cbebf840bdf9,38,49),(0x165591fb9f2c6aa4413,40,44),(0x5ce58044c5d34392d4,40,54),(0x6157231fb891bd54c6,40,55),(0x94de29da0f19ec12bb,41,51),(0xecd88328e96731deb9,44,48),(0xeeb71544ddd9f07e029,44,51),(0x33d1d73a5269d20e3bc,44,54),(0x1d4efbd186c7b6f82e4a,44,55),(0x676ed0c246de0a63103,45,54),(0x3b634fe8d3aa5e48e14,45,55),(0x169f893a754159958ba,48,48),(0xc197c057f257610748c,48,55),(0xf02389ebf21866b6f5d,48,57),(0x12f00801d91b549ee067,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t9802 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9802

namespace W113Vega13.C00.N9804
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9804
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9804.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 4 → CachedRows.Data := ![⟨2,0x2a2f2,0x1011010001021,[.raw 2 0x1d77f7d 10 0x12c0201350133013106]⟩,⟨2,0x2e04e,0x1021010001011,[.raw 2 0x1f77f75 38 0x12c02048d3901fa3864370196360196350196343230012a042903ae201e1d3219321806d21b]⟩,⟨2,0x73f11,0x110010001112,[.raw 2 0x35f7f57 12 0x1330131012c060136020c04]⟩,⟨2,0x27ff0,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9804.length) := [(506,0,0),(887,0,1),(847,0,2),(897,0,3),(966,0,4),(969,0,5),(1005,0,6),(978,0,7),(866,0,8),(867,0,9),(943,0,10),(913,0,11),(899,0,12),(0xc8eb2,0,44),(499,1,1),(966,1,2),(860,1,3),(887,1,4),(938,1,5),(904,1,6),(905,1,7),(987,1,8),(992,1,9),(924,1,10),(954,1,11),(970,1,12),(531,2,2),(1018,2,3),(923,2,4),(840,2,5),(850,2,6),(857,2,7),(1026,2,8),(994,2,9),(976,2,10),(993,2,11),(932,2,12),(552,3,3),(975,3,4),(838,3,5),(902,3,6),(905,3,7),(928,3,8),(928,3,9),(996,3,10),(967,3,11),(906,3,12),(0x745177,3,55),(486,4,4),(928,4,5),(958,4,6),(945,4,7),(890,4,8),(894,4,9),(950,4,10),(931,4,11),(901,4,12),(0x5d4c1,4,17),(0x8867e,4,26),(0x7750a,4,33),(0x6886aa,4,35),(0x5954ec,4,44),(0x4b5561,4,51),(0x1f5a31,4,52),(508,5,5),(970,5,6),(980,5,7),(882,5,8),(893,5,9),(902,5,10),(900,5,11),(935,5,12),(494,6,6),(983,6,7),(881,6,8),(879,6,9),(928,6,10),(899,6,11),(916,6,12),(489,7,7),(882,7,8),(893,7,9),(926,7,10),(907,7,11),(924,7,12),(508,8,8),(989,8,9),(949,8,10),(971,8,11),(957,8,12),(503,9,9),(926,9,10),(968,9,11),(966,9,12),(475,10,10),(942,10,11),(914,10,12),(0x207163,10,44),(475,11,11),(951,11,12),(480,12,12),(0x8fce1,12,26),(0xca4eb,12,29),(57981,12,33),(0xdcd68b,12,36),(0x4b6aba,12,49),(60987,15,44),(0x15b8f9,17,34),(0x2851b,18,57),(20415,19,29),(0x67ffb,19,57),(0x4628b,21,44),(0x20863,24,29),(0x107120,24,36),(0x1de5f,24,49),(0x1952f,24,53),(0x7d3d7,24,55),(48220,25,34),(0xa0f75,25,53),(0xd246b,25,55),(0x1a11c,25,56),(5491,26,32),(0xfab08,26,34),(0xd24fb,26,49),(0x3ece6,26,56),(1225,27,44),(0x255bfb,29,36),(53908,29,48),(0x26995,29,50),(0xda70d,29,53),(0x11295c,29,54),(0xc7755,29,55),(0xb14d4,29,56),(0x9783f,29,57),(0x28e38a,32,36),(0x34af8,32,44),(0x1c5fef,32,49),(0x247a3a,33,34),(0x160d47,33,49),(0x8a106,33,56),(0x767da1,34,35),(0x162409,34,44),(0x1713bc,34,48),(0x1b69c6,34,51),(0x16725b,34,54),(0x4d4bad,34,55),(0x46a31,35,35),(0x830254,35,36),(0x29610d,35,44),(0x4a696,35,45),(0x78ce28,35,56),(0xeed5a,35,57),(0x1e22a8,36,52),(0x164533,36,53),(0x5a1c3d,36,55),(0x13ab13,36,57),(0x158707,44,45),(0x8893c,44,51),(0x2256f8,44,57),(0x2b0eaf,45,53),(0xb90e2,45,55),(0xb1cf8,48,53),(0x17dc94,48,55),(0x1c281e,48,57),(0x7e08c,49,49),(0x4b103f,49,52),(0x62b67,49,53),(0xbcec0,49,55),(0x37527,50,57),(0x16c043,51,57),(0x1768c0,53,56),(0x23ac54,53,57),(0x15b6eb,54,57),(0x1ccc9,55,55),(0x169735,55,56),(0x4d637,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1577,![32,-14,-40,-23,7,27,27,25,-30,-30,-7,-17,-8]),(2806,![13,-26,9,40,22,-21,9,-1,-13,-13,16,4,-18])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 46
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9804 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9804

namespace W113Vega13.C00.N9805
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9805
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9805.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x9e41432b64fa2cff62,0x110010002111,[.raw 2 0x35f7fd5 12 0x1330131012c060139020c04]⟩,⟨2,0xf46f553ff8acadd14e,0x1011012000011,[.raw 2 0x1d77ff5 12 0x12b02013901330131020c08]⟩,⟨2,0xb0cb6b70411acd825c,0x110010001112,[.raw 2 0x35f7f57 12 0x1330131012c060136020c04]⟩,⟨2,0xe672d89c15bf48f96e,0x11012000011,[.raw 2 0x3d77ff5 16 0x1360131012c06013901330131040c08]⟩,⟨2,0x88db2225ac4ee73902,0x210010001111,[.raw 2 0x3df7f55 12 0x1330131012c060138020c04]⟩,⟨2,0x5e63ef51095c73e310,0x1210010001111,[.raw 2 0x1df7f55 12 0x1330131012c020c08013802]⟩,⟨2,0x39faa5c8474646ad0,0x1010010201111,[.raw 2 0x1df7f55 25 0x537053305310a2c1e241e230221021a0616140c1915013802]⟩,⟨2,0x59eefed798ab998d78,0x1012010000111,[.raw 2 0x1df7fd5 8 0x134020139020b04]⟩,⟨2,0x8795128fa9c04dfe5a,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013202]⟩,⟨2,0x13dca546ba69c1d03d0,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9805.length) := [(0x16cf2938a2049d167c,4,32),(0xd62db8089b19d78970,4,33),(0x69d7f8eebe2d194e164,12,19),(0x6eaeecfb166d43c654,13,25),(0x135f5251faf4dbdb0,13,29),(0x2069bbe2785d57c1688,13,36),(0x95ec38a347242a951c,13,50),(0x6b95efec55a1018b74,14,29),(0x1852ac41b8c7640ad48,15,33),(0x32c047454d0a4407dd0,15,35),(0x1bdb28e9013e87dfd34,15,57),(0x48d93bf13ff567eb56e,16,52),(0x1a45b0fdeaa2259b418,17,53),(0x2b6aaac7e7d7e89f280,18,56),(0x5996a1a473cee4570,19,19),(0x218504909bbbacd9f32,19,52),(0x1b52e43a3f5e077699a,20,49),(0xb185b0e310d2e4bbec,20,51),(0xa91cce8dea89711eac,21,34),(0x54a4084b4df9ba974e8,21,36),(0x3aa9dfcab14bf71de9c,21,49),(0x4f6d4b6cdae205f6176,22,49),(0x14acdac1697ae45569c,22,51),(0x18699a09dddcf2c4c20,23,34),(0x2c4bc44c5354ed609f0,23,44),(0x2328a6143388b2c26c2,24,49),(0xcfd8601fadd0dd73da,24,50),(0x4ff1c1407b8d27de2ba,24,52),(0x3eb3fd7bfcb6e72f06,24,53),(0x6f6c90f28ce5af4f02,24,55),(0x1289176ff1c36c7ddb8,24,57),(0xc11581d22e0a86ec8c,25,25),(0x1c88d36d3aa2baef8e4,25,29),(0x4853e1e319fb7fe5eac,25,35),(0x36ecd3c2c3bd82c978,25,36),(0x4319f76c9e274f456c0,25,44),(0x1ca59e934f8981cd99e,25,55),(0x3d88b000f61780623e0,26,34),(0x55982affce726209284,26,44),(0xdbe3d93ff4c6cbb01c,26,49),(0x75c673351b2c0e434,27,29),(0x1372ef428d20fba0ac,29,31),(0xd14d39af56d695625c,29,33),(0x5dc224b270946d434,29,42),(0x3863a86e79475f5d9e4,29,46),(0x15742946d0b0b4c1cd0,29,50),(0x5a644cd52f3787efaa,29,51),(0x19afe6240f54a5e263a,29,52),(0x180d37e2b21eb5f2290,29,55),(0xfaae06755f7c4fcd3c,30,34),(0x944b619a4f1ad4ee9c,31,49),(0xb941d4204567cfd824,32,34),(0x205cc9aad43c58679f8,32,36),(0x214dca65b0c583f6bec,32,57),(0x57189c48495ed32a36c,33,34),(0x5fde5e2c354a6b3b5c,33,44),(0x3a78684d4594066f58e,33,49),(0xaa1f15780ed869ac7e,34,41),(0x2353307de229a6c771e,34,54),(0x418dc1fb59d6f396b8,35,40),(0xf4800efe45aa7e069f0,35,45),(0xaeb0dd74131f3e86a2,36,40),(0x5caa8f31708d43bfa,36,41),(0xd63a114fb70d73513d4,36,55),(0x1235c0e76af85148df,38,44),(0x26803e4327f65fd539,38,49),(0xcab0b20d0279cad4af,40,44),(0x150d05c4d9266e2823,41,48),(0x1eb3ff8d6771ef1937,41,51),(0x20a8d773ed3a10e1fe,41,55),(0x1a94f2e174fe8579235,44,46),(0x8337a257bd2133ff66,44,51),(0x6fce6d6becfc81b8c4f,44,55),(0x4ade96237e84970fc85,45,55),(0x1e8deab4b9c67659e29,48,55),(0x15425c6571172f52889,48,56),(0x87f77de6a88923b007,49,55),(0x2942887dcfdf51071d,51,52),(0x289256ee23ca1eeb233,51,53),(0xdcfd60d9bf3f60dd80,54,56),(0x188fa2fca2ce51145cd,55,55),(0x696fae7ab977957f6fc,56,57)]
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
theorem conclusion : AffineWireTree.Solves t9805 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9805

namespace W113Vega13.C00.N9806
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9806
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9806.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x67920,0x11021000011,[.raw 2 0x3d7dff5 29 0x1360131012c06053705330f31052d142406180212020f0a0c0a0b1415]⟩,⟨2,0x32d17,0x110010001112,[.raw 2 0x35f7f57 12 0x1330131012c060136020c04]⟩,⟨2,0x274f3,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,0x270e7,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013202]⟩,⟨2,46639,0x1011020001011,[.raw 2 0x1d7ff75 23 0x12c020a36053314310a24021904180212020f0a0b0f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9806.length) := [(11055,0,0),(22207,0,1),(22303,0,2),(22227,0,3),(22187,0,4),(22132,0,5),(22087,0,6),(22186,0,7),(22214,0,8),(22228,0,9),(22131,0,10),(22204,0,11),(22160,0,12),(11075,1,1),(22081,1,2),(22079,1,3),(22148,1,4),(22252,1,5),(22310,1,6),(22158,1,7),(22145,1,8),(22073,1,9),(22238,1,10),(22107,1,11),(22180,1,12),(10966,2,2),(22003,2,3),(21982,2,4),(22352,2,5),(22404,2,6),(22171,2,7),(22165,2,8),(22135,2,9),(22173,2,10),(22127,2,11),(22231,2,12),(0x1f570e,2,44),(11056,3,3),(21904,3,4),(22281,3,5),(22308,3,6),(22178,3,7),(22249,3,8),(22251,3,9),(22067,3,10),(22247,3,11),(22236,3,12),(0x81831,3,44),(10293,4,4),(22445,4,5),(22468,4,6),(22253,4,7),(22701,4,8),(22899,4,9),(21342,4,10),(22669,4,11),(22317,4,12),(11029,5,5),(21992,5,6),(22157,5,7),(22137,5,8),(22156,5,9),(22233,5,10),(22147,5,11),(22145,5,12),(10987,6,6),(22135,6,7),(22120,6,8),(22163,6,9),(22233,6,10),(22138,6,11),(22090,6,12),(0xe6a34,6,44),(11093,7,7),(22164,7,8),(22164,7,9),(22218,7,10),(22182,7,11),(22169,7,12),(10953,8,8),(21844,8,9),(22495,8,10),(21940,8,11),(22133,8,12),(10853,9,9),(22629,9,10),(21866,9,11),(22140,9,12),(10836,10,10),(22483,10,11),(22198,10,12),(10983,11,11),(22140,11,12),(11080,12,12),(0x1688e1,12,29),(0x86527,12,33),(0x8fa207,12,34),(0x2b61c1,12,36),(0x37f62,12,48),(0x4cc64,12,52),(0x274487,12,53),(0xbbace,12,55),(0x3ee7e,13,50),(8609,13,53),(42768,14,50),(97453,17,49),(0x407bb,17,52),(0x3e8e6,17,55),(28561,18,29),(57873,18,48),(0x29132,22,49),(0x19dea0,24,34),(11678,24,44),(0x32333,24,50),(0x47728,24,52),(54784,25,29),(0x389fa,25,34),(0x69842,25,44),(0x780b7,26,34),(0xe4e48,29,35),(0xd7004,29,36),(0x30612,29,48),(0x6b73d,29,50),(52595,29,51),(0x3e801,29,54),(0x3fe23,29,55),(59063,32,32),(78714,32,33),(0xa6942,32,35),(0x2131fa,32,36),(0xa36ee,32,44),(64486,32,45),(0x132590,32,49),(0x52d64,32,51),(0x36330,32,55),(0x481fbc,34,36),(0x7a8ad,34,45),(0xa6f7b,34,49),(0x2dfa4d,34,51),(0x113356,34,55),(0x117da7,35,35),(0x1edd3d,35,44),(0x32ab8d,35,45),(0x2457d1,35,49),(0x13b35f,35,53),(0x4b73c,35,55),(60873,36,36),(0xa70ba,36,37),(0x38e03e,36,44),(0x91d3d,36,50),(0x3e93b3,36,52),(16897,36,54),(4683,40,50),(13710,40,53),(10204,42,48),(0x9b507,43,44),(0x243fa7,44,45),(0x27162b,44,49),(0x5a49e,44,54),(0x9afab,45,50),(0x442e5,45,53),(0x10e825,48,49),(0x174d7e,49,50),(0x13f8e9,49,51),(0x233b9f,49,52),(0x2cd62f,49,53),(0x9b9c2,49,54),(0x16eea5,50,52),(0x49edd,50,54),(0x223e9,51,52),(0x107f1a,52,55),(0x1a0985,53,54),(0xd7046,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(54602,![0,0,0,1,4,-1,-1,0,-1,-2,2,-1,0]),(265,![0,1,-3,-7,-40,6,6,2,14,20,-22,13,3]),(83998,![2,-2,-4,-2,-2,3,4,0,-2,-2,2,-2,1]),(271,![19,-23,-40,-19,-15,27,36,4,-16,-24,16,-15,7])]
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
theorem conclusion : AffineWireTree.Solves t9806 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9806

namespace W113Vega13.C00.N9807
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9807
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9807.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x4a016,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020134020204]⟩,⟨2,0x3579c,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,95701,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013202]⟩,⟨2,0x1ef85,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013402]⟩,⟨2,3392,0x1011010200111,[.raw 2 0x1d77fd5 10 0x130020c020a06013402]⟩,⟨2,22825,0x1001010200111,[.raw 2 0x1f77fd5 21 0x130020c040f34052c0a2b0a220620021d020f140f]⟩,⟨2,83630,0x110101211000,[.raw 2 0x35ddd7f 21 0xf34052c0a2b0a220620021d020f140f0130020c04]⟩,⟨2,0x2381d,0x100120111100,[.raw 2 0x37df55f 40 0x3903405bc3306d23119307d2d02c52c0929012801fa24019622281d02ca1801c80b06eb1b012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9807.length) := [(10233,0,0),(20016,0,1),(19959,0,2),(20239,0,3),(20391,0,4),(20486,0,5),(20521,0,6),(20591,0,7),(20090,0,8),(20204,0,9),(20222,0,10),(20503,0,11),(20339,0,12),(10599,1,1),(21245,1,2),(21131,1,3),(20513,1,4),(20274,1,5),(20247,1,6),(19399,1,7),(20386,1,8),(20456,1,9),(20494,1,10),(19935,1,11),(20149,1,12),(0xd7d9a,1,45),(0x52c8d,1,51),(10592,2,2),(21061,2,3),(20632,2,4),(20110,2,5),(20265,2,6),(19516,2,7),(20271,2,8),(20635,2,9),(20388,2,10),(20081,2,11),(20382,2,12),(0x35188b,2,49),(0x1a4e7,2,52),(10683,3,3),(20706,3,4),(20329,3,5),(20367,3,6),(19307,3,7),(19856,3,8),(20372,3,9),(20492,3,10),(20221,3,11),(20057,3,12),(0x2670d0,3,44),(10264,4,4),(20226,4,5),(20211,4,6),(20062,4,7),(20156,4,8),(20408,4,9),(20347,4,10),(20611,4,11),(20310,4,12),(10270,5,5),(20528,5,6),(20328,5,7),(20232,5,8),(20198,5,9),(20429,5,10),(20122,5,11),(20167,5,12),(10211,6,6),(20253,6,7),(20342,6,8),(20134,6,9),(20535,6,10),(20174,6,11),(20055,6,12),(10760,7,7),(20633,7,8),(20293,7,9),(20144,7,10),(20745,7,11),(20686,7,12),(10431,8,8),(20549,8,9),(20292,8,10),(20074,8,11),(20603,8,12),(10227,9,9),(20296,9,10),(20426,9,11),(20455,9,12),(0x3a797,9,49),(10186,10,10),(20145,10,11),(20253,10,12),(0x506ae2,10,36),(0x36acdc,10,49),(0x10183d,10,52),(10591,11,11),(20598,11,12),(0x9c2a3,11,24),(0x8740b,12,12),(0x9acfd,12,13),(0x22e28,12,14),(60901,12,25),(0x608ea,12,26),(0x21c96,12,44),(0x30355e,12,48),(0xd594b,12,51),(0x3aea8,13,44),(0x13403f,14,36),(25373,14,49),(0x538ee,15,44),(0x1fad0,17,29),(6246,18,44),(47447,19,29),(0x2236b,20,51),(0x1d8a9,22,49),(31713,23,44),(0x1069a4,24,34),(0x2582c,24,48),(0x90934,24,50),(0x4c36b,24,52),(52743,25,29),(0x528bf,25,34),(9028,25,35),(0xc3a9f,25,44),(22281,27,29),(24490,28,29),(8293,29,29),(0x200f1,29,32),(0xcb480,29,46),(75660,29,48),(4435,29,50),(0x5f708,29,51),(0xdf106,29,52),(23529,30,44),(0x7090d,32,34),(0x8a40a,32,36),(0x3bf36,32,44),(0x28cf8,32,49),(99272,32,51),(0xe6f10,32,52),(0x149274,33,34),(0x6afbd,34,36),(0x2b61b,34,43),(0x2e9a75,34,45),(0x15eec5,34,48),(0x1cc4d2,34,49),(0x110363,35,48),(0x1fd381,35,52),(28518,36,38),(0x5ca2e,36,44),(0x10d87e,36,50),(9836,38,48),(67045,40,44),(0x1112a5,43,48),(0xa8f9f,44,46),(0xebacb,44,49),(0x64ba2,45,52),(0x4e95d,48,49),(0x41ed8,48,52),(0x4c4fe,49,49),(0xc3372,49,50),(0x85255,49,51),(0x6d91b,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(23306,![1,-4,-1,-2,-4,0,0,2,2,2,0,2,0]),(82786,![0,3,2,1,-1,-2,-1,-1,1,2,-4,4,2]),(1923,![21,2,37,13,-13,-3,-40,-17,24,-10,23,3,-23]),(561,![9,-34,-34,-35,-9,2,2,40,6,-3,-7,13,10]),(17192,![0,0,1,1,2,-2,-2,0,-1,1,-1,4,1]),(845,![0,2,-11,-8,-18,18,18,-4,9,-11,11,-40,-15]),(1427,![20,-12,-18,20,9,14,14,-7,-40,-16,2,12,-16]),(63577,![2,0,0,0,-1,0,0,-2,2,-4,2,1,3])]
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
theorem conclusion : AffineWireTree.Solves t9807 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9807

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve9807 : AffineWireTree.Solves t9807 goal := N9807.conclusion
theorem solve9806 : AffineWireTree.Solves t9806 goal := N9806.conclusion
theorem solve9805 : AffineWireTree.Solves t9805 goal := N9805.conclusion
theorem solve9804 : AffineWireTree.Solves t9804 goal := N9804.conclusion
theorem solve9803 : AffineWireTree.Solves t9803 goal := AffineWireTree.combine t9803 l9803 goal solve9804 solve9805
theorem solve9802 : AffineWireTree.Solves t9802 goal := N9802.conclusion
theorem solve9801 : AffineWireTree.Solves t9801 goal := N9801.conclusion
theorem solve9800 : AffineWireTree.Solves t9800 goal := AffineWireTree.combine t9800 l9800 goal solve9801 solve9802
theorem solve9799 : AffineWireTree.Solves t9799 goal := N9799.conclusion
theorem solve9798 : AffineWireTree.Solves t9798 goal := N9798.conclusion
theorem solve9797 : AffineWireTree.Solves t9797 goal := AffineWireTree.combine t9797 l9797 goal solve9798 solve9799
theorem solve9796 : AffineWireTree.Solves t9796 goal := N9796.conclusion
theorem solve9795 : AffineWireTree.Solves t9795 goal := N9795.conclusion
theorem solve9794 : AffineWireTree.Solves t9794 goal := AffineWireTree.combine t9794 l9794 goal solve9795 solve9796
theorem solve9793 : AffineWireTree.Solves t9793 goal := AffineWireTree.combine t9793 l9793 goal solve9794 solve9797
theorem solve9792 : AffineWireTree.Solves t9792 goal := AffineWireTree.combine t9792 l9792 goal solve9793 solve9800
theorem solve9791 : AffineWireTree.Solves t9791 goal := AffineWireTree.combine t9791 l9791 goal solve9792 solve9803
theorem solve9790 : AffineWireTree.Solves t9790 goal := AffineWireTree.combine t9790 l9790 goal solve9791 solve9806
theorem solve9789 : AffineWireTree.Solves t9789 goal := N9789.conclusion
theorem solve9788 : AffineWireTree.Solves t9788 goal := N9788.conclusion
theorem solve9787 : AffineWireTree.Solves t9787 goal := N9787.conclusion
theorem solve9786 : AffineWireTree.Solves t9786 goal := N9786.conclusion
theorem solve9785 : AffineWireTree.Solves t9785 goal := AffineWireTree.combine t9785 l9785 goal solve9786 solve9787
theorem solve9784 : AffineWireTree.Solves t9784 goal := N9784.conclusion
theorem solve9783 : AffineWireTree.Solves t9783 goal := N9783.conclusion
theorem solve9782 : AffineWireTree.Solves t9782 goal := AffineWireTree.combine t9782 l9782 goal solve9783 solve9784
theorem solve9781 : AffineWireTree.Solves t9781 goal := AffineWireTree.combine t9781 l9781 goal solve9782 solve9785
theorem solve9780 : AffineWireTree.Solves t9780 goal := AffineWireTree.combine t9780 l9780 goal solve9781 solve9788
theorem solve9779 : AffineWireTree.Solves t9779 goal := AffineWireTree.combine t9779 l9779 goal solve9780 solve9789
theorem solve9778 : AffineWireTree.Solves t9778 goal := N9778.conclusion
theorem solve9777 : AffineWireTree.Solves t9777 goal := AffineWireTree.combine t9777 l9777 goal solve9778 solve9779
theorem solve9776 : AffineWireTree.Solves t9776 goal := AffineWireTree.combine t9776 l9776 goal solve9777 solve9790
theorem solve9775 : AffineWireTree.Solves t9775 goal := N9775.conclusion
theorem solve9774 : AffineWireTree.Solves t9774 goal := N9774.conclusion
theorem solve9773 : AffineWireTree.Solves t9773 goal := AffineWireTree.combine t9773 l9773 goal solve9774 solve9775
theorem solve9772 : AffineWireTree.Solves t9772 goal := N9772.conclusion
theorem solve9771 : AffineWireTree.Solves t9771 goal := N9771.conclusion
theorem solve9770 : AffineWireTree.Solves t9770 goal := N9770.conclusion
theorem solve9769 : AffineWireTree.Solves t9769 goal := AffineWireTree.combine t9769 l9769 goal solve9770 solve9771
theorem solve9768 : AffineWireTree.Solves t9768 goal := AffineWireTree.combine t9768 l9768 goal solve9769 solve9772
theorem solve9767 : AffineWireTree.Solves t9767 goal := N9767.conclusion
theorem solve9766 : AffineWireTree.Solves t9766 goal := AffineWireTree.combine t9766 l9766 goal solve9767 solve9768
theorem solve9765 : AffineWireTree.Solves t9765 goal := N9765.conclusion
theorem solve9764 : AffineWireTree.Solves t9764 goal := N9764.conclusion
theorem solve9763 : AffineWireTree.Solves t9763 goal := AffineWireTree.combine t9763 l9763 goal solve9764 solve9765
theorem solve9762 : AffineWireTree.Solves t9762 goal := AffineWireTree.combine t9762 l9762 goal solve9763 solve9766
theorem solve9761 : AffineWireTree.Solves t9761 goal := AffineWireTree.combine t9761 l9761 goal solve9762 solve9773
theorem solve9760 : AffineWireTree.Solves t9760 goal := N9760.conclusion
theorem solve9759 : AffineWireTree.Solves t9759 goal := N9759.conclusion
theorem solve9758 : AffineWireTree.Solves t9758 goal := N9758.conclusion
theorem solve9757 : AffineWireTree.Solves t9757 goal := AffineWireTree.combine t9757 l9757 goal solve9758 solve9759
theorem solve9756 : AffineWireTree.Solves t9756 goal := AffineWireTree.combine t9756 l9756 goal solve9757 solve9760
theorem solve9755 : AffineWireTree.Solves t9755 goal := N9755.conclusion
theorem solve9754 : AffineWireTree.Solves t9754 goal := N9754.conclusion
theorem solve9753 : AffineWireTree.Solves t9753 goal := N9753.conclusion
theorem solve9752 : AffineWireTree.Solves t9752 goal := N9752.conclusion
theorem solve9751 : AffineWireTree.Solves t9751 goal := N9751.conclusion
theorem solve9750 : AffineWireTree.Solves t9750 goal := AffineWireTree.combine t9750 l9750 goal solve9751 solve9752
theorem solve9749 : AffineWireTree.Solves t9749 goal := N9749.conclusion
theorem solve9748 : AffineWireTree.Solves t9748 goal := AffineWireTree.combine t9748 l9748 goal solve9749 solve9750
theorem solve9747 : AffineWireTree.Solves t9747 goal := AffineWireTree.combine t9747 l9747 goal solve9748 solve9753
theorem solve9746 : AffineWireTree.Solves t9746 goal := N9746.conclusion
theorem solve9745 : AffineWireTree.Solves t9745 goal := N9745.conclusion
theorem solve9744 : AffineWireTree.Solves t9744 goal := AffineWireTree.combine t9744 l9744 goal solve9745 solve9746
theorem solve9743 : AffineWireTree.Solves t9743 goal := N9743.conclusion
theorem solve9742 : AffineWireTree.Solves t9742 goal := AffineWireTree.combine t9742 l9742 goal solve9743 solve9744
theorem solve9741 : AffineWireTree.Solves t9741 goal := AffineWireTree.combine t9741 l9741 goal solve9742 solve9747
theorem solve9740 : AffineWireTree.Solves t9740 goal := AffineWireTree.combine t9740 l9740 goal solve9741 solve9754
theorem solve9739 : AffineWireTree.Solves t9739 goal := N9739.conclusion
theorem solve9738 : AffineWireTree.Solves t9738 goal := N9738.conclusion
theorem solve9737 : AffineWireTree.Solves t9737 goal := AffineWireTree.combine t9737 l9737 goal solve9738 solve9739
theorem solve9736 : AffineWireTree.Solves t9736 goal := AffineWireTree.combine t9736 l9736 goal solve9737 solve9740
theorem solve9735 : AffineWireTree.Solves t9735 goal := N9735.conclusion
theorem solve9734 : AffineWireTree.Solves t9734 goal := AffineWireTree.combine t9734 l9734 goal solve9735 solve9736
theorem solve9733 : AffineWireTree.Solves t9733 goal := AffineWireTree.combine t9733 l9733 goal solve9734 solve9755
theorem solve9732 : AffineWireTree.Solves t9732 goal := AffineWireTree.combine t9732 l9732 goal solve9733 solve9756
theorem solve9731 : AffineWireTree.Solves t9731 goal := AffineWireTree.combine t9731 l9731 goal solve9732 solve9761
theorem solve9730 : AffineWireTree.Solves t9730 goal := AffineWireTree.combine t9730 l9730 goal solve9731 solve9776
theorem solve9729 : AffineWireTree.Solves t9729 goal := AffineWireTree.combine t9729 l9729 goal solve9730 solve9807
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
    have v8832 : Valid t8832 x := by
      refine push_valid 38 t0 ⟨negLinear l0, true⟩ x v0 ?_
      change 0 < evalLinear (negLinear l0) x
      rw [evalLinear_neg, e0]
      exact neg_pos.mpr (hneg 2364 (by decide))
    have e8832 : evalLinear l8832 x = signedMass w 5771 := eval_mask w 5771 l8832 (by decide +kernel)
    have v8833 : Valid t8833 x := by
      refine push_valid 38 t8832 ⟨l8832, false⟩ x v8832 ?_
      change 0 ≤ evalLinear l8832 x
      rw [e8832]
      exact hpos 5771 (by decide)
    have e8833 : evalLinear l8833 x = signedMass w 4793 := eval_mask w 4793 l8833 (by decide +kernel)
    have v8834 : Valid t8834 x := by
      refine push_valid 38 t8833 ⟨l8833, false⟩ x v8833 ?_
      change 0 ≤ evalLinear l8833 x
      rw [e8833]
      exact hpos 4793 (by decide)
    have e8834 : evalLinear l8834 x = signedMass w 3271 := eval_mask w 3271 l8834 (by decide +kernel)
    have v8835 : Valid t8835 x := by
      refine push_valid 38 t8834 ⟨l8834, false⟩ x v8834 ?_
      change 0 ≤ evalLinear l8834 x
      rw [e8834]
      exact hpos 3271 (by decide)
    have e8835 : evalLinear l8835 x = signedMass w 4665 := eval_mask w 4665 l8835 (by decide +kernel)
    have v9031 : Valid t9031 x := by
      refine push_valid 38 t8835 ⟨negLinear l8835, true⟩ x v8835 ?_
      change 0 < evalLinear (negLinear l8835) x
      rw [evalLinear_neg, e8835]
      exact neg_pos.mpr (hneg 4665 (by decide))
    have e9031 : evalLinear l9031 x = signedMass w 7512 := eval_mask w 7512 l9031 (by decide +kernel)
    have v9703 : Valid t9703 x := by
      refine push_valid 38 t9031 ⟨negLinear l9031, true⟩ x v9031 ?_
      change 0 < evalLinear (negLinear l9031) x
      rw [evalLinear_neg, e9031]
      exact neg_pos.mpr (hneg 7512 (by decide))
    have e9703 : evalLinear l9703 x = signedMass w 3270 := eval_mask w 3270 l9703 (by decide +kernel)
    have v9704 : Valid t9704 x := by
      refine push_valid 38 t9703 ⟨l9703, false⟩ x v9703 ?_
      change 0 ≤ evalLinear l9703 x
      rw [e9703]
      exact hpos 3270 (by decide)
    have e9704 : evalLinear l9704 x = signedMass w 4792 := eval_mask w 4792 l9704 (by decide +kernel)
    have v9728 : Valid t9728 x := by
      refine push_valid 38 t9704 ⟨negLinear l9704, true⟩ x v9704 ?_
      change 0 < evalLinear (negLinear l9704) x
      rw [evalLinear_neg, e9704]
      exact neg_pos.mpr (hneg 4792 (by decide))
    have e9728 : evalLinear l9728 x = signedMass w 2365 := eval_mask w 2365 l9728 (by decide +kernel)
    have v9729 : Valid t9729 x := by
      refine push_valid 38 t9728 ⟨l9728, false⟩ x v9728 ?_
      change 0 ≤ evalLinear l9728 x
      rw [e9728]
      exact hpos 2365 (by decide)
    exact solve9729 x (fun j => hw.nonneg _) (weights_mass w hw) v9729
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 := W113Vega13.PhysicalCase.solution
