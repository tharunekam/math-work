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
def t9808 := AffineClosure.negative t9728 l9728
def l9808 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t9809 := AffineClosure.positive t9808 l9808
def l9809 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t9810 := AffineClosure.positive t9809 l9809
def l9810 : Linear 13 := ![-1,-1,1,-1,1,1,1,-1,1,-1,1,-1,-1]
def t9811 := AffineClosure.positive t9810 l9810
def l9811 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,-1,1]
def t9812 := AffineClosure.positive t9811 l9811
def l9812 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t9813 := AffineClosure.positive t9812 l9812
def l9813 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t9814 := AffineClosure.positive t9813 l9813
def t9815 := AffineClosure.negative t9813 l9813
def t9816 := AffineClosure.negative t9812 l9812
def t9817 := AffineClosure.negative t9811 l9811
def l9817 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t9818 := AffineClosure.positive t9817 l9817
def l9818 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t9819 := AffineClosure.positive t9818 l9818
def l9819 : Linear 13 := ![1,-1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t9820 := AffineClosure.positive t9819 l9819
def l9820 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t9821 := AffineClosure.positive t9820 l9820
def t9822 := AffineClosure.negative t9820 l9820
def t9823 := AffineClosure.negative t9819 l9819
def l9823 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t9824 := AffineClosure.positive t9823 l9823
def t9825 := AffineClosure.negative t9823 l9823
def t9826 := AffineClosure.negative t9818 l9818
def t9827 := AffineClosure.negative t9817 l9817
def t9828 := AffineClosure.negative t9810 l9810
def l9828 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t9829 := AffineClosure.positive t9828 l9828
def l9829 : Linear 13 := ![1,-1,-1,1,1,1,1,-1,1,1,-1,-1,-1]
def t9830 := AffineClosure.positive t9829 l9829
def t9831 := AffineClosure.negative t9829 l9829
def t9832 := AffineClosure.negative t9828 l9828
def l9832 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t9833 := AffineClosure.positive t9832 l9832
def t9834 := AffineClosure.negative t9832 l9832
def t9835 := AffineClosure.negative t9809 l9809
def l9835 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t9836 := AffineClosure.positive t9835 l9835
def l9836 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t9837 := AffineClosure.positive t9836 l9836
def t9838 := AffineClosure.negative t9836 l9836
def t9839 := AffineClosure.negative t9835 l9835
def l9839 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t9840 := AffineClosure.positive t9839 l9839
def t9841 := AffineClosure.negative t9839 l9839
def t9842 := AffineClosure.negative t9808 l9808
def l9842 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,-1,-1,1]
def t9843 := AffineClosure.positive t9842 l9842
def l9843 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,-1,1]
def t9844 := AffineClosure.positive t9843 l9843
def l9844 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,1]
def t9845 := AffineClosure.positive t9844 l9844
def l9845 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t9846 := AffineClosure.positive t9845 l9845
def t9847 := AffineClosure.negative t9845 l9845
def t9848 := AffineClosure.negative t9844 l9844
def l9848 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t9849 := AffineClosure.positive t9848 l9848
def l9849 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,1,1]
def t9850 := AffineClosure.positive t9849 l9849
def t9851 := AffineClosure.negative t9849 l9849
def l9851 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t9852 := AffineClosure.positive t9851 l9851
def t9853 := AffineClosure.negative t9851 l9851
def t9854 := AffineClosure.negative t9848 l9848
def t9855 := AffineClosure.negative t9843 l9843
def t9856 := AffineClosure.negative t9842 l9842
def l9856 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t9857 := AffineClosure.positive t9856 l9856
def l9857 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t9858 := AffineClosure.positive t9857 l9857
def l9858 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,-1]
def t9859 := AffineClosure.positive t9858 l9858
def l9859 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t9860 := AffineClosure.positive t9859 l9859
def l9860 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t9861 := AffineClosure.positive t9860 l9860
def t9862 := AffineClosure.negative t9860 l9860
def t9863 := AffineClosure.negative t9859 l9859
def t9864 := AffineClosure.negative t9858 l9858
def l9864 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t9865 := AffineClosure.positive t9864 l9864
def t9866 := AffineClosure.negative t9864 l9864
def l9866 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t9867 := AffineClosure.positive t9866 l9866
def t9868 := AffineClosure.negative t9866 l9866
def t9869 := AffineClosure.negative t9857 l9857
def l9869 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t9870 := AffineClosure.positive t9869 l9869
def l9870 : Linear 13 := ![-1,1,1,1,1,-1,-1,1,-1,-1,1,-1,1]
def t9871 := AffineClosure.positive t9870 l9870
def l9871 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t9872 := AffineClosure.positive t9871 l9871
def t9873 := AffineClosure.negative t9871 l9871
def t9874 := AffineClosure.negative t9870 l9870
def l9874 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,1,1]
def t9875 := AffineClosure.positive t9874 l9874
def t9876 := AffineClosure.negative t9874 l9874
def l9876 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t9877 := AffineClosure.positive t9876 l9876
def t9878 := AffineClosure.negative t9876 l9876
def t9879 := AffineClosure.negative t9869 l9869
def t9880 := AffineClosure.negative t9856 l9856
end W113Vega13.C00

namespace W113Vega13.C00.N9814
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9814
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9814.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x37d9c90d23e6ca0f10b5a,0x1010010000211,[.raw 2 0x1df7ff5 21 0x13902053105300220021d0218021202110a030a11]⟩,⟨2,0x22471a9dc05c5eaa8e336,0x1020010000111,[.raw 2 0x1ff7fd5 23 0x13902053305310a220220021d021c021802120a030a13]⟩,⟨2,0x1ea290b72c7721ae56cda,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,0x1a2568de323ecadcdd2fe,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x10640ac14a5f8b07c1ea4,0x1021010001011,[.raw 2 0x1f77f75 8 0x12c020136020b04]⟩,⟨2,0x15b21663a29d41f541f24,0x120010001111,[.raw 2 0x37f7f55 21 0x13802053905360a330a220220021d021804120a11]⟩,⟨2,0x1bbc0c9ca94fe0ed48f92,0x110120000110,[.raw 2 0x35dffd7 8 0x13402012d020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9814.length) := [(0xc31a16b74c7b915f7530,1,17),(0x22825999ec6a79d10c8c0,3,38),(0x1db4ce63a5a508eee351c,4,26),(0x45bc63211f5f54554b4c0,4,33),(0x1b6b77c149c52a5245c68,13,26),(0x72d58ac43caaf3b17c14,13,44),(0x3771be14d711e160ed0e8,14,36),(0x1b0dc1cbee1ee2a966b94,15,56),(0x83f347da0c20439c0dde,16,48),(0xc64bb3299018363676ee,16,56),(0x1dc46cb11bf42bf25a798,17,17),(0x31c6792304d22ff312ac8,17,19),(0x2668a192086fc65f5cac,17,39),(0xf0f376b78ce5fdbae13a,17,51),(0x73944b79a5c9928968bf2,17,52),(0x28ff922db421a350ace5c,18,52),(0xb07b297073ccc41477a2c,18,55),(0x10ee69937332f304aef8,19,19),(0x1fee70b9d8394063f38fc,19,26),(0x2dfc6572b0b6d4c74050,19,33),(0x2ceca16a0204a5dc3690e,19,49),(0xa6331e7adcc2f0ee9fb4,19,53),(0x3e2a603cf9342718d6fd4,19,57),(0x281651623559743d94fc,20,24),(0x15219c37068e954353daa,20,45),(0x3cb2de44a37003c16b7b6,20,49),(0x3300ea15c35b16230d80,21,29),(0x4fdcfde0270184b4b9c,22,24),(0x21d46908e062d1d3549ac,22,52),(0x197ec254443dfb08a7290,23,55),(0x1da6b9187a8c33e1bcfb4,24,24),(0x176add3f0a2a553954c98,24,32),(0xcee526144c7c794e30,24,42),(0x1d2ba97191a117cdd41d6,24,50),(0x80771da84447893ea472,24,54),(0x14db00bdcc1bfccdf982a,24,57),(0x1ae0f8dac519d6c2a27a0,25,32),(0x3039755bd36d92b5a87c8,25,35),(0x4a1adb7ba2e13e5bcb51e,25,44),(0x22179702ad6784b90eea4,25,51),(0x2654d444f88b09ce32196,25,55),(0x1670c763cc474385c6fe6,25,57),(0x7e05712f6a05fef52098,26,26),(0xcb9701885eae8c2f1adc8,26,35),(0x43093c5779c4ecd7deb60,26,51),(0x3b7f9406fd51c3d94708,27,29),(0x806f4ad66beaef01a88ec,27,34),(0x34021f524f1061c87a194,27,51),(0x2319e7014f6ec7b7bd904,28,29),(0xe904d6757db9fc8e94dc,28,34),(0x6ace7fc0afa1a101719e,28,51),(0x2b8bddcd306c7e3678024,29,32),(0x27bbaf025233125c9cfa,29,38),(0x84fda1faf89bb88ac4,29,40),(0x2a6542db0c960cf26698,29,41),(0x215f3d7a4f064ea731c6,29,42),(0x14d198f6e24f5ee6a403c,29,46),(0x1e61c6e67a86b4568a5f0,29,48),(0x441f34d7ee8a97eac8aa8,30,32),(0xf1083484c5d1dc484988,30,35),(0x917811bc7d3381107138,31,34),(0x561de43fa039b3de138e0,31,51),(0x5a72d402a587b07804106,31,57),(0x236a0b9b2a688ee126f34,32,32),(0x900bf58c4c6eb95fecf26,32,45),(0x299ac27561939982ecfba,32,48),(0x29010663255395c387db0,32,49),(0x341865268092ec9d5de2e,32,51),(0x928ae233688e6e2399488,33,52),(0x1b3d5812a2e819a2fecea,34,48),(0x24a87b4785fd90f2dbb0,35,39),(0x8b68123d378aebb52e94,36,40),(0xc974c491059ca6514eb0,36,42),(0x4a1f6a08fd4ec156dfee,38,48),(0x92c07b57e8a92c60d12a,38,51),(0x24b6035bcaa2b56d9c85,39,48),(0xcf859c69d2a17d113cb,40,45),(0x38ea636e7a6667932c21,40,48),(0x80025acf4dd85b3ee571,41,45),(0x55cf08cc1bb1af55e3c8,41,48),(0x1112ffd2619c3386ded11,42,52),(0x7a25e83e7ece28c45c610,46,51),(0xa9efd8a0cdb77e801989c,48,51),(0x3447324291c248e48563,55,55),(0x7f3e31eeaf9271c070e48,57,57)]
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
theorem conclusion : AffineWireTree.Solves t9814 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9814

namespace W113Vega13.C00.N9815
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9815
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9815.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x1825b0c67351032064,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13502013902]⟩,⟨2,0x56af28a970b43f730,0x1010010200111,[.raw 2 0x1df7fd5 25 0x2837193623350f301e240a233c22041a0a1606114b15013902]⟩,⟨2,0x140d16808c5de07a68,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,0x8903b29d58387e758,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013202]⟩,⟨2,0xc901e93973f889310,0x1021010001011,[.raw 2 0x1f77f75 8 0x12c020136020b04]⟩,⟨2,0x52828bb697a1209fc,0x1110020000111,[.raw 2 0x15fffd5 19 0x1350219390a38143705360530021d08180f0f]⟩,⟨2,0x4b03a564b6aff2e50,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9815.length) := [(0x1fb44a8cfec84f34,1,33),(0x1652eefe8770b13994,4,26),(0x1ad25bcae1fc6e2fc0,4,33),(0x2d21e7e329947dcbd4,12,33),(0xd5e83034deaa4dbbe,13,44),(0x177c147c340a910d0,14,18),(0x173f3fcd749b941e8,14,19),(0xe4005a5ccc6a43a8,14,36),(0x149068ce271a1f8944,14,51),(0x51f07bb1f21103cf78,14,52),(0x4d81b4c756de267d4,15,44),(0x1cb510e854837fabe6,15,56),(0xdb96dd307a577a08,16,24),(0xffdfb3b8f4a69492a,16,48),(0x1baea7861561e42aa,16,49),(0x123a7917f2c63c5410,16,55),(0x2ddf4009b95e25afc,17,17),(0xa2fb5d2921fae586c,17,19),(0xe9b5f9f3b27c15010,17,52),(0x8034684e64d451fc4,18,18),(0x1897866cbf63aee60,18,29),(0x260ef93cf6df553fde,18,48),(0x1f8e1bb4a96dfdbd96,18,51),(0x1178200444ac5bfec,18,55),(0x26fe90b107e71a4dc,19,24),(0xa3a1b9fe7b305c91c,19,33),(0x3222f6b3b6e978ab50,19,53),(0x11ccef1753debf36e4,20,24),(0x2fd2ad291560c1f40,21,55),(0x203d79b3337c571ca2,22,49),(0x39ba615c744cb1e50,22,52),(0x14aa9634c811ac361e,23,55),(0x395c0ce87e26b9df0,24,34),(0x2082d6a1ab747607ce,24,50),(0x19980ce88cd99026be,24,53),(0x752830478f5417144,24,54),(0x437440d06b3276fac,25,32),(0x348a8b921f7f0967f0,25,35),(0xc25152fe25c97a7b6,25,44),(0xd837eef1661137e98,25,53),(0x13044d952a90caae4a,25,54),(0x390a56dfe891f6de4,26,26),(0x2d10fcd8154c620bb4,26,34),(0x2a70bfdf55e23fe0e0,26,35),(0x37cb9819b7dc5b4aca,26,51),(0x20a1d3d440c4ebefaa,26,53),(0x160edc008b300c365c,28,29),(0x6142de6f3bf3150,29,29),(0x29c078ba87c2cdc30,29,32),(0x3c6d3a99a42de225da,29,48),(0x13673c5020216b43e,29,53),(0x12bc147d6bdf5ab1ca,29,54),(0xc4bfc52278a46d7e8,30,54),(0xf5622efb5505abbe4,31,34),(0x17531673657730c58e,31,53),(0x1f385cc7fe16ff3604,32,32),(0x1efa26d4300259fe02,32,44),(0x28e770adca6d22d434,32,48),(0x1009ac6afc6f72eb64,32,52),(0x10d46d4e7e8b6b478e,32,56),(0x3860c51d088c275b54,32,57),(0x13fb77566e3d2bf84,33,33),(0x1245757f864b1ad358,33,51),(0xe9df3ef31e218f22e,33,53),(0x2c2ca8271c46e49a,33,54),(0x25d6e9437a14a5d158,33,55),(0x580aa10b0ee235124,34,40),(0x2904b4ed9e695abd24,34,45),(0x682749ca676332f97e,34,48),(0x766fa5fecc31865992,34,56),(0x33c22f2ce8d815c62,36,38),(0xb37e00784d21127c,39,48),(0x57db546ceb358d75,39,55),(0x25dc30134ad68f474,40,44),(0xfab34b3408ab778d,40,45),(0x1a6761d24fb72d99c,40,48),(0x5a00cbd7cb50aaf18,40,55),(0x26a9c1e00009e4802,42,55),(0x45bf5c96ae3b030f2f,44,49),(0x9f26300dce021d456,44,53),(0x59d02e77e9537c4946,48,51),(0x1cf4696fdbc0e17f45,50,51),(0x8c549f82166f6e2b2e,50,52),(0x680dd1670fe8846de4,52,54),(0xa3418d3c9f1e395aa,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t9815 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9815

namespace W113Vega13.C00.N9816
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9816
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9816.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x85dc3a882732a7401e,0x2110010000111,[.raw 2 0x35f7fd5 8 0x135020138020304]⟩,⟨2,0x32f94b71e1dff8a614,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013802]⟩,⟨2,0x450b7cb602291cb9ac,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013202]⟩,⟨2,0x19951b22b083f7a354,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020138020304]⟩,⟨2,0x9c5fc9c178b75176a2,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x845acad3b670caccc8,0x110210001111,[.raw 2 0x35f7f55 12 0x1340132012d020308013802]⟩,⟨2,0xa3938555b362983a20,0x1021010001011,[.raw 2 0x1f77f75 36 0x12c0201af387d3602ac3519347d310196300429012801f0203c1d0a193218321204bf1b]⟩,⟨2,0x579ccec6842cb4c73c,0x1010012000011,[.raw 2 0x1df7ff5 21 0x13702053105300220021d0218021202110a030a11]⟩,⟨2,0x9a997e090b1ce82d26,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,0x2812c70d3652ddbeb6,0x1001210111000,[.raw 2 0x1f7757f 12 0x1380134012d020308013202]⟩,⟨2,0x199630b07961d4a7ca,0x110210001110,[.raw 2 0x35f7f57 12 0x13402030401380132012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9816.length) := [(0x3e56bff9bf3b78cab4,3,15),(0x49e4728c38a0c3c610,11,32),(0x651ecaf0ba3a4ef62c,13,33),(0x2b054faf508dbad79fc,13,35),(0x112063c9a9b36dc8518,13,44),(0x34726b4a959e17b836,13,53),(0x16698cc9d1c2fe34daa,14,44),(0x1da517dfaa8aa42e5de,14,52),(0x89656d32931637510c,15,33),(0x1531bd957bd8957ca0,15,35),(0x10070dc4dbf71ca603a,15,44),(0x80a2ce0a59de81590,16,32),(0x95fe13f92e6c91e830,16,35),(0xc7f818a2c89d564f32,16,53),(0x54d16bf723de309e7c,17,17),(0x4a1b83b71a9e22cffc,17,29),(0xbfb698968b36037868,17,51),(0x51b9ef0ad8406e95f6,17,52),(0x19125aeb88e905a36fe,17,56),(0xe4c781dfffdfb3e91c,18,29),(0x4d4d3313bfaf27138,18,32),(0x1454f5534e757613ce,18,51),(0x110a9e34b32fdffadce,18,53),(0x78f6aba74efb54d8d4,19,35),(0x1078e2f12eb51184934,19,53),(0x2644dda8d51d566b88e,22,49),(0x2adc7c7b0191178933e,22,52),(0xc71f73e2328fabdaa2,23,44),(0x1c2111e59725d7da660,23,55),(0x295b07583e8ea9eb5c,24,24),(0x2e1e23e4160a853f4c,24,33),(0x466fb22ada7a692dcc,24,36),(0x1c6d9cb547342ef6736,24,44),(0x5ee8ba9c18aeea85e8,24,48),(0x4ae69acb3d522d826a,24,52),(0x1c9c3630502bfc94f1a,25,44),(0x8bc99a96fe5fd82130,25,54),(0x23ce30a326af4f592,25,55),(0x4afa01d54aae82cf48,26,26),(0x1badc59c1ec4c8e4878,26,34),(0x344f49f05216e7eaa20,26,35),(0x7069277566ce7999aa,26,44),(0x9d253c4e18cc298182,26,51),(0x143abcfc7b4954c4cc2,26,53),(0x12cbc83005759d15f6,26,54),(0x24ba96e8151e9de7fc,28,45),(0xb1b0c3e69a5167f480,29,29),(0x1b7009f38d3b8579028,29,48),(0x30b37682d2991224684,29,53),(0x20d56d9c6a574a99956,29,54),(0xc8a106d78d88214c10,30,32),(0x29c389e1db44f71b6a,30,55),(0xb9f7aeed83b6605d46,31,49),(0x1e65dfa310a515addfa,31,52),(0x90ed8d8101958dea68,31,55),(0x67e2c6dfbe6bbb9848,32,32),(0x292467ef93b975422c2,32,45),(0x3459955ba4abf831e8,32,49),(0x10f7c9874c296cf952,32,52),(0xb2ea95fabce41bdbac,33,34),(0x255ec1f920fca63338,33,35),(0xc1a27faa2732214ae8,33,49),(0x512f3a4ce4df980a1e,33,53),(0x3033ca83f80847d7f4,34,38),(0x2587cff03a49d20516,34,40),(0x2bbc9fdeb29c4798b0,36,38),(0x1c2e3028a7e1eaa9fb,38,48),(0xa933f0f6ae9479ae7,39,53),(0x568dd183a41aa0c13,39,55),(0xc4506ed4fd426dab8,39,56),(0x27ff1bb190d9f734fc,40,44),(0xb2754fc8f39998b7a,40,45),(0x1cc0b566da4d033ab2,40,55),(0x2e504cdbccf6d268b2,41,48),(0xbedc8f56fa6b2e895,42,48),(0x88ac002aaf78e25757,44,53),(0x10ebbb818a3e7663e2,48,54),(0x4e481e91cf5dcc3e86,48,56),(0x1e3881cf28879baf9ea,50,52),(0x2821a70ffb43b950192,52,54),(0x14f34091c10c6ad0437,53,53)]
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
theorem conclusion : AffineWireTree.Solves t9816 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9816

namespace W113Vega13.C00.N9821
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9821
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9821.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x24ef7a408340b3783b2a2,0x110020000111,[.raw 2 0x35fffd5 31 0x13b020a373733193101283c240a20081e081d141924180c17121264037d1b]⟩,⟨2,0x503b4665f0e13f307e320,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,0x10ae17dbc4e6fc2f409b4,0x12011000011,[.raw 2 0x3df5ff5 8 0x139020137020c04]⟩,⟨2,0x2343bf7ec86b152483502,0x11021000011,[.raw 2 0x3d7dff5 14 0x1390201370131012d0224020c0a]⟩,⟨2,0x422da99e98a37c54c5c18,0x120010000111,[.raw 2 0x37f7fd5 19 0x13b02053605330a2c04200218021302120a0f]⟩,⟨2,0xf3f974b65fe4e7dff594,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x503c6c715a5bfd8ea12c,0x1001010211001,[.raw 2 0x1f77d7d 14 0x12d02013701330132022402230a]⟩,⟨2,0xe8f548a1b00be9a2e1da,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013202]⟩,⟨2,0x405f29702d7eccead7f38,0x1021010001011,[.raw 2 0x1f77f75 23 0x12c02053b0f36053405310a22022004120211020d1413]⟩,⟨2,0x7aa76f102648ef20f6c2,0x1001210111000,[.raw 2 0x1f7757f 12 0x1370133012d022408013202]⟩,⟨2,0x7ae702dd7bdc3d6b055a,0x110201000111,[.raw 2 0x35fdfd5 12 0x1320201370133012d022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9821.length) := [(0x79e445385f7e730daf7c8,1,17),(0x448dfd8ac39b4a05a7dec,1,26),(0x11866098f9c8b5f7c41b92,1,53),(0x27c2a0229f5d4ba67cb0,12,26),(0x60b71162b568fef7ddf04,12,33),(0x475f76e91e4aec76b356,12,39),(0x490ee924081edc8d3af98,13,34),(0xe92ea692070a7f45059c,13,35),(0x7e9b95ecaa4b3ed764aa2,13,44),(0x126874e81d05ba7373514,14,19),(0x17d94ec42c5711fe8a5b0,14,44),(0x2bc6ef8154d69ba79401c,15,33),(0x6d241fd3473dc6496895c,15,35),(0x418532905aea8bffcb64,16,26),(0x258f788c452e97030aefc,16,33),(0x39cf05a28243411ec9920,17,19),(0x1316376312ae0aef2821c,17,29),(0x5c56e6709aec582f61e36,17,51),(0x4c378332858f4a7d678e8,17,52),(0x22c680a64214297ccfc68,17,55),(0x1fe571d0a959ba16492d0,18,18),(0x9bdb4baa1762755c82b00,18,57),(0x1d28b0e6727b3246b325c,18,58),(0x1c829559fb5ab45faa764,19,26),(0x9eb896b4e27c33c1e198,19,33),(0x6b18b6a8f698e5eb19bf6,19,53),(0x2ae067f86c4f71085f3a2,19,56),(0x37be16542b77af91b254,19,58),(0x108156baf8a48e544b550,19,59),(0xf70a3083292a0b61c4188,21,36),(0x89419d3a82b91dfc94540,21,51),(0x357b6c576c4921cd50f28,22,49),(0x9662077916d2498244344,23,36),(0x4b8f513a0f2da6c855f98,23,51),(0x312028eab5054d435172c,24,24),(0x7d7250691dea4368fca4,24,29),(0x5dd5c3386d8f066a82d7e,24,51),(0x3650d071c124b0215390,24,55),(0x972485ffbb94774879574,25,29),(0x1cd98eb389f33da859174,25,32),(0x13baca813d02a8125b129c,25,35),(0xb5282c426fd2d9af47884,25,44),(0x468e03c53073a9b0f7508,25,54),(0x37d5bab89b05d45705260,26,34),(0xa9251f04261152eaeeff0,26,35),(0x2b77fc3e94fc70c78ab04,26,51),(0x8c1b58117c35817eabec,27,29),(0x1744306f97ccd4f033c34,29,29),(0x54b7adb2509651fe2b694,29,54),(0x9b09b8cd9a11f17572dec,29,58),(0x1cdb1bbff55715557a29e,29,59),(0x4212d0cdf60e802c719cc,30,34),(0x3ad463c00406a113d8b84,30,35),(0x3e3ec329a44908c920fc0,30,54),(0xe8b2cb9c00f012e94218,31,34),(0xbf38e6bb9493919c79090,31,51),(0x47077454d4bdc9f7fa08a,31,54),(0x103e88b52f2455f1fad6c,32,32),(0x2ed91e0e7c23f49824a14,32,33),(0xa0d9f14ce3401ce29a34,32,49),(0xa3db6473701e92cae0ea,33,53),(0x10af5a641ef7c8e0da680,34,38),(0x912cb0ab1cc36c703cfc,34,40),(0x157d8f939a0606ff419ae,35,40),(0x2ef09ccc59ade1cce4c26,36,40),(0xc3b8288a496400d8c836,38,44),(0x1c9b3d6bc26cc8c6284,39,53),(0xd39c3b763e82f28cf98,39,58),(0x7af755b01d5318e54ba0,40,44),(0x4399ba18758da390a5eb,41,48),(0x1b5c060ba7828ae5f717,42,48),(0x611bfe0e96be8efa214e,42,55),(0x10e5e25f40f5c35cbf5377,44,53),(0x3cca736b2562a167d0c70,48,52),(0x3389b5ef47cc0d5a13302,49,54),(0x287b937e93e03ee57eaa56,50,52),(0x5bfd081e77294f4f92aea,52,54),(0x8c78a91bcca8d5574b44e,52,55),(0xe49b4b876a643fcb761bf,52,56),(0xc824dd2049451972beac8,53,55),(0x368d89d6d2c367f9de55a,54,55)]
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
theorem conclusion : AffineWireTree.Solves t9821 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9821

namespace W113Vega13.C00.N9822
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9822
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9822.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x62ab527ee6973e2276,0x12011000011,[.raw 2 0x3df5ff5 8 0x139020137020c04]⟩,⟨2,0xefcd3e2cd5c77cbc4c4,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013b02]⟩,⟨2,0x617b86c3335fb907c1c,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13502013b02]⟩,⟨2,0x7a9c101750bcea37c00,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013202]⟩,⟨2,0x98cb156dda17128505e,0x11021000011,[.raw 2 0x3d7dff5 14 0x1390201370131012d0224020c0a]⟩,⟨2,0x76a04f2e364a093f952,0x1021010001011,[.raw 2 0x1f77f75 23 0x12c0205371436053505340a310a2202200612020d1913]⟩,⟨2,0x2ff1ce8621240ce819a,0x1120010000111,[.raw 2 0x17f7fd5 19 0x135020a3b0a39052c0a220620021d02180f0f]⟩,⟨2,0x146f865ede6ba3e4b576,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,0x82624edc90c2631f03e,0x1001210111000,[.raw 2 0x1f7757f 10 0x13b0134012d06013202]⟩,⟨2,0x1bd6e8d7897ccee1c9e,0x110201000111,[.raw 2 0x35fdfd5 10 0x13202013b0134012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9822.length) := [(0x37b4bd127a2fd0d0a08,1,17),(0x3aa4ece4a81bca7f31d8,1,33),(0x13a7fa92a1bb28d7f9c4,4,33),(0x2b9acc115b1509f5556,13,44),(0xde779d135f0e44277a8,14,29),(0x2585755d67276d8a9a2,14,51),(0x15be398190ecad27ddaa,14,52),(0x1973376fe685ea889e80,15,44),(0x153093c20bb036686306,16,53),(0x1cd92254fb94ad46d04,17,29),(0x198e8ad59455376cdcb0,17,34),(0x255deebd389ed81b2ad6,17,51),(0x78a70b0b691c5126c08,18,29),(0xc4d649bf4cf206fdfe0,18,34),(0xfcc0e8d29b584bb684,19,19),(0x30f76fdfbc08ebaaee4,19,29),(0x94942d8447262670b7a,19,55),(0xdc066d3ebde82b59a1e,19,56),(0x1289828b39278e642a74,21,36),(0x62e8df0248ae2887540,21,51),(0x3684364bf41a836d3c,22,36),(0x26e8d513c2d73c565102,22,49),(0x10ee048f8b390a85532,22,53),(0x2ab2904212789a6415c,23,51),(0x3702f88437e4e57395c,24,51),(0x1646f620a7aad6bc8dfa,24,52),(0x76e6be7ae18d22d8fa4,25,29),(0x50581c1a86cc944f6c,25,32),(0x46e29d7a066a9ac3644,25,34),(0x4a7e0cee3dbc631be6b4,25,35),(0x23a7caa1e3fb13e9e3b2,25,44),(0x299ba4009770d61c460,25,54),(0x4e8ae3c211ab7123138,25,58),(0x3bb15b3ab9de81f432dc,26,34),(0x424261378a4d462f1350,26,35),(0x288f249201cf50d84520,26,51),(0x1c6de6a04e549c890238,26,53),(0x74b2219da102942916c,26,55),(0x43487f5aebe72c4ac6c,27,52),(0x1bb0a9890bc4c7e8d9b0,28,35),(0x28d44ed7f4033a8876c4,28,36),(0x5085ff1d648448771c2,29,48),(0xa00df34f04018d0a9dc,29,50),(0xafb1cb51c3b8a61deec,29,53),(0xc1a9b706933f0036604,29,54),(0xaa87ae34c3d60ddb0e4,30,34),(0x5ac38a8cf3a95b2cf28,30,35),(0x1cc9958f07b0cba4c2,30,54),(0x8577436f80f42bea178,31,34),(0xae3783f1cc6cdb027b8,31,36),(0x157db25b62960b62e8e2,31,51),(0x156485535d79110b4c00,32,33),(0x19ffb89b92c4c30acae8,32,35),(0x19ebee3b10a29659964c,33,34),(0x57684e8d440bc593a84,33,51),(0x3afadb5ee93340f47d2,33,52),(0x1bf3902b4d11c1c5ef64,33,53),(0x8181c49f30a3aba244a,34,38),(0x79e699450e8da6c9f28,35,40),(0x23ff116ed783f9a2312,35,41),(0x2ebdb810a7adfdcff8,36,39),(0x62153775d64f8c468cc,36,40),(0x1086c47e5b264fcf630,36,42),(0x181f8d288d92bc4fc08,39,53),(0x266b315dbacb4c31e4b,40,44),(0x25e83317100c5399c33,40,57),(0xc636525fbd7e6ac904,40,58),(0x3fab758a8d745050b7f1,44,45),(0x284f3a7fe1a7d0c2abb,44,49),(0x842c9fb109a94aaccc5,44,53),(0x28e104b0122d5f25366,45,58),(0x3d21c7cd9371d1cc3ea7,48,52),(0x4cad7d46d955685ffbe,48,54),(0x2edde1a6512864459616,49,52),(0x81234a9dbadde486033a,52,54),(0x2ab3eee47b6001f68fc7,52,56),(0x3e1b597258e9ba85e77a,52,58),(0x2f49660f39c07e3ec13f,53,53),(0x54aba7734fe855c46406,53,55),(0x35fb697d5fd75f158fac,55,55),(0x21ca8a5082e0524d14ef,57,57),(0x1cdf1b3946624a4f4e1f,59,59)]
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
theorem conclusion : AffineWireTree.Solves t9822 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9822

namespace W113Vega13.C00.N9824
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9824
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9824.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x84ddbdc33ece0,0x12011000011,[.raw 2 0x3df5ff5 8 0x139020137020c04]⟩,⟨2,0x1138a86f2c5ce8,0x11021000011,[.raw 2 0x3d7dff5 27 0x13902053a0a370a350f310f2d2824021802120411020f0a031917]⟩,⟨2,0x9a243d3d6e710,0x110101002110,[.raw 2 0x35ddfd7 6 0x13b02012d02]⟩,⟨2,0x3db0121e36088,0x1021010001011,[.raw 2 0x1f77f75 34 0x12c02193a01963702f73601af35193401c8310429012832223c200a1d5a12048d19]⟩,⟨2,0xc458459ee0848,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013202]⟩,⟨2,0x54a7452d5dfc0,0x1010200111,[.raw 2 0x3f77fd5 19 0x13002053a05350533052c0a24062004120a0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9824.length) := [(0x2d1e49ed927110,12,29),(0x44df4380eb28a4,12,44),(0x2ebfcfc5507e94,12,59),(0x5761d7d691444,15,44),(0x2dd5596cf46a,15,53),(0x3ffaa85875298,17,29),(0x78cc9969ac240,17,44),(0xdf2506e05e90c,17,48),(0x10217d2898dae2,17,53),(0x2765f25d895134,17,58),(0x1f7eb8a6e3338c,17,59),(0x9af401991ba10,18,18),(0xab1de91e2e8f8,18,24),(0x3697591f0bdb0,18,34),(0xb67cec8850dc,18,40),(0x41c5a9ed3754,18,42),(0xa953478a526ec,18,48),(0x14c2f848438380,18,51),(0x1b859f6d330088,18,52),(0x604cdcaa7a880,18,53),(0x5a427a7c5cc7c,18,55),(0xf6d1a9dfae9dc,19,48),(0x496617976c30a,19,53),(0xd37b246a71e8e,22,53),(0xdd4e626bf33f0,23,44),(0x619b0660d8190,24,34),(0x16ad0db805210,24,44),(0x8cd74bf1a08f6,24,53),(0x54e1097351b78,25,29),(0x3c36187e286c8,25,44),(0x1b73b9c2839068,25,50),(0x28a06ba4adab0,25,51),(0x8dd5c70a1f060,26,34),(0x8ff7ba971a854,26,44),(0xb288f06c8c364,26,53),(0x3a1e9a9bd280,29,29),(0x65dc1249f3230,29,33),(0x19cb9bf4254a70,29,35),(0x1b161523b49bb4,29,50),(0xed5384559d9c,29,54),(0x4782c02326720,29,56),(0x3f753038e4d78,29,58),(0xed063c4b9b48,31,34),(0x453f9a5ad1fac8,32,35),(0x74cd5e7b7372d0,32,36),(0x232fc08aeef398,33,35),(0x19b86c09ed37c,33,44),(0x86e749b9f7fbe,33,53),(0x4998ea16a5be4,33,59),(0x1a7c911cae1a138,34,36),(0x2331b5a497281b8,34,45),(0x20605769021778,34,48),(0x122eda4d14f1aa0,34,49),(0x1404c16f63f878,34,58),(0x108329df8add00,35,35),(0xdeb11afd439768,35,51),(0x2c20ad9c4c0a68,35,58),(0x3a74d9eadbc658,35,59),(0x409802d725c8,36,42),(0x85f023fec80e04,36,44),(0x485d8aa50e8b18,36,50),(0xa1f80b27080b98,36,51),(0x468c4edeead6c0,36,55),(0xc6f11f7c0bb4a0,36,56),(0xff7cbc646502,42,53),(0x2c18e23f62d2dc,44,45),(0x774dd5eef51714,44,49),(0xe651d6a3800c2,44,59),(0xeb4070744ad42,48,48),(0x1fa2f4ff0b7b0e,48,51),(0x3667d5bbe95b18,48,55),(0x18271cec054c5c,48,56),(0x38668fd588aa6e,49,50),(0x2b46a88b489dba,50,57),(0x73364101f5e6,51,51),(0x4d22a4494ad17c,51,57),(0x47193315604bec,52,52),(0x11e0d965de5f27,53,53),(0x138b9996a8e34a,53,55),(0x61fc1df877edd,53,56),(0xd06a86bda70ce,54,59),(0xb2f687b5a7224,55,58),(0x233becee518cec,56,58),(0x165d12a02aadd4,57,57),(0xcdde4793976f8,58,58),(0x33a2aceef450f8,58,59)]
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
theorem conclusion : AffineWireTree.Solves t9824 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9824

namespace W113Vega13.C00.N9825
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9825
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9825.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x490bb7cee9fe,0x12011000011,[.raw 2 0x3df5ff5 8 0x139020137020c04]⟩,⟨2,0x79e9a67ab66a,0x1021010001011,[.raw 2 0x1f77f75 17 0x12c02053b0536053406200213020e0f0d]⟩,⟨2,0x3b28b88fcbec,0x11021000011,[.raw 2 0x3d7dff5 27 0x13902053a0a370a350f310f2d2824021802120411020f0a031917]⟩,⟨2,0x17e34c64a374,0x1001010120001,[.raw 2 0x1f777fd 19 0x13b02053a053405330621022002110a030f0f]⟩,⟨2,0x32238d19fffe,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013202]⟩,⟨2,0xd7687f4e038,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0xb67e85d095c,0x1001210111000,[.raw 2 0x1f7757f 12 0x1370133012d022408013202]⟩,⟨2,0xccb58fad996,0x1010200111,[.raw 2 0x3f77fd5 19 0x13002053a05350533052c0a24062004120a0f]⟩,⟨2,0x470e1830f224,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,0x3010c526020e,0x110120001110,[.raw 2 0x35dff57 10 0x134020304013b020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9825.length) := [(0xf9bdcbd22c618,3,34),(0x19926726f1a5c,3,53),(0x35c9e6cd9221c,12,48),(0x464f1f6c3f158,12,58),(0x193859e6e114,17,18),(0x36958d68d4,17,19),(0x24ee014e56ec,17,29),(0x146510c941fc,17,44),(0x14d1702dd3b2a,17,53),(0xa647eae747e8,17,58),(0x2645a2b4fad8,18,18),(0x595645fba9c,18,39),(0xd29f01cffc,18,40),(0x13d9ade28205a,18,44),(0x194ddf6d2658,18,49),(0x1084a22f3406a,18,51),(0xb86a5263f0e0,18,52),(0xdf9f6285bdf8,18,53),(0x7d6950ac2326,18,55),(0x3b0200084af2,18,59),(0x10091b7ea0f2,19,51),(0xa4b174af4838,24,44),(0x84532bfc8656,25,50),(0x16ab068aaecc,25,51),(0x2b8a0841b136,26,53),(0x2ec71841c7e8,29,29),(0x315d14ccaa90,29,33),(0xf0b16b4e0b20,29,35),(0x4a656d111a12,29,50),(0x2b6735b8f052,29,54),(0x273ef2086418,29,55),(0xbdca24dd462a,29,56),(0x142cb4e08216a,29,59),(0x286d100e1fdac,32,35),(0x6008d083e718c,32,36),(0x1879f90a8042c,32,44),(0x17d7832c84f96,32,49),(0x2219efa7c3104,33,35),(0xaca40bcb2de6,33,50),(0x86bf716d1c50,33,51),(0xea9c0c40fa2c,33,53),(0x60e0df9b03f68,34,36),(0x2b6a682a94dc2,34,45),(0x2a727718570b8,34,48),(0x8472479b691c0,34,49),(0xa9bab37f1d8c,35,35),(0x56c2ee0a0b06,35,44),(0x1a65a43d243cc,35,51),(0x2bd008c87162a,35,57),(0x2d0df0412d7dc,35,58),(0x9ceecd66d8b98,35,59),(0x4936ac0a13c,36,42),(0x95ef45a128eee,36,44),(0xbcf29989ff014,36,50),(0x709e862a4d3a4,36,51),(0x2a7df6f69890a,36,53),(0x63b8dbcc4b23e,36,55),(0x6eb6cb778d28,36,56),(0xf3c176d751794,36,59),(0xdeb3ce547de0,44,45),(0x29e5fddaa4f05,44,49),(0x6d3328fe25095,44,51),(0x4715e417505cf,44,53),(0x557c8793d6d93,44,59),(0x367f19e1ab95e,48,50),(0x568efc681b22a,48,51),(0x23048e6f575b,48,52),(0x2f92f35c9fb70,48,53),(0x41a188b8aa013,48,55),(0x3a651ad841095,48,59),(0x1bb2419d17839,49,50),(0x384b9ef4e326c,49,51),(0x1e63b903b104c,49,59),(0x1dae8ec84457,50,50),(0x23cc6c2148b3e,50,51),(0x2096e9306060f,52,52),(0x1575b2ffac82c,52,53),(0x209a8d047697,52,55),(0x129810ad4fd22,53,53),(0x58bdb82b97c3,53,55),(0x640b7808802b,53,58),(0x9fedd83f9fd3,58,58)]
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
theorem conclusion : AffineWireTree.Solves t9825 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9825

namespace W113Vega13.C00.N9826
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9826
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9826.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xedeb1c7f5f578d22a53850,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x140171eb09d390f62a03d30,0x110021000111,[.raw 2 0x35fdfd5 12 0x12e0201370133012d022408]⟩,⟨2,0xeb6b193f7466cf069b615c,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013202]⟩,⟨2,0x1653d4a2c6c3658adb7d58c,0x1001010121001,[.raw 2 0x1f7777d 25 0x12d0219390a3605340f330f3105300821081d021902182315]⟩,⟨2,0xad50630b64e65035c58ee6,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013902]⟩,⟨2,0x3810082aa41e4449ba92a38,0x1001010200110,[.raw 2 0x1f77fd7 27 0x1390133013006052e052d052c14240a230420021d021c02120f13]⟩,⟨2,0x99dd17de9fa02882f0a9b2,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0xa4dd9ecccb8e72a9c1f372,0x110201000111,[.raw 2 0x35fdfd5 12 0x1320201370133012d022408]⟩,⟨2,0x13086bd19251c1b1d7600c2,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,0xa453524ec10f1a1bedf316,0x1021010001011,[.raw 2 0x1f77f75 36 0x12c02643901af3703c23601af3501fa311930012a0928322346201e1d3c130a1205a31b]⟩,⟨2,0xee94976bf2c3284bd97b2c,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0x8034d3f640636a7dfed25a,0x11011200011,[.raw 2 0x3d75ff5 27 0x5361e3305311e30052e0a2c28241e23021f0e1c04192d17013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9826.length) := [(0x12211e8f35799d633062,0,40),(0x83e2ac3813bc5cdd793f204,13,35),(0x641f1d419a933dbdf35bc8,13,48),(0x26157f4a5410f7e3b3de6cc,14,29),(0x20d12dfb319981386b7c6a4,14,34),(0x14e91af1a957518360ba320,15,44),(0x89e4baf7e9d1b1f5194770,16,57),(0x1ae106d4f01129579e39aec,17,19),(0x13162bfb13d532483575df8,17,25),(0x1d027764b261686fa8ee68,17,29),(0x1528539ac96b44a6e6e1988,17,36),(0x6e378a5faee4c70864dd1e2,17,52),(0x30848380dfc7a94d3533b8a,17,57),(0x61544498c5571581f38658,18,29),(0x2c0db7d397860d318731ec,18,38),(0x682e22b9c74c2193b3a9a,18,40),(0x1b38bc9351eccc723090ce4,18,49),(0x2be372eafeee4306c059aec,18,51),(0x51a2e2d166d77782844730,19,33),(0x6d97333571f3a2b5f74f88,19,51),(0x22920ef4807510d4bf6aa3e,19,56),(0x374e9b5808a63499fff497a,20,51),(0x14a0f0929dae1cbdbf2254c,21,44),(0x1e8498bbb1f2ab4584b0d04,22,36),(0x3e4b543e08846e5ba75cfc0,22,49),(0x1c8db8f52e8a5b99d2f7e80,22,51),(0x3f09fd9b789283e829988,23,44),(0xe7ab5d9d893a77ec64eea14,24,34),(0x2620113927201572f11d4ec,24,44),(0x681b737dc4363ee3a0a82,24,52),(0xc57a23fa806c5b4c9b134,25,26),(0xca70169cb8cc271490bfec,25,29),(0xd89ca9b799f6bd8eb0190,25,33),(0x2f4a5e135b319f829503e38,25,35),(0x432cc156802fa858c41a156,25,44),(0x3ff9d6ca64c3e8165b78e44,25,51),(0x1307efd77b3a0ff8aefab42,25,55),(0x73816b5a90b1370659f7d6c,26,35),(0x432d2c44556c82e070f8572,26,44),(0x30f234870f4369e67a7d806,26,51),(0x634baea3c832c25fe3d70bc,26,57),(0x4c393d7df752aea7bf8bdbc,27,36),(0xadd374f7ee21b127844c8a,28,54),(0xbf1236ba129f61879858fc,29,29),(0x868f63233592034b4d27ec,29,33),(0x8fbcd8b3eafa0bc954946,29,53),(0x2b1f202a27229d8d666e36,29,56),(0x12fd2971fda30ba9a2c0f82,30,48),(0x2d29f58804751450c3f1ca4,31,53),(0x145ad305fef54e4c84e1d38,32,32),(0x27d9ab86505dbf12cabbe4,32,40),(0x192294dab77aca340f41984,32,54),(0x2c858432cff098cef250144,33,36),(0x5f6ca3d8a397da3f1d22186,33,51),(0x46203859a6b79ce4824fb64,33,53),(0x2f48d3df3290a304d560da4,33,57),(0x95a47f61e96c4fdfcddb06,35,38),(0x148d35081e25e800213678c,36,38),(0x1bc6b670e7523315bf4268,36,42),(0x7ed1e423e50df434fadf0ec,36,56),(0xc0885f3bd3a8018e660e7d,38,44),(0x51ced5a1f6c18914cabfa,38,48),(0x3bafd85b760fe333b8d1a,39,48),(0xc03eec07def1db0271bd48,39,49),(0x3e71b1687998de1c79c620,39,51),(0x43348c203c4ec88565bb19,39,57),(0x81c7de0bdb62a73f21e19,40,40),(0x2b8bf5a196a9f6bc427df8,40,50),(0x7558278c04b4495ea0b2a2,41,48),(0x53cf2d84da969e6d8bcca,41,50),(0x5fe6231893f17ac9624b93,41,56),(0x2274d8d66ed0cef7ba781c,42,50),(0x9597e06b55016cc296dab2,48,49),(0x1964402b5ddc60399069fd5,48,52),(0x686f98e96324cd479d52852,52,55),(0x77f7ff22f2a329f1e114774,52,56),(0x1be7a7e497168d1ffd11179,52,57),(0x46fdbb918927fc6f4b6d6a6,53,53),(0xe38fd2259012380ea337ad,54,54),(0x467db12dbe0436e7682110b,55,57)]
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
theorem conclusion : AffineWireTree.Solves t9826 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9826

namespace W113Vega13.C00.N9827
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9827
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9827.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x424b408aaa4f7db178d1fa,0x110201000111,[.raw 2 0x35fdfd5 27 0x13202233805340a330a2d1e2c01290a240a22021d1c1802124b17]⟩,⟨2,0x40958130b1867f8235c10c,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,0x2d21fddf87f4927236bb8,0x1210010000111,[.raw 2 0x1df7fd5 25 0x1350214380f370f330530052d021f021d021c021202111e15]⟩,⟨2,0x96e4d80f2ae96672d8381a,0x1110020000111,[.raw 2 0x15fffd5 23 0x135020f380f330a300a2d0420041f041d061802171413]⟩,⟨2,0x32df1025eaa51a80405d4e,0x1011010200111,[.raw 2 0x1d77fd5 17 0x5350a22021d0218021604150f0d013802]⟩,⟨2,0xdd57bd5b556562d2e6e008,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013802]⟩,⟨2,0x7afb6b8762c412ef56e608,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020138020204]⟩,⟨2,0xa9c88c3170122aea3b2b58,0x1001010200111,[.raw 2 0x1f77fd5 31 0x130020c0402c53819361935193302932c09290128322201d2200a1d04bf15]⟩,⟨2,0x5cc343251b52c8f961bef0,0x110021000111,[.raw 2 0x35fdfd5 27 0x12e02233805340a330a2d1e2c01290a240a22021d1c1802124b17]⟩,⟨2,0xf8012820dd9ddedc41432a,0x110102000111,[.raw 2 0x35dffd5 12 0x1320201380133012d020208]⟩,⟨2,0x14d551404720a550f1e31bc,0x1021010001011,[.raw 2 0x1f77f75 34 0x12c024b3801e13703f43602933501c831012a0729022632234620141d501205d519]⟩,⟨2,0xe0bab418ad38cc9a81a702,0x1001210111000,[.raw 2 0x1f7757f 27 0x233805340a330a2d1e2c01290a240a22021d1c1802124b17013202]⟩,⟨2,0x5b1dfd4d9de6ddb5b34f6,0x112101000110,[.raw 2 0x35ddfd7 10 0x1370133013206012d02]⟩,⟨2,0xb8bec592c7b295ccb5cfbe,0x110201001011,[.raw 2 0x35fdf75 25 0x1380132012c06053805360a3505330530021d061802120a11]⟩,⟨2,0xc81d9612d138bcfbbb2786,0x110101211000,[.raw 2 0x35ddd7f 31 0x2c53819361935193302932c09290128322201d2200a1d04bf150130020c04]⟩,⟨2,0x4c50627050c8285234f044,0x110100211100,[.raw 2 0x35dfd5f 20 0x138013701360135012c0a01380130012b020c08]⟩,⟨2,0x2537e901131c04876b7202,0x100120111100,[.raw 2 0x37df55f 25 0x1438053705350a3405300a2e0a2d02210618020f1915012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9827.length) := [(0x1028985f367564a4af84460,12,26),(0x4e5c4a014a18eb89e390cc,12,33),(0xc948a32ce59812962ff90,13,44),(0x21ee3835aaac23ae29e32ac,14,29),(0x192428005e464d1b909c09c,14,51),(0x43f95600948d0e93276402c,14,53),(0x5b8550c5379a490fd5cc0aa,14,56),(0x3b3e7617d9d066b35f5f98,15,44),(0x2ba185ca9f1e2139740be1c,17,24),(0x88f81fa17778711b1effa8,17,25),(0x3824daac330512dac874fc,17,29),(0x20cb19fd5ca653cb67b9000,17,51),(0x243943348d56a5ea4f8924,17,52),(0x2249fe6ee18eb7ee64b15d6,17,53),(0x3984eea953a94754e5183f6,17,56),(0xe7d4e150555dbf75303a8,18,18),(0x146be7d7bf152ed4294615a,18,53),(0x4bba60a361b91affde3cf0,19,25),(0x3f50c653e62a6bd9f968d4,19,29),(0x968082db2600cf936117c,19,33),(0x10da368596214aa04153e82,20,48),(0xc68f6f90182c93637129f6,20,49),(0x75e489e5f0a053b0ef50c4,21,56),(0x45004dcc8f0208ee8427fbc,23,51),(0x7e0e895e43a8a36e0d4cdc,24,24),(0x10ad761d8625ce0541d68b4,24,34),(0x618d1a51fef69870e419c,24,39),(0x2bb0b9bf3c2fa2bba59a0c,25,29),(0x1916cb89bef77ccc0c8a47c,25,51),(0x8c8ec20b16c9dabb21ec04,26,26),(0xd2b3279b95fe28f8fe485a,26,44),(0x26b2d016041846bda457600,26,51),(0x4c88b6a9bc3ee8bc9bd62c4,26,53),(0x27b7a6d15d98e5d74dbb14,27,51),(0x2ac73c6cccdef9a7b0c38,28,29),(0x861a7b65bf1ccf2970c41a,28,52),(0x6f3258354be71f796ff345c,28,56),(0x3b1a65a08ec90b6a81dba0,29,30),(0x149b356af14f7d21a9b22c,29,32),(0x158f6b1b709b70baad3ac20,29,33),(0x75c71d7f0f81d4f90b66a,29,42),(0x4377a6d44c175913b891a0,30,54),(0x1ade4181b9dd25854326a70,31,44),(0x72a8594c245142b6c8a76a,31,51),(0x35a94cb60ef5b1b18b035d2,31,53),(0x30a00f69b7601431632b7e6,31,54),(0x32010d6dfa56e268e21568,32,32),(0x33832c95a203af8f89ccbb4,32,49),(0x31c1b8bb5bb5bc5bc895714,32,54),(0x1d61040c48bf65c005b7f18,32,56),(0x6758f1154a7899088b110,33,33),(0x69e23b48e06b413cee3b834,33,34),(0x28057c83bb5d2489539a1ae,33,51),(0x54605c5f624244c932f1694,33,53),(0x5c2ebc52be46c6896c802ae,33,56),(0x184b12b70e5775a48ccc540,34,45),(0x808013ccda9a243553f92c4,34,46),(0x302eeb7042ba5a5c3ef54e,36,40),(0xc1b014f4ceac98d678d7a6,38,44),(0x992a4293e99272a7a749c5,38,52),(0xd8036c17fd517733d1603,38,53),(0x43f218b87db9092c9d998c,38,56),(0x7338262fd045488fab9802,39,53),(0x1680c668e8bc42a80b1d3,40,40),(0x38e483004619967a18b348,40,44),(0x412c40ed1552db86a07dab,40,45),(0x1dda9c5b796649fe206e72,40,54),(0x623107e44a730271dacd27,41,45),(0x5659449a1028a932f20b9b,41,48),(0x310e469a9daa39ca2d101,42,48),(0x27187bc37b0a8c6fcaeb99,42,51),(0x10669c536d408b31dadc25c,49,54),(0x30689d9f979a35cbf94816d,52,54),(0x129b5658821802ff1227a73,54,54),(0x128cbabc222ff8e3b9b61e,55,55)]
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
theorem conclusion : AffineWireTree.Solves t9827 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9827

namespace W113Vega13.C00.N9830
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9830
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9830.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x2df61,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013202]⟩,⟨2,0x61919,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,0x2d9c1,0x1010200111,[.raw 2 0x3f77fd5 25 0x130020a360f330a2d1e240a230a220e20041d0212280c1915]⟩,⟨2,10278,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x347df,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13502013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9830.length) := [(2651,0,0),(5141,0,1),(4553,0,2),(4745,0,3),(5152,0,4),(4800,0,5),(4516,0,6),(4895,0,7),(5089,0,8),(5133,0,9),(5714,0,10),(4939,0,11),(4100,0,12),(1727,1,1),(4270,1,2),(4654,1,3),(3707,1,4),(4802,1,5),(5695,1,6),(5172,1,7),(6411,1,8),(5588,1,9),(4317,1,10),(5344,1,11),(5207,1,12),(0x189e5b,1,35),(3529,2,2),(4072,2,3),(2946,2,4),(3137,2,5),(5975,2,6),(4832,2,7),(7246,2,8),(4410,2,9),(3589,2,10),(6114,2,11),(7307,2,12),(0x188d5f,2,34),(2558,3,3),(5216,3,4),(6278,3,5),(5042,3,6),(5418,3,7),(4182,3,8),(5550,3,9),(4555,3,10),(4518,3,11),(3997,3,12),(2458,4,4),(6371,4,5),(5203,4,6),(5267,4,7),(4873,4,8),(6168,4,9),(4807,4,10),(4620,4,11),(3852,4,12),(3514,5,5),(4529,5,6),(5487,5,7),(3102,5,8),(5348,5,9),(5144,5,10),(3567,5,11),(3972,5,12),(2301,6,6),(5231,6,7),(4747,6,8),(4081,6,9),(4906,6,10),(4845,6,11),(5250,6,12),(2644,7,7),(4043,7,8),(4417,7,9),(4575,7,10),(4608,7,11),(4955,7,12),(0x4425c8,7,51),(2591,8,8),(4037,8,9),(5468,8,10),(5965,8,11),(5944,8,12),(2577,9,9),(6100,9,10),(4485,9,11),(4734,9,12),(2860,10,10),(5137,10,11),(3858,10,12),(2725,11,11),(5803,11,12),(3036,12,12),(0x2700e,12,54),(0x301c8,15,32),(9733,15,51),(0x36e04,17,34),(35799,17,48),(0x3f82a,17,49),(5383,17,51),(0x81349,17,52),(47784,17,54),(0x29e76,18,29),(0x23da9,18,51),(0x2e887,19,51),(0x3baf6,24,32),(0x16c6e3,24,34),(75609,24,48),(0xf0586,24,50),(0x59638,24,51),(2188,24,54),(88669,25,32),(19671,25,51),(0x35371,25,54),(0x20589,26,34),(53457,26,51),(0x3f97c,26,54),(0x21946,27,51),(61617,29,29),(0x167a39,29,34),(0xb2ef5,29,36),(6878,29,40),(1217,29,42),(0x33c3a,29,44),(98991,29,48),(0xefa51,29,50),(0x228fd,29,54),(0x5de3b,29,55),(0x2482f,29,56),(0x1d5b8,32,34),(0x6ec31,32,36),(0x7a8e0,32,37),(0x44fb9,32,45),(50722,32,52),(0x1ff25,32,53),(0x88e81,32,54),(0x40003,32,55),(0x463ac,33,35),(0x685a7,33,49),(0x3873d,33,52),(0x35ea09,34,45),(0x52373b,34,49),(0x40d078,34,55),(0x316e0,35,54),(0x268190,35,56),(0xcd1da,36,45),(0x5c329d,36,55),(0x59ae6,37,51),(2842,40,44),(19447,40,56),(0x3e46b,44,45),(0x1be26b,44,49),(0x22348,44,52),(0x11bbaa,45,51),(0x1f3562,45,54),(0xe0a60,45,56),(0x7b4b9,48,51),(0x2133c5,48,53),(0x1705fe,49,50),(0x20d150,50,52),(0xf1c09,51,55),(0x17ac97,54,55),(55959,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(62008,![1,-1,-4,0,-3,2,2,2,2,-2,-2,0,-2]),(156,![6,10,-20,30,40,-13,-8,24,-19,-20,12,-36,-31]),(1149,![13,-4,-10,6,10,24,29,-16,-40,11,-15,5,2]),(646,![26,-17,-20,26,-6,-18,8,-15,7,-21,21,2,40]),(886,![16,-11,-40,8,4,2,7,20,3,-8,5,-13,-34]),(116,![21,1,-8,-27,-11,-29,-17,-27,36,28,40,24,-17]),(34543,![1,1,-1,0,1,4,-2,-2,-4,0,3,1,0]),(3862,![2,-3,-1,0,-4,1,1,0,2,1,0,0,-1]),(325,![16,-5,-40,18,22,27,-7,-3,-26,9,22,-20,-20]),(691,![1,-4,-3,-1,-3,0,2,1,4,2,-1,1,-1]),(734,![7,-40,-31,-8,-27,3,19,11,35,21,-15,5,-12]),(56,![21,-11,-38,38,22,-6,16,6,8,-40,6,-36,30]),(1340,![9,3,30,-12,-22,-40,9,-4,30,-26,1,14,26])]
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
theorem conclusion : AffineWireTree.Solves t9830 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9830

namespace W113Vega13.C00.N9831
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9831
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9831.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x8dc29,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,0x1c42a,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013202]⟩,⟨2,49033,0x1001020101101,[.raw 2 0x1f7f75d 27 0x137020536053405330531052d0f240420031d0219011805040a17]⟩,⟨2,78978,0x1010200111,[.raw 2 0x3f77fd5 21 0x1300205380533052d052c0a240620021302120a11]⟩,⟨2,0x2ade2,0x1210010000110,[.raw 2 0x1df7fd7 17 0x13802053605300420021d021702120a0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9831.length) := [(20575,0,0),(41696,0,1),(41547,0,2),(41227,0,3),(41284,0,4),(41278,0,5),(41344,0,6),(40964,0,7),(41468,0,8),(41618,0,9),(41121,0,10),(41219,0,11),(41578,0,12),(20090,1,1),(41068,1,2),(40810,1,3),(40524,1,4),(41364,1,5),(41333,1,6),(41679,1,7),(41706,1,8),(41468,1,9),(41613,1,10),(41725,1,11),(41151,1,12),(0x4efd8,1,44),(20204,2,2),(41762,2,3),(42179,2,4),(41305,2,5),(41211,2,6),(42126,2,7),(40420,2,8),(40159,2,9),(41678,2,10),(41269,2,11),(40545,2,12),(20521,3,3),(40588,3,4),(41390,3,5),(41333,3,6),(41097,3,7),(41815,3,8),(41703,3,9),(41291,3,10),(41466,3,11),(41468,3,12),(19883,4,4),(41375,4,5),(41374,4,6),(40800,4,7),(42413,4,8),(42396,4,9),(41165,4,10),(41632,4,11),(41803,4,12),(20648,5,5),(41239,5,6),(41376,5,7),(41174,5,8),(41229,5,9),(41262,5,10),(41216,5,11),(41286,5,12),(20634,6,6),(41411,6,7),(41164,6,8),(41206,6,9),(41301,6,10),(41263,6,11),(41253,6,12),(20211,7,7),(42031,7,8),(42188,7,9),(40945,7,10),(41285,7,11),(41914,7,12),(0x28da3e,7,51),(20111,8,8),(40285,8,9),(41468,8,10),(41031,8,11),(40782,8,12),(20138,9,9),(41585,9,10),(41141,9,11),(40744,9,12),(20552,10,10),(41215,10,11),(41560,10,12),(20568,11,11),(41282,11,12),(20469,12,12),(0x73750,12,48),(0x2233ba,12,56),(0x319e9,15,29),(0x3434e,15,51),(31078,16,29),(0x2a3e5,16,32),(0x23206,16,56),(0x29e20,17,34),(11859,17,44),(0x2d0b0,17,48),(23241,17,52),(0x5482a,17,54),(0x463a7,18,29),(0x473fb,18,32),(0x6ae79,18,34),(0x159fae,18,36),(45137,18,48),(0x1dcfa,18,54),(51371,19,29),(0x3435f,19,56),(39974,20,29),(0x7a9dd,20,56),(0x2ceac,22,29),(0x2eb72,23,32),(0x7b001,23,51),(0xc1b48,24,32),(0xa00f0,24,34),(0x94b86,24,48),(0x11c8c3,24,50),(0x11467f,24,56),(0x51525,25,34),(0x6957f,25,51),(0x416de,25,54),(0x19a24,25,56),(32401,26,51),(0x25cc4,27,32),(57348,28,29),(33633,29,32),(0x302bf,29,34),(0x2782c,29,36),(716,29,42),(0x8550d,29,48),(0xbc181,29,50),(0x22dba,30,32),(0x25391,30,51),(14620,31,51),(0x19274,32,33),(867,32,40),(14463,32,41),(0x97e49,32,44),(99462,32,54),(0x1775b7,33,35),(0x25b87,33,44),(0x2f35b,33,50),(0x4604f,33,54),(0xb083d,33,56),(0x3b574e,34,45),(0x602f49,34,49),(0x4e8ee3,34,55),(0x785d44,35,35),(33004,35,44),(0x385c3,35,54),(0x1ad4cc,36,36),(0xfbcc5,36,49),(0x6ec5d4,36,55),(16025,38,51),(24354,40,51),(0xe240e,44,48),(0x85d8a,45,51),(0x2e38dc,45,54),(0xb215d,47,56),(13545,48,55),(0x257c73,49,50),(0x1613b0,49,54),(0xecddb,50,50),(0x200344,50,52),(0x5325d,50,55),(0x6e929,50,56),(0x1280e9,51,54),(0x130204,51,55),(0x1b5beb,54,55),(0x5913e,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(729,![16,-40,-15,-13,-22,1,-1,23,4,-3,13,12,-10]),(1117,![8,9,-35,18,40,-3,-4,28,-37,-38,9,-7,-21])]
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
theorem conclusion : AffineWireTree.Solves t9831 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9831

namespace W113Vega13.C00.N9833
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9833
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9833.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xef3c21b08baabad5ad60,0x210010000111,[.raw 2 0x3df7fd5 25 0x138021e3705360533142d01270a230220041810120a114115]⟩,⟨2,0x7f86923dedc216577d48,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,0x138630214dcdccc37b52,0x1001010100121,[.raw 2 0x1f777dd 10 0x130020c040137020304]⟩,⟨2,0x4dc5112a1b096fddeb36,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0xb8a78a4df64ad43cb8b2,0x1001010121001,[.raw 2 0x1f7777d 8 0x12d020137020204]⟩,⟨2,0x4046703bb0a39414e39c,0x110020000111,[.raw 2 0x35fffd5 32 0x1380202933701af3601af330b270426018c20281a4619018c1802a217078415]⟩,⟨2,0x843f047f23aa23edab6a,0x1011021000011,[.raw 2 0x1d7dff5 25 0x12b0205380537053605310530052d0a240420041802120a15]⟩,⟨2,0x28db6cdff0c2678837e8,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013202]⟩,⟨2,0xa2e49b53afbf4767bdc6,0x110101011020,[.raw 2 0x35ddd7f 10 0x1370203040130020c04]⟩,⟨2,0x83f8110e45eeaa85f32,0x1001010121101,[.raw 2 0x1f7775d 8 0x12d020204013702]⟩,⟨2,0x6dd1ac877b1f61b7c702,0x1010200111,[.raw 2 0x3f77fd5 23 0x1300205370533052c0a240a2304200412020f0a0c0f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9833.length) := [(0x4d58991dca25b4343be2c,12,17),(0x19d6319f0d24b5bef2f6,12,39),(0x8701ade5fd7ac6f03efc,14,34),(0x411186cafb03c396bbc4,14,36),(0xb53622c3057932da165a,15,44),(0x2f3619292b6ba9c124b4,16,24),(0xbc450f89521fe38101c4,16,32),(0x815ff9f27b65e215be68,17,17),(0x3293a1844f0eb6cabe710,17,34),(0x3120a0da98a36e7d33d48,17,55),(0x12a5b247484b452694c40,18,29),(0x11df085a3aaa763731cbe,18,51),(0x59762989d484d726904,19,51),(0x243e0317f79716018e30,20,24),(0x49916db7a816f7c30558,20,32),(0x2567a0b219997c089c7e,20,51),(0xa136ae5ce3de35f776fc,20,56),(0x1f3a145bcb5b4b3b700dc,21,51),(0x1faa0a76d46c7e22b80c,21,52),(0x96ddf6b272b117585788,22,24),(0x80ebb0d17e284d820e0,22,34),(0x1634a144883190143dfd4,22,35),(0x238f0ef10bbdd3410739c,22,54),(0x29b8647cfb3fb4c41c10c,22,55),(0x254920b3ef90b5e8fb98,23,32),(0x9065b5d81de85b331982,23,44),(0xd43240ccea007d4689c2,23,51),(0x3c168286044a988110f4,24,31),(0x255fa3ab1147f0d1ce9c,24,33),(0x6661b69cdace26cebd2,24,39),(0x5f8948cd86bbc6e2a844,24,50),(0x2424bb162d8adb1eb790,25,29),(0x78e15d8a13694eeaecc0,25,44),(0x2724526b11898a0f7f20,25,48),(0x229115596c8238ba5d328,26,35),(0x80507a90bbc75f89deb0,26,56),(0x409994664dd13f23a8b0,27,56),(0xfd4e0639f3c3a5ab553e,28,51),(0x156a9eeb6a2a1afe10f6,28,56),(0xcf2165615de6c1fa704,29,29),(0x2695d0bc16c61c30830,29,40),(0x4162fab9f40273edbf80,29,49),(0x529c1af9e5e72e1c9586,29,55),(0x8151c0085436ca507ee,29,56),(0x3a503bd9e454956e0410,30,44),(0x443af6f3c44a1e6f4de8,31,32),(0xf4c1a4ea35310d7dacd0,31,44),(0xbd5e5a3fe6d810307f16,31,56),(0x617e0f883d607f74fccc,32,32),(0x3a3fdbebdc7d2297cd6,32,39),(0x5e099cd0069057d5344,32,40),(0x1391e313ce83c68e41a8,32,44),(0x9fd9b68cd56e15f33322,32,51),(0xf45c00a85ef0c0ff4ec,33,51),(0x2cfddab0c2c3f7f47703c,33,55),(0x420b7c01a3879208f740,34,38),(0x4c4bc1c27999bbf962cfc,35,35),(0x1a6d76ab3e15c8ec83ce,35,39),(0x7d8106e89050abf23846,35,48),(0x5652d4c042e84304b24c,36,40),(0x6d54d4cb52df46a186d54,36,44),(0x8c28c73b9e9ee284003,38,48),(0x2c690f29dedd0432a279,38,50),(0x27fe5888a461bafe5e8,39,51),(0xd3da7bccc21045db6f,40,40),(0x30371592e841b4ed4f61,40,45),(0x1fcf9553bd581572c5d8,41,48),(0x234b10fafc5eec1fd6a2,41,56),(0x1c60e4713a6ff4d1634a,42,48),(0x3621e32942fcc95bb6b7,42,50),(0x2056214a70abc3481af4,42,51),(0xd1f3e2dbc2f2d236c7e,42,56),(0x6aca55ade45af3e540b9,44,45),(0x2c840d8ff11685b12dfc8,44,49),(0x2d258ca89070f8613eda4,44,55),(0xd55dbfb22222735852de,45,54),(0x1001c1e45541f48019aeb,48,51),(0x50e90b9a08ae23c5d3d9,48,53),(0x14efdb7455c68f09b9b6e,50,50),(0xd3b82d9dae546422c338,50,52),(0x2f41c7cf06195bcfced5e,53,54)]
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
theorem conclusion : AffineWireTree.Solves t9833 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9833

namespace W113Vega13.C00.N9834
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9834
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9834.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x24c52a983188af14,0x1001010100121,[.raw 2 0x1f777dd 12 0x13801350130060137020304]⟩,⟨2,0x2d58cb96c9d53c84,0x110201000111,[.raw 2 0x35fdfd5 10 0x1320201380134012d06]⟩,⟨2,0x10fc00c23a2d8d5c,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013202]⟩,⟨2,0x7ec2723e35d26c0,0x1001210111000,[.raw 2 0x1f7757f 10 0x1380134012d06013202]⟩,⟨2,0x1beb804da63dd4c0,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x3285e4ded643a24,0x110021000111,[.raw 2 0x35fdfd5 10 0x12e0201380134012d06]⟩,⟨2,0x1e81f9d2f1cad180,0x110101011020,[.raw 2 0x35ddd7f 12 0x13702030401380135013006]⟩,⟨2,0xaebb47abf9bca30,0x1010200111,[.raw 2 0x3f77fd5 33 0x130020298387d371e3601dc35412c0528782401b4235a2002190e120e1002bb19]⟩,⟨2,0x16752975d634a7f8,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013802]⟩,⟨2,0x254108cf7643624e,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13502013802]⟩,⟨2,0xcb139257048ec32,0x1110010000121,[.raw 2 0x15f7fdd 12 0x13502013801370130020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9834.length) := [(0x39299bb67f2df80,0,40),(0x1e290e3d44510320,0,55),(0xf8d0b757df914b4c,2,49),(0x3d0798f4daf41edd8,2,54),(0x171fa682f91b7b2e0,2,55),(0xb8b6c7effb7e7660,12,17),(0x13156796e3f788660,14,34),(0x3bd41e855e81ada0,14,35),(0xb9babe83bc4ff10,14,51),(0x1e35367b4f3a1f34,14,53),(0x7fa1a5e4493928b8,14,55),(0x23b2a67e5f13c188,15,32),(0x1caeb019f1da5558,15,44),(0x9d10d6df020a97e8,17,34),(0x20ac9fc8edc91648,17,35),(0x1247b80ccc785da8,17,51),(0x1b6138cf2b31f7cc,17,53),(0x53bdc2c0c58090d0,17,55),(0x1561744c32ee6db8,18,29),(0x4ec654345f25d8c8,18,51),(0x27aef053e46f8554,20,32),(0x10ad760c5eef67dc,21,49),(0x79ae0a2b8464f938,21,51),(0x64352343bd563214,22,53),(0x962bea1be199bc,22,54),(0x41ae38bfbf1ba6f0,23,36),(0x35e6155df05b43d8,24,24),(0x5b581a7d5257be28,24,32),(0x1064eac390eda4c8,24,34),(0xd99cd5f006e40938,24,51),(0x2a7fdcaa38ceaa68,24,52),(0xba2a85f89145df4,24,53),(0x170e295dc3bf14bc,24,54),(0xda802e0886b59f2,26,32),(0x649c5cfec47686f0,26,35),(0xe486e52c6a3c162,26,53),(0x1308f8573ba2bbd0,29,29),(0x154ac0c916348618,29,35),(0x1d9b8cee1e634208,29,53),(0x578ee663e1ff0cb4,31,51),(0x25ec89f3fb790b8,32,32),(0xb1af93b33c075780,32,35),(0x391b23e67c3cd6,32,38),(0x179e2eb507109aff,32,44),(0x13cd3935e1f2c9d5,32,49),(0x841d794b25bf928b,32,52),(0x2f7e8443b85ea375,32,54),(0x393e8180a554eb82,32,55),(0x11fdd8f780748da0,33,33),(0x9796f19e6c85504,33,51),(0x181d54d4ac2c9b0,33,54),(0x45444dc16fb92294,33,55),(0x2c86f39bcd3dfec98,34,48),(0x820a109b5042260,35,38),(0x1126ea5591d24ea80,36,44),(0x2683b5740d8117a4,36,45),(0x22a5cbd960e9f2a,38,48),(0x1359496e01b0cd2,39,53),(0x650053bc941892,40,40),(0x792d969005f3a2f,40,44),(0x4261614b4c567d2,40,48),(0x9b7bc3d221cce56,40,50),(0x445826e6b617bce,42,48),(0x3845f020e978230,42,51),(0x33dde24fd2abec60,43,49),(0x64d41fa3ce9132e9,44,44),(0x10308928e4c0a19f9,44,45),(0xa4aea408239a6429,44,49),(0x98ab94c0bf9cb2cf,44,52),(0xa0ecaca466ce1987,44,54),(0x17e304a32afcc629a,44,55),(0x4f39f47468e4c6ae,45,55),(0x11efc613bd1e2563c,48,51),(0x31d40c54fb341fa4,48,52),(0x2cf32fcde8c0f0c0,48,53),(0xdc61fb683f24d59c,49,50),(0xfdb89ad89cec2b3,49,53),(0x2d40f05813d7a5e,50,51),(0xf27e2a462f314686,50,52),(0x9abbc3ef30ad3de9,52,53),(0x6be10c54aa09fda,53,54)]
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
theorem conclusion : AffineWireTree.Solves t9834 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9834

namespace W113Vega13.C00.N9837
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9837
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9837.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0xd04ca9f8bff0622,0x110010002111,[.raw 2 0x35f7fd5 8 0x136020135020c04]⟩,⟨2,0xf7cb65ed61096,0x1112010000111,[.raw 2 0x15f7fd5 8 0x137020b04013502]⟩,⟨2,0xc739293062df5fc,0x1012010000111,[.raw 2 0x1df7fd5 8 0x137020135020b04]⟩,⟨2,0x86c49f6e1bfc108,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,0x41f2b3b0337f5e2,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013202]⟩,⟨2,0x3ab3d83430b25c6,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9837.length) := [(0x256005419b34558c,0,29),(0x361b9189d4f2f8,4,26),(0x28777e160d00d174,4,33),(0x11609bfe32fd314c,11,18),(0x23f435c602a63acc,12,17),(0x5b2e5d1891206850,12,26),(0x36b42ac510fffaec,13,35),(0x3619d7e61d3fdce,13,44),(0x16891913291503c,13,48),(0x21fa864eb1382ec,14,29),(0x253ae50392b61c2,15,44),(0x1db61389c871a64,15,48),(0x706664fc7489b0,15,53),(0x88e624b72cf5a38,15,55),(0x169d6a58a6fd74e8,17,52),(0x4968045ea5cf5a8,18,18),(0x5151173e3690df2,19,49),(0x1bfdfc540d500b0,19,52),(0x32cfdc0b293cd94,21,34),(0x4e7647ee1db622,21,51),(0xa49950ebb3172f4,22,34),(0xfb7f14e619d5bf8,22,35),(0x32834adf9fb490c2,22,49),(0xbecf2d2dfa92d86,23,51),(0x10fbc044efd509c0,24,32),(0x1ef4c71fbc67276a,24,51),(0x2476fc5dfa0be06,24,52),(0x2ff2389ae803da8,25,35),(0x82163cfd25926e2,25,45),(0x1c2fe89d4ee226e,25,54),(0x198191cc77eb1084,26,34),(0x6b8c356cf395ce4,26,49),(0x22aa8559df98be68,26,52),(0xdf4c4678f79eab0,27,51),(0xdc64deac4289f08,28,35),(0x448475b774dbffa,28,45),(0x2efb002c121fbf8,29,29),(0x81391741827408,29,40),(0x678ff8519b73a82,29,46),(0x464eae973fd9d36,29,50),(0xa79dc6229575120,29,54),(0xb92332c21a9e0fc,29,55),(0xc208af7043ef99c,31,36),(0xbe26e371cfa428,32,32),(0x1cdd49fb4ee0c29c,32,34),(0x23f0de84acf507c,32,35),(0x2d7128abba03a714,32,36),(0x381fcf17cb4a164,32,44),(0x123f2508c67d7bee,32,51),(0x1498ba62eb26c57c,32,55),(0x36caec80b01b39dc,33,35),(0x860d67343abc96c,33,36),(0x3647614cfc867c2,33,49),(0xf9f30c8da6d9ac0,33,54),(0xe7d00d27ce07290,33,55),(0x1a57f166694d30e,34,40),(0x45f574604a7934a2,34,48),(0x302ae33082a6ea32,34,55),(0x15d009ecb0a5f6e,35,40),(0x3b19b58512bb02dc,35,54),(0x14c45e0e0a03e068,36,36),(0x95a4858f19c8312,36,40),(0x1f684eada414c04e,36,44),(0x7c58b635bf5249c,36,45),(0x4f16f01a539d02c4,36,46),(0x239b61157640896c,36,48),(0x5d566ebc858f0386,36,54),(0x914c8ada1a622c64,36,55),(0xb4071ec154c43c,40,44),(0x16a4d54e4aacf7,40,45),(0x789a27a4d8c5d3,40,51),(0x380e493bec1226,42,51),(0x627e1c94d5840b36,44,45),(0x11c82a373ad65b8a,44,46),(0x14b220f8b92b3498,44,54),(0x10af68b18f8f7861,44,55),(0x3e8be02596f6c9dd,45,48),(0x2f782fa1b7a37b97,45,53),(0x251fae84ebcbc3ad,46,51),(0x6cce8204f05059d,48,51),(0x1026e1695314a0b7,49,53),(0x219fd92a0050c41c,50,51),(0x80a22d70f787aba0,50,52),(0x145a3655764dfa8d,52,53),(0x1929b725e75e13c8,52,55),(0x57cbb315b1e3461f,55,55)]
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
theorem conclusion : AffineWireTree.Solves t9837 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9837

namespace W113Vega13.C00.N9838
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9838
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9838.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x29ef5,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013702]⟩,⟨2,0x30d68,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,0x27da7,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020137020204]⟩,⟨2,37523,0x1001010200111,[.raw 2 0x1f77fd5 33 0x130020c0402c537323302932c0829022864246423322201e6201e1d0a0f058a17]⟩,⟨2,0x31951,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013202]⟩,⟨2,0x1a13a,0x100120111100,[.raw 2 0x37df55f 12 0x1370134012d020208012b02]⟩,⟨2,53430,0x110101211000,[.raw 2 0x35ddd7f 33 0x2c537323302932c0829022864246423322201e6201e1d0a0f058a170130020c04]⟩,⟨2,64102,0x110010002111,[.raw 2 0x35f7fd5 8 0x136020135020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9838.length) := [(51932,0,0),(0x18f1b,0,1),(0x19330,0,2),(0x18cf1,0,3),(0x18e15,0,4),(0x19070,0,5),(0x1920e,0,6),(0x19276,0,7),(0x191b1,0,8),(0x18e23,0,9),(0x1905f,0,10),(0x18f1b,0,11),(0x19210,0,12),(0x95941,0,51),(0x9d233,0,52),(51965,1,1),(0x19469,1,2),(0x19104,1,3),(0x193de,1,4),(0x18f31,1,5),(0x18f79,1,6),(0x18e25,1,7),(0x18e8a,1,8),(0x1910e,1,9),(0x18f74,1,10),(0x19162,1,11),(0x192d7,1,12),(51875,2,2),(0x18e80,2,3),(0x19210,2,4),(0x18eff,2,5),(0x190da,2,6),(0x18f7e,2,7),(0x18f6b,2,8),(0x18eec,2,9),(0x19061,2,10),(0x18fd5,2,11),(0x19302,2,12),(0x198576,2,44),(0x34afb5,2,52),(51630,3,3),(0x19247,3,4),(0x19150,3,5),(0x18fd0,3,6),(0x18fd9,3,7),(0x19022,3,8),(0x1927f,3,9),(0x1911c,3,10),(0x19144,3,11),(0x18f4a,3,12),(0x67d44,3,44),(51731,4,4),(0x19092,4,5),(0x18fa5,4,6),(0x18ecb,4,7),(0x18ef7,4,8),(0x190db,4,9),(0x191c6,4,10),(0x18f94,4,11),(0x1904d,4,12),(0x11f3fd,4,34),(0x36158c,4,35),(51371,5,5),(0x19108,5,6),(0x190ff,5,7),(0x1912c,5,8),(0x19079,5,9),(0x19234,5,10),(0x18fde,5,11),(0x18f0e,5,12),(51342,6,6),(0x191a4,6,7),(0x19123,6,8),(0x18fdd,6,9),(0x190f0,6,10),(0x18fbe,6,11),(0x19091,6,12),(51410,7,7),(0x19212,7,8),(0x18fef,7,9),(0x190f9,7,10),(0x190c3,7,11),(0x18fdf,7,12),(51393,8,8),(0x190af,8,9),(0x19072,8,10),(0x1909f,8,11),(0x1908c,8,12),(51583,9,9),(0x18f2e,9,10),(0x193a3,9,11),(0x190ec,9,12),(51687,10,10),(0x18cba,10,11),(0x18e31,10,12),(0x1bf62d,10,36),(51846,11,11),(0x1933e,11,12),(0x4f208f,12,12),(0x4506d,12,14),(0x51047,12,17),(0xec6e8,12,24),(0x250e5,12,29),(0x35d4dd,12,44),(0x33b64,12,45),(0x27ebd3,12,48),(0xa8c4e,12,52),(0xdd605,12,54),(0x28fad,14,25),(40855,14,26),(0x596b8,14,36),(0x54705,14,52),(0x21b18,18,29),(0x43268,18,45),(94579,18,52),(21655,19,45),(0x788e6,24,34),(21983,24,50),(0x6d746,24,52),(44391,24,54),(0x48401,24,55),(0x2c0a7,26,34),(2040,29,29),(0x5839e,29,36),(377,29,40),(0x1cdb7,29,52),(0x33fd0,29,54),(0x4f06c,29,55),(7826,32,32),(0x38706,32,35),(0x104ab3,32,36),(0x523d3,32,49),(68634,32,51),(62792,32,52),(54960,32,54),(0x5b9ad,32,55),(0x5dbcf,33,35),(18930,33,44),(0xd5354,34,35),(0x27f48f,34,36),(0x3e1ef1,34,45),(0xc1e06,34,48),(0x1ea32b,34,49),(0x1a2179,34,53),(0x1e879c,34,54),(0x73047,35,35),(0x382ef,35,36),(0xa74a8,35,44),(0x4664b,35,51),(0x1471f4,35,55),(0x426090,36,44),(0x24a0b,36,45),(30573,36,48),(0x116372,36,51),(41668,40,51),(0x1e9f8,43,51),(0x49d590,44,45),(0x3f03fa,44,49),(0x2c2e2,44,51),(0x41c8f,44,53),(0xb0e5b,45,48),(0x165207,45,50),(0x1b54a9,45,55),(96880,48,48),(0x18bb59,48,51),(23223,50,51),(0x25b659,50,52),(0x2bf64,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(829,![28,-40,-14,-15,-26,11,14,22,16,-17,16,-21,-15]),(493,![5,-13,-15,-5,-28,-7,0,10,11,20,-34,40,20]),(1044,![36,19,40,-30,-5,-14,5,0,-3,-18,-10,-4,25]),(841,![39,14,-28,8,10,-36,16,-40,18,-8,30,36,-21]),(52631,![1,0,1,-1,1,2,-4,-1,3,0,-1,1,-2])]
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
theorem conclusion : AffineWireTree.Solves t9838 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9838

namespace W113Vega13.C00.N9840
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9840
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9840.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x3baba,0x1012010000111,[.raw 2 0x1df7fd5 8 0x137020135020b04]⟩,⟨2,0x1ce22,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013202]⟩,⟨2,81888,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013602]⟩,⟨2,66142,0x1112010000111,[.raw 2 0x15f7fd5 8 0x137020b04013502]⟩,⟨2,0x24732,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x2a801,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,0x287f3,0x110210001111,[.raw 2 0x35f7f55 12 0x1340132012d020308013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9840.length) := [(6169,0,0),(12367,0,1),(12339,0,2),(12310,0,3),(12291,0,4),(12317,0,5),(12327,0,6),(12360,0,7),(12308,0,8),(12318,0,9),(12335,0,10),(12345,0,11),(12311,0,12),(0x2b2c07,0,44),(6195,1,1),(12362,1,2),(12333,1,3),(12316,1,4),(12288,1,5),(12284,1,6),(12361,1,7),(12313,1,8),(12289,1,9),(12342,1,10),(12348,1,11),(12306,1,12),(0x9b8f1,1,45),(6165,2,2),(12339,2,3),(12346,2,4),(12305,2,5),(12318,2,6),(12333,2,7),(12324,2,8),(12311,2,9),(12328,2,10),(12359,2,11),(12314,2,12),(6166,3,3),(12327,3,4),(12340,3,5),(12329,3,6),(12322,3,7),(12334,3,8),(12337,3,9),(12319,3,10),(12308,3,11),(0x78f6e9,3,12),(6162,4,4),(12331,4,5),(12370,4,6),(12295,4,7),(12339,4,8),(12320,4,9),(12346,4,10),(12332,4,11),(12320,4,12),(0x30678a,4,55),(6179,5,5),(12323,5,6),(12335,5,7),(12328,5,8),(12362,5,9),(12317,5,10),(12308,5,11),(12350,5,12),(6178,6,6),(12293,6,7),(12338,6,8),(12323,6,9),(12326,6,10),(12332,6,11),(12313,6,12),(6178,7,7),(12314,7,8),(12342,7,9),(12321,7,10),(12290,7,11),(12349,7,12),(6169,8,8),(12329,8,9),(12338,8,10),(12326,8,11),(12322,8,12),(6178,9,9),(12317,9,10),(12303,9,11),(12357,9,12),(0x168384,9,35),(6162,10,10),(12358,10,11),(12315,10,12),(0x141ac6,10,44),(6177,11,11),(0x3206c8,11,12),(0x869b9,11,29),(0x2d87ac,11,35),(6172,12,12),(0x15dda1,12,26),(0x12fc86,12,33),(0xc42f8,12,48),(0x1f4d6,13,50),(0x55c63,14,36),(0x20eb1,14,49),(71245,15,44),(0x271ce,16,49),(0x1b432,16,52),(0x7bcd8,17,34),(0x1c1d8,17,49),(0x6b32b,17,52),(0x2a4ec,18,36),(0x2c0a4,18,49),(0x34e8e,18,54),(0x5efc1,19,45),(42037,19,49),(34660,20,52),(76234,21,49),(0x1984e3,22,49),(0xd5f10,22,52),(0x7000f,23,44),(0x38f80,24,32),(64453,25,49),(79956,26,32),(0x89c54,26,34),(0x852da,26,35),(0x2afac,28,35),(51880,29,29),(0x138cc4,29,35),(26672,29,44),(0xf3756,29,50),(0x299c1,31,44),(0x496cc,31,49),(0x15d7b3,32,35),(0x1f5546,32,36),(0xad6a7,32,44),(0x5ae65,32,55),(22396,33,33),(0xce89a,33,34),(57273,33,44),(0x7e0c3,33,49),(31572,33,55),(0x36c9b6,34,45),(0x10a130,34,48),(0x533bb,34,55),(0x36e869,35,45),(0xefce2,35,49),(0x6785c,36,36),(75790,36,40),(0x1b1ea8,36,44),(0x2a2a8,36,45),(0x2143de,36,46),(0x2471d5,36,48),(0x87b99,36,52),(6319,39,49),(13927,40,54),(0x37f7e9,44,45),(0xb49bf,44,48),(0x1f5e8,44,52),(0x7292f,45,48),(0x3212ce,45,50),(0xdca01,45,51),(89720,45,53),(0xad28b,48,51),(0x71281,49,50),(0x2b7cdf,50,52),(0x1f4bb,52,54),(0x10952b,52,55),(0x13229f,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(34542,![3,-3,-4,-3,-3,1,1,2,1,1,0,2,-1]),(58357,![1,-1,0,-2,2,0,0,-1,0,0,4,-3,-2]),(0x51efa,![0,1,1,-3,-3,1,1,-3,1,1,1,-1,4]),(71486,![4,0,2,0,1,-1,-1,-1,-1,-1,1,2,1]),(39399,![0,1,0,-2,1,-1,-1,-1,-1,4,-1,1,-1])]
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
theorem conclusion : AffineWireTree.Solves t9840 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9840

namespace W113Vega13.C00.N9841
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9841
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9841.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x3fd9a,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013202]⟩,⟨2,70982,0x1001010200111,[.raw 2 0x1f77fd5 33 0x130020c0402c537323302932c0829022864246423322201e6201e1d0a0f058a17]⟩,⟨2,0x2851e,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,0x43609,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020137020204]⟩,⟨2,48268,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013702]⟩,⟨2,22364,0x110101211000,[.raw 2 0x35ddd7f 33 0x2c537323302932c0829022864246423322201e6201e1d0a0f058a170130020c04]⟩,⟨2,61552,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013602]⟩,⟨2,26696,0x110210001111,[.raw 2 0x35f7f55 12 0x1340132012d020308013602]⟩,⟨2,67480,0x100120111100,[.raw 2 0x37df55f 12 0x1370134012d020208012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9841.length) := [(46591,0,0),(95017,0,1),(94906,0,2),(95651,0,3),(95060,0,4),(95880,0,5),(94814,0,6),(95767,0,7),(94673,0,8),(95590,0,9),(94898,0,10),(95074,0,11),(95344,0,12),(0x4f419,0,29),(47095,1,1),(94930,1,2),(95759,1,3),(94909,1,4),(95034,1,5),(95343,1,6),(95809,1,7),(95416,1,8),(94923,1,9),(95377,1,10),(95093,1,11),(94806,1,12),(47182,2,2),(95507,2,3),(94985,2,4),(95143,2,5),(95424,2,6),(94999,2,7),(95376,2,8),(95347,2,9),(95487,2,10),(95263,2,11),(94507,2,12),(0x60c1d,2,55),(46808,3,3),(94828,3,4),(96138,3,5),(95015,3,6),(95022,3,7),(94861,3,8),(95100,3,9),(95068,3,10),(94588,3,11),(95902,3,12),(47397,4,4),(95578,4,5),(95211,4,6),(95492,4,7),(95137,4,8),(95142,4,9),(95296,4,10),(94844,4,11),(95181,4,12),(46935,5,5),(95530,5,6),(94768,5,7),(95683,5,8),(95062,5,9),(95373,5,10),(95779,5,11),(94444,5,12),(47464,6,6),(95360,6,7),(94907,6,8),(95264,6,9),(94944,6,10),(95066,6,11),(95607,6,12),(47156,7,7),(95354,7,8),(95326,7,9),(95260,7,10),(95492,7,11),(94946,7,12),(47409,8,8),(95310,8,9),(94953,8,10),(94985,8,11),(95667,8,12),(47455,9,9),(95234,9,10),(95116,9,11),(95235,9,12),(47479,10,10),(95128,10,11),(95551,10,12),(0x5e9db,10,55),(47386,11,11),(0x191671,11,12),(18128,11,29),(0xf723c,12,12),(0x12d296,12,14),(86032,12,17),(0x40e3a,12,26),(0x40881,12,29),(0x2e8686,12,44),(0x1e5252,12,48),(0x38340,14,25),(0x4e759,14,44),(0x4c727,14,48),(0xbcd1a,14,52),(2175,14,54),(0x50722,14,55),(0x247d3,15,44),(68486,16,44),(7160,18,29),(0x27e41,18,45),(0x547ff,18,52),(0x25adf,18,54),(57939,22,44),(88391,22,52),(0x3422c,23,44),(0xf7c36,24,34),(0x63f89,24,44),(0x1adc6,24,48),(0x33750,24,52),(0x6249d,24,55),(12597,25,44),(0x50e67,26,34),(64520,26,44),(0x375ad,29,50),(0x1e23e,29,55),(0x9b927,32,34),(0xd741e,32,36),(0xebe96,32,49),(0x442f6,32,52),(0x303ea,32,55),(0xabb8a,33,34),(0xad7e9,33,35),(0x7338e,34,36),(0x61a263,34,45),(62550,34,48),(0x1c83f2,34,49),(0xe1397,34,52),(0x9abcd,34,55),(0xa93d5,35,44),(0x2bc10c,35,45),(0x8b857,35,49),(0x136be0,35,53),(0x18ff40,35,55),(0x42b1ea,36,44),(0x31693,36,50),(0x2042de,36,51),(0x139680,36,52),(0x44ec3,36,54),(14192,40,45),(24865,40,51),(1246,40,54),(3309,42,48),(0x50b3c9,44,45),(0x4ac359,44,49),(0xfdb64,45,48),(0x2b4948,45,50),(0xd3e21,45,51),(0x58f46,45,54),(0x29d37a,45,55),(0x34859,48,48),(0x881e6,48,49),(0x10f097,48,51),(0xfc6f3,48,52),(0x2099d,49,54),(0x212533,50,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(793,![24,-40,-13,-19,-28,13,14,23,14,-19,17,-21,-8]),(42901,![1,-1,-1,-2,-2,-1,1,1,1,2,-3,4,2]),(1091,![40,19,13,-25,5,-4,2,-19,3,-6,0,-1,9]),(1490,![9,-17,40,17,10,-16,-9,26,-2,-18,-12,1,18]),(1425,![22,-10,-12,32,8,-40,15,-13,20,-2,11,18,-31])]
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
theorem conclusion : AffineWireTree.Solves t9841 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9841

namespace W113Vega13.C00.N9846
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9846
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9846.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x43cfc,0x1001010101120,[.raw 2 0x1f7775f 42 0x1e3505330a310f30142c0a22041d021c04180a1128150f370535053105300a2d28240420021f0e1d2813]⟩,⟨2,0x340e8,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013202]⟩,⟨2,34255,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,47477,0x111012000110,[.raw 2 0x3577fd7 10 0x1310209040134022404]⟩,⟨2,0x68517,0x1010012000011,[.raw 2 0x1df7ff5 21 0x13602053105300220021d0218021202110a030a11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9846.length) := [(2175,0,0),(4280,0,1),(4314,0,2),(4391,0,3),(4145,0,4),(4435,0,5),(4392,0,6),(4583,0,7),(4344,0,8),(4312,0,9),(4277,0,10),(4407,0,11),(4414,0,12),(2371,1,1),(4499,1,2),(4500,1,3),(4442,1,4),(4378,1,5),(4310,1,6),(3760,1,7),(4189,1,8),(4479,1,9),(4161,1,10),(4461,1,11),(4393,1,12),(2160,2,2),(4531,2,3),(4286,2,4),(4396,2,5),(4406,2,6),(4100,2,7),(4233,2,8),(4439,2,9),(4189,2,10),(4494,2,11),(4500,2,12),(2115,3,3),(4682,3,4),(4218,3,5),(4278,3,6),(4047,3,7),(4376,3,8),(4416,3,9),(4476,3,10),(4225,3,11),(4173,3,12),(0x770b19,3,34),(0x127513,3,51),(1993,4,4),(4537,4,5),(4563,4,6),(4156,4,7),(4244,4,8),(4375,4,9),(3996,4,10),(4833,4,11),(4698,4,12),(2129,5,5),(4311,5,6),(4299,5,7),(4415,5,8),(4348,5,9),(4484,5,10),(4242,5,11),(4216,5,12),(2146,6,6),(4314,6,7),(4400,6,8),(4363,6,9),(4459,6,10),(4226,6,11),(4254,6,12),(2745,7,7),(4621,7,8),(4117,7,9),(4708,7,10),(3997,7,11),(4214,7,12),(0x42becd,7,34),(2194,8,8),(4326,8,9),(4363,8,10),(4372,8,11),(4409,8,12),(2184,9,9),(4289,9,10),(4448,9,11),(4373,9,12),(0x259315,9,34),(2107,10,10),(4548,10,11),(4579,10,12),(2042,11,11),(4086,11,12),(0x5f5d71,11,34),(0x7a3d17,11,54),(0x1c9d35,11,56),(2051,12,12),(0xc8795,12,45),(0xe2031,12,54),(0x4a1dd,14,29),(0x592e5,14,36),(0x52c5b,14,48),(0x6a2ac,14,53),(0x76c37,14,54),(0x390cf,17,45),(0x2ae03,17,49),(0x3d9f9,18,24),(0x2709e,18,34),(0x1d4b1,18,55),(93228,24,28),(92429,24,29),(5297,24,32),(0x2455b5,24,34),(0x6efa5,24,44),(0x51eaf,24,49),(0x3ee21,24,50),(0x9d71c,24,53),(0x1604e6,24,54),(0x3d47c,25,34),(0x61b56,28,34),(0x4132d,29,48),(63968,29,50),(0x60134,29,51),(0x3516c,29,54),(0x1f10e,29,55),(0x2c1c3,29,56),(32196,32,32),(30884,32,44),(0x26765,32,48),(0x3779e,32,49),(12768,32,51),(0x673a5,32,52),(0x157612,34,35),(3365,34,39),(0x236c25,34,45),(0x213791,34,48),(0x1a8479,34,49),(0x154070,35,44),(0x133e14,35,49),(0xc3d58,35,53),(0x2a932e,36,51),(0x556cb4,36,56),(37641,38,44),(43524,38,48),(53333,38,49),(5622,40,44),(0x216df7,44,45),(0x145eca,44,49),(0x182951,44,54),(95477,44,55),(0x1722fd,45,50),(0xe5c03,45,51),(0x203a69,45,52),(0xb9f51,45,53),(0x68808,45,56),(52,48,49),(0xc1a90,48,50),(0xc920d,48,51),(0xe0813,48,54),(17230,48,55),(0x3424d,48,56),(0x6c243,49,52),(0x169767,49,56),(0xa13ab,50,55),(0x407bc,51,53),(0x127978,52,53),(0x7acb8,53,53),(0xdc4ee,53,56),(0x1a81d9,54,54),(17845,54,55),(84397,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(94820,![2,1,2,-3,2,-3,-3,1,2,0,-2,3,4]),(46155,![1,0,1,-2,4,-1,-1,-1,1,0,3,-3,-3]),(541,![12,2,12,-22,40,-15,-15,-9,7,3,26,-34,-29]),(1415,![6,-21,-10,-8,-10,0,0,40,8,-7,10,-9,-2]),(0x29a13,![1,-1,3,4,0,-1,-1,1,-1,-1,0,0,-1])]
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
theorem conclusion : AffineWireTree.Solves t9846 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9846

namespace W113Vega13.C00.N9847
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9847
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9847.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x19fe53019ea894491cf60ae,0x111021000011,[.raw 2 0x357dff5 23 0x138012e012c0605370535052e052d142402200818140f]⟩,⟨2,0x496c5616ce6fdca64fef52,0x1000120111100,[.raw 2 0x1fdf55f 23 0x5370535052e052d142402200818140f0138012e012c06]⟩,⟨2,0xa767af158adc1043d95122,0x1001010200111,[.raw 2 0x1f77fd5 25 0x130020c040f38053705350531052d0f2c14240820021c1413]⟩,⟨2,0x978e13c87988c36b887a1c,0x1001010111020,[.raw 2 0x1f7757f 21 0x5380f35052d052c0220041d0218020d0a11013202]⟩,⟨2,0x176efea5cacaec6f2c55a28,0x1001210111000,[.raw 2 0x1f7757f 27 0x193805371e3505310a2d192c01281e2402200a1d14183717013202]⟩,⟨2,0x3298fa7c6b0c0c792184b6,0x1001010121001,[.raw 2 0x1f7777d 19 0x12d0205370535053205310220041d04180a0f]⟩,⟨2,0x10c6e274cab6945d02080e4,0x1012010001111,[.raw 2 0x1df7f55 8 0x12c020204013802]⟩,⟨2,0xd0a46af04e187749e680a0,0x1010012000111,[.raw 2 0x1df7fd5 10 0x1360202040138020304]⟩,⟨2,0x79eed70ed7596241fc4820,0x110201000111,[.raw 2 0x35fdfd5 27 0x13202193805371e3505310a2d192c01281e2402200a1d14183717]⟩,⟨2,0x1a017d7e1a279977cd0204,0x111201000011,[.raw 2 0x357dff5 23 0x1380132012c0605370535052e052d142402200818140f]⟩,⟨2,0xca1effcce03ba6ab1a3efe,0x110012000110,[.raw 2 0x35f7fd7 21 0x131020f3405320a24021d02180217021402121411]⟩,⟨2,0x4794674c62ef1b1d3ab9fc,0x1010012000011,[.raw 2 0x1df7ff5 21 0x136020538053105300221021c021804110a030f11]⟩,⟨2,0x1121b36e475b8c990e9948,0x1000210111100,[.raw 2 0x1ff755f 23 0x5370535052e052d142402200818140f01380132012c06]⟩,⟨2,0x17431a5c77b49a6529a3d78,0x110101010021,[.raw 2 0x35dddfd 40 0xf370535053105300a2d28240420021f0e1d281305380f35053105300a2c021d0218021604111413]⟩,⟨2,0xede378c0d744adff52202,0x111010200110,[.raw 2 0x3577fd7 27 0x5380f3105300a2c1e220220021d02180211020e0f150134022404]⟩,⟨2,0x48b724eb379c3911c59686,0x101102111100,[.raw 2 0x375f55f 21 0x538053105300221021c021804110a030f11013602]⟩,⟨2,0x1416208b63ee6defb5b986,0x1000102111101,[.raw 2 0x1fdf55d 27 0x537053514341432052e052d142402200818141301380131012c06]⟩,⟨2,0x92f21de07bbbf3b3c66fd4,0x110101211000,[.raw 2 0x35ddd7f 25 0xf38053705350531052d0f2c14240820021c14130130020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9847.length) := [(0xdda8ab1483f778823258c2,13,52),(0x7b5138e051058ee83a215a,13,55),(0x10617a99470b8b9738b0e5e,14,45),(0x411ecb56d06e16e52128108,14,49),(0x4ef2ff5291a58b3f89b3d3e,14,53),(0x11ecfe158ddaddb8db4de62,14,55),(0x5f168a7f07576bf9beee1c,15,15),(0x2ff4ef710f4978765c924e0,15,36),(0x2d5b075912e3ed0e863ceb8,15,50),(0x95c2df04c4928c6a754a92,15,53),(0x9954a7138514aa5ae7c8cc,16,32),(0xe3b1262e06c188ad469ca8,17,53),(0x931b711e1ffda37e8a32fc,18,18),(0x33c9a70ba86ecbbfbeab0,18,40),(0x7a074686579bf350f7131a,18,45),(0x5ba40212f48b9b66a7beda,18,49),(0xe56ad74802dbdc6214befe,18,51),(0x2a305e9f39782fa78d9be38,18,55),(0x214c4931b0714ace7e24cc4,18,56),(0x1cc55f67acfbc3347be8886,19,55),(0x4ea4710f6b8c1968b1b9a2,20,54),(0x2dfbe73537f0e892ea78cc,21,29),(0x64f6b7f2c65e6f42150522,21,48),(0x4f005386f68f3ab54cd31da,22,53),(0x4f8ca1fdc2221e3c9104a64,23,34),(0x16a3845478998cdad34148a,23,44),(0x1d903cb6cc1fbda53f47bf6,23,51),(0x27a1dffff4e82e55efd5d6c,24,24),(0x5661eb89e69b7566bb9be4,24,25),(0x2685e212648623a2a24a44,24,29),(0x826c62c073dffc5be109a2,24,51),(0x1ec59f5ee33f2853fd61f84,24,54),(0x2046a1af499b8f9bd14b048,24,55),(0x5f6b0a0a56e99a15fb1264,25,44),(0x1266eb1d108b84383ba9c8,25,48),(0x247540c120f632fb770eed6,25,56),(0x645c0743b09e9403dff1e60,26,34),(0x369d2070ab599a930ab61a6,26,44),(0x310e408603b5edccd4353c4,26,55),(0x1ca829f502e6eec323d8372,27,54),(0x12a8fc71590d81b6c9edac6,28,49),(0x1a6fb07dfd055e3739b17ae,28,56),(0x166052c2d1a1db536e023e,29,42),(0x770a7ea9352e0964818966,29,48),(0x452748a95f45b873811ad5a,29,50),(0x5b83549cad8c63513c5ca8,29,52),(0x10e3119b10ec086ed1cc1a6,29,56),(0x15e7a589626d7b376efe798,31,32),(0x2b8ead63004fa0694f2e6bc,31,34),(0x13167587d451afc44bdad2a,31,44),(0x12c72d76d6ddb44103a2cc6,31,55),(0x1b50c1df3affc15b012b938,32,32),(0x2f16e9604451be52b008e62,32,44),(0x253f1401b61a5bbc861c0c8,33,54),(0x1bdfd58880a07b70a503988,33,55),(0x79e20fba12ad2472c66b72,34,38),(0x3f577e3a1aff4b419f6f5c,35,40),(0x47b47fbf2291625fc47d29,38,44),(0x849703e2a47a29166dba9,38,53),(0x7df73dbbc8fe3aa1129e7,38,54),(0xbb8d3f0867d4e79b32c7a,39,48),(0x28b7768bd505462e674188,39,49),(0x72a11cc86aee181611fdb,39,52),(0x1d2942b06da9a4f6a4eb0,40,40),(0x7e62cb09b4544d3fb9b765,40,44),(0x137d9bd268361714c983fa,40,49),(0x379e4403d974a307ce3d97,40,54),(0x29bb8ed28a86e72beeaea5,42,44),(0x3c4960f108b374079ce204,42,48),(0x2435d4be8ef2a3e6b2f0fd,42,49),(0x1ac7677ac7b90f9005d03f,42,54),(0x6ae6fff1d5f2745516b75b1,44,46),(0x1eb5fa521f57c467fc734bd,52,56),(0x5c8f9f80bff4661fe7859f7,56,56)]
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
theorem conclusion : AffineWireTree.Solves t9847 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9847

namespace W113Vega13.C00.N9850
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9850
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9850.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1a164dc299aa379243ca,0x1021010000111,[.raw 2 0x1f77fd5 25 0x138020f390a3714360a35052c0a240a2210200a1d04121e15]⟩,⟨2,0x1e7be3d0cf5999d3db5c,0x1001010200111,[.raw 2 0x1f77fd5 27 0x130020c040f390a3714360a35052c0a240a2210200a1d04121e15]⟩,⟨2,0x5c9a6201f0024574b74,0x110021000111,[.raw 2 0x35fdfd5 33 0x12e0237391e373c351e342833142d0f2c02280196241e2204202a1d301801aa1b]⟩,⟨2,0x2642accc3fe8f383771e,0x1001210111000,[.raw 2 0x1f7757f 33 0x37391e373c351e342833142d0f2c02280196241e2204202a1d301801aa1b013202]⟩,⟨2,0x3eca3fada29f39b459a,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,0xf2732b58d094d867d2c,0x1010012000011,[.raw 2 0x1df7ff5 25 0x1360205390a370531053004210220021d021c021908111915]⟩,⟨2,0x8da14cb4426163e67e0,0x110012000110,[.raw 2 0x35f7fd7 21 0x131020f3405320a24021d02180217021402121411]⟩,⟨2,0x1c56d7ba319b66a2db2,0x1011020000111,[.raw 2 0x1d7ffd5 25 0x138020a390a3705350a3414310a2d28240220061d02120f15]⟩,⟨2,0x49153df0627d1e604e8,0x111101010021,[.raw 2 0x355ddfd 22 0x12a01290128012701261421461d141a01af11013502]⟩,⟨2,0x1093d42cd92363ce7596,0x1000010101120,[.raw 2 0x1ff775f 22 0x13502012a01290128012701261421461d141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9850.length) := [(0x222e1e1f2ed30637a308,12,17),(0x545f4dfdb4f9b943436c,12,26),(0xd3e610d1c5594037838,12,33),(0x54c472c1865b0670551e,13,56),(0x4153b5a277cab3eeb8f0,14,29),(0x9c8a2933885cad2c4672,14,53),(0x1443ad85e4b61ddf2e36,14,54),(0x1af69289fdd4c9a23f2c,14,57),(0xb3ee35cc933907a5a64,15,53),(0xe40205c28c9d5f9154,15,56),(0x83719f61e70043c02bc,16,24),(0x2f57cba2b9a57d5a3bc,17,24),(0x444ca1722cf3c220d44,17,29),(0x1f05a51f4b60c01380e4,17,36),(0x18c71a7a2affd03898ba,17,54),(0x35b8a2aedc7233de3a34,17,57),(0x85f40f4e68becc626ac,18,19),(0xf27ad36a5ee3f3797a4,18,29),(0x6ee82476d214f986ce,18,53),(0x20d14a94afbbb395773a,18,54),(0x11510222b4ac13700450,19,24),(0x13dd3a6510e9e05b29d8,19,56),(0x9bbac4907f1f654c5f0,20,24),(0x583c54ef0c14c729340,20,45),(0x1321deabeafbddf9ee3e,21,54),(0x431c0a5cdfde5b5130e4,22,36),(0xf0fce4c6f79601a3ec,22,54),(0x1144012fe31e139ff340,22,57),(0x27d68daf5f1ad69f5890,23,34),(0x12eb5e1564bb190dfea8,23,57),(0x15ba7c57390cd10c4d8,24,24),(0x7726e04a47a4af920e0,24,29),(0xe62af3252866f39d056,24,44),(0x54ab5d625bd3fbc916da,24,51),(0x1f24b0447de14059f5f6,24,56),(0xd127e7cafd6ff8a7762,24,57),(0x13a0faff04ef222f2df0,25,29),(0x1be696e6bbfc807d894,25,44),(0x13b4c641294ca663bcb2,25,52),(0x73b5b9a78435aa6f2f4,26,34),(0x705fb96b3690f012f96a,26,53),(0xe84e02006203b04e9d6,26,54),(0x2febd5f6d46158de64c8,26,57),(0x329c2a6becbb46e72d74,27,34),(0x1f0038df6916c67b2be,28,48),(0x10e1cfe7f258509bdc14,29,29),(0x2a5fdd360425cc39cc4,29,33),(0x134ac756bd8d8eb037e,29,46),(0xe235858a695a10be95a,29,48),(0x1b2e4c53be2886d7b008,30,34),(0xcb7ece5d07a494fad50,31,34),(0x9f3ffe3e10e1965ced2,31,53),(0x3de07a113aadccdf8794,31,54),(0x205f7330e9536d473a20,32,32),(0x3af725ab836c7f18efda,32,49),(0x56da23d671a4cf5207e,32,55),(0x776d6eed4d498854b838,33,36),(0x16205dd8061825860830,33,53),(0x1d0ea5b261caee9c778e,33,57),(0x1b74151aa5334c68dc18,34,48),(0x2426c4260ce335f6b50,36,38),(0x303e417bbc78aa29614,36,39),(0x28731719543bb82d625,38,57),(0x2a1241e7ccb364f89a0,39,45),(0x29aebdab4a019008f5a,39,48),(0x5445980ffae9f3c058e,39,49),(0x544890d2c633c8310c7,39,54),(0x1c667cd0bcb9138c73c,40,48),(0xfecb56d2bdaf1a6472,40,53),(0xb411b3f2cc06cabc901,40,54),(0x5c46ed6e00118a27714,40,55),(0xae2dd0a1774f1302ca5,40,57),(0x21dd6e7bf04f313f4de,41,45),(0x42e034b84b776ba19a,41,48),(0x3cea5e2cc0021f0709c,41,56),(0x42de11ad187a6f4ccff,42,53),(0x3c04a1481cd904d5bc1,42,57),(0x63037ab2730bb9b9d79d,44,45),(0x305b9ff5076ebdbdf06b,44,46),(0x1a2fa983b0beb1f609f9,45,51),(0x1f1f2b83fd13aaa8b6b6,48,51),(0xf99084b3869c67014f3,55,55)]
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
theorem conclusion : AffineWireTree.Solves t9850 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9850

namespace W113Vega13.C00.N9852
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9852
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9852.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x1c8760843572a0a3514e0,0x2010010000111,[.raw 2 0x3df7fd5 19 0x13a02053505330220021d021804120a0b0a0f]⟩,⟨2,0x6f6588f6e4381aeac00aa,0x1010020000111,[.raw 2 0x1dfffd5 30 0x13a024b377d3501d23101872d0328322414200e1e5e1d2c18401201a017]⟩,⟨2,0x5ccc9cf7fd566081d11b6,0x1110010000121,[.raw 2 0x15f7fdd 25 0x13a020b040a37233505340533052d0620121d041702111413]⟩,⟨2,0x4ff52b8540706c728c05c,0x11012000011,[.raw 2 0x3d77ff5 38 0x13a0437033602340331012d012c0223021d0513053a053505310a240220041204110a040f11]⟩,⟨2,0xaa421a7ddbfe5eb474dc,0x10012000111,[.raw 2 0x3df7fd5 23 0x1390131012d06053505330220021d021804120a0b0a0f]⟩,⟨2,0x3932e59615a6d38f76564,0x1000010201110,[.raw 2 0x1ff7f57 30 0x13502323a19344b304b2d042a01290328022632224620501d141201e119]⟩,⟨2,0x33c758f8e8428e6751776,0x11010200110,[.raw 2 0x3d77fd7 42 0x53a05380a3705350533053114230a220220061d02180f17053a05350531052d0a240220021d06120a11]⟩,⟨2,0x5fede9202f53e78964f46,0x1000120111100,[.raw 2 0x1fdf55f 42 0x53a053505310a2d1e240220061802110a041913053a0a3705360f31052d052c0a23061d04120a0b0f15]⟩,⟨2,0x49fee00a40a4c9d4d0e06,0x110012000110,[.raw 2 0x35f7fd7 27 0x131023739018c3401293c240a210c1d1618161716142c1201fa15]⟩,⟨2,0xbab58d160641c2ac3938,0x11011000021,[.raw 2 0x3d75ffd 36 0x13a0437033602340331012d012c0223021d0513053a0a350220041d021802120a0b050f]⟩,⟨2,0xa35c014938be0aabc64ca,0x1000020101110,[.raw 2 0x1fff757 27 0x13502193a0f372331232e142d02280a2404201e1d14180a123c17]⟩,⟨2,0x1a554c148670523cdff16,0x10010101120,[.raw 2 0x3df775f 38 0x23a0337013605350231022d022c022302220220021d0517053a05350531041d02180412050d]⟩,⟨2,0x810e6f1aee0ac032d5958,0x110201010011,[.raw 2 0x35fddf5 34 0x53a05350531052d0a240220061d02120a110a3a0f3705330218041202110210140f]⟩,⟨2,0x96643e89ec28735d1031c,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x1641038d9fa60ca18c150,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013202]⟩,⟨2,0x33656b0aaac810ca2614,0x1101010111002,[.raw 2 0x177757f 8 0x12d020b04013902]⟩,⟨2,0x259375697dfb369700030,0x120011000110,[.raw 2 0x37f5fd7 35 0x1310201b93a3c3919364b34233301c32c02280386226220541d58180614581202a71b]⟩,⟨2,0x2799663ad342b117fa74,0x1101101010021,[.raw 2 0x175ddfd 38 0x53a05350531041d02180412050d023a0337013605350231022d022c022302220220021d0517]⟩,⟨2,0x10500811eee2a45390130,0x1100100111120,[.raw 2 0x17df55f 36 0x53a0a350220041d021802120a0b050f013a0437033602340331012d012c0223021d0513]⟩,⟨2,0x2799663ad342b117fa74,0x1000110201101,[.raw 2 0x1fd7f5d 34 0x143a0f370535052e052d14240220081214110535053314230220061d02180a0b0a0f]⟩,⟨2,0x544973ba411fed28016e8,0x1012001010011,[.raw 2 0x1dfddf5 23 0xa3a053505340533052d0220061d02110a110137020b04]⟩,⟨2,0x8c93c90c19d0e3985a76,0x101101111020,[.raw 2 0x375d57f 25 0x1937783519312d2d01260a20081e421d141208114615013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9852.length) := [(0x42a194cd66582a0bc5f3c,13,13),(0x65e46928cd625a982824,13,14),(0xc332a3f0d426ea9196a8,13,18),(0x406bf326939b6fb876260,15,18),(0x39cc8b0631b34c1620664,15,24),(0x1267089b95d334fae6194,15,26),(0x4c4fe1dbd48431886374c,15,33),(0x2ce84d5264e6ea89f3808,17,17),(0xb7ffeda30493a1511b868,17,19),(0x64481f79542fac8a3960c,18,19),(0xba3542b5aec0749ff304,18,38),(0xc86643a21eb11a7fa4dc,18,39),(0x45e3c6f235c241c2868a,18,41),(0x192c7ae253ee036f00404,20,23),(0x3d1829efe1fdaf5dfd6b4,20,32),(0x62ec19a7263e90f9d5e4,20,55),(0x4ab74641548b8d192ac4,22,40),(0x16e872665dc29e0450a664,22,49),(0x6a0583df74d2935bc6a08,22,53),(0x3d39290ff4e22df47dbec,23,44),(0x43d1d7c82d6757ebc4364,23,58),(0x5b3661c0503051e842400,24,24),(0xa9f893122f9990632d62,24,42),(0x44672eb4e07e7c051d33e,25,44),(0x1aa78b52717f8677f0198,26,58),(0x1b8b12bbce013108e649c,28,32),(0x917ec89395dcda00df56,28,40),(0x11b1ea8ae3bc34ca053872,28,49),(0x2586a60b6c96b9f342c08,29,30),(0x322060125ed5c20fd8d2c,29,31),(0x4c02b0f89e90cc30e112,29,41),(0x284505134962a6bfceb42,29,42),(0x3942878b55ec064354834,30,57),(0xc84e4777f4d7b9f89ab3c,30,58),(0x10037e346e5db2915a3e0,31,33),(0x3f35f6c6f24d41bfe905c,31,54),(0x31d172f8640e575eda534,32,32),(0x7bf11d9e224a5663c474,32,38),(0x4d3467877b74f8c82b9c,32,39),(0x13447734fb348f13287a2,32,40),(0x2e5f117e8503e539948b2,34,42),(0x17516205ce4ce044469d2,36,39),(0x1c55473ac7f8aa3b689ef,38,48),(0x48774a2debaf32f23730,38,52),(0x33d03e5dadd2a35bae104,38,53),(0x1fbda602a14e45eed34f1,38,55),(0x4a4f1f872a721d38cc29,38,57),(0x3f2b124c81ab115bd9b1d,39,49),(0x284a4ce693aa3cff2a2ef,39,55),(0x3e9b3df40bea1b9754b,39,57),(0x22b0b618ec6e847696837,39,58),(0x65766f4491060bb8cad,40,40),(0x1084943bec5d8458155f0,40,45),(0x62b9dbc916379e10f5dd,40,48),(0x950dab115b332aac022a,40,52),(0x21a5c416136b09492ab8,40,54),(0x9c7f5d7714e7676c771d,40,55),(0x10f35a2872cf3113442d4,40,57),(0x2bd8a1ba6a37cabe70d06,41,45),(0x253b192f1f29f65d6500,41,48),(0x10f7b1cd2473c8304a89f,41,52),(0x24e33a10ed38bcff35a04,41,55),(0x14944d993747cf69d01eb,41,57),(0x1b37204fb7fb11a1d9783,41,58),(0x16acfb9a0665bf0cda9fe,42,44),(0x3fbf40134f77062ccf689,42,49),(0x211aff3cff26e10d154d7,42,53),(0xbfd6c7b31e12bb29ce5f,42,58)]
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
theorem conclusion : AffineWireTree.Solves t9852 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9852

namespace W113Vega13.C00.N9853
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9853
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9853.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x17e48730dea5a73a,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13802013a02]⟩,⟨2,0x646dfb204e4dfdc,0x10012000111,[.raw 2 0x3df7fd5 23 0x1390131012d06053a05350533021d04120211020f0f0f]⟩,⟨2,0x9dc4c609a56030c,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013202]⟩,⟨2,0x7cbe92d822558c4,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,0xbc1a0562b872424,0x1110021000011,[.raw 2 0x15fdff5 29 0x136020b04143705350a3105300f2d04210420081d02190a18020f2317]⟩,⟨2,0x49fc6aa5ac76c94,0x1000010101120,[.raw 2 0x1ff775f 22 0x13502012a01290128012701261421461d141a01af11]⟩,⟨2,0x5d7e809461b9f42,0x1100010101120,[.raw 2 0x17f775f 19 0x135020b040539052c0220041d021902180a0d]⟩,⟨2,0x757a09d459d9a6c,0x110101200110,[.raw 2 0x35ddfd7 35 0x4b3a01af39323564337d3201c831012a0427322404a62250203c13141103c21b012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9853.length) := [(0x34714fc1c1c9a5fe,4,56),(0x9a97358d951491d4,11,11),(0x8e1e2d8492585610,11,18),(0x6007e488d1381872,11,51),(0x17a12e48c07dd8b4,11,55),(0x28da70c152c1c212,13,53),(0x2dd6b246379a08b4,14,29),(0x8cc43e27c705f40,14,49),(0x1244f6f4cfd81e2e,14,53),(0xe49607fe3ba53c4,15,33),(0x25305fbf46293b90,15,34),(0x1fcd76f4d2ec2978,15,45),(0x33c7e1ee75911630,15,49),(0x3de103143e603b5e,15,56),(0x3c2dcb899902015e,15,57),(0x484d86958d8c7aa,16,49),(0x464fa23c9b5d998,17,24),(0x356100a9299071da,17,53),(0xe6858ab179be3c,18,29),(0x27b007b12633e1c,18,44),(0x179953f62b210522,18,54),(0x40355144581935ee,22,49),(0x1c63326ec8bf8f18,22,53),(0xb879d437771f70,24,24),(0x73f8dd631e3a6f4,24,29),(0x3bfe9cbaf49d2e0,24,32),(0x4e165dd58bc169c,24,34),(0x1c253ccd241a4856,24,56),(0x6b603c8ef2f42c,24,57),(0x6138eebce644978,25,29),(0x121c9b2f13759d04,25,54),(0xc469c42e414034,26,29),(0x54c707ba8f3ff22e,26,34),(0x7f013427095692a,26,53),(0x7757989697da7ec,28,54),(0xe2d0aa655156198,29,29),(0x14c8ebbab46d575c,29,32),(0xdebc4d570de3098,29,33),(0x6f4394d5b1727c,29,40),(0x44a0e04365285e6,29,48),(0x1c59957198c378e,29,52),(0xa967be87acdb3d6,29,57),(0x1336520fe8d817cc,31,34),(0x7d308cb2b719740,31,36),(0x7e10455448bf5a2,31,44),(0x245f7f928b6c1dc8,31,54),(0x40065e50bbadc644,32,34),(0xe02c61fe2809b9c,32,36),(0x17e600e11a6e7a7c,32,44),(0x24646f099903b444,32,45),(0x2d9ff8b307de77d8,32,49),(0x440f78447d0a2e8,32,56),(0x1424cafa0219d70,33,49),(0x1eba59e38c519468,33,53),(0x1f21f370319411c,33,56),(0x3d5fb7e938b3b61,34,40),(0x3d2515642db26de5,34,45),(0x469f2d5a6c107ae6,34,48),(0x3de2a76c16639cec,34,55),(0x359117ad3dcdeb0,36,38),(0x4e43ba488c090d0,36,39),(0xcb35203e755751,38,53),(0x1a0efbd91011e50,40,45),(0x8a51c95d626080,40,54),(0x2116223a2fc1efe,40,55),(0x6f106fe47d551c9c,44,45),(0x2aa1ccb018364f78,44,46),(0x1efe3aee7e5805c9,44,48),(0x80aacbee6bbc899,44,53),(0x12e090136b6bc92d,44,58),(0x4b9e3fb0c0f0669,45,45),(0x12c69e7832e97434,45,51),(0x3143ae76f5b42a82,48,51),(0x25ebed9ebdee7cc0,48,54),(0x46c4c002f8e376ac,49,49),(0x56cb7a55ac3446b9,49,50),(0x2d69db0ba3d8e129,49,56),(0x10f434627310e794,52,53),(0x35ef880b52bd0fd2,52,54),(0x327234521a34c7b9,54,58),(0x7b12c2e44497792,55,55),(0x7a8dabc844d66fe9,56,56),(0x803bd38d9f4ea73e,56,57),(0xe1d1e08e6c5485f,57,57)]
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
theorem conclusion : AffineWireTree.Solves t9853 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9853

namespace W113Vega13.C00.N9854
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9854
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9854.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x5f885ff97e8485b78,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013202]⟩,⟨2,0x103cb4003db1511c3e,0x1001210111000,[.raw 2 0x1f7757f 30 0x553805371e360a33052d462c022928220a1d48180212280b01a519013202]⟩,⟨2,0xa0cf8c222cdfec8c6,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,0x18742d4d93c5cdffec,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020138020204]⟩,⟨2,0x16ed49d90b0b1dc44a,0x110021000111,[.raw 2 0x35fdfd5 30 0x12e02553805371e360a33052d462c022928220a1d48180212280b01a519]⟩,⟨2,0x937c8580b93b1d822,0x1001010200111,[.raw 2 0x1f77fd5 32 0x130020c0404f13832363233048d2c1229022801962203c2201e1d0a0f09b015]⟩,⟨2,0x29eb00a1bc023d56,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x25ced1640c400489a,0x1010012000011,[.raw 2 0x1df7ff5 30 0x136021e38233723311e30052d01260c2102200e1d0c1c0c1a2811018219]⟩,⟨2,0x6e3eeb4d99e218aa,0x1110021000011,[.raw 2 0x15fdff5 31 0x136020b040538143705360a3105300a2d02210420081d041a0a18020f2319]⟩,⟨2,0x2edc46007061eef5c,0x1011010002111,[.raw 2 0x1d77fd5 8 0x12c020204013802]⟩,⟨2,0x2957ecea01dd7c6c,0x111101010021,[.raw 2 0x355ddfd 22 0x12a01290128012701261421461d141a01af11013502]⟩,⟨2,0x2247d30a0c61964c4,0x101120111100,[.raw 2 0x375f55f 33 0x1e38413723311e30232d01260c2102201a1d0c1a1c180c0f01c80b01821b013602]⟩,⟨2,0x2700bed576ff7b284,0x101102111100,[.raw 2 0x375f55f 30 0x1e38233723311e30052d01260c2102200e1d0c1c0c1a2811018219013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9854.length) := [(0x6a6e6818f63de9f178,11,14),(0x50a622ac1e2beb4ba,11,42),(0x46d30f7bd9ae9d5440,12,24),(0x2400bbd59395bc7274,12,26),(0xbfe407b9efaaf1940,13,14),(0x4d55d21c36876a380,13,29),(0x18fd0a018a3ae20e88,13,52),(0x19d58f037efcc71e4,13,54),(0x1c19f8d030bf04470,14,19),(0x171771846fa1a35d08,14,29),(0x1738259c3a52351fd6,14,45),(0x5f21a85e317cb32c22,14,53),(0xb1071b7ada65b52,14,54),(0x15e8ca9793f940226e,14,56),(0xaf3f7e8eb4bbad60,15,15),(0x48ba46385173b128,15,29),(0x3f7177dbcc15c05bee,15,44),(0x148b48d9a8d43acb0,17,24),(0x9d43a0775f1993280,17,29),(0x1ffc5e5097949b7f02,17,53),(0x828e8e84ed4e57e18,18,29),(0x1650c6dfedcd800c82,18,45),(0x5c93c60b027671856,18,48),(0xc0dacb1ed60f43ccc,21,29),(0x2299788c215d729c0c,22,49),(0xbe0ae21f4453e7876,22,54),(0x123fd8c8139c49e1e6,22,56),(0x2346a87c06f16551e0,23,34),(0xb964bc881962f36b8,24,24),(0x7ca823aa5aa8a2cd6c,24,34),(0x10892e5128b5cfbc72,24,44),(0x3565a56a2f8663f2a8,24,51),(0x9687228c655ddc008,25,29),(0x38710066938dc4f5f0,25,44),(0xd9ddcf2316054edd8,26,29),(0xb693df213cac94ccb0,26,34),(0x32541ad1a2a1d692f8,26,53),(0x14f8f7b8e8f29b037c,27,34),(0x8db63dc15fad29fe0,28,56),(0x1070e401e72489e54c,29,33),(0xe932393ffb5b37d4,29,38),(0x726bbaf65ab1cef4,29,39),(0x93f96dfcb29e628e2,29,53),(0xa08b20fb8c5fed9de,29,54),(0x37605772f9f5c7b0b8,31,34),(0x257234cfb890aa39d2,31,44),(0xb78af32e310767ba0,31,54),(0x7e0c8b72b03306ac8,32,32),(0x68f6becb80c24eb48,32,33),(0x7f623c128534be7b54,32,34),(0x2f16349d0210b00f9e,32,49),(0x339f91158e1a2d925a,32,56),(0x447feb6a39fe47fc4,33,33),(0x145e8a9082d22927e,33,44),(0x17d2cb287cf29a16e8,33,53),(0x1a42bfbd6f19780b2,34,40),(0x59b3264bc7b21af46,34,41),(0x13da2286d2194a72fc,34,48),(0x3ec54fcc2b40793318,36,44),(0xc8e93005c1bbd6a7,39,49),(0x5aa7df491553b619f,39,54),(0x1c19b51017263587b,40,45),(0x29086f65f4deac245,40,48),(0x233185724c41715d,40,49),(0x36812832c676d0915,40,54),(0x9fe7b9e42a2e67c8,41,54),(0x45440f496e3dbea4,42,48),(0x69b674cca2a66bf8,42,49),(0x6deb39617698b0c3d8,44,45),(0xe5e902766893d7697,44,46),(0x14f9c3005abfb7ce97,44,56),(0x7508550b6e172eb3ba,45,51),(0x32be6f0d06c755eb33,45,52),(0x5281ae83d45ba30ed1,48,51),(0x2e9582463aad55491,52,52),(0x34807de7598164338c,52,53),(0x55ffe3ef278bd05a8a,52,56),(0x3fafca7f82c591c1c1,54,54),(0xb8dbecd54b7ac6846,55,55)]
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
theorem conclusion : AffineWireTree.Solves t9854 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9854

namespace W113Vega13.C00.N9855
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9855
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9855.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x75cd9f3d9a1952,0x1011012000011,[.raw 2 0x1d77ff5 12 0x12b02013601340131022408]⟩,⟨2,0x26edfe4cea2822,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013202]⟩,⟨2,0x4dd32fdc560e46,0x1001210111000,[.raw 2 0x1f7757f 12 0x1360133012d022408013202]⟩,⟨2,0x36d75091180f56,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,0x26442d85cb7622,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x728d702beb128,0x110021000111,[.raw 2 0x35fdfd5 12 0x12e0201360133012d022408]⟩,⟨2,0x38bfcab501d466,0x100120111100,[.raw 2 0x37df55f 12 0x1360131012d022408012b02]⟩,⟨2,0x470d678bbe0f48,0x110012000111,[.raw 2 0x35f7fd5 12 0x12e02013601340133022408]⟩,⟨2,0xbe3786c59817e,0x1000010101120,[.raw 2 0x1ff775f 22 0x13502012a01290128012701261421461d141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9855.length) := [(0x4ea3b9ff3144908,11,12),(0x1398fa069217680,11,13),(0x18b7e9579445768,11,24),(0x6a90aee986f2d4,12,12),(0x1160138c762a6c,12,13),(0x829c571c538828,12,14),(0xaac6b8fa1a41ac,12,24),(0x3f8b319ce143808,12,29),(0x48cf01c1e4b6ba6,12,53),(0xa212b418df6c50,13,34),(0xb0e4737dd747c8,13,53),(0xa6f0647802e80,13,54),(0x9df5445ac80e8,14,14),(0x10ec17259950d8,14,24),(0x451d813bea7bfc,14,45),(0x1cda2d12751440,15,34),(0xa64cff994e0f34,15,44),(0x38776dd171ef5a,15,48),(0xe32198f3f9cd2e,17,53),(0x1f5920f35ac21a,18,51),(0x2a8b44b5b9c792,23,44),(0x1d86fba7b55b980,24,34),(0x15f0062eda4c3a,24,44),(0x3931fa86d6d8c8,24,51),(0x5d3abd23fe45d4,25,34),(0x728b924e341096,25,44),(0x1e5f084273e7e9c,26,34),(0x3e15d7e2b6b3c4,29,29),(0x83314f5366dc2c,29,32),(0x4f2c075a922fbc,29,33),(0x12bb391dda8ee0,29,34),(0x116fde6d9907ab0,29,35),(0x212a104428219d6,29,52),(0x8c530cfa54f970,29,53),(0xac8324a5a1d728,29,54),(0x762a780218ca0c,30,34),(0x155d799566eab68,31,34),(0x557e7540b72230,32,32),(0x1bafef167658e48,32,35),(0x2d10258c969df64,32,36),(0x1cd05a01f241a,32,40),(0x2a39f816882f44,32,44),(0x5934608d1146f0,32,45),(0xc785b8072cc4d4,32,49),(0x2c8cffd3d234b2,32,52),(0x19542a33cd75cea,32,53),(0x37aa6463169410,33,44),(0x1599d5acb8e882,33,49),(0x5afaf01e874074,33,53),(0xa1273cbc2b7c0,34,41),(0x52dda3591a9e38,34,54),(0x3235e83658e6c56,35,45),(0x1b1da44e3eb8f9c,36,36),(0x1d14e33ddfce40,36,40),(0x85bf0178ab6fc2e,36,44),(0x3b946e7eef04e14,36,48),(0x1ec65fbe81683ba,36,50),(0x1af9949b6cb5594,36,51),(0x399201ed8ce43,40,45),(0x1b4d8bc594cd2,40,48),(0x149a2a857c2069,40,51),(0x1292a5aaf9d88d,40,52),(0x2b081914c4e34,42,45),(0x687186623922f,42,48),(0x60c63e977faabf,43,44),(0x3c43d0e029caa5d,44,45),(0x1630ff8520f9fd8,44,46),(0x4969217078249c5,44,49),(0x1cac36ef357d94b,44,53),(0x1c533cd10cc9d6d,45,51),(0x1a14a2fce475726,45,52),(0x7f8262b5086f4b,46,49),(0xa8defc9e5af6d1,48,48),(0x1fbb0b4a487a7d8,48,49),(0x2bc5f834eda2187,48,51),(0x2e8093e9c4f8a39,49,50),(0x697fd370003ca0,49,54),(0x21a71b6eee11373,51,51),(0x9eb3b09cf32317,51,53),(0x39714ea07af45b,52,52),(0x424bd8c33dc01c2,52,53),(0x17d371bfe01e256,53,53),(0x988442b099060a,54,54)]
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
theorem conclusion : AffineWireTree.Solves t9855 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9855

namespace W113Vega13.C00.N9861
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9861
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9861.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1af318ae3883e8695e4,0x110010000211,[.raw 2 0x35f7ff5 27 0x13a021e383c3423333732053001270a240c210a1922181a117817]⟩,⟨2,0x2e9cab53e1011c7dec0,0x110010000112,[.raw 2 0x35f7fd7 21 0x13a020f3405320a24021d02180217021402121411]⟩,⟨2,0x486874b5522829dead4,0x110020000111,[.raw 2 0x35fffd5 29 0x13a020a330531052d0a240220021e021d02190618021704120a031419]⟩,⟨2,0x118eed17a7d83bca962c,0x120010000111,[.raw 2 0x37f7fd5 21 0x13a023c3819343c33012901260a210a1418125511]⟩,⟨2,0x218d5ea0d3a6ce457ec,0x1010012000011,[.raw 2 0x1df7ff5 27 0x13a01340133022408053105300220021d0218021202110a030a11]⟩,⟨2,0xcfea0ca8ba51186c5f4,0x10110200110,[.raw 2 0x3dd7fd7 38 0x4b3a02c53801e13301963102c5300429062705ee2401fa221e1d1e180a1004a6190134020b04]⟩,⟨2,0x505511c7c42e9e59384,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020138020b04]⟩,⟨2,0x399757185304c3ed5b4,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013202]⟩,⟨2,0x1a58c72a42d2336dae4,0x1020011000011,[.raw 2 0x1ff5ff5 31 0x13a013401330224080a3a053705310f2c1e220820061d021c061808111915]⟩,⟨2,0x548c36704778398f7a0,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x432054b887e7c7083a4,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,0x17a823f97d1ba23cc,0x1010011000012,[.raw 2 0x1df5ff7 27 0x13a01340133022408053a053905380530021d0218041202110a11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9861.length) := [(0x59595cf80accdd3b620,1,21),(0x2b3cfde690fcd4d4b350,1,26),(0xebd7c19e73a5525110,1,38),(0x31832ad3960783e0f00,11,42),(0x86557ec0e94d95ab648,13,44),(0x1baae978a6ba677d940c,13,56),(0x6cb85594726008237a0,15,44),(0x114773e48bc81c9e964,15,56),(0x925b5c8bce117ff3478,16,33),(0x67b59afc2b2b3932908,16,44),(0x18fd518e9020b0fc897c,16,54),(0x2d6249f59c9211756fc,16,56),(0x444476ed6ff0c084250,17,17),(0x5c2426903eb4c60e790,17,19),(0x41e1efc39882e743568,17,24),(0xa61142ffa62ef37a08,17,29),(0xfbd8927d485cc143d4,17,39),(0x2ca9efec8d4ac05e740,17,49),(0x132174df333af3cfc670,17,58),(0x87802bc40ce84e307d8,18,18),(0x2582df028af6540ed58,18,48),(0x496c0e131bef7079c4,19,38),(0x432f309586d60d022e0,19,58),(0x809fc39263a5d393cee,20,51),(0x24eb08e8ef02aa3bf00,21,24),(0xa264bec97bfb62edc90,21,29),(0x7b876ba0333aad25b0,21,36),(0x95cf83314fc471dacc4,21,49),(0xab2c8494eb0d12a248a,21,51),(0x71a4d83b87dc2656dc0,22,24),(0x28a7e6f6e9af3cc5a8e0,22,36),(0xd1ea4a135921d9188f8,22,49),(0x9c031007e15fb7ef54c,22,57),(0xb3c44be11f8c5c84eb0,22,58),(0x1626e1bcbce5c5d66d0,23,44),(0x114a7c9d8e9e8a39ad46,23,51),(0x9467d6a23fdc11d0dac,24,50),(0x238e87992c87ae603a30,24,52),(0x1e33bbb166977a4f1a8c,24,54),(0x324b8df15066f4932a30,24,56),(0x6f433a1064598b152f0,25,26),(0xe5b073ecc891b8b813c,25,44),(0x3000019d854cb4abfa4,25,52),(0x21f6d7815a24685a21e0,26,35),(0x11e5bcfd89cc345dcca8,26,49),(0x13a1178d30dd6bbe811a,26,51),(0x5eb7a87eb9903077148,28,48),(0xc177268b0c9c1de5a8,29,29),(0x76731e9220a64587c80,29,32),(0x681d0cc70fedbbb51a4,29,33),(0x1be09156c194702036,29,42),(0x2e50db2a3ddb2157ce2,29,50),(0x4a12a9a3eb5bf895b0c,29,53),(0x1f2d4acf5839c4ee07d4,29,54),(0x6479cccf11787ac7398,29,55),(0x3ea9bdda285a2e14060,29,56),(0x9688a12bc2a29bec314,30,52),(0x392c986290e0ed1f4c20,30,56),(0x159e0fc6b0994d8b7de4,31,51),(0x39d08aabb292df298f0,32,49),(0x9c62bafd3c63ffa74c0,33,36),(0x4293686ff558332b780,33,49),(0x2df0172f5b505824d0c,34,42),(0x1105023aafd5438e9c8,36,39),(0x55b031eec6e058281c8,36,40),(0x2d2fe63369681861884,36,42),(0xae33f459fa58c4001b,38,51),(0x161dadfd44fcc5ea422,39,48),(0x2689dd0a92bbc5ed606,39,49),(0x43ff40735a433c8f60,39,51),(0x6af7cd043ce2361ae0,39,58),(0x140a97f6221c500d7ec,40,44),(0x23d1f420655210810c4,40,48),(0x39266e4365a57025a5c,40,52),(0x1d9dd6debc544db01d,41,51),(0x3477a453ca8631aa08,41,52),(0xaa286eba09733fbd30,41,56),(0x3128d2ffe1c27d266c4,42,51),(0x671deca24497e90ce0,42,58),(0x14e791541deafffe7448,52,57)]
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
theorem conclusion : AffineWireTree.Solves t9861 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9861

namespace W113Vega13.C00.N9862
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9862
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9862.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xbf22cf9adffe11744,0x110010002111,[.raw 2 0x35f7fd5 6 0x13902013a02]⟩,⟨2,0x4a42fead40ea71b8c,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013a02]⟩,⟨2,0x71d6d6e653e2ddd0,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013202]⟩,⟨2,0x44a6ef06aa3fe0cd8,0x12010000111,[.raw 2 0x3df7fd5 8 0x13702013a020b04]⟩,⟨2,0x370527681919d8e98,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020138020b04]⟩,⟨2,0x259895c802a7bf538,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x2d41768b7a14280d0,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,0x116c15e3123e49108,0x120100111100,[.raw 2 0x37df55f 8 0x138020b04012b02]⟩,⟨2,0xdc9e366fff5f7368,0x110100211100,[.raw 2 0x35dfd5f 27 0x138020b0405340f330a311430052c1e240a23021908120a0c1915]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9862.length) := [(0x20d183e663e4f0dfa8,1,54),(0x5ac799c3e6fad4600,11,19),(0x789bc18f20fd96360,12,19),(0x11e60b7aa430baadb8,12,26),(0x33d0fb893eabd2820,12,54),(0xb328ade8d6f3b2ce,13,29),(0x1021cee013cd8050cc,13,36),(0x3f58e2cda741d2c18,13,44),(0xdf490ba9429d6a398,14,34),(0xe9033e7e62526c490,14,51),(0xb0e6e6feb3dede16,15,36),(0x59ea640914c38d048,15,56),(0x47c679de6c91e7400,17,17),(0x5606552a363a262e0,17,51),(0x2d84ae25ec28a8d12,19,29),(0x6cda9c31db1632bac,19,54),(0xc5cae370ee9702178,19,57),(0x545cc5f9046127bfc,21,29),(0xc8f33f5e653524d20,21,34),(0x17824a20274370ad32,21,36),(0x1b0f5f999c298407b8,21,49),(0x62626b8463a4a6e70,21,51),(0x773749f95538bfca0,22,49),(0x784156777a0764ee8,22,57),(0x1516f8b1a3ba3ff12c,23,36),(0x125ba604bd762f7a0,24,25),(0x38e6b48de772d2b20,24,26),(0x4e2186dbac7d99da8,24,33),(0x5a0b26b715c55a2a8,24,49),(0x7700c40ff904d2e94,24,50),(0x234fb77c7a096d1030,24,51),(0x302055e0a423ea15c,24,54),(0x12bd433f8925a1bdcc,24,55),(0x9e632311b9aba3b60,24,56),(0xd35cd1161319aad68,25,45),(0xf8f2eeda445f7cf98,25,57),(0x1807a1d4f7420e036,26,29),(0x2f4f5c98e094a7b500,26,34),(0x4ad857bc2be3e22a2,26,36),(0xa95ac0e384391e3dc,26,49),(0x143b06a2d8b39ff54,26,57),(0x5036c0bc23f07899e,29,33),(0x2beb38bf44a3f3eac,29,35),(0x3eb4532bd164816a,29,41),(0x9a8523f3494f0b34f,29,46),(0x119e44269e66459902,29,52),(0x5138cef6c07d0b986,29,53),(0x8903937d3d7ccae39,29,54),(0x111f1c4a366675f2a,29,56),(0x72b9f43c00dc8ef78,30,56),(0x7b7da846044f03486,31,36),(0x1bee2662d44dc6110,31,51),(0x20599d7fe69abb810,32,51),(0x3289b4be310cac9c40,33,34),(0x84cd836d96a00e842,33,36),(0x246b9be3269d530ca0,33,49),(0x1c6c793cb8912d1aa8,33,57),(0x2b3d3cc2bb45d696c,34,42),(0x24c62919373e198a0,34,55),(0x1b429f68d4a09ab3a,36,40),(0xa352bbe63f9fc49f,36,41),(0x14d1b143df2d3179ea,36,54),(0x448d7507cdb02ccab9,36,55),(0x2290f280474b9c758,40,44),(0x14f8dff1265e2de16,40,48),(0x13c3c134d3c4b40e,40,52),(0x103f85fda44647730,40,56),(0x285bfc0f07d2f54704,44,46),(0xac1dddeb6d5bc8c38,44,57),(0xae9bc442c5aed53d4,45,48),(0x301131431a4f4be082,45,52),(0x1e1e95455883ca2090,45,56),(0x1ade56776cef7c8ee,48,48),(0x1ebd9e3a549e3d1ad8,48,49),(0x4596da04301a88de2,48,51),(0x130ad4252394be3704,48,55),(0x134d04e02eb3e663ac,49,56),(0x12093ea1c30acd7800,50,51),(0x31ff4f2142fd8175e0,51,52),(0x11ab55a187fb1e5fc8,51,55),(0xd7ce93b1e850ac722,54,54),(0x3e85cf5b8e2ea4eaec,54,57),(0x26cd12c112ffb5d68,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t9862 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9862

namespace W113Vega13.C00.N9863
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9863
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9863.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x2e99f,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013202]⟩,⟨2,64127,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013902]⟩,⟨2,96515,0x12010000111,[.raw 2 0x3df7fd5 10 0x137020139020b020306]⟩,⟨2,0x328e1,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020138020b04]⟩,⟨2,52826,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020139020304]⟩,⟨2,0x2d176,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,0x31c6f,0x110210001111,[.raw 2 0x35f7f55 12 0x1370224020b020308013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9863.length) := [(3472,0,0),(8144,0,1),(7775,0,2),(8046,0,3),(8374,0,4),(7993,0,5),(8008,0,6),(7202,0,7),(7228,0,8),(7909,0,9),(8238,0,10),(7489,0,11),(8220,0,12),(0xe1254,0,44),(0x14128a,0,49),(3555,1,1),(6767,1,2),(8120,1,3),(7674,1,4),(8078,1,5),(8109,1,6),(8528,1,7),(7766,1,8),(7403,1,9),(7860,1,10),(0x832725,1,11),(6780,1,12),(0x86f69,1,45),(0x1e5e77,1,55),(0x7022c,1,56),(3386,2,2),(8532,2,3),(7765,2,4),(8123,2,5),(8105,2,6),(8865,2,7),(7502,2,8),(7441,2,9),(7855,2,10),(7493,2,11),(6324,2,12),(0x3fb244,2,49),(4373,3,3),(7866,3,4),(7235,3,5),(7270,3,6),(7133,3,7),(8631,3,8),(6900,3,9),(8484,3,10),(8622,3,11),(8498,3,12),(0x40e70d,3,45),(0x167fe9,3,56),(3839,4,4),(7698,4,5),(7690,4,6),(7977,4,7),(8071,4,8),(7477,4,9),(7776,4,10),(8091,4,11),(7631,4,12),(3858,5,5),(7742,5,6),(7699,5,7),(7850,5,8),(8114,5,9),(7501,5,10),(7827,5,11),(8081,5,12),(3860,6,6),(7689,6,7),(7845,6,8),(8137,6,9),(7476,6,10),(7809,6,11),(8082,6,12),(3427,7,7),(7464,7,8),(8563,7,9),(7834,7,10),(7606,7,11),(9037,7,12),(0x1065d4,7,44),(3949,8,8),(7275,8,9),(8486,8,10),(7892,8,11),(7831,8,12),(4358,9,9),(6973,9,10),(7199,9,11),(7174,9,12),(4051,10,10),(8381,10,11),(7782,10,12),(3975,11,11),(7722,11,12),(0x8a9bc,11,19),(89312,11,25),(0x4a922,11,29),(0x676da8,11,36),(0x3d08a,11,48),(0x1752ee,11,50),(524,11,51),(0x24b3d8,11,55),(3102,12,12),(0x22f665,12,48),(0x190eb,14,29),(0x7fea0,14,44),(0x48425,15,44),(0x30c55,15,49),(65375,16,55),(31479,17,29),(0x4a093,17,36),(0xaf244,22,49),(0x39a1c,23,34),(0x79e67,23,44),(21189,24,33),(14481,24,44),(0x49a3b,24,49),(0xb0aba,24,50),(0x216a9,24,55),(0x3b714,24,56),(0x26e16,25,44),(0xf4811,26,34),(0x423ea,26,44),(97428,28,49),(0x5cfb8,29,35),(300,29,49),(0x1144e2,29,50),(0xa9bb3,29,52),(0x3eaaf,29,54),(0x4c3ae,29,55),(0x6bcde,29,56),(0x33287,30,34),(0x65aaa,31,49),(0x354eb,33,34),(0x25cc1,33,36),(0x851ad,33,45),(0x1390e3,33,49),(71803,33,56),(91826,34,38),(0x36cf08,34,45),(0x3d6ced,34,46),(0xe5eb1,34,52),(0x66bf9,34,55),(0x10dc65,34,56),(0x82a17,35,45),(0x1a3987,36,44),(0x3d82db,36,50),(0x6bace,36,52),(0xdf414,36,54),(0x2c0e5d,36,55),(0x380032,36,56),(0x4c4c8,44,45),(0xf103e,44,46),(0x7303c,44,48),(0x1dcce,44,54),(0xe6ced,45,50),(0x11b294,48,49),(0xcb55c,48,56),(0xa5a7a,49,50),(0x20781,49,56),(0x73eb1,54,55),(0x8b14f,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(346,![14,-40,-24,1,-25,11,11,16,2,-4,10,-1,-25]),(429,![37,4,7,32,40,-7,-7,13,-21,-33,-4,10,-26]),(954,![26,30,-40,-39,7,9,9,-5,4,-9,-6,7,-1]),(1419,![9,-21,-33,15,1,7,7,31,-3,-13,-5,-4,-40]),(19532,![4,1,-1,-2,1,2,2,-1,-3,-4,0,-1,2]),(1286,![40,3,12,-16,-16,-12,-12,13,24,-5,-19,18,-1]),(1786,![1,3,-2,40,6,-10,-10,-13,23,-38,28,22,7])]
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
theorem conclusion : AffineWireTree.Solves t9863 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9863

namespace W113Vega13.C00.N9865
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9865
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9865.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x42b4de71c82986a6120,0x1010010000211,[.raw 2 0x1df7ff5 21 0x13902053105300220021d0218021202110a030a11]⟩,⟨2,0x36f53c51b408180b93a,0x1020010000111,[.raw 2 0x1ff7fd5 23 0x13902053305310a220220021d021c021802120a030a13]⟩,⟨2,0x144d5323a5e98465630,0x110110200110,[.raw 2 0x35d7fd7 8 0x12f022204013402]⟩,⟨2,0x178f1bd8808a5f8ed32,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013202]⟩,⟨2,0x6d01981b0543d09390,0x1101012000011,[.raw 2 0x1777ff5 25 0x1380205390a340a330a30052c142402210c20021d04181415]⟩,⟨2,0x251385406e78cf503d4,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x85f0ab2e83f9f1fe3c,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x12337daa8a6b1ff64,0x110112000110,[.raw 2 0x35d7fd7 6 0x12f02013402]⟩,⟨2,0x79cccf217fe70db184,0x1101021000011,[.raw 2 0x177dff5 25 0x1380205370531052d052c0f2405220520011d011903180a15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9865.length) := [(0xab47ea35ef114b488,1,15),(0x74f790de6900990e3ec,1,17),(0x88ed64738c90972ad5c,1,26),(0x711e51ef97549dcd988,1,33),(0x5a463d92611102bd648,3,15),(0x1e76634f83668c20860,3,16),(0x6c79d107a3644fd7f8,3,25),(0x1fdbeffdf3803241f84,3,32),(0xa63802cdad34fe6254,3,40),(0x91bc9ab229e6253644,3,41),(0xad9c878b0a68e7e899c,4,26),(0x1dcc6839aeef2fa8918,13,49),(0x83190ecf0f469373b0,14,29),(0xac5b50ac65a6ac41498,14,36),(0x146adbe11fffeb67966,15,48),(0x3bf3285a619e089f74,16,24),(0x1988bb205cef3d5ad78,16,33),(0xd2f48d362880d02d50,17,17),(0x3a0b4248bce62266414,17,24),(0x18260db166c914e9304,17,49),(0x52db09860e668a64228,17,51),(0x8f5466753f58c25408c,17,56),(0xa41a42f102d96e48228,18,36),(0x27ebac57c07076d79ce,18,51),(0x55b6916efc341360b8,19,24),(0x4c861eb963cd5e6e7e6,19,56),(0x1fd5dec8f8eb40f870c,20,24),(0x50ab5c3ec4e59528ac4,20,34),(0x88a8bf6b30855799ac,21,29),(0x5a1f5e15f3c327d734,22,24),(0xe06931840a8c2a79e8,22,29),(0xa028d92ccd25b38078,22,34),(0x3ed337e7dc6a74e936c,22,49),(0x4f2ae4cbae528ae9344,23,44),(0x3089ab4fa50ce2fe5a8,23,51),(0x39dbfee6cca897b48a4,24,32),(0x286ea960b1d905b056,24,39),(0x2de6de003477578b3c,24,42),(0x6f21c7bad50d22e7e9c,24,52),(0x8091891a3dac7041bc6,24,57),(0x104dc7bbf3e03400e94,25,32),(0x1e514e34d12995708c8,25,44),(0x9e6b0cadc8d0b0fc7c,25,45),(0x2ae127ec2558bce8968,25,52),(0xfa662475432a26d9f60,26,34),(0x47e74c502b4106e7cc8,26,49),(0x1e0d14d109de44f0518,26,51),(0x62fc28e3107a959ee04,27,34),(0x48372029872d98f86b8,28,34),(0x89d817511eed13cb752,28,49),(0x1a03b4c3e3585d3e510,28,51),(0x160651e249eae1c80e4,29,29),(0x244ecfaa9ebc9789e88,29,32),(0x5df1c9d8c8a93b37cc,29,38),(0x17f1013c7aa3864298,29,41),(0x3818c4a681998cf84e,29,42),(0x66d3750f36895bc8832,29,55),(0x69cec8562e48de6d9a,30,44),(0x370748be6575862d220,31,36),(0x6a6c85aaa23bc136c6c,31,51),(0x1ac46075efb3c92aef0,32,32),(0x1208199334063b26bb0,32,45),(0x857c2ba5e6ab58d68e,32,49),(0x1b1700a503bc9cd4cea,32,51),(0x151b35fd87c0c011fa0,33,44),(0x11a3e218f7b0cc3b2d4,34,39),(0x7c4bc7e6b2142434d8,34,41),(0x3dc3b53059784d5f40,34,42),(0x925c8caa86817c60d6,36,40),(0xc0702fa97f43b6f7b6,36,42),(0x7ab4259322d927b288,38,48),(0x2b739fc745d16391d9,38,49),(0x20592bd79dfcdf01f99,39,49),(0x3918a727c7dd07e6ec,40,44),(0x4e3b33d2a584215b33,40,45),(0x8db14550c725dd6a91,40,48),(0x3cef12931330506a3,42,56),(0x146f152fa3e4a85123c9,48,51),(0x1524e14ad31961fb348,49,52),(0x193b7f281fe8e731fb0,51,52),(0x252271b161e88cce1e9,56,56),(0x2625ff09634a5baba227,56,57),(0x1574c7343c411907c0c6,57,57)]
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
theorem conclusion : AffineWireTree.Solves t9865 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9865

namespace W113Vega13.C00.N9867
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9867
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9867.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x6647e,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13602013902]⟩,⟨2,0x40e95,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,20369,0x12010000111,[.raw 2 0x3df7fd5 8 0x137020139020c04]⟩,⟨2,50965,0x1101012000011,[.raw 2 0x1777ff5 23 0x138020a370f340f3305301e240a2204210c2004181913]⟩,⟨2,8781,0x1001010201110,[.raw 2 0x1f77f57 10 0x13a0201350224022306]⟩,⟨2,87872,0x10120111100,[.raw 2 0x3ddf55f 25 0x5370531052d052c0f2405220520011d011903180a15013802]⟩,⟨2,0x23efa,0x1002010101110,[.raw 2 0x1ff7757 6 0x13a02013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9867.length) := [(6709,0,0),(13547,0,1),(13766,0,2),(13946,0,3),(13555,0,4),(13564,0,5),(13576,0,6),(13768,0,7),(13438,0,8),(13435,0,9),(13400,0,10),(13559,0,11),(13798,0,12),(0x578613,0,44),(6762,1,1),(13311,1,2),(13397,1,3),(13210,1,4),(13517,1,5),(13549,1,6),(13629,1,7),(13770,1,8),(13809,1,9),(13815,1,10),(13160,1,11),(13235,1,12),(0x11fae1,1,45),(5838,2,2),(13136,2,3),(13763,2,4),(14182,2,5),(14195,2,6),(14135,2,7),(13343,2,8),(13333,2,9),(13350,2,10),(14159,2,11),(13023,2,12),(0xa0aefb,2,34),(0x52a302,2,49),(0xe0c35,2,51),(7080,3,3),(14785,3,4),(13575,3,5),(13556,3,6),(13913,3,7),(12975,3,8),(12943,3,9),(14126,3,10),(13429,3,11),(12769,3,12),(7339,4,4),(13642,4,5),(13633,4,6),(14186,4,7),(12672,4,8),(12682,4,9),(13663,4,10),(13550,4,11),(13608,4,12),(0x2f101,4,33),(6741,5,5),(13458,5,6),(13324,5,7),(13625,5,8),(13615,5,9),(13710,5,10),(13465,5,11),(13766,5,12),(6736,6,6),(13296,6,7),(13621,6,8),(13614,6,9),(13712,6,10),(13473,6,11),(13744,6,12),(6712,7,7),(13437,7,8),(13421,7,9),(13986,7,10),(13151,7,11),(13130,7,12),(7065,8,8),(14128,8,9),(13282,8,10),(13588,8,11),(13646,8,12),(7063,9,9),(13273,9,10),(13597,9,11),(13638,9,12),(6407,10,10),(14361,10,11),(14322,10,12),(0x9f517,10,36),(6670,11,11),(13965,11,12),(0x27346,11,25),(0x1bc38,11,44),(0x18fb26,11,56),(6884,12,12),(4114,12,26),(15332,12,33),(0x274810,12,54),(0x485371,12,55),(0x39a492,12,58),(0x2d09d,13,52),(0x66490,14,36),(0x161551,15,36),(24190,15,55),(83174,15,58),(0x2fa3c,16,49),(0x124709,17,36),(29273,18,44),(0x1f6d0,19,36),(0x39919,20,49),(0xe580d,21,36),(0x616b0,22,49),(85258,24,29),(0x1c256,24,44),(10664,24,49),(0x22d77,24,51),(0x2ef35,24,55),(0x1d535,28,36),(25947,29,33),(10471,29,45),(0x66ab3,29,49),(0x21777,29,52),(0x2f101,29,53),(0x675b4,29,55),(0x7b37d,29,56),(0x67be0,32,36),(0x81700,32,44),(0xbaf2c,32,55),(0x64210,32,56),(0xa452c,33,34),(0xe5e7d,33,36),(0x41f76,33,49),(0x7f4ab,33,51),(0x1f31c6,34,45),(0x3c730,34,46),(0x2b8fa,34,49),(0x810f3,34,52),(0x207756,34,53),(0x21e2ee,34,55),(0xb396d,35,45),(61547,35,52),(0x3ab70,35,56),(0x14443a,36,50),(0x2e3f6a,36,53),(0x1e4082,36,54),(0xd6012,36,55),(30988,40,56),(0xa954d,44,45),(13034,44,46),(0x75784,44,48),(0xee1db,44,55),(0xd1046,45,51),(0x73cb6,45,56),(0x5f894,45,57),(0x1c39f6,49,54),(0xf0db8,49,55),(68418,49,58),(0x390c3,51,53),(0x922f1,51,55),(0xeffb5,51,56),(0x9ceff,52,56),(0x1664d8,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(869,![15,13,-30,-22,21,12,12,-4,-5,-5,-20,40,-6]),(202,![4,-3,3,24,33,3,3,19,-17,-17,-12,-19,-40]),(5049,![2,-11,-40,-9,-1,11,11,12,-3,-3,6,0,-17]),(46309,![1,-1,0,3,4,0,0,1,-3,-3,2,1,1]),(761,![6,-10,2,28,40,0,0,8,-28,-28,16,11,9]),(2124,![15,-9,11,-20,16,-7,-7,-24,5,5,40,-18,-23]),(231,![5,-16,6,-40,10,19,19,-24,-3,-3,-7,37,26])]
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
theorem conclusion : AffineWireTree.Solves t9867 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9867

namespace W113Vega13.C00.N9868
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9868
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9868.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x13a0a1dd4f04ea0df2b2,0x1001010100112,[.raw 2 0x1f777d7 10 0x130020c04013a020304]⟩,⟨2,0x1aed6c90342e9cd57f4,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13602013902]⟩,⟨2,0x10dff1f448be4e703a04,0x1021010001011,[.raw 2 0x1f77f75 25 0x12c020f3a053605330a320a3114230a220820081804131915]⟩,⟨2,0xa83d1be0d3914c98592,0x1021010100110,[.raw 2 0x1f777d7 27 0xa3614330a3205310a2328220220021a041802111915013a020304]⟩,⟨2,0x1139d5f32d3efa1324b2,0x120101010001,[.raw 2 0x37dddfd 23 0x13a0205370533052c0a230220021a0214021102100f13]⟩,⟨2,0x19226216959afc10a476,0x110102010001,[.raw 2 0x35dfdfd 23 0x13a020a340f330a310f301424021a061102101e031413]⟩,⟨2,0x31ebac2f5f4fa3b5b22a,0x110101010002,[.raw 2 0x35dddff 10 0x13a020130020c020306]⟩,⟨2,0x525fe3346cdcdf23a5a,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013202]⟩,⟨2,0x58ce8339ff2cb50c104,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,0x1a4cc0e3f5ef9ae5908c,0x10012000111,[.raw 2 0x3df7fd5 14 0x137013401310224080139020c04]⟩,⟨2,0x2b9292a987678b22be08,0x12010000111,[.raw 2 0x3df7fd5 8 0x137020139020c04]⟩,⟨2,0x21b21759d220251a461c,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x39a6b1422c4e349391e,0x1010101112,[.raw 2 0x3f77757 10 0x130020304013a020c04]⟩,⟨2,0x1388df43c8609811002a,0x1110021000011,[.raw 2 0x15fdff5 40 0x13a01380131012c02240223020c020f0f390a370a310a300a2d052c142402210420021d0c181e17]⟩,⟨2,0x8e05a8d84b4d90606fa,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0xb06da20de9a1759e00,0x110010200110,[.raw 2 0x35f7fd7 23 0x1310222040f3405320a24021d02180217021402121411]⟩,⟨2,0x60dce2931a3bad272da,0x110110200110,[.raw 2 0x35d7fd7 8 0x12f022204013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9868.length) := [(0x2e164cc468a1262f2328,12,26),(0x4accf6264eeab4ba4ee8,12,31),(0xcb752c676d0684bf3f2,13,48),(0x5de85906bb3554bb473a,13,56),(0x44d9b22099faec779332,15,48),(0x15aa2955920b8825a814,15,56),(0x3067645aa9440445a7c,16,16),(0x1831f09e065a19b2fecc,16,17),(0xb3da53a6cc17c6a6df4,16,18),(0x53236c622bae5319690,16,31),(0x20fdacd76c406f277c70,16,33),(0x1a9610e6fa45fec1d446,16,44),(0x4c76906a0cfa0b14b962,17,49),(0x3e48abbf460622736706,17,51),(0x3bf3e281d2bf8268cf92,18,51),(0x97853b8e57284975076,18,56),(0x3d067449406177951108,18,57),(0xbf5925ef15792605378,19,19),(0x519c429856ce30c90d38,19,56),(0xee637af8c56ec5903c,20,36),(0x1ae10e1fae95f2acbf4c,20,50),(0xa0b47571c9650836c5e,20,55),(0x71243a13e0582706bb0,21,48),(0x1e034d5661ea3b83cb46,21,49),(0x26917f35613b242ed2ea,21,55),(0x1344202600841ba38030,22,35),(0x241d64a443a56ba54486,22,44),(0xb9984692ce5a621baf06,22,49),(0x2b2c8b063246e346964,24,24),(0x1d42830f65608473f188,24,29),(0xabb63604e4516ac4c,24,39),(0x805d234e13ed53dce8a,24,50),(0x32f407787d0086afa870,24,51),(0x1a27034a13502cbd720c,25,52),(0x3852a64f515332898a0c,26,26),(0x2195da0ab68081a9d34c,26,34),(0x3a77b78fc1362bb6032a,26,49),(0xe26e3690c27872e0e6e,26,58),(0x1dc257292b80a12df458,27,36),(0x49f2cfdf83b5be6cbb6c,27,49),(0x209b8f844aea964672f6,28,49),(0x11cfaf486afda5f7edb0,29,29),(0x4c2b6e578f45f075a03c,29,58),(0x7f5bcce667e4bf6d91c0,31,34),(0x8d841224230cbf90277a,31,49),(0x79950c568a117cd4d332,31,51),(0x86a80a6ab0742fcad5bc,31,58),(0x4724cb2f6597edc6f3b2,32,48),(0x2ae63703997efabb13aa,32,49),(0x30a391469e3029796b72,32,56),(0xc141a76aec6794dee2f4,33,36),(0x3b57da857d1d00850560,33,56),(0x632fa340dd19e16ca44,33,58),(0x16a73d7c212208ab09b2,34,38),(0xb44482c623e6ec3cb58,34,39),(0x40d69d35f619f4578e4,34,40),(0x1c82b49c47a48d651e00,34,42),(0x1b37e5a9d10a591186ec,35,52),(0x33fba7a0c15cc73866aa,36,38),(0x35927b5e0b2f0cefe7a,36,41),(0x1161636ce4b690ab408,36,42),(0x2c95ee579c04dcd67d1,38,48),(0xe145bed8049143b4f8,38,49),(0x7ec24adab91fb8d86d,39,44),(0x7edb7f254a3f8a6fe8e,39,51),(0xa693a5a46fc64d43bc5,40,44),(0x6c0bd177ea56d64e231,40,52),(0x37ca4c999c1b70e87fc,41,48),(0x34d7963d56e36e2459,42,49),(0xa0ccf65088fb0dcea49,42,51),(0x51aaf52bfb1e9cc03db,42,55),(0x14360fd21e948b46686e,48,51),(0x3e26c5382f877aaf3b95,48,54),(0x7d5c70e0131aa41994fa,54,55),(0x4f18bf8cf08439ab9e58,57,57)]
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
theorem conclusion : AffineWireTree.Solves t9868 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9868

namespace W113Vega13.C00.N9872
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9872
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9872.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x22c3f,0x111021000011,[.raw 2 0x357dff5 33 0x137013501310130012c0a053a05390537053405310530052d1e24022008181915]⟩,⟨2,0x3e056,0x2011010000111,[.raw 2 0x3d77fd5 6 0x13602013702]⟩,⟨2,0x4bb63,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013202]⟩,⟨2,0x38c42,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,51859,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,9075,0x1011020001011,[.raw 2 0x1d7ff75 27 0x12c02053a1937143505341e311930052d1e24022008180a041917]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9872.length) := [(7542,0,0),(14772,0,1),(14771,0,2),(14978,0,3),(14904,0,4),(15114,0,5),(15070,0,6),(15105,0,7),(14963,0,8),(15042,0,9),(14975,0,10),(15098,0,11),(14888,0,12),(7827,1,1),(15107,1,2),(15190,1,3),(15310,1,4),(14971,1,5),(14959,1,6),(14561,1,7),(14673,1,8),(15194,1,9),(14853,1,10),(15114,1,11),(14998,1,12),(85245,1,51),(7844,2,2),(14883,2,3),(14936,2,4),(14711,2,5),(14710,2,6),(14983,2,7),(15409,2,8),(14703,2,9),(15095,2,10),(14372,2,11),(15348,2,12),(7517,3,3),(15111,3,4),(15012,3,5),(15049,3,6),(14836,3,7),(14814,3,8),(15108,3,9),(14944,3,10),(15153,3,11),(14935,3,12),(7612,4,4),(14988,4,5),(15027,4,6),(14720,4,7),(14832,4,8),(15137,4,9),(14903,4,10),(15078,4,11),(14949,4,12),(7553,5,5),(15109,5,6),(15001,5,7),(14791,5,8),(15103,5,9),(14954,5,10),(15279,5,11),(14849,5,12),(7554,6,6),(14987,6,7),(14819,6,8),(15100,6,9),(14957,6,10),(15268,6,11),(14839,6,12),(7664,7,7),(15202,7,8),(14834,7,9),(15097,7,10),(14900,7,11),(15013,7,12),(7728,8,8),(14644,8,9),(15143,8,10),(14486,8,11),(15233,8,12),(7592,9,9),(14868,9,10),(15355,9,11),(14813,9,12),(0xf4a94,9,51),(7519,10,10),(14877,10,11),(15022,10,12),(7846,11,11),(14643,11,12),(0xaf53a,11,36),(0x2c1ae8,11,48),(0x12dd04,11,55),(7610,12,12),(0x79c90,14,51),(0x7220a,14,55),(0x62725,16,51),(27844,17,29),(0x14cfb6,17,36),(0x5cd4c,17,55),(0x20d39,17,57),(0x2c2c4,17,58),(0x4fc31,18,48),(0x2ba0f,18,51),(0x24ec0,18,55),(0x2ace0,21,34),(18091,22,51),(0x20265,23,55),(0x1c2d36,24,34),(0x3f3c6,24,35),(0x33bef,24,44),(0xa9414,24,49),(0x6ab50,24,50),(0x24389,25,44),(25006,25,51),(0x54cc8,25,55),(27740,26,51),(0x679b6,28,51),(0x8205b,28,55),(0x690d1,29,32),(0x96235,29,36),(3895,29,42),(0x3d771,29,48),(0x92c4b,29,50),(0x958ec,29,51),(0x79ce6,29,52),(0x64b79,29,53),(0x106f7a,29,58),(61661,30,34),(28914,31,51),(0x15d849,32,34),(0xeda91,32,36),(0x12559a,32,49),(0x6c170,32,58),(0x21e29,33,51),(0x5df819,34,36),(0x417894,34,45),(0x444583,34,48),(0x3aac1e,34,52),(0x91f3b,34,53),(0x2343b9,34,56),(0x21226f,34,57),(0x190ef5,34,58),(0x1b1dd5,35,44),(0xe3ebc,35,57),(38359,36,39),(0x65acae,36,44),(0x40e482,36,49),(0x244acf,36,50),(37100,39,49),(1253,39,58),(20030,40,55),(0x3fd100,44,45),(0x37384b,44,49),(0xbf6bd,44,53),(0x32de4,44,57),(0xd5a16,44,58),(0x2607f3,45,50),(0x18e5fe,45,52),(0x1ef8fd,45,55),(0x118370,48,48),(0x25dca7,48,49),(0x259d23,48,51),(0x234f45,48,53),(0x167488,48,55),(0x255714,49,52),(0x115162,49,55),(0x339891,49,58),(0x20f51a,50,58),(0xdc666,52,57),(0x2b4de,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1385,![18,-40,-22,-11,-21,8,8,28,6,-4,7,10,-11]),(88491,![2,1,0,-3,-1,-2,-2,-1,2,2,-1,4,3]),(2002,![5,16,-34,11,10,15,15,-12,-33,23,-9,40,-20])]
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
theorem conclusion : AffineWireTree.Solves t9872 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9872

namespace W113Vega13.C00.N9873
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9873
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9873.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x304793bac5a0bc80,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13802013a02]⟩,⟨2,0x3a3b9a15b586c65c,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,0x4c568cecb39510d8,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13602013a020b04]⟩,⟨2,0xfb3ec6690ca8cc8,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e02013a020c04]⟩,⟨2,0x138949a9a7dacabc,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9873.length) := [(0x8766b4865991940c,11,33),(0x1c1bc2b03ec06f302,11,48),(0x63c824eb00e3ab8e,11,50),(0x72e350974c8ae82,11,58),(0x2b89499acc6382924,12,48),(0x4dfec6c4db60ea4,13,29),(0x405ccc58e8ae0088,13,48),(0x2cfd4572b21cfa18,14,29),(0x1eb360b45f87988a,14,51),(0x33680b56ccd47582,14,57),(0x51dcfce0f575579a,15,48),(0x4f067b868cdc993c,15,57),(0x1011c431d05d2d6,16,54),(0x60b7f0d353667d28,17,55),(0x150d453a96e99b6,18,44),(0x147d249ebc0774a,19,54),(0x891efae205946d64,19,55),(0x7aacc5840f6f678a,19,56),(0x2cd746ce1d69d62,19,57),(0x22a62317e911f8cc,20,54),(0x1dfbf484fa8b458,21,29),(0x3445d80e48f2c88c,21,34),(0xa7053dbe3c2bc818,21,36),(0x78588e332440712e,21,49),(0x90f45bb9eed0e754,22,49),(0x5b04f3ca4d6c2d64,23,36),(0x19c71a69142a5832,23,49),(0xd4dc460f3262244,24,24),(0x1041bc5627ff3728,24,32),(0x12d07ef6651cb87c,24,34),(0x3ba0f3fc63f3a78e,24,51),(0x68cf5c69ff1a520e,24,54),(0x12108203fbd92e3c,25,29),(0x10894b759dec0840,25,44),(0x52a3cb583139792,25,51),(0x108465e7b45a235a,26,29),(0x468ff8c45f41e73e,26,51),(0xab795fcaddb40d20,28,34),(0x2454ffcbd57a7424,28,36),(0x6c11b2fe4bb5f3ea,28,49),(0x1cf2f45441f1469,29,40),(0x9012cb3bf3b5a7,29,45),(0x631715359064326e,29,46),(0x806673665ff82d32,29,52),(0x721d7492f4675530,32,34),(0x47885d5223b52f00,32,36),(0x2ca66f82accd0282,32,49),(0x318f0df5e18d0cde,32,51),(0x1bdb24f42537553a4,33,34),(0x6a6202c4cbfd2028,33,36),(0x6af8042eb808cca0,33,44),(0x9e6e6a838f129e4c,33,49),(0x3787adabae4cd5206,34,48),(0x1b5049fc91736f64c,34,53),(0x277a072affc1eb53e,34,54),(0xac333a8cfd36bdb2,34,58),(0x5847f459f5233141e,35,45),(0x2f4b73e943939228,36,40),(0x101c6bf1ec74eb650,36,46),(0xad8aaed44789d3ea,36,48),(0x12d0ab4806e6bfe32,36,52),(0xeca22624450abdbe,36,53),(0x4605602bbed09ea,38,51),(0x18495b2790f86005,40,44),(0x9acd3fd3dd9253c,40,49),(0x967da45c10bc69,42,57),(0x1aa78ca1a9a817394,44,45),(0x5faf39a7d826787a,44,46),(0xbcb3b00d98b20e3c,44,52),(0x54239f5640461cef,44,55),(0x1f572e0747c96b9b,45,45),(0x14eb1b7583f96733c,45,52),(0x1c7f0205bf7583482,48,51),(0x264b55f21ceffad5,48,55),(0x71c769fe5cef569d,48,56),(0x3f4871d46f6f2c18,49,52),(0x33b218809cc2200a7,50,54),(0x18d650bf2aec0ec48,50,57),(0x8e1e6e174c7e35dc,51,52),(0x708f188c7670efc,51,53),(0x3d8dd259a2ebd0e5,52,55),(0xcca8783265a55b01,53,53),(0x121ace876fec1ddd8,53,58),(0x1f080ba52ffb7dac,54,54),(0x835eeab8c94b552e,54,57),(0x2d63709a7f00cadd,56,57),(0xda3d29201034983a,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t9873 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9873

namespace W113Vega13.C00.N9875
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9875
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9875.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x31e61188,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,0x2f577e9,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013202]⟩,⟨2,0x2b7a6a2,0x2011010000111,[.raw 2 0x3d77fd5 6 0x13602013702]⟩,⟨2,0x2c8c344,0x1011210011,[.raw 2 0x3f75df5 29 0x537053405330f3114300f2d14240420081d0619021814031919013a02]⟩,⟨2,0x13ed6a8,0x1110010201100,[.raw 2 0x15f7f5f 27 0x13a0131012d0605370a3405330f3014240220061d02180a010f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9875.length) := [(0x51df2,0,0),(0xa3ae9,0,1),(0xa3b26,0,2),(0xa3c2d,0,3),(0xa3c40,0,4),(0xa3c4a,0,5),(0xa3c1e,0,6),(0xa3c8f,0,7),(0xa3bf9,0,8),(0xa3b97,0,9),(0xa3d5c,0,10),(0xa3b57,0,11),(0xa3ad9,0,12),(0x51c2b,1,1),(0xa38b3,1,2),(0xa3cc0,1,3),(0xa3ddd,1,4),(0xa3ec3,1,5),(0xa3ba7,1,6),(0xa3e0e,1,7),(0xa3a6c,1,8),(0xa3b78,1,9),(0xa40f1,1,10),(0xa3a96,1,11),(0xa37c6,1,12),(0x2e29c7ab,1,58),(0x51dda,2,2),(0xa3db8,2,3),(0xa3c0c,2,4),(0xa3a6f,2,5),(0xa3ced,2,6),(0xa3dfa,2,7),(0xa3db5,2,8),(0xa3ca9,2,9),(0xa3d43,2,10),(0xa3aeb,2,11),(0xa39f0,2,12),(0x136c2598,2,29),(0x51e14,3,3),(0xa3ae7,3,4),(0xa39a9,3,5),(0xa3c88,3,6),(0xa3b88,3,7),(0xa3d8a,3,8),(0xa3cb4,3,9),(0xa39b0,3,10),(0xa3c7a,3,11),(0xa3d74,3,12),(0x51e03,4,4),(0xa3d2e,4,5),(0xa3b31,4,6),(0xa3aee,4,7),(0xa3a94,4,8),(0xa3b99,4,9),(0xa3b4d,4,10),(0xa3ca6,4,11),(0xa3d12,4,12),(0x52041,5,5),(0xa3a33,5,6),(0xa39e0,5,7),(0xa37fe,5,8),(0xa3a7d,5,9),(0xa3d0b,5,10),(0xa3cf5,5,11),(0xa3c9a,5,12),(0x51e4a,6,6),(0xa3c49,6,7),(0xa3d78,6,8),(0xa3c3b,6,9),(0xa3af2,6,10),(0xa3bc1,6,11),(0xa3c75,6,12),(0x51d54,7,7),(0xa3d2a,7,8),(0xa3c72,7,9),(0xa38d6,7,10),(0xa3cf8,7,11),(0xa3e68,7,12),(0x51fa4,8,8),(0xa3cf2,8,9),(0xa3a75,8,10),(0xa3b60,8,11),(0xa3c30,8,12),(0x51e74,9,9),(0xa3b57,9,10),(0xa3c46,9,11),(0xa3be6,9,12),(0x51c50,10,10),(0xa3d69,10,11),(0xa3fbc,10,12),(0x51dcb,11,11),(0xa3a8a,11,12),(0x51c34,12,12),(0xb3a7f81,13,34),(0xb0a4043,13,44),(0x5792ccb,15,29),(0x1142cf3f,15,49),(0x47a8ac07,16,49),(0x3358f751,16,58),(0x4855a94,17,29),(0x37ba610a,18,49),(0xe10ddf9,19,49),(0x9f2235b,21,29),(0x639bafd6,22,49),(0x108f4ec,23,49),(0x4445bc8,23,51),(0x2f3cfd,24,32),(0x29093750,24,36),(0xd6097b1,24,49),(0x8ebf17e,24,51),(0x3af5598,24,52),(0xa8a5eac,24,53),(0x10b825fe,24,57),(0xa3d3c291,24,58),(0x1507673f,26,29),(0xa45935f,26,49),(0xdc04074,28,49),(0x39acaa6,29,31),(0x8a852ce,29,32),(0x23b3c8,29,33),(0x338ef24,29,38),(0x45fdf630,29,50),(0x1927248d,29,56),(0x29e18b49,29,58),(0x456c6c7,31,51),(0x273e4c55,32,36),(0xecb591c,32,45),(0xbad7a1e,32,51),(0x44918e7,32,55),(0xe5cc447,32,57),(0x10cac4b9,33,58),(0x30d7ad4c,34,35),(0x1690e8f2d,34,45),(0x235ad4f23,34,52),(0x53f00f85,34,56),(0x19dcb993,34,57),(0x4727545a,35,44),(0x4a587d03,36,36),(0x61c6ef36,36,44),(0xa6e6dc8a,36,49),(0x47355193,36,51),(0x8f4b22f6,36,53),(0x4c2b7053,36,55),(0xa7b6e231,36,57),(0x83bd7812,36,58),(0x1d1597f,40,44),(0x1b433c2,40,55),(0x202797bb,44,44),(0xd77f98de,44,45),(0x3583bffa,44,49),(0x106680dc4,44,52),(0x2ab66bb5,44,53),(0x31819297,44,55),(0x2c6067c5,44,57),(0x707c3ff8,45,49),(0xceba5a1a,45,55),(0x205be349,45,57),(0x2f5c039a,48,58),(0xba676bd7,49,55),(0xddf82188,50,58),(0x135f6fe7,51,51),(0x1bb21490,51,53),(0x13fd15f,51,54),(0x3273366a,51,57),(0x134f24d03,52,55),(0x33b046e3,53,55),(0x488dc635,53,57),(0x140f867a,54,58),(0x109059a4,55,55),(0x285f9989,55,57),(0x26477e80,56,58),(0x25f12cb4,57,57),(0x332ccabe,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x74fc2,![11,40,15,-17,-8,1,-6,-25,-7,-4,-30,13,32]),(0xc3cc0,![23,-9,13,2,-20,-35,25,2,40,-29,-8,-31,11]),(0x2c75428,![1,-4,-2,-1,1,1,1,2,-1,-1,3,-1,-1]),(91332,![7,28,-13,-22,9,40,-15,-20,-34,-17,7,5,9])]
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
theorem conclusion : AffineWireTree.Solves t9875 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9875

namespace W113Vega13.C00.N9877
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9877
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9877.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x4e87a,0x2011010000111,[.raw 2 0x3d77fd5 6 0x13602013702]⟩,⟨2,0x44ba8,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,0x37fa5,0x110020001111,[.raw 2 0x35fff55 36 0x13b0201c8394b370196350293334b3103290c26058a241e20141d01d21901dc1806a019]⟩,⟨2,45463,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013202]⟩,⟨2,0x1dce2,0x1001021010011,[.raw 2 0x1f7ddf5 23 0x13a020c040f3b0a390a330a240a2204200418020f0f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9877.length) := [(9076,0,0),(17607,0,1),(17232,0,2),(17140,0,3),(17255,0,4),(17912,0,5),(17904,0,6),(17795,0,7),(17287,0,8),(17295,0,9),(16861,0,10),(17537,0,11),(17456,0,12),(0x3c7bea,0,34),(8748,1,1),(17579,1,2),(17285,1,3),(17514,1,4),(17724,1,5),(17718,1,6),(17592,1,7),(17536,1,8),(17536,1,9),(17276,1,10),(17428,1,11),(17451,1,12),(0xb5e70,1,49),(8007,1,53),(8860,2,2),(18025,2,3),(17714,2,4),(17220,2,5),(17215,2,6),(17379,2,7),(17703,2,8),(17692,2,9),(18147,2,10),(17654,2,11),(17669,2,12),(0x271901,2,51),(8298,3,3),(17740,3,4),(17929,3,5),(17945,3,6),(17466,3,7),(17806,3,8),(17833,3,9),(17041,3,10),(16970,3,11),(17212,3,12),(0x1883a6,3,49),(8850,4,4),(17376,4,5),(17407,4,6),(17445,4,7),(17659,4,8),(17681,4,9),(17866,4,10),(17554,4,11),(17610,4,12),(8716,5,5),(17426,5,6),(17642,5,7),(17346,5,8),(17365,5,9),(17668,5,10),(17851,5,11),(17714,5,12),(8718,6,6),(17639,6,7),(17369,6,8),(17365,6,9),(17662,6,10),(17846,6,11),(17703,6,12),(8815,7,7),(17435,7,8),(17452,7,9),(17352,7,10),(17599,7,11),(17537,7,12),(8838,8,8),(17636,8,9),(17932,8,10),(17614,8,11),(17612,8,12),(8816,9,9),(17912,9,10),(17602,9,11),(17628,9,12),(8750,10,10),(17092,10,11),(17315,10,12),(0x3ff7eb,10,36),(8635,11,11),(17374,11,12),(0x3480a,11,32),(8718,12,12),(0x27f03,12,33),(0x2ec67,12,44),(0x1f25f2,12,59),(0x1cb5f,13,58),(0x4f4b6,13,59),(0x5366f,14,29),(0x3edd8,14,34),(0x2a462,14,49),(0x3f6b2,14,55),(2261,15,29),(11027,17,29),(0x3d4e9,17,34),(0x3fc32,17,55),(0x78a23,18,55),(70011,19,55),(0xdbf57,21,34),(0x92193,21,36),(0x29042,21,51),(0xc2b77,22,49),(0x6f502,23,36),(0x912f3,23,51),(0x277a5,24,36),(0x2bced,24,48),(0x30db1,24,50),(0x3d045,25,29),(0x63226,25,36),(0x1d56d,25,51),(0x6614f,26,34),(0x42065,26,49),(0x5f07c,26,55),(0x836a9,28,34),(0x30098,29,32),(74112,29,35),(0x37439,29,48),(0x568f3,29,52),(0x1fedb,29,53),(77412,29,54),(0x24e93,29,57),(0x2d567,32,36),(23126,32,57),(0x55e8b,33,49),(0x24b72,33,53),(0x54c3c,33,54),(0x95731,34,48),(0x13e7ce,34,52),(0x399385,34,54),(0x26e063,34,59),(0x195a0e,35,45),(0x10328f,35,58),(0xb8212,36,50),(0x1c2a5,36,51),(0x30ab6d,36,53),(0x1ad4a1,44,45),(0x117b04,44,53),(0x9fc16,44,57),(0x179422,45,52),(0x4f7cc,45,58),(0x59749,46,51),(0x9a95f,48,51),(0x532ba,48,53),(0x17cd21,48,55),(0x61428,49,56),(24346,49,59),(0x35cda,50,51),(0xfd3ef,51,52),(0x13008f,51,54),(0x9f439,52,55),(0xeab71,52,58),(0x6c28c,53,58),(0x2236a,53,59),(32258,54,55),(24977,55,56),(0x484a1,57,57),(0x187f0,57,58),(0xec836,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(29367,![2,-1,0,-1,4,1,1,-1,-4,-4,4,-3,1]),(76400,![1,3,3,-2,1,-1,-1,-2,0,0,-1,1,4]),(669,![40,8,-27,-9,-19,13,13,14,-18,-18,-29,9,0]),(1236,![12,11,-16,40,-5,-18,-18,1,-8,-8,26,22,14])]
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
theorem conclusion : AffineWireTree.Solves t9877 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9877

namespace W113Vega13.C00.N9878
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9878
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9878.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x6589f,0x2110010001111,[.raw 2 0x35f7f55 6 0x13802013b02]⟩,⟨2,0x4d467,0x2011010000111,[.raw 2 0x3d77fd5 6 0x13602013702]⟩,⟨2,0x2821e,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,53389,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013202]⟩,⟨2,49808,0x1021010011,[.raw 2 0x3f7ddf5 21 0x13a020a390f380a330a240a2204200418020f0f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9878.length) := [(9037,0,0),(16666,0,1),(16453,0,2),(16466,0,3),(17280,0,4),(17565,0,5),(17559,0,6),(16684,0,7),(15930,0,8),(15945,0,9),(17417,0,10),(16565,0,11),(17054,0,12),(0x370959,0,34),(8263,1,1),(16705,1,2),(17210,1,3),(16602,1,4),(16952,1,5),(16946,1,6),(17208,1,7),(17189,1,8),(17194,1,9),(17045,1,10),(16831,1,11),(16330,1,12),(8447,2,2),(17253,2,3),(16603,2,4),(16774,2,5),(16770,2,6),(17197,2,7),(17384,2,8),(17373,2,9),(16909,2,10),(16959,2,11),(16423,2,12),(8535,3,3),(16892,3,4),(16615,3,5),(16603,3,6),(16976,3,7),(17338,3,8),(17327,3,9),(16664,3,10),(17168,3,11),(17106,3,12),(8469,4,4),(17199,4,5),(17247,4,6),(16930,4,7),(16640,4,8),(16653,4,9),(17174,4,10),(16704,4,11),(16672,4,12),(0x3224cc,4,34),(8638,5,5),(17253,5,6),(16727,5,7),(16331,5,8),(16345,5,9),(17107,5,10),(16775,5,11),(17261,5,12),(8642,6,6),(16705,6,7),(16325,6,8),(16330,6,9),(17105,6,10),(16773,6,11),(17249,6,12),(8458,7,7),(17154,7,8),(17160,7,9),(16747,7,10),(17101,7,11),(17158,7,12),(8939,8,8),(17865,8,9),(16502,8,10),(17287,8,11),(16796,8,12),(8943,9,9),(16496,9,10),(17275,9,11),(16800,9,12),(8534,10,10),(16882,10,11),(17229,10,12),(0x1e014e,10,34),(0x34d71f,10,36),(0x77790,10,44),(8499,11,11),(16625,11,12),(8154,12,12),(73194,13,49),(0x4b219,13,58),(0x86da6,14,44),(0x3f578,14,49),(0x48469,15,33),(0x995e8,15,34),(0x94ea7,15,44),(0x42e61,15,49),(0x2696d,22,49),(0x96787,23,36),(0x284eb,24,32),(0x2c244,24,33),(59915,24,50),(0xa51b3,24,59),(0xd7240,26,49),(0xa0ceb,26,59),(45906,27,49),(0x12032e,28,49),(0x26516,29,33),(0x1b7c6,29,35),(0x2e307,29,48),(0xa6bc9,29,50),(0x13e8ac,29,52),(87969,29,53),(0xb2dd9,29,56),(0x592b1,29,57),(0x2786e,29,58),(0x102b66,32,36),(0xcad52,32,44),(0xd8cb5,32,45),(0xccc88,32,49),(0x1522b2,33,34),(0x2053f,33,45),(0x13dfeb,33,49),(0x49e45,33,51),(29992,33,54),(0x51c7a,33,59),(11135,34,42),(0x634ba5,34,48),(0x41648e,34,53),(0x132704,34,54),(0x492eea,34,56),(0x86a04,36,36),(9348,36,40),(0x3d4c34,36,43),(0x2195db,36,48),(0x1ce1f9,36,53),(0x29a1f8,36,54),(0x1c1a07,36,58),(0x19762b,36,59),(0x65a79,43,44),(0x6e683,44,44),(0x39de0a,44,45),(0x24548,44,46),(0x1ee962,44,53),(0x20106c,44,54),(0x1fab88,45,48),(0x1a7600,45,52),(0x66ec9,45,55),(88608,45,57),(0xa79a6,45,58),(0x30142,46,49),(0x321911,48,51),(0x122872,48,55),(0x4ac5b,48,59),(0x41f849,49,54),(0x72faa,51,58),(0x9360b,52,55),(56837,52,58),(0x7ad89,53,58),(0x6452f,54,55),(0x2cb86,54,58),(0x1dc306,55,56),(0xd3510,55,57),(0x1e615,57,58),(0xdacca,58,59),(0x8e2fb,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(810,![4,32,23,-14,18,-10,-10,-15,-4,-4,-13,13,40]),(515,![40,-8,-16,-17,13,23,23,-10,-37,-37,16,-13,8]),(1624,![3,0,-2,-1,-4,1,1,0,0,0,-3,4,0]),(2458,![40,7,14,-12,11,-18,-18,-16,11,11,12,6,-38])]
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
theorem conclusion : AffineWireTree.Solves t9878 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9878

namespace W113Vega13.C00.N9879
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9879
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9879.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x14d5090bb37136d6,0x11012000011,[.raw 2 0x3d77ff5 12 0x138012e012c060137020204]⟩,⟨2,0x7ad36547d220034,0x1110012001111,[.raw 2 0x15f7f55 12 0x1370136012e020308013802]⟩,⟨2,0x27db72bb51ec0ea,0x1012010000111,[.raw 2 0x1df7fd5 10 0x136020138020b020306]⟩,⟨2,0x50cbcd2fa0d2ac6,0x1112010000111,[.raw 2 0x15f7fd5 10 0x136020b040138020304]⟩,⟨2,0xd7c4aa8c266699e,0x1001210111000,[.raw 2 0x1f7757f 25 0xa38053705310a2d0a2c0a24021d061802100a0b1415013202]⟩,⟨2,0x954e4a35c024b6,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013202]⟩,⟨2,0xc083cced324536a,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,0x5c7f345f197e1f0,0x1001010200111,[.raw 2 0x1f77fd5 29 0x137013601300605380a370a31052d0a2c0a240a220620021d021c1415]⟩,⟨2,0x2a89d0a1b410428,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x5efa2eaea2fe12,0x1110010201111,[.raw 2 0x15f7f55 14 0x1370136012e022202030a013802]⟩,⟨2,0x7b219a87cd6159c,0x1110210001111,[.raw 2 0x15f7f55 12 0x1360224020b020308013802]⟩,⟨2,0x39bbe687848e23c,0x110101200110,[.raw 2 0x35ddfd7 25 0xf3805331932053114230a220220021106100a011e15012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9879.length) := [(0x1678012d61976a6c,4,33),(0xe4b192886d11e58,11,17),(0x2bfa9bfe043592f0,11,19),(0x96fb8041f257458,11,29),(0x161cfe57225311a,11,39),(0x172676bf0df6eb74,11,48),(0xc5b632dfb392418,12,19),(0x783229553e2c93c4,12,33),(0x55240577b3a068c,13,44),(0x22f6cad1f53fed7c,13,48),(0x1b4518f06f6c9228,13,52),(0x120aad15c6b6922,13,54),(0x4b56e86de495e78,14,29),(0x13fcb5d016628c64,14,44),(0x97b57ca1bff2dc,15,32),(0x3b9b2be010a88f4,15,33),(0x1479766bfb0de20e,15,44),(0x63e8a2f60ef9904,15,54),(0x2916a0bddb7eebd0,16,54),(0x7a203fa3cc102cc,17,24),(0x22f4da90eb9e66aa,17,55),(0x39bc9e28a5b74,18,34),(0x1729b5f1f33529c,18,44),(0xe2ebdf7c074710,19,19),(0x14a8879aa52c3e70,19,54),(0x789f1a7f0c71346,20,49),(0x35d93a9612c0a674,21,36),(0x3ea461c533ba1386,22,49),(0x1cf566be791e98c0,22,55),(0x32f68b6d96b29b58,23,44),(0x31333829a393ad4,24,24),(0x2c3f88d69e0a7ab2,24,44),(0xbe730ee5ca8f570,24,54),(0x117f88a9467d37d8,25,44),(0x260f1e90c7ffcc,25,52),(0x77728dc28a9f0654,26,34),(0x3021ffa67cdb85e8,26,49),(0x70c6ecdd6810c45c,26,54),(0x57bfdab974e6c362,26,55),(0x26a5ac509a542460,28,34),(0x461a4e0b884f280,28,45),(0x404d02ad8a5d820,29,29),(0x940c9af61db1d38,29,46),(0x49d1e68d20bee88,29,48),(0x14b2ffb937d01fbc,29,52),(0xbfcf649cd305834,31,34),(0xc7b8c295d25f6a8,31,44),(0x10b20d6935a821cc,31,49),(0x8e397cef25efac,32,32),(0x17f4ba8d37768280,32,34),(0xeeb56fba0b57cb8,32,36),(0xb6954803b2d362c,33,33),(0x66af028e9a39b764,33,34),(0x3497596b90e1dacc,33,49),(0x125fd7a947c8192,33,55),(0x24cb1ed17f0bd32,34,38),(0x6dc08630fdd324e,34,40),(0x37549ccebae2c36,34,42),(0xcaa13ad02269656,36,40),(0x337016ca60d389e,36,43),(0x2c212587cfdec442,36,44),(0x7f89d112329a16da,36,50),(0x44fb3289a2ea58b,38,49),(0x1c973558f8a28cf,40,44),(0x2c409cf3c61a838,40,45),(0x528155cefcd65d9,40,49),(0x1b43d369f44135d,40,56),(0x3cb5268443ef5f2,41,49),(0x9fb0db6349285856,44,45),(0x8e5c704941a12026,44,46),(0x6f8bd205046067c,44,55),(0x2e9d6febb78d5976,45,45),(0xade921b6ed1e606,45,48),(0x4b4667d5294f4dc,45,52),(0x451dd5a405635664,45,56),(0x23caeaec076c105c,48,48),(0x1c9133e24fac723c,48,56),(0x4a7e4406a735deae,52,55),(0x17c11e31b3b433e6,53,53),(0x436349c852a5ff0e,56,56)]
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
theorem conclusion : AffineWireTree.Solves t9879 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9879

namespace W113Vega13.C00.N9880
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9880
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9880.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x44949,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,0x55062,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020136020204]⟩,⟨2,88221,0x1001210111000,[.raw 2 0x1f7757f 40 0x3a93601c833193001962d02de2c0829022802ac2401c822321d02e8180a1301c80b07b61b013202]⟩,⟨2,0x26966,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013202]⟩,⟨2,31425,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013602]⟩,⟨2,41947,0x110101211000,[.raw 2 0x35ddd7f 33 0x2c536323302932c0829022864243223642201f020141d0a0d058a170130020c04]⟩,⟨2,51189,0x100102111100,[.raw 2 0x37df55f 8 0x136020204012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9880.length) := [(3437,0,0),(6006,0,1),(5887,0,2),(7383,0,3),(7045,0,4),(6121,0,5),(6103,0,6),(5325,0,7),(6731,0,8),(5408,0,9),(6294,0,10),(5623,0,11),(6454,0,12),(0x20550a,0,34),(0x1ded0,0,54),(2487,1,1),(5323,1,2),(5981,1,3),(5801,1,4),(6607,1,5),(6589,1,6),(7003,1,7),(6153,1,8),(6468,1,9),(5674,1,10),(6497,1,11),(6990,1,12),(2693,2,2),(6492,2,3),(6246,2,4),(6422,2,5),(6445,2,6),(6490,2,7),(6399,2,8),(6451,2,9),(5659,2,10),(6256,2,11),(7051,2,12),(0x7d4e1,2,54),(3058,3,3),(5656,3,4),(5716,3,5),(5763,3,6),(6268,3,7),(7143,3,8),(5649,3,9),(6437,3,10),(6504,3,11),(5709,3,12),(2932,4,4),(6058,4,5),(6060,4,6),(6486,4,7),(6294,4,8),(5723,4,9),(6863,4,10),(6158,4,11),(5327,4,12),(0xbdf45,4,44),(3169,5,5),(6393,5,6),(6305,5,7),(5539,5,8),(6066,5,9),(6276,5,10),(6249,5,11),(6117,5,12),(3188,6,6),(6326,6,7),(5527,6,8),(6081,6,9),(6248,6,10),(6231,6,11),(6152,6,12),(2950,7,7),(5607,7,8),(6565,7,9),(5863,7,10),(6148,7,11),(6537,7,12),(3849,8,8),(6046,8,9),(6083,8,10),(6226,8,11),(6099,8,12),(0x666e4,8,49),(3518,9,9),(6058,9,10),(6529,9,11),(5957,9,12),(3429,10,10),(5481,10,11),(5608,10,12),(3221,11,11),(0xce723,11,12),(0xfcfb2,11,13),(0x36394,11,25),(0x11fbda,11,36),(0x39b325,11,45),(0x7fdaa,11,48),(0x2ac6b5,11,51),(0x30baca,12,12),(0x72120,12,24),(0xe155b,12,36),(0x38ceef,12,48),(0x1e1a2,13,44),(2576,13,48),(76648,14,29),(0xafd15,15,34),(0x66737,15,44),(0x321c8,17,29),(35410,17,34),(0x2c294,18,36),(75493,20,49),(63347,23,44),(3196,23,49),(0x8df64,24,34),(0x65c29,24,49),(0xc89df,24,50),(35398,24,51),(0x6c738,25,44),(94004,26,34),(29985,26,50),(0x27f58,28,34),(40167,29,29),(80555,29,35),(0x42933,29,49),(0x8f328,29,50),(0x234d2,29,51),(0xddd6a,29,52),(0x272cc,29,53),(0xcfa3b,31,34),(0x3a039,32,49),(0xf154e,32,54),(0x1a0ca9,33,34),(58293,33,44),(0x3b644,33,49),(0x470bd,33,54),(0x23e9fe,34,45),(0x20d615,34,48),(0x652cd1,35,36),(0x1cf920,35,54),(0x186bf0,36,44),(0x12ebe7,36,49),(0xecc00,36,50),(0x74e646,36,51),(0x53630a,36,53),(0x4403f,36,54),(31876,40,44),(0x17db32,44,45),(0x42b839,44,49),(0xc6235,44,51),(0x135fac,44,52),(0x78975,44,54),(0xf64d3,45,48),(0x32ba28,45,51),(0x12951d,45,52),(0x5a074,45,53),(0x15fab7,45,54),(0xb9855,48,51),(0x362f4,48,52),(0x51714,48,53),(0xa46d1,48,54),(0x3b3233,49,50),(0xdf749,49,52),(0xb5beb,49,53),(41341,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(476,![17,-40,-19,-19,-22,4,4,29,9,-1,2,11,-2]),(737,![28,-5,-10,-3,19,18,18,-7,-34,-40,21,-21,-4]),(1446,![22,24,33,-27,-21,-14,-14,4,2,-9,22,9,-40]),(5937,![34,-7,2,30,4,-13,-13,-16,40,-23,-4,1,7]),(49630,![2,3,3,3,4,0,0,-4,-4,-3,1,0,1]),(1207,![11,-9,-3,-1,10,-10,-10,-9,11,-1,30,-16,-40])]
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
theorem conclusion : AffineWireTree.Solves t9880 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9880

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve9880 : AffineWireTree.Solves t9880 goal := N9880.conclusion
theorem solve9879 : AffineWireTree.Solves t9879 goal := N9879.conclusion
theorem solve9878 : AffineWireTree.Solves t9878 goal := N9878.conclusion
theorem solve9877 : AffineWireTree.Solves t9877 goal := N9877.conclusion
theorem solve9876 : AffineWireTree.Solves t9876 goal := AffineWireTree.combine t9876 l9876 goal solve9877 solve9878
theorem solve9875 : AffineWireTree.Solves t9875 goal := N9875.conclusion
theorem solve9874 : AffineWireTree.Solves t9874 goal := AffineWireTree.combine t9874 l9874 goal solve9875 solve9876
theorem solve9873 : AffineWireTree.Solves t9873 goal := N9873.conclusion
theorem solve9872 : AffineWireTree.Solves t9872 goal := N9872.conclusion
theorem solve9871 : AffineWireTree.Solves t9871 goal := AffineWireTree.combine t9871 l9871 goal solve9872 solve9873
theorem solve9870 : AffineWireTree.Solves t9870 goal := AffineWireTree.combine t9870 l9870 goal solve9871 solve9874
theorem solve9869 : AffineWireTree.Solves t9869 goal := AffineWireTree.combine t9869 l9869 goal solve9870 solve9879
theorem solve9868 : AffineWireTree.Solves t9868 goal := N9868.conclusion
theorem solve9867 : AffineWireTree.Solves t9867 goal := N9867.conclusion
theorem solve9866 : AffineWireTree.Solves t9866 goal := AffineWireTree.combine t9866 l9866 goal solve9867 solve9868
theorem solve9865 : AffineWireTree.Solves t9865 goal := N9865.conclusion
theorem solve9864 : AffineWireTree.Solves t9864 goal := AffineWireTree.combine t9864 l9864 goal solve9865 solve9866
theorem solve9863 : AffineWireTree.Solves t9863 goal := N9863.conclusion
theorem solve9862 : AffineWireTree.Solves t9862 goal := N9862.conclusion
theorem solve9861 : AffineWireTree.Solves t9861 goal := N9861.conclusion
theorem solve9860 : AffineWireTree.Solves t9860 goal := AffineWireTree.combine t9860 l9860 goal solve9861 solve9862
theorem solve9859 : AffineWireTree.Solves t9859 goal := AffineWireTree.combine t9859 l9859 goal solve9860 solve9863
theorem solve9858 : AffineWireTree.Solves t9858 goal := AffineWireTree.combine t9858 l9858 goal solve9859 solve9864
theorem solve9857 : AffineWireTree.Solves t9857 goal := AffineWireTree.combine t9857 l9857 goal solve9858 solve9869
theorem solve9856 : AffineWireTree.Solves t9856 goal := AffineWireTree.combine t9856 l9856 goal solve9857 solve9880
theorem solve9855 : AffineWireTree.Solves t9855 goal := N9855.conclusion
theorem solve9854 : AffineWireTree.Solves t9854 goal := N9854.conclusion
theorem solve9853 : AffineWireTree.Solves t9853 goal := N9853.conclusion
theorem solve9852 : AffineWireTree.Solves t9852 goal := N9852.conclusion
theorem solve9851 : AffineWireTree.Solves t9851 goal := AffineWireTree.combine t9851 l9851 goal solve9852 solve9853
theorem solve9850 : AffineWireTree.Solves t9850 goal := N9850.conclusion
theorem solve9849 : AffineWireTree.Solves t9849 goal := AffineWireTree.combine t9849 l9849 goal solve9850 solve9851
theorem solve9848 : AffineWireTree.Solves t9848 goal := AffineWireTree.combine t9848 l9848 goal solve9849 solve9854
theorem solve9847 : AffineWireTree.Solves t9847 goal := N9847.conclusion
theorem solve9846 : AffineWireTree.Solves t9846 goal := N9846.conclusion
theorem solve9845 : AffineWireTree.Solves t9845 goal := AffineWireTree.combine t9845 l9845 goal solve9846 solve9847
theorem solve9844 : AffineWireTree.Solves t9844 goal := AffineWireTree.combine t9844 l9844 goal solve9845 solve9848
theorem solve9843 : AffineWireTree.Solves t9843 goal := AffineWireTree.combine t9843 l9843 goal solve9844 solve9855
theorem solve9842 : AffineWireTree.Solves t9842 goal := AffineWireTree.combine t9842 l9842 goal solve9843 solve9856
theorem solve9841 : AffineWireTree.Solves t9841 goal := N9841.conclusion
theorem solve9840 : AffineWireTree.Solves t9840 goal := N9840.conclusion
theorem solve9839 : AffineWireTree.Solves t9839 goal := AffineWireTree.combine t9839 l9839 goal solve9840 solve9841
theorem solve9838 : AffineWireTree.Solves t9838 goal := N9838.conclusion
theorem solve9837 : AffineWireTree.Solves t9837 goal := N9837.conclusion
theorem solve9836 : AffineWireTree.Solves t9836 goal := AffineWireTree.combine t9836 l9836 goal solve9837 solve9838
theorem solve9835 : AffineWireTree.Solves t9835 goal := AffineWireTree.combine t9835 l9835 goal solve9836 solve9839
theorem solve9834 : AffineWireTree.Solves t9834 goal := N9834.conclusion
theorem solve9833 : AffineWireTree.Solves t9833 goal := N9833.conclusion
theorem solve9832 : AffineWireTree.Solves t9832 goal := AffineWireTree.combine t9832 l9832 goal solve9833 solve9834
theorem solve9831 : AffineWireTree.Solves t9831 goal := N9831.conclusion
theorem solve9830 : AffineWireTree.Solves t9830 goal := N9830.conclusion
theorem solve9829 : AffineWireTree.Solves t9829 goal := AffineWireTree.combine t9829 l9829 goal solve9830 solve9831
theorem solve9828 : AffineWireTree.Solves t9828 goal := AffineWireTree.combine t9828 l9828 goal solve9829 solve9832
theorem solve9827 : AffineWireTree.Solves t9827 goal := N9827.conclusion
theorem solve9826 : AffineWireTree.Solves t9826 goal := N9826.conclusion
theorem solve9825 : AffineWireTree.Solves t9825 goal := N9825.conclusion
theorem solve9824 : AffineWireTree.Solves t9824 goal := N9824.conclusion
theorem solve9823 : AffineWireTree.Solves t9823 goal := AffineWireTree.combine t9823 l9823 goal solve9824 solve9825
theorem solve9822 : AffineWireTree.Solves t9822 goal := N9822.conclusion
theorem solve9821 : AffineWireTree.Solves t9821 goal := N9821.conclusion
theorem solve9820 : AffineWireTree.Solves t9820 goal := AffineWireTree.combine t9820 l9820 goal solve9821 solve9822
theorem solve9819 : AffineWireTree.Solves t9819 goal := AffineWireTree.combine t9819 l9819 goal solve9820 solve9823
theorem solve9818 : AffineWireTree.Solves t9818 goal := AffineWireTree.combine t9818 l9818 goal solve9819 solve9826
theorem solve9817 : AffineWireTree.Solves t9817 goal := AffineWireTree.combine t9817 l9817 goal solve9818 solve9827
theorem solve9816 : AffineWireTree.Solves t9816 goal := N9816.conclusion
theorem solve9815 : AffineWireTree.Solves t9815 goal := N9815.conclusion
theorem solve9814 : AffineWireTree.Solves t9814 goal := N9814.conclusion
theorem solve9813 : AffineWireTree.Solves t9813 goal := AffineWireTree.combine t9813 l9813 goal solve9814 solve9815
theorem solve9812 : AffineWireTree.Solves t9812 goal := AffineWireTree.combine t9812 l9812 goal solve9813 solve9816
theorem solve9811 : AffineWireTree.Solves t9811 goal := AffineWireTree.combine t9811 l9811 goal solve9812 solve9817
theorem solve9810 : AffineWireTree.Solves t9810 goal := AffineWireTree.combine t9810 l9810 goal solve9811 solve9828
theorem solve9809 : AffineWireTree.Solves t9809 goal := AffineWireTree.combine t9809 l9809 goal solve9810 solve9835
theorem solve9808 : AffineWireTree.Solves t9808 goal := AffineWireTree.combine t9808 l9808 goal solve9809 solve9842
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
    have v9808 : Valid t9808 x := by
      refine push_valid 38 t9728 ⟨negLinear l9728, true⟩ x v9728 ?_
      change 0 < evalLinear (negLinear l9728) x
      rw [evalLinear_neg, e9728]
      exact neg_pos.mpr (hneg 2365 (by decide))
    exact solve9808 x (fun j => hw.nonneg _) (weights_mass w hw) v9808
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := W113Vega13.PhysicalCase.solution
