import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
def t11714 := AffineClosure.negative t8832 l8832
def l11714 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t12104 := AffineClosure.negative t11714 l11714
def l12104 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t12105 := AffineClosure.positive t12104 l12104
def l12105 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t12106 := AffineClosure.positive t12105 l12105
def l12106 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,1,-1,1,-1,-1]
def t12107 := AffineClosure.positive t12106 l12106
def l12107 : Linear 13 := ![1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t12108 := AffineClosure.positive t12107 l12107
def l12108 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t12736 := AffineClosure.negative t12108 l12108
def l12736 : Linear 13 := ![1,-1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t13472 := AffineClosure.negative t12736 l12736
def l13472 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t13473 := AffineClosure.positive t13472 l13472
def l13473 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t13474 := AffineClosure.positive t13473 l13473
def l13474 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t13475 := AffineClosure.positive t13474 l13474
def l13475 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t13476 := AffineClosure.positive t13475 l13475
def l13476 : Linear 13 := ![-1,1,1,1,-1,-1,-1,-1,1,-1,1,1,-1]
def t13477 := AffineClosure.positive t13476 l13476
def t13478 := AffineClosure.negative t13476 l13476
def l13478 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t13479 := AffineClosure.positive t13478 l13478
def t13480 := AffineClosure.negative t13478 l13478
def l13480 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t13481 := AffineClosure.positive t13480 l13480
def l13481 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t13482 := AffineClosure.positive t13481 l13481
def l13482 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t13483 := AffineClosure.positive t13482 l13482
def t13484 := AffineClosure.negative t13482 l13482
def t13485 := AffineClosure.negative t13481 l13481
def l13485 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t13486 := AffineClosure.positive t13485 l13485
def t13487 := AffineClosure.negative t13485 l13485
def l13487 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t13488 := AffineClosure.positive t13487 l13487
def t13489 := AffineClosure.negative t13487 l13487
def t13490 := AffineClosure.negative t13480 l13480
def t13491 := AffineClosure.negative t13475 l13475
def t13492 := AffineClosure.negative t13474 l13474
def l13492 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t13493 := AffineClosure.positive t13492 l13492
def l13493 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t13494 := AffineClosure.positive t13493 l13493
def l13494 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t13495 := AffineClosure.positive t13494 l13494
def l13495 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t13496 := AffineClosure.positive t13495 l13495
def t13497 := AffineClosure.negative t13495 l13495
def t13498 := AffineClosure.negative t13494 l13494
def t13499 := AffineClosure.negative t13493 l13493
def t13500 := AffineClosure.negative t13492 l13492
def l13500 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t13501 := AffineClosure.positive t13500 l13500
def t13502 := AffineClosure.negative t13500 l13500
def t13503 := AffineClosure.negative t13473 l13473
def l13503 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t13504 := AffineClosure.positive t13503 l13503
def l13504 : Linear 13 := ![1,1,1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t13505 := AffineClosure.positive t13504 l13504
def l13505 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t13506 := AffineClosure.positive t13505 l13505
def l13506 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t13507 := AffineClosure.positive t13506 l13506
def l13507 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t13508 := AffineClosure.positive t13507 l13507
def t13509 := AffineClosure.negative t13507 l13507
def t13510 := AffineClosure.negative t13506 l13506
def l13510 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t13511 := AffineClosure.positive t13510 l13510
def l13511 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t13512 := AffineClosure.positive t13511 l13511
def t13513 := AffineClosure.negative t13511 l13511
def t13514 := AffineClosure.negative t13510 l13510
def l13514 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t13515 := AffineClosure.positive t13514 l13514
def t13516 := AffineClosure.negative t13514 l13514
def l13516 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t13517 := AffineClosure.positive t13516 l13516
def t13518 := AffineClosure.negative t13516 l13516
def t13519 := AffineClosure.negative t13505 l13505
def l13519 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t13520 := AffineClosure.positive t13519 l13519
def l13520 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t13521 := AffineClosure.positive t13520 l13520
def t13522 := AffineClosure.negative t13520 l13520
def l13522 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t13523 := AffineClosure.positive t13522 l13522
def t13524 := AffineClosure.negative t13522 l13522
def t13525 := AffineClosure.negative t13519 l13519
def l13525 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t13526 := AffineClosure.positive t13525 l13525
def l13526 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t13527 := AffineClosure.positive t13526 l13526
def t13528 := AffineClosure.negative t13526 l13526
def t13529 := AffineClosure.negative t13525 l13525
def t13530 := AffineClosure.negative t13504 l13504
def l13530 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t13531 := AffineClosure.positive t13530 l13530
def t13532 := AffineClosure.negative t13530 l13530
def t13533 := AffineClosure.negative t13503 l13503
def l13533 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t13534 := AffineClosure.positive t13533 l13533
def l13534 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t13535 := AffineClosure.positive t13534 l13534
def t13536 := AffineClosure.negative t13534 l13534
def t13537 := AffineClosure.negative t13533 l13533
def l13537 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t13538 := AffineClosure.positive t13537 l13537
def l13538 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t13539 := AffineClosure.positive t13538 l13538
def t13540 := AffineClosure.negative t13538 l13538
def l13540 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t13541 := AffineClosure.positive t13540 l13540
def t13542 := AffineClosure.negative t13540 l13540
def l13542 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t13543 := AffineClosure.positive t13542 l13542
def t13544 := AffineClosure.negative t13542 l13542
def l13544 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t13545 := AffineClosure.positive t13544 l13544
def t13546 := AffineClosure.negative t13544 l13544
def t13547 := AffineClosure.negative t13537 l13537
def l13547 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t13548 := AffineClosure.positive t13547 l13547
def l13548 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t13549 := AffineClosure.positive t13548 l13548
def l13549 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t13550 := AffineClosure.positive t13549 l13549
def t13551 := AffineClosure.negative t13549 l13549
def l13551 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t13552 := AffineClosure.positive t13551 l13551
def t13553 := AffineClosure.negative t13551 l13551
def l13553 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,-1,-1]
def t13554 := AffineClosure.positive t13553 l13553
def l13554 : Linear 13 := ![1,1,1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t13555 := AffineClosure.positive t13554 l13554
def l13555 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,1]
def t13556 := AffineClosure.positive t13555 l13555
def t13557 := AffineClosure.negative t13555 l13555
def t13558 := AffineClosure.negative t13554 l13554
def t13559 := AffineClosure.negative t13553 l13553
def t13560 := AffineClosure.negative t13548 l13548
def t13561 := AffineClosure.negative t13547 l13547
def l13561 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t13562 := AffineClosure.positive t13561 l13561
def l13562 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t13563 := AffineClosure.positive t13562 l13562
def t13564 := AffineClosure.negative t13562 l13562
def t13565 := AffineClosure.negative t13561 l13561
def l13565 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t13566 := AffineClosure.positive t13565 l13565
def l13566 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t13567 := AffineClosure.positive t13566 l13566
def l13567 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t13568 := AffineClosure.positive t13567 l13567
def t13569 := AffineClosure.negative t13567 l13567
def l13569 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t13570 := AffineClosure.positive t13569 l13569
def t13571 := AffineClosure.negative t13569 l13569
def t13572 := AffineClosure.negative t13566 l13566
def t13573 := AffineClosure.negative t13565 l13565
end W113Vega13.C00

namespace W113Vega13.C00.N13477
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13477
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13477.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x20bd8047b44b03aefa6,0x110201000110,[.raw 2 0x35fdfd7 8 0x13702012f020704]⟩,⟨2,0x19c958a54d2e20e2bd2,0x110101000120,[.raw 2 0x35ddfdf 12 0x137020133012f012d020308]⟩,⟨2,0x3fb07bd0946ec1488bc,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0x46be3e453329589bf12,0x1001010200110,[.raw 2 0x1f77fd7 16 0x1350201320130012f012e012c02230c]⟩,⟨2,0xe8d38fa058754134da,0x110011000121,[.raw 2 0x35f5fdd 21 0x12d0214380a330a2f052b02200419021702110f11]⟩,⟨2,0xcabf8d70941edc9930,0x1001210111001,[.raw 2 0x1f7757d 8 0x12f020704013702]⟩,⟨2,0x2e5b92b820df1b27146,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x197bbe69ff62442162,0x1010010201110,[.raw 2 0x1df7f57 16 0x1350130012e0223080132012f012c06]⟩,⟨2,0x1465ed0b8650439a7c,0x1001010110021,[.raw 2 0x1f775fd 12 0x133012f012d060138020604]⟩,⟨2,0x94ad1d1ccf3cbb43a,0x110210001110,[.raw 2 0x35f7f57 12 0x138020704012f012c012b06]⟩,⟨2,0x35dd78d76bfa7d84,0x1010210001110,[.raw 2 0x1df7f57 14 0x1350130012e060132012f012c06]⟩,⟨2,0x9ac720140087e8b960,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13602012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13477.length) := [(0xf8049fae4a70a5e154,0,40),(0xe7e89516a1ab2a5b24,3,40),(0x3fdbdfbc6a12dd64840,11,14),(0xf2ea4e4f29a21e749e,13,50),(0x5300094578daf36dc,14,18),(0x94aa4a2207a8a31259e,14,47),(0xc4129424e80bd2c302c,14,56),(0x1a2af21fce14043bdc,15,24),(0x1f7311eb9f6467c16ce,15,44),(0x73cbd2cfb7e4f80056,16,56),(0x18b41303d3a8ac754b6,17,44),(0x4e9dd0e98e2f56ffb26,17,46),(0xbe86d3ffe74e36d78cc,17,51),(0x21c471e1464d27843d4,17,52),(0x9e13ae1eaeb54aee7a,17,56),(0x16526b6d94ceabc1b68,18,18),(0x1ad11fecda5e12352da,21,56),(0x488b7414a7dea48f250,22,44),(0x1027ab14d418262710,22,51),(0x2a3403bd1628a489ce,23,40),(0x1d4e47d00e2812e441e,23,46),(0x17c540a7862f33245ba,23,47),(0x1dc8266428fe514359ac,24,34),(0x9c195ea092d226aaede,24,48),(0x4d7cba4562f812bb1e8,25,43),(0x2aa760b305a05d5f670,25,53),(0x39e8578584185005f64,25,56),(0x20ee1e4b88369c079bc,26,34),(0x6db72f2308223488b8c,26,35),(0x2d653cab2a8b5684838,26,44),(0x6cf80438f69101e3ee2,26,51),(0x87606d845823e4ee086,26,52),(0x95632a50ec96c3d7d60,26,56),(0x20e74e248f56d16012,28,40),(0x131163e95a5997f07fa,28,45),(0xa0fe6ffea2b2896e0e,28,46),(0xca3aeeeaf8af98ec3e,29,43),(0x8b274038307312fba,29,46),(0xaabe375e5ad59f115c,29,50),(0x35bc86bc20343de96bc,29,51),(0x2cc501e26cb7bc8244,29,53),(0x100d7c298d6e87d62b8,30,35),(0x38f7f64e61ef1951a4c,31,35),(0xe6a3c9747813efe8a0,31,44),(0x35339200b92b8d652d0,31,46),(0x130d1caf825a9334eb4c,32,34),(0x1a923559f78a39cbac4,32,36),(0x59e8ca3dff807b76c0,32,40),(0x12d480c37208ab7c2d0,32,44),(0x1549adf27901ff5ef82,32,45),(0x3f1de38d52f2fee79fc,32,52),(0x43c118e43585167af1c,33,34),(0xa065002b201b13f210,33,35),(0x204ffd8edc639b0fc2,33,40),(0x2fb2276d5b7af469f5a,33,44),(0x272311f22c52d0df3ca,33,46),(0x2e487494ef6590de0e8,33,51),(0x8d60662626cdc40be22,33,56),(0xddc8b58ddc0725ee,36,38),(0x2fdc2edc110bb1a9b3cc,36,54),(0xb4494892720bd6d22,38,46),(0x496dffb295abdd8272,38,51),(0x9a18455b445d9f367,39,46),(0xe30d98b785ceca6742,39,56),(0x96af2bad173b56ef7f,40,43),(0x3e610d49988dfeb1dc,40,46),(0x99696905e717dc64c6,40,47),(0xeeb7d0e75292ea880a,40,54),(0x289b82599f0b06d680,41,54),(0x41ce221f50677bac65,42,44),(0x1792a542f7ccf895ad9,43,50),(0x20cfa64b22a84ce05b1b,43,51),(0x7e937ffda3928211097,44,52),(0xc5f15c128faa3c01ef9,45,54),(0xc3ca48c70e76b25834c,47,50),(0x19376b822b7764e28b97,50,54),(0x9af347418822b6fa26c,51,54),(0x1b8fe5e90029bbd43500,52,54),(0xf435cdcc5989191fcf,53,55),(0xa559ebe7e235e199111,55,55)]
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
theorem conclusion : AffineWireTree.Solves t13477 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13477

namespace W113Vega13.C00.N13479
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13479
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13479.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x90a08175a2b113e25a376a,0x2010010000111,[.raw 2 0x3df7fd5 23 0x139020537053505330532052e0220021806120a030f13]⟩,⟨2,0xb6e2d89472aa6ececfdee,0x2010010001111,[.raw 2 0x3df7f55 16 0x13902030401350132012f012e012c0a]⟩,⟨2,0x5274682335a2811bbb049c,0x1020010000111,[.raw 2 0x1ff7fd5 23 0x139020537053505330532052e0220061c02180a030f13]⟩,⟨2,0x36f2b087f74799356e309c,0x1010010000112,[.raw 2 0x1df7fd7 12 0x139020132012f012c020308]⟩,⟨2,0xb532994b8477f33b3ba5f4,0x110101000120,[.raw 2 0x35ddfdf 10 0x1370201330203020006]⟩,⟨2,0x846700839deb2f08449a6e,0x1010010000121,[.raw 2 0x1df7fdd 16 0x13902013701330132012f012c04030c]⟩,⟨2,0xa60df61b02998d0bf084fe,0x1001010200110,[.raw 2 0x1f77fd7 16 0x1350201320130012f012e012c02230c]⟩,⟨2,0x6cf7ebd7c6d22d7c10811c,0x110101001120,[.raw 2 0x35ddf5f 10 0x1370203040133020004]⟩,⟨2,0x17b92cbc2733ba0644acf8,0x1020100111100,[.raw 2 0x1fdf55f 21 0xa39053705330a2f052e0620021802160f11013202]⟩,⟨2,0x17079ceb00a27a7ff02d12,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0xcfeef5a023ab2b509788e,0x110211000110,[.raw 2 0x35f5fd7 25 0xf3919370a331e320a2e0f2c0a24061f041e0a182d15012f02]⟩,⟨2,0x6147ca5fb7b0496b7a221e,0x111011000021,[.raw 2 0x3575ffd 16 0x13202013901370133012f012c04030c]⟩,⟨2,0x60e4f168f39f4f88b3f6f4,0x1001210111001,[.raw 2 0x1f7757d 8 0x12f020704013702]⟩,⟨2,0x11b0317a50cab34f78beec,0x1001010110020,[.raw 2 0x1f775ff 10 0x1330201370203020006]⟩,⟨2,0xcbf66b24058220ef64250,0x1001010111020,[.raw 2 0x1f7757f 10 0x1330203040137020004]⟩,⟨2,0x2e608d305c7bd5c0597c38,0x1000100111120,[.raw 2 0x1fdf55f 16 0x13901370133012f012c04030c013202]⟩,⟨2,0x25f15c06d2cf03b56281a6,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x2bd8d15cf7b621c0e53e0,0x1001200111001,[.raw 2 0x1f7f57d 25 0x12f020f3919370a331e320a2e0f2c0a24061f041e0a182d15]⟩,⟨2,0x8db724d4da9291be14cc,0x2001010100110,[.raw 2 0x3f777d7 8 0x13502012e020004]⟩,⟨2,0x184273e3c222b0b2387cf6,0x2110101010001,[.raw 2 0x35dddfd 16 0x1390132012f012e012c0a0135020304]⟩,⟨2,0x180452b5ee4875bfcabcb0,0x2110101011001,[.raw 2 0x35ddd7d 8 0x12e020004013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13479.length) := [(0x75148459d584ff35312ef4,3,39),(0x33dc8a8d9072ac3e4fb4a4,11,23),(0x42f939ad0400e0b95c622,11,39),(0x12bbda9e0f0490804de958,11,42),(0x3a432320ae83fc55d94ed8,13,35),(0x1003268d03dbf5da871676c,14,51),(0x7035515d167390ea3ad370,14,52),(0x6cd65e488733703b6dca2c,15,32),(0x6be2f610100786e4315588,15,33),(0x5b2576390b53a64737556a,15,57),(0xa73e5c229fee7ab5648cdc,16,24),(0xe81a21d79b50f7f37bbac8,16,45),(0x43a5c2c61d8ce77f4cb1d8,16,57),(0xb9861729eeb58945fc75da,17,44),(0x13731a392efa18504642a8e,17,46),(0x2e80633510028c4142a2972,17,51),(0xac3ebed3d7772d07f73bd0,18,18),(0x3f7a09450fc03cf1471d7c,18,24),(0x7551e057f11df5f5691096,18,44),(0xc1dc89bd3ed117050d3650,18,46),(0xe81a21d79b50f7f37bbac8,18,52),(0x3490401604d065a3b04de0,19,44),(0xc1eff14a4e9a5a34d1730a,20,44),(0xbc34479b60972ace3593ea,20,48),(0x9f86696ce4f9a62295d4e2,20,50),(0x156cf6b6f3e8c9e7871abb8,21,51),(0x2f60a391aa37140dcfd934,21,52),(0x170c56520f1a4ab0561d74,22,45),(0x6ee30d4c82143709663460,22,51),(0x140a1f070dd0f43938255c,24,24),(0x18ae2b71ca52397247ef2,24,40),(0x7faf0c4482891f15138c1e,24,47),(0x50c77edfff9f6adeb73eb4,25,29),(0x1a6bcf9033d895d9f4f8ba,25,52),(0x1afed08f39eae97aef4eca4,26,35),(0xc7ffb2b3ba95cc35d443c6,26,46),(0x3e4a3503db09dcbf0ba418,26,47),(0x2bc493941757befeac60a40,26,51),(0x1aefcc2fb670b2159ef2060,26,52),(0x6a254623019c36a556482,28,40),(0x15800f6fed4dba4a18ed91a,28,48),(0x23ea0d6916ceb60659eb44,28,51),(0x223eb1b0c4458b4e173490,29,29),(0x65066d791ba16376b7f280,29,32),(0xce2b4739d6942eced365e8,29,44),(0x2bf7d07e84718bc87d3702,29,48),(0xbac13abb1657bd9953c0fa,29,50),(0x1ae46677f09e5c0437b5938,31,46),(0x134185506e2a5c22511be30,31,47),(0xe2aa5213f757136391c536,31,54),(0x10fb2c1417185608ba08d9c,31,55),(0x43bc053c55caf58680a18c,32,32),(0xf92338acb7abb88481cfac,32,34),(0x99e280fb57ba9c0b041f34,33,34),(0x5e2e4c78999bb1e78d9e5e,33,51),(0x1143e03831ac98b60efdea,33,52),(0x1a7f68b974be6199c42a36,33,57),(0x3b91e984d977dba45b160e,34,38),(0x3b530b0f8fe181a676769e,35,40),(0xa652c437d7b4697a07f61,38,44),(0x1800a8095eeb728aacef11,38,47),(0x4391b3994e2a2b9e8a62db,38,48),(0x291cf0864c0e8130ba63f5,39,44),(0x20bcefb9c0b57fe1edec3,39,53),(0x13c5d2a3e33180ea2a0ccc,39,55),(0x37a2a2cea686d90e07c1e,40,47),(0x26ca50349a2f57d32eeb12,40,50),(0x39fdcb40c1af10a1b73d04,40,56),(0x16cd7cd349ea0654c05bc1,41,57),(0xa1183e5e5d0e464337984e,44,46),(0xf952cd059fb680114faea0,52,52)]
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
theorem conclusion : AffineWireTree.Solves t13479 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13479

namespace W113Vega13.C00.N13483
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13483
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13483.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x951c02d9d9f5611ed8e278e,0x1001010100120,[.raw 2 0x1f777df 10 0x13502013a0224020306]⟩,⟨2,0x1f3c2002ad140d5caeb3864,0x1001010200110,[.raw 2 0x1f77fd7 16 0x1350201320130012f012e012c02230c]⟩,⟨2,0x9caa2675cc7f23ab343e7f0,0x110201000110,[.raw 2 0x35fdfd7 8 0x13702012f020704]⟩,⟨2,0x3e29a2f576366631b7abf6,0x110101000210,[.raw 2 0x35ddff7 10 0x13702013c013b013a06]⟩,⟨2,0x983f4f901db6263ee02e34,0x110101000120,[.raw 2 0x35ddfdf 12 0x13702013b013a0133020308]⟩,⟨2,0x53563857193eda38782826,0x110102000110,[.raw 2 0x35dffd7 8 0x137020138020304]⟩,⟨2,0x435b6de616770831afc4e26,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13602013902]⟩,⟨2,0x4fd722e7cc18af32fc048f0,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13c022404013202]⟩,⟨2,0x1a30609fd5c073a945a4c8e,0x1001010121100,[.raw 2 0x1f7775f 8 0x13c02013a022404]⟩,⟨2,0x31931b4d06522eecfe54da0,0x1001010111200,[.raw 2 0x1f7757f 10 0x13c02013b013a013706]⟩,⟨2,0x2a9d4d154f91b73e25e02ec,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13c0137012f06013202]⟩,⟨2,0x26e3499f0709f642e4faa76,0x110101211001,[.raw 2 0x35ddd7d 16 0x1320130012f012e012c02230c013502]⟩,⟨2,0xd7732a436e807db6fd444a,0x111021000011,[.raw 2 0x357dff5 8 0x13202013c022404]⟩,⟨2,0x25aac2c42a4346343d4eba2,0x110101011021,[.raw 2 0x35ddd7d 10 0x13a0224020306013502]⟩,⟨2,0x220cc14faf54e14e73e04f4,0x1001010110021,[.raw 2 0x1f775fd 12 0x13b013a0133060137020304]⟩,⟨2,0x2ad8dfe9f3aab6d76fdd098,0x112011000011,[.raw 2 0x35f5ff5 10 0x13202013c0137012f06]⟩,⟨2,0xa73e1400c539f99a54ee4e,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x9ffba2f6b95192bc58e212,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x12d9005d6c738e69f822542,0x111001020011,[.raw 2 0x357dff5 8 0x13a02013c022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13483.length) := [(0xd76379523395595c42c7b6,13,43),(0x157d11de7c81bf7d863784a,13,47),(0x3f62740af3d21ea762921d3c,14,35),(0x23080c2ad5a81dd07f439390,14,36),(0xc4e2e769050b73a4b12f058,14,52),(0xa88b4e8fbf8faec09c1e010,15,35),(0x410e48a770a75e7f7b4f046,15,48),(0x2e86947dfb6c512962707cc,15,59),(0x782224f032e931bf1af02a4,16,60),(0xde3e5f709047f54680a8c74,17,36),(0x8ee55f78eb755ce920a6252,17,46),(0x1889b7a1fb4dee8e12c70122,17,51),(0x3df227775533daffa2c3756,17,59),(0x4331b4c52fcee43a12c14fc,18,18),(0xc519eb8bc9e1cc136d52f4,19,45),(0x124d444f7ad56d447f7cad0c,21,34),(0x46f83d766ea0ade02fe2af8,21,51),(0x514980e986213b5f87239c8,23,46),(0x7f677e527458152564195f0,24,34),(0x1035d5fa7e6dd0fe32c3d940,24,47),(0x16673cc91fc1d8a23ea8886,24,48),(0x16178eef50798275f0b030de,24,59),(0x7a02f8ca3d1d82f021d17d4,25,35),(0x990ffb4c2ea5e5c52e3e00,25,52),(0x28b2302560c0dcb6e2370b0,25,58),(0x7ae6569d88b745743025164,26,34),(0x7e474ee80ec971b7f3274ba,26,46),(0x3c0510e4de2820885d7e822,26,51),(0x29b80a6c983747077a5e9ca,26,52),(0x45cedf7ccda244b6cb5256a,27,46),(0x3e6c937e65a7e309a6d513a,28,46),(0x178ed93825a4706abde0906,28,59),(0xb0d8c28d550ee3f3037fc,29,29),(0x30de1b89173967954af538e,29,46),(0x6a6dd256d8a447a9e82f384,31,55),(0x152e4ed5d091cd643ef6d6fc,32,34),(0xf0d1e90afe6b5748f3ca378,32,36),(0x320d7ac6bc617117c318048,32,48),(0x55951d59c799ffc9645aae6,32,51),(0x18a91d61da7938ad43d9edb6,32,59),(0x1d50103840c26ffc5aa62d70,33,46),(0xdd746cc92ac2637eac2fc3e,33,52),(0x13289398b4428690666f030,35,38),(0xfb18c317fd16f95007d140,35,42),(0xc456698eb2113852a5e07c,36,38),(0x14f7a5323e481be2feb5ccca,36,54),(0x9e41611aa6b0960b8acbba,38,46),(0x146a12f4cb1d873bf3f86e,38,48),(0x48c4f3b7ed1485957b428,38,50),(0x682c3e66034ec3cf440f8d,39,46),(0x10de3a546823b15c18b7dc0,39,50),(0x115c988ad6834ca17bffd49,39,53),(0x1365ad028464c4113f236ba,39,55),(0x15d4ed45050e064a1c98f5,40,40),(0x30485b3e427e71396017ce,40,43),(0xb1987f95ff706a765c8ef5,40,47),(0x1eea72e1155c26f0eb3945f,40,50),(0x151631628f26a3ef240943a,40,60),(0x46712781c3e716b86d880c,41,54),(0x18316e78e000fa9ec49a866,42,45),(0x29c224146177a45940943a,42,59),(0xb7746bb59ae4033c807a085,43,43),(0xa1c4346cfc86ef1fa90eff4,43,54),(0x132ec33807ce9d7bd02bdd90,44,47),(0x23be2dcf8ddd18705c174c09,45,47),(0xa9bb7701fce06cd7702c649,47,56),(0x1d3f7af777cf719e7b1ffdf,48,54),(0x288b6beafa03e4e22dacb5f,49,52),(0x12f3708bdb8d0ac218000b09,51,60),(0xce7f69c3e5127204447d2ca,52,52),(0x1a62dc39330047ba5e6903ae,54,59),(0x2f8818d19ec870077b3bd5c,57,57),(0x88fbc2c6aca6b55d4ed0e81,59,59)]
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
theorem conclusion : AffineWireTree.Solves t13483 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13483

namespace W113Vega13.C00.N13484
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13484
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13484.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x102acd86f72b44758,0x1001010111021,[.raw 2 0x1f7757d 12 0x13b013a0133020308013702]⟩,⟨2,0x43097a1cb899dd0da,0x1001010200110,[.raw 2 0x1f77fd7 33 0x135023c3c053b14392330232f0f2c07281e2401b423322230211a200a1901d71b]⟩,⟨2,0x24cdbf73a8738a860,0x1001010100120,[.raw 2 0x1f777df 10 0x13502013c0204020306]⟩,⟨2,0x17a528286b3fc062,0x110101000120,[.raw 2 0x35ddfdf 12 0x13702013b013a0133020308]⟩,⟨2,0x58294bb093e90d5a8,0x110201000110,[.raw 2 0x35fdfd7 8 0x13702012f020704]⟩,⟨2,0x491507fd1839738a,0x110201000011,[.raw 2 0x35fdff5 22 0x13c02012a01290128012701261421141a461801af11]⟩,⟨2,0x3825cb04b8c3037c,0x110101000021,[.raw 2 0x35ddffd 27 0x13c02053a1e370a352333052e052d012602201a1a041850034b17]⟩,⟨2,0x2454b40a0fba2ac78,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013c02]⟩,⟨2,0x9ff9a1e461381d38,0x1001010111120,[.raw 2 0x1f7755f 27 0x53a1e370a352333052e052d012602201a1a041850034b17013c02]⟩,⟨2,0x4373790b24e1406fc,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13602013902]⟩,⟨2,0x2fd1f6e9b7cb694c0,0x110101011021,[.raw 2 0x35ddd7d 10 0x13c0204020306013502]⟩,⟨2,0x5fb7f182fc854888a,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0x698d037baadc5f6e,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13602012c020304]⟩,⟨2,0x3d8a49ca20f3c0bb2,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13484.length) := [(0x57c91e1b8e901a6c,3,40),(0x1d4e7d60aa9700bac8,11,18),(0x7c2177b7030ce6132,11,57),(0x565bcfd8280c1a368,14,51),(0x48b0de9cd0a2c7a14,14,52),(0x236fa0236f21ca8c8,14,60),(0x63c1e056925d237c,15,35),(0xbd6c0cc6fcbcc97fa,15,48),(0x8e55d97d070bd35d4,15,54),(0x49de1c9162fd93d9c,16,53),(0x1872b520ee34b686f8,17,51),(0x98a6da905c2c740b2,17,52),(0xc71c020abf568c2d4,17,60),(0x19b00f5d568dcb75e,20,50),(0x30f85e05674715fa,21,46),(0x10b55a94f3cb4550,21,60),(0x302f1354c75a53b54,22,45),(0x695acaff22ce3a21c,22,50),(0xb99caf755713ae804,22,51),(0x192186dbe5afc4c02,22,52),(0x1351013c99c46d4c,23,46),(0xe20d13ff245b4132,23,50),(0x17577b1b1c36bfb22c,24,34),(0x964f6473105e2218,24,40),(0x4159f2ee010605b80,24,51),(0x6db60d4e79435434e,25,50),(0x45e0a7341003503ba,25,60),(0xde1df38c2009abe6e,26,46),(0x5f4e5184879bb58,26,50),(0x74951a0a56d84b3f4,26,51),(0xb605ccdd4578e85ca,26,52),(0x7d704127e224a692,27,46),(0x16b184b021257ac36,29,50),(0xac5a2ad57f567704c,31,46),(0x145ad0390ef2b2aefc,32,34),(0xb0c878d86c2972460,32,35),(0xc1b1e9b6ace91d06a,32,45),(0x4ab5fa259a9d70a0,32,46),(0x4b04e9d052e17c7ac,32,52),(0x65db09d14672cbcf8,33,46),(0xc331040246dc2a3a,33,51),(0x82abfd95d6dc2880,33,60),(0x66f353d7d6191eebc6,34,45),(0xebf1144a34ee8a48,35,40),(0x72317cf6689eef45c,35,44),(0x239356409db344266a,35,59),(0xce6edd1c58395b44,38,46),(0x58a9d403abcc3389,38,60),(0x2ae4c1809d9ae545,39,50),(0x548eb237676e455e,39,53),(0xd038ce9d3e0ffbb,40,40),(0xadcf1f3fb9488c4a,40,43),(0x197cf3d45c215276b,40,47),(0x2381205a67c08db8,42,46),(0x1e781b3831b8f638c,43,50),(0x148b3b230b03e8bf6e,43,51),(0x38dcfb3e1735b4519,43,59),(0x100deb8372fce1d72c,43,60),(0x24078d8b98e1a4fec,44,46),(0x480de2a46017e4ecb1,45,54),(0xad55d8163e219e2d1,46,59),(0x4472737e11dce78bf,47,59),(0xbafd8f95d61da8f76,48,48),(0x1077d65ae23903a9b5,48,50),(0x7f3520ca18f7adc5,48,54),(0x19ea51ce6bb8579368,51,54),(0x1a8ae6f8a1b05b677a,51,58),(0x15f5fe42394da96f,52,53),(0x899b1901f414afb48,52,54),(0x1905a3a5cc044bed20,52,55),(0xd27819a055a9970eb,52,58),(0x103383d2b6bf77f217,53,53),(0xb3020b45f8ada2ede,53,59),(0x2399b92cbd5c9ddf7a,54,59),(0x148f94515ca615d42f,55,55),(0x2640a18fec70429e2,56,60),(0x15924722bd0dbf4d3a,58,60)]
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
theorem conclusion : AffineWireTree.Solves t13484 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13484

namespace W113Vega13.C00.N13486
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13486
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13486.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x10dc4b8b48ba2c7acc7d4e,0x110201000110,[.raw 2 0x35fdfd7 8 0x13702012f020704]⟩,⟨2,0xd1f496c2726f66beb2034,0x110101000120,[.raw 2 0x35ddfdf 10 0x1370201330203020006]⟩,⟨2,0xe6d0ea959464d4c4ae5ec,0x1001010200110,[.raw 2 0x1f77fd7 16 0x1350201320130012f012e012c02230c]⟩,⟨2,0x65b499dbf040b85c0f0c8,0x1001010100120,[.raw 2 0x1f777df 10 0x13502013a0224020306]⟩,⟨2,0x5175f2e4014576b57968,0x110011000211,[.raw 2 0x35f5ff5 12 0x12d02013c012f012c020308]⟩,⟨2,0x8b41ed2115c3148686530,0x110102000110,[.raw 2 0x35dffd7 8 0x137020138020304]⟩,⟨2,0x4b3d6af09214df92c6af4,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13602013902]⟩,⟨2,0x654001b4502c378e4b2ac,0x1001010110021,[.raw 2 0x1f775fd 10 0x1330200040137020304]⟩,⟨2,0xa6d20884af343d0b82a5a,0x1002100111100,[.raw 2 0x1fdf55f 12 0x13c012f012c020308013202]⟩,⟨2,0x170811ecf497e9985ddd76,0x112011000011,[.raw 2 0x35f5ff5 12 0x13202013c012f012c020308]⟩,⟨2,0x2fd68963f5a6b375c4026,0x1012010001110,[.raw 2 0x1df7f57 12 0x13c0203040132012f012c06]⟩,⟨2,0x624469e944046b1237cc8,0x1001210111001,[.raw 2 0x1f7757d 8 0x12f020704013702]⟩,⟨2,0x888026f6274fc50c13b74,0x110101011021,[.raw 2 0x35ddd7d 10 0x13a0224020306013502]⟩,⟨2,0x6493d46f102d57ae2983e,0x1010010201110,[.raw 2 0x1df7f57 16 0x1350130012e0223080132012f012c06]⟩,⟨2,0x39cce7eac12da30dd5bfe,0x1020100111100,[.raw 2 0x1fdf55f 16 0x13c0130012f012e012c02230c013202]⟩,⟨2,0xf5e652917b8e31d72a5e,0x100101111200,[.raw 2 0x37dd57f 8 0x12c020304013602]⟩,⟨2,0xdbca758ab1a2874850aa,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xbca1453736cb53ff6de8,0x110100201110,[.raw 2 0x35dff57 10 0x1370222020306013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13486.length) := [(0x1e55b239200ed5979f4174,13,35),(0x1ab286ff1ef9e39e3bc1b0,13,47),(0x676e8222e23d29f9d85fa,13,58),(0x2dba6717f65714c9bbcf00,14,34),(0x103257a4af91109cb8c58c,14,36),(0x5d019d9474df7e11e276,14,47),(0xcf505634c295eb29c8808,14,51),(0x3202839a93eb46c16caf1e,14,52),(0x1663e9459b7eaacbeaba1c,15,48),(0x3c9cc879085c69eda7c048,16,35),(0x2088ff30c1b13e5641381e,16,60),(0x6043b4e9f09670b461c800,17,36),(0x7a558c6b13038aa0a0448,17,51),(0xeb7838575608ae8838458,17,53),(0xc165810f96792479b1d98,18,18),(0x6b09b2fac8d2721b535ca,18,44),(0xc5616bed0008f4654d69c,18,46),(0xe51c29bc90b39059155d4,18,59),(0xb77f1802297c049cbd96,21,52),(0x9c9ee0376fb06cf94effa,23,46),(0x308f9e8c858f57e4bc1b4,24,24),(0x296afcbc1c788c7b3c4fa8,24,34),(0x64255a2cfafa262a9dae1c,24,47),(0x12ee011e8089822433575e,24,48),(0x79cb0442ec43f77a83ac,25,25),(0x18f285458c69291f1fb724,25,35),(0x2a1d46cc7e02cbfa2b8a8,25,43),(0x213e3797dcb759dbbff692,25,47),(0x590ec13cf41c4a2a43518,25,59),(0x2e86e149707a5e05ade246,25,60),(0x60015821fd338389e5fa74,26,35),(0x1e2116494fb2af900c4fa,26,44),(0x36f1060368555ebb667ade,26,46),(0xab732a931e89789e7c074,26,51),(0x1e9aaceb08a07be02ff55c,26,52),(0x3fd03e826731645254284,27,47),(0x107521d40b588cb45ca1e6,29,45),(0xcfcfb0b6060a9b3f4a870,30,60),(0x568587d5527f9989ae9ec,31,46),(0x29dff3a22be5f0ded86e88,31,60),(0xe9280dc98d6d86620d9e0,32,34),(0x3aa48fcd3860f93d841b2c,32,36),(0xe2630e61ac5ee2bbf247c,32,48),(0xde1bc026d272f315fc09c,32,52),(0x38be97e06cc8cd5c4135d8,33,36),(0xb589954add24853e64d18,33,46),(0x271abf73b10091c5849ef0,33,52),(0xadee382c3cd9759bd0acbe,34,45),(0x3308e4a84bb1843339d42,35,38),(0x4282a14443797e7176192,35,39),(0x58734989ac5f08255e5f8,35,40),(0x6320f5378161511f0d0ee,36,38),(0x269d867f77e7ca0dee1c3,39,46),(0x1e59b1d8a4e3ef6eca385,39,55),(0x17ac77e3b224d52266f51,39,59),(0x5d50ca75a2fec523ea39,40,40),(0x3eacce519b21e72b5a949,40,48),(0x2720f11e38c90b6c4956d,40,50),(0x78d0a6ee81a3753193279,41,45),(0x219beca237a584255514f,43,43),(0xd002baaaa91a8c28acb47,43,59),(0x9977e2363b395caa6c25f,44,44),(0x2cc28cb83fb9163e743fac,44,47),(0x51c909831175078ba94d66,45,47),(0x120da5016b78c561d7f1ab,46,46),(0x270c2771c307d364c6ddff,46,59),(0x21655c6d5af3ac2cb17aac,47,56),(0x19fe0167a322d8c7a3373e,48,48),(0x2cc6ac225e34fc764eff71,48,60),(0x1033eceb592f25c895a622,50,59),(0x23890f7536dc80c7c18fef,51,56),(0xa6e91781dacd46a91e1b,52,56),(0x2a0aaf8123514abc208e48,53,53),(0x31f2aab4654b8f9d284419,59,59)]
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
theorem conclusion : AffineWireTree.Solves t13486 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13486

namespace W113Vega13.C00.N13488
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13488
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13488.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xf6658957117d6a778,0x110201000110,[.raw 2 0x35fdfd7 32 0x13702373c143428331e32233137305a2f03281e24021b2a1808170e0d01c81b]⟩,⟨2,0x39cf0b470880d6672,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13602013902]⟩,⟨2,0xe34dd83cd34ee466c,0x110101000120,[.raw 2 0x35ddfdf 34 0x13702373c053b37340187331e321e303c2f0128081d201a16190a1601d20301f51b]⟩,⟨2,0x15bf1c9bd86566f32,0x1001210111001,[.raw 2 0x1f7757d 32 0x373c143428331e32233137305a2f03281e24021b2a1808170e0d01c81b013702]⟩,⟨2,0x569ec614697bc900e,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0xe4dd1788589381c0,0x1001010111021,[.raw 2 0x1f7757d 34 0x373c053b37340187331e321e303c2f0128081d201a16190a1601d20301f51b013702]⟩,⟨2,0xa65256af67338f594,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x2215406f90be8f01c,0x1001010200110,[.raw 2 0x1f77fd7 39 0x1350202ac3d08e53c7d3704d83003db2e01af2d0e2924280baa2302ca2002b61d01d216119819]⟩,⟨2,0x10501781f427dd2dfc,0x1001010100120,[.raw 2 0x1f777df 25 0x13502143c0a3b05340f300f2e0221041d0219021614012315]⟩,⟨2,0x16907b318c0c616f8,0x110101211001,[.raw 2 0x35ddd7d 39 0x2ac3d08e53c7d3704d83003db2e01af2d0e2924280baa2302ca2002b61d01d216119819013502]⟩,⟨2,0x258103b5e440116ce,0x110101011021,[.raw 2 0x35ddd7d 25 0x143c0a3b05340f300f2e0221041d0219021614012315013502]⟩,⟨2,0xfdcc024f341eea,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x741f24365a31ac74c,0x1000100111102,[.raw 2 0x1fdf55f 6 0x13d02013202]⟩,⟨2,0x34310f85db5ce8784,0x111011000021,[.raw 2 0x3575ffd 12 0x13202013d01370133020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13488.length) := [(0x2619db2a754069b69e,3,51),(0xa21c00d60f87f7950,11,14),(0xb94a78dca5ef51290,11,18),(0x15f422ed73e3c6c7aa,11,55),(0x3f0a4d01bcd60f8dd8,14,36),(0x272b9984d3ef38d9f0,14,51),(0x1f731aa11eaf742aae,14,52),(0x507c426598c014fa,14,60),(0x829aef43a7e7dcc78,15,48),(0x73c547e134c5094c8,15,61),(0xb130e68b77b505c22,16,53),(0x368babb718cb47e808,17,34),(0x4e9f63678137e7c18,18,18),(0x86fd10f5550ec0736,18,53),(0x13bae9082425c075c0,22,35),(0x867253062e31369fa,22,52),(0x3688d03c18c58457c,22,53),(0x89edc05f8baf2c88,23,46),(0x7a4807caa46640d8,24,24),(0x7a62d518f61d2b990c,24,34),(0x5d4295dc4684abe3c,24,44),(0x17fa173b95cb978f36,24,48),(0x7dac4345996f96954,24,61),(0x6a0918e54894305a4,25,46),(0x17da8dd62fb2c7d502,26,46),(0xec74e704621967098,26,52),(0x1457393a5a78ddd89c,26,59),(0xe2ac69fb7cd4576c,29,44),(0xceecffdfeb44c2ae4,29,45),(0x1244cce89533ba4ee,30,46),(0x1c976b7b660b69341a,31,46),(0x6ae0f97781d6e68ec,31,59),(0x41fb85d80838557f68,32,34),(0x770124b4d33902a360,32,36),(0x1ab1acad3cd230f54,32,48),(0xcdb0deaeb2e243c50,32,52),(0x20cf0df79dcc0348a,33,46),(0x10e6f9cc92c0cccfde,33,52),(0x81208dc8d747a732a,33,59),(0x114b729bf4340204fca,34,45),(0x1ad313d6c661c834ee,34,53),(0x19ab769aa2d1cc9116,34,61),(0x705e4a1cbf9d96feb4,35,35),(0x2fde7cf96e9e907f9a,35,51),(0x3e2c37b9b65632ac36,35,53),(0x15b7fd63d6054984,36,38),(0xcb1191257e05084cbc,36,54),(0x67ab7c84c21ea91b,39,46),(0x1badb6689d67b4e6,40,40),(0x14e32566f43322613,40,43),(0x42113a5bb5f66c148,40,54),(0x12c87e43031567e94,40,56),(0x2b53d5eedb951535fb,43,51),(0x42c6f2d449e761a2ea,44,47),(0x161cd9f3c92c0184c,44,55),(0x162b46cd5b97732c2c,44,59),(0x142b217bf49233f1c2,45,48),(0x13834393731399ea0,45,51),(0x209ab28e9b6fe40fcd,45,54),(0x16e49b1b64286432da,46,46),(0xe880ff9b7ca13022d,46,51),(0x4ea2d2c622a68e689c,46,57),(0x50fc01262a8fda335,46,59),(0x26ecaa3f3e8522f9f,47,56),(0x8f4d4d0f382d7262,48,48),(0x857e80fd82377ccb3,48,54),(0x5e38e96422927028a,51,54),(0xc9dac7deb9e84d8ee,51,59),(0xb065bd42e4ac7bcd0,51,61),(0x293e55ba9280e13121,52,54),(0x25c3d8af786f3aff80,52,59),(0x4187dc8c4c5c7e5e61,52,61),(0x2c85a39a146c2524e6,53,53),(0x126f482db6e6c8bede,53,61),(0x8ed88d31427869d4e,54,60),(0x4a73c90a787bc45e02,55,55),(0xef320a51cfb1b0622,59,59)]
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
theorem conclusion : AffineWireTree.Solves t13488 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13488

namespace W113Vega13.C00.N13489
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13489
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13489.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xa3f39b4c51acb333f6e,0x1210010001111,[.raw 2 0x1df7f55 10 0x13402013d012f012c06]⟩,⟨2,0x15d7c4ff65ef551b01cc,0x110201000110,[.raw 2 0x35fdfd7 32 0x13702373c143428331e32233137305a2f03281e24021b2a1808170e0d01c81b]⟩,⟨2,0x17284ac8edf9d73a694e,0x110101000120,[.raw 2 0x35ddfdf 25 0x137020a3d0a3c05340a3305300a2f052e061a021902161915]⟩,⟨2,0x38c0c504b93258ab6ca,0x1001210111001,[.raw 2 0x1f7757d 32 0x373c143428331e32233137305a2f03281e24021b2a1808170e0d01c81b013702]⟩,⟨2,0x13383dceefa41dac863c,0x1001010100120,[.raw 2 0x1f777df 25 0x13502143c0a3b05340f300f2e0221041d0219021614012315]⟩,⟨2,0x7c42c49faa4c9206736,0x1001010200110,[.raw 2 0x1f77fd7 27 0x135022d3c0a360a300a2e02283224462306210e200e1d0a165f17]⟩,⟨2,0x721f08824c29d277278,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0x84c8e198bf0a0f26d52,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13602013902]⟩,⟨2,0x4999e2c68b932ce4b86,0x110101011021,[.raw 2 0x35ddd7d 25 0x143c0a3b05340f300f2e0221041d0219021614012315013502]⟩,⟨2,0x227c1dcf11ea48c7958,0x110101211001,[.raw 2 0x35ddd7d 27 0x2d3c0a360a300a2e02283224462306210e200e1d0a165f17013502]⟩,⟨2,0xecde645d36e86e9e5e4,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x55fa81c64973000c5e,0x211011000010,[.raw 2 0x3d75ff7 10 0x13d020134012f012c06]⟩,⟨2,0x1ed24e3af82b95d9c34,0x112011000010,[.raw 2 0x35f5ff7 8 0x13d02012f020204]⟩,⟨2,0x9bc56fabf72024fa790,0x1002100111101,[.raw 2 0x1fdf55d 8 0x12f020204013d02]⟩,⟨2,0x340aefcea444ce46de,0x201101110000,[.raw 2 0x3f5d5ff 10 0x13d012f012c06013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13489.length) := [(0x25dc02d0fa2bd733d1c8,3,51),(0x581ded50355c1bf3dfe4,14,34),(0x69cbda1b62229c722594,14,36),(0x2f81b1ad1003605d0290,14,47),(0x427dc39569b84687a4c0,14,51),(0x601c2778350028c08cca,14,52),(0xff166d95be27820cfe0,15,35),(0x3375fa0f0248f9dc7ade,15,48),(0x28cbba19e17ed52010a4,17,34),(0x11ca485716576fe7c0fe,17,44),(0x1ec28fe1ed24c82dfadc,17,46),(0x8648981c08f2bbc9326,17,52),(0x17de10c742888c1e2812,18,47),(0xa44c74632005394866c,18,61),(0x165e8e63d73d4dc8b2c,19,46),(0x447e74f31e684e03dae,19,59),(0x10d4e6a60ecdf49bc330,21,36),(0x1678c3b2469ddb11f142,21,61),(0xe2bfd9374a1bd3771cc,22,36),(0x1fdb1b7d159c67fd86b0,22,44),(0x23b7837d784d6c65ee2,22,45),(0x7a83a5c6b54c883f884,24,32),(0x890a565921b3809af644,24,34),(0xe6a8ab4ffa2c04e2fee,24,46),(0x20039cc74100fbcd5838,25,35),(0x1606aa220d5a615e4be0,25,46),(0x264fbf2b338eb8fe0558,25,54),(0xbd0bf527b45b3e9f270,25,61),(0x2ac2ae79c6dcb689b93e,26,46),(0x177e6b0e0fdd657d4270,26,51),(0x26b660336b9ac0bc6f1a,26,52),(0x3107a62e210540c5498c,28,61),(0x2fae1674cda051a25486,29,44),(0xbbf6e7d412d900a33d0,29,45),(0x3bb17aa25495dd863252,31,46),(0x37d661246199bbeecce,31,54),(0x87a0b8c8177237fadac4,32,34),(0x531dd3702a673144afa8,32,36),(0x1a43400a4f35c394bce6,32,48),(0x23b19f10d82f97a52840,32,52),(0x7716f272d440dce4e32,32,53),(0x6929bb2b07e57aebd94,32,61),(0x11f55d5fff847d5012a,33,44),(0x131f07e75457e342ed60,33,51),(0x7e08fffa4d6c91beae2,33,59),(0x122ee0bfbe37e76859c0,33,61),(0x6f021f58ffd1ce7e9080,34,45),(0xd7a6bfc7d83a9ab2c948,35,35),(0x2116c514bac71ec956f6,35,51),(0x1b66f88565e860001cf8,35,53),(0x480076da3cf50afb3364,36,54),(0xab141047889e8d8adb,39,46),(0x2560f9620f21739c3cb,39,61),(0x189f66c45f59a8e6d7,40,40),(0x1478eca5724f2fd3229,40,47),(0x2b0d9c953a29b45e1f,40,48),(0x46e971c9984eac089c7,40,54),(0x4706cade6ca6b3d8b9a,40,56),(0x1bb932a1bdfa4def6ab,41,45),(0x1d66ab351bc3a619fdef,43,51),(0x397295187521e10adaa8,43,61),(0x1952986768fd55d0fd0f,44,47),(0xd4a1cf1de142b138278,44,52),(0x343cdfc1dfdbdfa41895,44,55),(0x387c89b78876e9bdcd86,45,54),(0x22aacabbf75bf951ac07,46,46),(0x45f3d78f6deb80c092a,48,48),(0x9cf5e564b95634e0e563,48,54),(0x195869081d6018eafe89,52,53),(0x34648a1d148700a6e155,52,54),(0x3c524ef3e05be7bf11cb,52,59),(0x9a92da491490f0f9be1f,53,53),(0x166e22bf5cc8a4e029cf,54,60),(0x4dfacd1a1f9a29af11c7,55,55),(0x25e7fa23fbdd3213d733,59,59),(0x1f91ed889b43ddb42dd,59,60)]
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
theorem conclusion : AffineWireTree.Solves t13489 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13489

namespace W113Vega13.C00.N13490
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13490
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13490.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x8f8d1ab5d49f7a85a1f2,0x1001010200110,[.raw 2 0x1f77fd7 16 0x1350201320130012f012e012c02230c]⟩,⟨2,0x8f1e09d1f213393b5f52,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13602013902]⟩,⟨2,0x34d9c0882fc8a6775328,0x1001010111021,[.raw 2 0x1f7757d 12 0x133012f012d020308013702]⟩,⟨2,0xe3cf3c71699198b914c6,0x110101000120,[.raw 2 0x35ddfdf 12 0x137020133012f012d020308]⟩,⟨2,0x29ec53c0ae7352097b86,0x1000210101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0x115ee5936d1cb321f89b0,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13a020404013202]⟩,⟨2,0x3bd0b669df64a85d93a4,0x1001210111001,[.raw 2 0x1f7757d 8 0x12f020704013702]⟩,⟨2,0x161d3bf6d264540aac72,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13602012c020304]⟩,⟨2,0x4de90d9f6b9e08a9c40a,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x2a41d32acbcd20985324,0x1001010110021,[.raw 2 0x1f775fd 12 0x133012f012d060137020304]⟩,⟨2,0xc4d4e11a5560ad2976e,0x1011010001211,[.raw 2 0x1d77f75 8 0x136020304012c02]⟩,⟨2,0x24c0029cdc541b7b9db0,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0xfbf530581359390b3ca,0x110101001120,[.raw 2 0x35ddf5f 12 0x1370203040133012f012d06]⟩,⟨2,0x3410fde539da3935f990,0x110101211001,[.raw 2 0x35ddd7d 16 0x1320130012f012e012c02230c013502]⟩,⟨2,0xc6ac63e8383a9c29914,0x111021000011,[.raw 2 0x357dff5 8 0x13202013a020404]⟩,⟨2,0x89036658e9d93243140,0x1001010110020,[.raw 2 0x1f775ff 12 0x133020137012f012d020308]⟩,⟨2,0x162272d72b0202c33448,0x111021010011,[.raw 2 0x357ddf5 8 0x132020404013a02]⟩,⟨2,0xa4563b7df8321fe640e,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013a02]⟩,⟨2,0x12d989a377022cae3028,0x110102001110,[.raw 2 0x35dff57 8 0x137020304013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13490.length) := [(0x59a166e0e8f0c726233c,0,40),(0x430508ffc540285bc902,3,39),(0x3f0e5910bb7419756a480,13,35),(0x877e88bb6d05473f7830,13,46),(0x17dd4864ce2440fdd0854,13,47),(0x18d6421f00112c65ed074,14,52),(0x85f0f89553e3e7708a8,15,32),(0x47c299665c7efc2d267a,15,54),(0xb399380d0338eeea96a8,15,58),(0x8076838cd1bac1e656e0,16,45),(0x4779d8062944297358a4,17,29),(0x1aae3539f58c48a36ce12,17,51),(0xdc384c276b011b20cb40,17,52),(0x1afb49473f6dcb2589e4,18,18),(0x4d878dda4caca817712a,18,50),(0x13c445968c2dd2b0c6aa2,22,45),(0x5751a81bdb93c78e1842,22,48),(0xcd9a21ab5bde70794c8c,24,34),(0x1199b876eec99863d7fa8,24,35),(0x4351e9b61dacfc07630e4,24,36),(0x27a9296b3e1ef8db7a7ce,24,47),(0x7888ba33c6a380e8bf5a,24,55),(0x15ddb8087a7e3ff94a098,25,35),(0x41525af8e2b75644c94c,25,46),(0x29f974fed75b6fdd5c2bc,26,35),(0x12a16ffa257df6385a4b6,26,46),(0x12ff7f3cb4d1d45509a3c,26,47),(0x293ae580a4e313961d9ec,26,51),(0x1fea2e788ee9bf7ba8264,26,52),(0x9383523b8fd843c20222,26,58),(0x3d60dcf62dff90b45c88,29,44),(0x87f2b85a63359a75edae,29,54),(0x619c1d81dfafe7582172,29,56),(0xf4ac20df50300b5e9a2a,29,58),(0x1766680a84d155403030,30,58),(0x4c6a8452607e115248fc4,32,34),(0x26239f92ebd5c87f53d4c,32,36),(0x6e963c18ed02a81079d4,32,46),(0x1750c334c1c8da0ca837e,32,48),(0x6a234024503d050e78f4,32,51),(0x1d9b52c562ba01e4909d8,33,34),(0xc12248f110dc9f45556a,33,44),(0x1e251e0b4f90f78a048de,33,46),(0xa34bb0c46299a64ca57a,33,47),(0x19b56410e02081e1f15c,33,52),(0x3898786d4bfcd227d842,33,58),(0x2e64c7dc5488a9ac237de,34,54),(0x1996bac21eb7ddc592ae,35,38),(0x6084449ead8817953e5c,35,40),(0x9bd91153f852c7012bc,38,46),(0x3322fb01b038c568c550,38,58),(0x14eaddc03af71342d447,39,50),(0x11c343dba601b30b6561,39,58),(0x9c44036967151534f9,40,40),(0x8fe1ff2f1c336094d9e,40,45),(0x73400a67c555fd2d0dd,40,46),(0xbbea46a75e3f2f27d9c,40,56),(0xc7f994bb4c44b23c87f,41,54),(0xa1557be486b232490b8,42,45),(0x10bf84e7e79985030c19d,43,50),(0x18645d60c3a9a968e0498,43,51),(0x354172697ac6c76e88a3a,44,47),(0x22e33cc2469b8045042f7,44,54),(0x3ae9d7cf9fa91c11097b7,44,55),(0xd1a3a30b93f9201cf021,45,47),(0xed6718ec0aa5fab72cf3,46,56),(0x60a7c7a6b757dcdfc05c,47,56),(0x563f3d8e12290c45109bc,48,54),(0xead3fbb0073a8eaced39,50,50),(0x34400db54fa39be7303ec,53,53),(0x1281c4e0f67acc26c1aaf,55,55),(0x24448bfc0a7b7e2d78646,57,57)]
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
theorem conclusion : AffineWireTree.Solves t13490 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13490

namespace W113Vega13.C00.N13491
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13491
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13491.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x26037,0x1001020111001,[.raw 2 0x1f7f57d 14 0x13702013501320130012e012c0a]⟩,⟨2,0x58522,0x1001010200110,[.raw 2 0x1f77fd7 19 0x135020537052e052d1e2414230221081c190f]⟩,⟨2,76419,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x20850,0x1000120111100,[.raw 2 0x1fdf55f 14 0x13701350130012e012c0a013202]⟩,⟨2,52516,0x110121000110,[.raw 2 0x35ddfd7 14 0x13501320130012e012c0a013702]⟩,⟨2,40337,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,46201,0x111021000011,[.raw 2 0x357dff5 14 0x13202013701350130012e012c0a]⟩,⟨2,51012,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,82848,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13602012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13491.length) := [(18906,0,0),(39671,0,1),(39464,0,2),(38284,0,3),(38565,0,4),(38823,0,5),(39674,0,6),(39018,0,7),(38112,0,8),(38018,0,9),(38950,0,10),(39125,0,11),(38920,0,12),(19523,1,1),(38713,1,2),(39381,1,3),(39988,1,4),(38438,1,5),(38411,1,6),(38603,1,7),(38961,1,8),(38891,1,9),(38115,1,10),(38280,1,11),(39005,1,12),(19300,2,2),(39218,2,3),(39441,2,4),(38677,2,5),(38516,2,6),(38684,2,7),(39073,2,8),(39091,2,9),(38488,2,10),(38509,2,11),(38898,2,12),(19214,3,3),(38805,3,4),(38765,3,5),(39406,3,6),(38952,3,7),(38310,3,8),(38294,3,9),(38924,3,10),(38981,3,11),(38880,3,12),(0x38c3c6,3,34),(0x1ca4aa,3,36),(0x2e716e,3,46),(0x7d8d8,3,51),(0x95398e,3,53),(0x294c6f,3,55),(18898,4,4),(38128,4,5),(39453,4,6),(38427,4,7),(39081,4,8),(39225,4,9),(37741,4,10),(40470,4,11),(39411,4,12),(19516,5,5),(38799,5,6),(38859,5,7),(39147,5,8),(39213,5,9),(39167,5,10),(39232,5,11),(38723,5,12),(19063,6,6),(38694,6,7),(39296,6,8),(39304,6,9),(38496,6,10),(38379,6,11),(38838,6,12),(19381,7,7),(39215,7,8),(39267,7,9),(38832,7,10),(39173,7,11),(38852,7,12),(19032,8,8),(37996,8,9),(39509,8,10),(38363,8,11),(38656,8,12),(18874,9,9),(39705,9,10),(38151,9,11),(38540,9,12),(19591,10,10),(39391,10,11),(38734,10,12),(18555,11,11),(38465,11,12),(0x3f75e,11,43),(53003,11,46),(19420,12,12),(59695,14,36),(84558,16,46),(0xec771,17,36),(21646,18,43),(0x41fbb,18,46),(0x2d62e,18,50),(0x2b1d4,18,53),(15608,22,46),(0x1d788,24,34),(0x144d3c,24,35),(0x1b64a9,24,36),(0x38c40,24,47),(27898,24,48),(0x21722,24,51),(0x3eecb,25,53),(0x4d4a0,25,54),(0x8ad63,26,46),(5310,26,53),(0x6330c,28,46),(0x4575f,29,47),(54468,29,52),(0x148558,29,53),(0x3d46b,29,55),(51293,31,53),(0x4b436,32,35),(0xbd93d,32,36),(0x4ba51,32,55),(10264,33,34),(0x43ae7,33,46),(1292,33,52),(0x1c520,33,53),(0x24c939,34,44),(0x22f04,34,46),(10018,35,38),(0x9d664,35,44),(0x15c920,35,45),(0x98acc,35,46),(0x107c59,35,54),(0x19d66d,35,55),(20285,36,39),(0x385e8,36,48),(0x32ea70,36,54),(4872,39,50),(11135,40,43),(0x9ed88,43,44),(0x70896,43,50),(0x60444,44,47),(1799,44,48),(67219,44,50),(95614,44,52),(0x1093c9,45,47),(0xd7cb7,45,52),(9189,46,46),(0x75c24,46,51),(45611,46,55),(0x42eb8,47,50),(0xb3f89,47,51),(49192,47,54),(0x13a9e8,47,55),(0x679fc,48,48),(0x2c462,48,51),(0x6e4c0,50,50),(0xadbe5,51,53),(0x8065c,51,54),(0xb56c8,51,55),(0x112687,52,53),(0xeffe4,52,54),(0x27e7b6,53,53),(0xfc237,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(16521,![1,4,1,1,3,-3,1,-1,-1,-1,-4,0,1]),(682,![11,37,14,10,33,-26,6,-11,-8,-11,-40,0,14]),(11,![7,5,1,7,-36,-10,-1,-11,23,30,-20,40,10]),(33671,![4,-1,0,-4,0,0,-1,-1,-2,-1,1,2,3]),(1306,![40,-27,-21,25,27,0,-33,-7,23,23,-9,-22,-3])]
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
theorem conclusion : AffineWireTree.Solves t13491 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13491

namespace W113Vega13.C00.N13496
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13496
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13496.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x4524436b832980363a00,0x110012000111,[.raw 2 0x35f7fd5 14 0x12d02013a01360135012f012b0a]⟩,⟨2,0x29058fc661db9a8c82804,0x110201000110,[.raw 2 0x35fdfd7 31 0x13802193619340a3314320f311930412f142d02281424061d0a191c18691b]⟩,⟨2,0x1e33ece3296b439176b68,0x110101000120,[.raw 2 0x35ddfdf 27 0x138020a3605340a33053205300a2f041a02190216020d0a031917]⟩,⟨2,0x2c82f13f9e356a7cb75f0,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13a0135012f06013202]⟩,⟨2,0x12b8b670c9dce09c385a4,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d02013a0135012f06]⟩,⟨2,0x1b5364001e7dfafba17e2,0x1011010200111,[.raw 2 0x1d77fd5 8 0x131020a04013602]⟩,⟨2,0xa33afeaa6607377135b0,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xce966fa29f1d303e39ea,0x1001010200110,[.raw 2 0x1f77fd7 27 0x13502053905360530052e052d012832243c230821021d0c1c3c17]⟩,⟨2,0x7a184a24e29ce52ffbaa,0x1001010100120,[.raw 2 0x1f777df 21 0x135020a3605340530052e0221041d021902160f11]⟩,⟨2,0xac87f96e77d01631304e,0x1001100111200,[.raw 2 0x1f5f57f 10 0x13a0135012f06012d02]⟩,⟨2,0x1c9f3bb092468ea33f422,0x1001210111001,[.raw 2 0x1f7757d 31 0x193619340a3314320f311930412f142d02281424061d0a191c18691b013802]⟩,⟨2,0xc2930895442830a781a4,0x1001010200111,[.raw 2 0x1f77fd5 23 0x131020f360533053205300a2e0a2b14220820021c1e13]⟩,⟨2,0x14fb928bc85315744244e,0x110101011021,[.raw 2 0x35ddd7d 21 0xa3605340530052e0221041d021902160f11013502]⟩,⟨2,0xe1d885fec12b9b3e8b92,0x112101011001,[.raw 2 0x35ddd7d 10 0x13a0132012f06013502]⟩,⟨2,0x1aefe41866b94e27c25ee,0x1001010100210,[.raw 2 0x1f777f7 10 0x13502013a012f012d06]⟩,⟨2,0x290b111e68df6bd02b0ce,0x120100111100,[.raw 2 0x37df55f 8 0x13a022204012b02]⟩,⟨2,0x72bfe6893a703c9ba850,0x1001010111021,[.raw 2 0x1f7757d 27 0xa3605340a33053205300a2f041a02190216020d0a031917013802]⟩,⟨2,0x150e03f93c1cf2921f982,0x112011000011,[.raw 2 0x35f5ff5 10 0x13202013a0135012f06]⟩,⟨2,0xfedcc030cafad4e7a8,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x70400129fabf6b765508,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b02013a022204]⟩,⟨2,0x11ea167bfb3f8f2ae8b6,0x110100211100,[.raw 2 0x35dfd5f 12 0x13a02220401360131012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13496.length) := [(0x3f55982ab6bd42ba1bd46,10,48),(0x5a8dbfff988e9339fe5ba,13,47),(0x800eee05338e1a7a0cc46,13,50),(0x3c89e3ccbe75caec18ddc,13,52),(0x3ba319e009b2d47a87102,13,54),(0x453fc9cd54afe9db0298c,14,52),(0x15d41524f5105a00b0dc8,15,48),(0x1266819ac6aebb67915aa,15,57),(0xc0c40c9d552c0584f0f34,16,58),(0x4da17fc3a3f783e1e1248,17,46),(0x555043a9ff632ae6dec04,17,51),(0x32cfbea26b9ebb2fc4b3c,17,54),(0x20d99afb341010b9f86a8,17,57),(0x9cf4168b222a4f023608,18,46),(0x1cedfb9a0dd9037c66f38,18,51),(0xcff7e98a0112e140e634,21,34),(0x42207cb2800097bd8392,21,48),(0x9bf63269a75056716278,24,24),(0x94c198e53ef70801e47fa,24,47),(0x34c6cb4080210a3d216e8,24,54),(0x1107e50dc4145de44e63dc,26,34),(0x38ff715a9e599dcb615de,26,46),(0x3d0cd5c3d495fc1aec612,26,47),(0x5e952773c2b2f572ed884,26,51),(0x9c51bfaeb99b8f2ea38e4,26,52),(0x32b184c5e7dd7e5e2bdd8,27,34),(0x7b1484461addc98c2a78,27,57),(0x1c4ad1571a56e14bb42e4,28,51),(0x2fe71bb217739b075d3ce,28,57),(0x1221473cb6f24605e5870,29,29),(0x15119314bff6df2b09ae4,29,48),(0x243b724e19cad05dfdbba,29,50),(0x6d825ed951825ec7881e,29,51),(0x226732cf3a069cf34563a,29,52),(0x486f5fdbe92ecdefeb50,29,54),(0xc50f53b3c9dc92cbcc354,31,34),(0x39b7e0a37b50c1e5a9e0,31,53),(0x44720d4d6d2b3e60cd9a4,31,57),(0xe02f40808c2ac88485a64,32,34),(0x6caefca5c0db73ede043c,32,36),(0xbc87eb5060287e3690e8,32,48),(0x27198416f90234365933a,32,53),(0x8b102d15b69645aca1b90,33,46),(0x12bf195f34ddff259ba5e,34,38),(0x14365befae1f76a1a52c,34,42),(0x3bef53d3a515557727b4,35,39),(0x5ac39339748c2334d8ec,35,40),(0x89bc50338f3c76721e3f6,36,55),(0xd2dc0eb83738b2a1b8116,36,58),(0x2d1b0f54dbf89cf4f9d,38,47),(0xb83074ff5dfbf6ba77ed,38,48),(0xc55bf2f4dbad57e17d7,38,54),(0x247696d72962c449b731,38,57),(0x1d3e28becae32a5c71cb,39,46),(0xdd15875377157222f87c,39,53),(0xece5c87fbf633cd020f,40,40),(0x26cd45e5e6527b861072,40,43),(0x8a175a338dd3017a96e,40,57),(0x76c619deaf8500565328,42,45),(0x1e3e3fcfa45f217297ca4,43,43),(0x14407610a5b631f50f9255,44,47),(0x2912001443515f0f498a7,44,57),(0xd7f787f6b6cbfd69ae690,46,50),(0x1047d2eb09a0c4466e904a,46,55),(0x9f9a4c2c60f99d25fc06a,48,48),(0x26b73c1f59b12ecb3e704,50,51),(0x64fd093147e5533787c68,51,54),(0xbf11a1e34e161dc76b59a,52,57),(0x114d6621d49d8a594762b,54,55),(0x36954aa1fcc1b2090b24a3,54,58),(0x75f2c7e24ca423f3b0912,56,56)]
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
theorem conclusion : AffineWireTree.Solves t13496 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13496

namespace W113Vega13.C00.N13497
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13497
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13497.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x242a27423e9bc0e,0x110101000120,[.raw 2 0x35ddfdf 29 0x13802323a28361933143219302d2e01280a230a1d2e1a061614037819]⟩,⟨2,0x242555c5bdc389b4,0x1001010100120,[.raw 2 0x1f777df 21 0x135020a3605340530052e0221041d021902160f11]⟩,⟨2,0x49ed757beeab4a,0x1001010200110,[.raw 2 0x1f77fd7 29 0x13502193a053905360530052e052d01280a2308210a20021d021c2319]⟩,⟨2,0xd2d04da0c0b4ea2,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x259c1c8c27738aa,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13702013602]⟩,⟨2,0xb8bcd7fc7e09acc,0x1011012000111,[.raw 2 0x1d77fd5 10 0x137012c012b06013602]⟩,⟨2,0x209715b8e3f74d2,0x110201000111,[.raw 2 0x35fdfd5 25 0x138012f012d060a3a05360533053205300a2e021c08181411]⟩,⟨2,0x3e970ac5da5e820,0x1001010111021,[.raw 2 0x1f7757d 29 0x323a28361933143219302d2e01280a230a1d2e1a061614037819013802]⟩,⟨2,0x156314ee6ede188c,0x1001210111000,[.raw 2 0x1f7757f 25 0xa3a05360533053205300a2e021c081814110138012f012d06]⟩,⟨2,0x1e047853fc2f4860,0x110021000111,[.raw 2 0x35fdfd5 21 0x12d020a3a05360533053205300a2e021c08181411]⟩,⟨2,0xcca52bac598435a,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x2bc476ea79b59f6,0x110101011021,[.raw 2 0x35ddd7d 21 0xa3605340530052e0221041d021902160f11013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13497.length) := [(0x148986230f56d208,10,24),(0xcf55340afd669ae8,10,45),(0x59833fecff2535ba,10,48),(0x1eb3f2ea7da2900e,13,46),(0x3c3e04c07ecd71f8,13,50),(0x128c6b476d54e052,14,46),(0x1cd465873ae1bc6c,14,51),(0x188d707b97295be8,14,52),(0x527c00744004e254,14,58),(0x3c3ca026e15f0408,15,35),(0xeb35a5bd289d79a,15,53),(0xba0f013ddf0bcd8,17,51),(0x24d4d67d96c0d120,17,52),(0x8f200f9c6dda318,21,34),(0x77f7522d4940c30,21,51),(0x4e8df0e7eccb3a6c,22,34),(0xc3458aef3ab3570,24,24),(0x116d378328d009ac4,24,34),(0x96d8e033aba31e,24,40),(0x7a756932bdcd4ac6,24,46),(0x36fe453cc6f35f34,24,48),(0x2805744a5ae1e042,24,50),(0x19cf3e656892409c,24,51),(0x4e15aaa55c9274b6,24,55),(0x2607dfb8ba838846,24,58),(0xd3eb7fc32e9805e,25,51),(0xb47c92ef1e8a382,26,46),(0x4c3bb1a9ddd6d1a,26,52),(0x13da384da6b5ef68,29,29),(0x1a2c3998658ee298,29,46),(0x570f34ee8a86ca4,29,48),(0x1a7051e11fca0828,29,51),(0x151beeaf967b034e,29,52),(0x55a8be4870399886,29,54),(0x29b6d582ab4f7480,29,57),(0xc45f532fcf019d4,31,34),(0x2ef81d837ae669f4,32,34),(0x883d4cc09fe6de4,32,46),(0xac8f562bd57e570,33,46),(0x4fec9edd9e93d530,33,52),(0x1470c3cb076414a80,34,45),(0x33e7979b59556200,34,53),(0x2caaae91f315ccea,34,57),(0x20c7fdb68fda0652,34,58),(0x2ca87c6c4df39624,35,35),(0x75b775669f9ecad4,35,44),(0xd3da25a7d69fb800,35,54),(0x436c80bb15bcdd82,36,55),(0xc82089e0595e0,40,40),(0x3d684a79b58254a,40,43),(0x71eb6bbada68908,40,58),(0x3860a65777614a32,43,48),(0x4c62defd4cdba051,43,51),(0xc7e94e0e04167841,44,53),(0x64a092cfa24229b7,45,46),(0x83cf975f49e1a3,45,53),(0xd86563f5625d581e,45,55),(0x7773aabc4af871c1,45,56),(0x4e0900b7c890f0ab,45,58),(0x81b02b7eabc78927,46,55),(0x44d1a1167123678b,46,57),(0xf6602bf997da6d8,47,47),(0xbad55ff47bbe6030,47,51),(0x7cbe95912b6d7ad,48,48),(0x1b8f7a8944d0893,48,57),(0x3bbef8bccfcc63f,50,58),(0x83b8521fa2703c71,51,53),(0xd6f87e5afdd57964,51,55),(0x11a434b8b2e859e5,51,57),(0xb2e813838950bde,52,52),(0x2714d0374fb0401d,52,55),(0x8137afd8d7e8a12,52,57),(0x1079b7c589c3bcee,53,54),(0x6cee2fa709aabcbc,54,55),(0x210747dc9a7981eb,54,57),(0xeb2211f6b058e1a9,55,58),(0x19141aabae08061e,56,56),(0x4fc36f41302064f,56,57),(0xa55fd4919374c3a,57,57),(0x1de7a04d6731fab5,58,58)]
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
theorem conclusion : AffineWireTree.Solves t13497 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13497

namespace W113Vega13.C00.N13498
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13498
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13498.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,63630,0x110201000111,[.raw 2 0x35fdfd5 35 0x13802000469394b362d35193469334b3001822f322e0428322454180c17021002d41b]⟩,⟨2,3729,0x110201000110,[.raw 2 0x35fdfd7 31 0x13802193619340a3314320f3119302d2f02281424061d0a191c182800691b]⟩,⟨2,0x2529c,0x110101000120,[.raw 2 0x35ddfdf 25 0x1380205390a360534053305300a2f041a02190216020d1415]⟩,⟨2,28361,0x1011012000111,[.raw 2 0x1d77fd5 10 0x137012c012b06013602]⟩,⟨2,0x18f5a,0x1001010200110,[.raw 2 0x1f77fd7 27 0x1350205360530052e012832243c2308210220021d0a1c14003c17]⟩,⟨2,0x1b346,0x1001010100120,[.raw 2 0x1f777df 21 0x135020a3605340530052e0221041d021902160f11]⟩,⟨2,0x251c9,0x110021000111,[.raw 2 0x35fdfd5 33 0x12d0269394b362d35193469334b3001822f322e0428322454180c17021002d41b]⟩,⟨2,0x1ea94,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201370136012c06]⟩,⟨2,0x23441,0x1001210111000,[.raw 2 0x1f7757f 35 0x69394b362d35193469334b3001822f322e0428322454180c17021002d41b0138020004]⟩,⟨2,0x1974a,0x100102111100,[.raw 2 0x37df55f 10 0x1370136012c06012b02]⟩,⟨2,12084,0x1200100111101,[.raw 2 0x1fdf55d 10 0x134012f012c06013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13498.length) := [(6253,0,0),(13360,0,1),(13171,0,2),(13450,0,3),(14215,0,4),(13048,0,5),(13589,0,6),(13920,0,7),(13985,0,8),(14628,0,9),(12065,0,10),(13316,0,11),(14398,0,12),(0xe5dc5,0,57),(6532,1,1),(13357,1,2),(13198,1,3),(13057,1,4),(13218,1,5),(13701,1,6),(14428,1,7),(14187,1,8),(13516,1,9),(14003,1,10),(12882,1,11),(13990,1,12),(6433,2,2),(13617,2,3),(13542,2,4),(12591,2,5),(14161,2,6),(14961,2,7),(13075,2,8),(14123,2,9),(13758,2,10),(12991,2,11),(14237,2,12),(0x31239d,2,34),(0x52db9,2,52),(6622,3,3),(13223,3,4),(13769,3,5),(13447,3,6),(13702,3,7),(14225,3,8),(13289,3,9),(13877,3,10),(13092,3,11),(13622,3,12),(6494,4,4),(14630,4,5),(13382,4,6),(13389,4,7),(13754,4,8),(12802,4,9),(14574,4,10),(13307,4,11),(13135,4,12),(0x3e14e,4,34),(0xb09cd,4,46),(0x216ee,4,57),(7063,5,5),(13922,5,6),(13881,5,7),(12462,5,8),(14397,5,9),(12797,5,10),(13210,5,11),(13831,5,12),(6578,6,6),(12845,6,7),(14197,6,8),(13021,6,9),(13654,6,10),(13565,6,11),(13159,6,12),(0x5fac6,6,52),(5904,7,7),(14152,7,8),(12534,7,9),(13649,7,10),(14294,7,11),(12548,7,12),(5953,8,8),(14002,8,9),(13800,8,10),(14239,8,11),(13594,8,12),(6406,9,9),(14009,9,10),(14416,9,11),(12954,9,12),(6271,10,10),(12769,10,11),(13825,10,12),(0xabf74,10,57),(6761,11,11),(14480,11,12),(6479,12,12),(0x19097,13,43),(0xa488f,13,47),(93944,13,57),(35647,14,36),(35472,14,47),(0x9ab64,14,51),(0x9abe2,14,52),(0x40585,14,54),(18977,24,24),(0x2239f5,24,34),(0x26c3b,24,35),(0x7e767,24,46),(0x1f242,24,48),(0x19d8d,24,53),(0x47608,24,57),(0xdc69b,26,34),(89770,26,46),(0x1c1f8,29,35),(0x5faf8,29,45),(0x3b1d9,29,46),(0x43840,29,54),(0x3ba51,29,56),(88368,29,57),(0x26de7,32,34),(0x19710,32,48),(0x3df38,32,52),(0x749db,33,34),(39015,33,46),(58052,33,52),(0x9e203,34,43),(0x94b6b,34,44),(0xde2c8,34,45),(0xc2343,34,46),(0x18c10c,34,57),(0x20bc7d,35,36),(9807,35,40),(0x132aad,35,44),(0xb4887,35,51),(0xdc28f,35,52),(0x2141af,35,54),(0x19030b,36,55),(17578,40,43),(20507,40,47),(0x3ed9e,43,51),(0x692eb,43,52),(0x13ca53,43,57),(0x4e75a,44,46),(0x54ef9,44,47),(0x41280,44,48),(0x101c89,44,56),(0xe2727,44,57),(0x689a4,45,46),(0x3e0c7,45,47),(65726,45,48),(0x9a380,45,52),(0x88e37,45,57),(0x491a4,46,48),(0x3643d,46,52),(0x9c42c,46,54),(93643,48,56),(0x51b10,51,53),(0x13d2dc,51,55),(0x99c8b,52,55),(0x70f5d,52,56),(0xa66e2,54,55),(0x5e646,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(670,![14,-40,-16,-27,-36,17,0,32,32,-9,32,-24,15]),(263,![22,-9,-8,-10,-16,-4,-7,-3,8,22,-26,40,16]),(66287,![2,2,-2,-4,2,-1,2,-2,0,-1,0,-2,2]),(1165,![29,10,29,-3,-20,25,-18,-40,13,-35,23,21,-29]),(1217,![26,4,-15,9,-7,-6,14,15,-40,-1,26,13,-5]),(1995,![2,-15,-15,-3,15,40,-2,-9,-15,6,-9,-3,-4])]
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
theorem conclusion : AffineWireTree.Solves t13498 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13498

namespace W113Vega13.C00.N13499
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13499
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13499.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x3ac050ec0ba68,0x1001020111001,[.raw 2 0x1f7f57d 14 0x13802013501320130012e012c0a]⟩,⟨2,0xd7173076cb60,0x1001010100120,[.raw 2 0x1f777df 21 0x135020a3605340530052e0221041d021902160f11]⟩,⟨2,0x1ed30b9eff7a0,0x100102111100,[.raw 2 0x37df55f 10 0x1370136012c06012b02]⟩,⟨2,0x26a1f0dd30440,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201370136012c06]⟩,⟨2,0x1b68dac1ed4a0,0x110101011021,[.raw 2 0x35ddd7d 21 0xa3605340530052e0221041d021902160f11013502]⟩,⟨2,0x25ba4294513b0,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13702013602]⟩,⟨2,0x4b44642b854c0,0x1000120111100,[.raw 2 0x1fdf55f 14 0x13801350130012e012c0a013202]⟩,⟨2,0x149701fa07f2c,0x111021000011,[.raw 2 0x357dff5 14 0x13202013801350130012e012c0a]⟩,⟨2,0x2429a3f314d54,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x2f01f6e74f640,0x2001010100110,[.raw 2 0x3f777d7 10 0x13502012f012e012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13499.length) := [(0x5c8ce0862a655c,4,47),(0xcc40fb7af6828,10,56),(0x5a72d624f720c,13,43),(0x91f6c3046820,14,14),(0x1cb8c8a0bed14,14,52),(0x3d9993ee80e90,15,35),(0x5696f68c83110,15,46),(0xe8574d2275bc,17,52),(0x33ff9c495a3e8,17,53),(0x12f5befda7638,21,36),(0x482ca1c30e40,21,44),(0x38af2aa942d40,22,34),(0x1d43812d3d720,23,34),(0x39976e8f43818,24,34),(0x111029b0cdb1d0,24,35),(0x16752e8231e4a8,24,36),(0x9730bbe1c098,24,46),(0xcddfe237739fc,24,47),(0x8fd8c4cbfaf48,24,48),(0x6e6534c677028,24,53),(0x112f850c1bcc3c,24,54),(0x13dc46eed20d0,25,44),(0x37acce977a784,25,46),(0x98b4104db6a3a,26,46),(0x1e4709edc572c,26,47),(0x86411fdaf3568,26,51),(0x6e3c8a0cb1a80,26,52),(0xd68e30912d24,27,53),(0x13b461e7b2cf8,28,53),(0xc708a7830c788,29,36),(0xd6ea7dd255fc,29,43),(0x1f8cf5a301514,29,47),(0x22c5c836f4484,29,48),(0x2a3a5f24c7208,29,52),(0x23fe85b00546c,29,53),(0xa8c2e1c83ef10,29,54),(0x47e43a826bde4,29,56),(0x25f55f9f76218,30,53),(0x9ea4c42f521e8,32,34),(0xbd627764c9a30,32,35),(0x9491a19cabcc0,32,36),(0x74bd67704b4b0,32,46),(0x11975681cab50e,32,48),(0x61c0bfe6760d4,32,53),(0xd8b64dff89bd4,32,54),(0x1cc1b100f7f28,33,33),(0x1ac000d38d488,33,44),(0x772c2a3c134c0,33,46),(0x3f6a6b1606c90,33,47),(0x5ce5ca1c61f98,33,53),(0x1783dec13cf9fc,34,43),(0xe32e0fe3efc68,34,48),(0x2286b2b13ac9f8,34,54),(0x255fac992d8cbc,35,44),(0xb576558753b98,35,56),(0x74390d08dcf60,36,44),(0x16e64bc73ee918,36,48),(0x392dcda871f2c8,36,55),(0x7943f80db744,39,53),(0x1fa646bcb0cc,39,54),(0x11a4643286d7,40,46),(0x56d000a1fae10,43,43),(0x7e19dd19f2240,43,56),(0x587106f144734,44,44),(0x102a80bf49e92a,44,47),(0x3d6d708d4ff58,44,49),(0x4da2bca49230a,46,48),(0x38ef9569f600a,46,51),(0x2dce5aa3ba337c,46,54),(0x19aebb0533acb,46,56),(0x40bce235382ec,47,47),(0x4641186874501,47,48),(0x9c111b1137198,47,51),(0x5326f2d7ce51f,48,48),(0x661bccf715eaf,48,51),(0x377743c8053a1,48,54),(0x752a6f926312c,51,55),(0x8fc87504d7bc8,51,56),(0x89e356e079bd6,52,52),(0x34a49cf033e08,52,55),(0x59857ba165558,52,56),(0xbfa9bd5c8e322,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t13499 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13499

namespace W113Vega13.C00.N13501
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13501
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13501.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x5fa4da2107de9e82c,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013602]⟩,⟨2,0x892740fe308da426,0x1011010200111,[.raw 2 0x1d77fd5 8 0x131020a04013602]⟩,⟨2,0x28f4a09ba8aa7ceb8,0x100102111100,[.raw 2 0x37df55f 8 0x136020204012b02]⟩,⟨2,0x8b7c303b99953d32e,0x1001010100120,[.raw 2 0x1f777df 21 0x135020a3605340530052e0221041d021902160f11]⟩,⟨2,0x5ad4ff73529e28458,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020136020204]⟩,⟨2,0x70250141728d849be,0x110101011021,[.raw 2 0x35ddd7d 21 0xa3605340530052e0221041d021902160f11013502]⟩,⟨2,0xb8020bcb0825e48ca,0x1001020111100,[.raw 2 0x1f7f55f 8 0x138020132022404]⟩,⟨2,0x362450ff264a22eb0,0x100120111100,[.raw 2 0x37df55f 12 0x13801370130020b08012b02]⟩,⟨2,0x11377835bee346ae2,0x110121011001,[.raw 2 0x35ddd7d 18 0x138013701320130012f012e012d0e013502]⟩,⟨2,0x30931ed4245d61d30,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138022404013202]⟩,⟨2,0x426757187efcc2378,0x110021000111,[.raw 2 0x35fdfd5 18 0x12d0201380137013501320130012f012e0e]⟩,⟨2,0x10c55b5ffc47553ee,0x1001120111000,[.raw 2 0x1f5f57f 18 0x1380137013501320130012f012e0e012d02]⟩,⟨2,0x2ca898129fb777d6,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x31e8c6a64338e9206,0x111021000011,[.raw 2 0x357dff5 8 0x132020138022404]⟩,⟨2,0x2339bf25677e4488a,0x101101210001,[.raw 2 0x375ddfd 16 0x132012f012c0601350130012e022308]⟩,⟨2,0x48dcd66992c533f80,0x201101110000,[.raw 2 0x3f5d5ff 8 0x137020904013402]⟩,⟨2,0x1297f31b448ebe3ac,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b0222040136020204]⟩,⟨2,0xd3d57957396de844,0x1121110000,[.raw 2 0x3f5d5ff 14 0x13802370130012b02090a013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13501.length) := [(0x1f1b8a1a31f4a1bf8,13,46),(0x354fb4056cef64b0,13,47),(0x76833d645c2405d68,13,52),(0x44e41365f53865664,14,14),(0x248ba07b551b51aef0,14,43),(0x1195b8b7542d3daea8,14,52),(0x1fad32cf87a1c1cada,14,55),(0x10ba5ea3884f7b0b0c,15,47),(0x569fc794ad6261fbe,15,48),(0xbc92c043919f81fcc,15,52),(0x12ae606eba869e6b84,17,52),(0x69cb7a1cea15ebda4,17,53),(0x263e4d59ad2fc8f428,17,55),(0xb34fe4c0b485e0378,18,29),(0xd2064b80b3fb9c00,18,52),(0x137cef73e3ed6ea662,20,48),(0xe96eba9c0e400bf38,21,35),(0xb6b2f996d62ed580,21,43),(0x3b6ab1269751a5198,21,48),(0x17e472156e30faca22,21,53),(0x4edba82c894d5d5c0,22,32),(0x5516c5bde140bd98c,22,45),(0x1fb957256ab01306e4,22,55),(0xd1d2d1b2600da272e,22,56),(0x2a5742f6c7d456d86,23,48),(0x2b14bb9cd4e2d25f8,24,29),(0x1eed94f21c5ad99ac2,24,46),(0x1631eaab8a2066c32,24,47),(0x5aad4ff6a5ff3451e,24,53),(0x4605cc5aac68c4c00,25,29),(0x19f8081f0b9439e710,25,47),(0x8806271fc90558874,26,46),(0x15e90d831f9e500986,26,47),(0x2ce8f31b942469ac8,26,51),(0xa25ff3d52a59b2db4,26,52),(0x8bf063580f6633092,28,55),(0xdd93000fdd0869418,29,43),(0x84673595881c77b9a,29,50),(0xeab4ffe209a946c1e,29,51),(0x410aea60a252733b52,29,54),(0x221f878e11496520,31,46),(0xb34e007431214cae0,31,52),(0x1368bd2840d7bd348,32,35),(0x1b0e92e03d6dbe44ce,32,48),(0x401b875328186ae66,32,53),(0x215ce17da2dd72e9e6,32,55),(0x2b14bb9cd4e2d25f8,33,33),(0x1e100dbadf1070e7ee,33,46),(0x348b72faef8ee3f5c,33,47),(0xb0ba5170d3585b5aa,33,52),(0x3d85254c875b3ccb2,35,38),(0xad7f4b58c07123e0,35,40),(0x1017b324a80833836,38,43),(0x5e5d68289421f0a1,38,46),(0x25eba8e3ebb10c498,38,47),(0x157a2b1c2ce5e2caa,38,48),(0x5d47f9232405e5,38,53),(0x2f9417c0bde753d53,38,55),(0xd655ddfd8dce6eed,39,46),(0x18c14b08ac338c103,40,43),(0x7f735402182de5cc,40,47),(0xaefdd3156bda1ccb,40,50),(0x753c8a57cb198532,41,47),(0x22a032940c18655f2,41,48),(0x5ef6e6ec80b313b2,42,45),(0x7844b8068250657d,42,48),(0x23f039c7216facb2c,42,53),(0x1009b67fa659dffd6,42,55),(0xef473f3e4e5eda13b,43,43),(0x554ed2e32b377cd0,50,50),(0xf12da21047e2a19d1,51,51),(0x3d334c7eee2e5167ee,51,56),(0x6702a45ab797a1871,52,52),(0x3aacf47a84a9ea2994,54,56)]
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
theorem conclusion : AffineWireTree.Solves t13501 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13501

namespace W113Vega13.C00.N13502
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13502
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13502.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x19f0f0165e273c,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0x51ae8a6e2ca9e,0x1001010101120,[.raw 2 0x1f7775f 10 0x1350203040138020404]⟩,⟨2,0xe934620beeb0c,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0x6d5b3b79b6058,0x100102111100,[.raw 2 0x37df55f 8 0x136020204012b02]⟩,⟨2,0xd4d25708aace2,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020136020204]⟩,⟨2,0x4cd1bbf3cefea,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013602]⟩,⟨2,0x246092bd6a7a,0x1011010200111,[.raw 2 0x1d77fd5 8 0x131020a04013602]⟩,⟨2,0x455027d4f7710,0x100102111000,[.raw 2 0x37df57f 8 0x13602012b020204]⟩,⟨2,0xf6ab4125c43ca,0x110101010021,[.raw 2 0x35dddfd 10 0x1380204040135020304]⟩,⟨2,0x23b2354ff4916,0x110101000121,[.raw 2 0x35ddfdd 10 0x1380202040133020304]⟩,⟨2,0x91d9b755948e,0x201101110000,[.raw 2 0x3f5d5ff 8 0x137020904013402]⟩,⟨2,0x7c814be5c5fb0,0x1210010001111,[.raw 2 0x1df7f55 8 0x134020137020904]⟩,⟨2,0x24190c8e12a7a,0x100101210000,[.raw 2 0x37dddff 22 0x13702012a01290128012701261421141a461601af11]⟩,⟨2,0x1b2ef1da81fc2,0x200101110000,[.raw 2 0x3fdd5ff 8 0x137020134020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13502.length) := [(0x75ffad0640a0,10,40),(0x8700f6f784aa00,10,48),(0xbb08ee299b4c,13,13),(0x1bd7f28c5d04fe,13,43),(0xef47989c6f768,13,46),(0x4ac785faae0fd2,13,47),(0x1eca641093c42c,13,50),(0x6357dbbdc17d8,14,24),(0x14a798966e984,14,25),(0xa9dec60d98394,14,31),(0x17df4ed744c056,14,43),(0x85c275946bd8a,14,45),(0x1315db2505e4e2,14,46),(0x3d4585ca91b9a,14,48),(0xf9a6741f434e8,14,51),(0x1ada4972d1ddf4,14,52),(0x3b2d1eb8b9daea,14,53),(0x1567cdf16f5c3e,14,55),(0xee23559f08d8e,15,43),(0xa36619c01ad68,15,50),(0x2a5a4617752e2,17,46),(0x10692b7ca7c3b4,18,35),(0x173d3bc234ba14,22,35),(0x1b2cd5dade88fa,22,45),(0x3872451e8ff86e,22,48),(0x24dfe611f4320,22,53),(0x52331701bba0d8,22,55),(0x32d6d5a8f474a,24,38),(0x2501a34808364,24,39),(0x2583350a9cf86,24,40),(0x1b10afb77e44,24,46),(0x1598e820f86e0,24,50),(0xca73c0086f52,24,53),(0x3c84b73f1524a,24,55),(0x617d447f9036,24,56),(0x299f8c47020ac,25,29),(0x2e52afcafb40,26,26),(0x55ae51436de320,26,35),(0x3216537ce5c01e,26,46),(0x191106ad4b3aa6,26,47),(0x1b9f5e02f049dc,26,52),(0x16c3084c2bf786,26,53),(0x3aa5110dd6e2d4,28,35),(0x9c3898516cee4,29,29),(0x4e46b4f66cd550,29,55),(0x10bf7b9e3bf058,31,35),(0x13824426445f66,31,46),(0x69a79373050ce,31,52),(0x7afee00e350bc,32,32),(0xe82db0c3dbf8,32,48),(0x1b82092fe01502,32,54),(0xca2e6de1123a2,32,55),(0x480740f1df67be,32,56),(0x69e4574c6a698,33,46),(0x2258e0777556ac,33,52),(0x3751bcdbf1ee3a,33,55),(0x288103d2c4ac14,33,56),(0x8bb6b98b6569e,35,39),(0x139ff2476792a,35,40),(0x88f78230ad8d,38,46),(0x88d9b29568c4,38,50),(0x4402856167bf1,38,52),(0x47485fd2de78,42,46),(0xa59ab2b704bf0,43,43),(0x19a5606207d547,43,45),(0x10822f09f8ca03,43,48),(0x8d73578fd3d5,43,56),(0x2d2cf2f1a72fe5,48,56),(0x2a278f6c009f4a,50,50),(0x1d6c5c03a3c3,50,52),(0x1adbda356915f3,52,52)]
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
theorem conclusion : AffineWireTree.Solves t13502 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13502

namespace W113Vega13.C00.N13508
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13508
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13508.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x77e3ebd1c18000f6af6,0x1001010101120,[.raw 2 0x1f7775f 19 0x13602053a0537052e1e240a23081d0219190f]⟩,⟨2,0x822ed26ddf0c9e34b70,0x1011010000211,[.raw 2 0x1d77ff5 10 0x1380201360135012c06]⟩,⟨2,0x6ebaf889597ba9fc6dc,0x1001010121000,[.raw 2 0x1f7777f 19 0x1390237380537372c02290a242a21021d730f]⟩,⟨2,0x5a8a3ebbf0a13a591e2,0x1001020111000,[.raw 2 0x1f7f57f 19 0x139021938052d192c01290a24141f021b3c0f]⟩,⟨2,0x2c3b84ea1ae62b014ce,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201360135012c06]⟩,⟨2,0x269ca7b1ad1b5d95824,0x110020001111,[.raw 2 0x35fff55 32 0x13a0202c5394b3303db2c03db2b012a04274b25039024501d6e184617058a17]⟩,⟨2,0x466fcf3c3c784268ab4,0x100102111100,[.raw 2 0x37df55f 10 0x1360135012c06012b02]⟩,⟨2,0x1e29c30bbacc6a12bd8,0x1001010100112,[.raw 2 0x1f777d7 6 0x13102013502]⟩,⟨2,0x41c457c672a5afe99c4,0x1001101110002,[.raw 2 0x1f5d5ff 10 0x12f012c012b06013a02]⟩,⟨2,0x5e99c6392755f8aae74,0x110010001112,[.raw 2 0x35f7f57 10 0x13a02012f012c012b06]⟩,⟨2,0x52a577253d70773667a,0x110101012001,[.raw 2 0x35dddfd 6 0x13502013602]⟩,⟨2,0x1de224368ff9591e912,0x100120111100,[.raw 2 0x37df55f 27 0x193a1e391e2c14240a22041f041d021b0618021202102317012b02]⟩,⟨2,0x2a68fa2c0ac78102fc,0x110101011002,[.raw 2 0x35ddd7f 6 0x13502013102]⟩,⟨2,0x5fe1a5c52f960cb1e4,0x1000120111100,[.raw 2 0x1fdf55f 14 0x13901310130012e012c0a013202]⟩,⟨2,0x4530e1e0c8463de83c,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13508.length) := [(0x871090c601946bc1580,12,19),(0x18e26683b41e1a5f593e,16,54),(0xebf27f98c0d715ea2dc,17,51),(0x15175a024ba5f8582524,17,58),(0x70c2befeecf1d01f54,18,44),(0x14baada97fe3cae6fc90,18,46),(0x461c71c9cf4c67f1b34,19,19),(0x125cc08a0c02bfafe952,19,44),(0x4c0db7e9a4c66436c84,19,46),(0x28d065f75a6067228bc,19,51),(0x1cf399532dff18313502,19,56),(0x10eb1a1ee30053fe5b94,20,57),(0x1ef08050ef3ae5a34cac,21,36),(0x55973aec0ac218dd09c,22,34),(0xdd8b6bc34f704511b78,22,35),(0x12633ed87c59fa51fcc2,22,44),(0x697e972c5343550d59c,22,57),(0xed42b2559ff59aa033a,22,58),(0xc00905089cffc957d68,23,34),(0x9e194fba6f7c1800274,23,36),(0x17e3768f818fa91ca91a,23,57),(0x274eda5a6bc34b06cadc,24,35),(0x41293c6d8f0b00d63428,24,36),(0x1ecc427383fc8604de2,25,46),(0x12fdb1859b7545f75b32,25,57),(0x403bf0aa599d36963e,26,51),(0xdeeb4eff6f44d88ca46,26,57),(0xd0dc4a7afbba2e96bd4,27,34),(0x2d318ecad7df071eb10,28,34),(0x3f2d5de8d7b0fce5dd4,28,36),(0x57fcd28c0154528310,29,29),(0x4b06b725e1332327cc0,29,36),(0x4cbc5c93992a7c92a6,29,42),(0x9ed06a0e2b6e4111f86,29,44),(0x29d262530a18efb9636,29,49),(0x13127e6410c2b907096a,29,51),(0x119f25de05be63f5182,29,56),(0x2d7fed0bfa3dfa533f94,32,35),(0x32d0ae537f824f011980,32,36),(0x2a6304931c7255489c80,33,36),(0xbcb7947f17049494d76,33,44),(0x8784c839b1c352cbe64,33,46),(0x11972ba7c004709d278,33,57),(0x27e27394389854f3a840,34,48),(0x2e8a4d6de38a703d99c2,35,49),(0x9217a5aef442fea7f6,35,58),(0x59358b8f23325a6b22,36,38),(0x22fc9e0ada42903eb906,36,43),(0x88cf917d35979e52ab2,36,48),(0xdeb2e27253c544f50,39,39),(0x61e925b7a69b89bffa1,39,44),(0x288689a9cfa28bd3fa1,39,48),(0xe3f924261cbd438206,39,56),(0x2dbfceb9d4c020f265e,39,57),(0x59adf306f6ff8a5869,41,47),(0x2b20ef16df79ef8642b,42,43),(0x38b0d2b2a5f0c5441c9,42,47),(0xe44a6b6618f802d967,42,50),(0x1487ecc5e72d5c86f677,43,43),(0x2ec4f74872db0b0667b0,43,48),(0x3a7dee7ccafa45dce20d,43,50),(0x350dc95d2899e3a786ea,44,54),(0x7267925e735cd6abd12,46,46),(0x17fac5b5433b612a103,46,52),(0x1f6e9fb24374dc199f78,46,54),(0x2495dbcf5f9cadbcd851,46,58),(0x13691935e1f2b9d39a1,47,50),(0x2635da5181d840296d65,47,51),(0x1244e963faecf323d9dd,47,58),(0x10e7227c7466cf78bc07,50,56),(0x695f36fc5a49187ecef,51,54),(0x7b7babfa9cc982cad97,51,56),(0x15ef4223c75085cfcf17,52,54),(0x2ffbd6ec34cecdf0956e,52,58),(0x352cc6869692500c666f,54,56),(0x11397f988e7270d16f36,54,58),(0xbe0560f59b0316b2470,55,58)]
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
theorem conclusion : AffineWireTree.Solves t13508 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13508

namespace W113Vega13.C00.N13509
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13509
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13509.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x5a326ca80bc908a1c082,0x1001010102110,[.raw 2 0x1f777d7 6 0x13602013502]⟩,⟨2,0xe551f496d115e6bcae54,0x1001020111000,[.raw 2 0x1f7f57f 19 0x139021938052d192c01290a24141f021b3c0f]⟩,⟨2,0x861c68d2888486063452,0x2110010001111,[.raw 2 0x35f7f55 6 0x13402013a02]⟩,⟨2,0xd2f02fc1bd16b1569644,0x1001010121000,[.raw 2 0x1f7777f 19 0x1390237380537372c02290a242a21021d730f]⟩,⟨2,0x58c9b2a0a7ea7e2ad402,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13a0201360135012d06]⟩,⟨2,0xcd4216ef0f48392634de,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13a0136013506012d02]⟩,⟨2,0xf1c4718b375c8514a680,0x1001010100112,[.raw 2 0x1f777d7 6 0x13102013502]⟩,⟨2,0xcc7d2b186e91444a560,0x110101012001,[.raw 2 0x35dddfd 6 0x13502013602]⟩,⟨2,0x2577bc8d45a08432436e,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x19288ecb74ebc9ddf952,0x110121010001,[.raw 2 0x35dddfd 16 0x139013801350132012c02240c013602]⟩,⟨2,0x5c4c1a53a4ad57f6e708,0x110101011002,[.raw 2 0x35ddd7f 6 0x13502013102]⟩,⟨2,0x8e52a3ca0805b1e7d5d6,0x100101111200,[.raw 2 0x37dd57f 10 0x1360135012c06013802]⟩,⟨2,0x412e4455c8cc0ee514e,0x111021000011,[.raw 2 0x357dff5 14 0x13202013901310130012e012c0a]⟩,⟨2,0x539f6fed3195133396a8,0x1000120111100,[.raw 2 0x1fdf55f 14 0x13901310130012e012c0a013202]⟩,⟨2,0x1d00f4e61f3103a4e8e6,0x10010201111,[.raw 2 0x3df7f55 10 0x130022304013a020b04]⟩,⟨2,0x63153bf8ac63fb082fb2,0x110210001111,[.raw 2 0x35f7f55 8 0x130020b04013a02]⟩,⟨2,0x5b6cef58b53ee3f75112,0x1011010000211,[.raw 2 0x1d77ff5 10 0x1380201360135012c06]⟩,⟨2,0x823396d2555834ec09b6,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201360135012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13509.length) := [(0x7e67e65d26f27d37d83e,13,47),(0x1d27988167ad454eb4e54,14,34),(0xb6c94e34e9bc58ec3662,14,54),(0x9008fc5372185ee71838,15,34),(0xd658f91e9e8265887aca,15,54),(0x14aee7ee7d4bd75d23b8a,16,54),(0x11ee3daad5024e9977dec,17,35),(0x18679a2854d5497c22998,17,51),(0xa9977dbb10a4f1400364,18,34),(0x2170bd3049b13d20ee098,18,46),(0xa444db67d956350ce2d4,18,58),(0x6b709ed830820207c4a4,19,44),(0xebec4889d8e0224f8fa4,19,47),(0x117c426f9e314f4537c3c,19,56),(0x1335ed6dfa5dc1296395c,20,36),(0x208119f19237d8be5160e,20,57),(0x3a61e46e5125ac0420600,22,34),(0x718c19589cb14570ed6c,22,35),(0xd3a654361cf5b3bd27a,22,44),(0xe5b7c2da40cbaa3eacdc,23,36),(0x1a2690fd8bccfc94189ee,23,57),(0x6e84b53d6a199ef1ac518,24,35),(0x8aeb4913bf123f0b6524,24,36),(0x9bd47392e554a4faf33e,24,54),(0xa8ee5a683707be8a918c,25,47),(0xb18614cc233c179fd7d0,25,56),(0x7c8074bf13a31504644a,25,58),(0x873011f394c3a8939dfc,26,34),(0x21f3fb2fb6dc8cff735c2,26,51),(0x465847098cbf72384c2a8,28,34),(0x55219f6eaa90a726a0860,28,36),(0x2231b9e27593c7a84c5d6,29,44),(0xae7905a384cac5efa8d6,29,51),(0x1ecd18c8e7db21304c23e,29,52),(0x1532107f321879883a52,31,57),(0x849efb9b064e5901b5cc,33,34),(0x9164c1366f6126ceb1a4,33,36),(0x15a78ed50d995e25af87a,33,44),(0x3f2ef7baa269cbc3cc450,33,46),(0x15bfd7f3084e5a7403e1a,33,51),(0x26e13d071bedb5ce6d5ae,34,55),(0x360d644e610c6000d9b6,35,38),(0xbfb264df48b86c2989c,35,42),(0x2fabf08becabe99b61a10,35,56),(0x8fc172ff6433848ba2c4,36,38),(0xd055d474ee31db208e22a,36,48),(0xf30f81cdfa15ed342,39,39),(0x2eba9223706837991ac5,39,44),(0x235f6d255dfbb09dfd4f,39,48),(0x1b1c97b250d6db67bf3e,39,56),(0xcb4b63c4eb621d8f70,40,43),(0x3fa0c97e65435e24bd57,40,57),(0x3a44e2895c5c4df332d,41,57),(0x321a154dd92722c8731,42,50),(0x35fab5b24d668d1737b1,42,56),(0x21b0dbb126f34007774f,42,58),(0x1aaca8bab6aece57ee105,43,50),(0x1403a40d96f67ea8c7204,43,57),(0x55b8ff168a126ffbeefd,44,47),(0xb19c5a89eba38d5431d87,44,54),(0x3588393639ae2a37ed226,44,58),(0x52e1b1ac0cb16fb3b2633,46,54),(0x6936299afc1a51a38255e,46,57),(0x3981ee0ffe26330597e30,47,51),(0x1f97941909a478276b867,47,52),(0x33a6ec6b938da6f603868,48,48),(0x3136e65a8fb66b931b8c6,48,57),(0x120646a6fddf4e2821a62,49,49),(0x6d5959507e2c7de6ebb11,50,50),(0x45ea2cd971b3ed052188d,50,56),(0x4410e5ce0064ff865674,51,52),(0x53eec2ddd7a42fa8a1ebe,51,54),(0x4a116bf01aac26021b502,52,52),(0x7940d7cbb51d51af01bf4,54,56)]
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
theorem conclusion : AffineWireTree.Solves t13509 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13509

namespace W113Vega13.C00.N13512
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13512
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13512.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x20538,0x1010010001112,[.raw 2 0x1df7f57 10 0x13a020132012f012c06]⟩,⟨2,0x27af2,0x110010001112,[.raw 2 0x35f7f57 10 0x13b02012f012c012b06]⟩,⟨2,10698,0x111021000011,[.raw 2 0x357dff5 23 0x13202053b0a3a0533052e0a2c14240a23081802171913]⟩,⟨2,0x2d384,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,81752,0x110101012001,[.raw 2 0x35dddfd 6 0x13502013602]⟩,⟨2,0x34ed9,0x1000120111100,[.raw 2 0x1fdf55f 23 0x53b0a3a0533052e0a2c14240a23081802171913013202]⟩,⟨2,0x1ccac,0x1001010100112,[.raw 2 0x1f777d7 6 0x13102013502]⟩,⟨2,67642,0x110101010021,[.raw 2 0x35dddfd 19 0x53b0537052e1e240a23081d0219190f013602]⟩,⟨2,25010,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13512.length) := [(17110,0,0),(32512,0,1),(33020,0,2),(33857,0,3),(33472,0,4),(34448,0,5),(33935,0,6),(33522,0,7),(33830,0,8),(33212,0,9),(34224,0,10),(32938,0,11),(32480,0,12),(16080,1,1),(33098,1,2),(33907,1,3),(34382,1,4),(33564,1,5),(34245,1,6),(32182,1,7),(35322,1,8),(33758,1,9),(33448,1,10),(34820,1,11),(32288,1,12),(16785,2,2),(34405,2,3),(33964,2,4),(33089,2,5),(33557,2,6),(33308,2,7),(33641,2,8),(33534,2,9),(33888,2,10),(33708,2,11),(33390,2,12),(16999,3,3),(33035,3,4),(33263,3,5),(33280,3,6),(33497,3,7),(32399,3,8),(33381,3,9),(33569,3,10),(33937,3,11),(34419,3,12),(0x3762d4,3,34),(0x55c52,3,46),(0xbe730,3,59),(16433,4,4),(33784,4,5),(33381,4,6),(34148,4,7),(32962,4,8),(33664,4,9),(33472,4,10),(33148,4,11),(33694,4,12),(16743,5,5),(33351,5,6),(33741,5,7),(33394,5,8),(33339,5,9),(33386,5,10),(33172,5,11),(34163,5,12),(16579,6,6),(34231,6,7),(32890,6,8),(33474,6,9),(33513,6,10),(32835,6,11),(34165,6,12),(15826,7,7),(35034,7,8),(33557,7,9),(32846,7,10),(35594,7,11),(33170,7,12),(16301,8,8),(33676,8,9),(33255,8,10),(32247,8,11),(34458,8,12),(16843,9,9),(33341,9,10),(33647,9,11),(33665,9,12),(0x3b744,9,59),(16573,10,10),(34420,10,11),(34296,10,12),(15635,11,11),(33636,11,12),(15840,12,12),(0x7dd07,14,35),(4449,14,43),(0x3aee8,18,43),(17590,18,58),(23552,24,29),(0xc71a5,24,35),(0x150ef3,24,36),(0x32265,24,48),(0x73a37,24,54),(0x2bb54,25,34),(3532,25,43),(0x8d628,25,46),(87838,25,51),(0x35914,25,56),(0x10daea,29,36),(14236,29,37),(4704,29,40),(0xcf2d1,29,44),(18809,29,50),(0x230d2,29,59),(0x15eb79,32,36),(0x74794,32,59),(0xa4374,34,44),(0x9d889,34,51),(0x9a394,34,54),(0x4d569,35,37),(0x1d8f68,35,44),(0x1c3bd,35,46),(0xb2403,35,50),(0x813b8,35,51),(0x24a2c9,36,43),(0x4a0e37,36,44),(0x568a0,36,46),(0x180007,36,47),(0x48757,36,48),(0x1c96ac,36,51),(0x8db9c,36,53),(0x3da1c1,36,56),(0xa30c5,36,58),(0x63906,37,53),(24053,38,54),(18266,39,48),(10137,39,54),(18511,39,59),(9439,40,47),(11764,40,58),(0xa3671,43,49),(0xe0289,43,50),(0x87fc6,43,59),(0x30e96,44,47),(0x1166e6,44,51),(0x201224,44,54),(0x17f1e7,44,58),(0x50693,46,48),(0x11af0a,46,54),(0x1dbdf,46,58),(10030,46,59),(0x1fdd36,47,51),(0xfc184,47,59),(0x2a568,48,51),(0x6867c,49,50),(0xcab7a,49,51),(0x15ff9f,50,51),(0x44d6c,50,56),(1142,50,57),(0x86251,50,58),(0x6f1d5,51,54),(0x9e871,51,57),(0x1c6bf4,54,56),(0xe4ba6,54,58),(0x6c412,54,59),(0xa8cae,57,59),(0x21f2f1,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1023,![25,11,9,-19,-1,-10,-4,-22,-7,-3,-28,35,40]),(2010,![40,-13,-17,-13,-3,21,5,1,3,-11,3,-13,-5]),(2301,![7,-10,-28,17,40,-31,-12,3,9,-5,0,-17,23]),(165,![16,-18,19,40,-7,-2,-1,-10,-31,-13,20,6,6]),(2039,![9,40,8,-11,-16,-7,-18,40,-37,0,4,-38,24])]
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
theorem conclusion : AffineWireTree.Solves t13512 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13512

namespace W113Vega13.C00.N13513
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13513
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13513.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,47837,0x2010010001111,[.raw 2 0x3df7f55 8 0x13a02013b020b04]⟩,⟨2,0x24ba2,0x1010010001211,[.raw 2 0x1df7f75 8 0x13a02012c020904]⟩,⟨2,0x2014e,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d02013b020304]⟩,⟨2,0x26f46,0x1000102111100,[.raw 2 0x1fdf55f 12 0x13b013a012c020308013202]⟩,⟨2,0x2660d,0x1001010100112,[.raw 2 0x1f777d7 6 0x13102013502]⟩,⟨2,0x2096b,0x111012000011,[.raw 2 0x3577ff5 12 0x13202013b013a012c020308]⟩,⟨2,38565,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13b020304012d02]⟩,⟨2,73284,0x110101012001,[.raw 2 0x35dddfd 6 0x13502013602]⟩,⟨2,51282,0x110101010021,[.raw 2 0x35dddfd 10 0x1390135013306013602]⟩,⟨2,32926,0x1001010111020,[.raw 2 0x1f7757f 8 0x133020304013902]⟩,⟨2,4361,0x1000100111102,[.raw 2 0x1fdf55f 10 0x13a012f012c06013202]⟩,⟨2,19667,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13513.length) := [(1514,0,0),(2116,0,1),(1435,0,2),(223,0,3),(2062,0,4),(1597,0,5),(2711,0,6),(2210,0,7),(1349,0,8),(1480,0,9),(1874,0,10),(1940,0,11),(1925,0,12),(0x6457f,0,51),(787,1,1),(1459,1,2),(2223,1,3),(2186,1,4),(2065,1,5),(1425,1,6),(1610,1,7),(1905,1,8),(1724,1,9),(1978,1,10),(1774,1,11),(1993,1,12),(869,2,2),(2880,2,3),(1761,2,4),(2332,2,5),(1202,2,6),(1843,2,7),(2228,2,8),(2025,2,9),(1951,2,10),(1571,2,11),(1642,2,12),(1432,3,3),(1369,3,4),(1480,3,5),(1766,3,6),(1473,3,7),(2142,3,8),(2361,3,9),(1489,3,10),(2159,3,11),(2222,3,12),(0x20fe7a,3,46),(0x183ef3,3,59),(1329,4,4),(1095,4,5),(1905,4,6),(1362,4,7),(1550,4,8),(1545,4,9),(1590,4,10),(2630,4,11),(2787,4,12),(920,5,5),(2544,5,6),(2283,5,7),(1829,5,8),(2200,5,9),(1771,5,10),(1509,5,11),(1378,5,12),(789,6,6),(2153,6,7),(1873,6,8),(1568,6,9),(2265,6,10),(1607,6,11),(1286,6,12),(1273,7,7),(1851,7,8),(1938,7,9),(2162,7,10),(1252,7,11),(815,7,12),(1001,8,8),(2115,8,9),(1809,8,10),(1821,8,11),(1698,8,12),(1026,9,9),(1882,9,10),(1616,9,11),(1545,9,12),(999,10,10),(1742,10,11),(1515,10,12),(1116,11,11),(2703,11,12),(0x4a5ae,11,36),(0x6e831,11,57),(0x27e55,11,59),(1625,12,12),(0x9af88,12,44),(0x3dcd6,16,58),(0x93057,18,51),(0x131044,24,35),(0xc5f1b,24,36),(0x3fd1e,24,48),(0xc3a48,24,51),(0x32fdb,24,57),(0x1e2e6,24,58),(0x7d298,25,34),(28187,26,51),(0x18e62,27,58),(0x819c5,29,36),(42421,29,37),(627,29,40),(0x23525,29,46),(0x9832b,29,51),(0x2649e,31,51),(0x979ec,32,36),(0x1a169,33,58),(0x23d3b4,34,35),(0x1d989f,34,36),(0x276941,34,44),(37743,34,48),(0x628496,34,54),(0x6ac24,34,57),(0x3aa06,34,58),(0x3d715,34,59),(0xe8687,35,44),(0x27a0db,35,46),(73208,35,47),(0x1e5540,35,56),(21970,35,59),(0x13f021,36,44),(0x8f3cf,36,46),(0xa02b3,36,47),(0x3ecdc4,36,53),(0xae498,36,55),(0x44376b,36,56),(0x6ee53,37,48),(32925,39,44),(0x65c7e,44,44),(0x14d52e,44,46),(36483,44,51),(0x263702,44,54),(0x167a64,44,57),(0xdae80,44,58),(0x74e6f,44,59),(0x1d75db,45,51),(0x78b60,45,58),(0x11624a,46,47),(0xfd019,46,54),(0xff0e1,48,50),(0x371ad,48,56),(0x319dc,48,58),(0x18bb4,49,51),(0x22c09,50,50),(0x2830c,50,56),(0x1d83a,51,58),(0xa09ce,52,58),(0x28623,54,56),(0x302dcf,54,58),(0x28b06c,54,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(277,![40,-11,-18,-25,15,6,3,7,-12,-14,5,0,-3]),(214,![1,-23,-5,40,10,2,-3,-18,-13,-21,26,29,-1]),(1112,![6,4,40,-14,-20,5,3,3,-20,-3,3,23,-24]),(0x23261,![3,-1,-1,0,1,1,1,-3,-1,-1,-1,0,4]),(299,![28,-7,-9,5,6,9,7,-33,-8,-5,-13,1,40]),(598,![30,-25,-32,17,10,39,-40,11,5,-16,19,-3,-24]),(3264,![28,15,-26,-40,1,-13,22,8,-11,-9,18,3,-10]),(485,![6,-10,4,-3,-30,26,9,25,4,7,10,-24,-40]),(789,![40,-35,-19,17,18,18,-7,-18,-7,-9,7,-14,4]),(168,![37,17,-40,-32,-8,-30,27,2,-26,9,40,34,-19])]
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
theorem conclusion : AffineWireTree.Solves t13513 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13513

namespace W113Vega13.C00.N13515
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13515
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13515.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1f0be,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13802013a020304]⟩,⟨2,0x27827,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,79786,0x100120111100,[.raw 2 0x37df55f 23 0x1e3b0f3a0533052e0a2c14240a23081802171913012b02]⟩,⟨2,0x21cbc,0x210010001111,[.raw 2 0x3df7f55 8 0x13b02013a020c04]⟩,⟨2,73475,0x110020001111,[.raw 2 0x35fff55 25 0x13b020f3a0533052e0a2c192b14240a23081802170a071e15]⟩,⟨2,3786,0x110010001112,[.raw 2 0x35f7f57 10 0x13b02012f012c012b06]⟩,⟨2,49100,0x110101012001,[.raw 2 0x35dddfd 6 0x13502013602]⟩,⟨2,63697,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,55018,0x110101011002,[.raw 2 0x35ddd7f 6 0x13502013102]⟩,⟨2,89121,0x110101010021,[.raw 2 0x35dddfd 19 0x53b0537052e1e240a23081d0219190f013602]⟩,⟨2,70068,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,9867,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,2293,0x1001010100112,[.raw 2 0x1f777d7 6 0x13102013502]⟩,⟨2,76365,0x1001010102110,[.raw 2 0x1f777d7 6 0x13602013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13515.length) := [(9119,0,0),(17919,0,1),(17545,0,2),(18209,0,3),(19070,0,4),(17635,0,5),(17853,0,6),(17590,0,7),(17649,0,8),(17438,0,9),(17419,0,10),(18929,0,11),(18257,0,12),(9186,1,1),(17910,1,2),(18162,1,3),(18221,1,4),(17332,1,5),(17734,1,6),(17565,1,7),(18220,1,8),(18059,1,9),(17588,1,10),(18492,1,11),(18542,1,12),(9217,2,2),(18088,2,3),(18235,2,4),(18536,2,5),(17734,2,6),(17491,2,7),(17754,2,8),(18019,2,9),(17262,2,10),(18914,2,11),(17402,2,12),(8849,3,3),(17203,3,4),(17718,3,5),(18026,3,6),(18085,3,7),(18212,3,8),(18327,3,9),(18144,3,10),(17350,3,11),(18326,3,12),(8618,4,4),(17877,4,5),(18137,4,6),(17894,4,7),(17932,4,8),(18213,4,9),(17805,4,10),(17273,4,11),(18277,4,12),(9767,5,5),(18051,5,6),(18021,5,7),(17329,5,8),(17833,5,9),(17718,5,10),(18188,5,11),(16490,5,12),(9018,6,6),(18171,6,7),(17840,6,8),(17734,6,9),(18284,6,10),(17772,6,11),(17726,6,12),(9312,7,7),(17989,7,8),(17812,7,9),(18915,7,10),(17211,7,11),(17661,7,12),(9131,8,8),(18030,8,9),(18140,8,10),(17875,8,11),(18472,8,12),(8945,9,9),(17751,9,10),(18424,9,11),(18017,9,12),(9710,10,10),(16774,10,11),(17788,10,12),(0x1dad7e,10,36),(9111,11,11),(18300,11,12),(9699,12,12),(0x98364,13,59),(58236,14,51),(13607,15,59),(0x41fd6,18,51),(0x1e61c,20,59),(0xf10a7,22,36),(0x3b609,22,59),(38332,24,29),(0x4b87c,24,36),(0x63bbe,24,48),(0x94315,24,51),(0x22e68,24,54),(0x72820,24,59),(0x2ce68,25,34),(48422,25,36),(2031,25,40),(0x47283,25,46),(0x60d58,25,51),(0x3f678,25,56),(0x2ff3d,25,58),(0x297ec,26,36),(0xd0762,29,36),(6408,29,40),(50120,29,43),(0x1ce0c,29,45),(43934,29,50),(0x4e442,29,51),(0x668ca,29,59),(87895,31,51),(11915,32,54),(0xa9431,33,58),(0x191bb,34,35),(0x142cd7,34,54),(0x5edc1,35,35),(0xa8431,35,47),(0x2a0aaf,35,48),(0xda497,35,56),(74892,36,43),(0x21f9d6,36,48),(0x53f1c,36,51),(0x43a68a,36,53),(0x4b5c2,36,55),(0x1a402a,36,56),(27931,39,44),(4006,39,48),(19988,40,47),(0xd3648,43,43),(0x8cdd8,43,56),(0x23af2f,44,46),(0xd02f1,44,48),(0x1212bd,44,51),(0x71d24,44,54),(0x1b3991,44,57),(8942,45,57),(0x14d397,46,47),(0x147946,46,54),(0x28d52,46,57),(0x1aba74,46,59),(36504,47,50),(0x18eb32,47,58),(0x4094c,48,58),(0x8f3c6,48,59),(0xd86d4,49,51),(0x41a79,51,54),(0x127ec5,51,57),(0x34625,51,58),(0x8a492,53,58),(0x97bc5,54,56),(22285,55,58),(0x128fef,56,57),(0x7d253,56,59),(0x75488,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(833,![21,22,11,0,6,-21,-12,-29,5,7,-40,32,32]),(2194,![40,-11,-18,-14,22,2,10,2,-19,-17,-1,-1,-2]),(2733,![1,8,-26,9,3,-40,2,10,16,-1,24,-17,31]),(136,![31,10,17,-27,-40,4,6,1,5,18,-1,-32,7])]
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
theorem conclusion : AffineWireTree.Solves t13515 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13515

namespace W113Vega13.C00.N13517
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13517
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13517.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,78659,0x1001010111200,[.raw 2 0x1f7757f 6 0x13c02013902]⟩,⟨2,82956,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13802013a020304]⟩,⟨2,96659,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d02013b020304]⟩,⟨2,68135,0x1210010001111,[.raw 2 0x1df7f55 6 0x13402013a02]⟩,⟨2,0x1b1ff,0x110101012001,[.raw 2 0x35dddfd 6 0x13502013602]⟩,⟨2,45719,0x110101010021,[.raw 2 0x35dddfd 10 0x1390135013306013602]⟩,⟨2,21880,0x110101020011,[.raw 2 0x35ddff5 10 0x1390135013306013c02]⟩,⟨2,90930,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13b02013402]⟩,⟨2,31003,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13b020304012d02]⟩,⟨2,66147,0x110101011002,[.raw 2 0x35ddd7f 6 0x13502013102]⟩,⟨2,0x2ce8d,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13c022404013202]⟩,⟨2,27316,0x1010010201111,[.raw 2 0x1df7f55 12 0x1310130012e022308013a02]⟩,⟨2,19962,0x112101010001,[.raw 2 0x35dddfd 10 0x13a0138013506013602]⟩,⟨2,33799,0x111021000011,[.raw 2 0x357dff5 8 0x13202013c022404]⟩,⟨2,41782,0x1001010102110,[.raw 2 0x1f777d7 6 0x13602013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13517.length) := [(1037,0,0),(1979,0,1),(3140,0,2),(2490,0,3),(1987,0,4),(2206,0,5),(1242,0,6),(1835,0,7),(1450,0,8),(1647,0,9),(2400,0,10),(2996,0,11),(2266,0,12),(0x448d6c,0,35),(97858,0,46),(0xde301,0,51),(610,1,1),(2353,1,2),(3093,1,3),(2656,1,4),(2569,1,5),(1313,1,6),(1952,1,7),(2162,1,8),(2159,1,9),(1745,1,10),(1907,1,11),(1783,1,12),(331,2,2),(1858,2,3),(1589,2,4),(1742,2,5),(3138,2,6),(2701,2,7),(1865,2,8),(2168,2,9),(2634,2,10),(1156,2,11),(1962,2,12),(516,3,3),(1129,3,4),(1500,3,5),(2760,3,6),(2247,3,7),(1662,3,8),(1727,3,9),(2916,3,10),(2572,3,11),(2448,3,12),(0x181dac,3,46),(0x614be,3,51),(849,4,4),(1751,4,5),(2819,4,6),(2168,4,7),(2399,4,8),(2220,4,9),(2109,4,10),(1933,4,11),(2143,4,12),(871,5,5),(2709,5,6),(2233,5,7),(1940,5,8),(2094,5,9),(2246,5,10),(1978,5,11),(2252,5,12),(450,6,6),(1681,6,7),(2459,6,8),(2157,6,9),(1256,6,10),(2228,6,11),(2002,6,12),(918,7,7),(1847,7,8),(2014,7,9),(2001,7,10),(2543,7,11),(2127,7,12),(1330,8,8),(2368,8,9),(1507,8,10),(2011,8,11),(2056,8,12),(1124,9,9),(1684,9,10),(1922,9,11),(2163,9,12),(1250,10,10),(2610,10,11),(2130,10,12),(713,11,11),(1880,11,12),(0x3a0490,11,35),(899,12,12),(80683,18,46),(7692,18,51),(0x764a6,24,36),(0x3150c,24,48),(0x373ad,25,36),(0x23e7a,25,51),(0x43d81,26,46),(18719,28,36),(62772,29,35),(0x7145d,29,36),(0x15094e,32,36),(0x58992,32,54),(22188,33,46),(53601,34,35),(0x2f8532,34,36),(0x4e939,34,48),(0x70ed2,34,53),(0x2f0d4d,34,54),(0x18a35,34,60),(0x46828,35,47),(0xdaddc,35,50),(0x2848af,35,53),(0x35f144,35,56),(0x2f1c5,35,57),(0x1446d4,35,58),(30246,36,41),(0x18c6e2,36,44),(0xde4be,36,48),(0x382b15,36,53),(0x172f33,36,55),(0x156504,36,56),(0x46918,36,59),(1022,39,45),(1547,40,48),(5951,40,55),(0x2103f,43,44),(78687,43,45),(33286,43,50),(0x3e004,44,46),(0x110bee,44,51),(0xcd9d9,44,54),(0x37319,44,59),(0x764b7,45,52),(0x4ce2d,45,54),(0x76427,45,56),(0x95618,46,47),(0x27404,46,48),(0x61d77,46,52),(0xbb9ab,46,54),(0x163f90,47,51),(0x29ed6,47,58),(0x91eb2,48,52),(0x34430,50,57),(0x3ae0b,51,52),(0x1d5556,51,54),(85460,51,55),(40866,52,56),(0x14bafb,53,58),(0xba04d,53,59),(0x1e4ae,54,56),(0x7409a,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(897,![24,19,-40,-20,-18,-17,35,15,0,0,18,-18,0]),(892,![25,5,23,7,-24,3,-11,9,-40,-14,28,16,6]),(0x249eb,![4,-1,-2,2,4,-1,-1,-1,-1,-1,-2,1,2]),(448,![32,-35,-19,34,-10,29,-22,11,16,4,19,-25,-40]),(0x225af,![2,3,1,0,-2,-3,-2,4,-2,-1,2,-2,2]),(273,![17,0,-8,8,-11,-12,21,-11,-28,-3,33,40,-18]),(11659,![4,0,-3,-2,0,0,3,-2,0,0,-2,0,3]),(481,![9,-28,-23,40,27,6,-4,4,7,7,-10,-26,-13]),(499,![30,-1,-17,21,-11,-10,-1,-1,-16,-16,40,25,-10])]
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
theorem conclusion : AffineWireTree.Solves t13517 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13517

namespace W113Vega13.C00.N13518
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13518
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13518.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x441c1f90aeeb5258,0x110201000011,[.raw 2 0x35fdff5 22 0x13c02012a01290128012701261421141a461801af11]⟩,⟨2,0xb587845017221a80,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d02013b020304]⟩,⟨2,0x5f665813a998050,0x1210010001111,[.raw 2 0x1df7f55 6 0x13402013a02]⟩,⟨2,0x6c8bb159088be040,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13802013a020304]⟩,⟨2,0x218e674d6fc9760,0x110101000021,[.raw 2 0x35ddffd 21 0x13c0205371e361e3301260a210a1a02180a033c11]⟩,⟨2,0x4e6e7e1dd0efd9d0,0x110101021001,[.raw 2 0x35ddf7d 21 0x135021e381e3705363c331e2c01270a1a0c185a11]⟩,⟨2,0x26017a2dfde1e0,0x110101012001,[.raw 2 0x35dddfd 6 0x13502013602]⟩,⟨2,0x16f3505f47df2208,0x1021010111100,[.raw 2 0x1f7755f 23 0xf38053505330532052e1423042006180a030f13013c02]⟩,⟨2,0x20c71ed1514be2c8,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013c02]⟩,⟨2,0x2f3895877f095a00,0x112101010001,[.raw 2 0x35dddfd 10 0x13a0138013506013602]⟩,⟨2,0x1828668ef8d296e8,0x201101110000,[.raw 2 0x3f5d5ff 6 0x13a02013402]⟩,⟨2,0x12155d951ac7edd8,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13b02013402]⟩,⟨2,0x6c679c31cf29558,0x120101000011,[.raw 2 0x37ddff5 23 0x13c020f38053505330532052e1423042006180a030f13]⟩,⟨2,0x32048698012028b0,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13518.length) := [(0x2d8cc4a3b62b53d50,7,56),(0x124b97333754cc020,11,44),(0x29f61bc73235d6640,11,55),(0x81d18c0dc0ff8c20,14,35),(0xf77c2ddd7ea9148,14,52),(0x2b1288814bcf4c10,15,45),(0x6a2e95f7f3b887a0,15,48),(0x3edee3e0d2351538,15,52),(0x3c3886d1fedb2fb0,15,56),(0xb8717f1e90ca7b20,17,46),(0x48edbb3153b5beb0,17,58),(0xbe386aa7e22707e0,18,35),(0x8c5c54bdf50d8a2c,18,51),(0xaaf79d9e60045e90,18,60),(0x27804218b564e314,21,51),(0xc67059dc64af1280,21,60),(0x297b81fe91492f30,22,50),(0xed39968d302312c2,22,51),(0xfb687eaaea4b28dc,23,51),(0x1e219a34cbf981a0,23,60),(0x15c26ad9722c5060,24,32),(0x300c03395380a7c0,24,46),(0x173d51f5f9b8eb9d0,24,56),(0x87f79a58070c7550,25,50),(0x3a998e1e7f299d20,26,35),(0x90dc5c7814d644c0,26,46),(0x53b0077b9d096720,26,50),(0xe36a01e0b0f60866,26,51),(0x9d6130019eaee8d0,26,52),(0x5ef091365db74f48,27,51),(0x33a9963d4d077f08,28,51),(0xb9f7d12d09472f20,29,35),(0xcf9e434dc897e2e0,29,46),(0x8daf95046f643188,29,60),(0xbee4b1dedf14f50,30,52),(0x4dffebacf2b71e88,31,51),(0x5dc858a84dd8de00,32,32),(0x9f1f6760a9b3d280,32,34),(0x279eed0ecd72d4010,32,45),(0xff13edcda9782710,32,48),(0x19afbfb01271eb8e,32,51),(0xff125264ec946c44,33,51),(0xd82f8f484608540,33,52),(0x1dba8f268fa1529e0,33,60),(0xf132c98d9bd81b90,34,48),(0x82af33869e8e83e50,35,47),(0x3269cf3b57915d1d0,35,50),(0xafa4d593b165f8a0,35,54),(0xb173d36542654b4,38,52),(0x9ae02c9529419b8,40,50),(0x22bb186deb50e9f8,40,53),(0x1a12abe7cb31d2a4,40,60),(0x16066f6af7de07c,41,60),(0x3aab0e7c7dd446b,42,51),(0xee7e8d92f6a7fc4,42,52),(0x267eaf5567cd21361,44,51),(0x18c728c64060fed70,44,54),(0x98483d19095d5a8,44,58),(0x2d2caf32894106c60,45,45),(0x2b0def912908c9f0,45,48),(0x149dc7e8d2fe274be,45,51),(0x654caaf833782d568,45,56),(0x1372d7fb44a73a7b0,46,47),(0xb0eb70609d8c5090,46,49),(0x10cf17f54d3dd3140,46,54),(0x49ffa2d04b2b8574,46,60),(0xecdf240fdf7e0b78,47,50),(0xaab515b9441b6228,47,53),(0x6c2b7062ed7c3988,48,48),(0x2e141976dd8528b60,48,50),(0xbeae50b6f8634d78,49,50),(0x4c634ea0f3481bf0,50,56),(0x11e5469ca76a086b0,52,55),(0x1c4b5f975a9a7398,53,53),(0x142e6bf67e6d908b8,56,58),(0x2a8816e01869625e0,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x7a6df1edc95280,![7,26,0,26,11,-8,4,-35,-16,19,-40,28,-3])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t13518 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13518

namespace W113Vega13.C00.N13521
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13521
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13521.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,59616,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013802]⟩,⟨2,0x359b4,0x100120111100,[.raw 2 0x37df55f 28 0x2933a7d38323301962c012a0229022832240a1d6418029315012b02]⟩,⟨2,0x2ccc5,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201360135012c06]⟩,⟨2,861,0x1011021000011,[.raw 2 0x1d7dff5 28 0x12b0202933a7d38323301962c012a0229022832240a1d6418029315]⟩,⟨2,52740,0x1011010200111,[.raw 2 0x1d77fd5 8 0x131020a04013802]⟩,⟨2,0x21bf2,0x110101012001,[.raw 2 0x35dddfd 6 0x13502013602]⟩,⟨2,66974,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,57958,0x110101010021,[.raw 2 0x35dddfd 19 0x53a0537052e1e240a23081d0219190f013602]⟩,⟨2,0x1a964,0x1001010101120,[.raw 2 0x1f7775f 19 0x13602053a0537052e1e240a23081d0219190f]⟩,⟨2,83962,0x110010001112,[.raw 2 0x35f7f57 10 0x13a02012f012c012b06]⟩,⟨2,27698,0x110020001111,[.raw 2 0x35fff55 28 0x13a027d38323301962c02932b012a0229022832240a1d6418029315]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13521.length) := [(3846,0,0),(6626,0,1),(8805,0,2),(6659,0,3),(6532,0,4),(8610,0,5),(5752,0,6),(6498,0,7),(3129,0,8),(7821,0,9),(5332,0,10),(8473,0,11),(6918,0,12),(2975,1,1),(5871,1,2),(7511,1,3),(7250,1,4),(6356,1,5),(7452,1,6),(5938,1,7),(7873,1,8),(6745,1,9),(7024,1,10),(6869,1,11),(5984,1,12),(3648,2,2),(6798,2,3),(6698,2,4),(7901,2,5),(6795,2,6),(5897,2,7),(5831,2,8),(6677,2,9),(5725,2,10),(7200,2,11),(7627,2,12),(2343,3,3),(6442,3,4),(6821,3,5),(6763,3,6),(7735,3,7),(7061,3,8),(6523,3,9),(6689,3,10),(5630,3,11),(7697,3,12),(3049,4,4),(6435,4,5),(6760,4,6),(7281,4,7),(7256,4,8),(6290,4,9),(7286,4,10),(5797,4,11),(7199,4,12),(3818,5,5),(6000,5,6),(6554,5,7),(5204,5,8),(6932,5,9),(5846,5,10),(7563,5,11),(7828,5,12),(3168,6,6),(7530,6,7),(6856,6,8),(6588,6,9),(7100,6,10),(6725,6,11),(6530,6,12),(2542,7,7),(8265,7,8),(6653,7,9),(6810,7,10),(7109,7,11),(6336,7,12),(3582,8,8),(7097,8,9),(8040,8,10),(6425,8,11),(4365,8,12),(3202,9,9),(6838,9,10),(6155,9,11),(7747,9,12),(0x7fe98,9,51),(3687,10,10),(6489,10,11),(5902,10,12),(0x313ee,10,49),(2784,11,11),(8301,11,12),(0x32c1b,11,47),(2769,12,12),(57425,13,58),(0x5b0e4,14,36),(0x3f7f2,14,51),(30855,15,58),(95090,16,58),(0x190a0,17,44),(0x6f1c6,17,58),(16822,19,58),(0x2abb5,24,29),(0x4f43a,24,34),(0x2429da,24,36),(0x5b473,24,44),(0x1d1ff,24,46),(0x1aef8,24,47),(60715,24,52),(0xf6e93,24,54),(0xa7789,24,56),(0x7d0cb,24,58),(0x18c80,25,34),(3618,29,29),(0xa3ed3,29,36),(0xf9dbd,29,44),(0x26308,29,51),(0x89a72,29,56),(0x412ca,29,58),(0x38b3f,32,36),(0x48d35,32,56),(51550,33,58),(0x15e90b,34,44),(0x37921e,34,48),(0x22667f,34,54),(0x1b93e6,34,56),(0x1595d8,35,49),(26081,35,51),(0x32e52a,36,55),(0x14e6bc,36,57),(217,39,57),(12864,40,47),(17845,42,48),(884,42,58),(0xa4ab2,43,43),(0x865c0,43,48),(0x4a54b,43,49),(0x9bb8d,43,51),(0x72a60,44,46),(0x113d6f,44,47),(0xad807,44,54),(0x28a79,44,58),(0xa63e1,46,48),(0x12a24d,46,49),(0x158c0f,46,56),(0x47d23,46,58),(22547,47,47),(0xb45ea,47,50),(0x227687,47,51),(0xb54f7,47,53),(0xd3b63,48,50),(0x3b659,49,55),(0x4dd1f,50,51),(0x76677,50,55),(3877,54,57),(0x8c3dd,55,56),(0x128ab3,55,58),(36496,56,57),(0x31075,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(6314,![2,-4,-1,-1,1,2,1,3,-2,-2,3,-4,-3]),(569,![25,-39,-10,-13,14,17,15,31,-17,-19,25,-40,-25]),(29310,![1,1,-1,-2,4,-3,0,2,-1,1,-2,0,0]),(126,![17,-9,20,-32,-14,-25,-4,17,40,-2,18,0,28]),(104,![36,-4,29,-25,-7,33,-12,-4,-40,10,-21,15,24]),(797,![40,-17,-23,30,7,-7,-20,-14,9,18,9,6,7]),(782,![14,12,-9,-22,38,-29,-37,4,12,14,-14,40,24]),(190,![34,-21,-27,-10,17,-3,8,40,-14,14,-2,-16,-27]),(422,![19,18,3,-40,-19,4,-1,18,13,-18,2,-35,39]),(137,![40,-12,25,9,-8,26,-7,-11,-38,0,-25,13,18]),(1225,![35,-25,-24,23,4,-5,12,-33,40,-10,2,-6,14]),(1604,![11,11,2,40,-16,-23,-26,23,-6,-11,19,-4,6])]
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
theorem conclusion : AffineWireTree.Solves t13521 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13521

namespace W113Vega13.C00.N13523
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13523
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13523.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2f4affbbe831d1320,0x2100100111100,[.raw 2 0x37df55f 6 0x13b02012b02]⟩,⟨2,0x3801307977bf4b3a4,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13b02013202]⟩,⟨2,0x38e3a9690bf54f38c,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013b02]⟩,⟨2,0x3dfef1347eb2bbd28,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13a020304012d02]⟩,⟨2,0x24d504290ba7b65b4,0x110101012001,[.raw 2 0x35dddfd 6 0x13502013602]⟩,⟨2,0xb73e7ea2d070cbb4,0x100102111100,[.raw 2 0x37df55f 8 0x138020204012b02]⟩,⟨2,0x679304e13bfb0e54,0x110101010021,[.raw 2 0x35dddfd 23 0x1380237013501340133012b08240223021d0713013602]⟩,⟨2,0x32dd1a0efe9ac7ac0,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d02013a020304]⟩,⟨2,0x2a59f556e3d9ae51c,0x110101011002,[.raw 2 0x35ddd7f 6 0x13502013102]⟩,⟨2,0x113a772aff7046440,0x1011010200111,[.raw 2 0x1d77fd5 23 0x53a05370530052b1e22021802160215040e1413013802]⟩,⟨2,0x3072a06b068fa7c28,0x1001010101120,[.raw 2 0x1f7775f 23 0x1360201380237013501340133012b08240223021d0713]⟩,⟨2,0x5a48324895651a90,0x1001010200111,[.raw 2 0x1f77fd5 36 0x13102193a02f73902f738193502de2e012a0b29032832233222018c201e1d6e1c08b31b]⟩,⟨2,0x12aaccae58b1511a0,0x2110010001111,[.raw 2 0x35f7f55 6 0x13402013a02]⟩,⟨2,0x5dc3395b3b5f1a20,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13523.length) := [(0x57c13547ed9c44000,11,29),(0x9647f25ea24454ce8,14,55),(0x4500c57cc8bdedefa,21,57),(0xcd8938cbd225d3858,22,57),(0x31ebf7710291b9ce8,23,57),(0x418b70b1fc74384d8,24,29),(0x10e7004c8cd30cb1c0,24,34),(0x22a341357aa3d5a098,24,36),(0xcb6be4fea486a7288,24,48),(0x57c4d5c62f6b5d16c,24,49),(0x1666fbfc694b85ac6c,24,50),(0x4bc022dee926efcc8,24,51),(0xa007e26d6fe5e9b04,24,52),(0x157355900e5a4ee9f0,24,56),(0x9437813d7bed99964,25,47),(0x385d57dbacc64d594,25,51),(0x829c9003a9e878bb4,26,51),(0x418b70b1fc74384d8,29,29),(0xda5d91ae2a80933c8,29,36),(0x7689d9ce67b6712ac,29,49),(0x5ce42017ae5625238,29,50),(0x1495debc9a355b56c,29,51),(0x75c69e2d6d6111aa4,29,52),(0x17d0c68aabe2cc7794,29,56),(0x17224adb10f944f318,31,34),(0x1ffde68e9ff03ee36,31,57),(0xd5a47ab599f393598,32,36),(0x6901a1006e7d4d6b4,32,56),(0x5cb1c385443eff760,33,36),(0x7e8ad33cc708e38f8,34,48),(0x1f622a0d33d57e82d8,34,49),(0x4d7bdb2f8b26bd4cc,34,52),(0x123faf5fa60da2d7d0,34,54),(0x52cc63b585e6d084d8,35,47),(0x1a1896defd7630e64,36,46),(0x25a5cbe8e60dd99770,36,48),(0x2c5534ce1fca6d6230,36,53),(0x57fee6331f233e8df4,36,55),(0x12f5accf00766b6c5a,36,57),(0x23de33b8f392937b4,36,58),(0x256a95d06961f418,39,55),(0x782a329a038ed48e,39,57),(0x2e8c7d0076e661a4,40,47),(0x383ab5aa8db90658,40,48),(0x542c7fb46ef0277e,40,53),(0x13ad1349dfcb58c7bc,43,43),(0x74a3fbc4a5fbb5f2,43,46),(0x184272486e74d37640,43,53),(0xc67a153f94e6ebb2a,43,55),(0x3cff5ca5893cb83ea,43,57),(0x11116156baf4ac5556,43,58),(0x49edd51b91cb4964e,45,51),(0x2ebedc0a4dfb5f47be,46,47),(0x18587494c31565e62,46,49),(0x7b51473f777d70d4e,46,52),(0x1c4e08d74561520f8a,46,54),(0x11fec5362a217450e8,46,56),(0xb3c2530e964484b9f,46,57),(0xe2e98c610510f1412,47,47),(0x82f392c60dce5b710,47,58),(0x102ed50e2f11da21d8,47,59),(0x1b3e294fe2019d5c78,48,50),(0x6316746eb60ba19a,48,51),(0x24606acb970374f54,48,56),(0xc963f3f059d1c5aca,49,58),(0x25b4ca44b706a8d8be,50,55),(0xc98d20f439c1b9048,51,52),(0x3334e1e6782aa948e,51,53),(0x13a2e1a5fe012892d0,52,53),(0x36b0fc22f1dac8244,52,55),(0x79c2f2eebdd71f7c6,53,56),(0xed904b2d75008077,54,57),(0x115f3b8b8da41ab12,54,58),(0x2e54c174106f03516e,54,59),(0x2a3f582e73805963,57,57),(0x1ac62422c76144d3d3,57,58),(0x1a3c40cf8c3798ffba,58,58),(0x1e934fc370b844a884,59,59)]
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
theorem conclusion : AffineWireTree.Solves t13523 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13523

namespace W113Vega13.C00.N13524
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13524
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13524.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xa8e63eb89814a0c,0x1100120111100,[.raw 2 0x17df55f 26 0x7d38029334193301962c0429012832246e18320b02ac13013b02]⟩,⟨2,0x28762628c488e5a,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013802]⟩,⟨2,0x12e2de44cdd8d97e,0x11021000011,[.raw 2 0x3d7dff5 26 0x13b027d38029334193301962c0429012832246e18320b02ac13]⟩,⟨2,0x23e14ba9579c07a,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020138020204]⟩,⟨2,0x418788f17b0d6ce,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d02013a020304]⟩,⟨2,0x60d88767c7090e8,0x21011000011,[.raw 2 0x3f75ff5 10 0x13b02012e0222020206]⟩,⟨2,0x197b4d0b03ee682,0x1011010200111,[.raw 2 0x1d77fd5 23 0x53a05370530052b1e22021802160215040e1413013802]⟩,⟨2,0xd6edfd579db37a4,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13a020304012d02]⟩,⟨2,0x6ed24040452894,0x110101012001,[.raw 2 0x35dddfd 6 0x13502013602]⟩,⟨2,0x5469efb8b21bf9a,0x110101010021,[.raw 2 0x35dddfd 23 0x53b05380a370534052e1e240a22081d02191e13013602]⟩,⟨2,0x4ae98a9e458b4b6,0x1110020001111,[.raw 2 0x15fff55 28 0x1340202933b7d38323301962c012a0229022832240a1d6418029315]⟩,⟨2,0xc495a306927a93e,0x1110010001112,[.raw 2 0x15f7f57 10 0x13402013b012f012c06]⟩,⟨2,0x485906dd5b6b796,0x101101210001,[.raw 2 0x375ddfd 12 0x132012f012c060139020c04]⟩,⟨2,0x46b3435242bdca2,0x110101211000,[.raw 2 0x35ddd7f 36 0x193a02f73902f738193502de2e012a0b29032832233222018c201e1d6e1c08b31b013102]⟩,⟨2,0xfce8685deae6ba6,0x110101011002,[.raw 2 0x35ddd7f 6 0x13502013102]⟩,⟨2,0x22f9ff435eca18,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013a02]⟩,⟨2,0x8201a2c845804ee,0x1001010101120,[.raw 2 0x1f7775f 23 0x13602053b05380a370534052e1e240a22081d02191e13]⟩,⟨2,0x42e196099d2e04,0x110210001111,[.raw 2 0x35f7f55 8 0x130020b04013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13524.length) := [(0x199fcf70322cf288,11,24),(0x3a08564bae24db54,12,57),(0xe9491314985369a,14,51),(0x325ae0fe601a3fa2,14,55),(0x298c151a70999490,15,36),(0x38a2ebde10217338,15,48),(0x1095dfabcf3b16da,16,47),(0x1cb532bc7a5d31b8,18,34),(0x14ec005b5a9faff4,18,55),(0x19384cdbb8455ba,19,55),(0xf80334c0d1fb0a,22,52),(0x981c3a42be27c,22,57),(0x16c8513d5dede1f0,24,29),(0x1356e27da611dd14,24,34),(0x1cf0af068ec2940c,24,36),(0x22b8a90ecb246cf2,24,44),(0xea408909eb24bd6,24,48),(0x49562207bfe2487e,24,51),(0x6602207433d2142a,24,52),(0x6391b732e38d4556,24,56),(0x16094b7afbd1a5c,25,46),(0x16b9ecf0af002a96,25,47),(0x10c685391e965614,26,34),(0x15c0b92e0e56a7b8,27,44),(0x1626e8eb12ec260c,29,29),(0x45abf5e403d2a900,29,36),(0x1f762ffae1e14dde,29,44),(0x3dcf64c48f3bd43e,29,45),(0xca3aa3bebb28cf8,29,49),(0xd9ae0f48f55c3fc,29,51),(0x4299bb90fb49fb82,29,52),(0x6aa86c3e81e2920a,29,56),(0x18e81decd77c37b4,31,34),(0xc45c4bc0ff75bc0,32,36),(0x1703843b05516fb0,33,46),(0x29aae920dbba372c,34,49),(0x19cb1dc8c388d7d7c,34,56),(0x840ec106b13d746,35,47),(0x3ef10c86f2ef014,36,46),(0x4855902b479b3944,36,48),(0xec4fc2663fde7142,36,55),(0x6a151371710f8b54,36,58),(0xb28bc4828a011124,36,59),(0x361bc6d71f985f8,40,47),(0xb0debc8599d1e,42,44),(0x14f6fc174b39980,42,55),(0x43ead8ce39e3d0f,42,57),(0x202326fd6b8db558,43,47),(0x2d979e8dad6cdb6e,43,58),(0x1da512786ae168d,44,48),(0xebecba72cdd5998,44,57),(0x1d6c8f155a6e5b67,44,59),(0x20128353487a1899,46,47),(0x123be702c1873cc0,46,48),(0x33a132b97573d517,46,52),(0x4458df4e6c9c2002,46,54),(0xd3adb692e465b81e,46,56),(0x342714f4b08caa18,46,57),(0x40b90cef3da41b3f,47,51),(0x8198f4d57a4baf,47,52),(0x257b9e258e4d470,48,51),(0x7b3793b8065cb269,49,51),(0x363c3ac72a113dd1,49,55),(0xd0444fa62ac40c4,51,52),(0x7516bce43a906def,51,55),(0x305bb5f87bfe64c8,52,55),(0x20b26d2a2e305aa,53,59),(0x3cecbf9e1bc7568,54,54),(0x60077190cbbe9a1c,55,56),(0x4fc45af2d369bbcd,57,57),(0x14bf57730eba680d,57,58),(0x84224e7609c7479a,58,58),(0x4a48f38e5196bccd,58,59),(0xae8b4f15e170af4b,59,59)]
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
theorem conclusion : AffineWireTree.Solves t13524 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13524

namespace W113Vega13.C00.N13527
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13527
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13527.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xb30bceb2a380678,0x110101010021,[.raw 2 0x35dddfd 23 0x1380237013501340133012b08240223021d0713013602]⟩,⟨2,0x4cd0b65657e92f2,0x100102111100,[.raw 2 0x37df55f 8 0x138020204012b02]⟩,⟨2,0x1ff57e17ad023ac,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013802]⟩,⟨2,0x6720db671c7192a,0x1011010200111,[.raw 2 0x1d77fd5 8 0x131020a04013802]⟩,⟨2,0x18e6490b400ecec,0x1001010121100,[.raw 2 0x1f7775f 23 0x13b0201380237013501340133012b08240223021d0713]⟩,⟨2,0x1400ca74106ed94,0x110101012001,[.raw 2 0x35dddfd 6 0x13502013602]⟩,⟨2,0x71fcf04151421b0,0x110101011002,[.raw 2 0x35ddd7f 6 0x13502013102]⟩,⟨2,0x3b5ab5051650958,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020138020204]⟩,⟨2,0x12edfdbfdb5e402,0x110101211000,[.raw 2 0x35ddd7f 23 0xf380533053205300a2e0a2b14220820021c1e13013102]⟩,⟨2,0x52e06553aad27f4,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x364a2415ae768f4,0x1001010200111,[.raw 2 0x1f77fd5 23 0x131020f380533053205300a2e0a2b14220820021c1e13]⟩,⟨2,0x9c64cc7f42c7eb4,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13b022404013202]⟩,⟨2,0x47d73239bfcbbec,0x111021000011,[.raw 2 0x357dff5 8 0x13202013b022404]⟩,⟨2,0x325149ce1a4e498,0x1001010101120,[.raw 2 0x1f7775f 23 0x1360201380237013501340133012b08240223021d0713]⟩,⟨2,0x12fcc1e10404198,0x101101210001,[.raw 2 0x375ddfd 10 0x132012f012c06013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13527.length) := [(0x5132233bb206af6,13,52),(0xe0bc2ca94e73bf6,13,57),(0x3aa28a8254c61fe,15,36),(0xac8de69e5b1d4be,15,56),(0x13d34f18cfe4dd6,17,52),(0x13b353b2714ec134,17,56),(0xa16773980d5fb00,18,52),(0xc84763282f328,19,46),(0x68c491e8d3e2bdc,21,34),(0x659e679578fed20,22,34),(0x147aa54a459bb040,23,34),(0x708206e5810449ac,24,36),(0x5592e15140cd432,24,47),(0xe87c5d9612012aa,25,51),(0x269fc97ff2802c6,25,52),(0x1b34cd67f1e33480,25,57),(0x9d35bb4614571c8,26,51),(0x8a9ba0349d7b47e,26,52),(0x950de0d9656ebfa,28,56),(0x407ce301824ba2d4,29,36),(0x1558ad0aeec08a0,29,46),(0x2952206d6498676a,29,56),(0x37cad3fd423e90c,29,57),(0x1234f52bd794f0f4,31,34),(0x5849278100ae64c0,32,36),(0x5a0258c8fc64fbc,32,56),(0x48a0189ae78b3ca,33,57),(0x276dd0efe95b813e,34,43),(0xc6e8b96202b72fa,34,56),(0xfad1f2f5949e35a,34,58),(0x19bc49bc3cc9d728,35,35),(0x2bccd5fd0e745c,35,40),(0x891619545ab5e5c,35,49),(0xde6c6d4877d9ac1,36,43),(0x3020df871c7035f9,36,46),(0x4364ac937b3ae081,36,48),(0x1a0f9137ead3bc06,36,53),(0x7cef3e78a3a3391b,36,55),(0x43ab22820896f,39,39),(0x113a35fceb20e36,40,43),(0x19194a68f593a8ac,43,43),(0x3bccd579c163954d,43,45),(0xf6596abc0504034,44,54),(0x4e318705c8122df,44,58),(0x27876d271dbad627,46,48),(0x96d82d5d95da6b2,46,51),(0x2a83015463be50d,46,52),(0x1ca3a33723893b96,46,54),(0x220861ed4622dafc,46,56),(0x16fdd74ddfed1dd1,46,57),(0x18ceeb4bf57892ae,47,47),(0x12a8ae28db16d1b4,47,48),(0x1c567d896329c2e1,47,51),(0x19e67ae6c504db85,47,56),(0x189ee8b5fa0c4ff9,47,59),(0x4914ede6ece4d4fe,48,51),(0x29d8d63496924101,48,53),(0x26faa6cc0e21e146,49,55),(0x1d58d8a8b484878e,49,58),(0x91a574980b5e7fa,49,59),(0x3902f7026e27760,50,50),(0x4c01a834a6da6df,51,51),(0x2c61a70e1ed48e3b,51,57),(0x226f3f8e048e7205,52,52),(0x782165d243cf638,52,55),(0x8d3bc1b7c9dbd2e,52,59),(0x160826c87878953f,53,53),(0xc3276f83c46edbe,53,57),(0x7b8367525f87cf4,54,54),(0xffec2df96761c12,54,55),(0x9b9f4886505c8c3,55,55),(0x21ebe9d27c1af671,55,57),(0x4978c68bd1a2865,56,57),(0x6e599c6b270f2b51,56,59),(0x6b3de1e7e422018,57,57),(0xea5352269a83d2d,58,58),(0x9b9f4886505c8c3,59,59)]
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
theorem conclusion : AffineWireTree.Solves t13527 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13527

namespace W113Vega13.C00.N13528
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13528
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13528.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x4d40ae2849f5442aa7fa,0x110201000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0x806cdc4be0821560f684,0x110101010021,[.raw 2 0x35dddfd 21 0x1e3b1e371e351e3301293c240a210c1d7311013602]⟩,⟨2,0x18f93d064039d278612,0x110101012001,[.raw 2 0x35dddfd 6 0x13502013602]⟩,⟨2,0x314308e52222621cc934,0x110101011002,[.raw 2 0x35ddd7f 6 0x13502013102]⟩,⟨2,0x2e8a751f78c854ee592a,0x1011010200111,[.raw 2 0x1d77fd5 21 0x53b0537052b1422041802160215020e0f11013802]⟩,⟨2,0x39793411d713d6a304f8,0x100102111100,[.raw 2 0x37df55f 8 0x138020204012b02]⟩,⟨2,0x76112cf981f5fa00eefa,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020138020204]⟩,⟨2,0x918eebd5167de40061bc,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013b02]⟩,⟨2,0x2139b8b7db45566be8aa,0x110101211000,[.raw 2 0x35ddd7f 29 0x53b053a0a38053505330532052e052b0a220620021c02181919013102]⟩,⟨2,0x42f21e10b779a90f30,0x1001010200111,[.raw 2 0x1f77fd5 29 0x13102053b053a0a38053505330532052e052b0a220620021c02181919]⟩,⟨2,0x2358ab3ee73a56228ca,0x101101210001,[.raw 2 0x375ddfd 10 0x132012f012c06013a02]⟩,⟨2,0x22f19fe79540cdc7a918,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13528.length) := [(0x23b44279260217da2fb4,9,56),(0x6b20f57ed276091c2a8,10,40),(0x3496cb2f3a7fbd9015252,11,54),(0x11170cd2d0e220fc0366,13,51),(0x4725d8f6f6a71b536e20,13,52),(0xd121165ff3e81337d7e8,13,57),(0x9f9a677c962784ae3908,14,45),(0xeded1eab1bb84aa2a80,15,22),(0x637c7e99f2587e95972,15,46),(0x36a31162c0d01507e6b4,15,50),(0x5129392c62dddf7b61a0,15,53),(0x5efc48107536fe5abf50,16,46),(0x114e4d7a8e8c1ada1606c,17,35),(0x3a5adf177a9dd237c8c,17,52),(0x7d7ede4cf7af6a2225ac,17,56),(0x3a2cac26ef866db7752e,17,57),(0x46b9b5712cf108715366,18,46),(0x19ed387a5e3d6987a2c60,22,34),(0x6d98d7367064d2ff3c8,22,35),(0x1d424ce46b03ef1c4c2,22,40),(0x212defee5d4b16f426526,22,45),(0x3fbad8cac6075d93c182,22,51),(0x898ccc317a237acf89d4,22,56),(0x413f39db1f3127a1aed4,22,59),(0xf0f122ac36963ac303e4,23,34),(0xaa0b207385825f3a5c4,23,35),(0x1d5dfcca9eb2f4587208,24,38),(0x2c2e08a9d84d9d3a40c,24,39),(0x3ad50d5d499447fa6e0,24,40),(0xa5a8c95c0935b1cfda46,24,46),(0xe16fe76ff0a28d07d446,24,50),(0x4410dbe6efa89c9f70da,24,51),(0x173c704d4485e7c499778,26,35),(0x6fcd75c0f596b8ff01fa,26,46),(0x58924cffc4ca1ee72784,26,51),(0x4575df6fbfc35b8771e6,26,52),(0x8813c7eae360a862ed10,26,53),(0xb6a57760d68f1d58e906,26,57),(0x16176b07508475d597e4,29,36),(0xac222a61441e4b17809c,29,45),(0x8d1976015393033dc98c,29,51),(0x23854913ab4a3651661c,29,52),(0x21560aef16013ce2baa34,29,56),(0x57037b3aa3ffc298c33c,29,57),(0x147efc7862ff00f1f911c,29,59),(0x646d5911966c9cbf5d34,31,34),(0xa6cb22769f423b7e2a20,31,35),(0xce0f11209845df4fbf60,31,46),(0x7263613d17c92e5fafa4,32,34),(0x6352af36624385ec4c0,32,35),(0x5ab657c2b4757720f090,32,44),(0xf8c91728481c339fda32,32,56),(0x160bcf9685ca921451e04,32,59),(0x7be269bab8211985cd3c,33,34),(0x5bebcb25233206c11b9e,33,52),(0xa8185d8c0825ef1938,34,38),(0xcdce39335940d2de542,35,39),(0xfa91cc297c54d6c5af6,38,45),(0x2d338a28caa0fc75a1e,38,52),(0x855f3bcd91c30efc34a,38,54),(0x31d0461a060ed73b80c8,38,59),(0x68304fe8dc6b155fb3f,40,43),(0xd9d68b95a3c85a1d1a8,40,46),(0x1d735e76000464ba928,40,48),(0x1890b061f882cd4a5831,40,50),(0xebdd3c291892d4e0f2,42,46),(0x12d2d6b57443bc973c4dd,43,43),(0x1d4f1ceecb11e51a62d55,43,51),(0x1003e0fcaeb8a1be2c0fc,43,59),(0x1f0ecaaf56c848e04a025,47,51),(0xf52c96ec7104fb413a86,47,53),(0x311c6d81ac34728600b43,48,59),(0x179b450e6f9183af6ef48,50,51),(0x114c2a74bb5de04a0ca86,51,57),(0x199072a8a224cb8563fd3,52,54),(0x17ebd01f582ac503bd0e5,53,53),(0x1d480426f33998ba7d78e,55,56),(0x10cb790a15b08c57083f,55,57),(0x4795ff6ee2f1e74588d81,55,59),(0xc0e5b6d5358406e168fe,57,57)]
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
theorem conclusion : AffineWireTree.Solves t13528 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13528

namespace W113Vega13.C00.N13529
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13529
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13529.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xafbaf85599afa6837f2,0x110101012001,[.raw 2 0x35dddfd 6 0x13502013602]⟩,⟨2,0x1968396a244d2f2bb2222,0x110101010021,[.raw 2 0x35dddfd 23 0x1380237013501340133012b08240223021d0713013602]⟩,⟨2,0x3dcf43ad3bffed4a8166,0x112101010001,[.raw 2 0x35dddfd 8 0x13a020a04013602]⟩,⟨2,0x1465645fe4e17b00bb23e,0x110101011002,[.raw 2 0x35ddd7f 6 0x13502013102]⟩,⟨2,0xe2448a418259c9f3be3a,0x100102111100,[.raw 2 0x37df55f 10 0x1360135012c06012b02]⟩,⟨2,0x13f43de9cea48e678871a,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201360135012c06]⟩,⟨2,0xc4c904624f37ad92470c,0x1011010200111,[.raw 2 0x1d77fd5 8 0x131020a04013802]⟩,⟨2,0x6735fce97b4aac71e434,0x1001010200111,[.raw 2 0x1f77fd5 23 0x131020f380a3505330532052e0a2b1422082002141e13]⟩,⟨2,0x8be9b1c12cfcf333da58,0x1201100111000,[.raw 2 0x1f5f57f 12 0x13a0136012e022208012d02]⟩,⟨2,0x3a3469424c5e0f996e,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x73fed6157bf4b98d8384,0x102101010001,[.raw 2 0x37dddfd 8 0x13a020136020a04]⟩,⟨2,0x708d5e481bba953e7d7e,0x101201010001,[.raw 2 0x377ddfd 25 0x13a02053605330530052e1424022002160215021402101415]⟩,⟨2,0x11df70f4c734cdb47d48,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13529.length) := [(0x4f0ddb5eb9b92b74344,13,36),(0x1ba23bbef4e4da33c716,13,51),(0x15817d90e539fcab5db08,13,52),(0x427d2fc4a340a18e8cb1e,13,58),(0x1a935ebb9108feb025510,15,43),(0x18175815095c6131f6326,15,45),(0x1c1fd2d3479c1b4f1ddc8,15,48),(0x7941ef01ebe0bb1f706e,15,56),(0x232d278971bad94ce47ac,16,46),(0x3c0622da91425a5980928,18,35),(0x42639d3d2f121373b0a2a,18,58),(0x212b21776aa8d4e04680e,19,46),(0x1cc455a9e2dbb248b7694,19,51),(0x126ca89509055da9579a,19,55),(0x1034fd9606329a62f1da2,19,58),(0x1c4bb1582b4d6c5d99404,21,36),(0x58c993ca950f79af19b38,22,35),(0x21ad267f0bfddb8473efa,22,56),(0x15abbea6c53438641ab28,23,34),(0x2bdbca1faddfec4af234a,23,51),(0x75ea9d536cef243bca4,24,29),(0x307ca8544f980070da00,24,46),(0x761e4d4fde74a91de3652,24,56),(0x68b956b2f058a5f9c62,25,47),(0x18466fc28bf696f0b19b4,25,51),(0x1688901cfbfda00213c8a,25,55),(0x15eea6043c6ac38a469e4,25,58),(0x53234695828f8bb2ab246,26,52),(0x18e4435cd189d701afa16,26,58),(0x1386a77db0efbe23ddf04,29,36),(0x1ee45d853a31bc57f973a,29,44),(0x12fced45ce03e7ed4cbfa,29,45),(0x14775e8ac3c33e9531fc2,29,46),(0x41b3995c81d4c8754895c,29,48),(0x38d6d92f3069309fd720e,29,56),(0x2b9d3a749100c9a0da480,31,46),(0xee49f51b0e48ad4e18e2,31,51),(0x1348244c3b22b5677f102,31,55),(0x9d4f3d55c688251371a0,32,44),(0x615b674840de8e48ee82e,32,56),(0x15952ce0e99bd6517ea9e,33,44),(0x1df6eba11b45d5797381a,33,56),(0x382ed4c6828ab4a94958a,33,58),(0x1ddec6d8f3d3f0d114c0,34,38),(0x1c11f94d97dbd203100,35,42),(0xadc8e87817f74815831c,36,38),(0x4d0c3e7a52a2cb7d1dd6,36,40),(0x65c852e7c92121bb48050,36,55),(0x40e7eabaee5258c763b8,38,58),(0x5c7a3615ed1134b3b79,39,44),(0x344f5925649294fe6a7,39,58),(0x19cde48dc2ce5ad5507b,40,43),(0x2d556d3d7c2754c2f2f9,40,58),(0x18492513fbaf3230307b,41,45),(0xcbc56f951939b9370fd,41,46),(0x3bb03799153bfe3a8822,41,48),(0x196789ac53d465c6f7bb,41,51),(0xd7679169fc54e4be3cc,42,44),(0x235a360a1dda0d35d4d0,42,45),(0x89d775b7b25d4654d2d,42,51),(0x5bda89e3b64fbdb010c71,43,43),(0x1b34d4c38394c31dfb00f,44,55),(0x4075b0ec31fdf4c89808b,45,48),(0x7a498f20bd0050d84b55,46,47),(0x2c04a45e07cbd35c51c03,46,48),(0x2b9ed7c5ed72f5a16761a,46,52),(0x2edc525ef416020143fa2,46,57),(0x1e34f5f77939e5135118a,48,48),(0x21970b1f0c8c64f9d265c,48,53),(0x8b34dc3bc112ba2ef1c13,49,55),(0x1e44e38127af745393f60,50,50),(0x68c7388ddf4852cbbaaae,51,57),(0x1ac9141aac805856de29,52,52),(0x1d14477ac162b48b0bf61,52,53),(0x4f8c5110c40442315c1d3,52,56),(0x2ad532773cd8ebb1b4b5c,53,53),(0x2467ce19f7f1b98aa4618,54,54),(0x2e745799ab05b77bff86c,54,55),(0x18121e2b912a014c81a25,55,56)]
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
theorem conclusion : AffineWireTree.Solves t13529 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13529

namespace W113Vega13.C00.N13531
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13531
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13531.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x29f1a,0x1001010102110,[.raw 2 0x1f777d7 6 0x13602013502]⟩,⟨2,0x25671,0x1001010100112,[.raw 2 0x1f777d7 6 0x13102013502]⟩,⟨2,8224,0x1001010200111,[.raw 2 0x1f77fd5 23 0x131020f3714350a330a2e0a2428230a20041e061d2d13]⟩,⟨2,0x2d5e5,0x110101011002,[.raw 2 0x35ddd7f 6 0x13502013102]⟩,⟨2,853,0x1001020111100,[.raw 2 0x1f7f55f 8 0x138020132022404]⟩,⟨2,13618,0x100102111100,[.raw 2 0x37df55f 10 0x1360135012c06012b02]⟩,⟨2,0x3a311,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138022404013202]⟩,⟨2,52368,0x1001120111000,[.raw 2 0x1f5f57f 17 0x1e3705351e3301280a210c183c0d012d02]⟩,⟨2,65735,0x110021000111,[.raw 2 0x35fdfd5 17 0x12d021e3705351e3301280a210c183c0d]⟩,⟨2,0x1adc3,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201360135012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13531.length) := [(8206,0,0),(15507,0,1),(15705,0,2),(15596,0,3),(15959,0,4),(16091,0,5),(15542,0,6),(15557,0,7),(15751,0,8),(15539,0,9),(15660,0,10),(15663,0,11),(15835,0,12),(0x9aa0f,0,46),(7898,1,1),(16268,1,2),(15655,1,3),(16112,1,4),(16124,1,5),(15527,1,6),(15540,1,7),(15596,1,8),(16118,1,9),(15055,1,10),(15784,1,11),(15744,1,12),(7856,2,2),(15417,2,3),(15546,2,4),(15163,2,5),(16045,2,6),(15869,2,7),(16028,2,8),(15461,2,9),(16080,2,10),(15661,2,11),(15633,2,12),(0x4c4dd7,2,36),(92757,2,51),(0xf27b6,2,55),(8169,3,3),(15869,3,4),(15344,3,5),(15642,3,6),(15858,3,7),(15851,3,8),(15634,3,9),(16029,3,10),(15762,3,11),(15826,3,12),(8096,4,4),(15040,4,5),(15681,4,6),(15688,4,7),(16169,4,8),(15411,4,9),(15969,4,10),(15540,4,11),(15786,4,12),(7454,5,5),(16333,5,6),(16116,5,7),(16112,5,8),(15097,5,9),(16838,5,10),(15607,5,11),(15686,5,12),(7849,6,6),(15637,6,7),(15465,6,8),(16071,6,9),(15324,6,10),(15887,6,11),(15679,6,12),(7869,7,7),(15515,7,8),(16020,7,9),(15508,7,10),(15833,7,11),(15770,7,12),(7841,8,8),(15915,8,9),(15273,8,10),(15752,8,11),(15771,8,12),(7792,9,9),(16243,9,10),(15690,9,11),(15726,9,12),(7496,10,10),(15941,10,11),(15802,10,12),(0x21de15,10,55),(7887,11,11),(15697,11,12),(0x6f0de,11,46),(7871,12,12),(0x12d105,12,45),(0x19d7af,12,51),(0x1a1b58,14,35),(0x23caf,14,36),(7664,14,45),(0x25169,14,49),(0x25798,14,52),(0x93855,14,54),(78202,14,55),(84482,15,35),(30786,17,51),(0x1dd0d,19,56),(0x2c71a,22,44),(0x1728f6,24,35),(0x1b08bc,24,36),(0x71992,24,54),(27531,25,29),(0x2aa60,26,46),(0x37376,29,35),(0x5a692,29,36),(0x3f400,29,44),(3598,29,46),(0x3774d,29,49),(0x23867,29,52),(54859,29,54),(0xa7985,29,55),(0x2014b,31,46),(0x54ba8,32,36),(0x3a8d9,32,44),(50124,33,44),(0x276ec,33,46),(0x342b2,33,52),(0x139b2e,34,44),(0xf2585,34,45),(0xab3ba,34,46),(0x70f52,34,48),(0x2158d3,34,53),(0x4676ee,34,54),(0x1eba9,34,56),(0x8351d,35,45),(0x399eb,35,51),(0x87af6,36,46),(0xec77a,36,53),(0x1ad361,36,56),(0x8cee9,43,45),(0x54427,43,51),(0x68063,43,52),(0x23f7c,44,46),(0x5d41c,44,47),(0x5e764,44,48),(51741,44,51),(0x2f69f,44,54),(0x2e45d,45,52),(0xcfe71,46,47),(0xd72bf,46,53),(0x681e2,47,48),(0x143e69,47,51),(0x450a9,47,53),(0xb31c2,47,56),(0x5e80e,48,52),(0x967fa,48,55),(0x48f1c,49,51),(4822,51,54),(0x8a627,51,56),(0x1c3f1,52,52),(0x2adbd,52,56),(0x77966,53,55),(0xee710,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(9675,![3,-3,-4,-2,0,-1,1,3,-1,1,-2,4,1]),(803,![29,-4,-29,26,16,2,-24,-7,19,-6,3,-16,-40]),(1008,![1,21,-18,-8,-17,-40,19,13,15,-19,34,-5,-2]),(1943,![36,-32,-13,-14,-27,40,2,1,-13,-9,12,3,2]),(881,![35,-6,-4,13,40,0,-25,-16,11,-12,-10,-10,5]),(59151,![2,-1,-3,-2,1,-3,2,0,0,4,-2,2,3]),(1908,![12,20,22,-40,2,5,8,-8,6,-5,-12,-5,-5])]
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
theorem conclusion : AffineWireTree.Solves t13531 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13531

namespace W113Vega13.C00.N13532
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13532
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13532.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x109a4884dea35ba,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0x5856f5091c2ca,0x1001010111120,[.raw 2 0x1f7755f 19 0xa36053302210220021a0218020d0f0f013802]⟩,⟨2,0x4eeb6a4711fada,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0xac451a9741d7ca,0x110101010021,[.raw 2 0x35dddfd 8 0x138020404013602]⟩,⟨2,0x4f8b1229457746,0x1001010200111,[.raw 2 0x1f77fd5 23 0x13102053805370a350a33052e0a230620021e021c1913]⟩,⟨2,0x3722349111796a,0x110101011002,[.raw 2 0x35ddd7f 6 0x13502013102]⟩,⟨2,0x440835b9bd28c0,0x100102111100,[.raw 2 0x37df55f 10 0x1360135012c06012b02]⟩,⟨2,0xc6cc6bac801fbe,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201360135012c06]⟩,⟨2,0x25ca507625cfcc,0x110101211000,[.raw 2 0x35ddd7f 23 0x53805370a350a33052e0a230620021e021c1913013102]⟩,⟨2,0x3f81ff09632c10,0x1001010101120,[.raw 2 0x1f7775f 8 0x136020138020404]⟩,⟨2,0x195f6e91ecc9e4,0x1001210101100,[.raw 2 0x1f7775f 10 0x1370202040138020404]⟩,⟨2,0xbd90f27ea2c7c6,0x110021000111,[.raw 2 0x35fdfd5 17 0x12d021e3705351e3301280a210c183c0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13532.length) := [(0x34d8dce67f2ee,10,40),(0x9e851d78d04ee6e,10,55),(0x7e8d2b7d769bac,11,26),(0xec1f55f459689c,13,14),(0x962d6c0f29d58,13,29),(0x49a05fefb0edc8,13,47),(0x124ce1746e2948c,13,55),(0x241fb93d86c38,14,15),(0x198450ba2bdd1c,14,16),(0x221670230bc4c8,14,25),(0x13ad4b51a4da4,14,40),(0x3c12c5093d682,14,41),(0x248b1d541e08df6,14,44),(0x4c249311661646,14,45),(0x19760d28e5ce784,14,51),(0xfe882c8a681c92,14,52),(0x28bfde3cec3fdbe,14,55),(0x213bb64c3cf2e4,15,22),(0x57fe6bc7339a80,15,24),(0x2544610269a880,15,43),(0x7d74b308d9a578,17,35),(0x898aaf65de4896,17,52),(0x37044628bf503c,18,29),(0x19210d7b6760688,18,35),(0x6ad7a13ba22f6e,21,46),(0xd31059d2b08488,22,35),(0x2544610269a880,22,44),(0x45fafdc614cf828,22,45),(0x12da20c72a2a04,22,46),(0x20fa40319c991b4,22,51),(0x5bb9c8a9af91dc,22,52),(0x2fbb26b142f8318,22,55),(0xf6e17bb2cc1724,22,56),(0x1eb30e2a3c1928,23,46),(0x10bae76b56247f6,23,51),(0x352a1aa64ca638,24,34),(0xe3a378e440bc,24,40),(0xa749eedbc5af06,24,46),(0x480ffb82507802,24,47),(0x15f8f824f830236,24,51),(0x3cd36057d873690,24,55),(0x45ec6cf6832d3c,25,29),(0x167ce5014cbd18,26,34),(0x5395a030cdcdc44,26,35),(0x1d30a07be064722,26,46),(0x1a4ecae44103bac,26,47),(0x9cbe7d165da202,26,52),(0x29038e6f102abae,29,44),(0x2af98b6f614b1ec,29,51),(0x18ed0dbedb84d66,29,53),(0x7578380cee7fe6,29,55),(0x909e235f68c354,29,56),(0x101789236fd6bd0,31,35),(0x10964884d510330,32,32),(0x7fe1851b1aedb4,32,34),(0x13552008289af02,32,44),(0x164aeda7e21e1d0,32,55),(0x2180dbf2490652c,32,56),(0xa8c3975e6d7d94,33,34),(0xd25ad2765722d8,33,46),(0x240e5f6849fb3a4,33,52),(0x25f19f0b24015be,33,56),(0x2996c33c197854,35,39),(0x11e2d5f1b807de,35,42),(0x2236951e729410,38,52),(0x7886f050499e0,39,45),(0x9e908ea9b95e3,40,43),(0x255efc4e947063,40,53),(0x1c1b05c8c99910,41,53),(0x5d2af286082540,43,43),(0x216646a38d7400,43,51),(0x138b33864cd18e,43,55),(0x68e66e8c58125f,43,56),(0x4277502e6c06078,44,54),(0x109127ae70945c4,47,51),(0xc29d5751b7ec1b,48,56),(0x1c6d8907fd184bc,52,54)]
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
theorem conclusion : AffineWireTree.Solves t13532 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13532

namespace W113Vega13.C00.N13535
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13535
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13535.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,84516,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304013602]⟩,⟨2,70972,0x1001010100112,[.raw 2 0x1f777d7 6 0x13102013502]⟩,⟨2,0x37c83,0x110101020001,[.raw 2 0x35ddffd 10 0x1360201370202020106]⟩,⟨2,52109,0x1001010121000,[.raw 2 0x1f7777f 19 0x137020a3605330531052c06210214020e0f0f]⟩,⟨2,50838,0x1001020111000,[.raw 2 0x1f7f57f 21 0x137023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x1c497,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,43628,0x110101020111,[.raw 2 0x35ddfd5 19 0xa3605330531052c06210214020e0f0f013702]⟩,⟨2,34499,0x1001120111000,[.raw 2 0x1f5f57f 28 0x1fa373230192f0229032701c8241e1d0a1b3218141202ac15012d02]⟩,⟨2,0x28b6f,0x110020001111,[.raw 2 0x35fff55 28 0x1380264374b36642c642b012a04276424141d1e1932180a1701c817]⟩,⟨2,21031,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,32980,0x100120111100,[.raw 2 0x37df55f 27 0x19381e371e2c14240a22041f041d021b0618021202102317012b02]⟩,⟨2,98314,0x110010001112,[.raw 2 0x35f7f57 10 0x13802012f012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13535.length) := [(1918,0,0),(2596,0,1),(3188,0,2),(3438,0,3),(4627,0,4),(3109,0,5),(2875,0,6),(3251,0,7),(2325,0,8),(2611,0,9),(2586,0,10),(2690,0,11),(2967,0,12),(1662,1,1),(4476,1,2),(3750,1,3),(2342,1,4),(4187,1,5),(3189,1,6),(3673,1,7),(2157,1,8),(2912,1,9),(3238,1,10),(3534,1,11),(2838,1,12),(0x13bcd9,1,14),(0x2589e4,1,44),(2066,2,2),(2235,2,3),(1573,2,4),(3543,2,5),(3429,2,6),(3095,2,7),(3471,2,8),(3688,2,9),(3832,2,10),(3954,2,11),(2432,2,12),(0x182a8f,2,36),(0x3462b,2,39),(0x42e82,2,49),(1171,3,3),(2937,3,4),(2374,3,5),(3484,3,6),(2796,3,7),(4680,3,8),(3842,3,9),(3681,3,10),(3308,3,11),(3387,3,12),(0x1f932,3,14),(0x93cf5,3,34),(0x19a621,3,55),(2816,4,4),(2011,4,5),(2780,4,6),(2786,4,7),(3536,4,8),(2909,4,9),(2641,4,10),(2211,4,11),(3410,4,12),(1586,5,5),(3514,5,6),(2926,5,7),(3935,5,8),(3834,5,9),(3728,5,10),(3823,5,11),(2922,5,12),(1632,6,6),(3206,6,7),(3173,6,8),(3281,6,9),(3283,6,10),(3429,6,11),(3394,6,12),(0x40a0b,6,51),(0x85a26,6,55),(1635,7,7),(3643,7,8),(3450,7,9),(3487,7,10),(3415,7,11),(3121,7,12),(1187,8,8),(2716,8,9),(2718,8,10),(2848,8,11),(3925,8,12),(1518,9,9),(3098,9,10),(3276,9,11),(3417,9,12),(0x1ef13f,9,35),(749,9,39),(0x31b09,9,51),(1625,10,10),(3450,10,11),(3224,10,12),(1755,11,11),(2983,11,12),(1960,12,12),(0x77250,12,56),(0x80f66,14,35),(0x580b3,14,47),(0x3c673,14,56),(0x29fee,17,35),(0x28ad3,17,51),(86265,18,20),(2218,18,32),(20693,18,46),(0x615d6,20,36),(1179,20,39),(29909,20,50),(0x15d3e5,22,36),(0x63577,22,44),(54670,22,49),(0x48264,22,50),(0x4e65a,22,56),(0x1a43e,24,35),(7050,24,39),(0x477a3,25,55),(99521,27,35),(0x4a393,29,35),(0x608af,29,36),(8891,29,39),(2337,29,42),(79853,29,44),(0x283de,29,51),(0x71417,29,54),(35604,31,46),(0xa8042,32,36),(24533,33,49),(0xacec2,35,44),(0x8f255,35,49),(0x357a5,35,56),(0xfedc3,36,43),(0x1461bd,36,46),(0x79d4d,36,55),(219,39,39),(12933,39,48),(25654,39,55),(32244,42,43),(0xe1338,43,43),(2111,43,47),(0xce0e9,43,49),(0x82266,43,51),(0xe1d67,43,54),(0xde7e6,43,55),(0x9a158,44,47),(0x9ca06,44,51),(0xb9df9,46,50),(48557,46,56),(0x16d423,47,51),(0x66051,47,54),(0xab968,47,55),(0xa4c6f,48,51),(0xc028d,48,55),(0x106565,49,51),(0x43263,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(54754,![0,3,2,1,3,-3,-1,-2,-1,0,-3,3,4]),(41704,![4,-2,1,3,-3,2,-1,-3,-2,1,2,4,1]),(142,![40,18,-32,-39,-1,-26,-3,-23,38,18,18,6,-7]),(440,![3,40,36,-22,-25,-4,-9,18,-20,-3,8,16,-39]),(574,![10,24,21,13,18,-29,-40,-2,-14,-1,-13,39,-2]),(1189,![24,-6,-29,11,-11,-5,1,-15,-11,1,40,21,-3]),(873,![6,-39,10,40,14,36,-12,0,-40,-20,-10,-6,10]),(22,![6,-16,-38,7,40,-32,-9,8,14,-6,-9,-21,16])]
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
theorem conclusion : AffineWireTree.Solves t13535 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13535

namespace W113Vega13.C00.N13536
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13536
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13536.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,90392,0x1001010100112,[.raw 2 0x1f777d7 6 0x13102013502]⟩,⟨2,67632,0x1001010121000,[.raw 2 0x1f7777f 19 0x137020a3605330531052c06210214020e0f0f]⟩,⟨2,1064,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13802013402]⟩,⟨2,0x31af7,0x1001102111000,[.raw 2 0x1f5f57f 8 0x138020304012d02]⟩,⟨2,0x254df,0x1001020111000,[.raw 2 0x1f7f57f 21 0x137023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,25328,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13802012d020304]⟩,⟨2,0x1d72f,0x110101020001,[.raw 2 0x35ddffd 10 0x1360201370202020106]⟩,⟨2,0x22685,0x2110010001111,[.raw 2 0x35f7f55 6 0x13402013802]⟩,⟨2,7943,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304013602]⟩,⟨2,98164,0x110101010002,[.raw 2 0x35dddff 8 0x136020131020304]⟩,⟨2,3369,0x110101020111,[.raw 2 0x35ddfd5 19 0xa3605330531052c06210214020e0f0f013702]⟩,⟨2,8942,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013802]⟩,⟨2,410,0x111021000011,[.raw 2 0x357dff5 14 0x132020138013701340130012c0a]⟩,⟨2,40867,0x110210001111,[.raw 2 0x35f7f55 8 0x130020b04013802]⟩,⟨2,38024,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13536.length) := [(16309,0,0),(32823,0,1),(32152,0,2),(32194,0,3),(32427,0,4),(32110,0,5),(32470,0,6),(32711,0,7),(32339,0,8),(32712,0,9),(32767,0,10),(32605,0,11),(32432,0,12),(16216,1,1),(32049,1,2),(32739,1,3),(33020,1,4),(32326,1,5),(32110,1,6),(32764,1,7),(32048,1,8),(32549,1,9),(32406,1,10),(32278,1,11),(32471,1,12),(0x123187,1,34),(0x3f602,1,44),(0x9c4aa,1,54),(16646,2,2),(33028,2,3),(32357,2,4),(33257,2,5),(32524,2,6),(32173,2,7),(32814,2,8),(32042,2,9),(32063,2,10),(32279,2,11),(32760,2,12),(30304,2,39),(15806,3,3),(31865,3,4),(32547,3,5),(33251,3,6),(31885,3,7),(33223,3,8),(32608,3,9),(32617,3,10),(33081,3,11),(32280,3,12),(0x2f5fb1,3,34),(0x1f8db2,3,44),(0x4fcf28,3,46),(0x63b40,3,49),(0xa1fe5,3,51),(0x24f316,3,55),(0xcca15,3,56),(16026,4,4),(31985,4,5),(32803,4,6),(32570,4,7),(32621,4,8),(32764,4,9),(32918,4,10),(32860,4,11),(32383,4,12),(16475,5,5),(32804,5,6),(32162,5,7),(32941,5,8),(32221,5,9),(32397,5,10),(32585,5,11),(32613,5,12),(16048,6,6),(32691,6,7),(32246,6,8),(32249,6,9),(32233,6,10),(32081,6,11),(32716,6,12),(0x6142e,6,55),(16199,7,7),(32533,7,8),(32787,7,9),(32648,7,10),(32774,7,11),(32215,7,12),(16209,8,8),(32131,8,9),(32216,8,10),(32151,8,11),(32738,8,12),(16304,9,9),(32601,9,10),(32406,9,11),(32456,9,12),(0x57c62,9,52),(16204,10,10),(32344,10,11),(32423,10,12),(16067,11,11),(32657,11,12),(0x9491c,11,22),(16207,12,12),(0x18ef5,12,55),(0x44ca3,14,35),(4155,17,44),(27197,17,49),(0xc5ef2,17,51),(29820,17,52),(11162,20,35),(81356,20,36),(0x49775,22,36),(0x57511,22,49),(0x69ae1,22,50),(0x22499,22,51),(31479,22,52),(0xcbbf3,24,35),(0x7163a,29,35),(0xce3c2,29,36),(0x44b45,29,44),(71785,29,45),(0x401a1,29,49),(0x42957,29,54),(10363,32,39),(6476,32,51),(64900,32,52),(0x3eb07,33,49),(0x3f13a,34,34),(0xbb386,34,36),(10887,34,39),(0x32ab8,34,46),(0x5d988,34,48),(24843,34,52),(2002,35,39),(0x3f5a5,35,46),(0x297210,35,47),(0x62489,35,51),(0x82b9c,35,52),(0xb77c2,35,55),(0x1c2e5a,36,48),(0x275ba8,36,55),(14672,39,44),(23795,39,45),(28138,39,48),(13438,39,51),(33262,39,54),(2903,39,55),(0x18852,43,49),(0x36e9a,43,50),(0x69b7f,44,47),(0x103320,46,47),(0x23f77,47,51),(0xf05b8,48,55),(0xd8706,49,51),(0x124045,49,55),(0x8dcce,49,56),(14624,55,55),(0x143dc8,55,56),(0x6290b,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(59159,![2,-4,-3,-1,-3,3,0,1,1,0,3,-1,-3]),(92476,![1,-1,-1,1,0,1,-2,-3,-1,1,2,4,3]),(84402,![0,0,3,-1,0,1,-1,1,-4,0,0,3,-3]),(2961,![18,17,-40,-16,15,-32,-8,18,-21,19,15,4,-10]),(461,![18,-17,-10,-20,40,13,3,-32,12,6,-28,2,-19]),(1256,![7,-18,-9,40,24,10,-27,16,-22,-10,-13,-24,10])]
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
theorem conclusion : AffineWireTree.Solves t13536 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13536

namespace W113Vega13.C00.N13539
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13539
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13539.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,65039,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,67308,0x110101020001,[.raw 2 0x35ddffd 10 0x1360201330203020206]⟩,⟨2,21012,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,49012,0x1011010201011,[.raw 2 0x1d77f75 10 0x12b0222020306012c02]⟩,⟨2,0x2ff61,0x110101000121,[.raw 2 0x35ddfdd 8 0x137020133020304]⟩,⟨2,30731,0x110101021101,[.raw 2 0x35ddf5d 8 0x135020204013302]⟩,⟨2,33837,0x1001010100112,[.raw 2 0x1f777d7 6 0x13102013502]⟩,⟨2,0x1c004,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304013602]⟩,⟨2,5089,0x110101010002,[.raw 2 0x35dddff 8 0x136020131020304]⟩,⟨2,0x1ecc5,0x110101011002,[.raw 2 0x35ddd7f 6 0x13502013102]⟩,⟨2,0x46f7a,0x110010000112,[.raw 2 0x35f7fd7 8 0x13902012f020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13539.length) := [(6005,0,0),(12295,0,1),(11903,0,2),(12321,0,3),(12708,0,4),(12140,0,5),(12187,0,6),(13067,0,7),(11701,0,8),(11978,0,9),(12462,0,10),(11483,0,11),(13030,0,12),(6186,1,1),(11708,1,2),(12275,1,3),(12391,1,4),(12241,1,5),(12414,1,6),(12613,1,7),(12354,1,8),(12442,1,9),(12389,1,10),(11837,1,11),(12140,1,12),(6522,2,2),(12295,2,3),(11193,2,4),(12956,2,5),(12278,2,6),(11759,2,7),(13267,2,8),(12102,2,9),(12577,2,10),(13175,2,11),(10954,2,12),(0x25638,2,39),(0x8c37b,2,51),(0x12c40f,2,57),(0x120003,3,3),(12291,3,4),(12277,3,5),(12278,3,6),(12252,3,7),(12244,3,8),(12283,3,9),(12276,3,10),(12313,3,11),(12259,3,12),(0xeeae2,3,24),(0x94914f,3,35),(0x28eae5,3,46),(0xe1c26,3,47),(0xe5557,3,56),(6274,4,4),(12269,4,5),(12521,4,6),(12133,4,7),(12446,4,8),(13022,4,9),(12082,4,10),(11969,4,11),(12418,4,12),(6095,5,5),(12093,5,6),(12283,5,7),(11957,5,8),(11833,5,9),(12316,5,10),(12510,5,11),(12511,5,12),(6117,6,6),(12556,6,7),(12024,6,8),(12121,6,9),(12287,6,10),(12028,6,11),(12509,6,12),(5631,7,7),(12560,7,8),(13321,7,9),(11784,7,10),(12839,7,11),(12325,7,12),(6166,8,8),(11624,8,9),(12311,8,10),(12397,8,11),(11976,8,12),(5842,9,9),(12483,9,10),(11314,9,11),(12734,9,12),(0x2a3b2a,9,36),(6039,10,10),(12748,10,11),(12367,10,12),(6138,11,11),(11750,11,12),(6286,12,12),(0x5bf7c,14,51),(14782,17,39),(0x43477,17,46),(0x8cb3f,17,51),(0x7f796,17,57),(0x1eefc,18,29),(0x5acf9,18,35),(36587,20,23),(0x3ddc4,20,36),(4420,20,39),(64721,20,50),(0x237c5,20,57),(0x24f62,21,51),(2161,22,39),(0x30499,22,51),(0xab24c,22,57),(41122,23,29),(94624,23,35),(58531,23,47),(0x75685,24,35),(66866,24,36),(3520,24,39),(0x48c74,24,48),(0x290e9,24,55),(73568,25,46),(0x32b18,25,47),(0x28dd5,26,51),(91837,27,51),(1035,29,39),(0x2c5ab,29,46),(20239,30,51),(0x5445b,31,46),(0xe08ee,32,36),(15849,32,39),(0x84008,32,50),(13430,33,39),(0xc3dee,33,57),(0x32006,35,35),(0xc2098,35,43),(0x8f9b1,35,47),(0x11cfc9,35,49),(0x4a195,35,50),(2393,35,51),(0x2c3d3,35,56),(0x3ee01c,36,43),(0x40226,36,46),(61790,39,43),(17505,39,46),(40940,39,47),(27629,40,43),(0x20ce06,43,50),(0xaf5ef,43,56),(0x51727,43,57),(0x8ef06,44,46),(19811,44,47),(0x4a3cb,44,51),(0x109ed4,45,51),(0x1b38b4,46,47),(0x89f3d,46,48),(0xc6629,46,55),(0xe88d9,47,50),(65392,49,51),(0xbcce7,50,55),(51632,51,55),(0xb570b,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(44859,![0,3,4,0,1,-3,-1,-2,-2,1,-2,3,4]),(26,![0,30,40,0,12,-28,-6,-21,-19,6,-24,25,39]),(515,![25,-37,2,0,-29,37,-5,-12,-40,-19,18,12,40]),(672,![25,2,-19,0,-18,12,12,-40,21,38,-13,26,-10]),(3538,![20,10,-40,0,21,-9,6,8,-18,17,-5,-24,26])]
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
theorem conclusion : AffineWireTree.Solves t13539 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13539

namespace W113Vega13.C00.N13541
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13541
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13541.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x613ad6c0053dfeb84fd918,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201390138012c06]⟩,⟨2,0x91b1f4e22af2798674f0d0,0x110101020001,[.raw 2 0x35ddffd 12 0x13602013901380133020208]⟩,⟨2,0x489a568621387dc489a804,0x110101010002,[.raw 2 0x35dddff 10 0x1360201390138013106]⟩,⟨2,0x68120b5ca0f186832375c0,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013902]⟩,⟨2,0x4d6adf215d143b7e2f8670,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13902012d02]⟩,⟨2,0x1dac5ef6ae5f5f1d6fc076,0x110010002111,[.raw 2 0x35f7fd5 6 0x13802013902]⟩,⟨2,0x42bd4990d57ebdf69a1c84,0x110101000121,[.raw 2 0x35ddfdd 10 0x1370201390138013306]⟩,⟨2,0x52e140728d4b82e12b7590,0x110010001121,[.raw 2 0x35f7f5d 10 0x1380201390137013306]⟩,⟨2,0x8c21397961ce8a3e2fb8,0x100102111100,[.raw 2 0x37df55f 10 0x1390138012c06012b02]⟩,⟨2,0x2cb5b6ea077db9ef86c8d6,0x1001010111020,[.raw 2 0x1f7757f 10 0x1390138013306013702]⟩,⟨2,0x34b64b753e02d448f3990,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x9a9a249174043824cafd04,0x101001020011,[.raw 2 0x377dff5 29 0x13a020a3605340a330a300a2e0a240a230420081802160415020f1919]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13541.length) := [(0x15bd9b86b8c6171f9bceb8,14,14),(0x1d50b3bd1cb4fd4c7fd6b4,14,24),(0x5984195d953ab4102c5e82,14,49),(0x97280fbc3935d37df25134,14,51),(0x34f7187399f386415f7ec4,15,44),(0x1177e3ce84e5177861f9b0,18,34),(0x420b2ee8515f6874dec0898,18,35),(0x213756603805b0c4a06e08e,18,46),(0xf5c9ac143b0730232d182c,18,47),(0x1a8fbb76a5c9e7ebd188590,18,51),(0x3fde1555326d681eb83220,19,35),(0x112b813bac85f3ce58e1c26,19,58),(0xceb862c9fd270edd00bdb4,20,44),(0xfd30a3710ba806363cab8,21,24),(0xe5f0d9c9c0542dfac175c0,21,50),(0xad6f1846c19cb7a70f22c2,21,51),(0x9bcc463cd5ac247188a4d4,21,56),(0x3234c75307a74fabc3ad18,22,36),(0x4cd41c12e6cc4efc9f096,22,39),(0xccb04bc6a47e1882beb94,22,40),(0xcd09e66f45c383ba4ffb90,22,44),(0x1ac3c7a1ab272fb1d3ec8,22,51),(0x657bd5e8f782c47a4f12ae,23,51),(0x1929177bd97a5d8a76ab2c,24,25),(0x8d4cb5427aaaf369f26aa,24,38),(0xa9387d4c7770ee6a7cd296,24,43),(0xc8e5dbb29bc551510f8bce,24,44),(0x939b98e8ac3ef7c46ef8e,24,45),(0x2384ff143348bd82e81b34,24,46),(0x379e627cf48d6b9ab7fccc,25,56),(0x4f87b24ce8ca346d52fdfc,25,58),(0x6c86d93d127513307a1050,26,35),(0x7582d3328db76361bb0c58,26,56),(0x6adece8380a1a1d102e5dc,26,58),(0x70aca8a35d562035d4f9e6,27,43),(0x6f26623d69dfa8f2f99da8,27,44),(0x40a9fd332da5e8ce5b5158,28,35),(0x9a19a7e51bec40a2d13e0,28,58),(0x170eb150f68e6c5cdca56d4,29,36),(0x65a91ed88b3dbce2d76766,29,43),(0x15efa2c15b93a55df06bfb6,29,44),(0x2786ffdeaecc7909e792,30,58),(0x888ad202f48ff7c4062ce0,31,51),(0xe33f94b59645c66f81856,31,54),(0x7042dc83b96fa75fe67ec,32,39),(0xa4ae154b01566d1faca2a,32,40),(0xbec92bbb4a23440a525cf8,32,44),(0x169c5ca2365f0c148b7614,32,56),(0xcc67ad9e415ae46568e82,33,44),(0x327dbe90d062226fd6edd6,33,50),(0xbedee77ee283b9b0b00a2,33,54),(0x10c5855388765546549d9d4,33,56),(0x11337b334c87595284ef258,33,58),(0x2919c0b418386bd6ed881c,35,40),(0xcd456b4630d9a2458cc42,35,42),(0x214260520abc5ad236999e,36,38),(0xcc38ab8a7ce58c9b8c387,39,46),(0x13811769d92efdb9ddd013,39,47),(0xb593d0f8aab9eac5edc92,39,48),(0x39299dd64d10555a8a1d6,39,51),(0x2e086ca5297fc843ed402f,39,55),(0x6dd469dc6a179bc70eb3d,39,57),(0x215a345d4c53901759e69d,39,58),(0x233ac36cdfc9adb8ff3d11,40,43),(0x483ad3060f562b2472fcc,40,46),(0x408d21c0d8e60a413757c,40,47),(0x34cdd05b03a93914544633,40,48),(0xaf6ac1fab4ae3082599f1,40,54),(0x4cb10f8b897cd97a7caf4,40,55),(0xa0bf78f0949c1f881e1b6,41,43),(0x13300fc2fbce1847f911dd,42,46),(0xb034694c08d8b18de311,42,49),(0x1086e0d9bca8b36d4de12b,42,54),(0x1a437b087f4d22ec167acb,42,55),(0xd90929ba9a9458999df101,43,43),(0x1457bc5eb92d261ff8b6287,48,50),(0x2e82a13053cedaa5701e592,49,51),(0x137817c15defb8f8503a30f,52,52),(0x2d509a2000eb6d5aa31427d,54,54),(0x7d905c0197c7fda2c897ca,58,58)]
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
theorem conclusion : AffineWireTree.Solves t13541 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13541

namespace W113Vega13.C00.N13543
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13543
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13543.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1a87a,0x110101000211,[.raw 2 0x35ddff5 8 0x13702013b020304]⟩,⟨2,0x27ddd,0x110010002111,[.raw 2 0x35f7fd5 6 0x13802013902]⟩,⟨2,30037,0x110020001111,[.raw 2 0x35fff55 12 0x13802013b01390132022408]⟩,⟨2,38089,0x1001010111200,[.raw 2 0x1f7757f 8 0x13b020304013702]⟩,⟨2,0x27923,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13902012d02]⟩,⟨2,0x1ba77,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1f6d1,0x110101020001,[.raw 2 0x35ddffd 10 0x1360201330203020206]⟩,⟨2,61748,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013902]⟩,⟨2,24057,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304013602]⟩,⟨2,9595,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x272b8,0x110101010002,[.raw 2 0x35dddff 8 0x136020131020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13543.length) := [(668,0,0),(1370,0,1),(1423,0,2),(1426,0,3),(1417,0,4),(1318,0,5),(1521,0,6),(1387,0,7),(1331,0,8),(1228,0,9),(1374,0,10),(1267,0,11),(1220,0,12),(303,1,1),(698,1,2),(1315,1,3),(1163,1,4),(1917,1,5),(1211,1,6),(1728,1,7),(1831,1,8),(1296,1,9),(2034,1,10),(727,1,11),(471,1,12),(0x265efb,1,35),(0xf80dc,1,46),(0x1172db,1,59),(354,2,2),(1294,2,3),(1112,2,4),(1931,2,5),(1074,2,6),(1772,2,7),(1740,2,8),(1328,2,9),(2028,2,10),(745,2,11),(536,2,12),(652,3,3),(1379,3,4),(1372,3,5),(1275,3,6),(1346,3,7),(1370,3,8),(1359,3,9),(1383,3,10),(1332,3,11),(1328,3,12),(87083,3,59),(629,4,4),(1589,4,5),(1172,4,6),(1442,4,7),(1435,4,8),(1408,4,9),(1639,4,10),(1206,4,11),(1105,4,12),(417,5,5),(1559,5,6),(951,5,7),(1010,5,8),(1405,5,9),(724,5,10),(1914,5,11),(2142,5,12),(485,6,6),(1444,6,7),(1443,6,8),(1486,6,9),(1573,6,10),(1298,6,11),(1255,6,12),(397,7,7),(1238,7,8),(1498,7,9),(906,7,10),(2023,7,11),(2150,7,12),(518,8,8),(1372,8,9),(916,8,10),(1657,8,11),(1864,8,12),(656,9,9),(1352,9,10),(1190,9,11),(1217,9,12),(0x4eea1,9,51),(302,10,10),(1965,10,11),(2251,10,12),(240,11,11),(314,11,12),(16837,11,29),(7,12,12),(0xa8b91,12,56),(0x3946a,14,51),(85813,14,55),(0x2ea37,14,56),(3894,17,51),(9340,18,22),(0x301ef,18,29),(0xfb745,18,35),(0x1a676,18,51),(8869,21,51),(0x5a93d,22,36),(7022,22,39),(0x6990f,22,50),(78435,22,51),(33265,23,51),(0x20fe2,25,51),(89392,25,56),(0x55f8e,26,51),(0x61f75,27,51),(0x9bda3,29,36),(0xdfe97,29,44),(0x30906,29,50),(21934,29,54),(0x6c517,29,56),(0x52e16,32,36),(12269,32,39),(0x6671a,32,44),(4465,33,39),(9912,33,50),(88573,33,51),(0x8d9c3,33,56),(42027,34,43),(54197,35,35),(0x11c8fa,35,36),(37079,35,39),(0x29a4ba,35,47),(0x6fb06,35,49),(0x32c63,35,52),(0xceaa0,35,55),(0x2098e4,35,56),(0x192c40,36,46),(0x27e972,36,48),(33652,39,46),(3281,39,48),(20291,39,55),(18889,39,57),(34797,39,59),(0x3497b,43,44),(0xf8eeb,43,50),(0x16f327,43,54),(63457,44,46),(0x80360,44,48),(62183,44,55),(0x1f7be,44,59),(0x1ce3d3,46,47),(0x1aec7,46,48),(75370,46,49),(0xd16b6,46,50),(46264,46,55),(0x5bcd0,46,57),(81130,47,47),(0x774b1,47,56),(0x108f47,48,50),(0x14a0cc,50,55),(0x25242,50,59),(0x44dda,51,57),(10389,54,54),(0x734e4,55,56),(0x3a2d1,56,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(11572,![0,3,3,0,1,-2,1,-2,-2,0,-3,3,4]),(677,![1,28,27,1,9,-25,7,-22,-16,3,-29,30,40]),(216,![23,-11,-20,-9,-16,11,-40,-24,15,23,14,26,19]),(54870,![2,2,-1,-4,-1,-1,2,0,0,-1,1,-1,1]),(1026,![16,30,2,2,-7,3,-40,37,-35,3,-2,-15,3])]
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
theorem conclusion : AffineWireTree.Solves t13543 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13543

namespace W113Vega13.C00.N13545
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13545
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13545.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1b8af,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201390138012c06]⟩,⟨2,36675,0x110101000121,[.raw 2 0x35ddfdd 10 0x1370201390138013306]⟩,⟨2,38303,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b02013c022204]⟩,⟨2,0x380e5,0x110101020001,[.raw 2 0x35ddffd 14 0x13602013c01390138013301310a]⟩,⟨2,0x37451,0x110010002111,[.raw 2 0x35f7fd5 6 0x13802013902]⟩,⟨2,0x199a7,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13902012d02]⟩,⟨2,91959,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013902]⟩,⟨2,43085,0x110101021100,[.raw 2 0x35ddf5f 21 0x13c021e381e363c331e311e2f01290a1a0c197311]⟩,⟨2,0x1c64e,0x110101010002,[.raw 2 0x35dddff 10 0x1360201390138013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13545.length) := [(6131,0,0),(14244,0,1),(14735,0,2),(13340,0,3),(13027,0,4),(13417,0,5),(14181,0,6),(13290,0,7),(15273,0,8),(14291,0,9),(13542,0,10),(13867,0,11),(14846,0,12),(6658,1,1),(13822,1,2),(14601,1,3),(14287,1,4),(14142,1,5),(13697,1,6),(13399,1,7),(13159,1,8),(14205,1,9),(13072,1,10),(14029,1,11),(13589,1,12),(6416,2,2),(14592,2,3),(14038,2,4),(13261,2,5),(13650,2,6),(13713,2,7),(13062,2,8),(14146,2,9),(13974,2,10),(13928,2,11),(14060,2,12),(6004,3,3),(13467,3,4),(13561,3,5),(13381,3,6),(13859,3,7),(14081,3,8),(12621,3,9),(14205,3,10),(14571,3,11),(14362,3,12),(6603,4,4),(13210,4,5),(14024,4,6),(13499,4,7),(14643,4,8),(14063,4,9),(13987,4,10),(13926,4,11),(14739,4,12),(6573,5,5),(14028,5,6),(14326,5,7),(14428,5,8),(13864,5,9),(14540,5,10),(13072,5,11),(13933,5,12),(6769,6,6),(13987,6,7),(13361,6,8),(13197,6,9),(13929,6,10),(13864,6,11),(13359,6,12),(7012,7,7),(14217,7,8),(13875,7,9),(13909,7,10),(13043,7,11),(13211,7,12),(6126,8,8),(13059,8,9),(13851,8,10),(13771,8,11),(12389,8,12),(6271,9,9),(13981,9,10),(14747,9,11),(13763,9,12),(6694,10,10),(13123,10,11),(12859,10,12),(7176,11,11),(14953,11,12),(72292,11,22),(0x58a6e,11,29),(0x42b4e4,11,35),(0x120a0b,11,48),(0x8809a,11,60),(6907,12,12),(36474,14,43),(0x97363,14,51),(2482,18,22),(83805,18,29),(0x86f7c,18,35),(0xf0dd9,22,36),(0x2e043,22,44),(0x89c25,22,50),(0x2d61e,24,43),(0x1dc29,24,46),(0x12cfe4,24,51),(0x46583,24,59),(59020,24,60),(0xa1623,25,51),(0x40de4,25,56),(12900,26,56),(68323,27,51),(0x2cf4e,29,36),(0xde3ac,29,44),(79693,29,46),(54685,29,50),(97906,29,51),(0x8daef,29,56),(51584,32,36),(0x882e6,33,56),(0x35817,34,44),(0x1c236,34,46),(0x88705,34,59),(0xba89e,35,47),(0x81b80,35,49),(0x6ca45,35,56),(0x128de3,35,59),(0x7b645,36,48),(0xda240,36,51),(0x8d956,36,54),(0x1430be,36,55),(0x1bbe80,36,60),(11793,39,47),(44315,39,55),(358,39,57),(53562,39,60),(0x15ad5a,43,50),(0x124431,43,54),(0x59742,43,56),(36201,44,47),(0x6c1d4,44,48),(0x101e30,44,51),(0x12c331,44,60),(0xda358,46,47),(0x24f73,46,48),(0x61c45,46,49),(0x57feb,46,50),(73819,46,57),(0xc177c,46,59),(0xe86a3,47,50),(0x3a1a8,47,59),(0x451c3,48,50),(0x6b1ef,48,54),(0xe2e6b,48,56),(0x134eff,49,51),(0x15f57a,49,56),(0x592d3,50,51),(0x1d582e,50,55),(0xc2a36,50,60),(0x81cd9,51,54),(0x863ef,51,56),(0x2b9efe,51,59),(0x7f129,54,54),(0x313da,54,58),(0xc1dcb,54,59),(0x2e586,56,56),(0x2c7ac,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1164,![12,14,14,9,11,-19,-7,-26,-15,12,-22,40,39]),(472,![1,10,25,0,20,-40,7,25,-2,1,-19,-14,-18]),(408,![37,-16,-15,18,24,14,-9,3,-40,-8,-7,6,-27]),(459,![6,14,10,-40,1,1,-13,8,-9,-37,13,18,-2]),(795,![21,18,-40,6,-9,-35,1,13,-5,3,31,-7,17])]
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
theorem conclusion : AffineWireTree.Solves t13545 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13545

namespace W113Vega13.C00.N13546
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13546
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13546.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x3193f072c5d9545edc6ca,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201390138012c06]⟩,⟨2,0x1e2e4542c6e837228aaca,0x110201000111,[.raw 2 0x35fdfd5 21 0x137020a3c053b053505330532052e022008180f11]⟩,⟨2,0x5207d7871e856483e2768,0x110101020001,[.raw 2 0x35ddffd 12 0x13602013901380133020208]⟩,⟨2,0x751f28308dad7f78528c6,0x110101010002,[.raw 2 0x35dddff 10 0x1360201390138013106]⟩,⟨2,0x1d31126f599720341b534,0x1011010201011,[.raw 2 0x1d77f75 25 0xa3c053b053a05390a380a33052e052b041c06161915012c02]⟩,⟨2,0x2f5ddb93bb86602d6def4,0x1011010200011,[.raw 2 0x1d77ff5 12 0x13c020a0401390138012c06]⟩,⟨2,0x2a840e1becc5bad2e6af6,0x1001010101112,[.raw 2 0x1f77757 10 0x1390138013106013602]⟩,⟨2,0x26b252993c1485967480c,0x110021000111,[.raw 2 0x35fdfd5 21 0x12d020a3c053b053505330532052e022008180f11]⟩,⟨2,0x37a4e666fa34b7b864424,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013902]⟩,⟨2,0xdb62517185c9aa7abd18,0x100101211100,[.raw 2 0x37ddd5f 12 0x1390138012c06013c020a04]⟩,⟨2,0x320177c1a7602a387c926,0x210010001111,[.raw 2 0x3df7f55 12 0x13802013c012e012c020908]⟩,⟨2,0x1a00f3c0b5287f7c1d01c,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13902012d02]⟩,⟨2,0x4f86c5b80cd6103b76520,0x1001210111000,[.raw 2 0x1f7757f 21 0xa3c053b053505330532052e022008180f11013702]⟩,⟨2,0x1a0f38e91f05e22fd065c,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013c02]⟩,⟨2,0xb505354a5cd6cb391168,0x1001010110120,[.raw 2 0x1f775df 8 0x133020204013b02]⟩,⟨2,0x1e95f057677facaf115f0,0x100120111100,[.raw 2 0x37df55f 25 0xa3c053b0f38053505330532052e0f2c022008180f15012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13546.length) := [(0x24c00760405a57cc0c872,13,46),(0x12a4fb08a1cbfe7be2681c,13,59),(0x2bb05c4a38151b834fe70,14,14),(0xda3996b01462d2cfb6ac,14,46),(0x14bae0a84ab6fd779f4e84,14,51),(0x5a0f793c59b62e405eebe,14,56),(0x1f0ee3d73ba713a40e1e,14,59),(0x338689f68e0a503e414c2,15,56),(0x6787e786f0e407123100,15,59),(0xc15e75ba7572d06776758,17,17),(0x39def9cc97a2d0ddc10bc,17,44),(0x17157e6a4ab3a3550f28a8,17,51),(0x7dbc70f157906255efde4,17,56),(0x168b569d7f0e008eb6f394,18,35),(0x7d5fe8e9d13ffde93aaa4,19,46),(0x9755f35237b81179af0a2,19,51),(0x17587ffb214064f79d208,20,54),(0x3cedbb08f1246233c9434,21,35),(0x486b5fec3e4c4459bb508,22,35),(0x4cd62d24bd0d786c01152,22,44),(0x6394e8f86b7ae1f0e3494,22,50),(0xaf9d8bb47ecb5f17c6cf2,22,59),(0x1e865c7df42a43fc311c52,22,60),(0xde3e4b5cde5c9ac9772cc,23,35),(0x338689f68e0a503e414c2,23,46),(0x47ee9211e5601c5e585b2,23,51),(0x2008fdea4afbcc8f673a0,24,24),(0xa9d0e5d7f0c608cf3d64,24,29),(0x4d10f38ccaa3f98f0ac,24,32),(0x813303867abc12e4fa92,24,39),(0xe5965d2a861c7505cec0,24,40),(0x23de6b96b27fc0eb767e0,24,50),(0x11a21a35ffb36529d281d4,24,51),(0x16af5d043b7bc1d96d460,25,43),(0x2a54a2525ce846dfc3ae4,26,46),(0xcd87c50c9d14dfe353da8,26,51),(0x14b5c0c5c7347c459455c6,26,56),(0x1036a205b1184c84f264ac,26,60),(0x25a5673a1692c97d2fb8c,27,51),(0x10d0d97d042ae80855201a,28,54),(0x3916c52b40f4402995018,29,29),(0xd6f20c007d864e928e200,29,36),(0x391dfa3c84e998b40174,29,42),(0x181a264cf67404720ed856,29,44),(0x233fe6ebe39f791ead73c,29,46),(0x17292122e0cfd08446490,29,54),(0x130a3577036b098531a79c,29,60),(0x5470efb1eaa615f375e76,31,46),(0x16a96aa36e7c2433de8a4,31,51),(0x16af5d043b7bc1d96d460,31,56),(0x3d2f332bafa05e888dac,32,32),(0x12d03787dca1c2ac9cd8a,32,39),(0x98e26c70e802ad20f9e46,32,58),(0x119cc28c47167f5ee9df76,33,56),(0x24c9e31722f407b1d684a,33,60),(0x35d7557c8760e1dd98f4,38,48),(0x30586cd49cf7c6f8eca22,38,56),(0x21f6565ad9db87fad4a84,38,60),(0x117a5b4bca969385bd6cb,39,43),(0xcca475df7bebc886db65,39,48),(0x142da3023930e9bd147b,39,51),(0x12a3812a0ffadb53c0eeb,39,54),(0xf164f76f4b5d6667c72c,39,55),(0x600c1cc6dab709c1b6e2,39,58),(0x1c34ac97896ba60ea2088,40,43),(0x388dc49f4b1dc7f755f8,40,56),(0x48a7012766329ed16ebb,41,43),(0x3261fbb939de72571623,42,51),(0x1813fb27aa99ea74f88ad,42,56),(0xc4cb7ad195ecc15124b63,43,43),(0x291ade05cf2f109820fef8,46,47),(0x41457d808f0c90e574c0c,46,48),(0x16d5e258074c22f9d08ea5,48,51),(0xe8523f7aac5683db0c466,48,54),(0x98c1d0c92fc28b8b47a06,48,58),(0x368673a9a440fd047afd3,54,59)]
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
theorem conclusion : AffineWireTree.Solves t13546 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13546

namespace W113Vega13.C00.N13550
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13550
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13550.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,38708,0x110101000121,[.raw 2 0x35ddfdd 8 0x137020133020304]⟩,⟨2,0x1baaf,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020138020304]⟩,⟨2,0x3aefa,0x110101020001,[.raw 2 0x35ddffd 10 0x1360201330203020206]⟩,⟨2,0x27c76,0x1001102111000,[.raw 2 0x1f5f57f 8 0x138020304012d02]⟩,⟨2,0x2922c,0x2110010001111,[.raw 2 0x35f7f55 6 0x13402013802]⟩,⟨2,12074,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,41494,0x110101011002,[.raw 2 0x35ddd7f 6 0x13502013102]⟩,⟨2,5583,0x110101021100,[.raw 2 0x35ddf5f 27 0x13a020f360534193305320a310530052f0a22041a041902122817]⟩,⟨2,7264,0x1001010100112,[.raw 2 0x1f777d7 6 0x13102013502]⟩,⟨2,35901,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304013602]⟩,⟨2,68826,0x1101001020011,[.raw 2 0x177dff5 21 0x13b0205390a3605330a30052b1423042006180f11]⟩,⟨2,66204,0x1101001010021,[.raw 2 0x177ddfd 12 0x13b02013901380130022308]⟩,⟨2,37791,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13550.length) := [(2937,0,0),(5288,0,1),(4597,0,2),(5263,0,3),(5288,0,4),(5358,0,5),(5405,0,6),(5453,0,7),(5392,0,8),(5446,0,9),(5897,0,10),(5021,0,11),(5494,0,12),(2836,1,1),(5851,1,2),(5223,1,3),(5452,1,4),(4943,1,5),(5275,1,6),(5787,1,7),(5239,1,8),(5234,1,9),(5427,1,10),(5393,1,11),(5152,1,12),(3545,2,2),(5222,2,3),(5263,2,4),(5160,2,5),(5530,2,6),(5750,2,7),(5333,2,8),(5290,2,9),(4722,2,10),(5708,2,11),(4721,2,12),(2547,3,3),(4961,3,4),(6130,3,5),(5686,3,6),(4380,3,7),(5491,3,8),(5664,3,9),(5472,3,10),(6068,3,11),(5665,3,12),(0x62f52,3,54),(0x238866,3,56),(3000,4,4),(5425,4,5),(5861,4,6),(4951,4,7),(5661,4,8),(5742,4,9),(4453,4,10),(5335,4,11),(5166,4,12),(2862,5,5),(5051,5,6),(5552,5,7),(5765,5,8),(5171,5,9),(5404,5,10),(4930,5,11),(5448,5,12),(2519,6,6),(5688,6,7),(5465,6,8),(4965,6,9),(5204,6,10),(5276,6,11),(5315,6,12),(2945,7,7),(4861,7,8),(6202,7,9),(5082,7,10),(5020,7,11),(5213,7,12),(2715,8,8),(5684,8,9),(4776,8,10),(5464,8,11),(5557,8,12),(2551,9,9),(5183,9,10),(4507,9,11),(5187,9,12),(3495,10,10),(5968,10,11),(6017,10,12),(3142,11,11),(5525,11,12),(0x593dc3,11,35),(0x4f6c41,11,48),(0x27bce6,11,58),(2918,12,12),(0x1d3b9,14,35),(0x1d5e0,14,48),(0x38d0e,14,57),(0xfb627,18,35),(0x633a1,18,51),(0x2160b,22,44),(0x3292c,22,50),(56897,23,51),(0x101952,24,35),(79297,24,54),(0x37ccd,24,59),(0xab0c5,29,36),(2820,29,39),(5302,29,40),(0x33aeb,29,44),(0x37ea6,29,45),(27571,29,49),(0x21189,29,50),(0x198d1,29,52),(0x2e792,31,35),(0x6f031,31,51),(0x62be8,34,35),(59691,34,43),(0x3beaa,34,46),(0x56acb,34,59),(12942,35,42),(0xe2f72,35,49),(0x12604c,35,50),(72974,35,52),(0xba9d3,35,54),(0x40a57,35,57),(71409,36,51),(0x1c58a4,36,58),(16680,39,48),(27625,40,48),(0x2acb0,43,54),(0x6f8d4,44,48),(0x25638,44,51),(0x312c9,44,56),(0x8de00,44,58),(0x19076,45,48),(0x112953,46,47),(75780,47,59),(40323,48,51),(88831,48,52),(0x1953c2,49,51),(63887,49,54),(0x4b6e3,49,57),(0x27abe,49,59),(0xfdf54,50,54),(0x751a3,50,55),(0x1496b7,50,58),(0x5b464,50,59),(0x2a14e,51,54),(0xc1d42,51,59),(0x3e780,54,59),(0x3117b,56,57),(0x326ca,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(3081,![0,1,-1,0,-3,2,-2,-4,2,-1,2,2,3]),(2422,![4,-1,-2,3,3,-3,-3,2,-3,-4,3,0,2]),(154,![1,12,21,25,10,-16,-8,2,-40,4,-4,34,6]),(164,![14,-9,-40,19,-11,3,-3,-16,-2,-2,35,6,26]),(920,![11,-15,-26,6,14,15,5,5,16,16,-23,-40,-3]),(1710,![33,12,-5,-37,-20,-18,-1,40,-20,4,29,-30,-8]),(1381,![15,12,-23,-40,21,-9,27,-26,-21,28,-20,26,9]),(46749,![1,0,-1,0,-3,3,-1,-4,1,-1,2,4,0]),(165,![15,7,39,-25,13,-23,-27,12,-26,-23,8,40,-11]),(802,![40,0,-35,25,7,-18,0,-3,-31,8,18,8,17]),(1265,![15,11,-10,-40,-11,2,17,1,-8,17,1,-6,-9]),(1059,![21,-17,-40,11,-5,24,0,-21,12,-5,15,-3,4]),(1254,![26,0,10,4,-9,-19,-7,-2,-28,-22,38,40,-9]),(200,![24,16,-23,-34,-26,0,0,40,-24,26,22,-36,-10]),(574,![7,12,-12,-40,9,5,28,-37,-24,36,-21,34,13])]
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
theorem conclusion : AffineWireTree.Solves t13550 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13550

namespace W113Vega13.C00.N13552
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13552
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13552.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x3000d,0x2110010001111,[.raw 2 0x35f7f55 6 0x13402013802]⟩,⟨2,0x2d7d0,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020138020304]⟩,⟨2,0x2f8ae,0x110101020001,[.raw 2 0x35ddffd 21 0x13602053c053a05390f33041a021604110a031411]⟩,⟨2,0x304f1,0x1001102111000,[.raw 2 0x1f5f57f 8 0x138020304012d02]⟩,⟨2,4480,0x10010201111,[.raw 2 0x3df7f55 10 0x1300223040138020b04]⟩,⟨2,0x213e4,0x110101010002,[.raw 2 0x35dddff 8 0x136020131020304]⟩,⟨2,13932,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304013602]⟩,⟨2,31062,0x1001010100112,[.raw 2 0x1f777d7 6 0x13102013502]⟩,⟨2,19918,0x1001010120011,[.raw 2 0x1f777f5 25 0xf360534193305320a310a2f0a22021f041a04192815013a02]⟩,⟨2,18895,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13552.length) := [(4282,0,0),(10496,0,1),(11781,0,2),(8575,0,3),(9858,0,4),(8746,0,5),(9249,0,6),(10242,0,7),(9461,0,8),(10518,0,9),(8252,0,10),(10501,0,11),(8959,0,12),(4623,1,1),(8623,1,2),(9811,1,3),(9662,1,4),(10070,1,5),(8887,1,6),(9018,1,7),(9667,1,8),(9684,1,9),(10018,1,10),(10131,1,11),(10211,1,12),(4724,2,2),(10640,2,3),(10621,2,4),(8580,2,5),(7458,2,6),(10695,2,7),(7807,2,8),(10749,2,9),(9753,2,10),(10222,2,11),(10182,2,12),(4745,3,3),(9763,3,4),(9461,3,5),(10538,3,6),(9847,3,7),(9278,3,8),(10059,3,9),(8715,3,10),(9262,3,11),(9242,3,12),(0x31a4e5,3,46),(66496,3,54),(94482,3,56),(0x142a40,3,59),(4659,4,4),(9022,4,5),(8805,4,6),(10190,4,7),(9507,4,8),(9212,4,9),(10096,4,10),(10318,4,11),(8927,4,12),(4894,5,5),(11294,5,6),(9518,5,7),(10731,5,8),(8151,5,9),(10364,5,10),(7777,5,11),(9374,5,12),(5902,6,6),(8309,6,7),(10445,6,8),(8111,6,9),(10757,6,10),(7917,6,11),(10048,6,12),(4928,7,7),(8733,7,8),(10564,7,9),(8888,7,10),(10647,7,11),(9449,7,12),(5421,8,8),(8758,8,9),(9781,8,10),(8261,8,11),(10089,8,12),(4813,9,9),(10764,9,10),(11323,9,11),(9025,9,12),(3895,10,10),(9255,10,11),(10121,10,12),(5599,11,11),(10128,11,12),(0x41469,11,22),(0x28b93a,11,29),(0x20ca43,11,35),(0x2d9c4,11,58),(4539,12,12),(0x38041,14,35),(0x46a34,14,52),(0x886ae,14,57),(17488,14,60),(0x898f1,17,35),(8226,18,46),(0x2f94a,19,51),(0x33ede,22,44),(90019,22,50),(0xc2ef6,24,35),(0x1d620,24,51),(0x2f2e1,24,57),(0x61828,24,60),(80654,25,51),(0x19be5,26,51),(8510,29,39),(37336,29,44),(18594,29,46),(0x29121,29,50),(50595,29,52),(0xc1d94,31,51),(0x1a576,33,44),(0xc6880,34,36),(46958,34,46),(0x2e7200,34,50),(0x1029c3,34,57),(0x5a9d2,35,46),(0x1c36c7,35,47),(0x1882dd,35,49),(0x2096b8,35,52),(6304,35,57),(0x386857,36,47),(0x37b7c,36,51),(0x3d0196,36,58),(0x3ff78,36,59),(2252,39,54),(0xd5caf,44,51),(0x3bea4,44,55),(0x13ed5a,44,57),(23807,44,58),(0x82ee3,44,60),(0x71b67,46,47),(0xc3f13,46,49),(0xadd3c,46,50),(0x3e87b,46,55),(0x19b4ab,47,50),(0xf5bba,47,51),(0x7b762,48,51),(0x106db5,49,51),(0x180155,49,60),(47869,50,55),(0xc2d83,50,58),(0x3b40b7,50,60),(0x428dd,51,56),(0x63f74,51,60),(0x1886b,52,52),(0x12c9fa,52,57),(0x639a9,54,55),(0x3bf16,54,57),(0x21298e,54,60),(0x5991e,55,59),(0x4d224,56,60),(0xdd268,57,59),(0x15ff51,57,60),(0x43d9c,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(887,![14,-17,-40,5,-18,15,-8,5,12,-4,30,-13,-13]),(36704,![1,-1,2,0,-3,2,-1,-2,-2,2,2,4,1]),(185,![19,28,-11,-29,4,-30,-40,12,13,3,9,20,7]),(526,![19,-6,39,8,13,-29,-40,25,-36,31,-10,37,-6]),(943,![40,-16,-36,21,-2,-3,-24,3,-5,-14,35,-1,11]),(70,![10,-16,16,1,18,12,-26,20,16,-20,-20,-40,-24]),(633,![1,30,-28,-25,19,-40,-1,26,0,16,-9,-29,21]),(274,![9,-27,-21,9,28,36,2,-22,-19,38,-40,-10,30])]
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
theorem conclusion : AffineWireTree.Solves t13552 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13552

namespace W113Vega13.C00.N13556
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13556
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13556.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x12198ccedf26e200,0x2110010001111,[.raw 2 0x35f7f55 6 0x13402013802]⟩,⟨2,0x8cd6cbf204f8068,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013d013c013806]⟩,⟨2,0x2630d1c1442912c,0x110101000121,[.raw 2 0x35ddfdd 10 0x13702013d013c013306]⟩,⟨2,0x5cd76333ebd14c4,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13d013c013806012d02]⟩,⟨2,0x51606a697a8c34,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13c02012d02]⟩,⟨2,0x1d2f509e1c615c,0x101101210001,[.raw 2 0x375ddfd 14 0x132012f012c06013f013d013c06]⟩,⟨2,0x80b4ae1b1d1ff70,0x110101020001,[.raw 2 0x35ddffd 19 0x13602053d053a05390f33041a02160411140f]⟩,⟨2,0x1da0d160332b42c,0x110101021100,[.raw 2 0x35ddf5f 27 0x13a02053c0f360534143305320a310530052f0a22041a06192817]⟩,⟨2,0x6f730f648c8d698,0x120101010001,[.raw 2 0x37dddfd 12 0x13602013f013d013c020908]⟩,⟨2,0xe4b26d32dc715c,0x110101010002,[.raw 2 0x35dddff 10 0x13602013d013c013106]⟩,⟨2,0x6683316e808408,0x1020100111100,[.raw 2 0x1fdf55f 10 0x13f013a012f06013202]⟩,⟨2,0x2b7f06699760834,0x1001010101112,[.raw 2 0x1f77757 10 0x13d013c013106013602]⟩,⟨2,0xf6d7ccd0c1aef8,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013d013c012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13556.length) := [(0xf91566c744e52b4,9,52),(0x3505f142fceb8820,14,35),(0xfebd9a28efc25c8,14,57),(0x3d477083ca957d4,17,57),(0xfc944d0af6756e0,22,50),(0x14f772f9a03baec,22,52),(0x99f9a2873eebb94,24,51),(0x2d4a58370a59b8dc,24,57),(0x5b735e1f1cf5be6,24,61),(0x1258bfe0c45e0068,25,51),(0x199136a04a06ef98,29,36),(0xe5fdd75bc8beb38,29,44),(0x58d12acd60e3f6fc,29,45),(0x918c8261224848,29,46),(0x1d145962bd49f7c8,29,50),(0x2786a21855b0652c,29,60),(0x23d6de0b7cceaf6c,31,63),(0x10209cbc1d4dbd6c,32,60),(0x30c8d84480c0a80,33,44),(0x196f604441eb834,33,60),(0x8eedbd219e31a34,34,50),(0x19d76ec8882646ec,34,54),(0x174a12704ab2dbca,34,59),(0x47efedbddf4ac848,35,35),(0x2204f54f8a2efb1c,35,49),(0x9a93d4e2fe7cd85c,35,52),(0x6405d528bd1b96c4,35,54),(0xbe1226826445c832,35,59),(0xde2b8df57e8ceeb4,35,60),(0x37894734673b024c,36,47),(0x50ab4f241841c58,36,48),(0x568e6e95533164c4,36,51),(0x2c7b27a873dac8f8,36,56),(0x4086fa8a2123c900,36,59),(0x3cd2fc9f857983c2,36,61),(0x19fda991586856,39,55),(0x66e8d12d5aa8ae,39,58),(0x299f7d60075fcf0,40,61),(0x85e783af7b04508,44,44),(0x2bcae8c51aa7c45c,44,51),(0x95661a5737e6a88,44,55),(0x6603554e3c0360a8,44,61),(0x2146db267e895a70,44,62),(0x25f45ffbc16409c4,45,58),(0x5ee4d5b1a0b0d40,45,62),(0x5418fb0f2cb49f80,46,47),(0x157451daaa5138a7,46,61),(0x258de533fe07b15e,47,50),(0x5532fd5f3623c0a6,47,51),(0x8fb16a0a69d68f2,47,57),(0x4ddb1d9815fca578,48,50),(0x3a2ede9758f5efce,48,54),(0x144e628afe01d1ed,48,59),(0x36d5216fa3e9bdea,49,51),(0x246127636332637e,49,63),(0x39728e26ad12a288,50,52),(0x4047d20a1bd9f4c,50,54),(0x35e127a21cd4303a,50,61),(0x18f20729e1be3fc6,50,63),(0x352a95a36d20d018,51,54),(0x1f01576dc93d3674,51,61),(0x197ae0ab14aa89a6,51,62),(0x37dd2c882463f2ca,52,52),(0x2cb31e0030d34fae,52,54),(0x2c42b9094e36d358,52,58),(0x32af7f6f205c4ca2,54,54),(0x1d6ff8a66dcbba58,55,57),(0x8351d0726111e922,55,60),(0x23745ff3ac2ed21c,55,63),(0x32cca8f0eff36eba,56,56),(0x3d9e8cfa80686783,56,61),(0x5a44d51f228beea2,57,58),(0x83f45e06d303ef2,57,62),(0x6215f9a3e1e86e0c,57,63),(0x40e8c745d718a7c8,60,60),(0x6f1c99f867267cf,60,61),(0x13a60a651dc20dee,61,63),(0x24209939ee3d9da6,62,63)]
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
theorem conclusion : AffineWireTree.Solves t13556 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13556

namespace W113Vega13.C00.N13557
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13557
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13557.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,45606,0x110101021100,[.raw 2 0x35ddf5f 31 0x13a021e3f78363c3401d2331e325a311e303c2f01297822221a3019038119]⟩,⟨2,0x3c81d,0x2110010001111,[.raw 2 0x35f7f55 6 0x13402013802]⟩,⟨2,82913,0x1001210111000,[.raw 2 0x1f7757f 25 0xf3f0f3c143b05341933052e0a2b0a24061804172d15013702]⟩,⟨2,7790,0x1101201010011,[.raw 2 0x177ddf5 19 0x13f013e013c01370133012b0224020f013b02]⟩,⟨2,0x1ee64,0x110101011002,[.raw 2 0x35ddd7f 6 0x13502013102]⟩,⟨2,65617,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013d013c013806]⟩,⟨2,7126,0x1101021010011,[.raw 2 0x177ddf5 23 0x143f0a341433052e052d052c0a240419060e1913013b02]⟩,⟨2,0x2a8e7,0x110101020001,[.raw 2 0x35ddffd 19 0x13602053d053a05390f33041a02160411140f]⟩,⟨2,53638,0x1101001210011,[.raw 2 0x177ddf5 23 0x23f023e013701340233012e012b0a2302130813013b02]⟩,⟨2,36214,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13802013402]⟩,⟨2,97413,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13d013c013806012d02]⟩,⟨2,47699,0x10110201100,[.raw 2 0x3dd7f5f 23 0x13b02023f023e013701340233012e012b0a2302130813]⟩,⟨2,7272,0x1001010120011,[.raw 2 0x1f777f5 31 0x1e3f78363c3401d2331e325a311e303c2f01297822221a3019038119013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13557.length) := [(5757,0,0),(11808,0,1),(12076,0,2),(12185,0,3),(11945,0,4),(11970,0,5),(11488,0,6),(12118,0,7),(11999,0,8),(11668,0,9),(12049,0,10),(12046,0,11),(11880,0,12),(5909,1,1),(12204,1,2),(11873,1,3),(11949,1,4),(11798,1,5),(11836,1,6),(11982,1,7),(11759,1,8),(12048,1,9),(11869,1,10),(12056,1,11),(11872,1,12),(5679,2,2),(11787,2,3),(11749,2,4),(12222,2,5),(12142,2,6),(11614,2,7),(12178,2,8),(11703,2,9),(11935,2,10),(11666,2,11),(11956,2,12),(5885,3,3),(11926,3,4),(11810,3,5),(12197,3,6),(11857,3,7),(11808,3,8),(12066,3,9),(11798,3,10),(11739,3,11),(11935,3,12),(0x15a2da,3,54),(5938,4,4),(11972,4,5),(11977,4,6),(11861,4,7),(11979,4,8),(11803,4,9),(11944,4,10),(11835,4,11),(11925,4,12),(5842,5,5),(11990,5,6),(11962,5,7),(11697,5,8),(12215,5,9),(11771,5,10),(11956,5,11),(11903,5,12),(5871,6,6),(12016,6,7),(11993,6,8),(11730,6,9),(11839,6,10),(11938,6,11),(11866,6,12),(5922,7,7),(11944,7,8),(11893,7,9),(11941,7,10),(11736,7,11),(11952,7,12),(5842,8,8),(12209,8,9),(11746,8,10),(11959,8,11),(11903,8,12),(5759,9,9),(12065,9,10),(11850,9,11),(11901,9,12),(5964,10,10),(11989,10,11),(11923,10,12),(6001,11,11),(11910,11,12),(5945,12,12),(0x8d933,14,61),(38114,19,35),(0x606ad,22,50),(55629,24,51),(39100,25,51),(73941,27,35),(13432,28,35),(0xa06df,29,36),(0x6bdb4,29,44),(0x42b4e,29,45),(0x7c501,29,50),(0x47ab9,29,52),(0x32331,33,44),(0x49934,33,60),(12980,34,39),(0xc5f5b,34,63),(11110,35,40),(7502,35,41),(0xbc104,35,44),(0x1e003e,35,49),(0x270f8,35,50),(0x3299ed,35,52),(0x142e3a,35,54),(0x95d8c,35,57),(0x1d2841,35,60),(0xacb4b,35,63),(0x1adab,36,46),(0x1621fe,36,51),(0x8f3b0,36,56),(3946,39,47),(21844,39,51),(8306,39,54),(51574,39,58),(36280,43,46),(0x30f80,44,47),(0x97dba,44,51),(59195,44,58),(0x626d4,44,61),(0x72ecf,44,62),(0x158523,46,47),(0x333ae,46,49),(90505,46,50),(0x87a0d,46,52),(0x71814,46,59),(47037,46,60),(0x9c231,46,63),(0x5b0f3,47,50),(0x93c16,47,60),(0x25d17,47,63),(0x1dc66c,49,51),(5536,50,52),(0x20189,50,58),(56898,50,61),(0x6836f,51,51),(0x130b28,51,52),(0x1f8a1f,51,56),(0x16cbc9,51,61),(0x21383c,51,63),(0x231d3,52,52),(0x11c968,52,57),(0x2ab46,52,58),(0x7d10f,52,62),(0xbfd1c,54,55),(0x1c0c49,54,61),(0x61ffd,54,63),(0x52091,56,63),(0xbf2fc,57,58),(0x64016,58,60),(0xbf235,59,59),(0x9d968,59,61),(0xc6c88,60,61),(0x3f703,62,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(649,![6,20,-40,-1,-12,24,6,-15,24,-26,10,-14,2]),(540,![33,-34,-34,35,20,-19,-14,40,-19,-14,18,-29,0]),(46056,![2,1,-1,-2,-1,-1,-4,0,-1,0,3,4,1]),(1204,![19,6,-13,-23,-8,-7,-40,-3,-7,4,34,40,5]),(742,![40,3,-13,-26,0,-14,32,-13,-14,24,-9,-8,1])]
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
theorem conclusion : AffineWireTree.Solves t13557 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13557

namespace W113Vega13.C00.N13558
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13558
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13558.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x9743fc401230bf9ea1f6,0x110201000111,[.raw 2 0x35fdfd5 23 0x13702053e053c05390a330532052f052e061804171e13]⟩,⟨2,0x4e5d23a9a6fd9bd5fcf0,0x2110010001111,[.raw 2 0x35f7f55 6 0x13402013802]⟩,⟨2,0x8250d6b58745e69d8f40,0x110101020001,[.raw 2 0x35ddffd 19 0x13602053d053a05390f33041a02160411140f]⟩,⟨2,0x15f3200fe80cb7ebe210,0x110101021001,[.raw 2 0x35ddf7d 10 0x13502013a0133013106]⟩,⟨2,0x79a0992f90d28c27460c,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020138020304]⟩,⟨2,0x3bf917054cc52a2f56e0,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13802012d020304]⟩,⟨2,0xf6e33d86241ff9f3eae,0x1001102111000,[.raw 2 0x1f5f57f 8 0x138020304012d02]⟩,⟨2,0x8e5d1193b86dd6d9de94,0x1001120111000,[.raw 2 0x1f5f57f 23 0x53e053c05390a330532052f052e061804171e13012d02]⟩,⟨2,0x5f318a5eae5f4cab730,0x100101211100,[.raw 2 0x37ddd5f 10 0x12c020304012b022204]⟩,⟨2,0x4553c42ab84025b8dede,0x120100111100,[.raw 2 0x37df55f 8 0x13a022204012b02]⟩,⟨2,0x7036a67edcb272fd425e,0x1001010120011,[.raw 2 0x1f777f5 25 0x53e0f360534143305320a31052f061a021902132315013a02]⟩,⟨2,0x366385d39f912f0a539a,0x110101011002,[.raw 2 0x35ddd7f 6 0x13502013102]⟩,⟨2,0x19e21e6d104f0a7d6b36,0x110101011200,[.raw 2 0x35ddd7f 6 0x13a02013102]⟩,⟨2,0x612019348c76ce3f5dec,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304013602]⟩,⟨2,0x1f9060b56401b30fd4b4,0x1001010200111,[.raw 2 0x1f77fd5 23 0x13102053e05350533052e0a230420021e021d02121413]⟩,⟨2,0x1520a7d3bee2b40460f4,0x1101102110000,[.raw 2 0x175f5ff 23 0x53e143c0f380532052e0f2c02190213060e2313013d02]⟩,⟨2,0xc1dbc4a735fb251939c,0x1101100211000,[.raw 2 0x175fd7f 27 0x13c020a3d0f3b0f37053605330531052d14230220061902151e17]⟩,⟨2,0x54b9e37e041307bf5152,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13558.length) := [(0x2a7048cac7b4f5d24dc4,2,39),(0x67551229b3d831762752,13,52),(0x154460e72b5cdacddd9ec,14,35),(0x114bb217eb5fbfe722a38,14,50),(0x18b4e16b5a073194799aa,14,52),(0x41259aca7489c120bb0c,14,57),(0xb86847c5dc6c991d5590,17,35),(0x1614f08375c70159becc,18,29),(0x85af6d3bea6ec816ba34,18,35),(0x9a887d94eeaa7ecf34fe,18,46),(0x4cf422eaf2303432cf58,18,51),(0xd415d1757e475be997fe,18,54),(0x570f6ba51301f08a18b8,19,29),(0x1567a8a144bc0cd21c6d2,19,51),(0x9b38384b7c78ac545e72,20,44),(0x531f0f44df63e1bd2d7a,21,62),(0xaf9db9c0be27467317b8,22,35),(0x20b39daf90f70fd92b1cd,22,44),(0xed08ec46554dc7de29a5,22,50),(0x176d54c1f96670f76cc15,22,52),(0x43558c93ef95ca80a369,22,60),(0xbee9345af7eddf6de17c,22,62),(0x8721ae8a8c1727b6c8a6,23,51),(0xfe4f2f4b31053777c0c8,24,35),(0x2a3916ee157f7b1094cae,24,51),(0x332c0bb1310f76e2ccbe,24,62),(0x2444bba9d0023b93c2b4,25,29),(0x37e3e0f9d0f806f0e752,25,47),(0x3dded0b0979db9329736,25,61),(0x137e6ca5c8e52ff2086f0,26,52),(0x11e1bddc5613089a9a15c,26,60),(0xbac3a784790c540ca510,27,51),(0xc84eea01fb5ad9c64b6,28,60),(0xecc9e0ba66636cfa5158,29,45),(0x8cb82aea6cfd2aae9f4,29,46),(0xc0ede766cf4007c615e2,29,52),(0xd944f84378bfc3aae9a6,29,54),(0x8ba5e84178f6c78face,31,46),(0x128d5e95723b60e20f620,31,51),(0x231de86ef51f566f55e2,31,61),(0x1b9047e49469f88e525f0,32,60),(0x6699545005febb1357d6,33,44),(0xfed23073974fee83df6,33,46),(0x6f0ec5ba79ac98ba9fca,33,62),(0x1701f5102ca0ce38a536,35,42),(0x139ffaa5f6b6eefcf699,38,60),(0x20a324097ae043272772,38,62),(0x577247061e77aa221fd,39,49),(0x64bac7951e73ade9a5f,39,55),(0x93a29ddac6e13981ad4,39,56),(0xaf6b9efab735077293b,40,61),(0x1b3811c7d0ba8a4e6ba9,40,62),(0xf3b5c07a4e6d662204,42,51),(0x2581ad2689b6cf37ec8b2,43,43),(0x3607b951cbef8cfe72828,44,58),(0x148702112bb1262f04444,46,46),(0x3edbca27c4dd2e222e6cc,46,47),(0xe6fa0c44e4213e5c2bde,47,50),(0xa89aa34dc8841dc2d2f8,47,60),(0x27f12ea533c699555f5c,48,51),(0xc4bba5da1f2ada8ba6a8,48,57),(0x27f5608205ab5738fa344,48,62),(0x23c804d2b368a5983a166,49,51),(0x27024a3c3b726dd810862,50,54),(0xafdf6822ec153f2a3b53,52,52),(0x142ad0354e7d8a3cf2315,52,57),(0x4a77766aba3fa76e2a28,52,58),(0x7b621f97ec9906d22c3a,52,61),(0x1fea64b11c3c8c20f6ed,54,61),(0x1befe5dd00737cb95f46f,54,62),(0x236e0ca0ce1ba41ac69a8,55,57),(0x10dc7694bc2324a19ef,56,56),(0x27f28cbd54ec85426bf13,57,58),(0xa5bff1c13eb681ead6bd,61,62)]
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
theorem conclusion : AffineWireTree.Solves t13558 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13558

namespace W113Vega13.C00.N13559
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13559
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13559.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,7809,0x110101000121,[.raw 2 0x35ddfdd 8 0x137020133020304]⟩,⟨2,0x27ade,0x2110010001111,[.raw 2 0x35f7f55 6 0x13402013802]⟩,⟨2,0x37316,0x1001102111000,[.raw 2 0x1f5f57f 8 0x138020304012d02]⟩,⟨2,0x1fdfc,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013802]⟩,⟨2,0x332e8,0x110101020001,[.raw 2 0x35ddffd 10 0x1360201330203020206]⟩,⟨2,88909,0x110101021100,[.raw 2 0x35ddf5f 27 0x13a02053d0a3605340f33053205310530052f0a22041a06192317]⟩,⟨2,74049,0x1001010120011,[.raw 2 0x1f777f5 27 0x53d0a3605340f33053205310530052f0a22041a06192317013a02]⟩,⟨2,19132,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020138020304]⟩,⟨2,791,0x110101010002,[.raw 2 0x35dddff 8 0x136020131020304]⟩,⟨2,14916,0x110101011002,[.raw 2 0x35ddd7f 6 0x13502013102]⟩,⟨2,65602,0x1001010100112,[.raw 2 0x1f777d7 6 0x13102013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13559.length) := [(6679,0,0),(11483,0,1),(10875,0,2),(12263,0,3),(11702,0,4),(11837,0,5),(11643,0,6),(11663,0,7),(10607,0,8),(11218,0,9),(12237,0,10),(11562,0,11),(11061,0,12),(6117,1,1),(11584,1,2),(10812,1,3),(11619,1,4),(11094,1,5),(11786,1,6),(12052,1,7),(11542,1,8),(11757,1,9),(11524,1,10),(11409,1,11),(11836,1,12),(6606,2,2),(11906,2,3),(11279,2,4),(11298,2,5),(11244,2,6),(11780,2,7),(11440,2,8),(11621,2,9),(11738,2,10),(12289,2,11),(11746,2,12),(0x28d9ad,2,57),(7000,3,3),(11910,3,4),(12405,3,5),(10599,3,6),(11154,3,7),(11542,3,8),(11267,3,9),(11458,3,10),(12028,3,11),(11352,3,12),(0x346d9,3,22),(0x15636e,3,46),(0x1e9153,3,51),(0x1f31ce,3,52),(0x92297,3,54),(0x365d0,3,58),(0x297adc,3,59),(0x20b76e,3,61),(6015,4,4),(11882,4,5),(11515,4,6),(11475,4,7),(11660,4,8),(11906,4,9),(11155,4,10),(11392,4,11),(11737,4,12),(6434,5,5),(11232,5,6),(11058,5,7),(11645,5,8),(11725,5,9),(11118,5,10),(11695,5,11),(11277,5,12),(6198,6,6),(11692,6,7),(11582,6,8),(11725,6,9),(11960,6,10),(11425,6,11),(11736,6,12),(6112,7,7),(11708,7,8),(11303,7,9),(11860,7,10),(11255,7,11),(11464,7,12),(6700,8,8),(11329,8,9),(11274,8,10),(10837,8,11),(11521,8,12),(6227,9,9),(11003,9,10),(11980,9,11),(12233,9,12),(6355,10,10),(11805,10,11),(11302,10,12),(6385,11,11),(12047,11,12),(6200,12,12),(0x22d91,12,57),(2884,12,59),(0xabac8,14,35),(6296,18,48),(0x9595b,18,51),(0x5cfe4,22,36),(53402,22,44),(0x3f110,22,45),(62784,22,46),(0x47d97,22,50),(20377,23,48),(82674,23,51),(0xfa4dc,24,35),(0x19d51,24,51),(0x1ff57,24,57),(26487,27,35),(0x2403b,29,44),(0x9bd2b,29,45),(0x34c8f,29,46),(0x19753,29,50),(0x72de5,29,61),(0x63266,31,35),(52697,31,51),(66176,33,59),(0x2a106,33,61),(0x13a8e8,35,43),(0x59407,35,48),(0x82e77,35,50),(0x92bc7,35,54),(0xef3e5,35,57),(0x3cb53d,35,61),(0x122ccb,36,51),(6990,39,48),(20485,39,51),(25778,39,54),(2545,39,58),(0x375c3,43,50),(0x25720,43,54),(0x1b73f,44,48),(0x38222,44,51),(0xdcd35,45,48),(0x176837,45,58),(88193,46,46),(0x154d61,46,47),(59656,46,50),(0x67ec4,46,53),(0x63019,46,55),(0x962bc,46,59),(0x3ac7b,46,61),(10833,47,59),(0x1450ca,48,50),(0xeecd4,48,59),(0x194826,48,61),(0x1570c0,49,51),(0x8409f,50,54),(0x24a06,52,57),(0x5afca,52,58),(0x2171f,55,59),(0xa50db,55,61),(0x23588,56,59),(0x64d65,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(157,![19,0,-40,4,-2,15,-3,-1,17,-19,7,-14,-12]),(397,![19,-28,-14,-5,-27,3,-32,-5,-18,19,40,38,14]),(81,![12,16,-4,-40,-10,-29,25,20,-16,-9,26,-12,0]),(0x1a107,![2,-1,-3,0,2,1,1,0,2,-1,-1,-4,-2]),(730,![20,-7,-31,5,16,11,6,3,20,-9,-8,-40,-22]),(1483,![40,-13,2,35,-1,10,-9,-5,-34,-11,17,15,-13]),(687,![3,-24,-6,-40,-27,15,37,-20,5,-10,35,15,-25]),(3315,![29,37,-7,-30,-5,-40,-1,31,-14,-7,13,-2,-12]),(390,![5,-11,-25,22,6,-40,18,-14,20,0,18,11,26]),(752,![17,7,-36,-25,19,15,16,-21,-36,40,-23,10,22])]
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
theorem conclusion : AffineWireTree.Solves t13559 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13559

namespace W113Vega13.C00.N13560
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13560
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13560.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x3673d1939fd6a,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xc90cd6ca739f0,0x110201000111,[.raw 2 0x35fdfd5 25 0x137020f3a053905380a3505330532052e022008180a031415]⟩,⟨2,0x72a03452c901c,0x110201010001,[.raw 2 0x35fddfd 12 0x13602013901380131020308]⟩,⟨2,0x190a2875f88798,0x110101010002,[.raw 2 0x35dddff 8 0x136020131020304]⟩,⟨2,0x9230459dd62fc,0x110101011002,[.raw 2 0x35ddd7f 6 0x13502013102]⟩,⟨2,0xd10cbd0988d82,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xf662dd5eb9876,0x110021000111,[.raw 2 0x35fdfd5 25 0x12d020f3a053905380a3505330532052e022008180a031415]⟩,⟨2,0x14fe5c666f46b8,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,0x182c173ff9e57c,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020138020304]⟩,⟨2,0x3824085364a3a,0x1001010100112,[.raw 2 0x1f777d7 6 0x13102013502]⟩,⟨2,0x323115769774c,0x1001210111000,[.raw 2 0x1f7757f 25 0xf3a053905380a3505330532052e022008180a031415013702]⟩,⟨2,0x926f8b88c5fae,0x2110010001111,[.raw 2 0x35f7f55 6 0x13402013802]⟩,⟨2,0x1d29896f051760,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304013602]⟩,⟨2,0x6b884380e6a6c,0x1001120111000,[.raw 2 0x1f5f57f 25 0xf3a053905380a3505330532052e022008180a031415012d02]⟩,⟨2,0xbef50988bc2ec,0x1001102111000,[.raw 2 0x1f5f57f 8 0x138020304012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13560.length) := [(0x1bee25d14c05e18,2,57),(0x8d10e88320aa8,3,22),(0x342a5c230aae00,3,24),(0x2154cf137d3bbc,11,29),(0x243ab5f4d97c14,13,58),(0x13cf13043444c8,14,14),(0x585fd80b06884,14,17),(0x36f80d8294ecc,14,29),(0x1230f6cf19ae7c,14,33),(0x18e46f357fdda6,14,44),(0x6c859a8ee7be7a,14,51),(0x96ff27e5b11fe,14,52),(0x562f90bcf72a4c,14,57),(0x31b1012c0cf926,17,52),(0x2ecc75359879fc,18,35),(0x51e71be79991c,18,46),(0x7fa97e6740344,19,51),(0xb7af6e2dd155f8,22,35),(0x204013d64c1e0a,22,50),(0x4014bcb5ce173a,22,57),(0xa52e89bf906fa6,22,58),(0x1e004a8bf3f2fc,23,46),(0xd68e634a60b20,24,24),(0x2d492091b3eef4,24,32),(0x70346cfb458294,24,35),(0x3bfab3af78073c,24,48),(0x83f97328bde692,24,51),(0x22d24c46c30e56,24,53),(0x1ae3a11939aae0,24,57),(0xad497f113dddbc,24,58),(0xa55dd8eca9114,25,51),(0x15443726623796,26,58),(0x11fed7537b5758,29,29),(0x4f057d4cf84080,29,44),(0x53e345399975ae,29,46),(0xd1ad23aa83d7c,29,51),(0xac692f5ef07b4,29,57),(0x978e550e1457e2,29,58),(0x648240b67c7a44,31,35),(0x3bb3758a7615bc,31,51),(0xefae2efb5a70,32,32),(0x3b18c500b9d6e,32,39),(0x1b0dbf5d7601fc,32,48),(0x2a3bccf82582a,32,57),(0x2669c762ba342a,32,58),(0x5c2ecae4293aa8,33,51),(0x2d35823449e3b4,33,52),(0x41a909ee4c64,35,40),(0x2bb8ebedb98c4,35,42),(0xcec70625040404,35,52),(0x1464988d503522,36,46),(0xc7744ae6246f,39,46),(0xe96da00d782b,40,46),(0x720ffc01b9b8,41,46),(0x70963799f99d13,43,43),(0x95d54b667556e9,43,48),(0x2eeaaccaf6e5a6,43,50),(0x51a9ca7bfed684,43,54),(0x37d32097046bd2,43,57),(0xeea1a7f0fb1ade,43,58),(0x12d98b8dc5b192,44,51),(0x3000ad2d5d0cbd,46,46),(0xaf38c0ad89a5ac,46,47),(0x618380b9e42bdf,46,48),(0x4e3a2b69de13a,46,58),(0x19f6797316146f,47,53),(0x1d9f436a52d9b9,48,50),(0x17ac66bbea26fae,48,54),(0x11b35452b015a0b,48,57),(0x12979c2dadddbf,50,52),(0x1460a6db1ecde3c,50,54),(0x4603c3a9c3aea4,51,58),(0x39a40dffe57abe,52,52),(0x3f96af6d96f4ef,53,53),(0x30f3deee6ba714,53,58),(0x9f5490f4e254db,54,58)]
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
theorem conclusion : AffineWireTree.Solves t13560 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13560

namespace W113Vega13.C00.N13563
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13563
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13563.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x30adb,0x2110010001111,[.raw 2 0x35f7f55 6 0x13402013802]⟩,⟨2,14229,0x110101000211,[.raw 2 0x35ddff5 6 0x13702013b02]⟩,⟨2,0x21e4a,0x1001010111200,[.raw 2 0x1f7757f 6 0x13b02013702]⟩,⟨2,67313,0x110101020011,[.raw 2 0x35ddff5 8 0x136020104013b02]⟩,⟨2,77642,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020138020304]⟩,⟨2,0x2b591,0x1001102111000,[.raw 2 0x1f5f57f 8 0x138020304012d02]⟩,⟨2,18904,0x110101020001,[.raw 2 0x35ddffd 8 0x13602013b020104]⟩,⟨2,94071,0x1101001210011,[.raw 2 0x177ddf5 10 0x139020b020106013a02]⟩,⟨2,0x265cc,0x110101010002,[.raw 2 0x35dddff 8 0x136020131020304]⟩,⟨2,33962,0x1001010100112,[.raw 2 0x1f777d7 6 0x13102013502]⟩,⟨2,20982,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13b022404013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13563.length) := [(2938,0,0),(6183,0,1),(6267,0,2),(5407,0,3),(5312,0,4),(5316,0,5),(6792,0,6),(7304,0,7),(6188,0,8),(6258,0,9),(7011,0,10),(5116,0,11),(5559,0,12),(1768,1,1),(5732,1,2),(7510,1,3),(5215,1,4),(6055,1,5),(4675,1,6),(7027,1,7),(7405,1,8),(6495,1,9),(7990,1,10),(4905,1,11),(5832,1,12),(2810,2,2),(7670,2,3),(6403,2,4),(6510,2,5),(4837,2,6),(5447,2,7),(6608,2,8),(5423,2,9),(6630,2,10),(6948,2,11),(6820,2,12),(2480,3,3),(7215,3,4),(6744,3,5),(7591,3,6),(5299,3,7),(4956,3,8),(7121,3,9),(3064,3,10),(6720,3,11),(6546,3,12),(0x1ef1ee,3,36),(0x8f8c1,3,44),(0x582ecc,3,46),(0x373a9e,3,51),(63656,3,52),(0xe39f9,3,54),(0x40e716,3,57),(0x206921,3,58),(2579,4,4),(6338,4,5),(5304,4,6),(6506,4,7),(6744,4,8),(6306,4,9),(7295,4,10),(6218,4,11),(6159,4,12),(3168,5,5),(6500,5,6),(5387,5,7),(6627,5,8),(5856,5,9),(5957,5,10),(7304,5,11),(5508,5,12),(998,6,6),(8524,6,7),(5454,6,8),(6926,6,9),(8645,6,10),(4940,6,11),(6933,6,12),(2015,7,7),(6857,7,8),(4786,7,9),(5719,7,10),(7172,7,11),(6013,7,12),(2037,8,8),(6938,8,9),(5093,8,10),(6742,8,11),(6352,8,12),(2551,9,9),(6427,9,10),(7041,9,11),(6127,9,12),(0xea585,9,51),(1595,10,10),(4927,10,11),(6318,10,12),(1626,11,11),(7083,11,12),(0x1ec8c,11,22),(0x9866b,11,29),(0x1006ad,11,33),(0x2b4612,11,35),(75382,11,46),(0x138714,11,48),(38077,11,57),(2526,12,12),(0x33526,14,35),(0x517e1,17,51),(0x271ef,18,51),(0x48228,18,57),(1426,22,39),(17319,22,50),(0x27cef,22,52),(0x57590,24,35),(0x2e5ae,24,51),(33393,24,57),(28254,24,58),(60098,24,59),(0x235db,27,51),(0x5158d,29,35),(0x114c18,29,36),(3272,29,39),(58364,29,45),(37866,29,46),(0x4e1d2,29,50),(0x20e8a,29,51),(0x3028b,29,52),(0x745db,29,57),(0x29d0b,31,57),(9487,33,39),(40873,33,50),(47005,34,46),(57264,35,39),(0x202571,35,47),(0x240e33,35,49),(0xd197b,35,50),(0x35435,35,52),(3004,39,48),(0x1f86e,43,51),(0x5cb8b,44,46),(0x367ff,44,48),(0x85b3f,46,47),(0x10dfda,46,49),(0x26e5e,47,57),(20778,47,58),(0xe0463,48,50),(0xbae42,48,51),(0x6a821,49,51),(81522,50,52),(0x188d8,50,55),(0x28f76,50,57),(0x20589,51,56),(0x18df14,51,57),(0x23fbf,52,52),(0x43e8b,58,58),(0x1e428,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(186,![13,-27,-12,5,11,-1,-40,5,-3,16,13,19,-10]),(77,![37,26,-32,-9,40,-11,14,-22,-15,-20,-13,22,-16]),(521,![13,14,-15,-36,15,-6,14,-1,20,-40,-3,-22,-12]),(49581,![1,3,2,-4,-2,-2,4,1,-4,3,0,2,-2]),(413,![14,26,19,-40,-15,-24,35,15,-40,26,-3,23,-20]),(618,![2,-40,14,-3,21,6,30,-13,9,28,-39,-26,-14]),(37,![20,-14,-10,40,24,-4,-6,5,-1,0,-19,-16,-4]),(599,![30,15,-19,-20,11,7,27,-40,5,-7,-27,5,16]),(939,![40,8,-12,-13,-11,-30,11,23,-33,16,18,-6,-2]),(296,![22,-25,-19,26,-19,2,-40,19,-13,20,36,-4,11]),(2672,![5,16,-1,4,7,-2,-1,-8,-31,4,1,40,5]),(1416,![7,18,-5,-40,-27,-13,11,13,-5,-2,27,-1,-7]),(302,![33,-2,-40,-8,10,9,15,-21,0,12,-9,-7,-8]),(855,![4,20,9,-30,16,18,-24,31,-40,28,-38,-37,24])]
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
theorem conclusion : AffineWireTree.Solves t13563 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13563

namespace W113Vega13.C00.N13564
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13564
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13564.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x9ef1d1248fc2544106296,0x110201000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0xbf6a2ba3ba583fd1e80e2,0x2110010001111,[.raw 2 0x35f7f55 6 0x13402013802]⟩,⟨2,0x12fd6451bf4caed414e4c,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013b02]⟩,⟨2,0xc202c0449a7c66370ab28,0x1001010111120,[.raw 2 0x1f7755f 10 0x1330203020206013b02]⟩,⟨2,0x7e546f1d842551932cfa0,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020138020304]⟩,⟨2,0xa3702333b385687ff5296,0x1001102111000,[.raw 2 0x1f5f57f 8 0x138020304012d02]⟩,⟨2,0x10e1c921830feeb258e8a,0x1001010110120,[.raw 2 0x1f775df 10 0x133020204013b020304]⟩,⟨2,0xa6d684fafe4e08e7b8b48,0x110101010002,[.raw 2 0x35dddff 8 0x136020131020304]⟩,⟨2,0x318cf9efe33746b216e78,0x1101001210011,[.raw 2 0x177ddf5 27 0xa3b0a3905340a3305320a230221021a021304110a0b1417013a02]⟩,⟨2,0x15464c2a2447ecdaea44a,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13564.length) := [(0x7e51efca2ccdde982c2134,3,24),(0x1aa2aed26927b42795e5e8,3,32),(0x17eb784676610b1ee796b68,3,35),(0x91ff7228e5b00888cfe1be,3,46),(0x2a13a8764aa1a816c2442e,3,52),(0x79ebf4e52ac5696417301a,3,54),(0xcc75235707e72704ec9ac4,3,57),(0x5c1638f8b1fb824b6b5656,9,51),(0x45151a498f0a2a19427d78,11,22),(0x60b738ded7e079e9ef2d4c,11,29),(0x6d1d205c2b866ac77b918,11,32),(0xde9dabebb9d8bc9a84d20,11,33),(0xda06055870bcabb6aac1c,13,58),(0x1349591e862712ab38cf90,14,45),(0x947c54f4409dfab20a9a2,14,50),(0x4e4956a0d73b7f19e2aec,14,58),(0x106a7d58e541e9cee9cbec,17,35),(0xfabee3718b7f3bf0b8ede,17,46),(0x6fdc201cce92b0a6bb81e,17,51),(0xd85a49d20132fbf8219a4,18,35),(0x66ad86e421b4b9b3463b2,18,46),(0x1499d7441559faa510236c,22,35),(0x3932109e321edd4ef792,22,39),(0x3ba9ad167f85a902e9170,22,46),(0x7d87f572e776732be9e98,22,50),(0xacd5c92f97fdaf493d2e8,22,51),(0x1ceee7e5841332a0998854,22,52),(0xf78e0634ee5a089b5fa5c,22,58),(0xb98faf42d1eb82cbed7aa,22,59),(0x433aadef3e48f02dce13b8,24,35),(0xb6045fb52558e57e06e6c,24,46),(0xe00f05d42603e4fcdc5d0,24,51),(0x2a301f0c1d04f779a77fc,24,57),(0x2cb39a2bbfeb7f75b4636a,24,58),(0xead2ca2a58c442d8ae2f0,25,57),(0x25402d5c16b652466e6654,26,35),(0x1fc9c4b8c911a3c921e586,26,46),(0x27f2c625ab345166b4e432,26,51),(0x2cdda5a381fe68db7bf62,26,57),(0x75200c99c6b1d14e0b21a,27,51),(0x18cd68202a92c096acfe90,28,35),(0xba201bc7e0cff62faf912,28,51),(0x49fe016f383aaf6e6a920,29,45),(0x889e4dd38a150c942dfae,29,50),(0xb73efd76f09f22062aa26,29,51),(0x173e9f54d66b072af4d956,29,52),(0x2a73c00693f5f2f53f058a,29,57),(0xfaade466d57fdf4c8c04e,29,58),(0x1cd4cdf7b03d5b86600906,29,59),(0xacbd4c46551d0f34e81a,32,39),(0x7d0517d160718e381e38,32,51),(0xe86b8e96dc8a8daa0d6f6,32,58),(0x4d09d5d6f867ba9e4f8e,33,39),(0xa23aa0bb4b0c6143b2cac,33,44),(0x89aed63729bad02767170,33,50),(0xfe97a01c36a750863f31a,33,51),(0x2ad96f4fc65479500eb8a,33,59),(0x92b69fd3b8ded94b306b4,35,47),(0xa1b8416d4324201dc8fc00,35,52),(0x6fb3aebe727e8f01420b,39,46),(0x2d29e179ae7865e9c1818,39,51),(0x219638203de07b27340eb,39,57),(0xfd378a1fb16c9a0c36b75,43,50),(0xc319f16e9f549ae54806,43,57),(0xf79e2afef5f30e1d58596,43,58),(0x3cf5a841defb7fbdde157d,46,47),(0x58825122fadf02338c240,46,48),(0x8f2225124341e13927fe6,46,49),(0xd63e795d5d34e4e475a02,46,52),(0x31f713082c31737433a3e,46,58),(0x31e05944d7b16080a07827,47,57),(0x2c92192c4dd75f29c0b6c7,48,50),(0xa759be761fc52e944050,50,54),(0x151e2b2c76b7b524d5adb2,50,57),(0x11952ab9f094f100a814b4,50,58),(0x5afa15d591a98f7c75155c,51,57),(0x33ea4b79f06512e64da67,57,57),(0xe6ffd7f18a6e44b334f7f,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1a7f5124205ceea6dfcc,![13,5,-26,-2,-9,-13,3,11,21,-4,12,-40,-8]),(0x1db97acc3195f4ca3b84,![12,-22,0,-24,8,40,1,-4,-16,27,-28,-34,-1]),(0x84e9b91a0c10a52a4c8,![28,-13,-18,8,17,4,-40,1,4,-3,0,16,-8])]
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
theorem conclusion : AffineWireTree.Solves t13564 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13564

namespace W113Vega13.C00.N13568
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13568
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13568.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x16c8d2143056a1d854972,0x110101000211,[.raw 2 0x35ddff5 6 0x13702013c02]⟩,⟨2,0xd4e62faf8111f11cea2,0x11012000011,[.raw 2 0x3d77ff5 12 0x13d020131012e012c020308]⟩,⟨2,0x150fae8093d775f3bb04e,0x110101020011,[.raw 2 0x35ddff5 23 0x53d053a0a36053314240a230421041d02101913013c02]⟩,⟨2,0x1d5b4a0465e50e17c2d94,0x2110010001111,[.raw 2 0x35f7f55 6 0x13402013802]⟩,⟨2,0xfc0cdbaaf6f6d1d90590,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020138020304]⟩,⟨2,0x59b6b4a49d7b56b044be,0x1001010111020,[.raw 2 0x1f7757f 8 0x133020304013702]⟩,⟨2,0x13ed79b0108da022a58bc,0x1001010111200,[.raw 2 0x1f7757f 6 0x13c02013702]⟩,⟨2,0x1004620699790f7c84402,0x110101020001,[.raw 2 0x35ddffd 8 0x13602013c020104]⟩,⟨2,0x14670344d18bea8824174,0x111021000011,[.raw 2 0x357dff5 8 0x13202013c022404]⟩,⟨2,0xcccbf6d3ad142bf96906,0x1101110002,[.raw 2 0x3f5d5ff 10 0x13d012f012c06013402]⟩,⟨2,0xba5031ef02e46c9c2424,0x1001102111000,[.raw 2 0x1f5f57f 8 0x138020304012d02]⟩,⟨2,0x15a06cd843bdea6dbca26,0x11011000012,[.raw 2 0x3d75ff7 10 0x13d020134012f012c06]⟩,⟨2,0x2577a86913c4c690479e,0x1021010000111,[.raw 2 0x1f77fd5 14 0x13b02013d012e012c022202030a]⟩,⟨2,0x25b09c89a2d6f3d8978aa,0x1101001020011,[.raw 2 0x177dff5 21 0x13a02053d053605330a300a2304200418020f0f11]⟩,⟨2,0x12789fcebb58d1cf8d8c,0x1001010100112,[.raw 2 0x1f777d7 6 0x13102013502]⟩,⟨2,0x1473446930709505d3f48,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304013602]⟩,⟨2,0x7beb529b186da9860e00,0x110101010002,[.raw 2 0x35dddff 8 0x136020131020304]⟩,⟨2,0x3dbc4c0f7c71463b27aa,0x110101011002,[.raw 2 0x35ddd7f 6 0x13502013102]⟩,⟨2,0xdba4854cc257181b5484,0x1001001110002,[.raw 2 0x1f7d5ff 8 0x139020130020b04]⟩,⟨2,0x536152d7b4c8c0e2d9ee,0x1110010001112,[.raw 2 0x15f7f57 10 0x13402013d012f012c06]⟩,⟨2,0x44408be56d088c2df346,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13c022404013202]⟩,⟨2,0x3cbe302e250b2eade6cc,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13568.length) := [(0x8b3ed4b783a4998a7dc6,3,38),(0x7523f8d5f5d6aa02d0a8,3,39),(0xb5d793ffc709190148060,11,32),(0x3ca237c261320f7b0ac5c,11,33),(0xbb7890fdf98642ab4f5fc,14,35),(0x525f93d63ef2e57ea1d4a,14,48),(0x16d18d8a2f452aa7257a6,14,51),(0x2125322bfa332f62fab50,14,61),(0xa9b70899510c6fdb1b0c,17,35),(0x460ba04a69ed1fbaa66f4,17,51),(0x594a58e4f3f25ffcffa40,18,35),(0x10d8af8bed4ce73d4b310,18,61),(0x285d8d97b4e98d872f57c,19,35),(0x29100a0ca4426e37441c0,22,44),(0x44a1725171f6655595070,22,51),(0x1100209d70c44220e0bbc,22,58),(0x187acc1b953379adf081a,23,46),(0x309e0eb1dfaf740ce8eb0,24,24),(0x1a3ffc9c20c698b2d3eee,24,46),(0x57d45f73e404635396a2,24,51),(0xd427650f80edb0ee9910,25,34),(0x46b75f276d5e5c064af58,26,35),(0x887d8eef6df7badeb01c,26,58),(0x269ed3bdff7af9dd52140,27,61),(0x39febef60f914ab96457c,28,35),(0x122cf19ad0d02d24f95070,29,36),(0x821ddaa44d16d3020e1f2,29,45),(0x2747b62164972bbc3c0e4,29,51),(0x3eb4546874f189cf012e2,29,57),(0x4d191956751a31a25353c,29,58),(0x1553ddc85d4809272fc12,30,57),(0x725b19cfb13cfd0a76b40,32,36),(0x109056eafdd9efcb2622,32,40),(0x14bad521522ea480d69e6,32,44),(0x38394aaef986c8995f35a,32,52),(0x4605414345c94f5ca640c,33,35),(0x1a9a6eb09a1c33e71a6e,33,39),(0x261639974c8a287349abe,33,50),(0xdeb3e8d9792a00308542,33,52),(0x1a886aa20c8a5afcb1c18,34,40),(0xd52692d4a07894d9f03bc,34,52),(0x2a5a7ba53fecac955c26a,36,55),(0x13a800a5ba07da0ce4ace6,36,59),(0x243882fd0f7d2812700,39,47),(0x43aa4cfdd45026960b3,39,48),(0xc865c1092e1b5b7f7559,39,55),(0x33f4dcfed065adc587e8,39,56),(0x312301dc050938b9ba0e,39,57),(0x4316f8b79aba36051c67,39,58),(0x8b0205aa58b8ab689e4,39,61),(0x6c5970e58feba65efaf9,40,48),(0xbbe8126330b739b355d4,40,61),(0x7408eb7c35c974e4347,42,61),(0x6a3bb89985dc806233c4c,45,59),(0xa88be8d7d4e79639d9a0e,46,47),(0x648d9d19511724fe2178f,46,48),(0x8b3e2850320cc07eb5319,46,53),(0xbb79d4fd7a167c7bf5ab,46,54),(0x7e33ba801e29113c2a22f,47,51),(0xdccb0a8948be4cdb41c47,47,57),(0x864e50d7479388fdbc300,48,57),(0xa9389f6cf11b8d7995f40,49,51),(0x8b5e4a2a83f4cf6a80eb,51,59),(0x10af5cebd5190163a2d16c,52,52),(0x3560b67c1ad050a57f45a,52,59),(0x270a921e3d007ccedf673,54,54),(0x9ff18f48df56154825c4,56,56),(0xe21605046153f1349905c,58,58),(0x26cfe37d5b82f63f00efe,58,61),(0xbb309cb6f6627deeeede,60,60)]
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
theorem conclusion : AffineWireTree.Solves t13568 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13568

namespace W113Vega13.C00.N13570
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13570
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13570.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x58f9ff787b9159dc527f0,0x111021000011,[.raw 2 0x357dff5 8 0x13202013c022404]⟩,⟨2,0xb56bc7b9dd6196fa76952,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020138020304]⟩,⟨2,0x442774d00922188769d64,0x110101000211,[.raw 2 0x35ddff5 6 0x13702013c02]⟩,⟨2,0x75164fd38f764eac1b822,0x2110010001111,[.raw 2 0x35f7f55 6 0x13402013802]⟩,⟨2,0x3cf24c31fd9223bc1bd14,0x111012000011,[.raw 2 0x3577ff5 12 0x13202013e013c0139022408]⟩,⟨2,0x82cb4ff45224263dabe62,0x1001012110001,[.raw 2 0x1f775fd 8 0x139020704013e02]⟩,⟨2,0x644c57c21094e01a8cf48,0x1001010110021,[.raw 2 0x1f775fd 25 0xf360534193305320a310a2f0a22021f041a04192815013e02]⟩,⟨2,0x293c030a92f7fe4da5cae,0x1001010111200,[.raw 2 0x1f7757f 6 0x13c02013702]⟩,⟨2,0x4c6ebbe278ec41b331de4,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13d02013202]⟩,⟨2,0x18452245cbcd30d0b43fc,0x2100100111100,[.raw 2 0x37df55f 6 0x13d02012b02]⟩,⟨2,0x3059fc8c396c8c364a832,0x110101001120,[.raw 2 0x35ddf5f 25 0x13e020f360534193305320a310a2f0a22021f041a04192815]⟩,⟨2,0x4267f8b153fea65f1358,0x110102001110,[.raw 2 0x35dff57 8 0x13e020139020704]⟩,⟨2,0x101a6e5d637f14590a51e,0x1000102111100,[.raw 2 0x1fdf55f 12 0x13e013c0139022408013202]⟩,⟨2,0x5cdff466aaca1ced5f522,0x110101020001,[.raw 2 0x35ddffd 17 0x13602053e1e3c1e3301270a210c1a3c0d]⟩,⟨2,0x4b5597f90d98324bc120e,0x120101010001,[.raw 2 0x37dddfd 23 0x136020a3e0a3c053b05330532052e1423041606141e13]⟩,⟨2,0x6f12a3c6a5368c6f008e2,0x110101010002,[.raw 2 0x35dddff 8 0x136020131020304]⟩,⟨2,0x520305bc35abcd0b6a5de,0x1001010121110,[.raw 2 0x1f77757 17 0x53e1e3c1e3301270a210c1a3c0d013602]⟩,⟨2,0x6404e89b3cff9acf4b6a0,0x1001102111000,[.raw 2 0x1f5f57f 8 0x138020304012d02]⟩,⟨2,0x490f6ac6edb656e8af87a,0x1001001210001,[.raw 2 0x1f7ddfd 23 0x139020a3e0a3d05330f320a301e22061e0218020f1e13]⟩,⟨2,0x33fb7a3d08b86e59a05a2,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13b02012c020304]⟩,⟨2,0xd831f75fe4854f072098,0x1101101210000,[.raw 2 0x175ddff 12 0x13d01380132060130022304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13570.length) := [(0xd3330dd2f254cdd3ee78,3,40),(0x216fde3737be109a0e8a48,13,34),(0x31aad22dcb8972d76496c,14,50),(0x5e01759f0159149af5924,14,52),(0x326a60023299d3bc89690c,15,34),(0x3345d4c94a8ceb9c9c898,16,32),(0x9002b3c9eb57c02669408,16,60),(0x167efbc20a70d72c5331b8,18,46),(0x20a97d814d99b2740caf4,18,51),(0x11c20d1b5ec6d432d19f16,18,57),(0x1ff07a8419acea154bc5c4,19,35),(0x169e0f7390128f79a2dfe,19,57),(0xbc47990aedc0a75d6ffda,20,57),(0x884003c8ba0cda8ec8162,22,52),(0x46d8ec1f5b38c1609b3da,22,58),(0x1a40e5bc3eed0bb0bc3d80,22,61),(0x1f3033f5125613611276e0,23,51),(0x178dd53c724b6b9ebc4264,24,36),(0xfe38eb670bb464f94d62,24,39),(0x7aadd6c1c91a493c2704,24,51),(0x5ee8a1ca66e72280f0d8,25,47),(0xa8d7ed660cd8801c4d016,25,57),(0x1b3f3a5b8fdd9e41fca5f2,25,59),(0x3461a2e2ff2d671a598e8,26,34),(0x267e1312e918c0248e386a,26,51),(0x2f747fdb2908e32863754,26,58),(0x1c529b67450c737db25b8e,27,50),(0x4d929e9e9fcae60eb3890,28,50),(0x933c15a39672a27f70ae,28,52),(0x1383032f05c12a81c58a6,28,58),(0x2b69498ba78371e0a98940,29,36),(0xef2075346e4148a728196,29,58),(0xd37bd705f830c87a4d222,29,61),(0x6526209382606766dd514,30,54),(0x9fcf84aa4f31f7a0f875c,31,50),(0x184890742c33261d96b786,31,54),(0x127f966753afa4a72e1146,31,59),(0x178dd53c724b6b9ebc4264,32,36),(0x2b883c1d6818b5722f3a,32,39),(0x1f0025a27dc28a162ae744,32,58),(0x3df04cebe033dd4c3c96c,34,38),(0xaafe7003fe9a4f575af4,34,41),(0x4ad9181799d7878d0cf9e,35,40),(0x2a4765388bb7f1f51a20,35,41),(0x2c26b4a3459c1dd37948,35,42),(0xb4e19565e71030b13dee,36,38),(0x8bc8965e71e87213bf3c,38,52),(0x121c58ed874b2d387c358,39,48),(0x3076f8ea041c3843d85f6,39,62),(0x18bd596b074b0b00690e2,40,43),(0x3711fb6396b429a5c16f,40,47),(0x3d755a0fa0be8246f0055,40,48),(0x1cff01f77cc9ff11c37,40,50),(0x105683d5b63696855db15,40,53),(0x481466354480941f2f522,40,57),(0x574a9b56e7f01a45c6c4,41,54),(0x3dba14f0d238414d91f9d,42,51),(0x6d851bf6d279e549f608,42,59),(0x420fa5d0c3995052a1a78,44,51),(0x131c26be3feefb38ad6ca1,44,62),(0x40b34ad01900bcc82b4dac,45,59),(0x219dade4d6eaa7d60d5782,46,47),(0xd67ae35e4c681a5f2794f,46,53),(0x9c825fccd138b6ff7b3c0,46,54),(0xe344a87ddb1ea6129e7c2,47,51),(0x2839f18294a27d0f799877,49,60),(0x2c46c4092aca45743c7faa,52,52),(0x290dfa0f6fc54927240ff,52,60),(0x40d1c426aef20a861007d2,58,58),(0x790cf042d89740ecd968d,58,61),(0x21d6036b5cf6cd5af7263c,61,61)]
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
theorem conclusion : AffineWireTree.Solves t13570 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13570

namespace W113Vega13.C00.N13571
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13571
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13571.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x3185c2eaf2596b7685c,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013d02]⟩,⟨2,0x7bc0347c06222c1d214,0x2110010001111,[.raw 2 0x35f7f55 6 0x13402013802]⟩,⟨2,0x3c52869dd50fd85bce8,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020138020304]⟩,⟨2,0x1899071da46fdd3ddaa0,0x1001010110002,[.raw 2 0x1f775ff 8 0x13e020137020304]⟩,⟨2,0x9883d6d8bbb3b48e444,0x110101000211,[.raw 2 0x35ddff5 6 0x13702013c02]⟩,⟨2,0xe2841d22f9ff3058c8,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013d02]⟩,⟨2,0x9115057d10687371920,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13b02012c020304]⟩,⟨2,0xae3d3216c568c5ac9e0,0x110101020001,[.raw 2 0x35ddffd 8 0x13602013c020104]⟩,⟨2,0xac28ccc3e85e4592398,0x110101010002,[.raw 2 0x35dddff 8 0x136020131020304]⟩,⟨2,0x51a8101ca237e477274,0x1001010111200,[.raw 2 0x1f7757f 6 0x13c02013702]⟩,⟨2,0x33a0ad51f94da7bba80,0x1001010100112,[.raw 2 0x1f777d7 6 0x13102013502]⟩,⟨2,0x835d3cbeadb06ed6928,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13d02013202]⟩,⟨2,0x76ea619bd6270e7d788,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304013602]⟩,⟨2,0x820572300b2274fe400,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13802012d020304]⟩,⟨2,0x71d3814eff6b38f9c48,0x1001102111000,[.raw 2 0x1f5f57f 8 0x138020304012d02]⟩,⟨2,0x52356521c644239cd0,0x1001001110002,[.raw 2 0x1f7d5ff 10 0x13902013d0132013006]⟩,⟨2,0x5540fe96b59c7da55cc,0x1001201110000,[.raw 2 0x1f7d5ff 10 0x13802013d0132013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13571.length) := [(0x288a1b78a186d6b7ce20,3,24),(0x9f0d6565a7b9ca03d510,3,46),(0x7e5e6dc2ac0102c384,13,39),(0x14dfe16fc3f296a5eb68,14,34),(0xe727414a7bce2167f8,15,39),(0x425de67534c7aecb722,17,51),(0x902dce072f340508a6a,19,51),(0x392a07f4aca7198670,22,34),(0x354383b8fd58d17e81a0,22,35),(0x31e13a126f1ae2b0088,22,50),(0x57d15fbebf22b81ece4,22,52),(0x15adb1b02fbdf1ff7464,22,58),(0x1035476a14732fcc4cc,22,62),(0x48a5a31eebdcf66ef0e0,24,35),(0x811dda693c779e847f8,24,36),(0x1d5cb4a671978ef0934,24,39),(0x226e79dc9ba3f150a3d0,24,48),(0x15d08d29343545b600a,25,39),(0x18dc6fa949076a3656c8,26,51),(0x3d0dee8dff8b93ed2138,29,36),(0x26d84cc696075ca18f2c,29,50),(0x28df3c1492a1040d364,29,52),(0x3936f8d3a3fb834b1cc,31,59),(0x39d377aab1f907d65600,32,36),(0x1b0835729fa330f2487c,32,58),(0x1e0ac63c13749979ce,33,39),(0x12c63000f789d58f0330,33,58),(0x408969fb4fe6a172cac,33,61),(0x713d150aa513d55938f8,34,34),(0xa074c2dcaef0ddcc290,34,38),(0x59aa4a5e2b49868c4360,34,62),(0xb28e44f0b2ac96f0e4,35,38),(0x388d11a89845dbe8168,35,40),(0x90601be7536fe37c3180,35,47),(0x73e1b21dc17ef0fa5d10,35,51),(0x79f9b8ab4089606f64fc,35,59),(0x6ff762535a8cc6dc2eac,35,61),(0x364fc8b33406c7e7bbe4,36,46),(0x55a940431e4948d7d994,36,59),(0x13323292335d681768f,39,44),(0x12722d4d49aebf1a692,39,45),(0x6c2918e7157ab95a49,39,46),(0x2bd8035a54dd2696f5,39,51),(0x566dda7171cbd8399a1,39,60),(0x5de67b7f6d033b5d35,39,61),(0x59e3e948d23aef0854,39,62),(0x55e73c54e6af21fcba22,43,50),(0x6063727ce445ef96bc7b,44,51),(0x26fc623feae8793dd6c0,45,48),(0x7204307a91b250bff4fe,46,47),(0xf2dd61590989f94ada4,46,48),(0xbb1a86af17148f4d118,46,53),(0x35ecf6c3d086437b4004,46,55),(0xd4dfd44982f31e90364,46,57),(0x87231834ad0c70155ddf,47,51),(0x60d2eb9577a81cd35e8c,47,62),(0x2c8f951fc5d8998d93ae,48,62),(0x11916f143460464dba6a,49,51),(0x1913a8c48a4a955a057e,49,59),(0x2d0bf5fd8aa65253de0a,50,50),(0x244cca2406845f23ea4e,50,54),(0x99cbbb1d44fd60795b4,50,55),(0xe21e85b5c739276d48e,51,55),(0x9b6128b352a7cd80750,51,57),(0x760aa478d5e080d7585,51,58),(0x1a8c711762d64c6c11d2,51,61),(0x7baa21b0155f2cf4fae,52,55),(0x4ea9212f9c310a00b84,54,54),(0x4ffb67d7815948f23bec,56,56),(0x2f9ad68bbb09e80d0d66,57,62),(0x4d77c18e566c828b511e,58,58),(0x30e234eee49a6f032e9a,58,59),(0x7c673990c1451870d916,58,60),(0x253933b24b5c554848a6,58,61),(0x1b13fc2e47825022d04e,61,61)]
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
theorem conclusion : AffineWireTree.Solves t13571 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13571

namespace W113Vega13.C00.N13572
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13572
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13572.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2cf3ee87fab1c,0x2110010001111,[.raw 2 0x35f7f55 6 0x13402013802]⟩,⟨2,0xc9aae26c48c,0x110201000011,[.raw 2 0x35fdff5 22 0x13c02012a01290128012701261421141a461801af11]⟩,⟨2,0x6cf0941c985f0,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020138020304]⟩,⟨2,0x1d11c24105f78,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013802]⟩,⟨2,0x1613a0c334aa0,0x1001010111120,[.raw 2 0x1f7755f 10 0x1330203020206013c02]⟩,⟨2,0x3519d401758d4,0x110101020001,[.raw 2 0x35ddffd 10 0x1360201330203020206]⟩,⟨2,0x308ea099aed86,0x110101010002,[.raw 2 0x35dddff 8 0x136020131020304]⟩,⟨2,0x13d31ec708520,0x1021010111100,[.raw 2 0x1f7755f 23 0xf3b053505330532052e1423042006180a030f13013c02]⟩,⟨2,0x59d9ffd3e9b6,0x1001102111000,[.raw 2 0x1f5f57f 8 0x138020304012d02]⟩,⟨2,0x1d8572e5ae3fe,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13802013402]⟩,⟨2,0x1d96351b29d02,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13572.length) := [(0x29e9520eda08e,3,40),(0x1df1871926ce2e,3,54),(0x2a30afc5d4c716,7,59),(0x5d1fa3709610,9,46),(0x1ea5d12bef3f74,11,29),(0x466f82584a7974,11,35),(0x6cce4fdfd11d6,11,58),(0x4b6bc64695ae52,11,59),(0x4988d61035fa8,15,35),(0x2a81c7030159c,15,48),(0x225b69338e818,15,50),(0x40a377e256dc8,16,32),(0x2cd5f56f6d01c,16,48),(0xf160a81f8d184,17,35),(0x888a3e8fe0e76,17,46),(0x1cc640d9cefca,17,51),(0x6ff73ed45bf0c,20,60),(0x679b3af087fcc,21,51),(0x437cc665f74a4,21,60),(0xa56ae96c4aa54,23,51),(0x48fe5c0960a88,24,29),(0xa51429de036a8,24,32),(0x589d39c6df3b8,24,46),(0xd8bf175a4d990,24,48),(0x283ec7502a1ec,24,51),(0x9f962db1ca746,24,59),(0xa09b02408ff2e,24,60),(0x32d01b9263b4,26,35),(0x5afdaf1555c4a,26,46),(0xd2b157414c776,26,51),(0x5cba6ae37b240,27,35),(0xe4e33e7f4ca,27,46),(0x5285231552d5e,27,51),(0x131f0a9b527448,28,35),(0x18c3e1aa9cf96,28,51),(0xfc6d73fc3a310,29,35),(0x3e1a1576cc9fa,29,46),(0x139d544a16dcb8,29,60),(0xacecaca5dfd8,31,32),(0x283d4817678c6,31,46),(0xdf3b00fe4be00,32,45),(0x2ec07a749c7c4,32,50),(0x106a5fe2bda1c,32,52),(0x440acbc22abf2,32,60),(0xb79f3fcf0a30,33,60),(0x2eb9d0ff9c701c,34,52),(0x82fb31f993162,34,53),(0x2b527e2c313e7c,35,52),(0x3cf6bdf2e775a,35,58),(0x9c1b200cb4b,38,60),(0x3819a1a6b6e6,39,45),(0x5771d7f7e4ed,40,60),(0x26e5b951a156,44,46),(0x121758c76bdb6,44,48),(0x1aee70a3da2bbe,44,51),(0x16d3bc3683bdc3,45,45),(0x3601cff881be33,45,48),(0x48daa89c01c12,45,50),(0x38fbd14fef33,45,52),(0x341b66e8061dc,45,59),(0xf6d235260b7c8,46,48),(0xaadd467475c6d,46,57),(0x5f335c872e7f9,46,58),(0x100614a95dd530,46,60),(0x98017e7dceb6d,47,51),(0x299c4b2c42efb8,48,50),(0x1b161717476bc0,48,51),(0x2ad0ba38810ea,49,51),(0x3785c9ef7938,50,52),(0x30cd661a03308,50,54),(0x1b1185337154d7,50,57),(0x1ecd1b881541b0,50,59),(0x125bf2e1aaa6cb,51,57),(0xcef16783d3256,52,52),(0x555f69c7f2248,52,59),(0x80a0b9c381611,53,53),(0x1b0696a15d9d8d,54,60),(0x1bf463ddc197c8,56,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x56e00cfa8f1cc,![3,-3,-3,0,0,1,0,0,1,0,1,-4,0]),(0xab479bf32cc4,![2,0,4,-4,-2,0,-3,2,0,-3,1,-2,1])]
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
theorem conclusion : AffineWireTree.Solves t13572 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13572

namespace W113Vega13.C00.N13573
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13573
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13573.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xc3914e73e2eb1bfcf2cdad32,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x294330ca860827d32c01f7b4,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020138020304]⟩,⟨2,0xac493cbba7be1d6ceeb58afc,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x2ea3c4d8cde74661a2d5d407c,0x1011010200111,[.raw 2 0x1d77fd5 21 0x537053605330a22021804160215020e0f11013b02]⟩,⟨2,0x40d79964b3692a1b656db95e6,0x110101010002,[.raw 2 0x35dddff 8 0x136020131020304]⟩,⟨2,0x2d10eb1ade2e1a62fa9660cbe,0x110101020001,[.raw 2 0x35ddffd 10 0x1360201330203020206]⟩,⟨2,0x1b43d46aac639e2c28a56d66c,0x2110010001111,[.raw 2 0x35f7f55 6 0x13402013802]⟩,⟨2,0x11d63401a5ca7ea30faac6c6,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x435b3edb37653fa3e6ee0811e,0x1001102111000,[.raw 2 0x1f5f57f 8 0x138020304012d02]⟩,⟨2,0x7ff167aa431af7cc4248508,0x1001010111020,[.raw 2 0x1f7757f 8 0x133020304013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13573.length) := [(0x31eb4d7bc01f9a324698d94c4,3,24),(0xf02fb92b3e94d538432968dd8,3,36),(0x3afdd5079a8968e136bab623c,3,47),(0x39551acd8f0ddf097e09a9e5ce,3,49),(0x188a41ac586d2ae289cda5a234,3,52),(0x37f4f39d539141d9d1492aaa16,3,59),(0x98aff6ee637ed4a28700ac9b8,6,24),(0x6d6a5e253d492fc9aa5213ec,14,45),(0xa612b269847833f0e7d8b66a0,14,48),(0x6b3217eb778b8fc8999c71cf0,14,58),(0x72930d3a820fef583a29b8ca6,18,51),(0xf5d7d325c918d95a257b18e2,19,51),(0x28a90946d6d6cb09f3ca97754,20,48),(0x8d11e558feecf6d6c395873d0,22,34),(0x6e575c4beb856212c792a0854,22,50),(0x35bcbe08f2e10b3e38175ceec,22,52),(0x1feb55dbb69b68a7c17a64886,22,59),(0x278a014ced1f34e5c8d235036,23,51),(0x6cc3817257b4d0a5b65573bc,24,24),(0x13bf1c5b88b1afd5b95107c80,24,33),(0x34c7ac0674e7c9607c0a13c,24,39),(0xd1b5fda2b919a746254c47838,24,45),(0x2dfa01b25b1b4798ca68053ec,24,46),(0xb444c3699de3817a57e90e300,24,51),(0x4e64a36571e7582528c759682,24,58),(0x165e9de8f8a6a78d9a9f36ed04,24,59),(0x9760620d57420b7bfb182b52,27,51),(0xfb624a2f5eeca001234203d84,29,36),(0x1c527cf5b725cdb5cb083c0,29,39),(0x76b6dd0ff0c444ee5e917629e,29,45),(0xf46ed59042ef0c9ca3b46e62,29,49),(0x2975d3d5e92b8c259eccf6bce,29,50),(0x9b7ea4d1cbc848c7aa8d5e4e4,29,59),(0x26896a57286d645e83ef37af4,31,51),(0x1120bca64eca4d4b2b749d44c4,32,36),(0x448f51555c36b3efedb71e7a,32,39),(0x37955223a35f9cb4e5bd8342a,32,48),(0x71bc9eceb924d969d8a7c41b6,32,49),(0x8b2f3e15f1833261d5df9a908,32,58),(0x593df954c47fea75cfe3981d8,32,59),(0x71746853bfcf91e94217fecd0,34,53),(0x909bac40571d09122039f9770,34,54),(0xb8d3d218deddaadf501a63a0,34,57),(0x3407911227d34f832f926a16c,35,50),(0x59f90cfba3e724457b59b88f6,36,46),(0x16a6ddbb3960392899de0892,38,48),(0x2b90c605eeae323bbf3c7f1f,39,43),(0x155b039b94735fc923129afe,39,46),(0x47f12758faad4b6d539d369c,39,51),(0x4f95e691fcc8ceb55a6b6eab,39,54),(0x234ae296343b27dbef6673a5,39,57),(0x3e73098825ab6dd612264ae7,42,51),(0x9c040f6643fd736b5c2b6708,43,48),(0x567c01b81cec1dabb018d91ad,43,50),(0x439523fe7c4e89869e3a149c,43,52),(0x4ff33d09ad94520dd78447789,44,45),(0x11f1684361852728db98cbe374,45,45),(0xdc0629ccae80b4f5b143a4351,45,58),(0xafb5b9238ec247e7bdaee329a,46,47),(0x4893b3d6cf61aea4b98cceb3b,46,48),(0x65ffd2bf735142b9c7d79db59,46,49),(0x126b6d3c17d746e8446ee1544,46,50),(0xa55efda5bed70e1784285572a,46,52),(0xffe07251439405fbc539b35e3,46,59),(0xf74c9a3f48b2fcd93908917b8,47,52),(0x1a33d6c79985e22370eb04a750,47,57),(0x5ae756f519d1b8b7259082358,48,48),(0x2b291b0597b679a726a032bc4d,48,51),(0x22b2bf290a8f0c49d4e435cbe3,48,54),(0x4f48fd82eb20e04d23d7e04a0,48,55),(0x21199c7b56b1f76d059ccf90c0,49,51),(0x48df4ee40f7ee352cb121cb6d,50,52),(0x1ab2789e12504b0e853e04daef,50,54),(0x2d6140abfe6dc79e18d4832d6,50,57),(0x1a5ea759ec7426f033664e9d1,51,56),(0x1e9be0c74a670739971d4c0320,51,58),(0xf3c924592c59d86c479c43e6,57,59),(0xad9b0d2edd2ceee4810ca2d8d,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2d9381323fef276c54fb938,![15,-5,-21,32,0,-8,30,3,-7,-13,-20,-40,27]),(0x2eb6e2bff200b12d3f14af8,![0,15,10,31,4,3,-11,-18,-20,9,-19,40,8]),(0x9009a76249e57f1292ce92c,![2,-4,-40,-29,18,-6,39,-23,-11,3,1,29,-9])]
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
theorem conclusion : AffineWireTree.Solves t13573 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13573

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve13573 : AffineWireTree.Solves t13573 goal := N13573.conclusion
theorem solve13572 : AffineWireTree.Solves t13572 goal := N13572.conclusion
theorem solve13571 : AffineWireTree.Solves t13571 goal := N13571.conclusion
theorem solve13570 : AffineWireTree.Solves t13570 goal := N13570.conclusion
theorem solve13569 : AffineWireTree.Solves t13569 goal := AffineWireTree.combine t13569 l13569 goal solve13570 solve13571
theorem solve13568 : AffineWireTree.Solves t13568 goal := N13568.conclusion
theorem solve13567 : AffineWireTree.Solves t13567 goal := AffineWireTree.combine t13567 l13567 goal solve13568 solve13569
theorem solve13566 : AffineWireTree.Solves t13566 goal := AffineWireTree.combine t13566 l13566 goal solve13567 solve13572
theorem solve13565 : AffineWireTree.Solves t13565 goal := AffineWireTree.combine t13565 l13565 goal solve13566 solve13573
theorem solve13564 : AffineWireTree.Solves t13564 goal := N13564.conclusion
theorem solve13563 : AffineWireTree.Solves t13563 goal := N13563.conclusion
theorem solve13562 : AffineWireTree.Solves t13562 goal := AffineWireTree.combine t13562 l13562 goal solve13563 solve13564
theorem solve13561 : AffineWireTree.Solves t13561 goal := AffineWireTree.combine t13561 l13561 goal solve13562 solve13565
theorem solve13560 : AffineWireTree.Solves t13560 goal := N13560.conclusion
theorem solve13559 : AffineWireTree.Solves t13559 goal := N13559.conclusion
theorem solve13558 : AffineWireTree.Solves t13558 goal := N13558.conclusion
theorem solve13557 : AffineWireTree.Solves t13557 goal := N13557.conclusion
theorem solve13556 : AffineWireTree.Solves t13556 goal := N13556.conclusion
theorem solve13555 : AffineWireTree.Solves t13555 goal := AffineWireTree.combine t13555 l13555 goal solve13556 solve13557
theorem solve13554 : AffineWireTree.Solves t13554 goal := AffineWireTree.combine t13554 l13554 goal solve13555 solve13558
theorem solve13553 : AffineWireTree.Solves t13553 goal := AffineWireTree.combine t13553 l13553 goal solve13554 solve13559
theorem solve13552 : AffineWireTree.Solves t13552 goal := N13552.conclusion
theorem solve13551 : AffineWireTree.Solves t13551 goal := AffineWireTree.combine t13551 l13551 goal solve13552 solve13553
theorem solve13550 : AffineWireTree.Solves t13550 goal := N13550.conclusion
theorem solve13549 : AffineWireTree.Solves t13549 goal := AffineWireTree.combine t13549 l13549 goal solve13550 solve13551
theorem solve13548 : AffineWireTree.Solves t13548 goal := AffineWireTree.combine t13548 l13548 goal solve13549 solve13560
theorem solve13547 : AffineWireTree.Solves t13547 goal := AffineWireTree.combine t13547 l13547 goal solve13548 solve13561
theorem solve13546 : AffineWireTree.Solves t13546 goal := N13546.conclusion
theorem solve13545 : AffineWireTree.Solves t13545 goal := N13545.conclusion
theorem solve13544 : AffineWireTree.Solves t13544 goal := AffineWireTree.combine t13544 l13544 goal solve13545 solve13546
theorem solve13543 : AffineWireTree.Solves t13543 goal := N13543.conclusion
theorem solve13542 : AffineWireTree.Solves t13542 goal := AffineWireTree.combine t13542 l13542 goal solve13543 solve13544
theorem solve13541 : AffineWireTree.Solves t13541 goal := N13541.conclusion
theorem solve13540 : AffineWireTree.Solves t13540 goal := AffineWireTree.combine t13540 l13540 goal solve13541 solve13542
theorem solve13539 : AffineWireTree.Solves t13539 goal := N13539.conclusion
theorem solve13538 : AffineWireTree.Solves t13538 goal := AffineWireTree.combine t13538 l13538 goal solve13539 solve13540
theorem solve13537 : AffineWireTree.Solves t13537 goal := AffineWireTree.combine t13537 l13537 goal solve13538 solve13547
theorem solve13536 : AffineWireTree.Solves t13536 goal := N13536.conclusion
theorem solve13535 : AffineWireTree.Solves t13535 goal := N13535.conclusion
theorem solve13534 : AffineWireTree.Solves t13534 goal := AffineWireTree.combine t13534 l13534 goal solve13535 solve13536
theorem solve13533 : AffineWireTree.Solves t13533 goal := AffineWireTree.combine t13533 l13533 goal solve13534 solve13537
theorem solve13532 : AffineWireTree.Solves t13532 goal := N13532.conclusion
theorem solve13531 : AffineWireTree.Solves t13531 goal := N13531.conclusion
theorem solve13530 : AffineWireTree.Solves t13530 goal := AffineWireTree.combine t13530 l13530 goal solve13531 solve13532
theorem solve13529 : AffineWireTree.Solves t13529 goal := N13529.conclusion
theorem solve13528 : AffineWireTree.Solves t13528 goal := N13528.conclusion
theorem solve13527 : AffineWireTree.Solves t13527 goal := N13527.conclusion
theorem solve13526 : AffineWireTree.Solves t13526 goal := AffineWireTree.combine t13526 l13526 goal solve13527 solve13528
theorem solve13525 : AffineWireTree.Solves t13525 goal := AffineWireTree.combine t13525 l13525 goal solve13526 solve13529
theorem solve13524 : AffineWireTree.Solves t13524 goal := N13524.conclusion
theorem solve13523 : AffineWireTree.Solves t13523 goal := N13523.conclusion
theorem solve13522 : AffineWireTree.Solves t13522 goal := AffineWireTree.combine t13522 l13522 goal solve13523 solve13524
theorem solve13521 : AffineWireTree.Solves t13521 goal := N13521.conclusion
theorem solve13520 : AffineWireTree.Solves t13520 goal := AffineWireTree.combine t13520 l13520 goal solve13521 solve13522
theorem solve13519 : AffineWireTree.Solves t13519 goal := AffineWireTree.combine t13519 l13519 goal solve13520 solve13525
theorem solve13518 : AffineWireTree.Solves t13518 goal := N13518.conclusion
theorem solve13517 : AffineWireTree.Solves t13517 goal := N13517.conclusion
theorem solve13516 : AffineWireTree.Solves t13516 goal := AffineWireTree.combine t13516 l13516 goal solve13517 solve13518
theorem solve13515 : AffineWireTree.Solves t13515 goal := N13515.conclusion
theorem solve13514 : AffineWireTree.Solves t13514 goal := AffineWireTree.combine t13514 l13514 goal solve13515 solve13516
theorem solve13513 : AffineWireTree.Solves t13513 goal := N13513.conclusion
theorem solve13512 : AffineWireTree.Solves t13512 goal := N13512.conclusion
theorem solve13511 : AffineWireTree.Solves t13511 goal := AffineWireTree.combine t13511 l13511 goal solve13512 solve13513
theorem solve13510 : AffineWireTree.Solves t13510 goal := AffineWireTree.combine t13510 l13510 goal solve13511 solve13514
theorem solve13509 : AffineWireTree.Solves t13509 goal := N13509.conclusion
theorem solve13508 : AffineWireTree.Solves t13508 goal := N13508.conclusion
theorem solve13507 : AffineWireTree.Solves t13507 goal := AffineWireTree.combine t13507 l13507 goal solve13508 solve13509
theorem solve13506 : AffineWireTree.Solves t13506 goal := AffineWireTree.combine t13506 l13506 goal solve13507 solve13510
theorem solve13505 : AffineWireTree.Solves t13505 goal := AffineWireTree.combine t13505 l13505 goal solve13506 solve13519
theorem solve13504 : AffineWireTree.Solves t13504 goal := AffineWireTree.combine t13504 l13504 goal solve13505 solve13530
theorem solve13503 : AffineWireTree.Solves t13503 goal := AffineWireTree.combine t13503 l13503 goal solve13504 solve13533
theorem solve13502 : AffineWireTree.Solves t13502 goal := N13502.conclusion
theorem solve13501 : AffineWireTree.Solves t13501 goal := N13501.conclusion
theorem solve13500 : AffineWireTree.Solves t13500 goal := AffineWireTree.combine t13500 l13500 goal solve13501 solve13502
theorem solve13499 : AffineWireTree.Solves t13499 goal := N13499.conclusion
theorem solve13498 : AffineWireTree.Solves t13498 goal := N13498.conclusion
theorem solve13497 : AffineWireTree.Solves t13497 goal := N13497.conclusion
theorem solve13496 : AffineWireTree.Solves t13496 goal := N13496.conclusion
theorem solve13495 : AffineWireTree.Solves t13495 goal := AffineWireTree.combine t13495 l13495 goal solve13496 solve13497
theorem solve13494 : AffineWireTree.Solves t13494 goal := AffineWireTree.combine t13494 l13494 goal solve13495 solve13498
theorem solve13493 : AffineWireTree.Solves t13493 goal := AffineWireTree.combine t13493 l13493 goal solve13494 solve13499
theorem solve13492 : AffineWireTree.Solves t13492 goal := AffineWireTree.combine t13492 l13492 goal solve13493 solve13500
theorem solve13491 : AffineWireTree.Solves t13491 goal := N13491.conclusion
theorem solve13490 : AffineWireTree.Solves t13490 goal := N13490.conclusion
theorem solve13489 : AffineWireTree.Solves t13489 goal := N13489.conclusion
theorem solve13488 : AffineWireTree.Solves t13488 goal := N13488.conclusion
theorem solve13487 : AffineWireTree.Solves t13487 goal := AffineWireTree.combine t13487 l13487 goal solve13488 solve13489
theorem solve13486 : AffineWireTree.Solves t13486 goal := N13486.conclusion
theorem solve13485 : AffineWireTree.Solves t13485 goal := AffineWireTree.combine t13485 l13485 goal solve13486 solve13487
theorem solve13484 : AffineWireTree.Solves t13484 goal := N13484.conclusion
theorem solve13483 : AffineWireTree.Solves t13483 goal := N13483.conclusion
theorem solve13482 : AffineWireTree.Solves t13482 goal := AffineWireTree.combine t13482 l13482 goal solve13483 solve13484
theorem solve13481 : AffineWireTree.Solves t13481 goal := AffineWireTree.combine t13481 l13481 goal solve13482 solve13485
theorem solve13480 : AffineWireTree.Solves t13480 goal := AffineWireTree.combine t13480 l13480 goal solve13481 solve13490
theorem solve13479 : AffineWireTree.Solves t13479 goal := N13479.conclusion
theorem solve13478 : AffineWireTree.Solves t13478 goal := AffineWireTree.combine t13478 l13478 goal solve13479 solve13480
theorem solve13477 : AffineWireTree.Solves t13477 goal := N13477.conclusion
theorem solve13476 : AffineWireTree.Solves t13476 goal := AffineWireTree.combine t13476 l13476 goal solve13477 solve13478
theorem solve13475 : AffineWireTree.Solves t13475 goal := AffineWireTree.combine t13475 l13475 goal solve13476 solve13491
theorem solve13474 : AffineWireTree.Solves t13474 goal := AffineWireTree.combine t13474 l13474 goal solve13475 solve13492
theorem solve13473 : AffineWireTree.Solves t13473 goal := AffineWireTree.combine t13473 l13473 goal solve13474 solve13503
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
    have v11714 : Valid t11714 x := by
      refine push_valid 38 t8832 ⟨negLinear l8832, true⟩ x v8832 ?_
      change 0 < evalLinear (negLinear l8832) x
      rw [evalLinear_neg, e8832]
      exact neg_pos.mpr (hneg 5771 (by decide))
    have e11714 : evalLinear l11714 x = signedMass w 4920 := eval_mask w 4920 l11714 (by decide +kernel)
    have v12104 : Valid t12104 x := by
      refine push_valid 38 t11714 ⟨negLinear l11714, true⟩ x v11714 ?_
      change 0 < evalLinear (negLinear l11714) x
      rw [evalLinear_neg, e11714]
      exact neg_pos.mpr (hneg 4920 (by decide))
    have e12104 : evalLinear l12104 x = signedMass w 7512 := eval_mask w 7512 l12104 (by decide +kernel)
    have v12105 : Valid t12105 x := by
      refine push_valid 38 t12104 ⟨l12104, false⟩ x v12104 ?_
      change 0 ≤ evalLinear l12104 x
      rw [e12104]
      exact hpos 7512 (by decide)
    have e12105 : evalLinear l12105 x = signedMass w 4921 := eval_mask w 4921 l12105 (by decide +kernel)
    have v12106 : Valid t12106 x := by
      refine push_valid 38 t12105 ⟨l12105, false⟩ x v12105 ?_
      change 0 ≤ evalLinear l12105 x
      rw [e12105]
      exact hpos 4921 (by decide)
    have e12106 : evalLinear l12106 x = signedMass w 1423 := eval_mask w 1423 l12106 (by decide +kernel)
    have v12107 : Valid t12107 x := by
      refine push_valid 38 t12106 ⟨l12106, false⟩ x v12106 ?_
      change 0 ≤ evalLinear l12106 x
      rw [e12106]
      exact hpos 1423 (by decide)
    have e12107 : evalLinear l12107 x = signedMass w 4775 := eval_mask w 4775 l12107 (by decide +kernel)
    have v12108 : Valid t12108 x := by
      refine push_valid 38 t12107 ⟨l12107, false⟩ x v12107 ?_
      change 0 ≤ evalLinear l12107 x
      rw [e12107]
      exact hpos 4775 (by decide)
    have e12108 : evalLinear l12108 x = signedMass w 4412 := eval_mask w 4412 l12108 (by decide +kernel)
    have v12736 : Valid t12736 x := by
      refine push_valid 38 t12108 ⟨negLinear l12108, true⟩ x v12108 ?_
      change 0 < evalLinear (negLinear l12108) x
      rw [evalLinear_neg, e12108]
      exact neg_pos.mpr (hneg 4412 (by decide))
    have e12736 : evalLinear l12736 x = signedMass w 3405 := eval_mask w 3405 l12736 (by decide +kernel)
    have v13472 : Valid t13472 x := by
      refine push_valid 38 t12736 ⟨negLinear l12736, true⟩ x v12736 ?_
      change 0 < evalLinear (negLinear l12736) x
      rw [evalLinear_neg, e12736]
      exact neg_pos.mpr (hneg 3405 (by decide))
    have e13472 : evalLinear l13472 x = signedMass w 7311 := eval_mask w 7311 l13472 (by decide +kernel)
    have v13473 : Valid t13473 x := by
      refine push_valid 38 t13472 ⟨l13472, false⟩ x v13472 ?_
      change 0 ≤ evalLinear l13472 x
      rw [e13472]
      exact hpos 7311 (by decide)
    exact solve13473 x (fun j => hw.nonneg _) (weights_mass w hw) v13473
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1.H3 := W113Vega13.PhysicalCase.solution
