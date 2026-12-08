import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
def t14064 := AffineClosure.negative t12106 l12106
def l14064 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t14065 := AffineClosure.positive t14064 l14064
def l14065 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t14066 := AffineClosure.positive t14065 l14065
def l14066 : Linear 13 := ![1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t14067 := AffineClosure.positive t14066 l14066
def l14067 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,-1]
def t14068 := AffineClosure.positive t14067 l14067
def l14068 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t14069 := AffineClosure.positive t14068 l14068
def l14069 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t14070 := AffineClosure.positive t14069 l14069
def l14070 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14071 := AffineClosure.positive t14070 l14070
def t14072 := AffineClosure.negative t14070 l14070
def l14072 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14073 := AffineClosure.positive t14072 l14072
def l14073 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t14074 := AffineClosure.positive t14073 l14073
def t14075 := AffineClosure.negative t14073 l14073
def t14076 := AffineClosure.negative t14072 l14072
def t14077 := AffineClosure.negative t14069 l14069
def l14077 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t14078 := AffineClosure.positive t14077 l14077
def l14078 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14079 := AffineClosure.positive t14078 l14078
def t14080 := AffineClosure.negative t14078 l14078
def l14080 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t14081 := AffineClosure.positive t14080 l14080
def t14082 := AffineClosure.negative t14080 l14080
def l14082 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t14083 := AffineClosure.positive t14082 l14082
def t14084 := AffineClosure.negative t14082 l14082
def t14085 := AffineClosure.negative t14077 l14077
def l14085 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t14086 := AffineClosure.positive t14085 l14085
def l14086 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,1,1]
def t14087 := AffineClosure.positive t14086 l14086
def l14087 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t14088 := AffineClosure.positive t14087 l14087
def t14089 := AffineClosure.negative t14087 l14087
def t14090 := AffineClosure.negative t14086 l14086
def t14091 := AffineClosure.negative t14085 l14085
def l14091 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t14092 := AffineClosure.positive t14091 l14091
def t14093 := AffineClosure.negative t14091 l14091
def t14094 := AffineClosure.negative t14068 l14068
def l14094 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14095 := AffineClosure.positive t14094 l14094
def l14095 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14096 := AffineClosure.positive t14095 l14095
def t14097 := AffineClosure.negative t14095 l14095
def l14097 : Linear 13 := ![-1,-1,-1,1,1,1,1,1,-1,-1,-1,-1,1]
def t14098 := AffineClosure.positive t14097 l14097
def l14098 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t14099 := AffineClosure.positive t14098 l14098
def t14100 := AffineClosure.negative t14098 l14098
def t14101 := AffineClosure.negative t14097 l14097
def t14102 := AffineClosure.negative t14094 l14094
end W113Vega13.C00

namespace W113Vega13.C00.N14071
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14071
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14071.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,38350,0x1001010121100,[.raw 2 0x1f7775f 10 0x1370202040135022404]⟩,⟨2,0x2da77,0x1001020111000,[.raw 2 0x1f7f57f 21 0x137023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,53555,0x1001010121000,[.raw 2 0x1f7777f 25 0x1370205360a320a31052d052c0a2406210220061d060e1915]⟩,⟨2,36081,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,97616,0x1001120111000,[.raw 2 0x1f5f57f 26 0x1fa374b2f0229032701c824141f1e1d0a1b321802ac13012d02]⟩,⟨2,0x26c0d,0x100102111000,[.raw 2 0x37df57f 8 0x13402012b020204]⟩,⟨2,41708,0x1001010200111,[.raw 2 0x1f77fd5 23 0x133021e36193537341e2e01290a230a20021d0a165513]⟩,⟨2,0x26490,0x110101020011,[.raw 2 0x35ddff5 10 0x1350224040137020204]⟩,⟨2,2288,0x1020110101100,[.raw 2 0x1fd775f 10 0x1360133012e06013502]⟩,⟨2,78543,0x100101211000,[.raw 2 0x37ddd7f 21 0x134020536053205310a22021d02160215040e0f11]⟩,⟨2,71310,0x1011010200111,[.raw 2 0x1d77fd5 21 0x536053205310a22021d02160215040e0f11013402]⟩,⟨2,78000,0x121001010011,[.raw 2 0x377ddf5 10 0x1350201360133012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14071.length) := [(4953,0,0),(10136,0,1),(10544,0,2),(9850,0,3),(9302,0,4),(10151,0,5),(9395,0,6),(9692,0,7),(9221,0,8),(9156,0,9),(9847,0,10),(9703,0,11),(10128,0,12),(0x6224e,0,46),(4654,1,1),(9674,1,2),(10602,1,3),(10042,1,4),(9849,1,5),(9581,1,6),(9414,1,7),(10033,1,8),(9324,1,9),(9493,1,10),(9553,1,11),(9652,1,12),(3922,2,2),(9574,2,3),(9712,2,4),(9227,2,5),(9959,2,6),(9604,2,7),(10098,2,8),(10577,2,9),(10717,2,10),(9125,2,11),(9358,2,12),(0x16236a,2,55),(5009,3,3),(9018,3,4),(9040,3,5),(10440,3,6),(11218,3,7),(7882,3,8),(10379,3,9),(9269,3,10),(0x637023,3,11),(9146,3,12),(0x1297f1,3,34),(0xa03b00,3,36),(0x5b9e4,3,50),(0x12eb48,3,52),(0x1fd406,3,55),(4643,4,4),(9195,4,5),(10617,4,6),(10712,4,7),(8426,4,8),(10301,4,9),(9467,4,10),(10953,4,11),(9334,4,12),(4836,5,5),(10068,5,6),(9443,5,7),(10015,5,8),(9914,5,9),(10446,5,10),(9470,5,11),(9713,5,12),(4828,6,6),(8907,6,7),(10185,6,8),(9024,6,9),(9024,6,10),(9940,6,11),(9791,6,12),(0x8af4e,6,55),(5252,7,7),(9937,7,8),(10138,7,9),(8637,7,10),(9335,7,11),(8982,7,12),(4771,8,8),(10126,8,9),(10518,8,10),(10097,8,11),(9524,8,12),(4843,9,9),(8709,9,10),(9592,9,11),(9339,9,12),(0x24a253,9,36),(5297,10,10),(8744,10,11),(11307,10,12),(5005,11,11),(9245,11,12),(0x30ecb,11,43),(0x247d9,11,46),(5729,12,12),(0x4b653,14,43),(0x55ece,14,48),(95081,14,50),(0x1b034,14,51),(0x240ff,17,36),(6611,17,50),(86726,22,29),(0xa0433,24,48),(21306,25,48),(0x1dc16,29,29),(2260,29,39),(0x3bf05,29,43),(73186,29,46),(0x427e9,29,47),(0xa01aa,29,48),(63643,29,50),(90144,29,54),(0x52f7c,31,48),(69815,32,50),(58910,33,34),(54009,33,46),(0x2cb09,33,47),(0x2c330,33,48),(94553,33,50),(0x9bf92,34,43),(0x1e535,36,39),(0x1ce645,36,47),(0x17c63c,36,54),(3036,39,44),(379,39,45),(32813,39,49),(1889,39,52),(42191,43,48),(95766,43,49),(0x20a57,43,51),(0xadda2,44,47),(0xac414,44,48),(0x5bbaf,44,55),(0x315ef,45,46),(0xcbe93,45,47),(0x197e4,46,46),(14696,46,49),(0x4da7e,46,52),(52948,46,53),(0x159889,47,49),(0xfb496,47,50),(0xd850e,47,53),(0x94dc4,47,54),(0x1bbf09,47,55),(0x49776,48,50),(0xfcd91,48,52),(0xd394a,48,55),(0x7e37c,49,55),(0xa8030,52,54),(0x318b0,54,54),(0x546df,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(38309,![3,1,0,2,1,0,-2,0,-3,-2,0,4,2]),(47223,![0,4,-3,0,-1,3,-1,-2,-1,1,3,0,-2]),(184,![1,-40,34,1,9,-27,9,21,13,-7,-30,5,17]),(328,![7,-12,0,-20,-7,-5,-9,-4,1,-2,33,-20,40]),(8642,![1,3,-1,1,3,-1,-1,1,-4,4,-3,-4,3]),(158,![10,-28,-40,3,1,-22,19,15,-14,21,16,13,-10]),(554,![28,21,-9,36,1,-3,12,-16,-40,-29,9,12,34]),(298,![4,15,9,-29,-21,27,-1,-40,24,-20,29,-15,14]),(117,![22,7,-40,-10,4,-19,10,-2,8,18,15,-14,-2]),(60,![7,-20,-9,40,40,7,-22,-26,37,-15,-14,-23,0]),(81,![30,22,15,19,-25,11,-40,28,-7,8,6,-38,-15])]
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
theorem conclusion : AffineWireTree.Solves t14071 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14071

namespace W113Vega13.C00.N14074
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14074
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14074.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xf1b09ff3671a270,0x1001010121100,[.raw 2 0x1f7775f 8 0x138020135022404]⟩,⟨2,0x552af5212e41a30,0x1001010111200,[.raw 2 0x1f7757f 6 0x13802013702]⟩,⟨2,0x323c34bd0183e02,0x1001010111002,[.raw 2 0x1f7757f 8 0x131020304013702]⟩,⟨2,0x6b4592fbe7da160,0x110101020011,[.raw 2 0x35ddff5 8 0x135022404013802]⟩,⟨2,0x3771b231f83a34a,0x1001010110002,[.raw 2 0x1f775ff 8 0x131020137020304]⟩,⟨2,0x4f12876bc47ee42,0x110101001112,[.raw 2 0x35ddf57 8 0x137020304013102]⟩,⟨2,0xe0878bb6d2e038,0x100102111100,[.raw 2 0x37df55f 10 0x1380137013406012b02]⟩,⟨2,0x7720e3c27ff554,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x3e2b9b3b4c3974,0x1001010101102,[.raw 2 0x1f7775f 8 0x139020135022404]⟩,⟨2,0x9abdcec2e9057a4,0x1020110101100,[.raw 2 0x1fd775f 10 0x1360133012e06013502]⟩,⟨2,0xa9c7e8868834644,0x1121001010011,[.raw 2 0x177ddf5 10 0x1350133012e06013602]⟩,⟨2,0x4b8ec25e47b6f12,0x100101211000,[.raw 2 0x37ddd7f 21 0x134020536053205310a22021d02160215040e0f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14074.length) := [(0x11e000f1cfdc81aac,1,3),(0xf00b789c8a33ab8,1,43),(0x10a1f8e7a316226f4,3,11),(0x149b00b1493fb68c,3,13),(0xba8f2281717f1e44,3,36),(0x103e5e126e5087e2e,3,45),(0xbabb625071ddd124,3,46),(0xb890886b0d790604,3,49),(0x39fb80d4ae16d828,11,46),(0x5cc507bafd490570,11,50),(0xe6aedb822ca91f8,11,55),(0x2fc76d89eea18c0e,13,48),(0x149bc1e1875f5b88,16,35),(0x9830f2494c248b4,16,45),(0x51a7dfeb430440e,16,55),(0xffdf66862adbdac,16,57),(0x3548222100b00f2,19,48),(0xff95b13dcb18f4c,20,43),(0x25a6fe3b4aff0960,22,36),(0x10e11aa15f38a56,22,43),(0xed2eab4e716e05a,22,49),(0x8b32ddb9b9221c,24,39),(0x2f478aab8ecefe60,24,48),(0x26ee49219dc910e,24,54),(0x139560e7aac3bfae,25,48),(0xf5b962eb87dcd4a,25,57),(0x18914d349d84cc0,29,29),(0x16e7f6f3b516cc9c,29,43),(0x25c087270c9d6ac,29,47),(0x12a3eb5100dfa58c,29,48),(0x3181944b375e794,29,52),(0x19c4bc5f3bf3554,29,54),(0x1078768b8e815cfe,31,48),(0x25a77baa87f35a,32,52),(0x641140ffae15b9e,33,48),(0x2e55488311efd19c,34,34),(0xcec3841b750e6a8,34,35),(0x3b1b0d53aa890fd8,34,43),(0x9078c731d88f7d4,35,51),(0x6ac680fc8a6a8d38,36,48),(0x735544a3752ea254,36,54),(0x2997259120b3f5d2,36,55),(0xcb9ee0e3d4b13bd2,36,57),(0x65eb60de43a28e,39,45),(0x2f185a4e57b1cc3,39,51),(0x2c8e8a883ce66d1,39,52),(0x2bb14440661b9c8,39,54),(0x189454ad6bd5c4,41,48),(0x11f8348910c89385,43,43),(0x2a32c2936e0d9d7,43,47),(0x9e467ae43477948,43,51),(0x15f794daca43b295,44,48),(0x5e0410c02b1b0e,44,52),(0xb4d745ba8523151,45,55),(0x4d304d455b70f826,45,57),(0xd4de0ed525d9302,46,46),(0x3bea996a653acdb8,46,50),(0x11394665b6354880,46,55),(0xedd788ec43ac363,46,57),(0x24eb16eac5b67ba6,47,47),(0xa961b2bdbfd9568,47,50),(0x33456790f5c19a38,47,53),(0xd437a63ac55629a,47,54),(0x2e88ea8540725206,48,49),(0xb6b262916bc8a8c,48,50),(0x191233601972ac4,49,57),(0x2a2c99b57d086ac4,50,50),(0x20aefe6005f3c77,50,52),(0x4198cad7c1c63ac,50,53),(0xa2f6fd848f85754,50,55),(0x1e17d0a571a62198,50,57),(0x2aa4aeeedbb8e0eb,52,52),(0x2c72d6133cec0391,52,53),(0x4f40e8816b766816,52,54),(0x75746f60bc0a476,52,55),(0x2961e2ef79ca2737,52,57),(0x4701ec795d4cff2,54,54),(0x153243dd4bfd5fe9,54,57),(0x268da07c805bf58,55,55),(0xccfef22b8cf76c84,56,57)]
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
theorem conclusion : AffineWireTree.Solves t14074 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14074

namespace W113Vega13.C00.N14075
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14075
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14075.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x652666b,0x1001010111200,[.raw 2 0x1f7757f 6 0x13802013702]⟩,⟨2,0x6c28c58,0x1001010111002,[.raw 2 0x1f7757f 8 0x131020304013702]⟩,⟨2,0x8b9e6e,0x100102111100,[.raw 2 0x37df55f 10 0x1380137013406012b02]⟩,⟨2,0xd7fc004,0x110101020011,[.raw 2 0x35ddff5 8 0x139020004013802]⟩,⟨2,0x28694c6,0x110101000211,[.raw 2 0x35ddff5 6 0x13702013802]⟩,⟨2,0x474815c,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x396b378,0x100102111000,[.raw 2 0x37df57f 10 0x1340201380137012b06]⟩,⟨2,0x95da562,0x100101211000,[.raw 2 0x37ddd7f 29 0x134021e390537233605331e323c310530192c012a0c1d2e16180e7819]⟩,⟨2,0x7408905,0x1020110101100,[.raw 2 0x1fd775f 10 0x1360133012e06013502]⟩,⟨2,0x30d4b09,0x1011010200111,[.raw 2 0x1d77fd5 29 0x1e390537233605331e323c310530192c012a0c1d2e16180e7819013402]⟩,⟨2,0x53bf5e,0x121001010011,[.raw 2 0x377ddf5 10 0x1350201360133012e06]⟩,⟨2,0x1e97663,0x1121001010011,[.raw 2 0x177ddf5 10 0x1350133012e06013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14075.length) := [(0xf97d4,0,0),(0x1f3799,0,1),(0x1f3ab2,0,2),(0x1f37d2,0,3),(0x1f3489,0,4),(0x1f381a,0,5),(0x1f3ce9,0,6),(0x1f397d,0,7),(0x1f37bd,0,8),(0x1f35db,0,9),(0x1f3840,0,10),(0x1f3b24,0,11),(0x1f37cb,0,12),(0xfa040,1,1),(0x1f301d,1,2),(0x1f373c,1,3),(0x1f37f0,1,4),(0x1f3cad,1,5),(0x1f34bc,1,6),(0x1f32dc,1,7),(0x1f36cc,1,8),(0x1f36a6,1,9),(0x1f3eab,1,10),(0x1f33af,1,11),(0x1f376c,1,12),(0xfa2a6,2,2),(0x1f37c7,2,3),(0x1f3a31,2,4),(0x1f2fd4,2,5),(0x1f3bff,2,6),(0x1f3ab1,2,7),(0x1f36b1,2,8),(0x1f354d,2,9),(0x1f2dee,2,10),(0x1f3de8,2,11),(0x1f42a1,2,12),(0x53f6c71,2,47),(0xf975b,3,3),(0x1f35a1,3,4),(0x1f369b,3,5),(0x1f3903,3,6),(0x1f37aa,3,7),(0x1f3a2a,3,8),(0x1f39bd,3,9),(0x1f3947,3,10),(0x15ba8bdd5,3,11),(0x1f3dee,3,12),(0x1a3da625,3,16),(0xcbd6222,3,24),(0xb22d12,3,34),(0xe65923c0,3,36),(0x93faa20a,3,46),(0x1683e745e,3,49),(0x40da0d4c,3,50),(0xcb77d396,3,52),(0x34251265,3,57),(0xf998d,4,4),(0x1f38dd,4,5),(0x1f3864,4,6),(0x1f399e,4,7),(0x1f39f7,4,8),(0x1f36d7,4,9),(0x1f396b,4,10),(0x1f36e1,4,11),(0x1f3b10,4,12),(0xf9cdd,5,5),(0x1f3937,5,6),(0x1f3525,5,7),(0x1f3461,5,8),(0x1f3863,5,9),(0x1f3c9a,5,10),(0x1f37c6,5,11),(0x1f33f7,5,12),(0xf9924,6,6),(0x1f3750,6,7),(0x1f3cc9,6,8),(0x1f3863,6,9),(0x1f3371,6,10),(0x1f3359,6,11),(0x1f3a66,6,12),(0xf9cf0,7,7),(0x1f3a0a,7,8),(0x1f39d4,7,9),(0x1f34df,7,10),(0x1f3863,7,11),(0x1f3736,7,12),(0xf991b,8,8),(0x1f38f5,8,9),(0x1f3671,8,10),(0x1f3de0,8,11),(0x1f33ae,8,12),(0xf9d40,9,9),(0x1f38e7,9,10),(0x1f3774,9,11),(0x1f3232,9,12),(0xfa6d553,9,52),(0xf9f92,10,10),(0x1f34f6,10,11),(0x1f2fe9,10,12),(0xf9a30,11,11),(0x1f3e6b,11,12),(0x12cff093,11,43),(0x14bb3bbb,11,46),(0x33043bb1,11,48),(0x7c5b09c,11,50),(0xa360ea9,11,54),(0x1f67f56f,11,56),(0xfa143,12,12),(0x7110521,14,48),(0x430252d,14,49),(0x4321479,14,57),(0x6566963,16,54),(0x2527c11,22,36),(0x47421ee,22,49),(0x44b312,24,46),(0x44259a4c,24,48),(0x134d60e9,24,54),(0x17e3c2f,26,46),(0x1e95df0,29,29),(0x1b69726,29,43),(0xa1c505f,29,46),(0x8d01283,29,48),(0x76f3628,31,46),(0x2748e0dd,34,43),(0x109ef9fc,34,47),(0xdb39d9dd,36,48),(0xce944cb1,36,54),(0x3ed704,39,49),(0xf273bb,39,52),(0x725297,39,54),(0x1572af3c,43,48),(0x4d1a811,43,55),(0x4521f96,44,47),(0x5d05975,46,50),(0xc744f08,46,51),(0x150a2e33,46,52),(0x2afbb585,46,55),(0x273ab77b,47,49),(0x28fb4df5,47,50),(0xb4b1693,47,51),(0x15ff390a,47,53),(0x49bbf7c2,47,54),(0x33503823,47,56),(0x1d0256ae,47,57),(0xf3d4ce,48,48),(0x441ed78c,48,49),(0x171d7de,48,51),(0x464c9f83,48,52),(0x24571b8e,48,57),(0x22c46239,49,55),(0x30d1beb,51,54),(0xa683558,54,57),(0x5dbacc4c,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x37bb8,![17,-25,40,-3,22,-20,-12,10,-5,-7,-21,27,11]),(0x49a7b,![16,40,-4,17,10,9,-12,-21,-31,-30,8,15,34]),(0x4131b,![31,18,-18,4,-8,-18,20,-5,-22,-5,8,2,40]),(0x50fcfc,![2,0,0,-4,-1,0,0,-1,2,0,1,-2,-1]),(0xe2b76,![0,22,33,12,-40,22,-28,19,0,-21,4,-20,19]),(0x4a98e,![5,-28,35,7,-6,-27,20,17,6,-5,-31,15,40]),(0xd1aa3,![14,-3,-8,-40,-12,-18,5,17,2,9,20,-19,11]),(0x83dfc,![12,2,30,-3,-8,-6,14,-8,-8,-16,-21,0,40]),(0x9c013,![23,38,-34,-15,-2,-22,-4,-2,-20,13,40,-20,35]),(0x1c7b6,![28,9,0,23,40,-11,-11,-8,-35,-4,-12,27,-13]),(0x6415e,![15,7,-40,-10,-6,13,3,-6,1,-1,24,-2,-31]),(0x2c192,![40,30,-5,19,7,-1,-14,-9,-39,-24,5,20,27]),(0x11ee990,![4,-1,0,-1,1,1,-4,-1,3,1,-1,-3,1]),(13408,![36,-9,3,-12,10,8,-40,-12,29,9,-6,-33,13]),(0x48698,![1,5,-2,-40,-3,-9,11,-4,-10,10,5,0,19]),(51866,![2,-16,-24,9,40,1,18,-39,3,25,-28,21,4])]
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
theorem conclusion : AffineWireTree.Solves t14075 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14075

namespace W113Vega13.C00.N14076
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14076
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14076.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x2a1bac45c6ba9c,0x110101000012,[.raw 2 0x35ddff7 10 0x1380201310203020206]⟩,⟨2,0x2d52d76f2f6e3c,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0xa24b20910a574,0x1001210110100,[.raw 2 0x1f775df 25 0x5380536053205310530052d021d0618020e0a130138020304]⟩,⟨2,0xab25ee15608f4,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0x3a18b19955864,0x110101001012,[.raw 2 0x35ddf77 10 0x1380203040131020204]⟩,⟨2,0x274e66a9c45d8,0x100102111100,[.raw 2 0x37df55f 8 0x134020204012b02]⟩,⟨2,0x249faaf0dba84e,0x1001010110002,[.raw 2 0x1f775ff 8 0x131020137020304]⟩,⟨2,0xd383421846378,0x110101211000,[.raw 2 0x35ddd7f 23 0x1e36193537341e2e01290a230a20021d0a165513013302]⟩,⟨2,0x1780fb543c14f4,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0xc6e1be1b3f34a,0x1020110101100,[.raw 2 0x1fd775f 10 0x1360133012e06013502]⟩,⟨2,0x29c4b8f3abeec,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020134020204]⟩,⟨2,0x3f5233820426c,0x20110101100,[.raw 2 0x3fd775f 25 0x13602053814350a3205310530052f0a2e0216060e020d1e15]⟩,⟨2,0x4b2ec7a653f42,0x10110201100,[.raw 2 0x3dd7f5f 29 0x136026938019b30192d0127642314213e1a0a1632130a12140d029817]⟩,⟨2,0x5315ac89ac32a,0x110101210000,[.raw 2 0x35dddff 31 0x143823360a3505340a320a311430052e0a2c0220021d060d23190133020304]⟩,⟨2,0x274e66a9c45d8,0x121001010011,[.raw 2 0x377ddf5 10 0x1350201360133012e06]⟩,⟨2,0x9d399aa71176,0x1011010200111,[.raw 2 0x1d77fd5 21 0x536053205310a22021d02160215040e0f11013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14076.length) := [(0x351557816e1fe0,3,13),(0x83a7f80fd93ef0,3,15),(0x24d9803f2817a8,3,16),(0x5505a548792e24,3,26),(0xb4605617f6c70,3,41),(0x19f2743e3a59d0,9,24),(0x1127b74a7c45a4,13,14),(0x2abea02b7d8548,13,22),(0x312200543574e,13,47),(0x1431af50bd120e,13,56),(0x79f8ef5cd2960,14,14),(0x2313518fb59624,14,24),(0x5b76edf6c12454,14,45),(0x2817ce0392fd0e,17,46),(0x60b92bb959188,17,48),(0x14fc4ebd64682a,17,54),(0xe165d4d142110,18,54),(0x509c32cbadc2e0,20,54),(0x1b47170568a118,22,26),(0xf9dcc83854df8,22,45),(0x3c91f6b9ba116,22,46),(0x305c8e896be44c,22,49),(0x27262e79a1de62,22,50),(0x19045b138d3796,22,52),(0xc4880150d5d38,23,53),(0x38927de7dbbd4,24,24),(0x45ddf5508820,24,38),(0x6838c27470ea,24,39),(0x87aaae2f7468,24,40),(0xc4880150d5d38,24,43),(0x9e537876402ffa,24,48),(0x8807190da2724e,24,54),(0xc4880150d5d38,25,56),(0x27f5db5a32d180,26,35),(0x17bbbefb000cde,26,46),(0xbe14a465d66d16,26,48),(0x303b975639cde,26,54),(0x1c079317875adc,27,48),(0x11d1992d0c22aa,27,54),(0x2fd5a03b28862,28,46),(0xf0bc049af51ee,28,53),(0x18f375496e880c,29,29),(0xdabaca34cd2a,31,48),(0x234211531e83f8,31,53),(0xa2263f3ae0988,32,33),(0xdd52ba330a938,32,46),(0x1891002a1aba70,33,34),(0x5000549660ca58,33,46),(0x14754eb8a7112a,33,48),(0xbdf9be8826b16,33,53),(0x18442517407606,33,56),(0x17e38871a6258,38,46),(0xb3d5aea4eb3a2,38,48),(0x3b254f55f9f2e,39,46),(0x13a73354e22ec,39,48),(0x21e666ed23341,39,53),(0x10155bda4547e,39,54),(0x403058fa80967,40,46),(0x70b17e2d96cd0,40,54),(0x17a37da8220da4,41,48),(0x6f83e7044883f,41,54),(0x65c1c17db8a81,41,56),(0x354bd4b797399,42,46),(0xd0e2a643a7d8,42,48),(0x65ec00bc555a0,42,54),(0x199e209e64a0cf,44,56),(0x26629041c9c34f,47,52),(0x1707f027790ec9,50,56)]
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
theorem conclusion : AffineWireTree.Solves t14076 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14076

namespace W113Vega13.C00.N14079
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14079
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14079.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x26fa6,0x1001020111000,[.raw 2 0x1f7f57f 21 0x138023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,98384,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x19974,0x1001120111000,[.raw 2 0x1f5f57f 26 0x1fa384b2f0229032701c824141f1e1d0a1b321802ac13012d02]⟩,⟨2,0x1e0c9,0x100102111000,[.raw 2 0x37df57f 8 0x13402012b020204]⟩,⟨2,77231,0x100101211000,[.raw 2 0x37ddd7f 8 0x134020133020a04]⟩,⟨2,13620,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020134020204]⟩,⟨2,2429,0x110101211000,[.raw 2 0x35ddd7f 8 0x134020a04013302]⟩,⟨2,0x34758,0x110101020011,[.raw 2 0x35ddff5 17 0x1e3701293c240a210c1d550b0138020204]⟩,⟨2,0x273f3,0x1011010200111,[.raw 2 0x1d77fd5 8 0x133020a04013402]⟩,⟨2,45154,0x111001020011,[.raw 2 0x357dff5 10 0x1350201380224020206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14079.length) := [(8844,0,0),(18221,0,1),(18578,0,2),(17676,0,3),(18599,0,4),(18309,0,5),(19093,0,6),(18487,0,7),(19045,0,8),(19114,0,9),(17958,0,10),(17587,0,11),(17925,0,12),(0x20e868,0,56),(8854,1,1),(18075,1,2),(18795,1,3),(17854,1,4),(18460,1,5),(18566,1,6),(19120,1,7),(18955,1,8),(18666,1,9),(18041,1,10),(19142,1,11),(18060,1,12),(8750,2,2),(18524,2,3),(17497,2,4),(18762,2,5),(18032,2,6),(18913,2,7),(18975,2,8),(18746,2,9),(19578,2,10),(18721,2,11),(18091,2,12),(0x3f769,2,50),(0xcb750,2,54),(0xc8adb,2,56),(8953,3,3),(18849,3,4),(18835,3,5),(18581,3,6),(17731,3,7),(18632,3,8),(18571,3,9),(18590,3,10),(17707,3,11),(17709,3,12),(0x3ebe47,3,34),(0x4039e5,3,36),(0xf9e06,3,54),(0xe3d52,3,56),(8839,4,4),(18718,4,5),(18104,4,6),(18944,4,7),(18960,4,8),(18519,4,9),(19019,4,10),(19298,4,11),(17930,4,12),(9222,5,5),(18451,5,6),(18213,5,7),(18096,5,8),(18021,5,9),(17719,5,10),(18958,5,11),(18425,5,12),(8958,6,6),(18487,6,7),(18174,6,8),(18203,6,9),(19349,6,10),(18540,6,11),(18753,6,12),(8904,7,7),(17965,7,8),(18428,7,9),(18689,7,10),(17248,7,11),(18906,7,12),(8719,8,8),(17746,8,9),(18213,8,10),(18438,8,11),(19253,8,12),(9032,9,9),(18406,9,10),(18415,9,11),(19328,9,12),(0x496df9,9,36),(8044,10,10),(18649,10,11),(18791,10,12),(8613,11,11),(17658,11,12),(0x649ec,11,50),(0x3c6f8,11,56),(9021,12,12),(0x3f634,14,43),(82064,14,54),(17640,17,56),(0xa1bed,20,36),(0x1bc25,20,47),(1018,20,55),(0xbf576,22,34),(0x4270d,22,36),(71214,22,43),(0x24998,22,47),(0x30508,22,51),(0x417f0,22,54),(0x8b646,22,55),(5999,24,24),(0xa5d66,24,47),(0xe2116,24,48),(14609,24,50),(0x746aa,24,56),(7113,26,46),(19427,27,48),(63634,29,29),(0xedccd,29,34),(3427,29,39),(0x4c61b,29,43),(61722,29,47),(0x2ad20,29,48),(0x31276,29,55),(2472,31,39),(0x5cc17,31,46),(3683,31,48),(70925,31,50),(0x3560c,31,56),(31054,32,34),(0x95b5d,32,36),(0x20211,32,47),(10180,33,47),(2412,34,39),(0x1b0eb9,34,43),(0xa5e1d,34,52),(0x1b30ae,36,47),(7255,39,52),(15477,39,55),(0x527ff,43,43),(0x2ebc6,43,47),(0x4cdee,43,54),(0x2ee9c,43,55),(66343,44,46),(0x54549,45,46),(0x3f11e,46,50),(0x23038,46,51),(0x85b5d,46,52),(0xaf12b,46,55),(0x3d9f0,46,56),(67366,47,50),(0xa2635,47,52),(0x11d55c,47,55),(0xbec17,47,56),(0xec34b,48,52),(0x9b930,48,54),(0x5d117,52,52),(0x707a6,52,56),(0x49524,54,54),(0x8b941,54,55),(0x3fd4b,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(42971,![3,-1,1,3,0,-1,-1,1,-2,-2,-2,4,3]),(207,![30,-6,7,31,-5,-15,-9,14,-24,-22,-19,40,31]),(58,![9,-22,-40,12,-40,12,-15,28,25,11,39,26,-15]),(735,![20,23,-7,-3,4,6,-20,-20,-18,-14,40,-11,11]),(18585,![3,-1,0,-3,-2,-3,1,3,0,3,1,-3,4]),(84,![26,-7,5,-28,-16,-35,11,32,1,26,8,-34,40])]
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
theorem conclusion : AffineWireTree.Solves t14079 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14079

namespace W113Vega13.C00.N14081
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14081
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14081.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x3e87dff8f74e,0x1000100121100,[.raw 2 0x1fdf75f 8 0x139020135020704]⟩,⟨2,0x3894867fb1b6,0x1001010111002,[.raw 2 0x1f7757f 8 0x131020304013802]⟩,⟨2,0x182169296404,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13902012d020904]⟩,⟨2,0x6b5bda948114,0x1001100111200,[.raw 2 0x1f5f57f 8 0x139020904012d02]⟩,⟨2,0x34ca0901449c,0x1001010110002,[.raw 2 0x1f775ff 8 0x131020138020304]⟩,⟨2,0x69fd4a66c05e,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13902012b020b04]⟩,⟨2,0xb38ad562cac,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x8db87d153144,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1390134012b020908012d02]⟩,⟨2,0x16f32c9054f0,0x101101211000,[.raw 2 0x375dd7f 14 0x1340209040139012d012b022208]⟩,⟨2,0x1139fdc3551a,0x110101211000,[.raw 2 0x35ddd7f 8 0x134020a04013302]⟩,⟨2,0xf898f4222bc,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013902]⟩,⟨2,0x39382a4e7192,0x100101211000,[.raw 2 0x37ddd7f 23 0x134020538053705310a220218021602150214020e0f13]⟩,⟨2,0xcb569b0e738,0x111001020011,[.raw 2 0x357dff5 23 0x135020a39053705340531052d052b021f061802100f13]⟩,⟨2,0x2273fb86aa34,0x1011010200111,[.raw 2 0x1d77fd5 23 0x538053705310a220218021602150214020e0f13013402]⟩,⟨2,0xa0d3924679e6,0x110001020011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14081.length) := [(0x50e2a4d3e16f8,3,16),(0x6036a77aae2,3,18),(0x8afd288d23b1b,3,46),(0x191500f8e58a4,3,48),(0x6ae42238d179b,3,49),(0x6468c45ae1e1f,3,54),(0x26180c83944f3,3,57),(0x4df9b810dc36,15,47),(0x1dc286f0abb4c,16,35),(0x4e42fbe4fa02,16,49),(0x13e4e8c58b97e,16,55),(0x49295b673284,20,34),(0x16c5adf584682,20,52),(0x264cabd3f180,20,55),(0x611969156592,20,57),(0xf120fbca018,21,43),(0x345f787f2a8ec,22,34),(0x291a3d30b0f30,22,43),(0x9d26b3f0a57e,22,46),(0xe0710f27644,22,47),(0x6b8512605cae,22,49),(0xa8363aaf7b20,22,54),(0xb70230362df8,22,57),(0xfd264741fdbe,23,52),(0x27454bfdd3ee0,24,34),(0x1202151142b1e,24,43),(0x2b5cf6835a742,24,47),(0x1e24a9b9fbcc0,24,48),(0x13320b4f4ccd0,24,51),(0x1db52c2b44320,24,52),(0xe5a435ea2404,24,56),(0x489583dad570,25,34),(0x1538b230caa0,25,43),(0x1bdeb9d2129a4,26,47),(0xeb839338868e,26,52),(0x3dc2569105374,29,34),(0xa08410c594c,29,35),(0x14e8c0ca0055e,29,43),(0x1e8b0423f48a,29,44),(0x65e116bb7f8,29,51),(0x19152cf634aca,29,52),(0x82faa6ace1a2,29,55),(0x1015fbce0b0aa,29,56),(0x392cff08cc20,29,57),(0x118ef9f39e88,30,52),(0x17a32191972d0,31,36),(0x3cc9744f266a,31,52),(0x1e241f794030,32,34),(0xd3dc678c0902,32,47),(0xe83305c74568,33,52),(0x74caf214687e,34,53),(0x381b33620710,35,39),(0x4f1d56b4c8c7c,35,47),(0x251cef88488aa,35,54),(0x11cf652bf0e1,39,49),(0x239b8cba517b,39,55),(0xdfa5b5b6c16,39,57),(0x112d77242e18,40,49),(0x236d74f8f178,40,52),(0x1135efea186d,41,52),(0xb8cd6f7459,43,48),(0x12b240fa59867,43,49),(0x50b6070736375,43,53),(0x12f68478fea0,45,47),(0xcbed6b088642,46,48),(0x44f8e907467c,46,55),(0x15127fc50b07e,46,57),(0xd377b47e76a6,47,49),(0x78c3107885641,47,55),(0xa63edb250c95,47,57),(0x2ccefcbeb6fa6,48,48),(0x96dfad8e8bb2,48,54),(0x294400f347633,48,55),(0x273ae8bdd54a,49,54),(0xd754e409a7c5,54,54),(0x48ede3da75770,55,55)]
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
theorem conclusion : AffineWireTree.Solves t14081 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14081

namespace W113Vega13.C00.N14083
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14083
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14083.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,87128,0x1001010110002,[.raw 2 0x1f775ff 8 0x131020138020304]⟩,⟨2,29936,0x110101000112,[.raw 2 0x35ddfd7 8 0x138020131020304]⟩,⟨2,0x4d8eb,0x110101010002,[.raw 2 0x35dddff 8 0x13a020133020304]⟩,⟨2,72617,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x42c26,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,20927,0x110101001112,[.raw 2 0x35ddf57 8 0x138020304013102]⟩,⟨2,23181,0x100101211000,[.raw 2 0x37ddd7f 21 0x134020538053705330a31022002160414020e0f11]⟩,⟨2,96318,0x110001020011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,42917,0x1011010200111,[.raw 2 0x1d77fd5 21 0x538053705330a31022002160414020e0f11013402]⟩,⟨2,35855,0x111011000021,[.raw 2 0x3575ffd 6 0x13902013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14083.length) := [(2451,0,0),(4442,0,1),(3991,0,2),(4945,0,3),(4522,0,4),(5096,0,5),(4490,0,6),(4486,0,7),(4337,0,8),(4494,0,9),(4583,0,10),(4425,0,11),(4374,0,12),(2368,1,1),(4682,1,2),(4342,1,3),(4191,1,4),(4522,1,5),(4467,1,6),(4569,1,7),(4428,1,8),(4485,1,9),(5075,1,10),(4585,1,11),(4885,1,12),(2815,2,2),(3575,2,3),(4734,2,4),(3715,2,5),(4670,2,6),(4191,2,7),(5070,2,8),(4827,2,9),(4583,2,10),(4683,2,11),(4762,2,12),(2268,3,3),(4197,3,4),(5323,3,5),(4455,3,6),(4350,3,7),(4516,3,8),(4321,3,9),(5281,3,10),(4249,3,11),(4477,3,12),(0x11c0b1,3,34),(0xffe4d,3,36),(0x147443,3,47),(0x8f500,3,48),(0xa4c23,3,49),(0x73388,3,50),(0x207ed1,3,51),(2601,4,4),(4219,4,5),(4737,4,6),(4015,4,7),(5205,4,8),(4802,4,9),(4112,4,10),(4448,4,11),(4332,4,12),(2609,5,5),(4009,5,6),(4944,5,7),(3703,5,8),(4219,5,9),(5157,5,10),(4558,5,11),(5166,5,12),(2385,6,6),(4801,6,7),(4692,6,8),(4462,6,9),(4498,6,10),(4469,6,11),(4862,6,12),(2495,7,7),(4823,7,8),(4624,7,9),(4668,7,10),(4456,7,11),(3859,7,12),(2451,8,8),(4807,8,9),(3751,8,10),(4739,8,11),(4562,8,12),(2395,9,9),(4360,9,10),(4742,9,11),(4443,9,12),(2219,10,10),(4732,10,11),(4442,10,12),(2310,11,11),(4500,11,12),(0x4aa9f,11,24),(0xae14e,11,48),(0x682f3,11,50),(1934,12,12),(27483,14,34),(0x6601e,14,54),(2343,18,24),(0x3708f,18,34),(0x32af7,20,47),(1038,22,39),(0x6e3da,22,54),(0x492c6,24,36),(2945,24,39),(0x7ad62,24,47),(0x42162,24,48),(0x11e70e,24,51),(0x1261d2,24,52),(0x71241,24,54),(0x421cb,24,56),(15344,27,48),(0xeed8d,29,36),(0xcd30f,29,52),(0x1ef3c,29,56),(0x2c194,31,34),(0x2e376,31,46),(96062,31,48),(38951,31,50),(69922,31,55),(0x2502d,32,54),(0x8873d,34,43),(0x90173,34,51),(0x1e297,34,56),(98384,35,39),(0x194cef,35,47),(0x33850,36,46),(0x3765a,36,57),(29808,39,43),(13100,39,46),(18947,39,49),(22970,39,50),(12285,39,55),(0x7615d,43,47),(0x561c5,43,49),(0x5b466,43,54),(4311,43,57),(97577,45,54),(0x57742,46,47),(32085,46,51),(0x16663a,46,52),(0x50eab,46,56),(0x25fb6,47,48),(0x97046,47,49),(0x6a2b7,47,50),(0x130886,47,52),(0xa4b9a,47,55),(0x191552,48,51),(0xf4d9b,48,52),(0x706a5,48,57),(0x558d8,49,51),(0x937fe,50,52),(0x326286,51,55),(0x56d75,52,52),(0xce583,52,55),(0xa3dc7,53,54),(0x1173c6,54,55),(44338,54,57),(0x74aca,54,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(636,![10,13,-8,35,-5,15,6,-7,-40,-30,5,-7,24]),(476,![11,-16,-35,2,-8,-7,7,40,8,-5,10,-12,3]),(41615,![0,1,0,-1,1,-1,2,3,-4,3,-4,-1,0]),(52997,![1,2,-2,-2,0,-4,4,-2,-1,0,2,3,-1]),(55,![21,-21,-24,14,40,2,2,-25,9,0,-24,-5,-9]),(1229,![5,10,13,40,14,-13,-3,14,-36,-14,-22,8,28]),(646,![14,2,-30,20,-21,40,-18,5,-20,-2,19,2,-5]),(234,![12,-22,-24,-14,-1,-31,-10,38,8,-3,33,-8,40])]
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
theorem conclusion : AffineWireTree.Solves t14083 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14083

namespace W113Vega13.C00.N14084
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14084
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14084.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x90facfb1943fcc4ba,0x1001010111002,[.raw 2 0x1f7757f 8 0x131020304013802]⟩,⟨2,0x774113f554e730584,0x1001010110002,[.raw 2 0x1f775ff 8 0x131020138020304]⟩,⟨2,0x7ef53e7153fcf4b2,0x1001010120001,[.raw 2 0x1f777fd 21 0x131020a3a05380a37052e0220021f021d04180a11]⟩,⟨2,0x7677f58e4e7e9482e,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xb26fe238f20a02234,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x545b7ba67e3b3b60,0x1001010101120,[.raw 2 0x1f7775f 15 0x13a021e3701293c240a210c1d550b]⟩,⟨2,0x20598353fa69a8d0,0x2001010110001,[.raw 2 0x3f775fd 10 0x13102013a0138012e06]⟩,⟨2,0xe1c5b8b1da714742e,0x110101010021,[.raw 2 0x35dddfd 15 0x1e3701293c240a210c1d550b013a02]⟩,⟨2,0x77caaf3febe7b9b26,0x110101210001,[.raw 2 0x35dddfd 32 0x64386437323401af31322b032a022801c824642246200a1d1e1c02ac19013a02]⟩,⟨2,0x9a082cee4006df6,0x1001010201110,[.raw 2 0x1f77f57 32 0x13a0264386437323401af31322b032a022801c824642246200a1d1e1c02ac19]⟩,⟨2,0x8e477c5ff81ed7e2,0x100101211000,[.raw 2 0x37ddd7f 21 0x134020538053705330a31022002160414020e0f11]⟩,⟨2,0x862a1e0c6fff331c,0x1001110121100,[.raw 2 0x1f5775f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0x8327180fb06ec2a1c,0x1011010200111,[.raw 2 0x1d77fd5 21 0x538053705330a31022002160414020e0f11013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14084.length) := [(0x11842721d81723be8c,13,49),(0x2268f22559ef9f6dc,14,14),(0x1aaa521c22245d160e,14,45),(0xf5451a59f1a75e770,14,49),(0x526cef860c7d328a2,14,54),(0x912df193fa12516ca,14,55),(0x1817302ac596ebd8e6,14,56),(0xf27c971537c473b82,15,47),(0x2c7656ddfd89a376a,15,56),(0x10910d56a437389ac,16,22),(0x2c7656ddfd89a376a,16,58),(0x783c50cf3c33ea62a,17,48),(0x964f17730d19fdc50,18,46),(0x2ea466863503a8deb2,18,55),(0xecb7579b903c505fa,19,46),(0x1047d689ae1ba99a58,20,36),(0x90c409e2054c1a094,20,47),(0x4ebd6e59dd26a1554,22,36),(0x296aa1589a8a0d82e,22,43),(0xaffe623ba35ba3246,22,46),(0x12b50a6e21320f15c0,22,49),(0x5f55483084a3e0844,22,55),(0x247902cf9d93dced0,24,24),(0x1a44cd201e6d9bb04,24,36),(0x2b9d7e7e3b9219ee,24,42),(0x830db813c734dd646,24,47),(0x1a8d49d94c6b37f0d2,24,48),(0x41ec0fdec58b45fcbe,24,52),(0x10def2f96fbac1c040,24,54),(0x668f79bae2524fd0d0,24,56),(0xf27c971537c473b82,25,47),(0x4a419148fbebf955e,26,46),(0x9a4548be0f478a272,26,47),(0x1c8b293527550be4c4,26,49),(0xc0937556cdb98f4ba,26,54),(0x3124ba9a340514778,27,29),(0x764bc9a9a7fc46f4e,27,49),(0xc7cefa34122149400,28,49),(0xe31b3570f84f23d1a,28,52),(0x6933f2fa1584be168,29,29),(0x303bb63e56fb11cc60,29,36),(0xbc15d87d8e906bd6,29,42),(0x14a4cb25da2a8741a6,29,44),(0x22efe3f8ed814ea26,29,52),(0x2f05ed8a5572775078,31,46),(0x7d0af4389df1733cc,32,48),(0x204b136c86d112316,33,46),(0x81516d36428601b46,33,55),(0x4d7495a9ca6f579a,34,39),(0xa28b77a32d6d5e7c,34,40),(0x551e4514aea77afb2,36,38),(0xb23593eaf5a92fa2,38,47),(0x2ee1b3a26c82f749,38,48),(0x158809458606b8e2,38,49),(0x3283327ffbff998a,38,56),(0x17f29ce79b63f5b8,39,39),(0x26ba4ad4e537abcd,39,43),(0x405ce366f086e3ca0,39,49),(0x11046c36f9ec27461,39,57),(0xa21fda19aa7434d,40,43),(0x1262e6843a4044d4f,40,47),(0x1b86dd4d281a91ee9,40,49),(0x70402907cc1f292c,40,57),(0x4723be2ffc0f6bf1,42,43),(0x13d0855a55965a8a5,42,57),(0x18a372852296ffde1e,47,52),(0x20f0096b6e28f856a8,47,58),(0x78cf0652e2f353300,48,48),(0x2dda8ea98c45c96901,48,52),(0x1ebf7379fd715c410a,54,54),(0xe3f66490cce33b535,55,55),(0x9d8d3fc17911aa8a9b,55,56),(0x51cf15e132beff515f,58,58)]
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
theorem conclusion : AffineWireTree.Solves t14084 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14084

namespace W113Vega13.C00.N14088
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14088
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14088.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2dc8adfdbe6aae3292a8,0x112001010011,[.raw 2 0x35fddf5 6 0x13502013702]⟩,⟨2,0x23b24287c46b065e2ee8,0x110201010001,[.raw 2 0x35fddfd 8 0x138020137020104]⟩,⟨2,0xadc1703ea0833a021f8,0x110201010011,[.raw 2 0x35fddf5 8 0x138020104013702]⟩,⟨2,0x4a82bee94b7919cd8a68,0x110101010002,[.raw 2 0x35dddff 8 0x138020133020304]⟩,⟨2,0xe2dd2eb80970074f3d0,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1933503246dbc810cc0,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x12c15dad34bf84c86818,0x100101211000,[.raw 2 0x37ddd7f 8 0x134020133020a04]⟩,⟨2,0xaea2cba7ffb098dc830,0x100101011002,[.raw 2 0x37ddd7f 8 0x13a020133020a04]⟩,⟨2,0x5ae3a9c645eee1d7bd0,0x1001210101100,[.raw 2 0x1f7775f 8 0x137020138020104]⟩,⟨2,0x18edea0d98aa4739f520,0x1002110101100,[.raw 2 0x1fd775f 6 0x13702013502]⟩,⟨2,0x12968fdbd38285868e0,0x1001010100112,[.raw 2 0x1f777d7 8 0x133020138020304]⟩,⟨2,0x182232fc7e2475a14150,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1364f112079c0112500,0x100102111000,[.raw 2 0x37df57f 8 0x13402012b020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14088.length) := [(0x1a8c8e90bd601858d710,13,45),(0x1b31e1144e7b2be78380,13,48),(0x48bc52f3c8c79a25f050,13,51),(0x8e9a5f0859ceb49c0c8,13,54),(0xe5a658f04fbf3c6fbc8,13,57),(0x8398b0db74f57c355310,13,58),(0xab319e2aa6e4473be48,14,53),(0x4ac40c23429743c12b8,14,57),(0x25cadecccbd3d2480d88,15,35),(0x1747ab67ef1f28b7336c,15,45),(0x7ca7d5b64f31c36d5214,15,58),(0x12cb1061a93ff0cc32f0,16,16),(0xd74ed247216480c01e8,16,22),(0x21fc2cf51f190dd1058,16,30),(0xdfc98e5b5f59b59fea0,16,32),(0x2bad71be2d6cfbc3c528,16,43),(0x3249e02a20d2b8393988,16,53),(0x2ee6b8d813177fabc318,17,50),(0x16625257ab0aa48b640c0,22,35),(0x2643f945c8d0760c4758,22,45),(0x30fc705dae2cafb49530,24,24),(0x24db90944f84cce67d30,24,25),(0x8c2dd757066e5b655cc,24,39),(0x9fb57943f09064f23f80,24,51),(0x1942980add5211d5ac48,24,52),(0x257dda16a735beeacb38,24,55),(0x325ed42286f7c9d8e08,24,58),(0x24d5b451b07418d11ce8,25,48),(0x1191bee421affb8fb9d0,25,51),(0x34e3735f9b2de3aba30,25,57),(0x489eee5546d54830aa40,25,58),(0xee40bc6eb364c4c724b4,26,45),(0x6b56cf4505a6318a524c,26,48),(0xd0f482efce331d76000,26,50),(0x12e3cda71ecefad1e950,26,51),(0x34c2c950dbc9adcf23a8,26,57),(0xd03ca5dc66c15f5bf7cc,26,58),(0x3f7e11a3d685970adf0,27,48),(0x1527c7bfd7abf4ab0e0,29,29),(0x19832d85778f42acfdf8,29,45),(0x89b60b7e908edbf4460,29,48),(0xa1224ef254272a63d850,29,52),(0x1aece6eaacfeafe9dac0,29,58),(0x24f4e37c60b72241026,30,39),(0x116f0183ccdcad5dacf8,30,48),(0x8859751475bce746228,31,48),(0x10fa3ee8c176aa690608,31,50),(0x89e91448b2ab6f944150,32,34),(0x5b705fe8202918fd6b2,32,39),(0x5b676b26a1c8ff77d1e8,32,44),(0x99bd656ed9a4bc510020,32,51),(0x1c89221d2e9f6e773758,32,55),(0x109afafc021b4c62e21f8,32,58),(0x23833cc3d4a9492f6ed0,33,34),(0x7f925e9a8da438a99168,33,58),(0x2b367c18695fa205274,35,38),(0x46d1f5ac29c4d10de42,38,45),(0xb2af72103cd433923be,38,58),(0x2e93e017bac746c6e08,39,43),(0xa54c53686c5e13939aa,39,45),(0x50e7764796c36b663a8,39,46),(0x6d828ec344c856a9e43,39,50),(0x1a7a40148004432f53e,39,52),(0x706d14ff687b791e763,39,53),(0x28e01398b243d4f1b60,39,57),(0xb987e9d1145b4e77f0,41,43),(0x37fd3463b16b1713384,41,45),(0x45eeceac3405d7eccb4,41,52),(0xb9b460be94ba7a3d41c,42,43),(0xa2b26b18b98254a1194,42,45),(0x51ac7e1ae74e6da5fd4,42,46),(0xdf9e8d566d8eb6b8848,42,53),(0xae80290d19fbd3d5d74,42,56),(0x46e1221544440e8ea634,44,44),(0x1048d69c386a6723bf880,50,51),(0x49844c5870a71ab99dcc,50,55),(0xaa1b929a4cb609342200,51,53),(0x23ad500300e95aafcf18,53,54),(0xa38ff0dfcf15ed3a6ef8,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t14088 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14088

namespace W113Vega13.C00.N14089
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14089
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14089.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1e5cb,0x110201010001,[.raw 2 0x35fddfd 8 0x138020137020104]⟩,⟨2,0x4abed,0x110101010002,[.raw 2 0x35dddff 8 0x138020133020304]⟩,⟨2,70345,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1d299,0x120101010001,[.raw 2 0x37dddfd 8 0x13802013a020304]⟩,⟨2,50484,0x1001010101112,[.raw 2 0x1f77757 8 0x133020304013802]⟩,⟨2,75462,0x1001210101110,[.raw 2 0x1f77757 8 0x137020104013802]⟩,⟨2,0x2c37e,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,70709,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,1914,0x112001010011,[.raw 2 0x35fddf5 6 0x13502013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14089.length) := [(6116,0,0),(10681,0,1),(11608,0,2),(12446,0,3),(11048,0,4),(12158,0,5),(11516,0,6),(10307,0,7),(10635,0,8),(10833,0,9),(12463,0,10),(11481,0,11),(12689,0,12),(5854,1,1),(10593,1,2),(10731,1,3),(11901,1,4),(11277,1,5),(11441,1,6),(12928,1,7),(12632,1,8),(12506,1,9),(11110,1,10),(11300,1,11),(11444,1,12),(5200,2,2),(12012,2,3),(11163,2,4),(12285,2,5),(11492,2,6),(11105,2,7),(11104,2,8),(11573,2,9),(12445,2,10),(11103,2,11),(13022,2,12),(6323,3,3),(11099,3,4),(12140,3,5),(11642,3,6),(10373,3,7),(10369,3,8),(10587,3,9),(12245,3,10),(11557,3,11),(12582,3,12),(0x5357dd,3,35),(0xa45aa,3,45),(0x33848,3,48),(0xf6f63,3,49),(0x1c2840,3,57),(5476,4,4),(11659,4,5),(11752,4,6),(12138,4,7),(12022,4,8),(11560,4,9),(12243,4,10),(11967,4,11),(10783,4,12),(0x2c9b90,4,54),(5767,5,5),(11752,5,6),(11384,5,7),(10998,5,8),(11047,5,9),(11169,5,10),(11583,5,11),(11830,5,12),(5571,6,6),(10799,6,7),(11619,6,8),(11819,6,9),(11755,6,10),(11333,6,11),(12035,6,12),(5790,7,7),(13031,7,8),(13052,7,9),(11562,7,10),(11554,7,11),(10359,7,12),(6418,8,8),(12546,8,9),(10896,8,10),(11688,8,11),(10209,8,12),(5980,9,9),(11166,9,10),(11998,9,11),(10053,9,12),(0x41e29,9,45),(5177,10,10),(11334,10,11),(12236,10,12),(5590,11,11),(12180,11,12),(0x76ac8,11,45),(5743,12,12),(0x26ecf,15,52),(23133,17,52),(10340,20,52),(0x2b707,21,52),(0x2d78b,24,31),(0x67bb0,24,34),(0xe68e1,24,36),(0xd6431,24,51),(0x114944,24,52),(0x61f9f,24,54),(0x81385,24,55),(30322,25,54),(41581,29,45),(0x59993,29,52),(29340,31,32),(0x74497,31,35),(0x8186a,31,46),(0x2af3c,31,58),(0x3b300,32,34),(0x88949,32,52),(0x2dd6e,33,45),(0x29055,33,52),(0x503db,34,45),(0x104fee,34,46),(46723,35,39),(0x3dd50e,35,51),(0x9e7ef,35,54),(0x17d979,35,55),(0xbd8dc,36,46),(0x354d9e,36,53),(11792,39,45),(6833,39,46),(1985,39,58),(9071,41,52),(0x20b05,43,43),(0x3d48c,43,46),(0x248eb,43,48),(49661,43,54),(0x299d7,43,56),(0x3f8b6,43,57),(0xa33a4,45,51),(3570,45,53),(0xefb77,45,54),(0xde2a5,46,51),(0x9b5c9,46,52),(0x42c28,46,54),(0x1dce91,46,55),(0x14ede5,47,52),(0x10b2e1,48,53),(97293,48,57),(0x2ec1c,49,49),(0x75bd8,50,52),(85603,50,54),(0xacfbb,50,55),(24994,50,57),(0xadb31,51,53),(0x3ee99,51,57),(0x295a9,52,56),(0xbf9f4,53,54),(0x1ae319,53,55),(0x7e824,54,57),(0x85741,54,58),(0x1ee08,55,57),(0x21f7f8,55,58),(0x3d6c5,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(731,![3,-3,1,3,-1,1,1,-4,-4,-3,2,0,3]),(496,![31,-26,15,33,-12,14,5,-40,-39,-30,16,-2,34]),(1024,![17,4,26,9,25,-16,3,6,-8,-2,-40,-3,-2]),(16,![12,18,14,0,-28,-5,36,26,-19,-31,12,27,-40]),(747,![31,-16,23,40,15,1,-8,-5,-37,-21,-11,3,14]),(1173,![20,-40,-2,-22,3,15,-6,2,-11,13,17,2,-30]),(320,![0,31,40,-2,-5,0,-11,-39,2,-7,14,18,-37]),(13034,![0,1,-2,0,1,1,-1,-4,-1,2,1,-1,2]),(882,![2,6,-24,4,11,13,-10,-40,-10,19,14,-13,18])]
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
theorem conclusion : AffineWireTree.Solves t14089 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14089

namespace W113Vega13.C00.N14090
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14090
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14090.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x4c421,0x110101010002,[.raw 2 0x35dddff 8 0x138020133020304]⟩,⟨2,86442,0x110201010001,[.raw 2 0x35fddfd 8 0x138020137020104]⟩,⟨2,0x2fb90,0x1001010110002,[.raw 2 0x1f775ff 10 0x131020139020b020306]⟩,⟨2,0x2332c,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,43779,0x100102111100,[.raw 2 0x37df55f 8 0x134020204012b02]⟩,⟨2,0x1949e,0x1002110101100,[.raw 2 0x1fd775f 6 0x13702013502]⟩,⟨2,0x1be17,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020134020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14090.length) := [(4440,0,0),(8621,0,1),(9185,0,2),(8987,0,3),(8843,0,4),(8979,0,5),(9283,0,6),(9060,0,7),(8757,0,8),(9014,0,9),(8419,0,10),(8454,0,11),(9006,0,12),(4228,1,1),(9260,1,2),(8229,1,3),(8588,1,4),(9118,1,5),(8632,1,6),(8135,1,7),(9458,1,8),(8691,1,9),(10300,1,10),(9123,1,11),(8579,1,12),(0x1373e0,1,48),(4328,2,2),(8737,2,3),(8891,2,4),(9206,2,5),(8963,2,6),(8221,2,7),(8746,2,8),(8374,2,9),(8984,2,10),(8761,2,11),(9524,2,12),(4184,3,3),(8545,3,4),(9026,3,5),(9475,3,6),(8860,3,7),(9056,3,8),(8902,3,9),(9127,3,10),(8228,3,11),(8893,3,12),(0x2e69d,3,16),(0x53df27,3,35),(0x1eeb62,3,45),(0x1c337e,3,46),(0x2802eb,3,49),(0x1bf72f,3,50),(0x102257,3,52),(4335,4,4),(9186,4,5),(9228,4,6),(8786,4,7),(8943,4,8),(8811,4,9),(8982,4,10),(8397,4,11),(9049,4,12),(0xc4484,4,54),(4342,5,5),(8376,5,6),(8572,5,7),(9018,5,8),(8831,5,9),(9194,5,10),(9432,5,11),(8721,5,12),(4334,6,6),(9185,6,7),(8827,6,8),(9071,6,9),(8928,6,10),(9318,6,11),(8703,6,12),(4944,7,7),(9193,7,8),(9379,7,9),(9023,7,10),(8644,7,11),(8485,7,12),(0xac5c8,7,34),(13782,7,39),(4336,8,8),(8986,8,9),(8684,8,10),(9153,8,11),(8944,8,12),(4522,9,9),(8971,9,10),(8804,9,11),(8836,9,12),(3889,10,10),(8991,10,11),(9225,10,12),(0x16b5d9,10,34),(4211,11,11),(9068,11,12),(0x118703,11,45),(4342,12,12),(0x1c4fa,13,43),(2296,16,29),(0x22cd5,16,43),(0x1a7c5,16,53),(48489,17,45),(0x3f848,20,34),(0x27199,20,52),(71457,24,31),(0x141078,24,34),(3714,24,39),(0x82991,24,51),(0x18012e,24,52),(0xecdd4,24,54),(0x14fb9f,24,55),(0xb1ec1,24,57),(42015,25,34),(0x57438,29,34),(61504,29,43),(91436,29,45),(0x4eadf,29,52),(0x1ef06,31,46),(0x6cc5e,32,34),(0x1a3ec,32,52),(50010,32,57),(0x143d59,34,46),(0x10f373,34,48),(0xb9bf0,34,49),(0x265a2e,34,52),(0x18ec39,35,49),(0x2172b3,35,51),(0x1d3e83,35,54),(0x2281d8,35,55),(6650,39,49),(1168,39,53),(0x18bd5,43,46),(0x2b53a,43,48),(0x5c537,43,49),(0x31120,43,53),(0xd2471,45,48),(0xcb22c,45,54),(0xcd5d9,45,55),(0x273d1,45,56),(0x52187,45,57),(0x14af62,46,52),(0x1783a1,46,54),(0x282031,46,55),(0xab423,46,57),(0x47450,47,52),(0x97f7c,48,49),(0x91d05,48,52),(0x4f3f2,48,53),(0x6d972,49,54),(0x2f9d7,50,51),(0x37683,50,52),(0x3fb35,50,54),(22072,50,57),(0x61ded,51,53),(0xab0fa,52,52),(0x1e97d5,52,53),(0x1409c0,52,57),(0x1a66fc,53,54),(0x239597,53,55),(0xc8570,53,57),(0x4aa7c,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(350,![32,-13,40,37,25,-19,-1,-21,-33,-12,-24,5,13]),(291,![16,-31,-24,16,1,-16,12,40,-5,14,-4,-6,-8]),(98775,![4,0,-2,-4,3,-2,0,-2,2,0,-1,0,-2]),(624,![13,20,19,40,26,-18,-17,5,-22,2,-30,25,3]),(651,![18,-1,-40,10,1,-1,0,15,-6,-7,7,3,15]),(157,![17,-40,10,9,9,-21,-16,-2,6,2,38,18,-19]),(287,![9,23,-13,-17,13,-18,-25,-23,40,0,-4,4,3])]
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
theorem conclusion : AffineWireTree.Solves t14090 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14090

namespace W113Vega13.C00.N14092
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14092
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14092.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x243c9,0x1001010100120,[.raw 2 0x1f777df 10 0x1390201350224020306]⟩,⟨2,0x20fda,0x1001010101120,[.raw 2 0x1f7775f 8 0x138020135022404]⟩,⟨2,75319,0x110101211001,[.raw 2 0x35ddd7d 23 0x5340531052e052d14240a230221061c02161413013902]⟩,⟨2,0x2d52e,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020134020204]⟩,⟨2,0x324b0,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,5821,0x100102111100,[.raw 2 0x37df55f 8 0x134020204012b02]⟩,⟨2,60919,0x110101011021,[.raw 2 0x35ddd7d 10 0x1350224020306013902]⟩,⟨2,67112,0x1001210101100,[.raw 2 0x1f7775f 8 0x137020135022404]⟩,⟨2,89555,0x110101010021,[.raw 2 0x35dddfd 8 0x135022404013802]⟩,⟨2,26074,0x100101211001,[.raw 2 0x37ddd7d 10 0x1340200040139020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14092.length) := [(23143,0,0),(44682,0,1),(45508,0,2),(45468,0,3),(45764,0,4),(44779,0,5),(44441,0,6),(45562,0,7),(46032,0,8),(44336,0,9),(45396,0,10),(45062,0,11),(44770,0,12),(23288,1,1),(45200,1,2),(45476,1,3),(45964,1,4),(44549,1,5),(44591,1,6),(44858,1,7),(44108,1,8),(45712,1,9),(43534,1,10),(47240,1,11),(45680,1,12),(22651,2,2),(45674,2,3),(45324,2,4),(44885,2,5),(44639,2,6),(45444,2,7),(45538,2,8),(44994,2,9),(45094,2,10),(45094,2,11),(45158,2,12),(97672,2,36),(0x14b64b,2,52),(22948,3,3),(45742,3,4),(44572,3,5),(44172,3,6),(45549,3,7),(45678,3,8),(44918,3,9),(44118,3,10),(0x15298c,3,11),(45268,3,12),(0x3530b7,3,34),(0x53392,3,45),(0x1bdc49,3,46),(0x283546,3,49),(0xc4e66,3,56),(0x3bbab,3,57),(22960,4,4),(44196,4,5),(44316,4,6),(45567,4,7),(44853,4,8),(45047,4,9),(44602,4,10),(46373,4,11),(45563,4,12),(22542,5,5),(46381,5,6),(45516,5,7),(45692,5,8),(45673,5,9),(46183,5,10),(43144,5,11),(45117,5,12),(23230,6,6),(44417,6,7),(44613,6,8),(45420,6,9),(46195,6,10),(44469,6,11),(44936,6,12),(22524,7,7),(45635,7,8),(44614,7,9),(44862,7,10),(45448,7,11),(44844,7,12),(0x4f66f,7,14),(23039,8,8),(44047,8,9),(46168,8,10),(44226,8,11),(44923,8,12),(22793,9,9),(44604,9,10),(46145,9,11),(45558,9,12),(0x48236,9,52),(23256,10,10),(43390,10,11),(44142,10,12),(0x54930,10,54),(23636,11,11),(45943,11,12),(0x52982,11,43),(0x98641,11,46),(0x5c399,11,53),(27136,11,56),(22592,12,12),(0x56e45,13,49),(0x2d520,14,36),(0x325b1,14,49),(0x246b1,14,52),(44535,16,46),(26569,22,31),(0x21412,22,45),(0xa0aba,22,49),(58454,24,31),(0xa8f7a,24,34),(0x1a6760,24,36),(0x4667b,24,43),(0x332d6,24,47),(0xcbd3f,24,52),(19792,29,29),(30852,29,46),(22928,29,48),(0x2a5a6,29,49),(0x480e4,29,52),(0xb8ba8,31,46),(94781,32,47),(0x24886,32,52),(0x9e10b,34,43),(0x676b9,34,52),(0xa7cda,34,55),(0x269ebd,35,55),(0xa6c9b,36,47),(0x27a028,36,53),(2596,39,49),(2745,40,49),(0x6347d,43,46),(74516,43,47),(95554,43,49),(0x380fc,43,54),(0x2e081,43,57),(0x37c99,45,54),(0xfbca2,46,47),(0x4861a,46,52),(0x1aaeb,46,54),(0xc2436,46,55),(0x43adf,46,56),(0x157e1c,47,52),(0x3ea85,47,57),(0x86b06,48,49),(0x3b8e3,48,52),(0x7c21c,48,53),(0x90aa5,49,53),(0x9e74f,49,54),(0x207f01,49,55),(0x78f61,52,53),(0xa407f,53,54),(0xe3fb3,53,55),(0xa54c5,54,57),(0x6ee61,55,56),(0x18ae18,55,57),(36520,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(26847,![2,-1,4,1,2,0,2,-3,-2,-3,-2,-2,2]),(40,![12,36,7,31,28,-40,-37,15,-4,6,-37,40,15]),(215,![27,-11,3,40,-17,20,-33,17,0,-28,33,-5,10]),(442,![37,-10,7,-22,8,-40,16,28,16,-14,11,-10,-12]),(961,![13,-14,-5,9,21,16,-15,-19,36,-1,-19,-2,-40]),(74096,![3,1,4,3,3,0,-1,-2,-4,-3,-2,2,2]),(1403,![5,22,-5,19,5,-40,-8,20,7,19,-4,-9,12]),(71,![40,-30,12,19,0,1,-23,21,38,-34,26,-28,-14]),(2570,![31,-1,-5,-40,28,-31,21,0,-5,-9,12,20,-17])]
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
theorem conclusion : AffineWireTree.Solves t14092 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14092

namespace W113Vega13.C00.N14093
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14093
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14093.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0xc818b4f,0x110101012001,[.raw 2 0x35dddfd 6 0x13902013802]⟩,⟨2,0x490771b,0x110101010021,[.raw 2 0x35dddfd 8 0x135022404013802]⟩,⟨2,0xd2371e5,0x1001010101120,[.raw 2 0x1f7775f 8 0x138020135022404]⟩,⟨2,0x189d90e,0x100102111100,[.raw 2 0x37df55f 10 0x1390138012c06012b02]⟩,⟨2,0x44999d1,0x1002110101100,[.raw 2 0x1fd775f 6 0x13702013502]⟩,⟨2,0xbc948c5,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0xbc89a0d,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201390138012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14093.length) := [(0x3cabe,0,0),(0x799d9,0,1),(0x79e5b,0,2),(0x79edb,0,3),(0x79863,0,4),(0x79e98,0,5),(0x79540,0,6),(0x797bc,0,7),(0x7960a,0,8),(0x7997e,0,9),(0x79688,0,10),(0x79965,0,11),(0x79b71,0,12),(0x3ccf1,1,1),(0x79620,1,2),(0x796d6,1,3),(0x799f4,1,4),(0x796df,1,5),(0x79b0d,1,6),(0x79997,1,7),(0x79bff,1,8),(0x79aeb,1,9),(0x7995b,1,10),(0x79938,1,11),(0x797c8,1,12),(0x3cc94,2,2),(0x794e8,2,3),(0x7a0ea,2,4),(0x79800,2,5),(0x79c38,2,6),(0x79365,2,7),(0x799dd,2,8),(0x792e5,2,9),(0x798e3,2,10),(0x79c64,2,11),(0x79826,2,12),(0x24c58d83,2,36),(0x2080f30e,2,45),(0x88862499,2,52),(0x3ccfb,3,3),(0x79b42,3,4),(0x7969e,3,5),(0x79a04,3,6),(0x79987,3,7),(0x798d4,3,8),(0x792a8,3,9),(0x79eb7,3,10),(0x79b82,3,11),(0x79c7e,3,12),(0x95c68709,3,49),(0x3caf1,4,4),(0x79c9f,4,5),(0x795a3,4,6),(0x79c3b,4,7),(0x7964c,4,8),(0x79a76,4,9),(0x79865,4,10),(0x797a8,4,11),(0x7975a,4,12),(0x3cb82,5,5),(0x79b2d,5,6),(0x7981d,5,7),(0x79925,5,8),(0x79423,5,9),(0x79c0a,5,10),(0x79b25,5,11),(0x7992e,5,12),(0x3cc5c,6,6),(0x79b2d,6,7),(0x79769,6,8),(0x79e3f,6,9),(0x79790,6,10),(0x7981d,6,11),(0x79896,6,12),(0x3cafb,7,7),(0x79cd7,7,8),(0x7999d,7,9),(0x79800,7,10),(0x799ff,7,11),(0x79b57,7,12),(0x3cfd9,8,8),(0x79f03,8,9),(0x79630,8,10),(0x793fc,8,11),(0x795a8,8,12),(0x3cf1f,9,9),(0x7986a,9,10),(0x798a8,9,11),(0x79566,9,12),(0x453edea,9,49),(0x3ccd5,10,10),(0x79a7d,10,11),(0x79e5f,10,12),(0xc2b257e,10,55),(0x3cd91,11,11),(0x79a9e,11,12),(0x12514d32,11,43),(0x1d56e0a,11,50),(0x50eb2070,11,56),(0x3ced1,12,12),(0x15df3828,13,49),(0x9defc4,14,43),(0x156455ad,14,45),(0x186bf31f,14,49),(0x14cfcfed,18,49),(0x46b87f6,20,34),(0x482daa3,22,36),(0xca061c,22,45),(0x7c19dd3,22,49),(0xf485ab3,22,52),(0x10a00bb,23,49),(0x1a220456,24,34),(0x539df9aa,24,36),(0x9233054,24,43),(0x1229acf,24,45),(0x38ad6c4,24,49),(0x8f5f86a,24,51),(0x1a80997c,24,52),(0x167cf6bb,24,54),(0x8912b48,26,49),(0x80eeac0,27,49),(0x1549ced5,29,34),(0xc8935f9,29,36),(0x35ab44c,29,44),(0x1dcce968,29,48),(0xb76df65,29,49),(0x2555e31f,31,46),(0x10a53fc7,31,50),(0xfab6f4d,32,47),(0x652bd76,32,51),(0x1b24d6a5,32,52),(0x6f962b3,32,55),(0x27350c78,34,43),(0xbe7bfd,34,47),(0x357ffdf3,34,52),(0x32b744b1,34,55),(0xb82b9122,34,56),(0x315c72eb,35,47),(0x1bc890fe,35,54),(0x77e180d2,35,55),(0xbf245cd,35,57),(0x16f6057c,36,47),(0x100a2dfc8,36,53),(0x23bc7267,36,57),(0xdb8e1f2,43,46),(0x7373bbd,43,48),(0x4f2bd5c,45,46),(0x487e05b4,45,53),(0x16b8ca9d,45,54),(0x3b49a127,46,51),(0x27048cb3,46,52),(0xe4575eb,46,54),(0x2a2ef572,46,55),(0x50af57b7,46,56),(0x22be4682,47,52),(0x23539a39,48,53),(0x5d45752,49,49),(0x48051144,49,56),(0xf812df,50,54),(0x2b3e457e,50,55),(0x69f7592,52,53),(0x142e3174,52,57),(0x2d17fbe7,53,54),(0x9e364b5,54,56),(0x33739cc5,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1688992,![4,-1,3,3,1,1,2,-4,-4,-3,-1,-2,2]),(81749,![12,11,-37,40,-9,-6,-19,13,-14,-9,24,20,25]),(0x56093bf,![1,2,4,-1,-4,1,-2,4,-1,-1,1,-2,0]),(0x2eefd,![40,3,-13,-28,7,-27,16,9,0,-15,16,4,-15]),(0x14e994,![16,-17,20,19,8,15,-9,-11,-36,-40,16,17,23]),(0xe17a3,![16,1,39,-21,25,8,-8,-16,2,-4,-27,4,-40]),(0x4cb85a4,![1,4,1,0,1,-4,-1,1,-1,0,-1,0,3]),(0x21f63,![6,-6,1,19,5,4,-26,6,40,-24,-1,-26,3]),(0x19d96d,![26,-14,-40,-26,35,-26,26,-22,20,-25,11,15,2]),(0x113446,![31,-8,13,-20,-22,-18,0,40,-5,-7,32,-7,-20])]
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
theorem conclusion : AffineWireTree.Solves t14093 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14093

namespace W113Vega13.C00.N14096
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14096
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14096.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1c50a5fe,0x1001010121000,[.raw 2 0x1f7777f 23 0x13702053505320531052d052c0421041d020e0a0a0f13]⟩,⟨2,0x6ecc30a2,0x1001020111000,[.raw 2 0x1f7f57f 17 0x1370219351e2d01290a240a210c1b3c0d]⟩,⟨2,0x333eaf44,0x100102111000,[.raw 2 0x37df57f 8 0x13402012b020204]⟩,⟨2,0xe40a2b0,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1def5694,0x100101211000,[.raw 2 0x37ddd7f 8 0x134020133020a04]⟩,⟨2,0x23c9a510,0x110101211000,[.raw 2 0x35ddd7f 8 0x134020a04013302]⟩,⟨2,0xfe44f4,0x110101020111,[.raw 2 0x35ddfd5 23 0x53505320531052d052c0421041d020e0a0a0f13013702]⟩,⟨2,0x559794,0x1000120111000,[.raw 2 0x1fdf57f 10 0x137022404012d020904]⟩,⟨2,0x2f828ec8,0x1000210101100,[.raw 2 0x1ff775f 22 0x13502012a01290128012701261421461d141a01af11]⟩,⟨2,0x221b1bd0,0x1011010200111,[.raw 2 0x1d77fd5 8 0x133020a04013402]⟩,⟨2,0xf3ee7a4,0x111021010011,[.raw 2 0x357ddf5 24 0x6937692d01280a200a1e341d0a1b141a140d019b13013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14096.length) := [(0x1512c2aac,2,50),(0xa91e187a0,3,11),(0x1706dfeb8,3,15),(0x203f0fde8,3,33),(0x4e2ae6870,3,34),(0xc68529eb8,3,36),(0x55c2db87c,3,45),(0x1eaef248c,3,49),(0x28fc7e96c,3,52),(0x1103914b0,9,36),(0x38e19c44,9,45),(0xae7347c8,9,49),(0x29077f884,9,50),(0xa465280,10,22),(0x47150350,11,33),(0xb2d40be0,13,48),(0x22915160,14,14),(0xfd79af8,14,29),(0xeb1a0b8,14,45),(0x1eb8f7e0,17,29),(0x4e3abd46,17,55),(0x1e7dcf48,21,29),(0x21723478,22,29),(0x16a09eb0,22,32),(0x9eb819a8,22,34),(0x56801208,22,36),(0x4f5c0cd4,22,43),(0xba10b2a0,22,45),(0x7df77d58,22,49),(0x3d6548b0,22,50),(0x72f78006,22,55),(0x6b3679bc,24,48),(0x99673c68,26,53),(0x1a83c100,26,55),(0x6eb81458,27,29),(0x66c4f868,27,53),(0x5ee1a090,28,29),(0x697e5f2c,28,53),(0x97f09e6,28,55),(0x23cd8c0,29,32),(0x1f76512c,29,33),(0x226e19948,29,35),(0x45e0652,29,42),(0x36ee3f78,29,44),(0x3b443884,29,45),(0x598b46c0,30,53),(0xbe285208,31,48),(0xe8acd28,32,32),(0x152296d70,32,35),(0xac3cf594,32,53),(0x51600918,33,34),(0x1514c138,33,47),(0x82a4171c,33,48),(0xb51bb4a,40,53),(0x21c26f68,42,53),(0x1d1b3bf46,44,48),(0x35d45dd4,45,47),(0x26e9c4896,45,53),(0x5913f8cc,46,46),(0xc69134,46,48),(0xa5e2bd8c,47,49),(0x12ea0af3a,47,50),(0xaec9dac5,47,55),(0xa16d83a4,48,49),(0x7b90cf6a,48,52),(0x5b055649,48,55),(0x88bdf1ae,50,50),(0x1d24cbde,50,51),(0x657e56b6,51,51),(0xf6e3f65b,51,55),(0x146255caf,52,55),(0x157ddba5a,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t14096 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14096

namespace W113Vega13.C00.N14099
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14099
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14099.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x3b38d,0x110101011002,[.raw 2 0x35ddd7f 6 0x13902013302]⟩,⟨2,0x38565,0x1001010111200,[.raw 2 0x1f7757f 6 0x13602013702]⟩,⟨2,80392,0x100102111100,[.raw 2 0x37df55f 10 0x1370136013406012b02]⟩,⟨2,32899,0x1001010110002,[.raw 2 0x1f775ff 8 0x131020137020304]⟩,⟨2,76498,0x1001010100112,[.raw 2 0x1f777d7 6 0x13302013902]⟩,⟨2,93290,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,47436,0x1001010200111,[.raw 2 0x1f77fd5 8 0x133020134020a04]⟩,⟨2,0x1f429,0x1000210101100,[.raw 2 0x1ff775f 22 0x13502012a01290128012701261421461d141a01af11]⟩,⟨2,68017,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013502]⟩,⟨2,98,0x100102111000,[.raw 2 0x37df57f 10 0x1340201370136012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14099.length) := [(18270,0,0),(36410,0,1),(36583,0,2),(36142,0,3),(36253,0,4),(36698,0,5),(36746,0,6),(36378,0,7),(36620,0,8),(36425,0,9),(36771,0,10),(36604,0,11),(37285,0,12),(18467,1,1),(37085,1,2),(36436,1,3),(36743,1,4),(36712,1,5),(36688,1,6),(36126,1,7),(36546,1,8),(36517,1,9),(36365,1,10),(36380,1,11),(36721,1,12),(0x144349,1,55),(82512,1,57),(18656,2,2),(36233,2,3),(36852,2,4),(36824,2,5),(36695,2,6),(35775,2,7),(36456,2,8),(36293,2,9),(36312,2,10),(36181,2,11),(36788,2,12),(0x28416b,2,34),(18799,3,3),(36933,3,4),(36276,3,5),(36411,3,6),(37446,3,7),(36795,3,8),(37328,3,9),(36375,3,10),(37014,3,11),(35691,3,12),(0x190518,3,15),(0x90c24,3,29),(0x3a24ea,3,34),(0x1458ca,3,44),(0x4cceb0,3,46),(51624,3,50),(0x32f921,3,54),(0xcbbd9,3,56),(18506,4,4),(36598,4,5),(36534,4,6),(36633,4,7),(36595,4,8),(36980,4,9),(36262,4,10),(36489,4,11),(36354,4,12),(18369,5,5),(36671,5,6),(36133,5,7),(36547,5,8),(36307,5,9),(36576,5,10),(36437,5,11),(36880,5,12),(18305,6,6),(36424,6,7),(36542,6,8),(36380,6,9),(36642,6,10),(36485,6,11),(36683,6,12),(18874,7,7),(36793,7,8),(37324,7,9),(36657,7,10),(37206,7,11),(35857,7,12),(0x83994,7,53),(18324,8,8),(36651,8,9),(36627,8,10),(36678,8,11),(36400,8,12),(18585,9,9),(36400,9,10),(36821,9,11),(35783,9,12),(0x37d6ab,9,29),(0x8e57d5,9,34),(0x389280,9,56),(18426,10,10),(36743,10,11),(36886,10,12),(0x371eb6,10,48),(0x5fd05d,10,53),(18418,11,11),(36203,11,12),(0x641b1,11,50),(18607,12,12),(0x39172,14,43),(0x4f7a9,14,48),(72458,16,55),(0x35e21,20,48),(0x464ae,22,34),(0x62052,22,45),(0x858ee,24,48),(0x3bfb5,24,53),(0x29da1,27,53),(0x2edb4,29,32),(0xe464d,29,35),(0x35733,29,43),(44015,29,47),(48396,29,48),(0x1e297,29,53),(44156,29,54),(0x1c0be,29,56),(0x4c945,29,57),(0x3a5e8,30,53),(0x19869,32,34),(1265,32,39),(0x55fd9,32,53),(0x201e15,34,35),(0x12930a,34,43),(0x5ba85,34,47),(0x3cd2c,34,50),(0xa396b,34,55),(0x47c89,35,53),(20,38,39),(21894,38,53),(4673,39,45),(0x347db,43,43),(0x1a8af,43,45),(0x52452,43,48),(0x41677,43,53),(0x144a7f,44,48),(0xc9e3a,44,53),(0x1a2ca8,45,48),(0xd55cc,45,53),(0x1a6c8a,45,55),(0x5b85e,46,51),(0x77dfd,46,52),(62533,47,49),(0x5c367,47,50),(0x3a926,47,56),(44609,48,48),(0xf9554,48,49),(0xb3c8a,48,50),(0x41bd3,49,51),(0xadd5a,49,52),(0x36364,49,53),(0x3c9e5,50,51),(0x7ac35,50,52),(0x1c139e,51,54),(0x71ab5,51,56),(0x5b5a8,52,52),(0x503f7,52,54),(0x33601,52,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(35057,![3,1,0,2,2,-2,-2,0,0,-3,-4,4,2]),(444,![22,-31,-40,-16,-37,-2,1,21,4,-16,33,17,23]),(313,![14,11,21,-36,-6,14,7,-40,-7,-29,3,-18,31]),(0x4fe8f,![0,0,1,-1,0,1,0,2,-4,2,-1,0,1]),(61,![40,16,2,9,-2,16,-20,17,-10,-23,14,-27,-37])]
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
theorem conclusion : AffineWireTree.Solves t14099 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14099

namespace W113Vega13.C00.N14100
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14100
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14100.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x727fd2046728414,0x1001010111200,[.raw 2 0x1f7757f 6 0x13602013702]⟩,⟨2,0x263b6b49c5c2846,0x1001010200110,[.raw 2 0x1f77fd7 21 0x139020a380a370531052e14220221021f061c1411]⟩,⟨2,0x33f73ade8492088,0x1001010110002,[.raw 2 0x1f775ff 8 0x131020137020304]⟩,⟨2,0xa5f1e3df6e4ae2,0x1001010111002,[.raw 2 0x1f7757f 8 0x131020304013702]⟩,⟨2,0x2b1bb6c6f2afdfe,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x38f04a62a516be0,0x100102111100,[.raw 2 0x37df55f 10 0x1370136013406012b02]⟩,⟨2,0x1d3ae8b9b249464,0x110101211001,[.raw 2 0x35ddd7d 21 0xa380a370531052e14220221021f061c1411013902]⟩,⟨2,0x37a7410d9123fd2,0x1000210101100,[.raw 2 0x1ff775f 22 0x13502012a01290128012701261421461d141a01af11]⟩,⟨2,0x11073a01bf02bc2,0x100101211000,[.raw 2 0x37ddd7f 19 0x13402053905370531021d04160215020f0f0f]⟩,⟨2,0x20c99e7f0e2b9e0,0x2110101010001,[.raw 2 0x35dddfd 12 0x1370131012e060139020304]⟩,⟨2,0x24f9d3862bbb9da,0x111001210011,[.raw 2 0x357ddf5 27 0x12a02b62314200a1e481d0a1c141a0a160a13140d01cd15013502]⟩,⟨2,0x334e8b47cd16f4e,0x1011012000111,[.raw 2 0x1d77fd5 10 0x1370136012b06013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14100.length) := [(0x9886463ab33e3ac,3,13),(0x1c2b21ca8086249c,3,15),(0xe48a2da764b432c,3,16),(0x2cc8423dcd66bec,3,24),(0x221fa734ea7a7cec,3,26),(0x27b7c239f0162d50,9,56),(0x1f3b33810218d4c,11,26),(0x5a6c41b43e46ed8,11,33),(0x5e7b6d76c76c568,11,54),(0x6e0f4555b755e22,13,47),(0xabacc6af3c8281a,13,48),(0x6f1048183ba8500,14,34),(0x18fe216a4408f7dc,14,45),(0x948656178c74fbc,14,46),(0xef406c77db87baa,14,49),(0x1ef0b60fc7d0f50,15,22),(0x84e7d79fc4b1b2c,15,47),(0x56a4e7d30da8a4,16,22),(0x89cf703f551ea4c,17,34),(0x67c0d8e54486cc4,17,46),(0x1cf1952cf0f44,20,43),(0x606b7d86dd1964c,21,34),(0x2f86d79931d2fc,21,46),(0x3153e5c5b59d90a,21,53),(0x1b8999a64e33e44,22,29),(0x4bccd0630eff1e0,22,36),(0x518997afdd6befe,22,45),(0x95d38766610669a,22,49),(0x3b1d45eeb38a2ce,22,56),(0xa5f92fe34d37050,24,48),(0x1046d8a589d05396,24,57),(0x23c73a6e4856a0,25,48),(0x7f6d3522ff1494e,26,47),(0x9e57ca07c27e2f4,26,48),(0xb2ef029019f30e0,26,57),(0x353d2ba07fc2340,27,53),(0xcb40893637b5878,28,29),(0x24b3c463326f6f4,28,32),(0x11a0f04d63191bdc,28,49),(0x9bce9b8ddb5c552,28,52),(0x76a575629bae90,29,39),(0x3c8d8ebaed95276,29,43),(0x3dfb6fca17d8cf4,29,47),(0xb1787924052514e,29,48),(0x318712369bef1c2,29,56),(0xc6ea873dba54278,29,57),(0x3fc59b74157b99c,31,46),(0x8b3ef9e38548bc,32,34),(0x1b8742e093646b54,32,35),(0x478a07e8ff8c638,32,46),(0x1e5e9742d91dcec,32,49),(0xecbf4d6af96844e,32,53),(0xa9bdaca3369f04,32,55),(0x4e0f1c90a777dc4,33,33),(0x61584c0f42e3a9c,33,34),(0x2a98bf49741c594,33,47),(0xaa0100c1ef16cbc,33,48),(0x712cfccf5ce8d2,34,38),(0x1c046ed91a3453,38,52),(0xc67ff76aca82ac,38,53),(0x266bc3385cd20,39,43),(0x391ae37567b58b,39,49),(0x21cfff5621a8af,40,43),(0xf599ad76504669,40,53),(0x250acf47a0785f,42,46),(0x644fe0e39bf5c7,42,53),(0x78865ce8945fbdf,43,43),(0x1718ccc00b8f80,44,46),(0x16a31561cc48ee26,45,46),(0x4e3fe37aa3a1439,45,55),(0x8a51180008a4316,46,55),(0xaa31a049800ad52,47,50),(0xfec8a0facd1c03f,47,54),(0x11b777e1e488f921,47,56),(0x5c0b9c384ee80f0,48,48),(0xd00b366f227c7a6,48,56),(0xc2c5af4220cd2b3,52,54),(0x63e8aa976e39835,55,55),(0x18d8d31c4d2bd88c,57,57)]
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
theorem conclusion : AffineWireTree.Solves t14100 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14100

namespace W113Vega13.C00.N14101
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14101
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14101.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x4f329dc00,0x1001010111200,[.raw 2 0x1f7757f 6 0x13602013702]⟩,⟨2,0x89149150c,0x100102111100,[.raw 2 0x37df55f 10 0x1370136013406012b02]⟩,⟨2,0x81730aa0c,0x1001010110002,[.raw 2 0x1f775ff 8 0x131020137020304]⟩,⟨2,0x28ebb6f30,0x110101000211,[.raw 2 0x35ddff5 6 0x13702013602]⟩,⟨2,0x7f884e3e8,0x1001010111002,[.raw 2 0x1f7757f 8 0x131020304013702]⟩,⟨2,0x45a9ef9a0,0x110101001112,[.raw 2 0x35ddf57 8 0x137020304013102]⟩,⟨2,0x4786d9f60,0x1000210101100,[.raw 2 0x1ff775f 22 0x13502012a01290128012701261421461d141a01af11]⟩,⟨2,0x615044398,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013502]⟩,⟨2,0x2f6a45c0,0x1000210111100,[.raw 2 0x1ff755f 12 0x13502040401380134012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14101.length) := [(0x5b599913f8,3,13),(0x21f0923a30,3,15),(0x303a48ca0,3,16),(0xd8981ee80,3,33),(0xdb1953f800,3,45),(0x629b90b2a0,3,50),(0x7b04e43fc,3,52),(0x3c7671d6c8,7,43),(0x53927a71d8,9,29),(0x1fd5a9c0e6,10,48),(0x166f7afc08,11,56),(0x1e689f1556,13,48),(0x184da15698,13,53),(0x101a79a624,13,56),(0x58cbc818,15,47),(0x919edd2b8,15,53),(0x406c30c6c,15,56),(0x257196e948,16,35),(0x89210c440,16,43),(0x31b80bf10,20,32),(0x82fa15144,20,48),(0x1b399408,20,54),(0x3edd87bac4,22,54),(0x1ca0912c30,24,35),(0xd81b6a416,24,48),(0x2769504f70,24,56),(0x4cfa0dec0,25,35),(0x7d03bf8a8,26,52),(0x625f67928,26,56),(0xe9e8206c0,27,53),(0x19c4ea9fd8,28,52),(0x43ae0ba60,29,32),(0x4e6775bc90,29,35),(0x3d01fcfe98,29,43),(0x1f450410,29,47),(0x229c146fae,29,48),(0x56eb995b0,29,53),(0x14230ccc7c,29,56),(0x35e75f59c,31,52),(0x4011c5930,31,56),(0x84b5d7430,32,34),(0x690d9a5f8,32,50),(0x75fc2c9d0,33,46),(0x46dfc4768,33,50),(0x8f67312d0,33,52),(0x210fe68194,33,56),(0x5500c98c40,34,35),(0x40a2fcd220,34,43),(0x2f89588168,34,47),(0x3150af013c,35,45),(0x61b7287094,35,49),(0x3ade4b6e4,38,53),(0x2c70f5fda,39,53),(0x2a6d2ea0,40,53),(0x1af4be0d52,43,43),(0x27d70dd866,43,45),(0xb629144f8,43,48),(0x28ff9f5e2a,43,49),(0xa50384550,43,53),(0x14cfbb6343,44,48),(0x1c2d6ba276,45,45),(0x3b9c952e00,45,46),(0x56096d0ed9,45,48),(0x2315d98112,45,53),(0x1b47b8dcb2,45,55),(0x4e5fcc9630,45,56),(0x106a201eec,46,46),(0x2f51ec7c02,46,47),(0xc805ea678,46,55),(0xa03c0f3ac,47,49),(0xc59e5272e,47,50),(0x9f5666620,47,52),(0x2203a5f51c,47,54),(0x4840ab3c3,48,49),(0x2962a4d847,48,50),(0x45ec8ee414,48,54),(0x256243382,49,49),(0x28671ed7c,49,52),(0x1cf3a04ef6,49,55),(0x97e9a1b40,50,55),(0x510344166,50,56),(0x89415c545c,52,54),(0x58145294c,56,56)]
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
theorem conclusion : AffineWireTree.Solves t14101 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14101

namespace W113Vega13.C00.N14102
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14102
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14102.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1a6cc6,0x110201000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0x4c5d98,0x1001010111102,[.raw 2 0x1f7755f 10 0x1310203020206013602]⟩,⟨2,0x3ea21a,0x1000210111100,[.raw 2 0x1ff755f 10 0x1350204040136020904]⟩,⟨2,0x33fcb6,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0x16455a,0x111201000011,[.raw 2 0x357dff5 10 0x1360209040135020404]⟩,⟨2,0x2678c,0x1001010110002,[.raw 2 0x1f775ff 10 0x1310201360203020206]⟩,⟨2,0x27e2b0,0x100102111100,[.raw 2 0x37df55f 8 0x134020204012b02]⟩,⟨2,0x5cb20,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020134020204]⟩,⟨2,0x61c56,0x1001010110102,[.raw 2 0x1f775df 10 0x1310202040136020304]⟩,⟨2,0x382864,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013502]⟩,⟨2,0x7dcee,0x100101211000,[.raw 2 0x37ddd7f 8 0x134020133020a04]⟩,⟨2,0x1f7198,0x110101211000,[.raw 2 0x35ddd7f 8 0x134020a04013302]⟩,⟨2,0x121d80,0x1011010200111,[.raw 2 0x1d77fd5 8 0x133020a04013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14102.length) := [(0x4917e0,1,14),(0x7ea2e58,3,4),(0x294bc0c,3,13),(0x18bf30c,3,15),(0x15c3b30,3,24),(0x27ed57c,3,26),(0x13d9c5c,3,33),(0xf9d602,3,44),(0x302fece,3,45),(0x106f148,3,50),(0xdb53da,3,52),(0x1ee72c,4,22),(0xa23c6c,4,47),(0x58dc7fa,4,48),(0x49771de,4,54),(0x5390c6,7,22),(0x1612668,9,24),(0x3d1fd6e,9,43),(0x592b904,9,52),(0x73488,10,43),(0x11c4f2,13,22),(0xaa501e,13,48),(0x5a9380,13,49),(0xd4efe,13,53),(37776,14,16),(0x1105a08,14,35),(0xc38f0c,14,45),(37776,15,22),(0x85a4de,22,24),(0x172bbe4,22,35),(0xa3d699,22,45),(0x2b3da1,22,46),(0x46d089,22,49),(0xaffdd9,22,50),(0x2e1d0,24,34),(0x17b583a,24,48),(0x692d50,24,49),(0x421ac6a,24,53),(0x915154,24,54),(0xa6e168,26,48),(0x692d50,26,49),(0x76b9b6,26,53),(0x48fd1e,26,54),(0xc48ba0,29,43),(0x144510,29,48),(0x692d50,29,49),(0x2e1d0,32,34),(0x853568,32,35),(94440,32,46),(0x8e3050,32,52),(0x287bf2,32,53),(0x3720a0,33,33),(0x18bf910,33,34),(0x74ad74,33,48),(0x2f31fe,33,54),(0x657f0,35,38),(0x1eceec,35,40),(0x129ecc,35,49),(0x784e570,35,53),(0x827c65,44,48),(0x1913498,45,46),(0x1055752,45,48),(0x7abc7bc,45,53),(0x21fc64,45,54),(0x18571a8,46,46),(0x106f148,46,49),(0x55dd464,46,53),(0x320753,46,54),(0xa28fa,48,48),(0x106f148,48,50),(0xb47abc,48,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t14102 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14102

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve14102 : AffineWireTree.Solves t14102 goal := N14102.conclusion
theorem solve14101 : AffineWireTree.Solves t14101 goal := N14101.conclusion
theorem solve14100 : AffineWireTree.Solves t14100 goal := N14100.conclusion
theorem solve14099 : AffineWireTree.Solves t14099 goal := N14099.conclusion
theorem solve14098 : AffineWireTree.Solves t14098 goal := AffineWireTree.combine t14098 l14098 goal solve14099 solve14100
theorem solve14097 : AffineWireTree.Solves t14097 goal := AffineWireTree.combine t14097 l14097 goal solve14098 solve14101
theorem solve14096 : AffineWireTree.Solves t14096 goal := N14096.conclusion
theorem solve14095 : AffineWireTree.Solves t14095 goal := AffineWireTree.combine t14095 l14095 goal solve14096 solve14097
theorem solve14094 : AffineWireTree.Solves t14094 goal := AffineWireTree.combine t14094 l14094 goal solve14095 solve14102
theorem solve14093 : AffineWireTree.Solves t14093 goal := N14093.conclusion
theorem solve14092 : AffineWireTree.Solves t14092 goal := N14092.conclusion
theorem solve14091 : AffineWireTree.Solves t14091 goal := AffineWireTree.combine t14091 l14091 goal solve14092 solve14093
theorem solve14090 : AffineWireTree.Solves t14090 goal := N14090.conclusion
theorem solve14089 : AffineWireTree.Solves t14089 goal := N14089.conclusion
theorem solve14088 : AffineWireTree.Solves t14088 goal := N14088.conclusion
theorem solve14087 : AffineWireTree.Solves t14087 goal := AffineWireTree.combine t14087 l14087 goal solve14088 solve14089
theorem solve14086 : AffineWireTree.Solves t14086 goal := AffineWireTree.combine t14086 l14086 goal solve14087 solve14090
theorem solve14085 : AffineWireTree.Solves t14085 goal := AffineWireTree.combine t14085 l14085 goal solve14086 solve14091
theorem solve14084 : AffineWireTree.Solves t14084 goal := N14084.conclusion
theorem solve14083 : AffineWireTree.Solves t14083 goal := N14083.conclusion
theorem solve14082 : AffineWireTree.Solves t14082 goal := AffineWireTree.combine t14082 l14082 goal solve14083 solve14084
theorem solve14081 : AffineWireTree.Solves t14081 goal := N14081.conclusion
theorem solve14080 : AffineWireTree.Solves t14080 goal := AffineWireTree.combine t14080 l14080 goal solve14081 solve14082
theorem solve14079 : AffineWireTree.Solves t14079 goal := N14079.conclusion
theorem solve14078 : AffineWireTree.Solves t14078 goal := AffineWireTree.combine t14078 l14078 goal solve14079 solve14080
theorem solve14077 : AffineWireTree.Solves t14077 goal := AffineWireTree.combine t14077 l14077 goal solve14078 solve14085
theorem solve14076 : AffineWireTree.Solves t14076 goal := N14076.conclusion
theorem solve14075 : AffineWireTree.Solves t14075 goal := N14075.conclusion
theorem solve14074 : AffineWireTree.Solves t14074 goal := N14074.conclusion
theorem solve14073 : AffineWireTree.Solves t14073 goal := AffineWireTree.combine t14073 l14073 goal solve14074 solve14075
theorem solve14072 : AffineWireTree.Solves t14072 goal := AffineWireTree.combine t14072 l14072 goal solve14073 solve14076
theorem solve14071 : AffineWireTree.Solves t14071 goal := N14071.conclusion
theorem solve14070 : AffineWireTree.Solves t14070 goal := AffineWireTree.combine t14070 l14070 goal solve14071 solve14072
theorem solve14069 : AffineWireTree.Solves t14069 goal := AffineWireTree.combine t14069 l14069 goal solve14070 solve14077
theorem solve14068 : AffineWireTree.Solves t14068 goal := AffineWireTree.combine t14068 l14068 goal solve14069 solve14094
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
    have v14064 : Valid t14064 x := by
      refine push_valid 38 t12106 ⟨negLinear l12106, true⟩ x v12106 ?_
      change 0 < evalLinear (negLinear l12106) x
      rw [evalLinear_neg, e12106]
      exact neg_pos.mpr (hneg 1423 (by decide))
    have e14064 : evalLinear l14064 x = signedMass w 4785 := eval_mask w 4785 l14064 (by decide +kernel)
    have v14065 : Valid t14065 x := by
      refine push_valid 38 t14064 ⟨l14064, false⟩ x v14064 ?_
      change 0 ≤ evalLinear l14064 x
      rw [e14064]
      exact hpos 4785 (by decide)
    have e14065 : evalLinear l14065 x = signedMass w 4414 := eval_mask w 4414 l14065 (by decide +kernel)
    have v14066 : Valid t14066 x := by
      refine push_valid 38 t14065 ⟨l14065, false⟩ x v14065 ?_
      change 0 ≤ evalLinear l14065 x
      rw [e14065]
      exact hpos 4414 (by decide)
    have e14066 : evalLinear l14066 x = signedMass w 4775 := eval_mask w 4775 l14066 (by decide +kernel)
    have v14067 : Valid t14067 x := by
      refine push_valid 38 t14066 ⟨l14066, false⟩ x v14066 ?_
      change 0 ≤ evalLinear l14066 x
      rw [e14066]
      exact hpos 4775 (by decide)
    have e14067 : evalLinear l14067 x = signedMass w 2424 := eval_mask w 2424 l14067 (by decide +kernel)
    have v14068 : Valid t14068 x := by
      refine push_valid 38 t14067 ⟨l14067, false⟩ x v14067 ?_
      change 0 ≤ evalLinear l14067 x
      rw [e14067]
      exact hpos 2424 (by decide)
    exact solve14068 x (fun j => hw.nonneg _) (weights_mass w hw) v14068
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := W113Vega13.PhysicalCase.solution
