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
def t14103 := AffineClosure.negative t14067 l14067
def l14103 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,-1,1,1]
def t14104 := AffineClosure.positive t14103 l14103
def l14104 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14105 := AffineClosure.positive t14104 l14104
def l14105 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t14106 := AffineClosure.positive t14105 l14105
def l14106 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14107 := AffineClosure.positive t14106 l14106
def l14107 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t14108 := AffineClosure.positive t14107 l14107
def t14109 := AffineClosure.negative t14107 l14107
def t14110 := AffineClosure.negative t14106 l14106
def t14111 := AffineClosure.negative t14105 l14105
def l14111 : Linear 13 := ![-1,-1,1,1,1,-1,1,1,1,-1,1,-1,-1]
def t14112 := AffineClosure.positive t14111 l14111
def l14112 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t14113 := AffineClosure.positive t14112 l14112
def l14113 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14114 := AffineClosure.positive t14113 l14113
def t14115 := AffineClosure.negative t14113 l14113
def l14115 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t14116 := AffineClosure.positive t14115 l14115
def t14117 := AffineClosure.negative t14115 l14115
def t14118 := AffineClosure.negative t14112 l14112
def t14119 := AffineClosure.negative t14111 l14111
def l14119 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14120 := AffineClosure.positive t14119 l14119
def t14121 := AffineClosure.negative t14119 l14119
def t14122 := AffineClosure.negative t14104 l14104
def l14122 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t14123 := AffineClosure.positive t14122 l14122
def l14123 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,1,1,1,-1]
def t14124 := AffineClosure.positive t14123 l14123
def l14124 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,1,1]
def t14125 := AffineClosure.positive t14124 l14124
def l14125 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t14126 := AffineClosure.positive t14125 l14125
def t14127 := AffineClosure.negative t14125 l14125
def t14128 := AffineClosure.negative t14124 l14124
def t14129 := AffineClosure.negative t14123 l14123
def t14130 := AffineClosure.negative t14122 l14122
def t14131 := AffineClosure.negative t14103 l14103
def l14131 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t14132 := AffineClosure.positive t14131 l14131
def l14132 : Linear 13 := ![1,1,-1,-1,1,-1,-1,1,-1,1,-1,-1,1]
def t14133 := AffineClosure.positive t14132 l14132
def l14133 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t14134 := AffineClosure.positive t14133 l14133
def t14135 := AffineClosure.negative t14133 l14133
def l14135 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t14136 := AffineClosure.positive t14135 l14135
def l14136 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t14137 := AffineClosure.positive t14136 l14136
def t14138 := AffineClosure.negative t14136 l14136
def t14139 := AffineClosure.negative t14135 l14135
def l14139 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14140 := AffineClosure.positive t14139 l14139
def t14141 := AffineClosure.negative t14139 l14139
def t14142 := AffineClosure.negative t14132 l14132
def l14142 : Linear 13 := ![1,1,-1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t14143 := AffineClosure.positive t14142 l14142
def t14144 := AffineClosure.negative t14142 l14142
def l14144 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t14145 := AffineClosure.positive t14144 l14144
def l14145 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,-1,1]
def t14146 := AffineClosure.positive t14145 l14145
def l14146 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14147 := AffineClosure.positive t14146 l14146
def t14148 := AffineClosure.negative t14146 l14146
def l14148 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,1,-1,-1,1]
def t14149 := AffineClosure.positive t14148 l14148
def l14149 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,1,1]
def t14150 := AffineClosure.positive t14149 l14149
def t14151 := AffineClosure.negative t14149 l14149
def t14152 := AffineClosure.negative t14148 l14148
def t14153 := AffineClosure.negative t14145 l14145
def l14153 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t14154 := AffineClosure.positive t14153 l14153
def l14154 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14155 := AffineClosure.positive t14154 l14154
def t14156 := AffineClosure.negative t14154 l14154
def t14157 := AffineClosure.negative t14153 l14153
def l14157 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,-1,-1,-1,1]
def t14158 := AffineClosure.positive t14157 l14157
def l14158 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t14159 := AffineClosure.positive t14158 l14158
def t14160 := AffineClosure.negative t14158 l14158
def t14161 := AffineClosure.negative t14157 l14157
def t14162 := AffineClosure.negative t14144 l14144
def l14162 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14163 := AffineClosure.positive t14162 l14162
def t14164 := AffineClosure.negative t14162 l14162
def l14164 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t14165 := AffineClosure.positive t14164 l14164
def l14165 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,-1,1]
def t14166 := AffineClosure.positive t14165 l14165
def l14166 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t14167 := AffineClosure.positive t14166 l14166
def t14168 := AffineClosure.negative t14166 l14166
def t14169 := AffineClosure.negative t14165 l14165
def l14169 : Linear 13 := ![1,-1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t14170 := AffineClosure.positive t14169 l14169
def l14170 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t14171 := AffineClosure.positive t14170 l14170
def t14172 := AffineClosure.negative t14170 l14170
def t14173 := AffineClosure.negative t14169 l14169
def t14174 := AffineClosure.negative t14164 l14164
def t14175 := AffineClosure.negative t14131 l14131
def l14175 : Linear 13 := ![1,-1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t14176 := AffineClosure.positive t14175 l14175
def l14176 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,1,-1]
def t14177 := AffineClosure.positive t14176 l14176
def l14177 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t14178 := AffineClosure.positive t14177 l14177
def l14178 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,1,1]
def t14179 := AffineClosure.positive t14178 l14178
def l14179 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t14180 := AffineClosure.positive t14179 l14179
def t14181 := AffineClosure.negative t14179 l14179
def l14181 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14182 := AffineClosure.positive t14181 l14181
def l14182 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t14183 := AffineClosure.positive t14182 l14182
def t14184 := AffineClosure.negative t14182 l14182
def t14185 := AffineClosure.negative t14181 l14181
def t14186 := AffineClosure.negative t14178 l14178
def l14186 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t14187 := AffineClosure.positive t14186 l14186
def l14187 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t14188 := AffineClosure.positive t14187 l14187
def t14189 := AffineClosure.negative t14187 l14187
def l14189 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t14190 := AffineClosure.positive t14189 l14189
def t14191 := AffineClosure.negative t14189 l14189
def t14192 := AffineClosure.negative t14186 l14186
def l14192 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t14193 := AffineClosure.positive t14192 l14192
def t14194 := AffineClosure.negative t14192 l14192
def t14195 := AffineClosure.negative t14177 l14177
def l14195 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t14196 := AffineClosure.positive t14195 l14195
def l14196 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t14197 := AffineClosure.positive t14196 l14196
def t14198 := AffineClosure.negative t14196 l14196
def t14199 := AffineClosure.negative t14195 l14195
def l14199 : Linear 13 := ![1,1,-1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t14200 := AffineClosure.positive t14199 l14199
def t14201 := AffineClosure.negative t14199 l14199
def t14202 := AffineClosure.negative t14176 l14176
def l14202 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,-1,1]
def t14203 := AffineClosure.positive t14202 l14202
def l14203 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t14204 := AffineClosure.positive t14203 l14203
def t14205 := AffineClosure.negative t14203 l14203
def t14206 := AffineClosure.negative t14202 l14202
def l14206 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t14207 := AffineClosure.positive t14206 l14206
def t14208 := AffineClosure.negative t14206 l14206
def l14208 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t14209 := AffineClosure.positive t14208 l14208
def l14209 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t14210 := AffineClosure.positive t14209 l14209
def t14211 := AffineClosure.negative t14209 l14209
def t14212 := AffineClosure.negative t14208 l14208
def t14213 := AffineClosure.negative t14175 l14175
def l14213 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,1,1,1,-1]
def t14214 := AffineClosure.positive t14213 l14213
def l14214 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t14215 := AffineClosure.positive t14214 l14214
def t14216 := AffineClosure.negative t14214 l14214
def l14216 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14217 := AffineClosure.positive t14216 l14216
def t14218 := AffineClosure.negative t14216 l14216
def t14219 := AffineClosure.negative t14213 l14213
def l14219 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t14220 := AffineClosure.positive t14219 l14219
def t14221 := AffineClosure.negative t14219 l14219
end W113Vega13.C00

namespace W113Vega13.C00.N14108
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14108
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14108.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1ad64bc72595dc2fd9c18,0x1001010200110,[.raw 2 0x1f77fd7 19 0x139020531052e142414230221021f061c140f]⟩,⟨2,0x5911fe87426281bc5d70e,0x1001010120001,[.raw 2 0x1f777fd 19 0x131020a390538052e04210220021f021d0a0f]⟩,⟨2,0x2216b86b0fcbec1a158e,0x1001010121000,[.raw 2 0x1f7777f 33 0x1380203a93432323231192e4b2d03a92c012a0e29322402ca210a20281d079d19]⟩,⟨2,0x4b5eebb837c067d84d43c,0x1001020110001,[.raw 2 0x1f7f5fd 17 0x131020a390538052e0220061f021d0a0d]⟩,⟨2,0xad8162e3b0b6dd77033b8,0x1001020111000,[.raw 2 0x1f7f57f 19 0x138021934052d192c01290a24141f021b3c0f]⟩,⟨2,0x5f5345d848c511192c052,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x4dab9327398fbdb32952,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x19146c5cf96ec412c39c6,0x2011010000111,[.raw 2 0x3d77fd5 10 0x1340201300224020306]⟩,⟨2,0x136d5d19d11229fc0f0e,0x110121000111,[.raw 2 0x35ddfd5 19 0x1934052d192c01290a24141f021b3c0f013802]⟩,⟨2,0x52a2308f1af084621922,0x100101110200,[.raw 2 0x37dd5ff 8 0x12c020134020304]⟩,⟨2,0x93481d83871de62987920,0x2001010100110,[.raw 2 0x3f777d7 8 0x13902012e020004]⟩,⟨2,0x49d78e2bd3338961b4830,0x1011010001211,[.raw 2 0x1d77f75 8 0x134020304012c02]⟩,⟨2,0x183981df2bb1fa7542b9e,0x110121011001,[.raw 2 0x35ddd7d 17 0x5380a31052e0220061f021d0a0d013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14108.length) := [(0x2ada6f4fb92c1f5f9c374,3,15),(0xb0a3225b4243a7b249e6,3,41),(0x4aab435920a370011de80,11,14),(0x98d88d611d61f5cef98aa,13,47),(0x12cf83cb9558ef0a365286,13,48),(0x575e4cf8d1e00ef34c3f6,13,52),(0x1b1e2c2cfb8aee7429746e,14,45),(0xa20a4a54b8e98b26b0dc,14,46),(0xbdc5c46b03a62b87b634,15,47),(0x5999aef4fcda3787ea5d8,16,52),(0x487a883f33a4bc8c625358,17,36),(0x4a1020bb92f52d3612b20,17,46),(0x1374421badacaaeea4f104,17,48),(0x477e1322368409b6db7a2,17,56),(0x2f25d6ac38362a801c70,18,31),(0x2d0b2e05bf3bbcbfb90a4,18,33),(0x11a08ed1ae5a9bc81bad8,18,45),(0xc82583b4e00e798e0da8,18,52),(0x119cf580a1bea559379442,18,56),(0xad5babaead9ff2f39c27e,19,52),(0x71c36cf7cb777afa78bf2,19,55),(0x12f1e3e33fc1d57b4958e,21,46),(0x27b19628e162f07017678,22,31),(0x143fc551ce44b74942634,22,33),(0x4e7f9e5e39d8112b7a33c,22,46),(0x32f28acbc02eaa9027218,24,34),(0x11d6f6d362aa889336b7e0,24,35),(0x171000dddd5b5bc8e4360,24,56),(0x3fc6ffc8446f0e294282e,25,52),(0x72d38a0e20fc5ebce954,25,55),(0x267fd5db579ad3d75a3a8,26,26),(0x10dcee28a7502e3a17549e,26,46),(0xb13847b38e5188b549702,26,47),(0x50b01786041e5a98f66a4,26,48),(0xa377717202cb9a74cdf24,26,52),(0x52f12e67940f108bd7744,26,56),(0x3810a27e9ec155c449988,27,29),(0x13f95a42967fafed8a6ddc,27,43),(0x8fc399cca065cd596b454,27,53),(0x46dfa7964874d2d1604bc,28,29),(0xeca20c507c25c80695040,28,36),(0x8a05f39a9a99d9b1a9866,28,53),(0x28a4d21741b50ff7661e8,29,29),(0x42aeb68c6d56a4f05f46,29,39),(0x2b85f155059fbb52e298,29,42),(0x74954e86d96719fd3a2c8,29,48),(0x12da32deed39825248b94,29,53),(0x311ef92b19b3a263dae84,31,31),(0x3441e25365c27366d0c8,31,40),(0x7292969c32b046c9d613e,31,43),(0x10642538888addddf6f84c,31,46),(0xdce0e57d0e3001ce75632,31,47),(0x11b4f195c6abe058643b6c,31,53),(0x2ea49a468499382c8af08,32,32),(0xdff2d827cbfb884e318,32,39),(0x77a235d14a09f72c63eb4,32,43),(0x46329f80dce6d1a0b1d18,32,46),(0xd2c9c458954d4ed72746c,33,35),(0xcfa8cb5c0d66a93a78742,33,46),(0x6aab7be283f2ede9da7ce,33,47),(0x81dfb3a7dc79f63eb372a,33,48),(0x71de8165dc4ac3b848ce4,33,50),(0x27c34aec20339c09b58ea,34,38),(0x5e83264b9b0641153c7b2,35,38),(0x181748d94a83e0ab0cd5e,36,38),(0xe9b2319f83078c620546,36,39),(0x58bc0d2ff0d218eb81bf,38,43),(0x21774b78c12234ba111c8,38,47),(0x17a1abc3e19de622dbd5c,38,56),(0x8967ea62081e00f4fec,39,39),(0xb8265b7e23676d8d064d,39,43),(0x12d4d56a810c882d70197,39,44),(0x680604dad036ea69791,39,48),(0xc37c01456f73585e4fd6,39,53),(0xeff667d5c89418eb6f42,40,43),(0x25e3b89e223a973f9d83f,41,47),(0x1d184bb8f96ce17d71418,41,56),(0x128f65394a49975820869,42,56)]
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
theorem conclusion : AffineWireTree.Solves t14108 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14108

namespace W113Vega13.C00.N14109
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14109
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14109.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xcd3b97bbb8a6436dcda,0x1001010100112,[.raw 2 0x1f777d7 6 0x13302013902]⟩,⟨2,0xb06244e7783eb9dcb62,0x1001010102110,[.raw 2 0x1f777d7 6 0x13702013902]⟩,⟨2,0x1368cbe15e4ec7938c6a,0x1001010101210,[.raw 2 0x1f77777 10 0x1370201390134012c06]⟩,⟨2,0x3658c89876e06dc4250e,0x1001020111000,[.raw 2 0x1f7f57f 19 0x138021934052d192c01290a24141f021b3c0f]⟩,⟨2,0x183e79e5a98352831b00,0x1001010121000,[.raw 2 0x1f7777f 33 0x1380203a93432323231192e4b2d03a92c012a0e29322402ca210a20281d079d19]⟩,⟨2,0x2c8cb501ee232308b76,0x1001010120100,[.raw 2 0x1f777df 12 0x1380134012c060139020104]⟩,⟨2,0x184a64499d0a47ff2a,0x110101021001,[.raw 2 0x35ddf7d 23 0x1390219380a3714340a320a2d142c061d021902101913]⟩,⟨2,0x67ca2db99548178cf2,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x1a11a88b94ffd163b4e6,0x110101011002,[.raw 2 0x35ddd7f 6 0x13902013302]⟩,⟨2,0xb3ff833e2e3e6ce1d02,0x110121000111,[.raw 2 0x35ddfd5 19 0x1934052d192c01290a24141f021b3c0f013802]⟩,⟨2,0x46993cba82b90e89bd6,0x100102111100,[.raw 2 0x37df55f 10 0x1390137012c06012b02]⟩,⟨2,0x214c86087b87b7027c,0x100101111200,[.raw 2 0x37dd57f 10 0x1390137012c06013402]⟩,⟨2,0x6ec1f155a47edc511f8,0x2100101111000,[.raw 2 0x37dd57f 12 0x13901370130022408013402]⟩,⟨2,0x6a845e923da0cef30e,0x2011010000111,[.raw 2 0x3d77fd5 12 0x13402013901370130022408]⟩,⟨2,0x13a76a2c532033096e30,0x1011010001211,[.raw 2 0x1d77f75 10 0x1390137013406012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14109.length) := [(0x2cb7f88f15f21bee82ae,13,47),(0x3aa6ae6b41cda9819d64,13,48),(0x6db90bbd2fdf254aefe2,13,55),(0x1e738448ecf1eb68ee34,14,35),(0x9a243d0de485750184a,14,45),(0x17777363bc669b64ae3c,14,50),(0x5242c531100c2b515a86,14,53),(0x589969f6b10695f0a31c,15,55),(0xaecf515fa39feb6e2d8,16,31),(0x889d6bb047698c894534,16,57),(0x15b253b1f8e3b7d624288,17,36),(0x2823b97fe1defc090064,17,48),(0x24d5fae7058343311d18,18,45),(0x5477ca298206eea6c02,18,49),(0x1a2a446be9ea2b0a61dc,18,56),(0x5c10f731f44c0e8c11be,19,52),(0x339f1091d26e5f4cdd5c,21,35),(0xeba8abb4eca50717914,22,22),(0x25cbe6127d833615d242,22,45),(0xc865863465954a05ffe,22,52),(0xa67e9e2a69a6930c6c,22,53),(0xeaa01d66e6efa414084,23,36),(0x66b3a702652c004dc6a,23,56),(0x9121359c2dba9d1b8564,24,34),(0x16b03bc62bbabbbb96,24,39),(0x14a156745b8353dddb66,24,48),(0x1c935e09a8fe4a848344,24,55),(0x358a92b6d77e414341bc,24,56),(0x8c85cfab8d0d5c23698,25,47),(0x30bb1cbfb334e6ac7bbe,25,57),(0x9f6952b36be6f516a4c,26,46),(0x77e341443b389b5d29a2,26,48),(0x19516a7c300c010f628c,26,50),(0x1412ec23319cf0d08302,26,53),(0x19db9e6dbc804ef492a8,27,29),(0x46508b5e71c4200b5834,27,34),(0x816cae21af12fc938f4c,27,43),(0x6062a7dd23c93267cdcc,28,53),(0x816f2f4dc6073d56b08,29,29),(0x2c93d8f51e8829ba350,29,39),(0x9734055e4cfc2fa8adc,29,43),(0x12bf1b04d7f15c7fd1c4,29,47),(0x752452ae6d2ca6153a44,29,48),(0x1a6d1e2c34a10afcc27a,29,55),(0xfe44c9b8d67f8d5ac04,30,43),(0x1aed739a38787ad29b00,30,53),(0x3a7fd0a20ee17752dc0,31,31),(0xcd2200ac193a05254,31,36),(0x17f5f398d4463eeba940,31,46),(0x2f227fc220be98058682,31,53),(0x40157960b27dbf4f2f4,32,32),(0x3f4cb4b9167fa383f6ac,32,35),(0x3c49566ded448ed6cefa,32,47),(0x161da996e623825045a6,33,46),(0x1073b60db82ca3341f14,33,48),(0xe05c74bc49ea68ec7ce,33,50),(0xb7aadd972fa3ca5cb0,33,55),(0x2a475083f049d4710a8,35,38),(0x5bae288b0f7823fc11a,35,40),(0x3a87a785a69b5892798,35,42),(0x1e240859cbe3fc323de,36,38),(0x5ecfea3a0992b244ef,38,43),(0x237d6b20d69e7f2337,39,39),(0x50683093b640fd94e17,39,43),(0xdcea9aba2d444769d04,39,44),(0x56bdd5e0a00650d4f91,39,53),(0x129121f9642980750ba,39,56),(0x730735af4e5dbdadffb,40,43),(0x417f09f000f7b022e47,40,56),(0x6469f829900ba692b67,41,47),(0x63ce91e6c84e7a9b6482,44,48),(0x1cca97009dfa3c9510f2,46,46),(0x1ab319eab62ff8f404a6,46,56),(0xa9b3fe1b58c9ab9b0f1,46,57),(0x3d60dd1aad152d3a47df,52,55),(0x17b7e68ebe02ed6dc93ff,57,57)]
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
theorem conclusion : AffineWireTree.Solves t14109 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14109

namespace W113Vega13.C00.N14110
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14110
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14110.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0xf2a7385,0x1001010111200,[.raw 2 0x1f7757f 6 0x13602013802]⟩,⟨2,0xf7afcd8,0x1001010110002,[.raw 2 0x1f775ff 8 0x131020138020304]⟩,⟨2,0xb451814,0x2001010101110,[.raw 2 0x3f77757 10 0x1370201380131012e06]⟩,⟨2,0x27f17f2,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1f0e1c6,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x584a921,0x2110101010001,[.raw 2 0x35dddfd 10 0x1380131012e06013702]⟩,⟨2,0x427fbf9,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x393a2bd,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13402012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14110.length) := [(0x68567,0,0),(0xd0db8,0,1),(0xd0fc1,0,2),(0xd0e9c,0,3),(0xd0ce5,0,4),(0xd0f9f,0,5),(0xd0fac,0,6),(0xd0e27,0,7),(0xd11a0,0,8),(0xd0c97,0,9),(0xd0ae8,0,10),(0xd0dfd,0,11),(0xd0d9f,0,12),(0x6871b,1,1),(0xd1143,1,2),(0xd0f4c,1,3),(0xd115d,1,4),(0xd0ee1,1,5),(0xd0b44,1,6),(0xd0a35,1,7),(0xd0f9f,1,8),(0xd0b18,1,9),(0xd0a96,1,10),(0xd0d65,1,11),(0xd1017,1,12),(0x20961d6d,1,47),(0x1f03a8dd,1,52),(0x77166de,1,53),(0x685dd,2,2),(0xd10bd,2,3),(0xd138c,2,4),(0xd0a4d,2,5),(0xd097d,2,6),(0xd0afe,2,7),(0xd0f5a,2,8),(0xd1316,2,9),(0xd0bcf,2,10),(0xd08a2,2,11),(0xd132a,2,12),(0x685a5,3,3),(0xd0b97,3,4),(0xd0e99,3,5),(0xd0fea,3,6),(0xd0df7,3,7),(0xd0bfa,3,8),(0xd0b89,3,9),(0xd1072,3,10),(0xd1407,3,11),(0xd0aad,3,12),(0x26a2f49b,3,36),(0x34fd0347,3,44),(0x723b805b,3,45),(0x17d925af3,3,46),(0xcf15272e,3,49),(0x213eeffa,3,50),(0x5570d514,3,52),(0x2d41dc88,3,53),(0x68665,4,4),(0xd0e14,4,5),(0xd0f57,4,6),(0xd0b22,4,7),(0xd0ee2,4,8),(0xd0a09,4,9),(0xd0bc1,4,10),(0xd1338,4,11),(0xd0be8,4,12),(0x3e033248,4,47),(0x61fe4be0,4,48),(0x68611,5,5),(0xd0e65,5,6),(0xd1059,5,7),(0xd0cbb,5,8),(0xd1290,5,9),(0xd1085,5,10),(0xd0bfc,5,11),(0xd0ece,5,12),(0x6869c,6,6),(0xd1171,6,7),(0xd0c4f,6,8),(0xd1104,6,9),(0xd1166,6,10),(0xd0a63,6,11),(0xd1041,6,12),(0x68976,7,7),(0xd0cab,7,8),(0xd0edf,7,9),(0xd11ed,7,10),(0xd0df6,7,11),(0xd0bba,7,12),(0x1ddb4ed2,7,43),(0xab4c204d,7,47),(0x458304c7,7,56),(0x68579,8,8),(0xd0d69,8,9),(0xd10a3,8,10),(0xd1216,8,11),(0xd0d0e,8,12),(0x68353,9,9),(0xd0f18,9,10),(0xd14f9,9,11),(0xd09a3,9,12),(0x47eca1a8,9,36),(0x686c9,10,10),(0xd0a3d,10,11),(0xd0e2f,10,12),(0x6818f,11,11),(0xd147e,11,12),(0x19ee8dac,11,43),(0x68568,12,12),(0x638bdca,18,46),(0x7dc0287,20,48),(0xff63536,22,49),(0x538e4a38,24,34),(0x8297ff9,24,35),(0x163d2f26,24,48),(0x4b2ea47,24,55),(0x214ea1e,25,47),(0x6c94639,25,48),(0x9884dc2,25,52),(0xdd5b8e,27,34),(0xf420543,27,35),(0x1cd4de99,28,36),(0x29c0ecdb,29,43),(0x7050025,29,46),(0x3b43f,29,47),(0x23e7eaa7,29,48),(0xece7007,29,53),(0x281e66,30,53),(0xeea193c,31,53),(0x47a50ac,32,34),(0x221f04c1,32,36),(0x11a3f962,32,48),(0x3bacaec0,34,44),(0x2a0f26,34,45),(0x366ebfd,34,46),(0x3d2bbca9,34,48),(0x235c53e0,35,46),(0x1d7c2dda,35,52),(0x439202f6,36,46),(0x3cd599f2,36,47),(0xc59b8d7d,36,52),(0x255d6c,39,45),(0x18ca4f9,39,46),(0x6a542e0,39,49),(0x9a9306,40,55),(0x56f77b23,43,45),(0x3d344ed0,43,53),(0x29135f9c,43,54),(0x306a787c,44,46),(0x4b31eccc,45,47),(0x402f6a11,45,53),(0x2043c140,46,47),(0x143ab4f5,46,48),(0x176f19cc,46,55),(0x6ac1f3e5,46,56),(0x76242a14,47,49),(0x97566872,48,49),(0x140e7d52,48,50),(0x16e8e22c,48,54),(0x151b908d,49,52),(0x21601578,49,56),(0x990dbf9,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x3351e,![2,26,30,1,25,-10,-10,-40,1,-17,-30,-10,13]),(0x4f756,![36,-29,10,-5,23,23,-20,-9,-38,-40,26,20,-15]),(0x3010736,![2,-1,-3,-2,3,0,-4,-2,4,2,1,-1,-1]),(0x94302,![19,13,-18,12,13,-27,-12,7,-38,22,19,-19,40]),(0xe02e8,![9,-4,-24,-14,-12,-4,-3,25,-15,16,40,27,-7]),(0x25bc5,![27,17,16,-26,9,-35,-30,-13,0,-14,-17,40,21]),(0xb85b6,![34,-11,-10,11,40,16,-15,-24,-15,-11,10,-2,-36]),(0x89d7f,![15,4,-27,18,21,-23,-24,7,-9,33,2,-38,40]),(0x94574,![5,-30,-27,-6,-14,17,27,40,-25,-3,39,-7,-11]),(0x31e7c44,![2,-1,3,3,2,1,0,-1,-4,-4,-1,-1,0]),(0x17102b,![9,20,23,-25,-20,-14,10,-1,-22,-15,10,40,-8]),(0xb4db2,![40,24,-23,-2,28,-22,-6,-21,-28,34,20,-13,-16])]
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
theorem conclusion : AffineWireTree.Solves t14110 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14110

namespace W113Vega13.C00.N14114
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14114
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14114.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x449f964a8aa41d83f78,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x2f6d6a5af09fbe73cbc,0x1001010121000,[.raw 2 0x1f7777f 21 0x13a02053737340532052d372c02292a21021d7311]⟩,⟨2,0x3d747fbd539d6730d48,0x1001020111000,[.raw 2 0x1f7f57f 26 0x13a02193819351933412d012a022950241421141f1a1b01cd15]⟩,⟨2,0x4c96d9e5f190e19400c,0x1001010100112,[.raw 2 0x1f777d7 8 0x133020137020304]⟩,⟨2,0x5bcac4e46cff0b78b42,0x1001010101112,[.raw 2 0x1f77757 8 0x133020304013702]⟩,⟨2,0x3bc6a9fd2f302ebbbf8,0x110101020001,[.raw 2 0x35ddffd 8 0x137020136020104]⟩,⟨2,0x6d5ef834d0df6f30e12,0x110101020011,[.raw 2 0x35ddff5 8 0x137020104013602]⟩,⟨2,0x12477b2f283d5db4364,0x1001010110002,[.raw 2 0x1f775ff 6 0x13102013902]⟩,⟨2,0x482ad7ba9b970edf428,0x1001010112000,[.raw 2 0x1f775ff 6 0x13a02013902]⟩,⟨2,0x69244b4547ed528055a,0x110101001112,[.raw 2 0x35ddf57 6 0x13902013102]⟩,⟨2,0x1a6596396979323590,0x110101200111,[.raw 2 0x35ddfd5 12 0x139012c012b022208013a02]⟩,⟨2,0x41dbfd1c720eea6f2d6,0x2100101111000,[.raw 2 0x37dd57f 10 0x1300224020306013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14114.length) := [(0x6ecb59d2a3467eb9b440,1,52),(0x56074683f4b7df69e2a,11,46),(0x79e1469db99ef968af6,13,48),(0x37229731fd6a708b312,13,57),(0x9a6a032283bd899f548,14,35),(0xff6eaa65d863bc5473c,16,52),(0x2127a232b0a326f4d1e2,16,57),(0x1c92b7efffbc5bb7fd86,16,58),(0x3de57d20e27ad2e10a0,17,35),(0x79931770c37275d17dc,17,50),(0x2fd455228036cd2b91c,17,53),(0xb0a051cb9e475c32a04,17,58),(0x6652fb3b680daa83a80,18,53),(0x19a4eca63fd6e3998cfc,18,58),(0x167459f1862c0d482fc,22,22),(0x2eb58b9fa1e979f94f2,22,43),(0x72ba39a28a219ce5384,22,51),(0x2484e998108b18a1d90,22,53),(0x285e9958939a6bb264e,22,58),(0x344f4d3db3cbdfbe830,24,35),(0x1a161d3195498e0235be,26,48),(0x4a7fb56dade7aceef32,26,50),(0x21ef69056de078754fe,26,53),(0xd02fba8d94c7c7353f6,26,57),(0x386a601ba7e49aae2c,27,39),(0x10f7bf4fba6aee04e608,28,34),(0xde1840b6ac465f8bcf0,28,36),(0x2e2ed5a985cb2b41de,28,43),(0x2a60a11f3283b844d9a,28,47),(0x2cb18cf63c667b7597a,28,53),(0x2ffa07f87407af8968c,29,29),(0x9d1098c3d70c7f98ae,29,39),(0xa057f26579a2d906afe,29,43),(0x19fa3f893a0ea63ed70,29,46),(0x7a2bd3bd213cfb030a8,29,48),(0x1abb5a92818ccbbbf106,29,55),(0x25656d328ceef1ae690,31,46),(0xa75bf811e602d79133e,31,53),(0xce7c6f9c8300ae16a4c,31,57),(0x15d685368d9089aa2568,31,58),(0xe555de8863cf8aa200c,32,36),(0x194fd19df106f390045c,32,47),(0x146992d3b5424f6e1eac,33,48),(0x30233899040378fb870,33,50),(0x8bf6a6f7b3f989ed42e,33,53),(0xed53be5916c370f77e4,33,57),(0x1568b07047a94e3781e,34,38),(0xf8a376f336cec984f6,34,39),(0xf732ae466a4ecbe382,35,42),(0x3ad6c18e48f05109bb36,35,52),(0x16438835fb70bf2e5e8,36,39),(0x15dfbfc1e5a4d4b10fd,38,53),(0x2201e7ce0946b1b849,39,39),(0x1d40cb8106ff8b3b97b,39,43),(0x568b1557feca9fae134,39,44),(0x1c04e8c943b16dc4885,39,47),(0xcf5ddd796df971b8a,39,53),(0x2cd4598317ed8a87c95,39,55),(0x1b6173d1f84225042e5,39,58),(0x1b4928b3e89924ee07e,40,43),(0x1c61fff48d414591231,40,58),(0x1d4ba8a81a8a2811e0a,41,48),(0x3bfd22ccc874eeec47,42,58),(0xedb8cc00ece2384269b,43,52),(0x2165dfbcd48064c96f08,43,55),(0x756f738ad8a689464ba,44,48),(0x10a18d945bc99dcb96c,44,50),(0x16ce347edb2958ceebc8,45,48),(0x32c9ed62d1f166f272bf,45,57),(0x5dde23846bda6272ebb,46,46),(0x73d7ff07e1946f2e026,46,55),(0x4494de7fe1b473414727,46,57),(0x146487cf8eb711475181,47,55),(0x1651ed5a22eb2d27dadb,48,49),(0x491d73cb6a78c0aee04,48,52),(0x3c92facdbe7260241cf,50,50),(0x122aae9f08f35e6106ef,51,51),(0x329dbc1b66a29891fe8,51,52)]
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
theorem conclusion : AffineWireTree.Solves t14114 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14114

namespace W113Vega13.C00.N14116
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14116
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14116.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x8199f11,0x110101010002,[.raw 2 0x35dddff 8 0x137020133020304]⟩,⟨2,0xd5366f5,0x110101020001,[.raw 2 0x35ddffd 8 0x137020136020104]⟩,⟨2,0x716aaed,0x1001010110002,[.raw 2 0x1f775ff 6 0x13102013902]⟩,⟨2,0x11c97cfa,0x1001010111200,[.raw 2 0x1f7757f 6 0x13602013a02]⟩,⟨2,0x10f6b6b,0x110101020011,[.raw 2 0x35ddff5 8 0x137020104013602]⟩,⟨2,0x3b9dea,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x7c1e19,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x5b5d733,0x101101011002,[.raw 2 0x375dd7f 10 0x13b0201340224022306]⟩,⟨2,0x5d09d72,0x110101001112,[.raw 2 0x35ddf57 6 0x13902013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14116.length) := [(0x54ac5,0,0),(0xa8b3b,0,1),(0xa9077,0,2),(0xa8fdc,0,3),(0xa902d,0,4),(0xa8c5a,0,5),(0xa8cca,0,6),(0xa9215,0,7),(0xa8b0c,0,8),(0xa8e52,0,9),(0xa90f2,0,10),(0xa926a,0,11),(0xa9543,0,12),(0x54a5e,1,1),(0xa8f58,1,2),(0xa8f50,1,3),(0xa908c,1,4),(0xa9447,1,5),(0xa9241,1,6),(0xa8d12,1,7),(0xa9471,1,8),(0xa91ad,1,9),(0xa903b,1,10),(0xa8d29,1,11),(0xa8a68,1,12),(0x702c0be,1,24),(0x8a72b47e,1,35),(0x2bd9dec,1,39),(0x8e59c7c,1,53),(0x54790,2,2),(0xa8f95,2,3),(0xa90d2,2,4),(0xa9001,2,5),(0xa8cfb,2,6),(0xa9048,2,7),(0xa912f,2,8),(0xa9335,2,9),(0xa8f4b,2,10),(0xa8d59,2,11),(0xa9160,2,12),(0x54826,3,3),(0xa9111,3,4),(0xa915f,3,5),(0xa8fa3,3,6),(0xa8de4,3,7),(0xa90a8,3,8),(0xa8e24,3,9),(0xa91b7,3,10),(0xa9083,3,11),(0xa8ede,3,12),(0x3022784f,3,13),(0x1f13415b,3,16),(0xe1929acd,3,34),(0xa62f95c2,3,48),(0xd772fb9,3,54),(0x40767cd9,3,56),(0x5490f,4,4),(0xa90d7,4,5),(0xa8f3f,4,6),(0xa8dfa,4,7),(0xa8ffd,4,8),(0xa8ea1,4,9),(0xa8fd1,4,10),(0xa906d,4,11),(0xa8eb4,4,12),(0x10368585,4,48),(0x54904,5,5),(0xa92da,5,6),(0xa8e79,5,7),(0xa930a,5,8),(0xa9120,5,9),(0xa8e66,5,10),(0xa8e1f,5,11),(0xa8cad,5,12),(0x548e7,6,6),(0xa8f1b,6,7),(0xa93f0,6,8),(0xa930a,6,9),(0xa91b6,6,10),(0xa8c52,6,11),(0xa8d29,6,12),(0x54909,7,7),(0xa8e23,7,8),(0xa8f2f,7,9),(0xa9191,7,10),(0xa91f9,7,11),(0xa926e,7,12),(0x549d9,8,8),(0xa8f56,8,9),(0xa8e6a,8,10),(0xa9043,8,11),(0xa8ad7,8,12),(0x54607,9,9),(0xa9046,9,10),(0xa93e6,9,11),(0xa8d2b,9,12),(0x547ac,10,10),(0xa8ff0,10,11),(0xa9191,10,12),(0x54679,11,11),(0xa941d,11,12),(0xfd98177f,11,35),(0x54a8d,12,12),(0x1b2a97fa,12,35),(0x7bdf60,13,39),(0x13fb3e98,13,47),(0x1647129,13,50),(0x6b856ca,13,53),(0x1e5e6a3,13,57),(0x9d2d0cc,16,43),(0x12a1fba3,16,47),(0x5cae617,16,50),(0x2f84e53,16,51),(0x19a81d6,16,53),(0xd531681,16,57),(0xda19108,16,59),(0x1f185ef8,20,48),(0xfb7cd46,22,48),(0x4e0543,25,39),(0x1fa0515f,25,48),(0xfa2723f,29,43),(0x3c66ebcf,29,48),(0x13fe7eb7,29,53),(0x2837f3a7,34,43),(0x34ec9683,34,56),(0x589f717,35,43),(0x2d846c9e,35,45),(0x2042b715,35,48),(0x63e02bed,35,51),(0x321a3aa1,35,52),(0xb88fe0c7,35,53),(0x1517b767,35,55),(0xe640e9,35,58),(0x77516daa,35,59),(0x2649794b,36,46),(0xd09a17b,36,54),(0x16b70a4,39,45),(0x1ce081d,39,46),(0x1b6d004,39,49),(0x2d344ab,39,53),(0x32755e9,39,56),(0x7bf1c954,43,45),(0x1133cac,43,52),(0x6d8f8b2,43,54),(0xbac2d14,43,56),(0x1cffe251,45,47),(0x1c2d642b,45,53),(0x19a5e8b9,45,58),(0xf5dd4e3,46,48),(0x6ddf5b0,46,50),(0x1ba341f8,46,53),(0x475a5404,46,58),(0x3dc5b6ce,46,59),(0x24ab0486,47,48),(0x3714d45a,47,56),(0x6ef33809,48,49),(0x20ae99b3,48,50),(0x442d8974,48,54),(0x1d0bfb12,48,56),(0x538e366,50,54),(0x12ef0498,52,53),(0x1593336a,53,54),(0x22c71ad,56,57),(0x1a7bdeca,56,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x152ecc,![5,16,26,23,16,-16,7,5,-18,-10,-40,14,5]),(0xce1c5,![1,-12,-7,22,11,3,13,-25,-3,-40,25,21,-6]),(0x2c3569,![31,10,-17,10,19,4,-3,-5,-40,9,13,-30,4]),(0x1263813,![2,-4,-4,-2,-3,0,1,3,0,2,3,0,-1]),(0x4406d,![21,-18,18,-2,-2,-29,-18,7,-29,-10,1,18,40]),(0x212822,![17,-3,-13,13,15,0,-27,15,0,40,-27,-33,8]),(0x120dd8,![5,14,20,21,32,0,-17,-10,-4,1,-40,-3,-7]),(0x31ed7,![40,-37,-1,2,1,-22,-26,22,-29,-4,-4,12,33]),(0x9178e,![6,-9,19,-2,-2,15,8,-9,-16,-40,6,37,-25])]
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
theorem conclusion : AffineWireTree.Solves t14116 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14116

namespace W113Vega13.C00.N14117
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14117
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14117.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,63511,0x1001010121110,[.raw 2 0x1f77757 8 0x136020104013702]⟩,⟨2,0x22d75,0x1001010110002,[.raw 2 0x1f775ff 6 0x13102013902]⟩,⟨2,85075,0x120101011001,[.raw 2 0x37ddd7d 10 0x137020304013b020904]⟩,⟨2,0x26bb4,0x1001010121100,[.raw 2 0x1f7775f 8 0x136020137020104]⟩,⟨2,0x18d2e,0x1001010111200,[.raw 2 0x1f7757f 6 0x13602013a02]⟩,⟨2,1147,0x1001010100112,[.raw 2 0x1f777d7 8 0x133020137020304]⟩,⟨2,0x324d2,0x120101010001,[.raw 2 0x37dddfd 10 0x13702013b0209020306]⟩,⟨2,40416,0x110101000112,[.raw 2 0x35ddfd7 8 0x13a020131020304]⟩,⟨2,59701,0x110101001112,[.raw 2 0x35ddf57 6 0x13902013102]⟩,⟨2,52676,0x110101000211,[.raw 2 0x35ddff5 6 0x13a02013602]⟩,⟨2,2248,0x121101010001,[.raw 2 0x375ddfd 10 0x137020904013b020304]⟩,⟨2,75316,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,10845,0x1020010100110,[.raw 2 0x1ff77d7 10 0x13b0201370209020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14117.length) := [(13110,0,0),(25613,0,1),(25601,0,2),(25733,0,3),(24472,0,4),(25564,0,5),(25199,0,6),(26276,0,7),(24825,0,8),(25998,0,9),(24984,0,10),(26832,0,11),(25794,0,12),(13141,1,1),(26428,1,2),(25444,1,3),(25939,1,4),(24466,1,5),(25263,1,6),(24689,1,7),(25156,1,8),(0xb3183,1,9),(24753,1,10),(25833,1,11),(26321,1,12),(0xfc011,1,58),(13352,2,2),(25400,2,3),(26313,2,4),(24232,2,5),(25193,2,6),(24417,2,7),(25100,2,8),(24853,2,9),(24575,2,10),(25599,2,11),(26529,2,12),(12684,3,3),(25665,3,4),(25330,3,5),(25397,3,6),(25393,3,7),(25372,3,8),(25361,3,9),(25424,3,10),(25376,3,11),(25327,3,12),(0x52272,3,15),(0x99abf,3,26),(0x198bda,3,33),(0x2af74f,3,35),(0x21b907,3,45),(0x30f53a,3,46),(0x26cd21,3,49),(0xcb845,3,50),(0x1117d0,3,53),(0x6ab4e,3,54),(12703,4,4),(25078,4,5),(25527,4,6),(25016,4,7),(25735,4,8),(25236,4,9),(25176,4,10),(25408,4,11),(26236,4,12),(13206,5,5),(25803,5,6),(26163,5,7),(25741,5,8),(25690,5,9),(26312,5,10),(25090,5,11),(24261,5,12),(0x71f59,5,48),(12640,6,6),(25558,6,7),(25614,6,8),(25689,6,9),(25599,6,10),(24875,6,11),(25314,6,12),(13150,7,7),(25291,7,8),(25808,7,9),(25902,7,10),(25732,7,11),(24492,7,12),(78953,7,39),(0x2115a9,7,47),(12930,8,8),(25367,8,9),(25887,8,10),(24611,8,11),(25093,8,12),(95033,8,48),(12753,9,9),(25742,9,10),(25786,9,11),(24834,9,12),(75535,9,59),(13090,10,10),(24688,10,11),(24660,10,12),(13207,11,11),(25844,11,12),(0xafe66,11,43),(0x63093,11,58),(13164,12,12),(50035,13,43),(0x4e759,15,48),(0x2e393,18,59),(0x27bc2,19,48),(0x40a76,23,48),(0x49b08,24,34),(0x3e48c,24,36),(6947,24,39),(0x3e4b9,25,48),(20488,25,52),(3257,26,48),(18569,28,34),(95596,28,46),(1881,29,39),(0x3a6eb,29,47),(0x6bd14,29,48),(1205,29,53),(0x31858,29,55),(257,31,48),(0x2139c,32,36),(0x3227a,32,53),(0x984f9,33,48),(0x22d82,33,53),(0x157400,34,47),(0x111f5a,34,48),(0x9e6ec,35,35),(0x20df8b,35,49),(0x1c76a3,35,52),(19916,35,59),(4204,39,39),(2072,39,46),(69068,39,49),(5151,39,53),(7472,39,59),(6461,41,48),(0x31779,43,45),(0x857f0,43,49),(0x5c555,43,52),(75785,43,54),(76480,43,59),(15942,44,46),(0x6521b,45,51),(0x72359,45,52),(0x94cc2,45,53),(0x37677,45,57),(0x8ed9e,46,47),(32694,46,55),(0xf5a43,46,58),(0x5be65,47,56),(0x2bfc9,47,59),(0xea0e6,48,49),(0x22c98,51,59),(0x68311,52,53),(0x157ac5,53,54),(0x25724,53,59),(0x13500c,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(370,![5,32,40,0,19,-37,-9,-28,-12,-14,-29,14,36]),(683,![40,0,-7,0,-13,0,-8,19,-21,11,-11,33,-2]),(1187,![3,-5,-3,0,-1,-17,40,-14,3,-31,18,31,-21])]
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
theorem conclusion : AffineWireTree.Solves t14117 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14117

namespace W113Vega13.C00.N14118
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14118
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14118.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x108def197c722868665622,0x1001010100112,[.raw 2 0x1f777d7 8 0x133020137020304]⟩,⟨2,0x2687010f47c3230261cd06,0x1001010101112,[.raw 2 0x1f77757 8 0x133020304013702]⟩,⟨2,0x2bff4f302ac300edd0c024,0x1001020110000,[.raw 2 0x1f7f5ff 22 0x13902012a01290128012701261421461f141a01af11]⟩,⟨2,0xe8016e86b193363365a4e,0x1001020111000,[.raw 2 0x1f7f57f 30 0x13902030419382837193519332832412d012a02290421241f1a1b01cd17]⟩,⟨2,0x15817b5d733119f7bd446,0x1001010120000,[.raw 2 0x1f777ff 20 0x13902012a01290128012701265a21141a01af0f]⟩,⟨2,0x20492bb62372e00ce5b672,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0xa1785f67309d93b82632c,0x110101021001,[.raw 2 0x35ddf7d 17 0x137020304013901360134012c0401020b]⟩,⟨2,0x6b14a41e5ba5127c09908,0x2100101110000,[.raw 2 0x37dd5ff 10 0x1300224040134020304]⟩,⟨2,0x151d07fe9fc1a7bf9b2fb6,0x2100101111000,[.raw 2 0x37dd57f 10 0x1300224020306013402]⟩,⟨2,0x1c7c36fccb8947a3d41c8,0x110101021011,[.raw 2 0x35ddf75 17 0x1370203020106013901360134012c0209]⟩,⟨2,0x159b42793a5b7b89b51588,0x110101020011,[.raw 2 0x35ddff5 8 0x137020104013602]⟩,⟨2,0x5a05634db1314c0e7eff2,0x110101021101,[.raw 2 0x35ddf5d 12 0x13702030202060139020104]⟩,⟨2,0xf50d380f1cd3535bf876c,0x110121000111,[.raw 2 0x35ddfd5 30 0x19382837193519332832412d012a02290421241f1a1b01cd170139020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14118.length) := [(0x1135752b208e4b6a993f54,1,17),(0x1484d25dd18dc897e2312b6,1,52),(0xf81de9d36db389c71e4344,3,16),(0x2493cae5c62f43f5c0122c,3,26),(0xa6be3711719d327ae8b70,3,40),(0x43911c21af6bb19099a164,13,48),(0x279fd063843ce615ead316,14,43),(0x1a5882f14fcec119faa192,14,45),(0x12a326ebf05d7c11c2338e,15,48),(0x44bac0cf95d9ad7a67dc8,16,46),(0x47ddecb0676e5ee692e572,16,52),(0x7f8c3e328462919294a14c,17,35),(0x1b43da819cbe8af3a28eee,17,50),(0xdb79e38d7d7769b42acfe,17,51),(0x2e59058e2e2f55b08099da,17,53),(0x8c49e05a034240b95c83c,19,57),(0x2251eeff41bdfd79974a54,22,22),(0x144bff50fee6fd7b4e9184,23,36),(0x7dc1599caa4a1ac4da120,23,47),(0xb076016f6c879dde74e02,23,57),(0x48fb14fc6563aa4fe140c0,24,35),(0x3b811782ce3f75d625ee90,24,50),(0x86896c8c0299b79d28c086,24,57),(0x8cf3e74d557bf26aadc8,25,53),(0x6e9dedd777dd22cc73ff4e,26,48),(0x2c94ce0dbb0d4aa7edeb38,26,50),(0xedad851985238297dd48a,26,53),(0xc311d227da815b6877eb8,27,48),(0xa9ea7750da0c9cddd4950,27,53),(0x373133642a568f8b75b9bc,28,36),(0x41ef9920ab404d95174c2,28,39),(0x27b28bd6476941b93b5262,28,47),(0xcb3c7d944d0330fc745b2,28,53),(0x5dc0afd678ee7b7e17da1c,28,57),(0x18240baab9c3cb60d65f38,29,29),(0x44d2d687206abb2cba8208,29,36),(0x2ad3a03aa3761b4a0acbe,29,39),(0x1db9b6d125dc5cb61007c4,29,43),(0x2fb86e23f007d72aff532,29,46),(0x14ed10faa52c59231bdb30,29,48),(0xa584cdc5e7852e3777e1c,29,50),(0x65babb48c3893655d55262,29,55),(0x423551dcc9874e8239d06,29,57),(0x36d09ee0aa38d7e8307742,30,47),(0x29ac3957225415fa73d38,31,39),(0x162ecece68fcedb5ba7e18,31,43),(0x10e9701911933151a6df24,31,46),(0x471b3ddff9859d201a84c2,31,53),(0x9e0ee53b2517c18bf99a0,32,34),(0x4babf2e57c1b28daf0953c,32,36),(0x74adb68135438b6be8b38,32,43),(0x410967ebb5d1225095ccba,32,47),(0x134ea4888908ce1e95f0d0,32,53),(0x35b860e263d1dc39a07414,33,48),(0x180c5e4e91003d9cc0d050,33,53),(0x14a6313cc1e43bb7c4a06,34,38),(0x82cc3422aa60a85d8fe6,35,38),(0x114465d31603dd8c197b4,35,39),(0x15126b6b7840c1e94b35c5c,35,52),(0x13fd9bb4f1e2e950f7b7e4,36,39),(0x677d5fc5b71da2157dbc,39,39),(0x1f5eb51fc7291db86f522,39,43),(0x12cf935c9dd1a5930132bb,39,44),(0x25a49e0ba8375ceb7488d,39,47),(0x1ae6f1b2eda7c466f5a03,39,55),(0x6d5d1f1737638b88e741e,40,47),(0x47e9a67a4c6375195fc9a,41,48),(0x9f56454ef76890836fd3,42,43),(0x6558a93db914737a85fb,42,48),(0xc00905145a8ecee21248f,42,57),(0x3d1f38a0589d29e8de0bbf,43,55),(0x16061c24155b5de0ab274,43,56),(0xfd3fec574de2afcbd89a5,44,53),(0x61210c2f71c82237693ab,45,53),(0x4b65ccfe88da82bd7b7a7b,46,46),(0x389c0f078afd8dc8786c8d,47,50),(0x3761cbdae8e7146ffbdd83,47,57),(0x9a06ffc73ede171e2c870,50,50),(0x2081cd0987da4c4c97e1cc,51,52)]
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
theorem conclusion : AffineWireTree.Solves t14118 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14118

namespace W113Vega13.C00.N14120
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14120
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14120.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x20b2c,0x1001010121100,[.raw 2 0x1f7775f 23 0x136020a3905381e370f320a2d052b021f021e061d2313]⟩,⟨2,0x3f28a,0x110101020001,[.raw 2 0x35ddffd 15 0x13702013901360132012d0209020b]⟩,⟨2,57846,0x110101010002,[.raw 2 0x35dddff 8 0x137020133020304]⟩,⟨2,17983,0x110101011002,[.raw 2 0x35ddd7f 8 0x137020304013302]⟩,⟨2,486,0x1001010100112,[.raw 2 0x1f777d7 8 0x133020137020304]⟩,⟨2,0x2321f,0x1001010101112,[.raw 2 0x1f77757 8 0x133020304013702]⟩,⟨2,55903,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x1f023,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,3065,0x1001010121010,[.raw 2 0x1f77777 8 0x139020137020204]⟩,⟨2,0x311d6,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14120.length) := [(11496,0,0),(19958,0,1),(19250,0,2),(21258,0,3),(21662,0,4),(18273,0,5),(20287,0,6),(20401,0,7),(18971,0,8),(20442,0,9),(20412,0,10),(19586,0,11),(20980,0,12),(10687,1,1),(19610,1,2),(20286,1,3),(18482,1,4),(20857,1,5),(21209,1,6),(20263,1,7),(20679,1,8),(20470,1,9),(21988,1,10),(20858,1,11),(18720,1,12),(10418,2,2),(19614,2,3),(18524,2,4),(22578,2,5),(20379,2,6),(20595,2,7),(20531,2,8),(19987,2,9),(21052,2,10),(20656,2,11),(19164,2,12),(0xda78c,2,35),(0x2c6d74,3,3),(20368,3,4),(19524,3,5),(20369,3,6),(20511,3,7),(19892,3,8),(20482,3,9),(20780,3,10),(20024,3,11),(20476,3,12),(0x7aa142,3,35),(0x80d9f9,3,36),(0x20fdf,3,43),(0x8a0eb,3,46),(0x1915d9,3,53),(11111,4,4),(20488,4,5),(18425,4,6),(20201,4,7),(21120,4,8),(20696,4,9),(19874,4,10),(18744,4,11),(20620,4,12),(10203,5,5),(20614,5,6),(19931,5,7),(20121,5,8),(19665,5,9),(18503,5,10),(21141,5,11),(21074,5,12),(10774,6,6),(20446,6,7),(19814,6,8),(20133,6,9),(21721,6,10),(21091,6,11),(19053,6,12),(10220,7,7),(19842,7,8),(20248,7,9),(20215,7,10),(20325,7,11),(20641,7,12),(10626,8,8),(20334,8,9),(19193,8,10),(20303,8,11),(20775,8,12),(10227,9,9),(20138,9,10),(20090,9,11),(20633,9,12),(0x248dc,9,53),(10145,10,10),(21144,10,11),(20650,10,12),(10502,11,11),(19246,11,12),(10182,12,12),(0x6206b,13,56),(0x658e6,17,35),(8747,17,39),(0x21f1a,17,56),(96596,17,57),(18065,19,56),(0x5341c,20,43),(0x3bf96,20,48),(0x33141,20,53),(17692,22,48),(5049,22,56),(48009,23,46),(58957,24,35),(57012,24,53),(0x1090ed,24,57),(69636,25,48),(0x4766b,25,54),(0x4558e,25,56),(51429,26,56),(49934,28,56),(0x65a39,29,36),(0x4fac6,29,48),(0x27f27,29,55),(31183,30,56),(0x20832,31,32),(7125,31,39),(0x357fa,31,48),(0x2b2ef,31,50),(0xf1440,31,52),(0xb8063,31,57),(0x9a71e,32,36),(91816,32,53),(0x19a26,32,56),(72785,33,56),(0x33a55,33,57),(0x8a479,34,43),(0xb454b,35,52),(0x6452d,35,54),(0xf8e04,35,56),(20582,36,39),(10375,36,46),(0x41ea7,36,48),(253,39,39),(18003,39,44),(7404,39,47),(58531,39,55),(330,40,43),(0xcd59a,43,43),(51972,43,49),(0x1b4d16,43,55),(0x1c9066,43,57),(0xf9f4b,44,57),(50140,45,45),(0xd2271,45,50),(0x776d5,45,52),(0x1155ef,45,54),(0x94d7d,46,47),(0x2abee,46,56),(0x45958,47,53),(0x152b55,47,57),(0x3a811,48,50),(94448,48,51),(0x17dd9c,52,53),(0xa2c15,52,57),(0x174802,55,55),(0x2bcd9,55,57),(0x6166f,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(45594,![1,-3,-3,0,-2,4,-1,1,2,1,3,-1,-3]),(434,![11,-26,-32,-1,-23,40,-14,8,17,7,35,-13,-29]),(4179,![2,-4,3,0,-1,2,0,2,-4,-1,0,0,1]),(1007,![20,-39,31,2,-12,17,3,17,-40,-14,-3,0,13]),(280,![35,-26,-31,16,40,-24,-29,5,2,12,-9,-30,27]),(1132,![40,25,-17,22,-19,-34,31,6,-28,3,35,8,-12])]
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
theorem conclusion : AffineWireTree.Solves t14120 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14120

namespace W113Vega13.C00.N14121
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14121
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14121.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2af33a94b4696d86b300b88,0x110101010002,[.raw 2 0x35dddff 8 0x137020133020304]⟩,⟨2,0x312a763e833b0bdb7ec18e8,0x1001010110002,[.raw 2 0x1f775ff 10 0x1310201390203020106]⟩,⟨2,0x37bb88f227bf009f4e9c5c0,0x1001010111200,[.raw 2 0x1f7757f 8 0x136020139020104]⟩,⟨2,0xa70b2e11996cbc716baf0,0x1001010101112,[.raw 2 0x1f77757 8 0x133020304013702]⟩,⟨2,0x586eab351d9f44d8250ba8,0x1001010121100,[.raw 2 0x1f7775f 8 0x136020137020104]⟩,⟨2,0xc5b0649e98b350f894d0b8,0x110101020001,[.raw 2 0x35ddffd 8 0x137020136020104]⟩,⟨2,0x80939b8d57f37d7fec5d58,0x110101020011,[.raw 2 0x35ddff5 8 0x137020104013602]⟩,⟨2,0xac442eb2d955d43556c2b8,0x110101000211,[.raw 2 0x35ddff5 8 0x139020104013602]⟩,⟨2,0x104a874fc12a502e80ad8c4,0x110101001112,[.raw 2 0x35ddf57 10 0x1390203020106013102]⟩,⟨2,0x44547ece7c80ff927efcf0,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x159ef1fc8f2cb30343e3640,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14121.length) := [(0xc1ff90799feda8d92dc9a28,3,13),(0x932c5bfb907356841473690,3,16),(0xda6596fd219703fdc8a2538,3,33),(0x29cbe3ef627785b58c890e8,7,39),(0x282aa686c926560d411bbc0,13,43),(0x209dba6d74fea4887ef5654,13,47),(0x1549fd8a407d45cfd051f24,13,50),(0x9168bbca4d6a2b0df2848ec,13,56),(0xdb64db5e8364d095500dac,13,57),(0x68aa9b0bdd7f9ba0abef5c,15,56),(0x1e2d694d2826af380937eec,16,43),(0x34fedbff9106836b66ea410,16,57),(0x3edf5027538588aa2369e0,17,45),(0x2023d783d2bccb55916eb00,18,45),(0xcfcde456221b25e4210d98,20,30),(0x75cfa11c2bd556585ae6ac,20,46),(0x2d762113d6f7d7d9fb73bdc,20,49),(0x183f0a283315f325d400ec8,22,30),(0x17a2bf9c6a4eb57dfe78f90,22,53),(0x38c7870a413c0587dc10338,23,46),(0x289ade7dc30514c49cd4d70,24,29),(0x1b757d9e529c12e4e0c08c,24,38),(0x122c312bf1eda096ce62e8,24,39),(0x1d29b9aa5c773ba85c7df82,24,46),(0x52ab08c3851c52c85c53150,24,48),(0x14b9d6a4e99862795c38370,25,29),(0x5977d4826e8d1caef805dd8,25,35),(0x867fbacc3b89a4ab769ce0,25,48),(0x867fbacc3b89a4ab769ce0,25,52),(0x1f6b8cebe717d9d01384fc,26,45),(0x688359bc2de792b11fd5a64,26,48),(0xa647a26205b35f6bc4a5df8,26,54),(0x12683ea643a034f1c024048,26,56),(0x57c8386b690b90d2396426,27,46),(0x76e2f851edb0b61d735350,28,34),(0x25f962fd6ff7e5d75e0840,28,48),(0x117e186fce061d3ee4493dc,28,49),(0x17314bb3463fccc82c5df0,29,30),(0x97ec77ff9744410aae3fa8,29,32),(0x3495e91254c176a81eb8dd0,29,36),(0x3a7e0a606170d4272f0260,29,39),(0x5369704150808ad8ba8750c,29,48),(0x339519002cc759195691034,29,55),(0x11e3f31899246a32436eb88,30,32),(0x1c308498f987ddf92bf0f44,30,47),(0x1d9469b6f7774f69f7dd1d4,30,48),(0x95986990218fccd4ac3abc,30,57),(0x6edb6157154a34c573ad744,31,45),(0x1d634c2591e183dd44ba4f4,31,52),(0x5b07d35868ad3ca48758e0,32,34),(0x329a509f5c114c7661d4e88,32,48),(0x2ec48b3369a74ddc7341400,32,56),(0x6723b0953c9e20032f37480,33,46),(0x100fb1ae515ef164bfe7398,33,50),(0x154235cfc4c7e75768d38c,34,40),(0xf4995f50cbe004122b40c,35,40),(0x2483dfc863f1d0a1207944,35,41),(0xb96b5a2afaa7ce13ed04,38,39),(0x23d20836bff182ddd244a,39,39),(0x883cb7d7ca494b5ec91474,39,46),(0x1e254555989b2e0fa18a2a,39,48),(0x51136487f12fef77d7257a,39,49),(0x5933d518ccf04fe67cb366,39,53),(0x298ede07ca5aa23ff88d3e,39,55),(0xb27978ba94b2d6a5293bdc,40,49),(0x1aeceb076a2b7460327bc,40,55),(0x280dd2aec4839c87b4f708,41,43),(0x50a22c8b16f0b3c5601a50,41,48),(0x5f032c524c30bf80d40132a,43,43),(0xaad3c82965f4500eb7baf96,43,45),(0x23ec4d4b426bf9c5d7d2c42,43,53),(0x18eefdd4e78b3a41a447618,45,47),(0x3b205c2a7510a20466c98aa,45,50),(0x8cede565560ce4e9a8b439e,45,56),(0x511703e2c6308517fb102ce,45,57),(0x29b1ef67b8f94a4f877e7fb,46,50),(0x7e4d0a1f0552451472ccdc7,46,57),(0x25c0bcbff96258a377e03a8,50,50),(0x74b63bcba1e0341846ccdde,50,56),(0x16431611dad8b7613a67ee4,53,57),(0x8d1296019862a775002324a,54,56)]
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
theorem conclusion : AffineWireTree.Solves t14121 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14121

namespace W113Vega13.C00.N14126
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14126
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14126.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x857dde8f991f73ed7e,0x1001010201110,[.raw 2 0x1f77f57 21 0x13a025a365a31012a012901280a212e200a1a7311]⟩,⟨2,0x10e8970db065e86d370,0x110101010021,[.raw 2 0x35dddfd 8 0x136020404013a02]⟩,⟨2,0x281420f8046e68f9e36,0x1001010110002,[.raw 2 0x1f775ff 10 0x1310201360203020206]⟩,⟨2,0x46b50750952289b2c2,0x112101010001,[.raw 2 0x35dddfd 10 0x1380136013106013a02]⟩,⟨2,0x70311b744243091dd2,0x1002010101110,[.raw 2 0x1ff7757 10 0x13a0201380136013106]⟩,⟨2,0x184783d316f9ed2d2e4,0x110101210001,[.raw 2 0x35dddfd 21 0x5a365a31012a012901280a212e200a1a7311013a02]⟩,⟨2,0x6e6c86ca3ea4fa3ec6,0x2001010110001,[.raw 2 0x3f775fd 12 0x13102013a0136012e020208]⟩,⟨2,0x29640ecc06fbf75e2d8,0x110201000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0xa6f1518ea4e4912d08,0x1001010111120,[.raw 2 0x1f7755f 8 0x13a020404013602]⟩,⟨2,0xacb0acfefa314c6f8c,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0x2349bf52449d623562,0x112101001110,[.raw 2 0x35ddf57 10 0x13a0138013606013102]⟩,⟨2,0x951c846fcaae2ee518,0x1001010110102,[.raw 2 0x1f775df 10 0x1310202040136020304]⟩,⟨2,0x127c900c0ff393d0fe,0x1001210110100,[.raw 2 0x1f775df 27 0x5350a3405310f2c052b041d02190a180214020f1e150136020304]⟩,⟨2,0x1425b38b467750dee0,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x463fa12b23317f8798,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13402012c020304]⟩,⟨2,0x192829c79f93bc4db58,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xf52e38b3750b8d546,0x1000110101120,[.raw 2 0x1fd775f 8 0x13a022404013702]⟩,⟨2,0x28361b636232ed0be,0x111001010021,[.raw 2 0x357ddfd 8 0x13702013a022404]⟩,⟨2,0x1caf728c197f58d438,0x111201010001,[.raw 2 0x357ddfd 12 0x1380136013106013a022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14126.length) := [(0x126324b77954f9d9364,3,22),(0x937bbaeb8913db52e08,7,22),(0x105b3478dc66c179de8,7,28),(0x6a8114aec65724e1dc,7,39),(0x126c1d13df2fbfbdf88,7,40),(0x4c1fdbfc89c6fd4cd0a,13,54),(0x57fb7044bc6458ec64,14,15),(0x3e4e311ce752c583b4c,14,45),(0x302390c8d835a53043e,14,46),(0x134cd44c8f4ecbf10a2,15,52),(0x4d03919b6dcc0b8076,15,54),(0x3890fa4ba4e5c6ae5a,16,45),(0x17bb4727376fac66384,16,52),(0x1354a83310449cc20c2,17,46),(0x30e5a0bd2f4cca5c0f2,17,49),(0x1b2cce8ad2beedb0002,17,55),(0x72dfd0465611b610a04,18,45),(0x588bddf967331e3083a,18,46),(0x74132e0f32442fe58c,18,49),(0x49415b8f304412a95f0,18,55),(0x3b913acbe59d16b5240,22,45),(0x303b1225c4edcd08ff2,22,46),(0x730507bcba40b469e4c,22,49),(0xa7ab5c3b86da67f6,22,57),(0x2749c8a138926e61850,24,24),(0x23d13dabc8a2d0f2c0,24,38),(0x4c3f60bf2b780a83d2,24,39),(0x1e0fb422330e7e7954,24,40),(0xa289111b13eb96be1a2,24,48),(0xc6da55ffd28dbf14e8,25,48),(0x3775c0d3c3e7544890e,25,52),(0x4e52e853e4d9c05062,25,55),(0x1a34b2457bfd686ba76,26,46),(0x8ff6bf0ffc0eefeaeca,26,48),(0x2fef658eabcfd84b5c,27,54),(0xd3fc703c970d8684,27,55),(0x4f7231291a83a8967aa,28,49),(0x19f8ce21d707837c10,29,29),(0x121cfa0029854fdee28,29,48),(0x69f4dda4126ad6a867c,29,54),(0xb11867f79299c572e0,30,43),(0x21d841a6c36e677b72,30,52),(0x5f4c79d23cf0120104,30,54),(0x6833c4ffea69ec5df6,30,56),(0x5a28fd97db81ec4774,31,45),(0x265a1096f41c8a6b3a6,31,46),(0x3393be226e94ca537b2,31,52),(0x951e440872e35e5a78,31,54),(0x204da7dfe10ad6565c4,32,32),(0x20bbde45fcef7921d84,32,35),(0x4c0161d9d017e6fbc,32,39),(0x195e2f6c5c44f8279a,32,40),(0x267d7198e37a8a93472,32,48),(0x113dde79b4059ca955e,32,53),(0x17824a9f841cbecf9f8,33,33),(0x126d82499242f871b2e,33,46),(0xb1c01353ce209fdad6,33,53),(0x5d34180206b50c437,38,38),(0x107c1c87fb9c6a6ea,38,39),(0x45b702fc6a2c6804ab,38,49),(0x1f670eb68f999da289d,38,54),(0x889a27167b4556dc2e,39,58),(0x9b4a439bdf3bac94c,40,45),(0xb0a4a216ec1d3f33a7,41,48),(0x7298d6f79c4e1022c2,41,54),(0x2ff1ab2678a4d0dfa3,42,45),(0x38f58b12e806fecd5a,42,49),(0x94c0e8d531cb5c790,42,55),(0x6348fb1a547c00ec111,46,47),(0xc22c186b274f3ec50e,46,53),(0x10e4990a27d4d776de7,48,55),(0x1a32c6694d12203e7,48,57)]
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
theorem conclusion : AffineWireTree.Solves t14126 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14126

namespace W113Vega13.C00.N14127
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14127
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14127.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x13346f34f67c88,0x1001010110002,[.raw 2 0x1f775ff 10 0x1310201360203020206]⟩,⟨2,0x19838854a2424c,0x110101010002,[.raw 2 0x35dddff 8 0x13a020133020304]⟩,⟨2,0x1e4910c23a5d10,0x110201000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0xf0646e766f59c,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0x6620e7e2cd48c,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x72bcf7786639c,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x2bfd2d280dfec,0x211001010011,[.raw 2 0x3d7ddf5 8 0x137020135020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14127.length) := [(0xb6011387626ea0,3,13),(0x5c715954856fa8,3,15),(0x549be0347575d8,3,26),(0x3265453483b768,3,32),(0x3cf5ec16bbbd60,3,33),(0x27ad938328848,3,50),(0xd957e7e2095f0,7,22),(0xcb0db5f2beb00,7,28),(0x9dfc5e3fc10ec,7,39),(0x48ba4112d56de8,7,52),(0x8dcba48becca0,13,48),(0x1605cda0209dcc,13,52),(0x51ea5cb405e1bc,13,54),(0x29cb61b2f4d888,14,45),(0x59ceac4a273c0,14,46),(0x183fb7a1404088,15,48),(0x1b38073f67ea8c,15,54),(0xba58638dd2dd0,16,35),(0xcdd3917c87bcc,16,52),(0x128e23bac09b48,17,46),(0x13177a4c72b3e8,18,35),(0x2d351c49112c14,18,45),(0x1d7a1d32cac5d8,18,46),(0x110c7122cf3edc,18,55),(0xf6266ab0810,19,35),(0x271a18a741554,21,46),(0x2abb4b69eb7338,22,35),(0x1ae51be74895d8,22,45),(0x235d079c03d1c,22,46),(0x910edd30d1ae4,23,55),(0x46409a74e8534,24,38),(0xadf043e8689c,24,39),(0x106690d2fd71c,24,40),(0x2ce0ea2c6a96b2,24,48),(0xe4a3bb545fdb4,24,55),(0x35dd9f58f53678,24,58),(0x10b8525ab916d8,25,35),(0x155f82048ebb4c,25,48),(0x4983d1a290e5c,25,52),(0x1d017cd8291044,25,54),(0x1a04fd3b34fc18,26,35),(0xa852ca6f8b7b0,26,45),(0x526f2cb762e63e,26,48),(0x3230b598e3e3d2,29,48),(0x39dc887497a758,29,54),(0x2174aa0cbd5a0,30,32),(0x12aa19e6c203f0,30,35),(0x91bb5a34953b8,30,48),(0x690b15dbfa0cc,30,54),(0xe6e3796477d14,30,58),(0x2870d8a4ff698,31,45),(0x384c0f7cdc388,32,32),(0x13c61bf8a46030,32,48),(0x88f63fda9c7cc,32,53),(0x5abb61aa933600,32,54),(0x1af7dfe4a58904,34,44),(0x1ee725a46712c,35,40),(0x28c001d59e330,35,42),(0x3e5eeaf217b2,38,39),(0x1c9e82efe1b1d,38,48),(0x2516b0f5bd830,38,49),(0xc236db2f60c,39,39),(0xfad813000faa,39,43),(0x664416e74c75e,39,49),(0x108e3eb57e8de8,43,46),(0x10173e42ad795e,43,49),(0x14683161b3a13c,44,57),(0x19a64fa1c8421c,45,53),(0x38e0c3cc28c522,46,51),(0xbe8720154bd86,46,52),(0x1a695527da570a,46,53),(0x16b9ddd0cb3eea,46,54),(0x963c8a33de432,48,50),(0x313641c1f6ce39,48,55),(0x41f722fe02f4e,48,57),(0x8358622fccbe84,49,49),(0x22f79399ea3ac,49,53),(0xa9754d1f2b1e8,50,53),(0x360614c3639b88,51,55),(0xe8e27c06f5566,51,57),(0x1887a39193d08a,52,53),(0x2a2deb28219ec,53,55),(0x1f6a4f2270b250,54,55),(0x22e30dbf62bf10,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t14127 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14127

namespace W113Vega13.C00.N14128
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14128.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x2133d983651db090332,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0x13f59a325c8004d24626,0x1001210110100,[.raw 2 0x1f775df 27 0x539053523340a312d2c0129021d20180414040d55150136020304]⟩,⟨2,0x4f043237b233bd73fd6,0x1001010210001,[.raw 2 0x1f77dfd 25 0x1310205390a36052c01270a230a2204210420041a0a031915]⟩,⟨2,0x99887d26863a98c3072,0x1001010110002,[.raw 2 0x1f775ff 10 0x1310201360203020206]⟩,⟨2,0x7c8e7f7b79af1064e8a,0x110101001012,[.raw 2 0x35ddf77 10 0x1360203040131020204]⟩,⟨2,0x119c04ff8dc35c0e4c6e,0x110201000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0xcc195e335e0010d52ce,0x110101001112,[.raw 2 0x35ddf57 10 0x1360203020206013102]⟩,⟨2,0xab036059959d4b6a64e,0x11201010001,[.raw 2 0x3d7ddfd 14 0x139013801310601350203020106]⟩,⟨2,0x33f871cd2a3d0f1842,0x2011001000011,[.raw 2 0x3d7dff5 16 0x1390134013002030801350204020306]⟩,⟨2,0xd38877415164fa38458,0x211001010011,[.raw 2 0x3d7ddf5 8 0x137020135020304]⟩,⟨2,0x6b0ec39135433a52112,0x2011001010011,[.raw 2 0x3d7ddf5 25 0xf390a370a340a300a2e052b0220061a021814130135020304]⟩,⟨2,0xdf7459fc261955aade,0x1001102110000,[.raw 2 0x1f5f5ff 29 0x323905322830052f0126021d041912180215041302114117012d020304]⟩,⟨2,0x9006763c3de0705d818,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x39f38b4ed1b3fde4ff4,0x1100210111100,[.raw 2 0x17f755f 12 0x13502040203060139020904]⟩,⟨2,0x1efef8bbea83020c57a,0x100101110200,[.raw 2 0x37dd5ff 8 0x12c020134020304]⟩,⟨2,0x5f430f8fda383d8da86,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13402012c020304]⟩,⟨2,0x5417c9570ac652b46ae,0x1011010001211,[.raw 2 0x1d77f75 8 0x134020304012c02]⟩,⟨2,0x2aa6baf27406f734a12,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14128.length) := [(0x153549f04dc90e2d3038c,3,15),(0x35070b60431f0e1f8ac,3,33),(0x6e62c608868de94f95a,3,41),(0x948a89651a31d633b96,7,39),(0x7684c79d3153f1cc598,9,13),(0x2d530f5f953f2cb4eb7e,13,48),(0x295d02a73d01d993772a,13,52),(0x2191f8c314dc6a84cf54,13,53),(0x7edb164427411226f0,14,52),(0x28a3cd44327d3730775c,15,35),(0x47dcef3c2ad5d6573718,15,53),(0x3649a2d7a68d2533dd78,15,57),(0x47ccd09f65b69ed9b6f8,16,35),(0x29668bdea88d5fc722cc,16,45),(0x8b5a28cff7b2a1646f2,16,52),(0x9d222f3c5b93a480d0e,16,57),(0x66cda75100d0fe92cf0,17,46),(0xed2651e0aab88b07208,18,46),(0x26bb27e54a44f4510db6,18,55),(0xa6733609dcfcbd50d20,20,57),(0xe8facf7ee9449e47b54,21,57),(0x190e12028e1083bbe1a,22,49),(0x15f1a1ef43ba91b43db8,22,57),(0xc27a0edb55472c556be,23,57),(0x38b128828c426e153e8,24,24),(0x38fff71372b60cf0d4,24,38),(0x54e708bf0c43e14b33a,24,39),(0x40d218720682b673cac,24,40),(0x3e3bbfe10ff56968115c,24,48),(0x122d6979144d28a5b418,24,49),(0x572d0b744891a806c76,24,52),(0x2c27fa7e57c27d2ff33c,24,53),(0x12bbe6a342688370180,24,56),(0xed71e8a0886ed9e91ec,25,35),(0x1a6386c480f0b80ca9a2,25,48),(0x19697b96c722f17f1532,25,52),(0x89b325d02607d52424e,25,55),(0x15caabd7f2f5908f6588,26,35),(0x1f3f21cf1551a58e3144,26,48),(0x197bbf8af2bf369cb680,26,52),(0x6b3fc11dbcf9f2e795e,29,48),(0x222aa62396bd5932e2cc,30,48),(0x163a01723f04463ed58a,30,57),(0x71af8814d6ac87ed030,31,55),(0x377e645afab3c22d010,32,32),(0x2a1fc737caff70b1b308,32,35),(0xd4161a9063c98f7d4f4,32,46),(0x15ed21573d68af4edd1c,32,50),(0x94938b973419d13f0e2,32,57),(0x14bf34a982719c758e00,33,46),(0xe6163d9694f37561066,33,57),(0x4eafe633f4e90359c6e,35,41),(0x452146b0883eafda1a0,38,49),(0x2d6218a055f501df194,38,53),(0x1b813dc4936f4d29669,38,57),(0xa7ad2374272c9ecb,39,39),(0x16bde55ea6f016724af,39,45),(0x173aae4d0e865102c6e,39,48),(0xcb3984e76f35b57d02,39,55),(0x5a4dcd38ffff8aab41d,40,45),(0x174d0655e97a0693b32,40,49),(0x45e12532dbb2395d7a0,40,55),(0x1f83fa1bc1fb48bd961,40,57),(0x628a4a3296e042a8b47,41,48),(0x70369c89e7bb1f02596,41,57),(0x609bc09b4d32b0ffc39,42,45),(0x231060a907713cf3e9cb,43,49),(0x32930435e30740f3898f,45,53),(0x6f1217aea0b266b99ff,46,47),(0x2771da4045d0a8a079cd,46,53),(0x24448d531bdcf7c2676a,48,50),(0x9d5432e7b4b900b74745,49,49),(0x7d0954efe767244778fc,50,53),(0x1f181b5b922021c5a2d4,52,53)]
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
theorem conclusion : AffineWireTree.Solves t14128 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14128

namespace W113Vega13.C00.N14129
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14129
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14129.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x48f68a8456206ee34e4,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x52b81963d33d7c03c40,0x1011010001211,[.raw 2 0x1d77f75 8 0x134020304012c02]⟩,⟨2,0x1b5faddd0205fdefdfc,0x1001010110102,[.raw 2 0x1f775df 10 0x1310202040136020304]⟩,⟨2,0x854b11fef1162f612a2,0x1001210110100,[.raw 2 0x1f775df 22 0x19387d347d2c042901260a1d641801fa0f0136020304]⟩,⟨2,0x185c0feae0a339ac4b4,0x1000210110100,[.raw 2 0x1ff75df 25 0xa380534052e052d052c0220021d06180a1101360209020306]⟩,⟨2,0xb2c86625c2aeee3aae,0x1000210111100,[.raw 2 0x1ff755f 21 0x2338052e052d01260c2102201218280f0136020904]⟩,⟨2,0x2256073161113891dd8,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x202b24021314cc2dd92,0x110101000012,[.raw 2 0x35ddff7 10 0x1360201310203020206]⟩,⟨2,0x821f3233fa834e25d9a,0x110201000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0x256b61f50992131c1ba,0x2011010000111,[.raw 2 0x3d77fd5 29 0x1340219380536053214301e2e142c021f041e021d061806123c033719]⟩,⟨2,0x647b93267d741807f0,0x111001020011,[.raw 2 0x357dff5 19 0x137022338052e052d01260c2102201218280f]⟩,⟨2,0x18e56bf07291e2394ea,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x809525c0a12ca2f106,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x146772b07e1a9704a1e,0x1001010200011,[.raw 2 0x1f77ff5 24 0x138020904012a012901280127012614214620141a01af11]⟩,⟨2,0x1d45649aa68f10343b2,0x1001010201011,[.raw 2 0x1f77f75 24 0x138020902030619387d347d2c0429012664200a1d01fa0f]⟩,⟨2,0x136427ea268c3951bba,0x100101110200,[.raw 2 0x37dd5ff 8 0x12c020134020304]⟩,⟨2,0x583434152ee3fb39d8,0x1200110100100,[.raw 2 0x1fd77df 8 0x135020137020304]⟩,⟨2,0x26c98e1cf4c3bd0c2c2,0x211001010011,[.raw 2 0x3d7ddf5 8 0x137020135020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14129.length) := [(0xabf7e144f524461642,3,39),(0x136990b22378e9f3828,3,40),(0xa9006c78f367ed5906,3,41),(0x7bd02b411738f22b7a,6,39),(0x377755278fb709654c0,7,22),(0x32f974e95066381df78,13,22),(0x156b7d2b743ffd2c8abe,13,48),(0x4169f2fff3940be7dc,13,52),(0x1840d337725f8061854,14,14),(0xa77962f828690b71110,14,45),(0x568768399b9f230acca,14,53),(0x301bb6c3855acd7f684,15,52),(0x362b12ec7a28e9f3056,15,56),(0x1a1bb1923d218183a14,16,32),(0x2d744d9f37cc6ac0696,17,48),(0x4a91f42f57ece653fe,17,53),(0x4fedfba6878222acc9a,17,56),(0x358805651a6ec173060,18,46),(0x1d5a34b9e6c9312ea62,18,55),(0x88fb7ce7028f2666e0e,19,48),(0x55f9e26f1be16b23b4,20,32),(0x18396587d08bf54d568,20,35),(0x2a770f9913f497add9c,22,30),(0x65c55330631a549f170,22,45),(0xd6af158f6116193b0e,22,55),(0x2abece9fe3f9dd5f2c2,22,56),(0x2807da8538f84a98eda,24,38),(0x2f1f4cd6a49a47e4cde,24,39),(0xdfcb3d24ba7cbde682,24,40),(0x8506efdac3a1fa50c0,24,42),(0x183086eff3cbb89ad8b4,24,48),(0x1a942e694191f81b7d0,24,53),(0x2e5a16079353141a810,25,29),(0x3582301230e11f7e81c,25,48),(0x67109be292c0b70cde,25,55),(0x4757dc446a9affe6356,26,52),(0x17b5c221a18b36885f36,26,56),(0x15422c4c02cb5f41b98,27,43),(0x1e150ba88ef9681c1ec,28,29),(0x27d7ffee2b05262b590,28,30),(0x1c8c9bd452d8e36cd4a,28,55),(0x5576559344969606d30,29,29),(0x1e8b009202b5ffac988,30,32),(0x226fd311845abdde2d04,30,54),(0x239019228602eae03b4,31,32),(0xebf7cfeb54ca529a504,31,46),(0x101edae0b61cf9e4b6bc,31,52),(0xaf95f769ad79422eddc,32,32),(0x530f5dcc4c646a8fc8,32,39),(0x962caeef23517d48eec,32,46),(0x2b9c1d19b9a800ea87a,33,46),(0x16a603c1ea2247f7a276,33,48),(0x6e3561b603cbea20f74,33,53),(0xc0e157346b7f0ba8826,33,56),(0x25f0bc7061e2df37dd6,38,45),(0x1da60b0ca1ca051e801,38,49),(0x3c13fac219ec477a594,38,56),(0x146ca5e2bbcbad8807,39,44),(0x3420a359c826e183465,39,45),(0x2daa3771e3fde8f3831,39,48),(0x1ae7b6a941c5d1cb40e,39,55),(0x3de815a08b9c7915bd,40,43),(0x1dad2dcdc0c5bf6d40,40,45),(0x9f5fffb8ac1498ad64,40,49),(0x12a4d6e1627788ff92,40,52),(0x20492d462aa4cd48e3a,40,55),(0x68477426c199b71529,40,56),(0x1866f5dea5d9c04d0f6,41,52),(0xffc1ca57d22e1fb889,41,56),(0x28f1c07de1da59ca76,42,45),(0x5800dc69d0a28dc52c,42,55),(0x287c8207157235228a4,42,56),(0x44f93b480d795c9ad4f,46,53)]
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
theorem conclusion : AffineWireTree.Solves t14129 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14129

namespace W113Vega13.C00.N14130
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14130
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14130.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x153f6ed593e228,0x1001210110100,[.raw 2 0x1f775df 27 0x5350a3405310f2c052b041d02190a180214020f1e150136020304]⟩,⟨2,0x2e69574cc684a6,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0x3c652b68d9314c,0x1000210111100,[.raw 2 0x1ff755f 10 0x1370204040136020904]⟩,⟨2,0x28a01597009667,0x1001010110002,[.raw 2 0x1f775ff 10 0x1310201360203020206]⟩,⟨2,0x2b9c00d0bacff,0x1001010111002,[.raw 2 0x1f7757f 10 0x1310203040136020204]⟩,⟨2,0x2bbfa69b89c565,0x110101001012,[.raw 2 0x35ddf77 10 0x1360203040131020204]⟩,⟨2,0x10fb50f40743fa,0x110101001112,[.raw 2 0x35ddf57 10 0x1360203020206013102]⟩,⟨2,0x1743701f460331,0x110201000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0x28f22b1015a4e,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x13e7d0bd84aa7e,0x2000110101100,[.raw 2 0x3fd775f 23 0x13702053605340a30052e0221021d021a0216020d0f13]⟩,⟨2,0x22f53ac4aa0d18,0x2111001010011,[.raw 2 0x357ddf5 23 0x53605340a30052e0221021d021a0216020d0f13013702]⟩,⟨2,0x4512aa85dca50,0x100101110200,[.raw 2 0x37dd5ff 8 0x12c020134020304]⟩,⟨2,0x1b8dd1fc12072e,0x1011010001211,[.raw 2 0x1d77f75 8 0x134020304012c02]⟩,⟨2,0x14888746eac512,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14130.length) := [(0x41af51ef6c4378,1,32),(0x19dd52559fac70e,3,13),(0x1abbb9c89740dfe,3,15),(0x14cad4517916cc8,3,26),(0x11e67f738624c4,3,33),(0x9584095ace7ca,3,38),(0x687ef0cfa07524,7,22),(0x32e1ea9fd4d840,7,28),(0x67f0d7b4ab1a6e,7,43),(0x92826e68dba88,9,39),(0x1393015ceda4d02,13,48),(0x81baa30d134588,13,49),(0x5cd6c76d7ab40e,13,52),(0x30e6847243dd94,13,54),(0xcd5ee4c46d5f3a,13,55),(0xa8596a02d31ba2,14,45),(0x25feda55df54cc,15,35),(0x20d7a8f7b621bc,15,46),(0x2c1984f6de1ca8,15,48),(0xda3e41a3839ac,15,49),(0x484705da234de8,15,52),(0x3b7dcd5305f10c,15,55),(0x39c57c32defaf0,16,45),(0xa700e47b160fa,20,49),(0x4b348e3d4c3268,22,45),(0xae8c7d863660a,24,39),(0x2956dfa806d3c,24,40),(0x2981fa33e9c4dc,24,43),(0xbe073c39362910,24,48),(0x55f986d0ce04b8,24,49),(0xc24c9fa06af8e8,24,54),(0x14aa0a3418d26a8,24,55),(0x2ad7088bdf1188,25,35),(0x59bb8edf653b0e,25,48),(0x9c2974c1355600,25,52),(0x299f8b4809e2f4,25,54),(0x25186d7f239c70,25,55),(0x288815b473de06,26,35),(0x990962c34cff36,26,48),(0xb403b6e4c15b4e,26,52),(0x314735a4c5487c,26,55),(0x3fbab4c00bd2f8,29,29),(0x54f7161aecda5c,29,43),(0x2d31148471babe,29,48),(0xf3011752734c0,30,43),(0x40eeff5c4f4094,30,48),(0x5a668046767c3a,30,54),(0x209bc69b2007c4,30,55),(0x1527b201873198,32,34),(0x4a5a627f56945c,32,35),(0x1af2f1069bbd6a,32,48),(0x405a495e62c4eb,32,54),(0x664d260b08ef8c,33,34),(0xa116adc5fa681c,33,35),(0x96e455931ef636,33,46),(0x158925dd725b7c,33,48),(0x276a708940782a,33,50),(0xd3f27e59a643db,33,54),(0x207905c7eb5a3,35,38),(0x4275bd00fac3f8,35,41),(0x208f62dda6172,38,43),(0x254f22f06478,38,49),(0x918f9baad341b,39,45),(0xae7325a7ce16a9,44,48),(0x18db93f2de6d84,44,52),(0x1bf56965022d37,45,48),(0x8249dd8993ae67,45,54),(0xe91e72cd65f20a,45,55),(0x2c5cb1c040f470,46,49),(0xe652b7391c5dc,46,53),(0xbe4ae7cbc84ea9,48,50),(0x1a1823b33b7271,49,49),(0x446583587518fb,50,52),(0x4811e5e66e940e,50,53),(0x2e5a9a384a8f20,50,54),(0x2754fbd97a78ca,50,55),(0x959791b4efa925,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t14130 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14130

namespace W113Vega13.C00.N14134
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14134
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14134.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xfaf677695e67a130a6256,0x1001020111001,[.raw 2 0x1f7f57d 12 0x1310203040138012c012b06]⟩,⟨2,0x279922c9b6ee10df4c5a30,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020138020604]⟩,⟨2,0x633fdf9df4a7eefdc66fc,0x1201100111000,[.raw 2 0x1f5f57f 10 0x1380130012f06012d02]⟩,⟨2,0x12e9a600df1bc56a4485e,0x1001001110021,[.raw 2 0x1f7d5fd 12 0x13501330130022408013802]⟩,⟨2,0xa2cb28430b2e195d55f30,0x1001201110001,[.raw 2 0x1f7d5fd 10 0x12f012c012b06013802]⟩,⟨2,0x307c5fc969c37fd41ab06,0x1001010100121,[.raw 2 0x1f777dd 12 0x13302013801350130022408]⟩,⟨2,0x1b936ddb5d0b10c2848342,0x2011010000111,[.raw 2 0x3d77fd5 10 0x1340201300224020306]⟩,⟨2,0xe7057b48616d85d2b2584,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13402012c020304]⟩,⟨2,0xbf211ac07084488d8637c,0x110101021110,[.raw 2 0x35ddf57 25 0xa3819370a350532052e0a2c01270a210a20020e2815013102]⟩,⟨2,0x4894d3f0ab1c29aac8c16,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x4a54400982539dbf1b56,0x110121000110,[.raw 2 0x35ddfd7 12 0x138012c012b060131020304]⟩,⟨2,0xe2420556e944fcbbc76c,0x110210001110,[.raw 2 0x35f7f57 10 0x13802012f012c012b06]⟩,⟨2,0x7cb0102e5ff43c830b19c,0x110101011020,[.raw 2 0x35ddd7f 12 0x13801350130022408013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14134.length) := [(0xbb743fed26b3f4bf64c576,0,46),(0x591e813b2ad6fbeb7c44e,2,46),(0xb7bcf62cd6689d291a7c8,3,46),(0x3f728b693ca7ce1f654334,14,36),(0x26c805a7b6065302a3c28c,14,47),(0x52733ca4c9fb839326862,14,54),(0x15811f3a15ceac3f5c5ae8,16,56),(0x35b66aff8452ae7bbe15d4,17,36),(0x17e7b2a45f6e1bdde1e2a,17,48),(0x3bf1714ce83d25d99db10,18,18),(0x29987aeee517c8bcddb8e8,18,48),(0x58165dca5cb4280e665f66,18,55),(0x283d094c41d311e83aa54c,18,56),(0x1c56ce504616a81ab592d4,19,48),(0xa9fe99866ea48a2a178230,20,35),(0x212f5a053707d58aeec5c,20,53),(0x3ad2dd67f0e37c926e290,22,36),(0x144beb63886e080f935226,22,46),(0xe1cdb2b33a4931f248036,22,52),(0x456e93916dfbc1fe0cdb9c,22,55),(0x53ea74db4aad430581186,22,56),(0x1fba96980be1b526669ef6,23,47),(0x33f2e28c7bbe4370ab4cac,24,34),(0x246b3d44d99ed3ba61b97c,24,36),(0x1c5a1db01ab3561874e84,24,46),(0x266e49c66284105790dcfe,24,47),(0xda248ba06b15defc68df8,24,49),(0x10c8963b6e6edda80c3c90,24,50),(0x3803ae2d30bcdd2eee178,25,29),(0xf903864caca0ed135253a,25,48),(0x1bb55abdbf297e9ef66cee,26,46),(0x5a4db3f4cc687b7f713c18,26,48),(0x147d45a41b0ac8afa55a78,26,54),(0x2a45e7b62670cc0ca15ed2,26,55),(0xc62fafc2c708b48831914,27,36),(0x83a3f217784f90213348,27,39),(0x459b4a389b79a79be8ec14,27,43),(0x1ad89bdcf8d789fde5ff88,27,47),(0x21249f49c63b3b471b391c,28,36),(0xbba843ff34d9ff98f5fe,28,39),(0x7bf15fea18046964d7ea,28,43),(0x26353a9e69a6b740e2cef8,28,55),(0x3b9b9ae6e63c79492ccfc,29,29),(0x1efb4d0b199bc2e71ba3c4,29,34),(0x11050226f7c0aab27f705c,29,47),(0x12a759dda2cc687c0603c,29,53),(0x122d14512525505fda3ac4,30,34),(0x1e77f78c06bdca85f6454,31,39),(0x1ab0e7f94daa2e2e22b2f2,31,46),(0x1d5dd5bb5022297834dda0,31,56),(0x73b9fe4c36338569930f14,32,34),(0x57f9085f2a778922cc,32,35),(0x5940711a8a47770d4d302,32,46),(0x5457ca59266eb80ddf122,32,50),(0x133b5908fdc3bc0a84945e,32,54),(0x145c4a15c690ed791cebdc,33,54),(0x1fee483764f132a3a046a,34,39),(0x6b859c226d095d3ccdc688,34,53),(0x2b016d009e716b30061b8,35,38),(0x37418b8c64bb047125fe06,36,53),(0x51e4a79cedb975bf7646,39,39),(0x5d542fbe26a50bb1918fc,39,44),(0x6f2c108c78f309c9cd6f,39,47),(0x23c9e0641d715c738d91a,39,51),(0xdebeac643494f47ea26d,40,49),(0x56edf333a1eeaafb6d0a4,42,55),(0x506b5b0046029e75b063,42,56),(0x2f982a41fc8f5101f9486a,44,48),(0x27ff48a50f10127699b73d,45,52),(0x461a9d0c12aaab78da74cf,46,47),(0xe265fd26fed7989ac2265,47,55),(0x36a66dad97312613516eff,48,48),(0x70c073f5d81cd5e1528725,49,55),(0x3a575810ce54aab8227402,50,50),(0x2bb8989078aac5bee3df4b,50,52),(0x84a7c278b04071e6dde68,50,56),(0x2daf7e59189e052555ccfc,51,52),(0x92345f8aade432f539156e,51,56),(0x60f7200be17d1968efc24d,52,54)]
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
theorem conclusion : AffineWireTree.Solves t14134 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14134

namespace W113Vega13.C00.N14137
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14137
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14137.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x24dd2e3f9c25960a52307e,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13402012c020304]⟩,⟨2,0x9b5dc496d5cfeec6c5b73c,0x1001000211001,[.raw 2 0x1f7fd7d 26 0x13a02193632317d2d7d2c032902273224321e0a1d321401fa15]⟩,⟨2,0x13168ba18c740da9d16c40,0x1001000111002,[.raw 2 0x1f7f57f 21 0x13a023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x13f589adcbe4e370a11144,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0xfb4c65093d69d0cd10a94,0x111001020011,[.raw 2 0x357dff5 25 0x136020904053a0a3905370531052e0a2c0a24041e06181413]⟩,⟨2,0x398c49c25692cd2dee11cc,0x1000110121100,[.raw 2 0x1fd775f 25 0x53a0a3905370531052e0a2c0a24041e061814130136020904]⟩,⟨2,0x9a6aeae4a33b346601a6,0x1010010001211,[.raw 2 0x1df7f75 8 0x13902012c020904]⟩,⟨2,0x817769ada0725eea87da36,0x2001000111001,[.raw 2 0x3f7f57d 35 0x13a0203a93702933401963203a92e03f42d02932c062a1c27062605bc241e1b06d217]⟩,⟨2,0x698023dd78a139727597b0,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x2f2fde35e014220b3ecd0,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0x23f13a7e7fc80484702ddc,0x110001020011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0x4466f8b3c2094aa5f266a2,0x2011010000111,[.raw 2 0x3d77fd5 10 0x1340201300224020306]⟩,⟨2,0x16205aad446fc8d8b0278a,0x2010010001111,[.raw 2 0x3df7f55 32 0x1390207b6304b2e4b2c0b2a03290b2706a02401be1d01dc181e136e120adf17]⟩,⟨2,0x6e5a6b3ec34f22fe7cb40,0x2100101111000,[.raw 2 0x37dd57f 10 0x1300224020306013402]⟩,⟨2,0x8f1107e6da4833570316c8,0x1001010020011,[.raw 2 0x1f77ff5 22 0x13702012a012901280127012614214620141a01af11]⟩,⟨2,0x6004a5b4e2d265809b21c,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xae700fcbc50d254ebfbc2,0x100101111200,[.raw 2 0x37dd57f 8 0x12c020304013402]⟩,⟨2,0x146dbcdabf714ab8fd33e,0x101101110200,[.raw 2 0x375d5ff 8 0x12c020904013902]⟩,⟨2,0x184a2536dd83dd9cca08c,0x2010110000111,[.raw 2 0x3dd7fd5 10 0x1340224040130020304]⟩,⟨2,0x9b4bf4ae9707409303b54,0x2110101011000,[.raw 2 0x35ddd7f 6 0x12e02013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14137.length) := [(0x16521610c872fb80163dfc,14,14),(0x10860f38a055ad2dacd6a0,14,16),(0xb0273e30e7a9164218d834,14,55),(0x3e7ed3ed249ab3c1f781b0,14,57),(0x80419d225cd5e2c3f83fb8,15,57),(0x10860f38a055ad2dacd6a0,16,22),(0x1608144b80723c3ce6738,16,26),(0x11e6907d585cd0f17b3dd8,16,33),(0xcc20d8494581857b31b78,16,39),(0xf3c87f54eda84718f1a7d0,17,48),(0xe176b854b3a16fa230cbc8,17,50),(0xd4a469380eb0fbcdc6914,18,24),(0x118cb3a4baeb818fb2e320,18,44),(0xa795974b0fdaf19844624c,18,48),(0x1d722d78168da1d1e2a396,18,50),(0x9d9d1ec6da2819fd24f38a,18,55),(0x294f260d90d630f2301890,21,54),(0x24f52786c1fe02d044ca68,21,57),(0x25bfb37c6356528bbdc7a0,22,32),(0x1067d3330d33e58851bce84,22,54),(0x1cd81c3e68329498852a34,22,57),(0x14a241f1ab074714c525a4,24,24),(0x43ea2a2ca6482880a6ec28,24,31),(0x148b44649b9061b04aaa4,24,39),(0xb590fadc7a0f0316b30c8,24,42),(0xcc20d8494581857b31b78,25,39),(0x47b64bb522468de37882e0,25,52),(0x2775a9b6b9d7548e4ad2198,26,36),(0x77550351f26a71d213480,26,46),(0x2cff9686d565c1332891b58,26,55),(0x1beedbcf5be2d0bcf0009a,27,42),(0xd9b05e79d45a6c532f78b6,27,44),(0x9caa2a31196284ee5001e,27,55),(0x20ceeacc7bd3c5ce327e740,28,36),(0x3f7d5649d200f1c48f709c,28,44),(0x383cce8258a4ae02f7880c,29,29),(0x2b6f1b4cc0b983d470eea8,29,30),(0x33759d5257263c2107c7c,29,42),(0x20a167caec6195367bc1fe,30,39),(0xcd950feb968b6f60886922,30,52),(0x36fd01eedb8b62e32005a,31,39),(0x272b9bcd97be00851d1a9e6,31,46),(0xf0ae1946ad56d38755c7c,31,48),(0x18825dfee0fcd49b027318,31,50),(0x79c5dc9023327c987e8026,31,52),(0x130730fb2a9889e5e2fdb50,31,55),(0xa20f6fc8a8793f1e789510,32,32),(0x115949f608e1544d147f39c,33,48),(0xb040a25c0391e1e7339c,34,38),(0x2361612bb42dba19a879b2,38,49),(0xcc64507b4aaa4067c0294,38,51),(0x2868642f4a9544a9c674,38,57),(0xe0bac5a1bb0d3092c420a,38,58),(0x2161711088abfd175f36,39,39),(0x1affddf567aa0a299ed576,39,44),(0x13ec94589a9506538dbd5c,39,48),(0x241a75ad2532dc6f2a56c0,39,49),(0x1f2e0b4813fcc93126aa9c,39,55),(0xac6b18faae9055fef3228,40,48),(0x6a58a611ba75c49a3193e,40,52),(0x169b1c23ff8316132c771e,40,55),(0x1bc84a9ca2f05837056c8c,41,54),(0x299de3bdfb59bef28b4c54,41,55),(0xc896a30608f9b0d1ab170,41,58),(0x12769dfd5a79c846a6389c,42,46),(0xbbe87c7e0c19c6c9be9f1,42,52),(0x3c9637cfa13a25a779bda,42,53),(0x1bbccc567a2af7720fceae,42,55),(0x776e6f571f1b75143b9e1,42,57),(0x32ed590534581d82f0422c,42,58)]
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
theorem conclusion : AffineWireTree.Solves t14137 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14137

namespace W113Vega13.C00.N14138
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14138
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14138.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x98eb60ea6bf6e05fe60b14,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x13102013a020304]⟩,⟨2,0x1f474c83ee8bb048aa12a8,0x2010010001111,[.raw 2 0x3df7f55 32 0x1390207b6304b2e4b2c0b2a03290b2706a02401be1d01dc181e136e120adf17]⟩,⟨2,0x2f324b033865e437e6dcfa,0x1001020111001,[.raw 2 0x1f7f57d 8 0x131020304013a02]⟩,⟨2,0x273950e7a1bb055b5b1be2,0x1001200111001,[.raw 2 0x1f7f57d 6 0x12f02013a02]⟩,⟨2,0x216880545417b0477f1d1a,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x2d92441bcad27cd3879e9a,0x1010010001211,[.raw 2 0x1df7f75 8 0x13902012c020904]⟩,⟨2,0x1800c1eddf4c9764e310b2,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13402012c020304]⟩,⟨2,0x2be011d9858331eea43ac4,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x45d5befe43ffdb799b2b7c,0x2011010000111,[.raw 2 0x3d77fd5 10 0x1340201300224020306]⟩,⟨2,0x1252dd9969ae85b39790d2,0x110121000110,[.raw 2 0x35ddfd7 8 0x13a020131020304]⟩,⟨2,0x2e4687ffadf5a0e04be5da,0x110001020011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0x1716c3be55f00f06be9bea,0x2110101011000,[.raw 2 0x35ddd7f 6 0x12e02013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14138.length) := [(0x3b74946cc6608df1269fe2,15,55),(0x353b5ede374f715bc252f8,17,44),(0x4f85e2c7ae7d3e005047f6,17,48),(0x9fcf122973d4c4705d0,18,39),(0xe6ad61d7225d9ac899edea,18,46),(0x5d533581e3b3c98edad570,18,48),(0x188b5d9b60e9e8d15c12130,18,55),(0x3804ee9c5b2b734c38fc58,19,48),(0x6813b8c236dfbf5117d874,20,34),(0x17657c0627c880a76bf9998,20,35),(0x3141055290d6e9a89d7092,20,53),(0x20c1ff23e8b2096f6393c2,21,54),(0x6ac417201fbe0dbda88aea,22,54),(0xcef498878cd21e1f54e694,22,55),(0x47f2a0456ac41d0212bf24,22,57),(0x231224acb2986392f0e0,24,24),(0x4e81a425a9cecffa33e3c,24,26),(0x252a5407781a7ce18fb10,24,44),(0xd01efaaf4318da5bfa60b0,24,47),(0x6e96c7bd6acc2e5e024d08,24,57),(0x2c8d70e8a98f5ffee7ba8,25,52),(0x364b8d76b3b3c08129ce9c,26,34),(0x8be8a12ca8776a1f386e68,26,36),(0xe06cc4fecc456743d3766,26,46),(0x13609975573b3655430d1b8,26,48),(0x1495b6694280355afe2b8b6,26,55),(0x8fbe00dda87dac3e47080,27,27),(0x4a27b5a5c0e59e807af7c8,27,36),(0x965c81b1517787907dcefc,28,36),(0x1aa9ee04cd6ab01c3698c,29,31),(0x28e1b910dfe3ee7965fba,29,42),(0xdb7612f8b1cf6d80eb86c,29,45),(0x591a6fbf27f33b7beacba2,29,49),(0x132194c167e14b0686479e,29,51),(0x2baf044c03aded1722b6b4,29,54),(0x28a3f6aa56937fed01e068,29,56),(0x137814b2f9b847286a63de,31,39),(0x871ae6af384483227fe74,31,42),(0x1471cb42a62c025edd8ca38,31,46),(0x29f37155ad36c1d76a00d4,31,47),(0x967d053f456e1906934eac,31,52),(0xea3856217e3a637f631718,32,35),(0x1b0a3a9192ff1525afa29a,32,53),(0x1b3f4c5fd417d63f494d66,32,54),(0x10918c53ec3ee3d09b98efc,33,34),(0x5bb5b15c8a9defd2e8aab2,33,47),(0x959224237a042df10091c,33,49),(0x13058e1777adbdec944e62,33,56),(0x1a7dd656c71adb7066ceaa,34,38),(0x2943accb3d1d783c021a9a,34,39),(0x14d216ca0db514371046c4,34,41),(0x14ea866420f7a2c92d6e28,35,38),(0x1d7f9bd8e565c205ed0ac,35,39),(0x7caf2af837c5c2242453b4,36,53),(0xc5684eda7ea7c08b9ec77,38,49),(0xa4b21c6fb95b5896bdc77,38,56),(0x1fe241828c0973c5e8708,39,39),(0x22ad04fa7b5c582b93b758,39,44),(0x840d91d205900fdbeb02a,39,47),(0x655f49f02d931b351fa44,39,51),(0x12479bb1f69f0d2fcf6650,39,56),(0x4a75e4c5b1ac9731e98c7,40,55),(0xa117dc6253012e3787693,41,53),(0x10b2a493f2268525fb6c1,42,53),(0x2faca27a69462482f55ea2,42,55),(0x11678121b31f7c8dfe64e87,44,50),(0x4cc1318c9c062a0a573f67,45,52),(0x116a64a637a7239f955972d,46,51),(0xcbed12bb835413a378a7b,46,53),(0x438b2d6d159fa8695418ea,47,50),(0x6d3ab69604e1cb004a8b7e,48,50),(0xc623aa83661a1ccfd42397,49,52),(0x2beb0008ee1c86d163ebf6,50,50),(0x1a83820204589d843afcaf,50,56),(0x145904bdab27a02c7fc239b,52,54),(0x16a23d99dd8dd6a036e9f31,54,54),(0xc4881aabccbb6f7f0be697,55,56),(0x2742532dbc8ddebe72872a,56,58),(0xffaa7375271ef3c7c901b4,57,57)]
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
theorem conclusion : AffineWireTree.Solves t14138 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14138

namespace W113Vega13.C00.N14140
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14140
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14140.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x39ccf20f113fe0a2875c4,0x1012010000111,[.raw 2 0x1df7fd5 8 0x134020139020304]⟩,⟨2,0x5209f62770be13b5508e0,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x1baa5494b621f1bd32b8c,0x1012010001111,[.raw 2 0x1df7f55 8 0x134020304013902]⟩,⟨2,0x418aba4024a783c390180,0x1001020111000,[.raw 2 0x1f7f57f 21 0x13a023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x742c8e86f0fd5a19225d4,0x1001010121000,[.raw 2 0x1f7777f 20 0x13a0205365534552c03290a244021021d01aa0f]⟩,⟨2,0x11a83d336abcf4a97342,0x1001120110000,[.raw 2 0x1f5f5ff 14 0x13a01390134022408012d020304]⟩,⟨2,0x41cad91ad46379bd8a286,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13402012c020304]⟩,⟨2,0x1f585ada8f87e96b20710,0x100101111200,[.raw 2 0x37dd57f 8 0x12c020304013402]⟩,⟨2,0x1b4f3f752b906cb20df8,0x102101111000,[.raw 2 0x37dd57f 8 0x139020304013402]⟩,⟨2,0x999eb86b8406fa09decc,0x102101110000,[.raw 2 0x37dd5ff 8 0x139020134020304]⟩,⟨2,0x6386082fed11c9f6d24d4,0x101101210000,[.raw 2 0x375ddff 12 0x13902013402240223020308]⟩,⟨2,0x2ab4a4ff8551c42b91b0a,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x2098452e227dbc8c8a358,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c2d012a012946240a210a1f0e1b0a187811013a02]⟩,⟨2,0x5fd3fa6d065633fa37c28,0x110101020011,[.raw 2 0x35ddff5 17 0x1e3601293c240a210c1d550b013a020204]⟩,⟨2,0xfe0bc331c683e38f43dc,0x110101021011,[.raw 2 0x35ddf75 37 0x413a0182361e353c32462f232e01280c21401f0e1e261d0c120c1001ff1b013a0134012c06]⟩,⟨2,0x1720a0f506401d9ca7094,0x2001010100111,[.raw 2 0x3f777d5 6 0x13302012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14140.length) := [(0x10fdd7f5c9e4b4599d4afc,3,16),(0xb1af4dab24419e355332,3,40),(0x61e746703ff19caf8bfc4,14,51),(0x2593e3dec3fc9a71b1ba0,14,54),(0xb4acff9ced13fdb4f042c,14,55),(0x16e0735ad59d99fbc580,16,31),(0x34f4f517917122499c302,16,50),(0x7ad2d62f65c3610f3b6a4,16,54),(0x1e5268d5e6b9f03f9683c,17,36),(0x1bcc0ecafe32e527d974e4,17,48),(0xf5cc26390fda05ece2ed4,18,36),(0x1aa55e9dceac1bc80eeb4,18,48),(0xb64b85a341baf3183aeac,18,54),(0x16bda974f27d4a36aa750c,18,55),(0x35afd4ea8480483ad6f16,18,56),(0x8dbdabd3c1eba7ccd013c,18,58),(0xf87b14642d93f3056c830,20,34),(0x783fe7487a6f13b015a3c,22,22),(0x23aca1480d108b060e570,22,36),(0x497d520825cad8e7c4442,22,43),(0x125a7cfc8547b607b7fcd0,22,54),(0x440a445deb729d8e0b70,22,56),(0x2d055a2016385f32622e6,23,47),(0x20dff4c11652a98f7b3e2,23,58),(0x95a4efa2c3f5b8ab4d90,25,47),(0xd39c0a66550b4acb925c,25,55),(0xf1e604d96c0a794e8e5cc,25,58),(0x9cc75a0d6ae5de3498600,26,36),(0x1ef64cf40c28d0b381722,26,58),(0x526bda79a91af6cd4974,27,39),(0x506ef6d27464585828282,27,43),(0x408af0d147afb1b2990b54,28,36),(0x2d0f7a2b3cae5aa57ad92,28,56),(0x1aad963316d68343789994,29,35),(0x37521502bd1bb7617926,29,39),(0x1ef8c59d6e8fc05e0f90,29,42),(0x670bbe50b71cf7b8dcec8,29,43),(0x1b5b62e734a1c411b1fdfc,29,54),(0xd81f0489a7b824d1ff646,29,56),(0xae1eb60d251e5581a15fe,29,57),(0x8065d3b437690f1c94022,30,47),(0xde6f2e49f9ab39185186,31,39),(0xa15891b7d3718c5ba16,31,42),(0x1d4e3155f07872d88def5e,31,46),(0x152e4a92741f2d0c1ad640,31,48),(0x553ac7fb1c3188fd7a28e,31,54),(0x4bd9c3c78b98923c788e,31,55),(0x4a42369ba23036cc2c54,32,32),(0x1c59d03fc88e78e1439b8,32,34),(0x1f85ce2ffd61bbe3b290c,32,50),(0x3cc53b8a9634fdda48cea,32,53),(0x6b8d1678b5b609c96754,33,36),(0x97d34f2f5d0bd4b03cbe0,33,54),(0x1a470067d225b5226760e,34,40),(0x6cc6cb5b437036047d918,34,53),(0x539d1dab8a8f9e6dbe7b4,36,39),(0x2f9f4994303b7a6710a,39,43),(0x19b9c5b3594e8a4e164d2,39,45),(0xdbd9308f73e1d2960fa3,39,55),(0x15e1f5a4fbacbedb37ec7,39,56),(0x2683c42dbbe13567864ea,39,57),(0x1395aeddeb49b0f1fc86b,40,58),(0x906c99b49f85340d619c,42,52),(0x15ccecd46dac7325efe1,42,53),(0x35223761b19eca664873,42,55),(0x175822beb5409d88eb360d,45,55),(0x1493ab4130d4b1ad3cc9f1,46,50),(0x88dfa47039ddb4ff78ec1,46,51),(0x14240665514c0d023aba60,48,48),(0x6c363dee12eb2803db81,48,55),(0x1783f829d9848ee491fb5c,50,50),(0x6a971a68dfaf9e2bd4101,51,55),(0x366365ada1b81b023ec8c,53,56),(0x8648f0cd5e1d66f7d3d9e,54,54),(0x11af6dcd2bbf2d5aeea5c,57,57),(0x12451bb582c5ffe741b344,58,58)]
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
theorem conclusion : AffineWireTree.Solves t14140 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14140

namespace W113Vega13.C00.N14141
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14141
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14141.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3d10c,0x1001010110002,[.raw 2 0x1f775ff 8 0x13102013a020304]⟩,⟨2,0x27731,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13402012c020304]⟩,⟨2,2356,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,91021,0x1012010001111,[.raw 2 0x1df7f55 8 0x134020304013902]⟩,⟨2,0x2210d,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,64267,0x110101000112,[.raw 2 0x35ddfd7 8 0x13a020131020304]⟩,⟨2,79795,0x102101111000,[.raw 2 0x37dd57f 8 0x139020304013402]⟩,⟨2,1032,0x101101210000,[.raw 2 0x375ddff 12 0x13902013402240223020308]⟩,⟨2,0x1b56c,0x101101211000,[.raw 2 0x375dd7f 12 0x13902030401340224022306]⟩,⟨2,87844,0x110001020011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,10463,0x1010010201111,[.raw 2 0x1df7f55 12 0x13402240223020308013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14141.length) := [(11919,0,0),(24014,0,1),(22800,0,2),(23034,0,3),(24538,0,4),(22386,0,5),(23076,0,6),(23004,0,7),(24642,0,8),(21985,0,9),(23415,0,10),(24246,0,11),(22988,0,12),(11737,1,1),(23470,1,2),(23446,1,3),(23492,1,4),(23312,1,5),(23013,1,6),(23694,1,7),(24129,1,8),(22663,1,9),(23603,1,10),(23074,1,11),(23220,1,12),(10737,2,2),(23338,2,3),(23874,2,4),(23581,2,5),(23826,2,6),(23310,2,7),(23765,2,8),(23721,2,9),(23391,2,10),(24954,2,11),(23238,2,12),(11619,3,3),(23126,3,4),(23585,3,5),(24340,3,6),(23104,3,7),(22510,3,8),(24710,3,9),(23657,3,10),(23702,3,11),(23374,3,12),(0x27a025,3,36),(0x3b0e75,3,46),(0x1af811,3,48),(39438,3,50),(11521,4,4),(23275,4,5),(23513,4,6),(23480,4,7),(23625,4,8),(23262,4,9),(24081,4,10),(22218,4,11),(22864,4,12),(11928,5,5),(24109,5,6),(23207,5,7),(22196,5,8),(24809,5,9),(23091,5,10),(24090,5,11),(24025,5,12),(11133,6,6),(24300,6,7),(23802,6,8),(22692,6,9),(22680,6,10),(23306,6,11),(24456,6,12),(11415,7,7),(22811,7,8),(24303,7,9),(23593,7,10),(24086,7,11),(23236,7,12),(12116,8,8),(22754,8,9),(24300,8,10),(22994,8,11),(22199,8,12),(11952,9,9),(22266,9,10),(23877,9,11),(25129,9,12),(11517,10,10),(23943,10,11),(23693,10,12),(10702,11,11),(23506,11,12),(11708,12,12),(0x6f655,14,55),(95748,17,36),(13976,17,55),(0x61d71,18,55),(46514,19,55),(69737,20,34),(0x55867,20,35),(0x9526d,22,55),(0xaea2f,24,34),(0x7ce43,24,36),(12940,24,39),(0x4655b,24,50),(81061,24,54),(0x34c33,24,56),(0x51fe6,24,58),(86,27,39),(21313,27,55),(0x49499,29,36),(0x54338,30,55),(7554,31,39),(0x7f4f1,31,46),(0x43817,31,48),(0x5007c,32,56),(0x5b6a03,34,35),(0x3a0667,34,36),(0x67c85,34,43),(0x5629e,34,49),(0xbc4d8,34,51),(0x268629,34,53),(0x311a1,34,56),(0x273d7b,35,46),(0x48eed,35,47),(0x74f72,35,50),(0xf7707,35,52),(0x6ab35,35,56),(0xc8769,36,47),(0x723e8,36,50),(0x5271e,36,53),(0x2b8ee4,36,57),(0x14a6f3,36,58),(1564,39,43),(45970,39,44),(31870,39,45),(27530,39,51),(22398,39,53),(5056,39,55),(51005,39,56),(15865,39,57),(12612,43,48),(15612,43,54),(37127,43,57),(0x838a7,43,58),(0x122fec,44,54),(0x512ff,45,52),(0x2fbed,45,55),(0x95307,46,50),(50229,46,54),(0x74a1f,46,56),(0x86477,46,58),(0x6b137,48,56),(0x1a1ecd,48,57),(0x99d5a,49,56),(0xe4d06,52,54),(0x48ff0,52,58),(0xcdf76,53,54),(0x9c630,53,55),(0x13129a,54,58),(0x24a516,55,56),(0x79ca3,55,57),(0x891c4,55,58),(0x348f8,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1869,![12,-13,-40,3,-12,22,-1,17,12,4,11,-9,-11]),(1672,![24,1,27,-12,-25,-1,20,-5,-18,23,24,-40,-18]),(17897,![1,-3,0,-1,-2,-3,4,2,2,0,-2,1,3]),(355,![8,-14,37,26,-13,19,-40,32,15,-30,-13,-37,25]),(241,![32,15,-2,-17,14,-30,-8,-8,37,-40,14,-7,-27])]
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
theorem conclusion : AffineWireTree.Solves t14141 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14141

namespace W113Vega13.C00.N14143
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14143
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14143.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x1c083,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x2366e,0x1001010111002,[.raw 2 0x1f7757f 12 0x13102030401380134012c06]⟩,⟨2,0x3a88a,0x1001010110002,[.raw 2 0x1f775ff 8 0x131020138020204]⟩,⟨2,29142,0x110101000112,[.raw 2 0x35ddfd7 12 0x1380134012c060131020304]⟩,⟨2,0x23d74,0x110201001011,[.raw 2 0x35fdf75 24 0x1380219367d3432317d2c0329022732240a1d641801fa13]⟩,⟨2,0x29f47,0x110001020011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,9061,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13402012c020304]⟩,⟨2,0x230d0,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14143.length) := [(10107,0,0),(19448,0,1),(19605,0,2),(20294,0,3),(20584,0,4),(19068,0,5),(18876,0,6),(18871,0,7),(18930,0,8),(18752,0,9),(19303,0,10),(19652,0,11),(20392,0,12),(10187,1,1),(19589,1,2),(18784,1,3),(18818,1,4),(19154,1,5),(19896,1,6),(19377,1,7),(19742,1,8),(21052,1,9),(19361,1,10),(19064,1,11),(19298,1,12),(0x1238e7,1,52),(9950,2,2),(20446,2,3),(20023,2,4),(19231,2,5),(18997,2,6),(19052,2,7),(19068,2,8),(18888,2,9),(19454,2,10),(19771,2,11),(20543,2,12),(9649,3,3),(18959,3,4),(18900,3,5),(19687,3,6),(20152,3,7),(19882,3,8),(20494,3,9),(18705,3,10),(20822,3,11),(19233,3,12),(0x5cebb,3,24),(0x42b7cb,3,34),(0x5275e,3,46),(0x11508b,3,50),(0x2aa1b9,3,56),(10739,4,4),(19002,4,5),(19120,4,6),(18909,4,7),(20068,4,8),(19466,4,9),(18651,4,10),(19834,4,11),(17676,4,12),(0x4c5dc2,4,48),(0x63348,4,52),(0x2ba411,4,56),(10054,5,5),(19948,5,6),(20197,5,7),(19979,5,8),(19643,5,9),(19731,5,10),(19430,5,11),(18582,5,12),(0x420d3,5,48),(9816,6,6),(19565,6,7),(19322,6,8),(19166,6,9),(20087,6,10),(19026,6,11),(20036,6,12),(9973,7,7),(19144,7,8),(18516,7,9),(20192,7,10),(19441,7,11),(20389,7,12),(0x59023,7,56),(9695,8,8),(18613,8,9),(20021,8,10),(18952,8,11),(19697,8,12),(9502,9,9),(20311,9,10),(18268,9,11),(21449,9,12),(0x2d81b,9,36),(9760,10,10),(19593,10,11),(18689,10,12),(10137,11,11),(20920,11,12),(0x5c317,11,47),(0x3c55a,11,51),(9966,12,12),(0x5328e,13,52),(0x388f5,13,56),(20503,16,56),(70475,17,48),(9632,19,48),(0x7cb82,22,49),(0x15ed26,24,35),(0xb79e9,24,47),(0x3849d,24,49),(68619,24,51),(0x56ade,24,52),(0xf18b1,24,55),(0x311c0,25,48),(41249,25,52),(76161,26,48),(0x56a32,27,48),(0x4f0d1,27,52),(0x77771,29,36),(0x74dd9,29,44),(64038,29,48),(0x1cb50,29,51),(24995,29,55),(0x1ad0e,30,48),(0x3ae7e,30,56),(0x8576e,31,52),(0x490d8,33,48),(0x4c2b0,33,52),(0x18ee00,34,35),(59701,34,39),(0x818ce,34,43),(0x49c88,34,51),(0x2e60e,34,53),(0x10fd7a,34,54),(0x1a878,34,56),(80880,35,39),(0xdbe52,35,48),(0x16d675,35,49),(0x468377,35,54),(0x25c14,35,56),(0x567cb,36,49),(37558,36,52),(0x2d8c0,36,53),(1117,39,39),(3540,39,45),(0x2601a,39,49),(12773,39,55),(13693,40,56),(38139,41,56),(0x7e65f,43,45),(0x4646c,43,49),(0xac373,44,52),(77895,45,52),(0x57edb,46,51),(0x1094d8,47,49),(0x1a9316,47,54),(0x1712ac,49,49),(30424,49,50),(0x3a61f,49,51),(0x28cae,51,54),(0x24d923,52,54),(0x42d14,53,54),(0x41689,53,56),(0x2fd1f,54,54),(0x10f775,54,55),(0xf0968,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(358,![29,-18,29,29,11,-25,-15,-4,-10,-7,-21,40,29]),(313,![17,-15,17,-29,-18,-12,14,19,20,40,-20,22,-36]),(371,![9,37,9,-6,26,-25,-9,-40,0,30,-12,-22,-3]),(2746,![2,-18,2,-3,40,6,-8,-8,11,-24,-4,2,-35])]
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
theorem conclusion : AffineWireTree.Solves t14143 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14143

namespace W113Vega13.C00.N14147
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14147
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14147.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xa2555082d7ca37fdb87bdc,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x3bea706833b5f61906db7a,0x1001010211000,[.raw 2 0x1f77d7f 36 0x13b0202e33701f0360395333232192c082a02fc2432223221141e381d281c0a1504ab1b]⟩,⟨2,0xaaba66a635db452ecfe546,0x1001010121000,[.raw 2 0x1f7777f 20 0x13b0205365534552c03290a244021021d01aa0f]⟩,⟨2,0xa63a242772c6a77ff9b34,0x1000100121100,[.raw 2 0x1fdf75f 24 0x13902693b693601280a200a1e0a1d341b141a140d019b13]⟩,⟨2,0x74dc2fcf4a13b6e9bc470,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013902]⟩,⟨2,0x16d2c1379294cc934d0134,0x110101200111,[.raw 2 0x35ddfd5 36 0x2e33701f0360395333232192c082a02fc2432223221141e381d281c0a1504ab1b013b02]⟩,⟨2,0x105fab633da20f4c025c28,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c2d012a012946240a210a1f0e1b0a187811013b02]⟩,⟨2,0x275192daef96a63c695b2c,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020139020904]⟩,⟨2,0xc99582c7048d7768a2cfc,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13402012c020304]⟩,⟨2,0x45fa720622a62dab0297c,0x2011010000111,[.raw 2 0x3d77fd5 10 0x1340201300224020306]⟩,⟨2,0x3612d1347611a268a2e5c2,0x110101020011,[.raw 2 0x35ddff5 17 0x1e3601293c240a210c1d550b0138020304]⟩,⟨2,0x3e31c147e6ed88092ce668,0x2100101111000,[.raw 2 0x37dd57f 10 0x1300224020306013402]⟩,⟨2,0x6dd60562fdec9a15ea42a0,0x1001010200111,[.raw 2 0x1f77fd5 21 0x13302233b0a371e3601273c240a20021d0a1c3c11]⟩,⟨2,0xeff4b45d7d5502c41877c,0x111011020011,[.raw 2 0x3575ff5 24 0x693b693601280a200a1e0a1d341b141a140d019b13013902]⟩,⟨2,0x51f2b0ada71e7c3171f914,0x1020110101100,[.raw 2 0x1fd775f 14 0x13b013701340224080136020904]⟩,⟨2,0x2d52dcbc55bdb603f0ce40,0x120101111000,[.raw 2 0x37dd57f 21 0x233b0a371e3601273c240a20021d0a1c3c11013402]⟩,⟨2,0x31dfc9d017e231ee645ae,0x10110021111,[.raw 2 0x3dd7f55 19 0xa36053505340a240a22041f06180a0f013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14147.length) := [(0x2734871f8266dddacbb1d54,3,16),(0x192d62fa4b76e9e4a56de3c,11,16),(0x6d19097e7bd2a9727fec84,13,58),(0x4eb769387bb9ef43be07e0,14,14),(0x595f591fdb1840fcd7ef76,14,48),(0x2d297c2f3cb72e0e8537b6,14,52),(0x2a883478f80b859eea04b88,14,54),(0x3bc7998d96c3cc2a1553e4,14,58),(0x1007b1014be75cabe5d2c4,15,34),(0x3284c07b37ce0c434de3f4,16,22),(0x56a264ea3b7494ebeae9b4,16,31),(0xa58d3b0961d3d9af55673a,16,57),(0x1b27d8c2cd70d813c57f792,16,58),(0x70da0cbf53bf4078675240,17,36),(0xafc3c1e38a44c5f2ed8b9a,17,48),(0xccb8be58555e9bb9f09e84,17,54),(0x144ac91591e28579064da0,18,18),(0xc42da8929a0b7432a947e,18,54),(0x6dcd1ecd4326518f9e3d9e,18,57),(0x15de43a1ead3ee4570cf6c,18,58),(0x11ab2b8bb634355265f0474,19,34),(0x46b73a680b7b773d2bb7e6,19,47),(0xd377949c437d586edcd62,19,57),(0x208646a54af982238e47454,20,34),(0x234aab1b168aee31cc93a,20,39),(0x59224d98dd8e20436df520,22,52),(0xe700f192c062c547173c,24,39),(0xf632e8231a9fce9138535c,24,48),(0xa0184e35fb67a8ec17d4a2,25,47),(0xc042a8f1b4fd7198543602,25,58),(0x1f50736932de1aa5c7eabc,26,34),(0x582ffafcc2e2d60c0feddc,26,47),(0x8597591aaa779b01126002,26,57),(0x1eed07d21d7728fbd14900,26,58),(0x5ed5b024e8480dc9d4b94,27,39),(0x7b02d9babb89620918b4a2,27,48),(0x4114e98c9241b3112c5d6c,28,34),(0x3452e6b0cc7bed5aaf806ac,28,36),(0xa05593932aa2f214fd6cf8,29,29),(0x2c45de032c9bdc55e99268,29,35),(0xe9a4b5f45f7836626ce6bc,29,44),(0x26ff657583772d177fabda,29,51),(0xcf45f8ed61c154a0f24f4a,29,53),(0x15eca6ca5273c5abd14147a,29,55),(0x69dfa2103fef61dc5f68ba,30,47),(0x205e644b73ba46c772e510,31,36),(0x3187505c361ca60f36861c,31,43),(0x54d648ba1f0eec68422a74,31,46),(0x5ffd8561579ceb0575ad18,31,48),(0x2100705a845439e0ae593c,31,58),(0x1cc70ff1c235a1ec26ac292,32,57),(0x46560a1acc9f44ac14e740,32,59),(0x855fa9ff658ed75b55b602,33,48),(0xabce2b07f3ff24bd7be8d2,33,54),(0x10b9507eaf9622a7f58ad1a,33,57),(0x2d76d532ebf8f100fff0a8,34,38),(0x207cc09339074705ccb70a,34,41),(0x5864be622ba67dc8350084,36,39),(0xc6e8284b1eed44982d0a6,38,59),(0x14c6e21554b9c847ddeb5e,39,43),(0x2ecc4b7f72c59da952176d,39,44),(0x60f78c735db95c7b6cd76,39,53),(0x144956c5d0751fee90fa76,39,55),(0x2b1f24811ebdfb3c0804b0,39,56),(0xe5cddc85cd993397d375,40,54),(0x141b548d650a11d95e1e02,40,55),(0x92ec4ac64d3b4caf581b9,40,58),(0x2b783da99e50f188867032,40,59),(0x144da5d7071f9dd112dc74,41,55),(0x141c2ba1f505cb712e7568,41,59),(0x1256f4de4e2dbcc17df865,42,52),(0xf4d78f390e852afe53a15,42,59),(0x51fddf4450fcad663d86a8,43,53),(0x21de1fc72d29aed375b402a,46,55),(0xe3f8cf63e11ba59a7e97f1,50,57)]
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
theorem conclusion : AffineWireTree.Solves t14147 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14147

namespace W113Vega13.C00.N14150
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14150
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14150.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x286d0,0x1001010110002,[.raw 2 0x1f775ff 8 0x13102013b020304]⟩,⟨2,0x24636,0x1001010111002,[.raw 2 0x1f7757f 8 0x131020304013b02]⟩,⟨2,0x1e9ae,0x1001100111200,[.raw 2 0x1f5f57f 8 0x139020904012d02]⟩,⟨2,0x39c9c,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x1b1e5,0x110101020011,[.raw 2 0x35ddff5 17 0x1e3601293c240a210c1d550b0138020304]⟩,⟨2,2819,0x2100101111000,[.raw 2 0x37dd57f 15 0x13d013a013701300424020b013402]⟩,⟨2,92771,0x111001020011,[.raw 2 0x357dff5 10 0x1360209040139020704]⟩,⟨2,66523,0x1021010000111,[.raw 2 0x1f77fd5 10 0x13402013c0137013606]⟩,⟨2,50123,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13402012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14150.length) := [(2235,0,0),(4536,0,1),(4390,0,2),(4645,0,3),(4529,0,4),(4643,0,5),(4655,0,6),(4583,0,7),(4632,0,8),(4524,0,9),(4620,0,10),(4462,0,11),(4356,0,12),(2208,1,1),(4434,1,2),(4663,1,3),(4479,1,4),(4587,1,5),(4505,1,6),(4877,1,7),(4556,1,8),(4658,1,9),(4400,1,10),(4424,1,11),(4626,1,12),(1608,2,2),(5123,2,3),(4483,2,4),(5118,2,5),(5046,2,6),(5137,2,7),(5248,2,8),(4292,2,9),(4468,2,10),(4166,2,11),(4202,2,12),(2159,3,3),(4608,3,4),(4282,3,5),(4306,3,6),(4240,3,7),(4173,3,8),(4461,3,9),(4595,3,10),(4847,3,11),(4795,3,12),(0x7e100,3,36),(0x2d80d5,3,43),(0x15998e,3,57),(2255,4,4),(4574,4,5),(4580,4,6),(4680,4,7),(4595,4,8),(4561,4,9),(4499,4,10),(4557,4,11),(4583,4,12),(2147,5,5),(4296,5,6),(4305,5,7),(4282,5,8),(4678,5,9),(4533,5,10),(4695,5,11),(4765,5,12),(2156,6,6),(4433,6,7),(4282,6,8),(4684,6,9),(4465,6,10),(4669,6,11),(4747,6,12),(1878,7,7),(4177,7,8),(4321,7,9),(4869,7,10),(4881,7,11),(4517,7,12),(0x6ca8e,7,48),(2164,8,8),(4888,8,9),(4550,8,10),(4604,8,11),(4612,8,12),(2228,9,9),(4616,9,10),(4464,9,11),(4436,9,12),(0x14e76d,9,43),(0x676db,9,48),(59587,9,57),(2180,10,10),(4464,10,11),(4710,10,12),(2242,11,11),(4488,11,12),(0x24e98,11,43),(2152,12,12),(0x2736e,14,58),(62638,16,58),(0x1af4b,20,48),(45135,22,48),(0x2c1b5,22,58),(0x181f15,24,34),(82250,24,57),(0x1bb93,24,58),(0x337e4,25,47),(0x19da3,26,48),(25774,26,58),(0x5d9c1,27,34),(0x7629e,27,48),(1634,29,39),(0x29efa,30,48),(0x1e448,31,34),(0xb3922,31,57),(0x2c909,32,58),(0x32e524,34,35),(50108,34,39),(0x91f67,34,44),(0xce2cc,34,49),(0x282083,34,51),(0x28e849,34,53),(0x1aa19,34,56),(0x3f4f68,34,61),(0x1894bc,35,46),(0x19b57,36,39),(0x21da2,36,46),(0x291f4c,36,53),(0x32808f,36,61),(8213,39,44),(26906,39,47),(5832,39,49),(0x1b583,39,54),(17338,39,57),(18191,39,58),(30085,39,60),(13399,39,61),(0x22f16,43,44),(0x7d591,43,45),(0x1970d0,43,51),(0x18de33,43,55),(0x47b35,43,61),(0x1367b4,44,57),(67702,45,48),(0x6e421,46,51),(0xca61d,46,54),(0x86cb6,47,49),(0x3e6bb0,47,54),(0x221b19,47,57),(0x247a4c,47,60),(0x6e207,48,51),(0xb8069,48,53),(0x1ed920,48,56),(0x9e74a,48,61),(0x18ab6,51,61),(0x64328,52,52),(0x75cfc,52,54),(0x55936,53,58),(0x1bbcf6,54,54),(0x3173e,54,55),(0xb7899,54,59),(0x18c3da,55,57),(0xf9bae,55,60),(0x224a9b,55,61),(0x144076,56,58),(27721,57,60),(0xc76f3,58,58),(0x1fbc04,58,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1052,![3,-7,4,22,1,-9,-9,35,-40,-32,-10,28,29]),(246,![0,3,40,-14,3,-14,-14,-20,-23,15,6,6,2]),(659,![19,2,40,-24,-1,-26,-21,-7,-21,-10,-10,23,34]),(2369,![0,18,2,-12,7,0,8,-40,7,-14,18,7,-14])]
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
theorem conclusion : AffineWireTree.Solves t14150 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14150

namespace W113Vega13.C00.N14151
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14151
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14151.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x2e63fc69cc3ccec4b0c,0x1001010111002,[.raw 2 0x1f7757f 8 0x131020304013b02]⟩,⟨2,0x3d8262fb894e8661a5c,0x1001010110002,[.raw 2 0x1f775ff 8 0x13102013b020304]⟩,⟨2,0x9cae3201638ba72b68,0x1001102111000,[.raw 2 0x1f5f57f 15 0x13d023c013a01370130020b012d02]⟩,⟨2,0x29cb5017008f8c8aac,0x1001010210001,[.raw 2 0x1f77dfd 31 0x13102193b193a2d370f360a350f320a2c022746220421101e021d021a691b]⟩,⟨2,0x29edd9f8bc3df50ab80,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x13d013c013006012d020304]⟩,⟨2,0x239a0c0f983e9d1df80,0x1001100111200,[.raw 2 0x1f5f57f 8 0x139020904012d02]⟩,⟨2,0x1bba24738e54a90b80,0x1001010121100,[.raw 2 0x1f7775f 17 0x1380203041e3601293c240a210c1d550b]⟩,⟨2,0x2f4bbc40cf4b44f534c,0x110101020011,[.raw 2 0x35ddff5 17 0x1e3601293c240a210c1d550b0138020304]⟩,⟨2,0x354b1e5f7b05a9bad4,0x1021110101100,[.raw 2 0x1f5775f 10 0x13c0137013406013602]⟩,⟨2,0x1218c2c3baf65107208,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013902]⟩,⟨2,0x774624d1524677e48,0x1001010200111,[.raw 2 0x1f77fd5 10 0x13302013c0137013606]⟩,⟨2,0x9cd40f1f66ae6c5018,0x1021010000111,[.raw 2 0x1f77fd5 10 0x13402013c0137013606]⟩,⟨2,0x116fa273fef9ee06154,0x2011010000111,[.raw 2 0x3d77fd5 10 0x1340201300224020306]⟩,⟨2,0x41aef5db2050a5be1c,0x120001010011,[.raw 2 0x37fddf5 10 0x13602013c0137013406]⟩,⟨2,0x6f7aada4807d081a50,0x111001020011,[.raw 2 0x357dff5 10 0x1360209040139020704]⟩,⟨2,0x16bc6868857915b9c,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13402012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14151.length) := [(0x37a4352eb4fe4d5e8e0,3,16),(0x5488e0914d2fac7efe,3,58),(0xc07cc90218fb1fb7e8,7,39),(0xb77fd391ba9a5f4f7d0,11,58),(0x3038b50052c7495d6c0,13,48),(0x2cca9c077a7267acc08,14,52),(0x68d88d5dd4071f30350,15,34),(0x56551d1c50bd48dfe22,15,58),(0x1ae020cd88c8818d732,16,46),(0xa99211891e1dc9de68,16,57),(0xb96393804736c8704,16,58),(0x103f041ef8a8bb550298,20,34),(0x395ffc9157a7abfc770,20,48),(0x213ad14abaeae6998,22,34),(0x100ec60a9e2efba7aa,22,48),(0x8070f5344617ad8057c,22,54),(0x48918ccd06fed49dab8,22,58),(0x2e373e9e312da0d9f30,24,58),(0x760bdda3f68e30499b8,25,34),(0xb368d3d1baa9363514,25,53),(0x378ba49fc7f79b85ea0,26,34),(0xb3d5abf8541cf688e38,26,48),(0x2707ce02003151faec,26,58),(0x4248ca635998ce2d8ec,28,49),(0x1f6d745b972008de0a0,29,35),(0x4bfaca0a0c18697fd8,29,39),(0x5cdd0b87503e89a8202,29,48),(0xf4151239cd58f3336ac,29,54),(0x9b3c058cf7767ed8440,29,61),(0x22313405c12007e414,30,60),(0x2c666451352833679c0,31,43),(0x208326f0a0b912354cc,32,48),(0xefc4c36e0c065b7fe0,34,38),(0x11ec47a711c5d7051b8,34,41),(0xe453e29f56540b3c8,35,40),(0xe7f145a5fbfbd1bcd84,35,43),(0x1892a82a18095a84d9e4,36,53),(0x3f9ef28416ee0cbe99,38,48),(0x129964846e27437d028,39,43),(0x91fecae9b3bb5202d8,39,44),(0x14ed53bcc591f834e63,39,49),(0x25b979a1eaa077ce66,39,53),(0x4899e59c6809caf74a,39,54),(0x2d817cab36ffd9a550,39,56),(0xa9373b011068b7f0ee,39,60),(0x9d603a66856a1b714,40,43),(0x308ca51fcc671a8160,40,49),(0x204a33abbb9ca071d3,40,58),(0x17e8b45fcd9e1a0000,42,54),(0x3c5b75e76e425eb7080,43,43),(0x7da8a006b0898ecf5e0,45,46),(0x98ad50d3e067c987ca9,46,54),(0x732c8e18dc9f6e6bb35,46,55),(0x7ac3f5ae274943813d,46,57),(0x1000031e17a51cae3f49,46,59),(0x2938102cfe0416b4071,47,49),(0x2861acf67f59d3198032,47,54),(0x2378bf209d7324f70520,47,56),(0x7dbcf22ca4f7273daa0,47,58),(0x265a13550455fa9c7b32,47,60),(0x107d911f46cbccae3455,48,48),(0x80dbdb043d25071295d,48,50),(0xb5a37989e1f348971ec,48,56),(0x1110a37da364e2f66bf2,49,49),(0x9407ce416d07a1b0fb,49,53),(0x27b12d2b1c0f7afb186,52,52),(0xffb9618044fd26d292,52,54),(0x9322c6f04757f7a9e8,52,55),(0x4ee6b3c928bd686e040,52,59),(0x56aa98d1b4b9367baa6,53,58),(0x1d47f7743df73fdd460a,55,60),(0x17462842940ced83f314,56,61),(0x5f39dd369b2c54825b4,57,57),(0x96d5e0062adb3e814f1,58,58),(0x45ed2651c248fa4bcf2,58,60),(0x335a3b6a12b15ae3f70,60,61)]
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
theorem conclusion : AffineWireTree.Solves t14151 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14151

namespace W113Vega13.C00.N14152
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14152
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14152.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xa4d5543bbed525654c94,0x1001010111002,[.raw 2 0x1f7757f 8 0x131020304013b02]⟩,⟨2,0x35bf75f531dd9f9a18278,0x1001100111200,[.raw 2 0x1f5f57f 27 0x233c1e390f3505340a30192f01270a22061d1a18140b4117012d02]⟩,⟨2,0x65ab240566a6f0bb45792,0x1001010110002,[.raw 2 0x1f775ff 21 0x131021e3c0539192f012708210c1f021d0a033711]⟩,⟨2,0x22d16b9871060b2c5987a,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x4bb4140917ca7d86ec74,0x1000110121100,[.raw 2 0x1fd775f 10 0x1390207040136020904]⟩,⟨2,0xd4db2a922d60ba2ef256,0x110101000211,[.raw 2 0x35ddff5 8 0x13b020138020304]⟩,⟨2,0xe345b654324a84e382e6,0x2001010110001,[.raw 2 0x3f775fd 31 0x13102233c193a1e390a34192e02271424061f061d04180610020e140b411b]⟩,⟨2,0x1ffb81c43a0d8f3815692,0x110101020011,[.raw 2 0x35ddff5 17 0x1e3601293c240a210c1d550b0138020304]⟩,⟨2,0x1bdc84b8af52086327ea0,0x110101021011,[.raw 2 0x35ddf75 19 0x1e36193201280a240a1f0c1d46033c0f013802]⟩,⟨2,0x5ae3f43946ead5a2353c,0x1001110121100,[.raw 2 0x1f5775f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0x5b42da436ece04a09950,0x111011020011,[.raw 2 0x3575ff5 10 0x1360209020706013902]⟩,⟨2,0x17940bf36a98cdb013a3e,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013902]⟩,⟨2,0x1f1c5ac0d5c0e018f9962,0x110001020011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0x71d8211984207d525fe8,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13902012b020b04]⟩,⟨2,0x4da8c49483366786627e,0x2011010000111,[.raw 2 0x3d77fd5 10 0x1340201300224020306]⟩,⟨2,0x36122f942b5463078db8,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13402012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14152.length) := [(0x33940970bdb61c84045000,3,16),(0x42593140f10c768d7a79c,3,19),(0x9f3c24883d8b1b285f8e,11,57),(0x392acb83ff9f1e28c4eda,13,43),(0x57e1f5210d9af27b527d6,13,47),(0x2976d03d957d23047a890,13,48),(0x446c120ae01001f393cd0,13,49),(0xfb5f811ab106327c6ace,13,58),(0x1745ed25c8567fabd2d30e,13,60),(0x38240fc2a497cc0aaa8c0,14,60),(0x299f8e7b3daecf8d2620c,15,60),(0xf529c35035014e7503ac,16,22),(0x1c16040dc33cb29c2dd38,16,34),(0x2506f78468b0dc27fd29a,16,46),(0x31ca66ca2691b301b6f8c,16,60),(0x1a5d45db5cbc59ddb54da,17,48),(0x8c0f7d713cb41c8f76c6,18,46),(0x2b2b211f259c02b405f8c,20,34),(0xb6b2f73676db3385d82,20,39),(0x8c0a9e541c19d28c013d8,20,54),(0x6e7a413553e36c8cef5a8,22,49),(0x6bb8e423c288ae96a8180,22,58),(0x6632ce5df2011630d59e,24,39),(0x1a3de3df42a4d9343360de,24,47),(0x54e1ee697f08b4726da78,25,34),(0x2838809705fbe36ce63a6,25,49),(0x1ce061582fb1fadff0fe2,26,46),(0x27f45b9ce06c0bbe1c626,26,47),(0xb604aae5280a05df404ae,26,48),(0x1b1f8dc9bc200c3b8c914,26,49),(0xec8f54b287ba7879d2a2,26,58),(0x557afcdea4ddffa0e120c,26,60),(0x1bb0aa8b8d37ff155b618,28,46),(0xc46854ea7b63ff0ec7124,29,36),(0x560567c701507b2c35b0,29,39),(0x62b03168c6c49d77d95ec,29,48),(0x80e327a405e4463e6363e,29,53),(0x42e09904ec02b9a12cdac,29,54),(0x18d5fdb4214bf9711601c,29,55),(0x47bbbacc71bea6da17ca,29,57),(0x31be65e4da3d6a8bbe26,30,39),(0x403fc13f1fe4a613ae5ae,30,43),(0x9564cf8db78dd12a1c82,30,46),(0x61545d3d62f7bbb16de30,31,43),(0x97cefb80c5e5f6f0902a6,31,46),(0xde776691464fe715510,31,49),(0x46ae9fc579a901aae5424,31,52),(0x23fe50ef337c84d116018,33,46),(0x2e0bbcb11e2a5f2ec4720,34,41),(0x90a758c322f7eb8a5264,36,38),(0xb1afc8664ecc1ecc00bf4,36,53),(0x12103b9bfc4f76e1b3ebe,38,47),(0x1328c58ed8c8514491e85,38,48),(0x29c771ec1f450330324,39,39),(0xede72b7993cc27539c6,39,40),(0x60aa1dff63b928f78c3,39,41),(0x115f9c92d06caa98747e6,39,43),(0xb7eaaa0bac33985bf2f9,39,49),(0x1e3c5ca6ddc87bb7b7d1d,39,54),(0x13c21741facb38485aadf,39,56),(0x26ac46dd0f4731072c94,40,43),(0x15174469c0e1af66903a7,40,49),(0x35c8048eebd430aa021d,40,54),(0x4331ec47063f7aa6a58c,40,58),(0x61cd0d50cb0835b94e8a,41,48),(0xc496e2d23a74487615eb3,43,54),(0xc96aff66157642831c084,46,54),(0xefebcd9a16b140a07b975,47,53),(0x44e620f70ef296bd422d4d,47,54),(0x8d0731c311d2649a58fbd,47,56),(0xc90844ed3ca22f9056048,48,50),(0x53d551061545fc9484fa,48,53),(0x7256ab96c149cea89f064,48,58),(0x39a8ab6a5a7d62a4b4830,52,60),(0x1d87cfd8d35fca0d4e7e49,54,54),(0x46fee4f2aabf024bcfc90,58,58)]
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
theorem conclusion : AffineWireTree.Solves t14152 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14152

namespace W113Vega13.C00.N14155
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14155
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14155.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x1cc0684f9946b537c9226,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0xfa58ed3a55b6118190ac,0x1001010121000,[.raw 2 0x1f7777f 20 0x13c0205365534552c03290a244021021d01aa0f]⟩,⟨2,0x51f49771f7007e17882,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13b02012d02]⟩,⟨2,0xc926b1b088b59c1f2c36,0x2101100111000,[.raw 2 0x375f57f 10 0x13b020139012d012b06]⟩,⟨2,0xa55828af5eb4b1fb1660,0x110121000111,[.raw 2 0x35ddfd5 21 0x1938232d012a012946240a21141f0e1b7811013c02]⟩,⟨2,0x258a483d5acf81de46cc,0x2000100111100,[.raw 2 0x3fdf55f 10 0x13902013b012d012b06]⟩,⟨2,0x353173ec579fcb5ab9e4,0x110101020011,[.raw 2 0x35ddff5 17 0x1e3601293c240a210c1d550b013c020204]⟩,⟨2,0x385c4a585911c72af4f4,0x110101200111,[.raw 2 0x35ddfd5 36 0x193a04a1370381360585336432192c0c2a04ba2446211e1e541d461c0a1506cd1b013c02]⟩,⟨2,0xec333f2a7b065abb5b30,0x1001010200111,[.raw 2 0x1f77fd5 21 0x13302233c0a371e3601273c240a20021d0a1c3c11]⟩,⟨2,0x7e6d6c9ba1b965fba8f6,0x1020110101100,[.raw 2 0x1fd775f 14 0x13c013701340224080136020904]⟩,⟨2,0xafa784a5db7a53bb9f52,0x1001010211000,[.raw 2 0x1f77d7f 36 0x13c02193a04a1370381360585336432192c0c2a04ba2446211e1e541d461c0a1506cd1b]⟩,⟨2,0xb2435351762ec7b6d78,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x505fea7b87e931ca76c0,0x120101111000,[.raw 2 0x37dd57f 21 0x233c0a371e3601273c240a20021d0a1c3c11013402]⟩,⟨2,0x1ea8e603d7c688532b82,0x10110201111,[.raw 2 0x3dd7f55 27 0x53c0f3a053914350f33052f1e240a22061f021e02161917013002]⟩,⟨2,0xa7d339a2d73a654362a,0x2010110001111,[.raw 2 0x3dd7f55 10 0x1340224020306013002]⟩,⟨2,0x5ea7ca413de0c37b720,0x111011020011,[.raw 2 0x3575ff5 24 0x693c693601280a200a1e0a1d341b141a140d019b13013902]⟩,⟨2,0x8af4e6d6084460899bc,0x110110201100,[.raw 2 0x35d7f5f 14 0x13a020304013501330130022408]⟩,⟨2,0x22ed959ed7d490653ea,0x10110021111,[.raw 2 0x3dd7f55 19 0xa36053505340a240a22041f06180a0f013002]⟩,⟨2,0x19bd4c6317b4f2254e8,0x1001001210011,[.raw 2 0x1f7ddf5 14 0x13501330130022408013a020304]⟩,⟨2,0xd236311058850312e7c4,0x120101010011,[.raw 2 0x37dddf5 19 0x1e3601293c240a210c1d550b013c0137013406]⟩,⟨2,0x25028b876070b68fb372,0x2001010100111,[.raw 2 0x3f777d5 6 0x13302012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14155.length) := [(0xdc0c740dfd7360d606208,3,16),(0x185d9136e3b5cab676fb8,13,48),(0x109c8180d4c6e705ea440,14,14),(0xff5029644772e91f078,14,48),(0x15c7fcf302235b432a616,14,51),(0x85af6b1b93eb0cb132b06,14,54),(0x6b84c2fc8abc001760,15,59),(0x18e5341cdb1b5f3a3c602,16,57),(0x2899767e29b95234b2b4,16,59),(0x22d3f51014713c4e0f990,17,36),(0x13720f4d291d3269d91f2,17,54),(0x47c8e5f8172beb0602ee,17,57),(0x21f119ec1814e7cc7f518,18,36),(0x477d0db2e730fabf454a,18,48),(0x2d1ea9be10ec21734b812,18,54),(0x13bdf60df377e908b51c6,18,59),(0x10230f1b2004841cc97ee,19,57),(0x85fd65fe2190d1b5d5f4,20,34),(0x9b616206973e1352613a,20,55),(0x7aedd6452feffa695f2a,20,57),(0x910075158ba82a2637a,21,43),(0x1f2897ce288407985a786,22,43),(0x81a4ae279f99dca104de,22,52),(0x11644ec901fbce79d041c,22,57),(0x317e0d60e9e204df73974,24,48),(0x1fcbe7cefa513baa9b1a8,25,47),(0x329548f853cae66ae96a6,25,53),(0x1a90b9b4a85927923e204,26,54),(0x143bf98420f32e8dea90a,26,57),(0x1f3f1169662a5cd723616,26,59),(0x22041ddcbfff982386bb4,27,48),(0x1a16370f66f81946d8d9e,27,58),(0x301e3aed4d989cffeb688,28,36),(0x883ec2f6c331f0306cac,28,47),(0x2cdd49c05cdc88e9f9848,28,57),(0x10604370bc99d255f5f8a,28,60),(0x216a286ab7a2f66c230f0,29,29),(0x8fedd153b8c9b9733bb8,29,48),(0x5b9b0f2b8be47b277ad0c,29,55),(0x3df795ae714450a441f04,29,58),(0xaaea4ff8051cbcb35d6a,31,43),(0x20c5cbc1d01b2f8b4c21a,31,46),(0x625f7b4c93da3db9da414,32,57),(0x12598903a3d9c84621654,33,48),(0x1ed9e77f13c2605f8ee64,33,54),(0x6ff78db3eca1fe0303c8,33,57),(0xd0e4a68427486a8b3b,39,42),(0x3ab0eb087b6e9352f2d3,39,43),(0x78878a2708118003c713,39,44),(0x4990e8e2a3d7256f2a0,39,45),(0x1c6d9b7a8c4faf574620,39,48),(0xd9fe04be051cb380ade,39,49),(0x2704b6bd92fd3cb9b9ea,39,51),(0x38ae8e7743ff07a2ad7f,39,52),(0x11f953415ddc252a20e5,39,54),(0x50d5343f22c3eee3c18a,39,55),(0x44b918db7eb3dc2b1410,39,57),(0x1ca4fdad843916018cab,39,58),(0x7b3f312f0682f7f324ea,40,55),(0x60e1b529ec9bed1ef60a,40,60),(0x15cdeeb69c2ec42c0292,41,47),(0x1b37163fc82a222495cb,41,55),(0xc77a606eb033b4e7392,41,57),(0x2caa605b3dad4d126bf2,41,60),(0x291b3c310cceaed4be6,42,47),(0x4475b9b977c903e160de,42,51),(0xa9a7c8f9eed053e962e,42,53),(0x13b0adbdefc9016e4b07,42,57),(0x889a919812f7d7da29c9,42,60),(0x1ee86f7e7f8a87d4fe523,43,53),(0x2052f0a33567ac3e5ddd4,43,55)]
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
theorem conclusion : AffineWireTree.Solves t14155 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14155

namespace W113Vega13.C00.N14156
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14156
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14156.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1bfb4,0x110101000211,[.raw 2 0x35ddff5 8 0x13c020138020304]⟩,⟨2,0x1d895,0x1001010110002,[.raw 2 0x1f775ff 8 0x13102013c020304]⟩,⟨2,0x3d21d,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,56982,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13902012d020904]⟩,⟨2,73084,0x1001100111200,[.raw 2 0x1f5f57f 8 0x139020904012d02]⟩,⟨2,0x18dce,0x110101001112,[.raw 2 0x35ddf57 8 0x13c020304013102]⟩,⟨2,41534,0x110101020011,[.raw 2 0x35ddff5 17 0x1e3601293c240a210c1d550b0138020304]⟩,⟨2,0x28361,0x121001010011,[.raw 2 0x377ddf5 14 0x136020904013a0139012b020308]⟩,⟨2,2734,0x1001001210011,[.raw 2 0x1f7ddf5 14 0x13501330130022408013a020304]⟩,⟨2,36877,0x1001010200111,[.raw 2 0x1f77fd5 14 0x13302013a01350130022402030a]⟩,⟨2,36255,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13402012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14156.length) := [(9096,0,0),(18126,0,1),(17632,0,2),(18211,0,3),(18123,0,4),(18493,0,5),(18372,0,6),(18426,0,7),(18420,0,8),(18050,0,9),(18190,0,10),(17963,0,11),(18074,0,12),(40632,0,39),(0x18bfcb,0,54),(9051,1,1),(18164,1,2),(18207,1,3),(18195,1,4),(18237,1,5),(18166,1,6),(18198,1,7),(18244,1,8),(18184,1,9),(18150,1,10),(18117,1,11),(18148,1,12),(8564,2,2),(17671,2,3),(18345,2,4),(19067,2,5),(18860,2,6),(18226,2,7),(19340,2,8),(18794,2,9),(18444,2,10),(16569,2,11),(16774,2,12),(0x421de3,3,3),(18076,3,4),(18454,3,5),(18417,3,6),(18365,3,7),(18379,3,8),(18105,3,9),(18259,3,10),(17966,3,11),(18009,3,12),(0x1f2c78,3,34),(13081,3,39),(0x512c4a,3,43),(0x17a2c5,3,52),(0x221eee,3,54),(0x5cca00,3,57),(0x4564e4,3,59),(9142,4,4),(18056,4,5),(18103,4,6),(18059,4,7),(18131,4,8),(18381,4,9),(18155,4,10),(18124,4,11),(18131,4,12),(8751,5,5),(17695,5,6),(18037,5,7),(17391,5,8),(17863,5,9),(18031,5,10),(19248,5,11),(19039,5,12),(8905,6,6),(18072,6,7),(17598,6,8),(17956,6,9),(18044,6,10),(18983,6,11),(18840,6,12),(9131,7,7),(17900,7,8),(17838,7,9),(18136,7,10),(18627,7,11),(18560,7,12),(8679,8,8),(18008,8,9),(17984,8,10),(19203,8,11),(19008,8,12),(9199,9,9),(18120,9,10),(18271,9,11),(18180,9,12),(9056,10,10),(18415,10,11),(18416,10,12),(8457,11,11),(17169,11,12),(8678,12,12),(0x3de5d,13,48),(0xa1490,14,54),(0x28631,18,54),(3138,19,48),(0x1c098,20,48),(0x21683,21,48),(0x4e599,22,54),(0x1b8bb,23,54),(7119,23,59),(0x463ca,24,47),(5006,24,54),(0x2d831,24,55),(0x48f61,25,48),(71045,25,57),(0x1c9ed,26,48),(91078,27,48),(18026,29,29),(0x4886e,29,48),(0x54a65,29,53),(2068,30,57),(0x49677,30,59),(0x34ef5,33,54),(0xa7984,34,48),(0x18bec0,34,49),(0x47491,34,51),(0x152bed,34,53),(0x6834d,34,56),(0x1171a7,34,57),(8819,35,35),(0x1ccfb,35,39),(0xc406e,35,52),(0x100142,35,59),(0x688fb,36,47),(0x2d5fc5,36,55),(0x5f49d,36,57),(0xacbdf,36,58),(0xcc511,36,59),(2355,38,54),(49682,39,47),(6837,39,49),(28433,39,52),(7747,39,55),(4564,41,48),(0x2cfe6,43,45),(0x31ae1,43,49),(83032,43,51),(0xc2329,44,53),(0x34193,44,57),(0x1745d5,44,59),(0x256f1,46,54),(0x707ff,46,55),(0x1b0d3f,47,49),(0xa508d,47,53),(23045,47,58),(0x28a40,48,52),(0xa3c2b,48,56),(0x135ec6,49,54),(0x3d6bf,49,55),(0x67b6a,49,59),(0xb4f60,51,52),(0x2fd70,53,54),(0xea10f,53,59),(0x4de88,53,60),(0xd5825,54,57),(0x7dfbb,57,59),(0x5d0ba,58,59),(0x76696,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(889,![9,1,40,9,-1,-28,-21,-9,-30,-8,-7,39,32]),(617,![23,-1,-40,17,-15,13,9,26,-7,-33,0,20,23]),(19971,![4,1,-2,-2,1,-2,-3,2,-1,4,-1,-1,1])]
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
theorem conclusion : AffineWireTree.Solves t14156 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14156

namespace W113Vega13.C00.N14159
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14159
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14159.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xcde727f900ef9abe21f09a6,0x1001010120001,[.raw 2 0x1f777fd 19 0x131020a3d053c052e02210220021f041d0a0f]⟩,⟨2,0x123f2b72ac06b66c89c51a4,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x1499280c66cd15705cb456a2,0x1001010101120,[.raw 2 0x1f7775f 15 0x13d021e3601293c240a210c1d550b]⟩,⟨2,0xbec868a819f09695541ada6,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020139020904]⟩,⟨2,0xaf7f3e2b0c62f022585def4,0x1101100111200,[.raw 2 0x175f57f 10 0x139020b020906013b02]⟩,⟨2,0x58af0e80295cf877c143c3a,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13902012b020b04]⟩,⟨2,0x5dbd43e39161593916b4d2e,0x110101010021,[.raw 2 0x35dddfd 15 0x1e3601293c240a210c1d550b013d02]⟩,⟨2,0x37824783da0c4428fe9c014,0x110101210001,[.raw 2 0x35dddfd 40 0x1963b02ac3a02c53904d83601962f01962c0c2a01290c2801fa240a1f01b41c3c1907841b013d02]⟩,⟨2,0x2cad5c9f85ffa7739e1b872,0x1001010210001,[.raw 2 0x1f77dfd 33 0x131025a3d053b01d7375a365532052f02270a22121f201e221d0e16101302ac1b]⟩,⟨2,0xad0c9265b508443f1672390,0x1101102110000,[.raw 2 0x175f5ff 34 0x7b6304b2e4b2c0b2a03290b2706a02401be1d01dc181e136e120adf17013b020304]⟩,⟨2,0x17cb98451280f22db4aa55a,0x1021010000111,[.raw 2 0x1f77fd5 14 0x13402013a01350130022402030a]⟩,⟨2,0x2047009950b88ee06b370de,0x10012000111,[.raw 2 0x3df7fd5 19 0x13b02053d0530052e021e021d021804120f0f]⟩,⟨2,0x2fd130a8b3476e2c3256e54,0x110101021110,[.raw 2 0x35ddf57 19 0xa3d053c052e02210220021f041d0a0f013102]⟩,⟨2,0xe2a66a215e1b1c40c30a74,0x1001001210001,[.raw 2 0x1f7ddfd 29 0x13b0130012f06053d053a05360a22021f021e021d021802100a030f15]⟩,⟨2,0xa31648027b75ae895af564,0x1100102110000,[.raw 2 0x17df5ff 12 0x130022404013b0209020306]⟩,⟨2,0x7ca83bfbe594478cdd53c86,0x1020110101100,[.raw 2 0x1fd775f 14 0x13a0139012b0203080136020904]⟩,⟨2,0x286e485c5191f1854d36a,0x1001001210011,[.raw 2 0x1f7ddf5 31 0xa3d233b19391e36143514331e30232f0127021d0a190a135019013a020304]⟩,⟨2,0x276c16474e75a6a4d5bfe20,0x110101200110,[.raw 2 0x35ddfd7 33 0xa3d143b053a143919371e36143305300f2c02271e241e220e1d3c1b0131020304]⟩,⟨2,0x545d706b9679f594b2c0c94,0x121001010011,[.raw 2 0x377ddf5 14 0x136020904013a0139012b020308]⟩,⟨2,0x1e317d0d3443e510cef6ffc,0x111011020011,[.raw 2 0x3575ff5 29 0x53d053a05380f36143505310530041d041b020d1e0b3c072819013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14159.length) := [(0x2ede13d634309bf7e86798,3,40),(0x3dddabc48e46660507c560c,11,15),(0x269c930e699e22876cb8bf0,14,16),(0x1f823c08aa3756855588754,14,22),(0x5492e611f739fbefcf80194,14,31),(0x19a74709766b9e63900e8b9a,14,46),(0x4822daaff2c50dc77ced0644,14,54),(0x10462113fb253fd087d4420,16,16),(0x2d18bb87b0caf0a94122b20,16,52),(0x26570fde7f68a51a995f44d2,16,57),(0x2f21a3c25c8581aabeaa627e,17,54),(0x12feaf4d1d3077f1ff70ff34,17,57),(0x726e6495b93c7ac1c3068e4,18,54),(0x1d29df684e8a23bcf1ef0ae,18,60),(0x1148fdd508f7c55213f68da,19,57),(0x245ee55f1c58cea5968aea2,19,60),(0x4ec59615a98a584d55d5252,20,58),(0x12d05f6b1714361cd76e7d70,21,61),(0x92b5c8500a6411bee5ef80,22,31),(0x352416fdb20cedb38bcf9dc,22,61),(0x2de92ad3e6dd5e37efb5f2c,23,48),(0x2408dc8dbcb76ef80b6ca70,23,49),(0x44c8653bee22bd181bd4aa1c,24,34),(0x23d9d5e6d1a8113ca67ee1c2,24,48),(0x4fcaf5b6df40e28c9ebc42c,25,29),(0xcf0297e2272676b001ede42,25,47),(0x8ad8a68efa0f742c02cb198,25,52),(0x5e1dcd0fc41ca63f5d8d3c,26,46),(0x1403e3f8398a1d7f7a6a92de,26,61),(0x74d9c9eadadcbdc3e3a0c88,27,59),(0xf3b499556cc34f6cbcc4bfe,27,60),(0x12641fbdac8fbfe2447ba838,28,46),(0x1d73768c6c6dd6ba2c70c79c,29,29),(0xcaeb8c061523efdaaa94e0c,29,36),(0x15eb2854c6789190df8a8cd4,29,44),(0x199e8384cb2767b8b1b0203c,29,58),(0x60ab26d16863c098c488e76,29,60),(0xcdd6eb6a5f084f67443714c,31,31),(0x919e17b9442216d5ae8e76,31,40),(0x190f130ab7f9efa469d40a72,31,58),(0x470eb13e7e29728f38b3177c,32,36),(0x9bb5d7b2b64c310b9076574,32,57),(0x2c7849cbec6d2cfce25760,32,58),(0x1421a0aa68e88f2bf9d1d2c0,33,46),(0x6963ae77bba340f57623646,33,60),(0x50f09c1b727936ac5b812d6,34,38),(0x17b790bf9734070c469c4d4,36,38),(0x53b68262e84795daa7a8e12,38,47),(0x1fbeb6a9f2e0f696d6f5976,38,48),(0x250767dea0b17f4e024eb3,38,54),(0x4183dfc8aa0142048f4bf3,39,39),(0x583aed4c63dcd7a9e996a82,39,47),(0x78f048f1d91f56663440d9d,39,48),(0x5d4b832c331097ced9ce11d,39,53),(0x290f30a4b8420096f1fa911,39,57),(0x6ac18428d24c9f5cb215daf,39,58),(0x534c14c3f2936c444a93d20,39,59),(0x13e6ff3fb2ccc91501459b9,39,61),(0x5c63f388d3a2c0ad36208df,40,49),(0x27a00c736570c459f923a2,40,52),(0x49c91b17026f93c16fbe930,40,59),(0x214e6f048207c4cd1eb69fa,40,61),(0x201df0270e5b0b7465649c6,41,47),(0xffff44182b316324c14306,41,48),(0xcc0e0676bbdc3bf337016c,41,61),(0xed3ebf0b02ceef12a78775,42,43),(0x38e2df20d6e833d0fc1884,42,58),(0x34188d69ecc4c91a81ccc18,42,59),(0x23644fe7bb5294e025f348c,42,60),(0x147ec19d79086418dfd5a5f,42,61),(0x13893df97147878c58938f20,45,46)]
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
theorem conclusion : AffineWireTree.Solves t14159 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14159

namespace W113Vega13.C00.N14160
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14160
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14160.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x22a3114d8d2b7d12274,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x1d02de0926c2e6f5f84,0x1001100111200,[.raw 2 0x1f5f57f 8 0x139020904012d02]⟩,⟨2,0x1a4916f9c67b4932b60,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020139020904]⟩,⟨2,0x50c2d18a9eafe9b3a4,0x1001010121110,[.raw 2 0x1f77757 10 0x1380203020106013d02]⟩,⟨2,0x3239244d5fc1216d8a4,0x120101010001,[.raw 2 0x37dddfd 23 0x13d02053c0f381435053401270a22061606100a032813]⟩,⟨2,0x2012f88aa7278d24a14,0x120101011001,[.raw 2 0x37ddd7d 27 0x13d020304143c053b05350a34053001271422061d041602141e15]⟩,⟨2,0x37fedca4c1c159ceb4,0x1000100121100,[.raw 2 0x1fdf75f 10 0x1390201360209020706]⟩,⟨2,0x36e7fba4958b38f54b4,0x1001010210001,[.raw 2 0x1f77dfd 8 0x131020137020104]⟩,⟨2,0xcfaac7f37f90463e80,0x1001010101112,[.raw 2 0x1f77757 8 0x133020304013d02]⟩,⟨2,0x172ab9d32e1df5e5e14,0x1101100111200,[.raw 2 0x175f57f 10 0x139020b020906013b02]⟩,⟨2,0x4289253ba15ccaca30,0x1101100111002,[.raw 2 0x175f57f 8 0x12f020b04013b02]⟩,⟨2,0x2604340ff6316bc7d24,0x110101020011,[.raw 2 0x35ddff5 17 0x1e3601293c240a210c1d550b0138020304]⟩,⟨2,0x1e35f1a2756bf146488,0x1101102110000,[.raw 2 0x175f5ff 27 0x4b3d01af30012a04276424141d32181e130a12029313013b020304]⟩,⟨2,0x88c811251fa9b2df2c,0x111011020011,[.raw 2 0x3575ff5 10 0x1360209020706013902]⟩,⟨2,0x1d26263b596fcea3d04,0x1021010101110,[.raw 2 0x1f77757 23 0x53c0f381435053401270a22061606100a032813013d02]⟩,⟨2,0x377eab5142f7e05780,0x1001001210001,[.raw 2 0x1f7ddfd 14 0x13b0130012f06013a0203020106]⟩,⟨2,0x62353e2e776eb5b0ac,0x1001001210011,[.raw 2 0x1f7ddf5 14 0x13501330130022408013a020304]⟩,⟨2,0x1eca495549e669aece4,0x110110201110,[.raw 2 0x35d7f57 14 0x13a0203020106013b0130012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14160.length) := [(0x3b4c02fce188a68d80,1,29),(0x189478bd2b1fd44f3e70,3,14),(0x178ce670dd665a25f488,3,16),(0x39b5e6a5ad237bfcbaf8,3,18),(0x1f07ef847f56bed49980,3,29),(0x2db18da546f355dabf0,3,33),(0x1282019d92b96a53b6c,3,42),(0x155b5ce8a1db79f7cd9c,3,46),(0x501b79a71c1aca2901c,3,57),(0x719072b039cbfda0b68,11,16),(0x21b4790e5f58fde41f98,11,52),(0x52974d464a02b401dd0c,11,54),(0x2bce340455f47d598c98,11,57),(0x108d75acd1b6c1763f4,16,52),(0x6d44e37a53cc3a7e332,17,48),(0x2af086aa10d1e7a4630,18,53),(0x16a8798887d26e35ee2a,18,60),(0x4c294e7b363d235822a,19,48),(0x6b56e20f4b4f76007c,20,39),(0x1d66b20340d825f86d4,22,43),(0x851bca8e54b393445a8,24,34),(0x638ab507c94e596d0,24,39),(0x335cb8fee5b0aa39098,24,44),(0x2d2bcb0c9bb83675cf0,24,47),(0x203307a89d847fe4b98,24,55),(0xaa82259eb77b4c7f934,24,57),(0x14c1d01ac87e4b4022e,27,48),(0x55c2c412d161be8aa90,29,29),(0x2a524286aee7fcf1368,29,30),(0x5c97300f1a1c887bb78,29,34),(0x1d8e92dcf04cc3a5a7f0,29,36),(0xd6ed5a1cafd3e02b4cc,29,48),(0xa99dee71eb0c80c4c00,31,54),(0x26890d6aec7406fcbb4,31,59),(0x66dc4c594c88be37cfe,31,60),(0x7dccc4f502282ea6ce0,32,36),(0x23c6df5cfd0a0663ba8,34,39),(0x6686dbf47122425f490,34,46),(0xc5b530e5bfda11dec0,36,39),(0x125794fe58ea0c211fa0,36,53),(0xbe8ee467f021d9d52c0,36,55),(0x439a37f87a570390f8c,36,58),(0x93981275bce3f53ac,39,39),(0x78d26abc6ef953afae,39,47),(0xe89c1fb2a8e96b17c,39,49),(0x6fecf72bb531c11720,39,53),(0xd507fa79f7825cefba,39,57),(0x96e10309cb8fde15a4,39,58),(0x3baeff09732bde9162,39,59),(0x118a89649e225abcf7b,42,48),(0xe5dbdd5d4b9c8c27ee0,43,48),(0x6c691246b8165e4e632,43,51),(0x397cbd128e9ba4c99f6,43,52),(0x6394f18560a8399fae,43,58),(0x17139e2d1f32bd4d08b4,43,59),(0x22972db8fe9e1ac3fe4,46,54),(0x221cc018f5f80398095,47,48),(0x2563afbd66c6e491f552,47,49),(0x1e06e23bfe8613b6c83c,47,53),(0x12016bad8c4852c5ea38,47,58),(0x2cc6393b7e2481d00ad,47,60),(0x2131764274d49a18779,48,50),(0xe55281bdc23eefe1970,48,51),(0x1605493bbff19ec0f685,48,53),(0x49d4f9d0d7018abc79,48,59),(0x33436dfa3891212fa48,49,55),(0xb4ae9aa7476ad4e1c4,50,50),(0xbe93ee157c3615c95f4,50,57),(0x8086e29e24d13f38424,51,51),(0x15ebb7905dca087a1fce,51,52),(0x36f9357ed54402d54f8,51,60),(0x1fbb6f721c4130738f76,52,54),(0x22715ecd711b306ac094,54,57),(0x5408cfb00196b0f29fc,55,60)]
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
theorem conclusion : AffineWireTree.Solves t14160 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14160

namespace W113Vega13.C00.N14161
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14161
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14161.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x8394e64cf0229944,0x111011000211,[.raw 2 0x3575ff5 10 0x13c0138012d06013902]⟩,⟨2,0x56b71eef0f396fd6,0x1000100121100,[.raw 2 0x1fdf75f 12 0x13902013c01380136020708]⟩,⟨2,0x200dc91164f44cfc,0x1001100111200,[.raw 2 0x1f5f57f 10 0x13c0139013806012d02]⟩,⟨2,0x18dd46c9aa10e5f80,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13902012b020b04]⟩,⟨2,0xe5e93c769f6aff1e,0x1001010210001,[.raw 2 0x1f77dfd 32 0x13102193c413723360a35193328320a2c02270a2314220621101e021d01821b]⟩,⟨2,0x2d5dac405820a5af6,0x1001010110002,[.raw 2 0x1f775ff 10 0x13102013c0139012d06]⟩,⟨2,0x25e41efe9e22d654c,0x110101001112,[.raw 2 0x35ddf57 10 0x13c0139012d06013102]⟩,⟨2,0x1ba203f2b99d434ac,0x1101100111200,[.raw 2 0x175f57f 12 0x13c01390138020b08013b02]⟩,⟨2,0x1cce5e949b685f224,0x110101020011,[.raw 2 0x35ddff5 17 0x1e3601293c240a210c1d550b0138020304]⟩,⟨2,0xec87fce5e4651ce2,0x1000100211100,[.raw 2 0x1fdfd5f 21 0x13902023c013b013a013101300223020702010211]⟩,⟨2,0x1946f910878ab45ea,0x121001010011,[.raw 2 0x377ddf5 16 0x13c0138013606013a0139012b020308]⟩,⟨2,0x167dc7726edd30a3c,0x1001001210001,[.raw 2 0x1f7ddfd 14 0x13b0130012f06013a0203020106]⟩,⟨2,0xba87cd4af61ce848,0x2011010000111,[.raw 2 0x3d77fd5 10 0x1340201300224020306]⟩,⟨2,0x43b54ab37c520c58,0x110110201110,[.raw 2 0x35d7f57 14 0x13a0203020106013b0130012f06]⟩,⟨2,0x424aebf6a7ec99dc,0x1001001210011,[.raw 2 0x1f7ddf5 36 0x7d3c323b01fa390196366435019633019630322f032a02270a1d6419039019013a020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14161.length) := [(0x3878f79ec8b279c44,1,58),(0x16c3c7e040822ec134,3,14),(0x4334f1efb969a725c,3,16),(0x8315143fdea4dd8b4,3,46),(0x30f571a70fe3f3a2,3,52),(0x63eef10220521486c,11,11),(0xa678ffe2bf25df3d6,11,46),(0x1e507d37e6e6232576,11,52),(0x2a7ff12e99c64beafe,11,54),(0x19382733ca1d2536c,13,34),(0xb2233efad95796f6,13,48),(0x4a5748d349d591f28,13,57),(0x7d6d5140960e4a742,13,60),(0x1fb2bbfdeb10eb51e,14,52),(0x2092b1ff8a5e62208,14,57),(0x6e6a3b651b5bab3c,16,34),(0xe59c66967a86b7b8,16,52),(0x84d9e880234ed9498,16,54),(0x1fbe3b3e346fcea90,16,58),(0x34b45e7aa0bff74a,18,46),(0x64ba69482dc6af888,20,34),(0x90d79132fb979000,20,48),(0x537746951ed406ba,22,49),(0x307b3817c6d5c35cc,22,54),(0x810087f9838a510fc,24,34),(0x1c9cbbf3127eed79e,24,48),(0xa8b8d177de66fd396,24,57),(0x439a66b408864ff88,24,58),(0x144530c5acbddd7ac0,24,60),(0x189ed2d6798c6bfc4,25,34),(0x8613c0d05337cf750,25,48),(0x2060bbee33885c0b2,25,49),(0x5feffefbe0af15560,26,48),(0x1762cf9e60505ff6c,27,60),(0x111488ab61fe12cf0,29,29),(0xea4a92b8caab33f62,29,48),(0x48ecdbf787c699fbe,29,53),(0x2adec9de702d50452,29,58),(0x7fec883adc3545222,29,59),(0xbfc1c32577c2ada8,29,60),(0x1d043c2857415d444,30,48),(0x9005e0b0e7427fca,30,60),(0x1d8afca774a84aff6,31,46),(0x1cbd48d0584dab6e2,31,60),(0x9979981d0db871f0,33,48),(0x595f1a22e0d94dce2,33,60),(0x1b6fe5b5272e4828a,34,39),(0x13d2be94724f913692,34,53),(0xe8516c8e92dd8279e,35,43),(0xcace1bef88d5f3f40,35,49),(0x1ea63490d1dfe9ade6,36,53),(0x10a325fdd5890eff98,36,55),(0x1ab28f72c4b152054a,36,58),(0x914d78c49f8f6e33,38,48),(0x384c579583add6f4,38,60),(0x191fba0536e5811,39,39),(0x35a1e281a95782aa,39,43),(0x90bbb16ac51492c,39,48),(0x38a583d226ee5ba6,39,58),(0x60e48fe40dc7a891,39,59),(0xac0a73cf1c2675e4,40,49),(0x9477157551f2f88ab,43,43),(0x139c23185bd47b6d3d,43,59),(0x1ae360c4b31e74fa,46,54),(0x50070428178a15160,46,55),(0x6bd77af8039d1d027,46,57),(0x85896dcae8db6a584,47,53),(0x151095fe47be713b0c,47,54),(0xf2fd88bfce71adc4,47,59),(0x4c555269d887d75c4,48,53),(0xb7814c94f87628a6c,49,49),(0x6ecd8bb42f799c115,51,52),(0xbc748bd833b519d24,52,54),(0x80fd2513e1674326f,52,57),(0x851da04d33eb115ad,53,60),(0x9528bc4b7f96ffae2,54,54),(0x2d823cd84df423df5,57,57)]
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
theorem conclusion : AffineWireTree.Solves t14161 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14161

namespace W113Vega13.C00.N14163
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14163
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14163.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,68233,0x110121000111,[.raw 2 0x35ddfd5 21 0x1938232d012a012946240a21141f0e1b7811013a02]⟩,⟨2,27188,0x1001010121000,[.raw 2 0x1f7777f 20 0x13a0205365534552c03290a244021021d01aa0f]⟩,⟨2,0x1e1da,0x1001020111000,[.raw 2 0x1f7f57f 21 0x13a021938232d012a012946240a21141f0e1b7811]⟩,⟨2,0x51848,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,7413,0x1001010200111,[.raw 2 0x1f77fd5 25 0x13302463a2d373c36192f01280127462414200a1e0e1d7815]⟩,⟨2,0x1c6d5,0x2011010000111,[.raw 2 0x3d77fd5 10 0x1340201300224020306]⟩,⟨2,42810,0x1021010000111,[.raw 2 0x1f77fd5 25 0x13402463a2d373c36192f01280127462414200a1e0e1d7815]⟩,⟨2,13241,0x2100101111000,[.raw 2 0x37dd57f 10 0x1300224020306013402]⟩,⟨2,0x1c196,0x110101020011,[.raw 2 0x35ddff5 17 0x1e3601293c240a210c1d550b0138020304]⟩,⟨2,9520,0x1001010211000,[.raw 2 0x1f77d7f 36 0x13a0202e33701f0360395333232192c082a02fc2432223221141e381d281c0a1504ab1b]⟩,⟨2,13000,0x110101200111,[.raw 2 0x35ddfd5 36 0x2e33701f0360395333232192c082a02fc2432223221141e381d281c0a1504ab1b013a02]⟩,⟨2,7618,0x100101111200,[.raw 2 0x37dd57f 8 0x12c020304013402]⟩,⟨2,58263,0x121001010011,[.raw 2 0x377ddf5 14 0x136020904013a01370134022408]⟩,⟨2,63931,0x120101010011,[.raw 2 0x37dddf5 19 0x1e3601293c240a210c1d550b013a0137013406]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14163.length) := [(10071,0,0),(20175,0,1),(20176,0,2),(20254,0,3),(20094,0,4),(20145,0,5),(20281,0,6),(20134,0,7),(20166,0,8),(20113,0,9),(20260,0,10),(20122,0,11),(20223,0,12),(10079,1,1),(20203,1,2),(20051,1,3),(20281,1,4),(20162,1,5),(20072,1,6),(20159,1,7),(20173,1,8),(20150,1,9),(20111,1,10),(20271,1,11),(19994,1,12),(0x7678b,1,48),(0x1dcc1e,1,54),(10049,2,2),(20410,2,3),(19872,2,4),(20144,2,5),(20476,2,6),(20124,2,7),(20133,2,8),(20142,2,9),(20364,2,10),(19972,2,11),(20497,2,12),(0x5484d3,3,3),(21002,3,4),(20220,3,5),(19294,3,6),(20272,3,7),(20260,3,8),(20357,3,9),(19546,3,10),(20738,3,11),(19103,3,12),(0xe72443,3,36),(0x14d5bb,3,48),(0x238dc6,3,50),(0x1c2545,3,51),(0x2e70ff,3,54),(9624,4,4),(20085,4,5),(21107,4,6),(20054,4,7),(20092,4,8),(19995,4,9),(20826,4,10),(19534,4,11),(21283,4,12),(10089,5,5),(20229,5,6),(20154,5,7),(20163,5,8),(20168,5,9),(20187,5,10),(20145,5,11),(20259,5,12),(9555,6,6),(20334,6,7),(20206,6,8),(20357,6,9),(19505,6,10),(20797,6,11),(18991,6,12),(10066,7,7),(20171,7,8),(20130,7,9),(20238,7,10),(20078,7,11),(20335,7,12),(10058,8,8),(20155,8,9),(20234,8,10),(20076,8,11),(20280,8,12),(10072,9,9),(20271,9,10),(20059,9,11),(20397,9,12),(9853,10,10),(20634,10,11),(19341,10,12),(9858,11,11),(20929,11,12),(0x143c6c,11,43),(0xc64bb,11,48),(0x3211c,11,50),(9386,12,12),(0x11b40d,14,54),(0x239b6,15,58),(0x35a4c,16,51),(0x4fd6f,16,55),(0x2f956,17,48),(0x4ee94,18,58),(42486,19,58),(74244,23,58),(0x89697,26,48),(68273,26,54),(0x536f6,27,48),(81801,29,29),(88549,29,34),(0x11358d,29,36),(0x2bea3,29,44),(0x24d4c,29,54),(0x7b7fa,29,55),(0x2031f,30,48),(1454,31,52),(0x6a018,33,58),(0x139e00,34,34),(0x28f08b,34,36),(12959,34,39),(0xb672c,34,47),(0x1bd0c,34,50),(0x1375d0,34,53),(0x7c4f8,35,46),(0x10fd13,35,47),(0x67307,36,36),(0x1cfccf,36,44),(0x100786,36,46),(0x2378ea,36,47),(0x478d7,36,50),(0x137c06,36,55),(44543,36,58),(59626,39,47),(1237,39,48),(42076,39,51),(17345,41,58),(0x307e1,43,52),(0x3e198,43,57),(0x127783,44,47),(0xd5cb0,44,48),(0x4b785,44,50),(0x57f68,46,51),(0x7f531,46,55),(50931,46,58),(0x12c466,47,47),(0xb6143,47,51),(0xd9c99,47,53),(0x18f39b,47,54),(0xb6a24,47,57),(0x1a025a,47,58),(0x39b1b,48,51),(0x53aef,48,53),(0x4d568,48,57),(9877,50,50),(61395,50,54),(0x22f60,50,55),(51198,50,58),(0xe1a0c,51,52),(0x74979,52,54),(0x36cb3,53,54),(0x61e9f,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(61032,![2,-2,3,2,1,-2,-2,0,-2,-2,-1,4,4]),(549,![3,-4,10,-30,32,2,-34,5,3,6,-23,22,-40])]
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
theorem conclusion : AffineWireTree.Solves t14163 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14163

namespace W113Vega13.C00.N14167
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14167
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14167.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xa752ffe2cd33b556a1df8,0x1001010110002,[.raw 2 0x1f775ff 8 0x13102013a020304]⟩,⟨2,0xfc58be6e243406ab2a08,0x110101020011,[.raw 2 0x35ddff5 17 0x1e3601293c240a210c1d550b0138020304]⟩,⟨2,0x40b2b12d7b7dbb6454b9c,0x110101000211,[.raw 2 0x35ddff5 8 0x13a020138020304]⟩,⟨2,0x57fc26be49f6da4d516e8,0x111021000011,[.raw 2 0x357dff5 10 0x1390201380224020306]⟩,⟨2,0x283ffb5709c0180d62a1c,0x1001010111200,[.raw 2 0x1f7757f 8 0x138020304013a02]⟩,⟨2,0x5acf1635aac3bfef54f54,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0xe66b9ccd9daa066cdf44,0x110101001112,[.raw 2 0x35ddf57 8 0x13a020304013102]⟩,⟨2,0x3b01e1a761b8d87a6d0b4,0x110101010002,[.raw 2 0x35dddff 8 0x13d020133020304]⟩,⟨2,0x5afd91412ae1821716a28,0x110101020001,[.raw 2 0x35ddffd 12 0x13d02013901380132020308]⟩,⟨2,0x635e064761269ed79878,0x1000102111100,[.raw 2 0x1fdf55f 12 0x13c01380137022408013902]⟩,⟨2,0x1abcbcbe07899459deaa0,0x1001010101112,[.raw 2 0x1f77757 8 0x133020304013d02]⟩,⟨2,0x1c81b95fa732e307e54e0,0x1001002011011,[.raw 2 0x1f7fd75 12 0x13c02013901380137022408]⟩,⟨2,0xbdfebb69993c57e24780,0x2011010000111,[.raw 2 0x3d77fd5 10 0x1340201300224020306]⟩,⟨2,0x406d940f65cb7c6afff3c,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13402012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14167.length) := [(0x25322c19c77eda1c3f28,11,39),(0x5de30afdfb63ee1de4f34,13,48),(0x8614f8e9b676a860375d8,13,60),(0x5693ec4d94c4b4420a04,14,59),(0xa1205dcbef94e20d24518,14,60),(0x19718dd4f49c2ae3658948,15,34),(0x35863953d7b1f90a75794,15,48),(0x137e4cfa8d10cdad729c,16,39),(0x36e5d402a830b4a08b148,16,48),(0xd978aaee5fda845705b84,16,55),(0x111779163ed3c61d7a9344,16,60),(0x2165a5bb3b534506eff80,17,48),(0x29b6a066c56955b55634,18,39),(0x1272a989333e987cf1354,18,43),(0x6874d8707fed3bd4e9f04,18,46),(0x6e623a687038b9d21df6c,18,54),(0x2ee1851920ac147b4a9768,20,36),(0x2c85ccdca32c3d4da5f04,20,47),(0x3d4eb737837f86e6b190,22,47),(0xaf9f781a728199e3e8f50,22,49),(0x6af471c013d2a87c653f0,22,59),(0x10fb0df2c72e934e55e68,22,60),(0x37fff9d8c0ae200905e68,24,34),(0x16bc3014e6432346e173e,24,39),(0xaaf16dae930a69f4dd220,24,47),(0x835c208db71ecc6144ef8,25,34),(0xd64c83585653f9211fa54,25,47),(0x2127edad514c25907649e0,26,34),(0x65b7ce0ca3708d4e76a2,26,39),(0x193f0ac4777256b8417ed4,26,48),(0xfa1adb91b3b86b0379100,26,60),(0x728fb719d7b7629cd0b18,28,36),(0x25e022af4aedef0bd761c,28,48),(0x8858a09a3cdefe8bafc78,29,36),(0x91909af8c2a83a0fde7a0,29,44),(0x25afefdd205ce78def490,29,55),(0x22267e3a0b06304a7b32,30,39),(0x228b883fad14ef109cb8,31,52),(0x17dc7bddd6aa9b6949c234,31,59),(0x7dbb8d1595394a6a50758,31,60),(0x58d263352089f3f5ac88,32,36),(0x5c1aa84b27af2fa09b94,32,48),(0x584e785b73bbcda7d8594,33,59),(0xaedeed65fc70f0ac5422c,33,60),(0x351bc019c479d01d43c0,34,38),(0x25d54941ff37494fd56b0,34,40),(0x35cb545c42c0eece2e0a0,36,38),(0x7787e9eef048697862,39,39),(0x1452c6e9214e301cc3ce9,39,44),(0x4fb0ee77e69ef0a02175,39,48),(0x5de802692dfd8dc114dd,39,49),(0x1c12f3a23762fe56ea74b,39,51),(0x18ee6befee595eda38e30,39,57),(0x123a1608a935c3a4a058,40,47),(0x8df1079f592c719ebc0,40,57),(0x106e33a8ac7f6c08e973c,41,48),(0x3b74a3e5795c6fe15040,42,43),(0x127a7585ed6496ae0c52,42,48),(0x293f60ec8b1cb83e9232a,42,54),(0x273cdff471391c1df067e,42,57),(0x1495a5ebc41233b4dd655e,43,47),(0x2aa4a9a96611177aba5ca4,43,55),(0x344f2f47f3d51c85152dda,43,57),(0x8c28211bd353a3d4793b6,43,61),(0x14f97fc782ef2484760eba,46,55),(0x10c78f4e7e5e220ac27162,46,58),(0x318ebedb3ffa14cd0bfa6,46,60),(0x5c8c40d5635e1a7811afa,47,49),(0x6f0f8bed6b83754fcaf52,48,48),(0x3be065ca4120d99a1bd3da,51,56),(0x770f352ad714a3d3b147e,54,58),(0x811dab9814421de1bc24,54,59),(0x20101eab62a1baeafed8b6,56,58),(0x5920a3c0fb1d595f501b8,57,57),(0x12e233ec7e284cc2bbf998,59,59),(0x750ef81270f0083e13e80,59,60),(0x99eab8d26835566322c2e,60,60),(0x482a7c52ff8844ba74932,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t14167 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14167

namespace W113Vega13.C00.N14168
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14168
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14168.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x2a2bf3403cc60ed64413ee,0x1001010110002,[.raw 2 0x1f775ff 8 0x13102013a020304]⟩,⟨2,0x20dae3e441e2823f20a1dc,0x1001010120001,[.raw 2 0x1f777fd 21 0x131020a3d053a0a36052e0220021f021d04180a11]⟩,⟨2,0x13a16c667f9232ff0af89e,0x1001010210001,[.raw 2 0x1f77dfd 27 0x131020f3d053c053a23370a360a32081e061d0216021302103217]⟩,⟨2,0x11ed7d977d6c19c1a5c832,0x1001010111200,[.raw 2 0x1f7757f 8 0x138020304013a02]⟩,⟨2,0x2dcf6d409644e6cdf7d950,0x1001010201110,[.raw 2 0x1f77f57 21 0x13d020a371e362331012a3c240a20021d0a1c3c11]⟩,⟨2,0x258dd27ad4539b2424984,0x1001010101120,[.raw 2 0x1f7775f 15 0x13d021e3601293c240a210c1d550b]⟩,⟨2,0x3b8994525d0be056b45166,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x2f691ac76320ed974a8994,0x110101000211,[.raw 2 0x35ddff5 8 0x13a020138020304]⟩,⟨2,0x2e96fd46f011aad06a1f76,0x111021000011,[.raw 2 0x357dff5 10 0x1390201380224020306]⟩,⟨2,0x968fddb48e4381631ca28,0x110101000112,[.raw 2 0x35ddfd7 8 0x13a020131020304]⟩,⟨2,0x8282b37bdb0056c8b3cfc,0x1000110121100,[.raw 2 0x1fd775f 12 0x13802240203060136020904]⟩,⟨2,0xa3d1f082300462da6f9fc,0x2011010000111,[.raw 2 0x3d77fd5 10 0x1340201300224020306]⟩,⟨2,0x2cbdb427f49543b82580ca,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13402012c020304]⟩,⟨2,0xb59b33425765ff9dd8eb6,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xd2780f7a43bc193b07c9c,0x1001100211001,[.raw 2 0x1f5fd7d 16 0x12f02013d013901380137013602240c]⟩,⟨2,0x5e91eeb1857463446eca32,0x110101010021,[.raw 2 0x35dddfd 15 0x1e3601293c240a210c1d550b013d02]⟩,⟨2,0xe8775200441db36eddfc2,0x110101210001,[.raw 2 0x35dddfd 21 0xa371e362331012a3c240a20021d0a1c3c11013d02]⟩,⟨2,0x216328be1fa21815882e84,0x110101001112,[.raw 2 0x35ddf57 8 0x13a020304013102]⟩,⟨2,0xf4e9d9ccc2ff4045c2e68,0x110101021110,[.raw 2 0x35ddf57 21 0xa3d053a0a36052e0220021f021d04180a11013102]⟩,⟨2,0x1a061655ec084bb44dfccc,0x2001010101110,[.raw 2 0x3f77757 10 0x13d02013a0131012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14168.length) := [(0x7e3a2d69ba359671ffae6e,13,48),(0x21e10979d2a8ba69212666,14,48),(0x4aee98ac9152e053a8b646,14,54),(0x85438f85ee196a3937c6a0,14,57),(0x65ff7ec26db64111cd5466,14,59),(0x2dbe01c31a105adc404bf8,15,47),(0x21c9aa08b5e4ba192b5366,15,55),(0x45cc471a82329899c54900,16,55),(0x2da93f41d97d2c4100d7c,17,36),(0x23ccbefec7189abcbf3f80,17,48),(0x61ee1888cec567ba3bb080,18,46),(0x9934a94b50562c94f36536,18,54),(0x14c8a5f4fabb76e3272ce2,19,56),(0xc52d29394d25458e4402a,19,60),(0xd214e45eb61febd099914,21,54),(0x2a86451f6e9689827387c,22,22),(0x270a10ec7dac18efc71cac,22,35),(0x3243555535805b1848ed76,22,60),(0x2f7f0921ca49316a2333f8,24,29),(0x3ab4a4aefd69e9578fb37c,24,47),(0x105155f88a1b8a987db510,25,29),(0x4ce6601cf35aeccaacec06,25,47),(0x25f082c1a0ae06bf64ad4c,25,48),(0xf202739686ddf8ebb3a888,26,48),(0x2dd714748939b31a16bb10,26,54),(0xfdf058e0e369c612bb3700,26,59),(0x16bd70498efb0e0549a540,27,48),(0x167e507470f025d205dd88,27,57),(0x5f177ee9d2d376a99c4ab4,28,36),(0x1967260ca6111a1234800,28,43),(0x3f49dfc75054a78e869ba0,28,46),(0x22af3086b2a88472d536b4,29,29),(0x6c7b1cffd1c19c6fe96292,29,43),(0x14ec47b4e4a67a2067d4d8e,29,44),(0x936fdfbd16ce608ed54322,31,46),(0x8cb6f06548fd3b6b7aa464,31,52),(0x5c92a74a3a06c02e14e168,31,58),(0xaa5865ac25e07d162090,31,59),(0xb78d5bf260f2c30e507a4,32,55),(0xabbde5c2fb652d7796c4a0,33,36),(0xb2cf2721d596037fd70262,33,46),(0xa2cfca7f762fd6393c3670,33,54),(0x4d4b166c9c7756b6a67304,33,59),(0x1db91df91891cd9c6e27f0,34,38),(0x6dc6851db30974728fdb0e,36,38),(0xb2c4185e4bd7cab663386,36,42),(0x2b3b7c046b015f09e696a,38,47),(0xa58e00f3e24cf220bc056,38,48),(0xb36119ac01e3602445304,38,55),(0x59f1eb22f772ea7315564,38,58),(0x606d8273ef659b9adb1d,39,39),(0x42ca31aec9058b22ae7bb,39,43),(0x5efcc0fd790bc1ec89623,39,44),(0xbe5623eb8c2fa52f3bca9,39,48),(0xb8c7e5e7e730e67bbff6a,39,56),(0xbe02189aef8e0baff0bfe,39,61),(0xe65b084298c85702ea20,40,43),(0xb5fddb46a489c3556b55e,40,47),(0x1562c9f33f023a601d57b1,40,49),(0x6a62e7465fb13e68700f6,40,55),(0x191fe7dc34a039c222e735,40,57),(0x1db1eb596359aa94b1677,41,60),(0x9ab4a73ecb0765c0cf17e,42,43),(0x12dd585ab0bc2eb6fa2452,42,54),(0x17ef344df7399b872459d,42,56),(0x57a530aba9ab69384925a,42,57),(0xcd371e33d35a01c97d3332,43,57),(0x15dfb3687c931cabd3f507,44,44),(0x17a793c56f2af2817aa2d,46,55),(0x8bd4a23475c3f8759f306a,46,58),(0x41355a999665cdd90a2b8,50,50)]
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
theorem conclusion : AffineWireTree.Solves t14168 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14168

namespace W113Vega13.C00.N14171
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14171
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14171.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x48d6d4e5b17633f232f9542,0x110101000211,[.raw 2 0x35ddff5 23 0x13a02023e013d0138013501320230012b022302180513]⟩,⟨2,0x2a4a9ec30d5b9f7a69df418,0x110010001112,[.raw 2 0x35f7f57 10 0x13e02012f012c012b06]⟩,⟨2,0x438c5807ee1ff6b9a3401e6,0x110101020011,[.raw 2 0x35ddff5 32 0x1e3601293c240a210c1d550b023e013d0138013501320230012b022302180513]⟩,⟨2,0x547b3a0e5b561ecfee9989e,0x210010001111,[.raw 2 0x3df7f55 32 0x13e0207b6304b2e4b2c0b2a03280b2706a02401be1d01dc183c1350120adf17]⟩,⟨2,0x35aecddc83fb78adb955cf6,0x1001010120001,[.raw 2 0x1f777fd 29 0x131020f3e0f3a1e360f350a3205300a2e0a2c0127041f021d10182319]⟩,⟨2,0x103e1fa0e18d704121dde50,0x111021000011,[.raw 2 0x357dff5 23 0x13902053e053d05380532052e1e240a23021908181913]⟩,⟨2,0x206f33203c7fcb8e82ef9ae,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x1d2ac98b36cdf807da93f96,0x1001010111200,[.raw 2 0x1f7757f 23 0x23e013d0138013501320230012b022302180513013a02]⟩,⟨2,0x5b21ccb95f57debae7aa1dc,0x120001010011,[.raw 2 0x37fddf5 35 0x13602193d7d3c01e137323501e134642f322e4b2b062804270182181416461404bf1b]⟩,⟨2,0x3e9be9b6b0a39b5afeddc2,0x1000120111100,[.raw 2 0x1fdf55f 23 0x53e053d05380532052e1e240a23021908181913013902]⟩,⟨2,0x71d1843ea221e10abad2d0,0x110110201100,[.raw 2 0x35d7f5f 14 0x13c020304013501330130022408]⟩,⟨2,0x9f075cc313f500f4151cf0,0x1001001210011,[.raw 2 0x1f7ddf5 14 0x13501330130022408013c020304]⟩,⟨2,0x32a4d2e700d2aa787ac826,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13402012c020304]⟩,⟨2,0x16f8af05a790a175f60d390,0x2100101111000,[.raw 2 0x37dd57f 10 0x1300224020306013402]⟩,⟨2,0x141c1efe9595ba9b49394e6,0x2011010000111,[.raw 2 0x3d77fd5 10 0x1340201300224020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14171.length) := [(0xf2a6a9ec87c38eb4c398c2e,13,62),(0x1817ca67e04690482d15b38,15,62),(0x192cde874a4ec2ec9f55404,16,51),(0x9bd8427c1bb04812e171c2e,16,55),(0x302646a08165e32bc887f9a,17,46),(0xb2cc31a5a81be2f9ff363fc,17,48),(0x283b1297c13aca7da91548c,18,46),(0x4e66d6bcc37d8ee4b49f392,19,48),(0xc6aeb83196c509dbefb9498,19,54),(0x48d5e79ece1a406748698ac,20,48),(0x3ccefceb1b219891b5eca76,20,51),(0x119cc6b34e21707adc40880,21,29),(0xa929e363c6082d663e7ced8,21,36),(0x4a146600d1bdbaaeb2d88f4,21,54),(0x37e2702013f58854fd70614,21,57),(0x35573a4b77825163168ed4c,21,62),(0x24028af344b37c9d16b348,22,36),(0x836648cf1e5ae7d7aa827fa,22,62),(0x24e96592923e2272ce911ba,23,60),(0x3a95717a89ec253cc17544,24,24),(0x7619345bb422013e194f2e,24,39),(0x51471e3e7fc9ffd73bd8fa8,24,47),(0x88643ff72aa008fc386456,24,55),(0x5263b5451fe6bcadae74494,24,60),(0x7aa7b8776d5c037d1f27e6e,25,43),(0x30e7db934bddbb62bdb0202,25,58),(0x15db3e09675652d66a2d60c,25,60),(0x10c06bda0582797264427518,26,48),(0x14a1b33431709a0afd7001c,26,60),(0x61efa08a212670d1e3639e,26,62),(0xc7ed00922a15f31f2fc014c,28,36),(0x180344f21018a412b6fb76,29,42),(0xa7f9d04b5441789990b1d3c,29,48),(0xab0fa5e57faf0dac0c07edc,29,55),(0x3099d4786d838faa55fb60c,29,58),(0x11c4c2f4b5b6b48d1b64b2,30,47),(0xf3d5cb2c4c5b585d9da8ea,31,43),(0x36a10fa370d8c57fcde31ac,31,61),(0xa780cace9dda2a62955490,32,48),(0x337376d5b7d04bcc82c7734,33,46),(0x3185710b409084984ce3310,33,48),(0xf7364ff53c61600c9b05168,33,54),(0x15c15f8d84e2ba33f01c3e,36,39),(0x1ea22dcee41ca7b1efa936,36,42),(0x1cdd5e25670ba53e6bdc7,38,47),(0x6c01dad65c16b6f4fe44e3,38,62),(0x5b33a202c0c95fabf1e2c,39,39),(0x302a7da0668cea2afd1364,39,43),(0xfb2448f6ef6ed02e3215ab,39,47),(0x1f247c27cc464e78ed0ebb,39,48),(0x205b9ea73d542ba9f0b5a9,39,50),(0x123728201e4d1542e273dde,39,51),(0x847c71179de5eeb0623ead,39,52),(0x1c0ebbd489b163c900914f6,39,55),(0x1776282c0c2f97a9de7b15f,39,58),(0x39d8063c69a744eecdaa8f,39,61),(0x77a30fe063ea898bb13a50,40,47),(0x3a4b696c086bdef96efe8b,40,53),(0x2eadb9a63dd1126cbfb705,40,57),(0x1043d3d3166232df369b3a,40,61),(0x22c70ba8e04632b880c5be,40,62),(0x16444b94166cbb0e4787523,41,43),(0x14bfb6a7ddb9abc580e6aa3,41,47),(0x6e8804906c6059794c916a,41,48),(0xbcdab38a900a1828ff2633,41,55),(0xa43e1c888ece4f24c38950,42,43),(0x17320557c93b128654b369,42,50),(0x1cddcdd73c7e55b68388312,42,54),(0x4d9b3d4bf2a1832d0a63c8e,43,43),(0x46281aecd93bec66b058faf,46,46),(0xc4b86e4a88204c374a7391d,46,55),(0x1b1746b21fdd88a7d55dace,46,61),(0x4a890cbcbb45019db58817a,50,58),(0x82cb0fb81f1ca6dcbba0510,50,59),(0x49639c24fbf31849d27421b,54,54),(0xf34a4d3ab0b6d0a7775123,57,61),(0x30f51611bc42dca38fb6ce0,59,59)]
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
theorem conclusion : AffineWireTree.Solves t14171 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14171

namespace W113Vega13.C00.N14172
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14172
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14172.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x12d7d7cb7b33b91d14ae,0x110101020011,[.raw 2 0x35ddff5 17 0x1e3601293c240a210c1d550b0138020304]⟩,⟨2,0xb69dc6355e34fe2ee0,0x1001010110002,[.raw 2 0x1f775ff 8 0x13102013a020304]⟩,⟨2,0x4821db6c7aec0e327d8,0x1001010111002,[.raw 2 0x1f7757f 8 0x131020304013a02]⟩,⟨2,0x833a1931b1aa70ab3e2,0x110101000211,[.raw 2 0x35ddff5 8 0x13a020138020304]⟩,⟨2,0xaa2ef9115a3f95b1e00,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13e02012d020304]⟩,⟨2,0xc456eb9e543c020814,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13e020304012d02]⟩,⟨2,0x9366b4e9ec142c46de,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x48489d834c304d45ae6,0x111021000011,[.raw 2 0x357dff5 10 0x1390201380224020306]⟩,⟨2,0x1d3481a04fe9694110e,0x1000102111100,[.raw 2 0x1fdf55f 10 0x13e013d013206013902]⟩,⟨2,0x33c045385ac77ef7134,0x1001010111200,[.raw 2 0x1f7757f 8 0x138020304013a02]⟩,⟨2,0x3b13450ee08ca533f54,0x120001010011,[.raw 2 0x37fddf5 35 0x13602193d7d3c01e137323501e134642f322e4b2b062804270182181416461404bf1b]⟩,⟨2,0xc95ccf2bb72441d6432,0x2110010000111,[.raw 2 0x35f7fd5 8 0x13b02013e020304]⟩,⟨2,0x11e51d447d6ccee455c,0x2110010001111,[.raw 2 0x35f7f55 8 0x13b020304013e02]⟩,⟨2,0x23e33c9328544cccff6,0x1120010000111,[.raw 2 0x17f7fd5 12 0x13b02013e013c0135020308]⟩,⟨2,0xb503721c8b8afcdde2,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1380224020306013902]⟩,⟨2,0x2ab3713bcbdc4a1b8b6,0x1001001210011,[.raw 2 0x1f7ddf5 14 0x13501330130022408013c020304]⟩,⟨2,0x91a420d1268811f99c,0x2100101111000,[.raw 2 0x37dd57f 10 0x1300224020306013402]⟩,⟨2,0x263c3fa50568131e2a2,0x1001010200111,[.raw 2 0x1f77fd5 14 0x13302013c01350130022402030a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14172.length) := [(0xbb373d7167422ed5740,16,34),(0x11af71dcc476100dcdca,16,47),(0xe264d75c5e58f5496c4,16,54),(0x1bbf80d0740ceed38538,16,55),(0x139482d640fc299a0f94,17,48),(0x74cae3d2dde265a7078,18,53),(0x233d999156c62f9e6ca4,18,54),(0x124d91561dd07044532c,19,34),(0x7831a0ed9699089d9e8,19,53),(0x42903841b2647af7cf0,19,54),(0x429bd6665738ebde7ec,21,57),(0x6a52723dcad9d71fcdc,22,47),(0x2e9b56e59244cb92358,22,48),(0x2d85a59bf15c0d1fc850,22,54),(0x19f2da3b402979556cfc,24,55),(0x4de682548e749c07e04,24,58),(0x2d05478c45dbfe84e92,24,61),(0xd8348eb415f19193ce0,25,43),(0xf0f1ca171b69df2f494,26,48),(0xb6accfbd0891ac2c90,29,39),(0x6085d50758d1b4c19fc,29,43),(0x11a992cab52af9a7c492,29,48),(0x9a25f991be4b293452a,29,52),(0x362d0773af8d9094eab6,29,54),(0x15052baadb298c9e0b98,29,60),(0x1aec53d378e6b2295b68,29,61),(0x7b397d312c159275a3a,31,43),(0x4f647c675fb8e52dcd6,31,53),(0x5341f57eb590d7a3404,31,54),(0xb5008c024720a98e8f0,33,54),(0x14eb8bb34289b0ef39c,34,41),(0x330e4ed6e8da19b2ccc4,34,43),(0x88ba1f18d168b839e96,34,48),(0x4e30c91c71eff4e72a24,34,59),(0x4321158d11c8c3066c70,35,47),(0x2e691e582fe7a4a518f0,35,57),(0x83b83645e266b516e142,36,43),(0x85a27cb511c3f5659198,36,53),(0x4fbc8cddd3c5ca894aba,36,55),(0x2bc66899a0a73cf51a0e,36,60),(0x6ebec461b9ac2844c064,36,62),(0xb3a82ff66e42f0aac7,39,47),(0x323aa4b0c0dcc63eaa,39,48),(0x29ee97425f64c0a045d,39,51),(0x11e1871f79cd30aa2ba,39,52),(0x99a90dfbd3646d3d94,39,53),(0x19fba46095c1f3c1e91,39,54),(0xc3041c8bcd7226cb7c,39,57),(0x417a05986ee4d897a9c,39,58),(0x10dc39ffcf660734f59,39,59),(0x6fdfa510a8de3ec378,42,54),(0x116b06e2502b2c19ca3c,43,51),(0x306e70dca74263feefd7,43,57),(0x105b6bc61740065c111,46,47),(0x170271240133ea54b933,46,55),(0x9026338550b5f9d19a6,46,59),(0x2d43ef50b9ee7b09ee6,46,61),(0x926eeb739ec9ae0bb18,47,48),(0x3dc20956fbebb1a32fe8,47,49),(0x278f6d484f945e91b78,48,48),(0xc5484ae22af0cba72ca,48,50),(0x39c041a059659b4b00d8,48,51),(0x7a9023c5b1d7fdfb33a,48,59),(0x25bf8f8e853c5eb353e4,51,53),(0x2d6e3b9c131cb4bd8961,53,57),(0x609630363babaa1e25a,53,59),(0x45237cc280baa88470d9,54,54),(0x5e7628874bff3989e6b8,54,58),(0x15e60a893656a3a1998c,54,59),(0x3b65a1e38c41c88332d8,55,57),(0xed00c6ee88b0caa68c7,57,61),(0x45448f21ba64d73504d1,59,59),(0x2564921696aa96cfbdb3,60,60),(0x2a0e2ebdaef6e3927838,62,62)]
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
theorem conclusion : AffineWireTree.Solves t14172 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14172

namespace W113Vega13.C00.N14173
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14173
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14173.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x831e3c9,0x110101001112,[.raw 2 0x35ddf57 8 0x13a020304013102]⟩,⟨2,0x27d8cd1,0x110101000211,[.raw 2 0x35ddff5 8 0x13a020138020304]⟩,⟨2,0xb4a034,0x1001010110002,[.raw 2 0x1f775ff 8 0x13102013a020304]⟩,⟨2,0x3ce0215,0x1001010111002,[.raw 2 0x1f7757f 8 0x131020304013a02]⟩,⟨2,0x8936f29,0x110101020011,[.raw 2 0x35ddff5 17 0x1e3601293c240a210c1d550b0138020304]⟩,⟨2,0xbf1b6aa,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x168c05e,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1380224020306013902]⟩,⟨2,0x259f873,0x111021000011,[.raw 2 0x357dff5 10 0x1390201380224020306]⟩,⟨2,0x31e1791,0x2100101111000,[.raw 2 0x37dd57f 10 0x1300224020306013402]⟩,⟨2,0x73cdde5,0x1001001210011,[.raw 2 0x1f7ddf5 14 0x13501330130022408013c020304]⟩,⟨2,0x332e0a3,0x2011010000111,[.raw 2 0x3d77fd5 10 0x1340201300224020306]⟩,⟨2,0x6930261,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13402012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14173.length) := [(0x71c05,0,0),(0xe38e8,0,1),(0xe3a45,0,2),(0xe3811,0,3),(0xe34f2,0,4),(0xe3514,0,5),(0xe3799,0,6),(0xe3864,0,7),(0xe3a99,0,8),(0xe3648,0,9),(0xe3a6a,0,10),(0xe3565,0,11),(0xe332f,0,12),(0x71caa,1,1),(0xe399b,1,2),(0xe37cd,1,3),(0xe3562,1,4),(0xe379a,1,5),(0xe33c9,1,6),(0xe39d8,1,7),(0xe3a13,1,8),(0xe35e0,1,9),(0xe3910,1,10),(0xe3439,1,11),(0xe3533,1,12),(0x71d74,2,2),(0xe3898,2,3),(0xe3449,2,4),(0xe378f,2,5),(0xe3162,2,6),(0xe3bd3,2,7),(0xe3996,2,8),(0xe3471,2,9),(0xe3a27,2,10),(0xe3458,2,11),(0xe34d8,2,12),(0x71d51,3,3),(0xe3685,3,4),(0xe3456,3,5),(0xe3963,3,6),(0xe372b,3,7),(0xe38de,3,8),(0xe3637,3,9),(0xe3a27,3,10),(0xe3816,3,11),(0xe34ce,3,12),(0x4ab5b6d9,3,34),(0x945b713f,3,43),(0x545f0d82,3,46),(0x142a60be2,3,47),(0xe8833dc,3,48),(0x10048215,3,55),(0x9acc3fc,3,57),(0x396a7d6f,3,60),(0x71d16,4,4),(0xe38c2,4,5),(0xe3b11,4,6),(0xe34c2,4,7),(0xe365b,4,8),(0xe392a,4,9),(0xe34d4,4,10),(0xe3a53,4,11),(0xe3a3f,4,12),(0x71cac,5,5),(0xe3747,5,6),(0xe35b4,5,7),(0xe3763,5,8),(0xe39f8,5,9),(0xe3454,5,10),(0xe36ab,5,11),(0xe3a81,5,12),(0x71ee6,6,6),(0xe3511,6,7),(0xe33a8,6,8),(0xe3813,6,9),(0xe36d5,6,10),(0xe3d68,6,11),(0xe38ec,6,12),(0x71c79,7,7),(0xe395f,7,8),(0xe3716,7,9),(0xe398e,7,10),(0xe3419,7,11),(0xe34cf,7,12),(0x719ce,8,8),(0xe37d5,8,9),(0xe371f,8,10),(0xe35ca,8,11),(0xe3af2,8,12),(0x71c02,9,9),(0xe35e6,9,10),(0xe383d,9,11),(0xe385f,9,12),(0x71d67,10,10),(0xe36f7,10,11),(0xe351d,10,12),(0x71e56,11,11),(0xe37da,11,12),(0x71b8c,12,12),(0xa3c03fa,14,54),(0x98111be,17,54),(0xb2fb4c3,18,54),(0x5523495,19,54),(0x37de737,21,54),(0x2315de,24,39),(0xbbf5ee0,24,48),(0x3829939,24,55),(0x7335b31,25,48),(0xd89dc6a,25,54),(0xef6b1b3,25,61),(0x8e40673,26,48),(0x104cf2,29,39),(0x17dfe45,29,48),(0x6f3c499,29,54),(0x8759b45,31,46),(0x241f3018,31,48),(0x4f08d336,34,46),(0x24559cd7,34,49),(0xe82daeb,35,47),(0x44abfd9a,36,46),(0x80d69a0c,36,53),(0xa7c5a,39,47),(0xd5fe76,39,53),(0x3202c4e5,43,47),(0x283f82f,43,48),(0xb8202f7,43,49),(0x35b38b49,43,54),(0x30cf1d27,43,57),(0x56d150b,43,59),(0x4619c2a6,44,46),(0x2d2d422,44,61),(0xea49976,46,47),(0x3219c37,46,55),(0x1774e789,46,60),(0xcd10aab,47,49),(0x3191a083,47,56),(0x32a4f3b6,47,61),(0x340750e8,48,49),(0x105a7e1b,48,53),(0x3e55c19,48,54),(0x425d4e2f,48,57),(0x12eed9ea,48,61),(0x3ca6064,49,55),(0x13a3b9c1,49,61),(0x15480afb,50,57),(0x10ccab7f,51,54),(0x2a819743,51,61),(0x394b346f,52,54),(0xf11f8d5,52,57),(0x1c5e0036,52,59),(0x408466be,53,54),(0xbac482f,53,59),(0x206edfd,53,61),(0x295171e4,54,58),(0x6552ab39,55,61),(0x35e4e3c,56,59),(0xfd2e244,57,58),(0x2de141a,57,59),(0xa09e033,58,61),(0xb4c268a,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1de76d,![30,10,-3,-40,-22,-4,7,28,-27,33,-2,-31,5]),(0x54e4ce8,![1,-4,-3,-1,1,2,-1,1,3,0,2,-1,-4]),(0xb6a6f,![10,-3,-1,23,17,31,-40,-5,-34,-15,9,8,2]),(0x9a515,![11,5,-25,40,11,-8,12,-8,12,-1,-4,-15,7]),(0xdcff5,![31,24,38,26,-35,-31,-23,29,13,-23,40,-23,-37]),(0x51f03,![17,-18,-40,15,9,28,-24,28,7,-30,2,12,-3]),(0x290300a,![2,1,0,0,0,0,-1,1,-4,1,-1,0,3]),(0xefbc8,![22,9,0,5,-2,-3,-7,9,-40,9,-8,4,32]),(0x5750b,![9,9,-40,-11,22,4,15,-11,10,22,-20,-33,7]),(0x4d153,![1,-17,-20,15,10,-16,40,-12,-14,0,8,31,-6])]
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
theorem conclusion : AffineWireTree.Solves t14173 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14173

namespace W113Vega13.C00.N14174
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14174
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14174.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xdc1ccbf95123a4,0x110101000211,[.raw 2 0x35ddff5 8 0x13a020138020304]⟩,⟨2,0xf97991eccaef30,0x1001010110002,[.raw 2 0x1f775ff 8 0x13102013a020304]⟩,⟨2,0x16334d3436480b8,0x1001010111200,[.raw 2 0x1f7757f 8 0x138020304013a02]⟩,⟨2,0xf25399c6aa95a8,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13b020c04012d02]⟩,⟨2,0x2bb280f7745ca44,0x1102111000,[.raw 2 0x3f5f57f 8 0x13b02012d020c04]⟩,⟨2,0x42fe8b92aeddc0,0x110012001111,[.raw 2 0x35f7f55 14 0x12d020304013b01340130022408]⟩,⟨2,0xb10118602c1a5c,0x1001102110000,[.raw 2 0x1f5f5ff 14 0x13b01340130022408012d020304]⟩,⟨2,0x20297347d04bfc,0x2101111000,[.raw 2 0x3fdd57f 8 0x13b020134020b04]⟩,⟨2,0x6e6e2558cc7684,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013b02]⟩,⟨2,0x346f6c6d969d4ec,0x110101020011,[.raw 2 0x35ddff5 17 0x1e3601293c240a210c1d550b0138020304]⟩,⟨2,0x59641902b9a528,0x102101111000,[.raw 2 0x37dd57f 8 0x13b020b04013402]⟩,⟨2,0x1250c18c906cd4,0x2100101111000,[.raw 2 0x37dd57f 10 0x1300224020306013402]⟩,⟨2,0xe935321a6cb788,0x111001020011,[.raw 2 0x357dff5 12 0x13602090401380224020306]⟩,⟨2,0x1d0c45e8de55d44,0x111021000011,[.raw 2 0x357dff5 10 0x1390201380224020306]⟩,⟨2,0xa80fb81283e868,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1380224020306013902]⟩,⟨2,0x4332f68d48aca4,0x1110010200111,[.raw 2 0x15f7fd5 10 0x12d0222020c06013b02]⟩,⟨2,0x336d919974c920,0x1112010000111,[.raw 2 0x15f7fd5 8 0x134020b04013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14174.length) := [(0x1b23e35d724bfef0,3,3),(0x17dbe74df3ca2cec,3,47),(0x29c7d92e1e81bc0,14,48),(0x44491fae0a41b6c,14,54),(0x5ae015099a21310,16,34),(0x37e84e27a325308,16,47),(0x63a6770de5055c2,16,54),(0xf03250e7cdd95c,16,55),(0x3b8573a0463e72c,17,48),(0xa0402a656d1dd70,18,54),(0x1b30467e6f0f026,19,54),(0x88f72d3a77df368,20,36),(0x29627ed69b54d54,22,54),(0x546ef9da369d2b0,24,48),(0x1672df1acfd90d8,24,49),(0x273e95e0d19ed88,24,55),(0x160978a1497c9c0,25,34),(0x14ab99190ac0d60,26,48),(0x109959245920c350,29,35),(0xdc9b6b896b306a0,29,36),(0x497b8a7c88453e0,29,43),(0x143209d68093a34,29,48),(0x6a0b6974027dea6,29,54),(0x3dabc6c84beb2a8,29,55),(0x320104fef681fd8,30,34),(0x8da8ef46de49e8,31,54),(0x25778bbf85fb5938,34,35),(0x42151abdc6fe178,34,46),(0x5b1f2f339203c4,34,50),(0x1fcf5c7890b8c960,34,59),(0x4f366a1667d710,35,39),(0x1ea334b82cd66c78,35,47),(0x4f200c9b8d5dd0,36,40),(0x1ba7a8e2f3873c68,36,46),(0x1b0fe38eb94e0d08,36,52),(0x26a82cda034715ac,36,55),(0x5ba89515bafe60,39,43),(0x509fb35871502e,39,48),(0x4c3ae617a5335c,39,51),(0xd13e5bbba16f04,39,54),(0x2b171a391b25de,39,55),(0xeebf6a4ebf330,39,59),(0x24d1d34c649d272,43,43),(0x113de0b7c3202e2,43,47),(0x65801d96a6a2252,43,57),(0x537f2ad276e0326,43,59),(0x152548160811e90,44,52),(0x6781dffe80d9c40,45,52),(0x702e4d114a3d968,46,47),(0x2891c344e8dff20,46,51),(0x2891c344e8dff20,46,55),(0x1c9344f40ec52d2,46,58),(0x998ffe8bfeacaaa,47,49),(0x7e6e5ef8c9c8b50,47,50),(0xa5080838b2e68ca,47,56),(0x6e1ca2faa83a23e,47,59),(0x10a4ed00945b464,48,48),(0x2be15eac91ae43a,48,51),(0x10740b2874845bf8,48,52),(0x181e31e267a6ef8,48,57),(0x574c9de11f11796,48,59),(0x70a323cfe2f903a,49,49),(0x10ab8efaaade743,50,54),(0x5f8e5d6b2c905aa,51,52),(0x5f33609470ba8fe,51,57),(0xa646e3ff99a1292,52,52),(0x79a322f553fadf6,52,54),(0x2f6396b17361e38,52,58),(0x5f0d8d432709605,53,54),(0x133e22d52f6e61f3,54,54),(0xaeaac0a97751ff,54,58),(0xa45868cd685faf0,55,57),(0x5ebb248de71d4e4,56,58),(0x569cabe585d8a0e,57,58),(0x8ccb0c81897f386,59,59)]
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
theorem conclusion : AffineWireTree.Solves t14174 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14174

namespace W113Vega13.C00.N14180
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14180
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14180.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x4ad0e66e03f58e0eee,0x2001001010011,[.raw 2 0x3f7ddf5 12 0x13b020136012e012d022208]⟩,⟨2,0x294997ef1ecf0cf0c6,0x1001002010011,[.raw 2 0x1f7fdf5 21 0x13b02053805370a360a31052e052d0420061e1411]⟩,⟨2,0x6c2c3b5b66b2c567a,0x1001010210001,[.raw 2 0x1f77dfd 12 0x13102013901370130020108]⟩,⟨2,0x8fdb48a65d2283f976,0x1001010110002,[.raw 2 0x1f775ff 8 0x131020137020104]⟩,⟨2,0x28b1e22eba8b96b23e,0x1001001010012,[.raw 2 0x1f7ddf7 21 0x13b0205380f370a311e22041f021e0218020f1411]⟩,⟨2,0x365d2a80ee5a97f25e,0x1101001010021,[.raw 2 0x177ddfd 8 0x13b020b04013902]⟩,⟨2,0x2dc87b8f2f50d86ba8,0x111011000021,[.raw 2 0x3575ffd 6 0x13802013202]⟩,⟨2,0xea9f672910bd9a2d8,0x1101001210001,[.raw 2 0x177ddfd 34 0x1fa3b02f73a4b374b3101c8307d2d01af2c082a07281e201e19141505bc19013902]⟩,⟨2,0x15d6a369c44054df38,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d02013601350130022408]⟩,⟨2,0x48f13e176bb85b65e4,0x1000100111102,[.raw 2 0x1fdf55f 10 0x1370132013106013802]⟩,⟨2,0x16dd8d0848e6b027d6,0x110101201110,[.raw 2 0x35ddf57 12 0x13901370130020108013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14180.length) := [(0x4ccaf47cdcc0a36026,13,48),(0x1245f7eccaa8369ae9e,13,55),(0x1c5f1d8f4ffd5e86d20,15,34),(0x3d7dffed0fc060cca0,15,46),(0xab36588b2d6998518c,15,52),(0x49c96847f0d2a14a2e,15,55),(0x996f4bd5c81ed7b9d0,15,58),(0x6496b4f6f54c088b6a,16,52),(0x28830fe939ce10334c,17,50),(0x96f7fd6f117f5da2a,17,59),(0x1b98710789bdb4590c,18,24),(0x25f8e85842b8700ff8,20,24),(0x39bb6fca27ff542dc,20,33),(0xe6cb973ff2479f3ee,20,45),(0x7cd66ce514bc5c3d0e,20,50),(0x111c163c552d873360,21,29),(0x2d11d4b16dee075d66,21,49),(0x3d73baf80413d88454,21,53),(0x4cfcac6dcab09fcbd8,21,59),(0x21af4de28fcf39a3e0,22,24),(0x14329b1776b19f6e80,22,50),(0xbde1544d12767a9e4,22,57),(0x593711fa443ded601c,23,24),(0x413ffaaad6b46fcc,23,29),(0xcf685a8dcbb9e47adc,23,34),(0x21b1e12a9154c3018c,24,24),(0x284227ad87560f560,24,28),(0x7acde1726a19c8db58,24,32),(0xbc97c6b51dcc342b8,24,42),(0x793f5cfaf191dd02,24,47),(0x99e45183de52d4ef02,24,55),(0x23a04dd8de85718bc0,25,29),(0x87bea2f230315c1470,25,34),(0x62e6400a821cb428f0,25,48),(0x1acf5f2ffaf32251c0,25,53),(0x18ada30215cc39d1dcc,26,34),(0x43d242a39ecb332b5e,26,52),(0x15b1b70761bf90fd2a,26,54),(0x132057a8f088f790ab6,26,55),(0x1dd35fb5516c24f762e,26,59),(0x45cc0761e917bcf1bc,27,57),(0x67d70310223bcb287a,28,44),(0x1357a57595d5a23834,29,31),(0x20e43409b15a96b08,29,39),(0xa6eadf7806f36b876,29,43),(0x56a13efe51327c170e,29,46),(0xf6ec5b985285382368,29,55),(0x130ab53a293c197c5a2,29,59),(0x4aecc2fb42c6efdeb4,31,54),(0x8fedd27be7aa55d12a,32,44),(0x1b88e0a3c2707f4f6c,32,46),(0x21ed568983adba7096,32,48),(0x2ec39f7067dc0df8a4,32,50),(0x633dfedd26898d798,32,53),(0x116f6587c0e9164190,32,58),(0xdcbfd3cad6a60f65a,32,59),(0x8948158a0dab5d0a78,33,46),(0x1de0004282e8899b0c,33,47),(0x1b1a43cbb41ebb44d4,33,48),(0x5546868aa2e321e7b4,33,54),(0xffc9d7c3311bd71bc4,33,55),(0x3b5c540a3ae0d15e98,34,38),(0x2df27df03f94bc0d7c,34,41),(0xd3ad7e0f1b1bc5bc,38,49),(0x8874f42085a53a22c,38,53),(0x1c9ebc7268642f5153,38,59),(0x70817c7522c7bc506,39,45),(0x96bd7428296ee42e1,39,53),(0xd6f55cdfaa142e463,39,57),(0xd41e7b47cc6a9ba7d,40,49),(0x149eb0fbd333c4c61c,40,53),(0xb1c1477f41dacf5e0,41,59),(0x7240637f7a4a86db8,42,45),(0x1d05098055af7c4b2,42,57),(0x7ce0e505a376bf975,45,47),(0x3ed81dab239d443a13,50,50),(0x4efd28643d2152f4fe,50,52),(0x1ef2a6db47ac6b7fba,50,55),(0x1b2ac5ca71ae006e94c,50,58),(0x16ffb244117a6f4f1c,55,57)]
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
theorem conclusion : AffineWireTree.Solves t14180 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14180

namespace W113Vega13.C00.N14183
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14183
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14183.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x81f05c68229ebf676be0,0x1001010110002,[.raw 2 0x1f775ff 10 0x1310201380137013206]⟩,⟨2,0x654af98c65a78e6b1790,0x1001010210001,[.raw 2 0x1f77dfd 14 0x13102013901380137013201300a]⟩,⟨2,0x12e00e165c34de61573f2,0x1001010201110,[.raw 2 0x1f77f57 27 0x13d020538233728310530052b01295a2446230a221020101d4b17]⟩,⟨2,0xdeb20aca281661261640,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13c022404013802]⟩,⟨2,0x76f926fb782c11e15c08,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13601350130022408012d02]⟩,⟨2,0x776dd10a29b92da1db3e,0x110101210001,[.raw 2 0x35dddfd 27 0x538233728310530052b01295a2446230a221020101d4b17013d02]⟩,⟨2,0x80220674f569c12e3982,0x111021000011,[.raw 2 0x357dff5 8 0x13802013c022404]⟩,⟨2,0x17b8ad111b6849ee15a0,0x110101201110,[.raw 2 0x35ddf57 14 0x13901380137013201300a013102]⟩,⟨2,0x534b6d89f9f31ec01f22,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13402012c020304]⟩,⟨2,0x6bd9d7455820f712a7e,0x1001001210011,[.raw 2 0x1f7ddf5 12 0x13501330130022408013b02]⟩,⟨2,0x387aa9a62668d49eb75e,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14183.length) := [(0x179f5f5e3c2d63435740c,13,36),(0xfce2732ad342928b99c8,13,48),(0x706f4f46be6e0aa406bc,13,50),(0x28830bddb1e27e7fd2c4,13,55),(0x125d28d9bb91898014974,15,36),(0xa614880d00c0d3414224,15,55),(0x257016feabfab12f8ba8,21,29),(0x8ead7e710122ad90ad6,21,49),(0x1c4e7cdb10ed84af47050,22,46),(0x2f7a4ef441c06c2c20e86,22,49),(0x4d4f11b12cfba14432b0,23,46),(0x3498b831cbee0a519b9ac,24,34),(0x57e7240684e09062a3f2c,24,36),(0x7b50c24e75bfaa12520c,24,43),(0x298ab3ecf232d66d5592,24,46),(0x1edcaa6b66867ff66b156,24,53),(0x1b857cae6c0d59187877e,24,61),(0x40d213f10a01cf0a6f2a,25,49),(0x1272eb263cf4ae4332be,25,52),(0x16e513b16403f4e792518,26,36),(0x57157cdf945f3d07b0bc,26,46),(0x131c5a3f07d62c4056f0a,26,48),(0x380d219fa6db9c56e472,26,50),(0x18abece20bc9cc526a9a,28,48),(0xf359cb34056b6e473c78,28,49),(0x18cffa720aceb158ba80,29,35),(0x2182d5ada91021452d2,29,42),(0xa75399f6e1e96578cc08,29,43),(0x15273ea688cf572d8c49e,29,48),(0x739b80994149e938fec6,29,50),(0x532c231ad63470f786c6,29,51),(0x8791efcd9f02a1132fe4,29,55),(0x699f38de947f3cefc48,30,48),(0x12233e3c1f56596afbe76,31,52),(0x1a28fe81357fd581a59a0,31,55),(0x5c24113c5e9f72399ac0,32,46),(0x205258427421af69c7676,32,49),(0x98f747e8e97fb5562f86,32,53),(0x346fb59e413cc73c23342,32,55),(0xfd7986715e18540def8c,32,57),(0x2422c0b4f0400fff04c8,32,59),(0x51011f9b3aa5818b8aae4,33,36),(0x33fe56a49c09eeb06f82,33,58),(0x2e702b894645981a62de,34,38),(0xee95c82a4d31c9f60e36,34,44),(0x28310d2ab232e90a5168,35,38),(0x350deb60452489bb82a4,35,49),(0x1725a9a353fa4f794135c,36,38),(0x6f4b6b4c05477da1a412,38,48),(0x7ade15ef03aed882cfc,38,57),(0x1065c4748a6eb6ac7252,39,48),(0x863fe065e4527e3d866,39,53),(0xf4f91298b31422a61ec,39,57),(0x63d871d95e10aa4671c,40,49),(0x1476dac9543a6c549ca4,42,53),(0x57a170a8290cd79f31b,42,56),(0x9ca68264099f39750c13,43,44),(0x52b38d80a22bc1ce700bd,43,45),(0x157502a52c76afc8b58c7,43,56),(0x254cd0793524be50c7aa,44,47),(0x2ac32f1a0084397e7e7c,45,45),(0x2fed79d1bd3d539c6bfa5,45,52),(0x5c91deea1c120bafe6be,45,55),(0x71009c9bfbf0d567fb602,45,58),(0x4e07cc06cc668817ded05,46,53),(0x351a1640958d9967e6180,46,55),(0x537bad6238c2cb7b79af6,46,58),(0xd0d1499a90761ff84c54,46,61),(0x9bb71e57e9ac15971bc36,47,49),(0xacc21ffa47d007e8f019,47,53),(0x53ad82f491b23a1ff978e,49,55),(0xa9f523d98480e3816aed,49,58),(0x4923a50e942428a8ace23,50,50),(0x2051572095ea1a027fc3,50,52),(0x1ad0e2b71fcc481151741,50,58),(0x2bd62d8417da08a0c5b4a,52,61),(0x3456972d343d3b8e6f15,55,56),(0x48645235dcc5786e78ec,57,57),(0xb1480ded0f10e13b2031,57,59),(0x5442302e2cd9c1069327,58,58),(0x3115b9db70e45510cd816,61,61)]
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
theorem conclusion : AffineWireTree.Solves t14183 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14183

namespace W113Vega13.C00.N14184
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14184
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14184.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x22d3f6540a9b974c56582,0x110201010001,[.raw 2 0x35fddfd 10 0x13d0201380136013206]⟩,⟨2,0x8944b59ee9de927eec98c,0x120101010001,[.raw 2 0x37dddfd 12 0x13d02013901340130020308]⟩,⟨2,0x2ae53c96837b4fe4ba8a6,0x1001010110002,[.raw 2 0x1f775ff 10 0x1310201380137013206]⟩,⟨2,0x5a028acb299d1b966e1f4,0x1001010210001,[.raw 2 0x1f77dfd 14 0x13102013901380137013201300a]⟩,⟨2,0x7dd82787a8c37bfa93bde,0x1001010121100,[.raw 2 0x1f7775f 10 0x13c02013d0138013206]⟩,⟨2,0x23f1629c85613b411197a,0x111021000011,[.raw 2 0x357dff5 8 0x13802013c022404]⟩,⟨2,0x1b17f51d37459773434ca,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13c022404013802]⟩,⟨2,0x563809f39bfc78bc35c60,0x110101001112,[.raw 2 0x35ddf57 10 0x1380137013206013102]⟩,⟨2,0x47a6439a767925869ac0,0x110121000011,[.raw 2 0x35ddff5 8 0x138022404013c02]⟩,⟨2,0x19324bf961a00c63c4cce,0x120101011001,[.raw 2 0x37ddd7d 12 0x13d02030401390134013006]⟩,⟨2,0x374a6d849c10e9321b150,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13601350130022408012d02]⟩,⟨2,0xceb7ab0a8d53688b91fe,0x110110201100,[.raw 2 0x35d7f5f 12 0x13b02013501330130022408]⟩,⟨2,0x1ed1ebd9e5a60e389628,0x1000100111102,[.raw 2 0x1fdf55f 10 0x1370132013106013802]⟩,⟨2,0x1ce8f5f2e6240317da6d8,0x10110201110,[.raw 2 0x3dd7f57 25 0x139020a3d0f3a053705330f30052c041902150212020e2315]⟩,⟨2,0x1d9b659ebec130bb02d56,0x1001001210011,[.raw 2 0x1f7ddf5 12 0x13501330130022408013b02]⟩,⟨2,0x7a863ba2cb599796a1e6,0x1101001210001,[.raw 2 0x177ddfd 25 0xa3d0f3a053705330f30052c041902150212020e2315013902]⟩,⟨2,0x1408e9d048bce42b56c4e,0x1121001010001,[.raw 2 0x177ddfd 32 0x7d3d053c3c3a053823373c350182341e31018230412e0126160e01fa19013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14184.length) := [(0x399583b27fb08cbfff5a6,13,43),(0x50be9127fc0645e264c4c,13,48),(0xa9d74f24270ec7cea0170,13,50),(0x837de63ef3c139bfe1bc,13,51),(0xb9b411028c6d66e9c6392,13,55),(0x1b77f430c32f2a127121e,13,58),(0x1109388c5e665cd6adcc0,14,14),(0x55b312f452de28b3c1d24,14,31),(0x20680a8790aeffa8515c,14,50),(0x19bc5d7e58ea3ffcf1d0c,15,36),(0x103b909fde821459b3841e,15,58),(0xccaab670ffd01f2babc66,16,55),(0x27051470993a3079ce300,18,48),(0x128ee9b9f14875eb81ed9c,19,48),(0xb4d7434b3a92059df5db8,19,53),(0x390fa1335106a90707128,20,36),(0x253a0aa2406c24c6af0b6,21,56),(0x5411a4a6fbd430e0a4cbc,22,43),(0x2c97f45fec03df70e0328,22,46),(0x759d73b00696e7698b25c,22,49),(0x3857510a10c3ab9e453ea,22,58),(0x3b8571deb66e83f7157be,23,48),(0x49af701eaf3797e97f554,24,35),(0x132a9d14c3165c7f84151c,24,36),(0x71de6b98dede60c7a024,24,39),(0x3d11f57f5dd18755b8e00,24,48),(0xc9af37bd3bbe7500cc9ec,24,55),(0x2feb07deebd1ca6f20398,25,43),(0x9a296ec0af75bf72613f6,25,49),(0x5f01b04fce030bb7acb12,25,58),(0xa1659215df6214e4426a,26,43),(0xb5249ddaf6d7b4a94d790,26,48),(0x241acda7cff479bdc2e0c,26,58),(0x11b45cd10b0e06f74ba9fa,27,48),(0x11ac02b9bc03fa3afffdc,29,29),(0x1e45b09bb32c0a9cc46784,29,36),(0x22b29b95664d70244c2a,29,39),(0x1ae10d9d3c4921a87cff6,29,44),(0x44f148395216cdbb7868c,29,48),(0x6228e5ed75b0e0148449e,29,55),(0x17a59eebb811fac99b0fc,29,61),(0x469ee63038ce7c40703c,31,33),(0x4d44876ce4b87615b2c60,31,45),(0x1df6580e257df19b88b76,31,50),(0x1aa5cd5c80b2b22f5dd50,31,52),(0x12cd7f70c95b57a6a42390,32,36),(0x521c96953948453a88248,33,50),(0x764fc613167eb3572229c,33,55),(0x2fbfa571c577ac034dc0e,36,38),(0xfd9cc4028972e184a42f,38,48),(0x22a75c608a1ec3bfc7f,39,39),(0x11a578e48fcc935098d33,39,46),(0x1f04fcb70beedecd7f023,39,48),(0x19030abe94b365bea2557,39,52),(0xa83684e59aa60edda81d,39,56),(0x47a39539a8b2ee721b1a4,39,57),(0x9a439f53afdb5eaa98c,39,61),(0x8939c336014801b42219,41,48),(0x1ef058629cab6128c30,42,53),(0xc3e76d47966f1da1c5c81,43,56),(0xd017edaed607e699a0667,45,54),(0x126f09d994317a31e7010f,45,58),(0x148a3729f3adbf689fa0a1,46,47),(0x3304384c6f311bee4dd1c,46,50),(0xaacb1e3634071a58df3db,46,55),(0xc3157a71a4cff0c7b41d0,46,58),(0xe8be9857aea5451407991,49,49),(0x182bc02b80c3e4d246ab6,49,58),(0x19bcf0df6ca020c641c0db,50,50),(0x166e5e0b6558c16fe51406,51,52),(0xab7dd69d37056cb96af4a,51,60),(0x2323953978af164da5de6c,53,61),(0x190b081b0783436a8edbf2,54,57),(0x212c20c579c988657bb97f,54,60),(0x2aee554daa6b7232e0bd09,55,60)]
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
theorem conclusion : AffineWireTree.Solves t14184 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14184

namespace W113Vega13.C00.N14185
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14185
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14185.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x5ee49b08488e4c25c84fa68,0x110201000011,[.raw 2 0x35fdff5 22 0x13c02012a01290128012701261421141a461801af11]⟩,⟨2,0x26c9acd413c962c690d6d8c,0x110101000012,[.raw 2 0x35ddff7 28 0x13c02053a463705354631052e0a2d02261423321a0c18020e019117]⟩,⟨2,0x1bf27e6be106850d129b90e,0x1001010110002,[.raw 2 0x1f775ff 8 0x131020137020104]⟩,⟨2,0x2f6bd885db66af9169c0d1a,0x1001010210001,[.raw 2 0x1f77dfd 32 0x13102503c283a1e390f372835323328321e2c06273c2316211e20141e01d71b]⟩,⟨2,0xfa39e7d47a033ba7e5107c,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013c02]⟩,⟨2,0x2c832e7aad653b3a7e68ec,0x110101001112,[.raw 2 0x35ddf57 8 0x137020104013102]⟩,⟨2,0x1de8d8bbb61ba356174c3e2,0x110201010011,[.raw 2 0x35fddf5 8 0x13c020404013602]⟩,⟨2,0x49fb467875582cea5ff76,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d02013601350130022408]⟩,⟨2,0x528c5305222ce36df14632,0x1101001210001,[.raw 2 0x177ddfd 29 0x53c283a283728314b30052c012a0c210e1902150213020e7819013902]⟩,⟨2,0xdb8a1e42e03c7caab7ef2a,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13601350130022408012d02]⟩,⟨2,0x908f7390c0f401df4df9f8,0x1001001210011,[.raw 2 0x1f7ddf5 31 0x233c0f37283505341e3328320a3137300f2f052c0221161906156e1b013b02]⟩,⟨2,0x100b8109d5f55474ab10366,0x1000100111102,[.raw 2 0x1fdf55f 10 0x1370132013106013802]⟩,⟨2,0xf88d5a2c585040cdd7b4a,0x21001011011,[.raw 2 0x3f7dd75 12 0x13502013b01340130022408]⟩,⟨2,0xf713bbce4a3bb5553eaf28,0x1021001010011,[.raw 2 0x1f7ddf5 23 0x13c02350234013201310130012e012c012b0313013b02]⟩,⟨2,0xf4dbc2ab8e20d28eccc51e,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x407d2d432419f7356390,0x110101211000,[.raw 2 0x35ddd7f 12 0x13b01350130022408013302]⟩,⟨2,0x9f0d3ea0b7d3f006467694,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1c9c4cb817b9b1f9fdb1f2,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13402012c020304]⟩,⟨2,0x799d2a59bcb870f0d6923e,0x1011010001211,[.raw 2 0x1d77f75 8 0x134020304012c02]⟩,⟨2,0x51a80d5556e72ef2e85c18,0x2011010000111,[.raw 2 0x3d77fd5 10 0x1340201300224020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14185.length) := [(0x2928edf99cfec1db7fe3e8,13,22),(0x5f49be2d464dad8f2e4fe8c,13,43),(0x210380913fe34dd5745abae,13,52),(0x7575b8a3148c08e2c48a2d6,13,55),(0x4ef72f4939efd3b11beecfe,13,58),(0x75e33c95456f7d0507e520e,13,60),(0x57129b518d9c744245c4136,14,45),(0x10fb0be6d07f4847fd1bc34,15,22),(0x2ef70963e8a9ed4f55c80,15,39),(0x254b1028b54c9c5ea139b4c,15,46),(0x211b33e10fe2e7e8ba26cae,15,55),(0x2f96f6e979f0ee8f1a3a440,15,60),(0x1c81d9075ff1b4d5a1fc3c2,16,53),(0x3b2aa5f40b2a3aa9bb62c8a,17,46),(0xae92052295ad41995e71d6,17,53),(0x3aaa878447602a84845db1c,18,45),(0x1f1980ec2373f85968300b0,18,46),(0x1e6019c8f61c3ab094647a6,18,53),(0x142d17029e8d9a6c5f5b47c,19,45),(0x577458b6d2618204b3edf3c,19,48),(0x5253f8092ebd283ba605b2,21,53),(0x196da44b66ddf84531a5134,22,50),(0xc371b3b5bb6c91e1455860,24,38),(0x3aef5faacb7a87293a6d52,24,39),(0xe889d6ead3c645c7033c,24,40),(0x64b001e5a96614f65229ca2,24,48),(0x915b9ec6ae9dd66dd35a8a,24,54),(0x8012a511893edba66e77b62,24,55),(0x216ac43e597d3064a052874,25,52),(0x44896da4095222e7aff9fe8,25,53),(0xc81010e7e498837233d9d74,26,35),(0x62d467dcf5eb29f0ad2542a,26,45),(0xa586d10926bf9c1b91f6ec4,26,46),(0xd38e58fc54090214675456e,26,48),(0x61d2512f4bbee365227e78c,26,52),(0x1b526d064e59ad5814b9422,26,53),(0x4ce1e3893197999449377e0,26,58),(0x1331c1fbaaac195cad9e166,28,46),(0x7a4b503d3cbb0b8733a,29,39),(0x4d954eac06e9bbbf775bd4a,29,43),(0x3b92cfd21352fe7e7fe6596,29,48),(0xe3dfa22db2fbdf85cd34ce,29,55),(0x1366ba620393beb6dbcfc0,30,53),(0xb24da418a309afd7b04366,30,60),(0x2635c568e57c3d375836854,31,45),(0x7de75dcc5f9de6589f9108,31,53),(0x25baff55609db493b50522c,32,32),(0x35598c6a814802d9e889b5c,33,45),(0x5d7842c5751f7cf031cd792,33,48),(0x1c40f8bbf067d3fbd630150,33,50),(0x5ad71c34e53671d3c3b01c4,33,53),(0x4166359632e292ae6e9698c,33,58),(0xf00b7fc04b4028c28d8227c,33,60),(0xfb9ec49fa5211bab3d987a,35,41),(0x128e5d471f573435c30288,38,46),(0x4e7f3d98f0986377c9a3a8,38,48),(0xccd844b187c1a2f27f2a95,39,45),(0xbf8c842ca080283911e62e,39,46),(0x10632ac99d1e23002d01f09,39,48),(0x14563b78c47726115f325,39,53),(0x6663bb1bc9fe83b272d0a9,39,56),(0xf5243ee500e158443c5507,39,57),(0x1d705175ae3b9c0ec32335,39,59),(0xa77f430a84f3a3d7fac455,40,49),(0x77415f6e9f7285683ec0f7,41,48),(0x40cacf57dd20429e4ea3c,41,52),(0x8afc363dad82e33d44b50a,41,60),(0x1da6621f8d09b36f122e4d,42,53),(0x42746ee4266bae0af69b26c,45,58),(0x1c159a50e8d4fced9958567,46,58),(0x26284208ff9ae7bb40f9dc3,50,50),(0x19a609aa07810d5fc8a8689,50,58)]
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
theorem conclusion : AffineWireTree.Solves t14185 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14185

namespace W113Vega13.C00.N14188
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14188
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14188.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2c1aab53325dd1df57d1a,0x110201000011,[.raw 2 0x35fdff5 22 0x13c02012a01290128012701261421141a461801af11]⟩,⟨2,0x932ba6e23917400ced68,0x1001010210001,[.raw 2 0x1f77dfd 32 0x13102643c0a3b14390f370a351432142c0627502314220e211e201c1a01a51b]⟩,⟨2,0x197b1b4bb428f87101fe0,0x1001010110002,[.raw 2 0x1f775ff 29 0x13102193c0a3b1e37053505340f320f2d01270a220621061a0a033c19]⟩,⟨2,0x42c6ace5adee2ccb8032,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x13102013a020b020306]⟩,⟨2,0xb1396bd167191ea8ee6,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013c02]⟩,⟨2,0x172e73cdec76a94a2470,0x111012000011,[.raw 2 0x3577ff5 16 0x13802013a013701320131013002030c]⟩,⟨2,0x32eb4a8abc575b5d11cc,0x120101000011,[.raw 2 0x37ddff5 21 0x13c02053805350a34052e142302200618020f0f11]⟩,⟨2,0x676349d8f2f985cb2484,0x1000102111100,[.raw 2 0x1fdf55f 16 0x13a013701320131013002030c013802]⟩,⟨2,0x70f2fc2603f25a998d8e,0x111011000021,[.raw 2 0x3575ffd 6 0x13802013202]⟩,⟨2,0x6563325447d76e7de0aa,0x110101211000,[.raw 2 0x35ddd7f 14 0x13b013a012e022302220a013302]⟩,⟨2,0x3a7f6aeb62d8894d4d6a,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13601350130022408012d02]⟩,⟨2,0x1510a7b55fcd13985702,0x1000100111102,[.raw 2 0x1fdf55f 10 0x1370132013106013802]⟩,⟨2,0x126ae7863996952a6992,0x1000100111120,[.raw 2 0x1fdf55f 6 0x13202013802]⟩,⟨2,0x360b5af23d4dee5bff00,0x1011010001211,[.raw 2 0x1d77f75 8 0x134020304012c02]⟩,⟨2,0x145f13b88ac3b0a6c12,0x100101110200,[.raw 2 0x37dd5ff 8 0x12c020134020304]⟩,⟨2,0x5492f362f21437cfb88c,0x11002011011,[.raw 2 0x3d7fd75 12 0x1350201360130012d022408]⟩,⟨2,0x370d99df14a889f2a6c2,0x2011010000111,[.raw 2 0x3d77fd5 10 0x1340201300224020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14188.length) := [(0x3f3f25e739233b1bb2f0,3,13),(0x561a594efedb70b5d5b0,13,22),(0x241febd6076e5e1d06a8a,13,55),(0x75195dfe295a9f001b23e,13,60),(0x11882a56b39e9ad72e61a,14,45),(0x310bbd547a9e9a06fc3c,14,59),(0xbfc5c8962e5ce2ad5588,15,22),(0xddeeef782b93febb7946,15,55),(0x6069c4fef63ae497701c,16,16),(0x32e1165c93b6372cc494,16,26),(0x6b7f8477181e68f7894e,17,45),(0x3a1a843cb21b394416de,17,48),(0x65b5341bdaaa4d04dcc8,18,45),(0xef0dfe9d973eb9364ac4,18,46),(0xe5d132bc00524aadcbde,20,49),(0x108260cbe6850871c6da,21,46),(0x143b779788237e146e31a,22,45),(0x1b541d019782bc2ed5038,22,46),(0x2f773835f595fc515328,22,53),(0xcb26574ac4146214a4f0,23,34),(0x2a71291ba767f4ea03d8,24,32),(0x3c93c620f85f115a2bd6,24,38),(0x15e90295fd6361bc70fa,24,39),(0x24d236ab3f9b2d810daea,24,49),(0xb056d1f911217897a428,24,54),(0x21571fae73aa11252a81a,24,55),(0x2349f1dffab8a9faa564,24,58),(0x1afb4f3adb3eec70aa73c,25,34),(0x40131f8a9d6a7d1c8810,25,48),(0x19d476da39bf137336092,25,52),(0x4c6538fed46e59150dd0,25,53),(0xe350607039ab626df640,25,60),(0x224f349e637534c98d4d0,26,35),(0x3739bd5a315cf63143a1a,26,46),(0x5d70d41d042e6af1d389e,26,48),(0x313aedeaba1e2a349cf1a,26,52),(0x1b791628d976e2856fd48,26,53),(0x8ab37e95f4fd4bda0274,28,58),(0x38d19ed67f73de4f3c1e,29,45),(0x27f33ef20656f320c988,30,34),(0x155f3400a265a7bbba572,31,52),(0x648f1fcf871aff1eb3ae,31,53),(0x16fe8af9fdca7ee4e68c,32,32),(0x118c407d89cb6163c02d6,32,46),(0x89d2cdb81a234356bed2,32,50),(0x219bc805df76e34785f0,32,57),(0x27d3d459019f0ff7d77fa,33,46),(0x1bdcc3723448743995b02,33,48),(0x1b4831b1d299f8cc0326e,33,50),(0x9f305c0e316ecccc9b78,33,52),(0x13625c89bb2cd8575bfcc,33,55),(0x309a3f2808126168020ec,33,60),(0x2a47d266e11a8b399d24,34,38),(0x96856ab25403ee9c951c,35,41),(0x4ab99666ef434603e00b,38,46),(0x9790e596e227a6664725,38,48),(0x2b319c168f6bac2d8b12,38,58),(0x16f63e7d00ca9613644f,38,60),(0x26ca67d2a73112f582fa,39,46),(0x218f39c3ddcb1b428b6f,39,56),(0x21a2227e8bc4d4227de7,39,58),(0x1617f138f2c6acda2fef,40,46),(0x20f62590be2bb087ac08,40,49),(0x108b7dbeb1d397cf78e,40,53),(0xe03b0b01491962f1f2,40,58),(0x53e8f86c3ecbc1ad4287,41,48),(0x47551f6d53c124fe343,41,49),(0x111e297e89a9baae8381,41,60),(0x396887afb1b342f531f,42,48),(0x184765936eea9108c3d7,42,58),(0x5b21606e34a053ea8b93,44,52),(0x62a15f4bdd081df473bbc,48,50),(0x145e6df480bd60a6e84da,54,58),(0x2b1c40bde5a3ef3b8cbc3,56,59),(0x2035f0cb413a00a4e26fd,57,57)]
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
theorem conclusion : AffineWireTree.Solves t14188 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14188

namespace W113Vega13.C00.N14190
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14190
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14190.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x5d0cfb7d2b91a0ad78,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x13102013a020b020306]⟩,⟨2,0x3ec80e7b95f5acc184,0x110101020011,[.raw 2 0x35ddff5 8 0x13d022404013c02]⟩,⟨2,0x40a4114057a5b1e190,0x1001010110002,[.raw 2 0x1f775ff 10 0x1310201380137013206]⟩,⟨2,0x2b9a740737d849fb84,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13c022404013802]⟩,⟨2,0x12b3980523e130c7f6,0x1001010121100,[.raw 2 0x1f7775f 8 0x13c02013d022404]⟩,⟨2,0x68901455f8f6e9ccc,0x1101201010001,[.raw 2 0x177ddfd 12 0x13b01340130022408013902]⟩,⟨2,0x2a72ae32439c38555a,0x110101001112,[.raw 2 0x35ddf57 10 0x1380137013206013102]⟩,⟨2,0xdd6b9acdcad93e38,0x102101011001,[.raw 2 0x37ddd7d 10 0x13b0201390134013006]⟩,⟨2,0x264e147568e0a4d9e8,0x101201011001,[.raw 2 0x377dd7d 31 0x13b026e3a2d341e321e3132301e2e012a6e24019622101602140e10019619]⟩,⟨2,0x1f4b1d198b288206d4,0x112001010011,[.raw 2 0x35fddf5 6 0x13d02013602]⟩,⟨2,0x384f83c2a75b8bc37c,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13a0130012f020308012d02]⟩,⟨2,0x8b94c376b8959beaa,0x10110201110,[.raw 2 0x3dd7f57 10 0x139020130012f012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14190.length) := [(0x10fff409528a9badcb0,3,16),(0x477d81457c351140bfc,11,55),(0x6f64ecc48c26fc01ba,13,48),(0x26624d3d460e86c2f4,13,55),(0x78ba1ca0a62738364c,15,36),(0x12d92685546cc48ee4,16,16),(0x4a4037610e4cdca884,16,35),(0x24a36c621ad8fbcf32,16,46),(0x4afc124333c6a5c8a0,20,34),(0x461767e1d0da0c392c,24,34),(0x733d2458f6d0b45f60,24,35),(0x13efcfa27261e3fdb9c,24,36),(0xa1906f27fb8e067d2e,24,48),(0x283c82bd5c0ee7a2a2,24,54),(0xafbdbeb0917eda30f8,24,55),(0x54acf75d7bad9aa46e,25,48),(0xa560658644dc67346,25,49),(0x10771f4a39157cfa6b6,26,48),(0xc09308e8e2c4a23400,29,34),(0x68b059c63281515350,29,35),(0x26d99e44d6cf8968f48,29,36),(0x117d00854a9a811e1ac,29,48),(0x906d8566360284464,29,49),(0xfb1c63cb37b018497e,29,53),(0xe4068aa558b515d4b0,29,55),(0x8e83999fb14cc5f3c,30,48),(0x4ed096f1d360aec03c,32,48),(0x267ce13637d72881c8,33,50),(0x233febab8c46c613e0,34,41),(0x23e7a66849ddba06c2e,34,46),(0x15d1da579f76f19f5b2,34,50),(0x150e6b8403f1b83afe6,34,53),(0x8a26bda228ee96fe06,34,57),(0x2701e70c4e00d3049f0,34,58),(0x123de54038c68eecc4,35,39),(0x1fe4c1f53a9d20383b6,35,46),(0x1225d6b5d33d21958a8,36,46),(0x2a4a53f52fb95ae3f0c,36,53),(0x11c896aec309067cbf,38,48),(0x13f9efce14b439983,39,46),(0x54cd3b5e99e3f8fa0,39,56),(0x1309c6b8e4e0994a6f,39,58),(0x17e327e0f9154c36ce,41,48),(0x2024e8ccd14c63857f7,43,46),(0x2abfb7c4bffe90338f,43,53),(0xd3de97d7cf12507c02,43,56),(0x22cd0f48eec8674f239,45,52),(0x141d1d142e636c2e80,45,59),(0xe86354a4eb50222d2f,46,47),(0x1793b9db8fee45abe06,46,50),(0x17fea6b0262d9e93fd,46,51),(0x1f413f08324f5ad10aa,46,55),(0x5943e271473fdeb0f8,47,53),(0xd0c913e9c6fc208388,47,58),(0x430af4ec4abfa4b9644,47,60),(0xa157bfe410f789a3c3,48,50),(0xadcc4777fc3864df5c,48,57),(0x5f8c23d85ae35ef3c8,48,61),(0xa72e76164b34436e3f,49,49),(0x6f58aaf751cd400162,49,53),(0x5ed408d450cbcec09e,49,58),(0x29411cebdd84ebc231,50,50),(0x10290ac61ceacfb7382,50,52),(0x8c1ac905dd689f80d8,50,55),(0xfdcbfa5b3cb069bc9,50,61),(0x7702aeddf90941bdbb,51,52),(0x7e6fc53c0c18fc76b4,51,60),(0x28b1e731251a34c8ee,52,52),(0x8c666e1de68477dbd1,52,53),(0x2449d16eac07453056,52,55),(0xfa2577d482b657ec34,52,59),(0x1d7fd22954fca1fbfe1,52,61),(0x14d91213187ab1d1220,54,58),(0x6790a31383bfdb03d4,54,60),(0x7227e353940e31e6b0,55,56),(0x105e46cd963370a6f42,55,58),(0xfd0243228fd77d10b4,55,59),(0xd69121778f46df3514,55,60),(0x3a3eef1cb4c2ce670a,56,56),(0x13ff5abfc7fedfd4c4b,58,58)]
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
theorem conclusion : AffineWireTree.Solves t14190 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14190

namespace W113Vega13.C00.N14191
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14191
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14191.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x96fb78f2995237baa83b6,0x1001010110002,[.raw 2 0x1f775ff 10 0x1310201380137013206]⟩,⟨2,0x7c825a6d0a5acf4d0d6f8,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13c022404013802]⟩,⟨2,0x30d8648fa55b2d358fc2e,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x13102013a020b020306]⟩,⟨2,0xc6de707829ba6a24ef86,0x110201011011,[.raw 2 0x35fdd75 31 0x13b013801350132012e012d022402220211013d013b013a0134013002220c]⟩,⟨2,0x72156dd555e243b5fdc36,0x1000210101100,[.raw 2 0x1ff775f 22 0x13d02012a01290128012701261421461d141a01af11]⟩,⟨2,0x85faaeb3e110e1253594,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13d023238012902842328203e1d141a141614130a0d01cd13]⟩,⟨2,0x4e599d14cd0aae28b51c,0x1101010100102,[.raw 2 0x17777df 18 0x13d013b01340130012d02220c0135022404]⟩,⟨2,0x373bc276422e52b015d7c,0x1001210100100,[.raw 2 0x1f777df 31 0x13d013b013a0134013002220c013b013801350132012e012d022402220211]⟩,⟨2,0x11cfad0ac2b574cde64e6,0x110101001112,[.raw 2 0x35ddf57 10 0x1380137013206013102]⟩,⟨2,0x17de183f7b6c4e7b7ee80,0x10201011011,[.raw 2 0x3dfdd75 20 0x135022404013d013b013a013401300222020b0e]⟩,⟨2,0x26b44f6921713403fb260,0x1001010200111,[.raw 2 0x1f77fd5 14 0x13302013b013a012e022302220a]⟩,⟨2,0x2cd304c0db0dc1f7ab90c,0x1001102111000,[.raw 2 0x1f5f57f 37 0x2b13d4b3b01c83a02a2356432039f3002932f322e08271420241d0a183c1705801b012d02]⟩,⟨2,0x1f3de2a04eae46c582f7a,0x111201010001,[.raw 2 0x357ddfd 29 0x53d0a380f3705340f310530052e04200c1d04181e15013d0138013206]⟩,⟨2,0x1613b8d4a75016ba28ba,0x111001010211,[.raw 2 0x357ddf5 12 0x1350134012c020b08013d02]⟩,⟨2,0x3432d51a648cc65c75296,0x111021010011,[.raw 2 0x357ddf5 8 0x138020404013d02]⟩,⟨2,0xd30f861c0df7184c9b8e,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013d02]⟩,⟨2,0x1b06dbbb3b8ccb3afcacc,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13c020138022404]⟩,⟨2,0x11a5b35b14097c332bbd4,0x110101211000,[.raw 2 0x35ddd7f 14 0x13b013a012e022302220a013302]⟩,⟨2,0x7fa612f0a04ecef33226,0x102101011001,[.raw 2 0x37ddd7d 10 0x13b0201390134013006]⟩,⟨2,0x926a0a17bc5aaae153c4,0x1102111000,[.raw 2 0x3f5f57f 20 0x13d013b013a0135013002220c0133012e012d06]⟩,⟨2,0x18ba45ab9644c55c92e2c,0x110101210010,[.raw 2 0x35dddf7 29 0x13a0238013501320130012e012c022404220213013d013b0134022308]⟩,⟨2,0x7bb35fe0c1555856f464,0x11021010011,[.raw 2 0x3d7ddf5 17 0x13a0138013501310204020b013d020b04]⟩,⟨2,0x5151fea232fb3161dc4c,0x10110201110,[.raw 2 0x3dd7f57 10 0x139020130012f012d06]⟩,⟨2,0x2a275c99c1caf52bd242a,0x110101001102,[.raw 2 0x35ddf5f 10 0x1370201380132013106]⟩,⟨2,0x1771c31e6efd56180f5d4,0x1012010000111,[.raw 2 0x1df7fd5 10 0x13402013b0139013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14191.length) := [(0x10d128ced588fa066ae4c,13,22),(0xec8cfafff34ed63168268,13,35),(0x18fdc61ca59b72d429a10e,13,48),(0x8e332f355836167dc8b0c,13,52),(0x14edd7811ad3f72bebf6d8,13,55),(0xe7eb54c0368c3e52b9726,14,45),(0xe8d408214cec086acdeb4,15,35),(0x1e5ab0a114d62da6ae1d0,15,50),(0xbf9ca45c9dd772ea9d33e,15,55),(0x9880d5142dbf328e3266c,15,61),(0x2bb848b4988bd534b7498,16,16),(0x48ed66fadfb5b666cf25c,16,45),(0x2686e28227aaee36f7e64,17,50),(0x1ec46b27742b5b77e45d8,19,48),(0xb4257e098b77896959f86,19,60),(0x23f93d87a3a3c3870b026,20,53),(0x48aadfc8036d41328be1e,22,52),(0xb7dc05f44cc55b915cb9c,23,34),(0x7f48582b06bff9ebf2214,24,35),(0x11d90e5128034e887a8298,24,55),(0x2a4c1b95788c927000e68,24,61),(0xa5e7dddcb1dab9f87d30c,25,49),(0x370e0b11ee61153423b90,26,46),(0x49a8afd4f24201de97e42,26,47),(0xf677e690edae5c786e79c,26,48),(0x6883315655578b3e9c8f8,26,49),(0x741cdca241527422102f4,26,50),(0x26e9f23fa184132f57210,27,61),(0x315c3be711b13ba78ab48,28,29),(0x22e9e3cdfe501cbce810,29,29),(0x75e4be6a18e084c1899e0,29,32),(0x1669e5ca7a7c6d326ac086,29,44),(0x8627e0cd2c30a8d4da21a,29,53),(0x35a635e543069ecf635ac,29,55),(0x95afdba982e312d5a7300,29,59),(0x3bbc8c211eef759073f96,31,55),(0x5dd7e6a58c9f000a5a760,32,48),(0x4a192664968beee586288,32,50),(0x1deea454c31666e1ed45a,32,59),(0x1122e9ebcafeda8f7bb6ea,33,46),(0x6b817b136a8d0da9335fc,33,48),(0xc8c9e125016387c19c67a,33,55),(0x5495b3ed2edbc04c7319c,34,38),(0x19e51bfe25fe89013d42,34,40),(0x3cf30a8f0e5dac9f0fe70,34,41),(0x42b430fa17cd9d0887313,38,48),(0x29d12f4446ff9a0967165,38,53),(0x8f509c914b3b9635ef19a,38,61),(0xe8cb7cec3331c5c8b5c9,39,45),(0x6dd9996795888ead7251,39,48),(0x37a70c291f77ccfbf334,39,52),(0x9d1f34c808268d6ec443,39,53),(0x193e4c10319c401d96e67,39,56),(0x41cfdb7fffcf717c5d53,39,58),(0x983d353ff7547e413165,40,45),(0x579f96bab35007ab4d55,40,53),(0x34ee82e8a9171d5d2103c,41,48),(0x1f17b4fc22d07f1c286ba,41,53),(0x3f6653dde5ca7f7499c,41,59),(0x21190722efd84ea223fb0,41,61),(0x49a918f7520bc66bb4aa,42,53),(0x7b7f6dddc97c6ae8850,42,56),(0x1a68578ac961f9888d15c,42,58),(0x1f240f28e859b5e2953,42,59),(0x36931b9d1ec2290355e76,44,44),(0x14dda15526efcd572909d1,50,50),(0x353763f03d976af0294af,58,58)]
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
theorem conclusion : AffineWireTree.Solves t14191 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14191

namespace W113Vega13.C00.N14193
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14193
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14193.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x4896174314dabcad4,0x110101021011,[.raw 2 0x35ddf75 10 0x1350224020b06013c02]⟩,⟨2,0xbd5c804a103df7d84,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13c0224020306013802]⟩,⟨2,0xdd1b78fd324aa4818,0x1001010110002,[.raw 2 0x1f775ff 8 0x131020137020104]⟩,⟨2,0x6730f5904a24a7fa0,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x13102013a020b020306]⟩,⟨2,0xd5a949e3be6c4a918,0x1001020111001,[.raw 2 0x1f7f57d 10 0x131020304013a020b04]⟩,⟨2,0x9b451a15b4188425c,0x1001010120100,[.raw 2 0x1f777df 10 0x13c0201350224020b06]⟩,⟨2,0x4bfb01f25d6eeff9c,0x110101001112,[.raw 2 0x35ddf57 8 0x137020104013102]⟩,⟨2,0x32227697714308520,0x110101001211,[.raw 2 0x35ddf75 8 0x137020104013c02]⟩,⟨2,0x40c61b7daaeead274,0x10110201110,[.raw 2 0x3dd7f57 8 0x139020130020004]⟩,⟨2,0x4e63fd2097accf034,0x111021000011,[.raw 2 0x357dff5 10 0x13802013c0224020306]⟩,⟨2,0x2ae6eb1e7127a4354,0x110012001111,[.raw 2 0x35f7f55 12 0x12d020304013a0130012f06]⟩,⟨2,0x10e92427c1f31957e8,0x121101010001,[.raw 2 0x375ddfd 23 0x53c05380a3705360a31052e0220081d1411013b020304]⟩,⟨2,0x1ad477c730602e28c,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13601350130022408012d02]⟩,⟨2,0x2a42cb65feb1062fc,0x110121001110,[.raw 2 0x35ddf57 10 0x13a020b020306013102]⟩,⟨2,0x27406db10baa66cf4,0x101101210001,[.raw 2 0x375ddfd 12 0x138012f012c06013b020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14193.length) := [(0x752835e1b8007fb6c0,1,55),(0x5db889d627a3048878,3,16),(0x2700d82196c9edf4,3,39),(0x1fe88afc583db82fc0,3,46),(0xb9e82f4d810c002dd0,11,55),(0x286140682a8ff7cb78,13,48),(0xd762e21de99351c54,13,55),(0x6929552112be58a96,15,48),(0x548bf4f42e417cc4a8,16,36),(0x19bf9a55c92f226a20,16,59),(0x34b997d2fc2dc2efc0,24,34),(0xa8437967d5f6bbffa,24,48),(0x241014665ab434d6f0,24,55),(0x202cbcf32b74bc21d0,25,34),(0x7c422010d7db4e938,25,49),(0xbc7aa90eaba87bb54,25,59),(0x2bce997794579548d0,26,48),(0xb1f2b4ccdd95e4d9c,26,52),(0x1b7bef392c12fec894,27,48),(0x2b67e98d93e4214a0,29,29),(0x463482d255f6b15b18,29,36),(0x117780854d616079c0,29,44),(0xf0f5aefdecf896608,29,47),(0x2ebbddc23784c44e6,29,48),(0x76d015b40799bfb38,29,49),(0x1496ce826db8406b8c,29,50),(0x31ffc7eb22419bded8,29,53),(0xbe5a7f6760c272a74,29,55),(0x1b690cfac6db8eadc2,30,48),(0xc139e9c488a5d89a0,30,59),(0x15826a600c866a058c,31,55),(0x6cf6c237b6404b470,32,36),(0x6d4a784a3f3ae579c,32,54),(0x35cebd6d677e69dc18,33,36),(0x1cbec32133c7b0b28c,33,48),(0x3f7e3034783e3b8c0,33,50),(0x9e3cf8550b8f5cf30,33,52),(0x347cb87c3b73c48a58,34,57),(0x227e9206e265534e14,34,58),(0x54d25b4c0e75054608,35,46),(0x2b6eec1de2b453844c,36,46),(0x40cdc87dd53325ae9c,36,53),(0x4ffed87cc6020b,38,48),(0xe462005a74cdcec0,39,46),(0x1a97047247e86ef78,39,48),(0xcddb277ecc1d755c,39,56),(0x4caaf448e7f18788,39,57),(0x81bf1c5c8b0a510a,39,58),(0xb99009410808d8be,39,59),(0x9e816aa9b782b0e4,40,56),(0x444b39d05c4d5922d,41,48),(0xeed7188598cefe670,43,53),(0x495b6b21f5436cee62,43,56),(0x3c9677976c893b454d,44,48),(0x31e93872361394b42,45,47),(0xb4723cccb776330f46,45,52),(0xab134d0c1d42495710,46,47),(0x215d643cfe41ade396,46,50),(0x12317e6fdfd54f7e28,46,53),(0x47ebdadb9f7bb2b83a,46,55),(0x2ea1849cda36cf78ce,46,59),(0x3c3ae10d8e77c05858,47,53),(0x2362185ba5f3e761b0,47,56),(0x132b85bf41639b8a4d0,47,60),(0x36d97a092e7e65b455,48,58),(0x2713e8288b22a577a8,49,50),(0x1405a4523ac63b06bc,50,50),(0x2a36bc3d3a310660b0,50,52),(0xa4c7b8d2933ff76a0,51,60),(0x933fa172f833867820,54,58),(0xc493ef2660afe010e,54,60),(0x61a4a6706d91316b6,55,56),(0x228aad06ea5ec56e7c,55,58),(0x2088b3dd183b18f366,56,59),(0x102ad167e980a05dd8,57,57),(0x1e61702ef978cd876,57,58),(0x2a89c3ab0df7a4eade,58,58)]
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
theorem conclusion : AffineWireTree.Solves t14193 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14193

namespace W113Vega13.C00.N14194
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14194
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14194.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x8e4697364e6d30e0,0x1001210110100,[.raw 2 0x1f775df 31 0x323a03c2346431323003c22c012a0e2932241e1d02fc18141007cf17013c02]⟩,⟨2,0x23f84fd2146d8cd8a,0x1001010110002,[.raw 2 0x1f775ff 8 0x131020137020104]⟩,⟨2,0x45080a17a9c31b3c,0x1001010111002,[.raw 2 0x1f7757f 12 0x131020304013c0134012c06]⟩,⟨2,0xfe5fa9d3a60327e2,0x1001010210001,[.raw 2 0x1f77dfd 25 0x131020f3c05390a330532052c0127142304210620021d2315]⟩,⟨2,0x1f38ac3cdb66eda72,0x110201001011,[.raw 2 0x35fdf75 31 0x13c02323a03c2346431323003c22c012a0e2932241e1d02fc18141007cf17]⟩,⟨2,0x27068c520d272b44,0x110101001012,[.raw 2 0x35ddf77 21 0x13c0205370a3414310a2c0220041a0218020e1911]⟩,⟨2,0x3d67c90609c93790,0x110101000112,[.raw 2 0x35ddfd7 12 0x13c0134012c060131020304]⟩,⟨2,0x1c10c9dc8fdfa12ce,0x111012000011,[.raw 2 0x3577ff5 16 0x13802013a013701320131013002030c]⟩,⟨2,0xaff0cb46e36e7346,0x110012000111,[.raw 2 0x35f7fd5 29 0x12d02143c053b0a3a053705360a35053205311930052f081802171919]⟩,⟨2,0x298225d213eebe2,0x110012001111,[.raw 2 0x35f7f55 12 0x12d020304013a0130012f06]⟩,⟨2,0x62c4e2ebb2282028,0x1000100111102,[.raw 2 0x1fdf55f 10 0x1370132013106013802]⟩,⟨2,0xdd0840a82c9cd050,0x121101010001,[.raw 2 0x375ddfd 25 0x53b0a3814370f310530052e02200c1d06181e13013b020304]⟩,⟨2,0x40e8971de9b594fa,0x1000100111120,[.raw 2 0x1fdf55f 6 0x13202013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14194.length) := [(0x161744c6d3c218de8,13,48),(0x34845d5cc1b2e5678,13,52),(0x557942c79a944aa80,13,55),(0x6f89e8496c2bc8416,13,60),(0x1a4bc65db4568e1e,14,52),(0x319707c7305d53870,15,34),(0x13479e90060f1f984,15,48),(0x73e86b857adfdbae,15,55),(0x44ce4f96ffac4df62,15,59),(0x2e8afbd83e3b00332,15,60),(0x1fe727675472da78,16,59),(0x16df6593ee6edc982,17,46),(0xb8b3585d59e9ca48,17,48),(0x2502b8a97164762b4,17,59),(0x29677c9a8b65be88c,19,48),(0x28537fe4af1b6ec8,20,46),(0x125487a15ce87fbd2,21,49),(0x1b6201fd4465f6588,22,46),(0xc0a5aa5c69300d5a,22,49),(0x60a50445332881a6,23,59),(0x20658b7c00ea579cc,24,24),(0xe89e863f40332310,24,28),(0xbb6cb888fc0e6ae4,24,47),(0xd8d4af96265150e4,24,48),(0x58a797a94c009a0c8,24,52),(0x1a7618c4050515578,24,53),(0x16f38f8dc6ffdd890,24,54),(0x27a378c5ea67b87d0,24,55),(0x1d80260abe4c14180,25,29),(0x319707c7305d53870,25,34),(0x3149d97d1e24d408a,25,48),(0x36df99d8131e869f2,25,49),(0x23fe60856858afa32,25,52),(0x3ac64c30d17df8508,25,59),(0x5479a3cd6b4a30fa8,26,34),(0x6461f3e82945c3bd4,26,48),(0x1dbc862831596b9be,26,52),(0x153cde2020ec5820c,26,59),(0x627460748a6c72946,26,60),(0x17164f00367a02bc,28,58),(0x4d10cf41b15967402,29,44),(0x42fb2dd6d905c8458,29,46),(0x1224c0a3839161e54,29,49),(0xa1b8a63ad27aef78,29,50),(0x2c4f0aa8627c92380,29,53),(0x8bc1a8cad4b50da2,29,58),(0x3c56911f8db56ed8,30,34),(0x5c8518587779be80,30,59),(0x1fd3cfe739577dc4,31,34),(0xef28f8eb31d4f62e,31,60),(0x2635dfb1dee558f8c,32,36),(0x3ac24b6486759d00,32,46),(0x1f6c344ee9f80b1b2,32,50),(0x3583989affd86f99a,33,48),(0x41d858b3750ab85f6,33,50),(0x3676486530ca43aee,33,52),(0x17c1c32ccf0a145a8,33,55),(0xb62e7097e6d9a6a6a,34,46),(0xc99063b90d4cfc32,38,48),(0x556fd5a30248d08f,38,49),(0x1d5922ea4d573d91,39,49),(0x9d09b46a4d9a9eef,39,58),(0x1722e210765a8fa7,39,59),(0x1a075ad41a589b1c,40,49),(0x374d09ef22d33b68,40,59),(0x20fc1a3d5895ed,42,58),(0x27d7efa9570fbc850,44,52),(0x693a4059f93971abe,44,55),(0xfea4a05913b8ebe92,45,52),(0x206e50ef95412365e,46,47),(0x45902a8c59745470e,46,50),(0x70c26bfa53eb5f897,46,55),(0x2bbbfc0d8b1439c20,47,53),(0x9bd1e2c4db12ebf02,48,50),(0xd748d4a891217eae,49,53),(0x5fedcc72a0229fe2b,49,56),(0x81194c2be3fb5d01,50,50),(0x50633e8f1f0f159cd,50,52),(0x22dda6a6db6aac03d,56,58)]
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
theorem conclusion : AffineWireTree.Solves t14194 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14194

namespace W113Vega13.C00.N14197
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14197
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14197.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x36b699aa4497e56c7ecd432,0x101001020011,[.raw 2 0x377dff5 21 0x13b0205350534052b14240a2302200418040f0f11]⟩,⟨2,0x26882ab1e2916f1a5fad5650,0x201001010011,[.raw 2 0x3f7ddf5 12 0x13b020136012e012d022208]⟩,⟨2,0xf7d15fe004f001f44b24e92,0x102001010011,[.raw 2 0x37fddf5 21 0x13b02053805370a3605340a31052e042006141411]⟩,⟨2,0x692e790bc795fc8e571309a,0x112001010011,[.raw 2 0x35fddf5 25 0xf3b053805350a34052e0a230a220420041d020d1e15013602]⟩,⟨2,0xb0408557f39b6a679bdc850,0x110201010011,[.raw 2 0x35fddf5 25 0x13b013501320131022e032d082402230222021d0715013602]⟩,⟨2,0x1232ddba77654bea8575c41e,0x1001010210001,[.raw 2 0x1f77dfd 31 0x131020f3b233719351e320f2d0a2c03273224322332220420061e061d551b]⟩,⟨2,0x1c3a58aaa95dc38bdb4ce20e,0x101001010012,[.raw 2 0x377ddf7 21 0x13b020a3705360a31052b1e2402200616020f1411]⟩,⟨2,0x30bb02819337b43f59800278,0x1001010110002,[.raw 2 0x1f775ff 23 0x131020a3b14370a32052b021f021e021d021602101913]⟩,⟨2,0x8cc2d0d355dc19cdbe6e034,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x91ccb1302e2cf407df6147e,0x100101020011,[.raw 2 0x37ddff5 23 0x13b022404053805350a34052e142302200618020f0f11]⟩,⟨2,0x4a421949e91bfd41ccd767c,0x100101010012,[.raw 2 0x37dddf7 27 0x13b02240405380a37053605340a31052e0a230220021806161415]⟩,⟨2,0xe23cb24b03792a138acc6f8,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13601350130022408012d02]⟩,⟨2,0x166d3b9e1d60fca4b3a98f6e,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d02013601350130022408]⟩,⟨2,0x1557f8b553fcbdf3fb1ee790,0x100101111200,[.raw 2 0x37dd57f 8 0x12c020304013402]⟩,⟨2,0xa28c43a4e8cda4bfbd0ef3e,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x643eb0f23286c35ff49c7d6,0x1012110101100,[.raw 2 0x1dd775f 21 0x53805370a3605340a31052e042006141411013b02]⟩,⟨2,0x46f1bcfdd3ecd1195cf22ba,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13402012c020304]⟩,⟨2,0x51d7f08285be71c924c801a,0x110101201110,[.raw 2 0x35ddf57 31 0xf3b233719351e320f2d0a2c03273224322332220420061e061d551b013102]⟩,⟨2,0x2ef5563e43d7a136c21aa54,0x1011010000112,[.raw 2 0x1d77fd7 12 0x13402013a02240223020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14197.length) := [(0x9c7f7cce654e307e3217ab6e,13,55),(0x617e1669b06fb8549bb76af6,13,57),(0x167dc3f5a235d729d745a878,15,16),(0x9de75307f68b6ebbb6c9b60,15,22),(0x7271571732ad79af9a4c78cc,15,55),(0x1aef2e18663d49ce87a4b8b4,16,16),(0x71d0ce16f121c5101d40664,16,25),(0x20018a0c529a07cd8009c276,16,45),(0x1187296d04e62d25ae362ac,17,32),(0x2034f0ce7bd19c6b14bf7e08,17,59),(0x3a53db7113450a88d37c88f2,18,46),(0x556d3386aaa7812fb3962048,18,50),(0x2d7004c3ea5bb40867dffc9e,18,59),(0xb61beeb25e736eca6745944,19,46),(0x212093b7a267734ef9426b8c,21,24),(0x3e6ea179eca7e10decbc34e0,21,34),(0xcfdbefed5b6ed6784a898d6,21,49),(0x1f200faf4b27cd36d74cf562,21,52),(0x8b8d6be4ff08820e7f91894,22,24),(0x130b4c28d04c1e2610f52fcc,22,26),(0x163683d5e6a1c1ca3b7c5d94,24,28),(0x1a88dde6e412fa875a183324,24,32),(0x1921ef9a3efe84622a8da2c,24,40),(0x3aa32ed3135a0307d78118a,24,42),(0x6ee375cdced4864a75e47b2,24,47),(0x25373d4ed256fbdd8c0cb062,24,54),(0x15482fef5b2f57e67d748b6a,24,55),(0x66031ed309b922e1126a28c,25,29),(0x9520d865123d3636e4b39108,25,34),(0x209254eb5256902e4550234,25,39),(0x69b38c3b497eda8b8bddb2,25,40),(0x483078db8b2c88a1c7e5378,25,57),(0x46dc7a8b50d484d4f8936ac,26,55),(0x4447c3606ab4f1c3d98aa166,26,57),(0x2484919a0b4cd0579c8815ee,27,43),(0x249335d82857bfe272adebb6,28,53),(0x1603481fd67b4f9e184efa1a,29,44),(0x2085427e2f5f99347e6ad0ec,29,53),(0x1e3122c9e2964b14831e8c5e,29,55),(0x3990f7a548fecc71d2e0602c,30,57),(0x18050da5413e8e29bd02c67c,31,31),(0xc8f7b3d08a221106028e3b8,31,52),(0x1936a973460972c1ea821d76,31,56),(0x15f16fda11a80caa2be66760,32,32),(0x40962b3aeb78708ffe1c80,32,50),(0x1e9a79ad43e7073bd68239f2,33,55),(0x6ff2ed09451f81ee0e84ada,33,57),(0x189118b9ef821a647597c98,34,38),(0x980fd95b6a1316032ff20ec,35,38),(0x127ff2aefca36c84c0b7e6ae,35,41),(0xf9c578356890b6bfdd55978,36,38),(0x10a09e81142b24f4518ad7fa,36,39),(0x15ada0f89a5383dbe03f389e,36,40),(0x1919223232b66d36684616fa,36,42),(0x64e5b5e449a1003c497c137,38,44),(0x2c72fc5d4de7dc664dd8acc,38,48),(0x1e84897516b8f0f3c561556,38,49),(0x9521f51b03542aa0186a6b,38,54),(0x43dc7a4e4c0400594b194c,39,39),(0x86f8f447f2b9c990bd84997,39,43),(0x2237be14bfa663eb9d710,39,44),(0xfb07c8fca46f46ede6a0ee,39,48),(0xa6fd60e0c05a5f865c59441,39,53),(0x16eaeb1a674f966976dff28,40,45),(0x117d09e383f860ec996f3423,40,49),(0x4e4910f2782dc8873f4122e,40,50),(0xba792c621ed78bb970b8452,40,53),(0x2a7b7a0630a023d5c2c97ea,41,43),(0x20dbc7109a1c7921f547881,41,57),(0x19d5477ad4ee3971c4703f8,42,45),(0x4b05a91aa233a360c3479c6,42,53),(0x8e399125275e3ed1d04cde4,42,56),(0x94d06200c2b7ae0d1b89f12,42,59)]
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
theorem conclusion : AffineWireTree.Solves t14197 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14197

namespace W113Vega13.C00.N14198
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14198
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14198.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x2cc62a552fdec26,0x1001010110002,[.raw 2 0x1f775ff 8 0x131020137020104]⟩,⟨2,0x21d4321c7f71794,0x2101001010011,[.raw 2 0x377ddf5 8 0x139020104013b02]⟩,⟨2,0x31def1fd8a93fc,0x2101001010001,[.raw 2 0x377ddfd 21 0x139020a3b05350532052d0a240219041404101911]⟩,⟨2,0xf25b5a107801c0,0x110101001112,[.raw 2 0x35ddf57 8 0x137020104013102]⟩,⟨2,0x9f246aa4514748,0x1101001010002,[.raw 2 0x177ddff 14 0x1390201360135012d022402220a]⟩,⟨2,0x166dc1afc6b2e16,0x1000100111102,[.raw 2 0x1fdf55f 10 0x1370132013106013802]⟩,⟨2,0x19eba2fec167c4,0x101201010001,[.raw 2 0x377ddfd 21 0x13a020a3b05350532052d0a240219041404101911]⟩,⟨2,0x5dd2067d10fa26,0x1010210101110,[.raw 2 0x1df7757 21 0xa3b05350532052d0a240219041404101911013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14198.length) := [(0x1175ffa79fcfe90,3,33),(0x33155629b355f7a,3,45),(0x5542ceb14fa2b68,13,35),(0x3d976fa9dee0de,13,48),(0xb2f52ba14d5268,15,34),(0x48c1b6bf8912638,15,36),(0x1be8d75e19fa84,15,50),(0x2b64fc7aa5d8e8,15,53),(0x309496f650dfe6a,15,55),(0x15c9223d1bc7cb4,16,36),(0x3186443900099e,16,45),(0xcff932e1531d48,16,50),(0x2e15995600d04c,16,53),(0x186f629c5edc638,16,57),(0x345d80630f6dd7e,17,50),(0xb8463bf61a38a4,18,53),(0x1ed2a09f4f763ec,21,49),(0x81cf4621d9c444,22,36),(0x50d4f9632fec0c0,22,50),(0xed228b85089f514,24,34),(0x3e2d21e57033864,24,36),(0x1df80608fd73ea,24,39),(0x4c63ee5fd7fb402,24,43),(0x1dc23e507887622,24,44),(0x1665c2c2931a0ec,24,47),(0x477316aec339cf4,24,48),(0xf0bc3a0851ea1a,24,50),(0x3baa61e2ffeb508,24,53),(0x4b9d430da276d0a,24,54),(0x9c63cdd9ed7c552,24,55),(0x3e424cf352d7f92,24,59),(0x18950dd697a7e76,25,48),(0x15e95150f6fb7ba,25,56),(0x2d75e64a1919c70,26,36),(0x17ac113b60476ba,26,50),(0xb04b89cb07426,26,57),(0x22773827f3f49e2,27,50),(0x142eb435ae88498,29,36),(0x350022b6f398a42,29,43),(0x24173adb5acc0e6,29,44),(0x2e74508f84bd018,29,53),(0x19932a68c3fb394,29,54),(0x1dc611dc6669090,29,55),(0x14e65d1b4699a66,29,59),(0x18dc504e6fabace,30,58),(0xe16e54ecf3f660,31,45),(0x65cc2922e32e8cc,31,57),(0x5c2b195279e5698,32,34),(0x46821abbcf87aa0,32,50),(0xd061534e51b44e,32,58),(0xcc18b3f1c1994c,33,34),(0x154d1f7467b12e4,33,50),(0x3303deeaf4a038,33,55),(0x8392d3ccc11d8f8,33,57),(0x2ec2565f100102,33,58),(0x1d0a5b9350e1ad0,34,36),(0x138cb31ea36a6da4,34,45),(0x10be9ce6c31788ea,34,46),(0x146a829c02fd7c9a,34,49),(0x296f0e2e272a840,34,59),(0x788abe8483f7b6a,35,49),(0x7e77783187e336,38,53),(0xe6e91c52ad2070,39,45),(0x29706a87d442c1,39,50),(0x1a10d34cb9b4ff,40,53),(0x2162127de72518,42,53),(0xdfd93470422fb2,43,49),(0x5d7c7fa1a1f8a6,44,56),(0x77cf233b4c3d878,44,58),(0x268542200cf66c,45,47),(0x9bf75bd1f087391,45,55),(0xe5d9612c3044e8,46,48),(0x1f4c89ad93efc7d,47,53),(0x919b3d6b0354d11,48,48),(0xd36e6ece2bf183d,48,49),(0x265dcf95d72b785,49,49),(0x36c8f9817c93796,49,51),(0x2c2584362b0898f,52,52),(0x40db154e8197b0c,52,53),(0x2404da4e1e364c9,52,59),(0x7b58dfc24f770ef,53,55),(0xff415ed1e25b5,53,57),(0x40381013d14336f,56,57),(0x512d05b678e04ea,57,57)]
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
theorem conclusion : AffineWireTree.Solves t14198 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14198

namespace W113Vega13.C00.N14200
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14200
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14200.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xa1b8a432aca76ce,0x1001010110002,[.raw 2 0x1f775ff 8 0x131020137020104]⟩,⟨2,0x4984e3553c89df2,0x111012000011,[.raw 2 0x3577ff5 16 0x13802013a013901360135012c02240c]⟩,⟨2,0x21d6b65737aa8b2,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13b02012a012901280127012614214620141a01af11]⟩,⟨2,0x27ce48d71d155de,0x2101001010001,[.raw 2 0x377ddfd 30 0x1390201823a1932012901d2240a210a1f0a170a153e140a100a0f02b617]⟩,⟨2,0x15588109dbff94a,0x1000100111102,[.raw 2 0x1fdf55f 10 0x1370132013106013802]⟩,⟨2,0x34c1bc34d9792,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x12b2d0a0d4d6342,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013b02]⟩,⟨2,0x9a84dc6e7e974a,0x1101001010002,[.raw 2 0x177ddff 21 0x139020a3b053505340a240a220420041f02180a11]⟩,⟨2,0x14d194fbf00bada,0x1010010201110,[.raw 2 0x1df7f57 19 0x13a020a3b05390a2c021f021d041c02180f0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14200.length) := [(0x5f8bfdf26456384,13,52),(0xe44b8f904bcea4,13,53),(0x86ec71f6a169532,13,55),(0x15673c629d80588c,13,59),(0x3f142f2ad8af3f4,15,34),(0x1be3c3564956038,15,46),(0x234c7a9a2870f2e,15,58),(0x9b9fa08cf0d64bc,16,36),(0xf0833ad2f1d91c,16,50),(0x66e6ab928bbe0c,16,57),(0x6b9c8d4db83703c,17,53),(0x1ad6573e53efb74,18,24),(0x7b0318a672268e0,18,57),(0x1232fe5bea1c39c,19,24),(0x31a8a7cb7dc0bc8,19,57),(0x10a1953cb43b992,20,45),(0x3554a4753541bf8,20,53),(0x17274583403ea04,21,24),(0xb0e727851bc570,21,53),(0xc7bdcec7b8a2970,22,36),(0x34f3d124f21d9a,22,57),(0x44f1a19088650d6,22,58),(0xb0e727851bc570,23,53),(0x2ff1386cb6aafd8,23,57),(0x162890d7bb2a49c,24,28),(0xf4bb81d5231bd8,24,39),(0x93103dbe7eeba6,24,42),(0xba152031eb17bf8,24,44),(0xf413d45b39e1c32,24,47),(0x4278b79d428bd74,24,51),(0xa9c3635cab860a0,24,53),(0xc7e2e2302851366,24,55),(0x6ff050c9cec8386,24,59),(0x3ace3a798278234,25,29),(0xe59b8de92f3af34,25,34),(0x375fec08e1efd68,25,52),(0x3d26ca6e87cd2c0,25,53),(0x998beb1d060cd3a,25,59),(0x1a68b802951d7ea,26,46),(0x136f9cee45ab754,26,52),(0x59bce19d3564ee,26,59),(0x805eb7658ba7b98,28,36),(0xebd67bc64d292a,28,49),(0x4e7aaaad9d107a2,28,58),(0x3e703c39c3f720c,29,31),(0x620d084bd68c790,29,32),(0x484185ffdd42b98,29,43),(0x1eed45d353ec3e2,29,44),(0xa6bad0f5ff0794,29,45),(0x3e9d5cf1da8b5e2,29,46),(0x170d334915b8bc2,31,52),(0x16b1f4ee4c7a7c2,32,44),(0x79c22aeef1d092a,32,46),(0x190d08a23160124,32,48),(0x1547b0dbbf7bf4e6,32,49),(0x8cbf430bfc0f590,33,46),(0xb27fe0137b897dc,33,50),(0x57040cb22f6f308,33,52),(0x3ff3edfb8ebc8f8,33,53),(0x171088d9dcd12b1a,33,57),(0x18a8cd85f68ad468,34,50),(0x321c9f54e3491bc,36,39),(0x689c2f9d72fb6b,38,53),(0x154a1240cd97d63,38,58),(0x5d0c80765a970e,38,59),(0x14a15d76a4a1936,39,45),(0xcd9069b4f172af,39,53),(0xc3e32089ad62fb,39,57),(0x62563ac9026b08,40,57),(0x114762d57a4360,40,59),(0x5a9792834aa073,42,57),(0x2e8327d15e07c11,43,48),(0x72bd359c2bef79f,43,56),(0x1ff1181f8f708a0f,44,48),(0x35898fc70c11261,45,54),(0x216f228767952abc,45,55),(0x6ac5dc31b5b8071,46,48),(0xb5e01d4371e15b,46,57),(0xf60e06f355d2fc9,48,48),(0x1b881c0b4b692b73,48,58),(0x1710f384111b97ba,49,59),(0x7b1dd3935a50118,50,50),(0x175376f22cddd411,50,52)]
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
theorem conclusion : AffineWireTree.Solves t14200 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14200

namespace W113Vega13.C00.N14201
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14201
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14201.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x6c5d58db76d1e8286,0x1001010110002,[.raw 2 0x1f775ff 8 0x131020137020104]⟩,⟨2,0x4cc6d0e40ee5c87a0,0x1001010120001,[.raw 2 0x1f777fd 8 0x13102013b020104]⟩,⟨2,0x6edb055088be6aed0,0x2101001010001,[.raw 2 0x377ddfd 30 0x1390201823a1932012901d2240a210a1f0a170a153e140a100a0f02b617]⟩,⟨2,0x17d69b342d185e0da,0x111012000011,[.raw 2 0x3577ff5 16 0x13802013a013901360135012c02240c]⟩,⟨2,0x38008e4f313149a3a,0x1000100111102,[.raw 2 0x1fdf55f 10 0x1370132013106013802]⟩,⟨2,0x30b107177a3d053dc,0x110101011200,[.raw 2 0x35ddd7f 6 0x13b02013302]⟩,⟨2,0xf9bc74b0ba7c14d8,0x2101101010001,[.raw 2 0x375ddfd 27 0x1c3392336192f192e022a7824141f221d1e180a1301dc15013a02]⟩,⟨2,0x11c21ad75ae1184e4,0x1001010100211,[.raw 2 0x1f777f5 6 0x13302013b02]⟩,⟨2,0x1748d91863c4a23e,0x110101001112,[.raw 2 0x35ddf57 8 0x137020104013102]⟩,⟨2,0x8a7ac6e2f192088e,0x1010010201110,[.raw 2 0x1df7f57 10 0x13a020138012f012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14201.length) := [(0x3dc453254927794b14,11,36),(0xf0e6cabe544bb0954,13,34),(0x44190622d59c4ba58,13,55),(0xd2c2c60bb5a2c26c2,13,57),(0x500fafeba1009d638,15,34),(0xa512d1bc982377a04,15,36),(0xe86afa1977b4ddac0,16,36),(0x4d416a0362033e7e0,16,50),(0x2807d7f5d0804eb1c,16,53),(0x2917c62280b005a5a,16,57),(0x5f2e6c31bb726206c,17,53),(0xa15c04152ec6fbd36,18,57),(0x11c1abb7ee6ebfd72,19,57),(0x4dc36c8a406ff8554,20,53),(0x3686a86d9deaf9398,20,58),(0x3c65d8e94d69c2d24,22,36),(0x778e9fbf5e9409da0,22,57),(0xb36cd92e6bc3b22c6,22,58),(0x14ac596f502c395bb0,24,35),(0x28084392452870a288,24,36),(0x1391f7c16717415e2,24,39),(0x23a0da8c89e3e3e0c,24,43),(0xd07d9eb17479d1e66,24,44),(0x287450c783db5bd452,24,47),(0xaae9fe3ee51000d76,24,51),(0xb5e213ae8546d1da0,24,53),(0x6810c76e202e57b28,24,55),(0x3485352060c17a0a8,25,29),(0x12e9b0fd67e870274,25,57),(0xaea846666c2ebb12c,26,34),(0x4527603628def1f40,26,36),(0x6289b3dc26786f868,26,53),(0x2f25bf2ec272a24f0,26,57),(0xba9c1c5b50eead29c,28,36),(0xf35b1f88ad93ed64c,29,36),(0x44412cb5915c12fe,29,39),(0x636742200bb10be66,29,43),(0x58e05f9d0c0f1b87c,29,44),(0x79d5accf727ca8678,29,50),(0xbe43a2e0478e25732,29,53),(0x1adfa1ceb78c67b0c,29,54),(0xa5a2c793a30f8cc20,29,55),(0x38eb042f2ad42cb54,29,58),(0x19fad3611f55ca3c68,31,57),(0x293b08a950a82664c,33,34),(0x2c8634bc56bc652aa,33,53),(0x129b4c2cfedcfda884,33,57),(0x1c2badab82b3a4eaa8,34,50),(0x200a5ebf021a5a7fee,35,46),(0x74b08125bd6a76a4,36,39),(0x1aac40ced43d2724cc,36,56),(0x7e812a6b972a00ea,38,53),(0x197068dfca6bf50da,39,49),(0x32a38f014bc9608d,39,52),(0xd528c88c6b09c29,39,53),(0x80709bc30a4a62ad,39,59),(0x501a209d852b9da1,40,49),(0xcbf908c6c0f223a,40,53),(0x9da086ef4872ce30,41,53),(0x582be62c7ed3d73c3,43,52),(0x559e8883e67e967cf,44,46),(0x168c0d5f2b4ba80455,44,48),(0x82a0202f3d5b4f681,45,47),(0x275db02afe6854043b,45,54),(0x1da05f4855cb86368,45,55),(0xa85430379f3cf67df,46,53),(0x7fb9ed42888563205,47,58),(0x21110c596192419336,48,48),(0x11045f3255ae6c63ee,48,49),(0x73aac611e035be35,48,58),(0x94e4e59728ad3559e,48,59),(0xf6a86cf6cdb679842,49,49),(0x5c01836d10039ac70,49,56),(0x17022a576ead7b39df,50,50),(0xa9ba96a12799f94a4,50,52),(0x43abec8d54bd4dbd6,50,53),(0x177607f03e8737f7fd,50,55),(0x7ace18da89715e871,50,57),(0x1d1c938ce950a0e324,50,59),(0x1bff26a01bc549ec7,52,52),(0x103e8637748bec8518,52,54),(0x1d907125b92a5da142,55,59)]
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
theorem conclusion : AffineWireTree.Solves t14201 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14201

namespace W113Vega13.C00.N14204
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14204
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14204.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0xc0df4af25cea676cd7c,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13802012d020904]⟩,⟨2,0x2379795ea70e0c4ef95e,0x1001010110002,[.raw 2 0x1f775ff 8 0x131020137020104]⟩,⟨2,0x27c5ab8010744728764a,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13802012b020b04]⟩,⟨2,0xb8b8316ffa422f9a816,0x1001000211001,[.raw 2 0x1f7fd7d 21 0x13a020531052d0a2c052b041e021d021402100f11]⟩,⟨2,0xb449e1f6837458d774,0x1001000111002,[.raw 2 0x1f7f57f 17 0x13a0219381e2d01290a240a1f0c1b3c0d]⟩,⟨2,0x399ee12931d2310b97e,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13601350130022408012d02]⟩,⟨2,0x17db70c724f578d7a7e,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020138020b04]⟩,⟨2,0x314d1196cc8acb115dc,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14204.length) := [(0x172193c3a6a0fe20ece,1,40),(0x3ba3a97c592ec170fbe,1,41),(0x43667dbe91647b4bf044,11,14),(0x27e441b82f2fdcd5021e,11,55),(0x94a04bad33f4787dd88,13,35),(0xbc9bcbd41b7aa623c3c,13,43),(0x3f412bb120d19144a404,13,58),(0x1a1ac109eace2250d612,14,45),(0x111e7de7865293318d86,14,52),(0x449f4fd9ad9a795fe96,14,58),(0xbee1cc8085fcfcc93d4,16,16),(0x30dc92d6c7dd9a44500,16,25),(0x277a17f9f45da267820,16,29),(0x127e1fe26477fa023c1c,16,30),(0x19e6f91692f542c314c,16,33),(0x9ff97b19f017fb1862,16,41),(0x11742794dfa2ed4398fe,16,46),(0x266d185a26fc6bc0574e,16,48),(0x6940a9471764be4c0e8,16,53),(0x83246755d040ce12c02,16,57),(0xa63ddaed151a9b656a4,20,24),(0x14d901956175e6a194a,20,53),(0x1c650e04fdbce36d4548,24,29),(0x29a7d0615677b4603b20,24,30),(0x161e52453cd028960018,24,34),(0xd312c43a329d2995a578,24,36),(0x86920c9c149aa49b152,24,39),(0x2cb46a353693e91b4f4,24,42),(0x13c69af58e4a00e3033a,24,44),(0xc3170874f52d23d9592,24,54),(0x638e05df6a196131f126,24,58),(0x118ea4f4395868d22ef8,25,35),(0x12519ded9d286107ff60,25,48),(0x213d91b2cd0b55320944,25,49),(0x1b66388c44a5b181e444,26,36),(0x47e73e62cec1df3beabc,26,58),(0x47a86b244210b997758,27,52),(0x3eb5269511970d8c978,29,29),(0xa875bcaf373b3dbbb04,29,30),(0xa867f14bf3ce5831728,29,31),(0xa854497e8b73fe59318,29,32),(0x129884d524dd86174fc,29,33),(0x18e55d1d4dbe8c4d5c36,29,44),(0x24dc75e133c5f778ab7e,29,56),(0x2a2346730b30eb6c56f0,30,36),(0x10f6f12e7697329e773c,30,46),(0xafd898de8f943438d62,31,52),(0x1159933fe2f4119329a4,32,36),(0xa1fbf330850124a5d72,32,46),(0x2bc2781c7bdb6226152e,32,49),(0x3f26e85255765c45fe2,33,46),(0x3696643d497d1c1a75d8,33,57),(0xd3667ccfc2e1d4a6004,34,41),(0x5660884e713b1801340,35,39),(0x193f9cb71bf9b221d8,35,41),(0x22eed67eb5d65ac76dd2,35,43),(0x57b6f4209a6efbb4758,36,38),(0x529ba57fc1720241b74,36,53),(0xb1675565bb5cd86b2e6,38,58),(0x35904c19839be68a2,39,39),(0xcc5764449aa73c23f0,39,44),(0x1605b1b446ecdef1520f,39,45),(0x989083fbd389419c661,39,48),(0x68e518936ef1e8f634,39,50),(0x1940c7be5d37b2c5275,39,52),(0xabe43c4e690ae935232,39,53),(0x45521552e14175504b4,40,45),(0x17668f0913514dbcad0,40,48),(0x207bd5284a5c8b04d5,40,50),(0x5368178691f4ad2587c,41,48),(0x8c8fa21968f38588036,41,53),(0xca1ae0f3e531233649,42,45),(0x5d81266cd964968958,42,52),(0x2e6b3a39da342268d9c0,43,45),(0x19302dcacd61db5ec3,43,53),(0xb3dc2b9f0f24f5195cb,46,46),(0x20478b10119231dbc36,46,50),(0x1d59c5a3d1c1cbb5cc16,46,53),(0xd4a54c6bb3089d09156,46,57),(0xf4857ae72d7f883dd2b,48,48),(0xb27ec1252184c38193,49,52),(0x2b00f54aedcac19c2b43,50,58),(0x1d26a6b9fa37d7d5476c,52,58),(0x2979db149877e7d4cf8,56,57)]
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
theorem conclusion : AffineWireTree.Solves t14204 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14204

namespace W113Vega13.C00.N14205
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14205
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14205.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,94564,0x1000100121100,[.raw 2 0x1fdf75f 12 0x13802013a01350131020b08]⟩,⟨2,0x2358f,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13802012d020904]⟩,⟨2,82084,0x1001010110002,[.raw 2 0x1f775ff 8 0x131020137020104]⟩,⟨2,0x49540,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x13102013a020304]⟩,⟨2,0x26cee,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13802012b020b04]⟩,⟨2,17534,0x111011020011,[.raw 2 0x3575ff5 12 0x13a01350131020b08013802]⟩,⟨2,0x195f4,0x1001020111001,[.raw 2 0x1f7f57d 8 0x131020304013a02]⟩,⟨2,31516,0x1001001011021,[.raw 2 0x1f7dd7d 8 0x13902013a022204]⟩,⟨2,16311,0x1001001011012,[.raw 2 0x1f7dd77 12 0x13902013a01370131022208]⟩,⟨2,49975,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14205.length) := [(4458,0,0),(7630,0,1),(7865,0,2),(6784,0,3),(8299,0,4),(7200,0,5),(7215,0,6),(7215,0,7),(7989,0,8),(7273,0,9),(7622,0,10),(8373,0,11),(7897,0,12),(4467,1,1),(7459,1,2),(8028,1,3),(7051,1,4),(7914,1,5),(7943,1,6),(7353,1,7),(7859,1,8),(8149,1,9),(7978,1,10),(8931,1,11),(7365,1,12),(4981,2,2),(7535,2,3),(6596,2,4),(7580,2,5),(7651,2,6),(8068,2,7),(7259,2,8),(9059,2,9),(6085,2,10),(7428,2,11),(8236,2,12),(4539,3,3),(7553,3,4),(8055,3,5),(8114,3,6),(7587,3,7),(8258,3,8),(7724,3,9),(7662,3,10),(7977,3,11),(7683,3,12),(0x1388ba,3,56),(4776,4,4),(7606,4,5),(7485,4,6),(7034,4,7),(8829,4,8),(6471,4,9),(8197,4,10),(7616,4,11),(7188,4,12),(0x1427e5,4,48),(4065,5,5),(8095,5,6),(7954,5,7),(7726,5,8),(8207,5,9),(7822,5,10),(7403,5,11),(7228,5,12),(4050,6,6),(7949,6,7),(7718,6,8),(8205,6,9),(7829,6,10),(7400,6,11),(7215,6,12),(4580,7,7),(6321,7,8),(8145,7,9),(8263,7,10),(6486,7,11),(8632,7,12),(0x1600af,7,57),(4795,8,8),(7246,8,9),(7205,8,10),(8646,8,11),(6559,8,12),(4811,9,9),(6771,9,10),(7200,9,11),(6881,9,12),(4781,10,10),(7717,10,11),(8243,10,12),(0x1d03b8,10,48),(5086,11,11),(7986,11,12),(0x31bda3,11,43),(0x213c0d,11,47),(0x22042f,11,55),(0x22c7c,11,57),(5189,12,12),(0x159866,13,34),(13427,13,43),(0x2846e,13,48),(0x38e14,13,57),(0x3a138,15,57),(0xe08fa,16,34),(0x50172,16,55),(0x37180,16,57),(0x2100a,19,48),(0x1e04e,21,48),(40587,23,48),(0x2c5401,24,34),(0x76bb1,24,36),(0x11b0ea,24,43),(0x112d41,24,47),(0x64abf,24,48),(0x4c604,24,55),(77709,24,56),(0x1ec0c,26,48),(2919,27,57),(0x8833c,29,35),(0x108e62,29,36),(94304,29,48),(0x32bff,29,53),(83682,29,55),(3724,29,56),(1605,33,48),(0x65c2f1,34,35),(0x1e629,34,45),(0xc7346,34,46),(0x28f8c4,34,49),(0x23a5f9,34,52),(0x179af6,34,56),(0x4d91a,34,57),(0x5e431c,34,58),(0x2034f,35,39),(0x19268d,35,46),(0x35138,35,54),(0x151a73,35,57),(0xac1bd,36,52),(0x1b3293,36,53),(25676,39,53),(64834,39,58),(1110,41,57),(0x1be809,43,45),(0x53cb9,43,52),(0x140a9d,43,53),(0x104a02,43,58),(92965,44,46),(0x2d6a7,44,56),(32946,44,57),(0x92486,45,46),(0x7e732,45,54),(0x69c6e,46,49),(843,46,55),(0x42a6f,47,48),(0x2374b3,47,53),(0xae5dd,47,58),(0x1e559,48,50),(0x68069,48,57),(0x2d0b7,49,52),(0x136802,52,55),(0x18568e,52,57),(0x1e732,53,54),(0x30503,53,56),(0x2a049d,54,58),(0xa90de,55,58),(0x730d6,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(283,![25,6,26,-12,-14,-19,-19,-11,-4,-10,-15,39,40]),(727,![1,-14,-25,-8,11,-6,-6,25,-27,-32,39,-15,40]),(630,![16,7,-40,3,39,-6,-6,-35,39,-36,15,32,-18]),(482,![24,-40,20,-27,31,-11,-11,-2,9,-7,-22,-33,-7]),(2681,![25,18,-10,-40,-5,-1,-1,2,-19,16,16,4,-21])]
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
theorem conclusion : AffineWireTree.Solves t14205 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14205

namespace W113Vega13.C00.N14207
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14207
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14207.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x1b02096f41de18b62ea94,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x13102013a020604]⟩,⟨2,0x3edb521d07f43ab7b13c,0x1001010121001,[.raw 2 0x1f7777d 31 0x1310203041e3a05391e380f35053405320f300f2d192c142b081d020d2319]⟩,⟨2,0x1643010636c39bc6054c,0x1001010120001,[.raw 2 0x1f777fd 26 0x131025f3a5f353c32232e5f2c0127012614210e0e0a0d01b415]⟩,⟨2,0x219f67ba74e5dfa69cc8,0x110110201100,[.raw 2 0x35d7f5f 14 0x139020304013501330130022408]⟩,⟨2,0x19b37c4feb7bbf70b502,0x110110001120,[.raw 2 0x35d7f5f 12 0x13a02013501330130022408]⟩,⟨2,0x1e77a144d2f7f5456dbae,0x210110001110,[.raw 2 0x3dd7f57 10 0x13a020130012f012d06]⟩,⟨2,0x4886fa895e19536ea068,0x1001010210001,[.raw 2 0x1f77dfd 27 0x13102053a0f370a3505320a2c012714241e230a22021d14011e17]⟩,⟨2,0x5dcafc8c65078ba1100a,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13601350130022408012d02]⟩,⟨2,0x8efddd8b9391393b856,0x1001120111000,[.raw 2 0x1f5f57f 16 0x13a013601350131013002240c012d02]⟩,⟨2,0x408b35342b618807430c,0x110101021100,[.raw 2 0x35ddf5f 22 0x23a01380137013501310130012c012b100131020104]⟩,⟨2,0x254512421bb500086ebe,0x1001010100112,[.raw 2 0x1f777d7 16 0x13302013a013701350131013002240c]⟩,⟨2,0x67978ff41d50347291e8,0x110101021001,[.raw 2 0x35ddf7d 37 0x13a013701350131013002240c1e3a05390f380f350f340a33053114300a2c081902181917]⟩,⟨2,0x43c20640cc6313ae4a44,0x2001010110001,[.raw 2 0x3f775fd 14 0x13102013a013701320130012b0a]⟩,⟨2,0x1819db4542bbe3a65b3e,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13802012d020904]⟩,⟨2,0xd66a5332b804cb5f5382,0x1021010100110,[.raw 2 0x1f777d7 28 0x13a01390138013501330130012b0e013a013701350131013002240c]⟩,⟨2,0x2175630636680700dd42,0x1020010101110,[.raw 2 0x1ff7757 35 0x13a0138012b0223080a3a0a3937370a3532310f30052e052c0a2b0126241d06185f19]⟩,⟨2,0x1f0375c1c63c9d424bae,0x10110201111,[.raw 2 0x3dd7f55 25 0xa39053805360f35053314241422061f021902161415013002]⟩,⟨2,0x35c96ad4c63fd81b20ee,0x110101011002,[.raw 2 0x35ddd7f 16 0x13a013701350131013002240c013302]⟩,⟨2,0xd0725ae5b4e36ff1ea98,0x121101010001,[.raw 2 0x375ddfd 35 0xa3a0a3937370a3532310f30052e052c0a2b0126241d06185f19013a0138012b022308]⟩,⟨2,0x4d6e8cba6918d2987dd4,0x2011010000111,[.raw 2 0x3d77fd5 10 0x1340201300224020306]⟩,⟨2,0x2c834f1741155b8722e8,0x1021010000111,[.raw 2 0x1f77fd5 14 0x13402013901350130022402030a]⟩,⟨2,0x54e1d622ff73f881b0ce,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d02013601350130022408]⟩,⟨2,0x9c1b83f841764317b3cc,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13802012b020b04]⟩,⟨2,0x52311b708c6fc98454c,0x110101011020,[.raw 2 0x35ddd7f 12 0x13a01350130022408013302]⟩,⟨2,0x5897cfab6440785ef1c8,0x110101011200,[.raw 2 0x35ddd7f 20 0x23a01380137013501310130012c012b10013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14207.length) := [(0xcef5c08520aaedbf48e0,13,22),(0x3954835a5a75710e120c,14,16),(0x86d5fcf6c35f12547bd0,14,22),(0x394429a39c5a718745f8,14,33),(0x2af72776632b9e6228e02,14,45),(0x21fa4ba8bc5053e9e2e,14,55),(0x30a488551ffeaa34ef7c,16,26),(0x256047138a5d42f15ba26,16,45),(0x32b9f9e773276bcfe3a1e,16,56),(0xe69c280555fa72bb5ada,16,58),(0x54024c33460304300cdc,17,53),(0x158428c63186fd32d17ac,17,56),(0x103c23b75de4368d8447c,18,46),(0x1f23b149e3c9e332cee68,18,48),(0xf825c364b76f192d9796,18,52),(0x1bee9305303abc260a18c,18,53),(0x1ee17ab34c5336eb80454,18,56),(0x401895f281ae82d431110,18,58),(0x74d9ef3dddf5f25d0cc7a,19,48),(0x3c11dc1bc3002224de248,19,52),(0x1cdfca92f552e703b842a,19,56),(0xa85d1373d1266736847c,22,46),(0x9bb186c243c6d22bb858,22,48),(0xf8904a51e4381e3c66e8,22,49),(0x46408c5a4594aa801546,22,52),(0x1ee9de2a1d13966b262a8,22,58),(0x4f3d431263452f00816a,23,57),(0x248e4afcb6c702365628,24,25),(0x317663e6b4f34cb3b710c,24,35),(0x2157990e45a4d30d4472e,24,47),(0x61bd058bf3e33dcb83be,24,53),(0x6b273e088b671027c30,25,25),(0x303502350b6be622af4a8,26,48),(0x23f3d97c144a1c9ba6a76,26,52),(0x177eac712f4e0926bb8e0,28,48),(0x9f293c74f59aa24caba8,29,29),(0x1e4e5c530015f5ac5f8e2,29,44),(0x17b893ccb3907268d2286,29,55),(0xde908b74456ac9a3ae88,30,57),(0xcdc831e98c512a08d19e,31,58),(0x274390d91e384f5692600,32,56),(0x5c691eaa6076d9f5a9ee,33,46),(0x8e262d14c17a450cbe72,33,48),(0x4abe9040ed971aee8828,33,55),(0x348b1df0f4700184a2a,35,38),(0xb70e0761cc0489e127f8,35,39),(0xc85b65c0356bd106864,36,38),(0xb438695347bcd185000,38,55),(0x26a5c70ff93e4f2375c,39,39),(0x7b1cb6a5fe6a9f624cd6,39,43),(0x1bb3123176ce7c6965aa,39,44),(0x1c1ca843615e43c628c5,39,48),(0x3a7b269fe6dbc4b9fbaa,39,54),(0x13f84f1961acc0d20838,39,56),(0x7e951ad5a9456aacbcb7,39,57),(0x3fad1bc8ac91247ef406,40,49),(0x3b0eade1bc25ad255d0a,40,53),(0x38d01630ad389d2d7877,40,55),(0x266de29d03d43e434b33,40,56),(0x411e9ca08c7d14288ba6,40,58),(0x1e2ee3f33e76b5b0f643,41,48),(0x2a404493f71316f0b55a,41,53),(0x11bba4a565ba9f7ba66a,42,45),(0x2e076b0e1343811ca80d,42,53),(0x109775fdcfb9b8069c4b,42,55),(0x579358e37066533d955e,42,56),(0x30a358d83e0d47c7571e3,46,55)]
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
theorem conclusion : AffineWireTree.Solves t14207 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14207

namespace W113Vega13.C00.N14210
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14210.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xa373230b301ccd475b1f48,0x1001010121100,[.raw 2 0x1f7775f 23 0x13b020904013c013b012e022d06240223021d02010511]⟩,⟨2,0x88f87de5d8eb5d441c90a8,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13802012d020904]⟩,⟨2,0x36d30f7210584afd731270,0x1001100111200,[.raw 2 0x1f5f57f 8 0x138020904012d02]⟩,⟨2,0x8d94b6ef19050b52441558,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13802012b020b04]⟩,⟨2,0x11dc0e7070f3c39fd0235fa,0x1001010110002,[.raw 2 0x1f775ff 8 0x131020137020104]⟩,⟨2,0x56e2cef8383fed8a5c6c64,0x110101020011,[.raw 2 0x35ddff5 23 0x13c013b012e022d06240223021d02010511013b020904]⟩,⟨2,0x7ab4533300455605f9348,0x1000010121100,[.raw 2 0x1ff775f 22 0x13b02012a01290128012701261421461d141a01af11]⟩,⟨2,0xaf2128669d0ba3c81e7bb0,0x1001000111002,[.raw 2 0x1f7f57f 21 0x13c02193b232d012a012946240a210a1f181b7811]⟩,⟨2,0xb9b30a249f043a383ed8,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13601350130022408012d02]⟩,⟨2,0x298266d1fbc3591bef4d50,0x1000010121110,[.raw 2 0x1ff7757 25 0x13b02010405390a3705350a310530052e061d021b02181413]⟩,⟨2,0x5bd5e7343bde027f201a0a,0x1001000211001,[.raw 2 0x1f7fd7d 30 0x13c023239193201fa2d01fa2c192b092901276e1e0a1d0a195a1404a617]⟩,⟨2,0x1f6b186d76303b18b222f8,0x2100100111100,[.raw 2 0x37df55f 8 0x138020b04012b02]⟩,⟨2,0x33794b47d9562c017ca9c4,0x1001210101100,[.raw 2 0x1f7775f 21 0x13602013c013b012e022d06240223021d02010511]⟩,⟨2,0x4eedfe594cb1b5092449be,0x110101001112,[.raw 2 0x35ddf57 8 0x137020104013102]⟩,⟨2,0x3c64c966bf16b967827c34,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x13a0201390203020106]⟩,⟨2,0x6716b1e62c20b61404941c,0x110110201100,[.raw 2 0x35d7f5f 10 0x139020304013a020104]⟩,⟨2,0x2a6d44a4095841c235f74c,0x121001011011,[.raw 2 0x377dd75 12 0x135020b0401390138012b06]⟩,⟨2,0x40e719122c29d66931536,0x1020110100100,[.raw 2 0x1fd77df 12 0x1390138012b060135020b04]⟩,⟨2,0x4e8a4fa6c548ea1545642e,0x1021001010011,[.raw 2 0x1f7ddf5 31 0x13c013b04380235023401320230012e022d052b0223021d07190139020304]⟩,⟨2,0x24e119b69dbbf2807efb24,0x111101200011,[.raw 2 0x355dff5 27 0x143c0a390a370a33012714241423021f021e0e1d04191917013b02]⟩,⟨2,0x2c9384c4b36477a1401bba,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xdcae5cb534ddefd87b624,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020138020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14210.length) := [(0xe473fb99ac84bb4debdac,13,16),(0x5b2ba3bd438439d7042ac,13,39),(0x26a6aab3b5d3b09d34dfc50,13,60),(0x11b296dde320a16a4882ab0,14,14),(0x8a197a0258c2f80e8d772c,14,16),(0x7adc61d77735de47ba49c,14,25),(0xea24321c647bdf0576cb64,14,31),(0x4ea6ccedcee4457570f008,14,51),(0xb0d5b4ec86660577145906,15,60),(0xe0c99dab08e7e274bcfddc,16,16),(0x246ac76ede2f78e3e45c8,16,22),(0x3fcdd79d3562f84a0e38c,16,26),(0x24307220661c7570254ed8,16,33),(0x342dfea4561aa3fb95bc0c,17,50),(0x1b6bd47da6a651751b81e4,18,48),(0x58163c3316dd4d4205eac2,18,50),(0x25cb1dc8f9d7ebee40431c,19,29),(0xccce1e4b3ae74aff8c2014,19,48),(0x230ab76de8f7bc72cda28c,19,50),(0x4b2278a5929c74f92cf320,19,53),(0x97dc01c00a6d37bf769f5e,21,54),(0xd4de46a1eca93428ea2ac,22,25),(0x979ea03577c7852da39690,24,30),(0x642ab66168344d637c5da,24,39),(0x1850a4936dcf024488b9bc,24,42),(0xd0c70243960b2683b4f7fc,24,44),(0x43206646048ac2fc5fb21c,24,57),(0xa50389c9b9e772b3b568b4,25,25),(0x184ff700578f363357b80e,25,39),(0x2894b2f2a2efbbb5c0c414,25,49),(0x169bf610c363bbead596896,25,52),(0x168262ee690e59d259ce2de,26,48),(0x2a708c085686bf98ef504c,26,50),(0x2f1cfe958da21d832a6c20c,26,56),(0x240acda77115fb6f06d4b2,26,59),(0x2a09e59caa147997020e97a,26,60),(0x20bcbf4e5344358a40d732,27,57),(0x5c526c9221b6500ab8eb30,28,46),(0x98b9d76c1758011d891894,29,29),(0x3067302dea4e4b0e536f38,29,39),(0x1fd1122469a56ce9412f76,29,42),(0xe509b67ff0b3bedd5d84ee,29,46),(0x18601f29de1af4e39ab8970,29,56),(0x2bf196e7f939d821dd9366,31,48),(0x3fb92e2deff44fd90f6c7c,31,52),(0x2eb00f87086823f781009c4,33,46),(0x26abbd6f9fe5fed3ef69e,33,48),(0x703c0586b6a1e0e159f576,33,50),(0xa79e4ea9c569e7aafe5aa6,33,60),(0x78441a19677a29ed538b2e,36,38),(0x23ce50c1b24d50b9c3d81,38,39),(0x1b031112cdfdcb6743ef64,38,48),(0x1ad18b1a43e78ba1d03736,38,54),(0x74c82b9e98ac507293b5c,38,57),(0x75c4dd7560833188ea2e6b,38,60),(0x1faafc5cb14ae14a6f085,39,39),(0x32184ec95b3da550c6ba74,39,45),(0xe383e430941cb5591cf4d,39,53),(0x2b646b50348b5a44d76c94,39,57),(0x870635a8710c1d98de4583,39,59),(0x6c42f2ee5681e480ac4f9,40,57),(0x37b62a9a2b197e384d9a24,40,59),(0x4263dabd5f0b2d2a5d973d,41,48),(0x698dfa909e6f97d192a230,41,53),(0x36eda1f3ab0db813a94686,41,57),(0x3b2397cf6c2707925f4a04,41,60),(0xa416e1d1f537a3e3a721a,42,48),(0x1a79b066497c8708cefe69,42,49),(0x3884227e624a51f096c20,42,57)]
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
theorem conclusion : AffineWireTree.Solves t14210 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14210

namespace W113Vega13.C00.N14211
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14211
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14211.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x32a73,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x13102013c020304]⟩,⟨2,0x1e843,0x1001020111001,[.raw 2 0x1f7f57d 8 0x131020304013c02]⟩,⟨2,0x29303,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13802012d020904]⟩,⟨2,66124,0x1001100111200,[.raw 2 0x1f5f57f 8 0x138020904012d02]⟩,⟨2,36828,0x1000100121100,[.raw 2 0x1fdf75f 12 0x13802013c01350131020b08]⟩,⟨2,0x1e03b,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13601350130022408012d02]⟩,⟨2,18237,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13802012b020b04]⟩,⟨2,0x1a943,0x110110201110,[.raw 2 0x35d7f57 10 0x13c0222020306013a02]⟩,⟨2,6447,0x1020110100100,[.raw 2 0x1fd77df 12 0x1390138012b060135020b04]⟩,⟨2,0x22075,0x121001011011,[.raw 2 0x377dd75 12 0x135020b0401390138012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14211.length) := [(10865,0,0),(21488,0,1),(21874,0,2),(21688,0,3),(21658,0,4),(21356,0,5),(21462,0,6),(22198,0,7),(20799,0,8),(21838,0,9),(21299,0,10),(21183,0,11),(22005,0,12),(10645,1,1),(21450,1,2),(22064,1,3),(21672,1,4),(21671,1,5),(21613,1,6),(22002,1,7),(21279,1,8),(21308,1,9),(21587,1,10),(21675,1,11),(21385,1,12),(0x256756,1,34),(0x2e9cf2,1,53),(0x1354c8,1,54),(10813,2,2),(21678,2,3),(21804,2,4),(21451,2,5),(21465,2,6),(21832,2,7),(21207,2,8),(21536,2,9),(21425,2,10),(21357,2,11),(21615,2,12),(10529,3,3),(21484,3,4),(21350,3,5),(21338,3,6),(20622,3,7),(22311,3,8),(21538,3,9),(21887,3,10),(22103,3,11),(21817,3,12),(0x180fb9,3,34),(78312,3,43),(0x2d5ceb,3,46),(0x179a21,3,49),(0x170d4c,3,52),(0x2a568e,3,56),(0x116595,3,57),(0x4b29b,3,59),(10748,4,4),(21397,4,5),(21513,4,6),(21778,4,7),(21253,4,8),(21878,4,9),(21473,4,10),(21421,4,11),(21959,4,12),(10920,5,5),(21821,5,6),(21327,5,7),(22094,5,8),(21644,5,9),(21634,5,10),(21472,5,11),(21218,5,12),(10899,6,6),(21367,6,7),(21996,6,8),(21694,6,9),(21562,6,10),(21372,6,11),(21214,6,12),(0x4f689,6,56),(10393,7,7),(21989,7,8),(21972,7,9),(21397,7,10),(21093,7,11),(21759,7,12),(10851,8,8),(21197,8,9),(21802,8,10),(21988,8,11),(21030,8,12),(10888,9,9),(21213,9,10),(20903,9,11),(21333,9,12),(10957,10,10),(22314,10,11),(21566,10,12),(11600,11,11),(21902,11,12),(0x1090e2,11,34),(0x980b9,11,53),(11010,12,12),(0x236eb,13,48),(63531,16,34),(0x1f0c5,18,56),(7761,24,34),(0x4f536,24,47),(0x6b4ae,24,53),(0x5d117,25,48),(43190,25,52),(0x9aefa,26,48),(0x2076af,29,34),(0x18aeb9,29,47),(0x5903b,29,48),(0x4f0b1,29,51),(0x26078,29,53),(0x7e10d,29,55),(0x4b2e5,29,58),(0x4e400,31,56),(24937,32,48),(12953,32,56),(0x1859df,34,36),(0x29fc7,34,39),(0x3d72d,34,46),(0xe578e,34,50),(0x516123,34,59),(0x17d68b,35,46),(0xc4d13,35,52),(0x1ea361,35,54),(0x106e8d,36,54),(33233,38,48),(1266,39,39),(2492,39,54),(401,39,55),(5527,40,48),(8803,40,56),(0x1d0cd,43,43),(0x29107,43,46),(0x5a381,43,55),(0xe7215,43,59),(0x19e39,44,54),(0x89f9b,46,53),(0x1a62f,46,55),(13560,46,56),(0x6837a,47,49),(0x5569e,47,53),(3856,47,55),(0x93399,47,57),(0x3f89ae,47,59),(0x38f40,48,48),(73099,48,49),(37973,48,50),(0x58fb9,48,53),(0x190bf3,48,56),(76032,48,59),(0xb5fd3,49,53),(0x3e2c2,50,55),(0xaf6eb,51,52),(0x896cf,51,54),(69354,52,53),(0x28d07,52,58),(2549,52,59),(0xd12c3,54,55),(0xa8f40,54,58),(0x50109,55,56),(0x148a5c,56,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(787,![23,0,8,11,17,-29,-29,-4,-26,-15,8,36,40]),(475,![13,23,9,-36,-2,-9,-8,-40,30,12,3,-2,10]),(1197,![26,-5,9,-15,16,-8,-5,12,-23,16,-22,-40,4])]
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
theorem conclusion : AffineWireTree.Solves t14211 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14211

namespace W113Vega13.C00.N14212
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14212
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14212.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x337d8d6ed69143684,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13802012b020b04]⟩,⟨2,0x37332c0f6966c39dc,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13802012d020904]⟩,⟨2,0x6c0f7a9d9769527f0,0x1001010110002,[.raw 2 0x1f775ff 8 0x131020137020104]⟩,⟨2,0x2b7ce3f11919cb9fc,0x110101000112,[.raw 2 0x35ddfd7 12 0x13b0138012d060131020304]⟩,⟨2,0xaeb56bc2ec59fdf0,0x1001010111002,[.raw 2 0x1f7757f 12 0x131020304013b0138012d06]⟩,⟨2,0xcd318719b0e8ad60,0x110110201100,[.raw 2 0x35d7f5f 10 0x139020304013a020104]⟩,⟨2,0x5318b81b8c0f0510,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13601350130022408012d02]⟩,⟨2,0xa7a5deb57faa53c0,0x1020110100100,[.raw 2 0x1fd77df 12 0x1390138012b060135020b04]⟩,⟨2,0x104abb3e107d08d78,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x13a0201390203020106]⟩,⟨2,0x22363ca48bba01bac,0x121001011011,[.raw 2 0x377dd75 12 0x135020b0401390138012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14212.length) := [(0x1e2ffcb8132b375870,1,35),(0x6c4d981049753df74,1,55),(0x2c6289438d96f94d98,3,13),(0x9024d7001fe1bdcf8,3,15),(0x11b972757214915800,3,24),(0x908d75ee1e33dad30,3,29),(0xa2d35c3c68136bc58,11,11),(0x27b22917f86df81e4,11,46),(0x2017da60d16ab8488c,11,52),(0x6e97545053a013314,11,55),(0x2c65e79fb15897ec8,13,34),(0x5c22e3c8cfef76314,13,48),(0xbb75a210a272aae44,13,56),(0x15a7fd5bddcaf9bb4,13,59),(0x40b35ca1c69294138,14,56),(0xf7f16900b0036870,16,16),(0x464b06e709a1cffd8,16,34),(0xdc1f5ed35c8978460,16,35),(0x386a8b900175afb9c,16,52),(0x173cc09a93ddb51ba,19,48),(0x37ac3a4d5799e41c2,22,48),(0x27aa9aed91070002b0,24,35),(0x353b85775086de5c8,24,36),(0x75938c93a238e235c,24,54),(0x11c9c2a0a6bceacfbc,24,56),(0x2a8dfd1fd5b9953990,24,59),(0x1e43fd002b4f2fa10,25,34),(0x6a698518d369619a0,25,43),(0x2f99b9bfaa64fb904,25,54),(0x41fde85fbac48a8c,25,56),(0x28fb900bd1d7a1f18,25,59),(0x2910db0a6cb07d014,26,48),(0x40e3f34ab02e2f62,28,48),(0xde9ccc4a61285a890,29,34),(0x4a5adc47331d0c0da,29,48),(0x4c5785c73377739b0,29,53),(0x1604fc3d8c62b82a20,29,56),(0x1535b6e2931d49b314,29,59),(0xa4e22d0323a54954,30,49),(0x4c5e84308ff33c798,31,56),(0x3ae03aaf8e9c5e94,32,48),(0x23399d1e5773624ca,33,48),(0x148cb8b5b644f7ab34,34,46),(0xb9723c31d9f59b9d8,34,49),(0x1e500ace6c4d2b2504,34,53),(0xd65233dfe0d47d40,35,39),(0x13164c81c74c0db79e,35,48),(0x4acad3531ac461c1bc,35,49),(0x28517af21b6387ed0c,36,49),(0x156478404980ff0b1c,36,53),(0x351ec3e03ba3ad9fe0,36,57),(0x1385c6746ddf38,39,39),(0x8d5b87aeb35d714,39,43),(0x9f38063b6260603c,39,53),(0xe0b70ffe6142be92,39,57),(0x5dc978aa002a824,40,49),(0x152e50d77907bc552,41,48),(0x46d8005a6a9845570,43,43),(0x63b3f31cef2950fe2,44,56),(0x423e344fa1a630b00,45,46),(0x9bd6918f4c2ef5231,45,48),(0x16fe091d0077469fda,45,52),(0x515ecb5aa8701d6c32,45,59),(0x4c1e9f9c81bfc052,46,46),(0x931ff1c78e27ac932,46,53),(0xd1b3939a6ed46a698,46,55),(0xdfc68fe5cd23a2aa,47,53),(0x2fbda908b6911c719,48,49),(0xcd2d324ce361d052,48,58),(0xae92b4336d9e05f70,49,49),(0x19bc917531a78eff66,49,53),(0xf08f60aab894f699a,49,57),(0xa18cda8e12d96c772,50,56),(0x3338df2f7ee148172,51,52),(0x904b3ce11d2239e52,52,52),(0x67da1aecbfb43e130,52,55),(0x306041473f7f64870,52,59),(0x51fd6efad2ecdd982,53,53),(0x8491e00fb7c1a3fdc,53,59),(0xd85882711e5ebd46,54,54),(0x8068ca2a0fe055bcc,54,57),(0xf0b2e6fec04b2eb0e,56,56)]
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
theorem conclusion : AffineWireTree.Solves t14212 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14212

namespace W113Vega13.C00.N14215
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14215
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14215.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1dc298bbe1db76ba,0x1001010200110,[.raw 2 0x1f77fd7 19 0x139020531052e142414230221021f061c140f]⟩,⟨2,0xf5235250d8485b4a,0x1001010100120,[.raw 2 0x1f777df 10 0x1390201350224020b06]⟩,⟨2,0x1b8f59faa0fed130,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0xcaa20e623a9b37d8,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13601350130022408012d02]⟩,⟨2,0x20756ef913200bf0,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13402012c020304]⟩,⟨2,0x4fdab17fd1f31916,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d02013601350130022408]⟩,⟨2,0x3969fd4ec30b394,0x110101011021,[.raw 2 0x35ddd7d 10 0x1350224020b06013902]⟩,⟨2,0x1ac52372b1aea87c,0x2011010001111,[.raw 2 0x3d77f55 10 0x1340203040130022404]⟩,⟨2,0x7a4a05d56c97e648,0x2001010100110,[.raw 2 0x3f777d7 8 0x13902012e020004]⟩,⟨2,0x7024d18030803754,0x1002010110001,[.raw 2 0x1ff75fd 6 0x13102013802]⟩,⟨2,0x804bdbbd8754f686,0x1001010210001,[.raw 2 0x1f77dfd 10 0x1310201380224022306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14215.length) := [(0x12c7e6560e351b80,3,24),(0x1b514e777dd5d040a,3,46),(0x10e261a6e77d33684a,3,47),(0xa227daf94939f034,11,26),(0xc06a65e66aa63538,11,29),(0x15dc3c1a00dd5bb28,11,31),(0x132b658d7d5ee6520,11,33),(0x14e61fbcb642d1fe0,11,55),(0x13a333c4bdb6338b0,14,49),(0x4d992a483e4d32c0,14,55),(0x102328a95b1d91050,17,46),(0xf8f19dec62d13b2a,18,46),(0x1964a97603f46deee,18,49),(0xca825c2845894bb4,18,57),(0x2a75433749ade74bc,22,46),(0x2d18cd98231e7fffc,22,49),(0x73ad5823cf27aecc,24,31),(0x8525adc487a3a9ea0,24,35),(0xa1669bcef9d46bbe8,24,36),(0x5eba6b7f52bb0e62,24,45),(0x1cbdfc2de567ba6b6,26,46),(0x74c71820dd8db9a2,26,52),(0x234abc7ff3660a0ba,26,57),(0x3363eaf879a05a48,29,31),(0x2bdccf0e45ab1578,29,34),(0x5788951758aa7dc,29,40),(0x5ef3a3f116435668,29,43),(0x1d45bb1ce1e80745e,29,49),(0x235b1832728a968,31,31),(0x127a727ca7f88d574,31,52),(0x2df34b17bb5e2e84,32,32),(0x316909ca8561ccccc,32,34),(0xdd0954c9af3401e8,32,35),(0x5a2806b5bcf2ce52,32,43),(0x7ba26334db4cfdb0,32,46),(0xb248b93df5c2ab72,32,48),(0xd0fd876adbd1e75e,32,57),(0xbba29bb42b851324,33,33),(0x24046a9c93fe29574,33,46),(0x8ef9c8cf0850a8ce,33,52),(0xf0de0703c8a838ae,33,57),(0x342cf636d7ad22c,34,38),(0x134a8956b178c14,34,39),(0xc7be36f5dcd4c45e,34,43),(0x4939f5160d8ae0b84,34,48),(0x581b19569dd0f6db4,34,52),(0x26540d13278c9dd2,34,53),(0x59de0b7f8bb888ce6,34,54),(0x5b642661ba70dbfc,35,52),(0x38e50c4caad19a284,35,54),(0x783c7902d34c7c970,35,57),(0x23e6aabc78c8bbfd2,36,48),(0xcf2c89e6a49f8ef2,36,56),(0xfabe9a03bb2e2d0,38,43),(0x1e0d74b46b2bb0c,39,39),(0x64d8ba2e9d2eac,39,40),(0x8f84fe74c5d382c,39,46),(0xb8effde51d8255b,39,53),(0xea941804ff250f8,40,54),(0x770922048230b118,43,53),(0xd1b4201f54a91347,44,52),(0x297cf1812b70d1b9b,45,45),(0x11293ebc6b5ad0ee4,45,52),(0x2ae71f27b1c17339,46,46),(0x20249828c0d8c7c60,46,48),(0x669658ef6a3b7117,46,50),(0x29e73323c9ad1cd7,46,53),(0x55076bc93d185591,47,47),(0x19f84ac1d175ca60b,47,48),(0xeda2ada3d7190695,47,49),(0x6ab3c384915ebef9,47,53),(0x45a8c36cff72b81e7,47,55),(0x1a94b39347f7f9c3d,48,48),(0x4ef41c49d4b6493c,48,49),(0x1f0b3a7cd900bb74b,48,55),(0x2748db43801b89ab,50,52),(0x5fe4e754be347e63,50,57),(0x3448f69678690620c,52,55),(0x1a6cefc7600e81b8,53,54),(0x4d284d1b40aad568d,55,56)]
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
theorem conclusion : AffineWireTree.Solves t14215 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14215

namespace W113Vega13.C00.N14217
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14217
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14217.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x8c28cc2bcbea2db36c4,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13601350130022408012d02]⟩,⟨2,0x67a62b9619a148310d8,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x13102013a0138012d022408]⟩,⟨2,0x6cc261ef411d3f57a6c,0x1001020111000,[.raw 2 0x1f7f57f 21 0x13a023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x37f72954a9a1cf7af7c,0x1001010121000,[.raw 2 0x1f7777f 33 0x13a0203a93432323231192e4b2d03a92c012a0e29322402ca210a20281d079d19]⟩,⟨2,0x1d2b5f7b2a50e99ba46,0x1001010100112,[.raw 2 0x1f777d7 6 0x13302013902]⟩,⟨2,0x5e463f496d034740c7e,0x110101021001,[.raw 2 0x35ddf7d 25 0x13902053819370f34053205300a2d0a2c0220041a04182315]⟩,⟨2,0x4bab98c61cea0f5e8,0x110101020111,[.raw 2 0x35ddfd5 33 0x3a93432323231192e4b2d03a92c012a0e29322402ca210a20281d079d19013a02]⟩,⟨2,0x3e5d61d2c4264dbd332,0x2011010000111,[.raw 2 0x3d77fd5 10 0x1340201300224020306]⟩,⟨2,0x1c7437517f92e03ea74,0x110101011002,[.raw 2 0x35ddd7f 6 0x13902013302]⟩,⟨2,0xf4577e912df1611b8a,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d02013601350130022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14217.length) := [(0x330c97c593c8c7fd8778,3,16),(0x18e42993d7232fb75366,3,46),(0x1d778143942572addb0,11,16),(0x7a7a7a21cc18841e290,13,48),(0x4b04a20599ae7199c0e,14,48),(0x373c618c91e5d7ca566,14,52),(0x62d2e1c1c49ec4113d6,15,47),(0x893413d05feb647228a,16,58),(0xc7dbae72b34d53b71c4,17,34),(0x96fdc3bf1a157aeacb0,17,36),(0xf6af87f5a48bf102a58,17,48),(0x1c9f168f45edeef3ba0,18,36),(0x64448a00211abd2d10,18,52),(0x11f9e292566f39a1291a,18,55),(0x1ad6024fbd91763c5ebc,20,35),(0x9a4173d699d42785262,21,48),(0x457a9d50e0266f8bb7c,22,36),(0x79588001bad2d191eee,22,46),(0xe1a91d9ecc196707514,22,52),(0x508f036f3e83371ec58,24,35),(0x354d96ae35dae439ba4,24,51),(0x36539c9d402d7da9980,25,52),(0x3f27a4afbc9818241c6,25,54),(0x8730a0162343fc51794,25,58),(0x134644a195d35c447334,26,48),(0x875365447d502222622,26,50),(0x95170b1910dc65a21de,26,55),(0x37eabe23b8fd66f811c,27,51),(0x3ac98507bbcdd24fb7c,28,34),(0x109139c6b629ece9b394,28,36),(0xe7c31a44922c798394,28,43),(0x4471aafb98c8b3c5ab4,29,29),(0x1eec29ceae71b970fdc8,29,35),(0x1dc8f46e0645ae97ea,29,39),(0x6d510ffc5446ac7bc0,29,42),(0x7bf41a410991e6084d8,29,43),(0x9e26f50d84194141de2,29,51),(0x71e306b3ace457e52d4,30,54),(0xccd2b4d1fa018730620,31,36),(0xb630604ebf1ee25a9aa,31,52),(0x57689eda7ddc65a2cf8,32,43),(0xb9713251173c6a7230,32,53),(0xa5463f808278ebb27fe,33,47),(0xb5e44fde5b461abbec0,33,48),(0x1789004ced6ef8fde7a,33,50),(0x227675ace1e16b4783a,34,38),(0x16d5f38b1397ffd7a94,34,39),(0x49aac328f25d9eb2a38,34,53),(0x3a44da60a76f09c5a7ea,35,47),(0x4c09d668deb38c5dc60,36,39),(0x142bd5530b1ce76551b8,36,53),(0x122aba89556454e965b8,36,56),(0x315474bdb6e1afbaa9,38,43),(0xc723b2620fe7d83ee7,38,48),(0x7e01b0044d309f41e,39,39),(0x968e7f9c0307969b05,39,43),(0xe21342c9d41dfd832b,39,44),(0x2d69347ef889ff3ef,39,54),(0x14a1c83bc02df57e52,40,43),(0x3a8b305f46e02ec896,40,58),(0x4a86bc674d2dd5ac45,42,54),(0x1149bae18c28d0619d25,43,54),(0x37612be94f4abcc85d3,44,50),(0x33ecfadd80cf89f9d4e,44,51),(0xfcda95e7099dcd3a86c,44,54),(0x2a15a139bfd8842e441,45,52),(0x2b292f13d9fe0eb6184,46,46),(0x2a12e50e250efbc6442c,46,47),(0x6f3e2cdb4b1b30031d7,46,53),(0x52685f529317f69e8e6,46,57),(0x7b1fd962336bcf8ccea,47,49),(0x14b786b9c6501070dfa4,47,50),(0x18d0c045ed4fbc381803,47,57),(0x27f19837b3b3a2546bfc,47,58),(0x1804b7f5beb84686117c,49,51),(0xa50eb73ad9d07c6df25,49,53),(0x37a5bd8dd8006213165,49,55),(0x1165b938c3587227159f,50,50),(0x3e06deba431aab1b89b,51,51),(0x16ffd7f0981d45cf83,51,55),(0xe77146f6ae5e9c22174,54,55),(0xbe0204ceddf4e1632c,58,58)]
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
theorem conclusion : AffineWireTree.Solves t14217 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14217

namespace W113Vega13.C00.N14218
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14218
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14218.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,65045,0x1001010110002,[.raw 2 0x1f775ff 8 0x13102013a020304]⟩,⟨2,0x3703c,0x1001010111002,[.raw 2 0x1f7757f 8 0x131020304013a02]⟩,⟨2,24384,0x1001210111000,[.raw 2 0x1f7757f 10 0x1390137013606013a02]⟩,⟨2,0x264bb,0x1001010100112,[.raw 2 0x1f777d7 6 0x13302013902]⟩,⟨2,0x21c86,0x110101021001,[.raw 2 0x35ddf7d 25 0x13902053819370f34053205300a2d0a2c0220041a04182315]⟩,⟨2,36027,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d02013601350130022408]⟩,⟨2,0x3b7c0,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13601350130022408012d02]⟩,⟨2,2426,0x110201000111,[.raw 2 0x35fdfd5 10 0x13a0201390137013606]⟩,⟨2,11088,0x2011010000111,[.raw 2 0x3d77fd5 10 0x1340201300224020306]⟩,⟨2,63308,0x110101011002,[.raw 2 0x35ddd7f 6 0x13902013302]⟩,⟨2,33501,0x110201010011,[.raw 2 0x35fddf5 10 0x13a0139013706013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14218.length) := [(11163,0,0),(23300,0,1),(23255,0,2),(23603,0,3),(23245,0,4),(24381,0,5),(23268,0,6),(23600,0,7),(24455,0,8),(23219,0,9),(23901,0,10),(23679,0,11),(23140,0,12),(11358,1,1),(23153,1,2),(24061,1,3),(23015,1,4),(24107,1,5),(23510,1,6),(23850,1,7),(23593,1,8),(23735,1,9),(24011,1,10),(23187,1,11),(23566,1,12),(10756,2,2),(24058,2,3),(24556,2,4),(23298,2,5),(24339,2,6),(24177,2,7),(24517,2,8),(22931,2,9),(23356,2,10),(22412,2,11),(22915,2,12),(10531,3,3),(22622,3,4),(23177,3,5),(24070,3,6),(23845,3,7),(23555,3,8),(24215,3,9),(23900,3,10),(23906,3,11),(22639,3,12),(0x889401,3,34),(0x42ecf5,3,46),(0x51098,3,50),(0x668b3b,3,55),(10735,4,4),(24294,4,5),(23293,4,6),(23837,4,7),(23035,4,8),(24517,4,9),(24542,4,10),(24230,4,11),(23573,4,12),(11239,5,5),(23899,5,6),(23443,5,7),(23239,5,8),(23389,5,9),(22924,5,10),(23454,5,11),(23473,5,12),(11435,6,6),(23232,6,7),(23339,6,8),(23437,6,9),(23267,6,10),(24001,6,11),(24046,6,12),(11475,7,7),(23118,7,8),(23346,7,9),(23295,7,10),(23549,7,11),(23878,7,12),(11056,8,8),(24072,8,9),(23668,8,10),(23676,8,11),(24228,8,12),(11427,9,9),(23010,9,10),(23324,9,11),(23490,9,12),(11324,10,10),(23806,10,11),(23697,10,12),(11229,11,11),(23219,11,12),(11371,11,39),(11370,12,12),(0x4ad2d,13,48),(0x1e4c4,15,48),(0x1af20,18,55),(0x2cc20,19,48),(0x3af10,21,48),(0x26b61,22,48),(0xde833,24,36),(22460,24,39),(2908,24,43),(0x2c6f0,24,47),(56876,24,50),(0xb29bd,24,51),(0x2419b,26,48),(62716,28,48),(0x31e99,29,43),(87461,29,48),(0x3af8d,29,52),(0x58d7b,31,52),(0x3682c,32,47),(0x6b0f0,32,48),(30950,32,51),(67092,32,54),(91685,32,58),(0x11f97e,34,43),(0x67f39,34,47),(0x27cdd0,34,49),(0xbd546,34,53),(0x142811,34,57),(0xfe594,35,47),(0x181ad6,35,52),(0x558ef0,35,54),(0x2492ab,35,55),(0x2e50f,36,46),(0x57d23,36,52),(0xac64a,36,53),(0x1846e3,36,56),(3917,39,44),(44028,39,46),(33391,39,49),(10176,39,52),(12472,43,49),(0x8ffff,43,52),(85882,44,52),(0x418dd,44,55),(87567,44,58),(0x57d0f,45,58),(0x174bd5,46,47),(0x2dc49,46,50),(0x3c7d5,46,51),(0x27136,46,58),(87710,47,48),(0x58c28,47,49),(13907,47,53),(0xbcb9e,47,55),(0xbd037,48,49),(0x6cb8e,48,53),(0xd952b,48,55),(0x5a70d,49,50),(0x577df,49,51),(10194,49,52),(0xdc01b,49,58),(57011,50,50),(0xfa56c,51,55),(0x2c1d2,52,54),(0x21bb0,53,55),(0xa253e,54,55),(0x13d4c7,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(25,![23,23,17,25,16,-25,-22,-5,-16,-12,-40,40,30]),(594,![12,-8,-17,40,6,8,-1,-15,-30,-3,25,-21,17]),(0x1c03c,![4,0,-1,-3,0,-3,2,1,-2,2,0,-1,0]),(1130,![40,5,-7,-27,-1,-29,21,6,-25,17,4,-8,-4]),(673,![1,-10,35,-6,-40,16,-13,-1,-21,21,15,17,13]),(875,![23,19,39,24,33,-16,-16,-40,-31,-10,-22,-6,25]),(4468,![4,-25,-21,40,8,5,-1,9,2,-3,-4,-15,11]),(31,![36,8,-36,-5,7,-3,-16,-13,-22,12,40,11,-4])]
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
theorem conclusion : AffineWireTree.Solves t14218 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14218

namespace W113Vega13.C00.N14220
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14220
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14220.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1a1aeddfb2a124a45932,0x1001010101120,[.raw 2 0x1f7775f 21 0x1390205380532052e052d0a240a23021f081d1411]⟩,⟨2,0x26831b4c71bdfcce076,0x1001010201110,[.raw 2 0x1f77f57 25 0x139021e38052e012a1424142302210a20021f0a1d081c3215]⟩,⟨2,0x5f6cf3f3a360d945ba0,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13402012c020304]⟩,⟨2,0x9fe28c2b2fd117aa3b4,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13601350130022408012d02]⟩,⟨2,0x5fa0901eee84f7d0d76,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x4df57cf7dd96de1a558,0x110101210001,[.raw 2 0x35dddfd 25 0x1e38052e012a1424142302210a20021f0a1d081c3215013902]⟩,⟨2,0xa5a142d225f253811c4,0x1001210101100,[.raw 2 0x1f7775f 21 0x1360205380532052e052d0a240a23021f081d1411]⟩,⟨2,0x64e62e869c3253482c,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d02013601350130022408]⟩,⟨2,0xa5fd64569a706edfdcc,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x5a0106330e9ade2776a,0x2011010000111,[.raw 2 0x3d77fd5 10 0x1340201300224020306]⟩,⟨2,0xda9d64ce526d09c70a,0x2100101111000,[.raw 2 0x37dd57f 10 0x1300224020306013402]⟩,⟨2,0x51bbd56328e795eb140,0x110101010021,[.raw 2 0x35dddfd 21 0x5380532052e052d0a240a23021f081d1411013902]⟩,⟨2,0x158be8fe734cfe5847a,0x2100101110000,[.raw 2 0x37dd5ff 10 0x1300224040134020304]⟩,⟨2,0x35259becb8abd700a90,0x1100102110000,[.raw 2 0x17df5ff 12 0x13002240401360135012d06]⟩,⟨2,0x5056822a5145c1aa22,0x1000010120001,[.raw 2 0x1ff77fd 27 0x138021e3905350a2e052d04210820021f0e1d0818040e0a0b1e17]⟩,⟨2,0x80a1d6caf69ecd2c692,0x1000010121001,[.raw 2 0x1ff777d 23 0x1380203040a390534052e052d052c0220061d02180a11]⟩,⟨2,0x3d8a0fea62b1f7dee18,0x110201010011,[.raw 2 0x35fddf5 21 0x5380532052e052d0a240a23021f081d1411013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14220.length) := [(0x527e7888130188ea628,3,40),(0x1fc154013db7bc47f58,11,42),(0x736b87b42458b8510cc,13,14),(0x5fd2e87766f5cee7d0c,13,31),(0x3eba5bd6030f48fce74,14,14),(0xf4c7996458658e38598,14,45),(0x11442254ac5954c5866,14,55),(0x160d231eed34dec02adc,14,56),(0xc9cc5d0d3864a69058,15,31),(0x541526c58229f0117a,15,57),(0xc9cc5d0d3864a69058,16,17),(0xc9cc5d0d3864a69058,16,22),(0x21a20f823410c66d64,16,33),(0x152ee7865d02600956c0,17,48),(0x2ecc035313ddbf531bf8,17,56),(0xe63ad767c6c2ec7ad06,17,57),(0x1e1e42a350cef55d2b4,18,24),(0x1cf919238c11b5ef8c6a,18,46),(0x11f236312332360f77e6,18,48),(0x8f85b11368504cb7f1e,18,55),(0x19efe02931687ca923e6,18,57),(0xc694d95341b38f7b8d8,19,24),(0x2ac4d0a440fb0b2b1758,22,56),(0x13b62d826fa9b49efd44,24,35),(0x1182e551734120262c0,24,39),(0x3652158f9503156f1c8,24,48),(0x10f67ffb1ffced4da17a,24,56),(0x18fb801738137414a972,26,46),(0x3bed6548ca89f601e038,26,56),(0x3ed7802896ca464a127e,26,57),(0x21bc485f14ccf4ba3c58,27,29),(0x279d3874c98732ab5c8a,27,56),(0x5d9114a699f0d8eb124,29,29),(0x575f0eb68c5780a114,29,40),(0x35f428ea03e8a00aa4,29,41),(0x755a38660e40221838,29,42),(0x370d6ef14c2948d7bbe6,29,48),(0x2abc66f8f8d11fdac05c,29,56),(0x48eb7dd3c73e5775354,30,52),(0x36bd62e507951816f184,30,54),(0x8b650497bb831e6aa4c,31,33),(0x1a26b9563295fdcb618,31,38),(0x1877f4fc19f856df334e,31,45),(0x180720670c8a9cb1be2e,31,46),(0x9f415f5a06fc69001d4,32,32),(0x10757645c9959ee8620,32,39),(0x3b5c4c4a5775781159e,32,44),(0x1c6e80aa81d8a721586,32,54),(0x1e6f4891767e5d0ece28,33,44),(0xadad457546074944500,33,46),(0x23096524e27265718fb6,33,50),(0x2b4ed2fb411b5b25238,33,56),(0x567772dc299205e6f86,34,39),(0x2d673105c12b3f86690,34,40),(0x15b20435b7f2ae9196a,36,38),(0x29fbfc13ba66aa770,38,39),(0x52d682a94c8dc1443f9,38,56),(0x4b1e28725cbf018f3dd,39,48),(0xbc72bc33e2fe67c392,39,49),(0x27040d35959363dc56a,39,52),(0x2b3bb96e14c902f37c3,39,53),(0x3d002724d3473a974ae,39,54),(0x58f830634c60ccd8d39,39,57),(0x3c16b393b5f5875407,40,48),(0x162d1044d7c55ca97ef,40,53),(0x46a3f6848235a3b278a,40,54),(0x4e85f6a4dbc4dd0cfdd,40,56),(0x29a0b6c54f35ba07983,40,57),(0x7f836b01d6dca35afc,42,48),(0x1307db74d3bd70be3c2,42,53),(0x6227c7836e92b202c0,42,57)]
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
theorem conclusion : AffineWireTree.Solves t14220 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14220

namespace W113Vega13.C00.N14221
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14221
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14221.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,14247,0x1001120111000,[.raw 2 0x1f5f57f 12 0x13901370136020308012d02]⟩,⟨2,0x3106a,0x1001010101112,[.raw 2 0x1f77757 8 0x133020304013902]⟩,⟨2,0x503a1,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13601350130022408012d02]⟩,⟨2,0x1fe94,0x2011010000111,[.raw 2 0x3d77fd5 10 0x1340201300224020306]⟩,⟨2,0x1fa3d,0x110101020001,[.raw 2 0x35ddffd 10 0x1390201370203020206]⟩,⟨2,27809,0x110101021001,[.raw 2 0x35ddf7d 10 0x1390203040137020204]⟩,⟨2,94914,0x1001010100112,[.raw 2 0x1f777d7 8 0x133020139020304]⟩,⟨2,16479,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d02013601350130022408]⟩,⟨2,7279,0x110101010002,[.raw 2 0x35dddff 8 0x139020133020304]⟩,⟨2,180,0x110101011002,[.raw 2 0x35ddd7f 8 0x139020304013302]⟩,⟨2,25041,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,24328,0x110201010011,[.raw 2 0x35fddf5 25 0x5390538053505320530052d0a24021f061d02101415013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14221.length) := [(26201,0,0),(51361,0,1),(51416,0,2),(51362,0,3),(51080,0,4),(50845,0,5),(51329,0,6),(51504,0,7),(50228,0,8),(52491,0,9),(51357,0,10),(51302,0,11),(51244,0,12),(25667,1,1),(51397,1,2),(51281,1,3),(51291,1,4),(51226,1,5),(51366,1,6),(51425,1,7),(51219,1,8),(51366,1,9),(51210,1,10),(51449,1,11),(51191,1,12),(25759,2,2),(51282,2,3),(51445,2,4),(51162,2,5),(51387,2,6),(51760,2,7),(51160,2,8),(51388,2,9),(50905,2,10),(51624,2,11),(51015,2,12),(0x840d63,3,3),(51343,3,4),(51284,3,5),(51289,3,6),(51296,3,7),(51274,3,8),(51244,3,9),(51297,3,10),(51300,3,11),(51285,3,12),(0x3229e,3,39),(0x230462,3,46),(0x319f09,3,47),(0x3664c3,3,48),(0x68a1ce,3,50),(0x1e8e0f,3,52),(0x131a74,3,54),(0x403e41,3,56),(25943,4,4),(51179,4,5),(51361,4,6),(51849,4,7),(51709,4,8),(51025,4,9),(50545,4,10),(51666,4,11),(50888,4,12),(25807,5,5),(51184,5,6),(50926,5,7),(51656,5,8),(50872,5,9),(51620,5,10),(51001,5,11),(51599,5,12),(25695,6,6),(51581,6,7),(51261,6,8),(51378,6,9),(51052,6,10),(51547,6,11),(51127,6,12),(26173,7,7),(51222,7,8),(51420,7,9),(50235,7,10),(52160,7,11),(50477,7,12),(26221,8,8),(50134,8,9),(51037,8,10),(51326,8,11),(51269,8,12),(26205,9,9),(51492,9,10),(51399,9,11),(51191,9,12),(0xe5d54,9,53),(0x11c576,9,56),(26239,10,10),(50453,10,11),(52155,10,12),(26001,11,11),(50718,11,12),(0x2b52c,11,53),(0xb5502,11,56),(25916,12,12),(0x3d66f,14,55),(61372,16,48),(0x72ecc,17,55),(0x3400d,18,48),(26434,20,56),(0x202c9,22,48),(0x1f955,22,56),(0x48aa9,24,31),(53436,24,39),(0x1fa35,24,44),(58742,24,50),(76573,24,55),(0x107849,24,56),(0x689d1,29,46),(0x743f6,29,55),(26208,31,46),(94088,32,50),(93932,32,51),(0xb2ea3,33,55),(0xd72fd,34,34),(43648,34,39),(0x4641d,34,46),(88525,34,47),(0x19a38,34,50),(0xcca1f,34,52),(0x89010,34,53),(0xebd88,34,54),(0x14c3a2,34,56),(0xd1033,35,48),(0x4b616,35,50),(0x457019,35,54),(4208,39,47),(41838,39,48),(49979,39,52),(15726,39,53),(5159,39,54),(22349,39,57),(0x7b5f3,44,50),(0x18f79,44,54),(0x77499,44,55),(0xbb8b0,45,45),(10402,46,51),(0xfb2c9,46,56),(0xcb904,47,48),(0xdc5dd,47,56),(0x77aae,48,48),(80548,48,50),(0x23a80,48,51),(0xbe144,48,54),(0xa2aea,48,55),(0x69afa,48,56),(52098,50,50),(0x19b77a,50,54),(0x1a49fc,51,55),(0x22249,52,53),(0x83ab1,52,55),(0xa0b4a,52,56),(0x2a6b2,53,54),(103,53,55),(0x124688,53,56),(61568,54,54),(0xc0cce,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x37dd9,![0,1,4,0,1,-1,0,-2,-2,-2,-1,0,2]),(606,![7,5,15,0,21,-15,10,39,-2,6,-40,31,-29]),(536,![39,2,2,0,-14,-13,1,0,-40,40,11,-2,2]),(20226,![4,-4,1,0,-1,2,0,-3,0,-3,1,4,-2])]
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
theorem conclusion : AffineWireTree.Solves t14221 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14221

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve14221 : AffineWireTree.Solves t14221 goal := N14221.conclusion
theorem solve14220 : AffineWireTree.Solves t14220 goal := N14220.conclusion
theorem solve14219 : AffineWireTree.Solves t14219 goal := AffineWireTree.combine t14219 l14219 goal solve14220 solve14221
theorem solve14218 : AffineWireTree.Solves t14218 goal := N14218.conclusion
theorem solve14217 : AffineWireTree.Solves t14217 goal := N14217.conclusion
theorem solve14216 : AffineWireTree.Solves t14216 goal := AffineWireTree.combine t14216 l14216 goal solve14217 solve14218
theorem solve14215 : AffineWireTree.Solves t14215 goal := N14215.conclusion
theorem solve14214 : AffineWireTree.Solves t14214 goal := AffineWireTree.combine t14214 l14214 goal solve14215 solve14216
theorem solve14213 : AffineWireTree.Solves t14213 goal := AffineWireTree.combine t14213 l14213 goal solve14214 solve14219
theorem solve14212 : AffineWireTree.Solves t14212 goal := N14212.conclusion
theorem solve14211 : AffineWireTree.Solves t14211 goal := N14211.conclusion
theorem solve14210 : AffineWireTree.Solves t14210 goal := N14210.conclusion
theorem solve14209 : AffineWireTree.Solves t14209 goal := AffineWireTree.combine t14209 l14209 goal solve14210 solve14211
theorem solve14208 : AffineWireTree.Solves t14208 goal := AffineWireTree.combine t14208 l14208 goal solve14209 solve14212
theorem solve14207 : AffineWireTree.Solves t14207 goal := N14207.conclusion
theorem solve14206 : AffineWireTree.Solves t14206 goal := AffineWireTree.combine t14206 l14206 goal solve14207 solve14208
theorem solve14205 : AffineWireTree.Solves t14205 goal := N14205.conclusion
theorem solve14204 : AffineWireTree.Solves t14204 goal := N14204.conclusion
theorem solve14203 : AffineWireTree.Solves t14203 goal := AffineWireTree.combine t14203 l14203 goal solve14204 solve14205
theorem solve14202 : AffineWireTree.Solves t14202 goal := AffineWireTree.combine t14202 l14202 goal solve14203 solve14206
theorem solve14201 : AffineWireTree.Solves t14201 goal := N14201.conclusion
theorem solve14200 : AffineWireTree.Solves t14200 goal := N14200.conclusion
theorem solve14199 : AffineWireTree.Solves t14199 goal := AffineWireTree.combine t14199 l14199 goal solve14200 solve14201
theorem solve14198 : AffineWireTree.Solves t14198 goal := N14198.conclusion
theorem solve14197 : AffineWireTree.Solves t14197 goal := N14197.conclusion
theorem solve14196 : AffineWireTree.Solves t14196 goal := AffineWireTree.combine t14196 l14196 goal solve14197 solve14198
theorem solve14195 : AffineWireTree.Solves t14195 goal := AffineWireTree.combine t14195 l14195 goal solve14196 solve14199
theorem solve14194 : AffineWireTree.Solves t14194 goal := N14194.conclusion
theorem solve14193 : AffineWireTree.Solves t14193 goal := N14193.conclusion
theorem solve14192 : AffineWireTree.Solves t14192 goal := AffineWireTree.combine t14192 l14192 goal solve14193 solve14194
theorem solve14191 : AffineWireTree.Solves t14191 goal := N14191.conclusion
theorem solve14190 : AffineWireTree.Solves t14190 goal := N14190.conclusion
theorem solve14189 : AffineWireTree.Solves t14189 goal := AffineWireTree.combine t14189 l14189 goal solve14190 solve14191
theorem solve14188 : AffineWireTree.Solves t14188 goal := N14188.conclusion
theorem solve14187 : AffineWireTree.Solves t14187 goal := AffineWireTree.combine t14187 l14187 goal solve14188 solve14189
theorem solve14186 : AffineWireTree.Solves t14186 goal := AffineWireTree.combine t14186 l14186 goal solve14187 solve14192
theorem solve14185 : AffineWireTree.Solves t14185 goal := N14185.conclusion
theorem solve14184 : AffineWireTree.Solves t14184 goal := N14184.conclusion
theorem solve14183 : AffineWireTree.Solves t14183 goal := N14183.conclusion
theorem solve14182 : AffineWireTree.Solves t14182 goal := AffineWireTree.combine t14182 l14182 goal solve14183 solve14184
theorem solve14181 : AffineWireTree.Solves t14181 goal := AffineWireTree.combine t14181 l14181 goal solve14182 solve14185
theorem solve14180 : AffineWireTree.Solves t14180 goal := N14180.conclusion
theorem solve14179 : AffineWireTree.Solves t14179 goal := AffineWireTree.combine t14179 l14179 goal solve14180 solve14181
theorem solve14178 : AffineWireTree.Solves t14178 goal := AffineWireTree.combine t14178 l14178 goal solve14179 solve14186
theorem solve14177 : AffineWireTree.Solves t14177 goal := AffineWireTree.combine t14177 l14177 goal solve14178 solve14195
theorem solve14176 : AffineWireTree.Solves t14176 goal := AffineWireTree.combine t14176 l14176 goal solve14177 solve14202
theorem solve14175 : AffineWireTree.Solves t14175 goal := AffineWireTree.combine t14175 l14175 goal solve14176 solve14213
theorem solve14174 : AffineWireTree.Solves t14174 goal := N14174.conclusion
theorem solve14173 : AffineWireTree.Solves t14173 goal := N14173.conclusion
theorem solve14172 : AffineWireTree.Solves t14172 goal := N14172.conclusion
theorem solve14171 : AffineWireTree.Solves t14171 goal := N14171.conclusion
theorem solve14170 : AffineWireTree.Solves t14170 goal := AffineWireTree.combine t14170 l14170 goal solve14171 solve14172
theorem solve14169 : AffineWireTree.Solves t14169 goal := AffineWireTree.combine t14169 l14169 goal solve14170 solve14173
theorem solve14168 : AffineWireTree.Solves t14168 goal := N14168.conclusion
theorem solve14167 : AffineWireTree.Solves t14167 goal := N14167.conclusion
theorem solve14166 : AffineWireTree.Solves t14166 goal := AffineWireTree.combine t14166 l14166 goal solve14167 solve14168
theorem solve14165 : AffineWireTree.Solves t14165 goal := AffineWireTree.combine t14165 l14165 goal solve14166 solve14169
theorem solve14164 : AffineWireTree.Solves t14164 goal := AffineWireTree.combine t14164 l14164 goal solve14165 solve14174
theorem solve14163 : AffineWireTree.Solves t14163 goal := N14163.conclusion
theorem solve14162 : AffineWireTree.Solves t14162 goal := AffineWireTree.combine t14162 l14162 goal solve14163 solve14164
theorem solve14161 : AffineWireTree.Solves t14161 goal := N14161.conclusion
theorem solve14160 : AffineWireTree.Solves t14160 goal := N14160.conclusion
theorem solve14159 : AffineWireTree.Solves t14159 goal := N14159.conclusion
theorem solve14158 : AffineWireTree.Solves t14158 goal := AffineWireTree.combine t14158 l14158 goal solve14159 solve14160
theorem solve14157 : AffineWireTree.Solves t14157 goal := AffineWireTree.combine t14157 l14157 goal solve14158 solve14161
theorem solve14156 : AffineWireTree.Solves t14156 goal := N14156.conclusion
theorem solve14155 : AffineWireTree.Solves t14155 goal := N14155.conclusion
theorem solve14154 : AffineWireTree.Solves t14154 goal := AffineWireTree.combine t14154 l14154 goal solve14155 solve14156
theorem solve14153 : AffineWireTree.Solves t14153 goal := AffineWireTree.combine t14153 l14153 goal solve14154 solve14157
theorem solve14152 : AffineWireTree.Solves t14152 goal := N14152.conclusion
theorem solve14151 : AffineWireTree.Solves t14151 goal := N14151.conclusion
theorem solve14150 : AffineWireTree.Solves t14150 goal := N14150.conclusion
theorem solve14149 : AffineWireTree.Solves t14149 goal := AffineWireTree.combine t14149 l14149 goal solve14150 solve14151
theorem solve14148 : AffineWireTree.Solves t14148 goal := AffineWireTree.combine t14148 l14148 goal solve14149 solve14152
theorem solve14147 : AffineWireTree.Solves t14147 goal := N14147.conclusion
theorem solve14146 : AffineWireTree.Solves t14146 goal := AffineWireTree.combine t14146 l14146 goal solve14147 solve14148
theorem solve14145 : AffineWireTree.Solves t14145 goal := AffineWireTree.combine t14145 l14145 goal solve14146 solve14153
theorem solve14144 : AffineWireTree.Solves t14144 goal := AffineWireTree.combine t14144 l14144 goal solve14145 solve14162
theorem solve14143 : AffineWireTree.Solves t14143 goal := N14143.conclusion
theorem solve14142 : AffineWireTree.Solves t14142 goal := AffineWireTree.combine t14142 l14142 goal solve14143 solve14144
theorem solve14141 : AffineWireTree.Solves t14141 goal := N14141.conclusion
theorem solve14140 : AffineWireTree.Solves t14140 goal := N14140.conclusion
theorem solve14139 : AffineWireTree.Solves t14139 goal := AffineWireTree.combine t14139 l14139 goal solve14140 solve14141
theorem solve14138 : AffineWireTree.Solves t14138 goal := N14138.conclusion
theorem solve14137 : AffineWireTree.Solves t14137 goal := N14137.conclusion
theorem solve14136 : AffineWireTree.Solves t14136 goal := AffineWireTree.combine t14136 l14136 goal solve14137 solve14138
theorem solve14135 : AffineWireTree.Solves t14135 goal := AffineWireTree.combine t14135 l14135 goal solve14136 solve14139
theorem solve14134 : AffineWireTree.Solves t14134 goal := N14134.conclusion
theorem solve14133 : AffineWireTree.Solves t14133 goal := AffineWireTree.combine t14133 l14133 goal solve14134 solve14135
theorem solve14132 : AffineWireTree.Solves t14132 goal := AffineWireTree.combine t14132 l14132 goal solve14133 solve14142
theorem solve14131 : AffineWireTree.Solves t14131 goal := AffineWireTree.combine t14131 l14131 goal solve14132 solve14175
theorem solve14130 : AffineWireTree.Solves t14130 goal := N14130.conclusion
theorem solve14129 : AffineWireTree.Solves t14129 goal := N14129.conclusion
theorem solve14128 : AffineWireTree.Solves t14128 goal := N14128.conclusion
theorem solve14127 : AffineWireTree.Solves t14127 goal := N14127.conclusion
theorem solve14126 : AffineWireTree.Solves t14126 goal := N14126.conclusion
theorem solve14125 : AffineWireTree.Solves t14125 goal := AffineWireTree.combine t14125 l14125 goal solve14126 solve14127
theorem solve14124 : AffineWireTree.Solves t14124 goal := AffineWireTree.combine t14124 l14124 goal solve14125 solve14128
theorem solve14123 : AffineWireTree.Solves t14123 goal := AffineWireTree.combine t14123 l14123 goal solve14124 solve14129
theorem solve14122 : AffineWireTree.Solves t14122 goal := AffineWireTree.combine t14122 l14122 goal solve14123 solve14130
theorem solve14121 : AffineWireTree.Solves t14121 goal := N14121.conclusion
theorem solve14120 : AffineWireTree.Solves t14120 goal := N14120.conclusion
theorem solve14119 : AffineWireTree.Solves t14119 goal := AffineWireTree.combine t14119 l14119 goal solve14120 solve14121
theorem solve14118 : AffineWireTree.Solves t14118 goal := N14118.conclusion
theorem solve14117 : AffineWireTree.Solves t14117 goal := N14117.conclusion
theorem solve14116 : AffineWireTree.Solves t14116 goal := N14116.conclusion
theorem solve14115 : AffineWireTree.Solves t14115 goal := AffineWireTree.combine t14115 l14115 goal solve14116 solve14117
theorem solve14114 : AffineWireTree.Solves t14114 goal := N14114.conclusion
theorem solve14113 : AffineWireTree.Solves t14113 goal := AffineWireTree.combine t14113 l14113 goal solve14114 solve14115
theorem solve14112 : AffineWireTree.Solves t14112 goal := AffineWireTree.combine t14112 l14112 goal solve14113 solve14118
theorem solve14111 : AffineWireTree.Solves t14111 goal := AffineWireTree.combine t14111 l14111 goal solve14112 solve14119
theorem solve14110 : AffineWireTree.Solves t14110 goal := N14110.conclusion
theorem solve14109 : AffineWireTree.Solves t14109 goal := N14109.conclusion
theorem solve14108 : AffineWireTree.Solves t14108 goal := N14108.conclusion
theorem solve14107 : AffineWireTree.Solves t14107 goal := AffineWireTree.combine t14107 l14107 goal solve14108 solve14109
theorem solve14106 : AffineWireTree.Solves t14106 goal := AffineWireTree.combine t14106 l14106 goal solve14107 solve14110
theorem solve14105 : AffineWireTree.Solves t14105 goal := AffineWireTree.combine t14105 l14105 goal solve14106 solve14111
theorem solve14104 : AffineWireTree.Solves t14104 goal := AffineWireTree.combine t14104 l14104 goal solve14105 solve14122
theorem solve14103 : AffineWireTree.Solves t14103 goal := AffineWireTree.combine t14103 l14103 goal solve14104 solve14131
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
    have v14103 : Valid t14103 x := by
      refine push_valid 38 t14067 ⟨negLinear l14067, true⟩ x v14067 ?_
      change 0 < evalLinear (negLinear l14067) x
      rw [evalLinear_neg, e14067]
      exact neg_pos.mpr (hneg 2424 (by decide))
    exact solve14103 x (fun j => hw.nonneg _) (weights_mass w hw) v14103
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := W113Vega13.PhysicalCase.solution
