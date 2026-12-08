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
def t14222 := AffineClosure.negative t14066 l14066
def l14222 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t14223 := AffineClosure.positive t14222 l14222
def l14223 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,1,-1,-1,1,1]
def t14224 := AffineClosure.positive t14223 l14223
def l14224 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t14225 := AffineClosure.positive t14224 l14224
def l14225 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t14226 := AffineClosure.positive t14225 l14225
def t14227 := AffineClosure.negative t14225 l14225
def l14227 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t14228 := AffineClosure.positive t14227 l14227
def l14228 : Linear 13 := ![1,1,-1,-1,1,-1,-1,-1,-1,1,-1,1,1]
def t14229 := AffineClosure.positive t14228 l14228
def t14230 := AffineClosure.negative t14228 l14228
def t14231 := AffineClosure.negative t14227 l14227
def t14232 := AffineClosure.negative t14224 l14224
def t14233 := AffineClosure.negative t14223 l14223
def l14233 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t14234 := AffineClosure.positive t14233 l14233
def l14234 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,1,1]
def t14235 := AffineClosure.positive t14234 l14234
def l14235 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t14236 := AffineClosure.positive t14235 l14235
def t14237 := AffineClosure.negative t14235 l14235
def l14237 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,1,1,1,-1]
def t14238 := AffineClosure.positive t14237 l14237
def l14238 : Linear 13 := ![-1,1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t14239 := AffineClosure.positive t14238 l14238
def t14240 := AffineClosure.negative t14238 l14238
def l14240 : Linear 13 := ![1,-1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t14241 := AffineClosure.positive t14240 l14240
def l14241 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t14242 := AffineClosure.positive t14241 l14241
def t14243 := AffineClosure.negative t14241 l14241
def t14244 := AffineClosure.negative t14240 l14240
def t14245 := AffineClosure.negative t14237 l14237
def t14246 := AffineClosure.negative t14234 l14234
def l14246 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t14247 := AffineClosure.positive t14246 l14246
def l14247 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t14248 := AffineClosure.positive t14247 l14247
def t14249 := AffineClosure.negative t14247 l14247
def t14250 := AffineClosure.negative t14246 l14246
def l14250 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t14251 := AffineClosure.positive t14250 l14250
def l14251 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t14252 := AffineClosure.positive t14251 l14251
def l14252 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t14253 := AffineClosure.positive t14252 l14252
def l14253 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t14254 := AffineClosure.positive t14253 l14253
def t14255 := AffineClosure.negative t14253 l14253
def t14256 := AffineClosure.negative t14252 l14252
def t14257 := AffineClosure.negative t14251 l14251
def t14258 := AffineClosure.negative t14250 l14250
def t14259 := AffineClosure.negative t14233 l14233
def t14260 := AffineClosure.negative t14222 l14222
def l14260 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t14261 := AffineClosure.positive t14260 l14260
def l14261 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14262 := AffineClosure.positive t14261 l14261
def t14263 := AffineClosure.negative t14261 l14261
def l14263 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t14264 := AffineClosure.positive t14263 l14263
def t14265 := AffineClosure.negative t14263 l14263
def t14266 := AffineClosure.negative t14260 l14260
def l14266 : Linear 13 := ![-1,-1,1,1,-1,-1,-1,1,1,-1,1,1,1]
def t14267 := AffineClosure.positive t14266 l14266
def l14267 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t14268 := AffineClosure.positive t14267 l14267
def t14269 := AffineClosure.negative t14267 l14267
def t14270 := AffineClosure.negative t14266 l14266
def l14270 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t14271 := AffineClosure.positive t14270 l14270
def t14272 := AffineClosure.negative t14270 l14270
def l14272 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t14273 := AffineClosure.positive t14272 l14272
def l14273 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14274 := AffineClosure.positive t14273 l14273
def t14275 := AffineClosure.negative t14273 l14273
def t14276 := AffineClosure.negative t14272 l14272
end W113Vega13.C00

namespace W113Vega13.C00.N14226
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14226
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14226.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x4520e,0x110101001112,[.raw 2 0x35ddf57 8 0x136020304013102]⟩,⟨2,0x4037d,0x1001010111002,[.raw 2 0x1f7757f 8 0x131020304013602]⟩,⟨2,78983,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x33441,0x120101011000,[.raw 2 0x37ddd7f 17 0x133021e34192c01290a22141602153c0d]⟩,⟨2,0x283ed,0x2010010001111,[.raw 2 0x3df7f55 34 0x137020304193502933303db30322f192c0d2a0227019624281d018c186413068717]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14226.length) := [(12487,0,0),(25101,0,1),(25585,0,2),(25223,0,3),(25143,0,4),(25213,0,5),(25175,0,6),(25183,0,7),(25441,0,8),(25190,0,9),(25014,0,10),(25407,0,11),(25351,0,12),(12703,1,1),(24976,1,2),(0x104382,1,3),(25144,1,4),(25236,1,5),(25326,1,6),(25218,1,7),(24718,1,8),(25235,1,9),(25559,1,10),(24986,1,11),(25186,1,12),(0x6570d,1,47),(0xbb5be,1,48),(11973,2,2),(25149,2,3),(24918,2,4),(25855,2,5),(25576,2,6),(25702,2,7),(25274,2,8),(25039,2,9),(25323,2,10),(24426,2,11),(24756,2,12),(0x1f227,2,39),(12609,3,3),(25223,3,4),(25170,3,5),(25212,3,6),(25133,3,7),(25035,3,8),(25210,3,9),(25359,3,10),(0x870ec0,3,11),(25159,3,12),(0x26dcad,3,24),(0x1023d2c,3,34),(0x23d41,3,49),(0x4f7628,3,51),(0x3a60af,3,55),(12577,4,4),(25416,4,5),(25402,4,6),(25308,4,7),(25054,4,8),(25131,4,9),(25377,4,10),(24932,4,11),(25110,4,12),(12408,5,5),(24897,5,6),(24943,5,7),(25376,5,8),(25262,5,9),(24957,5,10),(25663,5,11),(25395,5,12),(12514,6,6),(24974,6,7),(25040,6,8),(25251,6,9),(25209,6,10),(25443,6,11),(25328,6,12),(12526,7,7),(25376,7,8),(25260,7,9),(24971,7,10),(25562,7,11),(25364,7,12),(0xc81c5,7,48),(13181,8,8),(25144,8,9),(24455,8,10),(25512,8,11),(25108,8,12),(12602,9,9),(25275,9,10),(25116,9,11),(25166,9,12),(0xba35b,9,25),(0x151b3d,9,34),(0x82ccb,9,43),(0x276edb,9,48),(12824,10,10),(25147,10,11),(25315,10,12),(12401,11,11),(24914,11,12),(0xc2b78,11,50),(0x35217a,11,54),(12527,12,12),(0x22260,13,51),(4664,14,39),(0x1aafe,16,51),(5296,17,39),(0xa5f8c,18,51),(0x267b2,20,51),(47411,21,29),(1401,21,39),(2937,22,29),(0x991df,22,34),(3595,22,39),(32352,22,51),(53670,23,34),(5944,23,51),(66433,23,53),(0x182e73,24,34),(25854,24,39),(53377,24,47),(0x39d41,24,51),(0x140e5a,24,54),(0xbdbeb,25,48),(0x54796,26,51),(0x1e385,27,29),(0xfb85e,27,34),(3324,27,39),(65634,27,48),(10814,28,39),(0x27132,28,51),(0x1eec7,29,31),(0xcf106,29,35),(0x5a696,29,44),(63195,29,48),(39672,29,49),(0xec1c0,29,54),(0x71434,29,55),(0x3de0b,30,48),(34002,31,39),(18434,31,51),(79821,31,53),(0x6b8a1,31,55),(8700,32,39),(0x671b4,33,51),(0x5fd6e8,34,35),(0x190a65,34,43),(0x33c706,34,48),(0x1249e1,34,49),(78539,35,48),(0x155fb2,35,53),(0x3d8e67,35,55),(38856,39,55),(32069,42,53),(53906,43,49),(0xf47e9,43,52),(0x6b74a,43,53),(0x1955d,44,50),(0x257f6,44,53),(0x57798,47,49),(0x195c6,47,55),(0x609de,48,48),(0x478d1,48,53),(0xb2650,49,53),(0x4f7dc,50,50),(0x3bff1,50,54),(10547,53,53),(77062,53,54),(0x18497d,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2040,![6,-6,-40,-1,-13,23,15,17,1,-4,7,-25,-13]),(305,![8,-17,3,-7,-6,7,-5,8,40,-2,-27,10,-2]),(8735,![3,-3,-1,4,-2,-1,-1,3,-2,2,1,4,0])]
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
theorem conclusion : AffineWireTree.Solves t14226 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14226

namespace W113Vega13.C00.N14229
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14229
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14229.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x472aefec5a5eaa67560c0700,0x110101000112,[.raw 2 0x35ddfd7 8 0x136020131020304]⟩,⟨2,0xa1228fd80d76d9bf06b92b94,0x110101001112,[.raw 2 0x35ddf57 8 0x136020304013102]⟩,⟨2,0xbc6346851fe03179ab1ff9cc,0x1001010120001,[.raw 2 0x1f777fd 12 0x1310201330132012d020908]⟩,⟨2,0x2a59fee780b6e62a7e5ab0f28,0x120101011000,[.raw 2 0x37ddd7f 17 0x133021e34192c01290a22141602153c0d]⟩,⟨2,0x646d1157d83ad222dfe377f0,0x110101021000,[.raw 2 0x35ddf7f 32 0x133020539019134053205310a2d018c2c05291422021d6c1a0619041802a719]⟩,⟨2,0x1305f71b16d1be792f3a0c620,0x1001010110002,[.raw 2 0x1f775ff 8 0x131020136020304]⟩,⟨2,0x159d0c041b6dfa1364550cbbc,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0xc586fbbcd1e8f5b83641c720,0x1001010120011,[.raw 2 0x1f777f5 10 0x1310201040133020204]⟩,⟨2,0x37673173f66d60af05f1a9ac,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0x1327c4278b462bc68fc9238dc,0x120101000111,[.raw 2 0x37ddfd5 25 0x136020539053414330a31052b1423021e0418021602140f15]⟩,⟨2,0x2c4cf9ed171ce4e55ddba720,0x1011010020011,[.raw 2 0x1d77ff5 14 0x13401330131020108012c020304]⟩,⟨2,0x50c9a23e0cda76e60c31d9cc,0x1021011000011,[.raw 2 0x1f75ff5 19 0x12b0205390534053314220620021f02180f0f]⟩,⟨2,0x6591d813fd33a7bbbc2d9a7c,0x1021010000111,[.raw 2 0x1f77fd5 26 0x1340202ac337d2f012a042901fa2332223220321e0a19039013]⟩,⟨2,0x1c744909690517bedf3610d0,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13402012c020304]⟩,⟨2,0x943b5315c3ab04503d7a44a8,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x62fa5205654e94bbe9521ba4,0x1010010200111,[.raw 2 0x1df7fd5 10 0x1340224022306013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14229.length) := [(0x7fc9cb89347c846ada3c10e28,3,16),(0x4108aec2a676fc2d771624b0,3,40),(0x1eabf917f5b888b1d257c614,3,41),(0x530729ffad6b598841705bc4,14,45),(0x2dd832159a5613329fcc99508,14,57),(0x2f571a956dd928aa9cd8bd54,15,57),(0x1352c0ad54de3ea5328e87e0,16,17),(0xb769162c8ac9ac5a6c2df0e8,16,22),(0x2c7e002c0fbb3b80b1044c28,16,26),(0x6c5423bee2ffe0251ff5e718,16,31),(0x104e6bf5f5910fdf2775c83c,16,53),(0xe7aed4fad15d8d83696f94,16,57),(0x65e949af2855d076956a9d0,17,34),(0xe9c22326e76f8e0c3795aa00,17,44),(0xa3a96e5e2f49266ac0c86688,17,50),(0x8e5fc8cfacab4af23a40ee84,17,51),(0x382f66098b593657c9af15460,17,57),(0x1343c0fbe53835ecda24cdda0,18,20),(0x79df2f3a37b28a1c38198670,18,24),(0x202af331aa90c95c390856024,18,51),(0xaf0c09ea7ea7dc1bc2fe55ac,18,57),(0xa019d1f9bc31be118f058944,19,51),(0x2f2f9d05a47a9783f6d472a4,20,39),(0x379ad397ae7d18e0dad08ee0,20,53),(0xf686c783da5fd8814f15c32,21,39),(0x2eb87d06736a9bbd7e5951454,21,57),(0x192a564caa0d55de9b38e628,22,22),(0x447434b9aec3fb146eed5b38,23,34),(0x15d131af7a8550faa4105c590,24,30),(0x1dbbde4d5b515c2bce921f00,24,32),(0x75fd0c629beca9d32281880,24,42),(0x68d851e84b2e6fbd2ccc8708,24,44),(0x38a04eab5ebdca296a7e4f440,24,47),(0x195a1a1fdb6eb467a4983d770,24,54),(0x7bbf0454d93491862d420f18,25,25),(0x1a8259685865dc75a8ba46f4c,25,43),(0x12c57d552e4c87cbc10aa94b8,25,49),(0x52a560ff7ac44d6f5f53d730,26,34),(0x17bcbaa61b44394b412d1c5c,26,39),(0x5f19cb4fff1f44521e2930990,26,57),(0x72aaf22e4a2b64fdbf97f10,27,39),(0x16d2f72f494606a59beadddc,27,53),(0x245ce2ab9f90b8c98027aff0,28,51),(0x166d95617416f29c2fc83f8cc,29,44),(0x13efdd535f4cc3c3151c8bea0,29,48),(0x21d00e1852a767e53f452d2c4,30,47),(0x8fda21375053e73ae61b68f8,30,48),(0x5b1a476640d80643e72f4cc60,31,52),(0x22f55615e3c6ef93ab8beea78,31,57),(0x15940f7117e186fcecc808,32,39),(0x8d1357e0732fd6c4c63d58b4,32,50),(0x8d999aced69edea3a9253d6d8,33,51),(0x13ced355f9c34dc37e562e4c4,33,57),(0x20823d7a6f0b7f73a97a89f8,34,38),(0x4a34ffb0994a50cd2596f13a,34,39),(0xf8ff4844d5c5d4575332474,34,40),(0x6285b5b82b100cd22d2a96ec,35,41),(0x1ba384ea62730ac90a63424,38,39),(0x70f5a9889468e8cbce01,39,41),(0xa8128c39de06a238150b7593,39,44),(0x4189b9dde507b489c4365144,39,45),(0x5e9ab87286110aaf70ed609e,39,49),(0x44b864a8ed1a502923457802,39,52),(0x6b258941fb9f8ec0b06a0c56,40,49),(0x257f02f8cbd5a59cc946709c,40,53),(0x2eeb169cccad37f657b1546e,40,55),(0xe707f824c8dd075f7c76e54,41,48),(0x9f769022da4d87e83d9f0f8,41,51),(0x2cd73f5fef0b643481e1b574,41,53),(0x18f093ff4772409a0b649574,41,55),(0x9a17d543499c2562e1a1240c,42,43),(0x5a75fff93f6b2e60ab1dc41a,42,45),(0x5a54389091ec5726b3ea3176,42,51),(0x5aa1dcd9ab9015de6ec065588,44,44),(0x104b5c0f514468f02324b610,50,50),(0x350776696b515d70165233d9c,53,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t14229 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14229

namespace W113Vega13.C00.N14230
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14230
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14230.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x330a5,0x110101000112,[.raw 2 0x35ddfd7 8 0x136020131020304]⟩,⟨2,0x1f990,0x1001010111002,[.raw 2 0x1f7757f 8 0x131020304013602]⟩,⟨2,52053,0x110101001112,[.raw 2 0x35ddf57 8 0x136020304013102]⟩,⟨2,0x4ccb2,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x19ca3,0x110101021000,[.raw 2 0x35ddf7f 21 0x1330223340531232c0129021d1a1a021902104611]⟩,⟨2,58102,0x120101011000,[.raw 2 0x37ddd7f 17 0x133021e34192c01290a22141602153c0d]⟩,⟨2,5458,0x1021010000111,[.raw 2 0x1f77fd5 23 0x1340205394133192f01293c230a220a200a1e02135a13]⟩,⟨2,0x1eb19,0x1101002010011,[.raw 2 0x177fdf5 6 0x13802013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14230.length) := [(5403,0,0),(10967,0,1),(11466,0,2),(10753,0,3),(11029,0,4),(10939,0,5),(10958,0,6),(10777,0,7),(11387,0,8),(11013,0,9),(10893,0,10),(11159,0,11),(10961,0,12),(5518,1,1),(10902,1,2),(11011,1,3),(10929,1,4),(11071,1,5),(11045,1,6),(11023,1,7),(11015,1,8),(11063,1,9),(11040,1,10),(10910,1,11),(10959,1,12),(5034,2,2),(12187,2,3),(11061,2,4),(10826,2,5),(10814,2,6),(11739,2,7),(9591,2,8),(10441,2,9),(11178,2,10),(11313,2,11),(11687,2,12),(0x2e592,2,52),(5042,3,3),(11180,3,4),(10794,3,5),(10826,3,6),(10398,3,7),(11888,3,8),(11112,3,9),(10677,3,10),(11304,3,11),(10812,3,12),(0x1be875,3,34),(0x3212a,3,36),(0x1c081f,3,49),(0x5be69e,3,50),(5521,4,4),(10896,4,5),(10916,4,6),(11070,4,7),(10792,4,8),(10836,4,9),(10969,4,10),(11194,4,11),(11186,4,12),(5581,5,5),(11179,5,6),(10942,5,7),(11179,5,8),(11213,5,9),(11066,5,10),(10667,5,11),(10711,5,12),(5580,6,6),(10924,6,7),(11233,6,8),(11213,6,9),(11060,6,10),(10648,6,11),(10709,6,12),(5287,7,7),(11684,7,8),(11134,7,9),(10803,7,10),(11130,7,11),(10828,7,12),(4962,8,8),(10914,8,9),(11385,8,10),(10576,8,11),(11124,8,12),(5595,9,9),(11151,9,10),(10584,9,11),(10814,9,12),(5493,10,10),(10868,10,11),(10767,10,12),(5802,11,11),(11498,11,12),(78738,11,50),(0x9910d,11,56),(5630,12,12),(0x221ec,13,48),(45253,13,51),(0x3fef6,14,51),(23311,14,56),(0x3931b,15,51),(20699,16,24),(0x88a90,17,34),(0x6e194,17,51),(0x3c71c,18,34),(0x5438d,18,51),(0x20a74,19,51),(0x2249c,21,51),(0x3649f,22,24),(0x11ae34,22,34),(0x67e32,22,51),(0x4c6d2,24,35),(0x576e5,24,36),(0x4534b,24,54),(0x35bb3,25,47),(0x3a296,25,48),(0xc322a,26,48),(0x19be8,26,53),(0x2bff7,28,51),(0x744d8,29,48),(66352,29,54),(0x8bf84,29,57),(0x2528c,30,48),(0x23151,31,34),(0x2fd9b,32,34),(0xb6804,33,34),(3530,33,48),(0x63651,33,51),(25775,34,39),(0x124676,34,47),(0x85e6e,34,50),(0x23152,34,54),(0xce5de,34,55),(0x9a061,34,57),(86496,35,39),(0x6b055,35,47),(0x205b2,35,48),(0x2555db,35,49),(0x261dc2,35,52),(0x6dc69,35,53),(0x20c2bc,35,56),(0xc2ff8,36,44),(0xdcf03,36,55),(6799,39,43),(37330,39,47),(34826,39,48),(8534,39,49),(10744,39,50),(15897,39,52),(46341,39,57),(0xeba7b,43,47),(43244,43,49),(26101,44,52),(0x150062,45,52),(0x20f2d,45,56),(0x510ee,47,47),(0x12578c,47,49),(0xbfca9,47,50),(0xaf91a,47,51),(0x61efd,48,48),(0x60dd7,48,50),(18510,48,56),(0xe93df,49,55),(0x31ca5,50,52),(0x58585,50,54),(0xa5f1f,52,52),(0xb32a9,52,54),(0x1e75fc,52,56),(0x415e3,53,56),(0x125a8f,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(281,![6,-6,30,11,14,-22,-22,2,-17,-24,-11,40,29]),(2826,![12,-1,-40,34,-4,3,3,23,-38,-8,10,-5,11])]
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
theorem conclusion : AffineWireTree.Solves t14230 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14230

namespace W113Vega13.C00.N14231
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14231
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14231.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x11551111dd98e0dfa60e,0x1001010110002,[.raw 2 0x1f775ff 8 0x131020136020304]⟩,⟨2,0x8a25f3496b28051aa0e,0x1001010120001,[.raw 2 0x1f777fd 14 0x131020137013401330132012d0a]⟩,⟨2,0x22ee9ee3b592b8461314,0x120101010001,[.raw 2 0x37dddfd 18 0x1360133013106013801340130020302010a]⟩,⟨2,0x1247e748dd22716b0f24,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x2a9fc3d0895da65c2e6,0x110101001112,[.raw 2 0x35ddf57 8 0x136020304013102]⟩,⟨2,0xe55307d25cf6d77f7f8,0x110101000112,[.raw 2 0x35ddfd7 8 0x136020131020304]⟩,⟨2,0x45b54a6afc9217052c6,0x120101011000,[.raw 2 0x37ddd7f 21 0x133023c34012a012946220a200a1a0a160e157811]⟩,⟨2,0x3a806610ad8731ff002,0x110101021000,[.raw 2 0x35ddf7f 21 0x1330223340531232c0129021d1a1a021902104611]⟩,⟨2,0x2280708a1eb20bd6fce,0x1001010120011,[.raw 2 0x1f777f5 10 0x1310201040133020204]⟩,⟨2,0xaa5eafc9dcb425a0b7a,0x10110201110,[.raw 2 0x3dd7f57 12 0x1380201040130012f012d06]⟩,⟨2,0x98ad1416414d1abb18,0x1021010100111,[.raw 2 0x1f777d5 21 0x3c34012a012946220a200a1a0a160e157811013302]⟩,⟨2,0x83e326ad25924e006bc,0x2011010000111,[.raw 2 0x3d77fd5 23 0x1340201380235013301320230012f012e012c02230413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14231.length) := [(0x180bbd42f214469494c0,3,16),(0x2b2437e8f48e16e53b1c,11,14),(0x388c407b595e7e121928,11,17),(0x23f6a6955cd27caa2498,11,33),(0x4bb6ea0747409fa47c28,11,45),(0x1f585ffa0fdb1faeec6,13,54),(0x21ea003507d80a3e33b8,14,45),(0x99f64a5d62fecc187c,16,31),(0x5067e34d89b7de0d184,16,44),(0x307dd4ef379843eed9c,16,55),(0x14f4ec306dcca9a935d0,17,50),(0x3f66f8beb251bbd21bd6,18,51),(0x755d7901bd84ab8d1a4,19,51),(0x1e2bc9cec77841ea7afa,20,56),(0x8c98206ce5ce465cfc,21,29),(0x33d9ce934a298f2a1328,22,34),(0x2be5523674b4444074c6,22,52),(0x10bfe26444660f888a08,22,53),(0xc458d69a2b660499010,23,34),(0xba0a34f1b5e08838356,23,48),(0x125a6b09c6fbe6acfb4a,23,49),(0x112f1747e5cd7e36918,23,53),(0x25e68e4a6acf18a33c70,24,34),(0x17120d98ef5ea0731ca8,24,44),(0x5a90e382f07edc9447e,24,47),(0x117fc455f90b718c0f02,24,48),(0x6513125640a1e6e9aee0,24,54),(0xe1262ac459cb23b0146,24,56),(0x31328b52ae37901fd98,25,29),(0x823cab29d927d608988,25,53),(0x1d5c26b3f187c15dc3a,25,55),(0x141b2b2d7482c0c52be8,26,34),(0x41b9b1890f94cc66e2ce,26,47),(0x697e5e7a94b5b01e27fe,26,48),(0x24b4fa47e232e4f255fc,26,53),(0xb1d59639f07a01ac436,26,54),(0x14f4ec306dcca9a935d0,27,48),(0x5384c90580eb8f76548,29,29),(0x16a882663d1ce32b95a,29,39),(0x15974f4d4d92b382190,29,43),(0x23e11c750c670a8b88b4,29,44),(0x9bfab7cfdea31c03518,29,45),(0x8c5e9cb603e4f5faa3e,29,50),(0x1bbfd9dd7462b39ea1d4,29,54),(0x755c61c24b05809f9ae,29,56),(0x1e5b272839b49bfdd0ac,31,52),(0x45e61b8ee5baff3a3c4a,33,51),(0x1f741c60a042c5c2fb92,33,52),(0x2af8498610689fba44,34,38),(0x406f711bacb84fd0c3f2,35,49),(0x2c521dc0bd4188528bca,35,53),(0x2953911ecd5b4df3b54,38,53),(0x44f2bced115b08df3c,39,39),(0x138c3a218901240d1ed,39,43),(0x678fc1be49146b3c817,39,47),(0x15733c6d7cefbe3b7d8,39,50),(0x62eb8ecd67edefc9f96,39,56),(0x19eaa76d789db77da87,40,48),(0x1895969017ba8e91d0e,40,49),(0x941346518f683eebb0,40,51),(0x37989f66998ead7cc3,41,56),(0xa05b45cdc05c8766d47,42,48),(0x3630abd3d12783bc9c5,42,51),(0xf56f0c40b63f85bf414,43,43),(0xf3ff740fddf892ae2cd,44,44),(0x32d158740a1310957ffb,44,50),(0x6b9bf17acbc4e854124d,44,51),(0x7ebd78c5ec6ec2bb691,45,53),(0x5b471314c34c27fce477,45,54),(0x1702bb203534fe9093a1,46,51),(0x94a1a3af15cefe292d29,47,51),(0x8c6238b957d8b99d989,49,49),(0x6048b4fe982ad84d4a7a,49,55),(0x1e6ab9f5ad0105933aff,49,56),(0x605ae0799806c7a31995,50,54),(0x918b8a53f74ed62fbbc,50,55),(0x514d7279cf0e8335273,51,54),(0x52c719f1fd3b33155f8b,52,54),(0xe692505950737c2cf57,52,55),(0x5fb4be0ea647a653e5b,53,53)]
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
theorem conclusion : AffineWireTree.Solves t14231 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14231

namespace W113Vega13.C00.N14232
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14232
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14232.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x23b1b38ec05867ab3c94,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0xb2d5408f16ad0f02d98,0x1001010120001,[.raw 2 0x1f777fd 12 0x1310201330132012d020908]⟩,⟨2,0x22fa5a21576f3089e09c,0x1001020111000,[.raw 2 0x1f7f57f 21 0x136023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x129284fb244236ae9dec,0x110101021001,[.raw 2 0x35ddf7d 16 0x133012f012d0601360134012c020108]⟩,⟨2,0x124d8b2354209c832ab0,0x120101011000,[.raw 2 0x37ddd7f 21 0x133023c34012a012946220a200a1a0a160e157811]⟩,⟨2,0xb5ce48ef79ba7af9004,0x1021010100111,[.raw 2 0x1f777d5 21 0x3c34012a012946220a200a1a0a160e157811013302]⟩,⟨2,0x5fdc9f9de2d6b142ec,0x110101021011,[.raw 2 0x35ddf75 23 0x5350a330a220421021d021902160f0f01360134012c06]⟩,⟨2,0x9caeddbca35c724bfc0,0x2011010000111,[.raw 2 0x3d77fd5 10 0x1340201300224020306]⟩,⟨2,0xd327a77532f9017cbb0,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c2d012a012946240a210a1f0e1b0a187811013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14232.length) := [(0x5a5979263765b116d90,3,16),(0x3b9732adbae5560050510,3,34),(0x22011a547c3e8ddf5d638,3,36),(0x2d07b16a39b6fdd661c82,3,50),(0x1e11bebf624ce49f7c020,3,51),(0x2d6fe6e18577c9dff3f64,3,52),(0x18486c753ab6a71f38e74,3,53),(0x1786f89440da007cb9d8,9,36),(0x80de699641d52a2ef946,14,48),(0x737f396d320ab65ff280,17,34),(0x416bb81cdd3498cf3f38,17,36),(0x9de8acce95f09b6cfe2,17,48),(0x7010c9fc4429b27d0a2,17,50),(0x65303bc091826789a0dc,18,34),(0x16196ba6d3fb8d3f09b4,18,43),(0x61ea425c39505889177e,18,51),(0xe938e3aa00cf1e9936a,21,48),(0x613815093f361b1fb8d0,22,34),(0x67515bc2dc6f5d02f0c8,22,51),(0x7108a45b532b95090ba4,22,52),(0x1069b5a502679a8ac1c6,22,53),(0xac820a5ac54a11acd78,23,48),(0x54488a8a3d6b225202c,24,29),(0x190540a4d8503d012fc,24,48),(0x1ed9a42ffeda851833b6,24,50),(0x34b830c02c3621c66e0,25,29),(0x16dfcc2596084486fa4,25,39),(0x55f81452a13060bac084,25,47),(0xc46958b21ce612182b0,25,48),(0x83cc79e06e875470130,25,54),(0x20ad92bd9859ef134bd8,26,34),(0x8d96d553f3a50de07f38,26,48),(0x3d2e081a097da9bb8ec,26,50),(0xbcbac291e44c1b05448,26,53),(0x2ade149fa0abaefc3b06,26,54),(0x2272fbd8eece2f4f9c4,27,29),(0x1263befb81dc278eb6,27,39),(0x81a01c0c5448242a4bc,27,43),(0x14cd50c71930659b0174,27,48),(0x22b8b4fd5dc0b06bf3a8,28,34),(0x17ab88035858e7e21918,28,36),(0x105911fe2b360ac53e8,28,43),(0x66666868cf117a56f4c,29,29),(0x8197ca558e67a4b67a,29,42),(0xd355f8a4538a768c58a,29,44),(0xed491c8f3a6e41db5a2,29,50),(0x4c57d66d113e3b08b2a,29,52),(0x4033c5f8cfc65d74d26,29,53),(0x2a99f6d8258acffd8a,30,39),(0x7b82d344edf0ab420b8,30,47),(0x179371a6f4e69ad7ae68,30,54),(0x579fcf655054845ef4c,31,34),(0x3a5cea9b79bc7b8b66b2,31,52),(0x574ee9dbe40064530cd2,33,48),(0x1bc13d08096f78a2afb8,33,50),(0xc8d1ed988ad4bbfd69c,34,39),(0x9ffb20aa02214938131e,34,47),(0x51b1eed9fce0d5b03d9c,35,43),(0x78d6b1767797710bb592,35,51),(0x684143b21f4426a7b56a,35,52),(0x24cc9f0e3045b5b90f04,35,54),(0x4ec41b1b238e3846978,36,39),(0x6c63929368ba02ba1ec0,36,44),(0x613f0ab7c24ef2b8e384,36,47),(0x133f0f54acba8cc7da,39,39),(0x4a4baa73989ec43448,39,42),(0x39d8c8be43cc95470b0,39,43),(0xcfc8cbe58a4f896753b,39,44),(0x2b03bf16bfd8c73ee3b,39,47),(0x34ce372512af6f09665,39,54),(0x3230bdb634ad2f7b5e2,42,43),(0x66aa87ee86e9c2e8ebc,42,47),(0x327b4c8c1d7935d8ad7c,44,47),(0x4bc1dbbc5c9b3ccd1dbd,44,54),(0x7120e6afadd41805e836,45,52),(0x82867fd1a1a307a2e1f7,45,53),(0x2d2323aac13ad89bc475,47,51),(0xc643c72a3102bba4ddf1,47,54),(0x1d1ec064d2127c994424,50,50),(0xa3fc5e339601a82f50e0,51,51),(0x3420a1d90fa21353dab5,52,53),(0x4edc0a98c0bd9d424fac,54,54)]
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
theorem conclusion : AffineWireTree.Solves t14232 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14232

namespace W113Vega13.C00.N14236
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14236
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14236.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x24c5e74b58958b9176ab0ce,0x210010000111,[.raw 2 0x3df7fd5 32 0x1380201fa3702c53301fa324b3017270726641d64191e1802ca1264110af817]⟩,⟨2,0x29bb10601da6271353c0f2,0x110020000111,[.raw 2 0x35fffd5 25 0x1380201e13302290b2702261421141a5a195a186e1703f413]⟩,⟨2,0x1e0f773712ea23f3574a33e,0x120010000111,[.raw 2 0x37f7fd5 28 0x1380246350a3341320f2f412e4b2b03270420181c02191a17019117]⟩,⟨2,0x235b130ff9c085d622fb34,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x1925ac49a0d5191b0c9b5ba,0x110101001112,[.raw 2 0x35ddf57 8 0x136020304013102]⟩,⟨2,0x1221539ea50a0b45491612a,0x1001010120001,[.raw 2 0x1f777fd 25 0x13102053514330a32052d021f021b021a0211020e14011415]⟩,⟨2,0xb319155b7375abff8ab502,0x2011010000111,[.raw 2 0x3d77fd5 10 0x1340201300224020306]⟩,⟨2,0xadab3491a1da1e7d8d6f8,0x1201101110000,[.raw 2 0x1f5d5ff 27 0x4b3301af30042a01276424141d32181e130a120293130138020304]⟩,⟨2,0x1eb75460c0e898ac751d968,0x120101010001,[.raw 2 0x37dddfd 33 0x13601330131060a380537143519330a32142b02270c1a021902180e1604104619]⟩,⟨2,0x1f9e96522f47ed390a1e2d2,0x110101020001,[.raw 2 0x35ddffd 29 0x13601330131060a38053505320a30052d052b0219081828031e011415]⟩,⟨2,0x90f4427abf62bd7b778a42,0x1001010120011,[.raw 2 0x1f777f5 23 0xa38053705320531052f021d0619021414110133020204]⟩,⟨2,0x78300a8af36c03b3509f2a,0x1021010111000,[.raw 2 0x1f7757f 23 0x53705350f330531052b02190218041602100f13013602]⟩,⟨2,0x90e4b3d5d8bbd0b729dd50,0x2100101110000,[.raw 2 0x37dd5ff 10 0x1300224040134020304]⟩,⟨2,0xb6bdb9c6b424f02cc6eaf4,0x1021010110000,[.raw 2 0x1f775ff 27 0x5380a350f330f3105300a2b021902180214041014150136020304]⟩,⟨2,0xa6612d86f22469419265d0,0x110101021010,[.raw 2 0x35ddf77 10 0x1330201040131020204]⟩,⟨2,0x11b6a285f32eb4eb4e6562,0x100100111102,[.raw 2 0x37df55f 12 0x138012f012c020308012b02]⟩,⟨2,0xff92feeb04ce7f6df32d6,0x1011011000012,[.raw 2 0x1d75ff7 12 0x12b020138012f012c020308]⟩,⟨2,0xf4a9bb87fbc56248177ed0,0x1101000120001,[.raw 2 0x177f7fd 27 0x1380130012f0605350a330532052d052b041f021904180a010a13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14236.length) := [(0x876be83db7155cf3b74cfc,13,31),(0x51c73ff7492c78bc62aa84,14,26),(0x4fddefa9718087d25bfe2e,14,56),(0xb57c4d21d911ce5208170c,16,18),(0x25c1b4bbed01d4f4eec0694,17,29),(0x9159c82d020c76524592c,17,39),(0x576e16fa675b198402e2534,17,48),(0x2c7fb92483e8b0a2e9c88e2,17,50),(0x11d0ef0f0e357072165aa56,17,51),(0x48f40a247353aaa5d34d20,17,55),(0xa86f1c47316a106ae3f918,18,46),(0x6838da82c92f730b8df4da,18,48),(0xdb3a9bac5bceb597725026,18,55),(0x192c23cf1888de270559be4,19,48),(0xb022cdf8f9a7a7deb954da,19,50),(0x2ccba66c18292b3a5fde38,20,23),(0x1130f0a4882df0873f08cc,20,25),(0xceeac1fc0dcf10256771c4,21,24),(0x66a70dcf0f8af1518aad28,21,55),(0xb7841aa41451654692eee,21,56),(0x71c018d01bb2e69a8eee22,22,39),(0x20bb601d12b1d34026b34,22,40),(0x1db6f31260a0eed1645ca76,22,55),(0x63a005701a62c6d74c470,23,39),(0x122037f275b27a4ea767f4e,23,56),(0xc16fa6a6741a3a3bcb6754,24,24),(0x6c4e2f741dee2406476ba4,24,25),(0x22d4fc340a674f284e74e,24,38),(0x800388b6e635268d0d5498,24,39),(0x4cd902bcc8e1700d71f4d16,24,44),(0xf51da69a19af5ffa05400c,25,25),(0x35a7c66f94d513bd70139c,25,27),(0x3a7c24565fcdcf6a88a7be,25,41),(0x6cf4bd51d429b7d505d4e8,25,42),(0x1995577f63a017e1cc347b6,26,48),(0x364b5078f6eb89a57447b5a,28,51),(0x167bcc8a46be155cb09260c,29,33),(0xe115484847163030489d2,29,54),(0x493538aca909429a135d88,30,44),(0xd7b1b5599b4d5e99c0a70,31,31),(0x84c3133fc033be920ffc,31,39),(0xf5bf3f116e045fe749d62,32,44),(0x4fa260b08ccd2094d59e2ae,32,51),(0x180011871e9b40a6df1488,33,33),(0x41d3b0afd89c28ed08e5a70,33,46),(0x252bfd69a830613abb958d4,33,50),(0x2c358782a69c048e32a5f28,33,56),(0xf4e413a3aaf49af28d1644,36,38),(0x3dadf9abc91f061185ad50,36,39),(0x2699671940b12830cf2346,38,47),(0xe13a6ceac05d30c63fd3,38,51),(0x4cd02e174ba9c40225288,38,56),(0x3542147996c2418c4c060,39,39),(0x6aa30098737cd00c22f0a,39,42),(0x57680dfd20dcb9c7994ee7,39,44),(0x39b8f761ecd5e7af6422fb,39,47),(0x186c6eae9096bcd386a9af3,39,54),(0xbb2d63ea1fbd8836452d3d,40,43),(0x81d54be46ac6c359b474ec,40,47),(0x1f5ffface372befcd5fb37,40,53),(0x3bd18dbb9e2b3bf9203aaf,40,56),(0x7f924485b5f0c80e80daf,41,43),(0x370a1f1ff51d7b2771ee6,41,47),(0x3321b4f4929573fc7a46e9,41,53),(0x177f1959de1de0590d7fd4,41,54),(0x4ea4127b415701389d782e,42,43),(0x3ae2d1412b381274a63866,42,50),(0x1e9bd76c5de62d41b0bac78,42,51),(0x65bb9da5b48b1d52de3960,42,53),(0x10f8a9a2f69f526e2440459,42,56)]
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
theorem conclusion : AffineWireTree.Solves t14236 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14236

namespace W113Vega13.C00.N14239
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14239
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14239.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x4c06b052de71f0caeaad0,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x948595403206b3db365e8,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13802012d02]⟩,⟨2,0x948faff9d184d208401e,0x110101001112,[.raw 2 0x35ddf57 8 0x136020304013102]⟩,⟨2,0xf3e1dabdc2a29d0d34ad6,0x1001010120001,[.raw 2 0x1f777fd 30 0x1310246390f3569335f324b2d0f2c1021081e041d0a1a0c18140d01b919]⟩,⟨2,0x753b44739d40d57eb21d2,0x110101000112,[.raw 2 0x35ddfd7 8 0x136020131020304]⟩,⟨2,0x254972c97c401ba80a2bc,0x120101011000,[.raw 2 0x37ddd7f 37 0x1330204a63504a63402f73202f73102f72d332a1d294621018c1a0594164615460f16ed19]⟩,⟨2,0x8842a0ccdcbd0b9d8022,0x1001010121001,[.raw 2 0x1f7777d 14 0x13102030401340133012c020108]⟩,⟨2,0x1d499766351795582649a,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013802]⟩,⟨2,0xfa5d84e4a0cf6fa8deca,0x2010110001111,[.raw 2 0x3dd7f55 10 0x1340224020306013002]⟩,⟨2,0x3537cc8994dd0399a8b2,0x1021010100111,[.raw 2 0x1f777d5 37 0x4a63504a63402f73202f73102f72d332a1d294621018c1a0594164615460f16ed19013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14239.length) := [(0x1dfb95ec7c6c361255c554,3,16),(0x2c5c451633146ae48f6a5e,3,46),(0x3a32937ea56445397d9afe,3,47),(0x4f7b7e8bd3cc08e73c6a8,13,48),(0xc6f97e34f00908d08f48,14,34),(0x1287dcb8c8da53f3372da4,14,48),(0xdb08edf0100deb23b9a2,14,53),(0x21247f3c8d290730fe288,16,47),(0x637cbf1a7804846847a4,16,53),(0xbedc92f39acf0a91723bc,16,54),(0x8739dd15c2ef2955e01fc,17,34),(0x1aa7714515554be42af8f6,18,51),(0xa29306c668cad2e27fe86,18,58),(0x213a140e39804ed6545fe,21,58),(0x2d11e8c0d307aa7e2469e,22,48),(0x14a5caf4e545717f6231f4,22,51),(0x176014884e826f77f1b2da,22,52),(0xcf26fd3a17acb3fa84026,22,55),(0x7a33245ae1d7acad49508,22,58),(0x701b1bd86c0a5acea48ca,23,49),(0x28c2beb7cdb37eab33de68,24,34),(0x86e42d71b0706758475c8,24,54),(0x27cb7fa43001ce901ca8,25,29),(0xb2e01d4f38d55ddcaf8,25,39),(0xae06ba5a3c0efdd7abd4e,25,47),(0x10f39f07d24ec8674ab93c,25,51),(0xd7c1230e23667e2a1df40,26,34),(0x1fc2554f41c95e42261c04,26,48),(0x2f429680bcf03e1adb194,26,52),(0x3186bd0da41f087d7bd9c,29,29),(0x1132679caa62b27471310,29,44),(0x350f2894ea44a09d692bc,29,45),(0x24a76b343d365dd3c50de,29,53),(0x5d89d326102111f739c18,29,54),(0x4e84f3ffad8d6d880ce0c,31,34),(0x4026d56a50e03b2e5debc,31,58),(0x1f21b56b0bb10295fd31c0,32,51),(0xd1dc6ef03253db1522950,32,58),(0x183dda931fc8bb3346fbd2,33,48),(0x37d19db0795354f13d3fa,33,51),(0x32816a0ded9cc8c4318524,33,52),(0x43ee86cdaab96faf60572,34,38),(0x9a052ee31dbe33f55e36,35,39),(0x14880afe4f283cac35489a,35,52),(0xd3e8e16d5355397ca91432,35,58),(0x3ba47e0ecc089682d938c,36,39),(0x6169aa1eaf278c719f75a,36,47),(0x21c45a6d8ad35558de185e,36,57),(0x138ff43c5d6359a963fe,39,39),(0x1273d291fb6905d8ceb35,39,43),(0x2ac569ccaa62b5cd6f34,39,47),(0x1ee48f2c1301fbb9fd731,39,48),(0x4bbb846785916cf45713c,39,49),(0x2124a6b5ed65e44baeb0f,39,53),(0x1c42a94f3bbea501e8646,39,56),(0x2750ea55c3e8b6ea2154,42,53),(0x29615a8e286a7c038c78a2,43,49),(0x14e3208f15c4da2a8cccf2,44,53),(0x2c09afb9de13d602f563a6,44,54),(0xc844c7c7d7168c21b0b93,45,53),(0x7573b051ba8a6d43e3b30,46,47),(0x14230e2e6af86519c8defd,46,48),(0x30bf9916c3b7b948566fe,46,58),(0x38666e537dbf81513dfc64,47,50),(0x3cb6a8ff647c4a69b2e474,47,51),(0x1ce03724ba17b49e59d7b,48,48),(0x1201b854121d4e01a3d457,48,53),(0x16c64a2922a4582f73d0fe,48,55),(0x980a14c4f7bdb086fe8b3,48,57),(0x4eccceb3418d3376daef4c,49,49),(0x1763bf006869b4747d70cd,50,50),(0x280c80a941e667e3502234,50,51),(0x5fb2567f53ad8e22732f0,50,54),(0x1e9ba4855e809c7724dcbe,50,57),(0xb6a7fa0782bc8e9cd8809,50,58),(0x5a174f745f3eee019ca5a,51,53),(0x782ccdf53dc8dbd942576,52,53),(0x12ae0e6fcbc408e1631e20,52,57),(0x10d62a18e48df9befb67de,53,54),(0x157784d8602ce158f5f437,54,55),(0x260ea13dd733a8c3e1eeb3,54,57)]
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
theorem conclusion : AffineWireTree.Solves t14239 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14239

namespace W113Vega13.C00.N14242
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14242
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14242.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x11cca0e15370741ff20577a8,0x1001010110002,[.raw 2 0x1f775ff 8 0x131020136020304]⟩,⟨2,0x17a8a8ede18abf3b40c03d66,0x1001010120001,[.raw 2 0x1f777fd 30 0x1310246390f3569335f324b2d0f2c1021081e041d0a1a0c18140d01b919]⟩,⟨2,0xd6a47a43c53e990f61d08fa,0x110101000112,[.raw 2 0x35ddfd7 8 0x136020131020304]⟩,⟨2,0xa865bd64e58ece44bc7c4c0,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x981d19fa669ce7194144b70,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13802012d02]⟩,⟨2,0x357af19ce8b0686a6d987b2,0x110101001112,[.raw 2 0x35ddf57 8 0x136020304013102]⟩,⟨2,0x2aed5a7f4ae3094a4ca008ea,0x120101010001,[.raw 2 0x37dddfd 33 0x1360133013106053c0a370a3505340a330a32052d0a2b0127041a08160a012819]⟩,⟨2,0x11679239d77c9726efb3c6c,0x120101011001,[.raw 2 0x37ddd7d 14 0x133020004013c01340130020108]⟩,⟨2,0x6df5d367821f64c3c748b0e,0x10110201100,[.raw 2 0x3dd7f5f 10 0x13c0201300201020006]⟩,⟨2,0x11651b18c3e96732aa58b3ca,0x10110201110,[.raw 2 0x3dd7f57 10 0x13c0201040130020004]⟩,⟨2,0x4a751215c14cc62622b56ea,0x1001100111210,[.raw 2 0x1f5f577 25 0xf39053414320530052f0a22021d021a021904181e15013a02]⟩,⟨2,0x1952152e897bbdc9d13086e,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xe0eb3862e5e31836842ca40,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013802]⟩,⟨2,0x45887433a7f2354848b2b64,0x1001010121001,[.raw 2 0x1f7777d 14 0x13102030401340133012c020108]⟩,⟨2,0x1434354c94d67f3272413d8,0x1001010120101,[.raw 2 0x1f777dd 25 0xf3b05351431052c081a02190418020f040e23130133020104]⟩,⟨2,0x62943a2b973d456c5aab68,0x2011010000111,[.raw 2 0x3d77fd5 10 0x1340201300224020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14242.length) := [(0x43fc206174f5a10c82a1fc0,3,40),(0x48cc26c85d79c4f27b85f2c,14,14),(0xf0b1debd884b76b0d3e4ce8,14,31),(0x6181606bf083443c67bc81d4,14,54),(0x2974a066746dec39fcfcc8ae,14,55),(0x4e702b84fce64c848596c0,14,57),(0xd06ddfae752314648ae4d14,16,50),(0x26ebd3d65a83f17229ec9834,16,51),(0xd06ddfae752314648ae4d14,16,53),(0x18f6d7d5e8258bf60ca77b10,17,48),(0x219b92b6f74330db4ab8d854,17,50),(0x1e8b10439b3caf198b1aa4e,18,43),(0x6199bacebcc761dd270f900,18,48),(0x18d00d199c346e14b8e4bbda,18,50),(0x6b7d43961d68afa7372315dc,18,51),(0x3a5e80c137b4da284c10e422,18,55),(0x241eec7370b04ecff39b8be4,19,48),(0x1c6dc26b8d1bbaf3b44e7b9a,21,55),(0xbe9ef0fae6c9c11cb74ea54,22,43),(0x14635f53120fe071bb6add04,22,47),(0x290429015480c064ca55c7c6,22,52),(0x1aeb1e6637ffbf0e81d75b7a,22,55),(0x9c2dd699f2533240734a8f6,23,43),(0x9e7f164308f0e74206845fbc,24,34),(0x2070be3b5756abeae943c728,24,35),(0x1729439dd93d61ac9ec0b266,24,48),(0x109a3a7a44b96aede2125244,24,51),(0x18b1f8ee84bb4cf61f0fd904,24,54),(0x2a2cc2c93a48dbe910e5a48a,24,59),(0x149046472ea4cf47edd1614,25,39),(0x12aae501edf687cfad19d2a4,25,43),(0x22cedbaa46977970052c0828,25,47),(0x32a5f6bb3330bfee7d35e3cc,25,49),(0x231ca618f538fc7f9033e60c,26,48),(0x5034a2420ac5e4ed552b906a,26,55),(0x3d01bd6d9abd1ae60dc4e012,26,59),(0x2896e9f3a7cde6c04aa867a0,27,48),(0x74203470629bd2cc12d0e88,27,59),(0x60718591c5e0e4c559d2544,28,51),(0x57f172d495c1ebd8bfd423a,28,52),(0x105c63d2e32253913e605f5c,29,33),(0x326aff0edfa9db5c1cde99c2,29,44),(0x31294b434e7df24601deeec,29,50),(0x8850611588461e6cb205ee6,29,51),(0xb83192989de9b1ea1adb828,29,52),(0x2834b5f0f169432c1054fa82,29,53),(0xf44719ce3ef10efce5a9822,29,57),(0x92b5e474e1c36c9d97abbce,29,58),(0x1e887d6471efbf3d3acac97c,31,52),(0x179f017cf59b4fb9aca94a68,32,36),(0x3ff9b66697b9e1f004938df6,33,50),(0xe4af34586c49fcff5e1ffcc,33,51),(0x187c1155c0f790f9ac467bee,33,52),(0x16bb459fe11714796c51e736,33,59),(0x78fd4b8fd915730fab6bf4e,34,39),(0x8a8fd48cc1f7f9ce5b61db78,36,53),(0x51d411a3111c9bcf05eb0c8,38,59),(0x5711d16c88907dc7a38bf4,39,39),(0x4b0d8b548bc116fa9258b3c,39,43),(0x478eeb834e240f3df65bef0,39,47),(0x3595e069814e720081af4c3,39,50),(0x44f2707944cc343d858814d,39,53),(0x70a76202239910b235dc641,39,60),(0x35ec8abecf23c777ac2ee97,40,51),(0x3abf655f005a82dc8df40b9,42,55),(0x289eceac18bb7936fd7733f5,46,47),(0xb9e4fa0be2948be7622e12f,46,57),(0x22f1cd47b215b5c26597b589,47,51),(0x10c5875ef2d67da42b0198f2,47,53),(0x1e27c599a718e473add6def3,47,56),(0x6279a2bdce622e9f8a4d0ce,50,50),(0x3841cf64ceda01af113d1b2f,50,57),(0x28478c8319afd771422c5b36,52,57),(0x126b69ee9d153b779cedfb66,54,57),(0x388ac78865bc8d2cbb5cdded,55,58),(0x5161b574e4b6830d126bc1d,60,60)]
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
theorem conclusion : AffineWireTree.Solves t14242 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14242

namespace W113Vega13.C00.N14243
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14243
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14243.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x64846e121814b9275db3d8,0x1001010120001,[.raw 2 0x1f777fd 29 0x131020f3c23390f353c3337322d2d0e210a1e021d021a0c180a0d7319]⟩,⟨2,0x2907bcf0231ad014663328,0x1001010110002,[.raw 2 0x1f775ff 8 0x131020136020304]⟩,⟨2,0x4b249f0646562259c6d19c,0x1001010111002,[.raw 2 0x1f7757f 8 0x131020304013602]⟩,⟨2,0x3cbda0020d2fd24deeb020,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x287982d41c72d29bda115c,0x110101001112,[.raw 2 0x35ddf57 8 0x136020304013102]⟩,⟨2,0x28e431eecd0259c9821f2c,0x110101000112,[.raw 2 0x35ddfd7 8 0x136020131020304]⟩,⟨2,0x8dc565942eaf11dee79dfc,0x120101011000,[.raw 2 0x37ddd7f 38 0x1330201af3b04a63504a63402f73201c83102f72d2c2a242901d21a0594164615460f16ed19]⟩,⟨2,0x3c468f7d77dc9acb3e6d68,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013802]⟩,⟨2,0x72c5d9f44c8a80b0065484,0x1101001020011,[.raw 2 0x177dff5 27 0x13c020f350f330a311424061f021e021a02190418021602101417]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14243.length) := [(0x1da0d01b7832016693589e,1,39),(0x1bde17adecf6a372c888168,3,16),(0x1e4e1324657e18e80fcf34,3,41),(0xe9f8c91c862f3aa1d13544,13,59),(0x2b55210c45b5367ec89634,14,53),(0x14c3cb5a0d51b55888aa08,15,59),(0xa8b71f83194fafbf019b8,16,16),(0x85402d3c146fd5ae6b7fb0,16,50),(0x307cedb4bed2d2696f8f20,16,57),(0x4e2f01fdb2b0ac98a801cc,16,59),(0x3de9c5683db467ec7dd55c,16,60),(0x61dadfdbb1fb717e92ead8,17,50),(0xde9c5c1428332bfbaddc70,17,51),(0x2a49657674b546c553ae50,17,53),(0x1ad990a76bec8f1821e0e78,18,34),(0x8bc2cde507e8ca93a0b478,18,51),(0x1a55cdabd6788dbb4ea0cb0,20,47),(0xd732a94074b6b98ca308bc,20,51),(0xcd5b8dc54eee8742b42ef8,20,59),(0x307fcef7ec2b26c3308a88,21,29),(0x3be4eb073bef29fe963528,22,43),(0xdb10370147fe8aca72af64,22,52),(0xd530948a66196369086558,22,55),(0x257e6e34cccaae68ca82b8,23,34),(0x3ffd88246f7a80dd10fef0,23,49),(0x37054125ecff64b87d0030,24,28),(0x170123101e93dc727a6130,24,30),(0x18642865d6869dc916a748,24,31),(0x5b55c5d3adb710e051c54,24,39),(0x1937861a21d0638afde618,24,47),(0x5b832ac6772348760b33c,24,53),(0x10e6b120809194ccecea230,24,59),(0x7e0d4dfd5ab449bc972470,25,29),(0x2471315169082b73762420,25,39),(0xd580400eb00f6c396d9818,25,47),(0x73cd3b4e5d5f8b01a7ad78,25,48),(0x1c0e04a2a3371419469ae10,25,49),(0x79d65d2158f1c4172fef0,25,55),(0xa395bd6a2a9d3ccf3bc628,26,34),(0x453f2ba65d6d62b2b30138,26,47),(0x7b62af2674de67f0a48e18,26,55),(0x5b110b128dd839c6576828,26,60),(0x99ca1659d1a2625ddc8ca,27,39),(0x3ff3f70070f8daf2897eb8,27,58),(0x15a578e8570151eeb960248,27,59),(0x1c08f37b10e2d339704390,28,36),(0xc2996ecc791bf6a9778edc,28,51),(0x5e910acac2956bf0eea10,29,33),(0x4dc3df51a102f9a5667710,29,35),(0x354bb07b0d4e6c38de7270,29,44),(0xb28b6e0fbb77342e804d90,29,57),(0x745bec1dd716e85148bfa0,29,58),(0x225de176d4570f8d4d934c,29,59),(0x10c130b2adcd2c738054b78,29,60),(0x50a8fc82a419bf20e316b8,30,55),(0x38ff5d2938a5af973193c0,30,59),(0x34e4a36130f6a3322c8b0,30,60),(0x5360ecd4724d80be66cfdc,31,49),(0x6ca3e9d580de7238652adc,31,52),(0x7d646a525aa18b652016e8,32,51),(0x2128f7bf9345dd4d6ded90,32,52),(0x124f1da7b9ccdc1ab690088,33,60),(0x307b622641bbe29676ce8c,34,38),(0x2d6db41fdbdefedecf5d9e,34,39),(0xd51d60bc83d5043d269b8,34,40),(0x149e222e27ec7c1977e13,39,39),(0x1774dae19c9b9ddd6a94eb,39,45),(0xc0e4e4de0072c31a3be84,39,49),(0x15ad6d00ac8a45b4f9e29e,39,52),(0x133bcc64adc6aad3466b59,39,53),(0x426c341dd1e5aa24a47af,39,55),(0xc19b013c917446292a22a,40,51),(0x346fb5e1bb832fbebef4,42,51),(0x8630289dc07f4b84ab3326,44,53),(0xa2d75a38c16c188471cf0,46,53),(0x1e24b8ccae4ee0e25b5bd0e,47,51),(0xaf6d7616978ecd3adb2590,50,53),(0x2430262bf8186457e5fce06,50,57),(0xe4d12a833f035ef2ae0b58,50,59),(0x16530a201328959519c4564,50,60),(0x123bd151100afeaa2c2aa2,52,57),(0x4b7c448a99b1b101fb28ec,53,53),(0xdfc800d027b6057fca41e,53,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t14243 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14243

namespace W113Vega13.C00.N14244
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14244
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14244.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x4e9868c3aa4557eb8ccce3e,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x13102013b013a0139022408]⟩,⟨2,0x36c25749c47a0b416612238,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13802012d02]⟩,⟨2,0xe4fa58dc86238cb80f9034,0x1001010110002,[.raw 2 0x1f775ff 8 0x131020136020304]⟩,⟨2,0x3a88f794fff694ba367a546,0x1001010111200,[.raw 2 0x1f7757f 23 0xa3b0f3a0535053405320a30021a08181e031e13013602]⟩,⟨2,0x22c0fba8d34445bce1f2a2,0x1001010121110,[.raw 2 0x1f77757 34 0x783b05391e3505332332412d012708211a1a18180c110c0e01b91901360133013106]⟩,⟨2,0xed061a3475659ab02d6ce4,0x110101000211,[.raw 2 0x35ddff5 23 0x136020a3b0f3a0535053405320a30021a08181e031e13]⟩,⟨2,0x10ce6fde4ac3cd801781204,0x110101001112,[.raw 2 0x35ddf57 8 0x136020304013102]⟩,⟨2,0x790243c1fd4c38e978937a,0x110101021110,[.raw 2 0x35ddf57 34 0x5a3b0191393c3502893301eb3201eb2d3c2c05277a210c1d3018300d04d319013102]⟩,⟨2,0x15458177c744a2cc83bf264,0x110101020001,[.raw 2 0x35ddffd 34 0x1360133013106783b05391e3505332332412d012708211a1a18180c110c0e01b919]⟩,⟨2,0x5654b8cc7273ed287ba96ee,0x120101010001,[.raw 2 0x37dddfd 41 0x136013301310603c23b01e13501c83401af3301c832192e01e12d1a2709260a2102de160a140aad19]⟩,⟨2,0x6a2a1ad91dada248d40088,0x110101201110,[.raw 2 0x35ddf57 10 0x1390224022306013102]⟩,⟨2,0x26ac9907db52a4296cce438,0x2010110001111,[.raw 2 0x3dd7f55 10 0x1340224020306013002]⟩,⟨2,0x408c4415d66614152f0562,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013802]⟩,⟨2,0x12d9630dfc3d9351931572,0x120101111000,[.raw 2 0x37dd57f 25 0x5383c33142f01290a243c230a220a200a1e021c5a15013402]⟩,⟨2,0xa84481781826b72e358c10,0x1021010100110,[.raw 2 0x1f777d7 29 0xa3b0f3519340530052d01271e240a230a22021923150133012f012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14244.length) := [(0x3d49c8abc6b71acfc485174,3,16),(0x2db94c8f596575ba5ebf210,13,48),(0x66f94157fec099e6f4ea64,13,58),(0xfa2812888f89ef4426f330,14,55),(0x4c07bb7180a9263fc01a95c,14,58),(0x6afebdc8dcafc3c357cfd04,15,47),(0x14389ed31748c55a07aad6c,16,22),(0x62ab5abf218662c5777f34,16,26),(0x17f352026b73634211c8e5c,16,33),(0xc2b24fd7b0cc658d5b5a56,16,53),(0x56074ba8e610ef70df20fe8,16,57),(0x17330531f43dbc3d68fddee,16,58),(0xfa2812888f89ef4426f330,18,43),(0x2299ddb1bc66b2b05e7466e,18,46),(0x26a9610bd6568cf1f11dbda,18,50),(0x9ad6b6a3820cefce4085486,18,51),(0x2e57965cadcadb6eba594ca,18,52),(0x218eb6048c922ab967031f4,18,58),(0x4a47197cf781816c26bc566,18,59),(0xacd3c772fcea8b21af58eae,19,48),(0x3d8d294aa62625f348387cc,19,52),(0x18dda9d47546c72eee70228,19,53),(0x2ec6f15d661f1d641ede544,21,47),(0x51d28f60cc272b4998097ee,22,43),(0x10cfd890108eaa3f841a076,22,47),(0x54b0fe2e80d4807afad8e0a,22,52),(0x6bb3195f60f42c75211a2,23,39),(0x94431b22bb48af3173b8c,24,39),(0x4c275c579999f1d0b5deca6,24,53),(0x28aa51ed5f9d6c2873d3470,25,29),(0x162deeaa572e48684089cc56,26,48),(0x76876f089413390d5ffc658,26,55),(0x11176eef6acb65d92304b68,27,58),(0xcdc7ac1edd9a0135aaa406,28,48),(0x86c9031ded326a0bad6280,29,29),(0xbc4891700ed197ab94088,29,42),(0xe88d527a3f7f3b3802deea,29,45),(0x2fae4fc8e6b8a8c0fa795f0,29,48),(0x61eafd13dfd528e3279236,29,52),(0x48369408bc4d0a281722c5e,29,53),(0x6540aea76306c3dbb39b84e,29,58),(0x15106bdaa0e5d265a4f066,30,39),(0x3d8cb571ddd56a3fdb6609c,31,52),(0x6bd97e740685e2821de7fa4,32,36),(0x3a4a7246805c3af5ce7f3dc,32,47),(0x237f1e601e87ae064b41afc,32,51),(0x5f56828cd422d942be3ca0,33,36),(0x3bdd3c412a1e4ffc31f1d90,33,46),(0x2683a2919777ddbe4336b2e,33,50),(0x314bcac13e170625a2ad648,33,52),(0x3e5472b0ef43cf50ce0443e,33,54),(0x117a09d3a677b52b7ff7954,34,38),(0x2e10fb8f00cf6a309449034,36,39),(0x78d909fe95b34baa4c7275,38,47),(0xa1c32b8c28d2a75d91dd82,38,48),(0x98224bcb5de5e6b9ed507,38,51),(0x1b836c2fbcc6694f2f67f8,39,39),(0x309d41e47a01618feb52a7,39,44),(0x9c502174af4fade0a4b441,39,49),(0x8590b71dcb0e651bb915a5,39,53),(0xa48b30f28a0f3277e041c4,39,58),(0x15d9408ba28b25fa636501,40,43),(0x72b39cea2e9c3703327c99,40,51),(0x2673ba0abdb053fb7e8a71,40,58),(0x10b03e0b11ab1f8458c55e,41,48),(0x32db14e54da1283bd5e3f0,42,51),(0x36466a9de3cb037853ccda,42,57),(0x51d53a60a8ca8260ca4208,42,58),(0x1062fc77c1bdae58d83fee9,42,59),(0xeb9d562ed101b17bae8c11,44,44),(0x5a7379ec05fba0f4d082f55,46,47),(0x3a18de482365210c6a45297,47,50),(0x18dabd9f867596f1b66a2a08,47,59),(0xc4f22526b61fba77a87310,50,50),(0x8aa666ba2cd9d848fcfe21,53,55),(0x3575af2a6f61bbf1e1cb095,55,58)]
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
theorem conclusion : AffineWireTree.Solves t14244 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14244

namespace W113Vega13.C00.N14245
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14245
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14245.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2879a5980219a16f6b326,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x4e3feea319c4f18011074,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13802012d02]⟩,⟨2,0x1516b009f68cda071c0c6,0x110101000112,[.raw 2 0x35ddfd7 8 0x136020131020304]⟩,⟨2,0x176c4b7efcf77b3869dde,0x1001010110002,[.raw 2 0x1f775ff 8 0x131020136020304]⟩,⟨2,0x5af5f5e9a6ae380a2be36,0x1001010111002,[.raw 2 0x1f7757f 8 0x131020304013602]⟩,⟨2,0x1ff37746cce94421f48ca,0x1001010120001,[.raw 2 0x1f777fd 25 0x13102053514330a32052d021f021b021a0211020e14011415]⟩,⟨2,0x4184a00944094999d6ca0,0x110101001112,[.raw 2 0x35ddf57 8 0x136020304013102]⟩,⟨2,0xe37dfa901ff1d177a4a,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013802]⟩,⟨2,0x2064f0c4267a8a5d21d0a,0x1001010121001,[.raw 2 0x1f7777d 14 0x13102030401340133012c020108]⟩,⟨2,0xb6b891f000f8db0d8f98e,0x120101010001,[.raw 2 0x37dddfd 40 0x14390f36053505341933021d041b04121e110a390f350a341933052b02270c1a0a16021014013715]⟩,⟨2,0x1759941c798489aaa1c4a,0x1021010100111,[.raw 2 0x1f777d5 36 0x2f73906d23506d234482a262901be2102fc1a05d01601be15019610280f1f8717013302]⟩,⟨2,0xf4d22d4b784a599908d4,0x2011010000111,[.raw 2 0x3d77fd5 10 0x1340201300224020306]⟩,⟨2,0x1a3194e2aaa21a263f106,0x2010110001111,[.raw 2 0x3dd7f55 10 0x1340224020306013002]⟩,⟨2,0xac2d56987102872fb066,0x2010110000111,[.raw 2 0x3dd7fd5 10 0x1340224040130020304]⟩,⟨2,0xe4343b898123e38961f4,0x10110021111,[.raw 2 0x3dd7f55 25 0xa39053505340a330532081f041d041a021802140f15013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14245.length) := [(0x398298364fbe9c40fa8e60,3,16),(0xa8abb798cb4b9fbc0a88,13,54),(0x9b0b98dd711f6e5b1a0be,14,45),(0x1b9258634993d20fadc14,14,48),(0x1f5620bb9e70ac09de9110,14,54),(0x847c18101ba0a9ad9cdec,14,55),(0x4c9880a9b1c71574e869a,16,50),(0x135ffddf21b92a737f27e,16,51),(0x2cff6229c6692d9b02f48,16,53),(0x7c21ba2d5ffd8082ae098,17,50),(0xaf0fdb68580e945556588,18,43),(0x8e02074a19eb3e17e711c,18,50),(0x1a260853d35cc076653d50,18,51),(0x42c620c3e4cb1de229e6c,18,53),(0x147e88e4746446a17c370e,18,55),(0xd5c68cef88fa875bd99de,19,48),(0x326666ff4456054db3452,19,53),(0x1432eba43fe697d715a10,19,55),(0x250e297f6769496c32fc,21,29),(0x577cb5e655377c1299ea4,21,55),(0x1af3172f33f6be90df62e,22,43),(0x97347cec19b4e05e01134,22,47),(0xbefeace9602b2e51e469c,22,52),(0x43829da24672827cc53d8,22,55),(0x2b6ca8b782f3212d65b0a,22,57),(0x1850441786eed26fdb7ec,24,31),(0x1cfd3daedb8e8d3b4168f4,24,34),(0x28dcfc2e959d8ea7ddce,24,39),(0x8210c7feb91d848675e46,24,44),(0xf3f6ebc9f5a22a255d65a,24,51),(0x1cae31c4e62d3cb68d35d4,24,54),(0x4a4da36f967f3361a974,25,39),(0x577cb5e655377c1299ea4,25,43),(0xf4f9171f7130a98125926,25,47),(0x1008acc2aa3158a18ddda,25,49),(0x40d778df40a56b2662b0a,25,57),(0xa7b9472192c34e80f44a4,26,47),(0x18347306126e21880b3b10,26,48),(0x3710a9a14bac26d51dfc0,26,55),(0x2dfee21ce52e5b5fada8a,26,57),(0x39ba7879293829516ed4,27,39),(0x54f522dbe5b72856aa834,27,48),(0xed51bda4807387353c058,28,57),(0x2e10d05cfebf1701f42d0,29,29),(0x264009f970455f87e0528,29,32),(0x1829b8e2c96afa14355c,29,39),(0x694c195fe5d7bfa3d18c,29,42),(0x602270a295f760261a0be,29,44),(0x13f4eaea9b12aa7c17011c,29,45),(0x3408beff93c2d487c168,29,48),(0x5a8e963c1837e5d6741fe,29,53),(0x10612128b54429a566c12c,29,54),(0x149bdbd688cd625c6ef6,30,39),(0x125c7e6896355d2423f26,31,39),(0xddeecc9e7eecea58599c,31,43),(0x47ec6d241fea51615f8f2,32,51),(0x4c137770d61d9f38ada3a,33,50),(0xd5e5812be9a08b89ab01a,33,51),(0x3960e4f6a82ffa6df28e,39,39),(0x3481e98af4e31cee7874f,39,47),(0x313f7397193137eec4a22,39,53),(0xc755ad02afeda1b6b0eb,39,56),(0x3434d3ef17827e33fc266,39,57),(0x1064dffd1c2f5439d6e4,42,53),(0xc9f3d742f7f4608afe06,42,55),(0x1358e547f4fb447536973,44,51),(0x85c5cb40170eb4b01a7a7,47,50),(0x2ba702e9bbc136372aeaa0,47,51),(0x1294c75dee8dff1740e2a5,47,53),(0x2e58e41a5894247efbe9f,47,56),(0x35cf0f5c24f2be312eb90,50,51),(0x3201edf7346490611727dc,50,54),(0x1811a27442dbb220e732f5,51,54),(0xe5b0e085552e2188482d1,52,54),(0x7b12f81d1ffa06ecada47,53,54),(0x44a259b890cda790f52a5,55,57)]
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
theorem conclusion : AffineWireTree.Solves t14245 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14245

namespace W113Vega13.C00.N14248
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14248
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14248.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x6c9a65ecede831ca6889f0,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13802012d020904]⟩,⟨2,0x1731e747441e1a1d22ea032,0x1001100111200,[.raw 2 0x1f5f57f 25 0xf3905380f37053505340530021a0618021114031e15012d02]⟩,⟨2,0xe4c40ff9e43643c673fd02,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x4c2251755870adcea6a5ac,0x1001010120001,[.raw 2 0x1f777fd 25 0x13102053514330a32052d021f021b021a0211020e14011415]⟩,⟨2,0x35a58609e66568f62adc772,0x1001010210001,[.raw 2 0x1f77dfd 31 0x1310232393237193605350a330532052c02276e230c21161e32031401781b]⟩,⟨2,0x14443ce801e31fd7b16402c,0x110101000112,[.raw 2 0x35ddfd7 8 0x136020131020304]⟩,⟨2,0x152e1362f810713a95e4ba8,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13902012d02]⟩,⟨2,0x3aae41c84e90133c0e43c86,0x110101001112,[.raw 2 0x35ddf57 8 0x136020304013102]⟩,⟨2,0x100a0582730b857428acca0,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13802012b020b04]⟩,⟨2,0x116f48fb3e1fa0ca5023536,0x2101100111000,[.raw 2 0x375f57f 10 0x139020138012d012b06]⟩,⟨2,0xd836d9dc84113b23f5c472,0x120101011000,[.raw 2 0x37ddd7f 37 0x1330204a63504a63402f73202f73102f72d332a1d294621018c1a0594164615460f16ed19]⟩,⟨2,0x999cf8b6e8197329ed67da,0x110101021000,[.raw 2 0x35ddf7f 21 0x1330223340531232c0129021d1a1a021902104611]⟩,⟨2,0x119ee6a78ec238ffef4342e,0x1001010120011,[.raw 2 0x1f777f5 25 0x131020104053805350f33052d0221021f02180211020e1413]⟩,⟨2,0x27bed8ee7b7961147b035a0,0x20101010001,[.raw 2 0x3fdddfd 31 0x13701330131060a351e34283303271e231e22141a08160410040d780b5517]⟩,⟨2,0x4ccfffe0e51aebac85af26,0x1021010100111,[.raw 2 0x1f777d5 37 0x4a63504a63402f73202f73102f72d332a1d294621018c1a0594164615460f16ed19013302]⟩,⟨2,0x5c9c57b727285815c3eef6,0x10110200111,[.raw 2 0x3dd7fd5 12 0x13702220207060130020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14248.length) := [(0x6ea2f8c8659a5804d23e74,1,39),(0x655241863c8a17fb71b3054,3,15),(0x1b697fbe7deb2ed1e4264614,3,16),(0x646e96d100aa8bcf589b912,3,52),(0x89bbae63037c4c8053e505a,13,48),(0x857c2de4873d73a6896aa8c,13,55),(0xbf51c8dba039c830b617f4,14,14),(0x456cd6b6f910c0afa9fa24,14,45),(0x26091e0985b7d69c3cf1c00,16,31),(0x13c7b325b31be2b04aceda0,16,35),(0x1283dd83290b1aaa5d15264,17,57),(0x498bfc40245d44eb1e4056,19,48),(0x73bfeac0d9cc863a5636834,20,35),(0x5b56781101c4a504d4de236,20,48),(0x42ae9e98a3a580c45941f72,20,51),(0x470a44c306404bf4fbee76,21,51),(0x69ff3f0a099801c82a365a4,22,43),(0x44cae94e3f8ce17cda99c9a,22,48),(0x8a6e35df50750b26b560238,22,52),(0x468538d7f8817b4167a67aa,23,49),(0xc3b3b3fed8fdbb3280d88e6,23,51),(0x2004f7399cd19deb124fc4,24,31),(0x139efa529dc029620317de50,24,34),(0x6a1c41f31295c82d3f2352,24,39),(0xf869a0d05ee8f56f1888660,24,55),(0x1189a395460ec544bbbe044,25,25),(0x2d41aa34585c8e3b1086a8,25,39),(0x2b5453f3077936c7bb55964,25,43),(0x875fa3f975007254b01c19e,25,49),(0xbc174b0df5e00089d5cc080,26,57),(0xa1dc4bae230fa56c387bd0,27,31),(0x1eff4b2f39908adb929848,27,39),(0x8217564cf688f422c8e3d0,27,44),(0x568eceb1284d0eb44b99b4,28,49),(0x21e4d98921265afe0f2e28e,28,51),(0x79a392edc8198e994f52c0,29,29),(0x45e7a4f0a6ad81fe53886,29,39),(0x1446a8c78fc55aa318d8a6e,29,44),(0x6f1fb0906fb57098b0e89a,29,48),(0x41e44612d61a191d99bb32,29,50),(0x361848b2f98873f94894a6c,29,55),(0xed9a01b3ed7919f71be968,30,49),(0x8cd1693d2ebfb27a7c08268,30,55),(0x74c663caeff7f072f4d2894,31,52),(0x403801dd73cae96d6db3ec,32,51),(0x4462160616d5288b82143b8,33,50),(0x6e0ce58002f93cf6dfa1b18,33,51),(0x11bd15ce024361750cd2b2e,33,52),(0x3826638e81ebcc073324314,33,55),(0x2fce529bb1026c97552b57c,33,56),(0x504551a5c680180c9cb0e84,33,57),(0x65115d0db7123c4f301f16,34,38),(0x118975d5e08ca0bf40e7bd2,34,39),(0x38f88a175fd1bff778928e,34,40),(0xd28370db1d28d71a093a88,34,41),(0x13425d38fcff943142f2f4,35,41),(0xa077cbdb7f94cf6a4ea3b68,35,43),(0x14d2054498394269aef00b2,36,39),(0x6eca3e57a1158b1d096f45,38,51),(0x6cb4a964a9cea6fae14b7a,38,55),(0x162add7131e4d07dc4c9154,38,57),(0xad0138160c9a1775d7d20,39,39),(0xbb986893f054b4d7e0c3cf,39,44),(0x46d4c2981535050d1441fa,39,53),(0x549255275759837157a513,41,48),(0x15df1049bc8dd5e2d2d9bb,41,51),(0x88559772484fd5c71b3b37,42,51),(0x57ff377f533d58220307ff,44,44),(0x91bf81d6818fdec3f8e438,44,55),(0xd7c9db4c269002fdb1ae92,47,53),(0x86abea854d770fb5d9243af,48,50),(0x912710ddd5a05998d07960,50,50),(0x2e4aab7fce0fed60cffea93,50,53),(0xa09c352557be038ba1e24fe,50,55),(0xce3141183220072a3675801,53,55),(0xb4d1c1b24a37258dca06d11,53,57)]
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
theorem conclusion : AffineWireTree.Solves t14248 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14248

namespace W113Vega13.C00.N14249
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14249
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14249.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xb79e70e44c38b894d148,0x1001010110002,[.raw 2 0x1f775ff 8 0x131020136020304]⟩,⟨2,0x24fc875706ff46d9fd3a4,0x1001010111002,[.raw 2 0x1f7757f 8 0x131020304013602]⟩,⟨2,0x320abaff0eb7937523d50,0x1001010120001,[.raw 2 0x1f777fd 25 0x13102053514330a32052d021f021b021a0211020e14011415]⟩,⟨2,0x3c0a5892bbced47c9303c,0x1001100111200,[.raw 2 0x1f5f57f 8 0x138020904012d02]⟩,⟨2,0x43d52dbcc1c741a015d70,0x110101001112,[.raw 2 0x35ddf57 8 0x136020304013102]⟩,⟨2,0x67513fd2d939ecf2b7a58,0x120101010001,[.raw 2 0x37dddfd 33 0x1360133013106053905350f340a3305320a3101270a230a22021a1e030a011919]⟩,⟨2,0x1660f692c7d69a1a34930,0x1101102111000,[.raw 2 0x175f57f 27 0x3a93301af3003281127641a46186413018c121e1106d213013902]⟩,⟨2,0xfeb7b06d70304ef48a90,0x1101100111002,[.raw 2 0x175f57f 8 0x12f020b04013902]⟩,⟨2,0x2ba48c20697f984e29234,0x1101102110000,[.raw 2 0x175f5ff 27 0x4b3301af30042a01276424141d32181e130a120293130139020304]⟩,⟨2,0x2cd0eb34cba97a6be6554,0x10110201111,[.raw 2 0x3dd7f55 37 0x4c4391435019133373203c72f032909882201d41f501e0e1d2c1a2418501406a01b013002]⟩,⟨2,0x19745b1f2c8b688920610,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13802012b020b04]⟩,⟨2,0x6c26daa529f4de99338,0x2100100111100,[.raw 2 0x37df55f 8 0x138020b04012b02]⟩,⟨2,0x31fd484333af9f05ed28,0x1001010120011,[.raw 2 0x1f777f5 25 0x131020104053805350f33052d0221021f02180211020e1413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14249.length) := [(0x63ab0de6fcc2d69413410,1,18),(0x2867d09d8cd4194038690,1,29),(0x1adca14c888d1bd21936e,1,42),(0xdb08b89935d8881fca904,1,54),(0x1f3f92efa678eecd01f588,3,16),(0x1c51007b014dfc85363580,3,52),(0x1554ed1508002cc8f4470,11,22),(0xf85d98d5378c6fb4eb238,11,33),(0x6f5229103fa5189b06a98,11,52),(0x2568454db3ffd3a7ddca8,11,55),(0x5d123b08ffeb813858ea0,13,48),(0xe8d682ca0a5c46d8d930,16,22),(0x1837d4e4834fda76193f8,16,31),(0x7bdc19907f37d72af9820,16,35),(0x4856b394bceaf61972800,16,47),(0x3aa04848d24c3fedbb00,16,54),(0x17bffebcc26cbc8f59728,16,55),(0x50f757bf80399ce10798,16,56),(0x3e31a4e977eb3d9350d34,17,56),(0x854902123dc2f18bbdd98,18,49),(0x18b611a02a69335a0a6dd2,18,51),(0xf5f2d7a79f62fe50a488,18,52),(0xb9cbaf678f3aa6db2d288,19,48),(0xa05125cd93158747bb38,19,51),(0x159e71e0ba3b0b7fe3ba8,19,53),(0x5ccd62854b0aa2282088c,20,48),(0x66723b1f3cab79ad923e6,20,51),(0xa557dbe008845e69a5d08,22,52),(0x2d8f9e0d5fec636c6a5c0,23,34),(0x20c6dd343cbe5330f57040,24,34),(0xe660e23bfe3a057c7810,24,39),(0x36c062358dfd1b41adce8,24,44),(0x8f15676827bf377fefe68,24,48),(0xe4b02fa046a1c0b4cd1c8,24,51),(0xd4a8c9b2ccc1f3109856c,24,55),(0x41f5895b51ded7b3c390,25,39),(0x6073fbf79fb6066caf27c,25,47),(0x1060df4fb1480e107c204c,25,49),(0x147a7dc441d3f5732ac804,26,47),(0x5befd6a0e09b1bca571f0,26,48),(0x2f55f72d1b83e81431f2,26,56),(0x2f42aad2939345a6398a8,28,51),(0x4cf12d78e8a4d71c1098,29,29),(0x52682680777344c83f634,29,44),(0x8554c6df15f9cf568eb74,29,50),(0x8af7480f7b6ef62f656a,29,51),(0x55a5b0aab572093e05fe4,29,53),(0x5a80cf17c72f5bdd50284,29,55),(0x1024b47a8f9e8c2edcd600,29,57),(0x96365971b16635b683860,30,36),(0x73b4e599453c457b7f762,33,50),(0xc90183b75c5a39f84814a,33,51),(0x63a0f1ab98834bc59eb8,34,39),(0x22e087e1728f4afa604f8,34,41),(0x250f9cd0fe7867d8d4d4c,35,39),(0xf7ac32feb15ad6e4809d8,35,43),(0x20f2e27a5fac8ddc1c570,35,52),(0x68fdb88228f8aba537d20,36,53),(0xbe36b7ce1df51118dba,39,39),(0x655682448c7d52caa38a,39,44),(0x10cff903bd367bbaca13c,39,47),(0x2b48a2c1c16a9acff712,39,48),(0x603107579e7777acb0fc,39,49),(0x981f88408044599762e4,39,53),(0x10c568735876fc2c3b354,39,55),(0xde18d8ff957d9a49077c,41,51),(0xa518dbd8b360dae67255,42,51),(0x8c4f8abc8883b2604e7a4,43,43),(0x190cade81efb5d233540c,44,50),(0x4e70633f24a109193bf76,47,49),(0x217a510f2ffe47586e24d0,47,51),(0x1d8f56dfc5f00b4f7b46e0,47,53),(0x36c910841f8fbdf642f70,48,48),(0x1582c62658609c88436d6,48,50),(0x51f331781f35b6621ec24,48,52),(0x763d8df61c0831842ea29,50,54),(0x80ffb84adee66085d20c6,50,56),(0x126b3e5c13a71f6c979ea2,52,54)]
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
theorem conclusion : AffineWireTree.Solves t14249 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14249

namespace W113Vega13.C00.N14254
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14254
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14254.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0x57c7b157f9cecac1b57237a,0x110201000011,[.raw 2 0x35fdff5 22 0x13c02012a01290128012701261421141a461801af11]⟩,⟨2,0xa77bd7bf3ea41144718cbc8e,0x120101000011,[.raw 2 0x37ddff5 25 0x13c02193b19350a342333022614230a1a041814160a0f5515]⟩,⟨2,0x1904ad5d5fd25f1fefde0bc0,0x112011000011,[.raw 2 0x35f5ff5 23 0x138020f3c053a0537053505340a30021a08181e030f13]⟩,⟨2,0x15b2eaa334dc46a03aff0c48,0x1001010110002,[.raw 2 0x1f775ff 8 0x131020136020304]⟩,⟨2,0x128096aa1a543d9fbc0e7a0a,0x1001010111002,[.raw 2 0x1f7757f 8 0x131020304013602]⟩,⟨2,0x264b80307b1fe44db142df88,0x1002100111100,[.raw 2 0x1fdf55f 23 0xf3c053a0537053505340a30021a08181e030f13013802]⟩,⟨2,0x2722ede639dda119dc926dce,0x1001010210001,[.raw 2 0x1f77dfd 27 0x131021e3c0535053201270a230820021f021e081a02110a032317]⟩,⟨2,0x8c4624b4a08efc3ee9f23d2,0x110101021000,[.raw 2 0x35ddf7f 28 0x133020a390535783405320f31052d732c04295a1a0419041001f517]⟩,⟨2,0x10987ebc7c4de239607214d6,0x110012000111,[.raw 2 0x35f7fd5 32 0x12d023c3c32370535283305324b301e2f142b01271e2310192e1801be036e1b]⟩,⟨2,0x139839b6e4795fcd9a69197a,0x110011000211,[.raw 2 0x35f5ff5 23 0x12d020f3c053a0537053505340a30021a08181e030f13]⟩,⟨2,0x1538a4a8dd5f64bf7a90b34,0x110011001211,[.raw 2 0x35f5f75 23 0x12d0203040f3c053a0537053505340a30021a08180f11]⟩,⟨2,0x8d4f63ef0e2073b0990530e,0x1001100110200,[.raw 2 0x1f5f5ff 23 0xf3c053a0537053505340a30021a08180f11012d020304]⟩,⟨2,0x3567f1340fcae169410b864,0x2100100111100,[.raw 2 0x37df55f 6 0x13a02012b02]⟩,⟨2,0xe90d94376e326fd3c8b1430,0x1001200110100,[.raw 2 0x1f7f5df 38 0xf3c053a0537053505340a30021a08180f110a3c053805330531041f02190218021014030f13]⟩,⟨2,0x10f3318ec2c232390ccb0f96,0x110101020100,[.raw 2 0x35ddfdf 14 0x1340133012c06013b0222020306]⟩,⟨2,0x4f5e71bcdc1840fdb85bd3e,0x11011020011,[.raw 2 0x3d75ff5 25 0x53c0a3b05380a350a330531041f021a021902140f15013a02]⟩,⟨2,0x90883ddd1e7c6677848a648,0x20101010001,[.raw 2 0x3fdddfd 31 0x13701330131064b3a5a3819350f3428330f3003271a1a14161010040d7317]⟩,⟨2,0x10595bef6279df02918d5faa,0x111011000021,[.raw 2 0x3575ffd 6 0x13802013202]⟩,⟨2,0x8d4f1c00ff354e7231dea42,0x1020100110100,[.raw 2 0x1fdf5df 31 0x53a193714350534053214310a300f2e142402180610020f23190138020304]⟩,⟨2,0xf6bfb3f06b0fce40fd3d3a,0x10101001112,[.raw 2 0x3dddf57 12 0x137020304013a0138013106]⟩,⟨2,0x2020e82d221275a706e306e,0x1100200111100,[.raw 2 0x17ff55f 19 0x13a020a3c0a38053705330219061802160a0f]⟩,⟨2,0x180b46a83a44538f2bce7d4c,0x120101110000,[.raw 2 0x37dd5ff 31 0x1963c4b350196330196314b2c0229032732201e191e100293150134020304]⟩,⟨2,0x2afdc04d5f3043d9c620ede8,0x100101210100,[.raw 2 0x37ddddf 10 0x12c02012b0222020306]⟩,⟨2,0x19134bef2eb00a28ad08900,0x1101002110000,[.raw 2 0x177f5ff 17 0x1300205370533041f0219021802160a0d]⟩,⟨2,0x2753f72c602342c8857959c,0x10110200111,[.raw 2 0x3dd7fd5 25 0x53c0537053505310a22041f0219021802100a130130020304]⟩,⟨2,0x1b6ac042a85f7bfa675bbd78,0x10110020111,[.raw 2 0x3dd7fd5 29 0x1e3c053b0a3505340f3305310f2d0a24081a0a1802100f170130020304]⟩,⟨2,0x157700faaf5557a6713bdf34,0x1001011020011,[.raw 2 0x1f75ff5 29 0x13b021e3a0539233519333222022102200c1f041c021a0410040f4b19]⟩,⟨2,0x9419430d9da7d7883122932,0x11011200011,[.raw 2 0x3d75ff5 21 0xa3c0a380537053314230219061802160a11013a02]⟩,⟨2,0x68c03c02c744a6d55642d740,0x110201011000,[.raw 2 0x35fdd7f 15 0x133020f3c0a23021a0618020e050b]⟩,⟨2,0x1bb02d560328df28452e528,0x1120101010000,[.raw 2 0x17dddff 31 0x134013301300224080f380a3705350a231422021f021a041802161e031415]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14254.length) := [(0x11ff3308e723e6a9ef363a94,3,40),(0x545b3a3f8c61feb639f8722,3,41),(0x2f2e6bd2dd6f2e4866706974,13,18),(0x320a92e62947091bddaa0a00,13,31),(0x312cd36b98d2a6171364caac,14,14),(0x2b2a4ecd392cdf9385940898,14,22),(0x21bbc73f45985f8b3db414c,14,26),(0x3ecf25238a707fb2c13bbeca,15,58),(0x45dbbe6c77aed7c0c802c,16,16),(0x5731d8d4a9ced53be242a28c,16,22),(0x379813150c003940d103c448,16,31),(0x25dd82d3041bea2de6563962,17,48),(0xa30380aadcab988faa7d8494,17,58),(0xbb81108e37cce1b7fbf320ee,19,48),(0xa1f521fbbdc31a93d924898,20,25),(0x197d065a2f4d1f104bdd6678,22,22),(0xe278e1d03c0998b58d4b6c,22,26),(0x2a0179c3c926e81784e1b22,22,40),(0xbe6a94ce4745310fa5e431e,22,49),(0x757b9e4ec22121cb64a5b6e0,23,53),(0x4f610717fde80060b0d78658,24,24),(0x12d9c429d47bb8f1a9d6f924,24,32),(0xce9ba8f5f5232bd57ef01b2,24,38),(0xc4f92aa7649d9b19ecc865c,24,39),(0x57a34ce8fd399c387e3c31a,24,40),(0x98e93c4a0c971c09e21ce3a,24,42),(0x104204539d416095590173b8,24,53),(0x216ce997aa79f21d8ab23cc,25,41),(0x1e50db3ad0a6c6fc5368b6,25,43),(0x354d4232d76a01738df86700,26,26),(0x46678841e73ca87bdd62ff6e,26,48),(0x1b31536a6e3993049c479a10,28,51),(0xaf0285b250c867ef227f57c,29,30),(0x25fbf8f9c1b1cec4cddfa3c,32,32),(0x627c554f27f9cdd3a12f5fc,32,33),(0x6863e6b49fa0c63f6ac5b490,33,48),(0x248f1e51b730c8defad53286,33,51),(0x30955d35019685e1a77ebcb6,35,41),(0x7ac4b8430a9e6c0857008f,38,39),(0x4675a394072afb3a714dc7,38,44),(0x18b9740f8dc8527f9c48f25,38,50),(0x27c6d5badd3fa2b8e3d1ca1,38,51),(0x60311ee0131be4f4eb7541b,38,53),(0x10301e1ef0f444f4fc86978a,38,58),(0x51717715524ac44fb884ccdc,38,60),(0x8769116fc1d746fd85a041,39,41),(0x2952c3cc8b3a890ffdac905,39,43),(0x82b9316c1173957dbd9460e,39,48),(0x58d42c12604ea1d4ea094e,39,49),(0x14554ae7c6d6383f136bf0d,39,51),(0xb80a829be04ae0cdfb61a06,39,53),(0x7fa118d3fdf1a3041d287c3,39,55),(0x2190973a655c2653552b61,39,59),(0x13e933b0359d40736430202a,40,49),(0x6293c8cb45a9ac114248c73,41,55),(0xfa5b12fc2694f4b363b35b1,41,59),(0x4a6aedc110ac9284db74a86,41,60),(0x14b4f08fd4d0bb2ba6939f0,42,43),(0x2050597d6142204197f95315,42,45),(0x165005f329277e075109936e,42,51),(0xc05179901c7f2f27b1745e4,42,53),(0x572b7fd0f364345dde1c1bf,42,55)]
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
theorem conclusion : AffineWireTree.Solves t14254 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14254

namespace W113Vega13.C00.N14255
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14255
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14255.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x19bc2cca5a8391f99439e,0x110101000211,[.raw 2 0x35ddff5 6 0x13602013c02]⟩,⟨2,0x5211cf5ec207133a59790,0x1001010120001,[.raw 2 0x1f777fd 31 0x131020f3c413932350f3401b4337332732d06273621141a0e180e0d028919]⟩,⟨2,0x3bc460c24170bf893d3d2,0x1001010111002,[.raw 2 0x1f7757f 8 0x131020304013602]⟩,⟨2,0x7ffd45a37502bce1cc9e4,0x110101001112,[.raw 2 0x35ddf57 8 0x136020304013102]⟩,⟨2,0xd61f723e95f82b52f1fe,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13a02013802]⟩,⟨2,0xca939bbd04a4039766668,0x110101020001,[.raw 2 0x35ddffd 12 0x1360133013106013c020104]⟩,⟨2,0x768679a2bfc8ebb65d6ce,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x4bcef01d776195b7f692e,0x2100101111000,[.raw 2 0x37dd57f 10 0x1300224020306013402]⟩,⟨2,0x82ef7ae1048b4dd000bc,0x1001010121110,[.raw 2 0x1f77757 12 0x13c02010401360133013106]⟩,⟨2,0xfc19976dcb9437be8f2e,0x211011000011,[.raw 2 0x3d75ff5 6 0x13802013a02]⟩,⟨2,0xc231809ea41ddebb4df8,0x111021000011,[.raw 2 0x357dff5 8 0x13802013c022404]⟩,⟨2,0x227d0497658510cbbea06,0x1101002110000,[.raw 2 0x177f5ff 17 0x1300205370533041f0219021802160a0d]⟩,⟨2,0x46cbd9812da9bbc1a600,0x1101001210000,[.raw 2 0x177ddff 19 0x13002053705331422041f0219021802160a0f]⟩,⟨2,0x21bb2456ebba48af02136,0x10110201111,[.raw 2 0x3dd7f55 19 0x53705331422041f0219021802160a0f013002]⟩,⟨2,0x14c6d89f61fc45536212c,0x101101020011,[.raw 2 0x375dff5 14 0x13902013c01340133022402230a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14255.length) := [(0x193680f71c3a6a6155aae8,3,16),(0x1258924c170f530e84259e,13,48),(0x71ecd21543cd625f6cf70,14,56),(0x27bcf66bad564ebe0218c,16,18),(0x5ed9a4fb99c98268196f0,16,22),(0x19695a943712d9684704bc,16,35),(0xddbcfa450c56f63251ca,16,53),(0xa6c8e0549f2a996ade18a,18,43),(0x27156db75c6a9e4601718,18,50),(0x1587e30b1f5fc7928c4786,18,51),(0xd7afe6161857167595ae,18,52),(0x3ef4c2e7480489bf2a3a0,19,48),(0x5c188d7739c2a28537454,22,43),(0x1052948f1f1cf2e6f04132,22,47),(0xf2164f85e0ba7df413254,22,52),(0xbf87977884edf4538cdb8,23,36),(0x16b98b717dbe437b48660c,24,34),(0x1a666e3b5fc153156c030,24,36),(0x23e87a4c883dc35b2c720,24,39),(0x3362a8ca26b571c384d7c,25,34),(0x5810cea1a59404bb6129c,25,47),(0x273d87b21f229b9e2aed0,25,48),(0xbf591f1b81ab7d6dbeeea,25,49),(0x99cd2d537c5751756bb2a,25,56),(0x1b58471eb2a289d9afa49c,26,48),(0x147e2e63e017d1bf1fde36,26,57),(0x6b38c0895cbad4d1eada2,26,58),(0xc5cc9837c2890684272c,29,48),(0x9c82d4923340f9190b95c,29,51),(0x8a9c948209abc3a516b78,29,55),(0x3590644a8ccffd24a102,30,47),(0x7df82bc3b42d193482354,30,57),(0x6602ef3123dbf58f0a902,31,52),(0x15601c0f91112e7a66bd90,33,51),(0x1c49ca41bc608340926a6,33,52),(0x196ec7f24f41fcde4bb8f2,33,58),(0x28913646eaa3fd84bf34c,34,38),(0x224ff42dc2574224f2eee,34,39),(0x2bbbddbe8d3b52ecf2cc2,34,40),(0x142cb8c5d100b71ec6430,34,41),(0x291f19e5a2f8b1f37b34,34,42),(0x4c6a8180a4e11babb880c,36,39),(0x2ce4a1d424c6891169ec,38,48),(0x13eda7aa10c48918400a1,38,51),(0x44bf271957278797d66,38,55),(0x3cc74926a61990c0a13,39,39),(0x1528aa1657c920ed09dda,39,44),(0x593d377868b848183ad,39,47),(0x17a3a03815526c16e6c20,39,48),(0x13c11cc7b6097bd916986,39,49),(0x1f33eba978952d343ff4a,39,55),(0x15ddccf83abb4736c508b,39,57),(0x37cda70c2a9a18667245c,40,51),(0x1afa3803b1c3d392afd1,41,48),(0x24f9f87484d9315dcbb5c,41,55),(0x356d025face2a97a8bf48,42,48),(0x563052414b37396ff5d56,42,51),(0x76b7c3cee9be30e3723d,42,56),(0x18db8ffcd30df7c25b9f43,44,57),(0x66d0fa1fae070c46787383,45,52),(0xa9d575ae7a2245897656b,45,57),(0x3b8c67639d8fc20250daa,46,51),(0x38cf7ed9534ea6d6abcfa,46,55),(0x1d8cbe4466fd3f7f055201,47,53),(0x12b842511d0df14000542d,47,60),(0x1c12d8b055223ff928e89,48,50),(0x32aec7e6b0195f902138b2,49,49),(0xecb2aa662e71e4658f369,50,57),(0x1eb4ec133a06630fced17,50,58),(0x7e6ff0c14af4d05fdf2ae,51,55),(0x240bce84c214400a2b3a97,52,54),(0x21774c68bba526b3faee83,53,55),(0x730b3aadcd97cd62fa167,53,57),(0x1a9994751ec94299be9f2f,56,56),(0x65dbbd5c0c88975adf4a3,57,60),(0x403b52fcb062ce34660db,58,58)]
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
theorem conclusion : AffineWireTree.Solves t14255 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14255

namespace W113Vega13.C00.N14256
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14256
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14256.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x48a24d5b022620548205dfe0,0x110101001112,[.raw 2 0x35ddf57 8 0x136020304013102]⟩,⟨2,0xc82f5f5fc62ada8e4759404,0x110101000112,[.raw 2 0x35ddfd7 8 0x136020131020304]⟩,⟨2,0x1afed2c2930c2ef5d5d25fba,0x1001010111002,[.raw 2 0x1f7757f 8 0x131020304013602]⟩,⟨2,0xee43a94d1c4ccd7e8bbba58,0x1001010210001,[.raw 2 0x1f77dfd 31 0x13102143b0539143705330f32022746230c210c1e041d021304120a03551b]⟩,⟨2,0x731fab04a085e7832aacc24,0x1001100111200,[.raw 2 0x1f5f57f 29 0x53b023a0439073702350734013304320a30042f061816031419012d02]⟩,⟨2,0xc5d8f733c2532a7a25ef9ca,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13a02013802]⟩,⟨2,0xb3213dc92d36a1b8004a4d6,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0xe2aac53c2ddb9641a46a642,0x1001001210001,[.raw 2 0x1f7ddfd 31 0x13701310130020308053b05380533052d1422021f021e0418021014011415]⟩,⟨2,0x4752b2bc45d049b7a5d076,0x110101020100,[.raw 2 0x35ddfdf 14 0x1340133012c0601310203020106]⟩,⟨2,0x424341f0a443d6f67e489a6,0x110101200110,[.raw 2 0x35ddfd7 34 0x4b3b323714360f3519322830232d192c02270c1e141d1a19101001911b0131020304]⟩,⟨2,0x2147b281671153e7a3d4589c,0x110101021000,[.raw 2 0x35ddf7f 28 0x133020a390535783405320f31052d732c04295a1a0419041001f517]⟩,⟨2,0x175d1bfbebbce7517ecdc71c,0x110110201100,[.raw 2 0x35d7f5f 38 0xf3b053805330a31052d021f021e04180210141301390137013201310130012b022302030211]⟩,⟨2,0x1c414ccacb214c891c0ecd8,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x27d7d0dbdb65a4ad056a8692,0x120100111100,[.raw 2 0x37df55f 25 0x143b05350a33052c0a2202210220041d061a060f2815012b02]⟩,⟨2,0x71a6e8e6d371c270699b76c,0x1001010121001,[.raw 2 0x1f7777d 33 0x1310203042d391e352d3446332d320f303c2d0f2c01272824041904180410501b]⟩,⟨2,0x3c2461b6de9133c9dee4f2c,0x110011000211,[.raw 2 0x35f5ff5 29 0x12d02053b023a0439073702350734013304320a30042f061816031419]⟩,⟨2,0x110b107f4efbb55bbf5f5cde,0x110211000011,[.raw 2 0x35f5ff5 31 0x138022404053b023a0439073702350734013304320a30042f061816031419]⟩,⟨2,0x11099df26b29b1b8efd95eda,0x112011000011,[.raw 2 0x35f5ff5 29 0x13802053b023a0439073702350734013304320a30042f061816031419]⟩,⟨2,0x19309db958b548bf9d051590,0x1001001210011,[.raw 2 0x1f7ddf5 38 0x1390137013201310130012b0223020302110f3b053805330a31052d021f021e041802101413]⟩,⟨2,0x5243dab6a3801e02d0124fa,0x10112001111,[.raw 2 0x3dd7f55 17 0x5370533041f0219021802160a0d013002]⟩,⟨2,0x17a3716263b4de74833cee72,0x20101010001,[.raw 2 0x3fdddfd 27 0x1370133013106193b053805340533053001270c1a0210080d1e13]⟩,⟨2,0x353f71db34d88207622ef2c,0x1021011000011,[.raw 2 0x1f75ff5 25 0x12b02143b05350a33052c0a2202210220041d061a060f2815]⟩,⟨2,0x43788f00b47fcecb3cc0c4a,0x10110201111,[.raw 2 0x3dd7f55 19 0x53705331422041f0219021802160a0f013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14256.length) := [(0x703bbb601d10f4733f5c6da8,3,16),(0x9d076af0e3615cdc9bd416e,3,40),(0x1b6dc278a57a3e63ad3d7544,14,14),(0x30b5e2450bf7a9c7c370d4ec,14,16),(0x1f4cb455b3ad84d8092e93e2,14,46),(0x6861c69a34a00a394a7f1312,14,52),(0x94c4afe71377c39a5578b8f4,14,57),(0x35010494c38e1e384e1b18a2,15,51),(0xa4120bfc6b009bf92b15f050,15,59),(0x66e3cc89806954d3f3ef244,16,22),(0x322b28ca37275609548892dc,16,26),(0x114816bb92348e5c15994b0,16,31),(0x33aec0c7f9fd5a7a4a31a354,17,47),(0x5ea1d27bf08a461b9004cf48,17,50),(0x6c755d1845134b5361291206,17,57),(0x681000b82579e82097b16d16,18,52),(0x204596f1f3081eedb3b34ee,18,58),(0x12426329eec419b0931f6840,21,57),(0x2e45101195479c8ddf6e42c4,23,49),(0x3e289379367e7091f387f3d4,23,51),(0x7955255709625d80938a8d8,24,24),(0x11f887cf02a3ecee36dde90,24,25),(0x47ed419da4ed72355ee836c,24,39),(0x1ed78c082858c2edd2f99244,24,53),(0xd74584d1722fd3ae2cd0c3c,24,55),(0x213a82af046859a13f77cd9c,25,25),(0x431263d5cb482b6960255728,25,48),(0xb47300e1b4feef800b91c42a,25,49),(0x36444ccf16eda593ac8b2498,26,46),(0x6e2d4314ba4ca96367eb730,26,47),(0x76f7ff2ad10723e55e1a98ec,26,59),(0x157770b6edf91ed1a40cfb2c,27,57),(0x16acb7e9bea2952f0e7d2a56,30,51),(0x403104cd826d5a76ef4b1d6c,31,51),(0xbd43ca89af02276892cb06e6,31,52),(0x2d8b74351cc4b34816e36782,31,59),(0x516f70247d1b4db74f153640,32,50),(0xbebe4054d16715076526eefa,32,57),(0x601e4077bbd99d028fa564a,33,46),(0x1d726d970eebf67aab0b8488,33,50),(0x5996dbcf58c44dc6ede3b1e6,33,51),(0x2c00cda1b95908acf4e5f6b6,33,57),(0x1022ba08dcdbf8052e64e0c4,36,39),(0xcdb0b7e43187a6cb0ae2cb2,38,43),(0x3f2d3cea7550483f6fab1f8,38,47),(0x50fa18e9c499ef18262ebdf,38,51),(0x2277af99dcd0c0c14366f1cf,38,59),(0x7a9a1389bfb889013e8b96,39,39),(0x422a408fb588a88a34bed26,39,44),(0x3b31fa66f9fb6abb5b8d47d,39,45),(0x5a58770c1b4fda33a92a731,39,53),(0xa3aec299e72c281019e71b6,39,55),(0x23833089000f161138043e6,39,56),(0x1ed39569034ae1533eb02f8,39,59),(0x1268088f4de2d3fcab8d4e4,40,48),(0xe02e08a1d61895666c9eab0,40,51),(0x17c81f36dcf8ca3f6ee8e77,41,48),(0x3fb07b7ad9f44589e557cf4,41,51),(0x5c74203e73c8550880e5db8,41,55),(0x308fbb83cc531c85f2353d5,42,48),(0xcbbf9ec474bd85e01a6ece5,42,51),(0x2dd05245787676bc9f4fe61,42,57),(0x51c13d55922b65d52d361534,44,55),(0x27da64e03a5716d2a0c557df,45,47),(0x331414e41773c8395a619208,46,46),(0x17fb1a71ee8a3af938ff90d1,46,58),(0x8c4e74b2dd750729abb9ab32,55,55),(0x2110e431d386d51231f3402,55,57),(0x19d7b80116e428f0c0219b96,58,58)]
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
theorem conclusion : AffineWireTree.Solves t14256 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14256

namespace W113Vega13.C00.N14257
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14257
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14257.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2fdda7d10c4066a50f30,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x34682dc1d015932054f2,0x1001102111000,[.raw 2 0x1f5f57f 27 0x233a1e371933193241301e2f012714240e18081750035517012d02]⟩,⟨2,0x50b91d7c3db2ab260bf4,0x1001010111002,[.raw 2 0x1f7757f 8 0x131020304013602]⟩,⟨2,0x2c3305815253810550a,0x110101000112,[.raw 2 0x35ddfd7 8 0x136020131020304]⟩,⟨2,0x3ee2462870dc55c0c47e,0x1001010120001,[.raw 2 0x1f777fd 33 0x131025f3950350f34029d3301af3201af2d09274e21261a1a18060e140d039019]⟩,⟨2,0x398f66bc26946039fd38,0x110101001112,[.raw 2 0x35ddf57 8 0x136020304013102]⟩,⟨2,0x4599f869cb7caa4c61d0,0x1001102110000,[.raw 2 0x1f5f5ff 38 0x2f73a02c5376433643205ee3001e12f0229032704d8240a1d01b418141405bc19012d020304]⟩,⟨2,0x128f143d4311c1c7a1c4,0x1001010121001,[.raw 2 0x1f7777d 40 0x1310203046e3a01c3395a3502a734038633029d32193001c82d02932c032704182c101c0d03d61b]⟩,⟨2,0x7768557d02f9d52f4132,0x120101010001,[.raw 2 0x37dddfd 35 0x1360133013106143a0f35143423330a320a30052b02271423101a04180e160a10551b]⟩,⟨2,0x2dad9ff6b7e625c17e2c,0x20101010001,[.raw 2 0x3fdddfd 32 0x13701330131060f3819350f3428330f3003271a1a14161010040d01960b7317]⟩,⟨2,0xd141ba8a808ee5c6fce,0x120101011000,[.raw 2 0x37ddd7f 37 0x1330204a63504a63402f73202f73102f72d332a1d294621018c1a0594164615460f16ed19]⟩,⟨2,0x2a95dcdaf5a5270f50f4,0x110101021000,[.raw 2 0x35ddf7f 28 0x133020a390535783405320f31052d732c04295a1a0419041001f517]⟩,⟨2,0xed1cb58a3867c6bb6e4,0x110101201110,[.raw 2 0x35ddf57 31 0x1439193723361433143203275a233222062108200a1e02124603731b013102]⟩,⟨2,0x983a0f0d2c73dd8408e,0x2101001110000,[.raw 2 0x377d5ff 10 0x1300201340224020306]⟩,⟨2,0x3bb64cdf1996f1641800,0x21011000011,[.raw 2 0x3f75ff5 10 0x13a02012e0222020206]⟩,⟨2,0x1b6790d1b6df8871e90e,0x11012000011,[.raw 2 0x3d77ff5 10 0x13a02012c020c020306]⟩,⟨2,0x5217501408dc340cfaca,0x10110201111,[.raw 2 0x3dd7f55 25 0x53a053505320531052f0a240a22061f021e02160f15013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14257.length) := [(0x2cecdac3bd6e2706062a,13,55),(0xe4ea1fc093736d30f70,14,14),(0x1187eb79c3ce244ffd90e,14,45),(0x3eb8f2b808d5555cd5fc,14,48),(0xf0969ce36e15e579980,16,16),(0x255b8e070a92da71edb0,16,18),(0x45076c05bccdbf780714,16,22),(0xaba7b2ba659bf19f268,16,31),(0x1fad38bce0eba649a340,16,32),(0x6321ad553e23bec7f216,16,47),(0x19b4e3c816571ed51e74,16,50),(0x9b55b3bffdb0e7f8fdf4,17,48),(0x4afe46256094f3805f2c,18,24),(0xcedf69237bb470b02cb0,18,48),(0x232b509e62eeb19514188,18,51),(0x1390315870a696090fcec,18,52),(0xec458850100cc592634,18,53),(0x7ba396b8cfa6ca55079e,19,48),(0x74bc9b1310a5d748aa7c,19,50),(0x178f4f4f2fedef44716ec,23,34),(0x73a14c8149b96e852920,23,51),(0x1c346033c6b8c776395c,23,58),(0xf6d606cb2433cb599b34,24,35),(0xc09deaabd39b6d1444a,24,39),(0x6b69d0b02bf536401746,24,44),(0x81dd8e3dd0d14bae9b4c,24,48),(0x1ccb7d01e8b25bec1b90,24,54),(0xb24263d82078480215a4,24,55),(0x13e4d6ebabf43cd6b7854,25,47),(0xc263817a13620182b7aa,25,48),(0x2f4a75856599d3a04cbc,25,49),(0x4f4ff23b34730fac0908,25,58),(0x51088b0a13106a3c0ee8,26,34),(0x10de6feb3decaae1cc528,26,47),(0x56528c6113611f36bb48,26,48),(0x7ad8f5d248861f730c8,26,57),(0x6b47dc7943525ac5d6e2,29,45),(0x1d7ac4a78ea53a4b66e0,29,50),(0x8f35e5af11c686fec776,29,55),(0x29b5daf4d349cf14981c,29,57),(0x6570169b2c3c4b16c746,31,52),(0x1231edc7c73abe573b040,32,36),(0xa3cf00b4b77931b2e8b6,32,50),(0xcff60604192147d330f4,32,51),(0x23c494f6170a090fa698,32,52),(0x7e0eb8f097fde5be27e,33,50),(0xfa42ff80f5d97ca274b6,33,51),(0x97e91594a16ee6abf096,33,52),(0x25529146809c159f3ea0,33,57),(0x15f1ade581e2635b635a,34,38),(0x2b205ebb3ee5ecbf52e2,34,39),(0x15bfed66f53c3a50459a,34,40),(0x3778f4f440f157c4304,34,41),(0x1fecd10c2376488dc37,38,48),(0x13082880e686895d6ad,39,39),(0x967a2cd90baefcd3e0a,39,47),(0x841e4e1f104a92b6300,39,48),(0x4de167fca4e1f645761,39,53),(0x134537ff6b09494772da,39,55),(0x1346075859219f9c8ece,40,51),(0x12048f97096155a88fcc,42,48),(0x11ba8297d23991262843,42,51),(0x1e201739fd971ab2c57b,42,58),(0x2315acf09f8be77b49bdd,44,57),(0x1852aff8ea7ed14590581,45,52),(0x3c3b3585f096501ef3f7a,45,57),(0xfcc79bd6b2a8adcdee80,46,50),(0x1672e701a9668ee156634,46,55),(0x29f4cf9a40acb177de06e,50,54),(0x45a904a2fbae187dee40,50,55),(0x16b09ac857d88a66a35f7,53,54),(0xc6470370af266d97d546,53,55),(0x9d444d1b2d9f84d9940a,53,57),(0x271b82a331783e2cab91,57,57),(0x6c6c8ed173a889dfb74d,58,58)]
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
theorem conclusion : AffineWireTree.Solves t14257 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14257

namespace W113Vega13.C00.N14258
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14258
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14258.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xaa3caf2f06cf33ce5b3a,0x1001010111002,[.raw 2 0x1f7757f 8 0x131020304013602]⟩,⟨2,0x1b51d4753e2f6b9f3068,0x110101000112,[.raw 2 0x35ddfd7 8 0x136020131020304]⟩,⟨2,0x60b4b35fc1ac1276eb52,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x7938fd519f0a2da9e248,0x110101001112,[.raw 2 0x35ddf57 8 0x136020304013102]⟩,⟨2,0x99dc3804340855cc70f0,0x1001010120001,[.raw 2 0x1f777fd 25 0x131020a38053514331432052d021f021b021a0211020e1415]⟩,⟨2,0x54c3f66d2b908151540c,0x1000102111100,[.raw 2 0x1fdf55f 23 0x5390f3705330a320a311430061f041814030f13013802]⟩,⟨2,0x16bf3f0faa9a81473f6e,0x1000120111100,[.raw 2 0x1fdf55f 23 0x53905330a320a310530052d0a24041f06181413013802]⟩,⟨2,0xcd8182f944e697d7f310,0x120101010001,[.raw 2 0x37dddfd 34 0x13601330131062839373819350f34283328320f3003271a1a14161014040d019b19]⟩,⟨2,0x4bfb04b7955645b578da,0x10112001111,[.raw 2 0x3dd7f55 17 0x5370533041f0219021802160a0d013002]⟩,⟨2,0x185e8bd740f1df6f7f28,0x10101000112,[.raw 2 0x3dddfd7 10 0x137020131020b020306]⟩,⟨2,0xa25eeddee41bedc6d80c,0x101101210001,[.raw 2 0x375ddfd 14 0x138012f012c0601390138013206]⟩,⟨2,0x502ec9a6e3ac9c4a70d0,0x110101201110,[.raw 2 0x35ddf57 31 0x1937233614331432142c03275a23322206210a1e081d02126e03731b013102]⟩,⟨2,0x5dc02a8096e09e7338a6,0x121101010001,[.raw 2 0x375ddfd 25 0x536053505340f330a31021d041b0412141101390138013206]⟩,⟨2,0x2a3e3a8df8d0c2919f84,0x1020100111100,[.raw 2 0x1fdf55f 35 0x6e3901873701873501a03201872f01872e012801260a210a160a15400f03ae19013802]⟩,⟨2,0x502d1723c4dbb28aa792,0x111021000011,[.raw 2 0x357dff5 23 0x13802053905330a320a310530052d0a24041f06181413]⟩,⟨2,0x269a69fe76ca711d9b50,0x10110201111,[.raw 2 0x3dd7f55 19 0x53705331422041f0219021802160a0f013002]⟩,⟨2,0x343fd40c98aa9e0359a2,0x2010110001111,[.raw 2 0x3dd7f55 10 0x1340224020306013002]⟩,⟨2,0x2494a999e083b93e84bc,0x2010110000111,[.raw 2 0x3dd7fd5 10 0x1340224040130020304]⟩,⟨2,0x8f3cf39c7a0dbd5c98a,0x1021010101110,[.raw 2 0x1f77757 34 0x2839373819350f34283328320f3003271a1a14161014040d019b1901360133013106]⟩,⟨2,0x19f39381a5a58a331be6,0x1021010100111,[.raw 2 0x1f777d5 37 0x4a63504a63402f73202f73102f72d332a1d294621018c1a0594164615460f16ed19013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14258.length) := [(0x175cf3c89161567fded20,3,16),(0x87e3b8fd382fe5631a90,11,14),(0x15e8ec8d9ce15db6bbe8,11,18),(0x1bdd360d0303568bad560,11,31),(0x4cbe0800a5b3e73c45174,11,33),(0x2e6e643881b190cea1768,14,54),(0x20056bce78d4c9b3124d8,16,50),(0x16f9d0bae429fc31d2ae6,16,57),(0x2dc899e1deca2754bfcc,18,24),(0x62e4cde62209783c577c,18,49),(0x395dff6bf41f448b7e7e4,18,51),(0x4bc0891111309939365aa,19,48),(0x1cee29cae818202f8d5a,22,50),(0xa33ad34adaa80ef4a492,22,56),(0x33606bd909c5ada5fecb8,24,34),(0x26623f8b769a8915ffa6,24,39),(0x13241735f6de901199b38,24,44),(0x1aa85e97752ac7e3f54ac,24,47),(0x19f13c597f83eb8ec08b4,24,51),(0x2ecc87370bd4ec51758a0,24,55),(0xc083076b9944da8a420,25,34),(0x156b572b3e0c7dfee6e28,25,47),(0xa00bb6c44188997cd6e,25,49),(0x211b6e6757779ccec48a,25,52),(0x2407719cc852f3518734a,25,56),(0x29ed49982685a7a63672,25,57),(0x3604aef1a96cf6f0f7980,26,47),(0x2ff93122675fc0f671d22,26,48),(0x10a1e58d62d0dd855fdf0,26,52),(0x891f09f6625c2fa14,26,55),(0x5e2f24d386c4bc78bd5a,27,48),(0x1c240f0d37b8e021b4f16,28,51),(0x23a0ba7df40e07379920,29,29),(0x11d8c56ec8a0f778b4738,29,44),(0xa679a5e2cb3c787d5676,29,45),(0xb9a567ad62efe8ec4eec,29,51),(0x54f225aa50353417194,29,54),(0x390a3e3d98e7561751016,29,55),(0x8fd1f7a2f9abcfd2ce10,30,34),(0xa9f809dd4a2f896fa2ca,31,48),(0x13608156fc55cd8b224ec,32,36),(0x1c74d9b00137e7597b3c4,32,50),(0xe98a7ff75b34b856b6a,32,51),(0x168f15bf4aee96114e402,33,50),(0x23b336672b63323ed22c6,33,51),(0x1ddb69af282e8542b81a2,33,52),(0x344d328cd263fa8a59b4,33,54),(0x1d7c5f537201cbe2bed4,34,39),(0xdf6cf71d27563c8bb42,34,41),(0x185a16440402049b49d78,35,52),(0x20d60a18fb4cdb52e27,39,39),(0x532470644ba89c674e4,39,50),(0x1c9629282098262d7e3f,39,53),(0x3d1ee983d18a5239f158,39,55),(0x1f338270dc9869aa47ee,39,57),(0x146159c9978f8f89a8e5,40,51),(0x6193e18cfdafc63165,41,48),(0x3ab6ddc33f9a2c543a6c,42,51),(0x1860a9773d4d54e80b89,42,56),(0xf0a3c9467f96112cd28,43,43),(0x236429175230a773719b6,43,57),(0x1777af56d04969d363e8e,45,47),(0x113b1a5facd39ed8ff47a,45,52),(0x17ebefde1bf5778df35ab,46,50),(0x4520dfdb352e388d85d0,47,48),(0x158415420727891749835,47,53),(0x4def1ce61d05309d3ac07,47,57),(0x7bf1125b5831e7a32b35,48,52),(0x5b44c0f97c51e18f4071,50,50),(0x89144a5a5418661891dc,50,53),(0x4839173218c0207574787,50,55),(0x6bb89ee5f47f4e2358e1,53,55)]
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
theorem conclusion : AffineWireTree.Solves t14258 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14258

namespace W113Vega13.C00.N14259
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14259
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14259.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x17f0224112f212ace3218,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x201fed88ecbb7762610a2,0x1001020111000,[.raw 2 0x1f7f57f 21 0x136023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0xadf08b8e9080181e8e94,0x1001010120001,[.raw 2 0x1f777fd 25 0x13102053514330a32052d021f021b021a0211020e14011415]⟩,⟨2,0x150f3716dfb4c0b227f96,0x120101011001,[.raw 2 0x37ddd7d 33 0x133012f012d060a360f351434053205300a2d052b01271424142202190a012319]⟩,⟨2,0x13cee0422fbf7d1bbe,0x110101021110,[.raw 2 0x35ddf57 25 0x53514330a32052d021f021b021a0211020e14011415013102]⟩,⟨2,0x346a8d2857c63b24b0e6,0x110101021000,[.raw 2 0x35ddf7f 21 0x1330223340531232c0129021d1a1a021902104611]⟩,⟨2,0x11975d8cb21fe7f0cf84,0x1021010100111,[.raw 2 0x1f777d5 37 0x4a63504a63402f73202f73102f72d332a1d294621018c1a0594164615460f16ed19013302]⟩,⟨2,0x4b337aae6ba2f3507c98,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c2d012a012946240a210a1f0e1b0a187811013602]⟩,⟨2,0x7961015bfb98b9532bb0,0x10110021111,[.raw 2 0x3dd7f55 21 0x5360535053405331424041f021d041a0a11013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14259.length) := [(0x5822a3bbaf6f2106f08,0,51),(0xcbec893c0ff69038deb3c,3,16),(0xd817960dbc588e3f7bdba,3,46),(0x1464576ff8b042acf77178,3,49),(0x15707552d1e3fa41c77380,3,50),(0x915a930009c444efabb72,3,52),(0xdc02c83b4ec5fea7afe4,11,22),(0x2ced3ceb5c0a6955ddd08,13,35),(0x17822951bc5e1cc69cd8a,13,47),(0x147b9c2e6c222ef949afa,13,48),(0x32d2515ea16f88fb9615a,14,48),(0x164652fed8cc563bc6360,14,52),(0x5428181da187e80242b6,15,47),(0x2714bca9704ae66b12f8,15,51),(0x1b49018d0c7a656ba092a,16,47),(0x28f27ead2521838610da,16,54),(0x2da50aa329f18c71e4ae0,17,34),(0x1071259d023fff33edac2,17,48),(0x21f0263e4f120204a9e6,17,50),(0x359e0252b9b0a6b99e7d0,18,36),(0xa350f3f1f71de19bef6c,18,48),(0x30983f583ded4d8a7c20,22,29),(0xf8f60fb5f4bcce5d33bc,22,34),(0x4d10f653a48491c224f2,22,49),(0x1924df82e1e1c568a0938,22,52),(0x1b3be38ce36dfff1e218,23,54),(0x167835602b2234e9a87c,24,34),(0x13e68b1493b56992dd282,24,47),(0x6ccd06057b765fc0ad3c,24,53),(0xe0b054ebac2c07d76ca,25,39),(0x296a034bf2c8a563dd3be,25,47),(0x82abe920adcafd0cb3a0,25,48),(0x26464d77e8b08c72aeb4,26,29),(0x4e297952e095ccd625f0,26,34),(0x1f66a4a12990974f85662,26,48),(0x12a23885d96c59e0845ba,26,50),(0x52e10040e5db49b6c54,26,51),(0xbaa30c80d56b9d944ac,27,29),(0xf94a2a643a2e2da621b6,27,48),(0x8d7e6376d90bc8a7042a,28,48),(0x51a11f6b640c72243d34,29,35),(0x771bee441e09f5047b2,29,39),(0xb8041a70ff38d46f082,29,42),(0x12fa1395fb5f6af471be,29,44),(0xc99dcd7627f2823d5c82,29,53),(0xb928d04fbcca9e01d3e4,31,34),(0x4ca01acd02c849df8296,31,48),(0x1905569148be577a6fcfa,31,52),(0x1fd9ed7d7bce47c08aaa,32,51),(0x14256103fac5223b8e826,32,54),(0x24aa634062e72c0eda07e,33,48),(0x14ada1c32716ea6ccd724,33,50),(0x440f8b774ef5241922c36,33,51),(0x24d8289ca07a6af1362c,34,39),(0x21fdeb1fea5844078ed60,35,46),(0xd46269b6d9cf0748a596,35,51),(0x1a1fdaca1e80d357f6632,35,54),(0x178b97212aad945b40b82,36,39),(0x233d80b17f5de72edd4ca,36,53),(0x1a1d3d67f5dc46937738e,36,54),(0x35e59518e6689153d2e,39,39),(0x2a737da1515aad19cf5,39,42),(0x11b21b8a42e66bb9ec3d,39,44),(0x2fb4dc7b04678adbb23,39,48),(0x781c58ea80aaaa4bf1f6,39,53),(0x12016389bb37d2595423,40,54),(0x3edb4a762f96cdb414aa,41,47),(0x2dae55e357bc7747b99,42,43),(0x3e5ec688da2b8b168780,43,49),(0x2a033df3007c0d0dda58f,44,47),(0x1177b2390a3a4e19ad28a,44,53),(0xadbb42935f034d4dc6e26,45,52),(0x287fbb34e2383dfde3ba,46,51),(0x44916ea0ba8e2cc4e4321,47,50),(0x69a05e0382614efb073de,47,51),(0x9891ec59f0d5352ae8747,47,53),(0x1865cfd33d27d7e69ad82,47,54),(0x541eb1ec2f02d1e0d783,50,50),(0x17b24dee9eb4fe7914196,50,53),(0x2e9be00ab7df809a2f2fd,54,54)]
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
theorem conclusion : AffineWireTree.Solves t14259 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14259

namespace W113Vega13.C00.N14262
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14262
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14262.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x1efba9e,0x1001010121000,[.raw 2 0x1f7777f 23 0x1360205320531052d0a2402210220041d020e0a020f13]⟩,⟨2,0x2391f88,0x110101021000,[.raw 2 0x35ddf7f 21 0x1330205320a31052d052c021d041a0214020e0f11]⟩,⟨2,0x13dddf83,0x120101011000,[.raw 2 0x37ddd7f 10 0x13302012b0222020206]⟩,⟨2,0x1cd76b6a,0x1001120111000,[.raw 2 0x1f5f57f 32 0x6a036643501af2f04290428072705bc24461d461b019618281407e817012d02]⟩,⟨2,0x4dc9ed,0x100102111100,[.raw 2 0x37df55f 8 0x134020204012b02]⟩,⟨2,0x1f397a,0x100102111000,[.raw 2 0x37df57f 8 0x13402012b020204]⟩,⟨2,0x6190d5c,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013402]⟩,⟨2,0x369429,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12b0222020206013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14262.length) := [(0x56120,0,0),(0xac67b,0,1),(0xac2b5,0,2),(0xac2ba,0,3),(0xac4b4,0,4),(0xabf8f,0,5),(0xac444,0,6),(0xac0ec,0,7),(0xac04a,0,8),(0xac205,0,9),(0xac23b,0,10),(0xac333,0,11),(0xac375,0,12),(0x55f32,1,1),(0xac312,1,2),(0xac5c8,1,3),(0xac00d,1,4),(0xac464,1,5),(0xac11f,1,6),(0xac2b1,1,7),(0xac30b,1,8),(0xabebc,1,9),(0xac37e,1,10),(0xac2ca,1,11),(0xac0d6,1,12),(0x778b5906,1,48),(0x5618b,2,2),(0xac260,2,3),(0xac30f,2,4),(0xac2cf,2,5),(0xac23a,2,6),(0xac0c7,2,7),(0xac4a3,2,8),(0xac122,2,9),(0xac246,2,10),(0xac1fe,2,11),(0xac1ea,2,12),(0x1cac309,2,39),(0x1a2ace62,2,47),(0xc3f98da3,2,48),(0x7acdc2ef,2,53),(0x5620f,3,3),(0xac38a,3,4),(0xac04c,3,5),(0xac3ce,3,6),(0xac237,3,7),(0xabf64,3,8),(0xac14a,3,9),(0xac22a,3,10),(0xac2ba,3,11),(0xac3e2,3,12),(0x17b51367,3,16),(0x32c4c55ad,3,34),(0x1781a3f1f,3,36),(0x56061,4,4),(0xac36c,4,5),(0xac1fb,4,6),(0xac250,4,7),(0xac40f,4,8),(0xac09e,4,9),(0xac3b5,4,10),(0xac2fd,4,11),(0xac099,4,12),(0x56122,5,5),(0xac2c0,5,6),(0xac176,5,7),(0xac40a,5,8),(0xac452,5,9),(0xac1f2,5,10),(0xac230,5,11),(0xac385,5,12),(0x56104,6,6),(0xac33b,6,7),(0xac132,6,8),(0xac17c,6,9),(0xac2a5,6,10),(0xac281,6,11),(0xac246,6,12),(0x562b3,7,7),(0xabe06,7,8),(0xac5bb,7,9),(0xac1e9,7,10),(0xac2d3,7,11),(0xac431,7,12),(0x564d3,8,8),(0xac21e,8,9),(0xac213,8,10),(0xac194,8,11),(0xac21d,8,12),(0x56291,9,9),(0xac290,9,10),(0xac1f5,9,11),(0xac18c,9,12),(0x6abb18f1,9,34),(0xef96b31a,9,36),(0x780ccbca,9,48),(0x560e9,10,10),(0xac22e,10,11),(0xac2e6,10,12),(0x10377f4b,10,53),(0x5610d,11,11),(0xac244,11,12),(0xb8bdbc8,11,54),(0x560a3,12,12),(0x87efcb,14,39),(0x7e6334c,14,53),(0x130f41a8,14,54),(0xb447d6,16,22),(0x21627c6,16,50),(0x34d2ee,16,51),(0x54a7f6d,17,51),(0xf235357,17,54),(0xc42bd8b,19,51),(0x39e9b37,20,51),(0x4e6fc6ff,22,36),(0x103349e,22,39),(0xb9a204,22,53),(0x23fd1bb,24,34),(0xa730aa,24,43),(0x99d32f,24,47),(0x361327ef,24,50),(0x28d6d7ec,24,51),(0x29de025f,24,54),(0xbbed49,29,39),(0x328054c6,29,47),(0x6d3fee0,29,48),(0x14a508d0,29,50),(0x1468af88,29,51),(0x277b92ae,29,52),(0x176e1466,29,53),(0x171f2fec,29,54),(0xb73c9ec,32,47),(0x50e5cb,33,39),(0x84688b0,33,54),(0x41b969,34,39),(0x6876d16,34,43),(0x1f45b5a,34,47),(0x38511299,34,52),(0x557fe18,35,39),(0x3824f20b,35,48),(0x375a987d,36,50),(0x16a5c48a2,36,52),(0x2fcbfa7,39,45),(0x6655294,39,49),(0x2904d42,39,50),(0x2c2fd,39,51),(0x16a166f4,43,48),(0x3ace641,43,53),(0x18d6990a,44,47),(0x156e571b,44,48),(0x7a5cbef,44,54),(0x8b8ae7ef,45,47),(0x23a907bd,45,48),(0x4610cd2,45,53),(0x127630c5,46,50),(0x44630da,46,54),(0xc5fe995e,47,49),(0x73be650b,47,50),(0x27cb40e7,47,51),(0x206393c5,47,54),(0xddfbb01,48,48),(0x22c9cae2,48,54),(0x96b2dae,49,53),(0x4ba1bdbf,49,54),(0x2502eed8,50,51),(0x33601e4b,50,53),(0x434d2966,51,51),(0x1c5ffff4,51,52),(0x46c1163f,51,54),(0x6ea784eb,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x38b94,![2,20,21,5,12,-1,-1,-40,35,-30,1,0,0]),(0x6956d,![17,0,15,35,-1,-16,2,-14,-40,-13,8,23,36]),(16832,![24,-40,-2,16,-26,19,-11,17,3,-12,9,1,-16]),(0x2c52eb,![19,9,1,31,-2,-16,8,3,-40,-17,4,11,14])]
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
theorem conclusion : AffineWireTree.Solves t14262 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14262

namespace W113Vega13.C00.N14264
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14264
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14264.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x132f47b37b925fbe6a4,0x110101000112,[.raw 2 0x35ddfd7 8 0x136020131020304]⟩,⟨2,0x53f33565f8d116dc150,0x120101011000,[.raw 2 0x37ddd7f 10 0x13302012b0222020206]⟩,⟨2,0x412ecdac4467d3bbd0a,0x110101021000,[.raw 2 0x35ddf7f 21 0x1330205320a31052d052c021d041a0214020e0f11]⟩,⟨2,0x7004b54adbdf8ca3e0,0x110101001112,[.raw 2 0x35ddf57 8 0x136020304013102]⟩,⟨2,0x45544236d6983bcb40a,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x180c94b9f0be29789a6,0x1001010110002,[.raw 2 0x1f775ff 8 0x131020136020304]⟩,⟨2,0x31fda1e698535592d08,0x1001010111002,[.raw 2 0x1f7757f 8 0x131020304013602]⟩,⟨2,0x2cb253252f107ffefa4,0x120100111100,[.raw 2 0x37df55f 10 0x1330222020206012b02]⟩,⟨2,0x4ef0cafca82112e27ba,0x101201010001,[.raw 2 0x377ddfd 25 0x1370205330532052d052b14240a2302180216041402101415]⟩,⟨2,0x1e3ec2fab913e8d2422,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xe7072f6155d6f4501e,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12b0222020206013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14264.length) := [(0x1c93e4d6788c07cb54b8,3,16),(0x16a6bf77ce71abeb3f4,6,29),(0x814a1e36967ccaa68e4,11,26),(0x4d0c274d9473f9fc178,14,14),(0x34889de38c06eb39d0c,14,45),(0xdc0d43597feba6ccc2,14,53),(0x4bc148357c67a0185c4,14,55),(0x13a37d0cf4b8ff74610,15,50),(0x241ec47f781c7a517e4,15,52),(0x67792986b8889faabc4,15,53),(0x993b66aee2506eaa38,16,16),(0x2abecd9ee4bb406424,16,22),(0xa6fa7d48e46f1cf9060,16,45),(0x89ef06e35e1b1db4aa6,16,46),(0x31d2aecb9a64e6bdba0,16,51),(0x104822e1a28b65dc22c,17,29),(0x5ec756b575122945384,17,34),(0x24e5f7260387d8e5764,17,50),(0x2e1565956e461df2084,18,48),(0xde65c51b6812cdb6b4e,18,49),(0x3e7fe7e860f96270184,18,51),(0x15d5691ae74902202a0,20,24),(0xcddec9d6b9d1cba5a,20,39),(0x8918418f9a2531819f8,20,52),(0x742cbb7102bf1dd869c,21,55),(0x32d47c9251f4e0cdfb8,22,24),(0x168dc2bd663d778104b8,22,34),(0x4ddc1df38199040c530,22,51),(0xdf928daf8c119252fb4,23,34),(0x1e3fc550e01c0f39aec,23,48),(0x5ef1f946da1edf72ec,24,28),(0x1b1c0d67f2eb6fb391c,24,30),(0x49f0593034a4edd78a,24,42),(0x2a767988dc364f762fa,24,47),(0xa14f7bb0a8798f5cdcc,24,52),(0x54df4134991452178a,25,48),(0x3dbec7bb65202ae023e,25,55),(0x813e656b5f3ae095a00,26,47),(0xe2f156bfd6de7d38388,26,48),(0x3e1a86256bc3c783d2e,26,49),(0xea1f06dcb0c314c551a,26,53),(0x1c3433d93bbbea5d90,26,55),(0x340b4074af40470d7e8,27,55),(0x5e03cbf0435a6ecc4a,28,48),(0x24c43926eef01eebcee,28,51),(0xeeaac940bb952cc9d26,29,52),(0x399e2a4755b8a8ec540,29,54),(0x18371c1951f0a666c34,29,55),(0x80d497047f7c1705a9c,30,50),(0x3f8e06b22ab9c5bd62,30,51),(0x4dbf13bfe8180eef44,31,34),(0x5495271d99c5f014428,31,49),(0x4d4c17806bab4b60aca,32,48),(0x9435fda42b60fae2836,32,51),(0x57438095c40cc19179c,33,50),(0x240cec188c4e6b568ee,33,51),(0xfa183324289787413be,33,55),(0x149bf3fe7f3d022563c,34,39),(0xbd8fba2de16af00a600,34,52),(0x8fc4860f14c789ee94,36,39),(0x5a58205e3338875cca,38,50),(0x17ab9af1ac25c46ec22,39,43),(0x13ab2c2b94a2289dabf,39,44),(0x13c1e94addc5cb26552,39,49),(0x78a59ce68930127572,39,50),(0x2f9e30ed9fc90b5b3f,39,54),(0x10833d6ffcbb86b7140,40,51),(0x2168908f633991fac8,41,50),(0x434daee7568412f190,41,52),(0xb1ada8651d844d8ae1,42,43),(0x70d77d9e7cd4d6ad57,42,44),(0x267b04aae8e91e02e4,42,51),(0xdb9bfcff1eae8bad3c3,43,43),(0x8cd5c4d3e68e401d73a,44,44),(0xa71ac5869cc263fa39,45,46),(0x265396336b409f9ecd5,46,50),(0xf53f4dcda7429bcd0e3,46,53),(0x78c10fcdf334aeffaf3,48,52),(0x15d2592059c1c482d20a,49,52),(0x56bd27dba0bed714426,50,50),(0xd941c5ef0729ef983af,55,55)]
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
theorem conclusion : AffineWireTree.Solves t14264 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14264

namespace W113Vega13.C00.N14265
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14265
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14265.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x202afc0b56f16010b0,0x1001010110002,[.raw 2 0x1f775ff 8 0x131020136020304]⟩,⟨2,0x7aec1d5ef2548779a6,0x1001010111002,[.raw 2 0x1f7757f 8 0x131020304013602]⟩,⟨2,0x363fac78a42de199fa,0x110101000112,[.raw 2 0x35ddfd7 8 0x136020131020304]⟩,⟨2,0xbca07010b0ae62c758,0x120101010001,[.raw 2 0x37dddfd 12 0x13601330131060137020904]⟩,⟨2,0x41f9f1ba6c64b07550,0x101101210001,[.raw 2 0x375ddfd 12 0x13601340131020908013702]⟩,⟨2,0x74ac9a6cfb122d4be8,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x3700c7b9ce8af818a0,0x110101021000,[.raw 2 0x35ddf7f 21 0x1330205320a31052d052c021d041a0214020e0f11]⟩,⟨2,0x2c563002e243a0e9e,0x110101021010,[.raw 2 0x35ddf77 10 0x1330201040131020204]⟩,⟨2,0x22cf7eabec8a48cd20,0x110101001112,[.raw 2 0x35ddf57 8 0x136020304013102]⟩,⟨2,0x36eaae5744e76b29a0,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14265.length) := [(0xca701d8a8e54b0cbf4,3,16),(0x14dc3916810bab93468,11,33),(0x157051ed4e5310d2296,11,50),(0x1b0d661230542b3e9e,13,53),(0x6dd55cae89ced65340,14,14),(0x14ccf763948479bf45e,14,45),(0x8741f5b3e300f2a75a,14,53),(0xfa8f50b59d2cc4e212,14,54),(0x1c7aba89fd57afa1f6,15,51),(0x8bd2855fb58700a9c6,15,53),(0x134d8b275010e1dfde,16,55),(0x14664c9880613e6758c,17,34),(0x74c588ab3dd9b408a4,18,34),(0x11697f32ba955878e7c,18,48),(0x16ae7f0867df66bc7c4,18,51),(0x8d55328099e80fa56,19,48),(0x13431b1a502ac1fe04,20,39),(0x18f33c1a1d8d4ce2a0,20,52),(0xc8da4eb0ada8709ed4,22,34),(0x43c69d7cf6f38e77b8,22,49),(0x49571cf456f1b29720,23,53),(0x240b0cc2695dd8f8d4,24,24),(0x3159a8df1b7ca5954c,24,36),(0xbf70156f5715235be,24,39),(0xb0fa7a4b7755dad020,24,44),(0x5a8afde747b4856094,24,52),(0x390fbea7c58c8631ce0,24,54),(0x82553123f86962b1c6,25,47),(0x3dba915fca92c677a8,25,48),(0xebf849d7405f8ab6a,25,49),(0x6a9b4da58f143aaace,25,53),(0x1018302df71ae34a80,26,36),(0x265231ca04f96d2357a,26,47),(0x1987a10d3fc676d2624,26,48),(0x11ffbbf3ffb6becd24a,26,49),(0xa52a098d0d32f9f0e2,26,53),(0x1b6811b21a36055fb8,26,54),(0xbe6cb248361d9bcf7a,27,48),(0xd7f2cb3610b59631c8,28,49),(0x269b164ea021c3bfbc,29,36),(0xf1f98db8a00ff43094,29,43),(0x1a9f822a9a51abdf2e8,29,44),(0x7066bb0e8f6c773a2,29,49),(0x87c054631aaa708a72,29,52),(0x1dc096d2e1123e49452,29,54),(0xe893b1dba2ce076d6,30,47),(0xc4400cb419a2809f90,31,34),(0xc43aa8fa1e565faf2,31,50),(0x9c227542698f3b9b5a,32,51),(0xeee40bd202fe89bf7c,33,48),(0x468e428f54e604d422,33,51),(0x264f203cd4ad1de800,33,53),(0xd440a945c12dfb598,33,54),(0xc2e0730b61929d1a,36,39),(0x64ead425c7cfea50b,38,53),(0x812681e25a252e0c,39,39),(0x14a5903871c64b12c9,39,43),(0xecd4d6485c1beefe5,39,47),(0x59dda63633c0848de0,39,49),(0x27560420ae72c9acda,39,52),(0x1ab7f09a5053a55ca2,39,55),(0xf6994f278d0784d8c,40,49),(0x1098fe908587f9936f,40,51),(0x23eeba730998e6001,40,53),(0xb887c087afa014030,41,51),(0x1fb61efbd327fac3dd,42,48),(0x12de1a93d1f7e82552,42,51),(0x4fa9cea8dfd4563680,43,49),(0xa883340a5569c89aeb,44,48),(0x70e7c40f71f856379f,44,50),(0xaf8133eb51ea5fb2e8,45,47),(0xe0127ad0cf2abc8382,45,53),(0x1074c7197e600af3c89,45,54),(0x340bcbd170a31fca2,46,53),(0x38d56eeb580095c9b34,47,51),(0x1fab8e81b9c07847a0e,47,55),(0x18dcfc81864aa9a14ee,48,49),(0x35a81656f4fe38ca29e,49,49),(0x12dba740cd86218ad4a,50,51),(0x12547b4b9f800b7fb27,50,54)]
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
theorem conclusion : AffineWireTree.Solves t14265 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14265

namespace W113Vega13.C00.N14268
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14268
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14268.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x6f2a0c26174e003b368,0x110101001112,[.raw 2 0x35ddf57 8 0x137020304013102]⟩,⟨2,0x945d4b15536d1541ac8,0x120101010001,[.raw 2 0x37dddfd 14 0x137013301310601350203020106]⟩,⟨2,0xf0ef230fa2e507b750,0x110101021000,[.raw 2 0x35ddf7f 32 0x13302233546324b31232d232c012a101d0e1b361a02190210040e0a0d01af1b]⟩,⟨2,0x47decc81dced0a79448,0x1001010110002,[.raw 2 0x1f775ff 8 0x131020137020304]⟩,⟨2,0x28ccce516affe8b9b28,0x1001010111002,[.raw 2 0x1f7757f 8 0x131020304013702]⟩,⟨2,0x9bba7439724c1de8f0,0x1001010120001,[.raw 2 0x1f777fd 12 0x1310201330132012d020908]⟩,⟨2,0x567b29c6a4827435f40,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x1019722d71cd3f2f340,0x110101021010,[.raw 2 0x35ddf77 10 0x1330201040131020204]⟩,⟨2,0xb37ba07b693d163c98,0x1001010120011,[.raw 2 0x1f777f5 10 0x1310201040133020204]⟩,⟨2,0x114a76e8463fce3a5e8,0x120100111100,[.raw 2 0x37df55f 10 0x1330222020206012b02]⟩,⟨2,0x22ecec52c6831530270,0x1021010101110,[.raw 2 0x1f77757 14 0x135020302010601370133013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14268.length) := [(0x6db05a0e432d9949f30,1,14),(0x1d0ab346e2266de0f910,3,16),(0x6f7bc9cfeb1bd592610,9,16),(0x6654da19e9827dd0f00,11,14),(0x147cea4fe4a83fe82410,11,26),(0x3229e6e4107a84bffa0,14,14),(0x85c1c7a0cc3bfc098d0,14,45),(0x6765125341280f8f2f0,14,55),(0x3d5a7d81a9ec5573820,15,48),(0x30bd9a115d6ee770a10,16,43),(0x8a2134a2158cf83ee0,16,48),(0xa252f65bccf893ed30,17,50),(0x105d96bc00bc585e2b0,18,34),(0x1610ead5835ecf648780,18,51),(0x6257c33b29269cf49f8,19,48),(0x25c099380a4038eef90,21,29),(0x901a0ac238cc1dceec0,22,34),(0x371cc7a99c349953de8,22,47),(0x5d76c15ed23de2bc318,22,48),(0x690079759c0d5abd518,22,54),(0xae6604937befe3dfb50,23,34),(0x777bc3b132617d8d170,24,34),(0x764a38478c9700b8380,24,36),(0x8ae5832fff6221e9f6,24,39),(0x146f6d874dbb484a7080,24,52),(0x12d296ff87793f3471f8,24,55),(0x338dfcfa4672f5cc210,25,43),(0x15eaa6fcf84d1153818,25,47),(0x22c7b6b181780aa2bb0,25,49),(0x4c92be4a44f0f888ef8,25,52),(0x26100f2d29f73fce720,26,34),(0x25d99563e96dce57ec98,26,47),(0x191e0e596a1633e10800,26,48),(0x17af064ccb24e9d20738,26,55),(0x61c7f759c26c532880,27,29),(0x23349181b21ab7fbd6,27,39),(0x2d8f33cb5fe4e853c08,27,50),(0x2a2ae4c9aac4774a008,27,54),(0x6a3d2e492043678040,28,48),(0x3346b2bc63ef58903f0,29,29),(0x515bdd28ddd6d1d8c0,29,30),(0xd0d3b90c0d2cea5f6,29,39),(0x3444e4b6e420bb2e638,29,43),(0x1282a980efa783d9f128,29,44),(0x31c2d58ed2da5677108,29,45),(0x7cd588ceefb58b5f250,29,51),(0x9f0234e39358f06d38,29,53),(0x8f4dd6d7ce9ea0baec0,29,55),(0x11f50fafc767040c000,31,54),(0x57b62258d5d25fe5ae8,32,52),(0x2b5a8bf664be53dd0d0,32,54),(0x471ed8ae8b61b740470,33,48),(0x5fe5edb0b06113ccdb8,33,50),(0x155bf5dbb72e8c947cd0,33,54),(0x117c35355399951eaa8,34,39),(0x135c3c7f1a2a298eee8,34,48),(0x25e20d894f231ada52c,36,39),(0x144ade2cd7e5dbaf0c,38,52),(0x84b2e0d8ff248f8080,38,54),(0x15dd4b54b2b96fd0eb,39,39),(0x1f2c14210e3b5f479b3,39,47),(0x10d2f281883aec694b8,39,49),(0x1df95e4a3b98a815c48,39,53),(0x53892abd5a175cea64,40,49),(0x1201a1e135757707338,41,48),(0xbd30d72d6891a41310,41,52),(0x17b0672928e408b104,42,43),(0xdc8413e17c8cbdcbf8,42,48),(0xd2f68e721461b8f2e24,43,43),(0x8253eee9495cf3eb9e0,44,50),(0x9d525d15cf2b1aaf3d0,45,48),(0x1a33e9b2227f402deb34,46,52),(0x3e241eb45ce50b06994c,47,51),(0x219e31d06b3cf8dd7194,47,53),(0x1a08b17b45de2d915794,49,49),(0xa661736115123fe3830,49,52),(0x11a21e64c51a722cceb8,50,55),(0x6ce9fa069d07e820c8,51,52),(0xcb98b8996f5b58524c,51,54),(0x3594b0e0c0c08d222814,51,55),(0xdf291318eda78a7ff54,52,53)]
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
theorem conclusion : AffineWireTree.Solves t14268 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14268

namespace W113Vega13.C00.N14269
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14269
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14269.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x13caadc8d118760822,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x10c022dc99d14f93c,0x1001120111000,[.raw 2 0x1f5f57f 26 0x1fa374b2f0229032701c824141f1e1d0a1b321802ac13012d02]⟩,⟨2,0x2f65c1cd7f9008a81e,0x1001020111000,[.raw 2 0x1f7f57f 21 0x137023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x35889cdfb39f30d4a,0x1001010121000,[.raw 2 0x1f7777f 32 0x137025a355a325a315a2d5a2c032a018224018a213e1d0a18100e140d038119]⟩,⟨2,0x3ac222f973c9227ec,0x1001010120001,[.raw 2 0x1f777fd 12 0x1310201330132012d020908]⟩,⟨2,0x1b62c1ef85a775a48,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x6063d8546ab8e9638,0x110101021000,[.raw 2 0x35ddf7f 32 0x13302233546324b31232d232c012a101d0e1b361a02190210040e0a0d01af1b]⟩,⟨2,0x6d1ba8abbe165479e,0x100101211000,[.raw 2 0x37ddd7f 31 0x1340202933501af3201af3101af2d0b2a04292821461d281a01b41605d515]⟩,⟨2,0x1a43e5f3cd5dd9323a,0x120101011001,[.raw 2 0x37ddd7d 12 0x133012f012d060135020104]⟩,⟨2,0x6dc8b86fc995aa7ba,0x110101021110,[.raw 2 0x35ddf57 12 0x1330132012d020908013102]⟩,⟨2,0x185a1f0b7928d6240,0x1021010100111,[.raw 2 0x1f777d5 31 0x2933501af3201af3101af2d0b2a04292821461d281a01b41605d515013302]⟩,⟨2,0xf5d87ac8ea72e058,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c2d012a012946240a210a1f0e1b0a187811013702]⟩,⟨2,0x839adc50a89c61d4,0x120100111100,[.raw 2 0x37df55f 10 0x1330222020206012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14269.length) := [(0x125b96ee21a3ac5384,1,43),(0x37644e0fef25a8b278,3,13),(0xaf72a8b35eebcb7c94,3,16),(0x2829de634619f7bd714,3,34),(0x100ea4af0512f9c9058,3,46),(0x10764a1e09f432a7c3c,3,49),(0x26db71e583934907a26,3,50),(0xeddf90f2ae4950f8b8,3,54),(0x35f51deda38744cf30,9,36),(0x389e4d2cf6fedd35c4,13,48),(0x1bf32f2e6a50cc7e7e,14,45),(0xb0e6292dc06458760,14,48),(0x22ee37cb48f6f69bba,15,47),(0x2505c1ec3538a236e,16,43),(0x589b717cc7c27bedc,16,55),(0xc5c7481b31c15cf8,17,29),(0x4820bd8628df1c7730,17,34),(0x1b8f9b6e78b1981df2,17,50),(0x121e5954b52c58029a,18,49),(0xc98f8edc278de9e7c,22,29),(0x2167d994fe8724a66c,22,34),(0x228db4985ba2cece76,22,50),(0x40ac5e5afcdd3889c,24,24),(0x1f0775cc12789ef2c,24,29),(0x126426b5222c6f356,24,48),(0x1c1b8c3764e35d4010,24,52),(0xecf1a5e7bb040e2c,25,29),(0x28ea7ee6796b3ccfdc,25,47),(0x13938a761ce92bfedc,25,48),(0x5671247e8b653e58e,25,52),(0x5e2c023ce68de1b30,25,55),(0x76af0183e306f836c,26,29),(0x2590a78b2fac2da90a,26,48),(0x2583df71cad1abe82,26,50),(0x11178787c96a9c5ec6,26,54),(0x137b2ccb19ddc8b126,27,48),(0x5543bf63a6669d30c,29,29),(0x3b0fd2c4ef910c38a,29,39),(0x13b17d4f69c6d2938c,29,44),(0x5383ea8078068cdd84,29,47),(0x141f839e762ed78008,29,50),(0x1754ef8f60513c6a26,29,52),(0x62161a1b8ca2bf0c2,32,47),(0x49ab52195f72e557ae,33,48),(0x26760c37ef4c1577a2,33,51),(0x5a33e0f2e878fd7ce,33,54),(0x10850941619fe13b02,34,43),(0x431a0eb8cd7161865a,34,51),(0xf718ecdbaedf0caa0,35,54),(0x119eabdbfa3c2c680c,36,39),(0x59f3aff3e7f37270aa,36,52),(0x49a0efa2c8d495acd,38,48),(0x54c2256006d9e420,39,42),(0x32232abdf285531f5,39,44),(0x2ca7e97dfece6e3d0,39,49),(0x200dcf051a9692b13,39,52),(0x8ef7f9ad4cf508b5e,39,53),(0x505ddd78031037f3,41,52),(0x417f01a1a6237a2b,41,55),(0xe0b6aed9920c9f614,43,43),(0x70e10c2eab06a3fbb3,44,47),(0x297018798d94124d08,44,48),(0xa2bf448b835539c703,45,47),(0x99da800121440ab44,45,48),(0x1a4160fc71ad461581,45,54),(0x62054a156e210748f,46,55),(0xc96df202505ae43203,47,49),(0x79ac3e2e85011d5574,47,50),(0x91cf14031ce1d21a7e,47,51),(0x8b2aa4dcbe9d445e79,47,53),(0x284e4fdae5f58f850a,47,55),(0x1e7d99c4a356d68cd5,50,50),(0x71e9555f17449d4d4,50,51),(0x3ca65719101c4d352b,50,52),(0x9cacd0421f142c35,50,55),(0x58cd347cf157adae65,51,51),(0x1dc2185f05cc95bc1b,52,52),(0x5c199799f80e4b255a,52,55),(0x3cf4b983a75d175e80,55,55)]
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
theorem conclusion : AffineWireTree.Solves t14269 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14269

namespace W113Vega13.C00.N14271
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14271
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14271.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x187253f9e1732d04,0x1001100111200,[.raw 2 0x1f5f57f 8 0x137020904012d02]⟩,⟨2,0x302888c99e623868,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1370134012b020908012d02]⟩,⟨2,0x22f37f674d32d91a,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13702012d020904]⟩,⟨2,0x2a71c371dcf25658,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13702012b020b04]⟩,⟨2,0x279c9f7eea97e3e4,0x1001010120001,[.raw 2 0x1f777fd 12 0x1310201330132012d020908]⟩,⟨2,0x2f8bbe5d1df33138,0x120101011001,[.raw 2 0x37ddd7d 12 0x133012f012d060135020104]⟩,⟨2,0x46968d160e28580,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d0201370134012b020908]⟩,⟨2,0x684e1a351848be4,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013702]⟩,⟨2,0x621e99544f5b674,0x120101011000,[.raw 2 0x37ddd7f 31 0x1330202933501af3201af3101af2d0b2a04292821461d281a01b41605d515]⟩,⟨2,0x5e71c578cd2341e,0x110101021110,[.raw 2 0x35ddf57 12 0x1330132012d020908013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14271.length) := [(0xf1f4a7ace0127ae8,1,18),(0x3f488ff76ecd62c,1,39),(0x5d42df20498a1f04,3,13),(0x15ab921b10359e918,3,16),(0xb80fdb1bf6441fe6,3,50),(0x95ace0c38562b3a,13,43),(0x231f56683d33b740,13,51),(0x66515142a0089daa,14,48),(0x7df5a5899940f6c,16,16),(0x105facc4d51f3c2c,16,22),(0x3194ae9a1334e978,16,26),(0xa953978c077e464,16,50),(0x8bde6a186e7df478,16,51),(0x32f064abb3ae536c,18,34),(0x5f322cff72fb62e4,18,48),(0x10c8918eba0079e6,18,50),(0x25146a07d0d29b7a,18,51),(0x732b77d72a0ee5e4,19,34),(0xe1909bc0cc59f24,19,51),(0x1e719e01aab3bfda,19,54),(0x205506c08d9b210,20,24),(0x1adf6eb352ee90e0,22,29),(0x7e06923e707fe11a,22,48),(0x9f74711bda4132c,22,51),(0xe8a058d1912502c,22,55),(0x275cc3baffe44d1c,23,34),(0x9bede5c33181c0e,23,49),(0x8666103d6ba83ec,24,31),(0x95d0f49d9b19a570,24,34),(0x4956f0c97ccb53a0,24,36),(0x2b0fe0fb3afe4d76,24,47),(0x208e9d9f32be0c8a,24,49),(0xfa461c7b979c6704,24,52),(0x1f2fc4e11a36473c,24,54),(0x24705db53375f744,25,49),(0x449a0532157f8c96,25,51),(0xbad2053af5cc660,25,52),(0x70695b2278ca38fa,26,43),(0x149d59700c946abe6,26,47),(0x5878f8f619157b72,26,48),(0x13ec1f6c046fa826,26,50),(0xc92199989fd632c,27,27),(0x4782a980ecb5e484,27,36),(0x46fbcfab6f8d794,29,30),(0xae21b5988f36204,29,31),(0x18010d4e6df6943c,29,32),(0x611c9c2a10db4dbe,29,52),(0x57fe3df1fa4a0d50,29,54),(0x1bffd677ba21fa88,29,55),(0x8215b2bc3a302320,30,36),(0x1b342d6e0da3690a,31,49),(0x35044a35a4f29970,31,53),(0x48e358c669c98b3c,32,36),(0x1925a6513a24e256,32,52),(0x686c72735805b6e,33,55),(0x659a25081c9f6c2,34,39),(0x43ba406c1e37d12,34,41),(0x1f4185db3ffd85a,34,42),(0x5c0c984438402220,34,46),(0xd2bf6e2f181fcad2,36,54),(0x5e82887d23d8c75,39,45),(0x709cb2ea5313cce,39,50),(0x1c0aef07f913a779,39,53),(0xf058ea48b6dfc4a,39,54),(0x53994858adee62,41,51),(0x737374407ed399a,41,52),(0xa8b7e476c68eb35e,43,49),(0x1b7694c1c1089a13,44,47),(0xc84ff8c86215d6aa,45,47),(0xebcf25d8d500c7f8,46,48),(0xf310d19b9c92e6a0,46,51),(0x65080e7e858df552,46,54),(0x984854d842ece8b6,47,50),(0x36fde6653cdadb5a0,47,51),(0x1d619bf1dfc3f7aad,47,53),(0x1045c5667650d70d,48,48),(0x967db3f6bf56b6d3,49,49),(0x5e8f085f3bcd40f7,50,50),(0x9bc27fbb32fdc8f4,50,51),(0xbd9917ddb41a04e,50,52),(0x3ccd37b7037a647a,52,52),(0x157d117767302a19,54,55)]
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
theorem conclusion : AffineWireTree.Solves t14271 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14271

namespace W113Vega13.C00.N14274
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14274
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14274.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xae7dddd71d31e3e0e,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x1db07f706bfda8038,0x1001120111000,[.raw 2 0x1f5f57f 28 0x2ac396438192f0428012702ac240a1d0a1b32182814039015012d02]⟩,⟨2,0x2bf55c5169b12dfc6,0x100102111100,[.raw 2 0x37df55f 8 0x134020204012b02]⟩,⟨2,0x93be6888b370c75ae,0x120101011001,[.raw 2 0x37ddd7d 12 0x13302000401370135013206]⟩,⟨2,0x855edd1be42c97904,0x1001010121000,[.raw 2 0x1f7777f 32 0x139025a355a325a315a2d5a2c032a018224018a213e1d0a18100e140d038119]⟩,⟨2,0x3b2760df99e80c4a8,0x1001010120001,[.raw 2 0x1f777fd 12 0x1310201330132012d020908]⟩,⟨2,0x13f9563b048c44668e,0x1001020111000,[.raw 2 0x1f7f57f 21 0x139023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x6bb08e28beef366c6,0x100102111000,[.raw 2 0x37df57f 8 0x13402012b020204]⟩,⟨2,0x4cf8d26cfea52371a,0x120101011000,[.raw 2 0x37ddd7f 31 0x1330202933501af3201af3101af2d0b2a04292821461d281a01b41605d515]⟩,⟨2,0x1721e5453d5caaef4,0x110101021000,[.raw 2 0x35ddf7f 32 0x13302233546324b31232d232c012a101d0e1b361a02190210040e0a0d01af1b]⟩,⟨2,0x1e3db515ae9a5359e,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1390224020206013702]⟩,⟨2,0x1b4f7c4aca8271bd4,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c2d012a012946240a210a1f0e1b0a187811013902]⟩,⟨2,0x1dd2d67935c669b80,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013402]⟩,⟨2,0x3f2c85c53b46a2174,0x1021010100111,[.raw 2 0x1f777d5 31 0x2933501af3201af3101af2d0b2a04292821461d281a01b41605d515013302]⟩,⟨2,0x2bd7192fd1b0fad90,0x102101010011,[.raw 2 0x37dddf5 8 0x138020135020304]⟩,⟨2,0x18327dfd40ab08f5c,0x101201010011,[.raw 2 0x377ddf5 10 0x1380201350224020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14274.length) := [(0xccf67d0d1b5a146e3c,3,16),(0x6b60e5c76f63ad3116,3,50),(0x96a6e334db5ded786,13,47),(0x13cc6bff784029deda,13,48),(0x15496faf03ef459698,14,14),(0xc462b9163adf9505e,14,48),(0x1cba6b967176692e66,15,47),(0x479a98aa42f477fb8,15,57),(0x1197593f41c22c3ae,16,45),(0x1a6305dee2a3425850,17,34),(0x21ea5f51701f95b270,17,36),(0x6cbd4674f873e970e,17,48),(0x12c4db65f5f43616ec,17,50),(0x3724da992d5110628,18,50),(0x5f84259b9238a34fc,18,51),(0x94c907ffd2c63722c,18,57),(0x227eebb077ffadf7dc,22,36),(0x89448617219480b6c,22,50),(0x9144064ee27f916c2,23,57),(0x3d9e2ba17241ad672,24,44),(0xd2f929574d0a60fbe,24,52),(0x13ae50a81f9f9c8a32,25,47),(0xe4b5097a93fc3b5c,25,51),(0xb6818dc7c29a8b570,26,34),(0x1b63d6910b8858afaa,26,48),(0xddf0b69761ae4815c,26,57),(0x4aa3e1f850d2b801a,27,48),(0x5c0b611251e1f2b08,28,36),(0x175e6593980ec3cc0,28,50),(0x2adbee0d42fe158612,29,47),(0x3bd14884dedf3fc80,29,48),(0x2f09a867c96e59dd2,29,52),(0x27b3f49a655b027c6,29,54),(0x15bac4815ca3fda74e,30,48),(0x18191703784082cce8,31,36),(0x1446daf9f6437fa9f4,32,47),(0xbb38097dc3d0eb94c,32,51),(0x8f2d3ce2a0b9e4da0,33,34),(0xc68c4953ef6d015f2,33,47),(0x2b9c89b1414253f17a,33,48),(0x16eb5c4a24813aaf2c,33,50),(0x1d0d88beb357f45804,33,51),(0x5115ad202d95b7a42,34,39),(0x13149d7b3b09de225c,36,39),(0x16970bebf4fe054a1,38,48),(0x72748be90c5ef9ad,39,44),(0x6ddce7ca03ceda40,39,48),(0x2253c8eeebb6878af,39,49),(0xa0d89ac31447b4ae0,39,53),(0x3156832fb7abf1ef8,39,54),(0x67d17518d8bf8c95e,39,56),(0x190f3bcf4a21bae02,40,57),(0x55a5bf4a7584b4b5,41,52),(0xd55ec66cb54ad3f3,42,56),(0x2d89e917f6f928a76e,44,47),(0x1f36130ecd0a5b6316,44,53),(0x7e366451e2c1b1adf,44,56),(0x36525164afaebcabaa,45,47),(0x1d3a7ff61b01e618b7,46,57),(0x71aeca4a1644823c34,47,49),(0x2fc75e4dc720554bd9,47,50),(0x185302aed71775cc94,47,53),(0x245c810d37f8b22881,47,54),(0x107de3ab4da6097732,48,54),(0x1038e7797f8c84e6cf,49,57),(0x7bf0335e77aa4176,50,51),(0x16013458629461499c,50,57),(0x143ac8bc0fa5731acb,51,52),(0x8bb5cb84928de1c60,52,52),(0x15022547fc8d941e12,53,53),(0x1e757c37c8dba11ee5,53,54),(0xcb35435baaf669c8f,54,56),(0xad7a3747e27f58daa,56,56),(0x1875e3c27ebc2bac8b,57,57)]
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
theorem conclusion : AffineWireTree.Solves t14274 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14274

namespace W113Vega13.C00.N14275
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14275
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14275.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x9598fd5d49d7041a8,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x722516df02529896c,0x110101001112,[.raw 2 0x35ddf57 8 0x139020304013102]⟩,⟨2,0x8a94d97245d466620,0x1001010111002,[.raw 2 0x1f7757f 8 0x131020304013902]⟩,⟨2,0x2bddf493b2edf6fa,0x110101000112,[.raw 2 0x35ddfd7 8 0x139020131020304]⟩,⟨2,0xc675ea4667a11fd54,0x120101010001,[.raw 2 0x37dddfd 16 0x1390133013106013701350132020308]⟩,⟨2,0xc800021472717854,0x110101021000,[.raw 2 0x35ddf7f 32 0x13302233546324b31232d232c012a101d0e1b361a02190210040e0a0d01af1b]⟩,⟨2,0xbd1b4b2f1f24e5fa,0x120100111100,[.raw 2 0x37df55f 10 0x1330222020206012b02]⟩,⟨2,0x1e1582964d15018ae,0x110101201110,[.raw 2 0x35ddf57 29 0xf3905360a340533053201270a230a2204210220021e04162319013102]⟩,⟨2,0x176b11bc93e44cdbe,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020134020204]⟩,⟨2,0x559c6ac262997a4f6,0x101201010011,[.raw 2 0x377ddf5 10 0x1380201350224020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14275.length) := [(0x2d2878fcc2eecac368,3,16),(0x11e427e24a685d0acc,11,14),(0x1d97e2c3b0cea70f3c,11,26),(0x1922b800cde6fe6b9c,11,33),(0x595c688fd891cc20b4,11,45),(0x2d5edc746b39af7d6,13,57),(0x26239504bc6b8f76c,14,14),(0xf702e37e0a3b5a9a0,14,45),(0x19dca99324324b03a,14,48),(0x1e3164d2530c65d66,14,50),(0x12328ab20386297128,14,57),(0x6f578fa056a55bd4,15,51),(0x9033e613b0717dd4,16,43),(0x22339264051d3f700,16,47),(0x3e4a53708d1ec6d5c,16,52),(0xc9ede6e61af780718,17,34),(0x1aba770f1b30bc72fc,18,49),(0xf6dc442c13f54a04a,18,50),(0x424a47ca3b85d12126,18,51),(0xa233b673a7fb9382a,19,48),(0x1b91ba206abcb31fb0,20,52),(0x2466ad3f4a8753be4,21,48),(0xab9cf649ff3adaddc,22,48),(0x8fa75a81163a1346c,23,34),(0x7a706e4a6bd9ad8,24,24),(0x1085fcc25e8f3d08e0,24,36),(0x2ad574b978d4ea40,24,39),(0x5641b42fe951968fa,24,51),(0x990a32cb7c0d54da,24,52),(0x1213d810462e99f8b8,24,53),(0x4deedaa340042d10a,24,56),(0x1bce65ebb42f91c674,24,57),(0xe82f3a82e5167ed8,25,47),(0x31bb956320497bb7a,25,48),(0x307aeb329d28d5ae74,26,47),(0x1e4e13fae473d3a7c0,26,48),(0xdb2a93e57057b1908,26,57),(0x119cdd04d26a8330c,27,56),(0x8ade9bccb8a2326ae,29,51),(0x1287b5a759bf514a40,29,53),(0x1dd622271f67b234be,29,57),(0x46281c50ba0393eca,30,47),(0xf0697a9384f677d56,31,50),(0x64e28f1d413e61418,32,51),(0x85a7be64e786b856a,33,48),(0xcca54c3e480fdc92a,33,51),(0xdcc5680ee6e0dd4ce,34,53),(0x2a0614a8f47c8986b4,35,47),(0x887897c608c41d4c6,35,49),(0x1c61b9875f3ee9636,36,39),(0x5d92f5f3cb5b13c508,36,51),(0x2a0804df8852f26200,36,53),(0x184e99979cb760ad,39,39),(0x2626245d03a2e82d8,39,47),(0x31ffdcc36d0a64c0,39,50),(0x1cbe12de908cb2f8c,39,52),(0x17f13576872a0c9f7,39,53),(0x471581091b2776a6,40,49),(0x66e2d73919d251d,40,51),(0xdd03208697c20448,41,48),(0x9637701612f10ad,41,51),(0x1a2c6a819424fc2c9,42,48),(0x42720cfc0e4997a3,42,53),(0xca194d146f5a53c19,43,43),(0xb79814c7f27deb22a,43,49),(0x27495fd9f94e56c583,43,55),(0x3a655201183f7f788b,44,51),(0x202f13f1bfbfc9bb8d,44,56),(0x6493ead1381898652,45,48),(0x64a8c44d665633447,46,51),(0x1042189c78188b35f2,47,51),(0x10a36f4118c9d4f035,47,53),(0x91a80e83805074080,47,55),(0x4d3860bf55061b10d3,49,52),(0x43bac52215da03653,49,54),(0x385f6cb527913d703,49,55),(0x764575d6065ac1468,50,53),(0x2ad8423ffeccbc1b5a,50,57),(0x7eff4f731972ab00a,53,53),(0xbcc2aefd3626827d4,53,56),(0x1d01554d14f2ac8312,54,56),(0x23205b920734968b53,56,56)]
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
theorem conclusion : AffineWireTree.Solves t14275 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14275

namespace W113Vega13.C00.N14276
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14276
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14276.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x45e75,0x1000120111100,[.raw 2 0x1fdf55f 23 0x53805340a320a31052e0a2d0a24021f08181913013702]⟩,⟨2,36060,0x100102111100,[.raw 2 0x37df55f 8 0x134020204012b02]⟩,⟨2,0x37a21,0x120101011001,[.raw 2 0x37ddd7d 12 0x133012f012d060135020104]⟩,⟨2,0x34d52,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,66636,0x1001010120001,[.raw 2 0x1f777fd 12 0x1310201330132012d020908]⟩,⟨2,43803,0x101101210001,[.raw 2 0x375ddfd 12 0x137012f012c060138020104]⟩,⟨2,81218,0x111021000011,[.raw 2 0x357dff5 23 0x13702053805340a320a31052e0a2d0a24021f08181913]⟩,⟨2,18850,0x110101021110,[.raw 2 0x35ddf57 12 0x1330132012d020908013102]⟩,⟨2,15136,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020134020204]⟩,⟨2,7696,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14276.length) := [(7592,0,0),(15919,0,1),(15969,0,2),(15773,0,3),(15123,0,4),(16373,0,5),(16130,0,6),(15751,0,7),(16547,0,8),(16698,0,9),(16078,0,10),(15302,0,11),(15271,0,12),(0x1b06ae,0,51),(7905,1,1),(16078,1,2),(15798,1,3),(15960,1,4),(15896,1,5),(15913,1,6),(15810,1,7),(16032,1,8),(15965,1,9),(15983,1,10),(15779,1,11),(15780,1,12),(0x1cb071,1,47),(7837,2,2),(16090,2,3),(15972,2,4),(15927,2,5),(15857,2,6),(16071,2,7),(15722,2,8),(15788,2,9),(15809,2,10),(16143,2,11),(16119,2,12),(7879,3,3),(15738,3,4),(15983,3,5),(15981,3,6),(15807,3,7),(16112,3,8),(16140,3,9),(16035,3,10),(15683,3,11),(15689,3,12),(0x4335fa,3,34),(0x196af1,3,48),(0x1fc9a9,3,50),(0x11c5b6,3,51),(7516,4,4),(16392,4,5),(16159,4,6),(15782,4,7),(16496,4,8),(16733,4,9),(16117,4,10),(15303,4,11),(15274,4,12),(7796,5,5),(15805,5,6),(16016,5,7),(15528,5,8),(15406,5,9),(15825,5,10),(16327,5,11),(16314,5,12),(7918,6,6),(15985,6,7),(15773,6,8),(15700,6,9),(15840,6,10),(16070,6,11),(16089,6,12),(7890,7,7),(16138,7,8),(16128,7,9),(16003,7,10),(15673,7,11),(15686,7,12),(7653,8,8),(15251,8,9),(15743,8,10),(16567,8,11),(16538,8,12),(0x2ad610,8,50),(7517,9,9),(15734,9,10),(16652,9,11),(16614,9,12),(7918,10,10),(16110,10,11),(16117,10,12),(7609,11,11),(15279,11,12),(0x2d06f,11,51),(0x1fdae,11,54),(0xa1b54,11,56),(7651,12,12),(0x38999,12,49),(0x2aae15,12,51),(0x195ed3,12,54),(0x90770,14,48),(0x30f9b,16,50),(0x49dc0,16,56),(0x422b4,17,34),(0x2fe0b,17,50),(0x4941f,18,48),(95599,20,50),(11075,21,48),(28988,22,48),(17147,24,24),(0x9ba2c,24,36),(5014,24,39),(0xbabf5,24,47),(0x1c108,24,50),(0x11f604,24,52),(36547,24,54),(0x33aed,24,56),(0x2799b,25,48),(0xc6322,26,36),(0x7ed6b,26,47),(0x2254a,28,50),(55751,29,33),(44001,29,47),(17906,29,50),(0x12fbed,29,52),(0x2f1fe,29,56),(54474,31,34),(0x5c19f,31,48),(86653,33,48),(27141,33,50),(0x14e5f6,34,36),(35863,34,39),(0x13025a,34,43),(0x1ba153,34,47),(0xa7954,34,50),(0x2acf94,34,52),(0x112e7d,35,48),(0x180f5b,36,44),(0x3032f,36,49),(0x2e5bc1,36,51),(0x287a7f,36,54),(0x105f55,36,56),(288,39,44),(10062,39,49),(2966,39,52),(18479,39,56),(0x1966b3,45,47),(0x2cdf7,46,49),(0x57b98,46,51),(0x16cebe,47,49),(0xb0e5a,47,50),(0x276776,47,51),(0x11ec77,47,53),(0x9313a,47,54),(0xe3cd5,48,54),(0x61ca8,48,56),(0x32544,50,50),(0xbb2d2,50,51),(0x151fb2,51,52),(0x374a6,51,56),(0x19e8f,52,53),(0x4ae60,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(14703,![3,1,-3,2,3,-1,-1,2,-4,-4,-2,4,4]),(400,![26,15,-25,21,26,-14,-10,21,-36,-36,-16,40,38]),(1621,![3,-2,4,-3,2,-3,1,-2,1,-1,1,0,2]),(680,![38,-8,11,-2,40,-27,-7,-2,-21,-35,-2,22,21]),(47822,![3,0,3,-2,-3,1,0,-4,3,1,0,4,0]),(46843,![1,4,-1,3,0,0,1,-2,-3,2,0,0,1])]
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
theorem conclusion : AffineWireTree.Solves t14276 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14276

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve14276 : AffineWireTree.Solves t14276 goal := N14276.conclusion
theorem solve14275 : AffineWireTree.Solves t14275 goal := N14275.conclusion
theorem solve14274 : AffineWireTree.Solves t14274 goal := N14274.conclusion
theorem solve14273 : AffineWireTree.Solves t14273 goal := AffineWireTree.combine t14273 l14273 goal solve14274 solve14275
theorem solve14272 : AffineWireTree.Solves t14272 goal := AffineWireTree.combine t14272 l14272 goal solve14273 solve14276
theorem solve14271 : AffineWireTree.Solves t14271 goal := N14271.conclusion
theorem solve14270 : AffineWireTree.Solves t14270 goal := AffineWireTree.combine t14270 l14270 goal solve14271 solve14272
theorem solve14269 : AffineWireTree.Solves t14269 goal := N14269.conclusion
theorem solve14268 : AffineWireTree.Solves t14268 goal := N14268.conclusion
theorem solve14267 : AffineWireTree.Solves t14267 goal := AffineWireTree.combine t14267 l14267 goal solve14268 solve14269
theorem solve14266 : AffineWireTree.Solves t14266 goal := AffineWireTree.combine t14266 l14266 goal solve14267 solve14270
theorem solve14265 : AffineWireTree.Solves t14265 goal := N14265.conclusion
theorem solve14264 : AffineWireTree.Solves t14264 goal := N14264.conclusion
theorem solve14263 : AffineWireTree.Solves t14263 goal := AffineWireTree.combine t14263 l14263 goal solve14264 solve14265
theorem solve14262 : AffineWireTree.Solves t14262 goal := N14262.conclusion
theorem solve14261 : AffineWireTree.Solves t14261 goal := AffineWireTree.combine t14261 l14261 goal solve14262 solve14263
theorem solve14260 : AffineWireTree.Solves t14260 goal := AffineWireTree.combine t14260 l14260 goal solve14261 solve14266
theorem solve14259 : AffineWireTree.Solves t14259 goal := N14259.conclusion
theorem solve14258 : AffineWireTree.Solves t14258 goal := N14258.conclusion
theorem solve14257 : AffineWireTree.Solves t14257 goal := N14257.conclusion
theorem solve14256 : AffineWireTree.Solves t14256 goal := N14256.conclusion
theorem solve14255 : AffineWireTree.Solves t14255 goal := N14255.conclusion
theorem solve14254 : AffineWireTree.Solves t14254 goal := N14254.conclusion
theorem solve14253 : AffineWireTree.Solves t14253 goal := AffineWireTree.combine t14253 l14253 goal solve14254 solve14255
theorem solve14252 : AffineWireTree.Solves t14252 goal := AffineWireTree.combine t14252 l14252 goal solve14253 solve14256
theorem solve14251 : AffineWireTree.Solves t14251 goal := AffineWireTree.combine t14251 l14251 goal solve14252 solve14257
theorem solve14250 : AffineWireTree.Solves t14250 goal := AffineWireTree.combine t14250 l14250 goal solve14251 solve14258
theorem solve14249 : AffineWireTree.Solves t14249 goal := N14249.conclusion
theorem solve14248 : AffineWireTree.Solves t14248 goal := N14248.conclusion
theorem solve14247 : AffineWireTree.Solves t14247 goal := AffineWireTree.combine t14247 l14247 goal solve14248 solve14249
theorem solve14246 : AffineWireTree.Solves t14246 goal := AffineWireTree.combine t14246 l14246 goal solve14247 solve14250
theorem solve14245 : AffineWireTree.Solves t14245 goal := N14245.conclusion
theorem solve14244 : AffineWireTree.Solves t14244 goal := N14244.conclusion
theorem solve14243 : AffineWireTree.Solves t14243 goal := N14243.conclusion
theorem solve14242 : AffineWireTree.Solves t14242 goal := N14242.conclusion
theorem solve14241 : AffineWireTree.Solves t14241 goal := AffineWireTree.combine t14241 l14241 goal solve14242 solve14243
theorem solve14240 : AffineWireTree.Solves t14240 goal := AffineWireTree.combine t14240 l14240 goal solve14241 solve14244
theorem solve14239 : AffineWireTree.Solves t14239 goal := N14239.conclusion
theorem solve14238 : AffineWireTree.Solves t14238 goal := AffineWireTree.combine t14238 l14238 goal solve14239 solve14240
theorem solve14237 : AffineWireTree.Solves t14237 goal := AffineWireTree.combine t14237 l14237 goal solve14238 solve14245
theorem solve14236 : AffineWireTree.Solves t14236 goal := N14236.conclusion
theorem solve14235 : AffineWireTree.Solves t14235 goal := AffineWireTree.combine t14235 l14235 goal solve14236 solve14237
theorem solve14234 : AffineWireTree.Solves t14234 goal := AffineWireTree.combine t14234 l14234 goal solve14235 solve14246
theorem solve14233 : AffineWireTree.Solves t14233 goal := AffineWireTree.combine t14233 l14233 goal solve14234 solve14259
theorem solve14232 : AffineWireTree.Solves t14232 goal := N14232.conclusion
theorem solve14231 : AffineWireTree.Solves t14231 goal := N14231.conclusion
theorem solve14230 : AffineWireTree.Solves t14230 goal := N14230.conclusion
theorem solve14229 : AffineWireTree.Solves t14229 goal := N14229.conclusion
theorem solve14228 : AffineWireTree.Solves t14228 goal := AffineWireTree.combine t14228 l14228 goal solve14229 solve14230
theorem solve14227 : AffineWireTree.Solves t14227 goal := AffineWireTree.combine t14227 l14227 goal solve14228 solve14231
theorem solve14226 : AffineWireTree.Solves t14226 goal := N14226.conclusion
theorem solve14225 : AffineWireTree.Solves t14225 goal := AffineWireTree.combine t14225 l14225 goal solve14226 solve14227
theorem solve14224 : AffineWireTree.Solves t14224 goal := AffineWireTree.combine t14224 l14224 goal solve14225 solve14232
theorem solve14223 : AffineWireTree.Solves t14223 goal := AffineWireTree.combine t14223 l14223 goal solve14224 solve14233
theorem solve14222 : AffineWireTree.Solves t14222 goal := AffineWireTree.combine t14222 l14222 goal solve14223 solve14260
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
    have v14222 : Valid t14222 x := by
      refine push_valid 38 t14066 ⟨negLinear l14066, true⟩ x v14066 ?_
      change 0 < evalLinear (negLinear l14066) x
      rw [evalLinear_neg, e14066]
      exact neg_pos.mpr (hneg 4775 (by decide))
    exact solve14222 x (fun j => hw.nonneg _) (weights_mass w hw) v14222
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H3 := W113Vega13.PhysicalCase.solution
