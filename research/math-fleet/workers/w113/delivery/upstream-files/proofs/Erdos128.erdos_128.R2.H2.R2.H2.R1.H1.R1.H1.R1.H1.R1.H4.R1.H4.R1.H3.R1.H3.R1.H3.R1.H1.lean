import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
def t14847 := AffineClosure.negative t12105 l12105
def l14847 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t14848 := AffineClosure.positive t14847 l14847
def l14848 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t15196 := AffineClosure.negative t14848 l14848
def l15196 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t15197 := AffineClosure.positive t15196 l15196
def l15197 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t15198 := AffineClosure.positive t15197 l15197
def l15198 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t15199 := AffineClosure.positive t15198 l15198
def l15199 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,-1]
def t15200 := AffineClosure.positive t15199 l15199
def l15200 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t15201 := AffineClosure.positive t15200 l15200
def l15201 : Linear 13 := ![1,-1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t15202 := AffineClosure.positive t15201 l15201
def t15203 := AffineClosure.negative t15201 l15201
def l15203 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t15204 := AffineClosure.positive t15203 l15203
def t15205 := AffineClosure.negative t15203 l15203
def t15206 := AffineClosure.negative t15200 l15200
def l15206 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,-1,1]
def t15207 := AffineClosure.positive t15206 l15206
def l15207 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t15208 := AffineClosure.positive t15207 l15207
def t15209 := AffineClosure.negative t15207 l15207
def l15209 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t15210 := AffineClosure.positive t15209 l15209
def l15210 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t15211 := AffineClosure.positive t15210 l15210
def l15211 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t15212 := AffineClosure.positive t15211 l15211
def t15213 := AffineClosure.negative t15211 l15211
def t15214 := AffineClosure.negative t15210 l15210
def t15215 := AffineClosure.negative t15209 l15209
def l15215 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t15216 := AffineClosure.positive t15215 l15215
def t15217 := AffineClosure.negative t15215 l15215
def t15218 := AffineClosure.negative t15206 l15206
def l15218 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t15219 := AffineClosure.positive t15218 l15218
def l15219 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t15220 := AffineClosure.positive t15219 l15219
def l15220 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t15221 := AffineClosure.positive t15220 l15220
def l15221 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t15222 := AffineClosure.positive t15221 l15221
def t15223 := AffineClosure.negative t15221 l15221
def t15224 := AffineClosure.negative t15220 l15220
def l15224 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t15225 := AffineClosure.positive t15224 l15224
def t15226 := AffineClosure.negative t15224 l15224
def t15227 := AffineClosure.negative t15219 l15219
def t15228 := AffineClosure.negative t15218 l15218
def l15228 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t15229 := AffineClosure.positive t15228 l15228
def t15230 := AffineClosure.negative t15228 l15228
def t15231 := AffineClosure.negative t15199 l15199
def l15231 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t15232 := AffineClosure.positive t15231 l15231
def l15232 : Linear 13 := ![-1,-1,-1,1,1,-1,-1,-1,1,-1,1,1,1]
def t15233 := AffineClosure.positive t15232 l15232
def t15234 := AffineClosure.negative t15232 l15232
def l15234 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t15235 := AffineClosure.positive t15234 l15234
def t15236 := AffineClosure.negative t15234 l15234
def t15237 := AffineClosure.negative t15231 l15231
def l15237 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,1,1,1,-1,-1]
def t15238 := AffineClosure.positive t15237 l15237
def l15238 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t15239 := AffineClosure.positive t15238 l15238
def l15239 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t15240 := AffineClosure.positive t15239 l15239
def l15240 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t15241 := AffineClosure.positive t15240 l15240
def t15242 := AffineClosure.negative t15240 l15240
def t15243 := AffineClosure.negative t15239 l15239
def l15243 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t15244 := AffineClosure.positive t15243 l15243
def l15244 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t15245 := AffineClosure.positive t15244 l15244
def t15246 := AffineClosure.negative t15244 l15244
def t15247 := AffineClosure.negative t15243 l15243
def l15247 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t15248 := AffineClosure.positive t15247 l15247
def t15249 := AffineClosure.negative t15247 l15247
def t15250 := AffineClosure.negative t15238 l15238
def t15251 := AffineClosure.negative t15237 l15237
def l15251 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,1,-1,-1,1,-1]
def t15252 := AffineClosure.positive t15251 l15251
def t15253 := AffineClosure.negative t15251 l15251
def t15254 := AffineClosure.negative t15198 l15198
def l15254 : Linear 13 := ![1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t15255 := AffineClosure.positive t15254 l15254
def l15255 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t15256 := AffineClosure.positive t15255 l15255
def l15256 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t15257 := AffineClosure.positive t15256 l15256
def l15257 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t15258 := AffineClosure.positive t15257 l15257
def l15258 : Linear 13 := ![1,-1,1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t15259 := AffineClosure.positive t15258 l15258
def l15259 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t15260 := AffineClosure.positive t15259 l15259
def l15260 : Linear 13 := ![1,-1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t15261 := AffineClosure.positive t15260 l15260
def l15261 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,-1,1,1]
def t15262 := AffineClosure.positive t15261 l15261
def t15263 := AffineClosure.negative t15261 l15261
def l15263 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t15264 := AffineClosure.positive t15263 l15263
def t15265 := AffineClosure.negative t15263 l15263
def t15266 := AffineClosure.negative t15260 l15260
def t15267 := AffineClosure.negative t15259 l15259
def l15267 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t15268 := AffineClosure.positive t15267 l15267
def t15269 := AffineClosure.negative t15267 l15267
def t15270 := AffineClosure.negative t15258 l15258
def t15271 := AffineClosure.negative t15257 l15257
def t15272 := AffineClosure.negative t15256 l15256
def t15273 := AffineClosure.negative t15255 l15255
def t15274 := AffineClosure.negative t15254 l15254
def l15274 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t15275 := AffineClosure.positive t15274 l15274
def l15275 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t15276 := AffineClosure.positive t15275 l15275
def l15276 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t15277 := AffineClosure.positive t15276 l15276
def l15277 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t15278 := AffineClosure.positive t15277 l15277
def l15278 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t15279 := AffineClosure.positive t15278 l15278
def t15280 := AffineClosure.negative t15278 l15278
def t15281 := AffineClosure.negative t15277 l15277
def l15281 : Linear 13 := ![1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t15282 := AffineClosure.positive t15281 l15281
def t15283 := AffineClosure.negative t15281 l15281
def t15284 := AffineClosure.negative t15276 l15276
def t15285 := AffineClosure.negative t15275 l15275
def l15285 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t15286 := AffineClosure.positive t15285 l15285
def t15287 := AffineClosure.negative t15285 l15285
def l15287 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t15288 := AffineClosure.positive t15287 l15287
def t15289 := AffineClosure.negative t15287 l15287
def l15289 : Linear 13 := ![1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t15290 := AffineClosure.positive t15289 l15289
def l15290 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t15291 := AffineClosure.positive t15290 l15290
def t15292 := AffineClosure.negative t15290 l15290
def t15293 := AffineClosure.negative t15289 l15289
def t15294 := AffineClosure.negative t15274 l15274
def l15294 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,1,1,1,-1]
def t15295 := AffineClosure.positive t15294 l15294
def l15295 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t15296 := AffineClosure.positive t15295 l15295
def l15296 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t15297 := AffineClosure.positive t15296 l15296
def t15298 := AffineClosure.negative t15296 l15296
def t15299 := AffineClosure.negative t15295 l15295
def t15300 := AffineClosure.negative t15294 l15294
def l15300 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t15301 := AffineClosure.positive t15300 l15300
def t15302 := AffineClosure.negative t15300 l15300
def l15302 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,1,-1,1]
def t15303 := AffineClosure.positive t15302 l15302
def t15304 := AffineClosure.negative t15302 l15302
def l15304 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,1,1,1,-1]
def t15305 := AffineClosure.positive t15304 l15304
def t15306 := AffineClosure.negative t15304 l15304
def l15306 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t15307 := AffineClosure.positive t15306 l15306
def t15308 := AffineClosure.negative t15306 l15306
end W113Vega13.C00

namespace W113Vega13.C00.N15202
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15202
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15202.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x11a3e2ab,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,0x4690c3,0x100102111100,[.raw 2 0x37df55f 23 0x5370f310530052f0a2c0220041a021802111e13012b02]⟩,⟨2,0xdfe76e9,0x110001020011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0xddf5967,0x1210010000111,[.raw 2 0x1df7fd5 8 0x133020131020904]⟩,⟨2,0x5c74d50,0x201101111000,[.raw 2 0x3f5d57f 8 0x131020904013302]⟩,⟨2,0x6518952,0x1001110121100,[.raw 2 0x1f5775f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0x186446d,0x1001020111001,[.raw 2 0x1f7f57d 28 0x1340208812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0x336b34,0x100120111100,[.raw 2 0x37df55f 25 0xa360a3505340a331931052f052c1422061f0e181e15012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15202.length) := [(0x1c47c,0,0),(0x38863,0,1),(0x387e0,0,2),(0x37f0d,0,3),(0x3895a,0,4),(0x3821f,0,5),(0x3831b,0,6),(0x38295,0,7),(0x38a13,0,8),(0x37f44,0,9),(0x38614,0,10),(0x384cd,0,11),(0x3880c,0,12),(0x1c1b8,1,1),(0x38399,1,2),(0x38900,1,3),(0x38631,1,4),(0x384c6,1,5),(0x384d0,1,6),(0x3868c,1,7),(0x38032,1,8),(0x38869,1,9),(0x38655,1,10),(0x38872,1,11),(0x382eb,1,12),(0xff7c9013,1,54),(0x276a3c6a,1,55),(0x1c345,2,2),(0x38cc7,2,3),(0x38198,2,4),(0x38313,2,5),(0x385a0,2,6),(0x38841,2,7),(0x38170,2,8),(0x38770,2,9),(0x385ac,2,10),(0x386fd,2,11),(0x38a0e,2,12),(0x1c208,3,3),(0x38421,3,4),(0x385f5,3,5),(0x385da,3,6),(0x3805e,3,7),(0x388d9,3,8),(0x38ef1,3,9),(0x3818d,3,10),(0x387bc,3,11),(0x3842f,3,12),(0x5076d77d,3,34),(0x1c0f5,4,4),(0x3838e,4,5),(0x38840,4,6),(0x38a7f,4,7),(0x3872b,4,8),(0x38336,4,9),(0x38748,4,10),(0x380af,4,11),(0x38c44,4,12),(0x1c490,5,5),(0x3882d,5,6),(0x387e2,5,7),(0x385d8,5,8),(0x388df,5,9),(0x38553,5,10),(0x38316,5,11),(0x3831c,5,12),(0x1c25b,6,6),(0x382e9,6,7),(0x38389,6,8),(0x38916,6,9),(0x384e1,6,10),(0x388c1,6,11),(0x37edb,6,12),(0x1c028,7,7),(0x38a73,7,8),(0x382ed,7,9),(0x384fd,7,10),(0x386ec,7,11),(0x37f69,7,12),(0x1c143,8,8),(0x37f30,8,9),(0x388eb,8,10),(0x3848d,8,11),(0x38324,8,12),(0x1c213,9,9),(0x381bc,9,10),(0x38873,9,11),(0x38e1a,9,12),(0x6948b5e3,9,34),(0x1c2f2,10,10),(0x38441,10,11),(0x38560,10,12),(0x1c1c9,11,11),(0x38e9b,11,12),(0x1bc35,12,12),(0x8c68255,16,35),(0xcacc94a,16,55),(0x50a6cb5,17,34),(0x19e29ef,17,49),(0x5aa4ef9,18,47),(0x61de9e3,18,49),(0x11b33577,20,35),(0x285a08f4,20,47),(0x51f43d8,20,50),(0x116262f9,20,55),(0x2b6e2a32,22,34),(0x498f724,22,47),(0x1bc1d0f0,22,49),(0x12de7d2,22,51),(0xa192c2,24,43),(0x1e95c3c3,24,47),(0x4d588dcd,24,49),(0x2271bf50,24,51),(0x28415d7,24,54),(0x1fbd8cf,24,55),(0x1b0010f,25,39),(0xaa4436,25,46),(0xd144e28,25,51),(0x24877922,26,34),(0x3f63cdc,26,43),(0x1e8cfce5,26,51),(0x58be7e6,28,34),(0x10b6930e,29,34),(0x54c8aa17,29,35),(0x263dc48,29,43),(0x103bfc5,29,47),(0x19186383,29,50),(0xa6a0b1a,29,54),(0x21e88647,29,55),(0x50eb755,33,34),(0x14521ddc,34,48),(0x4a3dda59,34,49),(0xfa15e7f,34,53),(0x2990980f,34,54),(0x264c6323,34,55),(0x2bcd02b4,35,36),(0x70e8b4fa,35,49),(0x82f14b6a,35,53),(0x3633e08,36,42),(0xd7912c9,36,43),(0x1038a6d,36,44),(0x54ec459e,36,51),(0xa899285e,36,55),(0x3604bd7,39,50),(0x81efee24,43,52),(0x25207f07,43,53),(0x9f3574f5,43,54),(0x3d05641,46,49),(0x4e6df94a,46,50),(0x388b0fd4,46,53),(0x10643190,47,48),(0x2efeb6ab,47,50),(0x5e85ee15,47,51),(0x77ca087,47,53),(0x29127c38,47,55),(0x10a85bb8,49,49),(0x13117fec,49,52),(0xf21d3043,49,54),(0x32d9ce7f,49,55),(0x1cea337a,51,51),(0xa43310a,51,52),(0x359ccbb0,53,54),(0x256499f1,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(63297,![22,-40,-23,10,-5,-6,-4,31,-17,34,9,15,-40]),(0x1b0bc1,![11,1,-24,40,-6,7,9,10,-39,-29,10,-1,30]),(0x518cd,![2,9,-13,-22,6,12,-1,8,23,-39,15,-40,-4]),(0xb94fd,![1,-3,9,14,-4,-8,4,8,-2,-31,-14,6,40]),(0x1e2c0,![4,7,-6,9,27,3,-6,-6,-40,-12,4,-7,-5]),(0xdc845b,![1,-1,-1,-4,-1,0,0,1,4,-1,1,-1,0]),(0x6c5f4,![40,-24,-37,14,12,-7,-4,21,-27,-22,10,5,9]),(0x2b4a0,![24,-34,-20,-40,6,-9,-9,28,37,-10,14,-6,-35]),(0x7fc84,![11,12,-40,-6,19,12,11,0,-35,-9,12,-6,-5]),(0x9fb4c,![38,14,16,-11,19,-35,-20,-13,0,-40,5,5,36]),(0x45f1e,![4,7,-14,-3,-32,-7,22,31,9,3,5,-39,40])]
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
theorem conclusion : AffineWireTree.Solves t15202 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15202

namespace W113Vega13.C00.N15204
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15204
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15204.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x25576,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,0x48d4a,0x110101020001,[.raw 2 0x35ddffd 21 0x138020a37052f0221021a0218021602110a030f11]⟩,⟨2,70093,0x1011010200111,[.raw 2 0x1d77fd5 17 0x5330a22021d0218021604150f0d013102]⟩,⟨2,62607,0x100101211000,[.raw 2 0x37ddd7f 17 0x1310205330a22021d0218021604150f0d]⟩,⟨2,0x2b08a,0x1210010000111,[.raw 2 0x1df7fd5 8 0x133020131020904]⟩,⟨2,36373,0x211010000111,[.raw 2 0x3d77fd5 8 0x135020131020c04]⟩,⟨2,45727,0x201101111000,[.raw 2 0x3f5d57f 8 0x131020904013302]⟩,⟨2,86039,0x1001020111001,[.raw 2 0x1f7f57d 28 0x1340208812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,28678,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,42954,0x1001120111001,[.raw 2 0x1f5f57d 19 0xa340a24011d011b0118011401120a0f012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15204.length) := [(32298,0,0),(64792,0,1),(64698,0,2),(64726,0,3),(64728,0,4),(64690,0,5),(64570,0,6),(64633,0,7),(64582,0,8),(64813,0,9),(64595,0,10),(64504,0,11),(64450,0,12),(32189,1,1),(64264,1,2),(64778,1,3),(64562,1,4),(64732,1,5),(64632,1,6),(64919,1,7),(64376,1,8),(63961,1,9),(64717,1,10),(64744,1,11),(65208,1,12),(32319,2,2),(64550,2,3),(64529,2,4),(64498,2,5),(64611,2,6),(64835,2,7),(64836,2,8),(64364,2,9),(64727,2,10),(64723,2,11),(65134,2,12),(0x22eb7f,2,36),(32274,3,3),(64673,3,4),(64704,3,5),(64687,3,6),(64573,3,7),(64595,3,8),(64687,3,9),(64689,3,10),(64703,3,11),(64506,3,12),(0xcc006,3,49),(0x123888,3,51),(0x220627,3,52),(0xa306d,3,55),(32353,4,4),(64575,4,5),(64602,4,6),(64692,4,7),(64605,4,8),(64532,4,9),(64725,4,10),(64652,4,11),(64823,4,12),(32439,5,5),(64679,5,6),(64711,5,7),(64414,5,8),(64534,5,9),(64617,5,10),(64665,5,11),(64708,5,12),(32341,6,6),(64666,6,7),(64599,6,8),(64590,6,9),(64653,6,10),(64676,6,11),(64649,6,12),(32227,7,7),(64714,7,8),(65044,7,9),(64580,7,10),(64548,7,11),(64173,7,12),(32461,8,8),(64607,8,9),(64643,8,10),(64697,8,11),(64942,8,12),(31844,9,9),(64730,9,10),(64834,9,11),(65742,9,12),(0x1b6d2e,9,49),(32268,10,10),(64627,10,11),(64555,10,12),(32310,11,11),(64385,11,12),(31718,12,12),(0x22d355,12,36),(0x30f89,14,53),(0x3522e,14,55),(49584,17,36),(84981,17,49),(24052,17,53),(67748,18,29),(0x319f1,18,47),(0x25c27,18,54),(0x4b8bd,18,55),(60368,20,49),(0x91c7d,20,50),(5018,20,56),(35605,22,29),(0x9652f,22,36),(0x45e84,22,43),(0x98da9,22,49),(0x1f018,22,51),(0x81c1f,22,53),(52678,24,29),(0x1cc14,24,34),(0x8d636,24,36),(27218,24,39),(0x33939,24,51),(0x3c2e2,24,55),(0x5be92,26,51),(0x7133c,26,55),(0x31a68,29,35),(6619,29,42),(0x2b763,29,44),(0x4c206,29,56),(0x4d6ed,31,46),(15981,31,51),(0x26f8f,31,54),(46001,31,55),(33835,32,53),(0x1100b8,34,43),(0x245f4,34,47),(0x4d527,34,48),(0x24d26,34,50),(0x10ff6d,34,56),(0x2b025,35,36),(0x2def9,35,49),(0x66b1e,36,43),(0x324b81,36,47),(17606,39,44),(9673,39,47),(35796,39,49),(13498,39,50),(1938,39,54),(5783,42,54),(0x12ca7a,43,43),(0x1e6df,43,45),(0x5f345,43,47),(0x5f6de,43,51),(0x29ace,43,52),(0x7341b,43,53),(0x219b2,43,56),(0x1fb4dd,46,50),(0x89f52,46,52),(0x366b3,47,49),(0xfc94d,47,50),(0xeaa5b,47,53),(0x4a095,48,55),(0xa1cf2,49,54),(0xb3c85,50,53),(0x21fa4,51,51),(0x1b51c,51,52),(0xaeefc,52,54),(49027,53,54),(0x8b329,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(53736,![0,2,2,0,1,-1,2,-1,-1,0,-4,1,3]),(1243,![4,23,21,3,13,-13,15,-11,-11,1,-40,13,25]),(1579,![7,-21,-13,2,-7,-3,-1,16,-5,-35,4,8,40]),(230,![11,22,-26,10,2,26,5,1,-40,-12,-3,-2,-12])]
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
theorem conclusion : AffineWireTree.Solves t15204 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15204

namespace W113Vega13.C00.N15205
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15205
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15205.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x4af7627ae8b02a838,0x1001010101120,[.raw 2 0x1f7775f 15 0x138021e3601293c240a210c1d550b]⟩,⟨2,0x508360a1c5e5b0a1e,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013102]⟩,⟨2,0x600a8af9ee8ec10fe,0x1211010000111,[.raw 2 0x1d77fd5 8 0x135020c04013102]⟩,⟨2,0xc1623daceab48c25a,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,0x55b7b75a4e175699e,0x1210010000111,[.raw 2 0x1df7fd5 8 0x133020131020904]⟩,⟨2,0x3a5889f84300b25e,0x211010000111,[.raw 2 0x3d77fd5 8 0x135020131020c04]⟩,⟨2,0x2625980413ea79b2c,0x100102111100,[.raw 2 0x37df55f 8 0x131020204012b02]⟩,⟨2,0xc780226ecf1f87f56,0x110101010021,[.raw 2 0x35dddfd 15 0x1e3601293c240a210c1d550b013802]⟩,⟨2,0xa7fea82cfbb5bd68c,0x1001020111001,[.raw 2 0x1f7f57d 28 0x1340208812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0x2897dab523cddf354,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,0x29974ec41d0fc6746,0x100120111100,[.raw 2 0x37df55f 21 0x536053505330f31052d0a22021f08180f11012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15205.length) := [(0x1616e4fb131d2eba66,0,46),(0x43ee646fbe9270f1dc,0,55),(0x1cc2cfe806daa824d8,3,35),(0x7d3194d85a350767e,3,49),(0x263d21bd65f3396fe8,14,36),(0x10cf6512146335e64c,14,51),(0x17e2814c83400bed1c,14,55),(0x14f418944d0ce256a8,14,56),(0x11f38dc735caf4a06,17,49),(0x55ccc7d496941ef16,17,51),(0x58070446b6a111a88,17,56),(0x4d0ca8f3b3e4cce28,18,18),(0x9e699d29b2e217aa2,18,46),(0x8006f30c15dd6a080,18,51),(0xd4dc19f0be3c1a502,18,54),(0x12623cee78d5980d6c,18,55),(0x165defa1d25e9adcc,20,32),(0x4c1318155962e68,20,43),(0x3b14e6880538587e0,22,22),(0xcb47e008c0f7d212c,22,34),(0x61223c312e95502f8,22,36),(0xbc2035bcd9ca40880,22,43),(0x264f8cc51c7661763c,22,47),(0x1a22d5651b016a6fa6,22,49),(0x72ab2e1c529521da4,23,46),(0x6544d5427d3446d84,24,24),(0x3cfdf5ad5a10f8e88,24,29),(0x262981bc0d5c2eae54,24,34),(0x2f39c47ea8ac6f79c,24,36),(0x751f5c82a8e204a,24,40),(0x175a28b54eb6b0bec,24,42),(0x36c069c22faefd290,24,44),(0x14d094dc66267dfd74,24,46),(0x1fdd959992c316fc56,24,50),(0x20e1b5f894a61d7752,24,51),(0xe8693635e085a91b8,26,46),(0x8f6e294a9eb8ae010,26,51),(0x9016c22fee0f2ad78,26,54),(0x106da265f30ad010,28,40),(0x5c5abbe841c011258,29,29),(0x22b22d0bef6e11bd8e,29,44),(0x10667b01a47837d812,29,50),(0x1e0e9ed98525a6604,29,52),(0x120c3daf748a0d624,29,53),(0xbfba3f023ceb54810,29,54),(0xc6511988b3b8ce3e4,31,34),(0x14ccd986d5fade0230,31,46),(0x2c01d0c7da437a5588,32,34),(0x40317db8029d350b00,32,36),(0x2b630a963f7d04f09c,32,49),(0x225dd74c4a68ca1d8,32,53),(0xe3430e3e2312b2ea,33,46),(0x1cee0522bd0c3ad0c6,33,51),(0x894756f31850426246,35,56),(0x49aa94cd1e2073ef80,36,43),(0x167c835f20f2524670,36,52),(0x69174356738cd8080,36,53),(0xe1e23a562215de94,39,47),(0x23156e43a02e3b2,40,40),(0x3da288e636061738c,40,43),(0x30cd6eaf64e702ba8,40,53),(0x14973609599418816,42,43),(0x413de93fe350a1488,42,50),(0x184dad20630df3f2c,42,53),(0xc693571402332c605,43,43),(0xe1f38f3c56e720f28,43,51),(0x1f893d7c0289bf9eae,44,46),(0x1cdf540b4afccdcfb,44,53),(0x47420009ca09f9746c,46,50),(0x4bf7c23ec2b50d6c6,47,48),(0x526bd9154cc4128a82,47,50),(0x582e0cf4ca4f33535,49,53),(0xe8375f038abd4bbfc,50,51),(0x1432c3b86211fa21ad,50,53),(0x2234390bbbff92540e,51,51),(0x1d22676c13b7a38305,52,52),(0x587ddd2c41bf258a10,52,54),(0x25ae170a0d06d419c3,52,55),(0xdcf4ed4199e3ac0a7,54,54),(0x22f4c16e372a2def3,54,56),(0x1af3372f559db0bad2,56,56)]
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
theorem conclusion : AffineWireTree.Solves t15205 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15205

namespace W113Vega13.C00.N15208
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15208
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15208.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3bb15,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,0x3de83,0x110201010001,[.raw 2 0x35fddfd 8 0x138020136020104]⟩,⟨2,29495,0x1001210101110,[.raw 2 0x1f77757 8 0x136020104013802]⟩,⟨2,25367,0x200101111000,[.raw 2 0x3fdd57f 8 0x131020135020c04]⟩,⟨2,58298,0x100101211000,[.raw 2 0x37ddd7f 17 0x1310205330a22021d0218021604150f0d]⟩,⟨2,0x225b4,0x1210010000111,[.raw 2 0x1df7fd5 8 0x133020131020904]⟩,⟨2,67929,0x1001210101100,[.raw 2 0x1f7775f 8 0x136020138020104]⟩,⟨2,23745,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,51200,0x1000120111100,[.raw 2 0x1fdf55f 27 0x537053405330531052f1e240a23021a0818191301350131012b06]⟩,⟨2,82071,0x201101111000,[.raw 2 0x3f5d57f 8 0x131020904013302]⟩,⟨2,23099,0x110201010011,[.raw 2 0x35fddf5 8 0x138020104013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15208.length) := [(3756,0,0),(6802,0,1),(6410,0,2),(7013,0,3),(7083,0,4),(7903,0,5),(7312,0,6),(8060,0,7),(6519,0,8),(6638,0,9),(7440,0,10),(6838,0,11),(7020,0,12),(3674,1,1),(7040,1,2),(0xa005d,1,3),(7805,1,4),(7854,1,5),(7159,1,6),(7810,1,7),(6635,1,8),(6842,1,9),(6358,1,10),(7094,1,11),(7858,1,12),(0xdc404,1,17),(0xa7472,1,24),(0x1137a8,1,35),(0x390b88,1,47),(0xbfee5,1,55),(3783,2,2),(6989,2,3),(7055,2,4),(7231,2,5),(7257,2,6),(7251,2,7),(7451,2,8),(9009,2,9),(6892,2,10),(7802,2,11),(6907,2,12),(3051,3,3),(6868,3,4),(8328,3,5),(7090,3,6),(8264,3,7),(7090,3,8),(6398,3,9),(6811,3,10),(6681,3,11),(7556,3,12),(0x347414,3,34),(0x1aa7a8,3,43),(0x1208f3,3,49),(0x18dc56,3,51),(4042,4,4),(7134,4,5),(7371,4,6),(7435,4,7),(6593,4,8),(6526,4,9),(6457,4,10),(7485,4,11),(8295,4,12),(0x757c2,4,49),(3479,5,5),(7262,5,6),(6579,5,7),(7475,5,8),(6787,5,9),(8214,5,10),(6814,5,11),(6665,5,12),(3592,6,6),(7310,6,7),(7207,6,8),(7134,6,9),(7077,6,10),(7243,6,11),(7384,6,12),(3305,7,7),(7336,7,8),(6296,7,9),(7874,7,10),(7168,7,11),(7390,7,12),(3822,8,8),(9391,8,9),(7351,8,10),(7570,8,11),(6167,8,12),(3837,9,9),(6948,9,10),(7507,9,11),(7569,9,12),(3857,10,10),(6424,10,11),(6458,10,12),(3959,11,11),(8156,11,12),(4088,12,12),(0x1b0b3,14,34),(19985,16,47),(38159,17,34),(0x2ebb5,17,36),(19298,17,47),(4763,17,54),(0x21983,18,34),(93623,22,51),(34427,25,29),(5895,25,39),(0x1f743,25,46),(49612,25,53),(17667,26,29),(0x23730,26,34),(871,26,39),(0x24a86,26,49),(0x72a74,26,51),(52710,28,49),(0x14d37f,29,35),(24677,29,47),(0x51617,29,49),(0xc0188,29,50),(0x94d65,29,54),(0x213df,31,46),(0x59d2e,32,49),(97628,33,49),(0x2e58fb,34,35),(0x243394,34,48),(0x108bae,34,53),(0x49c30a,34,54),(0x11602f,35,43),(0x1348ce,35,49),(0xb789a,35,51),(23716,35,54),(9648,36,46),(28140,36,48),(0x12b741,36,50),(0x151faf,36,51),(18023,39,47),(63002,39,54),(0x6b60a,43,43),(14844,43,46),(0x17aed6,43,52),(0x28418,43,53),(0x9aad2,44,54),(42583,46,47),(0x1699d2,46,50),(0x396dd,46,54),(0x71ffe,47,48),(0x30bba,47,49),(0x19e55b,47,50),(0x1367f3,47,51),(35564,47,53),(0x245aac,47,54),(0x26b109,49,52),(38754,49,53),(0xb26fc,49,55),(16358,50,50),(0x15ebb1,50,56),(0x1469d7,51,52),(0xa877f,51,55),(0x5074e,53,55),(0x4e8d1,53,56),(0x1f597a,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(690,![19,-18,-13,11,-29,22,-3,6,8,-13,37,-31,-40]),(1060,![18,-40,-7,11,-17,-22,4,15,-1,-3,4,28,17]),(898,![17,13,-25,10,20,5,1,13,-34,-40,-1,-9,15]),(907,![6,-4,22,-17,-7,-2,-3,-11,30,-40,-3,-11,20]),(716,![18,27,8,40,6,-31,4,-32,10,-3,22,7,-4])]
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
theorem conclusion : AffineWireTree.Solves t15208 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15208

namespace W113Vega13.C00.N15212
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15212
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15212.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x24b1246628ce879a5c79362,0x1001010101120,[.raw 2 0x1f7775f 19 0x13802053b053305310a240220061d02190f0f]⟩,⟨2,0x19eab07443d1f33bc2df054,0x110101002110,[.raw 2 0x35ddfd7 6 0x13a02013402]⟩,⟨2,0xeb47e57d43a4ab5da34f08,0x1010010002111,[.raw 2 0x1df7fd5 8 0x13b020131020904]⟩,⟨2,0x1e14df9e26881e657aa0dea,0x1010010001211,[.raw 2 0x1df7f75 8 0x13b02012c020904]⟩,⟨2,0x8082cc91e2653781faa0e8,0x1210010000111,[.raw 2 0x1df7fd5 8 0x133020131020904]⟩,⟨2,0x28ffb5f0047f1d532c156c8,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x23f814ec17943e91298983e,0x111021000011,[.raw 2 0x357dff5 23 0x1350131012b060a3b0531052c0a2402190618020f140f]⟩,⟨2,0x40097b33760ee3f1f7fd80,0x100101211000,[.raw 2 0x37ddd7f 17 0x1310205330a22021d0218021604150f0d]⟩,⟨2,0x1422df783f4ad4787f1ff6,0x110020001111,[.raw 2 0x35fff55 23 0x13b013501310605330f310a2c192b0a22021d08180f0f]⟩,⟨2,0x46f595899816539274c396,0x1001020111001,[.raw 2 0x1f7f57d 28 0x1340208812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0x49360b378f9be70526b310,0x1001210101100,[.raw 2 0x1f7775f 19 0x13602053b053305310a240220061d02190f0f]⟩,⟨2,0x1097625fa7cd5b2ec7fba42,0x1010020001111,[.raw 2 0x1dfff55 25 0x13b020f360f3405330f310f2f0a2c0a2b0a22081d02180f15]⟩,⟨2,0x543753a3d9b08e8db1e698,0x1000120111100,[.raw 2 0x1fdf55f 23 0xa3b0531052c0a2402190618020f140f01350131012b06]⟩,⟨2,0xc0b98076a447acf3cb4ad2,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013a02]⟩,⟨2,0x17b560328c7860b8364c226,0x110201010011,[.raw 2 0x35fddf5 19 0x53b053305310a240220061d02190f0f013602]⟩,⟨2,0x102985657f96a5907c63460,0x110101010021,[.raw 2 0x35dddfd 19 0x53b053305310a240220061d02190f0f013802]⟩,⟨2,0x15f303bdcb6534181b268f6,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,0xc687744672be2f7b58e5d2,0x100120111100,[.raw 2 0x37df55f 29 0x5391e350a340a332d310a2f052c1e240221041a0c18020f2d19012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15212.length) := [(0x19b8fc5ba2bb320c50b7b44,14,47),(0x2a0feefc491167cb66708fa,14,51),(0x154411ca6c9e65af665e8ce,15,50),(0x40db0bea20468f7481cdad4,15,59),(0x45731a40406da0a7ddf6fb8,16,44),(0x2dccb7fe0bba399c9dce9ca,16,59),(0x4269937b07071398ecbd55e,17,49),(0x13935facd45c579568b32a2,17,51),(0x5859d7fba29da2032962fc2,17,56),(0x1f3e4f56c944620327d9920,18,24),(0xd8746977860d71b47d1d50,18,25),(0x42d204445c0b88903b91460,18,46),(0xd8152a1a9cece5865cf54e,18,47),(0x4cd92fed168d21c761fca9a,18,51),(0x64c7ab4e54ef07028047c4,18,56),(0xb4b95bc5694ec9c555dc4c,19,44),(0x5bda31071b7877519b2a56,19,55),(0x3cb6fec35ebc4e24f7b844e,20,44),(0x407982e49bd43a2f780cf9e,21,56),(0x64a93de49a2e9dde2c118c2,22,49),(0x6db7a33cce619f7afc8dd1e,22,57),(0x3538ea14ca841138ab68564,23,34),(0xf2b1db3765f0dadc49756c,24,24),(0x39ed4384060e658a0621888,24,34),(0x234e991780b7325dda952d0,24,36),(0x2924c8b4c603f3d3137cd2,24,42),(0x1a18f37b46c6986141c8598,24,55),(0x150711c0095f26d33f79da8,24,57),(0x4b2be2513ef823588eed9ea,25,43),(0x1533c0d30777286b4cb38ba8,26,34),(0x25c61cf4478217dedebdaec,26,46),(0x367a99aab764e17c0b29b6a,26,49),(0x4c121f167c69e1bcc0f97b2,26,51),(0x6a850de25ea223e37a3554,27,29),(0x165e0117b263b62ebe5a3a2,27,43),(0xe480eddff9556d3f4a5c16,27,46),(0x253aa8d174091e87a8d8068,28,47),(0x14bc35fab00fd4b30b82c0e,28,57),(0x330457687c17f93d7a57b6,29,40),(0x3bd2595d6e562ac79a7550,29,41),(0x240479df0578bacfae1cda,29,42),(0x55d2a079ef39114c53c882c,29,44),(0x1a08fbab5cf46cea260385c,29,46),(0x1ca3dfbb1576a5fc8bc1696,29,47),(0x29fc35307695c20e6c04c3e,29,55),(0x51e8689e9cec26aba2ecc22,31,46),(0x54112b929f8e85d9c17f1f8,31,51),(0x116734af6cd59806d424eac,32,44),(0x6735b5dcefdf75990c8a984,32,49),(0x1331072b904e68b940e4a54,32,56),(0x64ef6ba37d902dfdf1f224,33,34),(0x544edfed65dd0a62ef08506,33,44),(0x18f490f70ca6f031a05912c,33,51),(0x12278345f2635f40bb09da4,34,38),(0x3f5907eeb96a50c1511052,35,39),(0x44d520d0b2d75b157bb3c,36,38),(0x1556ef95c70c8eddc9ca3d7,38,49),(0xf38d014a36095a0ef3946c,38,54),(0xad3d4898e0001843d98f39,39,47),(0xec105f770918b1e715b79,39,53),(0x1f8e8023e20f4fe8169aab,39,56),(0x54b659cfa8555c6d974d6,39,59),(0xbe27382d807bd0ac63ed08,40,52),(0x781ca974ad246e48e6b46,40,53),(0x7e606ab39552e8d10cd0b,40,59),(0xb0cf8ecb7575467d171392,41,50),(0x25da9184cf6910c01ac1d6,41,53),(0x1aadb96bbd9c6cfa8ac065,41,54),(0x5201b172f684aac2a4e597,42,43),(0xc4d72083a620e575db9f9,42,47),(0x316e803bdacfc83ff1b4e38,43,43),(0xc18140e524b6ad2ce42bcc,46,53),(0x54d4e7746b57e2273901a32,47,48),(0x68ed6b05ffac8061728d8d4,57,57)]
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
theorem conclusion : AffineWireTree.Solves t15212 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15212

namespace W113Vega13.C00.N15213
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15213
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15213.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x8358249,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,0xa6d3801,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,0x813b8fc,0x110101002110,[.raw 2 0x35ddfd7 6 0x13a02013402]⟩,⟨2,0x75af3c5,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13302013b020304]⟩,⟨2,0xb4cc36c,0x1210010001111,[.raw 2 0x1df7f55 8 0x133020304013b02]⟩,⟨2,0xdca67e,0x120100111100,[.raw 2 0x37df55f 12 0x13701350131022208012b02]⟩,⟨2,0x7934c5a,0x1000120111100,[.raw 2 0x1fdf55f 25 0x53905370a330a310a24021a02190618141101350131012b06]⟩,⟨2,0x5ccacb0,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15213.length) := [(0x10c9be,0,0),(0x2190a2,0,1),(0x218d13,0,2),(0x21888e,0,3),(0x2188d3,0,4),(0x218c25,0,5),(0x218e58,0,6),(0x21926c,0,7),(0x219090,0,8),(0x219214,0,9),(0x2190f7,0,10),(0x218935,0,11),(0x218dc3,0,12),(0x38f3efaa,0,46),(0x65c6e367,0,56),(0x10c7d5,1,1),(0x218ca7,1,2),(0x218bd0,1,3),(0x218b9b,1,4),(0x218e83,1,5),(0x218f30,1,6),(0x218f3a,1,7),(0x219068,1,8),(0x218f1c,1,9),(0x218ea7,1,10),(0x218c67,1,11),(0x218ccf,1,12),(0x10c880,2,2),(0x218feb,2,3),(0x218fc6,2,4),(0x218de9,2,5),(0x218c75,2,6),(0x218b71,2,7),(0x218f9a,2,8),(0x218e21,2,9),(0x218d08,2,10),(0x219102,2,11),(0x218f94,2,12),(0x86125712,2,34),(0x10c996,3,3),(0x219365,3,4),(0x218ecd,3,5),(0x218f8f,3,6),(0x218a96,3,7),(0x218b83,3,8),(0x218804,3,9),(0x218c7b,3,10),(0x2192ab,3,11),(0x2190bd,3,12),(0xd57c818f,3,34),(0x10ca91,4,4),(0x218fb2,4,5),(0x218c6b,4,6),(0x218a89,4,7),(0x218a79,4,8),(0x218da9,4,9),(0x218cc6,4,10),(0x2192a0,4,11),(0x218c96,4,12),(0x10c7aa,5,5),(0x219152,5,6),(0x218bc8,5,7),(0x218f93,5,8),(0x218971,5,9),(0x218c9b,5,10),(0x219001,5,11),(0x218ceb,5,12),(0x10c77f,6,6),(0x218e96,6,7),(0x218dd9,6,8),(0x218c9c,6,9),(0x218bfa,6,10),(0x218da8,6,11),(0x21908b,6,12),(0x10c8c3,7,7),(0x218e87,7,8),(0x21920e,7,9),(0x219367,7,10),(0x218aa3,7,11),(0x218c79,7,12),(0x10c93c,8,8),(0x218eae,8,9),(0x218b1f,8,10),(0x218c81,8,11),(0x21907c,8,12),(0x10cb00,9,9),(0x2193e5,9,10),(0x2189fb,9,11),(0x218789,9,12),(0x10c837,10,10),(0x218a90,10,11),(0x218ce4,10,12),(0x10c8f5,11,11),(0x2191de,11,12),(0x10c9c4,12,12),(0x16afaa7,17,57),(0x17d9c407,18,57),(0xc36024,22,29),(0x243dab6a,22,46),(0x3d0a919e,22,47),(0x81bbbb2,22,56),(0x6c3974e,22,57),(0x278d23ac,24,34),(0x106ba5a3,24,43),(0xd167a2,24,51),(0x38587d47,24,58),(0x20fa819,25,56),(0x50c3001b,26,34),(0x22250ad4,26,46),(0x1ff9827b,26,56),(0x91019fd,26,57),(0x76c2f7cb,29,35),(0x4981fd02,29,50),(0x1edecc5b,29,55),(0x866fb9,29,57),(0x11be3dcb,31,51),(0x1ed8aea4,32,34),(0x16c8b194,33,34),(0x28fc6807,33,46),(0x9b5e428,33,57),(0x97cc8b81,34,44),(0xfcbcaa2b,34,52),(0x61283b4e,34,53),(0x13621fa7,34,55),(0x228265c7,34,57),(0x31d82100,34,59),(0x7efc603c,35,36),(0xe50bd1d,35,46),(0x2025bc75,35,49),(0x9cbeb23a,35,56),(0x405a970c,36,43),(0xbd031e2,36,44),(0x6b6453e,36,47),(0x6d486647,36,50),(0x94c0736c,36,51),(0xaca1702,36,53),(0x18c5014,36,54),(0x8ebd8fd5,36,55),(0x58de540,43,49),(0x49e16603,43,51),(0x3a6679cc,43,52),(0x4d7fc44,43,53),(0x2aee8fad,46,52),(0xfb865e7,46,53),(0x5908182,46,55),(0x2d56d12,47,50),(0x237798c1,47,51),(0x1d194404,47,55),(0x7947fe06,47,58),(0x95844b4,48,57),(0x3e16cdf2,49,55),(0x81aa6af,49,57),(0x25567c7c,50,51),(0x797a6aec,50,56),(0xe64f93c,51,51),(0x1f31df31,51,54),(0xe10e07b,51,55),(0x3eb98545,51,56),(0x229ffca6,54,55),(0xf36b8e2,54,57),(0x4e4b8600,55,56),(0xa158146,55,57),(0x76de812,56,56),(0x30b25d38,57,57),(0xa3d57fbe,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x5499d,![25,-11,-38,40,-27,5,5,24,-15,1,-1,23,-12]),(0x1b2306e,![2,-3,2,1,0,-3,-3,0,3,4,-1,2,1]),(0x120e37,![20,19,-21,-32,-13,11,-2,8,11,40,15,-30,-40]),(79032,![22,14,3,-17,-40,0,15,11,31,-23,-18,-10,30]),(0x29479a1,![0,0,4,-2,1,-1,-2,-2,3,2,-1,0,0]),(0xe813b,![4,1,-40,21,-14,12,23,18,-26,-21,8,-1,0]),(0x3886f,![4,-2,26,-6,-10,-30,16,28,5,-40,-24,3,28]),(0x42164,![34,0,-4,-23,-26,-34,-10,40,-7,35,34,-24,-2]),(0x71df9,![0,11,5,12,-10,34,-29,20,-21,25,-40,-20,34])]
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
theorem conclusion : AffineWireTree.Solves t15213 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15213

namespace W113Vega13.C00.N15214
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15214
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15214.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x2e7fd19e7ff99d6176022,0x1001010201110,[.raw 2 0x1f77f57 25 0x13802233a053923320531052e012832243c230a200c1d3c15]⟩,⟨2,0x1e29d0385fcbae439d1ae,0x1001010101210,[.raw 2 0x1f77777 14 0x13802013a01370135013201310a]⟩,⟨2,0x651a90d1c1bb0a7734aa,0x1001010100211,[.raw 2 0x1f777f5 14 0x13a013801320601370135013106]⟩,⟨2,0xe2f2f35363766692218,0x110101010201,[.raw 2 0x35dddfd 14 0x13a01370135013201310a013802]⟩,⟨2,0x375add93f99396278be1e,0x110101011200,[.raw 2 0x35ddd7f 14 0x1370135013106013a0138013206]⟩,⟨2,0x1758cdb958ad242767cac,0x110101201110,[.raw 2 0x35ddf57 31 0xa38053728322d31052f01270a230a20041d0e16021402102801461b013a02]⟩,⟨2,0x3437036305b384e664450,0x110101001112,[.raw 2 0x35ddf57 6 0x13002013a02]⟩,⟨2,0x357d4c1c71e8e6d0e4962,0x2110101010001,[.raw 2 0x35dddfd 10 0x13a0132012e06013802]⟩,⟨2,0x115c0fabd5f03f25d2e24,0x1001012111000,[.raw 2 0x1f7757f 21 0x13a0138013701340231012f012b02090211013202]⟩,⟨2,0x2ce8e19bd3e97b49a5f12,0x110121010001,[.raw 2 0x35dddfd 19 0x143a0539052f0a2e052c061f041d0f0f013802]⟩,⟨2,0x5586ea9e2d1aec12216ce,0x1210010000111,[.raw 2 0x1df7fd5 8 0x133020131020904]⟩,⟨2,0x40edaff2f186829c292a,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,0x3dc341e545d87929fba82,0x1001010111200,[.raw 2 0x1f7757f 14 0x13a01380137013501310a013202]⟩,⟨2,0x1ac64763436201ea44e70,0x1001020111001,[.raw 2 0x1f7f57d 28 0x1340208812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0x298ed99776274b8fd8280,0x1011010200111,[.raw 2 0x1d77fd5 19 0x53a0533052c021d0416021502140f0f013102]⟩,⟨2,0x2f23a571cace9e9aa8eda,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013102]⟩,⟨2,0x2b2fcf7120fa634cbb852,0x100102111100,[.raw 2 0x37df55f 19 0x13801370135013402310130022c030f012b02]⟩,⟨2,0xfb05f8cfcbe0bd376d0,0x1001010120001,[.raw 2 0x1f777fd 27 0x13a020a38053705310a2f052e06210220061d021a021802101917]⟩,⟨2,0x1ce3e2c66d7133ea8aba6,0x1001010110002,[.raw 2 0x1f775ff 6 0x13a02013002]⟩,⟨2,0x1082cd4a171b3b1e3c48,0x100120111100,[.raw 2 0x37df55f 31 0x143a0f3946351e337d31142f052c32240621041f0c1a2018060f731b012b02]⟩,⟨2,0xb69e015fe7f0238128a0,0x111021000011,[.raw 2 0x357dff5 25 0x1350131012b06053905370a330a310a24021a021906181411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15214.length) := [(0x567fc8bc5d7899d465490,14,29),(0x10d8b32c9f0e9b630ce070,14,36),(0x3fee9de2b38662bc5d1c6,14,46),(0x3a47315dafa8f71e9e2b8,14,49),(0x8974ca1025087d720235a,16,53),(0x907115499968abf8e3006,16,55),(0x1048205faa300c1674110,17,29),(0xaba680ce28754bd6722e8,17,34),(0x2ada26c403d7edae7e13c,17,36),(0x8f27cb62f27020ccaefee,17,46),(0xf51d8a128bbdff31098b0,17,49),(0x50319bca359d41f741b70,18,29),(0xc2462e3c7e2599fbba8e,18,47),(0xacb10b86c3f93f4311cb2,18,51),(0xab0cadc3ce725e760b466,18,58),(0x46f85847fa370c8bd858c,19,24),(0x66ee9ff200357cc886d82,20,54),(0x1f497fc01d2bd68612c84,21,51),(0x3d54370c4779c1d04646,22,47),(0x445070cf905ad7d31b38a,22,53),(0x7a574329438f724f6b2f6,22,58),(0x58b179f96ade55d41a518,23,46),(0x119b63fb3cabace9f64ca,23,51),(0x947214bc43de3749e9ca8,23,58),(0x62519b885764b40e87cde,24,56),(0x6fa905c58ca43e57c8078,25,29),(0x17e708b9d325436625b29c,26,51),(0x532632e0fe79b4b260068,27,29),(0x786190f1ad6bed230df6c,27,46),(0x55c0e6cda1bb2469c2470,28,29),(0x23498c3e5585ff7116c17c,28,49),(0xb023d5b1786589e13ce2,28,53),(0x120cfcaf886e98a62fea62,28,57),(0xdb61db95ca83513d1068,29,29),(0x41eedb06046fa95c8d65e,29,44),(0x10aadba81662a2fc44f924,31,46),(0x6e6be1e9eae33395bd7c6,31,50),(0xb0cf1d2de1b5bde1115ba,31,51),(0xdf04b807c6859e4917354,31,57),(0x3be803ad9104b4a116d94,32,57),(0xfbafa8cd1bae5018e9fa8,33,46),(0x3c6eb28c2a8f10c6df320,33,49),(0xb6c97dfa43d85a546930c,33,51),(0x7ee3f87069c2ef37a95e,36,38),(0xc5d42c03a0761ee22bb2,36,42),(0x16f6edeb03670da6460dd4,36,55),(0x2288dc46bc824f8f0d93,38,46),(0x36341e67ee1988fda478,38,49),(0x1fb75a1b7251ae10de466,39,50),(0x33b24aae5e09d9bdd6e9,39,51),(0x6a4fb92bc3a77adeb2f3,39,53),(0xaac5b9d467cd367c214d,39,54),(0x20edd68835d6ed9a414cb,39,58),(0x179b9821e17a6315e5f4b,40,43),(0xae34d9eba57bf1026525,40,50),(0x1b0e28299f6c03f8639de,40,51),(0x1be6146089e6657a41864,40,58),(0x7f4a1614c2bb8de2b3e6,41,50),(0x3a2a8acba33c4395ad2f,41,55),(0xb1b1c8d9bebc6c94d161,42,43),(0x1dd328e30130a781c2112,42,47),(0x54d040b6a7fd7d086fb1,42,50),(0xeff01e607d112f5d4916,42,51),(0x27e1e0b5af895ee7cc23,42,57),(0x989925c5e5988318e7c75,43,43),(0x12d84af434e96e4c2d197,44,46),(0xac5e776bc15aa18f58b4d,44,55),(0x8f36a28fb0e73369c95c2,49,55),(0xf188ab84b6e970006200a,56,56),(0x5291eb4e5646ca9b4f7a6,57,57)]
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
theorem conclusion : AffineWireTree.Solves t15214 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15214

namespace W113Vega13.C00.N15216
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15216
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15216.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x3822ee34791c8857557eab94,0x1001010200110,[.raw 2 0x1f77fd7 19 0x13a020534052e052d1e2414230221081c190f]⟩,⟨2,0x396fc04fabc4bad292172c,0x110101211001,[.raw 2 0x35ddd7d 19 0x534052e052d1e2414230221081c190f013a02]⟩,⟨2,0x3b00c25da26fd2234bb2b86e,0x2001010100110,[.raw 2 0x3f777d7 8 0x13a02012e020004]⟩,⟨2,0x7967891806b2d5819a3f01e,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,0x22733b5c756750c3dd4cb804,0x110101000211,[.raw 2 0x35ddff5 14 0x13202013a01370135013401310a]⟩,⟨2,0x145d2b2bd0fe16f3cf6d4f04,0x1001010121001,[.raw 2 0x1f7777d 31 0x13402143a0f3705330a310f2f052c05240a2206210b1d0118020f0504231b]⟩,⟨2,0x70932f2ffba6b0f64855582,0x1001010100211,[.raw 2 0x1f777f5 12 0x13a02000401370135013106]⟩,⟨2,0x3268e2b2043eb39acdb5a994,0x1001020111001,[.raw 2 0x1f7f57d 28 0x1340208812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0x9da10c24c9469ea9924d1bc,0x1001010111200,[.raw 2 0x1f7757f 14 0x13a01370135013401310a013202]⟩,⟨2,0x1b7a0afb975b27c721ea8992,0x110101020110,[.raw 2 0x35ddfd7 31 0x143a0f3705330a310f2f052c05240a2206210b1d0118020f0504231b013402]⟩,⟨2,0x4d7fa376459b4e58d366654,0x1011010200111,[.raw 2 0x1d77fd5 17 0x5330a22021d0218021604150f0d013102]⟩,⟨2,0x9489e9aa5b4dac45e299e92,0x1211010000111,[.raw 2 0x1d77fd5 23 0x53a0a350a33052e021d021802160212020e1413013102]⟩,⟨2,0x304a54bbda4134389c458076,0x1210010000111,[.raw 2 0x1df7fd5 8 0x133020131020904]⟩,⟨2,0x600bdf7c7d7c87479f6355c,0x1000120111100,[.raw 2 0x1fdf55f 27 0x537053405330531052f1e240a23021a0818191301350131012b06]⟩,⟨2,0x8b5ebe5add01a75eff0f072,0x100102111100,[.raw 2 0x37df55f 19 0x13801370135013402310130022c030f012b02]⟩,⟨2,0xb482936f2106575838c2bc4,0x111021000011,[.raw 2 0x357dff5 27 0x1350131012b060537053405330531052f1e240a23021a08181913]⟩,⟨2,0x4c72f162acd85e2c8ecc77a,0x1011010200011,[.raw 2 0x1d77ff5 21 0x12b022204013801370135013402310130022c030f]⟩,⟨2,0x59d01db47bff29ef86eaf68,0x120100111100,[.raw 2 0x37df55f 12 0x13701350131022208012b02]⟩,⟨2,0xaea47fd5e99aaffeb7a9216,0x100120111100,[.raw 2 0x37df55f 23 0xf35053405331431052f14240220021a06181413012b02]⟩,⟨2,0x12c458ca5db6874da74cfc5e,0x110121011001,[.raw 2 0x35ddd7d 16 0x137023501340231012b02240c013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15216.length) := [(0xcd2eff58e7d62fe732f9ea0,0,40),(0x222c4fe5d583050fe7351a1e,13,57),(0x9ab247cad127cd07da23f610,14,36),(0x3512b5cadc14b2d5fe3e3d94,14,46),(0x76ce70b8cd339ae9438d7de,14,47),(0x2c92da3933e6ac3917d7db8a,14,49),(0x5d2ff43b2037ca5c73e0412,15,51),(0x7da694cd0b2d66c7255cf0a,16,52),(0x3d606ca476b2c8184f470970,16,53),(0x184fcbae093c7fed462f42cc,16,54),(0x7e89e3aae2b36be8df4f45d2,16,55),(0x92e4dfdfad6899d197ad5fc,17,29),(0x6f30c4c76eb64eecb94685fc,17,34),(0x131707eb768ac2bb73c3a52ac,17,36),(0x5ddcc5bad598b18dda4cd3ce,17,46),(0xaad8a51a5e4bbc4863e5452,17,49),(0x2acef1bdb5b4fa15dff67ac2,18,47),(0x3cb268eab1eeb78035138e9a,18,58),(0x2c02d9a4444df7b140af77dc,22,24),(0xc3d7eebabc5ad4c0eb34561a,22,47),(0x372a184b702cb061d574707c,22,49),(0x2a27ae149bb5198a19dd9f9c,24,56),(0xf1089a59deb50d527c2c458,26,34),(0xd18865ea07f6d7c55f5c39ec,26,46),(0xcad37477dc8bf9f64bfb71e0,26,51),(0x43ed32d412e0a3f0cfc2f9a4,26,52),(0x476e812168b31658d423b5ce,26,56),(0x174c92f4891096f44f26bbd2,27,43),(0x29783f83034eccd93071c46,27,46),(0x347e3b0d2e57325c1a3fd9d4,28,29),(0x5fa701f715562e278f96ea7e,28,49),(0x9a5a38aff2ffe5da542b662,29,43),(0x3b5a371e8b196371b482866,29,47),(0x1bc8106292c909c294fd0daa,29,48),(0xb19d338ca441882a5db6b2e6,29,56),(0x36e08bd966c7c8b8cfe5f596,29,57),(0x77ccc7470b121e5c5f3cd4cc,31,36),(0x6451a32ce790d01502c491dc,31,46),(0x6c23972c31d4c5063bc12de2,31,51),(0xaa41adfd42bf79f58cd977a,31,58),(0x140d182fa87d8b3860d68080,32,32),(0x2cbcdd4a24c0136ec1c5722a,32,50),(0x2c890a5fea6837b2494888ca,33,46),(0xab3a5762e7f6b6ef4193452,33,55),(0x205a2418958a557ad57b8384,34,38),(0x1186d2f63ba70f721fdf58e7,38,49),(0x25db0acc9bbca0be4a0a0a7,38,50),(0x1599143ba02579f8813545f,39,46),(0xc47e9fc378050e460724629,39,47),(0x28448bd7d09d09634d54e88,39,53),(0x5abbe5ba07353fa5f75689a,39,58),(0xac0ec966405a5a29a9497b,40,40),(0x53ad754ff0a56827aba8e1c,40,43),(0x7df4ec7b745d0ab345fa1bf,40,50),(0x71f00a293567ac2f5341e6,40,53),(0x360bcdb064d52ff2ffee7c7,40,54),(0x1ac47ea544b44fb1d0fce7c,41,48),(0xea2a5c87aaec33a22d802a8,41,52),(0x133cea23a0b4a4f054acefaf,41,53),(0x5f216abd9e480c1ed4bcd82,41,54),(0xe9d485bb643f5a36d46b7bb,41,55),(0xb7ca4676b469c8c653df476,42,43),(0xa5dd25a0b234fa23458d0bf,42,50),(0x65c513a1514ceee3d7ca9ae,42,51),(0xb438daf8fb71aa8be2bdd4f8,43,43),(0x13386046d7e6de8e0d681aa6b,47,48),(0x3a10403c2e7863ba12d7fb5c,47,57),(0x3baa49cddaca8c5bd2a2893f,51,51),(0x2ce58a7f193d8482401550a4,55,55),(0x1293547dd8f8c83555b7521da,56,56),(0x1377898f3209f6184a635253,56,57),(0x8ecf05a100efecc25767ff6f,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 118
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t15216 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15216

namespace W113Vega13.C00.N15217
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15217
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15217.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2049a5fad4df68a183b2,0x110101012001,[.raw 2 0x35dddfd 6 0x13a02013802]⟩,⟨2,0x5e88881490c7ee6eb20,0x110102011001,[.raw 2 0x35dfd7d 10 0x13a020138012c012b06]⟩,⟨2,0x1a317b8f0dde84ec2754,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,0x12d3df4a30afe55fa4f0,0x1001010102110,[.raw 2 0x1f777d7 6 0x13802013a02]⟩,⟨2,0xd698567e29546cd683a,0x1001010121001,[.raw 2 0x1f7777d 25 0x13402053905380a370f2f052c0a2414220221061d02181415]⟩,⟨2,0x82d8693b10b7ab8b3d2,0x100102111100,[.raw 2 0x37df55f 10 0x13a0138012c06012b02]⟩,⟨2,0xef14f0c1b188dbbeb2e,0x120100111100,[.raw 2 0x37df55f 12 0x13701350131022208012b02]⟩,⟨2,0x51988232864d9f5f4a8,0x1001020111001,[.raw 2 0x1f7f57d 28 0x1340208812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0x118b4de5c0339d0273e,0x110121000110,[.raw 2 0x35ddfd7 28 0x8812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413013402]⟩,⟨2,0x12a76ea56523475938dc,0x1011010200111,[.raw 2 0x1d77fd5 17 0x5330a22021d0218021604150f0d013102]⟩,⟨2,0xf876ff5222a0102f58e,0x1000120111100,[.raw 2 0x1fdf55f 27 0x537053405330531052f1e240a23021a0818191301350131012b06]⟩,⟨2,0x4df3e2e069fdb7832e0,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,0x2390754f36592f34022,0x1211010000111,[.raw 2 0x1d77fd5 25 0x53905360a350a33052e0a22021d02180216040e1915013102]⟩,⟨2,0x77e36441f786809502c,0x111021000011,[.raw 2 0x357dff5 27 0x1350131012b060537053405330531052f1e240a23021a08181913]⟩,⟨2,0x10c93ddd759512e4312c,0x1201001010011,[.raw 2 0x1f7ddf5 12 0x13902013a0136012f022208]⟩,⟨2,0xb2e642f26c74aa2d86c,0x1210010000111,[.raw 2 0x1df7fd5 8 0x133020131020904]⟩,⟨2,0x37d2ef16ce71ed1ac8,0x210110101100,[.raw 2 0x3dd775f 12 0x13a0136012f022208013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15217.length) := [(0x82c1400fc25c554876c,13,57),(0x3791454562f128a3aa,15,50),(0x26746ba317b04276558,16,53),(0x17ab2b8e57e5e90e84ce,16,55),(0xb497961df4b3c32b55e,16,56),(0x42c6b37e46be68be4a30,17,34),(0x4c2605dcfdaffbb774d0,17,36),(0x3d9280eae3cc064f762,18,43),(0x4a25cb97922f95b43be0,18,47),(0xc14f6030f14e9957078,19,55),(0xe3f2d15ce21c4ff0318,20,44),(0x3ddd3829f3db3e95e5ea,20,56),(0xce63615fd515a88b7fa,20,57),(0x10ecf4a73fbd73004fac,21,29),(0x9feaab3812360525948,21,34),(0x1f055e86105a1411996e,22,47),(0x401544d57bdf52c6cf06,22,51),(0x17aad69cadc86880b538,24,34),(0x3eb2bca503fb0fd30908,24,36),(0x12b1db5026cf6afadffc,24,44),(0x116b9bcd797bdcf7456,24,50),(0x15b5e7a0c27ee365f95a,24,51),(0x6098ff18cf5ccfb5ac4,24,55),(0x7f603eea2f6c6b02640c,24,56),(0x36b1bd8c516d97cf6484,24,57),(0x36b8daba484e4c4b93b4,25,52),(0x233d16b03ec7a3c1469a,25,53),(0xa8b17118d67327a3f20,25,58),(0xa44181d857f5861c0480,26,34),(0x55015aad85ab00dc9e04,26,46),(0x2f60bc1ef0383fe5bfdc,26,49),(0x24d6c56d914c8afec5b8,26,51),(0x1166bf2ebb49c7673f90,27,34),(0x22ae26c2a498160f3de2,28,49),(0x1be4b470a082adc3d16,29,43),(0x34ffd4adae194d03b120,29,50),(0x707d467eaf35ed960160,29,54),(0x4bf645b1ce7f247bf312,29,56),(0x1af2518021142589a57e,29,57),(0x1d2485bcc62ba3c3bea0,31,47),(0x4a80ceed2fadd20f3958,31,51),(0x3b13fa16f884dbb5b04,31,55),(0x22c1d080eda8f4ea0cc,32,34),(0x26286942f307b61225f4,32,36),(0x1d77acb1e019224dcff6,32,49),(0xd7e85af46fde35946f4,32,50),(0x259ae44b4d3e377aa438,33,34),(0x189f5e34a4d865672a00,33,36),(0x8d9f1ed32e6042c3f2e,33,49),(0x4c1d3ab0cddfa4094ce,34,38),(0xb8b0859d1d9c2376b74,36,38),(0xc4db395d534abf666c2,36,55),(0xa33b0390c149050ff37,38,49),(0x2df510e4db894150b1f,38,50),(0x38d82d631097e288ae6,39,47),(0x512a54beaaa3f2602a5,39,53),(0x5284f73e016cc854f31,40,43),(0x8f3005a8ba7c854e555,40,52),(0x8539ac7f86e0308863b,41,50),(0x3c096eb4a913212c349,41,54),(0x19a48dbc8384b57c614,42,50),(0x178568dbe904e889668,42,53),(0x650d1231e108a439258a,43,43),(0x2603c6d789ee0dc597c3,44,50),(0x32df3d86b421dac30f88,44,54),(0x639af2ab2827190e033f,46,54),(0x4046a0b064ea0408c066,46,57),(0x33d2c0d8a3215598a873,47,48),(0x8f2ea6924ea389ff64ec,50,55),(0x42938334cbbbbe44ac3b,51,51),(0xddfcb3b4e59d471e303,51,55),(0x62789286f6b166afa854,54,55),(0xad2eff4bf526ed0feb74,56,56),(0xefd097fb651c4f677882,57,57),(0x9bb2f3edc09f430bac2e,58,58)]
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
theorem conclusion : AffineWireTree.Solves t15217 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15217

namespace W113Vega13.C00.N15222
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15222
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15222.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x546336a71856e112ad540,0x120101011000,[.raw 2 0x37ddd7f 17 0x13b0205330a22021d0218021604150f0d]⟩,⟨2,0xf92e0bd1bcb73041d2be,0x110101021000,[.raw 2 0x35ddf7f 21 0x13b020f330a2c0a22061d0a1a0419061804152311]⟩,⟨2,0x13de4b06bd7a09c8c3e94,0x210101011000,[.raw 2 0x3dddd7f 23 0x13b021937053619330532041a02180415021308112813]⟩,⟨2,0x37f2d5757b06959d564b6,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,0x9c585a6ea975f33e0510,0x1011010200111,[.raw 2 0x1d77fd5 17 0x5330a22021d0218021604150f0d013102]⟩,⟨2,0x594621019a6bbd56613c,0x100101211000,[.raw 2 0x37ddd7f 17 0x1310205330a22021d0218021604150f0d]⟩,⟨2,0x193274c5fe2fcbc51a078,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,0x1347c9e05ed5d79f9e1ec,0x110101002110,[.raw 2 0x35ddfd7 6 0x13802013402]⟩,⟨2,0x94b18abbf9978c7dbbfe,0x1001020111001,[.raw 2 0x1f7f57d 28 0x1340208812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0x14e277a3af35a07e7827c,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x95e69bfd6a8b222a74b4,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b02013b0222020206]⟩,⟨2,0x501bd2dfc976d163a6c6,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013802]⟩,⟨2,0x62a5662912615499a1a,0x100120111100,[.raw 2 0x37df55f 25 0xa3b0f370a330a310a2d0a2402210420021a0c181915012b02]⟩,⟨2,0x14a54584ba2ba7fa36dc8,0x120100111100,[.raw 2 0x37df55f 10 0x13b0222020206012b02]⟩,⟨2,0x379f8c10f4af31d3f37c,0x110201010011,[.raw 2 0x35fddf5 21 0xa3b053305320a240a220221041d04191411013602]⟩,⟨2,0xd922e38cf17e9f83392,0x110102001110,[.raw 2 0x35dff57 10 0x138020134012c012b06]⟩,⟨2,0xa15bfb11b80f190e5cf2,0x1210010000111,[.raw 2 0x1df7fd5 8 0x133020131020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15222.length) := [(0x45f4ff5a326d905feb1d0,1,17),(0x1179ac6c4279b6a106844,13,55),(0x1821af290c3b51e683d0,14,19),(0x1fb2749123e8af6231c4c,14,29),(0x2fab9373bdb8980a93684,14,36),(0x312490a0d7e8067d74ae8,14,46),(0xff4c7145b4f9659968fa,14,51),(0x3cbb82ddf34ac856c3a90,16,58),(0x1211cd449e9f6d23b3b78,17,19),(0x3abf5b7969a7d27a2a2f0,17,24),(0x2ad721c98c9240cc51694,17,29),(0x568bf8e47b164c0ce2d0c,17,51),(0xd09b36fdbc31f45f49ce,17,55),(0x2b7b19b952c12ddd9f0,18,24),(0x2a1a0033c7bd91bfd0164,18,25),(0x29f391040bb5b378f1db0,18,29),(0x10174eac76ad4b3fceeb88,18,34),(0x49827db2959fc76443bc2,18,46),(0x417584b5da969b083fda8,18,51),(0x5594c099f9597d9c34b4,19,26),(0x53a01573b2ae50c05a822,19,47),(0x160788d44ffebc68c63de,20,44),(0x25da3128e46cfe36f21c2,20,47),(0xd4bb4e7e8a414c8f1446,20,56),(0x192d6121afd3cd2aab808,21,36),(0x5a0eed68956a97879668,21,54),(0x33a612e7ff09dd086c3aa,21,55),(0xbba04195aa6ad1d1ab054,22,34),(0x185acdc3d0d57121ca78c,22,35),(0x2cbd631b2cd2ccac3cea2,22,54),(0x21f90243ab0042ba6d412,22,55),(0x1c59275ef6965c47740,24,31),(0xc56fc23139378483d3940,24,48),(0x1c418762257ffd419ebc6,24,54),(0xb876e8a7ac880524d610,26,26),(0x11661fea4c5e86b5c0ffa4,26,46),(0xbb096f4f7c18947f7ae0,26,51),(0xd9ac4b9987d13cb220f36,26,55),(0x24fbdbdbdf2624a51ca50,26,56),(0xc8d4e72836daed2419fc,28,55),(0x703c7a9c9cbef2f1e528,29,29),(0x4990b4f08aedcbd80cf9c,29,31),(0x58b69acc6c9aafacf3aaa,29,44),(0xff4d78b6daee1562d2ec,29,49),(0x394b2a581805668a88e5e,29,56),(0xe022c7ce8bf9b5e482af0,31,34),(0x160535fa93bce83735e7e,31,46),(0xc3476286eb7223c9e565c,31,51),(0x5ce437c202fbde6a445fc,32,34),(0x243e1494ccc20d778c428,32,36),(0x31d74391522a4bb18a802,32,49),(0x8af0635fe54c2c560f6c0,32,56),(0x40355e206fcbdc6df2ed0,33,56),(0x8a135048be067cd448ca,35,39),(0x10d222f8ad7961e428b66,36,38),(0x32bee24bfbdd6d6ca781,38,49),(0x6df1851173732ace8fe3,38,54),(0xa0f043ef780838328c3c,38,55),(0x3356ffe34f7fdfece516,39,44),(0x429bc936661d77dece6a,39,47),(0x5564fb777f82c0cc248d,39,51),(0x3879cc8619b4535fde0,40,43),(0x78568eaa1ca0a86b6ff5,40,54),(0x14f3c61eabc266b9d1a5b,40,59),(0x7605180489dad2d7ccfe,41,49),(0x698214dd17bb5e052725,41,59),(0x187ad8f81b9b309e32dea,42,43),(0x13bafab346ddc155af039,42,50),(0x10b125889656f4de96e03,42,54),(0x3046a118bb14db47dab7,42,59),(0x85f042c0fefe69368ef6e,43,43),(0xba5da8a723b9977de9e5d,44,44),(0x32d6f82261feff9f170a1,46,51),(0x47a4eea4769d201537d43,47,56),(0x7e3c553de0fc25fef4bd8,52,55)]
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
theorem conclusion : AffineWireTree.Solves t15222 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15222

namespace W113Vega13.C00.N15223
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15223
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15223.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x5eee3,0x110101011002,[.raw 2 0x35ddd7f 6 0x13902013b02]⟩,⟨2,0x26fed,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,57184,0x1011010200111,[.raw 2 0x1d77fd5 17 0x5330a22021d0218021604150f0d013102]⟩,⟨2,0x1b506,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,24189,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1badb,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,87436,0x100120111100,[.raw 2 0x37df55f 25 0xa390f370a330a310a2f0a2402210420021a0c181915012b02]⟩,⟨2,57382,0x1210010000111,[.raw 2 0x1df7fd5 8 0x133020131020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15223.length) := [(39281,0,0),(78570,0,1),(78812,0,2),(78384,0,3),(78650,0,4),(79162,0,5),(79052,0,6),(78482,0,7),(78878,0,8),(78701,0,9),(78590,0,10),(78713,0,11),(78682,0,12),(39509,1,1),(78900,1,2),(78544,1,3),(78855,1,4),(78968,1,5),(78870,1,6),(78372,1,7),(78571,1,8),(78684,1,9),(78454,1,10),(78867,1,11),(79086,1,12),(0x9db2f,1,44),(39328,2,2),(79092,2,3),(79003,2,4),(78514,2,5),(78618,2,6),(78860,2,7),(78700,2,8),(78716,2,9),(78690,2,10),(78764,2,11),(78404,2,12),(0xdfb48,2,55),(38642,3,3),(78204,3,4),(79768,3,5),(79490,3,6),(77864,3,7),(78853,3,8),(78797,3,9),(78456,3,10),(78878,3,11),(79758,3,12),(0x27a990,3,34),(0xd86dd,3,46),(39300,4,4),(78713,4,5),(78769,4,6),(78504,4,7),(78692,4,8),(78969,4,9),(78627,4,10),(78945,4,11),(79713,4,12),(0xf4fef,4,55),(39362,5,5),(78288,5,6),(79040,5,7),(78250,5,8),(78360,5,9),(79202,5,10),(78518,5,11),(78400,5,12),(39141,6,6),(79176,6,7),(78496,6,8),(78659,6,9),(79102,6,10),(78649,6,11),(78620,6,12),(39259,7,7),(79122,7,8),(79012,7,9),(78522,7,10),(78784,7,11),(79038,7,12),(39450,8,8),(78950,8,9),(78960,8,10),(78762,8,11),(78849,8,12),(39480,9,9),(78635,9,10),(78763,9,11),(78553,9,12),(39341,10,10),(78669,10,11),(78380,10,12),(39416,11,11),(78672,11,12),(38519,12,12),(0x27656,14,29),(32072,14,51),(43502,17,24),(59635,17,29),(71195,17,51),(0x3e325,18,24),(0x1a86b,18,29),(65059,18,46),(59153,18,51),(13319,22,47),(0x86430,23,34),(0x1a71d,24,33),(0x74eaf,24,34),(65183,24,35),(0x2909f,24,46),(0x19c17,24,49),(2883,24,52),(0x94ce7,24,56),(0x229eb,24,57),(26108,25,25),(0x42502,25,35),(0x3c697,25,51),(0x59bf6,26,46),(51913,29,31),(9799,29,45),(0xce055,29,49),(0x860b4,29,50),(0x39ac3,29,51),(0x3d619,29,54),(0x42736,29,55),(42308,29,56),(0x23175,29,59),(88446,31,34),(0xf5a3c,31,46),(0x84b9b,32,36),(0x54668,32,55),(0x929bd,34,47),(0x48295,34,48),(0x183511,34,54),(0x376b2c,34,56),(0xf5274,34,57),(0xf3172,34,58),(0x12a8db,35,55),(0x15da2c,36,43),(0x20b58,36,44),(89068,36,46),(0x31657,36,47),(0x1c8294,36,53),(0x11da1e,36,54),(0x11d6ce,36,57),(0x11bd1e,43,43),(0x3de44,43,47),(0x42b03,44,44),(0x4df9c,44,51),(0x57c15,44,56),(0x1144a9,44,59),(0x1f4502,46,49),(0x3a1f1,46,54),(0x30986,46,56),(0xe1576,47,50),(0x1ccfa1,47,54),(0x8ec6b,47,55),(0x127bfe,47,56),(0x18ea79,47,59),(0x7067a,51,51),(0x70ea7,51,52),(0x2eb13,51,55),(0x776ac,51,59),(0x2551c7,52,55),(0x1712ed,53,56),(9319,55,57),(0x76a2d,55,58),(0x1f087b,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(83273,![1,-4,-1,-1,-3,1,1,2,2,0,3,-1,-2]),(348,![10,-40,-12,-5,-30,10,5,17,18,0,28,-15,-19]),(1258,![9,8,-10,40,16,-20,-17,19,-5,-6,6,-4,-32]),(901,![8,11,-2,18,-13,40,2,-20,-27,-29,11,-8,-4]),(2279,![14,2,4,10,-18,-16,-20,12,-15,3,21,0,40])]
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
theorem conclusion : AffineWireTree.Solves t15223 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15223

namespace W113Vega13.C00.N15225
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15225
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15225.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x70647d0313166b3901e0,0x110201010001,[.raw 2 0x35fddfd 8 0x13b020136020104]⟩,⟨2,0x267d531b7b68e1d8ba80,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,0x2e51a9bd232cda20b50,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xef7da425728f78528a8,0x100120111100,[.raw 2 0x37df55f 25 0xa390f370a330a310a2f0a2402210420021a0c181915012b02]⟩,⟨2,0xca8586dc7ee34c22756,0x100101211100,[.raw 2 0x37ddd5f 10 0x12c020304012b022204]⟩,⟨2,0x29a9d82eeca64a8ee024,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,0x210160f269e3546d3b72,0x110102001110,[.raw 2 0x35dff57 10 0x138020134012c012b06]⟩,⟨2,0x12bffbfc5fad0a74499c,0x110101002110,[.raw 2 0x35ddfd7 6 0x13802013402]⟩,⟨2,0x14f0c1b29636fa25ca6,0x1011010200111,[.raw 2 0x1d77fd5 17 0x5330a22021d0218021604150f0d013102]⟩,⟨2,0x413d0a2c66f047c5104,0x1011010201111,[.raw 2 0x1d77f55 22 0x12a01290128012701261421141a461601af11013a02]⟩,⟨2,0x287eb7a9a76d969b8b34,0x100101211000,[.raw 2 0x37ddd7f 17 0x1310205330a22021d0218021604150f0d]⟩,⟨2,0x1f8aa2e0cd6122a0142c,0x1210010001111,[.raw 2 0x1df7f55 10 0x133020304013a020904]⟩,⟨2,0xf697fbbca7720aa5ee0,0x1011012001111,[.raw 2 0x1d77f55 10 0x12b0203020206013a02]⟩,⟨2,0x11a3471c831e876cdcd4,0x110201010011,[.raw 2 0x35fddf5 8 0x13b020104013602]⟩,⟨2,0x4425b89de4e0033117c,0x1210010000111,[.raw 2 0x1df7fd5 8 0x133020131020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15225.length) := [(0x568a5010b6b78b8e0c34,1,17),(0x34644d201d8bfa09e62a,13,55),(0x8ce086d0f29c2eb7b74,14,29),(0x6ad847614f47c494db20,14,36),(0x860bc7eb08faaca17ee,15,51),(0x53c98ee61b44cb862276,15,54),(0x32ebd426d4b23b16f1c6,15,56),(0x28e2468ee2c5ab317d18,17,24),(0x3ed899e7df72d409d584,17,26),(0x47b98efcb16235c50528,17,29),(0x58084180a04073f8c02a,17,46),(0x9960a8b9915b39563b96,17,51),(0x9e695095a0c8e5929ba8,17,58),(0xa3ea890c4c512e2de98,18,29),(0x9f238643b467fad48214,18,46),(0x463d27ec03adc0d3aaa,18,47),(0x262712e7059b0736d370,18,53),(0x3c9847c37c9e3bb66076,18,58),(0x5fe78d75d99a42bb36a8,18,59),(0xa6764e72ca3f4ea4b8e4,19,47),(0x122bbb789a48f6c76564,20,22),(0x19d29a311be137df839c,20,47),(0x6fd2b033f91020a8a20,20,54),(0xb51e794619705ba52404,21,34),(0x2dcbb24de196c7ec7294,21,36),(0x91247ead4d3903a7420,22,22),(0x2487fb09cd0e165b6ec,22,24),(0x30bd183227ee704f8f8,22,32),(0x11e338dd9049bd01c2a8,22,34),(0x784947d02153596d3e70,22,59),(0x39552d6321b270814e68,23,35),(0x259682afd5dd612361dc,23,47),(0xc3d1858f4b67ed94e12,23,51),(0x660026b7f97f0b0ab9e6,23,58),(0x1a3e9b44e410612d24e,24,39),(0x4a5e9feed09e20d3428,24,42),(0x21c00caff896e8686800,24,51),(0x45ce82b6e7dffd9dc3e0,24,54),(0x16a3ec2821f9fc161bb0,25,29),(0x1a8997b2559a162406e6,25,43),(0x367f1ea09e56c8febdca,25,46),(0x1bba523b6fa5d49372e8,25,58),(0x45619c7e206ded642ed0,26,26),(0x1468437aa24dce103184,26,29),(0x104fcdda60e7f4795079e,26,46),(0x1a52dfe3ed546c7b23d2,26,47),(0x4e9e2067374944320986,26,51),(0x74880b3c25beba2f1a6a,26,55),(0x6fcc0923e221cc826ca0,26,58),(0x674f3e14653ec86e69e4,29,44),(0xd588c79f87060e12e0ce,29,50),(0x7e1a6d31a60aa7071dc4,29,54),(0x6c533a24d74fe2382836,29,55),(0xb24bf32927bd100ebc7a,31,46),(0x6091dc3df038058a960e,31,47),(0x830f9cb05b8b0b1207ec,31,51),(0x2b8f82ff72f1cd9fab2c,31,53),(0x1a7dc6f435adbdf08a54,31,59),(0x898b1e354ae54eb895fc,32,36),(0x2ce4c67d671084bdabf4,32,54),(0xb43504d4d8378e5028da,32,55),(0x406b035c2960e3f28e38,32,56),(0x20f947fb8391827f2426,33,51),(0x7f997c389efbfce2490,35,40),(0x40a6a1ed9d40dd54966,36,38),(0xe70fcb1dd48a411ab3c,38,54),(0x373cb5302e6259cf5ce,38,55),(0x2fa1707836823ea0f086,38,56),(0x13357baaf3da89243bc,39,56),(0x205f6c88c9146496f959,40,52),(0xd1d85b31ee6d957e05d,42,43),(0xc5ab374f521b0d9df4,42,59),(0xc90ea69c274e109128fa,43,43),(0x9bc0839c8e5e52c9b65a,51,51),(0x82150e6af69a056a6d27,52,53),(0xba59ef140a14efbbefb,52,55),(0x258932fb56c0fdc65ee26,59,59)]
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
theorem conclusion : AffineWireTree.Solves t15225 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15225

namespace W113Vega13.C00.N15226
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15226
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15226.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x152d23fb0b69a1c1b88,0x110102011001,[.raw 2 0x35dfd7d 10 0x13902013b012c012b06]⟩,⟨2,0x16c8d398bfd9958809c,0x110101012001,[.raw 2 0x35dddfd 6 0x13902013b02]⟩,⟨2,0xb29f11dc4b9b4ec886,0x1001010102110,[.raw 2 0x1f777d7 6 0x13b02013902]⟩,⟨2,0x2c4d54d1cd660df3f32,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,0x1a17827134a35723016,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,0xc706d1f12eff0f255e,0x110101002110,[.raw 2 0x35ddfd7 6 0x13802013402]⟩,⟨2,0x1bfb5cb8ccf5c72c5c4,0x1001010201110,[.raw 2 0x1f77f57 19 0x13b020f3a143905331422021d02180615140f]⟩,⟨2,0xa74e63c700077ad47c,0x1001010201111,[.raw 2 0x1f77f55 10 0x13b020004013a020a04]⟩,⟨2,0x6e2da440b2720b6d54,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013102]⟩,⟨2,0x9e62158e92ca6ab31c,0x1011012001111,[.raw 2 0x1d77f55 10 0x12b0203020206013a02]⟩,⟨2,0xc07fa5ae2cc979814a,0x1011010200111,[.raw 2 0x1d77fd5 17 0x5330a22021d0218021604150f0d013102]⟩,⟨2,0x4c27376092302b9858,0x1001020111001,[.raw 2 0x1f7f57d 28 0x1340208812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0x11864d7aff111e18fe2,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x16427f2e0de16d120d4,0x100101211100,[.raw 2 0x37ddd5f 10 0x12c020304012b022204]⟩,⟨2,0xa1c14f0c68e7b5758a,0x100120111100,[.raw 2 0x37df55f 25 0xa390f370a330a310a2f0a2402210420021a0c181915012b02]⟩,⟨2,0xbd936b3f31f2c94a0c,0x110121010001,[.raw 2 0x35dddfd 29 0x143a14390a350a340533052f0a2d0f2b1424021d08180a0a1919013b02]⟩,⟨2,0x14e9267e92c4dddcd92,0x1210010000111,[.raw 2 0x1df7fd5 8 0x133020131020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15226.length) := [(0x9cdf12cfb99eaffae54,10,54),(0x74305cb01ee3aeb88,13,56),(0x1f34b3201c387c0fd60,14,29),(0xdfb0960f8a85b7ce060,14,36),(0x450664bdd1c0d603c10,14,51),(0x25b0fd8ed17d5a8ef4c,16,24),(0x84cd4db289e9aa5d50,16,47),(0x818420ce2da8bf9f44,16,53),(0x2dffbf61e09b516b32c,17,29),(0x88bbbebbff8194e45a,17,46),(0xb3f83e0e88a8525f402,17,51),(0xce3381fed1d82dae2a4,17,58),(0x4e626af1029ba622abe,17,59),(0x1dbf304b32b1ee71368,18,24),(0xfa78cadabaaae92df0,18,29),(0x529adf75864342c2544,18,46),(0x27f9935e6435f4ab350,18,47),(0x2647ae082d453cc790c,18,52),(0x1ebbca0c59fd528e9a0,19,24),(0x28acab564619a1531b0,20,24),(0x33b8b2b73cac2d732aa,20,47),(0xb482070c187abb58be,20,53),(0xe3d0d93333bd1700f4,21,34),(0xf6bc2ae910fde4ebb8,21,36),(0x3cb7fb87dc1a6a86dd4,21,58),(0x139edef16e38d971494,22,22),(0x4969c095c62470bd1c,22,32),(0xaef3c900a605c2a6664,22,34),(0x242b6bd5eed4acd3ed6,22,47),(0xd3e17734981ccc8eb6,22,51),(0x17ec70106a3ec963168,23,53),(0x366b9ce7a78d4ae0bc,24,42),(0x7d5788d198e92d8fe6a,24,50),(0xddc68a4279fd19a1b6,24,54),(0x2454687a47ae2de222e,24,55),(0x66eac03ebfd83fc7bdc,24,56),(0xbcbf9c7384414bbd86,24,59),(0x1e56347851a39d28ed0,25,29),(0x7b4f4dc9b2b5230500,26,29),(0x79b5f360ce7a9937e2c,26,46),(0x52d83c05007518e7b4a,26,51),(0x452df97f8c664f914b4,26,58),(0xbd4f3ad6a5d0865c646,26,59),(0x3de331bc9883f94c66a,27,58),(0x5353725055e99846a82,28,58),(0x1aa5fd6dea512cb0788,29,29),(0x6de57a521328970e4be,29,50),(0x5252c17e2bd8144cdfe,29,59),(0x613410f5d8ed58f6698,31,46),(0x5f718550f99e1200842,31,51),(0x202b61b3e96ffba01bc,32,34),(0x29c06c31f518dd68e98,32,36),(0x3c628d543177c8002d4,32,49),(0x7d1a503ace7b8339c0c,32,54),(0xf4f90187038ff81844,32,55),(0x13c58e90aabab579b2c,32,56),(0x95380b0a29952ac1e46,32,57),(0x97ae960afe3bcf5436c,33,51),(0x230b64ff8207fee7660,33,58),(0x317036c1249449fda2,34,38),(0x168244452d46ff2f87e,35,55),(0x2384dbcde48d84f49f,38,54),(0x3e8f857ebe3c71e928,39,47),(0x19b9a9a255acc08ff4,39,53),(0x33084b50da0389007a,40,43),(0xbf88bb92acfdb3f970,40,57),(0x12fd212a40a54a5eec2,42,43),(0x66e5c4b741c3f64faf,42,51),(0x2c104ab10ff0cb0504,42,53),(0x44ac33631b36892c30f,43,43),(0x3431ccc35b28d876e74,46,48),(0xb702802a82f23f04c8b,46,59),(0x7275b5c7a43a546624a,47,48),(0x182c6fab23c7c9c79633,52,52),(0x7311965f6943dbea8b9,53,55)]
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
theorem conclusion : AffineWireTree.Solves t15226 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15226

namespace W113Vega13.C00.N15227
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15227
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15227.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x664ff8358fde12,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,0x1d9102800569a8,0x110101002110,[.raw 2 0x35ddfd7 6 0x13802013402]⟩,⟨2,0x5dfe49c50986e8,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,0x23b47045f010fc,0x1001020111001,[.raw 2 0x1f7f57d 28 0x1340208812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0x37cca9fc4071a0,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013802]⟩,⟨2,0x8b681d6de791a4,0x1001010200110,[.raw 2 0x1f77fd7 23 0x13902053405330531052b14240a2302210220061c1413]⟩,⟨2,0x14fc6197810b8,0x1001010200111,[.raw 2 0x1f77fd5 12 0x13901340132060131020a04]⟩,⟨2,0x138cfad779b572,0x1011010200111,[.raw 2 0x1d77fd5 17 0x5330a22021d0218021604150f0d013102]⟩,⟨2,0x2314deaa2e1c3c,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013102]⟩,⟨2,0x2df088a79836a0,0x110101211001,[.raw 2 0x35ddd7d 23 0x53405330531052b14240a2302210220061c1413013902]⟩,⟨2,0x263e4c36cf79f8,0x1211010000111,[.raw 2 0x1d77fd5 23 0x5390a350a33052e021d021802160212020e1413013102]⟩,⟨2,0x234c4c12ec5f3a,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201380134012c06]⟩,⟨2,0x3cf80a17e0b1e4,0x100120111100,[.raw 2 0x37df55f 25 0x5370535053405330a31052f0a240221022006180f15012b02]⟩,⟨2,0x4667872ede09e8,0x1210010000111,[.raw 2 0x1df7fd5 8 0x133020131020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15227.length) := [(0xc8cc68a54e478,3,22),(0x1fa3fbc2fd1c94,14,29),(0x434f8c87d5091ec,14,36),(0x12839182ff4ad18,14,51),(0x83a87156e4ffea,14,55),(0xcf4130efe4e7c,15,46),(0x2b81c85ed900d4,17,29),(0x153cb01617915e4,17,46),(0x133d52ebdeb4ce,17,47),(0x129872e562e0b4,17,49),(0x6b760d1d166ee2,17,55),(0x13607f6012d5c68,17,57),(0x6b7dfd9106ffbc,18,29),(0x200b4341adf980,18,46),(0x24dd0c5930d650,18,47),(0x44799f1fc01706,18,51),(0x146ca6f51a5be82,18,52),(0x266e430416bbb0,20,22),(0x856d4305dfe98,20,24),(0x1905e8f01774fc,21,29),(0xa427dd8b5a42c,22,29),(0x62bcda801873a4,22,34),(0x1f29d33d774a2b0,22,36),(0x17f560d812a5e8,22,46),(0x324b62929b9afe8,22,47),(0x334aa0ad3621302,22,52),(0x95a12e835790c,23,46),(0x2af0583cc2a0ec0,24,34),(0x4884173a0bca84,24,46),(0x29cdcb66c37bfc4,24,50),(0x150e150e35f49b8,24,51),(0xd15bd7ad81b28c,24,54),(0x5e3ba8d1d9968a,24,55),(0x648deea18ab826,24,56),(0xa1c9b6909f8e7e,24,57),(0x3328f1e3bfdc14,25,53),(0x2ec84bbd619cb4,26,26),(0x683ffda925cab0,26,29),(0x297aadfddda6374,26,46),(0xaf73c98cd5ac86,26,56),(0x36ca2bda24e853c,26,57),(0x5a18bbec4a44,27,29),(0x9c10c20679a588,28,32),(0x65ed468a59cf62,28,53),(0x5e808fdcd0d86,29,48),(0x4eafbf53c69cea,29,50),(0x3cb8d9401de458,29,53),(0x47ceb15e9a48e2,29,54),(0x2ca3842037b0c6,30,53),(0x16a8876c4c4a96c,31,46),(0x212f1a9ff03fde,31,53),(0xfb5205fa8f6f0,32,32),(0x2ba87b726c88b5c,32,36),(0x58d28a012e94b8,32,46),(0x6e64ff3f28aae8,32,49),(0x2278347e6cbf1c,33,33),(0xd2de714f382da0,33,34),(0x126bf050a9c15b2,33,51),(0xe52c10258fc388,36,50),(0x4f59d2e598bd64c,36,54),(0x16fd917f24822,38,46),(0x413fccacc20e9,40,43),(0x648f449d1d060,40,53),(0x1002b3701b3d4e,40,54),(0xa9e7b49fdd458,41,53),(0x2122ed94c4e85e,42,43),(0x1c3295ad02cafb0,43,43),(0x750ed9c52aec7a,43,54),(0x126e0cd8fee9057,47,54),(0x1835f47988e05da,47,56),(0x726329d3992933,49,53),(0x1fd3b3de51dc18c,50,51),(0xf7c180aaa68daa,51,51),(0x45f88cfddac13ba,52,52),(0xbf17ff6905187a,53,55),(0x287496af96775,56,56),(0x3ed2dee4cea9b9d,56,57),(0x90784182e41b33,57,57)]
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
theorem conclusion : AffineWireTree.Solves t15227 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15227

namespace W113Vega13.C00.N15229
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15229
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15229.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x9f1c7d61076969a4,0x110101001112,[.raw 2 0x35ddf57 6 0x13002013802]⟩,⟨2,0xb211b18bb28260e0,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,0x1c9d29fbd0245a9f6,0x110201010001,[.raw 2 0x35fddfd 8 0x139020136020104]⟩,⟨2,0x590d84402f1af1d6,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x64e65ebcfe5fcf7c,0x1011010200111,[.raw 2 0x1d77fd5 17 0x5330a22021d0218021604150f0d013102]⟩,⟨2,0x6d329694a297d6e,0x100101211000,[.raw 2 0x37ddd7f 17 0x1310205330a22021d0218021604150f0d]⟩,⟨2,0x56d46dcbd8c2664a,0x1001020110001,[.raw 2 0x1f7f5fd 27 0x138021931372f192e0127201f0a1d081a0c180a140a030a016e17]⟩,⟨2,0x9615522c338190c2,0x1210010000111,[.raw 2 0x1df7fd5 8 0x133020131020904]⟩,⟨2,0xec528d61bab9960,0x1211010000111,[.raw 2 0x1d77fd5 8 0x133020904013102]⟩,⟨2,0x1af05f3942e300c4,0x110201010011,[.raw 2 0x35fddf5 8 0x139020104013602]⟩,⟨2,0x1a458dcc2566aa68,0x201101111000,[.raw 2 0x3f5d57f 8 0x131020904013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15229.length) := [(0x84766809d31bd1668,1,17),(0x3707c2000c16193e8,1,26),(0x1bd73986944596b40,3,22),(0x19f22aa8ce76a586a,14,49),(0x19f98d4395a48c99c,14,51),(0x4676e1aa6bcbe0f8,14,55),(0x26e664a9e35b2c2e,16,50),(0x18b84801242e6ff8,17,17),(0xaf6c33a9c7a4d434,17,24),(0x87b86967d85adc38,17,29),(0x6f5ae56f9836277c,17,55),(0x16fb1970f23b770dc,18,46),(0xd369a638e4f62952,18,57),(0x92deab3f724ff00,19,44),(0x22cbf67bc35e50762,19,47),(0x44d8a99462c0dd38,20,20),(0x40764ed8de3adae98,20,47),(0x2b99533f81833a578,20,50),(0x1bd0987992644b902,20,54),(0x7d710a68eb29efa8,21,36),(0x94c4b303a6ffc056,21,46),(0x111888f9354d8db44,22,22),(0x417fdf2e9b3f6c04,22,29),(0x23619497a15ad0654,22,49),(0x88282d9bed0f3f2c,22,57),(0x687edc01c685adc8,23,46),(0x7f86a3e456f9888e,23,51),(0xafee0dfd288b684,24,39),(0x7b6a6ae32f4ee82e,24,47),(0x16bfc3d2e92d59442,24,51),(0x259ecf52ebe192fa,24,54),(0x6be1974a60e80c60,25,25),(0x5d1ee220e511a1b0,25,29),(0xd37e75865a89e68c,25,46),(0x15ed374c00c4ed238,25,51),(0x1d8466374b71136b8,26,46),(0x3ad225394e85025a,26,47),(0x14a7d3c2acfa5d3a,26,51),(0x122fa9584cb031976,26,55),(0x3afd3e71bb18874e,28,55),(0xe64893744bb3e9a8,29,35),(0x7a05412a4cad31da,29,43),(0xdbd5bee29e7f3504,29,48),(0xbf0d1d4cf52a3e2a,29,50),(0x1c359eade80bf172a,29,54),(0x1b38b328a60cd1f56,29,55),(0x5e0ec9ffa31651dc,31,35),(0xf61dec933ef3721c,31,46),(0x1e4b9eead0ee31832,31,47),(0xa5fd421d67b8e344,32,48),(0x24d385b2f16cad0c8,32,49),(0x1d479a300644f8d9e,32,50),(0x21804dbb9e3229074,32,54),(0x266d54d0fb44cde4e,32,55),(0xbcd79cadd3e5f8e6,33,51),(0x4bd4434013ef3d94,33,55),(0x4c928ee2ee7d84320,34,43),(0x5ba353b3397d1092,34,48),(0x8f4838aa54f95100,35,36),(0x5233ef68870ed728,36,47),(0x3f7375e7de1e561,38,55),(0x49f8b4755652d9c,39,50),(0x256e045c29a5d5fd,39,54),(0x58e233855adde53f9,43,43),(0x4e80a4a5e31005fc5,43,55),(0xcecb1f5e29f436c5,43,56),(0x622353c0d8efcd507,43,57),(0x17a81e954f861b4b5,44,50),(0x1ff5d917da8d672,44,51),(0x174887c97b9616ed2,45,51),(0x63ffe66af177282b7,46,48),(0x552abaae0ee3bb4e7,46,54),(0x59149f5a8420bbdcb,48,53),(0x73312110f470a6154,48,57),(0x2dcbaf6abe6fa78c3,49,56),(0x3c81ad52a1198c2f3,51,51),(0xdd4641488834ca7,52,52),(0x51eb6a5948bc3e426,52,55),(0x352d19ea4b3db6e3d,52,57),(0x14a04e09d3e946770,56,56),(0x3decf5413c2a4a7c8,57,57)]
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
theorem conclusion : AffineWireTree.Solves t15229 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15229

namespace W113Vega13.C00.N15230
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15230
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15230.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,57133,0x1001010201110,[.raw 2 0x1f77f57 25 0x139020f3805330a320a310a2b0a240a220620021d021c1415]⟩,⟨2,45277,0x1001010200111,[.raw 2 0x1f77fd5 12 0x13901380132060131020a04]⟩,⟨2,0x27cb2,0x1011010200111,[.raw 2 0x1d77fd5 17 0x5330a22021d0218021604150f0d013102]⟩,⟨2,0x3f6b6,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,77763,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,957,0x1001020110001,[.raw 2 0x1f7f5fd 19 0x138020539052f052e041f021e021d02180f0f]⟩,⟨2,70657,0x110101001112,[.raw 2 0x35ddf57 6 0x13002013802]⟩,⟨2,40614,0x1211010000111,[.raw 2 0x1d77fd5 25 0x539053805360a350f33052e041d02160211020e1915013102]⟩,⟨2,0x22d09,0x110101210001,[.raw 2 0x35dddfd 25 0xf3805330a320a310a2b0a240a220620021d021c1415013902]⟩,⟨2,1267,0x100120111100,[.raw 2 0x37df55f 23 0x538053505330f31052f0a220221021f06180f13012b02]⟩,⟨2,39552,0x2110101010001,[.raw 2 0x35dddfd 10 0x1380132012e06013902]⟩,⟨2,0x18c2a,0x1210010000111,[.raw 2 0x1df7fd5 8 0x133020131020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15230.length) := [(39994,0,0),(79997,0,1),(80015,0,2),(79998,0,3),(79959,0,4),(80006,0,5),(80006,0,6),(79968,0,7),(79997,0,8),(79988,0,9),(80015,0,10),(80009,0,11),(79953,0,12),(0x1a1743,0,46),(40007,1,1),(79998,1,2),(79973,1,3),(79988,1,4),(79979,1,5),(79985,1,6),(79961,1,7),(79992,1,8),(79981,1,9),(79964,1,10),(79984,1,11),(79954,1,12),(39999,2,2),(79979,2,3),(79996,2,4),(79990,2,5),(79996,2,6),(79975,2,7),(79958,2,8),(79969,2,9),(79966,2,10),(79972,2,11),(79974,2,12),(0x4f7558,2,36),(0x4de07,2,55),(39967,3,3),(79985,3,4),(79981,3,5),(79989,3,6),(80020,3,7),(79966,3,8),(80001,3,9),(79973,3,10),(79955,3,11),(80019,3,12),(0x56880,3,34),(0x1fdad8,3,51),(39975,4,4),(79954,4,5),(80022,4,6),(80029,4,7),(80029,4,8),(79988,4,9),(79982,4,10),(80018,4,11),(80010,4,12),(39984,5,5),(79998,5,6),(80012,5,7),(79975,5,8),(79981,5,9),(79997,5,10),(79993,5,11),(80015,5,12),(39984,6,6),(79996,6,7),(79980,6,8),(79990,6,9),(79995,6,10),(79979,6,11),(79993,6,12),(39974,7,7),(80003,7,8),(79986,7,9),(79981,7,10),(79993,7,11),(79955,7,12),(39984,8,8),(79984,8,9),(79990,8,10),(79990,8,11),(79996,8,12),(39990,9,9),(79997,9,10),(79997,9,11),(79985,9,12),(39997,10,10),(79994,10,11),(79972,10,12),(39991,11,11),(79992,11,12),(39995,12,12),(0xccbbd,14,36),(9162,14,47),(58676,17,29),(84848,17,47),(68524,21,47),(0xd49ac,22,36),(82606,22,47),(0x988b7,22,56),(0xdc0e3,24,34),(0x188fe,24,43),(18329,24,46),(0x7562d,24,50),(0x2d4a1,24,51),(0x2c78e,24,55),(0xbadaa,24,57),(0x34150,28,49),(31147,29,29),(2318,29,35),(0xffab4,29,43),(0x260d5,29,44),(0x275f7,29,47),(0x105c33,29,50),(0x6a238,29,54),(0xbb38c,31,46),(0x19185,31,56),(0x4c39e,32,46),(0x2c00d,32,47),(0xa184b,33,34),(0x3c7f2,33,51),(64909,33,55),(0xf98a5,34,53),(0x2b021,35,47),(0x9bb6d,35,53),(0x1f174b,35,56),(0x1673ea,36,43),(74049,36,48),(0x10d937,36,50),(0x208eb2,36,54),(28568,39,56),(23487,40,56),(0x8822e,43,43),(0x1f3c80,43,51),(0xd9c33,43,52),(0x6e14d,43,53),(0x9f946,43,56),(0xfce36,43,57),(0x121e1c,44,46),(0x65cc9,46,48),(66453,46,49),(0x138736,46,50),(0x5ce3e,46,53),(0x652c6,46,54),(86988,46,55),(0x215810,47,50),(0x2c114,47,53),(0x12aac3,47,54),(0xf0078,47,56),(0xd21b1,48,56),(0x51651,49,54),(0x188b0d,49,56),(0x8e962,50,52),(0x1c3bf1,50,53),(0x37f2a0,50,56),(0x69d25,51,51),(0x49907,51,57),(0xa9c1a,53,55),(0x319a5,54,56),(44919,54,57),(0x20a02,55,56),(0x768d0,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2a7c1,![1,-3,-2,2,-2,1,0,2,0,0,4,-1,-3]),(53726,![1,3,0,4,3,0,-3,-1,-4,-1,1,0,-1]),(20217,![1,-1,-1,2,-2,0,2,3,-2,-2,-4,3,0]),(0x8f828,![1,-3,-4,-1,4,1,-2,1,-1,3,-2,-1,3])]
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
theorem conclusion : AffineWireTree.Solves t15230 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15230

namespace W113Vega13.C00.N15233
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15233
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15233.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x49427,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,0x1edca,0x100101211000,[.raw 2 0x37ddd7f 17 0x1310205330a22021d0218021604150f0d]⟩,⟨2,26949,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,7594,0x1011010200111,[.raw 2 0x1d77fd5 17 0x5330a22021d0218021604150f0d013102]⟩,⟨2,49683,0x1001010121001,[.raw 2 0x1f7777d 23 0x134020537053505320a2f052c041d021a021802160a13]⟩,⟨2,0x2318f,0x1001020111001,[.raw 2 0x1f7f57d 28 0x1340208812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,79718,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,0x28060,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020135020904]⟩,⟨2,35437,0x200101111000,[.raw 2 0x3fdd57f 8 0x131020133020904]⟩,⟨2,30102,0x1001102111001,[.raw 2 0x1f5f57d 12 0x13501340132020908012f02]⟩,⟨2,2321,0x1211010000111,[.raw 2 0x1d77fd5 8 0x133020904013102]⟩,⟨2,34021,0x1210010000111,[.raw 2 0x1df7fd5 8 0x133020131020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15233.length) := [(23729,0,0),(44605,0,1),(46119,0,2),(44215,0,3),(44521,0,4),(44707,0,5),(46661,0,6),(45973,0,7),(48364,0,8),(45503,0,9),(45250,0,10),(46921,0,11),(46079,0,12),(0xc8415,0,29),(22772,1,1),(0x39a89b,1,2),(44469,1,3),(44946,1,4),(45889,1,5),(45424,1,6),(45319,1,7),(47359,1,8),(0x1e5386,1,9),(46407,1,10),(45332,1,11),(46623,1,12),(0x5caa84,1,35),(23685,2,2),(47087,2,3),(45465,2,4),(45404,2,5),(44861,2,6),(45676,2,7),(45512,2,8),(45015,2,9),(46044,2,10),(45280,2,11),(46412,2,12),(0x4baf95,2,34),(0xd9a25,2,54),(22441,3,3),(44027,3,4),(46197,3,5),(45841,3,6),(46698,3,7),(46993,3,8),(46095,3,9),(45898,3,10),(46325,3,11),(46481,3,12),(0x3a1dd,3,19),(0x64643,3,25),(0x501403,3,34),(0x126b74,3,49),(0x2d04a,3,55),(22932,4,4),(46353,4,5),(46323,4,6),(45206,4,7),(46636,4,8),(47443,4,9),(46238,4,10),(45877,4,11),(45826,4,12),(23272,5,5),(45701,5,6),(45963,5,7),(44792,5,8),(46184,5,9),(46104,5,10),(45516,5,11),(45581,5,12),(23200,6,6),(45970,6,7),(45381,6,8),(45549,6,9),(45059,6,10),(46597,6,11),(45620,6,12),(23537,7,7),(45392,7,8),(44773,7,9),(45538,7,10),(46341,7,11),(45582,7,12),(22913,8,8),(44742,8,9),(45992,8,10),(44938,8,11),(45336,8,12),(23412,9,9),(46317,9,10),(44838,9,11),(45551,9,12),(81494,9,20),(0x177235,9,24),(0xc289b,9,29),(0x35350e,9,34),(0x1d2376,9,47),(0x45a874,9,53),(23481,10,10),(44312,10,11),(45496,10,12),(23768,11,11),(46033,11,12),(23158,12,12),(0x42e9d,14,29),(0x289f0,14,54),(57811,16,55),(0x204d6,17,29),(72294,17,55),(29000,18,47),(0x58ed5,18,55),(92899,19,53),(0x4b445,20,55),(0x36f65,21,55),(0x2bb5a,22,24),(0x1c3a1,22,25),(0x425fd,22,34),(0x35193,22,47),(99127,23,55),(0x97f63,24,34),(0x3ba04,24,35),(1154,24,39),(0xe35f2,24,47),(0x167cd6,24,50),(0x80b97,25,35),(17193,25,53),(0x4bf4b,26,55),(5097,27,50),(16049,29,29),(36190,29,33),(0x118c53,29,35),(46232,29,43),(46523,29,48),(0x4c139,29,50),(40007,30,55),(0x395ab,31,43),(50918,31,55),(0xf742b,32,34),(4967,32,39),(0x1a047,32,55),(0x8d0cc,33,55),(0x1e09a6,34,43),(0x7d520,35,52),(0x90ce7,35,54),(0xe1569,36,43),(55209,39,50),(0xe8f2e,43,43),(0x71b8f,43,47),(0xc1668,43,49),(0xf0aab,43,52),(31810,43,54),(0x1e4920,47,48),(0x16b1d5,47,50),(0x30a0e,47,53),(0x80f29,49,49),(0x9e087,49,53),(0x1bb1f6,50,50),(0xa344c,52,54),(0x920aa,53,53),(0x29b43,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(29446,![0,2,3,-1,1,-1,1,-4,-2,2,-3,3,4]),(104,![4,-23,-26,8,-9,9,-5,39,19,-20,32,-32,-40]),(688,![30,34,-16,40,30,-6,-7,-6,-37,-22,-2,-10,-12]),(265,![40,-19,-4,4,-19,-18,18,20,10,-32,-30,37,3]),(699,![24,25,40,6,-20,-22,-22,-9,34,-13,15,-24,11]),(1271,![40,2,-35,-36,29,-16,14,-30,30,26,1,-10,-12])]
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
theorem conclusion : AffineWireTree.Solves t15233 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15233

namespace W113Vega13.C00.N15235
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15235
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15235.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x48109,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,80390,0x100101211000,[.raw 2 0x37ddd7f 17 0x1310205330a22021d0218021604150f0d]⟩,⟨2,0x23fea,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,0x1b39a,0x100102111100,[.raw 2 0x37df55f 8 0x131020204012b02]⟩,⟨2,50886,0x1001020111001,[.raw 2 0x1f7f57d 32 0x1340202933802933508812f162a03290390241e216e1f01be1d01dc180a9415]⟩,⟨2,89978,0x1011010200111,[.raw 2 0x1d77fd5 17 0x5330a22021d0218021604150f0d013102]⟩,⟨2,80719,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020135020904]⟩,⟨2,0x21b63,0x1210010000111,[.raw 2 0x1df7fd5 8 0x133020131020904]⟩,⟨2,5819,0x100120111100,[.raw 2 0x37df55f 10 0x1380134012c06012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15235.length) := [(3963,0,0),(5128,0,1),(4402,0,2),(6794,0,3),(5439,0,4),(4812,0,5),(6240,0,6),(6605,0,7),(6019,0,8),(4964,0,9),(6956,0,10),(7007,0,11),(4918,0,12),(27871,0,29),(0x84f75,0,54),(3531,1,1),(6107,1,2),(5801,1,3),(7135,1,4),(6219,1,5),(6254,1,6),(4650,1,7),(5071,1,8),(6592,1,9),(5312,1,10),(6351,1,11),(6485,1,12),(3829,2,2),(5294,2,3),(5833,2,4),(6879,2,5),(6078,2,6),(5026,2,7),(6486,2,8),(6583,2,9),(4424,2,10),(5095,2,11),(8521,2,12),(0x88ef8,2,29),(0xafa1ff,2,34),(0xa8f9e,2,53),(0x3218fd,2,54),(4208,3,3),(5859,3,4),(6312,3,5),(5019,3,6),(6776,3,7),(4404,3,8),(5163,3,9),(6002,3,10),(5875,3,11),(5963,3,12),(0x82b64,3,34),(3791,4,4),(5838,4,5),(5855,4,6),(4672,4,7),(5721,4,8),(6737,4,9),(6199,4,10),(6170,4,11),(4897,4,12),(3138,5,5),(5319,5,6),(6798,5,7),(5368,5,8),(5551,5,9),(6278,5,10),(5258,5,11),(6139,5,12),(3244,6,6),(5484,6,7),(6626,6,8),(6043,6,9),(6191,6,10),(6441,6,11),(5605,6,12),(4179,7,7),(5079,7,8),(5444,7,9),(6117,7,10),(5108,7,11),(5943,7,12),(4082,8,8),(6134,8,9),(5910,8,10),(6887,8,11),(5600,8,12),(3376,9,9),(6066,9,10),(6321,9,11),(5563,9,12),(0x2adbc,9,24),(81760,9,44),(0x15c544,9,47),(0x191e6c,9,53),(3118,10,10),(5883,10,11),(5104,10,12),(2711,11,11),(6623,11,12),(3593,12,12),(0x38f8a,14,29),(0x45593,14,53),(0x42819,14,56),(0x218d8,18,29),(30828,21,29),(0x5b24c,22,29),(0x142ae7,22,34),(0x89a5e,22,36),(0x6d561,22,47),(1011,22,49),(0xbb963,24,35),(84497,24,47),(0x10b954,24,50),(0x5e569,24,54),(53827,26,35),(0x190c0,26,43),(0x1d714,26,46),(0x3faac,26,54),(0x22911,28,53),(0x1eb7d,29,32),(86118,29,35),(79478,29,44),(0x42bfa,29,50),(0x646cc,29,51),(0x2924a,29,53),(21759,32,34),(0x4803d,32,53),(0x67c86,32,56),(0x7a4db,33,34),(37917,33,50),(0x1bfd0f,34,47),(0x40c31e,34,52),(0x1cff19,35,53),(0x6fedd,35,56),(0x14159e,36,46),(0x11094b,43,47),(0x1765c9,43,51),(0x248733,43,52),(0x28ac1,43,56),(0x2140b,44,54),(0x1f016,46,49),(0x2b27c,46,50),(0x3026e,46,55),(0xd7ddb,46,56),(0x297065,47,50),(0x1b076,47,51),(0x474f6,48,51),(0x9f8e3,50,51),(0x24d80,51,53),(0x52b79,51,54),(0x2842b,51,56),(0x69e90,52,53),(0x100275,52,54),(0x715cb,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(294,![13,8,-25,40,18,-14,-2,-10,-28,-10,-11,37,4]),(1010,![22,-3,-40,-7,10,17,13,-12,1,26,-14,-26,12]),(7432,![4,-2,-3,3,-1,0,-1,2,0,-2,2,0,-2]),(34,![40,-24,-34,30,-12,-3,-8,24,-5,-19,20,-2,-23]),(23,![19,-28,22,-7,-32,-24,10,-2,40,-8,-11,27,21]),(849,![1,-6,22,-11,-9,19,-16,7,5,14,-3,11,-40]),(18279,![1,1,1,-2,-2,-1,0,2,2,1,2,-4,0]),(1834,![7,15,7,-15,-16,-8,-3,15,16,6,16,-40,2]),(6692,![1,-2,-2,-2,-2,0,0,4,1,-1,1,-1,-2]),(466,![7,-22,-16,-19,-23,3,2,40,12,-7,11,-8,-20]),(2687,![7,2,-34,22,20,12,-1,12,-40,9,3,-10,-12]),(40412,![3,2,-2,-1,-2,-2,3,0,-1,-3,0,-1,4]),(356,![27,16,-22,-5,-22,-19,31,-3,-13,-26,3,-7,40]),(2057,![25,5,-40,-31,30,-20,25,-37,30,24,12,13,-34]),(69468,![4,-2,-2,1,-1,-1,0,1,0,-2,0,1,1]),(88499,![0,1,-2,1,3,1,0,-1,-4,0,-1,1,1]),(212,![17,9,-17,-14,-16,-2,2,30,-15,40,-1,-31,7])]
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
theorem conclusion : AffineWireTree.Solves t15235 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15235

namespace W113Vega13.C00.N15236
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15236
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15236.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x50a6b,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,0x258f5,0x1001020111001,[.raw 2 0x1f7f57d 28 0x1340208812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0x311ad,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,45390,0x1011010200111,[.raw 2 0x1d77fd5 17 0x5330a22021d0218021604150f0d013102]⟩,⟨2,0x41be5,0x1210010000111,[.raw 2 0x1df7fd5 8 0x133020131020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15236.length) := [(15348,0,0),(30820,0,1),(31400,0,2),(30852,0,3),(31204,0,4),(30560,0,5),(30638,0,6),(30636,0,7),(31800,0,8),(30771,0,9),(31084,0,10),(30666,0,11),(30463,0,12),(0x2a48af,0,43),(15476,1,1),(30674,1,2),(31162,1,3),(31000,1,4),(31008,1,5),(30950,1,6),(30958,1,7),(30524,1,8),(30983,1,9),(30824,1,10),(30848,1,11),(30725,1,12),(0x4d9066,1,56),(15171,2,2),(30370,2,3),(30344,2,4),(31218,2,5),(31139,2,6),(31016,2,7),(30055,2,8),(30776,2,9),(30484,2,10),(31296,2,11),(31755,2,12),(15811,3,3),(31080,3,4),(31064,3,5),(31015,3,6),(31228,3,7),(30051,3,8),(31094,3,9),(30906,3,10),(30680,3,11),(30383,3,12),(0x2f52ce,3,34),(0x9b74e,3,49),(0x2ec933,3,53),(15449,4,4),(31034,4,5),(31170,4,6),(31060,4,7),(30062,4,8),(30933,4,9),(30744,4,10),(30938,4,11),(30735,4,12),(15367,5,5),(30701,5,6),(30782,5,7),(31271,5,8),(30980,5,9),(31056,5,10),(30712,5,11),(30583,5,12),(15375,6,6),(30715,6,7),(31292,6,8),(30963,6,9),(31044,6,10),(30736,6,11),(30532,6,12),(15496,7,7),(31151,7,8),(30860,7,9),(31082,7,10),(30614,7,11),(30503,7,12),(14907,8,8),(30553,8,9),(30400,8,10),(31452,8,11),(32116,8,12),(15537,9,9),(30833,9,10),(30899,9,11),(30793,9,12),(0x101632,9,29),(0x74de96,9,34),(0x47fa6c,9,47),(0x143c5f,9,53),(15374,10,10),(30960,10,11),(31045,10,12),(0x1d4c1,10,49),(15446,11,11),(30899,11,12),(15574,12,12),(0x30049,12,54),(0x41672,13,34),(99910,13,54),(0x1ba7d,14,54),(12083,15,29),(0x20874,15,54),(0x2281e,16,54),(0x2861a,17,29),(0x4038e,20,24),(3001,20,39),(0x70c7c,20,44),(0x2451e,20,50),(0x2bed2,20,54),(0x58db2,21,54),(0x4bc5e,22,24),(0x758a2,22,29),(0x1ae1ac,22,34),(0x3de05,22,43),(0x748be,22,47),(0x4598b,22,49),(0x2126e,22,53),(6524,22,54),(29423,24,29),(0x13c75b,24,50),(46335,24,55),(0x71def,24,56),(57381,26,29),(0x18b802,26,54),(0x8f18f,26,56),(50916,28,29),(0x3e5c0,28,34),(16421,28,49),(19697,28,53),(16126,29,29),(0x2bfe8,29,33),(0x53f7b,29,44),(0xa9e06,29,50),(0x1f24a,29,51),(0x670c5,29,56),(0xb8c7e,31,43),(0x74726,31,54),(11531,32,47),(0x1a603,32,53),(0xfa694,33,34),(0x296e4,33,54),(33119,34,40),(0xe2d4b,34,43),(0x399715,34,47),(0x399e59,34,52),(0x14375c,34,55),(0x1dc221,35,53),(0x23f4f1,36,50),(0x177e31,36,54),(24021,36,56),(37209,39,47),(12128,39,50),(7384,39,55),(0x176593,43,43),(0x46603,43,51),(0x16a131,43,52),(9164,43,55),(53148,46,47),(82130,46,55),(0x7ea21,47,48),(0x1cc20d,47,50),(0x79f76,47,53),(0xa102d,47,56),(0xda0ff,49,52),(0x5ec80,50,50),(0x68b16,52,53),(0xda784,52,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1d724,![1,-1,2,-4,-2,0,0,-1,3,-1,-1,1,4]),(730,![7,-15,17,-40,-20,-4,-4,-12,28,-11,-5,14,36]),(5383,![3,-1,-2,0,0,-1,-1,3,2,-4,2,-2,-1]),(170,![30,-15,-19,1,-4,-10,-10,34,21,-40,17,-21,-11]),(407,![22,-4,-28,-8,-14,13,13,10,-40,-3,-13,11,21])]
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
theorem conclusion : AffineWireTree.Solves t15236 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15236

namespace W113Vega13.C00.N15241
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15241
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15241.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x55658,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,0x40a74,0x201101011001,[.raw 2 0x3f5dd7d 10 0x13a02012f0222020c06]⟩,⟨2,0x2b42a,0x111001020011,[.raw 2 0x357dff5 23 0x139020104053505340533052f14240220021a06181411]⟩,⟨2,14120,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,40190,0x1011010200111,[.raw 2 0x1d77fd5 17 0x5330a22021d0218021604150f0d013102]⟩,⟨2,69615,0x1000110121100,[.raw 2 0x1fd775f 23 0x53505340533052f14240220021a061814110139020104]⟩,⟨2,84277,0x1110010001112,[.raw 2 0x15f7f57 8 0x133020304013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15241.length) := [(7596,0,0),(14675,0,1),(14653,0,2),(14984,0,3),(14637,0,4),(15163,0,5),(15086,0,6),(15531,0,7),(15087,0,8),(14975,0,9),(15008,0,10),(14977,0,11),(14979,0,12),(7823,1,1),(14942,1,2),(15925,1,3),(15774,1,4),(14848,1,5),(14845,1,6),(15052,1,7),(14266,1,8),(15188,1,9),(14831,1,10),(15414,1,11),(15198,1,12),(0x12d528,1,43),(0x924f7,1,57),(8101,2,2),(14621,2,3),(15661,2,4),(14697,2,5),(14700,2,6),(14232,2,7),(15603,2,8),(15023,2,9),(15135,2,10),(15015,2,11),(15074,2,12),(52685,3,3),(14974,3,4),(15112,3,5),(15241,3,6),(14883,3,7),(14366,3,8),(15226,3,9),(15160,3,10),(15212,3,11),(15205,3,12),(7778,4,4),(14879,4,5),(14909,4,6),(14299,4,7),(14813,4,8),(15289,4,9),(15077,4,10),(15118,4,11),(15275,4,12),(7535,5,5),(15082,5,6),(15458,5,7),(14917,5,8),(14955,5,9),(14909,5,10),(15112,5,11),(14953,5,12),(0x18a4cc,5,53),(7531,6,6),(15469,6,7),(14911,6,8),(14959,6,9),(14912,6,10),(15104,6,11),(14968,6,12),(7658,7,7),(14961,7,8),(15037,7,9),(15063,7,10),(14743,7,11),(15010,7,12),(7943,8,8),(14832,8,9),(15197,8,10),(14834,8,11),(14863,8,12),(0x2bbc70,8,47),(7528,9,9),(14947,9,10),(15154,9,11),(15059,9,12),(7581,10,10),(15047,10,11),(14913,10,12),(0x4b25d,10,51),(7501,11,11),(15119,11,12),(7523,12,12),(43212,13,34),(66889,13,47),(4894,15,47),(69335,15,53),(0x1e24d,18,34),(0x57a99,18,47),(37545,19,47),(0x2d473,19,51),(0x84436,19,53),(0x650cd,20,47),(0x65ef1,22,29),(0x70d85,23,34),(0x75d55,23,47),(0x41503,23,53),(0xd1ffd,24,36),(0xe7ce8,24,50),(44274,24,54),(0x24910,24,56),(0x81628,24,58),(0xa4684,25,34),(0x646e3,25,43),(0x6c55d,25,57),(0x12ae7c,26,34),(0x96e65,26,43),(0x4ced4,26,49),(0x430cb,26,58),(0x5f429,27,47),(37597,29,35),(1926,29,42),(0xa448d,29,49),(0x120d91,29,50),(0x3fc67,29,51),(0x44e98,29,53),(0xb6042,29,54),(0xb1023,29,57),(0x47825,29,58),(0x58e68,30,47),(0xb6862,31,51),(0x111f11,31,53),(0x5a686,31,57),(0x11c0c2,32,34),(0x1953c,33,34),(9170,33,39),(0xdf2c9,33,47),(0x1efca,33,49),(0xbff24,33,51),(73253,33,53),(0x37465b,34,45),(0x1f87ea,34,48),(0xd8a8a,34,49),(0x11c965,34,52),(0xa7f72,34,53),(0x769d4,35,43),(0x36b265,35,51),(0x191d2,36,39),(0x35416,36,44),(0x15acb8,36,57),(25426,39,50),(51709,39,54),(35856,40,53),(1664,42,47),(32648,42,51),(0x19a16a,43,57),(0x613c9,44,53),(0x200a72,49,57),(0x12cfc1,50,50),(45508,51,51),(0xdf38d,51,56),(0x9ab8f,52,57),(0x5849d,53,56),(0x5f731,55,57),(0x3a311,55,58),(0x1de0d,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(710,![2,-4,-1,-3,-3,1,1,2,3,-1,0,-1,-1]),(1213,![17,-40,-7,-28,-32,6,6,20,30,-11,4,-12,-11]),(1823,![10,9,-40,19,-18,12,12,24,-23,1,-4,2,1]),(1600,![2,3,7,-33,13,10,10,13,-15,8,-40,0,8]),(19,![12,36,-2,-23,-28,22,22,-40,3,11,14,-23,11])]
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
theorem conclusion : AffineWireTree.Solves t15241 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15241

namespace W113Vega13.C00.N15242
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15242
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15242.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x8a0942c45d7322009bc69b8,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,0xbc8849907dca85ee35247a,0x120101011001,[.raw 2 0x37ddd7d 10 0x138020304013a020904]⟩,⟨2,0x1f5283b7c86bbfbbf4b268b4,0x120101010001,[.raw 2 0x37dddfd 10 0x13802013a0209020306]⟩,⟨2,0x649fa7fd65cad2f782ca9ec,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020135020904]⟩,⟨2,0x7cc6a35c8fa36d1915524e,0x2110010000111,[.raw 2 0x35f7fd5 8 0x133020135020904]⟩,⟨2,0x5a26bd4466ad6be4b96dd80,0x1210010000111,[.raw 2 0x1df7fd5 8 0x133020131020904]⟩,⟨2,0x9c5a6a46ad85389fcc17304,0x101101211001,[.raw 2 0x375dd7d 23 0xf390a37053628310a22081b061a04160c123213013a02]⟩,⟨2,0x26d8bc12b397a4a7abae10e,0x101101211000,[.raw 2 0x375dd7f 25 0x131020904143a05380f36053514330531021f021a06161e13]⟩,⟨2,0x58fa1f33fc63bcc7f56c8d4,0x1020010101110,[.raw 2 0x1ff7757 28 0x13a02030402ac3902ac387d37052a02270326641d4618321205a313]⟩,⟨2,0xf371d5a2e58eae803a0c30,0x1010010201110,[.raw 2 0x1df7f57 10 0x13a0203040136020b04]⟩,⟨2,0x9acf7c08ae1519c8a5e18c8,0x1000110121100,[.raw 2 0x1fd775f 23 0x53a0538053505330531021f021a06180f110139020104]⟩,⟨2,0x206704a62e64275ec787e32,0x1001102111000,[.raw 2 0x1f5f57f 8 0x135020904012d02]⟩,⟨2,0x276c077a4a87b83196a0a92,0x1120010000111,[.raw 2 0x17f7fd5 23 0x13302053a19390a3705360f350f31052f021a08141413]⟩,⟨2,0x97f0da107c6691eee08fbc4,0x110121000110,[.raw 2 0x35ddfd7 28 0x8812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413013402]⟩,⟨2,0x35f80de885a7e319f7cf408,0x1011010200111,[.raw 2 0x1d77fd5 26 0x6e3a37393738072a1a1d301a161846160415040f02a715013102]⟩,⟨2,0xb4bf862203b9f2fb63b50,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013102]⟩,⟨2,0x432ebcb4aa45ee59385485e,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,0xf51c19a47f960cbbade54e0,0x1001020111001,[.raw 2 0x1f7f57d 28 0x1340208812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0x110b44579a1e88e1473a4d6,0x110101200110,[.raw 2 0x35ddfd7 12 0x13a01320131020908013402]⟩,⟨2,0xa91eeb5e331d81be67566,0x110010201110,[.raw 2 0x35f7f57 12 0x12f02220203060136020c04]⟩,⟨2,0x5fd3d61ca46cf9decb5d00,0x110012001110,[.raw 2 0x35f7f57 10 0x12f0203040136020c04]⟩,⟨2,0xdd39568269b757c88f5586,0x1110010201110,[.raw 2 0x15f7f57 27 0x53a19330531142f142e01271e233222081a041032033c17013602]⟩,⟨2,0x1e2e3e7c9b4646669dab2b2,0x1110010001112,[.raw 2 0x15f7f57 8 0x133020304013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15242.length) := [(0x5d1f75cf5e868ef7a2f7540,13,18),(0x14fc76edbe377635849fa6c,13,26),(0x115e31f9b43edae8d499662,13,49),(0x117c9b21af9066f70538dbe4,13,53),(0x1b9b1d58b8a1beff96b344f4,14,51),(0x64f7631d0f77b28c28f4d6,15,49),(0xb5cf57ece25a0a96e35c7f8,17,19),(0x55ac893717bbb77b3304cdc,17,29),(0x156548e0ead3dfafac77b052,17,49),(0x12e9939bae22c1db5a33dd50,17,51),(0x4a9b9edcfb37383cca18320,18,26),(0x54f5b4aa3509cdd0bf7f93c,18,29),(0x20fa42dcbf60d533b5578dd4,18,47),(0x2517af8e6d310d6cd6cbc,19,19),(0x856958639207856ad0cc868,19,26),(0x147e7e30fe13090d4eaad7a2,19,47),(0x17e2d2ff2177d69a32ff345e,19,53),(0x166b3d40a828fdf4f97dd900,19,57),(0x13fde602e0de8294d8bd6b2,20,39),(0x5ecc90744b61e2abd9db9f4,22,22),(0x101a9d3d2dcb8512ed191224,22,34),(0x10e5183ef38ea05b777f28d4,24,24),(0xdb82a1b2787bbab4007dc18,24,32),(0x4da8f88df83837ce72439a,24,39),(0x7441f46f80beef3e653b72ec,24,50),(0x2e77a288ea38e6a21ff68b4,24,56),(0x2a8f5ed17adb708acb79a48,25,29),(0x6f6d98ae84ebf10f3b79222,25,43),(0xd8a1c2a778a2cc8cde6baac,25,52),(0x99844cb4b1d380b4929d664,26,29),(0x88a5db73599a0bd96f903ba,26,46),(0x1f9f59eb1d309ca88ca9ff24,26,51),(0x4257a4a1111de4c42c0d3de,26,57),(0xc39b6de8c0e5e86408d44ca,28,57),(0x311d94776b333e793b0763c,29,33),(0x616539e2220e60fb5b4bc5ba,29,50),(0x97f6a472bcd51a225fa014e,29,53),(0x232c8b82b99f80327b6ddf64,29,54),(0x2e973f8d75b6196f377bc0a4,29,57),(0x11c35feb8b3abe4ce1f54b50,31,46),(0x213ec0159af6c1e538ed262c,31,47),(0x110bd5df4d6b8a9264e8476e,31,53),(0x2b46522a9e549598c3bf31a,31,56),(0x167ebc216308c97671776232,31,57),(0x199d3dc0c4f2f8c7c5ebeb6c,32,49),(0x6c593964c906a7c465d4ae4,32,51),(0x65c7b88f2f10bbb3f55171a,32,55),(0x1b86faf6edb9760c90d9324,33,33),(0x62e6a773e5c41480c8968fe,33,46),(0x497dc8a8e815113885859b02,33,49),(0x5ee91b31742c71cbb0a7972a,33,51),(0x638a42636b9f75904f5c7e4,34,39),(0x1ec3f2ddfb25b38b5780a2e,38,49),(0xbaf3a453db11efd0173a91,38,55),(0x24ffb564ac21e1f7c8f8a1,39,39),(0x84defc38a7f9db55931b149,39,50),(0x335c018110c9d83caff8420,39,53),(0x596320779146401acfdac4,39,54),(0x27d7b3acdb2d650f229ecb,41,57),(0x722e1c139bccf1773f783c1,42,47),(0x1e5b2ba70ba678af032dd74,42,51),(0x985fa2cf2de5f3f56e3d402,43,55),(0x4a4de851949320cafc68ae2,44,51),(0x1ec8f6cf1c92e6613c9a83b,46,53),(0x6fb7d1e18134f8363b50096,46,54),(0x717afd37c421e8a6b541d880,47,55),(0x2dd41bdb848732d32d1291d8,52,52),(0x236e3b5c290f0f838b84bd34,55,58),(0x507c830fe41b4e676964162,56,56)]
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
theorem conclusion : AffineWireTree.Solves t15242 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15242

namespace W113Vega13.C00.N15245
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15245
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15245.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x4cc6b88ddd6b2f3924f8,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,0xc4c28a2d29948eb7f224,0x120101010001,[.raw 2 0x37dddfd 14 0x13802013b0135012f022202090a]⟩,⟨2,0x229d5fe1205a5530f96e,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xf2dd4d7330cefe5120e,0x101101211000,[.raw 2 0x375dd7f 18 0x131020904013b013601350133012f02220c]⟩,⟨2,0x74ceb2b3b2851ef53fc,0x100101211000,[.raw 2 0x37ddd7f 17 0x1310205330a22021d0218021604150f0d]⟩,⟨2,0x10edfb916f1f1676537e,0x1010010201110,[.raw 2 0x1df7f57 14 0x13b0135012f0222080136020b04]⟩,⟨2,0x4153f821a58c3a3e6366,0x1210010000111,[.raw 2 0x1df7fd5 8 0x133020131020904]⟩,⟨2,0x14e7d95f00c1a931b762,0x1110020000111,[.raw 2 0x15fffd5 23 0x1330205370536053414310a2f0a2b021d061802160f13]⟩,⟨2,0x7a5ac3ac0d163730eae,0x2110010000111,[.raw 2 0x35f7fd5 8 0x133020135020904]⟩,⟨2,0xa3add88c6240694224e,0x121101010001,[.raw 2 0x375ddfd 14 0x138020904013b0135012f022208]⟩,⟨2,0xd2b4c8fd454f457e41e,0x1001020111001,[.raw 2 0x1f7f57d 28 0x1340208812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0x612cd39e49c7637e4ae,0x1021010001111,[.raw 2 0x1f77f55 12 0x13b020136012f012e022208]⟩,⟨2,0x4b16b600357b2a4d1f28,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,0x19c83ffb0ea2c3b088f8,0x1011010200111,[.raw 2 0x1d77fd5 17 0x5330a22021d0218021604150f0d013102]⟩,⟨2,0xac64b6453e059b58534,0x1011010001112,[.raw 2 0x1d77f57 10 0x13b0201360133013106]⟩,⟨2,0x215087ff161c24f849b4,0x101101210001,[.raw 2 0x375ddfd 14 0x136020b04013b0135012f022208]⟩,⟨2,0x6700b5ed6bb28c3a5100,0x110101002110,[.raw 2 0x35ddfd7 6 0x13a02013402]⟩,⟨2,0x218bdf5d79891f652dc0,0x1001102111000,[.raw 2 0x1f5f57f 8 0x135020904012d02]⟩,⟨2,0x6b5fd0b315df3103b36,0x1100102111000,[.raw 2 0x17df57f 12 0x131020c04013b0136012f06]⟩,⟨2,0x164be29f7c9b8b4d440,0x110201010001,[.raw 2 0x35fddfd 8 0x138020139020904]⟩,⟨2,0x2444a6ad434ddf3a9314,0x1001210101110,[.raw 2 0x1f77757 8 0x139020904013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15245.length) := [(0x107f7fb1f49c59a27bf4,13,18),(0x2fba11737e04b13eebe2,13,51),(0xc364b6abe1b2c0a7d05c,14,29),(0x2f9da75d7c82afce9a70,14,51),(0x12e00d4d9464a36c12128,14,57),(0x516d91a14662f5ddb950,15,51),(0x56b33968ce6e196c16bc,17,19),(0xf67b92d4b696e211328,17,29),(0xe193b1cfae7af5efe78a,17,49),(0x15444aba9aabf7d3d7724,17,51),(0x6fb9e317e5228a626090,17,58),(0x737d51ad9e772c7a48c4,18,47),(0xf5e9117e2c8d66ea8726,18,52),(0x348fac593044f416e62a,19,46),(0xa0e64f1fa8f2f3f46b10,19,47),(0x284397bc1376876fa182,19,53),(0xa0f2a8aa26d6cae347ee,20,58),(0x12a51a38f493b816936f0,22,34),(0x1b7bc521d069e2fa060,22,39),(0x1585749331ab127f8212,22,55),(0x15b729af6c58b11ababe,23,47),(0x5671b53560e555777088,24,24),(0x5ceae60ac3d0d32f6b60,24,32),(0xbf552bdef5e54ad1362,24,39),(0x31047617cbf9152a9bc,24,42),(0x7b691d2d4621dd3984b4,24,44),(0x178a9d219ccd08cebec02,24,50),(0x1120735dfb941df8eab2,24,53),(0x638e9d732c5566cc2104,24,57),(0x5b33745d0103b165c9ec,25,29),(0x1d7473899e2a24c7fd0,25,43),(0xf9b322fb6fea603fbd40,26,49),(0x1a5bb050e1f0b270cc328,26,51),(0x7c79f821c611978c3528,29,33),(0x1a31fe0b1029bd1718b7e,29,44),(0x5dc50c0b7685b1413114,29,53),(0x931816ea2e934f13de78,29,54),(0x412a588a8b856eae6a,29,56),(0x16be999b65b2384701580,31,34),(0x1884c96c079de0bd27536,31,46),(0x1ac260d82bb98f1d6bc40,31,47),(0x233199e1accd6029a0e,31,52),(0xdd6a7a15b74c98669224,32,34),(0x185354299ba0ba04cb816,32,49),(0x21358e58494d423ba48c,32,58),(0x4f61dc14a1dbbfc337d0,33,51),(0x1d7592d97f291750f5c8,34,39),(0x18d614cc1d7092cbfa6c,34,42),(0x2bad133c92e4f77729c20,34,55),(0x70692d828eca9944cb,39,39),(0x1c922d1ff44c283104fc,39,43),(0x19188c0d82dd765e28a5,39,54),(0xac02b2594581dbfee09,39,59),(0x12513c3acf431bd31b59,40,52),(0x8601e6ee20fa0909246,40,56),(0x222d1a56337707a811fc,42,47),(0x7281efcde09cf21438b4,43,43),(0xdcd1058b067563a835ea,44,46),(0x300f93e0d078bf07109f,46,49),(0x4292274a23ecf3262bc8,46,50),(0x5cef871b1b55b88e4046,46,57),(0x1c27a29ce1b13efef5c9b,47,50),(0x14aa05b33b2f9a511ceb7,47,55),(0xac0d829aa236ecc0f68d,47,57),(0x2ace0a25013b7a29f647,49,59),(0x223af81362632f8de444,51,51),(0x1c5019239512c38324b48,52,52),(0x1307fb3606b93e9ae98f1,52,54),(0x23450436fb15f2f3d4621,53,57),(0xd3c72294ff741be4aa7a,55,56),(0x1d44de09bc9c8d3056553,56,56)]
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
theorem conclusion : AffineWireTree.Solves t15245 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15245

namespace W113Vega13.C00.N15246
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15246
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15246.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x39447,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,24571,0x2110010000111,[.raw 2 0x35f7fd5 8 0x133020135020904]⟩,⟨2,0x28392,0x1210010001111,[.raw 2 0x1df7f55 10 0x133020304013b020904]⟩,⟨2,0x1c54a,0x110101002110,[.raw 2 0x35ddfd7 6 0x13a02013402]⟩,⟨2,28180,0x1001102111000,[.raw 2 0x1f5f57f 8 0x135020904012d02]⟩,⟨2,69135,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x19fa5,0x1101210001,[.raw 2 0x3f5ddfd 25 0x1360205391933192f192e012728233c22081a041032034115]⟩,⟨2,48583,0x1001210101110,[.raw 2 0x1f77757 8 0x139020904013802]⟩,⟨2,0x32b92,0x110201010001,[.raw 2 0x35fddfd 8 0x138020139020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15246.length) := [(2122,0,0),(4358,0,1),(4440,0,2),(4406,0,3),(4322,0,4),(4269,0,5),(4416,0,6),(4241,0,7),(4506,0,8),(4220,0,9),(4397,0,10),(4544,0,11),(4329,0,12),(2175,1,1),(4347,1,2),(4373,1,3),(4312,1,4),(4406,1,5),(4348,1,6),(4386,1,7),(4324,1,8),(4382,1,9),(4349,1,10),(4304,1,11),(4374,1,12),(2083,2,2),(4120,2,3),(4401,2,4),(4579,2,5),(4359,2,6),(4781,2,7),(3858,2,8),(4646,2,9),(4226,2,10),(3986,2,11),(4352,2,12),(0x17aea3,2,34),(50897,2,39),(0x23f40c,2,59),(1990,3,3),(4369,3,4),(4641,3,5),(4379,3,6),(4985,3,7),(3668,3,8),(4788,3,9),(4212,3,10),(3884,3,11),(4318,3,12),(0x4747f4,3,35),(0x18fe95,3,43),(0x901ef,3,47),(2195,4,4),(4215,4,5),(4396,4,6),(4198,4,7),(4533,4,8),(4202,4,9),(4368,4,10),(4531,4,11),(4296,4,12),(2073,5,5),(4340,5,6),(3922,5,7),(4885,5,8),(4070,5,9),(4514,5,10),(4705,5,11),(4416,5,12),(2154,6,6),(4318,6,7),(4345,6,8),(4312,6,9),(4368,6,10),(4368,6,11),(4363,6,12),(1706,7,7),(5433,7,8),(3755,7,9),(4613,7,10),(5069,7,11),(4459,7,12),(1552,8,8),(5119,8,9),(4036,8,10),(3489,8,11),(4277,8,12),(1987,9,9),(4556,9,10),(4831,9,11),(4441,9,12),(0x1b922e,9,24),(0x269a3f,9,34),(0x183adf,9,57),(2129,10,10),(4121,10,11),(4369,10,12),(77973,10,58),(1876,11,11),(4291,11,12),(2174,12,12),(0x8065d,14,29),(0x48f75,14,34),(0x40330,14,46),(0x1eb6f,17,34),(29623,18,29),(0x3f8c2,18,46),(0xa0967,18,47),(0x408b1,20,58),(87840,21,51),(18841,22,39),(0x858a3,22,51),(0x6f157,22,58),(0x8d087,22,59),(28540,24,24),(83789,24,26),(0xa7797,24,34),(0xa78f2,24,47),(71733,24,50),(0x75f41,24,51),(0x3a527,24,55),(0xb20b6,24,57),(0x16d500,24,58),(8066,25,51),(87467,26,29),(0x63ebf,26,34),(0x39ecc,26,51),(71445,27,46),(0x13ace7,29,35),(0x92cbc,29,47),(0x3e9a7,29,54),(0x403f4,29,57),(0xefd10,29,58),(0x79621,29,59),(0x1f35c,31,46),(0x476fd,32,59),(56084,34,47),(0xe9bd4,34,58),(20444,35,39),(0xd095c,35,49),(0xf6066,35,51),(0x1dfb57,35,55),(0xe3e28,35,57),(0xe4e83,36,51),(33929,39,47),(30002,39,53),(0x6c1fa,43,55),(0x19d82,43,57),(23402,43,58),(0x1c943c,46,52),(0x84f41,46,55),(0xc7ec0,46,57),(8034,47,49),(0x305e45,47,51),(83820,47,55),(0x1bb0a9,47,57),(0x3bee47,47,58),(0xb65df,51,51),(0x4cd14,51,52),(0xc5a73,51,53),(0x95b86,51,54),(0x39e27,51,56),(0x41bd1,52,52),(0x61cbd,53,58),(0x17f4a7,53,59),(0xa2172,54,58),(0x27e730,55,56),(0x58a60,56,58),(0x20bf39,56,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(92030,![2,-4,-1,0,-3,1,0,1,2,0,3,-1,-2]),(94113,![1,1,-2,-2,-1,-3,4,0,2,-1,-1,-4,3]),(43952,![2,-3,-2,2,3,-4,2,1,-2,0,0,2,1]),(5225,![4,-1,-15,-22,5,17,1,35,-40,23,-10,-27,-3])]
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
theorem conclusion : AffineWireTree.Solves t15246 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15246

namespace W113Vega13.C00.N15248
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15248
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15248.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x63a1d58a0d4031fa580,0x1011010200111,[.raw 2 0x1d77fd5 17 0x5330a22021d0218021604150f0d013102]⟩,⟨2,0x467019c9585198d3290,0x100101211000,[.raw 2 0x37ddd7f 17 0x1310205330a22021d0218021604150f0d]⟩,⟨2,0xb21c83123639d9a606,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,0x1b18310b76bc7a730fa,0x110101001112,[.raw 2 0x35ddf57 6 0x13002013a02]⟩,⟨2,0x4c47f3142f653a16bf6,0x100102111100,[.raw 2 0x37df55f 27 0xa3b053605350a310530052f0a2c0220021a021804111e17012b02]⟩,⟨2,0x435525ea22a1fed4b86,0x110020001111,[.raw 2 0x35fff55 23 0x13b020a3a14380a35052f0127021d021b08190a181e13]⟩,⟨2,0x782efaf6323979cbcb0,0x110010002111,[.raw 2 0x35f7fd5 8 0x13b020135020904]⟩,⟨2,0xe8e68b4b2d6edbb0624,0x110201010001,[.raw 2 0x35fddfd 8 0x138020139020904]⟩,⟨2,0x32885dd961649c5ece,0x100120111100,[.raw 2 0x37df55f 29 0x1c83b193a73310a2f642c03290a24061d021b5218061001d717012b02]⟩,⟨2,0x484c0f10ee02fa076d0,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,0x1e327df2c0bca27610e,0x2110010000111,[.raw 2 0x35f7fd5 8 0x133020135020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15248.length) := [(0x20f3c7cafce5cc3b13c4,1,26),(0x74b63b965c1fead238,2,39),(0xaff6ff139eb12204fe4,14,29),(0x4a1e806c5414d3528f0,14,34),(0x85b8835175e462286c,14,51),(0x22ad1c2c634a769402a,14,57),(0xa14122cfd0cc15a602c,14,59),(0xaf25cf867e74ab4dfca,16,50),(0x44bd3088f1b642e604c,17,17),(0x1ee8ecd2d542cf54d9c,17,24),(0x332c8717249c97760c4,17,29),(0x100214cc2bb2902941f2,17,47),(0x18b05a55a4d5c3e5c1d8,17,49),(0x23b7697b733dbfe61e8,18,29),(0x4cf97dd1f08a34528d8,18,34),(0x12fdf3b515a93a576f5e,18,46),(0x556d828313f007f8e48,18,59),(0x1dd88b6cb10e67d1180,19,29),(0x36d4b11d89405368b22,19,51),(0x55c176bb2e2c8361130,20,50),(0xc69dedbf2a6a46fa04a,20,54),(0x71ab401aa435954b08c,20,55),(0xa83585234897bc8d8b0,21,47),(0x1eecac0d0e081e1433c4,22,34),(0x12ea70951659231310c,22,39),(0x17b25e44a7c2df7338e8,22,57),(0x196125e9db277ce413b8,22,58),(0x84ed5df8fe73c7f64fc,22,59),(0xc71b8ae2c19fe426c6e,23,53),(0xd569685ea00b9d9b590,24,26),(0x2b3afd587b4545a5b5a,24,39),(0xdcd5d48f25d165720f6,24,53),(0x12b9f0da4584b755489e,24,57),(0x50568d096652c36a81a,25,47),(0xea2d75082d3a9ff5ab8,25,58),(0xb655ea88071dc3465d0,26,29),(0x113b0afae52b4b8f7264,26,49),(0x1ab766b93d58c6d04f28,26,51),(0x6a5b287141e507dde54,26,57),(0x7f725045918752ebf54,27,29),(0x2efb07bc1763613b67c,27,47),(0x1023abcd99d22a7fa9b6,27,53),(0xebd70cf624334faf0c4,28,59),(0x3f791004de51289344,29,39),(0xb167da798e22bc21ba,29,42),(0x190a162a9c9e8d46e4b2,29,57),(0x894a8aa13d78ae81772,29,59),(0x1099925dffadd6522c0e,31,58),(0xa7de89c24c5e6ec2998,32,57),(0x700c5acc2feccf2657c,33,59),(0x54d7a220535d758a42,34,42),(0x3e111378e2ae80ae5000,34,48),(0x1afd3dc24d77fc7303e6,34,54),(0x2ea8e3528a8b8ffca7,38,59),(0x138fb87b33ae75e675c,39,47),(0x2e527c4593226e314a,39,50),(0x2c11a35405899ca26b,39,56),(0x58d69a926d48ab4cca,40,43),(0xbf7981973a817ac53c,40,53),(0x1dbebb2e5b037aaa8de,40,59),(0xcf98e295025215edde,42,43),(0xbee182cf35d9047732,42,46),(0xceca89c4cd61a2ac46,42,53),(0x1d0020be807154df3602,43,43),(0x159655b68eb1b3617221,43,56),(0x13e6f60bf03b646bf70b,46,50),(0xa7646009e285d832f7b,46,54),(0x1f943289127c47361c8b,46,57),(0x8eda2b10c00c2289673,46,59),(0x401c9dbd77d116ed77d8,47,48),(0x136cbed4dc69158c41dc,47,54),(0x14f91f265cb04ae00ecf,47,55),(0x61c3699073332afaa371,47,57),(0x17063d51db20e361817d,48,51),(0xba896767529a08dad60,48,58),(0x200bd108e6ed05594b27,51,51),(0x2af511cd2f29e5a4e79,53,58),(0x3696d92ff79aac0afe69,54,56),(0x35cc6ebfbf844d5341f4,54,58),(0x2161e6ae4144377814da,55,56),(0x164203153c9819277091,56,59)]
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
theorem conclusion : AffineWireTree.Solves t15248 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15248

namespace W113Vega13.C00.N15249
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15249
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15249.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xf587b57,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,0x1b6b40d,0x1001210101110,[.raw 2 0x1f77757 8 0x139020904013802]⟩,⟨2,0x399ff46,0x110101001112,[.raw 2 0x35ddf57 6 0x13002013a02]⟩,⟨2,0xabb62f9,0x1210010000111,[.raw 2 0x1df7fd5 8 0x133020131020904]⟩,⟨2,0x387c4c5,0x1011010200111,[.raw 2 0x1d77fd5 17 0x5330a22021d0218021604150f0d013102]⟩,⟨2,0x24961c0,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,0x840304b,0x1101210001,[.raw 2 0x3f5ddfd 25 0x1360205391933192f192e012728233c22081a041032034115]⟩,⟨2,0x1f1eebe,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13b020304012d02]⟩,⟨2,0xc32f2ce,0x110201010001,[.raw 2 0x35fddfd 8 0x138020139020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15249.length) := [(0x7194d,0,0),(0xe29f6,0,1),(0xe2bc6,0,2),(0xe3021,0,3),(0xe2cb2,0,4),(0xe2c0c,0,5),(0xe3098,0,6),(0xe2ed9,0,7),(0xe2fc1,0,8),(0xe28b2,0,9),(0xe30ca,0,10),(0xe2df1,0,11),(0xe2c5a,0,12),(0x71979,1,1),(0xe3042,1,2),(0xe327b,1,3),(0xe302c,1,4),(0xe2ed8,1,5),(0xe2c04,1,6),(0xe2e2d,1,7),(0xe29eb,1,8),(0xe3090,1,9),(0xe2c20,1,10),(0xe2e79,1,11),(0xe3072,1,12),(0x52759be,1,24),(0x4fbb9d28,1,58),(0x718df,2,2),(0xe2c87,2,3),(0xe2ba9,2,4),(0xe2f8c,2,5),(0xe2b34,2,6),(0xe2cff,2,7),(0xe31bf,2,8),(0xe3358,2,9),(0xe2f88,2,10),(0xe2d75,2,11),(0xe2c50,2,12),(0x41524a80,2,29),(0x1a5474f,2,39),(0x43af4eba,2,57),(0x71a32,3,3),(0xe2cd2,3,4),(0xe2d0e,3,5),(0xe2e94,3,6),(0xe3050,3,7),(0xe28d2,3,8),(0xe31d5,3,9),(0xe308d,3,10),(0xe2a32,3,11),(0xe2d17,3,12),(0x17c5298d,3,29),(0x47442a29,3,34),(0x4f934559,3,58),(0x7190c,4,4),(0xe2f33,4,5),(0xe2ef2,4,6),(0xe2f4a,4,7),(0xe2773,4,8),(0xe2efe,4,9),(0xe2b14,4,10),(0xe302f,4,11),(0xe2f67,4,12),(0x71876,5,5),(0xe2b9b,5,6),(0xe2cc4,5,7),(0xe2e39,5,8),(0xe2df4,5,9),(0xe2d80,5,10),(0xe30ae,5,11),(0xe2db4,5,12),(0x71949,6,6),(0xe2f8a,6,7),(0xe2c9b,6,8),(0xe2ac6,6,9),(0xe2c90,6,10),(0xe2c6a,6,11),(0xe3128,6,12),(0x7185f,7,7),(0xe2b64,7,8),(0xe2dd7,7,9),(0xe2d1b,7,10),(0xe2c8a,7,11),(0xe2f27,7,12),(0x71d67,8,8),(0xe3095,8,9),(0xe3313,8,10),(0xe2d14,8,11),(0xe29fb,8,12),(0x71673,9,9),(0xe2c38,9,10),(0xe2ed5,9,11),(0xe30d6,9,12),(0x11ae645aa,9,34),(0x28af808e,9,46),(0x514a5a05,9,53),(0x7191b,10,10),(0xe2d2f,10,11),(0xe2b12,10,12),(0x7184c,11,11),(0xe2d3d,11,12),(0x7eee0db,11,46),(0x71ee9e5,11,53),(0x71922,12,12),(0x15bb6a59,14,29),(0x9dd5066,16,47),(0x12eacc4b,17,34),(0x136fac98,17,47),(0x2d0dc8c,18,46),(0x24c9935,19,47),(0x15daa264,20,47),(0x911b33e,22,29),(0x15f8df3,22,39),(0x1545ecbe,22,49),(0x170d3d9a,22,51),(0x16084e9,22,55),(0xb9e949f,22,57),(0x62dd02a,22,58),(0x903d2d,24,34),(0x7d6535,24,39),(0xf990dc2,24,47),(0xb9f2889,24,50),(0xfadc5a6,24,51),(0x6e756ce,24,57),(0x155d06,26,39),(0x2232d71,26,47),(0x10dc434e,26,51),(0x17ad2b1d,27,46),(0x1f50f683,27,47),(0xb923909,29,35),(0x16b9fe8d,29,47),(0x1e8566d1,29,48),(0xdc25bea,29,52),(0x27a28ef3,29,54),(0xaa1cfb1,29,57),(0x1f48fb7,32,57),(0x7b636,33,39),(0x4d8585f0,34,47),(0x30bfb88a,34,55),(0x1305cf50,35,55),(0x42036275,35,57),(0x39c53ca8,35,58),(0x16cbd29a,43,51),(0x55458972,43,58),(0x8dcf682,46,48),(0x1bd0aaa1,46,49),(0x24f19d36,46,50),(0x458a4e47,46,57),(0x4938f489,47,50),(0x1f097356,47,51),(0x3116e90a,47,55),(0x457c9908,47,57),(0x7135b66,48,58),(0x340f0812,49,56),(0x2d481a3d,49,59),(0x3c2208cc,51,51),(0x3ce8c0d9,51,53),(0x299fe35e,51,55),(0x1a17d7ce,51,56),(0x18756b9c,51,58),(0x33411227,53,55),(0x27a6b1ce,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2d23d8,![19,-8,-34,-7,17,6,12,8,-40,-6,-3,14,0]),(0x14e5e8,![8,11,-3,40,-10,-21,7,15,-15,18,13,-19,4]),(0x111d1e,![40,-21,-24,4,-20,-11,26,-2,10,-24,22,-16,-12]),(0xe6266,![6,-10,26,5,1,8,-40,-17,33,-12,22,21,-39]),(0x5d121f2,![2,-3,0,-3,-2,-1,1,0,4,0,1,-1,-1]),(0x2801e,![17,-30,0,-25,-17,-8,5,4,40,-4,14,-6,-14]),(0x18dda,![1,-13,11,40,-15,6,-19,-2,-3,25,35,17,-23]),(0xa0b27,![35,3,-39,-17,-4,0,22,18,-40,37,11,-21,-18]),(0x3ecc4,![35,-26,-13,-40,-6,-6,5,-4,38,-29,16,-16,-30]),(0x28c6e,![23,0,-26,-6,20,-10,19,27,-40,2,-14,-21,-4]),(0x969ea,![18,2,-2,32,-13,14,-22,7,-14,18,35,-5,-40])]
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
theorem conclusion : AffineWireTree.Solves t15249 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15249

namespace W113Vega13.C00.N15250
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15250
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15250.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x4fe57f1e0f5b688516,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,0xf9bf06e5795b393706,0x1001020111001,[.raw 2 0x1f7f57d 28 0x1340208812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0xff6e4f3b89f820152c,0x1001010101120,[.raw 2 0x1f7775f 21 0x13802053505340533052f14240a230221081d1411]⟩,⟨2,0x13e8ccf7667787b79d2,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,0x191a61f63501bff0dd0,0x110101010021,[.raw 2 0x35dddfd 21 0x53505340533052f14240a230221081d1411013802]⟩,⟨2,0xcadea94b622c479ac8,0x100102111100,[.raw 2 0x37df55f 8 0x131020204012b02]⟩,⟨2,0x2e0b0b3857df0233ee,0x110101210001,[.raw 2 0x35dddfd 29 0x1436053414330a31052f052e0a2b0a2414220620021d021c1919013802]⟩,⟨2,0x8963faeec14459473c,0x1011010200111,[.raw 2 0x1d77fd5 17 0x5330a22021d0218021604150f0d013102]⟩,⟨2,0x160df42d92c03c13fe,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013102]⟩,⟨2,0xa6bb13e81a96c2ef2,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1380136012e06012d02]⟩,⟨2,0x62acf6e32cce0d3556,0x1110020000111,[.raw 2 0x15fffd5 27 0x1330205380f370f3614342d31192f192b0220041d0c1802142817]⟩,⟨2,0xb55dcebe131a641888,0x1210010000111,[.raw 2 0x1df7fd5 8 0x133020131020904]⟩,⟨2,0x951c23184cee227e14,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201380136012e06]⟩,⟨2,0x55561376724387d06c,0x2110010000111,[.raw 2 0x35f7fd5 10 0x1330201380136012e06]⟩,⟨2,0x1d2e080f8490b5a726,0x1110010000112,[.raw 2 0x15f7fd7 8 0x133020136020304]⟩,⟨2,0xda3823271cf4357d2,0x110101200110,[.raw 2 0x35ddfd7 16 0x13801360132012f012e02220c013402]⟩,⟨2,0xb044055b971cf254,0x100101210001,[.raw 2 0x37dddfd 25 0x13601330131060538052f052e0a23021d0218041602140f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15250.length) := [(0x1bc44d7b93abc2d9a1c,10,31),(0x6a339d6ddde2ec30dbc,10,55),(0x6f622bd45890f089250,14,34),(0xd6c2d54f52e75f4508,14,47),(0x13316303b1551ebb95c,14,49),(0x4fca264f2eafcd1ded0,14,51),(0x239c55c9c35f885e134,14,53),(0xc566653de4948e38,16,22),(0x21790f27c8dc8bfce5c,17,29),(0x2b596ec713f37aacd50,17,35),(0xa2a94fc304745ee840,17,44),(0x6b9f158db0837af3e6,17,47),(0x5992c321879285ef18,17,49),(0x429f88b87a40e1f19cc,17,56),(0xbee8ce3435662bdd10,18,29),(0xb40e1d222c015a4ab8,18,46),(0x18244e154cbbe01275e,18,47),(0x3438e3a2f6aa7f82ae6,18,51),(0x279ba569d444cc256b8,18,53),(0x963d12adb70a739bfa,19,46),(0x881839313805b253c,20,24),(0x8e208311fa944f1348,20,55),(0x2f8a19a457c125ab80,22,22),(0x9fae52b8dbc592f471c,22,34),(0x5462e99a78c63179e54,22,47),(0x3dca61a16fc94906dbe,22,49),(0x4fa65b2a38f4e67924,22,53),(0x77f529bc1662dbf058,23,46),(0x118dbf18d43672ad900,24,32),(0xb092012f3d39d273e8,24,36),(0xc08ce1fecc63df408,24,40),(0xb44e9e4ccd1d5b2b8,24,41),(0x1f130450c62a2700fa,24,42),(0x9090ac879ea04962e2,24,46),(0x90d34951b15f5c92b50,24,50),(0x1c7f441ecae0247ffee,24,51),(0x2b39e40f3d7a4154c4e,24,53),(0xf2b772d2a265d8bce,26,46),(0x4491aaffb96d763f124,26,52),(0x261c9b04454077aa6b6,26,53),(0xa9e018f0b4a4de1f74,26,56),(0x17c30f9c869de631772,27,47),(0x949e7083baa7ffb7a0,28,53),(0x17332ea0b36527f29a0,29,29),(0x12b061df06be0f09894,29,33),(0x84dc086c0cacadc5d28,29,51),(0x93b64c62ca21b667fc0,29,54),(0x13789119067a66b6720,31,43),(0x21d9359276c27597506,31,46),(0xdba30efb0eba9dfec,32,32),(0x563ba82b231b0984a60,32,49),(0x14301099aeff45b964,33,46),(0x8047d0763f03aa1266e,33,51),(0x2e6547378e0e5cd48d6,33,53),(0x5180cc34f787cc4848,34,38),(0x4f9dc568020d0d9face,34,55),(0x28eee899134ee952172,36,43),(0xe8d3155bfafddca782,36,46),(0x179aea453446638880,38,51),(0x2e08559a19c82645aa,39,54),(0xeab410ef51fe36c41,40,51),(0x36cdabe2939de9bb69,40,54),(0x1e6badae34e78853f9,40,55),(0x3a494b26719655a472,42,43),(0x10ba8ea40bc6f26b68,42,47),(0x3fed4df362d28d7b08,42,51),(0x7e3ac745a2cdea06de4,43,43),(0x118798d06177d265a15,43,54),(0x2d4c5d304f397fb2b1,43,55),(0x187e1ae7069ddfff0b1,46,54),(0x20bcb2913982c7afd99,47,48),(0xaf4dbc966666924f9cf,47,50),(0x4c643e5cff0632d075e,47,55),(0x3fe748b8a415da62450,52,52),(0x1de9374afa80095666e,56,56)]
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
theorem conclusion : AffineWireTree.Solves t15250 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15250

namespace W113Vega13.C00.N15252
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15252
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15252.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1c900,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,18229,0x1011010200111,[.raw 2 0x1d77fd5 17 0x5330a22021d0218021604150f0d013102]⟩,⟨2,92399,0x100101210001,[.raw 2 0x37dddfd 23 0x13601330131060537052f021d0218041602140a030a0f]⟩,⟨2,18477,0x100102111100,[.raw 2 0x37df55f 8 0x131020204012b02]⟩,⟨2,0x2d84b,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,85243,0x1001020111001,[.raw 2 0x1f7f57d 28 0x1340208812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,19053,0x1001102111000,[.raw 2 0x1f5f57f 8 0x135020904012d02]⟩,⟨2,0x1e411,0x1210010000111,[.raw 2 0x1df7fd5 8 0x133020131020904]⟩,⟨2,0x22cc2,0x2110010000111,[.raw 2 0x35f7fd5 8 0x133020135020904]⟩,⟨2,0x30069,0x100101010021,[.raw 2 0x37dddfd 19 0x138020537052f021d0218041602140a030a0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15252.length) := [(7607,0,0),(15286,0,1),(14639,0,2),(15658,0,3),(15263,0,4),(15145,0,5),(14715,0,6),(14912,0,7),(14360,0,8),(14579,0,9),(14985,0,10),(14806,0,11),(14922,0,12),(0x181a78,0,29),(0xf075c,0,51),(0x135c55,0,55),(0x2ee330,0,56),(7299,1,1),(14683,1,2),(15066,1,3),(14809,1,4),(15165,1,5),(14957,1,6),(15298,1,7),(14826,1,8),(14719,1,9),(15171,1,10),(14956,1,11),(14666,1,12),(7617,2,2),(14198,2,3),(14547,2,4),(14715,2,5),(15262,2,6),(15048,2,7),(15584,2,8),(15301,2,9),(14918,2,10),(15057,2,11),(15056,2,12),(0x39da8,2,24),(0x71017,2,29),(56546,2,39),(20052,2,56),(8214,3,3),(15408,3,4),(14610,3,5),(15087,3,6),(15105,3,7),(14443,3,8),(13861,3,9),(14785,3,10),(14322,3,11),(15717,3,12),(0x18cb2,3,32),(0xd0221,3,33),(0x24bf7f,3,34),(0xde593,3,52),(0x2efa96,3,53),(7267,4,4),(14102,4,5),(15965,4,6),(15248,4,7),(15547,4,8),(14142,4,9),(14248,4,10),(14073,4,11),(16350,4,12),(70319,4,55),(7820,5,5),(15251,5,6),(15301,5,7),(14665,5,8),(15050,5,9),(14752,5,10),(14651,5,11),(14607,5,12),(6929,6,6),(14485,6,7),(14408,6,8),(15353,6,9),(15642,6,10),(15769,6,11),(14043,6,12),(7363,7,7),(14461,7,8),(15122,7,9),(15167,7,10),(15186,7,11),(14540,7,12),(7616,8,8),(15595,8,9),(15323,8,10),(15668,8,11),(14645,8,12),(7762,9,9),(14874,9,10),(15095,9,11),(14776,9,12),(0x18275f,9,34),(0x6f4ff,9,56),(7202,10,10),(14319,10,11),(15649,10,12),(7181,11,11),(15700,11,12),(7342,12,12),(0x27112,14,29),(0x48f27,14,34),(57123,14,43),(0x4b645,14,51),(93401,14,56),(87724,17,24),(17093,17,56),(0x5190f,18,47),(40759,18,51),(0x26c9e,18,55),(0x212ce,19,55),(0x37ba2,22,34),(3720,22,39),(0x2beb5,22,43),(0x3e516,22,47),(0x990c7,22,52),(445,23,55),(0x19bbb,24,24),(93523,24,29),(0x35a96,24,43),(11072,24,46),(0x130aa4,24,50),(0x20bee,24,53),(0x345d8,24,55),(0x213b9,24,56),(0x542de,26,55),(23401,27,55),(90238,28,55),(3277,28,56),(0x65dca,29,48),(0x2e67e,29,50),(0x84a03,29,54),(0x1d3c9,29,55),(0x28ce4,29,56),(36753,31,47),(0x2005e,33,51),(97173,33,52),(0x36ffe,33,55),(0xe0064,34,47),(0x47d19,36,47),(6651,39,54),(0x1fe29,43,43),(0xf4817,43,47),(0x958f5,43,52),(0x96429,46,50),(0x8e068,46,51),(0x78872,46,54),(0x11ed84,46,56),(0xd4958,47,48),(0xee36c,47,50),(0x2845a,47,53),(0x88d73,48,51),(0x92cee,48,52),(57004,50,51),(0x589ee,51,51),(50603,51,56),(0x13d10a,52,52),(0xcbd8c,52,53),(0x26033,52,56),(0x30567,54,55),(0x82cdf,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1209,![13,-40,-12,-2,-4,-2,4,20,12,-13,17,10,-14]),(983,![7,1,-9,-9,-40,-10,40,17,21,-11,-27,-32,34]),(119,![15,14,-14,-3,-25,40,0,12,-28,0,-3,-11,-28])]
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
theorem conclusion : AffineWireTree.Solves t15252 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15252

namespace W113Vega13.C00.N15253
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15253
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15253.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1f1e1,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,0x3c1d1,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,52666,0x100101210001,[.raw 2 0x37dddfd 25 0x136013301310605380537052f021d021a021604140a030f11]⟩,⟨2,33237,0x1001020111001,[.raw 2 0x1f7f57d 28 0x1340208812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0x24ab7,0x1210010000111,[.raw 2 0x1df7fd5 8 0x133020131020904]⟩,⟨2,69975,0x2110010000111,[.raw 2 0x35f7fd5 8 0x133020135020904]⟩,⟨2,49203,0x1001102111000,[.raw 2 0x1f5f57f 8 0x135020904012d02]⟩,⟨2,24149,0x1101210001,[.raw 2 0x3f5ddfd 25 0x136020538053705330531052f021d021a021604100a030f15]⟩,⟨2,0x34701,0x120101010011,[.raw 2 0x37dddf5 21 0x53505340533052f14240a230221081d1411013802]⟩,⟨2,32103,0x1110010001112,[.raw 2 0x15f7f57 8 0x133020304013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15253.length) := [(2472,0,0),(3808,0,1),(5997,0,2),(4643,0,3),(5552,0,4),(5748,0,5),(4353,0,6),(5110,0,7),(7127,0,8),(4456,0,9),(5388,0,10),(5903,0,11),(6180,0,12),(0x159578,0,29),(3632,1,1),(6757,1,2),(4547,1,3),(5744,1,4),(4944,1,5),(5477,1,6),(4598,1,7),(4819,1,8),(7176,1,9),(4532,1,10),(4777,1,11),(6360,1,12),(0x1ae8e5,1,56),(2455,2,2),(6204,2,3),(5705,2,4),(5071,2,5),(5858,2,6),(5413,2,7),(3886,2,8),(6255,2,9),(5661,2,10),(5464,2,11),(4375,2,12),(0xe1b22,2,29),(2417,3,3),(5880,3,4),(5384,3,5),(4722,3,6),(4920,3,7),(6453,3,8),(5053,3,9),(4949,3,10),(5562,3,11),(6794,3,12),(0x122b5e,3,26),(0x447c7,3,33),(0x2553a0,3,34),(0x41ff2a,3,36),(0xc221b,3,49),(0x58ab6,3,50),(0xcd289,3,54),(4038,4,4),(4791,4,5),(3607,4,6),(3720,4,7),(4983,4,8),(5866,4,9),(5550,4,10),(7607,4,11),(5274,4,12),(2937,5,5),(5533,5,6),(5774,5,7),(5846,5,8),(4821,5,9),(5556,5,10),(5285,5,11),(5010,5,12),(3465,6,6),(6365,6,7),(5628,6,8),(5287,6,9),(4513,6,10),(3432,6,11),(7181,6,12),(3240,7,7),(6233,7,8),(4870,7,9),(5322,7,10),(4077,7,11),(5850,7,12),(2521,8,8),(4607,8,9),(6447,8,10),(5822,8,11),(3375,8,12),(3742,9,9),(5472,9,10),(5313,9,11),(4960,9,12),(0x4a64b,9,24),(0x41e51,9,29),(0x39e972,9,34),(0xd7a22,9,36),(0x209f2b,9,43),(38381,9,47),(94288,9,49),(3061,10,10),(5881,10,11),(4508,10,12),(3770,11,11),(4597,11,12),(3304,12,12),(16897,14,24),(16605,14,29),(0x36f25,14,51),(25800,18,46),(0x5583e,18,47),(0x5b716,18,55),(62710,19,47),(414,22,39),(0x1eee6,22,47),(0x4784f,22,51),(0x81866,22,52),(0x2771d,24,24),(56116,24,43),(15248,24,46),(0x1cdbe7,24,50),(38827,24,54),(0x603c0,24,55),(0x48125,24,56),(10834,26,39),(0x28bff,26,52),(0xb2af9,26,55),(34363,27,51),(33028,29,33),(75244,29,44),(79124,29,45),(0x9b8f5,29,48),(0x1ad40,29,50),(0xb11a6,29,54),(0xc843c,29,55),(0x3ddd2,31,46),(24438,31,55),(0xc0ac4,34,47),(0x8039f,34,52),(0xd6772,34,55),(0x8a555,34,56),(0x102293,36,55),(19273,39,54),(43644,39,56),(0x4b6d8,43,47),(0xbbbca,43,51),(0x45f3e,43,54),(0x5b7a6,45,51),(0x1f9c9,46,54),(0x18d5d9,47,50),(55517,47,51),(61222,47,54),(0x2f807,48,51),(0x7ed9e,48,55),(0x60ae1,49,55),(0x131b6c,49,56),(0xac928,50,51),(0x89193,50,55),(0x282b6,51,54),(0xb93c8,52,52),(0xc27ce,52,53),(0xa30aa,52,54),(0x43e3a,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(21909,![2,-4,-1,0,-1,-1,0,2,2,-1,2,1,-1]),(303,![16,-40,-14,-1,-6,-5,4,18,16,-14,16,7,-8]),(665,![0,8,-10,-7,-40,12,37,21,-6,-13,-18,-32,13]),(332,![23,-40,-16,3,-4,19,-18,5,29,-38,14,18,-21]),(891,![5,11,2,0,40,-4,-26,-29,-8,8,-3,36,-10]),(566,![35,20,-33,32,-2,-2,21,12,-40,-2,10,3,-32]),(1693,![8,-10,-9,16,14,-5,8,-4,-11,-25,-19,2,40])]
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
theorem conclusion : AffineWireTree.Solves t15253 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15253

namespace W113Vega13.C00.N15262
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15262
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15262.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1de0932f3636dc6d7b8,0x110102000110,[.raw 2 0x35dffd7 23 0x13402053b05390a310f2b0a23021a0219041802120f13]⟩,⟨2,0x8fef17ac25f0dd0596,0x110101000210,[.raw 2 0x35ddff7 21 0x13402053b05390535052b0a23041a041802121411]⟩,⟨2,0x21b33ec64c6473b9da4,0x110101021000,[.raw 2 0x35ddf7f 23 0x13a023c353c34053302290a22021d2e1a041902187d13]⟩,⟨2,0x1c21f5c28e876023c0a,0x120101011000,[.raw 2 0x37ddd7f 19 0x13a02053505330a22021d021604150214140f]⟩,⟨2,0x964e942899092d0a2,0x100120111100,[.raw 2 0x37df55f 25 0xa3c143b05382331192f1422061d0c1a0a18020f2d15012b02]⟩,⟨2,0x4434939b6ab9053266,0x120100110100,[.raw 2 0x37df5df 14 0x13a01350134022208012b020304]⟩,⟨2,0xafb4023ec1e49b634c,0x120101000110,[.raw 2 0x37ddfd7 25 0x13402053b193a0a35142b0a231e22041a0218021602121415]⟩,⟨2,0xda9663dc327e8145e0,0x1210010000111,[.raw 2 0x1df7fd5 8 0x133020131020904]⟩,⟨2,0x855c5ff11abe6ecc40,0x1011010200111,[.raw 2 0x1d77fd5 19 0x53505330a22021d021604150214140f013102]⟩,⟨2,0x982f628222c9b2ec0e,0x1001010110201,[.raw 2 0x1f775fd 8 0x135020134020304]⟩,⟨2,0x1a3969f46a0dedbea2,0x1021010110001,[.raw 2 0x1f775fd 14 0x13a0135012b0222080134020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15262.length) := [(0x97617179f3fc339e374,1,14),(0x382b1b3cf4efbba6d64,3,13),(0x37eafe4085ff30b25f4,3,15),(0x11065eab7f380c53c48,3,22),(0x34541388e0881c3364,3,38),(0x25640395e3292620850,9,20),(0x59c52f6ff932df13460,11,26),(0x1b1ae8d4dc09b262058,13,26),(0x70d05258e4778dc29e,13,51),(0x9ebe87e5a1b92cced4,14,29),(0x69990a27e04c4171c8,14,36),(0x8ce920749bfb6641ce,14,43),(0x10372f06a92dfa4e400,14,51),(0x2802ce816fec5a0e39a,14,58),(0x2ba8445e6751c6e7fb8,14,60),(0x13e3db1c9340d48f0d8,17,29),(0x25504c6ab223640729a,17,60),(0x812a44185919042c00,18,24),(0x147f045c14470936e2c,18,26),(0x2a1928a35c09ee94ae4,18,34),(0x17b8790b79844aaf0d6,18,51),(0x877111cd35fbfeea8,20,22),(0xd11f510517f5a55bdc,20,24),(0x399b9cc745d4ee9b02c,20,57),(0xa15fe35794571efe4c,20,59),(0x5f97fc8f02e567c92c,21,43),(0x272153143d5d9570ca8,21,52),(0x22e0b6e469e14a8a6c,22,39),(0x3b0fcc1db0f053aa130,22,59),(0x1c765b2fbf7a8c52d1c,23,29),(0x1bca3b091d513b2c6fe,23,43),(0x2ecdb846172a6cc9c68,23,60),(0x153900ac0da8440024,24,24),(0xd739de55fe02a9de,24,39),(0x9dd02564de4981c58,24,42),(0x2073d8f8f7096e81fb8,24,59),(0x663cf56bb766a00c90,25,25),(0xcc9c08149dc777ba6,25,47),(0x1270c8d80e530ec29b4,26,26),(0x72dca14d7236d047c4,26,29),(0x62ab3069c8cc0d1c8,26,39),(0xd3f464c4d2695a7e08,27,29),(0xe13862f39293a80db8,28,29),(0x34011fb3ce1246161a0,28,34),(0x1e012379ad1a2e60d7c,28,49),(0xd915f77feacd5ba9e,29,38),(0x16148b1bafd32b632c,29,39),(0x70ae38dcb6d6fb934,29,40),(0x14c444dd4e1724f22c2,29,53),(0x5cb3b30c5f5f880bd3a,29,57),(0x5a8e664bf9613ee831c,31,34),(0x385c6724bc9e16488a,31,43),(0x2ac6ed44dce4e06e7f6,31,51),(0x18af3ce4bc8df0b2a6,32,49),(0x525ba4e37e73c99cb16,33,58),(0x5d7f83eedff76bfae82,33,60),(0x100c0a48ec4e6f5c2c4,34,39),(0x41533f1681d5a170a2,38,43),(0x9b58e6323c7a945c91,38,49),(0x31567f947d65d96b9b,38,52),(0x145faafd35af610016,38,58),(0x1082006313259ab67b,38,59),(0x6cbad45c71e6719f20,38,60),(0x344f60ccd0f15f3c78,39,52),(0x11f02b7233a6ce2dc6,39,53),(0x5bacad1ab57a69e65,39,57),(0xa8fe974361c1a98805,40,43),(0x33ff6682909a78fe0a,40,58),(0x3655356085c7719797,40,59),(0x61e72527fb5b28a54a,41,49),(0x99f21be7a7667ffb64,42,43),(0x6b08860c3fa5b5870,42,52),(0x24c0df9f39e2ed06ef,42,60),(0x41ffa658ec2fa8e71d,46,59),(0x41ffa658ec2fa8e71d,47,47),(0x742ff45fb4e5a960720,47,52),(0x4c4ba8cfa603664527a,49,53),(0xa39d11cd2460141433,53,55),(0x86245ddc978646cacee,53,60),(0x262b0fcb7a33b16875a,56,59),(0xa9618d8685bd69da5e,57,60)]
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
theorem conclusion : AffineWireTree.Solves t15262 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15262

namespace W113Vega13.C00.N15264
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15264
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15264.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x2889e44378408ff063e54e,0x110102000110,[.raw 2 0x35dffd7 23 0x13402053b053905310a2b0a230419041802120a030f13]⟩,⟨2,0x18e8dd1c8431dfca8c5392,0x110101000210,[.raw 2 0x35ddff7 21 0x13402053b05390535052b0a23041a041802121411]⟩,⟨2,0x47cae9589176f03dbb1db0,0x110101020001,[.raw 2 0x35ddffd 27 0x13802373d0f3c1e340f3101273c230420101d201a101922186e17]⟩,⟨2,0x5264dc076d9fae2f979e3a,0x120101010001,[.raw 2 0x37dddfd 17 0x13802053d053c142302180614020e140d]⟩,⟨2,0x1b1664ca5f16112cec7dfa,0x110101021000,[.raw 2 0x35ddf7f 23 0x13a023c353c34053302290a22021d2e1a041902187d13]⟩,⟨2,0x308c49320192ef18270780,0x120101000110,[.raw 2 0x37ddfd7 29 0x134020a3d0a3c0f3b373a1e351e2b0a234622081906180a1606123219]⟩,⟨2,0x399d17a59ef0378131aa98,0x1210010000111,[.raw 2 0x1df7fd5 8 0x133020131020904]⟩,⟨2,0x1c3056a9a082bafa65a6b0,0x100101211000,[.raw 2 0x37ddd7f 19 0x13102053505330a22021d021604150214140f]⟩,⟨2,0x21b08c9eab212f8ca6f290,0x110102001110,[.raw 2 0x35dff57 12 0x13402030401350131012b06]⟩,⟨2,0xde1bfba0f0920c7d843e8,0x100102111100,[.raw 2 0x37df55f 23 0x53905340f310a2c021f021a0218021602111913012b02]⟩,⟨2,0x22f2d3a070478acb47b1f6,0x120100111100,[.raw 2 0x37df55f 27 0xa3d053b053a0f390a34052e5a2202210c20061d0a183c17012b02]⟩,⟨2,0x1857ef6adf84d85e684880,0x1001010111201,[.raw 2 0x1f7757d 21 0x53b05390535052b0a23041a041802121411013402]⟩,⟨2,0x2a20fa50233d7960f9428a,0x1011010200111,[.raw 2 0x1d77fd5 19 0x53505330a22021d021604150214140f013102]⟩,⟨2,0x10bdcf762b87348bcc219a,0x1001012111001,[.raw 2 0x1f7757d 23 0x53b053905310a2b0a230419041802120a030f13013402]⟩,⟨2,0x140e72c57a88996a52601e,0x110120001101,[.raw 2 0x35dff5d 21 0x13b02053d05340531052b0a23021d041904180a11]⟩,⟨2,0xe21f939a39e8cf3a5eb3a,0x1001010121110,[.raw 2 0x1f77757 27 0x373d0f3c1e340f3101273c230420101d201a101922186e17013802]⟩,⟨2,0xee6f848a22aac4c3abd48,0x100101121000,[.raw 2 0x37dd77f 23 0x131020a3c053a0a3505340f33021d0219041802140f13]⟩,⟨2,0x77c88e6363fee6b1547a4,0x110100201110,[.raw 2 0x35dff57 14 0x134022202030601350131012b06]⟩,⟨2,0x1747ba28dea5334a8fbda6,0x1021010111001,[.raw 2 0x1f7757d 29 0xa3d0a3c0f3b373a1e351e2b0a234622081906180a1606123219013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15264.length) := [(0x2c244f8e63402cd15f1d72,9,39),(0x125cdae5ba2c75a01f5391c,11,26),(0x8ef6ac8b28febcce9464f0,13,18),(0x1ed92ebdaf286b97b51968,13,24),(0x4ad14f76b1b8f9710ab09c,13,25),(0x348cf6a231fe7764d21ffc,14,24),(0xb7aba8673997961ba60fd6,14,61),(0x1f9a34b61fbae39abec132,15,59),(0x131fce652397e4d5a691dc,16,53),(0x28db8df9b91b8d80ebb590,17,24),(0x147490adc0ec483b794b5c,17,29),(0x7d8b2d22fd1023d567393c,17,34),(0x12c15cebd4b1f6ba5dd4f56,17,49),(0x1be22e64935ddae7f9b5c,17,61),(0x1f9fa5843b649b38603a4,18,18),(0xc7ddf0b35ab17e008a5a0,18,19),(0x5a76d64bdbcb3755712d1c,18,24),(0x9d143f63f364842f768bc,18,25),(0x8827a042813203b32cb30,18,49),(0x6fd4d795839ed8487b09f4,18,61),(0x71b8e1a077b4eb1b29a93e,19,53),(0x21e3f4a525bfcccca873e8,19,57),(0x2519e276c0e49465ae8472,19,61),(0x48b9d4f583275c31e021e4,20,47),(0x2baab75e00acf2f8f1e94,22,22),(0x57241d3927d6082c729210,22,34),(0x8ca23f76c2a90ce57bda,22,39),(0x2d0cfd2475a3a4761d16ec,22,59),(0x77037c10552441066c5fa8,23,34),(0x2335319d09d7fd1d3bc478,23,58),(0x12f568a3d8deab66b3cd78,24,24),(0x4f71c9f5730393762e6534,24,26),(0x102e5acc89a51256896d4,24,39),(0x11222ea53c50a22541474,24,40),(0x447aaed26b2e0b4036898,24,42),(0x2e2f5fb673656e02ae08a0,25,25),(0x9cff7a036735af7011b94,25,29),(0xf0be25745ceaa14c7bccc,26,26),(0xfd22ccd616494e836a98f8,26,34),(0xc678157ac16d5ad6b61f3c,26,61),(0x40aed55240af30b0b3da34,27,29),(0x1813b901027aeba1d76da0c,28,34),(0x2ee02d66f027965148bee2,28,49),(0x1e7b58373de2b77fc4d4a4,29,29),(0x8851c61c4bd855ee60be,29,38),(0x34a945d93b42ff76b12e7a,29,44),(0x10def21c2fa4d981b9bd6a,29,53),(0x11bfbb12ff62038353b4f8e,29,57),(0xb9d94db855d44ea348bd6c,31,35),(0xc178b45efdf237f6182682,31,61),(0x3ae6b4c5fb6994dd2346b4,32,49),(0x354fa0de48e63b7471fc7c,33,49),(0x740a7f85985a1d036e64d2,33,51),(0x781fba0eb0bbb53ca2fabc,33,61),(0x1c1d5a7a6e93e9dd645f50,34,38),(0x3dd14a7be9564f804d09b0,36,38),(0xabf131d83c5196c3db8e6,38,49),(0xd7d6ef3974caf7962ac2e,38,52),(0x199e3e5f7affe7fddf41c9,38,59),(0x168a50d3982e21f3e9c532,39,52),(0x66c19c7cbd97f4fb7274a,39,53),(0x17b16b0dc88103d3625f31,40,43),(0xbd6986fb7a969426dcd73,40,59),(0xfa8cd3e13aee89d78d47e,40,60),(0x18496cfe2cf9347f8eed0,41,57),(0xb53ee2548e476ae9c6ec1,41,59),(0x16f834324a3434ca92eaf8,42,43),(0x196a1b55f8e1944e8e9ca,42,60),(0x6ba3ce405f253aa7e0a8b,42,61),(0x5a6d0eadb6a0a1da3ba1e9,46,59),(0x7d640afaebaaca9ffa8fa6,51,51),(0x576c9b6db2aeea0ff820e1,53,55),(0x8d8f61b5c7d92e32f2441,56,56)]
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
theorem conclusion : AffineWireTree.Solves t15264 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15264

namespace W113Vega13.C00.N15265
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15265
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15265.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xec21b2,0x1210010000111,[.raw 2 0x1df7fd5 8 0x133020131020904]⟩,⟨2,0x80177b9,0x110102000110,[.raw 2 0x35dffd7 23 0x13402053b053905310a2b0a230419041802120a030f13]⟩,⟨2,0xf91f2c3,0x110101000210,[.raw 2 0x35ddff7 21 0x13402053b05390535052b0a23041a041802121411]⟩,⟨2,0x5153bcb,0x110101021000,[.raw 2 0x35ddf7f 23 0x13a023c353c34053302290a22021d2e1a041902187d13]⟩,⟨2,0xeca7275,0x1110010001112,[.raw 2 0x15f7f57 8 0x133020304013d02]⟩,⟨2,0xd626a,0x100102111100,[.raw 2 0x37df55f 23 0x53905340f310a2c021f021a0218021602111913012b02]⟩,⟨2,0x81377a,0x120101000110,[.raw 2 0x37ddfd7 25 0x13402053b193a0a35142b0a231e22041a0218021602121415]⟩,⟨2,0x2ae7597,0x1001101210001,[.raw 2 0x1f5ddfd 12 0x13d020c04012f0222020306]⟩,⟨2,0xbfe8017,0x110001021011,[.raw 2 0x35fdf75 27 0x13c013301310605380a350f34053305250a22021d04190e181e13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15265.length) := [(0x47c8b,0,0),(0x8fbd0,0,1),(0x8f8dc,0,2),(0x8fd7a,0,3),(0x8f7d7,0,4),(0x8fdee,0,5),(0x8fb7e,0,6),(0x8fb0a,0,7),(0x8f858,0,8),(0x8f8e4,0,9),(0x8fd98,0,10),(0x8f9f3,0,11),(0x8fa95,0,12),(0xe2681f69,0,51),(0x47cc3,1,1),(0x8fbbe,1,2),(0x8f899,1,3),(0x8fca8,1,4),(0x8f825,1,5),(0x8fb70,1,6),(0x8fc2c,1,7),(0x8fc43,1,8),(0x8fbb4,1,9),(0x8f8b6,1,10),(0x8facb,1,11),(0x8fa7b,1,12),(0x89c28e6f,1,14),(0xbd64c55,1,61),(0x47d9b,2,2),(0x8fcfa,2,3),(0x8f8bb,2,4),(0x8fe15,2,5),(0x8f9b6,2,6),(0x8fa1a,2,7),(0x8f9c1,2,8),(0x8f9a8,2,9),(0x8fc06,2,10),(0x8fa9f,2,11),(0x8fb43,2,12),(0x47b06,3,3),(0x8fe15,3,4),(0x8f7af,3,5),(0x8fa82,3,6),(0x8fb88,3,7),(0x8ff17,3,8),(0x8fb3a,3,9),(0x8f616,3,10),(0x8fb3f,3,11),(0x8fb6f,3,12),(0x25c5d6278,3,34),(0x1d037a900,3,58),(0x47c8d,4,4),(0x8fc97,4,5),(0x8fccb,4,6),(0x8fb8d,4,7),(0x8f5c7,4,8),(0x8f9d9,4,9),(0x8fddf,4,10),(0x8faae,4,11),(0x8fa28,4,12),(0x47b3d,5,5),(0x8f918,5,6),(0x8fb73,5,7),(0x9007b,5,8),(0x8fdfe,5,9),(0x8f7c0,5,10),(0x8faab,5,11),(0x8fad2,5,12),(0x47dd8,6,6),(0x8f9f6,6,7),(0x8f98a,6,8),(0x8fbb0,6,9),(0x8face,6,10),(0x8fbc1,6,11),(0x8fac7,6,12),(0x47c38,7,7),(0x8f9f3,7,8),(0x8fb28,7,9),(0x8fbb0,7,10),(0x8fb9f,7,11),(0x8fb2f,7,12),(0x47c98,8,8),(0x8f8a2,8,9),(0x8fea4,8,10),(0x8f9a3,8,11),(0x8fb08,8,12),(0x47c07,9,9),(0x8fb1a,9,10),(0x8fa83,9,11),(0x8fafb,9,12),(0x5c02f776,9,55),(0x2fcbb7fa,9,58),(0xd582d9c8,9,59),(0x47b6d,10,10),(0x8fae5,10,11),(0x8facf,10,12),(0x47d5a,11,11),(0x8fa7e,11,12),(0x6ed7b458,11,52),(0x47d7f,12,12),(0x4e908a30,12,47),(0xc068b6a,14,24),(0x10cfc70,14,29),(0x17dc5ec7,14,43),(0x3c687b9,14,51),(0x22e4fc63,14,52),(0xc50fff6,14,55),(0x24d7720,18,24),(0x196a7a6,18,51),(0x7e12c38,18,58),(0x150568d9,22,47),(0x26366086,22,51),(0x257d9c00,24,59),(0x287cd846,24,61),(0x2ea326a6,26,34),(0x11f68b40,26,51),(0xff1f9ce,27,51),(0x96b70dbd,29,35),(0x38f8551,29,43),(0x13ae33d9,29,52),(0x97f0480,29,53),(0x9c17032,29,57),(0xd9ac326,29,58),(0x4b692fc8,29,61),(0x19fce75,31,52),(0x10f099a4,31,58),(0x1f1fcd12,34,35),(0x4087d306,34,45),(0xc279f2e,34,47),(0x2f26dc2b,34,48),(0xa61ca636,34,49),(0x388c4401,34,57),(0x2f7d644b,34,59),(0x7c234a72,34,60),(0x69b77c06,34,61),(0xad00a23,35,39),(0x2322c21d,35,49),(0x1b689be1,35,55),(0x77870820,35,59),(0xa72b3d53,36,47),(0x24d978f,39,61),(0x23873554,43,43),(0x984d75d,43,47),(0x6ea604d1,43,49),(0x5aa49afa,43,58),(0x34327cb5,43,59),(0x33c68f6d,43,60),(0xd28b3531,43,61),(0x1d54dcea,45,51),(0x26c592c0,47,52),(0x4773de5,47,59),(0x34eecd73,47,60),(0x88e2fef,47,61),(0x6ca2fea1,49,52),(0x80ab105d,49,53),(0x5ad9f43c,49,56),(0x7e6cad4f,49,61),(0x16a74391,51,59),(0x2954daf3,51,60),(0x715387ad,51,61),(0x18e0973f,52,52),(0x13511be1,52,57),(0x421276ea,52,58),(0x3aa768ad,52,59),(0x1f69822c,53,59),(0x799fdb46,55,58),(0x2e5b8f2a,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x70a7b,![10,2,13,20,5,-28,-16,-20,10,40,11,11,4]),(0x2d453e,![27,-16,-4,-10,-17,2,-9,-1,40,-7,0,-11,5]),(0x4bfba,![22,9,-18,-32,40,-12,5,-23,0,-7,-18,16,6]),(0x89a88,![9,-4,-14,-40,-9,38,-6,22,6,-36,1,-30,-31]),(0x3f727,![23,-24,21,-33,17,-35,-2,16,40,14,-31,-3,-1]),(0x3e6bb,![16,15,-37,-25,40,-17,26,-14,-26,-11,-5,15,-1])]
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
theorem conclusion : AffineWireTree.Solves t15265 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15265

namespace W113Vega13.C00.N15266
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15266
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15266.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x5b12c20117e95dac2a3f0,0x110102000110,[.raw 2 0x35dffd7 12 0x1340201350131012b020308]⟩,⟨2,0xc2d8527635e353abfeda4,0x110101000210,[.raw 2 0x35ddff7 8 0x134020135020304]⟩,⟨2,0x2522e982e87afe6cdcc58,0x110101020001,[.raw 2 0x35ddffd 27 0x13802503b733a2333502f05274622121d01841a2e18040f029d15]⟩,⟨2,0xbf9b5ad5f2af11bc2fcc8,0x120101010001,[.raw 2 0x37dddfd 28 0x13802503b733a2333502f05274622121d121a2e187216040f029d17]⟩,⟨2,0x1d8f896153694e6c1ef00,0x110102001110,[.raw 2 0x35dff57 12 0x13402030401350131012b06]⟩,⟨2,0x53257bf732474f5671380,0x100101211000,[.raw 2 0x37ddd7f 19 0x13102053505330a22021d021604150214140f]⟩,⟨2,0x7f20361e15fb133d88d60,0x1210010000111,[.raw 2 0x1df7fd5 8 0x133020131020904]⟩,⟨2,0x423bdac53ce98f320b148,0x1001010111201,[.raw 2 0x1f7757d 8 0x135020304013402]⟩,⟨2,0x2d34084ae73e14becec,0x200101111000,[.raw 2 0x3fdd57f 8 0x131020133020904]⟩,⟨2,0x32707b58381cabbbeec,0x100102111100,[.raw 2 0x37df55f 23 0x53905340f310a2c021f021a0218021602111913012b02]⟩,⟨2,0x3ec684e9b067d60b14114,0x1021010101110,[.raw 2 0x1f77757 28 0x503b733a2333502f05274622121d121a2e187216040f029d17013802]⟩,⟨2,0x8ca1141e33ffa5cc7c8c,0x110110001121,[.raw 2 0x35d7f5d 6 0x13702013b02]⟩,⟨2,0x21b6af7778521e55b38e8,0x120100111100,[.raw 2 0x37df55f 21 0x53a0a3905341e220220021d041802101411012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15266.length) := [(0x3d0a1627e5107d40dd47c,9,39),(0x2be3b1742495b7926453f0,11,26),(0x13833a8c3dc29a9111a88,13,18),(0x49688fd7a6641aad84bc0,14,29),(0x685f1083cf901da039ae8,14,36),(0x8cffdbea6d1b4429d268,14,39),(0xff3ac8b58074298ca001a,14,55),(0x28409de141c390076537c,16,53),(0x7938ba46b20f8fbac2894,16,57),(0x4bf1d8feb0f88c1611330,17,24),(0x1859673a282c182de30ee8,17,49),(0x12ffc25d7cd936c5a056fc,17,51),(0xa753013c9dad0ba68770,18,18),(0x1d432d4af2451eb0b5200,18,24),(0x9525a70ea49f15d26d7d0,18,29),(0x81311195116915c71204,18,39),(0xd45ff2e9f0a360802e4ec,18,59),(0x12ecce89820739adca3088,19,47),(0x1547d4d1206ad92dd6544,19,59),(0x945f1189e06df3320840,22,24),(0x1c481503c0cc230a4954d0,22,34),(0x11c861e8d0ec7d7d71c00,22,39),(0x2079432689d19287e7129c,23,51),(0xba36e82c26d3b7d8e316c,23,58),(0x9bb12d60cbd6dfa7692f8,24,24),(0x4e986afb67aedf5265c08,24,28),(0x708b8fce3d5135d18dd48,24,29),(0x255793232fb4fe3f16698,24,33),(0x2b0b8fb3d943bbe2b69b0,24,34),(0x1677817a5d71ee5ad49b4,24,42),(0x677a98c87e2c3bc377b2c,24,50),(0x99f857703ba73d9c44e00,24,51),(0x3256d9c538fa6b6d86702,24,55),(0x1cf43dd0df44dff181bb8,25,25),(0x4f0b510d3831dfc8e0f18,25,29),(0x9bec4a0149dbe5a649d9c,25,43),(0x2d3bd2cb9dde32cbe8ef0,25,51),(0x1e5eaf661a1eedd27d768,26,26),(0x13a818f4c9c85e6b28f184,26,51),(0x364131ebc3260f9fe19b28,27,34),(0x91923c2a13fc1239410,27,39),(0xefc228c315b60c4c342e8,27,43),(0x16e0cba02ea8ac91b781e4,27,58),(0x187a845469c7f62ab13df8,28,34),(0xaae02cf647bbc21827e5c,28,49),(0x55edf7c579da5672f8b38,29,29),(0x19744dd8f7d627543df8bc,29,53),(0x2277f87de3dd1f874c8ccc,29,57),(0x46c216172b1ed47dfd198,29,58),(0x4315f8f463cf0263c20f4,31,43),(0x4aed92b21c2e2c9b89adc,31,47),(0xf6b06b32c5bf817e63a4,31,51),(0x1c58e80e73daa35c3faa5c,31,58),(0x1fed6a06856bd53ef071c,31,59),(0x128e3fbba3ddc220a3674,32,49),(0x16e9f3d953473e4fa5d840,33,49),(0x1072709640ba335e5e3f10,33,51),(0x18bbfe5943f7c26cad04e4,34,57),(0x1dfe00566e3ee19aeee526,35,55),(0x3ddb5403ae378f926d4ac,36,38),(0x10e217cb73910fae1139e,38,49),(0xfd43174a43f80990f0,38,52),(0x92203fda2ef2bf708a,39,42),(0x116f52ae1138d3bf4b3f8,39,50),(0x1835e42da1ad6c81d3a1c,39,52),(0xa62742c3de70810faba,39,57),(0xb827ce267c780dab1004,40,43),(0x10cccd9a3188025ba4617,40,55),(0x1fa4f1d08ce8603cf2ae2,41,49),(0x1c82a9bc83c61f2784ec8,42,43),(0xb751a670bcebab2fc974,42,47),(0x569f002806af744d8c74,42,58),(0xd2c0863ff1d7a5bdde478,46,51),(0x3c0ed78b5ec0d0496fc9d0,47,52),(0x34942d1a5e7562e74bdc9a,51,51),(0x28bdfbedb3db70271d3796,52,52),(0x153ef1e98e1b1c9289781c,53,55),(0x683ac1b7180795094a243,55,57),(0x283a8841f246875534d9a,56,58)]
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
theorem conclusion : AffineWireTree.Solves t15266 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15266

namespace W113Vega13.C00.N15268
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15268
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15268.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x4d1fb88fd094d1a14488,0x110101011002,[.raw 2 0x35ddd7f 6 0x13602013a02]⟩,⟨2,0x1105d53634d71929a1d9be,0x110101010002,[.raw 2 0x35dddff 8 0x13802013a020304]⟩,⟨2,0x288950b80d098fdb0cdff0,0x110201000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0x8a992f72642b92f86c17a,0x110102000110,[.raw 2 0x35dffd7 12 0x1340201350131012b020308]⟩,⟨2,0x278a7aae351394ee07d04,0x110101000210,[.raw 2 0x35ddff7 8 0x134020135020304]⟩,⟨2,0xf56de539adac69a54499e,0x120101000011,[.raw 2 0x37ddff5 23 0x13b020539052f052e052b0a230a22021d061802160a13]⟩,⟨2,0xc8a653c7797415c25997a,0x1011010200111,[.raw 2 0x1d77fd5 19 0x53505330a22021d021604150214140f013102]⟩,⟨2,0x699dd01c178d3b2ef44be,0x100102111100,[.raw 2 0x37df55f 23 0x53a1e3905343c311930322c01270a1a0c186e13012b02]⟩,⟨2,0x6e92cd830e6a426e0a674,0x120100111100,[.raw 2 0x37df55f 25 0xa3905360a34052f052e32220220021d06180a031915012b02]⟩,⟨2,0xe11bf5608ba1460b95f0c,0x1001010101112,[.raw 2 0x1f77757 8 0x13a020304013802]⟩,⟨2,0x95155b813c27132a89120,0x1210010000111,[.raw 2 0x1df7fd5 8 0x133020131020904]⟩,⟨2,0xbcfed8ba504df304add9c,0x110101210000,[.raw 2 0x35dddff 27 0x14380f340f31052f052e0f2b1e231e22021d08181915013a020304]⟩,⟨2,0x542ada1dcbbea96faceb2,0x100101211000,[.raw 2 0x37ddd7f 19 0x13102053505330a22021d021604150214140f]⟩,⟨2,0x6b5a42507bffcfc2dd32c,0x200101111000,[.raw 2 0x3fdd57f 8 0x131020133020904]⟩,⟨2,0x1dae3419f6ae77a1553f2,0x1001010111201,[.raw 2 0x1f7757d 8 0x135020304013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15268.length) := [(0xbb532ab7de2fa1f597a4,9,39),(0x10404a3baf5f77d60a03ec,11,26),(0xbdb48327149222b17109c,13,13),(0x117a51929b0cb0c5234cf8,13,14),(0xef36707a11f0458abeaa4,13,18),(0x15244f1faaeb708cf02a4,13,24),(0x6de6cd7ef4d1e45b72266,13,51),(0x1c03949b0313ae18a7388,14,24),(0xb078c83f2bc73614c6444,14,46),(0x2c0279c6639de209ad2fe,16,51),(0x2c8c2b2b41a85cd88ff092,16,57),(0x1dd207c1d0ed979300a94,17,17),(0xa7ec612e7baf8ecffcd3e,17,46),(0x3d1411a3f707491cf02d18,17,49),(0x89921df68ef5f0cec90e4,18,26),(0x3e777e6a6cbcc0c76a338,18,29),(0xd34c9fdfc7ec552429540,19,46),(0xb131d69c321f5eac7c120,20,47),(0x94e97cbc261612e4a4d54,22,22),(0x16b81d43cdc417a6645f4,22,39),(0x821fff08d2e28d54a198,22,40),(0x113e6454907dabe0419e82,23,47),(0x2c0279c6639de209ad2fe,23,51),(0x1410f884ddb8bf96b521a4,24,35),(0xb358f0f1f07b4603f9144,24,38),(0x2a2834a493a24a0adc46c,24,39),(0x2735e975f59a63d41a300,24,40),(0x317250026e26bbe766a2,24,42),(0x3ac024a34941130f42530,24,46),(0x1f6c0c123a3df11d6aa178,24,51),(0x4d5e52f917d75643306c74,26,35),(0xddc07da7ebeaeea169a,26,39),(0x2603b926e6a8a3e7bdd1f6,26,49),(0x311faca9faeb15d981ea12,26,51),(0xa6a34eaf7b3f152a7e490,27,35),(0x41e453b891340251c4f68,27,43),(0x4709036171f060e2492b4,27,47),(0x5c2e038bc3557eed14160,28,28),(0xdbcd9afde9a3c8b6e44cc,28,34),(0x2368d6fe43cddaf3785730,28,35),(0xbc621c5a8d1fe69752614,29,29),(0xe500f69347b03ee32a690,29,31),(0x77f3cc18b73062b7fc4a,29,39),(0x120f298bcc4f80453619da,29,49),(0x2245408ef24077115dd288,30,35),(0x31d1320ffdd6d127141a4c,31,35),(0x20ccf17d43fde3fc5f0fa4,31,46),(0x155ca9901990ec055dedea,31,51),(0x23c63f5b131738feb410,32,32),(0x128bb16a0d6a5b373db472,33,46),(0x54cb0959d9c3d39ecfe30a,33,47),(0x1ba6271cd1870759e2dc72,33,51),(0x3ea225c4887bca7af6ce8,34,38),(0x17fbe14ac8f111addd17c,34,39),(0xe11e6631dddc722cfa96,34,40),(0x6f5eb4a43bd8b63e6f9fc,34,42),(0x13fdbf5d8978544747aba,35,39),(0x330f073cea7e54f2232c7,38,47),(0x90cfe33cee8f101dba4f6,38,49),(0xa7cbdf53053b3a5d52bab,38,59),(0x387e5afa5c87cb108bf21,39,47),(0x381c15b50e80907c3968d,39,51),(0x2f03ec3a4f981e9db29c9,39,57),(0x8738a34373081fe577a,40,40),(0x362f785fc01391b59ae36,40,43),(0x1c8f67ec496a91474c117,40,47),(0x1b91c4936c8965c4b63c1,40,54),(0x192a9b86892286bd8435f,40,55),(0x333fc927c2a47aeafc4e7,40,56),(0x729bcbf88b323429b3b76,40,59),(0x2e30d545a7f44cb64c941,41,47),(0xb93c41be1f41346a9d4,41,57),(0x38f83b6851498eb6e6645,42,43),(0x49b8b9b46adef573dcdde,42,46),(0x2921e161ddac1378cc3e1,42,47),(0x6f92e252b0f2119b0c8fa,42,52)]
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
theorem conclusion : AffineWireTree.Solves t15268 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15268

namespace W113Vega13.C00.N15269
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15269
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15269.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x17a05ccff4041a443c178,0x120101010001,[.raw 2 0x37dddfd 14 0x13802013b0134012b022202030a]⟩,⟨2,0xe3f2eebd2b30c3d1c534,0x110101000210,[.raw 2 0x35ddff7 8 0x134020135020304]⟩,⟨2,0x3286f03bb05e5a2eb9f6,0x110102000110,[.raw 2 0x35dffd7 12 0x1340201350131012b020308]⟩,⟨2,0xabe033a54beb3b5b6bc,0x110102001110,[.raw 2 0x35dff57 12 0x13402030401350131012b06]⟩,⟨2,0x52bd51f93a2cb65f794,0x120101000110,[.raw 2 0x37ddfd7 12 0x13402013b0136012b022208]⟩,⟨2,0x494ededb253a7b57e540,0x1021010101110,[.raw 2 0x1f77757 14 0x13b0134012b022202030a013802]⟩,⟨2,0x67df1fb8706e28482b20,0x110101000211,[.raw 2 0x35ddff5 6 0x13202013b02]⟩,⟨2,0xa5156578a3d6ff132b4,0x100102111100,[.raw 2 0x37df55f 23 0x53a1e3905343c311930322c01270a1a0c186e13012b02]⟩,⟨2,0x1b248c92d22e648b7c98,0x120101011001,[.raw 2 0x37ddd7d 12 0x13602013b0134012b022208]⟩,⟨2,0x55ad3e83f46268353d72,0x110101020011,[.raw 2 0x35ddff5 8 0x138020104013b02]⟩,⟨2,0xff27e09f2d34d3c5bc14,0x1210010000111,[.raw 2 0x1df7fd5 8 0x133020131020904]⟩,⟨2,0x20816cabc8902c2b8178,0x1001010121110,[.raw 2 0x1f77757 8 0x13b020104013802]⟩,⟨2,0x21284f608f36f24ba5b2,0x1011010201110,[.raw 2 0x1d77f57 18 0x13b0134012b022202030a013a0138013106]⟩,⟨2,0xcdf4bd8f1124229bedbe,0x1001010121100,[.raw 2 0x1f7775f 8 0x13b020138020104]⟩,⟨2,0x162e1810094d8d0c3d02,0x1001012111001,[.raw 2 0x1f7757d 12 0x1350131012b020308013402]⟩,⟨2,0x85321ea1d531304abb5a,0x120100111100,[.raw 2 0x37df55f 25 0xa3905360a34052f052e32220220021d06180a031915012b02]⟩,⟨2,0x3966f237e276615df79e,0x100101211001,[.raw 2 0x37ddd7d 16 0x13a0136013106013b0134012b022208]⟩,⟨2,0x7701fb7ae5ed5a206ab2,0x100101211000,[.raw 2 0x37ddd7f 19 0x13102053505330a22021d021604150214140f]⟩,⟨2,0x20a42faf97fcfc4f3cee,0x1021010111001,[.raw 2 0x1f7757d 12 0x13b0136012b022208013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15269.length) := [(0xf931e94fdb944aedc82,9,40),(0x14ad1016736a73d562e80,13,18),(0xe9f29a70a34f22271d0,13,43),(0x41d248e6dcd4da7d26f0,14,29),(0x1aba37104097c8a224e14,14,36),(0x17fa22b6916fc0365a4e6,14,51),(0x2894181f1a71da1673c6,16,57),(0x3470648ba5902960185d4,17,49),(0x20b0c102979f81a2844a,17,51),(0x4407bbf014f31dc2ebe8,17,52),(0x13a3ffdc236d6381a984,18,24),(0x560a8946ac7779648ca0,18,47),(0x10310e2a391bb48d41a68,19,46),(0x93a159992a8f2ba2fcee,19,59),(0x43b642e2511b54e9c70,21,49),(0x71ba6cc4bfeae2514f38,22,22),(0x38eab9a8e51b98a7cfb4,22,34),(0x191b51d43cc6ab6ad1c4,22,39),(0x4746c3175db6b18c0766,22,49),(0xf7f9957b280e27989d3c,24,24),(0x243680dcfe7cfb6725b98,24,34),(0x19b9af1e9af3559677a2,24,38),(0x198c23ee11306bfd5e08,24,39),(0x6e534adb6113a0f8d38,24,40),(0x2f69729535992dd02d4,24,42),(0x2603b2f56b10d48da977c,24,51),(0x1b02bbdd3cd8a2e6c24c,25,25),(0x483b0611876acf1f64e8,25,29),(0x2164b0e7af53e395bfc8,25,46),(0x4386d5a9181d9740e5be,25,51),(0x3157281cd961d9c5f1458,26,49),(0x64847e0c6d8a14aae5126,26,51),(0x1ebe041b120e5810b908a,26,58),(0xa5f5212fadfe20814a0,27,39),(0x1bf77e0c2f179a8983e,27,40),(0x566fdbbdf7fbf0f017400,28,34),(0x1711e38e0c41b8ed8a6fe,28,49),(0x10df09e7f3b8bd232fa58,29,29),(0x4d5c953a9ac0c462084c,29,43),(0xc3136bf1d36fb2b3ced0,29,47),(0x13fb78d1b35ceb82de2ec,29,57),(0x12ce83cdc7b30d625d094,29,59),(0x4121a9ef1f6f72a618724,31,34),(0x855709a50d82e7d00d60,31,35),(0x1ad844de76fd478e5d542,31,43),(0x3321a2448f990690f433a,31,46),(0x1d87f3e756e07892f691a,31,47),(0x10da8c22cd064a97864d0,31,51),(0x418ef3678993e6e10d0be,33,49),(0x2408747b0d6c0ede676ce,35,55),(0x2eeae2f91d1652c562fc,36,38),(0x14c41f1d27fbad20fddda,36,46),(0x38b9a1e555aa33a552d4e,36,57),(0x2ffdf53c806dbb988b5a,38,49),(0x9452d601841730f2960,38,52),(0x26276143a044cfe05c1c,39,43),(0x4c2a8e830a71251e0653,39,52),(0xae3683d82a0f5cf137f,39,55),(0x3c3c1b7cf82625aa6c3a,39,58),(0x1fdd9e352d3374b9e975,40,43),(0x23d3a7fdced92dbcaed1,40,55),(0xd7c660dd25b05881212,41,49),(0x22c8cb0c1219ba97c9c3,42,47),(0xa2685b2bc462809a8e7,42,52),(0x53831a041410d0c612367,46,51),(0x136bc92c4c95fee5ea4cb,46,52),(0x10509fb2220d7a596b3e0,46,58),(0x927cce8394dc83c0aca5,47,50),(0x1af735f289faca918bedc,47,55),(0x314ad4f8bbc491531c58,47,56),(0x29df65a0f6b9367e79026,55,57),(0x4870c5d89a27122543d82,55,59),(0x83b50acc50f586164513,58,59)]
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
theorem conclusion : AffineWireTree.Solves t15269 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15269

namespace W113Vega13.C00.N15270
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15270
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15270.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x30d3d4032f7cba54,0x110201000110,[.raw 2 0x35fdfd7 12 0x13402013901360135020308]⟩,⟨2,0x64a75cd371d199b4,0x110101000210,[.raw 2 0x35ddff7 8 0x134020135020304]⟩,⟨2,0x393846200f91820,0x110101001210,[.raw 2 0x35ddf77 8 0x134020304013502]⟩,⟨2,0x10e307699dbc79e0,0x1210010000111,[.raw 2 0x1df7fd5 8 0x133020131020904]⟩,⟨2,0x152f3838f95668ec,0x1011010200111,[.raw 2 0x1d77fd5 19 0x53505330a22021d021604150214140f013102]⟩,⟨2,0x20225e7a1ddbbce8,0x1211010000111,[.raw 2 0x1d77fd5 8 0x133020904013102]⟩,⟨2,0x14a5b0a19f2f5304,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0xbb417f38d318870,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x19daff9f43ed68,0x100101210100,[.raw 2 0x37ddddf 10 0x12c02012b0222020306]⟩,⟨2,0x18f8a1c60d4a7c6c,0x100101211000,[.raw 2 0x37ddd7f 19 0x13102053505330a22021d021604150214140f]⟩,⟨2,0x4584c0394c678af8,0x110201010001,[.raw 2 0x35fddfd 21 0x138020a390534021f021a0218021602110a030f11]⟩,⟨2,0x5725159ca729f60,0x1001120111001,[.raw 2 0x1f5f57d 12 0x13901360135020308012f02]⟩,⟨2,0x2f972ac9a319c54,0x201101111000,[.raw 2 0x3f5d57f 8 0x131020904013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15270.length) := [(0xb34dd7abc10cf918,3,13),(0x2a9e99bcbc7634c4,3,39),(0xb5827ef48848c310,9,27),(0x79de4a56bf0add28,9,31),(0x153a8963d7675d7c0,11,26),(0x3042a19be99f559e,14,29),(0x5e87f54c252e77e4,14,46),(0x9e54a384d759a1bc,14,51),(0x5b2b6f8a9b4aeea0,14,57),(0xd456ffd7a8cda77,16,47),(0xbdb2bb583e3f58,17,29),(0xaaf838f7d1f95150,17,49),(0x399e9479466e89b8,17,51),(0x815b01de6bf16fa8,17,57),(0x23f6005acde13c9a,18,24),(0x30e07f50c1bf2532,18,29),(0x629f1ce4a755d624,18,46),(0x379ccb5ac512105f,19,47),(0x108a082c98539442,20,24),(0x39c2e7900296877,20,47),(0x7a6d6771b5790308,21,34),(0x5cbeabb983d64d0,22,22),(0x4e33ad7185c438,22,24),(0x49c6b8d637193f8,22,28),(0x7822d9dfc3878c38,22,34),(0x289c21235b743920,22,49),(0x723bcc3c85463124,22,55),(0x3f141a023e261058,23,34),(0x23b088aa40c0d54,23,51),(0x321f7f76617f1a68,23,56),(0x4c7947bdc720cb90,24,24),(0x2ff20f8eeea60f0,24,28),(0x25c0ff257537b8b,24,39),(0x46a6aabe7af6e0,24,40),(0x13ee323b1f88a4c,24,42),(0xa2454b8dd8e074fc,24,51),(0x4b450604ab6f543c,24,55),(0x6c0c9564b6e5b49b,25,47),(0x2b0206302ef411cc,25,52),(0x1fa137db62d5d0f0,26,26),(0x42c94785f02a1da8,26,29),(0x13aed91ec06d34c0,26,35),(0x9ae3b510f93b3bf0,26,46),(0x1536a7794fbee5b8,26,47),(0x5e479a434fd06240,26,51),(0x23b088aa40c0d54,27,54),(0xb2672105cd05218,29,35),(0x3eedd27974634443,29,49),(0xb45e59e13f806c8,29,53),(0xdc08991bc7d58318,31,34),(0x803bbb95370b37d8,31,46),(0x55396a0b54c77213,31,47),(0x2a616d529edca250,31,51),(0xf6bfa11a5727666c,31,56),(0xb01e9263b1929408,32,34),(0x81e1a91ab00ae7cc,32,52),(0x846897baa0a441bc,32,57),(0xecc8329c9ab4b3a0,33,35),(0xc8d2d361d4c5a495,33,47),(0x19283afe01384bec,34,44),(0x25d8da02c701f81d0,34,53),(0x107670879225f4a20,35,57),(0x150f84bf02192746,39,47),(0xafc6f51c0593ac,40,54),(0x35424cd4aa11bb4,40,55),(0x1422bf8ecddb5176,40,56),(0x672e167a06be93e,42,56),(0xd8149fc779dfd7d4,43,43),(0x1e236ad1427a717b6,43,57),(0x30036b5cc5771292,44,46),(0x1118b52f7fa56a7c4,46,50),(0x1ef07ce22aeb8230,46,53),(0x968cc943cf02002b,47,57),(0x1560d76410c521b6,51,51),(0x59592c9fd1f4c20c,51,53),(0x8f50e72165f0ec1a,52,52),(0x37854f0e0033aec2,53,54),(0x29bcd9159f2e1e08,53,55),(0x54a5a6d85a71d850,53,57)]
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
theorem conclusion : AffineWireTree.Solves t15270 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15270

namespace W113Vega13.C00.N15271
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15271
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15271.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x42261,0x110101000210,[.raw 2 0x35ddff7 10 0x1340201380136013506]⟩,⟨2,0x28d95,0x110101012001,[.raw 2 0x35dddfd 6 0x13602013802]⟩,⟨2,0x1b109,0x1001010102110,[.raw 2 0x1f777d7 6 0x13802013602]⟩,⟨2,0x1b71e,0x1001010111201,[.raw 2 0x1f7757d 10 0x1380136013506013402]⟩,⟨2,0x198d7,0x100102111100,[.raw 2 0x37df55f 10 0x1380136012c06012b02]⟩,⟨2,0x36620,0x1210010000111,[.raw 2 0x1df7fd5 8 0x133020131020904]⟩,⟨2,11052,0x1011010200111,[.raw 2 0x1d77fd5 19 0x53505330a22021d021604150214140f013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15271.length) := [(43358,0,0),(86774,0,1),(86796,0,2),(86836,0,3),(86807,0,4),(86783,0,5),(86772,0,6),(86761,0,7),(86800,0,8),(86790,0,9),(86775,0,10),(86800,0,11),(86730,0,12),(0x236f00,0,46),(43376,1,1),(86769,1,2),(86749,1,3),(86811,1,4),(86734,1,5),(86812,1,6),(86754,1,7),(86830,1,8),(86666,1,9),(86743,1,10),(86792,1,11),(86821,1,12),(43407,2,2),(86741,2,3),(86750,2,4),(86781,2,5),(86787,2,6),(86781,2,7),(86826,2,8),(86772,2,9),(86776,2,10),(86799,2,11),(86797,2,12),(0x228290,2,34),(0x43c47,2,51),(43372,3,3),(86720,3,4),(86805,3,5),(86832,3,6),(86812,3,7),(86807,3,8),(86703,3,9),(86806,3,10),(86829,3,11),(86884,3,12),(0x712d95,3,34),(0x5b911,3,47),(0x2ec702,3,51),(43348,4,4),(86763,4,5),(86854,4,6),(86773,4,7),(86818,4,8),(86695,4,9),(86840,4,10),(86846,4,11),(86836,4,12),(43422,5,5),(86772,5,6),(86822,5,7),(86809,5,8),(86786,5,9),(86777,5,10),(86762,5,11),(86839,5,12),(43368,6,6),(86756,6,7),(86744,6,8),(86827,6,9),(86761,6,10),(86748,6,11),(86714,6,12),(43416,7,7),(86761,7,8),(86859,7,9),(86781,7,10),(86768,7,11),(86780,7,12),(0x9ce66,7,54),(43368,8,8),(86882,8,9),(86783,8,10),(86759,8,11),(86694,8,12),(43296,9,9),(86743,9,10),(86781,9,11),(87038,9,12),(16528,9,29),(0xe8320,9,34),(0x1f5802,9,36),(43359,10,10),(86755,10,11),(86826,10,12),(43376,11,11),(86765,11,12),(43294,12,12),(0x8a40a,12,24),(0x99e67,12,51),(0x22fa8,14,24),(0x1bb8a,14,29),(0x4c349,14,34),(65263,14,36),(0x1d8c7,18,29),(72772,18,47),(0x2d41b,22,24),(0x3cd36,22,34),(89912,22,47),(0xa8448,22,49),(0x3a736,22,51),(0x47a1a,24,24),(0xa38da,24,35),(3197,24,39),(4369,24,42),(0x2e564,24,43),(0x564b5,24,51),(0x245ed,24,52),(0x34bd9,24,56),(14504,26,49),(79567,27,34),(0xaaaa3,29,35),(14763,29,40),(0x3b991,29,43),(0x6f60f,29,53),(0xb792f,29,56),(0x2ca5d,31,46),(45205,31,47),(1136,31,51),(2732,33,40),(71895,33,49),(0x12e03e,34,45),(0x4529d,34,47),(0x1fcb83,34,53),(0x1a2640,34,56),(0xc4d00,35,49),(0x56411,35,52),(0xfa5d6,35,56),(15588,36,40),(0x3b6a2,36,46),(0x12e0a3,36,47),(0x4c405,36,51),(99327,36,53),(0xcc303,36,54),(0x2e5c1,37,52),(24023,39,47),(9227,39,52),(9655,40,52),(41648,40,54),(0x123ec1,43,43),(0xdf25a,43,47),(0x1de4d2,43,51),(0xedbba,43,53),(0x17afc7,46,49),(0x113fd8,46,50),(0x198830,46,56),(0x11182e,47,48),(0x7d50d,47,49),(0x803cf,47,51),(0xc6bd3,47,52),(0x896f7,47,56),(0x14516f,49,52),(0x26be84,49,53),(0x9c5fa,51,51),(0x2265d9,51,53),(0xc7501,51,56),(0x9987e,52,52),(0x8b5a7,53,55),(0x39a4f,54,55),(0x105e01,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x193b8,![0,3,0,1,4,-4,0,-1,-2,-1,-3,2,2]),(1222,![6,-14,-5,-16,-12,-4,9,9,15,-37,-7,1,40])]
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
theorem conclusion : AffineWireTree.Solves t15271 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15271

namespace W113Vega13.C00.N15272
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15272
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15272.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xbaaf3b2e5b1c904a70,0x110102000110,[.raw 2 0x35dffd7 12 0x1340201350131012b020308]⟩,⟨2,0x18b4e72dacb6cd51c44,0x110101001210,[.raw 2 0x35ddf77 8 0x134020304013502]⟩,⟨2,0x187ef6972edcf93ec4,0x110102001110,[.raw 2 0x35dff57 12 0x13402030401350131012b06]⟩,⟨2,0x2cff96800ce3ad50290,0x120101011001,[.raw 2 0x37ddd7d 21 0x136020a37053505330a2f0a22021d021606141411]⟩,⟨2,0x5b940eb52aac67a4b4,0x1001010111201,[.raw 2 0x1f7757d 8 0x135020304013402]⟩,⟨2,0xbc075d3a19edbed0a4,0x1001102110001,[.raw 2 0x1f5f5fd 27 0xf370a32052b0a240a22021d04180217021214001415012f020304]⟩,⟨2,0x1617652961709a16e2c,0x1001102111001,[.raw 2 0x1f5f57d 25 0xa3705300a24021d02180217021602120a030a000f15012f02]⟩,⟨2,0x1d847fda88acf51d70,0x1001010120110,[.raw 2 0x1f777d7 25 0xa37053405330a2f0a22041d061a0219061802101415013602]⟩,⟨2,0x943c51c496580bf4c0,0x1021010100110,[.raw 2 0x1f777d7 21 0xa37053505330a2f0a22021d021606141411013602]⟩,⟨2,0x1959e0266ed1659e24,0x110112001110,[.raw 2 0x35d7f57 29 0x1931372f192e0127201f0a1d081a0c180a140a030a016e170137020004]⟩,⟨2,0x626fe0971f032e763a,0x2110010000111,[.raw 2 0x35f7fd5 23 0x133020f3705340a24021d02180217021402121e031413]⟩,⟨2,0xfd50ec29e510c53172,0x1210010000111,[.raw 2 0x1df7fd5 8 0x133020131020904]⟩,⟨2,0xca4c0e9d6a2b0b2fb8,0x110110200110,[.raw 2 0x35d7fd7 35 0x193405316e2f01296e2402c022081e0a1d161b141802140a1001b91901370203020006]⟩,⟨2,0x2e74a1740b306db390,0x1001012111001,[.raw 2 0x1f7757d 12 0x1350131012b020308013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15272.length) := [(0x21284bbbeee73aeea00,3,13),(0x72d5fdd24a363ece2c,3,39),(0xc14c9401594797c48c,9,39),(0xe6843b26336bb76ce8,11,26),(0x984018d7e7d2fb7010,13,29),(0x1cbe642cf1b23740154,14,51),(0x1b6edfeda15626c768,16,31),(0x3877eaace6fef323d4,16,51),(0x1889de8182054cd8420,17,29),(0x2411d9f5c28dc526208,18,24),(0x7d99e9e41d224763fa8,18,34),(0xc41626c0a2317240,18,39),(0x8b784773bda092689c,18,46),(0x885e1744d41987a20,18,49),(0x5391663d790eb30562c,18,51),(0x31ca216118f5c2f239c,18,55),(0x104b3e49a7a04fd8c64,19,47),(0x6c57ab47d676bd8e5c8,19,55),(0x55642afeb04c9ffbc0,20,47),(0x22d120426d1271d240,21,24),(0xac6efba4c0fabc8960,21,43),(0xb4f4dd190e3c550380,22,49),(0x9ca6dfb3052adc7f5c,22,51),(0x1b624b6d93b9c1af38,23,24),(0x4c98d3723c704c07d04,23,55),(0x74ab0bc978d074c050,24,26),(0x24f8a334357f00c6cb0,24,30),(0xac8e9d1cb2beaa7150,24,31),(0x54261e765b8e973378,24,32),(0x33d12c1414ed5be1288,24,33),(0x1767b4dcf5cae06888,24,38),(0x51dfc963f33e64824,24,40),(0xd65c0a44cbe58d534,24,42),(0x3b08ffb51159ea3ae0,26,26),(0x29630f40084c3e3e080,26,29),(0x41dc47e3bed16da6210,26,34),(0x1534ea658043961d1c0,26,49),(0xa73a54241d460a65a32,26,51),(0x2cab7666e56a2768548,27,34),(0x18a366fbd196020f02c,27,43),(0x1143e6fa2dde4613dfc,27,47),(0xc2249ff7851adea698,27,55),(0x1d05ba7d487c4e2b328,28,29),(0x374bc9df37df2158598,28,34),(0x13b187c77604eab1f98,28,49),(0x12ac2caebf921a6a080,29,31),(0x7846b903e3c7dbab60,29,33),(0x29df552bb0eabb9b8,29,38),(0xa69630bf0d354d2b018,29,45),(0x1a17afaa1b19e5a45b0,29,49),(0x424ea4c4a17cb7b2f14,29,54),(0x625fec1cbcca9d652a8,31,36),(0x28c3100949517a0fc4,31,40),(0x7e4f3b2fc99e4c0f9dc,31,47),(0x1aa5ebe302a2909774c,31,51),(0x68db8e03f0e26032618,31,55),(0xaa492adf3905739c248,33,49),(0x95c042addab52a84b7e,33,51),(0x694a547beff81eeb5c,34,38),(0x1667a162e88f5479e84,34,39),(0x10f7063a6883b4e180,34,40),(0xb6493481846eae1e30,34,42),(0xcb9849803994be9258,36,40),(0x18682d822d71383122,39,48),(0x24c10301aa9ea3a6dc,39,52),(0xa7feaf3b016cc7b10,39,54),(0x62e8b8c64b83a16fa,39,55),(0x6648ec165cb02e7d98,40,51),(0x24edc49c794a440ed0,42,43),(0x79d259ffe25530377e,42,47),(0x689961050cc30761b1,42,51),(0x2d32e43017ddb9a4ce,42,52),(0x6056469728a2286216,42,55),(0x142e53251b202acb212,43,53),(0x1d54677c3b448bdf93e,47,50),(0x7b0ae46b1d45b830c5,51,51),(0xc9473504fc88c927792,52,52)]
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
theorem conclusion : AffineWireTree.Solves t15272 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15272

namespace W113Vega13.C00.N15273
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15273
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15273.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2805c,0x1001010200110,[.raw 2 0x1f77fd7 10 0x136020131020a020006]⟩,⟨2,0x4355d,0x110101000210,[.raw 2 0x35ddff7 8 0x134020135020304]⟩,⟨2,72698,0x100102111100,[.raw 2 0x37df55f 8 0x131020204012b02]⟩,⟨2,0x217ff,0x1001010111201,[.raw 2 0x1f7757d 8 0x135020304013402]⟩,⟨2,2962,0x1211010000111,[.raw 2 0x1d77fd5 8 0x133020904013102]⟩,⟨2,0x3616c,0x1210010000111,[.raw 2 0x1df7fd5 8 0x133020131020904]⟩,⟨2,80064,0x110101211001,[.raw 2 0x35ddd7d 10 0x131020a020006013602]⟩,⟨2,33273,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020131020204]⟩,⟨2,12502,0x1001010110201,[.raw 2 0x1f775fd 8 0x135020134020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15273.length) := [(2915,0,0),(5481,0,1),(5585,0,2),(5598,0,3),(5870,0,4),(5305,0,5),(5842,0,6),(6023,0,7),(5648,0,8),(5508,0,9),(5578,0,10),(5484,0,11),(6059,0,12),(88783,0,40),(3068,1,1),(5979,1,2),(5564,1,3),(5189,1,4),(5977,1,5),(5339,1,6),(5035,1,7),(5863,1,8),(5765,1,9),(5857,1,10),(5903,1,11),(4889,1,12),(3153,2,2),(5529,2,3),(5230,2,4),(5281,2,5),(5007,2,6),(5338,2,7),(6377,2,8),(5502,2,9),(5479,2,10),(6287,2,11),(5601,2,12),(0x3de7f6,2,34),(97819,2,46),(0x15a624,3,3),(5739,3,4),(5897,3,5),(5778,3,6),(5659,3,7),(5506,3,8),(5750,3,9),(0x3f6d0,3,10),(5557,3,11),(5600,3,12),(0x134901,3,22),(0x8e91b,3,24),(0x1810ab,3,29),(0x8eccd7,3,34),(0x657c8,3,35),(0x2a14a9,3,51),(0x29b727,3,53),(2936,4,4),(5789,4,5),(6144,4,6),(6140,4,7),(5403,4,8),(5652,4,9),(5908,4,10),(5132,4,11),(5839,4,12),(3293,5,5),(5875,5,6),(5089,5,7),(4902,5,8),(6173,5,9),(5759,5,10),(5565,5,11),(4992,5,12),(3211,6,6),(6187,6,7),(4858,6,8),(5762,6,9),(5830,6,10),(4924,6,11),(5829,6,12),(3321,7,7),(5487,7,8),(5402,7,9),(5579,7,10),(5153,7,11),(6573,7,12),(3305,8,8),(5295,8,9),(5194,8,10),(6432,8,11),(6082,8,12),(2948,9,9),(5764,9,10),(5532,9,11),(5307,9,12),(5081,9,29),(2709,9,49),(2753,10,10),(5562,10,11),(5683,10,12),(3126,11,11),(5429,11,12),(0x9b9f8,11,46),(3265,12,12),(92513,12,24),(78609,14,29),(0x104024,14,36),(80040,14,47),(24286,17,46),(21195,17,47),(0x25789,18,47),(0x2d298,22,24),(69022,22,26),(83322,22,29),(0x6eb03,22,46),(0x10a9c3,22,47),(0xe8f42,22,49),(0x5f7d3,22,51),(0x2fe8f,22,54),(0x4b55b,24,35),(0x644b8,24,36),(0x3ef16,24,43),(0x6fd5c,24,46),(0x2fa88,24,47),(0x34630,24,48),(39730,24,49),(0x7f34d,24,53),(0x34794,24,54),(0x2121c,26,43),(56607,26,51),(92451,28,29),(3410,28,40),(0xb393c,29,35),(9333,29,38),(6708,29,40),(0x5860e,29,43),(0xa3b54,29,53),(1255,31,40),(0x870f8,31,46),(0x504c2,31,47),(16980,32,47),(0x27bc4,32,49),(44417,33,51),(0x232de,33,54),(0x2f23e7,34,53),(0xeaf0b,36,51),(42489,36,53),(0xc7130,43,43),(0x204ff8,43,51),(0x5db4c,43,53),(0xd5846,43,54),(0x3d0a1,44,46),(0x78913,46,48),(0x111b22,46,49),(0x5e732,46,51),(0x68bd0,46,53),(0x5e9e2,46,54),(0x1333f1,47,49),(0x74d52,47,51),(0x18d7f8,47,52),(0x17887a,49,52),(0x14bd1f,49,53),(0x4d4bf,51,51),(0x22c8cc,51,53),(0xa8fd5,52,54),(0x7df31,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1451,![9,-35,4,-4,-32,23,-1,12,31,-4,40,-21,-22]),(41592,![4,-1,-2,0,2,-1,-2,2,0,4,1,3,-3]),(403,![14,-17,13,-7,0,-40,-10,26,32,-20,-9,8,36]),(251,![14,-23,-32,4,26,-1,40,37,-33,0,8,-37,20]),(3582,![3,4,28,-2,-9,23,-40,30,-19,20,-21,-26,14])]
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
theorem conclusion : AffineWireTree.Solves t15273 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15273

namespace W113Vega13.C00.N15279
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15279
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15279.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x530a63c9fd2741a0,0x110101021000,[.raw 2 0x35ddf7f 21 0x13a020f330a2c0a22061d0a1a0419061804152311]⟩,⟨2,0x7191a1ce38f39e6c0,0x120101011000,[.raw 2 0x37ddd7f 17 0x13a0205330a22021d0218021604150f0d]⟩,⟨2,0x11427b1ba2702f60,0x1011012000111,[.raw 2 0x1d77fd5 10 0x136012c012b06013102]⟩,⟨2,0x309fa18750f084dc0,0x120100111100,[.raw 2 0x37df55f 12 0x13a0136012c022208012b02]⟩,⟨2,0x2069db6ed0f8cdd00,0x1011010200111,[.raw 2 0x1d77fd5 17 0x5330a22021d0218021604150f0d013102]⟩,⟨2,0x41c37b7e5b58438c0,0x210010001110,[.raw 2 0x3df7f57 19 0x1390205330a2c0a2b0a22021d021806120f0f]⟩,⟨2,0x15e36aedbf791cc20,0x110101001020,[.raw 2 0x35ddf7f 21 0x135020f330a2c0a22061d0a1a0419061804152311]⟩,⟨2,0x1da1b029f0f3eb320,0x110020001110,[.raw 2 0x35fff57 30 0x139020a33322c282b012a022832240e1d14191e18121704155000018719]⟩,⟨2,0x19a309110abfd3040,0x1001010120111,[.raw 2 0x1f777d5 21 0xf330a2c0a22061d0a1a0419061804152311013a02]⟩,⟨2,0xeaf84e04fc20ab60,0x1001010110121,[.raw 2 0x1f775dd 21 0xf330a2c0a22061d0a1a0419061804152311013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15279.length) := [(0xfc8286da4510f3940,0,20),(0x14c213083356fa980,0,40),(0x3b297980971d8580,13,24),(0x17a74c1c2c92eac32,13,44),(0x1d922da345886c400,13,57),(0x1b754a96b58c130c0,14,25),(0x3a0d9b2b9ff9c74a0,14,57),(0x7f96bbbc195010f20,15,57),(0xd3c9bedc7ab9a880,16,24),(0x2f295478db0f29bc0,17,18),(0x8d190335aee9a0b00,17,34),(0x168c519661ccc1fee,17,44),(0x3e989600164b35ba0,17,51),(0x6804afb5cbc958cc0,18,29),(0x3b29b35ce3465d860,18,46),(0x64adbbd85e6739d20,18,51),(0x1610efcea6bdbab14,19,24),(0x159da4658f695abb2,19,44),(0x43e1595784ae3b8e0,19,51),(0xdeb47de04a4807380,21,36),(0x52f98a31a0567b760,21,53),(0x911f6545fa266c80,22,27),(0x1d00aea09936670c0,22,34),(0x199a63b9f68c9b80,22,40),(0x207322c0e4d994fe,22,42),(0xa2baa01d6f9b1240,23,24),(0xe08e024525854bd0,24,26),(0xa38b003325c18a54,24,30),(0x1a60b54704fb37d80,24,31),(0x6ffc8f39656c6181c,24,33),(0x86182837449e9656,24,39),(0xaf286ddc284db4a,24,40),(0x9cf30a13b510d4aa,24,41),(0xa2d66de5f579aec40,24,49),(0x110685f4e55e6cfc2,24,53),(0x3cde99286b6776c0,25,27),(0x4e6697f7d5d4a5480,25,29),(0x2f58fbf234fbc57a0,25,43),(0xba64609b0472756c0,25,44),(0x639e4328183c5bd80,25,51),(0x2e346ce224de02f80,26,51),(0x2970429cb4316b180,26,57),(0x4f7ea18e19ff1c540,27,36),(0x6301bb5af7fbd2820,27,43),(0x4ee966a14318ee7a0,27,57),(0x74cf5fadadbcb00c0,28,34),(0xfe6204f9ecc9f440,29,29),(0xa87f100d2d9cd700,29,31),(0x35baac91a69a200c0,29,33),(0x2dfed1fcc3e0894a0,29,49),(0xfd757ac4e08cec0c0,29,53),(0x53d22260a15005420,29,57),(0x8bfe3ec28446b7380,31,34),(0x237686377d7e47380,31,43),(0x1781fbf5fb2329e60,31,51),(0x338ce7f109df6fc52,32,44),(0xa235a271834aca120,32,49),(0x575e4830d6b7b67b2,33,44),(0xebe632b8bf4344780,33,51),(0x5103f62dc63d18c0,33,52),(0x25a8966dea3ff4faa,35,42),(0x8e710b95f65fb2c40,36,45),(0x28f3dba744201d0c0,36,56),(0xa577c09a4b2dcb20,38,52),(0x22e16d8ee7b2f1a0,38,57),(0x1a715bdc5f69a9b5,39,44),(0x1f47904db4e1c4b0,40,50),(0x9d21f348ff1b6390,40,54),(0x162be8b911a83190,40,56),(0x53b81f665f5c449b,41,44),(0xa6ed8d061c6f84e0,42,43),(0xac4178d32e5850d5,42,50),(0x17539de183d27f360,42,52),(0x193a508028de2d570,42,54),(0xaa1ad9b208c5a0ce3,44,52),(0x1100b917dbd179a60,45,52),(0x1eb78edc339b622fe0,51,53),(0x225cee274efc9de60,53,56),(0x1100b917dbd179a60,55,55),(0xa518bda4e0f0cfd90,55,57),(0x37e18d3077fbc4820,56,56),(0x126cfe6793091e7040,56,58)]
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
theorem conclusion : AffineWireTree.Solves t15279 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15279

namespace W113Vega13.C00.N15280
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15280
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15280.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xe3a94cfc66fae,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13602013102]⟩,⟨2,0x34c9017f0eabe,0x1011010200111,[.raw 2 0x1d77fd5 17 0x5330a22021d0218021604150f0d013102]⟩,⟨2,0x469c2b08b5fc0,0x1011012000111,[.raw 2 0x1d77fd5 10 0x136012c012b06013102]⟩,⟨2,0x2fa02b744be460,0x110101011002,[.raw 2 0x35ddd7f 6 0x13802013a02]⟩,⟨2,0x14a289843f2fd6,0x110101011020,[.raw 2 0x35ddd7f 23 0xa390f350a2e0a2204210220041d061904181913013a02]⟩,⟨2,0x19512625f020c,0x110101211000,[.raw 2 0x35ddd7f 33 0x2839283801af35282e072801fa22018a20121d021a44191018020f03ae19013a02]⟩,⟨2,0xeae74cd28a628,0x100120111100,[.raw 2 0x37df55f 36 0x323a643903db37193302933102ac2c06290428642432221e1d141901dc1804bf1b012b02]⟩,⟨2,0x16c6a615551ea8,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x23213a00815262,0x1001010200111,[.raw 2 0x1f77fd5 33 0x13a022839283801af35282e072801fa22018a20121d021a44191018020f03ae19]⟩,⟨2,0x8487c87096092,0x110101001020,[.raw 2 0x35ddf7f 21 0x135020f330a2c0a22061d0a1a0419061804152311]⟩,⟨2,0x81b6fa6170dc0,0x110020001110,[.raw 2 0x35fff57 29 0x13902193a0f33322c232b02283224101d0a1914181617061514007319]⟩,⟨2,0x2e8e38715af616,0x210010001110,[.raw 2 0x3df7f57 19 0x1390205330a2c0a2b0a22021d021806120f0f]⟩,⟨2,0x8f05c73a1bf12,0x1001010110121,[.raw 2 0x1f775dd 21 0xf330a2c0a22061d0a1a0419061804152311013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15280.length) := [(0x10b6e95b4bd0,13,24),(0x3eae0112b39d22,13,57),(0xb889e1d1cb430,14,29),(0xb5371ec9d2260,14,34),(0x1f02817f184a8a,14,51),(0x1942e131a0b2c0,15,24),(0x27cc185b0c80ca,15,52),(0x2141f9d9450098,17,24),(0x5a59f9aff48564,18,29),(0xb113e5d87595f8,18,46),(0x5e915e04832b9a,18,51),(0x2b59523617482,22,40),(0x33abbd98a280ac,23,35),(0x191eea8b371830,24,29),(0x2be80dc1fa7b60,24,31),(0x5eadccd01f2328,24,33),(0x20210aa4bd36,24,38),(0x64c8618e29f6,24,39),(0x66b476e189204,24,40),(0x9a4062c9cf244,24,41),(0xd38c6cb30d536,24,49),(0xdb07a97b3e8cf0,24,53),(0x5ab223088ad47c,25,29),(0x12c8734fb41dea,25,43),(0x5db90395ef2b30,25,44),(0x4c46cbc6d022e2,25,51),(0x7544eb22b5fd5c,26,44),(0x9880de2055ec6e,26,51),(0x1961292cf0c95c,27,34),(0x70cf10dc91e4c,29,29),(0x6b9ee1cca2a68,29,33),(0x2c607f1175ab58,29,43),(0x63fa935cca6784,29,50),(0x11a05aa276cbbe,29,51),(0xc523642cd98946,29,53),(0x73913c55d857de,29,55),(0x4cc98ccdf73f8,31,34),(0x1df70698e72e04,31,51),(0x14fcecdd4ebb06,31,57),(0x5603079ecf2a34,32,36),(0x28eeb0e33957dc,32,44),(0x753697c3254714,32,49),(0x4b828118ac5ff0,32,53),(0x26b3e44ea1bc9e,32,56),(0x3eb7cad1946a14,33,51),(0x406af659bda038,33,57),(0x2d99e25c248d5c,34,43),(0x1e5487e22e53ce,34,45),(0x1bbae4f363096c,34,50),(0xe0f659e862c5f4,34,54),(0x7e1390d72ef1b8,34,56),(0x27309690f51382,35,42),(0x1a289d2a98fd58c,36,43),(0x1e31738d6aea118,36,47),(0xcb791e8e386dd6,36,54),(0x1312da386b659de,36,56),(0x3ade90dadb978,38,52),(0x91475a8b3477e,38,57),(0x6d99bc340a7ec,40,52),(0x8bf598d2048e3,40,54),(0x18af9794fd89bb,40,56),(0x5ec5238caa5a4,40,57),(0x11ad32f4e1b82f,42,52),(0x115bc082c352805,43,43),(0xcc4a0c945ffda9,43,47),(0xd057ac59ea9a38,44,46),(0x199466407546e5,46,52),(0x56e0bb09b93a51,46,57),(0xff00cd7d62ab6f,46,58),(0x34fa4afc7594ca,49,54),(0xf18d624b3341b3,50,51),(0x1325b22b70b929f,51,53),(0x1073bf8674782c4,52,52),(0x12deec53132b4cd,52,56),(0x51820ece2f59f3,53,54),(0x1b0c730f1fc2213,53,56),(0xe198ecc28c6c,54,57),(0xada86dcc3f73e9,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t15280 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15280

namespace W113Vega13.C00.N15282
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15282
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15282.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,95401,0x1011010200111,[.raw 2 0x1d77fd5 17 0x5330a22021d0218021604150f0d013102]⟩,⟨2,90986,0x1011012000111,[.raw 2 0x1d77fd5 10 0x136012c012b06013102]⟩,⟨2,25126,0x110101011020,[.raw 2 0x35ddd7f 8 0x135020404013a02]⟩,⟨2,0x32fd3,0x110101011002,[.raw 2 0x35ddd7f 6 0x13802013a02]⟩,⟨2,0x1cf59,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x328d7,0x1001010100112,[.raw 2 0x1f777d7 6 0x13a02013802]⟩,⟨2,0x2947a,0x110010001112,[.raw 2 0x35f7f57 6 0x13702013902]⟩,⟨2,35008,0x1210010000111,[.raw 2 0x1df7fd5 8 0x133020131020904]⟩,⟨2,49866,0x100120111100,[.raw 2 0x37df55f 37 0x5d5377d33048d31642f02de2c06290428642401fa22321d141b281902e81806eb1b012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15282.length) := [(11564,0,0),(22897,0,1),(22741,0,2),(23726,0,3),(23092,0,4),(22180,0,5),(22523,0,6),(22804,0,7),(23347,0,8),(23124,0,9),(23148,0,10),(23097,0,11),(22847,0,12),(0xa53e3,0,29),(11346,1,1),(22977,1,2),(22712,1,3),(22786,1,4),(23294,1,5),(23004,1,6),(23264,1,7),(22829,1,8),(22680,1,9),(23211,1,10),(22656,1,11),(22699,1,12),(11518,2,2),(22437,2,3),(22831,2,4),(23405,2,5),(23170,2,6),(22897,2,7),(22709,2,8),(22815,2,9),(22709,2,10),(22845,2,11),(22968,2,12),(0x576b8a,2,53),(12123,3,3),(22858,3,4),(22028,3,5),(21975,3,6),(22592,3,7),(24398,3,8),(23312,3,9),(24126,3,10),(22700,3,11),(22285,3,12),(11369,4,4),(23151,4,5),(22840,4,6),(23019,4,7),(23116,4,8),(22879,4,9),(23333,4,10),(22654,4,11),(22708,4,12),(0x42dd1,4,27),(0x3d9df,4,55),(11626,5,5),(23693,5,6),(23042,5,7),(21545,5,8),(22745,5,9),(21510,5,10),(23488,5,11),(23745,5,12),(11743,6,6),(23033,6,7),(22181,6,8),(22678,6,9),(22353,6,10),(22862,6,11),(23170,6,12),(11141,7,7),(23041,7,8),(23199,7,9),(22324,7,10),(23016,7,11),(23259,7,12),(11762,8,8),(23176,8,9),(23542,8,10),(23235,8,11),(22717,8,12),(11432,9,9),(23463,9,10),(22806,9,11),(22639,9,12),(11403,10,10),(23473,10,11),(23079,10,12),(11182,11,11),(22529,11,12),(11387,12,12),(52672,14,34),(0x2160f,14,36),(0xa0120,14,51),(0x45d13,16,24),(59124,17,24),(0x4ab37,18,29),(0x32695,19,24),(0x35e71,21,24),(0x69ade,22,47),(0x461f9,24,26),(0x1f9d6,24,29),(50214,24,32),(0x3d6f5,24,33),(4892,24,41),(9843,24,42),(0x24fee,24,47),(55675,24,51),(0xa784d,24,55),(0x4a63b,25,29),(0x7447a,25,44),(0x1dac1,25,51),(34353,25,56),(86182,26,29),(0x31b0c,26,47),(0x8250c,26,51),(69042,26,55),(62850,27,46),(15696,29,29),(0x4ed99,29,43),(0x10225b,29,53),(0x5cf38,29,55),(0x27b22,29,58),(0x4e933,32,49),(0x30160,33,47),(0x9b7ef,33,51),(0x6e780,34,43),(0xd8b84,34,47),(0x274bcc,34,50),(0x126134,34,52),(0x70171,34,54),(0x33dd2,34,55),(0x2343dd,34,56),(0xce872,35,36),(0x1e01ac,35,55),(0x6faa40,35,58),(0xe130f,36,43),(0x9c688,36,47),(0x20bbd2,36,54),(0x122b86,36,57),(4047,40,52),(0x190ac2,43,43),(99865,43,56),(0xb5575,44,52),(0x1e0f15,46,49),(0x27f1a,46,51),(0x1468df,46,55),(0xb7e06,46,58),(0xfa946,47,50),(0x1ae0d0,47,52),(0xa8995,47,54),(0x6132f,47,57),(0x61f6f,49,52),(0xb71f9,49,54),(54208,49,56),(0x294e0,51,51),(0xf6a49,51,52),(0x10f639,51,53),(0xec665,51,54),(0x21ca48,51,57),(0x88e2b,51,58),(0x9049b,52,58),(0x640e0,53,54),(0x19a0ae,53,56),(0xf4056,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(583,![11,-21,-5,-16,-18,39,-2,18,15,-13,40,-34,-27]),(75982,![3,0,1,-4,3,-3,1,3,2,0,-1,-2,0]),(749,![17,-4,-11,40,3,-32,-24,-6,32,10,25,1,-12]),(910,![5,13,-8,-17,-3,15,-2,-40,28,17,-10,-10,3])]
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
theorem conclusion : AffineWireTree.Solves t15282 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15282

namespace W113Vega13.C00.N15283
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15283
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15283.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xaf2ca9e1f4fab0aa20,0x120101011000,[.raw 2 0x37ddd7f 17 0x13a0205330a22021d0218021604150f0d]⟩,⟨2,0x640a61e0c9882ccac4,0x110101021000,[.raw 2 0x35ddf7f 21 0x13a020f330a2c0a22061d0a1a0419061804152311]⟩,⟨2,0x14642401529597df8,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13602013102]⟩,⟨2,0x5cedfcb1b19ad3b784,0x1011010200111,[.raw 2 0x1d77fd5 17 0x5330a22021d0218021604150f0d013102]⟩,⟨2,0xdf6037a7e3f78228,0x1011012000111,[.raw 2 0x1d77fd5 10 0x136012c012b06013102]⟩,⟨2,0x397a8d02ff00098e20,0x110020001111,[.raw 2 0x35fff55 19 0x1370205330f310a2c192b0a22021d08180f0f]⟩,⟨2,0x13990d39a26caaa5a8,0x110010001112,[.raw 2 0x35f7f57 6 0x13702013902]⟩,⟨2,0x578ab710b7c4ba3ae4,0x110210001110,[.raw 2 0x35f7f57 29 0x187375f3532340f33142f022914241e22061d041b401801a517013902]⟩,⟨2,0x4d9fd90884ef0e57ac,0x120100111100,[.raw 2 0x37df55f 12 0x13a0136012c022208012b02]⟩,⟨2,0xa6c3870745ff2b78,0x110101001020,[.raw 2 0x35ddf7f 21 0x135020f330a2c0a22061d0a1a0419061804152311]⟩,⟨2,0x10f251e27077901914,0x1001010110121,[.raw 2 0x1f775dd 21 0xf330a2c0a22061d0a1a0419061804152311013502]⟩,⟨2,0x31ec4f33cead604c18,0x1001102111001,[.raw 2 0x1f5f57d 8 0x139020304012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15283.length) := [(0xc98440c9ae2f24d9a8,11,26),(0x7a60c7acd93efd9140,13,24),(0x4a4faddaa452c173c,13,29),(0x108fd6df8a9c74b954,13,51),(0x2ba4d071cf46ee1e84,13,55),(0xdc59d91fe2fc35fc78,15,55),(0x1c00416d0502407488,16,24),(0x4027107bdac7df1098,17,18),(0x2a68333d7e6d5ca442,17,29),(0xa0d6e5d710ef1c0f4,17,49),(0x5aff86033ebd3ea690,17,51),(0x612ff89f2900cf338c,17,53),(0x6ca52741cf382e08ce,18,29),(0x5900e00a67268708a8,18,34),(0x1a22bfafede5937d9c0,18,35),(0x1ef870ff68c9ca7ec78,18,51),(0x9b2b0c3d8a431fac6,19,29),(0x3d0d16f27fe2f23e8c,20,55),(0xd8b9a85941e14c1028,21,36),(0x10dd58b376251c01c50,22,34),(0xa141ff6deae13afe4,22,42),(0x15abb6411bb8d5bbc8,23,34),(0x379b2c1ec4e3704610,24,24),(0xadc973d8e70df3de38,24,26),(0x69d5147f860aae160,24,29),(0x7838548ff8e48a7808,24,30),(0xeba0b8b18e391c73c0,24,33),(0x621b693f08e1f8868,24,39),(0x4794afe134c21f274,24,41),(0x243c1ce307bd207e0f0,24,49),(0x5de64e659f6c619be0,24,53),(0xabeb1684914e125b8,25,27),(0x70a57c1f34d73b1204,25,29),(0x9218e5414dc8b09284,25,47),(0x6430de07207d3b7906,26,29),(0x265322c7517675e14b0,26,49),(0x28ae25c063e1aba839c,26,51),(0x76e36ec19da9199174,26,53),(0x2adb78854a9337d660,27,36),(0x10a149d73edabcd660c,27,43),(0x7766bdc86b5667d470,27,52),(0x4478985a2bb7aadf4c,27,54),(0x29111bd886c404871e,29,29),(0x25da63b222da3f0936,29,33),(0x175ef45b31cbc1e3c95,29,49),(0x513d095aaba06f669b,29,51),(0x152f200443e0e1565c7,29,53),(0x1b16a63f150c60b1d03,29,55),(0x315bd57639cfdf2f898,31,34),(0x36e57bd0015cb01830,31,51),(0x78a4c8f21c5298b22c,31,58),(0x1b569d5a77541eb7388,32,34),(0x1cce217233798ad35f8,32,53),(0x9d2a7da62518cc0118,33,47),(0x109c9f765e8bbce793c,33,51),(0x10c1f9741d2ddc6c4,34,40),(0x244369b7cc60f4a3c,36,40),(0x35b7742a5a69bceeac8,36,43),(0x166df42c44eeb10d0b4,36,45),(0x119c1c4e93704ed720c,36,56),(0x805b0c938b9f9244a,39,52),(0x4de5398de547f20e,40,56),(0xd093f480a70157b02,40,57),(0x15b545d8afc4ccdae6,40,58),(0x23d82a4dd3cb4d5b94,41,52),(0x144d1f1705155c2cc,42,52),(0xd7a00ae6b1b0da2e8,42,54),(0x16c1749e67e4f195a,42,57),(0x16d83345b6feaa80a3a,43,55),(0x2df891bbd7a08c7ebda,44,44),(0x1567eb45b76d488e8bc,44,46),(0xa09305dc34d1c6059a,44,52),(0xcfd0806c8ec77f1b18,44,58),(0x2f5268b4fea9575c140,45,47),(0x1c10ca6cc68e2931da8,47,50),(0x4e2d2fcb1539abf4b76,51,53),(0x296cc6403f299dec2,53,54),(0x3a6d0991f483bffda,54,55),(0x2bc3292b1d18a27e2be,56,58),(0x230351c028e9ba3ae58,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t15283 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15283

namespace W113Vega13.C00.N15284
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15284
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15284.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x27ba3,0x1011012000111,[.raw 2 0x1d77fd5 10 0x136012c012b06013102]⟩,⟨2,78505,0x1001010100120,[.raw 2 0x1f777df 23 0x1380205370535052e0a240221021d021c021a02190f13]⟩,⟨2,0x29e27,0x100102111100,[.raw 2 0x37df55f 10 0x1360131012c06012b02]⟩,⟨2,0x1b8ad,0x1001010200110,[.raw 2 0x1f77fd7 21 0x138020537052e14240a230220061c02190a001411]⟩,⟨2,17638,0x1001010200111,[.raw 2 0x1f77fd5 10 0x1380200040131020a04]⟩,⟨2,10924,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201360131012c06]⟩,⟨2,71789,0x110020001111,[.raw 2 0x35fff55 34 0x137024b387d31192f192e01962c02932b01290428642432221e1d14196e1802ac1b]⟩,⟨2,0x2a83e,0x110101011021,[.raw 2 0x35ddd7d 23 0x5370535052e0a240221021d021c021a02190f13013802]⟩,⟨2,10351,0x110201001011,[.raw 2 0x35fdf75 19 0x13502000405330a2c0a2b0a22021d08180f0d]⟩,⟨2,0x19306,0x1210010000111,[.raw 2 0x1df7fd5 8 0x133020131020904]⟩,⟨2,84689,0x1001010110120,[.raw 2 0x1f775df 10 0x1380204040135020004]⟩,⟨2,1693,0x1001210110100,[.raw 2 0x1f775df 19 0x5330a2c0a2b0a22021d08180f0d0135020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15284.length) := [(11623,0,0),(24046,0,1),(23805,0,2),(24340,0,3),(23048,0,4),(24074,0,5),(22985,0,6),(23311,0,7),(23492,0,8),(24192,0,9),(23614,0,10),(24478,0,11),(22915,0,12),(0x67c09c,0,34),(0xacccb,0,36),(0xa7699,0,43),(0x39a7b9,0,46),(0x1bbbbc,0,47),(11727,1,1),(23669,1,2),(23310,1,3),(24179,1,4),(23474,1,5),(24187,1,6),(23927,1,7),(23872,1,8),(23356,1,9),(23780,1,10),(23144,1,11),(24191,1,12),(11849,2,2),(23513,2,3),(23855,2,4),(23595,2,5),(23938,2,6),(23816,2,7),(23799,2,8),(23535,2,9),(23766,2,10),(23512,2,11),(23921,2,12),(11495,3,3),(24446,3,4),(23282,3,5),(24577,3,6),(24169,3,7),(23910,3,8),(23150,3,9),(23865,3,10),(22835,3,11),(24602,3,12),(11378,4,4),(24218,4,5),(22783,4,6),(23257,4,7),(23420,4,8),(24369,4,9),(23658,4,10),(24707,4,11),(22697,4,12),(11687,5,5),(24259,5,6),(23999,5,7),(23852,5,8),(23366,5,9),(23723,5,10),(23211,5,11),(24352,5,12),(11312,6,6),(23182,6,7),(23406,6,8),(24424,6,9),(23527,6,10),(24733,6,11),(22614,6,12),(11742,7,7),(23607,7,8),(24067,7,9),(23632,7,10),(24260,7,11),(23199,7,12),(11803,8,8),(23921,8,9),(23635,8,10),(23978,8,11),(23457,8,12),(11628,9,9),(23819,9,10),(22992,9,11),(24455,9,12),(11785,10,10),(23864,10,11),(23626,10,12),(0x7edef,10,24),(0x1c578a,10,55),(11260,11,11),(24792,11,12),(11264,12,12),(77315,14,29),(0x5255a,14,36),(0x5ec3e,14,51),(86089,16,24),(94641,18,29),(0x1ea42,18,51),(0x1f924,21,24),(0x32616,22,47),(17106,23,29),(67678,24,31),(0x50714,24,33),(6798,24,39),(24661,24,41),(0x59d81,24,43),(0x9bac5,24,46),(6158,24,47),(0x5129b,24,51),(92593,24,52),(0x33c8e,24,53),(86416,25,29),(2180,25,43),(0x3e61b,25,44),(0x3e54c,26,51),(0x22130,29,33),(0xe0217,29,43),(97360,29,44),(0x2a95c,29,46),(0xec64d,29,49),(0xa0ed8,29,53),(0x2ee0a,32,36),(0x308a3,32,49),(0x38d50,32,53),(0x1bfa7,32,55),(36032,33,46),(0xbaf29,33,51),(0x75358,34,43),(0x132133,34,44),(0x6c36f,34,45),(0x201774,35,44),(0x130e05,36,43),(0x35a9a8,36,44),(0x28e4cd,36,54),(8516,40,50),(5503,40,52),(30291,40,55),(0x22b8da,43,43),(0x74f08,43,44),(0x2b395b,43,51),(0x424e2,44,47),(0x2879b,44,56),(0x78cbd,46,49),(0x2243f,46,50),(60686,46,53),(0xfa241,46,55),(0x7ca4b,47,50),(84361,47,56),(0x2efe13,49,54),(0x32717,50,51),(0x6e5b1,51,51),(0xa0fa9,51,53),(10561,51,54),(0xfb1aa,51,56),(0x8a454,52,52),(0x114993,52,55),(0x32946,53,54),(0x5f335,54,55),(0x180bf2,54,56),(0x4d877,55,55),(0xb0844,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(898,![4,-19,-2,-9,-13,33,-1,8,6,-2,40,-29,-29]),(251,![27,-18,-7,-31,35,-20,38,19,10,-26,5,-39,40]),(0x5ad55,![4,1,-1,0,1,-1,-3,2,-1,3,0,-1,0])]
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
theorem conclusion : AffineWireTree.Solves t15284 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15284

namespace W113Vega13.C00.N15286
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15286
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15286.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x70dae,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201370136013106]⟩,⟨2,51272,0x2010010001111,[.raw 2 0x3df7f55 8 0x138020137020b04]⟩,⟨2,0x35152,0x1010010002111,[.raw 2 0x1df7fd5 8 0x138020131020904]⟩,⟨2,0x218df,0x100102111100,[.raw 2 0x37df55f 10 0x1360131012c06012b02]⟩,⟨2,60586,0x110201001011,[.raw 2 0x35fdf75 19 0x1350200040a3705330a2d0a22021d08180f0d]⟩,⟨2,30285,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13602013102]⟩,⟨2,40738,0x110101001020,[.raw 2 0x35ddf7f 21 0x135020f330a2c0a22061d0a1a0419061804152311]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15286.length) := [(4186,0,0),(7764,0,1),(6690,0,2),(8738,0,3),(7471,0,4),(7623,0,5),(7266,0,6),(6829,0,7),(7357,0,8),(8686,0,9),(7456,0,10),(7645,0,11),(8513,0,12),(0x96741e,0,34),(0x1c06bc,0,46),(0x2474f2,0,47),(0xf14c4,0,49),(0x29a20d,0,51),(0x28767e,0,55),(3396,1,1),(7124,1,2),(7358,1,3),(8057,1,4),(8079,1,5),(7920,1,6),(8051,1,7),(8235,1,8),(7650,1,9),(7380,1,10),(7481,1,11),(7235,1,12),(4372,2,2),(6016,2,3),(8055,2,4),(7870,2,5),(8294,2,6),(8878,2,7),(8277,2,8),(6275,2,9),(7672,2,10),(7621,2,11),(6350,2,12),(0xa7436,2,49),(0x350ca5,2,53),(3857,3,3),(7003,3,4),(8356,3,5),(7714,3,6),(8148,3,7),(7973,3,8),(7973,3,9),(7594,3,10),(6561,3,11),(8110,3,12),(0x19eb67,3,44),(3697,4,4),(7538,4,5),(7742,4,6),(8095,4,7),(7658,4,8),(6948,4,9),(8011,4,10),(7452,4,11),(7239,4,12),(3655,5,5),(7298,5,6),(7017,5,7),(7209,5,8),(8018,5,9),(7761,5,10),(7924,5,11),(8066,5,12),(3757,6,6),(7488,6,7),(7435,6,8),(7431,6,9),(7851,6,10),(7982,6,11),(7469,6,12),(3250,7,7),(6941,7,8),(8133,7,9),(7128,7,10),(8799,7,11),(8186,7,12),(0x664dff,7,56),(3570,8,8),(7842,8,9),(7575,8,10),(8164,8,11),(7985,8,12),(3862,9,9),(8165,9,10),(6654,9,11),(7815,9,12),(0x23148,9,52),(3382,10,10),(8057,10,11),(8102,10,12),(3502,11,11),(6795,11,12),(60249,11,44),(0xc4cda,11,52),(3839,12,12),(73030,15,29),(94066,21,29),(0x71c76,21,34),(0x2b2c7,21,47),(0x2c0f8,22,24),(0x57b68,22,34),(0x12d6cd,22,47),(0x94d2b,23,34),(0x22535,24,24),(74483,24,32),(0x12e826,24,34),(0xdab3e,24,35),(0x87bdf,24,44),(0xe511f,24,47),(0x1ae7e,24,51),(0x15c9b1,24,52),(0x44a4a,24,54),(0x54d96,25,29),(41087,25,43),(53278,25,55),(0xb079d,25,56),(0x1a605,26,32),(0x15f5b6,26,34),(0x1162f7,26,51),(0xb4cc3,26,55),(0x4f61b,26,56),(22059,27,47),(0x3f5fd,27,56),(0x4e36b,28,34),(0x21e03,28,56),(0x28526,29,30),(0x1d66e,29,31),(2216,29,32),(35610,29,33),(0x2043d,29,37),(7368,29,38),(2394,29,41),(0x2653b,29,43),(0x46fc4,29,45),(0x9048f,29,52),(64689,31,34),(0x5d8c5,31,56),(0xeb17c,32,34),(0x35065,32,35),(0xb1ba7,32,53),(0xa10f9,33,34),(17328,34,38),(0x28c0a9,34,45),(0xf1ac6,35,44),(0xbfe7a,35,49),(0x179b56,35,52),(23099,40,44),(0x3e8de4,44,47),(0x586f5,44,53),(0x1bb47e,45,47),(0xe86ae,45,56),(0x1d16e,46,50),(0x69019,47,56),(0x3783a,49,54),(0x183ad9,49,55),(0x127dd2,49,56),(0x2d3bd2,51,52),(50091,51,53),(27703,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(411,![14,-19,-24,-16,-6,16,5,40,23,-21,19,-29,-26]),(70551,![1,1,0,-2,1,-1,1,4,-4,3,-1,-1,0]),(536,![31,4,-40,28,-17,6,-11,-9,-4,23,4,-17,23]),(4659,![2,1,-2,-4,-2,2,2,2,1,-1,-1,-3,1]),(1711,![16,10,-23,-40,-23,17,17,20,6,-11,-12,-28,10]),(0x3ba09,![2,-1,1,0,2,-1,-1,4,0,1,1,-1,-3]),(2147,![13,40,2,15,-30,-18,-18,0,-17,-12,39,-12,3])]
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
theorem conclusion : AffineWireTree.Solves t15286 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15286

namespace W113Vega13.C00.N15288
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15288
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15288.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x2a3103c826a6ac3d5e,0x1012010001111,[.raw 2 0x1df7f55 6 0x13602013802]⟩,⟨2,0x20bef4aba72cf3a928,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13602013102]⟩,⟨2,0x5a0e5d2d4b8e3873fa,0x120101011000,[.raw 2 0x37ddd7f 17 0x1390205330a22021d0218021604150f0d]⟩,⟨2,0x5928044faa8381a94,0x120101011001,[.raw 2 0x37ddd7d 14 0x13902000401370136012f022208]⟩,⟨2,0x43af9919ad64b4a0f2,0x110101021000,[.raw 2 0x35ddf7f 21 0x139020f330a2c0a22061d0a1a0419061804152311]⟩,⟨2,0x2d04474d38b2f108,0x1011010200111,[.raw 2 0x1d77fd5 17 0x5330a22021d0218021604150f0d013102]⟩,⟨2,0x3225cc8149cabe6fe,0x100102111100,[.raw 2 0x37df55f 10 0x1360131012c06012b02]⟩,⟨2,0x7235b25b31a4e2136,0x1011012000111,[.raw 2 0x1d77fd5 10 0x136012c012b06013102]⟩,⟨2,0x4335eed572c2249a56,0x110101001020,[.raw 2 0x35ddf7f 21 0x135020f330a2c0a22061d0a1a0419061804152311]⟩,⟨2,0x33040a2268880c093c,0x110201001010,[.raw 2 0x35fdf77 19 0x1350205330a2c0a2b0a22021d08181e000f0f]⟩,⟨2,0xdf378a293520476ba,0x110201001011,[.raw 2 0x35fdf75 19 0x13502000405330a2c0a2b0a22021d08180f0d]⟩,⟨2,0x142b4c47ac5609a6ac,0x1010010201111,[.raw 2 0x1df7f55 10 0x1360224022306013802]⟩,⟨2,0xd18d3611a65448c64,0x1210010001111,[.raw 2 0x1df7f55 10 0x1360133013106013802]⟩,⟨2,0x183a74ccef4a2feb62,0x110012001111,[.raw 2 0x35f7f55 10 0x1360131012d06013702]⟩,⟨2,0x191d4212eb8d474e48,0x1001010110121,[.raw 2 0x1f775dd 21 0xf330a2c0a22061d0a1a0419061804152311013502]⟩,⟨2,0x1debbea39401eb856,0x1001210110100,[.raw 2 0x1f775df 19 0x5330a2c0a2b0a22021d08180f0d0135020004]⟩,⟨2,0xe0681bd32041a46a2,0x102101110000,[.raw 2 0x37dd5ff 6 0x13802013602]⟩,⟨2,0x1534bf3f455ce2202c,0x100101211001,[.raw 2 0x37ddd7d 14 0x13102000401370136012f022208]⟩,⟨2,0x52038e6930971e54,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201370136013106]⟩,⟨2,0x1861fd2f3c664ad474,0x120100111100,[.raw 2 0x37df55f 12 0x1390136012c022208012b02]⟩,⟨2,0x2f21ec3d11abffd20,0x201101110000,[.raw 2 0x3f5d5ff 10 0x1380201360133013106]⟩,⟨2,0x1b77f9407140d57b80,0x1021100111001,[.raw 2 0x1f5f57d 14 0x13901370136022202000a012f02]⟩,⟨2,0x13090acf0a0c939d68,0x120011000110,[.raw 2 0x37f5fd7 14 0x12f02013901370136022202000a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15288.length) := [(0x472ec961e10e03f526,0,40),(0x999197f137b0f2e26,14,51),(0x103dcda409675258dd6,15,57),(0x139c952f7cedec9102,16,57),(0x63f9952138c76d3e18,17,24),(0x13053b40737187ef2b8,17,51),(0x8ad9db71f4ee1d9314,17,53),(0x196ba0f5e5752b2624,17,57),(0x213ffff99add46884,18,18),(0x32f5e662fc0145a7d0,18,29),(0x14aa58ce04b0845e0d2,18,51),(0x8c8f7952ab10a8b274,18,55),(0x11678348fd0cb29a514,18,56),(0x7da3d9e295d96555e8,21,36),(0x24783de2c79a59e38,21,52),(0x6d19860a808d7d8c8,22,22),(0x16ef65a8b2886d5cadc,22,34),(0x3bc59b7eace4fd86ec,22,53),(0x999197f137b0f2e26,23,51),(0x39aa3a883fbe7136b8,24,26),(0x3551c4dc7e760299c4,24,28),(0x6f8dfb76e2f7463684,24,31),(0x956e47ee433dbe5cc,24,32),(0x2bc25a49e48960d7c,24,38),(0x662677369fd888bde,24,39),(0xc2215f015b2e94e8aa,24,49),(0x1920c52d512b7aaac8,25,25),(0xadad88cc35e5ab380,25,29),(0xe9ab6d27eaacefb336,25,44),(0xefb725295830d71f08,25,51),(0xba7e51b720bf33a23a,25,55),(0x64c7c1f6708ac5e60,26,26),(0x3052c560f86b57f7e4,26,29),(0x21688a42d0da87b96f2,26,51),(0xb1687cdcdb205d7cb6,26,56),(0x390b288ab9e342c090,27,36),(0x13373a9cb4c22c4407e,27,43),(0x2ab356d97cd0433f68,27,45),(0x6f64a7d4b3d81689ce,27,47),(0x4a2cdd3283b30a8da,27,57),(0x7ba01be68704e177c,28,51),(0x2e95b9e4f2c0cf42f0,29,29),(0x159b2099c782b42f8be,29,49),(0x3a0adc163efb0ab2ae,29,53),(0x2cc37744c43cc878940,31,34),(0xc4c4fdd29357e7ac8,31,36),(0x337fe962ae9f7654d8,31,43),(0x15c868eda7a6e663678,31,51),(0xdd9988ecbe463b5be,31,52),(0x27c33ff4eb4186e6e6,31,55),(0x19be0d71b84e472b634,31,57),(0x7efae6cf0457180a48,32,34),(0x5139270dddafeb0a90,32,53),(0x5b174fe63ace8c982e,33,51),(0x28b9b5049c7729232c,33,53),(0x529bf24f6f5e5f372a,33,57),(0x1648f1d489d9f5e6e0,34,38),(0x13a17f07f77a70b194,34,39),(0xb175b7467f32fd3c8,36,42),(0x60318d6b830227488,42,43),(0x40cf32e172d33a4fc,42,47),(0x42488a7419461bd8f,42,50),(0x12b511d255ff043ab6,42,52),(0x827830c9925b72578a,43,50),(0x1d651ced3c22654b7a3,44,44),(0x18c852644234c98196b,47,50),(0x11d69b256b1c1b6234,49,55),(0x7e73aa43613c1afbf3,50,52),(0x116d70ac39f6d0f81d2,51,53)]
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
theorem conclusion : AffineWireTree.Solves t15288 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15288

namespace W113Vega13.C00.N15291
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15291
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15291.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x41b9085455c72a3d97f92cc,0x110201000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0x64e724f5d9464ecaff3ec2,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013b02]⟩,⟨2,0x107f17bdb6e2c3bb785e5c4,0x1001010111120,[.raw 2 0x1f7755f 17 0x53505340a23041a0418020d0a0d013b02]⟩,⟨2,0xa53009f74b10e3c8e0a2ca,0x1012010001111,[.raw 2 0x1df7f55 6 0x13602013802]⟩,⟨2,0xdfabcf81a426afe6fa62,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13602013102]⟩,⟨2,0xa2dad4873f7e7ac22772a,0x1011010200111,[.raw 2 0x1d77fd5 17 0x5330a22021d0218021604150f0d013102]⟩,⟨2,0x4c6f8cec9019f01b197284,0x110101011020,[.raw 2 0x35ddd7f 8 0x135020404013902]⟩,⟨2,0x19a827f999f4a68e30ab7b2,0x1001010200111,[.raw 2 0x1f77fd5 8 0x139020131020a04]⟩,⟨2,0x16caee798666229effdd166,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xca3effa910ee471b1fb0ee,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020137020304]⟩,⟨2,0xa6c044dbc4ac3014c50c,0x1210010001111,[.raw 2 0x1df7f55 8 0x133020304013802]⟩,⟨2,0xb2a21af61ec1f8e95056a8,0x110101211000,[.raw 2 0x35ddd7f 8 0x131020a04013902]⟩,⟨2,0xa29773f257c2a45a4e0408,0x100101211000,[.raw 2 0x37ddd7f 17 0x1310205330a22021d0218021604150f0d]⟩,⟨2,0x79dacc9e749f016c928470,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x36f3c81ccfa7a4d523c16,0x102101110000,[.raw 2 0x37dd5ff 6 0x13802013602]⟩,⟨2,0x449bff281222bc7cf79eb2,0x2110010000111,[.raw 2 0x35f7fd5 8 0x133020137020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15291.length) := [(0x24b60f69754a26f164b632,4,40),(0x458f4d7b58aa6beb11db20,10,40),(0xb974a0de23ec13f4d994f8,13,13),(0xd540b127ff53aaadf22584,13,29),(0x68bbf9600424c46e57cef0,14,24),(0x8cc3197be96ecc272d4a20,14,25),(0x24b2c530a83cc1b9b0f234,14,29),(0x777c96bbfba713646bf1fa,14,46),(0x91521278c2d28d78232e54,14,51),(0x442996fb7936c92a0a0ef94,15,35),(0x42600d5901bff847036db84,15,54),(0x10e934094d8e69c312c42c8,15,58),(0xb7f8d7cbcc4fcafb98272c,16,54),(0xbe803f5ac05d9b2feedd8,17,17),(0x108a6ee80b1c3954a688354,17,46),(0x68b5f16cae8c465d5ffb7ba,17,49),(0x3f05959dc521d3282869988,17,51),(0x6c135104b0619ae592c66c,17,53),(0x7f83ea4233e6f97944b55c,17,55),(0x43a12c8257d5ed736d1a88,17,56),(0xf323df9124f5e3eb9bda58,18,26),(0x1c41ad6a031cc92b4734654,18,29),(0x15dcde7f7f9b55ffa8d63a8,18,46),(0x171b811b45735d005eb0ff2,18,51),(0x693ab93e5ea16de2c5bca0,18,55),(0x10c2f57296c1c4a23fb211c,20,35),(0x5f34f5ca89cd977467153a,20,47),(0x6710e2f52021a8e27c7d8e,21,47),(0x33a57a29bf9897c846b4700,21,59),(0x41ce46affbcb60f9b96284,22,49),(0xb93ab932e546db29c7dccc,23,46),(0x1955922268e10cdbbf3c22a,24,32),(0xbcc8445a24626646d6b830,24,38),(0x8236d79ba8bebef7357ec,24,39),(0x88daf8287f2b1ea9b6296,24,40),(0x9d6027961ced8d2db6aeb0,25,29),(0x75d313d4d26917c202f7a0,25,43),(0x44554932ce663021121c0e,25,58),(0x7f753c4b950cedc27da2160,26,35),(0xd2fae8e01c1a4554a3c49e,26,46),(0x27b477214a910a30ef20f4c,26,53),(0x5af56d859fad3007b258c8,27,46),(0x1e97a35d3bbaefbe0ecb7a,27,53),(0x229b2d8f523ecbc701f7374,27,59),(0x1a06b5388c6160b9101afd8,28,34),(0x3b58c4c76c8904e24ac3ae,28,49),(0xe9d00946d7389260fa0c6,29,40),(0x42bae6ccf6835b93f685406,29,53),(0x5e372eddea848cf81a3204,29,56),(0xa541ea19f2c61718544a6,31,32),(0xdf415322caa603ecad134c,31,35),(0x264b721eb411c3b8775948c,31,51),(0x1a5b1eaedf047fb3bf11e90,32,32),(0xc53703d35daebe149d87e1,32,47),(0x181b4d12bd14d643de409ae,32,49),(0x7c21fbc61240a7beab9e1,32,53),(0x5d95e700a7b57a242f74c60,33,35),(0x307fe62086af9006cfac8ac,33,47),(0x61ad4015b9c890be78a1532,33,51),(0x310ff829fef96d0f574282c,33,53),(0xb7df886c94bf1050f9b442,35,38),(0x420ac0f8f3b0ee07fca125,38,47),(0x7254f9bffedaca70d30f,38,49),(0xaa6e96c2e26011d49a078b,38,53),(0x4dccfc74f3d359496c7b27,39,51),(0x42f04a10dbaeb71de3955,40,40),(0x41cc76a7a1e07555330256,40,47),(0x32a669d42ded6089cf4876,40,58),(0x1d9d319b06eb0050595bc7,41,43),(0x775160d83ee8411a72392,41,47),(0x4d58d29d34b7edb3180693,42,47),(0xdb0c595c8a71aa1e5c2e4,42,55),(0xd4fecf75a8b5da710d6a1,42,59),(0x23b4edc256521fb45de909,49,58),(0x9aa1773068b1dc3c5ce86b6,53,58),(0x2330e43e0d4ab78b50fd4a1,55,55)]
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
theorem conclusion : AffineWireTree.Solves t15291 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15291

namespace W113Vega13.C00.N15292
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15292
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15292.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x863319986fb4b01f88d6,0x1012010001111,[.raw 2 0x1df7f55 6 0x13602013802]⟩,⟨2,0x1ccc3829fb54827dc98c,0x110101000211,[.raw 2 0x35ddff5 6 0x13202013b02]⟩,⟨2,0x5ae11a332a27daef7c60,0x110101002011,[.raw 2 0x35ddff5 8 0x135020004013b02]⟩,⟨2,0x8d51615de733893e406c,0x110102000110,[.raw 2 0x35dffd7 12 0x13402013b0131012b020008]⟩,⟨2,0x7084bcea4d007d3b3e06,0x110101000210,[.raw 2 0x35ddff7 8 0x13402013b020004]⟩,⟨2,0x818e6ee3c0ac043a405c,0x110101011020,[.raw 2 0x35ddd7f 8 0x135020404013902]⟩,⟨2,0x129f0bf6c9651e12a4ea8,0x1001010200111,[.raw 2 0x1f77fd5 8 0x139020131020a04]⟩,⟨2,0x48f78c72a847a12e8ddc,0x2001010111100,[.raw 2 0x3f7755f 12 0x13b02013701350133020008]⟩,⟨2,0x93f8a66082a486b9cc6a,0x1001010112100,[.raw 2 0x1f775df 8 0x13b020135020004]⟩,⟨2,0x1c5a2cb75adf482616f0,0x110101200011,[.raw 2 0x35ddff5 12 0x1320131012b022208013b02]⟩,⟨2,0x8a68a1b5aac1da993f72,0x100102111100,[.raw 2 0x37df55f 13 0x13b01310130012c0209012b02]⟩,⟨2,0x35bcde568362432f009e,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013702]⟩,⟨2,0x414fa0e75f45d978e4c4,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020137020304]⟩,⟨2,0x23b8711849e2e24f24ea,0x100101211001,[.raw 2 0x37ddd7d 14 0x13102000401370136012f022208]⟩,⟨2,0x55cae94b660b0330e5e8,0x2110010000111,[.raw 2 0x35f7fd5 8 0x133020137020304]⟩,⟨2,0x799b715f47843bed480,0x2110010001110,[.raw 2 0x35f7f57 12 0x13b01350133060137020004]⟩,⟨2,0x422a55734d8ee441feba,0x1210010001110,[.raw 2 0x1df7f57 12 0x13b01350133060138020004]⟩,⟨2,0x7db6a57e1c7ab62cd44,0x1001012111001,[.raw 2 0x1f7757d 12 0x13b0131012b020008013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15292.length) := [(0x44bc515210ee206ff16c,0,40),(0x8e8987000653e4970080,13,29),(0x2cf0f2b853aef8dfa354,14,25),(0x46fbeca54a718e263849c,14,34),(0x8fe23a7c26eabd95e8c,14,36),(0x2148452d9a4acd2538df2,14,51),(0x17f3ce92a07f21734e6f8,14,53),(0xd1ecc1c49f0207dd2f0a,15,54),(0x15d0020b45598d4efc680,17,49),(0x398b8de1c1042f2260e96,17,51),(0x87734104501d73b4c76c,17,53),(0x61d26f17003774b33434,17,55),(0x9ba741deafe54a658c98,18,25),(0x6e248c83262ef6304f88,18,29),(0x185bc990c464a02de37f0,18,55),(0x52f881c2f2fb7c584724,20,47),(0x2da70ba575fffdbd084b0,21,36),(0x1be42e5f2c52d2eae244a,21,47),(0xc75a7abd3c3eb113abb0,21,51),(0x3ac2e67fdd02217fcbe6,21,53),(0x44a023a25a3578c63b64,22,24),(0x4457256308c150bc94d54,22,34),(0x15abc4da8d56bd99d0b60,22,47),(0x9319b702fc53afaf418,23,53),(0x1267b634060659b8f20bc,24,32),(0x28d72a09e3e8154a5f2c,24,38),(0x10f44f999ab7500da310,24,40),(0x1322c477fde9b5c6d711a,24,54),(0x7c77bcd0d4a619cc8ccc,25,29),(0xba042fc6cc5d5e094b28,25,53),(0x692621aeb95b3730c52c,25,55),(0x1f5eda7f2636999466f3c,26,35),(0x38ef00855904f617354e4,26,51),(0x27c428ea1953e46ca1416,26,53),(0x1b5aa6662d817e951c990,26,59),(0xe5ec4f66aa14779e624,27,43),(0xad45d3e0f5005bc1f9b4,28,34),(0x12b6e47ea88378cfa460,29,29),(0x1b6a62d7efe25befd3788,29,35),(0x4a19b16272625995c18,29,40),(0x145aba4d8e87e44e3a4c0,29,43),(0xecece227b4d184e4bc38,29,56),(0xb08cdb1e42608964f1b4,29,59),(0x10b4b0818af9dddbcbc20,31,36),(0x120ec24d39514d8f51f3a,31,43),(0x2374b92ee235eadd34eda,31,51),(0xca64a21ef743ff3d7608,32,32),(0xfcd9a4eecfd01299dd20,32,47),(0xaf0dc8172b336e47bf8,32,49),(0x2ef9ff8b91734b235b5f0,33,51),(0xb041501d9fab527ef782,33,53),(0x48c943cec4f94b6b8964,34,40),(0x14f281939a21b391329d4,34,54),(0x2fb4d1f25e2fefc927afc,34,58),(0xc14591da2d023d975efc,36,45),(0x1f1fca08af476d3720556,36,58),(0x1316e9c1fce52f94e3e1,38,51),(0x7bb14b2913c6f126d109,38,53),(0x206205759833d6eb1d2,40,40),(0x21b9c8fab0ea678cf8c4,40,45),(0xae3cdb933dcd909033a,40,54),(0x28c8404ace1928d3d543,40,58),(0x25b48d52e9877e2a5c0c,42,47),(0x4e37ff3de39e892100ba0,43,43),(0x340f040abfa75b27848b0,44,52),(0x15e6cd8bdb8f37db6963,44,55),(0x75c9e2a66838a5eb5631,46,46),(0x410b6ffc565cb3bf909a,46,49),(0x17e0cfab42c9dda837b7b,46,59),(0x219745d0a102d41e3ce0,49,55),(0xb41a4ef30c9f223f34134,53,58),(0x976cbf86f8b9155bcebe,55,55),(0x4ac94196b907d9b14d566,55,57),(0x38ff4455bb7fe5756a14,57,57)]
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
theorem conclusion : AffineWireTree.Solves t15292 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15292

namespace W113Vega13.C00.N15293
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15293
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15293.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x77b43f31ab1c98e40,0x1001010100120,[.raw 2 0x1f777df 14 0x13a0136012c0601350204020006]⟩,⟨2,0x1e25b4f04b25f9a34,0x110101000120,[.raw 2 0x35ddfdf 12 0x13402013a02040203020008]⟩,⟨2,0x528309ecd0adf4c8c,0x1001010200110,[.raw 2 0x1f77fd7 14 0x13a0136012c060131020a020006]⟩,⟨2,0x8da95308ac569ef44,0x1001010200111,[.raw 2 0x1f77fd5 8 0x139020131020a04]⟩,⟨2,0x1e864b4def5da2960,0x110101011120,[.raw 2 0x35ddd5f 29 0x193a05350534052f052e012616210220021d041a02182817013a020004]⟩,⟨2,0x654401db1cf964e00,0x110101211100,[.raw 2 0x35ddd5f 24 0x12a012901280127012614214620141a01af11013a020004]⟩,⟨2,0x5ec313dc67c327668,0x110101211101,[.raw 2 0x35ddd5d 17 0x12a01280a2118200a1a46003c0d013a02]⟩,⟨2,0x4e88d1232f73fc198,0x1011010001211,[.raw 2 0x1d77f75 6 0x13602012c02]⟩,⟨2,0x36b1d224dfaaae7cc,0x1012010001111,[.raw 2 0x1df7f55 6 0x13602013802]⟩,⟨2,0xb43dc0aa872a2ecc,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13602013102]⟩,⟨2,0xa6426d3fa2beecb48,0x1211010000111,[.raw 2 0x1d77fd5 10 0x1380136013306013102]⟩,⟨2,0x24386eb1208dc5894,0x110012000110,[.raw 2 0x35f7fd7 10 0x12f0201370203020006]⟩,⟨2,0xb7f18cc0d84bcbe24,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020137020304]⟩,⟨2,0xcfe4aca3ba360cf6c,0x1001010111021,[.raw 2 0x1f7757d 12 0x13a02040203020008013402]⟩,⟨2,0xb8bb18def6ba88a0,0x1001010101020,[.raw 2 0x1f7777f 25 0x13a0203040f330a2c0a240a210220081d0219041804152313]⟩,⟨2,0x2193dc6d1ed118e68,0x1001102111000,[.raw 2 0x1f5f57f 8 0x137020304012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15293.length) := [(0x41a97e976f1a13d00,0,38),(0x8889aac6399d175d4,0,40),(0x503be6046ff0f9034,0,41),(0x365ba8ba87f8d7a80,13,26),(0x1799b1f501abbdba0,13,29),(0x1073a63c744bf4b958,14,29),(0x8cb8bc47f825746c8,14,33),(0x1f0936399e072df180,14,36),(0xdc396b9ca56659d10,14,51),(0x324d9b9d8d8b7cd478,14,58),(0x90a62335696ee853c,15,45),(0x2833e99ff1c7657bf8,15,54),(0x37e4d9a468726df90,16,24),(0x1e7b6a438d87fca984,17,46),(0x6255a9bcca3660a80,17,49),(0x25dece6c64b7c9e7ac,17,51),(0x19646df2030f6f4380,17,58),(0x4a5c35bad68564dc8,18,26),(0xbab35e711502d4c88,18,29),(0xb64bdb98d4c2cc3e0,18,35),(0x1471228d50f4269f88,18,46),(0x12b13938d497664d8c,18,55),(0x1687a7fb205500cec,18,58),(0xa5460f362e6fd56a0,21,47),(0xe69a9e71612236348,21,51),(0x199314222270a16d94,21,58),(0x2a8dd7e5662ec89b0,22,24),(0xcc77a8efde976cb58,22,47),(0xffd04523cc74b7410,23,29),(0x1b66e745823018b1c,23,43),(0x1c1046304ad315bb0,23,55),(0x533021e27f9e63fb0,24,25),(0x167e1a183bbac7de38,24,30),(0x77e50b60da2964d8,24,31),(0xe379d4d6960db79c,24,41),(0xe945d2f9ab3bf968,24,42),(0x100ffa2e384d8a208c,24,53),(0x10a1bf1fd4298ee494,26,26),(0x1b3196791f741fc134,26,46),(0x1a42b82754d3b72b04,26,51),(0x172405ef2eab30659c,26,58),(0x9ad8d6c0451cba308,27,47),(0x198ee0e681e0193ee0,27,51),(0x4d82e92caec302af0,27,58),(0x2d604a299d9b4fbe8,28,54),(0x7bded48d25bb0ce34,28,58),(0xa3926c29a59a3b2c0,29,29),(0x86e6ee9aa15ef8bf0,29,31),(0xe2d55842e9673d0,29,40),(0x26032147c32319eb0,29,54),(0x1bd2331439398bf518,29,58),(0x551eb1754c16e4bb8,31,32),(0x2c95a7f3006820f9fc,31,43),(0x2d497f33d35bbee620,31,51),(0x8e5bf1cbbb51f8688,31,54),(0x782e38a4a4a317090,32,32),(0x210e44669b77ed480,32,40),(0x2fa25ef4cae37f834c,32,47),(0x214396b51b1047b734,32,49),(0x41dd81f2e528270a0,32,51),(0xa1fb47de262d6fd6c,32,53),(0x1ccf20928b93be97dc,33,51),(0x5312b3efe92622448,35,40),(0x1080ee45599a8e2de,38,51),(0x7b9de53a2b6abb7,40,40),(0x15fe0e6eecb33c196,40,43),(0x1baa81cb1055e1abe,40,45),(0x2d027a4f3e8627e6c,40,54),(0x1b5d89a74f24d93736,43,43),(0x12de6578d8a92743f8,43,45),(0x2c9bfc1eb1618c0d0c,44,51),(0xf0727bf80b3e52a6e,44,55),(0x352e5f3363b375bf4a,47,50),(0x18f2ee466746c727fa,50,52),(0x23d6758571c82cae19,52,52),(0x3ae37083d35a8f3c12,57,58)]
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
theorem conclusion : AffineWireTree.Solves t15293 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15293

namespace W113Vega13.C00.N15297
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15297
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15297.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x262ef8aecf1f28383fc0,0x110201000011,[.raw 2 0x35fdff5 22 0x13902012a01290128012701261421141a461801af11]⟩,⟨2,0x981f2a8b332d490c26c,0x110101000021,[.raw 2 0x35ddffd 23 0x139020a3705360a340a2e0a230a1a0419041802141913]⟩,⟨2,0x9e9d3f2e711e485cb6c,0x120100111100,[.raw 2 0x37df55f 8 0x138022204012b02]⟩,⟨2,0x971491efc9b29716562,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013902]⟩,⟨2,0xccc6e60be33281c237c,0x1001010111120,[.raw 2 0x1f7755f 23 0xa3705360a340a2e0a230a1a0419041802141913013902]⟩,⟨2,0x171b96ad9ae6708d4cc2,0x120101011100,[.raw 2 0x37ddd5f 8 0x13802012b022204]⟩,⟨2,0xc5861d93f7b36d8dc0,0x110101001020,[.raw 2 0x35ddf7f 21 0x135020f330a2c0a22061d0a1a0419061804152311]⟩,⟨2,0x53e147bf59e9392cffc,0x1011010200111,[.raw 2 0x1d77fd5 17 0x5330a22021d0218021604150f0d013102]⟩,⟨2,0x66229be5e2771d1a528,0x1011010201110,[.raw 2 0x1d77f57 23 0x5370534052e0a2302190218041602140f110136020004]⟩,⟨2,0x9dd96d82de1d596c22a,0x200101110000,[.raw 2 0x3fdd5ff 19 0x136020a370a33052b02210218021604120f0f]⟩,⟨2,0x45cd4f75b0b55278042,0x100101210000,[.raw 2 0x37dddff 22 0x13602012a01290128012701261421141a461601af11]⟩,⟨2,0x248cb1f5e5ca850850a,0x100101210001,[.raw 2 0x37dddfd 23 0x13602000405370534052e0a2302190218041602140f11]⟩,⟨2,0x54221a4a40cc329ce9a,0x100101211000,[.raw 2 0x37ddd7f 17 0x1310205330a22021d0218021604150f0d]⟩,⟨2,0x6d4cc500dd4edd63b8,0x100102111000,[.raw 2 0x37df57f 8 0x13102012b020204]⟩,⟨2,0xa6e7fdca6148b2ee5ee,0x1210010000111,[.raw 2 0x1df7fd5 8 0x133020131020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15297.length) := [(0x54672d9d470a887f5c0,0,40),(0x3e4a3e722b642edf74,0,41),(0x2c3e162935a0af0a62,3,40),(0xe6bd7a62e40b1b44ca,3,41),(0x6191a9285dbcf9612b4,13,13),(0x10cac57f9d899b81756c,13,18),(0x1a211c22904e71c595bc,13,46),(0x6cb10c84799c13beb2c,13,55),(0x6d83f0041d3e5732f58,14,24),(0xc765bc02c6bf5450d86,14,43),(0x5ab4af7e4d23409225a,14,51),(0x4532e47ff76427d2fa0,16,51),(0x1157f308c537a3ea27d4,16,56),(0x7487e2e58e4d6e6bb20,17,24),(0x37a9c9c94e62f3e3a2ce,17,51),(0x51617eb464343d0e2be2,17,54),(0x5091bb4178f915ce7f0,18,18),(0x5421a6429bbf13af1b4,18,26),(0x5564398beecceba1bdc,19,55),(0xd9c55f3666ab5b582a8,21,53),(0x1774cfdd50872c7c866,21,54),(0x4532e47ff76427d2fa0,21,55),(0x1d6c67e317d7036d9e0a,21,57),(0xa0f9d217807a9c6b58c,22,22),(0xc5420e144d5e4bdb490,22,24),(0x89fccbd821962a54e4,22,32),(0x1fdba5d9a5f13c92a6f0,22,34),(0x72eec215738e5f921e,22,40),(0x2747bf2f65d86f0f732c,23,54),(0x352bd90b75daf949b08,24,32),(0x1531015bacff7d388bd8,24,35),(0x575aa266cc001123bc0,24,38),(0x3867dc44eda4732ed1a,24,39),(0x23747e3d09fb2fce6e2,24,40),(0x3b5de84645c7ba999c8,25,29),(0x800a1aabd1aa3dc7db2,25,56),(0x67a71f402164dc94ea50,26,35),(0x41b5d146a230bc54815e,26,46),(0x10dd8a64dd80f0873e36,26,51),(0x1075340f16294f11d8c8,26,55),(0x4ad15d8d9f3be62da64,27,35),(0x4bdc28ac6b94b3f0004,27,43),(0x24ed6e4337b63bccc4e,27,53),(0xaaac869ed3e9a232488,27,57),(0x11d9b716e83f404f814,28,28),(0x168af4fc0befceceff0c,28,54),(0xc6b31682b563dd4029a,28,55),(0x738877f2aa7b7cdba98,29,29),(0x24d9820749b5e416b78a,29,49),(0x115a81fbd88a3adb8ec8,29,53),(0xe92c84594ad0a0a8cbe,29,55),(0x1dacb10a6a11b5217bac,30,35),(0x21bbd2c2183ca91c4344,31,35),(0xf308e1816c08934322,31,40),(0x74081a97bfa1cae27fc,31,46),(0x4610fe34d37f5059ee4e,31,51),(0x8581511ef9c20551274,32,32),(0x414e121a1e01cd00d130,32,34),(0x11897ed84e0bf122b978,33,46),(0x12d47166e0cc4224d21e,33,49),(0x10a5d47c95b1ff779612,33,51),(0x3dead9e6971af121c8f2,33,53),(0x73a8d69fcb257c66968,35,41),(0xfb742d09b250d683bf,38,47),(0x51bb40f896625442ea3,38,53),(0x1e4832bdce3334ea27c,38,54),(0x167cace8be07a0e9fb4,39,43),(0x1667e8fca0d773d08e1,39,47),(0x26ee42a3f4410347cc8,39,51),(0x19340fa41961bce49d9,40,43),(0x5019f5db1ff8487fd46,40,56),(0xc208f08953aa41a085,41,43),(0x187c8f80f6c43743408,41,55),(0x23197ebcf8c6b9769d,41,56),(0x4d0a5b23c64667535bc,42,43),(0x2e3f79f398cfe2d9d7,42,55),(0x6f03cb8edb05ac51905,42,57)]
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
theorem conclusion : AffineWireTree.Solves t15297 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15297

namespace W113Vega13.C00.N15298
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15298
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15298.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x26663d07c57650c90,0x110101000210,[.raw 2 0x35ddff7 8 0x134020139020004]⟩,⟨2,0x7478a926407467f0,0x110101000211,[.raw 2 0x35ddff5 6 0x13202013902]⟩,⟨2,0xd2b7c15101f13318,0x110121000011,[.raw 2 0x35ddff5 14 0x1370136012b022402000a013902]⟩,⟨2,0x5bff0c140b39292c,0x1001010111200,[.raw 2 0x1f7757f 6 0x13902013202]⟩,⟨2,0x3c5aa7d34029d936,0x1001010111201,[.raw 2 0x1f7757d 8 0x139020004013402]⟩,⟨2,0x18280eb86c01a01e2,0x120101011100,[.raw 2 0x37ddd5f 8 0x13802012b022204]⟩,⟨2,0x16c4e7e98fde05ba,0x1011012001111,[.raw 2 0x1d77f55 10 0x1390130012b06013602]⟩,⟨2,0x175ac5df3c6ba9d2a,0x1001010112100,[.raw 2 0x1f775df 8 0x139020135020004]⟩,⟨2,0x63965aa00cfce706,0x1011010200110,[.raw 2 0x1d77fd7 14 0x1390134012b0222080131020004]⟩,⟨2,0x513f61af74084d98,0x1011010200111,[.raw 2 0x1d77fd5 17 0x5330a22021d0218021604150f0d013102]⟩,⟨2,0x3fdd07741c8afb32,0x1210010001110,[.raw 2 0x1df7f57 14 0x139013501330601360209020006]⟩,⟨2,0x1d1c62770a3a1fa7c,0x1210010001111,[.raw 2 0x1df7f55 10 0x1330203040136020904]⟩,⟨2,0xf4ac44c7cdb757ee,0x120100111100,[.raw 2 0x37df55f 8 0x138022204012b02]⟩,⟨2,0x3a52dd05f07a2e12,0x111021000011,[.raw 2 0x357dff5 14 0x1370136012b0200080139022404]⟩,⟨2,0x16c3f3f47da67800a,0x100101211001,[.raw 2 0x37ddd7d 14 0x13102000401390134012b022208]⟩,⟨2,0x84399cd89cde72e4,0x1000120111100,[.raw 2 0x1fdf55f 14 0x13902240401370136012b020008]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15298.length) := [(0x236aa10fdab2ffe9a,0,40),(0x129530550675aca0e,0,42),(0x1962131076e916ebe,13,53),(0x8615c1a46d8353c,14,24),(0x1e2f7e60cf23f76c4,14,51),(0x1091ce9f007a36170,14,53),(0x7a418db41b49481e,14,54),(0xadde1a697f63d5ec,17,24),(0x2447bfe63881cdf5c,17,51),(0x676660c8d3658f752,17,54),(0xa6ec5dc6a01bcccc,18,18),(0x114b365263e13a1f0,18,26),(0x20b9ada00421b87e8,18,51),(0x14eb2f05c49a6d536,18,55),(0x253a7194a79b381dc,21,53),(0x49bdc1ef9a90ba408,21,54),(0x289d94ddd874c3c04,22,22),(0x5b6fdfcda762fb61c,22,24),(0x4bc999d5d59540020,22,34),(0xa287e056430f7fa36,22,47),(0x468279a570c5d44e,22,55),(0xed9a572050660594,23,51),(0x18240db98be3034d6,23,53),(0x131e6c9bb0a9d6b2c,24,24),(0x5cb4289645f4823a,24,38),(0x4116477f3fa33ad8,24,55),(0x1c987f2586a8fb5a8,24,57),(0x4a2ff4f6ac1ebed4,25,29),(0x12d20d819442ac734,25,46),(0x39c35a78ec0725abc,25,53),(0xbabdf5ca1aa05e3c,26,26),(0x118024e341cf6ac28,26,29),(0x28295cb8bc3d2d3ec,26,34),(0x76809c39c3e802ffc,26,35),(0x67f13bfd3b7db19ea,26,46),(0x879f5676a375738cc,26,51),(0x6f90e6e741b9e1e0,26,54),(0xa340b3add63acf5c,26,57),(0x1312391b520ce491c,27,54),(0x1a330f751a3f0e12c,28,29),(0x367c5863617968b7a,28,54),(0xde8b03db7b6d24cc,28,55),(0x70c32578cbad39d8,29,29),(0x7ff932993699e2db4,29,35),(0x834ab3f795def7560,29,57),(0x12249e8c79633890,31,40),(0xb92ac6ca3817affe,31,46),(0x7d5159070e3c87022,31,51),(0x13a8113213ce77eda,31,52),(0x2688f648d6efc918,31,53),(0x311849c623e3022a0,31,54),(0xb00d7c5c1b5e96ec8,32,34),(0x5d53be8d599df244c,32,36),(0xd9e9db5d4137f0da,32,47),(0x17194fa887ed65bf6,33,46),(0x58c8f58f63b5ffdec,33,53),(0x23fe83f5cd7eb9928,33,54),(0xb9bd5d770ecb0e1a2,34,57),(0x2734d6ee3494c71c,36,40),(0x1840da162b16ecb2e,38,53),(0x21321e45c4f407db,39,51),(0xfc84fa0f0224901,40,51),(0x8f0bad67162ea60,40,53),(0x7e258471057e42a,40,55),(0x8e587142531b9598,40,56),(0xb365e2cc2d2cdee0,42,43),(0x1ccdb7b35af7c3da,42,45),(0x20a5a06311f434ae7,43,43),(0xab22561612acf3e5,43,46),(0x1c0723cb309b46365,45,53),(0xb8bd2c2731f2c9fc,46,46),(0x9b3018cce98566d21,46,51),(0x76ecee0568ad4fe7b,50,52),(0x4307f505e5f28e0ee,51,57),(0x46d7a28f273995276,52,52),(0x47a7d39fa9bbc30b,55,55)]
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
theorem conclusion : AffineWireTree.Solves t15298 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15298

namespace W113Vega13.C00.N15299
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15299
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15299.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x214b8,0x1011010200111,[.raw 2 0x1d77fd5 17 0x5330a22021d0218021604150f0d013102]⟩,⟨2,0x216be,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013102]⟩,⟨2,81919,0x110101000120,[.raw 2 0x35ddfdf 10 0x1340201380204020306]⟩,⟨2,91135,0x1001010200111,[.raw 2 0x1f77fd5 10 0x1380202040131020a04]⟩,⟨2,49622,0x100102111100,[.raw 2 0x37df55f 8 0x131020204012b02]⟩,⟨2,61225,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013802]⟩,⟨2,81369,0x1001010111021,[.raw 2 0x1f7757d 10 0x1380204020306013402]⟩,⟨2,94662,0x110101011020,[.raw 2 0x35ddd7f 10 0x1350204040138020204]⟩,⟨2,0x1caa5,0x110101011120,[.raw 2 0x35ddd5f 19 0x535053402210220021a0218020d0a0f013802]⟩,⟨2,42672,0x110201001011,[.raw 2 0x35fdf75 17 0x13502000405360533021d061802150a0b]⟩,⟨2,20096,0x1211010000111,[.raw 2 0x1d77fd5 8 0x133020904013102]⟩,⟨2,86618,0x1210010000111,[.raw 2 0x1df7fd5 8 0x133020131020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15299.length) := [(20350,0,0),(40712,0,1),(40538,0,2),(40469,0,3),(0x32d7e9,0,4),(40478,0,5),(40583,0,6),(40484,0,7),(40475,0,8),(40511,0,9),(0x273e36,0,10),(40589,0,11),(40486,0,12),(0x56a271,0,34),(0x2d0e17,0,36),(77610,0,40),(0x34c18,0,43),(0x5eaecf,0,46),(0x13ae5b,0,55),(20349,1,1),(40490,1,2),(40509,1,3),(40537,1,4),(40447,1,5),(40588,1,6),(40476,1,7),(40544,1,8),(40652,1,9),(40578,1,10),(40559,1,11),(40426,1,12),(20623,2,2),(40180,2,3),(40033,2,4),(40195,2,5),(40562,2,6),(40474,2,7),(41173,2,8),(40190,2,9),(40492,2,10),(40683,2,11),(41248,2,12),(0xc4c14,2,36),(0x76a776,2,51),(0x397dd9,2,53),(0x24a07a,2,54),(20463,3,3),(40949,3,4),(40822,3,5),(40543,3,6),(40674,3,7),(40295,3,8),(40915,3,9),(40621,3,10),(40504,3,11),(40142,3,12),(0x31335,3,29),(0x99f13,3,35),(0x24a84f,3,55),(20501,4,4),(40911,4,5),(40565,4,6),(40661,4,7),(40136,4,8),(40876,4,9),(40615,4,10),(40529,4,11),(40075,4,12),(66664,4,55),(20652,5,5),(40302,5,6),(40921,5,7),(39655,5,8),(40111,5,9),(40596,5,10),(40537,5,11),(40617,5,12),(20328,6,6),(40456,6,7),(40919,6,8),(40922,6,9),(40522,6,10),(40515,6,11),(40424,6,12),(20337,7,7),(40237,7,8),(40220,7,9),(40544,7,10),(40591,7,11),(40656,7,12),(20926,8,8),(41267,8,9),(40509,8,10),(40589,8,11),(40617,8,12),(21038,9,9),(40614,9,10),(40414,9,11),(39430,9,12),(0x2aa58,9,47),(20281,10,10),(40525,10,11),(40524,10,12),(0x2b4f05,10,45),(20281,11,11),(40757,11,12),(20812,12,12),(0x2a37d,12,24),(54151,13,24),(0x3cdf7,14,24),(0x2a8c9,14,29),(58727,14,36),(0x6d437,14,43),(0x39ee6,14,47),(0x34233,14,51),(32954,14,53),(0x71ee0,14,54),(0xf56de,14,56),(77160,15,24),(31547,18,29),(0x22720,20,24),(0x3d88b,21,24),(32611,22,55),(86585,23,29),(44179,24,27),(86794,24,31),(0x42725,24,33),(2296,24,38),(3196,24,39),(0x102101,24,46),(0x877d6,24,47),(51368,26,26),(64815,26,35),(0x458a4,26,51),(6620,26,55),(0x5d966,28,47),(73785,29,31),(80561,29,33),(13194,29,46),(0x770a5,29,49),(0x4e33a,29,53),(0x4f976,31,51),(0x766a6,32,47),(0xc59ee,32,53),(39695,32,54),(0xdb4ae,33,43),(0x3c732,33,46),(0x5bc8d,33,51),(11119,33,55),(0xd5804,34,55),(0x1030cd,36,55),(0x18d9e4,43,43),(0x2f6181,43,51),(0x1630fa,43,53),(0x14ee0f,43,54),(0x7bc62,43,56),(0x820cf,46,46),(0x10ae80,46,49),(0xb32a6,46,54),(0x12d03a,46,55),(0x29bac,47,51),(0x5766a,51,52),(0x1655bb,51,53),(0xa553b,51,55),(0x7cea5,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1c64f,![0,2,0,0,3,-2,0,-1,-2,1,-4,3,2]),(444,![0,1,25,-15,-20,-30,9,-11,40,10,-3,2,12]),(2247,![0,3,-16,12,12,-8,8,-7,11,40,1,-5,-33])]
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
theorem conclusion : AffineWireTree.Solves t15299 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15299

namespace W113Vega13.C00.N15301
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15301
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15301.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xc1787945dd6bfb3e6,0x120101011000,[.raw 2 0x37ddd7f 17 0x1380205330a22021d0218021604150f0d]⟩,⟨2,0x94e052761d038c3f4,0x110101021000,[.raw 2 0x35ddf7f 21 0x138020f330a2c0a22061d0a1a0419061804152311]⟩,⟨2,0x1e82ea591d702a5e4,0x100102111100,[.raw 2 0x37df55f 8 0x131020204012b02]⟩,⟨2,0xaf35b00e49a834de,0x101101210000,[.raw 2 0x375ddff 23 0x1360209040538053705330531052f0a24021a08160f11]⟩,⟨2,0x3056ee168be45537e,0x1010010201111,[.raw 2 0x1df7f55 23 0x538053705330531052f0a24021a08160f110136020904]⟩,⟨2,0x96e2ea823072c768,0x110201001010,[.raw 2 0x35fdf77 19 0x13502053705330a23021d021b06180a000a0f]⟩,⟨2,0x6dc9ba0def11672e8,0x110201001011,[.raw 2 0x35fdf75 17 0x13502000405360533021d061802150a0b]⟩,⟨2,0x462d9da05dabb2a2,0x110101001020,[.raw 2 0x35ddf7f 21 0x135020f330a2c0a22061d0a1a0419061804152311]⟩,⟨2,0xe364dcaf5eab1ea2,0x100102111000,[.raw 2 0x37df57f 8 0x13102012b020204]⟩,⟨2,0x1f2351bd76645bac0,0x1011010201111,[.raw 2 0x1d77f55 22 0x12a01290128012701261421141a461601af11013602]⟩,⟨2,0x349ef0d38d4eda6a,0x1011012001111,[.raw 2 0x1d77f55 10 0x12b0203020206013602]⟩,⟨2,0xeec515dba6b88a94,0x110012001110,[.raw 2 0x35f7f57 10 0x12f0203040137020904]⟩,⟨2,0x4d2f8e285c7aac4b0,0x100101210001,[.raw 2 0x37dddfd 19 0x136020004053505340a2304180416020d0a0d]⟩,⟨2,0x798d629db58bdb22c,0x1001010110121,[.raw 2 0x1f775dd 21 0xf330a2c0a22061d0a1a0419061804152311013502]⟩,⟨2,0x25588c1d9630ba7e,0x1001210110100,[.raw 2 0x1f775df 17 0x5360533021d061802150a0b0135020004]⟩,⟨2,0x3e0a51fdbee1598f6,0x110012000110,[.raw 2 0x35f7fd7 10 0x12f0201370209020306]⟩,⟨2,0x1c208183e676b796c,0x111012001110,[.raw 2 0x3577f57 10 0x12f0209020306013702]⟩,⟨2,0x272a2c2d84e0209f4,0x120100111100,[.raw 2 0x37df55f 10 0x1380222020206012b02]⟩,⟨2,0x935e86293725fada,0x1001102111001,[.raw 2 0x1f5f57d 10 0x1370209020306012f02]⟩,⟨2,0x48a6ad1ac89b5ee7a,0x100201110000,[.raw 2 0x37fd5ff 21 0x13602053505330530052b021d061802160a000a11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15301.length) := [(0x41ee4d2b8a29ebe52,0,40),(0xf824b55b6bc79108,13,14),(0x5d5ade6dd64366e4,13,18),(0x2e2467c8befc1de58,14,25),(0x15582e5cec7ac5248,14,29),(0x91fe586ccbcfd19c,14,43),(0x4437e51e26afc0e9a,14,55),(0x1511b914a0eead9c,15,53),(0x126296e9990f83a354,15,56),(0x3f27d2a8e33614464,17,18),(0x62d3f864dbb17a68,17,24),(0x421d4bbe63fef4a88,17,26),(0x4de2dca72979ad52c,17,29),(0x117b9ceb29f6f30306,17,51),(0x6aac467d53b6b94b2,17,53),(0x1bf07f8ed9e217cc68,17,54),(0x5e005a5423582b48,18,18),(0xd85bcb2b7713284a0,18,29),(0x13137a74fba72edc78,18,51),(0xcdfee0491d556464,18,54),(0x354281e2492678b8,21,27),(0xdac1ac250cb3d9638,21,52),(0x234369eca9c2299c0c,21,54),(0xed7b930e5b7adacf0,22,22),(0x2975ae6f7b7f086e4,22,34),(0x1cba28f06cee584594,22,53),(0x4191af0173c0b968c,23,24),(0x50594a06deb9ce448,23,29),(0x867a0cbbc3893d458,23,51),(0x414d0eedfad0fc338,24,25),(0x104408ea3446212724,24,26),(0x8f007f721d85943a8,24,28),(0x1af23a6992f030e1c,24,31),(0xb5320c95569d5784c,24,32),(0x37c9a05c3c981f536,24,39),(0x8648169eaee1ffd52,24,49),(0x7aceffc819b8bd5fc,25,29),(0x1924bd5a82bbf7614,25,51),(0x9f9eca16464534a6c,25,55),(0x4d6e01adf74ed063c,26,26),(0x99ec43d307457fc8c,26,29),(0x2808881eed97bd3d3a,26,51),(0x243185ef2971459970,26,54),(0x7de71dfebfe750f22,27,43),(0x18eeda5866280e5fe2,27,47),(0x58ece2f3e75180688,27,56),(0xfefab01609264249c,28,34),(0x67ab2ed7113de8fac,29,31),(0x23f84d37e203d26abe,29,53),(0xacd4ca2714c966fc0,29,56),(0x1dd9ba54574c3fa29c,31,34),(0x140be5b937490400b2,31,51),(0x5bfc38602e30f287e,31,52),(0xa8cf5d1d00ce76680,32,34),(0x988e93bd9330d3d74,32,52),(0x885d42e8153c1402a,32,53),(0x214a27afe5ee042e34,33,51),(0x468282f84eaa94d3a,33,53),(0x8256ab0957477a39c,33,54),(0xb415cd5a9bdfd9ff4,33,56),(0x8edcd609679b7fc7,38,56),(0xa515e612647224c5,39,50),(0x3e80150eccb1809bb,39,51),(0x8dfb6692a1e95c11,39,52),(0x10bc505f9ee854382,40,56),(0x2cae37efbfc088fa9,42,43),(0xf38b6960adb6058f,42,52),(0x6a762f0979217a9,42,54),(0x795b7065547f85ce,42,55),(0x1b83becf8b2e29fac7,44,54),(0x2bffaa9160fa92eec,47,50)]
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
theorem conclusion : AffineWireTree.Solves t15301 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15301

namespace W113Vega13.C00.N15303
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15303
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15303.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,14297,0x1011010200111,[.raw 2 0x1d77fd5 17 0x5330a22021d0218021604150f0d013102]⟩,⟨2,0x22b69,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013102]⟩,⟨2,75245,0x1001010200111,[.raw 2 0x1f77fd5 26 0x138023239193664351931012904286422142146201419029315]⟩,⟨2,0x20cde,0x1210010001111,[.raw 2 0x1df7f55 10 0x1330203040136020904]⟩,⟨2,75204,0x110101211000,[.raw 2 0x35ddd7f 26 0x3239193664351931012904286422142146201419029315013802]⟩,⟨2,21901,0x1001210110100,[.raw 2 0x1f775df 17 0x5360533021d061802150a0b0135020004]⟩,⟨2,91634,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,56988,0x110012000110,[.raw 2 0x35f7fd7 10 0x12f0201370209020306]⟩,⟨2,0x33083,0x110101011020,[.raw 2 0x35ddd7f 27 0xa390a3619350533052f052e0621041d041a021904181e17013802]⟩,⟨2,68089,0x110201001011,[.raw 2 0x35fdf75 17 0x13502000405360533021d061802150a0b]⟩,⟨2,73379,0x1001210110101,[.raw 2 0x1f775dd 19 0x53805370533052d021d021c06180a0f013502]⟩,⟨2,1367,0x120101000110,[.raw 2 0x37ddfd7 8 0x134020139020004]⟩,⟨2,36318,0x1021010111001,[.raw 2 0x1f7757d 8 0x139020004013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15303.length) := [(9337,0,0),(18944,0,1),(20424,0,2),(20616,0,3),(19094,0,4),(19674,0,5),(20183,0,6),(20080,0,7),(19936,0,8),(18627,0,9),(20017,0,10),(20109,0,11),(19645,0,12),(0x1315e0,0,46),(0xb1ea9,0,53),(0xe8d84,0,54),(0x5f55b,0,55),(0x97126,0,57),(9888,1,1),(20642,1,2),(20326,1,3),(19047,1,4),(19860,1,5),(20035,1,6),(19658,1,7),(19551,1,8),(19512,1,9),(19945,1,10),(19769,1,11),(19341,1,12),(9597,2,2),(18732,2,3),(19650,2,4),(19926,2,5),(19198,2,6),(19287,2,7),(19631,2,8),(20988,2,9),(19424,2,10),(19213,2,11),(19758,2,12),(0x26b5b,2,26),(0x1b79dd,2,47),(0x6c65d3,2,54),(0x7200c,2,55),(8791,3,3),(20585,3,4),(19908,3,5),(20108,3,6),(19393,3,7),(19304,3,8),(19711,3,9),(18170,3,10),(18783,3,11),(20828,3,12),(0x1035ac,3,29),(0x1d142,3,32),(0xccebb,3,51),(10211,4,4),(19098,4,5),(20152,4,6),(19766,4,7),(19470,4,8),(18726,4,9),(19498,4,10),(20690,4,11),(20484,4,12),(9825,5,5),(19490,5,6),(19957,5,7),(20131,5,8),(20390,5,9),(20420,5,10),(19455,5,11),(18970,5,12),(9468,6,6),(19383,6,7),(19654,6,8),(20632,6,9),(19984,6,10),(20242,6,11),(19630,6,12),(9790,7,7),(19772,7,8),(19776,7,9),(19569,7,10),(19772,7,11),(19985,7,12),(9933,8,8),(19385,8,9),(19648,8,10),(19378,8,11),(19580,8,12),(9266,9,9),(19244,9,10),(19222,9,11),(19782,9,12),(9350,10,10),(18774,10,11),(20232,10,12),(9674,11,11),(20523,11,12),(9855,12,12),(0x21949,14,24),(51055,14,26),(0x738c0,14,51),(39622,14,55),(72076,15,24),(0x19749,18,29),(0x28818,18,57),(16937,20,24),(86136,21,24),(0x4340f,22,24),(0x4e0c4,22,47),(97963,22,51),(92643,24,24),(0x2d59b,24,26),(3177,24,31),(58288,24,33),(0xec592,24,46),(0x65c62,24,47),(0x7a4fc,24,48),(0x47e97,24,51),(77421,25,29),(0x86f93,26,51),(0x1a852,27,43),(28944,27,51),(0x18824,29,29),(0x1b57c,29,31),(0x5721f,29,43),(0xabe27,29,49),(3509,29,53),(42170,31,46),(0x35b7b,31,51),(0x30693,31,57),(60643,32,47),(0xf1cb0,32,53),(0x1fc3e,32,57),(0x2c07d,33,46),(59228,33,51),(0x587a8,33,53),(67714,33,54),(0x43066,34,46),(5360,40,57),(0xb952c,43,43),(0x34ef8,43,45),(0x1c22b2,43,51),(0x7c261,43,54),(0x48634,43,55),(0x93205,43,56),(0x5e887,45,51),(0x129495,45,52),(0x9df0c,45,55),(0xfea8e,45,57),(0x2f4de,46,53),(81496,46,54),(0x2a70d,47,50),(0x3bbe7,47,51),(0x5cef9,47,52),(0x207294,48,51),(0x98286,49,57),(13444,54,57),(85127,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(349,![18,-27,-1,-2,-24,14,-12,28,34,-11,38,-19,-40]),(140,![12,6,3,-40,2,12,19,6,-5,-13,-20,-35,3]),(391,![36,16,-29,-16,22,-7,-24,-4,3,40,6,-3,-5]),(1053,![3,18,-18,-34,6,10,1,-22,-13,2,-40,-4,35]),(1093,![6,-22,-25,17,40,-24,-1,5,1,-18,-2,31,22]),(983,![14,-9,8,14,3,40,-19,-20,-18,-19,1,14,-7])]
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
theorem conclusion : AffineWireTree.Solves t15303 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15303

namespace W113Vega13.C00.N15305
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15305
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15305.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xfb5496b970b98,0x110101011020,[.raw 2 0x35ddd7f 8 0x135020404013802]⟩,⟨2,0x1a64c707a1d70c,0x100102111100,[.raw 2 0x37df55f 19 0x5390a31052d0420021a02180211140f012b02]⟩,⟨2,0x7f50bb07da998,0x1210010001111,[.raw 2 0x1df7f55 12 0x133020304013a0138013606]⟩,⟨2,0x1e98f225f801dc,0x1001010200111,[.raw 2 0x1f77fd5 8 0x138020131020a04]⟩,⟨2,0xd2c10e28bfc0,0x110101211000,[.raw 2 0x35ddd7f 8 0x131020a04013802]⟩,⟨2,0x115220e92f93c,0x1011010200111,[.raw 2 0x1d77fd5 17 0x5330a22021d0218021604150f0d013102]⟩,⟨2,0x200c8c8580b54,0x1011010201111,[.raw 2 0x1d77f55 22 0x12a01290128012701261421141a461601af11013602]⟩,⟨2,0x35be044a70638,0x1011012001111,[.raw 2 0x1d77f55 10 0x12b0203020206013602]⟩,⟨2,0x1ac659928ccc34,0x110201001011,[.raw 2 0x35fdf75 17 0x13502000405360533021d061802150a0b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15305.length) := [(0x3deeb1b55f0472,0,53),(0x130caced376291c,2,53),(0x510106898af714,2,54),(0x1f9205cf268a50,7,29),(0x8b995bcfca990,10,40),(0x3562ad8b8e5c8,13,29),(0x75663ce141cb8,13,51),(0x15b22a7817f81c,13,58),(0xed07e3e663488,14,24),(0x105342753a58ac,14,46),(0x8493f08eccbe28,14,51),(0x24f2300b04388,14,52),(0x45d063843086b4,14,54),(0x21a79435a1533c,22,52),(0x66e5a5289184c,22,57),(0x5081f95c8fb8bc,23,51),(0xec0b185f93354,24,25),(0xe01cb2f8641b0,24,29),(0x179fdf8eb0fe30,24,31),(0x27592a85fda270,24,32),(0x693eaa4cfd554,24,33),(0x2b4c0cf21fe5c,24,38),(0x22d5a2c885d50,24,39),(0x583567b994f4fe,24,46),(0x165342dbbcb31c,24,47),(0xc677aee8c2864,24,52),(0x14ed4a5136ec3a,24,53),(0x279f5476ef60,24,57),(0xf9316d4ed930,25,29),(0x2b02f856c919dc,25,43),(0x33f7ae12db626c,25,57),(0x12ac1680487538,26,26),(0x5b4ad13f3b3ce0,26,51),(0x57128762eef39c,26,54),(0x316691f02bbd84,26,58),(0x61635d789d4,29,40),(0x82899bc2d289c0,29,43),(0x23653a93feb66c,29,49),(0x13bd6c9e02e938,29,53),(0x2995ed60ac9664,29,57),(0x337780df18b914,29,58),(0x98ca904b17df6,31,51),(0x11ccabd67c7364,31,58),(0x133dc85480b1d8,32,32),(0xc3429016698,32,40),(0x171e0e492340e2,32,47),(0x146c099dcfc69c,32,53),(0x19ed71db951df8,32,54),(0x6c124939160b38,33,51),(0x22121f697309e4,33,53),(0x249be41514f4c4,33,54),(0xa7ec69b64e9abc,34,45),(0xed144c73a8c5c,34,58),(0x14809f090d7c714,35,52),(0x64b3c0b57eea8,35,57),(0x3b4eaae89a84,36,45),(0x1685c89363c2f,38,47),(0x31afe3a2d6b2,39,51),(0x161d926d08466,40,45),(0x1e7ef6eb374ea,40,47),(0x270957c50ff1c,40,55),(0x239d5501a4776,40,58),(0x6cb0393ef848,41,58),(0x36a5d94cd075c6,43,43),(0x5a639c3988bb82,43,47),(0xf94a312fd4d6a,43,51),(0x2a86a7cc9cf872,43,55),(0x2f2f1095693341,45,53),(0x124e978cc5aa74,46,57),(0x481e8b81f7b197,47,47),(0x209b72f77ccc45,47,52),(0x54443009f81df9,47,55),(0xe8f9a1cf6a1a90,49,58),(0x12dd68a8666056f,51,53),(0x295954979b7328,51,58),(0x2b9834a5bbc784,52,52),(0x88ca0835bbacca,52,57),(0x3a948616eb9072,53,55),(0xaac34db38874a2,53,58),(0x6ed4e3be69cf4a,54,55),(0x10f430b85e1148,54,58),(0xc25a488006c62,55,55),(0x3050d3ea911e2,55,57)]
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
theorem conclusion : AffineWireTree.Solves t15305 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15305

namespace W113Vega13.C00.N15307
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15307
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15307.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x236f4790fa203422f8d0,0x110101011002,[.raw 2 0x35ddd7f 6 0x13b02013802]⟩,⟨2,0x9c853fb2fa23c12c030,0x110201011001,[.raw 2 0x35fdd7d 27 0x13b02193a14380a360a3505340533052b01270c1d121802142d17]⟩,⟨2,0x3c5ae48d4fdca03b4ea,0x111101010020,[.raw 2 0x355ddff 19 0x53505340a23041d0418020d0a0d013a020304]⟩,⟨2,0x311c61ca7ac5d057604,0x1010010201111,[.raw 2 0x1df7f55 29 0xf3b193a0a35052f052e02210220041902181016040f28170136020904]⟩,⟨2,0x3f98ab6f4ebaf36baea,0x1011010200111,[.raw 2 0x1d77fd5 17 0x5330a22021d0218021604150f0d013102]⟩,⟨2,0x151cbe540de860454da0,0x100102111100,[.raw 2 0x37df55f 19 0x5390a31052d0420021a02180211140f012b02]⟩,⟨2,0xc44b5506c694df4f712,0x1011012001111,[.raw 2 0x1d77f55 10 0x12b0203020206013602]⟩,⟨2,0x672f232c6ee093ee98,0x1001010100112,[.raw 2 0x1f777d7 6 0x13802013b02]⟩,⟨2,0x1558f5591a0e763baa32,0x1001010200111,[.raw 2 0x1f77fd5 28 0x13802233b0a365535022814236422322014190e180a0d140a01aa17]⟩,⟨2,0x5e7a16238e832615f82,0x1000010101121,[.raw 2 0x1ff775d 19 0x13a020304053505340a23041d0418020d0a0d]⟩,⟨2,0x73c0e8f4d1653cc913c,0x1210010000111,[.raw 2 0x1df7fd5 8 0x133020131020904]⟩,⟨2,0x29e4cc36c661c25d51a,0x100101210001,[.raw 2 0x37dddfd 21 0x13b0138013606053505340a2304180416020d0a0d]⟩,⟨2,0x21865c15d181ef8c67a,0x1000010110121,[.raw 2 0x1ff75dd 10 0x13a0204040135020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15307.length) := [(0x514cc2e58bff13c28,10,40),(0x68b5e44d6827dee383c,13,13),(0x1f02136001650f810114,13,26),(0x60205102409227ab900,13,29),(0x23c8cd52f8b874233b56,13,57),(0x8dace8226b0040a4614,14,29),(0x31fb67cbd50c47f62e2e,14,46),(0x1f16e2f928297acea8f0,14,51),(0x650ea3d7f47aa03deb0,14,54),(0x472910c72ab2622516c4,14,58),(0x433bcf94401f1eb5d73a,15,59),(0xbed8fcd2e9699fcf30,16,59),(0xd7398ab7d35c889f2c0,17,24),(0x2ff8b4fdb5d38eeaedc,17,26),(0x3d06ce81a86224c02480,17,35),(0x3244746c93bc023632c,17,47),(0x27123eaef13fafc409da,17,54),(0x48dbd98ae652f13ddd4,18,35),(0x1a3d5691abe0194bb326,18,46),(0x21620a8f5d05d9bf960,20,59),(0x188a1be20aa97516d77a,21,47),(0x41b658353963823ddfd4,21,54),(0x1a1376c35e76df4d8a2a,21,58),(0xf7c1171d460211a1530,22,22),(0x28eb8fad3aae41d0bf30,22,32),(0x14ee5ff7b474ef5988,22,40),(0x29d6daf0afbd47895262,22,53),(0x665ce3b556f7596a08c,22,59),(0xa4e3dc774019da82c74,23,35),(0xcd3d9692f35ae32fea2,23,47),(0x1d7856585739389b20aa,23,51),(0x1edb6a2aced7309edae4,24,25),(0x126872890fe4cadb128c,24,26),(0x528d672e15e58df1074,24,32),(0x5bc0c7eba2fb48119a98,24,33),(0x2d024a35d020785f472,24,38),(0x7a1e5f07535c978061a,24,39),(0x2b63176b605d73ed708,24,40),(0x1feb64b36a7288c1222,24,41),(0x1dd4c247ea83d0491afc,25,29),(0xb1a834e45a375933294,26,26),(0x75642d75e1413e8c0d6,26,46),(0x6aa0bef406dbd5452cae,26,51),(0x23346deff3dbdbf0e71c,26,54),(0x2f8d00da4e10b6e98c46,26,57),(0x23677551f6da1bcb000,27,29),(0x377db7220bf78f27b854,27,35),(0xa4e2d9944de038d2fda,27,46),(0xc7711cd384e6568e18,29,29),(0x121c78086d654a7212e,29,39),(0x47dc0f5eeceb755eee6,29,40),(0x2d99aba1863be4a7f93a,29,43),(0x27f46e20302d20efb1cc,29,53),(0x925c682236ab7b58c3ee,29,57),(0xccae1b19dc6559b2020,31,46),(0x255df54b39df2349d61c,31,51),(0x1c5bef63b23ead4a739c,32,47),(0xf98682610452ce8cee0,32,53),(0x44f2116de1b85be34af8,32,54),(0x3e5105c4f23eec4d8506,32,57),(0x1b5aa06383a428b694b8,33,47),(0x2ae4a41e11ccb2fdd646,33,51),(0x71aa39dc4ca9b924b6a2,33,53),(0x86e9a53deec01fc41ae,33,54),(0x43f922252cb9b81ea,35,42),(0xc418224e0302d3799c,38,47),(0x9d6a0c3523e52b14f28,38,53),(0x106ebc9c524aab221bc,39,46),(0xa8539019b874aadf8ef,39,51),(0x2a481c421c1e3ac3178,40,43),(0x7fa41a18ca666013f19,40,59),(0x46d9f2d6cc1cfa28b04,42,43),(0x6ffdeffb4c18d08bb8f,42,47),(0x5a9b04a83569b816dde9,43,43),(0x10ee2ccb5b5aaa930c40,43,51),(0x73117a1c07c643db902b,46,57),(0x7f725341e2cb3c464e9,51,53),(0x5477fd2b20101c6ed57,53,59),(0x617f3b3641564de5caf9,55,58)]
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
theorem conclusion : AffineWireTree.Solves t15307 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15307

namespace W113Vega13.C00.N15308
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15308
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15308.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xea9871b00950ee155e3daea8,0x110101011020,[.raw 2 0x35ddd7f 8 0x135020404013802]⟩,⟨2,0x18c54b3cc10f1ba28ae6ba8a,0x110101011021,[.raw 2 0x35ddd7d 10 0x1350204020006013b02]⟩,⟨2,0xab39ce52556842efa3710946,0x100102111100,[.raw 2 0x37df55f 19 0x5390a31052d0420021a02180211140f012b02]⟩,⟨2,0x2aeeb7c0f5f74c02f2ba65ba,0x1001010100120,[.raw 2 0x1f777df 10 0x13b0201350204020006]⟩,⟨2,0xc09d1316fc608e9039dbbf0e,0x1001010200111,[.raw 2 0x1f77fd5 8 0x138020131020a04]⟩,⟨2,0x5763e80f9a4de5c91dd11c46,0x1210010001111,[.raw 2 0x1df7f55 10 0x1330203040136020904]⟩,⟨2,0x35f5bac2b07c274cc4e8522,0x110201001011,[.raw 2 0x35fdf75 17 0x13502000405360533021d061802150a0b]⟩,⟨2,0xb1b97cb6ee9da64d8057b724,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013102]⟩,⟨2,0x1caf5c88c985356d14bbd440,0x1011010201110,[.raw 2 0x1d77f57 19 0x53b0535022002180416020d0a0d0136020004]⟩,⟨2,0x14de58bef36eb6825bdf821a,0x110101211000,[.raw 2 0x35ddd7f 8 0x131020a04013802]⟩,⟨2,0x157d40165fb54e9c0266f266,0x110101211001,[.raw 2 0x35ddd7d 10 0x131020a020006013b02]⟩,⟨2,0x37a54032d7beb83ab642bdca,0x1001210110100,[.raw 2 0x1f775df 17 0x5360533021d061802150a0b0135020004]⟩,⟨2,0x20050875e73211b27efe749c,0x1001010110120,[.raw 2 0x1f775df 10 0x13b0204040135020004]⟩,⟨2,0x7c5fe68a7288b40ed312a64,0x110012000110,[.raw 2 0x35f7fd7 10 0x12f0201370209020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15308.length) := [(0x775dcc4812f050d892d4d852c,0,35),(0x28536c51def5a6ba4eccb8404,2,34),(0x1a3d9e0d115dc5981d5eb7b1fa,2,53),(0x1dc88ecd4ea29347de7db1d446,2,54),(0xba4e914314056a38dd2961648,2,58),(0x8aaba4e9b4cd316e1d9a22490,3,3),(0x31c82be627c8bcd1b66dea2dc,3,28),(0x6c2fdaff6f11e44cc9768fbe8,3,29),(0x102c24066b18a2716fccfddeca,3,46),(0x2361535f7abc527a18f7c1e8,9,26),(0x8e83231975681450bbf37cc,13,24),(0xe787c608161f6085f800240c,13,29),(0x2a015635e0f9f206875e2a6,13,43),(0x1e6ebbce5d64a505bbe7ede50,14,24),(0x6023749748c608deb984b9a0,14,26),(0x44aaf6444763ea1ae4a11670,14,29),(0x19e8fe2f68f59e4c271dfbf32,14,43),(0x864adf0e19418919df52a968,14,47),(0x29d3877ab71f66f71c3097f88,14,51),(0x16e1617b7f47be64379301eda,14,58),(0x244437a5ac5d542791dab82e,14,59),(0x4ad24107ad1d8289ebb1c114,16,24),(0x16677593206b46e2eb59adaf4,17,51),(0x10d7355f6da5bd02443de60c,18,29),(0x66513ab4c79b16781f127afc,21,24),(0x4e6388bd76e458c161ccce40,22,24),(0x1eabd6cf3d4464506e5eec888,22,47),(0x16e58e1435fed14883c03bbec,22,51),(0xaa810f1ea51c4632b587f0b6,22,57),(0x208829ce32e57a904216d946,23,51),(0x72a7ec470e43b0255f66608c,24,25),(0x13e85ccbda8b1d91fd368b228,24,26),(0x36bc552c87e86f8ece0cedcc,24,30),(0x3f7c4c1e7892e467cdc1ead0,24,31),(0x1b02c7343b8d740ee6ceae62c,24,33),(0x1268cd64e949e944d678f956,24,39),(0xe7b37e037f1df0d201d67b4,24,40),(0x1be3839a92001ab4cf929c01e,24,46),(0x1f665d5d20076966ca0513428,26,51),(0x1687d89a10bdb8ca8f9d3d7e,29,40),(0x3b9f9843ff89b83fc6ed4097e,29,43),(0x4d8bab9c1f1e9485f7f2d986,29,46),(0x349a4268ad67cdb4712440988,29,49),(0x15564471e39cedb90d9e22642,29,53),(0x27c6d192a50724a7d42a1716e,29,57),(0x127d3675a400f4646e649b5bc,31,46),(0x224d06fe6de47dbf397bd7b46,31,51),(0x4330460616fe667439f7f948,32,32),(0x16e20bfdbfe975039556bcd26,32,47),(0x3da402957ecab1f498f97160,32,54),(0xbe94024f670e6e5cb99ccb1c,33,47),(0x19bc67180bb0959c541386092,33,51),(0x45763826955429968b89596e,33,53),(0x56f2344f7119ffdbbcc8488ba,35,57),(0xbdb4ba93c7a5f8f68431c02,38,47),(0x1063cbec0ad55f37e8a7e9b5,40,46),(0x223bf516ff795ec82d975ead2,43,43),(0x31f449e1b4e0e6b61d4b91fef,43,45),(0x37c89923e02d077885d739844,43,51),(0x371e6fe2906313caeb1dafa73,43,54),(0x113f593afbe756383f821978b,43,56),(0x1403ee88f1072d7f5be2dbcc8,43,57),(0x5e2bc3799671afc1f1fe6bc02,43,58),(0x1a2ac3f5f11433d5a0969f337,45,46),(0xbe6274987bf5f9c1a5d62102,46,47),(0x19754c5c67c9d7180bf5bfda2,47,48),(0x73a875864cb6cad5e9c97d7c,47,50),(0x8e12dc46b51e24f983a43dd5,47,52),(0x123a329c4199939ea32aa395d,51,53),(0x157aca8fb66e6ce9eeed0daab,51,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x14173c17bd5677210be6498,![1,16,-17,-10,24,-8,0,1,-23,7,-40,15,14]),(0x183bbddaeb2976e6bde05620,![1,0,-2,4,2,-2,-2,3,1,-1,1,3,-2]),(0x3960bd62cd143a5dcca171b0,![0,1,3,-1,2,-4,0,-3,4,-3,-1,0,1]),(0x2f237e5f18d09a3e5ac73728,![3,4,3,3,0,3,-4,-3,-1,-1,-2,-1,-4]),(0xc0fc1e0388616d13f4f5a8,![6,-29,-1,17,1,24,7,-13,-12,-40,-5,19,21]),(0x9f9f658c363ab913ff508c,![12,-17,1,33,-6,-3,-18,24,36,-21,40,0,-38]),(0x514b5f180b95e225a8af4fb4,![1,0,1,-1,4,-3,0,-2,3,-2,-1,1,1])]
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
theorem conclusion : AffineWireTree.Solves t15308 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15308

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve15308 : AffineWireTree.Solves t15308 goal := N15308.conclusion
theorem solve15307 : AffineWireTree.Solves t15307 goal := N15307.conclusion
theorem solve15306 : AffineWireTree.Solves t15306 goal := AffineWireTree.combine t15306 l15306 goal solve15307 solve15308
theorem solve15305 : AffineWireTree.Solves t15305 goal := N15305.conclusion
theorem solve15304 : AffineWireTree.Solves t15304 goal := AffineWireTree.combine t15304 l15304 goal solve15305 solve15306
theorem solve15303 : AffineWireTree.Solves t15303 goal := N15303.conclusion
theorem solve15302 : AffineWireTree.Solves t15302 goal := AffineWireTree.combine t15302 l15302 goal solve15303 solve15304
theorem solve15301 : AffineWireTree.Solves t15301 goal := N15301.conclusion
theorem solve15300 : AffineWireTree.Solves t15300 goal := AffineWireTree.combine t15300 l15300 goal solve15301 solve15302
theorem solve15299 : AffineWireTree.Solves t15299 goal := N15299.conclusion
theorem solve15298 : AffineWireTree.Solves t15298 goal := N15298.conclusion
theorem solve15297 : AffineWireTree.Solves t15297 goal := N15297.conclusion
theorem solve15296 : AffineWireTree.Solves t15296 goal := AffineWireTree.combine t15296 l15296 goal solve15297 solve15298
theorem solve15295 : AffineWireTree.Solves t15295 goal := AffineWireTree.combine t15295 l15295 goal solve15296 solve15299
theorem solve15294 : AffineWireTree.Solves t15294 goal := AffineWireTree.combine t15294 l15294 goal solve15295 solve15300
theorem solve15293 : AffineWireTree.Solves t15293 goal := N15293.conclusion
theorem solve15292 : AffineWireTree.Solves t15292 goal := N15292.conclusion
theorem solve15291 : AffineWireTree.Solves t15291 goal := N15291.conclusion
theorem solve15290 : AffineWireTree.Solves t15290 goal := AffineWireTree.combine t15290 l15290 goal solve15291 solve15292
theorem solve15289 : AffineWireTree.Solves t15289 goal := AffineWireTree.combine t15289 l15289 goal solve15290 solve15293
theorem solve15288 : AffineWireTree.Solves t15288 goal := N15288.conclusion
theorem solve15287 : AffineWireTree.Solves t15287 goal := AffineWireTree.combine t15287 l15287 goal solve15288 solve15289
theorem solve15286 : AffineWireTree.Solves t15286 goal := N15286.conclusion
theorem solve15285 : AffineWireTree.Solves t15285 goal := AffineWireTree.combine t15285 l15285 goal solve15286 solve15287
theorem solve15284 : AffineWireTree.Solves t15284 goal := N15284.conclusion
theorem solve15283 : AffineWireTree.Solves t15283 goal := N15283.conclusion
theorem solve15282 : AffineWireTree.Solves t15282 goal := N15282.conclusion
theorem solve15281 : AffineWireTree.Solves t15281 goal := AffineWireTree.combine t15281 l15281 goal solve15282 solve15283
theorem solve15280 : AffineWireTree.Solves t15280 goal := N15280.conclusion
theorem solve15279 : AffineWireTree.Solves t15279 goal := N15279.conclusion
theorem solve15278 : AffineWireTree.Solves t15278 goal := AffineWireTree.combine t15278 l15278 goal solve15279 solve15280
theorem solve15277 : AffineWireTree.Solves t15277 goal := AffineWireTree.combine t15277 l15277 goal solve15278 solve15281
theorem solve15276 : AffineWireTree.Solves t15276 goal := AffineWireTree.combine t15276 l15276 goal solve15277 solve15284
theorem solve15275 : AffineWireTree.Solves t15275 goal := AffineWireTree.combine t15275 l15275 goal solve15276 solve15285
theorem solve15274 : AffineWireTree.Solves t15274 goal := AffineWireTree.combine t15274 l15274 goal solve15275 solve15294
theorem solve15273 : AffineWireTree.Solves t15273 goal := N15273.conclusion
theorem solve15272 : AffineWireTree.Solves t15272 goal := N15272.conclusion
theorem solve15271 : AffineWireTree.Solves t15271 goal := N15271.conclusion
theorem solve15270 : AffineWireTree.Solves t15270 goal := N15270.conclusion
theorem solve15269 : AffineWireTree.Solves t15269 goal := N15269.conclusion
theorem solve15268 : AffineWireTree.Solves t15268 goal := N15268.conclusion
theorem solve15267 : AffineWireTree.Solves t15267 goal := AffineWireTree.combine t15267 l15267 goal solve15268 solve15269
theorem solve15266 : AffineWireTree.Solves t15266 goal := N15266.conclusion
theorem solve15265 : AffineWireTree.Solves t15265 goal := N15265.conclusion
theorem solve15264 : AffineWireTree.Solves t15264 goal := N15264.conclusion
theorem solve15263 : AffineWireTree.Solves t15263 goal := AffineWireTree.combine t15263 l15263 goal solve15264 solve15265
theorem solve15262 : AffineWireTree.Solves t15262 goal := N15262.conclusion
theorem solve15261 : AffineWireTree.Solves t15261 goal := AffineWireTree.combine t15261 l15261 goal solve15262 solve15263
theorem solve15260 : AffineWireTree.Solves t15260 goal := AffineWireTree.combine t15260 l15260 goal solve15261 solve15266
theorem solve15259 : AffineWireTree.Solves t15259 goal := AffineWireTree.combine t15259 l15259 goal solve15260 solve15267
theorem solve15258 : AffineWireTree.Solves t15258 goal := AffineWireTree.combine t15258 l15258 goal solve15259 solve15270
theorem solve15257 : AffineWireTree.Solves t15257 goal := AffineWireTree.combine t15257 l15257 goal solve15258 solve15271
theorem solve15256 : AffineWireTree.Solves t15256 goal := AffineWireTree.combine t15256 l15256 goal solve15257 solve15272
theorem solve15255 : AffineWireTree.Solves t15255 goal := AffineWireTree.combine t15255 l15255 goal solve15256 solve15273
theorem solve15254 : AffineWireTree.Solves t15254 goal := AffineWireTree.combine t15254 l15254 goal solve15255 solve15274
theorem solve15253 : AffineWireTree.Solves t15253 goal := N15253.conclusion
theorem solve15252 : AffineWireTree.Solves t15252 goal := N15252.conclusion
theorem solve15251 : AffineWireTree.Solves t15251 goal := AffineWireTree.combine t15251 l15251 goal solve15252 solve15253
theorem solve15250 : AffineWireTree.Solves t15250 goal := N15250.conclusion
theorem solve15249 : AffineWireTree.Solves t15249 goal := N15249.conclusion
theorem solve15248 : AffineWireTree.Solves t15248 goal := N15248.conclusion
theorem solve15247 : AffineWireTree.Solves t15247 goal := AffineWireTree.combine t15247 l15247 goal solve15248 solve15249
theorem solve15246 : AffineWireTree.Solves t15246 goal := N15246.conclusion
theorem solve15245 : AffineWireTree.Solves t15245 goal := N15245.conclusion
theorem solve15244 : AffineWireTree.Solves t15244 goal := AffineWireTree.combine t15244 l15244 goal solve15245 solve15246
theorem solve15243 : AffineWireTree.Solves t15243 goal := AffineWireTree.combine t15243 l15243 goal solve15244 solve15247
theorem solve15242 : AffineWireTree.Solves t15242 goal := N15242.conclusion
theorem solve15241 : AffineWireTree.Solves t15241 goal := N15241.conclusion
theorem solve15240 : AffineWireTree.Solves t15240 goal := AffineWireTree.combine t15240 l15240 goal solve15241 solve15242
theorem solve15239 : AffineWireTree.Solves t15239 goal := AffineWireTree.combine t15239 l15239 goal solve15240 solve15243
theorem solve15238 : AffineWireTree.Solves t15238 goal := AffineWireTree.combine t15238 l15238 goal solve15239 solve15250
theorem solve15237 : AffineWireTree.Solves t15237 goal := AffineWireTree.combine t15237 l15237 goal solve15238 solve15251
theorem solve15236 : AffineWireTree.Solves t15236 goal := N15236.conclusion
theorem solve15235 : AffineWireTree.Solves t15235 goal := N15235.conclusion
theorem solve15234 : AffineWireTree.Solves t15234 goal := AffineWireTree.combine t15234 l15234 goal solve15235 solve15236
theorem solve15233 : AffineWireTree.Solves t15233 goal := N15233.conclusion
theorem solve15232 : AffineWireTree.Solves t15232 goal := AffineWireTree.combine t15232 l15232 goal solve15233 solve15234
theorem solve15231 : AffineWireTree.Solves t15231 goal := AffineWireTree.combine t15231 l15231 goal solve15232 solve15237
theorem solve15230 : AffineWireTree.Solves t15230 goal := N15230.conclusion
theorem solve15229 : AffineWireTree.Solves t15229 goal := N15229.conclusion
theorem solve15228 : AffineWireTree.Solves t15228 goal := AffineWireTree.combine t15228 l15228 goal solve15229 solve15230
theorem solve15227 : AffineWireTree.Solves t15227 goal := N15227.conclusion
theorem solve15226 : AffineWireTree.Solves t15226 goal := N15226.conclusion
theorem solve15225 : AffineWireTree.Solves t15225 goal := N15225.conclusion
theorem solve15224 : AffineWireTree.Solves t15224 goal := AffineWireTree.combine t15224 l15224 goal solve15225 solve15226
theorem solve15223 : AffineWireTree.Solves t15223 goal := N15223.conclusion
theorem solve15222 : AffineWireTree.Solves t15222 goal := N15222.conclusion
theorem solve15221 : AffineWireTree.Solves t15221 goal := AffineWireTree.combine t15221 l15221 goal solve15222 solve15223
theorem solve15220 : AffineWireTree.Solves t15220 goal := AffineWireTree.combine t15220 l15220 goal solve15221 solve15224
theorem solve15219 : AffineWireTree.Solves t15219 goal := AffineWireTree.combine t15219 l15219 goal solve15220 solve15227
theorem solve15218 : AffineWireTree.Solves t15218 goal := AffineWireTree.combine t15218 l15218 goal solve15219 solve15228
theorem solve15217 : AffineWireTree.Solves t15217 goal := N15217.conclusion
theorem solve15216 : AffineWireTree.Solves t15216 goal := N15216.conclusion
theorem solve15215 : AffineWireTree.Solves t15215 goal := AffineWireTree.combine t15215 l15215 goal solve15216 solve15217
theorem solve15214 : AffineWireTree.Solves t15214 goal := N15214.conclusion
theorem solve15213 : AffineWireTree.Solves t15213 goal := N15213.conclusion
theorem solve15212 : AffineWireTree.Solves t15212 goal := N15212.conclusion
theorem solve15211 : AffineWireTree.Solves t15211 goal := AffineWireTree.combine t15211 l15211 goal solve15212 solve15213
theorem solve15210 : AffineWireTree.Solves t15210 goal := AffineWireTree.combine t15210 l15210 goal solve15211 solve15214
theorem solve15209 : AffineWireTree.Solves t15209 goal := AffineWireTree.combine t15209 l15209 goal solve15210 solve15215
theorem solve15208 : AffineWireTree.Solves t15208 goal := N15208.conclusion
theorem solve15207 : AffineWireTree.Solves t15207 goal := AffineWireTree.combine t15207 l15207 goal solve15208 solve15209
theorem solve15206 : AffineWireTree.Solves t15206 goal := AffineWireTree.combine t15206 l15206 goal solve15207 solve15218
theorem solve15205 : AffineWireTree.Solves t15205 goal := N15205.conclusion
theorem solve15204 : AffineWireTree.Solves t15204 goal := N15204.conclusion
theorem solve15203 : AffineWireTree.Solves t15203 goal := AffineWireTree.combine t15203 l15203 goal solve15204 solve15205
theorem solve15202 : AffineWireTree.Solves t15202 goal := N15202.conclusion
theorem solve15201 : AffineWireTree.Solves t15201 goal := AffineWireTree.combine t15201 l15201 goal solve15202 solve15203
theorem solve15200 : AffineWireTree.Solves t15200 goal := AffineWireTree.combine t15200 l15200 goal solve15201 solve15206
theorem solve15199 : AffineWireTree.Solves t15199 goal := AffineWireTree.combine t15199 l15199 goal solve15200 solve15231
theorem solve15198 : AffineWireTree.Solves t15198 goal := AffineWireTree.combine t15198 l15198 goal solve15199 solve15254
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
    have v14847 : Valid t14847 x := by
      refine push_valid 38 t12105 ⟨negLinear l12105, true⟩ x v12105 ?_
      change 0 < evalLinear (negLinear l12105) x
      rw [evalLinear_neg, e12105]
      exact neg_pos.mpr (hneg 4921 (by decide))
    have e14847 : evalLinear l14847 x = signedMass w 3407 := eval_mask w 3407 l14847 (by decide +kernel)
    have v14848 : Valid t14848 x := by
      refine push_valid 38 t14847 ⟨l14847, false⟩ x v14847 ?_
      change 0 ≤ evalLinear l14847 x
      rw [e14847]
      exact hpos 3407 (by decide)
    have e14848 : evalLinear l14848 x = signedMass w 5767 := eval_mask w 5767 l14848 (by decide +kernel)
    have v15196 : Valid t15196 x := by
      refine push_valid 38 t14848 ⟨negLinear l14848, true⟩ x v14848 ?_
      change 0 < evalLinear (negLinear l14848) x
      rw [evalLinear_neg, e14848]
      exact neg_pos.mpr (hneg 5767 (by decide))
    have e15196 : evalLinear l15196 x = signedMass w 3399 := eval_mask w 3399 l15196 (by decide +kernel)
    have v15197 : Valid t15197 x := by
      refine push_valid 38 t15196 ⟨l15196, false⟩ x v15196 ?_
      change 0 ≤ evalLinear l15196 x
      rw [e15196]
      exact hpos 3399 (by decide)
    have e15197 : evalLinear l15197 x = signedMass w 7303 := eval_mask w 7303 l15197 (by decide +kernel)
    have v15198 : Valid t15198 x := by
      refine push_valid 38 t15197 ⟨l15197, false⟩ x v15197 ?_
      change 0 ≤ evalLinear l15197 x
      rw [e15197]
      exact hpos 7303 (by decide)
    exact solve15198 x (fun j => hw.nonneg _) (weights_mass w hw) v15198
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1.H1 := W113Vega13.PhysicalCase.solution
