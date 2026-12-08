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
def t15309 := AffineClosure.negative t15197 l15197
def l15309 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t15507 := AffineClosure.negative t15309 l15309
def l15507 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,1,1]
def t15508 := AffineClosure.positive t15507 l15507
def l15508 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t15509 := AffineClosure.positive t15508 l15508
def l15509 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t15510 := AffineClosure.positive t15509 l15509
def l15510 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,1]
def t15511 := AffineClosure.positive t15510 l15510
def t15512 := AffineClosure.negative t15510 l15510
def t15513 := AffineClosure.negative t15509 l15509
def t15514 := AffineClosure.negative t15508 l15508
def l15514 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t15515 := AffineClosure.positive t15514 l15514
def l15515 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t15516 := AffineClosure.positive t15515 l15515
def t15517 := AffineClosure.negative t15515 l15515
def l15517 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,1]
def t15518 := AffineClosure.positive t15517 l15517
def t15519 := AffineClosure.negative t15517 l15517
def l15519 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,1]
def t15520 := AffineClosure.positive t15519 l15519
def l15520 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t15521 := AffineClosure.positive t15520 l15520
def t15522 := AffineClosure.negative t15520 l15520
def t15523 := AffineClosure.negative t15519 l15519
def t15524 := AffineClosure.negative t15514 l15514
def t15525 := AffineClosure.negative t15507 l15507
def l15525 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t15526 := AffineClosure.positive t15525 l15525
def l15526 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t15527 := AffineClosure.positive t15526 l15526
def t15528 := AffineClosure.negative t15526 l15526
def l15528 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t15529 := AffineClosure.positive t15528 l15528
def t15530 := AffineClosure.negative t15528 l15528
def l15530 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t15531 := AffineClosure.positive t15530 l15530
def l15531 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t15532 := AffineClosure.positive t15531 l15531
def l15532 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t15533 := AffineClosure.positive t15532 l15532
def l15533 : Linear 13 := ![1,-1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t15534 := AffineClosure.positive t15533 l15533
def t15535 := AffineClosure.negative t15533 l15533
def t15536 := AffineClosure.negative t15532 l15532
def l15536 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t15537 := AffineClosure.positive t15536 l15536
def t15538 := AffineClosure.negative t15536 l15536
def l15538 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t15539 := AffineClosure.positive t15538 l15538
def l15539 : Linear 13 := ![-1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t15540 := AffineClosure.positive t15539 l15539
def l15540 : Linear 13 := ![1,-1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t15541 := AffineClosure.positive t15540 l15540
def t15542 := AffineClosure.negative t15540 l15540
def t15543 := AffineClosure.negative t15539 l15539
def l15543 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t15544 := AffineClosure.positive t15543 l15543
def t15545 := AffineClosure.negative t15543 l15543
def t15546 := AffineClosure.negative t15538 l15538
def t15547 := AffineClosure.negative t15531 l15531
def l15547 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,-1,-1]
def t15548 := AffineClosure.positive t15547 l15547
def l15548 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t15549 := AffineClosure.positive t15548 l15548
def t15550 := AffineClosure.negative t15548 l15548
def l15550 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t15551 := AffineClosure.positive t15550 l15550
def t15552 := AffineClosure.negative t15550 l15550
def l15552 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,1,1]
def t15553 := AffineClosure.positive t15552 l15552
def t15554 := AffineClosure.negative t15552 l15552
def l15554 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,1,-1,-1,1]
def t15555 := AffineClosure.positive t15554 l15554
def t15556 := AffineClosure.negative t15554 l15554
def t15557 := AffineClosure.negative t15547 l15547
def t15558 := AffineClosure.negative t15530 l15530
def l15558 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t15559 := AffineClosure.positive t15558 l15558
def l15559 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t15560 := AffineClosure.positive t15559 l15559
def t15561 := AffineClosure.negative t15559 l15559
def t15562 := AffineClosure.negative t15558 l15558
def l15562 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t15563 := AffineClosure.positive t15562 l15562
def l15563 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t15564 := AffineClosure.positive t15563 l15563
def t15565 := AffineClosure.negative t15563 l15563
def l15565 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t15566 := AffineClosure.positive t15565 l15565
def t15567 := AffineClosure.negative t15565 l15565
def l15567 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,1]
def t15568 := AffineClosure.positive t15567 l15567
def l15568 : Linear 13 := ![1,-1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t15569 := AffineClosure.positive t15568 l15568
def t15570 := AffineClosure.negative t15568 l15568
def t15571 := AffineClosure.negative t15567 l15567
def t15572 := AffineClosure.negative t15562 l15562
def l15572 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,1,1]
def t15573 := AffineClosure.positive t15572 l15572
def l15573 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,1,-1,1,-1,-1]
def t15574 := AffineClosure.positive t15573 l15573
def l15574 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t15575 := AffineClosure.positive t15574 l15574
def l15575 : Linear 13 := ![1,1,-1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t15576 := AffineClosure.positive t15575 l15575
def t15577 := AffineClosure.negative t15575 l15575
def t15578 := AffineClosure.negative t15574 l15574
def t15579 := AffineClosure.negative t15573 l15573
def t15580 := AffineClosure.negative t15572 l15572
def l15580 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t15581 := AffineClosure.positive t15580 l15580
def l15581 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t15582 := AffineClosure.positive t15581 l15581
def t15583 := AffineClosure.negative t15581 l15581
def t15584 := AffineClosure.negative t15580 l15580
def t15585 := AffineClosure.negative t15525 l15525
def l15585 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t15586 := AffineClosure.positive t15585 l15585
def l15586 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t15587 := AffineClosure.positive t15586 l15586
def t15588 := AffineClosure.negative t15586 l15586
def l15588 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t15589 := AffineClosure.positive t15588 l15588
def t15590 := AffineClosure.negative t15588 l15588
def t15591 := AffineClosure.negative t15585 l15585
def l15591 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t15592 := AffineClosure.positive t15591 l15591
def l15592 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,-1,1]
def t15593 := AffineClosure.positive t15592 l15592
def t15594 := AffineClosure.negative t15592 l15592
def l15594 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t15595 := AffineClosure.positive t15594 l15594
def t15596 := AffineClosure.negative t15594 l15594
def t15597 := AffineClosure.negative t15591 l15591
def l15597 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t15598 := AffineClosure.positive t15597 l15597
def t15599 := AffineClosure.negative t15597 l15597
end W113Vega13.C00

namespace W113Vega13.C00.N15511
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15511
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15511.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x6bae0,0x120101011000,[.raw 2 0x37ddd7f 10 0x13702012b0222020206]⟩,⟨2,0x35636,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,12490,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,0x2aa44,0x1201101010001,[.raw 2 0x1f5ddfd 10 0x13802012f0222020306]⟩,⟨2,189,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020133020c04]⟩,⟨2,20265,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013302]⟩,⟨2,0x20637,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15511.length) := [(14709,0,0),(29383,0,1),(28784,0,2),(29358,0,3),(29589,0,4),(28992,0,5),(28973,0,6),(29513,0,7),(28842,0,8),(28834,0,9),(28896,0,10),(29372,0,11),(29004,0,12),(98980,0,29),(14693,1,1),(28896,1,2),(29506,1,3),(29561,1,4),(28868,1,5),(28948,1,6),(29503,1,7),(28986,1,8),(28774,1,9),(28951,1,10),(29333,1,11),(29008,1,12),(60085,1,24),(0xa5b2d,1,52),(0x18d342,1,55),(14734,2,2),(28622,2,3),(28602,2,4),(29515,2,5),(29378,2,6),(28776,2,7),(29240,2,8),(29668,2,9),(29349,2,10),(28945,2,11),(29363,2,12),(0x209a88,2,29),(0x3dc07f,2,53),(14620,3,3),(29736,3,4),(29284,3,5),(28915,3,6),(29578,3,7),(28468,3,8),(28966,3,9),(28689,3,10),(29487,3,11),(29065,3,12),(0x36e16,3,25),(0x1ffaa9,3,34),(14991,4,4),(28770,4,5),(28804,4,6),(29743,4,7),(28727,4,8),(28485,4,9),(28729,4,10),(29525,4,11),(28880,4,12),(14480,5,5),(29228,5,6),(28821,5,7),(29767,5,8),(29143,5,9),(29471,5,10),(28871,5,11),(29170,5,12),(14640,6,6),(28855,6,7),(29366,6,8),(29364,6,9),(29337,6,10),(28961,6,11),(29226,6,12),(14845,7,7),(28807,7,8),(28629,7,9),(28850,7,10),(29414,7,11),(28933,7,12),(14460,8,8),(29788,8,9),(29174,8,10),(29016,8,11),(29386,8,12),(14709,9,9),(29580,9,10),(28782,9,11),(29272,9,12),(0x4a638,9,36),(0x1c719,9,43),(14638,10,10),(28994,10,11),(29297,10,12),(14649,11,11),(28991,11,12),(14610,12,12),(0x1efe27,12,53),(0x64ce5,23,47),(0x2dde7,24,47),(0x9b35b,24,49),(0x266e0,24,50),(0x2a7a2,24,51),(0x36c7a,24,53),(0x411bf,24,55),(0x27ea6,25,49),(0x200b9,25,51),(0x216e4,25,53),(88551,25,55),(0x53916,25,56),(0xbc8db,26,49),(0x87aba,26,55),(0x33f51,27,47),(0x1cd33,29,32),(0x7572d,29,35),(30597,29,44),(0xac03d,29,45),(0x3197e,29,46),(17016,29,48),(0x53e41,29,51),(0x25bf5,29,53),(0x332e4,29,54),(68275,29,55),(0x30e81,29,56),(0xa1a42,31,34),(0x67f77,31,47),(0x4d06b,33,56),(0x653c3,34,36),(0x479255,34,43),(0x31d795,34,48),(0x4a09f3,34,49),(0x3231f7,34,51),(0x2b676e,34,53),(0xb27de,34,55),(0x46646,35,53),(0x307515,36,47),(0x29633e,36,50),(0x2e37fb,36,51),(0x17fa9a,36,55),(18679,39,54),(0xc82cb,43,43),(0xf3f7e,43,49),(0xc82d1,43,51),(0x707af,43,52),(0x19767,43,53),(0x11b4b4,43,56),(89397,44,47),(0x3c157,44,53),(0x208fa,46,56),(0x12bea7,47,47),(0x1753d9,47,50),(0x226bd9,47,51),(0x5f940,47,54),(0x56759,47,55),(0x3edfb,47,56),(86092,49,52),(0x795d5,49,54),(0x2022f4,49,55),(0xd5b8b,50,51),(8832,50,56),(0xa149e,51,51),(0x57774,51,54),(0x11e8c0,51,56),(0xc0bc0,52,55),(0x1472f4,53,54),(0x16ac60,55,55),(0x10be8f,55,56),(0x6de07,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(46002,![4,-4,-4,-1,-4,2,1,3,0,-1,1,-2,-2]),(823,![22,22,-27,27,40,-16,-17,32,-24,-30,-21,19,-12]),(1729,![5,-8,16,32,-4,-34,-4,-4,40,-25,17,-10,-8])]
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
theorem conclusion : AffineWireTree.Solves t15511 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15511

namespace W113Vega13.C00.N15512
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15512
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15512.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x272497f2a54ae68,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,0x5ad8a51702f1f04,0x120101010001,[.raw 2 0x37dddfd 10 0x136020138020c020906]⟩,⟨2,0xdb60ad27412cc0,0x120101011000,[.raw 2 0x37ddd7f 10 0x13702012b0222020206]⟩,⟨2,0x17ff21f6ba790f0,0x100102111100,[.raw 2 0x37df55f 8 0x131020204012b02]⟩,⟨2,0x23542e23952396c,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,0xa9f879a921511c,0x110121000110,[.raw 2 0x35ddfd7 28 0x8812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413013402]⟩,⟨2,0x13db35175b846c,0x1102111000,[.raw 2 0x3f5f57f 8 0x13302012d020c04]⟩,⟨2,0x20766728b53b304,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04012d02]⟩,⟨2,0xdf306effb35f50,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020133020c04]⟩,⟨2,0x1523c4543dbd2a8,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013102]⟩,⟨2,0x1feef94b47ebf34,0x10010201110,[.raw 2 0x3df7f57 21 0x138020536052c052b0a22021802130412020e0f11]⟩,⟨2,0xd2c95f1e688780,0x1020010101110,[.raw 2 0x1ff7757 10 0x138020c040136020904]⟩,⟨2,0x625190837a0,0x1100120101100,[.raw 2 0x17df75f 23 0x1350205380a36053405330a2f0a2b041d041a02180f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15512.length) := [(0x1d8410291bceca34,0,47),(0x12f56b1f15f1fc,1,46),(0xca897dd87572298,11,26),(0x5280df8df85c880,11,52),(0x1f5fe1cb76fd604,12,26),(0x400a1016f2ccd38,14,29),(0x4d156386fb07fec,14,53),(0xc9c4e49ac54610,17,19),(0x1c9bd202565c318,17,53),(0xc1d55fe4a1c6ac,18,55),(0x1238ae2042aa0c0,19,26),(0x38784042ccd128,20,20),(0x85b5908041692,20,39),(0x1e4054559363718,20,53),(0x4ff5d35d8c8478,20,55),(0x2aedfb1e25049c8,21,53),(0x16eefb88e9a15b8,22,34),(0x30fd26005ece0d8,22,53),(0x1448b712706e6b8,22,55),(0x3a52edd44afda04,22,56),(0x552e9a045ef430,23,29),(0x29620df2b2f169c,23,55),(0x131d4a229af9e0,24,24),(0x24ad42f856ccca8,24,29),(0xb3b26c840139848,24,36),(0x2db37a2a7b3fa2,24,39),(0x1286a20dc652170,24,44),(0x83bf243e623bda0,24,47),(0xc95fb3ad56fd0e4,24,50),(0x169b1badf55a44,24,51),(0x3a7518510c05e04,24,53),(0x38c1e16dae7eb0,25,29),(0x577f0ad234987b4,25,49),(0x5abff154c358dc,26,26),(0x2fbd4ac1720202e,26,46),(0x30f4b2d7db5a15a,26,50),(0x44c587fafe7df24,26,54),(0x380b77dadcd6908,27,47),(0x1cad169d23d1bdc,28,55),(0x14c975530120548,29,31),(0x1ce8ce57e73800,29,36),(0x881cf35295e47c0,29,44),(0x16d6b4efd14569c,29,46),(0x8dc189cae6bbe24,29,47),(0xaceeb79556fd068,29,54),(0x660a219959f7e48,31,34),(0x71988f55d3ec08c,31,47),(0x1bc1ec57a98cb70,31,54),(0x6d09776896798dc,32,53),(0xb4dc0657ea01d0,33,33),(0x123101c18d0e2d4,33,46),(0x1a9a3c9a747fdd2,33,54),(0xd465ba53cf7f68,33,55),(0xb38a2bcb3b03be,34,39),(0x1d5210dd7812cf48,34,48),(0x2a5274e4a923498c,34,51),(0x4ac4f4bb2147050,35,52),(0xbd786ebb88a1bc4,36,47),(0x16199f389794c5ac,36,55),(0x41a6c91ecf5880,38,53),(0x29de92ebdb587,39,39),(0x6b4053eed9017d,39,43),(0x5880f58e9134a,39,51),(0x1177f03fa469418e,43,43),(0x1dadf3e2f5e1ef0,43,56),(0x9f7dca43bc7d1a8,46,48),(0xfc547ff997b4d72,46,49),(0x399be2d43d6a94a,46,53),(0x139772bd70811d8e,47,50),(0x1f42b9bd5abd21c,47,53),(0x907a268f3905e02,49,52),(0x325fdc940f2067c,49,54),(0xa66c63f1ed7d2fc,51,51),(0x4c27276c876a82c,51,55),(0x1b7199d708f14aea,52,52),(0x1189bc6c17566aa,54,55),(0x25f5067c56a6380,54,56),(0x354f0aac64172ec,55,55),(0x4d3ae4ee6e90744,56,56)]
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
theorem conclusion : AffineWireTree.Solves t15512 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15512

namespace W113Vega13.C00.N15513
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15513
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15513.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x6594e,0x110101010002,[.raw 2 0x35dddff 8 0x136020137020304]⟩,⟨2,28382,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x2a349,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,90005,0x1001010101112,[.raw 2 0x1f77757 8 0x137020304013602]⟩,⟨2,68261,0x1110010200111,[.raw 2 0x15f7fd5 12 0x137012e012d022208013302]⟩,⟨2,73956,0x1110012000111,[.raw 2 0x15f7fd5 10 0x137012e012d06013302]⟩,⟨2,0x24bae,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1370133012e06012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15513.length) := [(2888,0,0),(5049,0,1),(5155,0,2),(5884,0,3),(4467,0,4),(5486,0,5),(5622,0,6),(5083,0,7),(5714,0,8),(4892,0,9),(6168,0,10),(4897,0,11),(4855,0,12),(3091,1,1),(5703,1,2),(5140,1,3),(5684,1,4),(5767,1,5),(5142,1,6),(5035,1,7),(5224,1,8),(5514,1,9),(4757,1,10),(5688,1,11),(5449,1,12),(0x110987,1,14),(0xf7417,1,17),(67745,1,18),(0x2b951,1,25),(0xfbe7c,1,35),(0x8c97a,1,46),(0x2e2f6,1,52),(0x15cdc4,1,54),(567,1,55),(2888,2,2),(4941,2,3),(5879,2,4),(5188,2,5),(4836,2,6),(5430,2,7),(5643,2,8),(5365,2,9),(4901,2,10),(5647,2,11),(5590,2,12),(3163,3,3),(4556,3,4),(5603,3,5),(5823,3,6),(5129,3,7),(5542,3,8),(4630,3,9),(6058,3,10),(4696,3,11),(4729,3,12),(0x7abad4,3,34),(0x2d5eb8,3,46),(0x12f760,3,55),(2591,4,4),(5726,4,5),(5505,4,6),(5011,4,7),(6145,4,8),(5553,4,9),(4947,4,10),(5202,4,11),(5653,4,12),(2784,5,5),(5115,5,6),(5446,5,7),(4386,5,8),(5790,5,9),(5020,5,10),(5880,5,11),(5406,5,12),(3013,6,6),(5578,6,7),(5132,6,8),(4820,6,9),(5356,6,10),(4827,6,11),(5174,6,12),(2594,7,7),(5789,7,8),(5465,7,9),(5549,7,10),(5101,7,11),(5398,7,12),(3021,8,8),(4222,8,9),(5166,8,10),(5101,8,11),(5413,8,12),(3461,9,9),(4976,9,10),(6353,9,11),(5849,9,12),(0x1fbd8e,9,55),(3076,10,10),(5179,10,11),(4943,10,12),(3018,11,11),(5587,11,12),(0x16b2a3,11,55),(2873,12,12),(54842,20,29),(0x499dc,20,47),(0x2fd0f,20,50),(93763,22,29),(464,22,43),(0x33e12,22,47),(0x8e8a5,22,53),(87474,24,29),(12881,24,39),(0x6f95a,24,47),(0x893c4,24,49),(0x22151,24,50),(0x6fba6,24,53),(656,26,39),(42845,26,43),(0x3a02e,26,49),(0x33fd4,26,53),(0x36073,26,55),(39846,29,32),(0x60019,29,35),(0x52e84,29,36),(0x64b26,29,43),(0x1a261,29,46),(0xfdeb3,29,47),(0x7709b,29,51),(0x6df77,29,53),(0x20c3cc,29,54),(0x8e048,31,47),(0x32f63,32,53),(57163,33,43),(13646,34,39),(0xcf1f3,34,43),(0x93461,34,48),(0x1f69da,34,51),(0x9c77e,34,53),(0x2d720f,34,55),(0x11f449,35,43),(0x25f553,35,53),(0x104cd0,36,36),(70280,36,47),(0x64ca1,36,51),(247,39,46),(13815,39,54),(0xd590a,43,46),(0x40817,43,47),(95679,43,51),(0x14bce6,43,52),(0x3d741,43,54),(0x8c800,46,48),(0x112c62,46,51),(0x222584,46,53),(0x160204,46,55),(44945,47,48),(0x11372b,47,50),(0x6e058,47,51),(0x1a4482,47,53),(0x1803a1,47,55),(0xe1284,49,51),(0x4b3a2,51,52),(0x24eb4,51,53),(0xdd15a,52,55),(0x4356ef,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(24573,![0,2,2,1,4,-2,1,-1,-2,0,-4,2,3]),(616,![11,4,-13,-1,22,-26,-1,30,20,-40,-12,-23,-4]),(1600,![17,19,-8,20,37,-11,-4,11,-40,-6,-21,17,1]),(1680,![3,26,31,-4,5,4,-40,-12,21,-6,-5,21,-2]),(452,![18,-19,-6,19,-15,-16,11,4,32,-40,23,-30,-15]),(59175,![2,1,-2,4,-1,2,0,-1,-4,0,2,1,-2]),(458,![24,8,-19,38,-14,17,5,-9,-40,4,15,9,-19]),(105,![3,37,-2,17,40,-6,15,4,-8,-36,-37,-9,-2])]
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
theorem conclusion : AffineWireTree.Solves t15513 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15513

namespace W113Vega13.C00.N15516
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15516
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15516.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x3b8f8,0x110101012001,[.raw 2 0x35dddfd 6 0x13702013602]⟩,⟨2,17101,0x1001010102110,[.raw 2 0x1f777d7 6 0x13602013702]⟩,⟨2,0x1f06d,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,0x22114,0x100120111100,[.raw 2 0x37df55f 27 0x413805350a3423310a2f232c01290a240a22041d1c184b17012b02]⟩,⟨2,0x260b8,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,0x18d15,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12b0222020206013102]⟩,⟨2,46899,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013102]⟩,⟨2,79348,0x100102111100,[.raw 2 0x37df55f 10 0x1370136012c06012b02]⟩,⟨2,10197,0x110010002111,[.raw 2 0x35f7fd5 8 0x138020133020c04]⟩,⟨2,78387,0x1110010002111,[.raw 2 0x15f7fd5 8 0x138020c04013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15516.length) := [(5990,0,0),(11206,0,1),(11336,0,2),(10041,0,3),(10852,0,4),(10791,0,5),(10816,0,6),(11220,0,7),(11654,0,8),(10238,0,9),(11174,0,10),(10881,0,11),(11584,0,12),(0x22ecf,0,46),(6076,1,1),(11195,1,2),(10872,1,3),(11598,1,4),(10752,1,5),(10754,1,6),(10809,1,7),(10458,1,8),(11022,1,9),(10260,1,10),(11433,1,11),(11629,1,12),(5658,2,2),(10770,2,3),(11230,2,4),(10781,2,5),(10817,2,6),(10949,2,7),(11457,2,8),(10371,2,9),(10914,2,10),(11166,2,11),(11370,2,12),(0x3fe3c3,2,34),(0x5f799,2,36),(0x1329ae,2,53),(6059,3,3),(11305,3,4),(11150,3,5),(11119,3,6),(10775,3,7),(10453,3,8),(11555,3,9),(10797,3,10),(11289,3,11),(10522,3,12),(5814,4,4),(10834,4,5),(10789,4,6),(10676,4,7),(10844,4,8),(10778,4,9),(10354,4,10),(11517,4,11),(11330,4,12),(0x466ed,4,50),(0x58ce6,4,53),(5582,5,5),(11167,5,6),(11118,5,7),(10840,5,8),(11382,5,9),(11211,5,10),(10842,5,11),(10745,5,12),(5590,6,6),(11095,6,7),(10865,6,8),(11383,6,9),(11222,6,10),(10854,6,11),(10741,6,12),(5616,7,7),(11080,7,8),(11120,7,9),(11344,7,10),(10688,7,11),(10953,7,12),(6144,8,8),(9876,8,9),(11425,8,10),(10949,8,11),(11202,8,12),(6200,9,9),(11041,9,10),(10829,9,11),(10448,9,12),(0x18a7fe,9,47),(5879,10,10),(10541,10,11),(10620,10,12),(0x4af617,10,36),(5720,11,11),(11180,11,12),(0xf79a4,11,56),(0x3d7a3a,12,12),(0x37ac3d,12,56),(0x92f2a,14,36),(4156,15,29),(0x2297f,17,29),(0x23ecf,18,29),(10942,18,44),(61257,18,46),(27091,18,47),(82433,19,29),(0x1bb3e,19,56),(0x3413c,20,34),(0x445e5,22,34),(63496,22,47),(0x550fb,24,29),(36567,24,47),(0x89256,24,49),(0x592ab,24,50),(0x94695,24,53),(0x159399,24,54),(87363,25,46),(19736,26,29),(0x4fbbc,26,34),(0x26998,27,34),(0x2cded,27,46),(25090,29,32),(0x39d45,29,34),(7550,29,42),(0x3878e,29,44),(0x216e6,29,50),(54945,29,53),(0x69594,29,56),(0x66ba2,32,36),(988,32,49),(0x26079,33,34),(0x4c073,34,44),(0x9eeda,34,47),(0x34e2e,34,50),(0x2a6eb2,34,51),(0x39ef57,34,54),(0x1c4852,34,56),(0x576e8,35,36),(0x5accd,35,49),(0x24adca,35,52),(0x68483,36,55),(0xbd983,43,43),(0xadb91,43,52),(0x528bc,43,56),(0x1c3bc,44,44),(0x113509,44,46),(0x525fd,44,49),(0x91bb2,44,50),(0x25364,44,51),(0xae8f2,44,53),(0x61f39,46,49),(0x9e66e,46,50),(0x154997,46,51),(0x7c4ea,46,53),(0x1a440f,46,54),(0xa0b33,46,56),(0x253acd,47,50),(0x1d4f72,47,51),(0x150605,47,54),(0xf7c82,47,56),(0x1e57ba,49,52),(0xee277,52,55),(42536,53,56),(0x5e41a,55,55),(0xb6250,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1128,![3,-40,-8,-8,-31,11,11,15,18,5,35,-23,-20]),(306,![32,2,18,-29,1,-10,-10,2,34,-40,2,0,21]),(1157,![23,25,-11,-40,-15,4,4,16,-27,27,0,-18,15])]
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
theorem conclusion : AffineWireTree.Solves t15516 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15516

namespace W113Vega13.C00.N15518
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15518
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15518.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2c59b,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,0x5cf99,0x110101012001,[.raw 2 0x35dddfd 6 0x13702013602]⟩,⟨2,43270,0x110121000110,[.raw 2 0x35ddfd7 28 0x8812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413013402]⟩,⟨2,0x1c163,0x1001010102110,[.raw 2 0x1f777d7 6 0x13602013702]⟩,⟨2,0x18930,0x100102111100,[.raw 2 0x37df55f 10 0x1370136012c06012b02]⟩,⟨2,44301,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013102]⟩,⟨2,22803,0x110012000111,[.raw 2 0x35f7fd5 17 0x12d0202380136013401330130012e030d]⟩,⟨2,12435,0x110010201111,[.raw 2 0x35f7f55 12 0x1340130012f022208013802]⟩,⟨2,24233,0x1110010200111,[.raw 2 0x15f7fd5 10 0x12d0222020c06013302]⟩,⟨2,74776,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15518.length) := [(1997,0,0),(6569,0,1),(5880,0,2),(4636,0,3),(5193,0,4),(5337,0,5),(5201,0,6),(5172,0,7),(7158,0,8),(6824,0,9),(5482,0,10),(5536,0,11),(6991,0,12),(0xda76f,0,47),(0x3eba5a,0,57),(2310,1,1),(5837,1,2),(6173,1,3),(5858,1,4),(5886,1,5),(6178,1,6),(6085,1,7),(5229,1,8),(4185,1,9),(5619,1,10),(5223,1,11),(5298,1,12),(0x91742,1,52),(1678,2,2),(5819,2,3),(4632,2,4),(5973,2,5),(5749,2,6),(7039,2,7),(5684,2,8),(5645,2,9),(6853,2,10),(4465,2,11),(4745,2,12),(0x14e54b,2,53),(2519,3,3),(5494,3,4),(5595,3,5),(5510,3,6),(5162,3,7),(6680,3,8),(6217,3,9),(5459,3,10),(5573,3,11),(6028,3,12),(2514,4,4),(5592,4,5),(5651,4,6),(6242,4,7),(6360,4,8),(5618,4,9),(6141,4,10),(4845,4,11),(5979,4,12),(2594,5,5),(5426,5,6),(5704,5,7),(5683,5,8),(5944,5,9),(5690,5,10),(5884,5,11),(6844,5,12),(2698,6,6),(5459,6,7),(5811,6,8),(6303,6,9),(5641,6,10),(6011,6,11),(6134,6,12),(2245,7,7),(5930,7,8),(6267,7,9),(4821,7,10),(6471,7,11),(5644,7,12),(1989,8,8),(5088,8,9),(5716,8,10),(6322,8,11),(4919,8,12),(2121,9,9),(5944,9,10),(5184,9,11),(5172,9,12),(0x3c5d0a,9,34),(0x1e1910,9,36),(2520,10,10),(6352,10,11),(5718,10,12),(0x106098,10,53),(2274,11,11),(5414,11,12),(0x18ae3a,11,52),(1185,12,12),(0x49e46,14,29),(0x48495,14,34),(0x473a4,14,36),(5864,18,34),(0x4f7f0,18,47),(0x291fc,18,57),(0x198f6,19,24),(76800,20,47),(0x1d987,22,47),(0x64647,22,53),(0x3828d,24,36),(0x4a10c,24,43),(0x21917,24,47),(0x4d07d,24,49),(0x419a1,24,50),(0x78d98,24,53),(0xcd449,24,54),(56385,25,29),(84826,25,46),(0x4a855,26,53),(6107,27,29),(0x55aa2,27,47),(1652,29,42),(27841,29,43),(0x2c46f,29,45),(0xbd60d,29,50),(0x527e3,29,51),(0x59cd3,29,52),(0x543d1,29,53),(0xb40c9,29,54),(0x6edaf,29,56),(14565,32,49),(0xececd,34,35),(0x184d0c,34,48),(0x1501d0,34,50),(0x16ffa8,34,51),(0x115314,34,53),(0x2f9cce,34,54),(2925,35,46),(0x2230fe,35,52),(0x7f314,35,53),(6831,40,55),(6840,42,47),(0x87e7a,43,46),(0xe0d7a,43,47),(0x11f5ce,43,52),(0x77a2f,44,49),(0x1d7423,45,57),(0x3e1c3,46,49),(0x12f430,46,50),(0x14463d,46,53),(0x9759f,46,54),(0x38169,46,56),(0x3826d8,47,50),(0x1127e1,47,53),(0x212f5f,47,54),(0x5cf65,49,51),(26514,49,52),(0xbbb85,49,55),(0x2630d,49,57),(0x127ba2,50,52),(0xf0959,50,57),(0x174bc2,51,57),(0x1f02d,53,57),(85731,54,57),(0x612a2,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(6440,![0,4,1,1,3,-1,-1,-1,-1,-1,-3,2,2]),(1156,![3,40,13,13,34,-15,-15,-11,-15,-14,-26,17,15]),(708,![34,-1,-28,26,4,0,0,24,-40,-9,15,2,-19]),(1308,![40,-1,6,-29,-12,-8,-8,7,-2,-2,5,-1,38]),(464,![1,15,40,4,27,-12,-11,-24,-18,11,-23,35,20]),(1356,![29,-27,14,10,15,16,15,-8,-16,-27,-9,3,-40]),(547,![10,-24,12,8,-4,-13,6,16,-5,-27,5,-7,40])]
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
theorem conclusion : AffineWireTree.Solves t15518 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15518

namespace W113Vega13.C00.N15521
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15521
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15521.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2a158,0x110101012001,[.raw 2 0x35dddfd 6 0x13702013602]⟩,⟨2,0x1adda,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,0x1d457,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x30a22,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,48091,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013102]⟩,⟨2,69225,0x110101002110,[.raw 2 0x35ddfd7 10 0x1390132012e06013402]⟩,⟨2,38964,0x110012000111,[.raw 2 0x35f7fd5 17 0x12d0202380136013401330130012e030d]⟩,⟨2,51165,0x2110010001111,[.raw 2 0x35f7f55 6 0x13b02013802]⟩,⟨2,46564,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x2345b,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13b02013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15521.length) := [(9296,0,0),(17953,0,1),(17847,0,2),(18263,0,3),(18052,0,4),(18604,0,5),(18593,0,6),(18545,0,7),(18187,0,8),(18298,0,9),(18496,0,10),(18196,0,11),(18202,0,12),(9816,1,1),(19170,1,2),(18758,1,3),(19461,1,4),(17954,1,5),(17941,1,6),(17492,1,7),(17448,1,8),(18639,1,9),(17553,1,10),(19083,1,11),(19017,1,12),(9676,2,2),(18511,2,3),(19103,2,4),(17965,2,5),(18021,2,6),(17641,2,7),(18384,2,8),(18355,2,9),(17825,2,10),(18641,2,11),(18555,2,12),(0x28b47d,2,34),(9235,3,3),(18703,3,4),(18247,3,5),(18258,3,6),(18098,3,7),(17941,3,8),(18434,3,9),(18093,3,10),(18579,3,11),(18610,3,12),(0x5196a2,3,34),(9757,4,4),(18318,4,5),(18309,4,6),(17189,4,7),(17332,4,8),(18288,4,9),(17412,4,10),(18910,4,11),(18748,4,12),(0x4326df,4,34),(9520,5,5),(19061,5,6),(17987,5,7),(17884,5,8),(17821,5,9),(18133,5,10),(18074,5,11),(17901,5,12),(9505,6,6),(17998,6,7),(17902,6,8),(17831,6,9),(18112,6,10),(18057,6,11),(17889,6,12),(9851,7,7),(19402,7,8),(18775,7,9),(19383,7,10),(18029,7,11),(18310,7,12),(10155,8,8),(18405,8,9),(19275,8,10),(17683,8,11),(17893,8,12),(9423,9,9),(18582,9,10),(18634,9,11),(18822,9,12),(0x19c2b,9,24),(9577,10,10),(17966,10,11),(18208,10,12),(9423,11,11),(18876,11,12),(9483,12,12),(0x534a4,12,29),(0x968be,12,59),(0x1dc7a,14,24),(0x2bdae,14,29),(0xbb765,14,36),(53644,14,46),(0x34429,14,53),(0x1c2e1,17,29),(28551,17,46),(87171,21,29),(0x19a55,21,34),(0x6c3d8,22,34),(0x56ab1,22,47),(0x2ee4e,23,34),(68969,24,43),(0xa0dcd,24,46),(0xef8c5,24,50),(0x65e47,24,56),(0x1332be,24,57),(5764,25,29),(0x221e0,25,46),(0x68109,26,34),(0x685be,26,46),(0x51163,28,34),(0x3044a,29,35),(0x19525,29,43),(0x38c12,29,45),(98265,29,47),(0xd380a,29,50),(27817,29,53),(48640,29,54),(97719,29,59),(0x29630,30,34),(0x1a692,31,46),(0x575aa,33,34),(0x1db19f,34,51),(0x2095a4,34,57),(0x45aa0,35,52),(0x296ac,35,53),(0x2089c7,36,43),(0xaddac,36,58),(9188,39,47),(0x50da0,43,43),(0x1360b3,43,47),(0x205d7c,43,52),(0x4c801,43,56),(24530,44,49),(0x5c39e,44,53),(0x7b777,44,57),(0x22023,46,47),(0x10dde8,46,50),(0x249902,46,51),(0x4b55c,46,54),(0x72d14,46,57),(0x50ee3,47,47),(0x211e2f,47,48),(0xd2f4f,47,50),(0xcd882,47,51),(0x1a457,47,54),(0xe55a8,47,57),(0x7f5c0,47,58),(0x64bbb,49,52),(0xd82b0,49,55),(0xee43a,52,55),(0xf2255,52,57),(0x129561,53,58),(0x1c71d,53,59),(0xcf95f,55,55),(0x71059,55,56),(0x66c5e,55,58),(0x5a6be,56,57),(0xe5843,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(68265,![1,-4,-2,-1,-4,0,0,4,4,0,3,-2,-2]),(49,![9,-40,-24,-13,-40,1,1,38,40,0,32,-22,-16]),(66379,![2,1,0,-4,1,0,0,0,1,-2,0,-1,4]),(230,![14,-21,-19,-5,0,40,40,-23,-26,-30,-13,-14,-26]),(420,![19,1,-37,5,-8,0,0,20,-40,20,8,15,22])]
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
theorem conclusion : AffineWireTree.Solves t15521 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15521

namespace W113Vega13.C00.N15522
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15522
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15522.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x32dd7,0x110101012001,[.raw 2 0x35dddfd 6 0x13702013602]⟩,⟨2,84754,0x1001020111001,[.raw 2 0x1f7f57d 28 0x1340208812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0x21304,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,0x18ee7,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,69059,0x1001102111000,[.raw 2 0x1f5f57f 17 0x2380136013401330130012e030d012d02]⟩,⟨2,0x1f4e2,0x110101002110,[.raw 2 0x35ddfd7 10 0x1390132012e06013402]⟩,⟨2,88573,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,25451,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x221f7,0x1110010201111,[.raw 2 0x15f7f55 19 0x13601340130012e022d0422020c020f013b02]⟩,⟨2,13513,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013102]⟩,⟨2,4256,0x1110012001111,[.raw 2 0x15f7f55 17 0x13601340130012e022d020c020d013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15522.length) := [(9247,0,0),(17857,0,1),(18380,0,2),(18130,0,3),(18227,0,4),(18247,0,5),(18226,0,6),(17476,0,7),(18091,0,8),(17354,0,9),(18026,0,10),(17861,0,11),(17180,0,12),(9083,1,1),(18090,1,2),(17952,1,3),(18185,1,4),(18005,1,5),(18005,1,6),(17880,1,7),(17973,1,8),(18062,1,9),(18039,1,10),(17888,1,11),(17982,1,12),(9697,2,2),(18122,2,3),(18395,2,4),(18048,2,5),(18075,2,6),(16889,2,7),(18230,2,8),(17597,2,9),(17761,2,10),(18286,2,11),(17564,2,12),(0x8b549,2,29),(9053,3,3),(18247,3,4),(18084,3,5),(18093,3,6),(17825,3,7),(17860,3,8),(17903,3,9),(17989,3,10),(18096,3,11),(17780,3,12),(9000,4,4),(17632,4,5),(17589,4,6),(18355,4,7),(17654,4,8),(18554,4,9),(17774,4,10),(18978,4,11),(19196,4,12),(8940,5,5),(17884,5,6),(18271,5,7),(18307,5,8),(17949,5,9),(17976,5,10),(18200,5,11),(18421,5,12),(8917,6,6),(18319,6,7),(18294,6,8),(17972,6,9),(17970,6,10),(18174,6,11),(18458,6,12),(9209,7,7),(17372,7,8),(18353,7,9),(18303,7,10),(17480,7,11),(17499,7,12),(9543,8,8),(17107,8,9),(18144,8,10),(17082,8,11),(17033,8,12),(9514,9,9),(17955,9,10),(18341,9,11),(18474,9,12),(0xfde45,9,34),(9055,10,10),(17917,10,11),(18103,10,12),(9137,11,11),(17434,11,12),(0x24a74,11,24),(8469,12,12),(50032,12,14),(79179,14,14),(38723,14,24),(40440,14,26),(0x28903,14,29),(0x106ec0,14,36),(18737,14,50),(27041,14,52),(21447,14,58),(0x86b68,17,34),(0x1bfb7,18,24),(13726,18,29),(0x6cece,18,47),(72862,19,46),(39139,20,46),(49972,21,46),(21887,22,29),(0xd8087,22,34),(72243,22,46),(0xcb12c,22,47),(0x2f8e0,23,46),(0xb1180,24,50),(0xd4e36,24,57),(0x1a81d0,26,34),(0x60e73,26,46),(0x2953e,28,34),(0x21d56,28,46),(0x10cfc9,29,35),(21908,29,44),(0x7c55a,29,45),(0xeec83,29,50),(18741,29,52),(0x4f085,29,53),(38686,29,55),(0x80426,30,46),(0x259bb,31,34),(40285,32,46),(0x42c25,32,53),(0x6515b,33,46),(42940,34,39),(0x2b834a,34,48),(0x186f08,34,52),(697,34,53),(0x21254f,34,57),(0x379ad,34,58),(0xcf9eb,35,36),(0x5cd69,35,53),(0x13659e,36,47),(0xdb9c0,36,59),(0x71e9f,43,47),(0x75c5d,43,52),(0x1d22b,44,53),(71633,44,55),(0x44163,44,57),(0x41dcf,46,51),(0xa2ad5,46,57),(0x4c4e8,46,59),(46821,47,48),(0x33661b,47,50),(0xd1a87,47,53),(0x8421b,47,54),(0x2740cc,47,57),(0x54e6d,50,52),(0x39603,50,55),(0x450ef,52,59),(87741,53,57),(0x11db01,53,58),(80599,53,59),(0x39b3c,57,59),(0xec594,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(90045,![0,4,1,2,3,0,0,-3,-3,-1,-3,1,1]),(88,![11,-32,27,-1,-3,5,5,-8,-5,22,-9,40,-2]),(50080,![1,1,4,1,2,-1,-1,-3,-2,1,-1,3,1]),(238,![9,6,40,8,25,-5,-5,-26,-18,5,-12,26,5]),(1890,![40,-18,-16,18,3,4,4,17,-24,-21,2,17,-14]),(1243,![23,-1,27,2,-19,3,3,-22,40,-38,-1,-13,-19]),(1283,![15,4,8,5,-26,-14,-14,20,15,2,-4,21,40])]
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
theorem conclusion : AffineWireTree.Solves t15522 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15522

namespace W113Vega13.C00.N15523
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15523
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15523.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x45ed5,0x110101012001,[.raw 2 0x35dddfd 6 0x13702013602]⟩,⟨2,0x27571,0x110201000111,[.raw 2 0x35fdfd5 35 0x132024b3a463905384b342333052f01912e4b2b012901962401e622101d561801fa1b]⟩,⟨2,65147,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,35464,0x1001010102110,[.raw 2 0x1f777d7 6 0x13602013702]⟩,⟨2,0x1ad82,0x1001210111000,[.raw 2 0x1f7757f 35 0x4b3a463905384b342333052f01912e4b2b012901962401e622101d561801fa1b013202]⟩,⟨2,31724,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,90036,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,23498,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12b0222020206013102]⟩,⟨2,84513,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,72805,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013102]⟩,⟨2,31871,0x1210100111100,[.raw 2 0x1ddf55f 10 0x12e0222020206013a02]⟩,⟨2,7431,0x110021000111,[.raw 2 0x35fdfd5 35 0x12d024b3a463905384b342333052f01912e4b2b012901962401e622101d561801fa1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15523.length) := [(37101,0,0),(76649,0,1),(75895,0,2),(75611,0,3),(75462,0,4),(74707,0,5),(74820,0,6),(76058,0,7),(77064,0,8),(76933,0,9),(75838,0,10),(76009,0,11),(75629,0,12),(37657,1,1),(75580,1,2),(75740,1,3),(75797,1,4),(76220,1,5),(76317,1,6),(75537,1,7),(74987,1,8),(75008,1,9),(75769,1,10),(75642,1,11),(75762,1,12),(37889,2,2),(75779,2,3),(75692,2,4),(75970,2,5),(75855,2,6),(75743,2,7),(75573,2,8),(75562,2,9),(75717,2,10),(75660,2,11),(75738,2,12),(0xec8080,2,34),(37846,3,3),(75749,3,4),(75617,3,5),(75633,3,6),(75768,3,7),(75907,3,8),(75898,3,9),(75793,3,10),(75806,3,11),(75801,3,12),(37850,4,4),(75613,4,5),(75608,4,6),(75835,4,7),(75970,4,8),(75904,4,9),(75738,4,10),(75753,4,11),(75714,4,12),(37560,5,5),(75085,5,6),(75965,5,7),(76651,5,8),(76588,5,9),(75793,5,10),(75902,5,11),(75764,5,12),(37512,6,6),(75986,6,7),(76596,6,8),(76597,6,9),(75752,6,10),(75843,6,11),(75749,6,12),(37828,7,7),(75395,7,8),(75440,7,9),(75696,7,10),(75683,7,11),(75725,7,12),(37280,8,8),(74621,8,9),(75645,8,10),(75548,8,11),(75732,8,12),(37317,9,9),(75636,9,10),(75537,9,11),(75703,9,12),(28078,9,24),(37823,10,10),(75685,10,11),(75663,10,12),(0x7c842,10,58),(37812,11,11),(75666,11,12),(37810,12,12),(0x254da,12,29),(0x1d720,13,46),(63641,14,24),(0x1152fb,14,36),(0x2ece6,14,46),(0x63124,14,52),(0x423a5,14,58),(0x1a6e9,15,46),(3160,18,47),(0x168158,22,34),(0xfbd84,22,47),(0x41216,22,58),(83055,24,24),(1184,24,38),(0x2b121,24,43),(0x97382,24,46),(0x27ae3,24,47),(32507,24,53),(0x771e7,24,56),(0xaf2b0,24,57),(0xd3145,24,58),(0x594ff,25,46),(0x550ee,26,46),(0x1bf231,29,35),(0xc2169,29,36),(0x1a932,29,43),(0x207ee,29,47),(0xc7c9b,29,50),(0x35999,29,53),(0x2a60e,29,54),(0x3e33d,29,56),(0x100e3e,29,58),(0x26d53,32,36),(0x181d1e,34,35),(0x2e2eeb,34,36),(0x112634,34,43),(0x135202,34,46),(0x1fca5c,34,51),(0x46d26b,34,52),(0x25b8b1,34,53),(0x247e76,34,56),(0x399784,34,57),(0x27f7ff,35,36),(0x120667,35,55),(0x277aa1,35,58),(0x54af5,36,47),(0xedf74,36,55),(19582,38,46),(31642,40,46),(45535,42,46),(0x6f786,43,43),(0xe9d3a,43,52),(0x58a1d,44,56),(0x997b4,44,57),(0x64ea1,46,53),(0x5038a,46,54),(0x1a09b4,46,57),(0x1c4449,47,50),(0x4702e,47,51),(0x128d93,47,53),(0xaa2d0,47,56),(0x8ece8,47,57),(0x18f68e,47,58),(0xce883,49,55),(0x86012,50,55),(97620,51,55),(64057,51,56),(93431,52,56),(0x2018e0,52,58),(0x1aa05b,55,55),(0x1027ca,55,56),(0x4e99c,56,56),(0x660a1,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(801,![5,39,31,15,40,-10,-10,-34,-28,3,-30,31,16]),(1272,![40,-22,-6,4,6,26,26,-10,-35,-34,-2,-6,0]),(725,![24,-13,8,-24,6,-10,-10,11,-1,14,15,8,40])]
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
theorem conclusion : AffineWireTree.Solves t15523 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15523

namespace W113Vega13.C00.N15524
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15524
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15524.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x8f2a6e6,0x1001010200110,[.raw 2 0x1f77fd7 19 0x137020534052e052d1e2414230221081c190f]⟩,⟨2,0x64b5812,0x110101211001,[.raw 2 0x35ddd7d 19 0x534052e052d1e2414230221081c190f013702]⟩,⟨2,0xe268a0c,0x1001020111001,[.raw 2 0x1f7f57d 28 0x1340208812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0xa152d8e,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,0x199de48,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,0x59de7e,0x1011010200111,[.raw 2 0x1d77fd5 12 0x13701340132020a08013102]⟩,⟨2,0x62c66b0,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x24e36ef,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04012d02]⟩,⟨2,0x6792ec0,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013102]⟩,⟨2,0x3398a49,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15524.length) := [(0xd2768,0,0),(0x1a5613,0,1),(0x1a58e6,0,2),(0x1a50cc,0,3),(0x1a5210,0,4),(0x1a51f3,0,5),(0x1a5084,0,6),(0x1a4fd2,0,7),(0x1a5652,0,8),(0x1a5126,0,9),(0x1a51a7,0,10),(0x1a53c6,0,11),(0x1a5525,0,12),(0x5e1602a,0,47),(0xd294a,1,1),(0x1a523f,1,2),(0x1a5283,1,3),(0x1a5157,1,4),(0x1a523c,1,5),(0x1a5073,1,6),(0x1a537f,1,7),(0x1a555f,1,8),(0x1a51e1,1,9),(0x1a5534,1,10),(0x1a5171,1,11),(0x1a54f8,1,12),(0xd26a4,2,2),(0x1a533e,2,3),(0x1a54f8,2,4),(0x1a51cf,2,5),(0x1a518c,2,6),(0x1a540c,2,7),(0x1a5024,2,8),(0x1a557a,2,9),(0x1a5543,2,10),(0x1a5026,2,11),(0x1a5629,2,12),(0x99c34295,2,34),(0x336e7568,2,53),(0xd2921,3,3),(0x1a50ce,3,4),(0x1a52cf,3,5),(0x1a53da,3,6),(0x1a5372,3,7),(0x1a5405,3,8),(0x1a5205,3,9),(0x1a52a1,3,10),(0x1a52ec,3,11),(0x1a50bd,3,12),(0x191839067,3,34),(0xd26ee,4,4),(0x1a5256,4,5),(0x1a524d,4,6),(0x1a548a,4,7),(0x1a5836,4,8),(0x1a5052,4,9),(0x1a54dd,4,10),(0x1a5299,4,11),(0x1a5221,4,12),(0xd2808,5,5),(0x1a5650,5,6),(0x1a5690,5,7),(0x1a4eab,5,8),(0x1a53f1,5,9),(0x1a51bd,5,10),(0x1a530a,5,11),(0x1a53bb,5,12),(0xd2a19,6,6),(0x1a5219,6,7),(0x1a536a,6,8),(0x1a523a,6,9),(0x1a5216,6,10),(0x1a536b,6,11),(0x1a4d82,6,12),(0x162de1f5,6,46),(0xd2733,7,7),(0x1a538a,7,8),(0x1a5272,7,9),(0x1a50d9,7,10),(0x1a53e0,7,11),(0x1a4e3f,7,12),(0xd2587,8,8),(0x1a565a,8,9),(0x1a5177,8,10),(0x1a5272,8,11),(0x1a5923,8,12),(0xd285f,9,9),(0x1a5329,9,10),(0x1a53a0,9,11),(0x1a50c3,9,12),(0x2142a7b4,9,29),(0x14ad6c3e6,9,36),(0x1625033d,9,47),(0xd28a9,10,10),(0x1a53bb,10,11),(0x1a5526,10,12),(0x201290e2,10,53),(0xd28e9,11,11),(0x1a52a5,11,12),(0xe7fdccd,11,24),(0x9dbc3e7,11,29),(0xd29a9,12,12),(0x382f0c26,12,55),(0x1429bb0c,14,29),(0x3350e5b1,14,36),(0x15f453f9,14,52),(0x9f9e851,14,53),(0x3682a5c,14,55),(0x1975e016,17,34),(0x15db7b79,17,46),(0x162164a,18,29),(0x9c066e9,18,47),(0x4d5328e,18,55),(0x96f4885,21,46),(0x193d7a9f,22,36),(0x4b400ca,22,44),(0x1bba8951,22,46),(0x540d4d8a,22,47),(0xd508dd8,22,52),(0x6ed1725,22,53),(0x118401a5,22,55),(0x2bf3c738,24,34),(0x137631e9,24,43),(0x2db0377,24,46),(0x17e48b68,24,48),(0x13121186,24,49),(0xa72421c,24,50),(0x18d8bad8,24,55),(0x51a2f85,26,46),(0x4275172c,29,35),(0xb7e7b1,29,40),(0x1619e6be,29,43),(0x58ff14d,29,51),(0x8bd8e65,29,52),(0xbd7da32,29,53),(0x7abd7e1,29,55),(0x26c4a9c8,31,46),(0x157d5da9,32,34),(0x60bb3ff,32,46),(0x44d764,32,53),(0x1f57b01,33,34),(0x277d6f02,34,48),(0x8ef6f297,34,51),(0x44635763,34,52),(0x11860a4c,35,46),(0x493a6f87,35,52),(0x443978a,43,47),(0x123e3d5e,43,55),(0x3e9c5c90,46,49),(0x2a5eb616,46,51),(0x4cb2e21c,46,52),(0x965c2d5,46,53),(0x5678878b,47,50),(0x443a757,47,51),(0x4e86a020,47,53),(0x451afa40,52,52),(0x44f965c9,52,55),(0x4fe2193e,54,55),(0xa2bac85,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2311fac,![0,3,3,1,4,-1,-1,-3,-3,0,-2,2,1]),(79821,![5,28,30,14,40,-7,-7,-29,-34,-2,-25,25,11]),(0x78f67,![18,-40,3,-19,-17,7,9,19,9,5,27,7,-5]),(0x14dd7f0,![3,2,2,-1,0,-2,-3,-1,2,0,2,0,4]),(0x16cd8d,![31,16,18,-11,2,-19,-28,-8,16,-5,17,-2,40]),(0x1cda9d,![32,-4,-40,10,24,-4,4,6,-32,21,5,-10,10]),(0x1064325,![3,-4,-1,-4,-4,3,3,0,2,-2,1,-1,2]),(0x264cbbe,![3,0,3,-1,0,-2,-2,1,-2,0,2,4,4]),(0x12f36d6,![2,-2,3,3,1,3,-2,-2,0,-4,1,1,-3]),(0x6a88e0,![4,-2,0,-1,-3,-1,-1,2,2,-1,3,0,1]),(0x9d999,![40,-21,1,-8,-25,-9,-7,23,22,-13,31,0,8]),(0x103d73,![3,-7,-4,2,2,37,-19,-34,33,-9,8,1,-40]),(0x10cfc1,![1,-14,0,32,17,28,-40,9,-12,-15,-3,-20,35])]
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
theorem conclusion : AffineWireTree.Solves t15524 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15524

namespace W113Vega13.C00.N15527
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15527
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15527.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xe0cd8e723227ba8a,0x110101020001,[.raw 2 0x35ddffd 21 0x136020537052f052e0a23041a041802140a010f11]⟩,⟨2,0x12d704b3909d6f774,0x120101010001,[.raw 2 0x37dddfd 19 0x136020537052f052e0a230218041604140f0f]⟩,⟨2,0xb814ad5d4bf02dac,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,0x4e7f6926c9442ac4,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,0x8ce17c871a9ba082,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04012d02]⟩,⟨2,0x81f644339fcc3352,0x100101211000,[.raw 2 0x37ddd7f 19 0x1310205350a241422021802160215040e0f0f]⟩,⟨2,0x9b7b409f4db21b48,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x2c2e75b806ac8d10,0x1101211001,[.raw 2 0x3f5dd7d 14 0x1340133013206012f0222020c06]⟩,⟨2,0xebd6e2e8b590bc44,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020133020c04]⟩,⟨2,0x3b713199c1d1c382,0x1011010200111,[.raw 2 0x1d77fd5 19 0x5350a241422021802160215040e0f0f013102]⟩,⟨2,0x143a9360cdd5acd0,0x1001010121110,[.raw 2 0x1f77757 21 0x537052f052e0a23041a041802140a010f11013602]⟩,⟨2,0x4ca8546cc19721de,0x101001020011,[.raw 2 0x377dff5 25 0x137020a350534052f052e1e240220061804160215060f1915]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15527.length) := [(0x2cee56f29e8de994,2,16),(0x159b125c501cfa88,3,25),(0x12d20e47407a9d40,3,42),(0x141d5df64f87c10,9,42),(0x18c9aab437a3d130,12,16),(0x601c76e900d434d1c,13,36),(0x280a8a59c2abdaa,13,54),(0xd7fcc44b25ff26fc,14,14),(0x9fb75bba30161ac8,14,16),(0xdb3bfb2b0f7b9634,14,22),(0xcfea5e80436bd26c,14,24),(0x3b4ee48d8a22f82d4,14,34),(0x32a3977653a6d0ba,14,46),(0x2908d99b8b165f742,14,55),(0xa7d3f7d56156df6a,15,54),(0x1ad9f88804a60862c,15,55),(0x171e59143b853a80,16,17),(0x42c55c5b32fe8a6c,16,22),(0x1064bc175b8313620,16,24),(0xf48ef166ce50aa00,16,26),(0x2a78cbe02c553a6ee,16,48),(0x1e657f7d8d23fa1b4,17,55),(0x20fc3eff406b5df8,18,25),(0x214ff3a512de58fe8,18,34),(0x94ee15c18960e5c,18,39),(0x37dac2b9c26110100,18,46),(0x15289e13e5576f00a,18,47),(0x1f5980ed18a3bd072,18,49),(0x143fe1a8be2c791f8,18,51),(0x13d0df8f8fe493f4a,18,53),(0x1958cc3251a254d76,18,55),(0xb88b01195fd16c7c,20,36),(0x1a647cb427fe5826,20,42),(0x2327a0bb7525a8304,20,49),(0x25dc13478a5c563cc,21,34),(0x1be19b9d38f2f1610,22,36),(0x1ecb1966caef2413e,22,52),(0xa33803cc68f9b7e8,24,24),(0x27286e2a89ab5320,24,31),(0x1c97ebe4324b8660,24,33),(0xdb39c751451ca88,24,42),(0xd0a9832b2216a904,24,44),(0x198296af7978da61e,24,47),(0x204c1471654840cdc,24,50),(0x3fa2d2920d49404,25,46),(0x20573c0f057fe604a,25,55),(0x96b605532a98fee0,26,31),(0xc9397f8f523e738,26,36),(0x41e033caf9d5f934,26,54),(0x3b81ad80e133bd1c8,26,55),(0x32fe06ad375a4508,27,35),(0x2f867d069b1dea398,27,47),(0x1a13ab3262e8e9d94,27,53),(0xc1cadf94aaf9daca,27,54),(0x780b9dbf16888654,28,54),(0x10bf8af055e0a58b2,29,44),(0x1cee602fb6a2ad130,31,34),(0x6d2c0160c6843278,31,46),(0x2a53bc3c854e94dc8,31,47),(0x5dc75a43014bf8e8,31,52),(0xcd04db4e61e6d86a,31,53),(0x27dd778c725fac258,32,34),(0x1ed4c65945f9ff74c,33,54),(0xdbdac6f81203ce78,33,55),(0x557ef5cc5f6f48ac,34,40),(0x8472b5e89ba0772,34,42),(0x7dda1e461dcbc840,36,38),(0x1529a9de479ec200,36,39),(0x230c9a9cd42f375e,38,54),(0x1dcea830823c5bc6,40,43),(0xb4f8bb940f78c8c,42,46),(0x237f5b0ce3647817,42,55),(0x43aa953b9653e1417,43,43),(0xe2cced59bd658bf0,43,51),(0x1e390beeee4f72850,43,52),(0x966906f5acefe37c7,45,54),(0x125867055e8b70ec,47,48),(0x78d1e9f707e525d2d,52,52),(0xdd878dbb1a5bc048,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 88
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t15527 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15527

namespace W113Vega13.C00.N15529
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15529
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15529.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2ceb6,0x110010002111,[.raw 2 0x35f7fd5 8 0x138020133020c04]⟩,⟨2,0x29058,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,0x1b082,0x1110010002111,[.raw 2 0x15f7fd5 8 0x138020c04013302]⟩,⟨2,84016,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020131020204]⟩,⟨2,0x20d64,0x110020001111,[.raw 2 0x35fff55 21 0x1380205360a31052f052c142b0a22081802130f11]⟩,⟨2,84575,0x100102111100,[.raw 2 0x37df55f 8 0x131020204012b02]⟩,⟨2,50393,0x1020110101100,[.raw 2 0x1fd775f 8 0x137020135020b04]⟩,⟨2,22475,0x1001101211001,[.raw 2 0x1f5dd7d 14 0x13401330132020c08012f022204]⟩,⟨2,0x27619,0x121001010011,[.raw 2 0x377ddf5 8 0x135020b04013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15529.length) := [(11122,0,0),(22208,0,1),(22176,0,2),(22195,0,3),(22254,0,4),(22200,0,5),(22194,0,6),(22223,0,7),(22191,0,8),(22225,0,9),(22181,0,10),(22209,0,11),(22214,0,12),(11100,1,1),(22234,1,2),(22202,1,3),(22197,1,4),(22211,1,5),(22184,1,6),(22239,1,7),(22236,1,8),(22181,1,9),(22185,1,10),(22235,1,11),(22222,1,12),(0xe537b,1,14),(0x8b77e,1,44),(0x480c1,1,52),(0x120cfd,1,54),(11121,2,2),(22177,2,3),(22179,2,4),(22210,2,5),(22200,2,6),(22235,2,7),(22203,2,8),(22199,2,9),(22181,2,10),(22206,2,11),(22242,2,12),(0x84d72,2,24),(0xe9f88,2,29),(0x21958b,2,34),(0x1943a,2,39),(0x15cf2c,2,49),(11116,3,3),(22148,3,4),(22202,3,5),(22232,3,6),(22178,3,7),(22193,3,8),(22227,3,9),(22258,3,10),(22195,3,11),(22211,3,12),(11163,4,4),(22156,4,5),(22205,4,6),(22192,4,7),(22159,4,8),(22253,4,9),(22147,4,10),(22190,4,11),(22167,4,12),(11098,5,5),(22212,5,6),(22210,5,7),(22203,5,8),(22196,5,9),(22233,5,10),(22202,5,11),(22205,5,12),(11110,6,6),(22198,6,7),(22204,6,8),(22207,6,9),(22231,6,10),(22207,6,11),(22185,6,12),(11118,7,7),(22190,7,8),(22186,7,9),(22200,7,10),(22171,7,11),(22211,7,12),(11104,8,8),(22209,8,9),(22228,8,10),(22191,8,11),(22205,8,12),(11110,9,9),(22190,9,10),(22203,9,11),(22189,9,12),(11127,10,10),(22216,10,11),(22217,10,12),(0x93181,10,56),(11110,11,11),(22196,11,12),(0x31ec48,11,53),(11115,12,12),(0x8f520,12,56),(0x134119,14,36),(0x1bd20,15,56),(0x27d30,16,56),(10671,18,56),(0x5246d,19,56),(37083,22,24),(0xab855,22,47),(53951,22,49),(8679,24,35),(42402,24,43),(0x61cde,24,47),(13311,24,48),(0x3950f,24,50),(0x8f6b9,24,51),(0xa0892,24,53),(0x23608,24,55),(0x10e696,26,34),(0x5415d,26,47),(19302,27,53),(0x73ef4,29,35),(0xd2c2f,29,50),(43567,29,51),(0x1ff1b,29,52),(0x71998,29,53),(12940,29,56),(0x3d8b2,33,56),(0x2b4b03,34,35),(0x4fa453,34,36),(0x30d8f,34,44),(0x3b5d7c,34,50),(0x277638,34,51),(0x247cc5,34,52),(0x18c0d2,34,56),(0x913ca,35,49),(0x28db9e,36,43),(0x1cb0b,36,47),(0x2bb95,36,52),(0x18ba7f,36,54),(0x17e097,36,55),(10342,39,50),(17503,39,55),(14211,40,53),(15981,42,53),(0x9041d,43,43),(0x1a4f95,43,52),(0xf2866,43,53),(0x141454,44,46),(0xd60aa,46,51),(0x62964,46,52),(821,46,54),(54333,46,55),(0x81296,46,56),(0x91ded,47,48),(0x16dd67,47,50),(0xc8d52,47,51),(0x19e3b2,47,53),(0x7febb,49,50),(0x24c64,49,53),(0x8de8a,49,55),(0xb10fc,51,51),(0x1515ea,51,54),(47142,51,55),(0x148554,52,53),(0x4852b,53,54),(0xc6ebd,54,56),(0x6f7bc,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x19fed,![1,-1,-3,-1,-1,1,1,4,0,-3,1,-3,-1]),(741,![16,20,14,-40,30,-16,-9,13,-7,-2,-26,-4,-4]),(0x23d51,![3,-1,-4,2,3,-1,0,0,-3,2,-1,2,0]),(896,![40,2,-14,-9,-9,-7,-17,-12,23,-8,15,-3,36])]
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
theorem conclusion : AffineWireTree.Solves t15529 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15529

namespace W113Vega13.C00.N15534
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15534
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15534.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2e594,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,0x1b0c1,0x110101002110,[.raw 2 0x35ddfd7 6 0x13902013402]⟩,⟨2,25648,0x110012001111,[.raw 2 0x35f7f55 10 0x13b0133012d06013802]⟩,⟨2,73684,0x2110010001111,[.raw 2 0x35f7f55 6 0x13b02013802]⟩,⟨2,67112,0x1020110101100,[.raw 2 0x1fd775f 10 0x13702013a0135013106]⟩,⟨2,48358,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13b02013302]⟩,⟨2,17522,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,8935,0x1001110120100,[.raw 2 0x1f577df 36 0x233c463a283805361e35282f1e2c012946245022021d1019541801af1b013b0135013106]⟩,⟨2,92728,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13b0138013306012d02]⟩,⟨2,0x1c5fb,0x1001101210001,[.raw 2 0x1f5ddfd 29 0xf3c143805350a340a24021a0217021604131e13013b0133012f022208]⟩,⟨2,65882,0x1100110121100,[.raw 2 0x17d775f 29 0x463b0a3a053805362d31052f1e2c01290a240a2202191e184b19013502]⟩,⟨2,0x2cbf3,0x121001010011,[.raw 2 0x377ddf5 10 0x13a0135013106013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15534.length) := [(5932,0,0),(12711,0,1),(12164,0,2),(11516,0,3),(12889,0,4),(12077,0,5),(12008,0,6),(11483,0,7),(11445,0,8),(12324,0,9),(11257,0,10),(12574,0,11),(12512,0,12),(5284,1,1),(11019,1,2),(12891,1,3),(11408,1,4),(11813,1,5),(11822,1,6),(13160,1,7),(12102,1,8),(11895,1,9),(13492,1,10),(11185,1,11),(10319,1,12),(84136,1,46),(0x7e8a0,1,47),(5725,2,2),(12828,2,3),(9929,2,4),(12421,2,5),(12412,2,6),(12825,2,7),(13093,2,8),(10951,2,9),(13044,2,10),(10521,2,11),(11802,2,12),(5648,3,3),(12579,3,4),(11985,3,5),(12024,3,6),(11223,3,7),(11987,3,8),(12223,3,9),(11004,3,10),(12703,3,11),(13022,3,12),(0x10aee4,3,46),(5194,4,4),(12957,4,5),(12864,4,6),(13082,4,7),(11798,4,8),(10911,4,9),(13068,4,10),(10333,4,11),(11501,4,12),(5714,5,5),(11450,5,6),(11932,5,7),(11802,5,8),(12636,5,9),(12048,5,10),(12611,5,11),(11412,5,12),(5758,6,6),(11939,6,7),(11861,6,8),(12648,6,9),(12074,6,10),(12647,6,11),(11419,6,12),(5536,7,7),(11554,7,8),(12502,7,9),(10807,7,10),(13044,7,11),(12987,7,12),(6393,8,8),(11971,8,9),(11650,8,10),(12299,8,11),(12579,8,12),(5590,9,9),(12449,9,10),(10974,9,11),(12143,9,12),(0x1ace3,9,29),(0x13cd02,9,36),(5236,10,10),(13169,10,11),(13478,10,12),(5186,11,11),(11457,11,12),(0x2060a,11,29),(0x1f8e11,11,53),(0xefdc8,11,57),(5139,12,12),(0xcb811,16,34),(0x3e765,16,57),(18803,17,49),(0x22f54,19,47),(13995,20,49),(67980,24,26),(0x107054,24,34),(0xbcb75,24,47),(0x5df7a,24,49),(0x2840e,24,51),(74706,24,53),(0x62608,24,57),(0xa2c24,24,60),(0x4ab21,26,29),(0x9c43c,26,34),(5077,26,39),(0x32374,26,46),(0x30b01,26,58),(81916,27,47),(0x1f5ad,28,49),(0x55311,29,35),(0x78be2,29,47),(0xc2d15,29,49),(0x3d731,29,52),(0xe2709,29,53),(37623,29,59),(0x13d79b,29,60),(0x3c097,31,34),(0x2761f,31,46),(0x91f9f,31,47),(0x1cd7d,31,60),(88248,32,49),(0x237f5,34,36),(41147,34,39),(4831,34,44),(0xc9afd,34,47),(0xf386e,34,49),(0x3adcf,34,55),(0x4c54c,34,57),(0x2061f1,34,59),(0x15f398,34,60),(0x7cc1c,36,47),(0x16e02c,36,51),(0x34458a,36,60),(9718,39,47),(13568,39,49),(53015,39,53),(16426,39,57),(30406,39,60),(0xae92a,43,51),(0x530eb,46,49),(0x64e32,46,52),(0x80731,46,59),(94820,47,57),(0xe5453,47,59),(0x350d4,49,51),(0x228f0,49,56),(0x1e49f,49,60),(0x15be52,52,52),(0x323bd,52,53),(0x9124c,53,58),(22964,57,57),(35759,58,59),(8100,59,59),(0xa9dc3,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(177,![21,-35,-34,26,-33,4,4,31,6,-13,40,-33,-37]),(320,![3,-26,20,7,40,-32,-32,7,-1,29,14,24,-40]),(810,![3,-13,-28,1,-29,15,15,23,10,-36,16,-40,9]),(16,![22,-29,3,-40,-7,5,5,7,10,4,-12,14,-5]),(316,![22,6,-39,-5,24,5,5,10,-40,7,7,0,-23]),(34309,![4,-1,0,3,-1,-1,-1,1,-1,-4,0,4,3])]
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
theorem conclusion : AffineWireTree.Solves t15534 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15534

namespace W113Vega13.C00.N15535
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15535
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15535.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,68199,0x2110010001111,[.raw 2 0x35f7f55 6 0x13b02013802]⟩,⟨2,87524,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13b02013302]⟩,⟨2,42666,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013b0138013306]⟩,⟨2,37422,0x110012001111,[.raw 2 0x35f7f55 10 0x13b0133012d06013802]⟩,⟨2,43789,0x110101002110,[.raw 2 0x35ddfd7 6 0x13902013402]⟩,⟨2,68368,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,0x374d9,0x120101010001,[.raw 2 0x37dddfd 32 0x13602283c053a0f390a3828354b2f282e02275a221618421606140a1101c31b]⟩,⟨2,75031,0x110101020001,[.raw 2 0x35ddffd 19 0x13602053c0535052f041a0218021102100f0f]⟩,⟨2,0x20b71,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13b0138013306012d02]⟩,⟨2,0x1955d,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,8926,0x1001020111001,[.raw 2 0x1f7f57d 28 0x1340208812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,18428,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013902]⟩,⟨2,85354,0x1020110101100,[.raw 2 0x1fd775f 10 0x13702013a0135013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15535.length) := [(20684,0,0),(42168,0,1),(41969,0,2),(41150,0,3),(40940,0,4),(42034,0,5),(41931,0,6),(41933,0,7),(41482,0,8),(42260,0,9),(41746,0,10),(41562,0,11),(41912,0,12),(20676,1,1),(41599,1,2),(42186,1,3),(42268,1,4),(41652,1,5),(41421,1,6),(41299,1,7),(41852,1,8),(41476,1,9),(41844,1,10),(42404,1,11),(41656,1,12),(20531,2,2),(42579,2,3),(41879,2,4),(41711,2,5),(42052,2,6),(41478,2,7),(42032,2,8),(40866,2,9),(41725,2,10),(41523,2,11),(42251,2,12),(0xec637,2,36),(0x72a54,2,58),(20209,3,3),(41388,3,4),(41557,3,5),(41632,3,6),(42561,3,7),(41352,3,8),(42664,3,9),(41636,3,10),(41214,3,11),(41082,3,12),(20117,4,4),(42638,4,5),(42212,4,6),(41595,4,7),(41551,4,8),(42458,4,9),(41610,4,10),(41606,4,11),(42552,4,12),(20440,5,5),(41672,5,6),(42357,5,7),(41804,5,8),(41205,5,9),(41686,5,10),(41056,5,11),(41086,5,12),(20588,6,6),(41458,6,7),(41672,6,8),(42093,6,9),(41841,6,10),(42561,6,11),(41231,6,12),(20342,7,7),(41861,7,8),(41833,7,9),(41865,7,10),(42921,7,11),(42247,7,12),(20790,8,8),(42133,8,9),(41726,8,10),(41768,8,11),(41538,8,12),(20169,9,9),(41690,9,10),(41002,9,11),(42010,9,12),(20893,10,10),(41586,10,11),(41696,10,12),(19912,11,11),(41654,11,12),(0x2133ca,11,53),(28749,11,57),(0x118a00,11,59),(20376,12,12),(0xccd58,12,24),(0x30764,12,49),(0x573ef,14,34),(0x675f2,17,49),(0x2750e,18,34),(0x34773,18,46),(0x797c0,18,47),(0x27260,18,56),(0x42070,18,60),(27326,22,39),(0x19618,22,43),(0x679fe,22,49),(18441,22,58),(0x8aa26,24,34),(21727,24,35),(11840,24,39),(6681,24,42),(0x3861f,24,44),(64928,24,47),(0x24f12,24,49),(0xa2530,24,57),(297,24,59),(0x3162d,26,49),(0x32060,26,58),(14460,26,60),(15774,27,46),(0x3378d,29,35),(0x59f5e,29,44),(0x20ad5,29,47),(27445,29,50),(37265,29,53),(0x2a5aa,29,54),(0xbf8aa,31,34),(0x442f5,31,46),(0xd8917,31,47),(0x49c75,31,54),(14319,34,43),(20036,34,46),(0x24a5be,34,49),(0xc2922,34,52),(0xd4fb6,34,55),(9153,34,57),(42912,34,59),(0x27c876,35,36),(0x11f584,35,58),(0x2c0a0,35,60),(17075,36,47),(0x87500,36,51),(0x450f0,36,53),(0xb70f5,36,57),(0x77c74,43,51),(26725,44,60),(0x29607,46,50),(54880,46,51),(0x4846d,46,52),(0x67c4e,47,51),(0x206aa,47,57),(0x21eed,49,51),(0x99dcf,49,56),(0xbf8ef,49,57),(0x13beef,50,54),(0x1e9e8d,50,58),(0x169137,50,60),(0x1155f8,51,54),(0x1bca28,52,52),(0x41fd5,52,53),(24158,52,59),(0x8293d,53,58),(0x28957,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(49534,![0,3,2,-2,3,-1,1,-2,-1,-2,-4,1,3]),(675,![13,-15,22,-15,39,-19,-32,4,-6,16,3,25,-40]),(807,![10,2,-11,1,25,-29,10,26,6,-32,-3,-40,-11]),(1634,![19,-21,-21,40,21,2,-6,-26,12,-25,3,23,12])]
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
theorem conclusion : AffineWireTree.Solves t15535 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15535

namespace W113Vega13.C00.N15537
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15537
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15537.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1f7f4,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,24496,0x110101002110,[.raw 2 0x35ddfd7 6 0x13902013402]⟩,⟨2,0x46ca9,0x120101010001,[.raw 2 0x37dddfd 14 0x13602023c01380131012f02220a]⟩,⟨2,68379,0x110012001111,[.raw 2 0x35f7f55 10 0x13c0131012d06013802]⟩,⟨2,96919,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13c0138013106012d02]⟩,⟨2,13787,0x1012010001111,[.raw 2 0x1df7f55 10 0x13c02013b013a013106]⟩,⟨2,18150,0x1110012001111,[.raw 2 0x15f7f55 12 0x13c0131012d020c08013b02]⟩,⟨2,19430,0x1101210001,[.raw 2 0x3f5ddfd 18 0x13b0134013206013c0131012f0222020c0a]⟩,⟨2,96850,0x1001020111001,[.raw 2 0x1f7f57d 28 0x1340208812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,27032,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,13791,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013902]⟩,⟨2,62297,0x1001101210001,[.raw 2 0x1f5ddfd 16 0x1380134013206013c0131012f022208]⟩,⟨2,70749,0x1110210001111,[.raw 2 0x15f7f55 12 0x13c013a0131022408013b02]⟩,⟨2,8970,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020131020204]⟩,⟨2,60177,0x1020110101100,[.raw 2 0x1fd775f 10 0x13702013a0135013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15537.length) := [(1468,0,0),(3743,0,1),(2464,0,2),(3098,0,3),(2779,0,4),(2990,0,5),(4116,0,6),(2840,0,7),(2268,0,8),(4765,0,9),(3318,0,10),(4282,0,11),(2528,0,12),(1767,1,1),(2858,1,2),(3085,1,3),(3910,1,4),(2754,1,5),(3278,1,6),(2716,1,7),(2421,1,8),(3608,1,9),(2812,1,10),(3607,1,11),(3063,1,12),(0x60c4b,1,18),(0x114dfd,1,54),(2250,2,2),(3133,2,3),(3212,2,4),(3467,2,5),(2122,2,6),(3364,2,7),(4365,2,8),(1413,2,9),(2722,2,10),(2258,2,11),(4216,2,12),(0x1aa92,2,58),(909,3,3),(3240,3,4),(2803,3,5),(3733,3,6),(2893,3,7),(3129,3,8),(3449,3,9),(3144,3,10),(3298,3,11),(1761,3,12),(1592,4,4),(2976,4,5),(3664,4,6),(2896,4,7),(2856,4,8),(3624,4,9),(2905,4,10),(3713,4,11),(3268,4,12),(1592,5,5),(2937,5,6),(3329,5,7),(3717,5,8),(2365,5,9),(3219,5,10),(2508,5,11),(2924,5,12),(1617,6,6),(2804,6,7),(2035,6,8),(4186,6,9),(3139,6,10),(3742,6,11),(3159,6,12),(1633,7,7),(3458,7,8),(2974,7,9),(3232,7,10),(3048,7,11),(3150,7,12),(2100,8,8),(2010,8,9),(3020,8,10),(2636,8,11),(3996,8,12),(1822,9,9),(3357,9,10),(2885,9,11),(2100,9,12),(1691,10,10),(3112,10,11),(2868,10,12),(1285,11,11),(2596,11,12),(70360,11,24),(0x76804,11,26),(0x469748,11,35),(0x92846,11,53),(1255,12,12),(0x20f7d9,12,52),(0x6262b,12,58),(65439,14,29),(636,14,34),(15687,16,57),(0x19122,18,24),(74039,18,34),(0x79d7f,18,46),(0x6f83a,18,47),(0x82aeb,24,34),(0x1a0c1,24,35),(24163,24,47),(0x6e791,24,49),(0x18c3c,24,50),(0x5ff6d,24,54),(55440,24,55),(0xb2b9c,24,57),(0x4c178,26,36),(51301,26,46),(0x663c3,26,58),(0x35c92,27,47),(0x4a393,29,35),(0x679ad,29,44),(0x1a3f0,29,47),(0x793dc,29,50),(0x8255f,29,54),(85650,31,34),(0x532e3,31,46),(0x859b1,31,47),(22401,33,36),(0x1cdab,34,39),(95964,34,43),(0x420f2,34,55),(0x1bb959,34,57),(0x78909,34,60),(0x2009b7,35,36),(0x15b1b3,35,49),(62669,35,52),(0x7891e,36,46),(0x261bb6,36,47),(0x1f0769,36,49),(0x80629,36,52),(0x11d278,36,60),(1097,39,39),(12373,39,47),(16767,39,59),(45773,39,60),(0x721f9,43,60),(0x7c925,44,58),(0x334ee,46,49),(0x51116,46,50),(0x90e8f,46,57),(0x6c783,47,57),(0xadbbf,47,59),(0x194c88,47,60),(0x5137e,49,53),(87467,49,56),(0x1f00e,49,57),(83158,49,59),(0x12d3cc,52,52),(0xefcd6,52,53),(0x9b6ba,52,54),(0x18803,52,56),(0x87e4b,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(610,![6,27,23,-8,40,-15,-2,-17,-6,-13,-28,7,16]),(49506,![2,-2,2,2,3,-3,-4,3,0,-2,2,3,-4]),(201,![23,11,-17,15,2,-12,13,10,7,-36,3,-40,-3]),(898,![33,15,-40,6,14,-16,25,-11,-37,36,3,17,-22]),(249,![10,-3,-10,40,2,11,-21,2,-10,5,-1,4,39])]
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
theorem conclusion : AffineWireTree.Solves t15537 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15537

namespace W113Vega13.C00.N15541
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15541
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15541.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x6853c39d82cba44c64,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,0x6c38b601619059b236,0x110102001110,[.raw 2 0x35dff57 17 0x139021e3f05382334052f012616193c0d]⟩,⟨2,0xa1ee639e64bc4054b3,0x110101002110,[.raw 2 0x35ddfd7 6 0x13902013402]⟩,⟨2,0x320832216b7fd51c17,0x210101001110,[.raw 2 0x3dddf57 10 0x13902013c013a013406]⟩,⟨2,0x384d96da59e6ad2a5e,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04012d02]⟩,⟨2,0xe65f00ff20c3dc26,0x110121000110,[.raw 2 0x35ddfd7 28 0x8812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413013402]⟩,⟨2,0x415eb88f2fa7c0c02,0x110101020000,[.raw 2 0x35ddfff 20 0x13e02012a012901280127012614215a1a01af0f]⟩,⟨2,0x443d79d45e476bf6c6,0x1110210001111,[.raw 2 0x15f7f55 10 0x13a0224020306013b02]⟩,⟨2,0x55340a14f064f9a700,0x1020110101100,[.raw 2 0x1fd775f 10 0x13702013d0135012f06]⟩,⟨2,0x1f1265c4e1474d17a,0x110101020100,[.raw 2 0x35ddfdf 29 0xa3f143e053a05390535052f052e0a2c041a0418021619170134020104]⟩,⟨2,0x6e6aee7adffd9c7928,0x1101210001,[.raw 2 0x3f5ddfd 16 0x13b0134013206012f0222020c020308]⟩,⟨2,0x5deae1b93793ab0396,0x1001101210001,[.raw 2 0x1f5ddfd 27 0xf3f143805350a340a24021a0217021604131e13012f0222020306]⟩,⟨2,0x22bf2b47a52e155344,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,0xad5af7cf53a975232,0x1001020111001,[.raw 2 0x1f7f57d 28 0x1340208812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0x20a7d7dc32271ff2c0,0x1021101010001,[.raw 2 0x1f5ddfd 33 0x43f013e033d0138013701360635012e042b02240218060c0819012f0222020306]⟩,⟨2,0x2d4e8bb807326981c0,0x1001120110001,[.raw 2 0x1f5f5fd 14 0x13b013a0134022408012f020304]⟩,⟨2,0x1cf3b814af7617ed0,0x1100110121100,[.raw 2 0x17d775f 25 0x53f0a3d053c05340f2f052e0a24041a041802100f15013502]⟩,⟨2,0x1cd536b6bfd8daa74c,0x11001020011,[.raw 2 0x3d7dff5 25 0x13502053f0a3d053c05340f2f052e0a24041a041802100f15]⟩,⟨2,0x930bda962128458786,0x121001010011,[.raw 2 0x377ddf5 10 0x13d0135012f06013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15541.length) := [(0x14d0cf3d19cf436516c,1,17),(0x1727bb4309b62af6028,1,26),(0xf2cc87ec04200aa818,12,46),(0x40e4f847898e53feb2,13,60),(0x5ca8cc874fff622016,14,60),(0x7e852f73fd7a3f6a4,16,22),(0x36c4c2afe87cfca9720,16,34),(0xde721a20d2ca4051ae,16,47),(0x8f8045e37b36900c41,16,57),(0x193e349eb83fb5a9786,16,62),(0x329dadde775f40094,17,24),(0xe8f9681a61e1b17280,17,29),(0x7e6be0cb0d749c8548,17,58),(0x733571bb9501a40de6,17,61),(0xc9c772740860c8a74,18,43),(0x8a1b29d0fbbfb2a6fa,18,61),(0x805677fd92a59018dc,18,62),(0x525084c2a5a2ae7464,20,34),(0x6746e475bb774e399c,20,49),(0x25d371018303d604e2,21,60),(0x6d16419729b5c77442,23,60),(0x14ed4772f4bfb7e420,24,24),(0x346809f7942588803c,24,32),(0x5313c7e48cea949474,24,34),(0x1a9ad4a851cd49a333c,24,35),(0xe1a81adef21b683288,24,49),(0x36237bbc13a8686b70,24,51),(0xa1f43e7cb2ed0d3dc8,24,53),(0x131a60cbfc0b3bdcba8,24,62),(0x194ea4a50be47d6dc44,24,63),(0x1364bbbe423d989cf5e,25,60),(0x970c9edaeb19f39c7c,26,29),(0xc8081e3fd04c94bba5,26,57),(0x4276f0f6675c3d6f530,26,58),(0x6bbef8237de0fb675c,26,61),(0x9b1a809e0866a35ca8,26,62),(0x1029e9203d222153db8,29,35),(0x63497e1787b2653f67e,29,47),(0xf220cf597db308f80f,29,49),(0x2e9193c649fd4b2ad0d,29,52),(0x4b993777837ba1084d8,29,53),(0xb1a7cb551a152fc66f,29,60),(0x2ae89e0e00bcdbe17a,29,61),(0x4ac529adef39e7d8174,29,63),(0x3372be3b3bf756b8fa,30,57),(0x3ca7397b69e28edb92,31,47),(0x82373bc7eb1deaf68,31,49),(0xddd7dfd93a5a898e20,31,52),(0x1b5d3956621fc72e3e6,31,62),(0xfe44bf60371793ec00,31,63),(0xce866679d4b34a4436,33,62),(0x3650a95e5a4cf87804,34,39),(0x1e939c134a8065968c,36,39),(0x477105ad7108883eae,36,46),(0xab8ca2a7ecd6bc4e6a8,36,63),(0x27ff9e30c790784cc4,39,47),(0xb24203ad3de17db71,39,53),(0x2cea45e2269ab400b4,39,57),(0x18dc95bef19df47765,39,63),(0x3ccd7fcc307d7b682c,40,52),(0x1d396392f7b32ebb5,41,60),(0x15c2fb38a666bc69a2,42,62),(0x4c081fbe5cffcbe6dd9,43,43),(0x2031e1275b7f14cc571,43,60),(0x3771271295c030712b,43,63),(0xcdaa0f5fe202c0aece,46,61),(0x2ecf680d4572080f7c,47,57),(0x8a42648230a1eff661,51,51),(0x24dfb42d6e655234b05,53,61),(0x79664a6c17fff83baa,54,61),(0x1013b0ffe632fbca4d4,58,58),(0x1b4cd473d7f5af89c56,59,59),(0x3199b347418685d6697,61,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t15541 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15541

namespace W113Vega13.C00.N15542
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15542
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15542.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0xc06d5ad7d2c90f1987049a,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,0x6d80c588b0eb5e12bb1b30,0x110101002110,[.raw 2 0x35ddfd7 6 0x13902013402]⟩,⟨2,0x151f0288195acf3e1c5e90,0x110201001110,[.raw 2 0x35fdf57 12 0x13902013b013a0134022408]⟩,⟨2,0xa73b440277dc2d38b293b8,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04012d02]⟩,⟨2,0xba305ebd768223d8a599e2,0x110101020001,[.raw 2 0x35ddffd 19 0x13602053f0535052f041a0218021102100f0f]⟩,⟨2,0x2e103423e2610225c70208,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1a82011cf27999dc872d36,0x1101210000,[.raw 2 0x3f5ddff 14 0x13b0201340130012f0222020c0a]⟩,⟨2,0x68a2954596fe0b81c65f4a,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x1380201340130012f06]⟩,⟨2,0x1779cabe235672d1152ea62,0x120101010001,[.raw 2 0x37dddfd 17 0x13602053f053e052f0616021402110f0d]⟩,⟨2,0x1cc786c311798b543876ea,0x1101210001,[.raw 2 0x3f5ddfd 16 0x13b0134013206012f0222020c020308]⟩,⟨2,0x198382a0dc93bf4b9d0950,0x100102111000,[.raw 2 0x37df57f 8 0x13102012b020204]⟩,⟨2,0x2402e917fbb16fda1a2e20,0x110101021000,[.raw 2 0x35ddf7f 25 0x13e0203040f3e0f3a0f32052c14220e1a0819061802152813]⟩,⟨2,0x5d11d6d670358a68c333e,0x120101011000,[.raw 2 0x37ddd7f 21 0x13e0203040a3a05350a241422021802160615190f]⟩,⟨2,0x1014294cda12b2d22177ff6,0x1001020111001,[.raw 2 0x1f7f57d 28 0x1340208812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0xc5a0492d11aad0268bb66,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,0x39d11188729c65160aecfc,0x120101010000,[.raw 2 0x37dddff 22 0x13e02012a01290128012701261421141a461601af11]⟩,⟨2,0x7298dc4f7f29e9a3134b66,0x210101001110,[.raw 2 0x3dddf57 10 0x13902013c013a013406]⟩,⟨2,0x6f3034df8d4e5e9f84fad4,0x1001120111001,[.raw 2 0x1f5f57d 21 0x53d14341424021d021b0218021702141911012f02]⟩,⟨2,0x2ed15e36dc0be81b256964,0x1001010121110,[.raw 2 0x1f77757 19 0x53f0535052f041a0218021102100f0f013602]⟩,⟨2,0x705a176c11d236df3a780,0x1001012110001,[.raw 2 0x1f775fd 10 0x1380134012d06013902]⟩,⟨2,0x1307e1ac68beee768aca7a,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020133020c04]⟩,⟨2,0x53b0336c62f35f3c2fcbba,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013102]⟩,⟨2,0x8d78a7be69532419bdc34,0x1011010201110,[.raw 2 0x1d77f57 21 0x53f053e052f0616021402110f0d013c0134013206]⟩,⟨2,0x13fa41eebf7b09d552aa,0x1001010121010,[.raw 2 0x1f77777 8 0x13f020136020204]⟩,⟨2,0x3909a1373cb3cc94c4dc6,0x1020110101100,[.raw 2 0x1fd775f 10 0x13702013d0135012f06]⟩,⟨2,0x2aec738ab3c5da75fe6daa,0x110010201110,[.raw 2 0x35f7f57 14 0x12f022202030601380134013206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15542.length) := [(0x6d0850e2f140fa00f61078,13,18),(0x590857f3b6c21f5128e9ac,14,19),(0x38420bf3aea85afe4a6e18,14,29),(0x2f0bc47b2026ced7d138598,14,58),(0xbd2dfe5cf40d716dd70b28,14,61),(0x1735fda0954b9a64dd3d286,15,61),(0x6cc1a668f46031b0160bb0,16,24),(0x2db75fd28c0aac86726f222,16,57),(0x9e7a212540f9ae0a5a20c4,17,19),(0x2bd5558ec8087cd04a2bc8,17,60),(0x32ae81cf9de4c6523f6510,18,25),(0x1b2599180286c3f40d25c3e,18,62),(0x30cea04146044277f727e8e,18,63),(0x1215cd5942f72e0414f400,19,26),(0xbface64ef0f092b37297d6,19,46),(0x3a967e6f2926855b2d2a00,19,47),(0xc4e2038bd6702c48a9dd18,19,53),(0xdcbc0439b73c80c33df7ac,20,60),(0x2af718a585b7fb6b30ff38,22,39),(0x9e2794134f2bca992a749c,22,58),(0x25a1136418680fefdf67f82,23,62),(0x54e556b0be0ba97bdce6d4,24,31),(0x2d479c32226182dc772f6,24,42),(0x16c0a8a97bad36ab9e93a3a,24,44),(0x20e39a412910de1b085c1a,24,50),(0x550d8ee1c91266bd243ec,25,25),(0x1336afd81078a2aae101214,25,63),(0x9a3090da22bf94c2a1cda8,26,26),(0x25f402db778bfd3f63ae70e,26,58),(0x3bc654c6713bddb39b41ca2,26,60),(0x239b954460484302be7b1fc,26,61),(0x182ff85d551e52acdc90b22,27,47),(0x2fc991f6738d8a378b78c6,27,58),(0x52cca575535cc1ff852edc,28,58),(0x311c3008154ad733db08c20,28,62),(0xea9be274cee4955facdd58,29,35),(0x15716918ab8bf5f8ab4cde0,29,44),(0x26ffdfe27cc1c140c74ab82,29,45),(0x176c151cd11d939ccc7065c,29,60),(0x21a35663419de58b522e88a,31,47),(0x267531d1e91c47718b1782,31,62),(0x1efc6baf8c21b0f2546959c,32,36),(0x31065a33f4d6fbc66c16fca,32,61),(0x32bd385f1ab77ccfbb4414,33,36),(0x184a7440329bad16c5df2a,33,60),(0x20b9a92e4ab9cee9582eb46,33,62),(0x109e7771af2e99d0851418,34,38),(0x28502cdad41a99e30ff122,34,39),(0x1c2a2b641c7ef8bf559ed8,34,40),(0x6a88812802d3439df798d0,36,38),(0x8084f74388143ccfe6878,38,61),(0x1cf0008da604b4a7456bb,39,39),(0x2456db745bd956230e8d59,39,47),(0x29d0ab133f2b7eb4a2df3b,39,55),(0x1c3ec827b331b0490e465f,39,59),(0x61f886d2232e8b18e615bf,39,60),(0x1d7718175b002c58b46b14,40,43),(0x346c77091ac1ba27a236ed,40,52),(0x22061c2f711e646d445ee2,42,58),(0x4a50545a6e91b5d947f107,42,59),(0x21d308e3dd20e3dc77e193,42,62),(0x5f35ad4160bcec385cd3a,42,63),(0xdd6a53db4ac0b3eb9a5b60,43,43),(0x867dcaa1413cd87af938,44,63),(0xa6e9a26e7075c6e3274129,53,60),(0x2c8f85f3276c77d439cc2b,59,59)]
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
theorem conclusion : AffineWireTree.Solves t15542 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15542

namespace W113Vega13.C00.N15544
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15544
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15544.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,8065,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,0x1ca71,0x110101002110,[.raw 2 0x35ddfd7 6 0x13902013402]⟩,⟨2,0x491b6,0x110101010002,[.raw 2 0x35dddff 6 0x13602013e02]⟩,⟨2,0x1dac9,0x1101210001,[.raw 2 0x3f5ddfd 16 0x13b0134013206013e012f012e022208]⟩,⟨2,85386,0x1001102111000,[.raw 2 0x1f5f57f 13 0x13e01380133012e0209012d02]⟩,⟨2,90906,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,4797,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013302]⟩,⟨2,0x2d9b0,0x1110012001111,[.raw 2 0x15f7f55 10 0x13e012e012d06013b02]⟩,⟨2,50601,0x1001101210001,[.raw 2 0x1f5ddfd 14 0x1380134013206012f0222020306]⟩,⟨2,35093,0x101201010011,[.raw 2 0x377ddf5 6 0x13f02013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15544.length) := [(18084,0,0),(35929,0,1),(35998,0,2),(36327,0,3),(36027,0,4),(36253,0,5),(36242,0,6),(36189,0,7),(36010,0,8),(36453,0,9),(36328,0,10),(36078,0,11),(35674,0,12),(0x78b91,0,63),(18407,1,1),(36416,1,2),(36067,1,3),(36535,1,4),(35860,1,5),(36348,1,6),(35855,1,7),(35962,1,8),(35877,1,9),(35457,1,10),(36273,1,11),(37002,1,12),(18180,2,2),(36297,2,3),(36304,2,4),(36342,2,5),(35978,2,6),(35965,2,7),(35800,2,8),(36177,2,9),(35851,2,10),(36449,2,11),(36303,2,12),(0x18c8c9,2,63),(18063,3,3),(36499,3,4),(35755,3,5),(36013,3,6),(36324,3,7),(36249,3,8),(35980,3,9),(36000,3,10),(36326,3,11),(0x1ecc8c,3,12),(18270,4,4),(36131,4,5),(36316,4,6),(35839,4,7),(35536,4,8),(36457,4,9),(35642,4,10),(36512,4,11),(36023,4,12),(17929,5,5),(35689,5,6),(36525,5,7),(36846,5,8),(35476,5,9),(36325,5,10),(36173,5,11),(36617,5,12),(18323,6,6),(36071,6,7),(36210,6,8),(36146,6,9),(35917,6,10),(35827,6,11),(36372,6,12),(18084,7,7),(35995,7,8),(36492,7,9),(36520,7,10),(36092,7,11),(35510,7,12),(17958,8,8),(36591,8,9),(36615,8,10),(35871,8,11),(35599,8,12),(17947,9,9),(36158,9,10),(36108,9,11),(36158,9,12),(18461,10,10),(35820,10,11),(35625,10,12),(18286,11,11),(36245,11,12),(0xab80e,11,24),(18417,12,12),(0x5ecb3,12,24),(7186,12,39),(0x132890,12,57),(15482,14,63),(95979,16,24),(42225,16,34),(0x21e8d,17,52),(406,18,46),(0x1b18d,22,58),(35995,24,34),(0x70959,24,35),(0x6cf27,24,36),(16388,24,43),(0x33183,24,46),(0x3bb45,24,47),(35489,24,50),(0x82845,24,57),(0x32d5b,24,60),(0x4375c,26,52),(0x242fd,26,58),(0x41cc6,27,47),(24226,29,31),(0xce786,29,60),(0x29725,29,62),(0x1f1c6,31,36),(0xb44fa,31,46),(90272,31,47),(96513,31,54),(56377,34,39),(0x2e4f80,34,57),(0x68d50,34,58),(0x280c54,34,60),(0x12512b,34,62),(18516,35,39),(0x12bc16,35,63),(0x25681b,36,47),(14612,39,46),(25983,39,47),(56465,39,53),(0x226b9,43,47),(71462,43,50),(0xe4899,43,54),(0xc05f0,43,60),(0x6b5b7,45,63),(0xc1b58,46,57),(0x6f63d,46,58),(0x8674d,46,60),(0x119939,46,61),(0x1140a9,46,62),(0x23b1a4,47,57),(0xcfcac,47,58),(0x53423,47,61),(0x1d8dbe,47,62),(0x13d81d,50,63),(11637,52,57),(0x502f9,52,58),(8282,52,60),(0x1956bc,52,62),(71878,53,57),(0x104ecc,53,58),(0x8cc55,53,63),(9820,54,57),(0x38c70,54,59),(0x19369,54,60),(0x50455,54,63),(40819,55,60),(0x5b171,57,58),(0x7d63c,58,58),(0x14c09b,58,62),(74634,59,60),(0xc8e49,59,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1199,![12,-38,-16,-4,-23,7,-9,20,22,5,40,-15,-36]),(19415,![2,-1,1,-2,2,-4,-1,2,4,-3,0,0,2]),(617,![15,-12,9,-18,19,-40,-10,22,36,-32,-3,0,24]),(1857,![6,10,-22,-10,-6,-18,40,-7,4,8,-1,-32,4]),(8610,![2,-1,0,2,4,-3,1,1,-2,2,-1,1,-4]),(250,![22,-9,0,19,37,-32,9,9,-17,22,-12,14,-40])]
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
theorem conclusion : AffineWireTree.Solves t15544 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15544

namespace W113Vega13.C00.N15545
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15545
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15545.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0xf5ffd1c2dfe46dc6c69a,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,0x17a0107824b7526b8c3d6,0x110101002110,[.raw 2 0x35ddfd7 6 0x13902013402]⟩,⟨2,0xb1277722aeba6f93b862,0x110102001110,[.raw 2 0x35dff57 21 0x13902053f053b05360a34052c04190217040e1411]⟩,⟨2,0x37f6f0b8fbe36307db524,0x120101010001,[.raw 2 0x37dddfd 25 0x136020f3f053a0f3501270a22021d061a021802100a031e15]⟩,⟨2,0x31c4457d2187d53572ba,0x110101010002,[.raw 2 0x35dddff 6 0x13602013e02]⟩,⟨2,0x56e99d95b4d360499b3a,0x1001102111000,[.raw 2 0x1f5f57f 13 0x13e01380133012e0209012d02]⟩,⟨2,0x2d4d52ab87b06dcda54,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13b02013e012e012d06]⟩,⟨2,0x10f2aba9d9e8d26e26f00,0x1101210000,[.raw 2 0x3f5ddff 12 0x13b02013f013d012d020108]⟩,⟨2,0x859777a5a816cc821538,0x1102111000,[.raw 2 0x3f5f57f 8 0x13302012d020c04]⟩,⟨2,0x1455889e084a94ca6876,0x1110210001111,[.raw 2 0x15f7f55 10 0x13a0224020306013b02]⟩,⟨2,0x214651cda2181bb55b34c,0x1000110121100,[.raw 2 0x1fd775f 23 0x53f053c052e052d1424041a0618140f013d0135012f06]⟩,⟨2,0x178e834539cf2fa1a3286,0x1001020111001,[.raw 2 0x1f7f57d 28 0x1340208812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0x99c644ae354cfe27f1c4,0x1001010101112,[.raw 2 0x1f77757 6 0x13e02013602]⟩,⟨2,0x975565c1b73e04f97196,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,0xeebb99c009d1a8d4aac8,0x101101210001,[.raw 2 0x375ddfd 12 0x13d013b012d06013f020104]⟩,⟨2,0x1e800fb2428c77653918,0x1001210110001,[.raw 2 0x1f775fd 12 0x13b013a0134022408013902]⟩,⟨2,0x30615488eb30386943b2,0x1021010110001,[.raw 2 0x1f775fd 36 0x2ca3f5a3b01fa3a01fa3601f03502c034232c0b2901fa22041940180e1504ba19013902]⟩,⟨2,0x4e8dedd94b26f2f7fc80,0x110012000111,[.raw 2 0x35f7fd5 13 0x12d02013e01380133012e0209]⟩,⟨2,0xb21197f0dbe7f79f280,0x110012001111,[.raw 2 0x35f7f55 10 0x1340130012f06013802]⟩,⟨2,0x5587144b00891af9db50,0x1010010201111,[.raw 2 0x1df7f55 29 0x23f013e013501340130012d02240222020c02010315013d013b012f06]⟩,⟨2,0x11fb3f346d5ea289e816c,0x1020110101100,[.raw 2 0x1fd775f 10 0x13702013d0135012f06]⟩,⟨2,0xecdec03d8d7f26d53be,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x6cada04c84768a03b98c,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x423f761f1d11c670f15e,0x121101010001,[.raw 2 0x375ddfd 12 0x13a0136013306013f020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15545.length) := [(0x3b16d6e5558076e420fb4,1,17),(0x7057d209595dd688c250,13,14),(0x2492e1da5e179ffb1292c,13,18),(0x1cdeb6ddd2501f87b862e,13,46),(0x24b78c5b9ccd7ab73854,14,29),(0x372ec2b5673a3879886e,14,46),(0x34c1694daa0666ea9c83e,16,57),(0x955b4ef4326266fa1ed0,16,58),(0x41c2960170b2150eed2b0,16,62),(0x38e48942336f4f8e3ec60,16,63),(0x4f38dadb08c33e6442e8,17,19),(0x7e95b0f0f276160eec14c,17,36),(0x8ce170fcb0d564f433a2,17,61),(0x290543238f3c9fad62cc,18,24),(0x16c1686a58ac62071da8,18,29),(0x1122ec53bd16427f6f5a,18,46),(0x10694170859d36343691c,18,47),(0x24c022bd98366253ff66,19,46),(0x2ca9d753b46924d99d068,19,47),(0x6a39d39c52aa0eeecb44,19,58),(0x1c76d9868c824197459fe,20,60),(0x46e8e3f6fc1fcbdd51778,20,63),(0x3263d48b771f1a3add514,23,60),(0xd15aba30f8f5bbace9d0,24,31),(0x6e127b90f6c121edd722c,24,44),(0x37418b827529a460eebe0,24,45),(0x3cb95f3fe9be0213d2cba,24,48),(0x1ef1a9402f4ca0dcd817e,24,50),(0x527e733b4c9dbb194c52,24,62),(0x672ca60e1e84aeaf3cb9c,24,63),(0x5395289666e799a88524,25,46),(0x106f04221bf07cd3cb65e,25,63),(0x994f05624c0f1d4a1790,26,26),(0x381428822aa087e0c9ca0,26,58),(0x6ced6e986b4de53698e0,26,60),(0x4eb55057223adecfe0ec8,26,61),(0x5d9afa46b5fe43a2d4c8,29,32),(0x113f55283af714bef6996,29,48),(0x3e8da657bbfe1b4d1b98a,29,50),(0x165e6fae0be3beca455c8,29,53),(0x14441bb99fb171b7dfd98,29,54),(0x1f563a7371aafeaff40f4,31,46),(0x7b0bdc8ef63a793c3e3f4,31,47),(0xac5f251c936555e789fc,31,54),(0xa3861c029c97da3a79c2,31,58),(0x5112f264be273715db58c,31,63),(0x388e19621fd9b1e1fab30,32,36),(0x5c3409a25309c1eb874d8,32,61),(0x2fa2f45fcfb02856aff8,33,47),(0x6a9ffae79f173900cbfa2,33,57),(0x2c1de7a7a6dea1014ed8,33,58),(0x6a00ff8c31912a6efa184,33,60),(0xc926c32b482b1949bc2,34,39),(0xc7adf45350e0e2db7c3,38,60),(0x756deea9c6711e9fb5bc,38,61),(0x2c6e282413fc783e6a9,39,39),(0x4e13b291ccef19100deb,39,57),(0x126a1ea3bfb7667ea46e7,39,59),(0x4fef1fe7731ecbbfc8ba,39,62),(0x79d445b23000ed9b2aee,39,63),(0x75f7e1017f17c0971c52,40,52),(0x83dc24f72b2cea24155,40,60),(0x55bb7c7d975ad8fdd7aa,41,60),(0x794e99c8b44fae15121c,42,47),(0x41687230b1990269a346,42,57),(0x8afba0a69fcb16b5845b,42,58),(0x5e418eba7dff7324e8f3c,43,53),(0x5e418eba7dff7324e8f3c,59,59)]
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
theorem conclusion : AffineWireTree.Solves t15545 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15545

namespace W113Vega13.C00.N15546
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15546
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15546.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,68922,0x110101002110,[.raw 2 0x35ddfd7 6 0x13902013402]⟩,⟨2,85750,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,0x43347,0x120101010001,[.raw 2 0x37dddfd 29 0x136020f3d0a3a0f35052e01270a232822021a06180416140c28032819]⟩,⟨2,59751,0x1001102111000,[.raw 2 0x1f5f57f 8 0x138020304012d02]⟩,⟨2,81148,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020138020304]⟩,⟨2,42345,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013802]⟩,⟨2,1017,0x1110012001111,[.raw 2 0x15f7f55 10 0x12d020c020306013b02]⟩,⟨2,48265,0x1101210001,[.raw 2 0x3f5ddfd 16 0x13b0134013206012f0222020c020308]⟩,⟨2,51603,0x121101010001,[.raw 2 0x375ddfd 16 0x13a0136013306013d0222020c020308]⟩,⟨2,3509,0x1001020111001,[.raw 2 0x1f7f57d 27 0x134020a3d053c0f2f052e0a24021f021d061b0418021304102317]⟩,⟨2,83056,0x1001010121001,[.raw 2 0x1f7777d 27 0x13402053d0f3c0a3a05390a350532052e0221021a041802100f17]⟩,⟨2,80424,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,54870,0x1110210001111,[.raw 2 0x15f7f55 10 0x13a0224020306013b02]⟩,⟨2,30241,0x1001101210001,[.raw 2 0x1f5ddfd 14 0x1380134013206012f0222020306]⟩,⟨2,33828,0x1020110101100,[.raw 2 0x1fd775f 10 0x13702013a0135013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15546.length) := [(9765,0,0),(20139,0,1),(20045,0,2),(19983,0,3),(19577,0,4),(19996,0,5),(20275,0,6),(19969,0,7),(19988,0,8),(20303,0,9),(19940,0,10),(20022,0,11),(20033,0,12),(0x8ead9,0,46),(0x1f894c,0,49),(0x42cc15,0,58),(0x25d3da,0,60),(9885,1,1),(20135,1,2),(19958,1,3),(20266,1,4),(19837,1,5),(19540,1,6),(20197,1,7),(20069,1,8),(19652,1,9),(19930,1,10),(19955,1,11),(19656,1,12),(0xe0a19,1,18),(0xc8f41,1,54),(9915,2,2),(19907,2,3),(20091,2,4),(19898,2,5),(20110,2,6),(19655,2,7),(19809,2,8),(19989,2,9),(19781,2,10),(19901,2,11),(20179,2,12),(10142,3,3),(19895,3,4),(20213,3,5),(19462,3,6),(19928,3,7),(19998,3,8),(19166,3,9),(20173,3,10),(20073,3,11),(20354,3,12),(0x4450b3,3,36),(9853,4,4),(19855,4,5),(20423,4,6),(19871,4,7),(19971,4,8),(20426,4,9),(19777,4,10),(20003,4,11),(20071,4,12),(10093,5,5),(19458,5,6),(20021,5,7),(20025,5,8),(19232,5,9),(20244,5,10),(20064,5,11),(20142,5,12),(10054,6,6),(20242,6,7),(20030,6,8),(20708,6,9),(19659,6,10),(19717,6,11),(18885,6,12),(9752,7,7),(19735,7,8),(19981,7,9),(19913,7,10),(19915,7,11),(20440,7,12),(9905,8,8),(19823,8,9),(19910,8,10),(19926,8,11),(20241,8,12),(10730,9,9),(19409,9,10),(19553,9,11),(18783,9,12),(10098,10,10),(20032,10,11),(20321,10,12),(9996,11,11),(20131,11,12),(9928,12,12),(0x214bb,14,29),(0x1a789,16,58),(17692,17,24),(56954,17,29),(31063,17,58),(28970,18,24),(0x1e120,18,29),(0xa6d67,18,46),(0x589a0,18,60),(0x83650,18,61),(0xbd7b2,24,34),(80488,24,46),(0x87e31,24,54),(0x7f999,24,57),(68306,24,58),(0x7afb5,24,60),(58184,26,29),(0x387b4,26,36),(16772,26,46),(0x22493,26,57),(0x66e70,26,58),(0x4b489,26,60),(41993,29,33),(0x7db1d,29,35),(0x2f09a,29,50),(48362,29,53),(0xa99e4,29,54),(0x30b34,29,60),(0x6da25,29,61),(0x3280d,31,34),(0x4c81e,31,46),(0x52f5f,31,58),(0xd2131,31,61),(7752,33,36),(0xb0f97,33,57),(0x9377d,33,58),(0x9c1ed,33,60),(0x98bdd,34,36),(60793,34,39),(0xa0cb9,34,43),(89421,34,46),(0x13ff58,34,49),(0x1a2b5a,34,57),(0xb6ddb,34,58),(0x136dac,34,60),(11151,35,39),(0x4dca5,35,43),(0xa7670,36,46),(0x2873c5,36,61),(2433,39,39),(25277,43,61),(0x68c71,44,58),(0x76815,45,52),(5952,46,48),(0x39a35,46,50),(0x61e38,48,49),(0x29f261,48,52),(0x45708,49,49),(58317,49,52),(0x544a9,49,54),(80583,50,58),(0x2c1a9a,52,52),(0x3818c,52,54),(0x51ac0,54,60),(0x1f0fb,55,58),(0x4248d,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(485,![11,26,22,3,40,-19,-8,-12,1,-16,-28,3,10]),(281,![6,-23,18,-1,12,-8,-29,32,16,-11,6,1,-40]),(1134,![6,-3,1,-19,10,-17,23,-2,-3,40,-15,-9,-24])]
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
theorem conclusion : AffineWireTree.Solves t15546 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15546

namespace W113Vega13.C00.N15549
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15549
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15549.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xa7496e4,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,0x81592fd,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013802]⟩,⟨2,0x1b168df,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013302]⟩,⟨2,0xb4a5d93,0x20101010001,[.raw 2 0x3fdddfd 14 0x13b02012f0222020c020902030a]⟩,⟨2,0x1151325,0x100102111100,[.raw 2 0x37df55f 8 0x131020204012b02]⟩,⟨2,0x1e9b8f8,0x110101002110,[.raw 2 0x35ddfd7 6 0x13902013402]⟩,⟨2,0x7850a8c,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04012d02]⟩,⟨2,0x2fff776,0x21101010001,[.raw 2 0x3f5ddfd 14 0x13b020904012f0222020c020308]⟩,⟨2,0xa1f1bd,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,0x5dfcaaf,0x1001101210001,[.raw 2 0x1f5ddfd 14 0x1380134013206012f0222020306]⟩,⟨2,0xd57859,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020131020204]⟩,⟨2,0x567720c,0x1020110101100,[.raw 2 0x1fd775f 8 0x137020135020b04]⟩,⟨2,0x1d264bb,0x121001010011,[.raw 2 0x377ddf5 8 0x135020b04013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15549.length) := [(0x9b1c3,0,0),(0x13690c,0,1),(0x136ce8,0,2),(0x136578,0,3),(0x136660,0,4),(0x136ac9,0,5),(0x13613b,0,6),(0x13650e,0,7),(0x1368bc,0,8),(0x136411,0,9),(0x1363ad,0,10),(0x136a21,0,11),(0x136414,0,12),(0x1a99e807,0,29),(0x4473e560,0,46),(0x46b8a39e,0,47),(0x9b189,1,1),(0x1367c9,1,2),(0x136745,1,3),(0x1369ac,1,4),(0x1361de,1,5),(0x1366e3,1,6),(0x1368e1,1,7),(0x13672e,1,8),(0x13635b,1,9),(0x1365c5,1,10),(0x136453,1,11),(0x1368d3,1,12),(0x7e46751,1,59),(0x9b085,2,2),(0x136510,2,3),(0x136cbc,2,4),(0x13619f,2,5),(0x1369f3,2,6),(0x136728,2,7),(0x136218,2,8),(0x136ac2,2,9),(0x13647c,2,10),(0x1365d3,2,11),(0x136198,2,12),(0x7c139ea,2,29),(0x9b051,3,3),(0x13665a,3,4),(0x136787,3,5),(0x1368c5,3,6),(0x1365aa,3,7),(0x1364ca,3,8),(0x1368d8,3,9),(0x136674,3,10),(0x1363eb,3,11),(0x1365f2,3,12),(0x366a161f,3,60),(0x9b4c9,4,4),(0x13684b,4,5),(0x1360e2,4,6),(0x136600,4,7),(0x13681a,4,8),(0x13642a,4,9),(0x136229,4,10),(0x136b59,4,11),(0x1361ee,4,12),(0x9af95,5,5),(0x136bca,5,6),(0x13699f,5,7),(0x1364c3,5,8),(0x13666f,5,9),(0x1368ff,5,10),(0x136136,5,11),(0x136ac3,5,12),(0x9b189,6,6),(0x136521,6,7),(0x1369a7,6,8),(0x136444,6,9),(0x13680c,6,10),(0x1368f7,6,11),(0x1368e1,6,12),(0x9b252,7,7),(0x13666a,7,8),(0x13677c,7,9),(0x136578,7,10),(0x136887,7,11),(0x13642c,7,12),(0x9b1f1,8,8),(0x136a03,8,9),(0x13668b,8,10),(0x13652f,8,11),(0x1364b0,8,12),(0x9b0a3,9,9),(0x1367c2,9,10),(0x1365d1,9,11),(0x136bd0,9,12),(0x9b4a3,10,10),(0x1364e4,10,11),(0x136904,10,12),(0x9b1ae,11,11),(0x1366ab,11,12),(0xabc06d3,11,22),(0x7f37db97,11,57),(0x9b24c,12,12),(0x12549926,14,29),(0x301d417,15,58),(0x2c7ac5f,16,58),(0x2157e5a0,18,34),(0x5131ec9,18,46),(0x11a3674,18,47),(0x764a720,19,59),(0x2573ff,22,24),(0xe9399,22,39),(0x500f74,24,28),(0xb0eca6,24,32),(0x41573f0a,24,34),(0x286a652c,24,47),(0x62f83dd,24,50),(0xdcd6310,24,54),(0x24aa124,24,55),(0x302ce69d,24,57),(0x1264225d,24,59),(0xeaed4f3,24,60),(0x6307409,26,59),(0x36ea7f4,27,53),(0x1cc608f3,29,44),(0x370d28b,29,51),(0x43bef10,29,52),(0x122426fc,29,53),(0x12dad7fd,29,58),(0x19df44d3,29,59),(0x41ec0a6,31,34),(0x393f234,32,58),(0x27579c5,34,36),(0x1bbb1b3,34,42),(0x3cf1d94f,34,43),(0x12961674,34,50),(0x1e3e5515,34,55),(0x331827af,34,57),(0x10d19b0b,34,59),(0x419045b3,34,60),(0x4eb11e69,35,36),(0x1896b86c,35,43),(0x42b8558d,35,60),(0xe98404b,36,52),(0x55f420,36,53),(0x95ac7f,39,57),(0x1164c69,39,58),(0x11f7fa7,41,58),(0x45972793,43,47),(0x732c4e9,43,52),(0x17da46e0,46,50),(0x15d44d14,46,58),(0x3982b692,47,50),(0x14f3f718,47,51),(0x6edd7ac,47,58),(0x1208255b,47,59),(0x859d6761,47,60),(0xca15414,49,53),(0xa83637c,49,57),(0x5fb3501,49,58),(0xd84b281,49,59),(0x585f1cf8,52,52),(0x62eee49,53,60),(0x22a12a5b,56,58),(0x3c2dbb70,57,60),(0xe9dcd95,58,58),(0x2bf3f944,58,59),(0x6366b7a8,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xbf591,![6,5,-2,-4,7,-1,0,11,-4,21,-11,7,-40]),(0xe1f62,![20,9,22,-7,40,-14,-17,5,0,-9,-30,16,-30]),(0x5c1a7,![3,-32,28,19,3,-27,-9,21,21,-40,4,-12,36]),(0x143bc3,![33,-14,-36,-6,24,-40,34,13,-21,15,4,-27,3]),(0x1c345f,![12,3,-13,40,-3,-4,-6,1,0,3,6,19,-5])]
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
theorem conclusion : AffineWireTree.Solves t15549 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15549

namespace W113Vega13.C00.N15551
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15551
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15551.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x586184d532cd84690,0x110101020001,[.raw 2 0x35ddffd 19 0x13602053c052f021d041a021802100a030a0f]⟩,⟨2,0x1a13c6f32c2c6ade1a,0x120101010001,[.raw 2 0x37dddfd 23 0x13602053c0539052f0a22021804160214020d0a030f13]⟩,⟨2,0x1a47ad3afa03e4976,0x110102001110,[.raw 2 0x35dff57 37 0x1390203a93c01fa3b05ee3403a92d02c52c072a0d2801e619641864171e1501820e0ca719]⟩,⟨2,0x1d49e38ff19bb8266,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,0x8645291c7e3936056,0x110101002110,[.raw 2 0x35ddfd7 6 0x13902013402]⟩,⟨2,0x6b5844b9541e1e664,0x110121000110,[.raw 2 0x35ddfd7 28 0x8812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413013402]⟩,⟨2,0x11e7ceffe4d6db67b6,0x1001102111000,[.raw 2 0x1f5f57f 27 0x53c053a053905380533052e052b021a0218021404121917012d02]⟩,⟨2,0x68f2f91d0ccbe728,0x1102111000,[.raw 2 0x3f5f57f 8 0x13302012d020c04]⟩,⟨2,0xd53c4650508c74bc,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13802012d020304]⟩,⟨2,0x13aab8020e7573c04,0x1001020111001,[.raw 2 0x1f7f57d 28 0x1340208812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0xc1539081df6406f56,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,0x5cdd20a08b7894cda,0x1001101210001,[.raw 2 0x1f5ddfd 31 0xf3c1e3b053a0532052b012a061a0818021606130a123717012f0222020306]⟩,⟨2,0x7ecf14993dc0d543e,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013802]⟩,⟨2,0x917c5cd3ea4a96386,0x1020110101100,[.raw 2 0x1fd775f 8 0x137020135020b04]⟩,⟨2,0x318fcbd60740bd2e4,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020131020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15551.length) := [(0x599ad7639aee09b6,14,60),(0x75d19ccb0280abb76,15,57),(0x1589e5eef31cdfa0b0,15,61),(0xbdbb0447787c17df4,16,46),(0x7010505e817b3941e,16,57),(0x1c97bddef8faa45526,16,58),(0xc7390bb95aab9f832,16,60),(0x10cab5fad4d353a532,16,61),(0xf3959727266e42f5c,18,29),(0x1beb224f8777e6335a,18,46),(0x4560f09e1c5b5e7de,18,47),(0x1144bae3b0f709b176,19,47),(0xbb94943e8aeca1366,19,57),(0x27ea8bb2eb93d60cac,19,60),(0xa925eb5d0a473804,20,49),(0xdfd22a65571bd08e,20,58),(0x36914ef0fec63aa12,20,59),(0x72b786b2739539b4,22,46),(0xfbc7856cc5377942,23,47),(0x56aa2d6885a1b8,24,28),(0x631fb35825c977b10,24,32),(0x319cdd1f182aac3b4c,24,34),(0x34f5aa34781f5c300,24,35),(0x9a51ce594dc234872,24,44),(0x2e3d4d8966cb68c5e4,24,47),(0x1818828361d304ceda,24,49),(0x3d550893644e4fd612,24,50),(0x763862fbd584094ea,24,58),(0x336abcba851843f64,26,26),(0x149ab3dbaa7c6ae2c,26,33),(0x11b20dee34d155fcc4,26,49),(0x5a0b174b9e9a6c3076,26,61),(0x2eaa2578663c0d050,27,29),(0x2db47ca0f2167b7d36,27,47),(0x28bd54b938ce46064,27,60),(0x6aeb85d531bda9b0,28,59),(0xa86a2c12d7c115df4,29,29),(0x3372a7ce4c79c966fc,29,44),(0x2453d36a51c6dfd16c,29,45),(0x3e9ba411de876faea,29,49),(0x2add5f326d8a270f9c,29,50),(0x18d7ebe997144f06ca,29,54),(0xd08c65c1bbbaabfd6,29,58),(0x1e9ad47be6dd302a,29,60),(0x3198126ac0766cb268,31,34),(0x2675db305bcdb4a688,31,47),(0x4f77d6d25a8e47f96,31,58),(0x27f48b42e744dd0214,32,36),(0x1876484edea03eedc,32,46),(0x2e378ba48e7433aa52,32,61),(0xe5e91cb31810ec4c4,33,36),(0x51ea54a7dc638f9774,33,47),(0xa883ac260901fc9fc,34,39),(0x10812a95c1792e9e8,34,40),(0x417e79526b015f8e2,34,42),(0xba62863270846aaac,34,55),(0x478478a3252841d752,36,57),(0xcebb217e62e00dcd,38,59),(0x54f2923edf51e888,39,39),(0x34c8fa4b88de5e23c,39,52),(0x1d362644c6d544346,39,59),(0xe0e723ee6bb6b8b4,39,60),(0x2f9a6632b98e97d55,40,52),(0x706887aa06a80505,40,58),(0xf4d14460cf97a994,40,59),(0x1e7e3d32e16bd21c3,42,47),(0xab05828ba20fd7cf,42,60),(0x7c0d0ae7bd0790313,43,52),(0x35a7d1449a6b581c0b,46,48),(0x9a85b70ad39340134,46,49),(0x100ef59f364496b67a,46,58),(0x6dfd5893f35471d23,49,59),(0x13a0d3f4d4b546885c,51,59),(0x2d23c0669db2ff3c38,52,59),(0xa1737fbb4e1b9114,53,54),(0x496200c557115d226a,58,58),(0xdad5482ce0b83d77a,60,61)]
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
theorem conclusion : AffineWireTree.Solves t15551 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15551

namespace W113Vega13.C00.N15553
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15553
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15553.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x58fb426a564d082,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,0x4d8b800735f73ac,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,0x382eb72831c2a0e,0x110101002110,[.raw 2 0x35ddfd7 6 0x13902013402]⟩,⟨2,0x38e5e4cbf769b9c,0x1001102111000,[.raw 2 0x1f5f57f 27 0x53c053a053905380533052e052b021a0218021404121917012d02]⟩,⟨2,0x3d5aac1cecbec88,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x1380201390134012d06]⟩,⟨2,0x9903d873a2f3932,0x120101010001,[.raw 2 0x37dddfd 26 0x13602233e233c23391e35232f01270c1a28161c140c0f01a515]⟩,⟨2,0x3bd1dc42a5a43c8,0x1001120111001,[.raw 2 0x1f5f57d 19 0xa340a24011d011b0118011401120a0f012f02]⟩,⟨2,0x467a1a85586774c,0x1021010101110,[.raw 2 0x1f77757 26 0x233e233c23391e35232f01270c1a28161c140c0f01a515013602]⟩,⟨2,0x6f7e5f37146693a,0x10012000111,[.raw 2 0x3df7fd5 33 0x13d013401320601e13e01e13301e12e04290b271421141a46136e126e1107b615]⟩,⟨2,0x681387fc8c2c0b8,0x121101010001,[.raw 2 0x375ddfd 16 0x136020904013d013901340222020c0a]⟩,⟨2,0x43b20db97d8760,0x10101020011,[.raw 2 0x3dddff5 10 0x135022404013e020204]⟩,⟨2,0x238f2d20e33fba,0x110012001111,[.raw 2 0x35f7f55 10 0x1390134012d06013802]⟩,⟨2,0x7e7560f29ed8b8,0x1101101210001,[.raw 2 0x175ddfd 37 0xa3e0f3c2d36052c022a021d0a1a06180a1314120211020f020e5f1b013d01390134022208]⟩,⟨2,0x215c9e9ad224740,0x10110201110,[.raw 2 0x3dd7f57 27 0x53d053a05351422041f0218021402100f11013e013c0134023208]⟩,⟨2,0x177ff00a0786af2,0x110110201110,[.raw 2 0x35d7f57 33 0xa3e053d0539052f3c220221081f061e041d0418021404102d19013c0134013206]⟩,⟨2,0x7bace52078a7a,0x11001020011,[.raw 2 0x3d7dff5 10 0x13502013e0224020206]⟩,⟨2,0x32439bf53fe57e,0x1020110101100,[.raw 2 0x1fd775f 10 0x13702013e0135013206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15553.length) := [(0x434c62e92ceae824,11,26),(0x15cdb761c6908aa4,11,33),(0x17df79469a0d356c,12,26),(0x738a4c086f58e50,14,14),(0x4483678cfbca5b0,14,29),(0x150778bc29297fdc,14,34),(0x5450b2abb98ef8,16,24),(0x7a96130dd5584b0,16,36),(0x43143075ce6a894,16,55),(0xb58a6c1bc079d28,16,57),(0x4e7e98c66af4014,17,29),(0xe1dddb536612ad4,17,36),(0x16bfafbaf43f999c,18,34),(0xb020ec21980d45e,18,46),(0x68e2efed4ef29fa,18,57),(0x432398d046e8f56,18,58),(0x7d8684eb2674b04,18,59),(0x28f23e977f7c5766,18,60),(0xeb20b941e607204,18,61),(0x2599ee1eea646dd6,18,62),(0x6054176af0852,20,39),(0x492c8631067bd08,20,59),(0x11b8abd625920bf0,20,60),(0x1313a2b3a275e08a,22,52),(0x2bab64b1c509a3a,22,62),(0x5329470a1f35678,23,62),(0x1871311644d3280,24,24),(0x2ea21a7d5b210070,24,34),(0xbfcd83e2f2a2364,24,44),(0x12029407e2f8146,24,47),(0x8319892d2dcd3c2,24,50),(0xec52c0d27781d36,24,54),(0x4154b03a470022c,24,55),(0x1088568841fa55f6,24,57),(0xeb11d68f41a2cd4,24,60),(0x3a387f0c7a8cafa,24,61),(0xa790ccd81690a9c,26,29),(0x5205f355b61d40a,26,50),(0x252b74d34bb88d8,27,27),(0x15062e3aabdede68,27,61),(0x3f0692aa391d914,27,62),(0x41e313e5ca20c74,29,29),(0x12b1b7c65f61a656,29,44),(0x2d0917128f6eb9e8,29,54),(0x9e2acb3d5098ef0,29,60),(0x35c18442feb6948,31,31),(0x2e83529a48f74b8,31,54),(0x1a08ad8d85f26470,31,59),(0x13d949ea390378de,31,62),(0x22bcc64cae37ce04,32,36),(0x2e66e9c37c95d58,33,36),(0x3c83fddf421bf00,33,50),(0x82be901dab5de50,34,39),(0x2047bee12eb8b8e,34,40),(0x163ef0b2db05aac,34,42),(0x2ee601c5fb595a74,36,46),(0x2ee3ad446233bb0,39,43),(0x2a46c023f6b9423,39,57),(0xb8febc04d81379,40,57),(0x162bf08ee2fa91d,40,62),(0xbafbb1212cca7f,42,57),(0x56faa2b125e44f,42,62),(0x59e4cc4f962281c,43,43),(0x1876fb8d116d01bd,43,58),(0xd3a62031ea8b185,43,60),(0x1d25b5e2206de16,43,61),(0x1d8d24c10ad1b038,46,48),(0x678031590873dbe,48,54),(0x18df24d6d947b38d,52,52),(0x24bd5253f379a411,52,59),(0x76a97de73d18c46,57,58),(0xdc79f11e0bd2877,59,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 84
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t15553 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15553

namespace W113Vega13.C00.N15555
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15555
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15555.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x1706efcc7ec96,0x1001120111000,[.raw 2 0x1f5f57f 6 0x13f02012d02]⟩,⟨2,0x41dfbf8f449c,0x1001020111001,[.raw 2 0x1f7f57d 38 0x1340201c83d08812f642e642c04290b2708cc24501f01961d01be1b01be18281350100da41b]⟩,⟨2,0x338f6bf5c8ae,0x1001102111000,[.raw 2 0x1f5f57f 27 0x53c053a053905380533052e052b021a0218021404121917012d02]⟩,⟨2,0x2480609193fc,0x110102001110,[.raw 2 0x35dff57 38 0x1390203a93d03a93c03f43b0f853408b32c0e2a1a2803cc191e1801c8173c1503ae0e18ce19]⟩,⟨2,0x9092891ec6f6,0x110101002110,[.raw 2 0x35ddfd7 6 0x13902013402]⟩,⟨2,0x38302f0e9460,0x1102111000,[.raw 2 0x3f5f57f 8 0x13302012d020c04]⟩,⟨2,0x4845ba8f4426,0x1101102110000,[.raw 2 0x175f5ff 32 0x1af3c4b36012a04276424141d32181e130a1202de0b029315013d0134013006]⟩,⟨2,0xa57d6d97dcf2,0x1101211001,[.raw 2 0x3f5dd7d 14 0x1340133013206012f0222020c06]⟩,⟨2,0x8e40dc4ebdaa,0x10101000112,[.raw 2 0x3dddfd7 8 0x13e020134020b04]⟩,⟨2,0x17a808ece0f72,0x120101010001,[.raw 2 0x37dddfd 23 0x13602053c0a2f052e0a22021a041604140a090a031413]⟩,⟨2,0x682b892ad3c0,0x121101010001,[.raw 2 0x375ddfd 14 0x136020904013d0222020c020308]⟩,⟨2,0x131974e7c4c,0x1001012110001,[.raw 2 0x1f775fd 38 0x3a93d03a93c03f43b0f853408b32c0e2a1a2803cc191e1801c8173c1503ae0e18ce19013902]⟩,⟨2,0x161f57f1fd86,0x1001101210001,[.raw 2 0x1f5ddfd 31 0x53e0f3c1e3b0538012a061a06180217021606130a123c17012f0222020306]⟩,⟨2,0x575ed1063ea0,0x21101011001,[.raw 2 0x3f5dd7d 14 0x13b0209020306012f0222020c06]⟩,⟨2,0x1128c5b1174,0x121101011001,[.raw 2 0x375dd7d 14 0x1360209020306013d0222020c06]⟩,⟨2,0xbb08046050c4,0x110012000111,[.raw 2 0x35f7fd5 27 0x12d02053c053a053905380533052e052b021a0218021404121917]⟩,⟨2,0x1ea31c20e94,0x10012000111,[.raw 2 0x3df7fd5 38 0x13e013d0134012d02090a3f0a3c05340f310a2e0127061d041a0a1208110210020d0a0b411b]⟩,⟨2,0x7fffe6d6cbbc,0x1021010101110,[.raw 2 0x1f77757 23 0x53c0a2f052e0a22021a041604140a090a031413013602]⟩,⟨2,0x876479c04144,0x10012001111,[.raw 2 0x3df7f55 32 0x13d013401300601af3c4b36012a04276424141d32181e130a1202de0b029315]⟩,⟨2,0x3ede796433a8,0x10110201110,[.raw 2 0x3dd7f57 25 0x53f0a3d053a1e220221041f0414140f013c01340132020b08]⟩,⟨2,0x62840b6a35dc,0x1020110101100,[.raw 2 0x1fd775f 8 0x137020135020b04]⟩,⟨2,0x345c6f8578c6,0x121001010011,[.raw 2 0x377ddf5 8 0x135020b04013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15555.length) := [(0x34b5feb205d70,11,26),(0x16039654ce334,11,33),(0x38c63c05e62a4,12,26),(0xc1e530b10da0,14,43),(0xe77070955da8,15,57),(0x310764b0d4434,16,34),(0xebe2538d655e,16,46),(0x3210d2d4326ce,16,57),(0x36ee89a1a28,16,58),(0xf333ece60168,18,29),(0x507e16a0d55f4,18,34),(0x1a5aff5902eb8,18,46),(0x4b1941cd05b86,18,47),(0x10173580a2cd8,18,49),(0x3e9963fd6692,18,52),(0x693477eb635a0,18,60),(0x1197cdf56f1fa,20,60),(0xd5be10a419a2,20,61),(0x1d7f029428478,23,34),(0x99290771cc98,24,24),(0xf1c5d8a27bbc,24,29),(0xec63fc910734,24,33),(0x8b207d17f0704,24,34),(0x377f30d346004,24,36),(0xfeaffd00fb2a,24,44),(0x1a5aff5902eb8,24,46),(0xd5b7e0fb8ec,24,47),(0xb00d6d56fc7c,24,49),(0x3ae74ba2c25a,24,58),(0x28d4c63c65f68,24,60),(0x19c7866df5530,26,29),(0x53977d8905a5e,27,61),(0x15d36c67a6008,29,29),(0x38a30e2393564,29,44),(0x5acdcf6be83b0,29,54),(0x373d1fb6e645c,29,60),(0x869fa7f4cb08,31,34),(0x1bd25c87c2ca,31,49),(0x28439c9cc2700,31,52),(0x23a6514ebe866,31,54),(0x1c4e266d19836,31,57),(0x251882a70fac,31,59),(0x24a8c18431f5c,32,36),(0xd8c1fc2cb2ac,33,52),(0xc1ec7bff1dbe,34,39),(0x2e56b16f124,34,40),(0x7d5ab4093578,34,42),(0x3589cb4d0623e,34,55),(0x1b33aa4f73940,34,58),(0xbe2a6325ae24c,36,46),(0x24605adb416d0,36,49),(0x9a0fec0ff75f8,36,58),(0x52bd9d09e0c2,39,43),(0x3c16cc17c41fe,43,60),(0x21823eec5b418,46,57),(0x1c1c0bec1a862,49,62),(0xae74052b8ccff,52,52),(0x12d6f612f1acd8,52,54),(0x6f8e3f09bc04d,54,57),(0x4616cd0f2c653,57,58),(0x244af7d210ead,57,59),(0x325f01b526f50,58,62),(0x6a396c7c9e025,58,63),(0x1d0821506f761,59,63),(0x163b38fb96a02,60,62),(0xc2a3940942c3,60,63),(0x39a226727de5,61,62)]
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
theorem conclusion : AffineWireTree.Solves t15555 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15555

namespace W113Vega13.C00.N15556
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15556
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15556.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x79d790d603a9c38,0x1020110101100,[.raw 2 0x1fd775f 8 0x137020135020b04]⟩,⟨2,0x7ba60fe77ddea1c,0x110101000211,[.raw 2 0x35ddff5 29 0x132020f3f0a3c05350f340f2f052e0a22021a10180216140b14032319]⟩,⟨2,0x14925ff7625c77a,0x1001102111000,[.raw 2 0x1f5f57f 27 0x53c053a053905380533052e052b021a0218021404121917012d02]⟩,⟨2,0x8d46a5f0d579ecc,0x111001020011,[.raw 2 0x357dff5 25 0x135020b04053f053d0a34052e052c1424021a061802101413]⟩,⟨2,0x6b0d0dc06082c7a,0x1001010111200,[.raw 2 0x1f7757f 29 0xf3f0a3c05350f340f2f052e0a22021a10180216140b14032319013202]⟩,⟨2,0x102250297e28754,0x10101000112,[.raw 2 0x3dddfd7 8 0x13e020134020b04]⟩,⟨2,0x6805c25cc2bb52e,0x1101211001,[.raw 2 0x3f5dd7d 35 0xa3f0f3e0a3a193419330a22021f021d021c041b021a021806122d1b012f0222020c06]⟩,⟨2,0x46e9436093f4d82,0x1001102110000,[.raw 2 0x1f5f5ff 19 0x138021e3f05341e2f01280c1f0a1a3c033c0f]⟩,⟨2,0x6dd3ed389cc90e,0x20101010001,[.raw 2 0x3fdddfd 25 0x13b02053c0a2f052e0a22021a04160414280b0a090a031415]⟩,⟨2,0xb775f7abb53c1d2,0x120101010001,[.raw 2 0x37dddfd 23 0x13602053c0a2f052e0a22021a041604140a090a031413]⟩,⟨2,0x8f677ddeb2703f6,0x1000110121100,[.raw 2 0x1fd775f 25 0x53f053d0a34052e052c1424021a0618021014130135020b04]⟩,⟨2,0x4fd5689b425643c,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,0x3d702bd2c3c7ac0,0x10110200110,[.raw 2 0x3dd7fd7 52 0x643e05a33d7d3a012a042904d8240cc0223c1d641b64183c142810079d190a3f053c0a340531021604120211020d0a0b0a031415]⟩,⟨2,0x31d4e6aabc63886,0x10110201110,[.raw 2 0x3dd7f57 40 0x53d053a05351422041f0218021402100f110a3f0f3c05360f34052c0a2202130412040e140b1e15]⟩,⟨2,0x14e61f90f92b7f8,0x110012000111,[.raw 2 0x35f7fd5 27 0x12d02053c053a053905380533052e052b021a0218021404121917]⟩,⟨2,0x855194e9b955842,0x121101010001,[.raw 2 0x375ddfd 14 0x136020904013d0222020c020308]⟩,⟨2,0x157eae591489590,0x1101001210001,[.raw 2 0x177ddfd 40 0xa3f0f3c05360f34052c0a2202130412040e140b1e15053d053a05351422041f0218021402100f11]⟩,⟨2,0x1acbef74a0b5aca,0x1101010111002,[.raw 2 0x177757f 8 0x134020b04013e02]⟩,⟨2,0x13d00b59a6ce8ce,0x1020010101110,[.raw 2 0x1ff7757 14 0x13d0222020c0203080136020904]⟩,⟨2,0xd53b88e6b04158,0x10010200110,[.raw 2 0x3df7fd7 24 0x13d022204012a032801271421141a0a1332120a1101af11]⟩,⟨2,0x1af8c8b99ada34a,0x1001012110001,[.raw 2 0x1f775fd 38 0x3a93d03a93c03f43b0f853408b32c0e2a1a2803cc191e1801c8173c1503ae0e18ce19013902]⟩,⟨2,0x3f31b61b8d53b1a,0x1021010101110,[.raw 2 0x1f77757 23 0x53c0a2f052e0a22021a041604140a090a031413013602]⟩,⟨2,0xe07abbe64db9a4a,0x10012000111,[.raw 2 0x3df7fd5 38 0x13e013d0134012d02090a3c05340f310a2e0127061d041a04180a1204110210020d0a0b371b]⟩,⟨2,0xbd0fc7598f6fd6,0x10012001111,[.raw 2 0x3df7f55 32 0x13d013401300601af3c4b36012a04276424141d32181e130a1202de0b029315]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15556.length) := [(0x1b2c34a5ccf3794,3,40),(0xab775af11ba480,3,41),(0x283977b83572b02,9,42),(0xe688be8035db54,11,19),(0xeba8047e3e67750,11,26),(0x490dd3bd469e238,13,18),(0x1139a29d67eea1c8,13,63),(0x740032d5f4b6a7c,14,26),(0x36ee234067e1560,14,63),(0x6e13a6c13f8a4c,15,52),(0x9a73a5d0440b4c8,16,16),(0x8d9ddb14d03f232,16,63),(0x225de694c28e698,18,29),(0x4da325837fa7cb0,18,46),(0x583cb7fa5f41248,18,47),(0x20e07eeecaecf5c0,18,49),(0x35802c1e36c125b0,18,60),(0x7d08483320e2952,19,63),(0xe3122e96e63cf4,20,39),(0x83c68ac8db0fd92,20,58),(0x181d319c71daa506,20,60),(0xc5392a184e1cf7c,20,61),(0xa8e9ac9200ad8f0,20,63),(0x150ed8d54f9b71ae,22,52),(0x592ca1e5c744f20,24,27),(0xc18cdee58f866c,24,28),(0x1ff509a3ba546b78,24,34),(0x6e18a2d1e6f19e,24,39),(0x1a19b60c0413f048,24,44),(0x3baa9e82f6b47d2,24,47),(0x2d95943ded00384,24,63),(0x2f6522afa13aca2,25,43),(0x138cc28e15529ae4,26,52),(0x127f6709def053d0,27,34),(0xf6af84d7534ee0c,27,60),(0x344b0b9fe90e8d32,27,61),(0x15985c2c00b1874,28,29),(0x14a64600974200a4,29,29),(0x11b4c0d50e578b0,29,33),(0x17a63f157debf8e,29,46),(0xfe7320e02193eb0,29,49),(0x846b3f8622c8f46,29,53),(0x331443dee97b2e8,29,58),(0x6d6892d4b132d90,29,60),(0x7b3067e828534dc,31,31),(0x13b4f4fdfb0d8f8,31,40),(0x1f30752984c804c,31,49),(0x1a8ca54e0c64d1fa,31,52),(0x3b1a5d65562a9090,31,63),(0x3c7b288cd0cc3228,32,36),(0x449c6d43917a7ba,33,57),(0xa46b9fb8982d9b2,34,39),(0xf870780b3218f0,34,40),(0xa9fb9291fd71fa,34,42),(0x2227ad45d825992,36,38),(0x3e4e376ae0f5040,36,39),(0x610e723eec7058,36,40),(0x3d14a255a05701f,39,43),(0x2810d1bbd78e0c8,40,52),(0x4aec03725ef8746,41,52),(0x4d799fbf88ccb01,41,63),(0x60849f9c349d8e,42,43),(0xd8785a7ac5cbf48,43,60),(0x1aef104fba9081c4,46,57)]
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
theorem conclusion : AffineWireTree.Solves t15556 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15556

namespace W113Vega13.C00.N15557
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15557
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15557.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x16594f677410259814c007cc8,0x120101010001,[.raw 2 0x37dddfd 21 0x13602053b0535052f052e0a230218041604141411]⟩,⟨2,0x8ddb93212a843c7a528c9588,0x110101020001,[.raw 2 0x35ddffd 27 0x13602193b0a3a0a381935142f0a2e021d141a0a180610020f3c17]⟩,⟨2,0x1112ad6739194f6b55710eb88,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,0x21107b53e57ad60afc05a890,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,0x7376caeab552acbf8e6ea498,0x110101002110,[.raw 2 0x35ddfd7 6 0x13902013402]⟩,⟨2,0x1a5d59570c7862d81842cea88,0x1001102111000,[.raw 2 0x1f5f57f 25 0x53b0a3a05390a380535052e052b0418021604121915012d02]⟩,⟨2,0x8153b77c7b460375d0da9bf0,0x1001010121110,[.raw 2 0x1f77757 27 0x193b0a3a0a381935142f0a2e021d141a0a180610020f3c17013602]⟩,⟨2,0x28f33cd76e08c67feafdf818,0x1021010101110,[.raw 2 0x1f77757 21 0x53b0535052f052e0a230218041604141411013602]⟩,⟨2,0x7ad3f532294535d340215028,0x110012000111,[.raw 2 0x35f7fd5 25 0x12d02053b0a3a05390a380535052e052b0418021604121915]⟩,⟨2,0x2a31e3754fbc873b9e70d0a8,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013802]⟩,⟨2,0x5162c4201d5f242ff618640,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013302]⟩,⟨2,0x64af4d80188261be6c8db6a8,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x3d2aea7fb0d1e9812c388068,0x1011010200111,[.raw 2 0x1d77fd5 19 0x5350a241422021802160215040e0f0f013102]⟩,⟨2,0x4f548891480d9d36558a62b8,0x1001101210001,[.raw 2 0x1f5ddfd 12 0x138020004012f0222020306]⟩,⟨2,0x4f6c14333ffe66b7177c888,0x1111012000011,[.raw 2 0x1577ff5 10 0x12b020b04013a020204]⟩,⟨2,0xc6b2d89a75af3933a9425cc0,0x1020110101100,[.raw 2 0x1fd775f 8 0x137020135020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15557.length) := [(0x34b0586734297025b95943580,11,26),(0x27b65f0eee52af2a37f4b418,12,39),(0x7fe0c5a8cf8610f05d1cc158,13,52),(0x85d711d9a76ae5d97b0355c0,14,29),(0x20961a2691538eba6c35e4e00,14,34),(0x16e7db9a2932c8b4f6d1307d0,14,59),(0xc085d27358f01855f6f20400,16,24),(0x26433d27d2aa3eb774ab72658,16,57),(0x1526df61c4f3e2432df1d1e28,17,59),(0x76dab7cda7df700587e294e0,18,29),(0x829bbe653712c0752a0fdb920,18,34),(0x4bcf4948ccd8d83e3b5761ed0,18,46),(0xedc67ac6144e46d36795b2b0,18,47),(0xe26c5bc09b2f270fc4483fd8,18,53),(0x3735a71ec7adf76d0ed58d9c8,18,58),(0x6d42ae0b2d2f1d020fb951b0,19,24),(0x9805c35b556e4d043fa4b986,19,59),(0xc862933517eae284e33737a0,20,58),(0xbf194a818d6aed7507bcf78,20,59),(0x13d20d32a087605cf6f28c386,21,59),(0x4f98349bad808f16449809430,22,34),(0x484959a55253132d4ef9c1cf0,22,36),(0x16d8d208ecdf3ab70276e5028,22,46),(0x51987818237a8cea90b6933b0,24,34),(0xa4a9451a49d4f7028a81a6f0,24,35),(0xb50db35eb9ea6661d11c6480,24,36),(0x57e43a378589afcd815a968,24,42),(0x3fe2eab6989eb7ab575683840,24,47),(0x1c961eff165fc33f199afd7d0,24,49),(0x3a00c3816729a562f654a9110,24,50),(0x294903acc83eb5f7c0bfe9ed8,24,58),(0x9532819c5950447a090f3bfe,24,59),(0xe36fbce2dcf533973c50eaa2,26,59),(0xa320131eff518f3a29aa3ff0,27,34),(0x137b715b12630daa2839b4368,27,47),(0x23fa6fd2c79599dd59ff7d120,27,53),(0x36424aa7e8ccfca2b149e54d8,29,44),(0x17b4ba97c80f339433f8be980,29,45),(0x4e1a172db9dc8c97da51595e0,29,47),(0xd8c2beec1c16e8cc90451d10,29,51),(0xd1c5e77bbbd8d7ec2e3b0e70,29,52),(0xb6622222e9625cb023335480,29,53),(0x2f290dbff8a293d55a34fa100,29,54),(0x3bf3a918ec05d499f448aee0,29,58),(0x11edd52f02162d1d1fbdb1420,31,34),(0x3d71312e49378c9c1cc8833c8,31,47),(0x545d5f3c104fca83f61e32680,32,36),(0xbee6b203f684f4bce45e0c28,33,54),(0xf93c0e72dd3a1667a438a0b8,33,59),(0x1385eebbc3f4f4f585c2ea28,34,38),(0x5c500fb68d3584c81ca2d4f8,34,39),(0x1900389b7390d49473ccf348,34,40),(0x1f319ed1dc1e508aab3da350,36,38),(0x9ea3dbeb13c583f113bdd8120,36,47),(0x1bb0e9298299a882b1277c7c8,36,51),(0x5165546ad3a88d14c51c0b3e0,36,53),(0x4659f0c253627d7c5ba461258,36,58),(0x5ee43b5cc69c8973c53a0c4,39,43),(0x35586bd5dc7a2c9fa01915f8,40,52),(0x14d8e6887df8f5d381aa0325,42,59),(0x1cc5456aa0f34ab7025d0bdd8,43,43),(0x60dccbc0ed9fc3b8a85d27cc,43,56),(0xb5430c51ba7653079a2d6c08,46,52),(0x1a1af6e92a665418c55a8573c,46,55),(0x2642d961ccbaa8c6b83ec32e4,46,58),(0x3e414ffbbc02a1aeea9cdbf4,47,50),(0x47cf4aff8b41ccb7ad21f7bf8,48,54),(0x42a191559de46c2de249636c4,52,52),(0xce0eec4b404a980d96378b20,52,54),(0x1738e0b5b3f06d147c706e2b9,56,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xe04a0ab37f5e1eb50c51e1d0,![1,0,0,0,0,-1,0,3,-4,2,-1,-1,4]),(0x48645f5c52275014add8ac40,![1,-3,3,-3,0,-1,-2,4,0,0,2,2,-1]),(0x236bd309451d4b9731548d0,![16,19,19,7,40,-26,-25,-1,-3,-17,-15,10,6]),(0x359c103b34fba4e2096a41d0,![3,0,-2,2,0,-1,-1,4,-3,-2,2,-1,-3]),(0x15e61a841a5f1bfb3c0d860,![25,20,-40,16,12,6,11,-9,-28,35,-29,-30,28])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 120
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t15557 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15557

namespace W113Vega13.C00.N15560
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15560
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15560.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x22e3f,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013802]⟩,⟨2,80917,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04012d02]⟩,⟨2,72380,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1dd66,0x1101112000,[.raw 2 0x3f5d5ff 6 0x13302013b02]⟩,⟨2,0x3dd1b,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,13275,0x110201000111,[.raw 2 0x35fdfd5 10 0x13202013a0138013406]⟩,⟨2,55343,0x1011010200111,[.raw 2 0x1d77fd5 29 0x3c39053837352332052f192c012a0a220c18241616100c0e7819013102]⟩,⟨2,68268,0x2110010001111,[.raw 2 0x35f7f55 6 0x13b02013802]⟩,⟨2,44806,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13b02013302]⟩,⟨2,80517,0x1110010001112,[.raw 2 0x15f7f57 10 0x13b0201390133013206]⟩,⟨2,66158,0x121001010011,[.raw 2 0x377ddf5 8 0x135020b04013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15560.length) := [(27278,0,0),(52882,0,1),(52812,0,2),(52482,0,3),(52681,0,4),(53358,0,5),(53320,0,6),(54070,0,7),(54275,0,8),(52992,0,9),(53455,0,10),(53386,0,11),(52985,0,12),(0x41a174,0,34),(0x50b68,0,47),(27066,1,1),(54466,1,2),(53312,1,3),(54453,1,4),(53060,1,5),(53080,1,6),(52744,1,7),(53119,1,8),(53916,1,9),(52673,1,10),(54122,1,11),(53743,1,12),(27404,2,2),(52864,2,3),(54841,2,4),(52857,2,5),(52921,2,6),(52550,2,7),(53267,2,8),(53976,2,9),(52473,2,10),(54186,2,11),(53987,2,12),(0x4e8c43,2,34),(25008,2,46),(0x445257,2,58),(27196,3,3),(53047,3,4),(53934,3,5),(54026,3,6),(53312,3,7),(52963,3,8),(52806,3,9),(54485,3,10),(51932,3,11),(53865,3,12),(0xdaae7,3,46),(0x1f52f4,3,58),(27384,4,4),(52941,4,5),(52939,4,6),(52577,4,7),(53218,4,8),(53811,4,9),(52582,4,10),(53973,4,11),(54102,4,12),(26855,5,5),(53714,5,6),(53630,5,7),(53249,5,8),(53259,5,9),(53896,5,10),(53005,5,11),(53297,5,12),(26848,6,6),(53606,6,7),(53195,6,8),(53267,6,9),(53894,6,10),(53001,6,11),(53259,6,12),(26999,7,7),(53741,7,8),(53148,7,9),(53781,7,10),(53220,7,11),(52971,7,12),(26867,8,8),(53769,8,9),(52972,8,10),(54307,8,11),(52846,8,12),(26408,9,9),(53469,9,10),(52724,9,11),(54131,9,12),(0x2f995d,9,34),(0xcc7b0,9,47),(0xfe183,9,49),(27010,10,10),(53163,10,11),(52882,10,12),(26456,11,11),(54239,11,12),(0x1ac61f,11,53),(26720,12,12),(0x5857a,13,53),(0x1a9f8,18,34),(31071,21,53),(52998,22,47),(0x41973,22,49),(0x7a2b1,22,53),(0x1ec98,22,57),(85145,24,43),(0x2cdd8,24,47),(26738,25,53),(0x112247,26,34),(0x38b81,26,46),(0xb870d,26,47),(0x99b81,27,53),(0x18eb8,28,53),(85824,29,47),(0x2438d,29,59),(21952,30,53),(71212,31,53),(0x42b91,33,54),(0x2f6ddf,34,34),(98209,34,35),(0x138e2a,34,44),(0xaa244,34,48),(0x153127,34,50),(30207,34,51),(0x156721,35,46),(0x1b8786,35,58),(0x286c09,36,43),(0x84988,36,54),(0x7d2e4,36,55),(0xe5fee,36,57),(2482,39,49),(3934,40,53),(4604,41,53),(0x3513d,43,47),(0x234d3d,43,57),(0x7b2a1,44,46),(0x3786c,44,58),(0x13210e,45,58),(0x8bd09,46,50),(0x18191a,46,51),(0x229f8b,47,50),(0x1375b5,47,51),(0x59ca3,47,53),(0x3ccc6,47,57),(0xfe292,47,58),(0x50b40,48,54),(0xea96a,48,58),(80974,49,51),(0xd7b62,49,54),(0x2d869a,49,57),(0xc4290,50,50),(46954,50,54),(0x2db76c,50,56),(0x56b6c,51,51),(0x1d518,51,58),(0x255039,53,57),(0x193731,54,58),(0xa3ca4,54,59),(4323,55,55),(0x116eb7,55,57),(0x1fd636,55,58),(0x2a77d,57,57),(0x5cbaa,57,59),(0x17759b,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(734,![16,-29,-40,17,-38,15,15,22,1,-11,26,-19,-18]),(375,![9,-10,-5,24,0,1,0,1,-20,32,-14,40,-24]),(965,![37,-6,-3,-40,-7,-10,-12,14,28,-2,-15,18,-11])]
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
theorem conclusion : AffineWireTree.Solves t15560 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15560

namespace W113Vega13.C00.N15561
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15561
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15561.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,31841,0x110201000111,[.raw 2 0x35fdfd5 10 0x13202013a0138013406]⟩,⟨2,0x27c9a,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,41463,0x1102111000,[.raw 2 0x3f5f57f 8 0x13302012d020c04]⟩,⟨2,0x1e869,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04012d02]⟩,⟨2,15744,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13b02012d020c020306]⟩,⟨2,83743,0x1101210000,[.raw 2 0x3f5ddff 19 0x13b02013a01340130012d02230222040c020f]⟩,⟨2,47174,0x1110010201111,[.raw 2 0x15f7f55 19 0x13a01340130012d02230222040c020f013b02]⟩,⟨2,86937,0x110101021010,[.raw 2 0x35ddf77 17 0x13a01350131012e0201020b0139020204]⟩,⟨2,5662,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013802]⟩,⟨2,56534,0x1011010200111,[.raw 2 0x1d77fd5 29 0x3c39053837352332052f192c012a0a220c18241616100c0e7819013102]⟩,⟨2,0x18877,0x1110012001111,[.raw 2 0x15f7f55 10 0x12d020c020306013b02]⟩,⟨2,0x18719,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,63838,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,38203,0x121001010011,[.raw 2 0x377ddf5 8 0x135020b04013702]⟩,⟨2,40266,0x1020110101100,[.raw 2 0x1fd775f 8 0x137020135020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15561.length) := [(4589,0,0),(7682,0,1),(7588,0,2),(6951,0,3),(7556,0,4),(7744,0,5),(7767,0,6),(8526,0,7),(8795,0,8),(7268,0,9),(8454,0,10),(8138,0,11),(8553,0,12),(0x2013b7,0,46),(3848,1,1),(7754,1,2),(8043,1,3),(7855,1,4),(8440,1,5),(8068,1,6),(8208,1,7),(8230,1,8),(7860,1,9),(8108,1,10),(7403,1,11),(7889,1,12),(0x419fb,1,22),(3859,2,2),(8113,2,3),(7816,2,4),(8376,2,5),(8251,2,6),(8190,2,7),(8129,2,8),(7960,2,9),(8122,2,10),(7330,2,11),(7693,2,12),(0x11bf0b,2,58),(4307,3,3),(8115,3,4),(8308,3,5),(8539,3,6),(7949,3,7),(7670,3,8),(8317,3,9),(7905,3,10),(7257,3,11),(7552,3,12),(0x6264e1,3,34),(0x3e1141,3,46),(0x11da71,3,57),(3874,4,4),(8252,4,5),(8397,4,6),(8096,4,7),(8147,4,8),(7968,4,9),(8172,4,10),(7398,4,11),(7597,4,12),(3773,5,5),(8550,5,6),(7826,5,7),(7550,5,8),(8477,5,9),(7880,5,10),(8189,5,11),(7840,5,12),(3766,6,6),(7651,6,7),(7915,6,8),(8274,6,9),(7733,6,10),(8372,6,11),(7919,6,12),(0x2536d0,6,34),(4063,7,7),(7913,7,8),(8002,7,9),(8046,7,10),(8578,7,11),(8635,7,12),(4062,8,8),(8005,8,9),(8005,8,10),(8739,8,11),(8182,8,12),(4053,9,9),(8012,9,10),(7364,9,11),(7581,9,12),(3990,10,10),(8450,10,11),(8417,10,12),(3476,11,11),(7829,11,12),(4394,12,12),(0xc239a,12,47),(0x215d61,12,50),(0x7cb74,12,54),(0x187d8,14,36),(0x47aef,14,53),(0x5e3f1,17,34),(0x23e0d,17,47),(24593,18,47),(0x47226,18,53),(0x339c9,18,57),(40069,22,47),(0x56065,22,49),(82671,22,57),(0xbbc3b,22,58),(0x9a67a,24,34),(0x4b27b,24,46),(0x6b78c,24,47),(0x71edb,26,34),(0x30de1,26,46),(26620,26,47),(0x4b0f6,29,35),(0xd4f8d,29,47),(0x241f4,29,53),(0x1e8cb,29,54),(70827,32,34),(91606,33,46),(0x3febe,33,58),(0x850aa,34,35),(16936,34,38),(0x6daef,34,46),(54090,34,47),(0x177dc3,34,52),(0x307792,34,53),(0x4e952,35,53),(0x16c91e,35,57),(0x2784c2,35,58),(14342,36,39),(64511,36,43),(67482,36,46),(6126,39,57),(0x2792d,43,49),(0xb3b4a,43,53),(0xe5369,43,57),(0x7b6c7,46,48),(0xcffbc,46,49),(0xaf402,46,51),(0x472ef,46,58),(0x65daf,47,48),(0xbb91a,47,58),(0x1634d8,48,57),(0xd9574,49,59),(0xc9691,50,53),(0x59fef,50,54),(0x23d68c,50,58),(0x59870,53,53),(0x567ce,53,54),(29104,53,56),(0x67f0e,53,57),(0xad8e1,54,56),(0x162903,54,58),(0x5c15e,55,58),(87637,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(186,![0,15,40,-10,38,-14,-14,-18,-5,5,-16,21,14]),(1271,![40,-4,-9,-28,-9,-13,-13,13,15,-18,10,15,24]),(4040,![11,-11,0,-15,5,5,5,-20,27,-3,-8,9,-40]),(1454,![14,18,17,12,16,-13,-12,-13,-16,15,-10,40,12]),(0x2e07f,![1,-1,-3,2,1,-2,-1,4,-2,0,0,0,-1]),(11134,![4,0,1,-3,-1,-2,-2,1,3,-2,1,1,1]),(2445,![2,15,5,-10,-6,-40,38,6,-14,5,6,-7,-6])]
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
theorem conclusion : AffineWireTree.Solves t15561 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15561

namespace W113Vega13.C00.N15564
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15564
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15564.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,27234,0x120101011001,[.raw 2 0x37ddd7d 16 0x13c0136013106013c0138012f022208]⟩,⟨2,0x44399,0x120101010001,[.raw 2 0x37dddfd 14 0x13602023c01380131012f02220a]⟩,⟨2,0x2118d,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,93147,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13c0138013106012d02]⟩,⟨2,72149,0x1101210001,[.raw 2 0x3f5ddfd 18 0x1390133013206013c0131012f0222020c0a]⟩,⟨2,3747,0x1001101210001,[.raw 2 0x1f5ddfd 31 0xa3a05390a380a320a24021d02180217021602121915013c0131012f022208]⟩,⟨2,26819,0x1110210000111,[.raw 2 0x15f7fd5 8 0x13b022404013302]⟩,⟨2,66773,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,62234,0x1001020111001,[.raw 2 0x1f7f57d 28 0x1340208812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,166,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013c0138013106]⟩,⟨2,0x2042a,0x110012001111,[.raw 2 0x35f7f55 10 0x13c0131012d06013802]⟩,⟨2,15107,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13c02013102]⟩,⟨2,1384,0x1021010101110,[.raw 2 0x1f77757 14 0x23c01380131012f02220a013602]⟩,⟨2,1354,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020131020204]⟩,⟨2,82733,0x1020110101100,[.raw 2 0x1fd775f 10 0x13702013b0135013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15564.length) := [(3535,0,0),(5095,0,1),(4778,0,2),(4937,0,3),(6424,0,4),(5871,0,5),(4972,0,6),(5529,0,7),(4465,0,8),(5324,0,9),(5134,0,10),(6294,0,11),(5525,0,12),(2771,1,1),(5617,1,2),(5798,1,3),(5247,1,4),(5519,1,5),(5696,1,6),(5490,1,7),(5808,1,8),(5533,1,9),(5665,1,10),(5359,1,11),(5506,1,12),(0x402dc,1,18),(0xbf4fe,1,54),(2929,2,2),(5957,2,3),(5180,2,4),(5307,2,5),(5866,2,6),(5397,2,7),(6177,2,8),(5536,2,9),(5738,2,10),(4918,2,11),(5475,2,12),(0x791e7,2,59),(3828,3,3),(4991,3,4),(5265,3,5),(5644,3,6),(5336,3,7),(6046,3,8),(4547,3,9),(6103,3,10),(4815,3,11),(6376,3,12),(0x1551f2,3,34),(33937,3,49),(0x1176e2,3,52),(0x194990,3,54),(0x195ba7,3,57),(3124,4,4),(5478,4,5),(5299,4,6),(5433,4,7),(5181,4,8),(5464,4,9),(5250,4,10),(5532,4,11),(5229,4,12),(2933,5,5),(5328,5,6),(5760,5,7),(5057,5,8),(5610,5,9),(5432,5,10),(6168,5,11),(5735,5,12),(2886,6,6),(5507,6,7),(5971,6,8),(5688,6,9),(5615,6,10),(5162,6,11),(5424,6,12),(2801,7,7),(5346,7,8),(5679,7,9),(5475,7,10),(5936,7,11),(5612,7,12),(3231,8,8),(5590,8,9),(5762,8,10),(4572,8,11),(5344,8,12),(3112,9,9),(5367,9,10),(5736,9,11),(5109,9,12),(2859,10,10),(5348,10,11),(5787,10,12),(3381,11,11),(5748,11,12),(0x308c0,11,24),(0x5c3a2,11,26),(0xe18c9,11,33),(0x16ef6a,11,34),(0x226328,11,53),(0x3861a,11,58),(0x84a03,11,60),(3007,12,12),(0x243fd,12,57),(20720,17,59),(0x30f79,18,34),(0x6ee37,18,46),(0xa6664,18,47),(0x481b4,18,49),(0x247b8,18,57),(0xb9bc5,24,34),(1889,24,43),(0x4f769,24,46),(0x1c580,24,47),(0xcc036,24,49),(0xc7a93,24,50),(21063,26,36),(29655,26,46),(0x3a830,26,59),(0x3153e,27,47),(0x4dd52,29,44),(0x2557d,29,47),(0x50b30,29,50),(58410,29,53),(0x717bb,29,54),(0x772ca,29,58),(0x5cbc0,31,34),(0x4cef3,31,46),(0xb696c,31,47),(0x1a4eb,31,53),(0x201d2,33,36),(0x220d2,33,49),(0x1f2202,34,36),(0x1c463,34,39),(0x954b8,34,43),(0x1e34b5,34,49),(0xc4d8d,36,36),(0x8891a,36,46),(0x1f2fa1,36,47),(0x8c8c7,36,53),(0x15cd76,36,58),(2057,39,39),(810,39,46),(18433,39,60),(14483,40,60),(0x6b9b1,43,51),(0x9774d,43,57),(91816,44,59),(0x6ca96,46,49),(42423,46,50),(39110,47,50),(21743,47,51),(0x3338a,47,54),(0x39df9,47,60),(0x8fcd8,49,58),(0x56bf2,52,52),(86055,53,59),(0x101b75,57,58),(0x3f7db,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(338,![3,26,25,-3,40,-18,-7,-15,-1,-8,-26,10,13]),(0x1f385,![2,0,0,2,2,-2,-1,3,-1,-1,0,-1,-4]),(715,![18,-1,-8,40,-3,8,-12,2,-18,-29,8,13,27]),(97818,![2,2,-3,1,0,-1,4,-1,-2,2,-1,-2,0]),(724,![31,-8,-22,-40,9,20,-12,11,-32,14,-12,40,-2])]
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
theorem conclusion : AffineWireTree.Solves t15564 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15564

namespace W113Vega13.C00.N15566
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15566
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15566.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x37945,0x110101020001,[.raw 2 0x35ddffd 19 0x13602053d0535052f041a0218021102100f0f]⟩,⟨2,61094,0x1001020110001,[.raw 2 0x1f7f5fd 28 0x13902193d0a333c2f192e02270a212c1f061e0a1d1418041001a017]⟩,⟨2,85379,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,0x2e924,0x1001102111000,[.raw 2 0x1f5f57f 8 0x138020304012d02]⟩,⟨2,12478,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013802]⟩,⟨2,72820,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,25605,0x110101001112,[.raw 2 0x35ddf57 6 0x13002013902]⟩,⟨2,11246,0x1001120111001,[.raw 2 0x1f5f57d 21 0x5390a340a24021f021d0218021402120f11012f02]⟩,⟨2,54835,0x1011010201111,[.raw 2 0x1d77f55 22 0x12a01290128012701261421141a461601af11013c02]⟩,⟨2,47404,0x1211010001111,[.raw 2 0x1d77f55 8 0x13b020304013c02]⟩,⟨2,37184,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013302]⟩,⟨2,44038,0x1112010000111,[.raw 2 0x15f7fd5 6 0x13b02013302]⟩,⟨2,57936,0x1001101210001,[.raw 2 0x1f5ddfd 29 0xf3a053905380a320a24021d02180217021402121915012f0222020306]⟩,⟨2,15674,0x1110010200111,[.raw 2 0x15f7fd5 10 0x13b0224022306013302]⟩,⟨2,19211,0x1020110101100,[.raw 2 0x1fd775f 10 0x13702013b0135013106]⟩,⟨2,36688,0x121001010011,[.raw 2 0x377ddf5 10 0x13b0135013106013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15566.length) := [(5291,0,0),(11734,0,1),(10932,0,2),(11178,0,3),(11193,0,4),(11712,0,5),(11765,0,6),(11480,0,7),(11095,0,8),(11543,0,9),(10642,0,10),(10342,0,11),(10801,0,12),(4976,1,1),(10341,1,2),(11187,1,3),(10910,1,4),(11252,1,5),(10720,1,6),(12025,1,7),(11686,1,8),(11062,1,9),(12722,1,10),(11266,1,11),(10484,1,12),(5061,2,2),(11270,2,3),(10592,2,4),(11460,2,5),(11299,2,6),(12340,2,7),(11701,2,8),(11286,2,9),(12391,2,10),(10525,2,11),(9939,2,12),(5626,3,3),(11222,3,4),(11208,3,5),(11287,3,6),(11254,3,7),(11284,3,8),(11231,3,9),(11245,3,10),(11255,3,11),(11175,3,12),(0x1e1386,3,34),(0x528523,3,36),(0x63fc2,3,43),(0x6c850,3,46),(5330,4,4),(11159,4,5),(11317,4,6),(12122,4,7),(11184,4,8),(11441,4,9),(12020,4,10),(10776,4,11),(10657,4,12),(5180,5,5),(11771,5,6),(10536,5,7),(11605,5,8),(11089,5,9),(11740,5,10),(12052,5,11),(11309,5,12),(4764,6,6),(12163,6,7),(10443,6,8),(11182,6,9),(11574,6,10),(11604,6,11),(12214,6,12),(4626,7,7),(12027,7,8),(10718,7,9),(10319,7,10),(11923,7,11),(11425,7,12),(5207,8,8),(11408,8,9),(10790,8,10),(10997,8,11),(11974,8,12),(5585,9,9),(11278,9,10),(11801,9,11),(11617,9,12),(0x8f883,9,59),(4579,10,10),(11002,10,11),(12042,10,12),(5177,11,11),(10826,11,12),(5035,12,12),(0x45dd0,12,24),(0x1af8e,12,57),(57147,16,24),(0x468bb,16,34),(69279,17,60),(0x48e2f,18,46),(0x23575,18,53),(0x7e9a7,18,57),(0xa5a0a,18,61),(0x3d02b,22,36),(65989,22,46),(20845,22,60),(42583,24,34),(0x36096,24,47),(0x93853,24,50),(0x7d562,24,60),(0x74793,24,61),(4876,26,39),(0x74992,26,59),(45472,26,60),(0x3c709,26,61),(0xd33bc,29,34),(0xeace8,29,47),(0xdcb5d,29,50),(0x42292,29,53),(0x30408,29,57),(0x1fa01,29,58),(0x3475d,31,47),(83059,31,53),(0xe3bc9,34,34),(38682,34,39),(3432,34,40),(0xf9286,34,46),(0xa6f1d,34,49),(0x259e1,34,54),(0x1f2976,36,47),(0xb975a,36,53),(0xf48e1,36,55),(9980,39,47),(24489,39,50),(1569,39,53),(4281,39,58),(0x36b55,43,43),(0x30584,43,52),(98435,43,54),(0x1156ae,46,48),(0x45bcd,46,51),(89701,46,52),(11324,46,58),(0x1775dc,47,59),(0x3769e,48,57),(0x6dfcb,48,60),(0x78cff,50,57),(0x9e0ff,50,59),(0x5bc30,50,60),(0x41544,51,59),(0x9b65f,51,60),(0xeabc8,52,53),(0x938c0,53,57),(0x42c4d,54,54),(0x4ee73,57,59),(0x81d1c,58,59),(0x433c2,58,60),(0x55542,58,61),(23413,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(917,![1,32,36,0,22,-5,5,-35,-6,-6,-40,13,27]),(187,![12,18,35,0,12,-20,-19,22,15,-38,-2,-33,-40]),(956,![38,-20,12,1,5,-24,-26,-9,6,-16,33,40,17]),(1407,![2,4,7,1,0,19,-40,33,-32,5,-8,-7,25]),(27,![2,34,14,4,-37,-40,28,23,-21,15,19,4,11])]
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
theorem conclusion : AffineWireTree.Solves t15566 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15566

namespace W113Vega13.C00.N15569
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15569
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15569.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x25dd3,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,0x2527e,0x110101001112,[.raw 2 0x35ddf57 6 0x13002013902]⟩,⟨2,37774,0x1102111000,[.raw 2 0x3f5f57f 8 0x13302012d020c04]⟩,⟨2,68708,0x1001102111000,[.raw 2 0x1f5f57f 13 0x13e0138013401330209012d02]⟩,⟨2,47812,0x110210001111,[.raw 2 0x35f7f55 8 0x13f020104013802]⟩,⟨2,3781,0x1110010200111,[.raw 2 0x15f7fd5 10 0x12d0222020c06013302]⟩,⟨2,14772,0x1110210000111,[.raw 2 0x15f7fd5 8 0x13b022404013302]⟩,⟨2,22454,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,95008,0x1101210001,[.raw 2 0x3f5ddfd 16 0x1390133013206013e0134012f022208]⟩,⟨2,0x19615,0x1020110101100,[.raw 2 0x1fd775f 10 0x13702013b0135013106]⟩,⟨2,28728,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013302]⟩,⟨2,0x24610,0x21101010001,[.raw 2 0x3f5ddfd 16 0x13f0138013506013e0134012f022208]⟩,⟨2,0x1d78d,0x121001010011,[.raw 2 0x377ddf5 10 0x13b0135013106013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15569.length) := [(7632,0,0),(15515,0,1),(15566,0,2),(15602,0,3),(15264,0,4),(15521,0,5),(15389,0,6),(15331,0,7),(15640,0,8),(15529,0,9),(15464,0,10),(15003,0,11),(15136,0,12),(7763,1,1),(15417,1,2),(0x3fb7db,1,3),(15395,1,4),(15331,1,5),(15339,1,6),(15516,1,7),(15307,1,8),(15216,1,9),(15493,1,10),(15762,1,11),(15735,1,12),(0x280d5d,1,34),(0x28fa51,1,47),(0x2e896e,1,61),(7712,2,2),(14958,2,3),(15499,2,4),(15057,2,5),(15404,2,6),(15715,2,7),(15160,2,8),(15094,2,9),(15489,2,10),(16164,2,11),(15854,2,12),(8034,3,3),(15705,3,4),(15575,3,5),(15530,3,6),(15179,3,7),(15445,3,8),(15941,3,9),(15205,3,10),(14914,3,11),(15168,3,12),(0x3bfc5,3,36),(7837,4,4),(15572,4,5),(15197,4,6),(15066,4,7),(15644,4,8),(15679,4,9),(15202,4,10),(15121,4,11),(15609,4,12),(7871,5,5),(15271,5,6),(15396,5,7),(15161,5,8),(15469,5,9),(15242,5,10),(15493,5,11),(15779,5,12),(7842,6,6),(15513,6,7),(15425,6,8),(15498,6,9),(15547,6,10),(15172,6,11),(14770,6,12),(7912,7,7),(15241,7,8),(15327,7,9),(15546,7,10),(15357,7,11),(14713,7,12),(7733,8,8),(15359,8,9),(15428,8,10),(15589,8,11),(15934,8,12),(7982,9,9),(15195,9,10),(15128,9,11),(14956,9,12),(7808,10,10),(15517,10,11),(15299,10,12),(7740,11,11),(15390,11,12),(8477,12,12),(0x8b2ac,18,53),(0x63b07,18,60),(39543,19,46),(0x23457,20,60),(43861,24,29),(0x65c6e,24,34),(2982,24,39),(0x3485e,24,47),(0x46fc1,24,49),(0xbe950,24,53),(0x649fd,24,60),(0x720de,24,61),(0x7e1aa,24,62),(0x30a40,24,63),(0x56dd9,26,29),(16663,26,46),(0x1ac74,26,47),(0x2a6e2,26,63),(0xe4fe9,29,47),(0xb215f,29,49),(55945,29,51),(0xfbe81,29,53),(0x3f7a2,29,58),(0xdfb26,29,61),(0x654ba,31,46),(58546,33,63),(0x194a0e,34,36),(21601,34,39),(0x17f9e4,34,49),(0x1580cd,34,62),(0x1e6585,34,63),(14665,36,39),(0x3f5c2,36,46),(0x2088ab,36,47),(0xf43d8,36,49),(0x99a53,36,61),(0x4bd93,36,63),(19429,39,61),(18577,39,62),(0x283c7,43,46),(0x6798a,43,47),(0x6e5e2,43,53),(0xa7ed7,43,57),(0x3ba0f,43,60),(0xf029b,46,51),(0x575a1,46,63),(0xe7f2b,47,50),(0x71e25,47,51),(0x75102,47,57),(0x406da,47,63),(0x5b9a5,49,57),(0x57935,49,63),(0x210ac,51,60),(0x812a3,52,57),(0x56dcf,52,60),(476,53,57),(0xf03c2,53,59),(0xaa016,53,60),(0x7dfa9,53,63),(0x7f017,56,60),(0xaa4b1,60,61),(0x933ff,60,62),(0x1ea80,60,63),(0x698cc,61,62),(0x144ac4,61,63),(0x86e7b,62,62),(0xb1b71,62,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(829,![8,-3,-36,3,-40,35,12,7,-5,-40,22,-29,12]),(1049,![32,-15,-40,1,15,-21,11,18,-27,-2,0,40,23]),(68396,![1,-1,-1,2,0,0,1,1,-1,2,0,-1,-4]),(1676,![7,-8,-13,16,-2,-3,15,10,-8,18,-1,-13,-40]),(871,![11,-7,0,4,-3,-40,23,-18,34,-10,19,-11,4]),(1080,![8,-5,-26,40,28,20,-10,-33,11,26,-17,-26,30])]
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
theorem conclusion : AffineWireTree.Solves t15569 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15569

namespace W113Vega13.C00.N15570
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15570
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15570.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0xcd9ff9b8c5507430a0,0x110101020001,[.raw 2 0x35ddffd 28 0x136022d3f053b4b2f1e2e012746220e1d361a201802106403019617]⟩,⟨2,0x6c3cddc91f595ab0e0,0x110101021001,[.raw 2 0x35ddf7d 25 0x1360203040a3f053c0a3b05350a2f0a240a22041a06181413]⟩,⟨2,0xd8e9eb929e76803984,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,0xeb4c2b58bedaa694b2,0x110121000110,[.raw 2 0x35ddfd7 28 0x8812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413013402]⟩,⟨2,0x3078ae22b1edf22e6,0x110101021110,[.raw 2 0x35ddf57 31 0x53f053e0a350531142f052e0a220c21041d0818021104101403281b013902]⟩,⟨2,0x369f397fd3e4f071d6e,0x120101010001,[.raw 2 0x37dddfd 29 0x13602143f0a3b23352d2f192e02274622021a1618241604103c037d19]⟩,⟨2,0x6fa2d06cde3bba3b36,0x110101201110,[.raw 2 0x35ddf57 27 0x193f05320a313230052f012732220a20081e021602145017013902]⟩,⟨2,0xddf14de082a48dc18,0x1101211000,[.raw 2 0x3f5dd7f 10 0x13302012d0222020c06]⟩,⟨2,0x14b14fb1d7c12d7ba34,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x1380201340130012f06]⟩,⟨2,0x15c8c0b00db4c2ced96,0x110012000111,[.raw 2 0x35f7fd5 13 0x12d02013e0138013401330209]⟩,⟨2,0x61e9c1c6eb16d574ec,0x110012001111,[.raw 2 0x35f7f55 10 0x1340130012f06013802]⟩,⟨2,0x9a8c8a6839252b836,0x1001010110002,[.raw 2 0x1f775ff 6 0x13902013002]⟩,⟨2,0x6658e177794f859806,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,0x1b9a202daaa713eade,0x1001010120001,[.raw 2 0x1f777fd 31 0x13902053f053e0a350531142f052e0a220c21041d0818021104101403281b]⟩,⟨2,0x4083c340e5d039e750,0x1001010121001,[.raw 2 0x1f7777d 23 0x134020a3e0f3c0a3b0f350a2f0a240a22042106181413]⟩,⟨2,0x1443fdabdb9f6abdbfc,0x1001020110001,[.raw 2 0x1f7f5fd 27 0x139021931372f192e0127201f0a1d081a0c180a140a030a016e17]⟩,⟨2,0x1109a23695d87c7028c,0x1001020111001,[.raw 2 0x1f7f57d 28 0x1340208812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0xf0d317ad6a7cb344,0x1001010210001,[.raw 2 0x1f77dfd 27 0x13902193f05320a313230052f012732220a20081e021602145017]⟩,⟨2,0x1b032549ea0f9a8098a,0x1020110101100,[.raw 2 0x1fd775f 10 0x13702013b0135013106]⟩,⟨2,0x3daaa006e9ba88a1ee,0x1101210001,[.raw 2 0x3f5ddfd 16 0x1390133013206013e0134012f022208]⟩,⟨2,0x547c2a8564df94d79e,0x1011010200111,[.raw 2 0x1d77fd5 23 0x53b0a3905350532052c04160215021402101413013102]⟩,⟨2,0x61ff582d7f09e75a06,0x1011010201111,[.raw 2 0x1d77f55 22 0x12a01290128012701261421141a461601af11013c02]⟩,⟨2,0x658b5c5711c20caaf6,0x1001101210001,[.raw 2 0x1f5ddfd 25 0x53d0f3a0a24021d02180217021402131411012f0222020306]⟩,⟨2,0x39c6f46cd016e70e88,0x1110210000111,[.raw 2 0x15f7fd5 8 0x13b022404013302]⟩,⟨2,0x1017b0c900dc101ec6a,0x1021010101110,[.raw 2 0x1f77757 29 0x143f0a3b23352d2f192e02274622021a1618241604103c037d19013602]⟩,⟨2,0xcf0be64e2e94ce1aa,0x21001010011,[.raw 2 0x3f7ddf5 26 0x1350201963d019634192f192e0127042632220a186410029313]⟩,⟨2,0x20ed0d00b8d486702,0x21001011011,[.raw 2 0x3f7dd75 12 0x135020304013c013b013706]⟩,⟨2,0x7bdc471edc00a456fc,0x11001020011,[.raw 2 0x3d7dff5 27 0x13502053d053c0a3b05340a31052f052e0a24041a041802100f17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15570.length) := [(0xc2cb7044e8daace78,14,16),(0x789ae7b041f22dd76c,14,29),(0x3f23f7412f90b8fe4c,15,61),(0x74cb9a17ec2b90109c,16,24),(0x5fb6848e6b9f0bfe58,16,47),(0x5f3ec635a4256b614b2,16,61),(0x25669f190a0d48aab2e,16,62),(0x25bb423741047dd058,17,36),(0xaf0aa5207febfc5860,17,59),(0x4816fce2c2f7a33380a,17,60),(0x4af708a33f3d50da8b2,18,46),(0x56900607b6d0f9d7846,18,47),(0x42548267d6571f35ac,18,49),(0x8bdca442d6bb229976,18,53),(0x2be5c4e0a715a660cc,19,24),(0xc59e5a0ea104f47a,19,47),(0xecfe7172c57216db9c,19,59),(0x5e224b43c33777c1c10,19,63),(0x139b964d754a14e2c2,20,39),(0xa710cdaf9be85a296,22,39),(0x1618080b8d18d618304,22,43),(0x59d04c3f728635e5ea,22,46),(0x15fa4dd446649707804,22,60),(0x62f231e55892dd3ad0,24,26),(0x3be8fa88d18d1427eb4,24,34),(0x10eb7b0921bad0666c0,24,35),(0x50c994d620eb693d932,24,49),(0x85e759b9c0eb11cd3a0,24,50),(0x3d0779ce064f91f0712,24,60),(0x2939c73e36302ff3130,24,63),(0x5bc243d8139090abcc,26,36),(0x1afce7a8309190d6796,26,46),(0x494cbbf41c528660e38,26,49),(0xd51139aa55f84c145a4,26,59),(0xeef0f94d84b7ff93e,26,62),(0x1886ddeef6c260e125a,27,59),(0x1d3798f344e59f267dc,29,29),(0x7cfa85721907414260,29,35),(0x582ee34984916cd71b4,29,47),(0x6cf0c4a60d0fab8b0f2,29,49),(0x2f26b0f9385e4c49f74,29,53),(0x9f9aefeb7814a04b33c,29,61),(0x5f61579ad4ed1877a,31,46),(0xa0a856b3e5af6a42998,31,47),(0x463b2b3d8fbc51ae70e,31,53),(0x922b67c05edbf31dc40,32,36),(0x4fbaf56cc8793dc1b60,33,49),(0x5be5f5c117e7ce0abb0,33,59),(0x1aa8b603aa94a9cc032,34,39),(0x34cba4a0163aaebb82,34,40),(0x5dc814ecf5c0099045c,36,47),(0xcf4190966c0ff6962,39,39),(0xa494b5f60f93b4c25,39,43),(0x410e884c3787c15c88,39,61),(0x713e694e98066e3a42,40,52),(0x28b07e7ed6d18acb1,40,61),(0x45f55bb828761d06e9,42,47),(0x464e1134fdd0d447db0,43,43),(0x5dbaab561641f66403d,44,59),(0x69e90bfbe64a6673d47,46,48),(0x3f80345bf99cd4de688,46,61),(0x627d3051eafd0134bb6,47,61),(0x440a6441e509894829e,59,59),(0x85a4d435f97d57593,62,62)]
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
theorem conclusion : AffineWireTree.Solves t15570 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15570

namespace W113Vega13.C00.N15571
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15571
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15571.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xedf5e3b,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,0x7d3071e,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04012d02]⟩,⟨2,0x6e203cf,0x1110210000111,[.raw 2 0x15f7fd5 8 0x13b022404013302]⟩,⟨2,0x9d0d6b,0x1110010200111,[.raw 2 0x15f7fd5 10 0x13b0224022306013302]⟩,⟨2,0x617e648,0x1101210001,[.raw 2 0x3f5ddfd 33 0x143e053d0f3a143314320a24021d02180217021402132817012f0222020c020308]⟩,⟨2,0x2fe69a4,0x1001101210001,[.raw 2 0x1f5ddfd 25 0x53d0f3a0a24021d02180217021402131411012f0222020306]⟩,⟨2,0x776d13c,0x1020110101100,[.raw 2 0x1fd775f 10 0x13702013b0135013106]⟩,⟨2,0x3559662,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,0x9869be2,0x121001010011,[.raw 2 0x377ddf5 10 0x13b0135013106013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15571.length) := [(0x26b68,0,0),(0x4e1c7,0,1),(0x4e814,0,2),(0x4e3af,0,3),(0x4de89,0,4),(0x4e887,0,5),(0x4e07c,0,6),(0x4e4bd,0,7),(0x4e31a,0,8),(0x4df79,0,9),(0x4e116,0,10),(0x4e032,0,11),(0x4e7d9,0,12),(0x26eb8,1,1),(0x4e08b,1,2),(0x144af1f55,1,3),(0x4e0e6,1,4),(0x4e4f0,1,5),(0x4e0ab,1,6),(0x4e484,1,7),(0x4e203,1,8),(0x4e142,1,9),(0x4e37d,1,10),(0x4df99,1,11),(0x4e2d2,1,12),(0x5fa394e,1,26),(0x421d7d52,1,34),(0x6c6feca,1,46),(0x43b01b76,1,61),(0x22935df1,1,62),(0x26d1d,2,2),(0x4e252,2,3),(0x4e5b5,2,4),(0x4e290,2,5),(0x4e243,2,6),(0x4e4b3,2,7),(0x4ded4,2,8),(0x4e299,2,9),(0x4e1f2,2,10),(0x4e196,2,11),(0x4e415,2,12),(0x27119,3,3),(0x4e2ec,3,4),(0x4e182,3,5),(0x4e2b0,3,6),(0x4e1cd,3,7),(0x4e29c,3,8),(0x4e30f,3,9),(0x4e288,3,10),(0x4e307,3,11),(0x4e1ab,3,12),(0xfbb0831,3,20),(0xaca48650,3,34),(0x949c4511,3,46),(0x18f98bc7,3,47),(0xb0dd630e,3,53),(0x7787b6e5,3,60),(0x98c7ffe2,3,62),(0x26e5b,4,4),(0x4e44f,4,5),(0x4e1ce,4,6),(0x4e346,4,7),(0x4e55b,4,8),(0x4df10,4,9),(0x4e4d5,4,10),(0x4e0f9,4,11),(0x4e102,4,12),(0x26dde,5,5),(0x4e7cc,5,6),(0x4df87,5,7),(0x4e1bd,5,8),(0x4e5a8,5,9),(0x4e237,5,10),(0x4e479,5,11),(0x4dc91,5,12),(0x26cb9,6,6),(0x4e2be,6,7),(0x4e626,6,8),(0x4e059,6,9),(0x4e4de,6,10),(0x4e322,6,11),(0x4e616,6,12),(0x26f25,7,7),(0x4e553,7,8),(0x4e5c6,7,9),(0x4e307,7,10),(0x4e3fb,7,11),(0x4deb0,7,12),(0x26e46,8,8),(0x4e2cb,8,9),(0x4df4c,8,10),(0x4e182,8,11),(0x4e54f,8,12),(0x26e90,9,9),(0x4e3b9,9,10),(0x4e269,9,11),(0x4e4ea,9,12),(0x2bbe2e62,9,60),(0x26fc1,10,10),(0x4e200,10,11),(0x4e4df,10,12),(0x26f60,11,11),(0x4e345,11,12),(0x9a9203e,11,47),(0x7e20e5f8,11,53),(0x6506cbbe,11,62),(0x26cfb,12,12),(0x14a376db,16,47),(0x8ce179,16,61),(0x1013e59a,18,46),(0x57336c0,20,49),(0x3fb250e1,24,34),(0x4ebb69a,24,46),(0x2ff02bb1,24,47),(0x2adc3cd,24,48),(0x1b0e0fa9,24,49),(0x27ff9c73,24,53),(0xda8f00c,24,60),(0x2041a187,24,61),(0xebe604e,26,29),(0x350eeb,26,39),(0xa413ac8,26,46),(0x199272ba,26,59),(0x51468229,29,47),(0x1753d72d,29,49),(0x37511646,29,53),(0xe65e67e,29,58),(0xd9f7714,29,60),(0x444583da,29,61),(0x2d90ad3,33,59),(0x40e6fc0b,34,36),(0x36db315,34,39),(0xeeedd2,34,46),(0x1bc52cfc,34,47),(0x580305d5,34,49),(0x61d3a684,36,47),(0x46dba5f,36,53),(0xaed14204,36,61),(0x60ac0,39,46),(0x1b175d4,39,53),(0xa3f0da,39,61),(0x810ea89,43,53),(0x119d3bca,43,62),(0x28bbd021,46,48),(0x1d1a4240,46,51),(0x660ed24,46,59),(0x601c0cb,46,62),(0x1c42aa51,47,47),(0x7b7c245,47,48),(0x1e075e38,47,59),(0x2253a284,47,61),(0x4429c98,48,60),(0x12bc0539,49,51),(0x53a937d,49,62),(0x18df80f8,51,60),(0x1e4f546c,53,59),(0x48acdbc3,53,62),(0x2e2dc4ad,58,62),(0x169459b,59,59),(0x8a2255c,59,61),(0x2224b342,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xba7c0,![18,0,-40,0,-13,10,4,17,-3,-19,7,-10,6]),(0x1999340,![1,0,4,0,0,0,-4,-2,4,-2,1,0,-3]),(0x1c57337,![4,0,-1,0,1,0,-1,0,-2,2,-1,4,-2]),(0x17c32e,![29,-5,-40,-1,16,-4,5,22,-28,-18,-2,6,11]),(0x460fb04,![0,1,-1,0,2,1,0,-2,1,2,-2,-2,4]),(0x14384f,![4,14,8,-1,6,6,-36,0,14,-20,9,40,16]),(0x47142,![40,27,-2,-9,18,-33,11,-29,12,24,3,18,-29]),(0x3c46b33,![0,1,2,0,2,-1,-2,-1,0,2,0,4,-2]),(0xd0a24,![5,12,-16,0,35,-14,32,5,-40,22,-32,2,18]),(0x6213b,![40,-32,-36,0,19,1,-26,-5,2,21,11,-8,-10]),(0x137b08,![22,-7,8,0,-15,-32,35,-2,-3,-2,8,3,-40])]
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
theorem conclusion : AffineWireTree.Solves t15571 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15571

namespace W113Vega13.C00.N15576
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15576
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15576.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x63839cf5a5b7071800,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,0x3af1a7cb756c76c97e,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013302]⟩,⟨2,0x880cb549f76545dd74,0x110012001111,[.raw 2 0x35f7f55 10 0x1340130012f06013802]⟩,⟨2,0x1733e1174b4668f30aa,0x1001120111100,[.raw 2 0x1f5f55f 26 0x12a01290128012701261421141a461801af11013f0139012f06]⟩,⟨2,0x927a8e26f9b0e99d48,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x12beece3aa705a43e2,0x1001102111100,[.raw 2 0x1f5f55f 23 0x53b053a0221021802140211020e0a0f013f0139012f06]⟩,⟨2,0x45ca6587dad8dc255a,0x110101001012,[.raw 2 0x35ddf77 8 0x13f020139020204]⟩,⟨2,0x9e0708be15b64a3d80,0x110201001011,[.raw 2 0x35fdf75 25 0x13f020f39053805350a32052f052c021d0c180410020e1915]⟩,⟨2,0x62906f426fce07d4a8,0x1102111000,[.raw 2 0x3f5f57f 8 0x13302012d020c04]⟩,⟨2,0x4db085b9722ff92dd0,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,0x14e8b2fc0dc5a29d46,0x1011010200111,[.raw 2 0x1d77fd5 29 0x53a323932351e32052f142c012a0a220c181e1614100a0e6919013102]⟩,⟨2,0x34c80b7508dc36fff8,0x1120101011000,[.raw 2 0x17ddd7f 14 0x12e02013d013a012f022202090a]⟩,⟨2,0x3018090fccff525fa,0x1020110101100,[.raw 2 0x1fd775f 8 0x137020135020b04]⟩,⟨2,0xbb4a805581d469cdec,0x121001010011,[.raw 2 0x377ddf5 8 0x135020b04013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15576.length) := [(0x2724763aeb4ef695f38,9,62),(0x27eb4a1ccd189dabb38,12,14),(0xe999e5ed660d0e7958,12,22),(0x880dd45eb73d72c294,13,58),(0x28b3d04ffac8b98dc24,14,47),(0x3cc5e4d02913c2a2fe2,14,57),(0x4167eb2f7986fd9404,16,50),(0x7d44bb205d5cdc10fc,16,58),(0x5557639374ed91bd604,17,34),(0xcf8614258f1bebe328,17,36),(0x2337daec945a3d5ac64,17,46),(0x102d826417261419062,17,47),(0x22204e717a02a50dd80,17,62),(0x2431236e4187dbd664c,18,53),(0x1bd82bb386b3a493e34,19,34),(0x10a8f8d921a3773b2be,19,58),(0x2b31f4e665011d77950,20,34),(0xae045edf94a5a33330,22,36),(0xee715a249d88faf96,22,46),(0x555f91317c8dd19a864,22,47),(0x174cb496bfc4b844732,22,57),(0xac60e9806de14522a4,22,59),(0x18951fdc78c053313c2,22,63),(0x3797bb3e53bb6c237b4,23,34),(0xc3745b0db6e0736fd0,24,34),(0x1ef91cf2e369a729312,24,50),(0x26d846c92906fe80880,24,54),(0x239bf8df12271bd5520,24,59),(0x8218bd3c5d844c9070,25,53),(0x411139e9b99fe407d60,26,34),(0x170e8c789d9f3001ee0,26,46),(0x1b1e97eaa11a9e50508,26,60),(0xcee8de534074d0ecf8,27,47),(0x66db1c7814a57e4f54c,28,34),(0x160f5657eff9e5fdcee,28,47),(0x181893a5492f04c1e4,28,53),(0xae4dd8ea8b28701da4,28,59),(0x15862f999c4882d36,28,63),(0x27617535412e608088,29,29),(0x1d39686060bd06b8838,29,47),(0x27e69ea75336b8446a6,29,53),(0x639bf8772cb1dee822,29,59),(0x181a34f77424639eac,31,54),(0x39d830f421c70d7b264,33,34),(0x1b8a22bb748260d1530,33,46),(0x114537094eb4587534,34,39),(0x38f4ec86fbedaa4c6,36,39),(0x2c1b80029fdac5f7bd,38,59),(0x24994aac52302570b0,39,47),(0x148991e320660b274d,39,50),(0xcab58fdb15f5e0fb2,39,53),(0x2aa846227c767e1eaf,39,57),(0x4932b8f25982353be,39,59),(0x4743f2051e8a0bbd9,40,53),(0x2dcf7ebdb15cc1ca02,40,57),(0x23f445522672bdae00,40,63),(0x1d8d69c05c2e9644318,43,58),(0x6caa7926ea4c610e390,45,63),(0xd4e0b9652da090c8f4,46,46),(0x1fba0b9e13bfb1d6dbe,46,55),(0x3d97ac2fd3e3589d993,46,60),(0x16065b409d7176459fb,47,48),(0xe52f3d65bb725ad666,47,50),(0x665e05362414ea5780,47,60),(0x745dd17bd57339ef14,49,53),(0x3eba0382792d5922e56,49,54),(0x873f84b7d4900bc705b,50,50),(0xdc6b1f9a2b753ee4a3,51,53),(0x31f7430b93a04adbe11,52,63),(0x5fec6ffeb10b817b7cf,53,57),(0x26acfaf605b264bbb62,53,62),(0xc9c47f923743d2167e,54,54),(0xc3b622f4c0a020c80b,54,61),(0x4372b85aa099085ae5f,55,61),(0x1b48a5dfb353952820f,56,56),(0x3fa6042420ad97566bc,57,60),(0x1e037e0299561c22cb,59,60),(0x3147f50f7d56d21829e,63,63)]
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
theorem conclusion : AffineWireTree.Solves t15576 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15576

namespace W113Vega13.C00.N15577
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15577
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15577.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xe2d53cb20f39405f9d8,0x110101000211,[.raw 2 0x35ddff5 8 0x13202013f020304]⟩,⟨2,0xbb2118b5c47bffdf39e,0x110101020001,[.raw 2 0x35ddffd 10 0x13602013f0203020106]⟩,⟨2,0x4e5d6b22ea3af6b7e2e,0x1101210001,[.raw 2 0x3f5ddfd 16 0x1390133013206012f0222020c020308]⟩,⟨2,0xf1cefb8d81627997b5a,0x1102111000,[.raw 2 0x3f5f57f 8 0x13302012d020c04]⟩,⟨2,0xfd74bb97a31110cef66,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04012d02]⟩,⟨2,0x26870951dcb8a85a0a2,0x1001010110002,[.raw 2 0x1f775ff 6 0x13902013002]⟩,⟨2,0x8ddf26946527aba5e96,0x110101020011,[.raw 2 0x35ddff5 10 0x136020104013f020304]⟩,⟨2,0xc1c46d360e7d9c7008,0x1001010111200,[.raw 2 0x1f7757f 8 0x13f020304013202]⟩,⟨2,0x3ea4e80302bbfbcc268,0x1010010200111,[.raw 2 0x1df7fd5 16 0x13d013a012f0222020c0a0131020904]⟩,⟨2,0x28faef3d32c136b2ec2,0x10012001111,[.raw 2 0x3df7f55 14 0x13d013a012f0203080138020b04]⟩,⟨2,0x493d5a129c7d79416a4,0x110012001111,[.raw 2 0x35f7f55 10 0x1340130012f06013802]⟩,⟨2,0x2e96db5ea1cf2d9cc18,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013f0131013006]⟩,⟨2,0x187e9b9c0b7a104eaa,0x1111021000011,[.raw 2 0x157dff5 12 0x12b020b04013f013d013106]⟩,⟨2,0x1da65453993c56d8f8c,0x1111010002111,[.raw 2 0x1577fd5 6 0x13c02013b02]⟩,⟨2,0x10e3a3ad0c97b8879e0,0x1111010001211,[.raw 2 0x1577f75 10 0x13c02013f013b013206]⟩,⟨2,0x35b9fdf468f0d05a10c,0x1001010121110,[.raw 2 0x1f77757 10 0x13f0203020106013602]⟩,⟨2,0x1d633dab66d30c9465a,0x1021101011001,[.raw 2 0x1f5dd7d 14 0x13d013a012e020908012f022204]⟩,⟨2,0x1f3da15dae136d22dfa,0x1110010201110,[.raw 2 0x15f7f57 16 0x12f0222020c02030801390133013206]⟩,⟨2,0x57630ce8ccfefd4e6d2,0x111001020011,[.raw 2 0x357dff5 14 0x135020b04013f013d0131020c08]⟩,⟨2,0x87eea9378a4947a3782,0x1020110101100,[.raw 2 0x1fd775f 8 0x137020135020b04]⟩,⟨2,0x2268fc233ad43a358b4,0x21001010011,[.raw 2 0x3f7ddf5 8 0x135020137020b04]⟩,⟨2,0x2fdba01ab139ced7e68,0x101201010011,[.raw 2 0x377ddf5 6 0x13e02013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15577.length) := [(0x18330994963307f4dae4,11,26),(0x1408d15ea46413a26a6c,13,60),(0xab7fb53708b3d3facf4,14,14),(0x5f52031f4df2c91e7e0,14,29),(0x1c8e6f23cd94fb77a808,14,57),(0x2900f5c223ef1b2653c,16,16),(0xb1d906149f727a961c,16,17),(0x158d21318558e48f3ec,16,34),(0x1267080d2351d18f5154,16,46),(0x9649c14eb922adb7c90,17,46),(0x43c3dbb119715694546,17,49),(0x81f3767250a30305da2,17,63),(0x42a7434eebf604fc53c,18,46),(0x640a8ae31e9ada80b0e,18,47),(0x28bdf5de06138763370,18,53),(0x87351babd320d2c63d2,18,59),(0x27294a2638fbd6b6dde,19,63),(0xa527886b265a8783c84,20,34),(0x9bbaec1623c1388f360,20,59),(0x808aa5f3898361e6434,22,54),(0x1bacae4878f62ea78828,22,57),(0xd6b79fedc5eab107ca0,22,61),(0x17dadfbdb5c33505dd48,24,47),(0x34b02a13dd7c7943c02e,24,49),(0x1dc86619f44879cf0604,24,63),(0x3e703dcb3a0f8063014,26,26),(0x4d1b1e9f5cf5bf229c4,26,60),(0x1487d750dc75e13b60c6,26,62),(0x3bd05d4bcc34557a418e,27,47),(0x517e48a3fd0155f2f340,28,34),(0x2bc08b5101e3390b6ee,28,54),(0x3f77a6e99a18301cdf2,28,59),(0xd0407b8a103b6aa3354,29,29),(0x158d67b70e2d8818b084,29,35),(0x17cb9c4af4881cef49cc,29,45),(0x295a7a295f9602e943c2,29,47),(0x916f6d89cf7acd32662,29,50),(0x42ad1d32cc34948f5262,29,58),(0x1dac6f6dd7d552a0d4e8,31,53),(0x97f8012db8d32f7533a,31,54),(0x117e85b714bb7f4726d0,32,61),(0x6ae2b19bfdaed2c7dca,33,47),(0x1a99d5932d4e7a30a418,33,49),(0x80588e4cd4f0a6f3406,34,39),(0x5647e6a1d8e7fc1e8d0c,35,62),(0x97d39538c018d00cac,36,39),(0x7d6af13b9e0c4e62e,39,46),(0x118434645a462019818,39,50),(0x195a21d741155264e6d,39,54),(0x15eeca9e6920a71fa7e,39,56),(0x268832c4bca0f7be976,39,59),(0x2ca8712a5c63aa26bea,40,54),(0x4ff15e391bf13ef5ed0,40,59),(0x855b469e682e84d846,40,61),(0x4b100b935c5f77379,42,46),(0xb4e003e766f420ecee,42,47),(0x53519e8b8c13bfb9e,42,53),(0x179d43b0660591ac8ff,42,59),(0x13689cfecd1dc99cb686,43,43),(0x2e4baa9de36e4eb7d272,46,48),(0x165d60ad951035b48d2f,47,50),(0x4b0724538dd8c70fb985,47,61),(0x66e1cf92384ae7580d8,47,62),(0x10fd3e63214c1205c0a6,52,52),(0x15026c9fee09805c7065,53,54),(0x1b18e9e127c70ee131e1,53,62),(0x493a05c56b763043fcc8,54,54),(0x41264dfb9b1b26727959,54,61),(0x30851e2df56b1bf007d0,56,58),(0x12db853e92d8cdf31548,61,61)]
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
theorem conclusion : AffineWireTree.Solves t15577 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15577

namespace W113Vega13.C00.N15578
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15578
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15578.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0xd95fe737368af8b4,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,0x178a0f49af387f76,0x110101001112,[.raw 2 0x35ddf57 6 0x13002013902]⟩,⟨2,0x22074a64f50eeaea,0x110121000110,[.raw 2 0x35ddfd7 28 0x8812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413013402]⟩,⟨2,0x680a07aa8fde0a1c,0x1102111000,[.raw 2 0x3f5f57f 8 0x13302012d020c04]⟩,⟨2,0x41c7720edff87ca6,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04012d02]⟩,⟨2,0x261973a52d1dcef7a,0x120101010001,[.raw 2 0x37dddfd 26 0x136023c3e1e3c5a3505273c221a1a0a1802140a10020f019b15]⟩,⟨2,0x9c73b7928f6ea62,0x110101201110,[.raw 2 0x35ddf57 26 0x373b373207276e236e2230210420041e0416041301b915013902]⟩,⟨2,0xb81c3dd7893e001c,0x1101210001,[.raw 2 0x3f5ddfd 23 0x1390133013206013e013c0131012f0222020c0201020f]⟩,⟨2,0x1040566519efa37a,0x101101210001,[.raw 2 0x375ddfd 14 0x13901320131020908013e020104]⟩,⟨2,0xe0659923eb12c80,0x110010201110,[.raw 2 0x35f7f57 35 0x12f02220203066e3d01cd3a6e3814373736032a0821081d1e1808171e13161202cf19]⟩,⟨2,0x3719ccda3b94185e,0x1010010201110,[.raw 2 0x1df7f57 14 0x13e020104013901320131020908]⟩,⟨2,0x307cec9d8b2e570,0x101101211000,[.raw 2 0x375dd7f 14 0x131020904013e01390132020108]⟩,⟨2,0x11a5652daf6b98c6,0x121101010001,[.raw 2 0x375ddfd 10 0x136020904013e020104]⟩,⟨2,0xe75a1680ade10eb6,0x1000110121100,[.raw 2 0x1fd775f 27 0xf3e0a3905310a2f0f2e0a2c4624021f0c1a101841150135020b04]⟩,⟨2,0x2e1c7ee07aa4a710,0x21101010011,[.raw 2 0x3f5ddf5 29 0x693d6938018235012914213e1d0a180a170a150a14029d15013e020b04]⟩,⟨2,0xf07cbc5740c160c0,0x1001020111001,[.raw 2 0x1f7f57d 28 0x1340208812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0x6509556af90ffec2,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,0x509aff297d9b09ec,0x10012000111,[.raw 2 0x3df7fd5 14 0x13d013a012f06013c0138013106]⟩,⟨2,0x8d16bfd733943914,0x10012001111,[.raw 2 0x3df7f55 14 0x13d013a012f0203080138020b04]⟩,⟨2,0x387f2f7f915b3f84,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013802]⟩,⟨2,0x332be0d4a5f47e0e,0x1011010200111,[.raw 2 0x1d77fd5 28 0x233e233937352332032a4622161a08160e14080f0e0e019117013102]⟩,⟨2,0x140ca79466051592,0x1021010101110,[.raw 2 0x1f77757 26 0x3c3e1e3c5a3505273c221a1a0a1802140a10020f019b15013602]⟩,⟨2,0x666141f5ba0f71b4,0x1020110101100,[.raw 2 0x1fd775f 8 0x137020135020b04]⟩,⟨2,0x42dd2fdc2ccbc05e,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020131020204]⟩,⟨2,0x8a1d6b8b2324cc8,0x111001020011,[.raw 2 0x357dff5 27 0x135020b040f3e0a3905310a2f0f2e0a2c4624021f0c1a10184115]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15578.length) := [(0x46723cece32cbdb54,11,15),(0x2c0fb80ad209e007c,11,26),(0x35d9cfc7fd3435c7c,11,33),(0x1753b73fce7d6f04,14,14),(0x17116f5e7a72588bc,14,43),(0x1485c0ca04c11cbb6,14,47),(0x65f2c60631bd85a2,14,57),(0xac31dbc89dbdfb76,16,62),(0x1b20e09128df260b0,17,34),(0x304a92c3d33be76c8,17,36),(0x2757c86f94064d1ba,18,46),(0x4061f9306f5b47a9a,18,47),(0x29260a6b50bd858ae,18,53),(0xc1ff2ddbf7f72d2c,19,34),(0x598debd6aaaad724,19,47),(0x1b13148d5856e9bdc,19,58),(0xbc5f58367735d7e4,20,34),(0xbd1c5fc38583c78c,20,59),(0x17a8b001018507cf4,23,47),(0x94827890b1ef3910,24,24),(0x71d1903b543d99a2,24,44),(0x13a4ecfa8643705da,24,49),(0x7e79109290604cb4a,24,50),(0x1e99a85204d62116e,24,59),(0x38f68759c19e6070,24,62),(0x173b4623e444b4e4,26,33),(0x60249613250d9eec,26,36),(0xcbc0055df2cbb060,26,46),(0xf217c4f21875688e,26,50),(0x9b7801265e901d4a,27,47),(0x2545d0c4697bebf2,28,57),(0x318d77bd3547d0d8,29,29),(0x15e96b9fe36df7a20,29,34),(0x1fc2fe4a0917e2590,29,49),(0x4e2fb8a77bae0bbfa,29,50),(0x19cb3e86c0b21a01e,29,53),(0x38f68759c19e6070,29,54),(0x1649c88da8badc500,29,58),(0x5e6d048799f460d2,31,47),(0x15e5151eca7f37dde,31,53),(0x12d5e48e7c1d1d6d8,33,36),(0x15171c5103c9d18ba,33,46),(0xbbfae3fe10aacb62,33,49),(0x135a97c3690df1d62,33,61),(0xb61ffd166f920870,34,39),(0x2210ecab8e3eb4d1a,36,46),(0x5829cf5e56ad0cd,39,39),(0x2e7cfc8ec20f4cd8,39,62),(0x47f25ee011a0cb04,40,59),(0x12f337763795ff845,43,43),(0x203d5ef1fe66a678,46,46),(0x203b6b183838eaa7,46,49),(0x5702b165afe834806,47,50),(0xa9618068491c1d93,47,54),(0x1785ae012945f1b48,47,57),(0xdb5daa88bca01417b,47,61),(0x8b1fe85711446de3,49,52),(0x17d84fadb513618ea,49,54),(0x7acf59dccf6da38f,51,59),(0xdd805e827ee9e4a5f,52,52),(0x38696640a66bbb9f4,53,57),(0x79b5853863237ef9,53,61),(0x1dd22ae78e0969278,54,54),(0x1e6b719a7b3c31be4,57,60),(0x281c0d0e83ae13fa1,59,59),(0x1134b56f19c100cb8,61,61),(0x9d32a190c01246170,61,62)]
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
theorem conclusion : AffineWireTree.Solves t15578 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15578

namespace W113Vega13.C00.N15579
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15579
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15579.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,57043,0x110101020001,[.raw 2 0x35ddffd 21 0x13602053d0535052f041a041802100a030a010f11]⟩,⟨2,0x3cf65,0x120101010001,[.raw 2 0x37dddfd 21 0x13602053d0535052f02180416021402100a030f11]⟩,⟨2,0x1b35b,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,0x1e7f8,0x1001102111000,[.raw 2 0x1f5f57f 8 0x138020304012d02]⟩,⟨2,19512,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020138020304]⟩,⟨2,21918,0x1101210001,[.raw 2 0x3f5ddfd 16 0x1390133013206012f0222020c020308]⟩,⟨2,0x19bc7,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013802]⟩,⟨2,64347,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,0x18b43,0x1001020111001,[.raw 2 0x1f7f57d 28 0x1340208812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,26327,0x1001010121110,[.raw 2 0x1f77757 21 0x53d0535052f041a041802100a030a010f11013602]⟩,⟨2,23486,0x1001101210001,[.raw 2 0x1f5ddfd 29 0xf3a053905380a320a24021d02180217021402121915012f0222020306]⟩,⟨2,13976,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013302]⟩,⟨2,80716,0x1020110101100,[.raw 2 0x1fd775f 8 0x137020135020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15579.length) := [(8834,0,0),(18615,0,1),(18167,0,2),(18630,0,3),(17084,0,4),(18906,0,5),(18864,0,6),(18490,0,7),(18168,0,8),(18648,0,9),(18711,0,10),(18388,0,11),(19025,0,12),(0xd6add,0,60),(8100,1,1),(17436,1,2),(18351,1,3),(17491,1,4),(18556,1,5),(17966,1,6),(19447,1,7),(18983,1,8),(18153,1,9),(20106,1,10),(18541,1,11),(17288,1,12),(0x6f434,1,18),(0x5e17a,1,24),(8928,2,2),(18057,2,3),(17458,2,4),(18625,2,5),(18469,2,6),(18859,2,7),(18654,2,8),(18866,2,9),(19182,2,10),(17970,2,11),(17628,2,12),(0x152c89,2,36),(9298,3,3),(18375,3,4),(18175,3,5),(18577,3,6),(18216,3,7),(18152,3,8),(18296,3,9),(18493,3,10),(18047,3,11),(18449,3,12),(0x3224ec,3,36),(0x10ac54,3,46),(0x20de26,3,52),(0xa2466,3,57),(7633,4,4),(19596,4,5),(19235,4,6),(19421,4,7),(18404,4,8),(19658,4,9),(19899,4,10),(17847,4,11),(18030,4,12),(9038,5,5),(17851,5,6),(18118,5,7),(18261,5,8),(17895,5,9),(17720,5,10),(18752,5,11),(18302,5,12),(8910,6,6),(18278,6,7),(18629,6,8),(17467,6,9),(18524,6,10),(18796,6,11),(18424,6,12),(8620,7,7),(18067,7,8),(17895,7,9),(17361,7,10),(18225,7,11),(19525,7,12),(9122,8,8),(18816,8,9),(17856,8,10),(17920,8,11),(18380,8,12),(8597,9,9),(18270,9,10),(18925,9,11),(18916,9,12),(8342,10,10),(18218,10,11),(18916,10,12),(8872,11,11),(18414,11,12),(0x86681,11,24),(0x109705,11,26),(0x100c21,11,34),(0x1ff98a,11,50),(0x24bd79,11,53),(8267,12,12),(26306,16,50),(0xdd06b,18,34),(0x9a48b,18,46),(0x9a871,18,47),(0x1d833,18,53),(0x36182,18,57),(0x3613a,18,59),(0x6a8ce,18,61),(42875,19,57),(2300,20,39),(58101,22,36),(316,22,39),(12057,24,29),(0x88365,24,34),(94872,24,46),(54476,24,47),(0x44464,24,49),(0xad07d,24,50),(0x3d4ff,24,61),(21930,26,57),(6231,26,60),(53129,27,47),(0x1bb7c,29,34),(0x6c0bc,29,47),(0x9c315,29,50),(0x4455a,29,51),(37038,29,53),(0x4cecd,29,54),(0x4cee7,29,58),(0x1996e,29,59),(0x1ef03,29,61),(80464,31,46),(0x854d6,31,47),(49535,32,36),(0xefea4,34,36),(96190,34,39),(0x9d3b9,34,46),(0x6c6a0,34,49),(0x39816,36,47),(0xb3344,36,53),(0x188717,36,59),(0xfca05,36,61),(1173,39,39),(1311,39,47),(31414,39,55),(4519,39,61),(83236,43,43),(0x65285,43,57),(0x50984,45,60),(0x5e9ce,46,48),(0x23a51,46,59),(21014,47,50),(0x6ec72,49,60),(0x96a0c,52,52),(0x820e7,52,59),(0x98eb2,53,57),(0x55c7c,57,58),(0x55004,59,59),(83809,60,60),(0x5cf05,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(291,![3,39,25,2,40,-14,-5,-28,-6,-15,-36,6,27]),(519,![13,8,3,6,13,-10,5,17,-5,18,-18,5,-40]),(765,![14,-34,8,7,32,-18,-34,12,25,-40,19,34,-10]),(110,![40,-2,-33,24,3,0,13,1,-33,-15,2,3,13]),(338,![10,-9,-10,-40,7,36,-20,3,-14,3,-19,14,1])]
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
theorem conclusion : AffineWireTree.Solves t15579 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15579

namespace W113Vega13.C00.N15582
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15582
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15582.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,34063,0x1102111000,[.raw 2 0x3f5f57f 8 0x13302012d020c04]⟩,⟨2,44621,0x1001102111100,[.raw 2 0x1f5f55f 19 0x53b053a0221021802140211020e0a0f013d02]⟩,⟨2,69866,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013d02]⟩,⟨2,0x3a691,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,7316,0x110101001112,[.raw 2 0x35ddf57 6 0x13002013902]⟩,⟨2,0x34a34,0x1101210001,[.raw 2 0x3f5ddfd 16 0x1390133013206012f0222020c020308]⟩,⟨2,21493,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013802]⟩,⟨2,57072,0x1110012001111,[.raw 2 0x15f7f55 12 0x12d020c020306013c020904]⟩,⟨2,9593,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,55433,0x1111012001111,[.raw 2 0x1577f55 15 0x193401270a210c0e0a031e0b013c02]⟩,⟨2,4429,0x1011012001111,[.raw 2 0x1d77f55 29 0xa3b05350530052e052b021f021a04180416080e0a031417013c020b04]⟩,⟨2,12618,0x1020110101100,[.raw 2 0x1fd775f 8 0x137020135020b04]⟩,⟨2,0x2c202,0x121001010011,[.raw 2 0x377ddf5 8 0x135020b04013702]⟩,⟨2,47904,0x1110010201111,[.raw 2 0x15f7f55 12 0x13e0223020c06013c020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15582.length) := [(3973,0,0),(5685,0,1),(4886,0,2),(6541,0,3),(6602,0,4),(6166,0,5),(7293,0,6),(7673,0,7),(5247,0,8),(6135,0,9),(6421,0,10),(6408,0,11),(7456,0,12),(3824,1,1),(7651,1,2),(6404,1,3),(6012,1,4),(6369,1,5),(5929,1,6),(6534,1,7),(7007,1,8),(6854,1,9),(7302,1,10),(6268,1,11),(5331,1,12),(76146,1,14),(0x23a97,1,22),(20566,1,47),(0xecdc2,1,54),(4227,2,2),(6487,2,3),(5529,2,4),(6416,2,5),(6857,2,6),(5772,2,7),(7642,2,8),(6682,2,9),(7003,2,10),(5762,2,11),(5919,2,12),(0xdd9bf,2,46),(3124,3,3),(6902,3,4),(6740,3,5),(6283,3,6),(6409,3,7),(6807,3,8),(6547,3,9),(6428,3,10),(0xa25a5,3,11),(0x7de9e,3,12),(0x7fc14,3,14),(0x10d8b1,3,29),(0x227165,3,34),(0x3081fd,3,46),(0xf4ddf,3,47),(0x4321e1,3,57),(3844,4,4),(6904,4,5),(5525,4,6),(7177,4,7),(6219,4,8),(6486,4,9),(6581,4,10),(7272,4,11),(5750,4,12),(3511,5,5),(5847,5,6),(6536,5,7),(6909,5,8),(6419,5,9),(6689,5,10),(6762,5,11),(5981,5,12),(4106,6,6),(6534,6,7),(7164,6,8),(5859,6,9),(6054,6,10),(5676,6,11),(7839,6,12),(3294,7,7),(5664,7,8),(7198,7,9),(6242,7,10),(7093,7,11),(6949,7,12),(3303,8,8),(6666,8,9),(6378,8,10),(6516,8,11),(7623,8,12),(3292,9,9),(7069,9,10),(6600,9,11),(5443,9,12),(0xf10cd,9,26),(0xe479f,9,46),(0x1be222,9,60),(0x2d429c,9,61),(3424,10,10),(6790,10,11),(6329,10,12),(3398,11,11),(5350,11,12),(40413,11,26),(0x189db4,11,34),(0x27490,11,52),(0x142f0a,11,53),(0x7f483,11,62),(3200,12,12),(0x2a4cf1,12,47),(62533,14,29),(9015,14,59),(48552,14,62),(0x2a643,17,46),(55350,17,62),(0x43c54,18,53),(0x493b3,18,60),(0x18744,22,61),(27397,24,33),(0x22e06,24,34),(0x46ab9,24,46),(0x490eb,24,50),(0x664d6,24,53),(0x4fa6e,24,61),(26770,26,34),(0x1bf95,26,46),(0x3c747,26,57),(0xda228,29,47),(0x26be9,29,53),(0x85121,29,54),(0x15647a,29,58),(2930,33,39),(34978,34,34),(0x3e579,34,46),(0x4fc6b,34,47),(56198,34,52),(0x16183a,34,62),(47559,39,60),(4828,46,47),(0x624c4,46,48),(0x173931,46,62),(0x17aadc,47,62),(0x55c9d,50,60),(0x1ee6c1,50,62),(0x5c48d,52,53),(0x1c08e,52,61),(0x2e6ab,53,57),(0xfe408,53,61),(0x1457c5,54,60),(0x49454,54,62),(91029,57,61),(53417,58,61),(0x21b5e,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(136,![10,-17,17,-12,3,-1,-15,0,40,-23,-11,12,-6]),(629,![10,20,6,1,25,9,-3,-20,-39,34,-17,35,40]),(0x21510,![3,-2,-4,0,0,0,1,2,-2,-1,0,-1,2]),(1268,![34,-25,-40,-1,0,0,11,17,-18,-15,-2,-5,18]),(829,![25,7,-14,3,17,-31,23,-8,7,38,-9,-3,-40]),(4104,![1,1,-2,40,-1,3,-7,5,-2,0,2,3,-4]),(733,![5,5,-25,6,38,13,-40,11,-29,21,3,32,-20]),(731,![40,-32,-26,-3,20,-18,33,12,-15,2,-36,9,35]),(267,![40,6,9,-7,13,-13,1,-32,35,26,-13,-3,-37]),(1136,![7,5,25,-4,0,0,-23,-11,10,12,1,19,40]),(1244,![24,40,8,-12,-24,-26,11,16,-39,30,17,-11,1])]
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
theorem conclusion : AffineWireTree.Solves t15582 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15582

namespace W113Vega13.C00.N15583
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15583
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15583.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x775504e2ed0ace80,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013d02]⟩,⟨2,0x289f448e1dd9fe06,0x1001102111100,[.raw 2 0x1f5f55f 25 0x53e053b053a0530052b042106180215021406111915013d02]⟩,⟨2,0xcf2f333163ffb736,0x120101010001,[.raw 2 0x37dddfd 21 0x13602053e0535052f0218041604100a090a030f11]⟩,⟨2,0x58b08e8297d0618,0x1001120110100,[.raw 2 0x1f5f5df 32 0x1e3e193c3c393c321e2f012a161d0a1a44180c100a0f0a0e018c19013d020304]⟩,⟨2,0x7b709614c069a2d8,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,0x69dbd807e8b835e,0x110101001112,[.raw 2 0x35ddf57 6 0x13002013902]⟩,⟨2,0x1a97d7fca438660e,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13802012d020304]⟩,⟨2,0xab2d6f7d0201eec,0x1001102111000,[.raw 2 0x1f5f57f 32 0x4b3e413b23301e2e232b01270c1d081a1e180e1404131812280301af1b012d02]⟩,⟨2,0x370c0278e38c42f8,0x1101210001,[.raw 2 0x3f5ddfd 16 0x1390133013206012f0222020c020308]⟩,⟨2,0x3e902b725dd8b2a0,0x110021000011,[.raw 2 0x35fdff5 22 0x13d02012a01290128012701261421141a461801af11]⟩,⟨2,0x41fcb1dc5b78ffa,0x110101021110,[.raw 2 0x35ddf57 19 0x53e052f0421021d021802100a030a0f013902]⟩,⟨2,0x13f4066fdc446ad8,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,0x1f6cfebd6ad4983a,0x1001010120001,[.raw 2 0x1f777fd 19 0x13902053e052f0421021d021802100a030a0f]⟩,⟨2,0x27c76113306fa002,0x110012000111,[.raw 2 0x35f7fd5 32 0x12d024b3e413b23301e2e232b01270c1d081a1e180e1404131812280301af1b]⟩,⟨2,0x84b434558a904a0,0x1011010201111,[.raw 2 0x1d77f55 24 0x12a01290128012701261421141a461601af11013c020b04]⟩,⟨2,0x19b5a1ebd7076e9c,0x1021010101110,[.raw 2 0x1f77757 21 0x53e0535052f0218041604100a090a030f11013602]⟩,⟨2,0x363ecd64b8793c4a,0x1011010200111,[.raw 2 0x1d77fd5 32 0x233e693973356932232f052a4622121a1c184a161c10120f0e0e02ac1b013102]⟩,⟨2,0x3573ffb2691547c,0x1102111100,[.raw 2 0x3f5f55f 10 0x133020204013d020c04]⟩,⟨2,0x17cec441ea9d3d12,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013802]⟩,⟨2,0x3ef4cad5542c21d0,0x1020110101100,[.raw 2 0x1fd775f 8 0x137020135020b04]⟩,⟨2,0x15f4deb9c26afa8a,0x21001010011,[.raw 2 0x3f7ddf5 8 0x135020137020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15583.length) := [(0x5089f8c30b9cc9b6,3,40),(0x20f04aa787eaac24,9,39),(0x4d6cd125eb290c88,11,15),(0xc54c9416ada14928,11,26),(0x32e5ad75251a03c8,11,33),(0xa2bfb89e821eaaf0,12,16),(0x2fa9d36ea4f289e9c,12,26),(0x12695534cafa9205c,12,33),(0x1766a020cbdfb09c,13,29),(0xac3a5a75a9c7578,14,14),(0x39f9f6e63d5d2e58,14,16),(0xf78bea0c96f26a5a,14,61),(0x4d809aeb650f48e4,16,17),(0x49732aba2a6e3338,16,22),(0x888bb7ec974a158c,16,24),(0xa0b8ef8d41634a26,16,50),(0x141ff80029908c100,17,34),(0x50c3fcecdb25f4ac,18,26),(0x3ef12adc918f5cf0,18,34),(0x105d9d9c8851b01fe,18,46),(0x1608df49c19777196,18,47),(0xba2e5f443776f3c2,18,49),(0x447e0aabe989000a,18,53),(0x5829ebe00ff543a,18,61),(0x29ec45eca37c99698,18,62),(0x3a65a753c3bdfd4,20,20),(0x51a4634e64a3fa0,20,22),(0x7ccf79975b52dec,20,39),(0x7fac5d40adcca48a,20,60),(0x70abb15e5214bb0c,20,62),(0x3cd19e99dd705944,22,22),(0x1957654d51594de,22,39),(0x252895b7769d410,22,42),(0x970255d5ffc398b6,22,61),(0x154385d7661194d4,24,29),(0x1c5f7bcd690796c,24,32),(0x4976dd10417604a0,24,33),(0xedde4dc6281a044c,24,34),(0xaf60b9110b4b2b62,24,46),(0xcd9ebb86769f0e96,24,50),(0x274d9889feec95cc2,24,60),(0xc4b7023690ce4358,26,34),(0x3befe178613c1e50,26,52),(0x4eae64607b0afacc,27,61),(0x6b37100c71f4ad46,27,62),(0x4a308dc5711038b4,29,29),(0x43156ef9efaf2944,29,33),(0x18feae13938f4e8ee,29,44),(0x17bcd812bf4f2ad5a,29,52),(0x9db7110e953baa88,29,53),(0x3befe178613c1e50,29,54),(0x702c11cb1da68c5e,29,57),(0x44e0dad1ca9cea4a0,32,36),(0xba3c6d724124463c,33,36),(0xd8ef27282666ab1e,33,48),(0x30438ac724174438,34,39),(0x1fa8ad50bb870ccc,34,40),(0xda151ea38e63778,34,42),(0x5fe6358d6860308,38,50),(0xb167ebd134001ee,39,50),(0xbfcc6b1ad0c0610,40,61),(0x34b2f1681394d7a3,43,43),(0x4e371cfaa7ce15c3,43,60),(0xd28322551835648f,43,61),(0x1cc640b14fb03080c,43,62),(0x294fd03abc9b4683a,51,61),(0x456ac450d8e487bbd,52,52),(0x193b4c6a848cde03c,61,61)]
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
theorem conclusion : AffineWireTree.Solves t15583 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15583

namespace W113Vega13.C00.N15584
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15584
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15584.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x15ba70a14f78948,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13802012d020304]⟩,⟨2,0x2cc06ed28c251ec,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13d02012d02]⟩,⟨2,0x9e1bb64ee3f018,0x1001102111000,[.raw 2 0x1f5f57f 8 0x138020304012d02]⟩,⟨2,0xe8fe484d06c,0x1102111000,[.raw 2 0x3f5f57f 8 0x13302012d020c04]⟩,⟨2,0x597cd676279b07e,0x120101010001,[.raw 2 0x37dddfd 14 0x13602013d012f012b022202030a]⟩,⟨2,0x1b09bde97cb094,0x120101011001,[.raw 2 0x37ddd7d 14 0x136020304013d012f012b022208]⟩,⟨2,0x2291525915b2cdc,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,0x12eb0acc218c286,0x110101000211,[.raw 2 0x35ddff5 10 0x13202013d0134012f06]⟩,⟨2,0x3860fff29d2b13c,0x1101210001,[.raw 2 0x3f5ddfd 16 0x1390133013206012f0222020c020308]⟩,⟨2,0x322da57509d2604,0x1001010121100,[.raw 2 0x1f7775f 12 0x13d0134012f060136020104]⟩,⟨2,0x1f75932d94823e,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,0x17c672e5346490a,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020138020304]⟩,⟨2,0xbcb3ff6c213138,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013802]⟩,⟨2,0x142d5068770046a,0x1011010200111,[.raw 2 0x1d77fd5 26 0x233d463937352332232f032a081a24160e10080f019115013102]⟩,⟨2,0x9b88ccf3c18888,0x111001020011,[.raw 2 0x357dff5 14 0x135020b04013d0134012f022408]⟩,⟨2,0x1ad660d635325c6,0x1020110101100,[.raw 2 0x1fd775f 8 0x137020135020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15584.length) := [(0xdb7058ae63fd744,3,31),(0x661c30f097048b8,11,15),(0x1568a259a6de61e0,11,16),(0x245f08b61cb1d4c,11,24),(0xdc0cb0942bc34e8,11,26),(0xce355f9339e19bc,11,29),(0x2e980aea86478348,11,61),(0xc9c52414a602c24,12,26),(0x1d74a5818a2bb70,13,18),(0x3f40a545ce528,14,16),(0x74dd4fce5db6c,14,39),(0x3af83fd1ca5f618,16,46),(0x703858521ce8890,16,61),(0x65ee7bf274df48,17,24),(0x26ec41d52a49bc,18,39),(0x3af83fd1ca5f618,18,46),(0xa2f78d49bfb7a76,18,47),(0x6713bf28640bf38,18,49),(0x49c61e35aca6b2,18,52),(0x5c1bfc9ac15b0e2,18,53),(0x98eeb6df7e2ad5e,18,58),(0x3ea0b1b05977d5e,18,59),(0x3669001e8cee9e0,18,60),(0x7f9831120d2908c,20,34),(0x3a035f962c6c82,20,39),(0x26c11895d9c87a2,20,47),(0x53dac2f2921de9a,20,60),(0xbea6e8a764ec4c,22,22),(0xc639fb46a61718,22,31),(0x8a9a34ca1a18e,22,39),(0x1e558a6b0c19f80,22,43),(0xf27ce5d4c6ded0,22,52),(0x1eb07339f0aca0,22,57),(0x3af83fd1ca5f618,24,46),(0x990f6b42ab2e26e,24,47),(0x5fbb8abc64eda82,24,49),(0x14823d752fa079e,24,58),(0x7f5e6d23ca7955c,24,60),(0x5ec50e139cb3f06,24,61),(0x12efe86cc568868,26,34),(0x2a3cc0da4cd958c,26,57),(0x2db782c47c19598,27,34),(0x89ebd35eaf6a322,27,47),(0x310d19d551e6f04,27,60),(0x27a47bad245b6d0,28,57),(0x1e8eb2d8e66aa80,29,33),(0x3a0f18540a6ca4c,29,46),(0xa095f03d6519dce,29,49),(0x9f01792c622e204,29,53),(0xe9277dbff2bcc,29,54),(0x4ef2a7fb34aea56,29,57),(0x6bdb86292009d3c,29,58),(0x950a1da4ccaf608,31,47),(0x4e3fffa73437b4a,31,52),(0x3af83fd1ca5f618,31,54),(0xf98b82a16b21f6,31,59),(0x116a50df7b0fd4f4,32,36),(0x741312f6eb6d46c,33,36),(0x240c567d77131fc,33,52),(0x1e4ca7146f0da4,34,38),(0x1e3c4dfb83088f8,34,39),(0x125600c34416e8,34,42),(0x32d5f78542f2f40,36,46),(0x102b759bc03fa1ee,36,47),(0xb37ba5ecbbac3fa,36,53),(0x20c40fa946a881d8,36,59),(0xa116ecf9fae9a9,39,43),(0x426d5150d9646,40,57),(0x23d565b481ad5a,42,57),(0x4a7bf9cab71bfbb,43,43),(0x4a7099602f59275,43,60),(0x16ed4a5c7560ff16,52,52),(0x4a6a1110468420d,57,57)]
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
theorem conclusion : AffineWireTree.Solves t15584 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15584

namespace W113Vega13.C00.N15587
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15587
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15587.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xdf95fcd89fa61bc,0x1000100121100,[.raw 2 0x1fdf75f 15 0x1380205341e2f01280c1d0a1a1e0b]⟩,⟨2,0x4f8c5e8b9ac7744,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13802012d020904]⟩,⟨2,0x512d5269a780f74,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13802012b020b04]⟩,⟨2,0x78dd9a9d3986dec,0x1001102111000,[.raw 2 0x1f5f57f 29 0x2838143605353c33192e232b0a25021902180413081204116919012d02]⟩,⟨2,0x8d546ab8f5b8dc0,0x110101000211,[.raw 2 0x35ddff5 12 0x1320201380134012f020908]⟩,⟨2,0x7e97f67994c83d4,0x1001010101120,[.raw 2 0x1f7775f 10 0x1360201350224020b06]⟩,⟨2,0x16933090b9ff00,0x1001010111200,[.raw 2 0x1f7757f 12 0x1380134012f020908013202]⟩,⟨2,0x3e45ec934a3b446,0x110101012001,[.raw 2 0x35dddfd 10 0x1370134013206013602]⟩,⟨2,0x4723dbe48e1b204,0x1001010102110,[.raw 2 0x1f777d7 10 0x1360201370134013206]⟩,⟨2,0xd6a8dd643def0,0x110101002110,[.raw 2 0x35ddfd7 10 0x1370136013206013402]⟩,⟨2,0x86760e797ba17f0,0x1102111000,[.raw 2 0x3f5f57f 8 0x13302012d020c04]⟩,⟨2,0xfd6279658c14c,0x110101010021,[.raw 2 0x35dddfd 10 0x1350224020b06013602]⟩,⟨2,0x30e61ea94b125ac,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013802]⟩,⟨2,0x2028c4854caa784,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,0xafcbf03b4d4480,0x110101020011,[.raw 2 0x35ddff5 16 0x1350224020b0601380134012f020908]⟩,⟨2,0x268170d72e31f5c,0x121101011001,[.raw 2 0x375dd7d 18 0x137013401320209080138012f012b022208]⟩,⟨2,0x23a9a1ed9f4f462,0x110101210001,[.raw 2 0x35dddfd 16 0x13701340132012c012b02220c013602]⟩,⟨2,0x6604044c5a53c80,0x110012000111,[.raw 2 0x35f7fd5 29 0x12d022838143605353c33192e232b0a25021902180413081204116919]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15587.length) := [(0x2d088900c1627b88,11,13),(0xceb80d97764fce8,11,19),(0xc4c91bd9e0c2da8,11,33),(0xf95d675fba0798,12,13),(0x29a90c04fa0863e8,12,14),(0x5b5cee1dce820b8,13,29),(0xaf30367ecf7ef90,13,46),(0x24b0d75b32fd98c,13,52),(0x1c2999a8b55bc434,13,54),(0x48ccfb0d3b74d08,14,14),(0x163bff6967ec5280,16,47),(0x250b48496b87feec,16,52),(0x18239f5295322bf8,16,53),(0x20f4f590df6adabc,16,56),(0xedcdfebbc3c8188,17,56),(0x7bc8b5a7f4547270,18,35),(0x6789c4c94b77040,18,46),(0x11b55111180fb9fa,18,49),(0xaeb68d558922354,18,53),(0x1e241054715b3c78,18,55),(0x15920fe48fb3adc8,18,56),(0xa12e4573f1cd7d8,20,34),(0x108e97022dfe9074,20,47),(0x13ca2bd143656f62,20,49),(0x4a1bd84c2c9e078,22,54),(0x5e92ed6e8716d08,23,34),(0xb2a602f8a523a4c,23,55),(0x3b7fecc7e11718e8,24,34),(0x832abcb894d8e98,24,36),(0x1216ad1d5939c64a,24,49),(0x19f2b1a21b1ff95c,24,51),(0x104b3be01f82fa18,25,29),(0x148db39541358834,25,43),(0x7a43cca239ac574,25,52),(0xf203b0ee38be488,25,54),(0x44922a5575cfe4ac,26,34),(0x404627ad63096500,26,36),(0xa729cf96001518,26,43),(0x324e60ac73e9e98,26,46),(0x4125962fd41f288,26,52),(0xc869b7db53dc6b8,27,34),(0xbab97b79d5a63f8,27,36),(0x17c76606c12d4a4,27,42),(0x11b20cab5aa89488,27,47),(0x198ca0dac6265a42,27,49),(0x3d68aae39b23abe8,28,34),(0x2053b0440212c428,28,43),(0x152a1686f7051472,29,49),(0x1519a54479543d50,30,55),(0x385485896ecfb908,31,36),(0x14f5d88283a80b2c,31,52),(0x6167292bdedfd94,31,55),(0x3babbcd3b1d50ad8,32,36),(0x13b9e78b16d40638,33,55),(0x447e436aac14b98,34,38),(0xa339c3e7e71123e,34,39),(0xb53da57d7269a9a,35,54),(0x1b35d5d55b37a6c,36,38),(0x21aa4c9317cc389c,36,45),(0x25dc8af636e1730,38,43),(0x278240bc32c44a,38,54),(0x2d4523ec77e259f,39,54),(0x1443c14ec52991c,39,55),(0x5b8a62d53b0ea2,40,55),(0x215181473c827e0,41,52),(0xd2d3874ff5838c,41,55),(0x296236060f914a2,42,50),(0x1c20248788449a2,42,55),(0x105a47e5f48561b4,43,53),(0x16a04631e73a500a,46,56),(0x93d2927db963af8,52,52),(0x30676a6d7aeaae8b,54,54),(0x4c874303bccd3706,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 84
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t15587 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15587

namespace W113Vega13.C00.N15589
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15589
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15589.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,81022,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020133020c04]⟩,⟨2,0x282a5,0x110101012001,[.raw 2 0x35dddfd 10 0x1370134013206013602]⟩,⟨2,0x20aa1,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,55333,0x110101002110,[.raw 2 0x35ddfd7 10 0x1370136013206013402]⟩,⟨2,44994,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,4911,0x100102111100,[.raw 2 0x37df55f 15 0x137013601340130022c020b012b02]⟩,⟨2,30951,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013102]⟩,⟨2,74606,0x1001010101120,[.raw 2 0x1f7775f 23 0x136020a390f3505320a31052c28240a22061d040d2313]⟩,⟨2,0x25204,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13902013302]⟩,⟨2,0x1b443,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04012d02]⟩,⟨2,77562,0x1011012000011,[.raw 2 0x1d77ff5 15 0x12b020137013601340130022c020b]⟩,⟨2,65633,0x120100111100,[.raw 2 0x37df55f 10 0x1370222020206012b02]⟩,⟨2,2926,0x1100110121100,[.raw 2 0x17d775f 29 0x413905342331052f232c012914240a221e18020d0a0c140b5019013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15589.length) := [(20111,0,0),(39606,0,1),(39267,0,2),(39015,0,3),(39921,0,4),(39402,0,5),(39283,0,6),(39605,0,7),(38919,0,8),(40125,0,9),(39235,0,10),(0x1c2fe,0,11),(39045,0,12),(0x12d4ee,0,46),(0x1aa4a2,0,55),(19379,1,1),(39101,1,2),(39273,1,3),(38719,1,4),(39767,1,5),(39756,1,6),(39939,1,7),(39941,1,8),(39847,1,9),(39809,1,10),(38968,1,11),(39239,1,12),(19827,2,2),(39611,2,3),(39059,2,4),(39597,2,5),(39592,2,6),(39704,2,7),(39728,2,8),(38836,2,9),(39700,2,10),(39656,2,11),(39226,2,12),(19834,3,3),(39003,3,4),(39505,3,5),(39635,3,6),(39567,3,7),(39846,3,8),(39054,3,9),(39740,3,10),(39200,3,11),(39551,3,12),(0x492a3a,3,34),(19431,4,4),(39664,4,5),(39690,4,6),(40043,4,7),(39849,4,8),(39947,4,9),(39810,4,10),(39183,4,11),(38937,4,12),(19653,5,5),(39388,5,6),(39379,5,7),(39209,5,8),(39385,5,9),(39408,5,10),(39579,5,11),(39539,5,12),(19671,6,6),(39332,6,7),(39246,6,8),(39410,6,9),(39375,6,10),(39573,6,11),(39566,6,12),(19462,7,7),(39222,7,8),(39074,7,9),(39046,7,10),(39950,7,11),(39810,7,12),(19577,8,8),(39264,8,9),(39384,8,10),(39403,8,11),(39708,8,12),(20485,9,9),(39068,9,10),(38691,9,11),(40048,9,12),(19612,10,10),(39687,10,11),(39818,10,12),(20321,11,11),(38440,11,12),(0x136a97,11,50),(0x1d8ce2,11,53),(19831,12,12),(0x3a520,12,29),(0x1245b2,12,49),(0x2ace27,12,54),(0x309b1,14,29),(0xf3a9e,14,36),(24171,14,50),(63944,16,34),(88139,22,29),(0x52257,22,34),(43410,22,47),(66265,24,24),(0x1bfed,24,29),(0xa4740,24,34),(0x152af5,24,36),(2776,24,39),(0x1073d8,24,47),(0x6a446,24,50),(0x8068e,24,54),(91514,24,55),(0x40c10,26,34),(0x1ee25,27,34),(2389,29,42),(0xaeb8a,29,44),(0x22e73,29,50),(0x664ac,29,57),(0x9084f,30,34),(0xa493e,31,34),(0x3354b,31,46),(0xab3c9,31,47),(65930,31,55),(0x3c26c,33,34),(0xe51db,34,34),(0x25b2c9,34,44),(0xd99d1,34,51),(0x171d21,34,54),(0x3b8f0,36,36),(0x1ab840,36,43),(0x558ffa,36,50),(0x394812,36,52),(0x22bc4e,36,53),(0x24b312,36,55),(0xaad3d,36,57),(8821,42,55),(0x6e7e9,43,52),(0x8a93b,43,56),(62577,44,49),(0x46a9a,44,54),(0x91619,44,55),(88911,45,55),(0x8c975,46,49),(0x727aa,46,51),(0xbe0e2,46,54),(57125,47,47),(0x222d50,47,50),(0x9328a,47,53),(0x10bc97,47,54),(0x20bfb,47,57),(0x1b8568,51,55),(0xaefd3,52,52),(0x460c8,52,56),(0x42928,52,57),(24766,53,54),(0x132ee2,53,56),(0x35b34,53,57),(0x1a3af,56,57),(0xb183a,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(816,![6,-38,-13,-11,-40,13,13,31,22,9,22,-16,-22]),(41441,![2,1,-2,-1,2,-1,-1,2,0,-4,1,-3,0]),(240,![31,-15,-5,-10,-5,17,17,-33,40,-19,-21,5,30]),(13841,![4,0,-1,-2,1,0,0,1,-2,1,-1,3,-2]),(689,![40,-1,-8,-24,11,-1,-1,5,-15,12,-6,30,-23]),(954,![8,7,-16,-8,5,-1,-1,-5,-2,40,-5,-28,16])]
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
theorem conclusion : AffineWireTree.Solves t15589 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15589

namespace W113Vega13.C00.N15590
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15590
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15590.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x24b1abebebefeb5155959dc,0x110101012001,[.raw 2 0x35dddfd 10 0x1370134013206013602]⟩,⟨2,0x23e92e7d199689d569bb544,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04012d02]⟩,⟨2,0x343d867b72a4800ffaeebc,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,0x1a054b0681003fbac053450,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,0xedecf0745bd628f16cca54,0x110101002110,[.raw 2 0x35ddfd7 10 0x1370136013206013402]⟩,⟨2,0x13783a16141eedd1e552fcc,0x1001010101120,[.raw 2 0x1f7775f 10 0x1360201350224020b06]⟩,⟨2,0xe3281389e732f59d764d4,0x110101010021,[.raw 2 0x35dddfd 10 0x1350224020b06013602]⟩,⟨2,0x6f0dd13cf7849e07b2f66a,0x120100111100,[.raw 2 0x37df55f 10 0x1370222020206012b02]⟩,⟨2,0x1e3381956d429f642d05b4,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020133020c04]⟩,⟨2,0x445089a50dd250fb967036,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013302]⟩,⟨2,0x3671f115258f01fdd6d61a,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013102]⟩,⟨2,0x4ecee33a30d99e6075e410,0x110012001111,[.raw 2 0x35f7f55 12 0x1340130012f060139020c04]⟩,⟨2,0x5b5f232237bfcb5bad10b4,0x1110010201111,[.raw 2 0x15f7f55 19 0x13601340130012e022d0422020c020f013902]⟩,⟨2,0x1121b7bd99cbc92cddf3eaa,0x1011012000011,[.raw 2 0x1d77ff5 15 0x12b020137013601340130022c020b]⟩,⟨2,0x2aa5735d0c13a162e651f4,0x1100110101120,[.raw 2 0x17d775f 10 0x1360224020b06013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15590.length) := [(0xbaf8ce6c125f197b43fd6,3,46),(0x27232c9477621337c554b24,11,14),(0x1093e80b4710202a45f9a8c,11,22),(0x2d366fb6af5b05d10ac6690,11,24),(0x98be924f539df54fb777ebc,11,26),(0x823867afbec951e038b06c,11,32),(0x1ff7ae35cf79b89cb63f1ba,11,46),(0x12eab53e85754f80839f6714,11,53),(0x2ad742d401f342e7a6246330,12,54),(0xe79bb8cb1d48d8641c0da4,14,14),(0x1c3fa5b2c274d064efb59b8,14,29),(0x7d3cf0d4b00fa1bf57f0710,14,36),(0x4b0c783b88dd53d829e3820,17,34),(0x2ae551e8c44df769481c614,18,34),(0x56e1a7b6095886a13581e66,18,46),(0x7e4aae01b0116555e33114,18,52),(0x215e4bfccc629bc8706682,18,53),(0x323cab2f565c44644685ddc,18,55),(0x511c650f24266be94067c34,18,57),(0x22260803093725cf091dbbe,21,55),(0x2c666bdd141f3753cd7a7bc,22,34),(0x3718d14c00d6ec2e39f97c0,22,36),(0x18a05548d8a757bf5c8b96c,23,34),(0x26ef9070fbf1f28e7560a0,24,27),(0x7b81019a559c72f56e0bc3c,24,34),(0x97e46f7eec3473746946c94,24,36),(0x6bb9668fac0efeefd0850,24,42),(0x7edfd6a5d9cf263cb37d768,24,47),(0x14a5e25def7dc3d6ea8b01e,24,50),(0x1cc663581c311ae814900c6,24,54),(0x17ebd3c4469d9dadfb1ff1a,24,56),(0x853155a2cc7ccb02fc16ce8,26,34),(0x1a850e7cd532130bc411c64,27,34),(0x19d09aece0e19a585d64788,27,36),(0x13b2039902baee079deec52,27,47),(0x1ab94faf57dc217e1dd974c,29,35),(0x4bc2a706c1b6eecadd6de4,29,43),(0x76d331d49df1252a550e2f2,29,44),(0x11b372232e0136e81c2da5e,29,45),(0x5cd71d56b8583ac1aff53de,29,47),(0x13f900faa3969745a4cd7ee,29,50),(0x1bf4935470db456b568c82,29,57),(0x140b9f9e6b002d19041aa50,31,34),(0x9ccbd65b3d836ab1f4b98e,31,46),(0x25efc1410a7841117ce95f2,31,47),(0x4a747af227d9afe09f156b4,31,55),(0x9ce035accbd2bbd93a93b84,32,36),(0x17843a71074f1c7a1034744,32,55),(0x13e9e0ea90d5f4e204736d0,34,39),(0xd49741f98d75e044ecbd1c0,34,48),(0xaccaaaff7c99221df033316,34,51),(0x14b3c520d216bb15cff3c0dc,34,54),(0x363ed48000654702d840c8,36,38),(0x127e5524ac15a1ff5bf4d4b8,36,50),(0x681ee1a481e46ddc112b18c,36,53),(0x140eaddc87293a8bd4777aac,36,55),(0x97eb66df1b52f55f4a2ba,40,55),(0x2cc4b5e3739de935a6744b,42,55),(0x12dddddb8d1a6c2b5ac9917,43,52),(0xae70d6151b322f260ee3d9e,43,56),(0x71781331d38a2d7c748ae9e,44,54),(0x3097ef824dde64ecc08688f,44,55),(0x15666e8e54070c66d2ff50,45,55),(0x210c29838063114e7b265d2,46,46),(0x1f2d7aae895f91d38a94fd1,46,48),(0x80e22cc9f32325867f9e98,46,52),(0x116c890600b4b8fb9365c444,46,54),(0xf84a01bae06ebcfb16f72d9,47,50),(0xb0de7da79c3222c02439555,47,54),(0x1a9f768f3580cd54f69158f,50,50),(0x15e30cbeb1d237ceaba0533,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x3c4ee4b4def2d7431b220c0,![4,-1,-2,-1,1,0,0,0,0,-1,1,2,1]),(0x1b8ef989761cf4f90f240,![11,34,13,25,40,-27,-19,-13,-15,-3,-22,25,17]),(0x23d7d69c3e21df1276060,![15,1,-15,8,2,-13,-10,40,-15,-18,16,-2,-11]),(0x5e7c3641818ea28316778,![8,-2,35,-9,-20,4,-5,0,0,-14,9,40,-17]),(0x2bb04135a268bb0db23d8,![35,14,0,-40,4,-32,22,-2,34,-14,0,-8,11])]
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
theorem conclusion : AffineWireTree.Solves t15590 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15590

namespace W113Vega13.C00.N15593
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15593
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15593.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1d7cb,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,15941,0x100102111100,[.raw 2 0x37df55f 10 0x1380136012c06012b02]⟩,⟨2,0x287ce,0x110101012001,[.raw 2 0x35dddfd 6 0x13802013602]⟩,⟨2,71790,0x1001010101120,[.raw 2 0x1f7775f 10 0x1360201350224020b06]⟩,⟨2,51259,0x110101010021,[.raw 2 0x35dddfd 10 0x1350224020b06013602]⟩,⟨2,19678,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,0x2e06f,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04012d02]⟩,⟨2,0x1cc0b,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020133020c04]⟩,⟨2,0x20684,0x1000110121100,[.raw 2 0x1fd775f 12 0x1390134012c060135020b04]⟩,⟨2,16516,0x1011010200111,[.raw 2 0x1d77fd5 25 0x53705350532052b1422021802160215020f020e1415013102]⟩,⟨2,42588,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013102]⟩,⟨2,56573,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201380136012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15593.length) := [(1212,0,0),(953,0,1),(556,0,2),(862,0,3),(1511,0,4),(956,0,5),(945,0,6),(1573,0,7),(976,0,8),(876,0,9),(1934,0,10),(1726,0,11),(1153,0,12),(744,1,1),(1107,1,2),(1069,1,3),(1264,1,4),(1336,1,5),(1345,1,6),(1278,1,7),(943,1,8),(1353,1,9),(1009,1,10),(987,1,11),(814,1,12),(1090,2,2),(2078,2,3),(945,2,4),(952,2,5),(963,2,6),(1499,2,7),(1615,2,8),(917,2,9),(972,2,10),(822,2,11),(1225,2,12),(993,3,3),(987,3,4),(885,3,5),(892,3,6),(1611,3,7),(1529,3,8),(811,3,9),(1186,3,10),(956,3,11),(1187,3,12),(0x1935cb,3,46),(678,4,4),(1199,4,5),(1236,4,6),(1256,4,7),(1007,4,8),(1223,4,9),(1353,4,10),(1321,4,11),(1074,4,12),(782,5,5),(1520,5,6),(730,5,7),(1183,5,8),(1616,5,9),(939,5,10),(1209,5,11),(1396,5,12),(754,6,6),(741,6,7),(1170,6,8),(1589,6,9),(936,6,10),(1193,6,11),(1355,6,12),(1129,7,7),(934,7,8),(650,7,9),(1625,7,10),(995,7,11),(458,7,12),(862,8,8),(1149,8,9),(1116,8,10),(1308,8,11),(1796,8,12),(829,9,9),(882,9,10),(1219,9,11),(1406,9,12),(0x84fa1,9,49),(843,10,10),(1456,10,11),(1123,10,12),(793,11,11),(1607,11,12),(0x25abb9,11,35),(0x19d346,11,44),(0x3eab8,11,53),(0x106857,11,55),(1118,12,12),(0xaee6e,12,52),(0xfd22d,12,54),(4230,13,55),(31466,14,34),(0x19a41,14,47),(0x11e045,17,34),(0x3f75b,18,34),(0xaf533,18,46),(14556,18,47),(0x266cb,18,49),(0x5c561,18,53),(0xa6b8f,22,34),(0x50e95,22,36),(0x126aef,24,36),(0xb321f,24,47),(0x315f3,24,50),(57689,24,55),(33395,26,55),(0x3e63c,27,47),(74170,29,44),(0x1deeb,29,46),(52851,29,49),(0x55fe6,29,50),(87673,29,53),(0x5cb20,29,55),(0x4a9c2,31,34),(86798,32,34),(0xb95c4,32,36),(27876,34,39),(0x2c0f3,34,46),(0xbb1ab,34,50),(0x249cb1,34,51),(0x2b2f9a,34,54),(0x136ef0,34,57),(0xa885e,35,52),(0xe48c9,35,57),(0xe7240,36,50),(0x39892,36,53),(0x2cc272,36,56),(0x2c42d,36,57),(6141,40,56),(2977,42,47),(11714,42,53),(424,42,57),(0x41f3f,43,43),(0x36b01,43,46),(0x5259b,43,49),(0x26fbd,43,52),(0x64b2c,43,53),(0x50123,44,50),(28490,46,48),(0x6751f,46,53),(0x1a315d,46,54),(0x152868,47,50),(0x91e4e,47,55),(0xb23c2,47,56),(0x119066,47,57),(0x8a134,49,51),(0x69bf3,49,52),(0xa980a,49,53),(0x1b3c7,50,56),(0x3bf58,52,52),(0xcd473,52,54),(0xf1007,52,55),(39454,54,54),(0x57687,55,57),(0x35237,56,56),(1064,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(60148,![0,4,1,1,4,-2,-2,-1,-2,-1,-2,2,2]),(673,![8,-2,23,27,-1,-22,-22,40,-3,-26,14,-10,-23]),(2957,![40,-1,-31,-22,11,-3,-3,10,-16,-4,22,15,-8]),(50048,![2,-3,1,1,0,-1,-1,-1,3,-1,1,2,4]),(111,![18,-28,8,14,-3,-10,-10,-12,29,-12,13,22,40])]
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
theorem conclusion : AffineWireTree.Solves t15593 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15593

namespace W113Vega13.C00.N15595
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15595
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15595.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x73b1f91c8020c,0x1001010101120,[.raw 2 0x1f7775f 23 0x136021e3a1e351e2e1e2d012978243c220a210c1d7313]⟩,⟨2,0x410e51a48a3804,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,0x531fa1650c8b3a,0x110101012001,[.raw 2 0x35dddfd 6 0x13802013602]⟩,⟨2,0x49364c2da8b89c,0x110101010021,[.raw 2 0x35dddfd 23 0x1e3a1e351e2e1e2d012978243c220a210c1d7313013602]⟩,⟨2,0x3a06fa281dc898,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,0x1602a49ce280d6,0x110101011002,[.raw 2 0x35ddd7f 6 0x13802013702]⟩,⟨2,0x4825e2b9c92294,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201380136012c06]⟩,⟨2,0x707650d5f3b0cc,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04012d02]⟩,⟨2,0xe0bab16199504,0x100102111100,[.raw 2 0x37df55f 10 0x1380136012c06012b02]⟩,⟨2,0x4f14eedc511e28,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020133020c04]⟩,⟨2,0x291fc7d01262f8,0x1011010200111,[.raw 2 0x1d77fd5 25 0x53705350532052b1422021802160215020f020e1415013102]⟩,⟨2,0x2562e9c0ad4f94,0x101001020011,[.raw 2 0x377dff5 25 0x13a020a350534052f052e1e240220061804160215060f1915]⟩,⟨2,0x2881bd9f5fa98c,0x101001010021,[.raw 2 0x377ddfd 27 0x13a0205360535052f052e28240220021902180616041404101e17]⟩,⟨2,0x11bb99413577c0,0x1010110121100,[.raw 2 0x1dd775f 25 0xa350534052f052e1e240220061804160215060f1915013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15595.length) := [(0x58045982b613544,11,55),(0x885f7657932be8,14,14),(0x2e672b3ff7e1c8,14,24),(0x127d015d0b05728,14,34),(0x2ecfcfb1305dae8,14,36),(0xef1b641bd13f46,14,50),(0xcaf8c700c834c2,14,52),(0x342e495c9200ce,14,55),(0xe26192f0bede7c,14,58),(0x294adcc444ec8,15,24),(0xbd71f391d4c13c,15,56),(0xe5fa97a45d94,16,24),(0x55b046be740b84,16,52),(0x47c209415d3a14,16,55),(0x28c0267b7b5a144,17,34),(0x5b313e75e8fec8,17,58),(0xf0b32b8accec64,18,34),(0xeee247c49f5320,18,36),(0x1f4fe266104ef80,18,46),(0x4a73ff69eac564,18,47),(0x8bf7347d8c758c,18,49),(0xd952266e8000dc,18,51),(0x12518afe4106ad0,18,53),(0x8f16c0cea646b0,18,57),(0x175f3b5f7f63c,19,58),(0xb524e698d565d4,21,34),(0x1c7b6c5886265c4,22,34),(0xa5a5ad67975a08,22,36),(0x51c94c2c769740,22,43),(0x43b3c1b6ddd384,22,52),(0xc96f7e4f441194,23,34),(0x5317c640f76eac,24,31),(0xc2033dd4dccf0,24,42),(0xbba367cef6d4bc,24,44),(0x81e8e8b2e9dada,24,46),(0x587f0ed1803754,24,47),(0xceac9209da2480,24,50),(0x8c97fc545a33c,25,58),(0x151e721fae36efc,26,34),(0x416287e0934ee4,26,46),(0x1af778cc66f2220,26,58),(0xb3adde09258188,27,36),(0x1b924fa4fc03874,27,47),(0x12b1d722f3f51c,27,50),(0x13397768d9bd99c,27,53),(0x8b44ec414aa1e8,27,56),(0x1cc90b26170c20,28,36),(0x3523af332a8f8a8,29,36),(0x267c09b6a40134,29,47),(0x730edeaab69a1c,29,50),(0x1a4abece4e9b6,29,56),(0x170dbadb4a9a240,29,57),(0x213550923e78808,31,34),(0x16231ab5a70f40,31,53),(0x14d240e91bb6a18,33,36),(0x2cb73535529bd2,34,39),(0x2e2225d92b4d4c,36,40),(0x2395ffae5176062,36,56),(0x7bf0e5b86cb68,39,43),(0x9affd88d63f8c,39,54),(0xe49c566c2246e,40,43),(0x1a7feccb37e211a,43,43),(0x363ab16ea1b428,43,51),(0x119033686aaaf26,43,52),(0x390320e2e730f5d,45,56),(0xe116c9033a2482,46,46),(0x23337a3c28df39c,46,48),(0x3bfcee78b2bc0f0,46,54),(0x4b7137eee222ea,46,55),(0x2ee8b7d5775d086,46,58),(0x2047b09eb2c0ed6,47,50),(0x789f72501d5495,47,56),(0x2e48c5958e7e35a,52,52),(0x807d12f2ccbdcc,53,58),(0xdb908569b36270,54,54),(0x24a7b8be6b555ba,55,58),(0x1d361a36202076,58,58)]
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
theorem conclusion : AffineWireTree.Solves t15595 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15595

namespace W113Vega13.C00.N15596
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15596
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15596.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2e447929fd124fb57eb36528,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,0x3d73142f1e68e0f92fbda9d4,0x110101012001,[.raw 2 0x35dddfd 6 0x13802013602]⟩,⟨2,0x48ffe1b01094e6c47715233c,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04012d02]⟩,⟨2,0x179fecbb96d646f63d803ef0,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,0x22b49742a16595d53f7f2390,0x1001010101120,[.raw 2 0x1f7775f 10 0x1360201350224020b06]⟩,⟨2,0x2082dc42ae4a6cbd003d2920,0x110101010021,[.raw 2 0x35dddfd 10 0x1350224020b06013602]⟩,⟨2,0x520366aee6429be826d43e4,0x110101011002,[.raw 2 0x35ddd7f 6 0x13802013702]⟩,⟨2,0xbabbb8fb317afcac8666d54,0x1001020111001,[.raw 2 0x1f7f57d 28 0x1340208812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0x20bcba3b755fe78beaa35550,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201380136012c06]⟩,⟨2,0x940f72f2cad8fbe436ef94,0x110121000110,[.raw 2 0x35ddfd7 28 0x8812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413013402]⟩,⟨2,0x19cca1d30194c31bb8931ca0,0x1011010200111,[.raw 2 0x1d77fd5 21 0x53a1e371e35012a0a220a160a0f020e3c11013102]⟩,⟨2,0x8445838e1bcd0e3705b3b4,0x1001010100112,[.raw 2 0x1f777d7 6 0x13702013802]⟩,⟨2,0xf78946adb4056f52886910c,0x110101200110,[.raw 2 0x35ddfd7 21 0x13601330232012f012e012c012b04220211013402]⟩,⟨2,0x207fef0f4eaa57eae8d28438,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020133020c04]⟩,⟨2,0x405c8cfaf075fb4a81cb8690,0x1020110101100,[.raw 2 0x1fd775f 8 0x13a020135020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15596.length) := [(0xc0cbc425ca028b7c997c148,11,21),(0xf45a62120536939a4fc8538,11,44),(0x3e922cdbcb05d064307905cc0,11,53),(0x2761bfd89e17ca7df3f172dbc,11,55),(0x21bd1379745d6eaa2f6fdf896,11,57),(0xe2c221ece22b15b4d6d7830,14,14),(0x11eeb36313bca59c3fed5fbf8,14,36),(0x44f6819f9d279a8e0d6e8064,14,47),(0x521e4e594ebf71664d379ac4,14,55),(0xa8331263eed48ebb3e5385c,16,55),(0x1616845b8db48d219655fd46,16,57),(0x5029f121252382dd89d9466c,16,58),(0xd22c2451d51a4d5e0aa107d8,17,34),(0xed94233e993f7ff699fe6560,18,34),(0x181c0333a5fa11f12b2a0fd8,18,44),(0x117a6a67f853f66b69e30fe84,18,46),(0x5b4720e2e88e4987a6f1bf14,18,49),(0x1d73cdf37dc97c18741c7aa8,18,53),(0x2862b19f8c1e3132f2688166,18,57),(0x1329bfbc16ba6beb11017124,19,24),(0x5d363972940dffa768b29698,22,34),(0x93055bc6f9770e4a67ba3470,22,36),(0x8cead6c1732683908c864f8,22,46),(0x3322c212656e0747c7ec27dc,24,29),(0x1a78f653675ea6516ef976b80,24,34),(0x1b43df0064417ccbacd168c,24,39),(0x1f69560d8f9adfcef9e81ae8,24,44),(0x3c0a25c8a3631f5158ab2b2,24,46),(0x6c65aff589a763dd88addc44,24,47),(0xbd88a7210b2db16f8c96bbae,24,49),(0xe91ff27e15f100b18625dc94,24,50),(0x16551de1ad974ef618f0c9b0,24,53),(0x45bbca94ffd37c238d5923fe,24,57),(0x25821332d6d23bc10b33d18,27,29),(0xfbfa11da09b87f65b4c28268,27,47),(0x8e878c5e25b4299b45f5b88,28,36),(0x703ca82cf72b44e6dc307f08,29,43),(0x9dc630333414672bf18ca818,29,47),(0x145d4e9d56928254881924644,29,50),(0x2d337935cf2c386701c30a18,29,51),(0x82cafd5f322441ba524714e6,29,57),(0x15ef44689833d1481f9b5f080,31,34),(0x59d574cbc743d11b86ef3038,31,46),(0x1f563d8062634471465201d0,31,47),(0x1247d660c1eebe15beb78f58,31,53),(0x131c132e9e9a668eb4293da,31,57),(0x19b8c77f90d7e6b45a61cc5a0,32,36),(0x148f3fc1d43fff09d19155f8,34,39),(0x34eb1daf56c1b16f265f2d608,34,54),(0x28383c35a4b6767c80eff5830,35,54),(0xb10d3c4d4368bd0f54fea398,36,50),(0xc33e5eac328b74442c4760e4,36,53),(0x2dd803a5d52bae8dec513c74c,36,56),(0x2ba9c9c17fe3b7f762d9cef4,36,57),(0x2ed75b960257ba1ef799f6c,40,56),(0x23273ed279861f6e2b4f8f526,43,52),(0x22de15410dec3319bf63e22,43,54),(0x92770178fa572aeab59c62ec,46,48),(0x560b876843551a36da587392,46,51),(0x1f37549505a7078aa218c9282,46,54),(0x3c783101723dad49e8c3d02c,46,55),(0x544d53ce61f089a4da30b5be,46,58),(0xd571b3985b5c628a1bbd678c,47,48),(0x16f6b4911af2dddff2fe1ec7a,47,56),(0x433f8316db6055f1e9dfc94,48,57),(0x118ab8a4c9b92618cb877806,50,50),(0x14bd8ffdc73d34b9fc105ef7e,52,52),(0x7bfbc648f2592a369dc453a3,54,57),(0xd90523475b007512b564bdf6,54,58),(0x414f84c9be93774aa0ec4968,56,56),(0xa4cab72cb25e98d288b6471d,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x415d739a32b7c9bfc70a658,![3,-3,1,-2,-1,0,-1,3,-1,-1,3,4,1]),(0x7b9c4bb8ff220083ff8a798,![1,-1,-1,2,1,4,-3,-2,0,0,0,1,-3]),(0x617693c740accc10bd15d0,![22,23,29,11,40,-36,-29,6,-14,-12,-8,30,1]),(0x12317a26c0f5ac6957028a48,![1,2,-3,1,3,-1,1,-1,0,3,-4,-4,-1]),(0x1281864495e54a35a15def8,![40,-10,-13,-22,6,-7,8,-11,7,-4,20,1,-32])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t15596 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15596

namespace W113Vega13.C00.N15598
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15598
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15598.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x6e8e0d1908eb967e1e43b58,0x1001010100120,[.raw 2 0x1f777df 27 0x1380205390a350a3405310530052e0a240221021f021d04101417]⟩,⟨2,0x50c0f127a3090113d86eca8,0x110101010021,[.raw 2 0x35dddfd 23 0x1e391e351e2e1e2d012978243c220a210c1d7313013602]⟩,⟨2,0x6f1f318c4d57c6e24024948,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04012d02]⟩,⟨2,0x23878ea58d268ccca36a0f6,0x1001020111001,[.raw 2 0x1f7f57d 28 0x1340208812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0x32b873fabb4d871a49a3ec4,0x1001102111001,[.raw 2 0x1f5f57d 12 0x13401330132020c08012f02]⟩,⟨2,0x53b24efadf71aa37d75a924,0x110101011021,[.raw 2 0x35ddd7d 27 0x5390a350a3405310530052e0a240221021f021d04101417013802]⟩,⟨2,0x76df6352b33ad930e3b9522,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,0x3b3130851f1777d636d00c,0x1001010121001,[.raw 2 0x1f7777d 29 0x1340214380a3505320f2f0f2e0a2c0a240a220821061d0418020f2319]⟩,⟨2,0x470efa2e76adf0c2677462c,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,0x4af0bdd02f9eef942390a80,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x642420f6b9d857619a90396,0x1011010200111,[.raw 2 0x1d77fd5 25 0x53705350532052b1422021802160215020f020e1415013102]⟩,⟨2,0x5033a933d7dadadf9128226,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020133020c04]⟩,⟨2,0x1b5c1df0b5ec3c1515f05f8,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1337f1bd3ae9786a321e98c,0x110101211001,[.raw 2 0x35ddd7d 29 0x53505340a320a310128142414230a2206210220021c02162319013802]⟩,⟨2,0x25bfaa84ea9314b25d8d3c2,0x101001020011,[.raw 2 0x377dff5 25 0x139020a350534052f052e1e240220061804160215060f1915]⟩,⟨2,0x25c43c8c842b39d48de1a2a,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013302]⟩,⟨2,0x3d799e14edd76e7d12bbd82,0x1010110121100,[.raw 2 0x1dd775f 25 0xa350534052f052e1e240220061804160215060f1915013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15598.length) := [(0x21f5f21110563abf6ff7fe64,0,29),(0x310d6c307389fa1917e29548,9,47),(0xd61b2c5a157d42c837381c4,11,53),(0xe0f17a4cd8f02647dcd6c1a,13,52),(0xde2498bed24e18bdd25eb7c,14,14),(0xb8d0e2872b1f4e0c658d218,14,34),(0x5330dd4bb72a636ccf67afec,14,36),(0x77c083b45c5e501ecf46dc,14,56),(0x81e4470a6a88b6a6317c19e,15,50),(0x2668e9da32084ee9077a0f4,16,24),(0x3b99445695fb4e128fab9b4,16,53),(0x579d7f8ef98fc3c647efd9f0,17,34),(0x2b19e4df7aa1f0d0434928e6,18,46),(0x115d831eb8d6b3435a1c11b4,18,49),(0x7e0f5598db955ddf29b2504,18,52),(0xc24b4332628d7e3d006d586,18,53),(0x225cffecf85e1e3520845b80,18,56),(0x19f0f5319b018248b7ce25a2,18,57),(0xfb6e735bd471101d1de041a,19,52),(0x4a501958b531bb1fafb4e9c,20,46),(0x5fc20305189f63776e53c48,21,34),(0x299b1c7942283d19a080ee34,22,34),(0x3547d5fc2c34994a937838dc,22,36),(0xdd3276c2fe21e7a639132a,22,40),(0x7a42b4b0c369cc442d27898,22,43),(0x12639daf5cc7cb5865ebd9ec,22,47),(0x2dcdf2e400a84aa5484d8a60,22,52),(0x1dd626a945a44b301cad8b7c,22,56),(0x325c7602f0e901f39e383a4,23,34),(0x742f6af4cc61de9af965258,23,46),(0x2903e848e26c1f9a7d4d074,24,32),(0x1162c967fdd3104702bd9ed8,24,35),(0x221b016bd7aea7c69a5407ac,24,36),(0xc97d0f85e557e41de1a6e,24,40),(0xda78236a9457c7e2bcf402,24,42),(0x1313c05796c8feadd8109cbc,24,45),(0x26b2c6364e5084e2485aea0a,24,49),(0xdab17410c854c8981668ee8,24,50),(0x597e3ddc4ec86d9c407b11c,25,57),(0xdb05339bb423522195ded7e,26,46),(0x10cfe56c53a953e15cf83d54,27,34),(0x9fe1a4b5a238d4bca7039e0,27,36),(0x10b35373b9b84dcc6e8d4b9c,27,47),(0xe2b450ee80efdedbab83862,27,50),(0x1cc84ed4dcc4519248abec3c,27,53),(0xb8b632d85decc9ccfa4efc4,28,34),(0x15bb16207ad4da633046d204,28,36),(0xe33c526f925557b2da9e30,28,46),(0x11097eab7c2d92087e59a1f8,29,36),(0x2c4901a94d69281f715a444,29,43),(0x4c353cff9e71a586df33d90,29,46),(0x9f120dc9ed4287bfedf6872,29,50),(0x3f13489b87d67a2e3d35622,29,53),(0x22d8befa668736515ece00d0,31,34),(0x1ea19faa93d13558f83072f8,31,46),(0x34f2ce71985945cb41e0140,33,34),(0x10f93de2d74862159b0a65b0,33,46),(0x678744d9eb0c7c6e85632c,34,38),(0x4e3601410c8cbb4d2757a28a,36,50),(0x15c9a787cc5723be80b3d5,39,46),(0x157e16ba54ce1925973aec8,39,56),(0x968cc75733b543733526db,40,46),(0x1d81319358e7c2f71080471,42,57),(0xe392f61e83d33f57c7c00d,43,43),(0x1f5dfee08567e303f494704e,43,52),(0x17a33dc6e8ea2431b7218e3d,43,56),(0x240a950b05c93b671dc5861a,46,51),(0x516f9121a1134f5419383dc3,47,50),(0x17d7e8bab7069a1fea896f99,55,57),(0x1947af9d40612d0281f16035,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x4f7c684ebfaf418bcfcd738,![1,-2,-1,-4,0,1,1,-1,2,1,0,-1,1]),(0x584bc2c24303b0cae1e66f0,![2,3,4,2,3,-3,-3,-1,-2,-2,0,0,3]),(0x188727e0563948b5f46e80,![24,-14,1,6,-2,-11,-11,40,16,-17,21,8,-21]),(0x1fe1b5f1a23607b0cca3628,![3,2,-4,1,2,0,0,-4,0,0,2,-1,-4])]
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
theorem conclusion : AffineWireTree.Solves t15598 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15598

namespace W113Vega13.C00.N15599
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15599
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15599.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xb1d527e63905d3d9a69206553a7c,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04012d02]⟩,⟨2,0x5964c17abece71c42683065ec776,0x1001010200110,[.raw 2 0x1f77fd7 29 0x13802053505340a320a310128142414230a2206210220021c02162319]⟩,⟨2,0x7560771bff0ca3cd8ffb957a3b7c,0x1001010100120,[.raw 2 0x1f777df 12 0x1380201350224020b020308]⟩,⟨2,0x5103107efca34b1265d52cefd788,0x1001010121001,[.raw 2 0x1f7777d 29 0x1340214380a3505320f2f0f2e0a2c0a240a220821061d0418020f2319]⟩,⟨2,0x414d6dc6d77ae893a2a5d7fe6ade,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013402]⟩,⟨2,0x61d558f43cf3241682e98cf44978,0x1001020111001,[.raw 2 0x1f7f57d 28 0x1340208812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0x18e9aadacdd94a35779344abffba,0x1001010111002,[.raw 2 0x1f7757f 6 0x13402013202]⟩,⟨2,0x20603c75703ee02569629c48fdbc,0x110101020110,[.raw 2 0x35ddfd7 29 0x14380a3505320f2f0f2e0a2c0a240a220821061d0418020f2319013402]⟩,⟨2,0x6c9eaa0775798192528df21aa554,0x110101010021,[.raw 2 0x35dddfd 10 0x1350224020b06013602]⟩,⟨2,0x4e9027e40476245fe8331169facc,0x110101211001,[.raw 2 0x35ddd7d 29 0x53505340a320a310128142414230a2206210220021c02162319013802]⟩,⟨2,0x7dcc47461d6855bfb6aaca20beac,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020133020c04]⟩,⟨2,0x3671ddfd7e854e4a53d0f33f221e,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x4ad260531443ab52d59da67347d4,0x1011010200111,[.raw 2 0x1d77fd5 21 0x5391e371e35012a0a220a160a0f020e3c11013102]⟩,⟨2,0x26d07f1ef0fbbd9ff8318f48b114,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013102]⟩,⟨2,0x3c9e2d820612db1aa75e0ababbe0,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x6b9829ae6b1d9b2b6b7fd5fbdac0,0x1020110101100,[.raw 2 0x1fd775f 8 0x139020135020b04]⟩,⟨2,0x3b5bb015eebe93a776c4646eb5a,0x1110010200111,[.raw 2 0x15f7fd5 10 0x12d0222020c06013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15599.length) := [(0x4ab3b16f1865dd2d092f88794880,1,24),(0xc8c2627b200491853fcc9e6d638,3,40),(0x13bd9ba45b92135e86d077e7ffeb6,3,57),(0x8569dc97f1873b145724f1481d772,9,47),(0x235c5e9b2446c59dda648999e1088,11,14),(0x19916dc1944b8c8417de6b8a45d60,11,50),(0x6d9fa230b0d0bcb31e59f5d60b552,11,53),(0x87fbc3523513486774df14faada8,11,57),(0x3d5c5ca48436c82ca92d7d6bb100,14,29),(0x48ffed6893507636923c086f57178,14,36),(0xed21abe8ade9b42bbff78ae7f632,14,45),(0x4b9e9a40216794585876d809efac,14,47),(0x2123b3a4c429c770ee0b3bb3dc0f4,14,52),(0x3c690f0918f0c5ca47284c7bdd3e,14,56),(0x11cf6aae7e432140c68fc6ceeed50,15,50),(0x5a829844e3d5dca7fff483cbf0974,17,34),(0x1533a97003963a4c67fd401fcee4,18,44),(0x321f1da60e39660f29c7c8c16a8fe,18,46),(0x109d727969b1346046b0665b9716,18,49),(0xb783702355e734af6e4ac29698ce,18,53),(0x50295710b7f1ab18d149606f1a38,19,24),(0x12f442fbdf4e01209e768cafb26ac,22,34),(0x35b3f6b83ac2873572de37879af44,22,36),(0x29b3104432c829df1be4b22a37b06,22,46),(0x64eacc49142a6d5fd7853cbea0dc,22,52),(0x3d44d0e873413d81e3d269252f9ce,22,56),(0x2a938df2efc10c31570a4ffc40328,24,34),(0x2cfc3af25918c9fe2f86d654b5a9c,24,35),(0x4704e472959d7b27edcdac88755e4,24,36),(0x6b12d94b1c9bf96ce5989296f60,24,43),(0x7a2620ae2b67d14bbbfd87d5ec50,24,46),(0x1acb1b015277fa6764b0a673a9454,24,47),(0x1b1319c8ad57b69ae2db78d0ab96e,24,49),(0x17d7437dc680ae6802141025f99a8,24,50),(0x3164d927a479107197f121a997b0,24,53),(0x50131f59d5d7fce680a1b98cfb88,26,46),(0x212198433c5439d49e28886501b8,27,29),(0x2e672318d8cfecd1303313436aa8,27,47),(0x1ae58fcfaa0e23a389f9f6d2e08f4,28,36),(0x9baf2900c38882625cb398c814a,29,40),(0x1299ce784c1c7f0a061d5a401fc1e,29,43),(0x28b88798482f34472ed9300fada8,29,45),(0x1b8d2f2ef035f368b7a9eec0f5d9a,29,50),(0x20a8da90b4dae08d41ecba62b28e,29,51),(0x1e92b0f7ec10dcea76201eecdee94,29,52),(0xcb54b19ce7a22780e804267d17d0,29,53),(0x1d8aab93613afeeb554c3a0b9d388,31,34),(0x37e29dce6683692a63832ed3cda4,31,53),(0x65a2fca6eeadf4ff31b27f797520,32,36),(0xe03982994afb9bc6ebde5dc59ff2,33,46),(0x3aef0c1e0a089ff71c8216775acec,34,48),(0x625a555ae94e3599b4f14e417ddd0,34,51),(0xe2fd694ca6240d20a1f370c1a72a,34,57),(0x127b730ce0a8a0c693b09395686d0,36,53),(0x2c1ed4794a02aa218d38ca8dc6b0,39,52),(0x8d16fd7381b6596b4c2ba4894ad,40,54),(0x2aa5fd15d26733b16afaeb543e10f,43,56),(0x492b620f07451c4804e1660798a5,46,48),(0x3d6b19e2a88ee3bd44464f26238d4,46,49),(0x50dad06ffa836c23a2cb97218ad4,46,51),(0x5210f6c7a1c09c45a365383d238a5,46,54),(0x25451f49f2a37dea0aa7249d32957,46,57),(0x60b8b708e7c88e6fb2c90927d190a,47,48),(0x1956433c8c574b0a481ea0f0c55c9,49,57),(0xb2d3abd73a40598c8f9b2512f114,50,50),(0x5623a2ee79950599b8a906263a88,51,56),(0x2299fb6c89820c57d5309da29f32e,52,56),(0x3a44981cb6d60bfb945650238e21c,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1580005b418579d3a37bd253d69f8,![2,0,1,0,-1,-2,-1,3,-1,-2,4,-1,0]),(0xee5d506ab5d92dbaaacb357998,![14,40,34,23,37,-32,-30,-9,-10,-16,-15,14,17]),(0x8864e3cb197b79336eefcaec70,![33,-11,-8,-39,15,-16,-12,26,-3,11,19,40,-9]),(0xc8b49a466de319b8d565eda6cc,![30,-3,-17,30,9,-5,-2,-4,14,-22,20,-15,-40]),(0x18c5b066444c382f06b0da4977c,![4,-11,-19,0,24,-37,40,-14,8,12,-10,-7,15]),(0x1cb192e131b402ab0804e50a330,![37,-36,-39,36,38,40,-40,36,-38,38,-37,-35,37])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 137
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t15599 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15599

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve15599 : AffineWireTree.Solves t15599 goal := N15599.conclusion
theorem solve15598 : AffineWireTree.Solves t15598 goal := N15598.conclusion
theorem solve15597 : AffineWireTree.Solves t15597 goal := AffineWireTree.combine t15597 l15597 goal solve15598 solve15599
theorem solve15596 : AffineWireTree.Solves t15596 goal := N15596.conclusion
theorem solve15595 : AffineWireTree.Solves t15595 goal := N15595.conclusion
theorem solve15594 : AffineWireTree.Solves t15594 goal := AffineWireTree.combine t15594 l15594 goal solve15595 solve15596
theorem solve15593 : AffineWireTree.Solves t15593 goal := N15593.conclusion
theorem solve15592 : AffineWireTree.Solves t15592 goal := AffineWireTree.combine t15592 l15592 goal solve15593 solve15594
theorem solve15591 : AffineWireTree.Solves t15591 goal := AffineWireTree.combine t15591 l15591 goal solve15592 solve15597
theorem solve15590 : AffineWireTree.Solves t15590 goal := N15590.conclusion
theorem solve15589 : AffineWireTree.Solves t15589 goal := N15589.conclusion
theorem solve15588 : AffineWireTree.Solves t15588 goal := AffineWireTree.combine t15588 l15588 goal solve15589 solve15590
theorem solve15587 : AffineWireTree.Solves t15587 goal := N15587.conclusion
theorem solve15586 : AffineWireTree.Solves t15586 goal := AffineWireTree.combine t15586 l15586 goal solve15587 solve15588
theorem solve15585 : AffineWireTree.Solves t15585 goal := AffineWireTree.combine t15585 l15585 goal solve15586 solve15591
theorem solve15584 : AffineWireTree.Solves t15584 goal := N15584.conclusion
theorem solve15583 : AffineWireTree.Solves t15583 goal := N15583.conclusion
theorem solve15582 : AffineWireTree.Solves t15582 goal := N15582.conclusion
theorem solve15581 : AffineWireTree.Solves t15581 goal := AffineWireTree.combine t15581 l15581 goal solve15582 solve15583
theorem solve15580 : AffineWireTree.Solves t15580 goal := AffineWireTree.combine t15580 l15580 goal solve15581 solve15584
theorem solve15579 : AffineWireTree.Solves t15579 goal := N15579.conclusion
theorem solve15578 : AffineWireTree.Solves t15578 goal := N15578.conclusion
theorem solve15577 : AffineWireTree.Solves t15577 goal := N15577.conclusion
theorem solve15576 : AffineWireTree.Solves t15576 goal := N15576.conclusion
theorem solve15575 : AffineWireTree.Solves t15575 goal := AffineWireTree.combine t15575 l15575 goal solve15576 solve15577
theorem solve15574 : AffineWireTree.Solves t15574 goal := AffineWireTree.combine t15574 l15574 goal solve15575 solve15578
theorem solve15573 : AffineWireTree.Solves t15573 goal := AffineWireTree.combine t15573 l15573 goal solve15574 solve15579
theorem solve15572 : AffineWireTree.Solves t15572 goal := AffineWireTree.combine t15572 l15572 goal solve15573 solve15580
theorem solve15571 : AffineWireTree.Solves t15571 goal := N15571.conclusion
theorem solve15570 : AffineWireTree.Solves t15570 goal := N15570.conclusion
theorem solve15569 : AffineWireTree.Solves t15569 goal := N15569.conclusion
theorem solve15568 : AffineWireTree.Solves t15568 goal := AffineWireTree.combine t15568 l15568 goal solve15569 solve15570
theorem solve15567 : AffineWireTree.Solves t15567 goal := AffineWireTree.combine t15567 l15567 goal solve15568 solve15571
theorem solve15566 : AffineWireTree.Solves t15566 goal := N15566.conclusion
theorem solve15565 : AffineWireTree.Solves t15565 goal := AffineWireTree.combine t15565 l15565 goal solve15566 solve15567
theorem solve15564 : AffineWireTree.Solves t15564 goal := N15564.conclusion
theorem solve15563 : AffineWireTree.Solves t15563 goal := AffineWireTree.combine t15563 l15563 goal solve15564 solve15565
theorem solve15562 : AffineWireTree.Solves t15562 goal := AffineWireTree.combine t15562 l15562 goal solve15563 solve15572
theorem solve15561 : AffineWireTree.Solves t15561 goal := N15561.conclusion
theorem solve15560 : AffineWireTree.Solves t15560 goal := N15560.conclusion
theorem solve15559 : AffineWireTree.Solves t15559 goal := AffineWireTree.combine t15559 l15559 goal solve15560 solve15561
theorem solve15558 : AffineWireTree.Solves t15558 goal := AffineWireTree.combine t15558 l15558 goal solve15559 solve15562
theorem solve15557 : AffineWireTree.Solves t15557 goal := N15557.conclusion
theorem solve15556 : AffineWireTree.Solves t15556 goal := N15556.conclusion
theorem solve15555 : AffineWireTree.Solves t15555 goal := N15555.conclusion
theorem solve15554 : AffineWireTree.Solves t15554 goal := AffineWireTree.combine t15554 l15554 goal solve15555 solve15556
theorem solve15553 : AffineWireTree.Solves t15553 goal := N15553.conclusion
theorem solve15552 : AffineWireTree.Solves t15552 goal := AffineWireTree.combine t15552 l15552 goal solve15553 solve15554
theorem solve15551 : AffineWireTree.Solves t15551 goal := N15551.conclusion
theorem solve15550 : AffineWireTree.Solves t15550 goal := AffineWireTree.combine t15550 l15550 goal solve15551 solve15552
theorem solve15549 : AffineWireTree.Solves t15549 goal := N15549.conclusion
theorem solve15548 : AffineWireTree.Solves t15548 goal := AffineWireTree.combine t15548 l15548 goal solve15549 solve15550
theorem solve15547 : AffineWireTree.Solves t15547 goal := AffineWireTree.combine t15547 l15547 goal solve15548 solve15557
theorem solve15546 : AffineWireTree.Solves t15546 goal := N15546.conclusion
theorem solve15545 : AffineWireTree.Solves t15545 goal := N15545.conclusion
theorem solve15544 : AffineWireTree.Solves t15544 goal := N15544.conclusion
theorem solve15543 : AffineWireTree.Solves t15543 goal := AffineWireTree.combine t15543 l15543 goal solve15544 solve15545
theorem solve15542 : AffineWireTree.Solves t15542 goal := N15542.conclusion
theorem solve15541 : AffineWireTree.Solves t15541 goal := N15541.conclusion
theorem solve15540 : AffineWireTree.Solves t15540 goal := AffineWireTree.combine t15540 l15540 goal solve15541 solve15542
theorem solve15539 : AffineWireTree.Solves t15539 goal := AffineWireTree.combine t15539 l15539 goal solve15540 solve15543
theorem solve15538 : AffineWireTree.Solves t15538 goal := AffineWireTree.combine t15538 l15538 goal solve15539 solve15546
theorem solve15537 : AffineWireTree.Solves t15537 goal := N15537.conclusion
theorem solve15536 : AffineWireTree.Solves t15536 goal := AffineWireTree.combine t15536 l15536 goal solve15537 solve15538
theorem solve15535 : AffineWireTree.Solves t15535 goal := N15535.conclusion
theorem solve15534 : AffineWireTree.Solves t15534 goal := N15534.conclusion
theorem solve15533 : AffineWireTree.Solves t15533 goal := AffineWireTree.combine t15533 l15533 goal solve15534 solve15535
theorem solve15532 : AffineWireTree.Solves t15532 goal := AffineWireTree.combine t15532 l15532 goal solve15533 solve15536
theorem solve15531 : AffineWireTree.Solves t15531 goal := AffineWireTree.combine t15531 l15531 goal solve15532 solve15547
theorem solve15530 : AffineWireTree.Solves t15530 goal := AffineWireTree.combine t15530 l15530 goal solve15531 solve15558
theorem solve15529 : AffineWireTree.Solves t15529 goal := N15529.conclusion
theorem solve15528 : AffineWireTree.Solves t15528 goal := AffineWireTree.combine t15528 l15528 goal solve15529 solve15530
theorem solve15527 : AffineWireTree.Solves t15527 goal := N15527.conclusion
theorem solve15526 : AffineWireTree.Solves t15526 goal := AffineWireTree.combine t15526 l15526 goal solve15527 solve15528
theorem solve15525 : AffineWireTree.Solves t15525 goal := AffineWireTree.combine t15525 l15525 goal solve15526 solve15585
theorem solve15524 : AffineWireTree.Solves t15524 goal := N15524.conclusion
theorem solve15523 : AffineWireTree.Solves t15523 goal := N15523.conclusion
theorem solve15522 : AffineWireTree.Solves t15522 goal := N15522.conclusion
theorem solve15521 : AffineWireTree.Solves t15521 goal := N15521.conclusion
theorem solve15520 : AffineWireTree.Solves t15520 goal := AffineWireTree.combine t15520 l15520 goal solve15521 solve15522
theorem solve15519 : AffineWireTree.Solves t15519 goal := AffineWireTree.combine t15519 l15519 goal solve15520 solve15523
theorem solve15518 : AffineWireTree.Solves t15518 goal := N15518.conclusion
theorem solve15517 : AffineWireTree.Solves t15517 goal := AffineWireTree.combine t15517 l15517 goal solve15518 solve15519
theorem solve15516 : AffineWireTree.Solves t15516 goal := N15516.conclusion
theorem solve15515 : AffineWireTree.Solves t15515 goal := AffineWireTree.combine t15515 l15515 goal solve15516 solve15517
theorem solve15514 : AffineWireTree.Solves t15514 goal := AffineWireTree.combine t15514 l15514 goal solve15515 solve15524
theorem solve15513 : AffineWireTree.Solves t15513 goal := N15513.conclusion
theorem solve15512 : AffineWireTree.Solves t15512 goal := N15512.conclusion
theorem solve15511 : AffineWireTree.Solves t15511 goal := N15511.conclusion
theorem solve15510 : AffineWireTree.Solves t15510 goal := AffineWireTree.combine t15510 l15510 goal solve15511 solve15512
theorem solve15509 : AffineWireTree.Solves t15509 goal := AffineWireTree.combine t15509 l15509 goal solve15510 solve15513
theorem solve15508 : AffineWireTree.Solves t15508 goal := AffineWireTree.combine t15508 l15508 goal solve15509 solve15514
theorem solve15507 : AffineWireTree.Solves t15507 goal := AffineWireTree.combine t15507 l15507 goal solve15508 solve15525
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
    have v15309 : Valid t15309 x := by
      refine push_valid 38 t15197 ⟨negLinear l15197, true⟩ x v15197 ?_
      change 0 < evalLinear (negLinear l15197) x
      rw [evalLinear_neg, e15197]
      exact neg_pos.mpr (hneg 7303 (by decide))
    have e15309 : evalLinear l15309 x = signedMass w 3398 := eval_mask w 3398 l15309 (by decide +kernel)
    have v15507 : Valid t15507 x := by
      refine push_valid 38 t15309 ⟨negLinear l15309, true⟩ x v15309 ?_
      change 0 < evalLinear (negLinear l15309) x
      rw [evalLinear_neg, e15309]
      exact neg_pos.mpr (hneg 3398 (by decide))
    exact solve15507 x (fun j => hw.nonneg _) (weights_mass w hw) v15507
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1.H3 := W113Vega13.PhysicalCase.solution
