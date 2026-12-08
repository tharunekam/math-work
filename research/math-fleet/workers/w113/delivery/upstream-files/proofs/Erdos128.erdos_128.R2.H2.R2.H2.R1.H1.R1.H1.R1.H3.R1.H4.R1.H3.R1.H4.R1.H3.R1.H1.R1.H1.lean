import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1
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

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
def t0 := roots 8 true
def l0 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t1212 := AffineClosure.negative t0 l0
def l1212 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t1213 := AffineClosure.positive t1212 l1212
def l1213 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t2139 := AffineClosure.negative t1213 l1213
def l2139 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t2383 := AffineClosure.negative t2139 l2139
def l2383 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t2787 := AffineClosure.negative t2383 l2383
def l2787 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t2788 := AffineClosure.positive t2787 l2787
def l2788 : Linear 13 := ![1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t2789 := AffineClosure.positive t2788 l2788
def l2789 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t2790 := AffineClosure.positive t2789 l2789
def l2790 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t2791 := AffineClosure.positive t2790 l2790
def l2791 : Linear 13 := ![1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,-1]
def t2792 := AffineClosure.positive t2791 l2791
def l2792 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2793 := AffineClosure.positive t2792 l2792
def l2793 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,-1]
def t2794 := AffineClosure.positive t2793 l2793
def l2794 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t2795 := AffineClosure.positive t2794 l2794
def l2795 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t2796 := AffineClosure.positive t2795 l2795
def l2796 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t2797 := AffineClosure.positive t2796 l2796
def t2798 := AffineClosure.negative t2796 l2796
def l2798 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t2799 := AffineClosure.positive t2798 l2798
def t2800 := AffineClosure.negative t2798 l2798
def l2800 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t2801 := AffineClosure.positive t2800 l2800
def t2802 := AffineClosure.negative t2800 l2800
def t2803 := AffineClosure.negative t2795 l2795
def t2804 := AffineClosure.negative t2794 l2794
def l2804 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,1,1,-1,-1]
def t2805 := AffineClosure.positive t2804 l2804
def l2805 : Linear 13 := ![1,-1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t2806 := AffineClosure.positive t2805 l2805
def t2807 := AffineClosure.negative t2805 l2805
def t2808 := AffineClosure.negative t2804 l2804
def t2809 := AffineClosure.negative t2793 l2793
def t2810 := AffineClosure.negative t2792 l2792
def l2810 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t2811 := AffineClosure.positive t2810 l2810
def l2811 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2812 := AffineClosure.positive t2811 l2811
def l2812 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t2813 := AffineClosure.positive t2812 l2812
def l2813 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t2814 := AffineClosure.positive t2813 l2813
def l2814 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t2815 := AffineClosure.positive t2814 l2814
def t2816 := AffineClosure.negative t2814 l2814
def l2816 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t2817 := AffineClosure.positive t2816 l2816
def t2818 := AffineClosure.negative t2816 l2816
def t2819 := AffineClosure.negative t2813 l2813
def l2819 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t2820 := AffineClosure.positive t2819 l2819
def t2821 := AffineClosure.negative t2819 l2819
def t2822 := AffineClosure.negative t2812 l2812
def t2823 := AffineClosure.negative t2811 l2811
def l2823 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,1,-1,1,-1]
def t2824 := AffineClosure.positive t2823 l2823
def l2824 : Linear 13 := ![1,-1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t2825 := AffineClosure.positive t2824 l2824
def l2825 : Linear 13 := ![-1,-1,1,-1,-1,-1,1,1,1,-1,1,1,-1]
def t2826 := AffineClosure.positive t2825 l2825
def l2826 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t2827 := AffineClosure.positive t2826 l2826
def t2828 := AffineClosure.negative t2826 l2826
def t2829 := AffineClosure.negative t2825 l2825
def t2830 := AffineClosure.negative t2824 l2824
def l2830 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t2831 := AffineClosure.positive t2830 l2830
def t2832 := AffineClosure.negative t2830 l2830
def l2832 : Linear 13 := ![1,1,-1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t2833 := AffineClosure.positive t2832 l2832
def t2834 := AffineClosure.negative t2832 l2832
def t2835 := AffineClosure.negative t2823 l2823
def l2835 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2836 := AffineClosure.positive t2835 l2835
def l2836 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t2837 := AffineClosure.positive t2836 l2836
def t2838 := AffineClosure.negative t2836 l2836
def t2839 := AffineClosure.negative t2835 l2835
def l2839 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t2840 := AffineClosure.positive t2839 l2839
def l2840 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t2841 := AffineClosure.positive t2840 l2840
def l2841 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t2842 := AffineClosure.positive t2841 l2841
def t2843 := AffineClosure.negative t2841 l2841
def t2844 := AffineClosure.negative t2840 l2840
def t2845 := AffineClosure.negative t2839 l2839
def t2846 := AffineClosure.negative t2810 l2810
def l2846 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t2847 := AffineClosure.positive t2846 l2846
def l2847 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t2848 := AffineClosure.positive t2847 l2847
def t2849 := AffineClosure.negative t2847 l2847
def l2849 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t2850 := AffineClosure.positive t2849 l2849
def l2850 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2851 := AffineClosure.positive t2850 l2850
def t2852 := AffineClosure.negative t2850 l2850
def l2852 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2853 := AffineClosure.positive t2852 l2852
def t2854 := AffineClosure.negative t2852 l2852
def l2854 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2855 := AffineClosure.positive t2854 l2854
def t2856 := AffineClosure.negative t2854 l2854
def l2856 : Linear 13 := ![1,1,-1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t2857 := AffineClosure.positive t2856 l2856
def t2858 := AffineClosure.negative t2856 l2856
def l2858 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,-1,1,1]
def t2859 := AffineClosure.positive t2858 l2858
def t2860 := AffineClosure.negative t2858 l2858
def t2861 := AffineClosure.negative t2849 l2849
def l2861 : Linear 13 := ![1,1,-1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t2862 := AffineClosure.positive t2861 l2861
def t2863 := AffineClosure.negative t2861 l2861
def l2863 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t2864 := AffineClosure.positive t2863 l2863
def l2864 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2865 := AffineClosure.positive t2864 l2864
def t2866 := AffineClosure.negative t2864 l2864
def l2866 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2867 := AffineClosure.positive t2866 l2866
def l2867 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,-1,-1]
def t2868 := AffineClosure.positive t2867 l2867
def t2869 := AffineClosure.negative t2867 l2867
def t2870 := AffineClosure.negative t2866 l2866
def t2871 := AffineClosure.negative t2863 l2863
def t2872 := AffineClosure.negative t2846 l2846
def l2872 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,-1]
def t2873 := AffineClosure.positive t2872 l2872
def l2873 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t2874 := AffineClosure.positive t2873 l2873
def t2875 := AffineClosure.negative t2873 l2873
def t2876 := AffineClosure.negative t2872 l2872
def l2876 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t2877 := AffineClosure.positive t2876 l2876
def t2878 := AffineClosure.negative t2876 l2876
end W113Vega13.C08

namespace W113Vega13.C08.N2797
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2797
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2797.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x2ac95e2d836498e98572a,0x11010000211,[.raw 2 0x3d77ff5 34 0x13802733a0539782d052b01f02402210420021f041902120194110610020e01ff1b]⟩,⟨2,0x36f68076c1fd76f667a74,0x12010000111,[.raw 2 0x3df7fd5 8 0x13802012c020c04]⟩,⟨2,0x367baa32b066db2bc1a0,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x6c6a36bb32c42f61792c,0x11021000011,[.raw 2 0x3d7dff5 23 0x13302503a032b021f021a2018021320111e10040f5513]⟩,⟨2,0x104d320293ece9c230390,0x11020000111,[.raw 2 0x3d7ffd5 21 0x138020a3a0a3605341424021e02120411020f0f11]⟩,⟨2,0x3406f64837bc36574d0ee,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x1a6004e5202498be2c24a,0x10210000111,[.raw 2 0x3df7fd5 10 0x138022404012c020c04]⟩,⟨2,0x3ac4a3996035399c1aca,0x11010200011,[.raw 2 0x3d77ff5 36 0x133022204733a0539782d052b01f02402210420021f041902120194110610020e01ff1b]⟩,⟨2,0x1034eb710ac1a2bb0a1a6,0x1100120111100,[.raw 2 0x17df55f 23 0x503a032b021f021a2018021320111e10040f5513013302]⟩,⟨2,0x14a4ccf0b08a6f2578370,0x101121010001,[.raw 2 0x375ddfd 14 0x1390138012c0224020b0a012d02]⟩,⟨2,0x384ff5bd1640c53df156,0x1100101111200,[.raw 2 0x17dd57f 34 0x733a0539782d052b01f02402210420021f041902120194110610020e01ff1b013802]⟩,⟨2,0x3385f7a99765991544d1c,0x110021000011,[.raw 2 0x35fdff5 24 0x13a02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x1ded35d2d9d589bbe5a4e,0x110101020011,[.raw 2 0x35ddff5 50 0x193a0534142d012b322402210420161d0213061102100a0c4119143a143823360535192d012b022102200c181211040e3c17]⟩,⟨2,0x4415fed3dc2c6ad75f6,0x1120111100,[.raw 2 0x3f5f55f 26 0x6438193719357d2c062b01263c1e0a1d781802ac13013a020c04]⟩,⟨2,0xe9c41d718070fd9978da,0x1001010121100,[.raw 2 0x1f7775f 50 0x143a143823360535192d012b022102200c181211040e3c17193a0534142d012b322402210420161d0213061102100a0c4119]⟩,⟨2,0x469f57b6807c62489121c,0x1001020111000,[.raw 2 0x1f7f57f 27 0x1360219340c2b022a04a6240a210a1f781e781b0a0f6e0e04f115]⟩,⟨2,0x3af4ccba4cb303664e0,0x1000120111100,[.raw 2 0x1fdf55f 23 0xf3a0539142d012b2824021e1018081102102d13012f02]⟩,⟨2,0x1b2889092fc1eb7acd1d6,0x1010020101110,[.raw 2 0x1dff757 14 0x12d0201390138012c0224020b0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2797.length) := [(0x8cd65362f1b11868c020,1,42),(0x10db88e31bbcd5f0b738,3,38),(0x9d96254dce2a273f5694,3,41),(0x580469625a38f8b680e2,11,43),(0x9b565252d585f63f1acc,13,19),(0x22b71f1baaca4ed4d25e,13,43),(0x4b5670559f3a218f07fc,14,26),(0x489ee1941903c809e8d0,14,33),(0xb0bdb9811787989516a64,14,58),(0x2df71db97bdbcb62435a4,16,16),(0xab2d584b4059abe06c00,16,31),(0x29e825a9754e7a5564cc,16,33),(0xa03a92d986a92e856af2,16,43),(0x8ae78a87466b7ac60fd8,17,17),(0x2dea1fb9dd37b468fca58,17,19),(0xc2422f6c627656b68486,17,57),(0x1191a8b44111c67a33908,18,18),(0x16ec6e72066218755678,18,43),(0x555a6195c306717118044,18,44),(0x300951c3334f2d7e2e9d8,18,57),(0x109ce90d92952d8156df90,18,58),(0x18406ef4e95ad2e6e2400,19,19),(0x1370904e3683765a75f70,19,58),(0xc3a23dcd3e4dc3083750,20,20),(0xa8831034cbf4640f5cbbc,20,45),(0x45538dbaa49058214c5b0,21,56),(0xc322eec7cdeafb15d674,22,43),(0x972c1cdfa452ef85e1574,22,51),(0x120730d9850cb7bbe8ae4,22,52),(0x1569bbd034f6e0ccd4c18,22,58),(0x280e6b14e83d69a28a146,23,54),(0x151d96d9d4350b014546c,24,24),(0xfc0265f04eebf43eca0e,24,53),(0x1b4d736f82f0a26233c98,25,29),(0x15130ce0e82bbaa7b2904,26,49),(0x660cf35989ffb450a4c2e,26,54),(0x66ad462885a6ebe039910,28,36),(0x26cd7e54a89151716a00,28,43),(0x621573434b17d197f8580,28,58),(0x18dedb0d845dd25ab9a34,29,29),(0x14a24dfba832b92eeb7a4,29,31),(0x2f284dbda3217f1d880,29,40),(0x4d6f059da69de3c2830,29,42),(0x5de3151ad4873690e186,29,43),(0xc3a417b1b156598d63a4,29,57),(0x57e5f57df7375457607a8,31,58),(0x2977844645991b01af80,32,33),(0x1ffda35a8d73b703a0740,32,36),(0x98bf74384e79d0e9233c,33,33),(0x532f15f9a4d73258e638,33,43),(0x443422cf0b9e581c54834,33,45),(0x7e8917cba597aa957e2b2,33,58),(0x25f31b3e2bd94fdf032e,35,43),(0xd8a82f5dd2832424aa8a,36,38),(0x276996a9457e24ad2c5e,36,40),(0x91257ddc712845c4c33c,36,42),(0x1cdf4730ae614607d31f,40,44),(0x4a834520f5630a1df4c0,41,51),(0x1e06b1c8be6064cbe08b,42,51),(0x1f0bbd414086d24db85f,42,53),(0x710d6df28a01457dbe28,42,54),(0x5772437c127b7e83dee4,42,55),(0x5e24510cd2ab8b908ea6,42,56),(0x8644d5e17b3812ff97ed,42,58),(0x849e2833190d33197f,43,43),(0x27ce379e725c89dcde2,43,44),(0x1c078c658621f7b9b5964,43,54),(0x9792b57ab277a62306100,48,53),(0x2f54921ce91f2377e207e,53,56),(0x158d1678347b3ac736c5d,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2797 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2797

namespace W113Vega13.C08.N2799
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2799
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2799.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x2f5c0cc9a9595ffabe410,0x11021000011,[.raw 2 0x3d7dff5 12 0x1330201360224020b020208]⟩,⟨2,0x17a6babc1fa9f1fe82700,0x12011000011,[.raw 2 0x3df5ff5 8 0x13302013a020b04]⟩,⟨2,0x39126adc0b1f917967a30,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x31a31d53ce458314b590,0x1102100111100,[.raw 2 0x17df55f 8 0x13a020b04013302]⟩,⟨2,0x13ab0796345612da9fd70,0x12010000111,[.raw 2 0x3df7fd5 8 0x13802012c020c04]⟩,⟨2,0x1aaab888c2b2699cfb690,0x1100121111000,[.raw 2 0x17dd57f 27 0x53b05390a3605301e240220021e0219021102100a0b0f17013802]⟩,⟨2,0x75752052241dd9621dd0,0x1102101111000,[.raw 2 0x17dd57f 8 0x12c020c04013802]⟩,⟨2,0x1cb66e78019aae2fa810,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13a02012f02]⟩,⟨2,0x4f2957d965d3dabb52610,0x1001020111000,[.raw 2 0x1f7f57f 27 0x1360219340c2b022a04a6240a210a1f781e781b0a0f6e0e04f115]⟩,⟨2,0x1e067eea5b189645dc280,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013a02]⟩,⟨2,0x81ea29f589b15250e600,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x8e6a39c994c886378090,0x121101010001,[.raw 2 0x375ddfd 23 0x193a19313230012b012832240a201e1d0a116413012d02]⟩,⟨2,0x27ec85fdb9e204111fe20,0x1101021010001,[.raw 2 0x177ddfd 8 0x139020b04012702]⟩,⟨2,0x267d3e94c438030050110,0x1020010101110,[.raw 2 0x1ff7757 23 0x12d02193a19313230012b012832240a201e1d0a116413]⟩,⟨2,0x23b2916eb7e83abce39f0,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x13bf6c539173a6ca25360,0x1101001011012,[.raw 2 0x177dd77 14 0x13b02013a01380130042402230a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2799.length) := [(0x19bea189437b0b9eb170e0,12,30),(0x97d37d58a7cc3fbb46400,12,31),(0x2a6709ca86b09b56ba9ee0,12,52),(0x100d52ab3795cdf6641930,12,53),(0x325ebcdb697df425f1b10,13,59),(0x387549c28b91c91c79ea,14,43),(0x3bb36b423842babafcf80,16,16),(0xb3713d9af5b70521a58e0,16,36),(0xc08d0e39d2e541d15120,16,43),(0xa8aad497e7521db6394e0,16,54),(0x419f5e179d6089e1ab800,16,59),(0x93fdb0ff928873bcf590,17,54),(0x77d9ed940edddb20be9e0,17,59),(0x1d9b3894b086ecb8c373c0,18,36),(0x5e4411bb0de66f329da80,18,53),(0xc76d9ffeb12f9a1c32a80,18,54),(0x3b2f0f31907bd0a247570,18,59),(0x18bb58b4caf05bea50680,19,53),(0x77bc49e297b7a14e8da0,19,54),(0x4afcf1d016eb064162220,19,57),(0x355892ad253fdf73d7e30,19,59),(0x1d76066e18bb876569640,20,36),(0x93bef381e3442531ad340,22,36),(0x2b009afb6556b84f5590,22,43),(0x73efabb14577a22584090,22,45),(0x1ce170beb1c42dadb1a20,24,54),(0xa0adfc9323e79918be1e0,28,36),(0x7c1596fac75c1fcd31220,29,36),(0x12b948a1f41525a7507c,29,43),(0x19740d3e1b2b64eabdf10,29,52),(0x45e6fd3caf159f4bb7cf8,29,53),(0xc807edea41c14aa36740,29,56),(0x81d324d6dc08e8b38f530,29,57),(0xb62f71566a2c288ab15c0,30,34),(0x311fa35f65bfc298a5b80,30,48),(0x264f06a5bcb493a12f220,30,59),(0x98688b6d71f4de91ff480,31,34),(0x2ee7c66d8e163fe8147a0,31,36),(0xa031cc47953edbdb23570,31,48),(0x85fd5f72d7016282153e,32,43),(0x7d01d8181778a1eee2dd0,32,45),(0x69711b5ad13fd21858f10,32,51),(0x339615ef2e1f7d43c57b0,32,59),(0x9803941abc53c45df9c0,33,36),(0xdb9e0e494a0c7011b0aa0,34,57),(0xb99b54fe9b2e4a0e8492,35,43),(0xe650387c615439b387350,35,48),(0xc3515d4908550a2e42760,35,51),(0x2ca74c5ac079dea0fc7c20,36,55),(0x3cf88838e316f2b427474,37,53),(0x9a9ab7e9217d340a005,40,43),(0xda31c488e0e57da6118c,42,53),(0x73d5201cc62ae86dc55,43,43),(0x63a28d476c625ce4a673,43,45),(0xc266736dac154f3145e1,43,48),(0xe618557f650cef6650aa,43,49),(0x1c5d9e31043a891136d45,43,54),(0x167c24c720d56f03223d5,43,59),(0x18dc6007627a820742be0,45,45),(0xa77b4ecaefaa8a4c03478,45,46),(0x33a1fa0b0ef3016f8f4a38,45,49),(0x42b0854498738137b8ae8,45,55),(0x31b34afc4c2c682194100,45,58),(0xd85e3e48bc63bcef81c10,48,48),(0x37734b19b086fa9fc8b28,48,51),(0x21173eb81a6e635aad884,48,53),(0x127874af22be93f0824380,48,59),(0xb1fc508ba88bcdb6aa558,49,52),(0x14f23df07afd3fede2b988,49,56),(0x16f73b7890368a71ea34c0,51,51),(0x2bf59b12d610a099e4990,52,58),(0xc16872224e1d731ee46a4,53,54),(0x169b744f57bced3723a27c,53,58),(0x129576a4d1530eaf7ec318,54,54),(0x220b6b2e37b07a33c277a0,57,58),(0x6afe3dfb87e0fce5803e8,59,59)]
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
theorem conclusion : AffineWireTree.Solves t2799 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2799

namespace W113Vega13.C08.N2801
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2801
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2801.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x205816f0b409c0d4,0x12011000011,[.raw 2 0x3df5ff5 8 0x13302013a020b04]⟩,⟨2,0x10bdf6519e2e9e06,0x1100120111100,[.raw 2 0x17df55f 23 0xf3c1439012b1e24021e081808110a10460b2813013302]⟩,⟨2,0x19e0ba0ddee9de00,0x12010000111,[.raw 2 0x3df7fd5 8 0x13802012c020c04]⟩,⟨2,0x14953b50166807ea,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x12b93e43fcc06d1e,0x1102101111000,[.raw 2 0x17dd57f 8 0x12c020c04013802]⟩,⟨2,0x879cbd2e1f88228,0x1001010121000,[.raw 2 0x1f7777f 29 0x13602233b0a34022b1e2412210a200a1d04130a110410140e50015519]⟩,⟨2,0x4b8b8aa7d4e9f95c,0x1001020111000,[.raw 2 0x1f7f57f 27 0x1360219340c2b022a04a6240a210a1f781e781b0a0f6e0e04f115]⟩,⟨2,0x10329229342a0490,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013a02]⟩,⟨2,0x13e8c644fb4ba23c,0x10210000111,[.raw 2 0x3df7fd5 10 0x138022404012c020c04]⟩,⟨2,0x19ef8601ed37ad6,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0x3bd4cd3c1a116b4,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13a02012f02]⟩,⟨2,0x5bae6b68af1f67a,0x1100121111000,[.raw 2 0x17dd57f 12 0x1360224020b020608013802]⟩,⟨2,0x37d86aaf3971094,0x121101010001,[.raw 2 0x375ddfd 23 0x193b193a3230012b01280a211e1d0a11320c6413012d02]⟩,⟨2,0x1a33284a0089945e,0x1121101010001,[.raw 2 0x175ddfd 24 0x193b193a3230012b01260a211e1d0a1201fa0c6413013c02]⟩,⟨2,0x1591cd6a5c576616,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x11091518c0d87342,0x20010101110,[.raw 2 0x3ff7757 24 0x13c02193b193a3230012b01260a211e1d0a1201fa0c6413]⟩,⟨2,0x3e6250ea8446b6c,0x10010201110,[.raw 2 0x3df7f57 19 0x13c02032b022a0128192514130a1214117d0f]⟩,⟨2,0x23a1f647c58e9342,0x1020010101110,[.raw 2 0x1ff7757 23 0x12d02193b193a3230012b01280a211e1d0a11320c6413]⟩,⟨2,0x33a336eebb0a638,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2801.length) := [(0x7bf864e852080a34,1,14),(0x4ed0d870d5c5344,1,17),(0x2737438da839a6fc,1,24),(0x395b9fd1053ab49c,1,29),(0x64d8e9e79441cee2,1,59),(0xd6da79d21a5311b0,3,3),(0x7c8dc0dad5a70ab7c,3,11),(0xca49896cf51fc5c,3,31),(0x3dcd8b7504831ea8,3,32),(0x6cdfbf0efca48c198,3,35),(0x17b5848e9d6fabf44,3,36),(0x1a3706c8d3a18832,3,43),(0x1ec1399cc29f5926e,3,48),(0x20eba602d08ac0b60,11,11),(0x109c4105e56d98378,11,16),(0xb28cff032bb54f06,11,53),(0x237bdcf1aa1d2fc8,11,54),(0x1ee7945cc1f824804,12,52),(0x5337f318fb60bd04,12,56),(0x2669230ccce5892,13,43),(0x51a080178780042e,14,49),(0x1370253fb7a6c5b34,16,36),(0x396ec1fe0ee5076,16,43),(0x4ed49832c3a775b8,16,54),(0x25ea28207a8935c8,16,57),(0x913cd92090b0281a,16,60),(0x109d0e6099437078,17,36),(0x93d61307a1725224,17,54),(0x1a41bbc7b2e11298,17,58),(0x184e158a5e0a9955c,18,36),(0x25dbddcc369f5e0,18,43),(0x71872a42dbacd032,18,57),(0x3dde3bf2d4b918d2,18,60),(0x2bceebd84463c588,19,54),(0x1aa86c03b3ce0e2e,19,57),(0x3d796e761c02c076,20,60),(0x1c25bd758f2601c,22,43),(0x2ae9c9017c6a8c,28,43),(0x5e382792035541a,29,43),(0x7eff1ddd559c9a72,29,52),(0x35e3a9c11e27f2ac,29,56),(0x7933402251227eb8,31,36),(0x1725b3665ebdbc6,33,43),(0x13fa78267863a52de,34,57),(0x188bf9016ec3fcc44,35,53),(0x9be826756df2c0c8,36,44),(0x1f421c8c6e6d67ca6,36,54),(0x208fce1525a9a0458,36,55),(0x140f59c05dadce462,36,60),(0x3a37af3dd9d854,43,43),(0x18713d43bbde1bef,43,45),(0xbee9a748bf38650,43,48),(0x15bc42ea62381353,43,54),(0x6b175c5537efe9b,43,60),(0xa8ce7f0bcb207d3a,45,45),(0xea814f9ee071caf1,45,46),(0x93885f4b934051e6,45,49),(0xe34ae9880645b4b9,45,55),(0x2288a4af97f2f1147,46,60),(0x2aafe3d28e3840fe,48,48),(0x17dabad487622664a,48,51),(0x1b24eb1f9a3b2ea2,49,52),(0xf03b05598e310c31,49,57),(0x58abb410574fd86c,50,50),(0x43989d260a93c2ff,52,54),(0x1795474b96a51274d,52,58),(0x50ef22ef1b6731f9,53,59),(0x10b2bed3efcc641a6,54,54),(0x7876fdeeebe53c07,55,57),(0x783f627a8912f2fa,56,59),(0x4ad7e77c300790fc,58,58),(0x10e770ba9d31b5cb5,58,60),(0x115156d9c98749816,59,60)]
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
theorem conclusion : AffineWireTree.Solves t2801 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2801

namespace W113Vega13.C08.N2802
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2802
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2802.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xb044164bd0d2f5f2,0x12011000011,[.raw 2 0x3df5ff5 8 0x13302013a020b04]⟩,⟨2,0x208bf3467a678c826,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x2e7edaeece524848,0x1102100111100,[.raw 2 0x17df55f 8 0x13a020b04013302]⟩,⟨2,0x677d0908cb637bf4,0x1100120111100,[.raw 2 0x17df55f 12 0x1360224020b020208013302]⟩,⟨2,0xf65a04736e39e670,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,0x574299760bb1d418,0x1101001210001,[.raw 2 0x177ddfd 8 0x13c022304012702]⟩,⟨2,0x24ae6e68edaefb82,0x1101001210011,[.raw 2 0x177ddf5 12 0x13c0223020106013b020304]⟩,⟨2,0x20af1a75237ca4bea,0x1001020111000,[.raw 2 0x1f7f57f 27 0x1360219340c2b022a04a6240a210a1f781e781b0a0f6e0e04f115]⟩,⟨2,0xa9ec33ef947808e2,0x1001010121000,[.raw 2 0x1f7777f 29 0x13602233b0a34022b1e2412210a200a1d04130a110410140e50015519]⟩,⟨2,0x303119242934f7e,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x3a015fb60d0fef0a,0x10210101100,[.raw 2 0x3df775f 10 0x13b020304013c020104]⟩,⟨2,0x49d70123e46f08fe,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13a02012f02]⟩,⟨2,0x1d7377afbfa8aac0,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0xdc5e8db44ae9b9ba,0x10210101110,[.raw 2 0x3df7757 6 0x12702013c02]⟩,⟨2,0xb47c0a317e9cd156,0x1101201010001,[.raw 2 0x177ddfd 6 0x13c02012702]⟩,⟨2,0x5c6269a9f8f91d86,0x121101010001,[.raw 2 0x375ddfd 33 0x2f73c7d3b193a7d377d31019630052b062804266e2001d21d281c078419012d02]⟩,⟨2,0xa107ad37eb97ae6c,0x1020010101110,[.raw 2 0x1ff7757 33 0x12d0202f73c7d3b193a7d377d31019630052b062804266e2001d21d281c078419]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2802.length) := [(0xa7eaa524cf09fff48,1,17),(0x1162e4db0d0964ec0,1,19),(0x62758b2283c7d5d4c,1,29),(0x6b35845f91b7bb42c,1,54),(0x7b73c6501861718fc,3,3),(0x52fe9c14819b675ab0,3,11),(0x5c45ad511e32ded0,3,18),(0x99272dca0cf35f74,3,31),(0x4133e58ce75f86693c,3,35),(0x704e804f0260b51f30,3,36),(0x12abfc7851d7d33f4,3,43),(0x783f0c7f5ab8c9fd0,3,48),(0xd48cad16b885498dc,11,11),(0x645c8adc41076944,11,16),(0x60e2536fc3b8c6aa2,11,54),(0x1e1a0a1d9d2b5fe9c,12,43),(0x4fd24c55b9f97d38,14,14),(0x1b78e6b45b087e116,14,45),(0xc36f7795c1b1b604,14,60),(0x934b034ea47b6b9b8,16,36),(0xeaa89d55075816b8,16,45),(0x29f3fce30ee831ee4,16,53),(0x715de62aa99898f4,16,54),(0xcdfecc03cc684eda,17,56),(0x48f8ae3643881121e,17,60),(0x2baaffaa80a4aac08,18,36),(0x41fad257123147e,18,43),(0x3e9facd351d35d9b6,18,57),(0x154e4ebb6ef45da18,19,53),(0x399bdc66b73470ae,22,57),(0x50093e11d01c04fa2,24,45),(0x463286e712d0528a,29,43),(0x5bcd456506ad8796,29,52),(0x2bc5bb8dae65a3c2a,29,56),(0x49b92610b9202cba6,30,54),(0x17a88d24a308f01a,32,55),(0x1688c3186d8f4d1b2,32,56),(0x3989be9a2f5a17570,33,45),(0x56953df4d0028f944,34,36),(0x52a26cb3d4e1b9ac,34,43),(0x41a672672bc0a6a2e,34,52),(0x726a91c9cb7aef74e,34,57),(0x10de48ed18caf3ec08,35,36),(0xe162c0a6a96c3fc34,35,50),(0x39aa7cd6a53934574,35,51),(0xb5ea67ef0977832c,35,53),(0x8599c7002b678fe48,36,36),(0x1d3e64ea3d69c86166,36,44),(0x18cce884f28e2f58e,36,48),(0x3e5d79c62b9d56ce4,36,59),(0x15b7d07a4033cc0,43,43),(0x3c10761d6cbd89e9,43,45),(0x95df2771350ff5d,43,46),(0x3d629d38da3ddfec,43,48),(0xa6e963328ef05fa0,43,54),(0x11922a9c5cbf0939,43,58),(0x10421235149afa5157,44,54),(0x74eb687a9515d9493,45,45),(0x10cea2b281cb080198,45,49),(0x81902e95be898896e,45,52),(0x29ec4024d337a98d7,45,56),(0x480011c3205f7ce3d,45,59),(0xc9e4694cdcd60a24,46,51),(0x51e3ec625e8f87ba5,49,52),(0xa6579cd95cb5fe86d,49,57),(0x859c9f7e3ab0851bc,51,51),(0x23a0ce0e499e0893e,51,60),(0x3a4e3b8ffcb842564,52,58),(0x1f92839cc14fa1c1a,53,54),(0x2e571ca46bfdf3bd3,53,59),(0x6bedea100e345b752,53,60),(0x738617ce33b9425e6,54,54),(0x8b9f575426fa943fc,56,59),(0x3e2c85164628093ca,57,58),(0x557d5f46ce4df1e5c,58,58)]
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
theorem conclusion : AffineWireTree.Solves t2802 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2802

namespace W113Vega13.C08.N2803
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2803
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2803.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,47119,0x21011000011,[.raw 2 0x3f75ff5 13 0x133021939012b0126320c1909]⟩,⟨2,0x3346c,0x1021011000011,[.raw 2 0x1f75ff5 11 0x12e021939012b01261907]⟩,⟨2,10642,0x11021000011,[.raw 2 0x3d7dff5 12 0x1330201360224020b020208]⟩,⟨2,45244,0x1100120111100,[.raw 2 0x17df55f 12 0x1360224020b020208013302]⟩,⟨2,54182,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,51445,0x1120100111100,[.raw 2 0x17df55f 13 0x1939012b0126320c1909013302]⟩,⟨2,66427,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,0x1d2b3,0x1001010121000,[.raw 2 0x1f7777f 31 0x136027d39019634062b012a01fa240a213c203c1d0a10320e02ac0202ac17]⟩,⟨2,0x1b5c7,0x1001020111000,[.raw 2 0x1f7f57f 27 0x1360219340c2b022a04a6240a210a1f781e781b0a0f6e0e04f115]⟩,⟨2,17115,0x110101020111,[.raw 2 0x35ddfd5 31 0x7d39019634062b012a01fa240a213c203c1d0a10320e02ac0202ac17013602]⟩,⟨2,35841,0x110121000111,[.raw 2 0x35ddfd5 27 0x19340c2b022a04a6240a210a1f781e781b0a0f6e0e04f115013602]⟩,⟨2,46218,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,96625,0x10210000111,[.raw 2 0x3df7fd5 10 0x138022404012c020c04]⟩,⟨2,87569,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2803.length) := [(8582,0,0),(15966,0,1),(15277,0,2),(15822,0,3),(16742,0,4),(17098,0,5),(16751,0,6),(16586,0,7),(16820,0,8),(16990,0,9),(16376,0,10),(16893,0,11),(16619,0,12),(8434,1,1),(16969,1,2),(16858,1,3),(16362,1,4),(16016,1,5),(16405,1,6),(16674,1,7),(16289,1,8),(16239,1,9),(16824,1,10),(16409,1,11),(16555,1,12),(8563,2,2),(16940,2,3),(15529,2,4),(16503,2,5),(16694,2,6),(16723,2,7),(16595,2,8),(16549,2,9),(16889,2,10),(16550,2,11),(16744,2,12),(0x1424f2,2,57),(8481,3,3),(16278,3,4),(15976,3,5),(16391,3,6),(16771,3,7),(16338,3,8),(16276,3,9),(16829,3,10),(0x8af53,3,11),(16621,3,12),(39813,3,19),(0x3bdaae,3,35),(0x597902,3,36),(3890,3,43),(0x29671b,3,48),(8662,4,4),(16116,4,5),(16773,4,6),(16846,4,7),(16393,4,8),(16545,4,9),(17044,4,10),(16565,4,11),(16819,4,12),(8763,5,5),(16511,5,6),(15750,5,7),(16756,5,8),(16734,5,9),(15636,5,10),(16263,5,11),(16105,5,12),(8204,6,6),(16105,6,7),(16359,6,8),(16261,6,9),(16273,6,10),(16070,6,11),(16278,6,12),(0x9a68d,6,57),(8367,7,7),(16200,7,8),(16140,7,9),(16584,7,10),(16577,7,11),(16407,7,12),(8280,8,8),(16504,8,9),(16038,8,10),(16467,8,11),(16249,8,12),(8225,9,9),(16006,9,10),(16407,9,11),(16171,9,12),(8433,10,10),(16117,10,11),(16453,10,12),(8402,11,11),(16302,11,12),(0xcc156,11,49),(0x13c3e7,11,54),(48952,11,55),(0x5e510,11,57),(8178,12,12),(0x18b0c,12,31),(0x42af2,12,35),(0x3f031c,12,52),(1678,13,43),(0x8ed43,15,36),(67737,15,54),(0x30aed,15,57),(0x29b1d,16,36),(3188,16,43),(68886,17,51),(0x5c628,17,52),(0x25cb8,18,45),(0x18bd4,20,52),(0x62530,22,36),(0x1f893,24,53),(0x2e32f,24,54),(6131,25,43),(12870,25,54),(61323,26,54),(45376,29,45),(0x4d9e1,29,53),(0x5b232,30,54),(83278,30,57),(11383,31,43),(0x562e5,31,57),(7024,32,53),(0x82501,32,57),(24054,33,43),(0x398c4,33,57),(50065,35,43),(0x50d23,35,55),(0x82b1a,36,39),(40922,36,43),(0x7990f,36,45),(0x149be2,36,48),(0x9710a,36,53),(0x123011,36,54),(0x93b59,36,55),(0x16e4eb,36,57),(231,40,43),(1270,41,43),(23825,42,53),(249,43,43),(21626,43,45),(92474,43,54),(0x1b2db0,45,49),(0x1645b4,45,54),(0x156ae5,45,56),(0x1ee469,45,57),(0x726fb,46,52),(33473,48,48),(51989,48,53),(0x1141e0,48,56),(0xbb94b,49,52),(0x86c2d,49,53),(0x954e8,51,51),(11076,51,53),(0xc2845,52,55),(0x1e0fe7,52,57),(0x70135,53,54),(0x1c645,53,56),(0xad424,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1245,![13,-3,-9,3,-7,-12,-22,24,7,6,-12,40,0]),(15878,![2,0,-2,4,-1,0,3,-1,-1,-1,0,1,0]),(536,![16,-16,-7,-19,-20,40,5,-17,15,16,-25,3,-8])]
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
theorem conclusion : AffineWireTree.Solves t2803 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2803

namespace W113Vega13.C08.N2806
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2806
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2806.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xc9dd4ea4a19e8b18e,0x110101020011,[.raw 2 0x35ddff5 27 0x193a1938192d012b32240221201d02190210280150150136020204]⟩,⟨2,0x1fc251f4d698e7b840,0x1020010101110,[.raw 2 0x1ff7757 29 0x12d0223393c38143723314630012b322406211a1d0418041208116919]⟩,⟨2,0x64abaa793dba6a5fa,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x1244ac0a33dc0ad31e,0x1021010000111,[.raw 2 0x1f77fd5 25 0x131020f380537053605330530052d0a240a220620041d1415]⟩,⟨2,0x836b865f7b9b127aa,0x11010002111,[.raw 2 0x3d77fd5 6 0x13702013802]⟩,⟨2,0x181d22c18c5a86261c,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0xede6eb1b22ac65b9e,0x1100120111100,[.raw 2 0x17df55f 25 0xf3a0f380534012b021e0e1802110a10280b14012815013302]⟩,⟨2,0x36e1f1231bb11a31b0,0x11012000011,[.raw 2 0x3d77ff5 31 0x13302143a1e3805350534192d012b3224022102201e110210020e1e01501b]⟩,⟨2,0x1b33acec5664120ba4,0x121101010001,[.raw 2 0x375ddfd 29 0x23393c38143723314630012b322406211a1d0418041208116919012d02]⟩,⟨2,0x4394269231dadc528e,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x69c408dba2b44da08,0x120101111000,[.raw 2 0x37dd57f 25 0xf380537053605330530052d0a240a220620041d1415013102]⟩,⟨2,0x127bc6fb6c690d38a8,0x110021000111,[.raw 2 0x35fdfd5 21 0x13a0201040a3605330a24021d0418021202100f0f]⟩,⟨2,0x416ee97ae64ba7ba2,0x1100101112000,[.raw 2 0x17dd5ff 6 0x13802013702]⟩,⟨2,0x2f722bb75a7dac129e,0x1001010121100,[.raw 2 0x1f7775f 27 0x136020204193a1938192d012b32240221201d0219021028015015]⟩,⟨2,0x3124ea7247822f9f0,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0x75f4fadfd02d1a160,0x1000120111100,[.raw 2 0x1fdf55f 27 0xf3a0f380534142d012b2824021e16180211021014013c17012f02]⟩,⟨2,0x3bc14410816ab3fc12,0x1001020111000,[.raw 2 0x1f7f57f 23 0x13602193a1934012b012a32240a210a1e141b0a106413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2806.length) := [(0x1a63b89a29150ee6894,1,18),(0xc95d9bc0b0c48669e4,1,19),(0x19bebe605e72f32e34,1,20),(0x19be56639692720dc,1,40),(0x8ea49f0516527f72a,1,42),(0x3651515e4e93b71f60,3,43),(0x236fadb74d487d892a,11,43),(0x20c2b0723fd161bdec,14,14),(0x67075b0f6c5f296d6,14,53),(0x6d14f3591a1b2305f6,14,56),(0x18ff3cc3b170baf60,16,16),(0x3509999ba27374e274,16,31),(0x303191e2d42ca0216c,16,45),(0x22bdcda40923831944,16,55),(0x12992d6b96c7840a88,17,17),(0x25269e23b16c752e0,17,43),(0x197e6657ee583a3a62,17,50),(0x31b621dc9565a3d5e6,17,52),(0x47c440445e4e7bac4a,17,53),(0x30eda9d1eadc5ec10,18,43),(0x1a8f7b64fda9882a3a,18,51),(0x4525ac38f0a300fefe,18,52),(0x26616456b590cf5e76,18,53),(0x180f6e28aa4fdb52a6,18,54),(0xc8ea4306cf8762dfaa,18,56),(0xe54e563726cdec8ece,18,58),(0x851d1ecca23cb8d6e,19,52),(0x339a5cb06a7bd0835e,19,54),(0x95af8ba72c5bf77be6,20,45),(0x4ea13c891175c1eb8,22,43),(0x2a1c95b25e845b9142,22,58),(0x4b989e4a60104093f8,23,54),(0x2efd2f03545135abca,24,45),(0x260193ab38a29c1800,24,53),(0x858339f6d1bd74bea4,24,54),(0x58e9dcf22dd9dff0e8,25,55),(0xcb1b71fa336c0a1c,26,54),(0x8fb78296d8697dbc,27,54),(0x4049e4ceb3b7bb7f76,28,51),(0x6f3f2e6e36ec21f5fc,28,56),(0xbeb98c4cbb851c04c,29,29),(0x8721a378ac65daad0,29,31),(0x9a395d1163c462af0,29,43),(0x4346cc5d95ec75068a,29,51),(0xf33c516cb610c8adc,29,53),(0x4f85ecbd469d89af68,29,56),(0xcdeadb6bcf9764372,31,47),(0x5cb91082ae1d8f1ef6,31,48),(0x14bdc9da59a085b996,31,54),(0x759826b64b5d7f1f00,32,36),(0x775bdb30560e577784,33,56),(0x7c398f19f0b88b508,34,43),(0x136277e25f9a3d4e3c,35,43),(0x578726fdb06b1e6b70,36,45),(0x32fbc5ce7a7aa1a88,38,53),(0x52b3f8d7f68b0787e,38,56),(0x130a323c039941f64,40,56),(0x86bed8dbe6acb9081,41,54),(0x8e42fb1d1629664e4,42,53),(0x686db7da460231cb2,42,56),(0xb9d9dc46e88b6579f,43,45),(0x40f490c393f1ba667,43,48),(0x6b148448fb6cf9c4,43,49),(0x8960cee3226285095,43,54),(0x1343ab96b09357449f1,45,45),(0x8bec2f34c7f1d7dd14,46,53),(0x438643820860f50fd0,47,47),(0x32eb88f98e86c9b291,48,48),(0xdfa6ffe9f7d3e8e67b,48,53),(0x12ca4eb39893d2c9bbb,49,52),(0xb018b3f0c1c6a6711f,51,51),(0x252a60cd4eb66002de,52,55),(0x5e83a76391000a59a5,53,54),(0xc85d0e6995915ad592,55,58)]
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
theorem conclusion : AffineWireTree.Solves t2806 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2806

namespace W113Vega13.C08.N2807
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2807
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2807.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2290535f6a1cf9aabde58,0x1021010000111,[.raw 2 0x1f77fd5 25 0x13102143a1e3805361e331430012b1620021d021c0c103c15]⟩,⟨2,0x230d29f3fa182e62c1278,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x243d6ee3fdf8c0af13e0,0x1100102111100,[.raw 2 0x17df55f 8 0x138020204013302]⟩,⟨2,0x3faf4057862aa26e096a8,0x11012000011,[.raw 2 0x3d77ff5 8 0x133020138020204]⟩,⟨2,0x10c2919ef94e7caaa5d8,0x111021000011,[.raw 2 0x357dff5 10 0x12f0201360224020206]⟩,⟨2,0x5814017893499457cdb78,0x1001020111000,[.raw 2 0x1f7f57f 27 0x1360219340c2b022a04a6240a210a1f781e781b0a0f6e0e04f115]⟩,⟨2,0x8374cd17d23b6e86e6c0,0x1001010121000,[.raw 2 0x1f7777f 31 0x13602053905350534012b322404210a20081d021102100c0e14022801321b]⟩,⟨2,0x118e283ec5a2dc7a0faa8,0x1100120111100,[.raw 2 0x17df55f 12 0x1360224020b020208013302]⟩,⟨2,0x53a7d6d4438c769a8868,0x120101111000,[.raw 2 0x37dd57f 25 0x143a1e3805361e331430012b1620021d021c0c103c15013102]⟩,⟨2,0x2efd0ec84e5e88afa4a0,0x121101010001,[.raw 2 0x375ddfd 29 0x23393c38143723314630012b322406211a1d0418041208116919012d02]⟩,⟨2,0x72c3344d8a65fd696f18,0x1001010200111,[.raw 2 0x1f77fd5 25 0x13202143a1e3805361e331430012b1620021d021c0c103c15]⟩,⟨2,0x2d469d691bac0bd20d7f8,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x191610d00451db5155900,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1360224020206012f02]⟩,⟨2,0x1a75f074c6130aa7521e0,0x1100101112000,[.raw 2 0x17dd5ff 6 0x13802013702]⟩,⟨2,0x14b04be2aa7e64b25d330,0x1020010101110,[.raw 2 0x1ff7757 29 0x12d0223393c38143723314630012b322406211a1d0418041208116919]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2807.length) := [(0x34d811d1ee431ad20a500,1,18),(0x12cc32085f1ed195bb4e2,3,43),(0x97086dd29ee90dd9bae60,11,18),(0x694db5156d38e50c754b8,13,58),(0x2f3f476e3d65f495a6710,14,14),(0x51d0ddee5b06b5e9c400,14,17),(0xd52740d10896f11f6de,14,43),(0x496e69825bfc3c6144bf8,14,58),(0x40de70d210c366cf25140,15,45),(0x4b23046ac1a7446cb850,15,58),(0xae196ac73101133073e0,16,16),(0x3749d81fe036bf7e6ed20,16,31),(0x5185091a5ebf1cd12298,16,43),(0x68a785199da751d7c7ed0,16,55),(0xd68813b09df7f29b4000,17,19),(0x14a76509f351c1f75b30,17,56),(0x982959f27e08fc4dda88,18,43),(0xa177dd7dbad6bf1a016a0,18,52),(0x500fc90f150e8e786aa74,18,53),(0x31d8babd1843eb5502228,18,56),(0x9035a9ba1bdb3371b47d8,20,45),(0x1ca5ee912befd682a1854,20,53),(0x4dda2a8b876b57f4a7338,21,45),(0x121368843b666320f2a80,22,45),(0x18fc8812aae463c99cab0,22,52),(0x160ba5345d803c2c73e88,23,53),(0xc90890f9dd39c02b2620,24,35),(0x10a7c4aa668640b86608c,24,53),(0x648bf6c24efaf98413be8,24,58),(0x1ea5de8f8d6ddd776ee88,25,55),(0x4b23046ac1a7446cb850,25,58),(0x3636b816367a416aabf8,27,51),(0xff048f705c0991fb9294,27,53),(0xd5cc9019cec303cdf1040,28,36),(0x7266a9599daf59dac9d08,28,56),(0x4b6ade3ae0bf78762810,29,31),(0xded180728b63cfbaaf0c,29,43),(0x6434d6d4c425dfb5106bc,29,53),(0x71d2a7f7fab63263fd5e0,30,36),(0x90ddb5ff96d4b48578cc0,30,48),(0x173be7d03ac0668acd7e8,30,55),(0xdc2ed780d2e264a147918,30,58),(0x39901d9784fc898410f0,31,31),(0x11be152070227d3363c0,31,42),(0x8ebcb5d8389ebf4197ea8,31,48),(0x134b855b13d12efc60578,31,51),(0xeb36f9ad47890a2c9ad0,32,32),(0x523928a5788756c3e1b90,32,36),(0x3a704e1aa0892758a1d4,32,43),(0xf5c49235b627fb54dfd8,32,45),(0x160ba5345d803c2c73e88,32,51),(0x110b0a341d9d6be3995c0,33,36),(0xb8908962361aeaaa8c5f8,33,56),(0x324c01a87fa09d84d010,36,42),(0x4448db4b583bd6dcd700,38,45),(0x1697edf0f292dfa3ed04,38,54),(0x384e77e927079d2442f4,38,58),(0x24a3546c7ab0b70affd,40,43),(0x645971ba844c43805dd8,40,53),(0xcd0bedfee69b8554194c,41,54),(0x441c6426d422d4357364,42,51),(0x4f009184196078f82698,42,53),(0x2322999e51cf1678af46a,43,45),(0x92d2c9f17e00f730ea9d,43,48),(0x5d2370e1495df5350e07,43,49),(0x16b75670ca0aa0f8a17cc,43,54),(0x12a549a8f17f40f3867ff,43,55),(0x9acbc71547987fac0ec,43,58),(0x46fbe01592b7c7efb630c,44,48),(0x4751662e23823008c6574,45,45),(0x493776f92de1d3c4794f8,47,55),(0xf28d64649fe135022d904,48,48),(0xb591de6556dd6826b268,48,54),(0x6e3a3a05d3812cde438a8,49,52),(0x976f095ad74f5876d68fc,51,51),(0xa4955719ec9b5d687fff0,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2807 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2807

namespace W113Vega13.C08.N2808
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2808
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2808.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x4476b434edcd8d911cf04ca,0x11012000011,[.raw 2 0x3d77ff5 8 0x133020138020204]⟩,⟨2,0x10dea255c6cbb6e6f822c8,0x11012000111,[.raw 2 0x3d77fd5 8 0x133020204013802]⟩,⟨2,0x266a7b38c2e30958a1ecc78,0x1021010000111,[.raw 2 0x1f77fd5 25 0x131020f380537053605330530052d0a240a220620041d1415]⟩,⟨2,0x3be5297e14d5149e504df34,0x2011010000111,[.raw 2 0x3d77fd5 6 0x13102013802]⟩,⟨2,0x2542a32424842a155627d68,0x11021000011,[.raw 2 0x3d7dff5 12 0x1330201360224020b020208]⟩,⟨2,0x144231ab2c4185a7ec9e4d4,0x1001010200111,[.raw 2 0x1f77fd5 25 0x132020f380537053605330530052d0a240a220620041d1415]⟩,⟨2,0x3258528ad93df13bb9817c6,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x3b8c9fe63ef224347af72e0,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xabc30c8efe175cac5fd2cc,0x120101111000,[.raw 2 0x37dd57f 25 0xf380537053605330530052d0a240a220620041d1415013102]⟩,⟨2,0xff29f2e04d4d39eea7456c,0x1100102111100,[.raw 2 0x17df55f 8 0x138020204013302]⟩,⟨2,0x11db0b0d850c79d96a7429e,0x111021000011,[.raw 2 0x357dff5 10 0x12f0201360224020206]⟩,⟨2,0x3d19c3d6834ea2ba6d0cba6,0x1001020111000,[.raw 2 0x1f7f57f 27 0x1360219340c2b022a04a6240a210a1f781e781b0a0f6e0e04f115]⟩,⟨2,0x14cf748eddff66dfba8b324,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1360224020206012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2808.length) := [(0x62c5d329469943f332c624,13,43),(0xa09542ab7b395abdd517ea,13,49),(0x889c390c8aee281d719d07c,13,57),(0x2f40ae53d690d1f06edd1f8,15,29),(0x4a8546484908542aac4fad0,16,16),(0x3edcc8e3f4415bd789bb1c4,16,20),(0x1755f17c9afba9269ddc06c,16,33),(0xd25bd3de480284bb7b2aa8,16,43),(0x1a286bd2215e1546d8dc5e4,17,17),(0x62d7377b7039cee7580c620,17,19),(0x111d42f81bdc9c4b0df9a8,17,43),(0x89a7861d167179ae0c2c020,17,56),(0x132ebb98bf2009334eebabe,17,57),(0xe267b532bffaa78f06ce0,18,43),(0x900c51c058df5222760998,18,48),(0xd3f4b1f3ed52fa54a7b446,18,53),(0xb6ff8fea81ef081d4520cd0,18,57),(0x1362894b0aafe83f50724f8,19,24),(0x11078f9379d99622c1a16c2,19,52),(0x530bb78afdb3d6820ca9e22,19,53),(0x273e75195a376a0128e6b4,20,25),(0x14c56fd1b3c17f9da04e784,20,30),(0x1e4edc09603f475bcfa5014,20,32),(0x5bd78c0aa81d2709dbe66,20,43),(0xbbb8731b6d30ecb082c18ca,20,52),(0x6dba1cab9563112444e19d0,22,36),(0x57dbd1e19a1047be78651a,22,43),(0x7ac47690de3afc49e6fc6e8,22,52),(0x34f162bbeac6dd1732e444,23,29),(0x9ceea62ddda10582d5783c,23,53),(0x49647e5b014c5f4bb1a3a44,24,34),(0x3a91dd03b02e53b6476810,24,53),(0x4aa6f192ad0f73b09f0e240,24,54),(0x784f4a06314edf200812dc8,25,29),(0x2bde0989d18d3c9db09a5c0,25,49),(0xa3c434e673362022dce37e6,26,54),(0xde9857c0e3de67b691bc0,27,54),(0x7ffce1a00929951198d1504,27,57),(0x221058a642934a239667fb0,28,32),(0x12c3ad58d4bcc657c3623a64,28,36),(0x4db397ed3725f3842fb4f0,28,43),(0x5328c243460d12e310c00be,28,48),(0x4955126b2fa71a7df44f0b8,28,57),(0x34077cfd704723aa05290dc,29,31),(0x34f9fa2eba41105630d856,29,38),(0xc01b217b721f656bd9e12,29,40),(0x6245a8901f569cee4f004,29,41),(0x1d48035f6ee4389ff85710,29,42),(0x38e0e34bbd3dd401e8b166,29,43),(0x1594b4bff875d525e0f3012,29,57),(0x738a5309bff85ca9449e86,30,51),(0x135a169888bbf01da1e201c,32,32),(0x18faa7d35b8e4ffba10922,32,40),(0x1ad679f657b3a67aeef8efe,32,51),(0x4e869b8d1b20f53fff6ae4,33,43),(0x841cca0ac9665480b79a542,33,45),(0x1cf405424eb592c8a7162a6,33,56),(0x17948af255ed1dd457e670c,36,38),(0xe278765a6df2891684ee42,36,40),(0xe8a5e6cb640b1328c97bdd,38,45),(0x335f922b69b66d29307c4c,38,57),(0x8516b8fdf42cd840bad9a2,39,39),(0x16197eaf80993fd1d8bb0d8,40,53),(0xed5f4920d0d7210d4e81e8,40,54),(0x4ef3571baf217eb610be12,41,45),(0x4d2df6a17a3dcf87f4274e,41,51),(0x346b1f42ee30c8356cb8ad,41,55),(0xac6bbd664131a75629f11,41,57),(0x3e9eeb9cc386fb64763a44,42,53),(0xa1f3bac64b709178d305ef,42,57),(0x17a593ec3e35156c930fd,43,43),(0x9cc2a20292fa5fb17f35c6,43,54),(0x1fef2134e400f9814289eca,43,56),(0x2a9a7111ba8e2efcef93156,44,44),(0x5a8752431addb48935c57e1,44,48),(0x1b89e37d67038e3973e361e1,45,45),(0x857b40f39b7e473ca6c1d21,48,48),(0x2e551f2cfaa57465954e9ec,53,53)]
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
theorem conclusion : AffineWireTree.Solves t2808 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2808

namespace W113Vega13.C08.N2809
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2809
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2809.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xd82f658a79d8f662c78,0x2011010000111,[.raw 2 0x3d77fd5 8 0x131020137020304]⟩,⟨2,0x4292a36bad9a038b48c0,0x1021010000111,[.raw 2 0x1f77fd5 25 0x131020a37053605330530052d0a240a220620041d1e031415]⟩,⟨2,0x3244085bbaf5b5cad538,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x25e68fc84518bae947e8,0x1100102111000,[.raw 2 0x17df57f 10 0x1370203040133020204]⟩,⟨2,0xb32ea76f039667a8e608,0x11012000011,[.raw 2 0x3d77ff5 31 0x1330201af3701af2d072b0421481f0419021502120192110210040f02ed17]⟩,⟨2,0x29602276fd7bbcc13060,0x11021000011,[.raw 2 0x3d7dff5 31 0x1330214370f360535052d012b02210220081f0c1802110810040e280b281b]⟩,⟨2,0xe4ce04fe018ea3920b00,0x1001010121100,[.raw 2 0x1f7775f 24 0x136020204019637019633062b012946213c1d3c1002c50f]⟩,⟨2,0x34f84d5ab9f1f7e356e8,0x1100120111100,[.raw 2 0x17df55f 31 0x14370f360535052d012b02210220081f0c1802110810040e280b281b013302]⟩,⟨2,0x44d57500da2d84ef4c20,0x110101020011,[.raw 2 0x35ddff5 24 0x19637019633062b012946213c1d3c1002c50f0136020204]⟩,⟨2,0xf84c3e03a02c1ab44638,0x1001020111000,[.raw 2 0x1f7f57f 29 0x13602029337193402932d0c2b022a0a21781f0a1e01e61b0a0f04f115]⟩,⟨2,0x5db3bc7f2aa1064e8990,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x5ae61b8acf72e30c50,0x11012001111,[.raw 2 0x3d77f55 10 0x1330203020206013702]⟩,⟨2,0x3a9c26f4c44a1a17e9e8,0x2011010001111,[.raw 2 0x3d77f55 8 0x131020304013702]⟩,⟨2,0x28f91b4011e5911a5468,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,0x2f15734fa2005ef2e880,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0x10df8190a8c8ae80e7e8,0x11010200111,[.raw 2 0x3d77fd5 27 0x4b3519311930192d012b012914200a1d0a160a1464150137020304]⟩,⟨2,0x40acf9b327bd32889800,0x1100102110000,[.raw 2 0x17df5ff 10 0x1370201330203020206]⟩,⟨2,0x1382899f28c7295a83770,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2809.length) := [(0x130b3fddcefad06a353f0,1,18),(0x12307274245e9e4309960,1,19),(0x103b33dbef8ea06265500,1,22),(0x24ab0a726a39bcb51010,1,29),(0x2962e60029df333134640,3,13),(0xb9e0fc1121b732ef2dfc,3,43),(0x1b0ec130531a9b4a62bb0,11,18),(0x38385a9a9e87fcf8ee8a,11,43),(0x60246f48bcf0c520ec48,12,43),(0x53d5840b23f646591870,13,54),(0x1a17a11f6c377f82f590,14,16),(0xc299ee68ccd6a168a0d0,14,36),(0x18e52d6d52eaaa6fd4180,14,49),(0x11bed83c0cf8c8ce452a0,14,50),(0xd8629d2d8ad360bd3c50,14,52),(0x2b158e2283485be9a990,14,54),(0xb9b8dec25c33856f8ca8,16,16),(0x65c98065d72562fde6b0,16,29),(0x4afd37efdf4f55ecec50,16,31),(0x7f81556ff2fd4325ee88,17,17),(0x5dc8986369351fd4e10,17,24),(0x2454b2c5326c2b90866,17,43),(0x5b9c053c29f4f4db5cf8,17,52),(0xac85d5c4c3adc55b8318,17,53),(0x26fe7dbaad84c8055ee90,17,55),(0xfe33e654fd315aaf1990,18,31),(0x2edab532759e745a4d12,18,43),(0x1456b30b66f0334b0d530,18,47),(0xe9290de5763e5e46f190,18,52),(0x3231a6f3ce42330562060,18,55),(0x687da02bdaadef154df0,19,29),(0x70615f5f3beb10b8bb550,20,45),(0xbfcc47589521d12c5e20,20,51),(0x1387c01e9f3fe06c236e0,20,55),(0x15d740ee861ed09e419a8,22,51),(0x3212ff720084d4ea07508,22,55),(0x1bf16789e96e3f3a06d18,24,53),(0x214d0b161b76656b084c0,24,54),(0x5eec0f1955dc77409fa8,25,49),(0x12cf8c6a2d58e29d5fe40,25,54),(0xf9317baee224bb15fdc0,26,54),(0xc7a6971e26aafdf2ee80,28,51),(0x45f0bc28fd9c42ec1b0,29,29),(0x325384328bd50bf6c40e,29,43),(0x97cc684139ff5aacbe48,29,45),(0x322f5f0edfbaf804d3890,29,51),(0xa22f70d4cfd7a53b5df8,29,53),(0x35417110df084f81aa4c8,29,55),(0xdcc5efd301c3477d970,31,31),(0x18d1f445d3169fc4deba8,31,48),(0x44fddaf1f08d06573f30,32,36),(0x10ab0ad1cd2ca895ca60,33,33),(0x186fcbd31baa9a8b4a318,33,45),(0x2710e06c926a854ca958,33,55),(0x8e8a8794f26de8739bae,34,43),(0x14e5fe3c0cdf950dc346,35,43),(0x2df5302f70ba01f33d98,36,38),(0x227c9030a810e5d3ee8,38,53),(0x1c594cb21bbf174bc18c,38,54),(0x172525ccca4a47f4191c,42,51),(0x1cce2be4dbcb8f2d46f0,42,53),(0x29de22dd63a9e78fd5ac,42,54),(0xd074cd7b581035a159e7,43,45),(0x1aaa6c59b64319b99568,43,48),(0x26fb50a0f3a4f7c115c6,43,49),(0x178a44b26fa44880b3b3,43,54),(0x258bc523b5eca70e7a78c,46,53),(0xf3406a03000c49c2c904,48,48),(0x659bd86ffe1ef608534c,48,51),(0x22926b9c9d0d63fe46414,48,53),(0xf249ddc28226ca3e1f34,48,54),(0x1e4abcc59f2192cbed4a4,49,52),(0x128e057eb499500f6bea,51,51),(0xa94773196de9f9806dfc,53,54)]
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
theorem conclusion : AffineWireTree.Solves t2809 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2809

namespace W113Vega13.C08.N2815
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2815
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2815.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0xdfb3074439f7af731f9e28,0x11021000011,[.raw 2 0x3d7dff5 25 0x13302283b1e3a2830052d022b4624041e1218101112102d15]⟩,⟨2,0x4ca6e863cc4fa64bdd5e80,0x12010000111,[.raw 2 0x3df7fd5 8 0x13902012c020c04]⟩,⟨2,0x85822bc3965455683a3654,0x11010000211,[.raw 2 0x3d77ff5 21 0x13902143b0f3a1430192d012b5024021e1a112d11]⟩,⟨2,0x139fecfd9f4f1b04ddba354,0x11012000011,[.raw 2 0x3d77ff5 21 0x13302143b0f3a1430192d012b5024021e1a112d11]⟩,⟨2,0x148c3e71608e3baf4aef76c,0x1101001020011,[.raw 2 0x177dff5 11 0x13b02012b192701261907]⟩,⟨2,0xba587177eff446069a8940,0x1101001010021,[.raw 2 0x177ddfd 6 0x13b02012702]⟩,⟨2,0x28f920b57fa2ae0c63694,0x110101020011,[.raw 2 0x35ddff5 40 0x143b0f33052e012b28240820021e0a1d08102d130f3b143a05381430142d012b10180a11020e2d13]⟩,⟨2,0x90db8041cdcac133fc6208,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13702012c02]⟩,⟨2,0x24954282256a6ed6754f5ec,0x110021000011,[.raw 2 0x35fdff5 32 0x13b013a0130022408012a02290128022614210a1f1e1a66180a140a11029815]⟩,⟨2,0x117b91c4347bd7b944042a0,0x1010010001112,[.raw 2 0x1df7f57 11 0x13702192c012b012a1907]⟩,⟨2,0x7a9dc7dfa9b858c0a9e5a8,0x101101010021,[.raw 2 0x375ddfd 12 0x13b0139012c022408012d02]⟩,⟨2,0x82a14e7669aa6cb536850c,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x4a1e190b8ee5e8767b9bb0,0x10010101120,[.raw 2 0x3df775f 19 0x13a020a3b0a24011d011b0118011401120a0f]⟩,⟨2,0xba64b9f15b930a078712dc,0x10020101110,[.raw 2 0x3dff757 26 0x13a02733b4130012b012a012901280126018224141f2e187315]⟩,⟨2,0xbd33f1b6ea349091f9b584,0x10010201110,[.raw 2 0x3df7f57 19 0x13a02032b022a012919250a13141214117d0f]⟩,⟨2,0x46b0ce1ec0cd5b37907ce8,0x1100120111100,[.raw 2 0x17df55f 25 0x283b1e3a2830052d022b4624041e1218101112102d15013302]⟩,⟨2,0x9f32ed1dd08fc19d7d8740,0x1100101111002,[.raw 2 0x17dd57f 23 0x143b0f3a1430192d012b5024021e121208112d13013902]⟩,⟨2,0x8eb5ab3cab6ce662c40864,0x1100101111200,[.raw 2 0x17dd57f 21 0x143b0f3a1430192d012b5024021e1a112d11013902]⟩,⟨2,0x18c8fde5aa4028119ec990,0x11010200011,[.raw 2 0x3d77ff5 23 0x133022204143b0f3a1430192d012b5024021e1a112d11]⟩,⟨2,0x3e1908432c271045cad4ec,0x1100102111100,[.raw 2 0x17df55f 21 0x143b0f3a1430192d012b5024021e1a112d11013302]⟩,⟨2,0xac791c938087fefb77f78,0x1001010111200,[.raw 2 0x1f7757f 23 0xf3b143a05381430142d012b10180a11020e2d13013602]⟩,⟨2,0x157b9ec80375797bdc07a20,0x1000110121100,[.raw 2 0x1fd775f 38 0x143b0f3a1430192d012b5024021e121808112d134b3b323a1930012b01260a201e1d0a166411]⟩,⟨2,0x31bcd6fa92d4d6a7418958,0x1001010111020,[.raw 2 0x1f7757f 6 0x13802013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2815.length) := [(0x388564e0d0fd9d756687a0,13,14),(0x2a33e0aa22c100bac9040,13,31),(0x12fc1ab2103756e612e160,13,43),(0x7eb5df3f7a9c8b1ad23330,13,55),(0xac39e4b56c79c064380000,14,31),(0x1dbaaa0d0c14e5ae8afd24,14,43),(0x7a7afa1ab6439391e72d8,15,16),(0x2451ffb244a25dc1c41c348,16,16),(0x19efe3025ea8187bd83568,16,24),(0x167d32e47b9c706512a6270,16,31),(0x8aa7f4d86325c5cddecfd0,16,43),(0x7c94696fa8e22544795ca0,17,19),(0xd9b7d1ef9c9c41b130c8,18,23),(0x1d76feefcfb03c3a5673a8,18,38),(0x4210256ba081c4381495e,18,40),(0x43ad148c6dc50d3b71be4,18,41),(0x2331b4eb8bb183ca897350,18,43),(0x25c7dfa4b2efa6ce97f110,19,19),(0x325a6827414df09c684218,20,23),(0x26552b1d6df0b2cdb83bc08,20,24),(0x100254723bf949c5147c9a8,22,24),(0x1a3a7c559b13f82c4d21a88,22,25),(0x805e71038d2a0441d851b70,22,55),(0x186a8524e2a5d820900cb0,23,28),(0x69fd1ddbfac2ec0c0a610,23,29),(0x1768a3cf3d24e78f691240,23,43),(0x1c275d165bbf71fe1576618,24,24),(0x14ff67c78175b7c68bdb3a,24,40),(0x19daef64b8bcaa4e7cb328,24,42),(0x4cc123b5244f7fa2776efc,24,43),(0xfd585f59c4c950423dff88,25,29),(0x3d0a4cdc369e9c51681fb8,25,59),(0x57c7a2cf3465453c77d0ec,26,55),(0x671b8e2f609cacc71818b4,27,48),(0xf92e33ed04f732d2b8e5d0,27,51),(0x69c69d1d2fe083112509b28,28,36),(0x59bb335fc1c432f5eb8c18,29,31),(0x6a7a05320ecf716b32ea48,29,32),(0x156b0a4e8336dd6311cd390,29,46),(0x4b37a9b8b521e21e0b920,30,31),(0x1b1bc6f5edbd85b077a0cc,31,43),(0x456860d3d7e0e19c41249b4,31,47),(0x2907a71ce88f956cd634e0,32,32),(0x8e175f52e9bceb62ed2028,32,33),(0x11549c3a5733c74155f6f2,32,40),(0xece6d66be8abca444e6e48,33,33),(0xf37c28d808e05ab7dd99f8,36,38),(0x11066c1dc4c484abfd1c61c,36,42),(0x1aea4e8dce1360fabd4930,38,48),(0x7511758ffbfbc26ff9a032,38,55),(0x9d833dacff9806871da4e4,38,58),(0x6f7e710e29d5d175858e4,40,43),(0xa23ac09351f9d2ca3207bb,40,44),(0x4e7cb36a146779d1a09ef7,40,48),(0x1e9ebe86ad90e4e479cb6,40,51),(0xa2717f85793b48c5ce276,40,53),(0x9d8d3bfabcc18a6f9bdab4,40,58),(0x294e9cc9184a5d4bfc4ea,41,43),(0x407aff488ba12770660c34,41,51),(0xc8892799753f5e2a78870,41,53),(0x1283a3318f11efe8289338,41,54),(0x8a3965d12e553c3f39ad9c,41,59),(0x5154354fc8022d219fad7e,42,44),(0x699f2e10ea57e1d047ec8,42,48),(0x3ee96c83ba65a0ba1dcbec,42,51),(0x3aa84e23e5a3eba2bf010a,42,53),(0x340004785d2a137f9c80e,42,56),(0x6ffb2394066e082d034eaa,42,58),(0x49f7737e58db8239e612c,43,43)]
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
theorem conclusion : AffineWireTree.Solves t2815 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2815

namespace W113Vega13.C08.N2817
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2817
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2817.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x14adbbf03ff86e0a6b6d26,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0xee9fda77c54484a6d1234,0x11010000211,[.raw 2 0x3d77ff5 23 0x13902193c0537142d012b322402200219201102103713]⟩,⟨2,0x539243195a082a673cce82,0x12010000111,[.raw 2 0x3df7fd5 8 0x13902012c020c04]⟩,⟨2,0x1525f545fd9f3c4bfd78d0,0x11021000011,[.raw 2 0x3d7dff5 23 0x13302503c032b021f021a2018021320111e10040f5513]⟩,⟨2,0x1526cd757ab775c77ae52a,0x11012000011,[.raw 2 0x3d77ff5 23 0x13302193c0537142d012b322402200219201102103713]⟩,⟨2,0xf3aaa85544b50f93b98e6,0x11010000112,[.raw 2 0x3d77fd7 25 0x13902193c0537142d012b32240220021916120a1102103715]⟩,⟨2,0xc2d5887c162130ede0068,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13702012c02]⟩,⟨2,0x1ec259050e2ff5b54832e4,0x1010010001112,[.raw 2 0x1df7f57 11 0x13702192c012b012a1907]⟩,⟨2,0xf8f3f73b34193e6ff3a578,0x110021000011,[.raw 2 0x35fdff5 26 0x13c02012a02290128022614210a1f1e1a66180a140a11029815]⟩,⟨2,0xc799d309143a13779c3d0,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xc93b394269d8bed56a7be,0x121101010001,[.raw 2 0x375ddfd 30 0x1af3b1936193101af30082b0228012601a01d501102ac0c03a915012d02]⟩,⟨2,0x2f5bde7e508601f68a7fe4,0x1101101210001,[.raw 2 0x175ddfd 19 0x32b022a0128192514130a1214117d0f013a02]⟩,⟨2,0x2ff1b6a4cf0c39c3f6b846,0x1121101010001,[.raw 2 0x175ddfd 30 0x1af3b1936193101af30082b032601a01d14123c1108fe0c03a915013a02]⟩,⟨2,0x30f94712aa687af4f995a6,0x1100102111100,[.raw 2 0x17df55f 23 0x193c0537142d012b322402200219201102103713013302]⟩,⟨2,0x97b4498eb05c228b99816,0x10010201110,[.raw 2 0x3df7f57 19 0x13a02032b022a0128192514130a1214117d0f]⟩,⟨2,0x617dfccc9a333e4758ab78,0x20010101110,[.raw 2 0x3ff7757 30 0x13a0201af3b1936193101af30082b032601a01d14123c1108fe0c03a915]⟩,⟨2,0x260f49c3692671085d49fe,0x11010200011,[.raw 2 0x3d77ff5 25 0x133022204193c0537142d012b322402200219201102103713]⟩,⟨2,0x19af79876d0b99cb317890,0x1100101111200,[.raw 2 0x17dd57f 23 0x193c0537142d012b322402200219201102103713013902]⟩,⟨2,0x3e56b7bf93d1f84261f4c,0x1000120111100,[.raw 2 0x1fdf55f 25 0x2d3c05372d2d022b6424021e021928181411020f6915012f02]⟩,⟨2,0x5fc47d310056435dc5ebc,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13402013b020b04]⟩,⟨2,0xd12f2f5c577398902172a,0x1001120111100,[.raw 2 0x1f5f55f 26 0x12a02290128022614210a1f1e1a66180a140a11029815013c02]⟩,⟨2,0x3c9c5df5cda8ba2e1b086,0x1001010111020,[.raw 2 0x1f7757f 6 0x13802013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2817.length) := [(0x241148f7b3015edb1016fc,1,41),(0x949049a7accbb6564908d6,13,55),(0x3d0a3d563fb2a66c865ac6,13,60),(0x2187e432494b33e68befe8,14,14),(0x237bb1a52b6fc5473bfb58,14,19),(0xbb426080a450a88737790,14,29),(0xda6001d13cb0ccda37441e,14,55),(0x1214b864455e87657c8ea8,14,60),(0xd27d370bd100f6568f44c,15,43),(0x36447a321b494103b3af18,16,16),(0xc5ecc6bf313537c6b82d4,16,31),(0x513421227145a7318bbd7c,16,33),(0x3d2bf1b203782c32c6f4a8,18,18),(0x32a950b20e6d4d46609792,18,48),(0x618060974189b040ea93be,19,52),(0x681e539cf595b04df50dfc,20,20),(0x137a516182d4e85b17cfb8c,20,24),(0x2cd0c3bd2cc2a917d9dd10,20,43),(0xd947bc27c9bcf34b44aed8,20,58),(0x5396f176a4f213e04651c6,20,59),(0x4ad0cb50146bdcc4e694fe,22,51),(0xe18b84c7188873e1422a20,22,55),(0x3759016bf4e6eedc59d4a,23,43),(0x119cf6b02f3d39bab42ad4,23,56),(0xb50d88091485fa8dac172,25,56),(0xcd60788d7122de7c858ae,26,43),(0xe1605a1a51031cbd28d22,26,60),(0x62a9766a7f6b5d55c6f018,27,29),(0x5d12896310c12c14bd23b0,27,60),(0x132fb74f49560e2dc03516c,28,60),(0x29fa297701e5dd73ce190c,29,31),(0x34507c84882c0ab98cb22c,29,33),(0x8831e57e96b6a36c0fb2e,29,38),(0x151adec64cfcfe8db5fa20c,29,52),(0xe8bef8d367faa84767ad24,30,58),(0x4c34bb620440d2ed5d450,31,43),(0x769767b24c57b3ed1b41ae,31,60),(0x8b9da90b49571b1f3f4f22,32,54),(0xf56e525609ba3d047107c,33,33),(0x9bd908d6f8529db139c8,33,43),(0x19a58f014741b5663cf2fa,33,45),(0x4065b32e25455dad23cda8,33,55),(0x7de257d459ff64d4042c74,33,60),(0x24921b3156604b25d13664,36,38),(0x8c2468a8963c5b0a0b442,36,41),(0xed2e251eaee9c2d4b0c1,38,43),(0x9a67a7744fed542512a3c,38,51),(0x1cac15b91ab37471446d6c,38,55),(0x6c61e77ecb5daf9bf21bd,38,58),(0xe59c210df5c6b02548ca,40,43),(0x14d6426cc39c5cdeac43bc,40,44),(0x1435cea1389255d3340d2,40,53),(0xdfc4f700219ad53cdfe2f,40,56),(0xd32bba3514b56cd4f90de,40,60),(0x14b0688a5a24457585d6d,41,51),(0x51ae14e2b36eeeedb8d8f,41,53),(0x79e7d343cf96b443be42a,41,54),(0x2e494b813408f56c17e07,42,51),(0x76fd5b3758a58d7a4b9da,42,56),(0xa12fd86d10683f0402445,42,57),(0x22820c9bf8ea9784caec92,42,58),(0x13520adbafb110582f007f,42,60),(0x1a5ae7fc66ff7d67770ff,43,43),(0x16d931826abc942d11670,43,55),(0x673f7aa115e3717f30122,43,56),(0x85005e9df9a6522b9fee4,43,58),(0x6d2cc6108dd96b80b1d221,59,59)]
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
theorem conclusion : AffineWireTree.Solves t2817 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2817

namespace W113Vega13.C08.N2818
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2818
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2818.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x253953c4c6c9d5830ac2,0x12011000011,[.raw 2 0x3df5ff5 8 0x13302013c020b04]⟩,⟨2,0x208f5b0db078c8756d4a,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x19ca4a0d36b834f75fa4,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013c02]⟩,⟨2,0x380be31349bcf0971bb2,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13702012c02]⟩,⟨2,0x18c24dfaa2c177e4b1ce,0x1102100111100,[.raw 2 0x17df55f 8 0x13c020b04013302]⟩,⟨2,0x1c4de98bf9f91ab57d62,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13402013b020b04]⟩,⟨2,0x9c693a5d91a02f9c578,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13c02012f02]⟩,⟨2,0x11b98a69279dfd23a4e8,0x20010101110,[.raw 2 0x3ff7757 31 0x13a0201c83c01963601e130072b0628062632240a2001961d08fe0c04a615]⟩,⟨2,0x1724fa1049e52fc7f278,0x1121101010001,[.raw 2 0x175ddfd 31 0x1c83c01963601e130072b0628062632240a2001961d08fe0c04a615013a02]⟩,⟨2,0xda0ec2e589b1fc61278,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x775e05cc5f853de5afa,0x1001210111000,[.raw 2 0x1f7757f 12 0x13c01380130022408013602]⟩,⟨2,0x18e0dc0cc7a365106b4,0x10120101100,[.raw 2 0x3ddf75f 8 0x13b020134020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2818.length) := [(0x16c40357795433ca86dc,1,13),(0x145fa19e381b43bd1c0b8,11,16),(0xc8d43c47318799103628,12,26),(0xc976e63493676152c968,12,31),(0x1a7f096335df3ba568ac8,12,52),(0xf91c579c626cfea8c834,12,53),(0x385dca2b70eb323024e,13,43),(0x5698158dc5ac2a2d71ce,13,54),(0x6c38d7655886b80ed08e,13,55),(0x951ee4fb98eb6f759a8,14,54),(0x391689e3ca020cd4c584,14,56),(0x9610b5d2bbbf53e4400,16,16),(0x1cc54a04a7707a198648,16,31),(0x30cbeeb393e32f84b65c,16,36),(0x48a847e89e173c102a8,16,43),(0x47b93d0a4a305dd595ba,16,53),(0x12af9465e115dc678c04,16,55),(0x1a7c174b96b54dcc9ba0,16,57),(0x3085264f3045a4bc2970,17,17),(0x2c27eeb03f9d5880cb4,18,43),(0x2d8c2a8c8edd5c43354e,18,55),(0x2c3434ad22b8e1fd612e,19,52),(0xd6ed33d555a410fccd58,20,36),(0x690665408ba65716120c,20,58),(0x32276def4b408f5c408c,21,51),(0x151ee3b1443b08f569a0,21,55),(0x7f4eaffc0b729f91d74,21,58),(0x27daaf6f8438ad324ce,22,43),(0x8c3ef22b8b0cd0c7604,22,51),(0x8a9730f61707e922e4c,24,24),(0x202e7fb680ec31d22260,24,36),(0x108403c193ba821623b0,24,56),(0x429c677ad082def065c0,25,35),(0x1bd19d7d4fd1bd2a0da,25,43),(0xc2f500c24066682c940,25,55),(0x1ea7c837caf6e0510352,25,56),(0x7fc807fe8447455950c4,28,36),(0x1911debd1d76f184a480,29,32),(0x937017e31407948d23a0,29,36),(0xafe7b89d05240c45033a,29,48),(0x300f3cd585e776642640,29,51),(0xeb60c1111b2e58b92146,29,52),(0x3885d59bb7313e697f66,29,54),(0x2bb9ca674f59ac7601a8,29,58),(0x4532f9bd3ce03d15f8e,30,43),(0x17c2cb883ed3b585a9c,31,43),(0x2ad67e3a9f48ce37f8,32,33),(0x4b590e36f723a055c572,32,51),(0x543d1c9113548d03a6d6,32,54),(0x570cd5f72d2de312dda,32,58),(0x9dc9e9e6db4dcbd7fa,33,43),(0x215a5139fe29dd793b0a8,35,51),(0x977f8a2167401fe3016e,36,57),(0x94343e1e34e87c3ec5b,38,56),(0x4e7104c6821d5697eb,40,43),(0x27f6e4ce00fe8febae0,40,44),(0x82cada64e60c531ec67,40,48),(0xbb9e5ec7a14f757b331,40,56),(0x4fa7a092db4800696b5,40,58),(0x2b8877d4fc12a7c88b,41,43),(0x4092568d630b7275ce,43,43),(0x2817bb78b15dc712a0d,43,47),(0x756f37515a4dfbcf515,43,55),(0x11f80a0400a61cdd7644,44,48),(0xf6069b22e84691e844f7,45,51),(0x700c9881595a0fc0b35,45,52),(0x4574ab26cb593e6186e2,45,53),(0x1473e65a11f410fc770c0,45,54),(0x6ef42bc2429ca93649dd,45,55),(0x47d0fbd9b782ba955294,46,51),(0x45091420d0e9769f017e,46,53),(0x5eeab7f2f4b559b011b9,48,48),(0x101cac09e8426533d65b,48,59),(0x7fbd206b209c80da60d2,49,52),(0xf92436740d360880b1a,49,53),(0x145fcf2d2b8abc92a3613,52,60),(0x9b3ffa1c3898d76c9900,57,57),(0x49fab02339cfaf2c175f,58,59),(0x162ec3b04815032a9b49,59,59)]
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
theorem conclusion : AffineWireTree.Solves t2818 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2818

namespace W113Vega13.C08.N2820
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2820
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2820.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x627a8d945ebaf3ecb19b4e2,0x1101001010021,[.raw 2 0x177ddfd 6 0x13b02012702]⟩,⟨2,0x135ff17dc2bb0b7b27b3692,0x1101001020011,[.raw 2 0x177dff5 11 0x13b02012b192701261907]⟩,⟨2,0x423eded0537bc8f2de0aa8e,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x191f1b61d7d6ec1614b13b2,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13702012c02]⟩,⟨2,0x206d347db51f7e509d8991a,0x1010010001112,[.raw 2 0x1df7f57 11 0x13702192c012b012a1907]⟩,⟨2,0x3b42eb7fb0d733c22023ab4,0x1110021000011,[.raw 2 0x15fdff5 36 0x13b0130012d02240804f13904f12c1a2b0126028e1e0a1d0a1c0a1b141a0492180aad15]⟩,⟨2,0x6effda83c317cb3a92a196,0x11010000112,[.raw 2 0x3d77fd7 25 0x13902143b1430192d012b6e241e23021e121208111e033c15]⟩,⟨2,0x2372ff462ee1dd0e73a91a,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0x27a547ab4b3318217cc38f4,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013b02]⟩,⟨2,0x13ef24b94721dfcedcecaac,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x11b9fbdc1e0c7668abcfd34,0x1001010121010,[.raw 2 0x1f77777 11 0x138021936012b01261907]⟩,⟨2,0xb7a64dc4a50b9a1b857f7e,0x1001010111020,[.raw 2 0x1f7757f 6 0x13802013602]⟩,⟨2,0x380bb8267ab0ed02942554,0x10210101110,[.raw 2 0x3df7757 6 0x12702013a02]⟩,⟨2,0xc87b14134e28269633af6,0x111021000001,[.raw 2 0x357dffd 25 0x13002193b192d012b322402210a1e02191618021032013715]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2820.length) := [(0x1804f6fb3b9e81da1672c26,3,40),(0x653214af95a16fae6ae40,3,41),(0xcbcb4430ac0413e44598d6,13,59),(0x2706d8869df2cf2a3128044,14,51),(0x12a56b93113d991996c71e8,14,56),(0x923ee6397e6f84bf7ed042,15,43),(0x218364be69ffb20b3507d04,15,45),(0x1ee0d6f0e790e1b9d956b80,16,30),(0x232612afa6f88d6669b5b64,17,24),(0xd508c79963960d665f4a4,17,29),(0xaf2527f14456e8cd1f894,17,43),(0x1cc289d58e456ee1cd7a460,17,56),(0x390d40dc708ba53bd20830,18,25),(0x476276f5a7edc500a7204e,18,43),(0x22bd549fb3885d988e5e30a,18,56),(0x33cc671b335b4d3be0b6380,19,59),(0x72fe850cb731041eeaf1498,20,24),(0xa254c3816ae8741fbf7b75e,20,55),(0xbf1910568c5b9bbdeb2eec,21,48),(0xf157f817ed28e58c2d5267a,21,57),(0x5826093a03752410112f88,22,43),(0x19f64544f98a6933e49c3c,22,45),(0xac07f0ffa20e76f50ad8952,22,51),(0x1e12ca730b2770c3323ffc8,24,32),(0x48e5f725b92a59f8e749a2,24,43),(0xde9c8b9d658b00bc3860aec,24,46),(0xc74e502554cf60ce81cc294,25,44),(0xaba422115ed277d62885bbc,25,59),(0x13be759a7b72a44e214850ec,26,36),(0x1559d3174fa68f8f1722f8,26,43),(0xe525dfd7f48b61b72ff0cfe,26,45),(0x1ac13a592d54b7979a63db4,27,32),(0x7b08287a6f83ccb7b78661e,27,55),(0xcb5fc8d34a63c87f400848c,28,36),(0x5417ff5c2d7c3bd2628fe9e,28,51),(0x4d7c5c24df827dbe124d26,29,43),(0x7630988f6be0582e4417a44,29,51),(0xa3d0e56c3220e9f358af178,29,54),(0xa1b0f3df2c1b33cf7f7a4a,29,58),(0x1239e7586fdc77cd76fce34,30,31),(0x491d87642a9b53d7906b87c,30,32),(0x149716a70fc71ae45d46753e,30,48),(0x66c1c9ac983c448afbf9bda,30,55),(0x4d3a08da30fdda89989d522,30,59),(0x1b34bdf53f0b6f739569274,31,36),(0xcaf3f2afb9639a9ae59b84a,31,45),(0x85d67b2a981f89c187dafb6,31,59),(0x5f45db8d1e3ba29fa885dc,32,38),(0x17b70d446850353d27362fa,33,48),(0x18cab82289924b6ba663998,33,51),(0x5f32154973d4c97aa937fc,35,40),(0x1e1446939c6d390d0e84b06,36,40),(0x3e21a8c7746faf24a177320,36,42),(0x14824d2537a5b44e8c00a2,38,43),(0x3ebf0929ee989bf60ec3d4,38,45),(0x6b8d18056ea6187386c782,38,51),(0x12d0f1d300dba8e6dd8312,38,55),(0x1afa225a5fe63b624033e54,38,57),(0x11ba159443a199eea8071f3,40,44),(0xa51fca76da5de695069f90,40,48),(0x148ea4fb67adb5e60c4dde,40,51),(0x611d11483838b881e79e60,40,53),(0x31b891609161e2fb0412ff,40,56),(0x1e095cd550694cad0c6b12,41,48),(0xd83422684e0c622ad47474,41,53),(0x3cfdfc34b19119d060d216,41,59),(0x7ec2e8e75287838416968c,42,44),(0x101f90b92504f98407a8b51,42,45),(0x208652b6137d7ac5b5f501,42,51),(0x2e5f122ad79c9bd78b2f39,42,53),(0x529ce4da7148398ad08b77,42,56),(0x466ea2f3a02fdb59886d4,43,43),(0x19299f23e25887d09f4d58e,43,48),(0x1cb34c3df4791de4274ea20,43,55),(0x12077ca82756cc5ab5b908,43,56),(0x168ff46dbcbda896f69d40f,43,59),(0xb28eb19d979acb833aa2e3,46,53)]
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
theorem conclusion : AffineWireTree.Solves t2820 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2820

namespace W113Vega13.C08.N2821
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2821
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2821.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x228f0,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x2a194,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13702012c02]⟩,⟨2,80405,0x10110201100,[.raw 2 0x3dd7f5f 10 0x13b02013a0223020106]⟩,⟨2,84925,0x1010010001112,[.raw 2 0x1df7f57 11 0x13702192c012b012a1907]⟩,⟨2,0x34cfd,0x1101021010011,[.raw 2 0x177ddf5 8 0x134020b04013b02]⟩,⟨2,0x18c29,0x10210101100,[.raw 2 0x3df775f 8 0x13b02013a020104]⟩,⟨2,91669,0x111021000001,[.raw 2 0x357dffd 10 0x1300201380224020206]⟩,⟨2,7634,0x1000120111110,[.raw 2 0x1fdf557 10 0x1380224020206013002]⟩,⟨2,0x194dd,0x1001210111000,[.raw 2 0x1f7757f 10 0x13b013a013806013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2821.length) := [(6076,0,0),(12058,0,1),(12027,0,2),(12104,0,3),(12160,0,4),(11989,0,5),(12247,0,6),(11988,0,7),(12168,0,8),(11986,0,9),(12105,0,10),(12201,0,11),(12031,0,12),(6476,1,1),(11985,1,2),(12284,1,3),(12096,1,4),(11865,1,5),(12739,1,6),(11658,1,7),(12220,1,8),(11342,1,9),(12489,1,10),(12699,1,11),(11811,1,12),(0x7c196,1,48),(6215,2,2),(11883,2,3),(12143,2,4),(12480,2,5),(11960,2,6),(12235,2,7),(11377,2,8),(12413,2,9),(11734,2,10),(12212,2,11),(12510,2,12),(6152,3,3),(12008,3,4),(11801,3,5),(12167,3,6),(12010,3,7),(12600,3,8),(11818,3,9),(12397,3,10),(11997,3,11),(11787,3,12),(34689,3,43),(0x58641b,3,45),(0x54470,3,46),(0x8db4f,3,48),(0x1796ea,3,52),(0xbdeac,3,55),(0x28050,3,58),(6088,4,4),(12081,4,5),(12309,4,6),(11962,4,7),(11896,4,8),(12012,4,9),(12043,4,10),(12353,4,11),(12111,4,12),(6267,5,5),(11876,5,6),(12295,5,7),(11340,5,8),(12536,5,9),(11702,5,10),(12144,5,11),(12554,5,12),(6284,6,6),(11685,6,7),(12096,6,8),(11448,6,9),(12356,6,10),(12540,6,11),(11824,6,12),(0x3721b,6,55),(6203,7,7),(12014,7,8),(12554,7,9),(11885,7,10),(11737,7,11),(12301,7,12),(6835,8,8),(11626,8,9),(12787,8,10),(11567,8,11),(11287,8,12),(6462,9,9),(11631,9,10),(11623,9,11),(12577,9,12),(6245,10,10),(12124,10,11),(11652,10,12),(6351,11,11),(12112,11,12),(0xb2627,11,48),(6296,12,12),(0x1245da,12,56),(0x98f89,13,55),(23551,14,48),(65308,15,56),(83153,16,51),(19011,17,43),(0x283c3,17,51),(0x279ab,17,52),(0x54f0b,17,56),(0x47862,17,57),(0x6ce5f,17,58),(57631,18,55),(0x399d0,18,56),(1939,20,43),(0x1dcd3,20,51),(21318,21,56),(5278,23,56),(0x6b27a,24,45),(75954,24,49),(0x2066d,24,56),(50551,24,57),(0x522d5,25,56),(0x18dfa,27,51),(0x8af12,29,36),(25528,29,43),(23606,29,51),(0x68c44,29,52),(0x37686,29,53),(0x7f098,29,54),(0x6bfe0,31,45),(46702,31,46),(22876,32,51),(0x1ce43,32,55),(0x41066,32,58),(16602,33,48),(0x2ed54,33,58),(0x2b21a5,34,36),(74218,34,43),(0x8204de,35,36),(0x138a77,35,48),(0x26a433,35,52),(0x157d20,35,56),(0xd3498,36,53),(0x4cb3f6,36,55),(0xd4c2d,36,56),(0x30a577,36,58),(19670,43,45),(97953,43,48),(44381,43,55),(19314,43,56),(36473,43,57),(0x165bf0,44,48),(0x17c05d,45,53),(0x3f0fec,45,57),(0x27259,45,58),(0x8f401,46,53),(0x109324,47,48),(0x654c7,48,52),(0x8dc24,49,53),(3057,50,56),(0x62860,51,57),(0x5a9bb,51,59),(0xabf9a,52,57),(0x1d1b6f,52,58),(0x148036,53,58),(74768,55,55),(0xf4896,55,58),(0xf0e38,56,58),(97296,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(647,![35,12,-28,-2,-40,35,-13,1,10,-14,-30,10,1]),(2448,![1,30,14,-8,10,10,26,-17,-40,-19,-4,39,9]),(385,![4,27,-21,17,-1,-26,21,-17,40,-35,27,7,-29])]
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
theorem conclusion : AffineWireTree.Solves t2821 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2821

namespace W113Vega13.C08.N2822
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2822
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2822.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x59255990f00a510b4,0x11012000011,[.raw 2 0x3d77ff5 8 0x133020139020204]⟩,⟨2,0xc8a3e0ef5f48456c,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0xe5a195baca204c3c,0x2011010000111,[.raw 2 0x3d77fd5 6 0x13102013902]⟩,⟨2,0x2d67c2b5c774e5544,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13702012c02]⟩,⟨2,0x1863969b981fa3204,0x1100102111100,[.raw 2 0x17df55f 8 0x139020204013302]⟩,⟨2,0x44f7f93998a16014,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xb369510343844a4,0x111021000001,[.raw 2 0x357dffd 10 0x1300201380224020206]⟩,⟨2,0x11df837762684f504,0x1001010111002,[.raw 2 0x1f7757f 27 0x14390f380a37053505331430012b0a220818061604122817013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2822.length) := [(0x2ce4365018993aec8,11,18),(0xcee28fd8a7ade86b0,11,20),(0x9eea5bc0d46fa8b08,11,29),(0x9da1987a2d737e70,14,19),(0x2bd93ea3292fd8600,14,29),(0x1ced6e69cf6453528,14,53),(0x26ae4f3afe16eaf38,14,54),(0x85c2d5792131729b8,14,55),(0x3cae33aaeb1d4d86,15,55),(0x1bd4e11f0dd38d118,16,16),(0x84e473388b773648,16,31),(0x71cadb4c0e6a7364,16,39),(0xc832399eac74b0,16,43),(0x1c02e01ed12e023ce,16,48),(0x28935fb0c2de10460,16,51),(0x82c4993db92561b3c,16,55),(0x3707881401a3224,17,17),(0xb134e02ce3c31e560,17,57),(0x1641de421033d8f3e,18,57),(0x61cfe0e479f628ac,19,57),(0xa98f82a81010a17f0,20,36),(0x29c44931477b78b6,20,43),(0x5736a85004078c50a,20,45),(0x57d96c2aa17e6e04,20,52),(0x38e5ac6563eb4748,20,53),(0x2fc49a786eb2edc74,20,56),(0x36b7ecc83ec779442,22,57),(0x8f58ed7b366959e2,23,55),(0x50fdb0b42d0f7f630,23,56),(0x2bd23c1cfedf725f8,24,29),(0xd1d6fe9a6cc65df0,24,51),(0x926cdd6114513c494,24,53),(0x6096988ef9e2f6dc4,24,55),(0x4f344b324f0dc5c3a,25,45),(0x44d3bd82010d25146,25,55),(0x6b0a262dca3fb5e78,28,36),(0x411066ee89f8da740,29,30),(0xb73f1fa201243a678,29,36),(0xc0b85c4e087fe5a6,29,43),(0x56a00474eae51b428,29,45),(0xcb1b10ed7f23cb214,29,52),(0x1c608205b2013e76c,29,53),(0x82e66bb89a30f3d4c,30,34),(0x733e5d29e90e7cd64,31,34),(0x1766ba2ac8f5958c8,31,48),(0x18a13fd3171a0bc18,31,49),(0x3ca4203cf86fd15ce,31,55),(0xa5ed4c20cc56cbd4,31,56),(0x3cb5cef6b9a3957a8,32,36),(0x519f2c9f0fca89292,32,45),(0x377c0d819d417786e,33,45),(0x346e5a1f9409886b2,34,43),(0x91041f905e7e11fcc,34,52),(0x1019e4ce96896ecc4,36,40),(0x5f4e19c1c2b8fa4c,36,43),(0x751855e602008ee88,36,48),(0x3f468ea78f9dc5df08,36,51),(0x1ee3b97e5af8e53a7,39,45),(0x9feb57d0d1a3b5198,39,48),(0x123dbf7b3c4ca10f,40,55),(0x2ddcf87f42f51d64,40,56),(0x3be3a953ab6bb913,41,53),(0x2d67366f833530be,42,53),(0x110c234359746f463,43,45),(0x10834a8d7242373e1,43,48),(0x6a38f6fc7a3c1dbd,43,51),(0x654c5a4e511ef1a8,43,54),(0x1819fe1af18d47e40,43,55),(0x194276338cb0c82cf,43,57),(0x271cefdaed57cf74e,44,48),(0xde32071c8ff2ec5de,45,45),(0x71b3c8e084a6dafa3,45,54),(0x925cf5de51e734cfe,46,53),(0x111e1f7b538f48ad4e,48,48),(0x15a5c50259e41efe13,48,51),(0x413c02ca74ca2a475,48,53),(0x1a5093483fbeab0439,48,56),(0x1cabf577759f7eacd5,49,53),(0xa4a8ec8800dd6a5d1,49,57),(0x194785e3cc1e8021c7,50,57),(0xfbe8d4d0cde0299b2,52,55),(0xb59fb32e03c40475f,53,56),(0x5c6cffdd46bf154b2,55,57),(0x666cd0b20c9b492c5,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2822 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2822

namespace W113Vega13.C08.N2827
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2827
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2827.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x665ea90a6d91db449353414,0x11021000011,[.raw 2 0x3d7dff5 36 0x1330203863c0a39052c112b0e1f041a0a1901a218021201ac1101ac100e0f060d03c21b]⟩,⟨2,0x645d1a28b3202aa1bc206ec,0x11012000011,[.raw 2 0x3d77ff5 23 0x13302193c0537142d012b322402200219201102103713]⟩,⟨2,0x586217bbf4ff3f9415d6acc,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x121eae0f5d6815c1561ace18,0x110021000011,[.raw 2 0x35fdff5 26 0x13c02012a02290128022614210a1f1e1a66180a140a11029815]⟩,⟨2,0x1e767aaa6078760066cf20,0x1100102111100,[.raw 2 0x17df55f 23 0x193c0537142d012b322402200219201102103713013302]⟩,⟨2,0x66ff85e6f6b48e1efeac22c,0x10010200111,[.raw 2 0x3df7fd5 42 0x1af3c01e13b048d3804d83501af3307e82d1a2b012901af2707842232205a1d6e190ac61b012c020c04]⟩,⟨2,0x6e4df148853d658cb092378,0x1001010101102,[.raw 2 0x1f7775f 29 0x13a0132012c06193c192d012b3c2402210220161d02130811020d4115]⟩,⟨2,0x2e0601fa5505759faca9988,0x110101011002,[.raw 2 0x35ddd7f 27 0x193c373a322c012b3c240c20161d0212020d280c3c035517013202]⟩,⟨2,0xb1c948ead927562369ec940,0x1020010101110,[.raw 2 0x1ff7757 21 0x12d0219381930022b012801261e1d0a140a116411]⟩,⟨2,0x1f80ba04886f8125762e928,0x1100120111100,[.raw 2 0x17df55f 36 0x3863c0a39052c112b0e1f041a0a1901a218021201ac1101ac100e0f060d03c21b013302]⟩,⟨2,0x289e202dfe7180c5d12a0d4,0x110101001102,[.raw 2 0x35ddf5f 10 0x1380203040134022204]⟩,⟨2,0x152e33fbce38be346cfe67c,0x1100100111102,[.raw 2 0x17df55f 19 0x53805370535012b041206110810140f013302]⟩,⟨2,0x3f7d5f2ba5c12df53d4c194,0x121101010001,[.raw 2 0x375ddfd 21 0x19381930022b012801261e1d0a140a116411012d02]⟩,⟨2,0x516048c5a816d21fd094e44,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x10491a00d44e5e84b581d74,0x101121010001,[.raw 2 0x375ddfd 31 0x323c0a3b053a143914340530052c012b061f0e1d16180a1206113c1b012d02]⟩,⟨2,0x15d07cccdd4032b7ea3ddac,0x1000120111100,[.raw 2 0x1fdf55f 31 0x3c3c053a0534412d032b018c24041e021938181c110210020f019619012f02]⟩,⟨2,0x8ae4eb909c68678a92271d0,0x1010020001101,[.raw 2 0x1dfff5d 25 0x13a02053c05390534052c0220021d0219021802100a010a15]⟩,⟨2,0x532123e1439e20ca00578,0x11010200011,[.raw 2 0x3d77ff5 25 0x133022204193c0537142d012b322402200219201102103713]⟩,⟨2,0x6f331e9821844db8f9c9ba4,0x110011000012,[.raw 2 0x35f5ff7 19 0x13c02053805370535012b081404120611140f]⟩,⟨2,0x4c95a444ccd6f474ea7ce08,0x1001021010011,[.raw 2 0x1f7ddf5 32 0x13402643a69396430642c042b64272820021f021e021c02165010040f02bb1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2827.length) := [(0x4f1af50d06c3be5bb52c49c,1,38),(0x455804577ef7d183da25bf8,1,41),(0x1e825ea64fed6e797ef8eb4,1,42),(0x23b3b42ca651f0ba7985078,13,29),(0x17341cb2fcdb2e4171f3d62,13,43),(0xedd52cd51c36fe03de05c,13,53),(0x137e77da3b904feb43cc5708,13,55),(0x2d806a902462d4d958b1388,14,14),(0x1389d2cc88a0c4b7829abc8,14,19),(0x1d30c898b59b291cc7b1730,14,26),(0x26c8f9caeeda14168cb3ec8,14,33),(0x499d7b695205e2e27a5df8,14,55),(0x1760fb502782bec1a25afa38,16,16),(0x2a5c67f79c717c68d9fccf8,16,24),(0x2d0c2a9d18cf1cc764344d2,16,43),(0x21c9629c495421ee05ea9b0,17,17),(0xf5082ba980c6750d6c556f0,17,19),(0x83f2396248b4e71f68817d,18,43),(0x19f47bc5789b806d83571ff0,18,60),(0x46622bab45c384ba7935160,19,19),(0xc7691ba00097b0fb061e1a4,19,52),(0x241f650f5432048c13f24400,20,24),(0x219ad03d5ae8b7dc06a7227,20,43),(0xadb45fbc44dd3dfd33b5360,20,45),(0x1dc66bb5e8014ba40fcec2bc,21,45),(0x28baca62764009044b32388,21,51),(0x61e9721bfa0e1c7f77b9434,21,53),(0xa763cb8724569f019522bdc,22,53),(0x16f2d87023681877ae805f04,22,60),(0xe4b8e49e15a0f5703b6fdd8,23,45),(0x7aca4f0494eb386d9dcd8c8,23,58),(0x1fee006a9c930356ae0bacb,24,43),(0x23e40238f56c6f891d1e554,25,51),(0x698d5dce79fd3d1501490a0,26,35),(0xdd804c46cb3a34aa7f62e8,26,48),(0x356ca40624177f037f5a6e8,26,58),(0x4307692adbe74e6bf9ed3f,27,43),(0x192f4885eea8486e22e0c14,28,60),(0x5ada6f0d91c612ffecfb938,29,29),(0xc9f762bc15c78e8ed4ffa00,29,30),(0x14eb6cfca34d18b330bb0020,29,31),(0xad9446f7043bb19c4b2798,29,33),(0xaea90e9c5d19e6fa1e1cdd,29,43),(0x1cab9969b9ff98241599c1a8,29,52),(0x223fa7d8d816e1832d9f8fb8,29,59),(0x45b2ec98d9e8c459dbb7978,29,60),(0x1d88a2a024cc3ee623f9da54,30,58),(0xd175f428bdafa097b74867c,31,45),(0x11437f7b441c2ba9b27c60,32,32),(0xa142b676a21d4aa29c13ac4,32,56),(0x141b9d898468736ae8207858,33,45),(0x1aa0245e97cb214e5f2ccf8,36,38),(0x831d0bc002cd1fb8b09744,36,41),(0x18179299d8b5c3229e96dc0,38,53),(0x15ffc17aa84ae1ab26f62c8,38,55),(0x1af73d1fea56113d6661ba,40,43),(0x3b3c4a1827997af441b0572,40,44),(0x113ffed72a1ac691dbed9fa,40,57),(0x11bfb9cc732a85b97a357e2,40,58),(0xd956e9e69578e159ba4df,41,43),(0x10cc1e29df8fcef00d668e,41,44),(0x3599f1e19df5b982abf7b8e,41,51),(0x14550b9ee259ccb9a9c1ed8,41,53),(0x2a2173c84995efe7dfe7c16,42,45),(0x8732c6ba87a23b6ae767d2,42,55),(0x2ae786c3eadfbb0293380a4,42,60),(0x426b67699cda19788c9498,43,43),(0xa6d9b9ecf57db9a10acf26,43,49),(0xb3183efa5e09ad6cc7c6a4,43,52),(0xa1f39c4f9c1c33f2ca268b,43,57),(0x20c0b2c70841d3238c4b820,48,53),(0x6547b0c3074e41ddf99cace,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2827 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2827

namespace W113Vega13.C08.N2828
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2828
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2828.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xf5ea9006cd1ca14,0x12011000011,[.raw 2 0x3df5ff5 8 0x13302013c020b04]⟩,⟨2,0x199f08df2c160c6,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013c02]⟩,⟨2,0x4ab2bbf3ea91498,0x1102100111100,[.raw 2 0x17df55f 8 0x13c020b04013302]⟩,⟨2,0x5686995e440bba6,0x1010010001112,[.raw 2 0x1df7f57 11 0x13702192c012b012a1907]⟩,⟨2,0x92b9db0f23df9e0,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13702012c02]⟩,⟨2,0x3a1c536eedc222c,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x4d8e1accda036de,0x1020010101110,[.raw 2 0x1ff7757 25 0x12d02143c14380f30012b012801261a1d021c021b020e5a15]⟩,⟨2,0x170a9c64522fa4a,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x1818aa25cd5d784,0x110211000011,[.raw 2 0x35f5ff5 8 0x12f022404013c02]⟩,⟨2,0x3221fff57a4f636,0x110120101100,[.raw 2 0x35df75f 32 0x643a69396430642c042b64272820021f021e021c02165010040f02bb1b013402]⟩,⟨2,0x3ae39c88e9e4468,0x110121001100,[.raw 2 0x35ddf5f 10 0x13b0203040134022204]⟩,⟨2,0x1f8d7928d79d340,0x121101010001,[.raw 2 0x375ddfd 25 0x143c14380f30012b012801261a1d021c021b020e5a15012d02]⟩,⟨2,0x897f4d0240606d4,0x1001021010011,[.raw 2 0x1f7ddf5 32 0x13402643a69396430642c042b64272820021f021e021c02165010040f02bb1b]⟩,⟨2,0x128a91401b6c96,0x1001020110011,[.raw 2 0x1f7f5f5 10 0x134022204013b020304]⟩,⟨2,0x4685c2df7218250,0x1001010110012,[.raw 2 0x1f775f7 10 0x1340222040138020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2828.length) := [(0x4adf780ff5383950,1,14),(0x10d03abb6b05b968,1,16),(0x56a2af77d433e420,1,17),(0x5e6d0b10de91d64,1,19),(0x317de9e198860b9c,1,29),(0x3857e042e6c6dd2,1,42),(0x4ebd487ef41255e4,1,49),(0x995983c0ef8560c,3,13),(0x1fb35d6ca4c497ee,3,60),(0x41c6cc404c9fdefc,11,52),(0x49507a29bd0c3316,12,44),(0x32c559460547bc46,12,52),(0x93025ec2b509022e,12,53),(0x59fe1c88f2c808a8,12,55),(0x211338ab87808672,13,55),(0x85815138f76b298,16,16),(0x3c919864b2c6e79c,16,34),(0x64e509e8b87750c,16,36),(0x1477ee718021ae6,16,43),(0x299bd5001018aa60,16,44),(0x559143915d1f7a20,16,55),(0x28442069edb04fee,16,57),(0x2376a1b8931d11f4,19,36),(0x94d05e52c3d0f96,19,52),(0x29d892f0db61e6,24,43),(0x1d60d5f232c4707a,24,44),(0xf45d99a91b8687a,24,53),(0xc48574ec27818ee,24,58),(0x2d7fa8a46606a44,25,45),(0x2a92e1e12d39c94,25,58),(0x114df004d07a8b8a,26,58),(0x6f488457e0294a8,29,31),(0x1c2a3f005c4b89e4,29,36),(0x2b6ba0c86480d52,29,43),(0x46a95e151fa26408,29,44),(0x239e79e0a2f3e242,29,51),(0x3335d1604b4e846,29,52),(0x15cafa17d6acc8a8,29,53),(0x309f73e0325e4f4c,29,55),(0x482358d805154c66,29,59),(0x30dcdad8769755ea,31,58),(0x2aad2f159ed094d0,34,36),(0xd1157f025687ec4,34,43),(0x6d1929a0377ce3c2,34,44),(0xae91ddf3f37b54de,34,51),(0x454a9cc82d1de5e4,34,52),(0x288742a3b7d79130,34,57),(0x1eb6a2ef84bbdd02,35,52),(0x2ee1cc588a78450,36,36),(0x94f79decdc798c88,36,45),(0xd9400994abfab78,36,51),(0xd23f3f4004c991,40,44),(0x27d14268e41fc34,41,51),(0x32e251684bbd93d,43,45),(0x2bbe9c9f524d044,43,46),(0x23be3d4f88e9dc7,43,51),(0x2df38f3070373c9,43,52),(0x8bd5b7f2163992,43,55),(0x33efdc2a2f2e6c5,43,58),(0x1350df4bb83c7b6,44,48),(0x36a4c9509572df8c,44,58),(0x4368cc5023ba6288,45,45),(0xe384d8d9b0e92b97,45,51),(0x1e0a175c9f4d29f3,45,53),(0x3f8cb466d916479b,45,56),(0x263af3aa017ff37d,45,60),(0x1348b7bcf8475897,48,48),(0x56ab9bf3494d2602,51,51),(0xaf63ceada76dede,51,56),(0x500626c533dcb971,52,60),(0x5473d6d70c4ff10,53,60),(0x90ba113120c6db,54,59),(0x1f95e6aeeebe59f9,55,59),(0x310bc38a52c42a39,55,60),(0x184d39f038273522,57,57),(0x25606303d730468e,57,58),(0x20a5dbe426012da2,59,60)]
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
theorem conclusion : AffineWireTree.Solves t2828 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2828

namespace W113Vega13.C08.N2829
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2829
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2829.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1d7604d29d6bb5d4d7dab8,0x1001021010011,[.raw 2 0x1f7ddf5 32 0x13402643a69396430642c042b64272820021f021e021c02165010040f02bb1b]⟩,⟨2,0x1252b67df5a47d3fce7238,0x11011000012,[.raw 2 0x3d75ff7 19 0x13302053805370535012b041206110810140f]⟩,⟨2,0x83cce0abbe12601300188,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13702012c02]⟩,⟨2,0x1afc41ced6f99142ec0c4,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x4709be74c7763d6c27c0c,0x1100100111102,[.raw 2 0x17df55f 19 0x53805370535012b041206110810140f013302]⟩,⟨2,0x2b5fbf01daa822d101604,0x1001010111002,[.raw 2 0x1f7757f 30 0x1963b01963a01963001962c062b01280a1a3c193c183c1002c515013602]⟩,⟨2,0x3e10119b64d6350bf5b4c,0x1020010101110,[.raw 2 0x1ff7757 21 0x12d0219381930022b012801261e1d0a140a116411]⟩,⟨2,0x3968eafd319f5ebce89c4,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x6d43b3c6d8efeeae79e0,0x1010010001102,[.raw 2 0x1df7f5f 30 0x13a020f394635462c042b341e2e1d0c1c061b121a06195613061102bb19]⟩,⟨2,0x20b651e20573c922c8b8,0x110101001102,[.raw 2 0x35ddf5f 19 0x138020304193b19391934192d012b0129320d]⟩,⟨2,0x5e0a2919956457f954c4,0x121101010001,[.raw 2 0x375ddfd 21 0x19381930022b012801261e1d0a140a116411012d02]⟩,⟨2,0xa51c57d0ae1a4fd3e0184,0x1020010001101,[.raw 2 0x1ff7f5d 19 0x13a0205390a2d052c0220061d02190a0c0a0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2829.length) := [(0xd26a911a57240b85b05c8,1,42),(0x1d4a7118d27f978f75d68,11,13),(0x94b10ae5d336a120ffb98,11,24),(0x3d574d179d172ffbd9e788,11,29),(0x975d374a5680ab9ced450,12,26),(0x4f8cb10bef46d726005448,12,31),(0x212adb3c4f4796a3560b38,12,33),(0xdec278d693ca322d23b82,12,43),(0x81db717b4d11781e1d30,13,16),(0x33e7590bf02bcbdbc4,13,43),(0xb04ff636bbb7432fb9e0c,13,52),(0x5becf0858a772e626d460,13,58),(0xc02b684bed463afa36c0,14,24),(0x26a23b2b7187bd1858b1ac,14,52),(0x1d35b0a375c941c68b2e8,15,29),(0x108f25f0f64aa7a155d4ea,15,59),(0xef288c9a615a9fdb4a440,16,16),(0x4c5bcad702c36bd6888b8,16,18),(0x6a735b0542b43d19e4f8,16,29),(0x5955ba7463eb2190c4db80,16,57),(0x830e8a4fabc4fde1c805d0,16,58),(0x42bf3d6bf6a555f7360896,16,59),(0x1080490353ac4862ed2218,17,17),(0x43a513452445be2c0ef48,17,24),(0x40267ad544cf88cf4db48,17,29),(0x15ba37224fa66d3a5ecf2,17,43),(0xba1fff0c626871fd55328,17,45),(0xb7bd68fc0cee296a4f2e0,17,49),(0x275aef976d0b7fbd9c8254,17,52),(0xd139903f1f02b569ae2,18,43),(0xd2b4d825f563c45d1a0a8,18,57),(0x45dfa572dcf4c35b50400,18,59),(0x63bdf7ef1e743101c7aa,19,43),(0x5af29863577f3de0287d8,19,52),(0x226421c1b0556070efd040,20,52),(0x47962849da215b726e6a4,20,57),(0x66e679ca942667c158348,21,45),(0x57a3b27a73a80e677849c,22,52),(0x659cf095b73454a986f84,23,59),(0x95c5dd56bb93f0347450,24,31),(0x16425740bf9e9642d09b8,24,33),(0x1835552210127d28603ca,24,43),(0x25225d9ada5336eeff414,24,55),(0x2764cc1a27f80480cdf610,25,59),(0x208f2fbbfc406ae15cbc4,26,58),(0xe626748573c3f68f9118,27,57),(0xd09f1b4ee378a52ca0458,29,30),(0xd1aa332f371fe45d1bc98,29,31),(0x150a5abd3dfee762e64f20,29,36),(0xa3fff0394873a3e7cba6,29,43),(0x11b124c5166f40cfa2c28,29,52),(0xbc8f2487d3622d51c07e0,29,57),(0x71f9d46dbc17492368f68,29,58),(0x14a274f018e37c1f5005b0,31,59),(0xe51e57e55a92486631d8,32,32),(0xd4aeda46aa75b3097694,32,45),(0x36248ce2ba81210b30e08,32,51),(0x575b068e100492e802054,32,56),(0x1bcde4da5cacb9a674664,36,38),(0x3b87280a6df0414f0e428,36,41),(0x2334d79bc2a5c79f05e2,37,43),(0x2d7295942d2b95c0a7909,38,59),(0x577dd5ff21bed78712cc,40,44),(0x37cc6d1b9328bcf8b7f54,40,57),(0x1a86359e613627cd61c14,40,58),(0x19a6941f43b8a7f1181a6,40,59),(0xec90520ac4f4dffb8e2,41,44),(0x344e4f249df5b843cc76,41,58),(0x46e929aa8a1d85659e83,43,43),(0x7fe8a20c06b703265756e,43,46),(0x2651a84024747cd6bbbb5,43,48),(0xb09e159c8fa20214d333,43,58),(0xf4e94c59cd5d86e8b1444,44,58),(0x3961b405c47e4bc8b8792c,45,54),(0xe05134fde9943affa9bec,48,48),(0xbd4b7400daf236c77227e,49,57),(0x2200291c60402da6f5ccc,53,53),(0x1ff356ed6a8746b4d26cfe,53,56),(0x3381133967ef2688f506ac,57,57),(0x2996bac9dbaa4beb0dab86,57,58)]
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
theorem conclusion : AffineWireTree.Solves t2829 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2829

namespace W113Vega13.C08.N2831
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2831
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2831.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x12b6ebf31663ca56bef80,0x11021000011,[.raw 2 0x3d7dff5 17 0x13302193b1939192d012b01263224190d]⟩,⟨2,0x414a4dabcf2c1c2e2560,0x11011000012,[.raw 2 0x3d75ff7 19 0x13302053805370535012b041206110810140f]⟩,⟨2,0xbfe196c4332fa4f11900,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13702012c02]⟩,⟨2,0x65aef0e891f7805549a0,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x2c2a1994dce4144a3600,0x1101001011012,[.raw 2 0x177dd77 38 0x13b0202933908cc38048d3304a62d182b022a0c2802c52703f424089a226e1901dc1808e519]⟩,⟨2,0x420651a4faf6d7588ec0,0x1100120111100,[.raw 2 0x17df55f 17 0x193b1939192d012b01263224190d013302]⟩,⟨2,0xa637b6280ca73a13060,0x1100100111102,[.raw 2 0x17df55f 19 0x53805370535012b041206110810140f013302]⟩,⟨2,0x11ba9cbd0e932b090c20,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x2496887e2bb734d8ac10,0x101121010001,[.raw 2 0x375ddfd 41 0x5bc3b0bdc390bdc340ac63005bc2c3b2b04281e2615be2402c01f02ac1d028e180a1116ed1b012d02]⟩,⟨2,0x23d744a2129d23602e30,0x121101010001,[.raw 2 0x375ddfd 21 0x19381930022b012801261e1d0a140a116411012d02]⟩,⟨2,0x5aad4388fd31ee43d9a0,0x1001012010011,[.raw 2 0x1f77df5 10 0x134020138012d012c06]⟩,⟨2,0x1b7f9e57d332ab973140,0x1020010101110,[.raw 2 0x1ff7757 21 0x12d0219381930022b012801261e1d0a140a116411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2831.length) := [(0x223da6687d180b12b5c40,12,30),(0x531c85bd0111c56650,12,53),(0xb884470a2bca1e982900,13,36),(0x27265deb75b44e5f01900,13,55),(0x4696f26d636a4de7c040,13,57),(0x963c77a3421bd9c2ff4,14,43),(0x1d3a3cce906ed3d11a20,15,43),(0x6521ad0c6f4dbf3fc5c0,15,57),(0x106afe1feb5e0d99e66c0,16,16),(0x3f1382e406788beb4420,16,43),(0x135d75cfbbf3df15f9e20,16,48),(0x4440e827b3b935a9e5c0,16,55),(0x3fbb41d1a5c2b6d7e09c0,16,57),(0x21e62692baa5e05d891c0,16,59),(0x13312dc2d6576d71ff000,17,57),(0x50361f946dc38f3dfa40,17,58),(0xc03eff72ba4d73f7c96,18,43),(0x7c70e398be0d348a6d80,18,52),(0x6966bcb01123eae34200,18,58),(0xf999cf8468b68deea220,18,59),(0x113a71c98ac7be3b1bf80,19,52),(0x3a0c0848e796be576a380,20,36),(0x3346eac4a9f89291286f0,20,45),(0x95941ff2882fe911c140,20,52),(0x6ab5a14473390d314740,20,59),(0xcc46ad7798d86ee3aa40,22,36),(0x7aee83fc3ebd574bc34,22,43),(0x63752b0db511180060,24,24),(0x48b3464957e11ba205a0,24,44),(0x22b5ef03bbed6f31bf120,24,57),(0x14284f5ea69298ae9e060,24,59),(0xfbdea9ebfeb96945f8c0,25,34),(0x2c3fa17112778b0a1c00,25,46),(0x71ab0d855e88233b33a0,25,51),(0x793b74c2c86fd944cc00,27,59),(0xb77403f77ccb9688a300,29,30),(0x107c9f04027e983a06e40,29,32),(0x3838ad94f370788de7a00,29,36),(0x863cd2777ebe829d9aa,29,43),(0x300502516371e67e540c0,29,52),(0x14c6ee3d64d69cf4a3b00,29,56),(0x244c36b9b9867c9f46480,29,57),(0x87fcfaf9dc876b9b2960,29,59),(0x1fd0881e3ac0884156f80,30,34),(0x3bfc3c91382bbd8f2240,30,49),(0x49a97c3f9f9a120815b0,31,45),(0x5b3579c3046a3d9d3ea0,31,55),(0x133147be631ad29121490,32,45),(0x194e27ccf86f9168c4b40,33,45),(0x2a6e788e565039e0ba80,33,55),(0x4d62009188972c21322e,34,43),(0x17bf26d8a0cac086f0860,34,52),(0xac9fd8719703ea3d8f80,34,57),(0x486210ffda217181ed680,35,51),(0x5e69a0fd45c14cfc0bc0,36,40),(0x548fd40dcee98a13edfa0,36,49),(0x11a05e7b97ca3c95452a8,39,45),(0xd68601f36ea298cfd2,40,43),(0x8db5484fe1685cb6e0,40,59),(0x1322578786f7d10eeac0,41,59),(0x544f49b15f4ab94642e8,42,45),(0x127e113b206602d4019,43,43),(0x84b1f0136b055dd997e,43,48),(0x1ce3d61a8d52742b17be,43,49),(0x15c758e3552055a8a609,43,57),(0x4d54bbdd8669067846b50,44,48),(0x1f90bdc6b387a702edb98,45,56),(0x5767589cebc1d5c37e950,46,53),(0x34b59c30d70c52d05d210,48,51),(0x4907c88acd1ddc4d68480,49,52),(0x55600465f7c94634a630,49,53),(0x2a8f5895ac58adbb18b30,49,57),(0x2f22acb74cce4fa4530b0,49,59),(0x6c49ea92a05f5290d28,50,53),(0x325b14aa25ac17f3dcf40,51,56),(0x15e24d79ddaab3a953210,53,56),(0x33ede24ac764fe639b320,54,56),(0x1d8446b3be1cddb9a2590,56,58),(0x940a7e29f053f6a28d80,57,57),(0x8c5990c2b04098d7c798,59,59)]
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
theorem conclusion : AffineWireTree.Solves t2831 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2831

namespace W113Vega13.C08.N2833
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2833
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2833.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xb6c84e831d8c656a7268,0x11011000012,[.raw 2 0x3d75ff7 19 0x13302053805370535012b041206110810140f]⟩,⟨2,0x85b18e1927500d193e54,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13702012c02]⟩,⟨2,0x1f41429e91544e0e31dc,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0xa2c15172da7f087953d0,0x1010010001112,[.raw 2 0x1df7f57 11 0x13702192c012b012a1907]⟩,⟨2,0xe1dd3d72ce8f0688498c,0x1001021010011,[.raw 2 0x1f7ddf5 30 0x13402193c7d3b01af397d30192d062b012846200a1f6e1003f40303c217]⟩,⟨2,0x513386c70bb12a47c728,0x1101021010011,[.raw 2 0x177ddf5 10 0x134020b04013b020304]⟩,⟨2,0x17d4570d5a2408c3ce64,0x1001010111012,[.raw 2 0x1f77577 29 0x3c23c03c22c112b012901280a2101c81a01b41901b410079d13013802]⟩,⟨2,0x2a37b243326f6e96c64,0x101102111000,[.raw 2 0x375f57f 10 0x12c0201380134012d06]⟩,⟨2,0xd2517dc0e145b32e580,0x1100100111102,[.raw 2 0x17df55f 19 0x53805370535012b041206110810140f013302]⟩,⟨2,0x411be89db6c2d9b319fc,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2833.length) := [(0x32960b5b50f06bf9859dc,3,49),(0x7a35f41b0d7f731ce15b0,11,11),(0xc942df1c9956e1c2d2e0,11,14),(0xac7da64bdd1826ed1ad8,11,17),(0x1ec5f98188999937b4ad0,11,18),(0x13cfdca4a9b795b528d0,11,19),(0x2f4929c5999e89a42cf38,12,16),(0x18850f7a72e765b1bbdd0,12,26),(0xf506af820ca231fbceb8,12,31),(0x4244a6fe3830cb063a0,12,43),(0xacb8212acb252ee6e5f68,12,53),(0x4870b70f5340226226d8,13,53),(0x27ece8b2eb81be0e3568,13,55),(0xd3e050e76f9a51e9f28,14,43),(0xed9f89fd6cdc88d9a1ac,14,52),(0x246bac6a95517493a0fc4,14,55),(0x31488cf285a336d5a5950,14,58),(0x4fc7c0af35332308530,16,16),(0x1824fef7858cc3681c400,16,36),(0x19b60af6d18b64aef50,16,43),(0x224a2502fdc812c479bf4,16,57),(0x203cfeb430e90d0d4ffd0,16,60),(0x366394edad83223b5640,17,17),(0x67ed6934604a04c1f678,17,24),(0x44e700a489bbd162e2c8,17,45),(0x391825684fe6d6fa04574,17,52),(0x5311e93b405fb409456,18,43),(0x50096fc157b0a0dc52c,18,45),(0x12d61efa8ecec856604e,18,57),(0x2cfb5c5ecea06d9c1bc40,19,36),(0x95246afb27e660381678,19,45),(0x77eb5ef66dc76206b33c,19,52),(0x2569e7198526182a20d0,20,45),(0x42e8bc0ee3f5603185b4,22,45),(0x1498cbd4e37cce21c5218,23,60),(0x1417080f25ef38691b78,24,24),(0x1b2297a51af0e314b108,24,29),(0x306a87a4e5a618ec034,24,43),(0xb7f7ea32dbebc3e4eb4,24,60),(0x1763f630cd3f50967d38,25,35),(0x3378aeedd45970c8e4b60,25,58),(0x1be5da9de26f4009c2168,25,60),(0x243ba2946a06d0ae5c40,29,32),(0x3f9993c0fdddef14ebe8,29,33),(0x31d3d007124212c78970,29,51),(0x8bdc88a4f516e769f86e,29,57),(0x124f84862f1f74722cba4,30,60),(0xd036afff4edf55105a4c,31,49),(0xe90d0e54db0ffb37955c,31,56),(0x25bbe4d53841ea162f894,33,45),(0x7fab6e8e3caeeae0d5a0,33,49),(0x47d8ca7b76fc3a06185f0,34,36),(0x4959ee8eb0685e75f6312,34,57),(0x1c8fc78a7a1334916de60,35,35),(0x459339bf0e306e071254,35,48),(0x2c18fc07c4070faa4c90,36,56),(0x31f3da4f34d968151daa8,36,60),(0x27bbaf6e9587df5e00f,40,43),(0x2075620d141ec72751f,41,43),(0x1ddd3f51b6413c1048,42,43),(0xd5611e90dab6bbcca,43,43),(0x49044a8c40b7dc45dcf3,43,52),(0x2ba06d7d26cb4254d743,43,55),(0x9fe6bb28d7023acb592,43,56),(0x22ae0deb194c7912581,43,60),(0x746e2d99d6fd74545eaa,44,60),(0x199b3f7d0787253f19f0a,45,53),(0x2db758a2da3c23c41a02a,45,55),(0x33edae333074e152ab1e,46,53),(0x104c8b51d5b6fc076b480,46,58),(0x98b0c03a9de3e4575d46,48,53),(0x12e7c6951556419bef10c,48,60),(0x2b1ce3f81d0ff0156ddc0,49,52),(0x3eaae274c071c3a767380,49,55),(0xdc860e456dac277d9f5e,51,51),(0x162a559c8005602efa9d8,52,54),(0xb0b32e071dd0968c2e36,52,58),(0x3819b23a5eef1871d9074,53,59),(0x54cde6b0f67bbd4ddd3ba,56,58),(0x7c605d37d70401a47ab5,57,57),(0x314f85b44bd2392124b5c,57,60),(0x8030a1a869ab6aade948,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2833 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2833

namespace W113Vega13.C08.N2834
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2834
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2834.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1c8a435e2afa4fa00,0x11012000011,[.raw 2 0x3d77ff5 10 0x13302013c020c020306]⟩,⟨2,0x1026d8eba94031aca,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13702012c02]⟩,⟨2,0x21a57efb7d9157a6,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x738d036a8c8c63a8,0x1010010001112,[.raw 2 0x1df7f57 11 0x13702192c012b012a1907]⟩,⟨2,0x6cdb389a5e55d12,0x1020010101110,[.raw 2 0x1ff7757 21 0x12d0219381930022b012801261e1d0a140a116411]⟩,⟨2,0x8bbf8004f0a5a7fa,0x1101021010011,[.raw 2 0x177ddf5 10 0x134020b04013b020304]⟩,⟨2,0x6cebb263eb886f02,0x10120101100,[.raw 2 0x3ddf75f 10 0x13b0203040134020b04]⟩,⟨2,0x215acdc2446d0078,0x1001021010011,[.raw 2 0x1f7ddf5 29 0x134027d3b01af391937019630062b012819274620781004a60303db15]⟩,⟨2,0x1a8484b5ee4f5f2c,0x1100102111100,[.raw 2 0x17df55f 10 0x13c020c020306013302]⟩,⟨2,0xd9b9b4e25f9d9ec,0x110120101100,[.raw 2 0x35df75f 29 0x7d3b01af391937019630062b012819274620781004a60303db15013402]⟩,⟨2,0x1b46984c8f6df7a0,0x1000120111110,[.raw 2 0x1fdf557 29 0x193c1e341e2d052c012b3c240221021a16180c10280364015519013002]⟩,⟨2,0x391f8c29b8bb65d8,0x121101010001,[.raw 2 0x375ddfd 21 0x19381930022b012801261e1d0a140a116411012d02]⟩,⟨2,0x4270d93c91d0e078,0x1001010110012,[.raw 2 0x1f775f7 10 0x1340222040138020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2834.length) := [(0x60a47255e5384c1f4,1,14),(0x1e98482910ae1e208,3,13),(0x3d4bd2b2e3f7c3f6,3,43),(0x10ba610048379bf4,9,43),(0xbdfdc09c07f049fb4,11,11),(0x138da452e7312f494,11,13),(0x12b66bbe87c8ffd28,12,36),(0x3201dc8cdf95138d2,12,44),(0x99846382291a66142,12,53),(0x5d01d588c44131390,12,58),(0x4f4a1efdc5025f28a,12,60),(0x115a38aa0b189c9c,13,43),(0x2bbc231e5c7c2f704,13,55),(0xec348d7277e8520e,13,58),(0x1de2e7950cca654f6,15,55),(0x5dcaf170f1aff9070,16,34),(0x8ac6c1d57061148ec,16,51),(0xe46d15ba5b9072ac,17,35),(0x157ac0392e3bc0970,17,55),(0x19d85f177a742db70,17,58),(0xa83b7ae973d6b63e,17,60),(0x294167555fb5a968,18,18),(0xf43aee569180e03e,18,52),(0x766dc9918a39ad7c,18,55),(0xcbaa75f816a12e8,19,19),(0xec66345750ea8bc,19,25),(0xd9a05150adf1c95c,19,36),(0x13277080191c66d68,19,52),(0xdff686ae5d464010,20,36),(0x157bf0615268f254c,20,55),(0x10e4efe4e55e06a0,24,24),(0x7efb2afa6af3a78,24,43),(0x2b97bedd0b26b276a,24,44),(0x2f731dac0fc6ba2e2,24,51),(0x2762ebbad05061836,24,55),(0x1c4b9ac882cfa3666,24,57),(0x7eedf1da87dc9fc8,29,31),(0x5ec239c67e10f67ac,29,36),(0x1ae6a61ccea78bd2,29,43),(0x41e29200dae9cdee4,29,44),(0x15767002f366b133e,29,52),(0x2e63f7f4a924a14a4,29,55),(0x978f041533fa33b8,29,57),(0x5121d4e771867b8dc,29,60),(0x5996d777ba180de0,31,45),(0x222f3e584c4aa572,33,45),(0x1342d820384bdc402,33,55),(0x219ad669e77292326c,34,36),(0x9756d11fe71b3908,34,43),(0x33aead33ffede0014,34,44),(0x2b4e9d59d8c3121b2,34,52),(0x8e295a8c4925a7618,34,57),(0x6b207f3824ac7a6d4,35,35),(0x652a730c194be09a2,35,52),(0x4a3bbd1c875e4d43c,35,58),(0x4331fdef27132e54e,36,45),(0x235bbc7e4a21c0146,36,46),(0x74e994e2f7b7e24,41,55),(0x69b91500be2e597b,42,55),(0x1bfb959d351f680,43,43),(0x12fa045051143890,43,44),(0x5bad800ff7d6771c,43,45),(0x5a0afd690af2045b,43,46),(0x4b29cfeb2f80674f,43,48),(0x6f360115cbe08f08,43,51),(0x6ac409ab8d577495,44,44),(0x56792ed1dacdd83ab,44,45),(0x75783be63543979e5,44,46),(0x25f9e32f6a9fd666e,45,53),(0x448df3167c1a074af,45,54),(0x4afb8ba5f0128aa0,46,58),(0x5cc398c6070b079c7,47,48),(0x3aa10168af0e2a645,48,58),(0x736a425c9204255fe,49,52),(0x61f33469df126600f,49,58),(0xfeeb6f90526132908,51,51),(0x557485734e9778f84,51,57),(0x7cea24a274a055472,55,55),(0x37f7e3c67e11f03c,56,60)]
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
theorem conclusion : AffineWireTree.Solves t2834 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2834

namespace W113Vega13.C08.N2837
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2837
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2837.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x4e87e,0x11011000012,[.raw 2 0x3d75ff7 19 0x13302053805370535012b041206110810140f]⟩,⟨2,91262,0x1101021010001,[.raw 2 0x177ddfd 8 0x13b020b04012702]⟩,⟨2,0x3d5c1,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13702012c02]⟩,⟨2,81935,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,90790,0x1001021010001,[.raw 2 0x1f7ddfd 21 0x13b02053a0535052c0527021e021d0410020f1411]⟩,⟨2,0x1fb6f,0x1020010101110,[.raw 2 0x1ff7757 21 0x12d0219381930022b012801261e1d0a140a116411]⟩,⟨2,3068,0x1001012010011,[.raw 2 0x1f77df5 10 0x134020138012d012c06]⟩,⟨2,30051,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2837.length) := [(1621,0,0),(3633,0,1),(3710,0,2),(3379,0,3),(3529,0,4),(3549,0,5),(3459,0,6),(3537,0,7),(3514,0,8),(3322,0,9),(3592,0,10),(3489,0,11),(3530,0,12),(1560,1,1),(3595,1,2),(3592,1,3),(3574,1,4),(3146,1,5),(3290,1,6),(3796,1,7),(3837,1,8),(3781,1,9),(3221,1,10),(0x288796,1,11),(0x5d5fbb,1,12),(0x425ef,1,48),(0x50b62e,1,49),(0x4f1ed,1,59),(1502,2,2),(3591,2,3),(3176,2,4),(3846,2,5),(3553,2,6),(3317,2,7),(3272,2,8),(3387,2,9),(3646,2,10),(3426,2,11),(3556,2,12),(1731,3,3),(3561,3,4),(3449,3,5),(3606,3,6),(3424,3,7),(3407,3,8),(3510,3,9),(3511,3,10),(3511,3,11),(3453,3,12),(36729,3,43),(1494,4,4),(3708,4,5),(3521,4,6),(3684,4,7),(3356,4,8),(3659,4,9),(3547,4,10),(3426,4,11),(3590,4,12),(1332,5,5),(3526,5,6),(3997,5,7),(3644,5,8),(4305,5,9),(3071,5,10),(3537,5,11),(3298,5,12),(1586,6,6),(3507,6,7),(3947,6,8),(3270,6,9),(3443,6,10),(3545,6,11),(3525,6,12),(1454,7,7),(3281,7,8),(2761,7,9),(3809,7,10),(3449,7,11),(3553,7,12),(1446,8,8),(3659,8,9),(3658,8,10),(3434,8,11),(3503,8,12),(1141,9,9),(3918,9,10),(3543,9,11),(3658,9,12),(1617,10,10),(3535,10,11),(3414,10,12),(1729,11,11),(3500,11,12),(0x62632,11,16),(0x63d15,11,17),(0x3023d,11,24),(1710,12,12),(0xc044b,12,17),(39290,12,24),(0x3ae9ad,12,36),(0xa3bf3,12,44),(0x417731,12,52),(0x2516c5,12,53),(0xa80eb,12,58),(21537,13,17),(28503,13,43),(20602,13,58),(0x1fbbe,15,58),(68670,16,17),(0x34f48,16,34),(88170,16,36),(0x2a58e,16,44),(0x1ad7f,16,53),(0x3fc3a,16,58),(7225,17,43),(0x3982a,17,45),(0x1e84e,17,57),(0x51e15,17,59),(85138,18,24),(4314,18,43),(37869,18,58),(71105,18,59),(25123,19,59),(45670,24,24),(0x8b565,24,34),(10134,24,48),(0x2cd33,24,59),(1219,28,43),(0x186280,29,36),(0x4359a,29,45),(0x2fad6,29,53),(0x81459,29,58),(0x92886,29,59),(3326,30,43),(2121,32,43),(1375,33,43),(0x85b842,34,36),(0x336275,34,45),(0xe7a59,34,53),(0x1eee4c,34,58),(0x396e46,34,59),(17667,35,43),(79627,36,48),(0x1b6491,36,49),(0x45d56f,36,55),(26793,40,58),(1309,43,44),(24294,43,47),(20920,43,51),(10221,43,57),(86061,44,48),(0x8d2fd,44,55),(0x2aef5,45,49),(0x2d395,45,53),(0x25266d,45,55),(0x5577a,45,56),(27311,48,53),(0x45f2a,48,58),(0xc7e29,49,53),(0x194f62,49,58),(0x2ce39,53,57),(0x1e54af,55,59),(0x75f26,56,57),(96187,56,58),(0x5e14e,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(866,![26,-11,-40,16,-31,17,-13,6,8,3,-2,-3,7]),(280,![6,-24,-40,-5,-22,26,-22,24,8,5,14,-12,-31]),(59356,![2,-2,-1,1,-1,2,-1,2,-2,-1,-3,4,4]),(53356,![0,2,-1,0,0,3,0,-3,-1,-4,2,0,1]),(418,![4,-18,11,1,0,-34,-1,29,8,40,-20,1,-6]),(816,![10,16,-17,-6,-11,0,27,-2,-40,24,4,-7,-2])]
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
theorem conclusion : AffineWireTree.Solves t2837 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2837

namespace W113Vega13.C08.N2838
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2838
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2838.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x719d9ff8724036191a4,0x21011000011,[.raw 2 0x3f75ff5 13 0x13302193b012b0126320c1909]⟩,⟨2,0x4df12a96c76c138072,0x1021011000011,[.raw 2 0x1f75ff5 11 0x12e02193b012b01261907]⟩,⟨2,0x346357cb5c892a62c6,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x46a944683229245e84e,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13702012c02]⟩,⟨2,0x33cdabee0821da706dc,0x1120100111100,[.raw 2 0x17df55f 13 0x193b012b0126320c1909013302]⟩,⟨2,0x216820b31371a65e32c,0x1010010001112,[.raw 2 0x1df7f57 11 0x13702192c012b012a1907]⟩,⟨2,0xb9a54b99d8b08fe6a0,0x110101001102,[.raw 2 0x35ddf5f 10 0x1380203040134022204]⟩,⟨2,0x2c89881c628b0dad3a4,0x1001021010011,[.raw 2 0x1f7ddf5 21 0x134020a3b053a0f3014240a230220061802101411]⟩,⟨2,0x467a54445a857fdb9e,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x24e0bc07c55d191fc0c,0x121101010001,[.raw 2 0x375ddfd 21 0x19381930022b012801261e1d0a140a116411012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2838.length) := [(0xc394724535cd8ab872,11,43),(0x1f093b33657e15034870,12,25),(0x1e57b0fcfc8a7f079d68,12,30),(0x1112704beb48dee36f74,13,36),(0x217f4b0f681001bd0c,13,43),(0x11768f042569694c3ca,13,44),(0x7334820573f1bde7eb2,13,52),(0x163c5adfff99c468912,13,58),(0x300d2ec1230ce76b88e,14,52),(0x64a005c5f54a07363a,15,43),(0x4f841ee8b4ecce960f0,16,16),(0x1f399528f22887945e0,16,18),(0x2a00978a6961f546a28,16,24),(0xd75d1e2749d7e3d25e,16,43),(0x7dcf64201a41d04b66a,16,58),(0x155a21132f5d2a12144,17,17),(0x6434ccb8017e7060e4,17,32),(0x657f592534d9881d890,17,36),(0x12ed6b5877925d699a44,17,52),(0x3e4ed6e563f15c79c2,17,56),(0x64d362d9177c741d85e,17,57),(0x13b159cb07a45ddeba,18,43),(0x9724f1dffaec1ba0cd6,18,45),(0x6b2240b07d16d8fef70,20,36),(0x343a1abaae278e9048c,20,58),(0x6104fd3a3272a01edb0,22,52),(0x13ee594be5eda814b0,24,24),(0x1b411c3a601ad7ef4e4,24,30),(0x35462c1326a10828278,24,36),(0xcf3875dd9574c93190,24,39),(0xd4444cf94d6836c6f34,24,44),(0x8d8dce4f248188728,24,45),(0x3770c23b1e3c232882,24,48),(0x83cca57481b8f0c0644,24,51),(0x30116d7baa27d95d8ce,24,58),(0xc0c9ea325ff449299a,25,43),(0x1081b14b7b33bce2d3a4,25,59),(0x5f93f814641858aae8,29,30),(0x5c52df8f2a7d89e1e5c,29,36),(0x743e2a05e0aecbf5914,29,44),(0x1591d7281e7be19e9d6,29,48),(0x5fa81dd888320650870,29,51),(0xbf25d20e2939c298770,29,52),(0x8fb450edd2ef4bf06a,29,53),(0x4780ff7135f2cc27a3c,29,56),(0x878d02163193e21028c,29,58),(0x100e7603aec51034b342,30,59),(0x1f854c4d354e3d0f8da,31,57),(0x1abdbbefb59aadafce,32,43),(0xff00e3dcbe481b70fc,32,57),(0xab862b0cd3ef1e76732,32,59),(0x1fab3196286f259ceec0,34,36),(0x112a24045955121cadda,34,52),(0x57c158dfb6a15acc12e,34,58),(0x29feef8bb50f3c57ee,36,38),(0x5a4b8f4af6edda2bda,36,41),(0x15ec0e961ef52b49768,36,43),(0x10509924b42aad877abc,36,49),(0x4f542968574adcf06f,38,59),(0x91d8dbd0167dc22f2,40,43),(0x5b48f70886d9b4608,43,43),(0xc21974384e03f799b2,43,44),(0x1de98daa5054ff99af,43,57),(0x90bdc65c39a955ef750,44,46),(0x2a27e02ac363880c8b0c,44,48),(0x577f0124378608d443d,44,49),(0x2e3c8736897b9063cfa,44,51),(0x1d0b9bfc9a274e7e281a,46,53),(0x13093e05eaa5ff9877b4,48,58),(0x8c5520a3d368845c7db,49,52),(0xcc3dffbdf5346fcf0ab,49,53),(0x13e0070ecf390eb51be1,49,58),(0x21453bcfe02232c40d41,51,51),(0x4d19cb393f4f9217a39,51,59),(0x75bc41bee2190e478d8,52,59),(0x32a6cceb9b945164605,53,57),(0xb12ee3df9379e634764,55,55),(0xefbcb12d106d9dd6eb0,55,58),(0xba97f673b3df5e9709b,56,57),(0x145c0fbb6eb97f845ecb,56,59),(0xa16d615c7210721dcdd,57,57)]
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
theorem conclusion : AffineWireTree.Solves t2838 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2838

namespace W113Vega13.C08.N2842
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2842
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2842.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x3611a,0x11011000012,[.raw 2 0x3d75ff7 19 0x13302053805370535012b041206110810140f]⟩,⟨2,0x234b1,0x1101021010001,[.raw 2 0x177ddfd 8 0x13b020b04012702]⟩,⟨2,0x3219a,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13702012c02]⟩,⟨2,72373,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x1a5d6,0x1001021010001,[.raw 2 0x1f7ddfd 8 0x13b020127020b04]⟩,⟨2,54202,0x1001012010011,[.raw 2 0x1f77df5 10 0x134020138012d012c06]⟩,⟨2,10621,0x2110010001111,[.raw 2 0x35f7f55 8 0x137020b04013a02]⟩,⟨2,0x1d02a,0x121101010001,[.raw 2 0x375ddfd 19 0x19381930022b02261e1d0a140a12640f012d02]⟩,⟨2,64751,0x1020010101110,[.raw 2 0x1ff7757 19 0x12d0219381930022b02261e1d0a140a12640f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2842.length) := [(1855,0,0),(5136,0,1),(5478,0,2),(3460,0,3),(3272,0,4),(4278,0,5),(4160,0,6),(4202,0,7),(4192,0,8),(4216,0,9),(4202,0,10),(3921,0,11),(4416,0,12),(1793,1,1),(3627,1,2),(4312,1,3),(5288,1,4),(4137,1,5),(4172,1,6),(3757,1,7),(3658,1,8),(3920,1,9),(4030,1,10),(3807,1,11),(3783,1,12),(6399,1,29),(73408,1,49),(0x2064d1,1,56),(1585,2,2),(4319,2,3),(5166,2,4),(4066,2,5),(3872,2,6),(3966,2,7),(3952,2,8),(3880,2,9),(3946,2,10),(3995,2,11),(3700,2,12),(0x8b661,2,61),(2140,3,3),(3820,3,4),(4045,3,5),(4140,3,6),(4669,3,7),(4881,3,8),(4550,3,9),(4269,3,10),(5084,3,11),(4449,3,12),(62269,3,16),(45571,3,48),(1125,4,4),(4798,4,5),(4484,4,6),(4254,4,7),(4086,4,8),(4396,4,9),(4636,4,10),(4247,4,11),(4142,4,12),(1720,5,5),(3608,5,6),(4734,5,7),(5174,5,8),(4266,5,9),(3716,5,10),(4535,5,11),(4860,5,12),(1868,6,6),(4764,6,7),(5198,6,8),(4360,6,9),(3848,6,10),(4795,6,11),(4650,6,12),(1861,7,7),(3344,7,8),(4146,7,9),(4564,7,10),(3955,7,11),(3702,7,12),(1321,8,8),(4120,8,9),(4906,8,10),(3753,8,11),(3290,8,12),(2093,9,9),(4226,9,10),(3993,9,11),(4270,9,12),(1904,10,10),(4177,10,11),(4814,10,12),(1333,11,11),(4913,11,12),(0x59412,11,24),(0x23656,11,29),(0xe92f8,11,36),(0x1e74de,11,56),(92300,11,58),(0x34091b,11,59),(0x1ad381,11,61),(1464,12,12),(31246,13,43),(874,14,43),(79223,14,61),(8143,15,43),(0x2f171,15,61),(0x829e0,16,16),(19860,16,24),(0x7e184,16,36),(23327,16,43),(0x554ea,16,45),(0x494d1,16,51),(0x8632c,16,53),(0x3203f,16,55),(0x5fd40,16,61),(0x30b3e,17,61),(10649,18,43),(4318,22,43),(77887,24,24),(10358,24,48),(92632,24,49),(0x1b470,24,58),(0x1aac8,24,59),(0x5b65f,25,61),(93245,26,61),(21537,29,52),(0x31374,29,53),(0x7e806,30,48),(60564,30,49),(0x91e23,30,58),(0x41de4,30,61),(20321,31,43),(0x62032,31,49),(93381,32,56),(0xca78e,34,36),(0x2ac2a7,34,45),(0x4b748,34,52),(0x128e22,34,53),(0x6b492,34,55),(0x2ad7b9,34,59),(4503,35,43),(0x160e29,36,49),(86621,39,48),(860,40,43),(2122,42,43),(529,43,43),(3877,43,55),(21674,43,57),(0x85c33,44,48),(0x870fa,44,55),(86099,45,48),(0x13431f,45,53),(0x8f843,45,55),(0x1bf64c,45,56),(0xd3755,45,61),(0x6a729,48,53),(0x1eb8b2,49,52),(0x6b17d,49,53),(0x177e40,51,55),(0x3c904,52,56),(0xe6279,52,58),(0xc30fe,52,61),(0x32316,53,55),(0x9a8cb,53,58),(0x63f74,56,60),(97403,58,59),(0x528c8,59,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1120,![15,0,-40,17,-21,8,-10,9,13,-5,-2,-5,-4]),(67,![1,-8,-3,13,-10,27,24,-22,-40,-3,18,-13,-25]),(2231,![5,2,-4,-12,-3,1,-5,1,1,6,7,40,-27])]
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
theorem conclusion : AffineWireTree.Solves t2842 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2842

namespace W113Vega13.C08.N2843
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2843
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2843.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x19eec,0x2010010001111,[.raw 2 0x3df7f55 8 0x13702013a020b04]⟩,⟨2,8136,0x2110010001111,[.raw 2 0x35f7f55 8 0x137020b04013a02]⟩,⟨2,0x21bcd,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13702012c02]⟩,⟨2,6829,0x1010012000111,[.raw 2 0x1df7fd5 10 0x13b0136012d06012c02]⟩,⟨2,8201,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,53460,0x1010010001112,[.raw 2 0x1df7f57 11 0x13702192c012b012a1907]⟩,⟨2,35732,0x1110010001112,[.raw 2 0x15f7f57 27 0x137020b041e3a0a380f350a330a2c012b0a27021f021c04122815]⟩,⟨2,0x2ede2,0x11011000012,[.raw 2 0x3d75ff7 19 0x13302053805370535012b041206110810140f]⟩,⟨2,4491,0x20110101100,[.raw 2 0x3fd775f 10 0x13d020304013c020c04]⟩,⟨2,84947,0x121001010011,[.raw 2 0x377ddf5 23 0x13c020a3d0a3a0f37053002200218021204100a031413]⟩,⟨2,55662,0x1021001010011,[.raw 2 0x1f7ddf5 17 0x13c013a013901310209013d020b020306]⟩,⟨2,63854,0x10110201100,[.raw 2 0x3dd7f5f 14 0x13d020304013a01390135040b08]⟩,⟨2,16622,0x110110201100,[.raw 2 0x35d7f5f 16 0x13d020b020306013a01390135020b08]⟩,⟨2,48979,0x1101021010011,[.raw 2 0x177ddf5 10 0x134020b04013d020304]⟩,⟨2,21389,0x1100100111102,[.raw 2 0x17df55f 19 0x53805370535012b041206110810140f013302]⟩,⟨2,7578,0x1020110101100,[.raw 2 0x1fd775f 23 0xa3d0a3a0f37053002200218021204100a031413013c02]⟩,⟨2,89210,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x13402013d020b020306]⟩,⟨2,58530,0x1001010111002,[.raw 2 0x1f7757f 10 0x13b0222020306013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2843.length) := [(18534,0,0),(36176,0,1),(35379,0,2),(35510,0,3),(36382,0,4),(35439,0,5),(35473,0,6),(35492,0,7),(35383,0,8),(35508,0,9),(35441,0,10),(35517,0,11),(35454,0,12),(18024,1,1),(35731,1,2),(34887,1,3),(36031,1,4),(36003,1,5),(35559,1,6),(35828,1,7),(35549,1,8),(36094,1,9),(35903,1,10),(35014,1,11),(0xc0475e,1,12),(0x59565,1,14),(0x41fd75,1,35),(0x2d59f,1,48),(0x2414c2,1,49),(0x179a7c,1,56),(0x1544c6,1,58),(0x52016,1,60),(17931,2,2),(35739,2,3),(35430,2,4),(36177,2,5),(35776,2,6),(35953,2,7),(35728,2,8),(35806,2,9),(36300,2,10),(35775,2,11),(35390,2,12),(18540,3,3),(36155,3,4),(35620,3,5),(35939,3,6),(35832,3,7),(35915,3,8),(35547,3,9),(35771,3,10),(0xff82b,3,11),(36683,3,12),(0x53c4fe,3,45),(0xa0299,3,49),(17911,4,4),(35608,4,5),(35599,4,6),(35701,4,7),(35427,4,8),(35556,4,9),(35759,4,10),(36086,4,11),(35749,4,12),(17842,5,5),(36158,5,6),(35788,5,7),(36313,5,8),(35909,5,9),(35512,5,10),(35675,5,11),(36347,5,12),(17836,6,6),(35955,6,7),(35703,6,8),(35800,6,9),(36302,6,10),(35910,6,11),(35401,6,12),(18007,7,7),(35911,7,8),(36237,7,9),(35653,7,10),(35832,7,11),(36119,7,12),(0xc2205,7,55),(17836,8,8),(35593,8,9),(36506,8,10),(35948,8,11),(35181,8,12),(18366,9,9),(35785,9,10),(35566,9,11),(35725,9,12),(17653,10,10),(35831,10,11),(36719,10,12),(0x4c127,11,11),(36542,11,12),(0xa4894,11,16),(0x83eca,11,17),(40409,11,18),(68147,11,31),(0x2cbd4,11,33),(0x71d50,11,44),(17621,12,12),(0x31681,12,43),(0x2e03a,12,52),(2877,13,43),(0x64c51,13,53),(1886,16,43),(0x4f935,16,53),(0xa4778,16,55),(43788,17,24),(28997,17,44),(0x3ef42,17,52),(25549,17,59),(0x3f27e,18,59),(3294,20,43),(10079,24,43),(0x1db53,24,44),(0x21267,24,53),(0x2e4f8,24,57),(38772,29,30),(0x44d95,29,31),(9380,29,43),(45679,29,59),(72108,30,60),(18318,31,48),(0x2e50e,31,57),(0x74e0f3,34,36),(8502,34,43),(0x1aeaba,34,53),(0x117949,34,59),(0xae9a3,36,48),(21,38,43),(10440,43,44),(43657,43,48),(37292,43,57),(54785,43,60),(0x5be4c,44,45),(0x31a4f,44,49),(0x79a63,44,58),(93362,45,53),(0xf6d13,45,56),(0x21944,45,60),(0x24754,48,55),(0xa5dde,50,52),(0x1cc93,51,56),(0x6c9d8,52,57),(0xb19c4,52,60),(62735,53,55),(0x2c643,53,59),(0x3b475,55,55),(0xc485b,55,59),(0x158f4f,55,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1914e,![2,0,-4,0,-2,2,-1,1,2,0,-1,0,1]),(1574,![2,12,16,-7,7,-22,17,-8,25,2,-32,-6,40]),(986,![4,2,-11,7,7,-7,-5,19,-20,40,-11,3,8]),(1421,![0,30,6,-40,-15,6,1,3,1,16,-2,-32,-20])]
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
theorem conclusion : AffineWireTree.Solves t2843 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2843

namespace W113Vega13.C08.N2844
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2844
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2844.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x31e084b285b2ba1100486a,0x11021000011,[.raw 2 0x3d7dff5 25 0x13302143c1434012b0620021e081802110810020f500b2d15]⟩,⟨2,0x143557011dd524e05e5882,0x111021000011,[.raw 2 0x357dff5 23 0x12f021e3c1934012b02210a2002190c180a10020f3c13]⟩,⟨2,0x5a934e724c18ddb1ffc876,0x1000210101100,[.raw 2 0x1ff775f 26 0x13c02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x21961fcf4600350f25ee60,0x1000120111100,[.raw 2 0x1fdf55f 23 0x1e3c1934012b02210a2002190c180a10020f3c13012f02]⟩,⟨2,0x352dca2ca4f31810e9ce3c,0x111201010001,[.raw 2 0x357ddfd 23 0x19381930022b012801261e1d0a140a116411013c020104]⟩,⟨2,0x789823795e2f67fd57404,0x11201010011,[.raw 2 0x3d7ddf5 33 0x4f13a04f1331a2b0126028e2102981d0a190a170a15028e140aad15013c020b04]⟩,⟨2,0x92c95012b718ff6dde4e4,0x121011000001,[.raw 2 0x3775ffd 23 0x130020f3c053a282d012b02210e1d0214081102101913]⟩,⟨2,0x47648bcc38eb596a054146,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13702012c02]⟩,⟨2,0x1b0155877534056783af72,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x1b2f0a0834f2a993056598,0x1001010100112,[.raw 2 0x1f777d7 31 0x13202283c1939053819300a2c012b02210620101d0210020f1e0b2803321b]⟩,⟨2,0x77f0f14a937b93e9ef912,0x1110010001112,[.raw 2 0x15f7f57 27 0x137020b041e3a0a380f350a330a2c012b0a27021f021c04122815]⟩,⟨2,0x1e2184d8834fe5d0ec7e50,0x1100100111102,[.raw 2 0x17df55f 19 0x53805370535012b041206110810140f013302]⟩,⟨2,0x10c47c2f6c8a0738851680,0x101102111000,[.raw 2 0x375f57f 10 0x12c02013b0136012d06]⟩,⟨2,0x24eb807e7a8aa15ce1ff2a,0x1001021010001,[.raw 2 0x1f7ddfd 8 0x13b020127020b04]⟩,⟨2,0x10047d02d7538abf69fdbc,0x2010010001111,[.raw 2 0x3df7f55 8 0x13702013a020b04]⟩,⟨2,0xd9109857ea4da0db2fba,0x2101101110000,[.raw 2 0x375d5ff 8 0x13a020b04013702]⟩,⟨2,0x31974014b4be4cfbd473c,0x1101210001,[.raw 2 0x3f5ddfd 27 0x1e3a0a380f350a330a2c012b0a27021f021c04122815012d020b04]⟩,⟨2,0x342ec869f91b6accf2806,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x859a3936d803c52d8f13e,0x1001010110002,[.raw 2 0x1f775ff 10 0x13b0222040136020304]⟩,⟨2,0x2bee4f8e4244844bc2fd0,0x1020010101110,[.raw 2 0x1ff7757 21 0x12d0219381930022b012801261e1d0a140a116411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2844.length) := [(0x2a8b7bf352416da6b8ea80,1,38),(0xb61ddf9cc05d7fe9ca3d2,11,40),(0x93a9ef366f37090fe0922,13,43),(0x1489ca23e60c41fff09910,13,55),(0x326fc28753c6dd66eba7f4,14,14),(0x26fd16bb43f367b54d656c,14,45),(0x8728543418140505ec1364,15,60),(0x83e42da36433be6171f6c4,16,16),(0x2e6dd1946f2f6fbf855834,16,17),(0x6174744530d9d0960179c,16,31),(0xb43eee3f50d9884cd3624,16,33),(0x11fa07fbb3267819a7abaa,16,43),(0x1324df04ee2244b6f98d60,17,17),(0x782554d6750c875de82b8,17,24),(0x12d226ad4a9abb62f1ac3c,17,25),(0x34a30986fb886d905ebbb0,17,26),(0x6839bad5144e9ea6e36456,17,52),(0x7619270867d33fffc9262,18,43),(0x75a82d3189e503dc4f08c,20,43),(0x46cdf3ee5c1fc1459e4692,20,53),(0x2cfe6f8ccebc6b892f5060,20,60),(0x262271552fefb2a92bb792,21,45),(0x46a93022bff44d807ceec0,21,57),(0x27a10250c351b556ae46a,22,43),(0x4f013f4a10d83a53df90e4,22,45),(0x43465b84ee17d45ad0ee8,24,43),(0x380a99b4e64798aa4a1904,25,49),(0x3117bbc03f3897c003f266,25,57),(0xc4bca7e77801395c2f830,26,45),(0x32fed5b5c76e28ebcf48fe,27,57),(0x15783173fff55fc0407fca,28,48),(0xd47d11d811c1a78d02938,29,29),(0x54b77a4bd30e94fb4663a8,29,32),(0xa83b4f8fa3108718e9893a,29,44),(0x515fef7beca748bfb88b8a,29,51),(0x94fb4970770740a90caeec,29,56),(0x76ef611b15b06e8250a8b8,30,34),(0x8980a4047af1f8afe63cba,30,49),(0x2774103c52b7265e52082,30,55),(0xfcb64ec49184a91e4dc3e,30,56),(0x95d4179542741d43bd78c8,31,34),(0x2d4e66a6afe78df2fff8fc,31,45),(0x82a27ff7cd9b9f9431c2e,31,48),(0x5f59ea1c282a55b2486f88,31,55),(0x37caa9854a17cf9bc2a92c,31,57),(0xfaed390f3f7bdd929c688,32,32),(0x44c9ad1990579a4fd55d44,32,56),(0x1b705b178f6f31aa0c7f0a,34,43),(0x1b062c268b3acfdd775150,35,38),(0xb53237fca59be90fcc6f4,35,40),(0x46e0194f7eb3d1ee4a150,35,42),(0xfa6866cb942f77329ef22,38,44),(0x6a73fd3d1f4c1445b1d81,38,53),(0x3bae4314cffe026efab1f,38,57),(0x2f01d5599340b0d1aac7c8,38,60),(0xf7857945254271976c9ec,40,44),(0x530bfd600f684c2b54000,40,48),(0x7d07e502fc17bf513b795,40,57),(0x30d041ba479a244cf7d8d,40,60),(0x1992bc9be1d78b3aab0661,41,53),(0x5f1ea306af0146bfb512,41,56),(0x103bc209bcd4567674589f,41,57),(0xf2c3eaf9f958fcdcd63b8,41,60),(0x999b1892e1c4e50cb8443,42,53),(0x10b7fdcb8da3159032d3e,43,43),(0x9dfbc8e054ab562518790,43,46),(0x346ce413e316c27c423d4,43,49),(0x4ea50908ac8140ecd581c,43,55),(0x24f32285ee9594ee8800,43,58),(0xf4b8b67f0f78ef97be5364,48,48),(0x35bf0feded9b937a4841bf,49,53),(0x75d0ce48ec2080ab90f006,53,58)]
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
theorem conclusion : AffineWireTree.Solves t2844 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2844

namespace W113Vega13.C08.N2845
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2845
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2845.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x3a2b1db5a9ef198,0x21011000011,[.raw 2 0x3f75ff5 13 0x13302193b012b0126320c1909]⟩,⟨2,0x1443057cdd50728,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13702012c02]⟩,⟨2,0x1a41d0d50e488a8,0x1110010001112,[.raw 2 0x15f7f57 27 0x137020b041e3a0a380f350a330a2c012b0a27021f021c04122815]⟩,⟨2,0x459d2626cf182c,0x1020100111100,[.raw 2 0x1fdf55f 15 0x193b193a1937012b0126190b012f02]⟩,⟨2,0x12e5fccdd5c9c3c,0x1120100111100,[.raw 2 0x17df55f 13 0x193b012b0126320c1909013302]⟩,⟨2,0x5485a65e617a48,0x1010010001112,[.raw 2 0x1df7f57 11 0x13702192c012b012a1907]⟩,⟨2,0x2f4bd7527e9ed8,0x110101001102,[.raw 2 0x35ddf5f 10 0x1380203040134022204]⟩,⟨2,0xf1cd919f6f8f74,0x1001011020011,[.raw 2 0x1f75ff5 11 0x13402193b012b01261907]⟩,⟨2,0x274bddd8a04f64,0x1001012010011,[.raw 2 0x1f77df5 10 0x134020138012d012c06]⟩,⟨2,0x93fe2b9a8fd5c,0x121101010001,[.raw 2 0x375ddfd 21 0x19381930022b012801261e1d0a140a116411012d02]⟩,⟨2,0xd8a0cd77865c9a,0x1001011010021,[.raw 2 0x1f75dfd 6 0x13402013b02]⟩,⟨2,0x228115613ec2a,0x1001011210001,[.raw 2 0x1f75dfd 21 0x19381930192d012b01281e190a180a114b11013b02]⟩,⟨2,0xef6ccf4169e880,0x2110010001111,[.raw 2 0x35f7f55 8 0x137020b04013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2845.length) := [(0x4fffbec2af1a88,1,13),(0x98bec889eebac0,3,24),(0x28e259d37b02dc18,3,48),(0x346b9352b58198,11,21),(0x3b8f25a72252968,11,25),(0x9a7ac17773fe08,11,32),(0x10a45e0f190d27c,11,42),(0x793cabca6c38a8,11,43),(0x69d421c134308e0,12,30),(0xb94dddacd5c994,12,43),(0xab2dd31cda176bc,12,45),(0x4d5b83516e3686c,12,53),(0x142f4f988563a00,13,44),(0x39ae8164bd05d26,13,59),(0x9b2698942b71240,14,59),(0x4f579d9ca01ddc,15,43),(0xc0c20c01e5fd22,15,59),(0x797dc8e7fe5c68,16,16),(0x23783e9967cca28,16,24),(0x492f455e1f15258,16,34),(0x9ae7f53a69bfcc,16,43),(0x88691270ec0c9e8,16,44),(0x12cc4330de8e746c,16,55),(0x672a991aa0f4db8,17,57),(0x20fa69025ca20,18,43),(0x1ecb2ecfe5ad714,18,45),(0x4b903d81d2dcd44,19,52),(0xcb4787ec773490,24,24),(0xbf1f92b1816378,24,31),(0x1c5254c9280924,24,43),(0x538699349081398,24,44),(0x312d18622c6651c,24,45),(0x633261270c01764,24,48),(0x5ce0face5205d80,24,52),(0x3d79bb004969738,27,55),(0x6733b041208460,29,30),(0x6ba3c3e41b7cc8,29,31),(0x11ba2bfa48a6ab78,29,36),(0x55f78ea6c0982b8,29,44),(0x3c3021d2e0e00d8,29,48),(0x2d11f5ac8221878,29,51),(0x1da2d7170438ac4,29,52),(0x6deef0a05406ff8,29,53),(0x3a7a4798d6f3870,30,55),(0x69da6290eb7ec16,30,59),(0x46901e59af7eab0,32,59),(0x500d8b4f4807ec18,34,36),(0xd6c173f1112878,34,43),(0xbd6e5587d060b88,34,44),(0x138d6563a8a02a28,34,51),(0x1d6cebde73ab648c,34,53),(0x3535a52ba79834,35,57),(0xacd098b487e1a58,35,58),(0x283b3959935628c,36,49),(0x274e598efb80f94,36,57),(0x37416a01d3c432c4,36,58),(0x77c5e0a76940b6,38,59),(0xa4e0379a1f2e98e,39,55),(0x2d2ac04c2052c,41,55),(0x3b99bb9e9c1db4,41,59),(0xb7063ebba89b4,42,55),(0x1763f0321a124,43,43),(0x26c3a2ade7e66,43,44),(0xc836f07fb19814,43,48),(0x15081e93f149ff0,43,57),(0x6984f08abc11e,43,58),(0x14b8229fc8995,43,59),(0x5085a263c6a9766,44,49),(0xb5516125b3c71fa,44,58),(0xca7e5d3e4482b9e,45,58),(0x23e5f40f9f3c6de,45,59),(0xb78c5947be26112,48,51),(0x11a1422b8fa9e2,48,55),(0x282fb0e8b0a8dad,48,59),(0x1fb7f1448ffc6a60,49,52),(0xae1ea3b2a79546e,51,51),(0xb5b70f726ac716a,53,55),(0xea86946b444c0d0,53,58),(0x5085a263c6a9766,57,57)]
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
theorem conclusion : AffineWireTree.Solves t2845 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2845

namespace W113Vega13.C08.N2848
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2848
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2848.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x4a071a827f8c20e,0x11021000011,[.raw 2 0x3d7dff5 23 0x133025039032b021f021a2018021320111e10040f5513]⟩,⟨2,0xc2503378ad79498,0x11012000011,[.raw 2 0x3d77ff5 34 0x1330278397d2d052b01fa2402210220021f041902120198110210020f020e02841b]⟩,⟨2,0x37380e74b765d2a,0x12010000111,[.raw 2 0x3df7fd5 8 0x13802012c020c04]⟩,⟨2,0x397a5a9174ec090,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x52425ff069c8bd8,0x11010000211,[.raw 2 0x3d77ff5 34 0x1380278397d2d052b01fa2402210220021f041902120198110210020f020e02841b]⟩,⟨2,0x262c757fd8f706,0x1010210001111,[.raw 2 0x1df7f55 10 0x1310224020306013702]⟩,⟨2,0x1e300b61b9c51858,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x98de6171958a00e,0x10010201111,[.raw 2 0x3df7f55 35 0xa392d3646350f332d307d2d042b32270a241e220a200c1201aa0301a01b0137020c04]⟩,⟨2,0xe37cdadd8e9e280,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013702]⟩,⟨2,0x1a8b00a8b4eba066,0x110021000011,[.raw 2 0x35fdff5 26 0x13902012a01290128032614210a1f1e1a66180a140a13029815]⟩,⟨2,0x3244aa4c9e0b8e,0x10010200111,[.raw 2 0x3df7fd5 12 0x1380224022306012c020c04]⟩,⟨2,0xf04551b7adac34,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0xcdc4331600709a,0x1100120111100,[.raw 2 0x17df55f 23 0x5039032b021f021a2018021320111e10040f5513013302]⟩,⟨2,0x5e965d0e1a78382,0x1100102111100,[.raw 2 0x17df55f 34 0x78397d2d052b01fa2402210220021f041902120198110210020f020e02841b013302]⟩,⟨2,0x3a6d0b95506e454,0x1001120111100,[.raw 2 0x1f5f55f 26 0x12a01290128032614210a1f1e1a66180a140a13029815013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2848.length) := [(0x299fec2af0715554,1,13),(0x10afebd03ab96bd8,1,14),(0x45a620a4285ff54,1,40),(0x152ecaa969062130,1,48),(0x3ee9825d3833fb18,3,14),(0x7d10953066e35da,3,38),(0x97f51bc0b96955a,3,40),(0x1874c1e9ca9029c,3,42),(0x2459306ffb190898,12,17),(0x8f69fee9e11aa2c,12,19),(0x1066915eb19c0780,12,33),(0x1a6863c67ca11ca,13,43),(0x1396576333d6c274,13,56),(0x1c6d4dc02ee71c22,14,54),(0x23fce8d2c05d4cd2,14,57),(0x7ba73adac603c10,15,36),(0x1ea11d3769c694e,15,43),(0xe1594260e0fe362,15,57),(0x5317ab0c514dc614,16,36),(0x86d2d77238753c4,16,45),(0x559d4a5c50d6bac,16,56),(0x1eb3ca65200e819e,16,57),(0x6145b3a7b3a1ef4,17,29),(0x2048b02315020ad4,17,54),(0xceccbd742a57e52,18,52),(0x198e7d2cf9767aa,18,53),(0x16e08a88a9a3cf06,19,52),(0xc4a8e424fc8bba0,20,24),(0x1c596648d0638ae,20,43),(0x7dee25979495e9ea,20,45),(0x2c26bebee3062300,20,56),(0x3ab9099024c40b6,20,57),(0x4a33f71badb3798,22,43),(0x2015f31484d803e4,22,57),(0x1172a63a54e777c4,24,24),(0x1bc4281af0893f74,24,29),(0x589d76f1afe61618,24,36),(0x53e76aa34cd2a826,24,45),(0x1264847503670660,24,51),(0x19242983111e6a04,24,56),(0x88af4c89f0bb66c,25,29),(0xda0987505a948c,25,49),(0xd77519e37daa2c2,26,49),(0xbedbe85703c1a10,29,30),(0x24c2218150bf5458,29,31),(0x4353caf8c73c4ac,29,32),(0x19334ff2eb209980,29,36),(0x319a0f0319a4244,29,43),(0x433a3b7e9ce919b0,29,45),(0x124a1b7c9e51f4c2,29,52),(0x2c27c13a71003640,29,54),(0x26757a30f57f2e2,31,43),(0x1202e976d2f55a86,31,57),(0x1fb1f9bf7e19dabc,32,36),(0x30e983d39520538,33,33),(0x35de075e546ae0,33,43),(0x55d2e8ffdadb24e6,33,45),(0x27e060659fb927ac,33,57),(0x1f734c18fdead766,34,52),(0x8e96b392517f5cc6,36,45),(0x52a5c295902e7d,38,51),(0x131d99e2c4003f,40,43),(0x3e6e95947895601,40,57),(0x1a0730a211bdfa,41,43),(0x5939f4bec0cdf85,42,57),(0x1618e2a1c46a1e,43,43),(0x360b36128fe880,43,46),(0xa9a675a04798b9,43,51),(0x24d8aa51f2732ee,43,57),(0x74949f0296ddc7b9,45,45),(0x3fdcca185090d37e,45,49),(0x55cabb0b71a6f35d,45,56),(0x336b85024aff779,46,53),(0x2c6c1117feb409c3,48,51),(0x2088ec96d9b85b81,49,52),(0x7cfd47f4bf482a3,50,52),(0x539b474105a064e7,51,51)]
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
theorem conclusion : AffineWireTree.Solves t2848 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2848

namespace W113Vega13.C08.N2851
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2851
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2851.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x18fb137831d56cf81d504,0x110010000112,[.raw 2 0x35f7fd7 32 0x13b026e3905366933052e372d022b6424022102200219041742125a0601aa1b]⟩,⟨2,0x24d4fea8c9a03cd82538,0x110020000111,[.raw 2 0x35fffd5 29 0x13b02323419304b2e4b2d7d2c012b01260196241e180a170a11019617]⟩,⟨2,0x2940766fd2c6a5b7ab93c,0x210010000111,[.raw 2 0x3df7fd5 8 0x13b02012c020c04]⟩,⟨2,0x99e2c21b1718aacfcd60,0x110010000211,[.raw 2 0x35f7ff5 8 0x13b020139020604]⟩,⟨2,0x4262451acaca35946562c,0x12011000011,[.raw 2 0x3df5ff5 8 0x133020139020b04]⟩,⟨2,0x8d54f7904761d526d46c,0x210010001111,[.raw 2 0x3df7f55 10 0x13b0203040137020c04]⟩,⟨2,0x678e71bfb11ece013144,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013902]⟩,⟨2,0xac65d2144ff427c119c,0x11011000012,[.raw 2 0x3d75ff7 29 0x13302463b053a28390532232d022b46240220021f2012101104105519]⟩,⟨2,0x5bccce1b4866fc95a73c,0x1102100111100,[.raw 2 0x17df55f 8 0x139020b04013302]⟩,⟨2,0x10720e009c98c46536944,0x1102100110100,[.raw 2 0x17df5df 12 0x13a01390137060133020304]⟩,⟨2,0x14f203c910f5503cc90c,0x1201101110000,[.raw 2 0x1f5d5ff 10 0x137020c04013b020304]⟩,⟨2,0xa763a9ced02976a41fc,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x11fe99477bdacf146f1b4,0x121101010001,[.raw 2 0x375ddfd 30 0x1c83901963601e130072b0628062632240a2001961d320c04a615012d02]⟩,⟨2,0x63ecc869c147baedfaf8,0x101121010001,[.raw 2 0x375ddfd 16 0x13b013901340130012c02240c012d02]⟩,⟨2,0x229ebf458b9d6f5b66c74,0x1020010101110,[.raw 2 0x1ff7757 30 0x12d0201c83901963601e130072b0628062632240a2001961d320c04a615]⟩,⟨2,0xff6ed99e180317547f54,0x1001021010011,[.raw 2 0x1f7ddf5 16 0x13402013b01390130012d012c02240c]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2851.length) := [(0x82720d3e4d1f3a6ca8680,1,14),(0xf40b39efd34a460cac8c,1,38),(0x149d1e4589663a04ebc24,3,40),(0x877addc664775f8307c0,3,41),(0x8d4e4caf2c06fb5cf9bc,13,53),(0x1b4867c496483a4efae64,13,54),(0x7ac09ee3296d4c92494c,14,52),(0x777efa5d6d3c96f8c48d8,14,59),(0x7f391b664a86e6c472748,15,36),(0x285d4256af33df2c14cdc,16,16),(0x115e13c7b5a9eeae235f4,16,43),(0x5df0aa22f816edcdeb420,16,53),(0x3309c7132cacfa8dc79c,16,59),(0xbe158d70e888b7b2ca8c,17,17),(0xe3f9a66e5ee67cdb05d8,17,33),(0x7a0a764c43e99735b630,18,18),(0xfdee2f4a64e3ceff0c80,18,19),(0x2858c731c3943369e6730,18,44),(0x2c6053e75ece4e3756fc,19,44),(0x4c43821af20735e3f5ebc,19,52),(0xcafb970f34e25acadf828,20,36),(0x9dd744e400bb08b5c144,20,44),(0x5ae199c3164762d2bcbc,20,48),(0x348dce938ce995806eedc,20,55),(0x555a6c324445722e03354,20,59),(0x88dd3331012cfa0936244,21,45),(0x20e164af55bd1563ed728,22,36),(0xe6a793dcd4b1bda7cab8,22,52),(0x3aa2a5eb5009f2cd3d8,23,43),(0x512484b747b9c7b29baa0,23,45),(0x279edb52157b22142bd58,24,24),(0x1030a28b0b326b4663bc,24,43),(0x57720e8b059f69cecff7c,24,51),(0x1cbdedff3d1feabe46a0,24,56),(0xb9225143215bfdd187dcc,24,59),(0x362505e2cf6203fc259c,25,43),(0x748647de69484f9c3750,28,36),(0x3692814dbc5e85988b8,29,30),(0x24da7d3d6e6bdca7bdf20,29,31),(0x2df946f33090d33485af0,29,32),(0x859a9dc9e5b3f4dfc2ee8,29,36),(0x24cdcaa8a43cd92cb0bfc,29,48),(0x628c36cfea119025dd580,29,51),(0xc8111a1ad32ed807615e0,29,52),(0x3e7271d4f72826c6b6bbc,29,59),(0x2b2c7ce0d505a6d4c00c,30,43),(0x590c7651774cb41554834,31,45),(0x1b43cf2299b754eeb2acc,31,58),(0x24d2d83026601cd0a1aa4,31,59),(0x13a20e4b14a442457c20,32,33),(0x59b43628d067d8c16d58,33,33),(0x9a6567f10a81671e052c,33,59),(0x332f4b97eb41ba6babc,36,43),(0x28511d33c13997bd8376,38,51),(0x13e641330e30091a1be,40,43),(0x8a5f1bb1fb5c6229c54,40,45),(0x11911d3d07da9a7838d64,40,51),(0x42dc80334f953d6d0f2,42,44),(0x10836cc7cadc46c7eeeb,43,43),(0x681cae53e1120aa9acfc,43,44),(0x1365f7f1eda5645c0a3c8,43,48),(0x1084aebe083c8458f0bf4,43,51),(0x992ae9666895f94ec120,43,52),(0xb497c995e2e81236ea85c,44,49),(0x12c361d8cb2f61ad676a78,44,57),(0x1d3ba1965a814f9391b0c8,45,46),(0x41318dc1ac3751f06d2bc,45,51),(0x2ffe1b50ccce74ebfac5e,49,52),(0x238d22c3de858cee11442,50,55),(0x14940946c430140f5ac679,51,51),(0x3486b92266961f7b6fd0,51,55),(0x4d81c7ab2b4e5b8295440,52,54),(0x2276f973eebb1883b34862,52,57),(0x53e24920b2b2d4e6602c8,52,58),(0x339d884c43cecbb43b24e,53,55),(0x10793217c0efe4c3ea981e,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2851 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2851

namespace W113Vega13.C08.N2853
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2853
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2853.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x254c1950466b631c79c,0x12011000011,[.raw 2 0x3df5ff5 8 0x133020139020b04]⟩,⟨2,0x11b56577f02c3d507b4,0x110010002111,[.raw 2 0x35f7fd5 6 0x13c02013b02]⟩,⟨2,0x1610eec4fdd0db7a54c,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13a02013b02]⟩,⟨2,0x1646e5bfa7711429070,0x1102100111100,[.raw 2 0x17df55f 8 0x139020b04013302]⟩,⟨2,0x38f006926afd76ccec,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13902012f02]⟩,⟨2,0x6f768ce13d6fb402d4,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13a02012c02]⟩,⟨2,0xc2fbeb16dfbdff8cb0,0x210010001111,[.raw 2 0x3df7f55 8 0x13c020137020c04]⟩,⟨2,0x2e55f4d1845f62f95c,0x101021010011,[.raw 2 0x377ddf5 16 0x13c013701340601390130012d022408]⟩,⟨2,0xbbb42f78bdb367ace4,0x1001021010011,[.raw 2 0x1f7ddf5 16 0x13402013c013901370130012d02240c]⟩,⟨2,0x5cceab74c6a86bb45c,0x1102100110100,[.raw 2 0x17df5df 14 0x13a0139013706013c013b013306]⟩,⟨2,0x40d3d9090578342cd0,0x1201101110000,[.raw 2 0x1f5d5ff 8 0x137020c04013c02]⟩,⟨2,0x556a0915d79df5fee4,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x6e6cdfc6a5da40e5a0,0x101121010001,[.raw 2 0x375ddfd 16 0x13c013901370134013002240c012d02]⟩,⟨2,0x971a1eda8c59f19768,0x121101010001,[.raw 2 0x375ddfd 30 0x1c83901963601e130072b0628062632240a2001961d320c04a615012d02]⟩,⟨2,0xe9081bf9e475a5f904,0x1020010101110,[.raw 2 0x1ff7757 30 0x12d0201c83901963601e130072b0628062632240a2001961d320c04a615]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2853.length) := [(0xa0ccf92c78c36207eb8,1,14),(0x95b34d3957330a7468,1,17),(0x234d160c595a3621878,1,32),(0x51f77e1fafb99c3f60,1,38),(0x384566fc60a1986074,1,42),(0x1147b00a08991f1b638,13,51),(0x50467ccb310646e298,13,56),(0xa065a0f26b05e1e5b0,14,58),(0x3fcf8e6b73089f8e250,15,36),(0x32cb4116cc72ad25b24,15,60),(0x6ac1f04651f7e99bc8,16,24),(0x876b55e62c7eab5d388,16,36),(0x58e79c8b4122a97808,16,43),(0x5aeb43b8f8018e37ad0,16,51),(0x4ba194e16abf349d7e4,16,53),(0xb6adb78b287a073e2c8,16,60),(0x8e6248617e7f788b40,17,17),(0x59a2e82aeeaa3cc51f4,17,60),(0x7e29b185002f50970,18,18),(0x14ba2e0e54421f3bacc,18,44),(0x628a092f39004f20b4,18,55),(0x1ebd0d4d5a504b3d0,19,43),(0x2b43e27013971be491c,19,52),(0x161c6e7f7f13db11600,19,55),(0x273b11ffaecc9d45178,19,58),(0x7cb45c272947dd17cc0,20,36),(0x36a0be930b3b1deb7a8,20,45),(0x2a4f3dbaf7dda32e794,20,51),(0x78f07a81956151b1cf8,20,55),(0x8d1d3b6185ff51be14,23,45),(0x11296f94c119570c830,23,59),(0x140673c61fec0f86b40,24,24),(0x251db32928b790e3a0,24,29),(0x1f15174bdfe13c9b0c,24,51),(0xcbc5b6a0a94cb26630,24,60),(0x4efc04b41af2e433ae,25,43),(0x25463385e1502c2d668,25,59),(0x85364de7a1ac73da68,29,31),(0x16ba7a259705341f3d8,29,32),(0x90c176ca45afb34bf50,29,36),(0x42b37b977ab7f386e,29,43),(0x216b152b4bdec29fa10,29,48),(0x15215e6ced7ef589450,29,51),(0x6bd2f6b8239e448bdf0,29,52),(0x430de31bebedfb54f7c,29,55),(0x6c45d856e6a12f96a44,29,60),(0x3cebd61a659d38d682c,30,59),(0x9d88ba8a039882fe4,31,43),(0xc355f8352c1bd18b28,32,36),(0x1379c3f5e0bdb1e5dbc,32,59),(0x5e85fa82089514f4c0,33,33),(0x2116832d0080491799c,33,58),(0x327f82f631d9a63db8,36,45),(0x2aebdb488d6bea75404,36,57),(0x2988ad6929627139bf,39,43),(0x6a50cc4f8953fb1f86a,39,45),(0x6cffa8b66312e1fc5,40,43),(0x13d4ff48c65eaf3296,40,45),(0x347439959c226261a,41,43),(0x8459645f374a986610,42,45),(0x1a9842e7fdef5675c8,42,60),(0x823b39a91c6d5176,43,43),(0x4a5805abe249abbfb5,43,44),(0x18e5391e07bf097f8b2,43,51),(0xcb443d28aa905684d3,43,60),(0x325bf9dfda2b269322c,44,53),(0x43e9bf5854776d88c92,44,57),(0x176a65056071375f845e,45,46),(0x8d266225db5b6386f3a,45,51),(0x1019791986329906fcf8,48,51),(0xba8c30a3d1b32c32f6,49,52),(0x10714b27245f07b301cc,51,51),(0x1413221395cac306286,52,54),(0xf0e3e13fbdc308ae64e,52,57),(0x1138712953f72281b892,54,55),(0x20771c42e64a30e5c8e,55,57),(0x11e20d084cdbcdee940,58,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2853 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2853

namespace W113Vega13.C08.N2855
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2855
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2855.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1c295665411c012620,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13a02013b02]⟩,⟨2,0x1ab8792deb3e0d8ec0,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13a02012c02]⟩,⟨2,0xffd67dc2f229eb680,0x1012010001111,[.raw 2 0x1df7f55 8 0x131020304013702]⟩,⟨2,0x47bd6f2b61176f00,0x1110010000112,[.raw 2 0x15f7fd7 27 0x13a02643b283628352830142c032b1e270a240a2204125a035f17]⟩,⟨2,0x40b4223f6a2737680,0x2001101110000,[.raw 2 0x3f5d5ff 8 0x13c02013a020304]⟩,⟨2,0xf31345990d3890440,0x1102100111100,[.raw 2 0x17df55f 10 0x13a0139012c06013302]⟩,⟨2,0x2076a3a83a3fbdf400,0x12011000011,[.raw 2 0x3df5ff5 10 0x13302013a0139012c06]⟩,⟨2,0x198f282fe6f685060,0x1001201110000,[.raw 2 0x1f7d5ff 14 0x13c02013a0138012c022402030a]⟩,⟨2,0xc299a60bf97130560,0x1001201111000,[.raw 2 0x1f7d57f 12 0x13b02013a0138012c022408]⟩,⟨2,0x7173c546c23612f40,0x1001010111020,[.raw 2 0x1f7757f 6 0x13d02013602]⟩,⟨2,0x109fbad0cfcd45f780,0x1001210111000,[.raw 2 0x1f7757f 12 0x13d01390130022408013602]⟩,⟨2,0x45bebc3a0b888c6c0,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xe38c9434808298d00,0x121101010001,[.raw 2 0x375ddfd 32 0x193b193a01c83901963601e130072b0628062632240a2001961d04a617012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2855.length) := [(0x44cc74dfdc8d7bb9a0,1,29),(0x44c2875dc6a83680c0,3,32),(0x2c22f5b52b531f680,3,40),(0x37c45185a538d552e0,13,58),(0x29ca270837454cf5f0,13,61),(0xa0b22b081edb0c320,14,58),(0x1956ac32b4ee081578,14,61),(0x1ce3c1d97d8b2a7c0,16,16),(0x1be38e059cf54cac0,16,30),(0x1aedcc5c7602597c80,16,31),(0x29991db5784b2ca700,16,36),(0x853b6348552124ff8,16,43),(0x685110eb8280833660,16,48),(0x6945f2f5c53796d400,16,53),(0x4811124191a1bd3c80,18,35),(0x25be8238621ff8a28,18,43),(0x15591733380be75350,18,61),(0x4cb056bd9eace13a0,19,61),(0x7c2bb9849dff5f98c0,20,36),(0x3f5fced57c93a87e58,20,61),(0x289193ba831d0e99a0,21,45),(0x2b7bb2ea3aef32f7d0,22,48),(0xdc5dc70b17ce196c0,22,58),(0x51405121698c185700,22,61),(0x404ef6c24d8934e80,24,24),(0x1f23214895d8a13500,24,61),(0xd0d08e8d9cb4a2260,26,58),(0x44821b92530852470,26,61),(0x173b43ac6b188de62,28,43),(0x470d679bed8d155f40,29,30),(0x496d9ead58f416d140,29,35),(0x47d8cb18620b14aac,29,43),(0x18b6074db2f3936ba0,29,51),(0x4655c13d5b7b802c0,29,52),(0x71f210fb12b83b980,29,53),(0x26ac1515c49e2fb470,29,54),(0x1e22f7e1932acefa40,29,55),(0x761f4a4025c3506a0,29,58),(0x27806a40933c13ac,30,43),(0x3d7b3cb53c39d5280,30,45),(0x158f348a8d61f9842,31,43),(0x617785425763be6b20,31,45),(0x25858d08f1d1fb00,32,32),(0x40d75e074b4e8eb40,32,33),(0x68a59a9dc370c54ac0,32,56),(0x2348a3e9f065a17da0,33,58),(0x77cf9a13f5eced3550,34,48),(0xb10b168ddae727a60,34,53),(0x2bed6985392adcc240,34,55),(0xda9f4aef18d1b8a80,36,40),(0x15a1dfaea6d683500,38,45),(0xfe903ded21cce078d0,39,45),(0x555c3664e07b4c26,40,43),(0x3e51210e059037ec0,40,45),(0x4eda4fa55b766f910,42,61),(0x5e40fa387639c579,43,43),(0x401a183384cc16e8,43,44),(0x4c86e0e3ef5ace9c8,43,47),(0x177b59b9eba414135c,43,51),(0x1512f3e791e32daf5,43,53),(0x9a9df601ed9e2d57a,43,61),(0x535c682bec2fbffd10,44,44),(0x743580be347fbe8060,45,45),(0xf9b53ce66f6f8cb980,46,51),(0x12c7f1bbf05ef5aea98,48,51),(0x179a648df5abb06ce8,48,53),(0x8796fcfc317368f800,48,56),(0x23b4736348ff122f7c,49,61),(0xc53aa1adf5402f78f0,51,60),(0x11b38b01499041cdf20,52,57),(0x3425262e0724d7e500,52,59),(0x186534b53f1e5f65d0,52,60),(0xac6084c941c4184af0,53,60),(0x3ff82f2ed9f10b20a0,54,60),(0x251f3df8ba57049750,55,56),(0x3f5fdc26f322cf00f0,55,57),(0x51ea8a4cd146d92440,56,56),(0x39b54fe22b23924540,58,58),(0x158cb2a8712fffb610,58,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2855 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2855

namespace W113Vega13.C08.N2857
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2857
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2857.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x16d22c693d009bea9a,0x12011000011,[.raw 2 0x3df5ff5 10 0x13302013a0139012c06]⟩,⟨2,0x360a941a5b014c26c4,0x21011000011,[.raw 2 0x3f75ff5 27 0x13302193e053a1e39052d012b1620021d02120a10020f320c3c17]⟩,⟨2,0x5b0d7f24fda7515f2,0x1102100111100,[.raw 2 0x17df55f 10 0x13a0139012c06013302]⟩,⟨2,0xdf656a86f9156ea1a,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13a02013b02]⟩,⟨2,0x85931072489dbf172,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0xc7413eb2e0b51a69a,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13a02012c02]⟩,⟨2,0x1dce3c314c0a8ac3c0,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013702]⟩,⟨2,0x4641e0aa2b57b2d0,0x1012010001111,[.raw 2 0x1df7f55 8 0x131020304013702]⟩,⟨2,0x97f99e7e31b91e58e,0x2001101110000,[.raw 2 0x3f5d5ff 8 0x13c02013a020304]⟩,⟨2,0x9d4d54e57ea53cc0a,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13902012f02]⟩,⟨2,0x24897811d85cc9156e,0x1001010110012,[.raw 2 0x1f775f7 27 0x143e0537012b1e22021a10190618021402101e013c15013d020304]⟩,⟨2,0xba205a054ca5b00e6,0x1001201111000,[.raw 2 0x1f7d57f 12 0x13b02013a0138012c022408]⟩,⟨2,0x19cfa394c3d395fd5e,0x1001012010011,[.raw 2 0x1f77df5 10 0x13402013d012d012c06]⟩,⟨2,0xcbf7c8b804abcacca,0x110210000111,[.raw 2 0x35f7fd5 12 0x13a0138012c022408013b02]⟩,⟨2,0x14af588defc96e05ec,0x121101010001,[.raw 2 0x375ddfd 24 0x4b3d193932381930032b052803265a1d141102ac13012d02]⟩,⟨2,0x8d30b0dfb2252cd32,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2857.length) := [(0x10d68c66db38dba1ea4,1,14),(0x90c39f2d4b6c47ea4,1,17),(0x2d9844d939771dde38,1,18),(0x8413af05c991e9816,3,38),(0x8b68dcad233981e5e,3,41),(0x151c69526ce76750e58,16,36),(0x2cc32bdd41a664088,16,43),(0x358727a13567ed88bc,16,53),(0x63deb42a7e3b084f00,16,62),(0x24f7c5e59ae65c622,18,52),(0x5b2a1e0de212a5e222,20,45),(0x3ed804ea54e53e838,22,43),(0x6d2cdab534621efc38,22,45),(0x647c6494e735eb1db4,24,36),(0x57855bc5a54b7bf798,24,53),(0x2b0eef2c6107f1d340,24,62),(0x10de1fd053557b3fd9c,25,62),(0x187ae35ca63f4b7068,29,31),(0x38bfb975dfba6db296,29,45),(0x2b6cde3fe51692e9d6,29,48),(0xbd314f1483be9dd48,29,51),(0x564a09f15b74390222,30,45),(0xdaf62eb588c4487f8,30,57),(0x2f5d64d11dd99596f6,30,61),(0x38aee81fb74dd8272,31,43),(0x1e5cdb17d4db26983c,31,45),(0xae24c4617b4add1d0,31,56),(0x30ec47966b62004826,31,57),(0xc34eb7505cda202820,31,62),(0xc5a5965489a23732,33,43),(0x2b6cde3fe51692e9d6,33,54),(0x43170e71d73080c712,33,61),(0x42f9ef953bfc7f5c66,34,44),(0x9833d024bbc696175a,34,48),(0x32d0b45b8d5f5b8cc2,34,51),(0x93575566dd5211304c,34,55),(0x84191a5946a731ae44,36,39),(0x37785e862969a3d0dc,36,53),(0x1d7dc2963c72797906,39,39),(0x91166f4b529611c952,39,51),(0x71a1c139dcfb8d91,40,43),(0xe5f787f2210ed533,41,43),(0x12c21155eab081eb84,42,45),(0x691f2af03a2563ad,43,43),(0x16fd9a876914fdb971,43,45),(0x2b02d9091f539372e,43,46),(0x17689c218ac7a92f6,43,51),(0x182a555fa4edc64a1,43,54),(0x512af011a4cd320dd,43,58),(0x12020a0c804100555,43,61),(0x2068585fd7c3e33e43,44,44),(0x683afbeaa6943aa277,44,53),(0x73c0594648bbed9b4e,48,56),(0x6fbb703577582f0a08,48,57),(0xf123eba04cb25b6fcb,48,62),(0x345f22fc67bdbfcaa7,50,52),(0xef38d537d34bd0f364,51,51),(0x2f4fac966f96ead2b6,51,53),(0x9293ea8a71c97e0d98,51,61),(0xcdd34f823804ed70fb,52,53),(0xac73b866e419944629,52,54),(0x14a3bc5bc368c52cc65,52,57),(0x1e53812869b8203024d,52,59),(0x10232727e9fc2ad3ba2,52,61),(0x620f417e7439c91529,52,62),(0xde157bdae3d4e0e3c9,53,55),(0x1f0f56078d376422dd,53,60),(0x61c065e81d98b276d8,53,62),(0x1dbb6529549f0a03c4,55,59),(0xf23e0428c37539a3d2,55,60),(0x146b801cefd9f90902b,55,61),(0xf35fe0b14acb8411f,57,58),(0x47d2a38aced0576434,58,58),(0x6e301db9427913cb1d,58,62),(0x670f32d7435faa113,62,62)]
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
theorem conclusion : AffineWireTree.Solves t2857 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2857

namespace W113Vega13.C08.N2859
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2859
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2859.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x38209b77d89ce9a80,0x11021000011,[.raw 2 0x3d7dff5 31 0x13302233f143a1434142d282c012b0621021f081802110210080f1e033c1b]⟩,⟨2,0x64cb4c6879702200,0x11021001011,[.raw 2 0x3d7df75 31 0x1330203046e3f2d372d2d022b14210420021d021a021916180210160d6e19]⟩,⟨2,0x407015515988bc680,0x11012000011,[.raw 2 0x3d77ff5 12 0x13302013e013a012c020c08]⟩,⟨2,0x1389aa8742edb1400,0x1100120110100,[.raw 2 0x17df5df 31 0x6e3f2d372d2d022b14210420021d021a021916180210160d6e190133020304]⟩,⟨2,0x1576dd2f64a560e08,0x1100120111100,[.raw 2 0x17df55f 31 0x233f143a1434142d282c012b0621021f081802110210080f1e033c1b013302]⟩,⟨2,0x11f89b92721d04c78,0x1100210101100,[.raw 2 0x17f775f 32 0x13f02030404f13e04f12e1a2b0126142104921d0a190a170a15028e140aad15]⟩,⟨2,0xfe54a6d2fb16350,0x1100102111100,[.raw 2 0x17df55f 12 0x13e013a012c020c08013302]⟩,⟨2,0x5d28141a53308d90,0x1110010001211,[.raw 2 0x15f7f75 25 0x13a020304053f0f3e0a3c143805370220021d021904111913]⟩,⟨2,0x1c9d73ce862f3c260,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13b02013a02]⟩,⟨2,0x7226f1ed8679708,0x2110010001111,[.raw 2 0x35f7f55 8 0x13a020304013c02]⟩,⟨2,0x2e30724e8423b2fb8,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13a02012c02]⟩,⟨2,0x119e8dd6cd02252b8,0x1210010001111,[.raw 2 0x1df7f55 8 0x13a020304013702]⟩,⟨2,0xbdb89066217371a0,0x201101111000,[.raw 2 0x3f5d57f 6 0x12c02013a02]⟩,⟨2,0x63fd18526b4a25e0,0x1020010101110,[.raw 2 0x1ff7757 24 0x12d024b3d193932381930032b052803265a1d141102ac13]⟩,⟨2,0x1094654dfa4cc34a8,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013702]⟩,⟨2,0x179614c16e57c1e0,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x18b5390f082e49c18,0x121101010001,[.raw 2 0x375ddfd 24 0x4b3d193932381930032b052803265a1d141102ac13012d02]⟩,⟨2,0x229bb59b8a7e69498,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x228dd6dfc8421fe98,0x1001010110012,[.raw 2 0x1f775f7 10 0x134022204013d020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2859.length) := [(0xe4962b8be6047af90,1,13),(0x4adeb5a79ba9ae6c0,1,29),(0x2981461e01c25cfb20,1,46),(0x2833e67836a3a82c78,1,49),(0x368ab9d25c3e0ecb98,1,57),(0x194f0941eb8d0de18,3,38),(0x6aad012a965130b8,3,41),(0x4773667845deaa8d0,11,56),(0x5b8bca8ee09240c,13,43),(0x19f21fd0efa8241a,15,43),(0x5b591910c2e284ac0,16,16),(0x7ea53dfeb06a9260,16,29),(0x124b7de3635231a46,16,43),(0x55c5922a5fd7bdd30,16,45),(0xc8a6a17a67a3da52,20,43),(0x13fb54dff9b90b9310,20,45),(0x4264c6a849f515dd8,20,51),(0xcc52d8aae357ae398,20,63),(0x47dd295b621f659c,22,43),(0xb59a69caf9c61cd0,24,36),(0x4847cd8b2f020a568,24,63),(0x2cd2c66df40d7f870,29,29),(0x1893aa549833961b0,29,31),(0x442f21c3f3d9bab00,29,33),(0x334f45ba3cafe218,29,43),(0x758019aec96c59990,29,44),(0x189e9928c093794448,29,62),(0xf3e6c6668fbf791d8,29,63),(0x8481da95b312758a,34,43),(0x47a50f2abaf568d1a8,34,44),(0xabb1429a6e5cf8228,34,45),(0x2b0d128150a6585cb0,34,52),(0x2038fb476bc9490770,34,55),(0x4004ee1cd1370ea30,34,62),(0x6339c023b9fe68ef0,35,59),(0x202f899365cbf69760,35,60),(0x38cf3dad7fa0b06590,36,36),(0xfe3f86f2a66e5f718,36,44),(0x27d123da74c3328898,36,48),(0xaddeaa8ba382dd638,36,55),(0x275ea9e471c414e160,39,45),(0xa85fca6e0776fd5c,39,51),(0x7c25be76079e40f,40,43),(0x78e8364cd8f69f48,40,51),(0x7a311736b513413,41,43),(0x1693c80fd56c9442,43,43),(0x2202e22edbd506b85,43,45),(0x13ad3d880e958e9e8,43,48),(0xec334c78a843647f,43,58),(0x1eced3f869523fd020,44,56),(0x1f3a90aaac1365f280,45,51),(0x296f1b2de2b4c572a4,45,61),(0xa390961881870eda8,45,63),(0x215a3142e6727c4dc,46,52),(0x7d1529da8d43179b4,47,56),(0x9231477e67b4f52f8,48,54),(0x10b07ab897919049cc,48,56),(0xe0649f60957d9acb0,49,52),(0xe96b41b19210bfdfc,50,52),(0x227cad04a492cc5f9c,51,51),(0xcb9ff756b11b98a2c,51,59),(0x349ae46ce520db288,52,54),(0x11f7756e8ed231cd58,52,59),(0xe96b41b19210bfdfc,52,61),(0x5e1c41197b452aa04,55,56),(0xcf7bfdea784674520,55,61),(0x4316819fad8b0f45c,56,56),(0x1004c127d3c6c195d4,56,63),(0x16a165a6c985246824,57,62),(0x2b4f26e9ac525acb0,57,63),(0xa98aab69ab2cd45f0,58,58),(0xd7d74d163a528498c,59,62),(0x71f56969306377380,61,62)]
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
theorem conclusion : AffineWireTree.Solves t2859 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2859

namespace W113Vega13.C08.N2860
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2860
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2860.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x977ef23,0x1020110101100,[.raw 2 0x1fd775f 16 0x1390130012d022408013f013a013706]⟩,⟨2,0x6dc57c3,0x11012000011,[.raw 2 0x3d77ff5 12 0x13302013e013a012c020c08]⟩,⟨2,0x6340926,0x12011000011,[.raw 2 0x3df5ff5 10 0x13302013a0139012c06]⟩,⟨2,0xefc9e5,0x1102100110100,[.raw 2 0x17df5df 12 0x13a01390137060133020304]⟩,⟨2,0x16da741,0x1102100111100,[.raw 2 0x17df55f 10 0x13a0139012c06013302]⟩,⟨2,0x23bf3d7,0x2001101110000,[.raw 2 0x3f5d5ff 8 0x13c02013a020304]⟩,⟨2,0x99e0544,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13b02013a02]⟩,⟨2,0xa7f9ae,0x1110010000211,[.raw 2 0x15f7ff5 27 0x13a02053f1e3e0a3805350a33052c021d021c041802140a112d17]⟩,⟨2,0x4f32619,0x110012000111,[.raw 2 0x35f7fd5 10 0x13e013a012f06013b02]⟩,⟨2,0x194643b,0x1210010001111,[.raw 2 0x1df7f55 8 0x13a020304013702]⟩,⟨2,0xb3d1b4,0x110012001111,[.raw 2 0x35f7f55 12 0x13e013a012f020308013c02]⟩,⟨2,0x57ea15,0x121001010011,[.raw 2 0x377ddf5 16 0x13f013a01370601390130012d022408]⟩,⟨2,0x63f8a37,0x121101010001,[.raw 2 0x375ddfd 24 0x4b3d193932381930032b052803265a1d141102ac13012d02]⟩,⟨2,0x30194eb,0x1001012010011,[.raw 2 0x1f77df5 10 0x13402013d012d012c06]⟩,⟨2,0x3598a31,0x1001010110012,[.raw 2 0x1f775f7 10 0x134022204013d020304]⟩,⟨2,0x2052694,0x1001010111012,[.raw 2 0x1f77577 10 0x1340222020306013d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2860.length) := [(0x5b311,0,0),(0xb685a,0,1),(0xb68f2,0,2),(0xb667e,0,3),(0xb6352,0,4),(0xb6582,0,5),(0xb62e4,0,6),(0xb67b5,0,7),(0xb639b,0,8),(0xb65a5,0,9),(0xb67f2,0,10),(0xb6883,0,11),(0xb66d5,0,12),(0x5b482,1,1),(0xb6768,1,2),(0xb65da,1,3),(0xb648c,1,4),(0xb64fd,1,5),(0xb62ea,1,6),(0xb66c5,1,7),(0xb6360,1,8),(0xb65cf,1,9),(0xb67c4,1,10),(0xb69d7,1,11),(0xb64af,1,12),(0xc75bb7a,1,48),(0x23578ba4,1,57),(0x191ee6e0,1,58),(0x2fcff698,1,61),(0x5b27b,2,2),(0xb65d7,2,3),(0xb6336,2,4),(0xb6847,2,5),(0xb5e94,2,6),(0xb6ac5,2,7),(0xb6570,2,8),(0xb5fad,2,9),(0xb6a60,2,10),(0xb63cd,2,11),(0xb6555,2,12),(0x5b2ee,3,3),(0xb665b,3,4),(0xb65c6,3,5),(0xb65d3,3,6),(0xb65f1,3,7),(0xb6597,3,8),(0xb65c3,3,9),(0xb65f5,3,10),(0xb65e6,3,11),(0xb65a1,3,12),(0x3bed9e4a,3,16),(0x166d8ecd,3,32),(0x4b6649b,3,43),(0x2ee850e2,3,44),(0xa6944d1,3,55),(0x498c3a4,3,57),(0x5b336,4,4),(0xb6822,4,5),(0xb67da,4,6),(0xb6535,4,7),(0xb6991,4,8),(0xb67c5,4,9),(0xb63e8,4,10),(0xb6467,4,11),(0xb65ff,4,12),(0x5b25d,5,5),(0xb6796,5,6),(0xb63d0,5,7),(0xb6433,5,8),(0xb6789,5,9),(0xb6345,5,10),(0xb67d0,5,11),(0xb6882,5,12),(0x5b6bd,6,6),(0xb6387,6,7),(0xb6c45,6,8),(0xb6a33,6,9),(0xb62ea,6,10),(0xb616d,6,11),(0xb625d,6,12),(0x5b38d,7,7),(0xb60e5,7,8),(0xb6424,7,9),(0xb6759,7,10),(0xb674e,7,11),(0xb68ac,7,12),(0x5b4e9,8,8),(0xb67e2,8,9),(0xb62ba,8,10),(0xb65d3,8,11),(0xb64b5,8,12),(0x5b658,9,9),(0xb6269,9,10),(0xb665e,9,11),(0xb6344,9,12),(0x5b501,10,10),(0xb6741,10,11),(0xb6587,10,12),(0x5b549,11,11),(0xb6338,11,12),(0x5541be23,11,56),(0x5b4be,12,12),(0x127af4,15,43),(0xa4cf83f,16,35),(0x15e0c78,16,48),(0x625d164,16,53),(0xfcec94,18,43),(0x1fc9ec9c,18,45),(0x1199377b,18,55),(0x5222d9,20,43),(0xba0332,22,43),(0x2fa1d436,24,35),(0xc9611c,24,43),(0xb81192d,24,51),(0x11b4f3c8,24,53),(0x3db90f,24,58),(0x1923694,29,43),(0x1903631a,29,44),(0x89e2179,29,48),(0x755ac99,29,52),(0x416a628,29,53),(0x1018ed7b,29,55),(0x1ff4edc0,29,62),(0x8bad88,31,43),(0x6acd4b4a,34,36),(0xc7aa17,34,43),(0x2386218b,34,44),(0x9e34764f,34,45),(0x1aabbdb3,34,48),(0x4115dcfa,34,52),(0x484c3f3b,34,62),(0x7c24e094,36,45),(0x2c8284c,36,51),(0x389eaab9,36,60),(0x301eaa2f,36,63),(0x43755,43,43),(0x4ed23c3,43,48),(0x7393e7,43,57),(0x143b891,43,58),(0x3af24ac,44,57),(0x119ecc5d,44,58),(0x1ad25472,44,61),(0x240fd7f8,45,48),(0x46263a99,45,51),(0x2fa66ffd,45,56),(0x1dfadf51,45,61),(0x3b6bd6c6,47,56),(0x70abae,48,56),(0x1ebf37b7,51,51),(0x6131c95,52,56),(0x1133e876,52,57),(0x1243fb23,52,61),(0x296a83c7,52,63),(0x7226021,53,60),(0x52ca330b,55,56),(0x37dd6e18,55,61),(0x511d00f3,56,58),(0x94d4cf7,56,62),(0x3b0bcc1b,57,62),(0x203cea10,58,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(43793,![0,8,1,0,4,13,-23,-11,14,-2,0,40,-27]),(0x1b7c2d,![18,12,31,0,-17,-7,-40,24,-34,-30,26,4,15]),(0xf7e3c,![4,3,-40,0,-10,28,-18,19,22,-7,7,-18,-16]),(0x24516a,![0,4,16,0,-7,-28,11,-12,24,-33,35,-4,-40]),(0xbe73f,![17,29,-5,0,-7,-2,-16,0,-10,18,6,40,-21]),(0x1adf01,![3,-2,-21,0,-7,-17,39,4,-20,40,8,-25,-23])]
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
theorem conclusion : AffineWireTree.Solves t2860 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2860

namespace W113Vega13.C08.N2862
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2862
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2862.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x324a4,0x12011000011,[.raw 2 0x3df5ff5 8 0x133020139020b04]⟩,⟨2,0x33afe,0x2101111000,[.raw 2 0x3fdd57f 25 0x13a022d3b2d380530022b021d021a14111610140e500b5f15]⟩,⟨2,0x1bd68,0x1112010000111,[.raw 2 0x15f7fd5 25 0x2d3b2d380530022b021d021a14111610140e500b5f15013a02]⟩,⟨2,82065,0x1010210001111,[.raw 2 0x1df7f55 21 0x283b2839142d012b28241a1f0214320c4111013702]⟩,⟨2,0x5341c,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13902012f02]⟩,⟨2,21195,0x101201110000,[.raw 2 0x377d5ff 21 0x13702283b2839142d012b28241a1f0214320c4111]⟩,⟨2,23998,0x1001201111000,[.raw 2 0x1f7d57f 12 0x13a020c0401380224020b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2862.length) := [(6146,0,0),(11393,0,1),(12283,0,2),(12640,0,3),(12167,0,4),(12150,0,5),(11983,0,6),(12222,0,7),(12089,0,8),(12189,0,9),(11946,0,10),(12048,0,11),(11966,0,12),(6292,1,1),(12305,1,2),(0x21dc49,1,3),(11419,1,4),(12343,1,5),(12359,1,6),(12385,1,7),(12413,1,8),(12367,1,9),(12418,1,10),(12392,1,11),(0x23968d,1,12),(0x8e894,1,13),(0xaee53,1,32),(0x3e6c62,1,35),(0x3ba4d,1,48),(0x7fd09,1,52),(0x1cf7e1,1,58),(6003,2,2),(11464,2,3),(11872,2,4),(12310,2,5),(11734,2,6),(12455,2,7),(12180,2,8),(12175,2,9),(12483,2,10),(12164,2,11),(11407,2,12),(6247,3,3),(13215,3,4),(11628,3,5),(12796,3,6),(11638,3,7),(11694,3,8),(11688,3,9),(12479,3,10),(12003,3,11),(12375,3,12),(0x1a62f9,3,16),(0x8fb15,3,17),(0x294b7,3,24),(0x5f32a,3,43),(0x11a44a,3,45),(6292,4,4),(11869,4,5),(12686,4,6),(11897,4,7),(11815,4,8),(11941,4,9),(12325,4,10),(12030,4,11),(12251,4,12),(6173,5,5),(11851,5,6),(12303,5,7),(12259,5,8),(12239,5,9),(12119,5,10),(12186,5,11),(11905,5,12),(6216,6,6),(12009,6,7),(12252,6,8),(12216,6,9),(11987,6,10),(12222,6,11),(13091,6,12),(6095,7,7),(12206,7,8),(12161,7,9),(12132,7,10),(12160,7,11),(11920,7,12),(6037,8,8),(12081,8,9),(12540,8,10),(12201,8,11),(11712,8,12),(6027,9,9),(12489,9,10),(12159,9,11),(11695,9,12),(5629,10,10),(12275,10,11),(13412,10,12),(6111,11,11),(12144,11,12),(0x1a7789,11,32),(0x295a33,11,45),(0xc7157,11,52),(0x417a91,11,55),(0x137f7f,11,59),(5826,12,12),(0x625fd,13,45),(0x7a9ef,14,45),(0x58f95,14,55),(0xdd4af,15,36),(0x60724,15,45),(0x65dc3,16,35),(0xc83eb,16,36),(13141,16,43),(0xe142e,16,44),(0x41dd0,16,52),(0xe1849,16,53),(0x5e7d2,16,58),(33944,17,45),(71104,17,52),(0x567d9,17,58),(0x3a144,18,45),(12740,20,43),(0x9516e,20,45),(35226,24,36),(16089,24,43),(0x2f0de,24,44),(0x39fd2,24,45),(0x7b22e,24,58),(16176,25,43),(0x7f2b8,27,45),(0x6c8b7,29,36),(0xb4dfd,30,59),(0x3a97e,31,45),(0x2b7d4,31,55),(93594,32,36),(0x4633c,32,53),(0x122039,33,36),(33766,34,43),(0x4b262,35,59),(0x2621ab,36,39),(0x89369,36,56),(0x1ed679,36,57),(0x2fa94a,36,58),(1274,40,43),(4159,41,43),(1864,43,44),(96042,43,47),(30036,43,53),(33757,43,58),(53608,43,59),(0x3cf24,44,52),(0xdea00,44,59),(0x28d418,45,59),(0x2b8c1a,47,55),(0x2166c6,47,59),(0xaf548,48,59),(0x597fd,51,54),(0x86cc5,52,54),(0x1a172,52,55),(0x197b5a,52,59),(0x45b93,53,54),(0x3b994,53,55),(0xfad9a,53,57),(0x8a464,53,59),(0xa9b88,55,56),(0x10a927,55,59),(0x2ed45d,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(453,![5,7,23,-20,-12,2,40,-23,-23,-23,27,-3,-31]),(179,![10,-3,24,-40,-23,17,-35,14,9,9,-15,-1,-28]),(31675,![0,0,2,0,1,0,-1,0,1,1,-4,0,3]),(3241,![2,0,22,3,6,2,-12,-3,11,11,-40,1,35])]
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
theorem conclusion : AffineWireTree.Solves t2862 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2862

namespace W113Vega13.C08.N2865
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2865
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2865.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x15b9f40eb60a3b1d4b6,0x1102111000,[.raw 2 0x3f5f57f 8 0x13a02013c020c04]⟩,⟨2,0x73b8ef74b84d4e0b10,0x12011000011,[.raw 2 0x3df5ff5 8 0x133020139020b04]⟩,⟨2,0x24cf2a301a1e93a4032,0x11012000011,[.raw 2 0x3d77ff5 8 0x13302013b020c04]⟩,⟨2,0x28fee51b55b0f7fb4c,0x1110012000111,[.raw 2 0x15f7fd5 8 0x13c020c04013a02]⟩,⟨2,0x4d3c7cab42a990e19a,0x1102100111100,[.raw 2 0x17df55f 8 0x139020b04013302]⟩,⟨2,0x92fcde6c7c54cb3db4,0x1112010000111,[.raw 2 0x15f7fd5 8 0x131020b04013a02]⟩,⟨2,0x6f63a57aeed03802e,0x1012010001111,[.raw 2 0x1df7f55 8 0x131020304013702]⟩,⟨2,0x9f725cec1eb6ddb87a,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13902012f02]⟩,⟨2,0x704fcdda6b2a7293ba,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13902013c02]⟩,⟨2,0x2ec78b01735db15492,0x101101210000,[.raw 2 0x375ddff 23 0x1370202932d082b032a281f28160a1528120a1002ac11]⟩,⟨2,0x59a2c52844ff4dd482,0x110210000111,[.raw 2 0x35f7fd5 12 0x1380224020b06013a020c04]⟩,⟨2,0x1305d690db6f06632f6,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013702]⟩,⟨2,0x12dda67ac1b1c03fbc,0x1201111000,[.raw 2 0x3f7d57f 10 0x13a0201310224020b06]⟩,⟨2,0x20d0ec8340505384fe,0x10210001111,[.raw 2 0x3df7f55 12 0x13802240203060137020c04]⟩,⟨2,0xe44715aba476a5c99c,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x3cb24d943fb39dcd1c,0x121101010001,[.raw 2 0x375ddfd 30 0x1c83901963601e130072b0628062632240a2001961d320c04a615012d02]⟩,⟨2,0x40a7de254d25863c52,0x1020010101110,[.raw 2 0x1ff7757 30 0x12d0201c83901963601e130072b0628062632240a2001961d320c04a615]⟩,⟨2,0x629356ee423a4e6b48,0x1001210111000,[.raw 2 0x1f7757f 12 0x13d01390130022408013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2865.length) := [(0x3c0353b7dff87df4b3c,3,32),(0xa87e4b57d8173b29988,3,55),(0x286c8f289006e2921646,12,54),(0xc1fca8d0d6b9ff5a0,13,43),(0x4c13a897ef96539fa0,16,16),(0x14961d0315d0d6f2f6c,16,30),(0x134f1f2ad0aa6438668,16,31),(0x810f6c00ad3bf260a8,16,43),(0xe98425c13f12da66ea,16,45),(0x77a3832fba44a561266,16,48),(0x380695d6d332f8aa5ba,16,51),(0x2a255657d55fcc9c528,16,56),(0x251ed38d8a0a00df96,16,60),(0x1f4027c5c19a99130b4,18,35),(0x269012087c713601d34,19,61),(0x5bff0fe0bd9f7722ba8,20,36),(0x3dcbfd0275416f896,20,43),(0x723fa85aa731fa3ed7c,20,45),(0x2e3e3601735d5e21c82,20,61),(0x3a7a2b216f1fd004e6,22,43),(0xd384add4392fe8d382,22,45),(0xacb4ed6e692e7c4430,24,51),(0x95b041c58e441b001a,24,53),(0xef2f454fd8ac99d976,24,61),(0x5ab2357e4f82aad24,25,61),(0x111388b94f55ff68dc,26,61),(0x290acd5aef4c417c71c,28,36),(0x7d32e01d3204018723c,29,36),(0x1b06bc649984f94c72,29,43),(0x60cb8bc7a3e987d3c4,29,45),(0x1642a7ae111ce9ca966,29,54),(0x4d38ac826a2c470edf2,29,59),(0x6d759ba4c184f9bddd6,29,60),(0x22868da2fd1c00c2c0c,29,61),(0x3c0de3b1e1684e1c88c,31,36),(0x28867955474dfc3e3a,31,43),(0x16b9d608bca104dd43a,31,45),(0x1d55fda1cc2acc6c72,33,43),(0x36f946fe96eeb875112,33,45),(0xda488bd8e5d01c40966,36,39),(0xa383337e534ca9790,36,40),(0x2ce94e544ff56b52e5e,36,48),(0x4803644021163479b0c,36,51),(0x17187a322542f5e4a5,39,43),(0x7beb28c60272abe68bd,39,45),(0x25f095f1c727c4fd9c,39,48),(0x88740244b0091059b,40,43),(0x615da2f86220d6ccc0,40,61),(0x1dfe9727430f4adba2,41,61),(0x33c481276b009453f,43,43),(0x10656d986782c38a92f,43,51),(0x1538b7f2984afba64b,43,61),(0x1b68a74a471fb8ea788,45,51),(0x87aa6623217050c30d,45,58),(0x155c78b6f8f544c9585,48,48),(0x120f11be1441b4a2e554,48,51),(0xc8c44db3062a69c382,48,53),(0xd69f047088eb2fc5b0,48,56),(0x4d9fa3b5d42e5e7778e,48,58),(0x726b3f9e795039bc2cd,49,52),(0xbce9da5182d267d3b0,49,53),(0xe098b3b215b74510bc5,49,60),(0xaa42d3e5ca419f9dd62,49,61),(0x2dcbcf57c910461d48,50,53),(0xab59727756741f7b8b7,51,51),(0x14fb22c42615a9896b2,52,61),(0x56d2c64af023c3ef1bb,53,55),(0x5a730d96dcc0acda19,53,56),(0x4303657d198536d0469,54,55),(0x5a7299f9e0f25ac57d6,55,56),(0x39f5f90de443254732d,56,56),(0x11d17d50f45348e0673,57,60),(0x722c2570ed2b4d7c741,58,58),(0x13844316c6d2c5ef8c1,61,61)]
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
theorem conclusion : AffineWireTree.Solves t2865 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2865

namespace W113Vega13.C08.N2868
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2868
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2868.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x2b5ec,0x1020110101100,[.raw 2 0x1fd775f 14 0x1390130012d022408013f020b04]⟩,⟨2,18615,0x11021000011,[.raw 2 0x3d7dff5 10 0x13302013e0224020b06]⟩,⟨2,56529,0x12011000011,[.raw 2 0x3df5ff5 8 0x133020139020b04]⟩,⟨2,0x1cf2c,0x11012000011,[.raw 2 0x3d77ff5 8 0x13302013b020c04]⟩,⟨2,0x2ac2f,0x1102111000,[.raw 2 0x3f5f57f 8 0x13a02013c020c04]⟩,⟨2,32431,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13a020c04013c02]⟩,⟨2,7374,0x2101111000,[.raw 2 0x3fdd57f 8 0x13a020131020b04]⟩,⟨2,76853,0x101101210000,[.raw 2 0x375ddff 23 0x1370202932d082b032a281f28160a1528120a1002ac11]⟩,⟨2,12937,0x1110010200111,[.raw 2 0x15f7fd5 31 0x492b242a02290dd62314200a1e141a0a160a1205da1002fc0e0ea117013a02]⟩,⟨2,39256,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13902013c02]⟩,⟨2,72591,0x110012000111,[.raw 2 0x35f7fd5 8 0x13c02013a020c04]⟩,⟨2,3833,0x1100120111100,[.raw 2 0x17df55f 10 0x13e0224020b06013302]⟩,⟨2,94667,0x110101020011,[.raw 2 0x35ddff5 10 0x13f0224020b06013e02]⟩,⟨2,13879,0x121001010011,[.raw 2 0x377ddf5 14 0x13f020b0401390130012d022408]⟩,⟨2,15551,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013702]⟩,⟨2,21985,0x1001010210011,[.raw 2 0x1f77df5 12 0x134022204013d012d012c06]⟩,⟨2,36072,0x1001012010011,[.raw 2 0x1f77df5 10 0x13402013d012d012c06]⟩,⟨2,26060,0x1001010110012,[.raw 2 0x1f775f7 10 0x134022204013d020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2868.length) := [(3044,0,0),(5622,0,1),(5852,0,2),(6423,0,3),(6235,0,4),(6331,0,5),(6166,0,6),(6160,0,7),(6418,0,8),(6178,0,9),(5940,0,10),(6214,0,11),(6333,0,12),(3021,1,1),(6301,1,2),(6085,1,3),(5709,1,4),(6134,1,5),(6160,1,6),(6143,1,7),(6184,1,8),(6052,1,9),(6154,1,10),(6006,1,11),(6146,1,12),(0x6abd3,1,29),(0x19c161,1,48),(0xb77ad,1,56),(21979,1,61),(0x4971f,1,63),(3268,2,2),(6173,2,3),(5787,2,4),(6063,2,5),(6082,2,6),(6084,2,7),(6124,2,8),(6196,2,9),(5786,2,10),(6296,2,11),(6337,2,12),(2831,3,3),(6267,3,4),(5836,3,5),(6006,3,6),(6094,3,7),(5697,3,8),(6132,3,9),(5878,3,10),(5841,3,11),(0x7426a,3,12),(26151,3,16),(0x190b1,3,17),(74958,3,24),(0x1f2c88,3,36),(42698,3,43),(0x19c93c,3,45),(0x19a6b,3,52),(0x1c4b65,3,55),(84550,3,57),(3008,4,4),(6124,4,5),(6221,4,6),(6313,4,7),(6233,4,8),(6175,4,9),(6255,4,10),(6235,4,11),(6120,4,12),(2926,5,5),(5997,5,6),(6111,5,7),(5829,5,8),(5963,5,9),(6217,5,10),(5931,5,11),(5852,5,12),(3030,6,6),(5962,6,7),(5978,6,8),(6060,6,9),(6028,6,10),(5970,6,11),(5935,6,12),(2932,7,7),(6044,7,8),(5994,7,9),(5872,7,10),(6020,7,11),(6049,7,12),(2867,8,8),(6100,8,9),(5998,8,10),(5988,8,11),(6067,8,12),(2927,9,9),(6072,9,10),(5928,9,11),(5869,9,12),(3084,10,10),(5904,10,11),(5975,10,12),(3021,11,11),(6127,11,12),(2994,11,56),(0x36abd,11,57),(2938,12,12),(0x4ab32,12,59),(452,13,43),(0x11153e,16,36),(20437,16,43),(0xaa22c,16,45),(0x44deb,16,48),(0x44c23,16,53),(9861,16,60),(0x1e00b,16,61),(14017,18,43),(0x9a0d4,18,45),(93873,18,58),(602,23,43),(0xc290a,24,35),(1760,24,43),(16460,24,48),(0x3ea05,24,53),(1422,26,43),(1639,29,43),(0x2c932,29,59),(0x67bbf,29,60),(11323,31,43),(0xeec06,34,45),(0xd03f9,34,52),(0xcad6e,34,55),(0x227dae,34,58),(0xfe174,35,56),(0x47cea,35,57),(0x29b3cb,36,45),(0x2d679,36,56),(0x83c33,36,57),(0x12b7c7,36,61),(0x2296ec,36,63),(2271,40,43),(528,43,43),(35130,43,49),(47809,43,56),(0x3d595,45,48),(0xc9be6,45,49),(0xdab48,45,56),(36457,45,57),(0x5b080,48,58),(38773,51,55),(71870,52,56),(0x2ecd0,55,56),(0xdbb1a,55,61),(0xbc055,56,60),(0x47f52,57,59),(0x1900c,58,61),(0x1a587,58,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(63394,![2,-2,-4,-1,-2,4,-3,3,1,1,-2,0,1]),(35,![9,1,31,3,2,-6,0,2,-3,11,-40,8,30]),(2171,![4,-1,-6,18,-8,-9,-1,0,13,-21,31,5,-40]),(653,![12,40,-12,13,3,0,-3,-11,-7,21,-7,27,-7]),(1926,![3,-6,23,-13,1,-7,-17,-2,12,-17,-4,40,8]),(2723,![23,9,7,-40,-28,-40,6,35,-38,18,26,1,-4])]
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
theorem conclusion : AffineWireTree.Solves t2868 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2868

namespace W113Vega13.C08.N2869
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2869
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2869.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x80e5550514dd94e1220,0x11021000011,[.raw 2 0x3d7dff5 21 0x13302143f0f3b012b021e081802110810080d2811]⟩,⟨2,0x66f30b7a24cef7db11c,0x11012000011,[.raw 2 0x3d77ff5 8 0x13302013b020c04]⟩,⟨2,0x5139deb8930c568b4d0,0x1100120111100,[.raw 2 0x17df55f 21 0x143f0f3b012b021e081802110810080d2811013302]⟩,⟨2,0x1bac56c8f0eeb034270,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13a020c04013c02]⟩,⟨2,0x3a726136309a4196eec,0x1102111000,[.raw 2 0x3f5f57f 8 0x13a02013c020c04]⟩,⟨2,0x189e5f70d4937b6e810,0x1110012000111,[.raw 2 0x15f7fd5 8 0x13c020c04013a02]⟩,⟨2,0x155805173f746bbdd14,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13902012f02]⟩,⟨2,0x102c2220888ea55fc68,0x1110010200111,[.raw 2 0x15f7fd5 31 0x492b242a02290dd62314200a1e141a0a160a1205da1002fc0e0ea117013a02]⟩,⟨2,0x62daf61564d8dfdb84c,0x1110210000111,[.raw 2 0x15f7fd5 30 0x3c3f413d3c343c31052e032b021f1a1d041802133810040e018719013a02]⟩,⟨2,0x2d89a7fd7716d37e348,0x1100210101100,[.raw 2 0x17f775f 25 0x13f020f3d143a05361434052e0f2d012b0220101d0a142d15]⟩,⟨2,0x2521c4779aedab253a8,0x1020010101110,[.raw 2 0x1ff7757 24 0x12d024b3d193932381930032b052803265a1d141102ac13]⟩,⟨2,0x5199d1126019d013448,0x101101210000,[.raw 2 0x375ddff 23 0x1370202932d082b032a281f28160a1528120a1002ac11]⟩,⟨2,0x3869a126a0b797f934,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013702]⟩,⟨2,0x10d0773eaf152663cf0,0x1101211000,[.raw 2 0x3f5dd7f 31 0x13a02492b242a02290dd62314200a1e141a0a160a1205da1002fc0e0ea117]⟩,⟨2,0x3e5c05ed3f098c43b04,0x1001021010011,[.raw 2 0x1f7ddf5 27 0x13402373f283a32383730052c022b0a271620021c021828107317]⟩,⟨2,0x230d52135ced1e443d8,0x1110010200101,[.raw 2 0x15f7fdd 34 0x4b3f4b3d32374b307d2d062b012a32230196220a0f1e0e01960c01af19013a020104]⟩,⟨2,0x540cba3f27ee07f685c,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x276a0edefebfd381004,0x121101010001,[.raw 2 0x375ddfd 24 0x4b3d193932381930032b052803265a1d141102ac13012d02]⟩,⟨2,0x3039e049415de9fca64,0x1001010111200,[.raw 2 0x1f7757f 6 0x13e02013602]⟩,⟨2,0x4ba8981dd2fe4eeeb0,0x1001010111012,[.raw 2 0x1f77577 10 0x1340222020306013d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2869.length) := [(0x1c87f3aca416232ad3d0,1,13),(0xee21c91081e6dbe6a68,1,14),(0x1788eca345b43e4b55d8,1,17),(0x7eff3b628f584649210,1,18),(0x10d07b3adae854faae20,1,29),(0x1f672ac5a8b66d057704,1,49),(0xd619c140b2cab273178,3,17),(0x31651bde8c3c5966500,3,24),(0xae0da5bd4f6b681968,3,32),(0x322faf334e07e6b3800,3,43),(0x1007f05bf1bcf9940d70,3,55),(0xb3378b7d13c2cea21f0,3,59),(0x8aa79e302f7bd329570,3,63),(0xee6463bd66407e00264,11,56),(0x7c35fa1a828866a7497c,12,52),(0x3f69d05d36a2acba505c,12,53),(0x3373d914aa63469b501c,12,59),(0x112ecfe0d2753a2b166,13,43),(0x3bf9c460f5139657c0c,13,63),(0x19ce62e619452c62b4,15,43),(0xb572bc82232874dff08,16,16),(0x8dba74bf322ac0d6ff8,16,29),(0x3615be487f2b7e870fc,16,43),(0x145b11f08520c2dc2d94,16,51),(0x265da065f59c0c34a7ec,16,63),(0x17b0327c06f010b0c2a,20,43),(0x57b303255f829e930d9c,20,45),(0xd51e3a98be9d3369bbc,20,63),(0xf8a343bc6081df78e2,22,43),(0x34199cf9f1d1e6689b4,22,63),(0x304a9cc6d832ea7e8f0,23,45),(0x600a767f8a81fb0c40,26,43),(0x354c89191bba068070,28,43),(0x14f8abd434536a73ee0,29,33),(0x63903190a729f500ec0,29,36),(0x1aed1058186c90748238,29,59),(0x1c3360c432e3e1dffc20,29,60),(0x20d36a6c97ccd58f638,31,36),(0x414595aa7f8329c75b8,31,45),(0x1083462f18f7f8ec178,32,36),(0x5ee48c9b6310d4b6158,33,36),(0x1d21b919508d6b167fc4,34,58),(0x10c3a1a05c798609b22c,35,46),(0xa039c313e5e978af048,35,50),(0x9c53d9adeac06819ad8,35,57),(0x6271164fd65277ba0bd8,36,36),(0x7cacd266484ea09869,39,43),(0x22d2cea89eeefaae50,40,43),(0x4131340ff564b26604,40,63),(0x24a0905ccb88d8b929,43,43),(0x1375f9cbc526ac512ed,43,45),(0x21a091151c56852be43,43,47),(0x10f4e37c6193a3b66e28,45,51),(0x1a69645003672aa371d2,45,58),(0x192a3d5847305b7e9cde,45,61),(0x36f5d43487bccd3f484,46,51),(0x1f01944151040152e152,47,63),(0x2a6ff24fae3282ebccda,49,52),(0x2148d032b94e24d473c4,49,60),(0x13e3d68954b1b0900bb0,50,52),(0x3022a1559af31048e94,50,53),(0x7c4a4e83cabd45b39bc2,51,51),(0x231b6e55ef1ccac8d4b6,52,57),(0x3f6bb2ddd9d1f5a4af1a,55,56),(0x1de395160d3eaecffa70,55,57),(0x33dd00668b3a711dfdcc,55,58),(0x9771e6f39903bf570c2,56,56),(0xf207b81ac15c3eefadc,56,62),(0x41752aaf248d6db55e1e,56,63),(0x24f7fffc2e9d0a56b910,58,58),(0x2fef588ffb0a5f9c36c,60,61),(0x47c678072385e10b5c8,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2869 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2869

namespace W113Vega13.C08.N2870
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2870
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2870.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0xb064e01010b166177e2d0,0x12011000011,[.raw 2 0x3df5ff5 8 0x133020139020b04]⟩,⟨2,0x9b5fd412d5c608fabf474,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013902]⟩,⟨2,0x5b90509310a534614f3ec,0x11012000011,[.raw 2 0x3d77ff5 8 0x13302013b020c04]⟩,⟨2,0x17c0f5b02afd5feee57be0,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13902012f02]⟩,⟨2,0x454d12c48e88d9c715a0,0x1102100111100,[.raw 2 0x17df55f 8 0x139020b04013302]⟩,⟨2,0xa24b9224302f60b6dd084,0x10211000011,[.raw 2 0x3df5ff5 10 0x1330224040139020b04]⟩,⟨2,0x15c89536b52225f4b0838,0x1011010000211,[.raw 2 0x1d77ff5 6 0x13102013b02]⟩,⟨2,0x4ba92adc98cbefc4e4394,0x1102111000,[.raw 2 0x3f5f57f 8 0x13a02013c020c04]⟩,⟨2,0x636a581018293838e9998,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x264d4991dee83bd6ba5f4,0x1010012001111,[.raw 2 0x1df7f55 12 0x13d0134012d020308013702]⟩,⟨2,0x9dd725eb643bc0f56554,0x1112010000111,[.raw 2 0x15f7fd5 8 0x131020b04013a02]⟩,⟨2,0x10faa19e4a9de50bb6573c,0x110011000211,[.raw 2 0x35f5ff5 6 0x13c02013902]⟩,⟨2,0x100e6b27b3ac810b7f545c,0x101101210000,[.raw 2 0x375ddff 23 0x1370202932d082b032a281f28160a1528120a1002ac11]⟩,⟨2,0xd379cd8fb3bedacac6288,0x1001012010011,[.raw 2 0x1f77df5 10 0x13402013d012d012c06]⟩,⟨2,0x9f33682d4c86bfc5e0d9c,0x100101111200,[.raw 2 0x37dd57f 6 0x13b02013102]⟩,⟨2,0x84f5f494e2630aee9bad0,0x110012000111,[.raw 2 0x35f7fd5 8 0x13c02013a020c04]⟩,⟨2,0x7ddf60f82e612c9a0c870,0x110101010002,[.raw 2 0x35dddff 13 0x193e012b012619070132020304]⟩,⟨2,0x918ddd14ae45a8921d84,0x1011210001,[.raw 2 0x3f75dfd 38 0x193d053b323a0537193564300a2d042b28230820121e30191c1801aa1b013e0139012d020b08]⟩,⟨2,0xb4d527d25dabdd4fd8134,0x1020100111100,[.raw 2 0x1fdf55f 15 0x193e1939192d012b0126190b012f02]⟩,⟨2,0x6fb4146fa1fec264cd11c,0x1120100111100,[.raw 2 0x17df55f 17 0x193e1939192d012b0126320b190d013302]⟩,⟨2,0x28c9edc712b260a9a75424,0x120101000011,[.raw 2 0x37ddff5 28 0x13e0201af39019638193002c52d01962c0c2b112632163c0d03c213]⟩,⟨2,0x4fa11f90a03500772dd0,0x110101011002,[.raw 2 0x35ddd7f 13 0x193e012b012632031909013202]⟩,⟨2,0x1b7a07d0a27152e127dac,0x1001010210011,[.raw 2 0x1f77df5 12 0x134022204013d012d012c06]⟩,⟨2,0x10bd4074e14699f8293c8,0x110101001012,[.raw 2 0x35ddf77 13 0x13e0203041932012b01261907]⟩,⟨2,0x7ed266d61a427a87a5c70,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x1f2e587e1697b311a2d8c,0x1001012111100,[.raw 2 0x1f7755f 36 0x2933b02933402ac3302933004bf2d0c2b02260a1f0a1a0a196e1801f01104d819013e02]⟩,⟨2,0x646980a3fe6b48a3d028,0x1001010110102,[.raw 2 0x1f775df 13 0x1932012b01261907013e020304]⟩,⟨2,0x26f0b36e011305d56cc14,0x1001010101112,[.raw 2 0x1f77757 13 0x132020304193e012b01261907]⟩,⟨2,0x71835303870da9bcfd98,0x1021010110100,[.raw 2 0x1f775df 17 0x19371931192d012b0126190b013e020304]⟩,⟨2,0x1690e92923431279da63c,0x120101001011,[.raw 2 0x37ddf75 17 0x13e02030419371931192d012b0126190b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2870.length) := [(0x59a70dc8fa52b96baf778,3,38),(0x12f3a7237a50f21fd9a2f8,13,13),(0x1333bac2ed3d1fa8c3d618,13,18),(0xbe3bffad0349345b5589c,13,48),(0x5908440e280f4b2044894,14,14),(0x19ae81e35e6d3c5f73e80,14,43),(0x1fc553f04aeeb4c6e398,15,16),(0x19140ee9065ac06b7d7560,15,24),(0x1a9d6d10958d573b04548,16,31),(0xf8503d27d5e7a40536e38,16,33),(0x117ba3a5b4ef549c963a0,16,38),(0x1564f443854ffa58eaff4,16,43),(0x46a221322f6bf3366ca18c,17,17),(0x1439d69c60a9ddbaba1e0,17,43),(0xd18358804c484d21d328,18,43),(0x18d9e38c1953ddf6652c70,18,52),(0x14e99a34bdcd5415c4a60,19,43),(0xcf559f698dce3ca9fd78,20,43),(0xddff1d70e1d3e7b53d7ac,20,48),(0x1ac6eecb4b4791d431df8c,20,51),(0x104c774429e7e552015688,22,52),(0x16aa4179976e4b5bc80b4,23,43),(0x145f36b40ebf06d10060dc,23,55),(0xa635fe94590cb59337f3c,23,62),(0x1b649ba814a35c465e39b8,24,24),(0x48523135aad78d8272298,24,38),(0x27befe9f02da698bb5678c,24,39),(0x14c12175da5535ef434c4,24,43),(0x1276e2e336399d16d34cb8,25,29),(0x2087a52252c6b5934a408,25,56),(0x85354218e33c4dc4073b8,26,35),(0xcf90fba00ebb566c9ecbe8,26,45),(0x5c95c08f02461657791448,27,48),(0x77cfbf1bad65af781ffb0,29,30),(0xf44f0f80414ba3bae4c0,29,43),(0x385ced65c229af38bcab4,29,48),(0x46a6fd404e937394bd0730,29,59),(0x3cf776789a3819d6996b10,30,57),(0x4841cb58c519bec502f0ec,30,62),(0x15ba99d892deb1712b0f8,31,43),(0x58f9a8b8c314133c7e128,32,32),(0x17a271b534ed06c6ec15ec,32,58),(0x37eb815c0144a0ab47030,33,43),(0x938348222aa13bb176b508,33,45),(0x31fe9b848a4856b5c54c3c,33,62),(0xbc6299448045ee91e72dc,38,45),(0x87d06c71e6a884f1cb2,38,56),(0x1b0d4da46998295465deea,38,62),(0xc4ef13ec992159e8b74e,40,43),(0xa4d0f98cd0dcbb6e0e456,40,44),(0x11c7a69a07b18685869596,40,45),(0x8816645df8c5b5e8b974,40,52),(0x2fa7b8f1b6eb056ef0efa,40,56),(0xa31d46ade982ad78c76e,41,48),(0x4bee0f9dd96bb9da7362,41,58),(0x3fbfd202662d11dbb32c,42,43),(0x1314f4c5a49dede8223670,42,45),(0x24b1b49d2144da7e31aa6,42,55),(0x1ceec53cdfd8b283afc2a,42,56),(0x2eff36aa18255351de8d2,42,62),(0xa3e1e955ebb1a741722d1,51,51),(0x72e022e1d4d91eb644095,58,58)]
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
theorem conclusion : AffineWireTree.Solves t2870 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2870

namespace W113Vega13.C08.N2871
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2871
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2871.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xad43236b85ba6043ce87a,0x1001200111000,[.raw 2 0x1f7f57f 27 0x13c0219361934062b012a01fa240a1f3c1e3c1b0a0f320e02c515]⟩,⟨2,0x208693e96d337679c73f8,0x12011000011,[.raw 2 0x3df5ff5 23 0x133022d3c2d380530022b021d021a28111610500b5f13]⟩,⟨2,0x8daa2132bfa9dd159db6,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013902]⟩,⟨2,0x87d5575c33709e34eb6e,0x1102100111100,[.raw 2 0x17df55f 23 0x2d3c2d380530022b021d021a28111610500b5f13013302]⟩,⟨2,0x3fe6b162c7bd1cf237f18,0x1001010111002,[.raw 2 0x1f7757f 31 0x1e3c053b0f340f3228300f2d022b14230419081804120a1046033c1b013602]⟩,⟨2,0x17cd9e515a405c7c57eca,0x1001100211000,[.raw 2 0x1f5fd7f 29 0x13c02492b262a0dd623142005e41e141a0a160a1202e80e140d0ea115]⟩,⟨2,0x5f0aed5e6991d3b5ccdfa,0x21011000011,[.raw 2 0x3f75ff5 23 0x13302503c032b02212020021602131e10040f200e5513]⟩,⟨2,0x28607c6f20be7727630aa,0x1012010001111,[.raw 2 0x1df7f55 8 0x131020304013702]⟩,⟨2,0x3818930b2ee48feeb039e,0x100101111200,[.raw 2 0x37dd57f 6 0x13b02013102]⟩,⟨2,0x1007aa4b26720b6379e0a,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,0x4bc09116e7fb0c0e8d390,0x1001012010011,[.raw 2 0x1f77df5 14 0x13402013c013b01360130012d0a]⟩,⟨2,0x6cb92e8cccdcb3300bc2,0x1011010000211,[.raw 2 0x1d77ff5 6 0x13102013b02]⟩,⟨2,0x2a1592e8595221dc9ae2,0x1001021010011,[.raw 2 0x1f7ddf5 29 0x134022d3c3c3b283805354630142d012b28240420021f02181e104b19]⟩,⟨2,0x425b3e5361f690994fa04,0x1101011020011,[.raw 2 0x1775ff5 21 0x134020b04283c2838142d012b28241a200214410f]⟩,⟨2,0x13d28e1d8c8038246c9bc,0x110011200111,[.raw 2 0x35f5fd5 29 0x492b262a0dd623142005e41e141a0a160a1202e80e140d0ea115013c02]⟩,⟨2,0x108b3b6cc52fe1ef9e552,0x1201111000,[.raw 2 0x3f7d57f 21 0x13a02143c0f38012b4624021b0a10100e1e0b2811]⟩,⟨2,0xcb324e386047a60c288,0x110011200101,[.raw 2 0x35f5fdd 17 0x193b1930192d012b012a190b013c020104]⟩,⟨2,0x1bbd41be82850a90ede6a,0x1000120111110,[.raw 2 0x1fdf557 25 0x193b1934192d012b32240221021916180c1064015015013002]⟩,⟨2,0x42e3161381a6157ad05e6,0x110110201100,[.raw 2 0x35d7f5f 35 0x2d3c3c3b283805354630142d012b28240420021f02181e104b19013c01360134022308]⟩,⟨2,0x119d294d2b1cf42d33e4e,0x110102101100,[.raw 2 0x35df75f 14 0x13c013b01360130012d0a013402]⟩,⟨2,0x258cecaf1ae9852cde40a,0x110210000111,[.raw 2 0x35f7fd5 14 0x1380224020b06013c013b012e06]⟩,⟨2,0xd5434aac378abdb4430,0x1020010101110,[.raw 2 0x1ff7757 24 0x12d02193c7d39019636019630062b052806266e1d03a911]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2871.length) := [(0xba0024c501101cfbef948,1,18),(0x41d772a9d4e547e6d34a0,1,42),(0x1ed82598ce331f7bd923c,3,41),(0x45a9f1a3e255cf72973c,11,38),(0x266ced8ff4486a0ee2480,11,40),(0x4f02a46b577a10c9d958c,13,14),(0x2f0b5aa68685453730084,14,16),(0x269e0ecc33f158713be0,14,43),(0x8206bc44807f7d42bcd38,16,16),(0xdbeb5d67332a88fa9098,16,18),(0xbb48dd390721ba0b1431c,16,31),(0x10f2172843b9262f3467c,16,43),(0x1f143ed70337a75e38200,17,17),(0x1fac7fbb2f7b16f5c4b54,17,19),(0x1147dd645f4e9126909c,18,43),(0x4046ef625c7a3d11bb94c,18,59),(0x751b1a06ee0ca566a6740,19,52),(0x4627a48190e773ab04328,19,59),(0xd2779126f86777030a,20,43),(0x49dd04859e27457e5a84,22,43),(0x82d3df4236e9f3b452cba,22,45),(0x1847588f2d7bded1fe18c,23,60),(0x843fc74870d1411fc5d20,24,35),(0xe18f3ad3404109bfea690,24,53),(0x414c22d70e6c3dfc960,25,26),(0x311e6dbb02d1cac965f8c,25,29),(0x3c6b07c5595ccdc0be10,25,33),(0xecd0dd91e65a74a0dcf36,25,60),(0x672072f496bb46997384,26,43),(0x1885dd767f7c0a26e31192,26,45),(0xa33b3fb7c15ee2ca025a,27,43),(0x28bd33614ccedba0c8e62,27,45),(0xc0eb87940563aa158d2ca,27,48),(0x32563e80c892c0eab3b5c,28,36),(0xaaa22aafe589a840c1eec,29,36),(0x283c3e029bd7b1de0085e,29,59),(0x55a3a97cda00bc585c97c,30,31),(0xf8c244ef46a6a4d4270,30,43),(0x126d39ea3d9f62f85375a6,30,48),(0xa955c23d7627e20999e66,30,54),(0x112c11fd7c79a1502ecdc,31,32),(0x2681ec82f0bca746909e,31,41),(0x1088bd5fb1c3c5d8879be,31,43),(0x755f70f6015c01eceedf4,31,45),(0x6bb8d05cceb5efada8e30,32,32),(0x15b47568b700f1ad7e4c72,32,54),(0x1eaeff84b822bfeddafb4,33,36),(0xb5f7c567e4fe9a2a1f1c,33,43),(0xa7852d6a82fb9b9d8648,33,45),(0x16612f7388d606ede89a,35,38),(0x63609e7c9c2b50c604b,38,43),(0x28b7d403fa9f594d4b6a6,38,45),(0xf46e91a5b0945adce74c,38,48),(0x1c505339f325b5be4f435,38,54),(0x530fcb6552d6070a45ac4,38,60),(0x3b72b0dd11eb674e2562,40,43),(0x3597e0c4c9e70fdefae5d,40,45),(0x2563483516fe1f13e68d2,40,60),(0x7c5a2c54c216a89c954,41,48),(0x15630e0e8837454a1ce01,41,53),(0x465bda24cec70055898f,41,54),(0xd4b22224ad6a8df2dc1,42,43),(0x1d371fa1667936f0c65f9,42,51),(0xecc459f9ab664ac5f501,42,53),(0x662f6695f8e0eb52b780,42,55),(0x1114812f918f3b8728483,42,56),(0x1fba6a086a5227cb2ea53,42,60),(0x145eb5d15dac6f19c942c1,48,48),(0xa26c024d3f7763abc1605,51,51)]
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
theorem conclusion : AffineWireTree.Solves t2871 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2871

namespace W113Vega13.C08.N2874
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2874
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2874.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x28492597d58478cdc70,0x11012000011,[.raw 2 0x3d77ff5 23 0x133020f3a19381436142d012b021e08181011020e2d13]⟩,⟨2,0x501ae734ad0c64d6a20,0x11021000011,[.raw 2 0x3d7dff5 23 0x13302503a032b021f021a2018021320111e10040f5513]⟩,⟨2,0x2592d4efe4259aa4148,0x110101020011,[.raw 2 0x35ddff5 35 0x4b3a4b384b364b344b2d062b01290196240a211e20781d1e1003901901390138013106]⟩,⟨2,0x154307148d48388d7f8,0x11012000111,[.raw 2 0x3d77fd5 25 0x1e3937365533192d012b02210c1802150a110c0e5a15013802]⟩,⟨2,0x1955b3c5c7c32fd8a98,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x8a19b814f15ea1f4a8,0x1011010000211,[.raw 2 0x1d77ff5 10 0x1310201390138013606]⟩,⟨2,0x14fa6b773eecdf6c348,0x1100102111100,[.raw 2 0x17df55f 23 0xf3a19381436142d012b021e08181011020e2d13013302]⟩,⟨2,0xc90658d4c35aa50da28,0x110021000011,[.raw 2 0x35fdff5 24 0x13a02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0xe4446d107229d19ca18,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x95f21e5c8da5c44ae70,0x10010201111,[.raw 2 0x3df7f55 35 0x53a0538233632350a3323305a2d032b28271422062008127803731b01380137013106]⟩,⟨2,0x2d94906bc910005b850,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013702]⟩,⟨2,0x1a2f1c178829c712fe8,0x100101111200,[.raw 2 0x37dd57f 10 0x1390138013606013102]⟩,⟨2,0x19df721b61fd44de858,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x23594dc7d457e085db0,0x101101210000,[.raw 2 0x375ddff 23 0x1370202932d082b032a281f28160a1528120a1002ac11]⟩,⟨2,0x184eb98ee34d9df5de8,0x1100120111100,[.raw 2 0x17df55f 23 0x503a032b021f021a2018021320111e10040f5513013302]⟩,⟨2,0xb1f11cef72cd6edfc88,0x1001010121100,[.raw 2 0x1f7775f 35 0x13901380131064b3a4b384b364b344b2d062b01290196240a211e20781d1e10039019]⟩,⟨2,0xafc5fe4088c91bca40,0x1001010111200,[.raw 2 0x1f7757f 10 0x1390138013106013602]⟩,⟨2,0xcad5fa86867e3217f8,0x1001120110100,[.raw 2 0x1f5f5df 35 0x2ac371936193401963101962d062b012a01fa240182180a0f320e02c517013a020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2874.length) := [(0x21f1c05f7e452720fd0,1,13),(0xa1ab0dc247825ec810,1,14),(0x5bfb3da22b83467b490,3,38),(0x14b364f543470d16eb8,3,40),(0x3272af2aec7df6f6bf0,3,42),(0x54e50d30488f954675a,3,43),(0x9c43d3bebf5e5fa16e0,11,31),(0x9f58f632e3688829e0,13,43),(0x92e28d6e3376f3633a8,13,53),(0xc2647e3075450c6d398,13,58),(0x20013f4f3d2a75da2f0,14,14),(0x8e77bff04b6eafcbc08,14,50),(0x1cf8fdbe5d7f3d825c8,14,52),(0x31549bf4be4c8e73550,14,56),(0x52844d5c31db5bfb048,14,58),(0xd0d3418720b40599010,16,16),(0x10b208ef432985712d0,16,33),(0x274b7fb5e14fd71a2d8,16,43),(0x16907a37be636a266850,17,56),(0x3fec0a3137e4092ff8,18,43),(0x95f5f0617160601b458,18,52),(0xd091d70e513f53640d8,18,56),(0x143b418a80f54093f9a0,18,58),(0x148d7122606cfb06fb0,19,29),(0x133a4c02296646b4520,19,48),(0x26925e73f804772bf30,20,24),(0xd6ea7a68d239051148,20,43),(0x6230322359c8a2b4a6e8,20,45),(0x127a0250d6d23db43af0,20,51),(0x17b9320daaae7fe3c90,22,43),(0xed0cab861237b2f51e0,22,51),(0x281a278687829ce2068,22,52),(0xd241838590b371e7e28,22,58),(0x23450088434cc3eca10,23,29),(0xf6104e987915f994d60,24,24),(0x1d70ec833ff75e12b7c0,24,34),(0xb221b1e2d54116f53f8,24,45),(0xd2361223549247da40,25,29),(0x1f1fc3350fe9ad2b948,25,48),(0x59dd2f6e03f7756d548,25,49),(0x7ab542a36ade4e2140,25,53),(0x69c2e53207e6aa97b8,25,57),(0xb549cf258da9ffe63e,26,43),(0x80d5d9d60ccae6414c8,26,49),(0xd59b513b427fab5800,28,43),(0x34c9a2964921b38e418,28,51),(0x85d0b8a4a4bb2a6f340,28,58),(0x864bb5aeb6c9c9250,29,29),(0xaa37476bda9fd3de110,29,33),(0x20ddde4090547ace1d10,29,36),(0xfb33f969320bb6e2f0,29,39),(0x3ea3bcf5367c0efa28,29,43),(0x11094719bd69a4e5ca90,29,46),(0x1aced7e4db96fa8e9f28,29,56),(0xa16586f9d2384b87130,31,45),(0xb9f5e2d229e42e0ec08,31,48),(0x809841ef312a98dd98,32,54),(0x997a0ae804d1e315c0,33,33),(0x5a3685ca5f958eac4e,33,43),(0x25968a212e6fefbccf60,33,45),(0x439b25d84c84a6f43e0,33,54),(0x7fdbb3a8bf1de95b08,33,56),(0x104d14fa88ce40e8a810,33,58),(0x3e1eaf055ba894c608,36,38),(0x17e12ee30aaf0860b4,38,45),(0xa8b18ae60b124b187,40,43),(0x8d7d407f2a018fea08,40,58),(0xf5b498ebebb7f36c90,41,51),(0x13faf2c03e889bf63d,43,43),(0x3669b96a70226b9b69c,43,45),(0x53e658724f549020d6c,46,53),(0x174d31af1b99b5fe3468,46,57),(0x6ab4d3a08695257a8e4,50,52),(0x227798eec6191d622a28,53,55)]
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
theorem conclusion : AffineWireTree.Solves t2874 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2874

namespace W113Vega13.C08.N2875
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2875
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2875.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x32729,0x11012000011,[.raw 2 0x3d77ff5 23 0x133020f3937382336142d012b021e08180a11080e3c13]⟩,⟨2,0x1b5f4,0x1100120111100,[.raw 2 0x17df55f 25 0xf3914380537012b1424021f08180a10080e140b2315013302]⟩,⟨2,9713,0x12011000011,[.raw 2 0x3df5ff5 8 0x13302013a020b04]⟩,⟨2,16213,0x1100102111100,[.raw 2 0x17df55f 23 0xf3937382336142d012b021e08180a11080e3c13013302]⟩,⟨2,4693,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13a02012f02]⟩,⟨2,84609,0x1011010000211,[.raw 2 0x1d77ff5 10 0x1310201390138013606]⟩,⟨2,0x22354,0x1001010111200,[.raw 2 0x1f7757f 10 0x1390138013106013602]⟩,⟨2,93656,0x101101210000,[.raw 2 0x375ddff 23 0x1370202932d082b032a281f28160a1528120a1002ac11]⟩,⟨2,0x40ae0,0x121101010001,[.raw 2 0x375ddfd 32 0x1c83a1938019636193101e130072b0628062632240a2001961d04a617012d02]⟩,⟨2,23133,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013702]⟩,⟨2,44190,0x1010210001111,[.raw 2 0x1df7f55 10 0x1310224020306013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2875.length) := [(1164,0,0),(3153,0,1),(3854,0,2),(5227,0,3),(5328,0,4),(5357,0,5),(3142,0,6),(3726,0,7),(4455,0,8),(3421,0,9),(3145,0,10),(4020,0,11),(5153,0,12),(1387,1,1),(3857,1,2),(4810,1,3),(4986,1,4),(5057,1,5),(3893,1,6),(3477,1,7),(4488,1,8),(3445,1,9),(2828,1,10),(4527,1,11),(5123,1,12),(0x6950e,1,29),(0x27cd8b,1,36),(0x150915,1,48),(0x26a048,1,49),(37187,1,52),(0x2cc8c,1,58),(1752,2,2),(3619,2,3),(3985,2,4),(4266,2,5),(4080,2,6),(4286,2,7),(4080,2,8),(4501,2,9),(4081,2,10),(2838,2,11),(3092,2,12),(1447,3,3),(2796,3,4),(2909,3,5),(4363,3,6),(5193,3,7),(2601,3,8),(5212,3,9),(5030,3,10),(3425,3,11),(3417,3,12),(0x23aa2,3,14),(8443,3,43),(0x55f2a3,3,45),(0x1dc774,3,48),(0x209a8f,3,52),(0x105146,3,54),(0x92c41,3,55),(0x124ad2,3,57),(1104,4,4),(2680,4,5),(4684,4,6),(5001,4,7),(3194,4,8),(4435,4,9),(5416,4,10),(3537,4,11),(2796,4,12),(1313,5,5),(4581,5,6),(4520,5,7),(3494,5,8),(4744,5,9),(4997,5,10),(3936,5,11),(2870,5,12),(1811,6,6),(3548,6,7),(4911,6,8),(4039,6,9),(3459,6,10),(3738,6,11),(3543,6,12),(1489,7,7),(4288,7,8),(2259,7,9),(3741,7,10),(5438,7,11),(5756,7,12),(1867,8,8),(6232,8,9),(3817,8,10),(2342,8,11),(2440,8,12),(402,9,9),(4224,9,10),(5281,9,11),(3886,9,12),(15397,9,43),(1040,10,10),(5151,10,11),(6253,10,12),(1101,11,11),(3830,11,12),(0x2a13e0,11,36),(1704,12,12),(0x69139,12,51),(0x12524f,12,53),(0x550ed,12,57),(16816,13,43),(160,13,53),(0x193be,14,56),(85063,16,31),(0x18cf9,16,36),(12532,16,43),(85763,16,54),(0x4ac31,17,56),(24189,18,43),(0x559fc,18,45),(0x83eec,18,52),(0x1b9b5,18,57),(0x992f4,20,56),(25091,22,43),(13749,22,56),(19344,24,43),(0x3ee02,24,51),(1266,26,43),(70249,28,56),(13056,29,31),(24805,29,43),(0x6cd29,29,52),(0x25b5a,29,53),(0x54902,29,54),(0x119365,29,56),(0xb41ac,29,57),(3022,31,43),(88305,32,53),(0x24961,32,56),(2111,33,53),(0x54b85,33,56),(0x4845c,34,52),(0x37853,34,54),(0xf86a8,34,57),(0x8424b,35,56),(0x3d5cdf,36,45),(0x4c65d,36,47),(1851,38,53),(6351,43,47),(22197,43,48),(5824,43,49),(0x4a022,45,46),(0x211346,45,50),(0x128d99,45,51),(0xd5f94,48,51),(0x8967b,49,51),(64207,49,52),(55899,49,53),(0x99ee5,50,51),(0x683e8,51,55),(74149,52,58),(0x36af7,56,57),(0x59684,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(46772,![2,0,2,0,-2,2,2,-4,-2,0,0,-1,1]),(500,![20,-5,6,-2,-11,-15,4,11,-13,-4,-6,40,17]),(5230,![6,8,-1,5,-8,-4,0,-10,8,-40,32,5,-10]),(1482,![32,33,-8,-39,-40,-36,12,33,-31,40,37,-30,-40]),(497,![13,6,29,-9,-2,-9,28,-35,-21,29,-17,-1,40]),(415,![12,-1,-12,12,-2,-7,-16,25,-35,-17,16,32,40]),(299,![27,19,27,2,-16,-27,9,-25,30,-39,15,40,-13]),(215,![20,-28,-20,-17,-34,6,40,6,-7,-20,11,-18,-1])]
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
theorem conclusion : AffineWireTree.Solves t2875 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2875

namespace W113Vega13.C08.N2877
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2877
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2877.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xc4ef3ecbd2034bebae08,0x11021000011,[.raw 2 0x3d7dff5 23 0x13302503a032b021f021a2018021320111e10040f5513]⟩,⟨2,0x1477d70434dc05ddac2f0,0x11012000011,[.raw 2 0x3d77ff5 23 0x133020f3a19381436142d012b021e08181011020e2d13]⟩,⟨2,0x3dbdbdd1697cad20aa58,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0xa898d37192b7c5998978,0x2011010000111,[.raw 2 0x3d77fd5 6 0x13102013802]⟩,⟨2,0x2ab63dadfab07576394,0x1012010001111,[.raw 2 0x1df7f55 8 0x131020304013702]⟩,⟨2,0x1db88d32572189e185a38,0x110021000011,[.raw 2 0x35fdff5 24 0x13a02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x1ba475a501e8e976c7914,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013702]⟩,⟨2,0x35e722d63b1e8658b2a4,0x1100102111100,[.raw 2 0x17df55f 23 0xf3a19381436142d012b021e08181011020e2d13013302]⟩,⟨2,0x132444b80feb08f2a418,0x1100120111100,[.raw 2 0x17df55f 23 0x503a032b021f021a2018021320111e10040f5513013302]⟩,⟨2,0x2ee36eaf82967d6928c,0x2100101111000,[.raw 2 0x37dd57f 6 0x13802013102]⟩,⟨2,0x20a5292287ea65c206f8,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0x124954e7e90b5b895131c,0x1001120111100,[.raw 2 0x1f5f55f 24 0x12a0229032614210a1f1e1a66180a140a12029813013a02]⟩,⟨2,0x12f1ea0a5e1fc6e86ca2c,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xd25e77a987663f344304,0x121101010001,[.raw 2 0x375ddfd 29 0x4b391936019630072b02261420461d0a1c1e181e141e11029317012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2877.length) := [(0x4d0a85f45223872660258,1,13),(0x7da157ea0c140c59a578,1,14),(0x11eae9808d2ca7fe1394,1,42),(0x42a8d923879a5de0a1e58,3,14),(0xc834e61bd62f566bdaa4,3,38),(0xb8b85ee71e445dbd3f90,3,40),(0xee81a0dbb119a5cdc8c,3,42),(0x3cce09c81f54929a2562,3,43),(0x3b18d5cd234616fac4ec,13,43),(0x9d0226ba6a69b7fa5fe4,13,53),(0x262f39dd9f78c11debb0,14,26),(0x3aa2711deb95cc48af8,14,33),(0x9162823821dad60318b8,14,53),(0x11cd57767755275c9390c,14,57),(0x1aec646f224fdbdbc831c,14,58),(0x178b5040216c104f26a0,15,43),(0x190b854ce63a2a32ff500,16,16),(0x2346fc239a8e36ad4948,16,33),(0x112363e789f19772db268,16,36),(0x3a796ab5163bb08c00d4,16,43),(0x33a5461624be669d811c,16,57),(0x1a0448215e3c14ad3b90,17,18),(0xba88ebd00f76967dd608,17,19),(0x5345e03035b05956ce60,17,26),(0x1d670a97a8f28d595714,18,53),(0x184d7f7b4e7e6ac5ce254,18,56),(0xe8d9df05ed451045db08,19,52),(0xe9caf104398e1c6c4fb0,20,24),(0x20e8cac9af4ab058756e8,20,39),(0x5804c046ffb48eb5e52c,20,43),(0x9c1cb84ed5fc0a990f344,20,45),(0x891b1f3c4f8cbb96d934,20,51),(0x234743737e3e1c96180c,22,43),(0x34a2312ade7cbe0aeee98,22,45),(0x3cee22518309adb781994,22,52),(0x44d73f48ee66c26ae7ca4,22,58),(0x2769dca993411fd04a020,24,24),(0x306ed827a96247abbd900,24,29),(0x2d23ddf9d624eae84f118,24,39),(0x1bdc8902919f64292ec38,25,29),(0x8bca08be453a2d8c4b18,25,49),(0x180b1dd0e76488e8edac,25,53),(0x5a01549c8c305e2c1d18,26,26),(0x1a3a1a22ce417061dd46,26,43),(0x1e00f902d167f0a31eb8,26,52),(0x34d047493e755ff6147f4,26,57),(0x3c8a7c2c2540b996d8c0,27,29),(0x3a99032f76a9699b25e88,27,58),(0xaa0cbb03c80f3ed3104,28,43),(0x4019a4d739173e05dc50,28,51),(0x2f79a7d481cab81c55870,29,31),(0x5b4e5a62d01b5edba988,29,32),(0xdfc3238d5872ac01de4,29,38),(0x5a3cb6814b95dfdc26554,31,45),(0xb5ef934ed5871b91ef38,32,33),(0xb4c8ff37be8614fe6268,32,39),(0xc0370269879df15fafe4,32,54),(0x1988efe40c1dd971bac8,33,33),(0x21f94898e83dfe547af6,33,43),(0x388289846d14e9d8845f0,33,45),(0x44e0991f34227b8124ed8,33,57),(0x8bd49687f2a10ab69c6c,33,58),(0x4733ee1b24fe2f74b662,38,45),(0xa4b0611e2880413994a,38,51),(0x2d8bf8a481b4e4dcf73c,38,57),(0xc086c446828e17984e8,38,58),(0x40b205197b819639d4ac,39,43),(0x4f125531f93a5621dc9,40,43),(0xbfc9ba18ec436b4016c,40,51),(0x3330edbce6daa5533804,40,53),(0x71bed5c6631a323d8782,40,58),(0x1f1a676931cd7b9a1de6,41,57),(0x51171c14c24388aa9ae8,42,45),(0x37a9084a5b1c4fa8e40,42,51),(0x156d3c6b17d2b4a54ef2,42,57),(0x356d7eca39e2c31f8f9,43,43),(0x35ba44ead85474c07298,43,45),(0xc473d9e6996aa8ef4750,51,51)]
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
theorem conclusion : AffineWireTree.Solves t2877 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2877

namespace W113Vega13.C08.N2878
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2878
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2878.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x59d89,0x12011000011,[.raw 2 0x3df5ff5 8 0x13302013a020b04]⟩,⟨2,0x34915,0x11012000011,[.raw 2 0x3d77ff5 8 0x133020138020204]⟩,⟨2,0x2162a,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13a02012f02]⟩,⟨2,54680,0x1102100111100,[.raw 2 0x17df55f 8 0x13a020b04013302]⟩,⟨2,14027,0x1001200111100,[.raw 2 0x1f7f55f 8 0x13a02012f022404]⟩,⟨2,0x1ac2c,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,75932,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,25675,0x121101010001,[.raw 2 0x375ddfd 30 0x1af3a193901963601c830072b062806260a20018c1d0a18048d15012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2878.length) := [(17683,0,0),(34865,0,1),(35319,0,2),(34964,0,3),(35118,0,4),(34970,0,5),(35646,0,6),(34405,0,7),(35260,0,8),(34928,0,9),(35145,0,10),(34764,0,11),(34911,0,12),(17540,1,1),(35118,1,2),(35195,1,3),(35078,1,4),(35202,1,5),(34942,1,6),(35265,1,7),(35435,1,8),(35087,1,9),(35233,1,10),(34832,1,11),(34923,1,12),(0xfce38,1,14),(0x5ab51,1,32),(0x22ca0d,1,35),(63628,1,43),(0x1815c5,1,48),(0x8bab2,1,49),(0x174471,1,55),(0x321486,1,58),(17987,2,2),(35207,2,3),(34542,2,4),(35266,2,5),(36064,2,6),(34206,2,7),(34705,2,8),(35039,2,9),(35061,2,10),(34738,2,11),(35532,2,12),(17590,3,3),(34939,3,4),(35189,3,5),(35138,3,6),(35216,3,7),(35128,3,8),(35183,3,9),(35175,3,10),(35118,3,11),(35190,3,12),(0x571e2,3,17),(0x37a69,3,24),(0x1021d0,3,31),(0x2a217,3,32),(0x19ef6,3,33),(0x19e0f6,3,36),(0x48fc46,3,52),(0xdcdae,3,53),(0x3d3a26,3,56),(17756,4,4),(34898,4,5),(34749,4,6),(35458,4,7),(35336,4,8),(35144,4,9),(35177,4,10),(35408,4,11),(34826,4,12),(17604,5,5),(35196,5,6),(35152,5,7),(35086,5,8),(35181,5,9),(35156,5,10),(35161,5,11),(35247,5,12),(18070,6,6),(33920,6,7),(34692,6,8),(34857,6,9),(35013,6,10),(34442,6,11),(35401,6,12),(18268,7,7),(35759,7,8),(35343,7,9),(35267,7,10),(35598,7,11),(34726,7,12),(0x1ce35,7,43),(17268,8,8),(35396,8,9),(34879,8,10),(36042,8,11),(35581,8,12),(17548,9,9),(35247,9,10),(34994,9,11),(34977,9,12),(17487,10,10),(35459,10,11),(35357,10,12),(0x3cab4,10,43),(17195,11,11),(34322,11,12),(0x6fe20,11,51),(0xd078b,11,53),(0x1215a4,11,57),(17416,12,12),(2808,13,43),(66447,13,45),(0x29ed4,13,53),(15594,14,57),(0x3c602,15,45),(23292,15,53),(8930,16,31),(0x345e0,16,53),(0x577a3,16,54),(0x47575,18,53),(6598,20,43),(5713,22,43),(4155,22,53),(57086,24,51),(0x4ff04,24,53),(1950,26,43),(0x19ce3,26,53),(52225,29,30),(0x37d49,29,31),(0xf29cb,29,36),(18770,29,43),(0x51be8,29,45),(0x141d73,29,51),(0x9d911,29,53),(0x17677e,29,56),(4166,30,43),(0x124b43,31,34),(76428,31,39),(0x27025,31,57),(0x64e15,31,58),(0xbbdcd,32,57),(0x2724df,34,52),(0xc3326,34,53),(0x2bd85d,34,56),(22918,35,43),(0x176d06,35,56),(0x59f62,36,48),(0x812e9,36,49),(0x4736b,36,54),(0x265966,39,45),(0x3fe35,39,54),(32189,40,45),(12082,43,47),(5955,43,49),(69433,43,51),(0xb2340,45,45),(0x3ffed,45,48),(0x1f24f,45,49),(0x491307,45,51),(0x1458fc,45,57),(0x208ca7,48,51),(0x893d2,48,57),(0x12ced7,49,51),(0x258fbb,51,55),(0x234e19,52,57),(0x12cd74,53,58),(0x238ac,56,57),(0x23a544,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2315,![14,-4,30,0,-15,2,36,-40,-14,-6,-3,-17,11]),(1049,![12,14,-3,0,1,-2,3,6,-36,9,-14,40,29]),(93499,![2,-4,-1,0,-3,2,0,1,-1,-4,2,3,-3])]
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
theorem conclusion : AffineWireTree.Solves t2878 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2878

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve2878 : AffineWireTree.Solves t2878 goal := N2878.conclusion
theorem solve2877 : AffineWireTree.Solves t2877 goal := N2877.conclusion
theorem solve2876 : AffineWireTree.Solves t2876 goal := AffineWireTree.combine t2876 l2876 goal solve2877 solve2878
theorem solve2875 : AffineWireTree.Solves t2875 goal := N2875.conclusion
theorem solve2874 : AffineWireTree.Solves t2874 goal := N2874.conclusion
theorem solve2873 : AffineWireTree.Solves t2873 goal := AffineWireTree.combine t2873 l2873 goal solve2874 solve2875
theorem solve2872 : AffineWireTree.Solves t2872 goal := AffineWireTree.combine t2872 l2872 goal solve2873 solve2876
theorem solve2871 : AffineWireTree.Solves t2871 goal := N2871.conclusion
theorem solve2870 : AffineWireTree.Solves t2870 goal := N2870.conclusion
theorem solve2869 : AffineWireTree.Solves t2869 goal := N2869.conclusion
theorem solve2868 : AffineWireTree.Solves t2868 goal := N2868.conclusion
theorem solve2867 : AffineWireTree.Solves t2867 goal := AffineWireTree.combine t2867 l2867 goal solve2868 solve2869
theorem solve2866 : AffineWireTree.Solves t2866 goal := AffineWireTree.combine t2866 l2866 goal solve2867 solve2870
theorem solve2865 : AffineWireTree.Solves t2865 goal := N2865.conclusion
theorem solve2864 : AffineWireTree.Solves t2864 goal := AffineWireTree.combine t2864 l2864 goal solve2865 solve2866
theorem solve2863 : AffineWireTree.Solves t2863 goal := AffineWireTree.combine t2863 l2863 goal solve2864 solve2871
theorem solve2862 : AffineWireTree.Solves t2862 goal := N2862.conclusion
theorem solve2861 : AffineWireTree.Solves t2861 goal := AffineWireTree.combine t2861 l2861 goal solve2862 solve2863
theorem solve2860 : AffineWireTree.Solves t2860 goal := N2860.conclusion
theorem solve2859 : AffineWireTree.Solves t2859 goal := N2859.conclusion
theorem solve2858 : AffineWireTree.Solves t2858 goal := AffineWireTree.combine t2858 l2858 goal solve2859 solve2860
theorem solve2857 : AffineWireTree.Solves t2857 goal := N2857.conclusion
theorem solve2856 : AffineWireTree.Solves t2856 goal := AffineWireTree.combine t2856 l2856 goal solve2857 solve2858
theorem solve2855 : AffineWireTree.Solves t2855 goal := N2855.conclusion
theorem solve2854 : AffineWireTree.Solves t2854 goal := AffineWireTree.combine t2854 l2854 goal solve2855 solve2856
theorem solve2853 : AffineWireTree.Solves t2853 goal := N2853.conclusion
theorem solve2852 : AffineWireTree.Solves t2852 goal := AffineWireTree.combine t2852 l2852 goal solve2853 solve2854
theorem solve2851 : AffineWireTree.Solves t2851 goal := N2851.conclusion
theorem solve2850 : AffineWireTree.Solves t2850 goal := AffineWireTree.combine t2850 l2850 goal solve2851 solve2852
theorem solve2849 : AffineWireTree.Solves t2849 goal := AffineWireTree.combine t2849 l2849 goal solve2850 solve2861
theorem solve2848 : AffineWireTree.Solves t2848 goal := N2848.conclusion
theorem solve2847 : AffineWireTree.Solves t2847 goal := AffineWireTree.combine t2847 l2847 goal solve2848 solve2849
theorem solve2846 : AffineWireTree.Solves t2846 goal := AffineWireTree.combine t2846 l2846 goal solve2847 solve2872
theorem solve2845 : AffineWireTree.Solves t2845 goal := N2845.conclusion
theorem solve2844 : AffineWireTree.Solves t2844 goal := N2844.conclusion
theorem solve2843 : AffineWireTree.Solves t2843 goal := N2843.conclusion
theorem solve2842 : AffineWireTree.Solves t2842 goal := N2842.conclusion
theorem solve2841 : AffineWireTree.Solves t2841 goal := AffineWireTree.combine t2841 l2841 goal solve2842 solve2843
theorem solve2840 : AffineWireTree.Solves t2840 goal := AffineWireTree.combine t2840 l2840 goal solve2841 solve2844
theorem solve2839 : AffineWireTree.Solves t2839 goal := AffineWireTree.combine t2839 l2839 goal solve2840 solve2845
theorem solve2838 : AffineWireTree.Solves t2838 goal := N2838.conclusion
theorem solve2837 : AffineWireTree.Solves t2837 goal := N2837.conclusion
theorem solve2836 : AffineWireTree.Solves t2836 goal := AffineWireTree.combine t2836 l2836 goal solve2837 solve2838
theorem solve2835 : AffineWireTree.Solves t2835 goal := AffineWireTree.combine t2835 l2835 goal solve2836 solve2839
theorem solve2834 : AffineWireTree.Solves t2834 goal := N2834.conclusion
theorem solve2833 : AffineWireTree.Solves t2833 goal := N2833.conclusion
theorem solve2832 : AffineWireTree.Solves t2832 goal := AffineWireTree.combine t2832 l2832 goal solve2833 solve2834
theorem solve2831 : AffineWireTree.Solves t2831 goal := N2831.conclusion
theorem solve2830 : AffineWireTree.Solves t2830 goal := AffineWireTree.combine t2830 l2830 goal solve2831 solve2832
theorem solve2829 : AffineWireTree.Solves t2829 goal := N2829.conclusion
theorem solve2828 : AffineWireTree.Solves t2828 goal := N2828.conclusion
theorem solve2827 : AffineWireTree.Solves t2827 goal := N2827.conclusion
theorem solve2826 : AffineWireTree.Solves t2826 goal := AffineWireTree.combine t2826 l2826 goal solve2827 solve2828
theorem solve2825 : AffineWireTree.Solves t2825 goal := AffineWireTree.combine t2825 l2825 goal solve2826 solve2829
theorem solve2824 : AffineWireTree.Solves t2824 goal := AffineWireTree.combine t2824 l2824 goal solve2825 solve2830
theorem solve2823 : AffineWireTree.Solves t2823 goal := AffineWireTree.combine t2823 l2823 goal solve2824 solve2835
theorem solve2822 : AffineWireTree.Solves t2822 goal := N2822.conclusion
theorem solve2821 : AffineWireTree.Solves t2821 goal := N2821.conclusion
theorem solve2820 : AffineWireTree.Solves t2820 goal := N2820.conclusion
theorem solve2819 : AffineWireTree.Solves t2819 goal := AffineWireTree.combine t2819 l2819 goal solve2820 solve2821
theorem solve2818 : AffineWireTree.Solves t2818 goal := N2818.conclusion
theorem solve2817 : AffineWireTree.Solves t2817 goal := N2817.conclusion
theorem solve2816 : AffineWireTree.Solves t2816 goal := AffineWireTree.combine t2816 l2816 goal solve2817 solve2818
theorem solve2815 : AffineWireTree.Solves t2815 goal := N2815.conclusion
theorem solve2814 : AffineWireTree.Solves t2814 goal := AffineWireTree.combine t2814 l2814 goal solve2815 solve2816
theorem solve2813 : AffineWireTree.Solves t2813 goal := AffineWireTree.combine t2813 l2813 goal solve2814 solve2819
theorem solve2812 : AffineWireTree.Solves t2812 goal := AffineWireTree.combine t2812 l2812 goal solve2813 solve2822
theorem solve2811 : AffineWireTree.Solves t2811 goal := AffineWireTree.combine t2811 l2811 goal solve2812 solve2823
theorem solve2810 : AffineWireTree.Solves t2810 goal := AffineWireTree.combine t2810 l2810 goal solve2811 solve2846
theorem solve2809 : AffineWireTree.Solves t2809 goal := N2809.conclusion
theorem solve2808 : AffineWireTree.Solves t2808 goal := N2808.conclusion
theorem solve2807 : AffineWireTree.Solves t2807 goal := N2807.conclusion
theorem solve2806 : AffineWireTree.Solves t2806 goal := N2806.conclusion
theorem solve2805 : AffineWireTree.Solves t2805 goal := AffineWireTree.combine t2805 l2805 goal solve2806 solve2807
theorem solve2804 : AffineWireTree.Solves t2804 goal := AffineWireTree.combine t2804 l2804 goal solve2805 solve2808
theorem solve2803 : AffineWireTree.Solves t2803 goal := N2803.conclusion
theorem solve2802 : AffineWireTree.Solves t2802 goal := N2802.conclusion
theorem solve2801 : AffineWireTree.Solves t2801 goal := N2801.conclusion
theorem solve2800 : AffineWireTree.Solves t2800 goal := AffineWireTree.combine t2800 l2800 goal solve2801 solve2802
theorem solve2799 : AffineWireTree.Solves t2799 goal := N2799.conclusion
theorem solve2798 : AffineWireTree.Solves t2798 goal := AffineWireTree.combine t2798 l2798 goal solve2799 solve2800
theorem solve2797 : AffineWireTree.Solves t2797 goal := N2797.conclusion
theorem solve2796 : AffineWireTree.Solves t2796 goal := AffineWireTree.combine t2796 l2796 goal solve2797 solve2798
theorem solve2795 : AffineWireTree.Solves t2795 goal := AffineWireTree.combine t2795 l2795 goal solve2796 solve2803
theorem solve2794 : AffineWireTree.Solves t2794 goal := AffineWireTree.combine t2794 l2794 goal solve2795 solve2804
theorem solve2793 : AffineWireTree.Solves t2793 goal := AffineWireTree.combine t2793 l2793 goal solve2794 solve2809
theorem solve2792 : AffineWireTree.Solves t2792 goal := AffineWireTree.combine t2792 l2792 goal solve2793 solve2810
end W113Vega13.C08

namespace W113Vega13.PhysicalCase
open scoped BigOperators
open AffineClosure QuadraticCertificate CanonicalCaseTable C08 FlatVega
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1.H1 := by
  intro w cut hpos hneg h1 h2 low0 low3 low4 hn hmass hp h10 h30 h43 hP hD hI
  have hQ' : 4 < 25 * (∑ x, ∑ y, if Adj x y then w x * w y else 0) := by
    rw [quadratic_eq_classical]
    exact hD
  have hw : Admissible w := ⟨hn, hmass, hp, h10, h30, h43, hP, hQ', hI⟩
  have fixed : chosen w = OuterForms.bits 8 := by
    funext j
    fin_cases j
    · change decide (11 / 50 ≤ pairMass w 0) = false
      rw [pair0]
      exact decide_eq_false (not_le.mpr low0)
    · change decide (11 / 50 ≤ pairMass w 1) = true
      rw [pair1]
      exact decide_eq_true h1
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
    have v0 : Valid t0 x := CanonicalCaseTable.valid 8 true w hw hc
    have e0 : evalLinear l0 x = signedMass w 5255 := eval_mask w 5255 l0 (by decide +kernel)
    have v1212 : Valid t1212 x := by
      refine push_valid 38 t0 ⟨negLinear l0, true⟩ x v0 ?_
      change 0 < evalLinear (negLinear l0) x
      rw [evalLinear_neg, e0]
      exact neg_pos.mpr (hneg 5255 (by decide))
    have e1212 : evalLinear l1212 x = signedMass w 5294 := eval_mask w 5294 l1212 (by decide +kernel)
    have v1213 : Valid t1213 x := by
      refine push_valid 38 t1212 ⟨l1212, false⟩ x v1212 ?_
      change 0 ≤ evalLinear l1212 x
      rw [e1212]
      exact hpos 5294 (by decide)
    have e1213 : evalLinear l1213 x = signedMass w 2364 := eval_mask w 2364 l1213 (by decide +kernel)
    have v2139 : Valid t2139 x := by
      refine push_valid 38 t1213 ⟨negLinear l1213, true⟩ x v1213 ?_
      change 0 < evalLinear (negLinear l1213) x
      rw [evalLinear_neg, e1213]
      exact neg_pos.mpr (hneg 2364 (by decide))
    have e2139 : evalLinear l2139 x = signedMass w 4412 := eval_mask w 4412 l2139 (by decide +kernel)
    have v2383 : Valid t2383 x := by
      refine push_valid 38 t2139 ⟨negLinear l2139, true⟩ x v2139 ?_
      change 0 < evalLinear (negLinear l2139) x
      rw [evalLinear_neg, e2139]
      exact neg_pos.mpr (hneg 4412 (by decide))
    have e2383 : evalLinear l2383 x = signedMass w 4414 := eval_mask w 4414 l2383 (by decide +kernel)
    have v2787 : Valid t2787 x := by
      refine push_valid 38 t2383 ⟨negLinear l2383, true⟩ x v2383 ?_
      change 0 < evalLinear (negLinear l2383) x
      rw [evalLinear_neg, e2383]
      exact neg_pos.mpr (hneg 4414 (by decide))
    have e2787 : evalLinear l2787 x = signedMass w 5767 := eval_mask w 5767 l2787 (by decide +kernel)
    have v2788 : Valid t2788 x := by
      refine push_valid 38 t2787 ⟨l2787, false⟩ x v2787 ?_
      change 0 ≤ evalLinear l2787 x
      rw [e2787]
      exact hpos 5767 (by decide)
    have e2788 : evalLinear l2788 x = signedMass w 4775 := eval_mask w 4775 l2788 (by decide +kernel)
    have v2789 : Valid t2789 x := by
      refine push_valid 38 t2788 ⟨l2788, false⟩ x v2788 ?_
      change 0 ≤ evalLinear l2788 x
      rw [e2788]
      exact hpos 4775 (by decide)
    have e2789 : evalLinear l2789 x = signedMass w 1731 := eval_mask w 1731 l2789 (by decide +kernel)
    have v2790 : Valid t2790 x := by
      refine push_valid 38 t2789 ⟨l2789, false⟩ x v2789 ?_
      change 0 ≤ evalLinear l2789 x
      rw [e2789]
      exact hpos 1731 (by decide)
    have e2790 : evalLinear l2790 x = signedMass w 4819 := eval_mask w 4819 l2790 (by decide +kernel)
    have v2791 : Valid t2791 x := by
      refine push_valid 38 t2790 ⟨l2790, false⟩ x v2790 ?_
      change 0 ≤ evalLinear l2790 x
      rw [e2790]
      exact hpos 4819 (by decide)
    have e2791 : evalLinear l2791 x = signedMass w 679 := eval_mask w 679 l2791 (by decide +kernel)
    have v2792 : Valid t2792 x := by
      refine push_valid 38 t2791 ⟨l2791, false⟩ x v2791 ?_
      change 0 ≤ evalLinear l2791 x
      rw [e2791]
      exact hpos 679 (by decide)
    exact solve2792 x (fun j => hw.nonneg _) (weights_mass w hw) v2792
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1.H1 := W113Vega13.PhysicalCase.solution
