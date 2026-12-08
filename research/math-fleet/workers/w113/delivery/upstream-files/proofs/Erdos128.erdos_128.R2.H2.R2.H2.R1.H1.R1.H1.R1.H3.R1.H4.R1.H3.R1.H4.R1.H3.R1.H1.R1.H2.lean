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
def t2879 := AffineClosure.negative t2791 l2791
def l2879 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t2880 := AffineClosure.positive t2879 l2879
def l2880 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t2881 := AffineClosure.positive t2880 l2880
def l2881 : Linear 13 := ![-1,1,-1,1,1,-1,1,1,-1,1,-1,1,1]
def t2882 := AffineClosure.positive t2881 l2881
def l2882 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t2883 := AffineClosure.positive t2882 l2882
def t2884 := AffineClosure.negative t2882 l2882
def l2884 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2885 := AffineClosure.positive t2884 l2884
def t2886 := AffineClosure.negative t2884 l2884
def l2886 : Linear 13 := ![1,-1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t2887 := AffineClosure.positive t2886 l2886
def t2888 := AffineClosure.negative t2886 l2886
def t2889 := AffineClosure.negative t2881 l2881
def l2889 : Linear 13 := ![1,1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t2890 := AffineClosure.positive t2889 l2889
def l2890 : Linear 13 := ![1,-1,-1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t2891 := AffineClosure.positive t2890 l2890
def t2892 := AffineClosure.negative t2890 l2890
def l2892 : Linear 13 := ![1,-1,-1,1,1,-1,-1,1,-1,1,-1,-1,1]
def t2893 := AffineClosure.positive t2892 l2892
def t2894 := AffineClosure.negative t2892 l2892
def l2894 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2895 := AffineClosure.positive t2894 l2894
def t2896 := AffineClosure.negative t2894 l2894
def t2897 := AffineClosure.negative t2889 l2889
def t2898 := AffineClosure.negative t2880 l2880
def l2898 : Linear 13 := ![1,-1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t2899 := AffineClosure.positive t2898 l2898
def l2899 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t2900 := AffineClosure.positive t2899 l2899
def t2901 := AffineClosure.negative t2899 l2899
def l2901 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t2902 := AffineClosure.positive t2901 l2901
def t2903 := AffineClosure.negative t2901 l2901
def t2904 := AffineClosure.negative t2898 l2898
def l2904 : Linear 13 := ![1,-1,-1,1,-1,1,-1,1,-1,1,-1,1,1]
def t2905 := AffineClosure.positive t2904 l2904
def t2906 := AffineClosure.negative t2904 l2904
def l2906 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t2907 := AffineClosure.positive t2906 l2906
def t2908 := AffineClosure.negative t2906 l2906
def l2908 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,-1,-1]
def t2909 := AffineClosure.positive t2908 l2908
def t2910 := AffineClosure.negative t2908 l2908
def t2911 := AffineClosure.negative t2879 l2879
def l2911 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t2912 := AffineClosure.positive t2911 l2911
def l2912 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t2913 := AffineClosure.positive t2912 l2912
def l2913 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2914 := AffineClosure.positive t2913 l2913
def t2915 := AffineClosure.negative t2913 l2913
def l2915 : Linear 13 := ![1,-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1]
def t2916 := AffineClosure.positive t2915 l2915
def t2917 := AffineClosure.negative t2915 l2915
def t2918 := AffineClosure.negative t2912 l2912
def l2918 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2919 := AffineClosure.positive t2918 l2918
def t2920 := AffineClosure.negative t2918 l2918
def t2921 := AffineClosure.negative t2911 l2911
def l2921 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t2922 := AffineClosure.positive t2921 l2921
def t2923 := AffineClosure.negative t2921 l2921
end W113Vega13.C08

namespace W113Vega13.C08.N2883
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2883
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2883.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x13f756fff4b937baefea,0x11012000011,[.raw 2 0x3d77ff5 23 0x1330219390537142d012b322402200219201102103713]⟩,⟨2,0x1673cf8b1c5ca36c99bc,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x164e7e48af64fcf3373e,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13702012c02]⟩,⟨2,0x1365ce14d13e75e7927c,0x11021000011,[.raw 2 0x3d7dff5 34 0x1330206b9393238262b032a0a1f141e0a1a02de180a1202de1102de101e0f07b619]⟩,⟨2,0x1d46bac66adf9d4664a6,0x1010010001112,[.raw 2 0x1df7f57 11 0x13702192c012b012a1907]⟩,⟨2,0x7fdcc4422755145703c,0x11010000211,[.raw 2 0x3d77ff5 23 0x1360219390537142d012b322402200219201102103713]⟩,⟨2,0xbf1f3b1482e21c3d98c,0x1120101010001,[.raw 2 0x17dddfd 15 0x1935012b012a19070136012d012c06]⟩,⟨2,0x20f457d75d76a4b41a2e,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x7c5aade0992d9a34898,0x121101010001,[.raw 2 0x375ddfd 23 0x193619351930012b012a0a20141d0a180a124b13012d02]⟩,⟨2,0x3aa0a1628b689303f186,0x110021000011,[.raw 2 0x35fdff5 26 0x13902012a01290128032614210a1f1e1a66180a140a13029815]⟩,⟨2,0x318a6376eec1994afb2,0x1020010101110,[.raw 2 0x1ff7757 23 0x12d02193619351930012b012a0a20141d0a180a124b13]⟩,⟨2,0x14b5d0da63c78f61dfc,0x1100102111100,[.raw 2 0x17df55f 23 0x19390537142d012b322402200219201102103713013302]⟩,⟨2,0x118eaa84f4156423db0,0x11010200011,[.raw 2 0x3d77ff5 25 0x13302220419390537142d012b322402200219201102103713]⟩,⟨2,0x11650ccb73696e74b8c,0x1100101111200,[.raw 2 0x17dd57f 23 0x19390537142d012b322402200219201102103713013602]⟩,⟨2,0x423bb11799145572882,0x110101211000,[.raw 2 0x35ddd7f 32 0x37390187354b33142d642c012b2327282401d22240200c190c12028919013202]⟩,⟨2,0xb4eb371fc257c9fa48,0x1120100111100,[.raw 2 0x17df55f 29 0x5f355f31042b01b4222820021d0416021328112810040f01c817013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2883.length) := [(0xd0a1a05783d5376534c,1,38),(0x11b5d47b65bcc6841b6,1,41),(0x1e54b815259c1d067826,1,42),(0x2a95124ed3f3eb1d92e,13,43),(0x45958570006d479344b6,13,50),(0x376e47dd0d9895273c,14,19),(0x2017ea85d08d5a0240f8,14,33),(0x17bdd9412af88eb1c55a,14,55),(0x3ee6e3c9857fa84364a,15,43),(0x2434e20e5603f9e2e900,16,16),(0x34f589312759ddc5eb6,16,43),(0x118e2ce8cf9aef9513fc,17,19),(0x1966c64d4acd2ef3056e,17,53),(0x13a264e2faf08e024f78,18,48),(0x2daffb5648b8f5d96a4a,18,57),(0xdc716b7aa36c9bf65b0,19,19),(0x1699a343551b964660de,19,52),(0x62b87920fa4a52cab10,19,53),(0x65786b8415ca0e184690,20,24),(0xb6309e8471056330abe,20,39),(0x76b81f6f20ae440a8ae,20,43),(0x42179c5e8d1c4eef7a4e,20,45),(0x7c69eb246ff7b754cda,20,54),(0x678d1443f2e5cce95ec,21,51),(0x5a843523d709f0b74680,22,51),(0x10d2687631e75219742c,24,39),(0xd54dbcc72b935d16850,25,29),(0x4e99c83ceb726c73412,26,43),(0x57f1ca4476498d5f9862,26,55),(0x597ef8adb42ea7dc448,26,57),(0xabf6a427e7bbe2f4818,27,29),(0x9cf11f8cb526f22a586,27,54),(0x441705d40c47e16b7226,27,57),(0x23f6dd29bead008d5670,28,57),(0x64cf47faaf11dd6f1cc8,29,30),(0x6ef7b84590bef2c5f20,29,31),(0xc4d1d534643dd2d40e8,29,33),(0x59388ac7799232e7f50,29,43),(0x3fa8e0e8f76946fa57a4,29,52),(0x1c532ce56ae1290d34e,30,43),(0x9a60c0254cdb51cb41ca,30,45),(0x26ac5820af005ae3803c,30,54),(0x19130386f3bfea4abec,31,43),(0x2c24a1d3e0bc7429bbd4,31,45),(0x18ca3d3bd7ad6ede1490,31,53),(0xb40a7c4099a138a884c,31,56),(0x168157659660b01c6d2a,31,57),(0x9e48093ae8802a2c73c,32,32),(0x62fde4acd9773048db4,32,36),(0x295c926fe0ecb51968,33,43),(0x39bf39cf007933beb41a,33,45),(0xbf129de69bfd06b15d0,33,49),(0x33e98f78fc5becbd4db2,33,53),(0x1bea6533be227586c528,33,57),(0x15ec15fe903ad74d3b0,35,40),(0x3f8fc21cea040d0ca86,35,42),(0xe302b181147d3833292,36,38),(0x481c475dae9726f86ea,36,41),(0x24290538882c23a3ce3,38,51),(0x7c53857be4cef88d7a7,38,54),(0x530d02ffcfb2291b347,38,57),(0x34afe344652fe0e4f4,40,43),(0x9376405c47a5f00cf06,40,44),(0x9d2ccd373e67b15db3a,40,57),(0x409b5f83b355215358,41,43),(0x1ae18d30144fc3f40fc,42,45),(0x5a759b8fe12be4fd24,42,51),(0x874c053e40410351941,42,57),(0x4e439fb876b0150821,43,43),(0x62f1bad1a58d160e22,43,56),(0x415bb77dd10c29e84d87,44,48),(0x268729d61bc92f7a875,50,53),(0x1abb1afec4a6b1604b07,51,54),(0x1c21a36a180130da54be,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2883 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2883

namespace W113Vega13.C08.N2885
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2885
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2885.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x346d855982be7e69e548,0x12011000011,[.raw 2 0x3df5ff5 8 0x133020139020b04]⟩,⟨2,0xb0adef5b1eca4d01998,0x21011000011,[.raw 2 0x3f75ff5 29 0x133025f355f31042b01b4222820021d0416021328112810040f01c817]⟩,⟨2,0xaf8872f5543ab342cd8,0x1010010001112,[.raw 2 0x1df7f57 11 0x13702192c012b012a1907]⟩,⟨2,0x170dc4a6977cc406a370,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x6b89df0a411c45692f7c,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13702012c02]⟩,⟨2,0x142e9c310365f2dae678,0x1102100111100,[.raw 2 0x17df55f 8 0x139020b04013302]⟩,⟨2,0x35037bc68a3311047c7c,0x1120100111100,[.raw 2 0x17df55f 29 0x5f355f31042b01b4222820021d0416021328112810040f01c817013302]⟩,⟨2,0x283c4d076944874b36a4,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013902]⟩,⟨2,0x1152b0cd92950dd91c70,0x110211000011,[.raw 2 0x35f5ff5 8 0x12f022404013902]⟩,⟨2,0x12819e33fd65dbbc73e4,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x12712fbb612f843cef0,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2885.length) := [(0x32243ab678e0f93847770,1,14),(0x937e14f5cfb09f497de8,1,17),(0x82332cce2a1f404a3fc8,1,21),(0xb69fbdc2f345cbb31efc,1,53),(0x10ad42bf6b102748b8ad8,15,36),(0xdf58c5bf0e86da4100f0,16,36),(0x1b08d3c7441262505590,16,43),(0xaa9c1bb4154d44069ba0,16,44),(0x19996e5a2a3db38f7848,16,54),(0x80fe7bd693d1b654de84,16,56),(0xf8173838c5a4185495cc,16,58),(0x17903a1df113a5113b50,18,35),(0x7b9c631c3a839ea2272,18,43),(0x6443fdbe30e0407e1e58,19,35),(0x15d8233c637c115d77e98,19,36),(0x22af18235128c8000bc8,19,56),(0x11f3c91beead439db3968,20,36),(0x18ba1d93b577d8bac0a0,20,51),(0x23f0a8a11288f3d6b298,20,56),(0xe5db9fe297a52ab37aa8,22,35),(0x167c18bcf46d9b28d0d30,22,36),(0x12408f70f06b8b42e1998,24,34),(0x8d474a790958f5b29a68,24,44),(0x4ab82e8770285be4ce54,24,56),(0x1e228b472e502e5372f98,25,34),(0xa68f1aa421a71d90fa,25,43),(0x900ff9b61ab5f196bbc8,25,55),(0x17e173078635a5b29948,29,30),(0x1670836ca124b81f82bb8,29,35),(0x2282f2b26a31ecc048088,29,36),(0x67285eb31ca4b38a708,29,43),(0xd724554e3e7db7e9a300,29,51),(0x75ec916b15887c763328,29,54),(0x4c8f6f8b1c73efd56258,29,56),(0xade515f06e0ff7932f38,29,58),(0x10ff15617ad5f77b33b18,30,34),(0xcab6b55cc341387802,30,43),(0x63ed07884c2d891dc73c,30,45),(0xa2a409b369cfbe79d0b4,30,53),(0x6c5d4cf7ee700b8f354,32,32),(0x4bfa2195554d2251b7d0,33,36),(0x3a7c3c9e31758807bc1c,33,45),(0x3b4f5799ec74ad94e7a8,34,44),(0xe099aafe6e769ff3f11c,34,48),(0x26d891c70ea994c0e53ac,34,54),(0x18b78b861d9d3e0424908,35,53),(0x5516e5c58c3bc5a982c,35,57),(0x7d14efb779c74939da0,36,41),(0x82f90e423b7829bcac97,39,39),(0x84cab2fa31f1c184f08,39,43),(0x1689de8a70da9adad9a8e,39,45),(0x23866286d387b53f59780,39,54),(0xc876a069429268bc6,40,43),(0xa89033025720e44b742,40,51),(0x2002eabb1c3a222fcba,41,44),(0x4ee700ff2e671a2284a,41,58),(0x1bceb9b825b1c0df5ae,43,43),(0x4cddef26f7a825c17ea,43,45),(0x1c1f47d25a9444f4ab13,43,51),(0x108fa2972b07fc40fd13,43,53),(0x1213834c88a34de78e20,43,56),(0x4205895ef0baa617b804,44,48),(0xb9cc95530693a4930cd0,44,51),(0x1c0bd1b83e1d05f6c2fca,44,53),(0xb56bca3e2a1d05cfe42a,48,51),(0xc935947f3546a18e6324,48,54),(0x1eef7df11a740007231d2,48,58),(0x4b983b91a7f3461e267e,49,56),(0x4995c9877420dabf177a,50,53),(0x1d7285cae0ce63f4fd1be,50,55),(0x18e44c83d5689cab4f80,50,56),(0xeabf75665aa3bd61c5dc,51,51),(0x10abfcb0bdba28a178e64,51,53),(0x105b2fc1c8a3dffd082d6,53,58),(0x28a22bf80f285060f6f,54,54),(0x17bd19f4ce3fdda81bd0b,55,55),(0x2bcfafdd33718509963a,55,56),(0xaf72d7bf4516b694937,56,56),(0x10807ec76a797cf0aa528,56,57),(0x3254af6841fab1ceaf2c,56,58)]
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
theorem conclusion : AffineWireTree.Solves t2885 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2885

namespace W113Vega13.C08.N2887
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2887
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2887.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,45033,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13702012c02]⟩,⟨2,0x527f0,0x12011000011,[.raw 2 0x3df5ff5 8 0x133020139020b04]⟩,⟨2,0x1bac3,0x1102100111100,[.raw 2 0x17df55f 8 0x139020b04013302]⟩,⟨2,0x22924,0x110210001111,[.raw 2 0x35f7f55 12 0x1360224020b020308013a02]⟩,⟨2,31,0x1120100111100,[.raw 2 0x17df55f 29 0x5f355f31042b01b4222820021d0416021328112810040f01c817013302]⟩,⟨2,0x1d587,0x1001010100112,[.raw 2 0x1f777d7 23 0x13202283b1935282c012b282428230a1f101d021c4613]⟩,⟨2,59486,0x1001201110000,[.raw 2 0x1f7d5ff 12 0x13a0201360224020b020308]⟩,⟨2,97715,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,84680,0x121101010001,[.raw 2 0x375ddfd 33 0x1963b1939193501c830072b072a0528462002841d46180a12321105a319012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2887.length) := [(2278,0,0),(2338,0,1),(2514,0,2),(3295,0,3),(4791,0,4),(2908,0,5),(2907,0,6),(2820,0,7),(2888,0,8),(2934,0,9),(3103,0,10),(2877,0,11),(2660,0,12),(1753,1,1),(3524,1,2),(3459,1,3),(2471,1,4),(3293,1,5),(3493,1,6),(3228,1,7),(3285,1,8),(3284,1,9),(3503,1,10),(0x2cca3b,1,11),(3208,1,12),(0x34b88,1,14),(0x13bca6,1,30),(0x2642ff,1,48),(0x12fa21,1,50),(0x3fd956,1,54),(0xc7e89,1,56),(0x430b07,1,58),(1773,2,2),(3307,2,3),(2435,2,4),(3286,2,5),(3431,2,6),(3210,2,7),(3325,2,8),(3273,2,9),(3387,2,10),(3479,2,11),(3408,2,12),(1340,3,3),(2842,3,4),(3298,3,5),(3158,3,6),(3141,3,7),(3273,3,8),(3242,3,9),(2816,3,10),(3178,3,11),(3827,3,12),(0x206906,3,36),(0x117d92,3,54),(0x94999,3,56),(2263,4,4),(3026,4,5),(2828,4,6),(2931,4,7),(2993,4,8),(3076,4,9),(2758,4,10),(2802,4,11),(3247,4,12),(1591,5,5),(3172,5,6),(3328,5,7),(3226,5,8),(3209,5,9),(3239,5,10),(3168,5,11),(3020,5,12),(1668,6,6),(3115,6,7),(3164,6,8),(3155,6,9),(3294,6,10),(3330,6,11),(3307,6,12),(1735,7,7),(3327,7,8),(3315,7,9),(3053,7,10),(3083,7,11),(3196,7,12),(1627,8,8),(3214,8,9),(3228,8,10),(3191,8,11),(3035,8,12),(1592,9,9),(3218,9,10),(3154,9,11),(3027,9,12),(1508,10,10),(3292,10,11),(3745,10,12),(1679,11,11),(3337,11,12),(0x18f2a4,11,31),(0x36b7e4,11,36),(40539,11,44),(0x35aae7,11,56),(1165,12,12),(33384,16,30),(0x7d46c,16,36),(31510,16,43),(0x3269b,16,56),(77053,16,59),(0x22a35,18,35),(4220,18,43),(0x3d2d5,19,35),(0x1cd54,20,35),(0xdabdb,22,35),(6878,22,43),(4151,23,43),(3899,25,43),(9668,26,43),(0x106548,29,35),(0x81ef6,29,36),(25805,29,43),(0x3ec92,29,51),(0x21db2,29,56),(0x69dec,30,34),(1723,31,43),(0x4cc54,31,54),(0x35dad,32,36),(26389,32,59),(0x1639b5,33,36),(0x5dcb9,33,56),(0x2014d4,34,35),(0xb02037,34,36),(0x12fbc7,34,45),(0x18cbeb,34,48),(0x2ccd56,34,54),(0x31429d,34,56),(0xdc7d0,34,59),(32094,35,42),(0x2126c2,35,54),(0xadce1,35,57),(25222,35,58),(0x15bfb2,35,59),(0x1ce991,36,45),(0x222e3a,36,53),(0x4d2c34,36,54),(0x2b5617,36,55),(0x4b03d,36,57),(981,40,43),(1421,43,43),(0x19d50,43,47),(15773,43,55),(17555,43,56),(0x2419f,44,48),(0x1aabb,44,53),(0x7ab40,45,45),(0x1d463d,45,51),(0x3fe0d,45,59),(0x127962,48,51),(0xbe03e,50,54),(14633,50,58),(0x117911,51,51),(0x3d54a0,51,53),(0x15648e,51,54),(0xd362b,54,54),(0x91c74,54,55),(0x3c6b1,54,56),(0x16b836,55,56),(0x128aa5,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1390,![11,19,18,-1,-3,-16,23,-40,-16,-16,20,25,10]),(30022,![1,-1,-2,0,-1,0,-2,1,0,0,1,4,0]),(561,![15,8,-2,-30,-13,6,-2,-2,6,6,-22,-3,40])]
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
theorem conclusion : AffineWireTree.Solves t2887 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2887

namespace W113Vega13.C08.N2888
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2888
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2888.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1190fbd4,0x12011000011,[.raw 2 0x3df5ff5 8 0x133020139020b04]⟩,⟨2,0x7b9d0f3,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13702012c02]⟩,⟨2,0x72f7d01,0x21011000011,[.raw 2 0x3f75ff5 29 0x133025f355f31042b01b4222820021d0416021328112810040f01c817]⟩,⟨2,0x20df6f0,0x2110010001111,[.raw 2 0x35f7f55 8 0x137020b04013a02]⟩,⟨2,0x120028d,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13902012f02]⟩,⟨2,0x5c42c75,0x1001201110000,[.raw 2 0x1f7d5ff 12 0x13a0201360224020b020308]⟩,⟨2,0x49e29b3,0x2001101110000,[.raw 2 0x3f5d5ff 8 0x13a020137020b04]⟩,⟨2,0x12aa726,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,0x3f8639e,0x110210001111,[.raw 2 0x35f7f55 12 0x1360224020b020308013a02]⟩,⟨2,0x37fa661,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x14851ea,0x1001201111000,[.raw 2 0x1f7d57f 12 0x13a02030401360224020b06]⟩,⟨2,0x3a52d84,0x121101010001,[.raw 2 0x375ddfd 23 0x323919353230022b012a01280a201e1d0a1b7d13012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2888.length) := [(0x52c7b,0,0),(0xa5af0,0,1),(0xa5b0c,0,2),(0xa5b20,0,3),(0xa591c,0,4),(0xa5a79,0,5),(0xa5a11,0,6),(0xa5af5,0,7),(0xa5b17,0,8),(0xa5ba7,0,9),(0xa5a2f,0,10),(0xa58c1,0,11),(0xa5afe,0,12),(0x52d83,1,1),(0xa5b18,1,2),(0xa59c8,1,3),(0xa5b24,1,4),(0xa59ff,1,5),(0xa5b43,1,6),(0xa5949,1,7),(0xa5a24,1,8),(0xa5a40,1,9),(0xa5a59,1,10),(0xa597b,1,11),(0xa5b22,1,12),(0xa8f3e09,1,48),(0xdc1edea,1,53),(0xe9a3fbca,1,54),(0x5db01456,1,56),(0x309f426e,1,58),(0x52dcf,2,2),(0xa59cc,2,3),(0xa5bf1,2,4),(0xa597d,2,5),(0xa5be7,2,6),(0xa587b,2,7),(0xa5979,2,8),(0xa5969,2,9),(0xa5afb,2,10),(0xa5a49,2,11),(0xa5a73,2,12),(0x52d49,3,3),(0xa5af7,3,4),(0xa5a83,3,5),(0xa59f3,3,6),(0xa5b17,3,7),(0xa5a27,3,8),(0xa59e5,3,9),(0xa5ab9,3,10),(0xa5bab,3,11),(0xa5975,3,12),(0x173e041e,3,48),(0x2ecb8513,3,54),(0x8364184d,3,56),(0x52c6e,4,4),(0xa5a3d,4,5),(0xa5af6,4,6),(0xa5a3f,4,7),(0xa5a24,4,8),(0xa59de,4,9),(0xa5b82,4,10),(0xa5c76,4,11),(0xa59ff,4,12),(0x52d7e,5,5),(0xa59ed,5,6),(0xa5b37,5,7),(0xa5ae1,5,8),(0xa5afe,5,9),(0xa59eb,5,10),(0xa5a3d,5,11),(0xa5abf,5,12),(0x52e28,6,6),(0xa58ae,6,7),(0xa59de,6,8),(0xa59e3,6,9),(0xa5b1e,6,10),(0xa5a48,6,11),(0xa5adc,6,12),(0x52e5a,7,7),(0xa5b42,7,8),(0xa5b2b,7,9),(0xa59e0,7,10),(0xa5a78,7,11),(0xa59b5,7,12),(0x52d3d,8,8),(0xa5a80,8,9),(0xa5a29,8,10),(0xa5b59,8,11),(0xa5a98,8,12),(0x52d40,9,9),(0xa59f6,9,10),(0xa5bbe,9,11),(0xa5aec,9,12),(0x52d9c,10,10),(0xa5a4c,10,11),(0xa597a,10,12),(0x52b06,11,11),(0xa59b4,11,12),(0x6c9a8161,11,56),(0x52e41,12,12),(0xa42d28,14,51),(0x1ff985a2,14,55),(0x226a857e,14,59),(0x762972,15,43),(0x8cd03a98,16,35),(0xf35958ef,16,36),(0xeebeb2,16,43),(0x7d751e98,16,54),(0x10e15b76,16,56),(0x9c10c91,17,51),(0x3a8a7fbd,17,59),(0x30d6a25,18,54),(0x81873f,19,56),(0x67bfa0,21,43),(0x4ca00d,23,43),(0x11e23e8c,25,54),(0x12eb18a,27,43),(0x5c782,28,43),(0x90a5712b,29,35),(0x7518af88,29,36),(0x39e21732,29,51),(0x18e87d98,29,56),(0x2066553,31,32),(0x28fe2eb9,31,53),(0x2ea6b93e,31,54),(0xb11c579,32,55),(0x105fa3bf,32,59),(0xd2c6b7,33,43),(0x1a3adfb3a,34,35),(0x1a862dfbe,34,36),(0x31c21d9f,34,51),(0xdafa5d88,34,56),(0x15084e7e2,35,44),(0x6d845394,35,51),(0x30e86031,35,54),(0x1f1162ad6,35,55),(0x2e7fdeb,36,43),(0x1de6b9dfa,36,44),(0x4b56f7ad,36,45),(0x42408a89,36,53),(0x25427ac32,36,55),(0x153da87f4,36,59),(0x33b55558,39,54),(0x2eaa55,41,43),(0x954524,42,51),(0x15a61e,43,43),(0x569617,43,49),(0x1165c4d,43,50),(0x516373b,43,54),(0x607ff447,44,54),(0x29ec6e3f,45,48),(0x97eda9a,45,50),(0x4973a043,45,58),(0xb758580,48,51),(0x2af58de6,48,59),(0xe2a01d,49,51),(0x256990b4,50,54),(0x732c90c,50,56),(0x58a238b3,51,53),(0x983f2bd9,51,54),(0x267325a4,51,58),(0x4412c43,53,55),(0x305d78e7,55,56),(0x10bddda2,55,59),(0x1041c9db,56,56),(0x36719ae3,56,57),(0x15e2cfdb,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xbbe7e,![7,-20,-35,10,-10,16,-35,40,15,15,-14,4,-8]),(0x1fd38e,![18,5,-2,-10,-12,2,0,2,-9,-13,3,40,1]),(0x12ec78,![16,12,-4,-20,-14,8,-1,-7,4,12,-24,-13,40])]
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
theorem conclusion : AffineWireTree.Solves t2888 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2888

namespace W113Vega13.C08.N2891
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2891
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2891.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x3ee57,0x21011000011,[.raw 2 0x3f75ff5 32 0x133022d3a14390a380a351431232d042b1e20121d2c113010080f040d018c1b]⟩,⟨2,0x400b9,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13702012c02]⟩,⟨2,50114,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,45730,0x1120100111100,[.raw 2 0x17df55f 32 0x2d3a14390a380a351431232d042b1e20121d2c113010080f040d018c1b013302]⟩,⟨2,27439,0x1110010001112,[.raw 2 0x15f7f57 12 0x137020b0401380134012c06]⟩,⟨2,7219,0x1100100111102,[.raw 2 0x17df55f 33 0xa3a0a3923384b3723322d2c052b6e240a2306122c11141001aa0b01871b013302]⟩,⟨2,0x20ad9,0x1121001010001,[.raw 2 0x177ddfd 31 0x6e3a0a395f35042b01b4230a20261d0213021228112c0e060d01d719012702]⟩,⟨2,70348,0x1001011010012,[.raw 2 0x1f75df7 12 0x1340201380137012c020b08]⟩,⟨2,0x237c5,0x1001000111012,[.raw 2 0x1f7f577 10 0x1390201300224020206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2891.length) := [(5003,0,0),(9385,0,1),(10248,0,2),(11009,0,3),(11327,0,4),(10597,0,5),(10477,0,6),(9753,0,7),(10544,0,8),(10502,0,9),(9581,0,10),(10334,0,11),(9712,0,12),(4572,1,1),(10242,1,2),(10472,1,3),(11221,1,4),(11107,1,5),(10641,1,6),(10086,1,7),(11021,1,8),(11043,1,9),(9556,1,10),(10638,1,11),(9975,1,12),(0x12b3a7,1,14),(0x26cd7,1,17),(0x11d0e7,1,31),(0x405cb8,1,36),(0x348a4,1,48),(0x525b3a,1,50),(0x2bd54,1,58),(4866,2,2),(10273,2,3),(11101,2,4),(10798,2,5),(11342,2,6),(9031,2,7),(10643,2,8),(10624,2,9),(9776,2,10),(10355,2,11),(10562,2,12),(5105,3,3),(10074,3,4),(10088,3,5),(9401,3,6),(11214,3,7),(10095,3,8),(10075,3,9),(10585,3,10),(9906,3,11),(10445,3,12),(0x162053,3,35),(0x1c9c40,3,45),(0x166213,3,58),(4878,4,4),(9469,4,5),(9751,4,6),(10597,4,7),(9635,4,8),(9601,4,9),(10963,4,10),(9551,4,11),(10156,4,12),(4894,5,5),(10079,5,6),(11040,5,7),(9960,5,8),(9954,5,9),(11097,5,10),(10786,5,11),(10671,5,12),(4891,6,6),(11082,6,7),(10228,6,8),(10258,6,9),(10901,6,10),(9779,6,11),(10154,6,12),(4827,7,7),(10628,7,8),(10646,7,9),(10040,7,10),(10801,7,11),(10552,7,12),(4949,8,8),(9880,8,9),(11302,8,10),(10684,8,11),(10278,8,12),(4949,9,9),(11342,9,10),(10693,9,11),(10307,9,12),(4453,10,10),(10331,10,11),(11050,10,12),(4332,11,11),(10651,11,12),(0xe2bce,11,24),(0x5f469,11,32),(0x4f85fd,11,35),(0x2270c8,11,36),(90263,11,45),(0x1b63c,11,48),(0x220fe2,11,52),(0x1d350,11,58),(4725,12,12),(55348,12,43),(5138,15,43),(0x336f2,16,35),(0x1ab230,16,36),(9713,16,43),(0x4d1d5,16,48),(43975,16,50),(0x2fba2,16,55),(17687,17,25),(0x80a24,17,36),(0x9731e,17,52),(2155,18,43),(44426,19,36),(7722,23,43),(0x644f7,24,35),(0x30f1e,24,36),(39764,24,48),(0x22e5e,24,50),(0x377a6,25,54),(25135,25,56),(62875,29,31),(28640,29,36),(0x6f844,29,48),(87873,29,52),(0x30c94,30,56),(27334,30,58),(1713,31,34),(10699,31,43),(77787,31,53),(0x415f5,31,58),(5588,32,44),(99,33,43),(0x68b7f,35,44),(0x102930,35,56),(0x163894,35,57),(0x1686ac,36,54),(16741,36,55),(0x7865c,36,56),(0x1db7eb,36,57),(0xa5179,36,58),(2669,41,43),(607,43,43),(54507,43,53),(26142,43,55),(15160,43,56),(24338,43,58),(0xcd9ea,44,45),(0xf8b57,44,58),(0x614db,48,54),(0x802e3,50,53),(0x4d26c,50,54),(0x23cc6b,50,58),(0x6e0b2,51,54),(0x3a2a5,52,54),(0xa7c1e,52,56),(0x151ab0,52,57),(0xc30ec,52,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(740,![6,-10,-40,40,-7,4,-30,31,-5,-5,0,5,5]),(592,![18,33,-27,4,-12,-4,21,-20,-1,-1,-10,-11,40]),(644,![9,-6,24,-8,11,-28,-3,32,8,8,-35,40,38]),(82316,![0,1,4,3,1,4,-3,-2,-3,-3,-1,0,3]),(644,![0,5,-7,12,6,-9,16,-14,-14,-14,17,40,-9]),(0x20c67,![3,4,3,-2,-3,-3,-3,3,-3,-3,4,-1,0]),(441,![30,35,26,-21,-34,-29,-27,29,-26,-26,40,-11,-2])]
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
theorem conclusion : AffineWireTree.Solves t2891 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2891

namespace W113Vega13.C08.N2893
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2893
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2893.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x4033ef4c78a1cca4cf6a,0x21011000011,[.raw 2 0x3f75ff5 29 0x133020a39053832353231022b5a221620021d16111610060f020e7319]⟩,⟨2,0xf37026b7caeb1063e40,0x1120100111100,[.raw 2 0x17df55f 29 0xa39053832353231022b5a221620021d16111610060f020e7319013302]⟩,⟨2,0x21e5927cd8905c7c822e,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13702012c02]⟩,⟨2,0xb97f3feab8c167ac5f0,0x1110010001112,[.raw 2 0x15f7f57 12 0x137020b0401380134012c06]⟩,⟨2,0x7fb866ed09f638e6c84,0x1000120111110,[.raw 2 0x1fdf557 23 0x193a1934142d012b2824101802140a101e014113013002]⟩,⟨2,0x4f177424b3e98274a0e,0x1100100111102,[.raw 2 0x17df55f 27 0x53b053a0a380a370532012b0a240412081106101e0b1e17013302]⟩,⟨2,0xc49707e402cff513e98,0x1001010011002,[.raw 2 0x1f77d7f 17 0x13b020f380a230421061e0613040e190d]⟩,⟨2,0x3e875020f5711ad0f4a,0x1001000111012,[.raw 2 0x1f7f577 10 0x1390201300224020206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2893.length) := [(0xcb9f4fbc1a65d72910e8,1,14),(0x913cfa3317c8593e2738,1,24),(0xb5fb668ac3a29748fda,1,43),(0x334c5faeaae8e622cccc,11,25),(0x1f6119e9be0eaed9a02c,11,30),(0x1bf5b9cd229e24ff571c,11,31),(0x47b0039c13f04018b31c,11,55),(0x796565e924059aa8ae2,13,58),(0x49455b26d2915e50b7e8,14,36),(0x1bc52cf7800632565cbc,14,50),(0x117a830ef6803f626b5e,14,55),(0x2a34cc0effe3685ab4d4,15,36),(0x5e06f1a68c046a2e3b8,15,58),(0x14be546ccc732f18abe4,16,16),(0xa7bdae3771167781c88,16,25),(0x2025bd0b904a5b93dcfc,16,30),(0x910d340266fd0718458,16,35),(0x4e8b2138843002c01cc,16,36),(0xba07ed964d4a0c655ea,16,43),(0x32d1fa945b9529c6c322,16,45),(0x179f5b5b7d494ebdbe88,16,50),(0x31464d70f66ba8009674,16,59),(0xad8e83e8292d90278014,17,35),(0xe50732b498a85f66910c,17,36),(0x73f7bac4c023b658a72,17,45),(0x7505f639a4850666712,17,50),(0x262273375fd05eedfca2,17,58),(0x2b7f4fce22ebedb1e6c,19,36),(0x69f671014b8a0e8f76,19,43),(0xb6954e690144ed12494,19,50),(0xd11d24e9ebc716f2c238,20,36),(0x15c98c9eb9ac82a08d48,22,36),(0x4a6a33df99f07308ef9c,24,34),(0x14ffed5f4cb57381a70,24,44),(0xb397cb8730a15f832aa,24,58),(0x3631d137bf9a3fe5013c,24,59),(0x29f28a18f19ec5a44ab0,25,54),(0x392a4aecdb0effdc0512,25,56),(0x3771207dc1d6807c2d7e,25,57),(0x3281fa195d2ccc6bc3d0,29,35),(0xed68d9db3c83e21e14c4,29,36),(0x2b3e9474dadda4308124,29,48),(0xffa33df1ef39a4535e8,29,51),(0x115b2eabe837ad7a78f8,29,54),(0xe49ef9c018a242ae71e,29,58),(0xb8a8c71f50e025708ca,29,59),(0x1163bbfef576fc790a1c4,30,34),(0x83fe88e78eb0cb1bd52,30,56),(0x2182fb9592af7327fe58,31,53),(0x131c702cf9259c2aabc,33,35),(0xbbb31b0c3545ca26aa8,34,43),(0x8bb4239fe61009726174,34,59),(0xd23e7085ec207f152c8,35,43),(0x1eb44e516fe2c79bef54c,35,53),(0x1d63ff416337e35ad346,35,56),(0x37169fed7c19cad6c72,36,42),(0x1fa0c43cd82cd7f0d036,36,43),(0x724ae5249c6e9c52a4d6,36,53),(0x43a5474dd077ca5b15e,38,59),(0x6f3e3a0db0fc7fe3dc,43,43),(0x4e1a890ec2068a333d5,43,53),(0x4c3c34f15802ed00f9a,43,56),(0x439daa09f69fea5e94b,43,57),(0x95238ba6127285e8ae,43,58),(0x1855fd95119be0b39159,44,45),(0x2374be754102f62f3f4f,44,51),(0x9edd8ec1475de1b0c96e,44,54),(0x3dbb3ccbbdc7bc6963e,44,59),(0xa2e0983167887ffe45e0,45,56),(0x45a90cb55dc0444f4747,45,57),(0x66cb7ba842b295fe8306,45,58),(0x1169ea9e784eb4299bfbb,47,54),(0x3753ac29fe1ed8a8d6cf,48,56),(0x634d3b03b9ff68033a0c,48,57),(0x866b34603cab517a9977,48,59),(0x1dd9de0566ec528a7138,49,50),(0x9f7e6337ac84c079316e,49,58),(0x32a818738af70b365823,50,50),(0xcfb3f3e47bf51a3b62e3,52,57),(0xdfe9d1e6ee506c1b5efd,53,58),(0x3f9ec6ca716f8d0a03e7,53,59),(0x5ea5a451ba526a1b804d,54,54),(0xb60c841abfcdec28c473,55,55),(0x313e3db88fbf6796cb54,59,59)]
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
theorem conclusion : AffineWireTree.Solves t2893 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2893

namespace W113Vega13.C08.N2895
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2895
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2895.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xba60248965f54bd20cec8,0x21011000011,[.raw 2 0x3f75ff5 29 0x133020a39053832353231022b5a221620021d16111610060f020e7319]⟩,⟨2,0x71e441680e7443362193a,0x1120100111100,[.raw 2 0x17df55f 29 0xa39053832353231022b5a221620021d16111610060f020e7319013302]⟩,⟨2,0x72d12d4e00051fd7f5a04,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13702012c02]⟩,⟨2,0x1c93b5eeed1ad48fef92a,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x5ee3ebab65ad770109db8,0x111021000001,[.raw 2 0x357dffd 23 0x13002193a1934142d012b2824101802140a101e014113]⟩,⟨2,0x1e717adbc49e8253c5196,0x1100100111102,[.raw 2 0x17df55f 23 0xa3c05380532012b0a240412081106100a0c1913013302]⟩,⟨2,0x1e8462b4c2e46a19992a,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xd59e6c48277efc5ac23a,0x121101010001,[.raw 2 0x375ddfd 34 0x2ac3802933602ac3502c530172b16280b2603d61d6e1b0a1801e6110dd617012d02]⟩,⟨2,0x864b8a73f7ed9b0637c0,0x1101210001,[.raw 2 0x3f5ddfd 12 0x1380134012c06012d020b04]⟩,⟨2,0x859e8c9c110a07903fe90,0x110010001112,[.raw 2 0x35f7f57 23 0x13c020a38053505340533021902180213021202110f13]⟩,⟨2,0x34f5003d9be293e6f9956,0x1001011010012,[.raw 2 0x1f75df7 25 0x13402233c05392838053505300a2c021c0612061106103215]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2895.length) := [(0x2487f97095a8eeccc42fc4,1,24),(0x49c4e5e9f5d6ea47a456,1,42),(0x22ac92ce5c0404da7840a,14,60),(0x2512cca4bf5769f0cc140,15,57),(0x16b3c0e9cc2bf28720ae8,16,16),(0x2b28c23c6629477272444,16,24),(0x1bf6aeed4aa73d3871d7a,16,43),(0x26261735563183e065882e,16,45),(0xcffd17de7108854f1ba5a,16,50),(0x4de0e2d7748c47b7d5bae,16,55),(0xbf400a6fce3579de30310,17,35),(0x5fff41844117ed5f186e,17,43),(0x12ff304e8068e740d9b164,17,45),(0xd44cc5e610cf1808c31e,17,58),(0xf068edc0a237a6e4f9ffc,17,59),(0x91655c583276df92ce826,17,60),(0xb71fad94fe39c44467d86,18,53),(0x4f1e3bf32fcdedd1c8f9c,19,52),(0xadc6142397041f7bb361e,19,59),(0x208920b2c042a4e7052f24,20,36),(0x6a80da17610f9f4fda8c2,20,60),(0xee1626f8439717e3d254c,22,36),(0xc432104a5f606a9c60726,22,60),(0x5a03ead63898f5c124c48,24,24),(0x15d6e8541f11077bc41fb8,24,34),(0x307a819121fc46d375986,24,39),(0x120fffb5f63e0b89b6e2,24,43),(0xff658475d6fb44fd2f304,24,44),(0x214febcc1539f012c7748,24,45),(0x1a84fa087068649498a78,25,29),(0x1d938e0881e73bbfc0908,25,34),(0x23e3fcfd059e83c2cb7c8,25,49),(0xe9d74ecc6a0c61b3ef7e6,25,54),(0x13bd037d1f82a1e8721dfc,25,56),(0x2229cb27f92517b6508446,25,57),(0x94750a33e837f86c8b87c,27,60),(0x2505cbae47f39a17e3a404,29,36),(0x2d2985e3fa88ce87c6608,29,52),(0x2c9327768fd95a9c4e12b4,30,34),(0x192ab60ea2755bd98fc60e,30,53),(0xf5e3978f1b1487ab31778,30,54),(0xd3e8cc6607e66cbdd60b2,30,56),(0x10a28bd60ba61996bb355c,31,34),(0x351a04da35c93dfe19870,31,57),(0xfd84da9d0fe6df254826,31,60),(0x907430427f8bfe1366dde,32,45),(0x3fe5cd7cd76c29386793e,32,53),(0x195553ba6ea1ef4b602b66,33,60),(0x9ec62877c4e5f848ab180,34,43),(0x833f0025a37f3d479418,35,43),(0x4b98c3ca2b022da2d93aea,35,53),(0x46871db8d232e0ee42ce0,36,38),(0x3d2e7ab3259f8203d266a,36,41),(0x2eac72c648bade64fd72e,36,43),(0x3e64ccf08f5b7d3c7af94,36,56),(0x1538dbf8cb1ba24091642,38,57),(0x274a8aa104fcb4a49ae9,41,57),(0x12254833032b92ff17ccf,42,57),(0x1362f28937aa56bf8fc9,43,43),(0x14750bfe484bf9a3c4c7e,43,45),(0x1c43aaaa7245c5699d567,43,50),(0x57fb4a4eb93141f45ab9c,43,53),(0xaa970a2935845f73b06b,43,56),(0x8d5bd9f1d35b8ed9543,43,57),(0x9656156c0c150ddd01d7c,44,44),(0x26ab6ac53b352be107f902,44,48),(0x1a1cc42e545ff2cc33247a,44,51),(0x5b1fba295e7f6ba468c4e,44,54),(0x599187efc97819d1983c,45,53),(0xcba8885a0383190821940,45,55),(0x82d0309000e1bbf5b7442,45,56),(0xb6226cd6b9433242ae8ca,48,51),(0x10a1fd1945599ca37fc74d,49,52),(0x468c88edcb8988f85efd97,51,54),(0x315fc7bc541c052a80fc,51,56),(0x3c0dcd9320f098ad94352,52,57),(0x1a01caccf38b579a767ea,53,56),(0x18d5c67c273e230e413184,53,58),(0x845b92a41b7c6c8090f7e,54,60),(0x24fd9ce3dc83b3d3bef89,58,59),(0x13fd6acbbad7606a75f7b1,59,59)]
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
theorem conclusion : AffineWireTree.Solves t2895 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2895

namespace W113Vega13.C08.N2896
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2896
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2896.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x156301d5,0x21011000011,[.raw 2 0x3f75ff5 29 0x133020a39053832353231022b5a221620021d16111610060f020e7319]⟩,⟨2,0x6116033,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13702012c02]⟩,⟨2,0x3c1c713,0x111021000001,[.raw 2 0x357dffd 27 0x13002053c193a053719340f2d012b05271e2410180c101e014117]⟩,⟨2,0x2642ac1,0x111012000001,[.raw 2 0x3577ffd 10 0x13002013c013a013706]⟩,⟨2,93304,0x1110010001112,[.raw 2 0x15f7f57 34 0x137020b0401b43c143a73387333553201be2c082b1a1f081b0c170413041102c519]⟩,⟨2,0x5de7b03,0x1120100111100,[.raw 2 0x17df55f 29 0xa39053832353231022b5a221620021d16111610060f020e7319013302]⟩,⟨2,0x1b70a93,0x2001101110000,[.raw 2 0x3f5d5ff 8 0x13c020137020b04]⟩,⟨2,0x696f137,0x110012001111,[.raw 2 0x35f7f55 10 0x13a0137013006013c02]⟩,⟨2,0x2180d3b,0x110210001111,[.raw 2 0x35f7f55 12 0x1360224020b020308013c02]⟩,⟨2,0xb942a1,0x1000120111110,[.raw 2 0x1fdf557 27 0x53c193a053719340f2d012b05271e2410180c101e014117013002]⟩,⟨2,0x87e00bc,0x1001000111012,[.raw 2 0x1f7f577 10 0x1390201300224020206]⟩,⟨2,0x834247,0x1001011010012,[.raw 2 0x1f75df7 10 0x134020138020b020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2896.length) := [(0x67861,0,0),(0xceee3,0,1),(0xceeca,0,2),(0xcf052,0,3),(0xcf03e,0,4),(0xceeac,0,5),(0xcef92,0,6),(0xcf148,0,7),(0xcf065,0,8),(0xcf163,0,9),(0xcefda,0,10),(0xcf0a7,0,11),(0xcef6a,0,12),(0x67649,1,1),(0xced7e,1,2),(0xcf270,1,3),(0xcf02a,1,4),(0xcedb7,1,5),(0xcf0bb,1,6),(0xcf20a,1,7),(0xcefe0,1,8),(0xcf2d7,1,9),(0xcf0e5,1,10),(0xcee05,1,11),(0xceed2,1,12),(0x1deb8725,1,24),(0x2394c51e,1,50),(0x40b7a384,1,55),(0x831082bd,1,56),(0x675c7,2,2),(0xcf1b8,2,3),(0xcf0aa,2,4),(0xced0f,2,5),(0xcf09a,2,6),(0xcf33e,2,7),(0xcf21a,2,8),(0xcf36f,2,9),(0xcef96,2,10),(0xcedb8,2,11),(0xcf024,2,12),(0x675f4,3,3),(0xcf080,3,4),(0xcf18d,3,5),(0xcef2c,3,6),(0xcef94,3,7),(0xcf1ce,3,8),(0xcee65,3,9),(0xcecf8,3,10),(0xcf04a,3,11),(0xcf424,3,12),(0x17237f3,3,43),(0x32bbac5,3,53),(0x6784c,4,4),(0xcf120,4,5),(0xcf0a4,4,6),(0xcee7e,4,7),(0xceed5,4,8),(0xcefd9,4,9),(0xcef8a,4,10),(0xceebd,4,11),(0xcefae,4,12),(0x676d7,5,5),(0xcf102,5,6),(0xcf1b9,5,7),(0xcf193,5,8),(0xcf0c1,5,9),(0xcef09,5,10),(0xceaa3,5,11),(0xcf49b,5,12),(0x677b1,6,6),(0xcf13e,6,7),(0xcef69,6,8),(0xcf1ab,6,9),(0xcef02,6,10),(0xcf16b,6,11),(0xcec96,6,12),(0x67565,7,7),(0xced80,7,8),(0xcebab,7,9),(0xcf2e6,7,10),(0xcf2f2,7,11),(0xcef6e,7,12),(0x2942e43,7,43),(0x676dc,8,8),(0xced56,8,9),(0xcf2b2,8,10),(0xcf066,8,11),(0xcee82,8,12),(0x67618,9,9),(0xcf195,9,10),(0xcf33c,9,11),(0xcefc1,9,12),(0x676f8,10,10),(0xcf1c8,10,11),(0xcf16c,10,12),(0x67846,11,11),(0xcee32,11,12),(0x40be51b9,11,16),(0x1011c16e,11,30),(0xd112af6,11,36),(0xc003e9c,11,43),(0xfcf29748,11,45),(0x50c4ba75,11,48),(0xae38ca01,11,52),(0x19db7081,11,53),(0x4c3cc5f5,11,59),(0x362c1faa,11,60),(0x6751e,12,12),(0x1705f15,15,43),(0x73ebfde,16,24),(0x27329ff1,16,35),(0x320c77,16,43),(0x1a94c077,16,48),(0x79103f,16,50),(0x79d2469,16,52),(0x41dd21c1,16,55),(0x2b02ea1c,16,58),(0x5a4977,17,43),(0x4f4e60,18,43),(0xc432ce,24,43),(0x2c1c9441,24,45),(0x4356761,24,47),(0x2787e76,24,51),(0x1e35350,24,57),(0x1fd3c0,26,43),(0x2e1f9c2,29,55),(0x7d244a,31,43),(0x1ebf6f0ce,34,36),(0x3636d2d,34,58),(0x1961a42,35,43),(0x1166a7c78,35,53),(0x62d0f539,35,54),(0x9e2574bb,35,56),(0x94d641ca,35,57),(0x363fb45,36,43),(0x402b0f08,36,49),(0x1efac192a,36,53),(0x164a3a292,36,54),(0x51b850a8,36,56),(0x450ed34c,36,57),(0x6219274c,36,60),(0x20d9d3f,43,55),(0x3da5608,44,55),(0x95c2045,44,57),(0x22370155,45,54),(0x7050600,45,56),(0x1e64efbb,45,57),(0x15b95a36,48,53),(0x4a553506,48,54),(0x41096905,48,57),(0x58a50fe,48,58),(0x45ed2e77,51,54),(0x27e28917,52,53),(0x5be521c0,52,54),(0x31872848,52,56),(0x7f0485dc,52,57),(0xbf379a6,53,55),(0x2b5bc962,53,58),(0x269d0b31,54,58),(0x523e8a8,55,60),(0x5517801,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2485f,![2,19,32,-29,2,1,36,-40,-19,-22,-5,9,32]),(0x149c20b,![1,0,1,0,0,-4,0,2,-1,-1,2,3,0]),(0x181afc,![1,-12,6,-7,-4,16,-40,34,11,19,-16,-3,-17]),(0x2009d2,![10,28,-6,-40,-5,-3,15,-2,24,12,-21,6,1]),(0x1720d0,![30,32,27,-5,-26,-40,-15,26,-16,-16,29,1,-11]),(0x99999,![1,23,24,-5,2,40,-15,-23,-9,-25,-3,18,-11]),(0x1ae09,![4,-11,8,26,-12,11,4,-23,-25,-5,29,-5,-40]),(0xb8a6f,![8,-16,-15,15,-10,-4,-40,34,17,8,8,-1,-16]),(0x21d2cd,![13,3,-3,-15,-10,-40,20,9,-3,16,13,26,-15])]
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
theorem conclusion : AffineWireTree.Solves t2896 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2896

namespace W113Vega13.C08.N2897
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2897
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2897.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2ef31,0x21011000011,[.raw 2 0x3f75ff5 33 0x1330205385a355531052d042b01aa222420041d04162a112810040f020d01c31b]⟩,⟨2,0x2c606,0x1010010001112,[.raw 2 0x1df7f57 11 0x13702192c012b012a1907]⟩,⟨2,0x2fa80,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13702012c02]⟩,⟨2,0x1a440,0x110121001100,[.raw 2 0x35ddf5f 12 0x1390137012c060134022204]⟩,⟨2,82493,0x121101010001,[.raw 2 0x375ddfd 34 0x2ac3802933602ac3502c530172b16280b2603d61d6e1b0a1801e6110dd617012d02]⟩,⟨2,11180,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,32615,0x1120100111100,[.raw 2 0x17df55f 33 0x5385a355531052d042b01aa222420041d04162a112810040f020d01c31b013302]⟩,⟨2,20618,0x1001020110011,[.raw 2 0x1f7f5f5 12 0x13402220401390137012c06]⟩,⟨2,0x2b06f,0x1001021010011,[.raw 2 0x1f7ddf5 12 0x1340201390137012c022208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2897.length) := [(5301,0,0),(9608,0,1),(9241,0,2),(10068,0,3),(9622,0,4),(9536,0,5),(9131,0,6),(10334,0,7),(10119,0,8),(9960,0,9),(9291,0,10),(10148,0,11),(9803,0,12),(0x1f62f3,1,1),(9966,1,2),(9754,1,3),(9734,1,4),(9721,1,5),(9765,1,6),(9684,1,7),(9819,1,8),(9653,1,9),(9829,1,10),(9779,1,11),(9676,1,12),(0xd25c7,1,14),(0x117bd5,1,17),(0xcafe2,1,19),(0x53b50,1,29),(65216,1,35),(25853,1,43),(0x2c44f0,1,46),(0xa5a73,1,53),(0x1dfeb2,1,56),(4499,2,2),(9099,2,3),(9855,2,4),(10569,2,5),(10879,2,6),(9135,2,7),(8615,2,8),(9971,2,9),(10142,2,10),(8841,2,11),(10198,2,12),(4898,3,3),(9316,3,4),(10058,3,5),(9626,3,6),(9994,3,7),(9868,3,8),(9818,3,9),(9737,3,10),(9844,3,11),(9779,3,12),(31087,3,43),(0x1db7af,3,45),(0x2d3f0,3,48),(0xf7b99,3,51),(0x42551,3,53),(0x46ba1a,3,54),(0x507ad,3,57),(5085,4,4),(10048,4,5),(10103,4,6),(9022,4,7),(9427,4,8),(9204,4,9),(10165,4,10),(9348,4,11),(9311,4,12),(4520,5,5),(9552,5,6),(10002,5,7),(9945,5,8),(10006,5,9),(9424,5,10),(10007,5,11),(9935,5,12),(4932,6,6),(9178,6,7),(9882,6,8),(9168,6,9),(10155,6,10),(9710,6,11),(9229,6,12),(5118,7,7),(10360,7,8),(9630,7,9),(9717,7,10),(10194,7,11),(9527,7,12),(4700,8,8),(10630,8,9),(9300,8,10),(9675,8,11),(10583,8,12),(4414,9,9),(10237,9,10),(10192,9,11),(8735,9,12),(0x100a81,9,52),(4764,10,10),(9529,10,11),(10308,10,12),(4896,11,11),(10143,11,12),(0x6de72,11,16),(0x5119c,11,45),(0x894d1,11,48),(0x94f9b,11,51),(0x133de8,11,55),(4352,12,12),(78475,12,43),(91536,16,16),(0x73fc1,16,34),(0x97f85,16,50),(0x6b3e5,16,54),(0x93e3d,16,55),(37176,17,51),(0x2b4d5,17,52),(0x1c9c4,18,51),(53614,18,52),(0x51453,19,51),(0x1919b,19,52),(8968,24,24),(20518,25,44),(0x1d035,29,35),(35563,29,43),(0x47d67,29,45),(0x1ea82,29,51),(17396,29,52),(0xdc667,29,57),(0xc635e,31,53),(0x193c79,34,36),(0x3b8a2,34,43),(0x4ef549,34,44),(0x28f59,34,48),(0x1adbfc,34,57),(0x7406d,35,36),(60877,35,43),(0xe58fb,36,45),(70507,36,54),(40,43,43),(19015,43,46),(79863,43,49),(74643,43,52),(39060,43,53),(65390,43,55),(0x3c4f2,44,46),(0x8474f,44,48),(0x53025,44,51),(0x567c1,44,52),(0x2e56ed,44,53),(0x1f7626,44,54),(0xe67db,45,54),(0x9f47b,45,55),(0x5f683,47,50),(0x571b7,47,56),(0xac97b,50,53),(0x13668a,50,54),(0x2b711b,51,54),(0x1b2a7,51,56),(0x53508,52,54),(0x5b1bb,54,57),(0x262f1,55,55),(0x5c9e1,55,57),(3806,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(328,![40,-5,-37,20,-30,-1,-34,39,28,13,-19,26,4]),(734,![8,2,-38,-16,-22,40,8,-15,-4,-22,24,-11,-18]),(938,![0,5,-34,-5,5,6,24,9,-34,38,-15,-18,40]),(17257,![2,0,1,-1,-2,-3,2,1,-3,3,2,1,-4])]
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
theorem conclusion : AffineWireTree.Solves t2897 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2897

namespace W113Vega13.C08.N2900
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2900
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2900.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x4706c6e00fc74dccbf4268,0x11012000011,[.raw 2 0x3d77ff5 32 0x1330203c239193503db2d152b012a0784240a20141f141904ce11141007e817]⟩,⟨2,0x463938c6567ee29722c770,0x11021000011,[.raw 2 0x3d7dff5 23 0x133025039032b021f021a2018021320111e10040f5513]⟩,⟨2,0xb4431a4c4ad09e07a553a6,0x120101010001,[.raw 2 0x37dddfd 34 0x233928385037373669350f330a2d052b022a46241e220420019b190131012d012c06]⟩,⟨2,0x30a5b6dee3bb51e5937564,0x10210001111,[.raw 2 0x3df7f55 12 0x13602240203060137020c04]⟩,⟨2,0x11f87a9659c0587012c99f4,0x110021000011,[.raw 2 0x35fdff5 26 0x13902012a01290128032614210a1f1e1a66180a140a13029815]⟩,⟨2,0x2c2ca44895662e80e9dfe6,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x3fbe5b2d308b658a9ff4fc,0x11020000111,[.raw 2 0x3d7ffd5 29 0x136025a391935142d142c012b2824021e0a191c180a1212110a104619]⟩,⟨2,0x4fc111b5020f92700836d0,0x10010201111,[.raw 2 0x3df7f55 32 0x23392838143605332832192d032b5a276e230a22041678030196190137020c04]⟩,⟨2,0x58e3afe7f4276924f7f53a,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013702]⟩,⟨2,0x8b905e21e1d505a2d898ac,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x8d805d4e7acfefb020842,0x121101010001,[.raw 2 0x375ddfd 30 0x64384b374b3501af300f2b042a0128052601821d4614281103f417012d02]⟩,⟨2,0x835e60dcc22b75defa3a,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,0x2d5a07d0db0ecfa89f1692,0x101101210000,[.raw 2 0x375ddff 23 0x1370202932d082b032a281f28160a1528120a1002ac11]⟩,⟨2,0x4a8b47d2e66607ddeb7f4a,0x110101001102,[.raw 2 0x35ddf5f 8 0x138020134022204]⟩,⟨2,0x5e46fa9fbbbccdee69e88e,0x1001010101112,[.raw 2 0x1f77757 32 0x132020304233928385037373669350f330a2d052b022a46241e220420019b19]⟩,⟨2,0x15a88c20a1ed57d967e820,0x1001120111100,[.raw 2 0x1f5f55f 26 0x12a01290128032614210a1f1e1a66180a140a13029815013902]⟩,⟨2,0x1d93dc3ab7835d0aa63172,0x1010010021101,[.raw 2 0x1df7f5d 29 0x14380a3628351430412d042b041f021a16180e0e0a034b170137020104]⟩,⟨2,0x14b4554afaf3a7708f53ee,0x1010120101,[.raw 2 0x3f777dd 31 0x233905381e37373632321430042b3c230a20081e22180a1169190135020104]⟩,⟨2,0x132e7497ce69f5b9f5930,0x1120100111100,[.raw 2 0x17df55f 29 0x5f355f31042b01b4222820021d0416021328112810040f01c817013302]⟩,⟨2,0x424263ddc5b58ae39e5c0,0x1020010101110,[.raw 2 0x1ff7757 30 0x12d0264384b374b3501af300f2b042a0128052601821d4614281103f417]⟩,⟨2,0xe26063146ea6e1c5e480,0x110101011002,[.raw 2 0x35ddd7f 28 0x323964387d35322c072b022832270a1f141d0a1c640302ac17013202]⟩,⟨2,0x7874e54220287b911cf06,0x1001010110012,[.raw 2 0x1f775f7 8 0x134022204013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2900.length) := [(0xcfcbd5a32b28efb9389c64,1,14),(0x9da4d27262f4bdc546c424,1,42),(0x42cc4a28fc186900a33356,3,40),(0x15fa25c43799fed6345b20,13,43),(0x7feffea210c766c22d98a,13,50),(0x490b08a031fb874680aca8,13,56),(0xc617dfef205b9efb272c3e,13,57),(0x1e30ba1502c7f2a1f91560,14,14),(0x7ad96e1194be9884d93d4,14,16),(0xc01f81f53fc2db803d8f0,14,33),(0x104f9d64057ac7fb79ec7c,15,43),(0x7d7efc11e645e39936ed50,16,16),(0x20b2687d6fd167d9670094,16,31),(0x44bc3fdda325d2f078e0d8,16,33),(0x19175ed9ad329bc1df206e,16,43),(0x7920a746e6533f12a79988,17,19),(0x89a6882a8dcfabd5cfb90,18,18),(0x157b2aa23a3eb8ffe454970,18,35),(0xe931d8c0d31d5794c9b4a4,18,48),(0x93e34d259590d1353ef73a,19,52),(0x1fcf2f0fe38f9251520437c,20,24),(0x2262f3ef3b31db018e8a12,20,43),(0x339c8c507e0bac5b9120aba,20,45),(0x9d70dedd9b4fc638d233fe,21,54),(0x147df98a842199daabec50,22,22),(0xd9c21554a09fe6c8ca6e8,22,43),(0x1798c459e915082a8e7188a,22,45),(0xe6fc24409a7359aaa8809a,22,46),(0x8cf9009c57adf482999ed2,22,48),(0x733bdc46c7bc322feee168,22,49),(0x2663f2657e7b8fa983e324,23,34),(0x28f4ca49ce4668f6dec646,23,53),(0x109ffc269aa602c3e807cc,24,43),(0x3b8fe9715b2f5971f86e54,25,29),(0xccb2ab87a0f8bf6a3e528,25,43),(0x51c8e507cbfb08a6389d2,26,43),(0xbf099f3090b1710ed787a,26,49),(0x21fca31a395e48abe870490,26,57),(0xa5fe8399b67117a1e666d8,27,57),(0xd26e984a354c0dac6898b8,28,57),(0x49b06f2b5ddbe176ac4f4c,29,31),(0x256c9688a561ac3604ee590,29,36),(0x139e63071d6de6be44e4ba2,29,52),(0x4b79d13486f3de94eeb570,30,53),(0x1722e08739e9482a47b0f80,30,54),(0xa73bc072d77130d08e07a,31,43),(0x199953c461c66bb76d2f5c0,31,45),(0xfbf8b9281806c9646db730,31,53),(0x15f7434539fe0d96ed9a948,31,54),(0x6490630b64ee08f66b0ac0,33,33),(0x13248acb87031ef34fc91c0,33,45),(0x163df7531738a6342db2e80,33,53),(0x3135c8a9e678df8a37e1d0,33,54),(0x16ec6ce568e8c212554998c,33,57),(0x4ccd2dca2cf1bc29ef38b2,36,38),(0x1a895fe41cbdc0f75ae22,38,57),(0x117e1c2185cc4c5774e65,40,45),(0xab1737c60baa4063cd1b2,40,51),(0x285833c54f9cb259fc00d7,40,57),(0x2afe7a3f2fad2540bd3,41,43),(0x1ba97b2967668af64a084,41,45),(0xf1f368b898746c83c2746,41,57),(0x1c66c4be70c02552d8f249,42,45),(0x1dcc88df65f2539ec360da,42,53),(0x473a8c77e032ae04617ab,42,55),(0x41be92f444192b7fd3b325,42,57),(0x334b4e1ec7fe88f2f68a0,43,43),(0x10002715b717f8fdd315e6,43,54),(0x8d6e8d3e3817b577804db1,51,51),(0x1dd7ef2d304dd84268f20a9,55,56)]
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
theorem conclusion : AffineWireTree.Solves t2900 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2900

namespace W113Vega13.C08.N2902
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2902
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2902.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x247a7a2a46e49d98c004,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013702]⟩,⟨2,0xbff2bdbe026578e40c,0x1010210001111,[.raw 2 0x1df7f55 10 0x1310224020306013702]⟩,⟨2,0x20f4aa83f16f0d5b25be,0x10210001111,[.raw 2 0x3df7f55 14 0x136022402030601370135013206]⟩,⟨2,0x174ddcac2db883d2ac56,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x13574a0f8e9dbfc8100e,0x12011000011,[.raw 2 0x3df5ff5 8 0x133020139020b04]⟩,⟨2,0xe90abf4d49705e2c006,0x1102100111100,[.raw 2 0x17df55f 8 0x139020b04013302]⟩,⟨2,0x29dc34b2185ed5eab94,0x10210000111,[.raw 2 0x3df7fd5 12 0x13602240401350132012c06]⟩,⟨2,0xc2f8bc3d4a3b493fd7a,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0x243a34bf79b6db6a97cc,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13902012f02]⟩,⟨2,0x8169c96fccfa19998c2,0x121101010001,[.raw 2 0x375ddfd 29 0x64396438193719357d30092b042a0328072601961d0a1403f417012d02]⟩,⟨2,0x3ca97c6960b548b8d4de,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xe066d5adbc75caddf3c,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013902]⟩,⟨2,0x1b2dc4c92237911ad008,0x1120100111100,[.raw 2 0x17df55f 29 0x5f355f31042b01b4222820021d0416021328112810040f01c817013302]⟩,⟨2,0x2c2927ab465582d6790,0x110101001102,[.raw 2 0x35ddf5f 8 0x138020134022204]⟩,⟨2,0x3ff057222bfc64ac0a4,0x110211000011,[.raw 2 0x35f5ff5 8 0x12f022404013902]⟩,⟨2,0xa2e0364a4d093a39ef6,0x1001010110012,[.raw 2 0x1f775f7 8 0x134022204013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2902.length) := [(0x1b665c23f1bff483dc4a8,1,14),(0x79d8cbda3f3599f4b8,1,42),(0x13d3dafe2c34c3785688,3,24),(0x1789e44aedaeb1c7b97e,3,38),(0x391a22134db960663718,3,48),(0x585976a210c33777f1c,13,43),(0x7507fdd58d812ca56c8,14,29),(0x3addd19acb7f66f11d60,14,53),(0x57d11be6d30e2d2cbafc,14,54),(0x14c043ec8559a24178b0,14,56),(0x981e71ca2fb6e669d18c,15,36),(0x2df3bb387561b88526a0,16,16),(0x32c916966c25d6877f24,16,31),(0x13a628db342fc02339c6,16,43),(0x278994fd58c0939e5594,16,48),(0xa8bae2c8e757adf26e0c,16,52),(0x6505e679c440c28a4e58,16,58),(0x375af206244ae8ccf060,17,57),(0x789d8be7d16a40553e2,18,43),(0x179d7bda580a4369568,18,48),(0x23e0393d5784e6c18fda,18,52),(0xebce76f888eb2974a14,20,36),(0x362f684e385259d6f164,20,52),(0x1b5a33086711b84139940,20,58),(0x290a56847d9a64af840,22,43),(0x133f870e14849ef6c4ac,22,45),(0x1e6efcf94891f683474a,22,46),(0x25e5b1864e2ccb39132a,22,52),(0x3a9957d83ed0c6bf192,22,53),(0x2d66cefac6adc9207c4,24,24),(0x39043299947313f03ccc,24,36),(0x5ab84bbf712812175ce,24,56),(0x321db02c6e2020a93c30,24,57),(0x3d0b7a779d28c1e9b8,25,43),(0x36ee2dff96281c6df4e8,26,36),(0x71ca8e095cf92d9806a,26,43),(0x65ca8aea4adf39836ee6,26,53),(0x17513c6305e703503780,27,36),(0xe3885d96dd36ca1aed4,27,53),(0x3fc9dc1964af72e656c4,28,53),(0x10038f1def6d398f23984,29,36),(0x17ecc5120546dd66d82,29,43),(0x71810572f0b276d136a,29,48),(0x1a4b8eef35eecc492ce2,29,51),(0x1edf4e613a655f00cdd0,29,52),(0xcbe0cf5bc3f812b116a,29,53),(0x69dfd0963d6da1fd1856,29,58),(0x1ee16882799166eeb86,31,43),(0x9fd88bb91b09cede9b2,31,53),(0x16c376eb55b01da0c6c0,31,54),(0x1c9c9d5d429006caff12,31,58),(0xa2d8e8b9b9d2441369d0,33,36),(0x10b4b5d0462d378a1eca,33,53),(0x13f65234f37a221e4da,36,38),(0x116ac8e4fe72eeb18bc,36,41),(0xea4a531f5ad130c2a2,36,42),(0xca664ff82201ba928,40,43),(0x422cea4de4dc48938fe,40,58),(0x391da8005776c8b1eb9,41,58),(0xdd990d2fe510f9a2e2,43,43),(0x129d3901fefef5b50d32,43,47),(0x261b18abbf9ae999e3e8,43,51),(0x13ae2199d96e45f12539,43,58),(0x552156fdc5b48f18b152,44,55),(0x12ccc04cbc6496f1ad4b8,45,49),(0x5066063375597816ee0f,46,46),(0x8786a5eed065c567324,46,49),(0x513824ba6dc5e48d747d,46,50),(0x5f51d20cb40e6d8c400a,47,47),(0x12c1e56680b6ce3446041,47,48),(0x8ae5962af0a6bd3f2ec,49,56),(0x5f01b50a3f777088bc55,50,50),(0x1855328d36389e2a1ed7,50,57),(0xec4a441650bec31953f2,51,51),(0x8327ebef8c3154dc7af1,52,57),(0x1ee8ce92eea9a7ec2572,54,56)]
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
theorem conclusion : AffineWireTree.Solves t2902 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2902

namespace W113Vega13.C08.N2903
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2903
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2903.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2437f,0x12011000011,[.raw 2 0x3df5ff5 8 0x133020139020b04]⟩,⟨2,39936,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013902]⟩,⟨2,75290,0x1102100111100,[.raw 2 0x17df55f 8 0x139020b04013302]⟩,⟨2,49708,0x1120100111100,[.raw 2 0x17df55f 29 0x5f355f31042b01b4222820021d0416021328112810040f01c817013302]⟩,⟨2,0x1870a,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013702]⟩,⟨2,86532,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,32492,0x1012010001111,[.raw 2 0x1df7f55 8 0x131020304013702]⟩,⟨2,16199,0x1010012001111,[.raw 2 0x1df7f55 10 0x1380134012d06013702]⟩,⟨2,74772,0x101102110000,[.raw 2 0x375f5ff 10 0x1370201380134012d06]⟩,⟨2,17873,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13902012f02]⟩,⟨2,0x18efd,0x1101201010001,[.raw 2 0x177ddfd 6 0x13a02012702]⟩,⟨2,0x24c29,0x1101001210001,[.raw 2 0x177ddfd 8 0x13a022304012702]⟩,⟨2,69965,0x110101001102,[.raw 2 0x35ddf5f 8 0x138020134022204]⟩,⟨2,16158,0x2101101010001,[.raw 2 0x375ddfd 6 0x13a02012d02]⟩,⟨2,19907,0x1001010110012,[.raw 2 0x1f775f7 8 0x134022204013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2903.length) := [(6180,0,0),(12308,0,1),(13244,0,2),(13525,0,3),(13218,0,4),(13285,0,5),(12115,0,6),(12915,0,7),(12708,0,8),(13127,0,9),(12448,0,10),(12524,0,11),(12833,0,12),(6845,1,1),(12384,1,2),(12539,1,3),(13478,1,4),(12789,1,5),(13548,1,6),(12300,1,7),(12665,1,8),(12083,1,9),(13165,1,10),(13427,1,11),(12594,1,12),(0x1ac17,1,24),(0x7d787,1,32),(0x31b9cc,1,36),(0x2f03c6,1,45),(0x188f7f,1,48),(0x2d12e2,1,52),(0x3aa39,1,54),(0x11a124,1,56),(6906,2,2),(13207,2,3),(12616,2,4),(12377,2,5),(12621,2,6),(12401,2,7),(13157,2,8),(11476,2,9),(13342,2,10),(13424,2,11),(12771,2,12),(6232,3,3),(12161,3,4),(12514,3,5),(12516,3,6),(13088,3,7),(13100,3,8),(12861,3,9),(12789,3,10),(13143,3,11),(12366,3,12),(0x5a9d4,3,24),(0x5a1ad,3,45),(0x44624,3,48),(0x15da9b,3,52),(0x113cfb,3,53),(0x35134,3,54),(0x191b8d,3,55),(6128,4,4),(12469,4,5),(13297,4,6),(12933,4,7),(12808,4,8),(12363,4,9),(13352,4,10),(13048,4,11),(12737,4,12),(6326,5,5),(13200,5,6),(12984,5,7),(12634,5,8),(13173,5,9),(12629,5,10),(13233,5,11),(12982,5,12),(6584,6,6),(12528,6,7),(12553,6,8),(13298,6,9),(12667,6,10),(11851,6,11),(12862,6,12),(6571,7,7),(12708,7,8),(13235,7,9),(12399,7,10),(13065,7,11),(12932,7,12),(6582,8,8),(12598,8,9),(12953,8,10),(12601,8,11),(12814,8,12),(5758,9,9),(13538,9,10),(12904,9,11),(13535,9,12),(6211,10,10),(12516,10,11),(12445,10,12),(6050,11,11),(12783,11,12),(0x2258ef,11,45),(6133,12,12),(32631,13,43),(7827,14,43),(95110,14,53),(10508,15,43),(0x1cf72,16,31),(0x1b579,16,36),(32012,16,43),(0x9ca72,16,45),(670,17,43),(30230,17,45),(12374,18,43),(10408,19,43),(22321,22,43),(0x3cec3,24,45),(43643,26,53),(18205,29,51),(0x1c075,31,45),(0xf8a67,31,53),(0x4c961,31,54),(0x1bb91c,34,36),(0xa9a22,34,51),(0x284844,34,52),(0x1c80a,34,56),(2698,35,43),(0x3d3412,35,51),(0x73c19,35,53),(0xede7c,36,44),(0x2dc6c8,36,54),(0x120859,36,55),(521,43,43),(17005,43,48),(13417,43,53),(45717,43,56),(0xc2d09,45,53),(0x3924ef,45,54),(0x11e868,45,57),(0x7b9fe,45,58),(0x53921,48,51),(0x35070,48,53),(0x47919,50,53),(0x64ace,51,51),(0xf7729,51,53),(0x2704b5,51,54),(0x8146d,51,58),(0x519e5,52,53),(0x12af88,52,54),(0x35b66,52,57),(0x196981,52,58),(0x32a9c,53,54),(0x56803,53,56),(0xba4dc,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(130,![12,2,39,-1,-5,-16,29,-40,-5,9,0,-24,32]),(1762,![17,12,4,0,-6,5,7,1,-25,-8,-10,40,13]),(382,![13,-40,-32,10,-15,19,4,18,-17,30,-17,-19,38]),(811,![10,-37,40,29,-7,-9,-33,3,15,4,-12,18,-6]),(52927,![2,0,1,1,-1,-1,2,-1,-1,2,-1,-1,4]),(1885,![19,0,9,7,-9,-11,15,-14,-12,15,-8,-7,40]),(636,![19,-1,-27,-13,-20,-4,23,6,-4,-40,25,22,10]),(252,![12,37,1,-35,-18,-1,0,9,-3,8,9,-40,-9]),(2493,![19,2,18,-22,-15,-24,9,-4,11,26,-12,40,-26])]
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
theorem conclusion : AffineWireTree.Solves t2903 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2903

namespace W113Vega13.C08.N2905
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2905
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2905.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xf234b1e,0x1012010001111,[.raw 2 0x1df7f55 8 0x131020304013702]⟩,⟨2,0x6c67a2f,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x8bc6855,0x21011000011,[.raw 2 0x3f75ff5 36 0x13302193807b6350784312a2b022a0dd6220386201e1d3216039a11039a101e0f0fb719]⟩,⟨2,0x8c0c8ca,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,0x2021aa,0x110101021101,[.raw 2 0x35ddf5d 23 0x5360a350f31012b08200a1f021c021206112313013802]⟩,⟨2,0x3830a10,0x121101010001,[.raw 2 0x375ddfd 23 0x193619351930012b012a0a20141d0a180a124b13012d02]⟩,⟨2,0x3d494bb,0x1120100111100,[.raw 2 0x17df55f 36 0x193807b6350784312a2b022a0dd6220386201e1d3216039a11039a101e0f0fb719013302]⟩,⟨2,0x8701bcb,0x1001010120010,[.raw 2 0x1f777f7 23 0x1380205360a350f31012b08200a1f021c021206112313]⟩,⟨2,0x44bf754,0x110121001101,[.raw 2 0x35ddf5d 30 0x233605355f30282d022b01aa2402201c1f0418061624113c036919013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2905.length) := [(0x3a8ba,0,0),(0x756b4,0,1),(0x75471,0,2),(0x756c7,0,3),(0x75372,0,4),(0x756e6,0,5),(0x75643,0,6),(0x757a2,0,7),(0x7588f,0,8),(0x75851,0,9),(0x7566f,0,10),(0x756ac,0,11),(0x754cb,0,12),(0x3ab8a,1,1),(0x75810,1,2),(0x75790,1,3),(0x757b9,1,4),(0x754d5,1,5),(0x7534d,1,6),(0x7562d,1,7),(0x7551d,1,8),(0x75547,1,9),(0x754d9,1,10),(0x758ea,1,11),(0x7562c,1,12),(0x19c7c9a4,1,45),(0xdf31479e,1,48),(0x16895574,1,52),(0x651c40ea,1,56),(0x3a9ad,2,2),(0x755ae,2,3),(0x75964,2,4),(0x75375,2,5),(0x752d2,2,6),(0x757fb,2,7),(0x75890,2,8),(0x75893,2,9),(0x75383,2,10),(0x758d8,2,11),(0x752da,2,12),(0x3a7bf,3,3),(0x75718,3,4),(0x7547f,3,5),(0x75a2c,3,6),(0x7544f,3,7),(0x75697,3,8),(0x75692,3,9),(0x754a9,3,10),(0x754fe,3,11),(0x75858,3,12),(0x220039b7,3,48),(0x7b5948d4,3,56),(0x3a9d6,4,4),(0x75666,4,5),(0x7563c,4,6),(0x7561d,4,7),(0x75649,4,8),(0x755f8,4,9),(0x75620,4,10),(0x758e5,4,11),(0x75810,4,12),(0x3ab0c,5,5),(0x756ea,5,6),(0x755ba,5,7),(0x7561c,5,8),(0x75650,5,9),(0x75638,5,10),(0x75349,5,11),(0x754ec,5,12),(0x3a94d,6,6),(0x75777,6,7),(0x7560f,6,8),(0x755e8,6,9),(0x75728,6,10),(0x75471,6,11),(0x751e7,6,12),(0x2d16cd98,6,53),(0x9679f0ec,6,54),(0x3aa3e,7,7),(0x75476,7,8),(0x754a3,7,9),(0x755d2,7,10),(0x755cd,7,11),(0x7584b,7,12),(0x3a9d8,8,8),(0x7538d,8,9),(0x7566e,8,10),(0x755f8,8,11),(0x75795,8,12),(0x3a9d5,9,9),(0x75670,9,10),(0x755dc,9,11),(0x757cc,9,12),(0x3ab27,10,10),(0x7538b,10,11),(0x754f3,10,12),(0x3ad42,11,11),(0x75744,11,12),(0x136cd8bc,11,36),(0x3a900,12,12),(0x44e12bb,12,52),(0x2ba3321,16,24),(0x1f713741,16,36),(0x18fdd118,16,45),(0x5c7de0e,17,36),(0x3ab2336b,17,45),(0x203c3e7d,17,56),(0x28be0531,18,36),(0x58a53a,20,43),(0xcd9a6be,20,45),(0x1b5f70fc,24,53),(0x1d1dad61,24,54),(0x12f15690,24,57),(0x2b9a1567,26,36),(0x311198,29,43),(0x42bac8d5,30,36),(0x3c284a59,31,34),(0x20ff3bef,31,49),(0x445b55c7,31,53),(0xe4f2444,31,54),(0x221adf3f,32,36),(0x7b5ed7,32,43),(0x998526,33,45),(0xa3124532,34,36),(0x786b064,34,43),(0x1bbe18d3,34,45),(0xb0b7e74,34,48),(0x8cd955f9,34,51),(0x29e6abec,34,56),(0x13d8c1b30,35,36),(0x8f41717c,35,53),(0xcb49341a,35,54),(0x5cb30b81,35,56),(0x6c79803e,35,57),(0x3d6c0b6,36,43),(0x5f164fe,36,44),(0x772dc902,36,56),(0x4c219b4f,36,57),(0x1252f7,43,43),(0x428b85c,43,45),(0x21a5754,43,46),(0x633ab9d,43,49),(0x505ec36,43,53),(0x1a2bdeb,43,54),(0x56e5d46,43,55),(0x2f68bee,43,56),(0x15ca0fc3,44,56),(0x25496d2e,45,45),(0x3bb598c0,45,49),(0x409f35b0,45,53),(0xd46249b5,45,54),(0x3bf9357f,45,56),(0x5f3b8f2,48,53),(0x412e592f,48,54),(0x15937454,48,57),(0x182a9be,49,51),(0x14053df0,49,52),(0x4dc5a2d,50,51),(0x5e545a8,50,53),(0x9a4c870,50,54),(0x414b2c21,50,56),(0x411a705,51,51),(0x224ea1b2,51,54),(0x10020f37,51,57),(0x77d7c2b,52,53),(0x2a41823b,52,57),(0x53010a7c,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x18d549f,![0,3,2,0,2,-2,-2,0,0,0,-2,4,1]),(0x835da,![3,-25,-24,0,-18,18,17,-3,-2,-2,18,-40,-9]),(0xe86d7,![17,4,33,-28,-10,2,34,-23,-18,-18,3,-5,40]),(0x4c18b2,![12,-15,22,40,-8,12,-21,-2,-21,-21,12,4,2]),(0x2180809,![1,-1,-4,-3,-2,2,2,0,-2,-2,3,-1,-1]),(0xbddd0ca,![0,3,2,-4,-1,-2,0,1,1,1,1,-2,-2])]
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
theorem conclusion : AffineWireTree.Solves t2905 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2905

namespace W113Vega13.C08.N2907
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2907
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2907.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x32c39e8c7a95dc002f6878fa,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x1f3be3b08a78cbd4e9213fa,0x21010000111,[.raw 2 0x3f77fd5 34 0x13602323703f435193303c22d012b012a0f2932243223322201a02001aa12078419]⟩,⟨2,0x86f1f59bc70b4655534cdbc,0x21011000011,[.raw 2 0x3f75ff5 36 0x13302193807b6350784312a2b022a0dd6220386201e1d3216039a11039a101e0f0fb719]⟩,⟨2,0x114ebf5652691f601c15170c,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013702]⟩,⟨2,0x1fec645af40695b6f39b0d4c,0x110021001011,[.raw 2 0x35fdf75 32 0x13a0264394b3801963719351930322d0b2b0b2a01d2181e100a0f320e03db19]⟩,⟨2,0xa4db245a5bf47b87771fc10,0x1010210001111,[.raw 2 0x1df7f55 10 0x1310224020306013702]⟩,⟨2,0x23f8f650cf9dbe6f12b7118,0x10210001111,[.raw 2 0x3df7f55 14 0x136022402030601370135013206]⟩,⟨2,0x4c5cc7970e4570e6609b29a,0x1100101111002,[.raw 2 0x17dd57f 36 0x1fa3a01c83501af32322d0c2b022a0784240390230a1901c8126e110a1005d519013602]⟩,⟨2,0xbfe5083828ea12a0b1fe1d4,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x220b3bc2c066d3210ee85008,0x121101010001,[.raw 2 0x375ddfd 23 0x193619351930012b012a0a20141d0a180a124b13012d02]⟩,⟨2,0x7dc916c159ffd7ed3e96fb0,0x1120101111000,[.raw 2 0x17dd57f 34 0x323703f435193303c22d012b012a0f2932243223322201a02001aa12078419013602]⟩,⟨2,0x7917c48fd25a6d0b9404140,0x1120100111100,[.raw 2 0x17df55f 36 0x193807b6350784312a2b022a0dd6220386201e1d3216039a11039a101e0f0fb719013302]⟩,⟨2,0x28383895bc048ed108c7734,0x110121001101,[.raw 2 0x35ddf5d 30 0x233605355f30282d022b01aa2402201c1f0418061624113c036919013802]⟩,⟨2,0x2329a184fa0f762084c8838,0x1001120110100,[.raw 2 0x1f5f5df 32 0x64394b3801963719351930322d0b2b0b2a01d2181e100a0f320e03db19013a02]⟩,⟨2,0x7fd4c9aec6650607bc87a74,0x1001020110010,[.raw 2 0x1f7f5f7 30 0x13802233605355f30282d022b01aa2402201c1f0418061624113c036919]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2907.length) := [(0xc32c6fa40cb91bacd3a7fdf4,1,14),(0x1fb719efd06cd6c242910886,3,48),(0x1b93f9a81f58b0e1271e0960,11,31),(0x50f87c75e09cf864f0a27b8,13,43),(0x1487942263784b4a644e6ce0,14,14),(0x415fcb47b0a5ce5430d9f64,14,16),(0x158bba8458a373e12a4f3098,14,33),(0x22609da3e03e3ed0e483b18,14,43),(0x2a446ec7471f41942f01a350,14,50),(0x2700ee99900e664db4f8a3de,14,58),(0xa109c1c4ee0c18d271e1efdc,15,36),(0x4791e822ef008897ca0cda,15,43),(0x1c19ba51387b766bcb9e283c,15,58),(0x1c802b867e9317b7b6f269f4,16,31),(0x48b97b58a1de3f79057ff26,16,43),(0x7b63adc614ee9a2a6bd600d4,16,45),(0x3819c1224a260d8f9e497678,16,57),(0x1ace4bb920c4ab03616c838c,16,58),(0x8ec04fa8d3fd0347893bb4b4,17,53),(0x1a3a431fee7a3f4891c9af02,18,48),(0x78e44a44ff34c1b88ece1881,18,56),(0x57ad07e1152da8e9828eb3b4,19,36),(0x1549c2f26d69768874b43a12,19,50),(0x1f281582b86b881d55c369e8,19,56),(0x126f1c188df83cd3c4409fa,19,58),(0x2197513f275c45219e28633e,20,45),(0x24f15d6794e321aa986f6b36,20,54),(0xb6652ef90e28cee99fe376f,20,56),(0x164b149c0c5fbdb52a584e34,22,36),(0x8a0b73c7e83cdf857d5c1d8,22,43),(0x4818324f7e1f4d17570aa92,22,45),(0x49b57e5809e46e0bf534b4ac,22,48),(0x209a291d15516b0f005e650,24,24),(0x232e4629dd81e90383e82f70,24,53),(0x4860294b036eb75b5d2a870e,24,54),(0x762e2b69845438f4ca60102b,24,56),(0x3eff081abd701415d1890178,26,36),(0xdb7efe5fe82b6d90fb71653,27,56),(0x6471449d0674dd77395cd878,28,36),(0x139e2670ff0861e1297bca8e,28,58),(0x1234b16a3ae8f4a6086f120,29,43),(0x317f1c89f9950daf2eebd1b2,29,48),(0x3ab8b1a02d0fbe17acd801e,29,50),(0x35522ac121166e43512836d,29,56),(0x1ac5b9abc407833dc5c3c700,29,57),(0x47711f5fd6c400feff28cfd6,29,58),(0x2538b36040352de73e7a69dc,30,53),(0x57a4eaf2cb09b2f007a411e6,31,53),(0x15071001eb5ffec283acc20,32,43),(0xedbcbd3d4075c9b88a98d38,32,58),(0x1a3714f32e679a7f3af99a78,33,36),(0x135fcdcb1134fe537612e98,33,43),(0x121e85a9eff0366f302d8f28,33,48),(0x5b2b013855a032a42b399a10,33,56),(0xbc58358207cee6e8f3ff44,36,41),(0xb2ec0566ce5c7d57ef9ce82,38,54),(0x3faac131feabfa1367d787,41,43),(0x2dc70478456e29aa9eec36e,41,58),(0x593776220e82e803c1d9cbc,42,45),(0x870e73e8b7b9296f32075f2,42,50),(0x98a7e204102c77ab7a7c0dc,42,57),(0x51cc2f651ff493c2602571a,42,58),(0x19988c5462b4cce7d664e5,43,43),(0x4f2cdbd430d4196daba0029,43,53),(0x6df80af1a2a2d7700344988,43,57),(0x5d8997004aac1cb2fe58aef6,44,55),(0x816b6f9b8f811019fae3e676,45,45),(0xcbeca9ab7ec5ca67f2c7fa2a,45,49),(0x6295f4f59a202b3396210a2e,48,58),(0x19896b680100c498e3152431,49,57),(0x831c9d24de947c9e7a2b19f1,50,53),(0x32e0d590b7f88d87688686ff,51,51),(0x116385525c76d473f4da8962,51,54),(0x4ddc24cb12cf471812ff4eee,54,54),(0x7d4bdedf1d7dc67629efac53,54,57),(0x595f8d450166945fa331212d,57,57)]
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
theorem conclusion : AffineWireTree.Solves t2907 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2907

namespace W113Vega13.C08.N2909
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2909
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2909.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x17d45ccf868b765d5d40,0x101101210000,[.raw 2 0x375ddff 23 0x1370202932d082b032a281f28160a1528120a1002ac11]⟩,⟨2,0x12e05ca0017972baaa40,0x2101111000,[.raw 2 0x3fdd57f 8 0x13b020131020b04]⟩,⟨2,0x47ba58562a9b6efaa660,0x1201111000,[.raw 2 0x3f7d57f 10 0x13b0201310224020b06]⟩,⟨2,0x221437973ceffef6fba0,0x1001201111000,[.raw 2 0x1f7d57f 12 0x13b020c0401360224020b06]⟩,⟨2,0x2a40266bb518a2117260,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0xc487ba9eebdbd742b40,0x1012010001111,[.raw 2 0x1df7f55 8 0x131020304013702]⟩,⟨2,0x3b754603ca1076c957c0,0x1112010000111,[.raw 2 0x15f7fd5 8 0x131020b04013b02]⟩,⟨2,0x4c566bde5e96195fc300,0x1101211000,[.raw 2 0x3f5dd7f 31 0x13b02492b262a0dd62314200a1e141a0a160a1205da1002e80e140d0ea117]⟩,⟨2,0x3a1bac1406cb5aa22140,0x12011000011,[.raw 2 0x3df5ff5 10 0x13302013a020b020306]⟩,⟨2,0x583db2de3b173f367e60,0x1002100111100,[.raw 2 0x1fdf55f 8 0x13a020304012f02]⟩,⟨2,0x311a9d1351593da128c0,0x1102100111100,[.raw 2 0x17df55f 10 0x13a020b020306013302]⟩,⟨2,0xbd5a360e4910fb8a460,0x1010210001111,[.raw 2 0x1df7f55 10 0x1310224020306013702]⟩,⟨2,0x427e9324d1a2b11c9320,0x21011000011,[.raw 2 0x3f75ff5 32 0x13302323a2336018735062b01aa222820061d1a1628113c10060f140e01fa19]⟩,⟨2,0x318e910a5cf97b52d6e0,0x10210001111,[.raw 2 0x3df7f55 12 0x13602240203060137020c04]⟩,⟨2,0x172a7619ad18614a6620,0x110210000111,[.raw 2 0x35f7fd5 12 0x1360224020b06013b020c04]⟩,⟨2,0x58f03030f93f8871b220,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013702]⟩,⟨2,0x2df2e2c9bcef59eb73a0,0x1001020110010,[.raw 2 0x1f7f5f7 29 0x13802233a05355f30282d022b642402202a1f0418061616113c036919]⟩,⟨2,0x2a4811b670937beec8c0,0x1001010120010,[.raw 2 0x1f777f7 23 0x1380205360a350f31012b08200a1f021c021206112313]⟩,⟨2,0x6096ea9a9bfc1b003b80,0x121101010001,[.raw 2 0x375ddfd 36 0x48d3a04a6351931048d30182b012a0128022601f01d01e61c01e61b0a110dbd19012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2909.length) := [(0x25a20df1101e9cbe12980,1,14),(0x135d46c7100034415fb0,13,43),(0x6d2c11dc63e660fa3d40,14,14),(0x2bb27fa0f00ea6cdd400,14,53),(0x1573f5414000acf7b6ea0,14,54),(0x1023c9d511586e8688,15,43),(0x63cbe48b8c2acac87b40,15,56),(0x9fa90f52c830cd9d1040,16,16),(0x1e8795e10fb7add32e940,16,31),(0x380d943d20d1d85ac8b40,16,35),(0x37dfdbde08dac9fc66f0,16,43),(0x19a7c70b299f8d3660c00,16,45),(0xba297c465c9b974014c0,16,48),(0x6bdd64185f7e20c344c0,16,51),(0xb140e1cb2e0b18514b40,16,56),(0x34b04fbbb1c2d16aae60,17,53),(0xa28f0f36abc2800b5de0,17,58),(0x1ba5de7bbda45391c2120,18,45),(0x5cf3bd6e6f62cc8fcee0,18,56),(0x84bd916e9162899cbfc0,19,36),(0x48486a08042607b4ee00,19,56),(0x9242a486aa076eaf3690,20,36),(0x1aaf4b2f00ca9d6750a,20,43),(0x1c2f3e9127ddb324b2320,20,45),(0xc43e7802858dad22c5c0,22,36),(0x2861a99ec56585deb278,22,43),(0x81b828238c84e5f71bc0,22,45),(0x49eee0cad8e2c76c8a60,22,48),(0x94f8335bd67d03954c0,24,24),(0xca59f4d4b37309990020,24,56),(0xcb5340c5160c2b7bf940,24,59),(0x27ec67e1be902661760,25,54),(0x686ddee67743ea5cddc0,26,36),(0xc9db1dcc419a7eff30e0,26,56),(0x2b46c7cb57e42b043320,27,56),(0x6dbf685146832fea1980,28,36),(0x5af3b72499c45e094840,28,48),(0x15bab98e86eaeed00200,29,31),(0x105100527e52fef819880,29,35),(0xc922ca7e0c1d2da88a0,29,43),(0x5d8821f5264a8c710da0,29,48),(0x134f337ce5a427c441d60,29,56),(0x464159eeccc703e1b9c0,29,57),(0x1c5a1e12942e44407f10,30,36),(0x6429d7b888cca87b22,30,43),(0x6cbdcbf947a17d81e1a0,30,53),(0x251d821603f4aaffffbe0,30,54),(0x17a067dd673554139f00,31,43),(0x1ba90791fe7e5e37e73e0,31,53),(0x17f698d11d6d86a472820,31,58),(0x2c999d5753cc710c6ce0,32,53),(0x1833498788e086dac38c0,33,36),(0x4718645c5fb6f4c12a660,34,48),(0x3f50076647b126922acc0,35,53),(0x3d777c4770305558377a0,35,54),(0x476ca440170f27aeb4c78,36,39),(0x1dd2a8bfa815de45e03,39,43),(0x193a418bc19d45ca3fc,40,43),(0xd4213c049a1c493cba0,42,56),(0x2136ce9c7ae557ba3c5,43,43),(0x2457bb054c9a97a8702c,43,51),(0x1330d6847835ae06b2ec,43,54),(0x73cb8fd4ef7a4f20df70,44,48),(0x69338a70669165596e70,45,48),(0x422af40b16e5e24a05650,45,49),(0x16e698a743489430f1710,45,54),(0x420ea74dfef6d8159780,47,48),(0xb0c2b1a4ee2eb74edf10,48,59),(0x62f07b5740087d932d210,51,51),(0xf6378e0322acce5a9080,52,53),(0xbf436a1dedab42f77a90,53,57),(0x4d8776b56f781baa05b0,54,57),(0xbdd8c1e92dccb44ba230,57,58)]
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
theorem conclusion : AffineWireTree.Solves t2909 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2909

namespace W113Vega13.C08.N2910
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2910
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2910.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x4f020d4cb4d467e82010,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x68b07614750e6865fec0,0x1012010001111,[.raw 2 0x1df7f55 8 0x131020304013702]⟩,⟨2,0xb64262b26ea2e15ddf58,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13b02012c02]⟩,⟨2,0x47378cc3b74f6d85d138,0x12011000011,[.raw 2 0x3df5ff5 10 0x13302013a020b020306]⟩,⟨2,0x403dcc8fa7cb7d1c6478,0x201101110000,[.raw 2 0x3f5d5ff 8 0x13702013b020304]⟩,⟨2,0x2f6d676bfb0c78e50318,0x201101111000,[.raw 2 0x3f5d57f 6 0x12c02013b02]⟩,⟨2,0x2b97aec6f0a858513b58,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,0x117e7f82acdf27664d70,0x112011000011,[.raw 2 0x35f5ff5 8 0x12f02013a020304]⟩,⟨2,0x2d2eec8b62e22a4bac88,0x1102100111100,[.raw 2 0x17df55f 10 0x13a020b020306013302]⟩,⟨2,0x544368452bc1a3e7e7f0,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013702]⟩,⟨2,0x1ee9c2024963f4657bb0,0x110211000011,[.raw 2 0x35f5ff5 10 0x12f022404013a020304]⟩,⟨2,0xcb859b446c6d93c1888,0x1001200111100,[.raw 2 0x1f7f55f 10 0x13a020304012f022404]⟩,⟨2,0x4c1e62772d0a7e77c28,0x110101020101,[.raw 2 0x35ddfdd 36 0x4b3b01c83a4b397d35019630122b082a1e216420501f141b1e11140e048d1b0138020304]⟩,⟨2,0x65abc3a4a519c146cc20,0x121101010001,[.raw 2 0x375ddfd 36 0x48d3a04a6351931048d30182b012a0128022601f01d01e61c01e61b0a110dbd19012d02]⟩,⟨2,0x13b83dac0169af9be1d0,0x1120100111100,[.raw 2 0x17df55f 31 0x323b323a0f367335042b01822228200e1d2216281128100e0f01fa19013302]⟩,⟨2,0x59cb32e4eefdef186f50,0x110121001101,[.raw 2 0x35ddf5d 29 0x233a05355f30282d022b642402202a1f0418061616113c036919013802]⟩,⟨2,0x6ade6588edf5c81e3028,0x1001020110010,[.raw 2 0x1f7f5f7 29 0x13802233a05355f30282d022b642402202a1f0418061616113c036919]⟩,⟨2,0x1cfeba2639913d144890,0x1001010120010,[.raw 2 0x1f777f7 27 0x13802053a0a350a310530012b022106200a1f021c021606112317]⟩,⟨2,0x6fa2004b4a137136e08,0x1001010121010,[.raw 2 0x1f77777 36 0x1380203044b3b01c83a4b397d35019630122b082a1e216420501f141b1e11140e048d1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2910.length) := [(0x3db838cae2abed9b1a98,14,57),(0x983c58e9c9e3e1dd47e8,15,45),(0x8f49ab12baa58f501370,16,31),(0x132a55afba63233831b8,16,43),(0xaace204ebdf2b48062c0,16,45),(0x19833e71fa581c8118b90,17,53),(0x7542861fdd047a9efae8,17,56),(0xc353fd501f00e6cd4680,17,57),(0x1117109cc43d9ef7933b0,18,36),(0x3698509fc399b369294,18,43),(0x2f0d3c87044e06d53fb0,18,56),(0x1f166549333500fcd298,19,51),(0xbb045221ca9cd9b0c38,20,43),(0x25e843ad00a36873d67d0,20,45),(0xc1615e67619f886f3750,20,56),(0x1f0f558dd55306734f0,22,43),(0xd03826c360ccbf1d6a20,22,45),(0x19e648a5136b7a6641080,22,48),(0x4e8253ae9ba148dee240,24,54),(0x36ca6bbabc731d3c1a08,24,56),(0x17bb9f1efa78f9e8db010,25,36),(0xc42d1e495a4496b5598,26,53),(0x63a54510a88c37290c,28,43),(0x134f0120f4dda8e1238a8,28,51),(0x24c7bf70971f60a51cb0,29,31),(0x132ce3634adf96af20520,29,35),(0xa34202e3bb16370ac56,29,43),(0x135cb138f0980638f390,29,48),(0x55051915c3397df66f78,29,51),(0x2ce04bfc5ff4a6f2f9e00,30,34),(0x3522daa58e68514ba44a0,30,36),(0x9525305632c02f72fb10,30,51),(0x172aa5d8425e72bc1c798,30,53),(0x10d43413a728a4e2b9860,30,54),(0x1c2db6bae0dd8916dba10,31,34),(0x5baf8b6ee72bbb045a28,31,45),(0x43bbc279ecae43b5a8b40,31,53),(0x2169af0e6144fc7bc38a0,31,54),(0x4319fc6d550b297b3a90,31,58),(0x1cdcde265810205e45d50,31,59),(0x1ad3b26169d6feaa601d0,32,54),(0x995f9be4d59d8b4f1208,33,56),(0xbbb49f56843999a52cde,34,43),(0x3ee445b08b0a8f917a088,34,48),(0x7162c8c4f708d2bed78,35,40),(0x105780bb9d7d233247e0,36,40),(0x5c204af18c95fe13568,36,41),(0x47d1a58cb9b9b942e460,36,42),(0x11ac72da339ec4aec850,38,54),(0x1d8798f7821b491789f,40,43),(0x1133b5ce793f050c8f74,40,45),(0x1642094cd6c1b0189858,41,51),(0x16012f22b1197f42d58,42,51),(0x179fc15dac78e653b86,43,43),(0x16c9613e733fcc086c37,43,45),(0x5194668c13a24a7ac8cf,43,51),(0x69c45392263166324c41,43,53),(0x33bf7df48ac667cc403e,43,56),(0x6423506d27bac93c37884,44,55),(0x3043d95e783170bc8c78,45,49),(0x40d902b52478e264fd04c,49,56),(0x192c9af95df0430bd6f1c,50,52),(0x8741011b0d7ec5fd9f68,50,53),(0x6129f01eb3cab7d0f6e0,50,59),(0x4f6586677dc96e7e45854,51,51),(0x1103cc246613c2b8a80a8,52,52),(0x546c463cc915b413f76cc,52,59),(0xc60d3d5ae56e03a10b18,53,57),(0x2f3ef5bab507046ea876c,54,57),(0x99759bdefdc9370e4a4c,55,55),(0x1f2d986997913292db948,56,58),(0x3067bb0e597c0f8e60e8,57,57),(0x144920cce4e172ef4298c,59,59)]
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
theorem conclusion : AffineWireTree.Solves t2910 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2910

namespace W113Vega13.C08.N2914
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2914
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2914.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3db9e77b099c6091356,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13802012c02]⟩,⟨2,0x3becb84555170232da4,0x11012000011,[.raw 2 0x3d77ff5 8 0x133020136020204]⟩,⟨2,0x25a4f31c27e4fdc420a,0x11021000011,[.raw 2 0x3d7dff5 25 0x1330205391e371e36012b0c1f0c1802130a10020f320b3c15]⟩,⟨2,0x21a4cfe05e07cacb588,0x1010010001112,[.raw 2 0x1df7f57 11 0x13802192c012b012a1907]⟩,⟨2,0x3c4ba5373f3a1a3eba,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x461b9b9f30be6db6e60,0x110020001111,[.raw 2 0x35fff55 27 0x13902643701af3601af33032a02260196241e1d14193c1801e113]⟩,⟨2,0x1c25af39dba6d807154,0x1100102111100,[.raw 2 0x17df55f 8 0x136020204013302]⟩,⟨2,0x569807412b38b8343c,0x1100120111100,[.raw 2 0x17df55f 25 0x5391e371e36012b0c1f0c1802130a10020f320b3c15013302]⟩,⟨2,0x3dc916651d6b6cf96c4,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x19ad14424e836761c78,0x1120100111100,[.raw 2 0x17df55f 36 0x193703db3503a931152b012a06d22201be20141d1e1601c81101d2100a0f07cf19013302]⟩,⟨2,0x1c845bd27795b06fb8,0x110121000011,[.raw 2 0x35ddff5 12 0x12f02240401380137012c06]⟩,⟨2,0x4ffcd8dc2349d2c292,0x1000120111100,[.raw 2 0x1fdf55f 27 0x193819371936012b32240220021f081e0219161802105017012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2914.length) := [(0x1da8814de825da6c5e30,1,14),(0x182d0ba10747a4ffc3c,1,17),(0xc68ce7134bc39d3221c,1,19),(0x13d33505e970257b2f00,1,20),(0x24bb9cc1318c55503c4,1,22),(0x3cd36a6e0be7b6bb480,1,29),(0x1170714f1e52d43bd30,1,38),(0x1c3265e14febd814cae,1,42),(0x13308d089472cb4a28,13,43),(0xf2ceb0eced288067fc,14,50),(0x248583c584e9f63c638,14,57),(0x104572a90f6cb854664,16,43),(0x554d64ceb0272d0552a,16,44),(0xe9785f6f294c9fc2c18,16,57),(0x93bb201540cf27c633e,17,54),(0x9c441cf1b7b0e0007c,17,55),(0x497026f8906a45607c,18,43),(0x43434774f5d96deef28,18,55),(0x1d730d49441eefa8e10,18,57),(0x24a913d02660cb0ec,19,19),(0x4fb9094eca2c0ef4690,20,36),(0x17291ec45d95feae1e0,20,39),(0x509f056c23727467aaa,20,51),(0xda153c7ff71b637d1aa,20,54),(0x143d5a1709cc1b0fcbda,20,55),(0xcc8fac11842f85da22a,22,54),(0x18e4130ed06cabbf2fa,22,55),(0x1354b9fc9dd0ce3176c,23,51),(0x1a694b445482294ef8,24,24),(0x68117233b5b1ba95db2,24,39),(0x5995f5ff66b322b1fb4,24,44),(0x1db84946824f1a46e1e,24,45),(0xbe300cca5e1973bbcb4,24,51),(0x655280c08aae85500ca,24,57),(0xc4ff61ce0bb07dc278,25,43),(0x61b9e7d45b5fa16a598,26,53),(0x829768852b513b2949a,26,55),(0xa20e4b35d1695a54c24,29,30),(0xdd4de287d2d899d900,29,31),(0xc14c3c63f5675110fc,29,43),(0xfd016796aeaedabac4,29,44),(0x5a6e9ad6af5e6112788,29,50),(0x14c0565bc90bbf1ca0a,29,54),(0x361f0488bb037320a58,29,57),(0x696e0d9ce7e42bb3d98,30,34),(0x3adb1273d7a8cd507be,30,53),(0x129292663c515c13efc,32,32),(0x343cddde4af8855eccc,32,36),(0x547d67363cba0501a2,32,45),(0x5cd7db32132977b7d72,33,53),(0x55d5a2ce77bc6d0a7ce,33,55),(0x36429106d935224ab0a,34,43),(0x64ca792dd1461065d8,35,42),(0xc83905db8195ae63c6,36,40),(0x22839b5310afa86f534,36,41),(0x353d162887e89d3a70,36,42),(0x43fb981d35e423d039,38,54),(0x98f06702534a431d573,39,39),(0x2317a6402b27d925d26f,39,45),(0x7323ce41b16c6774c8,39,55),(0xb97210b148a5ba09,40,43),(0x9971a1bd685eb662e2,40,51),(0x7ec62cdb30ab4a794,41,44),(0x59dff6b532131363b8,42,50),(0xdd992759e4983d66e6,42,51),(0x696e9f764b8c9d0dda,42,54),(0x5541ab06fe6d9c5e4,43,43),(0x6e45659b81e97ba18b,43,44),(0x13427527e5a8e33ab1a,43,47),(0x957121224b7bbac2d5,43,51),(0x824860f411271df9ef,43,52),(0x135da70eeb45f1d9429,43,53),(0x1c75267271b1764d6976,44,48),(0xfdaa5ce3d2fdf7f18bd,44,53),(0x3408752390396d91968,44,55),(0x6124f75cf2d98f854c7,48,48),(0xefc18cb7f313fcfa812,48,57),(0xfdbd439b0df63f9725b,49,57),(0x25797a5aa77d1185c20e,51,51),(0xb6f55898d424642bf43,57,57)]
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
theorem conclusion : AffineWireTree.Solves t2914 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2914

namespace W113Vega13.C08.N2916
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2916
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2916.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1155bdf7b2bb361ed2,0x11021000011,[.raw 2 0x3d7dff5 31 0x13302503750360530042b221f021e0219241806112810020d01a00b01af19]⟩,⟨2,0x2aee3febe248f028e,0x11012000011,[.raw 2 0x3d77ff5 8 0x133020136020204]⟩,⟨2,0xaa0d06247c2c3d1ac,0x1100120111100,[.raw 2 0x17df55f 31 0x503750360530042b221f021e0219241806112810020d01a00b01af19013302]⟩,⟨2,0xe695e43fa7c7806f6,0x1100102111100,[.raw 2 0x17df55f 8 0x136020204013302]⟩,⟨2,0x4952cde27772b19a2,0x2010010001111,[.raw 2 0x3df7f55 8 0x138020139020b04]⟩,⟨2,0x5b617b007f827fb62,0x2110010001111,[.raw 2 0x35f7f55 8 0x138020b04013902]⟩,⟨2,0x17d9cc522459ae3096,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13802012c02]⟩,⟨2,0xf8df68684cc619ba,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x5416cb902e33c070a,0x1010010001112,[.raw 2 0x1df7f57 11 0x13802192c012b012a1907]⟩,⟨2,0x5e6a8ff5acb7fc848,0x1001010120100,[.raw 2 0x1f777df 30 0x1370204bf3802933602ac2c0b2b012814216e1e01e61d0a190a1004d815]⟩,⟨2,0x2b2c615be2d6460c4,0x110101021011,[.raw 2 0x35ddf75 30 0x4bf3802933602ac2c0b2b012814216e1e01e61d0a190a1004d815013702]⟩,⟨2,0xf272546fcb289400,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x13a020127020b04]⟩,⟨2,0x134c54c0770ada0368,0x1101001210001,[.raw 2 0x177ddfd 8 0x13a020b04012702]⟩,⟨2,0x6ebabf978a81dc714,0x110121000011,[.raw 2 0x35ddff5 12 0x12f02240401380137012c06]⟩,⟨2,0x217c79854a95ae50c,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04013a02]⟩,⟨2,0x92cfa9280a02d23e,0x121101010001,[.raw 2 0x375ddfd 37 0x193964354b31048d30162b022a02de2432223c2001d21d0182140a1201961106871b012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2916.length) := [(0x9b9d50911c6118d24,1,14),(0x3b5a1fefea5e7684f8,1,15),(0xe12dde071d1e53a54,1,17),(0x4c3c76ef2779709768,1,19),(0x96c4bb851c683186,1,41),(0x13af641360ae82d9c,1,42),(0x10d348e9317fc8a03ae,1,49),(0x147965f827537bcc6,1,53),(0x53241c9caf11aa9f6a,1,55),(0x47144e362a10757c4e,3,53),(0x20d16ba0f233eae0c4,3,55),(0x23746dd65c8965b56a4,11,11),(0x2020c6f295e81434c,13,43),(0x289c70178f0bbae398,13,56),(0xd6b5210eb1de69662,14,50),(0x4544f797c5fcb6f4,14,54),(0x1d790af490cf822238,14,56),(0xd10d2a9f590d55e60,16,16),(0x24c16681a7248ca7e,16,43),(0x86b64ff84dd67e578,16,44),(0x12e1427d13c3df3614,16,45),(0x12305458a305c74f42,17,54),(0x18ba25752bd492978,19,43),(0x1178da9d3d0f3fffae,20,45),(0xd92190f0acf833ea,22,43),(0x153821e7f340872424,22,54),(0x147920f9712b3d8e5c,24,24),(0x8716066b9fe7229d40,24,34),(0x16f7957703c10765fe,24,45),(0x2403ed4b5a98777a30,29,30),(0x16ef378b333dbc9664,29,36),(0x3c2fc361161103f6,29,43),(0x161fed350f73627bec,29,54),(0x476816505f73b3108,30,34),(0x441161400c7e4ad180,31,34),(0x10e0842ea794f312b0,31,35),(0x139941c9619f130688,31,48),(0x28110c4984aa7612c8,31,53),(0x1a0971a6624cd46950,31,55),(0x212f4c0caffc413822,32,45),(0x8d4fbf8c8db592ebd8,34,39),(0x193a46d7722a47d8ea,34,43),(0x9a93242396ddf52366,34,51),(0x17126869227564216,35,54),(0xd4a55c344b5f9df61,39,39),(0x2996085a676faf8991,39,45),(0xaec6063ddef591932,39,51),(0x32ea7964f388adb2fa,39,53),(0x5ad007282a423ff9f,39,57),(0x1ccc76a5c05f8d6,41,43),(0x19fb4c3daa9f6695,43,43),(0x5abd7ea43c72c4f92,43,46),(0x4233a7ee26e21d964,43,47),(0xf55ed377b74e0f33,43,48),(0xbfdb72adba7bd9bdd,43,53),(0xb50bb7ce4918b0d3,43,58),(0x1d9f4d726ccb1e6dec,44,45),(0x531106e0fad0cb4082,44,48),(0x818d685fd464ee727,44,51),(0x1037d3369768cace204,44,53),(0x7be8196d9677bec546,44,55),(0x4b9a45cd7374cb5ea9,45,45),(0x159d6844a9772cc083,47,48),(0x1b1bf7b10ee86c18e,48,51),(0x2faa3f7531bf7a3765,49,54),(0x218a21f048c8fb9fef,50,52),(0x3601437f93f0185898,50,53),(0x71bc6d8f10b9930e1e,50,58),(0xbe60148249772474e1,51,51),(0x696457b8e98b7aefab,51,57),(0x1a78c5a3deb8dad444,54,56),(0x7e7f89685f2e5ccb00,54,58),(0x2daba1e8476b74b3df,56,56),(0x4b34b6acecf6f60c9,56,58),(0x242c7934d6076c1f2,57,57),(0xeb571d050922b753a,58,58)]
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
theorem conclusion : AffineWireTree.Solves t2916 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2916

namespace W113Vega13.C08.N2917
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2917
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2917.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x1fb36c892cdedc47622a80,0x1010010001112,[.raw 2 0x1df7f57 11 0x13802192c012b012a1907]⟩,⟨2,0x5d4d782231daa351f2fff8,0x2010010001111,[.raw 2 0x3df7f55 8 0x138020139020b04]⟩,⟨2,0x2b8a5f73b4865d629b4258,0x1020010001111,[.raw 2 0x1ff7f55 32 0x138024639233746300a2d232c01290126322346222620341d0a140e1001be1b]⟩,⟨2,0x15439489472fbce755cef68,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13802012c02]⟩,⟨2,0x11d01e41a9da08eef712bb0,0x11012000011,[.raw 2 0x3d77ff5 8 0x133020136020204]⟩,⟨2,0xaf8777abead384c803abb8,0x110210001111,[.raw 2 0x35f7f55 23 0x2933a082b032a281f0a1b281628120a1002ac11013902]⟩,⟨2,0x449a593fc76fce663c508,0x21011000011,[.raw 2 0x3f75ff5 36 0x13302193703db3503a931152b012a06d22201be20141d1e1601c81101d2100a0f07cf19]⟩,⟨2,0xc593b0bfef9bc713220c38,0x1001201110000,[.raw 2 0x1f7d5ff 23 0x1390202933a082b032a281f0a1b281628120a1002ac11]⟩,⟨2,0xabd7d2c2bd4fb0024f7f30,0x1100102111100,[.raw 2 0x17df55f 8 0x136020204013302]⟩,⟨2,0xeeb540b12838457238f348,0x1100120111100,[.raw 2 0x17df55f 27 0x1e3a1e37233605321930032b0a1f08190a1812111c105017013302]⟩,⟨2,0xe5134d529a4eb900dc76f8,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x672ac4ad4a16296c4d5608,0x1120100111100,[.raw 2 0x17df55f 36 0x193703db3503a931152b012a06d22201be20141d1e1601c81101d2100a0f07cf19013302]⟩,⟨2,0x163636f919bb2da5014c0e8,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x4d810938ab7257e016e318,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404012c02]⟩,⟨2,0x1ee9109dada0bcd98ddf70,0x1001010120100,[.raw 2 0x1f777df 27 0x13702053a1e381e361933192c012b0c210c1d021c02190a103c17]⟩,⟨2,0x1988514997f2f57a6b0350,0x1001201110001,[.raw 2 0x1f7d5fd 23 0x3c2390c2b072a0a21321f0a173c163c1203db11013a02]⟩,⟨2,0x228e0062461c71ee497d18,0x110210001110,[.raw 2 0x35f7f57 23 0x13a0203c2390c2b072a0a21321f0a173c163c1203db11]⟩,⟨2,0x1dbd6551a427aad26ded60,0x120110001110,[.raw 2 0x37d7f57 35 0x13a0204d8397d3802933501c830132b042a04d8235020501d01be161e15280e05a319]⟩,⟨2,0xd8cd3322a4ff909f44c1b0,0x1001021110001,[.raw 2 0x1f7d5fd 26 0x7d370196361932019630072b022646193c173c1503db13013a02]⟩,⟨2,0x38cbfd22c1dce3c03c6bf0,0x1021001110001,[.raw 2 0x1f7d5fd 35 0x4d8397d3802933501c830132b042a04d8235020501d01be161e15280e05a319013a02]⟩,⟨2,0x44c32d29000ff19b637400,0x101121010001,[.raw 2 0x375ddfd 29 0x283a193919360f34143223300f2c022b021f081b041802112d19012d02]⟩,⟨2,0xdf4dd5e3bc636beaf0570,0x110121000001,[.raw 2 0x35ddffd 14 0x13002240401380137012c020108]⟩,⟨2,0x418b4671e1f0dadac86a88,0x110010021101,[.raw 2 0x35f7f5d 35 0x7843a03db3804bf30352b0d2605ee233c203c1a01be11280f140d07e8170139020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2917.length) := [(0x4cf0661f1b38abaa5c8c50,1,13),(0xbc2e432e2bb05e6cf32570,13,17),(0x1dbaf6eccec74677fe78be,13,43),(0x28902f814a13f5241b0e960,13,50),(0x1ca0b6f0b617c4704580488,13,56),(0x8fe4dbbfd7be4eda5fc600,14,14),(0xea99cc1e00b43701380bb0,14,33),(0xb2f7b01266263cdd47f2c0,16,16),(0x787e7e159006a39963a4f8,16,43),(0x2b0397bec03f4c85bd40308,16,45),(0x9df45896d404b08e837068,16,56),(0x2c025b6c3eb97969ad4bfb8,16,58),(0x3af4c6ec9e72233e4233d0,17,19),(0x29e29f4d350e9b01e747408,17,53),(0xecfc2c35a68cdee163e450,17,54),(0x167f7d23ecc84346532e72,18,43),(0x204d164e7f3689c31eef40,18,48),(0x445cde987a9cb98194dfdf0,18,54),(0x1c528324fa81a4345663648,18,55),(0xed4efaf79675a60450d2b0,19,19),(0x4d5c3fdcd74c7c504beea0,20,30),(0x3a8e2325c6cb8c60b6c9a80,20,35),(0x805f89a3cdc16de0ae67ef0,20,45),(0xb50402a68fe3ac89d94a20,20,54),(0x31253fcb1704425015c7e10,20,55),(0x47655cf14f575e43d8b1f0,21,45),(0xd79994cdb6905906f027e0,22,54),(0x73b8bbb96832dd89268c68,23,55),(0x2b7b94b90acd0bf4b5f280,24,24),(0x2462df5e182e08baff65928,25,49),(0x8bc443c063955de9c39918,26,52),(0x1f237d2d633e0cf14bac2b0,26,53),(0x2131a26631ce3b189bff420,26,55),(0x1802a22af98be92cd530b8,28,43),(0x1dc43a97dfa0206e7916f80,29,30),(0x2aa397fc93f056e61e55e0,29,33),(0x1a1de246ffb4d56b0797e20,29,54),(0x2cfd6d464358b54d16e32,30,43),(0xc4e3af1ad455e0391962f0,30,45),(0x7039e7a93505465d6eb298,30,49),(0xc13b1d4829d0d3e1753548,30,53),(0x58c8e32e9fc3502efd04b10,30,58),(0x203235b4376cb0012635748,31,48),(0x2528fe5b4d8a3cf5a2dfd0,32,32),(0xce180c3e68a8402042fd18,32,45),(0x2d93bc60505472f4d81e628,32,57),(0x4af37e3b52715e4886a788,33,43),(0x1ba066b9c9f5a7d3153de38,33,55),(0x3a0b9e578e9a69fbcb49f08,33,58),(0x7c742596a74bbb438ceb48,35,38),(0x425f18e9209007b271b5e8,35,42),(0x3861cba560ed667b4e1d4,35,43),(0x7aed580d042059b46fd36c,38,44),(0x248c2f41f157c784740d04,38,54),(0x7b1f957c80291d51c7c80,38,57),(0x6fcb9ab024c66312f1f50,40,43),(0x2986dee1eb7b81af238094,40,44),(0x99950a9e7c4b417b299c38,40,51),(0x93f444fbc69340b949f47c,40,58),(0x8c87247d4be10567affc6,41,43),(0x1edc1f100eb55fd6566304,42,45),(0x3deda84eedba7c7f355b44,42,57),(0x9edccadb0d49a6e3a332f4,42,58),(0x148dd8dd151e4ea48403c,43,43),(0xe8ccf570bcbd46c88158f8,43,45),(0x6f3c96b582c0475d5564e3,43,47),(0x546442ed0385542423737,43,54),(0xafef4527ab9cffef08dc9a0,51,51)]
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
theorem conclusion : AffineWireTree.Solves t2917 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2917

namespace W113Vega13.C08.N2919
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2919
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2919.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x451fe692db6a1e5392,0x1100120111100,[.raw 2 0x17df55f 27 0x53905380f370f36012b081f061802110a10020e140b2317013302]⟩,⟨2,0x35482cad35a08c2dda,0x1010210001111,[.raw 2 0x1df7f55 10 0x1310224020306013802]⟩,⟨2,0x720286f1e0bbe088a0,0x1010010201111,[.raw 2 0x1df7f55 23 0x643601af2d082b032a281f50160a150a1002ac11013802]⟩,⟨2,0x1ad434ee4f8897eee2,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x38ba481dcba56e6402,0x1012010001111,[.raw 2 0x1df7f55 8 0x131020304013802]⟩,⟨2,0xa3e74612493194e82,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013102]⟩,⟨2,0x50ea2498ea07a60280,0x11012000011,[.raw 2 0x3d77ff5 8 0x133020136020204]⟩,⟨2,0x3d3a94b9e2d59a8438,0x101101210000,[.raw 2 0x375ddff 23 0x13802643601af2d082b032a281f50160a150a1002ac11]⟩,⟨2,0x2a01bfbfbe408986fe,0x1100102111100,[.raw 2 0x17df55f 8 0x136020204013302]⟩,⟨2,0x2442e841bdfad8c18,0x1001010200111,[.raw 2 0x1f77fd5 27 0x1320205391e3614353233142c012b28221620021d021c0c105017]⟩,⟨2,0x6c1789f400209e69ac,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x4aae5372394deeee44,0x121101010001,[.raw 2 0x375ddfd 27 0x53805350a311930012b142404200a1d0614021206112817012d02]⟩,⟨2,0xf0701fc0ef976de1e,0x110121000111,[.raw 2 0x35ddfd5 27 0x19340c2b022a04a6240a210a1f781e781b0a0f6e0e04f115013902]⟩,⟨2,0x8add71c08ed4da9232,0x1001020111000,[.raw 2 0x1f7f57f 27 0x1390219340c2b022a04a6240a210a1f781e781b0a0f6e0e04f115]⟩,⟨2,0x6e0b3a73d4ffd25d90,0x1001010120100,[.raw 2 0x1f777df 23 0x13702053919361e33012b0e210a1d02120c1028033713]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2919.length) := [(0x964613d895bea4ad2c,1,14),(0x1677783a4557aaca238,1,19),(0x13288918e05eeaeb34,1,42),(0x737b10e0ec472b5a60,1,43),(0x28cb8a00c36e2e75240,1,53),(0x66bc8b54d51f8baa54,3,14),(0x76cb14f90e46dea9348,3,45),(0x1a5d86d2146b20f4fc2,3,46),(0x17853c7287ca33bc36a,3,48),(0x316a27044c8c929e41c,3,53),(0x4c4baaf685f639307f2,3,55),(0x3e5a790e218553e3c,12,14),(0x7e2bf6c9b420d926de,13,57),(0x136feec2ae0b3f9a6f0,14,50),(0x30b476bc67635c7e1a,14,54),(0x3ad904a3319097b444,16,16),(0x5c8c872604f4cbb170,16,31),(0x15d26dbe9c6bd7685e,16,43),(0x6d842e7d1c7bbc3c5e,16,50),(0xef596106aea98d6a68,16,54),(0x4dc9407bc0839e5590,17,52),(0x262fb5eaf7413870be,17,53),(0x2a1b2320e101c440bc,17,54),(0x943accecb778f7e974,17,55),(0xd649272d8a850a8a,18,43),(0x2715bac9b873c79326,18,45),(0x1438e89d3c26b96ca2c,18,51),(0x646f67a6a813826ec6,18,52),(0x1979c6a52a7125b2f1a,18,54),(0x1e9cb90f0e512117c,19,43),(0x1628c79b24dff493ea,19,52),(0x4bc2c611339764278b6,20,45),(0x2cc6b76079c00ff1fc,22,43),(0x83e39469dc6d67f0b6,22,45),(0x9636abda8d757ef2f6,24,50),(0x13aea7d28f2379eb60a,24,56),(0xb294fde8266c05072e,24,57),(0x97f5df8e894e9557a8,26,36),(0x935fb4851746e6f3c2,26,53),(0x961433f8be35b8a7ca,26,54),(0x998852dd12a488492,27,57),(0x5fb8216fcc39f6c742,29,54),(0x2ffef7f1925ef191a0,29,56),(0x17d4ee6a0283c31b9c0,30,36),(0x154ebb00072764ed2e0,31,34),(0x4d24872cb99b7ef174,31,36),(0x117e1016b495b5f72d2,31,48),(0x220a7e5766f93c1e3b8,31,49),(0xcc703a947355450a9a,31,53),(0x7118d7c9e33614cd06,31,54),(0x46d4b72d5caf0b18c6,31,57),(0x63d3f9015fbc759010,33,53),(0xb87b33ce8dd6e8539c,33,54),(0x6773eb144839c22106,34,43),(0x5a71137527e9e35195c,34,51),(0x1f0cac6463f1e72089a,35,49),(0x1a80292ad48f3f028be,36,50),(0xdf30957708ddba91f,38,57),(0x5f9d2803b1bdf135,41,57),(0x55237faffb8f6b9cb,42,50),(0x14a037bf8c9d71037,43,43),(0x227553d5a1557a0267,43,46),(0xca9d2a1361be1c74e,43,47),(0x38b24ccf50eb486bf4,43,53),(0x4685202f42cbae1ea,43,54),(0x274f2475f3df690728,43,57),(0x2d2984fe9ef1206bd70,45,49),(0x830691cc1dbbedb0c8,48,57),(0x353954a67887dd6e207,49,52),(0xda648134eb05732522,50,52),(0x18ea212d1a86ec08280,50,55),(0x4c3cb00d90035e17aa6,51,51),(0x3765f303dc2fe371c9,52,57),(0x39f735bb9ac9cfd1a0,56,56),(0x151cf20d86255f69f5f,56,57)]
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
theorem conclusion : AffineWireTree.Solves t2919 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2919

namespace W113Vega13.C08.N2920
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2920
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2920.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,27059,0x11021000011,[.raw 2 0x3d7dff5 30 0x133020538413741360530032b1c1f021a1a1804112010020d6e0b018719]⟩,⟨2,0x1e4fc,0x11012000011,[.raw 2 0x3d77ff5 27 0x133027d3901963702ac3601962d062b012a0a213c1f781103c213]⟩,⟨2,13405,0x21011000011,[.raw 2 0x3f75ff5 36 0x13302193703db3503a931152b012a06d22201be20141d1e1601c81101d2100a0f07cf19]⟩,⟨2,0x1b10f,0x110101020011,[.raw 2 0x35ddff5 31 0x19390f380a360f350a340f330a2d022b041e0c1d0a100a013c190137020304]⟩,⟨2,27368,0x1100120111100,[.raw 2 0x17df55f 30 0x538413741360530032b1c1f021a1a1804112010020d6e0b018719013302]⟩,⟨2,0x2872f,0x101101210000,[.raw 2 0x375ddff 23 0x13802643601af2d082b032a281f50160a150a1002ac11]⟩,⟨2,14737,0x1012010001111,[.raw 2 0x1df7f55 8 0x131020304013802]⟩,⟨2,69127,0x1010210001111,[.raw 2 0x1df7f55 10 0x1310224020306013802]⟩,⟨2,46940,0x110101021001,[.raw 2 0x35ddf7d 33 0x19392335053319300f2c022b05271e240a220220021c02145003461b0137020104]⟩,⟨2,73121,0x1010010201111,[.raw 2 0x1df7f55 23 0x643601af2d082b032a281f50160a150a1002ac11013802]⟩,⟨2,52777,0x1100102111100,[.raw 2 0x17df55f 27 0x7d3901963702ac3601962d062b012a0a213c1f781103c213013302]⟩,⟨2,7104,0x1001010120110,[.raw 2 0x1f777d7 33 0x13702010419392335053319300f2c022b05271e240a220220021c02145003461b]⟩,⟨2,0x1a150,0x1001010121100,[.raw 2 0x1f7775f 31 0x13702030419390f380a360f350a340f330a2d022b041e0c1d0a100a013c19]⟩,⟨2,3029,0x1120100111100,[.raw 2 0x17df55f 36 0x193703db3503a931152b012a06d22201be20141d1e1601c81101d2100a0f07cf19013302]⟩,⟨2,28364,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,59089,0x121101010001,[.raw 2 0x375ddfd 33 0x7d39323801c835039030152b062a1e2001aa1d1e1c3c186414501105ee19012d02]⟩,⟨2,70349,0x1001010111200,[.raw 2 0x1f7757f 8 0x137020304013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2920.length) := [(8472,0,0),(16418,0,1),(16034,0,2),(15753,0,3),(16870,0,4),(15991,0,5),(15958,0,6),(15794,0,7),(15875,0,8),(15798,0,9),(16112,0,10),(16397,0,11),(16131,0,12),(15078,1,1),(16088,1,2),(15639,1,3),(15946,1,4),(16297,1,5),(16084,1,6),(15652,1,7),(15943,1,8),(15698,1,9),(16650,1,10),(17471,1,11),(16805,1,12),(0x174302,1,53),(0x737b4,1,57),(8299,2,2),(16357,2,3),(16220,2,4),(15873,2,5),(16646,2,6),(16084,2,7),(15875,2,8),(16774,2,9),(15812,2,10),(15977,2,11),(17003,2,12),(8327,3,3),(16005,3,4),(16220,3,5),(16433,3,6),(16547,3,7),(16424,3,8),(16627,3,9),(15949,3,10),(15560,3,11),(16012,3,12),(0x2cbcd6,3,36),(61500,3,43),(0x679528,3,45),(0x204323,3,48),(0x173429,3,52),(0x96036,3,54),(0x267f78,3,55),(0x8ed98,3,57),(8509,4,4),(15767,4,5),(16196,4,6),(15990,4,7),(15743,4,8),(16302,4,9),(15780,4,10),(15687,4,11),(16237,4,12),(8312,5,5),(15851,5,6),(16385,5,7),(16650,5,8),(15771,5,9),(16665,5,10),(16504,5,11),(15498,5,12),(8356,6,6),(16192,6,7),(15871,6,8),(16866,6,9),(15778,6,10),(15863,6,11),(17045,6,12),(8276,7,7),(16627,7,8),(16336,7,9),(16200,7,10),(15753,7,11),(15595,7,12),(8408,8,8),(15863,8,9),(16579,8,10),(16086,8,11),(15200,8,12),(8603,9,9),(15518,9,10),(15419,9,11),(17089,9,12),(8387,10,10),(16925,10,11),(15669,10,12),(8833,11,11),(16556,11,12),(6927,11,43),(9192,12,12),(0x53266,16,36),(21818,16,43),(0x338ee,16,51),(0x1aadd,16,53),(0x3b63a,16,57),(0x7e92f,17,54),(24458,18,43),(0x67f39,18,45),(35380,18,55),(0x4ca49,20,54),(6391,22,43),(0x30d5f,24,48),(8516,24,52),(0x32caa,24,54),(0x36149,24,55),(21174,29,43),(0x31176,29,45),(0xd959d,29,51),(0xb7d6d,29,54),(0x7554a,31,34),(0x26c69,31,49),(0x648d8,31,53),(0x10d516,34,36),(78490,34,43),(0x2e7867,34,45),(21409,34,52),(21479,35,53),(0x47fa09,36,45),(0x1b31b,36,47),(0xad441,36,48),(0x91d60,36,49),(0x46203,36,50),(0x75dbc,36,51),(1563,43,43),(50500,43,46),(1249,43,48),(4130,43,49),(48388,43,53),(12139,43,57),(0x20454a,45,49),(0x50e95,45,50),(0xdc996,45,51),(31150,46,48),(0x47675,46,51),(0x32a58,48,48),(0x47b01,48,50),(0xb1189,48,51),(82610,48,52),(0x7a8b5,48,54),(0x3f443,49,51),(0x151404,50,52),(0x5c022,50,55),(0x34a14,51,53),(0xd3f74,53,54),(19797,54,56),(0x6c592,54,57),(0x2fed3,56,56),(0x6022d,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(51927,![1,0,-1,2,1,-3,-2,4,1,2,-2,4,0]),(13711,![1,4,0,-2,0,0,0,-2,-2,-1,1,4,3]),(550,![14,38,2,-22,-1,-4,-1,-22,-18,-12,9,40,33]),(392,![3,8,-21,-7,-10,20,-23,4,20,-31,24,19,-40])]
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
theorem conclusion : AffineWireTree.Solves t2920 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2920

namespace W113Vega13.C08.N2922
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2922
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2922.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x632d3,0x11012000011,[.raw 2 0x3d77ff5 8 0x133020136020204]⟩,⟨2,0x24425,0x21011000011,[.raw 2 0x3f75ff5 29 0x133025f355f31042b01b4222820021d0416021328112810040f01c817]⟩,⟨2,0x1a9a0,0x1120100111100,[.raw 2 0x17df55f 29 0x5f355f31042b01b4222820021d0416021328112810040f01c817013302]⟩,⟨2,4376,0x1100102111100,[.raw 2 0x17df55f 8 0x136020204013302]⟩,⟨2,56757,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x18c4b,0x1101021010001,[.raw 2 0x177ddfd 8 0x138020b04012702]⟩,⟨2,41958,0x110101011002,[.raw 2 0x35ddd7f 11 0x1937012b01261907013202]⟩,⟨2,62302,0x1001010110002,[.raw 2 0x1f775ff 10 0x1380222040137020204]⟩,⟨2,3126,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,66326,0x110101001012,[.raw 2 0x35ddf77 11 0x137021932012b01261907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2922.length) := [(2447,0,0),(4995,0,1),(4512,0,2),(4898,0,3),(4585,0,4),(4377,0,5),(4684,0,6),(4591,0,7),(4728,0,8),(5269,0,9),(4258,0,10),(5165,0,11),(4249,0,12),(2279,1,1),(4188,1,2),(5578,1,3),(4122,1,4),(3973,1,5),(4721,1,6),(4869,1,7),(4765,1,8),(0x4a76ee,1,9),(4917,1,10),(4852,1,11),(4455,1,12),(0x3e556,1,17),(0x3ef7d,1,29),(0xbf918,1,48),(0x9ccee,1,49),(3651,2,2),(4206,2,3),(4993,2,4),(4985,2,5),(5012,2,6),(2051,2,7),(6196,2,8),(3831,2,9),(3752,2,10),(3999,2,11),(5959,2,12),(0x1e9119,2,55),(2932,3,3),(5137,3,4),(4481,3,5),(4232,3,6),(4679,3,7),(5218,3,8),(6413,3,9),(3010,3,10),(4977,3,11),(4063,3,12),(0xd00df,3,54),(2348,4,4),(4561,4,5),(4562,4,6),(4108,4,7),(5069,4,8),(3874,4,9),(4759,4,10),(4520,4,11),(4756,4,12),(2572,5,5),(4806,5,6),(4146,5,7),(4530,5,8),(3508,5,9),(4995,5,10),(3735,5,11),(5189,5,12),(2215,6,6),(4407,6,7),(4535,6,8),(4059,6,9),(4962,6,10),(4839,6,11),(4914,6,12),(3688,7,7),(3183,7,8),(5848,7,9),(5297,7,10),(4954,7,11),(3398,7,12),(2908,8,8),(4901,8,9),(3580,8,10),(4124,8,11),(4929,8,12),(2674,9,9),(4501,9,10),(0x9668c,9,11),(4048,9,12),(0x47103a,9,50),(2705,10,10),(4987,10,11),(4437,10,12),(3029,11,11),(4534,11,12),(85870,11,29),(0x251059,11,35),(0x63f92,11,45),(0x3f94d,11,49),(0x7f2ca,11,51),(0x2ec17,11,53),(2825,12,12),(0x140446,12,45),(23611,13,43),(4625,14,43),(21008,16,35),(17499,16,43),(11814,16,45),(0x2c084,16,51),(9360,17,43),(13931,17,50),(0x124012,17,54),(10549,18,43),(15613,19,43),(0x246f4,19,45),(3085,20,43),(6465,22,43),(0x4090f,24,50),(0x6d161,24,55),(10997,28,43),(0x380b8,29,31),(8129,29,43),(56437,29,50),(0x1544a4,29,54),(0x715d1,30,49),(0xbd10a,30,55),(0x12ae85,31,34),(0x9e4b7,31,49),(0x1d964,31,53),(1488,33,43),(0x6877b5,34,36),(0x2c9b2a,34,45),(0x53c49,34,52),(0xd9a1c,34,54),(0xe67b3,34,56),(0x22a800,35,36),(35703,35,43),(0x2021c7,35,50),(85006,35,54),(0x18234e,36,49),(0x8a1a1,36,53),(13206,43,53),(0x456ed,44,50),(0x5252b,45,53),(0x1396fe,45,54),(0x113e28,49,52),(0x2d56e,49,54),(0x4dd33,50,51),(0xee8f8,50,53),(0x5d751,52,55),(0xeb77f,54,55),(0x6a4c0,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1375,![0,0,3,-4,0,1,2,-4,0,-2,1,-1,2]),(274,![4,3,-35,40,0,-14,-20,38,-4,25,-11,8,-17]),(59,![4,4,40,7,4,-2,13,-35,-17,-9,4,4,18]),(153,![6,22,-7,-14,1,-4,31,-11,-4,40,-23,0,-7]),(108,![6,-1,34,22,6,-25,-13,-15,40,23,-25,-3,6]),(0x2dee0,![1,0,-3,-1,-1,-2,0,3,1,4,-1,1,-3]),(292,![7,4,-27,-5,-8,-16,-4,35,5,40,-11,11,-35]),(689,![0,2,-38,0,-3,-5,-10,40,-24,6,16,16,-9]),(542,![9,11,8,24,8,-8,-7,-9,-5,3,-9,40,11]),(1867,![0,2,1,-4,1,2,0,0,-1,4,-3,1,0]),(805,![5,-22,-8,37,-11,-22,3,-2,12,-40,25,-9,3]),(2351,![15,3,-12,-8,-15,-22,40,-13,4,14,1,10,-17]),(1050,![5,-1,40,-5,8,-2,7,-35,-3,-8,-7,34,26]),(472,![2,5,4,40,5,6,-11,-10,18,8,-24,-10,0]),(1233,![9,-2,-22,37,-8,-40,19,-12,19,-39,35,25,-17]),(305,![21,24,-11,-4,-11,-17,30,-7,-6,40,-16,15,-14])]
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
theorem conclusion : AffineWireTree.Solves t2922 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2922

namespace W113Vega13.C08.N2923
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2923
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2923.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x479f2,0x21011000011,[.raw 2 0x3f75ff5 36 0x13302048d3803f43501fa3101fa2d1f2b0a2a01290a2603c2220a1601d2116e0f088119]⟩,⟨2,0x3e31c,0x11012000011,[.raw 2 0x3d77ff5 8 0x133020136020204]⟩,⟨2,27913,0x1100102111100,[.raw 2 0x17df55f 8 0x136020204013302]⟩,⟨2,0x22743,0x1120100111100,[.raw 2 0x17df55f 36 0x48d3803f43501fa3101fa2d1f2b0a2a01290a2603c2220a1601d2116e0f088119013302]⟩,⟨2,23982,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102012c02]⟩,⟨2,0x288c6,0x110101001012,[.raw 2 0x35ddf77 11 0x137021932012b01261907]⟩,⟨2,89274,0x1001011020011,[.raw 2 0x1f75ff5 11 0x134021938012b01261907]⟩,⟨2,3511,0x1001011210001,[.raw 2 0x1f75dfd 26 0x196361932019630072b0226461932180a173c1502de13013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2923.length) := [(997,0,0),(3735,0,1),(2559,0,2),(2539,0,3),(3697,0,4),(3309,0,5),(2598,0,6),(3169,0,7),(3019,0,8),(2555,0,9),(3257,0,10),(2373,0,11),(3405,0,12),(1161,1,1),(3349,1,2),(3189,1,3),(2360,1,4),(2722,1,5),(3278,1,6),(2843,1,7),(3060,1,8),(3098,1,9),(2782,1,10),(3316,1,11),(2691,1,12),(0x120972,1,48),(0x12daed,1,50),(1439,2,2),(2566,2,3),(3492,2,4),(3045,2,5),(2929,2,6),(2844,2,7),(2905,2,8),(2670,2,9),(3089,2,10),(2578,2,11),(3273,2,12),(0x65318,2,48),(1295,3,3),(3166,3,4),(3385,3,5),(2915,3,6),(3228,3,7),(3561,3,8),(2656,3,9),(2791,3,10),(2146,3,11),(2885,3,12),(0xe27ca,3,36),(1110,4,4),(2647,4,5),(3288,4,6),(2918,4,7),(3234,4,8),(3094,4,9),(2810,4,10),(3352,4,11),(2576,4,12),(1339,5,5),(2937,5,6),(2953,5,7),(2460,5,8),(3327,5,9),(3064,5,10),(3632,5,11),(2866,5,12),(1421,6,6),(2885,6,7),(2429,6,8),(2893,6,9),(3270,6,10),(3112,6,11),(3399,6,12),(0x7005f,6,56),(1490,7,7),(2907,7,8),(3210,7,9),(2827,7,10),(3110,7,11),(2771,7,12),(594,8,8),(3371,8,9),(3644,8,10),(4231,8,11),(3527,8,12),(1262,9,9),(3012,9,10),(2368,9,11),(3098,9,12),(1260,10,10),(2540,10,11),(2593,10,12),(733,11,11),(2868,11,12),(0x99e7e,11,24),(0x2d3f3,11,29),(0xe4a76,11,34),(0x13c8f5,11,35),(0x1c9d4,11,44),(0x2e065,11,48),(0x34cf74,11,49),(1296,12,12),(0x4860b,12,43),(0x5c34db,12,45),(30858,14,17),(0x74e8a,14,54),(0x425df,14,56),(21207,15,43),(8048,16,43),(0x2b80d,16,45),(0xc136e,17,50),(0x15e166,17,54),(0x507b2,17,55),(9971,18,43),(12249,19,43),(0x24c74,21,56),(72889,22,56),(25404,23,56),(87238,24,45),(0x58f77,24,50),(0x2e63b,24,55),(71707,29,30),(0x26878,29,31),(0x86ac7,29,50),(0x7b39f,29,52),(0x79670,29,54),(0x56d7f,30,34),(0x6c9ea,30,49),(0x27eab,30,53),(19732,30,55),(0xa3c8b,31,34),(0xaef69,31,49),(35768,31,53),(0x7df1a,31,55),(0x2bb1a,31,56),(23735,32,43),(0x5eee7,32,54),(0xbd0c3,32,56),(3892,33,43),(0x71a79f,34,36),(0xc3e1d,34,45),(0x18aeec,34,52),(0x6a975,35,36),(0x205e0,35,43),(0x2c23dc,35,50),(0x459af,35,56),(8197,36,43),(0x3c597,36,44),(0x1e2a3,36,45),(0x12cc17,36,53),(0x5c841,36,54),(15265,43,45),(42000,43,53),(11092,43,54),(21534,43,56),(0xb771d,44,55),(0x324da,45,50),(0x11e23b,45,54),(0x81c8f,45,56),(43069,48,56),(0x2df73,49,50),(0x67612,49,54),(0xae8c5,50,52),(0x3b8bd,50,53),(0xc7e0c,51,54),(0x77991,52,55),(0x144e03,53,54),(0x274f21,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1a2d7,![0,1,-3,2,1,-1,-3,4,0,1,-2,3,-1]),(1163,![1,-8,-40,26,-6,13,-28,34,4,12,-6,0,-24]),(315,![33,-29,18,2,-34,-2,24,-4,40,6,-25,-6,-28]),(728,![8,-25,-1,-9,-16,2,-5,20,-4,-40,20,-1,15]),(49,![20,-13,11,22,-13,-18,-2,-5,-33,17,9,40,1])]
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
theorem conclusion : AffineWireTree.Solves t2923 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2923

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve2923 : AffineWireTree.Solves t2923 goal := N2923.conclusion
theorem solve2922 : AffineWireTree.Solves t2922 goal := N2922.conclusion
theorem solve2921 : AffineWireTree.Solves t2921 goal := AffineWireTree.combine t2921 l2921 goal solve2922 solve2923
theorem solve2920 : AffineWireTree.Solves t2920 goal := N2920.conclusion
theorem solve2919 : AffineWireTree.Solves t2919 goal := N2919.conclusion
theorem solve2918 : AffineWireTree.Solves t2918 goal := AffineWireTree.combine t2918 l2918 goal solve2919 solve2920
theorem solve2917 : AffineWireTree.Solves t2917 goal := N2917.conclusion
theorem solve2916 : AffineWireTree.Solves t2916 goal := N2916.conclusion
theorem solve2915 : AffineWireTree.Solves t2915 goal := AffineWireTree.combine t2915 l2915 goal solve2916 solve2917
theorem solve2914 : AffineWireTree.Solves t2914 goal := N2914.conclusion
theorem solve2913 : AffineWireTree.Solves t2913 goal := AffineWireTree.combine t2913 l2913 goal solve2914 solve2915
theorem solve2912 : AffineWireTree.Solves t2912 goal := AffineWireTree.combine t2912 l2912 goal solve2913 solve2918
theorem solve2911 : AffineWireTree.Solves t2911 goal := AffineWireTree.combine t2911 l2911 goal solve2912 solve2921
theorem solve2910 : AffineWireTree.Solves t2910 goal := N2910.conclusion
theorem solve2909 : AffineWireTree.Solves t2909 goal := N2909.conclusion
theorem solve2908 : AffineWireTree.Solves t2908 goal := AffineWireTree.combine t2908 l2908 goal solve2909 solve2910
theorem solve2907 : AffineWireTree.Solves t2907 goal := N2907.conclusion
theorem solve2906 : AffineWireTree.Solves t2906 goal := AffineWireTree.combine t2906 l2906 goal solve2907 solve2908
theorem solve2905 : AffineWireTree.Solves t2905 goal := N2905.conclusion
theorem solve2904 : AffineWireTree.Solves t2904 goal := AffineWireTree.combine t2904 l2904 goal solve2905 solve2906
theorem solve2903 : AffineWireTree.Solves t2903 goal := N2903.conclusion
theorem solve2902 : AffineWireTree.Solves t2902 goal := N2902.conclusion
theorem solve2901 : AffineWireTree.Solves t2901 goal := AffineWireTree.combine t2901 l2901 goal solve2902 solve2903
theorem solve2900 : AffineWireTree.Solves t2900 goal := N2900.conclusion
theorem solve2899 : AffineWireTree.Solves t2899 goal := AffineWireTree.combine t2899 l2899 goal solve2900 solve2901
theorem solve2898 : AffineWireTree.Solves t2898 goal := AffineWireTree.combine t2898 l2898 goal solve2899 solve2904
theorem solve2897 : AffineWireTree.Solves t2897 goal := N2897.conclusion
theorem solve2896 : AffineWireTree.Solves t2896 goal := N2896.conclusion
theorem solve2895 : AffineWireTree.Solves t2895 goal := N2895.conclusion
theorem solve2894 : AffineWireTree.Solves t2894 goal := AffineWireTree.combine t2894 l2894 goal solve2895 solve2896
theorem solve2893 : AffineWireTree.Solves t2893 goal := N2893.conclusion
theorem solve2892 : AffineWireTree.Solves t2892 goal := AffineWireTree.combine t2892 l2892 goal solve2893 solve2894
theorem solve2891 : AffineWireTree.Solves t2891 goal := N2891.conclusion
theorem solve2890 : AffineWireTree.Solves t2890 goal := AffineWireTree.combine t2890 l2890 goal solve2891 solve2892
theorem solve2889 : AffineWireTree.Solves t2889 goal := AffineWireTree.combine t2889 l2889 goal solve2890 solve2897
theorem solve2888 : AffineWireTree.Solves t2888 goal := N2888.conclusion
theorem solve2887 : AffineWireTree.Solves t2887 goal := N2887.conclusion
theorem solve2886 : AffineWireTree.Solves t2886 goal := AffineWireTree.combine t2886 l2886 goal solve2887 solve2888
theorem solve2885 : AffineWireTree.Solves t2885 goal := N2885.conclusion
theorem solve2884 : AffineWireTree.Solves t2884 goal := AffineWireTree.combine t2884 l2884 goal solve2885 solve2886
theorem solve2883 : AffineWireTree.Solves t2883 goal := N2883.conclusion
theorem solve2882 : AffineWireTree.Solves t2882 goal := AffineWireTree.combine t2882 l2882 goal solve2883 solve2884
theorem solve2881 : AffineWireTree.Solves t2881 goal := AffineWireTree.combine t2881 l2881 goal solve2882 solve2889
theorem solve2880 : AffineWireTree.Solves t2880 goal := AffineWireTree.combine t2880 l2880 goal solve2881 solve2898
theorem solve2879 : AffineWireTree.Solves t2879 goal := AffineWireTree.combine t2879 l2879 goal solve2880 solve2911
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
    have v2879 : Valid t2879 x := by
      refine push_valid 38 t2791 ⟨negLinear l2791, true⟩ x v2791 ?_
      change 0 < evalLinear (negLinear l2791) x
      rw [evalLinear_neg, e2791]
      exact neg_pos.mpr (hneg 679 (by decide))
    exact solve2879 x (fun j => hw.nonneg _) (weights_mass w hw) v2879
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1.H2 := W113Vega13.PhysicalCase.solution
