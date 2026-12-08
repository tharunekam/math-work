import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1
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
def t9881 := AffineClosure.negative t9703 l9703
def l9881 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t10047 := AffineClosure.negative t9881 l9881
def l10047 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,1,1]
def t10048 := AffineClosure.positive t10047 l10047
def l10048 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t10049 := AffineClosure.positive t10048 l10048
def l10049 : Linear 13 := ![1,1,-1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t10050 := AffineClosure.positive t10049 l10049
def l10050 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t10051 := AffineClosure.positive t10050 l10050
def l10051 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t10052 := AffineClosure.positive t10051 l10051
def t10053 := AffineClosure.negative t10051 l10051
def l10053 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t10054 := AffineClosure.positive t10053 l10053
def l10054 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t10055 := AffineClosure.positive t10054 l10054
def t10056 := AffineClosure.negative t10054 l10054
def t10057 := AffineClosure.negative t10053 l10053
def t10058 := AffineClosure.negative t10050 l10050
def l10058 : Linear 13 := ![1,1,-1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t10059 := AffineClosure.positive t10058 l10058
def t10060 := AffineClosure.negative t10058 l10058
def t10061 := AffineClosure.negative t10049 l10049
def l10061 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t10062 := AffineClosure.positive t10061 l10061
def l10062 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t10063 := AffineClosure.positive t10062 l10062
def l10063 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t10064 := AffineClosure.positive t10063 l10063
def l10064 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t10065 := AffineClosure.positive t10064 l10064
def t10066 := AffineClosure.negative t10064 l10064
def t10067 := AffineClosure.negative t10063 l10063
def l10067 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t10068 := AffineClosure.positive t10067 l10067
def l10068 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t10069 := AffineClosure.positive t10068 l10068
def t10070 := AffineClosure.negative t10068 l10068
def t10071 := AffineClosure.negative t10067 l10067
def t10072 := AffineClosure.negative t10062 l10062
def t10073 := AffineClosure.negative t10061 l10061
def l10073 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t10074 := AffineClosure.positive t10073 l10073
def l10074 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t10075 := AffineClosure.positive t10074 l10074
def l10075 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t10076 := AffineClosure.positive t10075 l10075
def t10077 := AffineClosure.negative t10075 l10075
def l10077 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t10078 := AffineClosure.positive t10077 l10077
def l10078 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t10079 := AffineClosure.positive t10078 l10078
def t10080 := AffineClosure.negative t10078 l10078
def t10081 := AffineClosure.negative t10077 l10077
def t10082 := AffineClosure.negative t10074 l10074
def l10082 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t10083 := AffineClosure.positive t10082 l10082
def t10084 := AffineClosure.negative t10082 l10082
def t10085 := AffineClosure.negative t10073 l10073
def t10086 := AffineClosure.negative t10048 l10048
def l10086 : Linear 13 := ![1,1,1,-1,1,-1,1,-1,-1,-1,1,1,1]
def t10087 := AffineClosure.positive t10086 l10086
def l10087 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,1]
def t10088 := AffineClosure.positive t10087 l10087
def l10088 : Linear 13 := ![1,1,-1,-1,1,-1,-1,1,-1,1,-1,-1,1]
def t10089 := AffineClosure.positive t10088 l10088
def l10089 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t10090 := AffineClosure.positive t10089 l10089
def l10090 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t10091 := AffineClosure.positive t10090 l10090
def t10092 := AffineClosure.negative t10090 l10090
def t10093 := AffineClosure.negative t10089 l10089
def t10094 := AffineClosure.negative t10088 l10088
def l10094 : Linear 13 := ![1,-1,-1,-1,1,1,1,-1,1,-1,-1,1,-1]
def t10095 := AffineClosure.positive t10094 l10094
def l10095 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t10096 := AffineClosure.positive t10095 l10095
def t10097 := AffineClosure.negative t10095 l10095
def t10098 := AffineClosure.negative t10094 l10094
def l10098 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t10099 := AffineClosure.positive t10098 l10098
def t10100 := AffineClosure.negative t10098 l10098
def t10101 := AffineClosure.negative t10087 l10087
def l10101 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t10102 := AffineClosure.positive t10101 l10101
def t10103 := AffineClosure.negative t10101 l10101
def l10103 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t10104 := AffineClosure.positive t10103 l10103
def l10104 : Linear 13 := ![1,1,-1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t10105 := AffineClosure.positive t10104 l10104
def l10105 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t10106 := AffineClosure.positive t10105 l10105
def t10107 := AffineClosure.negative t10105 l10105
def l10107 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t10108 := AffineClosure.positive t10107 l10107
def t10109 := AffineClosure.negative t10107 l10107
def t10110 := AffineClosure.negative t10104 l10104
def l10110 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,-1]
def t10111 := AffineClosure.positive t10110 l10110
def t10112 := AffineClosure.negative t10110 l10110
def l10112 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t10113 := AffineClosure.positive t10112 l10112
def t10114 := AffineClosure.negative t10112 l10112
def l10114 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t10115 := AffineClosure.positive t10114 l10114
def l10115 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t10116 := AffineClosure.positive t10115 l10115
def l10116 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t10117 := AffineClosure.positive t10116 l10116
def t10118 := AffineClosure.negative t10116 l10116
def l10118 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t10119 := AffineClosure.positive t10118 l10118
def l10119 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t10120 := AffineClosure.positive t10119 l10119
def t10121 := AffineClosure.negative t10119 l10119
def t10122 := AffineClosure.negative t10118 l10118
def t10123 := AffineClosure.negative t10115 l10115
def t10124 := AffineClosure.negative t10114 l10114
def t10125 := AffineClosure.negative t10103 l10103
def t10126 := AffineClosure.negative t10086 l10086
def l10126 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t10127 := AffineClosure.positive t10126 l10126
def l10127 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t10128 := AffineClosure.positive t10127 l10127
def l10128 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t10129 := AffineClosure.positive t10128 l10128
def l10129 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t10130 := AffineClosure.positive t10129 l10129
def l10130 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t10131 := AffineClosure.positive t10130 l10130
def l10131 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t10132 := AffineClosure.positive t10131 l10131
def t10133 := AffineClosure.negative t10131 l10131
def t10134 := AffineClosure.negative t10130 l10130
def t10135 := AffineClosure.negative t10129 l10129
def l10135 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,-1,-1,-1]
def t10136 := AffineClosure.positive t10135 l10135
def t10137 := AffineClosure.negative t10135 l10135
def t10138 := AffineClosure.negative t10128 l10128
def l10138 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t10139 := AffineClosure.positive t10138 l10138
def l10139 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t10140 := AffineClosure.positive t10139 l10139
def t10141 := AffineClosure.negative t10139 l10139
def t10142 := AffineClosure.negative t10138 l10138
def t10143 := AffineClosure.negative t10127 l10127
def l10143 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t10144 := AffineClosure.positive t10143 l10143
def l10144 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t10145 := AffineClosure.positive t10144 l10144
def l10145 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t10146 := AffineClosure.positive t10145 l10145
def t10147 := AffineClosure.negative t10145 l10145
def t10148 := AffineClosure.negative t10144 l10144
def t10149 := AffineClosure.negative t10143 l10143
def l10149 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t10150 := AffineClosure.positive t10149 l10149
def t10151 := AffineClosure.negative t10149 l10149
def t10152 := AffineClosure.negative t10126 l10126
def l10152 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t10153 := AffineClosure.positive t10152 l10152
def l10153 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t10154 := AffineClosure.positive t10153 l10153
def t10155 := AffineClosure.negative t10153 l10153
def t10156 := AffineClosure.negative t10152 l10152
end W113Vega13.C00

namespace W113Vega13.C00.N10052
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10052
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10052.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x122855e4,0x11021000011,[.raw 2 0x3d7dff5 10 0x1320201330224020206]⟩,⟨2,0xdd409b6,0x1001020111000,[.raw 2 0x1f7f57f 21 0x137023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x1090246c,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩,⟨2,0x2c98cb1,0x1100120111100,[.raw 2 0x17df55f 10 0x1330224020206013202]⟩,⟨2,0x185862e,0x110021000111,[.raw 2 0x35fdfd5 30 0x12e0201b93719351931012802270196240a1f2c1d36180e170e10028e17]⟩,⟨2,0xbecfe7,0x1001120111000,[.raw 2 0x1f5f57f 30 0x1b93719351931012802270196240a1f2c1d36180e170e10028e17012e02]⟩,⟨2,0x3eb198f,0x111021000011,[.raw 2 0x357dff5 12 0x132020b0401370224020206]⟩,⟨2,0x21549a6,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10052.length) := [(54523,0,0),(0x1a656,0,1),(0x1a794,0,2),(0x1a7cd,0,3),(0x1a1c8,0,4),(0x1a12c,0,5),(0x1a373,0,6),(0x1a394,0,7),(0x1a87d,0,8),(0x1a616,0,9),(0x1a116,0,10),(0x1a4f8,0,11),(0x1a3fe,0,12),(53835,1,1),(0x1a42c,1,2),(0x1a609,1,3),(0x1a3de,1,4),(0x1a320,1,5),(0x1a4e3,1,6),(0x1a42a,1,7),(0x1a5c5,1,8),(0x1a574,1,9),(0x1a378,1,10),(0x1a344,1,11),(0x1a468,1,12),(54242,2,2),(0x1a4fd,2,3),(0x1a0a7,2,4),(0x1a616,2,5),(0x1a3f8,2,6),(0x1a448,2,7),(0x1a4d1,2,8),(0x1a37f,2,9),(0x1a353,2,10),(0x1a817,2,11),(0xe3f1e507,2,12),(0x1b293c0,2,39),(0x12d73ed,2,42),(54213,3,3),(0x1a47a,3,4),(0x1a051,3,5),(0x1a411,3,6),(0x1a3b3,3,7),(0x1a865,3,8),(0x1a70f,3,9),(0x1a17c,3,10),(0x1a1ee,3,11),(0x1a440,3,12),(0x27d9c096,3,29),(54227,4,4),(0x1a358,4,5),(0x1a607,4,6),(0x1a46c,4,7),(0x1a3cc,4,8),(0x1a542,4,9),(0x1a62c,4,10),(0x1a0a0,4,11),(0x1a4a0,4,12),(54546,5,5),(0x1a3fb,5,6),(0x1a595,5,7),(0x1a04f,5,8),(0x1a0ff,5,9),(0x1a73b,5,10),(0x1a94a,5,11),(0x1a4d9,5,12),(53759,6,6),(0x1a497,6,7),(0x1a462,6,8),(0x1a4b2,6,9),(0x1a46d,6,10),(0x1a3c5,6,11),(0x1a48b,6,12),(53857,7,7),(0x1a3a6,7,8),(0x1a407,7,9),(0x1a525,7,10),(0x1a4fa,7,11),(0x1a4ae,7,12),(54252,8,8),(0x1a731,8,9),(0x1a185,8,10),(0x1a26b,8,11),(0x1a42e,8,12),(54113,9,9),(0x1a2be,9,10),(0x1a12d,9,11),(0x1a472,9,12),(54113,10,10),(0x1a574,10,11),(0x1a4ad,10,12),(0x187b53ab,10,17),(54536,11,11),(0x1a460,11,12),(0x12dc891cd,12,12),(0x337e042f,12,17),(0x1fbd60b7,12,29),(0x13c03aea,12,32),(0x218f80a6,12,33),(0x9bd0acd4,12,34),(0x90a0bb4,12,35),(0x27ea2806,12,44),(0x653248d6,12,49),(0x91abfd2c,12,52),(0x11bf78d2c,12,55),(0x66087e,14,14),(0x70cc424,14,17),(0xd8850b6,14,32),(0x99ffda0,14,33),(0x1d5dfddb,14,36),(0xd1e232,14,39),(0x14e6cecc,14,50),(0x536dbd22,14,53),(0x1675f67,15,17),(0x12a57823,17,29),(0x7bc2289,17,34),(0xc1232b,17,46),(0xe1da98d,17,47),(0x1dee52bb,17,48),(0x466daa7,17,52),(0x494ac76,17,53),(0x1c9b39c,18,29),(0xdc39c7,19,29),(0xab5ad4c,20,36),(0x289e7ab6,24,34),(0xa96da32,24,53),(0x11540d6,24,54),(0x5072ca8,25,29),(0x18ea53d7,25,44),(0xe79ec04,25,49),(0x3a63fb3,25,53),(0x78b5b6,29,33),(0x164db156,29,35),(0x28230ffb,29,36),(0x2d02500f,29,53),(0xb6fc84d,29,55),(0x3d374b4,32,32),(0x15b741,32,49),(0x113932ab,32,55),(0x350976,33,39),(0x105662f9,33,44),(0x29fd78db,33,53),(0x2376c71a8,34,36),(0x8f4caca4,34,52),(0xafde948a,34,55),(0x4114f90,36,39),(0xbb15f3,36,42),(0xd06bbf6c,36,44),(0xd48ffb3,36,48),(0x362d6bbc,36,49),(0x113b4c6d,36,53),(0xbe8f7b,39,46),(0xb05536,39,52),(0xd46847,43,49),(0x72ce7b57,44,46),(0x32d3ad9,46,49),(0x642e938,47,49),(0x39de0229,48,53),(0x1cf2f306,49,54),(0x4a953731,49,55),(0xa59c8b1,50,50),(0x1a82652c,50,53),(0x320648bc,53,53),(0x3058dc14,53,54),(0x681a3328,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x66982,![14,-29,-15,13,-40,21,35,-2,-3,-7,14,-9,0]),(0x2daff32,![1,-2,1,-2,-1,1,-3,1,1,-1,1,4,0]),(0xaf6a8,![40,11,24,25,-25,-21,-6,-6,31,12,-26,3,-3]),(0xda66049,![1,0,1,1,2,-2,-4,1,0,1,-1,2,0]),(0xb03f9,![3,10,25,-9,-21,-4,-8,2,40,-3,-9,-10,0]),(0x47174,![1,8,-24,19,24,-35,5,-4,18,23,-9,-40,0]),(0xa5ee36,![1,-4,-1,-3,4,4,-2,-1,2,-3,0,-3,0])]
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
theorem conclusion : AffineWireTree.Solves t10052 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10052

namespace W113Vega13.C00.N10055
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10055
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10055.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x1dd13bb144fa00,0x11021000011,[.raw 2 0x3d7dff5 21 0x1320205390a33052e1e24021a02180411020f1411]⟩,⟨2,0xcd78e1b530394,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩,⟨2,0x1aaac9d46daa,0x110020000111,[.raw 2 0x35fffd5 21 0x1390205330a32052c142402200219021804110a11]⟩,⟨2,0x3b54dd80cc900,0x110101000112,[.raw 2 0x35ddfd7 6 0x13702012d02]⟩,⟨2,0x7794469ba5dbc,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013702]⟩,⟨2,0x11ca224740709a,0x110010000112,[.raw 2 0x35f7fd7 8 0x139020131020604]⟩,⟨2,0x73628e1147448,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10055.length) := [(0x494b32803f3df0,6,32),(0x1b4ec6e0b801f8,12,13),(0x6f84bba13ae48,12,30),(0x85d05b6dfe4b0,12,32),(0x45a9e8e96bdcc8,12,33),(0x4d2a46d7b20d8,12,40),(0x577823a844e78,12,41),(0xa06507dcefbc0,13,32),(0x6a11b924e4418,13,54),(0xf63982779ea0,14,53),(0x1c82b1b9592b08,14,54),(0x177a5c4ae1118,15,33),(0x258b04031d6070,15,57),(0x476a5a5899cec,16,24),(0x1648831a4eafd8,16,44),(0x4a39597be289e,16,57),(0x2d2d87036ef460,17,29),(0xbddc5e68f500,17,39),(0x35ff2021db5e4,17,51),(0x14d501eb6d61f0,17,53),(0x23588bbb8dc3a0,17,56),(0x19d94581d3b760,17,57),(0x15d16012fc7e4,18,24),(0x1a8eecf31ce28,18,29),(0xbc5cc1632e8f4,18,44),(0x10693143e6574c,18,50),(0xe82bd0549a20c,18,53),(0x1b2f061e8fa70,20,36),(0x98859b8a868780,22,36),(0x7cba86e60250c,24,29),(0xef3b6982244fc,24,34),(0x682a6f3c308b24,24,36),(0x9ce07263f5296,24,48),(0x292d160617aa8,24,49),(0x6f7bbb2f55b7e,24,51),(0x2f876b9189e,24,52),(0x3a64534a3b790,24,57),(0x1d190bb518e544,25,29),(0x4b5fb870cc23c,25,32),(0x733da20186688,25,43),(0x343deb35c3776e,25,44),(0xec1e6867b8daa,25,50),(0x22cd0be92ffb86,25,53),(0x11b10d074b6fc8,26,51),(0x10391b22737af4,26,53),(0x27e80a98d89606,26,54),(0x4cf3af924cbf8,26,57),(0x10cabce73cd5c8,29,31),(0x99395e9579368,29,33),(0x4ff37d88ff1178,29,36),(0x3c5d89dbb80fc,29,51),(0x4b3eb49e381f8,29,53),(0x123196a3f283c,29,54),(0x4068e95c623e52,29,57),(0x12e1e00096580,30,44),(0x729176004a20c,31,56),(0x14ea8be80451a0,32,32),(0x2945d8a19d56c8,32,36),(0x2c94b80f05b1fc,32,43),(0x363c4306ef234,32,46),(0x380ec0863c9474,32,51),(0x106704d48c3980,33,34),(0x294298b4056168,33,44),(0x3fa965cf143ac,33,51),(0xf9e36fd2bc8c0,33,53),(0x147d4735696550,34,51),(0xc79c513b7c01a,34,57),(0xc90c46cfcb0,36,40),(0x47910f6a1bd28,36,41),(0x43003524f6636,38,54),(0x2a2dbc07f349,39,54),(0x1f6a41f38f516,40,44),(0x1f5cd10222d73e,43,43),(0x1315cbc37595e2,43,50),(0xe7351354ea342,47,49),(0x106ae60b0514f2,48,54),(0x11ebe3a8c5750e,49,50),(0x9daf5c39a5d2a4,49,51),(0x63f05ceb3ed5d6,50,50),(0x20863dd84db2ac,51,54),(0x53aeaa01db760,52,56),(0xa54d9d887e121,54,54),(0x369d4993776b21,54,57),(0x5d98e0deb97dc7,56,57),(0x2ecb5f89bf0102,57,57)]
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
theorem conclusion : AffineWireTree.Solves t10055 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10055

namespace W113Vega13.C00.N10056
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10056
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10056.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x6c10f,0x11021000011,[.raw 2 0x3d7dff5 10 0x1320201330224020206]⟩,⟨2,0x1bf46,0x1001210111000,[.raw 2 0x1f7757f 21 0xa390f330a32052c1e240a22021d08181e11013702]⟩,⟨2,85193,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013702]⟩,⟨2,94466,0x110010002111,[.raw 2 0x35f7fd5 6 0x13402013902]⟩,⟨2,0x1bd75,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩,⟨2,64316,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013902]⟩,⟨2,84847,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10056.length) := [(11115,0,0),(22531,0,1),(23195,0,2),(22992,0,3),(22770,0,4),(22638,0,5),(22488,0,6),(22253,0,7),(22342,0,8),(22323,0,9),(22943,0,10),(22493,0,11),(22811,0,12),(11275,1,1),(22617,1,2),(22610,1,3),(22578,1,4),(22566,1,5),(22546,1,6),(22530,1,7),(22539,1,8),(22520,1,9),(22608,1,10),(22559,1,11),(0x1636b7,1,12),(0x74351,1,17),(0x747f2,1,45),(0xe484d,1,46),(10661,2,2),(21753,2,3),(22160,2,4),(22422,2,5),(22676,2,6),(23122,2,7),(22987,2,8),(22980,2,9),(21832,2,10),(22680,2,11),(22070,2,12),(71768,2,51),(10993,3,3),(22283,3,4),(22439,3,5),(22627,3,6),(22953,3,7),(22850,3,8),(22845,3,9),(22079,3,10),(22663,3,11),(22221,3,12),(0xd0d94,3,44),(11208,4,4),(22504,4,5),(22602,4,6),(22757,4,7),(22692,4,8),(22690,4,9),(22322,4,10),(22596,4,11),(0xf714b,4,12),(11266,5,5),(22584,5,6),(22637,5,7),(22607,5,8),(22613,5,9),(22472,5,10),(22582,5,11),(22491,5,12),(11264,6,6),(22521,6,7),(22542,6,8),(22524,6,9),(22592,6,10),(22554,6,11),(22600,6,12),(0x78f1b,6,50),(11140,7,7),(22352,7,8),(22373,7,9),(22898,7,10),(22492,7,11),(22808,7,12),(11201,8,8),(22403,8,9),(22826,8,10),(22516,8,11),(22718,8,12),(11204,9,9),(22829,9,10),(22509,9,11),(22736,9,12),(11055,10,10),(22630,10,11),(22268,10,12),(11273,11,11),(22608,11,12),(11183,12,12),(0x406f6,12,32),(0x444d65,12,34),(0x149c55,12,35),(0x18cb7d,12,36),(0x26b268,12,44),(3578,12,47),(0x26fc01,12,51),(46635,12,52),(0x38bce,13,35),(0x270d5,16,36),(37597,16,52),(0x4f790,17,29),(51345,17,47),(0x27e62,17,53),(0x68957,17,56),(54512,24,24),(0x5487a,24,34),(0x7c77d,24,36),(0x7450f,24,51),(0x1b196,24,52),(0x9745b,24,53),(0x4ea54,24,54),(38798,24,56),(0x4519a,25,29),(0x3e287,25,32),(0xd0264,25,44),(0xc6772,25,53),(0x55ab6,25,55),(0x138eda,29,36),(16226,29,45),(21195,29,46),(0xa6acd,29,52),(22631,29,53),(0x2140f,32,32),(0x56d22,32,35),(0x18fb28,32,36),(0x32c42,32,43),(2955,32,44),(0x32d03,32,51),(19295,32,54),(38129,33,36),(0x2136c,33,44),(73332,33,51),(0x4079a,33,53),(0x47b9fd,34,36),(0x15a88f,34,51),(0x30ef74,34,52),(0x94dab,35,47),(0x1bfa7,35,54),(0x22778d,36,36),(0x30b792,36,44),(0x8d8c8,36,49),(0x19af18,36,52),(0x412fa0,36,56),(5051,38,54),(0x6a4c0,43,50),(0xe6476,44,46),(5357,44,57),(0x22068,45,56),(0x3a224,46,54),(0x926a8,46,56),(0xb7c05,48,53),(0x12d12b,49,51),(0x3002a,50,50),(0x4343b,50,54),(0x229cc,50,57),(0xb2fec,51,52),(0x58d34,51,54),(9289,51,56),(0xa3820,52,52),(0x56fcd,52,54),(0x9b2f6,52,56),(10495,53,53),(414,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(77912,![0,3,3,-3,2,-1,-4,-1,2,2,-2,2,0]),(697,![21,2,-40,-27,-13,-5,3,19,14,14,-24,4,-16])]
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
theorem conclusion : AffineWireTree.Solves t10056 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10056

namespace W113Vega13.C00.N10057
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10057
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10057.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1e14818e2fa125ea,0x11021000011,[.raw 2 0x3d7dff5 10 0x1320201330224020206]⟩,⟨2,0x9b134e71329ea9a,0x11012000011,[.raw 2 0x3d77ff5 10 0x132020138020c020206]⟩,⟨2,0x2b43b05eece38240,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020138020204]⟩,⟨2,0x35ef546fdb0772a,0x1100120111100,[.raw 2 0x17df55f 10 0x1330224020206013202]⟩,⟨2,0x228a442d76bc88ca,0x1001210111000,[.raw 2 0x1f7757f 19 0xa380535052c052b021d0618020f0f0f013702]⟩,⟨2,0x2477ce7010ac85e,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013702]⟩,⟨2,0x6ab25d99221bb1e,0x1011010200111,[.raw 2 0x1d77fd5 10 0x130020c020a06013802]⟩,⟨2,0x41a73dfaf7d9f58,0x11010200111,[.raw 2 0x3d77fd5 10 0x130020a040138020c04]⟩,⟨2,0x1f053fee3ea5f1b0,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013502]⟩,⟨2,0x6cdca8e1648bf80,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10057.length) := [(0x16d8fce626939ba,4,39),(0xc5885ab480da7324,10,56),(0xa9a241e1900d5e8,12,13),(0x488ddcaf7b640b8,12,16),(0x5085cc7eb146eac4,12,25),(0x37e0613a443dbeac,12,26),(0x10a8c7b6fdb42a,13,39),(0x341d5b6b70cff588,14,29),(0x15238823d3cb208e,14,44),(0x51b8bcd9d21c6560,14,51),(0x897ce63e5ed399e,14,53),(0x699d8c16eabaaccc,15,36),(0x4bedbe2d584d675a,15,44),(0x2b504a287a74186,15,47),(0x17f868949451cc5e,15,52),(0x197244cd36f593de,16,52),(0x14122941d94d72a4,17,26),(0x34f72c6111367b4,17,29),(0x84420f7fbb54964,17,52),(0x1c1a4a3f882e2ca8,17,54),(0x102b81a432e2ae8,18,29),(0x1207885640fc9bac,18,51),(0x988ade8a8837f8c,19,29),(0x9c9f9342e7264ae,20,52),(0xe450b5799a0e7d48,22,36),(0x40d0c7cb36015a74,22,52),(0x2e3860dfb3d642,23,53),(0x333962c5e8b2160,24,24),(0x1a8b3818fbe0a52c,24,29),(0x2fc4c21bdaad4664,24,34),(0x2340082c7290dea,24,39),(0xd93a775b47b2f6,24,44),(0x2a3c9f756dd81466,24,49),(0x8e0ce57d0fdb9874,24,51),(0xa735efe832dddcb2,24,53),(0x905386f71737fb0,25,32),(0x388512e9ad21beb8,25,34),(0xa0f3f8fa83300b9a,25,44),(0x527b6255e76609a0,25,53),(0x35bf6e01451c7368,26,29),(0xff4132a2c23c59a,26,49),(0x2bbe1a2d96e1f286,26,53),(0x12d7502d937edd62,26,54),(0x110e4e6851684c24,26,55),(0x554a87cf28fb024,29,33),(0xc669f7111a7b2584,29,36),(0x13bab4dfaa7150b8,29,52),(0x10dcc705457843ea,29,53),(0x138e26c0b4de6498,29,55),(0xdf0cabe5ce69fbda,29,56),(0x4a577252696a494,31,34),(0x14292cf7c61c63c0,32,32),(0x6e69be012691f2cc,32,35),(0x10e039fecadc5228,32,36),(0x2518ccaa3a419da0,32,46),(0x9923799326850da,32,56),(0x38e149d69aae7a84,33,34),(0x47be69d3e37f0d88,34,36),(0xdee10fc45e6eca7e,34,46),(0x7ea870f455ba9ce4,34,52),(0x201a91480ce9b2a2,35,47),(0xcbdc57ee0c1e8e8a,35,56),(0xef1d0e55213f3cc,36,38),(0x14aadaacea399a19a,36,44),(0x59636a962e6a3d3,38,50),(0x12bc9652da275,40,51),(0x27427af52ccdcbb,42,53),(0x2c50129bedcc1966,43,43),(0x6b2dbc0bcf074b91,43,50),(0x299273b2863d7dff,44,45),(0x40ac52d88d497dbb,44,46),(0x47706718727b2a24,44,51),(0xa3e89f89cb6a07f8,44,52),(0x2ba6c360523112d3,46,50),(0x12c09f782ca680df,47,50),(0x28834b036816f5a0,48,48),(0x171b1df3dd2ba51d,48,55),(0x1eea6b9f20132db3,49,52),(0x2fe37256aa1e0a29,49,56),(0x45d125779df5d060,50,50),(0x509bc6fecd0d6581,51,51)]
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
theorem conclusion : AffineWireTree.Solves t10057 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10057

namespace W113Vega13.C00.N10059
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10059
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10059.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2dd97,0x11021000011,[.raw 2 0x3d7dff5 10 0x1320201330224020206]⟩,⟨2,0x40baf,0x1021010000011,[.raw 2 0x1f77ff5 22 0x13702012a012901280127012614214620141a01af11]⟩,⟨2,0x1ac68,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩,⟨2,11065,0x1100120111100,[.raw 2 0x17df55f 10 0x1330224020206013202]⟩,⟨2,78962,0x1001010101112,[.raw 2 0x1f77757 10 0x130020c020306013602]⟩,⟨2,80607,0x110101010002,[.raw 2 0x35dddff 10 0x136020130020c020306]⟩,⟨2,40202,0x110101011102,[.raw 2 0x35ddd5f 10 0x1360203020206013502]⟩,⟨2,39288,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x2db84,0x110011000112,[.raw 2 0x35f5fd7 6 0x12e02013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10059.length) := [(11916,0,0),(23744,0,1),(23733,0,2),(23474,0,3),(23925,0,4),(23544,0,5),(23582,0,6),(23696,0,7),(23648,0,8),(23689,0,9),(23573,0,10),(23736,0,11),(23661,0,12),(11822,1,1),(23760,1,2),(23618,1,3),(23854,1,4),(23553,1,5),(23519,1,6),(23666,1,7),(23755,1,8),(23700,1,9),(23593,1,10),(23741,1,11),(0x37401,1,12),(10777,1,14),(0x24d037,1,17),(0x3a3ee,1,24),(0x12bc50,1,25),(0x7cae9,1,31),(0x10ff8a,1,43),(0x120a2d,1,46),(0xba76d,1,51),(0x21c734,1,52),(0x21007,1,54),(11843,2,2),(23609,2,3),(23692,2,4),(23448,2,5),(23606,2,6),(23633,2,7),(23894,2,8),(23893,2,9),(23566,2,10),(23911,2,11),(23810,2,12),(0x6f954,2,52),(0xc6634,2,53),(11908,3,3),(0x2ec3b,3,4),(23989,3,5),(23873,3,6),(23728,3,7),(23555,3,8),(23552,3,9),(23849,3,10),(23468,3,11),(23605,3,12),(0x16940d,3,48),(0xbe296,3,54),(11967,4,4),(23339,4,5),(23549,4,6),(23641,4,7),(23764,4,8),(23847,4,9),(23538,4,10),(23937,4,11),(23778,4,12),(67440,4,53),(12020,5,5),(24038,5,6),(23594,5,7),(23572,5,8),(23490,5,9),(23910,5,10),(23399,5,11),(23599,5,12),(11920,6,6),(23706,6,7),(23445,6,8),(23459,6,9),(23820,6,10),(23347,6,11),(23553,6,12),(11810,7,7),(23767,7,8),(23716,7,9),(23671,7,10),(23746,7,11),(23699,7,12),(11866,8,8),(23765,8,9),(23570,8,10),(23817,8,11),(23716,8,12),(11859,9,9),(23601,9,10),(23810,9,11),(23657,9,12),(11887,10,10),(23483,10,11),(23656,10,12),(11960,11,11),(23729,11,12),(11817,12,12),(0x18c199,12,36),(0x2f0b86,12,52),(0x9ed25,15,36),(31484,16,36),(78129,17,36),(0x1a8b5,17,51),(0x2c68b,17,54),(0x1483d2,17,55),(0x4e965,20,36),(96352,24,24),(0x34718,24,35),(0x97d76,24,36),(5916,24,39),(59142,24,51),(0x8d2f7,24,52),(0x1e944,24,53),(12852,24,55),(4404,25,29),(27870,25,32),(0x2229d,25,34),(9824,25,39),(44811,25,48),(0x5ffa7,25,49),(0xc2e64,25,55),(0x323fd,26,52),(0x9026f,26,53),(0x11d4db,29,36),(43353,29,50),(42062,31,55),(0x1881bd,32,36),(10995,32,47),(0x404d9,32,51),(0xacde5,32,52),(85652,32,53),(0xbde78,33,36),(0x270b2,33,46),(0x591d6,33,50),(0x25021,33,51),(88257,33,52),(0x117114,34,47),(8617,34,51),(0x1771cd,34,52),(0x38673,35,47),(0x40df6,35,53),(0x317e4,36,44),(0x1170cf,36,49),(0x382cb2,36,55),(26170,39,48),(0x1ab533,44,55),(0x43fa3,47,48),(0x154391,47,55),(0x29bce,48,51),(0x31513,48,53),(0x145f99,49,51),(0xdf645,50,54),(0x3ee4e,51,55),(0x86515,52,52),(0x1965a2,52,55),(0x1c03c5,53,54),(0x1e94e5,53,55),(0x8052d,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1296,![2,1,2,-3,3,-4,-3,0,2,2,-2,3,1]),(1072,![15,12,20,-26,30,-40,-32,2,19,19,-21,31,8]),(780,![23,7,-40,25,-24,-22,29,-30,27,27,-5,18,24]),(59732,![1,0,-3,1,4,-2,0,1,0,0,1,-4,-2])]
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
theorem conclusion : AffineWireTree.Solves t10059 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10059

namespace W113Vega13.C00.N10060
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10060
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10060.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x558f9,0x11012000011,[.raw 2 0x3d77ff5 8 0x132020137020c04]⟩,⟨2,21680,0x1011012000011,[.raw 2 0x1d77ff5 6 0x12b02013702]⟩,⟨2,0x2bb2d,0x110101010002,[.raw 2 0x35dddff 12 0x1360201370130012c020c08]⟩,⟨2,0x2157e,0x1011010200011,[.raw 2 0x1d77ff5 8 0x12b022204013702]⟩,⟨2,55612,0x1001010101112,[.raw 2 0x1f77757 12 0x1370130012c020c08013602]⟩,⟨2,0x1f191,0x1100120111100,[.raw 2 0x17df55f 10 0x1330224020206013202]⟩,⟨2,36486,0x100101211100,[.raw 2 0x37ddd5f 8 0x13702012b022204]⟩,⟨2,6416,0x110101010102,[.raw 2 0x35ddddf 12 0x13602020401370135012c06]⟩,⟨2,21533,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013502]⟩,⟨2,57814,0x110011000112,[.raw 2 0x35f5fd7 6 0x12e02013102]⟩,⟨2,7062,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10060.length) := [(2408,0,0),(5133,0,1),(5312,0,2),(5163,0,3),(4862,0,4),(4685,0,5),(4752,0,6),(5101,0,7),(5160,0,8),(4671,0,9),(5077,0,10),(4899,0,11),(4908,0,12),(2300,1,1),(4274,1,2),(4958,1,3),(5497,1,4),(4636,1,5),(4603,1,6),(4747,1,7),(5053,1,8),(5529,1,9),(4572,1,10),(5442,1,11),(5156,1,12),(0xa0d35,1,14),(0x310aa,1,17),(0x4d997,1,24),(1551,2,2),(4168,2,3),(5898,2,4),(4962,2,5),(4689,2,6),(4380,2,7),(5391,2,8),(5849,2,9),(4064,2,10),(5271,2,11),(5956,2,12),(0x4fbcd4,2,36),(0x2a40b4,2,52),(0x2475d2,2,53),(2305,3,3),(5090,3,4),(5512,3,5),(5686,3,6),(4250,3,7),(4391,3,8),(5497,3,9),(4509,3,10),(4688,3,11),(5158,3,12),(0x55599,3,24),(0xe028c,3,35),(2285,4,4),(4662,4,5),(5110,4,6),(5332,4,7),(4730,4,8),(4660,4,9),(5041,4,10),(4751,4,11),(4243,4,12),(0x13fdef,4,36),(0x1fcc60,4,44),(0x396ca,4,52),(0x2b656f,4,53),(0x7a264,4,55),(2711,5,5),(5140,5,6),(4451,5,7),(4474,5,8),(4770,5,9),(5266,5,10),(4803,5,11),(5024,5,12),(2482,6,6),(4342,6,7),(4747,6,8),(5058,6,9),(4963,6,10),(5071,6,11),(5219,6,12),(2625,7,7),(5707,7,8),(5050,7,9),(4633,7,10),(5190,7,11),(5345,7,12),(2285,8,8),(5138,8,9),(4783,8,10),(5193,8,11),(3938,8,12),(2192,9,9),(5153,9,10),(4609,9,11),(4792,9,12),(2441,10,10),(4858,10,11),(5310,10,12),(0x2afaac,10,36),(0x73c87,10,53),(2252,11,11),(4929,11,12),(1854,12,12),(73940,12,26),(0x16be2d,12,33),(10342,14,26),(0x1a8b6,14,53),(0x23e53,15,44),(18270,17,24),(9155,17,29),(31540,24,25),(41519,24,29),(14659,24,33),(67337,24,48),(0x20d77,24,51),(0x1e789,24,52),(0xaaf5d,24,53),(0x9c0f7,24,55),(0x3e09f,25,29),(0x6540a,25,34),(0x3a487,25,35),(0x5b28b,25,44),(10437,25,54),(62014,26,51),(0x1cc944,29,36),(24846,29,51),(0x56912,29,52),(0xe4714,29,55),(0x6de5b,32,36),(0x6bbe5,32,52),(63353,32,53),(0x33d0e,33,47),(0x57095,33,51),(0x368a6e,34,36),(0x195307,34,52),(0x3af233,35,36),(66929,35,52),(0x1192a3,35,53),(0x2cced8,36,44),(0x5656d,36,54),(9090,41,44),(0x75351,43,48),(81798,43,53),(0x826f2,44,47),(0x1e714f,44,50),(0x30ea2,44,51),(0x198cb4,44,52),(0x19686d,44,53),(0xa4c26,44,54),(33042,46,48),(0xa99a5,47,48),(0x57a22,47,54),(0xa5fbe,48,50),(0x5912f,48,51),(0x38ad3,48,52),(0x538d1,50,52),(25744,50,53),(0x68d50,50,54),(64379,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(314,![13,4,-7,-9,33,-40,-24,17,25,28,-31,29,-6]),(24678,![0,1,4,1,-3,2,4,-2,-3,-1,0,-1,4]),(0x20af9,![2,1,0,0,1,-1,0,-4,0,4,-2,3,0]),(546,![15,-7,-1,0,-11,21,10,-6,4,-35,11,-40,3]),(600,![4,-7,0,-40,-8,-13,-23,33,17,-13,5,2,-7]),(668,![6,-5,-40,-19,18,4,0,-15,21,10,-15,-5,36]),(338,![14,-28,-36,-5,32,-17,-22,-3,-1,40,-23,38,-1]),(0x24116,![1,0,2,3,0,3,0,-2,-4,1,-2,0,2]),(1118,![16,7,-8,-40,-11,10,20,10,-28,14,-7,-7,-24])]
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
theorem conclusion : AffineWireTree.Solves t10060 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10060

namespace W113Vega13.C00.N10065
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10065
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10065.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x52a9470,0x21011000011,[.raw 2 0x3f75ff5 10 0x1320201350222020c06]⟩,⟨2,0x19bb0fed,0x11021000011,[.raw 2 0x3d7dff5 27 0x132020a39193305300a2e3c2402210220021a06180611020f2817]⟩,⟨2,0x1d4c2de,0x1120100111100,[.raw 2 0x17df55f 10 0x1350222020c06013202]⟩,⟨2,0x3235125,0x1100120111100,[.raw 2 0x17df55f 27 0xa39193305300a2e3c2402210220021a06180611020f2817013202]⟩,⟨2,0xd09c73a,0x110101002110,[.raw 2 0x35ddfd7 6 0x13802012d02]⟩,⟨2,0xab34a66,0x1001010100211,[.raw 2 0x1f777f5 8 0x130020c04013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10065.length) := [(0xc9ce7,0,0),(0x193a0d,0,1),(0x193738,0,2),(0x1934ef,0,3),(0x1937f8,0,4),(0x1939f8,0,5),(0x193baf,0,6),(0x19342f,0,7),(0x193648,0,8),(0x1936b1,0,9),(0x193aa0,0,10),(0x1933a0,0,11),(0x19398e,0,12),(0xc9bb6,1,1),(0x193649,1,2),(0x19366e,1,3),(0x193593,1,4),(0x1937d9,1,5),(0x1939b0,1,6),(0x1938d8,1,7),(0x193a7b,1,8),(0x19365e,1,9),(0x1937a9,1,10),(0x1935ed,1,11),(0x193851,1,12),(0xc9c3b,2,2),(0x19385f,2,3),(0x193a34,2,4),(0x1935f2,2,5),(0x19349a,2,6),(0x193a54,2,7),(0x193ac8,2,8),(0x1935b4,2,9),(0x1938bf,2,10),(0x1936d5,2,11),(0x193630,2,12),(0xc9d0d,3,3),(0x193acf,3,4),(0x193727,3,5),(0x1934c7,3,6),(0x193997,3,7),(0x193813,3,8),(0x19367b,3,9),(0x193920,3,10),(0x193984,3,11),(0x19378f,3,12),(0xc9af5,4,4),(0x1933d9,4,5),(0x19328e,4,6),(0x193dcf,4,7),(0x193c41,4,8),(0x193d02,4,9),(0x1930fe,4,10),(0x193de6,4,11),(0x19338e,4,12),(0xc9bc1,5,5),(0x193a03,5,6),(0x1939d5,5,7),(0x193aa8,5,8),(0x19380a,5,9),(0x1935c5,5,10),(0x1937d4,5,11),(0x193804,5,12),(0xc9f31,6,6),(0x19367e,6,7),(0x1938ce,6,8),(0x1936e3,6,9),(0x1937b5,6,10),(0x19348c,6,11),(0x193a68,6,12),(0xc99e8,7,7),(0x1931d2,7,8),(0x1937d8,7,9),(0x193c1c,7,10),(0x193930,7,11),(0x193954,7,12),(0xc9861,8,8),(0x1939b2,8,9),(0x193b3b,8,10),(0x19383b,8,11),(0x193969,8,12),(0x431806a,8,57),(0xc97d1,9,9),(0x193e94,9,10),(0x1931a8,9,11),(0x1938fb,9,12),(0xc97d4,10,10),(0x193d40,10,11),(0x19357f,10,12),(0xc9b01,11,11),(0x1938cf,11,12),(0xc9c3c,12,12),(0x249f1461,12,29),(0x32d932d7,12,44),(0x1a09ffb9,12,56),(0x82958d5,13,56),(0x1382277b,13,57),(0x598673,15,57),(0xb0cc1f6,16,57),(0x4a3dbe8,17,19),(0x1a55694,17,29),(0x449fb9cd,17,34),(0x146e8eb2,17,35),(0xcacea09,17,44),(0x183cc65d,17,48),(0xf64431f,17,51),(0xa0449dc,17,56),(0xd6003ba,18,29),(0x2797ec2,18,34),(0x2ee3c187,18,44),(0x1bdf1e0,19,51),(0x10d9e2f3,19,53),(0x470c57a,24,34),(0x3c9d0ffc,24,49),(0x28f35ad,24,51),(0xfc99d0f,24,56),(0x31095299,24,57),(0x12b6177b,25,29),(0xd5ab60,25,39),(0x8a669f7,25,53),(0x113d2410,25,55),(0x25d75376,25,56),(0x32abaa0,26,57),(0x4b95b64,29,35),(0x32c568a4,29,36),(0x1b8f8eab,29,45),(0x1b65c1bd,29,48),(0x8cee6ff,29,51),(0x83ef867,29,54),(0x2dffd186,29,56),(0xd0ee566,29,57),(0x5a9b353f,32,36),(0x1f00d75b,33,57),(0x2770b6b83,34,36),(0x25a63bc2,34,45),(0x5a52d5e,34,48),(0x9382c071,34,51),(0x9a79ff86,34,52),(0xae9f9aaf,34,54),(0xaa747c,35,38),(0x345c76,35,39),(0x161e084e,35,44),(0x210aa6d1,35,55),(0x31ecd6d,36,38),(0x280db0de,36,44),(0x56015413,36,49),(0x5ffea355,36,51),(0x838930e8,36,53),(0xf95285fd,36,55),(0x1688e479,36,57),(0x143dc4,39,48),(0xe99b30,39,52),(0x929f3,42,52),(0x8ad84e40,44,54),(0x203efe2,44,57),(0x1414d5b7,48,49),(0x41560fc5,48,51),(0x64a2cadb,48,55),(0xb7c998c,49,49),(0x617cef11,49,51),(0xc0fe2a7,49,52),(0xfd9a10a,49,53),(0x5d16616a,49,57),(0x6a5af4eb,51,55),(0x14791288,51,56),(0x9ad168,51,57),(0x31f1eb7e,53,56),(0x618ec014,55,56),(0x78766b81,56,56),(0x2e5db759,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x66e5f,![20,-8,-1,2,-40,-10,5,20,23,25,-40,23,-9]),(0x27e5a1d,![1,0,-2,-1,-3,2,4,-1,-1,-1,1,-1,2]),(0x3b2ea,![11,5,-23,-10,-28,19,40,-12,-6,-11,5,-8,25]),(0xb9253,![6,6,8,4,-18,-26,-24,36,30,31,-40,11,-31]),(69174,![2,-17,-21,-6,0,-9,-5,24,36,-40,12,-25,0]),(0x305a25,![40,17,1,-32,-26,2,30,-18,10,11,-9,-32,-5])]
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
theorem conclusion : AffineWireTree.Solves t10065 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10065

namespace W113Vega13.C00.N10066
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10066
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10066.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x5eb7711c37c4,0x21011000011,[.raw 2 0x3f75ff5 10 0x1320201350222020c06]⟩,⟨2,0xea5cd8696c046,0x11021000011,[.raw 2 0x3d7dff5 10 0x1320201330224020206]⟩,⟨2,0x1b001482026ca,0x1120100111100,[.raw 2 0x17df55f 10 0x1350222020c06013202]⟩,⟨2,0x66ff7ad224526,0x120100111100,[.raw 2 0x37df55f 8 0x135022204012b02]⟩,⟨2,0xa8cb2674fc42,0x1100120111100,[.raw 2 0x17df55f 10 0x1330224020206013202]⟩,⟨2,0x330ceab03fd9c,0x1001010112001,[.raw 2 0x1f775fd 6 0x12d02013802]⟩,⟨2,0xa25c1d833e64c,0x110010002111,[.raw 2 0x35f7fd5 8 0x134020139020c04]⟩,⟨2,0x41b572aa6caa2,0x1012010000111,[.raw 2 0x1df7fd5 8 0x137020139020b04]⟩,⟨2,0xdb9dcec0e44e,0x1110010002111,[.raw 2 0x15f7fd5 8 0x134020c04013902]⟩,⟨2,0x4c421467f548,0x1112010000111,[.raw 2 0x15f7fd5 8 0x137020b04013902]⟩,⟨2,0x6632822c851ec,0x110101011200,[.raw 2 0x35ddd7f 8 0x135020130020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10066.length) := [(0x1e396d86d93f8c,1,11),(0x5309b4d8cc0ca6,1,52),(0x4b0c8ec8868eb4,1,53),(0x16d584cb152e80,1,56),(0x741a19b4cd576,4,52),(0x2449b767e0b708,4,53),(0x1aa8628b10c29a,4,56),(0x9306c98b7fb68,12,48),(0x8a9135847f8bc4,12,55),(0xf0166e078d5f0,14,44),(0x1690be758680,14,49),(0x10218f46a4bdb4,15,34),(0x2c8c950b71c588,15,36),(0x89a9e81c24ac0,17,29),(0x15b75a847a35fe,17,56),(0x38161459bcbe8,18,29),(0xd7b6c28bada3e,18,44),(0x5707411b58e0c,18,55),(0x336c580b06e16,19,29),(0x8b5b34258ec34,19,48),(0x33f0d8ee894e,19,55),(0xbcc5b68c83804,20,36),(0x48ac0cc869af7c,22,36),(0x5db2854d8f000,24,24),(0x33034ed225ce,24,44),(0x252124d8b62b8,24,51),(0x130a152b654714,24,56),(0x7ca4b20b78096,25,29),(0x86e217e32b052,25,55),(0x68eb114d67f22,25,56),(0x41fc9a37688214,26,34),(0x11244aca417fa4,26,36),(0x2055a584cfc660,26,51),(0x38bb4c0130502,26,52),(0xc73b61348aa,26,55),(0x9f96cc15b206c,28,36),(0x3dacafcf09690,29,33),(0x41f13fe743a4b8,29,36),(0x4fc1b3ba0b741,29,46),(0xa6eb82f3a1ac3,29,51),(0x23f1bab2a333a6,29,52),(0x21605e891eea9c,32,35),(0x1ac264a822f08,32,36),(0x67daca4728524,32,54),(0x32fd5a8041ae14,33,36),(0x12eeb044c592c,33,51),(0x1595e10f7b994,33,52),(0xb3bd8be9ce97a8,34,36),(0x150bdb8c102164,34,51),(0x268e61f93bfdf2,34,52),(0x7465acf7bd4ec,34,53),(0x1e4ac25ab33e10,35,35),(0x180f088eba7b2a,35,53),(0xea338a1340004,35,54),(0x21051e125fc692,35,55),(0x763a4b8b9ebc2c,35,56),(0x2c8d4e510ba0,36,41),(0xfca1614cc0566,36,50),(0x254efc1a151c44,36,54),(0x32ac63ffa58f6,36,57),(0x6378bb4e190d,39,48),(0x120ab1c55368b,42,44),(0xcf3698600928,42,48),(0x1c0f24f85f0d78,43,54),(0x169bb237a84f3,44,48),(0x19be9f2c5b8bcf,44,52),(0x10ea14719bd874,44,53),(0x42734fd5c0e2cc,44,54),(0x1c7754f4274ade,47,56),(0xfc0073e64f8d8,48,48),(0x44db3186b3840e,48,55),(0x1968975ffc3c7b,49,50),(0x4f7338d794486e,49,51),(0x355dec2d561ce,50,50),(0x19186f6dd4276e,50,54),(0x3bea61056fafae,50,57),(0xf8d8b5880e762,51,55),(0x155c265d93f392,51,56),(0x1cb0c868b9eb7a,52,52),(0x1e114e56231053,52,55),(0x4c77f324fcc336,55,56)]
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
theorem conclusion : AffineWireTree.Solves t10066 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10066

namespace W113Vega13.C00.N10069
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10069
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10069.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x34085,0x11021000011,[.raw 2 0x3d7dff5 21 0x13202053a0a33052e1e24021a02180411020f1411]⟩,⟨2,0x2bb58,0x21011000011,[.raw 2 0x3f75ff5 10 0x1320201350222020c06]⟩,⟨2,18318,0x1120100111100,[.raw 2 0x17df55f 10 0x1350222020c06013202]⟩,⟨2,96952,0x1001010120001,[.raw 2 0x1f777fd 8 0x138020135020104]⟩,⟨2,57844,0x1001010120011,[.raw 2 0x1f777f5 8 0x138020104013502]⟩,⟨2,63484,0x110020000111,[.raw 2 0x35fffd5 21 0x13a0205330a32052c142402200219021804110a11]⟩,⟨2,51024,0x1021010100011,[.raw 2 0x1f777f5 8 0x12b022204013502]⟩,⟨2,0x30e7a,0x110010000112,[.raw 2 0x35f7fd7 8 0x13a020131020604]⟩,⟨2,12110,0x120100111100,[.raw 2 0x37df55f 8 0x135022204012b02]⟩,⟨2,0x1a516,0x110101011200,[.raw 2 0x35ddd7f 8 0x135020130020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10069.length) := [(12928,0,0),(25878,0,1),(26003,0,2),(25745,0,3),(25839,0,4),(25492,0,5),(25311,0,6),(25983,0,7),(25984,0,8),(25969,0,9),(25471,0,10),(26098,0,11),(25701,0,12),(12896,1,1),(25789,1,2),(25733,1,3),(25701,1,4),(25799,1,5),(25829,1,6),(25809,1,7),(25853,1,8),(25869,1,9),(25714,1,10),(25752,1,11),(25792,1,12),(0x35407,1,13),(0x2bb73,1,14),(0xb018c,1,17),(49398,1,19),(35141,1,20),(66308,1,25),(0x283b6,1,26),(0x9fb51,1,27),(13191,1,33),(26765,1,39),(12951,2,2),(25525,2,3),(25616,2,4),(25644,2,5),(25489,2,6),(26011,2,7),(26248,2,8),(26252,2,9),(25142,2,10),(25864,2,11),(25800,2,12),(12757,3,3),(25776,3,4),(26065,3,5),(26153,3,6),(26002,3,7),(25876,3,8),(25866,3,9),(25712,3,10),(25274,3,11),(25823,3,12),(92404,3,20),(0xc452f,3,29),(0x26c724,3,34),(12671,4,4),(26139,4,5),(26512,4,6),(25500,4,7),(25705,4,8),(25622,4,9),(26264,4,10),(25549,4,11),(25784,4,12),(0x2a8dbf,4,36),(13028,5,5),(26043,5,6),(25666,5,7),(25430,5,8),(25363,5,9),(26332,5,10),(25638,5,11),(25856,5,12),(13041,6,6),(25752,6,7),(25082,6,8),(25102,6,9),(26629,6,10),(25540,6,11),(25824,6,12),(12719,7,7),(25864,7,8),(25838,7,9),(25888,7,10),(26218,7,11),(25815,7,12),(13099,8,8),(26210,8,9),(25202,8,10),(26383,8,11),(25819,8,12),(13099,9,9),(25223,9,10),(26406,9,11),(25794,9,12),(13242,10,10),(24887,10,11),(25794,10,12),(12791,11,11),(25746,11,12),(0x26cad,12,12),(0x8419e,12,17),(0x436349,12,35),(0x82b406,12,36),(0xb0100,12,49),(0x16dc8b,12,54),(2793,15,36),(0x25aa4,17,29),(0x40095,17,44),(0x29ffa,17,55),(0x30584,18,29),(0x630fb,18,44),(21770,19,20),(0x19527,19,29),(198,19,39),(0x8227d,19,44),(10644,20,25),(16206,20,36),(52627,23,44),(47382,24,25),(0x4953c,24,36),(0xaf9ed,24,44),(0x79779,24,48),(51611,24,51),(6928,24,58),(0x1927b,25,29),(0x9a88d,25,34),(58848,25,44),(90438,25,49),(43479,25,55),(0x56995,29,36),(107,29,39),(85197,29,44),(0x1f834,29,48),(0xaba62,29,54),(0x2f011,32,54),(0x1e310,33,44),(0xace7e6,34,36),(29685,34,39),(0x16d5b0,34,51),(0x133783,34,52),(58456,35,39),(0x54ac3,35,54),(0xb5052,36,36),(0x27bfa8,36,44),(0x5fa19,36,49),(0x3b7bfd,36,53),(0x1e6b1c,36,55),(10769,39,48),(362,39,49),(41309,39,55),(535,39,58),(0x110b97,44,44),(44898,44,49),(0xa83be,44,50),(0x1fe53b,44,54),(0x8634b,47,49),(86849,48,57),(0x69c0b,48,58),(0x18db0a,49,51),(0x4f5fc,49,54),(0x10656f,51,55),(0x1c1fa7,55,58),(23662,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(503,![16,2,21,-7,-16,-21,-33,6,29,29,-40,25,-1]),(2154,![8,-6,-17,-32,-21,14,27,16,17,17,-20,-40,-2]),(555,![16,-3,9,8,-40,5,21,-29,3,3,15,14,3])]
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
theorem conclusion : AffineWireTree.Solves t10069 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10069

namespace W113Vega13.C00.N10070
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10070
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10070.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x485b2,0x11021000011,[.raw 2 0x3d7dff5 27 0x132020a39193305300a2e3c2402210220021a06180611020f2817]⟩,⟨2,73609,0x21011000011,[.raw 2 0x3f75ff5 10 0x1320201350222020c06]⟩,⟨2,0x23386,0x1001010120001,[.raw 2 0x1f777fd 8 0x138020135020104]⟩,⟨2,0x1b8f5,0x110010002111,[.raw 2 0x35f7fd5 6 0x13402013a02]⟩,⟨2,0x2182e,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13902013a02]⟩,⟨2,23855,0x1110010000211,[.raw 2 0x15f7ff5 10 0x13902013a0135013006]⟩,⟨2,61009,0x1001010120011,[.raw 2 0x1f777f5 8 0x138020104013502]⟩,⟨2,0x1a793,0x110101011200,[.raw 2 0x35ddd7f 8 0x135020130020c04]⟩,⟨2,42313,0x1120100111100,[.raw 2 0x17df55f 10 0x1350222020c06013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10070.length) := [(12398,0,0),(24647,0,1),(24657,0,2),(24738,0,3),(24724,0,4),(24731,0,5),(24792,0,6),(24503,0,7),(24762,0,8),(24630,0,9),(24763,0,10),(24767,0,11),(24651,0,12),(0x23ed6,1,1),(24736,1,2),(24697,1,3),(24639,1,4),(24729,1,5),(24726,1,6),(24732,1,7),(24711,1,8),(24727,1,9),(24724,1,10),(24716,1,11),(24736,1,12),(0x1949ea,1,17),(63894,1,19),(69334,1,24),(0x4e1257,1,34),(13523,1,39),(0xbd314,1,47),(42637,1,51),(0x48ef1,1,57),(12386,2,2),(24823,2,3),(24687,2,4),(24691,2,5),(24681,2,6),(24644,2,7),(24677,2,8),(24703,2,9),(24787,2,10),(24756,2,11),(24717,2,12),(12494,3,3),(24948,3,4),(24570,3,5),(24544,3,6),(24577,3,7),(24590,3,8),(24636,3,9),(24792,3,10),(24805,3,11),(24682,3,12),(0x773cc,3,29),(12033,4,4),(24996,4,5),(25023,4,6),(23955,4,7),(24731,4,8),(24662,4,9),(25308,4,10),(24957,4,11),(24686,4,12),(0x3a002e,4,36),(12270,5,5),(24563,5,6),(25041,5,7),(24668,5,8),(24733,5,9),(24464,5,10),(24596,5,11),(24669,5,12),(12280,6,6),(25016,6,7),(24663,6,8),(24722,6,9),(24433,6,10),(24552,6,11),(24685,6,12),(12294,7,7),(24801,7,8),(24836,7,9),(24953,7,10),(24738,7,11),(24823,7,12),(12335,8,8),(24727,8,9),(24636,8,10),(24637,8,11),(24720,8,12),(12382,9,9),(24647,9,10),(24680,9,11),(24757,9,12),(12209,10,10),(24640,10,11),(24691,10,12),(12339,11,11),(24706,11,12),(12354,12,12),(1336,15,36),(0x24e8c,16,57),(24453,17,29),(0x5e3fd,17,34),(86024,17,44),(0x2cd2c,17,55),(89578,18,29),(0x53c83,18,44),(16623,19,24),(0x3d50b,19,29),(8201,19,55),(7795,20,57),(0x233ec,22,57),(0x4a207,24,36),(0x5aace,24,44),(0x761f9,24,48),(51399,25,29),(0x92a6b,25,44),(17232,25,48),(68680,25,55),(0x2c670,29,36),(2859,29,39),(79842,29,44),(0xc1a2e,29,52),(0xf9441,29,54),(96258,29,57),(0x38c61,31,44),(0x23755,32,35),(0xdeb4f,32,36),(5959,33,39),(0x1e535,33,57),(0x72f926,34,36),(32018,34,39),(0x2cd098,34,51),(0x1ffe0d,34,52),(0x14875d,34,57),(0x199bb,35,35),(0x2a6066,35,54),(0x1208a0,36,36),(0x2e8e3a,36,44),(0x1021a7,36,49),(0x1b1be,36,53),(0x25a167,36,54),(0x2660b1,36,55),(0xf93d7,36,56),(271,39,39),(4888,39,48),(54781,39,54),(11404,39,55),(0x75892,44,44),(0x9f50c,44,48),(0xa1ce6,44,52),(0x157a42,44,54),(0x2e166,47,48),(0xc59ec,47,49),(0x3989d,48,48),(0x92ac2,48,50),(0x36bab,48,51),(46550,48,57),(0x1128a4,49,51),(0xe6aaa,51,55),(2356,52,55),(0xf0d1c,52,57),(0x1f0ca,53,58),(0x3e1d4,54,54),(0x78a65,54,57),(0x466f9,54,58),(0x56485,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(34097,![2,0,2,1,-3,-2,-1,-1,3,3,-4,2,0]),(735,![8,0,1,-4,40,-17,-17,22,-3,-3,-24,-8,-4]),(1773,![3,0,-15,-40,-19,9,12,23,8,8,-17,-17,1])]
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
theorem conclusion : AffineWireTree.Solves t10070 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10070

namespace W113Vega13.C00.N10071
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10071
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10071.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x11d1f7e6,0x11021000011,[.raw 2 0x3d7dff5 10 0x1320201330224020206]⟩,⟨2,0x4e26078,0x21011000011,[.raw 2 0x3f75ff5 10 0x1320201350222020c06]⟩,⟨2,0x9edecd8,0x1001010120001,[.raw 2 0x1f777fd 8 0x138020135020104]⟩,⟨2,0x6daf5ed,0x110010002111,[.raw 2 0x35f7fd5 8 0x134020139020c04]⟩,⟨2,0x81f6c18,0x1110010002111,[.raw 2 0x15f7fd5 8 0x134020c04013902]⟩,⟨2,0xfd1269,0x1012010000111,[.raw 2 0x1df7fd5 8 0x137020139020b04]⟩,⟨2,0x3f3554a,0x1120100111100,[.raw 2 0x17df55f 10 0x1350222020c06013202]⟩,⟨2,0xa63b80,0x120100111100,[.raw 2 0x37df55f 8 0x135022204012b02]⟩,⟨2,0x395d976,0x1001010120011,[.raw 2 0x1f777f5 8 0x138020104013502]⟩,⟨2,0x2d1a61b,0x110101011200,[.raw 2 0x35ddd7f 8 0x135020130020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10071.length) := [(0x6e8c5,0,0),(0xdd7c1,0,1),(0xdda45,0,2),(0xdd903,0,3),(0xdda8a,0,4),(0xdd4d5,0,5),(0xdd82e,0,6),(0xdd42b,0,7),(0xdd7c8,0,8),(0xdd801,0,9),(0xdd816,0,10),(0xdd283,0,11),(0xdd69c,0,12),(0x34c95eb5,0,36),(0x6eaad,1,1),(0xdd2c5,1,2),(0xdd455,1,3),(0xdd6a7,1,4),(0xdd5c8,1,5),(0xdd7be,1,6),(0xdd82d,1,7),(0xdd695,1,8),(0xdd693,1,9),(0xdd5c2,1,10),(0x1a2a8a00d,1,11),(0x96f97b98,1,12),(0x2391db3,1,16),(0x1032c0f2,1,17),(0xf39bb5bd,1,34),(0x2052257,1,39),(0x1bfdfc93,1,49),(0x544983d,1,51),(0x73801ede,1,55),(0x6e739,2,2),(0xdd142,2,3),(0xdd440,2,4),(0xdd815,2,5),(0xdd642,2,6),(0xddcd2,2,7),(0xdd51c,2,8),(0xdd4ec,2,9),(0xdd56b,2,10),(0xdd31d,2,11),(0xdd41b,2,12),(0x6e974,3,3),(0xdd4ee,3,4),(0xdd7f9,3,5),(0xdd62e,3,6),(0xdda48,3,7),(0xdd4e4,3,8),(0xdd4ae,3,9),(0xdd693,3,10),(0xdd541,3,11),(0xdd553,3,12),(0x6ea0e,4,4),(0xdd514,4,5),(0xdd692,4,6),(0xdd6ee,4,7),(0xdd6dd,4,8),(0xdd734,4,9),(0xdd364,4,10),(0xdda6b,4,11),(0xdd686,4,12),(0x6ea63,5,5),(0xdd6b8,5,6),(0xdd789,5,7),(0xdd9bd,5,8),(0xdd9c3,5,9),(0xdd3bd,5,10),(0xdd32f,5,11),(0xdd55e,5,12),(0x6eb5e,6,6),(0xdd3e4,6,7),(0xdd4d6,6,8),(0xdd4f3,6,9),(0xdd7a8,6,10),(0xddb0f,6,11),(0xdd79f,6,12),(0x6e9a2,7,7),(0xdd623,7,8),(0xdd60b,7,9),(0xdd74f,7,10),(0xdd8a5,7,11),(0xdd84d,7,12),(0x6e906,8,8),(0xdd210,8,9),(0xdda26,8,10),(0xdd974,8,11),(0xdd7c1,8,12),(0x6e8f8,9,9),(0xdda27,9,10),(0xdd98d,9,11),(0xdd7c3,9,12),(0x6e8cd,10,10),(0xdd6b5,10,11),(0xdd534,10,12),(0x296c66e7,10,36),(0x6e6bc,11,11),(0xdd364,11,12),(0x6ea7a,12,12),(0x1ae8d3ef,12,24),(0x5af9be9c,12,36),(0xcc509,12,39),(0x22514f8c,12,51),(0x58809981,12,54),(0x23cf48c3,12,57),(0x42fdf79,13,36),(0x1ad00bae,14,44),(0x670aaea,14,48),(0x72d603e,15,36),(0xd30160,16,24),(0x5a7532f,17,29),(0x1bd43a55,17,55),(0x8e67dac,18,29),(0x8a7f709,18,44),(0x56b692a,19,29),(0x41359f2,19,54),(0x4621b40,20,57),(0x10e9d5,24,24),(0x1a55f8,25,39),(0x97f9ec5,25,44),(0x18f914b,25,48),(0x11e096cb,25,55),(0x75fffbe,26,36),(0x46786ec,26,44),(0x481afb,29,33),(0x937bfe0,29,48),(0x2030592f,29,52),(0x2f4c1ec3,29,54),(0x31918b9,29,57),(0x855ae89,31,44),(0x4ab16a06,33,36),(0xd5bd98d,33,44),(0x2b5e0a3c5,34,36),(0xebae7029,34,51),(0x12569bb0,34,52),(0x476dd1f5,34,53),(0x292a50b1,34,54),(0x20b19fe7,35,53),(0xb1862a45,35,54),(0x7e318f,36,41),(0x60207511,36,44),(0x5f5503cc,36,54),(0x125952b05,36,55),(0x4835cdf9,36,56),(0x25f1f2b,39,54),(0x1eeba1d,39,57),(0x1c24f87,44,48),(0x26474d01,44,52),(0x37064bbf,44,54),(0x1c1bc96f,44,55),(0x3810987e,44,56),(0x2142be31,47,48),(0x213fbb12,47,49),(0x14131c60,48,48),(0x400e623c,48,51),(0x58319e51,48,55),(0x6aa049aa,49,51),(0xaf18167,49,54),(0x18dae152,51,55),(0xd573689,52,52),(0x2c84b967,52,55),(0x172800a,53,53),(0x10b9bc9e,55,57),(0x10b069d5,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x62ca4,![25,2,7,7,-35,-14,-6,-2,21,21,-40,33,1]),(0xa10c7,![7,7,3,1,40,-13,-27,18,-4,-4,-21,6,-5]),(0x175d0d,![8,-18,-40,-22,-5,-12,16,32,14,14,-17,-37,-20]),(777,![40,-8,-37,-30,-16,26,-15,15,-35,-35,11,34,5]),(0x105ef2,![9,15,-28,-12,30,-29,40,-30,4,4,7,28,0])]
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
theorem conclusion : AffineWireTree.Solves t10071 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10071

namespace W113Vega13.C00.N10072
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10072
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10072.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x26c21,0x1100120111100,[.raw 2 0x17df55f 10 0x1330224020206013202]⟩,⟨2,0x527af,0x11012000011,[.raw 2 0x3d77ff5 10 0x132020137020c020206]⟩,⟨2,0x3c3f1,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020137020204]⟩,⟨2,2964,0x1001010100211,[.raw 2 0x1f777f5 8 0x130020c04013502]⟩,⟨2,15852,0x1001010200111,[.raw 2 0x1f77fd5 21 0x130020c040f37052c0a2b0a220620021d020f140f]⟩,⟨2,24127,0x1001010102011,[.raw 2 0x1f777f5 12 0x1370130012c020c08013502]⟩,⟨2,0x342c0,0x110101011200,[.raw 2 0x35ddd7f 8 0x135020130020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10072.length) := [(3988,0,0),(7931,0,1),(7578,0,2),(7916,0,3),(7722,0,4),(8260,0,5),(8050,0,6),(7528,0,7),(7563,0,8),(7673,0,9),(8038,0,10),(7396,0,11),(7593,0,12),(3754,1,1),(7951,1,2),(7457,1,3),(8017,1,4),(7220,1,5),(7412,1,6),(8577,1,7),(8178,1,8),(8146,1,9),(7287,1,10),(8375,1,11),(0x2fdaf2,1,12),(0x1ca6e,1,17),(0x1831a3,1,34),(33801,1,39),(0x1a01d9,1,49),(0x6f39c,1,52),(4191,2,2),(7624,2,3),(8095,2,4),(7132,2,5),(7760,2,6),(8064,2,7),(7935,2,8),(7934,2,9),(7810,2,10),(8413,2,11),(8613,2,12),(0x1481cd,2,36),(0x1c5c72,2,52),(3820,3,3),(7827,3,4),(7614,3,5),(7296,3,6),(8622,3,7),(8264,3,8),(8239,3,9),(7170,3,10),(8109,3,11),(7521,3,12),(4150,4,4),(7303,4,5),(7307,4,6),(8233,4,7),(8259,4,8),(8327,4,9),(7177,4,10),(8308,4,11),(8141,4,12),(0x3332c,4,52),(0xadd88,4,55),(4187,5,5),(7933,5,6),(8133,5,7),(7702,5,8),(7692,5,9),(7765,5,10),(7366,5,11),(6933,5,12),(4382,6,6),(7693,6,7),(7156,6,8),(7095,6,9),(8673,6,10),(7615,6,11),(7979,6,12),(3440,7,7),(7902,7,8),(7887,7,9),(8026,7,10),(7607,7,11),(7905,7,12),(4191,8,8),(8359,8,9),(7275,8,10),(8072,8,11),(7788,8,12),(4168,9,9),(7251,9,10),(8056,9,11),(7757,9,12),(4237,10,10),(7794,10,11),(8041,10,12),(0x7f7124,10,36),(4140,11,11),(8540,11,12),(0x473647,11,48),(0x9e9c6,11,49),(4464,12,12),(0x655a2,12,17),(0x123a81,12,34),(0x18d9a9,12,49),(0x9029b,12,52),(0x3c294d,12,55),(0x492c2,13,36),(81086,13,52),(0x35304,14,29),(0x38dc0,14,34),(0x701a0,14,36),(0xaba52,14,44),(0x529a7,15,36),(0x2ec52,15,52),(0x2f17c,17,29),(67426,17,49),(0x24b79,17,52),(85681,19,24),(20735,19,52),(0x2cb17,20,52),(0x61ef2,22,36),(0x2aa59,24,29),(0x40c8f,24,34),(0x68b09,24,36),(0x5f8a7,24,44),(0x79f1d,24,48),(86415,24,49),(68428,24,55),(0x4923f,25,29),(89919,25,34),(1573,25,39),(0x4673b,26,55),(54069,29,31),(0x195b1,29,33),(0x15821a,29,36),(0x8e7d6,29,44),(50676,29,47),(0x339b4,29,51),(0xa1e5b,29,52),(7846,29,54),(0x120adb,29,55),(0x2f0b4,32,52),(36702,33,52),(0x27e7bd,34,36),(0x22852f,34,44),(0x4011a3,34,54),(0x59b632,34,55),(0x53428d,36,44),(0x952f3,36,49),(0x121252,36,54),(27447,39,48),(24090,42,48),(0x7c77e,44,44),(0x7ae52,44,45),(0xad107,44,48),(0x39e544,44,51),(0x3169c8,44,54),(81026,47,52),(94626,47,54),(0xa2ae0,48,49),(0x234c1,48,53),(0x402bf,49,51),(0x1797ac,50,54),(0x344614,53,55),(0x384bc,54,54),(0x8b018,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(112,![19,14,31,27,-37,-12,-2,-25,32,32,-40,14,0]),(290,![10,-25,-5,-25,-6,-18,-9,40,8,8,-20,16,-3]),(0x21439,![2,0,2,0,1,1,-4,-1,0,0,1,2,0]),(0x2ac5d,![2,1,2,3,-1,0,0,-4,1,1,0,-1,1]),(501,![13,-16,-19,-11,-31,29,40,-16,-32,-32,37,-30,-17]),(1813,![7,-4,-25,15,-3,25,-20,4,13,13,-21,-17,-40])]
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
theorem conclusion : AffineWireTree.Solves t10072 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10072

namespace W113Vega13.C00.N10076
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10076
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10076.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2125e6b40cd4363a,0x12011000011,[.raw 2 0x3df5ff5 21 0x13202053805370f36053002210220021804111411]⟩,⟨2,0x3058a8f5a2413f6,0x21011000011,[.raw 2 0x3f75ff5 21 0x1320205390a3805370a360531052b0820020f1411]⟩,⟨2,0xf8cf2318c1406ee,0x11021000011,[.raw 2 0x3d7dff5 29 0x1320205390a38193305300f2e322402210220081802120411020f2819]⟩,⟨2,0x2f015eb89c163966,0x1120010000111,[.raw 2 0x17f7fd5 19 0x1380205390a3614320531052b082002180f0f]⟩,⟨2,0xf5fd79da7bf1d86,0x210011000111,[.raw 2 0x3df5fd5 6 0x12e02013602]⟩,⟨2,0x13b6aebe78f8ce18,0x1100100111120,[.raw 2 0x17df55f 8 0x139020b04013202]⟩,⟨2,0x371fa85930e3a6c,0x1100120111100,[.raw 2 0x17df55f 29 0x5390a38193305300f2e322402210220081802120411020f2819013202]⟩,⟨2,0x1cd7179332cfe5f0,0x1001010100211,[.raw 2 0x1f777f5 8 0x130020c04013502]⟩,⟨2,0x42376eddeed6f38,0x1001120111000,[.raw 2 0x1f5f57f 21 0xa3605330a32052c14240220021906181411012e02]⟩,⟨2,0x6c2c1c48bc386fc,0x110101011200,[.raw 2 0x35ddd7f 8 0x135020130020c04]⟩,⟨2,0xeddbbdc9f79b0e4,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10076.length) := [(0xaf46a46cf6f5c348,3,56),(0xcfec0c9231ca332,15,36),(0x1324f134a3c4b32,17,39),(0x5f2a41a9ed053b08,17,54),(0x1deb628c66a711e8,17,57),(0x19c8ff9ee86580f4,18,29),(0x7c1c6f205f07db4,24,24),(0x52c22cd2652f9418,24,34),(0x4c09aeb310cfa11c,24,35),(0xf077da623db5a968,24,36),(0x190a10f94dabdda6,24,44),(0x684bdab5c21ca4e2,24,48),(0xeddf3d2e5f97c78,24,50),(0x271defe6f00c7176,24,51),(0x31fc58961ee145f2,24,56),(0xc65d2387d2e63fc,25,29),(0x33bad6cf40b7c206,25,44),(0x4db41904cf5b7de2,25,49),(0x38839a7aba2dfa4c,25,56),(0x558498d6cdc01568,25,57),(0x5f86d0c803205184,26,50),(0x124e2e3befbf8ff6,26,57),(0x16fa9e992c7b2ab2,27,50),(0x38c088e40a5ddb88,28,50),(0x548e853f51a4b2c,29,29),(0xc9e99f03052bbeba,29,36),(0x5f035c851b17d360,29,48),(0x3658a0a652648d5e,29,50),(0x208a72a4d3d632b6,29,51),(0x38e3fcf663bc854a,29,52),(0x183f67fe2155ec34,31,44),(0x2ec26aa0e726f50,31,56),(0x2b10c2f049fa6710,31,57),(0x2ffb9f09ef5e46a8,32,32),(0x14b51e25c35de2242,32,36),(0xddfa21e1b0e7c818,32,50),(0x14f72405da00370e,32,52),(0x19632ee6b1fc0db2,32,57),(0x891be8b2a900ea8,33,50),(0x8ea92c68273a66c0,33,54),(0x7e88ccafa49d2eb6,33,57),(0x229826db7ae82ca86,34,36),(0xbf1f14a97c45c0e,34,48),(0x233ea232cd72b7e64,34,51),(0x700a9025405759de,34,52),(0x82146d6e808dd950,35,35),(0x133455e11ff67b9a,35,53),(0x3ce2562cdd90f64e,35,56),(0x10c1f9d5f326ec41c,36,36),(0x1584d7f3fff819187,36,44),(0x1cc0b3cbb8ada051a,36,49),(0x11c85f1fd38110970,36,52),(0x137d97f26ac7b4a8,36,53),(0x13709f227d0a5cc61,36,55),(0xb8e13db7d31ad6b,38,50),(0x12e604ee4420e9c5,38,57),(0x1e0463bc494fe,39,39),(0xa38bfdf62139117,39,48),(0x1032e23014d7d89,39,56),(0xc1f19662aadd75,39,57),(0x47d85e2e7231a96,40,50),(0xf0d87238dd6a43,40,57),(0x3f4321bb6700548f,43,44),(0xe1c501f15f1a3fac,43,56),(0x1114ece1a4ccfef0,44,44),(0x3262aa027c7bfb2,44,56),(0x3a55c6291bfadfdf,44,57),(0x51b21e1a71c23ba9,45,51),(0x1882f808ccba2ab2,47,52),(0x754ff77e85ae310a,47,53),(0x12d517decbb25abde,48,54),(0x1da3a61388e3e830,48,55),(0x107b049b3bef52a6b,49,51),(0x8b28cc8a72341908,50,50),(0x1a9431a4bc4849479,51,53),(0x4ec1072b6dc8ddfe,52,52),(0x42fe4ec2ceba0e16,52,55),(0x309c65b649faff28,52,56),(0xb6c064d482d2e3c,52,57),(0xb2583584a8e0c695,53,54),(0x3189be374ae2081a,56,57)]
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
theorem conclusion : AffineWireTree.Solves t10076 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10076

namespace W113Vega13.C00.N10079
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10079
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10079.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1d5fbbc9160406e,0x21011000011,[.raw 2 0x3f75ff5 21 0x13202053b053805360a220620021d0218140c0f11]⟩,⟨2,0x559245c866f590,0x12011000011,[.raw 2 0x3df5ff5 21 0x13202053805370f36053002210220021804111411]⟩,⟨2,0x90e6659fd24e66,0x11021000011,[.raw 2 0x3d7dff5 27 0x132020a38193305300a2e3c2402210220021a06180611020f2817]⟩,⟨2,0xa905e8c6a87d1a,0x1001010101112,[.raw 2 0x1f77757 23 0x233b053623300127081a02190a1202110a033c13013a02]⟩,⟨2,0x386aa13ec84632,0x1100120111100,[.raw 2 0x17df55f 27 0xa38193305300a2e3c2402210220021a06180611020f2817013202]⟩,⟨2,0x6451e3049a3e0c,0x110101010002,[.raw 2 0x35dddff 23 0x13a02233b053623300127081a02190a1202110a033c13]⟩,⟨2,0x1f740d6cab8d70,0x110021000111,[.raw 2 0x35fdfd5 21 0x12e020a3605330a32052c14240220021906181411]⟩,⟨2,0x409f9682cfe22,0x1021010100011,[.raw 2 0x1f777f5 8 0x12b022204013502]⟩,⟨2,0x34ea3be645bc20,0x210011000111,[.raw 2 0x3df5fd5 6 0x12e02013602]⟩,⟨2,0x3d58152e1ebd88,0x1102100111100,[.raw 2 0x17df55f 21 0x53805370f36053002210220021804111411013202]⟩,⟨2,0xf0eeb8026bb224,0x1010010001112,[.raw 2 0x1df7f57 25 0x13b02053a053905360a300a240220021d0219021202110f15]⟩,⟨2,0x2df0b5976724a8,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10079.length) := [(0x17c8870a3ae94fc,1,14),(0x9c8e4dad46394ec,1,17),(0x51ba8f6d795c184,1,24),(0x44beeac7712cc0,1,29),(0x1a322f058608adc,1,32),(0x8b0e27718d7b3d0,1,47),(0x84bf3adaa1696e,1,48),(0x20fa9ff1d4621b6,1,53),(0x31a00cb3a33c1b0,1,55),(0x8b0e27718d7b3d0,1,58),(0x4ec576247841218,3,35),(0x24017b8c8212e12,3,56),(0xbcc933d344e64d4,3,59),(0xbd387f7126b4ca,13,48),(0x86c3c52b8325490,15,36),(0x129520c4751abc,17,39),(0x5d424a38824ac,17,56),(0xd2b27c4a940bb4,17,59),(0x47f8ac453a1fe4,19,19),(0x73c98db8cafd52,19,25),(0x18693672d62b830,20,36),(0x22fc55421bdc664,20,48),(0x3a81b2aff3e2510,24,36),(0x1953eda2366d2da,24,48),(0x43cddcfeea7ef86,24,51),(0x2f9310500a9dabc,24,52),(0x147704a623a4fac,24,59),(0x1a0824bc47f48a6,25,29),(0x1dc74cef7d8976c,25,34),(0x56394789583aa30,25,35),(0x10821bfdd092b9f,25,48),(0xf849b73d328ffc,25,49),(0x470f4a3318bfef0,25,54),(0x26fc3a13299abb1,25,55),(0x167f380548f6868,25,56),(0x5c37eb7d053e5d8,25,59),(0xab9e5d2c033d244,29,36),(0x26b750608124a62,29,47),(0x289bcfb968cbf24,29,50),(0x285567893a6f4de,29,51),(0x2839f6ef6a8dcd6,29,52),(0x4c3cfe71b389dd0,30,35),(0x33b771b31d2f36e,30,59),(0x1c1768e00f52c98,31,54),(0x260279c7b33eb6c,32,35),(0x4af5f89be648740,32,36),(0x20a0d6198bbc8fe,32,50),(0x12d063a3a6861b0,32,59),(0x129d364314474748,34,36),(0xc0183ac27002882,34,51),(0x89ac6954439e0fc,34,52),(0x91816795d6f00,35,39),(0x618ef5931c46268,35,53),(0x226249c78491a86,35,59),(0x862eee244a73642,36,55),(0x115fddd50b5a44,36,58),(0x10b1ebb3ea4dc0,39,48),(0xd03c3636a3ee3,39,50),(0x189b6cf0ba65b,39,53),(0x303ee278db5a8c,39,59),(0x17e2a34afbafb48,44,52),(0x2a43017871c82be,47,48),(0x1b06f59a3c2d472,47,54),(0x45e923a9f92c227,48,50),(0x95a0a545126f71,48,51),(0xc1ebc3c5c9582e,48,55),(0x85a6d1061004fb0,50,50),(0x3e629ff6c46204c,50,54),(0xfc37937ae6c025,50,57),(0x200c08dca6ce3c1,50,58),(0xc866fc7de95afd,51,52),(0x13eb6271d915836,51,53),(0x1ecba830ce4c103,52,54),(0xc4d8e88eefa7210,52,56),(0x405315af29a2211,53,54),(0x90b0ab5c49370e,53,56),(0x6a2439ac0235784,53,59),(0x39eccfed587473e,54,57),(0x235f4b1772d74e5,54,58),(0x5c64f41af5b52aa,59,59)]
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
theorem conclusion : AffineWireTree.Solves t10079 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10079

namespace W113Vega13.C00.N10080
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10080
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10080.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x40774,0x21011000011,[.raw 2 0x3f75ff5 10 0x1320201350222020c06]⟩,⟨2,0x27042,0x12011000011,[.raw 2 0x3df5ff5 21 0x13202053805370f36053002210220021804111411]⟩,⟨2,98901,0x1001010101112,[.raw 2 0x1f77757 10 0x130020c020306013a02]⟩,⟨2,45869,0x1001010100211,[.raw 2 0x1f777f5 8 0x130020c04013502]⟩,⟨2,31673,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13802013b020304]⟩,⟨2,52423,0x1120100111100,[.raw 2 0x17df55f 10 0x1350222020c06013202]⟩,⟨2,3682,0x120100111100,[.raw 2 0x37df55f 8 0x135022204012b02]⟩,⟨2,7562,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13702013b020304]⟩,⟨2,0x20fb9,0x110101010002,[.raw 2 0x35dddff 10 0x13a020130020c020306]⟩,⟨2,0x310e2,0x210010001111,[.raw 2 0x3df7f55 8 0x13402013b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10080.length) := [(2332,0,0),(5162,0,1),(5023,0,2),(4786,0,3),(4954,0,4),(4552,0,5),(4931,0,6),(4577,0,7),(4891,0,8),(4814,0,9),(4691,0,10),(4890,0,11),(4981,0,12),(2552,1,1),(3697,1,2),(4294,1,3),(3790,1,4),(4182,1,5),(5084,1,6),(3336,1,7),(6166,1,8),(6193,1,9),(4789,1,10),(5895,1,11),(4731,1,12),(0xc2a9f,1,17),(0x817f3,1,24),(0x79873,1,36),(0x8195b,1,52),(0x167719,1,53),(0x195b42,1,56),(0x1ab10c,1,57),(1996,2,2),(4831,2,3),(4741,2,4),(5176,2,5),(4129,2,6),(5282,2,7),(4713,2,8),(4740,2,9),(4820,2,10),(4733,2,11),(3844,2,12),(2463,3,3),(4920,3,4),(5140,3,5),(4540,3,6),(5281,3,7),(4337,3,8),(4353,3,9),(4853,3,10),(4416,3,11),(4521,3,12),(0xbd67d,3,35),(1823,4,4),(5690,4,5),(5169,4,6),(4543,4,7),(4525,4,8),(4460,4,9),(5363,4,10),(4420,4,11),(4773,4,12),(0x44cdb0,4,36),(16439,4,52),(2642,5,5),(4117,5,6),(6215,5,7),(3710,5,8),(3724,5,9),(4688,5,10),(3965,5,11),(4325,5,12),(2180,6,6),(4612,6,7),(5434,6,8),(5446,6,9),(4437,6,10),(5386,6,11),(4378,6,12),(0x43d966,6,35),(2950,7,7),(3405,7,8),(3440,7,9),(5268,7,10),(3579,7,11),(4558,7,12),(2936,8,8),(5859,8,9),(4552,8,10),(5687,8,11),(5489,8,12),(2937,9,9),(4565,9,10),(5692,9,11),(5514,9,12),(2291,10,10),(4641,10,11),(4572,10,12),(0x2c8076,10,36),(2759,11,11),(5419,11,12),(2097,12,12),(0x2be620,12,35),(0x1ed1b6,12,36),(0x92b76,15,36),(0x309c9,17,54),(42065,18,54),(6901,19,58),(0x9f82c,20,36),(0x932a0,24,44),(0x571fe,24,48),(0x9c2a0,24,52),(0x1f4d4,24,54),(0x51880,25,33),(0x147211,25,34),(0x3f640,25,48),(76440,25,49),(0xfab6c,25,54),(0xb7937,25,55),(0x35fca,25,56),(783,26,39),(0xc10af,29,36),(0x8991c,29,50),(68976,29,57),(0x1963f,29,59),(9245,33,39),(0x77456,33,50),(0x3fd75,33,56),(0x25ace,33,59),(0x21dc8f,34,36),(44179,34,39),(0x34cf7b,34,52),(0x4754e,35,35),(60727,35,39),(0x166a52,35,44),(0x11cd91,35,48),(93211,35,52),(0x217844,36,44),(0x1f0328,36,53),(0x643e1,36,54),(0x13dd9a,36,56),(5649,39,44),(660,39,49),(41778,39,53),(55935,39,55),(0x108d6d,44,46),(0x1db3f0,44,50),(0x78e0c,44,51),(0x3b1c2,44,52),(0xa72fa,44,56),(0xb6790,44,57),(0x151c7b,47,48),(0x107916,48,50),(0xad855,48,51),(78911,48,55),(0x8d7c9,48,56),(0x3de4d,48,59),(0x2b339,49,59),(66715,50,56),(0xae995,51,53),(0x26dd4,51,54),(0x9ecb9,51,55),(0x174fa1,52,53),(0x11102e,52,54),(0x139c12,52,56),(0x11928a,56,58),(0x3e3f1,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(68359,![0,1,0,0,4,-2,-2,2,0,0,-2,1,-1]),(74,![4,-15,4,1,-40,21,22,-20,-2,-2,18,-6,13]),(919,![5,35,-12,-14,-10,-31,14,-40,37,37,-7,31,13]),(1305,![12,-33,-40,-4,-12,6,-20,2,15,15,2,12,-33])]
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
theorem conclusion : AffineWireTree.Solves t10080 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10080

namespace W113Vega13.C00.N10081
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10081
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10081.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x3314a,0x21011000011,[.raw 2 0x3f75ff5 10 0x1320201350222020c06]⟩,⟨2,0x283ae,0x12011000011,[.raw 2 0x3df5ff5 21 0x13202053805370f36053002210220021804111411]⟩,⟨2,9802,0x11021000011,[.raw 2 0x3d7dff5 27 0x132020a38193305300a2e3c2402210220021a06180611020f2817]⟩,⟨2,0x23efc,0x1001010100211,[.raw 2 0x1f777f5 8 0x130020c04013502]⟩,⟨2,0x1f11a,0x1120100111100,[.raw 2 0x17df55f 10 0x1350222020c06013202]⟩,⟨2,75932,0x110101011200,[.raw 2 0x35ddd7f 8 0x135020130020c04]⟩,⟨2,46472,0x110021000111,[.raw 2 0x35fdfd5 21 0x12e020a3605330a32052c14240220021906181411]⟩,⟨2,4440,0x1021010000111,[.raw 2 0x1f77fd5 14 0x13702013601350132022402230a]⟩,⟨2,0x22778,0x1001020101110,[.raw 2 0x1f7f757 10 0x13a0201390224020406]⟩,⟨2,9360,0x1102100111100,[.raw 2 0x17df55f 21 0x53805370f36053002210220021804111411013202]⟩,⟨2,8913,0x210011000111,[.raw 2 0x3df5fd5 6 0x12e02013602]⟩,⟨2,22271,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,33172,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10081.length) := [(11269,0,0),(22890,0,1),(22731,0,2),(22748,0,3),(23020,0,4),(22549,0,5),(22898,0,6),(22544,0,7),(22582,0,8),(22566,0,9),(22674,0,10),(22722,0,11),(22858,0,12),(11398,1,1),(22682,1,2),(22901,1,3),(22804,1,4),(22612,1,5),(23134,1,6),(22149,1,7),(22574,1,8),(22570,1,9),(22732,1,10),(22802,1,11),(23191,1,12),(0xb6c87,1,56),(11292,2,2),(22708,2,3),(22757,2,4),(22621,2,5),(22546,2,6),(22714,2,7),(22649,2,8),(22694,2,9),(22667,2,10),(22684,2,11),(22625,2,12),(11404,3,3),(22970,3,4),(22497,3,5),(23069,3,6),(22258,3,7),(22544,3,8),(22601,3,9),(22728,3,10),(22751,3,11),(23089,3,12),(30837,3,56),(11337,4,4),(22587,4,5),(23608,4,6),(21678,4,7),(22535,4,8),(22515,4,9),(22810,4,10),(22880,4,11),(23586,4,12),(0x24671,4,44),(11356,5,5),(22225,5,6),(23132,5,7),(22757,5,8),(22757,5,9),(22618,5,10),(22589,5,11),(22200,5,12),(11623,6,6),(21996,6,7),(22380,6,8),(22409,6,9),(22715,6,10),(22885,6,11),(23374,6,12),(11690,7,7),(22997,7,8),(22956,7,9),(22670,7,10),(22465,7,11),(21839,7,12),(11360,8,8),(22778,8,9),(22621,8,10),(22561,8,11),(22406,8,12),(11368,9,9),(22607,9,10),(22619,9,11),(22362,9,12),(11338,10,10),(22682,10,11),(22734,10,12),(11354,11,11),(22929,11,12),(11763,12,12),(0x2d5b65,12,35),(0xcd3f0,15,36),(0x360b0,16,56),(59519,18,29),(0x42f0c,18,56),(5721,20,56),(0x80a16,24,35),(0xddd43,24,36),(0x49b2d,24,44),(0x4aef5,24,48),(0x5c524,24,52),(0x610ca,24,54),(0x23081,25,29),(0x52ccb,25,34),(0x4a236,25,48),(0x920fc,25,49),(0x9264d,25,53),(0xa9c3b,25,54),(0x4e34c,25,55),(0x32267,26,36),(0x8002d,26,56),(0x77332,28,36),(64584,29,29),(75754,29,31),(0xc388c,29,36),(0x1a935,29,44),(72962,29,50),(0x1bd69,29,52),(0x80b07,29,57),(0x482ad,29,58),(36304,30,56),(25465,31,56),(0x17b044,32,36),(0xa4477,33,36),(26192,33,57),(0x53ea0,34,44),(0x709ab,34,51),(0x142b82,34,57),(0xc2dcd,34,58),(0x225a0d,35,53),(0xb5cea,35,57),(79219,36,44),(0x194cba,36,49),(0x122963,36,51),(0xbd70e,36,52),(0x870ba,36,54),(0x4626d3,36,55),(0x37a12,44,45),(0x68ca3,44,48),(0xcf754,44,50),(0x40a32,44,53),(0x56711,44,56),(0xb2ce6,44,57),(0x156972,45,54),(0x5c05f,48,48),(1654,48,49),(0xe859f,48,54),(0xff4d9,48,57),(0x4206d,48,58),(64480,49,57),(0x12080d,49,58),(0x70855,50,53),(0x518b2,50,55),(0x6e99b,50,58),(24373,51,52),(0x56acd,51,56),(0xecea7,52,53),(0x642ee,52,56),(0x29e514,53,54),(0x5e2b9,55,57),(0x395d7,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1115,![12,-15,5,-2,-40,16,18,-19,5,5,6,1,12]),(0x19d6a,![0,3,0,-2,-1,-3,-1,-1,4,4,-3,3,0]),(659,![10,19,0,18,32,-16,34,-38,-12,-12,3,10,40]),(1019,![40,-11,-29,20,2,-2,-22,-3,2,2,-2,8,-2])]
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
theorem conclusion : AffineWireTree.Solves t10081 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10081

namespace W113Vega13.C00.N10083
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10083
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10083.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x296ca,0x12011000011,[.raw 2 0x3df5ff5 8 0x132020136020204]⟩,⟨2,0x28a54,0x21011000011,[.raw 2 0x3f75ff5 10 0x1320201350222020c06]⟩,⟨2,52006,0x120100111100,[.raw 2 0x37df55f 8 0x135022204012b02]⟩,⟨2,0x1e6fe,0x1120100111100,[.raw 2 0x17df55f 10 0x1350222020c06013202]⟩,⟨2,0x1b581,0x1001010100211,[.raw 2 0x1f777f5 8 0x130020c04013502]⟩,⟨2,0x35b7d,0x110010002111,[.raw 2 0x35f7fd5 8 0x134020138020c04]⟩,⟨2,30215,0x1012010000111,[.raw 2 0x1df7fd5 8 0x137020138020b04]⟩,⟨2,0x1e7f8,0x110101011200,[.raw 2 0x35ddd7f 8 0x135020130020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10083.length) := [(2534,0,0),(4848,0,1),(4993,0,2),(5410,0,3),(5099,0,4),(5196,0,5),(6140,0,6),(4995,0,7),(8229,0,8),(8222,0,9),(6532,0,10),(5513,0,11),(5884,0,12),(2550,1,1),(6038,1,2),(6309,1,3),(5526,1,4),(6240,1,5),(6497,1,6),(5839,1,7),(6155,1,8),(6145,1,9),(6802,1,10),(0x27f394,1,11),(0x227aa2,1,12),(0xdf45a,1,18),(0x1a7c6d,1,35),(0x1b9900,1,46),(0x1a6f03,1,52),(0x222c51,1,53),(3353,2,2),(6899,2,3),(6969,2,4),(5948,2,5),(6344,2,6),(5963,2,7),(5186,2,8),(5205,2,9),(5860,2,10),(6014,2,11),(5678,2,12),(3158,3,3),(6732,3,4),(5609,3,5),(6011,3,6),(6246,3,7),(5335,3,8),(5352,3,9),(5601,3,10),(6493,3,11),(5491,3,12),(3028,4,4),(6031,4,5),(5429,4,6),(6939,4,7),(5291,4,8),(5354,4,9),(6110,4,10),(5159,4,11),(6142,4,12),(0x7c9d9b,4,36),(17486,4,52),(2611,5,5),(5905,5,6),(5663,5,7),(7104,5,8),(7129,5,9),(5663,5,10),(5829,5,11),(6067,5,12),(2528,6,6),(6214,6,7),(6124,6,8),(6140,6,9),(5901,6,10),(6084,6,11),(5615,6,12),(0x76aa2,6,54),(3066,7,7),(6007,7,8),(5983,7,9),(5587,7,10),(5391,7,11),(6615,7,12),(2244,8,8),(4509,8,9),(5970,8,10),(6351,8,11),(6301,8,12),(2224,9,9),(5991,9,10),(6367,9,11),(6294,9,12),(2774,10,10),(7066,10,11),(5574,10,12),(3162,11,11),(4012,11,12),(3092,12,12),(0x31473,12,16),(0x478fd1,12,35),(0x9cd98,13,36),(47588,13,44),(0x42749,14,44),(0x2a712,15,36),(44575,16,17),(0x5a4b5,16,56),(0x548a2,17,54),(15299,18,57),(0x102ecc,20,36),(0x701d9,22,36),(0x7c62d,24,35),(57199,24,44),(37493,24,48),(0xafacb,24,54),(38889,25,44),(0x11fa5a,25,54),(0x16e7b2,25,57),(66650,26,35),(0x9883b,26,36),(2417,26,51),(99256,26,54),(19761,29,29),(0x1f13b,29,44),(0x65629,29,52),(0x3ea8d,32,36),(0x4d7ff,33,36),(0x4addc,33,50),(0x896f0,33,51),(0x246fd,33,52),(0x3b7717,34,36),(0x264db6,34,52),(0xb32ed,35,35),(0x41ad4,35,36),(0x1c21df,35,51),(0x92348,35,53),(0x1ade39,36,46),(0x6b920,36,52),(44362,36,57),(5026,38,44),(314,39,54),(0x1de39,39,57),(0x480f2,44,46),(0x3af91,44,47),(0x99d18,44,51),(0x2d222,44,57),(0x92b38,46,54),(0x1a53b,47,49),(0x3c2ee,47,56),(0x4558a,48,54),(0x115de9,48,57),(0x15e3b6,49,50),(0x2cd24,49,52),(0xb1505,50,57),(0x8b2c8,51,56),(0x48a29,51,57),(0x5a146,52,53),(0x6b760,52,54),(0x18e43a,52,55),(0x121fc1,52,57),(0x35de0,54,56),(0x77a14,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(666,![13,-6,-2,0,-40,8,8,-13,11,11,-1,10,1]),(573,![19,35,-2,-15,18,-22,-17,-10,18,18,-35,40,-2]),(1722,![18,-21,-40,5,8,-7,-11,6,6,6,4,-3,-24]),(482,![40,12,-11,-3,3,22,13,-2,-40,-40,-2,20,2]),(4779,![9,-1,3,18,-11,6,-40,17,-2,-2,-5,-2,21]),(677,![40,5,-26,-27,-29,2,7,-29,17,17,5,32,-13]),(762,![6,-10,11,9,15,-20,-40,4,18,18,-29,24,2]),(129,![3,-14,-32,15,16,-2,-7,1,9,9,4,-25,-40]),(394,![10,0,-19,-20,-8,6,-12,12,16,16,-11,-40,39]),(92,![40,19,25,-17,-23,13,-36,36,-23,-23,-3,-15,-33])]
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
theorem conclusion : AffineWireTree.Solves t10083 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10083

namespace W113Vega13.C00.N10084
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10084
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10084.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,14603,0x12011000011,[.raw 2 0x3df5ff5 8 0x132020136020204]⟩,⟨2,0x219b7,0x11012000011,[.raw 2 0x3d77ff5 8 0x132020139020204]⟩,⟨2,66483,0x1120100111100,[.raw 2 0x17df55f 10 0x1350222020c06013202]⟩,⟨2,0x3071d,0x11021000011,[.raw 2 0x3d7dff5 10 0x1320201330224020206]⟩,⟨2,96663,0x1100120111100,[.raw 2 0x17df55f 10 0x1330224020206013202]⟩,⟨2,71086,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201390135013006]⟩,⟨2,1888,0x1001010100211,[.raw 2 0x1f777f5 8 0x130020c04013502]⟩,⟨2,0x1c838,0x1001010102011,[.raw 2 0x1f777f5 10 0x1390130012c06013502]⟩,⟨2,0x1a0de,0x110010002111,[.raw 2 0x35f7fd5 8 0x134020138020c04]⟩,⟨2,0x2e4f3,0x110101011200,[.raw 2 0x35ddd7f 8 0x135020130020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10084.length) := [(18120,0,0),(36150,0,1),(35570,0,2),(35643,0,3),(35998,0,4),(35241,0,5),(35398,0,6),(35651,0,7),(36326,0,8),(36256,0,9),(35158,0,10),(36535,0,11),(35965,0,12),(18046,1,1),(0x1a2ff,1,2),(35649,1,3),(35926,1,4),(35365,1,5),(35480,1,6),(35706,1,7),(36174,1,8),(36153,1,9),(35336,1,10),(36337,1,11),(35938,1,12),(87617,1,14),(0x82d4c,1,17),(44669,1,24),(28270,1,45),(0x81cd8,1,55),(17927,2,2),(35847,2,3),(35717,2,4),(36005,2,5),(35976,2,6),(35819,2,7),(35578,2,8),(35586,2,9),(36076,2,10),(35497,2,11),(35687,2,12),(17922,3,3),(35712,3,4),(35936,3,5),(35907,3,6),(35806,3,7),(35611,3,8),(35621,3,9),(35999,3,10),(35556,3,11),(35704,3,12),(17922,4,4),(35548,4,5),(35608,4,6),(35742,4,7),(35953,4,8),(36001,4,9),(35528,4,10),(36035,4,11),(35818,4,12),(0x5d7eec,4,36),(0x149401,4,52),(18226,5,5),(36279,5,6),(35938,5,7),(35150,5,8),(35180,5,9),(36531,5,10),(34952,5,11),(35524,5,12),(18056,6,6),(35897,6,7),(35325,6,8),(35385,6,9),(36294,6,10),(35157,6,11),(35629,6,12),(17914,7,7),(35647,7,8),(35643,7,9),(35989,7,10),(35572,7,11),(35732,7,12),(18143,8,8),(36334,8,9),(35137,8,10),(36497,8,11),(36001,8,12),(18151,9,9),(35103,9,10),(36535,9,11),(35999,9,12),(18289,10,10),(34883,10,11),(35549,10,12),(0x409905,10,36),(18389,11,11),(36084,11,12),(17924,12,12),(0xe632f,12,44),(0x1e470,14,29),(41706,14,44),(53272,16,48),(18016,18,29),(24366,19,48),(0x477d8,20,36),(0x37279,20,52),(89499,24,29),(0x34b4c,24,34),(0x46621,24,36),(0x29e6f,24,48),(0x37b5d,24,52),(0xb8fbb,24,54),(0x2042a,24,57),(0x195b2,25,29),(0x4679c,25,44),(5542,26,50),(0x78c0c,26,54),(0x51644,27,36),(0x54455,27,48),(73096,29,29),(0x41339,29,48),(87952,29,50),(53023,29,51),(0xc193f,29,52),(0xc2dba,29,57),(0x1fe95,33,47),(92511,33,52),(0x2e7fd,33,54),(0x76c0b,33,57),(0x44692f,34,36),(0x1b833,34,44),(0x1ccd7,34,47),(0x105bd8,34,48),(0x1e46ee,34,52),(0x4ed928,34,57),(0xfad05,35,55),(0x1e4b6b,36,44),(0x4b583,36,48),(0x5c63e,36,49),(0x248ebc,36,50),(0x6f7c2,36,52),(0xb8323,36,53),(0x1b376e,36,55),(22087,39,55),(4856,41,48),(0x772f7,43,44),(0x66109,44,45),(0x132b54,44,46),(0xe9194,44,48),(0xad4ea,44,51),(0x4b203,44,52),(0x128ea0,44,55),(0x30bbe,47,56),(0xc2993,48,48),(0x2fe89,48,52),(0x6d46c,48,54),(0x17f3d4,48,55),(0x32be1,49,52),(52555,49,54),(0x1eff3,50,52),(0x195857,50,56),(0x1bee9,51,56),(0xb61b3,52,52),(0x2aea6,52,55),(0x48ffd,53,57),(0x1b59a,54,54),(0x5329f,54,56),(0xc48fc,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1193,![4,0,8,4,-40,10,12,-22,8,8,3,10,10]),(764,![28,21,-12,-9,11,-33,-23,-8,29,29,-35,40,11])]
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
theorem conclusion : AffineWireTree.Solves t10084 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10084

namespace W113Vega13.C00.N10085
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10085
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10085.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x21c2f,0x11012000011,[.raw 2 0x3d77ff5 10 0x132020137020c020206]⟩,⟨2,0x3da72,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020137020204]⟩,⟨2,96520,0x1120100111100,[.raw 2 0x17df55f 10 0x1350222020c06013202]⟩,⟨2,73246,0x11021000011,[.raw 2 0x3d7dff5 10 0x1320201330224020206]⟩,⟨2,18786,0x120100111100,[.raw 2 0x37df55f 8 0x135022204012b02]⟩,⟨2,38291,0x1100120111100,[.raw 2 0x17df55f 10 0x1330224020206013202]⟩,⟨2,25764,0x1001010100211,[.raw 2 0x1f777f5 8 0x130020c04013502]⟩,⟨2,19981,0x1001010102011,[.raw 2 0x1f777f5 12 0x1370130012c020c08013502]⟩,⟨2,50970,0x1001120111000,[.raw 2 0x1f5f57f 21 0x5370a360a32052c0a2402190618020f1411012e02]⟩,⟨2,0x42ac4,0x110101011200,[.raw 2 0x35ddd7f 8 0x135020130020c04]⟩,⟨2,2262,0x1001010200111,[.raw 2 0x1f77fd5 21 0x130020c040f37052c0a2b0a220620021d020f140f]⟩,⟨2,10271,0x110021000111,[.raw 2 0x35fdfd5 21 0x12e0205370a360a32052c0a2402190618020f1411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10085.length) := [(12038,0,0),(23930,0,1),(22970,0,2),(23024,0,3),(23054,0,4),(22811,0,5),(23447,0,6),(22677,0,7),(24443,0,8),(24487,0,9),(23053,0,10),(24078,0,11),(23109,0,12),(0x9e138,0,44),(12089,1,1),(23571,1,2),(23717,1,3),(23688,1,4),(23422,1,5),(23391,1,6),(22462,1,7),(23691,1,8),(23759,1,9),(23075,1,10),(23338,1,11),(23568,1,12),(80736,1,24),(0x29181,1,29),(39752,1,33),(0x62e12,1,49),(12404,2,2),(24425,2,3),(22856,2,4),(24313,2,5),(22723,2,6),(23116,2,7),(22899,2,8),(22871,2,9),(23418,2,10),(23787,2,11),(24425,2,12),(12158,3,3),(23050,3,4),(24062,3,5),(23075,3,6),(22857,3,7),(23167,3,8),(23107,3,9),(23526,3,10),(23407,3,11),(23986,3,12),(12542,4,4),(21887,4,5),(22897,4,6),(24691,4,7),(23930,4,8),(23922,4,9),(22475,4,10),(23624,4,11),(22783,4,12),(0x1bb027,4,55),(12225,5,5),(23606,5,6),(22627,5,7),(23232,5,8),(23234,5,9),(24331,5,10),(23190,5,11),(23644,5,12),(12270,6,6),(22688,6,7),(23638,6,8),(23678,6,9),(24330,6,10),(22289,6,11),(22506,6,12),(13033,7,7),(22726,7,8),(22744,7,9),(22861,7,10),(23814,7,11),(23441,7,12),(0x5c4c0,7,44),(11829,8,8),(23636,8,9),(22976,8,10),(23475,8,11),(23458,8,12),(11824,9,9),(23022,9,10),(23477,9,11),(23486,9,12),(12309,10,10),(22263,10,11),(23069,10,12),(0x8463d1,10,36),(0x2c9458,10,52),(12537,11,11),(24464,11,12),(0x2e680,11,44),(0xd3e68,12,12),(0x1a171,12,29),(0x154794,12,34),(0xcf39c,12,54),(0x2bcca,13,36),(0x79152,13,44),(0x6d7fb,14,29),(86406,14,44),(48456,14,47),(0x25959,14,52),(0x43c09,14,54),(29035,15,44),(13876,19,24),(32653,19,44),(0x55a76,20,36),(74382,20,52),(0x6fddf,22,36),(0x5639b,24,29),(0x886f4,24,36),(0x4813e,24,44),(0x4f050,24,48),(0x2df1f,24,52),(0x79df6,24,54),(0x231e5,24,55),(92707,25,29),(0x20f2b,25,54),(0x4051d,26,36),(0x76849,26,54),(74658,27,36),(11143,29,29),(50402,29,33),(0xa520f,29,36),(0x3e859,29,52),(33048,29,54),(0x192e56,29,55),(0x1d6b5,33,33),(0x293a4,33,34),(85697,33,52),(0x5b350,33,54),(0x56dbc,34,48),(0x2972f,34,49),(0x450879,34,55),(0x7d460,35,53),(39575,36,41),(0x1eaec5,36,44),(0xb58a2,36,45),(0x28b7f,36,48),(0xc62cd,36,52),(4210,41,44),(66225,42,48),(85933,43,52),(0x168006,44,48),(0x106870,44,51),(0x70527,44,52),(0x355a8,47,50),(16013,47,52),(0xc956a,48,48),(0x25ca9,48,49),(0x108f29,48,52),(0xf413d,48,53),(0x12668d,48,54),(0x9b359,50,50),(0x25e67,50,52),(0x2341fc,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(638,![5,-4,-17,-17,40,-34,-18,40,5,5,-30,20,-3]),(149,![20,-34,-19,-29,-40,7,5,12,0,0,8,32,9]),(466,![34,25,4,5,-3,-5,-10,-40,22,22,-23,28,15]),(57,![40,-9,-10,-3,30,21,10,-9,-32,-32,-8,-13,26]),(882,![18,5,-40,-23,9,-15,35,-18,16,16,12,-29,-34])]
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
theorem conclusion : AffineWireTree.Solves t10085 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10085

namespace W113Vega13.C00.N10091
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10091
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10091.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3198e00622ffa9a9d842,0x1021010001011,[.raw 2 0x1f77f75 25 0x12c024b397d374b343230192f042a01280196200a1d01e113]⟩,⟨2,0x1ce409df6cd668eb15d8,0x11021000011,[.raw 2 0x3d7dff5 27 0x132020a39193305300a2e3c2402210220021a06180611020f2817]⟩,⟨2,0x5a45568aaa728730d40,0x2110010000111,[.raw 2 0x35f7fd5 8 0x139020134020304]⟩,⟨2,0x183c1f16b38d27c1d9b0,0x1120010000111,[.raw 2 0x17f7fd5 21 0x139020a340a32052c0a220620021d021814030f11]⟩,⟨2,0x19dd266874aafbde5ada,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x42ce66beeeaea1c3924,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013402]⟩,⟨2,0x2120f1b1092dff195ec,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13402012e020304]⟩,⟨2,0x9f62d9b1bde9f4f46e0,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020134020304]⟩,⟨2,0x645effe620a0108008e,0x1001120111000,[.raw 2 0x1f5f57f 23 0xa340f330a32052c1e240a22021d081814031e13012e02]⟩,⟨2,0x433e1ce60bae1caa5a,0x110010201111,[.raw 2 0x35f7f55 23 0x53905330530052c1423142202210220061f1413013402]⟩,⟨2,0x1d907fac41e0c6ee4fec,0x1001010020011,[.raw 2 0x1f77ff5 22 0x13702012a012901280127012614214620141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10091.length) := [(0x124c0b94d7f3239b1a26,14,44),(0xd6d83b5cabae9109352,14,57),(0x25b3198d780b62546dc4,15,55),(0x2f1718aa90d6617ec63e,16,57),(0x48ed8b27f029de33630,17,39),(0x1785feae5de967d4425e,17,55),(0x1d52c682c167f5a0db5c,18,29),(0x45283bc5656d44386be,18,50),(0x4bdb23bdbd5b740c2c5a,18,52),(0x7590a156331d730c9b0,18,56),(0x432caf4a4e6e6f88ebbe,18,57),(0xd2ca3561410dedda7d64,20,36),(0x6b3530589f83d3def60,20,48),(0x90655b0a0faf8d76bf4,21,54),(0x4f1dda4b37fe5d165118,22,36),(0x26b76e8c507d8390370e,22,55),(0x53872b4307e2a3b8de,22,57),(0xcbca278b768685a8d92,23,44),(0xc226aad5dc1ed4091c6,23,50),(0x146b49219f9142bf1438,24,48),(0xea7b690c11a3bc015ca,24,55),(0x4de15715fd5817391a94,25,44),(0x355f0a7a2551abd4f176,25,52),(0x18bc8ae4a07d43457d88,25,54),(0x25371b454fd3249cdb24,25,56),(0x6d60d9db79b2a3a6bd48,26,55),(0x54d9302109d577694a8,26,57),(0x1a24f54625ed8910c91e,27,57),(0xf6eb7008f753ec15e74,28,32),(0xec6e696f6bdde3b2854,29,29),(0x9baa7a6c5b97e1eb488,29,32),(0x39f08971c52c73ef3fb4,29,36),(0x14350669180ae7be6,29,40),(0x21200a06cf77cf60596,29,46),(0x35065e994ebd029a0e7a,29,48),(0x224079194de11c4893a2,29,55),(0x25c876bcdeece8edc7ba,31,50),(0x404c1461c6a491a0ea8e,31,52),(0x2f6836f13001e3be83c,31,56),(0x3e2cbbfa3ed177e48d3c,32,32),(0x1c5fcfc55755ee9d16e0,32,34),(0x18f0d4a2130f3ca0e568,32,35),(0x3d751c53dd3f38c5a130,32,36),(0x543884dc9d5e9ec51b46,32,45),(0x357b4947e3b83498e89e,32,48),(0x3a7653e0cefe0e6c7c6,32,51),(0x1791ea39f14fccffe0bc,33,35),(0x4c37811b8400f1cec3e0,33,36),(0x2ac7d0fb5a2d9bc8fbe,33,46),(0x23828bcb353659c57378,33,50),(0x11c7fe83a27f40089cc,33,51),(0x53785c5b63ca27faa770,33,52),(0x930d6066f5d92e2ba5ce,33,57),(0x1db767263cf155b2a60,36,38),(0x1545508f387e6245aa1e,36,40),(0x4f29d108d2da34c0d58,36,50),(0xe1075d948aa5892435b,38,44),(0x9b75b5ef498ba46eaf3,38,48),(0x1e1d44f0637af7da2bb,38,54),(0x94178c1f409e038d9b9,39,44),(0x8a9e5503c6e1e0531a2,39,48),(0x4480a5265e8c39bd83a,39,52),(0x33d08e4b70c0278977d,39,54),(0x2da18d9e547b70f279d,39,57),(0x1b049dce46e6df67d6d,40,54),(0xd3c4ca554fdd37c9bef,41,48),(0x40f045eb00e371a5ae1,41,54),(0x5907632b22d8ded554a,42,48),(0x7c7d70bee172f612da3,42,55),(0x2fa75a628defded8b1a3,44,46),(0xdb13bda8c23db201c0e,44,52),(0x97c6f03f1c04a6651891,44,57),(0x30d057adb06de0f48319,47,48),(0x51ec7000465452335676,48,48),(0x4b8164e606b0cd9c3253,48,53),(0x90d5a00eb1ec29120f16,49,51),(0xdb9b141342ab07139dd9,49,55),(0x5e220dae2b8dfe6b3a34,50,50),(0x3b51bf3303dca8a1162c,50,52),(0x40f52b21dbb851c87121,51,56)]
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
theorem conclusion : AffineWireTree.Solves t10091 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10091

namespace W113Vega13.C00.N10092
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10092
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10092.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x4a428222a0e8a1e50,0x11021000011,[.raw 2 0x3d7dff5 10 0x1320201330224020206]⟩,⟨2,0x418e06181211ba790,0x1012010000111,[.raw 2 0x1df7fd5 8 0x138020139020b04]⟩,⟨2,0xf52abc2638d134a0,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013902]⟩,⟨2,0x3b96184e05ee2a40,0x1112010000111,[.raw 2 0x15f7fd5 8 0x138020b04013902]⟩,⟨2,0x4335ffc542626aa30,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0xd7597f4832a99670,0x1001102111000,[.raw 2 0x1f5f57f 8 0x139020c04012e02]⟩,⟨2,0xc33ae8ec9a262078,0x1001200111001,[.raw 2 0x1f7f57d 6 0x13102012f02]⟩,⟨2,0x8ce1fb03bcff6ee8,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013402]⟩,⟨2,0xf6dee9ea2c7c610,0x1001010020011,[.raw 2 0x1f77ff5 22 0x13702012a012901280127012614214620141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10092.length) := [(0x1c4acb0e1ba40c5a30,2,16),(0xa787767e64a9aafb4,2,32),(0x49c62bae27a7c7520,3,16),(0x2ed1d921ad6af5b190,3,34),(0x12cc4570786f62dc8,3,39),(0x502cba37f02c2a590,3,44),(0xa2a0f315e02a34ce0,11,29),(0x3a1dfa9f231e354d4,14,54),(0x7ef4b034c26aad9b4,15,36),(0xea55eb8e4b58d3fa,15,55),(0xba18e62c7292bd480,16,36),(0x59d3455c48a718b0,17,39),(0x3c16b24fa6902b58,17,54),(0x924d3178067e86f5c,17,55),(0x1954fdddcb117fe10,18,29),(0x40d38a14a8e8778,18,39),(0x3a7ec8f4a7e778f90,18,52),(0x5cc47b3df3ee8e,18,55),(0xf7d3dadd56df289c8,20,35),(0x10b6e98ebe7400a650,20,36),(0x1768fa9c872086a8c6,22,55),(0x2f835544a33885cbe,23,54),(0x24363f2721b21f1f0,24,44),(0x602279a70f553ff2c,25,54),(0x1b525f76d7c7e9b0,27,54),(0x18460547f21455ec84,29,36),(0x13e0e1bc81efa2860,29,46),(0x450b3a1bf02a6e814,29,48),(0x2e116011eab574c88,29,54),(0x10f705a1dd45f598,31,39),(0x4d769af638515670,31,52),(0x5b310c021a0f9d3a,31,54),(0x310e0ccc7eccfaaa0,32,32),(0x24793e93a403f2680,32,33),(0x1dc08845e0b391ff88,32,35),(0x1d3b37e3b383c5de74,32,36),(0xf8a858a97e865bdd0,32,44),(0x1ae790d1aa2b47826,32,53),(0x128793203209bb0b38,32,56),(0xd1f7046af506e3fd8,33,35),(0x171f532b88311036,33,54),(0xf81bac11083454b38,33,55),(0xdc0b4146be4916cc0,34,35),(0xe4d7bdcb2f47ac3c,34,36),(0x18bedef15774884f0,34,46),(0x97929df7d80c14b3c,34,48),(0x369aa61c977acbceb0,34,51),(0x138a6e9bf7fe24301c,35,44),(0x29e659a24ecbd8844,35,49),(0xf34d8b7fc1b3b47a0,35,56),(0x1502657d5daf4d9c,36,37),(0x99485b718caf7590,36,40),(0x478f3855741c7b1dea,36,44),(0x29cb34f0564ccfeb0,36,50),(0x1e01e7a7cb066d5526,36,56),(0x27b2338ac96ba9a8e,37,48),(0x4b4dd178aa8d3024,38,48),(0x44f4ce1a9423728,39,39),(0xeab13af9f0061064,39,44),(0x86c1bd2143e5e66e,39,48),(0xb1594cb1cb06d597,39,54),(0x5d97a7edd9725b28,39,57),(0x405c9d6439609325,40,55),(0x3a181a8db39af192,42,48),(0x19e0c08d7a975d0f,42,54),(0x1c17608b0d09caef88,44,46),(0x2006174f8eb0e5300,44,50),(0x8cba1bbbe5550e458,44,57),(0x6c1ce654bc3a50d06,45,55),(0x6f87b98c582c6a6dc,46,56),(0x197038eda86df3dc1e,47,48),(0x436b8f7f98fe18bf0,48,50),(0x1aae059cbc69db1146,48,52),(0x18cc848fdfa3b0f10e,49,55),(0xe873769227a122190,50,50),(0x14f57ea84432dcd587,51,55),(0x19d0d124f3963b66d,52,54),(0x58c19323690f8c5e8,52,57),(0x71605a2e16f8e50ec,53,56),(0x10736c038511f90752,54,57),(0xf0b93b718afc9d67d,55,56),(0x22af5be4b2b8b939f8,56,56),(0xd8c263138376ebc38,57,57)]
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
theorem conclusion : AffineWireTree.Solves t10092 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10092

namespace W113Vega13.C00.N10093
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10093
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10093.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xd3010934fea7f0c4df390,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020138020204]⟩,⟨2,0x2901559558296f606d388,0x11012000011,[.raw 2 0x3d77ff5 10 0x132020138020c020206]⟩,⟨2,0x10bba4376a016c0a3a4c4,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013802]⟩,⟨2,0xa89eb856c773836fda58c,0x11021000011,[.raw 2 0x3d7dff5 10 0x1320201330224020206]⟩,⟨2,0x768d8fd364925980dc874,0x1001010200111,[.raw 2 0x1f77fd5 35 0x130020c0401c83819361934323201962c0429012832220182200a1d0a100a0f02f719]⟩,⟨2,0xb12d5ece74730ea6cc8aa,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b0222040138020204]⟩,⟨2,0xef6b213aca648947df28,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13402012e020304]⟩,⟨2,0x1542d809b78655ac07ffd4,0x1001120111000,[.raw 2 0x1f5f57f 27 0x3c3832370a340a320f2c02280a22021d20180e1406107d17012e02]⟩,⟨2,0x3cfa00bd1fff26af2f3b6,0x100102111000,[.raw 2 0x37df57f 8 0x13802012b020204]⟩,⟨2,0x61895d13ae1fad1eae764,0x1011010002011,[.raw 2 0x1d77ff5 8 0x12c020138020204]⟩,⟨2,0x3c5c514ad20a034051384,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x1bd156b3e3227aaeb3670,0x1001200111001,[.raw 2 0x1f7f57d 6 0x13102012f02]⟩,⟨2,0x968b6ba9e3471b79bc3da,0x110101211000,[.raw 2 0x35ddd7f 35 0x1c83819361934323201962c0429012832220182200a1d0a100a0f02f7190130020c04]⟩,⟨2,0x1b65fcd2e4923b8e49dfe,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013402]⟩,⟨2,0x3910c222faa30d05bdeb4,0x1110001020011,[.raw 2 0x15fdff5 25 0x1360205380537053305320f30052c0820041f041d0e181e15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10093.length) := [(0x25fef2b42302edf5564f30,13,44),(0x10fee2c65c88a3d412dc64,14,14),(0x9c7ba213c34abae332f76,14,50),(0x25770661eca74f31d4b67e,14,56),(0x14dc82e3deda5ebef6a58,15,15),(0x11a40456a02a1bde59d678,15,44),(0x4668d61bdfe31ac87a5c0,16,16),(0x47d3d051befa64c8c5ac,16,20),(0xf1c775aa9e733abdbe58,16,33),(0xf429ba0426ec5b86947d8,16,44),(0x30287e4f05e27d4b0fc5e,16,49),(0xa9c7f86e403b9bc898220,17,17),(0xc96ce1c34cc1f7526e8a,17,39),(0x13984534e9860305f726a8,17,48),(0xf6e2c98353a3f103aeb60,17,55),(0x108b7e12be7d4b89e60040,17,56),(0x247e1042ba7305bd5ef4e4,18,55),(0x6ce493e5533b5e4135d10,19,49),(0x83af8911f8879d440e09e,19,55),(0x627b1d7ca943fff4e54094,20,36),(0xfb5500fa435b8375c2806,20,48),(0x4ab5d76404904ba23661e,20,54),(0x17d03eecca06b6bdd6d65e,20,55),(0x5d48532173ddcb196a7d4,20,56),(0xbdf3a13af1fd3234579a2,21,54),(0xcb467083933674841554,22,48),(0x283b61b041e7f9c9481f4,22,54),(0x14d33f1b630ae220de1b8,23,34),(0x5ad0670fc84e97057ece8,24,24),(0xe9c7c70246f3a9bb2e34,24,29),(0x1877ce59b3572746e0e7ca,24,55),(0x8053a89c984875f12ad94,24,56),(0x21c8cc2c1f255806a5ffc,25,29),(0x320bdf3d871401dcbbad0e,25,44),(0xfe727df3ddecfd18ae90c,25,52),(0x3d84803d6bfa1931b9019c,26,34),(0x2784e4cc8135e97d12cac,26,49),(0x4996ee7d5c1c23c5c9045c,26,55),(0x40c597ad31d1a0c344eba4,28,36),(0xf34123ed91d6182d57c,29,40),(0x63ead7e4f79bc30b1f6c,29,42),(0x4ee80cdeaaa7a1967c9dc,29,45),(0x57c23e5493b8a4e15263c,29,51),(0x275e91f9c2d11e610c8d78,29,55),(0x31cd5580b69d27f39fa8be,29,56),(0xa5104718d79702c52794c,30,32),(0x2bf242608989f8e6d32d0,30,34),(0x35001b30708d9fc9e6f270,31,44),(0x22cac287b8da61b21f372,31,54),(0x80b3d69c08925f2243b4,32,40),(0x1a563d60a8d6f0a31fb2,32,42),(0x27852b95b90397cda0e062,32,50),(0x1409d5fbf707888bc133e0,32,56),(0x3612dc2ee305c6f53c4d64,33,34),(0x165bd844a16cf52b88e13c,33,36),(0xf6626756366d2643911ee,33,52),(0xe916609b8ffd1c0b0bc1a,33,54),(0x496daa5d91fde0c78eab6,33,55),(0x2a896d7045c88e2232802,34,38),(0x2d454040880efdd4bc10e,34,39),(0x7d5c11d16965cd29fcac6,34,40),(0x1a99f82925151c15302,36,38),(0x1f0e307d9962bcb697cf8,36,40),(0xd54426b8e689ce366e28,36,41),(0x628f0fb8ec41b50f8da6b,38,56),(0x34d6b48d2b80127a4bce1,39,48),(0x26707a37d74c960ce5bf5,39,54),(0x760948a7867d5b0dbc26,40,50),(0x15b02e337af4eb6ca87ca,40,55),(0x32d1726dc07d025d1c49f,42,48),(0x3862ad7b0d0b32e6cf126,42,50),(0x6194cfd1a9a44f46cc0d0,42,55),(0x103902769e4db5839a5d3,42,56),(0x1843e1a756c79de8b4396f,44,46),(0x125c22314a7a6e84d19042,49,56),(0x2d4fe6d497c4057b2e01f7,50,50),(0xca39fab569c07da028251,52,52)]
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
theorem conclusion : AffineWireTree.Solves t10093 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10093

namespace W113Vega13.C00.N10096
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10096
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10096.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x10a6ecc43260c578a2efe,0x1001020111000,[.raw 2 0x1f7f57f 21 0x139023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x27ffb17589765103a62de,0x1001010121000,[.raw 2 0x1f7777f 33 0x139020a38643532300a2f282e012a01822426211020321d1e180415040f01eb1b]⟩,⟨2,0x1864d82b230746d5eaf2c,0x11021000011,[.raw 2 0x3d7dff5 10 0x1320201330224020206]⟩,⟨2,0xfa39875eb88c9d3ebb26,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020134020304]⟩,⟨2,0xdc02e01b5cfcba5996f8,0x1001010121100,[.raw 2 0x1f7775f 25 0x139020204053905380a360532052f14240a220421061d1e13]⟩,⟨2,0x14ad4d9728b230595b1b2,0x1001102111000,[.raw 2 0x1f5f57f 8 0x134020304012e02]⟩,⟨2,0x1aadc3b1be9d1cfa32532,0x110101020011,[.raw 2 0x35ddff5 25 0x53905380a360532052f14240a220421061d1e130139020204]⟩,⟨2,0x16a17bb26d7ca99057a32,0x1001010200111,[.raw 2 0x1f77fd5 25 0x130020c040f3905380a370536052c0a240420021e041d1413]⟩,⟨2,0x1175d0c96dbe18f403e7a,0x111021000011,[.raw 2 0x357dff5 12 0x132020b0401390224020206]⟩,⟨2,0x120e3d9dc70a83bb53394,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13402012e020304]⟩,⟨2,0x286d178f26a76f557044,0x1011010001012,[.raw 2 0x1d77f77 8 0x12c020138020204]⟩,⟨2,0x514afe54ab1912149898,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013402]⟩,⟨2,0xd0c62b4551c27e174612,0x110010201111,[.raw 2 0x35f7f55 10 0x12e0222020306013402]⟩,⟨2,0x959eb6f3678ef1b816ee,0x110101211000,[.raw 2 0x35ddd7f 25 0xf3905380a370536052c0a240420021e041d14130130020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10096.length) := [(0x7ad4e72bfd2aeea5969a,2,39),(0x151a996a0ef786c295966,13,54),(0x5de5aa906b4f991b8c1c,14,29),(0x131cd3d2ec7ca9a491a8,14,39),(0x71bcff67958107cd1c58,14,46),(0x1accbd46985d06508b6d2,14,48),(0x29dbfa8b6b246d10b5c5a,14,51),(0xc2bdbda4c78353af7740,15,16),(0x1f1da1edfe7bb2576dc7c,15,34),(0x850aab7941282ab17414,16,16),(0x1aeadb5e8ac268b58bc,16,24),(0x6b039f0e69b5bc6ffc18,16,32),(0x6f0b6b73bb4eca0cc018,16,33),(0x266783b81e10c68817d8,16,34),(0x1f7815543cc3eeb4dbf7a,16,44),(0x22ce16a3d8a65ae9bf61c,16,49),(0x2dad805119d2c3ab778,17,17),(0x103908cf505d849db230,17,32),(0x3a78fb4a7c547ec1768c2,17,48),(0x794dcc534cbaa6401b92a,17,54),(0x341d9e9138e2038843ee0,18,34),(0x1f75a672cecb23b71baf8,18,52),(0x255853590a2aa46cb1e26,18,54),(0x39f3112137f61775491dc,18,57),(0x39d229198c2be79bd1400,19,34),(0xc9a1f19888479f6e8f60,19,54),(0x108c483298456ade61344,20,36),(0xbcf9ec6679b6ab26d3598,22,36),(0xaa0a567568932a912e314,22,54),(0x549ced8638b6f0c0b9248,22,57),(0x21343730e3c2dfb0b1e88,23,57),(0x3167612de0c5645578370,24,34),(0x15684e5f0f7803f644410,24,48),(0x54ad56c46a93195348a26,24,57),(0x2af43cf40af2001e93a1a,25,44),(0x4397e5cc71b19fc570934,26,34),(0x45033338b7e0c5db2fc54,26,48),(0x1f1ee4e192df750e10e6,26,54),(0x21573d45da0a5439295c8,27,48),(0x25d44347e391ce2f5e84c,28,36),(0x56f055928f4a932285c0,28,56),(0x3ce31799b6e3fa64354e,29,39),(0x3b97e02c128adcb20e2a2,29,48),(0xaa469ba704a2899c6194e,29,54),(0x2ff79a8b09e30d82f0fc2,29,55),(0x666ca3ab909d3f6c866e0,29,56),(0x75d20021527b26950314,30,55),(0x593b9610ed882a636a4c0,31,44),(0x2120f91cdc8b71decffac,31,55),(0x4a622931b70be183cf574,32,36),(0x26627fae6e8526e55e7fc,32,55),(0x2d81d2059ecc1ee390738,33,54),(0x21e4e2689c2eb92c277c,36,38),(0x66a18aa9e1feed6e550,38,48),(0x7dd56ada1ecb1db9101,38,55),(0x3d4f8e5f58708f9c2d5f,39,48),(0x4b0c6afe9ca941515174,39,52),(0x3a36e83e4d713e5282ff,39,53),(0x4d6f35845d3f8588a196,39,55),(0xaee8993955d15472b70,39,56),(0x52920ffeab3cedf2d2d7,40,55),(0xc147f616c985ac02458,40,56),(0x5966881bf83e6df0a042,40,57),(0x5e0104d341b6e2ec9683,41,44),(0x146ca90f876e5ae1ba05,41,48),(0x28f221df4b0d4b670dd8,41,55),(0x17796aa41ad3e646e307,42,44),(0x75a0bf4979ef713bfa5c,42,48),(0x2921279b158fcc2a0a2f,42,50),(0xd85e3e5bc9faa819249,42,56),(0x222b3383703de5c83cc8,42,57),(0x28407b39f7d7a62fd512a,44,46),(0x71b742f0d816075f3307a,44,56),(0x13aa302db97bef10a34c1,49,56),(0x1030c1c8afde9bcfc65b,49,57),(0x7099c68edd34a218435cc,50,50),(0xb97e2f96e4af5a0e1d385,52,52),(0x7c2fb88795706ea2e4ae,52,56)]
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
theorem conclusion : AffineWireTree.Solves t10096 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10096

namespace W113Vega13.C00.N10097
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10097
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10097.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x480a5,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013902]⟩,⟨2,0x57fbb,0x11021000011,[.raw 2 0x3d7dff5 10 0x1320201330224020206]⟩,⟨2,55058,0x1001210111000,[.raw 2 0x1f7757f 23 0xa340f330a32052c1e240a22021d081814031e13013902]⟩,⟨2,25277,0x110201000111,[.raw 2 0x35fdfd5 23 0x139020a340f330a32052c1e240a22021d081814031e13]⟩,⟨2,0x233e2,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020134020304]⟩,⟨2,9618,0x1001010210011,[.raw 2 0x1f77df5 23 0xa3605330a30052c0a240a22021d041904181413013702]⟩,⟨2,43711,0x1011010001012,[.raw 2 0x1d77f77 8 0x12c020138020204]⟩,⟨2,66527,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10097.length) := [(3904,0,0),(8200,0,1),(8201,0,2),(8338,0,3),(7720,0,4),(7881,0,5),(8549,0,6),(8801,0,7),(8290,0,8),(8109,0,9),(8644,0,10),(8537,0,11),(8679,0,12),(4093,1,1),(7936,1,2),(8661,1,3),(8327,1,4),(7988,1,5),(8359,1,6),(8170,1,7),(8455,1,8),(8418,1,9),(8394,1,10),(8109,1,11),(8480,1,12),(50528,1,17),(0x368e4a,1,35),(0x9ed28,1,45),(0x733e3,1,49),(5347,1,52),(4107,2,2),(9573,2,3),(9032,2,4),(8070,2,5),(8676,2,6),(7992,2,7),(7889,2,8),(7805,2,9),(8938,2,10),(6945,2,11),(8146,2,12),(3617,3,3),(8383,3,4),(8872,3,5),(8179,3,6),(8316,3,7),(7569,3,8),(7994,3,9),(8014,3,10),(8251,3,11),(7860,3,12),(0x344bd,3,24),(0x348b9,3,32),(0x724785,3,34),(0x158ddd,3,50),(0x9fdbc,3,51),(0xcfa2b,3,52),(4090,4,4),(8098,4,5),(8715,4,6),(8488,4,7),(7809,4,8),(8009,4,9),(8751,4,10),(7836,4,11),(8492,4,12),(3882,5,5),(8076,5,6),(8448,5,7),(8579,5,8),(8213,5,9),(8798,5,10),(8439,5,11),(8861,5,12),(3485,6,6),(7602,6,7),(8831,6,8),(8704,6,9),(8209,6,10),(8790,6,11),(8717,6,12),(0xeed20,6,44),(4010,7,7),(8514,7,8),(8224,7,9),(8100,7,10),(8555,7,11),(8070,7,12),(4104,8,8),(8524,8,9),(7672,8,10),(8529,8,11),(7932,8,12),(4434,9,9),(7845,9,10),(8386,9,11),(8370,9,12),(4094,10,10),(7805,10,11),(7688,10,12),(0x52afb,10,54),(4252,11,11),(7901,11,12),(3781,12,12),(0xd0a4e,12,29),(0xc4209,12,34),(0x152203,12,44),(0x9e261,14,36),(0xb904c,14,48),(0x6a9a9,15,48),(0x59084,15,54),(0x67911,16,24),(24791,16,46),(64283,16,51),(0x4e54c,17,34),(42481,17,47),(0x297f8,17,50),(0x767ff,17,51),(0x1f322,17,54),(0x24fe9,18,54),(0x3cfed,19,54),(0xde0ee,24,34),(0xd95e2,24,35),(29217,24,48),(13495,24,55),(0x44285,24,57),(0x10f2ec,25,44),(0x648d7,29,36),(0xcbddc,29,48),(0x33bde,29,52),(0x65205,29,54),(0x6b098,32,35),(0x19d73b,32,36),(0xaf698,32,54),(0x67aabb,34,36),(0x16253a,34,46),(0x2a6a57,34,51),(0x4a3de1,35,35),(0x21af9e,35,36),(0x281f79,35,44),(0x738ab,35,47),(0x6fc43,35,50),(0x637119,36,44),(0x9dc4f,36,48),(91409,36,56),(0x1ad70e,36,57),(12147,39,50),(16508,39,52),(40556,39,54),(8204,42,54),(0x1de393,44,46),(0xfe7ab,44,51),(90745,44,52),(0x6f824,44,56),(0xaf36c,47,48),(0x1f5d0b,47,57),(96235,48,51),(0x108121,48,52),(0xbcb9d,48,56),(0x4dad0,49,51),(0x368a7,50,52),(0x11ac2e,50,55),(0x7aa27,51,55),(0x11084c,51,57),(0xbcc03,52,52),(0x21161,52,54),(0x1d8bec,52,56),(0x5210c,53,54),(0x115a3f,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(232,![5,1,-40,-18,-24,0,3,7,23,21,-24,32,1]),(1512,![7,2,18,-5,10,-5,-40,-14,13,6,2,19,13]),(1540,![15,-15,-8,5,-12,12,-19,25,-6,-40,14,20,-15]),(354,![40,-8,-37,27,36,17,-13,-31,8,3,-18,-22,-30]),(2217,![14,15,23,-40,2,27,2,-2,-18,-1,-24,3,-25])]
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
theorem conclusion : AffineWireTree.Solves t10097 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10097

namespace W113Vega13.C00.N10099
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10099
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10099.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x285e525286638b3934f6,0x11021000011,[.raw 2 0x3d7dff5 10 0x1320201330224020206]⟩,⟨2,0x21d1ad9b884479f78014,0x1001020111000,[.raw 2 0x1f7f57f 21 0x139023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x6d1dfe44020485054d0e,0x1001010121000,[.raw 2 0x1f7777f 34 0x1390207843503c23003c22e0b2a042909e22402ca2101b42003ae1d02a218109b15]⟩,⟨2,0x3923f53b257642824748,0x1001010200111,[.raw 2 0x1f77fd5 23 0x130020c0414390f37053614240a230220021f061d1411]⟩,⟨2,0x839b03dd1e6bb044efa,0x1001010121100,[.raw 2 0x1f7775f 21 0x13902020405390a36053014240220021f061d140f]⟩,⟨2,0x22f22e8faf9a6b3af286,0x1001102111000,[.raw 2 0x1f5f57f 8 0x134020304012e02]⟩,⟨2,0x2cac3b189e0dcdcbce06,0x110101020011,[.raw 2 0x35ddff5 21 0x5390a36053014240220021f061d140f0139020204]⟩,⟨2,0x26f1d6146929a9212a66,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020134020304]⟩,⟨2,0x24deedb803acd3813ce2,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13402012e020304]⟩,⟨2,0x23d217a4daa86e6e7d66,0x111021000011,[.raw 2 0x357dff5 12 0x132020b0401390224020206]⟩,⟨2,0xd5e143ff21640b07a0e,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013402]⟩,⟨2,0x6e1e2b74b816677bb62,0x1100120111100,[.raw 2 0x17df55f 10 0x1330224020206013202]⟩,⟨2,0x222bca5aa92bdddf77ce,0x110010201111,[.raw 2 0x35f7f55 10 0x12e0222020306013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10099.length) := [(0x1504d068ef78bf0ad6fa,2,39),(0x2cad56191b8df3367078,13,48),(0x41c89c10d82a112fa36c,13,54),(0x49477dd84ef300889f4,14,29),(0x2cd2d8467ace5d51af8,14,39),(0x1e4a3325fb6f80383f36,14,48),(0x63aa0ea78b8ea9cb5b42,14,51),(0x172bc6dfccb637e19cd8,15,16),(0xd41c46bbedbdf2b45aa0,15,34),(0xa2c8d56f9d13b630030,15,54),(0x5690b80e3bc0cebbd4d8,15,56),(0x17c63e2fbf973f446880,16,33),(0x57b6904be745049006ee,16,49),(0x9a07a48e9633e398fee,16,53),(0x4382659d085683c235c6,16,56),(0x325e190ca33b4c902884,17,34),(0xed08ac746d79e5ad924,17,35),(0x9cc209d3ad562a450a,17,39),(0x3c39b9ecb0ae69099bbc,17,48),(0x5903eb22527e47fb1c7e,17,52),(0x12b9837233a38598d8d4a,17,54),(0x1395185dac6acc0a9568,17,56),(0x12ccf1ec1a12ab5832bc,18,29),(0x7ed643dc396b0a2b06c8,18,34),(0x1a57538772fbbb914ee0,18,50),(0x19ae1986d8fc484e67b0,18,51),(0x8b79292b5f590c7825bc,19,34),(0x4b79a3d1eee9c51390ce,19,54),(0x7e0c0c5897e0ff8f5f18,20,36),(0x50918e63cc0da472b1fc,21,57),(0x1b84a2b74065f1a734204,22,36),(0x11b1ee29132a50bd5c6e0,22,54),(0x315be17cde00427a4796,23,55),(0x4a4f1a6ab482b5348072,23,57),(0xba58e212a2e640ec6d7e,24,57),(0xf6c476a425b295a57366,25,44),(0x1878abd6985a981240b4,25,48),(0x7fcfe32b1bf02bb9f27c,26,34),(0xd0f89c5b1688ed2de846,26,48),(0x523c684a3b92eab87e6,26,54),(0x19229438d12a25e34ec2,26,56),(0x4d302cc11010e4206cf8,28,36),(0x573d8bbf35c3e8d226e,28,52),(0x1cf0c44cecea7c63b2c2,28,54),(0x47cb496e9d3741a2d92,29,42),(0x9dc5b27105b9b2563332,29,48),(0xde9f1085b3b408d707b0,29,54),(0x66be2daf870907090ecc,29,55),(0x1082b58672e865b312d2,30,55),(0x14342aaedeee80cdd128,30,56),(0xbc90535e9ae0257cfa2,31,44),(0x285a382cb2d0209471b0,31,55),(0xe8e3f8f31c9f0d93c74,32,32),(0x5f75e8cc8402244f332,32,56),(0x898e045f96e386e31daa,33,54),(0x6777fd2814608c67d58,35,38),(0x178d3e1fe589b47d0566,36,40),(0xf3956b7cf8741a8cfc0,38,48),(0x60f6a1d34a55e003ecd,38,54),(0x93db7f32d2f28f4583c,38,55),(0x9affe026869f3afeec3,39,48),(0x12ead51940080702dc1,39,53),(0x80285ec520017e7c8a5,39,55),(0xbea1f6eed0489bfd63d,40,44),(0x1221624b149bace96cf,40,54),(0x791e8aca3f0639f47f2,40,55),(0x139671128fcf8491fa3f,40,57),(0x5a65d571d8aeb99c61a,41,55),(0x1826e98f6da13237bbf,42,44),(0x15dbe3a2eba88805e774,42,48),(0xa583b606a42074a99ab,42,50),(0x25ee83f3ef0ebc0424f,42,51),(0x5aa62c554f0891a13b0,42,54),(0x163f6f1f57a3252742bdc,44,46),(0x2f77492b924e1344bb0f,46,56),(0xa775d66941200fe76d0f,49,51),(0x88a35fdedfdb1f1a5dc5,50,50),(0x1d72da52779d6b6cf3288,52,52),(0x1c7c3fb9f8dc24b85f89,53,56)]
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
theorem conclusion : AffineWireTree.Solves t10099 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10099

namespace W113Vega13.C00.N10100
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10100
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10100.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x1265b8ca0ec986500,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020134020304]⟩,⟨2,0x19bae2dc7324ebe9e,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013902]⟩,⟨2,0x2abb5e09c73e1f4a6,0x11021000011,[.raw 2 0x3d7dff5 10 0x1320201330224020206]⟩,⟨2,0x19cf96ecf6a41e36,0x110021000111,[.raw 2 0x35fdfd5 23 0x12e020a340f330a32052c1e240a22021d081814031e13]⟩,⟨2,0x4eccf5b5bfbf983a,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x165543e868385ad5e,0x1001210111000,[.raw 2 0x1f7757f 23 0xa340f330a32052c1e240a22021d081814031e13013902]⟩,⟨2,0x100c3e8fe38c41b0e,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013402]⟩,⟨2,0x29a35e248652a772,0x1001200111001,[.raw 2 0x1f7f57d 6 0x13102012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10100.length) := [(0x3848ee4288f864838,3,24),(0x9b63cc2abf8926a18,3,32),(0xbeaaea71624edd63c,3,52),(0x3565ff1a149f0754,11,24),(0xfe955fdcf4f7ad94,12,29),(0x21c5e2f4411636a18,14,51),(0xfe336680bfd37ec0,14,56),(0x6e0d34b4edbe168f8,15,34),(0x1d11a4ec10d918124,15,36),(0xad59898d334ef9a2,15,44),(0x1df7bd08df9f9394,15,51),(0x30ae37ca1512086e4,15,56),(0x3d93c5eb2d2291c7c,16,36),(0x16e767e07faa32c38,16,51),(0x1a478dc80701fa078,17,29),(0x5e1c45836562ff16c,17,34),(0x113cb68c86a5130bc,17,51),(0x2c84a977510214986,17,54),(0x21f7b8baa36dbe742,17,56),(0x1bd7106ea8ddeb0ee,18,50),(0x79e2f178467d4b66,18,52),(0x242276f768c718648,19,48),(0x7c4a43f7efafd42a,19,52),(0x7dc81ef59fb9301c,20,54),(0x188694fc007fb2a0c,22,35),(0xa12a0e902a9bac384,22,36),(0x2b3338eda7970c620,22,51),(0x1f45572505b731cde,22,54),(0x7516f6fd26e9fde7c,24,34),(0x125255521ccb1d3e6,24,44),(0x2acaa3b30d4d9d246,24,48),(0x3f8045943787fd478,24,57),(0x9460a3b27ec743a08,25,35),(0x8606c4878169a6d10,25,44),(0x11c4fafbd77a37b94,26,34),(0x36978c11915bc7f1c,26,35),(0x2fc47bde4d20e5edc,26,56),(0x25e82c12fc207f382,27,48),(0x6b1f6098554f06478,28,36),(0x216e8889a55a3114,28,54),(0x31f0b6fb6546f2a14,29,36),(0x5a7df8ec560abcef8,29,48),(0x40c2190bc1dea6a0,29,49),(0x29657d35269dd6448,29,52),(0x686f7c49871038696,29,54),(0x371be804b7444912,29,57),(0x29c46237d6877bf8,30,35),(0x32a64d4060aa8539c,31,34),(0x2aa5055b83b1877b6,31,56),(0x5fe2e9ba065d5fe0c,32,35),(0x14f198d48e4f4ed30,32,44),(0x3d85545e85430968,32,49),(0x291adca615372f4dc,32,54),(0x12d6d5dd4b4a29b08,33,34),(0x33bd7e169febe49b0,33,36),(0x39fdf18fd9e4f8224,33,54),(0x73adb94e661894ab4,34,53),(0x3a745e51c88c2fae,35,39),(0x4acb876d3449f9a0,36,40),(0xe61cc300ba8ba4792,36,44),(0x1db7739b484ab7e00,36,49),(0x58adf3722ff0faac,38,48),(0x2041127a20a47331,38,54),(0x1210fe916e8067b5,38,56),(0x104333a2a5b15804,39,56),(0x2279723bab38cffb,41,48),(0xb79af49ea45962,42,48),(0x52e9feeb064389ae,42,54),(0x3c0101244e2f06a51,43,50),(0x5f79f5cc561a58d52,44,45),(0x248e925844fb11ee4,44,46),(0x77ec2a7ca90a75b2a,44,50),(0x26f71fc774799ec53,46,46),(0x16b9eb5c7272f4c02,46,56),(0x14e60e61ebb0fed3d,47,48),(0x3039a2f7e4f6cab18,48,48),(0x1302d44e013cc9ab6a,49,51),(0x40ba3ca33d59cb329,49,54),(0xde214a8252474cd22,50,55),(0x44f38740e29cc8c9c,51,51),(0x52acb232d60e0e10a,51,55),(0x249216e62ec7a74d2,51,56),(0xcdafd3f83e74ad87a,52,52),(0x71ea0de660b794ad,56,56)]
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
theorem conclusion : AffineWireTree.Solves t10100 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10100

namespace W113Vega13.C00.N10102
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10102
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10102.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x3b854,0x11021000011,[.raw 2 0x3d7dff5 12 0x13202013601350133022408]⟩,⟨2,0x51dd5,0x1001010200110,[.raw 2 0x1f77fd7 23 0x13702052e052d052c14240a230420021d021c02120f13]⟩,⟨2,93476,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020134020304]⟩,⟨2,38532,0x110021000111,[.raw 2 0x35fdfd5 23 0x12e02053605340a330a2c14240220021d021904181413]⟩,⟨2,87477,0x1001120111000,[.raw 2 0x1f5f57f 23 0x53605340a330a2c14240220021d021904181413012e02]⟩,⟨2,0x1b4fb,0x1100120111100,[.raw 2 0x17df55f 12 0x13601350133022408013202]⟩,⟨2,89533,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10102.length) := [(12776,0,0),(25278,0,1),(25594,0,2),(25303,0,3),(25183,0,4),(25593,0,5),(25630,0,6),(25612,0,7),(25408,0,8),(25382,0,9),(25553,0,10),(25665,0,11),(25431,0,12),(12959,1,1),(25420,1,2),(25399,1,3),(25857,1,4),(25139,1,5),(24944,1,6),(25522,1,7),(25782,1,8),(25746,1,9),(25129,1,10),(25907,1,11),(25375,1,12),(12629,2,2),(25673,2,3),(25702,2,4),(25537,2,5),(25405,2,6),(25351,2,7),(25489,2,8),(25523,2,9),(25539,2,10),(25314,2,11),(25620,2,12),(0x19d8aa,2,51),(12812,3,3),(25021,3,4),(25462,3,5),(25570,3,6),(25737,3,7),(25300,3,8),(25354,3,9),(25812,3,10),(25905,3,11),(25104,3,12),(0xb6722,3,29),(0x17aab2,3,44),(0xeb242,3,53),(12565,4,4),(25003,4,5),(25067,4,6),(26093,4,7),(25665,4,8),(25677,4,9),(25336,4,10),(26958,4,11),(24352,4,12),(12881,5,5),(26038,5,6),(25493,5,7),(25246,5,8),(25263,5,9),(25777,5,10),(25179,5,11),(25501,5,12),(13159,6,6),(25226,6,7),(25221,6,8),(25199,6,9),(25765,6,10),(24413,6,11),(26345,6,12),(12599,7,7),(25563,7,8),(25540,7,9),(25337,7,10),(25123,7,11),(25834,7,12),(12818,8,8),(25683,8,9),(25226,8,10),(25786,8,11),(25338,8,12),(12820,9,9),(25233,9,10),(25798,9,11),(25310,9,12),(12891,10,10),(24954,10,11),(25994,10,12),(12603,11,11),(25950,11,12),(11960,12,12),(0x5793b,12,29),(0x16fd95,12,50),(0x4e3dd,12,53),(92501,14,33),(0x12f901,14,35),(0x79ac9,14,36),(13502,14,46),(94696,14,50),(0x318d0,15,36),(0x39ee6,16,53),(74005,17,29),(3553,17,33),(0x1baef,18,50),(1290,24,29),(58113,24,33),(0x8081e,24,34),(0x185c05,24,35),(0x1dc7ea,24,36),(0x91243,24,44),(0x274c1,24,49),(0x4ed1e,24,51),(32836,24,55),(0x7c330,25,44),(37347,25,52),(62795,25,53),(66099,25,55),(41990,26,52),(12317,26,53),(0x7e06a,29,36),(0x5e670,29,45),(0x49a31,29,52),(0x6f26d,32,35),(0x136aca,32,36),(38187,32,44),(0x39bd1,32,45),(0x4ec56,32,51),(0x34de6,32,53),(2353,33,52),(57351,33,54),(0xfd381,33,55),(0x5628e4,34,36),(0x8b2ae,34,46),(0xf39e7,34,51),(0x7255f,35,44),(0x2a633,35,50),(0x889d8,35,52),(0x232c1,35,53),(0x3211e4,36,44),(0xedf89,36,49),(87735,36,51),(0x582aff,36,53),(0x5e5d0a,36,54),(0x2594b,44,44),(0x157c9c,44,46),(0x69978,44,51),(19554,44,53),(0x8b30d,44,55),(0x316fa,45,52),(0x1f684,45,53),(0x9229c,46,46),(0x28049,47,48),(0x2ac30,47,49),(0x507e7,48,52),(0x27ba6,49,50),(0x1884d9,49,51),(45695,49,52),(0x92621,49,53),(0xdcc2c,50,55),(0x32cd8,51,53),(0x111211,51,55),(0x46d65,53,53),(0x1fd895,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(939,![11,-24,-6,3,-25,22,40,-8,-14,-14,22,-34,6]),(1274,![18,3,-15,-40,7,3,13,-6,14,14,-26,-13,-3]),(470,![0,6,14,-7,-13,-6,12,6,-2,-2,4,7,-40]),(28779,![4,-4,0,1,3,1,-3,1,-1,-1,1,3,-1]),(652,![40,-39,3,11,27,12,-31,8,-13,-13,12,28,-13]),(46159,![2,-2,-3,0,-1,2,4,-2,-1,-1,3,-3,-4]),(575,![23,-17,-29,0,-13,18,40,-15,-6,-6,26,-32,-36]),(780,![12,1,-4,15,35,4,-7,-21,1,1,-8,-40,30])]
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
theorem conclusion : AffineWireTree.Solves t10102 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10102

namespace W113Vega13.C00.N10106
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10106
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10106.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x77e23c4,0x1001010100112,[.raw 2 0x1f777d7 8 0x130020c04013702]⟩,⟨2,0x18e8d35,0x110021000111,[.raw 2 0x35fdfd5 23 0x12e02053605340a330a2c14240220021d021904181413]⟩,⟨2,0xd5c386c,0x11021000011,[.raw 2 0x3d7dff5 10 0x1320201380224020b06]⟩,⟨2,0x72b5abb,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020134020304]⟩,⟨2,0x126a7c3,0x1001020111100,[.raw 2 0x1f7f55f 10 0x1380201320224020b06]⟩,⟨2,0xab3757d,0x1001010102110,[.raw 2 0x1f777d7 6 0x13a02013702]⟩,⟨2,0x47d0c45,0x1100120111100,[.raw 2 0x17df55f 10 0x1380224020b06013202]⟩,⟨2,0x21c4b5f,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013402]⟩,⟨2,0x18dc067,0x110101012001,[.raw 2 0x35dddfd 6 0x13702013a02]⟩,⟨2,0x30a0877,0x110101011002,[.raw 2 0x35ddd7f 8 0x137020130020c04]⟩,⟨2,0x8f2750,0x1001120111000,[.raw 2 0x1f5f57f 23 0x53605340a330a2c14240220021d021904181413012e02]⟩,⟨2,0x66c20cd,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1380224040132020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10106.length) := [(0xfe722,0,0),(0x1fd2c0,0,1),(0x1fd465,0,2),(0x1fcdb7,0,3),(0x1fcc77,0,4),(0x1fce9f,0,5),(0x1fcee5,0,6),(0x1fce58,0,7),(0x1fd28f,0,8),(0x1fcd8c,0,9),(0x1fce7e,0,10),(0x1fd1db,0,11),(0x1fd0f5,0,12),(0xfe5a6,1,1),(0x1fcac7,1,2),(0x1fce8d,1,3),(0x1fd4d1,1,4),(0x1fd109,1,5),(0x1fcde3,1,6),(0x1fd296,1,7),(0x1fcfa1,1,8),(0x1fce9c,1,9),(0x1fce2a,1,10),(0x1fcbad,1,11),(0x1fcb6d,1,12),(0xfe588,2,2),(0x1fced4,2,3),(0x1fd546,2,4),(0x1fd0b6,2,5),(0x1fcb4c,2,6),(0x1fcf59,2,7),(0x1fd0c4,2,8),(0x1fcd9d,2,9),(0x1fcf33,2,10),(0x1fd114,2,11),(0x1fcd74,2,12),(0xe66afdb,2,51),(0x462c9877,2,58),(0xfeab5,3,3),(0x1fcfac,3,4),(0x1fcd01,3,5),(0x1fd1d6,3,6),(0x1fcec7,3,7),(0x1fc957,3,8),(0x1fd16d,3,9),(0x1fd3d1,3,10),(0x1fcf9a,3,11),(0x1fd2e4,3,12),(0xfe69c,4,4),(0x1fcce1,4,5),(0x1fcf1c,4,6),(0x1fcb6b,4,7),(0x1fd0a7,4,8),(0x1fd13f,4,9),(0x1fce13,4,10),(0x1fd432,4,11),(0x1fd36b,4,12),(0xfe878,5,5),(0x1fce48,5,6),(0x1fcd25,5,7),(0x1fd25d,5,8),(0x1fd04c,5,9),(0x1fcd45,5,10),(0x1fd23e,5,11),(0x1fcfe7,5,12),(0xfeab1,6,6),(0x1fd231,6,7),(0x1fccd8,6,8),(0x1fd017,6,9),(0x1fd1c1,6,10),(0x1fc750,6,11),(0x1fce9f,6,12),(0xfe695,7,7),(0x1fd2f0,7,8),(0x1fd0e1,7,9),(0x1fcf80,7,10),(0x1fcfe1,7,11),(0x1fd046,7,12),(0xfe9cd,8,8),(0x1fcb71,8,9),(0x1fcb63,8,10),(0x1fcda4,8,11),(0x1fca19,8,12),(0xfe99c,9,9),(0x1fced2,9,10),(0x1fccf1,9,11),(0x1fced6,9,12),(0xfea7b,10,10),(0x1fcf9f,10,11),(0x1fd286,10,12),(0xfeafd,11,11),(0x1fcf83,11,12),(0xfe824,12,12),(0x5a4031d9,12,29),(0xfc576a9,12,32),(0x84292d2e,12,34),(0x19a17e7,12,35),(0x5139bea8,12,44),(0x72112398,12,50),(0x24a4ef07,12,53),(0x34c312fd,14,35),(0x24bac047,15,36),(0x8501d5,17,44),(0x13425b08,17,57),(0x784e47aa,24,36),(0x3b62135f,24,58),(0x1b44bd2,25,52),(0x16823aae,29,36),(0x1f58c21,29,51),(0x21f7fa6a,29,58),(0x7c96164f,32,36),(0x116d1406,32,51),(0x681a5b,32,58),(0x293f24,33,36),(0x476730b,33,57),(0x2d5d8161,34,36),(0x51184b34,34,45),(0x366d718a,34,51),(0x399cdb6f,34,56),(0x2b3305e1,34,58),(0x4a113fef,35,44),(0x17595f2e,35,48),(0x533c388,35,49),(0x6da826f0,35,52),(0xec3677af,35,53),(0x150a4ab59,35,54),(0xb9e9bba2,36,44),(0x740a0ed2,36,48),(0x15ea1d6e,36,49),(0x1bfeeebf3,36,53),(0x13889c152,36,54),(0x488d6a57,36,55),(0xb466c0cb,36,57),(0x3117714,43,53),(0xa5607322,44,46),(0x2eaf15ec,44,51),(0x18c0d060,44,52),(0x4faea2c3,44,58),(0x8fb5c2e,46,48),(0x2b775a28,46,53),(0x3b984c4b,47,48),(0x22c76bf9,48,50),(0xd941ee3,48,51),(0x1655a4d0,48,52),(0xc94788a,48,56),(0x1fc31d15,48,57),(0x28fc2359,49,51),(0x318fe254,51,53),(0x194fdc90,52,53),(0x3ddf51,52,57),(0x32be4a2,52,58),(0x4a2ae2,53,54),(0x29ba85a3,53,58),(0x12756e92,54,57),(0x2431d56c,56,57),(0xdd38498,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(40896,![32,-40,-17,3,36,22,-13,24,-31,-31,17,-13,-15]),(0x64dd7,![5,4,-16,5,-1,-11,39,-1,0,0,3,-40,-1]),(0xa6273,![9,9,8,-40,15,26,7,-17,-1,-1,-22,-9,8]),(0x99c18,![16,-22,-16,-14,-36,40,30,2,-24,-26,30,-16,-3]),(0x820b3,![27,-29,15,13,40,12,-36,-1,-24,-35,13,30,12]),(0x483e4c,![17,-16,-40,5,15,-9,2,-9,16,7,3,-6,-5]),(0x60b21,![21,6,9,-34,-5,5,-11,9,40,-31,-14,1,-23]),(0xa2dbd,![8,17,-7,-18,-29,9,40,-22,-1,0,8,-9,5]),(0xebbf3,![11,-14,-7,19,2,-16,12,12,-22,-22,40,-6,8]),(0x87a124a,![1,0,-4,1,2,0,0,-1,1,1,-1,-4,3]),(0xc1190,![18,-15,-20,-11,11,0,8,1,3,2,-1,-2,-40]),(0x62ef4,![3,-1,0,-3,3,1,0,2,-2,-3,1,-4,2]),(0x3c741bc,![2,-1,-3,-1,-2,0,4,-1,0,0,2,-1,-3]),(0x7e746,![16,19,27,-6,-28,-18,-4,22,6,-40,23,18,-16])]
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
theorem conclusion : AffineWireTree.Solves t10106 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10106

namespace W113Vega13.C00.N10108
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10108
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10108.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x169a1b8ace42db0f624,0x1001010121000,[.raw 2 0x1f7777f 36 0x13b0201e13a05a33503c23001e12f082a072903f42402ca215a2001be1d01aa180c8e17]⟩,⟨2,0x2940d9e92254bff3e98,0x1001020111000,[.raw 2 0x1f7f57f 21 0x13b023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,0xd6bf2a0e02a6c02016,0x1001010100112,[.raw 2 0x1f777d7 8 0x130020c04013702]⟩,⟨2,0x1e605cf26af06c0c9bc,0x11021000011,[.raw 2 0x3d7dff5 10 0x1320201330224020206]⟩,⟨2,0x486a03606af8ede01e,0x1001102111000,[.raw 2 0x1f5f57f 8 0x134020304012e02]⟩,⟨2,0xe4be54cca20babe694,0x1001020110001,[.raw 2 0x1f7f5fd 14 0x13b013a0130020c08012f020304]⟩,⟨2,0xc86bc936343c7c953a,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020134020304]⟩,⟨2,0x5b286530467787d30a,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013402]⟩,⟨2,0x43db18ce25038b0b80,0x1021010001011,[.raw 2 0x1f77f75 21 0x12c02053a053905350a340a30052f0820020f1411]⟩,⟨2,0x1318b36365514e9cc24,0x1001010101112,[.raw 2 0x1f77757 10 0x130020c020306013a02]⟩,⟨2,0x8db8ec2e2ad51a4b96,0x1020110001,[.raw 2 0x3f7f5fd 14 0x13b013a013006012f020c020306]⟩,⟨2,0x1b59ae4fd04345b9278,0x110101020001,[.raw 2 0x35ddffd 8 0x13a020138020104]⟩,⟨2,0x2088ee114a64984598,0x110101020011,[.raw 2 0x35ddff5 8 0x13a020104013802]⟩,⟨2,0x8ed51a1cbf8fe73c1e,0x110101010002,[.raw 2 0x35dddff 10 0x13a020130020c020306]⟩,⟨2,0x1549324b45aecb0cf06,0x110010201111,[.raw 2 0x35f7f55 10 0x12e0222020306013402]⟩,⟨2,0x20c4bfb09c696b57832,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13402012e020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10108.length) := [(0xa35479569690f5d322c,1,17),(0x27a5908c416b9e52ca8,12,20),(0x34cdf3e32f26f0799c,14,39),(0xc4535f65f181508bb0,14,50),(0x15ba485e778ae20c214,15,48),(0x408cf93aec95b7a47a0,15,57),(0xf9740fb82918df21b4,16,16),(0x16599cd5049458ad940,16,17),(0x1244c0ea3e045ec97ec,16,24),(0xb5afdd937a603d0b4,16,33),(0x3df4cc59abdf9fd4c64,16,53),(0x19b077d7090856e0620,17,34),(0x18aa24d4dd10540b844,17,35),(0xab5a7062c1a08af882,17,52),(0x6a453a4fb35ce0bca1e,17,53),(0x27a61974df54bf1508c,17,59),(0xd734fda1a66eb125a0,18,32),(0x100a10b3b14498feff8,18,47),(0xdc08a758917582b928,18,50),(0x6a20e2e17d47f65130,19,32),(0x58b49dc49c131aced54,19,48),(0x6f223f752dee545472,19,53),(0x35c50e426096c3fee1a,19,57),(0x362a6567b1b791f0dc0,20,35),(0xd22556091a900da7814,20,36),(0x10b4a6d6f55faf33bfc,20,57),(0x7e17d4102c8a081b0d8,22,35),(0x140bc2900aa7c26d308,22,36),(0xaf09b886c46370f4a2,22,57),(0x2025fe1589534735160,22,59),(0x2553a880ce0874170b0,24,35),(0x40a6b6285ee7ea9325a,24,48),(0x3a81976a95fdfbf88a2,24,59),(0x35fedd69aacce5e505a,25,44),(0x19005ce6778cfb77b08,25,52),(0x2a0596107bb47a272e2,26,53),(0xdff98c68f0053d69a8,26,57),(0x54508515bffe0737ff0,26,59),(0x4494790045d1c54d3d0,28,36),(0x6a4311789298604b59c,29,35),(0x1f9b1124b3fc89d09d8,29,52),(0x2d3a44c2ebee205e36c,29,53),(0x46f03a19305646ea946,29,57),(0xaa2d49ba7f33ab2cb2,29,58),(0x47d3689d17bdc86c16,31,58),(0xc8828dea4dd31129aa4,32,36),(0x1a1f154906b4a171cde,32,48),(0x137d8c7bea20685993c,32,57),(0x1dfb5a7c1fc88877528,33,36),(0x1ab25e7559e55be34,33,57),(0x18e723c54e42905f850,35,38),(0x338d3cf30dae6522dc,35,42),(0x7c2b265a2c6ae82b0,36,38),(0x1851454a9636683e04a8,36,44),(0x538025acb244af0d88,39,44),(0x1793543f128a04094a,39,46),(0x2f1c7f0a6cc9946370,39,50),(0xa198d6a66dd46a94f7,39,54),(0x6c86de3c92fdb948aa,39,58),(0x22615a25d6ba5c6cee4,43,50),(0x1f454807ea34bceb5106,44,46),(0x7f98b6028c04b572125,44,58),(0x4e5bafbb6c61eee22e9,46,50),(0xcaeded594a5daa2d88c,47,48),(0x6c42bd0a593507e2809,47,54),(0xa8f72c6104ddd0a2072,48,48),(0x30d5018c2cc290e8a8b,48,51),(0xc76ddb39d30c9fe54fb,48,53),(0xc573ff81675a4beeecc,49,57),(0x16f9dc5a006feff7a7f5,49,59),(0x8de7a95104309a98,50,58),(0x1221376e5dea75d62d4c,52,52),(0x1f3e51e88066c53096e,53,53),(0x23a7b25093403ff71c6,53,57),(0xee04654a01a487c4a2,55,58),(0x615a488750aff05993f,58,58)]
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
theorem conclusion : AffineWireTree.Solves t10108 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10108

namespace W113Vega13.C00.N10109
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10109
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10109.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,65615,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013b02]⟩,⟨2,0x3bef4,0x1001010111200,[.raw 2 0x1f7757f 6 0x13802013b02]⟩,⟨2,0x1a053,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020134020304]⟩,⟨2,0x3d3b9,0x11021000011,[.raw 2 0x3d7dff5 10 0x1320201330224020206]⟩,⟨2,0x1d063,0x110101020001,[.raw 2 0x35ddffd 8 0x13a020138020104]⟩,⟨2,71070,0x110101020011,[.raw 2 0x35ddff5 8 0x13a020104013802]⟩,⟨2,0x1cb86,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013402]⟩,⟨2,1797,0x1001010121110,[.raw 2 0x1f77757 8 0x138020104013a02]⟩,⟨2,5871,0x110010201111,[.raw 2 0x35f7f55 10 0x12e0222020306013402]⟩,⟨2,16245,0x1100120111100,[.raw 2 0x17df55f 10 0x1330224020206013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10109.length) := [(3471,0,0),(7251,0,1),(7589,0,2),(6977,0,3),(6811,0,4),(7111,0,5),(6424,0,6),(7416,0,7),(7035,0,8),(6944,0,9),(6652,0,10),(6858,0,11),(6938,0,12),(0x13167e,0,35),(0x6de6b,0,57),(3597,1,1),(7602,1,2),(6798,1,3),(7148,1,4),(7010,1,5),(6193,1,6),(7125,1,7),(7052,1,8),(7033,1,9),(6599,1,10),(6787,1,11),(0x2ce6c3,1,12),(0x25d74,1,18),(0x1097c5,1,51),(0x130f46,1,52),(2583,2,2),(6578,2,3),(8044,2,4),(7151,2,5),(7763,2,6),(5643,2,7),(7161,2,8),(7677,2,9),(6715,2,10),(6539,2,11),(6909,2,12),(3739,3,3),(7466,3,4),(6674,3,5),(7529,3,6),(6141,3,7),(6692,3,8),(6783,3,9),(7743,3,10),(7599,3,11),(7499,3,12),(0x9e256,3,47),(0xc2ea4,3,53),(3524,4,4),(6896,4,5),(6273,4,6),(7125,4,7),(6773,4,8),(6684,4,9),(7065,4,10),(7331,4,11),(7359,4,12),(3556,5,5),(6710,5,6),(7297,5,7),(7127,5,8),(7125,5,9),(6591,5,10),(6659,5,11),(6681,5,12),(3569,6,6),(7576,6,7),(6750,6,8),(6380,6,9),(7762,6,10),(7664,6,11),(7280,6,12),(0x111ac4,6,44),(12824,6,57),(3437,7,7),(7337,7,8),(7652,7,9),(6374,7,10),(6150,7,11),(6368,7,12),(0x11428f,7,44),(3572,8,8),(7163,8,9),(6621,8,10),(6650,8,11),(6723,8,12),(3471,9,9),(6552,9,10),(6735,9,11),(6722,9,12),(4060,10,10),(7926,10,11),(7652,10,12),(3861,11,11),(7594,11,12),(0xaf6b3,11,53),(3726,12,12),(0xd58ec,12,29),(0x143ee8,12,34),(0x23b302,12,57),(31716,15,44),(0x425c3,16,51),(0x22302,17,51),(28443,18,50),(34620,19,25),(4383,19,50),(14751,19,52),(2018,20,36),(0x10b47f,21,35),(14397,22,35),(0xf2539,22,36),(57416,24,36),(37389,24,44),(49192,25,34),(5267,25,39),(0x1ede9,25,44),(66329,25,54),(0x4e252,27,35),(54325,29,35),(0x237fe,30,44),(0x4848c,31,44),(0x21cbfa,32,36),(36881,32,44),(0x5c2ea,32,51),(0x1090fb,33,35),(0x40dd8,33,51),(0x199dfd,34,36),(0x28ef1e,34,51),(0xc0e5f,35,49),(0x112b60,35,50),(0x72a70,35,53),(0x63453,35,54),(0xaf660,35,55),(0x226691,35,59),(0x11506f,36,36),(0x44f817,36,44),(0x592df,36,48),(0x6de52,36,52),(0x6de3c,36,53),(0xc2958,36,58),(0x2947b1,36,59),(8520,39,50),(6928,39,52),(377,39,53),(8234,39,58),(0x1c4ee7,44,46),(0x4fcb1,44,51),(0x75346,44,56),(0xc8dde,47,48),(0x2acfb4,47,59),(0x3e287,48,50),(0x101316,48,51),(0x44d87,48,53),(0x8fc23,49,57),(0xabc80,51,56),(0x88200,52,52),(0x72503,52,57),(0x18b64,53,59),(0x7358b,54,57),(0x7a686,57,58),(48376,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(604,![13,33,26,12,39,-2,-40,-30,-2,-2,-12,7,14]),(111,![3,24,-40,-4,13,8,22,-21,8,9,-8,-7,1]),(862,![8,16,7,-28,-10,16,-23,26,16,16,-40,-33,-25]),(4646,![14,-3,-40,-9,19,-2,22,-26,-2,14,4,-7,-3]),(56237,![0,0,0,0,2,1,-3,0,1,3,-4,-2,1])]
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
theorem conclusion : AffineWireTree.Solves t10109 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10109

namespace W113Vega13.C00.N10111
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10111
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10111.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x32d82,0x11012000011,[.raw 2 0x3d77ff5 10 0x132020139020c020b06]⟩,⟨2,0x1a65a,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020139020b04]⟩,⟨2,76945,0x1001010102110,[.raw 2 0x1f777d7 8 0x13a020c04013702]⟩,⟨2,21249,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020134020304]⟩,⟨2,28879,0x1001102111000,[.raw 2 0x1f5f57f 8 0x134020304012e02]⟩,⟨2,64349,0x110101011002,[.raw 2 0x35ddd7f 8 0x137020130020c04]⟩,⟨2,24503,0x110021000111,[.raw 2 0x35fdfd5 37 0x12e0201963a01963901c83402f733323202c52c0429062805ee243222461d01c81806d219]⟩,⟨2,0x3589b,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1380224040132020b04]⟩,⟨2,88267,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013402]⟩,⟨2,0x234d9,0x1001010100112,[.raw 2 0x1f777d7 8 0x130020c04013702]⟩,⟨2,13798,0x110010201111,[.raw 2 0x35f7f55 10 0x12e0222020306013402]⟩,⟨2,1739,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10111.length) := [(1538,0,0),(3804,0,1),(4264,0,2),(3807,0,3),(3850,0,4),(3982,0,5),(4056,0,6),(4010,0,7),(3038,0,8),(4384,0,9),(3640,0,10),(3913,0,11),(4257,0,12),(1832,1,1),(4126,1,2),(3487,1,3),(4410,1,4),(3904,1,5),(3490,1,6),(4330,1,7),(3542,1,8),(4056,1,9),(3376,1,10),(3731,1,11),(4255,1,12),(2615,2,2),(2773,2,3),(3300,2,4),(3918,2,5),(2548,2,6),(4960,2,7),(4424,2,8),(3394,2,9),(3268,2,10),(4279,2,11),(4595,2,12),(0x173909,2,51),(0x8e7e8,2,53),(0x345709,2,58),(2191,3,3),(3973,3,4),(3866,3,5),(4653,3,6),(3201,3,7),(3608,3,8),(3731,3,9),(4429,3,10),(3386,3,11),(3159,3,12),(0xaa094,3,53),(2122,4,4),(3153,4,5),(4296,4,6),(3502,4,7),(4234,4,8),(3613,4,9),(3932,4,10),(3335,4,11),(3222,4,12),(1961,5,5),(3781,5,6),(3736,5,7),(4206,5,8),(3501,5,9),(4122,5,10),(4007,5,11),(3703,5,12),(2235,6,6),(2824,6,7),(3857,6,8),(3930,6,9),(4274,6,10),(3633,6,11),(3108,6,12),(2263,7,7),(4235,7,8),(3831,7,9),(3232,7,10),(4273,7,11),(4507,7,12),(1276,8,8),(4653,8,9),(3386,8,10),(3880,8,11),(4567,8,12),(1519,9,9),(4192,9,10),(3528,9,11),(3256,9,12),(2047,10,10),(3933,10,11),(3657,10,12),(0x7383f1,10,36),(84918,10,51),(1988,11,11),(4012,11,12),(0x38cce,11,56),(45917,11,57),(2060,12,12),(0x1ef6d,12,14),(0xf510c,12,29),(0x103055,12,34),(0x264606,12,52),(0x3a515b,12,53),(26461,13,44),(64832,13,48),(0x12d5c1,14,35),(0x5916d,14,48),(0x6b83e,14,58),(6827,15,58),(0x35cf3,16,53),(0x10653a,24,35),(0x248efe,24,36),(0x9d6d9,24,44),(0x54b34,24,58),(0x282ec,25,44),(35361,25,52),(0x29eee,29,35),(0x103a11,29,36),(8927,29,45),(0x4a11d,29,48),(0x56758,29,51),(0x219a5,29,57),(42271,31,44),(0x152729,32,36),(0x3a2ea,32,51),(0x2f049,32,58),(0x26d3d3,34,35),(0x1c1e03,34,36),(0x24e98a,34,45),(0x1eabad,34,46),(0x20971,34,51),(0x10ce69,34,53),(0x11dc89,34,57),(0x2f38d7,34,58),(0x28424,35,50),(0x57270,35,52),(97365,35,53),(0x2c6a8f,36,44),(0x2eb301,36,48),(0x237f42,36,53),(0x2245a9,36,54),(0x906fb,36,55),(0xc6d2c,44,44),(0x125a02,44,45),(0x239c7c,44,46),(0x13ce52,44,47),(0x3a8d3,44,48),(44460,44,50),(0x173c45,44,51),(0x1fafb,44,58),(0x16de4a,46,46),(0x63f90,47,48),(27560,47,58),(0x560dc,48,50),(0x76fe9,48,51),(0x19911c,48,52),(0x6bd7c,49,51),(0x69f7d,51,52),(94645,51,54),(0x4bbc0,53,54),(0x6a11d,53,57),(0x7070d,54,58),(0x293fa,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(641,![10,-34,-13,-31,12,13,9,40,-19,-28,17,-33,-5]),(1392,![3,-22,3,8,-40,26,0,-6,-6,-4,21,20,3]),(3494,![1,1,-3,-4,-1,0,2,0,0,2,-1,1,0]),(1198,![4,10,40,-27,-13,2,-30,30,8,-5,-17,12,24]),(180,![40,-29,-18,10,29,18,-37,-10,11,10,-15,12,9]),(351,![25,13,-9,-4,-15,-13,-5,-2,40,-30,11,-3,-19])]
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
theorem conclusion : AffineWireTree.Solves t10111 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10111

namespace W113Vega13.C00.N10113
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10113
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10113.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3dd30,0x11012000011,[.raw 2 0x3d77ff5 10 0x132020139020c020b06]⟩,⟨2,37272,0x110021000111,[.raw 2 0x35fdfd5 29 0x12e023c391e36283469330a325f2c02290196240a220e1d281801c817]⟩,⟨2,28275,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020139020b04]⟩,⟨2,63238,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020134020304]⟩,⟨2,0x24a34,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1380224040132020b04]⟩,⟨2,77787,0x1001010100112,[.raw 2 0x1f777d7 8 0x130020c04013702]⟩,⟨2,62767,0x1100120111100,[.raw 2 0x17df55f 10 0x1330224020206013202]⟩,⟨2,47026,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013402]⟩,⟨2,0x2e589,0x1001010102110,[.raw 2 0x1f777d7 6 0x13b02013702]⟩,⟨2,67327,0x110101012001,[.raw 2 0x35dddfd 6 0x13702013b02]⟩,⟨2,23174,0x110101011002,[.raw 2 0x35ddd7f 8 0x137020130020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10113.length) := [(3356,0,0),(8449,0,1),(7956,0,2),(6792,0,3),(7444,0,4),(7531,0,5),(8096,0,6),(7824,0,7),(7821,0,8),(8109,0,9),(7597,0,10),(7680,0,11),(8475,0,12),(3792,1,1),(7683,1,2),(8311,1,3),(8305,1,4),(7800,1,5),(7449,1,6),(7351,1,7),(7668,1,8),(7450,1,9),(7548,1,10),(7823,1,11),(7098,1,12),(3968,2,2),(7252,2,3),(7986,2,4),(7870,2,5),(7794,2,6),(7754,2,7),(7659,2,8),(7238,2,9),(7741,2,10),(7866,2,11),(7295,2,12),(0x518c49,2,36),(3487,3,3),(7302,3,4),(7124,3,5),(7640,3,6),(8340,3,7),(8160,3,8),(8627,3,9),(7527,3,10),(7314,3,11),(8903,3,12),(3605,4,4),(7616,4,5),(7908,4,6),(7074,4,7),(8047,4,8),(8494,4,9),(7361,4,10),(8302,4,11),(8279,4,12),(3920,5,5),(8022,5,6),(7707,5,7),(7646,5,8),(7564,5,9),(7787,5,10),(7836,5,11),(7706,5,12),(3977,6,6),(7462,6,7),(7508,6,8),(7353,6,9),(7827,6,10),(7854,6,11),(7197,6,12),(3835,7,7),(7917,7,8),(8025,7,9),(7841,7,10),(8010,7,11),(7917,7,12),(3791,8,8),(7464,8,9),(7745,8,10),(7448,8,11),(7554,8,12),(3674,9,9),(7812,9,10),(7075,9,11),(7274,9,12),(3941,10,10),(7767,10,11),(7848,10,12),(0xcc0ac,10,36),(3694,11,11),(7357,11,12),(0x77921,11,56),(0xeac4e,11,57),(3529,12,12),(0x25b62,14,59),(37969,18,53),(0x210505,24,36),(0xbb17c,24,44),(0x3720a,24,48),(25785,25,52),(0x129581,29,36),(0x46555,29,48),(0x72364,29,51),(0xcfb93,29,58),(0x112ec4,29,59),(0x1dcf1,32,35),(0x2aabc4,32,36),(37495,32,46),(0x4e03f,32,51),(32656,32,59),(0x1be5d,33,58),(72661,34,45),(0x23eb09,34,46),(0x15f4c9,34,48),(0x13bcd7,34,51),(0x1b285a,34,57),(0x44a62,34,58),(0x4256d4,34,59),(0x129a73,35,35),(0x3d6d71,35,44),(0x5ce9b,35,46),(0x1a5014,35,53),(0x5070b4,35,54),(0x10cde7,35,56),(0x24e1b,35,57),(0x729015,35,58),(0x6f9141,36,44),(0x3e5ae1,36,48),(0xcf12e,36,50),(0x84b40,36,52),(0x89a6c,36,53),(0x91f6f,36,56),(0x5222ee,36,58),(0x2366e5,44,46),(0x532b1,44,48),(0x14a0a3,44,50),(0x16289a,44,51),(0x251ac,44,54),(33051,44,56),(0xdc87a,44,58),(0x19a5da,46,46),(0x47e81,46,54),(0x64314,47,48),(0xa9a0c,47,59),(0x158b20,48,50),(0x157e2a,48,51),(0x1030d0,48,52),(394,49,49),(0x5812f,49,51),(0x35948,49,53),(0x1d330,49,58),(0x359c9,51,52),(0x273ce,51,53),(0x5ada6,51,56),(0x945ac,51,58),(0x18e91,52,52),(0x231a0,52,59),(0xb1958,53,58),(0x210f35,53,59),(0x83abc,56,59),(0x1ada8e,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(510,![21,-13,11,27,-36,9,-4,-38,12,25,-3,40,2]),(402,![8,39,0,6,40,-13,-7,-29,7,13,-31,3,-1]),(260,![36,-25,-6,40,27,8,-13,0,-13,-29,6,-8,-38]),(96298,![0,1,3,0,0,-1,-4,2,3,-2,-1,2,0]),(494,![1,-6,-33,1,2,6,40,-23,-25,22,8,-18,-3]),(122,![4,-1,-3,-4,0,0,-1,1,2,1,-1,0,-1]),(182,![37,-15,-33,-40,0,-4,-11,8,25,11,-7,5,-8]),(23226,![0,0,3,-4,1,2,3,-2,-1,-3,0,2,-3]),(1573,![5,4,29,-40,6,22,26,-22,-10,-27,1,23,-25])]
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
theorem conclusion : AffineWireTree.Solves t10113 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10113

namespace W113Vega13.C00.N10117
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10117
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10117.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xd8e6634eb8f1b32,0x11012000011,[.raw 2 0x3d77ff5 10 0x132020139020c020b06]⟩,⟨2,0x14cf384c9f4806fa,0x11021000011,[.raw 2 0x3d7dff5 27 0x132020a3e053b0539053514330a30052f282404180411020f1e17]⟩,⟨2,0x6d207432076750c,0x110101020001,[.raw 2 0x35ddffd 8 0x13b020138020104]⟩,⟨2,0xb8695fde142da60,0x1001010121100,[.raw 2 0x1f7775f 8 0x13802013d022404]⟩,⟨2,0x615145d4f0f454e,0x1110010001112,[.raw 2 0x15f7f57 27 0x13e02193b0f39053614340a320a311930021d021c021904123217]⟩,⟨2,0xf6965370c8522e4,0x2110010001111,[.raw 2 0x35f7f55 6 0x13e02013402]⟩,⟨2,0x976c701da8986fc,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1380224040132020b04]⟩,⟨2,0x31725fcd8f70112,0x1100120111100,[.raw 2 0x17df55f 27 0xa3e053b0539053514330a30052f282404180411020f1e17013202]⟩,⟨2,0x170860a3a9bd6c6,0x1100102111100,[.raw 2 0x17df55f 10 0x139020c020b06013202]⟩,⟨2,0x631327250afb90,0x1001010101112,[.raw 2 0x1f77757 27 0x233e283905334630282c0127081a02130a120211460c5f17013b02]⟩,⟨2,0x492a75b55d9e97a,0x1001010121110,[.raw 2 0x1f77757 8 0x138020104013b02]⟩,⟨2,0x5c3769d557014e6,0x110101020011,[.raw 2 0x35ddff5 8 0x13d022404013802]⟩,⟨2,0xa861f407a476d4,0x1101110002,[.raw 2 0x3f5d5ff 27 0x193b0f39053614340a320a311930021d021c021904123217013e02]⟩,⟨2,0x5b8603c6420117a,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13402013e02]⟩,⟨2,0x1e8ac1fbd5ee6bc,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10117.length) := [(0x19d3bd041e1aa85c,1,17),(0x189f4d84e021da94,1,19),(0xe724a933691b3b48,1,34),(0x33f53397277e4788,1,51),(0x6790bf872f3a2d2a,1,52),(0x9b02c30be544763e,1,53),(0x14853be39628c6b2,1,58),(0x159527a4d74c6f8fc,11,61),(0x4ff53ca8850af9a6,12,52),(0x98c3b97e4527b58,14,35),(0x5179e7fca23d0750,15,36),(0x2ace806827a7e9d8,15,44),(0x278dcabbb71c410,15,48),(0x160605e08868cb96,16,46),(0x417ab44fb555508,16,47),(0x2331fd1d8a45c302,16,48),(0x25e936118dadd124,16,57),(0x2e357961cdd5399e,16,62),(0x1f62d079df74300,17,51),(0x5b286a175d81be80,22,35),(0x37257655b091d790,24,36),(0x30536b26cd1c868e,24,51),(0x24232f7d4103a9dc,24,57),(0x3e29810afb86bc50,25,44),(0x1687d871a8ba83cc,25,48),(0x44d553956fab578a,25,52),(0x381f1d402d5f384,25,60),(0xcb94f21129c2e704,29,36),(0x1629f19ed390c178,31,35),(0x25a250661acde57c,32,35),(0x8ed3801ff1b45f0c,32,36),(0x531c43993973479c,33,35),(0x26f5a17d3940c3be0,34,36),(0x1429a1b6057197098,34,51),(0x810f47a7726215a0,35,46),(0xd445b6326fd1796,35,48),(0x5b7968301723bac,35,54),(0x2bf2ba6769b18b8c,35,55),(0x17a8d437eabb4fe12,35,59),(0x1938bc064207df36,35,62),(0x10d642137594dbb6e,36,44),(0x3b7000f63093ec0c,36,50),(0xdf4070fa1f3d4834,36,57),(0x7ae514dbf7bcf212,36,59),(0x15726956b088d9e1a,36,60),(0xf12539f5eacaf,39,39),(0xa1e314e9d45336,39,47),(0xcaee2c0579fc76,39,52),(0xbb9e9623bb8500,39,60),(0x17d6b669c0d4c23,39,62),(0x7619566f72246603,43,57),(0x7a26d9ce4c2e807a,44,46),(0x349f4f2db8689aa3,44,47),(0x36740a4d554170ba,44,50),(0x4240f4e9ec7ddadb,44,51),(0x526fa845b22e51,44,56),(0x4328bfa779f68749,44,59),(0xd6dd0ebfa45cb21,44,60),(0x495b2881c033db5,47,47),(0x6554d4e61c6091f4,47,48),(0x506373829f837dab,47,57),(0x47c08e59a8a0d055,48,48),(0x296aa58a77f250e5,48,51),(0x83cdad74dc278e5e,48,52),(0x37399e5cf7949b67,48,56),(0x3734133894e6f992,48,60),(0x659a826e15b64229,50,50),(0xcff2912b3e7f5f4,51,54),(0x4343f428f21f0667,51,57),(0x45817e77eb9a3d48,51,60),(0x5918a35724da00bc,52,57),(0x20c3d040be8c47aa,52,62),(0x5a2b8cf8babf976,53,62),(0x3b3f757f2e78576f,56,57),(0x7b774807cda21a92,56,62),(0xda2d21549ca51b7,57,60),(0x485ab720ca7ceb07,60,62)]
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
theorem conclusion : AffineWireTree.Solves t10117 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10117

namespace W113Vega13.C00.N10120
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10120
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10120.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x96054f11849c20c733d0c1,0x1012010001111,[.raw 2 0x1df7f55 10 0x12c020204013e020b04]⟩,⟨2,0x36d847776f7a3798c94dc2a,0x1001020111000,[.raw 2 0x1f7f57f 19 0x14002193b053a05301e2f012a0c1f0a1a3c0f]⟩,⟨2,0x1c7e00a55f52994a1c91b78,0x1001010121000,[.raw 2 0x1f7777f 38 0x1400201e13e01e13b05a33503c23001e12f0b2a042902de2403a42101a01d6e185a0f0cd919]⟩,⟨2,0x1a59830418b93ca1c82d11a,0x11012000011,[.raw 2 0x3d77ff5 10 0x132020139020c020b06]⟩,⟨2,0xa19e779b2bdb7cb2cbd1f8,0x111012000011,[.raw 2 0x3577ff5 10 0x132020b040139020c04]⟩,⟨2,0x448b3fe15c89d557bcc15a,0x11021000011,[.raw 2 0x3d7dff5 10 0x1320201380224020b06]⟩,⟨2,0xa74d443b924c5136c3790c,0x1201110000,[.raw 2 0x3f7d5ff 12 0x13e02012c0224020b020208]⟩,⟨2,0xc5f5da5c4e88f405d87a0e,0x1101210000,[.raw 2 0x3f5ddff 12 0x13e02012e0222020c020308]⟩,⟨2,0x19a1b5d4cbcfe4982c1980e,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13e02012e020c020306]⟩,⟨2,0x6b88accc2ee692fc411de4,0x1020110001,[.raw 2 0x3f7f5fd 14 0x140013b013006012f020c020306]⟩,⟨2,0x5ae10f03016531357ed55,0x1001010100112,[.raw 2 0x1f777d7 8 0x130020c04013702]⟩,⟨2,0x1609ead7bdf45e27c56d1,0x1001010101112,[.raw 2 0x1f77757 10 0x130020c020306013b02]⟩,⟨2,0x629066a35aaa1ddca8c07,0x1012010000111,[.raw 2 0x1df7fd5 10 0x13c02013e020b020306]⟩,⟨2,0x1fddf93eed92ce55623fd6,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13c020139020b04]⟩,⟨2,0x50a62cc6c945efb2a26c68,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020134020304]⟩,⟨2,0x136ccdc429075b333b6f8a,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013402]⟩,⟨2,0xd4afc0d9f8f57df58072cc,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13402012e020304]⟩,⟨2,0x1c572d1b54da6eeda11c1c,0x1100102111100,[.raw 2 0x17df55f 10 0x139020c020b06013202]⟩,⟨2,0x2709fd55e8724d266ffe95c,0x120101010001,[.raw 2 0x37dddfd 29 0x13b021940193d323c2339192c02271e2314220620061a02140a105019]⟩,⟨2,0x4abb14317d9f13db1cf3b2,0x1001010121010,[.raw 2 0x1f77777 10 0x140020104013b020204]⟩,⟨2,0x33474d3d276f9d6038aaf2,0x110010201111,[.raw 2 0x35f7f55 10 0x12e0222020306013402]⟩,⟨2,0x5233db852ddca0d42e2230,0x1010010201111,[.raw 2 0x1df7f55 14 0x13c02240223020308013e020b04]⟩,⟨2,0x44618613e67f3882baf21a,0x1110010201111,[.raw 2 0x15f7f55 12 0x12e0222020c020308013e02]⟩,⟨2,0x76882a82b05f3b493917a8,0x1110210001111,[.raw 2 0x15f7f55 12 0x12c0224020b020208013e02]⟩,⟨2,0x1eaf8c63a5c5c977c19730,0x110101011002,[.raw 2 0x35ddd7f 8 0x137020130020c04]⟩,⟨2,0x8065338171b3d882a0136c,0x1000110121100,[.raw 2 0x1fd775f 8 0x138022404013d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10120.length) := [(0xf03fd808606b4f1707e6f8,14,14),(0x5ef36e3b4fb12b6810b4a4,14,39),(0x8f505db75b93b6837a8d994,15,35),(0x3523be050117b7c2c2faf52,15,44),(0x97de95d5f8c9b16e939580,15,48),(0x15871b77b007f07e8b27490,16,16),(0xbe77e9e71ae2815688f7b0,16,22),(0x101134a1abcd54d64629988,16,33),(0x45adb4d26d2027d2957d6b2,16,49),(0x10ef9a7b07ac83be37274f0,16,60),(0x56e95410eb77e31403093fa,17,53),(0x224caa811a2816837407ff4,17,62),(0xc1c29f7cec344530e40d4a,18,47),(0x69be63fc85c8dcbb0cb9de,18,53),(0x2d8f807cfc8110c4afb955c,18,64),(0x4141aa5be2b7bc37097aac,19,19),(0x285439eaa31f4467f92d3f8,19,34),(0x404c6cb1ed1e59ad446c82a,19,51),(0x418f54e97bd884a2f6dd6ea,19,53),(0x53272e99be0c9c8ceda41ea,19,62),(0x434bdada6fbf51ad37a1000,20,36),(0x1257d9ffab158c88cb21a7c,22,35),(0x1240ee3c5d0e6ce67ccc066,23,64),(0x5412080ada10673b293fa14,24,35),(0x5b9c9bd79bcaff92e8a15a2,24,64),(0x7346cfe71af92ee1b6eacc6,25,44),(0x68553bb42d74f84884ea82,25,49),(0x26f8188f10703aaf544392e,25,60),(0x5902097c5ba4213a1f2994,25,63),(0x399d06f22961768737bba0,26,35),(0x1c616b46ce700c1863debf2,26,53),(0xfda9ea4230ec4ba1510c0,26,64),(0x41ba2e0b2efadab25e1df98,28,35),(0x943ff197eed034678e6c344,29,35),(0x1ead408707b6d536cf8a188,29,51),(0x28f1f443c4cc675e276eb2e,29,58),(0x1f070d1d08b4d41f24418c8,31,44),(0x13a7a22331302da7ee1dc40,31,46),(0x2f65a0ca74e1f40fb196468,33,35),(0xacfae0910706ee61d4bab98,33,36),(0x1f023101e6aa2deb24727fa,33,53),(0x2721b065c1af3859322fc9a,33,58),(0x1bf488da656d0f021a90d8,34,41),(0x645c62cbdaf77799e0887e,35,38),(0x1bb5c61a76db7209c9aebde,36,39),(0x1646aeeaba8236d16a21568,36,40),(0x1f51457f46d1683887dd6f,38,48),(0xcd5ded06beaaa9825040,39,39),(0x1e4effc2b04f977dba0895,39,47),(0x1e8f8b25802d30864565f5,39,48),(0x16601218b985c75bf248a6,39,54),(0x368ff05dcda4567e433eed,39,57),(0x19821dc711b709e56a67e5,39,62),(0x4745ab1e655da02bc801ce,40,44),(0x1fc087fb9f2d6624272e46,40,59),(0x617cc97db04f474bc42e0e,40,64),(0x83581ec3af93ed85623801,41,48),(0x5ccacd9101a252ca4ab20e,42,48),(0xf9b672628e2431e14532e,42,62),(0x9e29a7c233d3d5d65856,42,64),(0x14601d81ca14cbcbc693de88,44,46),(0x3fadccc694a5c3f0f9060d1,46,63),(0x45d9c23d58b5ee27e1ea031,48,48),(0x33b0e4af7b05cf14083f16c,48,51),(0xd237758176df621ec0f6dd6,49,53),(0xa72455eb7457a5538533926,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t10120 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10120

namespace W113Vega13.C00.N10121
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10121
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10121.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xe49e6288e220bfe830bbe,0x11012000011,[.raw 2 0x3d77ff5 10 0x132020139020c020b06]⟩,⟨2,0x2fe8771fa1aab110376ae,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02014002]⟩,⟨2,0x1b44abd43c68b8e54d6b2,0x11021000011,[.raw 2 0x3d7dff5 10 0x1320201380224020b06]⟩,⟨2,0xb403274d43a9611da3ca2,0x1001010111200,[.raw 2 0x1f7757f 6 0x13802014002]⟩,⟨2,0xbe24d960148f0717b09a,0x110101000211,[.raw 2 0x35ddff5 6 0x14002013802]⟩,⟨2,0xce93c3eacb098694ef64,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020134020304]⟩,⟨2,0x12e9f8644305048e0716,0x1001010121110,[.raw 2 0x1f77757 8 0x138020104013b02]⟩,⟨2,0x2379ea67510752dea947a,0x120101010001,[.raw 2 0x37dddfd 27 0x13b02053e143d193c19391438192c01271e230a2202140a103717]⟩,⟨2,0x31277fa86cf7652b5b884,0x110101020001,[.raw 2 0x35ddffd 8 0x13b020138020104]⟩,⟨2,0x2b01247f41c14fd41fbc2,0x110101010002,[.raw 2 0x35dddff 10 0x13b020130020c020306]⟩,⟨2,0x26c7062c32c82c27effd8,0x110101020011,[.raw 2 0x35ddff5 8 0x13d022404013802]⟩,⟨2,0x2ac6fffa1b2cd6f7b0724,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013402]⟩,⟨2,0x238fa31b7b1a65741e6ba,0x1100120111100,[.raw 2 0x17df55f 10 0x1380224020b06013202]⟩,⟨2,0x6c0579dd1d541f478180,0x1110010201111,[.raw 2 0x15f7f55 12 0x12e0222020c020308013e02]⟩,⟨2,0x27571f1bcce6d83642b9c,0x2101110000,[.raw 2 0x3fdd5ff 10 0x13e02012c020b020206]⟩,⟨2,0x4c85bf46dbf5229679824,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13e02012e020c020306]⟩,⟨2,0x340a38b33c59046e049d8,0x1110210001111,[.raw 2 0x15f7f55 12 0x12c0224020b020208013e02]⟩,⟨2,0x16bf033c5b700968384f8,0x102101111000,[.raw 2 0x37dd57f 10 0x13e020b020306013c02]⟩,⟨2,0xb32591946441aed2c59a,0x20110101110,[.raw 2 0x3fd7757 14 0x139012f012c022208013f020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10121.length) := [(0x1a44507e15c4a7b9d6e5bc,1,17),(0xbddade3b2ed3d8517c96e,1,49),(0x193937fbf5dd9e811142,14,39),(0xb3d5c3170d65e6f22bb0,14,48),(0x2361481a51c4958a0c23a4,15,35),(0x1d23086424ef6a65eeddc,15,36),(0x1b2a7650ecc21771e066ec,15,44),(0x43587132b2c3e992c4ee6,15,48),(0x5c13f73a8bc8eaabb1e7c,16,35),(0x27b72a055f52dd0e4260c0,16,36),(0x44d5f7ef1d41db8b590de,16,46),(0x9b9ce0196532aead88d8,16,57),(0x132706e2e21f03e87f5be6,17,51),(0xd902aa46ae60bf56bda46,17,53),(0x35981bee0c98bb7a5b696,17,57),(0x44db8f4b78ec0caab31f2,18,62),(0x18e1fc3782086d9ce6b71c,19,53),(0x6e92a82a51f13e0dd4b54,19,62),(0xeb1e4da03933e03acb71c,20,36),(0x1a55d6b69eef2bc43a98d4,22,36),(0x6e6d13e01bcbbc6bfad6e,22,51),(0x1ea645eb9375e0e64a6a2,24,48),(0x5fe10b42034a3ffd2a86e,24,51),(0xc039c0d8cd78bcb021628,25,34),(0x2dcce2089bd09919df58a0,25,44),(0xa99bd76dbb5fcbc6965cc,25,48),(0xa56c97bff21c81d25e5a2,25,60),(0x14d27d78e56a060a4fcf44,26,35),(0x17a8b23a40b326ddf47334,26,51),(0x138235e1575479eaec844,26,57),(0x21568804cd07e4c2f70898,28,35),(0x54eae2afba43e2c31ac72,28,51),(0x135f90e6b3467f8dcefea0,29,35),(0x4c122285adb03ea7156b30,29,36),(0x2f0215bcdad9b4286b1ae0,29,51),(0x12d9ad65d49d5c8cefb14a,31,44),(0x3dc79cf05741255907d8d0,32,36),(0x4494a63e5183b94c928e,32,51),(0x93d987bbb24ba652cd134,33,35),(0xe7290c231becce35eb798,33,36),(0xb04b860247e310436a2fe,33,53),(0x23da137625375e7a4a26a,33,57),(0x2d847ecca175e37ab3d4,35,41),(0x3e4783ed45c73f0e77b2c,36,40),(0x10b47be545522e11ef3ce,36,41),(0x3a86ad2a1eaa89474b3e,38,44),(0x1143560f172466165af0,38,48),(0x15fbdc48c86cf9b1c71,39,39),(0x16a07a738475b26f01593,39,46),(0x92ce38ec614377a3bb4e,39,52),(0xd9acae1fea3f4b2c8bd,39,62),(0x4b9a3e6ad1bfb07e9177,40,44),(0x80dd4487f2cd6db1d1bd,41,48),(0x5d395d66444c2a048c86,42,48),(0x48a77cccbed690541495,42,62),(0x1dd1626c1164a06d0e6f0,43,44),(0x496b218f9ccd19a546789e,44,46),(0x83d94261085f929420faa,44,47),(0x1eb4263b18d061bfd647d0,46,46),(0xd43a2e6ce9e6e039c1eb9,46,50),(0x14df066c023b42f0c69b08,46,59),(0x272d816371d4e9fab47d7d,47,48),(0x94dd14d355e3f6a942c87,47,54),(0x16faa508f065a9652f40a8,47,64),(0x1587ce84d6a9fbc11a35cd,48,48),(0x2f601377f06715af4865c,48,62),(0xc05208a172e701989ea9c,50,50),(0x13b1ae97111051bcf4ed6f,50,59),(0x10ab5279661b82769bc79,51,51),(0x2a0a10c5a396c62a7d7e6f,51,54),(0xeeb81d850d4233ec4af0b,53,57),(0x3808545e3a73ca1cacd69,59,59),(0x39d5d7ae1547506e5add3f,62,62)]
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
theorem conclusion : AffineWireTree.Solves t10121 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10121

namespace W113Vega13.C00.N10122
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10122
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10122.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x6e46afcc341ee21f9c,0x11021000011,[.raw 2 0x3d7dff5 12 0x13202013601350133022408]⟩,⟨2,0x16f55e96e42bdb65118,0x11012000011,[.raw 2 0x3d77ff5 10 0x132020139020c020b06]⟩,⟨2,0x5c3b7ccc243f2d9bde,0x1001010121100,[.raw 2 0x1f7775f 8 0x13802013d022404]⟩,⟨2,0x44f41f66e536e5cbc6,0x1001010100112,[.raw 2 0x1f777d7 8 0x130020c04013702]⟩,⟨2,0xbbe142c21b70f86ca,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020139020b04]⟩,⟨2,0x2c76101e8d437d1e52,0x110021000111,[.raw 2 0x35fdfd5 21 0x12e02193f1e3e19371e331e2c01290a2416185511]⟩,⟨2,0xb959e92084c0a1ca7a,0x110101010002,[.raw 2 0x35dddff 10 0x13b020130020c020306]⟩,⟨2,0x62a644f5f18cdb92a2,0x110201010001,[.raw 2 0x35fddfd 31 0x13b0201aa3f233c50362d2c0527201d041b241a121804141213121102b119]⟩,⟨2,0x6815e41edcfe074640,0x1001010101112,[.raw 2 0x1f77757 10 0x130020c020306013b02]⟩,⟨2,0x33fe558c5cb2c032c0,0x1001010121110,[.raw 2 0x1f77757 10 0x13f013d013806013b02]⟩,⟨2,0xf9a804eebd2fa867b0,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1380224040132020b04]⟩,⟨2,0x31835a22b81a0dd508,0x1101010121000,[.raw 2 0x177777f 12 0x13302013d013c0139022408]⟩,⟨2,0xc92cb47c404bceaf2a,0x1110210001111,[.raw 2 0x15f7f55 12 0x13f013c0137020b08013e02]⟩,⟨2,0xbd958c624fdcc7439a,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13e02012e020c020306]⟩,⟨2,0x7b29e8e1d910ac5ae,0x100102111100,[.raw 2 0x37df55f 8 0x139020b04012b02]⟩,⟨2,0x3419f4edc5d2d92dbc,0x100101111200,[.raw 2 0x37dd57f 8 0x139020b04013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10122.length) := [(0xfe3b9191c571eeba30,11,17),(0x24ab37a113cc665980,11,29),(0x207b882583ab4af0a6,11,39),(0x161f23aed352fdd3f10,13,63),(0x15cec602fdb001698,14,14),(0x62792d726f1f9dfb48,14,46),(0x885a0278828803eedc,14,51),(0x1051bf129682c3a68,15,35),(0x78dc7d840934744efbc,15,36),(0x2aff973766149395c98,15,44),(0x17adb313d6dffcc57da,15,48),(0xe294e99f7ba5cea5d2,15,51),(0x13ca6a5698cee4c9726,15,57),(0xace13a0f04626c2b7a,15,59),(0x2aae76b82117d5d848,17,51),(0x52fe1846d44eaf9132,17,53),(0x3b619116733a8fb960,18,35),(0x189e149ab805d4c5f92,18,53),(0xb369a50b6e8c4dfe22,18,61),(0x13e705841adb51b36d4,19,53),(0xeedbc98ce68270b072,20,63),(0xb13017bf524e0d7c2c,21,57),(0x193221de7cd946432b4,22,35),(0x45d6eb98f866561486,22,46),(0x17009626cca5a55aa14,22,51),(0x46257750246fae2394a,22,63),(0x21531f79ad27a29cd4,23,44),(0x42d592480b20d9c234c,24,35),(0x72c32e1b5d4c00392,24,44),(0x17ecac28f4ed81b7a6,24,51),(0x4f3616f766643b42466,24,63),(0x21dc0f8f60da9e75726,25,44),(0xcad9db227716fe9234,25,48),(0x2b6f526a9ec4f8696a,25,57),(0x3b1a56fae6a672cd180,26,51),(0x4404128e7c8002fee6,26,53),(0xde24fa35ece920eefa,26,59),(0x465c99380f15e15a60c,29,36),(0x1d49ac6a28599ea6908,29,51),(0x16d8539111296866e7e,29,63),(0x6958efd67e1c8d2020,31,35),(0x41e897fa31d288fa64c,32,35),(0x137a109592afca496c,32,46),(0x34fbdeabe7b3f3c2c0,32,63),(0xa28868f4f6949c3484,33,53),(0x340aa88b488bbfcefd0,33,63),(0x951ae1774caa47d8dd2,34,59),(0x8a593fc6f10b15442,35,40),(0x7cdc96801fa37c6b20,35,42),(0x2ff2feeb813e402b338,35,54),(0x5f3dd54116ca48dd4,38,63),(0x1e42b6417001d966dc,39,46),(0x160552e3c17f637f35,40,44),(0xccc8e4c5addeec39d,40,57),(0x358a13a79ae2259e0d,41,48),(0x2fa6dd4fa020c7b163,41,59),(0x300e59424378f8c3b52,43,44),(0x52aa4fceb0b14aa9f48,44,45),(0xfe4c59cd5b76452f3da,44,46),(0x66547f1fb7664017ed2,44,58),(0x25cf4f9353963e8b1a,45,59),(0x44a90ae629ab8020e16,46,46),(0x127a2e365053527daf5,46,50),(0x3c8856ff0cf52b9b21f,46,60),(0x1b80357436946026e1f,48,48),(0x1596eea6d29161cd841,48,53),(0x15f398ff5fc1cce935b,48,60),(0xc1b9ec49fb55a93b5e,49,59),(0x1114cbcd6c737b71790,51,60),(0x45aa295c25c339d93c7,53,53),(0x50505c38025b2c0bb67,53,63),(0x41e5ad79f42e919a3b4,55,59),(0xb4ac23bbc3560f2c38,57,57),(0x38308119622bed3592a,57,58),(0x254c9df4393f0538a1e,60,63),(0x367653dcd18b1a77c41,62,62)]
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
theorem conclusion : AffineWireTree.Solves t10122 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10122

namespace W113Vega13.C00.N10123
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10123
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10123.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x1694b713e5d5b23b8fc27f02,0x1001010121100,[.raw 2 0x1f7775f 8 0x13802013b020104]⟩,⟨2,0x22345b90e37fe84b623aa136,0x1001010101112,[.raw 2 0x1f77757 29 0x2d3d233550302d2c01270a230c1a0e120411020e500314017819013b02]⟩,⟨2,0x14a6aafa8a2cae55979927b8,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1380224040132020b04]⟩,⟨2,0xaf18372205a95c3ed09264e,0x11012000011,[.raw 2 0x3d77ff5 10 0x132020139020c020b06]⟩,⟨2,0xb333e04303afbe9eeff48a,0x11021000011,[.raw 2 0x3d7dff5 25 0x132020f3d053b05350f330530052f042102180213020f1415]⟩,⟨2,0xe4d6d8724fbd8b18c2a28e6,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020139020b04]⟩,⟨2,0xac9b2e6f077cc8982d0998a,0x111021000011,[.raw 2 0x357dff5 10 0x132020b040138022404]⟩,⟨2,0xfe7927d50c659c72b0cbe02,0x1001010100112,[.raw 2 0x1f777d7 8 0x130020c04013702]⟩,⟨2,0xd01a292b5c7eeacd2528e44,0x110101011002,[.raw 2 0x35ddd7f 8 0x137020130020c04]⟩,⟨2,0x2038c63f733194e8f16d297c,0x1000210101100,[.raw 2 0x1ff775f 22 0x13d02012a01290128012701261421461d141a01af11]⟩,⟨2,0x4f2eb167240024a0079a766,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020134020304]⟩,⟨2,0x13bde9752a06e90f5401d644,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13d0205303c230620021e0e1d021c021a04160413060d2d15]⟩,⟨2,0x4b95fe586a0ecde0c0e3ccc,0x1111010020011,[.raw 2 0x1577ff5 12 0x13c013b0133020108013902]⟩,⟨2,0x6d5d13e95b3f72c8bce1fd6,0x1021010001011,[.raw 2 0x1f77f75 27 0x12c02053c0f3b0a35143405330f300f2f14221020020f020e2d17]⟩,⟨2,0x83347b54521bf7888f79236,0x1011010002011,[.raw 2 0x1d77ff5 8 0x12c020139020b04]⟩,⟨2,0xb0f3e8eddd892fdd57a86b6,0x1101010121010,[.raw 2 0x1777777 12 0x133020104013c013b013906]⟩,⟨2,0x14bf1c5fcecd4c8b4f9f5d6,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b0222040139020b04]⟩,⟨2,0x23c30cacf948a97e2c1d628,0x1001102111000,[.raw 2 0x1f5f57f 8 0x134020304012e02]⟩,⟨2,0x9973074c61ce24c2c97f950,0x110201010011,[.raw 2 0x35fddf5 30 0x13b020104463d3c3c413605340533052c0227021d12181412041101b417]⟩,⟨2,0x53b89a0d12d82a0988b855e,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13402012e020304]⟩,⟨2,0x98bde5b9e9250a160a014c,0x110010201111,[.raw 2 0x35f7f55 29 0x53d0a3705330f300a2e0a2c14230a220421022004100a0b1919013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10123.length) := [(0x96fbc49edd0b96c3a81b44,1,17),(0xcf01e9291eadda3c28ed64,1,26),(0x114b49e91403dd67ac944920,1,38),(0x23e4c41478f4d2f053dac68,13,35),(0x4e2f806e311457aa12e7438c,13,44),(0x26f7a0ce512951b194503cec,13,48),(0x28011a8e105d4310d6b8bf3c,13,51),(0x9136b042cbf0b1decdef7cc,14,25),(0x21f7d0f2e46d5d31aaff456,14,39),(0x372d769b4e4356981182021e,14,46),(0x109ed7ad07be41a0a8a5e36a,15,44),(0x3705e79805edf6008a9473c,16,17),(0x205c3c94b982f831e83d54b0,16,33),(0xb916215a5e1a0dea60a4b3e,16,44),(0xc914df76bc2d07a606e57fa,16,60),(0x1b318baa6e0a1a4deeae4cc4,17,25),(0x418f94771ea63e7d10287f4,18,52),(0x759bfc4e53b7629e15a8782,18,53),(0x237dc1e3637f9e9d12f405fc,19,52),(0x24dd091f969b8692a13b611a,20,48),(0x268c1394f1a4dcab48ca6cf2,20,61),(0x16b24814bac869c2544e8d8c,21,35),(0x93276917b1abf54f530e732,22,46),(0x52bc875408f216d867241b7a,22,61),(0x9eb8d75a4145650e0db3bd8,24,61),(0x191efd545f519ebf394b8328,25,44),(0x1cf3508296718716575be106,25,56),(0x5185e8b4ae54a89de57b1b98,25,60),(0x1339830646a13168c1170160,26,26),(0xadc1b68a398a8630fc48f198,26,35),(0x19f28cb7264e96cdcd82b12,26,48),(0x1948486d50541e9b4bfa1818,26,51),(0x3a70ac7b347eda4c8e3ec93a,26,53),(0x99cbb2d7647961cb83884f2c,26,61),(0x3f51b892c92014c5731b22,27,51),(0x1997e7a87da28896ac875fac,29,29),(0x1214a57045793410ae7995c8,29,32),(0x2e2882ac79b28ccadf6e0238,29,51),(0x5ae0e48d2ca4ca713be04962,29,52),(0x24a7aea20130d31905baa56e,29,54),(0x109ad0dec2d8eb4cbe622c16,29,59),(0x75673dbe2bf66c9ef06cb00,30,57),(0x4962f46ed828e48f147d678c,31,35),(0x400bad40b2dda53e6d1f3130,31,44),(0x64457e9727bb11c13a7829e,32,57),(0xd80d27d45227775b7cb1512,33,53),(0x77e9eab5b49423361e5dc9c,33,57),(0x62df7172ad8f66950306f42,33,61),(0x1fa237d0242978b59f09f372,35,38),(0xa841797fadf4a98c9c8547c,35,40),(0x2d24e75d68337dc4f949dca,35,41),(0xfe21d342d8c29f5d96f29f2,35,42),(0x3ce89f0cca2d23e4c3e651b,38,50),(0x2e40def5eaecfd59576f5f1,38,51),(0x228c68becafa98ee7880470b,38,61),(0x4639ef0707a845b80cdd8d,39,46),(0x38402de5b02edbf5d19c14,39,47),(0x55c17818444697895322d8a,39,48),(0x33534db5fae97a42de05657,39,51),(0x53478631ebfd551a867687c,39,53),(0x5de5875ce10d34bdf23107c,40,44),(0x205b3d70b7f0e87c72cccb8,40,51),(0x707c0de4fbc1d81c0447870,40,57),(0x3ba127fc095ead4857259f8,40,59),(0x734bdeae4b22d5dd71a15cc,41,44),(0x6290add2d277340408a7054,41,48),(0x1779baee23ae8447abab7ab0,47,54),(0x607345159d92cd5b44967302,48,48),(0x10354e2ad99063ccd63480f3,50,50),(0x26847e669496aecb6a68df13,53,53),(0x27947b04983aab28e2d88cb7,59,59)]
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
theorem conclusion : AffineWireTree.Solves t10123 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10123

namespace W113Vega13.C00.N10124
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10124
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10124.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x17d73893faf481701bba,0x110101010002,[.raw 2 0x35dddff 10 0x13b020130020c020306]⟩,⟨2,0x9ef0170a63594e9d2de,0x11012000011,[.raw 2 0x3d77ff5 10 0x13202013c020c020206]⟩,⟨2,0x8410f1dce01684a1c3e,0x11021000011,[.raw 2 0x3d7dff5 10 0x1320201330224020206]⟩,⟨2,0xd5abbed07df961424e8,0x1001010121100,[.raw 2 0x1f7775f 8 0x13802013b020104]⟩,⟨2,0x1d69279d9fe947c3b86,0x1001020111100,[.raw 2 0x1f7f55f 27 0x13802143c143b05330a320f300f2f142c282402130210060e2317]⟩,⟨2,0x133fbcea61d61f8dbcf0,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02013c020204]⟩,⟨2,0x749aa6a48dc90ccca18,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1380224040132020b04]⟩,⟨2,0x123494862a1ac2f5480,0x1011010002111,[.raw 2 0x1d77fd5 8 0x12c020204013c02]⟩,⟨2,0x250d49c9e6049b0d336,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013402]⟩,⟨2,0x2341fd7007a0ef58e0e,0x110121000011,[.raw 2 0x35ddff5 27 0x143c143b05330a320f300f2f142c282402130210060e2317013802]⟩,⟨2,0x4fdf1eb0ffdf0938788,0x100101211000,[.raw 2 0x37ddd7f 25 0x13c02053b05350530052b14220218021602150214020e1415]⟩,⟨2,0x5d41a99f278a1a68b58,0x1001102111000,[.raw 2 0x1f5f57f 25 0x143c0f392834282c022102200219021702140a114115012e02]⟩,⟨2,0x3ee9a6a8565d93ee036,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13402012e020304]⟩,⟨2,0x54d6ae84b3fcd8985e,0x110010201111,[.raw 2 0x35f7f55 10 0x12e0222020306013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10124.length) := [(0x1209ec1c3c399667511c,1,19),(0x3a077447554c8e326b8,13,44),(0x91e262d0035b582218,14,14),(0xcf6f7d6ba5fcf86f70c,14,29),(0x5012a0ed9fa5ca2e78,14,39),(0xf9a2f50c75e488dbcf0,14,47),(0x14d9d09070cd85e0ca96,14,50),(0x10e3c39c71ddd9e2971c,14,51),(0x4c1d886e0bd8b2437500,15,36),(0x3a17a9e404bc3c968552,15,44),(0x5a77d28ed652a25b5be,15,48),(0x62c05b42959204afa38,16,32),(0x3105fb6c8d39a4dd900,16,35),(0xb04961fb91373054722,16,44),(0xa2435aa415498c9b44,16,48),(0xd1e9c6137a059c0bafc,16,53),(0x3329adbb044ce8a0b8c,16,56),(0x39e547fa60b35bd9744,16,57),(0x68c4fc92274e5ce99f6,17,51),(0x1a6ffc9bb75c491c5e6a,17,53),(0x1520e43fac154fe73bd6,17,60),(0x2d76e6a8a21a5ac5158,18,51),(0x10323681bd1c082c2b04,18,53),(0x6d233c597a3835dccd8,19,29),(0x15b93d401c492c08b35c,19,51),(0xb7add305d6dbca8edf8,19,52),(0x6ee1a793680b6353446,19,53),(0x12d99a6a565593e704c0,20,36),(0xbcc27abf3b23dbf818,20,48),(0x3349589bd76028fde500,22,35),(0xe7c0afa08e87441cb80,22,36),(0x8c64b19e7bcd2319d04,22,53),(0x28a0e5546e7381887a50,22,60),(0x8a7dc59ac5a7f50bcc,24,24),(0x259aa2078f0666594678,24,36),(0x7fd88cad41235b97c64,24,48),(0x2526b8a227bdbf56f036,24,51),(0x45c6db9e62ec59f78ad0,25,44),(0x5b8ecb99d6ff5c26cc8,25,51),(0x12ec4bafa56c0e3505e2,25,52),(0xd132f9b72a9acbd24ce,26,44),(0x36919eca164f067daa40,26,48),(0x279fb508b1215932f3b0,26,53),(0x20f3b2c701769134e27e,26,60),(0xd1597097db2eb39b00a,27,48),(0xc481e1c9e04d813859e,28,60),(0x82d5508de7986e095fb8,29,36),(0x67d7270d0dfebfd9d2,29,47),(0x7717128ca070c9adb58,29,48),(0x6ae2fbad5640a7c4fba0,29,60),(0x50a125ee5f1981f35a2,30,48),(0x16d1c197c6dad5aeee54,31,35),(0x2e884feb4e4bf973593a,31,44),(0x7258334fdd3d1ebeee8,32,35),(0x7299d68f782628b9bb24,32,36),(0xcf69742f4410740dbb0,32,46),(0x3c16b59f4a5065562adc,32,60),(0x3c4a6ee8f84eda84f80,33,44),(0x9ef9967d93bae611ad0,33,48),(0x3a4a4a37fd0c05f3bc8,33,53),(0x3bae224a96b57479c72,35,42),(0x34e5f9fe96cdb30ef3e,36,38),(0x64a42a0fe130ab90c96,36,41),(0x5cb1bf7ed80aa5ac2e8,38,48),(0xf6c62b779e129be53c,40,44),(0x17c1ce819959e4400c2,41,44),(0x2b45b97ca6cd036bf5a,41,48),(0x516e0385862bf2498d,42,50),(0x1a91b5e10908bb3a9fc,42,59),(0x28e2df5c0e8e8297d77,44,58),(0x151a05d7bfe1ee9234b5,46,50),(0xe18d853551c6abd1d1a,47,50),(0xefb1098bedddea9dc5a,49,53),(0x1e3f3f9ccd8c8f45e2a0,50,59),(0x215dde0cb7a2707e2dac,51,51),(0x1b06c92351b5f408c2e4,52,52),(0x16f877220ba8d4e65c77,57,57)]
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
theorem conclusion : AffineWireTree.Solves t10124 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10124

namespace W113Vega13.C00.N10125
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10125
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10125.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x509d65b725c8852,0x11021000011,[.raw 2 0x3d7dff5 12 0x13202013601350133022408]⟩,⟨2,0x2b66bd5ae5a9e24,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0xf542699922091c,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d0201380136013506]⟩,⟨2,0x2539e29046c5dae,0x1001010111102,[.raw 2 0x1f7755f 10 0x1360135012d06013802]⟩,⟨2,0x1b0dfe76ba67752,0x110101000012,[.raw 2 0x35ddff7 10 0x1380201360135012d06]⟩,⟨2,0x41580fd24f9f26e,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0x3c3d5dad1793d14,0x110021000111,[.raw 2 0x35fdfd5 23 0x12e02053605340a330a2c14240220021d021904181413]⟩,⟨2,0x8167c1ffa100a2,0x110101011002,[.raw 2 0x35ddd7f 8 0x137020130020c04]⟩,⟨2,0xfa3bf77ce6a3b2,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020134020304]⟩,⟨2,0x582d637eccf0e0,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013402]⟩,⟨2,0xd21c1fd2bdeb3e,0x1100120111100,[.raw 2 0x17df55f 12 0x13601350133022408013202]⟩,⟨2,0x2fbb0400c70814,0x110201010011,[.raw 2 0x35fddf5 10 0x1380204040136020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10125.length) := [(0x13804d6818a00f8,1,17),(0x2dadce41c96b3ae6,1,53),(0xbee7d08ff3e6b90,3,32),(0x65e83965d7159ae,6,50),(0x1e326a8a60255828,12,15),(0x42c0e89b6d4afc,12,29),(0x67c7f51a29856ac,14,36),(0x96faa8e94dcfdde,14,46),(0x1dd4e2807c650c8,14,47),(0x61d284d4e79f5e,14,48),(0x4c3a93b8b8d2a0,15,15),(0x8759f88e19e58b8,15,34),(0x3156c59abb81792,15,44),(0x5f7608018e1028,16,24),(0x1dd4e2807c650c8,16,34),(0x16bababfc35521c,16,53),(0x69ff7340e702904,16,54),(0x1414bbcc701504c,17,47),(0x8bbcb72531a4b86,17,50),(0xbefcd269205c46e,17,51),(0x66e0559b17753b0,17,52),(0x40968796912f66c,17,53),(0x1d2f1f51782b5fe,19,53),(0x7ef722263c81bdc,21,35),(0x4fe18f2c3ce76de,22,51),(0x17322c85d501790,23,44),(0xc9537466a3f08c,23,56),(0x39c8806f2f311e4,24,24),(0x1b3dbd77223f3c2,24,44),(0x2f1c5954c1a26a6,24,51),(0x2f13ebb80eb6170,25,32),(0x19cfe79008a31fc4,25,35),(0x18fa0b0d6387d33e,25,44),(0x11a66c346c39ba92,25,56),(0xa5d2abfac7164a4,26,35),(0x13f5633d54bdf8,26,51),(0xbed0a5ee6ef9848,27,35),(0xa1f2f1ef1ee2b32,27,56),(0x3901d53feebdf7c,28,35),(0x11ac478159c101f8,29,36),(0xa4f011d84047a1c,29,51),(0x20cb6d67362c2d0,29,52),(0x243ff91fcffb3f0,29,53),(0x5cde2fb23cf254a,29,56),(0x3901d53feebdf7c,30,35),(0x847bb4596cef2c,30,44),(0xc9ed1d671fb80dc,31,35),(0xc6b037edcefbbec,31,44),(0x2a50427c8328ed0,32,32),(0x215a4b916fbdaf5c,32,36),(0xbdffb4ce3fa997c,32,44),(0x2226b7ca513fb80,32,51),(0x2e364a7c4d930e4,32,53),(0x1173a09060320b20,33,35),(0x54dcc0641be42d4,33,51),(0x27417e71717d982,33,52),(0x3c3c4553e587bd0,33,53),(0x11d17cd7a9712c18,33,56),(0x1525c09044df2d14,34,36),(0x18309e5ead810482,34,51),(0x17e34e33a82dee0,35,38),(0x1b530078b137d8ca,36,44),(0x767d724356a8c0,38,44),(0xedb04e4c203cf6,39,53),(0xd7c0b6a58ff20dd,44,44),(0x210a61f226487835,47,54),(0x1117798bdf8ff356,48,51),(0x100b36bea2e4c2c8,48,52),(0x6fde5161d27aeee,49,51),(0x4a94364136fc9f4,49,52),(0x13f8e3fbd7e5691,50,50),(0x1be9ecdefcad00de,50,52),(0x5f092052d4d8491,51,53),(0xe0833b339e525b9,52,52),(0x18227095c83397e,52,53),(0x3c84bda05c1222,53,53),(0x2b1f2c112d5f096,55,56),(0xa9c52eb31dbc25,56,56)]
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
theorem conclusion : AffineWireTree.Solves t10125 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10125

namespace W113Vega13.C00.N10132
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10132
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10132.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x25c0a7b81d65f02c836,0x11021000011,[.raw 2 0x3d7dff5 10 0x1320201330224020206]⟩,⟨2,0x5f834418dd392a947ba,0x1001020111000,[.raw 2 0x1f7f57f 21 0x139023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x3c60643bb8f24672010,0x1001010200110,[.raw 2 0x1f77fd7 29 0x13b0205350a310a2e052c01282824322308210620041d021c02122d19]⟩,⟨2,0x280b87f9703dc6e602a,0x12010000111,[.raw 2 0x3df7fd5 10 0x13a020134020b020306]⟩,⟨2,0x6e04abc0465da369d4,0x112010001111,[.raw 2 0x35f7f55 10 0x13a020b020306013402]⟩,⟨2,0x6c44ea36347bca6cc,0x1100120111100,[.raw 2 0x17df55f 10 0x1330224020206013202]⟩,⟨2,0x18f9ea23830dfa23840,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013402]⟩,⟨2,0x16751c8c54c3de41f02,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13902240202060132020b04]⟩,⟨2,0x3d846b8a5e55d92c8a,0x1001102111000,[.raw 2 0x1f5f57f 8 0x134020304012e02]⟩,⟨2,0x1182ee4860544164088,0x1002101110000,[.raw 2 0x1fdd5ff 10 0x13402013a020b020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10132.length) := [(0x352d8b924a6382ed458,11,18),(0x3087f5967f4d1c3f818,12,26),(0x3bfb5843f1951e97bc,12,39),(0x3f316d06c4c952d534,12,41),(0xde4ad3318d6544a874,13,44),(0x7ac6620da1217c4f340,13,59),(0x281327de07d391ae150,14,29),(0x348aa5c826f7188ebf8,14,35),(0x71e6e896e5ca1160a,14,39),(0x8ae5da288c7f4982726,14,44),(0x3f559b1116ebd345e2c,14,46),(0x1f4d7362b0ce24ee9fe,14,53),(0x297467eeb1c2f7ce3e4,15,33),(0xd6f161b5151807ee6b0,15,34),(0x312221c9a86f05b238a,15,44),(0x40bab72c1f83d8da552,15,54),(0x3bc35902489bcf7f9f0,15,57),(0xc4bdcafa7642f99b4c,16,17),(0x1610624303ff45b9514,16,33),(0x163feb47e48cc5b8ee2,16,54),(0x170d4cdba44ac487794,16,59),(0xd6421482cbdbf62edd0,17,36),(0x3e021c204f17582d77c,17,51),(0x51cf8679d0381412488,17,59),(0xd733135e1f899c3a10,18,18),(0x14c0e1761b074d4b1e4,18,29),(0x371b4eea1eaa76f1d7c,18,46),(0xf574b1367b4475546,18,53),(0x51779659f42f661ecc,19,29),(0x1a97e1b223da8349544,19,51),(0x1235698d635ac03520c,21,35),(0x16141d78389b5beb5a70,22,36),(0x64c273ba4d9baf3d106,22,46),(0x4508ea6933953e8bcd8,24,35),(0xd885ca697177536916c,24,36),(0x458ca0c4d164a679e64,24,44),(0x4e8b0793664359eb150,24,57),(0xe0035bcacc886e4b98,25,29),(0x4cb48cde58de7fb6990,25,44),(0x1278712cbd743a583f6,25,52),(0x3b43c4432a8ca21bb0,26,33),(0x8f3e755851bb54e8b28,26,35),(0x53e3864d2be8113a72a,26,44),(0x48974c33365b27086ca,26,59),(0x7eb18195d68b40a5cf0,27,36),(0x522aa78b5bf8544fba2,29,52),(0xa320abab33931dd326c,29,59),(0x4482238ca40bf92e098,31,36),(0x123189b84666c847a18,31,44),(0x39684b1604dc60c20ee,31,46),(0x8fc669f9e54bb5c378,32,32),(0x11b5f6b5d7ca9e5131a,32,45),(0x523959bfcfd5ca871bc,32,46),(0x4d9b7ef78715dc044ba,32,54),(0x266104dfe8f6b67e6ba,32,56),(0x1bd5d159aa097e7dbb0,32,58),(0x14f5e2e6f6b46a2dc58,33,33),(0x759f7cc6d60ed38744,33,46),(0xc9358e640a546bcc040,33,57),(0x8a0e8bbb6d280dcd33e,33,59),(0x2e7bf270d61ec0cb12,34,54),(0x1659c63a826ae678508,35,38),(0x13e74035b8879cc3fca,35,40),(0x2c056f6b4ef92fabe0e,35,49),(0xc11c13a1cfb2da2fe1e,35,54),(0xa9c7f9e6fdb5566598,36,38),(0xdb2a22d2b8c0b9bd3c,36,39),(0x2f511aaa0cb2a355fd,38,44),(0xc02da5535bf96524ca,39,46),(0x13ada2f744cbe86ac9e,41,49),(0xb941144715799b2a5,41,54),(0x10a9f2c52c1d4964579,42,46),(0xb2f57fa548ac1f8999,42,53),(0x9c32b1ab4aa070310ab,44,46),(0x4099931615b3a1e3fb0,50,50),(0x45361171ca35d661321,51,51),(0x8d7ae51c2417855e7c,51,59),(0x727aba813819592d95f,52,52),(0x5dc44ee5367a6eeb47c,53,53),(0x25db9a9c20656ba552c,55,59),(0x9d074f1f6b4f9a250bd,57,57),(0x23f281698886258925c6,59,59)]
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
theorem conclusion : AffineWireTree.Solves t10132 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10132

namespace W113Vega13.C00.N10133
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10133
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10133.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3ba9e,0x1001020111000,[.raw 2 0x1f7f57f 21 0x139023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x273fb,0x1001010102110,[.raw 2 0x1f777d7 6 0x13702013b02]⟩,⟨2,0x2e046,0x11021000011,[.raw 2 0x3d7dff5 10 0x1320201330224020206]⟩,⟨2,32021,0x12010000111,[.raw 2 0x3df7fd5 10 0x13a020134020b020306]⟩,⟨2,12351,0x12010001111,[.raw 2 0x3df7f55 10 0x13a0203040134020b04]⟩,⟨2,66266,0x110010201111,[.raw 2 0x35f7f55 10 0x12e0222020306013402]⟩,⟨2,12892,0x110210001111,[.raw 2 0x35f7f55 12 0x13a0224020b020308013402]⟩,⟨2,54530,0x110101011002,[.raw 2 0x35ddd7f 8 0x13b020130020c04]⟩,⟨2,85082,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13902240202060132020b04]⟩,⟨2,0x20727,0x1002101110000,[.raw 2 0x1fdd5ff 10 0x13402013a020b020306]⟩,⟨2,876,0x1102101111000,[.raw 2 0x17dd57f 10 0x134020b020306013a02]⟩,⟨2,9447,0x1002010101110,[.raw 2 0x1ff7757 12 0x13702013b013a0134020b08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10133.length) := [(19247,0,0),(38736,0,1),(38848,0,2),(38647,0,3),(38671,0,4),(38523,0,5),(38531,0,6),(38574,0,7),(38540,0,8),(38511,0,9),(38659,0,10),(38662,0,11),(38608,0,12),(0x25df47,0,35),(19301,1,1),(38674,1,2),(38517,1,3),(38237,1,4),(38702,1,5),(38877,1,6),(38566,1,7),(38535,1,8),(38485,1,9),(38627,1,10),(38694,1,11),(0x52e8cc,1,12),(19400,2,2),(38567,2,3),(38189,2,4),(38571,2,5),(38587,2,6),(38658,2,7),(38452,2,8),(38455,2,9),(38805,2,10),(38857,2,11),(38589,2,12),(0x33e726,2,35),(0x4cd336,2,36),(25209,2,44),(19319,3,3),(38610,3,4),(38504,3,5),(38432,3,6),(38651,3,7),(38535,3,8),(38608,3,9),(38708,3,10),(38552,3,11),(38572,3,12),(19281,4,4),(38628,4,5),(38622,4,6),(38617,4,7),(38645,4,8),(38750,4,9),(38618,4,10),(38370,4,11),(0xdd1bd,4,12),(0x18017a,4,35),(19341,5,5),(38733,5,6),(38545,5,7),(38618,5,8),(38616,5,9),(38382,5,10),(38558,5,11),(38591,5,12),(19395,6,6),(38493,6,7),(38653,6,8),(38665,6,9),(38222,6,10),(38628,6,11),(38607,6,12),(19296,7,7),(38598,7,8),(38557,7,9),(38655,7,10),(38680,7,11),(38592,7,12),(19302,8,8),(38672,8,9),(38525,8,10),(38399,8,11),(38626,8,12),(19310,9,9),(38502,9,10),(38428,9,11),(38584,9,12),(19458,10,10),(38815,10,11),(38597,10,12),(19336,11,11),(38613,11,12),(0x566e7,11,17),(0x2b13ee,11,35),(0x1b87ff,12,12),(0xe3fbd,12,29),(0x1d701,12,33),(0x4aedac,12,34),(0x8b488,12,54),(0xc1c4f,12,56),(0x1e04a5,12,57),(51465,14,14),(0x1fd26,14,35),(0x2124d,14,48),(0x520f1,15,35),(72940,15,36),(0xd131e,16,36),(0x3d374,16,48),(0x2bcfd,16,55),(0x27de0,17,34),(0x6ba0c,17,36),(20348,18,46),(0x3d158,18,58),(78508,19,58),(0x19876,22,36),(43152,28,35),(0x6580c,29,48),(0x25a5b,29,53),(0x306ea,32,35),(0xdaf22,32,36),(0x1f9ac,32,44),(78960,32,46),(0x284a0,33,54),(0x54cd2,33,57),(0x281ce9,34,36),(0xc3368,34,48),(0x1bcb94,34,51),(0xd9cda,34,55),(0xec6ff,34,57),(57715,35,49),(0x94a58,35,54),(0x23a82d,35,58),(0x2a1a03,35,59),(6187,36,42),(0x2726d4,36,49),(0x11072b,36,53),(0x1262e6,36,54),(0x3293cc,36,58),(0x471bb8,36,59),(17507,42,46),(0x215c0c,44,46),(82795,44,57),(0x18bea,44,59),(224,46,49),(0x137023,46,53),(0x76b55,47,55),(0x7c197,48,52),(0xb94e3,48,58),(0x950f5,49,51),(0xfd3cf,49,57),(0x6c338,52,52),(0xb03f5,52,53),(47463,52,54),(0x37c4b,52,55),(0xb0fa5,52,58),(15917,53,56),(0x14ea6a,55,57),(0x154a06,55,58),(0x5fb7e,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(17378,![2,-3,-3,0,-4,1,2,0,0,0,2,-1,0]),(765,![25,-33,-25,-1,-40,10,20,5,-1,-1,16,-7,0]),(308,![24,8,-22,-9,-9,1,-30,-3,24,24,-21,40,0]),(1434,![0,29,11,-23,-20,20,40,-8,-3,-3,-31,7,0]),(1535,![19,21,40,1,-30,-12,-13,10,-21,-21,36,35,0])]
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
theorem conclusion : AffineWireTree.Solves t10133 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10133

namespace W113Vega13.C00.N10134
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10134
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10134.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x27803de99038e39c,0x1001020111000,[.raw 2 0x1f7f57f 21 0x139023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x24b099767bb17ef0,0x11012000011,[.raw 2 0x3d77ff5 8 0x13202013a020204]⟩,⟨2,0xc90a73d39a7871c,0x1100120111100,[.raw 2 0x17df55f 10 0x1330224020206013202]⟩,⟨2,0x69ef43701311ed8,0x110010201111,[.raw 2 0x35f7f55 10 0x12e0222020306013402]⟩,⟨2,0x12f44756ff3790d8,0x1001010200111,[.raw 2 0x1f77fd5 23 0x130020c04053a0535052c0a240a230620021d020d0f11]⟩,⟨2,0x77ed0939434620,0x1010200111,[.raw 2 0x3f77fd5 21 0x130020f3a052c0a2b0a220620021d020f0a0c1411]⟩,⟨2,0x251c52c874bc00,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013402]⟩,⟨2,0x649a999b645f368,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13402012e020304]⟩,⟨2,0x13b746c3c495e98,0x110101211000,[.raw 2 0x35ddd7f 23 0x53a0535052c0a240a230620021d020d0f110130020c04]⟩,⟨2,0x6ef64bc463623e8,0x1100102111100,[.raw 2 0x17df55f 8 0x13a020204013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10134.length) := [(0x28ed72370921b290,1,24),(0x2c4fa5c66ec71a40,1,26),(0x124d13cb57c37cc0,1,33),(0xd28127ac0938ff0,1,49),(0x25f5fe5f8ea4daf0,11,11),(0x18ec7550802eea50,11,18),(0x1eea3e15313b190,11,19),(0x271ba178e2692ab4,11,29),(0x18f15d8b647d2d94,13,44),(0x4abc5c185c88810,14,14),(0x52bc42beebefa34,14,29),(0xb6c593773249714,14,44),(0x3d94c3cbc4656f50,14,48),(0x2c0c3fd30dc37b68,15,34),(0xd7b27a50469d918,15,35),(0x1f9c95257b8ac590,15,44),(0x117a3d368917bdc,15,55),(0x1ab094ddff1ac024,15,58),(0x10d721e4cd89ae0,16,16),(0x8700a32095be420,16,58),(0x1f27bdd52c6014d0,17,34),(0x3343fa25a1d4d478,17,55),(0x46ba710ceda48b18,17,58),(0x3db1b946217dde0,18,29),(0x19f95a5bc039eae8,18,54),(0x42acab528d2d98ec,19,48),(0xc7818906de9ebbc,19,58),(0x1df1db6d53da5ec0,21,35),(0xcd1bf322f7dbb130,22,36),(0x1eb30a78ddce6f8,22,54),(0x51ea9fa07fda1e8,24,29),(0x62479af8e12fd590,24,34),(0x332d1efeafb0c6a6,25,44),(0x4a2329c2feb32e20,26,34),(0x8c62a8c63a2c39c,26,54),(0x4581ad3e6b0e1a50,28,36),(0x249a9f71359ebeac,29,36),(0x65b346a25bcb81a,29,46),(0xa56f7be1591d6f2,29,48),(0x34130e224f524970,29,51),(0x13020b8f59276c90,29,53),(0x65c841256a83f6e,29,56),(0x282a6726d53594f8,30,54),(0x5b85ae89d346d560,32,35),(0x5ea83d3cc8caba4,32,55),(0xe73a56dea278fd8,32,58),(0x27af328ec5a818,33,33),(0x300dcb78806495b8,33,34),(0x12b3349fb054bec0,33,51),(0x215d48a120746d2c,33,54),(0x124483950bbcd520,33,55),(0x6693bd106946fb14,33,58),(0x2e8ffe817bb1b2f0,34,51),(0x36bfab65dddcd4,35,38),(0x96107f322d5bd51c,35,43),(0x9322666da1eef5e0,35,57),(0x68b56418cbbc064,36,39),(0xae41ef73f5a717ac,36,50),(0x6016741e920669b8,36,53),(0x3fe4f8ab293d898,39,46),(0x577055cb6e98b0,39,54),(0xac054f0abf6320,42,46),(0x448ba1b2cb0c70c0,44,45),(0x72db7f950dc76643,44,46),(0x4334f9c79c4a57f1,44,48),(0x5ce602970b56157,44,51),(0x1af26729e36393c3,44,54),(0x10ec63ab73b3af86,44,56),(0xde03eb3c6c914e9a,46,53),(0xadfdac132852e2a,48,48),(0x23b31bba323333d8,48,53),(0x2ac20ad61a6ff300,48,56),(0x1005bc3f4b2856ca,49,51),(0x1f4a22d8a563b618,49,56),(0x38004f8d1bd36e9c,49,58),(0x19c06ffc210fd130,50,50),(0x77a9cf52eb8416cc,52,52),(0x5e5038603c7e3d66,52,57),(0x72687737aa49d228,53,53),(0x469b75c05d8dc19a,54,55),(0x50be9b5c55c8038c,54,58),(0xa95c61f9070dee50,57,57)]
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
theorem conclusion : AffineWireTree.Solves t10134 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10134

namespace W113Vega13.C00.N10136
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10136
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10136.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x5fe34,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013902]⟩,⟨2,21988,0x1001210111000,[.raw 2 0x1f7757f 31 0xa38193514340f3305310f2c0a240621021d041908180210080f3c1b013902]⟩,⟨2,0x67c81,0x11021000011,[.raw 2 0x3d7dff5 10 0x1320201330224020206]⟩,⟨2,38961,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013402]⟩,⟨2,62383,0x1100120111100,[.raw 2 0x17df55f 10 0x1330224020206013202]⟩,⟨2,58822,0x110010201111,[.raw 2 0x35f7f55 10 0x12e0222020306013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10136.length) := [(1823,0,0),(5609,0,1),(6015,0,2),(6293,0,3),(4264,0,4),(4755,0,5),(5694,0,6),(5708,0,7),(4644,0,8),(5657,0,9),(3872,0,10),(5405,0,11),(5035,0,12),(2122,1,1),(4108,1,2),(4498,1,3),(4619,1,4),(5122,1,5),(5355,1,6),(5225,1,7),(5141,1,8),(4662,1,9),(5869,1,10),(4402,1,11),(5054,1,12),(44331,1,45),(1940,2,2),(4448,2,3),(4987,2,4),(5142,2,5),(5074,2,6),(5059,2,7),(5178,2,8),(4470,2,9),(6197,2,10),(4312,2,11),(5111,2,12),(0x838e94,2,34),(1419,3,3),(5093,3,4),(5354,3,5),(3782,3,6),(5085,3,7),(5774,3,8),(4998,3,9),(5599,3,10),(6534,3,11),(4979,3,12),(1684,4,4),(4896,4,5),(5830,4,6),(6156,4,7),(4845,4,8),(5373,4,9),(4616,4,10),(5321,4,11),(0x875d82,4,12),(0x133875,4,34),(0x4939b,4,35),(2527,5,5),(5451,5,6),(5079,5,7),(4926,5,8),(5085,5,9),(4949,5,10),(4727,5,11),(5043,5,12),(2295,6,6),(4300,6,7),(5500,6,8),(4988,6,9),(5329,6,10),(5234,6,11),(4990,6,12),(2249,7,7),(5218,7,8),(4831,7,9),(5386,7,10),(5219,7,11),(5141,7,12),(2395,8,8),(5101,8,9),(4885,8,10),(4639,8,11),(5102,8,12),(2323,9,9),(5771,9,10),(4486,9,11),(5109,9,12),(1905,10,10),(5823,10,11),(4981,10,12),(1943,11,11),(5302,11,12),(2518,12,12),(0x1fb73,12,15),(0xab6a7,12,24),(0x4e0a1,12,32),(0x17108f,12,44),(0x451bc4,12,50),(0x13564f,12,51),(87734,12,53),(0x7c77e,12,54),(0xdea9d,12,55),(28484,16,54),(0x989e6,17,36),(0x3964b,22,35),(0x84fd8,24,44),(0x46ed0,24,55),(0x2aece,24,58),(0x43e76,25,35),(3382,26,35),(0x25a53,26,51),(30536,28,35),(12729,29,49),(0xce7b1,32,34),(0x1ebf11,32,35),(0x1e73aa,32,36),(0x192ab,32,56),(0x6ad36,32,58),(90756,33,34),(95049,33,51),(88103,33,52),(0xa1b23d,34,36),(0x1628ce,34,45),(0x15ca5b,34,46),(0xf9b68,34,48),(0x3f2433,34,51),(12828,35,38),(0x79abd2,35,44),(0x1adf37,35,50),(0xa931a,35,51),(0x161ac7,35,52),(0xbb877,35,55),(0x29d366,35,56),(0x943ed3,36,44),(0x42436,36,49),(18182,36,52),(0x171797,36,53),(0x98b69,36,55),(0x1a9bb0,36,57),(0x5e6e8,44,46),(0xbc2d2,44,51),(0x26ab7,44,54),(0xe08fc,44,56),(0x5baec,45,55),(0x51c14,46,54),(0x8b54a,46,55),(0x75e70,46,57),(93020,47,58),(0x11e18f,48,52),(0xaf86a,48,53),(0x31e58,48,57),(0x13df0e,49,51),(0x11adbf,49,56),(0x1f0dc8,50,58),(0x150b68,51,55),(0xa5a79,51,57),(0xdf8f3,51,58),(0xe970e,52,52),(0x4b3f4,52,56),(0x24a26,52,58),(0x851b9,53,54),(0x74967,53,56),(0x5ea5a,54,55),(0x274eec,54,57),(0x71afd,54,58),(0x32fb1,55,56),(0x4352b,55,58),(0x38056c,56,57),(0x279df,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1453,![4,20,14,22,40,0,-11,-24,-2,-3,-1,-10,3]),(1386,![1,-18,-20,35,-5,-7,19,6,-12,-14,18,-40,4]),(562,![12,-20,-8,38,4,-18,-40,27,-5,-3,2,38,9]),(43,![40,-18,-28,-35,19,7,-20,-14,12,-16,33,-5,1])]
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
theorem conclusion : AffineWireTree.Solves t10136 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10136

namespace W113Vega13.C00.N10137
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10137
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10137.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x6c22b,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013902]⟩,⟨2,29383,0x21011000011,[.raw 2 0x3f75ff5 8 0x13202013a020304]⟩,⟨2,0x4875a,0x11021000011,[.raw 2 0x3d7dff5 10 0x1320201330224020206]⟩,⟨2,5850,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020134020304]⟩,⟨2,91198,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013402]⟩,⟨2,33533,0x110010201111,[.raw 2 0x35f7f55 10 0x12e0222020306013402]⟩,⟨2,29051,0x110101000112,[.raw 2 0x35ddfd7 6 0x13902012d02]⟩,⟨2,71267,0x110120101100,[.raw 2 0x35df75f 12 0x13a0135012e020308013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10137.length) := [(1353,0,0),(2603,0,1),(2718,0,2),(2655,0,3),(2713,0,4),(2745,0,5),(2513,0,6),(2710,0,7),(2786,0,8),(2601,0,9),(2563,0,10),(2650,0,11),(2542,0,12),(1247,1,1),(2175,1,2),(2960,1,3),(2188,1,4),(2612,1,5),(3036,1,6),(2807,1,7),(2445,1,8),(2746,1,9),(3012,1,10),(2425,1,11),(0xf3d4d,1,12),(83266,1,49),(0x50448,1,54),(1019,2,2),(3185,2,3),(1867,2,4),(2633,2,5),(2807,2,6),(3214,2,7),(2348,2,8),(2365,2,9),(3409,2,10),(2362,2,11),(2719,2,12),(1329,3,3),(3422,3,4),(2602,3,5),(2530,3,6),(2243,3,7),(2721,3,8),(2666,3,9),(2400,3,10),(2693,3,11),(2794,3,12),(0x23b8c,3,36),(0x235109,3,51),(968,4,4),(2626,4,5),(3048,4,6),(3079,4,7),(2367,4,8),(2484,4,9),(3358,4,10),(2017,4,11),(0x19abeb,4,12),(1370,5,5),(2574,5,6),(2732,5,7),(2806,5,8),(2626,5,9),(2559,5,10),(2627,5,11),(2452,5,12),(1528,6,6),(2163,6,7),(2625,6,8),(3079,6,9),(2359,6,10),(2679,6,11),(2788,6,12),(1305,7,7),(2909,7,8),(2539,7,9),(2337,7,10),(3096,7,11),(2705,7,12),(1392,8,8),(2596,8,9),(2645,8,10),(2452,8,11),(2321,8,12),(1489,9,9),(2636,9,10),(2515,9,11),(2631,9,12),(1242,10,10),(3141,10,11),(3111,10,12),(1407,11,11),(2896,11,12),(0xaaaea,11,46),(0x92aae,11,51),(0x1f1862,11,58),(1608,12,12),(0x769af,12,29),(0x342bd8,12,50),(0x27e6e7,12,53),(0xe1dd9,12,58),(41741,14,50),(50828,14,53),(0x6421d,15,55),(0x27579,17,34),(0x1ccea,17,48),(31845,17,56),(84041,18,50),(66908,18,58),(74732,19,54),(0x8dc7b,24,35),(0x2f269,24,44),(0x1cd3e,25,35),(0x81ac1,26,35),(58137,26,55),(0x4cd21,29,48),(43219,29,52),(0x6a417,32,34),(0x1d722d,32,35),(0x222fa8,32,36),(0x9f238,32,44),(3524,32,48),(9548,33,58),(87422,34,51),(0x300b12,35,35),(0xb8da8,35,36),(0x2dfa0a,35,44),(0xa685a,35,45),(0x1491fe,35,51),(0x82ff2,35,52),(0x1dadf5,35,53),(89907,35,55),(0x5de3df,35,56),(0x61f7c1,36,44),(0x2e9ae0,36,49),(0xb87f2,36,51),(0x2c35c1,36,55),(0x2f215,36,58),(0x19ab29,44,45),(0x16fecc,44,46),(0x9fc39,44,51),(0x99a2d,44,55),(0x1835ce,44,56),(0xc9145,45,55),(0x7a447,46,53),(0xc7087,46,55),(0x1ba89a,46,57),(0x77368,48,52),(0xfe8c2,48,53),(0x19c850,49,51),(0xe3195,49,56),(0xe7bec,49,58),(0x126f2a,51,55),(0xb1ec6,51,57),(0x69ac6,52,52),(0xccb2b,52,56),(0xf077c,53,53),(0x11ff33,53,56),(0x188bdc,53,57),(0xedb94,54,55),(0x5651e,54,56),(0x1a2680,54,57),(0x74acf,55,55),(0x6cfca,55,58),(0x3fb26e,56,57),(0x1848d5,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(527,![4,-7,12,40,33,-2,-10,-7,-4,-21,10,-28,-5]),(0x2a343,![1,-1,2,-1,-1,1,-4,3,1,-3,1,2,0]),(560,![8,-14,15,-6,-9,5,-40,27,6,-29,12,22,4]),(908,![2,-21,-36,22,-40,0,14,22,-11,-6,28,-19,-5]),(107,![10,-10,-11,-7,-1,16,-9,5,24,0,-26,-17,-40])]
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
theorem conclusion : AffineWireTree.Solves t10137 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10137

namespace W113Vega13.C00.N10140
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10140
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10140.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x13dee2ec14ac2650bf4e,0x1002010111000,[.raw 2 0x1ff757f 23 0x13a020a3805360a350a3405300821021d0213080e1413]⟩,⟨2,0x2478fd4f2b6c5973dac0,0x1001020111000,[.raw 2 0x1f7f57f 21 0x13a023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,0xc825d33a1c46ea8066a,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013402]⟩,⟨2,0x3239ca622077fcb2e4e,0x1100120111100,[.raw 2 0x17df55f 10 0x1390224020b06013202]⟩,⟨2,0x2beb0fcc8843b35d368,0x110210001111,[.raw 2 0x35f7f55 27 0x5380f360a350a330530052e052c1e240821021f140b1917013402]⟩,⟨2,0x11d17e8e1716cfc00bf0,0x21011000011,[.raw 2 0x3f75ff5 10 0x132020138020c020406]⟩,⟨2,0x5673b5c14e9d1018ee6,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020138020404]⟩,⟨2,0x95dfd99253ee858b5c0,0x110010201111,[.raw 2 0x35f7f55 27 0x538053305300a2e052d052c142314220421041f02101917013402]⟩,⟨2,0x4cfac0ea4815bd31166,0x120100111100,[.raw 2 0x37df55f 8 0x138020404012b02]⟩,⟨2,0x8eac23051bf549a3b6,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1390224040132020b04]⟩,⟨2,0x5535be4bbdf833a25e0,0x110101200111,[.raw 2 0x35ddfd5 27 0x37380534053205300f2e012a142410210c19061508133c17013a02]⟩,⟨2,0x5aa7914e7e3f018f762,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13402012e020304]⟩,⟨2,0xf6d5baa6d54e99a34c,0x110010201110,[.raw 2 0x35f7f57 14 0x13a0138012e0201080134020004]⟩,⟨2,0x37e14739cd8af0b1888,0x1120100101100,[.raw 2 0x17df75f 10 0x138020c040132020404]⟩,⟨2,0xb654f59b006b1ab57fa,0x110100201100,[.raw 2 0x35dff5f 22 0x13802012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10140.length) := [(0x29f0a22a7ec630d6417c,1,26),(0x15f7955bbc64e17a05c0,12,16),(0x9dde8838db65eff6872,12,39),(0xc3dd69a709afd935ad2,12,41),(0x28821596d9127a4347ea,13,49),(0x188e340ee81a1ab3e92,13,56),(0x1171a72530aaed489264,14,14),(0x19a7b6ce49820e515394,14,29),(0x31a4c1f54c3a12fb1fa,14,56),(0x164bcb536cd9c44b08e4,15,33),(0x1847746a7e304f61373a,15,44),(0x28891056eeeb069cb0,15,49),(0x1f2e0a11b837764f1eaa,15,55),(0x2d1ee73ea96b74d708d4,15,56),(0xf60bbd4bd8bd19660,16,26),(0x170bea89a40fdee351bc,16,33),(0x15b1ddb1b4962167de24,16,54),(0x248799d6ec2862e6998,17,19),(0x29e9ed458644fa3c184,17,35),(0x8151fe905781fe1f07e,17,52),(0x13dbe12773bd337dc93e,17,56),(0x42928a6fa1c74b55769c,18,36),(0x3449af01d37036259d9e,18,46),(0x33b6997d37df86a3560,19,29),(0xe465be17a1ba4932de8,19,33),(0xa03d09a6bc460d2304e,19,54),(0x35168531ac148e1337a,20,48),(0x3845dbc573c1f4dc8144,22,36),(0x1196af99a666d84b908e,23,44),(0x1dd1a5de98d65bbed078,24,44),(0x1fa097baf6603affb20,25,33),(0x55de8d8e1d973035de2,25,44),(0x2ff44e8c0f168926bf58,25,49),(0xcfcc88bdd47b97c13c0,25,52),(0x2a0b7498e84ef21fd8a,25,54),(0xa237451cbb90e7552c,25,55),(0x3872fffdc3c41de1f0c,25,56),(0x15da6337e3a75eb5a08,26,26),(0x456b435ad5c34f3a7c,26,33),(0x258acd03c564f10fcdcc,26,34),(0x3bfd80afc1eca66529bc,26,35),(0x31350d96d3b7536df18a,26,58),(0xbcb4c36750753f75fe0,29,29),(0x22487dbd1fdc4dcf5960,29,48),(0xe6ad536c2a7d47f0dd2,29,52),(0x2413cd389b368937940,30,54),(0x3b72f3d737b523dba748,31,36),(0x13041dcd6cdcfb944ff2,31,44),(0x10c1d19b754e76341862,31,46),(0xddbace0dff09d85c994,31,48),(0x4b86bdc1e203ac2cca2,31,53),(0x9e2ff0fd5b34e45101e,31,54),(0x1fb25764192ac738eac6,31,56),(0xe1291586b10d1a69368,32,33),(0x1045c3ee4425547c1f6c,32,35),(0x3cd580c857143f0b141c,33,35),(0x21fda633f384313fe7ea,33,46),(0x3d6af4d14828012ee9c,36,39),(0x60cff0045471872325c,36,40),(0x21a0dca8b5e66083734,36,42),(0x2edfb9fd358f9a4f450,38,55),(0x19d282753a7b63f7ec8,38,56),(0x93567df991a33e38241,39,46),(0x2a5b4806069f93fe47c,39,52),(0x16369d8d6aa6284f8cf,40,44),(0x37872a486708e27114f,40,56),(0x7eb22c0cd1eeab32c58,41,56),(0x9f0818e6e67979dc903,42,48),(0x73e3344cb7ea8dceb4b,43,53),(0xcfde9004268db750b2c1,44,46),(0x6d2f81875b655481c1de,47,48),(0xc0d6f9d256a56807936,47,55),(0x6b59fc49bc90db91521,48,50),(0x12ce4adffaece2c4db20,49,51),(0x3201b786c288e8d7279c,50,50),(0x7c5ee093cbfbe123462a,52,52),(0x16ca04ea144d11320d47,53,53)]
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
theorem conclusion : AffineWireTree.Solves t10140 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10140

namespace W113Vega13.C00.N10141
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10141
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10141.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x488945eae5020f1c,0x1001010111200,[.raw 2 0x1f7757f 6 0x13902013a02]⟩,⟨2,0x6139427e5cdb849c,0x21011000011,[.raw 2 0x3f75ff5 10 0x132020138020c020406]⟩,⟨2,0x32669c566ed3abbc,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020138020404]⟩,⟨2,0x5098700c1607df40,0x1001210111000,[.raw 2 0x1f7757f 28 0x413541344133412c012946241821021d0e1926180e0f01c317013a02]⟩,⟨2,0x10fa23c8abc86f34,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013a02]⟩,⟨2,0x403ade30eb2e71c,0x11021000011,[.raw 2 0x3d7dff5 10 0x1320201390224020b06]⟩,⟨2,0x390f105591edc42c,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013402]⟩,⟨2,0x90bb6d8137cf27c,0x110210001111,[.raw 2 0x35f7f55 27 0x5380f360a350a330530052e052c1e240821021f140b1917013402]⟩,⟨2,0xb51a7dde7f7e4b0,0x1120100111100,[.raw 2 0x17df55f 10 0x138020c020406013202]⟩,⟨2,0x1fb61be8a1bcfa24,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1390224040132020b04]⟩,⟨2,0x12dfe84376d6868,0x110101000211,[.raw 2 0x35ddff5 6 0x13a02013902]⟩,⟨2,0x30ca730614534cbc,0x110101000112,[.raw 2 0x35ddfd7 6 0x13a02012d02]⟩,⟨2,0x5af11326e7b1aed4,0x110100201100,[.raw 2 0x35dff5f 22 0x13802012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10141.length) := [(0xd2858cfdb3c55800,1,17),(0x1a7a3d2aff644a988,1,57),(0x767e0961fbcf0200,4,26),(0x5136f0b9fd4f5468,12,16),(0x74857342bfa317a8,13,44),(0x4c248b598e9ac264,13,55),(0x69966e2fa6910f0,14,14),(0x618dfacaf25fdc1c,14,48),(0x536b3d1c74a33b58,14,51),(0x626d1de98806499c,14,53),(0x3804f89e7df58f08,15,26),(0x11939869ddfcda7d8,15,36),(0x38960fc1725603d0,15,44),(0x2e57a1b94a1885a0,15,55),(0x1780f5bd094d283d8,15,56),(0xd95da1fd2390cc0,16,26),(0x1f8441f4374001f8,16,36),(0xde69afb37d63aa8,17,29),(0x4128381e20c4a7e0,18,35),(0x4a9ea8e803113320,18,36),(0x480284b7908a2854,18,46),(0xf4c14761af43800,18,51),(0x14c08cf406afe388,18,56),(0x51e192d472e1d07c,21,55),(0x106e08c86902e1720,22,36),(0x11519c0e2b617ce0,24,24),(0x23372c9a2a4dd78,24,34),(0x4cea415feba2c894,24,51),(0xb7b46bc3ca20c310,25,35),(0x4f96e73fe5a31b6c,25,44),(0x19a552b90537a55e4,25,49),(0x134b3370fb6f96b0,25,52),(0x85f53f5a96febab8,25,55),(0x304794c8591c5254,25,56),(0x163ddc44badc198,26,35),(0x94391dd442a6f0c0,26,36),(0x70fc99f4a6ed015a,26,55),(0x333a625282ac9e4c,29,48),(0x593b676e99b41fdc,29,52),(0x469355df03613188,29,54),(0x12838a7cc7e5c2d4,29,57),(0x897adaf988fc2180,31,36),(0xd6e92b3f79dff774,31,44),(0xe1aa1f2ea560d25c,31,56),(0x20e70ed8cfa9b938,32,33),(0xb7304f91dd6d5230,32,35),(0x1181aa6bfd872c3c,32,55),(0x261058939fee51e8,33,33),(0x1c97f2232c993dc90,33,35),(0x210d3de26d3fa64f0,33,36),(0x5591d97b6bd84198,33,51),(0x1ec39647415bcda8,33,56),(0x1a43dd9c2ab6aee,38,44),(0x6eeb97c167fcd3,38,55),(0xe31aab5787f927e,40,44),(0x590a30619fde26c,40,51),(0x1f9305fb9d0e172,40,53),(0x579f4bd581a2f3c,40,56),(0xc1c36df75df608f4,44,46),(0x27354351cf47174be,44,57),(0xebee8e22f8c9ca8c,45,51),(0x1d9986234b207cc60,46,55),(0x1748c5e73e418b588,46,58),(0xd4d479e01c80fe42,47,48),(0x5c6539cb226f8a2c,47,49),(0x5c6539cb226f8a2c,47,55),(0x539fca1baeff45ba,48,48),(0xb4705049db4e9fc2,48,50),(0x1c26171b23a131e0,48,52),(0x11b896cba9bbf7ce2,48,53),(0x1963002632a2b42e,48,54),(0x1f3927d81d157c80,50,53),(0x6173b0af3c9eb6fc,51,54),(0xf8fb62ddcf466252,51,57),(0x13f43facd7e0addb6,52,52),(0x9d71e51bb90bfbd4,53,53),(0x3b357d87f93c2afc,54,54),(0x8adf543788adbcdf,55,57),(0x6e39846a5bc8bb3e,58,58)]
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
theorem conclusion : AffineWireTree.Solves t10141 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10141

namespace W113Vega13.C00.N10142
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10142
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10142.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x165f9048350d7620,0x1001010101120,[.raw 2 0x1f7775f 8 0x137020139020404]⟩,⟨2,0x1889f229cf2af28e,0x1001010111102,[.raw 2 0x1f7755f 8 0x12d020204013902]⟩,⟨2,0x4a645d54e806d8e,0x1001010111120,[.raw 2 0x1f7755f 8 0x137020404013902]⟩,⟨2,0x28934f0c282bca10,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013902]⟩,⟨2,0x545ab54d82e35e26,0x21011000011,[.raw 2 0x3f75ff5 10 0x132020138020c020406]⟩,⟨2,0x20f22cbf1eebcbee,0x11021000011,[.raw 2 0x3d7dff5 10 0x1320201330224020206]⟩,⟨2,0x5036abdcbb953a62,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020139020204]⟩,⟨2,0x47b0769a7c2b1d5c,0x120100111100,[.raw 2 0x37df55f 8 0x138020404012b02]⟩,⟨2,0x81919b44e62ac3aa,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020138020404]⟩,⟨2,0x46e9d6ade8ad3b3a,0x1001210111000,[.raw 2 0x1f7757f 30 0x413541344133412c012946241821021d0e1926180e0f01c3170139020204]⟩,⟨2,0x3bb7d1b8c9a8e6b0,0x110021000111,[.raw 2 0x35fdfd5 28 0x12e02413541344133412c012946241821021d0e1926180e0f01c317]⟩,⟨2,0x1cf415fee88e9df8,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020134020304]⟩,⟨2,0x2868a924d0a0e4ae,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013402]⟩,⟨2,0x95cf51134f6ae668,0x110201000011,[.raw 2 0x35fdff5 22 0x13902012a01290128012701261421141a461801af11]⟩,⟨2,0x516e4fd09d55a19a,0x110101000021,[.raw 2 0x35ddffd 8 0x139020137020404]⟩,⟨2,0x9c21ab89bbfaaac0,0x110100201100,[.raw 2 0x35dff5f 22 0x13802012a01290128012701261421141a461901af11]⟩,⟨2,0x105648117bc2ca9a,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013802]⟩,⟨2,0x1b541d3f3d301086,0x110101200110,[.raw 2 0x35ddfd7 12 0x1380134012e020108012d02]⟩,⟨2,0x12a2d28a738822a2,0x110101210100,[.raw 2 0x35ddddf 16 0x1380134012e02040801390137012d06]⟩,⟨2,0x197e4571e7afab68,0x110101211000,[.raw 2 0x35ddd7f 30 0x5f391e351e345f335f2c012946240a217220021d1a1901dc170130020c04]⟩,⟨2,0x21e71a57d110907c,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13402012e020304]⟩,⟨2,0x1dab60d5f99d6ba,0x110101210001,[.raw 2 0x35dddfd 16 0x13901380134012e012d02040c013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10142.length) := [(0x580c5a183c7878ec,12,33),(0xc70c1b22d69fcaa4,13,17),(0x2e2ca8b891e92114,13,33),(0xc9e80b892e7621f2,13,44),(0x651718a063fd983a,13,54),(0x3c1600c1fd50c4d8,14,14),(0x2e6b545360955816,14,44),(0x69ed00448dba9aae,14,47),(0x174e6584fed0c9bc,14,51),(0x32e85743d750a360,14,54),(0x8fb88cf798c68b66,14,55),(0x32061330c6eb26c0,15,24),(0x1a03ced868a6f188c,15,36),(0xb8ab00968701b81e,15,44),(0xd31e7dd0552334d6,15,51),(0x23133f9c682d1a7fa,15,56),(0x6d5074fcf4c04218,16,33),(0x5187ab6815d1be4,16,46),(0x5187ab6815d1be4,17,55),(0x1988913e7fd6698c,18,32),(0xc2eb28798692384,18,50),(0x3c3b278cf4639fdc,21,55),(0x10948a1dbf6365328,22,36),(0x72702d56dfac3172,22,46),(0xe9a24cc9d8218754,23,44),(0xb19a7a7771d5499a,24,51),(0x88285286fe26fcae,24,54),(0x17257e0cf22cb4bc,25,26),(0x6558cd61cf471fb8,25,32),(0x103e2f4584407cf8,25,33),(0xe2e61e2667f019f8,25,35),(0x18eb55bb63eab9b50,25,49),(0x262e685f80679b9c,25,53),(0x15ea8e6b0e2b11ef8,25,55),(0x2fec017c90adab9a,25,56),(0x7e71315c0705520,26,32),(0x7b0286aed0250228,26,35),(0x1229ee627ad849b8,26,44),(0x81c9861e92534d64,26,51),(0x2e3cbff0e72a3b6,26,55),(0x711cc82bb35ce8b2,27,57),(0x200d73f25dd01f06a,29,46),(0x612087d06bdad05a,29,51),(0x157c3ddb54a53c04c,29,52),(0x162905475ca2914b2,29,57),(0x40df67116eafec02,31,56),(0x4f017ccc90b7a23c,32,32),(0xe0acfb3b00416fcc,32,33),(0x102584b81f312a9fa,32,55),(0x33fdbf0371caa818,33,33),(0x1ca9475e0a6129924,33,35),(0xc8faf97557883bc,33,46),(0xd6cc415d18e6f1cc,33,51),(0x174da7f12a721f424,33,57),(0x26636ecf61cc5d16,38,53),(0x1d9daae816f37cd,38,54),(0x2823e1fce2660032,38,56),(0x4946e2865ed87cd,39,55),(0x187584322b148b0,40,44),(0x19f750984900215,42,46),(0x268a47ae68f1680,42,51),(0xee6349b41d2414ff,44,44),(0xb4e83580d6d26d95,46,56),(0x1e74be52fd06d8ca,47,48),(0x202eb6cc1dd1a7a60,47,54),(0x19734bd973e789d7a,48,53),(0x7eecf3c978969cb2,50,53),(0xcfee8b61201d3c35,51,54),(0x2f4ae6d278911b4fd,52,52),(0xfa4a8f4bb3a9879b,55,55)]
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
theorem conclusion : AffineWireTree.Solves t10142 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10142

namespace W113Vega13.C00.N10146
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10146
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10146.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xa87bef87c0eb45c,0x1001010100112,[.raw 2 0x1f777d7 10 0x130020c040137020304]⟩,⟨2,0x5984e8ee8c3c2460,0x1001010101112,[.raw 2 0x1f77757 10 0x130020c020306013702]⟩,⟨2,0xc2fc196a72ca9728,0x1001010121000,[.raw 2 0x1f7777f 10 0x13a0201370202020106]⟩,⟨2,0x7a1746cafb6343a0,0x11021000011,[.raw 2 0x3d7dff5 10 0x1320201390224020b06]⟩,⟨2,0x8d3527b8d9ced134,0x1001020111000,[.raw 2 0x1f7f57f 27 0x13a02193819371930192f0a2e022a14240a21141f041b0a0f7817]⟩,⟨2,0x799f826c7ee2a30,0x110101011002,[.raw 2 0x35ddd7f 10 0x1370203040130020c04]⟩,⟨2,0x2dcd8ba97476a4c4,0x110101020001,[.raw 2 0x35ddffd 8 0x137020139020104]⟩,⟨2,0x2f1bd73acc259ca4,0x1020110001,[.raw 2 0x3f7f5fd 14 0x13a0137013006012f020c020306]⟩,⟨2,0x61c76cb670a12a40,0x110010201111,[.raw 2 0x35f7f55 10 0x12e0222020306013402]⟩,⟨2,0xa87bef87c0eb45c,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1390224040132020b04]⟩,⟨2,0x1bc4fa5040933ec,0x111021000011,[.raw 2 0x357dff5 10 0x132020b040139022404]⟩,⟨2,0x93dea7eb909fb5bc,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13402012e020304]⟩,⟨2,0x295a1cea122e5328,0x110121011000,[.raw 2 0x35ddd7f 14 0x13a0137012f0203080130020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10146.length) := [(0x9e110fc25007fa90,1,17),(0xa518975e12281ed0,1,33),(0xa424edcc6b857cf0,1,48),(0xe6148583ebf882d0,11,19),(0x1b0753ac6467df6b8,11,29),(0x12905fadbdafc0dd8,11,55),(0x14553ea31a3367690,12,20),(0x15125f824af06d008,12,26),(0x1bf28293e894c300,12,38),(0x2e4f22f36ad2b1c,12,40),(0xc93a891cda2d424,12,41),(0x105adbfb8cf18c990,14,35),(0x45de7d64363297cc,14,52),(0x6bc7690a049167c0,14,55),(0x50c7c3ac98a5d958,16,16),(0x2ed126846a8f3148,16,17),(0x27d7167cd2ecdf48,16,33),(0x153e8a53ea55b5e0c,16,49),(0xc23f83b0e125c390,16,54),(0x8e8a42f65dc680b8,16,57),(0x6e8ad4709922f4e8,17,36),(0x223281bd1ce0f27c,17,46),(0xd033002960888bcc,17,47),(0x1acf64760fa85c54,17,51),(0x11f25e1a913a24020,17,58),(0x4fbaed5e51dc91bc,18,55),(0x129c492cde3af968,19,29),(0xc910fde5817eff60,19,34),(0x37d9e90a7489836,19,48),(0x10957814729182ccc,19,54),(0xb7ad320346c110e8,20,35),(0x337f447efe5778e8,22,36),(0x9ca131961bf41638,23,35),(0x7e2d9556bea5c160,24,58),(0xc349ecbb4c357b48,26,35),(0xa85d039c4cd19268,26,58),(0x7de5bac48e704358,27,35),(0x311fff37a89f7e8e,29,48),(0x50f986f46a33ffc4,29,55),(0x37afcbd8d7be5b118,32,36),(0x9f48ff70ed9932c,32,44),(0x18fe2d7f69d1bff00,33,35),(0xec61841eaf9085d0,33,36),(0x3b062678177c67cf0,34,34),(0x37b89db1666ca01ec,34,51),(0x55bfb49b9e50f290,35,38),(0x11472fad94a5c7c,35,39),(0xfb7eec7a1ef955c,35,41),(0xc6c396b78a68158,35,42),(0x920ea495a7d290f60,36,44),(0x9bdeb2c9442f231e4,36,53),(0x34684cde4fb96916,39,46),(0x757541657d1112,39,52),(0x227eb9aa1be7a854,39,53),(0x1452af525fa17abc,39,54),(0x6a27f2441c395258,43,44),(0xeeea252075135968,43,53),(0x8f4035f13fd0a58be,44,46),(0x97d60521264a7a8,44,47),(0x108fd64942e251e48,44,52),(0xca92aee1bc679350,44,54),(0x390dee461969a410c,44,55),(0x44ed7fbb9cc4eec0e,44,58),(0x513ef3c32456dc840,46,53),(0x764419bbc2a12e42,47,53),(0x1502b09bc41226031,48,48),(0x1866be6d5db575bd0,48,52),(0x16cd758e8bb866adb,48,54),(0xf2c40c1a28d8f9c2,48,57),(0x2f23e4bc6c1fb1326,49,58),(0x12846e999717a8712,50,52),(0x4f15acbd60959a7c6,52,52),(0x99095e729aeaf1a6,52,53),(0x11b1a078c00bb6df8,53,53),(0xd05a36b49fd7a2e8,53,54),(0x149d05e9af13d3280,53,55),(0x3c54f6f07d10c18d0,53,58),(0x9191c4ba16b07062,55,55),(0x226c44b37e8dbb9ee,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t10146 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10146

namespace W113Vega13.C00.N10147
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10147
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10147.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x64d98a7,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013a02]⟩,⟨2,0xffae95f,0x1001010111200,[.raw 2 0x1f7757f 6 0x13902013a02]⟩,⟨2,0xcebda18,0x11021000011,[.raw 2 0x3d7dff5 10 0x1320201390224020b06]⟩,⟨2,0x1cbc79b,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013402]⟩,⟨2,0xbcc1f5,0x110101010002,[.raw 2 0x35dddff 10 0x137020130020c020306]⟩,⟨2,0x7badfc6,0x110101020001,[.raw 2 0x35ddffd 8 0x137020139020104]⟩,⟨2,0x2e04365,0x110101020011,[.raw 2 0x35ddff5 8 0x137020104013902]⟩,⟨2,0x23aac3d,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020134020304]⟩,⟨2,0x4bc67c3,0x110010201111,[.raw 2 0x35f7f55 10 0x12e0222020306013402]⟩,⟨2,0x125ae7f,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13402012e020304]⟩,⟨2,0x325fea8,0x1100120111100,[.raw 2 0x17df55f 10 0x1390224020b06013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10147.length) := [(0x60fca,0,0),(0xc2038,0,1),(0xc201e,0,2),(0xc1f88,0,3),(0xc1fad,0,4),(0xc1f65,0,5),(0xc2258,0,6),(0xc211a,0,7),(0xc1f67,0,8),(0xc212c,0,9),(0xc1f78,0,10),(0xc2022,0,11),(0xc2007,0,12),(0x7f297d77,0,35),(0x60e48,1,1),(0xc1d48,1,2),(0xc21e3,1,3),(0xc1e17,1,4),(0xc21c6,1,5),(0xc1fd8,1,6),(0xc1fce,1,7),(0xc219c,1,8),(0xc1cfc,1,9),(0xc23be,1,10),(0xc2126,1,11),(0x4e9b7dbb,1,12),(0x9c4a57b,1,57),(0x60d80,2,2),(0xc24d9,2,3),(0xc2191,2,4),(0xc2165,2,5),(0xc21a6,2,6),(0xc1d94,2,7),(0xc215c,2,8),(0xc1c5d,2,9),(0xc243e,2,10),(0xc1eb0,2,11),(0xc2024,2,12),(0x301c2083,2,35),(0x60d50,3,3),(0xc1c15,3,4),(0xc1e7a,3,5),(0xc20a4,3,6),(0xc2485,3,7),(0xc1e76,3,8),(0xc2450,3,9),(0xc1c91,3,10),(0xc227f,3,11),(0xc2039,3,12),(0x27e9e251,3,16),(0x5a60cd31,3,36),(0x2a3ec6a0,3,44),(0x8ca023d5,3,51),(0x22f399ba,3,54),(0x60d29,4,4),(0xc1f90,4,5),(0xc219d,4,6),(0xc2435,4,7),(0xc1fb5,4,8),(0xc2130,4,9),(0xc1fe9,4,10),(0xc2361,4,11),(0x118b8e1cc,4,12),(0x60f41,5,5),(0xc22de,5,6),(0xc21ee,5,7),(0xc1e70,5,8),(0xc22fb,5,9),(0xc1dd8,5,10),(0xc1fe3,5,11),(0xc2038,5,12),(0x60c14,6,6),(0xc1d8e,6,7),(0xc22f5,6,8),(0xc1d0d,6,9),(0xc21b8,6,10),(0xc2168,6,11),(0xc202d,6,12),(0x60cd9d2e,6,44),(0x60e01,7,7),(0xc21f8,7,8),(0xc1cc6,7,9),(0xc22c8,7,10),(0xc1e48,7,11),(0xc2034,7,12),(0x60f47,8,8),(0xc22e9,8,9),(0xc1ded,8,10),(0xc1fe8,8,11),(0xc2029,8,12),(0x60d77,9,9),(0xc250b,9,10),(0xc2013,9,11),(0xc203f,9,12),(0x60dc3,10,10),(0xc2016,10,11),(0xc2037,10,12),(0x60ef8,11,11),(0xc202f,11,12),(0x61024,12,12),(0xe809bb9,12,29),(0x30ba8c8a,12,32),(0x26880a58,12,34),(0x6a71667e,12,44),(0x6a5f5f42,12,47),(0x2814ebb,12,51),(0xffaa6838,12,54),(0x1d3aebf4,16,36),(0x12ac2cd,16,45),(0x5eaa769,16,46),(0x148c5e5d,16,48),(0xb75d57,16,51),(0x281ac42c,17,36),(0x10e5578,17,44),(0x1c266d7a,17,51),(0xab59e63,17,56),(0x6f657a,18,44),(0x533dc84,18,47),(0x83b8c49,19,52),(0x48bcbd5,19,56),(0x29e3eadf,21,35),(0x1b4781d,26,51),(0x10708314,27,35),(0x1c295932,31,35),(0x4475d6a9,32,36),(0x4b05459c,33,35),(0x106c4e31,33,51),(0x8048bd32,34,36),(0x143532453,34,51),(0x3b9df7,35,38),(0x70fefc54,35,43),(0x2bd0044f,35,49),(0x3f3ef49d,35,50),(0x34f501d2,35,52),(0xda8da15,35,55),(0x2ada7184,35,58),(0x115f9e02d,36,44),(0x594e82a5,36,53),(0xd68fd2a9,36,58),(0x187094,39,44),(0x65053,39,55),(0x666c6bcb,44,46),(0x14d27bb4,44,51),(0x3a109f8a,44,55),(0x30fa30cc,44,56),(0x1595728b,44,58),(0x8ed2d8f,46,53),(0x2e8d2fc8,46,58),(0x1803a175,47,53),(0x5c9b7eb1,47,58),(0xb39444,48,48),(0xd9e6ed9,48,54),(0x14e0d665,48,56),(0x101aea40,49,56),(0x3a071388,50,53),(0xe6f5ed,51,51),(0x20437b56,51,54),(0x49d6e9,51,57),(0x1e68bc7c,52,52),(0x1c85cc96,52,53),(0x8fc87ef,52,56),(0x45a0fb04,53,54),(0x5c0d1d8,53,56),(0x2e92f608,53,57),(0x30b3c619,54,58),(0x2c452cee,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x14c77e,![10,20,24,-5,21,6,-40,-13,6,2,-12,-1,0]),(0x6de61,![6,-24,10,-21,-40,13,-30,15,13,-15,15,30,0]),(0xb1198,![8,-20,-33,39,21,20,-20,-33,20,-40,35,-9,0])]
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
theorem conclusion : AffineWireTree.Solves t10147 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10147

namespace W113Vega13.C00.N10148
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10148
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10148.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xbddaafc116174,0x110101010002,[.raw 2 0x35dddff 10 0x137020130020c020306]⟩,⟨2,0x192db5178349c0,0x11021000011,[.raw 2 0x3d7dff5 10 0x1320201330224020206]⟩,⟨2,0xbdd217ba1507c,0x1001010111102,[.raw 2 0x1f7755f 8 0x12d020204013902]⟩,⟨2,0x65463fc282c44,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013902]⟩,⟨2,0xd0da85b093974,0x110201000011,[.raw 2 0x35fdff5 22 0x13902012a01290128012701261421141a461801af11]⟩,⟨2,0x2426df53f8064,0x110101000012,[.raw 2 0x35ddff7 8 0x13902012d020204]⟩,⟨2,0xb338bb22df468,0x1012010000111,[.raw 2 0x1df7fd5 23 0x13602053905380a3505330a2302210220021d04110f13]⟩,⟨2,0x69fc92c685c,0x110101211000,[.raw 2 0x35ddd7f 30 0x5f391e351e345f335f2c012946240a217220021d1a1901dc170130020c04]⟩,⟨2,0x2ee00998c6614,0x1210111100,[.raw 2 0x3f7755f 19 0x5350530022102200418020d0a0d0139020c04]⟩,⟨2,0x25273400c4368,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020134020304]⟩,⟨2,0x8c2387cced830,0x1110021000111,[.raw 2 0x15fdfd5 10 0x12e020c040135020404]⟩,⟨2,0x7042bc10fca8,0x1110201000011,[.raw 2 0x15fdff5 19 0x139020c0405350530022102200418020d0a0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10148.length) := [(0x211c6c5566e348,1,17),(0xb7621fe90a28,1,33),(0x3155e24c6cac40,2,16),(0x162c23a1dfd318,12,22),(0xbd476e8fb17d0,12,33),(0x14329e4af9a5b8,13,57),(0x222abbf75d3ba8,14,46),(0x1d1b6b9485ef7,14,51),(0x3aa8d11903398,15,15),(0x4564e99d92618,15,16),(0x321a93619154b0,15,36),(0x328fb741ebbd5,15,51),(0x431a160442410,16,33),(0x70d0bfa4a43b7,16,51),(0xad7c4809edf3c,16,54),(0xff91757292c10,17,47),(0x908f150468ed2,17,51),(0x17007327b33984,17,52),(0x3960f8c2bfc930,17,56),(0x852e206f1ddd8,17,57),(0x1cbc94fb88022f,18,51),(0xeb2a563a61ed0,18,57),(0xc5bff5034b6df,19,51),(0x8300df0dc75b8,19,57),(0x5a2bc19b12cab8,21,35),(0x9402c52e2082a,22,35),(0x45b9ee3ee80c98,22,36),(0x131784950b9660,22,56),(0x1950ba29fd181a,23,35),(0x226f647d777194,24,54),(0x22af5648de8f08,25,44),(0x2cb90de352a1d0,25,50),(0x3870eb2466cd2c,25,57),(0x2e581f4b640014,26,35),(0x2ff7e493a5bc4e,26,51),(0x9325190d3f410,27,35),(0x19ef76e879b978,27,57),(0x179a4618076c40,28,35),(0x50f514db398df8,29,36),(0x14b92e26e6d29c,29,51),(0xe55f851b347d4,29,56),(0x1b0f6c5f7169d4,29,57),(0xea61e139b4e50,31,32),(0x3d212980aa9724,31,44),(0x44bdd045aca38,32,33),(0x491033e1dc0a0,32,36),(0xe13e24af4ecfc,32,44),(0x90941be0a7730,32,56),(0x95396894423b98,33,35),(0xfda92bff32208,33,36),(0x22c86b8afce488,33,56),(0x3ba9c3d5c4c5c4,33,57),(0x5b1b9ae2e6df86,34,51),(0x39f08e4406fab,35,39),(0xe5e35dc628ae,35,40),(0x10c656829336,38,46),(0x2a09257540e52,38,53),(0x24c188db1c03c,39,46),(0x20f140c52d30,40,46),(0x18b01a634119d2,44,46),(0x13699e488f8f50,44,56),(0x2ecbcfc5165064,46,54),(0x3636d6831a5c2c,47,48),(0x131c4e8be31274,47,53),(0x3bfe8156177278,48,51),(0x7b480abfd38d2,48,52),(0x1b1b6b418d2e16,49,56),(0x6b565f7d44d10,50,50),(0x17fa70dd0c3356,50,52),(0x997024060e22a,50,53),(0x1143bb1b8b2fec,50,56),(0x1214285cca3f55,51,51),(0xa190a27685101,51,54),(0x12bbbd5773b094,52,53),(0xfcabdab983684,52,56),(0xe59a65eb9fa02,53,53),(0x2e37b9cd70408a,53,55),(0x2c93a44b883d3a,55,57)]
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
theorem conclusion : AffineWireTree.Solves t10148 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10148

namespace W113Vega13.C00.N10150
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10150
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10150.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x4ff41,0x1001010121100,[.raw 2 0x1f7775f 8 0x139020137020104]⟩,⟨2,0x32a04,0x120100111100,[.raw 2 0x37df55f 8 0x138020404012b02]⟩,⟨2,65887,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020138020404]⟩,⟨2,78146,0x110101020001,[.raw 2 0x35ddffd 8 0x137020139020104]⟩,⟨2,83809,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020134020304]⟩,⟨2,30214,0x110101020011,[.raw 2 0x35ddff5 8 0x137020104013902]⟩,⟨2,31108,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013402]⟩,⟨2,0x1eaa6,0x110210001111,[.raw 2 0x35f7f55 27 0x5380f360a350a330530052e052c1e240821021f140b1917013402]⟩,⟨2,9388,0x1001102111000,[.raw 2 0x1f5f57f 8 0x134020304012e02]⟩,⟨2,13627,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013802]⟩,⟨2,27362,0x1021011010011,[.raw 2 0x1f75df5 25 0x539053605340532052c0a24022102200219040d0f15013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10150.length) := [(9108,0,0),(17100,0,1),(17775,0,2),(17813,0,3),(17549,0,4),(18080,0,5),(18064,0,6),(18353,0,7),(17708,0,8),(17681,0,9),(17816,0,10),(17372,0,11),(17345,0,12),(9385,1,1),(18121,1,2),(18233,1,3),(18337,1,4),(17732,1,5),(17560,1,6),(17419,1,7),(18292,1,8),(18333,1,9),(17670,1,10),(18306,1,11),(18588,1,12),(0x39488,1,33),(0x199ac9,1,36),(0x106a47,1,48),(0x41eae,1,54),(0x135aba,1,55),(9485,2,2),(18302,2,3),(18680,2,4),(17594,2,5),(16675,2,6),(19092,2,7),(17835,2,8),(17409,2,9),(17083,2,10),(18071,2,11),(17887,2,12),(0x1837ca,2,51),(8977,3,3),(18156,3,4),(17720,3,5),(17609,3,6),(17952,3,7),(17848,3,8),(17738,3,9),(17803,3,10),(18135,3,11),(18151,3,12),(0x57915,3,44),(0x2aa938,3,47),(0x374a43,3,51),(9114,4,4),(17672,4,5),(17489,4,6),(18242,4,7),(17887,4,8),(17777,4,9),(17547,4,10),(18005,4,11),(18290,4,12),(8980,5,5),(18163,5,6),(17666,5,7),(17821,5,8),(17873,5,9),(18118,5,10),(17837,5,11),(17766,5,12),(9218,6,6),(17097,6,7),(18052,6,8),(18298,6,9),(18324,6,10),(17802,6,11),(17549,6,12),(9688,7,7),(17395,7,8),(16973,7,9),(17395,7,10),(17753,7,11),(17555,7,12),(8986,8,8),(18040,8,9),(18077,8,10),(18120,8,11),(18217,8,12),(9151,9,9),(18284,9,10),(18156,9,11),(18279,9,12),(9019,10,10),(17656,10,11),(17672,10,12),(8953,11,11),(18212,11,12),(97579,12,12),(0x8f67d,12,16),(0xb0a9f,12,46),(0x22b27d,12,47),(0x4ecb41,12,54),(0x13b87c,12,57),(0x4250c,14,44),(0x2e136,16,46),(0x3a06b,16,48),(0x2563f,17,35),(0xb0476,17,36),(42246,17,44),(0x37d60,18,35),(0x2d610,25,56),(0x3ae36,26,35),(0x1246b0,26,36),(0x21a59,26,51),(12343,28,36),(7291,29,36),(45575,31,44),(0x15971f,32,36),(0x76425,32,56),(0x1c2db9,33,35),(0x131801,33,36),(0x7761f,33,44),(0x19eb5,33,51),(16053,33,56),(0x6780c,35,35),(0x2c7ab1,35,36),(0x16a119,35,48),(0x162d26,35,49),(0x12d012,35,53),(96068,35,55),(0x35431f,35,57),(0x350efb,36,44),(0x1419de,36,49),(0x100f9b,36,51),(0x2ea1c1,36,53),(0x2cb5cd,36,56),(0x120b05,44,45),(0x1916d5,44,46),(75551,44,55),(0x3c93b,44,56),(0x294af,44,57),(0xb8e56,46,46),(0x96a8b,46,48),(71701,46,53),(0x72253,46,54),(0x12b6d8,46,56),(0xd7564,46,57),(0xc5757,47,48),(0x28102,47,53),(0x79785,47,56),(0x2c504,48,51),(0x59180,48,54),(0x6b912,48,57),(0x40c7a,49,51),(0x7688b,50,53),(0x64f2f,50,56),(0x8d0ee,51,52),(0x3afc3,51,54),(0x3132a,51,56),(0x9823c,51,57),(0x3afc9,53,53),(0x219a55,53,54),(0x15de9a,53,57),(0x1715df,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2524,![2,-3,40,9,12,-7,-23,40,-9,-20,-19,-4,-1]),(4720,![11,2,-40,-8,12,2,-10,-21,8,8,10,20,-10]),(437,![29,-40,-15,-13,-20,9,15,16,-14,-14,8,-20,-30]),(42,![27,12,26,-27,-5,-15,18,-21,-27,-27,40,28,22])]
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
theorem conclusion : AffineWireTree.Solves t10150 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10150

namespace W113Vega13.C00.N10151
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10151
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10151.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xa24712d65bdda8423c,0x21011000011,[.raw 2 0x3f75ff5 10 0x132020138020c020406]⟩,⟨2,0x10ef192b6454807e56c,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020138020404]⟩,⟨2,0xb8224779e23852dcbc,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013902]⟩,⟨2,0xd458c99f5426054d10,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020139020204]⟩,⟨2,0x11e8f16638330ec28e0,0x120100111100,[.raw 2 0x37df55f 8 0x138020404012b02]⟩,⟨2,0x70101b667ea1fc6e60,0x110101011002,[.raw 2 0x35ddd7f 10 0x1370203040130020c04]⟩,⟨2,0x5c44d5369b81c6c514,0x1001210111000,[.raw 2 0x1f7757f 30 0x413541344133412c012946241821021d0e1926180e0f01c3170139020204]⟩,⟨2,0x3ffaabd538ee698084,0x1001010100112,[.raw 2 0x1f777d7 10 0x130020c040137020304]⟩,⟨2,0x100c35c710ee6918d48,0x110201000011,[.raw 2 0x35fdff5 22 0x13902012a01290128012701261421141a461801af11]⟩,⟨2,0x12f5dcc2c2f35ad2c28,0x110101000012,[.raw 2 0x35ddff7 8 0x13902012d020204]⟩,⟨2,0x4fe414e6403d6e5ec,0x11021000011,[.raw 2 0x3d7dff5 10 0x1320201330224020206]⟩,⟨2,0x8c1e7ccec141b45e8c,0x110021000111,[.raw 2 0x35fdfd5 28 0x12e02413541344133412c012946241821021d0e1926180e0f01c317]⟩,⟨2,0xab53d0f68e12b4f458,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013402]⟩,⟨2,0x6053ade331eb503264,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020134020304]⟩,⟨2,0x29e4f0e30d25472038,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013802]⟩,⟨2,0x2b635a9e30d57e3c3c,0x110101211000,[.raw 2 0x35ddd7f 30 0x5f391e351e345f335f2c012946240a217220021d1a1901dc170130020c04]⟩,⟨2,0x53a4bd0ead70d27d2c,0x1001011210001,[.raw 2 0x1f75dfd 12 0x134012e012d060138020104]⟩,⟨2,0x14505f72f6974e1dc0,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13402012e020304]⟩,⟨2,0xdab4ae1907c1b6438,0x21011010011,[.raw 2 0x3f75df5 10 0x1320204040138020c04]⟩,⟨2,0x145abbde09a65fb6608,0x110100201100,[.raw 2 0x35dff5f 22 0x13802012a01290128012701261421141a461901af11]⟩,⟨2,0x2c39a2d1fa115f4640,0x110101200100,[.raw 2 0x35ddfdf 27 0x1380134012e0605350a3305310a2c0a220621041a081902101e13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10151.length) := [(0x12799628a2395e9a4,1,39),(0x3f7e3eb939e4611038,12,33),(0x2485c7879f56b3d5c00,13,17),(0xbc65de665bff096b78,13,33),(0x295f22709ad51fce5b8,13,44),(0xf56e19e81bd75d2938,14,14),(0x99421425f91ad82254,14,44),(0x1a142a734fdc3bd3a1c,14,54),(0x337d6b7cc85732cc660,15,36),(0x29060b507ba7a82e904,15,44),(0x18567d5aeaa1490b7b8,15,51),(0x4dc2e2af277db0f98b0,15,56),(0xaa6cd886e88bfffc90,16,24),(0x2016543c439b60b810,16,32),(0xceae9b6f454e89d4d0,16,33),(0xd3949f4b4d83d17620,16,46),(0xaa1520176249bfea48,17,32),(0x14cbf42bee2ca820148,17,47),(0x635989fe2923c8a26c,17,52),(0x71d79a648e6991f164,18,55),(0x61cef345a55d272006,21,53),(0xaf51df38b0e1a94330,22,36),(0x27b69c89ed5a29c22c0,23,44),(0x24a95809bee9d37a0e8,24,51),(0x16afa65de7769f8bf84,24,54),(0x9ffc562f16f2f4b708,25,26),(0x6cde50a479acfe2968,25,33),(0x469dbc0bced1fba788,25,35),(0x1252a1f96c46643304c,25,48),(0x182d9a897889945f1e0,25,49),(0x1b504e56a641d1f42bc,25,52),(0x1cf3334495858789704,25,56),(0x7e8aa2e7e61ab92ec0,26,32),(0x49598ae0bf737bc3db8,26,35),(0x2c0a4ab371e7ed50e8,26,44),(0x2242a16bb7391d7cff4,26,51),(0x2817dec973480585a4,27,51),(0x7aab9874d166bf4e4,27,57),(0x35a8e688e860d3e1e0,28,51),(0xcfe2550c19474e4098,29,46),(0x472236f6f456ed9c5c,29,51),(0xd79819f4993dc18be4,29,52),(0x3fed1a3ac1d417a6c64,29,57),(0x8932f299c693c6cf44,30,56),(0x13f738197883460424c,31,44),(0x10adac305fa1da36954,31,46),(0x296f4f5367deb0a3130,32,33),(0x2816a545b4d184bc410,32,35),(0x8122e88fcfbcbaface,32,53),(0x273c2500e00e6afcd0,32,56),(0x29e54778ee505cc9c8,33,33),(0x22c4b36480ae3c1ec20,33,36),(0x2d8a9e2dbdbd66f7430,33,51),(0x2e07c35b83cbecab5a0,33,57),(0x61b23b6ced89c58ec8,38,53),(0x4ec32eaa537ded94f8,38,56),(0x2323061d330dff344a,38,57),(0xbb80e7e7161ca8fa,39,47),(0x4a3fe529c55c53ce,39,54),(0x262503ddf240e350b8e,44,44),(0x29e5afb65309385f7e4,47,48),(0x7ca651cb78fd0c89acc,47,54),(0x3931d32c9ef06000b22,47,56),(0x1bdf8618edde0b9b070,48,50),(0x7f11fc26140a75130,48,52),(0xb1acc22095129319dd,48,53),(0x221e40a0bf09ec8de65,50,53),(0x262503ddf240e350b8e,51,54),(0x69402b7b3963c536e7c,52,52),(0x29e5afb65309385f7e4,53,55),(0x2d831a546c414bbd840,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t10151 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10151

namespace W113Vega13.C00.N10154
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10154
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10154.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2703f,0x11012000011,[.raw 2 0x3d77ff5 10 0x132020136020c020206]⟩,⟨2,0x20655,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020136020204]⟩,⟨2,0x474ec,0x1001020111000,[.raw 2 0x1f7f57f 21 0x138023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,48841,0x1100120111100,[.raw 2 0x17df55f 10 0x1370224020b06013202]⟩,⟨2,0x186b4,0x1001010200111,[.raw 2 0x1f77fd5 21 0x130020c040f36052c0a2b0a220620021d020f140f]⟩,⟨2,54995,0x1000120111100,[.raw 2 0x1fdf55f 23 0x13702240405360a350a2e052c0a23041d040e020d1411]⟩,⟨2,83473,0x110010201111,[.raw 2 0x35f7f55 10 0x12e0222020306013402]⟩,⟨2,5560,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13402012e020304]⟩,⟨2,46613,0x1100102111100,[.raw 2 0x17df55f 10 0x136020c020206013202]⟩,⟨2,55642,0x110101211000,[.raw 2 0x35ddd7f 21 0xf36052c0a2b0a220620021d020f140f0130020c04]⟩,⟨2,20280,0x100102111000,[.raw 2 0x37df57f 8 0x13602012b020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10154.length) := [(19771,0,0),(38588,0,1),(38036,0,2),(38286,0,3),(38682,0,4),(38534,0,5),(38509,0,6),(38672,0,7),(39161,0,8),(39114,0,9),(38245,0,10),(39290,0,11),(38595,0,12),(19520,1,1),(0x17af6f,1,2),(39017,1,3),(38121,1,4),(38595,1,5),(38751,1,6),(38705,1,7),(38868,1,8),(38983,1,9),(38387,1,10),(38936,1,11),(0x11ab2a,1,12),(13,1,14),(80109,1,24),(0x14c4d6,1,49),(23275,1,52),(59446,1,53),(19997,2,2),(39388,2,3),(38086,2,4),(38581,2,5),(38932,2,6),(38616,2,7),(38518,2,8),(38921,2,9),(38579,2,10),(38932,2,11),(38996,2,12),(0x91e4c,2,16),(0x37824,2,48),(0x20cff6,2,54),(20254,3,3),(38100,3,4),(38654,3,5),(38083,3,6),(38496,3,7),(39199,3,8),(38759,3,9),(38504,3,10),(39553,3,11),(38228,3,12),(0x76aa7,3,34),(19483,4,4),(39039,4,5),(38964,4,6),(38770,4,7),(38400,4,8),(38320,4,9),(39494,4,10),(38339,4,11),(38909,4,12),(0xb7ba0,4,44),(19415,5,5),(38753,5,6),(38802,5,7),(38489,5,8),(38387,5,9),(39072,5,10),(38334,5,11),(38721,5,12),(19590,6,6),(38785,6,7),(38193,6,8),(38636,6,9),(38942,6,10),(38198,6,11),(39196,6,12),(19469,7,7),(38704,7,8),(38497,7,9),(38785,7,10),(38074,7,11),(38312,7,12),(19774,8,8),(39132,8,9),(37913,8,10),(39306,8,11),(38088,8,12),(19718,9,9),(37909,9,10),(39584,9,11),(38948,9,12),(19868,10,10),(37819,10,11),(39033,10,12),(20389,11,11),(39392,11,12),(0x518f5b,12,12),(0x7936d,12,26),(84209,12,29),(0x15d3a6,12,33),(0x2063c9,12,48),(0x11e0b2,12,49),(0x6fa07,13,44),(0x1d13b,14,16),(0x35397,14,29),(0xb3155,14,48),(0x2af46,15,44),(9476,16,16),(42280,16,29),(0x63b04,16,34),(0x246c3,17,34),(0x26219,24,48),(51557,24,54),(0x58761,29,36),(52509,29,44),(0x6be7c,29,48),(71283,29,53),(0x8f32c,29,54),(0x260c4,31,44),(0x3a98e,32,35),(0x18ead2,32,36),(0x18cc9,32,54),(0x1c109e,33,34),(92166,33,35),(0x566f5,33,54),(0x224ed6,34,48),(0x292c8,34,51),(0x31137,34,53),(0x10003d,34,54),(0x67c06,34,55),(0x4b8d02,34,56),(0x122461,35,36),(0x23d58e,35,46),(0x25970,35,53),(0x113e4e,36,36),(18212,36,39),(0x1fcb0,36,42),(0x5efd7f,36,44),(0x2b29ee,36,48),(0x5e020,36,52),(0xf2bc1,36,53),(17843,39,46),(0x3bcec,44,45),(0x248c0f,44,46),(0x126ec8,44,48),(0x21c9f,44,51),(0x39c2b,44,53),(0x1c86fd,44,56),(0x21c4e,46,46),(0xc3e52,46,53),(0xa7da7,48,48),(0x2bad9,48,49),(0xc1b69,48,52),(0x3591f,48,53),(28472,50,53),(0x30808,52,52),(0x23090c,52,56),(0xc2c92,54,55),(56118,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1711,![4,17,6,7,40,-11,-11,0,-6,-3,-20,-8,4]),(448,![10,12,12,27,-20,-11,-14,-9,22,22,-29,40,-3]),(834,![34,-13,-40,-32,11,-3,-5,1,14,11,-12,10,-1]),(610,![2,26,26,-40,-23,-13,25,16,1,23,-30,-27,-8]),(910,![1,1,-9,13,-4,1,-12,11,15,-9,-4,-19,-40])]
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
theorem conclusion : AffineWireTree.Solves t10154 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10154

namespace W113Vega13.C00.N10155
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10155
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10155.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x94f0358f9389afe,0x1001010111200,[.raw 2 0x1f7757f 6 0x13702013802]⟩,⟨2,0x43adfad9e404766,0x11021000011,[.raw 2 0x3d7dff5 10 0x1320201370224020b06]⟩,⟨2,0x565047dbf2a1160,0x11012000011,[.raw 2 0x3d77ff5 12 0x13202013801370136020c08]⟩,⟨2,0x42701282458173a,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013802]⟩,⟨2,0x81cea64681889e4,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201380137013606]⟩,⟨2,0x224ea8723de12b4,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013402]⟩,⟨2,0x59fb212b1e2b9e6,0x110101211000,[.raw 2 0x35ddd7f 21 0xf36052c0a2b0a220620021d020f140f0130020c04]⟩,⟨2,0x5c0eee1a6b6498c,0x1000120111100,[.raw 2 0x1fdf55f 23 0x13702240405360a350a2e052c0a23041d040e020d1411]⟩,⟨2,0x7973d54f68d66c,0x1100120111100,[.raw 2 0x17df55f 10 0x1370224020b06013202]⟩,⟨2,0xac05a87b98edf4,0x110101002011,[.raw 2 0x35ddff5 10 0x1380136012c06013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10155.length) := [(0x7939bdfaf3c74ac,1,17),(0x1a3a0f9834f3c69c,1,26),(0x2d572ce4a50c630,1,33),(0x38acf81dce4f7bc,1,49),(0x13aca8b7e89b484a,1,55),(0x2ff71c246cc47ec,12,18),(0x14ac0c12c6056388,12,19),(0x877d3877f6dfbb4,12,25),(0x2dbb0768c9f3c31c,12,29),(0x93b025cb380b0a0,12,33),(0x241aeb04ab1f6e20,13,35),(0x9dba61ca20c2fc,13,53),(0x42debcbf68dae88,14,14),(0x97f08838f99e0a,14,52),(0xb425bbde5e89ada,14,53),(0x77b57387a99efa8,15,34),(0x283e14d42480872a,15,44),(0x3dc57ed73d18ec,15,53),(0x9f3c2f2f4eac066,15,54),(0x488b7b076e7a38,16,16),(0x86630cc18b38c,16,32),(0xa7ff1db8e041cb8,16,36),(0x1a45f0d484204aa,16,44),(0x2351594b5fa5582,16,46),(0x205be731f3f3f38,17,26),(0x7a577398dde028e,17,51),(0x476526cf5ba728a,17,55),(0xca5c2d90d1f26a,18,52),(0x5e63145716935d8,19,48),(0x3a7bae6c119e7f0,19,51),(0x2a96eed4d173a6bc,22,36),(0xbdb5e864469656c,22,54),(0xfbe6d7be50862c,24,24),(0x24868d3bcf81e834,24,34),(0x2c978b2444a864e,24,48),(0x22ef8d58f3e6f226,25,44),(0xe25ef8f0ebcb554,25,52),(0x59b43715b67d7f6,25,56),(0x16c70b3f23ff251c,26,34),(0xc52ab9e89a7f0e4,26,49),(0x14ac7090a5dfa84c,29,36),(0x53862678da5db94,29,48),(0x50fa02312632b14,29,51),(0x9633b924e12e066,29,52),(0x25a26dbdfc04b344,29,54),(0x37d7caa75c3736,29,55),(0x3fa70c4b5ca12f8,30,44),(0x196c2a4da547a3b8,31,34),(0x1381ada09aaa370,31,44),(0x387d79bd8ec72e0c,32,35),(0x31d01658fad10b6c,32,36),(0x1c1183f9d27bd5fe,32,54),(0x16448cd7e221078,33,33),(0x168bfd385b7714,33,34),(0xca75aee1ada2016,34,54),(0x22dc6179763e7c68,35,35),(0x11acba0853383366,35,43),(0x45680316487c5740,35,46),(0x108984a5b5a75e6,36,40),(0x287383f9732e650,36,42),(0x2de58c67e8d8dd4,36,53),(0xc0475d32bc736aa,36,56),(0x18d4f85e9ad0b5cc,43,46),(0x1218c59154f86bfc,43,53),(0x1836db47686dee0b,44,44),(0x1391bd80c21010da,44,45),(0x5e83ba1eefa2495f,44,46),(0x47da27837d7aa22,44,53),(0x1d34ec95906b0a71,44,54),(0x6c8f8e73b89f798,46,46),(0x2a020bfe4b2d5213,46,53),(0x58b520186addcb0f,46,56),(0x28c36a73ee95282,47,56),(0x16c4233dd1da54dc,48,48),(0x23c9a7065c61dc07,48,51),(0x1c7845b8f26efb33,48,52),(0x89d276e34358391,48,53),(0x584b5f3c6f1d5c5,49,51),(0x97882d79b0b91d7,49,54),(0x1072ce6bcb9e5dc1,50,53),(0xc4fa8376e3747ff,51,51),(0x9448aea11635096,53,53)]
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
theorem conclusion : AffineWireTree.Solves t10155 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10155

namespace W113Vega13.C00.N10156
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10156
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10156.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x50f14977bd09bd098,0x11021000011,[.raw 2 0x3d7dff5 10 0x1320201330224020206]⟩,⟨2,0x713980cf05f8c4254,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020136020204]⟩,⟨2,0x3cc0fe838f03170e2,0x110201000011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x4a4d14a7d56a78d42,0x110101000012,[.raw 2 0x35ddff7 8 0x13702012d020204]⟩,⟨2,0x5feeab13757000d78,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0x6ae7a7adc78f3704,0x1001010111102,[.raw 2 0x1f7755f 8 0x12d020204013702]⟩,⟨2,0xf9bba6193c6b8dc8,0x1210111100,[.raw 2 0x3f7755f 19 0x5350530022102200418020d0a0d0137020c04]⟩,⟨2,0x102e7ebe440eb12bc,0x100102111100,[.raw 2 0x37df55f 8 0x136020204012b02]⟩,⟨2,0x46ade7f2acd388e8,0x11010200011,[.raw 2 0x3d77ff5 12 0x1320222040136020c020206]⟩,⟨2,0xfbd340715d51fc58,0x1001210101100,[.raw 2 0x1f7775f 12 0x135020c0202060137020404]⟩,⟨2,0x35b281af6f3c2c3f8,0x110101211000,[.raw 2 0x35ddd7f 27 0x537283605340532232c01290a231a20021d040f4b150130020c04]⟩,⟨2,0xb75526081b5e301c,0x100102111000,[.raw 2 0x37df57f 8 0x13602012b020204]⟩,⟨2,0x9c3eed3c15330d8c,0x11010200111,[.raw 2 0x3d77fd5 10 0x130020a040136020c04]⟩,⟨2,0x6b13144582fb9650,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020134020304]⟩,⟨2,0x107520181982ea3dc,0x110201010011,[.raw 2 0x35fddf5 12 0x1370204040135020c020206]⟩,⟨2,0x1657ad4ca9f12ab8,0x1100102111000,[.raw 2 0x17df57f 10 0x136020c040132020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10156.length) := [(0x1400c6f5e4b4fa3538,12,33),(0x3bf70aee7fadc9af0,13,14),(0x3e4810a6d052e900,13,18),(0xc5bfd6c328d0e8,13,40),(0x59979ae622d821170,13,44),(0x4759621ede11d8624,13,49),(0x1899cbc0921ef98c8,13,51),(0x660d149669902e80,14,19),(0xc94e670deaa9f3368,14,24),(0x40a596052cf15ef88,14,25),(0x5249a0787f8e9334c,14,47),(0x452835d71c2fdb450,14,51),(0x9df2adef6130cafc,14,54),(0x3cec5f04329495688,15,15),(0x158ec599ab868a070c,15,44),(0x727d5f4a57e818f7c,15,53),(0x69074b8f299bbab70,15,55),(0x1d18205d41a44dcd8,17,26),(0x9166035c49ccb1d9c,17,51),(0x11bf5a034df507708,19,48),(0x8d5fe9b5ff9af93e,21,55),(0x101103785edcb8a4c0,22,36),(0xdebcab8605970f284,22,46),(0xd650b49e905064c0c,22,54),(0x2fc1626f1e397b290,23,35),(0xbb81f2c0479a57ea4,24,51),(0xcfbbc50cf0822d890,24,52),(0xf3f57927fa38efa70,24,53),(0x2f1d3ee10515ba128,25,29),(0x103c3d8c7bc7ff5b8,25,32),(0x2c530b1acce33fae8,25,34),(0xc7f1607d481154718,25,35),(0x15d2c85bded7ef4e68,25,44),(0x68b28ab7d5c77c5d8,25,52),(0x134d005422dc1237d0,26,34),(0x2b9111639c63c7048,26,35),(0x8d75a4b8211c2926e,26,51),(0x9313fb7e773af3214,27,55),(0x1ec48490b4e35a678,28,46),(0x5d6103c6065cf2860,29,36),(0x53ba4d7737b38c95c,29,46),(0x3da9c9b8b8e868f50,29,51),(0x2406efa5a5144a6d10,29,54),(0x8623d6a35ef2e278c,29,55),(0xdf601b05dd2242d28,30,35),(0xa1a5880e3999d2428,31,44),(0x31be1208651db4b38,32,32),(0x1800e5015c3c7e6318,32,36),(0x46ea891aa691037fc,32,46),(0xd3af1212c0f2c0700,32,54),(0x29b3ed8e58d33fae0,33,33),(0x1cd371a20ca1eb7100,33,35),(0x7e47a4db905b2a166,33,55),(0x118fdf42464a7a5dc,35,40),(0x77bd77f313d30f64,36,38),(0xff967bc00431281a,38,46),(0x199ce8b0fb6afd1f,38,51),(0x6abab3ef5fe4ad90,38,52),(0xae16c3085e0f4062,38,53),(0x4b0d85bf1ce7c127,38,55),(0x313a6db4549ef70c,39,46),(0x1a24b7a4bcdcc62,41,55),(0x4ff845e1cae1f4fc,42,46),(0x1ebf71e538fd4f342,44,44),(0x24a83227fd13434d6,48,48),(0xc6144816c67cf49c6,50,50),(0x78c007b6386420fba,51,51),(0x69d7e7c769a158420,52,52)]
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
theorem conclusion : AffineWireTree.Solves t10156 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10156

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve10156 : AffineWireTree.Solves t10156 goal := N10156.conclusion
theorem solve10155 : AffineWireTree.Solves t10155 goal := N10155.conclusion
theorem solve10154 : AffineWireTree.Solves t10154 goal := N10154.conclusion
theorem solve10153 : AffineWireTree.Solves t10153 goal := AffineWireTree.combine t10153 l10153 goal solve10154 solve10155
theorem solve10152 : AffineWireTree.Solves t10152 goal := AffineWireTree.combine t10152 l10152 goal solve10153 solve10156
theorem solve10151 : AffineWireTree.Solves t10151 goal := N10151.conclusion
theorem solve10150 : AffineWireTree.Solves t10150 goal := N10150.conclusion
theorem solve10149 : AffineWireTree.Solves t10149 goal := AffineWireTree.combine t10149 l10149 goal solve10150 solve10151
theorem solve10148 : AffineWireTree.Solves t10148 goal := N10148.conclusion
theorem solve10147 : AffineWireTree.Solves t10147 goal := N10147.conclusion
theorem solve10146 : AffineWireTree.Solves t10146 goal := N10146.conclusion
theorem solve10145 : AffineWireTree.Solves t10145 goal := AffineWireTree.combine t10145 l10145 goal solve10146 solve10147
theorem solve10144 : AffineWireTree.Solves t10144 goal := AffineWireTree.combine t10144 l10144 goal solve10145 solve10148
theorem solve10143 : AffineWireTree.Solves t10143 goal := AffineWireTree.combine t10143 l10143 goal solve10144 solve10149
theorem solve10142 : AffineWireTree.Solves t10142 goal := N10142.conclusion
theorem solve10141 : AffineWireTree.Solves t10141 goal := N10141.conclusion
theorem solve10140 : AffineWireTree.Solves t10140 goal := N10140.conclusion
theorem solve10139 : AffineWireTree.Solves t10139 goal := AffineWireTree.combine t10139 l10139 goal solve10140 solve10141
theorem solve10138 : AffineWireTree.Solves t10138 goal := AffineWireTree.combine t10138 l10138 goal solve10139 solve10142
theorem solve10137 : AffineWireTree.Solves t10137 goal := N10137.conclusion
theorem solve10136 : AffineWireTree.Solves t10136 goal := N10136.conclusion
theorem solve10135 : AffineWireTree.Solves t10135 goal := AffineWireTree.combine t10135 l10135 goal solve10136 solve10137
theorem solve10134 : AffineWireTree.Solves t10134 goal := N10134.conclusion
theorem solve10133 : AffineWireTree.Solves t10133 goal := N10133.conclusion
theorem solve10132 : AffineWireTree.Solves t10132 goal := N10132.conclusion
theorem solve10131 : AffineWireTree.Solves t10131 goal := AffineWireTree.combine t10131 l10131 goal solve10132 solve10133
theorem solve10130 : AffineWireTree.Solves t10130 goal := AffineWireTree.combine t10130 l10130 goal solve10131 solve10134
theorem solve10129 : AffineWireTree.Solves t10129 goal := AffineWireTree.combine t10129 l10129 goal solve10130 solve10135
theorem solve10128 : AffineWireTree.Solves t10128 goal := AffineWireTree.combine t10128 l10128 goal solve10129 solve10138
theorem solve10127 : AffineWireTree.Solves t10127 goal := AffineWireTree.combine t10127 l10127 goal solve10128 solve10143
theorem solve10126 : AffineWireTree.Solves t10126 goal := AffineWireTree.combine t10126 l10126 goal solve10127 solve10152
theorem solve10125 : AffineWireTree.Solves t10125 goal := N10125.conclusion
theorem solve10124 : AffineWireTree.Solves t10124 goal := N10124.conclusion
theorem solve10123 : AffineWireTree.Solves t10123 goal := N10123.conclusion
theorem solve10122 : AffineWireTree.Solves t10122 goal := N10122.conclusion
theorem solve10121 : AffineWireTree.Solves t10121 goal := N10121.conclusion
theorem solve10120 : AffineWireTree.Solves t10120 goal := N10120.conclusion
theorem solve10119 : AffineWireTree.Solves t10119 goal := AffineWireTree.combine t10119 l10119 goal solve10120 solve10121
theorem solve10118 : AffineWireTree.Solves t10118 goal := AffineWireTree.combine t10118 l10118 goal solve10119 solve10122
theorem solve10117 : AffineWireTree.Solves t10117 goal := N10117.conclusion
theorem solve10116 : AffineWireTree.Solves t10116 goal := AffineWireTree.combine t10116 l10116 goal solve10117 solve10118
theorem solve10115 : AffineWireTree.Solves t10115 goal := AffineWireTree.combine t10115 l10115 goal solve10116 solve10123
theorem solve10114 : AffineWireTree.Solves t10114 goal := AffineWireTree.combine t10114 l10114 goal solve10115 solve10124
theorem solve10113 : AffineWireTree.Solves t10113 goal := N10113.conclusion
theorem solve10112 : AffineWireTree.Solves t10112 goal := AffineWireTree.combine t10112 l10112 goal solve10113 solve10114
theorem solve10111 : AffineWireTree.Solves t10111 goal := N10111.conclusion
theorem solve10110 : AffineWireTree.Solves t10110 goal := AffineWireTree.combine t10110 l10110 goal solve10111 solve10112
theorem solve10109 : AffineWireTree.Solves t10109 goal := N10109.conclusion
theorem solve10108 : AffineWireTree.Solves t10108 goal := N10108.conclusion
theorem solve10107 : AffineWireTree.Solves t10107 goal := AffineWireTree.combine t10107 l10107 goal solve10108 solve10109
theorem solve10106 : AffineWireTree.Solves t10106 goal := N10106.conclusion
theorem solve10105 : AffineWireTree.Solves t10105 goal := AffineWireTree.combine t10105 l10105 goal solve10106 solve10107
theorem solve10104 : AffineWireTree.Solves t10104 goal := AffineWireTree.combine t10104 l10104 goal solve10105 solve10110
theorem solve10103 : AffineWireTree.Solves t10103 goal := AffineWireTree.combine t10103 l10103 goal solve10104 solve10125
theorem solve10102 : AffineWireTree.Solves t10102 goal := N10102.conclusion
theorem solve10101 : AffineWireTree.Solves t10101 goal := AffineWireTree.combine t10101 l10101 goal solve10102 solve10103
theorem solve10100 : AffineWireTree.Solves t10100 goal := N10100.conclusion
theorem solve10099 : AffineWireTree.Solves t10099 goal := N10099.conclusion
theorem solve10098 : AffineWireTree.Solves t10098 goal := AffineWireTree.combine t10098 l10098 goal solve10099 solve10100
theorem solve10097 : AffineWireTree.Solves t10097 goal := N10097.conclusion
theorem solve10096 : AffineWireTree.Solves t10096 goal := N10096.conclusion
theorem solve10095 : AffineWireTree.Solves t10095 goal := AffineWireTree.combine t10095 l10095 goal solve10096 solve10097
theorem solve10094 : AffineWireTree.Solves t10094 goal := AffineWireTree.combine t10094 l10094 goal solve10095 solve10098
theorem solve10093 : AffineWireTree.Solves t10093 goal := N10093.conclusion
theorem solve10092 : AffineWireTree.Solves t10092 goal := N10092.conclusion
theorem solve10091 : AffineWireTree.Solves t10091 goal := N10091.conclusion
theorem solve10090 : AffineWireTree.Solves t10090 goal := AffineWireTree.combine t10090 l10090 goal solve10091 solve10092
theorem solve10089 : AffineWireTree.Solves t10089 goal := AffineWireTree.combine t10089 l10089 goal solve10090 solve10093
theorem solve10088 : AffineWireTree.Solves t10088 goal := AffineWireTree.combine t10088 l10088 goal solve10089 solve10094
theorem solve10087 : AffineWireTree.Solves t10087 goal := AffineWireTree.combine t10087 l10087 goal solve10088 solve10101
theorem solve10086 : AffineWireTree.Solves t10086 goal := AffineWireTree.combine t10086 l10086 goal solve10087 solve10126
theorem solve10085 : AffineWireTree.Solves t10085 goal := N10085.conclusion
theorem solve10084 : AffineWireTree.Solves t10084 goal := N10084.conclusion
theorem solve10083 : AffineWireTree.Solves t10083 goal := N10083.conclusion
theorem solve10082 : AffineWireTree.Solves t10082 goal := AffineWireTree.combine t10082 l10082 goal solve10083 solve10084
theorem solve10081 : AffineWireTree.Solves t10081 goal := N10081.conclusion
theorem solve10080 : AffineWireTree.Solves t10080 goal := N10080.conclusion
theorem solve10079 : AffineWireTree.Solves t10079 goal := N10079.conclusion
theorem solve10078 : AffineWireTree.Solves t10078 goal := AffineWireTree.combine t10078 l10078 goal solve10079 solve10080
theorem solve10077 : AffineWireTree.Solves t10077 goal := AffineWireTree.combine t10077 l10077 goal solve10078 solve10081
theorem solve10076 : AffineWireTree.Solves t10076 goal := N10076.conclusion
theorem solve10075 : AffineWireTree.Solves t10075 goal := AffineWireTree.combine t10075 l10075 goal solve10076 solve10077
theorem solve10074 : AffineWireTree.Solves t10074 goal := AffineWireTree.combine t10074 l10074 goal solve10075 solve10082
theorem solve10073 : AffineWireTree.Solves t10073 goal := AffineWireTree.combine t10073 l10073 goal solve10074 solve10085
theorem solve10072 : AffineWireTree.Solves t10072 goal := N10072.conclusion
theorem solve10071 : AffineWireTree.Solves t10071 goal := N10071.conclusion
theorem solve10070 : AffineWireTree.Solves t10070 goal := N10070.conclusion
theorem solve10069 : AffineWireTree.Solves t10069 goal := N10069.conclusion
theorem solve10068 : AffineWireTree.Solves t10068 goal := AffineWireTree.combine t10068 l10068 goal solve10069 solve10070
theorem solve10067 : AffineWireTree.Solves t10067 goal := AffineWireTree.combine t10067 l10067 goal solve10068 solve10071
theorem solve10066 : AffineWireTree.Solves t10066 goal := N10066.conclusion
theorem solve10065 : AffineWireTree.Solves t10065 goal := N10065.conclusion
theorem solve10064 : AffineWireTree.Solves t10064 goal := AffineWireTree.combine t10064 l10064 goal solve10065 solve10066
theorem solve10063 : AffineWireTree.Solves t10063 goal := AffineWireTree.combine t10063 l10063 goal solve10064 solve10067
theorem solve10062 : AffineWireTree.Solves t10062 goal := AffineWireTree.combine t10062 l10062 goal solve10063 solve10072
theorem solve10061 : AffineWireTree.Solves t10061 goal := AffineWireTree.combine t10061 l10061 goal solve10062 solve10073
theorem solve10060 : AffineWireTree.Solves t10060 goal := N10060.conclusion
theorem solve10059 : AffineWireTree.Solves t10059 goal := N10059.conclusion
theorem solve10058 : AffineWireTree.Solves t10058 goal := AffineWireTree.combine t10058 l10058 goal solve10059 solve10060
theorem solve10057 : AffineWireTree.Solves t10057 goal := N10057.conclusion
theorem solve10056 : AffineWireTree.Solves t10056 goal := N10056.conclusion
theorem solve10055 : AffineWireTree.Solves t10055 goal := N10055.conclusion
theorem solve10054 : AffineWireTree.Solves t10054 goal := AffineWireTree.combine t10054 l10054 goal solve10055 solve10056
theorem solve10053 : AffineWireTree.Solves t10053 goal := AffineWireTree.combine t10053 l10053 goal solve10054 solve10057
theorem solve10052 : AffineWireTree.Solves t10052 goal := N10052.conclusion
theorem solve10051 : AffineWireTree.Solves t10051 goal := AffineWireTree.combine t10051 l10051 goal solve10052 solve10053
theorem solve10050 : AffineWireTree.Solves t10050 goal := AffineWireTree.combine t10050 l10050 goal solve10051 solve10058
theorem solve10049 : AffineWireTree.Solves t10049 goal := AffineWireTree.combine t10049 l10049 goal solve10050 solve10061
theorem solve10048 : AffineWireTree.Solves t10048 goal := AffineWireTree.combine t10048 l10048 goal solve10049 solve10086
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
    have v9881 : Valid t9881 x := by
      refine push_valid 38 t9703 ⟨negLinear l9703, true⟩ x v9703 ?_
      change 0 < evalLinear (negLinear l9703) x
      rw [evalLinear_neg, e9703]
      exact neg_pos.mpr (hneg 3270 (by decide))
    have e9881 : evalLinear l9881 x = signedMass w 6460 := eval_mask w 6460 l9881 (by decide +kernel)
    have v10047 : Valid t10047 x := by
      refine push_valid 38 t9881 ⟨negLinear l9881, true⟩ x v9881 ?_
      change 0 < evalLinear (negLinear l9881) x
      rw [evalLinear_neg, e9881]
      exact neg_pos.mpr (hneg 6460 (by decide))
    have e10047 : evalLinear l10047 x = signedMass w 6840 := eval_mask w 6840 l10047 (by decide +kernel)
    have v10048 : Valid t10048 x := by
      refine push_valid 38 t10047 ⟨l10047, false⟩ x v10047 ?_
      change 0 ≤ evalLinear l10047 x
      rw [e10047]
      exact hpos 6840 (by decide)
    exact solve10048 x (fun j => hw.nonneg _) (weights_mass w hw) v10048
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1.H1 := W113Vega13.PhysicalCase.solution
