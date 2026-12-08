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
def t10157 := AffineClosure.negative t10047 l10047
def l10157 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t10299 := AffineClosure.negative t10157 l10157
def l10299 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,-1,-1]
def t10300 := AffineClosure.positive t10299 l10299
def l10300 : Linear 13 := ![-1,1,-1,-1,-1,-1,1,1,-1,1,1,1,-1]
def t10301 := AffineClosure.positive t10300 l10300
def l10301 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,-1]
def t10302 := AffineClosure.positive t10301 l10301
def l10302 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t10303 := AffineClosure.positive t10302 l10302
def l10303 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t10304 := AffineClosure.positive t10303 l10303
def l10304 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t10305 := AffineClosure.positive t10304 l10304
def l10305 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t10306 := AffineClosure.positive t10305 l10305
def t10307 := AffineClosure.negative t10305 l10305
def l10307 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t10308 := AffineClosure.positive t10307 l10307
def t10309 := AffineClosure.negative t10307 l10307
def l10309 : Linear 13 := ![1,1,-1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t10310 := AffineClosure.positive t10309 l10309
def t10311 := AffineClosure.negative t10309 l10309
def l10311 : Linear 13 := ![-1,1,-1,-1,1,-1,1,-1,1,-1,1,1,1]
def t10312 := AffineClosure.positive t10311 l10311
def t10313 := AffineClosure.negative t10311 l10311
def t10314 := AffineClosure.negative t10304 l10304
def t10315 := AffineClosure.negative t10303 l10303
def t10316 := AffineClosure.negative t10302 l10302
def t10317 := AffineClosure.negative t10301 l10301
def l10317 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t10318 := AffineClosure.positive t10317 l10317
def t10319 := AffineClosure.negative t10317 l10317
def t10320 := AffineClosure.negative t10300 l10300
def l10320 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t10321 := AffineClosure.positive t10320 l10320
def l10321 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t10322 := AffineClosure.positive t10321 l10321
def l10322 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t10323 := AffineClosure.positive t10322 l10322
def l10323 : Linear 13 := ![1,-1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t10324 := AffineClosure.positive t10323 l10323
def l10324 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t10325 := AffineClosure.positive t10324 l10324
def t10326 := AffineClosure.negative t10324 l10324
def l10326 : Linear 13 := ![1,-1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t10327 := AffineClosure.positive t10326 l10326
def l10327 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,-1,1,1,-1]
def t10328 := AffineClosure.positive t10327 l10327
def l10328 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t10329 := AffineClosure.positive t10328 l10328
def t10330 := AffineClosure.negative t10328 l10328
def t10331 := AffineClosure.negative t10327 l10327
def t10332 := AffineClosure.negative t10326 l10326
def t10333 := AffineClosure.negative t10323 l10323
def l10333 : Linear 13 := ![1,1,-1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t10334 := AffineClosure.positive t10333 l10333
def l10334 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,1,1]
def t10335 := AffineClosure.positive t10334 l10334
def t10336 := AffineClosure.negative t10334 l10334
def l10336 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,1,1]
def t10337 := AffineClosure.positive t10336 l10336
def l10337 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t10338 := AffineClosure.positive t10337 l10337
def t10339 := AffineClosure.negative t10337 l10337
def l10339 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,-1]
def t10340 := AffineClosure.positive t10339 l10339
def t10341 := AffineClosure.negative t10339 l10339
def t10342 := AffineClosure.negative t10336 l10336
def t10343 := AffineClosure.negative t10333 l10333
def l10343 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,1]
def t10344 := AffineClosure.positive t10343 l10343
def t10345 := AffineClosure.negative t10343 l10343
def t10346 := AffineClosure.negative t10322 l10322
def t10347 := AffineClosure.negative t10321 l10321
def l10347 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t10348 := AffineClosure.positive t10347 l10347
def l10348 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,1,-1]
def t10349 := AffineClosure.positive t10348 l10348
def t10350 := AffineClosure.negative t10348 l10348
def t10351 := AffineClosure.negative t10347 l10347
def l10351 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t10352 := AffineClosure.positive t10351 l10351
def l10352 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,-1,1]
def t10353 := AffineClosure.positive t10352 l10352
def l10353 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,1]
def t10354 := AffineClosure.positive t10353 l10353
def l10354 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t10355 := AffineClosure.positive t10354 l10354
def l10355 : Linear 13 := ![-1,1,1,1,1,-1,-1,1,1,-1,1,-1,-1]
def t10356 := AffineClosure.positive t10355 l10355
def l10356 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t10357 := AffineClosure.positive t10356 l10356
def l10357 : Linear 13 := ![1,1,-1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t10358 := AffineClosure.positive t10357 l10357
def l10358 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t10359 := AffineClosure.positive t10358 l10358
def t10360 := AffineClosure.negative t10358 l10358
def t10361 := AffineClosure.negative t10357 l10357
def t10362 := AffineClosure.negative t10356 l10356
def t10363 := AffineClosure.negative t10355 l10355
def t10364 := AffineClosure.negative t10354 l10354
def l10364 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t10365 := AffineClosure.positive t10364 l10364
def t10366 := AffineClosure.negative t10364 l10364
def t10367 := AffineClosure.negative t10353 l10353
def t10368 := AffineClosure.negative t10352 l10352
def t10369 := AffineClosure.negative t10351 l10351
def t10370 := AffineClosure.negative t10320 l10320
def l10370 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t10371 := AffineClosure.positive t10370 l10370
def l10371 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t10372 := AffineClosure.positive t10371 l10371
def l10372 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,1]
def t10373 := AffineClosure.positive t10372 l10372
def l10373 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t10374 := AffineClosure.positive t10373 l10373
def l10374 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,-1,1,1,1,1]
def t10375 := AffineClosure.positive t10374 l10374
def t10376 := AffineClosure.negative t10374 l10374
def t10377 := AffineClosure.negative t10373 l10373
def l10377 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,-1,-1,1]
def t10378 := AffineClosure.positive t10377 l10377
def t10379 := AffineClosure.negative t10377 l10377
def t10380 := AffineClosure.negative t10372 l10372
def l10380 : Linear 13 := ![1,1,-1,-1,1,1,-1,1,-1,-1,-1,-1,1]
def t10381 := AffineClosure.positive t10380 l10380
def l10381 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t10382 := AffineClosure.positive t10381 l10381
def t10383 := AffineClosure.negative t10381 l10381
def t10384 := AffineClosure.negative t10380 l10380
def l10384 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,-1]
def t10385 := AffineClosure.positive t10384 l10384
def t10386 := AffineClosure.negative t10384 l10384
def l10386 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t10387 := AffineClosure.positive t10386 l10386
def l10387 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,-1,-1]
def t10388 := AffineClosure.positive t10387 l10387
def t10389 := AffineClosure.negative t10387 l10387
def l10389 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,-1,1,1,1,1]
def t10390 := AffineClosure.positive t10389 l10389
def l10390 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t10391 := AffineClosure.positive t10390 l10390
def t10392 := AffineClosure.negative t10390 l10390
def t10393 := AffineClosure.negative t10389 l10389
def t10394 := AffineClosure.negative t10386 l10386
def t10395 := AffineClosure.negative t10371 l10371
def l10395 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t10396 := AffineClosure.positive t10395 l10395
def t10397 := AffineClosure.negative t10395 l10395
def t10398 := AffineClosure.negative t10370 l10370
def l10398 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t10399 := AffineClosure.positive t10398 l10398
def l10399 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t10400 := AffineClosure.positive t10399 l10399
def t10401 := AffineClosure.negative t10399 l10399
def l10401 : Linear 13 := ![1,1,-1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t10402 := AffineClosure.positive t10401 l10401
def t10403 := AffineClosure.negative t10401 l10401
def l10403 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t10404 := AffineClosure.positive t10403 l10403
def l10404 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,-1]
def t10405 := AffineClosure.positive t10404 l10404
def l10405 : Linear 13 := ![-1,1,-1,-1,1,-1,1,-1,-1,1,1,-1,-1]
def t10406 := AffineClosure.positive t10405 l10405
def t10407 := AffineClosure.negative t10405 l10405
def l10407 : Linear 13 := ![1,-1,-1,-1,-1,-1,1,1,-1,1,1,1,-1]
def t10408 := AffineClosure.positive t10407 l10407
def t10409 := AffineClosure.negative t10407 l10407
def t10410 := AffineClosure.negative t10404 l10404
def t10411 := AffineClosure.negative t10403 l10403
def t10412 := AffineClosure.negative t10398 l10398
def l10412 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t10413 := AffineClosure.positive t10412 l10412
def t10414 := AffineClosure.negative t10412 l10412
def t10415 := AffineClosure.negative t10299 l10299
def l10415 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t10416 := AffineClosure.positive t10415 l10415
def l10416 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t10417 := AffineClosure.positive t10416 l10416
def l10417 : Linear 13 := ![-1,1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t10418 := AffineClosure.positive t10417 l10417
def l10418 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t10419 := AffineClosure.positive t10418 l10418
def t10420 := AffineClosure.negative t10418 l10418
def l10420 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t10421 := AffineClosure.positive t10420 l10420
def t10422 := AffineClosure.negative t10420 l10420
def t10423 := AffineClosure.negative t10417 l10417
def t10424 := AffineClosure.negative t10416 l10416
def l10424 : Linear 13 := ![1,-1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t10425 := AffineClosure.positive t10424 l10424
def l10425 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t10426 := AffineClosure.positive t10425 l10425
def t10427 := AffineClosure.negative t10425 l10425
def t10428 := AffineClosure.negative t10424 l10424
def t10429 := AffineClosure.negative t10415 l10415
end W113Vega13.C00

namespace W113Vega13.C00.N10306
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10306
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10306.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x4058fa9142554cbe1e9b8,0x2110010000111,[.raw 2 0x35f7fd5 8 0x13b020134020304]⟩,⟨2,0xb18264c37e097c7f3b0c8,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020134020304]⟩,⟨2,0xdd293bb0304603262280,0x110210001111,[.raw 2 0x35f7f55 12 0x1390224020b020308013402]⟩,⟨2,0x7ccc4733a5d3a648469e8,0x1120010000111,[.raw 2 0x17f7fd5 23 0x13b023c371e3619350534053201270a170c120a033c13]⟩,⟨2,0x54db2db348c71d0b99c90,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x306816421fd3d00e7566,0x1001010211001,[.raw 2 0x1f77d7d 23 0x12d02053b143614331e2414231e22022008110a011913]⟩,⟨2,0x868aa6923bc30d0e659a0,0x21011000011,[.raw 2 0x3f75ff5 10 0x132020137020c020b06]⟩,⟨2,0x118d3345f5698a391c8dc,0x12010001111,[.raw 2 0x3df7f55 10 0x1390203040134020b04]⟩,⟨2,0xa5110e922d7a8a646dd6,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020137020b04]⟩,⟨2,0x5d1fe3c61f6dafff32f30,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x1b1cebe19169df5bc2ee2,0x1021010001011,[.raw 2 0x1f77f75 19 0x12c02053b0a340530052e0620021d020f0f0f]⟩,⟨2,0x43b8e180a955db6b2427e,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020b04012d02]⟩,⟨2,0x27c81670e5a51062cf8a6,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10306.length) := [(0x195276dc47c73a7381edec,1,17),(0x180a88538c1145414ef954,1,32),(0xf3395a0d18572ca5110,3,40),(0x36a3675d280879ef68cdc,13,33),(0x547d4f9f740a7e09d4be,13,55),(0x160539ce640018dd10f7c,14,59),(0x13e70b041c6b529bd2260,15,44),(0x2e87e5b893b78a406a170,15,55),(0x25b058bf74486b12b6fb2,15,59),(0x37c09f58835bf62fd8f60,16,17),(0xe5606867392284e5cbddc,16,26),(0x1317643fd533945ea2a90,16,32),(0x5fea2d83a7713e9444230,16,33),(0x2d4183d4162e94846ea4a,16,58),(0xd69c55b30534d5a691dc,16,59),(0x2953340590a6750df6390,17,17),(0x6a3a45df078b570a8be24,17,19),(0x82a51292c60c4a96613c0,17,52),(0x1565e2bde6ccfb1bf82722,17,54),(0x403a09cf0e3e806e353a4,18,29),(0xf2086f4a9f2310484afe,18,49),(0xba884b67e1c0644dcff2c,18,53),(0x78d90340b6ff841aafc54,19,51),(0x349b7e7d7f1077c4f8f2e,19,52),(0x1273898866b236cf74ecd8,20,59),(0xa87a33078885a48080f12,21,54),(0xc90869cc6e40adaf26e8,22,36),(0x2a6c06d86691f960095ef8,22,54),(0xe378f342669645e26010,23,36),(0x11573f6d79a3c1a8203acc,23,44),(0xa2b1be4f82719a2c93a54,24,48),(0x181361abd91035a40b713c,24,51),(0x1c7a4a891fe969ae3db342,24,57),(0x6bfe145f1766ec8c3d7e6,24,59),(0x994a3e0c5b7caa2cae374,25,26),(0xf618dd6c2935371b4a9ac,25,35),(0x1856ca00d73e73058ad078,25,44),(0xc43c671a6aa0371fffea4,25,49),(0x5b48c78db8c856c9847ac,25,55),(0xd248350aaf79bec516d70,26,35),(0x1e9bdc4c4d7a4ea64804dc,26,55),(0xee2c1a10851aba6758ffa,26,59),(0x60b1bfeb15d9fc0beed90,27,48),(0x1acd3ed4d28b4239e72ac8,27,54),(0x47888401e41e097f8a3d2,27,59),(0x31ff620778c9053237110,29,29),(0x3c469c18fed47c23555c,29,33),(0x83c3f6cc077cb801fd19a,29,46),(0x1064a21bf99c927f60e638,29,48),(0x3f8974b07e61de5c02a40,29,51),(0x75d01433e412ce9828ba4,29,59),(0x12ba1e976e65c13bdc3cc,30,55),(0x2329dd4275df17e5a6892,31,44),(0x69fc1a695dab8f31a2e32,31,53),(0x1629eefde7c1e76fd517a4,31,55),(0x164026e266c120ba2956f0,32,34),(0x10bcdf4c7bb6081ec60b0a,32,54),(0x119c64ee8f3fe539c0fdca,32,55),(0xcae22e514be88d6d618ee,33,53),(0x1a62f63024eb1f65aa8880,33,59),(0x14258d8a5bbb4723078c2,34,38),(0x40ecd36977c6df0696928,34,40),(0x617e6707c8aa9467edd58,36,39),(0x84bfd497cabab0a8dd58c,36,40),(0x3ad599cf3991f41541060,36,42),(0x3f21912ff6f31025bea3,38,48),(0x30f798996f480c3d8cc2,38,54),(0xa20cc313fe36166ca392,38,55),(0xc7ec0c9b46c6a4d63b2b,40,44),(0xda59a7f8d67d5670aca2,40,53),(0x17d1580fb97afea605490,41,48),(0x250a4a99cc2c6efff88db,41,53),(0x2d18a22657646f9c69db,42,48),(0x254daf7702a3fdefa5249,42,59),(0xc920a68af7a655bbe7e3,44,45),(0x2d3c823a32cc5bb1030142,47,51),(0x1c1f85d3071a4cea22dfb1,48,54),(0x41a40bbb424fc935f70d9,57,57),(0x315baba6759196582c2f52,59,59)]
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
theorem conclusion : AffineWireTree.Solves t10306 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10306

namespace W113Vega13.C00.N10308
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10308
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10308.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x517e7,0x21011000011,[.raw 2 0x3f75ff5 10 0x132020137020c020b06]⟩,⟨2,67932,0x121011000011,[.raw 2 0x3775ff5 27 0xa3919360532142e052d052c0a240a22021d081228150137020c04]⟩,⟨2,22577,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13802013b020b04]⟩,⟨2,50500,0x1001210111000,[.raw 2 0x1f7757f 29 0xa3c053b283605341431192d052c32240e180212040f3c170133020b04]⟩,⟨2,12492,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013402]⟩,⟨2,12086,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013b02]⟩,⟨2,0x22d83,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020b04012d02]⟩,⟨2,93876,0x10010201111,[.raw 2 0x3df7f55 21 0x1370130012e012c022402230203020f0134020b04]⟩,⟨2,23229,0x10210001111,[.raw 2 0x3df7f55 12 0x13902240203060134020b04]⟩,⟨2,65152,0x110210001111,[.raw 2 0x35f7f55 12 0x1390224020b020308013402]⟩,⟨2,22402,0x1020100111100,[.raw 2 0x1fdf55f 27 0x137020c040a3919360532142e052d052c0a240a22021d08122815]⟩,⟨2,0x25690,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10308.length) := [(4303,0,0),(9015,0,1),(8659,0,2),(8816,0,3),(9011,0,4),(8611,0,5),(8809,0,6),(8396,0,7),(8573,0,8),(9001,0,9),(8562,0,10),(8707,0,11),(8554,0,12),(3687,1,1),(8928,1,2),(8315,1,3),(7602,1,4),(9222,1,5),(8318,1,6),(9845,1,7),(9348,1,8),(7604,1,9),(9185,1,10),(8706,1,11),(9377,1,12),(4328,2,2),(8767,2,3),(8912,2,4),(8610,2,5),(8778,2,6),(8507,2,7),(8581,2,8),(8893,2,9),(8619,2,10),(8690,2,11),(8577,2,12),(0x1830cc,2,60),(4299,3,3),(8367,3,4),(8850,3,5),(8586,3,6),(9060,3,7),(8892,3,8),(8348,3,9),(8850,3,10),(8707,3,11),(8914,3,12),(0x29f507,3,34),(0x1d63e,3,60),(3869,4,4),(9108,4,5),(8376,4,6),(9699,4,7),(9221,4,8),(7761,4,9),(9139,4,10),(8721,4,11),(9261,4,12),(0x5c851,4,44),(4250,5,5),(8854,5,6),(8303,5,7),(8456,5,8),(9140,5,9),(8533,5,10),(8707,5,11),(8453,5,12),(4303,6,6),(9019,6,7),(8890,6,8),(8376,6,9),(8867,6,10),(8723,6,11),(8901,6,12),(3847,7,7),(8169,7,8),(9711,7,9),(8262,7,10),(8694,7,11),(8152,7,12),(0xba5c6,7,44),(4199,8,8),(9228,8,9),(8473,8,10),(8700,8,11),(8408,8,12),(3900,9,9),(9099,9,10),(8686,9,11),(9274,9,12),(4262,10,10),(8714,10,11),(8460,10,12),(4359,11,11),(8716,11,12),(0x19bf0d,11,13),(98661,11,15),(0x125945,11,34),(0xb719af,11,36),(0xb5ed9,11,45),(0x3a7953,11,46),(0x1390a6,11,57),(0x43fd81,11,58),(4191,12,12),(0x12ff4d,12,51),(0x23ecfe,12,60),(0x36710,13,35),(0x8f4ff,13,51),(0x4eeb5,14,57),(0x60b52,15,35),(0x64d14,15,44),(0x36989,15,60),(0x22c8f,17,36),(0xa5056,17,54),(97842,22,60),(0x6ea92,24,34),(0x367a5,24,57),(0x23cd7,25,44),(55250,26,57),(0x1af23,30,44),(8003,31,57),(0x6ce08,32,35),(4311,32,44),(19408,32,60),(0x220ba,33,35),(0x2ae24,33,44),(0x48557,33,57),(76084,33,60),(0xa0c11,34,36),(0x23b8a2,34,45),(0x35997c,34,46),(0x51a24,34,54),(0x154598,34,60),(0x4d54b,35,35),(0x229d9c,35,45),(0xada5b,35,53),(0xff84b,35,54),(0xcd23e,35,60),(0x1e2bb1,36,44),(43109,36,51),(0x4a6912,36,55),(0x33e12b,36,57),(0x27da40,44,45),(0xc6d58,44,46),(0x19e7e9,44,54),(0x151e30,44,58),(36166,45,48),(28737,45,60),(0xb9819,46,55),(0x148163,46,60),(60885,48,48),(0x85514,48,49),(0x84d75,48,52),(53782,48,53),(0x12fcd3,48,54),(0x12c57a,48,57),(0x75edf,49,53),(0x66612,49,54),(0x2c594,51,54),(0x146197,51,58),(0x5bd18,53,53),(0x1c8b4,54,55),(0x16780a,54,57),(0x711fa,55,58),(92659,55,60),(0x63369,57,57),(25883,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(47045,![4,1,-3,-4,-3,0,1,-1,4,3,-4,0,0]),(401,![10,-40,7,-12,-34,15,-12,35,19,-34,15,0,20]),(65980,![0,2,2,-3,-3,-3,2,1,0,-1,3,0,-4])]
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
theorem conclusion : AffineWireTree.Solves t10308 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10308

namespace W113Vega13.C00.N10310
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10310
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10310.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x209bdf9,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020134020304]⟩,⟨2,0x16612d,0x1010012000111,[.raw 2 0x1df7fd5 10 0x13a020c04013b020b04]⟩,⟨2,0x2c9422e,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013b02]⟩,⟨2,0xea1bdd1,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0xec3fe1d,0x21011000011,[.raw 2 0x3f75ff5 10 0x132020137020c020b06]⟩,⟨2,0xc7f431,0x1021010000011,[.raw 2 0x1f77ff5 22 0x13d02012a012901280127012614214620141a01af11]⟩,⟨2,0x4fd0165,0x1012010000011,[.raw 2 0x1df7ff5 19 0x13d0205360530022102200218021202110a0f]⟩,⟨2,0x9b8167,0x1121010000011,[.raw 2 0x1777ff5 17 0x13d020b040533052c0620021902180a0b]⟩,⟨2,0xb9c959d,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020b04012d02]⟩,⟨2,0x74ea024,0x10210001111,[.raw 2 0x3df7f55 12 0x13902240203060134020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10310.length) := [(0x7eb68,0,0),(0xfd670,0,1),(0xfd722,0,2),(0xfd51c,0,3),(0xfd5de,0,4),(0xfd5b1,0,5),(0xfd6ab,0,6),(0xfd5ae,0,7),(0xfd6e5,0,8),(0xfd738,0,9),(0xfd554,0,10),(0xfd637,0,11),(0xfd636,0,12),(0x7eb2e,1,1),(0xfd604,1,2),(0xfd6b6,1,3),(0xfd672,1,4),(0xfd64e,1,5),(0xfd612,1,6),(0xfd66c,1,7),(0xfd5d1,1,8),(0xfd60c,1,9),(0xfd679,1,10),(0x63fa900a,1,11),(0xfd5f6,1,12),(0x238739c4,1,24),(0xc55fac5,1,26),(0x9bab855f,1,35),(0x40076939,1,46),(0x7eb65,2,2),(0xfd545,2,3),(0xfd58e,2,4),(0xfd5ac,2,5),(0xfd6bb,2,6),(0xfd610,2,7),(0xfd751,2,8),(0xfd747,2,9),(0xfd4e6,2,10),(0xfd64c,2,11),(0xfd598,2,12),(0x7ecb7,3,3),(0xfd7c5,3,4),(0xfd73f,3,5),(0xfd4e3,3,6),(0xfd77b,3,7),(0xfd3c4,3,8),(0xfd404,3,9),(0xfd8de,3,10),(0xfd63c,3,11),(0xf5b462dd,3,12),(0x10223bb9,3,24),(0x58a4d60a,3,45),(0x3e541de5,3,54),(0x7eb9c,4,4),(0xfd6be,4,5),(0xfd5c9,4,6),(0xfd670,4,7),(0xfd4e5,4,8),(0xfd55b,4,9),(0xfd792,4,10),(0x1de2a4768,4,11),(0xfd632,4,12),(0x1a116edb,4,44),(0xd7fba0b,4,48),(0x1395f6f49,4,51),(0x7eb5c,5,5),(0xfd5da,5,6),(0xfd6a4,5,7),(0xfd570,5,8),(0xfd566,5,9),(0xfd749,5,10),(0xfd63f,5,11),(0xfd66b,5,12),(0x7eb71,6,6),(0xfd593,6,7),(0xfd73a,6,8),(0xfd737,6,9),(0xfd54d,6,10),(0xfd642,6,11),(0xfd684,6,12),(0x7eb81,7,7),(0xfd5a0,7,8),(0xfd56a,7,9),(0xfd704,7,10),(0xfd636,7,11),(0xfd5fe,7,12),(0x7ec2a,8,8),(0xfd7c2,8,9),(0xfd455,8,10),(0xfd64a,8,11),(0xfd67f,8,12),(0x7ec0f,9,9),(0xfd45a,9,10),(0xfd62a,9,11),(0xfd675,9,12),(0x7ec2d,10,10),(0xfd658,10,11),(0xfd63c,10,12),(0x7eb28,11,11),(0xfd644,11,12),(0x999330d,11,15),(0xbcffa4,11,19),(0x13948bc2,11,25),(0x77f4dd5c,11,36),(0x81375e84,11,46),(0x6547c1e6,11,47),(0xb9b09ad,11,48),(0x15d20af8,11,55),(0x7eb36,12,12),(0x792acbe7,12,34),(0x240a9ab6,12,48),(0x123d7a7a,13,34),(0x121781d2,14,61),(0x1fe67ee,16,24),(0x25f74f09,16,46),(0x587fd623,17,36),(0x1f365335,17,54),(0x13944692,18,53),(0x187dca5,19,53),(0x5299bde,24,33),(0x3a539246,24,34),(0x4911175,24,35),(0xd7471ef,24,44),(0x12adec2,24,51),(0xcfa65d8,25,34),(0x1101031d,25,44),(0x6f3ddde,25,61),(0x1b66a2ce,26,35),(0x120982c,26,61),(0x17042ad0,27,61),(0xea9c181,31,61),(0xdb153f4,33,46),(0xe1d1337,33,61),(0xc5461609,34,36),(0x4154f100,34,45),(0x357684aa,34,46),(0x2fe12d36,34,60),(0x291549f0,35,36),(0x204d5efa,35,44),(0x7a40dc13,35,45),(0x67c2d889,35,49),(0x75eee8ee,35,54),(0x3728aaf4,35,59),(0x146103051,36,44),(0xac109ae5,36,51),(0xb58b52b4,36,55),(0x4f55e68c,36,60),(0x4b93106b,44,45),(0x303a19cd,44,54),(0x91929bf,46,48),(0x1eb9c25b,46,51),(0x1eba5397,46,61),(0x25d998fc,48,54),(0x32f1ffd4,48,55),(0xac39ae4,48,56),(0x33da8b3a,49,54),(0x3a3eb0c4,51,54),(0x1bb0acf4,51,57),(0xae152db,53,53),(0x2f6565d,54,55),(0x51ec43bc,54,57),(0x2d7391e4,54,59),(0x166ed98b,54,60),(0xf372ac2,57,57),(0x1832d22b,57,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x17811a,![27,-24,-40,13,-4,4,5,15,3,3,-18,0,-22]),(0x213bd7,![15,-5,17,-40,-19,-14,17,-14,31,29,-34,0,2]),(0xcebae,![6,6,40,18,-19,-14,-24,38,4,-3,-13,0,-30]),(0x510e5,![39,21,18,16,39,-18,11,-33,-40,31,-3,0,-28])]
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
theorem conclusion : AffineWireTree.Solves t10310 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10310

namespace W113Vega13.C00.N10312
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10312
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10312.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x659b5f1a06352,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013b02]⟩,⟨2,0xff11ff31fa8c2,0x10012000111,[.raw 2 0x3df7fd5 19 0x13a02053e053b0536052d041204110210140f]⟩,⟨2,0x4bcfa3f3cf85c,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e02013b020c04]⟩,⟨2,0x4e688304b81186,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020b04012d02]⟩,⟨2,0x28cd836e14132a,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x54f1e6cfd42b94,0x21011000011,[.raw 2 0x3f75ff5 10 0x132020137020c020b06]⟩,⟨2,0x2e3e60e611a20,0x121011000011,[.raw 2 0x3775ff5 27 0xa3c143605300f2e052d0a2c021f021d021c04132d150137020c04]⟩,⟨2,0x4d6eb168ebaf2c,0x11012000011,[.raw 2 0x3d77ff5 8 0x13202013d020c04]⟩,⟨2,0x832fc2f3032e6,0x1001010200111,[.raw 2 0x1f77fd5 25 0x130020c04023e013d023c013b013702240223022204030313]⟩,⟨2,0x2d6c3ce5c4f7cc,0x1001210111000,[.raw 2 0x1f7757f 23 0x53e053b0f360a310f2d1424081802101e110133020b04]⟩,⟨2,0x3d77acbd481e6,0x1011010000211,[.raw 2 0x1d77ff5 6 0x13802013d02]⟩,⟨2,0x1f8039dd52a6ce,0x1001010121001,[.raw 2 0x1f7777d 10 0x12d02013e013d013906]⟩,⟨2,0x5654d1c81bff6,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x1bddbc16294e94,0x10210001111,[.raw 2 0x3df7f55 12 0x13902240203060134020b04]⟩,⟨2,0x14147f543e37f6,0x110210001111,[.raw 2 0x35f7f55 12 0x1390224020b020308013402]⟩,⟨2,0xe05807104002,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x13809f6f2a52c,0x1101010111002,[.raw 2 0x177757f 8 0x12d020b04013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10312.length) := [(0x68293548562020,11,13),(0xc316670f615904,11,26),(0x103e5c0dc16f472,14,48),(0xabeb421b5fba0,14,54),(0x10a3634159aa972,14,62),(0x4aeb5730ba514,15,16),(0xece289a7907620,15,34),(0x37e552d9f08eb4,15,36),(0x9a951b8adbe310,15,44),(0x3fc3bd8df6b8e4,16,16),(0x7d25ab541f926,16,44),(0x3ecad79c56f856,16,57),(0x690c170f80dea0,16,58),(0x16e17444780770,17,54),(0x2bd0e0b9e29af0,17,62),(0x673c7e697d37ba,18,60),(0xef100ae65c6d4a,18,62),(0x1edec2d392ec60,19,62),(0x682d3588b84a90,24,34),(0x22496cbd7c04da,24,44),(0xab9f238cbf3fba,24,48),(0x18adbf564859e6,24,54),(0x10836508f0824dc,25,34),(0x8aea6ccb86f968,25,35),(0x106ba4e92c20536,25,44),(0x59942d0befbfc,25,48),(0x187feb18814fb6,25,60),(0x284f3a1f29b622,26,51),(0x108614da5268150,29,48),(0x6c556816ea0340,31,34),(0x36cdadd6846650,33,35),(0xc9ab628fc2e1a8,33,36),(0x7edf954abb9e08,33,46),(0xeeb9ccd27ee166,33,62),(0x2a62b215f8aa4ae,34,45),(0x17623d122f6800e,34,46),(0x24927ecbf839ff4,34,58),(0x48ff9e9937ee40,34,61),(0x464bc55d89af62,34,62),(0x1c36466a6188eb4,35,35),(0x87d1858ebb3d44,35,44),(0x3cfdc6f495a95de,35,45),(0x6f582407cd6f84,35,54),(0x73f557a2396fd14,35,61),(0x3bfd8af605448bc,35,62),(0x3d771a53814d3c,36,36),(0x1d706b0f40801e0,36,44),(0x3a14f2a678b684,36,45),(0x1923dd066dc017e,36,55),(0xf76e29c8cb7a2,36,57),(0x5325dc48693c256,36,60),(0x52ac42b34c7d271,44,45),(0x1ed4a2f698e223c,44,46),(0x29212a8436ab03e,44,54),(0x1789b55d8da0e42,44,58),(0x152b3e1301618ef,44,61),(0xa4fe891d4b16ef,45,54),(0x7fecfb5f5a1177,46,55),(0x22127b4d4bab7c8,46,57),(0x88559b58eb647e,48,48),(0x9126b8ac06460f,48,54),(0x9e203e436a5d61,48,60),(0x2feeb28d421667,51,61),(0x7405cd7bbb75a7,51,62),(0xa18f99e18acba7,52,52),(0xdfb901e83d0657,52,54),(0x12ba3bd0e30d0e,52,60),(0x4e4b4c1a1a6d69,54,54),(0x8fcbdc67a69a92,54,60),(0x250a9d0122a286,55,58),(0x1af0c3724d02637,55,62),(0xcafa1656e57103,56,62),(0x3b271ea56c7160,57,58),(0x562a7dc210f2d2,57,61),(0xab8897ebbf466f,60,60)]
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
theorem conclusion : AffineWireTree.Solves t10312 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10312

namespace W113Vega13.C00.N10313
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10313
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10313.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,47148,0x1010012000111,[.raw 2 0x1df7fd5 12 0x13a020c04013d0136013106]⟩,⟨2,51128,0x110210001111,[.raw 2 0x35f7f55 23 0xa3e0a3905360a2c2824062102180210280b1913013402]⟩,⟨2,0x3e627,0x11012000011,[.raw 2 0x3d77ff5 8 0x13202013d020c04]⟩,⟨2,25288,0x21011000011,[.raw 2 0x3f75ff5 10 0x132020137020c020b06]⟩,⟨2,0x29ccf,0x20110101100,[.raw 2 0x3fd775f 18 0x13e013701360224020c0a0135020c020b06]⟩,⟨2,0x3403e,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,10071,0x10101000112,[.raw 2 0x3dddfd7 8 0x13302012d020b04]⟩,⟨2,0x2dbbc,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020b04012d02]⟩,⟨2,30400,0x110101010012,[.raw 2 0x35dddf7 12 0x1350224020b06013e020c04]⟩,⟨2,8844,0x1021001010011,[.raw 2 0x1f7ddf5 25 0x135020c040a3e053d0f3c0f370536142402180810140b1e13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10313.length) := [(4073,0,0),(9205,0,1),(9278,0,2),(9816,0,3),(9558,0,4),(9478,0,5),(9786,0,6),(8709,0,7),(9272,0,8),(9966,0,9),(9132,0,10),(9279,0,11),(9888,0,12),(0x179af0,0,54),(4499,1,1),(8841,1,2),(9443,1,3),(9297,1,4),(9513,1,5),(9397,1,6),(9338,1,7),(9435,1,8),(9269,1,9),(9181,1,10),(0x15643c,1,11),(9155,1,12),(0x2150e2,1,35),(32713,1,60),(4163,2,2),(9962,2,3),(9334,2,4),(9559,2,5),(9680,2,6),(9511,2,7),(9517,2,8),(8674,2,9),(9284,2,10),(9276,2,11),(8636,2,12),(4013,3,3),(9066,3,4),(9141,3,5),(8692,3,6),(9221,3,7),(9411,3,8),(10040,3,9),(9076,3,10),(9286,3,11),(9666,3,12),(4566,4,4),(9447,4,5),(8894,4,6),(9577,4,7),(9060,4,8),(9453,4,9),(9280,4,10),(9294,4,11),(9434,4,12),(32220,4,35),(0x13f294,4,51),(4449,5,5),(9549,5,6),(8948,5,7),(9440,5,8),(9336,5,9),(9337,5,10),(9294,5,11),(9340,5,12),(4189,6,6),(10009,6,7),(9015,6,8),(9184,6,9),(9357,6,10),(9304,6,11),(9264,6,12),(4217,7,7),(9902,7,8),(9673,7,9),(9143,7,10),(9294,7,11),(9368,7,12),(4814,8,8),(8208,8,9),(9562,8,10),(9283,8,11),(8303,8,12),(4655,9,9),(9462,9,10),(9303,9,11),(9981,9,12),(4584,10,10),(9303,10,11),(9224,10,12),(4653,11,11),(9295,11,12),(0x169f7a,11,13),(0xcd1c1,11,16),(0x372f8,11,17),(0x2e527,11,20),(0xc7a91,11,24),(0x2d9c2,11,26),(1890,11,29),(0x58031,11,33),(0xac106,11,56),(5176,12,12),(0x44041,12,33),(0x511ca8,12,35),(0x3a9cae,12,36),(0x16f581,12,44),(0x23ce28,12,51),(18121,14,54),(10370,15,34),(0x40cbb,15,44),(0x24dc7,15,51),(0x22a86,16,46),(34397,16,55),(0x1dd48,16,57),(0xa924a,17,36),(17133,18,54),(23781,21,54),(0x1b55d,22,36),(0xd5233,24,35),(0x8be4c,24,44),(0x73a6d,24,51),(27559,24,62),(0x54202,25,44),(0x26e53,25,54),(0x21437,26,34),(65407,26,44),(94218,26,51),(80454,26,62),(20592,31,54),(0x17a42d,34,36),(30231,34,45),(0x28528a,34,58),(0x2923fe,34,61),(0x6e2fe,34,62),(0x2a1a74,35,36),(0x1e4e80,35,44),(0x42bd28,35,45),(0x12cc60,35,54),(0x84a36,35,55),(0x25e9e7,35,61),(32810,36,39),(0x2cba63,36,44),(0x1f6c47,36,51),(0x24fce9,36,55),(0x9200a,36,56),(0x20fb2d,36,60),(0x91ed2,36,62),(0x152f19,44,45),(0x8e0d5,44,46),(0x29369,44,48),(0xf8305,44,54),(85645,44,58),(0x36e85,45,48),(0x14c9cd,46,51),(0x7a1cd,46,57),(0x34eb9,48,58),(0x2c463,48,60),(0x9657c,51,54),(0x78843,52,61),(0xf8946,54,58),(0x313af,54,60),(0xb2d1b,54,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1160,![22,-29,-40,-25,-6,8,5,-5,23,18,-20,0,-13]),(2069,![8,-10,-36,40,2,11,5,21,-17,-29,8,0,-12]),(710,![38,5,12,-26,-16,5,-40,34,-16,-10,5,0,-3]),(0x31a17,![4,1,0,0,1,-4,2,-2,0,-1,1,0,0]),(1060,![40,13,1,-2,12,-35,22,-17,1,-14,8,0,-4]),(24,![13,-1,-13,7,6,-1,-1,-4,-32,30,-3,0,40])]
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
theorem conclusion : AffineWireTree.Solves t10313 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10313

namespace W113Vega13.C00.N10314
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10314
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10314.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x4778c1f08874,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020134020304]⟩,⟨2,0x61cad0fa731e,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013402]⟩,⟨2,0x1ccb643a57950,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020b04012d02]⟩,⟨2,0x30a703427ba36,0x12011000011,[.raw 2 0x3df5ff5 8 0x13202013a020204]⟩,⟨2,0x2284d8b4b0780,0x21011000011,[.raw 2 0x3f75ff5 10 0x132020137020c020b06]⟩,⟨2,0x1f9ddbb548d26,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x1a740175b6fe4,0x1001210111000,[.raw 2 0x1f7757f 25 0xa3a05370a36052d052c142402190618021719130133020b04]⟩,⟨2,0x1d7c2862862e2,0x120100111100,[.raw 2 0x37df55f 8 0x137020b04012b02]⟩,⟨2,0x3977a0a661b2,0x1120100111100,[.raw 2 0x17df55f 10 0x137020c020b06013202]⟩,⟨2,0xe55072b3e4c,0x110101211000,[.raw 2 0x35ddd7f 25 0x53a0a360535052d052c1e240a230820021214130130020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10314.length) := [(0x2d8f0cc2c4424,1,33),(0x18f477019f8ff0,3,12),(0x6845f6741a2c,3,16),(0x13c5da07356fc8,3,35),(0x49a97afd43164,3,56),(0x94fbda8dde00,12,17),(0x6235560426678,12,26),(0x89846b73677e,13,51),(0x363c78fa4c64,14,36),(0x2b1437bd16222,14,51),(0x6f446e015cc6,14,54),(0xd1f143b6ccc50,15,36),(0x219ec7e86bed0,16,26),(0x42fef84f256e6,17,58),(0x3cc10031e996,18,48),(0x668d295b9a24,18,52),(0x24377f2ad2910,18,53),(0x23b161c265eac,18,58),(0x125f8d1ed66c4,19,46),(0x605fb34943f14,22,36),(0x21ff033797bde,22,54),(0x9c8c5a8f76454,24,35),(0x18706f73aaf76,24,44),(0x8975c7c66c1aa,24,48),(0x33bfa37520ace,24,51),(0x1082be2cc0c538,24,58),(0x129a8396dd5588,25,35),(0x154c3e144c26c,25,44),(0x52ac4611d552e,25,51),(0x17593fedca60,25,57),(0x110723a33fb626,25,58),(0x40fcd3b84d0,26,26),(0x32d6d922b6e18,26,35),(0x7cd516dfc12f8,28,36),(0xafab2f0802b6,29,46),(0x2a3111a898d9a,29,48),(0x63c76f3bd2412,29,58),(0xc0d6a15be33c,31,35),(0x3ab77c23a59b0,32,34),(0x13d60696027b74,32,35),(0xff8c1993f7074,32,36),(0x22efc685a9296,32,44),(0x1069a92a8f00,32,48),(0x33f2cac4ca0c,32,53),(0x473463543826,32,58),(0x2023e2b50e7ec,33,33),(0x968f9418d65d8,33,35),(0x162655b9cc7cc,33,36),(0x9bf974b93a8e,33,46),(0x1f08990138be6,34,45),(0x2d5dc78e02fd6,34,46),(0x17b472e87a893e,35,44),(0x15f9bc32ac6c70,35,45),(0xc7255083e57ac,35,54),(0x258295c76de3e,35,55),(0x1663527ab75c,36,40),(0x28d26b7b2825c6,36,44),(0x15100564a82828,36,57),(0x6a68c305133d,38,44),(0x3cfdc3c7dd97,38,54),(0x3850992caea4,40,54),(0x713cd570d496f,43,44),(0x1cb1badc66c82,44,44),(0x11b7b129bda4e5,44,45),(0x5598526931be2,44,54),(0x6c712f9ada19f,45,45),(0x1157c826baeda,45,48),(0xec897054fa4a2,46,48),(0xecabad530d3ce,46,51),(0x1285f39ace308a,46,56),(0x25e4eed1a99744,46,58),(0x5dd33d5846331,48,57),(0x147340450939b,49,54),(0x205e8b1f00121,50,50),(0xa1bac3ca79dd4,50,57),(0x15c4b74cc07ff5,51,52),(0xf706116798a,51,53),(0x1d10b7ac3561,52,54),(0x5ccddc58ef7cc,53,53),(0x3dea98ffdd9ee,54,56),(0x3449e8acdf364,54,57),(0xc2cc3dd2f222,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 75
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t10314 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10314

namespace W113Vega13.C00.N10315
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10315
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10315.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x4cd82,0x11012000011,[.raw 2 0x3d77ff5 8 0x132020139020204]⟩,⟨2,41986,0x21011000011,[.raw 2 0x3f75ff5 10 0x132020137020c020b06]⟩,⟨2,59749,0x1001010200111,[.raw 2 0x1f77fd5 29 0x130020c043239283719360532142e052d052c0a240a22021d081c3c17]⟩,⟨2,3874,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013402]⟩,⟨2,97661,0x1001210111000,[.raw 2 0x1f7757f 29 0xa39053719360f310f2d052c1e24021d02190e1802102d170133020b04]⟩,⟨2,90866,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x3df49,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020b04012d02]⟩,⟨2,23074,0x110101211000,[.raw 2 0x35ddd7f 29 0x3239283719360532142e052d052c0a240a22021d081c3c170130020c04]⟩,⟨2,98182,0x1120100111100,[.raw 2 0x17df55f 10 0x137020c020b06013202]⟩,⟨2,16086,0x120100111100,[.raw 2 0x37df55f 8 0x137020b04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10315.length) := [(9625,0,0),(18403,0,1),(19148,0,2),(18359,0,3),(18593,0,4),(18839,0,5),(19071,0,6),(18710,0,7),(18931,0,8),(18906,0,9),(18974,0,10),(19109,0,11),(19039,0,12),(9703,1,1),(18663,1,2),(18936,1,3),(19188,1,4),(18834,1,5),(18516,1,6),(19069,1,7),(19005,1,8),(19156,1,9),(18411,1,10),(0x4def82,1,11),(18668,1,12),(8840,2,2),(19191,2,3),(19173,2,4),(18911,2,5),(18493,2,6),(19630,2,7),(18976,2,8),(19037,2,9),(18268,2,10),(0x93b5b,2,11),(17985,2,12),(0x2437b,2,34),(8963,3,3),(18736,3,4),(18863,3,5),(18739,3,6),(18965,3,7),(19583,3,8),(19184,3,9),(18465,3,10),(19124,3,11),(19306,3,12),(9577,4,4),(18844,4,5),(18830,4,6),(18549,4,7),(18899,4,8),(19100,4,9),(18713,4,10),(19006,4,11),(19040,4,12),(0x29b687,4,34),(0x7f830,4,44),(0xb6edf,4,51),(9455,5,5),(18855,5,6),(18886,5,7),(18825,5,8),(18814,5,9),(18922,5,10),(18871,5,11),(18910,5,12),(9423,6,6),(19128,6,7),(19099,6,8),(18910,6,9),(18658,6,10),(18871,6,11),(18672,6,12),(9157,7,7),(18478,7,8),(18543,7,9),(19516,7,10),(18975,7,11),(19409,7,12),(9195,8,8),(18487,8,9),(19350,8,10),(18794,8,11),(18856,8,12),(9491,9,9),(18941,9,10),(18787,9,11),(18873,9,12),(9233,10,10),(18819,10,11),(18559,10,12),(0x1b4092,11,11),(18566,11,12),(0x22260,11,33),(0x11984d,11,47),(0x13e85f,11,51),(0x18efa3,11,55),(0x16ec52,11,57),(9158,12,12),(0x1b3513,12,34),(0x62fbd,12,55),(0x8f92d,14,36),(0x2909a,14,48),(0x5ebac,17,36),(0x2178b,17,48),(0xa11cc,17,57),(0x62f2f,18,36),(81561,18,54),(0x1bd969,24,34),(0x55a5f,24,44),(0x21d95,24,51),(77132,24,53),(0x55aaf,24,54),(81945,24,57),(0x4363c,25,44),(0x31e9f,26,34),(5374,26,35),(0x20449,26,44),(16730,26,53),(0x306d1,26,57),(137,27,54),(0x37d35,29,46),(32,29,54),(67709,29,56),(0x3f12b,31,54),(0x176380,32,36),(0x25417,33,56),(0x11a6f5,34,35),(0x1cb2a1,34,45),(0x3d8f26,34,46),(0xce3df,34,55),(0x1e973c,34,57),(0x1a69fd,35,36),(0x12daaa,35,44),(0xd37d6,35,53),(0x226079,35,57),(0x28aafb,36,44),(0x9aca6,36,49),(0x317f70,36,51),(0xa700e,36,54),(17154,40,54),(0x21133f,44,45),(0x1c621f,44,46),(21083,44,56),(0x3d44c,45,53),(0xb58e9,45,54),(0x244c70,45,57),(0x68b6c,48,48),(0x3b427,48,52),(0x72c24,48,53),(96102,48,54),(11425,49,53),(0x366d2,49,54),(0xdf887,50,54),(0x99215,51,55),(0x1d1d9,53,53),(0x1f5656,53,57),(46895,54,54),(0x60b0c,55,57),(0xbdc5e,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(257,![29,-40,-24,-14,-15,2,4,21,11,-3,-4,2,-12]),(21994,![0,0,1,-2,0,-2,1,-1,3,4,-3,0,1]),(595,![3,5,7,-22,-4,-19,9,-13,30,40,-31,3,14]),(1386,![25,24,21,-21,-21,2,-27,30,-40,34,-1,-36,-21]),(28449,![2,-3,-4,-1,0,0,-1,3,2,1,-2,-1,-2]),(1327,![18,-27,-40,-8,-2,2,-8,33,16,6,-21,-6,-24]),(366,![10,5,-16,40,10,2,1,-2,-27,-14,13,-12,-17]),(1090,![32,-6,7,-11,40,-2,4,-28,-16,30,-18,15,-13])]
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
theorem conclusion : AffineWireTree.Solves t10315 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10315

namespace W113Vega13.C00.N10316
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10316
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10316.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x3456d,0x11012000011,[.raw 2 0x3d77ff5 10 0x132020138020c020206]⟩,⟨2,0x19e86,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020138020204]⟩,⟨2,0x30cf8,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020b04012d02]⟩,⟨2,0x1e22f,0x1001210111000,[.raw 2 0x1f7757f 29 0x23380a3605340531052d232c012914240a221e18020d50170133020b04]⟩,⟨2,22410,0x21011000011,[.raw 2 0x3f75ff5 10 0x132020137020c020b06]⟩,⟨2,2306,0x110012000111,[.raw 2 0x35f7fd5 21 0x12e020a380a3405330f2c02200219021804111411]⟩,⟨2,0x21f20,0x120100111100,[.raw 2 0x37df55f 8 0x137020b04012b02]⟩,⟨2,25127,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013402]⟩,⟨2,90619,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,76633,0x110101211000,[.raw 2 0x35ddd7f 33 0x23380a3705360f350533052c01280a230a20021d0810020d0a0c3c1b0130020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10316.length) := [(8492,0,0),(16721,0,1),(17105,0,2),(16995,0,3),(17112,0,4),(17095,0,5),(17176,0,6),(17584,0,7),(18068,0,8),(17390,0,9),(17514,0,10),(17207,0,11),(17716,0,12),(0x1b26d5,0,56),(9225,1,1),(17766,1,2),(17682,1,3),(17641,1,4),(17304,1,5),(17427,1,6),(16473,1,7),(17315,1,8),(17493,1,9),(17129,1,10),(0x5532d4,1,11),(17713,1,12),(32260,1,46),(8580,2,2),(17848,2,3),(17451,2,4),(17596,2,5),(17323,2,6),(17107,2,7),(16878,2,8),(17316,2,9),(17191,2,10),(17067,2,11),(17477,2,12),(8671,3,3),(17537,3,4),(17282,3,5),(17265,3,6),(16879,3,7),(17247,3,8),(16979,3,9),(17775,3,10),(17443,3,11),(17385,3,12),(8668,4,4),(17369,4,5),(17310,4,6),(17166,4,7),(17198,4,8),(17264,4,9),(17324,4,10),(17254,4,11),(17390,4,12),(0x9be45,4,44),(0x3bb76,4,51),(8635,5,5),(17231,5,6),(17212,5,7),(17364,5,8),(17018,5,9),(17727,5,10),(17372,5,11),(17354,5,12),(8669,6,6),(17200,6,7),(17515,6,8),(17495,6,9),(17186,6,10),(17285,6,11),(17474,6,12),(8878,7,7),(17591,7,8),(17226,7,9),(17584,7,10),(17417,7,11),(17190,7,12),(8564,8,8),(17897,8,9),(16409,8,10),(17298,8,11),(16975,8,12),(8959,9,9),(16685,9,10),(17405,9,11),(17480,9,12),(8892,10,10),(17209,10,11),(16910,10,12),(8571,11,11),(0x79a755,11,12),(0x8a002,11,17),(0x7bffd,11,24),(0x2a968,11,29),(0x898ff,11,33),(0xe7523,11,36),(0xbb9ea,11,51),(0x18c134,11,55),(0x3d9166,11,56),(0x173527,12,12),(0x143c64,12,34),(0xd9a8f,12,44),(0xb1183,12,45),(0x9a5fc,12,49),(0x164139,12,53),(0x10f230,12,55),(0x12cf9c,12,56),(0x364b8,13,44),(23828,13,48),(0x65839,13,56),(0xd31fb,14,36),(0x3ec0b,15,44),(0x3df9c,16,55),(0x3a378,18,36),(0x1141b2,24,34),(0x3f91c,24,44),(0x2d372,24,48),(0x2351c,24,49),(0x27f3e,24,54),(0x3ecbb,25,49),(0x85600,26,34),(0x43172,26,35),(88572,26,51),(75634,26,53),(0x23dcb,27,54),(0xf473f,32,36),(94505,33,35),(32349,33,51),(0x305d6,33,55),(0x67fd0,34,36),(0x2310bc,34,45),(0x3a0dd7,34,46),(0x12bc51,34,55),(88620,34,56),(0x8c205,35,53),(0x17bcf4,35,56),(7724,36,39),(57509,36,40),(0x194d89,36,44),(0xb145c,36,48),(0x2843fe,36,51),(0x11931e,36,54),(34039,40,54),(364,40,56),(0x201551,44,45),(0x2d56c8,44,46),(0x35bf0,44,56),(0x6f447,45,54),(0x12bd5e,45,56),(94328,46,51),(0xccb5c,46,54),(69264,46,56),(0x2f1aa,48,52),(0x99f20,48,54),(76724,50,54),(0xf21fe,51,55),(49464,53,53),(0xe5f2e,53,56),(32952,54,54),(0x24ce27,55,56),(0x4f8cb,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(986,![18,-40,-18,-18,-11,-4,-2,26,14,2,-1,1,-8]),(608,![5,16,-4,-13,-2,-13,11,-9,27,36,-40,3,9]),(260,![8,-16,-13,-19,40,9,-10,-22,-16,20,10,-1,16]),(2187,![28,2,40,-30,10,-14,10,-19,4,-12,8,34,-33]),(131,![34,10,-13,16,0,15,7,9,-40,7,-26,-2,-26])]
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
theorem conclusion : AffineWireTree.Solves t10316 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10316

namespace W113Vega13.C00.N10318
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10318
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10318.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x7b448f90e999a78,0x11021000011,[.raw 2 0x3d7dff5 10 0x1320201380224020b06]⟩,⟨2,0x2a8cf118e4a24b2,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x374a30ef5cf6ccc,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020134020304]⟩,⟨2,0x2e9a3a7581fa4bc,0x111021000011,[.raw 2 0x357dff5 10 0x132020b040138022404]⟩,⟨2,0x605885486a2a904,0x1001010111200,[.raw 2 0x1f7757f 8 0x138020133020b04]⟩,⟨2,0x35417b215d5d946,0x110101020011,[.raw 2 0x35ddff5 10 0x1350224020b06013802]⟩,⟨2,0x12c2c84b744c9ce,0x1101012000011,[.raw 2 0x1777ff5 15 0x137020533052c0620021902180a0b]⟩,⟨2,0x1be45493809f612,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013402]⟩,⟨2,0xd45e8bc3e1856,0x1101010200011,[.raw 2 0x1777ff5 17 0x1370222040533052c0620021902180a0b]⟩,⟨2,0x753c17ea9381dc,0x11001020011,[.raw 2 0x3d7dff5 10 0x1350201380224020b06]⟩,⟨2,0x2b100a508685a4,0x110010201111,[.raw 2 0x35f7f55 10 0x12e0222020306013402]⟩,⟨2,0x1b25dbaacc369c,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10318.length) := [(0x13741bacb947e060,3,32),(0x2cd1f946d569488,11,16),(0x16626ccb0873ec78,11,26),(0x9d5d8d11ae72aa4,11,33),(0x6d390c732361eec,12,14),(0x1e8fdf3c4dd12fc4,12,16),(0x15ee9eca66b5ddc0,12,33),(0x449f8b2d10b3ef0,13,34),(0xafacb97548d0ac4,14,36),(0x492d6bbada43e28,14,55),(0x177056230f26be38,15,34),(0xc99a0a32676b08,16,33),(0x387f8384942e550,16,34),(0x5d9e3937d02698e,16,51),(0x1260ec0544ead85c,17,36),(0x99bb7fcf3a33c0,17,52),(0x1bf8f0c5003dea4e,17,53),(0x70e8d0dca375e68,17,55),(0x29d41da92d3d60,18,32),(0x113f59e2ca76334,18,35),(0x7de824346bda,18,53),(0x4c596ae61953c0e,18,54),(0x1200f0fe8a6228d4,19,35),(0x455a1427581dc76,19,53),(0x22bc13fdacbbaac,22,36),(0x2273b0a07f5c88,22,55),(0x4752d6f1b4bc68,24,24),(0x12d74f57ab061936,24,48),(0x8f64362b2791204,25,34),(0x1513668ccace32dc,25,35),(0x1b867d7e54e51ebe,25,44),(0x5532008b7b965f8,25,51),(0x51898c2ab0e0118,26,34),(0x18354bb66d3c8568,28,35),(0x16b97f00acc7ace4,28,36),(0x72df61262bb0e28,28,55),(0x1189ecad5a1dff08,29,35),(0x2a7afd5b4e916e68,29,36),(0x9f834b01fda7b58,29,55),(0x9ad73386a5e5ed0,30,35),(0x26f8a20d13ca6ac,30,54),(0x65eb1e73d4173b0,31,35),(0x6b5d1205c89eba8,31,44),(0x50f0575eaae78c,32,32),(0xccc3ffffe23c7d0,32,35),(0x1250fb8622df2710,32,36),(0x10da34bb38c329f0,32,44),(0x5e25def34f87bcc,32,51),(0x9385029d581248,33,33),(0xded4433769221f4,33,34),(0x31cbd192778f948,33,35),(0x3ef530fd56727c8,33,44),(0x1a8362d0d1e06274,34,47),(0x29f664fb4309277a,35,46),(0x1de450d6ae172b90,35,51),(0x6b9e302a5cbbd558,36,44),(0xb3af6997b614e2c,36,48),(0x627ad55a772115f4,36,51),(0xd62d6d3be9663,39,51),(0x21fd3e239c2a40,39,54),(0xad56c7392dcbac,39,55),(0x16f469bc0d19cb,40,51),(0xc039c9844b65a7,42,55),(0x7a9835e0cb0cef,43,51),(0x106bd6aac95c61a3,44,44),(0x234770e7a409a206,44,45),(0x1c4ab583d9b3173e,44,46),(0x3b60cf15ccf9bc6,44,56),(0xc1aa2d09a1ea0fd,46,46),(0x2b2abc0aa2b59212,46,51),(0x109ef2e9182fac6c,48,55),(0x6c9dbc1305f90fe,48,56),(0x1c845433722028b3,49,52),(0x1b4ef6ced02cd33c,50,51),(0xd013de969657342,50,54),(0x1cb84dc99bc6711d,51,54),(0xd2d89b2bba7b5c5,52,52),(0x21649d7a7e97c509,53,53),(0x7c341b3bb19858b,53,55),(0x28564506e9d5535,54,54)]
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
theorem conclusion : AffineWireTree.Solves t10318 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10318

namespace W113Vega13.C00.N10319
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10319
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10319.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x3c481,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020134020304]⟩,⟨2,77027,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,8847,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x385b4,0x110101000012,[.raw 2 0x35ddff7 8 0x13802012d020204]⟩,⟨2,0x46930,0x1101012000011,[.raw 2 0x1777ff5 15 0x137020533052c0620021902180a0b]⟩,⟨2,0x23f69,0x1001010111102,[.raw 2 0x1f7755f 8 0x12d020204013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10319.length) := [(1484,0,0),(3306,0,1),(3100,0,2),(3830,0,3),(3431,0,4),(3262,0,5),(3240,0,6),(2807,0,7),(3268,0,8),(3048,0,9),(3712,0,10),(3286,0,11),(3221,0,12),(1542,1,1),(3179,1,2),(3285,1,3),(3276,1,4),(3237,1,5),(3127,1,6),(3263,1,7),(3259,1,8),(3240,1,9),(3385,1,10),(3343,1,11),(3055,1,12),(61601,1,32),(2249,2,2),(3224,2,3),(3643,2,4),(2787,2,5),(3166,2,6),(3638,2,7),(2822,2,8),(3259,2,9),(3518,2,10),(3068,2,11),(3175,2,12),(0x91f2fd,2,35),(949,3,3),(2721,3,4),(3236,3,5),(3372,3,6),(3998,3,7),(3189,3,8),(3627,3,9),(2038,3,10),(3114,3,11),(3467,3,12),(0x2388ee,3,35),(0x3d471,3,53),(0x75be0,3,56),(1615,4,4),(3023,4,5),(3189,4,6),(3735,4,7),(3010,4,8),(3364,4,9),(2985,4,10),(3269,4,11),(3156,4,12),(0x1bfd43,4,56),(1742,5,5),(3375,5,6),(2974,5,7),(3466,5,8),(3271,5,9),(2967,5,10),(3026,5,11),(3458,5,12),(1656,6,6),(3028,6,7),(3380,6,8),(3283,6,9),(3140,6,10),(2872,6,11),(3362,6,12),(1525,7,7),(3014,7,8),(2939,7,9),(4246,7,10),(3650,7,11),(2914,7,12),(1733,8,8),(3269,8,9),(2928,8,10),(3041,8,11),(3451,8,12),(1585,9,9),(3447,9,10),(3045,9,11),(3310,9,12),(1263,10,10),(3692,10,11),(3118,10,12),(2159,11,11),(0x181bff,11,12),(0x3a78f1,11,35),(0x11b297,11,51),(1662,12,12),(0x38683,12,17),(0x153da5,12,34),(0x1b21c8,12,44),(0xefb60,12,48),(0x30bca0,12,49),(0xe14fe,12,55),(0x7e54f,12,56),(0x80069,13,44),(0x1c4d4c,14,36),(0x5b700,14,51),(0xc6e44,14,54),(0x33c42,15,34),(0x70144,15,48),(81042,15,51),(5854,16,32),(38868,17,32),(0x2018c,17,35),(88384,18,53),(0x1bb91,19,53),(0x300f9,24,35),(0x1224b0,24,44),(0x1bf02,24,51),(21396,24,54),(0x19244,25,44),(0x1cc3d,25,53),(0x161a24,26,35),(0x26dfe,26,44),(0x349ad,28,53),(13457,32,33),(0xfde0c,32,34),(0x343a3,32,51),(0x6c9b9,33,35),(0x6249e,33,56),(0x1c9f16,34,43),(0x68d24,34,46),(0x4056d,34,51),(0x8b093,34,54),(0x201fac,35,45),(0x275da,35,48),(0xb4ec0,35,53),(0x1935e3,35,54),(0x206dd2,35,55),(0x88961,36,44),(0x5b50b,36,48),(0x131d17,36,55),(0x1dc203,36,56),(20253,39,53),(57231,44,44),(0x7f0c4,44,45),(0x2548a4,44,46),(0x5bf0d,44,48),(0x70039,44,51),(0xfcc05,44,55),(0x381c3,45,51),(53181,45,54),(0xe02f4,45,56),(0x70d60,48,51),(72527,48,53),(0x28b0a,48,54),(0x89d08,49,53),(0x89206,49,54),(0x2e4e2,49,56),(0x15a76c,51,54),(0x5569b,52,53),(0x5f7b0,52,54),(0x1d166,53,53),(87559,53,54),(0x7121f,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(4100,![5,4,40,-6,6,-15,3,10,-15,-3,1,-1,4]),(577,![6,5,-37,-3,-9,4,-8,0,4,-8,8,40,-14]),(57657,![3,-1,-1,-4,-2,0,0,2,0,1,-3,-1,0]),(789,![25,-11,-5,-40,-16,3,-1,24,3,15,-33,-5,-2]),(270,![3,-13,-40,18,-16,29,14,-40,29,5,-17,-40,21]),(49181,![0,2,3,4,3,-3,0,0,-3,-2,2,3,-1]),(2000,![8,19,19,-40,-6,-14,3,33,-17,4,-27,14,6]),(2107,![1,0,14,5,-9,4,-10,15,1,-4,-2,-23,-40])]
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
theorem conclusion : AffineWireTree.Solves t10319 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10319

namespace W113Vega13.C00.N10325
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10325
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10325.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xebdafb7944adc,0x1001010101120,[.raw 2 0x1f7775f 10 0x13b0201350224020b06]⟩,⟨2,0x67bd0b765a220,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x11b2af765c39e0,0x1020110101100,[.raw 2 0x1fd775f 36 0x2de3a01e1347d3264300428012701fa2432225a203218281401821004bf190135020b04]⟩,⟨2,0xec3477a880150,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x906891ca68208,0x11011000012,[.raw 2 0x3d75ff7 8 0x132020136020b04]⟩,⟨2,0x8a9c68ed4d3e0,0x21001010011,[.raw 2 0x3f7ddf5 29 0x13502643a022a022801271925322432221e201e18321001c80b01fa17]⟩,⟨2,0x192d6a48c51fc,0x121001010011,[.raw 2 0x377ddf5 36 0x135020b0402de3a01e1347d3264300428012701fa2432225a203218281401821004bf19]⟩,⟨2,0xe254100dfe1bc,0x2010010000111,[.raw 2 0x3df7fd5 10 0x138020134020b020306]⟩,⟨2,0x1c8f00dba1698,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020134020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10325.length) := [(0xd631b097a300d4,3,59),(0x5e4b0c14e7bed0,4,4),(0x24488212a12a60,4,33),(0x42c48d34b94574,4,56),(0x43b5ac2f153b58,11,17),(0x22e4e15686e540,11,25),(0xbf21f491eae18,11,32),(0x125473d762d368,11,33),(0xd6bf124401300,11,39),(0xbe9c71c2072a30,11,47),(0x51e7232b83ced0,11,56),(0x6393752e49bcd2,11,59),(0x6a289f7c3300,13,48),(0xa760caea7129c,15,48),(0x1627a47d494422,15,59),(0x21ef26a91ed5d0,16,35),(0x37ea6a8c2ad348,16,36),(0x16225da1e1c3b4,16,46),(0x39fc9146da044,16,48),(0x137bce7b8a3328,16,57),(0x3417154fb43e58,16,58),(0x2495b923aac80,16,59),(0xbb7a134d83388,17,35),(0x4cc15ccb4976c8,17,36),(0x3cae1d8aeeac4,17,52),(0xf4fa864a8a438,17,59),(0x16263944a671d8,18,35),(0x55e8fa248f0d38,18,36),(0x2266f71ba3a0c,18,52),(0xd5c968721e6d4,18,59),(0x494024e467da0,24,32),(0x37f02b0bbbe8,24,33),(0x1e2ac8ac619370,24,34),(0x4883a638c2fc90,24,35),(0x178bc3d31c76d8,24,36),(0x5863904e1a848,24,53),(0x15f34762af2b40,24,56),(0x1df923d360dc0,25,33),(0x23c9be635ebf00,25,35),(0x84e0d6a8065ec,25,53),(0x19f877f25260d0,25,58),(0x24d36ac36870d8,25,59),(0x21729f0b516114,29,47),(0x22bd8230049ce0,30,35),(0x15f910466ea3b0,32,35),(0x1e83bcae11e6f0,32,36),(0x13286fa326df24,32,47),(0x3cb28cfc4cb1c,32,55),(0x22f2d7348786e4,32,58),(0xf6fa5329cfbe8,32,59),(0xca8cdcb6801390,34,36),(0x804e4dc1b2a2f4,34,48),(0x105f772b52b3470,35,36),(0x83fc497ef506c,35,39),(0x90dae3756381d8,35,45),(0xb9072f7d6414b0,35,58),(0x3c4e5fb52a3dda,35,59),(0x11eba390a02888,36,39),(0x2b0aaa24ba8c,36,48),(0x3efd78a1238d94,36,52),(0x12085f1a47bda44,36,58),(0x3642fda37bb0,39,47),(0x269306dbf09ce,39,52),(0x5ca09c4e882c9,39,59),(0x39ecc2809908f4,44,48),(0x155a9c296cf658,44,57),(0x54e50d24999b82,44,58),(0x33874c1c2ac498,46,53),(0x2359d10399e3c2,46,55),(0x2436acd817e8c,47,47),(0x143e7642a60166,47,48),(0x67fb780de5bfbc,47,51),(0x79475026b79da,47,55),(0x22bcd47d280236,48,52),(0xbb551fe91d5f0,50,50),(0x26a9f252317800,51,52),(0x7fa0edffdeab8,52,52),(0x189998dc61e884,52,58),(0x29321312d13564,52,59),(0xd372925ffe6fe,55,55),(0xf2d2b993d7b1e,58,58),(0x20578c5c326279,58,59),(0x16c93fa14c3cac,59,59)]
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
theorem conclusion : AffineWireTree.Solves t10325 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10325

namespace W113Vega13.C00.N10329
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10329
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10329.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x39b81,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x336e0,0x2010010000111,[.raw 2 0x3df7fd5 10 0x138020134020b020306]⟩,⟨2,70052,0x2110010000111,[.raw 2 0x35f7fd5 8 0x137020134020304]⟩,⟨2,2591,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020134020304]⟩,⟨2,87488,0x11011000002,[.raw 2 0x3d75fff 10 0x13c020136020b020106]⟩,⟨2,69015,0x1020110101100,[.raw 2 0x1fd775f 27 0x143c0f3a0a360a340a2406200219041804140e102d150135020b04]⟩,⟨2,0x1aa02,0x120110101110,[.raw 2 0x37d7757 16 0x12f0222020306013a01350134020b08]⟩,⟨2,6373,0x110101010002,[.raw 2 0x35dddff 23 0x13b02053a05380f30052c02190213041102101e031413]⟩,⟨2,51800,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x26386,0x121001010011,[.raw 2 0x377ddf5 27 0x135020b04143c0f3a0a360a340a2406200219041804140e102d15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10329.length) := [(2220,0,0),(1693,0,1),(2171,0,2),(3475,0,3),(4377,0,4),(2805,0,5),(2046,0,6),(2813,0,7),(2762,0,8),(3500,0,9),(2322,0,10),(4133,0,11),(3199,0,12),(1651,1,1),(3266,1,2),(2786,1,3),(1026,1,4),(3755,1,5),(4205,1,6),(3692,1,7),(3556,1,8),(3175,1,9),(2949,1,10),(0xa69e6a,1,11),(3100,1,12),(0x4170a,1,24),(52698,1,32),(0x2bf635,1,35),(0x59edf,1,47),(1783,2,2),(1572,2,3),(1801,2,4),(2068,2,5),(4505,2,6),(3034,2,7),(3782,2,8),(3549,2,9),(3606,2,10),(2796,2,11),(2085,2,12),(2495,3,3),(2065,3,4),(5058,3,5),(2549,3,6),(4066,3,7),(1520,3,8),(2033,3,9),(3412,3,10),(2872,3,11),(3695,3,12),(71834,3,16),(0xef4ae,3,24),(0x5940c,3,34),(0x28c26c,3,52),(832,4,4),(1381,4,5),(3759,4,6),(3685,4,7),(2917,4,8),(3734,4,9),(3734,4,10),(3496,4,11),(2788,4,12),(2526,5,5),(2879,5,6),(4322,5,7),(1049,5,8),(2074,5,9),(4116,5,10),(1840,5,11),(3243,5,12),(1470,6,6),(2409,6,7),(3751,6,8),(2795,6,9),(2676,6,10),(2547,6,11),(3133,6,12),(1484,7,7),(2488,7,8),(2499,7,9),(2762,7,10),(3078,7,11),(3181,7,12),(1998,8,8),(3485,8,9),(3573,8,10),(2639,8,11),(2721,8,12),(1732,9,9),(2787,9,10),(3395,9,11),(2418,9,12),(998,10,10),(3323,10,11),(3370,10,12),(1024,11,11),(2776,11,12),(0x59962,11,24),(0xe7022,11,35),(0x2934c,11,47),(0x6ece1,11,55),(0xca961,11,56),(0x1ae2ac,11,61),(46623,11,62),(2181,12,12),(0x30576,16,35),(0x5b486,16,48),(0xd5028,16,58),(0x1cee3,17,61),(0x89574,17,62),(11331,19,24),(0x1bca67,24,35),(0x242dd,24,36),(0x2db94,24,48),(0x57347,24,51),(6882,25,58),(0x3e1fa,29,56),(24466,32,48),(93686,32,55),(90479,32,56),(0x5fe4b,34,36),(0xa5687,34,48),(0xa03af,34,57),(0x3314a,34,58),(54394,34,62),(0x3b7e0,35,36),(0x42163,35,44),(0x17362a,35,47),(0x251a9,35,48),(0x16911b,35,62),(0x1f7ee,36,39),(0xea9bd,36,44),(0x24f6f4,36,52),(39040,36,58),(1513,39,48),(24055,39,56),(0x107bfd,44,48),(0xab579,44,57),(0x540d5,44,61),(0x102ece,44,62),(0x595a2,47,51),(79035,47,53),(0x221df,47,55),(0x1a01f6,48,52),(0x4e0df,48,60),(0x8c9be,48,61),(0x254b3,51,56),(0x1614ee,51,61),(0x8d15d,53,55),(0x21d3e,53,61),(0x6e899,53,62),(82201,56,58),(0x65ab0,56,60),(54515,58,60),(0x8e6d7,58,61),(14384,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(14,![16,-13,-40,16,-20,20,3,20,1,-12,-2,0,-1]),(1529,![14,-20,-26,40,3,23,0,17,-16,-26,-2,-4,1]),(1298,![37,8,-26,-15,24,-20,1,-14,-9,-7,21,5,-40]),(38,![22,-34,-17,-9,21,-25,2,-8,11,13,-22,3,40]),(470,![4,20,-31,39,-30,40,-5,25,-26,2,-4,-7,13]),(5,![9,2,-15,-17,-40,-32,27,14,-19,27,35,-4,-35]),(289,![40,-19,-36,12,24,-22,-13,-6,-3,13,-5,-9,7]),(15283,![3,-4,-2,0,-3,4,-3,3,3,-1,-3,-1,-1]),(1839,![8,-4,2,-19,10,-31,-5,-10,40,-7,-9,9,20]),(227,![39,-12,-14,-6,25,-22,-17,-5,-18,21,6,19,-40]),(2405,![14,-1,-4,6,3,-15,-8,6,-8,-1,4,-40,12]),(143,![6,35,15,10,40,-4,-26,-16,-18,0,11,0,-27]),(1312,![13,-16,-20,40,14,38,-29,8,-18,-30,-6,0,30]),(694,![1,19,21,-12,-36,0,-13,13,-6,-40,32,0,2])]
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
theorem conclusion : AffineWireTree.Solves t10329 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10329

namespace W113Vega13.C00.N10330
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10330
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10330.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1ecdff13824b266599a0,0x21011000011,[.raw 2 0x3f75ff5 10 0x13202013e020c020406]⟩,⟨2,0x9aca66fbd8bbe0952,0x2110010000111,[.raw 2 0x35f7fd5 8 0x137020134020304]⟩,⟨2,0xcc3088e703c0e9f6064,0x2010010000111,[.raw 2 0x3df7fd5 10 0x138020134020b020306]⟩,⟨2,0x8bd47def6286f00ad3a,0x1001010211011,[.raw 2 0x1f77d75 12 0x12d020104013e0134012e06]⟩,⟨2,0x859615c302020818d6e,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020134020304]⟩,⟨2,0xeb273a86d1310a4cd32,0x1020110101100,[.raw 2 0x1fd775f 33 0x3c3e3c3c01913a3c34323302284624222022192c1818144e1002bb190135020b04]⟩,⟨2,0x2426197bd2cc1e5e1c2,0x120110101100,[.raw 2 0x37d775f 36 0x1963e413d373c0f3a1e30052d01282824061f141e2e181410018c0b01d71b0135020c04]⟩,⟨2,0x4e7deb3933067ca3aee,0x10012001111,[.raw 2 0x3df7f55 10 0x1390203040134020b04]⟩,⟨2,0x6625935d3041523ec3e,0x1020010000111,[.raw 2 0x1ff7fd5 31 0x13802193e143d053c05350f342d2d02270a230e20161d041804112803411b]⟩,⟨2,0x66a6713f21ddb588fee,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020b04012d02]⟩,⟨2,0x15512b491c6189e7d66c,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0xd0298455b04157fb6e,0x110100201100,[.raw 2 0x35dff5f 22 0x13e02012a01290128012701261421141a461901af11]⟩,⟨2,0x3e310e504cc47ba3392,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013e02]⟩,⟨2,0x22c589b36095c9d8f60,0x1001010101102,[.raw 2 0x1f7775f 16 0x13a01340130020b02030a013b020104]⟩,⟨2,0x40bdece8ee2b78be5a2,0x1101010101102,[.raw 2 0x177775f 16 0x13a01340130040b02030a0135022404]⟩,⟨2,0x424cceb10fc1c3d09cc,0x10101010012,[.raw 2 0x3ddddf7 16 0x135022404013a01340130040b02030a]⟩,⟨2,0xab5c6c4b96162b084e,0x110101200100,[.raw 2 0x35ddfdf 12 0x13e0134012e06012d020104]⟩,⟨2,0x4f9182817878504f67a,0x120101010001,[.raw 2 0x37dddfd 26 0x13b02233e23384b35232c062746231e1a0e180216100f019615]⟩,⟨2,0xe3bf43e8c8348f46cd0,0x1001011210001,[.raw 2 0x1f75dfd 23 0xa3c053b053a05300a1902120411040f1911013e020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10330.length) := [(0x46f5d39d674d94eba0cc,1,14),(0x3bad504a91d32b7cd454,1,17),(0x797ec959531aa1a486a,1,39),(0x1de26640bdd042e8130,3,39),(0x9c127b962437880a6dc,11,29),(0xc6290d0417b35d15184,13,33),(0x3686f4a9625bd7a56c70,13,48),(0x8fa0d3b7ff41e1ed614,13,55),(0x74aeb550593ed96a7c6,14,47),(0x3d68d4aeb97fb5257b92,15,56),(0x1688495e9db9c4d8fe8,16,16),(0x67599f50502fd76941c,16,35),(0xe7258c5869b8a87a564,16,48),(0xf612fe7873fe1bb4524,16,55),(0x3b1b5aae332d94a4297e,16,58),(0x21c6b05f3a7204c89418,16,62),(0x2c4e1b642eda34328c,17,17),(0x1d98a1b8c5fc9aeb1528,17,47),(0x1fc0a40775bf38e7cb6c,18,52),(0x44ea9098e6eaa74343c,19,25),(0x1f2c8a303a8de37cf5e,20,56),(0x58a357a4e0d6aa77da8,24,26),(0x3e5859f0e091de859c4c,24,48),(0xd514a7a53cae1dec10a,24,53),(0x1903873b31222e7186fc,24,56),(0x6c3422d807e997b526f0,24,62),(0x44dee641705b705ef98,25,25),(0x3bb5c782d9c9d8f0de0,25,34),(0x187fe19030f47bb4d28c,25,35),(0x3ee7c9c59b0595ecfe96,25,44),(0xa357fdbe6fb2dfc961c,25,52),(0xa24277fed855890333c,25,56),(0xddf6eb786dc5c56b6fc,25,62),(0x2908722b07ce6c44b93c,26,44),(0x3de3da8a120139d69160,26,61),(0xa49ced866fb2a25a396,27,55),(0xb3e1c320f78c7de5a48,29,29),(0x701c9d2cc52c9d1417c,29,31),(0x4e8d5751f277e929e914,29,47),(0x410f5afef5fdc568106,29,55),(0x2b5621aebb13e95737bc,29,60),(0x3b2546d428e3122e6fbe,30,62),(0x14593f49562d3a373530,31,44),(0x1d9a92220fffebd896ec,31,53),(0x195586130438ce213dd4,31,55),(0x24e0aa1a7593a7fcad44,32,36),(0xba8e2833ef9951b610,36,38),(0xc230037c6fa1907cd4,36,39),(0x51e80ad466b1cc0eb42,36,41),(0x24ce295e4366f0e84512,36,52),(0x866d89fbd321e905d6,38,56),(0x125070328dcd8e7cb9,39,39),(0x43c59d3e5a54ebee866,39,47),(0x397a3d9146fd139c886,39,48),(0x71f778f552828f5050,40,44),(0x2ba81055eceec6a286,40,62),(0xd29a084c1ffb4b0cba,41,56),(0x376c1cae4d642e79eb3d,44,45),(0x13dd6ff64da6c4393aa9,44,48),(0x3d39b8d7fb34bd24f1b8,44,60),(0x3956b3c9b5dca5f4cc8,45,62),(0x48f1aa5427e00717e30d,48,48),(0x1b51279b77104d8daec4,48,50),(0xd269057703ad9ca81f,48,60),(0x5d0f98b0330d6c2d89a,48,61),(0x1277da4e76bd7865f9f,49,61),(0x1e7a99afa5369aea3c8a,51,52),(0xa75993b21bd4da9c538,52,54),(0x1c5bfb6ef80d210c6ce7,54,61),(0x14f9f62bfff4df784727,56,56),(0x475e5e2dc47a1ad939ad,60,60),(0x977391a4e77f1e8be7c,60,62),(0x92702156c4d3ed305afb,61,62)]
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
theorem conclusion : AffineWireTree.Solves t10330 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10330

namespace W113Vega13.C00.N10331
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10331
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10331.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x140a69a58f3ab684cb98196,0x12011000011,[.raw 2 0x3df5ff5 10 0x13202013d020b020406]⟩,⟨2,0x13dc3b90db00f1910e11f50,0x112011000011,[.raw 2 0x35f5ff5 10 0x132020b04013d020404]⟩,⟨2,0x166c9cfb1ba0cc186efd628,0x1002110101100,[.raw 2 0x1fd775f 32 0x553d233c14371430232d032746240e1f06192c1802123c0b01b4190135020b04]⟩,⟨2,0x27423424e09cf44381f6f10,0x1020110101100,[.raw 2 0x1fd775f 27 0x143c0f3a0a360a340a2406200219041804140e102d150135020b04]⟩,⟨2,0x3eed4567d6c7e78f18551e,0x1001210101100,[.raw 2 0x1f7775f 32 0x553d233c14371430232d032746240e1f06192c1802123c0b01b419013b020104]⟩,⟨2,0x360a62116f0c08bc1a7884,0x1001010100112,[.raw 2 0x1f777d7 19 0x1e3d1e371e30012a0a1a0c19550d013b020304]⟩,⟨2,0x1cde785188f4b21d35313da,0x1001010211001,[.raw 2 0x1f77d7d 14 0x12d02013d013b012f022302010a]⟩,⟨2,0x9b5bf6b8cec56860dfab8,0x1101010211001,[.raw 2 0x1777d7d 16 0x12d020b04013d0135012f022402230a]⟩,⟨2,0x1557d93f8fdae0f6f0f1c90,0x1001010211011,[.raw 2 0x1f77d75 14 0x12d020104013d013b012f022308]⟩,⟨2,0x1091e0e51112b8f360055f4,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02013d020404]⟩,⟨2,0x71a2abea72b6154c5a4548,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020b04012d02]⟩,⟨2,0x1c9bacba4e54a299a2978c,0x1021010101110,[.raw 2 0x1f77757 31 0x53d0538193732350530232c03273c230c200a1a141804160a10641b013b02]⟩,⟨2,0x968e10b4289ac9e881c82a,0x110201010001,[.raw 2 0x35fddfd 31 0x13b02323d1930192c02271424101f0a19241806130610140b019601018c19]⟩,⟨2,0x54ba0849d4c4944667e048,0x10201010011,[.raw 2 0x3dfddf5 33 0x135022404553d233c14371430232d032746240e1f06192c18021203a40b01b419]⟩,⟨2,0x1a0bcd6b9ed0eb354b9496,0x1101010101102,[.raw 2 0x177775f 32 0xf3d053c4b3a4630232d0127021e04190c120e1102840b0a0373190135022404]⟩,⟨2,0x15852c56a85de6ab2e9c6f6,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x12a43fe1557f3432af008e,0x110101000102,[.raw 2 0x35ddfdf 12 0x13d013b012e06012d020104]⟩,⟨2,0x24c98645e052a18a8f6960,0x110101200100,[.raw 2 0x35ddfdf 14 0x13d013b012f022308012d020104]⟩,⟨2,0x3d4be75ac294fe4ca997c,0x10101200110,[.raw 2 0x3dddfd7 16 0x13d0135012f022402230a012d020b04]⟩,⟨2,0x8493c723e61fbed85ca3c,0x110211000110,[.raw 2 0x35f5fd7 6 0x12f02013102]⟩,⟨2,0xc46af8e7559bca9750464,0x10101000102,[.raw 2 0x3dddfdf 14 0x13d013b013906012d020b020106]⟩,⟨2,0x64d1855f85d12c0e88e550,0x1020010000111,[.raw 2 0x1ff7fd5 27 0x138020a3c14340f2c14230a220a20041e0a1d0618320b28032317]⟩,⟨2,0x684fd0e9b46669e3e6b66a,0x1021001010001,[.raw 2 0x1f7ddfd 16 0x13a01350134020b08012f0222020306]⟩,⟨2,0x4b5f122e90d9438ac7f224,0x2010010000111,[.raw 2 0x3df7fd5 10 0x138020134020b020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10331.length) := [(0x63d314d54557ceaa00a92e,3,39),(0x146e8bb8d8e800616aadc24,11,19),(0x52732a95c91c075a0d69a6c,11,29),(0x21eb1cf4ef58b1abd751a40,13,35),(0x1cc575331cbf5d389f820b4,13,46),(0x18f28a0a87675926a38177a,13,53),(0x16306018732f792e57cddba,13,61),(0x4dc48a2dfa24f2e00a0b84e,14,55),(0x22e4a92110708e18a0eb714,15,48),(0x198f13327f55491a81b3810,15,58),(0x340e722d086126b0fa588,15,60),(0x152946984a1f1478eb3580,16,25),(0xad750f779829944ba9fbac,16,30),(0x12f35e7c9334ad9d7e513de,16,57),(0x44104fa78e9154412b3bdae,16,58),(0xdca16aa50699321984fb74,16,60),(0x77f78fc5ee6a2c439be548,17,19),(0x15491215902fdb717558ef0,17,36),(0x2ce85026c688482cb4c53e2,17,52),(0x16f4c592ffac237ea0de59c,18,52),(0x3e9c92e180d978a2b342fcc,22,36),(0x2627bed5d2bcbe0a0ea36a4,23,36),(0x1f22db6dfe38b6d379c002e,23,56),(0x8aab51983ddb21a8c2057b0,24,35),(0x3773648d1eed7a0cde5d288,24,48),(0x29e5e8186d26e93567b72da,24,56),(0x9f4da7b3b72a6f83a81dad6,24,61),(0x10cb743343341ac3ed4aba8,25,33),(0xa1c40684cdf417bdbb1e6c4,25,35),(0x58ed3ad2810c4cad56c750c,25,44),(0x345d98d35d70471e068c35c,25,56),(0x1c9a01bf2a2fab5b542926c,25,61),(0x218ecd0cf56da8374982d82,26,55),(0x1c0db2589abb0a9214e0520,26,56),(0xf60b2df916df3a4b0b7ee,27,55),(0x340dbd73416f9c5deb44044,28,36),(0x730e82ab088dfad2a55154,29,29),(0x8d8f46b31dcf40e8f73b0a4,29,47),(0x169f9357e73893420f46e9c,29,48),(0x91262c7950f075d07a5820,29,59),(0x58f43f55f7725570291ddcc,29,60),(0x2b18daf4bff28cdc680304c,30,58),(0x4b0d5b8b4c183119eb97d2c,31,35),(0x180b158a4d6198387c7c3e4,31,56),(0x78c226d6750ceaf2bba2834,32,36),(0x503b002289e196ebc0450f4,32,47),(0x40552508e4b9c299b3a3b76,34,48),(0x80495a8059be462b4420806,34,60),(0x9857c3004e3460f4fc987c,35,38),(0x1ebef977259f1cb64b8febc,35,39),(0x83d23fa61f8af32afa29cc,35,40),(0x111d29cb805f4b89a7633d8,36,39),(0xe9183effbeaaeda056404,36,42),(0xc1625df3416a70df0676d,38,61),(0x42032b4d6dbfa36cacef9,39,39),(0xbdf47b800d35436114632f,39,47),(0x1da83d826904e1b511b7c,39,52),(0x55572c0b22976dfe5aa48d,40,58),(0x5ce2606b91db48832cd26c,41,48),(0x5216d0af030901e87101e,41,60),(0xd57db6bbedce1756b4a2fe,44,58),(0x12b1c4f508d1f650c40e5eb6,47,61),(0x242b6d293a515f7172fea24,48,48),(0x13d82b52d43570205c0226e,52,61),(0x32cde95fb46c27477a7e18c,53,60),(0x22943c48895245340b7c461,56,60),(0x224cde72e3a129ff6727c83,58,58),(0x728adeca93a09e8f4fab182,60,60)]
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
theorem conclusion : AffineWireTree.Solves t10331 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10331

namespace W113Vega13.C00.N10332
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10332
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10332.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xede42760f74c5fb18908,0x21011000011,[.raw 2 0x3f75ff5 25 0x13202053c053a05370534052c0a220420021d0211020f0f15]⟩,⟨2,0x1f39b8ecfe23e92c9ce4,0x1120100111100,[.raw 2 0x17df55f 25 0x53c053a05370534052c0a220420021d0211020f0f15013202]⟩,⟨2,0x8e5d0707a728cc0c478c,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x7eea1630bfedc1b0314c,0x1020110101100,[.raw 2 0x1fd775f 36 0x2de3a01e13464337d3204280127322401fa223220281e5a1801821004bf190135020b04]⟩,⟨2,0x3abb6508bf0cf54cff88,0x1001010101112,[.raw 2 0x1f77757 27 0x233c233a19394630232c0227101a04191412041114037817013b02]⟩,⟨2,0x1aa0253aafb50bccdb2,0x110211000110,[.raw 2 0x35f5fd7 6 0x12f02013102]⟩,⟨2,0x7a71fbbf7e98091c8e6e,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x48114e2556041cf47e96,0x110101010002,[.raw 2 0x35dddff 27 0x13b02233c233a19394630232c0227101a04191412041114037817]⟩,⟨2,0x19c9c8b2fbf3c89b830,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x480f50e26ea2d332326,0x1021001010001,[.raw 2 0x1f7ddfd 16 0x13a01350134020b08012f0222020306]⟩,⟨2,0x8fa69023db313056f8e0,0x2010010000111,[.raw 2 0x3df7fd5 10 0x138020134020b020306]⟩,⟨2,0x1ebb892f849afccb46,0x2110010000111,[.raw 2 0x35f7fd5 8 0x137020134020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10332.length) := [(0x13062f73b386783a45710,3,16),(0xab814c83b3f4a13ccc00,3,24),(0x1bed929c184cf82d0b50,3,25),(0x273ec93b7f3edb013318,3,44),(0xc93dca9b2a3a03ff3fa,3,52),(0x90600fb2f277b76333f8,11,31),(0x1246c8c63c621fd1cb5f8,11,36),(0x4a591033f113e1b6be8e6,11,47),(0x3834a1d1b20894df61508,11,50),(0x324fbf8ce0f98c93776,11,51),(0x373111edb7514046b972,11,57),(0x16d7f39459a1a3d72a502,13,48),(0x15731f5cbc59560b430a,13,51),(0x1419f1b42c0efa3c0b6a4,13,60),(0xea1413959490c519bf6c,16,35),(0x3426eb97f2f6abcf5a440,16,58),(0x34ceaae4c1842062cb2c,17,25),(0x332f8aaff72b34522058,17,36),(0x671ddda16ca2910793c,17,39),(0x68dc0aefb6eb35685df0,17,47),(0x3fe606b22587a4064868,17,52),(0x26ef5ed919423eeb8740,17,56),(0x26ea3defe0bebc96e200,17,60),(0x355d5df27d4ddc5b688e,18,52),(0xb51028cde4510a47b68,24,32),(0xd30f50a7d2c8075186dc,24,34),(0x3ebb20855262e2fd39a78,24,35),(0x1058de4f937d4a6d70e,24,39),(0x1c0632626824a7cb4b490,24,48),(0x6ebc16ee30225f92be7c,25,29),(0x5e99d1885e15c10eb604,25,34),(0xd9bf8a62fe751433b454,25,35),(0x17a5d9c65ee9fa8a7d02,25,39),(0x5ae5365b7f1bfa238716,25,51),(0x24f3e397ae81780efd742,25,58),(0x1e39eaf112ce35fc6af1c,25,60),(0x3a043fb0fa9fab8b10be4,29,47),(0x364d13b87fb9e21425d8,29,48),(0x14b48bc74fd92c9293c34,29,50),(0xc5e258fc6f7c51741c70,29,55),(0x17c2874e513e9c6e8a3b4,30,35),(0x107bd512feae2e405f228,30,60),(0x58a6164b1a3c529c31ce,31,60),(0x2cd016e273c68984dc4e0,32,36),(0x105540c08fa89e6097412,32,44),(0x40aed2d64eb328acca70,32,47),(0x15a30210372060088db5a,32,58),(0xec934306040189ab943a,32,60),(0x10ecca0a3587a71e059d7c,34,36),(0x777a9ad3e6328dca4b3b2,34,47),(0x4b9984049fb392a7ee5b6,34,48),(0xa8d107a37e1e04ceaf958,35,35),(0x8bef4f9f320823baba4,35,39),(0x7f3d821fdf70ab238fc14,35,45),(0x317439c28102694a37a4,36,38),(0x531f678e16b354b032cda,36,52),(0x148218ce7c8bd538b674,36,59),(0x16722d98a778aca93187,38,60),(0x110c1d884b98ac16b35,39,39),(0x3dcb24a57392c5614b1e,39,47),(0x17eff9abf948d29e072a,39,48),(0x1bb7dfa2e81518e9259e,39,57),(0x69ceb6ae8a05db679d79a,44,45),(0x6d655bff9e8b625cb4ca,44,48),(0x10e73663fa3fabcb00742,44,57),(0x981a3a8fb840edee4ad6,46,60),(0x12807d82292d4b228d454,47,48),(0x56cd165d82952dbd7ef23,47,58),(0x456d0ef8bfdadc6c9c7f,47,60),(0xf9e6a7db641b221b4382,48,50),(0x3e045d7f0662df5f7ef1,48,53),(0x355215ad1b11042b756c,51,55),(0x3d6b84ec0ee97581389b,52,58),(0x42dc1691d7c5cb8015ad,53,53),(0x23da766bb7b5d5cf08735,53,57),(0x3de2c5a098bcf53dc83c,53,58),(0x617edcc8de213b577f7c,55,55),(0x2e97825636889d4f3d1ea,56,58),(0x15382ca041b08ee6507c7,58,60),(0x37fafecfb36c8f4a89085,60,60)]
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
theorem conclusion : AffineWireTree.Solves t10332 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10332

namespace W113Vega13.C00.N10335
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10335
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10335.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x32961,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,39045,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020134020304]⟩,⟨2,890,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013402]⟩,⟨2,0x594a8,0x11021000011,[.raw 2 0x3d7dff5 10 0x13202013c0224020306]⟩,⟨2,74946,0x2010010000111,[.raw 2 0x3df7fd5 10 0x138020134020b020306]⟩,⟨2,76864,0x2110010000111,[.raw 2 0x35f7fd5 8 0x137020134020304]⟩,⟨2,39228,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020b04012d02]⟩,⟨2,0x23de1,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,47836,0x1101010121100,[.raw 2 0x177775f 10 0x13c0203040135022404]⟩,⟨2,1342,0x1100110121100,[.raw 2 0x17d775f 10 0x13c0224020306013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10335.length) := [(4295,0,0),(8695,0,1),(8900,0,2),(8611,0,3),(8599,0,4),(8374,0,5),(8561,0,6),(8529,0,7),(8568,0,8),(8745,0,9),(8546,0,10),(8794,0,11),(8489,0,12),(4368,1,1),(8647,1,2),(0x1db8ff,1,3),(8774,1,4),(8577,1,5),(8410,1,6),(8478,1,7),(8427,1,8),(8558,1,9),(8683,1,10),(8957,1,11),(8602,1,12),(35856,1,13),(3990,2,2),(8584,2,3),(8691,2,4),(8591,2,5),(8790,2,6),(8369,2,7),(8382,2,8),(8235,2,9),(9130,2,10),(9214,2,11),(8775,2,12),(4287,3,3),(8600,3,4),(8609,3,5),(8585,3,6),(8597,3,7),(8588,3,8),(8586,3,9),(8592,3,10),(8566,3,11),(8615,3,12),(0x5139c,3,13),(0x149504,3,15),(0x3a861,3,16),(0xadc8ea,3,35),(0x3a6125,3,44),(0x17d14c,3,58),(0x103ed4,3,60),(4298,4,4),(8403,4,5),(8138,4,6),(8640,4,7),(8521,4,8),(8600,4,9),(8913,4,10),(9633,4,11),(8520,4,12),(0x10d6f7,4,35),(4439,5,5),(8117,5,6),(8954,5,7),(8616,5,8),(8526,5,9),(8796,5,10),(9028,5,11),(8316,5,12),(4870,6,6),(8506,6,7),(8846,6,8),(8860,6,9),(8336,6,10),(7590,6,11),(8340,6,12),(0x18e947,6,58),(4339,7,7),(8576,7,8),(8502,7,9),(8545,7,10),(8323,7,11),(8666,7,12),(4397,8,8),(8539,8,9),(8564,8,10),(8289,8,11),(8801,8,12),(4228,9,9),(8794,9,10),(8693,9,11),(8711,9,12),(3999,10,10),(7820,10,11),(8651,10,12),(3943,11,11),(14089,11,12),(0x20ea9a,11,36),(0x2440ab,11,47),(0x14a585,11,52),(0x4082e2,11,53),(0x1d90c0,11,55),(0x102b94,11,56),(4365,12,12),(0xa6a92,13,51),(0x249d6,13,58),(0x2c94d,16,45),(15828,16,57),(0x4087b,16,60),(0x6c08f,17,36),(4572,17,47),(0x5ab87,17,56),(0xc39ff,17,58),(0x58f66,17,59),(14941,18,47),(0x5c04f,24,35),(0x608af,24,56),(0x5590b,25,34),(0x2ba25,25,35),(0x3ea4b,25,44),(0x2c3ce,25,51),(0xda0d4,25,59),(0x2d4e2,29,56),(0x12e3a3,32,36),(41682,32,53),(0x14325e,32,56),(0x205b2,32,58),(0x87724c,34,36),(0x990f3,34,47),(0x2eb5b0,34,60),(0x182250,35,35),(0xb2c31,35,44),(0x6a8bb,35,47),(0xb7214,35,50),(0x1fe310,35,53),(0xa2138,35,60),(29529,36,39),(0x45dfb2,36,44),(0x1c9568,36,51),(0x205743,36,53),(0x74130,36,59),(10357,38,56),(10929,38,58),(2416,39,46),(1085,39,50),(41600,39,57),(11800,39,58),(0x12ca69,44,56),(0x22461,44,60),(0x2690a,46,52),(0x148e03,47,51),(0xc39b3,47,55),(0x77627,48,59),(0x25dee,50,58),(8427,52,58),(0x53bf4,53,53),(0xacdc8,55,55),(0x5f285,55,59),(0x9576d,56,59),(0x1b295,56,60),(0x74647,57,58),(0xfd690,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1158,![22,2,-40,0,11,10,27,-16,-22,-22,22,-5,6]),(1799,![7,6,12,0,22,12,-5,-9,-11,3,-22,-40,8]),(810,![7,3,14,0,5,-40,11,-17,13,13,-7,17,25]),(2971,![2,-8,-9,0,-15,-9,40,-3,3,0,2,-26,-8]),(417,![29,22,4,0,33,2,9,-27,-40,-8,2,-12,-3])]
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
theorem conclusion : AffineWireTree.Solves t10335 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10335

namespace W113Vega13.C00.N10338
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10338
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10338.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1f1e0a18666441e1d2e40,0x11021000011,[.raw 2 0x3d7dff5 10 0x13202013e0224020b06]⟩,⟨2,0x5201a292c5f793bc0c8c,0x111021000011,[.raw 2 0x357dff5 10 0x132020b04013e022404]⟩,⟨2,0x15c64c1ef391d128c8dea,0x2010010000111,[.raw 2 0x3df7fd5 10 0x138020134020b020306]⟩,⟨2,0xc4e1755013c8e63ace0,0x1021010000011,[.raw 2 0x1f77ff5 22 0x13b02012a012901280127012614214620141a01af11]⟩,⟨2,0xcc4c4365e17e0f09954,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020b04012d02]⟩,⟨2,0x27a4ec5d13482e7994ea,0x10012001111,[.raw 2 0x3df7f55 10 0x1390203040134020b04]⟩,⟨2,0x9a4b96c8e88602b9140c,0x2110010001111,[.raw 2 0x35f7f55 8 0x137020304013402]⟩,⟨2,0xaa42d4d4e48ebde727d6,0x1000110121100,[.raw 2 0x1fd775f 10 0x13e0224040135020b04]⟩,⟨2,0x1f48eb5a9e88982888462,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13e0224040132020b04]⟩,⟨2,0x1a0b434ed6a536d38dec4,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0xe69619f8ed40c32d26a6,0x1001010111200,[.raw 2 0x1f7757f 8 0x13e020133020b04]⟩,⟨2,0x23b98b52f30b28da65b12,0x11001020011,[.raw 2 0x3d7dff5 10 0x13502013e0224020b06]⟩,⟨2,0xa38d4049094ebec8f7b8,0x111001020011,[.raw 2 0x357dff5 10 0x135020b04013e022404]⟩,⟨2,0x15579300d9ff696acc9c4,0x1010010000121,[.raw 2 0x1df7fdd 8 0x13802013a020304]⟩,⟨2,0x147ac74ae5c8e5dbc69d8,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x52eacf902657db29cda2,0x10101020011,[.raw 2 0x3dddff5 10 0x135022404013e020b04]⟩,⟨2,0xf5a045f36114f228cb52,0x110101020011,[.raw 2 0x35ddff5 10 0x1350224020b06013e02]⟩,⟨2,0x13da3750a1e085363b9fe,0x110211000110,[.raw 2 0x35f5fd7 6 0x12f02013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10338.length) := [(0xeb26ae2d116b6efd8090,11,38),(0x144f23b5f79559b137ed60,13,35),(0x64b8b1b4e40eaa0340bfe,13,55),(0xbf79e866c3e7573143c80,13,60),(0x83efe7d9e713aa5edc80,14,55),(0x3fafa1f67cb11e14dbbea,14,58),(0x6adbd02c97dc10bb950,15,32),(0x3342bdfad98b478d9d2c,15,35),(0x61115bcc230778c699d8,16,33),(0x4f9fa637deab48ba426f8,16,35),(0x2cbf39b18aa0bd4f441b0,16,56),(0x914f00899da9e2966d8a,16,62),(0xd3c19328d43de461a42,17,39),(0x40efe9fd2fe7b98262f64,17,52),(0x1259f9aa9071091c7f76a,17,55),(0x4f359f7576f51a8c867ca,17,58),(0x362fb7f3c07390206b710,17,59),(0x5a39f5446c383ca2da42a,17,61),(0x1b47c1b16a8087eb3076c,20,35),(0x1f966800ae293c1822624,22,36),(0x24c6c1c69776a769596d6,22,60),(0x26ffc2d4551214373e0a4,24,24),(0x5024ca7dfa3ab0512724c,24,36),(0x892e1e0270f3106d6c52,25,44),(0x460b174bb8e975e5fc736,25,53),(0x11b2bb8c16398522177d4,25,59),(0xc0c6f5df0efaa355a62c,25,60),(0xe97b50ea2e0e64b5b81e0,26,35),(0x273a24cf991098c621c74,27,36),(0x7b83cd39c2e835d6ed158,28,35),(0x7bf5564580e84e44542a0,28,36),(0x2d7320a418faeb40ce514,29,55),(0x449a59472c9cd28537258,29,56),(0x588a6fcd4f32eb7b533be,29,58),(0x5368d88a70d8d81574e04,30,35),(0x27d3c1815574b42583c8e,30,60),(0xa115d279e960bb88e218,32,32),(0x13b4e817dc4f80bfe81ec,32,33),(0x82b9625f3d8df04ef56b0,32,36),(0x27e01baf4542bb3e32592,32,53),(0x296406649032361160b9c,32,56),(0x59adc791c81106a3e4d8e,32,60),(0x427ffc4a417dc6c1b44c4,33,55),(0xc34da29204e4bb10b428,33,58),(0xa3d4a8070a448d51d02a,33,59),(0x145d1118309bd474177be,33,60),(0x1da6f32c7fd63273230e,35,40),(0x483022b3ca74516c2830,35,41),(0x1801cdaa99689069abb2,36,38),(0x13231021d44088b249f,39,39),(0xe79ab771afea6b8de184,39,46),(0x4a37b233ea7288e8c4c8,39,48),(0x74f0a90b87fe78ff075,39,55),(0x839b0348724f10fc5a4e,39,57),(0x4a9a7cbd09998f77346c,39,58),(0x5e94aff11a39477fc8eb,39,60),(0x850b3263516794c11e7,39,61),(0x29f0e3df2cb79f2526da,40,48),(0x154cc9241b30453efda2,40,60),(0x4badc9af9657572759b9,41,60),(0xc8c256c29afdd3cf9cd,42,56),(0x474512c2c3a6d085bde3a,44,61),(0x4990d779e5d397dbf9f62,45,45),(0x146cd92ff53dcd76735f4,46,47),(0x65df48a7b70e5cc4638a5,46,59),(0xb4cdeac0b716b6466eca,47,47),(0x442996386d0f663324a8e,47,48),(0x10e5750b3904f6a0ef48e,47,57),(0x3883b89a6a42b3fc32e94,53,53),(0x5628d9a78c85a4a544087,53,58),(0xb5d43a628030ee3d906c4,53,60),(0xd3850a77718fca02fcb9,55,55),(0x10dd36c94897c1c9bd0d9f,57,59),(0x34b777b16b627a8917930,60,60)]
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
theorem conclusion : AffineWireTree.Solves t10338 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10338

namespace W113Vega13.C00.N10340
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10340
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10340.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x69ddd1ef186d8592,0x1012010000011,[.raw 2 0x1df7ff5 25 0x13b02053f053e05320a300620021d04180811140b0a031915]⟩,⟨2,0x23f78853cce7993c4,0x1021010000011,[.raw 2 0x1f77ff5 22 0x13b02012a012901280127012614214620141a01af11]⟩,⟨2,0xa76b24e0d3b68c2,0x1010010000211,[.raw 2 0x1df7ff5 25 0x13802053f053e05320a300620021d04180811140b0a031915]⟩,⟨2,0xbbdf0fc3d312928,0x1010010000112,[.raw 2 0x1df7fd7 21 0x13802053f053e05300220021c021804120a0b0f11]⟩,⟨2,0x2c3c4beb0b27ecbe,0x2010010000111,[.raw 2 0x3df7fd5 10 0x138020134020b020306]⟩,⟨2,0xbcae8177e7fe3e0,0x10012000111,[.raw 2 0x3df7fd5 10 0x139020134020b020306]⟩,⟨2,0x78ec217793f006ac,0x110201000011,[.raw 2 0x35fdff5 22 0x13e02012a01290128012701261421141a461801af11]⟩,⟨2,0x383518afb1a400f2,0x110101000012,[.raw 2 0x35ddff7 21 0x13e02053805300f2d0221022002180211020e0f11]⟩,⟨2,0x159dbe040491b4cf8,0x120101000011,[.raw 2 0x37ddff5 23 0x13e02143b05370535052c01260a230a20081a04181e13]⟩,⟨2,0x4e6fe88aeee43f0e,0x1001010211001,[.raw 2 0x1f77d7d 27 0x12d02283e233a3c3805341e3002270a2320200613041102105a17]⟩,⟨2,0x2e242e2f4bc9c41e,0x10101000112,[.raw 2 0x3dddfd7 8 0x13302012d020b04]⟩,⟨2,0xb66b8ecf80fc9ba0,0x11011000012,[.raw 2 0x3d75ff7 8 0x132020136020b04]⟩,⟨2,0x9cfba8ba5bf856da,0x111011000012,[.raw 2 0x3575ff7 8 0x132020b04013602]⟩,⟨2,0xc9d32c471e208604,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10340.length) := [(0x2c8e30f6549ff368,11,22),(0x22f09c64b2a0e0f8,11,26),(0xda383496967ea6de,13,63),(0x23c0e4b6412bd1e4,15,15),(0x67921362acecdd48,15,32),(0x117150959c5bf46f4,15,56),(0xa8ca8bb544bec50,15,63),(0x2ca70f95168468ee4,16,35),(0x26c4cb0f5fc8874e,16,56),(0x4ed5930c4ea1a06a,16,57),(0xcf7059080acf108,17,39),(0x3fb9bc0ce9614aeae,17,52),(0x34ad8d60d5aae9b4c,17,55),(0x1c275d1cb29d16f46,17,58),(0x104fa5bf1fa07e476,17,63),(0x4178a9859fe129b2,18,58),(0x124a105c2c5e4bc0a,19,62),(0x2793671bbccea23e6,19,63),(0x24c0582c8c4b53a3e,20,55),(0x27a7f664be68f18be,20,63),(0xd928e51daaac876c,22,36),(0x193077a657b71a556,22,63),(0x2f9b7463aea318de,23,59),(0xe0bfafb678722dd0,24,24),(0x4f3f1586c68abbd4,24,38),(0xfbef1f2f5b665fea,24,47),(0xe3027ad50525c0e8,24,50),(0x66e0dfd5b78559da,24,59),(0x1dd77608bf1e389c2,25,44),(0xb55d1801b7ac95d4,25,58),(0x2b8b31d891aabf37c,25,59),(0x6868d44e995565c9c,26,35),(0x2b1db774a75f9652a,26,55),(0x2507cba98a93bd1e,26,63),(0x373de6ffd120c6b4,28,35),(0x4e9edfe69893b7ea,28,63),(0x58b5e8f306e788a1c,29,36),(0xf5ae8393c24cb17e,29,47),(0x3dca819ab0ccc2e6,29,63),(0x1f027246fc793476,30,56),(0xb4a5f19577793016,31,56),(0x14a4b8b3d0c3e8408,32,32),(0x2b216f29151329a60,32,34),(0xa0108250e91b0499c,32,35),(0xd047926f7d3d741ec,32,36),(0x34c5b7382df792888,32,47),(0x1a06ce7fd2cba648e,32,62),(0x6dce5167a9252abde,32,63),(0x498732a1be3af65ac,33,35),(0x2baae3a8d73b54b8,33,36),(0x54c0ffbc06a2b8b8,33,47),(0x4129f9d79369e7598,33,55),(0x49645ac341ad6a8a,33,62),(0x11201dc3bfb8abe70,33,63),(0xc210f359b3875272,34,38),(0x112046b8e7ff3f74,34,40),(0xaacb20bb6845ace,35,40),(0x9586de46054ff9e2,35,41),(0x41ada83e99699512,36,39),(0x2b710ec04de325fe,36,40),(0x1b3fdb9a88c22208,36,44),(0x299f12871043695b,38,55),(0xef61ed70ef25bc6b,38,62),(0x3ce744c4ce348310,38,63),(0x1d4a40c8777212c,39,39),(0x1027cac5019cbe81,39,52),(0x2f86193283f8011d,39,55),(0x25ea619c62e155de,39,62),(0x26c95599b5d57ed0,40,56),(0x2a7968b804cb6754,41,55),(0x348f4ba471ce241a,41,56),(0x1dbc1fb49a91ba02,41,62),(0x2813a432dba9abc4,42,55),(0x1c6735eba78408c7f,46,53),(0x1e5c6611ed2ff8971,46,58),(0xa6230aac5897ff5d,48,52),(0x1af783c93b03de4ed,48,58),(0x28223fe10ae5586be,61,61)]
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
theorem conclusion : AffineWireTree.Solves t10340 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10340

namespace W113Vega13.C00.N10341
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10341
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10341.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x3eb0b31ecf7340bd59e54,0x21011000011,[.raw 2 0x3f75ff5 10 0x13202013f0204020306]⟩,⟨2,0x82974c0017a117034296,0x110101000112,[.raw 2 0x35ddfd7 23 0x53f0f3e05370a330530052e0421021b04112313012d02]⟩,⟨2,0x9dbae3c21a7e63120a4,0x10101000112,[.raw 2 0x3dddfd7 8 0x13302012d020b04]⟩,⟨2,0x9ac691817313b45e4ce4,0x1001010211001,[.raw 2 0x1f77d7d 31 0x12d021e3f0a3e2d3a193919330530052e0127282304210820021108105a1b]⟩,⟨2,0xc6df9b88a1ddbbc2fd6a,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013e02]⟩,⟨2,0x1095866fff308f33010dc,0x1021010111100,[.raw 2 0x1f7755f 23 0x143b05370535052c01260a230a20081a04181e13013e02]⟩,⟨2,0x3cc63061dab382403e20,0x1101210110100,[.raw 2 0x17775df 17 0x53f052e021d02190618140b0a0d013c02]⟩,⟨2,0x1289672b2f0ff355cb374,0x2110010000111,[.raw 2 0x35f7fd5 8 0x137020134020304]⟩,⟨2,0x12e97a43d22b9816eafec,0x1021010000011,[.raw 2 0x1f77ff5 22 0x13b02012a012901280127012614214620141a01af11]⟩,⟨2,0x52dd016f5065eb41a520,0x1121010000011,[.raw 2 0x1777ff5 25 0x13b020b041e3c0a380f3502212220061912180815020f4b13]⟩,⟨2,0x13e6cd71fcb2f75867730,0x2010010000111,[.raw 2 0x3df7fd5 10 0x138020134020b020306]⟩,⟨2,0x2f9bf692d5b1e89a44338,0x21001010011,[.raw 2 0x3f7ddf5 12 0x13502013f012f012d020308]⟩,⟨2,0x9ccc8940cf255b137c2a,0x110211000110,[.raw 2 0x35f5fd7 6 0x12f02013102]⟩,⟨2,0x920ebee87fcc691879c2,0x110101200110,[.raw 2 0x35ddfd7 31 0x1e3f0a3e2d3a193919330530052e0127282304210820021108105a1b012d02]⟩,⟨2,0x32c8863bfdbf8620b3cc4,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x401863463d7b216b6a20,0x10012000111,[.raw 2 0x3df7fd5 10 0x139020134020b020306]⟩,⟨2,0x193bb72b699c5897bb976,0x110201000011,[.raw 2 0x35fdff5 22 0x13e02012a01290128012701261421141a461801af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10341.length) := [(0x1ed8f43a2b4c8fec94e84,13,48),(0x28acd72d338248d77996e,13,53),(0x1b5ddec61f6a98a59794c,14,56),(0x47a4ec404503bed5f4c90,15,35),(0x180704b60068545d338e4,15,45),(0x17933ff8c7fa464e36d6e,15,56),(0x131dd77f29fdbed6f3c48,15,60),(0x89f40281afcdf93bca1c0,16,35),(0x112743589509726c509a0,16,36),(0x112175c678aa8ce1c2bea6,16,46),(0x6477f3e6c56a651726bac,16,55),(0x257598d95061fab7d4140,16,56),(0x576f2453ad1d8ca7e3b9c,16,60),(0x24d1d0dadff76eb92818,16,61),(0x1cea77ba1f467e75818b4,17,25),(0x131579bf871636b23a80,17,39),(0x363dee63eb1a9bea9bb52,17,47),(0x1b45169376c8501c8070e,17,56),(0xb3297e2f162f103528ac2,17,58),(0x5ac156af280cf7eefc480,17,61),(0x5491fc886f1a5b78e8120,17,62),(0x5442b7cc4043067a5cb38,18,56),(0x245f623d9696f46aa6e0,19,62),(0x21c6f147c37bc40970566,23,62),(0x308d13673c5554228ee38,24,24),(0x23205a73912cc6c0401e,24,48),(0x7ab1a19bb22bbd244f406,24,59),(0x50a32c171cc34cb2bd24,25,32),(0x49b1d489773288cb3d890,25,35),(0x8f0e292550b86a5855f0c,25,44),(0x40930ac927ba75d3940fc,25,53),(0x10646ecf1a18a569edbcc,25,60),(0x266b59a6c1d13e8108b44,25,63),(0x10fd65a59c8b74414c8b04,26,35),(0x9556f9bc557f7514956e,26,55),(0x9faca363d10402bd7d076,29,46),(0x82b60d87b0aabfda25b2,29,48),(0x8281fc959f0b84c85ea2c,29,50),(0x80cbb96f4b184aeb10e,29,57),(0x1f3c2d32735cdead66ffa,29,58),(0x209ca6389de5d74e8f9fe,31,59),(0x2ebcf17c32e57c2c73004,32,32),(0xb3888d5dc73b3c7fe994,32,35),(0x1046fe2f9f840db950539c,32,36),(0x1108c05b691325f5cefd2,32,58),(0x591f62ba6424d355b99dc,32,60),(0x6556a7dbb46f7895b11e,32,61),(0x6c17d2c549ea1e6ecc8d0,33,55),(0x1e5e51deedcc4cb7d75e4,33,62),(0x8c0de8c9f3213a3a2a46,36,39),(0x64d4928b0367150c9d52,36,40),(0x1061a6c6096901fc7111ce,36,63),(0x29fe67896e06594ab3c0,38,48),(0xcb2f9e36174d75db2e6a,38,56),(0x65a068c11ef126b969d,39,39),(0x32c290f9f0666fa04907,39,47),(0x20bef61aa0532cd45953,39,61),(0xaa528fa102a7d26109a,39,62),(0xdb1eb002bdd44d0865b,40,59),(0x5e51026d0f2bbeb5af90,42,62),(0x56dc3b24e87575d2dca03,44,46),(0x1e19cfc763697836e6c2c,45,45),(0x37ca84d6b8e5f78b04874,46,53),(0x5a6aa8c3324ba4c92dd35,46,58),(0x4b947c039e44519edd21b,47,48),(0x1b7b84d74444b5d2d9612,47,63),(0x1315c4da083892bc7a3800,48,50),(0x170d0fecec83e5c3b30b2,48,59),(0x1979d49456a34f1f28a82,51,62),(0x5c59d6cd7b23342b274ea,53,53),(0xaf83cf6e83dd1bea1e5d6,53,61),(0x2d4798098fe8e085fe11f,57,63),(0x5d798eca4d42a6374e221,60,60),(0x9d821e54bfc566887d7d3,60,61),(0x2887db08bb87ac9ac51b6,61,63)]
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
theorem conclusion : AffineWireTree.Solves t10341 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10341

namespace W113Vega13.C00.N10342
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10342
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10342.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x3a5ba162cc489dd268e,0x21011000011,[.raw 2 0x3f75ff5 14 0x13202013d020c020b020402030a]⟩,⟨2,0x259c6e1b35285a849e6,0x121011000011,[.raw 2 0x3775ff5 14 0x132020b04013d020c0204020308]⟩,⟨2,0x222c08946ccff790fe8,0x1021011000011,[.raw 2 0x1f75ff5 12 0x12b02013d020b0204020308]⟩,⟨2,0x2cf3c2c090227cd15a0,0x20110101100,[.raw 2 0x3fd775f 14 0x13d02070203060135020c020b06]⟩,⟨2,0x1e5d0d81e10989d4e6c,0x110101000112,[.raw 2 0x35ddfd7 21 0x53d0a3c0a3705300a2e0a24041d06111411012d02]⟩,⟨2,0x1f6381cfacea8043f6c,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x5d71cc02fee56e03d8,0x110101200110,[.raw 2 0x35ddfd7 31 0x193d053c0f3a0f370a2e01270a2306210420021e0419041302112d1b012d02]⟩,⟨2,0x1d9f8c1bd1d482ae9f6,0x121001010011,[.raw 2 0x377ddf5 34 0x135020b043c3d283c503814365f2d0327042646240820081f08180217121001b41b]⟩,⟨2,0x3783ff0358953463908,0x1001010210011,[.raw 2 0x1f77df5 16 0x13a0138012d06013d020b0206020308]⟩,⟨2,0x298afdf6d16bad4dfcc,0x110211000110,[.raw 2 0x35f5fd7 6 0x12f02013102]⟩,⟨2,0x3a65f7f03cb7c8aef18,0x2110010000111,[.raw 2 0x35f7fd5 8 0x137020134020304]⟩,⟨2,0x38d31fe1c2ac969b440,0x1001210110100,[.raw 2 0x1f775df 17 0x53d052e06180213020d0a0b013c020b04]⟩,⟨2,0x460536069f09be5d12,0x1101210110100,[.raw 2 0x17775df 21 0x53d053a0537052e06180212020d0a0b0a11013c02]⟩,⟨2,0x1bbd3d3752fde0d83b4,0x1021010110100,[.raw 2 0x1f775df 23 0x193d0537053501260a23081a04180a0d1e11013c020b04]⟩,⟨2,0x122277a75868a644482,0x1121010110100,[.raw 2 0x17775df 23 0x53d1937053501263223081d0c18020d140b1e13013c02]⟩,⟨2,0x7772df1a122488486c,0x1001011210011,[.raw 2 0x1f75df5 26 0x12a01290128012701261421141a461901af11013d020b020306]⟩,⟨2,0x44bfb848c7b8773c16,0x1001011210001,[.raw 2 0x1f75dfd 16 0x134012e012d06013d013a0137040308]⟩,⟨2,0x2985d55e9cc04214666,0x10012000111,[.raw 2 0x3df7fd5 10 0x139020134020b020306]⟩,⟨2,0x5c356cbbff9ec76bde,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020134020304]⟩,⟨2,0xbb932b9173d884670,0x1021001010011,[.raw 2 0x1f7ddf5 14 0x135020c04013d020b0207020308]⟩,⟨2,0x63960bc0cdb21cf43ba,0x10100201100,[.raw 2 0x3ddff5f 31 0x13d0203040a3a0a370a30052e061e041a0e190a120211040f0a0d1e0b3719]⟩,⟨2,0xafa2a13f5fb5822188,0x10101201100,[.raw 2 0x3dddf5f 14 0x13d0206020306013a0137012d06]⟩,⟨2,0xbbfd2aced57221729e,0x110101200100,[.raw 2 0x35ddfdf 12 0x13d020b020606012d020104]⟩,⟨2,0x705f6449b395bd326a,0x110101201100,[.raw 2 0x35ddf5f 16 0x13d020b0206020308013a0138012d06]⟩,⟨2,0x4ba9675f66385af2a94,0x10201001011,[.raw 2 0x3dfdf75 21 0x13c02053d053a0537052e06180212020d0a0b0a11]⟩,⟨2,0x11a559007442d40b35e,0x110201001011,[.raw 2 0x35fdf75 17 0x13c020b04053d052e06180213020d0a0b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10342.length) := [(0x362b10f8ab196ad2462,3,39),(0x862ff63090ff15e0c7c,13,17),(0xa4a1bc7cb523c4d660,13,29),(0x1d3bc2108f47b37cbe0,13,33),(0x75c9b8b896a4614d8f8,13,44),(0x4618ac03ba904fe2eb6,14,47),(0xd9496497293a0b53ba,14,58),(0x31e56f40771677cc288,14,59),(0x31a31e4c6f09dd74f50,15,55),(0xc1802d57ae24696e048,15,61),(0x53ba81594aa7bf92410,16,35),(0x628bb127c73bab364a,16,46),(0xd6647a5758fe65a1792,16,55),(0xff1211adcd23761d780,16,57),(0x1db916f5fb084eba570,17,25),(0xb959a17b2e909eea3d4,17,36),(0xa2c764643bb0136978a,17,47),(0xb7c98d267cd605267a4,17,52),(0x42f58e7f76f823d7c16,17,55),(0x7e239314b440b2434ae,17,58),(0x46170d3c12730424e0,18,25),(0x1571437ed884d1bd840,18,52),(0x1ce768c60f096b6131c,18,58),(0x5acc69430da6a786dba,19,60),(0x4074f731aac522f233a,21,56),(0x439200c36737ab9c070,23,59),(0xc075ce2192d1c60b4f4,24,35),(0x11487c4638d66207c5e,24,38),(0x14b09960131f0256ff3e,24,44),(0x73e53922b27263566ac,24,48),(0x19f17cdb227bf5c49ea,24,59),(0x80103164804a40c2e1c,24,61),(0x114c37a75e2285119f76,25,48),(0x6daa8b0a426f59e9800,25,56),(0x344bd312b9c6b819ca,26,44),(0x3575e05416d6b922732,26,55),(0xa2f1c938383c549dee,27,59),(0x5ef374700f78a7dfec,29,29),(0xc324c470ff3ca0049ee,29,46),(0x9bdea57b364108bdfcc,29,50),(0x173ea4ea2027a06af14,29,53),(0x16169732427ff8ea1356,31,61),(0x541ba264011e3610e7c,32,32),(0x8dfd6e23dca9c1ee02e,32,60),(0x22e930d92a0cc0f2fdc,32,61),(0xff6f23e0879c8590c8c,33,55),(0x8db9ecfb35283bbd5a6,33,60),(0x5a31766ce34e5f2fd0,38,44),(0x17c718c18a7a2914f37,38,55),(0x161c23e14adb76d9af0,38,61),(0x14ba6f40a9e78374142,39,47),(0x13c761937577e7048c2,39,48),(0x5200e185ef4f4dca09,40,60),(0x2810d52ab9b8da3c27,40,61),(0xe85bdce6a57e1a95bc,41,56),(0x81c19b002320149e2,41,60),(0x116e5f9351e40bb9b8,42,56),(0xc80dbe86fae90785ce9,45,45),(0x71c530630b5dfb14fc1,47,48),(0x33eb17346fb5ef246ce,47,61),(0x5385cb472bcd3260628,48,50),(0x1556dfca912f1df3461d,50,50),(0x1f76c90cb138ab2d199,50,59),(0x1daab374950b95935159,52,52),(0x1ffaad895fbbba59168c,57,59),(0xafba2a205d0c88fca3e,60,60)]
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
theorem conclusion : AffineWireTree.Solves t10342 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10342

namespace W113Vega13.C00.N10344
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10344
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10344.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x7afee,0x11012000011,[.raw 2 0x3d77ff5 8 0x13202013b020c04]⟩,⟨2,0x36d94,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,6893,0x1101010111002,[.raw 2 0x177757f 8 0x12d020b04013302]⟩,⟨2,74531,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020b04012d02]⟩,⟨2,77108,0x2010010000111,[.raw 2 0x3df7fd5 12 0x13802013b0134012c020b08]⟩,⟨2,12995,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13702013b0134012c06]⟩,⟨2,56581,0x1020010000111,[.raw 2 0x1ff7fd5 21 0x13802053a053405320a2c0620021c0218140b0f11]⟩,⟨2,22085,0x1010010000112,[.raw 2 0x1df7fd7 12 0x13802013b01320131020b08]⟩,⟨2,9261,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,12096,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10344.length) := [(738,0,0),(1923,0,1),(1561,0,2),(1931,0,3),(2027,0,4),(2013,0,5),(1604,0,6),(1541,0,7),(1176,0,8),(1209,0,9),(2083,0,10),(1602,0,11),(1545,0,12),(653,1,1),(1798,1,2),(1204,1,3),(1074,1,4),(1026,1,5),(1591,1,6),(1808,1,7),(2231,1,8),(2162,1,9),(1020,1,10),(0xfdd01,1,11),(1734,1,12),(787,2,2),(1801,2,3),(1850,2,4),(1834,2,5),(1631,2,6),(1558,2,7),(1365,2,8),(1412,2,9),(1864,2,10),(1617,2,11),(1588,2,12),(587,3,3),(1029,3,4),(1023,3,5),(1615,3,6),(1801,3,7),(2328,3,8),(2246,3,9),(977,3,10),(1660,3,11),(1779,3,12),(0x53397,3,15),(0x2b4e40,3,35),(0x118c12,3,44),(43837,3,58),(427,4,4),(824,4,5),(1605,4,6),(1834,4,7),(2567,4,8),(2410,4,9),(778,4,10),(0xed593,4,11),(1796,4,12),(0x326a9e,4,35),(0x138002,4,44),(0xa5371,4,53),(410,5,5),(1641,5,6),(1838,5,7),(2616,5,8),(2503,5,9),(682,5,10),(1681,5,11),(1790,5,12),(834,6,6),(1639,6,7),(1674,6,8),(1687,6,9),(1595,6,10),(1652,6,11),(1657,6,12),(793,7,7),(1381,7,8),(1442,7,9),(1856,7,10),(1595,7,11),(1550,7,12),(0x583a5c,7,44),(295,8,8),(732,8,9),(2655,8,10),(1622,8,11),(1487,8,12),(430,9,9),(2508,9,10),(1613,9,11),(1514,9,12),(312,10,10),(1671,10,11),(1756,10,12),(836,11,11),(1617,11,12),(0xd7d88,11,13),(0xa5d0a,11,25),(788,12,12),(0x2bccf5,12,59),(68052,13,55),(0x1e9b2,14,55),(0xcef68,14,58),(0x4f137,15,48),(2179,15,51),(90508,15,56),(79055,15,59),(65682,16,48),(0x492b5,16,59),(19836,17,60),(0x5c332,18,60),(0x1f54a,19,24),(0x6a49d,24,44),(89721,24,48),(0x45e98,24,51),(0x9b857,24,58),(0x28723,27,56),(0x2165c2,29,36),(0x27837,29,47),(95717,29,55),(0x2f457,31,56),(0x23d9d8,32,36),(0x20373,32,53),(0x6e98a,32,55),(0xada1b,32,59),(0x214a72,34,35),(0x4086d8,34,36),(0x37777,34,48),(0xa4dd7,34,59),(0x1e7b1b,34,60),(0x1f3056,35,35),(0x4401a1,35,36),(0x586ba8,35,44),(0x94d61,35,49),(0x2155cb,35,52),(0xf8b0c,35,53),(55499,36,39),(0x7da8ec,36,44),(0x11ff96,36,51),(0x3338ad,36,52),(0x24ef8,36,53),(0xe4fea,36,55),(0x45345,36,56),(72938,38,56),(13240,40,56),(7189,42,56),(49160,44,47),(0x13a451,44,60),(0x52acc,45,58),(0x72f64,46,58),(0x76e90,47,48),(0x52850,47,55),(0x57f81,48,58),(0x2b7d5,49,60),(0xae2c7,50,50),(0x8b82b,51,56),(0x1e72ba,51,60),(0xa7160,52,59),(0x35293,53,53),(0x7e982,53,58),(0x68bbc,53,59),(67744,55,55),(0x156bdc,56,56),(0xcaa24,58,59),(0x44cb1,58,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x658fa,![0,1,1,1,1,-1,0,-4,0,0,0,0,3]),(431,![17,-24,9,-26,-34,-36,-1,9,40,35,-39,1,6]),(4379,![4,-3,0,0,3,-2,-4,-2,1,-1,3,0,-2])]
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
theorem conclusion : AffineWireTree.Solves t10344 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10344

namespace W113Vega13.C00.N10345
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10345
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10345.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x62653614d13102e316,0x1120110101100,[.raw 2 0x17d775f 33 0x2c53c02933b058a37323632301a281327141f6e1814126e10500f08e519013502]⟩,⟨2,0x3df1308056346e3182,0x21011000011,[.raw 2 0x3f75ff5 12 0x13202013c020c020b020408]⟩,⟨2,0x13d35c112f0a28fb4a,0x121011000011,[.raw 2 0x3775ff5 12 0x132020b04013c020c020406]⟩,⟨2,0x210554e67c3a64a01a,0x11012000011,[.raw 2 0x3d77ff5 8 0x13202013b020c04]⟩,⟨2,0x81ccae299690ceef0,0x111012000011,[.raw 2 0x3577ff5 14 0x132020b04023b01380134012c08]⟩,⟨2,0x675b31e43f227c4,0x1120100111100,[.raw 2 0x17df55f 12 0x13c020c020b020408013202]⟩,⟨2,0xf194e9d2cc8109d04,0x1001010211001,[.raw 2 0x1f77d7d 29 0x12d02143c1e3a0538143705340f330f2e01270a241423082004133719]⟩,⟨2,0xa784b4aa406b4cda6,0x10101000112,[.raw 2 0x3dddfd7 8 0x13302012d020b04]⟩,⟨2,0x354bc1c56da87c4296,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020b04012d02]⟩,⟨2,0x40c9008886c07540a0,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0xe62e8f77f9aa226f0,0x1001011210011,[.raw 2 0x1f75df5 24 0x12a01290128012701261421141a461901af11013c020b04]⟩,⟨2,0x603090d21d3ed5b54,0x110101200110,[.raw 2 0x35ddfd7 29 0x143c1e3a0538143705340f330f2e01270a241423082004133719012d02]⟩,⟨2,0x28b1aa4bffc1feddca,0x2010010000111,[.raw 2 0x3df7fd5 12 0x13802013b0134012c020b08]⟩,⟨2,0x6d17c2e3cf7d65954,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13702013b0134012c06]⟩,⟨2,0x37c1bd505fb7edd726,0x1001010210011,[.raw 2 0x1f77df5 16 0x13a0138012d06013c013b012b020b08]⟩,⟨2,0x1ee06db4ffd417e2a0,0x10012000111,[.raw 2 0x3df7fd5 12 0x13902013b0134012c020b08]⟩,⟨2,0xb08de1a4b0024784c,0x10012001111,[.raw 2 0x3df7f55 12 0x13b0139012c060134020b04]⟩,⟨2,0xc5768652eb50cf364,0x1101011210011,[.raw 2 0x1775df5 17 0x53b0530021902120210040d0a0d013c02]⟩,⟨2,0x23c0f641258ae6dee,0x1010010000121,[.raw 2 0x1df7fdd 10 0x13802013b013a012c06]⟩,⟨2,0x127c7c46ee8d0fa354,0x1101011210001,[.raw 2 0x1775dfd 14 0x134012e012d020b08013c020104]⟩,⟨2,0xb9918a135a2c8695e,0x110101201100,[.raw 2 0x35ddf5f 16 0x13c013b012b020b08013a0138012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10345.length) := [(0x119efd3aa803482c98,1,17),(0x61e3b094a628983e0,13,33),(0x4bd27b5ab9d4c3b798,13,59),(0x2658dc17f3ea107e0c,14,44),(0x100c69a495cc968a750,14,47),(0x179868afc53ebcde2,14,55),(0x1c931ef2fb32e89984,14,58),(0x1090374817bbe68d930,15,56),(0xdefc20951397ad35b8,15,60),(0x51321a1c4aa763ff14,16,35),(0x11b3509cf47f8a23504,16,56),(0x1ef7cc43351c95ea54e,16,59),(0x48b4cbc7e0a092ce18,17,17),(0x10338ab0c6951ceab0,17,33),(0x711ab09de0f3cd2130,17,36),(0x77213783975d5ea0e,17,47),(0x8b799fabe304fad7e0,17,56),(0x13b516d10c288151b2e,17,58),(0x102096b2e6b01bb9e98,18,36),(0x78ddf20c0c5ed26c6,18,52),(0x224d0c8501fe33f5c,24,29),(0x2086f95dc49ec85be8,24,33),(0x2aa8c66da02f1ad03e,24,46),(0x125ce9dbe2a3b790566,24,48),(0xfe18f9a6adb1631098,24,53),(0xe99a9c58d0a8588a70,24,60),(0x2a68ca4b7924f10088,25,25),(0xff44518ebbe5e749f4,25,35),(0xd0ade37df721eb8fc2,25,44),(0x343a37c81e620f1c2c,25,58),(0x7ed20e1d6d8b6a51ce,25,60),(0xe7fdab4985798c13fe,26,44),(0x125db18f2cd30c73a02,26,55),(0x2f23b4cf3e5755cd98,26,56),(0x36187f382419d42cb8,29,29),(0x1c4460074b3bacd620,29,31),(0xff0dfebae9963e5b7e,29,46),(0x5cf082c723ced35a34,29,47),(0x93da49139451a1e68,29,50),(0x291fd4380c291a74a,29,57),(0x8ecc73b1e55617b5e4,30,44),(0x1bcad1f07adabbddb8,30,60),(0x2eb2c66cd945e61a30,31,44),(0xaae2811fa4b61debe0,31,53),(0x5c6fe7e454ec8ec87e,31,55),(0x6235c195b5bfcc16ae,31,58),(0x95df864f59ad61bf32,32,59),(0xa80afb22d4e016b134,33,53),(0x327a4a3b9b543033a2,33,55),(0x13cc66c5fff9979522,36,38),(0xecbe7077d214f2842,36,39),(0x1874730dcc5bdf5394,36,42),(0xf0cd014df44e91ddfe,36,52),(0xa193f04a1552d4fae,38,44),(0x587fd37661afe5a5,39,39),(0xd52b77a0bc95dd578,39,44),(0x466973605e23ecde2,39,47),(0x477a27722f6036557,39,55),(0x30941bc9abf9e74e,39,56),(0xab77399e4bcd5a2b5,40,44),(0xbe9b75a2d77f4a0a0,40,60),(0xab2d57534f04194b3,41,56),(0x5d8d31237a65917,42,44),(0x2633f0f1f261a57c2,42,56),(0xa7e689c4a6e536b0ff,44,48),(0xa8e181bce4ea9856ff,45,45),(0x102cbb197eaf0b40e9e,47,48),(0x32d6b0e3a9621a85be2,47,60),(0x2e75e3539b389f7ae1,48,48),(0x1166e747d9bcc2db434,48,50),(0xc3b5f63921a7c08182,48,58)]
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
theorem conclusion : AffineWireTree.Solves t10345 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10345

namespace W113Vega13.C00.N10346
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10346
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10346.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xd161ae1674b4,0x12011000011,[.raw 2 0x3df5ff5 25 0x13202143905380a370a30052c02210420021d041808111e15]⟩,⟨2,0x13d6e32864166,0x21011000011,[.raw 2 0x3f75ff5 29 0x132021e392338053102211020021d0416021304110210060f020d3219]⟩,⟨2,0x5957b489c7c8,0x1102100111100,[.raw 2 0x17df55f 25 0x143905380a370a30052c02210420021d041808111e15013202]⟩,⟨2,0x5791a7eadcd8,0x1120100111100,[.raw 2 0x17df55f 29 0x1e392338053102211020021d0416021304110210060f020d3219013202]⟩,⟨2,0x201a2aca6158,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x2e947fefaa3e,0x1001010211001,[.raw 2 0x1f77d7d 12 0x12d0201390133012f022308]⟩,⟨2,0x3e66afc0d324,0x110211000110,[.raw 2 0x35f5fd7 6 0x12f02013102]⟩,⟨2,0x10f8a333a19d6,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x4f8c7533d5fe,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020b04012d02]⟩,⟨2,0x5562c43c2792,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020134020304]⟩,⟨2,0x508627225d2,0x2110010000111,[.raw 2 0x35f7fd5 8 0x137020134020304]⟩,⟨2,0x78b745175ee,0x2110010001111,[.raw 2 0x35f7f55 8 0x137020304013402]⟩,⟨2,0x210c8c4d5202,0x1101210111000,[.raw 2 0x177757f 8 0x139020704013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10346.length) := [(0xc0667e77f1014,1,3),(0x3954fb2d6e864,1,13),(0x135269206f934,1,24),(0xb9eaaa5047c8,1,25),(0xb9eaaa5047c8,1,32),(0xb4e0501576034,3,3),(0x18d70438b555a0,3,4),(0x4a49c9240b640,3,25),(0x2724e6f0019a0,3,30),(0x58d386f2455c4,3,32),(0x1f0edb2380deb0,3,35),(0x242a52c0ad55a,4,44),(0x5be5aa84489c,13,56),(0x6eae464dc3c84,15,35),(0x2279d17b10b24,15,36),(0x1419c8dbaf83a,15,56),(0xb77656f7c814,17,17),(0x4f05a9021ba4,17,33),(0x284e946b0a7a,17,46),(0x24cabc16f642,17,53),(0x36f726dfed24,18,53),(0x2c83eeefa85a,21,56),(0x2923f390deca8,24,35),(0x86386709cf524,24,36),(0x137cb0e776fe8,24,46),(0x4607f8e8f5030,24,48),(0x36bc28bea0af8,24,50),(0x1a177d1792250,24,55),(0x7fbedff5e42f0,24,57),(0x58b2794ebd84,25,33),(0xb2d1243705c14,25,35),(0x539f60964d78a,25,51),(0x3b7cfb89c304a,25,56),(0x9aa3947741e20,25,57),(0x385d178a0514,26,56),(0x52d29c13e4a,27,57),(0x12e29df38bd04,28,36),(0x864042aea424,29,29),(0x148405f4b11c4,29,36),(0x57b14e6e6cf50,29,46),(0x12e3e65346020,29,48),(0x1469a254667dc,29,57),(0xb0f8ad51cde8,30,56),(0x39b28698117d2,31,56),(0x381ebc5c6cb8c,31,57),(0x12aa48f614cac,32,35),(0x6c45cb67d7bd8,32,36),(0x6d850a30e07e,32,47),(0x19c9fc66a2256,32,53),(0x8c76149ec8b8,32,57),(0x3f608cadd90c,33,33),(0x35b16de214af0,33,36),(0x8a0393fac000,33,47),(0x6c9ee7977492,33,55),(0x3017713d5f3ca,33,56),(0x2a44781ecbe76,33,57),(0x5383b1c073778,35,44),(0x54f00a16f820,36,38),(0x19fdb304c416,36,40),(0x997d37e7d69da,36,44),(0x116cccc9b6a2,38,53),(0x44cae35d4da8,38,56),(0x104bb3b1385c,38,57),(0x367d97d83eb1,39,47),(0x132ec351e27c,39,53),(0x2000d1144fb9,40,57),(0x2634f7349e9d6,44,45),(0x6782143a9ca53,45,50),(0x6b5181d2257c2,46,48),(0x1797e742ba61b,46,51),(0x367e07d898834,46,57),(0x41dd02e64807d,47,48),(0x1198051fa5a46,47,51),(0x8759ee02e60b,48,50),(0x4e94e667bb68,48,55),(0x847704b24e0a4,50,50),(0x1f0449b1f63ec,51,52),(0x5daf38229480b,52,53),(0x24a144833848b,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t10346 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10346

namespace W113Vega13.C00.N10349
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10349
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10349.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x4b010,0x12011000011,[.raw 2 0x3df5ff5 8 0x13202013a020c04]⟩,⟨2,0x40c3f,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x1c919,0x11021000011,[.raw 2 0x3d7dff5 12 0x1320201390224020b020308]⟩,⟨2,52925,0x1000110121100,[.raw 2 0x1fd775f 12 0x13902240203060135020b04]⟩,⟨2,48349,0x1001010121100,[.raw 2 0x1f7775f 12 0x13902030401350224020b06]⟩,⟨2,97764,0x110210001111,[.raw 2 0x35f7f55 12 0x13a012e012c022408013402]⟩,⟨2,44622,0x2110010001111,[.raw 2 0x35f7f55 8 0x137020304013402]⟩,⟨2,19066,0x1110010000112,[.raw 2 0x15f7fd7 10 0x1370201380133012d06]⟩,⟨2,22912,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13902240203060132020b04]⟩,⟨2,24851,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10349.length) := [(7715,0,0),(15522,0,1),(15785,0,2),(15314,0,3),(15634,0,4),(15701,0,5),(15387,0,6),(15532,0,7),(15451,0,8),(15437,0,9),(15335,0,10),(15395,0,11),(15602,0,12),(7448,1,1),(15597,1,2),(14841,1,3),(15285,1,4),(15886,1,5),(16108,1,6),(15638,1,7),(15055,1,8),(15077,1,9),(15825,1,10),(0x194acf,1,11),(15272,1,12),(83077,1,32),(29477,1,40),(0x1a22b4,1,44),(0x22a8c,1,52),(0xfe6e8,1,56),(7117,2,2),(15885,2,3),(14781,2,4),(15316,2,5),(15927,2,6),(15750,2,7),(15669,2,8),(15653,2,9),(16672,2,10),(15963,2,11),(14653,2,12),(6490,3,3),(15258,3,4),(15543,3,5),(16588,3,6),(15394,3,7),(15509,3,8),(15506,3,9),(15459,3,10),(14894,3,11),(15069,3,12),(0x1b399f,3,16),(0x38e81a,3,34),(0x2aacdd,3,35),(0x1edc13,3,57),(7461,4,4),(15549,4,5),(16091,4,6),(15692,4,7),(15428,4,8),(15382,4,9),(16383,4,10),(15549,4,11),(14818,4,12),(0xb4666,4,44),(7145,5,5),(15826,5,6),(15253,5,7),(16294,5,8),(16271,5,9),(15301,5,10),(16149,5,11),(15797,5,12),(7102,6,6),(15585,6,7),(15652,6,8),(15671,6,9),(14883,6,10),(15731,6,11),(15911,6,12),(7690,7,7),(15648,7,8),(15661,7,9),(15224,7,10),(15528,7,11),(15850,7,12),(0xd78fa,7,35),(0x10decf,7,44),(7450,8,8),(14887,8,9),(15798,8,10),(15007,8,11),(15351,8,12),(7438,9,9),(15819,9,10),(15029,9,11),(15387,9,12),(7089,10,10),(15471,10,11),(16525,10,12),(7470,11,11),(15523,11,12),(0x161675,11,44),(0xbf3d6,11,48),(0x1b15a4,11,58),(7234,12,12),(0x13bc8f,13,35),(0x66cb9,13,51),(0x50b2a,13,55),(0x26e0e,15,36),(0x2b8b0,16,25),(78245,16,46),(71268,16,48),(0x42aa6,16,55),(0x85343,16,57),(0x25e29,18,25),(0x21e7a,19,55),(0x60e61,25,34),(0x7c537,25,51),(0x5458f,25,52),(0xc4608,25,58),(84168,29,50),(0x40dff,29,53),(0x50942,29,55),(53173,31,55),(0x12c8bd,32,36),(95715,32,48),(0x5e5896,34,36),(0x1002d9,34,46),(0x94570,34,47),(0x102d63,34,56),(0x149046,35,44),(0x3498e,35,45),(0x2bd7f9,35,50),(0x1020bf,35,53),(0x3410a,35,56),(0x1d59b8,35,57),(0x57ac0c,36,44),(0xd5ad7,36,45),(0x787bc,36,46),(0xcf7c7,36,48),(0x1a1f19,36,50),(0xe794d,36,53),(0x2569d4,36,55),(0x38ce9,36,57),(0x1b7642,36,58),(9541,39,47),(0x15b9c1,44,45),(0x16d31b,44,46),(0x20a88c,44,50),(0x40957,44,56),(0x116a14,44,57),(0x17923c,47,51),(0x48f6d,47,55),(0xeb246,48,55),(0x15f6fc,48,57),(0x6d0b3,48,58),(0x5175c,50,51),(51347,50,53),(25469,51,53),(14043,52,53),(0xa75ed,55,55),(0x1504cc,55,56),(9659,55,58),(0xb0ba4,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(223,![3,14,10,4,13,-20,21,-25,4,4,-15,-1,40]),(220,![7,-24,-8,-11,-15,-13,40,0,-9,-9,18,-5,-4]),(0x19be8,![1,2,-1,0,3,-1,4,-3,-2,-2,1,0,2]),(678,![3,-9,-33,-23,-27,15,23,7,-10,-10,40,-6,-36]),(2098,![1,6,-3,-40,-2,-33,15,-8,26,26,-10,11,-4]),(409,![9,17,-28,40,-7,-20,-7,2,14,14,15,25,-5])]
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
theorem conclusion : AffineWireTree.Solves t10349 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10349

namespace W113Vega13.C00.N10350
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10350
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10350.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xdd1d8450b0b4c97788,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x2d635e98de25392d604,0x11021000011,[.raw 2 0x3d7dff5 12 0x1320201390224020b020308]⟩,⟨2,0xe4e08c768c792eafb0,0x111021000011,[.raw 2 0x357dff5 12 0x132020b0401390224020306]⟩,⟨2,0x1294a7b296ac9241df4,0x1001010121100,[.raw 2 0x1f7775f 12 0x13902030401350224020b06]⟩,⟨2,0x20a134ccfc1b0b0c42c,0x1001010111200,[.raw 2 0x1f7757f 10 0x1390203040133020b04]⟩,⟨2,0xb17985570c5a2979c0,0x110101000211,[.raw 2 0x35ddff5 10 0x133020b040139020304]⟩,⟨2,0xb0695a6e00c6bcaca4,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020134020304]⟩,⟨2,0x15f2d86a8f55e06de0c,0x1010010200111,[.raw 2 0x1df7fd5 34 0x19b3a46397d37373646333730012901e6222c20161926160615161002cf1b013802]⟩,⟨2,0xda25aa35a702326f7c,0x1012010000111,[.raw 2 0x1df7fd5 15 0x13901370133012c0209020b013802]⟩,⟨2,0x8393f8111210b3c570,0x1110020000111,[.raw 2 0x15fffd5 14 0x13702013901380132022402030a]⟩,⟨2,0xc1bb27df03386fc0c,0x111001020011,[.raw 2 0x357dff5 12 0x135020b0401390224020306]⟩,⟨2,0x1aefd9534e3e4097690,0x110101020011,[.raw 2 0x35ddff5 12 0x1350224020b060139020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10350.length) := [(0xa1f88849c9dd92ac8e0,1,17),(0x38bbfb084c65909e4c8,1,18),(0x28d435357a87fc0f828,1,19),(0x12e804bdb4205f2b278,1,33),(0x19328b44a06dd14c860,3,16),(0x909160737229504114,13,55),(0xbea999d843ab9dcba4,14,58),(0xb568fb1dccf72accf30,15,34),(0x2c04082b6f9dcfae7c8,15,44),(0x1bf85d4be6a20ae2110,16,33),(0x23bab6777b55d39e150,16,55),(0x51b2ddc9cc558a8d0,17,17),(0x29ac78b4c564d9d7094,17,57),(0x5bda2a06d752121c294,18,56),(0x1028593c54f7490cc48,18,58),(0x382f36505f31d7cec8,19,19),(0x1a8aba8339167ff3d48,19,53),(0xd30df4eb7b26dae6d00,22,36),(0x1199f5f41338cee86c0,22,55),(0x1ff5e55dacf9a5d029c,22,58),(0x25455bdced7cf5bf5c0,24,24),(0x19902a07ab6927ef94,24,57),(0x297e9a4c39d66f0b7a8,25,35),(0xa2df14e75aca1c8e980,25,44),(0x71f2e2ce0189667aec,25,49),(0x28e02a9e4f9f59ca5fc,25,52),(0x31866288efcf475b28,25,53),(0xa2139a617e3ce8d2438,26,35),(0x170f29f50f244d93c18,26,44),(0x4c89034cb7182782d68,26,55),(0xbe7bb3f51c19e0ee58,27,56),(0x234620a41fd4b9c3510,28,35),(0x91e665f550e7d29478,28,36),(0x513ad545a8fe165596a,28,58),(0x7635d8bbad51d85f088,29,36),(0x99dcabcfd48f46a7c0,29,56),(0x4d0410b315845018b6,29,58),(0x100709b5f2272a90820,30,32),(0x86d5f4345716a8cfa8,30,34),(0x12954ad77675bdfcd50,30,35),(0x23295199dbf3fd66a44,30,44),(0x66f482fbb9e74a622f8,31,35),(0x44de9f22dbd22073d58,31,44),(0x776ad2886391033004,31,55),(0xb868cfa21fb1759040,32,34),(0x856eb097d31a91e9258,32,36),(0x78514037217525ad50,32,48),(0x738b92950be10141e0,32,53),(0x1df3ba93532829a015a,32,58),(0x90fbe5da75fb3796c58,33,35),(0x29d69c998ee2322abb4,33,53),(0x30db621b33db76ddff4,33,55),(0x4c4710990e4c0a3cb26,33,58),(0x17b0b39ccd05b32c170,34,48),(0x560f9633968b5361cc,35,41),(0x1eead971217cea13740,35,48),(0x118cdc7319cc89e02024,35,53),(0xe063b4115946d722f70,36,44),(0x5652cef934c1abb0d5c,37,48),(0x4a02bbd0c60f2d3c4c,39,46),(0x2d632f39d6b7a6e50a,39,47),(0x583aa8950a4211c08e,39,48),(0x46e5ec37db3f650300,39,56),(0x64890d50bb83a45ff8,39,57),(0x700ebd79a9ef407389,39,58),(0x2ae14a9101c6f760ce,41,55),(0xbca5cf2aae0def42a2,42,55),(0xe92f0441799058c410,42,56),(0xaa0de6a2b8c98b92a,42,57),(0xbb4ef0d5f255ce5509,42,58),(0x2144f3d049ef3d2c006,44,46),(0xba0a5ee5dcc16800004,47,51),(0x2023cd4793a28633c10,48,48),(0x51bd723cca8c2e4467c,48,50),(0x10ba3a009b686af2008,48,56),(0x8b50a12e936f2cdaf4a,48,57),(0x894b9b94f574e5104,51,57),(0x8f99563d9c93dc5e794,51,58),(0x4a7623b2538fec2a10a,53,53),(0x1a12d2531db8447556e,55,55)]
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
theorem conclusion : AffineWireTree.Solves t10350 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10350

namespace W113Vega13.C00.N10359
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10359
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10359.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xf61b35774cb2d70e9facc,0x21011000011,[.raw 2 0x3f75ff5 21 0x1320205410a4005370a240a220620021802110a11]⟩,⟨2,0x51a64b3d2b470c091c00e,0x1110010000211,[.raw 2 0x15f7ff5 23 0x137020541053d053b053a0f380a330530042006181413]⟩,⟨2,0x155276928f67f13166f7a,0x2110010000111,[.raw 2 0x35f7fd5 8 0x137020134020304]⟩,⟨2,0x249ff7671f4b18788f300,0x1012010000111,[.raw 2 0x1df7fd5 27 0x1e40053d053b0a3705330a300421042006180211040e2317013802]⟩,⟨2,0x1298df79c6d6e99fe62ae,0x1012010000011,[.raw 2 0x1df7ff5 19 0x140020a3805300221022002180211020e0f0f]⟩,⟨2,0x1e9e7f51ae6178928f568,0x1021010000011,[.raw 2 0x1f77ff5 22 0x14002012a012901280127012614214620141a01af11]⟩,⟨2,0x3bfc50b6c5d2fbd21f5c4,0x1001010101120,[.raw 2 0x1f7775f 10 0x13d0201350224020b06]⟩,⟨2,0x2ae0d802ad97746367fb8,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020b04012d02]⟩,⟨2,0x221a568fed22c10826f92,0x1120100111100,[.raw 2 0x17df55f 21 0x5410a4005370a240a220620021802110a11013202]⟩,⟨2,0x2f5ef8f91efaae1b7d164,0x110211000110,[.raw 2 0x35f5fd7 6 0x12f02013102]⟩,⟨2,0x1bd7b69c5164b4a2ab8ea,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x6089fdb205b33e0397f90,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x47c220921b7dfc2221844,0x110101010021,[.raw 2 0x35dddfd 10 0x1350224020b06013d02]⟩,⟨2,0x359e40d6cf5071e298a2,0x1000110101120,[.raw 2 0x1fd775f 10 0x13d0224040135020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10359.length) := [(0x8fafc97c4e1bff9c481b2,13,48),(0x201068a140835dac97973c,15,35),(0x411619bf6e76c9db156368,15,36),(0xbd3caec0ec3f26dabb850,15,55),(0x6802550c11ef3038bfc0e,15,62),(0xf34bfdf7ccc22b5cbecc,16,55),(0x109aedd86d7c22cf2aca2c,16,58),(0x5bfc4f95f0c17170df6c0,17,25),(0x31a76caf6b970cb397982c,17,36),(0xd90d96e0d51740bfe3fee,17,47),(0x7cdfb38ef7b6abca65bd0,17,65),(0x13d196273980a8faaf0c8,19,55),(0x1612b067f4dad25126294,22,35),(0x624481807693ce12e8a24,22,36),(0x198668a5148c8a95dd8402,23,64),(0x767e504af96f4320cb870,24,47),(0x6617ddaecdf6ee22ae1a2,24,56),(0x6a1d1f0e0d2d0d6502f4c,25,32),(0xbfb2af3e6037fc859eece,25,54),(0x1fab59f1f818d419d8d28,25,55),(0xaf99dffdec1117671182a,25,57),(0x23c634f2c78d98b2945fa,25,59),(0x6d8ff1980d9fe52fd65e4,25,61),(0xc5ad789eb68eece47c758,25,64),(0xb56a861db73361adf6b68,25,65),(0x2fbe060c730b0b7795da98,26,35),(0x83dcb5caf0cd996012cc0,26,55),(0xad42e9479168c832003b4,28,56),(0x4cb9d0aa99093f5db42fc,29,29),(0x1075290fbe8c68dfd0d3a,29,46),(0x296a30bd7718be5f1f189e,29,47),(0x59ba8830596dae4f6eee2,29,48),(0xd74c0789e3b1fc0bad46,29,50),(0x14b27bb7d825674c2e6ef8,29,58),(0xb8b45da8bce7b14db0754,29,60),(0x1ae698a2c3022c980e4e3c,30,61),(0x75ca40d635134fe3f848,31,35),(0x11f8fe0e30a3dd0fbbd96,31,62),(0xdbf9738aa1baf329c9ba6,31,64),(0x84b66d0263a00353941c4,32,32),(0x2db359085e0a3b4c814de0,32,36),(0x7d66c2835c384cee28c4a,32,57),(0xb42212c2e60de73bf178a,32,58),(0x112d5c1c8c2103fe6d75c,32,62),(0x19823f59aa2f6b568f204e,32,65),(0x2fe7327f59c0d967c68b84,33,36),(0x1b93090cb8ec5d78e9d81c,33,55),(0x2ed7b9d4511f09578cf72,34,40),(0x152fe63d1949db3fc52ea8,34,60),(0x1d6bb1c26b83bb32df32a,35,40),(0x45ef7c4eabaf509b9190,36,54),(0x1297a5bb1350b6e4f8ceb,38,48),(0xb3faa2c7736eec51457d,38,57),(0x276c69c79a4862b2339d,38,61),(0x14039f080c63d6947fb6d,39,58),(0x39151c9732a1430b66ec,39,61),(0x7c3da62f13bd3b7e43e3,39,65),(0x672fa47eb23502c6b05d,40,56),(0xfe8d0b2a02d92b0eccba,40,57),(0x1e407590c910dab9900b,40,62),(0xbfdc179156e13c1cb87,41,55),(0x10fd42078b6555ec3b018,42,55),(0xd86024af1d31b2f84324a,45,57),(0x23b7bb0cfb168d53a84f9f,45,62),(0x279a02bc5efeccf2b1e151,46,64),(0xfe42ff855289f537f6fd4,47,48),(0xa0a9d31f0a1d55410c0e9,48,48),(0x5cdd4ea29a06bb78e3733,48,50),(0x1076a4c2cfe62a127d985e,48,56),(0xd06024353b9ea82ebfa37,48,64),(0x185eb8d25f36d0dac507d1,49,60),(0x88a9853003febbca66f1a,49,63),(0x81018a20e7a76c4bc65ab,51,63),(0x1185bb1c52711279548d65,52,52),(0x786252725adb6c1436cf3,60,61),(0x25b38f3858281ebcfcd8b,60,64),(0x2daaba91375dbad004972,61,61),(0x19fcacc4e29888b74b9702,65,65)]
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
theorem conclusion : AffineWireTree.Solves t10359 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10359

namespace W113Vega13.C00.N10360
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10360
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10360.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x1c7c0156ffab27807a7484a,0x1110010001112,[.raw 2 0x15f7f57 14 0x137020304013b01380130022408]⟩,⟨2,0x5c0f8e9137f0521df6beaea,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020134020304]⟩,⟨2,0x279203a3ff42f068d48c8a,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013402]⟩,⟨2,0x6df9d627bf1c60f173db0d0,0x1012010000111,[.raw 2 0x1df7fd5 27 0x1e40053d053b0a3705330a300421042006180211040e2317013802]⟩,⟨2,0xd2b3cc8acad442c6cc2cfc,0x1010010200111,[.raw 2 0x1df7fd5 31 0x5041193b053a0a3978373c3619352d330182232a191816221001f019013802]⟩,⟨2,0x8ffc8e96b0721660975e0b2,0x1110010000121,[.raw 2 0x15f7fdd 12 0x13702013d01380135022408]⟩,⟨2,0x37fc3937d0392f4f6edc5b6,0x1021010000011,[.raw 2 0x1f77ff5 22 0x14002012a012901280127012614214620141a01af11]⟩,⟨2,0x4d01573153dcc966d80fa6e,0x1012010000011,[.raw 2 0x1df7ff5 19 0x140020a3805300221022002180211020e0f0f]⟩,⟨2,0x3cd0394560ff362b040a0f6,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x1194e7c301c99b76ca2cd5c2,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x13f020141020b020306]⟩,⟨2,0x2a0f0faa8425bc1e3b73704,0x1101021010011,[.raw 2 0x177ddf5 8 0x13c020141020304]⟩,⟨2,0x3942117a61bb87c7e95e3da,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020b04012d02]⟩,⟨2,0x1c51b00764688832b918af4,0x1001010101120,[.raw 2 0x1f7775f 10 0x13d0201350224020b06]⟩,⟨2,0x3c17dc8fae4d95427285b16,0x1001010201110,[.raw 2 0x1f77f57 25 0x13d020f410a3b0a2e0a2d3224282304200a1d0612140b2315]⟩,⟨2,0x273c186693ac0385ec0f2f4,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x303e49bc902da67b31a446a,0x1020110101100,[.raw 2 0x1fd775f 12 0x141020c0203060135020b04]⟩,⟨2,0x7aac6272c633b7abd9b516c,0x20110101100,[.raw 2 0x3fd775f 12 0x1410203040135020c020b06]⟩,⟨2,0x9d49e0590ae968dc03217ec,0x1001210110100,[.raw 2 0x1f775df 17 0x5410537021d0219041802110a0d013902]⟩,⟨2,0x4e9fb33634f2208cac1b538,0x110201001011,[.raw 2 0x35fdf75 17 0x1390205410537021d0219041802110a0d]⟩,⟨2,0x39f64ae937b29dfc7a36a4,0x110211000110,[.raw 2 0x35f5fd7 6 0x12f02013102]⟩,⟨2,0x8e91eae4c31e1cb15f87c08,0x11011000012,[.raw 2 0x3d75ff7 8 0x132020136020b04]⟩,⟨2,0x1d3b6d4f54c30fd096f1204,0x110101010021,[.raw 2 0x35dddfd 10 0x1350224020b06013d02]⟩,⟨2,0x5ba83d18d1d4f7d1e20e18,0x1021010110100,[.raw 2 0x1f775df 33 0x2341053d053b01913701963528340a300626018c2346223818060f01be19013902]⟩,⟨2,0x6e9a6b1df05bc1725a3aa4,0x120101001011,[.raw 2 0x37ddf75 33 0x139022341053d053b01913701963528340a300626018c2346223818060f01be19]⟩,⟨2,0x5edfd8d49d654989b8ba13c,0x10120101100,[.raw 2 0x3ddf75f 8 0x141020304013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10360.length) := [(0x5e7f7a3da748fd49f481418,13,48),(0x284de6f568edb1a1910220a0,14,55),(0x24df4f4b71facee5bcb9ef2a,14,62),(0x230b4ef1bdedf6b7fe553f8,15,54),(0xe2fc6e6d17cdb7fc12ad7a4,16,24),(0x575d06853b7a26bb4796cc0,16,54),(0x76cf1b37d77c22f4b24955a,16,55),(0x2eff31352775afa0664fa37a,17,52),(0x3b2cf6c9b145889754c93bf8,17,60),(0x538f27075d92954bd7d6a10,17,62),(0x582065e67786d502610310,17,63),(0xbf703bc9c7cfcd4bfa6d94,18,29),(0xcabb3b304a0ed111ac215a0,18,36),(0x9325cdc3ab8aeb7af03da04,18,56),(0x180fb53fe6d7a7a384945de,19,60),(0x14117a20df28c2ff0b9aa5c,19,63),(0x22129b63d379f681ca36ecdc,20,36),(0x28e8ca7f66c5e2193a4746,21,63),(0x19cd17a9dcab5316c37bf478,22,36),(0x3ad239042f4bb5bd1829dba,22,55),(0xe74002011fd7b215415cf64,23,35),(0x182c0aa16fe6f7066f1a2ec2,24,64),(0x1205190060b14ed1315f36b8,24,65),(0xcce07d95e8614781ec57f6,25,58),(0x2b15b4d816f3a91ab3400e94,25,59),(0x1dd0b68ca2515d0e13dcacdc,25,63),(0x2187bd0ceca65bb391d88cbc,26,35),(0x13e433321e16f9b109340dbe,26,55),(0x1add512d0a03b9defdc85e0a,26,61),(0x77a193d94bd79851e61aa2a,29,46),(0x5e70794432000530d394df0,29,57),(0x15e1afbf281aa2d701bff5c6,29,59),(0x8d2765a56c360f39b126c12,30,48),(0x10fe35bf78c3143b5f9567e6,30,57),(0xdace7c1c24c03cb469b0ce4,30,61),(0x11fa71c6707e74f233f74ef0,31,34),(0x323e7129e9867165f2cbc2e0,31,35),(0x13d62c8682169bd357f84200,31,53),(0xad29a561daebf0bb34e436,31,62),(0x3bea531146a442387b593b14,33,36),(0x73bf9ce77387387e2521a50,33,57),(0x3702745e74e97174a0eb302,34,40),(0x38dfd3de55e0564b67050a,35,40),(0x22e6889b105d7d6f8e1f32,36,39),(0xfd778e9213c9f44c3f3dbc,36,42),(0x1dd9af3f74eeda2f30ef3d,38,61),(0x1bc8903e45d730b3ba56506,38,64),(0x51277aba72aad595ec114f3,39,48),(0x861fbb812299385bbc8c75,39,55),(0x3d9d3ebff6ff0709fb5c3b,39,58),(0x16915b4da879880fc3bdf37,39,61),(0x439b37f4d47a10e87bddd5,40,48),(0x1ff5e375a2aba7ab2718126,40,64),(0x10afe72a7f2072eed93839,40,65),(0x4b12e6cd74560643569fd4b,41,48),(0x26371a7fdb83de41356d091,41,57),(0xc868c6c942609f9cde6525,42,55),(0x450e5bd733bb8a04697df0dd,45,45),(0xa35066d9fd1954246e3719f,47,51),(0xd75d20f6db4d02d67007e9,52,52),(0x40fb7b79651301f16ec85013,53,60),(0x6eda7972d6d134ca8b26c60,53,63),(0x53e7db0f9e74bf57c5f4de7,54,62),(0xcfd60d2f7a97a13f7c03861,57,57),(0x45d58c36822040c3bedb621a,59,62),(0x8c96c5cb3f1e0392e8a23a1,59,63),(0x16bd4f12d47bed59c2285007,65,65)]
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
theorem conclusion : AffineWireTree.Solves t10360 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10360

namespace W113Vega13.C00.N10361
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10361
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10361.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x26c9fc942ea105779a7c,0x11012000011,[.raw 2 0x3d77ff5 8 0x132020140020c04]⟩,⟨2,0xe9c61eeee45da96a98,0x1011012000011,[.raw 2 0x1d77ff5 6 0x12b02014002]⟩,⟨2,0xa1e78bbcef73fee16d0,0x111012000011,[.raw 2 0x3577ff5 16 0x13801370132060140013d013b022408]⟩,⟨2,0x22b87efa4d9a9131392,0x2110010000111,[.raw 2 0x35f7fd5 8 0x137020134020304]⟩,⟨2,0x820cfb5c7058eb825a4,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13702013802]⟩,⟨2,0xd3a532e10d13fc36b0e,0x1110010000211,[.raw 2 0x15f7ff5 29 0x137020540053d053b053a0f3805350a3305300220061802110a031919]⟩,⟨2,0x698f00bf83e5440c582,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d0201380137013306]⟩,⟨2,0x14cc333ae5d68006c6,0x1001010201110,[.raw 2 0x1f77f57 14 0x13d02013b0138012e022402220a]⟩,⟨2,0xcf59ab2c21e900ecc1e,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x95e7c753511d00cbfc6,0x11011000012,[.raw 2 0x3d75ff7 10 0x1320201380137013606]⟩,⟨2,0xdf5badf46cbd2581286,0x110101010021,[.raw 2 0x35dddfd 12 0x13801370135022408013d02]⟩,⟨2,0x2f21bcf22e13aee7de0,0x110101000112,[.raw 2 0x35ddfd7 10 0x1380137013306012d02]⟩,⟨2,0x106ba819e23db32401ca,0x1000110101120,[.raw 2 0x1fd775f 12 0x13d02240401380137013506]⟩,⟨2,0x13251795c55f6048504,0x110101210001,[.raw 2 0x35dddfd 14 0x13b0138012e022402220a013d02]⟩,⟨2,0x6ae20522f165f2ad80c,0x2001010101110,[.raw 2 0x3f77757 12 0x13d02013b01380137022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10361.length) := [(0x1a86892b004000f54c,7,62),(0x269e1b821da0e81f8de,13,55),(0x5d34030f619bc878abe,15,48),(0x58166572a42431bb874,15,62),(0x24688d2549c694934070,16,57),(0x40a291d4d2c5b6580e92,16,58),(0x567e40ba7b43f978055e,16,64),(0x3578a84d9719f807d8aa,17,52),(0xda62cab10631bab747a,17,55),(0x57d289626cce938c5160,17,57),(0x555a62ff4e8c935dd600,17,61),(0x45f39af932e644e28ab2,17,64),(0x61df6d9aade8bc5e3c,18,57),(0x162deacd61a22cb140,18,61),(0x125052bd9af87a4b16a,19,55),(0x1a88eaa7a80018416d92,19,64),(0x570615475bc5ad4292d4,20,36),(0x43ade17e4e78294b29e0,21,55),(0x6cdc7f34a4c52cfa3028,22,35),(0x780ff4c16160145fbc48,22,36),(0x3553e69a6252bc27dca8,24,48),(0xc29d8a6ce32e106aba2,24,62),(0xfebbca93832cb6333a4,25,35),(0x29fa7f7011ccd2372fc0,25,44),(0x2282b88b2368f43d712e,25,55),(0x494f9711967d527fa4c,25,57),(0x295f799f24254db543ce,26,55),(0x87fdb6c9dc54b7e437b8,28,36),(0x4cc85c172b4fcb4c7074,29,55),(0x22d06251c6ecc63ee06a,29,60),(0x1c00cbb0ed93dc6659d0,29,64),(0x91900ff5d463cbbfefc,30,36),(0x3bc6f5f89963ac41358,31,62),(0xda8e31abc6fd31a4718,32,35),(0x3805aa4965bd7cc86074,32,36),(0x1f7247a5c76f333d2438,32,57),(0x71dbf840d667a90c792,32,63),(0x2201f26e871f2ea951ec,32,64),(0x255786690578c565d60a,33,55),(0x3086ae0e3ed6c753664,34,38),(0xe539a338f0c7d9c148,34,40),(0x31feaeec660de7fd3a96,34,47),(0xaae2a07abf3fe413df26,34,58),(0x88122170ae6a8e83922,34,63),(0xd0eb1f5b380990c702,35,40),(0x116412a81d0601245b950,35,45),(0x2f4b54f52fdf61893d4,36,40),(0x7390309c6485a42bae,38,57),(0xd333f469e83b95916d,39,55),(0x12c579344f84f1187d9,39,57),(0xc8eab1e6b73906e62b,40,48),(0x229d5933f13db31e51c,40,62),(0x99e42b1bd02005329bef,44,45),(0x1ad74b9f4c8f91854cc0,44,58),(0x1e38b07e20f15770cc1,44,61),(0xb4914bf45d10d0843fe,45,45),(0x89c0228dc51de5f3b1b,45,62),(0x3d2d2fafb00022c58f25,47,48),(0xe6c186a6e551c112b21c,48,56),(0x21580936b7ffbb53b241,48,60),(0xf75ac8e9f965705a5e09,50,50),(0x47653b2471edffbfdec8,50,62),(0x44aaf0940fd01f8e0b2a,51,63),(0x4abe6f9dfbaefeaa4046,52,52),(0x52627758ccdde63ec77a,52,53),(0x1319c43d196a0515b60,52,59),(0x431a76abe1d6dce69da7,53,60),(0x26f55799a3d9a8885832,53,63),(0x1550f5a96fed9ef52d2ed,53,64),(0x1f5496fa9b7e8822dcb8,54,63),(0x22083261957f468a9d50,57,59),(0x133b9adaccbee2d0e96d,57,63),(0x21a992d1c12b85132170,59,61),(0x14945dd5d6225bf30450,59,63),(0xbf0f48cf8c8fb0dd7d96,59,64),(0x58d84502525ebd948ed7,61,61),(0xc6a7c52921d929d77ef,62,62)]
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
theorem conclusion : AffineWireTree.Solves t10361 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10361

namespace W113Vega13.C00.N10362
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10362
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10362.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x1b80d1e653b36fa25cd04a,0x21011000011,[.raw 2 0x3f75ff5 10 0x13202013f020c020406]⟩,⟨2,0x83756a9639f4a98db3f04,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x431bb34467edd9dc4972e,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b02013f020404]⟩,⟨2,0x1a0a1715d5b2b305ca14c4,0x1020110101100,[.raw 2 0x1fd775f 38 0x1963f643d4b3b7d3a19373234322d322c0228032602ac241e181e1001fa1b013f013c013506]⟩,⟨2,0xc05dfda000e5a4eb70b82,0x2110010000111,[.raw 2 0x35f7fd5 8 0x137020134020304]⟩,⟨2,0x6bc64108d3ae3da23c60a,0x1110010000211,[.raw 2 0x15f7ff5 23 0x13702053f053d0f3a143805360a350533061804111913]⟩,⟨2,0x3e9efa75ff0b4be3b54a0,0x1012010000111,[.raw 2 0x1df7fd5 32 0xa3f0a3d283b5a371e351e332830282c0127081d201802140a0e01911b013802]⟩,⟨2,0x116c757c34d4aee1d6e40,0x110101000112,[.raw 2 0x35ddfd7 10 0x13f013c013306012d02]⟩,⟨2,0x2a3e0849a307401bd7370,0x1120100111100,[.raw 2 0x17df55f 10 0x13f020c020406013202]⟩,⟨2,0x9670fd2e3ec6ad6c3f46,0x1001010211001,[.raw 2 0x1f77d7d 12 0x12d02013f0134012e020108]⟩,⟨2,0xd744b89eea5ec5efa526c,0x1101012010011,[.raw 2 0x1777df5 12 0x13c02013f013a0134020308]⟩,⟨2,0x2fa871b0d7898a9d36008,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d02013f013c013306]⟩,⟨2,0x825f98379ce486405cb5c,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013f02]⟩,⟨2,0x43f15f9bce381c727bd30,0x1001210110100,[.raw 2 0x1f775df 19 0x5370a340530052e021d0618020f0f0f013902]⟩,⟨2,0x7245517872329960a6fdc,0x1001010101120,[.raw 2 0x1f7775f 12 0x13d02013f013c0135022408]⟩,⟨2,0x9e28584eeba42271ac228,0x110101010021,[.raw 2 0x35dddfd 12 0x13f013c0135022408013d02]⟩,⟨2,0x1470d5862b22ce20a43bdc,0x110201001011,[.raw 2 0x35fdf75 19 0x1390205370a340530052e021d0618020f0f0f]⟩,⟨2,0x3e9976d4d271f71af18aa,0x11011000012,[.raw 2 0x3d75ff7 10 0x13202013f013c013606]⟩,⟨2,0x5db5184ada8e97fac7262,0x110211000110,[.raw 2 0x35f5fd7 6 0x12f02013102]⟩,⟨2,0xd9b98caa4308983170f0c,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020134020304]⟩,⟨2,0x20bf6c50035012f143d6e,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013402]⟩,⟨2,0x2b2e14aa3a60955bff2b8,0x2110010001111,[.raw 2 0x35f7f55 8 0x137020304013402]⟩,⟨2,0xaf6242a7705e6142d9792,0x110100201100,[.raw 2 0x35dff5f 22 0x13f02012a01290128012701261421141a461901af11]⟩,⟨2,0xdc1c5ec65aa2a58163cf0,0x1001011210001,[.raw 2 0x1f75dfd 12 0x134012e012d06013f020104]⟩,⟨2,0xd3cd626a990a1d0ecd94,0x1021010110100,[.raw 2 0x1f775df 29 0x143f0f3b143714350a34053205300f2f32231418040f060d2819013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10362.length) := [(0x421b13c5e140daf242cea,13,48),(0x1a96ca3409c8e10df05148,13,51),(0x894a6263938466788c876,13,58),(0xfa17a4ef465e7e49f38a0,14,55),(0x1ed46232143b1da6da36ea,14,60),(0x24826ff0804bb692e178c,14,62),(0x71e315df817dfb56e3980,15,24),(0x46549d656847617396b992,15,55),(0x634c6b250fce164e82eb0a,15,63),(0x29d344c9537d1709f770,16,24),(0x187ad5d20d8a8a85340818,16,54),(0x20fbd0eb6af0e9facd2df0,16,55),(0x76e88035b392c12290fda,16,58),(0x26d75641d425a62010be8,17,32),(0x1a3efa24fe88ed24f128ca,17,52),(0x2a49fc5ef1d0fc0ef7b6a,17,53),(0xf7c9a720c22a5bbabe352,17,57),(0xc67b7c06a3b4e5304fb50,18,25),(0x205b1db1fc4813823b590,18,57),(0x1cbc755fe2a8f191fe5c7e,19,57),(0x136bd9062b26b5cb214932,22,60),(0xbed616b84a173221f5a94,24,24),(0x2149f91f9b06ba463eb78e,24,50),(0x1a455bd8439ae85aa0323c,24,63),(0x5a8dc83c1dbd661e21c5b8,25,54),(0x1002e8872f77febc852836,25,59),(0x224290beb42aaf3fee1bba,25,61),(0x5831a2bff42be9ef0c7d18,26,55),(0xd87888fbb56fc19676216,26,61),(0x5a8d1c81fa7865da78814,27,55),(0xe0a7d851014d655854d1c,29,29),(0x422af7f30cbb3c6fe4e258,29,46),(0x160a75c29f23398b05ec24,29,47),(0x30d53ada4c5fbe82e089ec,29,56),(0x3e9743a2a4913676ba0290,30,61),(0x2016a59a700cc1093afcd8,30,63),(0x695a40cba5ccf52e8a2210,31,53),(0x46e54e3bec36ba8c5e0900,31,55),(0x4b4fdc9e423df7a8b7ed74,31,63),(0x7fb770a3949b81ea1940,32,32),(0x7fcda68498bc4e4804270,32,33),(0x227ce570578a456cef486c,32,54),(0xc94063e562ab44561116a,32,63),(0x1a0baa1af5fad0f604fc5c,33,57),(0xa9ad605cf57c334d8ba9a,33,60),(0x3d1cb92693509926b7a4c,36,39),(0x8b48142742a0ad0bb3720,36,40),(0x1955a389a6f03833a44fc,36,42),(0x1c15632a6ed24b631c425,38,48),(0x3d368e1af82767885a81c,38,53),(0x7b296f9c9716244cd75e,38,62),(0x3e5df497a890fa240bc35,39,48),(0x15d6baf5d71f3cce7dee2,39,58),(0x4e92b5aa8fd399d6f50c2,39,61),(0x5327b7cd3b61a98ed34f3,40,44),(0x32e190a008e2a0ca77f4f,40,48),(0x4bd6fc8681552ef39485d,41,58),(0x2eccaae08f5716373541fb,44,45),(0x4f6eacb994d376f6003256,44,50),(0x3c7e092aea6a90e8c4b645,45,45),(0x208a0b69706b5e1755a52b,47,48),(0x155326a35aa8cd7f9f6e51,47,51),(0xbb1c154546a47c771ad49b,48,50),(0x1838ea49e68a51f39af2fa,51,52),(0x15f793bd4ffe9719889f7,51,60),(0x2aa7101906c2debda579ee,52,52),(0x1a062e2cb116b3a3a7e4f7,59,62)]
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
theorem conclusion : AffineWireTree.Solves t10362 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10362

namespace W113Vega13.C00.N10363
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10363
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10363.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x264043e165fab0,0x21001010011,[.raw 2 0x3f7ddf5 21 0x13502053e053905370532022004180210020f0a11]⟩,⟨2,0x29457b40f26f6c,0x1001010101120,[.raw 2 0x1f7775f 12 0x13d02013801370135022408]⟩,⟨2,0x2851f73551bcc,0x110101010021,[.raw 2 0x35dddfd 12 0x13801370135022408013d02]⟩,⟨2,0x6dec80c317cbc,0x1120110101100,[.raw 2 0x17d775f 21 0x53e053905370532022004180210020f0a11013502]⟩,⟨2,0x560205b43c680,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d0201380137013306]⟩,⟨2,0x1a2cd9d583c78,0x1001210110100,[.raw 2 0x1f775df 19 0x5370a340530052e021d0618020f0f0f013902]⟩,⟨2,0x1a1a146212f2e8,0x11011000012,[.raw 2 0x3d75ff7 10 0x1320201380137013606]⟩,⟨2,0xc71e64cf16270,0x2110010000111,[.raw 2 0x35f7fd5 8 0x137020134020304]⟩,⟨2,0x5f5eb4bd7d6a8,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13702013802]⟩,⟨2,0x6a6677d18764,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020134020304]⟩,⟨2,0x151e44d592870,0x110101000112,[.raw 2 0x35ddfd7 10 0x1380137013306012d02]⟩,⟨2,0x1761af92e537e2,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10363.length) := [(0xe952ba3a3e778c,1,62),(0x1fff418d7771b0,3,35),(0x3339b925cf2682,3,44),(0x252cb05d57a1a7a,3,61),(0x33b23a37f39a6a,15,55),(0x121104e0342846,16,55),(0x7038247e85c410,16,58),(0x3b892fb0837094,16,61),(0x625cc25f792710,16,62),(0xb0ed458547748,17,53),(0x14e68cbafc9b2a,17,60),(0xef38029748a82,19,55),(0xf40831a45636a,19,62),(0x2e985dd76c3670,22,36),(0x303348b67252f0,24,25),(0xad96537bc5cd2c,24,35),(0xaf118664604338,24,36),(0x1e49d19027be5a,24,53),(0x2aecb9923a1282,25,55),(0x4e35e2f802e68,25,58),(0x191c37262e277c,25,61),(0x2be600426dc4c4,25,62),(0x8999705ab5ea3a,29,47),(0x101cde947fe15e,29,62),(0x309343ae7237d2,30,55),(0x3b67a2236b0ba8,30,61),(0x4b83fba6327a14,31,35),(0xb972bbff9568b0,31,36),(0x292e46cd760134,32,32),(0x45ad6efd8d4050,32,35),(0xd71af127b638ec,32,36),(0x7c9ab02b6566a,32,53),(0x41f137e62fbce,32,55),(0x15f5cc8046ca50,32,57),(0x1bcbb36671b6f4,32,58),(0x17e863a2fd093e,32,60),(0x62be30ac655718,32,61),(0x34ccbfa341c148,32,62),(0x15bcc9904ab7b8,33,36),(0x1ff486cd13f566,33,52),(0x305b51e4d22dca,33,55),(0x257a5a7abe2c5a,33,60),(0x16c367b05a00d24,35,44),(0xd8d0c4bd04e7e2,35,45),(0x14cb542b4cb7772,35,58),(0x5b62eaf3e02350,35,62),(0xf0970ffc74d1a,36,38),(0x1bd59e146d63a6,36,39),(0x11adf7034e21ed2,36,44),(0x3cd425d71d76b8,36,51),(0xa6299465357630,36,54),(0x7e8a77ef646408,36,59),(0x437bbbd37e1f5,38,61),(0x5426011e3d18c,39,61),(0x4d32a83934353,39,62),(0x4c53b5d2b47e0e,44,45),(0x3f24d5e508cba8,44,58),(0x2f5aba53c14dd1,47,47),(0x14272651764b31,47,62),(0x2a322908a9cf9e,48,48),(0x283142511995eb,48,52),(0x51e6aed6dc26e9,48,53),(0x21244acff0ee2,48,60),(0x6f7e0f72300236,51,60),(0x57207b69fbbd8a,52,53),(0x2715087c642e43,52,62),(0x602b9617324fbd,53,53),(0x77d2612e1a3964,53,56),(0x797deb326c5b5,53,58),(0xed755850962204,53,60),(0x28f25b3a1eae82,55,55),(0x1693c8e78c12ca,55,60),(0x209973eb42fda1,56,62),(0x5067c001b84a7e,57,58),(0x2b7b72164550ea,57,59),(0x7cf5154a118aab,58,59),(0x2c3a79c1bbfc50,60,61),(0x39d61527f85e0c,60,62),(0x36b1c65f13cb9,61,61),(0x17bc4b2bdfc3ee,62,62)]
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
theorem conclusion : AffineWireTree.Solves t10363 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10363

namespace W113Vega13.C00.N10365
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10365
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10365.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,40167,0x110012001011,[.raw 2 0x35f7f75 25 0x13e020a37053514340a3305300420021906180611020e1e15]⟩,⟨2,0x1b704,0x110021001011,[.raw 2 0x35fdf75 34 0x13e02323d02933701c834019630322f012a022902263220321d1e1901e61803f419]⟩,⟨2,56263,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13702013802]⟩,⟨2,83627,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d0201380137013306]⟩,⟨2,0x24bfc,0x1110021000011,[.raw 2 0x15fdff5 19 0x13e0137013406053e05300220021d06180a0b]⟩,⟨2,34108,0x1001010101112,[.raw 2 0x1f77757 10 0x130020c020306013d02]⟩,⟨2,0x43cd9,0x110101010002,[.raw 2 0x35dddff 10 0x13d020130020c020306]⟩,⟨2,0x24871,0x11011000012,[.raw 2 0x3d75ff7 10 0x1320201380137013606]⟩,⟨2,50132,0x1021010101110,[.raw 2 0x1f77757 29 0xf371935053305300f2c0127282302200c180211061014032819013d02]⟩,⟨2,23060,0x1021001010001,[.raw 2 0x1f7ddfd 17 0x13b02053e05300220021d021804100a0d]⟩,⟨2,22393,0x120110101110,[.raw 2 0x37d7757 17 0x53e05300220021d021804100a0d013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10365.length) := [(8454,0,0),(16191,0,1),(15616,0,2),(17105,0,3),(16505,0,4),(16084,0,5),(15878,0,6),(17138,0,7),(16096,0,8),(16204,0,9),(15466,0,10),(15757,0,11),(17106,0,12),(8293,1,1),(16767,1,2),(16042,1,3),(16792,1,4),(16215,1,5),(16461,1,6),(15845,1,7),(16227,1,8),(16271,1,9),(16131,1,10),(16768,1,11),(16003,1,12),(0x21eac,1,17),(0x81418,1,24),(0x2c89d,1,47),(0x128847,1,52),(83006,1,58),(0xcec6f,1,59),(8750,2,2),(15219,2,3),(16809,2,4),(16320,2,5),(16885,2,6),(14962,2,7),(16337,2,8),(16356,2,9),(16768,2,10),(17403,2,11),(15218,2,12),(8681,3,3),(16308,3,4),(16095,3,5),(15710,3,6),(17545,3,7),(16078,3,8),(16165,3,9),(15347,3,10),(15402,3,11),(17369,3,12),(0x29363,3,62),(8724,4,4),(16051,4,5),(16420,4,6),(15951,4,7),(16042,4,8),(16283,4,9),(15433,4,10),(16904,4,11),(16313,4,12),(8176,5,5),(16368,5,6),(16109,5,7),(16334,5,8),(16313,5,9),(16608,5,10),(16312,5,11),(16104,5,12),(8284,6,6),(15593,6,7),(16370,6,8),(16347,6,9),(16642,6,10),(16779,6,11),(15699,6,12),(8899,7,7),(16123,7,8),(16161,7,9),(15454,7,10),(15145,7,11),(17560,7,12),(8181,8,8),(16296,8,9),(16605,8,10),(16313,8,11),(16068,8,12),(8148,9,9),(16353,9,10),(16352,9,11),(16179,9,12),(8800,10,10),(16541,10,11),(15350,10,12),(8639,11,11),(15395,11,12),(0x14632a,11,48),(0x174e6f,11,53),(0xf74e1,11,56),(0x29e06c,11,57),(8700,12,12),(0x298ec,13,48),(0x3be01,14,55),(0x33086,15,48),(37347,16,48),(0x13aa07,17,35),(0x3b9d6,17,52),(0x42211,17,53),(0x3c652,17,55),(0x2acc3,17,62),(0x3a780,18,35),(0x2a295,19,52),(0x771b8,19,55),(0x18a463,24,34),(0x59f69,24,36),(0x25dee,24,48),(0x4aa77,25,55),(73999,26,55),(87693,27,55),(19894,29,47),(0x27d8c,29,52),(0x2a42f,29,61),(0x54f21,30,55),(0x6d459,32,36),(43607,32,57),(0x20624,32,62),(0x357b6,33,52),(5286,33,55),(0x9d616,34,34),(0x356b3f,34,36),(0x623cc,34,47),(0x102943,34,48),(0x1f2a9,34,52),(0x6bd10,34,61),(0x2764c6,34,62),(0x20d2cd,35,35),(57281,35,39),(0x118120,35,44),(0x2119d1,35,48),(0xc99ed,35,54),(0x728f0,35,55),(0x19666f,35,57),(0x23b620,35,62),(2904,36,39),(0x171903,36,47),(0xd9b58,36,53),(0x1e860d,36,59),(0x69224,44,62),(0x1be1c,47,47),(0x86bd7,47,48),(32765,47,53),(0x198055,47,57),(0xe102d,48,52),(0x21852e,48,53),(95047,48,55),(0x34b6e,51,62),(0x49575,52,52),(0x14c2cc,52,53),(31984,52,54),(0xe4131,52,56),(0x5999e,53,55),(0x115f44,53,62),(0x2a37c,55,60),(0x84217,56,57),(0xad57a,57,60),(0xffc44,57,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(58369,![1,2,1,1,4,-1,0,-1,-1,0,-3,2,1]),(906,![11,17,14,5,40,-9,2,-5,-9,-1,-32,18,5]),(661,![24,-10,-34,34,-4,-5,-18,40,-5,-3,-25,-29,34]),(1843,![2,-1,-2,-4,2,2,-1,3,2,-3,-1,0,-4])]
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
theorem conclusion : AffineWireTree.Solves t10365 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10365

namespace W113Vega13.C00.N10366
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10366
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10366.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x3db81cc0d7c7774b5fe,0x12011000011,[.raw 2 0x3df5ff5 12 0x13202013e01380137020308]⟩,⟨2,0x44f3da657d5d387c98,0x112011000011,[.raw 2 0x35f5ff5 12 0x1380137013206013e020304]⟩,⟨2,0x3ebec8160741412b62,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02013e020304]⟩,⟨2,0x53837d41c7ffc2b150,0x110011001211,[.raw 2 0x35f5f75 8 0x12e020304013e02]⟩,⟨2,0x5f0bc3a8f429c9eed8,0x1001010211001,[.raw 2 0x1f77d7d 12 0x12d02013e0139012f022308]⟩,⟨2,0x1f2fd55741ccf53abf8,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d02013e0139012e06]⟩,⟨2,0x45a4e78c788a3a72ae,0x110201001011,[.raw 2 0x35fdf75 26 0x139027d3e193d19371930192f4b2e042901260a196418029315]⟩,⟨2,0x1813a8a2c9368ab23e,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13702013802]⟩,⟨2,0xbcabff542011fb970,0x110101000112,[.raw 2 0x35ddfd7 10 0x13e0139012e06012d02]⟩,⟨2,0x27f72be36c783ac0ec,0x1102100111100,[.raw 2 0x17df55f 12 0x13e01380137020308013202]⟩,⟨2,0xcd84f9d706021eca22,0x110101010002,[.raw 2 0x35dddff 10 0x13d020130020c020306]⟩,⟨2,0xbcaba35043a672613a,0x2110010001111,[.raw 2 0x35f7f55 8 0x137020304013402]⟩,⟨2,0xf426751e78059723e,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x5e9a487e257d0cf482,0x120101010001,[.raw 2 0x37dddfd 29 0x13d020a3e053a0f3719350530232c022728230a20081a0a1806104119]⟩,⟨2,0x926b3343e4ca9fe43e,0x120110101110,[.raw 2 0x37d7757 10 0x12f0222020306013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10366.length) := [(0x2040dc435de81765a08,1,17),(0x58cd9532e032e54856c,13,35),(0x4cd643a2d6a3829f578,13,55),(0x836d7c729503d63d528,13,57),(0x40dbb357d4ca60ab014,15,36),(0x35ca96a0e7acf2d0232,15,44),(0x2a9176dbf9e8971bf52,15,50),(0x32a45cd3f7ddbde9d0,16,44),(0x1f30dd0f4aeccb6b0a,16,47),(0x150063f9b1f63d0d216,16,50),(0x63591696c5950597954,16,58),(0x327a0d6e5be834d46f2,17,52),(0xc253a2538bf35753ec,17,53),(0x4683cc8d807029eecf8,17,60),(0x12de5e888543d083998,19,60),(0x1af75b973e59bfd42b8,20,36),(0x112e073c9b8e4c10cf4,20,47),(0x479f9b510a47e60478,24,24),(0x7d5196813b4c56c24d8,24,34),(0x10483aad156bf86188,25,32),(0x952435883b53187cf9c,25,34),(0x4acbba87ba82feef94,25,35),(0x3f49572555f96df8b94,25,44),(0x24bc81e4900d40cdbc0,25,53),(0x1c5e4e0861259581654,25,57),(0x1034abb1145086c281c,25,59),(0x7ac9df24d4032f69ab0,26,35),(0x92f7314937b1471a1a,26,60),(0x24775aaab5a67de7336,29,47),(0xf76b1a28cb84eeeb02,29,48),(0x1ccad6f6893b7e64f8a,29,55),(0x201a2da36776a66c28e,29,58),(0x3066927f182e8715a06,29,61),(0x6e6ba19de1db9d79634,30,35),(0x41c5aff4386f1178f8c,31,55),(0x4e3873147f0417b2e28,32,36),(0x50a0826de33df630856,32,57),(0x18b94e823593670361a,32,58),(0x28e0ac5b90015127c1a,33,60),(0x5b579b57fbae7fbc28,34,40),(0x4aa999529384b37c78,34,47),(0x6843f928a03ab80d28a,34,50),(0xa2ab9c9a805a0db938,35,38),(0x31ee34fb28ee434cea,35,40),(0xd14b775b4ba333508,36,38),(0x5617c606d4916b72c6,36,40),(0x5a0aa7830394c27910a,36,44),(0xe9ad11b7cfea2c454,39,55),(0x7d852ce181319815c,39,57),(0x46755f88a8949e25c9,40,44),(0xca3a88169e9a7664c,41,48),(0x4121a8088f02f87d1,41,55),(0x84c2552167354f69e,42,55),(0x4b9b987723bc9053f3b,44,47),(0x5b1742351683b47c537,44,50),(0x1a6e7c3a1627e7cfd91,45,45),(0x207d2154689c783664c,46,53),(0x4bf2cd2c4b9a6f3b60e,47,48),(0x1a7e694f85fe6f8341a,47,51),(0xc79d9493d28a5b995c,47,57),(0xa0a5171b894a80e51f1,47,62),(0xc2c780f2a1b5fdc663,48,48),(0x621694dfccd623627fb,48,55),(0x236f1ff198d11e551c8,48,61),(0x4f1c01c057af8be1f9,48,62),(0xd7e5d8ca2ae5701a05e,50,50),(0x450a728aea7b609ffed,50,61),(0x70efdc5f401e59b27f6,51,52),(0xaeeda2fa340dd2449,51,58),(0x2fd1ec8f86974c10b9d,52,53),(0xcd62ce416cb197baa4,52,59),(0x37a2b45c2c2e0702a3e,53,58),(0x487b4c84bfc974d715d,56,62),(0x1a312a1542c28592071,57,60),(0xf64f6a5bcdcc1b30bb7,58,59),(0x1f262aea409947ec92f,58,62),(0x1147370e8a8202700efc,60,62)]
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
theorem conclusion : AffineWireTree.Solves t10366 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10366

namespace W113Vega13.C00.N10367
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10367
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10367.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x5d8b0f274db3af32,0x21011000011,[.raw 2 0x3f75ff5 14 0x13202013c01380137020c02040a]⟩,⟨2,0x7de67797c562d9a,0x110101000112,[.raw 2 0x35ddfd7 10 0x1380137013306012d02]⟩,⟨2,0x2b0e74036d10d466,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x3519b0f898ee17cc,0x20110101100,[.raw 2 0x3fd775f 14 0x13c020704013b01380137020108]⟩,⟨2,0x9bfd90aaa2a091e,0x1020110101100,[.raw 2 0x1fd775f 40 0x3903c643a01c8374b2d642c0827072602de24281928183217320f01c80c04d81b01380137013506]⟩,⟨2,0x41bfdf058572192,0x120110101100,[.raw 2 0x37d775f 14 0x13c01380137020708013b020104]⟩,⟨2,0xe92037d4b5b4dd2,0x10101000112,[.raw 2 0x3dddfd7 10 0x1330201380137012d06]⟩,⟨2,0x369bbaf18365a4b2,0x110201001011,[.raw 2 0x35fdf75 19 0x1390205370a340530052e021d0618020f0f0f]⟩,⟨2,0x1530ea5fef38d300,0x1001210110100,[.raw 2 0x1f775df 19 0x5370a340530052e021d0618020f0f0f013902]⟩,⟨2,0x9f468c73c24e37c,0x2110010000111,[.raw 2 0x35f7fd5 8 0x137020134020304]⟩,⟨2,0x180830ee3f43bb24,0x10012001111,[.raw 2 0x3df7f55 12 0x13a02030401380137013406]⟩,⟨2,0x488303619bcb8cc2,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020134020304]⟩,⟨2,0x31838bcc324abdd,0x1001011210001,[.raw 2 0x1f75dfd 16 0x134012e012d06013c01380137020108]⟩,⟨2,0x107dca29c7a44477,0x1101011210001,[.raw 2 0x1775dfd 16 0x13801370134012e012d0a013c020104]⟩,⟨2,0x17f2d29784d183bd,0x1001011210011,[.raw 2 0x1f75df5 26 0x12a01290128012701261421141a461901af11013c0138013706]⟩,⟨2,0x8c9977dd42e04b3,0x1101011210011,[.raw 2 0x1775df5 29 0x19380a370a30142e041a0e190413061202110610040f0a0d3719013c02]⟩,⟨2,0x1e4b883fd90ca67c,0x121001010011,[.raw 2 0x377ddf5 40 0x138013701350603903c643a01c8374b2d642c0827072602de24281928183217320f01c80c04d81b]⟩,⟨2,0xc7c8b1250b844fe,0x10100201100,[.raw 2 0x3ddff5f 29 0x13c0219380a370a30142e041a0e190413061202110610040f0a0d3719]⟩,⟨2,0x39ba051a7b05ff4c,0x110100201100,[.raw 2 0x35dff5f 26 0x13c0138013706012a01290128012701261421141a461901af11]⟩,⟨2,0x22fc161c92b7f7c4,0x1021010110100,[.raw 2 0x1f775df 21 0x53c053b0537052f1423021d0618020d0a11013902]⟩,⟨2,0x1f46a2622e2302c,0x1000100111102,[.raw 2 0x1fdf55f 10 0x1360201380137013206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10367.length) := [(0x2088c6e88fada51f0,1,17),(0xb1225aa6f528422,1,39),(0x6e46b4252ebbcaf8,3,16),(0x1ac2d2a00b3ccd72,7,48),(0x2b70dc075f07bf10,13,24),(0x1ed98972eb3c54ac,13,33),(0x8da9f84d584a8eb0,13,53),(0x5392520b23a46ae4,14,47),(0xe90fce65a094cfe6,15,55),(0xf70f752bc78c9550,15,60),(0x2340504117acca0e,16,46),(0x467b962cad3a31f8,16,55),(0x6f30fba53ac97d42,16,58),(0x2e027f897c944ba0,17,29),(0x11c96473975c908c,17,36),(0xa7ac0659d056d3b0,17,47),(0x4d87e8ebf1e49274,19,55),(0x12b97e6aa64b270a,19,57),(0x26894d34226737a0,24,24),(0x8f70410fd0a1f0c4,24,34),(0xeefb82dd55bbc790,24,35),(0xc8adbe63bf3ee146,24,44),(0x3973e4b03c34bf56,24,48),(0x60ffcbef8c29aa2e,24,50),(0x59af1d195a7c0814,24,60),(0x2120d1d994c9e200,25,25),(0xfc6be76112cd720,25,26),(0x1326f80fefc98e94,25,44),(0x916c8557d13f9b82,25,48),(0x5a98466f5fc3bd80,25,54),(0x39741c1e0f0c9986,25,55),(0xe599b15eafe78968,25,57),(0xe509433885c4f5c8,26,35),(0x882092aee89f66b8,26,55),(0x4ed3438b54ee6b74,28,56),(0x255f8a3a620c610c,29,31),(0x33e9d5f591d2c52e,29,46),(0x39d201c8773b9a50,29,47),(0x59d422ed79a5610a,29,57),(0x3a8bc22272b89bfc,29,58),(0x39563f463fa3a6b6,29,59),(0xbfd2048216c3b7a,30,55),(0x99c7683864ff664c,30,60),(0x3285fe29577ce34,31,48),(0x60733bd79b610486,31,53),(0x127a98c2c8ff91a68,31,55),(0x865efef3ae7907c6,31,60),(0xadd31468257f9554,32,36),(0x286ee3eaf113aee6,33,47),(0x1c291ec0513d73a2,33,53),(0x81f7789308e1298,33,55),(0x71ad29812667224,36,42),(0x17c17dd569ce869ca,36,60),(0x97681c234f76ba1,38,55),(0x2c3a97d004a8115,39,47),(0x632e50f91a1496a,39,58),(0x646c4d6359d27ec,41,55),(0x316708d57b8f18e,42,55),(0x433db83ac066ab,44,48),(0x1aff5671c1870f589,44,50),(0x1c1d6e81dde64914,44,58),(0x2554c03a5001ad64,45,45),(0x1d88c5dd0fc6065d5,47,48),(0x260990781af35c9d6,48,50),(0x6952d1c2ed6245d3,48,56),(0x2daf5909c6a132ee,51,52),(0x2046c4cacdc5ce0ed,52,52),(0x72212c0b7db1920,52,59),(0x4683d3162e682897,53,59),(0x3a8599a017fb7640,56,60),(0x147864f7cd6c319de,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t10367 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10367

namespace W113Vega13.C00.N10368
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10368
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10368.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x4f5cb3b,0x2110010000111,[.raw 2 0x35f7fd5 8 0x137020134020304]⟩,⟨2,0x62066e7,0x1110010000112,[.raw 2 0x15f7fd7 10 0x1370201380133012d06]⟩,⟨2,0x470e55c,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x3ef3dbe,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13702013802]⟩,⟨2,0xb8aa01,0x1120010000111,[.raw 2 0x17f7fd5 32 0x13702193b05391e3837353c343c3219313c2c01280a223a200e180a1401911b]⟩,⟨2,0x53fe5e1,0x1110010000121,[.raw 2 0x15f7fdd 12 0x13702013b01350134020308]⟩,⟨2,0xc7edb0b,0x11011000012,[.raw 2 0x3d75ff7 8 0x132020136020b04]⟩,⟨2,0xd8f06,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013402]⟩,⟨2,0x4256b72,0x1021010001011,[.raw 2 0x1f77f75 19 0x12c0205370a340530052e0620021d020f0f0f]⟩,⟨2,0x2cbaa87,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020b04012d02]⟩,⟨2,0x2af762b,0x1100110101120,[.raw 2 0x17d775f 8 0x13b020c04013502]⟩,⟨2,0x3ddba35,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x8213479,0x11001010021,[.raw 2 0x3d7ddfd 8 0x13502013b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10368.length) := [(0x88d47,0,0),(0x111a60,0,1),(0x111a5c,0,2),(0x111995,0,3),(0x111b46,0,4),(0x111b06,0,5),(0x111a6e,0,6),(0x111a64,0,7),(0x111947,0,8),(0x111939,0,9),(0x111af1,0,10),(0x111a67,0,11),(0x111854,0,12),(0x88e3f,1,1),(0x1117f0,1,2),(0x1118e5,1,3),(0x11178a,1,4),(0x11195a,1,5),(0x111a24,1,6),(0x111af2,1,7),(0x111b8d,1,8),(0x111d95,1,9),(0x1118a7,1,10),(0x111a43,1,11),(0x111b38,1,12),(0x88dcd,2,2),(0x111f59,2,3),(0x11188d,2,4),(0x1119b5,2,5),(0x1119dd,2,6),(0x1119f4,2,7),(0x111ac8,2,8),(0x1118dc,2,9),(0x111b8d,2,10),(0x111907,2,11),(0x111dd8,2,12),(0x88edc,3,3),(0x111eba,3,4),(0x111698,3,5),(0x111790,3,6),(0x111b4b,3,7),(0x111b15,3,8),(0x11195f,3,9),(0x111a86,3,10),(0x111686,3,11),(0x111bd5,3,12),(0x1275b438,3,35),(0x88b02,4,4),(0x111d5e,4,5),(0x111b44,4,6),(0x111a42,4,7),(0x1118db,4,8),(0x1116f6,4,9),(0x111caa,4,10),(0x11185e,4,11),(0x111d24,4,12),(0xa3d8eff3,4,35),(0x88e2a,5,5),(0x111a49,5,6),(0x111aeb,5,7),(0x111850,5,8),(0x11186f,5,9),(0x111c07,5,10),(0x111c40,5,11),(0x11144c,5,12),(0x88c57,6,6),(0x111b2e,6,7),(0x111b9b,6,8),(0x111af5,6,9),(0x111922,6,10),(0x1119e2,6,11),(0x1119ce,6,12),(0x88d46,7,7),(0x11185a,7,8),(0x111979,7,9),(0x111ba7,7,10),(0x1119f5,7,11),(0x11185e,7,12),(0x88dda,8,8),(0x111c97,8,9),(0x1118ec,8,10),(0x111cad,8,11),(0x111cb3,8,12),(0x88f4c,9,9),(0x1116df,9,10),(0x111ac9,9,11),(0x111e45,9,12),(0x88dd5,10,10),(0x111788,10,11),(0x1118c1,10,12),(0x88d3e,11,11),(0x111d65,11,12),(0xd6469270,11,53),(0x5f35ddd0,11,57),(0x50fc263e,11,59),(0x88d8f,12,12),(0x598cd3d,13,48),(0x152db236,13,51),(0x26db2ce4,13,54),(0xbbdd12e,13,55),(0x21ef0f7,14,55),(0xd907b4b,14,59),(0x18359cc,15,54),(0x21e5bc5,15,58),(0x65a4bab,15,59),(0x51d4a2c,16,55),(0x36b8ff85,16,58),(0x3b927e5,17,35),(0x556ee11,17,44),(0x22952e3b,17,52),(0x16be7536,17,55),(0x41f56cdf,17,59),(0x12fe898b,18,52),(0x1b8ec171,22,59),(0x3724e736,24,36),(0xd7da96,24,44),(0x16efd0b,24,52),(0x5db2a42,24,53),(0x1579561,24,57),(0x5f8c1f,25,32),(0x5dc89d3,25,35),(0x25404ca7,25,44),(0x10fa285f,25,52),(0x852a1d9,25,53),(0x28cfe16,26,52),(0xc92f303,27,55),(0x37d59fa7,32,36),(0x1820dbc,32,59),(0x8445e17,33,35),(0x8c69eee,33,52),(0xa1f0e85b,34,36),(0x5ddbd749,34,59),(0x17ff8b00,35,35),(0x2e772724,35,45),(0x2903c24,35,54),(0x1c74071,35,59),(0x1ec4c6fd,36,44),(0x86f334f,36,45),(0x69150277,36,48),(0x3202a2ac,36,50),(0xe9b6f1a,36,53),(0xf6221a08,36,57),(0x1b4c88a8,36,58),(0x410d8d,38,53),(0xc7fe7f,38,57),(0x4ed1c2,39,59),(0x297c21d,40,59),(0x43ac80,42,59),(0x42152490,44,45),(0x60a5d56,44,54),(0x129e6f7b,44,58),(0x1c38100d,45,52),(0x891a87d2,46,53),(0x3226341,47,54),(0x99228aa,47,55),(0x590ddc9,48,59),(0x1c556eea,52,54),(0x4b877944,52,58),(0x61bd9279,53,56),(0xe6caf59,55,59),(0x8b95884,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xdcd25,![2,-4,-4,-2,-2,2,-3,2,1,0,2,1,-3]),(0x48d55,![19,-38,-40,-21,-19,18,-25,23,10,3,16,13,-28]),(0xae4a1,![3,-5,-16,23,-40,16,13,-7,-1,-7,3,-5,32]),(0xcfa85,![5,-36,22,28,21,10,-4,-4,-12,-40,25,-5,-5]),(0x124369,![2,0,2,-10,4,8,-18,18,7,-7,-11,-40,15]),(0xbf0e2,![11,-7,-22,-32,4,30,-1,12,-15,-15,12,5,-40]),(0xf49b6,![19,-17,-13,40,-3,16,-11,-13,-15,-15,13,14,8]),(0x106750,![1,4,8,14,12,-2,-11,19,-10,-10,7,-40,-6])]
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
theorem conclusion : AffineWireTree.Solves t10368 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10368

namespace W113Vega13.C00.N10369
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10369
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10369.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x972a06cef070ba,0x12011000011,[.raw 2 0x3df5ff5 27 0x132022d3a1e370535053314300a2c04210820021d0a1810114117]⟩,⟨2,0xc7eed58254eafe,0x21011000011,[.raw 2 0x3f75ff5 27 0x132020f3a14370a360a350534052c0a20021402110210040f2317]⟩,⟨2,0x9e213f176379e4,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020b04012d02]⟩,⟨2,0x347252c6ba522e,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020134020304]⟩,⟨2,0xd7c2e4ade3e38,0x110201001011,[.raw 2 0x35fdf75 19 0x1390205370a340530052e021d0618020f0f0f]⟩,⟨2,0x4eec38501d5204,0x1001210110100,[.raw 2 0x1f775df 19 0x5370a340530052e021d0618020f0f0f013902]⟩,⟨2,0x69bfe9c4bfa424,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x334a6a049646e,0x2110010001111,[.raw 2 0x35f7f55 8 0x137020304013402]⟩,⟨2,0x2e0d95451c5b24,0x1102100111100,[.raw 2 0x17df55f 27 0x2d3a1e370535053314300a2c04210820021d0a1810114117013202]⟩,⟨2,0x10064321e59bc4,0x1120100111100,[.raw 2 0x17df55f 27 0xf3a14370a360a350534052c0a20021402110210040f2317013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10369.length) := [(0x2464884e2f8be14,1,17),(0x173ff1560d8bf64,1,33),(0x15416c86b1e63ac,3,16),(0x11c2a786ede03dc4,3,35),(0xb8f63fad454970,4,44),(0x26d4f5674bbcb8,13,53),(0x12571245718ddba,13,55),(0x89d6190ec70e3e,14,47),(0x336ae30b2de4ffc,15,35),(0x3da15d37e7d19d8,15,36),(0xb2d69ada001e56,15,44),(0x2a991d8f40ec04,16,24),(0x1662ef1812b658,16,25),(0x179e6732e6d071a,17,52),(0x292bb5577a22c,17,55),(0x7b714050015a22,17,57),(0x7029ddbdf1aa6,19,52),(0xa3bf074a91f870,20,36),(0x12c569cd84f5760,22,36),(0xcdbaccbca1e1ce,23,58),(0x85dde04ac43f2c,24,35),(0x41323b643a01c0,24,44),(0x10afc461302f466,24,47),(0x11469f6be6cca08,24,48),(0xef8b1d6f5eedb0,24,50),(0x2ed7a91c3a0eb36,24,58),(0x1a70f4207b4c4c,25,32),(0x692cb7a544b9744,25,35),(0x197a8373fac7c7e,25,44),(0x173ab12c409b0ae,25,51),(0x1e0b251ce14b8ce,25,53),(0x3a019e803a4e4,25,54),(0x518622718a636a,25,55),(0x39011ddbcd358da,25,58),(0x14f7c236c799a62,26,55),(0x190f3137dc5e6a6,27,55),(0x109adbdbbab120,29,29),(0x3e34dcda45e406,29,47),(0x25d721123b78f8,29,52),(0x2e023df5893cea,29,56),(0x35767f04405d06,29,58),(0xf0c07798ce64a6,30,55),(0x6522df05d096d6,31,53),(0x4b1aefb9479e6,31,58),(0x186763be2d9116c,32,35),(0x1084cd13a8ab6d0,32,36),(0xb19de4429e21b0,32,47),(0xeae42dfadafd52,32,53),(0xd49413ab2e1c74,32,55),(0xffd602662dfe6c,32,57),(0xf450a912edade0,33,35),(0x1f3522b2c24b82,33,53),(0xc3222d6c156b0,33,55),(0x1206e42f1d45666,33,57),(0x3dacdec9d58e658,34,50),(0x26ff90ae31d048,35,38),(0x5cac1438b981524,35,44),(0x963057266d40a,36,38),(0x2c72ad90f063a0,36,40),(0x3daffaaa47315c2,36,53),(0x11d7b4438957fc,38,47),(0x14613011462e08,38,53),(0x58cbac0b6377c,39,53),(0x5ae3ddc7ea71b5,43,53),(0x221b9996866db52,45,50),(0x44c8e2e2d0c95dd,46,48),(0x3c2dc00c4954cb1,46,51),(0x28053fd1874004f,46,52),(0x445cfc3746ff4e,46,55),(0x9c9c93122af0623,46,58),(0x2f7413fac891468,47,48),(0x26c8302dabda94c,47,51),(0x100d390b01ec966,47,55),(0xa541f5cb029cdb,48,48),(0xc33960417ab608,48,52),(0x1e7c3626f733060,48,56),(0x82ae92075cbc71f,50,50),(0x3654b18e6c25715,50,58),(0x323f0d8dfd8632b,51,52),(0x128b77d4f4cb2ad,53,57),(0x480b539a3ac1298,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 81
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t10369 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10369

namespace W113Vega13.C00.N10375
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10375
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10375.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x184ba0cb49798f1d0,0x110101000211,[.raw 2 0x35ddff5 8 0x133020b04013b02]⟩,⟨2,0x28fcc6ddd6fe6e2e8,0x110101020011,[.raw 2 0x35ddff5 10 0x1350224020b06013b02]⟩,⟨2,0x17fd71edf461375bc,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020137020c04]⟩,⟨2,0x35a0079ffa3687568,0x11021000011,[.raw 2 0x3d7dff5 10 0x13202013b0224020b06]⟩,⟨2,0x1d39a6bd5a59f8220,0x111001020011,[.raw 2 0x357dff5 10 0x135020b04013b022404]⟩,⟨2,0x6eab4373d14e8158,0x111021000011,[.raw 2 0x357dff5 10 0x132020b04013b022404]⟩,⟨2,0xdd42c0d311ce7bc8,0x11001020011,[.raw 2 0x3d7dff5 10 0x13502013b0224020b06]⟩,⟨2,0x10ead1dad9e84bb1c,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x1cdf76ab48e71cc2c,0x1001010111200,[.raw 2 0x1f7757f 8 0x13b020133020b04]⟩,⟨2,0x5e4eb306130a4508,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013702]⟩,⟨2,0x1717ac01f13c0cf44,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13b0224040132020b04]⟩,⟨2,0xc63d8953845f3cc0,0x110012001111,[.raw 2 0x35f7f55 8 0x138020204013402]⟩,⟨2,0x3c1f822695a7fae6,0x110012001011,[.raw 2 0x35f7f75 8 0x138020134020204]⟩,⟨2,0xb4fa0009bab5928,0x10012001111,[.raw 2 0x3df7f55 12 0x13b01380133060134020b04]⟩,⟨2,0x70b78776f47454e6,0x110011001012,[.raw 2 0x35f5f77 12 0x13802013b013a0133022208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10375.length) := [(0x7fc7e1c0686f87160,1,29),(0x3775475ecfde0e5a0,1,32),(0x1c8375a0cb0243408,1,33),(0x340ae210955945310,11,16),(0x3ce7aa3632acb57c8,11,17),(0x3dc0ccc43d2a91f68,11,26),(0x419e22e6857ed8f80,11,33),(0x473702c4bfbd23600,13,54),(0x25f787bc3d91f1eb6,13,60),(0x412799b27b21cb42,14,48),(0x1bab38a81ac9ca810,14,60),(0x3945a80a93185cc8,15,16),(0x8ea13923ee868988,15,35),(0xd3aebad4118ecf060,15,36),(0x88e7948f57230758,15,54),(0x39bb6e15ee43ef7f4,16,46),(0x6468f8b1899e09c,16,54),(0x21d0dc0c18295949a,16,60),(0x1ae1060252203a6f8,17,34),(0x2118696dd28f766fc,21,56),(0xb370bfa5d1914d458,22,35),(0xd1ecc1c0d35fc6010,22,36),(0x47d01f1663bd6e24e,22,56),(0x2c727419fe253a26e,24,48),(0x8bcb04138bac50248,25,34),(0x2ff57067b4b3300b0,25,44),(0x113fa98dd59d64de8,25,48),(0x57f6c8fed0a15220,25,55),(0x16a3e91791f43e12,25,56),(0xc8c53de42d40aeeb6,25,60),(0x2997f5871be68ac38,28,35),(0x2615e39139e0ed196,28,56),(0x5b3194f7b17363c98,29,35),(0x807f39b3f4c891dc0,29,36),(0x1b9d1e817eb857370,30,56),(0x526fd1943527f8410,32,35),(0x12f8f9f26064bf9890,32,36),(0x15f97a46a48cf3b64,32,53),(0x94784d31d69e4e09c,32,60),(0x135d1d30f735588c80,33,35),(0x1c1e3f9c94e943618,33,36),(0x41ad0451204132500,33,53),(0x28435c567be3669cc,33,56),(0x62abbfb67a438e32c,33,60),(0x42e18d7a7f8e707bc,34,59),(0x136957e04bf7790ac,35,41),(0x1892be4a586b44e90,36,40),(0x17935f2e5a25960250,36,51),(0x11ca2095f8a68111b4,36,53),(0x2b20c8e2eca4f57c,39,46),(0x25949b72a013d388,39,48),(0x5a9c69fceae2025,39,56),(0x73ec93adc4d9e827,39,60),(0xa183206980811a7b,41,60),(0xdffd5de8aa387af6,44,46),(0x30da71e8933fdfbdc,45,59),(0xdf6bac6904f5d75d1,46,48),(0x94ab3c18e116980f8,46,50),(0x21e742ddb084686c4,46,51),(0x58f264c10af5b0d1c,46,57),(0xb956cc1258ea2846,47,48),(0xede9c139a098e7318,47,51),(0x1a337153edcc15c44,48,48),(0xc3b18a2a4159fa04,48,50),(0xd766712d2a3f2709c,48,52),(0x5abe19cf3e512a86e,48,59),(0x44df6e695719f4ca6,50,51),(0x91fd6a52cc85ad612,50,52),(0xb4b2f2254c9c4b411,50,56),(0x101de725f9ec358736,51,60),(0xd10be800df7aa8db6,52,53),(0x1241ee092a6f0ec416,52,55),(0x1bdb2377cf77790e4,53,53),(0xa190ba6beea02de46,53,56),(0xfb066dbbd80b186,54,54),(0x596ccbd99614119e3,56,56),(0x6db461ac4aa580302,60,60)]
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
theorem conclusion : AffineWireTree.Solves t10375 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10375

namespace W113Vega13.C00.N10376
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10376
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10376.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xa299ee3,0x1001010111200,[.raw 2 0x1f7757f 8 0x13b020133020b04]⟩,⟨2,0x14b02f90,0x11021000011,[.raw 2 0x3d7dff5 10 0x13202013b0224020b06]⟩,⟨2,0xb2d8ab,0x1012010000111,[.raw 2 0x1df7fd5 8 0x139020137020b04]⟩,⟨2,0x3255d86,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013702]⟩,⟨2,0x15b8b89,0x1112010000111,[.raw 2 0x15f7fd5 8 0x139020b04013702]⟩,⟨2,0x34c8415,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13c020c040132020b04]⟩,⟨2,0xa933a16,0x110101020011,[.raw 2 0x35ddff5 10 0x1350224020b06013b02]⟩,⟨2,0xb5eec6,0x110012001111,[.raw 2 0x35f7f55 8 0x138020204013402]⟩,⟨2,0x5671d2,0x110010201111,[.raw 2 0x35f7f55 29 0x53b0f3805360a300a2e052c1e220221042002160210140b1e19013402]⟩,⟨2,0x4d1b0bb,0x110210001111,[.raw 2 0x35f7f55 12 0x13c0133012c040b08013402]⟩,⟨2,0x15461a2,0x10210101110,[.raw 2 0x3df7757 23 0xa3c05370535053305320530052c022008101413013a02]⟩,⟨2,0x27b08b2,0x10110201110,[.raw 2 0x3dd7f57 25 0xa3c05370535053305320530052c022008101413013a022304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10376.length) := [(0x7ddf5,0,0),(0xfc153,0,1),(0xfbe16,0,2),(0xfbf2b,0,3),(0xfc0a0,0,4),(0xfbf7a,0,5),(0xfbaac,0,6),(0xfbad4,0,7),(0xfbf6e,0,8),(0xfb9f9,0,9),(0xfc1d2,0,10),(0xfc07c,0,11),(0xfbe33,0,12),(0x7dca3,1,1),(0xfbfdb,1,2),(0xfbbbc,1,3),(0xfba63,1,4),(0xfbb90,1,5),(0xfc15b,1,6),(0xfc2ab,1,7),(0xfbb8c,1,8),(0xfc07e,1,9),(0xfb917,1,10),(0x38ff816b,1,11),(0xfbdaa,1,12),(0x479d8323,1,34),(0x1f33528d,1,46),(0x39f3ec76,1,57),(0x7e1e5,2,2),(0xfbd85,2,3),(0xfbe20,2,4),(0xfbeea,2,5),(0xfba2b,2,6),(0xfbe34,2,7),(0xfbee4,2,8),(0xfb5ec,2,9),(0xfc154,2,10),(0xfbdc6,2,11),(0xfbe72,2,12),(0x7ded4,3,3),(0xfbd4f,3,4),(0xfbcd6,3,5),(0xfbefa,3,6),(0xfbf75,3,7),(0xfbce6,3,8),(0xfbfd5,3,9),(0xfbb79,3,10),(0xfbdcf,3,11),(0xfbdeb,3,12),(0x7df18,4,4),(0xfbb90,4,5),(0xfbf4e,4,6),(0xfc134,4,7),(0xfbba7,4,8),(0xfbff2,4,9),(0xfba1e,4,10),(0xfbe54,4,11),(0xfbe30,4,12),(0x7de64,5,5),(0xfbfb7,5,6),(0xfc05d,5,7),(0xfbccd,5,8),(0xfbf39,5,9),(0xfbb9a,5,10),(0xfbbee,5,11),(0xfbda5,5,12),(0x7dea9,6,6),(0xfb965,6,7),(0xfbfaf,6,8),(0xfbee9,6,9),(0xfc0c3,6,10),(0xfbf38,6,11),(0xfbd8d,6,12),(0x7dcc9,7,7),(0xfc082,7,8),(0xfb8b7,7,9),(0xfc31a,7,10),(0xfc092,7,11),(0xfbe55,7,12),(0x7de68,8,8),(0xfbf4c,8,9),(0xfbb7c,8,10),(0xfbbe3,8,11),(0xfbd9c,8,12),(0x7e1eb,9,9),(0xfbed8,9,10),(0xfbfca,9,11),(0xfbd4a,9,12),(0x7dcd0,10,10),(0xfba89,10,11),(0xfbdb0,10,12),(0x7e012,11,11),(0x1d6900216,11,12),(0x2003ddb6,11,16),(0x73edb75,11,26),(0x965976a6,11,36),(0x1650cc9a,11,44),(0x546ff667,11,48),(0x56114d89,11,56),(0x195f4789,11,60),(0x7df11,12,12),(0x29d4c343,12,32),(0x1a2d8b10,12,44),(0x1b2108c8,12,51),(0x42cb09b0,12,53),(0x9284b29f,12,57),(0xa5fc3c,13,48),(0x25fa821,13,51),(0xd4c2ed4,13,54),(0xcd4415c,14,48),(0x1b3b510b,14,56),(0x4aab417,15,48),(0x3bae197,16,34),(0x1c5de4d6,16,46),(0x306fa6a,16,56),(0x665608,17,35),(0x1d519ec,17,44),(0xbdae17d,23,35),(0x87180f3,25,44),(0xd1d400,25,51),(0x2829f830,26,35),(0x17b5ba08,27,35),(0x17b80f82,28,35),(0x17a1a52f,29,56),(0x4c7d36e,31,35),(0x6ae00a25,32,36),(0x12aad187,32,56),(0x10ab9726f,34,36),(0xd126df7,34,59),(0xcb96c6,34,60),(0x73a597a,35,45),(0x761092d,35,48),(0x31158b90,35,53),(0xb5318a5,35,55),(0xad704722,35,56),(0x2e295b3c,35,58),(0x1d3bd99e1,36,44),(0xc2e6f68,36,50),(0x2d54d3db,36,51),(0x32cb8b,39,56),(0x2de02dfc,44,46),(0xb32d5a4,44,47),(0x1dd10ea,44,52),(0x5dbab423,44,56),(0x1465e47a,44,58),(0x68850301,44,59),(0x263b27c3,46,51),(0x674e0ea,47,48),(0x268873c5,47,51),(0x2a961d1,48,52),(0x1161c347,48,57),(0x32e74d6,50,54),(0x1df8ac65,50,56),(0x372759f7,51,52),(0x65d05b62,51,56),(0x79682f,52,54),(0x8b545fa,52,56),(0x6463ee,52,58),(0x26f128b5,53,56),(0x9d2a89c,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x5aba7,![4,12,25,2,26,0,-28,1,0,-40,14,13,9]),(0x104055f,![2,1,-2,-3,-2,1,4,-3,1,-4,3,-2,1]),(0x3150fb,![3,1,2,-4,0,-2,0,0,-2,3,-1,2,4]),(0x41233,![23,-37,3,-13,-28,-18,31,35,-18,34,-40,-26,-3]),(0x22d43f,![0,21,-12,-31,-6,-5,40,-32,-5,11,17,-8,2]),(0xd625d,![0,12,36,-13,-27,7,-4,10,7,-32,13,-40,-4]),(0x5c765,![8,-24,23,9,-40,0,9,19,0,-3,-11,-9,23]),(0x1f7fa1,![4,3,25,3,2,5,-16,-2,5,-40,20,24,1])]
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
theorem conclusion : AffineWireTree.Solves t10376 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10376

namespace W113Vega13.C00.N10378
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10378
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10378.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xd62e0aab70cf5babd42,0x110201000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0x41788405df899da4962,0x1001010111102,[.raw 2 0x1f7755f 8 0x12d020204013b02]⟩,⟨2,0x26c36084503ee3e320c,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013b02]⟩,⟨2,0x4230f63a17bffc6d600,0x110101000012,[.raw 2 0x35ddff7 8 0x13b02012d020204]⟩,⟨2,0x408c20294512e041b74,0x1012010000111,[.raw 2 0x1df7fd5 8 0x139020137020b04]⟩,⟨2,0x661103ec427edb3274a,0x1112010000111,[.raw 2 0x15f7fd5 8 0x139020b04013702]⟩,⟨2,0x8b725dc7e95a66a0a66,0x1001010200011,[.raw 2 0x1f77ff5 24 0x13c022204012a012901280127012614214620141a01af11]⟩,⟨2,0x5d183513ca69181b566,0x1001021000011,[.raw 2 0x1f7dff5 17 0x13c02053805300220021d0218040f0a0d]⟩,⟨2,0xd1d1e451dba62ba651e,0x1001012000011,[.raw 2 0x1f77ff5 22 0x13c02012a012901280127012614214620141a01af11]⟩,⟨2,0x1015ee40250f837752,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020137020c04]⟩,⟨2,0x4e197b4d99058f011f6,0x11011000012,[.raw 2 0x3d75ff7 8 0x132020136020b04]⟩,⟨2,0xff3bb1ebd649e05102,0x110012001111,[.raw 2 0x35f7f55 8 0x138020204013402]⟩,⟨2,0x99a41f78f7bd45ecb4,0x110012001011,[.raw 2 0x35f7f75 8 0x138020134020204]⟩,⟨2,0x3d4f1e007100cfe82d4,0x10102111100,[.raw 2 0x3ddf55f 17 0x533052c0620021902180a0b013c020b04]⟩,⟨2,0x243fba024c7615b090,0x111011000012,[.raw 2 0x3575ff7 8 0x132020b04013602]⟩,⟨2,0x1d44c3e877136213dba,0x120101000011,[.raw 2 0x37ddff5 17 0x13b020539052c0a2304200418020d0a0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10378.length) := [(0x3d65ce4655989bf8f5c,1,26),(0x4abe1b778cae2da7324,11,13),(0x331bbcdbffd9a6e78e4,11,18),(0x172b346c04d719f74518,11,19),(0x1d2c165db160984401bc,11,26),(0x3c3fa35c4eaa04390e40,11,33),(0x14c4854ffa47988af02,11,38),(0x209e4a6e9f8c78575c,11,39),(0x6ef86f6b06d077248d6,11,41),(0xcb7b30ab7ea702dcb54,12,26),(0xf355d6dcd91bf332dbc,12,33),(0x3f3f170b5ce75b18938,13,17),(0x14c0b8003f6a04bc6bf6,13,44),(0x5d49943216c9ffd3d68,13,48),(0x47955f89eee437c72ec,13,58),(0xdcee96bb012b18d4488,14,57),(0xde5f637b1894b4e9d30,15,44),(0xf3345bb927492642a3a,15,48),(0x4c42f6d71656e252064,16,17),(0x650d9291b11c6537170,16,26),(0x25506194ae29697c694,16,33),(0x1ca7c384a0a569baf674,16,57),(0x2089b71026c4d389154,16,58),(0xa5f0177b87b5f0acc8,17,17),(0x1622ebe7d0caef2d19b8,17,35),(0x42c4f012740713e0c98,19,53),(0x1ee87a219e4fec6c5f98,19,60),(0x12508daaeb68aca2238,22,35),(0x86210af2c76e1b4ba3c,23,60),(0x397ccd60cc56c2fcde0,24,24),(0x1263545f67730307aba,24,38),(0x462f6df517d27890afc,24,44),(0xab82887d0841227cd5e,24,52),(0xe7781459070ba5bdf44,24,60),(0x184f4f7aea34c6d6fc60,25,44),(0x10e9a542e19f0a70ce44,25,53),(0x9b46609fe365ee9e8c6,25,59),(0x106150cc38b20fc3cdf4,25,60),(0x240218c84240acf42b7c,26,35),(0x3999d7ac8a4499ff0a4,26,44),(0x4fc6ffb1e090d19eede,28,53),(0xa50651150b30e6cee4,29,29),(0x5e16018209a30430270,29,59),(0x2af66580ce415bff74a,30,59),(0x1be927fbc7a7831edb36,31,44),(0xd2cd332b92fb1234086,31,59),(0x46a25e667e575468b48,32,32),(0xbc18c6637cd1badabe4,32,35),(0xb963d8d5970ddf6f16,32,39),(0x306f3281b6197ed806e8,33,35),(0xa41071002a90b90bf0,33,44),(0xda22e642e662b29efe4,33,53),(0xb644e49aa1ae66b2f94,33,59),(0x2524bcdfc9da9015642,34,40),(0x3d8f6f9533b95cd8c78,34,41),(0x4b2de559d44d3a38f1d0,35,48),(0xa0bf0a5e8e6636c58b,38,48),(0x8b1c71222e5508ff75,39,46),(0x340f8b4d0ad485a822,39,47),(0xa5ef6a3a2b068048a4,39,48),(0x3ad0efae04c7152292,39,60),(0x325d1a8272515ddcee,40,44),(0x10c1dcd68482c814dd4,41,59),(0x32f8464c6a1d3599af,42,53),(0x69eef7e6f9a4610098,42,60),(0x1678a0b67e5d5913a414,44,45),(0x2de986d511e8a917acf7,46,57),(0x98372639fc232caf52a,47,57),(0xeb07ee34e4f3ed0b54,48,50),(0x4c429a0aff43c5d971f,48,53),(0xfc7db5a94e9763c13ae,48,56),(0xb9a05023e7cc84cf0dd,51,53),(0x8d2ce06692bc2d3ae2b,53,54),(0x18a54b5de3d96e20130d,55,55),(0xc40f0c5e780ff62206c,57,57),(0xc08534c36cb09e06a8c,60,60)]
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
theorem conclusion : AffineWireTree.Solves t10378 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10378

namespace W113Vega13.C00.N10379
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10379
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10379.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xd7febf777e80ce58,0x21011000011,[.raw 2 0x3f75ff5 8 0x13202013c020c04]⟩,⟨2,0x7c6e19a1de639fe,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013b02]⟩,⟨2,0x4d12791aac5f5c34,0x1021011000011,[.raw 2 0x1f75ff5 6 0x12b02013c02]⟩,⟨2,0x46a3c4e723dd1462,0x1112010000111,[.raw 2 0x15f7fd5 8 0x139020b04013702]⟩,⟨2,0xaefd77a7bc3b8292,0x110201000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0x4abf194355d2ab2c,0x110101000012,[.raw 2 0x35ddff7 8 0x13b02012d020204]⟩,⟨2,0x4b718ec01a647206,0x1001010111102,[.raw 2 0x1f7755f 8 0x12d020204013b02]⟩,⟨2,0x292c47ca9cbf03c6,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020137020c04]⟩,⟨2,0x5167789177bd4448,0x120100111100,[.raw 2 0x37df55f 6 0x13c02012b02]⟩,⟨2,0x356d05b3f1cd082e,0x110012001011,[.raw 2 0x35f7f75 8 0x138020134020204]⟩,⟨2,0xdaac907c12dae6,0x1021010001011,[.raw 2 0x1f77f75 10 0x12c02013c0134012e06]⟩,⟨2,0xc1183f9a61d0c80,0x110101211000,[.raw 2 0x35ddd7f 12 0x13c01380134060130020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10379.length) := [(0x11d4e35a590db3990,1,33),(0x9302733bf11104,11,14),(0x1d036510369c381f4,11,25),(0x2ae80bbee3c6d96d4,11,26),(0x1e0905c014a7c2abc,11,29),(0x36df3a5110516867a,11,48),(0x3fb0d7656d85393bc,11,50),(0x2d1c63547dc28eee0,11,53),(0x2c6c2b875f37172aa,11,56),(0x2387238df4391ff52,11,58),(0x13a8d52695b06847c0,12,12),(0xc60afb44276f8cbc,12,16),(0x2868790ecfac07bf4,12,33),(0x646d8610f1373ce6,12,54),(0x58d1f7e0c877b638,13,34),(0x3ff496a2668f0e20,13,48),(0x27f9ff5d3693d118,13,54),(0x5e3b8068fd28be02,13,60),(0xee8cef8c9a82fb0,14,14),(0x42bff61ab3576f6c,14,17),(0x350bb0c6b0c586a,14,39),(0x18bafe0c337670cb0,14,59),(0x2ae9d6f094ccba0bc,15,34),(0x73fc4e17a9fbbeb6,15,60),(0x90a1af9ddbdcfc20,16,35),(0x896ee9bebecc129e,16,46),(0x19e96eec8446181e,16,51),(0x14582e2ac19a200,16,54),(0xe0dba91fffe85b4,16,57),(0x128503ffaa52736c,17,17),(0x1bf22e75dec6f5094,17,35),(0xa7214da43fe756ea,17,47),(0xb0424fb7abb1814,17,52),(0xb4f1dffa72685ed6,17,56),(0xbbd43e339b55864,17,59),(0x98fe1c745ca93ff6,18,59),(0x9f325c01c3af44aa,19,53),(0x2a2904eef31acbf8,24,34),(0x15b968a3897d2cb6e,24,44),(0x15ecb8b7b9e0c1c20,25,44),(0x63efac88b761c89a,25,53),(0x278012bbf450d446c,25,59),(0x44ccefca6c087674c,26,35),(0x5e729b3d213972b6,29,59),(0x6361b7b27c798f3c,31,59),(0xda0fb907fec75304,32,35),(0xdb2e8cb619f3a01e,32,53),(0x1ddc02ceb772eb448,33,35),(0xcd81aefe74e38a2,33,53),(0xa16deaa42ad7b680,33,56),(0xc7b237d368719bbe,33,59),(0xb403cb4596126146,34,50),(0x2dcae2de0e0518908,35,35),(0x1ce92d22273d5f302,35,51),(0x22eeb2e175e5847c8,35,54),(0xc0328325f1ab860e0,36,60),(0x71e6bcf59d22fd,38,44),(0x59079058abdd99f,38,48),(0x14d52d3a1e500,39,39),(0xafd8c7aed3029a6,39,48),(0x18a25bfb9510b56,39,59),(0x199ea3ff8a2d172b,44,46),(0x16c57d4d039acccd8,44,47),(0x4cbf6e29efbf0ba6f,44,50),(0x1d1f28091606922f,44,52),(0x4f9b68dd2c44a5dab,44,56),(0x220e25b646162ac52,44,58),(0x28acb39dda7814c25,46,57),(0x19909be53dc4fcd2d,46,60),(0x123a685774c07ee4b,47,57),(0x112c2b80129b41136,47,60),(0x38fa098e290b935bd,48,50),(0x136aa20485d2817eb,48,52),(0x35d3b637908be8c02,52,55),(0x74abfc13b9d1177d,53,53),(0x707c36659e7e90c4,53,55),(0x4d6bc0f471043fbe,53,58),(0x66321a4df5ae22e76,56,60),(0x921a840c55cd360f,57,57),(0x285d2638ef41d3837,59,59)]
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
theorem conclusion : AffineWireTree.Solves t10379 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10379

namespace W113Vega13.C00.N10382
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10382
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10382.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x12045a74762790343b75c38,0x1012010000111,[.raw 2 0x1df7fd5 8 0x139020137020b04]⟩,⟨2,0x2060b5d309165c4bf9233a2,0x11021000011,[.raw 2 0x3d7dff5 10 0x13202013c0224020b06]⟩,⟨2,0x13504b35d324d50b84d3542,0x111021000011,[.raw 2 0x357dff5 10 0x132020b04013c022404]⟩,⟨2,0x42387681b4272da12df136,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x10e8170a8f970f0654a5086,0x1001010111200,[.raw 2 0x1f7757f 8 0x13c020133020b04]⟩,⟨2,0xf3ace3ada2a318fd8ce360,0x1001010121100,[.raw 2 0x1f7775f 10 0x13c0201350224020b06]⟩,⟨2,0x927408744601de0ab67b7a,0x111001020011,[.raw 2 0x357dff5 10 0x135020b04013c022404]⟩,⟨2,0x7179db8bf8153016664b2,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013702]⟩,⟨2,0x73b9eff6761469488d2280,0x1001102111000,[.raw 2 0x1f5f57f 8 0x137020c04012e02]⟩,⟨2,0xf07dc4c2a3ee31817e8470,0x110012001111,[.raw 2 0x35f7f55 8 0x138020204013402]⟩,⟨2,0xc428526d9d74b6f01b3468,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13c0224040132020b04]⟩,⟨2,0x117ac5bc1e5e55b540ea7e,0x1102111000,[.raw 2 0x3f5f57f 8 0x13702012e020c04]⟩,⟨2,0xe3546467b0c23f6924d2dc,0x2101111000,[.raw 2 0x3fdd57f 8 0x137020139020b04]⟩,⟨2,0x3d6f4b935d84e2b5f8f88,0x102101111000,[.raw 2 0x37dd57f 8 0x137020b04013902]⟩,⟨2,0x4a1465b30ece58c37bde18,0x110010201111,[.raw 2 0x35f7f55 27 0x53a0f3805360a30052e1422022102200416020f1e0b1e17013402]⟩,⟨2,0xacaf676a7e6f3006a0c2a4,0x10010201111,[.raw 2 0x3df7f55 35 0x53b01c33a37387d36053341304b2e142c02280a22121d081c121602891b0134020b04]⟩,⟨2,0x39414715b2605fcff6832,0x10010201110,[.raw 2 0x3df7f57 36 0x13a02643b02f73605a33401c83001c82e042a0b28781d01aa120a0f500e0a940b08b319]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10382.length) := [(0xa71e7ddeffbc30fa986bd8,11,19),(0x319ddfffa434e03f1d1228,11,41),(0x784c932a9b4c03fdfcb880,11,42),(0x1556e2e603a8e2f53d75fc0,12,33),(0x211199cad3eec05bcb0b20c,13,35),(0x2566a3c03185245c001f4b0,14,14),(0x333d0efd2d6ad5975f716,14,39),(0x1f82a512b8fac4210f34a2e,14,53),(0x473b8d5c7e474816c18af64,14,58),(0x165b2bed750993d0b6fcc4,15,15),(0x326f06d52efcb65fdffc0,15,34),(0x60f2d88d7ed3a271ba51114,15,54),(0x5ad810776899609bafeff0c,15,58),(0x72828e2b64c0bf9fed064,16,16),(0x2f24d198077067173c0380,16,32),(0x1bb9a26dd5f3dcaf178eb9c,16,33),(0x83c1ab6192d37097e81cd8,17,17),(0xbe8b0caeaf012f613193a8,17,29),(0xf2be72dc26061cd9f84a,17,39),(0x1c3f2a9db30a535b89e5646,17,53),(0x97aedcd103173cb618ff5e,17,59),(0x10b11d06f9db9db31cd3600,18,29),(0x1cdd8e2561e69e993e94a54,18,52),(0x76c5f6965d04cae398c446,20,59),(0x2fc9051908e713b864b234,22,56),(0xaa7c1d34e5ddc4dca089f2,22,58),(0x8f87bedc3ae14995996bf52,22,59),(0x196d10360a9ad0d387ace20,23,44),(0x18d29fbb23495caa4a6d08c,24,24),(0x16e17eb5b57826ba684f760,24,44),(0x2506c7a90d1979f600cf35e,24,48),(0x1387d4c1ca26945b14b0524,24,59),(0x21abb784749c6d6319e4698,25,44),(0x1456c81cbf310b4d25fd1e8,26,59),(0x213c5841dfc6ea954a61450,28,36),(0x3e9e558be30fe97afb797be,28,56),(0x168e42a20364e04873855ba,28,59),(0xe0e32a26393ef9d5ff8474,29,32),(0x7e671e76b8156599667ed8,29,35),(0x48467dc97beecd6289a560,29,51),(0x382c7002d6e0bd5266a456,29,54),(0x8d0d786439cc69eae951bec,29,59),(0x2e1b2f6d741813749ef6e8,30,51),(0x1820c657a8bb7936826ef90,31,34),(0x3f766318ac8bc95deaa336a,31,44),(0x4735e8e8aba96ffb108768,31,51),(0xcc1ee26b3a903eb7d39858,31,58),(0x349d56a5f7feb5ace831910,32,44),(0x2192fd661436fbf1cbd6bf2,32,51),(0x16031f4a7a24fa95b6106e,32,57),(0xca848fea2ff6ca955a1e4,33,33),(0x65710462290c2dbc70f484,33,44),(0xd32e666f4448e6b2cd26a4,33,51),(0x2e3ab518729d579d789af0c,33,58),(0x138d54618c06fea8921a4a,34,40),(0x29dc471b3cc8a7d786fab4,35,39),(0xfd747b2f46466e5c8d474,36,40),(0x49bc532afaeedb2569d064,36,42),(0x4c15fa8ede952b353766b1,38,44),(0x3678a204ba2303ec962ddc,38,58),(0x7521cafad7b3ab6c001e4b,39,48),(0x16fb962d8622d0777e3143,39,52),(0x246e2f8c0ff0d7b2e862d1,40,48),(0x13f75ce9be7a4c3dc63db0,40,56),(0xe0e79f42b8ed65f6f1ff1,41,51),(0x425dfb3a5c4ad62427cad7,44,60),(0x35bb3f6f41b227be457442d,48,48),(0x2d96ca6ef84c9318451deec,48,55),(0xd6ad3e935ab740a1cf5a559,50,51),(0x37719f7a27c4536a13953b5,51,51),(0x41a8b1aea7ab18ab16b834,51,58),(0x4509e811075e32e86777797,52,52),(0x243c1559a205d2190d658e1,53,53),(0x4b6d9cdfcde0efb1e455225,55,55),(0x22ea11549c59dff5725d3ee,57,58)]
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
theorem conclusion : AffineWireTree.Solves t10382 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10382

namespace W113Vega13.C00.N10383
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10383
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10383.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x87edce7f2991aee11c,0x1012010000111,[.raw 2 0x1df7fd5 8 0x139020137020b04]⟩,⟨2,0x2eae5f06c6b521b3c4,0x1112010000111,[.raw 2 0x15f7fd5 8 0x139020b04013702]⟩,⟨2,0x7d3af2172b2f7cb38c,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020137020c04]⟩,⟨2,0x2007405562fde536b4,0x110201000011,[.raw 2 0x35fdff5 22 0x13c02012a01290128012701261421141a461801af11]⟩,⟨2,0x5e80b25451ee88c58c,0x1001010111102,[.raw 2 0x1f7755f 8 0x12d020204013c02]⟩,⟨2,0x23bed32595d4e46cac,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013c02]⟩,⟨2,0x53ebb08d05b02d410c,0x11011000012,[.raw 2 0x3d75ff7 8 0x132020136020b04]⟩,⟨2,0x5088f8c64f9a8ad2c8,0x111011000012,[.raw 2 0x3575ff7 8 0x132020b04013602]⟩,⟨2,0x16d222086c5e619350,0x110012001111,[.raw 2 0x35f7f55 8 0x138020204013402]⟩,⟨2,0x3ae6dab2ca91de364,0x110012001011,[.raw 2 0x35f7f75 8 0x138020134020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10383.length) := [(0xe51a36cd25d8933238,11,18),(0x2b664bffde73a29ae8,11,19),(0xccd9b0bbaa2c55e9b8,11,29),(0x1e48e01a5a7352b82a0,11,33),(0x10c8df6a3a63f87530,11,39),(0x614337ab7b8a3ae930,12,17),(0x3983edbf4668be5bae0,12,33),(0x40f4cacd5535d5d868,13,17),(0x4bf442e531275bc21c,13,53),(0xc7b18a69f7aac6b258,13,54),(0x19eb7fdb65e14a726e0,14,57),(0x1ff04ed12c01325170e,14,58),(0x773a2980861dd6e70,15,15),(0x13452eb5b9ed557458,15,24),(0x1a36eae22819738b78,15,33),(0x152a95c366dcb20ec5c,15,46),(0xcd070d505bb90b0e4,15,51),(0x8d6be6a7b80dc900d4,15,54),(0xcea34aa03ffc63d3d4,15,57),(0x13d36e87164f6e56aee,15,58),(0x8700d005e56ff42b0,16,47),(0x108254c296cfcce43f0,17,17),(0x763222c3cc4f7f1ec,17,39),(0x8279b307c67e8475aa,17,44),(0x160cf16095ed70f7a40,17,59),(0xb24a828d2f0b404038,17,60),(0x8271a00f84102b0d80,18,44),(0x54a33830758f90258,18,52),(0x7d65b526947974d20,18,60),(0xb7c3da4e5794733788,19,59),(0xc7bb1b7e88808d9d18,20,59),(0x540aaee05fbea15bce,21,58),(0x3325a048010f4dc348,21,59),(0xe48336bc4b8d90d1a0,22,59),(0xe5b6b21a005d7d5390,23,44),(0x11ddefed86ad20f8504,23,60),(0x6c935ba1ce362f1730,24,24),(0x1676a093e0ddab9e360,24,34),(0x1deea122337561cf0,24,40),(0xb5fb2c4a692d220894,24,44),(0x41f575e253a82aad24,24,50),(0x2d2c62b0b0e52d1718,24,57),(0xb9836dd21163785e6e,24,58),(0x37d01600c124cf0e64,24,60),(0x6b8d9a93cbede780ac,25,44),(0x2a28ea7bf6064fb54,25,52),(0x5b89d27721562dd4b6,26,44),(0x561043a90bb8770594,26,58),(0x612bc9e5b692d16dcc,26,59),(0x11ba01e40e9fa9646a,27,58),(0x6bfff81092d153bc62,28,44),(0x12b90bab0231bee396c,28,59),(0x21c6cb29f0e56a9f98,29,29),(0x2d4516975446eb3254,29,56),(0x6e5a4943f92287a41c,29,59),(0x157521e2929b6456420,29,60),(0x405e200f62d2c545ba,31,44),(0x71fc9238889fa7de72,31,58),(0x72a1a02f29a8c5002a,32,44),(0x518bc5b4243fb580b4,32,58),(0x1d82672942a598230ea,33,58),(0x13397811e1c61ccdb0,33,59),(0xab5969421b85316d9c,33,60),(0xa36b62bbe36485cb0,34,38),(0x68ef014bc8dd785a8,34,39),(0x15874de696ee3eb9b0,34,40),(0x4e03fbb6ecc986b70c,34,50),(0xb68e12c815b67284f4,34,56),(0xdb5755df22d7f62e,38,44),(0x13b03649554932c300,38,54),(0x61429f1a2ebdde72b,38,58),(0x1685a9509a4fc97b86,38,60),(0xd805d8f573d711786,39,48),(0x4666f469aa64b29c,41,60),(0xf49aafa7d1e4ec381,44,48),(0xaadc90bc8ff35f1df8,47,54),(0x415e31fe54336933fca,47,57),(0xc53f1dc0cf8cbe4242,49,56),(0x8e697f685b2a8d3bf4,52,55),(0x2d6b8440261672ea40,53,59),(0x1cafc1f82ca92a0ba50,55,55),(0x95c4703ba419e0f740,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t10383 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10383

namespace W113Vega13.C00.N10385
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10385
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10385.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x4bbe0,0x11021000011,[.raw 2 0x3d7dff5 12 0x13202013c0224020c020b08]⟩,⟨2,10373,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x1b769,0x110010201111,[.raw 2 0x35f7f55 27 0x53c0f38053605300a2e1e220221022004160210140b1e17013402]⟩,⟨2,73688,0x110012001111,[.raw 2 0x35f7f55 23 0x53c053a0f380536052e0221021f0211040e1913013402]⟩,⟨2,67235,0x110210001111,[.raw 2 0x35f7f55 14 0x13c0133012c0224040b0a013402]⟩,⟨2,0x23e8f,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13c0224020c060132020b04]⟩,⟨2,0x1cd23,0x1001010111200,[.raw 2 0x1f7757f 10 0x13c020c040133020b04]⟩,⟨2,37134,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013702]⟩,⟨2,0x1b3c5,0x110101020011,[.raw 2 0x35ddff5 12 0x1350224020b06013c020c04]⟩,⟨2,12146,0x10010201110,[.raw 2 0x3df7f57 12 0x13a0201340131012e020b08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10385.length) := [(2658,0,0),(6018,0,1),(6624,0,2),(6095,0,3),(6184,0,4),(5860,0,5),(5827,0,6),(5912,0,7),(6391,0,8),(6086,0,9),(6083,0,10),(6047,0,11),(6060,0,12),(3008,1,1),(6024,1,2),(6063,1,3),(6002,1,4),(6044,1,5),(6015,1,6),(6062,1,7),(5915,1,8),(6088,1,9),(6019,1,10),(0x840cd,1,11),(6096,1,12),(0x8274a,1,34),(0x17af80,1,46),(0x869bf,1,53),(0x2304e,1,57),(2723,2,2),(6109,2,3),(5858,2,4),(6076,2,5),(6257,2,6),(6166,2,7),(5592,2,8),(6009,2,9),(6037,2,10),(6011,2,11),(6142,2,12),(2846,3,3),(6071,3,4),(6327,3,5),(5810,3,6),(5917,3,7),(6177,3,8),(6018,3,9),(5902,3,10),(6040,3,11),(5633,3,12),(2974,4,4),(5960,4,5),(6143,4,6),(6098,4,7),(5946,4,8),(5975,4,9),(6041,4,10),(6025,4,11),(6080,4,12),(2756,5,5),(6279,5,6),(6096,5,7),(6166,5,8),(5785,5,9),(6239,5,10),(6024,5,11),(6266,5,12),(2885,6,6),(5903,6,7),(6089,6,8),(6204,6,9),(5900,6,10),(6012,6,11),(5865,6,12),(2970,7,7),(6183,7,8),(6008,7,9),(5997,7,10),(6016,7,11),(5852,7,12),(2615,8,8),(6486,8,9),(5957,8,10),(6029,8,11),(6585,8,12),(2772,9,9),(6108,9,10),(6017,9,11),(5698,9,12),(2956,10,10),(6014,10,11),(5917,10,12),(0x10c8b2d,11,11),(0x18fcbc,11,12),(90673,11,33),(0x7b2d5a,11,36),(0x2a63b2,11,44),(0x17d01e,11,53),(0x4dc0d9,11,54),(0x1f66b1,11,56),(0x153b96,11,57),(0x3ecc80,11,58),(2645,12,12),(0x1df8b8,12,34),(0x160d71,12,44),(0x1be50d,12,53),(0x135da2,12,57),(0xbf983,12,59),(0x4932d,12,60),(81482,13,44),(0x58994,13,54),(83088,13,58),(0x32664,14,58),(0x6e4b3,15,54),(0x1b8f2,15,56),(0x568a1,15,58),(0x88002,16,46),(0x38175,19,46),(0x51b7c,24,58),(0x1d7a9,25,44),(0x8c682,26,34),(0x2c369,26,44),(30506,29,58),(0x370bc,31,58),(0x5c971,32,36),(0x1edca,33,58),(0x6610e2,34,36),(0x123aee,34,56),(0x52522,35,35),(0x9435d,35,48),(0x13dfdb,35,50),(0x5cd64,35,51),(0x1967bd,35,53),(0x36b1ed,35,56),(18833,35,60),(0x4e0f19,36,44),(0x25f8ae,36,53),(0x111797,36,54),(0x2a0170,36,58),(0x4f9d2,36,59),(2745,40,58),(0xecfba,44,46),(0x28b6e,44,58),(0x106bf4,44,60),(0x10fa65,46,51),(0x76c74,46,56),(17202,47,54),(0x2587d,47,56),(10440,48,48),(0x35a68,48,50),(0x5ff1d,48,57),(0x20e12,48,59),(0x374a1,48,60),(0x4f5dd,50,56),(81065,51,51),(0x72daf,51,52),(0x523cb,52,54),(0x16fab5,53,56),(0xc1fb5,54,58),(0x1fe048,56,57),(0x1282e6,56,59),(65936,56,60),(0x4fb0f,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(59620,![1,2,0,-1,4,-1,-3,-1,-1,-2,3,0,1]),(66985,![2,-3,1,3,2,-2,-4,4,1,0,-3,0,-1]),(90661,![2,1,4,-4,-3,-2,0,2,0,0,0,0,2]),(270,![40,2,-23,-33,-2,39,-9,-5,-2,-3,-17,0,-39]),(838,![26,-5,-30,13,-8,-1,13,11,-40,15,1,0,30]),(3423,![22,4,-20,10,-11,-28,28,6,22,-40,12,0,-12])]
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
theorem conclusion : AffineWireTree.Solves t10385 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10385

namespace W113Vega13.C00.N10388
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10388
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10388.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x527ea19d1e0aa5d1a,0x10012000111,[.raw 2 0x3df7fd5 10 0x13d020137020c020b06]⟩,⟨2,0x728de37276e9ffcbe,0x21011000011,[.raw 2 0x3f75ff5 12 0x13202013e020c020b020408]⟩,⟨2,0xc14dca8fc401133a,0x121001010011,[.raw 2 0x377ddf5 27 0x135020b040f3e0a3d053c0538052d052506180210020f140c1915]⟩,⟨2,0x2f06e5f4fb960a35a,0x1210111100,[.raw 2 0x3f7755f 15 0x53805300220021d06180a0b013c02]⟩,⟨2,0x386645362ece8f6fa,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x20b80c21f0ef5d5e6,0x10101000112,[.raw 2 0x3dddfd7 8 0x13302012d020b04]⟩,⟨2,0x43d67399f842a5a68,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020b04012d02]⟩,⟨2,0x4f16606e5dbd8e2,0x21001010011,[.raw 2 0x3f7ddf5 29 0x13502193e193c0f380a2e052d0525142312180210060f040e320b2d19]⟩,⟨2,0x1114eea9d7fc272bb0,0x20110101100,[.raw 2 0x3fd775f 14 0x13e012f012d060135020c020b06]⟩,⟨2,0x4e242c1394e16fee8,0x10012001111,[.raw 2 0x3df7f55 10 0x13d0203040134020b04]⟩,⟨2,0x5497d563d5fdf966,0x1020110101100,[.raw 2 0x1fd775f 27 0xf3e0a3d053c0538052d052506180210020f140c19150135020b04]⟩,⟨2,0x5795ad55bc687b8f0,0x1120110101100,[.raw 2 0x17d775f 29 0x193e193c0f380a2e052d0525142312180210060f040e320b2d19013502]⟩,⟨2,0x10499bf9256c9194e,0x20100111100,[.raw 2 0x3fdf55f 27 0x13e020404053c0538053405320a2c05250219060e020d1e0b2315]⟩,⟨2,0x121717f709718bdf0,0x1110201000011,[.raw 2 0x15fdff5 15 0x13c02053805300220021d06180a0b]⟩,⟨2,0x7f06f91d1ad758d02,0x110012001011,[.raw 2 0x35f7f75 8 0x138020134020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10388.length) := [(0x12b92bdfff4fac8750,1,14),(0x3fc8a5aa6051aebc8,1,17),(0x4a95c8b57833b1c600,1,46),(0x3e371f9f95f059104,1,61),(0x106a7c805ff3ff3d34,11,31),(0x1ad46a53993bf4246,11,39),(0xf23e24ba28742708,13,26),(0xdccb51ce0ea33ec22,13,44),(0x19b36e6497e5617552,13,56),(0x5ef1d57c0ffc79f00,15,26),(0xb63f5c6b284dece2c,15,54),(0xacc7f2c03c45a9746,16,54),(0x14f9db8d9b9d9be78a,16,58),(0x377ffeacbdb7d8220,16,61),(0xb62b5b8b882a8561c,17,36),(0xf4e7715abc4c055b2,17,58),(0xd91ab4f5af79442ce,17,60),(0x5315fa4d4737acfce,18,58),(0xef2dbb51c8cd2318e,19,52),(0x1c003c4849c801efc,23,58),(0x4b52d319af0ae9bee,23,62),(0x6b05b7ec06a33cc83c,24,35),(0x2170baa5c680bd26c4,24,44),(0x1b090721945066360,24,48),(0x1a8423a0e2500028ba,24,53),(0x2d51547f6942cb54a,24,57),(0x1a072e659c2fccf364,24,58),(0x6c16597db2d5cddb6,24,62),(0x1cc25594dd62b490c,25,25),(0x3183b91fd889da3c8,25,34),(0xe92efcae94d1e9ab4,25,35),(0x1a4cce070ca4d6fc8,25,48),(0xe77d72f4b7d04d4cc,25,62),(0xc82c7b2178447410,26,36),(0x7149dba431a16275c,29,33),(0xaf8f4898d1ad4be7a,29,53),(0x35884fed29347657c,29,59),(0x22d0fd43a9f639d21a,30,62),(0x3882e75a7f9e664a2,33,46),(0x14475eaf91dd8f36c0,33,47),(0x4b7d258458d931304,33,53),(0x58e8185329719e95c,33,57),(0x553825fe303cd5d4,33,60),(0x5df62c28e5ca04cbe,34,54),(0xe49feb48abf397d0d0,35,36),(0x54c15b366afb47abea,35,56),(0x3620528cb3c2903c14,36,54),(0x33c9f4ba708a401b7a,36,62),(0x274209f67a0de50a,38,48),(0x4ff9d72b417e7052,39,48),(0x9c3ea91da5a17d74,40,48),(0x4310ed2d6854beca,40,56),(0x22b743fe20a9ab122,40,62),(0x19f033bcad4a63f39,41,48),(0x15a7aca70cb1ed1e2,44,56),(0x787f3791c9c00139a2,45,56),(0x1e324ccfd6436a26ac,46,57),(0x4b35d068a90bcc68de,46,58),(0x1541fa88a629c6fcce,47,57),(0x16438e1d80c6095f5,47,60),(0x2be013367fb94efe47,48,48),(0xbb08797c0057dc8f0,48,52),(0xc69e0b6a8cddb95a6,48,55),(0x151cb43b29276e168c,48,62),(0x8793265ec499680df,50,56),(0x8d173e254c89be540,52,60),(0x2b4e659dca3da7f06,54,54),(0xacad4c6799b0a72b7,54,58),(0xb1e8ea03103b2f453,54,60),(0x14e60d35414f0497f,55,55),(0x747f51d5b8fe73de3,55,56),(0x119ccd0609623033a,55,62),(0x1e6af72197184ffb3b,56,56),(0x41f708225950a563cb,56,58),(0x62e300e62ad6ac435,57,57),(0x2d1168c3dddf29198b,57,61),(0x20d9f012ec35478da2,60,60)]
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
theorem conclusion : AffineWireTree.Solves t10388 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10388

namespace W113Vega13.C00.N10391
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10391
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10391.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x23dc3322e0da28672219a,0x110021000011,[.raw 2 0x35fdff5 22 0x14002012a01290128012701261421141a461801af11]⟩,⟨2,0x1de01b3229ef9dacdf35a,0x110012000011,[.raw 2 0x35f7ff5 38 0x1400202933d01963703c23602ac357d34193301962c122707263c214619781802ac11089a1b]⟩,⟨2,0x117b4483f8497cac0bae8,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x2055d06dd4647a1e71488,0x120011000011,[.raw 2 0x37f5ff5 23 0x140020f3f053b0a360f350a22042008180414040f1913]⟩,⟨2,0x8bc21dc300f24da7a3f0,0x1121001000011,[.raw 2 0x177dff5 29 0x13f022d400f3d373a05391e360535053301280e20141d26180a0f5519]⟩,⟨2,0x45418007c3ae92c29414,0x110012001111,[.raw 2 0x35f7f55 25 0x53b053a143805360f2e0221021a02180211020e1e15013402]⟩,⟨2,0x132333539d1a14abd2e9e,0x21001010011,[.raw 2 0x3f7ddf5 25 0x135021940053f0a3c0f3b0a3614230a220c180410040f1915]⟩,⟨2,0x1012082a58240bf651fb2,0x1012010000111,[.raw 2 0x1df7fd5 8 0x139020137020b04]⟩,⟨2,0x3937ebed6b000bb4cde6,0x120110101100,[.raw 2 0x37d775f 21 0x14400a3b053614220220061802100f0f0135020c04]⟩,⟨2,0x71f012227220d249ac6c,0x1120110101100,[.raw 2 0x17d775f 25 0x1940053f0a3c0f3b0a3614230a220c180410040f1915013502]⟩,⟨2,0x3eb4a288d190aabdee46,0x1001010211001,[.raw 2 0x1f77d7d 12 0x12d02013a01340133040b08]⟩,⟨2,0x269eb96e2ac634210296,0x1001102111100,[.raw 2 0x1f5f55f 38 0x2933d01963703c23602ac357d34193301962c122707263c214619781802ac11089a1b014002]⟩,⟨2,0x3ae5bac728fa5fc3c958,0x2110111100,[.raw 2 0x3fd755f 15 0x53805300220021d06180a0b013f02]⟩,⟨2,0x31ffd2cf906efe91d6f0,0x112111100,[.raw 2 0x3fd755f 31 0x64401e3d143a23371436053028240a210c20021f0a192e1814115a1b013f02]⟩,⟨2,0x192f9757a82d01ac3222,0x1001012110010,[.raw 2 0x1f775f7 14 0x13e013a0134060140013b013606]⟩,⟨2,0x3f2dca07ce0e4f51050e,0x110102001101,[.raw 2 0x35dff5d 14 0x140013b013606013e013a013406]⟩,⟨2,0xc9d92d5c5e458e7e4ae8,0x20010101110,[.raw 2 0x3ff7757 25 0x13a020f400a3f053b0a3605350534021d0618020f0a0b0a15]⟩,⟨2,0x4bcf154e41c23305fef8,0x1001101210001,[.raw 2 0x1f5ddfd 31 0x540053d1e3632340a3305310f300128061d04190612060e4b19013a020b04]⟩,⟨2,0x1f30192df74f38ed7bd0,0x10020101110,[.raw 2 0x3dff757 23 0x13a021440053f053e053b0a360534021d08180a0b0a13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10391.length) := [(0x5314f052f8b81b47b298,1,42),(0x7ae5187bc9522addf150,13,29),(0xb3d02308632658a8cd2a,13,44),(0x5b2e6eb9720278565dee,13,48),(0x14ec6633fb4864f465da0,13,51),(0x22b464ac1a66db07cdaaa,13,53),(0x16807666ac0b6af2f8dc6,14,51),(0xdcd8d8a719cbe250ae62,14,60),(0xfef3d4cd05f331528d74,15,44),(0xdc38c24f36ca5df60cd6,15,51),(0xfbb666a1f022d8248730,15,54),(0x498cd827ec4f53d2f7c0,16,51),(0x70e3714d5b2770ab27ae,16,60),(0xc9b9352b4d09ce213504,17,19),(0x78d78c48330d273c14c0,17,29),(0xa8e5dc8fc0473dd737a8,17,32),(0x86fca52b45a33d3e27d72,17,63),(0x257dcbefccd54157cf6c,18,18),(0x7c59bd9d2b1cb1bf6ce,18,54),(0x24e1bafd8ca16013598,20,24),(0x11ee83cfd2878cc97e610,22,26),(0x8097027b2f5f01b48884,22,64),(0x1a6b3c1e8cdeaf63ecec4,23,34),(0x160dab2b7bd45252b8936,23,53),(0x1e6cc23dfea3b24c217e4,24,24),(0x1767d072112270492502c,24,44),(0x2f5bbd5f3777de1ad0de6,24,49),(0x276915bb9b785e1bd811e,24,51),(0x804ed314c3cb2689ed64,25,29),(0x2dba6653216421a5f0030,25,49),(0xc3debc8c6bc7bdf008d4,25,53),(0x15eac7f796c4ead3eef14,26,53),(0x3a5e110a65d7b31917134,26,54),(0x46206b2e17738b448f368,26,58),(0x1165307db1fce7639867a,27,51),(0x2cf4d57ceb78a968bd9cc,27,53),(0x3e43fa697c01e39543bc,27,57),(0x110897f59dc1029f190b4,29,29),(0x114350bf6f76a42c621e8,29,33),(0x1e58bbfb7565a233a93e,29,38),(0xd8d5a7f47d5ef644d4e6,29,62),(0x1ac7f3104562a84be08e,30,54),(0x1acbbff400b9e718e8838,31,44),(0x4946c4ee4283472fa436,31,57),(0x47361d395f1df0835f9aa,31,58),(0x6faa20418028243e0910,33,33),(0x5a56d896dedb209c44d3a,33,54),(0x1e71531777a0d61e621ae,33,63),(0x306dd7afdc2cbda4fddc,34,38),(0x571499c241584ce887da,34,39),(0x66e7d13a739a83218ed8,36,42),(0x38d8c4d097d12cf1c9a3,38,53),(0x755a8b3762bedce5bdd9,38,54),(0xcbd7d91cd57056319114,38,58),(0x396eb95b6b6311cc6688,38,63),(0x4d14c2094fce74b95bb7,39,54),(0x1732a95d30ff69be09f2,39,58),(0x1be05eb44f1d6f78a751,39,60),(0x2ae92fa2cbecbb8d8b3f,39,64),(0x32bbcbaba30e2d410436,40,44),(0x73ab23edf3ee72d8ebe9,40,54),(0x9c822fe3dc67379fb2f2,40,64),(0x5128d8b805fb2fe2ed75,41,44),(0x592e27d4db56408b7667,41,48),(0x456cb64e6adbb2ca9ecc,41,54),(0x5948c2097e380faa6c2d,41,58),(0x8f208ab1bd3b16b0571,42,58),(0x2330259c4ad27c2e5d39f,47,51),(0x14f922775f189b3b27ee3,47,57),(0x3469ba8b4a881364b13ef,55,55),(0x6b6fe9a2b7a7737bbb075,57,57),(0x8e70157fb2ed66baea790,62,63)]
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
theorem conclusion : AffineWireTree.Solves t10391 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10391

namespace W113Vega13.C00.N10392
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10392
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10392.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x3c133a4ef3d7358e0,0x12011000011,[.raw 2 0x3df5ff5 8 0x132020140020b04]⟩,⟨2,0x5e36b9fbcfed2f8fa,0x112011000011,[.raw 2 0x35f5ff5 8 0x132020b04014002]⟩,⟨2,0x3ac6cf68db4216f3e,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x14ef600639f9a2d20,0x2110111100,[.raw 2 0x3fd755f 15 0x53805300220021d06180a0b013f02]⟩,⟨2,0x1651e7baeac62179e,0x110012001111,[.raw 2 0x35f7f55 25 0x53b053a143805360f2e0221021a02180211020e1e15013402]⟩,⟨2,0xed096ae6034d83aa,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020b04012d02]⟩,⟨2,0xbf7cb36932fd6536,0x10010201110,[.raw 2 0x3df7f57 35 0x13a02323f323e01fa3602f7347d307d2e022a0828321d0a1332120a0e05ee0b04bf1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10392.length) := [(0x17362d6a4b3d4e47c,1,26),(0x930fb772898e76810,1,64),(0xc0c2ad279a27faf22,11,48),(0x1778cded89dcc4b95c,13,34),(0x4c404e242f093d16c,13,56),(0x67feb44e5c0c9000c,13,63),(0xbfcb329eb56b89616,15,36),(0x667ca2de36ba2e522,15,44),(0x1bc75d15de85a2102,15,48),(0x11734b199db6706ce,15,51),(0xc2498d1951b6a81b4,15,56),(0x979073f643c7cba50,15,61),(0x66fd9cb13c4282f92,17,54),(0xf581487f3ddc444e,20,36),(0x9c30916facaa8251c,22,36),(0x2a6d13ab116e870a2,23,58),(0x17badb1cf38eadd5c,24,24),(0x6e5b6919c4d39f94,24,36),(0xe4d4b2eba4d25d0,24,44),(0x45b3e2b290319ba1e,24,48),(0x332c38e779eabbfec,24,54),(0x1c56c31c29c3c7198,24,58),(0x47cbd919b2b773530,25,34),(0x29bd28d9dec5719c,25,44),(0x28a2c815c60119e54,25,54),(0x326a3ece8bb450afc,25,58),(0xa0eba4faad412d9ae,25,63),(0x11daa13a9d9901c94,25,64),(0x1612ea230ef1c36e6,26,54),(0xd57f9ed5a83e37518,26,58),(0x6de159c1c8a57a174,27,34),(0x4319814ffd23ee14,29,29),(0x3b1896d35cf3095ca,29,36),(0x654382a31fa6a3cca,29,46),(0x2ca92be6e342646f0,29,47),(0xa6e308336089f7aa8,29,61),(0x509b919b4363c4f76,29,62),(0x7960e43847cac0b8,32,35),(0x4f72b523e48db0fba,32,53),(0x682f35fb0f312cc14,32,58),(0x2b21188f060862e60,32,60),(0x4341382a714f7f088,32,63),(0x13eaaae19bdb4418,33,33),(0x673833bb4b35b2728,33,36),(0x49f497a9c19796e,33,58),(0x3590ba5c0aae82100,33,62),(0x6715a2a30e5e68be,34,38),(0xeb94aeb9ffcdf63a,34,40),(0xf72ed5886b9884b4,34,41),(0x1cefe369527479c74e,35,56),(0x7cebe6bb8baaed85,36,40),(0x57a3e65be5c07f2a4,36,44),(0xc73b9e6ca26db22f,36,51),(0x22bf94aa19d712c17e,36,57),(0x1b6f45b24d46f1a,38,53),(0x68346bea5073535d,38,58),(0x902806b790724f69,38,63),(0x2698446d1c70f8f2,39,58),(0x2d23fd29dce44c58,40,53),(0x14c88741438e28b,40,61),(0x40d87a4ae95a5020,41,53),(0x1cae1e65e813c4aeb5,44,50),(0x2b529ea08035e7979,44,61),(0x9fc764e65cabebf54,45,45),(0x6d05314cd0f2782c2,45,56),(0x142c2a2ea62c60381,46,46),(0x16209d9f161f44ae14,46,63),(0x334d31e1b90a62302,47,48),(0x286eaff1ce41734ea,48,48),(0x769525baa732ad0ff,48,57),(0x7653116644196a425,52,52),(0xa4e47ca1738b01620,52,53),(0x676d6f8a95f65e3b6,52,55),(0x2b5963b28f35cac60,53,55),(0x8a02832f822673063,53,56),(0x2394cd85024dd7bc2,54,54),(0xf1ffb1b420efa9ae3,54,55),(0xa00b67a140e70c977,54,62),(0x439fa8022e6e4e6f9,56,56),(0x2829bbdbd6a371edb,56,63),(0x13c0b74432015904f9,57,61),(0x3f8d08aa60e60d5a9,59,61),(0x5249cbc2f65051aec,61,61),(0x1259dfa9b56d61e1d6,62,63),(0x29becd9fc90538fe95,62,64)]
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
theorem conclusion : AffineWireTree.Solves t10392 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10392

namespace W113Vega13.C00.N10393
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10393
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10393.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x5433b30aef4cf3b6,0x10012000111,[.raw 2 0x3df7fd5 10 0x13d020137020c020b06]⟩,⟨2,0x781f80e44411f68c,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020137020c04]⟩,⟨2,0x5a24b74f3dcc2d56,0x1000110121100,[.raw 2 0x1fd775f 10 0x13f020c040135020b04]⟩,⟨2,0x165ba84aa334c2726,0x11021000011,[.raw 2 0x3d7dff5 10 0x13202013f020c020b06]⟩,⟨2,0x12a31d259a3d87fa8,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13f020c040132020b04]⟩,⟨2,0xcca09aec3e87d5dc,0x111021000011,[.raw 2 0x357dff5 10 0x132020b04013f020c04]⟩,⟨2,0xc1b1713b7b00fa8c,0x110012001111,[.raw 2 0x35f7f55 25 0x53b053a143805360f2e0221021a02180211020e1e15013402]⟩,⟨2,0x481f29fd8c88fe8a,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020b04012d02]⟩,⟨2,0x14d2306ff3ee78b18,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x5083b6ea72d3e2,0x10010201111,[.raw 2 0x3df7f55 27 0xa3d143a0f380f360a300a22021d021c0416020f28150134020b04]⟩,⟨2,0x4cd2831ae88e0db6,0x110210001111,[.raw 2 0x35f7f55 12 0x13f0133012c040b08013402]⟩,⟨2,0x15e6c2f488db0966,0x111001020011,[.raw 2 0x357dff5 10 0x135020b04013f020c04]⟩,⟨2,0x759e80dd3b759b76,0x11001020011,[.raw 2 0x3d7dff5 10 0x13502013f020c020b06]⟩,⟨2,0x6d66fe98c5e96e3c,0x110012001011,[.raw 2 0x35f7f75 8 0x138020134020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10393.length) := [(0x24ea2852c218d3a36,1,53),(0x58ff81ca75e612f9c,11,13),(0x690b9d7bb333df4c,11,17),(0x4f5a20e79c743e234,11,26),(0x49d0d51c61d57efe8,11,33),(0xbf11cf26c3ac55686,12,44),(0x3b108b9bbf02ed114,13,54),(0x38c21fff5140b4086,13,58),(0x22f6d0137017d5cbc,13,60),(0x3e33648705e17a38,14,14),(0x66b93b8e899a0498,14,48),(0x153f74f3b7708b18e,14,58),(0xa0d35f80cad652a8,14,60),(0x250e02ae229a2a670,15,54),(0x291824f68d1e07e6a,15,58),(0x1d0cd743eb40e6c24,15,60),(0x127b95cee732e7d5e,16,54),(0x4d375d2b13f65926,17,44),(0x69552f0011559926,17,53),(0x13a32225093121998,17,60),(0x1371a85a46e38b39c,17,62),(0x3e28dfb794742a0d8,18,35),(0x2a70beccf897d5c08,19,35),(0xaf3b51856f5fc81a,19,53),(0x34428323d26fae7e,19,60),(0x24404d0b7b6eb9ffe,21,60),(0x14cda393af2dfe3ee,24,44),(0x1bb3127fafa3fc8ec,24,48),(0x21e121fb232485608,24,54),(0x6e0c157ffe21e4fb4,25,34),(0x2c6b428134040bc3c,25,35),(0x253b3044a0b837090,25,44),(0xcb36764d03c4151c,25,53),(0x61de344ec88c1ff0,26,58),(0x8e5ceac697c515be,26,60),(0x5b6a91bd56ff4568,29,33),(0x2b86c2108511bbea2,29,54),(0x45c8bf86bdb83058c,29,60),(0x18ca0bad87fe308c8,29,63),(0x36b34a795d690ff4,32,60),(0x9c41163877ddae84,33,53),(0x52d69aae7b2992ede,33,58),(0xf45cc424f1db3b1c,33,60),(0x7ef83823a07e0004a,34,54),(0x7ab59b191e2821f5e,34,63),(0xb350df341703d8464,35,35),(0xcbd43deefe62fd970,35,44),(0x31db6de909da657a0,35,55),(0x704c3a3332a61826,36,54),(0x8721736a911e7b85,38,58),(0x206baca6fbf1cbbc,38,60),(0x1d29dab392b571da,39,48),(0x2ddc240777db07a2,40,56),(0x2edb4adbee818077d,44,48),(0x32757fedbefb85eec,44,54),(0x6a581d72c3807985b,44,56),(0x1f7a5366b0647663e,44,58),(0x33ee89fdbc8edcd85,44,61),(0xb17595c8285622c78,44,63),(0x4ddaac1818b494e3f,45,56),(0xa0617c26a877e3dcc,47,48),(0x3b2f2cfed97b6d66a,48,48),(0x6102cf038a67ebaf,48,50),(0x5b5aaa66a0230bd7b,50,56),(0x2ea5768627e2eedd8,51,61),(0x2a49aed60b872644,52,52),(0xac8f3e1077564931f,52,53),(0x1a28fc5e928d22377,52,54),(0x51cf3358c047cff1c,52,55),(0x30cf0d7169ec346a,53,55),(0x5d144541ffdc2e12e,53,62),(0x80ce305f4e44fabe7,54,63),(0x1382402f195423349,56,56),(0x4688f87af3a8d0da7,57,62),(0x2e34f68541ff4396b,58,58),(0x3b2f2cfed97b6d66a,59,62),(0x4e92dc55164efbd75,61,61),(0x25e95a11174c23fcc,63,63)]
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
theorem conclusion : AffineWireTree.Solves t10393 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10393

namespace W113Vega13.C00.N10394
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10394
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10394.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x9741f,0x12011000011,[.raw 2 0x3df5ff5 8 0x13202013d020204]⟩,⟨2,0x2f61c,0x110101000112,[.raw 2 0x35ddfd7 10 0x13d0133012e06012d02]⟩,⟨2,0x1e484,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d02013d0133012e06]⟩,⟨2,45944,0x1001210111000,[.raw 2 0x1f7757f 27 0xf3d053a053805340a32052d14240818020d1913013d0133012e06]⟩,⟨2,16394,0x110101211000,[.raw 2 0x35ddd7f 25 0xa3d0f3805350a3405320a240a220820020f19130130020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10394.length) := [(37307,0,0),(74629,0,1),(73733,0,2),(72515,0,3),(73822,0,4),(72602,0,5),(74456,0,6),(73199,0,7),(72674,0,8),(73692,0,9),(74364,0,10),(73246,0,11),(72855,0,12),(36731,1,1),(73126,1,2),(72276,1,3),(73665,1,4),(72888,1,5),(73889,1,6),(73834,1,7),(73024,1,8),(73613,1,9),(74945,1,10),(73151,1,11),(72702,1,12),(0x4aa52,1,32),(0x8a3cd,1,35),(0x1e8439,1,46),(0x2512b9,1,54),(38263,1,61),(36638,2,2),(73226,2,3),(73524,2,4),(73530,2,5),(73347,2,6),(73842,2,7),(73679,2,8),(73542,2,9),(73981,2,10),(73499,2,11),(73344,2,12),(0x29c610,2,46),(37470,3,3),(73052,3,4),(74738,3,5),(72921,3,6),(73848,3,7),(74161,3,8),(73220,3,9),(72909,3,10),(73607,3,11),(74492,3,12),(36869,4,4),(73276,4,5),(73470,4,6),(73695,4,7),(73600,4,8),(73703,4,9),(73773,4,10),(73643,4,11),(73227,4,12),(37223,5,5),(73049,5,6),(73643,5,7),(74107,5,8),(73369,5,9),(72682,5,10),(73738,5,11),(74345,5,12),(37231,6,6),(73315,6,7),(72682,6,8),(73399,6,9),(74596,6,10),(73018,6,11),(73165,6,12),(36723,7,7),(73857,7,8),(73673,7,9),(72951,7,10),(73857,7,11),(73738,7,12),(37242,8,8),(73679,8,9),(72715,8,10),(74095,8,11),(73939,8,12),(36835,9,9),(73663,9,10),(73667,9,11),(73317,9,12),(36966,10,10),(73362,10,11),(73133,10,12),(36924,11,11),(73573,11,12),(0x16f013,11,46),(0x33038,11,47),(0x192b53,11,51),(37091,12,12),(90633,12,46),(0x18ab76,12,53),(0x3c606,12,60),(0xab655,13,44),(0x1f91b,13,48),(35198,13,50),(51885,13,57),(74875,13,58),(0x18d04,13,60),(0x37218,14,48),(0x2aae1,15,48),(0x7d019,15,56),(0x38624,15,58),(0xf3ac1,17,61),(89854,24,34),(0x1ca0c,24,48),(0xb3d21,24,60),(68033,25,32),(0x1294ff,25,34),(0x8da4d,25,35),(0x30b2e,25,54),(0x4e312,25,57),(82773,25,59),(0x14e6e1,25,61),(0x28fd1,26,35),(0x107aff,32,36),(0x283fe8,34,36),(0x1d55a0,34,44),(0xbdb46,34,47),(0x18989b,34,56),(0x271b2a,35,36),(0xfdc90,35,46),(0x1e6efe,35,53),(0x12d285,35,56),(0x10b0aa,36,44),(0x194bb9,36,53),(0x2ffb4b,36,57),(0xe4e71,36,59),(0x2eac00,36,60),(22711,38,53),(20867,38,58),(18660,38,60),(0x790bb,43,53),(0x8a1db,44,56),(0x85cd5,45,56),(0x2a74e,46,47),(0xcb5cf,46,52),(0xfbaeb,46,53),(0x4db3f,46,57),(0x260229,46,60),(0x1a67b0,46,61),(0x1db88,48,57),(0xa0d26,48,59),(99940,48,61),(0x42c8e,50,57),(0x1c4e63,50,58),(0x3ee35,50,60),(0xbf841,51,53),(0x25b6d3,52,53),(0x5cad9,52,57),(0x33cf4,52,58),(0x1cc8d9,52,60),(0x267b07,53,56),(66132,53,58),(0x7e3dd,53,59),(93934,53,60),(0x269d4,56,56),(0x18bb5c,56,60),(0x6e46f,56,61),(0x4c00c,57,58),(69402,58,58),(0xf301e,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1755,![9,-40,-25,-14,-7,6,-12,21,4,-5,31,-9,-9]),(4543,![0,1,1,-4,3,-2,-4,2,4,2,-1,3,-2]),(861,![4,-8,-10,35,-26,18,40,-18,-37,-24,13,-31,25]),(3547,![3,-3,-1,2,4,-1,2,-3,2,-3,-1,4,-1]),(2291,![38,31,2,-40,8,-33,28,-9,-28,4,32,-11,-26])]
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
theorem conclusion : AffineWireTree.Solves t10394 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10394

namespace W113Vega13.C00.N10396
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10396
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10396.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x3f2076357cd2146a5e,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13a0224040132020b04]⟩,⟨2,0x426eca2a3791c81b64,0x11021000011,[.raw 2 0x3d7dff5 10 0x13202013a0224020b06]⟩,⟨2,0x793cffc89faeaa9ba,0x1000110121100,[.raw 2 0x1fd775f 10 0x13a0224040135020b04]⟩,⟨2,0x364f2df4587ca75c44,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020139020204]⟩,⟨2,0x23a89b5098999eb38,0x110012000111,[.raw 2 0x35f7fd5 28 0x12e021e3a23391938193719366e3405333c2c01270a210c11018c17]⟩,⟨2,0xd7fb99ad7c1707f6c,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013702]⟩,⟨2,0x3ecfc2fbf24fb570c,0x111001020011,[.raw 2 0x357dff5 10 0x135020b04013a022404]⟩,⟨2,0x2741d9ddd3be31a6a,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x15cc5d6b652b51a9e0,0x1001010121100,[.raw 2 0x1f7775f 10 0x13a0201350224020b06]⟩,⟨2,0xec7e49bde1057a432,0x1001010111200,[.raw 2 0x1f7757f 8 0x13a020133020b04]⟩,⟨2,0x4a8f7acac9820f89e,0x10012001111,[.raw 2 0x3df7f55 12 0x13a01380133060134020b04]⟩,⟨2,0x209647b4e6f46ff1ec,0x110101020011,[.raw 2 0x35ddff5 10 0x1350224020b06013a02]⟩,⟨2,0x12d217daf2f1a90be8,0x1102111000,[.raw 2 0x3f5f57f 8 0x13702012e020c04]⟩,⟨2,0x206dbfcc881a91e29c,0x110101211000,[.raw 2 0x35ddd7f 23 0x5390a380a34052c0a220620021d020f14110130020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10396.length) := [(0xa655fc44c5289d1978,1,19),(0x79f821752f7f1b82c8,1,53),(0x715e1eaae17e2d0750,11,26),(0x13da37543c3e6da88c,12,19),(0x3562cc0b557d54ea38,12,26),(0x9205a4101ef2301364,12,29),(0x18850da8217895bcc0,12,33),(0x45c8a26782d1d8c9f0,13,35),(0x27b059a53a1c8bd7ce,13,44),(0xb6b0041c2cde204f8,13,51),(0x2e9ffbcf1c5c5fd600,14,14),(0x1b5af604979ffc24be,14,56),(0x62f2686ae7f583e00,15,16),(0xe4f083e6a4d1f9115c,15,34),(0xf08a297fd53137da7c,15,36),(0x72af16bcb45063e756,15,44),(0xdd278d2d9e5897c6e,15,54),(0xaa13225efc6ce4c4,16,16),(0x4cd0b92714d2a4f20,16,32),(0x2c48d10f76f908dd20,16,33),(0x1139f8081050cd0f22,16,44),(0x2caa062ceb49595a4,16,51),(0x1a92fd5ed77103bea,16,54),(0xe478a24d302945924,17,48),(0x39b20cefb20cd9656,17,54),(0x460b666b09b3da5e5a,17,57),(0x26b1942e65ca3bca2a,18,48),(0x2095670a317a37b60,19,26),(0x3729af1e732c98ca74,19,53),(0x1fd463f22d58cfac22,21,51),(0xb72de14bc5027a673a,22,57),(0x15c4dda924d5713878,24,24),(0x41f823b5d047a23b6a,24,48),(0x3835201552e694ac56,24,54),(0x2613904cdb617abfcc,25,34),(0xb3e7bf87cfe1508a54,25,44),(0x3093a1b04021139d0a,25,52),(0x5873d92ef8385ae88,25,53),(0x12a8b17bedfade20f8,26,34),(0x8e6df285078d8e5892,26,54),(0x39b8e66e4e02c02b2c,26,57),(0x2326716ab2217f3778,28,57),(0x58aca9c23b19105bd8,29,54),(0x180375d07a5586fa386,29,57),(0x2fc5b919ba62a2aaa0,30,34),(0x5ff09f3f44f12af534,31,34),(0xaba13459d645678012,31,44),(0x899ee5d2bfcba8248,32,35),(0xbe8af0d7c598d125a2,32,51),(0x70e095cbe07f249358,32,56),(0xae9051329ccd958256,32,57),(0x63e1f45e847cbfa628,33,34),(0x21a7e4a2c096fdbdb0,33,35),(0x4653807aff9b22a6c,33,54),(0xb48682af683c8b426,35,40),(0xaf877e7473556585a,35,41),(0x5621c5d989eb5fa46,35,53),(0xe560e8b50f93e86458,35,56),(0xa981ac59aeb2329b6,36,38),(0x3318382d8a5102bd2,36,40),(0x89db7f51b99033a80,38,57),(0x2b8c6d312f8a90a97,39,46),(0xb28dae619a2ec0c3d,39,48),(0x1e3c4ca00564d63fb,40,46),(0x3d1705be729b8e88e,41,44),(0x634c4c3bb11bcb080,41,51),(0x210aa470616c0dbe3,42,46),(0x28df7fdc882d1821,42,57),(0x2374d8a8e40303362,43,51),(0x50b4663aace10859ec,44,46),(0x550c8e3bc4a9a8de48,44,56),(0xb8b605e6b3859d6db0,48,48),(0x3a3744967f51fb45c4,50,51),(0xb788080d2cd4710e48,51,51),(0x5b27173609c03ac8e0,51,53),(0xcc3087987aa7c4a3fd,51,56),(0x60dbdbc3eaf2f91af,53,53),(0x89e0469f1309afd3e7,53,56)]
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
theorem conclusion : AffineWireTree.Solves t10396 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10396

namespace W113Vega13.C00.N10397
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10397
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10397.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x5225cdf7ce0,0x110021000111,[.raw 2 0x35fdfd5 27 0x12e02193a283905340532232c05251e2204192418020f080d4b17]⟩,⟨2,0x38c03062360,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013702]⟩,⟨2,0x32b2b8948620,0x11012000011,[.raw 2 0x3d77ff5 10 0x132020139020c020206]⟩,⟨2,0x48a1b2508f60,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020139020204]⟩,⟨2,0xec19c74b4d6,0x110101000012,[.raw 2 0x35ddff7 8 0x13a02012d020204]⟩,⟨2,0x37f7728a41ca,0x110201000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,0x23ccb6b86700,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013a02]⟩,⟨2,0x268f40ab80c0,0x110101211000,[.raw 2 0x35ddd7f 35 0x4b3a03db3932351934193203902c0d2902263223322202ac201e0f06eb190130020c04]⟩,⟨2,0x4c0f7ea82a0,0x120101000011,[.raw 2 0x37ddff5 19 0x13a020535052c0a2302200418020f020e0a0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10397.length) := [(0x1c74036a5d40,1,12),(0x1c74036a5d40,1,17),(0x18a63e562a0,1,53),(0x13acca63ba480,11,14),(0x385bc246ab80,11,17),(0x5b9f5b4e9700,11,24),(0x1bffcbd5c0b40,11,26),(0x2fd9269f400,11,39),(0x1d0d3d8c4d780,11,57),(0x6120c496cf80,12,17),(0x9326c0827100,12,26),(0x6d061130c80,12,29),(0x1e0fd4104c380,12,53),(0x12e4f5295dc0,13,13),(0x1eb82ae5bd80,13,14),(0xb5456b0e22a0,13,44),(0x8557226cc6a0,13,48),(0x7b3196a18360,13,52),(0x1dc62939d3e0,13,58),(0x1e6b4e810b00,14,24),(0xa47915be2700,14,36),(0x1f4485cb1540,14,44),(0x555767a76160,14,57),(0x38badfb1c680,15,15),(0x5a0d97b86d80,15,44),(0x7039bd828e0,15,46),(0xc337d76bb980,15,50),(0x569ae96b6cc0,15,58),(0x6ef2ea4ddb80,16,35),(0x1a5577091c80,16,51),(0xeb123853d00,16,53),(0x251b4a1146d2,16,58),(0x2950b9a95be0,17,57),(0x42203adb1f80,24,24),(0x532e3d3857c0,24,34),(0xdcfdfa649620,24,44),(0x47d9aee5a180,24,52),(0x65ac3806c620,25,44),(0x4809ef56f40,25,52),(0x328c18ca7a52,25,58),(0x7f45521bf500,26,35),(0x1feece13e0c0,26,53),(0xde34f01a1360,29,57),(0x851c9e2f040,31,44),(0x768e8a2fce72,31,58),(0x23931e5be9e0,32,46),(0x79b1fe9d61e0,32,57),(0x251f9265e900,33,33),(0xc4eb2c705d00,33,35),(0x8962a7cd5512,33,58),(0x669c60cade20,34,46),(0x2aae051f8be0,34,47),(0x20df23bba0d00,34,56),(0x2128e572bf260,34,57),(0x23ff14186a280,35,36),(0xea6599a926a0,35,51),(0x131d34d2d0200,35,54),(0x10eab1ca58ee0,35,57),(0x503c60c8220,36,38),(0x129d89d328b60,36,44),(0x3aae7c7b9c8c,36,58),(0x1200d60fc420,38,46),(0x1456fb9034c0,38,57),(0x5603a82e7f5,41,58),(0x11fe14bfb1d80,44,46),(0x71d00da9750,44,54),(0x11df5f58e1d40,44,56),(0xaec7974a3db0,44,57),(0xe3a01b52ea0,45,52),(0x1c74036a5d40,46,47),(0x4bbfe3d3fb50,46,50),(0x13f7c00840960,46,53),(0x7f6eb248b0c0,48,48),(0xa13637fe7630,48,50),(0x55d5a089bd10,48,52),(0x71d00da9750,49,57),(0xcd4ddc8846c0,50,50),(0x137cbcec3a00,51,53),(0x1e6309e53280,53,54),(0x1c829718c6ae0,53,57),(0xa5b6e39c8f9d,54,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 71
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t10397 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10397

namespace W113Vega13.C00.N10400
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10400
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10400.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2e422,0x12011000011,[.raw 2 0x3df5ff5 10 0x132020138020b020306]⟩,⟨2,0x39a3e,0x112011000011,[.raw 2 0x35f5ff5 10 0x132020b040138020304]⟩,⟨2,37344,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1380203040132020b04]⟩,⟨2,47727,0x1102100111100,[.raw 2 0x17df55f 10 0x138020b020306013202]⟩,⟨2,0x1e2af,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,37540,0x1012010000111,[.raw 2 0x1df7fd5 12 0x138012e012c060137020b04]⟩,⟨2,0x1b14d,0x1001010100120,[.raw 2 0x1f777df 12 0x13a0201350224020b020308]⟩,⟨2,66133,0x1001010200110,[.raw 2 0x1f77fd7 23 0x13a02052e052d052c14240a230420021d021c02120f13]⟩,⟨2,18968,0x10012001111,[.raw 2 0x3df7f55 10 0x1390203040134020b04]⟩,⟨2,30812,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013402]⟩,⟨2,29758,0x10101000112,[.raw 2 0x3dddfd7 8 0x13302012d020b04]⟩,⟨2,48220,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020b04012d02]⟩,⟨2,15240,0x1100110101120,[.raw 2 0x17d775f 12 0x13a0224020b020308013502]⟩,⟨2,8199,0x110010201111,[.raw 2 0x35f7f55 10 0x12e0222020306013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10400.length) := [(3381,0,0),(7004,0,1),(7149,0,2),(7515,0,3),(7105,0,4),(7197,0,5),(6793,0,6),(6969,0,7),(7285,0,8),(7341,0,9),(6680,0,10),(7036,0,11),(7175,0,12),(3311,1,1),(7305,1,2),(7035,1,3),(6807,1,4),(7153,1,5),(6427,1,6),(7429,1,7),(7303,1,8),(7399,1,9),(6872,1,10),(7016,1,11),(6805,1,12),(3249,2,2),(6782,2,3),(7160,2,4),(7046,2,5),(7706,2,6),(6824,2,7),(6964,2,8),(6912,2,9),(7413,2,10),(7045,2,11),(7072,2,12),(2803,3,3),(6980,3,4),(6643,3,5),(7732,3,6),(6988,3,7),(7143,3,8),(7036,3,9),(7553,3,10),(7101,3,11),(0x1b932c,3,12),(0x29c9ad,3,35),(0x570dd,3,45),(0x1dd67b,3,54),(0x199b75,3,56),(3413,4,4),(7110,4,5),(6784,4,6),(7308,4,7),(7180,4,8),(7148,4,9),(7049,4,10),(7085,4,11),(6944,4,12),(0xb437f,4,44),(3430,5,5),(7354,5,6),(6930,5,7),(7138,5,8),(7074,5,9),(7145,5,10),(7057,5,11),(6951,5,12),(2860,6,6),(7764,6,7),(7389,6,8),(7397,6,9),(6565,6,10),(7067,6,11),(6934,6,12),(3227,7,7),(7095,7,8),(7093,7,9),(6969,7,10),(7055,7,11),(7339,7,12),(0x34cd0,7,34),(0xf8bac,7,35),(0x526e55,7,44),(3296,8,8),(6496,8,9),(7503,8,10),(7091,8,11),(7211,8,12),(3242,9,9),(7517,9,10),(7061,9,11),(7218,9,12),(3213,10,10),(7042,10,11),(7201,10,12),(3548,11,11),(7051,11,12),(0x1f4dda,11,13),(0x55b4c,11,19),(0x14abea,11,46),(80692,11,54),(0x8d570,11,56),(3315,12,12),(0x2c3bb,12,33),(0x1cac3f,12,48),(0xfa206,13,35),(0x8ed55,13,44),(0xb752f,13,51),(0x12d5f8,14,36),(0x12b90f,15,36),(0x23e1a,15,44),(9085,15,46),(29562,15,58),(21777,16,45),(0x27fd7,16,46),(0x34557,16,57),(20808,20,58),(0x5784c,22,36),(0x37ec7,22,58),(0x1130f4,24,36),(19544,24,58),(0xa8ccf,25,56),(0x1d7d6,26,58),(0x48906,27,36),(0x6300c,28,36),(79585,29,58),(0x1024b3,32,36),(0x35b01,32,45),(0x99ccb,32,46),(0x5c873,32,58),(48646,33,36),(0xc17e7,34,45),(0x3f094c,34,46),(0x11d1c6,34,50),(0x147759,34,55),(0xf96d2,34,58),(80654,35,38),(0x125c17,35,44),(0x243c5c,35,45),(48323,35,55),(0xcbc58,36,44),(0x173e87,36,48),(0xcac9a,36,54),(0x132745,36,56),(9238,38,53),(51665,40,53),(12216,44,44),(0x2adfa,44,45),(0xeb590,44,57),(0x1d29d,46,56),(0x968e3,47,53),(0x6f64f,48,58),(0x5306d,50,53),(0x5b44d,51,57),(0xb7231,53,57),(0x4cb91,54,55),(0x43642,55,56),(0x84ccd,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(91321,![0,3,2,2,4,-2,0,-1,0,0,-3,0,1]),(776,![1,6,4,-3,-22,3,40,-32,-6,-6,-1,0,35]),(1896,![21,5,27,-40,2,-23,5,2,-11,-11,11,0,-12]),(65,![15,7,1,26,-2,15,-8,23,-40,-40,28,0,14]),(499,![13,-26,-5,-40,-22,-1,-14,28,6,6,17,0,-29]),(8208,![4,-2,2,-3,-2,-2,1,-3,2,2,-3,0,4]),(1556,![12,19,-25,-27,8,-9,40,-15,-13,-13,21,0,-2]),(0x34313,![1,-1,-4,0,2,1,-1,0,1,1,-1,0,1])]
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
theorem conclusion : AffineWireTree.Solves t10400 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10400

namespace W113Vega13.C00.N10402
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10402
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10402.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x1a0d9d22,0x12011000011,[.raw 2 0x3df5ff5 10 0x132020138020b020306]⟩,⟨2,0x2bf8f8f,0x112011000011,[.raw 2 0x35f5ff5 10 0x132020b040138020304]⟩,⟨2,0x18870a3,0x110211000011,[.raw 2 0x35f5ff5 12 0x1320224020b060138020304]⟩,⟨2,0x5532613,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013702]⟩,⟨2,0x14b9e46,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x3ab3281,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020b04012d02]⟩,⟨2,0xfd4f2d0,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x3264302,0x1001010100112,[.raw 2 0x1f777d7 8 0x130020c04013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10402.length) := [(0x3f47d,0,0),(0x7eade,0,1),(0x7ece4,0,2),(0x7ea75,0,3),(0x7ea21,0,4),(0x7ec14,0,5),(0x7e97e,0,6),(0x7eb48,0,7),(0x7eac6,0,8),(0x7eace,0,9),(0x7e97c,0,10),(0x7ecc5,0,11),(0x7ebd2,0,12),(0x3f4c6,1,1),(0x7eb02,1,2),(0x7eaeb,1,3),(0x7ec3c,1,4),(0x7ed1c,1,5),(0x7eb34,1,6),(0x7ea2d,1,7),(0x7e95e,1,8),(0x7e9cb,1,9),(0x7e7f2,1,10),(0x1252184b3,1,11),(0xc55529b7,1,12),(0xb313d6b,1,13),(0x34ce392d,1,24),(0xb34908,1,38),(0x2a51447,1,52),(0x40a65a61,1,58),(0x3f3a5,2,2),(0x7ef6e,2,3),(0x7ed74,2,4),(0x7eba3,2,5),(0x7ecef,2,6),(0x7eae4,2,7),(0x7e714,2,8),(0x7e80a,2,9),(0x7eb20,2,10),(0x7eca9,2,11),(0x7eb94,2,12),(0x3f237,3,3),(0x7e8f9,3,4),(0x7e741,3,5),(0x7eb46,3,6),(0x7e947,3,7),(0x7eef1,3,8),(0x7ec3f,3,9),(0x7e7ae,3,10),(0x7e97b,3,11),(0x7ed8b,3,12),(0x5b8f0d9d,3,25),(0xc30c0823,3,35),(0x3f52e,4,4),(0x7e719,4,5),(0x7eca1,4,6),(0x7e9ff,4,7),(0x7ecbe,4,8),(0x7eb2d,4,9),(0x7e8da,4,10),(0x7eaf3,4,11),(0x7ecdd,4,12),(0x3f088,5,5),(0x7ed92,5,6),(0x7ea12,5,7),(0x7f076,5,8),(0x7eb58,5,9),(0x7ef70,5,10),(0x7dfc5,5,11),(0x7e65a,5,12),(0x3f563,6,6),(0x7e9f6,6,7),(0x7e808,6,8),(0x7ea99,6,9),(0x7e779,6,10),(0x7f106,6,11),(0x7ee12,6,12),(0x3f546,7,7),(0x7ebf7,7,8),(0x7eb25,7,9),(0x7eb8e,7,10),(0x7e82d,7,11),(0x7e9b8,7,12),(0x5bcccc6,7,59),(0x3f34c,8,8),(0x7ead5,8,9),(0x7eb10,8,10),(0x7edeb,8,11),(0x7e97f,8,12),(0x3f591,9,9),(0x7eb11,9,10),(0x7eaf4,9,11),(0x7ea31,9,12),(0x3f539,10,10),(0x7ebb9,10,11),(0x7ea5e,10,12),(0x3f2aa,11,11),(0x7eafb,11,12),(0xf220062,11,25),(0x3f8ee6e8,11,36),(0x14bbd102,11,52),(0x7770ccdf,11,53),(0x3f5ea,12,12),(0x2f7c8ffb,13,35),(0x25ddae9e,13,51),(0xec45c1b,13,59),(0x30d9cc32,14,36),(0x1546f631,15,44),(0xac97aeb,15,48),(0x61e97b3,15,59),(0x16289b6,16,48),(0x251bb4b5,16,57),(0x2e0c1c4,17,36),(0x18fbb970,23,59),(0x37071f9e,24,35),(0x57e79321,24,36),(0xa1d09cd,24,44),(0x1b22de13,24,59),(0x2e35d1f,25,32),(0x45c85596,25,34),(0x26a3af49,25,35),(0x1311fb2e,25,44),(0x2a1bc917,25,51),(0x3f0cff8,25,54),(0x207a84c0,25,56),(0x18e882d,27,59),(0x5b8f6d6,29,59),(0x3c014c6d,32,36),(0x6ee3438,32,48),(0x1ad40bec,32,57),(0x79a4e69,33,57),(0x728298e6,34,47),(0xc419fc1,34,57),(0x73d6eed2,35,44),(0x60882abc,35,45),(0x58ecfdb8,35,47),(0x7a74847,35,55),(0xcd2d96d6,36,44),(0x5c23fbe,36,45),(0x219d5bcd,36,53),(0x67ce792,36,56),(0xa60473f2,36,58),(0x29c8ad49,36,59),(0x64d818,40,59),(0x16d2dd1c,44,44),(0x1390f61e,44,45),(0x10462dbd,44,50),(0x5571d6e,44,53),(0x24975865,44,57),(0x67ba046,46,53),(0x50f9442b,46,56),(0x88eb9bf5,46,59),(0x54e95d26,47,51),(0x280908bb,47,59),(0x4daaad01,50,53),(0x70742df,50,56),(0x3a9431e2,50,59),(0x3c15be6,51,57),(0x1ae8528d,52,55),(0x1007af7c,53,58),(0x1e38dd36,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x124e1c,![4,9,39,-40,5,-22,5,-22,17,17,-29,0,25]),(0x5d0c452,![0,0,3,2,-1,-1,-4,2,1,1,-1,-1,-1]),(0xd38dc,![6,26,6,11,0,-40,17,-5,1,0,23,-33,-21]),(0x2842893,![1,2,3,0,3,-3,3,-2,-1,0,-3,3,4]),(0x2c696,![6,23,27,1,25,-28,28,-20,-6,2,-34,30,40]),(0x204569,![10,7,-20,3,10,-7,40,-19,-26,-13,31,3,-19]),(0x4f1e9,![4,1,1,-22,-16,-40,18,-3,35,0,5,-33,1]),(0x5783f,![0,15,40,-3,-16,-1,-3,11,-17,-29,12,-8,-3]),(0x6a656c,![1,-1,0,2,0,1,-4,2,0,-1,1,0,-3]),(0x169c91,![19,-11,13,-31,-21,-21,13,-2,-4,-14,27,-40,-28]),(0x3b603,![24,-7,-40,16,22,-2,19,-12,-13,-3,9,-4,-4])]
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
theorem conclusion : AffineWireTree.Solves t10402 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10402

namespace W113Vega13.C00.N10406
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10406
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10406.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x33e0eeafe8a541e37a4,0x12011000011,[.raw 2 0x3df5ff5 10 0x132020138020b020306]⟩,⟨2,0x40e657ecf6d1b0eed82,0x112011000011,[.raw 2 0x35f5ff5 10 0x132020b040138020304]⟩,⟨2,0x29979343ab9deb1a5fa,0x10011000211,[.raw 2 0x3df5ff5 10 0x139020138020b020306]⟩,⟨2,0xae6dec44ad81aaaf30,0x10012000111,[.raw 2 0x3df7fd5 10 0x139020137020c020b06]⟩,⟨2,0x53fbab5457b040eb350,0x111012000011,[.raw 2 0x3577ff5 10 0x132020b04013b020c04]⟩,⟨2,0xa098aa5d206e57726,0x1010012000111,[.raw 2 0x1df7fd5 10 0x139020c040137020b04]⟩,⟨2,0x4ef14642b61c915c7e,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13402012e020304]⟩,⟨2,0x1684fb683920e142e1a,0x1101102110000,[.raw 2 0x175f5ff 10 0x134020b040139020304]⟩,⟨2,0x22cfb86b4559cb1f9be,0x110101011002,[.raw 2 0x35ddd7f 8 0x13a020130020c04]⟩,⟨2,0xd512aec579cebdacec,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x4b3e2f52c1979495524,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x1d050a5e48e38b96da4,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0xf678c6963e7eedc356,0x10101000112,[.raw 2 0x3dddfd7 8 0x13302012d020b04]⟩,⟨2,0x1a4b92076f580af7dba,0x10010201111,[.raw 2 0x3df7f55 12 0x13902220203060134020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10406.length) := [(0x22fc40e22a357be58e28,11,19),(0x1e3195b544d326632d50,11,26),(0x6ddabd2538f97e5fdd0,11,33),(0x6adbc3d0d7370bd2e6,11,39),(0x271cb3b618751b28e06,11,41),(0xb75140826605590d60c,12,19),(0x22cb36cf0948967ee10,13,35),(0x10df0fdcae6ebb5f654,13,51),(0x71f94bb792a1cffd666,14,51),(0xc47510ed70d4e5d1db8,15,36),(0x172aaa6055c0bd820cf6,15,44),(0x16cda8549187c878b00,15,48),(0x2f845e798d9b25ac722,15,57),(0x3497240edeb015efb74,16,16),(0xde503c6648c987049a,16,48),(0xf4ebe32f407bde887b4,16,54),(0x332e892a0ddf872dd0,17,54),(0x21e363b8ffb959398e8,18,18),(0x2309ba577fabec1bb38,18,35),(0x7718b740829c7a77e9a,18,62),(0x46c19f31588e13930da,19,56),(0x429ed95396d09b25768,20,36),(0x11e2ac7c5c756c9e0df8,22,35),(0x7897ab02684e6cf79b4,22,36),(0x229fea32e507aa5585e,23,62),(0x131f3d4fbcd6a8f9b50,24,44),(0x1a0d5025b972041dfc64,24,48),(0x4fa33555611337fef14,25,34),(0x117c777e14b44f626254,25,35),(0x13687cebd2d45fd5f382,25,44),(0x218e9de1f7e6562f1b6,25,62),(0x8bcd1f21b9026f59294,26,54),(0x1639da377d26184973c6,26,62),(0x1305326e05382bb426cc,27,36),(0x2655c8c206e744024264,28,36),(0x44fc211180298cea5d4,29,36),(0x1922e0cef94d71c4329c,29,57),(0xff02932dc052b47b7c,30,35),(0xd36cb09bf2c4ab8422,30,44),(0x102c27cd6451955c1058,31,44),(0x359bec9cad87ce40bce,31,62),(0x127d6ad741b5d439e9bc,32,35),(0xab0cd28409d76857bb8,32,36),(0x2bd21d505975bcef80c,33,35),(0x49f237d8b5b7e0b9470,33,36),(0xa3d69e42a220db9200a,33,62),(0x2310e3b6df616ed486c,34,40),(0x32a87f4c6be7b5c2c6,34,41),(0x1faacbbd06d172ea630,34,50),(0x500ddfecf1d4d9bdfd9c,34,57),(0x3c72961232ffc871371e,34,61),(0x9218e7a27bbec3ab26,35,40),(0x1669bee676765f07a8a,36,38),(0x9b27fedab09d0fb8e,36,42),(0x1c4b2226b6dfbbcdcaa,39,62),(0x140ffd7990b2cb711f7,40,44),(0x26e6a7d0be499534e2,40,48),(0xcebdece5fb5b81fa5e,40,62),(0x6d0a3a3daf90715398,41,48),(0x428f4a136bcc1ccb96,41,62),(0x210c46ce8b0c632991,42,48),(0x1a336cd27ad16b8e631,42,57),(0x13c608dad45f9c1947,42,62),(0x13b10508d40c7d11ebcd,44,45),(0x15f54bb98a19fe92cad1,44,48),(0x1470c1513668daa21e74,44,57),(0x4005dc69247d45551cd,44,61),(0x1c0bafe17bb7d5a162cb,46,46),(0x2dfaa3b4a203b8bd18f,48,48),(0x6461997b45e0f27dd95,50,50),(0xe66a6d7915d3669722,51,56),(0x1fdf92fb56e026b27204,51,60),(0x11d02462cc29e7e51ce9,52,52),(0x174aeee944ae0b7f0f2,52,56),(0x1b0b71cf9747311743bf,54,59),(0x1a1f905488ac0809658b,54,60),(0x956ec56f0c10ec4f3c0,57,58),(0x47cfe754f322b593403,58,58)]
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
theorem conclusion : AffineWireTree.Solves t10406 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10406

namespace W113Vega13.C00.N10408
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10408
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10408.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,61143,0x11012000011,[.raw 2 0x3d77ff5 10 0x13202013b020c020b06]⟩,⟨2,0x5447d,0x12011000011,[.raw 2 0x3df5ff5 10 0x132020138020b020306]⟩,⟨2,35700,0x112011000011,[.raw 2 0x35f5ff5 10 0x13f0201040138020304]⟩,⟨2,0x4b061,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,43941,0x110101011002,[.raw 2 0x35ddd7f 8 0x13a020130020c04]⟩,⟨2,75295,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013402]⟩,⟨2,0x20153,0x1120110101100,[.raw 2 0x17d775f 17 0xa3f05360220021806100a0c0f0d013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10408.length) := [(11727,0,0),(23120,0,1),(22764,0,2),(23308,0,3),(23445,0,4),(23369,0,5),(23343,0,6),(23066,0,7),(23320,0,8),(23206,0,9),(23204,0,10),(23158,0,11),(23187,0,12),(11815,1,1),(23366,1,2),(23194,1,3),(23353,1,4),(22945,1,5),(23605,1,6),(23056,1,7),(22928,1,8),(23228,1,9),(23562,1,10),(23400,1,11),(0xfea93,1,12),(0x1ed90,1,16),(0x298ec,1,24),(0x4be88,1,56),(0x6beff,1,60),(0x161f00,1,63),(12574,2,2),(23338,2,3),(22503,2,4),(22878,2,5),(22455,2,6),(23978,2,7),(22996,2,8),(23187,2,9),(23330,2,10),(23830,2,11),(23129,2,12),(10804,3,3),(22729,3,4),(22516,3,5),(23541,3,6),(23258,3,7),(23241,3,8),(23928,3,9),(23706,3,10),(23204,3,11),(22825,3,12),(0x8e9f4,3,35),(0x8b798d,3,36),(11637,4,4),(23292,4,5),(23902,4,6),(22925,4,7),(23044,4,8),(22922,4,9),(23887,4,10),(22869,4,11),(22780,4,12),(11499,5,5),(23184,5,6),(23116,5,7),(23698,5,8),(24037,5,9),(22804,5,10),(23223,5,11),(23738,5,12),(11989,6,6),(22687,6,7),(23006,6,8),(23270,6,9),(23323,6,10),(22971,6,11),(23004,6,12),(11814,7,7),(23363,7,8),(23492,7,9),(22974,7,10),(23496,7,11),(23289,7,12),(0x17b240,7,44),(11763,8,8),(22976,8,9),(23138,8,10),(22955,8,11),(23531,8,12),(10964,9,9),(23869,9,10),(22775,9,11),(22687,9,12),(11341,10,10),(23652,10,11),(23505,10,12),(12075,11,11),(23595,11,12),(0x176baa,11,56),(0x3c944a,11,60),(0x1ddd05,11,61),(12212,12,12),(0x28c2c,12,48),(0x3d8a4,12,54),(0xe98bd,13,51),(0x13c237,15,35),(0xb0852,15,44),(0x34f26,15,48),(0xa41e6,16,35),(0xc2efe,16,36),(0x4e59c,16,44),(0x1bde1,16,48),(0x39652,16,51),(56184,16,54),(0x7f80f,17,35),(0x229e1,17,60),(0x88df9,19,56),(0x3e02a,24,35),(0x3b90b,24,44),(85901,24,48),(0x3c5e3,25,35),(0xbfcf1,25,44),(0x2bfed,26,35),(0x16f8c3,32,36),(0x44a98e,34,36),(55886,34,39),(0x2f7214,34,44),(0x219cf,34,51),(0x1d314d,34,57),(0x1018b0,34,59),(0x5161d9,34,61),(0x4442b,34,63),(0x1aedb9,35,35),(61569,35,39),(27071,35,44),(0x28333d,35,45),(0xf3a11,35,55),(0x18efc8,35,59),(149,36,39),(0x14694f,36,44),(63019,36,48),(0x1b613,36,51),(0x39435e,36,56),(0x1471b8,36,59),(0xb137a,36,63),(72,39,53),(4624,39,56),(0x48b37,44,45),(0xa36ec,44,55),(0x14a8aa,44,57),(0x38b0e,44,59),(0x6324a,44,63),(0x604f2,48,52),(0xf6dc2,48,56),(18593,48,60),(0x251a3,48,63),(0x1f450,51,56),(0x149c37,51,57),(0x14acfe,51,61),(0x6d067,53,57),(0x3bd4a,53,63),(56932,54,60),(0x1541c3,56,59),(0x70437,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(31676,![1,0,2,3,1,0,1,-1,0,0,-4,0,4]),(2,![10,17,40,-14,-4,-22,-3,-11,-22,-21,31,34,11]),(1370,![3,-27,26,1,-29,14,-40,29,14,-9,-8,6,1]),(3171,![3,-5,-1,-40,-24,-3,6,4,-1,-9,28,-4,-10]),(96875,![1,-1,-4,-1,1,1,1,-1,1,0,0,-2,0]),(1616,![14,-10,-40,-5,11,12,10,-13,10,-2,-3,-16,4]),(46642,![0,0,0,1,1,-1,1,0,-1,1,0,-2,-4]),(1372,![4,2,1,8,8,-10,8,0,-9,7,0,-17,-40]),(1020,![13,7,-15,3,11,-7,9,-3,-18,-5,12,40,-7]),(218,![0,2,0,-25,8,-26,5,-8,6,40,-14,7,7])]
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
theorem conclusion : AffineWireTree.Solves t10408 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10408

namespace W113Vega13.C00.N10409
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10409
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10409.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x32ce868d5688e0,0x12011000011,[.raw 2 0x3df5ff5 10 0x132020138020b020306]⟩,⟨2,0xb2b63c26386e0,0x11012000011,[.raw 2 0x3d77ff5 10 0x13202013b020c020b06]⟩,⟨2,0xb8a8769c72fb0,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1380203040132020b04]⟩,⟨2,0x2ac6b8967aa0,0x1102100111100,[.raw 2 0x17df55f 10 0x138020b020306013202]⟩,⟨2,0x1a95281cb22d70,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0xe59e1f2fb330,0x110101011002,[.raw 2 0x35ddd7f 8 0x13a020130020c04]⟩,⟨2,0x25a920b0ff850,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0xc79864a37e10,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x4a7fa1cba3e0,0x10010201111,[.raw 2 0x3df7f55 14 0x13b012e012c0222080134020b04]⟩,⟨2,0xce95cc7cd0d30,0x110010201111,[.raw 2 0x35f7f55 10 0x12e0222020306013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10409.length) := [(0xbc48977acda84,3,54),(0xb4ffd2e6b04500,3,63),(0x13bc95288836e0,11,13),(0xa0f41c686989c0,11,14),(0x3f799bf56960,11,26),(0xc32ecebc79cffc,11,54),(0x212ac16b30e0c60,11,61),(0x92c8a007466d80,11,62),(0xcfadac39303dc0,11,63),(0x18ebb959e9e8c0,12,18),(0x688cbfe65b1350,12,51),(0x7a95e02e4f2170,12,63),(0x3aa79c4b1e5040,13,35),(0x5c844eb2993ea0,13,51),(0x13c5a1d05d45d0,13,53),(0x19830474513a00,15,35),(0x7ca5067e96dec0,15,36),(0x5be1fcf1e1b866,15,44),(0x8aeb836dd73e0,15,61),(0xc5cf8895b31380,16,34),(0x36d18c237a9542,16,44),(0x2c90b49480cae0,16,57),(0x13949ea7bbb6e0,17,61),(0x4c7004db171910,17,63),(0xa1aa64b47def0,18,45),(0x164930199e6a30,18,56),(0xb135dd6541350,18,60),(0x21769717dda220,24,48),(0x3e29fac2d37c12,25,44),(0x11085caa1f7000,26,35),(0x1d10ddf226da60,28,35),(0x51774291c07780,29,36),(0x345adae24c6890,29,57),(0x227bb63328a460,29,61),(0xeae2d5ec4b038,30,44),(0x49601f41d44810,32,35),(0xd76fdb10f12380,32,36),(0x12fc2cd36b7330,32,61),(0x10f98b3d607340,34,34),(0xaad7b99a8f47c0,34,36),(0xe669d64d6072e0,34,44),(0x88ce6a2b5b5d50,34,45),(0x742c91c36d8e90,34,50),(0x1538943bd841640,34,57),(0x71e313f6f3e7b0,34,58),(0x2393bc7348f6890,34,61),(0x11751782b0a3e50,35,35),(0x7fe76baad28e8,35,38),(0x588f0402c7f7c0,35,45),(0xb837a8fe53cec8,35,53),(0x2e33c52cda7db8,35,55),(0x6d2b5757a758c2,36,44),(0x116a0c6dbdb2f90,36,48),(0x850052b12caa90,36,53),(0xcda3bff24b5b80,36,56),(0x1b4db9322a5c70,36,58),(0x18d44ab98dce8,39,56),(0x811fc9be7337,40,44),(0xf7eb5323b28d,41,44),(0x59d3bad398eb42,44,45),(0x1029eed54c89b8f,44,57),(0x792b0108fcb8ce,44,58),(0xb757a06f3fb8cf,44,61),(0x11def9b0c006d0,45,55),(0x3249ea121f3e70,45,63),(0x53eb47685728f0,46,46),(0x431353ed928848,46,63),(0x21cb0b8f17c190,47,53),(0x9a721a0f0615b8,48,56),(0x10383245b06408,48,62),(0xa9f3bd78dee30,51,56),(0x5bc8d81db672a8,51,57),(0x147f4bd3a9a968,53,53),(0x1c8b3a1cf1daa8,53,57),(0x2cdfa055174fa6,54,59),(0x120f13a3f81c18,54,63),(0x215873599d850,56,59),(0x47e04b94a3d0d8,56,61),(0x2506ee5c29cc98,57,57),(0xd4bbfbb6e1828,58,58),(0x1a14de9fd29478,61,63),(0x1dca9e3e759508,63,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t10409 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10409

namespace W113Vega13.C00.N10410
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10410
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10410.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x39184,0x12011000011,[.raw 2 0x3df5ff5 10 0x132020138020b020306]⟩,⟨2,28888,0x112011000011,[.raw 2 0x35f5ff5 10 0x132020b040138020304]⟩,⟨2,7270,0x21011000011,[.raw 2 0x3f75ff5 10 0x13202013d020b020406]⟩,⟨2,56537,0x121011000011,[.raw 2 0x3775ff5 10 0x132020b04013d020404]⟩,⟨2,0x3c939,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x2fe05,0x1020110101100,[.raw 2 0x1fd775f 10 0x13d0207040135020b04]⟩,⟨2,60465,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020b04012d02]⟩,⟨2,10966,0x1010012000111,[.raw 2 0x1df7fd5 12 0x13d013c012e060137020b04]⟩,⟨2,65030,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e020138020304]⟩,⟨2,51702,0x1001010210011,[.raw 2 0x1f77df5 14 0x13c022204013d0137012e020b08]⟩,⟨2,41060,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10410.length) := [(10670,0,0),(20946,0,1),(20900,0,2),(21014,0,3),(20867,0,4),(21269,0,5),(21291,0,6),(21246,0,7),(20813,0,8),(21188,0,9),(21626,0,10),(21180,0,11),(21170,0,12),(10767,1,1),(21637,1,2),(22333,1,3),(21742,1,4),(21101,1,5),(21445,1,6),(21163,1,7),(20159,1,8),(20667,1,9),(21270,1,10),(21183,1,11),(21935,1,12),(68009,1,24),(29682,1,38),(12717,1,40),(0x1459e0,1,45),(0x7c4f5,1,52),(0xd9c7d,1,60),(10751,2,2),(21528,2,3),(21689,2,4),(21128,2,5),(20991,2,6),(21072,2,7),(21793,2,8),(21303,2,9),(20242,2,10),(21178,2,11),(21316,2,12),(0x24605b,2,36),(10882,3,3),(22031,3,4),(20551,3,5),(20882,3,6),(21118,3,7),(21337,3,8),(21371,3,9),(20670,3,10),(21170,3,11),(20918,3,12),(0x7482d,3,34),(0x5e1fd,3,36),(10949,4,4),(20980,4,5),(21020,4,6),(21087,4,7),(21024,4,8),(20801,4,9),(21021,4,10),(21158,4,11),(21123,4,12),(10492,5,5),(21116,5,6),(21068,5,7),(21729,5,8),(21382,5,9),(21148,5,10),(21175,5,11),(20824,5,12),(10514,6,6),(21347,6,7),(21527,6,8),(21688,6,9),(20719,6,10),(21195,6,11),(21131,6,12),(10602,7,7),(20832,7,8),(21288,7,9),(21346,7,10),(21175,7,11),(21436,7,12),(0x179b93,7,44),(10613,8,8),(20205,8,9),(21399,8,10),(21181,8,11),(21646,8,12),(10439,9,9),(21573,9,10),(21168,9,11),(22162,9,12),(10844,10,10),(21190,10,11),(19860,10,12),(10596,11,11),(21167,11,12),(0x34ccd,11,15),(0xd8eb9,11,16),(0x8f3d9,11,33),(0x13c98d,11,46),(0x423c4,11,47),(0x194567,11,48),(91964,11,54),(0x1c9613,11,56),(0x9bb39,11,57),(0x4bb651,11,60),(10975,12,12),(0x24eb1,12,48),(0x6a336,13,51),(0x37291,15,44),(91136,15,48),(0x9f5e1,16,35),(0x5c0a2,16,61),(87528,18,56),(0x2bc3f,19,60),(0xcb986,24,35),(0x296c2,24,36),(0x6e09f,24,44),(68555,24,48),(0x428b2,24,61),(0x2a5cd,26,36),(0x3d793,29,53),(89822,31,34),(0x53ac6,32,36),(0x1d4a2,32,44),(0x26233f,34,46),(0x1211fa,34,55),(0x2c6c3d,35,36),(81916,35,39),(0xfd675,35,44),(0x43c902,35,45),(0x19fd26,35,59),(0xfa528,35,61),(0x36b7b8,36,44),(0xe5c91,36,45),(0x24dec,36,56),(0x1cf018,36,61),(9832,39,61),(0xc622a,44,45),(0x9c4cc,44,46),(0xf975d,44,48),(0x77aff,44,50),(79395,44,52),(0x4f90f,44,57),(37758,45,54),(0x8544a,46,46),(0xe8292,47,48),(0xd608e,47,51),(0x7a6a4,47,61),(0x147127,48,56),(0xd17a2,48,60),(66842,50,53),(0x15bfd0,53,57),(68143,54,54),(18735,54,59),(0x442a3,54,60),(72095,55,56),(0x349d6,56,59),(0x43e9a,57,61),(0x3878b,59,60),(0x1f5495,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(779,![16,-37,-30,-40,-34,14,1,2,4,3,33,0,-25]),(449,![1,10,-7,19,21,-5,-12,-4,-9,-16,27,0,-40]),(910,![2,-10,-27,25,3,40,-16,16,-2,1,-22,0,-1]),(520,![8,34,-17,-22,4,-17,-22,7,39,40,-29,0,-32]),(671,![11,14,40,-7,-29,9,-28,34,-12,-16,-4,0,-12]),(4612,![15,21,-21,3,-6,-13,4,17,-40,24,11,0,13])]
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
theorem conclusion : AffineWireTree.Solves t10410 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10410

namespace W113Vega13.C00.N10411
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10411
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10411.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x889aff7f2c758,0x12011000011,[.raw 2 0x3df5ff5 10 0x132020138020b020306]⟩,⟨2,0x3526a0c03e034,0x112011000011,[.raw 2 0x35f5ff5 10 0x132020b040138020304]⟩,⟨2,0x3324ed9e0fe0,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1380203040132020b04]⟩,⟨2,0x17a4a6f2c6b70,0x1120110101100,[.raw 2 0x17d775f 10 0x13c020c020706013502]⟩,⟨2,0x2a58729b3b094,0x1120100111100,[.raw 2 0x17df55f 10 0x13c020c020406013202]⟩,⟨2,0x15380cebf6780,0x120110101100,[.raw 2 0x37d775f 10 0x13c0207040135020c04]⟩,⟨2,0x42444b9d0360c,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020b04012d02]⟩,⟨2,0x6f59034fd0c78,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0xdd0cc534d458,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x2085eb47f1514,0x110011001211,[.raw 2 0x35f5f75 8 0x12e020304013802]⟩,⟨2,0x633e258bd32c,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013402]⟩,⟨2,0x2ea3ff6000954,0x120100101100,[.raw 2 0x37df75f 19 0x13c0205350a2b022102190218020f020d0f0f]⟩,⟨2,0x354ecf3cbd29c,0x110100201100,[.raw 2 0x35dff5f 22 0x13c02012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10411.length) := [(0x4164a131122e60,1,12),(0x113a9052247150,1,13),(0xe5b3b1bd1f190,1,17),(0x21c5806664dc28,1,24),(0x995e0562ed5a8,1,26),(0xa0379a19e4490,1,33),(0x1fe23687b60c14,1,59),(0x8ef6ed0b0e2aa8,7,60),(0x13be846515f728,11,14),(0x20fa956718660,11,26),(0x3bbc7a8c6d3ec8,11,33),(0x22749635b8371c,11,48),(0x1796721adc7640,12,17),(0xd537f16ee2078,12,33),(0x782f6494ea7b8,12,59),(0x211fde6c1d9e4,13,44),(0x4f089980a2eb0,13,48),(0x470482095b870,13,57),(0xdd176fa346638,14,51),(0x3c9a9c7dd8f90,14,56),(0xcf7ae63381df8,15,36),(0xc32fbb1d8c5e8,15,44),(0xd649425c4358,16,26),(0xb575dece36de8,16,35),(0xbf82f11e02ec,17,56),(0x19c107cbe99a50,22,36),(0xb2ec6435e836c,24,48),(0x40bf016657104,24,54),(0x1743e142a6850,25,25),(0x2505ecf5079b0,25,36),(0xd3a1e149883d8,25,44),(0xd1c698ebd720,29,29),(0x9d492e415b1fc,29,51),(0x5282542ac31ec,29,57),(0xaffd70ae44bfc,30,44),(0x112964dbe5860,31,53),(0x37fc26aea400c,31,56),(0xd52884690d548,32,36),(0x8827766bdd5cc,32,44),(0x55c68f7ad2af98,35,35),(0x2c16fee77825c0,35,44),(0x1dd12d1ef7d5ac,35,45),(0x81c4b1a3c9241c,35,59),(0x1768fc9b3d1bc,36,40),(0x18f8dd2532b0,36,41),(0x11b58100a2c2d4,36,48),(0x89415730e70ac,36,54),(0x23b8602a4b236c,36,57),(0x37410a1f3395f4,36,59),(0x18d50d35aa5c,36,60),(0x105b110f642e,40,44),(0x72f72a5c9bcee,44,44),(0x33d497e4e0a32e,44,45),(0x45f1036e51e3f4,44,57),(0x46a9e286b0d2,44,58),(0xa3a718f533c30,46,60),(0x3c7cbd7af2378,47,48),(0x1d9763dc3430d8,47,51),(0xfcca334a38c76,47,53),(0x8ac00533d7ca2,47,56),(0xdc6c6da64cb3c,47,57),(0x16a3fb892b994c,47,60),(0xd4e24fa233c12,48,48),(0x2650fd08a3dd2,48,50),(0x2fcc9d3d95016,48,52),(0xe6b8654cc1a7e,48,56),(0x37d349ef4348d,50,50),(0x15118df7963484,50,60),(0x1573e61a98a86c,53,57),(0x19cf56d2dd1a5a,53,58),(0x1c4e243a1020ca,54,59),(0xf99551c51b2d7,55,55),(0xe23e231462716,56,59),(0x4a786cdb23df1,57,57),(0x3e976e0be8450,57,60),(0x1a58d670145dc,58,60),(0x6b81901a2f813,59,59),(0x5a0031c8bafaa,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 75
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t10411 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10411

namespace W113Vega13.C00.N10413
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10413
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10413.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x87aa3eec2c4be7bd84,0x12011000011,[.raw 2 0x3df5ff5 8 0x132020139020204]⟩,⟨2,0x53cd1a44a80468fb2,0x112011000011,[.raw 2 0x35f5ff5 10 0x132020b040138020304]⟩,⟨2,0x200616a1fc2cf609ba,0x11011000012,[.raw 2 0x3d75ff7 8 0x132020136020b04]⟩,⟨2,0x4e0125ef6aaa8e76dc,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x2b2bbd986c153e1476,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e020138020304]⟩,⟨2,0x9502a74dbd3069d86,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020b04012d02]⟩,⟨2,0x34f4f49ddd20b0318,0x110011001211,[.raw 2 0x35f5f75 8 0x12e020304013802]⟩,⟨2,0x3d8a952034e02b60a,0x1102100111100,[.raw 2 0x17df55f 8 0x139020204013202]⟩,⟨2,0x297d21ed52b3e1acc,0x1112010000111,[.raw 2 0x15f7fd5 12 0x138012e012c020b08013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10413.length) := [(0x78efc77799fddd8a80,3,16),(0x4bb89b577d3d794b98,3,32),(0xe4c763eb31696ac0d4,13,34),(0x3f43d927884df30530,13,44),(0xf4eadce772d42ccae,13,51),(0x48ada8155e54177300,14,46),(0x55e46225907f9ad1bc,15,36),(0xd2fe4b6486fb34f842,15,44),(0x722fbb443f75ae66ee,15,48),(0x1369fe1ca537d6fc88,16,24),(0x1f87a3cf9618e92a38,16,26),(0x21314369b112f5c59c,16,31),(0x5ec48930da03de774,16,32),(0x626251bc81212fb68,16,33),(0xd6f5d19ea8e72e5fd6,17,58),(0xa16e4464f343562d32,19,58),(0xaaa852439d5a81a7f0,22,36),(0x1d7c0bf84ff124e3d2,22,46),(0xda9636cb569c52772,23,58),(0x443e2a5a9fc916874c,24,34),(0xec2e66e609c3c78550,24,48),(0x3b70e24d5fc453bb28,24,54),(0x10d944397d304ba99d8,24,57),(0x576760c5586b50c2e4,24,58),(0x7e83e9258076cbdb4c,25,32),(0x147ca418cffe73cd890,25,34),(0x12d2c33a65ff64990f0,25,35),(0x1a82f89742ec3a9ba78,25,44),(0xa49c94e4b968a4e62e,25,51),(0x110fc8fd0a81fb6f90,25,53),(0x1e2e1235163dca3726,25,54),(0x156eb476e2af1bd69a,25,56),(0x76bc213fdfe39ee312,25,57),(0x1a37fdd08a572f13d4,26,33),(0x392e8c735557dae580,26,35),(0x704514de2e60eac5cc,26,58),(0x30d0d5bd0914ed7d24,27,58),(0x142cee7589861cc852,28,58),(0xd7674af5d5bab2fe20,29,36),(0x10ff68b0ce739ab14f8,29,46),(0x4c660d973adff0fdea,29,50),(0x9777025f415187c5a0,30,35),(0x2a0f853938c618fbea,30,44),(0x2072ad66021e0329e4,30,57),(0x9f21c9290080e3b258,31,34),(0x4d046df959c93a6ca0,31,44),(0x4ce976a42924e7cdec,32,32),(0xfb527497561206fdc,32,35),(0x932cdfabf126e3dbc8,32,44),(0x5ce0120ee92f7e7108,32,58),(0x2ef84c1ee7d505df8,33,33),(0x11e6f388caa718614a0,33,36),(0x6c8385581b1eacfc4,33,46),(0x19a22751c7713a367c,34,40),(0xa9d9877e60f55f7bcc,34,47),(0x18e9d16da065abdec4,35,38),(0x27b852d55270a8203e,36,38),(0x7688c7d0c3e45e436,36,41),(0x115d972b4f3a1bcbc2,36,42),(0x4a972382aff3c7a59,38,44),(0xbc967eb70e4009bf5,38,51),(0x130251a037407e07a,40,44),(0x8da55a1d6195f917c,42,46),(0x608ee0da24211b978,42,50),(0x595d67174b858259a,42,58),(0x1f05627c9e58a6e3f8,43,51),(0x7627d9ca1828fc9c34,43,53),(0x12e16e25dad1a854484,44,50),(0x3aa0101e6e4c25130e,46,54),(0x12e5a3399418ec8a8e,47,51),(0x27b7d25847482069203,47,56),(0x61d1ebf4e3c013031d,47,57),(0xc1dcc1f64b116704d1,48,48),(0xed76aca88e7e7f50a,48,56),(0xeaae942be11598d57d,48,57),(0x7476aa32b7ccdf87ce,50,51),(0x3ee954841f32678f43,51,53),(0x3e7f133e96eed0b936,53,53),(0x7524522feb74f13c5b,55,56),(0xa7f0fc4487c3ef5cde,55,57),(0x6dc6ef667b0f66aee4,57,57)]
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
theorem conclusion : AffineWireTree.Solves t10413 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10413

namespace W113Vega13.C00.N10414
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10414
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10414.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x424e7,0x12011000011,[.raw 2 0x3df5ff5 8 0x132020139020204]⟩,⟨2,86824,0x112011000011,[.raw 2 0x35f5ff5 10 0x132020b040138020304]⟩,⟨2,23155,0x1102100111100,[.raw 2 0x17df55f 8 0x139020204013202]⟩,⟨2,48602,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e020138020304]⟩,⟨2,0x46731,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,1191,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013402]⟩,⟨2,38185,0x1020110101100,[.raw 2 0x1fd775f 10 0x13a020c040135020b04]⟩,⟨2,0x281d6,0x20110101100,[.raw 2 0x3fd775f 10 0x13a020135020c020b06]⟩,⟨2,77582,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020b04012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10414.length) := [(14329,0,0),(28595,0,1),(28794,0,2),(28868,0,3),(28385,0,4),(29838,0,5),(28656,0,6),(29835,0,7),(28978,0,8),(28776,0,9),(29311,0,10),(28479,0,11),(28843,0,12),(14996,1,1),(29822,1,2),(29570,1,3),(29329,1,4),(28798,1,5),(29117,1,6),(28891,1,7),(28818,1,8),(29092,1,9),(28744,1,10),(29038,1,11),(29637,1,12),(0x6f3ea,1,17),(0x332ef,1,24),(0x42615,1,45),(35729,1,54),(14291,2,2),(28992,2,3),(29661,2,4),(28781,2,5),(30072,2,6),(28179,2,7),(28597,2,8),(29004,2,9),(29487,2,10),(29477,2,11),(28709,2,12),(14146,3,3),(28783,3,4),(28469,3,5),(29106,3,6),(28879,3,7),(29428,3,8),(29639,3,9),(29055,3,10),(29579,3,11),(29135,3,12),(0x7e231a,3,35),(0x7d6dff,3,36),(0xd1b1b,3,44),(0x7cfe2,3,57),(14196,4,4),(29370,4,5),(28581,4,6),(29598,4,7),(29334,4,8),(29077,4,9),(28814,4,10),(28622,4,11),(29336,4,12),(15160,4,44),(0x295ed,4,57),(14158,5,5),(29394,5,6),(28310,5,7),(29597,5,8),(29478,5,9),(28921,5,10),(29389,5,11),(28693,5,12),(14242,6,6),(29501,6,7),(29370,6,8),(28996,6,9),(28435,6,10),(28407,6,11),(29503,6,12),(14238,7,7),(28952,7,8),(29339,7,9),(29402,7,10),(29924,7,11),(28733,7,12),(0x4f9568,7,35),(0x9c7da,7,44),(14273,8,8),(28553,8,9),(29422,8,10),(28875,8,11),(28677,8,12),(14348,9,9),(29262,9,10),(28795,9,11),(29129,9,12),(14304,10,10),(28914,10,11),(29378,10,12),(15013,11,11),(29864,11,12),(0x49442,11,47),(14594,12,12),(54501,12,33),(0x3abd7,13,44),(0x35dbe,13,46),(0x104b0c,13,51),(216,15,39),(0x20087,15,44),(82049,15,48),(0x1f96a,16,55),(86205,17,36),(0x171033,24,35),(0x468da,24,44),(98457,24,48),(0x4440d,24,51),(0xfe66f,24,57),(49572,25,32),(36166,25,33),(0x3afee,25,34),(0xd8d52,25,35),(0xd8961,25,44),(0x42041,25,46),(71302,25,51),(57672,25,54),(0x3163f,25,56),(0xe75d2,25,57),(73356,26,57),(0xab8ed,32,36),(51215,32,44),(27635,33,52),(0x3306ae,34,46),(0x1d277,34,50),(0xf50af,35,36),(0xe8e27,35,45),(0x75b16,35,46),(0xd7f4d,35,55),(0x1905f8,36,44),(0x85cf2,36,48),(0x4c3c3,36,51),(0x4f811,36,54),(0x18d412,36,56),(0xb53ee,36,57),(0x142dec,36,58),(12014,39,53),(5159,39,56),(0x1d809,44,45),(0x11e01a,44,46),(0x16b56b,44,58),(0xdf971,46,47),(0x1bc6f,46,50),(0x4672d,46,52),(0x5038e,46,53),(0xa4feb,46,56),(61738,46,57),(0x2fce1,47,48),(0x96e61,47,51),(0x649a0,47,54),(0x828b6,47,56),(0x4d696,48,56),(0x5bede,48,58),(0x35868,50,56),(0x34e15,51,52),(0x7a964,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(283,![14,-40,-40,-24,-19,15,-7,16,6,0,18,-2,-25]),(26353,![1,1,1,-3,1,-2,-4,0,3,3,-2,2,-3]),(19578,![3,-1,-1,-3,1,-3,4,-3,1,1,-1,1,3]),(1355,![7,22,-40,20,7,-32,-10,12,-25,24,30,24,14]),(1024,![27,9,39,4,18,-40,-6,-23,26,20,-34,9,20]),(1027,![4,3,7,40,26,6,8,-7,-23,-19,1,-3,6]),(1297,![20,4,-40,-12,23,-25,30,-31,-7,10,21,24,-21]),(4294,![6,0,1,-5,5,2,5,-11,3,2,-2,-40,-15])]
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
theorem conclusion : AffineWireTree.Solves t10414 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10414

namespace W113Vega13.C00.N10419
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10419
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10419.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x5f39a,0x11021000011,[.raw 2 0x3d7dff5 10 0x1320201380135012d06]⟩,⟨2,8275,0x1001010121001,[.raw 2 0x1f7777d 6 0x12d02013802]⟩,⟨2,0x3c2d4,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x1a78a,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020b04012d02]⟩,⟨2,93400,0x1200110101100,[.raw 2 0x1fd775f 6 0x13502013702]⟩,⟨2,0x1e193,0x2110010000111,[.raw 2 0x35f7fd5 8 0x139020134020304]⟩,⟨2,30090,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10419.length) := [(2265,0,0),(5109,0,1),(5165,0,2),(5025,0,3),(5582,0,4),(5837,0,5),(5377,0,6),(4680,0,7),(4993,0,8),(5174,0,9),(4548,0,10),(5724,0,11),(4536,0,12),(2528,1,1),(4723,1,2),(4913,1,3),(5176,1,4),(5111,1,5),(5621,1,6),(5029,1,7),(5565,1,8),(5323,1,9),(4270,1,10),(5584,1,11),(4473,1,12),(40646,1,13),(66002,1,17),(0x1220b4,1,24),(0xb604d,1,32),(28843,1,38),(0x17d567,1,45),(0xd767d,1,55),(3107,2,2),(4222,2,3),(5232,2,4),(4373,2,5),(4280,2,6),(4760,2,7),(5330,2,8),(5297,2,9),(5309,2,10),(4676,2,11),(4915,2,12),(2964,3,3),(5306,3,4),(5622,3,5),(5390,3,6),(4968,3,7),(4825,3,8),(4599,3,9),(5319,3,10),(4620,3,11),(5047,3,12),(0x18fbb1,3,35),(0x8c763,3,44),(2312,4,4),(4189,4,5),(4040,4,6),(5320,4,7),(4794,4,8),(4369,4,9),(6431,4,10),(4739,4,11),(5708,4,12),(0x73794,4,44),(2254,5,5),(4542,5,6),(5790,5,7),(4647,5,8),(4623,5,9),(5854,5,10),(4320,5,11),(6136,5,12),(2902,6,6),(5908,6,7),(5116,6,8),(5573,6,9),(4325,6,10),(5329,6,11),(5650,6,12),(2470,7,7),(5314,7,8),(5598,7,9),(3883,7,10),(5601,7,11),(4294,7,12),(0xd10dc,7,35),(2631,8,8),(5502,8,9),(4690,8,10),(5378,8,11),(4918,8,12),(3067,9,9),(3915,9,10),(5398,9,11),(4419,9,12),(3165,10,10),(4257,10,11),(5390,10,12),(3253,11,11),(5000,11,12),(0x6f592,11,36),(0x29457,11,56),(2207,12,12),(0x77986,13,35),(0x75579,13,51),(50239,17,25),(0x9f4a1,17,36),(60817,18,56),(0x33bb1,24,34),(0x127b7d,24,35),(0xcac6e,24,53),(0x3de0f,25,29),(0x1a1b5a,25,35),(890,25,39),(0x1220e4,25,44),(0x7a92a,25,51),(0x41fb1,25,52),(0x79a5d,25,53),(0x274e3,26,34),(0x41883,26,44),(5187,29,35),(0x68b36,29,57),(0x1178ee,32,36),(0x73c30,32,57),(0x6d45e,33,34),(0x1bdbc,33,44),(45335,33,50),(0x33297,33,52),(0xf46d3,34,45),(0xdba91,34,46),(0x421d51,34,53),(0x1ad1b,34,56),(0x9afa5,34,57),(0x279fe1,35,36),(0x58c7e,35,44),(55911,35,47),(0x830e0,35,53),(0x3bc44,35,56),(1439,36,38),(5859,36,39),(0x2ead0c,36,44),(0x27103,36,50),(0x109f74,36,53),(0x21f58,44,45),(0x1cb7f0,44,46),(0x19b1e2,44,53),(0x409d5,44,57),(0x4fda3,45,53),(0x14c4e5,47,51),(0x77c1b,48,52),(0x113671,48,56),(78168,48,57),(0x4d0f7,49,56),(0x45b7e,50,51),(0x1513dc,50,53),(0xb6709,51,56),(0x31f31,51,57),(0x22d58,52,53),(0xa3edf,53,56),(0x1e4d20,53,57),(0xd6fe9,56,57),(0x375f4,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(143,![9,0,-40,12,-8,15,24,6,-3,-19,0,10,6]),(2492,![2,14,13,-6,-2,-1,0,2,-27,-7,13,40,-4]),(592,![29,10,-6,4,-34,-40,-22,27,-3,-4,21,-13,31]),(220,![9,17,-13,-2,-14,-7,21,20,14,26,-40,32,-26]),(100,![20,-21,-22,-28,-40,22,32,17,-13,-23,1,-15,8]),(772,![19,-14,5,-40,6,-9,-25,-4,26,-5,-3,6,-6]),(1212,![4,-3,-14,35,33,12,-37,-11,-9,-33,40,-9,-2]),(973,![10,-27,-19,-6,11,-3,-4,-8,40,1,-17,-33,2]),(1171,![16,-21,-15,6,-27,40,2,23,-39,8,-6,-33,-11]),(64193,![2,1,1,-3,2,-1,-2,-1,2,3,-4,3,0]),(487,![19,-7,-21,-8,-16,6,25,8,4,-12,1,20,-40]),(9683,![1,1,-4,2,4,1,1,-2,-4,1,1,3,2])]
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
theorem conclusion : AffineWireTree.Solves t10419 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10419

namespace W113Vega13.C00.N10421
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10421
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10421.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xf92c833,0x11021000011,[.raw 2 0x3d7dff5 10 0x1320201380135012d06]⟩,⟨2,0x4774ea1,0x1002110101100,[.raw 2 0x1fd775f 25 0xf3a0a391e350a34053305320a2c0418021604112315013702]⟩,⟨2,0x1e6c5e7,0x1001210101100,[.raw 2 0x1f7775f 27 0xf3a0a391e350a34053305320a2c04180216041123150137022404]⟩,⟨2,0x43d3293,0x1100120111100,[.raw 2 0x17df55f 10 0x1380135012d06013202]⟩,⟨2,0xb00f089,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x3ca106c,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020b04012d02]⟩,⟨2,0x7087cd,0x1200110101100,[.raw 2 0x1fd775f 6 0x13502013702]⟩,⟨2,0xdd14a6,0x1100120101100,[.raw 2 0x17df75f 10 0x1350201380132012d06]⟩,⟨2,0x40e9d16,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013902]⟩,⟨2,0xa8c4c,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020134020304]⟩,⟨2,0x47a9b52,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013402]⟩,⟨2,0x992496,0x1001010121001,[.raw 2 0x1f7777d 6 0x12d02013802]⟩,⟨2,0x7e7118a,0x110201010011,[.raw 2 0x35fddf5 27 0x1370224040f3a0a391e350a34053305320a2c0418021604112315]⟩,⟨2,0x402276,0x1100110201100,[.raw 2 0x17d7f5f 29 0x13502053a05390f3705340a330a2c0a2314220820021d081902161e19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10421.length) := [(20111,0,0),(40226,0,1),(40271,0,2),(41001,0,3),(41202,0,4),(41405,0,5),(41040,0,6),(40328,0,7),(41383,0,8),(41777,0,9),(40320,0,10),(39715,0,11),(41643,0,12),(19817,1,1),(39478,1,2),(40910,1,3),(41501,1,4),(41663,1,5),(41565,1,6),(40276,1,7),(41629,1,8),(42183,1,9),(39589,1,10),(40710,1,11),(41059,1,12),(0x134979db,1,32),(0x2604ee08,1,58),(18959,2,2),(42420,2,3),(41775,2,4),(40846,2,5),(40985,2,6),(41349,2,7),(40871,2,8),(43639,2,9),(39421,2,10),(41988,2,11),(41124,2,12),(19423,3,3),(40737,3,4),(41954,3,5),(41623,3,6),(39615,3,7),(41945,3,8),(39249,3,9),(40687,3,10),(39686,3,11),(40550,3,12),(0x841e40fa,3,35),(0x34c0a454,3,44),(19839,4,4),(40544,4,5),(40846,4,6),(41532,4,7),(40549,4,8),(39806,4,9),(42078,4,10),(40159,4,11),(40563,4,12),(0xb89ec686,4,35),(0x15fe646b,4,44),(0x158e7ed1,4,53),(19920,5,5),(39984,5,6),(41995,5,7),(39831,5,8),(40845,5,9),(41869,5,10),(41392,5,11),(41200,5,12),(20089,6,6),(41624,6,7),(39995,6,8),(41406,6,9),(41244,6,10),(41613,6,11),(41361,6,12),(0x6b132795,6,35),(19722,7,7),(42023,7,8),(40737,7,9),(39922,7,10),(40411,7,11),(40533,7,12),(19931,8,8),(40846,8,9),(41897,8,10),(41393,8,11),(41235,8,12),(18829,9,9),(42313,9,10),(41463,9,11),(39201,9,12),(19601,10,10),(40579,10,11),(41345,10,12),(19370,11,11),(41414,11,12),(19973,12,12),(0x4400758,12,35),(0x4d3501d,12,44),(0x99d84bf,12,48),(0x387bf80,13,33),(0xe8ec776,13,35),(0x684d489,13,44),(0x3224af1,13,48),(0x2c4939d0,13,51),(0xec21249,13,53),(0x540699d,15,35),(0x1cda5c24,15,53),(0x17443a35,16,35),(0x5c0232,17,25),(0x2680c415,17,36),(0x2cb261d,17,44),(0xb67c11d,18,56),(0x9ba910e,20,35),(0x27f188fa,23,35),(0x14c0cfee,24,44),(0x13519107,24,53),(0x33e8ae3c,25,35),(0x31304f9b,25,44),(0x70522f2,25,51),(0x772017b,25,53),(0x264970e8,25,55),(0x88949e,25,58),(0x1787250f,26,53),(0xde4447a,30,53),(0x98b423f,31,53),(0x41bd1f4,32,36),(0x100fa9fc,32,44),(0x319643c,32,48),(0x6d39652,33,34),(0xbc2d686,33,56),(0x2422644,33,58),(0x6dd19c7,34,45),(0x1c05440,35,38),(0x1cddf11a,35,47),(0x6d258845,36,49),(0x1f5950bf,36,51),(0x877fc0,36,55),(0xfbbdcaf,44,45),(0x6f15ec25,44,46),(0x3b0de0d0,44,53),(0xd5584e1,46,51),(0x222ae96,46,58),(0x42e9e7bc,47,51),(0x1fa771e8,48,52),(0x5551895,48,56),(0x74f7fee,49,56),(0x1b282e35,50,51),(0x2d633733,53,56),(0x52d27f5b,53,58),(0x2085e8a,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x8205a5,![3,0,2,-3,3,0,-4,-1,0,0,0,3,0]),(0x2238d,![14,0,-33,21,12,2,-8,-9,2,-6,7,-4,40]),(0x77ba3,![7,20,14,6,40,-3,-40,-12,-3,-2,-1,22,2]),(0x46105,![26,-20,-36,38,15,15,-6,-14,15,-40,13,-21,-8]),(0x11635b,![5,12,16,-19,22,-11,-7,-10,-11,0,1,40,27]),(0xa7432,![20,-14,-35,14,16,10,2,-4,10,-16,-7,40,-33]),(0x15ae48,![8,20,30,16,-12,-12,-17,5,-12,-35,40,5,-28]),(0x94a70,![6,6,-35,40,-4,-11,-9,4,-11,2,24,-1,40]),(0x9a7f7,![19,-1,-2,-12,24,-1,-13,-2,-1,-1,-14,40,-9]),(0x59928,![19,-1,-11,33,38,4,-26,-14,4,-40,21,-21,17]),(0x7762d,![23,30,29,-2,-31,-24,1,28,-24,-40,34,19,-9]),(0x4dfd5,![1,3,-31,40,-3,-26,-21,33,-26,39,4,13,20]),(0x38446,![4,-4,0,0,40,16,-34,-19,16,-7,-3,-1,-17]),(0x12e98e,![1,-3,-10,25,-8,4,-3,0,4,-13,13,-40,4]),(0xa596e,![4,16,40,-32,-15,3,-8,-1,3,-18,7,-20,-9])]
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
theorem conclusion : AffineWireTree.Solves t10421 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10421

namespace W113Vega13.C00.N10422
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10422
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10422.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x3c2d7,0x11012000011,[.raw 2 0x3d77ff5 8 0x13202013a020204]⟩,⟨2,0x1a421,0x11021000011,[.raw 2 0x3d7dff5 10 0x1320201380135012d06]⟩,⟨2,48849,0x1001210101100,[.raw 2 0x1f7775f 12 0x13901360135060137022404]⟩,⟨2,0x27c85,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,26637,0x1002110101100,[.raw 2 0x1fd775f 10 0x1390136013506013702]⟩,⟨2,0x1e1cc,0x1100120111100,[.raw 2 0x17df55f 10 0x1380135012d06013202]⟩,⟨2,0x1bd8b,0x110201010011,[.raw 2 0x35fddf5 12 0x13702240401390136013506]⟩,⟨2,17649,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013902]⟩,⟨2,53080,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013402]⟩,⟨2,99396,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020b04012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10422.length) := [(5488,0,0),(11339,0,1),(11678,0,2),(11245,0,3),(11845,0,4),(12008,0,5),(10952,0,6),(11245,0,7),(11992,0,8),(11726,0,9),(11534,0,10),(10955,0,11),(10844,0,12),(5706,1,1),(11547,1,2),(11288,1,3),(11556,1,4),(11655,1,5),(11403,1,6),(11408,1,7),(11665,1,8),(11663,1,9),(11583,1,10),(11320,1,11),(11391,1,12),(5742,2,2),(11533,2,3),(11475,2,4),(11381,2,5),(11635,2,6),(11577,2,7),(11389,2,8),(11467,2,9),(11568,2,10),(11635,2,11),(11650,2,12),(5555,3,3),(11536,3,4),(11698,3,5),(11506,3,6),(11396,3,7),(11676,3,8),(11808,3,9),(11479,3,10),(11326,3,11),(11443,3,12),(0x1d3c06,3,53),(5554,4,4),(11188,4,5),(11976,4,6),(11736,4,7),(11200,4,8),(11474,4,9),(11573,4,10),(12018,4,11),(12171,4,12),(5542,5,5),(12060,5,6),(11776,5,7),(11078,5,8),(11373,5,9),(11527,5,10),(12112,5,11),(12203,5,12),(5434,6,6),(11266,6,7),(12044,6,8),(11595,6,9),(11565,6,10),(10840,6,11),(10731,6,12),(18531,6,44),(5659,7,7),(11769,7,8),(11567,7,9),(11573,7,10),(11184,7,11),(11203,7,12),(5552,8,8),(11383,8,9),(11543,8,10),(12074,8,11),(12198,8,12),(5634,9,9),(11721,9,10),(11670,9,11),(11688,9,12),(5612,10,10),(11571,10,11),(11374,10,12),(5371,11,11),(10679,11,12),(0x26bf5b,11,46),(0x1b3527,11,48),(0x96418,11,53),(0x361ab,11,55),(0x264821,11,56),(5159,12,12),(0x35443,12,44),(0x224d63,12,51),(0x1c9693,12,58),(4878,13,48),(29509,13,53),(0x1b07d,14,53),(72728,14,56),(60003,14,58),(39326,15,44),(7900,17,54),(21863,18,56),(0x2d5a5,24,34),(0x20b67e,24,35),(0xafc95,24,44),(64213,24,48),(0x4e3da,24,51),(0xf90af,24,53),(0x3bf2c,25,51),(0x4da7b,26,34),(51526,26,49),(0x21d35,26,53),(0xc3c52,26,55),(60613,29,48),(0x39b30,32,35),(0x192b29,32,36),(54761,32,44),(57900,32,58),(0x287a4d,34,36),(0x100e02,34,45),(0x221958,34,46),(0x53fd42,35,35),(0x62350,35,36),(0x556ae7,35,44),(0x222bb6,35,46),(0xde907,35,50),(0x18c493,35,51),(0x18b38f,35,56),(0x423d99,35,58),(0x3c0262,36,44),(0x5ea31,36,51),(0x2440f,36,55),(1205,39,52),(2175,39,53),(9239,40,48),(30399,40,58),(0xd7a22,43,44),(0x2e38f,44,44),(0x11762a,44,45),(0x24e2cf,44,46),(0xab068,44,53),(0x61033,44,58),(0x5a7ce,45,48),(0x470ac,46,46),(0x1697e7,46,51),(0x48b21,46,53),(0xa3321,48,50),(0x112dcc,48,52),(0xd22e1,48,53),(0xb4d34,49,56),(0x129440,49,58),(0xf82ee,50,50),(0x3a6ee,51,54),(0x11ada9,51,56),(71094,52,52),(0x1c654,52,58),(0x36345,53,55),(0x127c8c,53,56),(0x443b7,54,58),(0x1680e3,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(41614,![3,-4,-4,-1,-2,1,1,3,1,-2,0,0,-3]),(68647,![3,-1,1,-3,2,1,-3,-2,1,0,0,4,0]),(705,![16,19,-2,40,16,-5,-13,5,-5,-27,3,-1,-18]),(2,![4,8,3,0,6,-2,9,12,-1,18,-40,12,-18]),(94,![28,8,-6,8,-21,-26,30,14,-25,-8,1,33,40])]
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
theorem conclusion : AffineWireTree.Solves t10422 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10422

namespace W113Vega13.C00.N10423
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10423
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10423.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xfe87e5c,0x11021000011,[.raw 2 0x3d7dff5 8 0x132020135020404]⟩,⟨2,0x1c6a874,0x1001010101102,[.raw 2 0x1f7775f 10 0x1380202040137022404]⟩,⟨2,0xb1ab097,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x908f0e0,0x1200110101100,[.raw 2 0x1fd775f 6 0x13502013702]⟩,⟨2,0x167b7de,0x1100120111100,[.raw 2 0x17df55f 8 0x135020404013202]⟩,⟨2,0xa777b4c,0x110101010012,[.raw 2 0x35dddf7 10 0x1370224040138020204]⟩,⟨2,0x93f4c48,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020134020304]⟩,⟨2,0x1c5482,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013402]⟩,⟨2,0x230b5f,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020b04012d02]⟩,⟨2,0x6a2266,0x110010201111,[.raw 2 0x35f7f55 10 0x12e0222020306013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10423.length) := [(0x1130f2,0,0),(0x225e6d,0,1),(0x225da6,0,2),(0x22629c,0,3),(0x22639d,0,4),(0x225ee5,0,5),(0x225bee,0,6),(0x225fbf,0,7),(0x225f86,0,8),(0x225e3f,0,9),(0x22606f,0,10),(0x225fd6,0,11),(0x225f51,0,12),(0x11321c,1,1),(0x226144,1,2),(0x225ff4,1,3),(0x225fb5,1,4),(0x226049,1,5),(0x2260dd,1,6),(0x225cd1,1,7),(0x225f56,1,8),(0x226135,1,9),(0x225cee,1,10),(0x226039,1,11),(0x1e56272f,1,12),(0x82eea6d,1,24),(0x27f9ccd8,1,32),(0x3f7210,1,38),(0x1b82c01a,1,46),(0x327bd6e4,1,52),(0x112f12,2,2),(0x225e58,2,3),(0x226328,2,4),(0x22637a,2,5),(0x2260ff,2,6),(0x2259af,2,7),(0x226270,2,8),(0x226146,2,9),(0x225ab8,2,10),(0x225e5f,2,11),(0x225e4b,2,12),(0x113284,3,3),(0x226286,3,4),(0x225cc8,3,5),(0x225b93,3,6),(0x2260c5,3,7),(0x225d98,3,8),(0x225e44,3,9),(0x2261ce,3,10),(0x2261fb,3,11),(0xbe51459,3,12),(0x11a01c1e2,3,35),(0xb871438a,3,44),(0x1131cc,4,4),(0x225ea1,4,5),(0x225855,4,6),(0x226046,4,7),(0x225e5d,4,8),(0x225a24,4,9),(0x226373,4,10),(0x225c29,4,11),(0x22608b,4,12),(0x6fe8657a,4,53),(0x24eaa9ff,4,56),(0x112fd8,5,5),(0x225f39,5,6),(0x225fe9,5,7),(0x225f7b,5,8),(0x225e6f,5,9),(0x225fb8,5,10),(0x225ee0,5,11),(0x22601d,5,12),(0x113313,6,6),(0x2260cd,6,7),(0x225ed7,6,8),(0x226249,6,9),(0x225eb8,6,10),(0x22614d,6,11),(0x2260d6,6,12),(0x6d6791ea,6,35),(0x112fd1,7,7),(0x226098,7,8),(0x22623c,7,9),(0x225dec,7,10),(0x22607a,7,11),(0x225c18,7,12),(0x112fb3,8,8),(0x225e11,8,9),(0x226085,8,10),(0x225e1b,8,11),(0x225fb9,8,12),(0x1130d6,9,9),(0x225f1f,9,10),(0x225fd0,9,11),(0x225e2a,9,12),(0x11303d,10,10),(0x226140,10,11),(0x226148,10,12),(0x112f5d,11,11),(0x225f78,11,12),(0x4f621f,11,24),(0x36e0c68b,11,36),(0x113212,12,12),(0x7acdb41,12,32),(0xc98ac2eb,12,35),(0x151df59d,12,44),(0xaaa632,12,52),(0x223c361,13,44),(0x299462bb,13,51),(0x6347d8,15,36),(0x172490c1,15,53),(0x4223556,16,53),(0x10a6d8b,17,25),(0x1eb475e,17,52),(0x68bf1def,24,35),(0x12927882,24,36),(0x3691b3a,24,51),(0x10ea95fa,24,53),(0x1209c8fa,25,34),(0x6546125,25,35),(0x51e698,25,39),(0x233162a8,25,44),(0x8931094,25,51),(0x4beb3c0,25,53),(0x16e5f21,25,54),(0x1acc9f19,25,56),(0x93fabdc,26,35),(0x51d669fc,32,36),(0x2fd838d,32,44),(0x26ab1f5,32,55),(0xf1e6c6d,32,56),(0x4e150ae,33,52),(0x3fd1cff4,34,36),(0x6af260c3,34,53),(0xb2f64c4c,35,35),(0x1404b3c,35,38),(0x13a6a78,35,39),(0x4fb480d3,35,44),(0xaad1a9d0,35,46),(0x29ea504c,35,53),(0x9b58815,35,56),(0x2c2c4af7,36,44),(0x6080528,36,53),(0x232a1de1,36,54),(0x594bf98d,36,56),(0x27f9832,44,44),(0x1ec10ea2,44,46),(0x495243a,44,47),(0x6c962adf,44,53),(0x1778d76b,46,47),(0x18fc359,46,48),(0x59b8d1bc,47,51),(0x2cdd3b96,47,53),(0x22811576,47,56),(0xfc969d,48,53),(0x33a840b,51,52),(0x253cc64e,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x65e21a,![2,0,3,-3,3,-1,-4,0,1,0,-2,2,-1]),(90981,![15,-40,-30,9,12,-4,-15,14,4,-12,20,-3,-10]),(0x73c9f,![19,8,11,21,39,-3,-40,-9,-3,-22,12,-7,13]),(0x4cc04,![11,-25,-13,15,-23,-4,-3,16,-4,-8,20,-40,1]),(0x25294fd,![1,0,0,1,0,0,-4,1,0,-3,4,-4,-1]),(0x846d4,![14,-8,-29,40,20,1,4,-28,3,-16,10,17,21]),(44465,![15,19,0,35,-17,-36,-13,40,-30,16,10,29,-9]),(0x5faa923,![1,-1,0,-1,3,-1,-1,-1,0,1,-1,4,0]),(45423,![7,-9,-5,-6,25,-6,-6,-11,4,9,-14,40,1]),(0x3859ab,![0,0,1,2,2,-1,-1,-3,0,-1,3,-1,4]),(0x1d0bc4,![3,21,40,-5,-9,-24,-19,33,-19,0,5,20,3]),(0x66f8f,![9,1,19,-3,14,2,-26,12,4,2,-21,-5,-40]),(0xce1fa,![15,0,29,10,-40,-16,-11,30,-21,-20,35,-30,0])]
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
theorem conclusion : AffineWireTree.Solves t10423 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10423

namespace W113Vega13.C00.N10426
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10426
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10426.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x25e47,0x11021000011,[.raw 2 0x3d7dff5 8 0x132020135020404]⟩,⟨2,0x21d8f,0x111021000011,[.raw 2 0x357dff5 10 0x132020b040137020404]⟩,⟨2,0x1e7d7,0x1000120101100,[.raw 2 0x1fdf75f 10 0x137020132020b020406]⟩,⟨2,0x2029b,0x1000210101100,[.raw 2 0x1ff775f 22 0x13702012a01290128012701261421461d141a01af11]⟩,⟨2,11396,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020b04012d02]⟩,⟨2,0x3dfca,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,76082,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020134020304]⟩,⟨2,0x198da,0x2110010001111,[.raw 2 0x35f7f55 6 0x13902013402]⟩,⟨2,3486,0x111021010011,[.raw 2 0x357ddf5 10 0x132020b020406013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10426.length) := [(5198,0,0),(10742,0,1),(10275,0,2),(10492,0,3),(10714,0,4),(10169,0,5),(10423,0,6),(10006,0,7),(10735,0,8),(10608,0,9),(10481,0,10),(10109,0,11),(9953,0,12),(5380,1,1),(10351,1,2),(10416,1,3),(10817,1,4),(9828,1,5),(10765,1,6),(9834,1,7),(10611,1,8),(10243,1,9),(11033,1,10),(0x40bccf,1,11),(9331,1,12),(0x3cfac,1,17),(0xbabe7,1,24),(35577,1,29),(0x3aff6,1,32),(9410,1,39),(29091,1,48),(0x95561,1,50),(0x120f01,1,56),(4541,2,2),(11164,2,3),(10661,2,4),(11253,2,5),(10126,2,6),(10319,2,7),(10254,2,8),(10324,2,9),(10231,2,10),(10583,2,11),(10988,2,12),(4533,3,3),(0x258776,3,4),(10208,3,5),(10315,3,6),(11203,3,7),(10058,3,8),(11317,3,9),(9356,3,10),(11482,3,11),(10560,3,12),(0x1e99f,3,29),(0x6f58d,3,35),(0x1069d0,3,44),(0xc9937,3,52),(5028,4,4),(9871,4,5),(10519,4,6),(10527,4,7),(10630,4,8),(11173,4,9),(9927,4,10),(10721,4,11),(9584,4,12),(54904,4,17),(0x1f1b76,4,34),(0x2691ba,4,44),(0xba5b4,4,51),(5094,5,5),(10282,5,6),(10798,5,7),(10489,5,8),(9867,5,9),(10358,5,10),(10332,5,11),(10744,5,12),(5196,6,6),(10201,6,7),(10758,6,8),(10833,6,9),(10132,6,10),(10326,6,11),(10044,6,12),(5185,7,7),(10220,7,8),(9475,7,9),(10867,7,10),(10015,7,11),(11177,7,12),(0x3bba99,7,35),(4580,8,8),(10579,8,9),(10872,8,10),(10822,8,11),(10304,8,12),(4493,9,9),(12034,9,10),(8834,9,11),(9490,9,12),(4411,10,10),(11350,10,11),(10190,10,12),(4581,11,11),(10576,11,12),(0x8aed4,11,54),(5765,12,12),(0x54d12,13,35),(0x3cc7a,13,48),(0x7625b,13,51),(3765,15,33),(0x5e668,15,35),(0x1c4a3,15,55),(0x272cd,16,35),(0x340a2,17,25),(2703,17,47),(49472,24,33),(0xbf745,24,35),(0xde046,24,55),(3749,25,29),(0x101eb9,25,35),(3764,25,39),(0xca94f,25,44),(0x4e40d,25,51),(61044,26,32),(91404,26,34),(77532,29,35),(0x31045,29,48),(0x23f3b,29,55),(0x72364,30,35),(39238,32,33),(0x361d6,32,57),(0xb0a28,33,34),(0x19d0c,33,44),(0x38dc7,33,47),(0x461f0,33,52),(21678,33,56),(0x8f784,34,45),(0x550fc,34,46),(0x3b8ff,34,53),(0x29499b,34,55),(0xc455e,34,57),(11423,35,41),(0xd4e3f,35,45),(41950,35,52),(0xd88ca,35,53),(0x31557,36,44),(0x868eb,44,45),(0x115008,44,46),(0x24e6e,44,48),(0xbfa30,44,53),(0x16b20c,44,55),(0x787c7,47,48),(0xdac5a,47,51),(0x6e3c6,47,55),(0xbe1f6,47,57),(0x6eb5c,48,52),(0xd02c6,50,55),(0x30561,55,56),(0x38aea,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(497,![13,-6,-40,12,-9,12,-1,7,12,-11,-5,1,-11]),(85480,![2,0,1,-1,3,1,-4,-1,1,-1,0,1,0]),(380,![2,-13,7,21,12,-7,9,-14,-7,-40,40,-29,-7]),(0x2a1fb,![1,0,-1,1,0,-2,1,0,-2,-1,2,4,2]),(252,![20,31,-16,-13,21,-13,17,-22,-13,25,14,-1,-40]),(47293,![1,-3,-4,0,-4,1,4,1,1,0,0,-2,-3]),(1350,![9,-6,40,-39,-28,-22,6,21,-4,6,-10,13,-14]),(0x282cf,![0,0,1,3,-2,-2,0,1,-2,-2,4,2,0]),(1646,![18,22,-17,-15,13,2,16,-11,-40,23,13,19,-17])]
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
theorem conclusion : AffineWireTree.Solves t10426 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10426

namespace W113Vega13.C00.N10427
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10427
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10427.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3d402,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,72356,0x1000210101100,[.raw 2 0x1ff775f 22 0x13702012a01290128012701261421461d141a01af11]⟩,⟨2,0x23465,0x1000120101100,[.raw 2 0x1fdf75f 10 0x137020132020b020406]⟩,⟨2,0x242f9,0x11021000011,[.raw 2 0x3d7dff5 8 0x132020135020404]⟩,⟨2,0x1f4b6,0x111021000011,[.raw 2 0x357dff5 10 0x132020b040137020404]⟩,⟨2,55249,0x1110010201111,[.raw 2 0x15f7f55 23 0x5380535052e052d052c14230421021304100f13013902]⟩,⟨2,63722,0x1110210001111,[.raw 2 0x15f7f55 31 0xa3837360182350530462c022914243421021d02130410040d018c19013902]⟩,⟨2,18853,0x1112010001111,[.raw 2 0x15f7f55 10 0x12c020b020206013902]⟩,⟨2,19208,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013402]⟩,⟨2,78726,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020b04012d02]⟩,⟨2,20119,0x111021010011,[.raw 2 0x357ddf5 10 0x132020b020406013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10427.length) := [(5064,0,0),(10372,0,1),(10935,0,2),(10452,0,3),(10043,0,4),(10232,0,5),(10835,0,6),(10769,0,7),(10198,0,8),(10821,0,9),(10624,0,10),(10637,0,11),(10389,0,12),(5123,1,1),(0x335b9f,1,2),(11026,1,3),(10598,1,4),(10721,1,5),(10093,1,6),(10453,1,7),(10255,1,8),(10423,1,9),(11006,1,10),(10580,1,11),(10216,1,12),(0x1f5d9,1,16),(0x37edd,1,17),(0x2b36e,1,24),(0xc15d8,1,34),(0x19dea,1,48),(0x99db8,1,53),(0xf0742,1,54),(0xcc4a5,1,56),(5999,2,2),(9994,2,3),(11804,2,4),(10633,2,5),(8265,2,6),(9765,2,7),(10289,2,8),(10395,2,9),(11552,2,10),(10864,2,11),(10989,2,12),(5254,3,3),(10669,3,4),(9731,3,5),(12132,3,6),(10258,3,7),(11267,3,8),(10780,3,9),(9107,3,10),(9997,3,11),(11554,3,12),(35529,3,13),(0x4a2a34,3,35),(0x2218bc,3,44),(5654,4,4),(9578,4,5),(10490,4,6),(10145,4,7),(10391,4,8),(11127,4,9),(10531,4,10),(10778,4,11),(11819,4,12),(0x7cc8bc,4,35),(0x1fdced,4,44),(79323,4,51),(5122,5,5),(11473,5,6),(11003,5,7),(10601,5,8),(10734,5,9),(9880,5,10),(10326,5,11),(10306,5,12),(5226,6,6),(10561,6,7),(10407,6,8),(9726,6,9),(10791,6,10),(10564,6,11),(9637,6,12),(5276,7,7),(10712,7,8),(10140,7,9),(10396,7,10),(10061,7,11),(9654,7,12),(0x2a3337,7,35),(5016,8,8),(10558,8,9),(10946,8,10),(10924,8,11),(10407,8,12),(5100,9,9),(10803,9,10),(10594,9,11),(10612,9,12),(4836,10,10),(10309,10,11),(11308,10,12),(4755,11,11),(10271,11,12),(0x1b236b,11,13),(0x227529,11,46),(5435,12,12),(0x42a84,12,33),(97071,12,48),(46479,13,33),(0x1d9543,13,35),(0xd6566,13,44),(0xde8cb,13,51),(0x29643,15,33),(0x83854,15,55),(37663,16,26),(0x2a979,16,33),(0x42a96,16,55),(0x246c4,17,25),(28132,17,36),(0x1ccdc,17,46),(5977,18,57),(23612,19,57),(16502,25,35),(0x64018,25,44),(0x2f883,26,34),(0x26385,32,55),(0x34cca,33,34),(31281,33,56),(72814,34,46),(0x13f16e,34,53),(0x59d648,35,35),(0x2c0e38,35,36),(0x3b5b7a,35,44),(0xb0f71,35,47),(0x23003e,35,53),(0x2f6c5,35,55),(0x25542e,35,57),(0x1d3a31,36,44),(0x38e40,37,55),(1556,40,55),(5933,41,55),(0x6dc56,44,45),(0x17ae5c,44,46),(0x486cd,44,53),(0x29a2e4,44,55),(0x5ecb7,44,57),(0x166a57,46,51),(62716,46,56),(0x35ecc,47,48),(0x44c5f,47,51),(0x68b4c,48,52),(0x61bfb,48,53),(0x5b958,48,54),(0x2782b,50,55),(0x7d4e3,51,57),(28108,53,53),(0x54f43,53,54),(0x5b1e4,55,55),(0xa1ee5,55,56),(0xc6d6c,55,57),(0x41c88,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(452,![19,-8,-40,14,-13,9,12,6,4,-14,-11,0,-8]),(378,![39,9,-4,-24,29,12,-40,-18,19,-23,-10,4,20]),(752,![7,1,8,-40,-31,14,-10,18,-5,-6,2,4,-28]),(15406,![1,0,4,-2,3,-1,-4,-2,0,0,1,1,2]),(348,![14,2,39,-20,29,-7,-40,-17,2,0,10,7,24]),(457,![5,-17,-23,40,14,23,-35,-6,-15,-14,36,10,-21]),(1330,![5,-1,-2,-2,14,1,1,-19,16,-1,-1,-40,-17])]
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
theorem conclusion : AffineWireTree.Solves t10427 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10427

namespace W113Vega13.C00.N10428
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10428
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10428.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,45502,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1370204040132020b04]⟩,⟨2,0x268a3,0x1000210101100,[.raw 2 0x1ff775f 22 0x13702012a01290128012701261421461d141a01af11]⟩,⟨2,5096,0x1000120101100,[.raw 2 0x1fdf75f 10 0x137020132020b020406]⟩,⟨2,0x1fb9a,0x11021000011,[.raw 2 0x3d7dff5 8 0x132020135020404]⟩,⟨2,0x2b179,0x111021000011,[.raw 2 0x357dff5 10 0x132020b040137020404]⟩,⟨2,0x4c6b8,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,40741,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013402]⟩,⟨2,33325,0x110010201111,[.raw 2 0x35f7f55 27 0x5380a350a30142e052d142c0a231e22042106200a0b1e17013402]⟩,⟨2,52809,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020134020304]⟩,⟨2,45203,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020b04012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10428.length) := [(1694,0,0),(3876,0,1),(3545,0,2),(2925,0,3),(3527,0,4),(3008,0,5),(3397,0,6),(3017,0,7),(3108,0,8),(3126,0,9),(3476,0,10),(4147,0,11),(2523,0,12),(1510,1,1),(1753,1,2),(3733,1,3),(5377,1,4),(3492,1,5),(3425,1,6),(1341,1,7),(3416,1,8),(3058,1,9),(4320,1,10),(3229,1,11),(2455,1,12),(2334,2,2),(3444,2,3),(3147,2,4),(4022,2,5),(1325,2,6),(3634,2,7),(3872,2,8),(1020,2,9),(4349,2,10),(3175,2,11),(3022,2,12),(2104,3,3),(3639,3,4),(2808,3,5),(2961,3,6),(3434,3,7),(2808,3,8),(3894,3,9),(2941,3,10),(2911,3,11),(4340,3,12),(1996,4,4),(2217,4,5),(4204,4,6),(3166,4,7),(2179,4,8),(3733,4,9),(2885,4,10),(4884,4,11),(2521,4,12),(0x2a6de4,4,34),(0x22c771,4,44),(0xe66d8,4,51),(0x1f753,4,56),(1574,5,5),(3238,5,6),(4093,5,7),(3165,5,8),(3225,5,9),(2797,5,10),(3545,5,11),(3258,5,12),(2238,6,6),(1801,6,7),(3321,6,8),(4408,6,9),(3270,6,10),(2945,6,11),(2797,6,12),(1549,7,7),(4122,7,8),(2537,7,9),(3967,7,10),(1728,7,11),(4122,7,12),(1579,8,8),(3134,8,9),(2718,8,10),(3496,8,11),(3190,8,12),(2258,9,9),(2780,9,10),(2005,9,11),(4009,9,12),(1521,10,10),(4593,10,11),(2524,10,12),(2186,11,11),(1339,11,12),(0xdd9ec,11,13),(0xb4373,11,47),(0x22bae,11,55),(2781,12,12),(0x2203b,12,32),(0x2f658d,12,34),(0x29709,13,17),(0x20553c,13,35),(0xc1e4d,13,44),(0xe9730,13,51),(14410,14,48),(0x85a1d,15,55),(0x2c506,17,25),(4442,17,46),(98219,17,54),(0x9a27f,24,35),(0x38d94,24,44),(0x2424c,24,51),(0x9aeda,24,55),(0x44cd6,24,56),(0x1cff0,25,34),(0x2595b,25,44),(89250,26,32),(0xa2221,26,34),(898,26,39),(13934,29,56),(0x12cac8,32,35),(0x46262,32,36),(0x1dd43,32,44),(0x29e4b,32,55),(0x46d86,32,56),(0x3616f,33,34),(61306,33,47),(13494,33,54),(0xcc302,34,45),(0x614f0,35,35),(34783,35,38),(0x23b0f2,35,44),(0x12fb00,35,45),(0x14eda0,35,46),(0x183333,35,50),(0x15682a,35,53),(0x26a3ba,35,55),(0x26b928,35,56),(0x1520c9,44,45),(0x271f02,44,46),(0x560de,44,50),(0x3893d1,44,55),(0x14ae60,44,56),(0x5125b,45,56),(0x4fd8b,46,53),(54077,47,49),(0x10f220,47,51),(0x2ff8e,47,53),(0x6aa36,48,48),(0x59837,48,50),(37998,48,51),(0x10afa7,48,52),(0x22c1f,48,54),(0x2e53a,48,55),(0x2d787,49,56),(42112,50,51),(0x3cd7c,50,55),(55542,51,54),(0x1d943,52,56),(54512,53,54),(46740,53,55),(0x62e9a,54,55),(62568,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(5385,![2,-4,-4,0,-3,1,2,1,1,0,-1,-1,-3]),(1114,![7,3,40,-31,-25,5,-10,18,5,-34,7,36,-37]),(30,![15,33,-26,-7,34,-10,30,-32,-10,9,7,34,-40]),(853,![5,13,40,22,32,-8,-37,-4,-8,-21,19,19,2]),(11296,![0,4,4,-2,-4,-2,1,4,-2,0,-2,4,-1]),(642,![4,-40,-36,19,39,18,-14,-40,18,-3,25,-39,13]),(129,![0,6,25,7,-3,-5,20,-4,-5,-14,-2,-40,-8]),(716,![12,-13,-40,3,-23,7,28,16,-3,-15,-11,-6,-11]),(34924,![1,-1,4,-2,-1,-2,3,-1,0,-1,1,-4,-1])]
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
theorem conclusion : AffineWireTree.Solves t10428 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10428

namespace W113Vega13.C00.N10429
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10429
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10429.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x229e5,0x1100120111100,[.raw 2 0x17df55f 8 0x135020404013202]⟩,⟨2,75176,0x1001210111000,[.raw 2 0x1f7757f 30 0x4b360f3514341432462c01291e243222041d38180c0d0191170133020b04]⟩,⟨2,0x30b01,0x11021000011,[.raw 2 0x3d7dff5 8 0x132020135020404]⟩,⟨2,0x1ea08,0x11012000011,[.raw 2 0x3d77ff5 10 0x132020136020c020206]⟩,⟨2,0x1ec4c,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020136020204]⟩,⟨2,0x1c3da,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x1aba1,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020b04012d02]⟩,⟨2,6440,0x1100120101100,[.raw 2 0x17df75f 8 0x135020132020404]⟩,⟨2,93807,0x110101211000,[.raw 2 0x35ddd7f 21 0xf36052c0a2b0a220620021d020f140f0130020c04]⟩,⟨2,6732,0x1100210101100,[.raw 2 0x17f775f 17 0x135020533052c0220041d021902180a0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10429.length) := [(2265,0,0),(4212,0,1),(4060,0,2),(4163,0,3),(4130,0,4),(4340,0,5),(4283,0,6),(4813,0,7),(4635,0,8),(4456,0,9),(4099,0,10),(4524,0,11),(4269,0,12),(2334,1,1),(10571,1,2),(4725,1,3),(4626,1,4),(4492,1,5),(4654,1,6),(3865,1,7),(4005,1,8),(4419,1,9),(4585,1,10),(4045,1,11),(4592,1,12),(3861,1,14),(0x3acc7,1,17),(0x2385a,1,24),(69896,1,32),(0x55308,1,33),(0x592ff,1,45),(0x413e8,1,53),(2534,2,2),(4877,2,3),(4899,2,4),(4530,2,5),(4425,2,6),(3573,2,7),(4004,2,8),(4198,2,9),(4998,2,10),(4196,2,11),(4663,2,12),(0x15da88,2,54),(2397,3,3),(4800,3,4),(4497,3,5),(4644,3,6),(3642,3,7),(3953,3,8),(4351,3,9),(4781,3,10),(4069,3,11),(4610,3,12),(2442,4,4),(4504,4,5),(4370,4,6),(3736,4,7),(4094,4,8),(4182,4,9),(4903,4,10),(0x597da1,4,11),(0x6f3b1e,4,12),(0x181cfe,4,35),(0x5eed5,4,51),(0x101563,4,54),(2201,5,5),(4483,5,6),(4160,5,7),(4256,5,8),(4368,5,9),(4497,5,10),(4287,5,11),(4428,5,12),(2551,6,6),(4007,6,7),(3993,6,8),(4678,6,9),(4134,6,10),(3767,6,11),(4501,6,12),(2791,7,7),(5097,7,8),(4483,7,9),(3784,7,10),(4962,7,11),(3950,7,12),(2456,8,8),(4314,8,9),(4161,8,10),(4920,8,11),(4122,8,12),(2301,9,9),(4083,9,10),(4152,9,11),(4348,9,12),(2569,10,10),(4479,10,11),(4654,10,12),(0x2bacc6,10,54),(2544,11,11),(4214,11,12),(0x3faaa,11,24),(0xc1ca1,11,47),(2256,12,12),(0x4a079,12,24),(0x84bb4,12,29),(0xe1d24,12,34),(0xc3304,12,44),(0x67020,13,51),(69235,13,54),(0x703a6,15,44),(0x3cd5d,15,51),(0x36da9,17,36),(50057,19,24),(0x11b44e,24,34),(0xa4b3b,24,44),(0x5c464,24,48),(0x28ef8,24,54),(0x55913,25,35),(0xbdf60,25,44),(2177,25,50),(0x5620b,25,52),(0x1b4bd,26,29),(13233,26,32),(0xcacb0,26,34),(7119,29,36),(0x4e4df,29,46),(75237,29,53),(0xd0b62,29,54),(0x16f2bf,32,36),(0x1b046,32,51),(0x50743,32,54),(0x42dd4,33,34),(0x396d8f,34,36),(0x232e1e,34,46),(0x66be9,34,54),(0x2418d1,35,35),(0x2e139b,35,44),(0xacdbb,35,45),(0x98f78,35,46),(0x1181fb,35,51),(0x217940,35,54),(2241,36,39),(0x314c21,36,44),(0x3d6a7,36,52),(1476,39,46),(0x60cbc,43,44),(0x1195bf,44,44),(0x4fc4a,44,45),(0x23227e,44,46),(0x130395,44,54),(0x8c0d8,45,54),(0x1d92e,46,47),(0x5766b,46,48),(0x6814f,46,51),(0x7e378,47,48),(0x18a7f,47,53),(0x1cbce,48,50),(0x91bd9,48,52),(29412,48,54),(0x5f0b3,50,50),(0x65782,50,51),(0xff9fe,51,51),(0x2d134,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(97677,![3,2,2,1,2,-1,-2,-3,2,3,-4,2,0]),(13946,![1,-2,-3,-2,-2,-1,-1,4,2,0,-2,2,-1]),(485,![14,-18,-27,-24,-22,-7,-13,40,24,3,-21,19,-14]),(1156,![4,7,-15,0,-16,1,40,-1,-12,23,-33,-32,-3])]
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
theorem conclusion : AffineWireTree.Solves t10429 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10429

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve10429 : AffineWireTree.Solves t10429 goal := N10429.conclusion
theorem solve10428 : AffineWireTree.Solves t10428 goal := N10428.conclusion
theorem solve10427 : AffineWireTree.Solves t10427 goal := N10427.conclusion
theorem solve10426 : AffineWireTree.Solves t10426 goal := N10426.conclusion
theorem solve10425 : AffineWireTree.Solves t10425 goal := AffineWireTree.combine t10425 l10425 goal solve10426 solve10427
theorem solve10424 : AffineWireTree.Solves t10424 goal := AffineWireTree.combine t10424 l10424 goal solve10425 solve10428
theorem solve10423 : AffineWireTree.Solves t10423 goal := N10423.conclusion
theorem solve10422 : AffineWireTree.Solves t10422 goal := N10422.conclusion
theorem solve10421 : AffineWireTree.Solves t10421 goal := N10421.conclusion
theorem solve10420 : AffineWireTree.Solves t10420 goal := AffineWireTree.combine t10420 l10420 goal solve10421 solve10422
theorem solve10419 : AffineWireTree.Solves t10419 goal := N10419.conclusion
theorem solve10418 : AffineWireTree.Solves t10418 goal := AffineWireTree.combine t10418 l10418 goal solve10419 solve10420
theorem solve10417 : AffineWireTree.Solves t10417 goal := AffineWireTree.combine t10417 l10417 goal solve10418 solve10423
theorem solve10416 : AffineWireTree.Solves t10416 goal := AffineWireTree.combine t10416 l10416 goal solve10417 solve10424
theorem solve10415 : AffineWireTree.Solves t10415 goal := AffineWireTree.combine t10415 l10415 goal solve10416 solve10429
theorem solve10414 : AffineWireTree.Solves t10414 goal := N10414.conclusion
theorem solve10413 : AffineWireTree.Solves t10413 goal := N10413.conclusion
theorem solve10412 : AffineWireTree.Solves t10412 goal := AffineWireTree.combine t10412 l10412 goal solve10413 solve10414
theorem solve10411 : AffineWireTree.Solves t10411 goal := N10411.conclusion
theorem solve10410 : AffineWireTree.Solves t10410 goal := N10410.conclusion
theorem solve10409 : AffineWireTree.Solves t10409 goal := N10409.conclusion
theorem solve10408 : AffineWireTree.Solves t10408 goal := N10408.conclusion
theorem solve10407 : AffineWireTree.Solves t10407 goal := AffineWireTree.combine t10407 l10407 goal solve10408 solve10409
theorem solve10406 : AffineWireTree.Solves t10406 goal := N10406.conclusion
theorem solve10405 : AffineWireTree.Solves t10405 goal := AffineWireTree.combine t10405 l10405 goal solve10406 solve10407
theorem solve10404 : AffineWireTree.Solves t10404 goal := AffineWireTree.combine t10404 l10404 goal solve10405 solve10410
theorem solve10403 : AffineWireTree.Solves t10403 goal := AffineWireTree.combine t10403 l10403 goal solve10404 solve10411
theorem solve10402 : AffineWireTree.Solves t10402 goal := N10402.conclusion
theorem solve10401 : AffineWireTree.Solves t10401 goal := AffineWireTree.combine t10401 l10401 goal solve10402 solve10403
theorem solve10400 : AffineWireTree.Solves t10400 goal := N10400.conclusion
theorem solve10399 : AffineWireTree.Solves t10399 goal := AffineWireTree.combine t10399 l10399 goal solve10400 solve10401
theorem solve10398 : AffineWireTree.Solves t10398 goal := AffineWireTree.combine t10398 l10398 goal solve10399 solve10412
theorem solve10397 : AffineWireTree.Solves t10397 goal := N10397.conclusion
theorem solve10396 : AffineWireTree.Solves t10396 goal := N10396.conclusion
theorem solve10395 : AffineWireTree.Solves t10395 goal := AffineWireTree.combine t10395 l10395 goal solve10396 solve10397
theorem solve10394 : AffineWireTree.Solves t10394 goal := N10394.conclusion
theorem solve10393 : AffineWireTree.Solves t10393 goal := N10393.conclusion
theorem solve10392 : AffineWireTree.Solves t10392 goal := N10392.conclusion
theorem solve10391 : AffineWireTree.Solves t10391 goal := N10391.conclusion
theorem solve10390 : AffineWireTree.Solves t10390 goal := AffineWireTree.combine t10390 l10390 goal solve10391 solve10392
theorem solve10389 : AffineWireTree.Solves t10389 goal := AffineWireTree.combine t10389 l10389 goal solve10390 solve10393
theorem solve10388 : AffineWireTree.Solves t10388 goal := N10388.conclusion
theorem solve10387 : AffineWireTree.Solves t10387 goal := AffineWireTree.combine t10387 l10387 goal solve10388 solve10389
theorem solve10386 : AffineWireTree.Solves t10386 goal := AffineWireTree.combine t10386 l10386 goal solve10387 solve10394
theorem solve10385 : AffineWireTree.Solves t10385 goal := N10385.conclusion
theorem solve10384 : AffineWireTree.Solves t10384 goal := AffineWireTree.combine t10384 l10384 goal solve10385 solve10386
theorem solve10383 : AffineWireTree.Solves t10383 goal := N10383.conclusion
theorem solve10382 : AffineWireTree.Solves t10382 goal := N10382.conclusion
theorem solve10381 : AffineWireTree.Solves t10381 goal := AffineWireTree.combine t10381 l10381 goal solve10382 solve10383
theorem solve10380 : AffineWireTree.Solves t10380 goal := AffineWireTree.combine t10380 l10380 goal solve10381 solve10384
theorem solve10379 : AffineWireTree.Solves t10379 goal := N10379.conclusion
theorem solve10378 : AffineWireTree.Solves t10378 goal := N10378.conclusion
theorem solve10377 : AffineWireTree.Solves t10377 goal := AffineWireTree.combine t10377 l10377 goal solve10378 solve10379
theorem solve10376 : AffineWireTree.Solves t10376 goal := N10376.conclusion
theorem solve10375 : AffineWireTree.Solves t10375 goal := N10375.conclusion
theorem solve10374 : AffineWireTree.Solves t10374 goal := AffineWireTree.combine t10374 l10374 goal solve10375 solve10376
theorem solve10373 : AffineWireTree.Solves t10373 goal := AffineWireTree.combine t10373 l10373 goal solve10374 solve10377
theorem solve10372 : AffineWireTree.Solves t10372 goal := AffineWireTree.combine t10372 l10372 goal solve10373 solve10380
theorem solve10371 : AffineWireTree.Solves t10371 goal := AffineWireTree.combine t10371 l10371 goal solve10372 solve10395
theorem solve10370 : AffineWireTree.Solves t10370 goal := AffineWireTree.combine t10370 l10370 goal solve10371 solve10398
theorem solve10369 : AffineWireTree.Solves t10369 goal := N10369.conclusion
theorem solve10368 : AffineWireTree.Solves t10368 goal := N10368.conclusion
theorem solve10367 : AffineWireTree.Solves t10367 goal := N10367.conclusion
theorem solve10366 : AffineWireTree.Solves t10366 goal := N10366.conclusion
theorem solve10365 : AffineWireTree.Solves t10365 goal := N10365.conclusion
theorem solve10364 : AffineWireTree.Solves t10364 goal := AffineWireTree.combine t10364 l10364 goal solve10365 solve10366
theorem solve10363 : AffineWireTree.Solves t10363 goal := N10363.conclusion
theorem solve10362 : AffineWireTree.Solves t10362 goal := N10362.conclusion
theorem solve10361 : AffineWireTree.Solves t10361 goal := N10361.conclusion
theorem solve10360 : AffineWireTree.Solves t10360 goal := N10360.conclusion
theorem solve10359 : AffineWireTree.Solves t10359 goal := N10359.conclusion
theorem solve10358 : AffineWireTree.Solves t10358 goal := AffineWireTree.combine t10358 l10358 goal solve10359 solve10360
theorem solve10357 : AffineWireTree.Solves t10357 goal := AffineWireTree.combine t10357 l10357 goal solve10358 solve10361
theorem solve10356 : AffineWireTree.Solves t10356 goal := AffineWireTree.combine t10356 l10356 goal solve10357 solve10362
theorem solve10355 : AffineWireTree.Solves t10355 goal := AffineWireTree.combine t10355 l10355 goal solve10356 solve10363
theorem solve10354 : AffineWireTree.Solves t10354 goal := AffineWireTree.combine t10354 l10354 goal solve10355 solve10364
theorem solve10353 : AffineWireTree.Solves t10353 goal := AffineWireTree.combine t10353 l10353 goal solve10354 solve10367
theorem solve10352 : AffineWireTree.Solves t10352 goal := AffineWireTree.combine t10352 l10352 goal solve10353 solve10368
theorem solve10351 : AffineWireTree.Solves t10351 goal := AffineWireTree.combine t10351 l10351 goal solve10352 solve10369
theorem solve10350 : AffineWireTree.Solves t10350 goal := N10350.conclusion
theorem solve10349 : AffineWireTree.Solves t10349 goal := N10349.conclusion
theorem solve10348 : AffineWireTree.Solves t10348 goal := AffineWireTree.combine t10348 l10348 goal solve10349 solve10350
theorem solve10347 : AffineWireTree.Solves t10347 goal := AffineWireTree.combine t10347 l10347 goal solve10348 solve10351
theorem solve10346 : AffineWireTree.Solves t10346 goal := N10346.conclusion
theorem solve10345 : AffineWireTree.Solves t10345 goal := N10345.conclusion
theorem solve10344 : AffineWireTree.Solves t10344 goal := N10344.conclusion
theorem solve10343 : AffineWireTree.Solves t10343 goal := AffineWireTree.combine t10343 l10343 goal solve10344 solve10345
theorem solve10342 : AffineWireTree.Solves t10342 goal := N10342.conclusion
theorem solve10341 : AffineWireTree.Solves t10341 goal := N10341.conclusion
theorem solve10340 : AffineWireTree.Solves t10340 goal := N10340.conclusion
theorem solve10339 : AffineWireTree.Solves t10339 goal := AffineWireTree.combine t10339 l10339 goal solve10340 solve10341
theorem solve10338 : AffineWireTree.Solves t10338 goal := N10338.conclusion
theorem solve10337 : AffineWireTree.Solves t10337 goal := AffineWireTree.combine t10337 l10337 goal solve10338 solve10339
theorem solve10336 : AffineWireTree.Solves t10336 goal := AffineWireTree.combine t10336 l10336 goal solve10337 solve10342
theorem solve10335 : AffineWireTree.Solves t10335 goal := N10335.conclusion
theorem solve10334 : AffineWireTree.Solves t10334 goal := AffineWireTree.combine t10334 l10334 goal solve10335 solve10336
theorem solve10333 : AffineWireTree.Solves t10333 goal := AffineWireTree.combine t10333 l10333 goal solve10334 solve10343
theorem solve10332 : AffineWireTree.Solves t10332 goal := N10332.conclusion
theorem solve10331 : AffineWireTree.Solves t10331 goal := N10331.conclusion
theorem solve10330 : AffineWireTree.Solves t10330 goal := N10330.conclusion
theorem solve10329 : AffineWireTree.Solves t10329 goal := N10329.conclusion
theorem solve10328 : AffineWireTree.Solves t10328 goal := AffineWireTree.combine t10328 l10328 goal solve10329 solve10330
theorem solve10327 : AffineWireTree.Solves t10327 goal := AffineWireTree.combine t10327 l10327 goal solve10328 solve10331
theorem solve10326 : AffineWireTree.Solves t10326 goal := AffineWireTree.combine t10326 l10326 goal solve10327 solve10332
theorem solve10325 : AffineWireTree.Solves t10325 goal := N10325.conclusion
theorem solve10324 : AffineWireTree.Solves t10324 goal := AffineWireTree.combine t10324 l10324 goal solve10325 solve10326
theorem solve10323 : AffineWireTree.Solves t10323 goal := AffineWireTree.combine t10323 l10323 goal solve10324 solve10333
theorem solve10322 : AffineWireTree.Solves t10322 goal := AffineWireTree.combine t10322 l10322 goal solve10323 solve10346
theorem solve10321 : AffineWireTree.Solves t10321 goal := AffineWireTree.combine t10321 l10321 goal solve10322 solve10347
theorem solve10320 : AffineWireTree.Solves t10320 goal := AffineWireTree.combine t10320 l10320 goal solve10321 solve10370
theorem solve10319 : AffineWireTree.Solves t10319 goal := N10319.conclusion
theorem solve10318 : AffineWireTree.Solves t10318 goal := N10318.conclusion
theorem solve10317 : AffineWireTree.Solves t10317 goal := AffineWireTree.combine t10317 l10317 goal solve10318 solve10319
theorem solve10316 : AffineWireTree.Solves t10316 goal := N10316.conclusion
theorem solve10315 : AffineWireTree.Solves t10315 goal := N10315.conclusion
theorem solve10314 : AffineWireTree.Solves t10314 goal := N10314.conclusion
theorem solve10313 : AffineWireTree.Solves t10313 goal := N10313.conclusion
theorem solve10312 : AffineWireTree.Solves t10312 goal := N10312.conclusion
theorem solve10311 : AffineWireTree.Solves t10311 goal := AffineWireTree.combine t10311 l10311 goal solve10312 solve10313
theorem solve10310 : AffineWireTree.Solves t10310 goal := N10310.conclusion
theorem solve10309 : AffineWireTree.Solves t10309 goal := AffineWireTree.combine t10309 l10309 goal solve10310 solve10311
theorem solve10308 : AffineWireTree.Solves t10308 goal := N10308.conclusion
theorem solve10307 : AffineWireTree.Solves t10307 goal := AffineWireTree.combine t10307 l10307 goal solve10308 solve10309
theorem solve10306 : AffineWireTree.Solves t10306 goal := N10306.conclusion
theorem solve10305 : AffineWireTree.Solves t10305 goal := AffineWireTree.combine t10305 l10305 goal solve10306 solve10307
theorem solve10304 : AffineWireTree.Solves t10304 goal := AffineWireTree.combine t10304 l10304 goal solve10305 solve10314
theorem solve10303 : AffineWireTree.Solves t10303 goal := AffineWireTree.combine t10303 l10303 goal solve10304 solve10315
theorem solve10302 : AffineWireTree.Solves t10302 goal := AffineWireTree.combine t10302 l10302 goal solve10303 solve10316
theorem solve10301 : AffineWireTree.Solves t10301 goal := AffineWireTree.combine t10301 l10301 goal solve10302 solve10317
theorem solve10300 : AffineWireTree.Solves t10300 goal := AffineWireTree.combine t10300 l10300 goal solve10301 solve10320
theorem solve10299 : AffineWireTree.Solves t10299 goal := AffineWireTree.combine t10299 l10299 goal solve10300 solve10415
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
    have v10157 : Valid t10157 x := by
      refine push_valid 38 t10047 ⟨negLinear l10047, true⟩ x v10047 ?_
      change 0 < evalLinear (negLinear l10047) x
      rw [evalLinear_neg, e10047]
      exact neg_pos.mpr (hneg 6840 (by decide))
    have e10157 : evalLinear l10157 x = signedMass w 3215 := eval_mask w 3215 l10157 (by decide +kernel)
    have v10299 : Valid t10299 x := by
      refine push_valid 38 t10157 ⟨negLinear l10157, true⟩ x v10157 ?_
      change 0 < evalLinear (negLinear l10157) x
      rw [evalLinear_neg, e10157]
      exact neg_pos.mpr (hneg 3215 (by decide))
    exact solve10299 x (fun j => hw.nonneg _) (weights_mass w hw) v10299
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1.H3 := W113Vega13.PhysicalCase.solution
