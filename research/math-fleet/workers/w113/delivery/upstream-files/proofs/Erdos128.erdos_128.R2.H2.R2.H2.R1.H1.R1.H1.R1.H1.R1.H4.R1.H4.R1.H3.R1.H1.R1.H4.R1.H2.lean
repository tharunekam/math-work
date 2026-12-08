import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1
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
def t13701 := AffineClosure.negative t12107 l12107
def l13701 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t13775 := AffineClosure.negative t13701 l13701
def l13775 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t13791 := AffineClosure.negative t13775 l13775
def l13791 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t13792 := AffineClosure.positive t13791 l13791
def l13792 : Linear 13 := ![1,-1,1,1,1,-1,-1,1,1,-1,-1,1,1]
def t13793 := AffineClosure.positive t13792 l13792
def l13793 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t13794 := AffineClosure.positive t13793 l13793
def l13794 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t13795 := AffineClosure.positive t13794 l13794
def l13795 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t13796 := AffineClosure.positive t13795 l13795
def t13797 := AffineClosure.negative t13795 l13795
def l13797 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t13798 := AffineClosure.positive t13797 l13797
def t13799 := AffineClosure.negative t13797 l13797
def t13800 := AffineClosure.negative t13794 l13794
def l13800 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t13801 := AffineClosure.positive t13800 l13800
def l13801 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t13802 := AffineClosure.positive t13801 l13801
def t13803 := AffineClosure.negative t13801 l13801
def t13804 := AffineClosure.negative t13800 l13800
def t13805 := AffineClosure.negative t13793 l13793
def l13805 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t13806 := AffineClosure.positive t13805 l13805
def l13806 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t13807 := AffineClosure.positive t13806 l13806
def l13807 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t13808 := AffineClosure.positive t13807 l13807
def t13809 := AffineClosure.negative t13807 l13807
def l13809 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t13810 := AffineClosure.positive t13809 l13809
def t13811 := AffineClosure.negative t13809 l13809
def l13811 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t13812 := AffineClosure.positive t13811 l13811
def t13813 := AffineClosure.negative t13811 l13811
def t13814 := AffineClosure.negative t13806 l13806
def l13814 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,1]
def t13815 := AffineClosure.positive t13814 l13814
def l13815 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t13816 := AffineClosure.positive t13815 l13815
def l13816 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t13817 := AffineClosure.positive t13816 l13816
def t13818 := AffineClosure.negative t13816 l13816
def l13818 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t13819 := AffineClosure.positive t13818 l13818
def t13820 := AffineClosure.negative t13818 l13818
def t13821 := AffineClosure.negative t13815 l13815
def l13821 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t13822 := AffineClosure.positive t13821 l13821
def t13823 := AffineClosure.negative t13821 l13821
def t13824 := AffineClosure.negative t13814 l13814
def l13824 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,1]
def t13825 := AffineClosure.positive t13824 l13824
def l13825 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t13826 := AffineClosure.positive t13825 l13825
def t13827 := AffineClosure.negative t13825 l13825
def t13828 := AffineClosure.negative t13824 l13824
def t13829 := AffineClosure.negative t13805 l13805
def l13829 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t13830 := AffineClosure.positive t13829 l13829
def l13830 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t13831 := AffineClosure.positive t13830 l13830
def t13832 := AffineClosure.negative t13830 l13830
def l13832 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t13833 := AffineClosure.positive t13832 l13832
def t13834 := AffineClosure.negative t13832 l13832
def l13834 : Linear 13 := ![1,1,-1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t13835 := AffineClosure.positive t13834 l13834
def t13836 := AffineClosure.negative t13834 l13834
def t13837 := AffineClosure.negative t13829 l13829
def l13837 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t13838 := AffineClosure.positive t13837 l13837
def l13838 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,1,-1,-1,-1]
def t13839 := AffineClosure.positive t13838 l13838
def t13840 := AffineClosure.negative t13838 l13838
def l13840 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t13841 := AffineClosure.positive t13840 l13840
def l13841 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t13842 := AffineClosure.positive t13841 l13841
def t13843 := AffineClosure.negative t13841 l13841
def t13844 := AffineClosure.negative t13840 l13840
def t13845 := AffineClosure.negative t13837 l13837
def l13845 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t13846 := AffineClosure.positive t13845 l13845
def t13847 := AffineClosure.negative t13845 l13845
def l13847 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,1,-1]
def t13848 := AffineClosure.positive t13847 l13847
def t13849 := AffineClosure.negative t13847 l13847
def t13850 := AffineClosure.negative t13792 l13792
def l13850 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t13851 := AffineClosure.positive t13850 l13850
def l13851 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t13852 := AffineClosure.positive t13851 l13851
def l13852 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t13853 := AffineClosure.positive t13852 l13852
def t13854 := AffineClosure.negative t13852 l13852
def l13854 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t13855 := AffineClosure.positive t13854 l13854
def t13856 := AffineClosure.negative t13854 l13854
def t13857 := AffineClosure.negative t13851 l13851
def t13858 := AffineClosure.negative t13850 l13850
def l13858 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t13859 := AffineClosure.positive t13858 l13858
def t13860 := AffineClosure.negative t13858 l13858
def l13860 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t13861 := AffineClosure.positive t13860 l13860
def l13861 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,1]
def t13862 := AffineClosure.positive t13861 l13861
def t13863 := AffineClosure.negative t13861 l13861
def l13863 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t13864 := AffineClosure.positive t13863 l13863
def t13865 := AffineClosure.negative t13863 l13863
def l13865 : Linear 13 := ![1,-1,1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t13866 := AffineClosure.positive t13865 l13865
def l13866 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t13867 := AffineClosure.positive t13866 l13866
def t13868 := AffineClosure.negative t13866 l13866
def l13868 : Linear 13 := ![-1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t13869 := AffineClosure.positive t13868 l13868
def t13870 := AffineClosure.negative t13868 l13868
def l13870 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t13871 := AffineClosure.positive t13870 l13870
def l13871 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,1]
def t13872 := AffineClosure.positive t13871 l13871
def t13873 := AffineClosure.negative t13871 l13871
def t13874 := AffineClosure.negative t13870 l13870
def l13874 : Linear 13 := ![1,1,-1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t13875 := AffineClosure.positive t13874 l13874
def t13876 := AffineClosure.negative t13874 l13874
def t13877 := AffineClosure.negative t13865 l13865
def l13877 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t13878 := AffineClosure.positive t13877 l13877
def l13878 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,-1,-1]
def t13879 := AffineClosure.positive t13878 l13878
def l13879 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,-1]
def t13880 := AffineClosure.positive t13879 l13879
def t13881 := AffineClosure.negative t13879 l13879
def t13882 := AffineClosure.negative t13878 l13878
def l13882 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t13883 := AffineClosure.positive t13882 l13882
def t13884 := AffineClosure.negative t13882 l13882
def t13885 := AffineClosure.negative t13877 l13877
def t13886 := AffineClosure.negative t13860 l13860
def l13886 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t13887 := AffineClosure.positive t13886 l13886
def l13887 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t13888 := AffineClosure.positive t13887 l13887
def t13889 := AffineClosure.negative t13887 l13887
def t13890 := AffineClosure.negative t13886 l13886
end W113Vega13.C00

namespace W113Vega13.C00.N13796
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13796
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13796.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x7d1a666c09307f1882,0x120101000110,[.raw 2 0x37ddfd7 33 0x138020f350f3350325f314130502f0f2b022801962314221c1a0419160d01911b]⟩,⟨2,0x37c4500717f4757df2,0x110201000110,[.raw 2 0x35fdfd7 31 0x13802323632353233323001962f0129042864220a1a1e1928181e1702c519]⟩,⟨2,0x25b004b76c292c3254,0x120101011001,[.raw 2 0x37ddd7d 14 0x131012f012d0601340133013206]⟩,⟨2,0x5d303b98a7cfba600,0x120101011000,[.raw 2 0x37ddd7f 27 0x13102143519343232052f1e2d012a2822121d0a191c1606157317]⟩,⟨2,0x5b5826190a0c66b1ac,0x110101021000,[.raw 2 0x35ddf7f 30 0x131022d38413519345f32052f1e2d1e2c012a4622241d4c1a281901dc19]⟩,⟨2,0x17ba8594e9543d5e72,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xf1386d6c399b8c492,0x1020100111100,[.raw 2 0x1fdf55f 14 0x13401320131012f012d0a013302]⟩,⟨2,0x2f95b819a067d07a08,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0xcc4bc6523f042aed0,0x120100111100,[.raw 2 0x37df55f 10 0x1310222020206012b02]⟩,⟨2,0x15b5801c93df8963e8,0x121011000011,[.raw 2 0x3775ff5 14 0x13302013401320131012f012d0a]⟩,⟨2,0x21153f07bd7106d284,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x68c36d3871262ae3fe,0x110210001110,[.raw 2 0x35f7f57 10 0x13602012f012c012b06]⟩,⟨2,0x69388cbe363852ebe,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b0201310222020206]⟩,⟨2,0x245a6b56f094fca12,0x111011000021,[.raw 2 0x3575ffd 6 0x13302013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13796.length) := [(0x2194e1e80dbbeaf2268,3,13),(0x89f5078e7c76ec63ac,11,14),(0x8dd60a8aa0761f6cf0,11,17),(0x11f35d1cddd62f42efc,11,26),(0x258e4cb703663008f24,11,33),(0xa0cdfdb9f67c04ad3c,13,35),(0x3d31f615c251b0b0e0,14,14),(0x5c9a3e4a5ff4781850,14,19),(0x3a7fc99c41ad696dc4,14,47),(0x2437e89e59108f068c,14,56),(0xfabf1e4104999dd8b8,16,35),(0x5022f1fcf1125be2c,16,49),(0x12e80354212e0f03f6,16,50),(0x44b582b07c87c6562,16,55),(0x744499d729daee60b4,16,56),(0x328dfbf48dfb519ec,17,29),(0x25846c0f933bc4ec654,17,34),(0x150423581f191624918,18,47),(0xac5cf0538e12d68222,18,50),(0x34370d60b5801e0ed8,18,56),(0xd9491090c167f07c00,19,35),(0x50d4cb408d650dba64,19,49),(0x14b89fad60ba5deb810,21,34),(0x3db836f9d93bae1b0a,22,54),(0xa407ffb799923064e,23,53),(0x146d1212f52839f5b8,24,24),(0x2dced7e8808a6798c4,24,36),(0xb1bbaf191636ee38,24,40),(0x13fbc7995b6ab61c10,24,53),(0xe131ff042f358ac40,25,25),(0x26152dc32a299b565c,25,51),(0x10ade7824c043cd2d0c,26,34),(0x1db3ee51358afd63f0,26,35),(0x1bd0f335e11a10c3584,26,54),(0x24bde0fbf8aed8f52,28,49),(0xdf3942b3712f9a72c,29,35),(0x3e1830221192db91e6,29,44),(0x4bee716e7e941dce6e,29,45),(0x4ea6d1369ff45369b6,29,55),(0xcca64a83f7197fd5a8,30,49),(0xf79ea7a7d5fae1b2,30,54),(0x1bdb6fc025cb026c8e4,31,34),(0x3850ad43af4d6c71d8,31,36),(0x4106dd48a2df4e303c,31,49),(0x996b0575301183c3e8,31,50),(0xb044ca4d20dc6fa93c,32,34),(0xaf030fe067b00b5652,32,47),(0x1d165d4e472b775ac8,32,53),(0xdbdcf16d1b9c5028ee,33,49),(0x31338517dc0f3b0c3a,33,53),(0xf194f088fef99709e8,34,55),(0x372dc8a0d91a4794f4e,35,52),(0x31fe78ee157fca7cd,38,47),(0x10fa9884d68b032eb2,39,49),(0x9a064d6675c887ac9,39,50),(0x7541e12fcc70925d1,39,56),(0x14eb494201b6d08987,40,47),(0x1265dc221d94eb5dfc,40,48),(0x166a75815e518c828f,40,49),(0x14bda4482a5860088b,40,50),(0x118f07b6f890f87d20,41,49),(0x6e730a038de60538c,42,49),(0xe3ec27f345d8162a6,44,44),(0x10794180fb31fafc5da,44,47),(0x5327a72abf36726446,45,54),(0xab4220e70533504e79,46,46),(0x1f7b3c78b204dab073,47,53),(0x3c5f097281f1f01c36,48,48),(0xf54dbe999e2bf3d120,48,50),(0x5a23e9af7ef8f86630,48,53),(0xbe47fb6f67c425330,48,54),(0xe7a79f4aad65506a18,50,54),(0x108b98b32fb1f66981f,52,53),(0x17d52ac7c51904135d,53,53),(0x14841071ad7043fadea,54,54),(0x2ad76bf3fa3fcb5cb9,54,55),(0x10c0a00f91074d8dcf,55,56),(0x526fa931135f419fa6,56,56)]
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
theorem conclusion : AffineWireTree.Solves t13796 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13796

namespace W113Vega13.C00.N13798
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13798
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13798.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x85ba97b,0x110101000112,[.raw 2 0x35ddfd7 6 0x13902013802]⟩,⟨2,0x13dce13,0x110101002110,[.raw 2 0x35ddfd7 6 0x13702013802]⟩,⟨2,0x127dccf,0x110102001110,[.raw 2 0x35dff57 10 0x137020138012c012b06]⟩,⟨2,0x38fe4c5,0x100102111100,[.raw 2 0x37df55f 10 0x1380137012c06012b02]⟩,⟨2,0x826c071,0x120101011000,[.raw 2 0x37ddd7f 37 0x1310203c2391935193403f4321930022a0d29019622141d01961a281901c816140d07e81b]⟩,⟨2,0x75f8841,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201380137012c06]⟩,⟨2,0x734f36b,0x1001010111002,[.raw 2 0x1f7757f 6 0x13802013902]⟩,⟨2,0x2ab3f06,0x1020100111100,[.raw 2 0x1fdf55f 14 0x13901380134013201310a013302]⟩,⟨2,0x39c720a,0x120101011001,[.raw 2 0x37ddd7d 14 0x139013801310601340133013206]⟩,⟨2,0x44c67c,0x110010201110,[.raw 2 0x35f7f57 12 0x136022304012f012c012b06]⟩,⟨2,0x3350ebc,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x9aacac8,0x110210001110,[.raw 2 0x35f7f57 10 0x13602012f012c012b06]⟩,⟨2,0x1cd82b3,0x110120001110,[.raw 2 0x35dff57 10 0x136020138012c012b06]⟩,⟨2,0x15480fe,0x1001101210001,[.raw 2 0x1f5ddfd 12 0x12f012c012b060136022304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13798.length) := [(0x1bcfe,0,0),(0x379c6,0,1),(0x37605,0,2),(0x37703,0,3),(0x37638,0,4),(0x37370,0,5),(0x372d3,0,6),(0x37d47,0,7),(0x37bf7,0,8),(0x36f54,0,9),(0x37a88,0,10),(0x37265,0,11),(0x374b7,0,12),(0x1bb13,1,1),(0x37c41,1,2),(0x37249,1,3),(0x378f0,1,4),(0x376d8,1,5),(0x379cf,1,6),(0x37293,1,7),(0x37af3,1,8),(0x377e0,1,9),(0x3730a,1,10),(0x37abf,1,11),(0x3757b,1,12),(0xd16078b,1,49),(0x1ba06,2,2),(0x37b6e,2,3),(0x37379,2,4),(0x3746f,2,5),(0x378d4,2,6),(0x3799c,2,7),(0x37372,2,8),(0x37777,2,9),(0x37b9d,2,10),(0x37769,2,11),(0x37b0c,2,12),(0xb5ad7b58,2,34),(0x1bae4,3,3),(0x37c91,3,4),(0x37bea,3,5),(0x37bbd,3,6),(0x36ff2,3,7),(0x3764c,3,8),(0x37e8b,3,9),(0x36d7f,3,10),(0x37ddb,3,11),(0x37686,3,12),(0x210d5e871,3,34),(0x1be60,4,4),(0x37c74,4,5),(0x37b33,4,6),(0x371c7,4,7),(0x37120,4,8),(0x37b2b,4,9),(0x3703c,4,10),(0x37bd0,4,11),(0x3790f,4,12),(0x1bf87,5,5),(0x37b08,5,6),(0x370ab,5,7),(0x36f17,5,8),(0x37d90,5,9),(0x3717a,5,10),(0x37b9e,5,11),(0x37a1d,5,12),(0x1bd2f,6,6),(0x372fa,6,7),(0x371a1,6,8),(0x379f8,6,9),(0x37113,6,10),(0x37cab,6,11),(0x378be,6,12),(0x16889907,6,34),(0x1be7b,7,7),(0x3808c,7,8),(0x3748b,7,9),(0x37ebf,7,10),(0x37293,7,11),(0x37534,7,12),(0x1be22,8,8),(0x36ea2,8,9),(0x382cb,8,10),(0x37074,8,11),(0x3790e,8,12),(0x1be6e,9,9),(0x370fe,9,10),(0x37bcc,9,11),(0x37879,9,12),(0x1c087,10,10),(0x36de1,10,11),(0x37207,10,12),(0x1bea9,11,11),(0x376b9,11,12),(0x34b61cb,11,22),(0x30d2c354,11,26),(0x3b4f3acb,11,29),(0x281b657e,11,52),(0x2dcb37db,11,55),(0x1b964,12,12),(0x4480564,14,54),(0x7d74292,18,49),(0x149ca4a2,18,50),(0x5c76668,19,35),(0x2651d67,19,50),(0x615f26,19,57),(0x288dfb5,22,36),(0x1350b804,24,34),(0xd025220,24,55),(0x1665c58,25,34),(0x1230e211,25,49),(0x28d3b1f,25,50),(0x186559e3,26,49),(0x164dfb8e,29,36),(0x74adaa3,29,44),(0x1b751c5,29,49),(0xb6adb3,29,53),(0x21a0f601,29,55),(0x4479855,29,57),(0x18c38f1a,31,49),(0x3560867,31,50),(0x5f12daf9,34,44),(0x1691ca10,34,48),(0x42a3d4d1,34,50),(0x192b6959,34,52),(0x5eb0bcfc,34,56),(0x2ed6a,35,39),(0x2664979c,35,46),(0x118ff306,35,47),(0x2d641e9d,35,52),(0x802daa64,35,54),(0x91c96e1,36,48),(0x127f1d36,36,49),(0x7461e00a,36,50),(0xf9c55e,39,50),(0x19f53bad,43,54),(0x4b542e1d,44,47),(0x3e0f116f,44,49),(0xd57f48b,44,50),(0x7afc08c1,44,55),(0x746ab81,45,54),(0x9067d82,46,48),(0x543f276b,47,49),(0x7322ad9,47,53),(0x519855a4,49,49),(0xfaee88c,49,54),(0x1104ca07,49,56),(0x2adc7179,50,51),(0x1fb87ed,50,54),(0x4af2a072,50,55),(0x1bc87f3,52,53),(0x1a323e54,52,55),(0x7469397,52,57),(0x31b4eb99,53,55),(0x33971d0b,54,54),(0x26d94ee3,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xb8681,![0,14,32,-1,-23,-40,-4,18,24,-19,14,4,10]),(0xbbc28,![3,17,-40,25,-18,-8,1,22,-13,2,21,-20,-1]),(0x204c45,![0,12,-7,-40,-3,-1,22,0,-19,0,13,6,-24]),(0xbd41e,![1,23,-24,36,-1,-13,-9,13,-28,-7,19,16,40]),(21449,![39,0,-19,-21,-18,-33,-27,36,38,-39,40,-35,-7]),(0x1085d3,![40,-9,-15,-26,3,-10,18,-23,1,16,3,20,20]),(0x57011,![6,-40,-22,23,24,21,-25,-6,16,12,-13,-29,24]),(0x1abc3,![6,3,23,-40,3,8,7,-33,22,-17,1,-8,-5]),(0xe522f,![11,17,12,-8,-28,-40,5,21,13,-3,19,8,-9]),(0x451b5,![14,-29,28,-24,-9,8,6,-40,29,32,-6,11,-2]),(0x743f3,![17,17,-12,17,32,4,18,-26,-16,1,-40,34,13]),(0xce41b,![11,40,19,-29,-15,-30,19,-1,8,-23,10,26,-21])]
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
theorem conclusion : AffineWireTree.Solves t13798 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13798

namespace W113Vega13.C00.N13799
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13799
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13799.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1804666dc65982aa,0x1001010121000,[.raw 2 0x1f7777f 25 0x13902053505340f320a2d052c0a240a21061d021902131e15]⟩,⟨2,0x16b228dd6f325ffc,0x110102001110,[.raw 2 0x35dff57 10 0x137020138012c012b06]⟩,⟨2,0x69911510f9c8b54,0x110101002111,[.raw 2 0x35ddfd5 8 0x137020004013902]⟩,⟨2,0x7a5413b2f0ac3cdc,0x1001010112000,[.raw 2 0x1f775ff 8 0x139020137020004]⟩,⟨2,0x87b4a14e3ce5b026,0x1001102111000,[.raw 2 0x1f5f57f 14 0x1390137012f012c012b0a012d02]⟩,⟨2,0x17d371bfb71c9b6c,0x110101020111,[.raw 2 0x35ddfd5 25 0x53505340f320a2d052c0a240a21061d021902131e15013902]⟩,⟨2,0x2e7e67eed5182cfc,0x120101011001,[.raw 2 0x37ddd7d 12 0x13102000401340133013206]⟩,⟨2,0x968af4dccca9bb02,0x120101011000,[.raw 2 0x37ddd7f 27 0x13102143519343232192d012a2822121d0a191c1606150a007317]⟩,⟨2,0x1ad3a3918c38655a,0x110121000111,[.raw 2 0x35ddfd5 21 0x1930052d192c012a0a240a1f021b0a0d3c11013902]⟩,⟨2,0xed0eafc7a457d2,0x100102111100,[.raw 2 0x37df55f 10 0x1380137012c06012b02]⟩,⟨2,0x361cb941cd429bda,0x1000120111100,[.raw 2 0x1fdf55f 21 0x2390135013401320130012c022402060311013302]⟩,⟨2,0x32740a5a1918185c,0x1021010100111,[.raw 2 0x1f777d5 27 0x143519343232192d012a2822121d0a191c1606150a007317013102]⟩,⟨2,0x121d9c852cd8e2c8,0x110012000111,[.raw 2 0x35f7fd5 14 0x12d0201390137012f012c012b0a]⟩,⟨2,0x85a4380b2631a656,0x110210001110,[.raw 2 0x35f7f57 10 0x13602012f012c012b06]⟩,⟨2,0x2aa662f2222eb4e0,0x110120001110,[.raw 2 0x35dff57 10 0x136020138012c012b06]⟩,⟨2,0x2c74131decce38fa,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201380137012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13799.length) := [(0xf69867625116fbc,11,13),(0x1a31621959c09c398,11,26),(0x1c2e97a9480284ba4,11,29),(0x3503c08579eb00184,11,52),(0x1e430b00c52f28bc,13,49),(0xa95e176faa415666,13,55),(0x85330af32dd963a0,14,14),(0x5c4d20c0ad63b518,14,19),(0x4d45a0b08d300e00,14,35),(0x88933ce26bfe26ca,14,52),(0x5c00a76fe81fa408,15,49),(0x1148e875cd065781a,15,55),(0x1b9f5bf729fc21dc,15,57),(0x69ded8462086380a,16,55),(0x279c02b88a4163d4,16,57),(0x22028d1dfa379c10c,17,34),(0x812a86b2bc0a44ba,17,52),(0x154440242ef9169a0,18,34),(0x31e1c0d17d427b9c,18,35),(0x8f5933491aeb6cf0,18,46),(0xb3889ee05fe23a72,18,47),(0x87aa8c7e0a6eb094,18,50),(0x7a251b15a0ce718,19,29),(0x997c0231cea3853c,19,35),(0x5743f686de406a5e,19,49),(0x3f69bc6c8a0b0b254,22,34),(0x5c5d6f09ce5e1b94,23,34),(0xf54341942f5766a4,23,50),(0xbb44bcea28d92504,24,35),(0x4f7f8263bcc743c4,25,55),(0x170e03474d5bfa100,26,34),(0x9d4fcf973b3f4546,26,46),(0x2c277ee072834260,27,36),(0x10fccbc20ae8ea7c0,28,36),(0x1ce0d85c901b3c400,29,35),(0x10044f533ec93129a,29,44),(0x233cba2bafc0c746,29,49),(0x9d5e1f69e5f47bc,31,34),(0x92a46306c7bd13e4,31,36),(0x51922e0df00c8504,31,50),(0xa46aa8da4c3853e0,32,36),(0x1cc45246862fb3fe,32,49),(0x4c918d838893ee4c,33,46),(0xd4d6d3375bd6f7b0,33,49),(0x195d9aef4e014290,34,39),(0x270cc1c3d3d46264,35,42),(0x34e31012e069fcbaa,35,46),(0x96c8b5dcee66095a,35,47),(0x1b2d6261f6c8f5818,35,53),(0x44922b8aace6f630e,36,48),(0x223d721f86b62d24,39,50),(0x9f0a574a39b5499,41,55),(0x71d2e0801dad70e,42,50),(0x1ae808e86f81ee7bb,44,44),(0x2d948e986602f1c06,44,47),(0x64cda336ac40ba4c,44,49),(0x84af5f63c1084d3d,44,50),(0x3446ed68f2c37aaf8,44,55),(0x25f3cc4165418278a,45,54),(0x31494b066b6dd0bc,45,55),(0x3b7ed0acea44d57bc,46,47),(0x2db67f64fa318789,46,49),(0x2a40875592bbf259,46,52),(0xf7857b639c89dc23,47,53),(0x9a48a46ed8ae4ce0,47,57),(0x338ae97ddbc51263,49,49),(0xb28729663d10a5b6,49,53),(0xfe841d75e8be3378,52,52),(0x38d374de0ade1fe3,52,53),(0xa81077bccd466e04,52,55),(0x6f94fa6e426b7097,52,57),(0x29593017e2fe1ef4,53,53),(0x130d928ac18865428,53,55),(0xe8827763fb890dc2,53,57),(0x25f3b6f870a3f5875,54,54),(0x1a2cc0beeeb898ec8,57,57)]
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
theorem conclusion : AffineWireTree.Solves t13799 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13799

namespace W113Vega13.C00.N13802
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13802
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13802.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x27eeda4b98c630fbb0,0x110020001111,[.raw 2 0x35fff55 25 0x1390214370f31142c142b01271424041d06190a1802172815]⟩,⟨2,0x631acc3f2af64d7394,0x110101001112,[.raw 2 0x35ddf57 6 0x13802013702]⟩,⟨2,0x1a5d90a057842720a48,0x110010001112,[.raw 2 0x35f7f57 10 0x13902012f012c012b06]⟩,⟨2,0xbd7fd7f2e431240450,0x120101011001,[.raw 2 0x37ddd7d 14 0x138013701310601340133013206]⟩,⟨2,0x4e993a58ef044c2214,0x120100111100,[.raw 2 0x37df55f 29 0x143905350a340f320f31052f052c28220a20061d021802112d19012b02]⟩,⟨2,0x26a914984108a22a4,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x3a7ea3e6e6850986fc,0x1021011000011,[.raw 2 0x1f75ff5 29 0x12b02143905350a340f320f31052f052c28220a20061d021802112d19]⟩,⟨2,0x12cc2a4b1f8d47c603c,0x110120001110,[.raw 2 0x35dff57 8 0x136020137020604]⟩,⟨2,0x374501c2ec63d513e0,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x137020136020604]⟩,⟨2,0xa4561d7e257d6dcce6,0x1001010120001,[.raw 2 0x1f777fd 12 0x1370201340131012d020908]⟩,⟨2,0x18aba87099b8c056e6,0x100120111100,[.raw 2 0x37df55f 12 0x1370136012c020308012b02]⟩,⟨2,0x77cbdbf980677e2010,0x110101021000,[.raw 2 0x35ddf7f 32 0x13102733705366e343732372d372c022a181d141b561a0219040e120d02931b]⟩,⟨2,0xea5bba10b38dd70eae,0x120101011000,[.raw 2 0x37ddd7f 32 0x1310201af3901af3701af340293320b2a04292821461d281a6e16461505d517]⟩,⟨2,0x33265a30d2bb2f9f78,0x1001010120111,[.raw 2 0x1f777d5 32 0x733705366e343732372d372c022a181d141b561a0219040e120d02931b013102]⟩,⟨2,0x1ef2fa26835c1408ae,0x1021010100111,[.raw 2 0x1f777d5 32 0x1af3901af3701af340293320b2a04292821461d281a6e16461505d517013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13802.length) := [(0x739dd00d088cfe001d6,3,50),(0x40d8e92b5b4e139cd98,3,54),(0xac50b14f43fa268cd4,9,54),(0x7dab0b4cc0bb2091d44,11,17),(0x17c4521449694fa7f8c,11,29),(0x409f160ab7f08adcc98,11,47),(0x144aba12851f0d8a23de,11,52),(0x2f24e8cc96329c3868,14,19),(0xac0ce47cd9888096a8,14,29),(0x1163ac7294e2b06566,14,39),(0x125c194b3fbb4579cb2,14,52),(0xe301b060b66dfd083a,14,56),(0x86170da7262c7a0f4a,15,49),(0x29241438b48b0056fc,17,34),(0x2d868e3b1e344e10e,17,39),(0x942cda9bc559095bcc,17,52),(0x7b9c09d7df958cf8246,17,57),(0xbf6b06a972666ceb6c,18,29),(0x359c564bedf2fafa790,18,50),(0xd564fa2948524b1678,19,29),(0x862f15f6efde0a48fe,19,52),(0x21d701f1a64eb3432da,19,56),(0x1fb856a04c7858fd3d6,22,54),(0x1ba8fea92e8f5155ce6,22,55),(0x880538c41dc556d30e,22,57),(0x9ee4a401dc2842b354,24,24),(0x1bb45b66a58352d2016,24,49),(0x19ef71e23bf1ba5b6c2,25,43),(0x21a2b3d08057447592c,25,44),(0x12a3c7c4b079608b2,25,48),(0x1aad9f8d2aaa8accc96,25,50),(0x11f614e6fbb699b7f26,25,55),(0x1ed16098e078372ffac,28,49),(0x227689dca73207b5c4,29,35),(0x161a790e8aafbe9ec2,29,39),(0x2060ce97215480674,29,42),(0x2b3ea48b580edc9b4ec,29,44),(0x11d82ec18b4c82812c,29,46),(0x180628e154028771cf4,29,49),(0x1ff3a99841fa74301aa,29,57),(0x159314326b5b1411d36,30,50),(0x47390c0c0f091d4a06,31,50),(0x1f7c7028d78a057a026,32,49),(0x74f130b38e8b9d1296a,35,44),(0x35398ce9415cb4213e,36,43),(0x62766d671632f3fd18,39,44),(0x51908efabe093bf5d7,39,47),(0xaf14ab7ff030b875c1,39,50),(0x19adef9f487332f4d5,39,52),(0x33b1e290dde3f27cd0,39,54),(0x31a751323c8aded582,42,43),(0x23dbfc569717e0645,42,56),(0x16055fe6e991742bcef,43,43),(0x18ca9afa28250f163d5,43,44),(0x2979e5cd1c590739945,43,45),(0x1137373970918c319c9,43,55),(0x3367485b5621174d379,44,44),(0x569967106d6c2c23105,44,48),(0x5b28e0843d9ad135245,44,52),(0x19f56de607c9a4be257,46,47),(0x2c9c74e3dc3f4642ee,46,52),(0x38d087ad0f3d8af1017,46,56),(0xcfb5c9fd6617fee4d8,47,47),(0x3cefe2514b922ad5413,47,49),(0x25f2926103285d180ad,47,54),(0x1f835cbdb9cd20584b7,47,55),(0x222e7efe2fec90c0100,48,50),(0x3e8af160177321bead9,48,54),(0x35a7651f2463935902a,48,55),(0x55b910b39ea2acb048,49,49),(0x388cee94183a6a2ce52,49,53),(0x74b9631af2641b311,49,54),(0x11d81d374d7cde37a41,49,57),(0x7a9a5b090235535e19c,50,56),(0x4463e36edf25d5da6a4,50,57),(0xd9b054e6e0900d1803a,54,56),(0xc694ca31926b67a356d,57,57)]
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
theorem conclusion : AffineWireTree.Solves t13802 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13802

namespace W113Vega13.C00.N13803
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13803
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13803.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,88437,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013902]⟩,⟨2,68588,0x110101001112,[.raw 2 0x35ddf57 6 0x13802013702]⟩,⟨2,17042,0x1020100111100,[.raw 2 0x1fdf55f 14 0x13801370134013201310a013302]⟩,⟨2,0x32242,0x1001102111000,[.raw 2 0x1f5f57f 8 0x139020304012d02]⟩,⟨2,38089,0x110010201111,[.raw 2 0x35f7f55 19 0x138013601350133013006230222030f013902]⟩,⟨2,0x28612,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x137020136020604]⟩,⟨2,27019,0x1001120111000,[.raw 2 0x1f5f57f 12 0x13901370136020308012d02]⟩,⟨2,0x35833,0x120101011000,[.raw 2 0x37ddd7f 31 0x1310201af3701af3402933201af2d0b2a04292821461d281a01b41605d515]⟩,⟨2,29530,0x110101021000,[.raw 2 0x35ddf7f 32 0x13102733705366e343732372d372c022a181d141b561a0219040e120d02931b]⟩,⟨2,6638,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,743,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,4893,0x1001010110002,[.raw 2 0x1f775ff 6 0x13702013802]⟩,⟨2,77327,0x110210001111,[.raw 2 0x35f7f55 17 0x13801360135013301300222030d013902]⟩,⟨2,51735,0x10010201111,[.raw 2 0x3df7f55 10 0x1300223040139020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13803.length) := [(7064,0,0),(12818,0,1),(12323,0,2),(12964,0,3),(13005,0,4),(12796,0,5),(12330,0,6),(13688,0,7),(12565,0,8),(12706,0,9),(13243,0,10),(13541,0,11),(12198,0,12),(0x39c50,0,54),(6633,1,1),(13191,1,2),(13018,1,3),(12659,1,4),(12926,1,5),(13022,1,6),(12566,1,7),(13065,1,8),(13418,1,9),(13069,1,10),(13491,1,11),(13128,1,12),(6714,2,2),(13067,2,3),(12986,2,4),(12769,2,5),(13228,2,6),(12607,2,7),(13057,2,8),(13187,2,9),(12846,2,10),(12889,2,11),(13459,2,12),(6551,3,3),(13149,3,4),(12588,3,5),(12861,3,6),(13166,3,7),(12722,3,8),(12872,3,9),(12949,3,10),(13000,3,11),(0x1e0980,3,12),(0x55baf0,3,34),(0xf79b4,3,46),(0x1d7f8b,3,50),(0x205d7,3,53),(0x23b3ab,3,54),(0x22be19,3,55),(7165,4,4),(12526,4,5),(12672,4,6),(13499,4,7),(12126,4,8),(12309,4,9),(12466,4,10),(12413,4,11),(13319,4,12),(6859,5,5),(13282,5,6),(12189,5,7),(13439,5,8),(13385,5,9),(12937,5,10),(13000,5,11),(12842,5,12),(6673,6,6),(12458,6,7),(13357,6,8),(13164,6,9),(12875,6,10),(12639,6,11),(13251,6,12),(7267,7,7),(12382,7,8),(11838,7,9),(13043,7,10),(12303,7,11),(12484,7,12),(6807,8,8),(13332,8,9),(13097,8,10),(12865,8,11),(12922,8,12),(7034,9,9),(13068,9,10),(0x208691,9,11),(13170,9,12),(0x114978,9,34),(6626,10,10),(13340,10,11),(12641,10,12),(7366,11,11),(12740,11,12),(591,11,17),(0x280a9f,11,35),(96954,11,47),(0x4e8d7,11,50),(0x2c2ce,11,52),(6851,12,12),(5284,14,47),(69727,17,34),(99033,17,49),(0x2fc30,17,52),(0x43a9b,18,49),(95814,18,52),(46249,20,49),(0x66219,24,49),(53028,25,55),(0x6d99a,26,34),(96185,26,36),(0x253ee,28,49),(0x205db,29,35),(0x1a9bc,29,36),(95968,29,44),(0x89aec,29,45),(80240,29,49),(0x42e1f,29,51),(0x26b6a,29,55),(0x92241,34,43),(0xf6ad4,34,47),(0x62f2d,34,49),(0x193e5c,34,52),(0xf8ddf,34,57),(0x828d7,35,46),(0xb5dfd,35,47),(0xdebc5,35,50),(0x96749,35,53),(0x34867c,35,54),(0xc0a56,35,57),(0x7bc85,36,48),(0x14aaba,36,51),(0x315b9,36,54),(52978,39,50),(17712,39,52),(0x250b9,43,48),(12685,44,50),(0xdebf7,44,54),(0xce8fd,44,57),(53463,45,54),(44507,45,57),(0x1072e1,46,47),(0x6964d,46,49),(64380,47,49),(0x57679,47,55),(0x17d182,48,54),(0x66897,48,55),(0x39e60,49,49),(0xcf2ba,49,52),(0x8377d,50,51),(71016,50,54),(23634,50,56),(0x3fccb,52,55),(0x7cc6d,52,57),(0x8f608,53,54),(0x1971f5,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(36181,![0,2,2,2,4,-3,-1,-1,-3,2,-1,4,3]),(294,![5,-17,-21,-20,-39,31,13,10,35,-18,10,-40,-31]),(628,![16,-14,-9,6,27,-19,-13,40,-20,-34,-4,-23,-8]),(18594,![2,2,-3,1,-1,-1,0,-2,0,-1,3,-2,4]),(263,![40,3,-19,-1,-16,-2,-19,10,-6,10,16,40,-28]),(426,![14,-17,-27,-17,38,40,-3,-27,-12,4,-20,1,-1])]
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
theorem conclusion : AffineWireTree.Solves t13803 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13803

namespace W113Vega13.C00.N13804
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13804
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13804.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xd272d19362f67a630,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x19373e2db61768921c,0x1001120111000,[.raw 2 0x1f5f57f 26 0x64380196364b3101962f02280327321932180a1702ac13012d02]⟩,⟨2,0x47af1ef5f48d630a0,0x1001200111001,[.raw 2 0x1f7f57d 10 0x12f020136012c012b06]⟩,⟨2,0x1f61459e64ae3187e8,0x120101011001,[.raw 2 0x37ddd7d 14 0x131012f012d0601340133013206]⟩,⟨2,0xefce740cc58e9a5e,0x110101020111,[.raw 2 0x35ddfd5 29 0x1938053705340532052d052c012a0a241a21041d020e2d170138020304]⟩,⟨2,0x9187496becf1d0fb4,0x110121000111,[.raw 2 0x35ddfd5 23 0x3c2d012a012946240a210a1f0e1b0a1878110138020304]⟩,⟨2,0x951cb5be3420882,0x110101021111,[.raw 2 0x35ddf55 20 0x12a01290128012701265a21141a01af0f013802]⟩,⟨2,0x99cab849df7b101dc,0x110121001111,[.raw 2 0x35ddf55 22 0x12a01290128012701261421461f141a01af11013802]⟩,⟨2,0x1544b0dab56d960458,0x1001010120111,[.raw 2 0x1f777d5 29 0x4b380f370f34053205300a2d0a2c032a1a21061d281a040e6e19013102]⟩,⟨2,0x1364c5f6f304d49e74,0x1021010100111,[.raw 2 0x1f777d5 31 0x1af3701af3402933201af2d0b2a04292821461d281a01b41605d515013102]⟩,⟨2,0xcd90247fefa3198e4,0x110210001110,[.raw 2 0x35f7f57 10 0x13602012f012c012b06]⟩,⟨2,0x51f96e8647e7bc0ec,0x110120001110,[.raw 2 0x35dff57 8 0x136020137020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13804.length) := [(0xabd316655328cbc4a8,0,49),(0x547b6121964270012c,1,14),(0x11242372a15fb3209e8,2,36),(0x1031d3722a2d9388ca8,3,11),(0x3afc54d227f08054b7c,3,12),(0x25a5aad53d931aa614,3,16),(0x15b22dfbfb0725742ac,3,34),(0x82c73e640eb1f62c8a,3,46),(0xaf248fb5e58e78ba62,3,54),(0xc16d8e9f1e59e90a0,9,34),(0xad86a7e02942576020,9,56),(0x29489f4f265f3b3360,11,14),(0x71337899210d9a41f8,11,26),(0x2d3856c17078ba3c98,12,26),(0x25c1fd99784ae820d8,14,14),(0x3684dcd71409ae72c,14,18),(0x96664b834f3a9fe0c,14,19),(0xb66716ad2e1649ea00,14,35),(0x3a2c5e3c82934a92c,14,52),(0x914fa030ce23e82a8,17,19),(0x6faccd22e15e2544e0,17,34),(0x1301aef1f07fb1dee0,17,35),(0x54f39e96231e04bcf8,17,36),(0x39d32641228655f812,17,52),(0x473368c2b5e77a7144,17,56),(0x10ca1516923c2b03c0,18,29),(0x17147cffb9816a2fa6,18,50),(0x9929e189694e64f88,19,29),(0x8d2216e2e2569c298,19,47),(0xa1e41360219ccf956,19,50),(0x746e3a12527ebb788,22,54),(0x5e0ca94205843c8a04,22,56),(0x2d4d21736b9623e798,25,56),(0x2f08b08792013c6916,26,52),(0x233751687e6e6169c,26,54),(0x2d56ce527efcdf6cd4,26,56),(0xdeb8b48a6fbf8a88a,27,52),(0x1aa33b0cf4b2e988e0,28,56),(0x9298294a72706b338,29,36),(0x11dee03259cf1b650,29,39),(0x1f064ad56022c69c,29,42),(0x2d4efada4099cb284,29,47),(0x15ac30339063f118b4,29,54),(0x1823ace196a2bcf55e,31,52),(0x23d5ca36231b02714,34,39),(0x23223468b1e8d2185c,34,48),(0x4b602c0ec6130098c,35,39),(0x6ee09c7098ce5cb5c,35,46),(0xde6c012dc7c51da658,35,47),(0xc2b46138db1e20d8b0,35,50),(0x3d80a16cebdfbd71e8,35,53),(0x29b4ecd8f40e568e88,35,54),(0x11354fa0ed26058080,36,44),(0xc42316c67aab229cd8,36,50),(0x305ff14456e80c8a,39,39),(0xa5bf9bfd62cdb23a2,39,44),(0x709b4ffb88595f454,39,48),(0x98c3c85adfe2a7ab6,39,50),(0x17551cb4f635957e0,41,47),(0x1dd00d5a9221335a,42,47),(0x1a8f5a75892c5d834,42,52),(0xb5a89755a2a04c138,43,47),(0x1a3bc0f3447e0335dc,44,44),(0xbe64c2e0ee62001afa,44,49),(0x39a5a3e3e9c6975c9,44,52),(0x6d6d423036c21ec77e,44,56),(0x21ee7c46bf224f03f8,47,47),(0x115c49d49641b22892c,47,49),(0x56a74c5624900ab1bc,47,50),(0x47d5cdeb3a7a276fd8,47,56),(0x26718ecad5d3f98810,48,52),(0x27cacecb7bb06d5390,48,54),(0xf15b4054c31bce4d14,48,56),(0xa19f7fa740b5d92322,49,49),(0x2b9c8daf2f4e1675c4,49,53),(0x4015f72dbda1b86fd,50,51),(0xbf10cbab361637bca,52,52),(0x224fb2b4bf05528995,52,53),(0x16e47c06a66defd855,52,54),(0x400ade58e82d0aeb86,54,54)]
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
theorem conclusion : AffineWireTree.Solves t13804 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13804

namespace W113Vega13.C00.N13808
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13808
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13808.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,20840,0x1001020111000,[.raw 2 0x1f7f57f 21 0x139021930052d192c012a0a240a1f021b0a0d3c11]⟩,⟨2,95757,0x1001010121000,[.raw 2 0x1f7777f 33 0x1390223365535783401aa32019b2d552c022a02294624018e21601d141903cc19]⟩,⟨2,35768,0x1001120111000,[.raw 2 0x1f5f57f 28 0x1e13919333230192f0228032701c8241e1d3c18141302ac15012d02]⟩,⟨2,0x2eddc,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802013302]⟩,⟨2,0x30a1e,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x30836,0x120101011001,[.raw 2 0x37ddd7d 12 0x13102000401340133013206]⟩,⟨2,0x19c59,0x1001010102101,[.raw 2 0x1f777dd 10 0x1370201340133013106]⟩,⟨2,98976,0x110110001112,[.raw 2 0x35d7f57 10 0x1380133013006013602]⟩,⟨2,53226,0x110110201110,[.raw 2 0x35d7f57 29 0x53905380534193314311930052d142c01273222061a06102d19013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13808.length) := [(3574,0,0),(7325,0,1),(7399,0,2),(7415,0,3),(7198,0,4),(7421,0,5),(6879,0,6),(7296,0,7),(7233,0,8),(7503,0,9),(7226,0,10),(7755,0,11),(7413,0,12),(3635,1,1),(7264,1,2),(7336,1,3),(7273,1,4),(7140,1,5),(7426,1,6),(7167,1,7),(7130,1,8),(7108,1,9),(7453,1,10),(7118,1,11),(7544,1,12),(0xe5d72,1,50),(3611,2,2),(7271,2,3),(7409,2,4),(7156,2,5),(7285,2,6),(7171,2,7),(7201,2,8),(7216,2,9),(7313,2,10),(7259,2,11),(7317,2,12),(3679,3,3),(7363,3,4),(7043,3,5),(7191,3,6),(7122,3,7),(7005,3,8),(7222,3,9),(7461,3,10),(7469,3,11),(7572,3,12),(95166,3,50),(0x22e609,3,56),(3589,4,4),(7341,4,5),(7097,4,6),(7304,4,7),(7155,4,8),(7349,4,9),(7270,4,10),(7469,4,11),(7413,4,12),(3617,5,5),(7640,5,6),(7351,5,7),(7316,5,8),(7058,5,9),(7205,5,10),(6659,5,11),(7001,5,12),(3499,6,6),(7450,6,7),(7855,6,8),(7730,6,9),(6907,6,10),(7806,6,11),(6649,6,12),(3690,7,7),(7454,7,8),(7209,7,9),(7120,7,10),(6910,7,11),(6956,7,12),(3724,8,8),(6994,8,9),(7199,8,10),(6382,8,11),(6963,8,12),(3395,9,9),(7517,9,10),(6502,9,11),(7598,9,12),(3686,10,10),(7993,10,11),(7515,10,12),(3241,11,11),(8467,11,12),(0x36d5e,11,14),(3882,12,12),(0x2c5dde,12,35),(0x22af44,12,55),(28303,14,14),(0x60bde,14,51),(0x25474,15,49),(65837,15,52),(5565,16,29),(0xfa1c5,16,49),(0xfcb5e,16,52),(0x2d0f9,18,29),(0x366d1,18,52),(0xaf85d,18,57),(0x2c604,19,44),(0x30030,19,49),(0x4a32f,19,50),(0x77555,19,52),(0x5b765,22,57),(73111,23,49),(99785,23,52),(0x58d98,23,57),(0xf8679,24,49),(25441,24,52),(0x46fdd,25,57),(21565,26,57),(25609,28,49),(0x210755,29,34),(0x5d86a,29,35),(0x17c3a4,29,36),(8636,29,39),(0xa0198,29,49),(0x577db,29,54),(0x260b9,29,55),(8771,30,49),(71811,30,57),(93445,32,52),(51611,34,35),(0x1a237,34,39),(0x1bcf51,34,44),(0x20a4f4,34,48),(0x3ba5b,34,52),(0x42e43c,34,55),(0x22cc46,34,57),(0x2a6d1e,35,36),(0x2202e0,35,46),(0xc5591,35,50),(0xe84f0,35,56),(0x1464b4,35,57),(0x5d09d,36,44),(0x3b4a2a,36,49),(0xf9760,36,50),(0x1f432b,36,52),(0x597e46,36,55),(0x62cc7,36,57),(0x3ae91,37,52),(452,39,39),(59456,39,44),(34454,39,48),(65663,39,50),(25278,39,55),(0x1ad0d,43,44),(0xb7e49,44,47),(0x48e9b,44,54),(0x679c1,45,54),(0xd0540,45,56),(0x469f8,46,49),(0x718c2,47,50),(0x3dbf5,48,54),(0x883d0,48,57),(0x49fc2,49,49),(0x19f07,50,51),(33084,50,54),(0x1603ab,50,55),(0x27fda,52,57),(0x77254,54,54),(0xda1ef,54,56),(0xccc82,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(908,![10,7,4,16,6,-17,-16,-16,-27,0,20,31,40]),(574,![12,-9,-2,-2,4,-11,23,-3,-16,-24,12,-40,17])]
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
theorem conclusion : AffineWireTree.Solves t13808 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13808

namespace W113Vega13.C00.N13810
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13810
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13810.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x160ce86941a1862d97c6d2,0x120010001111,[.raw 2 0x37f7f55 37 0x13a0203db3601c83401fa3203db31322c01c82b072a082932243c205a1d46186e1405a31b]⟩,⟨2,0x2f32de7e7af0ed44f22ff4,0x110010001112,[.raw 2 0x35f7f57 30 0x13a02323901fa3619341931322f042a0127019624281d28181e1702c517]⟩,⟨2,0x2e958e68257fd86f0f4126,0x1000120111100,[.raw 2 0x1fdf55f 25 0x53a05380537053405320a31052d1424041906181415013302]⟩,⟨2,0x76a17f0b2b69d3f4cbe58,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802013302]⟩,⟨2,0x3f7a4cd56e1677d5f9436,0x1000100111102,[.raw 2 0x1fdf55f 10 0x1380136013006013302]⟩,⟨2,0x1b530b087a47604d4e98a,0x110110201110,[.raw 2 0x35d7f57 17 0x53a0a22041e021d021802100f0d013602]⟩,⟨2,0x14ccf7cf7a0c4f26f0ecc8,0x110110201100,[.raw 2 0x35d7f5f 40 0x2c53a02933702933301c83203db317d3002c52c02280d2704a62406a022501805d5190136020104]⟩,⟨2,0x115a3e8b75b6353718f3e4,0x111021000011,[.raw 2 0x357dff5 25 0x13302053a05380537053405320a31052d1424041906181415]⟩,⟨2,0x28571fffb1d3520cda58e,0x211011000011,[.raw 2 0x3d75ff5 6 0x13302013802]⟩,⟨2,0x983295226bb92246ce0b2,0x111012000011,[.raw 2 0x3577ff5 14 0x13302013701340131012c012b0a]⟩,⟨2,0x2a83aeb98aa7ecd14f252a,0x120101010011,[.raw 2 0x37dddf5 27 0x53a053605340531052e0a2d14240a22081d021919150132020304]⟩,⟨2,0x1b542926ea559bc5611dee,0x10110001112,[.raw 2 0x3dd7f57 10 0x1300201380136013306]⟩,⟨2,0x13e08c48085e2a039b11ba,0x110101021000,[.raw 2 0x35ddf7f 32 0x13102373a0f37233532345032282c012a221d221a241904180213020e01961b]⟩,⟨2,0xeb35b4e242fc7a7a1c9c0,0x110101012000,[.raw 2 0x35dddff 8 0x131020137020104]⟩,⟨2,0x5e6e0cc3ec7acd9f738fe,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x1c5a89cdfe168d7f9f7d84,0x1001001210001,[.raw 2 0x1f7ddfd 17 0x13602053a0a22041e021d021802100f0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13810.length) := [(0x2a31e25178711769143f8,9,39),(0x2917c9a58da87b7144d98c,13,54),(0x1b254c580ef18c3ab9cb6,14,39),(0xe4de3361128eced822f06a,14,58),(0x469593f2c02b3bcd06431e,15,49),(0x449fc4ff438323b8d3e8fc,16,34),(0x2746f712e4fb4e61fbb730,16,49),(0x4e2d0180eba105d21830f0,16,50),(0x75ec39cca38607c544e076,16,52),(0x7fc47a9eab4ce30a5846fa,16,58),(0x39f510e9ccb72a58fd798,17,39),(0xbe71e315e972d3c5f798,18,49),(0xe1135adb37b0ad69fa5d0,18,50),(0x3226a627a1bce75134ed48,18,58),(0x74edd36bf7fc8d6a8585c,19,29),(0x2a739f1ffe2b0294c06a3a,19,50),(0x43428d8270d3febe3d8ab4,22,58),(0x542d0b42fb0901d1004e92,23,50),(0xe283f4bb7d7d29eb50b64,24,24),(0x10804534f756f37ae648,24,25),(0x35ae186374a0c4682cc4e,24,47),(0xee0eb75ff2934b22f647aa,24,48),(0x2fb2af5890d896f7d67f18,24,49),(0x1c74f7f038e45d5144b05c,25,25),(0x2062a767697e8835f1ff0e,25,43),(0x332ec5d5d00267f0704fcc,25,44),(0x27fda63a3c3decbc29dc94,25,48),(0x1db576f41822735f2df898,25,54),(0x2519df8331517edecbe5ae,26,49),(0xd6ec789fb437c3598a2c,28,55),(0xff0d3b6cbaee7f82ec2ccc,29,36),(0x5b65fee304716d825a296,29,39),(0x19e0470b80fd42103e6b6,29,42),(0x3f1706b7901fe03155f872,29,44),(0xafdd69b774fdffe169d4a,29,53),(0x3167b477b34e03a95f4b3c,29,56),(0x59e49a149206ad9d4206c8,30,48),(0x2fc89c82de1ebaa48e8dfc,31,48),(0x7cf5c7d740ec2f4516390c,31,49),(0x3afd3064662e9a57b55934,31,50),(0x88d5bec78685699a78254,32,36),(0x519cb94c7b1386f1742ac,33,44),(0x689fb2cd6d9a26baaf4120,33,49),(0x46a0fdfa2b22751f9ae9a,34,40),(0x71b60e34aa47e3b5df3a72,34,47),(0x7398dbdf5461ff3932da3c,34,56),(0x6f4a0cd7d73fcc485d17e4,35,53),(0x1d6c802703ccebda83f9d6c,36,50),(0xd985f7946209e217ef78,38,52),(0x4e69521aef7bad1a63b5d,38,55),(0x513dc7ee99e51fe6c47f,39,39),(0x95e0de481a551f45d9cad,39,44),(0x159025fea067f363fa3bd7,39,50),(0x6713832eeb90f4e08cda6,39,52),(0x83c486f93cd1eec4bded1,39,54),(0x79bc382c6fc75f6eb3ee9,39,58),(0x13b4362f94697f075d6f9f,40,49),(0x4bb94b041e995ba10121c,40,52),(0x357f935a47409c10a5d3f,40,55),(0x83c26514cde4a970c10c,40,58),(0x4e4cd99604854534cbb57,41,52),(0x122482a6de9929ac5d565d,41,54),(0x81a4c6dd08748024726dc,42,49),(0x9ff319801a72edead4958,42,54),(0x80ef1c048002a91088172,42,58),(0x37a5066beb9fe6242e8bf2,43,43),(0xf7765af02b3cc543ac822e,44,52),(0x1b7dabaeed2b11b7062555,45,57),(0x1fb242777e1d70aee52c57,46,58),(0x22533c9012c581cfd4d706,47,56),(0x3ffeb003082c266a1b9020,48,50),(0x2642d38cb616ecb70e5b57,49,53),(0x1bb442b279bd4196d66a3b,51,57),(0x11589b4256fea75cc45a0db,52,53),(0xed9d5f6dc93251d21e3b2e,53,54),(0x15a85d93485314fe260c07,56,56)]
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
theorem conclusion : AffineWireTree.Solves t13810 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13810

namespace W113Vega13.C00.N13812
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13812
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13812.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,72950,0x2100100111100,[.raw 2 0x37df55f 6 0x13802012b02]⟩,⟨2,0x28bca,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802013302]⟩,⟨2,0x270b1,0x110102001110,[.raw 2 0x35dff57 32 0x13b020f3741360a350f330f32143105302d2d0a2c02280a2422191418018c1b]⟩,⟨2,0x1fc4d,0x110110201110,[.raw 2 0x35d7f57 25 0x53b0a3305310530052c1422021e021a021804101415013602]⟩,⟨2,59873,0x110101012000,[.raw 2 0x35dddff 8 0x131020137020104]⟩,⟨2,44911,0x120101011000,[.raw 2 0x37ddd7f 37 0x131020390391936193403c2323230032a0c290196220a1d01961a141901aa161e0d079d1b]⟩,⟨2,79687,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13a020304012d02]⟩,⟨2,40135,0x11211000011,[.raw 2 0x3d75ff5 10 0x13a0133013006013802]⟩,⟨2,63214,0x211011000011,[.raw 2 0x3d75ff5 6 0x13302013802]⟩,⟨2,0x25a74,0x120101011001,[.raw 2 0x37ddd7d 12 0x131012f012d060132020104]⟩,⟨2,28098,0x11011200011,[.raw 2 0x3d75ff5 12 0x13a01330130022308013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13812.length) := [(3539,0,0),(7309,0,1),(7269,0,2),(7237,0,3),(7220,0,4),(7413,0,5),(7410,0,6),(7454,0,7),(7302,0,8),(7466,0,9),(7416,0,10),(7190,0,11),(7196,0,12),(3465,1,1),(7178,1,2),(6888,1,3),(7129,1,4),(7725,1,5),(7715,1,6),(7087,1,7),(7430,1,8),(7135,1,9),(7302,1,10),(6794,1,11),(7353,1,12),(59453,1,59),(3657,2,2),(7582,2,3),(7217,2,4),(7286,2,5),(7305,2,6),(7308,2,7),(7283,2,8),(7233,2,9),(7539,2,10),(7035,2,11),(7468,2,12),(3997,3,3),(6903,3,4),(7229,3,5),(7302,3,6),(7406,3,7),(7497,3,8),(7287,3,9),(7515,3,10),(6641,3,11),(7250,3,12),(0x6a49f,3,56),(3650,4,4),(7546,4,5),(7583,4,6),(7160,4,7),(7330,4,8),(7198,4,9),(7294,4,10),(7102,4,11),(7278,4,12),(3556,5,5),(7154,5,6),(7408,5,7),(7174,5,8),(7406,5,9),(7295,5,10),(7907,5,11),(7349,5,12),(3555,6,6),(7388,6,7),(7176,6,8),(7427,6,9),(7269,6,10),(7863,6,11),(7391,6,12),(3578,7,7),(7318,7,8),(7108,7,9),(7478,7,10),(6936,7,11),(7616,7,12),(3547,8,8),(7262,8,9),(7578,8,10),(7324,8,11),(7662,8,12),(3525,9,9),(7500,9,10),(6974,9,11),(7728,9,12),(3501,10,10),(7418,10,11),(6922,10,12),(0x2dc19,10,34),(3269,11,11),(7456,11,12),(0x3b19c,11,26),(0x41c74,11,48),(3257,12,12),(60648,15,34),(52555,16,26),(0x1a643,16,45),(2929,16,48),(0x46835,16,49),(0x6b12e,19,49),(0x78d31,20,34),(66716,22,56),(0x40201,24,49),(98130,24,54),(0x4ae6b,24,59),(0x21209,25,29),(0x4fc79,25,50),(0x15e81e,26,36),(0x41514,26,47),(0x83947,26,51),(0x2f59f,27,34),(0x7e2a6,29,36),(0x76390,29,44),(87755,29,49),(0x11844d,29,51),(0xd6040,29,55),(0xadae1,29,59),(51302,34,38),(1630,34,42),(0x62961,34,46),(0x80612,34,47),(0x13d048,34,48),(0x1f213a,34,52),(0xa4f74,34,53),(0x12baa6,34,56),(0x92278,35,36),(22515,35,39),(0x2b0b0c,36,44),(0x23b9ba,36,48),(0x24fa9,36,49),(0x3dc555,36,50),(86493,36,52),(0x263445,36,54),(18419,39,44),(10189,39,48),(25170,39,50),(69535,41,49),(0xda12b,43,52),(0xd7d4e,44,47),(0x786ee,44,51),(75465,44,58),(0xe60ab,45,59),(0x18821,47,48),(0xdd010,47,49),(0xd4a56,47,50),(0x94328,47,52),(0x67cb2,47,55),(0x28e4c,47,56),(0x12eb1c,48,49),(0x21103e,48,51),(0xa004f,48,59),(0x166102,49,49),(0x86ce2,49,53),(0x1bcc61,50,51),(0x1cd75b,50,55),(0x24277c,50,59),(0x4235d,51,52),(27746,52,57),(67990,52,59),(93637,53,59),(0x7f2af,54,58),(0xa50c6,55,56),(0x8b186,56,56),(0x2a82cb,56,59),(0x146a4b,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(757,![7,9,-7,6,5,-9,-9,-10,-19,-17,22,6,40]),(788,![3,27,7,14,14,-19,-19,15,-2,16,-8,40,-10]),(412,![40,-13,15,4,8,-1,-1,-20,19,-17,-28,9,7]),(2081,![1,-10,15,40,-14,-11,-11,9,6,3,7,-19,0])]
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
theorem conclusion : AffineWireTree.Solves t13812 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13812

namespace W113Vega13.C00.N13813
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13813
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13813.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,97961,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802013302]⟩,⟨2,0x26dee,0x110101001112,[.raw 2 0x35ddf57 8 0x139020304013b02]⟩,⟨2,0x374b1,0x120101010001,[.raw 2 0x37dddfd 14 0x13b013901310601320203020106]⟩,⟨2,36998,0x2100100111100,[.raw 2 0x37df55f 6 0x13802012b02]⟩,⟨2,0x38bf8,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13a020304012d02]⟩,⟨2,70495,0x211011000011,[.raw 2 0x3d75ff5 6 0x13302013802]⟩,⟨2,40213,0x1001010120001,[.raw 2 0x1f777fd 10 0x13b0201310202020106]⟩,⟨2,9693,0x1001010111002,[.raw 2 0x1f7757f 8 0x13b020304013902]⟩,⟨2,0x1ee29,0x110210001111,[.raw 2 0x35f7f55 10 0x1380133013006013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13813.length) := [(5821,0,0),(12643,0,1),(11758,0,2),(12900,0,3),(12513,0,4),(13464,0,5),(13446,0,6),(13024,0,7),(12740,0,8),(13545,0,9),(13052,0,10),(11893,0,11),(13326,0,12),(6376,1,1),(12603,1,2),(12939,1,3),(12818,1,4),(12890,1,5),(12940,1,6),(12899,1,7),(12793,1,8),(12944,1,9),(12875,1,10),(12610,1,11),(12911,1,12),(5654,2,2),(12758,2,3),(12975,2,4),(13543,2,5),(13506,2,6),(12622,2,7),(12571,2,8),(13703,2,9),(12961,2,10),(11815,2,11),(13588,2,12),(22871,2,39),(5842,3,3),(13281,3,4),(13163,3,5),(12898,3,6),(12188,3,7),(13145,3,8),(12845,3,9),(12597,3,10),(12939,3,11),(12636,3,12),(10958,3,24),(0x14ebf3,3,50),(0x75781,3,56),(6223,4,4),(12820,4,5),(12838,4,6),(13257,4,7),(12861,4,8),(12798,4,9),(12945,4,10),(12620,4,11),(12825,4,12),(6195,5,5),(12438,5,6),(12982,5,7),(12838,5,8),(12369,5,9),(12778,5,10),(13322,5,11),(12516,5,12),(6253,6,6),(12921,6,7),(12922,6,8),(12431,6,9),(12785,6,10),(13339,6,11),(12510,6,12),(6116,7,7),(12837,7,8),(12987,7,9),(12697,7,10),(13131,7,11),(12924,7,12),(6308,8,8),(12999,8,9),(12901,8,10),(12725,8,11),(13130,8,12),(6135,9,9),(12751,9,10),(13390,9,11),(12299,9,12),(0x24c068,9,36),(48162,9,39),(6390,10,10),(13028,10,11),(12740,10,12),(5890,11,11),(13230,11,12),(0x9bde1,11,29),(0x17cbdc,11,48),(6114,12,12),(0x2f3c8,15,49),(4855,16,34),(0x9e8ac,16,35),(19548,16,44),(0x40c40,16,49),(0x1c8ea,16,52),(0x35e2c,17,49),(0x74c07,18,49),(87547,18,50),(550,18,52),(31749,19,26),(0x2b7ab,19,49),(0x2d24d,19,50),(0x41b35,20,49),(0xbb891,24,34),(84731,24,49),(0x20e34,24,51),(0x4f44c,24,57),(0x2ff85,25,34),(0xf77ce,26,36),(0x2b858,28,49),(0x45356,28,52),(0x1232a4,29,35),(0x35981,29,44),(0x2c3a2,29,45),(0xa64b7,29,51),(0x31c169,34,36),(79268,34,39),(0x10b62c,34,43),(0x119701,34,45),(0x8c1c5,34,48),(0x6d191,34,52),(0x4f676,34,53),(0x23c7fc,34,55),(20460,35,39),(0x1e1bc,35,43),(0x2a2ed8,35,47),(0x185c63,35,56),(0x1a63a9,35,59),(0x3258ae,36,49),(0x1e91e,36,50),(0x419d3,36,52),(154,39,39),(30596,39,44),(4335,39,48),(28729,39,52),(71884,39,55),(22362,42,49),(32661,42,52),(7725,44,48),(0xf110f,44,49),(0x99132,44,51),(0x594ac,44,57),(0x1b7ccd,45,51),(0xce674,47,49),(18613,47,52),(0x638da,48,48),(0xf7d2e,48,49),(0x1119b6,48,51),(0x25038,48,57),(0xb4a94,50,51),(49200,50,57),(0x30106,51,56),(0xf1ec6,52,56),(0xf7eb2,52,57),(20406,52,58),(0x54e94,54,56),(0x9d006,54,59),(90833,55,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1568,![34,7,40,0,3,-20,-19,-2,5,-23,-5,33,-18]),(0x1f454,![2,0,-3,0,4,1,-1,-1,0,3,-3,2,0]),(1589,![11,0,-23,31,15,-2,1,-17,-31,20,0,13,40]),(99046,![3,0,-3,0,4,-1,-1,3,-1,-2,-2,-2,-1]),(1243,![5,4,-10,-40,20,12,5,-28,4,7,-8,9,1])]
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
theorem conclusion : AffineWireTree.Solves t13813 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13813

namespace W113Vega13.C00.N13817
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13817
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13817.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x5d0514a7fdfb349fbf9168,0x11021000011,[.raw 2 0x3d7dff5 21 0x138020a350531052c0a230219041804100a0b1411]⟩,⟨2,0x14b52c0447b5f938d298fa2,0x110112001110,[.raw 2 0x35d7f57 31 0xf3b05390a380a341431052d0a2c0127081f021d04190618020e281b013602]⟩,⟨2,0x298f3c9d6633de65490c314,0x2110110001110,[.raw 2 0x35d7f57 6 0x13902013602]⟩,⟨2,0x2045f10c462ae8cb9f06dce,0x10110201110,[.raw 2 0x3dd7f57 39 0x643b02b638323701eb345032019b316e304b2c042701962403a422381e2a1803a91b0136020b04]⟩,⟨2,0x464fd8c9c16ff456d373072,0x21011000011,[.raw 2 0x3f75ff5 37 0x13802693b32366935019b34039f3204ba2e372c022a0abc2201b8216611260f140e079d1b]⟩,⟨2,0x132b6cf610da72bd0fa940e,0x10110001112,[.raw 2 0x3dd7f57 8 0x130020136020b04]⟩,⟨2,0x2bac3e57778a48a4d8ae828,0x1100120111100,[.raw 2 0x17df55f 21 0xa350531052c0a230219041804100a0b1411013802]⟩,⟨2,0x1b6c6cd379f0079ad722d2,0x110110201100,[.raw 2 0x35d7f5f 40 0x2c53b7d3801963719334b3202de3101c82c052a0228082702ac2404a622501803db1b0136020104]⟩,⟨2,0x40d69949a153e7d60a19214,0x1000120111100,[.raw 2 0x1fdf55f 23 0xf3a05350a310a2c1e24142304190e1802102813013302]⟩,⟨2,0x20aeaf96ec5a929930ee7b0,0x1010010001112,[.raw 2 0x1df7f57 10 0x13a020133012f012c06]⟩,⟨2,0x10aea71ca1e53e1e296c54,0x1120100111100,[.raw 2 0x17df55f 37 0x693b32366935019b34039f3204ba2e372c022a0abc2201b8216611260f140e079d1b013802]⟩,⟨2,0x6f8e846a8d77668686bf67a,0x120010001111,[.raw 2 0x37f7f55 36 0x13b0201e13803f43602933402933202f73101af2e0b2a092946205a1d5a185a1405d519]⟩,⟨2,0x13534aa42dd15fb907bdd8e,0x1010010001211,[.raw 2 0x1df7f75 8 0x13a02012c020904]⟩,⟨2,0x27c0d75476aa045721cad4e,0x11011000021,[.raw 2 0x3d75ffd 8 0x138020134020b04]⟩,⟨2,0xc16a077958b77f4c87658,0x1100100111102,[.raw 2 0x17df55f 12 0x13b012f012c020c08013802]⟩,⟨2,0x29c873105bcb4a82906cb0c,0x1101100111002,[.raw 2 0x175f57f 12 0x12f020b04013a0138012c06]⟩,⟨2,0x39c87799c9aeb05738f7f64,0x120101010011,[.raw 2 0x37dddf5 46 0x53b053605340531052e0a2d14240a22081d021919150a3b05381437053605342d322831052f0127081a04163c17]⟩,⟨2,0x4bcecaac6adbeaa1d35e168,0x110101021000,[.raw 2 0x35ddf7f 32 0x13102323b0f37233532344b32282c012a0a22221d221a24190418040e01961b]⟩,⟨2,0x21ca5ebd0c7558b97f3dea8,0x1101210001,[.raw 2 0x3f5ddfd 12 0x138012f012c060139022304]⟩,⟨2,0xbfa7fbbdb4023fe7ed5edc,0x1121100111000,[.raw 2 0x175f57f 14 0x12e0222020906013a0138012c06]⟩,⟨2,0x1a4c166cea8c25687dee136,0x1001001110002,[.raw 2 0x1f7d5ff 21 0x136020f3b05300a24021d021b0218021202101411]⟩,⟨2,0xc7627dd21ed92ec332943e,0x1101001110002,[.raw 2 0x177d5ff 8 0x136020b04013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13817.length) := [(0x24a102ae20dd86456027e5c,13,25),(0x26becca77d857e2e88142b2,13,54),(0x58f4c8506a81912e5376fa6,13,59),(0x8da25bfcaf2baf15ce2ac0,14,14),(0x331d4c3c87e2d8c3d46c07a,15,52),(0x1154204178dcb94af47b1eec,16,52),(0xa5f2674c31067838c87b7c6,16,59),(0x1e9b8936a62cfd36aef35f0,17,17),(0x1594802a17e27ca13a502fc,17,19),(0x5ed23bd1c36cb0d7d5c968,17,39),(0x2933d818568a69763182cd2,17,44),(0x99bb1725edbc1922ca56bc,19,19),(0x10277435530f96e640fc90bc,19,44),(0xa56d803d86f2272fbc521f4,20,44),(0x2a5e4f559a5c2b8e7c20f44,21,56),(0x29ec6049608f205530db60,22,59),(0x437258ec2e9c8f25cfb9600,23,24),(0x1088ab23af27ea691bc7b0c,23,49),(0xd491cad6a661d8d7280bfac,23,50),(0x1ff641d6a22c6cfbf24aa6c,24,24),(0x94ba3119945da44a143ed8,24,28),(0x4b9ae7f6fdf4407578601b8,24,30),(0x1d66ca3d0d0880f18a0e54,24,41),(0x6a82ba5264ce1ac791b946,24,47),(0x35c64a0264c40854e6f89d0,24,52),(0x3a324d9939d5ca753ce0734,25,29),(0x2200ad5b134a79c221fdc38,25,50),(0x177ce52f10bc8576d10ad3c0,25,54),(0x27d8564c2fc99251361d1f4,25,58),(0x3c569e030923756bde7d3c8,26,53),(0x2462dfc634c09b226ae71e,26,57),(0x28765f0f5a6e158f592d6a8,28,36),(0x476829b5e86cb19c09cf2c0,28,49),(0x3db808f269a15d164bdf088,29,30),(0x1d7c9a206a3576a28d0b78,29,31),(0x75b60544f1aaeddb9c9f5a,29,39),(0x6f34a828e98ca875b18f5ec,29,44),(0x6126072f34b6b043e78dec6,30,50),(0x227a13737835e57b5153cd6,30,52),(0x16215e5f7b5ed35b6836ae0,30,58),(0x801aba425ba0604a0272606,31,49),(0x99ea67aab224e90669ff764,31,50),(0x180e25ea35f1fc6170f817dc,32,36),(0x20b06697360cda656480da8,32,49),(0x9481909b20a5c43372a2fa4,33,36),(0x9758c8f5a3a523a13621bf4,33,49),(0x5b56b916018f7fdf2dc1cca,33,57),(0x1f8a984a954b306b4bc9992,34,40),(0x17897d2920bde7b1fe21d1e,34,41),(0x21ed1575904ce859d48509c,38,49),(0x293b3b83ac35a7ffe2b23e2,38,52),(0x228d30a29ccab9475184db9,38,59),(0x63c4fef536e302c535ffc,39,39),(0x3c80ade7b0668ebf20361a,39,44),(0x2f248b55e992b43ef8b6697,39,50),(0x16b32e163931a3f6f29b66c,39,54),(0x80074c548a7dd43abde194,39,55),(0x17255ec347e5557b38e2e02,39,56),(0x1d2ca1c8cfd8ed1176399eb,39,59),(0x16d125191e9a1db3a8d5572,40,47),(0x268e9cf4fa9445a974ddcfa,40,49),(0x335899a67535fcca8f725b,40,50),(0x196a2eb46c45b6b6658792a,41,52),(0x35551c7aab8a3f7bb871a,41,54),(0xf5e9ce150ad9422f6285f4,41,59),(0x1b06095bc203ed5ce9e5d0b,42,49),(0x710460df00e217f6d28858,42,54),(0x10a413447aa6ff888c621fa,42,56),(0x7eba309af50c70b4b60c17,42,59),(0x799436694b4810184ca857e,56,56)]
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
theorem conclusion : AffineWireTree.Solves t13817 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13817

namespace W113Vega13.C00.N13819
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13819
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13819.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0x2848d4105bdc8dd45592442,0x110201000011,[.raw 2 0x35fdff5 22 0x13c02012a01290128012701261421141a461801af11]⟩,⟨2,0x124583446be290bea28e3dc,0x11021000011,[.raw 2 0x3d7dff5 21 0x138020a350531052c0a230219041804100a0b1411]⟩,⟨2,0x1805bf0afdc3ba9b8374fb8,0x111021000011,[.raw 2 0x357dff5 23 0x133020f3a05350a310a2c1e24142304190e1802102813]⟩,⟨2,0x25b94f765c7c2794d4ace14,0x1000120111100,[.raw 2 0x1fdf55f 23 0xf3a05350a310a2c1e24142304190e1802102813013302]⟩,⟨2,0x5e919d0d3f1c71e748e0c76,0x120101000011,[.raw 2 0x37ddff5 19 0x13c02053205310220021a02180216020d0a0f]⟩,⟨2,0x11f6d0f91850daa8cb27ba2,0x10012000111,[.raw 2 0x3df7fd5 14 0x13a0138012c06013b020b020306]⟩,⟨2,0x4ee2ff09c5702dd02b18b48,0x110201011000,[.raw 2 0x35fdd7f 29 0x1310202ac3c19371932192c042a01273222501a0a196418140e01c817]⟩,⟨2,0xe3d1b2ac3cbb984c49775c,0x1000102111100,[.raw 2 0x1fdf55f 31 0xf3b283a05380f372d3623342831282c01270a1f021908180211461b013302]⟩,⟨2,0x97d524ba9ee914ba848b24,0x111011000021,[.raw 2 0x3575ffd 6 0x13302013402]⟩,⟨2,0x2cab0a82e9670ea435f8b4,0x10201001011,[.raw 2 0x3dfdf75 27 0x13c01380137013401310a053c052c0a220618020e020d0a0b0a0f]⟩,⟨2,0xa51c15670ff7093c343c00,0x1000210111100,[.raw 2 0x1ff755f 25 0xf3a05350a310a2c1e24142304190e1802102813013c020904]⟩,⟨2,0x52e3a393b7e687d0c1defa,0x1100100111102,[.raw 2 0x17df55f 31 0xf3c0f3a0f370f3614350a340a310a2c32220221021d0611140b281b013802]⟩,⟨2,0xb468cefce42ea3857a8d28,0x110102001001,[.raw 2 0x35dff7d 27 0x13c0137013106053805340531052c0a2302190418040e0a010a13]⟩,⟨2,0x285741a082a6a44a13f262,0x1120010001111,[.raw 2 0x17f7f55 31 0x13a020b042d3b3238053414320f310530052f322214200c1d021906184b19]⟩,⟨2,0x21752e233c2e5ce514cf596,0x1010020001111,[.raw 2 0x1dfff55 21 0x13a020a3c0a330531052c0a23021908180a0b0a11]⟩,⟨2,0x1125b5adb6e3a197c92c164,0x1010010001112,[.raw 2 0x1df7f57 10 0x13a020133012f012c06]⟩,⟨2,0x42308ffb3e198dabbc602c,0x1021010111100,[.raw 2 0x1f7755f 19 0x53205310220021a02180216020d0a0f013c02]⟩,⟨2,0x4115210338ee068996948a,0x102111100,[.raw 2 0x3fdf55f 16 0x138013701340131012c0a0133020c04]⟩,⟨2,0x2bb47e8e07450edc448d1ae,0x110101210000,[.raw 2 0x35dddff 23 0x1e3c1e323c311e2c01293c220a200c1955110137020104]⟩,⟨2,0x270ef39a21a2fbd5a5e23c,0x21101110000,[.raw 2 0x3f5d5ff 31 0x2d3b3238053414320f310530052f322214200c1d021906184b19013a020b04]⟩,⟨2,0xe58d3046a89045b1be54,0x10210001111,[.raw 2 0x3df7f55 8 0x13002013b020b04]⟩,⟨2,0xa8218d7ff68127381da4da,0x10110001112,[.raw 2 0x3dd7f57 8 0x130020136020b04]⟩,⟨2,0xbade10e0b7fa274944f6bc,0x10110201110,[.raw 2 0x3dd7f57 20 0x1390238013701340131012c02220e0136020b04]⟩,⟨2,0x1ccdc05fb5b66e6a31471a,0x1001210110110,[.raw 2 0x1f775d7 33 0x53c053905340532052d052c0a22041d04190a18020e14011419013c0137013106]⟩,⟨2,0xb74dd1091819e72948572,0x21011010011,[.raw 2 0x3f75df5 18 0x138020404013c0137013401320131020b0c]⟩,⟨2,0x4b129ccc1b3b3365c9b3e0,0x1021100111000,[.raw 2 0x1f5f57f 29 0xa3a193805362d3437325031412f01273c22041d080d28095a19012d02]⟩,⟨2,0x1442a03a083b78bab908a78,0x1101001110002,[.raw 2 0x177d5ff 8 0x136020b04013002]⟩,⟨2,0x5211c66397d3fbe2062c64,0x1001001210001,[.raw 2 0x1f7ddfd 14 0x1360201390138012c022202030a]⟩,⟨2,0x5ecf8d995f563dff2270a2,0x1001001211001,[.raw 2 0x1f7dd7d 14 0x13602030401390138012c022208]⟩,⟨2,0xbfe3ae3d60916ad8975760,0x120011000111,[.raw 2 0x37f5fd5 29 0x12d020a3a193805362d3437325031412f01273c22041d080d28095a19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13819.length) := [(0x20a0861d9be407eea7e736,11,40),(0x12e25c291021d7492cc8480,13,18),(0x2f15682c0f4eb7062b4779c,13,25),(0x2d268af355216414e920dc8,13,53),(0x12a988f1dcaaf136e8fe758,14,16),(0x2a87a089b72dde4a6d89056,14,45),(0x4642e8f3d49bf31522c7352,14,51),(0x2d44c76bbf745d6527ec08c,16,16),(0x4816b90a75c64d680382b10,16,26),(0x1c7ba006a03df2889b02bd8,16,33),(0x202e07f91df573241a335f4,17,19),(0x49005ed8bf14030e93fbc4,19,19),(0x36e335615840e52960b9bf0,19,54),(0x2175bd7a6f42940da312aa0,20,44),(0x2aa7487d21447eb4237843a,22,55),(0x923ec5b773adb8e28d80f3c,23,50),(0x63647e1a14ff2f217a3ea3c,24,24),(0x1d4251b9cc129f1d988afc,24,38),(0x3f6c49da09fd6d1ba4ea4e,24,39),(0x197f1d19cd0316fca47026,24,40),(0xd62699cb7360b544244138,25,25),(0x285042e8b3a55e583029160,25,26),(0x3868b71526299ae3a160270,25,29),(0x2a555a7b870cc8b7f389fa,26,39),(0x1b742c8114f35248c6689e,26,40),(0xbb5a40ad52b2dc6de83f4ee,27,49),(0x2602d1b02a246c8b7bf61be,27,56),(0x202c3e57ab23684e8567a4c,29,30),(0xd90a6964d9c8dfbed9e34,29,31),(0x9894650aea81b719513278,29,39),(0x28693b651b81f2a9c7386,29,40),(0x165bcd46a481f74f20b2ba2,29,44),(0x1d7c75c7b68392d715a13d4,31,49),(0x75ba1ef40aa339d9520a95a,31,50),(0x31045ca746581b971329ae8,32,52),(0x3c9451e1ba339773b854820,33,44),(0x43ce92eaa93f350b7e346c,33,45),(0x256b6aba61e504e79a3d5ee,33,49),(0x686874a3c457b38a7e1b0,34,38),(0x151e948a46d0d5aa1859f4a,34,40),(0x1696cc9de040e401bd3fe22,35,41),(0x863f59a0b565468fe0b37e,35,42),(0xabb0581ba175999552b348,38,44),(0x11d5b06c95d3b21492767c5,38,52),(0x8d47ed8b91fea5f21fa8b1,38,55),(0xe059684749da7456e19fc8,38,60),(0xa52d4f137f72bc4ab1cfe6,39,44),(0x5e0dc36cb0c3f51fcf3a49,39,45),(0x1510816311e647677e1c5be,39,49),(0x1ce01f740b41e6b488e0794,39,50),(0x8dad49542ee2b1e59a1baa,39,58),(0x2336ae1ebef2ca1c5d13c01,40,49),(0xf3374efb49bf235afbd4b,40,55),(0xe554bc5cb75dae27aacf79,41,44),(0x65aeed64e70c8cc64550ad,41,49),(0xa0badb50bce4e657ee176a,41,55),(0x7233fc0dfad3d7bbd23144,41,60),(0x4ff0dabd4bee0c8c82bfa8,42,44),(0x1c7415df51d296e99f4744,42,49),(0x54b8b84230740143a22862,42,50),(0xf241f1b006e669da303b5f,42,56)]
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
theorem conclusion : AffineWireTree.Solves t13819 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13819

namespace W113Vega13.C00.N13820
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13820
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13820.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x52d71a36bdb394323dd38,0x1000120111100,[.raw 2 0x1fdf55f 23 0xf3a05350a310a2c1e24142304190e1802102813013302]⟩,⟨2,0x4621c7a03e196a55f75b6,0x1120100111100,[.raw 2 0x17df55f 27 0x53a0535053414321e2e052c50220a210611020f020e3217013802]⟩,⟨2,0x196205a758c66e3d3e1b2,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13b020304012d02]⟩,⟨2,0x859aed3451ebd687d3a08,0x110101020011,[.raw 2 0x35ddff5 23 0xa3a0a31052d052c0a240a22061d021902131413013c02]⟩,⟨2,0x369a84d03223316d2c08,0x1001010121100,[.raw 2 0x1f7775f 23 0x13c020a3a0a31052d052c0a240a22061d021902131413]⟩,⟨2,0x47cf1939b37b361c63e46,0x1101100111002,[.raw 2 0x175f57f 12 0x12f020b04013a0138012c06]⟩,⟨2,0x955c3b7cd43944d87ecca,0x2010010001111,[.raw 2 0x3df7f55 8 0x13a02013b020b04]⟩,⟨2,0x926d1d622eb717a3270,0x1020010001111,[.raw 2 0x1ff7f55 35 0x13a02323b323301e13201fa3101e12c07290827039023642201aa1d501c501805a319]⟩,⟨2,0x29d00e31e1ea032a2b300,0x1010010001211,[.raw 2 0x1df7f75 8 0x13a02012c020904]⟩,⟨2,0x37c1fdf0e19d28df35136,0x11021000011,[.raw 2 0x3d7dff5 21 0x138020a350531052c0a230219041804100a0b1411]⟩,⟨2,0xdfc580d9f3eec35386da,0x2101101110000,[.raw 2 0x375d5ff 8 0x13b020b04013a02]⟩,⟨2,0x7482d0034ecf96a704dfa,0x110121000011,[.raw 2 0x35ddff5 8 0x133022404013c02]⟩,⟨2,0x79b02f9e8de737f65b442,0x110110201100,[.raw 2 0x35d7f5f 18 0x139013801370131012c02220c0136020104]⟩,⟨2,0x2b5cd7a4ec8547840b6ce,0x110110001112,[.raw 2 0x35d7f57 8 0x130020b04013602]⟩,⟨2,0x205203faf00899465373a,0x110101012000,[.raw 2 0x35dddff 8 0x131020137020104]⟩,⟨2,0x25b79e15fb4d5d5b5fd40,0x121101110000,[.raw 2 0x375d5ff 35 0x323b323301e13201fa3101e12c07290827039023642201aa1d501c501805a319013a02]⟩,⟨2,0x4062e369132d021f04736,0x1001002110001,[.raw 2 0x1f7f5fd 12 0x1360201390138012c020308]⟩,⟨2,0x3fbaab8b65c928eb12ef0,0x1001010101102,[.raw 2 0x1f7775f 23 0x137020a3a0a31052d052c0a240a22061d021902131413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13820.length) := [(0x36f2c172033bd772cfbbc,13,55),(0xc17c5ca57c466d6c5ecb8,13,58),(0xce87880ac370182dd95a0,14,51),(0xb7d013d283d0c90fd98e6,14,58),(0x1aefda0971304b3fa1d6b8,15,34),(0x142905cf7d9dcce5d800c,16,29),(0xd774c01e28493d8090dfc,16,33),(0x16b736caab34ca9fda8e0,16,34),(0x5f6d343220f2730725b28,16,55),(0x359941f78527d80e9f4e8,18,54),(0x26f9348ce4f07ca2b258,19,29),(0x690ccf633a110431e4a9c,19,44),(0x888f98ccd715ecc6c5d32,19,54),(0x1a743e4163457edee30530,20,34),(0xb084a723baa5df993e056,20,49),(0x3ac854f80042c4010f08e,20,56),(0x33219e498a26d34dd4996,21,56),(0x1d0e31a81736cf161c164,21,58),(0x57463a833579e24d70488,22,34),(0x453c3214225b4afde747c,22,58),(0x5dcc29439a494948c19e2,23,49),(0x6c8e7da9d8887c3c0c714,24,24),(0x2a57992a22d831be55f980,24,35),(0x13283e1b277383f033761c,24,44),(0xb710a2c50a8b1086d753a,24,49),(0x8699bb26a2566584b5ca4,24,55),(0x1a63ddd8cded9b6431074,25,26),(0x147ceb9e248f6195e10904,25,54),(0x213fcef6731bf1be31a96,25,55),(0x87463e25de8c5d2df96d8,25,60),(0x31b949ff6292c9e661b78,27,44),(0x14ecacecc3fe20290d448a,27,49),(0x8289eed2605114012beb4,28,34),(0x4d90df60e445aecf2af8,29,30),(0x1a77866563727512835f60,29,36),(0x9068df34adbc68be5a84,29,39),(0x251bd9230562925fdfa872,29,44),(0x1ff64774e1af2ec0f84ef2,29,51),(0x221671931fb909fd4be8e,29,56),(0x3f92fbc49522932390af0,30,58),(0x16ebf65adb27747895a720,31,49),(0xf0dd152635f4c0ed713b2,31,50),(0x1ec1535a666d957ad6b7a,32,52),(0x95ae4abd6cc4d0efe94c4,32,58),(0x7ab471e5431dd771d6a1c,33,36),(0x141760a85b9f49a675e486,33,49),(0x3172b6638082e1352a960,34,40),(0x1133e704830eb0b872d3a,34,42),(0xce392fee9dbd33f6c5f2,35,41),(0xbd558ed7c69bced35b224,35,53),(0x1fc5474e918b0f961ac80,38,49),(0x18232949b1a55e6bbbc8c,38,52),(0x27d3b9cb2058cd7ff4e36,38,55),(0x406369e0778fba3436a4,38,56),(0xfd93f2531a740883bca,39,39),(0x3c90ccddac07db0b2bced,39,44),(0xa975b1f10968bc56b819,39,50),(0x172ccc032e885cd83dbb5,39,55),(0x6df1139ea283b1705561,39,56),(0x31b05776d76a461da4a69,40,49),(0x59d9eed731840638037e,40,55),(0x30f40297c3f6c69c7b8e,40,58),(0x10c0a8f9a8615bc5148ad,41,49),(0x1d20ff9671f367956ad98,41,52),(0x2d5e8ebd9f142a74651,41,56),(0x1538cf367e5b18fe72d1e,42,56),(0x1c2dadc39376283ef8f153,45,45),(0x23a4c764102cdafef63871,48,50),(0x95e26d2f71b05e9b64c63,50,55),(0x297c74b08946bf8919143,50,56),(0x8439d465a8645ab62e84a,52,54),(0xecb07d3d52d8d6794017c,52,59),(0x38b0e67a983c5cc060d1f,54,54),(0x286e7695e9c2a2fbef893e,56,56)]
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
theorem conclusion : AffineWireTree.Solves t13820 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13820

namespace W113Vega13.C00.N13822
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13822
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13822.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x6c6f0402adae21cf6,0x1100120111100,[.raw 2 0x17df55f 21 0xa350531052c0a230219041804100a0b1411013802]⟩,⟨2,0x492e793e39ef74b6,0x1120100111100,[.raw 2 0x17df55f 23 0x53505340a320f2e2822042102200211020e1913013802]⟩,⟨2,0x2c84c251053095c64,0x110102001110,[.raw 2 0x35dff57 27 0x13b02053805371936053505320531142d052c01280e1908183c17]⟩,⟨2,0x4496b991fd07e27e0,0x120101011000,[.raw 2 0x37ddd7f 39 0x1310201c8364b3502933404a6327d3002de2d102a092901fa22018c1d6e1a029816140d0a941b]⟩,⟨2,0x8d0470bf8e0c1d39a,0x110101012000,[.raw 2 0x35dddff 8 0x131020137020104]⟩,⟨2,0x273a63f87d331e550,0x1001102111000,[.raw 2 0x1f5f57f 14 0x13a013801370134012e0a012d02]⟩,⟨2,0x917afd3425fd33c60,0x110110201100,[.raw 2 0x35d7f5f 18 0x139013801370131012c02220c0136020104]⟩,⟨2,0x3849cd3fbfc14ac4,0x120101011001,[.raw 2 0x37ddd7d 12 0x131012f012d060132020104]⟩,⟨2,0x282bd887ddafa85a6,0x21011000011,[.raw 2 0x3f75ff5 23 0x13802053505340a320f2e2822042102200211020e1913]⟩,⟨2,0x4d2c0291d31aee16a,0x11021000011,[.raw 2 0x3d7dff5 21 0x138020a350531052c0a230219041804100a0b1411]⟩,⟨2,0x187c7b906b42b9c68,0x110110001112,[.raw 2 0x35d7f57 8 0x130020b04013602]⟩,⟨2,0x4e95c8259547ce328,0x1010010201111,[.raw 2 0x1df7f55 10 0x1300223020c06013a02]⟩,⟨2,0x21623edb059c63f94,0x1001012110001,[.raw 2 0x1f775fd 27 0x53805371936053505320531142d052c01280e1908183c17013b02]⟩,⟨2,0x1a514c77ddbb44952,0x1021010110001,[.raw 2 0x1f775fd 25 0xa38143605350a320a310a3028220218020f060d1915013b02]⟩,⟨2,0x1743c957422e3c5ba,0x1001010201101,[.raw 2 0x1f77f5d 29 0x13702143805360f3405321e31192c0a2428230a22101d081910103219]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13822.length) := [(0x19d0302f6268c63fa4,11,24),(0x3c4cc47f673368b250,11,29),(0x76777808091247ee4,11,50),(0x278c709aec39df0f7c,11,53),(0xa7db411b2a8f3b12,15,49),(0x9db3b9ea2847fe762,15,55),(0x1160837e488e64b370,16,34),(0x16548c767e6cb74924,16,48),(0x174bdd45a7f358da9c,16,49),(0x17b2b370b1bcb7b3a6,16,50),(0x2f7ad54b57715fe40,16,53),(0x6391b558e5faa6ab6,16,55),(0x81bac32f464274362,17,55),(0x60fb228730f7c5de,18,49),(0xacf8180efd8816eac,18,52),(0x92cf708df7cc20448,18,53),(0x4a8365a8fe4565386,19,52),(0x166ca004c36ff43c10,20,34),(0x1166eeb28ff383b9f8,22,36),(0x1e180df9feae19916,22,53),(0xe9497fb2b98846fa8,22,55),(0x526ed5f8d9cc0513c,24,34),(0xe70ca7ebd52496380,24,49),(0x7d9f10053fc9857b0,24,52),(0x59897f1990181f2c4,24,54),(0x8f3955c12ae11f3ba,24,58),(0x12c626338eb4d1d574,25,50),(0x1b0b65cd7d2d632d5c,25,52),(0x50c87f59852fb8a5a,25,54),(0x75c6acde7591f9d34,26,34),(0x75ea36a1a255f3a04,26,47),(0x453070155c0be4ed2,26,53),(0xc44357c5ee4d7e138,26,57),(0x149fe381b8f8814f0,28,53),(0x251c8f56bd5e9870e,28,55),(0x16ea0271a1a3152cb4,29,36),(0x79134002d6d7ac3fa,29,44),(0x2819b86ae6d05d390c,29,55),(0x496ae462c8f6e569a,29,58),(0x1b36d6bd297889c5b0,29,59),(0xdb2a3878b71f63028,31,34),(0x233d05ea10f23c66,31,49),(0xb502fce453ec9cc1e,32,49),(0x4c621f2ca86c70c6,32,55),(0x22d1de0607cd6f6cbc,33,36),(0x8f268bb5a68329772,33,49),(0x15ce217c2367a6a70a,33,57),(0x38b4baa1c736b18a,34,39),(0xad870d8f452d08a8,34,40),(0x247498b44945b0ecc0,34,53),(0xbdfe1cb37d5e3da0,35,47),(0xa23f5a466dc6975ca,35,57),(0x640a78f01eefa4023c,36,50),(0x9e622ad542bf5df4c8,36,54),(0x129098795802f93792,36,56),(0x5ecd661aaad81704,39,50),(0x426b11dc288fd5ea,39,53),(0x20e7e360ae8e325ed,40,49),(0x51041021065683b2,41,52),(0xcb91c81bac0d9075,42,49),(0x1d5ec788d1b5754fb,44,47),(0x1a8542b89cf7e1659d,44,58),(0x1799e20db362c67ec2,44,59),(0xaa3eaa3ddfe6e74c2,45,48),(0x162b524417e2c65d82,45,57),(0x17a64b6ca0c89887e7,48,48),(0xe98bff394e993b42,48,49),(0x13d113d0b5bdc7f173,48,59),(0x19c5aafe4b9e1013f1,50,51),(0x4c23edadfe1f8ec67c,50,55),(0x873259d1a23dd9723,50,58),(0x4d3402bd601b39593d,50,59),(0xcdd471987092ba96e,52,58),(0x6cd151b28e6d7a53a8,54,56),(0x2d2311b1740604c2b,54,58),(0x46143302fbf278d6cd,56,56),(0x2ab447eeabaace95d5,59,59)]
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
theorem conclusion : AffineWireTree.Solves t13822 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13822

namespace W113Vega13.C00.N13823
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13823
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13823.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x34021fa0a3eec5e92,0x1120100111100,[.raw 2 0x17df55f 23 0x53505340a320f2e2822042102200211020e1913013802]⟩,⟨2,0x326382ba00b36ccbc,0x1000120111100,[.raw 2 0x1fdf55f 18 0x13b01390138013701340131012c0e013302]⟩,⟨2,0x4f129d0af74569b06,0x1001102111000,[.raw 2 0x1f5f57f 14 0x13a013801370134012e0a012d02]⟩,⟨2,0x41f4acf2598af26ec,0x1001120111000,[.raw 2 0x1f5f57f 18 0x13b013a013901380137013401310e012d02]⟩,⟨2,0x2f854ee7938d2e0e,0x120101011000,[.raw 2 0x37ddd7f 31 0x1310201af3b01af3402933201af2d0b2a04292821461d281a01b41605d515]⟩,⟨2,0xa3c20a0f0d5e9ce,0x110101021000,[.raw 2 0x35ddf7f 32 0x131024b3b46342332232d232c012a101d0e1b361a02190210040e0a0d01af1b]⟩,⟨2,0xa20438326c8af95e,0x1102111000,[.raw 2 0x3f5f57f 16 0x13a01380137013401310a012d020c04]⟩,⟨2,0x186abe8ffacaa09fa,0x101101210000,[.raw 2 0x375ddff 10 0x13a0201300223020c06]⟩,⟨2,0x94fa4bbe6c535acce,0x110101012000,[.raw 2 0x35dddff 8 0x131020137020104]⟩,⟨2,0x1020fe5cc4014dc12,0x111021000011,[.raw 2 0x357dff5 18 0x13302013b01390138013701340131012c0e]⟩,⟨2,0x112cd3c2ffda45108,0x21011000011,[.raw 2 0x3f75ff5 23 0x13802053505340a320f2e2822042102200211020e1913]⟩,⟨2,0x54e39cee3a150e9b0,0x1010010201111,[.raw 2 0x1df7f55 10 0x1300223020c06013a02]⟩,⟨2,0x2a8578c263009398a,0x120101011001,[.raw 2 0x37ddd7d 12 0x131012f012d060132020104]⟩,⟨2,0x3d7b91aceb409bcfc,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x13b0201390138012c020308]⟩,⟨2,0x32d8c4bf83e353cd2,0x1001010120001,[.raw 2 0x1f777fd 10 0x13b0201310202020106]⟩,⟨2,0x1db5d1cf73f3ce346,0x10110201110,[.raw 2 0x3dd7f57 20 0x1390238013701340131012c02220e0136020b04]⟩,⟨2,0x1945deff1d81604ee,0x110012000111,[.raw 2 0x35f7fd5 14 0x12d02013a013801370134012e0a]⟩,⟨2,0x449e8cd17780f1fee,0x110110201100,[.raw 2 0x35d7f5f 18 0x139013801370131012c02220c0136020104]⟩,⟨2,0x1f81b9d50723b2e76,0x1010012001111,[.raw 2 0x1df7f55 14 0x13801370134012e012d0a013a02]⟩,⟨2,0x53ea539973fcf31e,0x110110001112,[.raw 2 0x35d7f57 8 0x130020b04013602]⟩,⟨2,0x15f895e3bf004e25a,0x110112001110,[.raw 2 0x35d7f57 12 0x1390138012c020308013602]⟩,⟨2,0x3bc6f647ff53918e,0x1001010201101,[.raw 2 0x1f77f5d 29 0x13702143805360f3405321e31192c0a2428230a22101d081910103219]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13823.length) := [(0xedb2c439c341102e0,11,14),(0x10b4ff50803777c834,11,57),(0xa214ee5cce929b682,13,55),(0x560e314da136542ee,14,51),(0xbf6bd1b3970483f76,14,57),(0xf53043ba6e42d7bca,15,55),(0xa64acef368d4b880,16,29),(0x7b102714efc722078,16,34),(0x112ca45372f3f57d96,16,48),(0x5ec3acab13a928686,16,49),(0x26bce44cdb9bb99ac,16,55),(0x3e71ba182448adafe,18,49),(0x852197737a24fa91a,18,59),(0x1ba0b6dba3a3287298,20,34),(0x17253d992d4e9b616,23,49),(0x581c5bc134d6f53ec,23,52),(0xe1e7c3ceb245bdea8,24,34),(0xc5e554002470f483c,24,35),(0x12a9adf28fae9e2aa6,24,49),(0x261782184591ee4cc,24,54),(0x6a8cc221077da5d20,24,55),(0xcc857e158b6ac9712,25,59),(0xb53ed892dd09a6aae,26,47),(0x127e15584961101d52,26,57),(0x6fdf7ff3c477b2274,26,59),(0x4ad055b480fd39118,28,34),(0x3aeb8e82d72cfac04,29,35),(0xb61fc9ac6b4133984,29,36),(0x4258da60f96b8d384,29,44),(0x6a38dacb6a1f64d20,29,45),(0x49129cd94ff90dc6c,29,55),(0x6391c034238c1737e,30,49),(0x278561ba3fa4307bc,31,49),(0x147d67cf26b0010776,31,50),(0x21032f72404faf460,32,34),(0x1bdc263dcd76f2b08,33,36),(0x5e09beae5ce7a3f2a,33,49),(0xb4489a119b17dcf86,33,57),(0x90ea0e887bcb53378,34,48),(0x17a20948e165dd32fc,35,47),(0xfc2b2609f39e613f2,35,50),(0x6a78f8974729ca3ff8,35,57),(0x12673ca1f4bf53bae0,36,48),(0x33885949af8b62dbb,38,52),(0xdf882292c8a2cb42,39,44),(0xd9e9310ddfe9e343,39,49),(0x236bdf651067a7e22,39,50),(0x21266d58845b9e86,39,52),(0x4900aae43c1cbf8d4,40,49),(0x8b67cc409d63641d,40,52),(0x1df74e482969a3d44,41,52),(0x1416a3e89cf233202,41,55),(0x185363e28ce423aad,42,49),(0x9d80e36865c87290,42,56),(0xe70f5ff7a74f0290f,44,56),(0x20e0cc8e000a14d519,44,58),(0x11cce56940a0ca37e,45,56),(0x64af5e4d39020fe06,46,52),(0x598ba2d4a0bbb0a28,47,52),(0x1db8be5d51a40f4af5,48,48),(0x1755b356359c12b4fa,50,51),(0x2a7a84abd9390f42a8,50,55),(0x10ce0f93251a822308,50,56),(0x68c5ae783acb514fe,50,58),(0x2877e6f1286ae3e918,52,52),(0x147bbfb25f4bc718c8,52,54),(0xd57d1fd84db394c9,55,59),(0x23a41b4dc28572826f,56,56),(0xe8cde7f70b8c67740,58,58),(0x144d6d5c111aded063,59,59)]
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
theorem conclusion : AffineWireTree.Solves t13823 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13823

namespace W113Vega13.C00.N13826
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13826
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13826.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x159c66dc4d057387322c,0x1100120111100,[.raw 2 0x17df55f 21 0xa350531052c0a230219041804100a0b1411013802]⟩,⟨2,0x423156c84f0d6d0be94,0x1120100111100,[.raw 2 0x17df55f 23 0x53505340a320f2e2822042102200211020e1913013802]⟩,⟨2,0x573560eaa730b56d212,0x1020100111100,[.raw 2 0x1fdf55f 31 0xf3a1939053705352d34323223310a300a2f052e08210416080f411b013302]⟩,⟨2,0x15a3ba7355fe1aba046,0x1100102111100,[.raw 2 0x17df55f 31 0x53b1437053514341e2e0f2d192c0a23021e04190412081102103c1b013802]⟩,⟨2,0xca649ab5d3ea16c03e6,0x110102001110,[.raw 2 0x35dff57 32 0x13b024b391938193732364b354b32192e322d192c032802265a19141702de1b]⟩,⟨2,0x15f9e2a751ed1b8d9d60,0x110101001210,[.raw 2 0x35ddf77 27 0x13b020f390538143505341432052c0a22021d041a0219020e1e17]⟩,⟨2,0x5203f58cbf2b112768a,0x121011000011,[.raw 2 0x3775ff5 31 0x133020f3a1939053705352d34323223310a300a2f052e08210416080f411b]⟩,⟨2,0x1b73ca0723ed7f187f7a,0x11021000011,[.raw 2 0x3d7dff5 21 0x138020a350531052c0a230219041804100a0b1411]⟩,⟨2,0xd3d89fcd8c0c5f7590c,0x111012000011,[.raw 2 0x3577ff5 29 0x13302143b0f390f3705360f340532142e0a2d052c1424041906181e19]⟩,⟨2,0x16947ee938ea763d4206,0x120101010011,[.raw 2 0x37dddf5 33 0xf3a0f39053514341e3105301e2d282428220221121d0419060d501b0132020304]⟩,⟨2,0x1e07eb2e9f0e1d457c62,0x120101011000,[.raw 2 0x37ddd7f 42 0x1310202de3a01af3901af3409973201af3002de2d1a2a132902de227821018c1d03901a02ca1610ff1b]⟩,⟨2,0x34c679a5d24a4e5519c,0x110110201110,[.raw 2 0x35d7f57 25 0x53b0a3305310530052c1422021e021a021804101415013602]⟩,⟨2,0x161658636b8777a052f2,0x10110201110,[.raw 2 0x3dd7f57 29 0x53b05390f38053405310a30052c0a230a220418061014170136020b04]⟩,⟨2,0x9321ae50319e72eb54,0x110110001112,[.raw 2 0x35d7f57 8 0x130020b04013602]⟩,⟨2,0x1b4b976c559f60adff6,0x110201001110,[.raw 2 0x35fdf57 23 0x13b020a3a0a390538053505330a2414220818020d0f13]⟩,⟨2,0x27d05c56b890d6b862c,0x1110110201100,[.raw 2 0x15d7f5f 35 0x193a0390373235643203a931322c0d2a022832220a1f01c810780f06eb190139020104]⟩,⟨2,0x1125488c791f349b590c,0x1001010110201,[.raw 2 0x1f775fd 27 0xf390538143505341432052c0a22021d041a0219020e1e17013b02]⟩,⟨2,0xdb6137792ee2bd1ea72,0x1001012110001,[.raw 2 0x1f775fd 32 0x4b391938193732364b354b32192e322d192c032802265a19141702de1b013b02]⟩,⟨2,0x1974e9bf80c38918a58,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13826.length) := [(0x1bafe1cade8e76a29f44,11,26),(0x5e7fd940db310c34e20,11,27),(0xe2f49909314215621d4,13,25),(0xed74b7302a7df362ddc,13,52),(0x37fb790c3d213f73f86,13,53),(0x1f8fa084d03b995abc6,13,58),(0x809b94cabf8a8bd2c80,14,16),(0x60badf2e14cb07a14a4,14,55),(0x7b217c7538ee4c1f63d0,15,34),(0x2a717f2596bb87434ea4,15,53),(0x32f6e852ce25fa8425c,16,26),(0x20edfc444f115a40d4ae,16,48),(0x83900af5c5c7b83064c,16,53),(0x2b53d29346b089b4ffa4,18,24),(0x59431ed014678dfcc9d6,18,53),(0x3a6babe69f64f2ef18fa,19,57),(0x14ff3fa4286f1dcfc838,21,58),(0xda4aa1082728e8f1a3e,22,53),(0x4d09a52bf51fee0acb22,22,55),(0x379cca5731f0e1dd91dc,22,58),(0x1f4456add0f38d14c788,23,34),(0x3860a3248d8ea1eac13a,23,50),(0x435aae647a906372d264,23,57),(0x2c1ad21a1f4345cae4e8,24,34),(0x102823e7ef59dec9c0a0,24,49),(0xf9441bbab58edcbea5c,24,55),(0x1d05804b3cc387eef71c,24,57),(0x29765aca94b9c1eb27a4,25,50),(0xa42bc584df87cef166c,25,52),(0x4f5f24770b13fb06168e,25,58),(0x993bf5c0d48c62366830,26,34),(0x105d17353eb2426d64aa,26,53),(0x643bac04a722fed83f06,27,55),(0x19142cfd8b263220b30,27,59),(0x13b376b5d4487efb1d8,29,36),(0x234ea07a9e4dbd316ae,29,39),(0x68ec625a6c88f55da8de,29,44),(0xb0d936847a78fc496d0,29,49),(0x5c6888ee5a8554972168,29,53),(0x1abb2ce0373746aa7c0a,29,55),(0x38efe1e13e5d0a9b5e38,31,34),(0x2547c6ec5ee241f38246,31,50),(0xff6fe150d229c45edc8,31,59),(0x2a665df36ff9f3c81d12,32,49),(0x4081fa81eb38f2280992,32,52),(0x216d7661e2d4bd28ad44,32,58),(0x3e5bd52940dff5bf8624,33,49),(0x26eae20e1dd9897fccd6,33,58),(0xcf6d50fa5e8155e1a96,34,38),(0x448140118a666652d42,34,41),(0x1dca64511449c7a2c11b4,36,50),(0x2ce643fded4584c69ba,38,58),(0x399a581cb0530a6226d,39,44),(0xa8e56e9b88b46a84ce8,39,50),(0xc6ad44fb20ebc550ea,39,59),(0x8a1c90dd520d466b92a,40,49),(0x1227385638903e87c93,40,58),(0x752a9af274b0882622,41,57),(0x54804725d270d9c96b9,42,49),(0x3f90fbe93c52d30d4b8,42,57),(0x96a0e80518e15aaaa38,42,59),(0x4d10bb4a4718ee28c754,47,49),(0x4c4caf9819e5c976599,47,57),(0x1a040db3076664d8f968,48,48),(0x823f85bed25b71d9333e,48,49),(0x376b4d8b125cf8a03f60,48,50),(0x336bc6b42b02ede20da8,50,52),(0x63662ee3bd4e994f76f4,50,55),(0x1ef9858a1bd60c49ba8a,51,51),(0x45e3ebf60cfd570564ec,53,53),(0x2768e73fee8000e3dd63,54,58),(0xcddaeb896f3c485d2b47,56,56),(0x57ebd713c5fa98f32956,59,59)]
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
theorem conclusion : AffineWireTree.Solves t13826 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13826

namespace W113Vega13.C00.N13827
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13827
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13827.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2e20974ad877de08b34,0x1100120111100,[.raw 2 0x17df55f 21 0xa350531052c0a230219041804100a0b1411013802]⟩,⟨2,0x4d0bb96680cdfe5064,0x1120100111100,[.raw 2 0x17df55f 23 0x53505340a320f2e2822042102200211020e1913013802]⟩,⟨2,0x22496aeea8468ed2338,0x1000102111100,[.raw 2 0x1fdf55f 14 0x13801370134012e012c0a013302]⟩,⟨2,0x3e67a9b4e6794ef1a84,0x120101010011,[.raw 2 0x37dddf5 27 0x53b053a05340a310a2d0a240a220221061d021919150132020304]⟩,⟨2,0xe2a3cbdce33ef87a48,0x110101021110,[.raw 2 0x35ddf57 10 0x1310202020106013b02]⟩,⟨2,0x9aa79d3390c7bdcf80,0x111012000011,[.raw 2 0x3577ff5 14 0x13302013801370134012e012c0a]⟩,⟨2,0x2993fa693c75817b07c,0x11021000011,[.raw 2 0x3d7dff5 21 0x138020a350531052c0a230219041804100a0b1411]⟩,⟨2,0x223c3b634f7f54ee830,0x1001010120001,[.raw 2 0x1f777fd 10 0x13b0201310202020106]⟩,⟨2,0x19a4e4b0a89375fbc6c,0x1001010210001,[.raw 2 0x1f77dfd 31 0x13b02143a4b390f3737343231322d07270a23019622202102200a1f018c19]⟩,⟨2,0xe3fe4a0fa90afd924,0x120101011001,[.raw 2 0x37ddd7d 29 0xf3b1e3a1e391e370f350f335a310f3001281e22162173170132020104]⟩,⟨2,0x9688e2938facc6fc14,0x110110001112,[.raw 2 0x35d7f57 8 0x130020b04013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13827.length) := [(0x4549b4ebd7373de3370,11,14),(0x59af7c04272865cfdf8,11,17),(0x1e809206e2a398c183f0,11,24),(0x10ac118c83f88d8958c8,11,26),(0x180385390b52097aced0,11,29),(0x1b20d04511d0ea77199c,11,53),(0x3b6374fc782386e9c0,13,52),(0x3d4e14d0437a61ae8a0,14,35),(0x74a336f3fc33f517774,14,58),(0x71c5abb50489e8486e8,15,49),(0x40e1bd42b03a8cb362a,15,52),(0x57cfede71030e26d68,15,55),(0x196f7b0e9a5c1a5e240,16,34),(0x1d84e752e538d04f7e8,16,50),(0x4102f67a3bdeb280238,17,49),(0xadd821023263f935d70,17,52),(0x22d4cebdf42e84dac20,18,49),(0x20106f8e33b75f8bca4,18,52),(0xfdb087e5a27da6320e,19,52),(0x456d45018a9eaf43d7e,21,52),(0xb95071a02c9e1f7138,21,55),(0x1e32cd3bf42e612e8c8,21,57),(0x8bf6c3c150daa850d58,22,52),(0x81a979bea51014e060,22,57),(0x1bf7182caa50512bb8,24,34),(0xddb0756a3ca4148b890,24,36),(0x2085514526813ac42d4,24,55),(0x696479c210902e37be4,24,57),(0x18068e7f6d867470168,25,34),(0x1c529adfed0ec84f954,25,58),(0x3f221bc5a77bab10890,26,55),(0x1012bdd1b934de957364,26,58),(0x7222117f429c0ea74d8,27,55),(0x283844a054f6f93e58,29,39),(0xdc91b6ff4999b57b6c0,29,44),(0x5959256e8cff895ed74,29,49),(0x10f148dd2e09c1151dc,29,55),(0x929940527434ee03b0,31,34),(0x35ff41bda38b708ecc8,31,50),(0x4861eb0f6c708e14630,32,49),(0x5b859c6f005f0309606,32,52),(0x5a1f5d98f170a0fe34,32,55),(0x1b1556c67f6280c85a0,32,58),(0x6610be12c6a51d770d0,33,49),(0x7e3914f6089db93ee64,33,55),(0x14f6b8a9ef45fc422238,34,36),(0x728e7563a1af2078a0,34,39),(0x1820b11700dc7b80240c,34,44),(0x16e777fab54b2eb33ec8,34,53),(0x2cbe28f84e9896c38e10,35,35),(0x3b070fd2bad9ec31754,35,58),(0x1cb73c1f2c26f70ebd9c,36,50),(0x1a7c7945fc0a484f40,38,49),(0x204bcf1739a1a036394,38,55),(0x285068021cc4434d6,38,57),(0x5a6fbff31c2a02aa4,39,39),(0x7d41819f2b6c941282,39,44),(0xd45349363ed6c6a7c,39,45),(0x2e14eb91dfb7ada8a2,39,48),(0x10e361714726da97b44,39,50),(0xc83c97794d514bc936,39,56),(0x148c3868ebe8994826,39,58),(0x1637cbd1bf4c9ad0d66,41,49),(0x42aa5d0a0adc16fe7d,41,52),(0x94ed1350271774c434,42,49),(0x2007806d5fd812f556ae,43,57),(0x8d20da4bddaa5587990,44,44),(0x1d397a840b73dd29e76,44,55),(0x47d8f067cf604c8134,45,50),(0x180ec24784d6607a8dd4,45,58),(0x9b66ab681c25f383ca7,46,52),(0x718a71ca6e6c73d78a8,46,57),(0xb261a30cf110d99d180,46,58),(0x72c4daab9342a93fe5c,49,53),(0x12fce3f445cced6698fa,49,58),(0x52d48fff4c09b0ed046,50,55),(0x368409042150e73b6c,50,57),(0x100c16aabdacf186b18e,50,58),(0x6a54abadf4b62ee8836,56,56),(0x164fb6527c6445346900,59,59)]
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
theorem conclusion : AffineWireTree.Solves t13827 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13827

namespace W113Vega13.C00.N13828
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13828
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13828.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x29019,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13a0224020c06013302]⟩,⟨2,65753,0x1100120111100,[.raw 2 0x17df55f 21 0xa350531052c0a230219041804100a0b1411013802]⟩,⟨2,0x2f9a1,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,86931,0x10110201110,[.raw 2 0x3dd7f57 25 0x53a0a390a38053405310a30052c0214081014130136020b04]⟩,⟨2,0x24151,0x110110201110,[.raw 2 0x35d7f57 17 0x53a0a22021f021e021d04100f0d013602]⟩,⟨2,47204,0x110101021000,[.raw 2 0x35ddf7f 25 0x131020538053505340532052c0a22021d041a0219020e0f15]⟩,⟨2,0x1b2c9,0x120101011001,[.raw 2 0x37ddd7d 12 0x131012f012d060132020104]⟩,⟨2,45331,0x110101012000,[.raw 2 0x35dddff 8 0x131020137020104]⟩,⟨2,70293,0x11021000011,[.raw 2 0x3d7dff5 21 0x138020a350531052c0a230219041804100a0b1411]⟩,⟨2,59115,0x111021000011,[.raw 2 0x357dff5 10 0x13302013a0224020c06]⟩,⟨2,30,0x1010110201100,[.raw 2 0x1dd7f5f 39 0x73372d3401b432018c312d30142e012702c024081e0a19081712161210028e1b0139020b020106]⟩,⟨2,3306,0x101001210011,[.raw 2 0x377ddf5 39 0x139020b02010673372d3401b432018c312d30142e012702c024081e0a19081712161210028e1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13828.length) := [(3438,0,0),(6963,0,1),(6737,0,2),(7000,0,3),(6657,0,4),(7320,0,5),(6666,0,6),(7067,0,7),(7306,0,8),(6892,0,9),(6982,0,10),(6573,0,11),(6250,0,12),(3361,1,1),(7192,1,2),(6821,1,3),(7316,1,4),(6557,1,5),(7087,1,6),(6842,1,7),(6847,1,8),(7025,1,9),(6659,1,10),(7260,1,11),(7663,1,12),(2756,2,2),(7131,2,3),(7364,2,4),(6758,2,5),(6316,2,6),(7778,2,7),(6660,2,8),(6714,2,9),(7669,2,10),(5964,2,11),(7269,2,12),(3368,3,3),(7257,3,4),(6498,3,5),(7174,3,6),(6869,3,7),(6807,3,8),(7027,3,9),(6728,3,10),(7361,3,11),(7602,3,12),(0x4f701d,3,34),(0x80a09,3,50),(3070,4,4),(7544,4,5),(6976,4,6),(6688,4,7),(7081,4,8),(7119,4,9),(7009,4,10),(6876,4,11),(5649,4,12),(3303,5,5),(7003,5,6),(7068,5,7),(6994,5,8),(6700,5,9),(6550,5,10),(7198,5,11),(7736,5,12),(3292,6,6),(7358,6,7),(6875,6,8),(6865,6,9),(7314,6,10),(6374,6,11),(6839,6,12),(3203,7,7),(6960,7,8),(7050,7,9),(6521,7,10),(7568,7,11),(6659,7,12),(3448,8,8),(6598,8,9),(6954,8,10),(6795,8,11),(7012,8,12),(0x1c8bbb,8,49),(3418,9,9),(7242,9,10),(6873,9,11),(7509,9,12),(3283,10,10),(7541,10,11),(7556,10,12),(2967,11,11),(6459,11,12),(0x4b8f13,11,34),(69700,11,46),(0x257db,11,47),(0x1dd7fd,11,53),(2546,12,12),(0x35421,12,35),(0x9fc64,12,55),(0xf6dfe,12,58),(51216,14,16),(0x47568,15,49),(0x1f139,15,52),(0x2d540,16,29),(0x335a2,16,48),(0x49651,16,49),(0x29528,16,50),(0xc0d80,16,52),(0x66344,16,55),(0xc7fa7,18,49),(0x8d7eb,20,49),(0x4152c,20,52),(0x1dca8,20,55),(0xcb2e5,24,34),(0x85bf7,24,49),(0xa1627,24,52),(0x83bf7,24,55),(0xac2fa,24,57),(0x34cca,27,52),(0x27a6e,29,34),(0xd21b3,29,36),(0x19790,29,44),(48918,29,52),(0x4735e,29,55),(0x22b4e,31,50),(0x1eaa0,34,39),(0x10b687,34,47),(0x91ffc,34,48),(0x7c273,34,53),(0x5ed1a,36,48),(0x1166e4,36,49),(0x37e22f,36,50),(0x1f2abf,36,52),(76725,36,53),(0x16f801,36,55),(0x392369,36,57),(0x2550f,36,58),(41147,39,50),(14009,39,57),(21314,40,52),(29251,41,49),(46407,41,52),(22517,41,55),(0x17773a,43,55),(0xac64e,44,47),(0x8a9d2,46,49),(0xde582,47,52),(0xdf2e0,47,55),(0x193d9a,47,57),(0x45402,47,58),(0x1506d2,48,49),(0x5e86d,48,52),(0x8e817,49,53),(0xf2662,50,51),(0x107ab2,50,55),(0x366d9,50,56),(0x3f5ad,50,57),(0xc239d,52,53),(0x1134dc,53,55),(0x26ede,54,57),(0x2806a,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(91,![7,-15,36,-15,-36,4,7,-40,39,21,4,2,-14]),(33,![38,-33,-10,-33,27,7,1,4,23,-26,-40,9,5]),(0x20e39,![1,0,0,0,-1,0,-4,2,2,-2,2,0,-2]),(730,![17,12,-19,12,15,-1,-1,4,-40,-33,19,-1,24]),(1132,![3,-2,40,-2,-20,7,17,-28,6,9,-11,23,-16]),(6145,![0,0,2,0,-1,-2,4,-1,-2,-3,2,-4,2]),(259,![19,-21,6,-21,27,-18,9,-2,3,-9,-24,22,40]),(10564,![3,1,1,1,-2,-1,-3,2,2,-4,2,3,0])]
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
theorem conclusion : AffineWireTree.Solves t13828 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13828

namespace W113Vega13.C00.N13831
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13831
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13831.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x6670b450589b327c4,0x110102000110,[.raw 2 0x35dffd7 27 0x139020a360535053305320531052d0a2304190218041728031917]⟩,⟨2,0x45063a765a1c34998,0x120101000110,[.raw 2 0x37ddfd7 29 0x1390223360a350a33233250311930142b02285a221c1a0a16060d5f19]⟩,⟨2,0x158d69fb235d53487c,0x110201000110,[.raw 2 0x35fdfd7 34 0x13902553578332331553001cd2f042801aa22061d061a301944182817141003b81b]⟩,⟨2,0xec229c0a1011464f8,0x120101011001,[.raw 2 0x37ddd7d 12 0x13102000401340133013206]⟩,⟨2,0x7004eec07a24cb2d0,0x1020100111100,[.raw 2 0x1fdf55f 27 0x143605351e3428320f311430052f142e1e22062104203717013302]⟩,⟨2,0xa728f1ce6dd91cc44,0x110101021000,[.raw 2 0x35ddf7f 39 0x13102019b390a3601f0355f3402d9320530642d6e2c042a02842201861d02981a01901906aa1b]⟩,⟨2,0x1290fd87119574f84,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x2dd10eab9dda8d2d6,0x1001210111001,[.raw 2 0x1f7757d 34 0x553578332331553001cd2f042801aa22061d061a301944182817141003b81b013902]⟩,⟨2,0x14f757dc15edc07b4,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x4075b0f4caedbb2c0,0x1001012111001,[.raw 2 0x1f7757d 27 0xa360535053305320531052d0a2304190218041728031917013902]⟩,⟨2,0x6289a9be1720d14dc,0x10110001112,[.raw 2 0x3dd7f57 8 0x130020136020b04]⟩,⟨2,0xc4e0ab89d14237ab0,0x110110201110,[.raw 2 0x35d7f57 25 0x5380a3305310530052c1422021e021a021804101415013602]⟩,⟨2,0x5bb2d8092f7efad0,0x1000100111120,[.raw 2 0x1fdf55f 6 0x13402013302]⟩,⟨2,0x3387c8baf9ec4c9f8,0x121011000011,[.raw 2 0x3775ff5 27 0x13302143605351e3428320f311430052f142e1e22062104203717]⟩,⟨2,0x8cc159d19a9ac58e,0x1021010111001,[.raw 2 0x1f7757d 29 0x23360a350a33233250311930142b02285a221c1a0a16060d5f19013902]⟩,⟨2,0x9daad19fa316bdb3c,0x111011000021,[.raw 2 0x3575ffd 6 0x13302013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13831.length) := [(0x8461d3ad6a21a5b48,3,13),(0x4cba8d992daf8f7b8,3,26),(0xead7eab507fc1ee30,11,14),(0x1745721db377dbad00,11,26),(0xf62709b03569dd290,11,33),(0x1a2d6fbe3e5f033280,11,52),(0x805b5606513bad2e0,13,35),(0x8f338aec2ff56620,14,14),(0x21f9a0376574f66cc0,14,34),(0xc59f0c1f8099d7cd0,15,53),(0xfce82745403152860,16,26),(0x759656d32c400ba2f0,16,35),(0xcf3baa6b53088bc14,16,46),(0xad427ea1dcc5d41e0,16,49),(0x3dc46ffe314c14abfc,16,56),(0x4c1b31879b9ceabb6,17,57),(0x2efccb80b0e706a7ec,18,50),(0xdbe6bb70151526b88,19,53),(0x7aa123e58c74f474c,19,54),(0x33579841874aa437c,19,57),(0x1289bd40c8857e8d20,20,49),(0x504f185fe78083030,22,22),(0x24dee9be737717458,22,51),(0x1e3f1b9c377cb6cdbc,22,53),(0x33947a69c26987ee5c,23,49),(0xbd0d16196e9162cb0,23,50),(0x286edcfab784687d8,24,24),(0x65a59be38b001e288,24,36),(0x9d8036ddf9b6f79d0,24,47),(0x9f601ff90d07d8284,24,48),(0x312c44d9195b13e8a0,25,54),(0x3bf8ed9a2d9bd2e8,26,52),(0x1dd409c90aed4fc150,26,56),(0x34bd00eb40e0f8968,27,51),(0xa27d268365ebe750,29,31),(0x4a04b60aadfa99ae0,29,45),(0x7357c96bd9451a544,29,53),(0x3e94dbd367c5e03274,29,56),(0x389ef40aa3891c04,30,49),(0x13c8a2b640157f898,31,34),(0xa9d9edf5300baea90,31,50),(0x266777c472d222c18,32,47),(0x5a941e1b8a3c9af030,33,34),(0x195a5fea9c4942afd8,33,49),(0x220e89a9d912aaed2c,33,53),(0x71720a0b861b54444,33,57),(0x72461505d4b73a6b4,34,38),(0x225d37cd90de37e90,34,39),(0xd2689e48dc81cc94a0,35,55),(0x39856ad712671b024,36,40),(0x84a6006f07fec72310,36,50),(0x19ee968e2803e68be,38,47),(0x57d21574a6e75bf54,39,50),(0x2fffec0d0f008e326,40,47),(0x14fa052f4e8787474,40,48),(0x22670488173a3404c,40,49),(0x9eb58a2404b31b24,40,50),(0xf72792140e0cfd80,41,49),(0xd00ce6a5436295ec,41,53),(0x14e32d7396bf9e162,41,54),(0x288825232ac7bba6ee,43,51),(0x7d1f6a013ce2978476,44,47),(0x12b8bf6ce2cec4bcd,44,57),(0x3eb0428f13bd17e026,45,55),(0x289895841bef1aa76c,46,46),(0x16e8d966e2ccc88bc6,46,53),(0xa6c131e7560c0dc6c,47,54),(0x773f4c57e3f33cc30,48,48),(0x77e6da33cd00a49ff4,48,50),(0x1a4875dafc842615e,48,51),(0x166dadd8963f8d2158,49,49),(0x244e657968f7dcca6,49,52),(0xaca833bdaafbd1bfe,52,53),(0x7897274dd4e3eba7d4,55,56),(0x5d492f731ee960d0,56,56),(0x6d018d0d337a202d5b,57,57)]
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
theorem conclusion : AffineWireTree.Solves t13831 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13831

namespace W113Vega13.C00.N13833
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13833
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13833.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x280d6,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13a02013302]⟩,⟨2,0x19bf2,0x110101002110,[.raw 2 0x35ddfd7 6 0x13802013902]⟩,⟨2,0x271b5,0x120101011001,[.raw 2 0x37ddd7d 12 0x131012f012d060132020104]⟩,⟨2,30016,0x2100100111100,[.raw 2 0x37df55f 6 0x13a02012b02]⟩,⟨2,56508,0x1001010121001,[.raw 2 0x1f7777d 8 0x139020137020204]⟩,⟨2,56383,0x1001010112001,[.raw 2 0x1f775fd 6 0x13902013802]⟩,⟨2,21018,0x1001012110001,[.raw 2 0x1f775fd 25 0x5390a36053505330a320531052d052c061904171e15013802]⟩,⟨2,62497,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,10945,0x110110001112,[.raw 2 0x35d7f57 8 0x130020b04013602]⟩,⟨2,44943,0x120101011000,[.raw 2 0x37ddd7f 39 0x1310201c8364b3502933404a6327d3002de2d0e2a0b2901fa22018c1d6e1a029816140e0a941b]⟩,⟨2,0x18a9e,0x211011000011,[.raw 2 0x3d75ff5 6 0x13302013a02]⟩,⟨2,51916,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013a02]⟩,⟨2,0x20f94,0x110110201110,[.raw 2 0x35d7f57 29 0xa3805370a3305310a30052d3222081e021a06180410140b2d19013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13833.length) := [(4975,0,0),(9062,0,1),(9580,0,2),(8864,0,3),(9387,0,4),(8928,0,5),(9348,0,6),(8841,0,7),(9228,0,8),(8738,0,9),(9281,0,10),(8951,0,11),(9754,0,12),(4642,1,1),(8744,1,2),(9458,1,3),(9489,1,4),(9255,1,5),(8987,1,6),(9607,1,7),(9312,1,8),(8800,1,9),(9381,1,10),(9215,1,11),(8936,1,12),(4033,2,2),(8966,2,3),(10173,2,4),(9011,2,5),(9429,2,6),(8841,2,7),(10157,2,8),(7917,2,9),(9585,2,10),(8507,2,11),(8556,2,12),(4926,3,3),(9327,3,4),(9037,3,5),(8667,3,6),(10043,3,7),(8903,3,8),(9369,3,9),(9339,3,10),(10095,3,11),(8970,3,12),(40366,3,49),(0x1b5c63,3,50),(0x169d55,3,55),(0x108369,3,58),(4346,4,4),(9156,4,5),(9074,4,6),(9352,4,7),(8599,4,8),(9711,4,9),(9044,4,10),(9672,4,11),(9977,4,12),(4744,5,5),(9428,5,6),(9106,5,7),(9487,5,8),(9365,5,9),(9166,5,10),(9026,5,11),(8841,5,12),(4909,6,6),(8440,6,7),(9571,6,8),(9585,6,9),(9036,6,10),(8698,6,11),(9305,6,12),(5170,7,7),(8754,7,8),(8960,7,9),(9484,7,10),(9860,7,11),(8989,7,12),(4499,8,8),(9987,8,9),(8832,8,10),(9154,8,11),(9811,8,12),(4756,9,9),(9372,9,10),(8792,9,11),(8099,9,12),(4574,10,10),(9570,10,11),(9529,10,12),(4743,11,11),(8951,11,12),(0x83c21,11,34),(0x1576ea,11,48),(0x125806,11,49),(0x1a5f69,11,52),(4432,12,12),(0x8101d,16,34),(54027,16,50),(0x7ea30,16,56),(0x21498,18,50),(62798,18,55),(0x258b1,19,49),(72095,22,34),(0xd5f94,24,34),(0x44232,24,49),(0x7e4c2,24,56),(0x6854a,26,34),(0xb8487,26,36),(0x5e9ee,26,43),(0x9e33d,26,47),(0xace99,26,51),(0xc5c91,29,36),(0x9c978,29,51),(20435,34,39),(0x24bb3,34,48),(0x18facf,34,53),(0x19e015,34,56),(0x3f432,34,57),(1615,35,39),(0x164997,35,50),(0x2bc0cd,35,55),(0x2a3ec,35,56),(0x19739b,35,58),(48244,36,44),(0x1e3cb2,36,49),(0x4207ed,36,50),(0xfe696,36,52),(0x19a915,36,54),(18832,39,48),(3531,39,49),(17690,39,50),(13580,39,54),(2927,42,54),(0x5a927,43,44),(53561,43,48),(0x2ec65,43,50),(0x140602,44,47),(0x19e597,45,56),(0x30be5,47,48),(0x1df950,47,49),(0x98a5e,47,50),(39015,47,52),(0xa68fb,47,58),(0x50033,48,51),(0x2b1cb,48,56),(0x1e3211,49,51),(0x70e73,49,52),(0xf2b46,49,53),(0x49441,49,55),(0x3a242,49,56),(0x14cfd4,50,51),(0x23e40,50,57),(0x6a2ca,51,58),(0xb44d0,52,58),(4361,54,54),(0x8f1a1,54,55),(0xaf848,54,58),(0x2d8a0f,55,56),(0xd9ee4,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(460,![27,-17,14,-24,3,-8,24,-40,14,2,-6,-17,15]),(27705,![1,4,-1,-3,3,1,0,-1,1,-2,-4,4,-1]),(1305,![26,6,8,16,15,-26,-26,23,-18,-40,12,23,22]),(290,![16,8,23,-40,-8,12,11,-14,8,-40,-4,-32,16]),(1625,![15,2,2,-40,7,-11,5,5,10,6,-11,39,-22]),(2022,![1,11,40,-2,-26,4,-1,1,-24,28,-12,14,27]),(31489,![1,2,0,-1,-4,-1,-1,4,-1,0,4,-2,-3])]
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
theorem conclusion : AffineWireTree.Solves t13833 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13833

namespace W113Vega13.C00.N13835
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13835
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13835.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x34b13f3c13dbe,0x1100102111100,[.raw 2 0x17df55f 27 0x53819361935143405310f2e142c01272823061f06113c17013a02]⟩,⟨2,0x137fdccb70e0cc,0x1100120111100,[.raw 2 0x17df55f 21 0xa350531052c0a230219041804100a0b1411013a02]⟩,⟨2,0x119220f768d06,0x110102001110,[.raw 2 0x35dff57 33 0x13802323a3239019636323532321931642d322c0428012746191e180a1702de1b]⟩,⟨2,0x1360cb633bd710,0x110101002110,[.raw 2 0x35ddfd7 6 0x13802013902]⟩,⟨2,0x240aceee7d39c2,0x11021000011,[.raw 2 0x3d7dff5 21 0x13a020a350531052c0a230219041804100a0b1411]⟩,⟨2,0xf725951a89ea,0x120101011001,[.raw 2 0x37ddd7d 12 0x131012f012d060132020104]⟩,⟨2,0xd00f99771794a,0x120101011000,[.raw 2 0x37ddd7f 39 0x1310201c8364b3502933404a6327d3002de2d102a092901fa22018c1d6e1a029816140d0a941b]⟩,⟨2,0x9106996831ce8,0x1001010112001,[.raw 2 0x1f775fd 6 0x13902013802]⟩,⟨2,0x9a7825c3e4688,0x1001010121001,[.raw 2 0x1f7777d 8 0x139020137020204]⟩,⟨2,0x53f735c14b284,0x10110201110,[.raw 2 0x3dd7f57 29 0x143a0a38053405310a30052c0a24142314220618041019170136020b04]⟩,⟨2,0x2f6e0571a92fa,0x110110001112,[.raw 2 0x35d7f57 8 0x130020b04013602]⟩,⟨2,0x2eab7e102a754,0x110110201110,[.raw 2 0x35d7f57 29 0xa3805370a3305310a30052d3222081e021a06180410140b2d19013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13835.length) := [(0x13adc3efbdca1c,11,17),(0x22be29a6d4bb00,11,24),(0x24b514cb8d3024,11,26),(0x3e057289b2a888,11,29),(0x11541f8e39705f2,11,53),(0x328a84ff6e67ac,12,26),(0x36b837f4367200,12,33),(0x11b9296cda95c0,13,59),(0x8ddc301de9530,14,14),(0x209fdd355edd14,14,52),(0x471c75a20dbbc,16,33),(0x85667d7807920c,16,34),(0x1f531588c37368,16,48),(0x369fcfdfc2a62,16,49),(0x33623b516be988,16,56),(0x55ff0eb3c774e8,17,34),(0x9bc6b0505bd02,22,52),(0x34d7c43c947584,24,34),(0x111a1b60475cc4,24,47),(0x875024dbbf270,24,53),(0x1c8b60d09d93a0,24,56),(0x942e731d89316,25,50),(0x236bc037b10ec8,25,59),(0xc13aaea0a2148,26,53),(0x39047273cf6c96,26,59),(0x1a55979c842530,29,36),(0xfd78cb2e8a58,29,39),(0x406106c8747848,29,44),(0x17e5f400f22dc0,29,53),(0x2d10571a0c0ef0,31,50),(0x2124ae7368d35c,32,34),(0x1b04f5ee58e892,33,52),(0x106821cff2e27a,33,59),(0x2ddbc17df7782e,34,49),(0x1402ffe86e7fd6,34,52),(0x16946165083a448,34,53),(0xbf2e83d4dcebd2,34,57),(0xe486ab92168088,35,50),(0x7a856f07ef648a,35,52),(0x183bb1cf190b660,35,55),(0x583ae4e8dcac70,36,48),(0x20f01d099d41c6,36,49),(0x1bd380673913a5a,36,50),(0xdc5a5a711d3b5e,36,54),(0x414144799d662a,36,58),(0x197d41df6bc23,39,54),(0x1d8ae394550dd,39,56),(0x2081dd4b4787a,42,54),(0x86a936dcb1828,42,56),(0x4bd3790c0f5b46,43,50),(0x470684947a3143,43,54),(0x84394cf8e5daa0,44,47),(0x5da9f7dd9c6d69,44,56),(0x2f2db57e9e8a41,45,50),(0x22351014fcd9bc,45,52),(0xabfff0b3e29348,45,59),(0xd816ec7d20eff,46,46),(0x545281cfe3df85,46,49),(0x1d827aaec770bd,46,50),(0x444daae5a80cd3,46,52),(0x7ef8bb39076a9,46,55),(0x3fd04906529685,47,47),(0x4b150704f84bf,47,49),(0x3f15a0c29a9a2c,47,53),(0x688d4ffdf6a106,48,59),(0x323da05c010817,49,52),(0x85eb2b7934d328,49,53),(0x3105d2da5917ec,49,55),(0x102b5f8c7ab0c97,49,59),(0x15c01e7efc271e,50,54),(0xa585d3cdf7ba08,50,57),(0x1c61aef6c92c5f,50,59),(0xe5c21f7c92560,52,52),(0x65da09c603dd23,52,55),(0x4649bf847d9686,53,53),(0x9657cac04b4f0,54,54),(0x5e0177dbae2f24,54,58),(0x6c25ca2783bcff,54,59),(0x28a9ceadd154f4,55,59),(0x7c43fa4de43551,58,59)]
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
theorem conclusion : AffineWireTree.Solves t13835 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13835

namespace W113Vega13.C00.N13836
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13836
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13836.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2ce58,0x1001100111200,[.raw 2 0x1f5f57f 10 0x13b0138012f06012d02]⟩,⟨2,46439,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13b0138012f06013302]⟩,⟨2,6588,0x110101001210,[.raw 2 0x35ddf77 10 0x13802013b012f012d06]⟩,⟨2,74555,0x110101002110,[.raw 2 0x35ddfd7 6 0x13802013902]⟩,⟨2,32219,0x1102100111100,[.raw 2 0x17df55f 12 0x13b0138012f020b08013a02]⟩,⟨2,0x1e25e,0x120101011001,[.raw 2 0x37ddd7d 12 0x131012f012d060132020104]⟩,⟨2,0x1f280,0x11021000011,[.raw 2 0x3d7dff5 21 0x13a020a350531052c0a230219041804100a0b1411]⟩,⟨2,40360,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,65995,0x110101020011,[.raw 2 0x35ddff5 12 0x137012f012d06013b020304]⟩,⟨2,29623,0x1001010112001,[.raw 2 0x1f775fd 6 0x13902013802]⟩,⟨2,75216,0x1001012110001,[.raw 2 0x1f775fd 36 0x2c53b643a64390390363235193102ac2d322c0c2803276424018219641708811b013802]⟩,⟨2,24762,0x110101021000,[.raw 2 0x35ddf7f 39 0x1310205bc3b01e1367d3502de347d3003c22d132a0b2902ac2201be1d03ea1a14190a0d0cd91b]⟩,⟨2,18592,0x10110201110,[.raw 2 0x3dd7f57 29 0x143a0a38053405310a30052c0a24142314220618041019170136020b04]⟩,⟨2,38195,0x110110201110,[.raw 2 0x35d7f57 29 0x53b0a3805370a3305310f3032220a1e021a041804101e0b3219013602]⟩,⟨2,0x1b74a,0x110110001112,[.raw 2 0x35d7f57 8 0x130020b04013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13836.length) := [(3219,0,0),(6349,0,1),(6662,0,2),(6409,0,3),(6500,0,4),(6535,0,5),(6585,0,6),(6456,0,7),(6622,0,8),(6758,0,9),(6356,0,10),(6520,0,11),(6362,0,12),(2994,1,1),(6885,1,2),(6322,1,3),(6295,1,4),(6631,1,5),(6591,1,6),(6493,1,7),(6895,1,8),(6917,1,9),(6215,1,10),(6415,1,11),(5977,1,12),(0x9a919,1,54),(3133,2,2),(6711,2,3),(6572,2,4),(6504,2,5),(6442,2,6),(6582,2,7),(6224,2,8),(6146,2,9),(6730,2,10),(6498,2,11),(6924,2,12),(3158,3,3),(6409,3,4),(6569,3,5),(6565,3,6),(6527,3,7),(6683,3,8),(6797,3,9),(6329,3,10),(6495,3,11),(6231,3,12),(93946,3,34),(3261,4,4),(6567,4,5),(6593,4,6),(6508,4,7),(6558,4,8),(6594,4,9),(6452,4,10),(6430,4,11),(6385,4,12),(3219,5,5),(6510,5,6),(6490,5,7),(6474,5,8),(6495,5,9),(6522,5,10),(6592,5,11),(6589,5,12),(3227,6,6),(6512,6,7),(6500,6,8),(6531,6,9),(6532,6,10),(6564,6,11),(6608,6,12),(3218,7,7),(6666,7,8),(6676,7,9),(6380,7,10),(6622,7,11),(6440,7,12),(3081,8,8),(6000,8,9),(6912,8,10),(6468,8,11),(6881,8,12),(0x1acc7e,8,49),(2857,9,9),(7006,9,10),(6340,9,11),(6986,9,12),(3097,10,10),(6634,10,11),(6144,10,12),(0xe17fe,11,11),(6449,11,12),(0x95a3a,11,29),(0x1539ef,11,47),(0x33b87c,11,52),(0x16713a,11,53),(0x7007e,11,54),(2951,12,12),(0x2b2d1,12,22),(0x46330a,12,35),(0x33c96b,12,45),(0x144710,12,58),(23588,15,34),(13860,15,56),(14322,16,29),(0x6b569,16,56),(0x54132,18,50),(0x1f497,19,49),(0x411ce,19,54),(0x2aa88,22,34),(0x3ab87,23,49),(0x4c31c,24,49),(0x2db95,25,50),(0x86dfe,28,34),(99006,29,49),(0x6132f,30,34),(52827,32,56),(82937,33,49),(0x23194,33,56),(31074,34,38),(72298,34,39),(39011,34,40),(0x1a3481,34,48),(0x253b2,34,50),(0xd41bc,34,51),(0x271f37,34,53),(12348,35,36),(4163,35,47),(0x19b51c,35,55),(0x63f6d,36,45),(0x1e97aa,36,48),(0x24573,36,49),(0x1f2c22,36,54),(0x18c5b1,36,56),(0x18f1ed,36,58),(0x1b9389,36,59),(15449,39,50),(3602,39,54),(2433,39,55),(36960,39,59),(1295,40,49),(18793,41,49),(0x2f16b,44,52),(0x3d0e3,44,56),(0x316c4,46,48),(0x8b49b,46,49),(0x19bc1d,47,49),(0x228233,47,52),(0x3308c,47,53),(0xdda57,47,54),(0x1d17f5,47,59),(0x6bf05,48,56),(0x77d89,49,53),(0x44c38,50,52),(0x1926b6,51,54),(0x523ce,52,53),(27636,52,56),(0xba400,52,59),(29552,53,53),(0x773c0,54,55),(0x16138f,55,56),(0xb8c8e,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(649,![13,32,-25,18,7,-4,-3,7,-28,-40,28,-2,35]),(348,![4,-34,12,-12,-23,17,17,21,-15,-40,22,-39,-29]),(0x1e9b9,![1,-4,3,4,-1,-2,-1,2,0,0,0,1,3])]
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
theorem conclusion : AffineWireTree.Solves t13836 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13836

namespace W113Vega13.C00.N13839
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13839
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13839.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0xaeebe2b6c50c04a0ed06,0x1001120111000,[.raw 2 0x1f5f57f 30 0x193a6e3919351930192f0129022732240e1d0e1804170410019119012d02]⟩,⟨2,0x3896d08e85fde63ba67d8,0x1001020111000,[.raw 2 0x1f7f57f 34 0x1390201e13701e13502933002932d02932c322b0b2a092901b41f5a1b461509c917]⟩,⟨2,0x33f95b6f969cbd6df87a0,0x1102111000,[.raw 2 0x3f5f57f 10 0x13a020304012d020c04]⟩,⟨2,0xd8e617e5c5f47e5ad238,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13a020c04012d020304]⟩,⟨2,0x25be81ebdeed54daa2e62,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13a02012d020c020306]⟩,⟨2,0xab76be10cd9660450ea6,0x1101210000,[.raw 2 0x3f5ddff 12 0x13a0201300223020c020b08]⟩,⟨2,0x1c9f8e04cee144cf11a32,0x1001010121000,[.raw 2 0x1f7777f 29 0x139021e3814370a340a320530052d0f2c012a1e21041d0218060e4619]⟩,⟨2,0x1cabd9e8f11799da3e62a,0x1000120111100,[.raw 2 0x1fdf55f 25 0xf39053605350a3405320a2d1e240220021f06181e15013302]⟩,⟨2,0x6c12d82e62cd49c421d4,0x1001010120001,[.raw 2 0x1f777fd 10 0x1380201310202020106]⟩,⟨2,0xa43e7764f52c2d54d8c,0x101101210000,[.raw 2 0x375ddff 12 0x13a020b0401300223020c06]⟩,⟨2,0x5154f3d118e9245154e4,0x1201110000,[.raw 2 0x3f7d5ff 10 0x13a020130020c020b06]⟩,⟨2,0x12a45e75db45ffef00068,0x1010010201111,[.raw 2 0x1df7f55 12 0x1300223020c06013a020b04]⟩,⟨2,0x1ce75554e7acd07299a5e,0x120101011001,[.raw 2 0x37ddd7d 12 0x131012f012d060132020104]⟩,⟨2,0xa97fe2719e3e0dbb0798,0x1001010120111,[.raw 2 0x1f777d5 29 0x1e380f370f340a320f2d0a2c012a0221061d1a1a0418040e4619013102]⟩,⟨2,0x194a2f2b8bac1f4517ef4,0x120101011000,[.raw 2 0x37ddd7f 31 0x1310201af3801af3402933201af2d0b2a04292821461d281a01b41605d515]⟩,⟨2,0x8e7c995e8e8392b40298,0x110101021000,[.raw 2 0x35ddf7f 29 0x131021e380f370f340a320f2d0a2c012a0221061d1a1a0418040e4619]⟩,⟨2,0xe7196cf3715361688b58,0x110101020011,[.raw 2 0x35ddff5 12 0x137012f012d060139020204]⟩,⟨2,0x1d3ed97f9c7803302933c,0x111021000011,[.raw 2 0x357dff5 25 0x133020f39053605350a3405320a2d1e240220021f06181e15]⟩,⟨2,0x1adf8239766550b9b8b8,0x110101020111,[.raw 2 0x35ddfd5 29 0x1e3814370a340a320530052d0f2c012a1e21041d0218060e4619013902]⟩,⟨2,0xd01bed5965478b11fa7,0x1110012001111,[.raw 2 0x15f7f55 10 0x12d020c020306013a02]⟩,⟨2,0x403737ceb9ae938044a0,0x110121000111,[.raw 2 0x35ddfd5 34 0x1e13701e13502933002932d02932c322b0b2a092901b41f5a1b461509c917013902]⟩,⟨2,0x5dd6aa7212971e33b73d,0x110012000111,[.raw 2 0x35f7fd5 27 0x12d02283a053914360a350f340a2f0f2e0f2b0127021146034117]⟩,⟨2,0xdfb683d868733ea7b021,0x110012001111,[.raw 2 0x35f7f55 10 0x12d020304013a020c04]⟩,⟨2,0x24be293eee757214b9e5,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12d020c04013a020304]⟩,⟨2,0xc46c3220575a7799276e,0x1001001210001,[.raw 2 0x1f7ddfd 32 0x13602233928375f30142d0f2c032701a0220820121e081a021801a00b01a019]⟩,⟨2,0x7242fb54f946e0a816e8,0x10110001112,[.raw 2 0x3dd7f57 8 0x130020136020b04]⟩,⟨2,0x2c641b5c37c768544e04,0x110210001111,[.raw 2 0x35f7f55 10 0x130020b04013a020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13839.length) := [(0x5de20a9265d314ee78dc,11,17),(0x1c05032a057290787516,13,52),(0x497a9f8c1ba3ead9376f0,14,14),(0x141409ec2562a2d0847d8,14,19),(0x538381da2a3d4b8ebddf2,15,47),(0x65fa41f1be008ab96dccc,15,52),(0x2d0f0ce6c181cffb9f19e,15,57),(0x54c2783b0e48753d5744e,16,48),(0x16668ed23017a1ff1994e,16,52),(0x22a185091a7e2693e6e0c,17,44),(0x35931a973a58b2f341aec,17,52),(0xbb5e39231ccee9806f4c,17,55),(0x96dd8488b6fb5ebbb1c8,18,53),(0x975942e8dcbdc5bd20ee2,18,55),(0x5a3446dcc1150be3b6c66,18,56),(0x5b068fd2607c9f22f1718,20,36),(0x1669eb09a60bb828456bc,22,34),(0xd65f619e293ff89312fcc,24,35),(0x3d80c0855868c10fa7900,24,36),(0x183bfffb69c3e1b0af12c,24,49),(0x23af63b870bf27b53df1c,24,54),(0x4fd723b0517684f260380,25,47),(0xa0db98390d5dbed763ac,25,50),(0x1d18a0519f5346e837a0c,26,34),(0x3f9474a37fdb0604cce1a,26,52),(0x98077f2dd045b33e95eda,26,57),(0x11f32149305413b1018e94,28,34),(0x162db0eec082d3a1ecd934,29,35),(0xddcb35c662ee4fc1c9812,29,45),(0x288018e5ed036b794c014,29,46),(0xb5fc867c732521995c75c,29,52),(0x85fb6913818c0a2a00768,29,54),(0x1fe9fecc46bca810bc184,29,55),(0x391d847e91db7895abda4,31,50),(0x3fe55a971ed36ec51ae4,32,34),(0x364f07f93fc002ad9d7de,32,47),(0x214018095bf1a28c7bbb6,32,57),(0x2c5f33cc27257e3be6c58,33,46),(0x5909f02f62056c76d4306,33,49),(0x41f1b80dc98e836f30ae,33,53),(0x20a9d0c4a049e339da3e8,34,39),(0x1e82ac43f550edee9d4cd0,36,48),(0x8a3c1a2fcf9b922db0ff,39,44),(0xbb1f6574e0a84e839104,39,45),(0x8e6709aaa3e0a9648692,39,50),(0xa054331f8cb1e365ac52,39,55),(0x66376c914217a1210f07,39,58),(0x655fb0d2a164214628db,40,49),(0x81958ba32a160994bebd,40,57),(0x651f9262c31f0c908fc7,42,54),(0x44981c3f240d19cbce650,43,43),(0x328475578af43d820f8bc,44,47),(0x1fd7992d80911442811b1,45,47),(0x31b406a99e64f1076e343,46,46),(0x1405255258ac1b9f9bece,46,52),(0x1b28f07a636d0b757bfac,47,52),(0x8b230e479a03ffaad7a22,47,54),(0xc2e3271e16577e6ab572e,47,55),(0x36f77b36f00f68b4a0175,48,48),(0x16fc119d900434c47a21b,48,49),(0x75a637327e09b45beeb57,49,49),(0x14782c7cd87483b654bcf,49,53),(0x2eafc48fb4872d72775d9,50,58),(0x3b2374f4487cb92a99014,52,52),(0xdad12f6740cf0ed9cbdaa,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t13839 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13839

namespace W113Vega13.C00.N13842
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13842
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13842.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0xbcb7f1042f417c33db8c8,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x24167b21ad86161eb90d80,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13b02012d02]⟩,⟨2,0x32e62c14d5aae8ad729ac,0x110011000211,[.raw 2 0x35f5ff5 6 0x12d02013b02]⟩,⟨2,0x3f8df75114b4b8db66dd12,0x1020010001111,[.raw 2 0x1ff7f55 24 0x13c024b3932376432642c022903270a20321d321c01fa13]⟩,⟨2,0x2473df33fbd4cd6ea26dc2,0x1001010120001,[.raw 2 0x1f777fd 12 0x13802013b0131012d020108]⟩,⟨2,0xcf375bdfc1e08e5e25e90,0x1010010001211,[.raw 2 0x1df7f75 10 0x13c02013b0133012c06]⟩,⟨2,0x1aa8a99fb592a163a3456c,0x101101110002,[.raw 2 0x375d5ff 10 0x133012f012c06013c02]⟩,⟨2,0x3888c5525e5e9e196fb1f8,0x1001020111000,[.raw 2 0x1f7f57f 34 0x1390201e13701e13502933002932d02932c322b0b2a092901b41f5a1b461509c917]⟩,⟨2,0x241497391c8550e02210b6,0x120101011001,[.raw 2 0x37ddd7d 10 0x1310200040132020104]⟩,⟨2,0xcbe0b25badff039159c4,0x1001010121100,[.raw 2 0x1f7775f 27 0x13b0139012d06053c05380a37052d14240a230221061d02121913]⟩,⟨2,0x1e8ffb34a5d79a4a9e3858,0x110121000111,[.raw 2 0x35ddfd5 34 0x1e13701e13502933002932d02932c322b0b2a092901b41f5a1b461509c917013902]⟩,⟨2,0x1598f01b7914600a44b2d2,0x1020100111100,[.raw 2 0x1fdf55f 27 0xf3c053b053805370a340f320a2f052e0a240820021d1e17013302]⟩,⟨2,0x1abcaa0f36135b1c58df90,0x110101020111,[.raw 2 0x35ddfd5 28 0x2d3c4b384b371932462c042a5a21121d0a1a0a180a0e01dc17013902]⟩,⟨2,0xf75d47b2f3e4f284739fe,0x1001010120111,[.raw 2 0x1f777d5 28 0x2d3c4b384b371932462c042a0221121d621a0a180a0e01dc17013102]⟩,⟨2,0x3cd20affd1c4de5f7b3fd6,0x110101020011,[.raw 2 0x35ddff5 27 0x53c05380a37052d14240a230221061d02121913013b0139012d06]⟩,⟨2,0x5cf012b0b77c4d18d258c,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1a41963de331ebe2b8b466,0x112011000011,[.raw 2 0x35f5ff5 6 0x13302013b02]⟩,⟨2,0x1460ea6cd762c4a6c84274,0x111021000011,[.raw 2 0x357dff5 25 0x13302143c0f390534142c1e24021f02190a180217040f3215]⟩,⟨2,0x5ff510778572cbe75a536,0x121011000011,[.raw 2 0x3775ff5 27 0x133020f3c053b053805370a340f320a2f052e0a240820021d1e17]⟩,⟨2,0x1b5d6954d00983dd3637a2,0x110110201110,[.raw 2 0x35d7f57 33 0x143a2339283714335f30232c032701a0220820121e081a0218780b01a01b013602]⟩,⟨2,0x11d4832809e8b7be88cab0,0x10110001112,[.raw 2 0x3dd7f57 8 0x130020136020b04]⟩,⟨2,0x176f9a71f2d22fe131c37e,0x1021010100111,[.raw 2 0x1f777d5 29 0x1af3c0293320b2a042902de222821461d6e1a2816461505d515013102]⟩,⟨2,0x28006f8146b6207ef4b9ee,0x1001001110002,[.raw 2 0x1f7d5ff 8 0x136020130020b04]⟩,⟨2,0x93bf379f0d4ffc2ab6748,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13842.length) := [(0x1d11c584c0a1f830c4f3494,1,14),(0x854e65fbbe2f2405b83b6,3,42),(0x784e78be97100b73784a50,13,54),(0x298c06f9dc2bfdc6e62944,14,19),(0x23300edf5d5e426c4da890,14,35),(0x27dacb223d0e87523a763a,14,52),(0x134eee9efae79112d4ab82,14,58),(0x358044111e2936054e38c8,14,60),(0x57c0e33cdeb71c7ce47b9c,16,52),(0x21c21ee80f6097bb44d506,18,49),(0x2e8d7b3afa2ade43a8027e,18,55),(0x34cc407ae5bc421c8cbd26,18,60),(0xc86f83294fe915947f204,19,29),(0xbad074141a6bb3bbde1a94,19,35),(0x4e4f81f4a2c6b7f92d89ce,19,60),(0x381d1eca814ed4efa1e1f4,22,55),(0x406221868f754534947a32,22,57),(0x5252d839e1cacb7ac188ca,24,47),(0xb6dc1d5f27348791a9d9a2,24,57),(0xaef8a3e95c16bd88338978,25,34),(0x16b342174089c13d4ab82a,25,47),(0x775a4aba6c6f84aebb9a,26,50),(0x23438b3eec53ca8d68e016,26,54),(0x6eac2c090715ec970e4e8,26,60),(0x1afb0b24e3e1b4896bea0,27,39),(0x56e2674b76cf3e16e080,28,29),(0x4dc480b2a6a3fb4e12dd90,28,49),(0x62a17f3a446dd51dd6aabc,28,55),(0x44a0a308c706df5e8aba8c,28,57),(0x1ada48df518924596482f0,29,29),(0x19ddd908d99e35eb22af88,29,30),(0xcb1f06d247b791894c6c28,29,34),(0xcf41e43e512f86cbd8aac,29,35),(0x96a58d40af22218202c36,29,39),(0x31ce0e9e84aa11562c86aa,29,44),(0x1593f5d6dd1e67fdaebe5c,30,34),(0x1ae46a27b705d2faef8e3fe,31,49),(0xb27f927e8006583ced663e,31,50),(0x349b0f6250f5b10b1d10c0,31,60),(0x1c09ec1397c75e42c51b5cc,32,34),(0x12eb26ba6981560675a2b52,33,55),(0x2062dbd54e5624a03f5e2,34,38),(0xb97138a5c0e619e1676aa,34,39),(0x1478581f5410fa79f7b678,34,41),(0xc83323e7fe83772987d41,38,47),(0x920754d96f03e6a09d5a,39,39),(0x2b25e7d0b8b42443599260,39,44),(0x95a6101fcb265695c6458,39,45),(0x3522d51cfab94c1bb1432,39,48),(0x120fa15d9017bb6d216c8b,39,50),(0x87e3c9e8eee17a683da3c,39,59),(0x16373fbc48736409e78d42,39,60),(0x6689bbff35ab06e9a933b,40,54),(0x6a70dd00e0e67f2c0c662,42,44),(0xb1b402fbb16436fac4b96,42,48),(0x1e726b93683bfe2ff34d0a,42,51),(0x1d240b52dcbaa62fe4b30b,44,44),(0x242bb586f127366c1a5d960,44,59),(0x410a7c9bc6bac197848657,47,50),(0x1f183d3483b8d752915609,47,55),(0x622f8a5bcd0f4da1c0374c,47,57),(0x12aa15ac3f88ccb066cfe57,48,50),(0x71557ae7c31fda5ab0bea4,51,51),(0x4bec4ea92bd6b54689d360,52,58),(0x9ca23e6fa65ed625a9fc9d,52,59),(0x641088bce8e8d69422df2f,57,57),(0x230c67187db935d3766233f,58,58)]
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
theorem conclusion : AffineWireTree.Solves t13842 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13842

namespace W113Vega13.C00.N13843
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13843
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13843.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x61fc77a0a7de7e0198,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0xb83e3d10b837eafa78,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13b02012d02]⟩,⟨2,0xb2b455454ff1c376c,0x1001120111000,[.raw 2 0x1f5f57f 36 0x7d3c08fe3919387d3501fa3001fa2f0929152706a02401a01d01c81832170bf519012d02]⟩,⟨2,0x5c33dcbe54c18a1bc6,0x1001020111000,[.raw 2 0x1f7f57f 34 0x1390201e13701e13502933002932d02932c322b0b2a092901b41f5a1b461509c917]⟩,⟨2,0x9542f5dd51c1b1494a,0x1210010001111,[.raw 2 0x1df7f55 6 0x13a02013c02]⟩,⟨2,0x853584baf963e5bc10,0x1001010121000,[.raw 2 0x1f7777f 30 0x139023c382d370f3414320f30232c022a3c21061d021a02180e0e018c19]⟩,⟨2,0x4120e60d3121931f90,0x201101110000,[.raw 2 0x3f5d5ff 6 0x13c02013a02]⟩,⟨2,0x10298382eb39a1d0df0,0x101101210000,[.raw 2 0x375ddff 25 0x13c020f3a0539053605340f30052e1e242823061604152815]⟩,⟨2,0x8a8fc9658a2f879da,0x110011000211,[.raw 2 0x35f5ff5 6 0x12d02013b02]⟩,⟨2,0x4f4790a28a499ac77a,0x1001010120001,[.raw 2 0x1f777fd 12 0x13802013b0131012d020108]⟩,⟨2,0xa08c86fa160df634f8,0x1001010121100,[.raw 2 0x1f7775f 27 0x13b0139012d06053a05380a37053614240a230221021f061d1913]⟩,⟨2,0x3e529ab12d374cfc90,0x1010010201111,[.raw 2 0x1df7f55 25 0xf3a0539053605340f30052e1e242823061604152815013c02]⟩,⟨2,0x11b5f3a83879ba6407e,0x120101011001,[.raw 2 0x37ddd7d 10 0x1310200040132020104]⟩,⟨2,0x2fefca8a0c782e7412,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x93b611904a15f51b14,0x112011000011,[.raw 2 0x35f5ff5 6 0x13302013b02]⟩,⟨2,0x1cec5cdf9fea469af6,0x1001010120111,[.raw 2 0x1f777d5 30 0x3c382d370f3414320f30232c022a0421061d3a1a02180e0e018c19013102]⟩,⟨2,0x554c109b6eedc462cc,0x110101020011,[.raw 2 0x35ddff5 27 0x53a05380a37053614240a230221021f061d1913013b0139012d06]⟩,⟨2,0xc0fa5daf3a53bb6efa,0x110121000111,[.raw 2 0x35ddfd5 34 0x1e13701e13502933002932d02932c322b0b2a092901b41f5a1b461509c917013902]⟩,⟨2,0x4573e65162705fc38e,0x1101210001,[.raw 2 0x3f5ddfd 35 0x13c0136013006283a0f390f3705340532052d052c012732230a220220021a0810411b]⟩,⟨2,0x7ef56c7d7b1a56958,0x1101110002,[.raw 2 0x3f5d5ff 10 0x13c0136013006013a02]⟩,⟨2,0x55ae93a7bda09ba93e,0x110101020111,[.raw 2 0x35ddfd5 30 0x3c382d370f3414320f30232c022a3c21061d021a02180e0e018c19013902]⟩,⟨2,0x2ba6b12ad358cc314,0x1121110000,[.raw 2 0x3f5d5ff 14 0x13c01390130012c012b0a013a02]⟩,⟨2,0x530ad6f3f2e82f398,0x110101021000,[.raw 2 0x35ddf7f 30 0x131023c382d370f3414320f30232c022a0421061d3a1a02180e0e018c19]⟩,⟨2,0xcf5f25f58f6bb4a26,0x1001001210001,[.raw 2 0x1f7ddfd 33 0x13602503c503a233928375f30142d0f2c032701a0220820121e081a021801a01b]⟩,⟨2,0x12ba4c3b25e4aff5d8,0x110110001112,[.raw 2 0x35d7f57 10 0x13c013a013006013602]⟩,⟨2,0xd069370f088eb71a2,0x110110201110,[.raw 2 0x35d7f57 33 0x503c503a233928375f30142d0f2c032701a0220820121e081a021801a01b013602]⟩,⟨2,0x811c883b28e1bb2dec,0x1001001110002,[.raw 2 0x1f7d5ff 10 0x13602013c013a013006]⟩,⟨2,0x2ebd4dec71594d966c,0x1021010101100,[.raw 2 0x1f7775f 25 0x132020304053a05380a37053614240a230221021f061d1913]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13843.length) := [(0x220a26a4212bddcc44,14,14),(0x679ded41fa8eab3480,14,19),(0xad875cc41f0216eb8,14,39),(0x4f3792ab8f1f1397e6,15,47),(0x5eddb442ac9a905478,16,34),(0x32b688a46e06841a90,16,35),(0x1e022aa0782880ba7f0,16,48),(0x1668aa690bcb7f606e2,16,52),(0x32362a63a010ba2b870,17,44),(0x557e97e9033b8c9374,17,52),(0xd0d532e68f32f095e8,18,49),(0x9d65f452ae274af37e,18,50),(0x7a4494a300e2431a82,18,54),(0x2094470fa9d365a387a,18,55),(0xd5b739e4e2492379ae,18,58),(0x21b1cb6fc6f47f698e,19,54),(0x1ead6eaf5c96767c81e,19,58),(0x14c21eeca7bb6a6f220,22,34),(0x23c0f4e0d65f7ff57b6,22,50),(0xdac7feae06a5b4e708,22,55),(0x1fb05f96c44b609b2f4,22,57),(0x1589c90fedce2591f56,24,52),(0x211d12e5b4d3f83eaaa,24,57),(0x2cf14f08c14e0f6bf50,25,47),(0x10e014b1f6a49c7e38a,25,58),(0x17c85df89a0b2b36e0,26,50),(0xc2599182f5871affa6,26,52),(0x187693e88def396e9f8,26,54),(0x14b14ebad484b945254,26,57),(0xa05eeebaba55c8f75e,26,58),(0x9f327d585dcfc2342a,27,54),(0x2bcda5b0c1dadcaea06,28,55),(0x594528c041524120bc8,29,35),(0x4b65422181e78af5c,29,39),(0x10d22373378ff7ce8,29,44),(0x3c7e59631a526675086,29,54),(0x266b77d044b0f5a6de6,29,55),(0x2120367b94eb924d264,31,36),(0x52427aa36d428ce35a,31,46),(0x2b55b7bf6c243959ddc,31,49),(0x313087b448ff85b9670,31,50),(0x11dc363e51582dded8a,31,55),(0x36cee6e99bedb8c142c,32,34),(0x427f80e31a85cffa1d2,32,47),(0x46a5e0e92620df656e4,33,55),(0x1781b0fac08cc2b28a0,33,58),(0xf41336c2edbfe2ea6,34,41),(0x3cca42849e0b2f35c04,36,48),(0x50e524474c610c1e45,39,44),(0x47d2bcb8b28983fc4f,39,50),(0x16f07f7cdd4ab17a7b,39,52),(0x62e9450f7867e95ee6,39,55),(0x4efab5ceacff123a43,40,57),(0x245472df6c697fb2e9,41,54),(0x6729cfb33037df117,42,48),(0x465f0f5d27cd2ff68c,42,51),(0x241269f0454ba7b83,42,54),(0xf405a79c2757f7f82a,43,48),(0x81a847f8dc93e6ec60,44,59),(0x11dd645277df2260b02,44,60),(0x1559346d1dccd236539,47,57),(0x1b47d5f4706c8b5b870,48,50),(0x41076d943dd86adbebe,49,53),(0x6f7859c898c4cf00d70,58,58)]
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
theorem conclusion : AffineWireTree.Solves t13843 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13843

namespace W113Vega13.C00.N13844
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13844
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13844.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x54a50ec9a68063df3deb4,0x1001020111000,[.raw 2 0x1f7f57f 34 0x1390202933701e13502933002c52d01e12c0d2a072901a01f5a1b1417461509c917]⟩,⟨2,0x21726b94a9f8476f304a2,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x2340c1ba1e6709d2b55e,0x1001100111102,[.raw 2 0x1f5f55f 8 0x12f020204013b02]⟩,⟨2,0xf3bf25c16c544e33763e,0x1000120111100,[.raw 2 0x1fdf55f 21 0x53a0a39053605340a2d1e24022008181911013302]⟩,⟨2,0x6230a1128c7329ffa572,0x1001010121100,[.raw 2 0x1f7775f 28 0x1390202041e3b0f3a0f382d371e3601295a241e221c21181d01a015]⟩,⟨2,0x56e04a8375217256e69c4,0x120101011001,[.raw 2 0x37ddd7d 12 0x131012f012d060132020104]⟩,⟨2,0x203296f2dc70b98381586,0x1021100111100,[.raw 2 0x1f5f55f 27 0xf34233205310f2f0f2e062106200c1d0a180c1604113717013b02]⟩,⟨2,0x1fce48b375a8494d46c8c,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x6ad332bdac5a218dbe1de,0x110021000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0x58c4a602cdcecab49be6,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x55728b898711ed70059fa,0x120011000011,[.raw 2 0x37f5ff5 27 0x13b020f34233205310f2f0f2e062106200c1d0a180c1604113717]⟩,⟨2,0x16ee4dd3e5a5f466cbafe,0x1001010120111,[.raw 2 0x1f777d5 30 0x3c382d370f3414320f30232c022a0421061d3a1a02180e0e018c19013102]⟩,⟨2,0x58979be0b066369b5f7bc,0x101101210001,[.raw 2 0x375ddfd 16 0x133012f012c06013b01340132020308]⟩,⟨2,0xadaf9826c96f114ac332e,0x110101020011,[.raw 2 0x35ddff5 28 0x1e3b0f3a0f382d371e3601295a241e221c21181d01a0150139020204]⟩,⟨2,0x147c6fb57b278e60e319c,0x110101020111,[.raw 2 0x35ddfd5 30 0x3c382d370f3414320f30232c022a3c21061d021a02180e0e018c19013902]⟩,⟨2,0x38aba56e45a1b251d15be,0x1021010100111,[.raw 2 0x1f777d5 31 0x1af3801af3402933201af2d0b2a04292821461d281a01b41605d515013102]⟩,⟨2,0xf7bda1d13ec5355f6704,0x120101011000,[.raw 2 0x37ddd7f 31 0x1310201af3801af3402933201af2d0b2a04292821461d281a01b41605d515]⟩,⟨2,0xfd98e070e0ac5e6f3d2a,0x110121000111,[.raw 2 0x35ddfd5 34 0x2933701e13502933002c52d01e12c0d2a072901a01f5a1b1417461509c917013902]⟩,⟨2,0x145010fa26033c4170dbc,0x1020010100111,[.raw 2 0x1ff77d5 40 0x2933b733a5a3801b93602933401e632019630232d052a018c2212211220041603861b0131020904]⟩,⟨2,0x11206318785c5ce1b105c,0x10110001112,[.raw 2 0x3dd7f57 8 0x130020136020b04]⟩,⟨2,0x97741a159fce4374cd30,0x110110201110,[.raw 2 0x35d7f57 32 0x233928375f30142d0f2c032701a0220820121e081a021801a00b01a019013602]⟩,⟨2,0x3a8db75476716f3eebd16,0x1021010101101,[.raw 2 0x1f7775d 12 0x132012f012d020308013702]⟩,⟨2,0x4bff9a5c22f4701a76532,0x1010010201110,[.raw 2 0x1df7f57 16 0x13b013401320203080133012f012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13844.length) := [(0x2b964ac744e00871545c0,3,42),(0xe2224a9784f942ceddd44,11,18),(0xd46b342192d27c87ac158,13,47),(0x1ebd2208eb0d35f21aaf0,14,14),(0x7dcf083a1eb298cf23c44,14,19),(0x666f07246292371d313e,14,39),(0x5dadba7256fc9af1da76,14,42),(0x7ed7fde768152c55b114e,14,54),(0x14857e42f6f9b9a799ed9e,14,59),(0x2d2806856ecda7f9fed8a,16,49),(0x251c4ad75f0820bf935e4,17,18),(0x8b23801e2ee93338a2a,17,42),(0x1571f9ce360db392d4c280,17,44),(0x516f45133dda37c815438,17,54),(0x30ac73458b1a78e43b356,18,54),(0x42263eaec7efd27bf833a,18,59),(0xd8e28a541a0c01749da0e,20,52),(0x16d122ad05fe59d5522b6,21,50),(0x48d50d564acc4c44b94,22,52),(0x179426fd4965d8296563c,22,55),(0x700bb785ce8b389e6d878,24,24),(0x64a4316b58330e47b6d92,24,48),(0x280348196a20af9f3b4,25,29),(0xf24da8cddbc32e7cf482,25,47),(0x1a68ddf9e4adf79c403a4,25,50),(0x6c1f95237e0b93411156,26,52),(0x1b48a866815c6358c29abe,26,54),(0x1b94a528769144272e57fc,26,58),(0x3a23f3e0240d5f3e806e6,27,50),(0xc68abbb96f61d929dc1a,28,49),(0x98b3911355432bbf2458,28,59),(0x71e5a101686cf67e884c,29,29),(0xebde98536a1ff079706c,29,39),(0x13bba0547ca6092fc1e41c,29,54),(0x16f0e378bafb36c56335e2,29,59),(0x367d79e83950a789cc8c8,30,49),(0x3b025cdd4ef10ae3d1b5a,30,50),(0xda5b2219f04085842809e,31,49),(0x7c8cf0e6f01dc0f60997e,31,50),(0x1e68548b3ad44fbc5ef84,32,44),(0xca4c42a40c116062b8cf8,32,47),(0x75a50015b27a77554dc9a,32,49),(0xac1607fae0f0daca4fec,33,52),(0x23a2e55e916a3e34ad0f0c,33,55),(0x1522ef5c98e16f19c38b84,33,58),(0xda3d42e1bd705da1cd2e4,33,59),(0x1c38e0cf63c247943136,34,38),(0x2b914e157982d34435e42,35,42),(0x1fabb3e9f98cd5eff3b7e,38,47),(0x775f6c40fcdec8aa7099,38,59),(0xcb0ddc3a35a288c9ac,39,39),(0x59b39dc7d14bcb733cb,39,42),(0x4c2357aa6fe93e4e5968,39,44),(0x150f9ac0cfa94b3ed5b2e,39,48),(0x39b900eb30a619d6a57ee,39,50),(0x35ddaf2562904f39667de,39,52),(0x1b92969db758a46a88a8,39,55),(0xe640a60afc0affa0a111,39,58),(0x2beb6ff8f826176e6ed1a,39,59),(0x125ad372802df57602c7,40,59),(0xd5cda73c8c743d02a3c6,42,50),(0x5f6e3ca4a0202c2d8c9b,42,54),(0x17c1ab8a784c142d866086,47,57),(0x273ec960fd8a2d42a76732,48,50),(0x25268092aac32e0b193cc2,48,55),(0xaa1daf0af0216c59b168,52,52),(0x50769200ba82a56fba193,53,54),(0x1281c4f3864a2a1597c451,56,57),(0xc6c946619f5bca22fa66b,58,58)]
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
theorem conclusion : AffineWireTree.Solves t13844 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13844

namespace W113Vega13.C00.N13846
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13846
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13846.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x58c4a2b,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13a02013302]⟩,⟨2,0x9c459d4,0x110101000112,[.raw 2 0x35ddfd7 8 0x139020138020304]⟩,⟨2,0x375c237,0x110101001112,[.raw 2 0x35ddf57 8 0x139020304013802]⟩,⟨2,0x12624e82,0x120101010001,[.raw 2 0x37dddfd 14 0x139013801310601320203020106]⟩,⟨2,0xb589fc5,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x239651e,0x211011000011,[.raw 2 0x3d75ff5 6 0x13302013a02]⟩,⟨2,0x80d261b,0x110110001112,[.raw 2 0x35d7f57 8 0x130020b04013602]⟩,⟨2,0xd2ea49,0x10110001112,[.raw 2 0x3dd7f57 8 0x130020136020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13846.length) := [(0x603a1,0,0),(0xc08be,0,1),(0xc0abd,0,2),(0xc081f,0,3),(0xc0703,0,4),(0xc0a46,0,5),(0xc096e,0,6),(0xc0958,0,7),(0xc0b8e,0,8),(0xc09ac,0,9),(0xc0887,0,10),(0xc0a04,0,11),(0xc0734,0,12),(0x60399,1,1),(0xc069b,1,2),(0xc072b,1,3),(0xc0ac7,1,4),(0xc0ae1,1,5),(0xc08f2,1,6),(0xc09de,1,7),(0xc0a09,1,8),(0xc0aaa,1,9),(0xc06f9,1,10),(0xc0850,1,11),(0xc071e,1,12),(0x600fc,2,2),(0xc08a8,2,3),(0xc0e4a,2,4),(0xc0bcd,2,5),(0xc076e,2,6),(0xc09ff,2,7),(0xc062e,2,8),(0xc09d1,2,9),(0xc07c8,2,10),(0x6e763b71,2,11),(0xc08d5,2,12),(0x253fcde0,2,34),(0x1eee0fcf,2,55),(0x52e9af0,2,58),(0x602d9,3,3),(0xc08de,3,4),(0xc099a,3,5),(0xc0ad1,3,6),(0xc09cd,3,7),(0xc0c16,3,8),(0xc0c25,3,9),(0xc0620,3,10),(0xc08af,3,11),(0xc06a3,3,12),(0x336e395f,3,34),(0x1f89d8a,3,39),(0x273927,3,47),(0x61ee69e,3,55),(0xbb936f5f,3,58),(0x6024f,4,4),(0xc0822,4,5),(0xc0ab2,4,6),(0xc0887,4,7),(0xc0b2f,4,8),(0xc08c9,4,9),(0xc09f0,4,10),(0xc0b7d,4,11),(0xc08e3,4,12),(0x6035b,5,5),(0xc08e4,5,6),(0xc0885,5,7),(0xc08fe,5,8),(0xc07f4,5,9),(0xc0a3a,5,10),(0xc0a82,5,11),(0xc09cb,5,12),(0x60533,6,6),(0xc07fe,6,7),(0xc05b3,6,8),(0xc0859,6,9),(0xc095d,6,10),(0xc085d,6,11),(0xc0d2b,6,12),(0x604bd,7,7),(0xc097d,7,8),(0xc0816,7,9),(0xc0a03,7,10),(0xc091e,7,11),(0xc0844,7,12),(0x602d8,8,8),(0xc0717,8,9),(0xc0bd2,8,10),(0xc06e1,8,11),(0xc0a64,8,12),(0x603b4,9,9),(0xc0b57,9,10),(0xc08d4,9,11),(0xc0be2,9,12),(0x218c8cc,9,18),(0x14fae67ca,9,36),(0x49b22fe,9,39),(0x3f47e0c9,9,51),(0x2a3eccc6,9,57),(0x27c00f5a,9,58),(0x60327,10,10),(0xc08b7,10,11),(0xc05e5,10,12),(0x604a6,11,11),(0xc0946,11,12),(0x299ba979,11,49),(0x3fc21704,11,50),(0x4afe0981,11,52),(0xa68864c4,11,54),(0x60531,12,12),(0xe21b3455,12,35),(0xd012e12,14,51),(0xd2a73fb,16,35),(0x209c94be,16,49),(0x35c8bb4b,17,34),(0x20135f8,17,51),(0x1960960c,18,49),(0xa5ca307,18,50),(0xb968444,18,52),(0x625a902,19,49),(0x1e3b96c,19,50),(0x11b01671,23,49),(0xa2fb992,24,34),(0x1478ead0,24,49),(0x1176faa9,24,57),(0xa0196c0,24,58),(0x1431ad,26,39),(0x299b64ee,26,51),(0xf0e7838,26,57),(0xf836a7e,27,49),(0x301ff57e,29,49),(0x238132f0,31,49),(0x13b459ea,34,44),(0x73f810a1,35,36),(0x11a6b206,35,43),(0xf21b28c1,35,47),(0x8fa1c911,35,51),(0xce0ca9c,35,53),(0x1ca2b402,35,55),(0x1bba8a9,35,56),(0x2b7c7855,36,49),(0x1c254b69,36,50),(0x44327d96,36,52),(0x2b10fc,39,47),(0x1dcfbf,39,48),(0x245568,39,49),(0xffdf0c,39,50),(0x40f691,39,52),(0x1b492dc,39,58),(0xcd3247,42,52),(0x3f9fc576,44,55),(0x10ad2cb5,44,58),(0x13bd9f1a,45,55),(0x118466e7,47,49),(0x4005413,47,52),(0x430297e4,48,58),(0x239dfc70,49,53),(0xa53ce27,50,51),(0x2448efb5,50,57),(0x179ba385,52,56),(0x2be1e9c6,52,58),(0x1ef22c4e,54,55),(0x1e6b268d,54,58),(0x336521ae,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x6ff85,![4,3,7,3,12,-20,25,0,-37,-25,0,6,40]),(0x1f63cb,![6,14,40,-4,-17,-24,-4,1,15,-12,6,20,-8]),(11708,![25,20,-2,30,8,-17,-14,-7,-40,-30,31,5,32]),(0x439c96,![18,-16,-35,-14,40,1,1,0,-17,10,-20,-6,5]),(0x1aece5,![24,16,13,-27,-2,-23,17,-11,-2,10,-4,40,-4]),(0x11507f,![13,8,-4,8,8,3,6,1,-40,-36,9,10,15]),(0xa6742,![6,18,39,23,-40,-17,-33,16,23,-31,37,2,-19]),(0x22c863e,![1,0,-2,1,1,0,2,-2,-3,1,0,1,4]),(0x31beb,![12,-4,-19,6,9,-3,20,-16,-26,5,1,6,40]),(0x1bc6f2,![26,17,15,-15,4,-16,-8,-4,-11,-12,7,40,-8])]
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
theorem conclusion : AffineWireTree.Solves t13846 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13846

namespace W113Vega13.C00.N13848
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13848
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13848.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,56708,0x1100102111100,[.raw 2 0x17df55f 27 0x539143614350f340f2e052d192c01271423021128033217013a02]⟩,⟨2,87962,0x11012000011,[.raw 2 0x3d77ff5 27 0x13a020539143614350f340f2e052d192c01271423021128033217]⟩,⟨2,43335,0x11021000011,[.raw 2 0x3d7dff5 21 0x13a020a350531052c0a230219041804100a0b1411]⟩,⟨2,0x2d849,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x1d73b,0x110101000112,[.raw 2 0x35ddfd7 8 0x139020138020304]⟩,⟨2,9363,0x110101001112,[.raw 2 0x35ddf57 8 0x139020304013802]⟩,⟨2,19135,0x1001010111002,[.raw 2 0x1f7757f 8 0x138020304013902]⟩,⟨2,0x44bef,0x120101010001,[.raw 2 0x37dddfd 33 0x13901380131060a3b0a3a053805370f340f320a31052e01270a23061a06162819]⟩,⟨2,29131,0x10110001112,[.raw 2 0x3dd7f57 8 0x130020136020b04]⟩,⟨2,75455,0x110110001112,[.raw 2 0x35d7f57 8 0x130020b04013602]⟩,⟨2,89655,0x110110201110,[.raw 2 0x35d7f57 19 0x53b05371422021f041e02180210140f013602]⟩,⟨2,596,0x1001001210001,[.raw 2 0x1f7ddfd 19 0x13602053b05371422021f041e02180210140f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13848.length) := [(2717,0,0),(6757,0,1),(7228,0,2),(7081,0,3),(5643,0,4),(7576,0,5),(7464,0,6),(7203,0,7),(7814,0,8),(7577,0,9),(6873,0,10),(7368,0,11),(7763,0,12),(3608,1,1),(7227,1,2),(6120,1,3),(6504,1,4),(6563,1,5),(6729,1,6),(7166,1,7),(7437,1,8),(6902,1,9),(7340,1,10),(7381,1,11),(6470,1,12),(4214,2,2),(7265,2,3),(6781,2,4),(6323,2,5),(6256,2,6),(7021,2,7),(7135,2,8),(5943,2,9),(7331,2,10),(7186,2,11),(6729,2,12),(4089,3,3),(6574,3,4),(7235,3,5),(6560,3,6),(6852,3,7),(7064,3,8),(6854,3,9),(7026,3,10),(0x274f1,3,11),(7472,3,12),(0x1b6733,3,34),(0x1b7b48,3,50),(0x3ff73,3,52),(3319,4,4),(8054,4,5),(7074,4,6),(6904,4,7),(8235,4,8),(7652,4,9),(6036,4,10),(7443,4,11),(7704,4,12),(3770,5,5),(6331,5,6),(6547,5,7),(6933,5,8),(6743,5,9),(6343,5,10),(6601,5,11),(6965,5,12),(4302,6,6),(6684,6,7),(5854,6,8),(7794,6,9),(6854,6,10),(6371,6,11),(6884,6,12),(3584,7,7),(6796,7,8),(6598,7,9),(7388,7,10),(7039,7,11),(6724,7,12),(3352,8,8),(5938,8,9),(6714,8,10),(6948,8,11),(6490,8,12),(0x237388,8,49),(3890,9,9),(6660,9,10),(6299,9,11),(6446,9,12),(3987,10,10),(7075,10,11),(6644,10,12),(3613,11,11),(6531,11,12),(0x6e81e,11,14),(0x90dae,11,35),(0x87e0c,11,45),(0x12ef7c,11,50),(0x1083b5,11,52),(0x5b631c,11,54),(0x1121ab,11,57),(0x189ca,11,58),(0x6ce507,11,59),(3738,12,12),(0x2699d5,12,35),(8031,16,39),(0x53dbe,16,49),(11110,16,50),(0x89add,18,49),(0x7cf5e,18,52),(0x31881,19,35),(77953,19,49),(0xc3b6d,24,34),(5325,24,49),(79801,24,57),(75319,25,34),(74401,25,54),(0x698ba,29,49),(0x56d08,30,49),(0x22053,31,50),(11849,31,52),(0x1163ca,34,36),(57896,34,39),(0x26685,34,44),(0x47acf,34,49),(0x23a684,34,52),(13670,34,53),(0x59b1f,35,36),(23258,35,39),(0x46da9,35,43),(0x1c037e,35,47),(57829,35,55),(0xea5d8,35,56),(0x1bdda8,36,49),(0xdd546,36,50),(66708,36,52),(0x2105e0,36,54),(0x2fc7cd,36,59),(327,39,39),(8251,39,50),(62632,39,52),(558,39,57),(0xbb041,44,47),(0xa7ae3,44,49),(0x3dcf4,44,52),(0x76b83,44,55),(0x5f5ad,44,57),(83853,44,59),(0xdaccf,45,55),(0x8d949,45,59),(0x4fff6,47,49),(0x6ec1e,49,52),(0xfb4bb,49,53),(0x125c37,50,57),(0x6b665,51,54),(0xfc5e3,52,53),(0x19ed36,52,57),(10396,53,55),(0x95550,54,56),(0x8405b,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(35700,![2,1,-2,1,1,-1,0,1,-3,-4,2,0,3]),(272,![24,8,-20,10,12,-7,-5,15,-28,-40,18,0,27]),(1428,![9,13,2,-40,24,-19,4,2,1,-4,-11,16,-10]),(16524,![2,1,4,2,-1,-3,2,-2,0,0,-1,2,3]),(988,![9,-14,-30,-3,11,1,40,-10,-24,27,-15,-18,9]),(227,![12,-27,1,8,39,27,-24,-18,23,-14,-40,-3,20]),(1429,![27,23,-12,12,26,-13,2,2,-40,-22,9,-9,-5]),(801,![1,-6,40,24,-22,-22,14,2,-6,-12,11,-4,14]),(2475,![1,-21,-15,40,1,11,-18,7,-6,15,0,-11,8])]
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
theorem conclusion : AffineWireTree.Solves t13848 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13848

namespace W113Vega13.C00.N13849
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13849
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13849.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,24810,0x1100102111100,[.raw 2 0x17df55f 27 0x143b0f350f340a2e0f2d28230220061f0212121102104117013a02]⟩,⟨2,41665,0x1000102111100,[.raw 2 0x1fdf55f 10 0x13b0203020206013302]⟩,⟨2,0x33b00,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13b0209020306012d02]⟩,⟨2,63293,0x110101000112,[.raw 2 0x35ddfd7 8 0x139020138020304]⟩,⟨2,25445,0x1000120111100,[.raw 2 0x1fdf55f 23 0xa3b053505310530052d0a23021a061802101413013302]⟩,⟨2,0x3b748,0x120101010001,[.raw 2 0x37dddfd 14 0x139013801310601320203020106]⟩,⟨2,67951,0x110101001112,[.raw 2 0x35ddf57 8 0x139020304013802]⟩,⟨2,20889,0x1001010111002,[.raw 2 0x1f7757f 8 0x138020304013902]⟩,⟨2,63349,0x1001010120001,[.raw 2 0x1f777fd 10 0x1380201370203020206]⟩,⟨2,24235,0x1001010121001,[.raw 2 0x1f7777d 10 0x1380203040137020204]⟩,⟨2,67739,0x11021000011,[.raw 2 0x3d7dff5 21 0x13a020a350531052c0a230219041804100a0b1411]⟩,⟨2,54471,0x111021000011,[.raw 2 0x357dff5 23 0x133020a3b053505310530052d0a23021a061802101413]⟩,⟨2,1887,0x1001010120011,[.raw 2 0x1f777f5 10 0x1380201040131020204]⟩,⟨2,47571,0x110210001111,[.raw 2 0x35f7f55 10 0x130020b04013b020904]⟩,⟨2,20805,0x110012001111,[.raw 2 0x35f7f55 10 0x12d020304013b020904]⟩,⟨2,20651,0x1001010120111,[.raw 2 0x1f777d5 30 0x3c382d370f3414320f30232c022a0421061d3a1a02180e0e018c19013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13849.length) := [(16116,0,0),(30696,0,1),(31009,0,2),(31098,0,3),(31839,0,4),(30579,0,5),(30250,0,6),(30978,0,7),(30326,0,8),(30117,0,9),(30739,0,10),(31038,0,11),(30433,0,12),(16329,1,1),(30603,1,2),(29678,1,3),(31137,1,4),(30605,1,5),(31448,1,6),(30740,1,7),(30832,1,8),(30273,1,9),(31425,1,10),(30162,1,11),(30249,1,12),(15842,2,2),(31517,2,3),(30362,2,4),(31003,2,5),(30710,2,6),(30829,2,7),(30833,2,8),(30884,2,9),(31110,2,10),(31408,2,11),(30854,2,12),(16163,3,3),(30415,3,4),(31166,3,5),(30211,3,6),(31480,3,7),(30716,3,8),(31003,3,9),(30707,3,10),(31949,3,11),(31291,3,12),(95095,3,39),(0x25d767,3,46),(0xae495,3,49),(0x1b5fef,3,50),(0x2a13d2,3,52),(16052,4,4),(30535,4,5),(30620,4,6),(30873,4,7),(30487,4,8),(30250,4,9),(30710,4,10),(30535,4,11),(30510,4,12),(15514,5,5),(30919,5,6),(31024,5,7),(31023,5,8),(31159,5,9),(30917,5,10),(31133,5,11),(31106,5,12),(15777,6,6),(30473,6,7),(31298,6,8),(31334,6,9),(31076,6,10),(30421,6,11),(30958,6,12),(15804,7,7),(30626,7,8),(30635,7,9),(30849,7,10),(31260,7,11),(31115,7,12),(15636,8,8),(31483,8,9),(30929,8,10),(30781,8,11),(31248,8,12),(16010,9,9),(30734,9,10),(30934,9,11),(31590,9,12),(52128,9,57),(0x37bc54,9,59),(15574,10,10),(30791,10,11),(30630,10,12),(15808,11,11),(31183,11,12),(0x18538a,11,26),(0x14658b,11,29),(0x87775,11,33),(0x1e7c41,11,35),(0x1a1d81,11,49),(0x20de2f,11,50),(0x18babe,11,54),(15683,12,12),(0x1929cf,12,35),(58480,16,34),(0xf809d,24,34),(0x3cf40,24,49),(0x7c2bd,24,57),(99075,26,34),(0x413ee,26,47),(0x2d462,26,51),(46737,26,57),(93311,26,59),(0x4f2d9,29,45),(19214,29,48),(43857,29,55),(0x27892,33,55),(0x21fab,34,39),(0x1017fd,34,45),(0x52d67,34,48),(0x21216,34,49),(0x11c74e,34,51),(0xba68e,34,53),(0x3126a,34,55),(7657,34,58),(12082,35,39),(0x45e8ae,35,47),(0xf5f40,35,55),(0x115df6,35,59),(0x2e2665,36,49),(1077,39,39),(7813,39,44),(2300,39,52),(10205,39,57),(0x7397a,44,48),(0x3e7ff,44,49),(0xc25fa,44,55),(0x268143,47,49),(0x15d9e7,47,52),(0xf0fdb,47,56),(0x47ecc,48,48),(36475,48,52),(0x344e7,49,49),(0x154c94,49,51),(30713,49,52),(0xfbb6c,49,59),(0x6acc6,50,52),(0x186a0,50,57),(0x9e369,50,59),(0x9bfe3,51,54),(87274,52,52),(0x324e7,52,57),(0x106df9,52,59),(0x8cb36,54,55),(50551,54,59),(0x148a1d,55,57),(0x86e72,56,58),(0xb53e4,56,59),(0xbba81,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(793,![7,1,-12,1,-5,-2,-1,-21,-20,-10,27,1,40]),(1576,![8,3,40,1,-23,-1,7,-29,2,1,16,3,-16]),(1122,![25,17,8,10,14,-6,-20,17,-22,-40,8,10,-20]),(355,![35,16,9,0,28,-40,9,-17,10,21,-28,21,18]),(236,![8,-40,14,38,-9,8,-19,11,-3,8,-10,25,14])]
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
theorem conclusion : AffineWireTree.Solves t13849 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13849

namespace W113Vega13.C00.N13853
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13853
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13853.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,13177,0x2100100111100,[.raw 2 0x37df55f 6 0x13602012b02]⟩,⟨2,0x60232,0x110201000110,[.raw 2 0x35fdfd7 8 0x13802012f020704]⟩,⟨2,0x4454d,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602013302]⟩,⟨2,0x23f39,0x120101011001,[.raw 2 0x37ddd7d 27 0x131012f012d060a3805350a32052b0a22041a02180210020d1413]⟩,⟨2,45324,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x1d702,0x211011000011,[.raw 2 0x3d75ff5 6 0x13302013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13853.length) := [(9886,0,0),(20914,0,1),(21054,0,2),(20780,0,3),(20489,0,4),(22187,0,5),(22556,0,6),(20168,0,7),(20869,0,8),(22562,0,9),(21078,0,10),(21875,0,11),(22312,0,12),(0x55c7f,0,49),(10411,1,1),(21230,1,2),(21150,1,3),(20878,1,4),(21710,1,5),(21439,1,6),(21599,1,7),(21725,1,8),(21627,1,9),(21108,1,10),(21019,1,11),(20619,1,12),(0x1fb698,1,53),(10596,2,2),(21107,2,3),(21256,2,4),(21442,2,5),(21684,2,6),(21075,2,7),(21153,2,8),(21444,2,9),(21216,2,10),(21338,2,11),(21618,2,12),(10385,3,3),(21211,3,4),(21687,3,5),(22002,3,6),(20864,3,7),(20998,3,8),(21643,3,9),(21016,3,10),(21594,3,11),(21797,3,12),(0x90e21,3,13),(0xeabf9,3,24),(0x584b53,3,34),(0x999cf,3,43),(0x27308b,3,46),(0x232bdb,3,52),(0x2850d,3,53),(0xb231e,3,54),(0x1f4c90,3,56),(10346,4,4),(21686,4,5),(21840,4,6),(20966,4,7),(21196,4,8),(22070,4,9),(21248,4,10),(21471,4,11),(21682,4,12),(10348,5,5),(20526,5,6),(21895,5,7),(21591,5,8),(20557,5,9),(21592,5,10),(20612,5,11),(20603,5,12),(10029,6,6),(22385,6,7),(21711,6,8),(20388,6,9),(21559,6,10),(21174,6,11),(20519,6,12),(9829,7,7),(20466,7,8),(22203,7,9),(21251,7,10),(22162,7,11),(22854,7,12),(0x1d2292,7,49),(10486,8,8),(21634,8,9),(21317,8,10),(21443,8,11),(21654,8,12),(10100,9,9),(21425,9,10),(20802,9,11),(20603,9,12),(10532,10,10),(21511,10,11),(21259,10,12),(10372,11,11),(21392,11,12),(0x52606,11,45),(0x10f068,11,49),(0x210406,11,56),(10500,12,12),(0x2b847b,12,35),(0x5bb52,12,45),(0x1cb89,13,18),(71341,16,24),(0x3bf3d,16,44),(0xb1004,16,45),(0x4c982,16,50),(8134,16,53),(0x1ad9a,18,25),(0x11c8a4,18,34),(0x352a6,18,47),(0x5845e,18,49),(0x75115,23,34),(0x7a2c1,23,47),(0xde7d5,24,34),(0x4a83f,24,36),(0x77337,24,47),(0x8eb02,24,51),(0x88709,25,36),(61565,25,43),(0x41955,25,45),(30272,25,46),(0x9872e,25,49),(0x37161,25,50),(0x1a5545,26,36),(0x198ccd,26,51),(0x2b6ec,26,54),(0x6dd29,29,36),(0x35af8,29,49),(0x3ea6f,29,51),(0x1a000,31,34),(0x42473,31,47),(0x3cc96,31,49),(0xa1c28,34,35),(0x2d13f4,34,45),(0x2c4a99,34,49),(0x150c6d,34,50),(0x1b39e3,34,55),(0x1f677c,35,43),(0xf1569,35,47),(0x3976cb,36,49),(0x248d09,36,50),(0xc2eab,36,52),(0x25d79,36,53),(0x10aeee,36,55),(0x3c8d2d,36,56),(49905,40,49),(0xe3046,44,47),(0x193dba,44,51),(0x1a55c7,45,47),(0x30494,45,54),(0x1670f6,47,50),(0x1524b0,48,51),(0x556f5,49,49),(0x1008c8,49,51),(0x85145,51,51),(0x22673a,51,56),(0xe38ba,52,53),(0x2a182d,52,54),(80608,53,53),(0xe14be,53,54),(0x73dc9,53,56),(0x14074f,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x20190,![2,4,0,0,2,-1,-1,-3,-2,-2,1,1,2]),(84,![15,40,-1,2,22,-11,-7,-32,-18,-16,10,6,21]),(80797,![1,-1,-2,-4,3,1,3,1,0,-2,-3,-1,0]),(171,![9,-6,-16,-40,28,9,26,8,-2,-24,-27,-7,-2]),(171,![40,2,8,17,18,-25,-34,39,15,-32,6,-16,-28]),(1091,![8,-24,5,8,5,-17,6,20,-12,-3,-1,23,40]),(1041,![4,0,7,-3,7,17,-18,-2,0,2,-13,40,-15])]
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
theorem conclusion : AffineWireTree.Solves t13853 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13853

namespace W113Vega13.C00.N13855
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13855
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13855.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x96b404cc321d662e06,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602013302]⟩,⟨2,0x320e271682a6bc8b60,0x2100100111100,[.raw 2 0x37df55f 6 0x13602012b02]⟩,⟨2,0x689b7e41c09f6e1a66,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13902012d02]⟩,⟨2,0x1f6eef09c3e765cef4,0x120101011000,[.raw 2 0x37ddd7f 33 0x131024137413401c33214306e2d062a02295022341d241a10196016100d03c71b]⟩,⟨2,0x22f0ab9d7b89367130,0x1001010211001,[.raw 2 0x1f77d7d 29 0x138020f3641350530052d372c022a0a241221021f021d1410020e7319]⟩,⟨2,0x404dc497f53fadb8,0x211011000011,[.raw 2 0x3d75ff5 6 0x13302013602]⟩,⟨2,0x309160b241ddb75816,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013602]⟩,⟨2,0x5000ced468cb3cf882,0x110101200110,[.raw 2 0x35ddfd7 29 0xf3641350530052d372c022a0a241221021f021d1410020e7319013802]⟩,⟨2,0x37db2e333e13b20394,0x210011000111,[.raw 2 0x3df5fd5 6 0x12d02013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13855.length) := [(0x473e2062169ff31d4a,13,49),(0x3278ae18d830ee05f0,13,52),(0x24f9384d5cd2da1e4,14,14),(0x98b6a85850c4e7ca88,14,45),(0x930771360281264196,14,52),(0x270b449279a5c5379e,14,53),(0x24c1f20cecca69305ce,14,54),(0x24d9d663e60ebe079e,15,48),(0x87ba05d3ab26e65f4a,16,48),(0x12b1a4b35b676e14d82,16,49),(0x1bf2289ab80bbc1378,16,52),(0x13012619345d101cd0,16,54),(0x23711e63abbcc1e048,17,34),(0x7e32465e136648f516,17,53),(0x5dc77535ffae0ad42,18,50),(0x16a28b2b1ec005fc0fa,19,49),(0x8c2e94775698f52f98,19,52),(0xc3db94f6e5521217dc,19,53),(0xcb25883befb9340a9a,21,53),(0x6497b6adbe1f759840,22,52),(0x45e7a393cdd55b27d4,22,54),(0x2e9b368b7117a581c,24,24),(0x1aab06ba2eed63be284,24,34),(0x7a6639f4468a2d4df0,24,36),(0x241ed9ee65ddd7912,24,42),(0x711543206db7fbb5bc,24,47),(0xc48f0bb298b659b45e,24,51),(0x1bd57e102b4513447c,24,56),(0x3cc646aea335839278,24,57),(0x415aa3f5c9b2c510c,25,25),(0xbec49c5d46977b914,25,29),(0x5d5083bca8febbf716,25,55),(0x32f6c4a55a05e3db5e8,26,36),(0x894db3a05f0a6913a8,26,43),(0x21eb7ef2a8dc234a458,26,57),(0x2b3ef683680e31b8,29,29),(0x588acf56d6e917eba0,29,31),(0x94e21d1f02efb9780,29,36),(0x3ab10f6ebca1f9fdf4,29,44),(0x8f279df0aecd71fa2c,29,48),(0x197c651cc98027d0466,29,51),(0x5539c6212ca2afe746,29,53),(0xdc4a0a4e0d7584c5b8,29,57),(0x120db8ee2e01be16882,30,48),(0x21c3b7f6599aa013d58,32,36),(0x1518813023bd1f80c8,33,49),(0x32a260534819c3c8f2,33,52),(0x1bcc96242f73f2b7b64,34,47),(0x657809e7c40fb410386,35,52),(0x521b2d088a5b2358056,36,44),(0x3d277998adf0c0177d4,36,55),(0xb2d9a39104469c6aba,36,56),(0x1dcfbf2767d7c0975d,38,53),(0x6fb5717900b033723,39,50),(0x2516fe35efe267dcbf,39,54),(0x878b6d6d54cf71acc,41,49),(0x68a91e67a672e6a2c,42,53),(0x1598093ce6964a8492b,43,56),(0x124702c0f3ea5fc6994,44,44),(0x2c82b7d38517f1b469a,44,48),(0xba34d1465f04aa513f,44,51),(0x5b99bad2b4d38c269f7,44,57),(0xb76bdb24d4e45ced56,45,48),(0xcdae736212ce55a1a8,46,46),(0x1a70918780eb84aaca,46,49),(0x1171bd51a54adf8a811,46,52),(0x19ef3ce015998423402,46,53),(0x10a7dac800f5c08530b,46,55),(0xc65390739b97efe623,46,56),(0x178f07b788b8bd21746,47,50),(0x1f58e5fb2ccf9471e5f,47,55),(0x42461b2e597564daf2,47,56),(0x15b6d2df2ba852eab6,48,48),(0x1cab92d93eac1e9694b,49,49),(0xd51749ea945a10a3d7,49,56),(0x150ffe38fdb933cf76,50,55),(0x75ad862348eaea633e,52,52),(0x1670dd062a5cc65935f,52,53),(0xaf81667a996ffbc78,52,57),(0x248ec141d5ae0db904,53,55),(0x28be2056cbb76293e2f,54,57),(0x166ec04e79a8a5e419b,55,56),(0x2459f76bbd28db14427,55,57)]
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
theorem conclusion : AffineWireTree.Solves t13855 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13855

namespace W113Vega13.C00.N13856
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13856
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13856.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1d819,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602013302]⟩,⟨2,0x431e7,0x1000120111100,[.raw 2 0x1fdf55f 21 0xa3905380a3605310a240219061802101411013302]⟩,⟨2,0x1e98a,0x1101100111200,[.raw 2 0x175f57f 8 0x136020904013902]⟩,⟨2,39976,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,26751,0x1101100111002,[.raw 2 0x175f57f 8 0x12f020b04013902]⟩,⟨2,69255,0x211011000011,[.raw 2 0x3d75ff5 6 0x13302013602]⟩,⟨2,52610,0x11011020011,[.raw 2 0x3d75ff5 29 0x32391438143514331e310530121d0a1a06190e18040f080d4b19013602]⟩,⟨2,0x216ed,0x110101200110,[.raw 2 0x35ddfd7 23 0x5390a361e35192c012a0821021f021d0a103713013802]⟩,⟨2,77963,0x120101011001,[.raw 2 0x37ddd7d 14 0x137013301310601340133013206]⟩,⟨2,75407,0x20110001111,[.raw 2 0x3fd7f55 29 0x13002053805371e361e351e3219310a2c1423021d0812040e100d3719]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13856.length) := [(769,0,0),(1586,0,1),(1129,0,2),(1985,0,3),(1928,0,4),(1768,0,5),(1250,0,6),(1873,0,7),(1209,0,8),(1623,0,9),(1807,0,10),(1560,0,11),(1762,0,12),(817,1,1),(2216,1,2),(1502,1,3),(887,1,4),(1557,1,5),(1812,1,6),(1660,1,7),(1490,1,8),(1260,1,9),(1937,1,10),(2078,1,11),(1553,1,12),(0x31a08,1,29),(1528,2,2),(1453,2,3),(484,2,4),(1229,2,5),(2259,2,6),(1768,2,7),(1445,2,8),(1188,2,9),(1751,2,10),(2856,2,11),(1401,2,12),(690,3,3),(2008,3,4),(1496,3,5),(1665,3,6),(1109,3,7),(1991,3,8),(1734,3,9),(1405,3,10),(1142,3,11),(1826,3,12),(0xc1ba3,3,29),(0x40cb84,3,34),(0x278180,3,43),(0x1eedf3,3,46),(0xf24e9,3,48),(0xa71c8,3,50),(1032,4,4),(2197,4,5),(946,4,6),(1892,4,7),(1564,4,8),(1715,4,9),(1774,4,10),(913,4,11),(1545,4,12),(818,5,5),(1602,5,6),(1323,5,7),(1987,5,8),(1958,5,9),(1248,5,10),(1097,5,11),(1718,5,12),(887,6,6),(1963,6,7),(1339,6,8),(1367,6,9),(1835,6,10),(2328,6,11),(1416,6,12),(560,7,7),(2285,7,8),(1982,7,9),(1105,7,10),(1154,7,11),(1483,7,12),(735,8,8),(1704,8,9),(1530,8,10),(1841,8,11),(1116,8,12),(896,9,9),(1540,9,10),(1337,9,11),(1273,9,12),(850,10,10),(1547,10,11),(2142,10,12),(1127,11,11),(1619,11,12),(0xeb2bb,11,52),(0x2f1472,11,57),(1056,12,12),(0x2df592,12,57),(22567,13,53),(0x38abc,14,52),(93641,16,24),(0x53820,16,44),(82862,16,49),(32721,16,57),(0x18852,18,43),(95270,18,52),(0x8f6ce,19,49),(0x4f8a2,19,53),(0x99017,19,54),(89227,20,53),(0x6025c,20,54),(0x41dd2,21,53),(74760,23,53),(0x36e41,23,54),(37552,24,24),(0x126a1c,24,36),(0xbd605,24,47),(0x72a16,24,49),(0x41204,24,53),(0x2c40a,24,54),(94229,24,56),(65505,25,43),(0x1fd70,25,46),(0x1d18e,25,47),(0x1759df,26,36),(0x1a995,26,52),(0xab860,27,53),(0x2a67c,27,54),(0x1ad2b1,29,36),(48153,29,47),(95101,29,51),(0x3576a,30,49),(0x21d35,30,53),(0xaf7f9,31,54),(0x3a51ef,34,36),(24326,34,39),(0x22bbcf,34,47),(0x6a3d2,34,49),(0x2e69c,36,48),(0x3efce6,36,49),(0x3c5fa,36,50),(0x1b56f3,36,54),(0x3f97b,36,55),(0x88c60f,36,57),(0xb2697,37,54),(33194,39,48),(3535,39,50),(68855,39,57),(9017,41,53),(6616,42,53),(980,42,54),(0x1332f2,43,56),(0x20e324,44,47),(0x14f6de,46,53),(0x1a71e0,46,54),(0x89acd,47,49),(0x955e0,47,56),(0xe272b,47,57),(0x28aab,48,48),(0x10a9ef,49,49),(0x316f0,49,52),(0x1fd9c3,52,53),(0x22aabe,52,54),(0x1bd849,52,56),(0xeb4f5,53,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1567,![14,7,-7,4,2,-8,-4,-22,-26,-20,29,0,40]),(383,![25,-40,7,-13,-34,15,-3,-10,18,-17,16,-13,-9]),(320,![18,10,11,-27,18,-22,21,-40,29,11,-21,-21,12]),(1348,![10,-18,-40,8,29,13,-20,3,2,12,-4,-31,3])]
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
theorem conclusion : AffineWireTree.Solves t13856 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13856

namespace W113Vega13.C00.N13857
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13857
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13857.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x20b29,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602013302]⟩,⟨2,56795,0x1201100111000,[.raw 2 0x1f5f57f 10 0x1370136012f06012d02]⟩,⟨2,55261,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,77727,0x120101011001,[.raw 2 0x37ddd7d 39 0x131012f012d06018737693501d73403db323730192d012a0a223e1d481a201948102c0e04fb1b]⟩,⟨2,0x3b0cc,0x120101011000,[.raw 2 0x37ddd7f 33 0x1310241340182320a30412f782d032a012928221a1d121a08193016080d02841b]⟩,⟨2,76682,0x1100100211100,[.raw 2 0x17dfd5f 37 0x1360203d635028433019b32029d3002d42d012a03a422141e521c0190197e170a1607a719]⟩,⟨2,0x2bb88,0x110210001110,[.raw 2 0x35f7f57 14 0x1370136013006012f012c012b06]⟩,⟨2,0x24551,0x210011000111,[.raw 2 0x3df5fd5 10 0x12d0201370136012f06]⟩,⟨2,29842,0x1021010100111,[.raw 2 0x1f777d5 33 0x41340182320a30412f782d032a012928221a1d121a08193016080d02841b013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13857.length) := [(6644,0,0),(13064,0,1),(13810,0,2),(13508,0,3),(13633,0,4),(13922,0,5),(13712,0,6),(14304,0,7),(13795,0,8),(13564,0,9),(13629,0,10),(13028,0,11),(13598,0,12),(6822,1,1),(13663,1,2),(13571,1,3),(14199,1,4),(13747,1,5),(13270,1,6),(14427,1,7),(13953,1,8),(13988,1,9),(13189,1,10),(13440,1,11),(12495,1,12),(6871,2,2),(13704,2,3),(13507,2,4),(13684,2,5),(13779,2,6),(13598,2,7),(13623,2,8),(13592,2,9),(13814,2,10),(13642,2,11),(13931,2,12),(0x4fdfc,2,36),(6853,3,3),(13851,3,4),(13732,3,5),(13555,3,6),(13912,3,7),(13783,3,8),(13690,3,9),(13556,3,10),(13570,3,11),(13493,3,12),(0x11a4ce,3,26),(0x14494f,3,29),(0x4b5e38,3,34),(0x644ca,3,48),(0x2c5ab7,3,50),(0x8f400,3,52),(7147,4,4),(13480,4,5),(13364,4,6),(13565,4,7),(13814,4,8),(14011,4,9),(13302,4,10),(14235,4,11),(12883,4,12),(6837,5,5),(13841,5,6),(13388,5,7),(13608,5,8),(13603,5,9),(13878,5,10),(13820,5,11),(14095,5,12),(6963,6,6),(13809,6,7),(13642,6,8),(13475,6,9),(13911,6,10),(13328,6,11),(14229,6,12),(6364,7,7),(13419,7,8),(13706,7,9),(13922,7,10),(14450,7,11),(14179,7,12),(0xf03b8,7,48),(6840,8,8),(13765,8,9),(13654,8,10),(13965,8,11),(13605,8,12),(6969,9,9),(13453,9,10),(13948,9,11),(13082,9,12),(6948,10,10),(13199,10,11),(14198,10,12),(6679,11,11),(12620,11,12),(0x48c07,11,49),(7438,12,12),(0x3364a,14,53),(31866,15,54),(0x647ac,17,34),(91609,18,29),(0x59f96,18,49),(0x505f5,18,50),(25674,18,52),(0x24c39,18,54),(0x3d908,20,54),(54840,23,54),(0x37ae7,24,34),(0x2307b,24,48),(0x43c95,24,53),(0x1ee03,24,54),(0x5df0e,25,49),(0x1fd926,26,36),(0x75bd0,26,47),(0x63dae,26,49),(0xdbd99,26,55),(0x45600,28,54),(89708,29,31),(0x3df9e,29,36),(0x3d94c,29,44),(96613,29,53),(0x840e8,29,55),(0x2e49b,31,50),(0x2cffe,31,52),(0x74af8,31,54),(78404,33,36),(0x87642,33,47),(0x6f35c,33,54),(0x67605,33,55),(30140,34,49),(0xaa968,35,43),(0x8e660,35,48),(0x97bfa,35,52),(0x14b4a5,36,44),(0x25387b,36,48),(0x2b72fb,36,49),(0xfb3d1,36,50),(0x2e8be7,36,53),(0x1503b5,36,54),(31260,39,50),(26007,40,48),(28725,42,53),(3613,44,44),(0x3bbe0,44,47),(36244,44,49),(0x1d20a,44,52),(0x25745,44,53),(0xf4903,44,55),(0xcbef1,45,48),(0x5c3d5,45,52),(0x82c90,45,55),(0xb095a,47,47),(0x1ce7b,47,49),(0x74ce3,47,50),(0x131bcf,47,53),(0x4beb0,47,54),(0x10c4c0,48,48),(0x2abcec,48,55),(0x1699d5,49,49),(92932,49,54),(0x17e98a,49,55),(0x81a36,50,53),(0xc0dbc,52,54),(0x2f628,52,55),(0x45c59,53,53),(0x5c83a,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(490,![7,-22,6,-3,-24,7,16,0,-5,-16,17,-18,40]),(26933,![0,2,-2,4,4,-2,1,3,-3,-3,-1,-1,2]),(516,![27,30,-4,9,-5,-12,5,-40,-10,1,10,33,21]),(0x31f56,![4,-2,-2,0,2,-1,2,-2,4,-2,0,-1,-2])]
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
theorem conclusion : AffineWireTree.Solves t13857 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13857

namespace W113Vega13.C00.N13859
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13859
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13859.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,88048,0x1120100111100,[.raw 2 0x17df55f 10 0x12e0222020206013602]⟩,⟨2,0x5e55d,0x110201000110,[.raw 2 0x35fdfd7 8 0x13702012f020704]⟩,⟨2,67929,0x11012000011,[.raw 2 0x3d77ff5 10 0x13602012c020c020306]⟩,⟨2,0x1f09b,0x21011000011,[.raw 2 0x3f75ff5 10 0x13602012e0222020206]⟩,⟨2,0x2b08c,0x120101011001,[.raw 2 0x37ddd7d 31 0x131012f012d0605370536053505340a320a22021a02180210020e020d1417]⟩,⟨2,31814,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,57317,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,27921,0x1100102111100,[.raw 2 0x17df55f 10 0x12c020c020306013602]⟩,⟨2,37175,0x1020100111100,[.raw 2 0x1fdf55f 14 0x13401320131012f012d0a013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13859.length) := [(1246,0,0),(2354,0,1),(2265,0,2),(2374,0,3),(2974,0,4),(4018,0,5),(1962,0,6),(3257,0,7),(2547,0,8),(2567,0,9),(2702,0,10),(2717,0,11),(1075,0,12),(0x1fb310,0,47),(937,1,1),(2714,1,2),(2699,1,3),(2164,1,4),(2792,1,5),(2844,1,6),(3489,1,7),(3190,1,8),(3199,1,9),(2497,1,10),(2714,1,11),(2485,1,12),(0xcda2e,1,49),(0x1697e6,1,55),(1669,2,2),(3173,2,3),(2131,2,4),(2123,2,5),(2809,2,6),(2299,2,7),(2982,2,8),(2993,2,9),(2967,2,10),(2702,2,11),(3780,2,12),(1519,3,3),(2257,3,4),(2234,3,5),(2791,3,6),(2441,3,7),(2923,3,8),(2947,3,9),(2895,3,10),(2709,3,11),(3506,3,12),(0x85830,3,13),(0xaa851,3,24),(0x90e9a3,3,34),(0x11cb99,3,50),(0x28efec,3,52),(0x27c6d7,3,55),(1431,4,4),(3040,4,5),(2934,4,6),(3631,4,7),(2829,4,8),(2801,4,9),(2284,4,10),(2715,4,11),(1747,4,12),(0x44fa6,4,36),(649,5,5),(4310,5,6),(3295,5,7),(2813,5,8),(2825,5,9),(1960,5,10),(2734,5,11),(3441,5,12),(623,6,6),(2327,6,7),(2318,6,8),(2322,6,9),(3272,6,10),(2709,6,11),(1429,6,12),(1129,7,7),(2063,7,8),(2048,7,9),(2798,7,10),(2721,7,11),(2004,7,12),(0x1ea673,7,49),(1226,8,8),(2475,8,9),(3074,8,10),(2720,8,11),(2960,8,12),(1243,9,9),(3081,9,10),(0x57e3e,9,11),(2936,9,12),(1288,10,10),(2708,10,11),(3585,10,12),(1352,11,11),(2726,11,12),(0x7a7f5,11,14),(0x44106,11,17),(0xbc327,11,24),(0x200fe8,11,26),(0x13529f,11,33),(53039,11,38),(0x1bfc9c,11,45),(0x78a32,11,49),(0x827c7,11,50),(0x96ae5,11,53),(0x28ce41,11,55),(0xd992c,12,12),(0x4a53be,12,35),(81236,12,46),(0x3dfb9,12,47),(0x2846e,13,18),(0x24e7d,13,36),(49373,16,45),(0x1cf60,16,50),(41830,16,55),(33621,18,25),(0xc7c1c,18,34),(0x3bcd4,18,47),(0xcbe8a,18,49),(0xdfde2,24,34),(0xe8ac6,24,47),(67542,24,48),(16320,24,51),(0x1b65e,25,35),(88656,25,44),(35018,25,45),(0x35307,25,49),(79895,25,50),(71358,25,55),(0xb2936,26,36),(0x637bb,26,49),(0x850fc,29,36),(0x2b92b,31,49),(0x90f7a,33,36),(3284,33,49),(65000,34,35),(0x2577af,34,36),(22060,34,39),(0x1bb09b,34,44),(0x5266e2,34,45),(0x18a5b2,34,49),(0x10cb48,34,50),(0x70a91,35,46),(0x3a441c,35,47),(0x20ed50,35,52),(0x6a83f,35,53),(0x208242,36,44),(0x2fe8e2,36,46),(0xab8ff,36,47),(0x2eb1b0,36,50),(0x98156,36,52),(0xc177a,44,47),(0x6faeb,44,51),(0x6e789,45,47),(0x85009,47,50),(0x13f3d2,49,49),(0x111a59,51,54),(0xee6bb,52,55),(41691,53,53),(0xa15f6,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1110,![20,40,0,1,26,-7,-3,-36,-22,-22,9,0,14]),(47315,![2,-4,1,2,2,-1,-3,4,-3,-3,3,0,2]),(246,![28,0,-31,-23,26,14,8,23,-10,-10,-16,0,-40]),(22131,![4,2,0,3,-2,-3,-3,1,2,2,2,0,-3]),(261,![25,-2,-7,-6,0,-40,40,12,8,8,-17,0,29])]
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
theorem conclusion : AffineWireTree.Solves t13859 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13859

namespace W113Vega13.C00.N13862
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13862
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13862.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x45973,0x110121000110,[.raw 2 0x35ddfd7 12 0x1390136012c020308013702]⟩,⟨2,3892,0x1100102111100,[.raw 2 0x17df55f 10 0x12c020c020306013602]⟩,⟨2,0x22357,0x1001020111001,[.raw 2 0x1f7f57d 12 0x1370201390136012c020308]⟩,⟨2,0x18881,0x1100120111100,[.raw 2 0x17df55f 12 0x1390137012c020308013602]⟩,⟨2,37851,0x120101011001,[.raw 2 0x37ddd7d 26 0x138013301310650395035503201260a1d2a1a0a150a1001b911]⟩,⟨2,0x1b9dd,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,79870,0x110101021000,[.raw 2 0x35ddf7f 29 0x131020f390a3805370f32052d0f2c0a22081d021b141a0819020e3719]⟩,⟨2,30433,0x1001010120111,[.raw 2 0x1f777d5 29 0xf390a3805370f32052d0f2c0a22081d021b141a0819020e3719013102]⟩,⟨2,0x2aba8,0x11012000011,[.raw 2 0x3d77ff5 10 0x13602012c020c020306]⟩,⟨2,34177,0x1110010201110,[.raw 2 0x15f7f57 14 0x13902230203060136012f012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13862.length) := [(4784,0,0),(8457,0,1),(9106,0,2),(7875,0,3),(7878,0,4),(8307,0,5),(9537,0,6),(8061,0,7),(9638,0,8),(8376,0,9),(8386,0,10),(8380,0,11),(8456,0,12),(4187,1,1),(8776,1,2),(8603,1,3),(8295,1,4),(8743,1,5),(8650,1,6),(8779,1,7),(9139,1,8),(8849,1,9),(8341,1,10),(8579,1,11),(8186,1,12),(4327,2,2),(8314,2,3),(8752,2,4),(8426,2,5),(8909,2,6),(8207,2,7),(8487,2,8),(8351,2,9),(8691,2,10),(0xd6a92d,2,11),(8882,2,12),(0x4644a4,2,36),(4627,3,3),(8907,3,4),(8866,3,5),(7978,3,6),(9163,3,7),(8096,3,8),(8846,3,9),(8776,3,10),(8691,3,11),(8642,3,12),(0xb0cdc,3,44),(0x2558b,3,52),(4096,4,4),(8925,4,5),(8311,4,6),(9251,4,7),(9211,4,8),(9115,4,9),(8280,4,10),(8685,4,11),(7940,4,12),(4356,5,5),(8296,5,6),(8765,5,7),(8184,5,8),(8666,5,9),(8738,5,10),(8761,5,11),(8738,5,12),(4694,6,6),(7970,6,7),(9048,6,8),(8286,6,9),(8563,6,10),(8443,6,11),(8773,6,12),(0xb12ec,6,53),(4475,7,7),(7733,7,8),(8651,7,9),(8910,7,10),(8762,7,11),(8913,7,12),(3952,8,8),(7972,8,9),(8976,8,10),(8636,8,11),(9473,8,12),(4298,9,9),(8818,9,10),(8823,9,11),(8887,9,12),(4245,10,10),(8454,10,11),(8299,10,12),(0x12dc63,11,11),(8413,11,12),(0x179905,11,14),(0x2c5e4,11,17),(0x1d707,11,29),(0x1c3c19,11,44),(0x49ddcc,11,49),(0x59cc27,11,52),(4013,12,12),(0x906b7,12,29),(0x121d34,12,52),(0x2d4c8,14,36),(0x1c5e8,14,44),(4890,14,52),(0x47ebf,17,36),(28795,17,53),(0x2ce39,17,56),(54807,18,29),(0xd4924,18,49),(0x8d8dc,18,57),(20850,22,52),(0x21954,23,53),(0x2816f,24,47),(0x4ef96,24,53),(0xb572c,24,56),(0x346e6,24,57),(0x45b81,26,52),(49572,27,56),(96134,29,35),(0x32d1e,30,53),(83829,30,57),(0x4e561,31,53),(0x565ae,31,56),(0x10e56e,31,57),(0x1fce5,32,57),(0x42b1f,34,47),(0x2e200a,35,47),(0xa6242,35,48),(0x32763,35,52),(0x241a23,36,49),(0x20e0a,36,56),(26353,39,49),(49318,39,53),(13433,39,57),(0x1cc5b,43,56),(0x1004f0,44,47),(20872,44,48),(0x161263,44,49),(0x15b5ba,44,53),(0x2a330,44,56),(0xcf04d,44,57),(0xe5a95,45,53),(20464,46,48),(0x3e816,46,52),(0x152c97,46,53),(0x7e638,47,49),(0x69b5c,47,50),(0x68373,47,52),(0x1c40cb,48,49),(0x77463,48,55),(0x2a99c,48,56),(0x487ce,48,57),(0x7933d,49,49),(0xd29a2,49,56),(0x2fa93,49,57),(0x1e35e,50,52),(0xc382b,50,57),(0x94526,52,53),(0xbdd56,52,56),(0x3567a,53,56),(38415,53,57),(0x399b3,54,56),(6618,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2584,![1,2,-1,0,3,-1,0,-1,-4,-2,2,0,3]),(927,![13,17,-13,1,27,-9,-3,-14,-40,-18,20,2,32]),(1437,![40,0,12,-26,-16,-15,33,-26,20,-16,0,-10,7]),(1614,![7,0,20,-30,-9,5,14,-15,40,15,-33,19,-31]),(26666,![2,-2,-3,-1,0,0,-4,2,2,0,2,-2,-3])]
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
theorem conclusion : AffineWireTree.Solves t13862 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13862

namespace W113Vega13.C00.N13864
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13864
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13864.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,80464,0x1102100111100,[.raw 2 0x17df55f 8 0x13a020204013602]⟩,⟨2,19916,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x24ac4,0x1001120111000,[.raw 2 0x1f5f57f 21 0xa3a05370a3605310a240219061802101411012d02]⟩,⟨2,0x18744,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13a02012d02]⟩,⟨2,0x23178,0x1120100111100,[.raw 2 0x17df55f 31 0xf3a0a3805341932142e052c0a231e220c210210040f020e0a0b321b013602]⟩,⟨2,0x29810,0x120101011000,[.raw 2 0x37ddd7f 40 0x1310202c53802c53407cf32643004a62d162a122903902202841d01b41a501903e016500e11e31b]⟩,⟨2,79462,0x1001010211001,[.raw 2 0x1f77d7d 19 0x1370205380a350a2c021f021d0410020e0f0f]⟩,⟨2,0x3128e,0x12011000011,[.raw 2 0x3df5ff5 8 0x13602013a020204]⟩,⟨2,23691,0x10210001111,[.raw 2 0x3df7f55 10 0x13002013a012c012b06]⟩,⟨2,30997,0x110101200110,[.raw 2 0x35ddfd7 19 0x5380a350a2c021f021d0410020e0f0f013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13864.length) := [(5189,0,0),(12094,0,1),(10758,0,2),(11606,0,3),(11172,0,4),(10776,0,5),(11534,0,6),(10772,0,7),(10927,0,8),(11433,0,9),(12056,0,10),(11775,0,11),(11856,0,12),(4727,1,1),(12296,1,2),(11578,1,3),(10338,1,4),(12282,1,5),(11252,1,6),(11798,1,7),(11041,1,8),(10449,1,9),(11058,1,10),(10671,1,11),(11566,1,12),(0x1bdf6d,1,49),(4734,2,2),(12128,2,3),(11932,2,4),(10521,2,5),(10685,2,6),(11418,2,7),(11171,2,8),(11669,2,9),(12106,2,10),(10733,2,11),(11174,2,12),(4718,3,3),(11842,3,4),(11085,3,5),(12226,3,6),(10586,3,7),(11866,3,8),(11715,3,9),(9896,3,10),(11763,3,11),(11016,3,12),(0x7d6905,3,34),(0xec4ec,3,49),(0x96aca,3,52),(5149,4,4),(11806,4,5),(11407,4,6),(11314,4,7),(10775,4,8),(10652,4,9),(11748,4,10),(11403,4,11),(11936,4,12),(0x141ffa,4,36),(0x1e93d8,4,58),(5277,5,5),(11503,5,6),(10789,5,7),(11284,5,8),(11700,5,9),(11500,5,10),(11465,5,11),(11393,5,12),(4824,6,6),(12457,6,7),(11445,6,8),(11245,6,9),(11496,6,10),(10809,6,11),(9965,6,12),(5106,7,7),(11093,7,8),(11477,7,9),(11282,7,10),(11799,7,11),(12266,7,12),(5403,8,8),(11005,8,9),(11924,8,10),(11283,8,11),(12009,8,12),(5403,9,9),(11492,9,10),(11085,9,11),(11589,9,12),(4919,10,10),(11293,10,11),(10488,10,12),(5169,11,11),(11073,11,12),(0x1c4630,11,49),(4692,12,12),(0x34370c,12,35),(0x3d4d7,12,49),(0x1abc98,12,52),(0x9ca1b,12,56),(0x22ab9,13,53),(0x22f57,13,57),(0x4e089,14,35),(0x41c2e,17,52),(0x3eb01,18,52),(45009,23,52),(0x47df7,24,34),(0x27d26,24,35),(0x5bf2f,24,36),(49569,24,53),(45705,24,56),(0x56339,24,58),(0x2c97a,25,34),(0x35fef,25,49),(71717,25,52),(0x47d59,25,56),(0x73c5e,25,58),(0x132e63,26,36),(14128,26,52),(0x4f6b7,26,58),(0x114f2d,29,36),(22984,29,53),(0x56991,29,57),(0x413c0,29,58),(0x2d580,30,52),(0x55b22,31,44),(0x1f983,33,52),(0x45f6c4,34,36),(36371,34,39),(0x193446,34,54),(0xbb341,34,57),(0x17c9dc,34,58),(0x138628,35,43),(0x88b64,35,46),(0x138c66,35,48),(0x1b0a96,35,52),(0xdc2b5,35,56),(0x15665f,36,44),(0x45c552,36,48),(0x43a951,36,49),(0x255bc8,36,50),(0x1354a7,36,53),(0x75a9a,36,57),(6324,39,44),(29712,39,56),(0x65840,44,44),(0x13356e,44,53),(0x7ef2c,44,56),(0x37bcc,44,57),(0x210bcf,44,58),(84508,45,53),(0xd3d64,46,49),(0x30c15,46,52),(0x2e9d9,48,58),(0x43b85,49,55),(0x9031d,49,57),(0x7d8d8,49,58),(0xdc285,50,53),(0x7d531,50,57),(0xa45ac,50,58),(0x29296,52,52),(0x67cba,52,53),(0x184d7a,53,54),(0x8a251,55,56),(0x391f4,56,57),(0x3383f,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(660,![7,25,-18,-12,29,-10,-23,13,19,17,-17,-4,-40]),(1407,![18,-16,-27,-5,17,-5,18,-5,2,0,-7,-40,17]),(287,![0,10,20,-40,9,-7,31,-25,8,9,-24,17,8]),(427,![32,-40,36,-12,-10,28,-10,21,10,-13,-29,-10,-22])]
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
theorem conclusion : AffineWireTree.Solves t13864 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13864

namespace W113Vega13.C00.N13867
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13867
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13867.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x562ded67de7623b1e81dc7a,0x1100120111100,[.raw 2 0x17df55f 23 0xa3c053705310a2c0a24021906180210140b1413013602]⟩,⟨2,0x75fd5e734ad2e9347d00388,0x11021000011,[.raw 2 0x3d7dff5 23 0x136020a3c053705310a2c0a24021906180210140b1413]⟩,⟨2,0x2be6430bf88cedf5cf5e26e,0x21011000011,[.raw 2 0x3f75ff5 28 0x13602323c1938193428322d2e052c64221020121d0e110c0f018217]⟩,⟨2,0x85ca78b391457f771bf2c26,0x110101000112,[.raw 2 0x35ddfd7 12 0x13c013b0135022408013702]⟩,⟨2,0x1fef1ef006946a654187eb2,0x1020100111100,[.raw 2 0x1fdf55f 29 0xf3a41380f3532343c323731142e02200c1d02180c160c0f7819013302]⟩,⟨2,0x118e42048631d0367bbd658,0x111011000021,[.raw 2 0x3575ffd 6 0x13302013402]⟩,⟨2,0x4380dd3df9eb47c693882ae,0x1001010111002,[.raw 2 0x1f7757f 12 0x13702013c013b0135022408]⟩,⟨2,0x7ec04cbc84a5177b7bd6640,0x1110010001211,[.raw 2 0x15f7f75 23 0x13c02143b143a0a382335192c061d1218021704113c13]⟩,⟨2,0x3314b32291c9aa023567a8,0x1110010001112,[.raw 2 0x15f7f57 10 0x13c020136012f012c06]⟩,⟨2,0x1cfc4b4a691390cb6e4a042,0x1101100111002,[.raw 2 0x175f57f 8 0x12f020b04013a02]⟩,⟨2,0x669e79efb9064d72a9fc7e,0x1000100111120,[.raw 2 0x1fdf55f 6 0x13402013302]⟩,⟨2,0x24587af02f2c52f56d9422,0x1001010211001,[.raw 2 0x1f77d7d 21 0x13702053c053b23351e2c012a0a240a210c103c11]⟩,⟨2,0x26a211c87ba2a102e3a4bc0,0x1101210001,[.raw 2 0x3f5ddfd 27 0x136012f012c06143c0a350531052c0a230219041804100a0b1413]⟩,⟨2,0x690d13dcd17cc571a42416,0x1101110200,[.raw 2 0x3f5d5ff 23 0x143b143a0a382335192c061d1218021704113c13013c02]⟩,⟨2,0x64aea0861a08e1a291011c,0x21101110000,[.raw 2 0x3f5d5ff 31 0x7d3a7d3802ac3564327d314b2c042906281e206e1d78180a1703c219013c02]⟩,⟨2,0x5b13bd0adbc0bdcc919f6,0x1010110200100,[.raw 2 0x1dd7fdf 12 0x1320224040139020b020106]⟩,⟨2,0x2638d762f19fb9be955262,0x110101200110,[.raw 2 0x35ddfd7 21 0x53c053b23351e2c012a0a240a210c103c11013702]⟩,⟨2,0x208b139b958f0f9abdbfcc6,0x120101010011,[.raw 2 0x37dddf5 45 0x143c053a053805350f310a2c1e240a220e1d06192815413c37390a3569322d310530052f022716180c16019615]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13867.length) := [(0x287e7e7e41f78bf9b7c8ac98,11,26),(0x5f619d1490d086c839d1edc,13,52),(0x7d53956871f66e531d24a48,13,57),(0x164e6b2952f0f7214e66b68,13,60),(0x2d4f53a9a893792f8fa944,14,14),(0x2927ee534bd503a403b49d54,15,34),(0x6a0a7be59ecf78684c5c050,15,36),(0x137e8a93e5a5a7b4ab159e5e,15,52),(0x15ebde2656fd56f68e14c2c,16,44),(0x338e90efaad2122065a5e54,16,48),(0x6f7f568db386ece222a770c,16,57),(0x3b9603ee80cfff309df3480,16,59),(0x20c9bd345fb5de975d47b2c,19,26),(0x570e5e0bd3673c3c40ce96,19,50),(0x185fab33bebf22c01e01bd2,19,58),(0x52885901518eb3fa5e2fa22,19,59),(0x49ac90b61fdb58f41fc7b10,19,60),(0x9100fed3e514b2d8a3adb00,21,36),(0x3d30df8da452fb1b3c29228,21,53),(0x1a03873ed817fb8b64ef448,23,53),(0x8ee45be9fa5b332f9fc2c4,24,24),(0xf60cea0c2d1ae35f6535bc,24,39),(0xefd7c92ef91732d369ab4ce,24,44),(0xa9887d67c79409bbc4089c,25,25),(0x4b62b1a4106085dd9d0466c,25,43),(0xbcd8dd6576f015fa09de63a,25,46),(0x18902a0739d709475a0feaf2,25,47),(0x53a327f34ed75649ed933e4,25,52),(0x1a955efef8905f4584dae2b4,25,53),(0x5b5d602ba8954c44abc1d0e,25,55),(0xa10d0e6781cf177eec35b4,25,57),(0xb14e68ddeaa9ab4ff1d350a,26,53),(0x37db077c2b3bfe3ed65d488,28,34),(0xa051e086c6da871016d3a1a,28,49),(0x3076cc978f341e3428f26a8,29,29),(0x2c64bd31b597dcd0c6a14f96,29,44),(0x183059f8b7195151f9e84ba,29,45),(0x1c566ff4b43e13fea97e29a,29,59),(0x2dd617502713f77ae20af50,29,60),(0xe838d093f632a77ca8ad3c4,30,34),(0x73963bb2214ea9a04a40f0,30,49),(0x60daec198d532627b0a5bc0,31,49),(0xbf70abf02e5cf3ede4c0c2e,31,50),(0xa6127b110ea57312649fbe,31,53),(0x37def6067979ab0e89d066c,32,36),(0x541c43815f15f6080b01988,32,52),(0x8cec44759297af7eb83eaf0,33,36),(0xcd477e0e95d79d4095a99c,33,49),(0xa894dc23e054ee36c00062e,33,60),(0x2f2e1cbb6bbd4d7381dc8d6,36,38),(0xcc7e50799bde697aca1a5a,36,42),(0x53f0e3cf19000a82f91ca1a,36,48),(0x85ae2ecdef23543a53c6a0,38,52),(0xd1478cbf53ba4866edae48,38,53),(0xf94b7971122cc11d6473fa,39,49),(0x223c51c742c8ea807a6a1c7,39,53),(0x1ae9811f5091482f7f0717a,39,59),(0x297a4197136926fbdcf948f,40,49),(0x2c5fd1c90695dd79e8a4ab,40,53),(0x9973b037af034e7ca01726,41,48),(0x1933d6025184b17d17e484,41,57),(0x12e7ab1b365c8c6b40c7066,41,60),(0x71092f32d90c8b855c90e0,42,58),(0x2c0bccfbcb76e4893befe2,42,59),(0x752a824a9d1445ee94164c7,43,43),(0x2a7c06950969d241971c0efc,43,58),(0x779a96617313bb2a421b013,44,47),(0xaea10e5a1202ae3523c5e49,44,52),(0x17842fe1c8762fd7c3b7df34,46,52),(0x1755b1e20bfb0e20d5254246,46,57),(0x3f85f8f5035c87b6739b680,47,58),(0x935f29922b16930c3644c8a,52,52),(0xd69a281a44dd4be15176445,53,57),(0x3db63f0da26c7929727af8cd,55,55)]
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
theorem conclusion : AffineWireTree.Solves t13867 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13867

namespace W113Vega13.C00.N13869
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13869
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13869.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x11a9e2ab306ed1b7c,0x1102111000,[.raw 2 0x3f5f57f 10 0x13c020304012d020c04]⟩,⟨2,0x5b7f6090ea65065c,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13c020c020306012d02]⟩,⟨2,0x3049be74d32cabe0c,0x1101102111000,[.raw 2 0x175f57f 12 0x13c020c020b020308013a02]⟩,⟨2,0x13657c1e27844c818,0x1100102111100,[.raw 2 0x17df55f 10 0x12c020c020306013602]⟩,⟨2,0x2094aea110ff4e150,0x1120100111100,[.raw 2 0x17df55f 23 0x53805340f320f2e1e2206210211020f140b1e13013602]⟩,⟨2,0x3c2941b164cbb1a10,0x110101020110,[.raw 2 0x35ddfd7 31 0x5a3d193b143528340530232d01270621061d141a04180810080e501b013702]⟩,⟨2,0x28f641a7038692550,0x101101210000,[.raw 2 0x375ddff 12 0x13c020b0401300223020c06]⟩,⟨2,0x28d8a18c5b267cd58,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13c02012d020c020306]⟩,⟨2,0x5d3f7a3d12276cd58,0x1101210000,[.raw 2 0x3f5ddff 12 0x13c02012d0222020c020308]⟩,⟨2,0x8dfa53bb156e4b0c,0x101102110000,[.raw 2 0x375f5ff 12 0x13c020b04013a020c020306]⟩,⟨2,0xa9ba7bdb7e4ce0d8,0x110101200110,[.raw 2 0x35ddfd7 29 0x53d053b053823350534052d192c012a0821021f0c100a0b3c19013702]⟩,⟨2,0x2676aa7d3a8b86f4,0x20101011001,[.raw 2 0x3fddd7d 25 0x1380136013106053d05350a22021a02180210040e0a0b0a11]⟩,⟨2,0x34e867d26ac890ad0,0x120101010001,[.raw 2 0x37dddfd 23 0x13d013801330605350531021a021802160210020e0a0f]⟩,⟨2,0x5bcbcdf3e9a7fd1bc,0x20101010001,[.raw 2 0x3fdddfd 25 0x13d013801360605350531021a021802160210020e140b0a11]⟩,⟨2,0x389bc4920378c8990,0x1001010121001,[.raw 2 0x1f7777d 31 0x137025a3d193b143528340530232d01270621061d141a04180810080e501b]⟩,⟨2,0x4b60f7f7688b09fa0,0x21011000011,[.raw 2 0x3f75ff5 23 0x13602053805340f320f2e1e2206210211020f140b1e13]⟩,⟨2,0x1307ebb2096c58898,0x121011000011,[.raw 2 0x3775ff5 23 0x13302463d233823340532052e0126022002181c164b13]⟩,⟨2,0x1888d59dc071da2d8,0x1010210001111,[.raw 2 0x1df7f55 10 0x130020c04013c020b04]⟩,⟨2,0x19cc1f01eb6858a04,0x10012000111,[.raw 2 0x3df7fd5 12 0x13a02013c020c020b020308]⟩,⟨2,0x381b1a32e865195ec,0x10012001111,[.raw 2 0x3df7f55 12 0x13a020304013c020c020b06]⟩,⟨2,0x1bbf313d42f8b9400,0x10210001111,[.raw 2 0x3df7f55 10 0x13002013c020c020b06]⟩,⟨2,0x7e1d7bf758c822e8,0x1010010201111,[.raw 2 0x1df7f55 12 0x1300223020c06013c020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13869.length) := [(0x1f9b48f1fed7b0e3a,3,39),(0x16608520b0767ccca0,11,18),(0x1a391e27a3d7f0208,11,42),(0x9a04194abe8a96690,13,36),(0x71a53af68004b87b0,14,14),(0x8d8a14d441de36e90,14,52),(0xc1924b0c8ad658298,15,48),(0x89bf99940708470,16,16),(0x1e7725152b026b070,16,24),(0x13601f144992f6ba80,16,34),(0xf813b626ace01c680,16,48),(0x283f3f1a95d768410,16,50),(0x98c4899a780614d48,16,56),(0x1af4995240fe7370,17,53),(0x60d35ed0791c523c0,18,47),(0x268afb63109aa0b08,18,49),(0x131aae4b33308221fe,18,61),(0x8e6b54cf0089dbd00,19,26),(0x2717f0df9a666b4a8,19,52),(0x11d41cea0933f26402,19,61),(0x6e4928325e3a9b96a,23,61),(0x169c65d49e0fa64b0,24,31),(0x123abdb201ce6ffea0,24,36),(0x842a90a165603c068,24,44),(0xd452cae516aecf868,24,57),(0x12168d981382067f00,24,58),(0x15833d6614c5b56ec0,25,47),(0x94ccdf63474990760,26,48),(0x26cbb30baacb1410,26,51),(0xa1855114c645b1d8,26,59),(0x723872329b23e381a,28,61),(0x2b1c158e1c90f4d70,29,44),(0x1d5a3adb4f57c5d940,29,45),(0x7a15ac781cf6a1f50,29,52),(0x5dbf144cd4ab3d2b8,29,57),(0x16e5b6e068000bad28,29,58),(0x1390a744af59b90a8,31,61),(0xf6544b91131afae38,32,52),(0x6aaf22a1b907b19d8,32,61),(0x9e85db30154d5f1d0,33,52),(0x1423d4e805bde1bf10,33,61),(0x1e9df1a09be7906ec0,34,34),(0x91c295eb292358c8,34,41),(0x65c76c02e59f98d0,34,42),(0x347766082fc84d4,39,39),(0xc3a08e87b0692485,39,49),(0x16db0319d2918ae90,39,53),(0x14244eb05babcf0bb,41,61),(0x25e498f4c792a3f38,42,52),(0x1327fff1bee485e24,42,53),(0xefcda8f40487674f,42,61),(0x3325d4e9ad5c4aeb44,45,48),(0xe58a417c5389a6ddc,46,47),(0x254b340c1b61d9f314,46,52),(0x1555e9224609bf24d8,47,53),(0x1926a1a2bf2e323284,47,55),(0xdd100550513ba7d8,47,57),(0x3a127321be332cc18,48,48),(0x16f51d114daa3a45f8,48,55),(0x55200808aa0a0951c,48,58),(0x99c33531d8084cd70,49,49),(0xe7c9acbc662c06574,52,52),(0xccde2ef7beb7ed484,52,53),(0xea30fef83aa4a787c,53,53),(0x22233c450afd8ca824,53,59),(0x5207fe5514b73d7c4,53,60),(0x150095916074b6f600,54,54),(0x7a1ef70e32d15d6f4,55,55),(0x570b107164e24b5fc,56,61),(0x1dc5683c49bfecf23,60,61)]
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
theorem conclusion : AffineWireTree.Solves t13869 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13869

namespace W113Vega13.C00.N13872
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13872
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13872.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2bc10,0x1001102111000,[.raw 2 0x1f5f57f 27 0x53e053c05390536053505340a2e052b0418041202111917012d02]⟩,⟨2,0x23aa6,0x11012000011,[.raw 2 0x3d77ff5 23 0x136020a3e05380f2e0a2d0a2c0a23021a021206111e13]⟩,⟨2,0x1dc51,0x120101011000,[.raw 2 0x37ddd7f 38 0x13102643f643a01e13801e13406eb3203c22d162a122901c82201dc1d02841a0390160fb719]⟩,⟨2,0x20721,0x110101021000,[.raw 2 0x35ddf7f 23 0x13102053e0a3b053a053405321422041a0219040d1413]⟩,⟨2,89099,0x110101012000,[.raw 2 0x35dddff 6 0x13102013d02]⟩,⟨2,36615,0x110102011000,[.raw 2 0x35dfd7f 34 0x13102413e01eb3d1e3c01d23a32391438053505321e2c092a60194c112e0e04971b]⟩,⟨2,40998,0x21011000011,[.raw 2 0x3f75ff5 23 0x13602053805340f320f2e1e2206210211020f140b1e13]⟩,⟨2,85794,0x1020100111100,[.raw 2 0x1fdf55f 29 0xf3a41380f3532343c323731142e02200c1d02180c160c0f7819013302]⟩,⟨2,36646,0x1120100111100,[.raw 2 0x17df55f 23 0x53805340f320f2e1e2206210211020f140b1e13013602]⟩,⟨2,0x1df61,0x1110210001111,[.raw 2 0x15f7f55 10 0x130020c020b06013c02]⟩,⟨2,7992,0x1110010201111,[.raw 2 0x15f7f55 25 0x53f0538053705310a2d0a23021a04160410140b1415013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13872.length) := [(9366,0,0),(18696,0,1),(19033,0,2),(18811,0,3),(18626,0,4),(18885,0,5),(18861,0,6),(18633,0,7),(18773,0,8),(18908,0,9),(19001,0,10),(18844,0,11),(18927,0,12),(9326,1,1),(19097,1,2),(18811,1,3),(18566,1,4),(18886,1,5),(18858,1,6),(18599,1,7),(18771,1,8),(18928,1,9),(19051,1,10),(18845,1,11),(18941,1,12),(9261,2,2),(18838,2,3),(19165,2,4),(18759,2,5),(18841,2,6),(19132,2,7),(18904,2,8),(18723,2,9),(18556,2,10),(18849,2,11),(18746,2,12),(9425,3,3),(18789,3,4),(18824,3,5),(18762,3,6),(18880,3,7),(18896,3,8),(18841,3,9),(18916,3,10),(18849,3,11),(18780,3,12),(0x2be61,3,34),(9156,4,4),(18828,4,5),(18704,4,6),(18757,4,7),(18945,4,8),(19008,4,9),(19277,4,10),(18841,4,11),(18675,4,12),(9393,5,5),(18756,5,6),(19023,5,7),(18947,5,8),(18844,5,9),(18833,5,10),(18833,5,11),(18690,5,12),(0x2278a0,5,49),(9356,6,6),(19061,6,7),(18987,6,8),(18880,6,9),(18953,6,10),(18829,6,11),(18592,6,12),(9125,7,7),(18556,7,8),(18879,7,9),(18886,7,10),(18841,7,11),(19322,7,12),(9322,8,8),(18811,8,9),(18772,8,10),(18837,8,11),(19118,8,12),(9393,9,9),(18685,9,10),(18834,9,11),(18883,9,12),(9243,10,10),(18855,10,11),(18948,10,12),(9420,11,11),(18823,11,12),(0xb87b6,11,13),(5535,11,15),(0xb4cd1,11,16),(0x1121c6,11,24),(0x4d1319,11,34),(0x2832a4,11,48),(0x641e4a,11,52),(0x2f0170,11,55),(0x3c6ab6,11,59),(0x4ee5c,11,62),(9193,12,12),(45073,13,56),(24160,13,57),(0x67164,13,62),(33783,14,62),(0x6ff6b,16,34),(93182,16,49),(0x1fbd0,18,34),(0x31cbd,18,63),(68387,19,49),(0x2dc98,24,44),(0x74c6d,24,56),(0xec8f4,24,57),(0x1b4a1,25,59),(0x19b49,28,63),(39398,29,57),(43169,29,59),(0x82947,29,62),(0x689cd,31,34),(0x6ffcd,32,49),(14061,32,63),(46393,33,63),(61737,34,39),(0x185ad7,34,45),(0x160dca,34,50),(0x1dde4,34,55),(0x543dd5,34,57),(0x7df23,34,62),(16957,35,50),(0x3fa21e,35,63),(0x3da3f,36,47),(0x3f2dc7,36,48),(0x22931,36,49),(0x1f3ac,36,57),(3376,41,63),(50459,44,49),(95413,44,50),(0x766d5,44,52),(0xce2ef,44,53),(0xb9bee,44,59),(0x7d511,44,60),(0x39a80,44,63),(0x16804d,45,59),(0x8f18f,45,62),(0x7021e,46,49),(0x70294,46,56),(0x898c2,47,52),(0x111c8f,48,51),(0x63f09,48,62),(0x562d3,49,52),(0x407a3,49,53),(10859,49,60),(0x47c78,50,57),(0x2d4e5a,50,62),(92424,51,59),(0x6f65b,52,55),(0xf1dda,52,56),(0x70602,52,57),(0x2ac42a,52,62),(0xbb09a,53,59),(0x654ea,55,56),(0x5f381,56,63),(0x1c476,57,63),(27793,58,63),(0x67395,59,63),(22449,63,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(654,![22,27,-33,0,30,-11,-7,40,14,-11,-25,0,-22]),(59198,![0,1,-1,1,4,1,2,-3,-2,-1,-3,0,4]),(185,![4,6,-10,8,38,12,23,-28,-25,-11,-32,0,40])]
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
theorem conclusion : AffineWireTree.Solves t13872 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13872

namespace W113Vega13.C00.N13873
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13873
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13873.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xb6e70f864db654e594c0,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13f0224020c06013302]⟩,⟨2,0x186934e422408fd01474,0x1100120111100,[.raw 2 0x17df55f 12 0x13f0224020c020b08013602]⟩,⟨2,0x182f9048d4eab340255c,0x1101102111000,[.raw 2 0x175f57f 21 0x53e05350531021804120211020d0a0b0f11013a02]⟩,⟨2,0x1320cc0de4bde2c18b28,0x1001102111000,[.raw 2 0x1f5f57f 27 0x53e053c05390536053505340a2e052b0418041202111917012d02]⟩,⟨2,0x235a2f05327821b38454,0x110201011000,[.raw 2 0x35fdd7f 25 0x13102193e0f3b0a3605320a2f0a241e22021d0219060e1915]⟩,⟨2,0x355a0c2e864555d48b9c,0x110102011000,[.raw 2 0x35dfd7f 34 0x13102413e01eb3d1e3c01d23a32391438053505321e2c092a60194c112e0e04971b]⟩,⟨2,0x4f1890cc85a404ca08f4,0x110101012000,[.raw 2 0x35dddff 6 0x13102013d02]⟩,⟨2,0xa2e750fc11b1aacbcec,0x110101021000,[.raw 2 0x35ddf7f 23 0x13102053e0a3b053a053405321422041a0219040d1413]⟩,⟨2,0x32ab6ed7ec02c5c060cc,0x1102111000,[.raw 2 0x3f5f57f 29 0x53f0f3e053c053b0a3905360a350f31021d041804121e17012d020c04]⟩,⟨2,0x186cbafdc422661b4de0,0x1001010211001,[.raw 2 0x1f77d7d 27 0x137020a3b05383235052d232c012a14240c211210020e0a0b5017]⟩,⟨2,0xe7fc3a9add5a5510cc4,0x110210001111,[.raw 2 0x35f7f55 10 0x130020b04013c020c04]⟩,⟨2,0x199aeb7aad9d400ac5d0,0x1010010201111,[.raw 2 0x1df7f55 12 0x1300223020c06013c020b04]⟩,⟨2,0x3717f0bb00a44252b2b8,0x101101210000,[.raw 2 0x375ddff 12 0x13c020b0401300223020c06]⟩,⟨2,0x30abaf5ce422bf2a1d50,0x10210001111,[.raw 2 0x3df7f55 10 0x13002013c020c020b06]⟩,⟨2,0x18d71cfcd39dd4a9f14,0x110121000011,[.raw 2 0x35ddff5 10 0x133022404013f020c04]⟩,⟨2,0x1c7803f5aadbbe480f5c,0x101102110000,[.raw 2 0x375f5ff 12 0x13c020b04013d013a012e06]⟩,⟨2,0xd1fa0578518fa5b83cc,0x11021000011,[.raw 2 0x3d7dff5 12 0x13602013f0224020c020b08]⟩,⟨2,0x50eda0609f758078db88,0x111021000011,[.raw 2 0x357dff5 10 0x13302013f0224020c06]⟩,⟨2,0x1f413dd148e8c72d29c0,0x21011000011,[.raw 2 0x3f75ff5 23 0x13602053805340f320f2e1e2206210211020f140b1e13]⟩,⟨2,0x5485719d1e6ea642790,0x1021010100111,[.raw 2 0x1f777d5 30 0x143a193819344b321e2d022a02292822141d141a2816080e01c319013102]⟩,⟨2,0x40b810989954a469c74,0x1010012001111,[.raw 2 0x1df7f55 12 0x13d013a012e06013c020b04]⟩,⟨2,0x6e4536d15707e7a38e4,0x1110012001111,[.raw 2 0x15f7f55 10 0x13d012e012d06013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13873.length) := [(0x6f91207317958b5ef818,11,13),(0x2109ad62b080e236aa8a,13,52),(0x6e4e19f0beb94b0109c8,14,14),(0x1742a58528894172d18,15,34),(0x1a4f94429e5d4e30c9ddc,15,62),(0xfe37aedde8093681a930,16,34),(0x18b644e0e62d5dde69bc4,16,56),(0x13597e1425c1245d983c,17,53),(0xe7913ea216a38669bde8,18,49),(0xd699bd7a2cf45cce266c,19,52),(0x8b75dc412174fe8ae4,20,56),(0x3b6bf335d7bf5b6e9958,24,52),(0x8e3bbc8a048a65f96910,24,53),(0x13c0e57f6b8557bb7b45c,24,56),(0x563bb2e9a5f8d5b04fd0,24,62),(0x157dc84ee38dcad0dc94,24,63),(0x9d8fc758292d0b413d3c,25,47),(0x1ec581e0b97b5f1978c0,25,52),(0x9eb6d94c56ec09e91688,26,34),(0x72955dfcef9aa18e7bd0,28,34),(0x20709196d144d54e45770,29,35),(0x17e68dd1214ec638351f8,29,36),(0x235fc215e463d3cfcad0,29,44),(0x46115bad53004ff52398,29,45),(0x9bb57e461089e673b1f8,29,56),(0x16cd47a5f015e040cea84,29,57),(0x1d3613d49e42c7bb0dfbc,29,62),(0xa578d630466cd1e20,30,34),(0x1ea3bf7b03716868721e0,31,34),(0x766a895559308c15b35c,32,49),(0xaa6d8ae22a81b21028d4,32,62),(0x1373b82cde56919fb6630,33,36),(0xddfed8425f6ce8f924f8,33,49),(0x544ebbd0a1258e7a60b4,33,62),(0x266c6b0dd6db653ec790,34,40),(0x77a5c1b242dad09e93e4,35,47),(0x434e15e32c3ea834d990,36,48),(0x17ebbbde877d9b5ab48c,38,49),(0x9060e2090d28660a6fe,39,44),(0x11d9d86c44e31d66b17c,39,53),(0x9e73a0fc1ddfba9afd8,40,49),(0x21f8f7c3fcb31f40ad3,41,52),(0x10a7ed2943027e955154,41,56),(0xceb59758b7b68d735a8,42,53),(0x12154ac4ee60684eed44,42,58),(0x9a2532e201bc5ccb6a80,44,47),(0x1d6dd2d7a329103ce6a7a,44,59),(0x16a42c30fe70652651db2,44,60),(0xb6a227851111edae8105,46,52),(0x87fa1893afef9c559adc,46,56),(0x632961629556aaaa2576,46,57),(0x56173d4acf4a2c52ff4,47,52),(0x2367f0f416e0951c7201a,47,56),(0x819ed85715d9e0a4fb44,47,57),(0x1cd3ef277c88a7ae21572,47,58),(0x20aec4bf54e283ce24478,47,63),(0x143abe3b4da3277b73f42,48,48),(0xcc0a2e0abef09d2e51ce,48,58),(0xff5d4ca2335a09c2b784,48,62),(0xf43b8bef1f08dc6d6f0a,50,53),(0xe3906a3fc00d3060c69e,50,56),(0x1f1ceb73d7b7666795f9a,50,57),(0xcfbe7fa4e1cef1e325ce,50,62),(0xf113ea0f4089ae61b4f9,52,52),(0x17232372c1a93844b95a7,52,55),(0x776fc5cc21ffc901f450,54,58),(0x11f4241f4f685b2cdce3c,55,55),(0xdbd25588778980e1cbe4,58,62),(0x1e27d419c0a938dfeef6,60,60),(0x3708a6e9814de3a3d6d50,62,63)]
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
theorem conclusion : AffineWireTree.Solves t13873 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13873

namespace W113Vega13.C00.N13875
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13875
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13875.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x25ffe,0x21011000011,[.raw 2 0x3f75ff5 27 0x13602283e0f3814340a32052f052e0221022004111010060f3717]⟩,⟨2,82109,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13d013c012e06012d02]⟩,⟨2,0x2fc34,0x120101010001,[.raw 2 0x37dddfd 21 0x13e02240405350531021a021802160210020e0a0f]⟩,⟨2,84686,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13c02013d012e012d06]⟩,⟨2,74219,0x1020100111100,[.raw 2 0x1fdf55f 29 0xf3a41380f3532343c323731142e02200c1d02180c160c0f7819013302]⟩,⟨2,93383,0x1120100111100,[.raw 2 0x17df55f 27 0x283e0f3814340a32052f052e0221022004111010060f3717013602]⟩,⟨2,18816,0x121001010011,[.raw 2 0x377ddf5 16 0x13e0134013306013d01320131022408]⟩,⟨2,95135,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013d013c012e06]⟩,⟨2,47626,0x110101010002,[.raw 2 0x35dddff 8 0x13e022404013d02]⟩,⟨2,10676,0x110210001111,[.raw 2 0x35f7f55 10 0x130020b04013c020c04]⟩,⟨2,41592,0x110012001111,[.raw 2 0x35f7f55 12 0x13d0131012d06013c020c04]⟩,⟨2,11815,0x10012001111,[.raw 2 0x3df7f55 14 0x13d013a013106013c020c020b06]⟩,⟨2,12435,0x110101200110,[.raw 2 0x35ddfd7 27 0xf3f053b3c350a340a320a2d412c022a1221021d18107d17013702]⟩,⟨2,7100,0x1120110101100,[.raw 2 0x17d775f 18 0x13d013201310224020b0a013e0136013406]⟩,⟨2,69126,0x120101001011,[.raw 2 0x37ddf75 29 0x13f021e3e0a3c143a0a3514343732052c041d0a1a0a18100f0a0d5019]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13875.length) := [(2910,0,0),(4487,0,1),(6659,0,2),(5509,0,3),(5036,0,4),(2721,0,5),(4106,0,6),(6827,0,7),(4451,0,8),(3840,0,9),(5720,0,10),(4856,0,11),(4312,0,12),(2342,1,1),(4112,1,2),(4282,1,3),(4771,1,4),(5606,1,5),(6107,1,6),(3456,1,7),(4852,1,8),(4903,1,9),(4695,1,10),(4899,1,11),(5847,1,12),(1750,2,2),(3684,2,3),(6839,2,4),(4946,2,5),(5627,2,6),(4344,2,7),(5045,2,8),(4570,2,9),(3287,2,10),(4881,2,11),(5703,2,12),(2353,3,3),(5911,3,4),(5242,3,5),(4661,3,6),(4916,3,7),(5225,3,8),(5298,3,9),(4031,3,10),(4871,3,11),(4425,3,12),(0xce428,3,34),(2103,4,4),(3339,4,5),(3896,4,6),(6521,4,7),(4319,4,8),(4012,4,9),(6098,4,10),(4842,4,11),(4706,4,12),(2665,5,5),(5265,5,6),(4150,5,7),(5094,5,8),(5547,5,9),(6007,5,10),(4867,5,11),(3764,5,12),(2423,6,6),(4547,6,7),(4844,6,8),(5061,6,9),(5010,6,10),(4890,6,11),(5006,6,12),(2796,7,7),(4713,7,8),(4170,7,9),(4227,7,10),(4857,7,11),(5277,7,12),(2340,8,8),(4831,8,9),(5299,8,10),(4867,8,11),(5249,8,12),(2547,9,9),(5456,9,10),(4846,9,11),(5095,9,12),(1604,10,10),(4900,10,11),(5328,10,12),(2448,11,11),(4858,11,12),(94752,11,15),(0x19de2c,11,33),(54240,11,44),(0x176090,11,45),(49031,11,48),(0x1a1459,11,49),(0x6b07d,11,55),(0x1250b2,11,56),(0x4460a,11,59),(0x54680,11,62),(1309,12,12),(0xfd5e5,12,35),(0x2efe0d,12,52),(0x24cc0,13,63),(84973,16,44),(33961,16,63),(0x28d28,18,49),(0x36886,18,52),(0x35aab,19,49),(56564,23,52),(0x1c8ed8,24,36),(1605,24,52),(0x2451e,24,53),(0x39b91,24,63),(0x936fe,25,34),(0x1bad4,25,52),(18083,25,56),(0x380e8,25,59),(0x58a7f,25,62),(11244,25,63),(0x2ff61,29,36),(0x50fc0,29,44),(0x6f8237,34,36),(82775,34,39),(0xc9973,34,44),(0x193b2c,34,55),(0x1eca7,34,61),(0x183ef7,35,47),(0x1ea0c2,35,50),(0x2cd914,35,52),(0x145d58,35,59),(41810,36,44),(0x2c3d60,36,45),(0x35211d,36,49),(93452,36,50),(0x3b05a9,36,52),(0x98339,36,53),(0x18c298,36,58),(0x1cc1c3,36,62),(0x5bed3,44,49),(0x83942,44,50),(0x934ba,44,52),(0x42166,45,48),(61881,45,59),(0x67bd3,46,52),(0x98226,47,49),(0x5ce06,49,49),(0x5be0a,49,55),(0xb0947,49,56),(0x2e1fc,49,63),(0x5b857,50,63),(0x36dab,52,55),(93768,52,56),(0x29a0a,52,57),(0x34193,53,59),(0x11bebc,53,63),(0xae4e7,58,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(872,![33,-3,-40,-2,34,0,-2,-1,4,-13,-16,0,12]),(1150,![17,12,3,0,15,-5,-23,8,4,1,-4,0,-40]),(1020,![13,-2,-40,-31,30,23,18,-24,14,18,-40,0,1]),(243,![14,31,37,-40,5,-31,28,-1,-2,-16,-12,0,8]),(553,![19,20,16,5,-4,26,-39,19,-4,4,-29,0,40]),(1364,![16,-31,-24,9,11,20,3,-17,-9,-10,-5,0,40]),(478,![40,-20,19,15,22,-34,-25,40,-9,-23,3,0,0]),(163,![9,-6,-8,-19,38,-29,40,-23,7,-7,-13,0,-19])]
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
theorem conclusion : AffineWireTree.Solves t13875 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13875

namespace W113Vega13.C00.N13876
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13876
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13876.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x66262c2e62d183046c,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13d013c012e06012d02]⟩,⟨2,0x740cb040dbf977f812,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13f013d0131022408013302]⟩,⟨2,0x8702ceefae4b086c74,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13c02013d012e012d06]⟩,⟨2,0x1a450be2f68eb7c154,0x1101210000,[.raw 2 0x3f5ddff 12 0x13c02013d012e012d022208]⟩,⟨2,0x46ced162b53611b0bc,0x101101210000,[.raw 2 0x375ddff 12 0x13c020b0401300223020c06]⟩,⟨2,0x7e09664421c1b9fd20,0x110101020001,[.raw 2 0x35ddffd 16 0x13e022404013f013d0134013301310a]⟩,⟨2,0x30ac66db8a9bd6a93a,0x120101010001,[.raw 2 0x37dddfd 21 0x13e02240405350531021a021802160210020e0a0f]⟩,⟨2,0x232905afe4f05e600a,0x1020110101100,[.raw 2 0x1fd775f 16 0x13d01320131022408013e0134013306]⟩,⟨2,0x10c04ab2ef30d95f80,0x1001010211001,[.raw 2 0x1f77d7d 27 0x137020a3b05383235052d232c012a14240c211210020e0a0b5017]⟩,⟨2,0x3feddb06ffc4cf7502,0x110101020011,[.raw 2 0x35ddff5 16 0x13e01340133022408013f013d013106]⟩,⟨2,0x1651f611cdd5c5d8e4,0x21011000011,[.raw 2 0x3f75ff5 27 0x13602283e0f3814340a32052f052e0221022004111010060f3717]⟩,⟨2,0xa3242d498a2e28a86,0x11021000011,[.raw 2 0x3d7dff5 14 0x13602013f013d01310224020b0a]⟩,⟨2,0x426bd6e52321d14a9e,0x110121000011,[.raw 2 0x35ddff5 12 0x133022404013f013d013106]⟩,⟨2,0x1836f1cad74e0d38d4,0x110121001011,[.raw 2 0x35ddf75 12 0x13d01330131022408013f02]⟩,⟨2,0x2060b46d803f9df8b0,0x10012000111,[.raw 2 0x3df7fd5 12 0x13a02013d013c012e020b08]⟩,⟨2,0x89e8bc80a0c612b8e,0x120101011000,[.raw 2 0x37ddd7f 30 0x13102323f143a1938193419321e2d022a02292822141d3c16080e01c319]⟩,⟨2,0x476c54d32472c97008,0x10210001111,[.raw 2 0x3df7f55 10 0x13002013c020c020b06]⟩,⟨2,0x1d4e2626a34596bcc,0x1010210001111,[.raw 2 0x1df7f55 10 0x130020c04013c020b04]⟩,⟨2,0x5ad6a18a518d34e6,0x1201110000,[.raw 2 0x3f7d5ff 10 0x13c020130020c020b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13876.length) := [(0xfe7ede78d39c29e344,11,14),(0xc8c2210a8240532a7c,11,26),(0xdde1967b8a8d77a80a,13,57),(0x8e340c52e275be5f84,14,14),(0x374ebb2b5a9b8cbce,14,45),(0xda387a87d57d6d5048,15,34),(0x31961f621eb243f4e2c,15,36),(0x39cc76ce3dd5b483dc,16,34),(0x3c0e626be32854294,16,44),(0x11c7a31622161fb22c,16,48),(0xaaca87b8ce004e3c,16,56),(0xc535badc85f59536a8,17,49),(0x3d955cde8be8855926,18,49),(0x3b37381343cfa4b3ae,18,52),(0x111287dd6d91fba7ebc,19,52),(0xbc3cdc30b6edb379a0,19,62),(0x8dc6a0f192c7a8ed64,20,49),(0x65ce9ad492ba368be8,23,49),(0xa84e6aa30fe61fffcc,24,35),(0x393c1b7f6e49bd8f4a,24,44),(0x49113550d8a3325986,24,49),(0x109fc535912c2672ae,24,52),(0x10cbc48756fc86c2252,24,56),(0x35eeda1225e0b6c03a,24,57),(0xbf8bf6bf3a5b80916,25,52),(0x70b358e488fc88f5fe,26,52),(0xa7df693b080d9de0b8,27,35),(0xab0372f3fa49c3d42c,28,34),(0x3228892129ff9354b34,29,35),(0x3fc41932c6ab291ae38,29,36),(0x1c5038fec985164f2c8,29,45),(0x194c95ebe12f137d540,29,49),(0x3b9a6e0cbc329d7346,29,52),(0x55817a06bf6125e46e,29,58),(0x1d95896110102c2ad70,32,36),(0xb8ecba5a91e940c942,33,49),(0x4e29e0e446641f648,33,52),(0xaad23462e8f1460f8,34,40),(0x1172ded35f6e928966,34,42),(0xa8faa6c8142043a2c8,34,48),(0x7f9302b03720ed49e52,35,47),(0x1cbdaf618eb4f2b182a,35,48),(0x9d53451d9bc62eee,35,59),(0x277dfb17b9bab18606e,36,48),(0x1b85eede8a046d60a8,39,44),(0x186d935752ea7d6f71,39,49),(0x1150b0c2a05b9470cd,39,53),(0x5ae8ae81f2a5426fa,40,49),(0x70311843fc0540c14,40,56),(0x30cc2914f98eace2d,41,56),(0x1e94fa49dfa1abd59b,42,49),(0x1cbd7cbc068f31a1b3,42,53),(0x71d79d4272d72bcc3f,44,44),(0x242b84f6231dd4115af,44,60),(0xace2ddec30939ee7d8,45,51),(0x167556d1081e54c4823,46,46),(0x1695a5726495daa1200,46,47),(0xc65043838e480a5eba,46,56),(0x3012a0b0c0e8d15dd63,47,53),(0x77cde94f9ed6954897,47,55),(0x28b8def7c0b7be4b584,48,58),(0x385407dc22765afe4d,50,50),(0x94a6ecedf0ae137ad5,50,53),(0x7c31c82a2b91d5a6f8,50,56),(0x43118f8977c3b8d50,52,57),(0x4fb8aeeb15151e7bbc,52,59),(0xd2eedbae80b38d5ba,53,53),(0x627635f1a05edaaf71,53,59),(0x619e3c8ffdb8e5953e,53,60),(0x4bb2bd57ade9803761,55,55),(0x5828bd58e571efca2f,57,63),(0x18b7eb9d4921a07b1fb,61,63),(0x1edc527d3696501bcbe,62,62)]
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
theorem conclusion : AffineWireTree.Solves t13876 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13876

namespace W113Vega13.C00.N13880
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13880
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13880.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x3ae72e27cd49a0ace070,0x1002100111100,[.raw 2 0x1fdf55f 8 0x13e020c04013302]⟩,⟨2,0x877e65973ec9cce7e8c,0x1020100111100,[.raw 2 0x1fdf55f 25 0xf3b19380a341e3205310a2e06210420061d04182d15013302]⟩,⟨2,0x237b555cd531203cfdc,0x1120100111100,[.raw 2 0x17df55f 23 0x53805340f320f2e1e2206210211020f140b1e13013602]⟩,⟨2,0x6e5ac8acee75e5b6b70,0x110101002110,[.raw 2 0x35ddfd7 6 0x13c02013702]⟩,⟨2,0xb01eccd6094adeaaf14,0x1100111200,[.raw 2 0x3f5f57f 8 0x13e02012d020c04]⟩,⟨2,0x19e1769edcdf07a11e4e,0x12011000011,[.raw 2 0x3df5ff5 10 0x13602013e020c020b06]⟩,⟨2,0x7763a80198b0d9f9430,0x112011000011,[.raw 2 0x35f5ff5 8 0x13302013e020c04]⟩,⟨2,0x1d7b2f84d2afacd76310,0x10012000111,[.raw 2 0x3df7fd5 19 0x13a02053b0533053102180213021204110f0f]⟩,⟨2,0x1a89630dd36ffcf2736,0x10011000211,[.raw 2 0x3df5ff5 10 0x13a02013e020c020b06]⟩,⟨2,0x150837dbefebc04823b2,0x1001010112001,[.raw 2 0x1f775fd 6 0x13702013c02]⟩,⟨2,0x132d8533408132240dc,0x20100111100,[.raw 2 0x3fdf55f 31 0x193e0a3b143a0f3805340f3219311e2202210220041d020f2d190133020c04]⟩,⟨2,0x17ea980f11b0bcec64d4,0x1010010201110,[.raw 2 0x1df7f57 29 0xf3c1e3b053a053805340f320a2d061a0211020f2d150133012f012c06]⟩,⟨2,0x124e23d84ca8b90431e0,0x120101011000,[.raw 2 0x37ddd7f 34 0x13102643a7d387d3402f73201962d0e2a062901c822641d641a01c816280d07cf19]⟩,⟨2,0x5aed3e77de49dd7f34,0x20010101110,[.raw 2 0x3ff7757 27 0x13e013b012d060537053205310a2f052e052c0a24041d060e0f13]⟩,⟨2,0x40cde5f37478ac28eba,0x1021010110001,[.raw 2 0x1f775fd 25 0xf3b0f382d37283205310f2d0a2c1424101d040d2d15013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13880.length) := [(0xc4a8b5e4c3b46c8cd88,11,14),(0x399ca0f1156660fd3d8,11,17),(0x48bf3f3bc50b7efda008,12,26),(0x11702f03040165b9f370,13,47),(0x4da1707f382d62ba92de,13,59),(0x198cd10190e095f19ab4,14,14),(0x215bb17ffa4d2b81696c,15,36),(0x1d77fd99b8bd4efc4e,15,48),(0x357548601271693d96dc,15,59),(0x547cb92314407460c4a,16,49),(0xfc9a2fdc581dc454e74,17,52),(0x59168a8a5063f213bbf6,17,56),(0x1848a0ecd58623664910,18,44),(0xb6669bebab681b28cac,18,46),(0xd0139c9e2d836f21054,18,56),(0x236929261243bd2e2716,21,59),(0x24c3582af46e93a5812c,22,59),(0x18bc7be13aa4e33c0614,23,34),(0xdfb4de6b7c36f3776de,23,56),(0x8b79d436137b06ae9670,24,34),(0x1c9aea865da440fa142c,24,36),(0x1b326f414b5729681efa,24,48),(0x362846a955d68e0708ba,24,56),(0x59f4517769653ea347b4,24,62),(0x14d66b62fc80705b1e1c,25,29),(0x61eb7ad39493d29c036,25,53),(0x397ed88df2ee94f70ab4,26,34),(0x1be45414bfa0e214679c,26,36),(0x36a6cec2d166ddecf91c,26,47),(0x10d5783031eabf92fbac,26,56),(0x19381c07d26f48ff4dc2,26,59),(0x370c8a1ce1e130af804c,27,34),(0x3356f647e63ac951a58,29,29),(0x387e4c3f5558e2844392,29,44),(0x6c7feabd0697c434e846,29,49),(0x1f03df72920a82b5b132,29,51),(0x2c308c5465c391b4229a,29,54),(0x691045d8fa7c9d229da2,29,55),(0x5eb72302569d55ea324,29,62),(0x806b7ad8192e329860a8,31,34),(0x3b91fe6e9ab52d347e0e,31,49),(0x4fb9d623ae3898f40844,31,50),(0x3b2592c950c0d3de0322,31,56),(0x9245f8d7be6ab46eee1c,33,36),(0x2111558622069524862,33,49),(0x56cc99100358b56590ae,33,52),(0x3addd79fefef083229f0,33,59),(0xbd9629c42e94c585be0,34,41),(0x42819063b3950e1b6fc,38,59),(0x662b33419b80318fba8,39,44),(0x73cd7a06a8bef2727a1,39,52),(0x144c4f78df0aa94876d,39,56),(0x15fc2bce6671096f82,41,62),(0xbfb0b432fd1671b37e,42,57),(0x63241ee289af3178922,42,58),(0x3460898a050d50758b6,42,62),(0x59a5c1fba8ca3b1454d1,44,47),(0x1ec72812074ed3c216fb,44,48),(0xa316053a665bf7a1015,44,60),(0x2a543b6125a6507aabde,44,61),(0x3576566a450541a5faee,46,52),(0xb09e19b82c029f693752,46,57),(0x23edf687a22522886fbb,46,60),(0x1513554c5b859327af18,47,49),(0x91ffb06201c0e389725f,47,55),(0x683686591d3e923400e6,48,48),(0x4fa03642f367e7ecd4dd,48,49),(0x9b0f2228818ff8b42077,48,58),(0x277104fda66a543a0791,49,49),(0x411c4771b4ac4cdbdff8,50,57),(0x2300211adddeba030081,50,59),(0x774d1a1c12cd5555d2d4,50,61),(0xe05516c9e9aed6bf35d,52,52),(0x63dc51168b415dfb0b86,52,60),(0x50e377170fe1715a3d70,52,61),(0x245a250b474680c01135,53,53),(0x3641ff021dfc45c3328b,56,57)]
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
theorem conclusion : AffineWireTree.Solves t13880 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13880

namespace W113Vega13.C00.N13881
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13881
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13881.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x151f9d22006e1917d33450,0x1000120111100,[.raw 2 0x1fdf55f 23 0x53e053b05380531052d052c0a24021a08181413013302]⟩,⟨2,0x33a458a4ba7dfea161258,0x1001102111000,[.raw 2 0x1f5f57f 17 0x53d0535052e0219041804120f0d012d02]⟩,⟨2,0x3b88549c0e105c6b27bf0,0x111021000011,[.raw 2 0x357dff5 23 0x13302053e053b05380531052d052c0a24021a08181413]⟩,⟨2,0xb618efccb0f418ddf85b0,0x11021000011,[.raw 2 0x3d7dff5 25 0x13602053e053b05380531052d052c0a24021a0818280b1415]⟩,⟨2,0x301146441938ce30dc430,0x110101002110,[.raw 2 0x35ddfd7 6 0x13c02013702]⟩,⟨2,0x41899f9f54fef9752a03c,0x10102001110,[.raw 2 0x3ddff57 29 0x13d020a3e2d370a3305322d2c01280c19021804120c0e020d3c0b5019]⟩,⟨2,0xcb9ec34bb990d9693a4e4,0x10012000111,[.raw 2 0x3df7fd5 19 0x13a02053b0533053102180213021204110f0f]⟩,⟨2,0x38c200f796046ef5865dc,0x1102111100,[.raw 2 0x3f5f55f 29 0x193d2d3914350f2c082106200c1b021a02191c1802130a115f19013e02]⟩,⟨2,0x1dc5ded392ace7868366c,0x21100111100,[.raw 2 0x3f5f55f 25 0x53d0a3c0f3919320a3128220821081d0c1802162315013e02]⟩,⟨2,0xbc05f8b13e9c1259c071c,0x1001010112001,[.raw 2 0x1f775fd 6 0x13702013c02]⟩,⟨2,0x1709e3e8f48b33521f750,0x1101100111002,[.raw 2 0x175f57f 8 0x12f020b04013a02]⟩,⟨2,0x502793310c01d94dceac8,0x120101011000,[.raw 2 0x37ddd7f 33 0x13102323e323a7d387d3403a93201c82d0c2a08296422781d781a01c81607cf19]⟩,⟨2,0x4adba138dbd46281b8cd0,0x1010010201110,[.raw 2 0x1df7f57 29 0xf3c1e3b053a053805340f320a2d061a0211020f2d150133012f012c06]⟩,⟨2,0x10704c98a40f78d5f4430,0x1021010101100,[.raw 2 0x1f7775f 27 0x13c0137013206053e053b05380531052d052c0a24081d021a1413]⟩,⟨2,0x4e52e6b2dbda3ee698b4,0x1101012110001,[.raw 2 0x17775fd 29 0xa3e2d370a3305322d2c01280c19021804120c0e020d3c0b5019013d02]⟩,⟨2,0x878be4966da0117f3060,0x1021010110001,[.raw 2 0x1f775fd 23 0x53e053b053a053814370f32052c081d020f1413013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13881.length) := [(0x62d17c6542353e27e872c,13,47),(0x15c893b592c0462d2e09bc,13,59),(0x823e679afacc5dc6cf018,13,62),(0x602f7f6ef0d9824a40548,14,14),(0x403fddb7f11c0713c1178,14,26),(0x1e5e75d6fd045ef0649f0,14,53),(0xf09d36832f1173d87aefc,14,62),(0xbf6e4ed8048aa1bd379b8,15,36),(0x56b5064378a76d953f840,15,52),(0x70589ebe2d5a23a0a3630,15,56),(0xadd9434eda808dc09868,15,59),(0x2fac44a547a256ad32338,16,26),(0x29daa90ecf0cf7b7bfb048,16,34),(0x6fcd89ca397ba72dd8d68,16,52),(0xc02d3d631c15377f9aea4,17,53),(0x1a17be679ff564b4ccc90,18,29),(0x728a69b3163468e0451fc,18,47),(0xd752b811f267c3cc9bc4c,18,49),(0xea2dc5285944446fca0b0,22,59),(0x3432b48a2f96437cdfbbc,22,62),(0x43024391ada98ccbba90,24,24),(0x29386f6ec37fa66fb53270,24,34),(0x7f356bd6136107d3f49e8,24,44),(0x7c954759c0a7fada32fa0,24,48),(0x98228accdb046accef9b0,24,50),(0x1d8f7379055e23fe614f6c,24,56),(0x13b8026e5cede2786ebb6c,25,47),(0xcb4803260fb93670bbb14,25,50),(0x15edb0bd5be6c737560240,25,53),(0x70f6d13530461435b7b0,26,34),(0x2fa728367c25a24c0d4966,26,47),(0x7d0976ae8021edd8e7b8,26,60),(0x27505c6a633e4d2b9429bc,29,44),(0x10238ac89e66ee851bd2a8,29,49),(0x1a2c5d7d0022729539a56c,29,52),(0x103f41b749afe92ffcef04,29,55),(0x19e0acf84165b0d6c2a9d4,29,56),(0x115cc874f550e42c046d14,29,57),(0x9ee75dfbcef0bfd6676d4,29,62),(0xce806dd2fed1db7cd9b80,31,34),(0xf2691a14046154babb540,31,50),(0x198f2a02526f1e697304c4,32,52),(0x371eb43bcf40e348cc660,32,60),(0x2f73c6cfabca309aba034,32,61),(0x62c64db16db93be8be460,33,52),(0x24fad1a7d23fdb5283ea7c,33,59),(0x72a984973fffc69026bb4,33,62),(0x8411eed360cbd5c611814,34,38),(0x1564f4b2bb8f1d1ba4b0c,34,39),(0x2548a7e7bbb063267375c,34,40),(0xa5417ceba7c7de567cc8,38,56),(0x176091dc4999de86f42bc,38,59),(0x2fbcac24a0b5a6b23dd5e,38,61),(0x11e0fef7716acd0c253a2,39,44),(0x15b6b4a5894aef2fd9526,39,53),(0x80a4d005ecac03f9889a,39,58),(0x3a5cb88361282b221e14,39,61),(0x1c43f59acb587c7b200dd,40,47),(0x1456144edddc65e4a4e1e,40,49),(0xf8c25be1a3ac490989b0,40,56),(0x8592ad83bf2a09274974,41,49),(0x1673aa5f5cd142e1da738,42,45),(0x208b7db442e939bdb24a2,42,57),(0x212075cc9aded5d33e843c,44,47),(0x47f9605e2857d1cda05734,44,48),(0x1fb8eeec5e98c7bbbe68c8,46,49),(0x1ce62eabbaed65e063dd98,46,52),(0x172bf53bbd4c653f6d5458,46,57),(0x2365faeb30d521eb49c04b,47,55),(0x38a7768dee56dbee836a,47,57),(0x479d1d8770a58d8b0d5ff8,48,48),(0x1127d56850334b75009528,48,58),(0xac086ce09a3fb1325cd5e,49,49),(0x1e93a1b873e4c3d8201fb0,49,56),(0x3fdbabb4636d2984ccd2c0,52,52),(0x231fee2c01ad8bbd63651e,58,61)]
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
theorem conclusion : AffineWireTree.Solves t13881 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13881

namespace W113Vega13.C00.N13883
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13883
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13883.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x52d36dddb4fa0b12212ff356e,0x110201000011,[.raw 2 0x35fdff5 22 0x13e02012a01290128012701261421141a461801af11]⟩,⟨2,0x112c9d03c3e32505d939bb2c,0x110101000012,[.raw 2 0x35ddff7 23 0x13e02053d0539053805320531021f041a0218020e0f13]⟩,⟨2,0x2ef0223d59c5240715477ba50,0x1001120111000,[.raw 2 0x1f5f57f 19 0x53e053b053705330531081802130f0f012d02]⟩,⟨2,0x1f7f6893355794ec30eb58d58,0x10101001112,[.raw 2 0x3dddf57 10 0x13c0138013606013d02]⟩,⟨2,0xa00a21630a401c32afe4cb906,0x120101000011,[.raw 2 0x37ddff5 19 0x13e02053205310220021a02180216020d0a0f]⟩,⟨2,0x101b8df3909c749bd567dfb5c,0x110021000111,[.raw 2 0x35fdfd5 19 0x12d02053e053b053705330531081802130f0f]⟩,⟨2,0x2da98be9918907932103685ee,0x1102111000,[.raw 2 0x3f5f57f 23 0xa3e053d0a3c0a3905350531021908180f11012d020c04]⟩,⟨2,0x1cc7c5b10784068944aba8b7c,0x10021000111,[.raw 2 0x3dfdfd5 25 0x13a020a3e193d143c0a3b0a330a31021a0e18021302121915]⟩,⟨2,0x312bd507f681a34a4a04b3716,0x10012000111,[.raw 2 0x3df7fd5 19 0x13a02053b0533053102180213021204110f0f]⟩,⟨2,0x168ad7a6112fab2b6d861cbd6,0x11012000011,[.raw 2 0x3d77ff5 12 0x13602013c0137012c020c08]⟩,⟨2,0x1a6b4b06f7c181dd58d5ac666,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013e02]⟩,⟨2,0x50422b74330fd1cf4b644450,0x1010012000111,[.raw 2 0x1df7fd5 23 0x13a020c040a3e143d193c0a3905350531021908180f11]⟩,⟨2,0x2b07f5092d4e34006e6a5cfc6,0x120100111100,[.raw 2 0x37df55f 10 0x1310222020206012b02]⟩,⟨2,0x16f7bb1a6fb87db2a9418385c,0x1000100111102,[.raw 2 0x1fdf55f 6 0x13802013302]⟩,⟨2,0x9c45b660d4485af0f6eb5e4e,0x111011000021,[.raw 2 0x3575ffd 6 0x13302013402]⟩,⟨2,0x3696fc30a9f0203258b6f9286,0x1001010110021,[.raw 2 0x1f775fd 10 0x13d0136013406013c02]⟩,⟨2,0x2ca3d21abda0ac7f122e67cfa,0x120101011000,[.raw 2 0x37ddd7f 28 0x13102193d193a193832346432322d032a02291e1d141a3c1601fa17]⟩,⟨2,0x21bfee703d3cefc5edb4a3220,0x121101010001,[.raw 2 0x375ddfd 44 0x53e053d0539053805320a31041d021b0218020e0f150f3c1e3b053a053805340f320a2d061a0211020f2d15]⟩,⟨2,0x18c5b2f9d791d5cc348e2e5dc,0x1101010120001,[.raw 2 0x17777fd 21 0x13d02053a053605350a340a3104210418020e0f11]⟩,⟨2,0x120c7728b08c4928d0a85a6a,0x1021010100111,[.raw 2 0x1f777d5 28 0x193d193a193832346432322d032a02291e1d141a3c1601fa17013102]⟩,⟨2,0x12c3203898014a2b1c3fc7a36,0x110101200100,[.raw 2 0x35ddfdf 48 0x783e283d4b3c0a3b37391e380191321931732c01270c1f0418061001aa1b053e053b053705330531061a021802130f11]⟩,⟨2,0x8fdfb7eb365088f859c3351a,0x1011010200011,[.raw 2 0x1d77ff5 35 0x5a3e4b3d01823b23366e321430372f032a261d1c1a10191816029819013c0137012c06]⟩,⟨2,0x5f2e7837a5efc79494486b114,0x110201011000,[.raw 2 0x35fdd7f 29 0x13102783e0f3d053b053a0a39053814320f2c01271c1a22180a0e3219]⟩,⟨2,0x127b668cec5dadc2e02f0960,0x100101210001,[.raw 2 0x37dddfd 34 0x13e013d0139012c0224020b7d3c7d3b01af32323107270326321d781a321603a913]⟩,⟨2,0x2273c13cfe7144eafea946682,0x1001210100111,[.raw 2 0x1f777d5 29 0x783e0f3d053b053a0a39053814320f2c01271c1a22180a0e3219013102]⟩,⟨2,0x57331b06136f295f1c2f180e,0x1010110200100,[.raw 2 0x1dd7fdf 16 0x132022404013d013c0139013401330a]⟩,⟨2,0x118ff4402a7c2c3e752511a36,0x11010200011,[.raw 2 0x3d77ff5 16 0x13d0135013006013c0137012c020c08]⟩,⟨2,0xf5e9a9d8ed62b9ab5436047c,0x1010110200110,[.raw 2 0x1dd7fd7 40 0x1c33e0a3d0f3b01a03a01a03401aa320a2c0529041d04194a184010040d02c51b013d013c013906]⟩,⟨2,0x54ba1ef73cd6a54aa8a3cb74,0x1021010101100,[.raw 2 0x1f7775f 27 0x13c01370132060a3e053d053a053405310221041d0219020f1413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13883.length) := [(0x49dc0b80e80b7dc5a8f32dfe8,13,14),(0x1a0b32e498583030e247d4f50,13,18),(0x2cd86d9e54df625902b104164,13,19),(0x81fa513451104526b8347ba0,13,26),(0x718f3bd31c04f39b5f54e5420,14,14),(0x19ab2e03a6bafae79d7cccdcc,14,27),(0xa7c03392b69eccc596d5668,14,31),(0x21e577e89f62d24f6901464c4,16,16),(0x36a395e5cd1443d8e06b5a10,16,31),(0x1136a5917b5ffc60a79c88270,16,33),(0x44d9f7e8c70203dba2f178a3c,17,19),(0x3bf56c343680ffa5fd029f578,17,32),(0x9297c0ee8a5f6f74cb50f212,17,44),(0xba7073a034f17ea77e5a63506,17,52),(0x1340a1e885ded58f55920eabc,19,25),(0x43315aafff20ec7ccdc8fd14e,19,53),(0x170ddcc794355317a1d99d094,20,59),(0xf7f2960dea05652f1c6cb02c,22,22),(0x30f193bb6f4d814ae66453094,22,26),(0x42c06aed73b4a63f7a624c6c6,22,59),(0x8b18981931240d10314c47a0,23,24),(0xaecdec52c9994497cc4037142,23,50),(0x3cfc905b9c1562ec00e8f79f4,23,59),(0x26e8d6e787c0a4517e5b97b18,24,24),(0xefe519bd6daa7fc53ab93c70,24,25),(0x1cc043c99f3d8a7ac70d32c14,24,38),(0x5e5b557418c3b97fab85106,24,40),(0x6245671681e5a29b9bb7df890,24,53),(0xe4a5a2e36f70957412cbee10,25,25),(0x176f4f3c0db37b8dade73ea5a,25,53),(0x4efe8c99c8dba589c72f22392,26,59),(0x14a38ed64119217d6fd2dffea0,26,61),(0x176f4f3c0db37b8dade73ea5a,28,61),(0x76b7b83d7621751f0a0ccdd32,29,44),(0x200acba0828f048561def89e,29,45),(0x6d16a9fff3ae92a7e59355446,29,57),(0x4876a3362cb1efc8047dba9a4,30,50),(0x5cf3965a5dfc109c127270e,31,50),(0x1567cdd5dbf6d4ce7bdb6ea3a,33,46),(0x107962ff779359ea29c8a516f8,33,59),(0x7b530924c705b6a89047c5440,33,60),(0x2bb4d9f42da5c5c16c5ad749a,34,38),(0xf054efb81acfc63b19accad1,38,44),(0x3556b9e88ec04be474e24939,38,52),(0x80d493217696ee36c6b05849,38,56),(0x167c169d14cd2ef3f2936ce5,38,57),(0x2fc0b0fbd7c042e0b09dee10f,38,62),(0x88adc7cc7355677eddc4de5,39,44),(0x26f66657003d3801616466366,39,50),(0x1c07374e304a4569b971c727,39,52),(0xa4694cee602f3736e5e9ddfc,39,58),(0xacda60fb975089432ed1aeef,39,61),(0x66e1fe0da9a5742177bddf43,39,62),(0x1847b62bd58b4ddaa7f470f69,40,49),(0x39971d97f397fa483d9aa05b,40,56),(0x6b0aeecc3fd7547bc9661511,40,61),(0x757ef012594938452275f47f,41,53),(0xe7ec9b9270a7a97905cbd7f5,41,57),(0x119ab9287fa0b9da3c45d5179,41,61),(0x1270edcd4f745d811391b82ce,42,49),(0x53741cac13fefb62004bc845,42,50),(0x200f746e06c328d8de7e27d69,42,58),(0x109d9ad3149f00615ab22015f,42,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t13883 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13883

namespace W113Vega13.C00.N13884
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13884
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13884.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x83ff7c679c3e9274049ded96,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13e022404013302]⟩,⟨2,0x5c38f7ed69e9632ff8be059c,0x1001010121100,[.raw 2 0x1f7775f 25 0x13e02053d053b053a053805340a310a2d0a24081d02131915]⟩,⟨2,0x2987e7a12239a6fe6df4f26a,0x1101100111002,[.raw 2 0x175f57f 10 0x13d013c012f06013a02]⟩,⟨2,0x10feec45599cead852899c5e,0x110101001120,[.raw 2 0x35ddf5f 10 0x13c02013d0136013406]⟩,⟨2,0x18937a7962ddcfe10634b50e,0x110101002110,[.raw 2 0x35ddfd7 6 0x13c02013702]⟩,⟨2,0x4c4f8810e83a6d98c709fc4,0x10101001112,[.raw 2 0x3dddf57 10 0x13c0138013606013d02]⟩,⟨2,0x24a13c61e5530637679a9d1c,0x110101020011,[.raw 2 0x35ddff5 25 0x53d053b053a053805340a310a2d0a24081d02131915013e02]⟩,⟨2,0x2352ee430fe9e03c273d8072,0x1001010110021,[.raw 2 0x1f775fd 10 0x13d0136013406013c02]⟩,⟨2,0x5f60e6213e31cdc4a68d00fe,0x10012000111,[.raw 2 0x3df7fd5 19 0x13a02053b0533053102180213021204110f0f]⟩,⟨2,0x30bb35865041a0a5e96fad5b,0x11021000011,[.raw 2 0x3d7dff5 12 0x13602013e013d013c022408]⟩,⟨2,0x59e89b4318ef40bbd816ed,0x111021000011,[.raw 2 0x357dff5 8 0x13302013e022404]⟩,⟨2,0x12fe68e6c9a88dde029bc3f4,0x11012000011,[.raw 2 0x3d77ff5 12 0x13602013c0137012c020c08]⟩,⟨2,0x30b9eed4dc46c4fcd6dad36e,0x1010010201110,[.raw 2 0x1df7f57 33 0xf3e0a3c233b053a05380f340a320f2d022004160210020e3c190133012f012c06]⟩,⟨2,0x985843ef89cbf762af56ff5,0x10121000011,[.raw 2 0x3dddff5 12 0x136022404013e013d013c06]⟩,⟨2,0x10ccec2b4f206080153c8b13,0x110121000011,[.raw 2 0x35ddff5 8 0x133022404013e02]⟩,⟨2,0x3437034753475e46f5c676b0,0x120101011000,[.raw 2 0x37ddd7f 28 0x13102193d193a193832346432322d032a02291e1d141a3c1601fa17]⟩,⟨2,0x14620f8fe4c4a492cbdba4da,0x1101210001,[.raw 2 0x3f5ddfd 35 0x136012f012c06053e233d323c193b053805340a320a2d0a23041a0210020f020e2d1b]⟩,⟨2,0x278d47651f069641e8d56e68,0x101101210001,[.raw 2 0x375ddfd 33 0x133012f012c060f3e0a3c233b053a05380f340a320f2d022004160210020e3c19]⟩,⟨2,0xbc0e54cebdb9d2d6f6c2a3a,0x1021010101100,[.raw 2 0x1f7775f 29 0x13c0137013206053d053b053a053805340a310a2d0a24081d02131915]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13884.length) := [(0x303af0c223fbd9b854c0b5e2,13,56),(0x8f14a302ea8220b66ab98366,13,59),(0x573417652b90a6e203dde5dc,14,14),(0x23b15ae8df83b6deef7ac6ac,14,25),(0xa610490d55a2424a434c894,14,26),(0xc0c3adbaf61a49dbaf702e7a,14,45),(0x6167f317582c4e51bc2604c6,14,53),(0x189dd5912dbd9d536126451c,14,59),(0x65cb4330312c7909f58d3824,15,59),(0x3bc31d21a3323d385149927c,15,60),(0x12597d70c739c700026aed790,16,34),(0x69c03d09ace1e34d5a9961c,16,48),(0x22ba9bb4fdf48d88b029a324,16,60),(0x35d548f8faec6a74bdae8500,18,18),(0x169d55f23969a4c12d54d5c8,18,29),(0xd0e8eb3441aa63de928ec638,18,49),(0x4b047ceeedf9d964f33b550e,18,61),(0x26cc37aa888ad4e60ec3d138,19,29),(0xc90e5ca22abcf3b214ef2e0,19,46),(0x12b069cfe707490ae1729f00,19,53),(0x37ed3099b8df04dbf2e7e8ca,20,59),(0x68e4963c5da1436b306bdb60,22,59),(0x156a70edce518d870cc4494c,24,24),(0x107220a5ac5c26c06dfe70842,24,44),(0xa2c1ebe26a891a1a6cc47210,24,48),(0x12d49275d702255ef6e05d97a,24,50),(0x19423c28f7077809d401c9c0,24,57),(0x3dc61b44707a4cd6ff3429e,24,58),(0xb17388f5af1d499fe5d879c8,25,47),(0x956d318b2361d7637c711352,25,53),(0xbc2de28855491d7efa0c2094,26,56),(0x5706e47e3371bc21a2f2eb90,26,59),(0xe6d759c10433935395c41ae8,26,61),(0xdc85509ca341b8f0d3b70a,27,44),(0xf13ed8cc6d85c8a77564eb7e,29,44),(0xacf50e834655c153df80f75e,29,46),(0x9e00a2e85f16636eabca4334,29,49),(0x4b75400bb733859ca996e44e,29,56),(0x65e5d8bc9954406167179aee,29,57),(0xcd8211e6909f66a9923493a4,29,59),(0xe7639ef632d5eccb72b1378,30,56),(0x8928a33075db803f4ebfa862,31,48),(0x8cc6fe5f0f4ed0543737d3ca,31,50),(0xcf28163e0056c516254e3c68,32,36),(0x766cf16ec0d3478fbf5aa1c2,32,47),(0x5dc1530fb51a8f30f7cee10,32,49),(0x606aa73f197e625f735810d2,33,49),(0x42d27c517a27dc747f6fd27c,33,56),(0xd0dd95c65f28e49e1393507a,33,59),(0x2fef09cfc01fb0dd9a5a3b46,33,60),(0x3563ef5f0f8c3f57e29b13c,34,38),(0x773d9edca562db0ad006062,34,39),(0x112175f7ecf65eca564f6c78,36,38),(0xe439cb4d9acb0322446efe6,38,56),(0x1e61f9663a4a3bf8ce22747a,38,59),(0x39f60a7fd578af5086227b7,39,44),(0xe2c3d290c01e68590f1ca7,39,50),(0x22698a2c4b18c80c55edec,39,58),(0x36359001e19876210af0538,40,44),(0x7316bb33e0c49c372cd8fbd,40,56),(0xc98a8024482344252e98877,40,61),(0x5a4cd9487efd367d4f23664,41,56),(0x7a9f7141821090fbfcce951,42,44),(0x6cdf588aca2c419f28ecf07,42,53),(0x10dd4b02081f9e97f69f9932,42,57),(0x11a2dd166621a13542655bbf,42,60),(0xac0bcf9fa07a2b47cbaccc33,43,53),(0x123d8f21761b566d55e2f725,44,48),(0x17123025aad10d358931a7f88,46,52),(0xc7ce1f3c04628cb9b6267596,46,57),(0x49fa7d35376a3cd12d9edcc4,49,56),(0x181e70bd98f72330cbfa78b90,52,52),(0x46583c5db10368c940077119,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t13884 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13884

namespace W113Vega13.C00.N13885
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13885
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13885.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,15969,0x1100102111100,[.raw 2 0x17df55f 10 0x12c020c020306013602]⟩,⟨2,0x57d85,0x1101102111000,[.raw 2 0x175f57f 19 0x53b0533053102180213021204110f0f013a02]⟩,⟨2,8091,0x1120100111100,[.raw 2 0x17df55f 23 0x53805340f320f2e1e2206210211020f140b1e13013602]⟩,⟨2,15040,0x1001010120001,[.raw 2 0x1f777fd 23 0x13c02053505340a31052d04210418020e0a0b0a010f13]⟩,⟨2,0x1df16,0x110101021110,[.raw 2 0x35ddf57 23 0x53505340a31052d04210418020e0a0b0a010f13013c02]⟩,⟨2,0x52e78,0x11012000011,[.raw 2 0x3d77ff5 10 0x13602012c020c020306]⟩,⟨2,46383,0x120101010011,[.raw 2 0x37dddf5 25 0x53c053b053805340a310f2d0a24081d021319130132020304]⟩,⟨2,12644,0x120101011000,[.raw 2 0x37ddd7f 26 0x13102193c1938323464324b2d032a02291e1d141a3c1601fa15]⟩,⟨2,2819,0x120101011001,[.raw 2 0x37ddd7d 12 0x13801330131060132020104]⟩,⟨2,77020,0x1021010101100,[.raw 2 0x1f7775f 25 0x132020304053c053b053805340a310f2d0a24081d02131913]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13885.length) := [(1180,0,0),(2795,0,1),(2714,0,2),(2308,0,3),(2316,0,4),(2132,0,5),(2261,0,6),(2377,0,7),(2206,0,8),(2153,0,9),(2360,0,10),(2981,0,11),(2438,0,12),(847,1,1),(1005,1,2),(2893,1,3),(2639,1,4),(2711,1,5),(2312,1,6),(2290,1,7),(2321,1,8),(2788,1,9),(1857,1,10),(2030,1,11),(3105,1,12),(734,2,2),(2848,2,3),(2541,2,4),(2649,2,5),(2348,2,6),(1957,2,7),(2034,2,8),(2745,2,9),(2398,2,10),(1483,2,11),(3408,2,12),(1050,3,3),(2543,3,4),(1804,3,5),(2009,3,6),(2763,3,7),(2338,3,8),(1941,3,9),(2584,3,10),(2623,3,11),(1968,3,12),(0x17243e,3,52),(910,4,4),(2626,4,5),(2854,4,6),(1526,4,7),(2077,4,8),(2500,4,9),(2138,4,10),(3489,4,11),(3041,4,12),(963,5,5),(1854,5,6),(3200,5,7),(2723,5,8),(1934,5,9),(2494,5,10),(1777,5,11),(1008,5,12),(1114,6,6),(2631,6,7),(2366,6,8),(2181,6,9),(2535,6,10),(1436,6,11),(2101,6,12),(932,7,7),(2395,7,8),(2742,7,9),(1857,7,10),(3262,7,11),(2537,7,12),(1310,8,8),(2507,8,9),(2070,8,10),(2355,8,11),(1858,8,12),(1023,9,9),(2449,9,10),(2142,9,11),(1643,9,12),(0x1c5737,9,59),(1234,10,10),(2325,10,11),(3010,10,12),(923,11,11),(2659,11,12),(0x4d3388,11,47),(0x1ed59a,11,48),(0x735a4b,11,49),(0x70b197,11,52),(0x165e4a,11,53),(0x25816f,11,57),(0x60d53,11,59),(0x11c5e6,11,60),(1409,12,12),(0x9d1b1,12,47),(82409,12,57),(23766,14,29),(0xc0a43,14,34),(33783,14,47),(0x81182,14,49),(0xd83c1,14,52),(0x2769a,16,49),(0x79c40,17,34),(0x751e8,17,52),(0x3f8f3,18,49),(54425,24,29),(0x468d7,24,34),(28401,24,36),(69,24,48),(0x78519,24,53),(0x82259,24,56),(73216,24,57),(10132,24,58),(38259,24,60),(0xe3fe6,26,36),(0x40001,26,59),(0x666c2,29,44),(19309,29,49),(0x8646b,29,57),(0xf1c69,29,58),(40095,29,59),(209,29,60),(0x11bcaf,31,34),(0x4b593,31,49),(13088,33,49),(0x36a65d,34,36),(0x65c96,34,44),(72359,34,58),(0x14cbb0,34,59),(0x32a583,36,48),(0x40d111,36,49),(0xd73b1,36,50),(0x2511e3,36,53),(58824,39,60),(0x12c030,44,47),(0x214ee,44,48),(0x249a3,44,53),(0x30ce4,46,53),(0x1d39aa,47,52),(0x172f98,47,57),(0x13193a,47,59),(0x18523e,47,60),(0x215b0,48,48),(0xe9c8e,49,49),(0x1985f4,49,52),(0xe44cd,49,53),(0x1e5b66,49,56),(0x11aee8,49,59),(0x32749,50,52),(0xdd34a,50,57),(0x76e16,50,59),(0x6b494,51,60),(0x1da502,52,53),(0x26635c,52,56),(0x50604,52,57),(0xe1b82,52,59),(0x8cac6,53,59),(94156,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(617,![2,21,-19,-7,12,-2,-17,34,20,-4,-15,-2,-40]),(65,![15,29,-14,-3,40,-38,1,6,-13,-6,-2,6,36]),(0x33fdd,![1,-2,-4,1,1,1,0,0,0,2,-1,-1,1]),(1358,![1,25,4,-18,30,-30,-23,40,11,-18,4,-17,-35]),(62446,![3,-4,3,1,-2,0,-1,1,2,-2,0,-1,-1]),(1596,![20,2,2,20,10,-9,-25,13,-8,-11,4,40,24]),(1749,![16,-30,-40,12,23,2,-11,10,0,9,-6,-33,17])]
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
theorem conclusion : AffineWireTree.Solves t13885 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13885

namespace W113Vega13.C00.N13888
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13888
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13888.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xf2785c5d9d4d11db3ee,0x120101011000,[.raw 2 0x37ddd7f 39 0x1310202c534058a32323002c52f04d82d0b2a092901c82201821d5a1a281901f016280e0a941b]⟩,⟨2,0x8db0b733a28cb353bda,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13a020404013302]⟩,⟨2,0x51d6efb97ebba76f774,0x1001010112001,[.raw 2 0x1f775fd 6 0x13702013902]⟩,⟨2,0x22c7c2467fe48840c10,0x110101002110,[.raw 2 0x35ddfd7 6 0x13902013702]⟩,⟨2,0x50a9ec074bb3cfda84e,0x110102011000,[.raw 2 0x35dfd7f 31 0x13102463a23362335052f052d232c012a0c211a1a0c1902130c121c0e641b]⟩,⟨2,0x910375ba136db6256c,0x1001102111000,[.raw 2 0x1f5f57f 23 0x53a053905350a310a2f052b0419021804111413012d02]⟩,⟨2,0x4d323d151457edacee8,0x1001120111000,[.raw 2 0x1f5f57f 23 0x53a053805370531052f021d0219041802100f13012d02]⟩,⟨2,0x642e85ec216d753d4d0,0x110121000110,[.raw 2 0x35ddfd7 29 0x53a1e380f3405320a300a2e0f2d0f2c1e24061b0218020e2d19013702]⟩,⟨2,0x7b89dc85d381896fdd4,0x1021010100111,[.raw 2 0x1f777d5 39 0x2c534058a32323002c52f04d82d0b2a092901c82201821d5a1a281901f016280e0a941b013102]⟩,⟨2,0x9754f065381137539e,0x110201011000,[.raw 2 0x35fdd7f 29 0x13102463a05360535052f052d052c012a1422181d121a0213080e3219]⟩,⟨2,0x281cfc13fedaf01d1b8,0x1010010201111,[.raw 2 0x1df7f55 14 0x1300223020c060138012f012c06]⟩,⟨2,0x1fb3cdf235dc54e6fda,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x2b982e4f26654e451ce,0x11021000011,[.raw 2 0x3d7dff5 23 0x136020a3a0531052c0a24041a0218020f020d1e0b1413]⟩,⟨2,0x3b52e21dfb3f775abae,0x110012000111,[.raw 2 0x35f7fd5 23 0x12d02053a053905350a310a2f052b0419021804111413]⟩,⟨2,0x64ec4d96fc3107ff076,0x111021000011,[.raw 2 0x357dff5 8 0x13302013a020404]⟩,⟨2,0xbfe14c8df9da55e84e,0x11012000011,[.raw 2 0x3d77ff5 29 0x13602193a1e34232e2d2d142c14230220041a02190c121211020f5f19]⟩,⟨2,0xe86ea948cd3d85e4dae,0x1000210101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0x392213f1080a587de38,0x1001012110001,[.raw 2 0x1f775fd 10 0x137012c012b06013902]⟩,⟨2,0x56f812d6c5b691439cc,0x101101210000,[.raw 2 0x375ddff 14 0x138012f012c0601300223020c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13888.length) := [(0x8828971dd254a69dab8,13,18),(0x3b3e05ba6cb4739d227c,13,35),(0xd075e2493f28e766de8,14,14),(0x106238425720fa9ce04,14,16),(0xa305acf38101869d25c,14,19),(0xb3a23791a7c44a0b4a0,14,22),(0x15dca53da3eb44bdeac,14,25),(0x1e91680888aa848da74,14,26),(0x4dcd179bc8696deb506,14,45),(0xf9a0aa77b3faf425d54,14,51),(0xc8f671a9886560e9e02,14,53),(0x85019150e3e8866e60c,15,57),(0x1dbc20be072b4275308c,15,58),(0x585c5ae246a39d87474,16,26),(0xe069c9c35f3d5ac3b78,16,33),(0xf0545ec09b62f8b2a4c,16,35),(0x355c24c3d9d9d3453e8,16,57),(0x13410f9f5fe84b362b30,17,34),(0xb1896a3f9f4622f3132,17,44),(0x11071ae50adfaa0e6cba,17,52),(0xed25d3333ed0561bf88,17,56),(0x10557de68e52bf00d440,18,29),(0xf0334ea098c4dd62f2c,18,44),(0x11d6e55af8f48b511bb0,18,50),(0x3962d3fec5e52555230,19,26),(0x6685eb2ea905c5f8d02,19,44),(0x1511eb2cd12bda8ee48,21,53),(0x1685a259f68fce7c2b98,21,58),(0x484d2fa48e55464ab0f8,22,34),(0xfeefedac8ec5ef90498,22,58),(0x1a65c7c6f20dd3c664c,24,26),(0xb87469075d3c7111dfc,24,53),(0xdea6cfae5ebceaf6c2a,25,50),(0x1971cff727286c61978,25,52),(0x500d326c98b89d8e6f8,25,53),(0x4b5bdc5dfc85bd4baec,26,29),(0x2319ec17a63f17c085fe,26,47),(0xbbf1a72dd2ada992642,26,52),(0x2341f6e9a6a8ae01764,26,56),(0x8d95d86da5a11a6d91e,26,58),(0x449458c2e310e04c3a6,27,58),(0xa6a1d7efc526e431004,29,31),(0x10813aef47c2370e6a30,29,33),(0x2586ceb8c411f9e4fdc4,29,44),(0x2dca601e890e11be2408,29,53),(0x11a2fb5d1d873b023324,29,58),(0x1012d5a07b033da9f840,31,34),(0xd1ea0210407c3a81a72,31,50),(0x1ae8939b519805d3f45c,33,49),(0x3ada3d10f52c90148a6,33,52),(0x518d45c2e9b12da57b2,34,38),(0x369aab2289275f7ef00,35,39),(0x61880743c5aeaeed1a,35,41),(0x1531dee2bcc01d0553f,38,52),(0x96eb4b6ec265599e5,38,53),(0x241cd0c7e5a57e3dfc9,38,58),(0x1a7767f2517558d7761,39,44),(0x179f7491f598928e0bf,39,45),(0x117dc4ebca872eecc2d,40,47),(0x11221a0a9693fd7b583,41,47),(0x18aabb93d4b9879b18c,41,58),(0x101f89733cd573f804c,42,45),(0x22531edb45bf3a52a34,42,53),(0x3e370aba38ab437f435,42,58),(0x190c085250a073fdeeed,44,44),(0xa9a1b0d89e7b215617f,45,57),(0x57c658bf485a939e4ff,46,46),(0x8967ac54f1fa31f7b42,46,52),(0x15ef1d9186ffba9a6984,47,47),(0x6062782f8ef4140fbfc,48,48),(0x9f843465d18689b5bae,50,53),(0xf3fec8193fcb5f116d6,52,52),(0x1242078ddd737261696f,53,53)]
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
theorem conclusion : AffineWireTree.Solves t13888 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13888

namespace W113Vega13.C00.N13889
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13889
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13889.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3262f,0x1001120111000,[.raw 2 0x1f5f57f 21 0xa38053705310a2f0a240219061802101411012d02]⟩,⟨2,22063,0x1001020111001,[.raw 2 0x1f7f57d 29 0x13702053919380a3405320530052e0f2d0a2c2824041b0418020e2819]⟩,⟨2,72278,0x1001010112001,[.raw 2 0x1f775fd 6 0x13702013902]⟩,⟨2,0x31ab8,0x110101002110,[.raw 2 0x35ddfd7 6 0x13902013702]⟩,⟨2,15320,0x120101011001,[.raw 2 0x37ddd7d 39 0x131012f012d06018738693501d73403db323730192d012a0a223e1d481a201948102c0e04fb1b]⟩,⟨2,70392,0x120101011000,[.raw 2 0x37ddd7f 39 0x1310202c534058a32323002c52f04d82d0b2a092901c82201821d5a1a281901f016280e0a941b]⟩,⟨2,27479,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,41547,0x1010010201111,[.raw 2 0x1df7f55 14 0x1300223020c060138012f012c06]⟩,⟨2,0x2b53e,0x11012000011,[.raw 2 0x3d77ff5 10 0x13602012c020c020306]⟩,⟨2,0x22b2e,0x1020110101100,[.raw 2 0x1fd775f 10 0x1320224020306013a02]⟩,⟨2,21495,0x101101210000,[.raw 2 0x375ddff 14 0x138012f012c0601300223020c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13889.length) := [(8613,0,0),(17398,0,1),(16498,0,2),(16739,0,3),(17199,0,4),(16666,0,5),(16670,0,6),(16841,0,7),(17030,0,8),(17191,0,9),(16737,0,10),(16639,0,11),(16045,0,12),(8589,1,1),(16296,1,2),(16895,1,3),(16463,1,4),(16878,1,5),(16948,1,6),(17001,1,7),(16948,1,8),(16469,1,9),(17189,1,10),(16791,1,11),(16791,1,12),(8646,2,2),(17023,2,3),(16573,2,4),(17083,2,5),(17055,2,6),(16909,2,7),(16732,2,8),(16535,2,9),(17001,2,10),(17127,2,11),(17767,2,12),(0x1d34ea,2,34),(8473,3,3),(16948,3,4),(16869,3,5),(16880,3,6),(16806,3,7),(16780,3,8),(16910,3,9),(16840,3,10),(16972,3,11),(16966,3,12),(0x487445,3,34),(0x403c7,3,46),(0xad5f9,3,50),(7993,4,4),(17156,4,5),(17149,4,6),(17110,4,7),(16872,4,8),(16116,4,9),(17356,4,10),(16926,4,11),(17666,4,12),(8422,5,5),(16779,5,6),(16791,5,7),(16854,5,8),(17122,5,9),(16691,5,10),(16868,5,11),(16745,5,12),(8402,6,6),(16763,6,7),(16858,6,8),(17114,6,9),(16715,6,10),(16898,6,11),(16697,6,12),(8416,7,7),(16873,7,8),(17132,7,9),(16744,7,10),(16810,7,11),(16582,7,12),(8487,8,8),(16939,8,9),(16853,8,10),(16763,8,11),(16599,8,12),(8100,9,9),(17262,9,10),(16876,9,11),(17518,9,12),(8319,10,10),(16846,10,11),(16408,10,12),(8506,11,11),(17116,11,12),(0x3aa8db,11,44),(0xc9f4b,11,50),(0x3fcab,11,52),(0x281c7,11,53),(0xe8575,12,12),(0x3574b,12,34),(0x2d3ac2,12,35),(54020,12,50),(0x310589,12,55),(0x2daa2e,12,57),(0x3ef3b,14,34),(0x1c66d,14,35),(83662,14,52),(0x22c49,14,55),(0x4fc31,17,34),(22962,17,52),(59222,18,50),(0x269d0,23,34),(0x6f36c,24,34),(0x19a02,24,47),(0x21648,24,49),(13846,24,53),(23356,25,49),(7210,25,57),(0x573f9,26,49),(96437,29,47),(99587,29,55),(0x425cf,31,49),(0xdfa65,34,45),(0x2462de,34,48),(0x56b12,34,50),(0x3e74a1,34,55),(0x5891b6,35,36),(0x1bf8aa,35,50),(0xca64a,35,56),(0x17c209,35,57),(0x21be3b,36,36),(0x7244b,36,47),(0x8e60d,36,48),(0xc41bc,36,49),(0x1b51d1,36,50),(0x13f8f1,36,53),(0x2ca5a9,36,57),(59008,44,44),(0x20cadc,44,47),(0x862d9,44,49),(0x13f5c2,44,52),(0xe0938,44,53),(0xb8c50,44,56),(0x64498,44,57),(0x562ea,45,47),(0x20c8b,45,56),(0x228c75,45,57),(0x34f22,46,48),(0x1eca61,47,49),(0x161a4b,47,52),(17609,48,49),(96390,48,53),(0x5ef6d,48,55),(71676,48,56),(0x1334d4,49,49),(0x9dd4e,49,52),(0x92dc9,49,56),(0x9ea6c,50,52),(0x21504,50,53),(8792,50,56),(0x2b235,50,57),(0x55093,52,52),(0x69cef,52,53),(0x17f5bf,52,57),(0xccb88,53,56),(0x25dad,53,57),(0xb3b33,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(430,![17,-17,-18,3,-40,12,13,12,3,-36,22,1,32]),(393,![37,29,-40,-8,-6,-5,-5,5,13,-2,6,-17,-40]),(1892,![2,40,-2,23,4,-8,-4,-9,-24,-9,10,19,14])]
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
theorem conclusion : AffineWireTree.Solves t13889 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13889

namespace W113Vega13.C00.N13890
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13890
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13890.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x5123e,0x1001120111000,[.raw 2 0x1f5f57f 21 0xa38053705310a2f0a240219061802101411012d02]⟩,⟨2,27087,0x1001020110001,[.raw 2 0x1f7f5fd 22 0x139027d387d341931192d01270426641f0a18029311]⟩,⟨2,81467,0x1001010120001,[.raw 2 0x1f777fd 21 0x1390223382334053101261a2102200218020e4611]⟩,⟨2,62712,0x120101011001,[.raw 2 0x37ddd7d 36 0x13102000405397d38643501c83403b8323230192d012a3a1d441a1c194410280e04ce1b]⟩,⟨2,55903,0x110101021000,[.raw 2 0x35ddf7f 33 0x1310201af39053801aa345032552d502c032a221d201b01801a040e1c0d039a19]⟩,⟨2,19369,0x110101021110,[.raw 2 0x35ddf57 21 0x23382334053101261a2102200218020e4611013902]⟩,⟨2,45332,0x110121001110,[.raw 2 0x35ddf57 22 0x7d387d341931192d01270426641f0a18029311013902]⟩,⟨2,0x1e02f,0x101101210000,[.raw 2 0x375ddff 14 0x138012f012c0601300223020c06]⟩,⟨2,31389,0x1010010201111,[.raw 2 0x1df7f55 14 0x1300223020c060138012f012c06]⟩,⟨2,0x25e3c,0x11012000011,[.raw 2 0x3d77ff5 10 0x13602012c020c020306]⟩,⟨2,39991,0x1010210001111,[.raw 2 0x1df7f55 12 0x130020c040138012f012c06]⟩,⟨2,26277,0x10210001111,[.raw 2 0x3df7f55 12 0x130020138012f012c020c08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13890.length) := [(10472,0,0),(20920,0,1),(20795,0,2),(20880,0,3),(20934,0,4),(20811,0,5),(20942,0,6),(20603,0,7),(20587,0,8),(20782,0,9),(20876,0,10),(21032,0,11),(21138,0,12),(0x2672e,0,56),(10462,1,1),(20822,1,2),(20829,1,3),(20952,1,4),(20798,1,5),(20992,1,6),(20550,1,7),(20577,1,8),(20808,1,9),(20880,1,10),(21084,1,11),(21135,1,12),(10360,2,2),(20969,2,3),(20707,2,4),(20816,2,5),(20620,2,6),(21116,2,7),(21024,2,8),(20689,2,9),(20940,2,10),(20554,2,11),(20527,2,12),(10341,3,3),(20964,3,4),(20819,3,5),(21047,3,6),(20449,3,7),(20649,3,8),(20978,3,9),(20719,3,10),(21143,3,11),(21122,3,12),(0x5c3ebe,3,34),(0x2137d3,3,50),(0xe4788,3,57),(10386,4,4),(20826,4,5),(20713,4,6),(20915,4,7),(20715,4,8),(20666,4,9),(20982,4,10),(20734,4,11),(20868,4,12),(10416,5,5),(20824,5,6),(20848,5,7),(20868,5,8),(20849,5,9),(20790,5,10),(20804,5,11),(20777,5,12),(10292,6,6),(21090,6,7),(20793,6,8),(20560,6,9),(21102,6,10),(20572,6,11),(20745,6,12),(23098,6,56),(10302,7,7),(21014,7,8),(21237,7,9),(20414,7,10),(21058,7,11),(20783,7,12),(10613,8,8),(21065,8,9),(20591,8,10),(20677,8,11),(20441,8,12),(0x61c6a,8,49),(10348,9,9),(20896,9,10),(20482,9,11),(20484,9,12),(0x55002,9,57),(10394,10,10),(21212,10,11),(21191,10,12),(10296,11,11),(20839,11,12),(0x33aa7,11,44),(0x26f79,11,57),(10569,12,12),(0x3a3b6,12,26),(0x4959c4,12,35),(0x20e82f,12,48),(0xec4ec,12,56),(0x368f8,14,53),(52647,14,55),(38463,14,56),(0x5c589,14,57),(0x37979,15,52),(47209,16,29),(0x21e11,16,49),(0x8f376,17,49),(0x5641b,17,52),(25923,17,56),(0x2a256,17,57),(0x4759a,18,49),(0x18780,18,52),(86658,18,56),(58396,19,52),(0x2c7d2,20,52),(40533,23,52),(0x229f3,24,34),(0x5c17f,24,49),(0x2fa35,24,52),(0x54cd7,24,53),(0xa28ff,24,57),(0x38cbf,26,52),(75258,26,57),(0x1d8d1,28,52),(13515,29,35),(0x7001c,29,49),(0x539d7,29,52),(0x6c5b9,29,53),(0x91d0a,29,55),(0x210a4,32,49),(26565,33,56),(0x1353f9,34,36),(0x17a4cf,34,44),(0x8b65e,34,45),(0xf0c4e,34,48),(0x6af9e,34,50),(0x737d5,34,54),(0x15f63b,35,50),(0x1235d1,35,56),(0xba284,36,44),(0xa6412,36,47),(0x126005,36,49),(0x8be34,36,50),(0xc8ba7,36,53),(42983,43,53),(0x32a01,44,44),(0x160197,44,47),(0x98b04,44,53),(0xf6e2e,44,56),(0x199b62,45,47),(0x2e22a,45,56),(0x316da,46,48),(0x326f8,46,49),(21938,46,53),(0x196eda,47,49),(0x206d2,47,50),(0x1cd780,47,52),(0x3a19cf,47,57),(10538,49,49),(0x27179,52,52),(0x266cd,53,53),(0x16f9ab,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(72262,![2,2,-1,1,1,0,1,-2,-4,-2,2,2,4]),(196,![25,24,-15,15,10,-4,5,-21,-40,-19,23,17,40]),(1764,![10,14,-29,30,-15,-1,-32,40,3,-32,31,-37,-21])]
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
theorem conclusion : AffineWireTree.Solves t13890 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13890

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve13890 : AffineWireTree.Solves t13890 goal := N13890.conclusion
theorem solve13889 : AffineWireTree.Solves t13889 goal := N13889.conclusion
theorem solve13888 : AffineWireTree.Solves t13888 goal := N13888.conclusion
theorem solve13887 : AffineWireTree.Solves t13887 goal := AffineWireTree.combine t13887 l13887 goal solve13888 solve13889
theorem solve13886 : AffineWireTree.Solves t13886 goal := AffineWireTree.combine t13886 l13886 goal solve13887 solve13890
theorem solve13885 : AffineWireTree.Solves t13885 goal := N13885.conclusion
theorem solve13884 : AffineWireTree.Solves t13884 goal := N13884.conclusion
theorem solve13883 : AffineWireTree.Solves t13883 goal := N13883.conclusion
theorem solve13882 : AffineWireTree.Solves t13882 goal := AffineWireTree.combine t13882 l13882 goal solve13883 solve13884
theorem solve13881 : AffineWireTree.Solves t13881 goal := N13881.conclusion
theorem solve13880 : AffineWireTree.Solves t13880 goal := N13880.conclusion
theorem solve13879 : AffineWireTree.Solves t13879 goal := AffineWireTree.combine t13879 l13879 goal solve13880 solve13881
theorem solve13878 : AffineWireTree.Solves t13878 goal := AffineWireTree.combine t13878 l13878 goal solve13879 solve13882
theorem solve13877 : AffineWireTree.Solves t13877 goal := AffineWireTree.combine t13877 l13877 goal solve13878 solve13885
theorem solve13876 : AffineWireTree.Solves t13876 goal := N13876.conclusion
theorem solve13875 : AffineWireTree.Solves t13875 goal := N13875.conclusion
theorem solve13874 : AffineWireTree.Solves t13874 goal := AffineWireTree.combine t13874 l13874 goal solve13875 solve13876
theorem solve13873 : AffineWireTree.Solves t13873 goal := N13873.conclusion
theorem solve13872 : AffineWireTree.Solves t13872 goal := N13872.conclusion
theorem solve13871 : AffineWireTree.Solves t13871 goal := AffineWireTree.combine t13871 l13871 goal solve13872 solve13873
theorem solve13870 : AffineWireTree.Solves t13870 goal := AffineWireTree.combine t13870 l13870 goal solve13871 solve13874
theorem solve13869 : AffineWireTree.Solves t13869 goal := N13869.conclusion
theorem solve13868 : AffineWireTree.Solves t13868 goal := AffineWireTree.combine t13868 l13868 goal solve13869 solve13870
theorem solve13867 : AffineWireTree.Solves t13867 goal := N13867.conclusion
theorem solve13866 : AffineWireTree.Solves t13866 goal := AffineWireTree.combine t13866 l13866 goal solve13867 solve13868
theorem solve13865 : AffineWireTree.Solves t13865 goal := AffineWireTree.combine t13865 l13865 goal solve13866 solve13877
theorem solve13864 : AffineWireTree.Solves t13864 goal := N13864.conclusion
theorem solve13863 : AffineWireTree.Solves t13863 goal := AffineWireTree.combine t13863 l13863 goal solve13864 solve13865
theorem solve13862 : AffineWireTree.Solves t13862 goal := N13862.conclusion
theorem solve13861 : AffineWireTree.Solves t13861 goal := AffineWireTree.combine t13861 l13861 goal solve13862 solve13863
theorem solve13860 : AffineWireTree.Solves t13860 goal := AffineWireTree.combine t13860 l13860 goal solve13861 solve13886
theorem solve13859 : AffineWireTree.Solves t13859 goal := N13859.conclusion
theorem solve13858 : AffineWireTree.Solves t13858 goal := AffineWireTree.combine t13858 l13858 goal solve13859 solve13860
theorem solve13857 : AffineWireTree.Solves t13857 goal := N13857.conclusion
theorem solve13856 : AffineWireTree.Solves t13856 goal := N13856.conclusion
theorem solve13855 : AffineWireTree.Solves t13855 goal := N13855.conclusion
theorem solve13854 : AffineWireTree.Solves t13854 goal := AffineWireTree.combine t13854 l13854 goal solve13855 solve13856
theorem solve13853 : AffineWireTree.Solves t13853 goal := N13853.conclusion
theorem solve13852 : AffineWireTree.Solves t13852 goal := AffineWireTree.combine t13852 l13852 goal solve13853 solve13854
theorem solve13851 : AffineWireTree.Solves t13851 goal := AffineWireTree.combine t13851 l13851 goal solve13852 solve13857
theorem solve13850 : AffineWireTree.Solves t13850 goal := AffineWireTree.combine t13850 l13850 goal solve13851 solve13858
theorem solve13849 : AffineWireTree.Solves t13849 goal := N13849.conclusion
theorem solve13848 : AffineWireTree.Solves t13848 goal := N13848.conclusion
theorem solve13847 : AffineWireTree.Solves t13847 goal := AffineWireTree.combine t13847 l13847 goal solve13848 solve13849
theorem solve13846 : AffineWireTree.Solves t13846 goal := N13846.conclusion
theorem solve13845 : AffineWireTree.Solves t13845 goal := AffineWireTree.combine t13845 l13845 goal solve13846 solve13847
theorem solve13844 : AffineWireTree.Solves t13844 goal := N13844.conclusion
theorem solve13843 : AffineWireTree.Solves t13843 goal := N13843.conclusion
theorem solve13842 : AffineWireTree.Solves t13842 goal := N13842.conclusion
theorem solve13841 : AffineWireTree.Solves t13841 goal := AffineWireTree.combine t13841 l13841 goal solve13842 solve13843
theorem solve13840 : AffineWireTree.Solves t13840 goal := AffineWireTree.combine t13840 l13840 goal solve13841 solve13844
theorem solve13839 : AffineWireTree.Solves t13839 goal := N13839.conclusion
theorem solve13838 : AffineWireTree.Solves t13838 goal := AffineWireTree.combine t13838 l13838 goal solve13839 solve13840
theorem solve13837 : AffineWireTree.Solves t13837 goal := AffineWireTree.combine t13837 l13837 goal solve13838 solve13845
theorem solve13836 : AffineWireTree.Solves t13836 goal := N13836.conclusion
theorem solve13835 : AffineWireTree.Solves t13835 goal := N13835.conclusion
theorem solve13834 : AffineWireTree.Solves t13834 goal := AffineWireTree.combine t13834 l13834 goal solve13835 solve13836
theorem solve13833 : AffineWireTree.Solves t13833 goal := N13833.conclusion
theorem solve13832 : AffineWireTree.Solves t13832 goal := AffineWireTree.combine t13832 l13832 goal solve13833 solve13834
theorem solve13831 : AffineWireTree.Solves t13831 goal := N13831.conclusion
theorem solve13830 : AffineWireTree.Solves t13830 goal := AffineWireTree.combine t13830 l13830 goal solve13831 solve13832
theorem solve13829 : AffineWireTree.Solves t13829 goal := AffineWireTree.combine t13829 l13829 goal solve13830 solve13837
theorem solve13828 : AffineWireTree.Solves t13828 goal := N13828.conclusion
theorem solve13827 : AffineWireTree.Solves t13827 goal := N13827.conclusion
theorem solve13826 : AffineWireTree.Solves t13826 goal := N13826.conclusion
theorem solve13825 : AffineWireTree.Solves t13825 goal := AffineWireTree.combine t13825 l13825 goal solve13826 solve13827
theorem solve13824 : AffineWireTree.Solves t13824 goal := AffineWireTree.combine t13824 l13824 goal solve13825 solve13828
theorem solve13823 : AffineWireTree.Solves t13823 goal := N13823.conclusion
theorem solve13822 : AffineWireTree.Solves t13822 goal := N13822.conclusion
theorem solve13821 : AffineWireTree.Solves t13821 goal := AffineWireTree.combine t13821 l13821 goal solve13822 solve13823
theorem solve13820 : AffineWireTree.Solves t13820 goal := N13820.conclusion
theorem solve13819 : AffineWireTree.Solves t13819 goal := N13819.conclusion
theorem solve13818 : AffineWireTree.Solves t13818 goal := AffineWireTree.combine t13818 l13818 goal solve13819 solve13820
theorem solve13817 : AffineWireTree.Solves t13817 goal := N13817.conclusion
theorem solve13816 : AffineWireTree.Solves t13816 goal := AffineWireTree.combine t13816 l13816 goal solve13817 solve13818
theorem solve13815 : AffineWireTree.Solves t13815 goal := AffineWireTree.combine t13815 l13815 goal solve13816 solve13821
theorem solve13814 : AffineWireTree.Solves t13814 goal := AffineWireTree.combine t13814 l13814 goal solve13815 solve13824
theorem solve13813 : AffineWireTree.Solves t13813 goal := N13813.conclusion
theorem solve13812 : AffineWireTree.Solves t13812 goal := N13812.conclusion
theorem solve13811 : AffineWireTree.Solves t13811 goal := AffineWireTree.combine t13811 l13811 goal solve13812 solve13813
theorem solve13810 : AffineWireTree.Solves t13810 goal := N13810.conclusion
theorem solve13809 : AffineWireTree.Solves t13809 goal := AffineWireTree.combine t13809 l13809 goal solve13810 solve13811
theorem solve13808 : AffineWireTree.Solves t13808 goal := N13808.conclusion
theorem solve13807 : AffineWireTree.Solves t13807 goal := AffineWireTree.combine t13807 l13807 goal solve13808 solve13809
theorem solve13806 : AffineWireTree.Solves t13806 goal := AffineWireTree.combine t13806 l13806 goal solve13807 solve13814
theorem solve13805 : AffineWireTree.Solves t13805 goal := AffineWireTree.combine t13805 l13805 goal solve13806 solve13829
theorem solve13804 : AffineWireTree.Solves t13804 goal := N13804.conclusion
theorem solve13803 : AffineWireTree.Solves t13803 goal := N13803.conclusion
theorem solve13802 : AffineWireTree.Solves t13802 goal := N13802.conclusion
theorem solve13801 : AffineWireTree.Solves t13801 goal := AffineWireTree.combine t13801 l13801 goal solve13802 solve13803
theorem solve13800 : AffineWireTree.Solves t13800 goal := AffineWireTree.combine t13800 l13800 goal solve13801 solve13804
theorem solve13799 : AffineWireTree.Solves t13799 goal := N13799.conclusion
theorem solve13798 : AffineWireTree.Solves t13798 goal := N13798.conclusion
theorem solve13797 : AffineWireTree.Solves t13797 goal := AffineWireTree.combine t13797 l13797 goal solve13798 solve13799
theorem solve13796 : AffineWireTree.Solves t13796 goal := N13796.conclusion
theorem solve13795 : AffineWireTree.Solves t13795 goal := AffineWireTree.combine t13795 l13795 goal solve13796 solve13797
theorem solve13794 : AffineWireTree.Solves t13794 goal := AffineWireTree.combine t13794 l13794 goal solve13795 solve13800
theorem solve13793 : AffineWireTree.Solves t13793 goal := AffineWireTree.combine t13793 l13793 goal solve13794 solve13805
theorem solve13792 : AffineWireTree.Solves t13792 goal := AffineWireTree.combine t13792 l13792 goal solve13793 solve13850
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
    have v13701 : Valid t13701 x := by
      refine push_valid 38 t12107 ⟨negLinear l12107, true⟩ x v12107 ?_
      change 0 < evalLinear (negLinear l12107) x
      rw [evalLinear_neg, e12107]
      exact neg_pos.mpr (hneg 4775 (by decide))
    have e13701 : evalLinear l13701 x = signedMass w 2395 := eval_mask w 2395 l13701 (by decide +kernel)
    have v13775 : Valid t13775 x := by
      refine push_valid 38 t13701 ⟨negLinear l13701, true⟩ x v13701 ?_
      change 0 < evalLinear (negLinear l13701) x
      rw [evalLinear_neg, e13701]
      exact neg_pos.mpr (hneg 2395 (by decide))
    have e13775 : evalLinear l13775 x = signedMass w 4412 := eval_mask w 4412 l13775 (by decide +kernel)
    have v13791 : Valid t13791 x := by
      refine push_valid 38 t13775 ⟨negLinear l13775, true⟩ x v13775 ?_
      change 0 < evalLinear (negLinear l13775) x
      rw [evalLinear_neg, e13775]
      exact neg_pos.mpr (hneg 4412 (by decide))
    have e13791 : evalLinear l13791 x = signedMass w 4414 := eval_mask w 4414 l13791 (by decide +kernel)
    have v13792 : Valid t13792 x := by
      refine push_valid 38 t13791 ⟨l13791, false⟩ x v13791 ?_
      change 0 ≤ evalLinear l13791 x
      rw [e13791]
      exact hpos 4414 (by decide)
    exact solve13792 x (fun j => hw.nonneg _) (weights_mass w hw) v13792
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1.H2 := W113Vega13.PhysicalCase.solution
