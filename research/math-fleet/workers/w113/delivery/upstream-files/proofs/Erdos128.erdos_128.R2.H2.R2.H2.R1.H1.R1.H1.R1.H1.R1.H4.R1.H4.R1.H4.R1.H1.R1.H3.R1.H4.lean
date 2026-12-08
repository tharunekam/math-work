import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
def t15748 := AffineClosure.negative t12104 l12104
def l15748 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t15749 := AffineClosure.positive t15748 l15748
def l15749 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t15750 := AffineClosure.positive t15749 l15749
def l15750 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t16282 := AffineClosure.negative t15750 l15750
def l16282 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,-1,-1]
def t16283 := AffineClosure.positive t16282 l16282
def l16283 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t16829 := AffineClosure.negative t16283 l16283
def l16829 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,-1]
def t16967 := AffineClosure.negative t16829 l16829
def l16967 : Linear 13 := ![-1,-1,-1,-1,-1,1,1,-1,1,-1,1,1,-1]
def t16968 := AffineClosure.positive t16967 l16967
def l16968 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t16969 := AffineClosure.positive t16968 l16968
def l16969 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t16970 := AffineClosure.positive t16969 l16969
def l16970 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t16971 := AffineClosure.positive t16970 l16970
def l16971 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t16972 := AffineClosure.positive t16971 l16971
def t16973 := AffineClosure.negative t16971 l16971
def l16973 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t16974 := AffineClosure.positive t16973 l16973
def t16975 := AffineClosure.negative t16973 l16973
def t16976 := AffineClosure.negative t16970 l16970
def l16976 : Linear 13 := ![1,1,-1,1,-1,-1,1,-1,-1,1,1,1,-1]
def t16977 := AffineClosure.positive t16976 l16976
def t16978 := AffineClosure.negative t16976 l16976
def l16978 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t16979 := AffineClosure.positive t16978 l16978
def t16980 := AffineClosure.negative t16978 l16978
def t16981 := AffineClosure.negative t16969 l16969
def l16981 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,-1]
def t16982 := AffineClosure.positive t16981 l16981
def l16982 : Linear 13 := ![-1,-1,1,-1,-1,-1,1,-1,1,-1,1,1,1]
def t16983 := AffineClosure.positive t16982 l16982
def t16984 := AffineClosure.negative t16982 l16982
def t16985 := AffineClosure.negative t16981 l16981
def l16985 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,-1,-1]
def t16986 := AffineClosure.positive t16985 l16985
def t16987 := AffineClosure.negative t16985 l16985
def t16988 := AffineClosure.negative t16968 l16968
def l16988 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t16989 := AffineClosure.positive t16988 l16988
def l16989 : Linear 13 := ![-1,1,1,1,-1,1,-1,-1,1,1,-1,-1,1]
def t16990 := AffineClosure.positive t16989 l16989
def l16990 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t16991 := AffineClosure.positive t16990 l16990
def l16991 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t16992 := AffineClosure.positive t16991 l16991
def t16993 := AffineClosure.negative t16991 l16991
def t16994 := AffineClosure.negative t16990 l16990
def t16995 := AffineClosure.negative t16989 l16989
def l16995 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t16996 := AffineClosure.positive t16995 l16995
def t16997 := AffineClosure.negative t16995 l16995
def t16998 := AffineClosure.negative t16988 l16988
def l16998 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t16999 := AffineClosure.positive t16998 l16998
def t17000 := AffineClosure.negative t16998 l16998
def l17000 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t17001 := AffineClosure.positive t17000 l17000
def l17001 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,-1]
def t17002 := AffineClosure.positive t17001 l17001
def l17002 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t17003 := AffineClosure.positive t17002 l17002
def l17003 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t17004 := AffineClosure.positive t17003 l17003
def t17005 := AffineClosure.negative t17003 l17003
def l17005 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t17006 := AffineClosure.positive t17005 l17005
def t17007 := AffineClosure.negative t17005 l17005
def t17008 := AffineClosure.negative t17002 l17002
def l17008 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t17009 := AffineClosure.positive t17008 l17008
def t17010 := AffineClosure.negative t17008 l17008
def t17011 := AffineClosure.negative t17001 l17001
def l17011 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t17012 := AffineClosure.positive t17011 l17011
def t17013 := AffineClosure.negative t17011 l17011
def t17014 := AffineClosure.negative t17000 l17000
def l17014 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t17015 := AffineClosure.positive t17014 l17014
def t17016 := AffineClosure.negative t17014 l17014
def t17017 := AffineClosure.negative t16967 l16967
def l17017 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t17018 := AffineClosure.positive t17017 l17017
def l17018 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t17019 := AffineClosure.positive t17018 l17018
def l17019 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t17020 := AffineClosure.positive t17019 l17019
def l17020 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t17021 := AffineClosure.positive t17020 l17020
def l17021 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t17022 := AffineClosure.positive t17021 l17021
def t17023 := AffineClosure.negative t17021 l17021
def l17023 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,1,-1]
def t17024 := AffineClosure.positive t17023 l17023
def t17025 := AffineClosure.negative t17023 l17023
def t17026 := AffineClosure.negative t17020 l17020
def t17027 := AffineClosure.negative t17019 l17019
def l17027 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t17028 := AffineClosure.positive t17027 l17027
def t17029 := AffineClosure.negative t17027 l17027
def t17030 := AffineClosure.negative t17018 l17018
def l17030 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t17031 := AffineClosure.positive t17030 l17030
def l17031 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,1,-1]
def t17032 := AffineClosure.positive t17031 l17031
def t17033 := AffineClosure.negative t17031 l17031
def t17034 := AffineClosure.negative t17030 l17030
def l17034 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t17035 := AffineClosure.positive t17034 l17034
def l17035 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t17036 := AffineClosure.positive t17035 l17035
def t17037 := AffineClosure.negative t17035 l17035
def t17038 := AffineClosure.negative t17034 l17034
def l17038 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t17039 := AffineClosure.positive t17038 l17038
def t17040 := AffineClosure.negative t17038 l17038
def t17041 := AffineClosure.negative t17017 l17017
def l17041 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t17042 := AffineClosure.positive t17041 l17041
def l17042 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t17043 := AffineClosure.positive t17042 l17042
def l17043 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t17044 := AffineClosure.positive t17043 l17043
def t17045 := AffineClosure.negative t17043 l17043
def t17046 := AffineClosure.negative t17042 l17042
def l17046 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t17047 := AffineClosure.positive t17046 l17046
def t17048 := AffineClosure.negative t17046 l17046
def t17049 := AffineClosure.negative t17041 l17041
def l17049 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t17050 := AffineClosure.positive t17049 l17049
def l17050 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,1,-1,-1,1]
def t17051 := AffineClosure.positive t17050 l17050
def l17051 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t17052 := AffineClosure.positive t17051 l17051
def t17053 := AffineClosure.negative t17051 l17051
def t17054 := AffineClosure.negative t17050 l17050
def t17055 := AffineClosure.negative t17049 l17049
end W113Vega13.C00

namespace W113Vega13.C00.N16972
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16972
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16972.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x9afe128df7c,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13902012b020b04]⟩,⟨2,0xdf2314a292c,0x2100100111100,[.raw 2 0x37df55f 6 0x13802012b02]⟩,⟨2,0x9aa07ea60,0x1000100121100,[.raw 2 0x1fdf75f 10 0x139020132020b020706]⟩,⟨2,0x187a9db542b0,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13902012d020904]⟩,⟨2,0x164630fd685a,0x1000110121100,[.raw 2 0x1fd775f 10 0x1390207040132020b04]⟩,⟨2,0x1de3936e7598,0x1020110101100,[.raw 2 0x1fd775f 10 0x1340207040132020b04]⟩,⟨2,0xb0f3b978454,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x9f0a28204e0,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013902]⟩,⟨2,0xc486f50d786,0x111011020011,[.raw 2 0x3575ff5 10 0x132020b020706013902]⟩,⟨2,0x281edc43736,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013902]⟩,⟨2,0xa7c9eb6ba94,0x110011001211,[.raw 2 0x35f5f75 12 0x12d02030401390131013006]⟩,⟨2,0x12e1d803c6e,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x1390131012b06012d020304]⟩,⟨2,0x14bf0f8f6dec,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1390131012b020308012d02]⟩,⟨2,0xeef9f31305c,0x111001020011,[.raw 2 0x357dff5 10 0x132020b040139020704]⟩,⟨2,0x31d508f398,0x110012001111,[.raw 2 0x35f7f55 12 0x12d02030401390131012b06]⟩,⟨2,0x5fc4e647e00,0x1010210001111,[.raw 2 0x1df7f55 10 0x1300224020306013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16972.length) := [(0x5714b2f6bc9c,3,20),(0x5522609d38ac,3,23),(0x210ab9123fb0,3,27),(0x802e6f19f28,3,29),(0x1d5f898ddfab4,3,33),(0x1b908318c652,3,38),(0x94364c3ae6,3,39),(0x64007f97d98,3,40),(0x2223f549836a,3,41),(0x1581d6772010,3,42),(0x47a7827b976c,7,34),(0xf279a56f75fe,11,55),(0x6375dc95c4c,14,14),(0x2296008abd68,14,43),(0x8fd2aa51cfcc,15,36),(0xa5d7acbb830,16,34),(0x6c6b5126a27c,16,35),(0x482b2909b2c,16,45),(0xa77e613c8d4,16,47),(0x129d4471bb16,16,55),(0x477501382c38,18,35),(0x181efe55172c,18,51),(0x31a0f199d86a,18,54),(0x30f3977bc134,18,55),(0x11384e072262,19,46),(0x3a6efef13ce8,22,51),(0x396a1961b86,23,46),(0xe0e87a9e45a,23,53),(0x110e24f07e24,24,25),(0x10007b362208,24,35),(0x1432e30bae26,24,43),(0x88001cb61594,24,46),(0x10ecb06c3fc4,24,50),(0x2d1a499dc25a,24,53),(0x12f20241cab0,24,55),(0x561fff0a945a,24,57),(0x2a33fd6cfb32,26,51),(0x38bebe3f9eee,27,53),(0x1e959e67e5b0,28,46),(0x411ef95aa88,28,53),(0x1ce8d8a2269c,29,29),(0x21a297458c78,29,46),(0x427d6dddb1d4,29,50),(0x13d5cb2165e2,29,53),(0x41d5e3487ba,29,54),(0x3f1446b0d468,30,36),(0x2819d58766b4,30,46),(0xd9626b52b8c,30,53),(0x19b60dc755ba,31,46),(0x18338f9b99cc,32,36),(0x926da466eaa,32,46),(0x12723b118770,32,53),(0x77964a2fc846,33,46),(0x1b8a1afd4b7e,33,53),(0x1234ca01ee068,34,34),(0x425a2a3b0fb0c,35,43),(0x397ececad2c2,35,48),(0xa375a65b5b02,36,45),(0x157138c9620e2,36,47),(0x21acb15059766,36,50),(0xa3522aebee4,39,57),(0x798d05b0099,40,57),(0x25f519fc3b7,41,46),(0x17acd81dbf4,41,53),(0x7f422fe7fef,42,46),(0x3ea0e9e63f75,43,54),(0x9264caabbe01,44,53),(0x47dbea623799,45,48),(0x9cec635b3109,46,57),(0x4cfbc5deb2f1,47,51),(0xc4b6467894e5,48,55),(0x2605dd952be,49,50),(0xda2ea83bd885,50,51),(0x10f4092426255,51,56),(0x963e1b32131b,54,54),(0x10051646cb306,56,56)]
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
theorem conclusion : AffineWireTree.Solves t16972 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16972

namespace W113Vega13.C00.N16974
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16974
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16974.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xeee9d37852f70078422,0x211011000011,[.raw 2 0x3d75ff5 6 0x13902013802]⟩,⟨2,0x2333ca4b5b46a3a72f4e,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013802]⟩,⟨2,0x586887c04abd26d13666,0x2100100111100,[.raw 2 0x37df55f 6 0x13802012b02]⟩,⟨2,0x75052947c75784edd83c,0x1100100111200,[.raw 2 0x17df57f 23 0x138020a390a3705340a32052e021f04180211020e1413]⟩,⟨2,0x159a327b9a2fa2b5c964c,0x110201000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,0x1eaf8b59a1dc9c4c14f0,0x11211000011,[.raw 2 0x3d75ff5 19 0xf3a0a39053705320618021702140f0f013802]⟩,⟨2,0x83ab7835e64462830432,0x110101010002,[.raw 2 0x35dddff 12 0x12f020138012e012b020308]⟩,⟨2,0xfc55cd172bf617f9932,0x110101011002,[.raw 2 0x35ddd7f 12 0x12f0203040138012e012b06]⟩,⟨2,0xba54f145c42463ecc0a,0x121011000011,[.raw 2 0x3775ff5 19 0x1390205380f340a32022102190218040f140f]⟩,⟨2,0xcef09298e17120e9d0a,0x11011020011,[.raw 2 0x3d75ff5 8 0x132020704013802]⟩,⟨2,0x27f5cde7a69096a90bb4,0x1120110100100,[.raw 2 0x17d77df 14 0x138013501300207080132020304]⟩,⟨2,0x374c1c02bfe503a5413c,0x1001210110100,[.raw 2 0x1f775df 29 0x538053605351e30052f052e192c012902191c18020d4117013a020304]⟩,⟨2,0xbe929cb634086475766,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013a02]⟩,⟨2,0x1ddff42c56d2d2e3fd48,0x21001010011,[.raw 2 0x3f7ddf5 10 0x132020134020b020706]⟩,⟨2,0x1af9f7497e8b7b84200a,0x21001011011,[.raw 2 0x3f7dd75 14 0x132020304013801350130020708]⟩,⟨2,0x40ffd5da239d7b5d1802,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x1bc7a338d20c2ddb7ac6,0x101102110000,[.raw 2 0x375f5ff 12 0x1310201380137012b020308]⟩,⟨2,0xb0d977e8af00089dcce,0x110101210000,[.raw 2 0x35dddff 14 0x1350204040138012e012b020308]⟩,⟨2,0x3308a40f8cae7bc70f64,0x1001010101112,[.raw 2 0x1f77757 12 0x138012e012b020308012f02]⟩,⟨2,0x6f815af70960b1caf70,0x10012000111,[.raw 2 0x3df7fd5 8 0x137020133020904]⟩,⟨2,0x16f6978795a81391f202,0x10011001211,[.raw 2 0x3df5f75 12 0x13702030401380131013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16974.length) := [(0x1a6fa48d33fafe15ebac0,3,33),(0x94d30145f9afcfaf25f8,3,38),(0x3658d89b7f752d3098,3,39),(0x2ab51358d316ff50f5a,3,41),(0x65eac1b4cea1b5744ec,13,23),(0xace2a7369c010dbfd60,13,24),(0x98134810a041215b31da,13,51),(0x449693367c87af1c260c,14,14),(0x182834500f7c3086f260,14,51),(0x777048d6dee47245b4a,14,55),(0x64200ba0607b6a597d26,15,47),(0x94e7256a174583747d4a,15,51),(0x17f5854934430743e9b4,17,17),(0x2b40b2b7d836d1cec38e,17,46),(0xaa1fc2f32dbd76e0897c,17,54),(0x2c74885b0da9f025705c,17,56),(0xfd3ced78a5d7392eb5d8,18,35),(0xb25463f1d92bbca26584,18,50),(0xb2016221239d8af6cc0a,20,53),(0xf29a98de60e3a2ac3438,21,35),(0xf38c374751dcbb27acfc,21,51),(0xba5496517e3246c5452,21,53),(0x144dface3e293f3ef3a60,22,35),(0x22f41e5bb72affde62d8a,22,55),(0xe2723c18855b0c9e25a0,23,35),(0x699a474613af5cc8e1f4,23,50),(0x6dbab30943b4a951a780,23,53),(0x38153cd67dde886c15a6,24,38),(0x131d2a789d449f0665cf2,24,49),(0x274532f7e5ce5171cd2d6,24,53),(0x32f4ff26a240f22e5d92,24,57),(0x64fc8fbdd727ffca710c,25,47),(0x1b9bce554edd70511c5ac,25,50),(0x2308cc90ac9531333226,25,52),(0x12b8b068a3eb75929396,25,53),(0x23751df384d6e2ed152ae,29,57),(0x137a667dcfb118e758082,29,58),(0x478056590221ccd073e,30,56),(0x50dfd49181f270cbd204,31,45),(0xfd390c165c46bc36e59e,31,57),(0x6622bd61694b131d050,32,55),(0x31cca26f3c1396861db10,32,58),(0xef85536601ec5728df4c,33,35),(0xbaeef0d4ded7cf1e2d32,33,51),(0xb1df80df003f894c3d3e,33,53),(0x9fb55062455cedb8438,33,57),(0x1e7336ccfcfbdde09b72a,33,58),(0x3327409c2ac6e1735202,35,39),(0x1f48e19604ae7d26a1ce,35,42),(0x1b7eb0cbfaa08b77046,39,46),(0x15cac34dff645ec34773,39,48),(0x157d7f6dc4c2da4a6ea9,39,50),(0xfaec160c40bd25e03e4,39,55),(0x31c0911d052e26240d4,40,50),(0xa26e00c3d801d1088bf,40,55),(0x12cb39573d8d96c1cd55,41,53),(0x305dd61a7a0fbe752ee,41,58),(0x17e955c128af9f061b72,42,53),(0x17ca17be85452d32663,42,54),(0x28a93024aa8f2d7e6d54,42,55),(0x1cfd2782ce61462dea553,43,43),(0xdcfaee02bb541b30b86e,44,44),(0x79a4f587a7230d7b0444,44,54),(0x235b7827f39f218ed8d4,44,56),(0x2e42eb28d3103ec3df38,46,46),(0x81e20bc6a0dacfcd4642,46,54),(0x591e6de6a7abbb0a0985,52,52),(0x8b538f573fed23762f67,52,53),(0x1253197a7f2add4e31109,52,55),(0x50228d26849dcda628f7,53,55)]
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
theorem conclusion : AffineWireTree.Solves t16974 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16974

namespace W113Vega13.C00.N16975
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16975
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16975.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x1942a6f48ada3eb28890,0x110101020011,[.raw 2 0x35ddff5 8 0x12f020104013a02]⟩,⟨2,0x88b7b09393ffbeb59326,0x1000110121100,[.raw 2 0x1fd775f 10 0x13a0224040132020b04]⟩,⟨2,0x1106029a1169133a29b8,0x1100100121100,[.raw 2 0x17df75f 8 0x138020132020704]⟩,⟨2,0x1f3b5903269cfbf7d20e,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802013902]⟩,⟨2,0x6f06f7b274ad06e0b9ca,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13a022404013902]⟩,⟨2,0x25ac4f85578833e788f4,0x110101001210,[.raw 2 0x35ddf77 16 0x136020304013a0138012f012e012b0a]⟩,⟨2,0xc1f53f8fb3aba8de6630,0x110102000110,[.raw 2 0x35dffd7 16 0x13602013a0133012f012e012b02030c]⟩,⟨2,0x5660bd9493891c485516,0x120101010001,[.raw 2 0x37dddfd 29 0x12f02193a053419320a30052e052b01270a230a2202160a101e033219]⟩,⟨2,0xf18c1fd1b5d77f7e936,0x120101011001,[.raw 2 0x37ddd7d 14 0x12f020304013a01350130020108]⟩,⟨2,0x7c68e93d3a083f4e874c,0x110101020001,[.raw 2 0x35ddffd 8 0x12f02013a020104]⟩,⟨2,0x1657f1b87ca9b4915e54,0x1020110100100,[.raw 2 0x1fd77df 16 0x13a013501300224080132020b020306]⟩,⟨2,0x598fe8b6f11c1da423b6,0x1020110101100,[.raw 2 0x1fd775f 10 0x1340207040132020b04]⟩,⟨2,0x10341d3f9148e70ba1a6,0x110101010002,[.raw 2 0x35dddff 12 0x12f020138012e012b020308]⟩,⟨2,0x9fffc2f5e4abaa7a6ec,0x110100200110,[.raw 2 0x35dffd7 18 0x136022204013a0133012f012e012b02030c]⟩,⟨2,0x8e213225230e7451a12,0x110101010200,[.raw 2 0x35dddff 16 0x13a0136012f060138012e012b020308]⟩,⟨2,0x77836b1fa448d2f5d362,0x110121000011,[.raw 2 0x35ddff5 8 0x139022404013a02]⟩,⟨2,0xd1cfdb60dec34d1cf5e,0x11011020011,[.raw 2 0x3d75ff5 8 0x132020704013802]⟩,⟨2,0x15f03b6c5e43674e1340,0x11011200011,[.raw 2 0x3d75ff5 29 0xf390a3719351e32192e0128081e0a190217081604140a034619013802]⟩,⟨2,0x39818279ec2d0a7e0286,0x121011001011,[.raw 2 0x3775f75 18 0x139020304013a013801350132013002240c]⟩,⟨2,0x9241dd01d442d5632d8,0x101102110000,[.raw 2 0x375f5ff 12 0x1310201380137012b020308]⟩,⟨2,0x361d730fe854773f6cc4,0x101102111000,[.raw 2 0x375f57f 12 0x13102030401380137012b06]⟩,⟨2,0x27fe0d12d111a65c8810,0x101101210000,[.raw 2 0x375ddff 12 0x13102013002240223020308]⟩,⟨2,0x4120567768df23460f82,0x1001010110201,[.raw 2 0x1f775fd 16 0x13a0138012f012e012b0a0136020304]⟩,⟨2,0x38c6bb48448c84dedeba,0x1001010121110,[.raw 2 0x1f77757 8 0x13a020104012f02]⟩,⟨2,0x1b12574f0c299873a448,0x1021010101110,[.raw 2 0x1f77757 29 0x193a053419320a30052e052b01270a230a2202160a101e033219012f02]⟩,⟨2,0x4b802bd4ea9e4ffe34c4,0x10012000111,[.raw 2 0x3df7fd5 8 0x137020133020904]⟩,⟨2,0xfcb73e7b9bd5c97633c,0x1001010101211,[.raw 2 0x1f77775 16 0x138012e012b020308013a0136012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16975.length) := [(0x2a4449412da5dfe37a22,3,38),(0x4751fd38c1cc2607d7a8,3,39),(0x8559db31791b934230c0,3,40),(0x2241ba0ec40a321e4a6e,3,41),(0x1a6a14b31e2ea1da7ecd8,11,31),(0xa1047c758ffabefc5d84,13,18),(0xb70e796c0075803467ae,13,43),(0x78898fe62caeeeaebac2,13,51),(0x93b5f828b397464ff8ac,13,57),(0x941fa4e5b2f6fb2450dc,14,16),(0x6705feb646fc32100e40,14,43),(0x3aa43b4418c894841c0e,15,52),(0x1eb2c13cb8c5ef9cfd7e4,16,35),(0x1a589fdae49ccc5fd7c4,16,52),(0x1ff2471fd5418a158744a,16,55),(0x1935665f67d2727be2176,16,56),(0xfdbf67d6c839b9c66fe4,16,58),(0x1a165e6c2564ffc470bf4,18,35),(0xfe5e6960fea78ecb492a,18,50),(0x15dc4888e51e48b6d8a7a,18,54),(0xbe5c069079efe8ccbf88,19,35),(0x2389e6c612781b60bca6,19,51),(0xfb231c5eee142f0557f0,19,56),(0x151ea08618e6fe3c90026,19,58),(0x8ed16f1fa50aede47e9c,20,46),(0x2f6867df40f86ed83ee4,20,53),(0x34fe696f0e3221a07194,21,46),(0x1edc33e682637b254261c,23,53),(0x86925dd9aca874b18b00,24,24),(0x3e4a9eccccbdcfc12480,24,46),(0x176030476384acfcf8ac,25,25),(0xd10ea95f0cec72ee8802,25,43),(0x3c656d7c1303650dd87c,26,46),(0xf451e9e8ae820eeb9cf6,27,53),(0x3ae8a97359e19d0a262,28,53),(0x3a695163256ea9c03eca,29,47),(0x1279472ac2656195f2a1e,29,50),(0x3900fc25f03ec814bc90,29,51),(0x2069f69a8602c9e5dc46c,29,53),(0x676fb6160b00e974949a,31,57),(0x6302991e87cd0d57737f4,32,36),(0x23d8a7d12352032bd840,33,56),(0x2f5038c1e30c01527096,34,40),(0x1dde01c763ed3fde31a40,35,43),(0x136085745999680d124a,36,38),(0x41f2938e7a098c564a18e,36,58),(0x1fca3a469b0f5e42fcfd,38,46),(0x222d6d4c3ebc14de9e1f,38,52),(0xcb5808611cd290bfdfc,38,53),(0x664976333aee190b261,39,43),(0x12ea559f47c48a43fc59,39,46),(0x1995468a21be9ba3a850,39,53),(0x1551d21d82e057935da3,39,54),(0xc582a5d06437a712d9d,40,47),(0xf0aec8bd4705195970a,40,52),(0xf1f9566e00cc5ec8993,42,52),(0x139fc8aeb4b86299c23ab,43,58),(0x2d0348e1efd648c6bf5a6,45,48),(0x1313c1a5bacb68a0b1b76,46,46),(0x10b1d996dd1350fa59628,47,47),(0x2a7cb0beefe981d34b902,48,55),(0xd0109b6ae65a1ca7d83b,50,57),(0xb17d61407a5bccdb7fef,52,52),(0x5867c422aa96e9d77f33d,54,54),(0x28111540c17a7138b2fb,55,57)]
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
theorem conclusion : AffineWireTree.Solves t16975 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16975

namespace W113Vega13.C00.N16977
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16977
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16977.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x76aad52801d4d7f3a,0x11012000011,[.raw 2 0x3d77ff5 23 0x1380205340f33052d052c0221021a02180211020e1413]⟩,⟨2,0x5de1b0d96816a83f4,0x120101010001,[.raw 2 0x37dddfd 29 0x12f02143905370a3605340a3205300a2b2823021a10180a10020d2319]⟩,⟨2,0x80297e81e6e8b1318,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0xd692a33ab3b92ba76,0x110201001011,[.raw 2 0x35fdf75 33 0x13902240405360a352d30052f052e282c01290a240a2202192a180213060d5f1b]⟩,⟨2,0x3a814a40e8d5ae8c8,0x110201010001,[.raw 2 0x35fddfd 25 0x12f020a39053605330a2e052b0a24081802100a0c0a010f15]⟩,⟨2,0x190d7d4d9cfd55072,0x1020110101100,[.raw 2 0x1fd775f 10 0x1340207040132020b04]⟩,⟨2,0xc7f84289072880c56,0x21011000011,[.raw 2 0x3f75ff5 23 0x1380205360f3405330a32052f041a0218040f280b1413]⟩,⟨2,0x5bec9b38ab94c3a18,0x1120110101100,[.raw 2 0x17d775f 10 0x134020b020706013202]⟩,⟨2,0x2b5ba01b374ccf0f0,0x1002110110100,[.raw 2 0x1fd75df 31 0x5360a352d30052f052e282c01290a240a2202192a180213060d5f1b013902]⟩,⟨2,0x222e83543a76e7b4c,0x121001010011,[.raw 2 0x377ddf5 10 0x132020b040134020704]⟩,⟨2,0x3b953e69dacfbaa10,0x1020100111100,[.raw 2 0x1fdf55f 23 0x5360f3405330a32052f041a0218040f14110138020b04]⟩,⟨2,0x334ba4e799898e8ee,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x896cc1706f85db02,0x21001010011,[.raw 2 0x3f7ddf5 10 0x132020134020b020706]⟩,⟨2,0x3a079d8da25644088,0x1001102111000,[.raw 2 0x1f5f57f 23 0x5390538053605340a3305320219061802120f13012d02]⟩,⟨2,0x133f3fb5c6a2bc78e,0x1001210101110,[.raw 2 0x1f77757 25 0xa39053605330a2e052b0a24081802100a0c0a010f15012f02]⟩,⟨2,0x2c350a9a4c73c7166,0x110101211000,[.raw 2 0x35ddd7f 12 0x1350204020306012e020c04]⟩,⟨2,0x25c9f16d3cec7efe6,0x10012000111,[.raw 2 0x3df7fd5 21 0x1370205390a3305310218021402120211020d1411]⟩,⟨2,0x6e55ff545dce5c4b0,0x110012000111,[.raw 2 0x35f7fd5 23 0x12d0205390538053605340a3305320219061802120f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16977.length) := [(0x4888dbbd40065bde10,11,26),(0x38cec2fbca55f74d0,13,18),(0x9ec02da116738234,13,31),(0x15a6025289227772e6,13,51),(0xb7b569bc29b388ee4,13,57),(0x1283189c4e1602808,14,14),(0x81650cdda4474c22c,14,35),(0x6487c2820b5db858a,14,52),(0xb08e175dd2f31a4c6,14,55),(0x29f25dc6c4ee6852d8,15,36),(0xa471882d7d75b6ecc,15,45),(0x118fd31620be3ccb2,15,46),(0x4f8f097f6839de710,16,16),(0x29764a6cac1485428,16,45),(0xfe9a41daf12f137d2,16,52),(0x1381f911297503bf72,16,55),(0x1e8353217627723b58,17,54),(0x45f1df13e67d4cb8bc,18,35),(0x4e84a0d626082bbec,18,50),(0xa4cc8c8527b3f2194,19,50),(0x19d0c1b9e6a8d8b220,19,51),(0x1dd42a6f2500fb288,19,57),(0xd0dfda3bf1b68d602,20,46),(0x1a1cd6dfc44116dee,23,47),(0x976331838451291a,23,54),(0xc31aab1d7664dc3fc,24,24),(0x36b0fa60a34187cea,24,49),(0x16493d31eefce3e14e,24,53),(0x5cda4cd42a539d74e,24,56),(0xba32c0108108e3b88,24,57),(0xa07b6acf93732a58c,25,34),(0x6710e330797884f94,25,47),(0x4b713a845e296868e,25,53),(0x11be7c6389d4dd1432,25,54),(0x73906a981ee2bfe54,26,26),(0x3b19c8d7d349b10f0,26,35),(0x1a8556c3e61138f5c0,26,45),(0x2a29666386c9e2c490,26,51),(0x16fb9da237d6911cec,27,54),(0x89525f9840ee7d02,29,47),(0x35fad5fcfe1438b24,29,49),(0x25ba782b29484d5414,29,51),(0xa917dbc5d0426aca,29,54),(0xaeea0b8ff6ef793a4,29,56),(0x10b859046a009a9f30,29,57),(0x1031b9d40601916c8,30,46),(0x6c0cc3a3e5b8d726b0,31,34),(0xd17a3dddab89d9354,31,35),(0x1e6b9353dbd64ce9b0,31,47),(0x11b275f7d588513f8a,31,54),(0x116d15f7e5ba9b80a8,31,57),(0x2ece1e344e449c7124,32,36),(0x47398e3a026a34d54,32,46),(0xe089f3be74e6b926c,33,47),(0x105573dd9a9599f642,33,51),(0x8a52fbbfef275120c,33,54),(0xa9b8b6cd5b059aed8,33,57),(0x927c80facfdc49dd56,35,52),(0x923ddc802f695f1aca,36,50),(0x18f57ba4bde7807,38,46),(0x1f1406aaae285eb9,39,54),(0xd9d079f2ea037328,39,57),(0xf4a39bc84ed3d7b2,41,46),(0x56fd6f401da20b9f,42,53),(0x1d4b04f700f7995dde,44,44),(0x874dd1b7663267394,45,45),(0x4863f5f87122ab6ee9,46,50),(0x18078dd51b7e26cbec,47,47),(0x42629ed3394a6d728f,48,55),(0x464d628cb6fff175,50,51),(0xad5b7dd25714180262,51,52),(0x15343ee2d2956a4672,52,52),(0x11d6f1d2d5dcb5112,52,53),(0x1e3ab34d5a72edc968,56,56)]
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
theorem conclusion : AffineWireTree.Solves t16977 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16977

namespace W113Vega13.C00.N16979
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16979
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16979.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x17f104ba13262c0a0e4,0x11012000011,[.raw 2 0x3d77ff5 19 0x13802053905340f330a2d0221021a0611190f]⟩,⟨2,0x307e6578166132e5656,0x111021000011,[.raw 2 0x357dff5 10 0x138020b040139020304]⟩,⟨2,0xac2538af5bb0127d994,0x110201000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,0x54fb5c1e109ce67b430,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1390203040138020b04]⟩,⟨2,0x6f398eefecafc3416f,0x1100120110100,[.raw 2 0x17df5df 10 0x139020b040138020304]⟩,⟨2,0x15fea161bbcddcad375,0x1100120111100,[.raw 2 0x17df55f 10 0x139020b020306013802]⟩,⟨2,0x1eb46d85758de5a2f3c,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0xd8864f3cbd7270262c,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x1f9ff5bb966e88836c,0x1120110100100,[.raw 2 0x17d77df 19 0x139013501340130040b0207020d0132020304]⟩,⟨2,0x11e7e4da24d8103cb78,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x78f31fcddebd69cfd9,0x1001210110100,[.raw 2 0x1f775df 25 0x3c390a312330192e012901260a1d18180a117813013a020304]⟩,⟨2,0x41b63e540ad3df0285,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013a02]⟩,⟨2,0xa332445f5ae9726449,0x101102110000,[.raw 2 0x375f5ff 10 0x131020137020c020306]⟩,⟨2,0xcb8dfc85451b9fe41,0x101102111000,[.raw 2 0x375f57f 10 0x1310203040137020c04]⟩,⟨2,0x17eaaf0c801e7483182,0x121001010011,[.raw 2 0x377ddf5 10 0x132020b040134020704]⟩,⟨2,0xce7bd9e6e077aac290,0x11001020011,[.raw 2 0x3d7dff5 10 0x132020139020b020306]⟩,⟨2,0x2ba48c9b5d4177e7e30,0x110101210000,[.raw 2 0x35dddff 12 0x135020404012e020c020306]⟩,⟨2,0x213f469d3a4b53aceca,0x10012000111,[.raw 2 0x3df7fd5 8 0x137020133020904]⟩,⟨2,0x180a1adb1a78b75d0e9,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0x26e49536efda91735b1,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x4855cbc2f2efec4a6e,0x102101111000,[.raw 2 0x37dd57f 8 0x131020304013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16979.length) := [(0x50c7f80fd205b2b39e,3,38),(0x1288b689696c771ff40,3,39),(0x23c3448ba8d2481bbd0,3,40),(0xc29cc3f2bfc170fd6,11,41),(0x30f1eed554ad6db858,13,18),(0x88588b8d6712afdc424,13,51),(0x2c43f4fe7729143591c,14,14),(0x92efd5f7c2ae63d228,14,25),(0x84d272e95c4109de76,14,43),(0x920285f6e25e65bd3a0,14,56),(0x9fcc3819345bfee534,15,15),(0xc7cfef87f919332edb0,15,51),(0xd96fc2238b054c56e4e,16,45),(0x3f7d2d97162c2f6d1ee,16,47),(0x81c5b941fc839ac0910,16,52),(0xcc52f41451d481a4e6e,17,51),(0x3cddc6a0ced634dd79c,17,54),(0x76f79b514721ed75ab0,18,35),(0x4465388b28f79b1d7bc,19,35),(0x10856bf559d1f2128a8,19,54),(0x9b1340cf0fcdc30f226,22,51),(0x6a61f4d23136e180778,22,55),(0x361505e8caaeaa103e4,23,35),(0x1247ba49b2202dc6022,23,50),(0x4590d6496a9fbb13b4e,23,53),(0x15e9e3d66944122d144,23,54),(0xd63f00cf3e4b38431f0,24,24),(0x7d3bcfe55fbb4f61fa,24,38),(0xd513c30064506baef2,24,47),(0x16f24dc68010dd928372,24,53),(0x8430eab76e142a3e61c,24,54),(0x576c02aba12acffc4e2,25,50),(0x344e764edf6e1414876,25,52),(0x1d97c2dbfb403896ef4,26,26),(0x159ca32d064a788ab7e,26,51),(0x2f201dd07a593a6c7e6,27,53),(0x4fc783ddc27f4be817e,27,54),(0x22119477f9912e7f578,28,55),(0x2918b3968ca3f210c3a,28,58),(0x118ce74712e56d312d24,29,51),(0xcf29aff4c023a2be59a,29,58),(0x2db1fe9def3137ea6e,30,47),(0x21048ac1ab94cdc9a66,30,52),(0x6f52cf6d975ff53dae,30,54),(0x4bfa7c4d63ad6aa80bc,31,45),(0x44d56b0e8a6ea939f4,32,51),(0x143bffa23bc9e3a6196,32,52),(0x250ace38a5d007b5a8c,32,54),(0x42313607ca893b5ea34,32,58),(0x5e6a89859f31711470c,33,51),(0xb0064a3c8796e56e686,33,58),(0x106ee4b3ab8871b7f04,35,39),(0x37b50775897b0f98c86,35,42),(0x51e21dd5afaff6b96,38,53),(0x85e2005653e00c4fcb,39,50),(0x61d8e72f2dd1f431e,39,54),(0x53e11cb79c38658560,39,55),(0x7bf7455aae9e9d2b47,40,47),(0xa768012d6c413e953f,40,56),(0x65960157ef5ef3ba7e,41,47),(0xac6cb68ba4c2f9f77a,42,54),(0x3c15b3c991659c42abf,46,46),(0x3ed51100dac763e6426,46,54),(0xf55e52a8de8ebb81ca4,47,57),(0x3c30ff15ce28187b44,49,49),(0x500c7e00145ad65945f,50,51),(0x748f996bcba1e1b763a,52,52),(0x732698242194badc0f7,52,55),(0x3ca21866b09d222d23,52,57),(0x3bf986fbaec239c3d86,53,56),(0x2326baa1f3c72d09013,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t16979 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16979

namespace W113Vega13.C00.N16980
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16980
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16980.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x265085d8af20ec82ab4,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1390203040138020b04]⟩,⟨2,0xc3f33fbbf7aa413ace,0x110101020011,[.raw 2 0x35ddff5 8 0x12f020104013a02]⟩,⟨2,0x39b9afb224106215980,0x110101020001,[.raw 2 0x35ddffd 8 0x12f02013a020104]⟩,⟨2,0xde0053a0129c1512de,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x15e084ea827485c635a,0x1000110121100,[.raw 2 0x1fd775f 10 0x1390203040132020b04]⟩,⟨2,0x6465f2ce259f130d9e,0x120101011001,[.raw 2 0x37ddd7d 14 0x12f020304013a01350130020108]⟩,⟨2,0x22ae7a7f315c163a62a,0x1020110101100,[.raw 2 0x1fd775f 10 0x1340207040132020b04]⟩,⟨2,0x3521bd0875cba9a0140,0x110102000110,[.raw 2 0x35dffd7 12 0x13602013a01380133020008]⟩,⟨2,0xb51ca32381678ab15a,0x110101001210,[.raw 2 0x35ddf77 14 0x136020304013a012f012e020c08]⟩,⟨2,0x7de5b08e5e703d8702,0x1120110101100,[.raw 2 0x17d775f 10 0x134020b020706013202]⟩,⟨2,0x1be17d13f0672a4168,0x1001010121110,[.raw 2 0x1f77757 8 0x13a020104012f02]⟩,⟨2,0x6b4b9eaada8de02318,0x110101010200,[.raw 2 0x35dddff 14 0x13a0136012f06012e020c020306]⟩,⟨2,0x649dd0df470cbd9f60,0x10121000011,[.raw 2 0x3dddff5 10 0x138022404013a020b04]⟩,⟨2,0x27fe868381ba3a72de0,0x110121000011,[.raw 2 0x35ddff5 10 0x1380224020b06013a02]⟩,⟨2,0x15aa425f945a31d0eee,0x11012000011,[.raw 2 0x3d77ff5 19 0x13802053905340f330a2d0221021a0611190f]⟩,⟨2,0x5c1c7ce52ef8bf6f62,0x1100102111100,[.raw 2 0x17df55f 19 0x53905340f330a2d0221021a0611190f013802]⟩,⟨2,0x35b542f2ab06650350,0x101102110000,[.raw 2 0x375f5ff 10 0x131020137020c020306]⟩,⟨2,0xa542049b3131bbaaa4,0x101102111000,[.raw 2 0x375f57f 10 0x1310203040137020c04]⟩,⟨2,0x2095ff59fe402587e06,0x101101210000,[.raw 2 0x375ddff 12 0x13102013002240223020308]⟩,⟨2,0x72ad9d2970484bc364,0x21011001011,[.raw 2 0x3f75f75 14 0x138020304013901340132040b08]⟩,⟨2,0x1ccd3969a56759e4b4e,0x1001010110201,[.raw 2 0x1f775fd 14 0x13a012f012e020c080136020304]⟩,⟨2,0x19aa3083d383daa9ae,0x1120100110100,[.raw 2 0x17df5df 14 0x13901340132040b080138020304]⟩,⟨2,0x12915f8521ea06e72ac,0x10012000111,[.raw 2 0x3df7fd5 8 0x137020133020904]⟩,⟨2,0x13a17e2c33ed0908c2,0x1001010101211,[.raw 2 0x1f77775 14 0x12e020c020306013a0136012f06]⟩,⟨2,0xc8ce4c0607960b70c2,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x1138d12539253526952,0x1021010101110,[.raw 2 0x1f77757 29 0x143a0538053414320a3001270a230a22021a0216081014032d19012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16980.length) := [(0x11d8b9f56b8e9f8414c,3,33),(0x14b16606f5157f57584,3,38),(0x15a82c4f59fd3b7d500,3,40),(0xda1c148eaa99e6f5590,11,31),(0x2b28d8643333a19af18,13,18),(0xd31c3f015d84126490,13,36),(0x2cb0597d142d2f0ad2e,13,43),(0x18b4573442853fade0c,14,16),(0x319b0191d234509928a,14,56),(0x289702cbf0aec8e304,15,18),(0x41ef4bd19847b120de8,15,36),(0x3957cd490d34f084c68,15,52),(0x10c57d3f3c58679347c,16,18),(0xd5efac3cf6d6fe8c048,16,35),(0x6b2feaa19d145311a68,16,45),(0x818501bb35b835c378,16,51),(0x1c6d29f672aab24d8d6,16,52),(0x344d957caacfdf8fc8a,16,55),(0x658f86cb67e9ef6d9ec,16,58),(0xd5d5c5ddb46df32e62,17,54),(0x1139e32c4c59b2aa7230,18,35),(0x3c64ab4e807c4ddca2a,18,50),(0x7f7257a07203e4dbc88,18,54),(0x2a18a25125c967a157c,19,35),(0x4e5700757e72b8299b8,19,51),(0x9f6efa4532eba8638de,19,58),(0xeba727f97212f52614,20,46),(0x877f2ebcfea01faebe,20,53),(0x239cf6794869a39f756,23,53),(0x2271a24a724a6a4d2a4,24,24),(0x164bc6e9f9b492ede92,24,46),(0x5243f9e696c43a188ec,24,52),(0x5ac6299d841885481b6,24,53),(0x60d1a21e784402d7c6,25,48),(0x4ec64b9b6d7f0e1dd02,26,48),(0x870c1a74702d3b05fdc,27,53),(0x15351da7f2b2602175e,28,53),(0x252b8e023600239238a,29,44),(0x4dbd13a9e8aa8dbf8b8,29,47),(0x17e2fed6473a09832d4,29,51),(0x321f91fe0f21c9a1ad2,29,53),(0x25b09996a334757f32,29,55),(0x8ce0acb44790cdd77c,31,35),(0xf696c4087434b7a3ba,31,53),(0x1c447401bc443dd93398,32,36),(0x392a92af14d15d8294,33,51),(0x3c94e9e3042123fb31a,35,48),(0x2d04e1d87cf1eab7d,38,46),(0x1f02e9ebfca22c5bf5,38,56),(0x87b960fd43bad95736,39,46),(0xd683c8788be309e722,39,51),(0x45faf8229048886a98,39,52),(0x7f9bef6f19d24537c,39,53),(0x1a445864c2a0bee75d,39,56),(0x7d0b6fc43373f0eca0,40,47),(0x46bcc3e7238143ed56,40,52),(0x23adeabe2f15b3bffc,40,53),(0x55e8c86e73354267ac,42,52),(0x1aac86c1eace3306dfa5,45,48),(0x249dfafbc4ed8596c99,46,46),(0x390b55560bece371338,46,50),(0x131512be3074f3103524,46,58),(0x9917e21d54b028560df,52,52),(0xd9cdddba5695533c1bb,53,56),(0x261dbc299ed2997ba29e,54,54),(0xd15d40e61a89a30bf89,56,56)]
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
theorem conclusion : AffineWireTree.Solves t16980 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16980

namespace W113Vega13.C00.N16983
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16983
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16983.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x10d066002f1e0,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x44b4ac5c27c4,0x110201010001,[.raw 2 0x35fddfd 27 0x12f0205390a380a370a3605330a2e052b0a24041a041802100f17]⟩,⟨2,0x6115799748f4,0x1020110101100,[.raw 2 0x1fd775f 10 0x1340207040132020b04]⟩,⟨2,0x10d68684ce5c,0x120101010001,[.raw 2 0x37dddfd 25 0x12f020a3805370a36053405301423021a04180210020d0f15]⟩,⟨2,0x30b0d705877a,0x1120100110100,[.raw 2 0x17df5df 10 0x1390222020406013802]⟩,⟨2,0x690eccf5816e,0x1102100110100,[.raw 2 0x17df5df 10 0x1370130012c06013802]⟩,⟨2,0x1c0c913a83f6,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x21145f9afee2,0x21011001011,[.raw 2 0x3f75f75 10 0x1380201390222020406]⟩,⟨2,0x83f0f3fd853a,0x110011000211,[.raw 2 0x35f5ff5 25 0x12d020a390a37053405330a320a2e0221021a06180a031415]⟩,⟨2,0xd44a43d3cc6,0x110012000111,[.raw 2 0x35f7fd5 27 0x12d0205390a380537053605340f330a32052e0219061802121417]⟩,⟨2,0x33b0ac89c7c6,0x121001010011,[.raw 2 0x377ddf5 10 0x132020b040134020704]⟩,⟨2,0xffb4c79cb44,0x12001010011,[.raw 2 0x3dfddf5 14 0x1320201390137012e020702030a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16983.length) := [(0x274b85c66374,3,15),(0x227584b4d336c,3,16),(0x106f4cab9311c,3,53),(0x2b4547e655aca,11,55),(0x2e437c569e7d4,12,35),(0x548a82021992,13,46),(0x8d602c2d6a58,13,47),(0x2c35a2e4b91e8,15,36),(0x3aca7581dc07c,15,46),(0x250a11c243780,15,51),(0x42635f44f200,15,55),(0x115611008fb9c,15,57),(0x8c01321cde04,16,35),(0x975993d35b1a,16,52),(0x153d9f3086534,18,45),(0xbe472623cb30,24,36),(0x34f593a5ee58,24,53),(0x20cd9a85dad1e,24,54),(0x10dd4af172784,24,55),(0xdb7b91a944c,25,25),(0xcba9ff30a4ec,25,36),(0x1a522789a7f4,25,50),(0xadbc94c2b218,25,54),(0x1ee84bc1c44,25,57),(0x2a55d005065cc,26,45),(0x1ff4bbd291d32,26,51),(0x6f19d6d14d54,26,53),(0x3821d2785312,29,47),(0x19b7585f6f620,29,54),(0x12ff2e55be92,29,55),(0x2ce942e1b7d4c,31,35),(0x4587a5a244f6,31,45),(0x1b02b7f0b468e,31,47),(0x272649b02a12e,31,54),(0xca3b92f1c852,32,55),(0x5358f281b66a,32,56),(0x181dd76de7f0c,33,45),(0xef54e8d0b830,33,55),(0x2787d6b57be22,35,43),(0xfa0ddce583ec6,35,46),(0x8b18e1cda9f76,35,51),(0x2792a8f904d4c,35,52),(0x4415814e922b0,35,56),(0x13ebf80158bc38,35,57),(0x754d07e0747d4,36,44),(0x2a5b7679e9f8c,36,50),(0xab8c28340386,36,51),(0x97202dcb020c0,36,53),(0x40285acd656b8,36,57),(0x526a9669f5c00,44,46),(0x1f58367e343b0,44,51),(0x702ab29deb4ed,44,55),(0x252c38bfb920,45,51),(0x107c17248cf33,45,57),(0x39c4e472b077,46,49),(0x883862875c4b3,46,50),(0x25adb15ecfe12,46,54),(0x2ce7ddc532165,47,47),(0x2ceb2835b1a29,47,49),(0x12809de96b7f,47,51),(0x8f25c7d3f9ce,47,54),(0x8f75c466f89a,47,57),(0x17a537e25cfa4,48,53),(0x2a93b9eee2c2d,49,54),(0x91909aeaafbac,50,51),(0x261f2b0f66afb,50,55),(0x2faea0f29a23d,50,56),(0x1b3bb550186d5,50,57),(0x1b536cfe55bca,51,51),(0x9e2871679aed,51,57),(0x4ebc581b68aa,52,52),(0x12ba20b5ec64c,52,53),(0x222f46c54b2a,52,56),(0x52d31a6107bc9,53,56),(0x11b7a5600c97b,54,54),(0x1b25773e6bd3c,54,55),(0x4d54be2fca811,54,57),(0x1c2faf687786d,55,55),(0x2d9a5824d50e,56,56),(0x266b64ffb0c5c,57,57)]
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
theorem conclusion : AffineWireTree.Solves t16983 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16983

namespace W113Vega13.C00.N16984
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16984
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16984.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2c2becb917acc5a2c,0x110101000120,[.raw 2 0x35ddfdf 8 0x136020139020c04]⟩,⟨2,0xc2e68a8aa5a251ac,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x7d52b95c92487100,0x110201010001,[.raw 2 0x35fddfd 25 0x12f020f380a370f3605330f2e0a24021a061802101e0c1415]⟩,⟨2,0xfc99cd5516b83be4,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x771301674dd67610,0x1020110101100,[.raw 2 0x1fd775f 10 0x1340207040132020b04]⟩,⟨2,0x4835c8514b4aea1c,0x1001010111021,[.raw 2 0x1f7757d 8 0x139020c04013602]⟩,⟨2,0x16ea32adef2e3228,0x1001210101110,[.raw 2 0x1f77757 25 0xf380a370f3605330f2e0a24021a061802101e0c1415012f02]⟩,⟨2,0x8cb69be5b5ab4c1c,0x12011001011,[.raw 2 0x3df5f75 10 0x1380201370130012c06]⟩,⟨2,0xa30f6650504044b4,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xa116cfb0334d100c,0x210011000111,[.raw 2 0x3df5fd5 6 0x12d02013702]⟩,⟨2,0x269a777253222734,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x51ee0cf4f66ae404,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13702012d02]⟩,⟨2,0x3a8c4aa5fa7eee1c,0x1102100111000,[.raw 2 0x17df57f 29 0x13702143805360a341432052f0f2e0f2d0a2c052b021f0a18080e2d19]⟩,⟨2,0xac3adce213abad40,0x121001010011,[.raw 2 0x377ddf5 10 0x132020b040134020704]⟩,⟨2,0x4438b0e0efb3eb0,0x21001010011,[.raw 2 0x3f7ddf5 10 0x132020134020b020706]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16984.length) := [(0xb612e61f1a2e40530,3,15),(0x1358d9088613b4e60,3,32),(0x12f2a31f890268c10,3,33),(0x190490fcf9f0b348,13,18),(0x3ef8d7af0045e3af4,13,43),(0x31110ef8d28a26024,13,51),(0x7b8b39ced1a09084,13,56),(0x1da68e8eeb176d8c4,14,48),(0x289b79a08cffc9e18,14,55),(0xde4b688547d3ec94,14,57),(0x33026abe0c9eaa40,15,31),(0x16c9d4c28f5b0fd18,15,45),(0x3e51003f243f2f8a0,15,46),(0x3fcbdd257f5452a8,15,47),(0x48935d5b09b8f0bd0,16,45),(0x1672751226744ed90,16,52),(0x17c6b4d104db95ad0,17,55),(0x3ac01ffd885c391b4,17,57),(0x181ee2c9e18fc0298,18,35),(0x3fcbdd257f5452a8,18,50),(0x2dfeef46d164fe1f8,18,54),(0x50a09d581c3fb60c,20,53),(0x17d36a3d162c64378,23,35),(0x258eb530693ff1210,23,53),(0x41ef5515cd70952c,24,45),(0x17f7d927581af30fc,24,46),(0x448e1d9d64b606358,24,48),(0x13c1fd877ffe16098,24,53),(0x3d68e50ace0f97004,24,54),(0x1c49ae43670ca35dc,24,55),(0x304488ed56928510,25,53),(0x9413e61f118f906c,25,55),(0x55a55feb36538d408,26,35),(0x1e348639be0c72948,26,45),(0x3fe9394762f643910,26,55),(0x3cdefe29c50db4fbc,27,47),(0x356e7fd9055ab1b0a,27,54),(0xabae217f3bcf3614,27,55),(0x4205e0d70a143b10,29,54),(0x1ef4c47afa0dce680,31,35),(0x1f52bea65d966e508,31,47),(0x12c6461dacb3e8160,31,52),(0x110e1979eddf7fd58,31,54),(0x160913dd600bbeed0,32,36),(0x7f86d5bac0f6854,32,52),(0x13c9bd0e3e4a54354,32,57),(0xb4997b68c09552fc,33,47),(0x331a9d63775c87880,33,55),(0xd2667f6a08f9efe0,35,56),(0x433ca28539a8b3a40,35,57),(0xc9ab0c29900f9124,36,38),(0x60bd41528791e360,38,55),(0x3a8e4f76e424edf2,39,53),(0xbb83db131efa6e4,41,47),(0x188021e431e22c06c,43,53),(0x46ea6558226cff3de,44,46),(0x594d9733633444364,44,47),(0xcba882b8c356b13e,44,48),(0x8bce4718e8a8858ea,44,55),(0x6246b43e17daeddb8,45,48),(0x653ebecfd98865b82,45,57),(0x21f0f84985fabd1d0,46,48),(0x6f52acbd3426a2504,46,50),(0x2befea33c9d9c3041,46,54),(0x57979d1fd70d5a7fe,47,47),(0x14768b21dbf5611bc,49,54),(0x2e5d7e119d9624d16,50,51),(0x23867af4b215acf18,50,53),(0xfd1498aaae19a998,50,56),(0x5c2b4b8ff2ca0968,51,51),(0x593bfb5296eb0f356,51,52),(0x2815aa17c3d114944,52,52),(0x5bd09362a514c10c6,52,53),(0x1d0f9a8d59f24bbf9,53,54),(0x8f3551796993d0462,54,54),(0x350f6cbbdb8ffdfd4,56,56),(0x3dabb72753724bd4c,56,57)]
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
theorem conclusion : AffineWireTree.Solves t16984 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16984

namespace W113Vega13.C00.N16986
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16986
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16986.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x19fe92479e69f274fd46,0x2100100111100,[.raw 2 0x37df55f 8 0x138020304012b02]⟩,⟨2,0x7b406fa3be7947641ec,0x10201000110,[.raw 2 0x3dfdfd7 10 0x1390201370207020006]⟩,⟨2,0xadf8df416e7ac6681ea,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x83518afab3d95d3306,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x7c3ed9346d3f2e69846,0x110201010001,[.raw 2 0x35fddfd 29 0x12f020f39143705330f2e0a2b041f021a021906180410020e14031919]⟩,⟨2,0x6149449ffa682aea966,0x120101010001,[.raw 2 0x37dddfd 25 0x12f020a39053705350a30052e142304180210040d28030f15]⟩,⟨2,0x1c4171a7b796431d6d6,0x20101000110,[.raw 2 0x3fddfd7 16 0x1390201370130012f0223020702030c]⟩,⟨2,0xc39298207d4450efdaa,0x20101001110,[.raw 2 0x3fddf57 16 0x13902030401370130012f022302070a]⟩,⟨2,0x49e469218c0328db88,0x1001210101110,[.raw 2 0x1f77757 29 0xf39143705330f2e0a2b041f021a021906180410020e14031919012f02]⟩,⟨2,0x4bdfa3fc3e71add98a,0x11011020011,[.raw 2 0x3d75ff5 10 0x1320207040138020304]⟩,⟨2,0x202c636a46b4d72cd28,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020138020304]⟩,⟨2,0x36d93f737774cb8d294,0x11011001211,[.raw 2 0x3d75f75 25 0x53905350a32052f0a2e0a2d052b0618040e46031415013802]⟩,⟨2,0x51934b6015c8e38d5f6,0x11211001011,[.raw 2 0x3d75f75 18 0x1390137012f012e012b020704030e013802]⟩,⟨2,0x5270e36ff8754b6ef6a,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x186dec7a988be348176,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x5dc7463d3ff3f23bbd8,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13702012d02]⟩,⟨2,0x2d7dfcde8ff8ecb0756,0x110011000211,[.raw 2 0x35f5ff5 27 0x12d0205390a38053705340a320530052e0618021202111e031917]⟩,⟨2,0x64dc9162b54603f3c78,0x121001010011,[.raw 2 0x377ddf5 10 0x132020b040134020704]⟩,⟨2,0xe7fac7f40bb3dcac32,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0x6d2c7d5d05891bfece,0x1021010100110,[.raw 2 0x1f777d7 27 0xa39053705350a30052e142304180210040d0a030f15012f020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16986.length) := [(0xfeb3cdceb57f40fa018,3,22),(0x7f0ed402846a24542ea,3,38),(0xae2ce92f170ece09d1e,3,40),(0x92729fe2a3fcc4b872e,3,41),(0x3df60a8e20ac25b48854,7,24),(0x902ca780ff890f22ba,7,40),(0x1b716b0e42255b57e5c2,13,55),(0xa281c2ed2b82ee687b0,13,57),(0xa7f5bf4e3ca64d60834,15,31),(0x1345bd836f9d60f5a954,15,46),(0x2b36739caa0b27b9dc3e,15,51),(0x102ac7d269cad0ca10b4,15,53),(0xbd440cf5307dab8f7e8,18,35),(0x94a14a6f989bb72fedc,18,50),(0x4e93f32172416f89124,21,46),(0xc9910129d85a8c8bb10,21,53),(0x34c6a34e1a54ec0a382,22,53),(0xea05c362ad1ef92f680,23,34),(0x59bb908969527269f84,23,35),(0xc2fa53488f203af3370,23,50),(0x12f9614f9e6a76930eae,23,53),(0x14c2df2fc111f6f6dd0,24,31),(0x79f4983e2ffaee51206c,24,36),(0x54a1de8945026a218350,24,43),(0xede0ce2fbfbe3b7ba44,24,46),(0x14a236eb31ee752ae2a2,24,53),(0x4802de203d1d8cd8c86a,24,55),(0xc17fd05a54a33914974,25,25),(0xbebf4fc0e14f139a100,25,36),(0x2e768cc691f7813d358a,25,50),(0xeab0cfed6d3ee58e658,25,53),(0x1249cbc9eeab35124006,25,57),(0x1fa7bc9277eaead06dc2,26,46),(0x1c01bab4880219438458,26,53),(0x5d843b80795d3760a1c,27,46),(0xbe4e82765bd481fa49e,29,49),(0x330cbb743337c76eaea,30,57),(0xee309ee6b89bf99627e,31,45),(0x22674b1857c14a05ad5c,31,47),(0x1f2ab1555f1a857deb92,31,50),(0x51b412e6f9db2fa5bbcc,32,36),(0x46bee0c9a643ea0eb396,32,46),(0x2d95d997d1006c871eb0,32,55),(0xb8be6fe885cd6ba9cf20,35,36),(0x1a1c62fdd996fd58f4c24,35,43),(0x591d83e9f230a666ce4,35,51),(0x51af1703b8a72c4ea4a6,35,52),(0x2aa9610c58f079770c,36,38),(0xa77c9ff4117cbe3eaeea,36,45),(0x3df65efe5d8ddb36b11,38,46),(0x6c06604a5bc62c72a9,38,53),(0x12cb27bb25b98e94f29,39,57),(0x512eaf0b6a6c8191661,40,47),(0x314cb6e04cf37964c85,41,47),(0xd26e04213256f5c271,42,45),(0x45a7a7add6c84fdf4fc7,43,43),(0x402071d144df10ac2b0f,43,50),(0xdbed08f9753fdd67e72,43,52),(0x4000f0bc8a327025542f,44,47),(0xb8a87128f6b4dcd0f0f1,44,55),(0x1d497469d3980d3f332,45,46),(0x7513cbd712d0ab42fd0,45,48),(0x98ca3c22e21a7372cd1,45,55),(0x2ddc50b8178ebe429844,46,46),(0x50e04e3305656512273,46,57),(0xf688e836c8c9cbc6d6b,50,51),(0x1504b2656839cc278d5b,50,53),(0x97cfdb13198557b324e,50,57),(0x32baa6e815928c7c4fa6,52,52),(0x30759a7f596d5be8eae,52,53),(0x9755197994cb2d4eae6e,53,57),(0x20c6bb2a9c42132229d2,54,54)]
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
theorem conclusion : AffineWireTree.Solves t16986 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16986

namespace W113Vega13.C00.N16987
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16987
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16987.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x3126226db94b6a4ad40,0x2100100111100,[.raw 2 0x37df55f 8 0x138020304012b02]⟩,⟨2,0x6940679e8e279951650,0x110201000110,[.raw 2 0x35fdfd7 32 0x136022d3928370534233219300f2f2d2e142b012801962414180c175a03731b]⟩,⟨2,0x26b24d984abe01f01ec,0x210101000110,[.raw 2 0x3dddfd7 6 0x13602013902]⟩,⟨2,0x1064d7c72ed82a4187c,0x110201010001,[.raw 2 0x35fddfd 25 0x12f020a370f3605330f2e0f2b0a24021a061802101e031415]⟩,⟨2,0x3694a8f271a1475c508,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x1ef4593e10fe16c391c,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x37ab45a6a5b0e143bc,0x1001210111001,[.raw 2 0x1f7757d 32 0x2d3928370534233219300f2f2d2e142b012801962414180c175a03731b013602]⟩,⟨2,0x5c4139aa5c354c05e8,0x1020110101100,[.raw 2 0x1fd775f 10 0x1340207040132020b04]⟩,⟨2,0x139cdd3f5d8fec808f6,0x11011020011,[.raw 2 0x3d75ff5 10 0x1320207040138020304]⟩,⟨2,0x314fbfa65f55dab3948,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020138020304]⟩,⟨2,0x472cb2b8302b4586c94,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x11c298b3cb97406349e,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13702012d02]⟩,⟨2,0x171eed026e2945db656,0x121001010011,[.raw 2 0x377ddf5 10 0x132020b040134020704]⟩,⟨2,0xb0f14e41b449969292,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16987.length) := [(0x4d00f084b47a3af5df8,3,13),(0xcdfba1d6185c275fa7c,3,32),(0xf4c38ab8106c3dec76,3,38),(0xc4867fda330f155a12,3,39),(0x26905e21f97a3bf2400,3,41),(0x22715bc2d9bb941eb3c,7,24),(0x7e8d3fdecd5faeeac44,7,43),(0x15b5ca765553ae38f00,13,54),(0x60d5d8ad6b92acf8f4,13,55),(0x5959842bce9aae14bd4,14,57),(0x25ab1be6cdb7bede59c,15,31),(0x391931f32538c8c146a,15,43),(0x268059c54a9526f569c,15,46),(0xf547db5ea84adcfc1ba,16,45),(0x4b609e9cd45be9fc840,16,51),(0xca7157087e0067daf8,17,55),(0x7efbb3c10fbc4290314,18,34),(0x3670c5d4473a43ce350,18,50),(0x7113754e768c0669220,18,57),(0x230e1f055f1ab7768e6,21,46),(0x2da01e198123e1840e,21,53),(0x2bbebcf79ef0a1a57f6,22,53),(0x98826ccf06949dc1342,23,47),(0x2e4928036a4b340c3e0,24,24),(0xde1bc9e19d7543becc,24,31),(0x48f9b228f3d0114e0,24,36),(0xf21b8b3835282d90662,24,43),(0x10701821218b2e106f14,24,46),(0x416a150b36cf4145d7c,24,47),(0x11588d482b66ee5d7202,24,53),(0xc8a3157d139594b41e0,24,55),(0x11d39c8568d18b4ccfc6,24,57),(0x178a3bae7e60c5e1730,25,25),(0x13bd75d00b0375d4900,25,35),(0xf75679605191b0b90c6,25,50),(0xac56aaab97914b7e766,25,53),(0xf5e439b76fd89407df2,29,45),(0x23d00b9d25b3ae9b900,29,47),(0x4626b7eae83984077f0,29,49),(0x8022957d4a5b00d7ea,29,50),(0x122210c4bba8d78f490,29,54),(0x3437f3c76b4c4039f5c,30,53),(0x652edb1fd26a6e0e3dc,31,47),(0x3f84090efa6028b5a5a,31,50),(0x1a979d8c9aeba860abe8,32,36),(0x16bbc499e3326c43d0a2,32,46),(0x26e4054c81d984f3322,32,53),(0xd3df3e68cc0fa8f6d54,33,55),(0x1b3496dd94ef25b1b1b6,35,43),(0x34c5f10cb0db9e00e38,36,38),(0xb434bd8adb2b372aa34,36,44),(0xa5be365c22ecbc1f0,38,46),(0x5576c59d8639f90e22,38,53),(0x13a3b6d2466497f5924,38,55),(0x14666cff019a2b1f4de,39,50),(0x86a896b8813d4eb50,40,43),(0xe0cca64f405b041f8e,40,47),(0xeb698571ddfb49674a2,43,43),(0x2f66c0df7efbf824285,43,50),(0x148eaac5eb5e8bdbbfda,43,53),(0x23689faa193d8ad78906,44,55),(0x1b2cda890395816a43f5,45,46),(0xc360ea4ccbf36fa9ac1,46,46),(0xd0bc0b63d57aedd2868,46,47),(0x83a8f932432f403c144,46,48),(0xb34477cd4314809ae01,46,52),(0x21ca6e296b65f306bc9f,46,56),(0x12c7802fcee30d4d349e,47,47),(0xaf23e7970644fa23ca7,47,52),(0x427e5c3c53a2e19e3f,48,57),(0x48c4c433d30d18932f3,49,50),(0x897ebab586c15600a16,49,54),(0xa6a57acadcf68e3d2ef,50,53),(0xc80c3836d0b4476a78d,52,52),(0xf073f1aa6b56a2c30ef,52,53),(0xf860eabf705e96fb0b3,54,54),(0xafbca7f44b6c5c6c797,54,55),(0x145381c16522d84342ab,56,56)]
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
theorem conclusion : AffineWireTree.Solves t16987 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16987

namespace W113Vega13.C00.N16992
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16992
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16992.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x9f8baf34fc9effc12,0x110101000112,[.raw 2 0x35ddfd7 10 0x138012f012d06013602]⟩,⟨2,0x15febca24b14608a1a,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013a02]⟩,⟨2,0x78fb41a1fb1bd81f8,0x110101010002,[.raw 2 0x35dddff 31 0x12f027d390f387d370f367334053301f52e04270a23221a2812041102e319]⟩,⟨2,0x1369fdaa5434614858,0x110201010001,[.raw 2 0x35fddfd 26 0x12f0264397d38642e0128042764240a1d0a1b3218281002ac15]⟩,⟨2,0x505ad27df00ae737e,0x1100100121100,[.raw 2 0x17df75f 8 0x13a020132020704]⟩,⟨2,0x847373344cb0c584,0x2100100111100,[.raw 2 0x37df55f 6 0x13a02012b02]⟩,⟨2,0xa30452f51e83d09f8,0x1020110101100,[.raw 2 0x1fd775f 10 0x1340207040132020b04]⟩,⟨2,0x6a2d3f257fd7ce510,0x1001010111002,[.raw 2 0x1f7757f 10 0x136020138012f012d06]⟩,⟨2,0x23cdb7a123820fdee,0x1001010101112,[.raw 2 0x1f77757 31 0x7d390f387d370f367334053301f52e04270a23221a2812041102e319012f02]⟩,⟨2,0x4efe70d93e7bc09d0,0x1101110002,[.raw 2 0x3f5d5ff 25 0xf3905380f3505340a32142f142e052c061804121915013702]⟩,⟨2,0x1f62d4afbed7a9f3c,0x1001102111000,[.raw 2 0x1f5f57f 23 0xf3905380f35053405330a320618021202111913012d02]⟩,⟨2,0x3b36491c05a022fa2,0x2001011011011,[.raw 2 0x3f75d75 10 0x13902013a0135013006]⟩,⟨2,0x1ea9b1b16d1b5be42,0x21100110100,[.raw 2 0x3f5f5df 27 0x53a05370a350a320530052e0220021d06180a1301390137013506]⟩,⟨2,0x1fd4a1c4d36f93b46,0x121001010011,[.raw 2 0x377ddf5 10 0x132020b040134020704]⟩,⟨2,0x9a2dea1eafe615ac4,0x110012000111,[.raw 2 0x35f7fd5 23 0x12d020f3905380f35053405330a320618021202111913]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16992.length) := [(0x24cab6b18f3d2ab92,1,39),(0x1203e44317269351c8,3,16),(0x1e5cd26227c44a2dec,13,46),(0x133c77577e1c9332ae,13,56),(0x1873f541607037c2a4,13,57),(0x1ae31f0c0e1c3d72c,14,45),(0x6de3c7dfb1da0dca2,14,55),(0x243da2f897031c18c,15,31),(0x2c41b964e07367b378,15,46),(0x3fc759b99d3f6cf9c,15,53),(0x42395c23ad8b6e0da,15,55),(0x92858ce366a924110,16,24),(0xb2e47578db2515c30,16,31),(0xc54b6afd5c75a90ce,16,52),(0x159a0bbf8bfb8edbca,16,55),(0x220061c222d3a0a78,16,57),(0x112c123420155df9ea,17,55),(0xcac5e1a23532d88fc,18,50),(0x6df6220aa44c3c52e,20,46),(0x45cbb9faf4d235ae2,20,53),(0x2c09ff3acae128174,21,46),(0x83d605291b8714b2e,21,53),(0x496c00fd81b409a30,21,55),(0x22a4b549c7e33962c,22,50),(0x3abb94fbf519137258,22,53),(0x305891697542765c1a,22,57),(0x1e1c88044928c46d86,23,50),(0x15210deba11a503346,23,53),(0x3dae7715451f3f318,24,24),(0x18e9b4d4c84c57030,24,39),(0x1125c20a6ab4324e26,24,53),(0x19bc499152d6f8d034,24,56),(0xc18d391a83c48caa6,25,52),(0xdfd6b5a8fce912650,25,54),(0x33b31a6a88b418f76,25,55),(0x1e1b07e6886e1052c0,26,46),(0x6ddad9f263b83da6e,26,55),(0x2471f7b4a682df4e52,27,45),(0x5d4fabfb45cdaa2f0,29,31),(0x299ce7e7236306ae84,29,44),(0xf79834443236061aa,29,49),(0x2ab62c20b8573fedcc,30,53),(0xaa148556fcbeb5454,31,47),(0x3095802eb652a3fd22,31,50),(0x18ce28f7e5f226d24,31,53),(0x1c3c269844519ec544,32,46),(0x284a396e81d95d64f0,32,57),(0x1a53aa298bf57068f0,35,57),(0x3d891494a7fe4bb52,36,38),(0x3d8ab373735ba362,36,39),(0xa5b8b8141b79702a,38,46),(0x280f50dfad1967bdf,38,53),(0x31166570dee0f6590,38,55),(0x38f1316064f341a,38,57),(0xfd71f8f840ddc01a,39,45),(0x21bbb3767f8b72b11,39,48),(0x258906962e248ccb0,39,50),(0x28f48206ff11b6817,39,56),(0x326b191d0c361747e,39,57),(0x22415fff79fde6036,40,53),(0x21cbc5af589147981,40,55),(0x23f547193481283a0,40,57),(0xe963325b85b3c80,42,50),(0x9f099c1c657e215e4f,43,50),(0x4afbbfa2960c795815,43,53),(0x656262c6b1369d5de5,44,56),(0x3dee81131557e1961e,45,48),(0x45150fb4032dfd2b6,46,50),(0x5afed5ee1ad36f8554,47,47),(0x5ec742107d969872bd,49,49),(0x389442745bb74a72e3,50,56),(0x9953432fedfce376b,51,54),(0x3fbaffee7408eff18b,51,57),(0x5c91ee57a6ec2bb0ca,52,53),(0x3af1a2fd5b47d9f818,54,54),(0x35dc29cda63d0f7133,58,58)]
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
theorem conclusion : AffineWireTree.Solves t16992 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16992

namespace W113Vega13.C00.N16993
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16993
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16993.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x6f5236d0a44232b23c82,0x21011000011,[.raw 2 0x3f75ff5 27 0x13a020a370a3405330a32052c0a22021d02180211040f0a0b1417]⟩,⟨2,0xbcf25a2ff64d184f56fc,0x11012000011,[.raw 2 0x3d77ff5 32 0x13a021e391e37503401b43301872c012614210a1f1e1a0a1816111e0e02a219]⟩,⟨2,0x13e5cd3cd7861abd5358,0x121011000011,[.raw 2 0x3775ff5 27 0x13a020b040a3723340a331e320a2c0a24021d041a0618080f2d15]⟩,⟨2,0x9d41f71e3a520b20c706,0x1120100111100,[.raw 2 0x17df55f 27 0xa370a3405330a32052c0a22021d02180211040f0a0b1417013a02]⟩,⟨2,0x122a40a46b381264937d8,0x110201010001,[.raw 2 0x35fddfd 27 0x12f02193a19393238192e01270a24081f1c18081312100a0b7817]⟩,⟨2,0x6426e0e85ab5da3ab670,0x110101010002,[.raw 2 0x35dddff 31 0x12f027d390f387d370f367334053301f52e04270a23221a2812041102e319]⟩,⟨2,0x9d5f25a899210152ee88,0x11011000012,[.raw 2 0x3d75ff7 14 0x13a02013801370136012f012c0a]⟩,⟨2,0x3ceeb795af96de97e4ae,0x120101010001,[.raw 2 0x37dddfd 27 0x12f020a3a053823370534323202273c230a221618041608104b17]⟩,⟨2,0xb242a3622466d9811e06,0x1001010111002,[.raw 2 0x1f7757f 10 0x136020138012f012d06]⟩,⟨2,0x7085aceff5815720dc90,0x1020110101100,[.raw 2 0x1fd775f 23 0x53a053705350a34021f02190418020f0f110132020b04]⟩,⟨2,0x870c4640c390590e7dfa,0x110101000112,[.raw 2 0x35ddfd7 10 0x138012f012d06013602]⟩,⟨2,0x10a888769e21e4293f0c,0x1001010211001,[.raw 2 0x1f77d7d 33 0x136025a3801a53501a532322e412d01be2c0327282114150a1356100a0e02fc19]⟩,⟨2,0x12254df066b2c18da20a,0x1100100111102,[.raw 2 0x17df55f 14 0x13801370136012f012c0a013a02]⟩,⟨2,0x4c9a9fa34ca891cb0c90,0x1101110200,[.raw 2 0x3f5d5ff 23 0xf3a053805340a32052f052e142c061804111913013702]⟩,⟨2,0x7237a5c2ca2629c34022,0x110012000111,[.raw 2 0x35f7fd5 23 0x12d020f3905380f35053405330a320618021202111913]⟩,⟨2,0x1e5d03f6ae3971f70c8c,0x1120010001111,[.raw 2 0x17f7f55 32 0x1370202893502a2320229012628201e1d0a1c0a197e180a1714151414038619]⟩,⟨2,0x969759e001ae440bf02,0x1110010001211,[.raw 2 0x15f7f75 23 0x137020f3a053805340a32052f052e142c061804111913]⟩,⟨2,0x5fdf745f6073b1e92f30,0x1001210101110,[.raw 2 0x1f77757 27 0x193a19393238192e01270a24081f1c18081312100a0b7817012f02]⟩,⟨2,0x95d98cd6cfb0e2c718de,0x121001010011,[.raw 2 0x377ddf5 23 0x132020b04053a053705350a34021f02190418020f0f11]⟩,⟨2,0x484cacf5b9ee559f9ee,0x110101200110,[.raw 2 0x35ddfd7 33 0x5a3801a53501a532322e412d01be2c0327282114150a1356100a0e02fc19013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16993.length) := [(0x258f5dfe487a5b162e8c,1,39),(0x2b6db48daf3a4a29dcca2,13,56),(0x8003a6b1d46543174d38,13,57),(0x6f6b586d494ba7fbacde,14,55),(0x3e46ec582342eb8f5688,15,31),(0x401b5114739b7d76140,15,36),(0x335b0929bc4694563d654,15,46),(0x53874c7cc5c6e4343d2c2,15,51),(0x1c5800640dbdbfafdc5f6,15,55),(0xe6cdf8031d7d7728e3f4,16,52),(0x356a3b0ea8093c20601f2,17,44),(0x3cbe2a2727bd75531aeec,17,51),(0xe6b615dce7514de24c24,17,57),(0x419900d351d0a5be7320a,18,50),(0x132af988caa01d4a90,18,51),(0x75a26472b542812fc746,18,57),(0xbb0be69f459a4e69c38e,21,55),(0xd4a17cede8e14ab275c8,22,44),(0x2bb18190c311590a1689c,22,51),(0x29f351399646908f734c,23,50),(0xc3968b362cf1ff296e2e,23,53),(0xf590760e8826ffb313f4,24,29),(0x5c637114c17f0ec9968c,24,30),(0x2134585f341babce0bd2,24,39),(0xc528e89dd1a95ba9be9c,24,46),(0x1d6d285214273fd0221b4,25,35),(0x1201ef276847be51114b0,25,52),(0xb494988dba36dbafd002,25,56),(0x1cd022db6fd5e81b36e0,26,26),(0x1a10ec4cb8a41a56b6acc,26,46),(0x32cd5e9383bc4bb890688,26,51),(0xef1d1273dda07d3ff596,26,55),(0x547f97e8672372c3bada,27,46),(0xa58fcbda55e6605c8b9a,28,57),(0x136a26cccbd14dde8e1c,29,29),(0x92559e5f62a6828032f8,29,31),(0x609c1c355cfd501854d6a,29,44),(0x10f5e5a54c6149bb89578,29,46),(0x19dd0d7e5f16d4251df5a,29,49),(0x1f1718c279d7c29ef0e2e,29,57),(0x1822939d83a7f5c8eeca,30,52),(0xa284aa2a6cd567237b98,30,55),(0x1a1976ab388c559c8f640,31,34),(0x11827bfe6271c034f2d06,31,50),(0x209d52029925efec72b7a,31,53),(0x3fb7c719cdc1f561e916,31,55),(0x24d8ce83354d385b4f960,32,36),(0xd8b20efbe8d23a2fbd82,32,51),(0x3402014445e1264fe2730,33,55),(0x294d1c0c3c301176f13a,36,38),(0x5a6b7d3141898f242a4f,38,46),(0x25c0ed1d087e56049c0a,38,55),(0x53580667a661712a5b97,39,56),(0x5d9afbfac8133e8d357a,39,58),(0x4dce887d62ac0f323c38,40,53),(0x2ec3e876a9afd61f0735,40,55),(0xa815982bfc6c1fc67ed,41,46),(0x28fd35bd5d97d0743b03,42,44),(0x27150be2b0d65afdcad0,42,50),(0x60e60d4d3d0e37bea338,42,55),(0x5b05a76ed9afda042b212,44,52),(0x27582ee2da4f4deb3721e,44,56),(0x131497aacdef8f7299821,45,48),(0x259285ac99e6937a0bd9c,46,46),(0x3c83de77217d6b1ea7fa1,47,47),(0x21a0e73bee0efefaea3bd,51,51),(0x1861dab1b023a87d3835b,51,52),(0x17c9f76437285f16c0d48,51,54),(0x5b297d91229de72954f6a,52,52),(0x626cba18aca0a33bb98e3,54,54),(0xba8a31554ee6859176c6,58,58)]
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
theorem conclusion : AffineWireTree.Solves t16993 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16993

namespace W113Vega13.C00.N16994
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16994
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16994.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2ba4b5b,0x120100111100,[.raw 2 0x37df55f 10 0x1390204020306012b02]⟩,⟨2,0x8a5cb4d,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b0201390204020306]⟩,⟨2,0xa3bf772,0x110101000112,[.raw 2 0x35ddfd7 10 0x138012f012d06013602]⟩,⟨2,0x66317f4,0x110201010001,[.raw 2 0x35fddfd 8 0x12f020138020704]⟩,⟨2,0x10e981b,0x110101010002,[.raw 2 0x35dddff 25 0x12f020a380a370a3605340f2e021f04190211020e14031e15]⟩,⟨2,0x9c8838d,0x1001010111002,[.raw 2 0x1f7757f 10 0x136020138012f012d06]⟩,⟨2,0x9e8cf1b,0x1020110101100,[.raw 2 0x1fd775f 10 0x1340207040132020b04]⟩,⟨2,0x2553328,0x1210010001111,[.raw 2 0x1df7f55 6 0x13702013102]⟩,⟨2,0x53b76ec,0x1001100111002,[.raw 2 0x1f5f57f 10 0x1380136012f06012d02]⟩,⟨2,0x34b0f1b,0x121001010011,[.raw 2 0x377ddf5 10 0x132020b040134020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16994.length) := [(0x4bdba,0,0),(0x9830a,0,1),(0x98134,0,2),(0x97cd6,0,3),(0x97d6a,0,4),(0x98064,0,5),(0x97dd4,0,6),(0x97ec4,0,7),(0x97f40,0,8),(0x97dc0,0,9),(0x97bfc,0,10),(0x97bd9,0,11),(0x98377,0,12),(0x4bdfc,1,1),(0x97aba,1,2),(0x14c89921f,1,3),(0x981a2,1,4),(0x97dae,1,5),(0x97edb,1,6),(0x9801f,1,7),(0x97b28,1,8),(0x981b2,1,9),(0x97e68,1,10),(0x980d6,1,11),(0x97f09,1,12),(0x30f5e04f,1,17),(0x4ba06,2,2),(0x9803b,2,3),(0x97a81,2,4),(0x9857e,2,5),(0x97e08,2,6),(0x98256,2,7),(0x9775f,2,8),(0x97f4a,2,9),(0x98315,2,10),(0x979f3,2,11),(0x98171,2,12),(0x4c031,3,3),(0x97c53,3,4),(0x97e7c,3,5),(0x97fa8,3,6),(0x34440107,3,7),(0x97ece,3,8),(0x97f54,3,9),(0x9809b,3,10),(0x97f7d,3,11),(0x97a02,3,12),(0x127cd03b,3,13),(0x33c94367,3,16),(0x674c029c,3,24),(0x32a20651,3,25),(0x54a24448,3,36),(0x942d1546,3,50),(0x89583fe2,3,51),(0x114770975,3,53),(0x5d36023e,3,54),(0x4bd65,4,4),(0x9842f,4,5),(0x97dc6,4,6),(0x98307,4,7),(0x97954,4,8),(0x9802f,4,9),(0x97d21,4,10),(0x979df,4,11),(0x98748,4,12),(0x4b8f0,5,5),(0x9823a,5,6),(0x97e1c,5,7),(0x98428,5,8),(0x98271,5,9),(0x97f59,5,10),(0x98585,5,11),(0x97651,5,12),(0x4be62,6,6),(0x97d94,6,7),(0x97ec7,6,8),(0x97cc1,6,9),(0x97e42,6,10),(0x97c3f,6,11),(0x9804f,6,12),(0x4bd33,7,7),(0x981e0,7,8),(0x979e7,7,9),(0x97c37,7,10),(0x97f0d,7,11),(0x97cc7,7,12),(0x4bcbf,8,8),(0x98058,8,9),(0x98287,8,10),(0x97d26,8,11),(0x97fba,8,12),(0x4bb9e,9,9),(0x97c63,9,10),(0x97ad2,9,11),(0x982c1,9,12),(0x4bf6f,10,10),(0x980db,10,11),(0x979b4,10,12),(0x4b9e8,11,11),(0x98650,11,12),(0x65d9321,11,24),(0x2dff5f38,11,44),(0x2aaa5813,11,45),(0x31ff9660,11,50),(0x4bfba,12,12),(0x1f649376,13,46),(0xebec38,13,56),(0x3f35ccb,14,49),(0x13e541b,16,24),(0xd86d369,17,36),(0x1cc2e5,17,53),(0x24292a5,24,24),(0x4796c528,24,35),(0x357d0260,24,46),(0x2110cd53,24,51),(0x281ec8bb,24,53),(0x3a2e0d5,24,54),(0x1909d066,24,55),(0x2040ad8a,24,56),(0xbffd9d8,24,57),(0xe38c13,25,54),(0xab01367,29,44),(0x71ea3ca,29,45),(0xf1c7a4,31,50),(0x9e8dd42,31,53),(0x54173b8,31,57),(0x2c11eddb,34,51),(0x3c2d1a4d,35,36),(0xd044300,35,51),(0x50d44d00,35,55),(0x15e2b762,36,44),(0xacd240a,36,50),(0xac3cee42,36,57),(0x16e5107,39,57),(0x6d5b67f,43,49),(0x1f0cc4eb,44,49),(0x24168af1,44,53),(0x2a19712,44,56),(0x439978e6,45,55),(0x3d3c9b99,45,56),(0xeeca159,45,57),(0x183cc23,46,49),(0x5a714a2a,46,50),(0x232c572c,46,53),(0x35aeec25,46,57),(0x1b0980f0,47,53),(0x369ebdd4,49,50),(0x4efaea7,49,52),(0x28b15cd,49,56),(0xfc2b97d,50,51),(0x30c8e08e,50,53),(0x108a1137,50,56),(0x479964c,51,51),(0x33d6191b,51,54),(0x13567939,51,57),(0x3ffce1c,52,53),(0x562d5ed,53,53),(0xc66180f,53,56),(0xcb108e7,53,57),(0x1da2d3f,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(57858,![8,-4,28,-3,18,-40,3,-2,22,24,-10,29,-17]),(0x20caf,![26,1,5,12,24,12,-17,-12,9,-40,-16,-4,-26]),(63327,![22,14,-10,-17,32,0,-5,6,-24,10,-34,6,40]),(0x131400,![0,4,-3,-40,-12,-35,14,-6,16,24,7,3,36]),(0x291985,![6,-9,19,7,35,-40,3,-20,27,-3,9,3,-33]),(0x5196e8c,![3,-2,-4,1,1,-1,1,0,-2,0,2,0,0]),(0x4db59,![33,-23,-40,6,11,-9,6,3,-18,3,18,-2,2]),(0x8ae31,![8,-11,-6,-21,-6,-29,21,24,-13,40,10,31,-13]),(0x8c1ff,![21,-24,-22,17,18,40,-18,6,-34,6,-16,21,-15]),(0x6466e,![9,5,28,3,31,-17,8,-25,15,-23,-19,40,-28])]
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
theorem conclusion : AffineWireTree.Solves t16994 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16994

namespace W113Vega13.C00.N16996
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16996
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16996.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x5d53d534f63579540,0x110101020011,[.raw 2 0x35ddff5 31 0xa38143705350a3314320a2c3c240a220221101d0219140141190139020304]⟩,⟨2,0x173030e584f2986b4,0x110101021011,[.raw 2 0x35ddf75 27 0x53805370a330a3214240a220221021f061d28030a011e17013902]⟩,⟨2,0x80043398b238ab50,0x110101021001,[.raw 2 0x35ddf7d 10 0x12f0203040139020104]⟩,⟨2,0x284d7357678f06678,0x1210010001111,[.raw 2 0x1df7f55 6 0x13702013102]⟩,⟨2,0xc3c35d78d47ea5f8,0x1001010211001,[.raw 2 0x1f77d7d 29 0x1360214350f3419320f2e0a2d1e2c0127062104130a10020e14013c19]⟩,⟨2,0x310556a3de9343868,0x1001010121100,[.raw 2 0x1f7775f 31 0x1390203040a38143705350a3314320a2c3c240a220221101d021914014119]⟩,⟨2,0x50565d966c82d02c,0x1001010120110,[.raw 2 0x1f777d7 10 0x139020104012f020304]⟩,⟨2,0x152ab8cd8654cdeb4,0x1001010121110,[.raw 2 0x1f77757 10 0x1390203020106012f02]⟩,⟨2,0x1d249f29cabe5a928,0x1020110101100,[.raw 2 0x1fd775f 25 0xf381e34052e0a2b021f021e08180217061028130132020b04]⟩,⟨2,0x3195b9bf82042220c,0x201101110000,[.raw 2 0x3f5d5ff 6 0x13102013702]⟩,⟨2,0x5ecca1442bce19bc,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x106e3bf4750d2e114,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x457330d36055900,0x110101200110,[.raw 2 0x35ddfd7 29 0x14350f3419320f2e0a2d1e2c0127062104130a10020e14013c19013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16996.length) := [(0xae6c6dc54956c0fd8,1,14),(0x726298c88e3b81c18,1,19),(0x8fec9ba5f8f5c7270,1,29),(0x3c47cc8b373916f20,1,31),(0x44f63a372fb6bfcb0,1,33),(0x4b5c42465da9c9dd8,1,52),(0x1e1abef42cfa4eb4f8,3,24),(0x18124666903ffcceb0,3,29),(0x26ebb9101e2a058268,3,31),(0xa350fbc1d3cc7a290,3,33),(0x39643e4b64ffb62c14,3,47),(0x5c5e731b85366c0,14,25),(0x104f6e4b4487787c,14,39),(0x12ed205ae0c31a300,14,56),(0x172a534b39576a278,14,57),(0x29b4cb52945ecee0c,16,46),(0x2540f23f9fe08fae4,16,51),(0x6aeb884f0c646820,17,24),(0x2ff9c7fd1fc236e68,17,51),(0x75f99d2b2f7764224,17,57),(0x4d32872ace7f16c4,18,50),(0x6714fc622049b5e34,18,56),(0xca0d639d350752ae8,18,57),(0x172d5fadb5d543544,19,51),(0xb5124486840c697b2,20,53),(0x4bdce5b01748389a0,22,51),(0x258f9d320900ea28,23,53),(0x6e33c4a8832e7f60,24,44),(0x51566032407328d64,24,52),(0x61eca0f6d6b239ade,24,53),(0xe36d3d81a45b45a00,24,57),(0x1b8a55574f7c78848,25,55),(0x6bfdad170cccc7e0,26,51),(0x65af2cc2c3dcbfa,26,53),(0x83c10e212e3f51e6e,28,53),(0x21b78a5217a006be0,29,29),(0x1074b56ffc21a8ae7c,29,50),(0x136dfe7673961f840c,29,53),(0x3521684b8a4cf2ba8,29,55),(0x6b018a550ff1609c,31,39),(0x2c8e0abb3724a81ac,31,53),(0x6fb0506c5c10f39c8,31,55),(0x9fd29d09c1797644,31,56),(0x1b4848ef7d7e679854,31,57),(0x31d31b93b3af58900,32,46),(0x67504f2ec110af134,33,51),(0xb0aa892218e17f9ee,33,53),(0x7af04c5efe1954f3c,34,46),(0xeb0d1ed34cd45f210,35,46),(0x97f93ab26e73fa2c,36,39),(0x12ea334ca3fbde2a30,36,45),(0x2a4d6130a177b9c838,36,50),(0x11b9f7e4bdbbd1fdb4,36,52),(0x1031457dd833e3e7ce,36,53),(0x350be077c1d26629d4,36,55),(0x2c6e2bfe77274de0,39,43),(0x2728c05c95b1ab0,39,44),(0x2a8c1fafe56c5a96,39,46),(0x2c97449cb220c90,39,50),(0x4fa2725b1c0817dc,39,51),(0xa14be8c299b679354,43,43),(0x209f162dd87295652,43,55),(0x3db70552374ec1c06,43,56),(0x5ca69b9899cb52066,43,57),(0x97e7e22bfddaab34,46,46),(0x12e2b6dba4167c34da,46,50),(0x4a0396ec51f007860,46,52),(0x918d79094134522b7,46,53),(0x1861d8b6c01b1815c0,46,57),(0x6de9347453ab7cc78,49,49),(0x8a83756b302de6fea,49,54),(0x1730b33d7ba67e8aa6,50,55),(0xf75edd0b18e43e800,51,52),(0x7537d47c902797819,52,53),(0xa98aebc1d310901bc,52,56),(0x55c1ca280682246b6,53,54),(0xb86ef658faa7cfff8,54,54),(0x13738369d3fdb32258,55,55),(0x298ad2c100c149192,56,56)]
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
theorem conclusion : AffineWireTree.Solves t16996 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16996

namespace W113Vega13.C00.N16997
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16997
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16997.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,65876,0x110101000112,[.raw 2 0x35ddfd7 10 0x1390130012c06013602]⟩,⟨2,64420,0x110101001012,[.raw 2 0x35ddf77 10 0x1390201360130012c06]⟩,⟨2,0x2aa45,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x357a0,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,62074,0x110201001011,[.raw 2 0x35fdf75 25 0x1390205350a313230282c012914240a2202192418040d5a15]⟩,⟨2,19508,0x1210010001111,[.raw 2 0x1df7f55 6 0x13702013102]⟩,⟨2,0x1dbe3,0x1001210110100,[.raw 2 0x1f775df 25 0x5350a313230282c012914240a2202192418040d5a15013902]⟩,⟨2,18862,0x1020110101100,[.raw 2 0x1fd775f 25 0xf381e34052e0a2b021f021e08180217061028130132020b04]⟩,⟨2,82718,0x1001010111002,[.raw 2 0x1f7757f 10 0x1360201390130012c06]⟩,⟨2,73304,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,42623,0x121001010011,[.raw 2 0x377ddf5 25 0x132020b040f381e34052e0a2b021f021e0818021706102813]⟩,⟨2,55086,0x1100110121100,[.raw 2 0x17d775f 23 0x53805370533052c0a24021a06180210140b1413013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16997.length) := [(4141,0,0),(8239,0,1),(8380,0,2),(8842,0,3),(8601,0,4),(9160,0,5),(8755,0,6),(9326,0,7),(8066,0,8),(8581,0,9),(8899,0,10),(8473,0,11),(9342,0,12),(3526,1,1),(8380,1,2),(9387,1,3),(9394,1,4),(8025,1,5),(8631,1,6),(9859,1,7),(8751,1,8),(8269,1,9),(9330,1,10),(8853,1,11),(8988,1,12),(0x144733,1,14),(0x51661,1,17),(0x789a1,1,43),(0x1a965a,1,57),(4527,2,2),(8967,2,3),(8310,2,4),(9607,2,5),(8403,2,6),(9106,2,7),(7899,2,8),(7971,2,9),(8711,2,10),(8771,2,11),(9416,2,12),(3300,3,3),(8171,3,4),(8038,3,5),(9549,3,6),(8447,3,7),(9266,3,8),(9516,3,9),(8095,3,10),(0x8792b,3,11),(9755,3,12),(54369,3,51),(0xf8c50,3,53),(0x4129fe,3,55),(4516,4,4),(8515,4,5),(9642,4,6),(8074,4,7),(8937,4,8),(10047,4,9),(7688,4,10),(9202,4,11),(8550,4,12),(3545,5,5),(8127,5,6),(9071,5,7),(9964,5,8),(7792,5,9),(9459,5,10),(8545,5,11),(8829,5,12),(4441,6,6),(8177,6,7),(9245,6,8),(9218,6,9),(8396,6,10),(9166,6,11),(7421,6,12),(3835,7,7),(8809,7,8),(8385,7,9),(8649,7,10),(8259,7,11),(7948,7,12),(3736,8,8),(9170,8,9),(8181,8,10),(8843,8,11),(8961,8,12),(4840,9,9),(8450,9,10),(9300,9,11),(7413,9,12),(4395,10,10),(8230,10,11),(9297,10,12),(4525,11,11),(8287,11,12),(0xce584,11,44),(0x1d6df4,11,51),(1753,11,56),(3592,12,12),(0x1f81bd,12,56),(0x3430b,13,46),(1771,14,24),(39391,14,44),(90085,18,56),(17715,24,39),(77228,24,43),(0x43fea,24,45),(0xea4aa,24,46),(0x13c8bf,24,51),(0x421d0,24,53),(53762,24,55),(7576,24,56),(90054,24,57),(12444,25,53),(40854,30,53),(0x993b4,31,53),(0x60001,33,53),(21040,34,39),(0xba7ad,34,51),(0x31bdd5,35,46),(0x36f06c,35,51),(6560,36,39),(0x5f2d4,36,50),(0xfc0ee,36,53),(36340,39,46),(1682,39,47),(1643,39,51),(25252,39,52),(2727,39,54),(98,39,55),(17673,39,56),(0x966eb,43,55),(0x334d6,43,56),(0x5084c,44,46),(0x4d0a0,44,48),(0x8b5c9,44,49),(0x34c59,44,53),(0x15ce25,44,57),(0x426fd,45,48),(0x5e7ae,45,53),(0x970cf,45,55),(0x30dc8,46,48),(0x273ac3,46,50),(0x30734,46,52),(0x7fd71,46,53),(0x1e8013,46,55),(0x9e7af,46,56),(0xceb1e,48,56),(0xad5b2,49,50),(0x2ee54,49,56),(0x115108,49,57),(0x2b4415,50,51),(0x33f78,50,53),(0x2748d,50,57),(0xdcc46,51,55),(0x8b3f6,52,53),(0x27533,53,56),(0x27f12,54,56),(0xaa2d8,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(68,![20,10,18,-1,6,-35,-8,-22,40,1,-6,14,-29]),(3251,![4,0,8,31,18,-1,-13,-17,5,-11,6,-5,-40]),(526,![7,7,-40,17,-7,30,-1,8,-22,-16,4,-30,5]),(772,![2,4,19,-40,-5,-26,9,-3,20,8,2,-6,13]),(3132,![2,2,40,15,5,1,-7,-17,17,-30,-16,14,-7]),(312,![0,3,-17,13,40,-26,26,-22,22,39,-25,23,-36]),(0x2d002,![3,4,-2,2,-1,-4,1,-2,0,-3,4,0,0]),(395,![8,40,0,-13,-17,26,4,-27,-11,11,-17,-6,-5])]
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
theorem conclusion : AffineWireTree.Solves t16997 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16997

namespace W113Vega13.C00.N16999
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16999
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16999.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xb6487716844a8,0x2101001010011,[.raw 2 0x377ddf5 8 0x138020134020704]⟩,⟨2,0x99d728cebf2f0,0x1101002010011,[.raw 2 0x177fdf5 21 0x138020a35053405320a2d021f0219061814030a11]⟩,⟨2,0x127dfcb6ad2d90,0x110101010002,[.raw 2 0x35dddff 31 0x12f02323823362d3405333c2e0a2d0a2b01270c1f0a1a061804103c035a1b]⟩,⟨2,0xd4c42de75f28,0x121001010011,[.raw 2 0x377ddf5 10 0x132020b040134020704]⟩,⟨2,0x4763f39395368,0x1001010211001,[.raw 2 0x1f77d7d 42 0x13602079d38109b3509b03414f3320e882e02c52d17862c212a6b27642407982101dc190a8a102e8c1b]⟩,⟨2,0xa561baeef4618,0x110011000211,[.raw 2 0x35f5ff5 19 0x12d020a380a34052e0220021d06180a030f0f]⟩,⟨2,0x6ce7b107d5b00,0x1020110101100,[.raw 2 0x1fd775f 10 0x1340207040132020b04]⟩,⟨2,0x2606300119bf0,0x1001100111200,[.raw 2 0x1f5f57f 19 0xa380a34052e0220021d06180a030f0f012d02]⟩,⟨2,0x171ad865519a8,0x1001102111000,[.raw 2 0x1f5f57f 25 0x1e3823371e341e331932052b01270c180a1746035a15012d02]⟩,⟨2,0x11b8d5386bce0,0x1011012001011,[.raw 2 0x1d77f75 8 0x12b020304012c02]⟩,⟨2,0x3c07aafbd8bc8,0x110101200110,[.raw 2 0x35ddfd7 42 0x79d38109b3509b03414f3320e882e02c52d17862c212a6b27642407982101dc190a8a102e8c1b013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16999.length) := [(0x50b7e2d81f95f0,1,14),(0x24125b9dfd6270,3,16),(0x660c6ff5c82120,3,25),(0x23a554c1a80e10,3,30),(0x5ccc3334efc460,3,33),(0x13524e9d535b78,3,44),(0xc0a0b6b0913c0,7,31),(0x437c537232930,7,47),(0x18ed1addc3c230,11,33),(0x30c680e95060c0,11,36),(0x54cb418dcced38,11,44),(0x5e3b6eb0dd7800,11,51),(0x744951b178c0,13,14),(0x15c4ad48962178,13,47),(0x24edbd170dd1d0,13,52),(0xc20cd04b24000,13,54),(0xcef6469be6bc0,13,56),(0x39508fe688b00,14,16),(0xde862ae670640,14,35),(0x712c43ccebc0,14,45),(0x2a08e83eeb3daa,14,50),(0x18e58179082870,15,24),(0x14788d3607f0c0,15,31),(0x2486ff47e4b9d8,15,46),(0x2fd5a531096d8,15,47),(0xceb88776be688,15,52),(0x8efbd36b7cf00,15,53),(0x2a0bf7ddc107e0,15,56),(0x61ab2ace25b30,16,31),(0x32b9eb04e9940,16,45),(0x1061a77a2dcd08,16,52),(0xceb57f9bc3358,16,53),(0x4890be2c19f6e,17,50),(0xc47c4d95bf148,18,45),(0x105c59088f375c,18,50),(0x2d00ff964d7b0,20,53),(0x1ab1ece32faf0,24,25),(0x1a8df0e0df790,24,34),(0x5899a80e1f1a0,24,44),(0xe5c6e2bd6e8,24,47),(0x2b17ee8994f128,24,50),(0x4a8bc78b1af80,24,52),(0xbaf7c250e9be0,24,53),(0xdd2052297fac0,24,55),(0x18ac1d04fec348,25,46),(0x13e36b672f66c8,25,53),(0x3e85336347dd8,25,54),(0xf4f0e9de31ae8,25,56),(0x2ad064bf16868,26,56),(0x641e5c0980730,29,31),(0x291f575f054a48,29,55),(0x54e34dc191a68,30,46),(0x21fd4d4702f4a0,30,53),(0x114ca05d51b408,30,56),(0x2a808dc74bef88,31,45),(0x5032784cb3b90,31,49),(0x34410b7d4e34ca,31,50),(0x791fe1ffbdb08,32,44),(0x368b8c20d5f70,32,46),(0xab8799e2da2a0,33,49),(0x10a52e341cf8c8,33,53),(0x5151bb6459d5e0,34,52),(0x23d79d076107e8,36,47),(0x1fba6997223c30,36,49),(0x158fd0248ca778,36,53),(0x1104fc29516b8,38,46),(0x1ba54fdf84fd6,39,50),(0x26318e7ed0f34,40,45),(0x2f3de285bde0,41,53),(0x1730aa130cd618,44,56),(0x5f88d649cda2b4,45,46),(0xbdb56a65c38b4,45,54),(0x5a10a1b6be8238,45,56),(0x2463a9dd21ccd5,46,50),(0x378520758d9e90,47,47),(0x9cbb29b7741c9,50,52),(0x386ada4fc2fc14,50,53),(0xf28038fe32adc,51,56),(0x2f26f36a804748,54,54),(0x38fe60f824fdd4,56,56)]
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
theorem conclusion : AffineWireTree.Solves t16999 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16999

namespace W113Vega13.C00.N17004
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17004
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17004.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x60700b4b2a8068,0x1000120110100,[.raw 2 0x1fdf5df 10 0x13c022404013a020b04]⟩,⟨2,0x26d9b04cda598,0x1100120110100,[.raw 2 0x17df5df 10 0x13c0224020b06013a02]⟩,⟨2,0x13a8a9fbe580e8,0x110101020011,[.raw 2 0x35ddff5 10 0x12f020104013c020304]⟩,⟨2,0x8e1660d3d278c8,0x110101020001,[.raw 2 0x35ddffd 10 0x12f02013c0203020106]⟩,⟨2,0x28ed88d6d9f838,0x1001010120100,[.raw 2 0x1f777df 10 0x13c02012f0203020106]⟩,⟨2,0x4b024cbd576ed0,0x1001010121100,[.raw 2 0x1f7775f 10 0x13c020304012f020104]⟩,⟨2,0x7220dd24162018,0x20110101100,[.raw 2 0x3fd775f 10 0x138020132020c020b06]⟩,⟨2,0x2c6e4ec0b91f18,0x1020110101100,[.raw 2 0x1fd775f 31 0x53c0f3805360f3405330a2b0a24021f02180210020f020e23190132020b04]⟩,⟨2,0x774986d13c368,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x492b0212bbdfa0,0x1001010211001,[.raw 2 0x1f77d7d 37 0x1360201e13903903502933201e12e322d01e12c042a0b275a21282014136e10460e06871b]⟩,⟨2,0x85199aef11bec8,0x110121001011,[.raw 2 0x35ddf75 10 0x13a0224020b06013c02]⟩,⟨2,0x6efed2ead10a8,0x11021001011,[.raw 2 0x3d7df75 10 0x13a02013c0224020b06]⟩,⟨2,0x18624b716e1408,0x1001020110100,[.raw 2 0x1f7f5df 10 0x13c02013a0224020b06]⟩,⟨2,0x49ad5b65681028,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x5a8815e7f06538,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13702012d020c020306]⟩,⟨2,0x2fb70310b8c098,0x1001102111000,[.raw 2 0x1f5f57f 15 0x13b0137013401330209020b012d02]⟩,⟨2,0x249473f0f01a68,0x110012000111,[.raw 2 0x35f7fd5 15 0x12d02013b0137013401330209020b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17004.length) := [(0xc6e821aadaf6d0,3,16),(0xb13a842f371550,3,24),(0x8d6fef553065a0,11,18),(0x516deea71a8010,11,19),(0xd1a30af8443130,11,26),(0x8e86abdee31850,11,28),(0x46c5cad0380ed0,11,30),(0xc7a9a61ce16890,11,31),(0x1554982db34c3a0,11,33),(0x105b32e4f6e2990,12,13),(0x1511fa702d50a0,13,14),(0x88420e38054e28,13,48),(0x5f35f08b34b168,14,45),(0x5dd8191d7e14d8,14,48),(0x4541c8a3b0c050,14,59),(0x32d77f36575c50,15,52),(0x5b094879718344,16,46),(0x2e1b2cd0590f38,16,51),(0x2bc7e4701541e8,16,52),(0x604839c7e3ab8,17,57),(0x1909675c979ebb0,18,35),(0xd3b560c86dbd4,18,51),(0x522a2e606b9698,19,50),(0x9974cb84fb3bd8,20,51),(0x5b492eb3eff1b0,24,35),(0xa18a48b3e7a90,24,51),(0x1f0c8b770fc9fe4,24,53),(0x11745fa0f28a020,24,57),(0x2ca0b4e69a6740,24,60),(0x7e09b802e9c928,27,53),(0xff09eb49f6675e,28,53),(0xadaa592db4b00c,29,51),(0x2231c3606796cd8,29,53),(0x17c36cc9cea4a30,29,57),(0xe7a4081648b50c,30,46),(0x99d7522fdffa28,30,53),(0x9f9f53ac79560,31,44),(0x64bc155444ed70,31,45),(0xe64bb3296708e,31,53),(0x2d3de79aa37090,31,60),(0x9a217ff05ff740,32,36),(0x1e34c9c33ec3b4,33,53),(0xf280d01101e8fc0,35,36),(0x12f83e2a40dd3ac,35,46),(0x1d37acfc86b9440,35,54),(0x39cfe29bc0d1b8,36,44),(0x50f45ab751be9e4,36,52),(0x1c40f579d02ebc,39,45),(0x107a5ab0eb9a5c,39,51),(0xdf8972e11e367,39,53),(0x751126837de620,43,59),(0xf1f6fd3e878,44,44),(0x14925e35876efe8,44,57),(0x40b5a4c6b91e3a,45,46),(0x20e90aa21470c18,45,52),(0x5e6e4dc9322722,46,46),(0x1866202584f2272,46,50),(0xe4ea393abb9b6f,46,53),(0x9ff52405b70f0c,46,58),(0x5d79b31a4e4064e,46,60),(0x1c80ac254bed60c,47,47),(0x2a42ff3361bb73c,47,50),(0x116ac8b22e364,47,57),(0x4e78b948ead4cc,48,59),(0x740b4d2a18f00,49,57),(0x9b442c5e92e7e8,51,51),(0x195e459147f1104,51,52),(0xf6a034875ae36e,51,57),(0x22e4ee324f51ffa,52,56),(0x23f6d1b376e0342,52,60),(0x1ad9f1f15980968,53,58),(0x147086186939a6c,54,54),(0x299f76fd49ab6cc,54,60),(0x199b2eeb9496c54,55,57),(0x849d2299fcde3c,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t17004 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17004

namespace W113Vega13.C00.N17006
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17006.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x76fba567f60c2430,0x11012000011,[.raw 2 0x3d77ff5 23 0x13d0205340f33052d052c0221021a02180211020e1413]⟩,⟨2,0x14d209c0e77f9724,0x21011000011,[.raw 2 0x3f75ff5 21 0x13d0205390f340a32052f021a0211060f280b1911]⟩,⟨2,0x39eefb597cc27114,0x110201001011,[.raw 2 0x35fdf75 27 0x13c0205390f352d30052f0a2e282c01290a242a180213080d5f17]⟩,⟨2,0xa278ede76d4af28,0x1000102111100,[.raw 2 0x1fdf55f 12 0x13b0134012c06013d020b04]⟩,⟨2,0x2cbb3ebbeeaa36e4,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201330130012e020308]⟩,⟨2,0x47e89c9620ff1f5e,0x110101000112,[.raw 2 0x35ddfd7 10 0x13c0130012c06013602]⟩,⟨2,0x159df3cb8b8f6866,0x1001210110100,[.raw 2 0x1f775df 27 0x5390f352d30052f0a2e282c01290a242a180213080d5f17013c02]⟩,⟨2,0x2704750e7e407872,0x20110101100,[.raw 2 0x3fd775f 12 0x13802013301320130020b08]⟩,⟨2,0x15f372cdce704aea,0x110110201100,[.raw 2 0x35d7f5f 14 0x138020b04023301320130012e08]⟩,⟨2,0x24274341a0593228,0x1001010111002,[.raw 2 0x1f7757f 10 0x13602013c0130012c06]⟩,⟨2,0x21dffcf43539e512,0x1120100111100,[.raw 2 0x17df55f 21 0x5390f340a32052f021a0211060f280b1911013d02]⟩,⟨2,0x32a5736e4f1ffe20,0x1020110101100,[.raw 2 0x1fd775f 29 0xf3805360f340533052d0a2b0a2404180210020f020e23170132020b04]⟩,⟨2,0x17dc7ff4bcbb56b2,0x1001010211001,[.raw 2 0x1f77d7d 35 0x1360203c239039035323201e12e02932d042a0b270182205a1d14131410460e068719]⟩,⟨2,0x1f8fd22a3d466270,0x1001010101112,[.raw 2 0x1f77757 12 0x1330130012e020308012f02]⟩,⟨2,0x7e0d4fc55b94b4e,0x1001102111000,[.raw 2 0x1f5f57f 15 0x13b0137013401330209020b012d02]⟩,⟨2,0x589298c764ac2a4a,0x1102110000,[.raw 2 0x3f5f5ff 12 0x1370201330130012d020308]⟩,⟨2,0x1dcdd31f70729cc8,0x121001010011,[.raw 2 0x377ddf5 29 0x132020b040f3805360f340533052d0a2b0a2404180210020f020e2317]⟩,⟨2,0x70587cb4188675c,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1845b2dca801c540,0x110012000111,[.raw 2 0x35f7fd5 15 0x12d02013b0137013401330209020b]⟩,⟨2,0x2cc6a761223e1450,0x21001010011,[.raw 2 0x3f7ddf5 23 0x13202053605350534021f02180210020f020e0a0b0f13]⟩,⟨2,0xc07e1e7edf9c5ba,0x110101200110,[.raw 2 0x35ddfd7 35 0x3c239039035323201e12e02932d042a0b270182205a1d14131410460e068719013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17006.length) := [(0x1d4df8b4a5cdea48,3,16),(0x652300a72c7077c0,11,17),(0x4158f20f65678e4,11,26),(0x1655dd4c1e18ec40c,11,33),(0x4dcf7acc7f9e49ca,13,59),(0xb75ac08c2186c164,13,60),(0x6c0091cb71df10c,14,14),(0x26bc209437708e1c,14,17),(0x2d915800a93fb144,14,44),(0xafacfdfa423d0c92,14,48),(0x9c09f77954d4da8,14,57),(0x3d26b298ca061aa2,15,52),(0x80a3a1d5714a918,15,60),(0x8fb00a3f33a15b00,16,35),(0x154e3a2b668bcb056,16,45),(0x4dc4e8c28e1ec746,16,52),(0x563f53a92298bb92,16,56),(0x9c5cef43f5347480,17,44),(0x81770322961c8bf8,17,51),(0xb9bc82e610cf09fa,17,57),(0x84d73d08e606954,18,51),(0x818309cd9af024ec,18,57),(0x33f6f99548578134,19,50),(0x20e0b652b85add0a,19,57),(0x8ace2b623b4a0548,23,53),(0x285293fa5a27106b4,24,35),(0x7b68b0a657c50f2,24,52),(0x2ac621a8c9f2d788,24,53),(0x33f053e85b5d38b8,25,34),(0x122619b9fa787750,26,57),(0x1a55dc392c853c500,29,44),(0x1bc4e7b11999d152,29,59),(0x255887dd58e8c980,29,60),(0x73c2fdee89d058ca,30,46),(0x4f02b359273b5ff8,31,47),(0x1007814661c44b1e,31,53),(0x4a737b5bb9128d30,32,36),(0x235a456898955218,32,46),(0x55e0a2c04b55b718,32,57),(0x2bc5eaab856865e8,32,60),(0x3bc093838167f48c,33,45),(0x362b962763b6d456,33,57),(0x5a392b10918d8316,33,60),(0x6c12a2ec6623b7c4,34,51),(0x15cb2dfb1966008a0,35,46),(0x45951e57495a61af0,35,51),(0x1cb546a2e568d46b2,35,54),(0x3c3ef193f8a9b323e,36,52),(0x21605d0a2e881e99d,44,48),(0x32d8cac86afef223,44,52),(0xd950f0bbdd419515,45,48),(0x15119a2a0013819a4,45,52),(0x47fe0e54b4e84dad,45,60),(0x8e9baf09b1813276,46,46),(0x95438f5fc923922c,46,50),(0x5b5fa36f03756496,46,53),(0x82111b5ca3ce2eea,46,55),(0x2b0b8f5c412661dd,46,56),(0x1380622ffd5163f41,47,47),(0x91c2402b1b281e48,48,59),(0x25e65f294c867686,49,55),(0x1121b35a69eebab47,50,59),(0x26011b29971c2e8a,50,60),(0x18d25b3f600b2d230,51,52),(0xb8fa30b36981ceb8,52,52),(0x1b7846ef95c854f6a,52,57),(0x11873a78910413cff,53,55),(0xe75837dcc72f7f5d,53,56),(0x1cc683cc8841a0053,54,54),(0x41344e4867c4840c,61,61)]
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
theorem conclusion : AffineWireTree.Solves t17006 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17006

namespace W113Vega13.C00.N17007
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17007
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17007.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0x13371628bbdd9742e4e0cc3c,0x11011000211,[.raw 2 0x3d75ff5 23 0x53a053705340a32052e0a2d021f0418040e1413013d02]⟩,⟨2,0x35ebd8d966eca061a33fc4f8,0x11011020011,[.raw 2 0x3d75ff5 8 0x132020704013d02]⟩,⟨2,0x3b93932e2b13a9c8a812ff0,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013d02]⟩,⟨2,0xef651f130b127e383cb1e3c,0x1100200111100,[.raw 2 0x17ff55f 21 0x13d020a3a0535052e0a2b1424041d021b04181411]⟩,⟨2,0xfe626d5e43f7e649eca8004,0x1100100121100,[.raw 2 0x17df75f 8 0x13d020132020704]⟩,⟨2,0x862728d2b7ebe1df2f6cc0a,0x1100100112100,[.raw 2 0x17df5df 6 0x13d02013a02]⟩,⟨2,0xdc7fe3d8ab0922e6f088408,0x1100100111200,[.raw 2 0x17df57f 23 0x13d02053a053705340a32052e0a2d021f0418040e1413]⟩,⟨2,0x48c86f6b2e45935d43096168,0x110101010002,[.raw 2 0x35dddff 29 0x12f022d3d193c2d3b193619340a30462e01270a230416080e0a035a19]⟩,⟨2,0x37b7be9807d329a4489de0cc,0x110201001011,[.raw 2 0x35fdf75 25 0x13c02053d053705352330052e1e2c01290a241c18040d4615]⟩,⟨2,0xe244619ea9d6425097146ea,0x1002100110100,[.raw 2 0x1fdf5df 12 0x13d0137013006013a020b04]⟩,⟨2,0x1c2a08af3ab5191569f370fc,0x110101001012,[.raw 2 0x35ddf77 10 0x13c0201360130012c06]⟩,⟨2,0xa0a609c4400cea80183f1a,0x1001210110100,[.raw 2 0x1f775df 25 0x53d053705352330052e1e2c01290a241c18040d4615013c02]⟩,⟨2,0x124470f7e716e26aaf295538,0x20110101100,[.raw 2 0x3fd775f 12 0x13802013301320130020b08]⟩,⟨2,0x2a5ef3600471e652987b6d30,0x120110101100,[.raw 2 0x37d775f 12 0x138020b0401330132013006]⟩,⟨2,0x17f0f6d242cd909fcdf4acaa,0x110101000112,[.raw 2 0x35ddfd7 10 0x13c0130012c06013602]⟩,⟨2,0x26a895ccb522e4256f2c408,0x110110201100,[.raw 2 0x35d7f5f 14 0x138020b04023301320130012e08]⟩,⟨2,0x21c811da69a05d35c41f3bb4,0x120100111100,[.raw 2 0x37df55f 12 0x13d01380132020b08012b02]⟩,⟨2,0x27945454266e66286647a416,0x1001010211001,[.raw 2 0x1f77d7d 35 0x1360203c239039035323201e12e02932d042a0b270182205a1d14131410460e068719]⟩,⟨2,0x9f837e0352879c4aecc21a0,0x1001010110102,[.raw 2 0x1f775df 10 0x1360130012c06013c02]⟩,⟨2,0xf73ac2f8a37d6b72d35d494,0x1102110000,[.raw 2 0x3f5f5ff 27 0x137020a3d053c0f3b05360f3405331e2d0210060e020d1e032317]⟩,⟨2,0x9ab961e80334486779b706,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x16cb28f1a602898850815cac,0x110011001211,[.raw 2 0x35f5f75 12 0x12d020304013d0137013006]⟩,⟨2,0x120a9120387b27332b9372c2,0x1001100111200,[.raw 2 0x1f5f57f 12 0x13d01370130020308012d02]⟩,⟨2,0xb1ad683a7215385dfb995ca,0x110012000111,[.raw 2 0x35f7fd5 15 0x12d02013b0137013401330209020b]⟩,⟨2,0x1c28b1aa1dd962c696651678,0x1121001010011,[.raw 2 0x177ddf5 12 0x13301320130020b08013802]⟩,⟨2,0x11534efc33ad2d17c5a68632,0x1001100111002,[.raw 2 0x1f5f57f 14 0x13d013c0137013601300a012d02]⟩,⟨2,0x19ce6bf3cbba82ebec98b94,0x121001010011,[.raw 2 0x377ddf5 29 0x132020b040f3805360f340533052d0a2b0a2404180210020f020e2317]⟩,⟨2,0x202a759433b0d94820d251a,0x1021001010011,[.raw 2 0x1f7ddf5 12 0x13301320130060138020b04]⟩,⟨2,0x6e263995fed3740a60528c6,0x1001001210011,[.raw 2 0x1f7ddf5 14 0x23301320130012e080138020b04]⟩,⟨2,0x10c829e17748483e2d671eea,0x1101001210011,[.raw 2 0x177ddf5 14 0x23301320130012e020b0a013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17007.length) := [(0x22359b0a9fb9142b7af7f0c,13,24),(0x9edb3f04a23ff9e6d7b77a7a,13,59),(0xda693ede616161a1149d782c,13,60),(0x4817b04d5c311a868b700d74,14,14),(0x1743ff799b8d0d4266913a4,14,24),(0x2e7f875a913e6880c2c6d5b2,14,48),(0x306611b4263510659da912ce,14,57),(0x6c3f79b8d59382cd8d91d14,15,60),(0x5d472e7adc2370c1895af16e,16,52),(0x2184ea6184dc59b05c82aaaa,16,56),(0x447ac305516ea88678f88be6,16,58),(0x3ced7fe4b6b2c1194ae2b234,17,57),(0xd5faeab392ab1573f9f7181a,17,61),(0x5029c388c48a0222e5b18e82,19,44),(0x6525c3b261328b5ea004c170,19,50),(0x7b101720e144056eb2cf7844,20,53),(0x72a2fb24797770127f284006,22,45),(0x75ce883253430a5a25028838,22,59),(0x99187d57c08466af9d47050c,23,50),(0x785d0686492ec88db8deaea2,23,53),(0x291362795229affea07648c,24,38),(0x5be830b0bd1ba5c85aae3456,24,53),(0x954f3cc21450647883fc7940,25,35),(0x479aba3746e780f34d0afcbc,25,46),(0x2c06ab3115469ce0212080f6,25,50),(0x69535b020771c787828352f2,25,52),(0x281196164cecbbf3804c44fc,26,54),(0x9063fd80539f4b7f49d452,28,59),(0x9d5938cbdd6933271599864,29,29),(0x561a5de07b0cbe349fb2e706,29,44),(0x415e76e95f694d85e0f6506e,29,47),(0x1dae2bc55fdaae4a5391ecac,29,49),(0x704be34f60e00ca0a65d207c,29,59),(0x74aaa6c593c6b9ceba1fe306,30,46),(0x259f03b636187a8ea5a57a64,30,60),(0x91852e86e4ecb004bc10d2a4,31,53),(0x4052f10f68e008cf9eb2b738,32,36),(0x4adc3c433a636b16ff410fa8,33,53),(0xaced90ac5e088341d1c2abb2,33,60),(0x9433ff094497d14c1636408,36,40),(0x4e5aac76f428de04e8cf897,38,46),(0x6ab5fc83eb3a41ee0225901,38,55),(0x2603d4cd742cbe6788313b5,38,61),(0x30b9559129130fc2c2425b,39,39),(0x53761329334217180948ee,39,46),(0xbaad72d6ceb61ff1a8d282,39,48),(0x127f9da1c599ad5114dbd1c9,39,50),(0x75f605827dec6fd277c7f21,39,55),(0xd0d361bc32f6835a3d6d18,39,57),(0x41c77baf20dd9bacbae6205,41,58),(0xe8e635463af1cbf75fd0981,42,45),(0x118de874eb5ec23d99461127,42,50),(0x61b1a5ccda796a984cf25d3,42,55),(0x14aad78ac129577a08f6bac2,46,46),(0x517f639f761069e09d5684d3,47,47),(0x467a3cbc2066c269549655df,49,49),(0x4d2ffcdb260360c5348dfe13,52,52),(0xc1e7e5b6b8a3c253fe73582c,53,56),(0x39e1bbbc54b7b4ee86694a37,53,57),(0x111e59c09a411f6ca14e556bd,54,54),(0xdacb74f62e2166002e6877f2,56,56),(0x516274358faad0b71cce6eef,58,58)]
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
theorem conclusion : AffineWireTree.Solves t17007 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17007

namespace W113Vega13.C00.N17009
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17009
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17009.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x6c0b59a76c184e38,0x1100100121100,[.raw 2 0x17df75f 8 0x13c020132020704]⟩,⟨2,0x601ceba36388e2a28,0x1100100111200,[.raw 2 0x17df57f 23 0x13c02053a053705340a32052e0a2d021f0418040e1413]⟩,⟨2,0x82d09b499fcd228a6,0x1002100110100,[.raw 2 0x1fdf5df 12 0x13c0137013006013a020b04]⟩,⟨2,0x1184131b20fc880e8,0x110110201100,[.raw 2 0x35d7f5f 16 0x138020b04013c01330132012e012b0a]⟩,⟨2,0x70efae4dbd47fdb96,0x1001010211001,[.raw 2 0x1f77d7d 27 0x136025a3b0f390f350a32052e0f2d052c04272221201902137317]⟩,⟨2,0xec59daab201e5cf70,0x20110101100,[.raw 2 0x3fd775f 12 0x13802013c0132012b020b08]⟩,⟨2,0x5b5c46546f93a10d2,0x110101010002,[.raw 2 0x35dddff 12 0x12f02023c013a012e012b08]⟩,⟨2,0x153bcb13476e9210,0x11011002011,[.raw 2 0x3d75ff5 6 0x13a02013c02]⟩,⟨2,0x6a2246a06097254ca,0x11011020011,[.raw 2 0x3d75ff5 8 0x132020704013c02]⟩,⟨2,0x65a78388dfd2dc8c,0x11211000011,[.raw 2 0x3d75ff5 21 0xa3a0535052e0a2b1424041d021b04181411013c02]⟩,⟨2,0x52c15275e03f4dc36,0x1001102111000,[.raw 2 0x1f5f57f 12 0x23c013a0137012b08012d02]⟩,⟨2,0x2f936b44383f8d5b6,0x1001001210011,[.raw 2 0x1f7ddf5 16 0x13c01330132012e012b0a0138020b04]⟩,⟨2,0x2acd187431cadde98,0x110011001211,[.raw 2 0x35f5f75 14 0x13c013a012d06013c0137013006]⟩,⟨2,0x8544c5f40802e34ba,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d02023c013a0137012b08]⟩,⟨2,0x1081e34b6d69c5bf8,0x110101200110,[.raw 2 0x35ddfd7 27 0x5a3b0f390f350a32052e0f2d052c04272221201902137317013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17009.length) := [(0x8596088920be2c2cc,1,31),(0x1c2abbb93d984113d8,3,51),(0x1851f53f42a861cd2e,7,46),(0x1333155103df159c82,11,55),(0xe9b8fab1c6f3d0a16,13,46),(0xe56dcb33ed13690fc,13,58),(0x16a3485093ec36858,14,14),(0x1692763ae282837c46,15,58),(0xfd3fd276d8c704624,16,45),(0xefb51a8ee39e5a4da,16,56),(0x87daba0aba310304e,16,58),(0x3bd16f77b609844be,18,50),(0x989681dd994609d4e,18,55),(0xa16b48887c485347e,19,55),(0x16faed9fefd856d44a,23,57),(0x1dc8daee3a2a54ab3c,24,35),(0x62bdb4ba69fe8d9f8,24,43),(0x77e72ea15a4ff089c,24,52),(0x5e6b10563fa49bdc0,24,53),(0x1235895af027406760,24,57),(0x3e17b3be86e404659a,24,59),(0x4b5215194b98710c,25,48),(0x296442c768f830158,25,52),(0x11e6ba0f4a14ff12a,25,57),(0x15f372ab44655173f6,25,58),(0x15b183359aad1cd14,29,29),(0x14620f6baf6422510,29,44),(0x156ef75ec17361eea,29,45),(0x36aaa5eb11821556c,29,46),(0x1a14c097ad70d97c78,29,50),(0x234ed00c2557c31afc,29,60),(0x38999287ba9f7224a,31,49),(0x5237f9c11b7809ba4,31,53),(0x2f6ca7fbf27deb6cc,31,57),(0xd676f0ace5f270472,31,59),(0x514cbfac4c813b09c,32,36),(0xf10baf711395503a4,33,36),(0x1e25c55df3d4838b44,35,36),(0x480811afe0c4ee82,35,39),(0x3bb6de062473304d50,35,52),(0x42c72aac49e85fd94,35,58),(0x1ddcefe889d078c512,36,46),(0x622b3baf25dfb79de6,36,47),(0xf77092460e1f4dbc1e,36,50),(0x6d7a1bf0211e74b4d0,36,54),(0x3dd5b50c02df112ed2,36,56),(0x586e9d642ce89e9610,36,59),(0x1067dfb607f0b7993,39,45),(0x3551538509040c5d2,39,50),(0x7d0c6a277c835fe4,39,53),(0x32b2dab3580ba7851,39,57),(0x1308a3ba814116913,39,59),(0x725820b78ddbbb1be,44,59),(0x24c5423843aa77fd97,45,46),(0x1f2d87604c017ac6ec,45,48),(0x267d24411ed3d7875,45,59),(0x19cab43242478d9baa,46,46),(0x26fc67c39911e16c18,46,55),(0x36ffd0b16e76cc70a7,46,56),(0x1d265d42acaa4c607d,46,57),(0x17522e876053a52d5a,48,48),(0x19b76f6bf172fb7d8f,48,50),(0x2cd438cfa2d90eeef,49,58),(0x1ad250a16453a43fc6,51,52),(0x26dc7c01be5a97c67b,51,57),(0x11d09d4264b68c8bc4,51,59),(0xf05f4625df2b9db45,51,60),(0x8128adf9c1155cbde,52,57),(0x104f71f15e8a0c42c4,53,55),(0x340d77d16b41143fc,53,56),(0x4863cd67b3d17b51ea,53,58),(0x2a846b196625d20fc8,53,59),(0x3e7a967a661eaeb97b,54,54),(0x12f019fdbc8de61c11,54,58),(0x1a7184557a549ac00c,55,58),(0x10e1ff9ce146d54fc4,57,57),(0x39d38270aeaf6c783f,58,58)]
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
theorem conclusion : AffineWireTree.Solves t17009 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17009

namespace W113Vega13.C00.N17010
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17010
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17010.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x46e67ed,0x1100102111100,[.raw 2 0x17df55f 23 0x5340f33052d052c0221021a02180211020e1413013c02]⟩,⟨2,0x2b478e6,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x820de76,0x1001010211001,[.raw 2 0x1f77d7d 27 0x136025a3b0f390f350a32052e0f2d052c04272221201902137317]⟩,⟨2,0xa84d7f2,0x20110101100,[.raw 2 0x3fd775f 10 0x138020132020c020b06]⟩,⟨2,0x24e272d,0x1020110101100,[.raw 2 0x1fd775f 29 0xf3805360f340533052d0a2b0a2404180210020f020e23170132020b04]⟩,⟨2,0x9e1d135,0x21011000011,[.raw 2 0x3f75ff5 23 0x13c020a3b05390536053402210211020f040d0a030f13]⟩,⟨2,0x43674ad,0x11012000011,[.raw 2 0x3d77ff5 23 0x13c0205340f33052d052c0221021a02180211020e1413]⟩,⟨2,0x1d4461f,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x25201aa,0x1110210001111,[.raw 2 0x15f7f55 12 0x1300224020b020308013702]⟩,⟨2,0x8e6155f,0x1001102111000,[.raw 2 0x1f5f57f 10 0x137020c020306012d02]⟩,⟨2,0x2407d4a,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d020137020c020306]⟩,⟨2,0x21eeb44,0x110101200110,[.raw 2 0x35ddfd7 27 0x5a3b0f390f350a32052e0f2d052c04272221201902137317013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17010.length) := [(0x38d7a,0,0),(0x7246a,0,1),(0x7222b,0,2),(0x72259,0,3),(0x71dd3,0,4),(0x72640,0,5),(0x72753,0,6),(0x71d50,0,7),(0x71e3e,0,8),(0x72665,0,9),(0x7213d,0,10),(0x72223,0,11),(0x720f7,0,12),(0x39249,1,1),(0x72652,1,2),(0x7238c,1,3),(0x72230,1,4),(0x71c79,1,5),(0x7205d,1,6),(0x7228b,1,7),(0x721e7,1,8),(0x72146,1,9),(0x72499,1,10),(0x72273,1,11),(0x72274,1,12),(0x16be0ac5,1,24),(0x2cd445d3,1,46),(0x39159,2,2),(0x72277,2,3),(0x72150,2,4),(0x71e1c,2,5),(0x72032,2,6),(0x72647,2,7),(0x72274,2,8),(0x71ef4,2,9),(0x724f2,2,10),(0x721c6,2,11),(0x7222e,2,12),(0x390c6,3,3),(0x72275,3,4),(0x72073,3,5),(0x72278,3,6),(0x7218c,3,7),(0x7216d,3,8),(0x72257,3,9),(0x721fc,3,10),(0x72212,3,11),(0x72265,3,12),(0x43049a16,3,15),(0xc09bab8,3,16),(0x4dbeed89,3,24),(0x40fd7cfe,3,25),(0x8eed9f52,3,36),(0x9ea537e9,3,45),(0x136d588e3,3,51),(0x2ccc7ba7,3,54),(0x142db1c7,3,56),(0x38fc8,4,4),(0x725e4,4,5),(0x72534,4,6),(0x71d81,4,7),(0x72044,4,8),(0x72574,4,9),(0x720c8,4,10),(0x721f8,4,11),(0x71f54,4,12),(0x391bb,5,5),(0x71f47,5,6),(0x72229,5,7),(0x7255c,5,8),(0x7209e,5,9),(0x71edf,5,10),(0x72191,5,11),(0x7207e,5,12),(0x38eb3,6,6),(0x7243b,6,7),(0x7272f,6,8),(0x71e50,6,9),(0x7226c,6,10),(0x72144,6,11),(0x71dfe,6,12),(0x39186,7,7),(0x71b7d,7,8),(0x72335,7,9),(0x72377,7,10),(0x722af,7,11),(0x72a25,7,12),(0x8c64789,7,46),(0x38f6f,8,8),(0x726dc,8,9),(0x71fd7,8,10),(0x7223d,8,11),(0x72148,8,12),(0x38fe2,9,9),(0x72122,9,10),(0x72178,9,11),(0x71cd0,9,12),(0x39208,10,10),(0x7222a,10,11),(0x7254c,10,12),(0x3911a,11,11),(0x72192,11,12),(0x13012402,11,24),(0xb487b31d,11,45),(0x53f6213,11,52),(0x10693a76,11,56),(0x274b5aed,11,57),(0x39328,12,12),(0x2edd783a,12,24),(0x11225c9f,12,54),(0x9466c0,13,46),(0x3bc2af8,13,59),(0xec0ba4a,14,57),(0x16ea76fa,15,57),(0x2a14351,16,46),(0xf6bcc66,16,57),(0xb5ab422,17,51),(0x599e11f,17,57),(0x61c8c4c,18,57),(0x155b40ff,24,35),(0x87a5c0a,24,45),(0x3c72907d,24,46),(0x17a5bc38,24,50),(0xa413861,24,51),(0x11cfeb29,24,53),(0x1f467b34,24,59),(0x1c8b045,26,57),(0x106ded7f,29,45),(0xa21dc33,30,59),(0x126a951f,31,57),(0x1732a892,31,59),(0xc9d544,32,59),(0x2e7ed36,33,36),(0x3d3ee1fc,35,46),(0x1865b43f,35,48),(0x1b3b842e,35,57),(0x66440fe5,36,45),(0xbe29af,36,47),(0x79157a23,36,50),(0xc696b82e,36,54),(0x671f1208,36,59),(0x15e7126,39,45),(0xda993a,39,50),(0x2f29ee0e,44,48),(0x16fe08,44,52),(0x19e22a11,44,57),(0x2e9846ea,44,59),(0x73f1cac,45,48),(0x68f0d5b,45,59),(0x68f7889,46,51),(0x116048eb,46,54),(0x1962ca8f,46,60),(0xfd8286a,48,54),(0x2e924b5,50,51),(0x1dce08f2,51,52),(0x4cd52fe3,51,55),(0x415a0fb1,51,57),(0x30dc357c,51,59),(0x2f64b804,52,54),(0x4ae1bf71,52,57),(0x1d3e95de,53,59),(0x50e402e,54,54),(0x324f789d,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(56933,![40,-16,14,0,23,-28,-23,6,13,-10,1,2,9]),(0x13c834,![13,15,-7,0,20,-6,12,-34,16,18,-12,1,-40]),(0xa5135,![9,-36,-27,0,17,40,-19,2,-7,22,-36,18,8]),(0x43c10,![29,2,-27,3,20,-14,-37,39,40,-37,7,-7,-29]),(0x14aebf,![25,-31,-2,2,28,-2,-17,11,-16,8,-19,12,40]),(0x12e47e,![18,35,-14,-23,40,-23,26,-23,6,13,-20,1,-6]),(0x5a3f9,![6,36,33,10,-5,-40,-9,19,-14,-5,23,7,22])]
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
theorem conclusion : AffineWireTree.Solves t17010 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17010

namespace W113Vega13.C00.N17012
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17012
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17012.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x189fcf0d1dbdc61227d88,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13b02012b020b04]⟩,⟨2,0x165f459aec42c1f7655574,0x1000100121100,[.raw 2 0x1fdf75f 10 0x13b020132020b020706]⟩,⟨2,0x9cd8c12d90af8c6721fb4,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13b02012d020904]⟩,⟨2,0xc933c7e91e4fb431f650,0x1100100110200,[.raw 2 0x17df5ff 12 0x13a0201370130012d040308]⟩,⟨2,0x4e18bbd76266b392eac98,0x1000110121100,[.raw 2 0x1fd775f 10 0x13b0207040132020b04]⟩,⟨2,0x151d8837f789cf9506e28,0x1100110120100,[.raw 2 0x17d77df 10 0x13a0207040132020304]⟩,⟨2,0x8e0c97e1e3b39e69e0d74,0x1020110101100,[.raw 2 0x1fd775f 29 0x53b143805360a3405330a2b0a2402180210020f040e23170132020b04]⟩,⟨2,0xb14eecb7439c482697bf4,0x1001010211001,[.raw 2 0x1f77d7d 38 0x1360202933a02933903c23502f73202932e02932d082a16276e215020281e2813281008811b]⟩,⟨2,0x1c95ebaf12467e8f8ce28c,0x20110101100,[.raw 2 0x3fd775f 12 0x13802013301320130020b08]⟩,⟨2,0x234f6e6bb972633b27604,0x111011020011,[.raw 2 0x3575ff5 10 0x132020b020706013b02]⟩,⟨2,0x4d5291c415a7927ec3380,0x1001010100112,[.raw 2 0x1f777d7 12 0x1330130012e06012f020304]⟩,⟨2,0x7a6f212b66899bc0d7e94,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013b02]⟩,⟨2,0x6ccec65395147e7253cc8,0x1102110000,[.raw 2 0x3f5f5ff 12 0x1370201330130012d020308]⟩,⟨2,0x52cc562445a1d322e80,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x1370133013006012d020304]⟩,⟨2,0xa6f67b67121d3dca44634,0x1001102111000,[.raw 2 0x1f5f57f 17 0x13b01370133012b02090203020d012d02]⟩,⟨2,0x4a082ee9bb71499572d24,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201330130012e020308]⟩,⟨2,0x2cf8abc2a39a3f5fbc4d0,0x1001001210011,[.raw 2 0x1f7ddf5 14 0x23301320130012e080138020b04]⟩,⟨2,0x134a8399225049545721c,0x110011001211,[.raw 2 0x35f5f75 17 0x12d020304013b013a013701300209020b]⟩,⟨2,0x990a435083e5535d45d30,0x110012000111,[.raw 2 0x35f7fd5 17 0x12d02013b01370133012b02090203020d]⟩,⟨2,0x2978411c7448b4b1d6f20,0x11001021011,[.raw 2 0x3d7df75 10 0x132020304013a020704]⟩,⟨2,0x510f0ae200a496672c4ec,0x121001011011,[.raw 2 0x377dd75 14 0x132020b020306013a0138012b06]⟩,⟨2,0x2f9b5af46a473ed80b940,0x111001020011,[.raw 2 0x357dff5 10 0x132020b04013b020704]⟩,⟨2,0x40ae36a0b2a122500a6ac,0x10101200110,[.raw 2 0x3dddfd7 44 0x10823902c5380bf53707e83508e53409e2324b3003902e10822d01c82b122a252701a01f179f1b0136020b04]⟩,⟨2,0x40508fd5e89cebf87dd20,0x110101200110,[.raw 2 0x35ddfd7 38 0x2933a02933903c23502f73202932e02932d082a16276e215020281e2813281008811b013602]⟩,⟨2,0xc4095bcad4beb0cc6fdc,0x1110210000111,[.raw 2 0x15f7fd5 12 0x1300224020b060137020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17012.length) := [(0x3dd4cd1ba5e56c5bde848,3,30),(0x8477bf3f8421892c9c7e70,3,33),(0xe821caf8cc5df1e6d0840,3,38),(0x14da19327ea0d0113bb70c,3,39),(0x1bb390a875702c20e829e4,3,41),(0x2f2a42a93d34d2dc3d6b00,13,43),(0x5e2691105393efd782d8,14,14),(0x7a5858c25bd571452908,14,39),(0x57deaa7ab5fefb4caa980,14,51),(0x6d6216eddcdf962015ad0,14,58),(0x72374b68a5bcb10d0af4,15,54),(0x5d27b894209ad55f65484,16,45),(0x582017c91e925a8c11530,16,56),(0x804caa35bd4c0b4b9e78,17,39),(0x138dd84b6be996f4dfaebc,17,58),(0x483360fdcf0671dcab380,18,45),(0x756b9c1ebffa3243f8fa4,18,50),(0x4ed0965a20b594523173c,18,55),(0x9b09512cf87ba46f11fe4,19,50),(0x78e0b287862a4f952285c,20,46),(0x15b615602d720e9eb0b4bc,20,59),(0x1c7d8467645e229b6f2970,22,36),(0xa291b64f963c72764743c,22,59),(0x10752f5d352d236db4544c,23,46),(0x89aa5854118c396b2ee2a8,24,35),(0x34273208d14062d44cfd18,24,46),(0x2523c75121ca36bca4bfec,24,52),(0x159b415c6a99f6d897c06c,24,53),(0xd2334f78ad87e884cfd94,24,59),(0xbff64beeb25b97ccd4234,25,53),(0x28aa908742daadd8b5840,25,54),(0x36d64d84b831e2841b32f0,26,59),(0xc59701c327f5864e6ef82,28,46),(0x14284f1126d908b26ced44,28,59),(0xc69899cb72aee63a7b190,29,29),(0xc21967eb3ea1f3f1d6220,29,33),(0x76cf9f2d10edabfe98038,29,50),(0x2dd6afb73af02082e7825c,29,55),(0x1f9f8dcbb99f0dbc53b660,30,46),(0xc1dfaa9b5a5b3ee5ed654,30,53),(0x29642f517f5c6739f184e0,31,34),(0x17f8002c31835e524188b2,31,46),(0xd57ff1e6a372c2d039a8f0,32,36),(0x485db425d9b5e42546c44,35,39),(0x2b7dbbe235f1d7ecd62580,36,50),(0x3ee8ea55f92032a54646,39,39),(0x6c5d06f19e81381bf0930,39,45),(0x18d13b9e03fa272fc5325,39,46),(0xac516d7e66d020efa6c12,39,50),(0x1edee89216909411e00ca,39,53),(0x3fed2814eab92cf07c238,39,58),(0x7f6e31ab17dfd943f25d8,39,59),(0x15033401ba3287e3070a2,40,53),(0x3f76507a1b329bac0ed2c,41,46),(0x241cc866d8f7da4e5b276,41,53),(0x3c694d49f7dedad2f0e64,42,46),(0x114174595d38156148610,42,53),(0x1c3dbb67156e759c8eac08,43,50),(0x9c02698a6f85348005fe24,45,48),(0x140ec87cf3344bc3aa63fd,46,46),(0x2092b733c7cedebddee394,46,55),(0x20d3176d45edc9538626a8,46,56),(0x150592c13c3de40bc35370,53,55),(0x4befa80179b7b7742e5b48,53,56),(0x55b60fdff0e2f7e1506bfa,54,54),(0x90caafa8ded443010ad1a,55,55),(0x305ffa7bf802aa84b3e66c,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t17012 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17012

namespace W113Vega13.C00.N17013
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17013
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17013.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x6f35e7afc8b20f3480,0x1002100110100,[.raw 2 0x1fdf5df 14 0x13a01370130020308013b020304]⟩,⟨2,0x13cc5ea0dacbbc38bec,0x1002100111100,[.raw 2 0x1fdf55f 12 0x13a01370130040308013b02]⟩,⟨2,0x9b737ad049e675af9e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x13a020304013b02]⟩,⟨2,0x18e8567134a0ac0ffec,0x1001010211001,[.raw 2 0x1f77d7d 38 0x1360202933a02933903c23502f73202932e02932d082a16276e215020281e2813281008811b]⟩,⟨2,0x2d285ef659e7093d628,0x20110101100,[.raw 2 0x3fd775f 12 0x13802013301320130020b08]⟩,⟨2,0x34fce7af0cc2fcec7e,0x11011001211,[.raw 2 0x3d75f75 12 0x1370130012d040308013a02]⟩,⟨2,0x2e3dc3c18b9fc0e96a,0x211011001011,[.raw 2 0x3d75f75 8 0x13b020304013a02]⟩,⟨2,0x726b4b1bcea8d58bd8,0x112011000011,[.raw 2 0x35f5ff5 12 0x13b02013a01370130040308]⟩,⟨2,0xb11023ce2fdfbfdc60,0x110011001211,[.raw 2 0x35f5f75 14 0x12d020304013a01370130020308]⟩,⟨2,0x6d9e81e13616338476,0x112011001011,[.raw 2 0x35f5f75 14 0x13b020304013a01370130020308]⟩,⟨2,0x15b0135fcb99868c6,0x1001010100112,[.raw 2 0x1f777d7 12 0x1330130012e06012f020304]⟩,⟨2,0x2f7c98ae80d49dc6e,0x1001010101112,[.raw 2 0x1f77757 12 0x1330130012e020308012f02]⟩,⟨2,0x11413ddefe7ca43df52,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201330130012e020308]⟩,⟨2,0x53e423feb3d5cc65a6,0x1102110000,[.raw 2 0x3f5f5ff 12 0x1370201330130012d020308]⟩,⟨2,0xbf6c8723cff71aae8,0x110101200110,[.raw 2 0x35ddfd7 38 0x2933a02933903c23502f73202932e02932d082a16276e215020281e2813281008811b013602]⟩,⟨2,0x1eb9b827a163e5319c,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x1370133013006012d020304]⟩,⟨2,0x85191581a9c8a905f2,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13701330130020308012d02]⟩,⟨2,0x1042bdc871fca9188e8,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d02013701330130020308]⟩,⟨2,0x15d2fc6e5669bdf77a,0x1001001210011,[.raw 2 0x1f7ddf5 14 0x23301320130012e080138020b04]⟩,⟨2,0x2f66f77b55216d09d6,0x1101001210011,[.raw 2 0x177ddf5 14 0x23301320130012e020b0a013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17013.length) := [(0x8cab7f964efe8b70ba8,3,30),(0x2df80d9667e9cae9dc8,3,31),(0x44846a90f4e7e7ea50,3,33),(0x1468849516982fcbcca,3,38),(0x3124e9085b2fbc692c,3,40),(0xa7ab1a560bc76b88d0,3,41),(0x618157bfbe24e1553c,15,46),(0x20d5a88c12818bf75e0,16,35),(0x1e14f2dff2f25317a,16,45),(0x2ddf4a6b7d9fd731878,16,56),(0xc80f3e58b0c4aa2e5c,17,57),(0x16c17bef24b06f1447e,17,58),(0x2dbd57e5b296c760f98,18,50),(0x1b4b69c1f2fa522598c,18,57),(0x7cc38bae8422a921e6,18,58),(0x213675e186be54991ae,19,58),(0x456bd523b9b9a296fcc,24,46),(0x33a568b90d0402fbbb8,24,50),(0x73136d8380adce0ae00,24,52),(0x4a4380d6bb221704d10,24,53),(0x43c7725a0e340cb4afc,24,57),(0x152223041400d2c8b8c,24,58),(0x25a122fc903b46e8286,25,46),(0x29051a708598d67582,27,58),(0x31030c03cc5d489c64,29,33),(0x5e089a1a595cb02f22,29,44),(0x3b19f33ccd6f0dbcbfa,29,50),(0x11cca8563e0e43964bc,29,55),(0x330d0452879deda2554,29,58),(0xa423b986614b1f68a0,30,46),(0x8fe904f9ff805b3950,30,57),(0x390d341a7bc20a09ee8,31,53),(0x128187598fb4a5c149a,31,57),(0x3019c9b91e4cfa34daa,31,58),(0x431cbe10f340b4fc2e4,32,36),(0x7d2c068f794d2c10f4,32,57),(0x53f4f31e98466eb0ee4,33,36),(0x1cb26301f3e3094b37a0,34,36),(0x217060a3d3771af69a,35,39),(0x1e29ba6f053c098d5e8,35,43),(0x8871fb81c456cd9c5b2,36,47),(0x1ba84299f8a453d513ae,36,50),(0xbb78f5b9d8a5cc06660,36,54),(0x1c472ce73285687c3,39,39),(0x445d0a6f654f5d8d04,39,45),(0xb454e08a10780ba151,39,50),(0x278e3e66e74660773b,39,53),(0x417a6299588f2114e9,39,57),(0x921e55b6b9855bffcb,39,58),(0x1ba0991f6c42c60dd6,41,46),(0x3781603764a34734211,43,50),(0x628fcd3951d65634707,44,46),(0xb08cdf536d3abeff8e4,45,48),(0x3250799d32b3c769bf8,45,52),(0x35c89124f362c7ea84,46,46),(0x22a67439ebce3937f22,46,49),(0x118507a694ce05fd005,46,55),(0xcb1454992d7f263bcf4,46,56),(0x273422b9e4ab4346f4f,48,48),(0x3f82eea8f9d3046913d,50,59),(0x7275ad20d931e6a0616,51,52),(0x34e374d8a8a7b4d3102,51,53),(0xfdbf747f42b6e5cd38,51,57),(0xbb78ce937a41828a78,52,56),(0xaca75df52c5c563d0,52,57),(0x2416245068a69c477ac,53,53),(0x5de8125489db01b674d,53,55),(0x5a229d3d2c84ced657a,53,56),(0x89d67bcc878e31b11e9,54,54),(0x2f109ff90d7aacdf8b,55,55),(0x3941aa418cc02d39833,57,57),(0x430336c50d0c00ef384,59,59)]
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
theorem conclusion : AffineWireTree.Solves t17013 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17013

namespace W113Vega13.C00.N17015
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17015
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17015.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x254c3a27136647d472452,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13a02240203060139020104]⟩,⟨2,0x2b52f3b434a4e5a9f2262,0x110101020001,[.raw 2 0x35ddffd 10 0x12f02013a0203020106]⟩,⟨2,0x13d1c9e2730db38fb64a8,0x110101020011,[.raw 2 0x35ddff5 10 0x12f020104013a020304]⟩,⟨2,0x2b2c53dea6c94788849e2,0x1001010120100,[.raw 2 0x1f777df 10 0x13a02012f0203020106]⟩,⟨2,0x103133cde1ec68927e75c,0x1001010120110,[.raw 2 0x1f777d7 10 0x13a020104012f020304]⟩,⟨2,0x13bc06a80c9f1bf7bb884,0x20110101100,[.raw 2 0x3fd775f 10 0x138020132020c020b06]⟩,⟨2,0xde2dccc50aacf4123ea0,0x1020110101100,[.raw 2 0x1fd775f 33 0x5390f3805361e3405330a2d0f2b0a24021f021908180410040f371b0132020b04]⟩,⟨2,0x2349e018c222bf37ba104,0x1001010211001,[.raw 2 0x1f77d7d 29 0x1360214350f3419320f2e0a2d1e2c0127062104130a10020e14013c19]⟩,⟨2,0x224869442615ecb6dfaaa,0x110121000011,[.raw 2 0x35ddff5 12 0x1390224020106013a020304]⟩,⟨2,0x9f91faeebf31e69b4062,0x110121001011,[.raw 2 0x35ddf75 12 0x13902240203020108013a02]⟩,⟨2,0x2313328b775ec64aa427c,0x111021000011,[.raw 2 0x357dff5 12 0x139020104013a0224020306]⟩,⟨2,0x978ced24622bc9e3712a,0x10110201100,[.raw 2 0x3dd7f5f 14 0x1380201330132012e020c020b0a]⟩,⟨2,0x2a1b4df5694b058284c2a,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13702012d020c020306]⟩,⟨2,0xfc93dfcb8a1ded00f6a8,0x1001102111000,[.raw 2 0x1f5f57f 10 0x137020c020306012d02]⟩,⟨2,0xd72cca7458fb06100f02,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0xaa0978efe966ce845f7a,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x9d4d5a3f80de6d27b7fc,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x7e614f6f44e7bfb1f0d2,0x110110201100,[.raw 2 0x35d7f5f 14 0x138020b0401330132012e020c08]⟩,⟨2,0x4b94b39e0cd8e9566dfe,0x110012001111,[.raw 2 0x35f7f55 10 0x12d0203040137020c04]⟩,⟨2,0x671969bf6f5461ad6bd4,0x1021010101110,[.raw 2 0x1f77757 27 0x143a0536053419320a30052e01270a2302160a103c032d17012f02]⟩,⟨2,0x523fab0f123b124dc3bc,0x121001010011,[.raw 2 0x377ddf5 33 0x132020b0405390f3805361e3405330a2d0f2b0a24021f021908180410040f371b]⟩,⟨2,0x319822ba11a0832edb12,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17015.length) := [(0x51dea1f9d7b85e44a4458,1,17),(0x13d40f91c0f3a73c95490,1,39),(0x39fff83b50771518e52,3,41),(0x17e326478758ccf918a2,3,42),(0x13f71f8cccf7f298fc63c,11,16),(0x8841e47dc06ffba482d50,11,31),(0x90c3f0560e5cb904ebeec,11,33),(0x1364201c169f41ae50b618,11,47),(0x1e85df4abcd2b95578c,13,48),(0x4231ca8b4aadd40bcdef0,13,52),(0x1ba6cc9360ce840c3a796,13,57),(0x1a5ee57ee2a5c9ce5ef24,14,14),(0x20957f7bdcf63d4bcc800,14,43),(0x2659b16a4b378bdbc49fc,14,45),(0x369fa913df3c1afbee8da,14,51),(0x6cca5bd47be026aea03d2,15,51),(0x2ca670e6d6bda367f40a0,15,52),(0x23992da97647d6ea6f212,16,46),(0x453595ad9ba0fef2ea8a8,17,36),(0x5ced5517d1ec724cd623e,17,51),(0x1207dee39db4b9e5a49f70,18,35),(0x9875eaf7d452d56e0760,18,45),(0x3626f722cd26f3f3cea70,18,50),(0x142710158e8b2ffb2233a,18,53),(0x29dad1070fcf092b50010,19,50),(0x4eb184bf097e4c6ae8760,20,51),(0x15c8b1619bcde436222d4,24,51),(0x417de37afa47d9fd89436,24,52),(0x2a8a64a2ac913c5694cfa,24,53),(0x4fd8ff2ddc4eb7416d21c,24,58),(0xcbb764abfa1a641f0c68,25,52),(0x50b9480b4878f5d1635e8,29,50),(0x81628da92fe1981e9e10a,29,51),(0xc4179f7baaa742de8b8f2,29,53),(0x521809eb87882cf5fee7a,30,46),(0x37a1e2d645cd3de59f8c6,31,50),(0x1704286286804bb5a5c6e,31,52),(0x67982318eeaf959102034,31,53),(0xe25b2172fef098c271e68,32,36),(0x23b2bf9e750697f28c6a6,32,46),(0x10d68639ca6dfea63a4150,35,36),(0x19369f948e1c2ff76eece,35,43),(0x7db8d36a53cfb9c19b060,35,46),(0x754776935f7e076695e90,35,57),(0x106e4629e95248b42ba9f4,36,50),(0xa98df17d3f848c105120,36,58),(0x36d246bcc438a222a02,38,51),(0x4086ec22b52a86386e2c,38,52),(0x2ed2885521b79f44c6d,39,39),(0x8281249a4e205ee2a05b,39,45),(0x1fcd5c9645f76fea3cc9,39,46),(0x8c336a58e9745200fe0,39,50),(0x8401c02ce9d269d22d80,39,53),(0x588e141f890c70485095,42,51),(0xb708cf5d62350dc845ba,43,50),(0x87bb4fc62af1853de609,43,57),(0x80722a3bbe344eba3f7f6,43,58),(0x11414b6e0e122982c81b99,45,48),(0x4d9649866c43041ad7619,45,57),(0x1b451d13c3197b75b46f5,46,53),(0x3219ecb66f3b7bcffa3dec,46,58),(0xf27acff6acab01eb405eb,47,52),(0x601a33d5255a9832b07cf,51,58),(0x1376477d949e27ef6267e8,52,56),(0x855313e01c2fbba470314,52,58),(0x2c9ccab6b038d019d9608,53,55),(0xd11f385eeb892e83dbbdd,53,56),(0x935a71ab3a2c084bbe5ea,54,54),(0x3e5691a9177bcda7444bc,55,55),(0x85fd45a2055a72c7d0ba1,57,57)]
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
theorem conclusion : AffineWireTree.Solves t17015 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17015

namespace W113Vega13.C00.N17016
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17016
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17016.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x90ace79dc84e6,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x6b962ad8551dc,0x110201001011,[.raw 2 0x35fdf75 25 0x13a0205350a313230282c012914240a2202192418040d5a15]⟩,⟨2,0xd9943856d8c4,0x110101001012,[.raw 2 0x35ddf77 10 0x13a0201360130012c06]⟩,⟨2,0x2dab5936b397c,0x110101000112,[.raw 2 0x35ddfd7 10 0x13a0130012c06013602]⟩,⟨2,0x21b4f1b0dead2,0x1001210110100,[.raw 2 0x1f775df 25 0x5350a313230282c012914240a2202192418040d5a15013a02]⟩,⟨2,0x38607c25c5060,0x20110101100,[.raw 2 0x3fd775f 10 0x138020132020c020b06]⟩,⟨2,0x155a3bccce690,0x110110201100,[.raw 2 0x35d7f5f 14 0x138020b0401330132012e020c08]⟩,⟨2,0x6a2788b4c2562,0x121011000011,[.raw 2 0x3775ff5 10 0x1390201040134020404]⟩,⟨2,0x15f12debf66a2,0x1001010111002,[.raw 2 0x1f7757f 10 0x13602013a0130012c06]⟩,⟨2,0x2c815cb2be3e0,0x1020100111100,[.raw 2 0x1fdf55f 10 0x1340204040139020104]⟩,⟨2,0x136df0b3669b0,0x1001010110102,[.raw 2 0x1f775df 10 0x1360130012c06013a02]⟩,⟨2,0x227bd8073f462,0x1001102111000,[.raw 2 0x1f5f57f 10 0x137020c020306012d02]⟩,⟨2,0x21163a7c43c28,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d020137020c020306]⟩,⟨2,0x3baa34b05bb16,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x333bc46d77b14,0x121001010011,[.raw 2 0x377ddf5 33 0x132020b0405390f3805361e3405330a2d0f2b0a24021f021908180410040f371b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17016.length) := [(0x25850389d67e0,1,14),(0x28a05973f2874,1,17),(0x11002f56cf934c,1,44),(0x4f78ef2a0133f8,1,51),(0x39717d3e7ab00,3,16),(0x4bcad300ace998,3,34),(0x3734c925c05440,11,44),(0xc11a41b9df29c,11,45),(0x64fb8def16ab92,11,51),(0xa2cf3a6fe07010,11,58),(0x823088205ee8b2,12,51),(0x709dbb46d33c,13,25),(0x806afe35425ee,13,43),(0x69ce53636b622,13,46),(0x729296546cda,13,48),(0x34c3073de3f78,14,14),(0x10bbe1ee169a30,14,44),(0x5ff8a3fedb90c,14,48),(0x11f1f3a0cdcdd6,14,50),(0x12659694d55f0a,16,45),(0x80d0f67a9c5e6,16,46),(0xfa36095354640,16,52),(0x255c0fc713ea4,16,58),(0xc9041371d758,17,44),(0x1fa30c135cf80,18,50),(0x539694f4ec612,19,50),(0xd359772506d4,24,24),(0x6770bced4de5e,24,50),(0x15d6520626162,24,52),(0x21aedb3072e0f8,24,53),(0xa89bf7051d4c,25,35),(0x65eb80589aa4,25,52),(0x44daae8eeedde,25,57),(0x89214f3a607b4,26,35),(0xb4fb20a8e3174,26,51),(0x646e42457691c,29,44),(0x944f56a4ff1e8,31,53),(0xa13d373933b04,32,36),(0x55ba1558b126,33,51),(0x990078edd75d2,33,58),(0x44bc68aca54ffe,34,45),(0x33ae6d3bfe26be,34,51),(0x3d9892e7916ef0,35,46),(0x1ba685fe45ad44,35,51),(0x32f96778f88cfa,35,52),(0x345f189a549d86,35,54),(0x3b9f3c19ddcffe,36,47),(0x1d9ad25d8f6640,36,50),(0x3ba1586c7f4c38,36,52),(0x1389921c08cbcc,36,53),(0x47f50478480bc,36,57),(0x11fed6c2265a,38,46),(0xa2ac33d5651d,39,46),(0xb0b98bfa964b,39,48),(0xa0c92a9d4623,39,55),(0x1ff7606a1662,43,48),(0x820ee17451cca,43,53),(0x2fc05c9ba27faa,44,44),(0x15110bfc57b051,44,50),(0xdc2a94857c639,44,58),(0xee004e7d2cc99,45,46),(0x261ac7552c8fa5,45,48),(0x254bbd319a835f,45,52),(0x22e98073000e01,45,58),(0x2f24cb4d87e80a,46,50),(0xe4e8941495da,47,58),(0x43ccbf1d944e3,48,55),(0x2fcef258e45d51,50,51),(0x10ae7eb8014208,50,55),(0x546bc27c2ea203,50,58),(0x1ea4c71b70a6c,51,51),(0x2af856aa44372e,51,52),(0x105a348fcea260,52,53),(0x19ed39f72f21f9,53,55),(0xdd725285b33b7,53,57),(0x2f855181d9c83a,53,58)]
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
theorem conclusion : AffineWireTree.Solves t17016 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17016

namespace W113Vega13.C00.N17022
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17022
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17022.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x376b3,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1350134013106012d02]⟩,⟨2,0x4243e,0x1001010210001,[.raw 2 0x1f77dfd 14 0x1380201340131012d020302010a]⟩,⟨2,23336,0x1000110121100,[.raw 2 0x1fd775f 31 0x539053814370a360a350f340f330a2d142406180210020f32190132020b04]⟩,⟨2,70637,0x1001010121100,[.raw 2 0x1f7775f 10 0x139020304012f020104]⟩,⟨2,58929,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1d850,0x110101020001,[.raw 2 0x35ddffd 10 0x12f0201390203020106]⟩,⟨2,10711,0x110201010001,[.raw 2 0x35fddfd 25 0x12f020a3a05370a360a350a340f2e01271424021d0a031915]⟩,⟨2,13452,0x1001010121110,[.raw 2 0x1f77757 10 0x1390203020106012f02]⟩,⟨2,35293,0x1020110101100,[.raw 2 0x1fd775f 10 0x1340207040132020b04]⟩,⟨2,89132,0x120100111100,[.raw 2 0x37df55f 12 0x13701340132040b08012b02]⟩,⟨2,14083,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,38510,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0201350134013106]⟩,⟨2,26590,0x1001011020011,[.raw 2 0x1f75ff5 12 0x13602013701340132040b08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17022.length) := [(3690,0,0),(11709,0,1),(11208,0,2),(10144,0,3),(9228,0,4),(10776,0,5),(11093,0,6),(10319,0,7),(11084,0,8),(10994,0,9),(10515,0,10),(10748,0,11),(9904,0,12),(4511,1,1),(9837,1,2),(9883,1,3),(10169,1,4),(10121,1,5),(10002,1,6),(10630,1,7),(9715,1,8),(10215,1,9),(10354,1,10),(10481,1,11),(11153,1,12),(53307,1,44),(0x1e50dc,1,51),(4830,2,2),(10158,2,3),(10318,2,4),(10297,2,5),(9951,2,6),(10375,2,7),(10409,2,8),(10126,2,9),(10393,2,10),(10208,2,11),(10238,2,12),(4652,3,3),(9988,3,4),(10438,3,5),(10376,3,6),(10399,3,7),(10363,3,8),(10508,3,9),(10387,3,10),(10680,3,11),(10400,3,12),(0xe4d8e,3,16),(0x7f481,3,34),(0x49f9d2,3,36),(0x23d5d,3,53),(0xb060f,3,54),(0x93bca,3,55),(0x82bff,3,56),(0x278f1e,3,57),(4313,4,4),(10750,4,5),(10637,4,6),(10811,4,7),(10714,4,8),(10762,4,9),(10821,4,10),(10966,4,11),(10818,4,12),(5110,5,5),(10148,5,6),(10185,5,7),(10115,5,8),(10106,5,9),(10127,5,10),(10111,5,11),(10280,5,12),(5021,6,6),(10258,6,7),(10196,6,8),(10113,6,9),(10266,6,10),(10121,6,11),(10263,6,12),(5050,7,7),(10277,7,8),(10237,7,9),(10112,7,10),(10079,7,11),(9981,7,12),(4828,8,8),(10158,8,9),(10129,8,10),(10255,8,11),(10806,8,12),(5030,9,9),(10159,9,10),(10066,9,11),(10196,9,12),(5064,10,10),(10147,10,11),(10159,10,12),(4974,11,11),(9952,11,12),(0x1b104a,11,51),(4691,12,12),(0x38118,13,46),(0x663c7,13,52),(0x2f4e0,14,54),(77477,15,52),(0x5227a,15,58),(0x4f634,16,46),(0x23202,16,49),(77788,16,51),(0x43f0e,16,52),(0x611a7,17,35),(0x50073,17,58),(0x898d4,18,35),(32682,18,50),(0x33350,18,55),(98438,19,50),(0x20430,19,58),(0x1a36e,24,58),(0x60405,26,58),(41762,28,50),(0x30150,29,35),(0x26c2c,29,55),(0x2ad00,29,58),(18257,30,52),(0xa42db,31,35),(0x1fda5,31,55),(0x4be92,32,51),(0x3f8a9,32,52),(0xea59a,35,52),(0x88a20,35,53),(0x965aa,35,54),(1001,39,39),(29368,39,51),(312,43,55),(0x2a9ee,44,50),(0x78855,44,52),(35626,45,51),(0x61e33,45,52),(0x3be6d,46,50),(0x36182,46,53),(0x133742,46,55),(0x1edd0f,46,57),(0x56ee4,47,50),(0x28e52,47,54),(0x2ee73,47,55),(0x109797,47,58),(0x82d88,49,50),(0xc4391,49,55),(0xb03ca,50,50),(0x7d235,50,51),(0x10dfbe,50,52),(0x3e343,50,55),(0x5fc7d,50,56),(0x208c86,50,58),(0xd8815,51,53),(0xfd8d8,51,55),(0xb89cb,51,57),(0x1ffce,52,53),(0x1753f9,52,55),(0xe6c69,52,57),(0x309d2,52,58),(0x4bb9f,53,53),(0x9effa,54,56),(0xead79,57,58),(0x6a5eb,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2159,![40,-35,-13,-1,-9,-3,-9,11,-15,-4,4,4,26]),(343,![15,6,-40,-2,-14,6,-14,3,35,-5,14,-7,-28]),(1081,![22,12,2,40,27,-8,-8,-8,-6,-14,-8,-20,-8])]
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
theorem conclusion : AffineWireTree.Solves t17022 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17022

namespace W113Vega13.C00.N17024
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17024
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17024.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,42992,0x1001010121100,[.raw 2 0x1f7775f 10 0x139020304012f020104]⟩,⟨2,53783,0x1000110121100,[.raw 2 0x1fd775f 29 0xa3a053905380a370a3505340f33142406180210020f28170132020b04]⟩,⟨2,40314,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1350134013106012d02]⟩,⟨2,92016,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13601340131020308012d02]⟩,⟨2,14015,0x101102111000,[.raw 2 0x375f57f 12 0x131020304013a0133013006]⟩,⟨2,0x215a3,0x110101020001,[.raw 2 0x35ddffd 10 0x12f0201390203020106]⟩,⟨2,39558,0x110101020011,[.raw 2 0x35ddff5 10 0x12f0201040139020304]⟩,⟨2,0x2caf4,0x1001010210001,[.raw 2 0x1f77dfd 12 0x13802013b0134012c020108]⟩,⟨2,22281,0x1021011000011,[.raw 2 0x1f75ff5 12 0x12b02013701340132040b08]⟩,⟨2,56505,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,31716,0x1000120110100,[.raw 2 0x1fdf5df 8 0x139022404013b02]⟩,⟨2,0x25231,0x1020110101100,[.raw 2 0x1fd775f 10 0x1340207040132020b04]⟩,⟨2,25870,0x1001010121110,[.raw 2 0x1f77757 10 0x1390203020106012f02]⟩,⟨2,10403,0x1012010001111,[.raw 2 0x1df7f55 13 0x13b0135013401300209013102]⟩,⟨2,5728,0x120100111100,[.raw 2 0x37df55f 12 0x13701340132040b08012b02]⟩,⟨2,17261,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0201350134013106]⟩,⟨2,7391,0x1010010201111,[.raw 2 0x1df7f55 21 0x13b023a023502340233012d012b06220311013102]⟩,⟨2,68414,0x111021001011,[.raw 2 0x357df75 8 0x13b020139022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17024.length) := [(4011,0,0),(5067,0,1),(4559,0,2),(5772,0,3),(8288,0,4),(5365,0,5),(4630,0,6),(3999,0,7),(6321,0,8),(5984,0,9),(6714,0,10),(4464,0,11),(5392,0,12),(3276,1,1),(6558,1,2),(6201,1,3),(4877,1,4),(6218,1,5),(6461,1,6),(7050,1,7),(5478,1,8),(6109,1,9),(5611,1,10),(6779,1,11),(6753,1,12),(0x91b2f,1,51),(0xfd429,1,52),(2839,2,2),(5359,2,3),(5763,2,4),(6259,2,5),(5843,2,6),(5824,2,7),(5973,2,8),(7255,2,9),(6255,2,10),(6505,2,11),(6835,2,12),(2873,3,3),(6598,3,4),(5939,3,5),(5334,3,6),(5271,3,7),(6030,3,8),(6773,3,9),(6414,3,10),(5904,3,11),(6516,3,12),(0x6d51a,3,16),(0x4ffe1,3,36),(0x19431e,3,51),(0x6f712,3,56),(0x18a264,3,57),(0xc1dd9,3,58),(3645,4,4),(5339,4,5),(5506,4,6),(5537,4,7),(5903,4,8),(4760,4,9),(5820,4,10),(4706,4,11),(5426,4,12),(3087,5,5),(6353,5,6),(6391,5,7),(5954,5,8),(6088,5,9),(5893,5,10),(6411,5,11),(6119,5,12),(3031,6,6),(5911,6,7),(6201,6,8),(6870,6,9),(6234,6,10),(6474,6,11),(6150,6,12),(2878,7,7),(6081,7,8),(7517,7,9),(6239,7,10),(6837,7,11),(6833,7,12),(3106,8,8),(5450,8,9),(6035,8,10),(5813,8,11),(5221,8,12),(2438,9,9),(5082,9,10),(6482,9,11),(6130,9,12),(2900,10,10),(5794,10,11),(5252,10,12),(3478,11,11),(6520,11,12),(0xf4131,11,55),(0x757ff,11,58),(3776,12,12),(0x6b131,12,52),(9939,13,46),(0x2fadb,14,35),(12317,14,57),(76692,15,52),(1865,16,39),(0x47337,16,46),(0x1f6f5,16,52),(0xbf1b8,18,35),(0x267a9,18,57),(0x7fb95,24,46),(0x94adc,24,51),(42750,24,52),(0x27ca3,25,52),(5771,29,35),(32746,29,50),(0x3b43f,31,35),(0x1f8321,34,51),(0x411cf2,35,36),(34522,35,39),(0x25458,35,48),(50458,35,53),(0x499cb,36,50),(0xb21e5,36,52),(28363,38,52),(42801,39,51),(1177,39,55),(27443,39,58),(0x26fe8,43,46),(0x74500,46,48),(0x30790,46,50),(0x31c42,46,53),(0x77d0e,46,54),(0x24fdc,46,55),(0x5a066,46,56),(0x18a4a1,46,57),(0x8d4be,46,59),(0x21e2b,47,50),(48123,49,49),(0x56ed0,49,50),(0xe049b,49,51),(0x89cb0,50,51),(0x1a9cb,50,56),(60967,51,52),(0x144e6d,51,53),(19465,51,57),(95615,52,54),(0x1196a8,52,55),(0x8681e,52,57),(0x4a62d,53,54),(0x19f45,53,56),(0x4c0ef,53,57),(53396,53,58),(0x4142e,54,57),(66507,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(24399,![1,-1,-2,1,-2,1,-1,2,2,-2,1,2,-4]),(11365,![4,-2,2,1,4,-3,-1,-3,0,-2,1,-1,-2]),(591,![3,-20,-18,-40,-5,12,12,-23,8,11,11,-16,-11]),(2671,![16,-25,-15,5,-8,0,-1,24,-28,1,5,-1,40]),(764,![40,-15,-22,9,20,-6,-14,-22,3,-14,16,-13,-17]),(2269,![12,4,1,9,9,-4,-11,4,-20,5,-8,-4,40]),(157,![23,-8,27,25,-17,-4,18,31,-9,-40,-21,0,-11]),(519,![40,-23,-11,2,36,-13,-15,-22,7,-15,3,-30,-18])]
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
theorem conclusion : AffineWireTree.Solves t17024 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17024

namespace W113Vega13.C00.N17025
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17025
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17025.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x133492f11fbb2a7e498,0x1000100121100,[.raw 2 0x1fdf75f 12 0x13b0203040132020b020706]⟩,⟨2,0x22be7f719e6db9bfc78,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x13b02012d0209020306]⟩,⟨2,0x5b5bf86b73f605b1b8,0x2000100110100,[.raw 2 0x3fdf5df 10 0x13b02012b020b020306]⟩,⟨2,0x3525fb9dc4bef65a648,0x2000100111100,[.raw 2 0x3fdf55f 10 0x13b020304012b020b04]⟩,⟨2,0xc6cf0d0480019b6d30,0x2100100110100,[.raw 2 0x37df5df 10 0x13b020b04012b020304]⟩,⟨2,0x1e868cc767818c8cc8,0x2100100111100,[.raw 2 0x37df55f 10 0x13b020b020306012b02]⟩,⟨2,0x6a33e0696248048570,0x101102110000,[.raw 2 0x375f5ff 19 0x13102013a013501340133012d012b0203020f]⟩,⟨2,0x33327cf6c800888d3a0,0x101102111000,[.raw 2 0x375f57f 12 0x131020304013a0133013006]⟩,⟨2,0x33ac5991a7e39faa298,0x120101010001,[.raw 2 0x37dddfd 27 0x12f0214390538053419320a30052e01270a2302160a1046032d17]⟩,⟨2,0x2a71564463e65da16b8,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x1360134013106012d020304]⟩,⟨2,0x646c0c850ddadebc578,0x1001010210001,[.raw 2 0x1f77dfd 14 0x1380201340131012d020302010a]⟩,⟨2,0x2072b916c5739caa6a8,0x1001010211001,[.raw 2 0x1f77d7d 14 0x13802030401340131012d020108]⟩,⟨2,0x921581c990a9030c6e8,0x1020110101100,[.raw 2 0x1fd775f 10 0x1340207040132020b04]⟩,⟨2,0x170816eabfeda9bfca8,0x1001010120110,[.raw 2 0x1f777d7 10 0x139020104012f020304]⟩,⟨2,0x19541e2f36148d0e178,0x111011020011,[.raw 2 0x3575ff5 12 0x132020b020706013b020304]⟩,⟨2,0x6887b3b7d51f60e558,0x2111011000011,[.raw 2 0x3575ff5 10 0x12b020b04013b020304]⟩,⟨2,0x16af3e1166860840890,0x2111011001011,[.raw 2 0x3575f75 10 0x12b020b020306013b02]⟩,⟨2,0x1075cbb30b004a2530,0x110101020011,[.raw 2 0x35ddff5 10 0x12f0201040139020304]⟩,⟨2,0xd96c2e075d31f2b0d0,0x1010010201111,[.raw 2 0x1df7f55 21 0x13a013501340133012d012b042202030211013102]⟩,⟨2,0x90baeb32b8e8561188,0x111011001211,[.raw 2 0x3575f75 10 0x12d0209020306013b02]⟩,⟨2,0xcc07eccb903381a680,0x110011001211,[.raw 2 0x35f5f75 10 0x12d020304013b020904]⟩,⟨2,0x8eec95bc08b71b86b0,0x110101201110,[.raw 2 0x35ddf57 14 0x1340131012d020302010a013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17025.length) := [(0x3d7cbd5f76f2d63adb0,3,38),(0x1203550d5822b3caec0,3,40),(0x47914852215ee325ab0,3,41),(0xfa83324b3d8d1cb120,11,25),(0xcdd64b018538ff86818,11,54),(0x125841d982f923c67d0,11,58),(0xd5cafb7e64398698c8,13,46),(0x1ef34d56fc5759961f0,14,14),(0x1937332a2616e7cb648,14,43),(0x4704bde95d4fbe85ff8,14,48),(0x41ebfd572b84666ec88,14,54),(0xa965cd1b9cf1a42320,15,46),(0x8d4d5489b336917a38,15,51),(0x6ef29bd9954d1fd83a0,15,52),(0x31bb95858d15878a2e0,16,16),(0x19ccb6fbb0cb041508,16,39),(0xd1ca487f48def565c8,16,46),(0x9165ec5988d04e084c8,16,51),(0x1a7021a8d1f54f66718,16,52),(0x2c5bc9b3d7186ab55b8,17,51),(0x1883d2850e203c956e20,18,35),(0x2f18b25581778b2138,18,54),(0xc376b3835352f4e0d88,19,59),(0x670228ac84704150748,20,46),(0xe6dafa5627d51a95810,24,35),(0x2b6223d5e7faa2b769be,24,46),(0x46cbbb567247c8e5f00,24,50),(0x2923a34f9870f535b838,24,51),(0x1bd4abe8d66c1586dd78,24,52),(0x56d878250604d2885c8,25,52),(0x22a0d1469c8d72eed0,27,46),(0xda8f619c19453b8d160,29,49),(0x132040adf060b014f140,29,50),(0x12cd8f3cb211afb7a38,29,51),(0x1bd80e0c7ef3b6f99570,29,55),(0x1bead2b9e50130e4760,29,58),(0x499d7b8a01ffad386ee,30,46),(0x758c3eae6e7ca6ae670,31,34),(0x3a9c9ed08411726b988,31,46),(0x1082ebb67687f7bbe240,32,36),(0x51e44eb18a591148e010,35,36),(0x39f5acc745c722e5970,35,39),(0x165d4b529bb7c3da5f48,35,43),(0x1213bf36590614393a08,35,54),(0x12fc82a658372413c888,35,56),(0x16263e0f21643d9786b8,36,49),(0x20b0b88f1c4ab529ea48,36,50),(0x199063f7f68c606508,39,39),(0xd8f3a30aba2f642af8,39,45),(0x1bf1fbd1a8fd8ac61,39,46),(0xa68aba87750c4fc0dc,39,49),(0x26f87fb884e29369738,39,50),(0xf1b4ebb45de9644130,39,55),(0x1088f2925d5de5fee48,39,58),(0x15206cae64a1062a998,39,59),(0x2e90371aa47363c694,40,52),(0xaf7a6cdb0e49fb73fc,41,46),(0x1fa3b8465d20c134e08,43,48),(0xa85c7873e368e0803a4,43,56),(0x540371431561abb0a85,46,55),(0x51aaa58458845aac62c,46,58),(0x754224c1b77dfef9ffc,48,58),(0x11b0a7b3db4929292e38,52,55),(0x636bbf62d965ced6548,52,56),(0x62682fc020ce43c465c,52,58),(0x6d3991847bf37f06364,53,53),(0x4820c5a12c83ff4eb90,53,54),(0x28a3a473d2c13d166c68,56,56),(0x1e97b5d324a8226c1c6c,56,58),(0x7f60283c2a8ded853ec,59,59)]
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
theorem conclusion : AffineWireTree.Solves t17025 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17025

namespace W113Vega13.C00.N17026
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17026
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17026.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x713153067b8b40a19f0,0x1021011000011,[.raw 2 0x1f75ff5 12 0x12b02013701340132040b08]⟩,⟨2,0x9d42b6e757a38fde54,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1188a500f5e43e428d2,0x120100111100,[.raw 2 0x37df55f 12 0x13701340132040b08012b02]⟩,⟨2,0xb203f9c09e164b43cc6,0x110101010002,[.raw 2 0x35dddff 27 0x12f02193919382d35193423333c2e01270a230416080e28035017]⟩,⟨2,0xdd0191ba6b4b6512da,0x1011021000011,[.raw 2 0x1d7dff5 8 0x12b020137020b04]⟩,⟨2,0x48c152fda425ca1877e,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1350134013106012d02]⟩,⟨2,0x200c75690f196ef9b06,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x4da7df3ec1ccddce33e,0x1000110121100,[.raw 2 0x1fd775f 10 0x137020c040132020b04]⟩,⟨2,0x2578edeedde4ab79972,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x1fa09d8e47e852a2d2,0x1001010210001,[.raw 2 0x1f77dfd 29 0x1380241393234322e0f2c06276423222128200e1e0e1301820101fa17]⟩,⟨2,0xabaecd21b6b7b601c96,0x1001010110002,[.raw 2 0x1f775ff 19 0x138020a390534052e0421021f0211020e140f]⟩,⟨2,0x3184e0e6109a6a35bba,0x101101210000,[.raw 2 0x375ddff 27 0x131020a390538053705360f340a2d0a23041a02160210020d1417]⟩,⟨2,0x5edec52595a8a92f2e,0x101102110000,[.raw 2 0x375f5ff 12 0x1310201360134012d020308]⟩,⟨2,0x3db1cf78e5226cc8e04,0x1020110101100,[.raw 2 0x1fd775f 10 0x1340207040132020b04]⟩,⟨2,0x1b459607fde2220f006,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13601340131020308012d02]⟩,⟨2,0x1eed899c3732318d14e,0x1012010001111,[.raw 2 0x1df7f55 8 0x130020304013102]⟩,⟨2,0x336eca216d44b5af64,0x1010010201111,[.raw 2 0x1df7f55 27 0xa390538053705360f340a2d0a23041a02160210020d1417013102]⟩,⟨2,0x3c6a23b6997a887538c,0x121001010011,[.raw 2 0x377ddf5 10 0x132020b040134020704]⟩,⟨2,0x42dc5743c4372da5fa,0x110201001011,[.raw 2 0x35fdf75 27 0x13902053805370a3605340f312d30052f232c01291c1804105017]⟩,⟨2,0xdffdaccf2461e556f4,0x1001011020011,[.raw 2 0x1f75ff5 12 0x13602013701340132040b08]⟩,⟨2,0x2ca60c472327ae0b2d4,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0201350134013106]⟩,⟨2,0x20845beb7fa00e1a058,0x110101201110,[.raw 2 0x35ddf57 29 0x41393234322e0f2c06276423222128200e1e0e1301820101fa17013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17026.length) := [(0xcaa3f4aa0d8bf057534,1,17),(0xd5f4a8a276df294abba,1,49),(0x88819bf15940632b180,11,16),(0xdbf90aa919cf0d7c8c4,11,31),(0x358e314c3c99cd9798f4,11,36),(0xba4aa01900f358d6906,11,44),(0x1cb7d6efb04c40256570,11,45),(0xe4e5c66448317a4d5956,11,51),(0x6fa31a8e748363ae4bd0,11,53),(0x936826abaa215dbc218a,11,55),(0x23add779ad492b8b18cc,13,46),(0x71d58b0950b9e16c90e,13,51),(0x58374395d7547c79c14,13,52),(0xa89d1c47217844c81b8,13,57),(0x1da7e7cda19c793ca74,14,14),(0x3f23688e109f352780,14,39),(0xe435b27d714178c8ce2,15,57),(0xb7e64ee66ce3c61744,16,35),(0x98ea55066b497991aa2,16,46),(0x1a3a7acac6997ce7b82,16,51),(0x6fe060cfe76e3c04a8e,16,52),(0x5a47ee0cf6d6025be66,17,53),(0x1a4ca95e0b767ad682aa,24,51),(0x5464c10d5d4d81d09f4,29,44),(0x6a519fc6fb0e56ecf04,30,57),(0xbd4e32c899a7e30abaa,32,57),(0xe699246465dedf0dd5e,34,46),(0x4f673b00f90b05f76844,34,51),(0x5dc1b237a573967133c,35,35),(0x579ede1f20deda5ccf6,35,39),(0x40cce4b964be432cf6ca,35,46),(0x190b2a9e0ad51825ea88,35,51),(0x5d02175a636eb14bf524,35,52),(0x65f6c62243a4f0053c46,35,53),(0x7d54b04bbbfe7c0b9276,35,56),(0x7e03e5d5b4251e32b9,38,46),(0x18c771f97b5575a995,38,57),(0x6008ad227d2e8b942,39,39),(0x52b4676b21ae7a9c08,39,43),(0x1be10d2966d0fbc8be,39,46),(0x780aa93cf91b32fd98,39,52),(0x8a7eebbd84b5fa9852,39,54),(0x12e8877f6cda62db1d6,39,56),(0x1113c28242b1d7495ba,39,57),(0x1863a3d5d00058a2ab75,44,44),(0x130709ed47745c2273c8,44,49),(0x60563fa803b5fa861ee,44,53),(0xc0f74e11a814b33a65a,45,46),(0x19dda0cf5760a117d94e,45,52),(0x1a54f1904468a0a28503,45,57),(0x26862a409347cf550cb4,46,50),(0x3d5386e9ec2345613b94,46,55),(0xc5d453536b117e792fc,47,55),(0x3970ebaa3c457405f493,47,57),(0x1c2c97767df84c80ef17,49,49),(0x71bc80f8969c18c7b74c,49,50),(0x16b398163924a594f978,49,55),(0x20736ebf4426b00dc5,50,50),(0x4cbfe5e13deec2172e89,50,51),(0x22faa8ad1b2de1877399,50,52),(0x559ea6eae5cbf9ed975d,50,53),(0x47dc691b0e21ff41a2ad,50,57),(0x1ce11965e2792e03383b,51,51),(0x17a77a25a9c4ea1d3159,51,53),(0x8ca60fb5e94359ad4c5,52,54),(0x64773e89903dda489864,52,55),(0x2008a55d5a729d4087c0,53,53),(0x2d5f275e3cd967640fd4,55,55),(0x1fc895b4b6636348244d,55,57),(0x29d6c04d751333575b51,56,56)]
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
theorem conclusion : AffineWireTree.Solves t17026 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17026

namespace W113Vega13.C00.N17028
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17028
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17028.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,12377,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13902012d020904]⟩,⟨2,55866,0x1000100121100,[.raw 2 0x1fdf75f 10 0x139020132020b020706]⟩,⟨2,42629,0x110101001120,[.raw 2 0x35ddf5f 8 0x138020136022204]⟩,⟨2,50318,0x110101010002,[.raw 2 0x35dddff 19 0x12f02013501340133022e012b020b0203020f]⟩,⟨2,5815,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,79918,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x1360134013106012d020304]⟩,⟨2,0x1cc0e,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13601340131020308012d02]⟩,⟨2,0x51f9c,0x1020110101100,[.raw 2 0x1fd775f 10 0x1340207040132020b04]⟩,⟨2,16336,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x1390131013006012d020304]⟩,⟨2,67405,0x1001010110021,[.raw 2 0x1f775fd 8 0x136022204013802]⟩,⟨2,66978,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013902]⟩,⟨2,61751,0x111011020011,[.raw 2 0x3575ff5 10 0x132020b020706013902]⟩,⟨2,12809,0x1010210000111,[.raw 2 0x1df7fd5 10 0x1300224040131020304]⟩,⟨2,21302,0x121001010011,[.raw 2 0x377ddf5 10 0x132020b040134020704]⟩,⟨2,41428,0x110011001211,[.raw 2 0x35f5f75 12 0x12d02030401390131013006]⟩,⟨2,11521,0x1010010200111,[.raw 2 0x1df7fd5 14 0x1360134012d0222080131020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17028.length) := [(1208,0,0),(2855,0,1),(2528,0,2),(2780,0,3),(3241,0,4),(2909,0,5),(2973,0,6),(2665,0,7),(2579,0,8),(3312,0,9),(2318,0,10),(2667,0,11),(2917,0,12),(1318,1,1),(2785,1,2),(2808,1,3),(2634,1,4),(2761,1,5),(2816,1,6),(2776,1,7),(3051,1,8),(2629,1,9),(2961,1,10),(2854,1,11),(2534,1,12),(1215,2,2),(2823,2,3),(3103,2,4),(2779,2,5),(2967,2,6),(2771,2,7),(3013,2,8),(3188,2,9),(2638,2,10),(2543,2,11),(2403,2,12),(1406,3,3),(2793,3,4),(2721,3,5),(2778,3,6),(2773,3,7),(2759,3,8),(2774,3,9),(2793,3,10),(2775,3,11),(2782,3,12),(0x6f16b,3,15),(93501,3,19),(0x3aecb,3,30),(0x1fcef,3,31),(0x8d17b,3,33),(56020,3,40),(35938,3,41),(52820,3,44),(0xd73a1,3,51),(0xb539f,3,53),(983,4,4),(2693,4,5),(2532,4,6),(2996,4,7),(3235,4,8),(1995,4,9),(3609,4,10),(2804,4,11),(2452,4,12),(1423,5,5),(2695,5,6),(2914,5,7),(2703,5,8),(2650,5,9),(2910,5,10),(2792,5,11),(2892,5,12),(1366,6,6),(2768,6,7),(2797,6,8),(2549,6,9),(2925,6,10),(2908,6,11),(2784,6,12),(1351,7,7),(2474,7,8),(2923,7,9),(2475,7,10),(2888,7,11),(3184,7,12),(1127,8,8),(3120,8,9),(2142,8,10),(2984,8,11),(3260,8,12),(1016,9,9),(3496,9,10),(3019,9,11),(2595,9,12),(924,10,10),(2839,10,11),(3425,10,12),(1251,11,11),(2452,11,12),(0x40bccb,11,35),(0x2eeb9,11,47),(0x120ebc,11,50),(0x16f05e,11,55),(0xad33c,11,56),(0x92f62,11,57),(1131,12,12),(0x225b5,16,35),(0x2504e,16,46),(0x329d3,16,52),(0x44bda,18,35),(60194,18,55),(0x37c97,19,46),(0x1d41f,20,46),(0x29406f,24,35),(87510,24,52),(0xaf616,24,57),(91292,28,46),(53234,29,46),(0x4f838,29,47),(0x3268e,29,55),(14086,30,46),(0x696a5,32,46),(0x8074b,34,35),(0x47663,34,43),(0x57925,34,46),(0x8895f,34,47),(93651,34,50),(0x158ae3,34,51),(5716,34,52),(0x1eb4f4,34,55),(0x4c9fb,34,56),(0x4af688,35,36),(3979,35,39),(0x3c3f56,35,43),(0x28bb1,36,46),(96120,36,47),(0x5dec5,36,49),(28128,36,50),(0x84dab,36,52),(0x13a185,36,55),(0x5f7c5,36,56),(10724,39,52),(5873,40,43),(128,40,47),(13123,40,50),(8162,41,46),(4277,42,46),(0x3d349,43,43),(0x1e8ca,43,52),(0xc783d,43,55),(6747,46,49),(0x83267,46,52),(0x5eb6a,47,47),(0xa0585,47,55),(0x100ef8,47,56),(0x685c0,48,55),(0xd5ec3,49,51),(0x6cab6,51,51),(0x1cdeb3,51,52),(0x5a70c,51,57),(0x77dba,52,52),(0x58a85,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(675,![2,3,19,0,7,3,-9,-11,-30,-7,-20,21,40]),(3727,![3,-10,-3,0,-1,20,-13,11,-22,-14,-2,6,40]),(459,![26,-9,18,0,-39,-5,-12,9,17,-40,37,8,-11])]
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
theorem conclusion : AffineWireTree.Solves t17028 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17028

namespace W113Vega13.C00.N17029
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17029
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17029.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xe4079fd6dbb7fac,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137020c04013902]⟩,⟨2,0x31dab73b2fbffa1e,0x1000110121100,[.raw 2 0x1fd775f 10 0x137020c040132020b04]⟩,⟨2,0xda6d20c5e9056a22,0x20110101100,[.raw 2 0x3fd775f 14 0x13901370134060132020c020b06]⟩,⟨2,0x8f7972ab829271c8,0x110101010002,[.raw 2 0x35dddff 19 0x12f02013501340133022e012b020b0203020f]⟩,⟨2,0x155587998a2c1206,0x101102110000,[.raw 2 0x375f5ff 12 0x1310201360134012d020308]⟩,⟨2,0x29f19e3009268a6e,0x1020110101100,[.raw 2 0x1fd775f 10 0x1340207040132020b04]⟩,⟨2,0x6c460b024a48e416,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13601340131020308012d02]⟩,⟨2,0x745e5c7b3c12c32c,0x110101001120,[.raw 2 0x35ddf5f 8 0x138020136022204]⟩,⟨2,0x11b1a7eee22fe384,0x121011000011,[.raw 2 0x3775ff5 21 0x1390205370a351e3405331432052c0213080f2311]⟩,⟨2,0x863224055c66af28,0x112011000011,[.raw 2 0x35f5ff5 10 0x1390201350134013106]⟩,⟨2,0x3d56ce9452450ce8,0x111021000011,[.raw 2 0x357dff5 8 0x139020137020c04]⟩,⟨2,0x37db5bcfe60db3e6,0x1001010110021,[.raw 2 0x1f775fd 8 0x136022204013802]⟩,⟨2,0x3a6846a795337fe0,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0201350134013106]⟩,⟨2,0x971d98d999e2042,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d02013601340131020308]⟩,⟨2,0xccfc8bed42d9f4e,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17029.length) := [(0x8b3a7590d204ce20,3,15),(0xdfa26332b808158,3,16),(0x95165fad36920678,3,22),(0x2ae050d59e6f5d7c,3,30),(0x50c049a3349fbc3a,3,40),(0x1bd8b568a64c93a1c,3,55),(0x88355d53044585f4,11,18),(0x243922fd6c139e28,11,19),(0x52aa2df55683164,11,33),(0xc0fd856e7830b094,11,53),(0xdb95868e469323fe,14,53),(0x17160dfd6aa560f2,15,53),(0x30d75a6e1498cc844,16,35),(0x45b6ea715cd92ec0,16,52),(0xe1c43ea602b04478,16,53),(0x70a6d5593d0c5336,17,51),(0x1c22c657bacbcbb00,18,35),(0x109de60ff50a43b22,18,47),(0x1198e4cc159ab4a18,18,50),(0xb189958a10128624,18,51),(0x1838dc2402c0b7c64,18,56),(0x28fd208d115509ee,19,52),(0x1a894c4c010d98b8,20,46),(0x1639bf497d9dea0b0,23,34),(0xd621d03f9afee8e8,24,35),(0x2286197aab44a37d8,24,46),(0x2346754cca7d1f70c,24,50),(0x237abb5421c279586,24,51),(0x1398d446fa9b042b0,24,52),(0x3317f3f65afc5f0a,25,52),(0xde7c29ab90c23b5a,26,46),(0xbd3e0853c6d347f8,26,51),(0x8f7c0a69c172ae16,26,52),(0x9ef67d853a80746,28,46),(0x2819f0e2377ce0b0,29,46),(0xc4a52df2678980ae,29,47),(0x13ebec0b721fa5c8e,29,51),(0x2b492f38e7b8a484,29,52),(0x2521c89b23931d37e,29,56),(0x12a3e4de40fd30d9c,31,34),(0x60fe46df971d525a,31,47),(0x17027f6baff163a74,31,52),(0xfbbb689f5204428e,31,56),(0x436f79d6506248df4,32,36),(0x1732326f4d27008f2,32,46),(0x509830aa3c26a20a,33,53),(0x72120c2621ea48e,34,40),(0x48f5ce561f46ec70c,34,45),(0xb4c82be9101d1508,34,51),(0x3c9361cb4547824cc,34,55),(0xfe7c21099c386f2,35,40),(0x3f5593d80f3573f7e,35,43),(0x68cf068c1410a96c,35,54),(0x415e65ddf9794bc02,36,47),(0x158037852a6e3dc9e,36,50),(0x169e5a3330fff42,39,47),(0x2a704353f6ece42c,39,52),(0x10dd1da5d3ff1502,41,46),(0x28c9e9d920901f9,41,52),(0x8a90443d8f03faad,44,53),(0x19d9dd14ffda6b0c,45,48),(0xbebcb706a34de7cf,45,53),(0x61796505df7f07356,45,57),(0x13807a8e7560c5f04,46,46),(0x1c7f15ffc3dfe2b3b,46,49),(0xb7b97a9d7509a273,46,50),(0x3494054c9ee181796,47,48),(0x78f9c3e6930a3d53,47,57),(0x86a69a58c1bbba75,48,51),(0x1bc82f1bdd05648dc,50,54),(0x2956aba0d50380fc6,50,57),(0x1ab1ced1fb01f9af1,52,55),(0x59ef64f833dda5f2,52,57),(0x2db1244371c51e127,53,53),(0xd15b0e13c85dfec3,55,55),(0x1538de01221121097,56,56),(0x3a271bcec6dc4bbb,56,57)]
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
theorem conclusion : AffineWireTree.Solves t17029 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17029

namespace W113Vega13.C00.N17032
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17032
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17032.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0xe7152b41755cdad94c,0x2001001010011,[.raw 2 0x3f7ddf5 10 0x138020134020b020706]⟩,⟨2,0x1155312d91232d9c9d8,0x1001002010011,[.raw 2 0x1f7fdf5 27 0x1380219391e340f330f310f2f052e232d0a23061e0e180a072817]⟩,⟨2,0x3428d41b72aea1c53c,0x2101001010011,[.raw 2 0x377ddf5 10 0x138020b040134020704]⟩,⟨2,0xb98345e42b0c40accc,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1350134013106012d02]⟩,⟨2,0x47589a988aa77a1534,0x1020110101100,[.raw 2 0x1fd775f 10 0x1340207040132020b04]⟩,⟨2,0x3a43587390a2b25db4,0x110012000111,[.raw 2 0x35f7fd5 23 0x12d020a390f380f340a3305320a31021e061802171913]⟩,⟨2,0x124a5e16998555c914,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0201350134013106]⟩,⟨2,0x96089a375ecb22d6e4,0x111012001011,[.raw 2 0x3577f75 10 0x1390201360134012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17032.length) := [(0x12a8c13723aad281abc4,1,52),(0xce9c98ec14e81a3d60,4,18),(0x2c9f9803bcf97d2b98,4,40),(0x3536282840b34f52ab8,4,52),(0x853f39e479bbeef58,7,40),(0x3c6f18274308720ff98,11,15),(0xadcb27241615eafb38,11,16),(0x19e438c7e6b006aaa8c,11,53),(0x9e2eb467aed58306cc,13,52),(0x4099fb1f3b2e7d892c,13,56),(0x696e664816088d6e668,14,34),(0x3bf59a410a15d3a398,14,45),(0x5279bcdefbb37ec220,14,50),(0xb1fddfa3e89a465710,14,53),(0x2c749c264d2328fead6,14,56),(0x250ccd94922d099c48,15,46),(0x1e7abe9f66e0ebec034,15,47),(0x121878982b3db1e47f0,15,52),(0x70542789d0377bbf10,16,36),(0xd4b463fb404027eebc,16,46),(0x5a26a3d283fd5e12e4,16,55),(0x11f1d8051871ad0b848,17,44),(0x18d0e43b47868d2830c,17,56),(0x2f4d1f739fdf54eca80,18,34),(0xd83d717234e313b890,18,36),(0x643499efd8ab5fadb0,18,53),(0x3c62929555ce4cda1a,19,56),(0x15c996e10df0020cd8,20,46),(0x5a16bc9df320ab9468,22,45),(0x7e124208ab6b03a59c,23,47),(0x133ed39186f023fcf78,24,24),(0x8135663c3bf4d24b08,24,32),(0x5898e70818b3f574cc8,24,34),(0x2fa3e6191f8cd517d28,24,35),(0x2df706bc5eec76b61f8,24,50),(0xe26bdfbec19c68a704,24,53),(0x10d7395b57f9c959438,25,47),(0x26b2ee06b0e47198ec,29,46),(0x1f5c53423da355d3238,30,46),(0x7e124208ab6b03a59c,30,47),(0x23b04b6c700a30efee4,30,57),(0x27348941f67b4fc5728,31,36),(0x1b9dcd5196c7c0add08,31,49),(0xc67777fc41e85287e4,31,50),(0x1b83603e936f80937cc,32,45),(0x18ffb70aa71a4c62844,32,47),(0x1254d1349a47abc35d2,32,56),(0x15f0e99c1076654e78c,32,57),(0x9f33854923355e9314,33,45),(0x1a8063a3c63ae5d360c,33,46),(0xc990611be6e4e44f9c,33,47),(0x37f1f664da98339f80,34,40),(0xcba2c5ffe3168cdefe8,34,51),(0x6f82a58afff869a51d4,34,52),(0x2c7a37448a218838f8,35,57),(0x12f89ca2433947c2ac,36,39),(0x6883f145d3616153c,36,40),(0x10e6ebeaec7f728a44c,36,55),(0xbf11c24a321e37892,38,47),(0x1f45fc213937bf8fe,39,49),(0x128d52d82a05b998e4,39,56),(0x54e40d77b66a828d3e,40,50),(0x3c627c00c6d708471a,40,53),(0x52f3e9a9bb8cd39fd8,41,46),(0x10482a5bddfdf7289e,41,47),(0x1d7b915925d5090836,41,56),(0x395acc50b49392d7db2,44,49),(0x5cfa71fb9df74374656,44,52),(0xb92209fc77752140c,44,55),(0x440f22edb413adeb009,44,56),(0x313e45b86e4b34f83bc,45,46),(0x309a1b27c20ed66c82c,45,53),(0x26cab58a958383dade,45,57),(0x21e6c2f006f9804c400,46,46),(0x2edc548e546fe91b080,46,50),(0x21075840de4d41eec86,49,49),(0x38512d6c245e4719838,49,50),(0x10028dd3aed43220f2a,50,51),(0x3eca785a9cae8012e74,50,52),(0x804d9f7f616a59a9c6,51,51),(0x409fbe339f7742de1cc,51,57),(0x346fa8559b82ebb8f28,54,57),(0x13ea71ce3372849fb8d,55,56),(0x5b69cc8b3e2c460a2b2,56,56)]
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
theorem conclusion : AffineWireTree.Solves t17032 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17032

namespace W113Vega13.C00.N17033
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17033
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17033.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x5ca2020ebdca8b7c47f218,0x1000100121100,[.raw 2 0x1fdf75f 12 0x1390203040132020b020706]⟩,⟨2,0x6a126058181c6e0d8a648a,0x1000100111200,[.raw 2 0x1fdf57f 10 0x139020304012d020904]⟩,⟨2,0x1e78452bfd425d9c15a2d68,0x2000100111100,[.raw 2 0x3fdf55f 10 0x139020304012b020b04]⟩,⟨2,0x12313e0908144c49df72340,0x1001001010012,[.raw 2 0x1f7ddf7 16 0x138020134012f012e020b020702030c]⟩,⟨2,0x19b05cf5e61d6a3b31e2594,0x2001001010011,[.raw 2 0x3f7ddf5 10 0x138020134020b020706]⟩,⟨2,0xd23f4024b314ec7a11c3a4,0x1001002010011,[.raw 2 0x1f7fdf5 14 0x1380201340131012d020702030a]⟩,⟨2,0x5ed0c6e48a3e58fc3aed2,0x1000110120100,[.raw 2 0x1fd77df 12 0x1390207040132020b020306]⟩,⟨2,0x17d9a185431645b05f0,0x2101001010011,[.raw 2 0x377ddf5 10 0x138020b040134020704]⟩,⟨2,0x9424a9aa73561cff57cd58,0x1001102111000,[.raw 2 0x1f5f57f 25 0xf380f340a33053214310a2b021e0618021728032315012d02]⟩,⟨2,0xa380ca4ca5b4045b5a884,0x2110110101100,[.raw 2 0x35d775f 10 0x134020b020706013802]⟩,⟨2,0x37c9d68164d7a136137990,0x2111011000011,[.raw 2 0x3575ff5 10 0x12b020b040139020304]⟩,⟨2,0x44b3d51351aa8f9a2484c4,0x1101001010012,[.raw 2 0x177ddf7 16 0x138020b040134012f012e020702030a]⟩,⟨2,0xcdd5348c064eaa18a8ec90,0x1100100120100,[.raw 2 0x17df7df 12 0x139020b0401320207020306]⟩,⟨2,0x494d80c5f4d0f298ffe368,0x1100100121100,[.raw 2 0x17df75f 12 0x139020b0203060132020704]⟩,⟨2,0x21a4711467c766947d29ae,0x102101110000,[.raw 2 0x37dd5ff 8 0x131020130020304]⟩,⟨2,0xfab8a67548bed414f8708a,0x121001010011,[.raw 2 0x377ddf5 10 0x132020b040134020704]⟩,⟨2,0x343de92851dbc5aa11ec9e,0x101101210000,[.raw 2 0x375ddff 21 0x1310201350134012d012b02240223022202030211]⟩,⟨2,0x321b1915e6a41e34a6bfd6,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020131020304]⟩,⟨2,0x3da3d0074eeb8fabbc772a,0x1012010001111,[.raw 2 0x1df7f55 8 0x130020304013102]⟩,⟨2,0x10846129c121dc20ae01ac2,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0x1a5c3d3e9a0543f82b7690,0x1001010101112,[.raw 2 0x1f77757 19 0x13501340133022e012b020b0203020f012f02]⟩,⟨2,0x115690496b09676df10e08c,0x110011001211,[.raw 2 0x35f5f75 19 0x12d0203040a390a37052e0220021d06180f0d]⟩,⟨2,0xc0b9a0d4e5d814ba6ca9a4,0x111011001211,[.raw 2 0x3575f75 10 0x12d0209020306013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17033.length) := [(0x4f3595a4565a1e81aef350,1,40),(0x10c718b2d3ee0a4ded0d016,3,39),(0x2ab28adb5f3f4c4a789c2b6,3,40),(0x108de771d6406cece90b90c,3,42),(0x9c3855eb24dd351f8f3fd8,4,40),(0x15628798ef37e4732cb6e86,7,40),(0x483e4fb541dc956ccc229c,11,14),(0xf882439a05ce4a86b94918,13,52),(0x274fdfa8e361b5be7d4921a,13,55),(0x189f1cf7078500a25f9dcd4,14,16),(0x643aded83f9676972963d40,14,35),(0x393530a63082b4491a7e4e,14,45),(0x93fbffbab2fabf643386ac,14,55),(0x360e191af5b4d0b4a994f0,15,40),(0x12ac4d870d0e757658d86ac,16,16),(0xa611c25478d32612ee4f8,16,18),(0x154693e0edc8028c23a6d78,16,24),(0x8c07b3b91efad2a8c523f2c,16,52),(0x4a16c771aa4d2a1a25a7bc,16,53),(0x14857ff69fbaecf698116d4,18,35),(0x11e56524661b5b5d42661f0,18,51),(0x44d52d01da088ac6f5928b6,20,46),(0xb8bae9de3f732bf23dded6,21,46),(0x157107e5eacf049cd25ecee,21,56),(0x125653c0fa4fa6c5d23c2b6,22,56),(0xd2ca9151fcc66c9f77bc94,23,34),(0x23b481c143f6d79c521383c,23,46),(0x1f0f30253d68d946c292aca,23,50),(0x3256daca232ffd1e59c2b28,24,34),(0x122f9fe4e5397472b679ed2,24,57),(0x18db5de1166ea5dc0d62df8,26,55),(0x2376b5466ea542a0723c510,28,56),(0x17dd6dbe5d48ed1918f5b28,29,31),(0x46573e17ae943bf988400da,29,47),(0x40b99c89daa65e49f735f02,29,51),(0x1b34719603bb656ea628eb4,30,31),(0x38dc0d0efc24c332311e1ea,30,46),(0x144ed6a87279ec40281d3b2,30,47),(0x9d85435a4ee80a51819630,30,49),(0xf675e285022ea520cfc6a8,30,52),(0xc2842cf72eb8641e49fcdc,31,31),(0x20a7423821c812eb4f1030,32,46),(0x8d8802fde3e8e492c16dbc,32,47),(0x104feb1e5a639a4927ac710,32,52),(0x4934c80710403787a3ecf4,32,55),(0x511e6d23c5439d3b3276520,33,46),(0x67481ce7e64a89100b8672,34,40),(0x49b75f065cd9b964fca912,35,40),(0x3b29994517fd093496ee2a,35,42),(0x7c38bf9502235539de2782,36,38),(0x6b0976df8eda482d331dda,36,40),(0x4cfbf5cc4cdfa395c228b5,38,46),(0x152b490f6de09cb735c076,38,47),(0x92d02443d29e855f1516ab,39,49),(0xb26150533eb7d7a82e9dbb,39,50),(0x7661a58ab0b4b054f12ea7,39,56),(0xf0da694ad2059cc45d91b3,40,50),(0x17176ff6597a4a94ddaaac,40,53),(0x9c26e7be097638a2a22a7d,41,46),(0x463dfa86b8e640b011760a,41,47),(0x544db66fda3fb0ca82472,41,57),(0x844be7ccd3bb48b2ec8f58,42,46),(0x619ab694ec2071ba3b2f6e6,43,50),(0x1d6a35e0fd7bb9f625a6873,44,52),(0x9c8db1b156bf36d5387297e,45,55),(0x2979292fb7f864d158e0d23,49,49),(0x1f8c4dca0632233a5ce91,51,55),(0xcdf1cd5264ff6267672957,53,53),(0x2a079a778fe0606ff4d4dfa,55,56)]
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
theorem conclusion : AffineWireTree.Solves t17033 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17033

namespace W113Vega13.C00.N17036
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17036
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17036.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x84669f4dab68f632,0x1000110121100,[.raw 2 0x1fd775f 10 0x1390224040132020b04]⟩,⟨2,0xb82f9745366fd728,0x111001020011,[.raw 2 0x357dff5 10 0x132020b040139022404]⟩,⟨2,0x180c807e02b3a0e50,0x1001010210001,[.raw 2 0x1f77dfd 25 0x13a020a370a340531052e052c02210220061e140314011915]⟩,⟨2,0x61cd65b13237b806,0x1001010121100,[.raw 2 0x1f7775f 8 0x13902012f020104]⟩,⟨2,0x9db1bc96ea2043ac,0x110101020011,[.raw 2 0x35ddff5 8 0x12f020104013902]⟩,⟨2,0x39f8279de607f09c,0x1001010101112,[.raw 2 0x1f77757 34 0x373a373769353c34643301a52e052d052b0227121f0e160210018c0301d21b012f02]⟩,⟨2,0x577ef522494a2a78,0x1001010121110,[.raw 2 0x1f77757 8 0x139020104012f02]⟩,⟨2,0xc47ebae36f4742b4,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13602013802]⟩,⟨2,0x5781ca4e59db8c80,0x1001012010011,[.raw 2 0x1f77df5 12 0x1360201340131012d020308]⟩,⟨2,0x3f3f3413dcc2dfac,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13601340131020308012d02]⟩,⟨2,0x28e10a8442a54738,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x1360134013106012d020304]⟩,⟨2,0x26a61d5486925ef6,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d02013601340131020308]⟩,⟨2,0x7c0126792814b61e,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0201350134013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17036.length) := [(0xefcc819ccdb7aeb4,1,44),(0xfa5f81f11e51fb83c,1,49),(0xa1e776ee2876e6dd8,1,52),(0xf51bfc1aee8a3ed18,1,55),(0x6a0daccaae494d120,3,13),(0x1a4aa8927f5f3d940,3,16),(0x2ef20a78774610e58,3,25),(0x20440091ed3c0bf20,3,31),(0x13b3e595869bec04,3,40),(0x9ac7fc8d2363be7a8,3,43),(0x33ff4bd6e14ac1a8,4,52),(0x82777e2a2cbc245e6,4,55),(0xed9d7c3e508d9118,11,16),(0x6b45c107a2d73f608,11,52),(0x3d2538f760a73422a,13,46),(0x27dd4044089a596a6,13,52),(0x3d519a125c5effb0e,13,55),(0x11f6bfd46cfaf43cc,14,54),(0x9903742cf3b9e16,14,58),(0x417107f5cf9e178c2,15,55),(0xa8acb0a41d5d9f22,16,46),(0x7bdb486c97eb8a90,17,35),(0x530e0f6918759f76,17,51),(0x1c1de2e7b30f560c4,18,58),(0x16f3dd79ef27f76d4,24,57),(0x2248ca2d38f1d0d36,24,58),(0x1251bb06b5337464,25,46),(0x1dc294b9b1f4ea8e2,25,55),(0x24f1383be5ee6f3f2,29,51),(0x1ee8edb0bec2a5394,31,35),(0x7f902bb8bff435ae,31,43),(0x131ae7825e90470a,31,50),(0x24ef08c70bf5d7340,31,58),(0x1875f57e002820862,32,51),(0x2f77225cc37166e0e,34,52),(0x4a9474dd5e68f8adc,34,55),(0x2cfc1832803c58bbc,35,46),(0x5bd76d3b13b22ffe8,35,53),(0x44c15d4b7b067f50,36,39),(0x564f65102aa2ebacc,36,50),(0x242dd5b4bfa160b,39,39),(0x514b08ef4eccfb1d,39,46),(0xbe179698407140e,39,54),(0x2b922069739ec95c8,43,46),(0x6c138d0eb810d4f6,43,54),(0x7a16ee24ddc911e9,44,44),(0xcf2010a804897a86,44,50),(0x58670c5eadaf4e43,44,51),(0x10986b2f751463539,44,53),(0x42984af48bee4d488,44,57),(0x1414aa4d7b6865cd,45,46),(0x1d2ecc2d35ff34006,45,53),(0x2c3ade9363b72e259,45,54),(0x18b2f3a532325f3de,46,46),(0x2ba2c68e5d669d3,46,50),(0x6bcbeb059e89538bd,46,57),(0xf70fde08435fa5f6,47,53),(0x2ba6a8177bfbaf669,47,55),(0x57e5664ff526516d0,47,58),(0x4e2668281b05a1f2,49,49),(0x5cee65cd5a58e9eb8,49,50),(0x171d72e0026c35287,49,55),(0x61010dd0412d6f5a5,50,50),(0x3151da445fb8b47ee,50,51),(0x2ca83b6654d7dea60,50,52),(0x7d7120f9928cadc82,50,55),(0x24275fd64f8646b66,51,51),(0x1fc9f6c09c53aacd6,51,53),(0x43e052064fea7c234,51,55),(0xb6bf50a4021c97e67,51,57),(0xae76f633bce57138,52,53),(0x1f6b2abe338050cc7,52,56),(0x7a07c76c0e1204e0e,52,57),(0x557c06f58788dbb86,53,53),(0x1abad5373832f9d3e,53,58),(0x1f306daba3f6201d1,54,54),(0x66100a67bc41c78e,54,55),(0x2dd2e0b9e86090072,54,57),(0x7a7371586e61a6c2f,58,58)]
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
theorem conclusion : AffineWireTree.Solves t17036 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17036

namespace W113Vega13.C00.N17037
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17037
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17037.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x1c93b979b7e409b0,0x1000110121100,[.raw 2 0x1fd775f 10 0x1390224040132020b04]⟩,⟨2,0xc51abd7cdc987f6,0x110101020011,[.raw 2 0x35ddff5 8 0x12f020104013902]⟩,⟨2,0x19aa18afa3126f94,0x110102001110,[.raw 2 0x35dff57 14 0x13a0201390133012f012e012b0a]⟩,⟨2,0xf5df5ff4914e7d6,0x111001020011,[.raw 2 0x357dff5 10 0x132020b040139022404]⟩,⟨2,0x40ea0dac0b2adf0,0x110101020001,[.raw 2 0x35ddffd 8 0x12f020139020104]⟩,⟨2,0x16750661955f0750,0x110101010002,[.raw 2 0x35dddff 21 0x12f0201380137023501340233032e012b02030311]⟩,⟨2,0x6198c5a6ecfb0f8,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0xb9acfb66d0fa056,0x110110201100,[.raw 2 0x35d7f5f 25 0x138020a3705350a340f330f320a2e052c021a061902131e15]⟩,⟨2,0x169a44bab22a4f90,0x1021011000011,[.raw 2 0x1f75ff5 12 0x12b02013a0139012f022208]⟩,⟨2,0x111b23cc99919c82,0x110101001210,[.raw 2 0x35ddf77 12 0x13a020139012f012e020c08]⟩,⟨2,0x10d820891513ec04,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13602013802]⟩,⟨2,0x46b0287c8dce440,0x1020110101100,[.raw 2 0x1fd775f 10 0x1340207040132020b04]⟩,⟨2,0x350eeabb0262186,0x1001011020011,[.raw 2 0x1f75ff5 12 0x13602013a0139012f022208]⟩,⟨2,0xfca94a4cfd6e74c,0x120110101100,[.raw 2 0x37d775f 23 0x138020a370f360a351e3405332332052c0213080d3213]⟩,⟨2,0x12e714c8e647cfd6,0x1001010110021,[.raw 2 0x1f775fd 8 0x136022204013a02]⟩,⟨2,0xfb190236a8d4698,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13601340131020308012d02]⟩,⟨2,0x8b97a78eed253b4,0x110120101100,[.raw 2 0x35df75f 6 0x13802013602]⟩,⟨2,0x3b764aacd6d3616,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020131020304]⟩,⟨2,0xdf3c582c6287a2,0x102101111000,[.raw 2 0x37dd57f 8 0x131020304013002]⟩,⟨2,0x1efd6e08636581a4,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0201350134013106]⟩,⟨2,0xd3d80a081b015d4,0x1001010121110,[.raw 2 0x1f77757 8 0x139020104012f02]⟩,⟨2,0x957daaae6cdcf32,0x1001010110201,[.raw 2 0x1f775fd 12 0x139012f012e020c08013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17037.length) := [(0x867713326151280,3,22),(0x27b9198ec1a30fa8,3,32),(0x17d3954ec138ffa0,3,40),(0x1ce80b8f95a881ba4,3,45),(0x8db3875cebebf7ce,3,47),(0xd6921b2edec7b50,11,45),(0x169c177cb6f39bf28,11,52),(0x2d54e8a66e25301c0,11,53),(0x87d7e9f558910b80,13,46),(0x1ac2dd3538112b50,13,51),(0xc907968e9985172e,13,55),(0x137970f038907984,16,35),(0x55723bf263377c5c,16,46),(0x1db7334b2d2d7df2,16,47),(0x256eb185bb0e4706,16,52),(0x27d49790d62cc3ba,16,55),(0x4cfa2036150de776,16,57),(0xc79b2c72fd842a60,18,34),(0x5c7f984e492ee6c,18,35),(0x18d81505ad6b219c,24,52),(0x26c5a21aca59fa92,25,49),(0x32563099f237a6a,26,55),(0x962767e63ff4af4c,29,47),(0x2ffa659bc693eaf8,29,51),(0x58e116c5cfefeec2,29,52),(0x2ca9aa8d34d1bc5c,30,55),(0x6caf7a1ef58a3946,31,47),(0x3d65186126f1e72,32,46),(0x2aedc62cb202eafa,32,55),(0x32f159cd9ec6f536,33,55),(0x3aae24dd7ba2b0a,34,44),(0xb8dcbd3f1df60c02,34,45),(0x4a54b2e7e631d0ec,34,47),(0xa97148482042d558,34,57),(0x23e4a596f220782c4,35,36),(0x2ca979a87a72a20,35,40),(0xc814217556b2248c,35,54),(0x1ede0d715506016b8,36,45),(0x235f4a93aea04c2b6,36,57),(0xa03051397ab4732,39,46),(0x231af4d88733152,39,55),(0x14a3eb0c3595ca6,40,43),(0x2eff8c3b7d45c59,40,50),(0x6707aba6da28b310,43,43),(0x1f34a6511fdd224a,44,46),(0x5190bcd800db88ab,44,51),(0x1f5357ebe0e4265e,44,53),(0xcaf2ff8105c3b452,45,46),(0x6e9a69f468e51e95,46,46),(0x14b507c93c2dfba14,46,50),(0x77a3479911fa520f,46,57),(0x761bf762afecd9bb,46,58),(0x482e0ce7cd61570,47,47),(0x9330365fc49785e2,49,49),(0xaec8d08583bc565,49,50),(0x141fa50c8d6cee05,49,52),(0x3e80d43ecfb16b23,50,51),(0xc63e8590d8bd5af3,50,54),(0x2ed8b38e18bcb33d,51,55),(0x38a4b3cc01e17f22,51,57),(0x269c2c1cb4e61ee0,51,58),(0x7d1803906be0fdb9,52,54),(0xd7f76db1a08e9f7e,52,56),(0x2af080706d8419f7,53,53),(0x3983bba583e91370,53,55),(0xe4e96d7921127d12,53,57),(0x2df707e2f2ccee7e,54,57),(0x85e6c6a71fedd754,55,58),(0xa36504c9d11b62ac,56,56),(0x16012149c0e415438,58,58)]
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
theorem conclusion : AffineWireTree.Solves t17037 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17037

namespace W113Vega13.C00.N17039
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17039
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17039.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x9b7a92e3dd6f28a,0x110201000011,[.raw 2 0x35fdff5 22 0x13902012a01290128012701261421141a461801af11]⟩,⟨2,0x23f3ecb483a83e,0x110101010002,[.raw 2 0x35dddff 21 0x12f0201380137023501340233032e012b02030311]⟩,⟨2,0x146c2ef1499e8e74,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13a02013802]⟩,⟨2,0x2342cdaa97151c0,0x2101001010011,[.raw 2 0x377ddf5 8 0x13a020134020704]⟩,⟨2,0x4a103dbca85544e,0x1001200111100,[.raw 2 0x1f7f55f 12 0x13501340131060139020704]⟩,⟨2,0x9d783f4f5477df0,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013902]⟩,⟨2,0x45517a8039a36cc,0x210110101100,[.raw 2 0x3dd775f 6 0x13802013a02]⟩,⟨2,0xe648880836270b0,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0201350134013106]⟩,⟨2,0x275988fee7b6fca,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x9f936370d2b126,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x9781e55044ba6,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13601340131020308012d02]⟩,⟨2,0x418216264cc8d30,0x110120101100,[.raw 2 0x35df75f 6 0x13802013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17039.length) := [(0x83df4973058160d0,1,55),(0xd67631c196a93810,3,4),(0xcb6f4ce0b9ef5c0,3,13),(0x94376c82d795f64,3,15),(0x1fb1898121d1525c,3,16),(0x1b241cef090902b4,3,25),(0x2481d72052b38d38,3,30),(0x288c40ee09903264,3,33),(0x6fc9e2db3b1c3a94,3,36),(0x2488f2a25cc492f0,3,44),(0x8c4c8b172b156390,3,45),(0xf1dc82ecfaaa1ac,3,50),(0x69dde7a301e5cfee,3,51),(0x1509fc5d9c80067b2,3,57),(0x4d105e72f503e9a8,4,55),(0x8b6e77e56edf7d0,11,24),(0x290f66b91586b038,11,52),(0x428638b3260af23c,11,58),(0x69409268a30ed20,13,24),(0x287927cc4723d0c,13,47),(0xc7fcc33d94e6d02,13,52),(0x1249049176651f28,14,34),(0x4cfa8c3557af76,15,40),(0x10be96ed1a5c0130,15,47),(0x2294b14b965270c0,16,46),(0x2aa3981490bbb79a,16,52),(0x84ef0c2cff648a0,16,55),(0xec15550183fe6c4,18,35),(0x1e9aaf5d0c8d104,24,56),(0x139b3ed1a19a3d5e,30,46),(0x644fd6a5424a0c8c,31,35),(0x1f56e1a81053461a,31,45),(0x2ab1275c995d9afa,31,57),(0x2f21acba7ada232,34,40),(0x286d16d877356ac8,34,52),(0x32ea7ec708d0488,35,40),(0x45d1b98a794bb2,35,44),(0x4f5724d5133e62b0,35,45),(0xa25fe14ae9913cec,35,46),(0x6ba3f86a91a3be44,35,47),(0x1312fe0ad6b91298,35,49),(0x5f3d68dc91cb6470,35,51),(0x2b8e17deb7baba,39,49),(0x57b58e6b86cd7c,39,58),(0x3c04b8ef76dd6f3,40,50),(0x3c6961ed3091f30,40,53),(0x2adf331b92c9fe1,40,54),(0x30623d453ac3d594,43,50),(0x2cb6408b1390f44,43,54),(0x3c3112393c95f48f,44,57),(0x4218fe4ed600a90,45,45),(0x2324e2b8c3b3c878,45,46),(0x32379f7f3a299bd2,45,47),(0x2d7869f32886721d,45,50),(0x22d75f68d921bb0,45,56),(0x12ff58934eac2a69,45,57),(0x23cd8ba791bdff87,46,50),(0x3544a1747640e24,46,51),(0x2fdacb8cb4d70b15,46,54),(0x5c7999647468f879,46,57),(0x3f4a2d53c74cd5fc,47,56),(0x7d702a727033a89c,47,57),(0x2409c0195b340ff0,49,49),(0x38bceb4b7c58efb9,49,50),(0xc0dc6b540405b75,49,51),(0x1cd8248ca77d5a21,49,52),(0xb4d64fc3dcc9eb6,49,58),(0x3bdc9a4dd0e6a1d3,50,51),(0x2ca2a85bdb49cac4,50,52),(0x2fb435684f022e68,50,55),(0x89a8be9ad45fd097,51,56),(0x2698aeb36d12e84e,51,57),(0x8ed4e8579eb1d38d,52,58),(0x190485244e7c2f76,53,55),(0x1243d4f8d5e72fc7,53,56),(0x2f6bdd7323ba8358,54,55),(0x2e6c5e06ef31d32f,55,58),(0x3a1ba5562304a429,57,57),(0x96ad88c1e1e671a5,58,58)]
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
theorem conclusion : AffineWireTree.Solves t17039 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17039

namespace W113Vega13.C00.N17040
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17040
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17040.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,7784,0x110211000011,[.raw 2 0x35f5ff5 12 0x13902070401350134013106]⟩,⟨2,0x2ab0e,0x110201000011,[.raw 2 0x35fdff5 22 0x13902012a01290128012701261421141a461801af11]⟩,⟨2,47051,0x1121001000011,[.raw 2 0x177dff5 8 0x13702013a020404]⟩,⟨2,29222,0x20110111100,[.raw 2 0x3fd755f 8 0x13a020404013702]⟩,⟨2,43012,0x110101010002,[.raw 2 0x35dddff 21 0x12f0201380137023501340233032e012b02030311]⟩,⟨2,93747,0x1101021010011,[.raw 2 0x177ddf5 8 0x136020b04013a02]⟩,⟨2,0x20652,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013902]⟩,⟨2,1489,0x1121001010011,[.raw 2 0x177ddf5 23 0x1437053505330a32052c021d021a040f020d1913013a02]⟩,⟨2,0x20e2f,0x20110101100,[.raw 2 0x3fd775f 23 0x13a021437053505330a32052c021d021a040f020d1913]⟩,⟨2,75927,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13602013802]⟩,⟨2,8547,0x10120101100,[.raw 2 0x3ddf75f 8 0x13a020136020b04]⟩,⟨2,35526,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1b281,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0201350134013106]⟩,⟨2,40267,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,19525,0x1012010001111,[.raw 2 0x1df7f55 10 0x13a0137013506013102]⟩,⟨2,24637,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,19779,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d02013601340131020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17040.length) := [(3457,0,0),(5968,0,1),(5752,0,2),(5546,0,3),(6294,0,4),(4706,0,5),(5272,0,6),(5440,0,7),(5373,0,8),(4667,0,9),(5633,0,10),(5972,0,11),(5305,0,12),(2883,1,1),(5938,1,2),(0x55f85a,1,3),(6004,1,4),(4848,1,5),(5758,1,6),(5526,1,7),(5119,1,8),(5683,1,9),(5569,1,10),(6084,1,11),(5543,1,12),(0x6b162,1,46),(0x1101b4,1,47),(0x2337a6,1,55),(2883,2,2),(5568,2,3),(5646,2,4),(5748,2,5),(5392,2,6),(4874,2,7),(5951,2,8),(4761,2,9),(5289,2,10),(5496,2,11),(5389,2,12),(2824,3,3),(5544,3,4),(5557,3,5),(5537,3,6),(5548,3,7),(5564,3,8),(5562,3,9),(5583,3,10),(5556,3,11),(5561,3,12),(0x40fda,3,15),(0x42684,3,31),(0x286ab,3,34),(0x3cc170,3,35),(0xf5a63,3,36),(30673,3,41),(0x2446be,3,45),(0xe1ff1,3,47),(0x2a6806,3,51),(0x189e1c,3,56),(0x36d390,3,57),(2928,4,4),(5291,4,5),(5372,4,6),(5092,4,7),(5790,4,8),(4759,4,9),(5431,4,10),(5472,4,11),(5243,4,12),(3219,5,5),(5254,5,6),(5896,5,7),(5408,5,8),(5636,5,9),(5285,5,10),(6192,5,11),(6298,5,12),(3009,6,6),(5552,6,7),(5525,6,8),(6361,6,9),(5713,6,10),(5022,6,11),(5281,6,12),(2867,7,7),(5943,7,8),(5637,7,9),(5841,7,10),(4688,7,11),(5305,7,12),(0x114f72,7,55),(2517,8,8),(5897,8,9),(5504,8,10),(6445,8,11),(6043,8,12),(3487,9,9),(5956,9,10),(4037,9,11),(4992,9,12),(2918,10,10),(5191,10,11),(5374,10,12),(2528,11,11),(5227,11,12),(0xd07ac,11,46),(0x19b2d5,11,47),(0x35e483,11,51),(0xaf46d,11,52),(99804,11,53),(0x2ccee,11,55),(2779,12,12),(0x2ca4f,13,46),(19853,13,54),(0x27e01,13,55),(24176,16,46),(0x26b35,16,52),(0x5525e,30,46),(0xfbf81,31,35),(0xccca1,35,44),(0x3a27f,35,45),(0x22a355,35,46),(0x178ee4,35,47),(0x53978,35,51),(0xa7a0d,35,52),(0x17b79f,35,54),(0x1a4e8,35,57),(14575,40,50),(742,40,53),(11213,40,54),(8713,43,54),(0x587c4,44,49),(0x83e93,44,51),(0x1affe2,44,57),(0x562de,45,45),(0x3b15a,45,46),(0x33d84,45,47),(0xd549f,45,53),(0x17a99a,45,57),(0x6c97f,46,50),(0x7bb45,46,56),(0x67f74,46,57),(0x6aa21,47,50),(61200,47,53),(0xb82c7,47,57),(0x1ac4e,49,50),(0x1cfa79,50,51),(0x82934,50,55),(94170,50,57),(0x30b71,50,58),(1130,51,52),(0xa8ef3,51,53),(0xe1a3f,52,56),(0xafacb,52,57),(0xe34eb,53,55),(0x8bf5b,53,57),(0x21b85,54,55),(0x25aeb,54,58),(0x830e9,55,57),(0x167078,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(648,![27,-24,-35,0,-1,6,-21,40,-3,-15,21,-7,4]),(432,![28,9,15,0,18,-6,-16,-13,1,-40,-9,21,1]),(769,![3,17,-17,0,-14,16,-3,-21,30,-22,-1,-40,-20]),(2366,![27,17,-6,0,12,-40,16,-1,-7,15,13,-13,-21])]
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
theorem conclusion : AffineWireTree.Solves t17040 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17040

namespace W113Vega13.C00.N17044
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17044
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17044.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1f57e851e769d5879c33bc,0x1000100121100,[.raw 2 0x1fdf75f 21 0x139020538053605320531052e021f080d0a030f11]⟩,⟨2,0x3a69408e1203132dc45500,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13902012d020904]⟩,⟨2,0x31487bb0921ab3c7791da,0x111011020011,[.raw 2 0x3575ff5 21 0x538053605320531052e021f080d0a030f11013902]⟩,⟨2,0x368f5366b8cf34743b645a,0x20110101100,[.raw 2 0x3fd775f 14 0x1380136012b060132020c020b06]⟩,⟨2,0xfb44273f2b87c43e0d726,0x1020110101100,[.raw 2 0x1fd775f 17 0x23801370234012b0125030b0132020b04]⟩,⟨2,0xc3d2cedb534b1802ee058,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1390131012b020308012d02]⟩,⟨2,0x578280112134006045c10,0x110110201100,[.raw 2 0x35d7f5f 14 0x13602070401330132012e020c08]⟩,⟨2,0x2fd761131434f72225de,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x1390131013006012d020304]⟩,⟨2,0x62a83e09dd97f51fd93b4,0x1110010001112,[.raw 2 0x15f7f57 16 0x1370201390131012f012e012b02030c]⟩,⟨2,0x1d55b75c21d5d644766dd8,0x2110010001111,[.raw 2 0x35f7f55 10 0x1370201390131012b06]⟩,⟨2,0x842bdf39db8cdcad8e844,0x1210010001111,[.raw 2 0x1df7f55 6 0x13702013102]⟩,⟨2,0xb84da2e67fd809d52d9ee,0x1121001010011,[.raw 2 0x177ddf5 14 0x132020c020b0601380136012b06]⟩,⟨2,0x29f819656262a959e0bb0,0x1001211010011,[.raw 2 0x1f75df5 12 0x1350131012b022408013602]⟩,⟨2,0x3ec2cee5055e23bbbf05c,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d0201390131012b020308]⟩,⟨2,0xd2664f69a82b3c8a91fa,0x110011001211,[.raw 2 0x35f5f75 12 0x12d02030401390131013006]⟩,⟨2,0x6ac784499d7834cca5c6e,0x1101001210011,[.raw 2 0x177ddf5 18 0x1330132012e020c020b0a01380136012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17044.length) := [(0x242aaf395cbc5880459704,1,18),(0x146ac820cfea7496cbc690,3,31),(0xf3c4454c00fb4e799d5be4,3,33),(0x2d951a6a83fa78e9f3889c,3,38),(0x1b4c98e0dac2b7371c0f9e,3,39),(0x191195548b291b9196887a,3,40),(0x23a281d996e30a82dd833a,3,41),(0x82599721b0c41fa1843c6,3,42),(0x3e8fbc9be7b291642a6a8c,13,43),(0x140f65c7ecb6de7cff8bca,13,51),(0x71f1df080ef6da0da780ae,13,55),(0x42bb0ea07aedcd4735030,14,39),(0x882f81b8394ccdb8715d6,16,47),(0x337797b72748242aae49d2,16,50),(0x11b6d07764d5f1d0b40444,16,52),(0x4926af013d7c392c68b228,16,54),(0x735ce1d381ff42d7f56934,16,56),(0x1d28f969a8b0293102344,17,39),(0x3bb7e157ddabc02e2491a0,17,57),(0x13cdc2c448b2718f278f9e,18,51),(0x206930944b61ac66ad6782,19,46),(0x1e53420c1899c55551e104,19,57),(0x443cf87eb9a652d2f67408,20,46),(0x1942b333eb2357a681afc,20,56),(0x281569674632c7e7b7aca6,22,55),(0x3c455dbeb4eebafda9305e,23,46),(0xe87c7666074be96973d5c4,24,35),(0x1806f28ca2b1967fde567c,24,46),(0xa0afcc1ddcf009ab66f104,24,50),(0x246d6108af37a3031e859c,24,57),(0x9ada622f3d4a9742446444,25,36),(0x5222a470614aa001817dac,25,43),(0x2d36ecb3be35749ce761b2,25,56),(0x6431abc159b74b08309226,26,51),(0x90331c835c499653962ec,27,51),(0x2408b16ab6a87a6def547c,28,36),(0x13ef751b58824f78921388,28,46),(0x34eeac10fc2db51ce487f8,29,29),(0xe6a056eab556123cc7628,29,31),(0x1da149a42daa0808ff0b24,29,46),(0x586fd50592715a8313bd0,29,50),(0x1c22034be54f367c1d3f8e,29,51),(0x17c5ff5f4b11b1ca999228,29,57),(0x5766283c353b502b83cb5c,30,46),(0x16a82fcdf3eb20dc4607a,31,39),(0x3890fdfee1b704b971ba5c,31,46),(0x134bf45dedfac9d98af006,31,49),(0x4eb26bab5ee0b7f969c63a,31,50),(0x526ca534a492be5e041978,31,54),(0x108a95c54ece4899076a7d8,32,36),(0x4be430474c15f3e2783ae,33,46),(0xa5474a9da2754632dd990,33,51),(0x4f416c74ace76f459d066,35,40),(0x9dcabae1f42a6a348035a,35,55),(0x194cca0251e8b6a47ea5a,36,50),(0x1b3bb5fc1a926788df1c,39,39),(0x6dfec59a561a3f0d88d18,39,45),(0x41bbb00f91a2eebf450d4,39,50),(0xc6016cd8d8fd3fc013d88,39,57),(0xe5d18f65aa5871a23b3d,40,43),(0x618a674e9db906b5a835e,40,50),(0x5a0ed9a1bbd0d94010ec,40,51),(0x433f354cb7ba78e73f607,40,54),(0xa57fff1f7eeee5694ccba,40,56),(0x30964de6fe7aa82a3e29b,41,46),(0x2e18007fea963adbcfce4,41,51),(0x635a6b95ba1c473cab766,42,46),(0x532818de96bc2824c813d,42,54),(0x21e9786ecd47cd59fe9c54,43,43),(0x1b506b23463694b25762dd,49,57),(0xb4c571a78d1aa7f878b267,52,56),(0x2f8d14f124626a369612ea,53,53),(0x101c4e8835acd3fe639bcc4,53,57),(0xc37a56b72f6e662228b5,54,54),(0x8cd41ff559ad965ac857c6,55,55),(0x224e73bac47a735aa24c97,56,56)]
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
theorem conclusion : AffineWireTree.Solves t17044 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17044

namespace W113Vega13.C00.N17045
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17045
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17045.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x5981999,0x112011000011,[.raw 2 0x35f5ff5 10 0x1390201350134013106]⟩,⟨2,0x1d6b616,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138020c04013902]⟩,⟨2,0x8f1b37f,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1350134013106013902]⟩,⟨2,0x61959a6,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1350134013106012d02]⟩,⟨2,0x5e99b90,0x20110101100,[.raw 2 0x3fd775f 14 0x13901380134060132020c020b06]⟩,⟨2,0x67a8ea,0x201101110000,[.raw 2 0x3f5d5ff 6 0x13102013702]⟩,⟨2,0x32ca7b8,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0201350134013106]⟩,⟨2,0xa468879,0x110101010002,[.raw 2 0x35dddff 29 0x12f02193732351e3428335f2e1e2b01270a230a2202160a123c037319]⟩,⟨2,0x79de869,0x1210010001111,[.raw 2 0x1df7f55 6 0x13702013102]⟩,⟨2,0x3766012,0x110110201100,[.raw 2 0x35d7f5f 21 0x1390238013702360125030b01330132012e020c08]⟩,⟨2,0x147980d,0x1121001010011,[.raw 2 0x177ddf5 14 0x132020c020b0601390138013406]⟩,⟨2,0xa1769b,0x1001001210011,[.raw 2 0x1f7ddf5 21 0x1330132012e020c0801390238013702360125030b]⟩,⟨2,0x45f215f,0x1101001210011,[.raw 2 0x177ddf5 18 0x1330132012e020c020b0a01390138013406]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17045.length) := [(0xc337b,0,0),(0x186699,0,1),(0x186502,0,2),(0x18663b,0,3),(0x18662c,0,4),(0x186725,0,5),(0x186664,0,6),(0x186743,0,7),(0x186614,0,8),(0x186670,0,9),(0x1866e8,0,10),(0x18660d,0,11),(0x1866b7,0,12),(0xc335d,1,1),(0x1868a9,1,2),(0x1866ae,1,3),(0x186733,1,4),(0x186574,1,5),(0x186691,1,6),(0x186544,1,7),(0x1866ee,1,8),(0x1866b0,1,9),(0x186579,1,10),(0x186736,1,11),(0x186648,1,12),(0x125132e3,1,36),(0x7ec19730,1,47),(0x41715f5a,1,53),(0xc35de,2,2),(0x1865b2,2,3),(0x186710,2,4),(0x1863fb,2,5),(0x1868ae,2,6),(0x186335,2,7),(0x1867ec,2,8),(0x186814,2,9),(0x186446,2,10),(0x18672f,2,11),(0x186749,2,12),(0xc331d,3,3),(0x18664a,3,4),(0x1866e2,3,5),(0x1866fe,3,6),(0x1866c7,3,7),(0x186674,3,8),(0x1866a8,3,9),(0x1866ef,3,10),(0x186622,3,11),(0x1866d5,3,12),(0x19a49b34,3,16),(0x2f3f7b2b,3,24),(0x1413c7a4,3,25),(0xaf5297b9,3,34),(0xb44746ac,3,35),(0x10f088f76,3,44),(0x18227980,3,55),(0x495600e2,3,56),(0xc331e,4,4),(0x186659,4,5),(0x1866c4,4,6),(0x186659,4,7),(0x1866ca,4,8),(0x18670e,4,9),(0x186642,4,10),(0x18664f,4,11),(0x1866ef,4,12),(0xc33e8,5,5),(0x1865a3,5,6),(0x18681a,5,7),(0x1865de,5,8),(0x1865ce,5,9),(0x1867a5,5,10),(0x18661c,5,11),(0x18662e,5,12),(0xc3356,6,6),(0x1865c1,6,7),(0x1866e5,6,8),(0x18668b,6,9),(0x1865aa,6,10),(0x186757,6,11),(0x186647,6,12),(0xc3432,7,7),(0x18657d,7,8),(0x1865a7,7,9),(0x1867e9,7,10),(0x1865c0,7,11),(0x186650,7,12),(0xc337f,8,8),(0x1866e2,8,9),(0x186618,8,10),(0x1866f1,8,11),(0x18668d,8,12),(0xc3366,9,9),(0x1865dc,9,10),(0x1866d7,9,11),(0x18666f,9,12),(0xc33cb,10,10),(0x186641,10,11),(0x18663f,10,12),(0xc3361,11,11),(0x1866bc,11,12),(0xc3326,12,12),(0x58411cd6,12,46),(0x163e84b7,13,46),(0x29e24f83,14,51),(0x55af260,16,46),(0xf034d56,16,51),(0x2200c07,17,51),(0x401e8865,18,50),(0x1d596041,18,51),(0x57e52f1,18,56),(0xa0ef59f,24,46),(0xd107e0f,24,50),(0x1dc9b1e7,24,51),(0x6ddf125,24,52),(0x244dee16,24,54),(0xf065154,24,55),(0x1ea0d99d,25,46),(0xf81ccd1,26,51),(0x15ce776b,29,56),(0x175ed95,31,51),(0x152fc521,31,52),(0x9b37a29,31,55),(0x66102a3f,34,36),(0x61dee0e3,36,44),(0x550d494e,36,47),(0x226259ba,36,49),(0xb68209a6,36,50),(0xb94da3ad,36,51),(0x6dc1dd58,36,54),(0x1baa7768,36,55),(0x51ec7c9c,36,56),(0x2574fda3,36,57),(0x262d124,39,46),(0x51f0091,39,50),(0x2079c52,39,51),(0x108ea08,39,52),(0x1cb1d53,39,54),(0x1874940,39,55),(0x16beffd,39,56),(0x1cbd4799,43,50),(0x1fda4f0e,43,54),(0xad007e39,43,55),(0x2702ddec,43,56),(0x347f6e9b,44,46),(0x1a2f5a13,44,52),(0x41dcc2c3,46,48),(0x28a4e63e,46,52),(0x172438a5,46,53),(0x1f7d027,46,55),(0x3dd978dc,46,56),(0x648068d,49,52),(0x58915f97,50,57),(0x4a90f22,51,52),(0x5aa9cfe1,51,53),(0x1d0daa1c,51,55),(0x1fb30a1b,52,53),(0x11c8661d,52,56),(0x1aba9f09,53,53),(0xad3499,53,56),(0x203406cc,54,54),(0x10f78b17,54,57),(0x330e08c5,55,55),(0xa48f1d5,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x447c3a,![1,-2,-4,0,0,2,-2,2,-1,-1,2,0,-1]),(0x6d81b,![12,-16,-40,5,-1,19,-17,23,-10,-11,17,-5,-6]),(0xc23ce,![2,17,30,-8,32,-19,-21,-40,21,18,-19,9,-5]),(0x11e265,![24,-32,4,24,17,2,-40,12,-8,-19,2,19,-23]),(0x643019,![13,12,-2,-12,-18,4,13,-14,-5,-8,4,40,-18])]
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
theorem conclusion : AffineWireTree.Solves t17045 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17045

namespace W113Vega13.C00.N17047
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17047
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17047.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x6429c1148c0200df6b8e,0x1000100121100,[.raw 2 0x1fdf75f 10 0x139020132020b020706]⟩,⟨2,0xbc5d25dd374eac216a48,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13902012d020904]⟩,⟨2,0x6b4f5f5d9f8e90f6262e,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13902012b020b04]⟩,⟨2,0x33b83b97567235c1796c,0x111011020011,[.raw 2 0x3575ff5 10 0x132020b020706013902]⟩,⟨2,0x1ae93b771213cc2eb08a,0x111001020011,[.raw 2 0x357dff5 10 0x132020b040139020704]⟩,⟨2,0x1c2a53fc53ba09748d63,0x110101010002,[.raw 2 0x35dddff 29 0x12f020a390a381e37143514343c2e01270a1902180217081246035519]⟩,⟨2,0x758f89eb47a1444f1c30,0x110110201100,[.raw 2 0x35d7f5f 30 0x13602070450393738053337321e2e012732230a212a190a130a1201a017]⟩,⟨2,0x1362e461e5871fdd4e0f,0x110101011002,[.raw 2 0x35ddd7f 25 0x12f0203040f390f380a371e2e05250a2404190418020e2313]⟩,⟨2,0x24fa6289290cf0b8517c,0x1020110101100,[.raw 2 0x1fd775f 10 0x1340207040132020b04]⟩,⟨2,0x9163823ddad316905c9c,0x1021011010011,[.raw 2 0x1f75df5 19 0x5320a2b022102190218020f020d0f0f013602]⟩,⟨2,0x15e9eddf00780ca85982,0x121001010011,[.raw 2 0x377ddf5 10 0x132020b040134020704]⟩,⟨2,0x17d3be7a86349626cf5e,0x110011001211,[.raw 2 0x35f5f75 12 0x12d02030401390131013006]⟩,⟨2,0x4ad25edf1cf9402fe263,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d0201390131012b020308]⟩,⟨2,0x3a8dc7c910586428bb6b,0x110012001111,[.raw 2 0x35f7f55 12 0x12d02030401390131012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17047.length) := [(0x129e7a9155a7316a979f0,1,56),(0x113da2fd399218bd5aeac,3,13),(0x420f4502c613dcdaceac,3,20),(0xd611873f134e41e851e2,3,26),(0x30b7f7b76965f5213adb8,3,27),(0x4a1e76db18e1d81dacf4e,3,33),(0x4cc4eab7340a1c55469b,3,38),(0x6e125ac666379ff39f3e,3,39),(0x62b9d1d8569f7ea5fe98,3,40),(0x6b59d9c6e8405af33575,3,41),(0x1db4b9dbce0b1fdb1afea,11,52),(0x2b4cda4fb6b681b07f80a,13,43),(0xb2e67906a736b0aa6160,16,46),(0x4779309d72c2b2d7e4b8,16,47),(0xfa2cf7ce1a4c26d0a730,17,51),(0x16224b8325a0781c717a8,18,50),(0xe4091e61a37c7d819b78,18,51),(0x131a09ac91617b5304ac,19,46),(0x858a5653fafb468a42b4,20,46),(0xf54ef291820104fac8c8,23,46),(0x1777ea9a2a02c03a0f3ee,23,50),(0x5b7a94bff2c830930416,24,45),(0xc9a23dbd250d53946c94,24,46),(0x804571d2cc54d159036,24,57),(0x9390fa43b1a875f11c8,25,25),(0x64c0e02ed766e6f894b4,25,36),(0x8f0175d54247080a420,25,43),(0x12e5aacb7e35b74a1ce20,25,46),(0x2da19a6d6139d5d5257c,25,53),(0x744db478a7d9bb3d7ea4,25,55),(0x135a7f8121d252c8b8d3a,26,51),(0x8526479e7e0aea456c70,29,29),(0x1aec7528e58833fd21e3c,29,36),(0x5c22855d51a78ece1fec,29,49),(0xa4172a907f6d360bc626,29,51),(0x9b07d2022aedf5c20f3a,30,43),(0x3b09ba7badb9e644790c,31,31),(0x3cda71bbfdf86419a8e,31,39),(0xcf400e1d746677169bca,31,46),(0x265fa9006d8bdbe02b4,31,49),(0x424b5e50c1bdf3bafed2,31,50),(0x1cce08994e04ffec9676e,31,54),(0x584763ec27fa9226f6624,32,36),(0x20de26a4f126bb725180a,33,46),(0x3d34c422ec61e17ac8ac,34,40),(0x9de735694e7eba69cd4,35,40),(0x14357df9482a2b0becbb2,35,55),(0x1ac9bfbd9a3149b7e715c,35,56),(0x1a39d10fc762fd4c213c,36,40),(0x1f97f3cf91b187ed042c,36,41),(0x1e3f989e91eb162e3a6a,36,50),(0xa6cad1fe9cd31c30842,38,54),(0x4930528cbf3e27c68c,39,39),(0x14c24a56488d46b9c4b1,39,45),(0x254d30a128f18d71c0ad,39,46),(0x22a83e8b512db503a34a,39,50),(0x24de0ea587162d61f2ef,39,54),(0x2dcdd63ad94fae9ab8d2,39,56),(0x1f608e5392253a5d3baa,39,57),(0x15ebaac148f7d0e8ba79,40,55),(0x18432b60eb0c820a9,41,46),(0x29581a572c64220361ce,42,46),(0x5689ddc43e677ff378aa,44,54),(0x4c36469fd556525d418cc,44,56),(0x3f94e49000b83a6273084,45,54),(0x2adf3cae3d5913d1e5a8b,45,56),(0x48859c1b0909d783138b,48,51),(0x8d83457ebfc0db44db0e,49,54),(0x14d232d115a0a1310dfb6,49,57),(0xf3a7b352af49d4c7b4f5,50,56),(0x130410ab077b9ce0f440c,51,56),(0x2622b344bbafdbce6faf3,51,57),(0x42206a668f85ba41bcc2,52,55),(0xe988e81022073d45f610,53,53),(0x32ed55624053f4db6128d,53,56),(0x28d7433475271d1b00b12,53,57),(0x2e58afae84ed1399071ad,55,55),(0x325547eb021de90ba8e7,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t17047 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17047

namespace W113Vega13.C00.N17048
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17048
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17048.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x1926e,0x112011000011,[.raw 2 0x35f5ff5 10 0x1390201350134013106]⟩,⟨2,0x3d91e,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1350134013106013902]⟩,⟨2,27264,0x1020100111100,[.raw 2 0x1fdf55f 25 0xa352d340a331e320a2c0a24021d041a02180c0f3715013902]⟩,⟨2,0x590e0,0x110101010002,[.raw 2 0x35dddff 29 0x12f020a381e371e351e340a33462e01270a1902180217081246035f19]⟩,⟨2,77726,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013602]⟩,⟨2,5590,0x1021011010011,[.raw 2 0x1f75df5 19 0x5320a2b022102190218020f020d0f0f013602]⟩,⟨2,0x25a75,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0201350134013106]⟩,⟨2,15211,0x1210010001111,[.raw 2 0x1df7f55 6 0x13702013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17048.length) := [(12096,0,0),(24431,0,1),(25071,0,2),(25029,0,3),(24535,0,4),(25457,0,5),(24800,0,6),(24448,0,7),(24804,0,8),(26243,0,9),(25706,0,10),(24676,0,11),(26109,0,12),(12362,1,1),(25277,1,2),(25096,1,3),(24657,1,4),(25279,1,5),(24965,1,6),(24658,1,7),(24698,1,8),(25959,1,9),(25425,1,10),(24839,1,11),(26059,1,12),(0xd62cb,1,24),(0xa6b58,1,47),(12605,2,2),(25230,2,3),(25236,2,4),(24868,2,5),(25147,2,6),(25037,2,7),(25289,2,8),(25168,2,9),(25019,2,10),(24905,2,11),(25160,2,12),(12427,3,3),(24795,3,4),(25318,3,5),(24894,3,6),(25145,3,7),(24830,3,8),(25395,3,9),(24820,3,10),(25698,3,11),(25378,3,12),(29950,3,13),(0x5551f,3,16),(0x94cb7,3,24),(0x22f22,3,25),(0x168a15,3,34),(0x3de883,3,35),(0x536921,3,44),(0x32e638,3,50),(0x1d6aca,3,52),(0x458422,3,55),(12303,4,4),(25524,4,5),(24985,4,6),(24621,4,7),(24821,4,8),(25752,4,9),(25365,4,10),(25207,4,11),(25424,4,12),(0x3a55e6,4,36),(12413,5,5),(25253,5,6),(25285,5,7),(25455,5,8),(24626,5,9),(25193,5,10),(24713,5,11),(24598,5,12),(12565,6,6),(24760,6,7),(25206,6,8),(25385,6,9),(25246,6,10),(25112,6,11),(24873,6,12),(12407,7,7),(24608,7,8),(26147,7,9),(25466,7,10),(24800,7,11),(26431,7,12),(0x391746,7,36),(97083,7,56),(12364,8,8),(25393,8,9),(25358,8,10),(25076,8,11),(25149,8,12),(11784,9,9),(24289,9,10),(25661,9,11),(24214,9,12),(12346,10,10),(25786,10,11),(23891,10,12),(11871,11,11),(26225,11,12),(12616,12,12),(0x28972,13,46),(0x2b9e5,13,51),(0x99962,14,51),(0x40c65,15,56),(0x4eed7,16,46),(0x39d06,16,56),(0x233ef,19,51),(70911,22,51),(0x1495ae,24,46),(0xb7d1f,24,50),(63740,24,52),(0xb7821,24,54),(0xf8e9b,26,51),(0x1bc6d,28,51),(0x3df4f,30,51),(0x32594,31,34),(0x9e5ac,31,50),(0x32e9b,31,51),(0x25bb3,31,54),(0x2a8c4,31,55),(0x4ee2a,33,51),(6683,34,39),(0x94596,35,43),(0x2e74e2,35,46),(0x5fecc,35,51),(0x26dd37,35,56),(0x26e4d3,36,36),(0x3117e9,36,44),(0x3c3df,36,47),(0x166b2d,36,49),(0x2c3b0f,36,50),(0x2d256b,36,54),(0x2d38d9,36,57),(259,39,47),(1678,39,50),(31380,39,52),(19903,39,54),(0x1a7cc,43,50),(0x158e42,43,55),(83316,44,46),(45544,44,54),(0xd1f69,44,56),(0x325d38,45,46),(0x8972d,45,47),(0x16f400,45,52),(0x157493,45,56),(0x3ea4aa,46,50),(0x72c07,46,51),(53125,46,53),(0x197cb8,46,55),(0x4460e,47,54),(0x7cf4d,49,50),(0x6abe7,49,54),(0x1aa2a9,50,51),(0x2ffed6,50,56),(0x1c12e6,50,57),(0x89a07,51,57),(70396,53,53),(0x2e13d,54,54),(0x91607,54,56),(0x89502,55,55),(0x17d37b,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(68877,![1,-2,-4,0,0,2,-2,2,-1,-1,2,0,0]),(605,![13,-19,-40,-1,-3,18,-18,21,-7,-6,18,0,-1]),(178,![12,-14,20,5,-5,10,22,-2,-40,-31,8,-7,10]),(33,![31,23,0,3,17,-10,5,27,12,-40,-24,22,-32]),(2378,![4,4,-8,23,18,-20,6,3,13,-9,13,-40,8]),(825,![5,11,2,12,-4,-10,-12,21,-9,5,-16,11,40])]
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
theorem conclusion : AffineWireTree.Solves t17048 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17048

namespace W113Vega13.C00.N17052
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17052
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17052.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,5266,0x1100100121100,[.raw 2 0x17df75f 8 0x13a020132020704]⟩,⟨2,51048,0x2100100111100,[.raw 2 0x37df55f 6 0x13a02012b02]⟩,⟨2,69610,0x1000110121100,[.raw 2 0x1fd775f 10 0x1380224040132020b04]⟩,⟨2,13583,0x1100100111200,[.raw 2 0x17df57f 14 0x13a02013701360135012d012b0a]⟩,⟨2,0x268a2,0x110110201100,[.raw 2 0x35d7f5f 14 0x13602070401330132012e020c08]⟩,⟨2,48225,0x110101020011,[.raw 2 0x35ddff5 8 0x12f020104013802]⟩,⟨2,0x2e1a2,0x110101010002,[.raw 2 0x35dddff 19 0x12f02013501340133022e012b020b0203020f]⟩,⟨2,25027,0x11011020011,[.raw 2 0x3d75ff5 8 0x132020704013a02]⟩,⟨2,10212,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013a02]⟩,⟨2,14465,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020136020404]⟩,⟨2,62487,0x1001010121100,[.raw 2 0x1f7775f 8 0x13802012f020104]⟩,⟨2,43335,0x1102110000,[.raw 2 0x3f5f5ff 19 0x13702013501340133022d012b020b0203020f]⟩,⟨2,8678,0x1101210000,[.raw 2 0x3f5ddff 21 0x13702013501340133022d012b0422020b02030211]⟩,⟨2,0x237cf,0x1001102111000,[.raw 2 0x1f5f57f 19 0x237013501340233012b02090203030f012d02]⟩,⟨2,6790,0x1001001210011,[.raw 2 0x1f7ddf5 14 0x1330132012e020c080136020704]⟩,⟨2,57910,0x1001010121110,[.raw 2 0x1f77757 8 0x138020104012f02]⟩,⟨2,39917,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0201350134013106]⟩,⟨2,32322,0x1021011010011,[.raw 2 0x1f75df5 19 0x5320a2b022102190218020f020d0f0f013602]⟩,⟨2,12392,0x110012000111,[.raw 2 0x35f7fd5 19 0x12d020237013501340233012b02090203030f]⟩,⟨2,6682,0x1001011210001,[.raw 2 0x1f75dfd 16 0x1380133012f012e012b0a0136020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17052.length) := [(1057,0,0),(2975,0,1),(1674,0,2),(2738,0,3),(1941,0,4),(2235,0,5),(2462,0,6),(1854,0,7),(2546,0,8),(2664,0,9),(3454,0,10),(2134,0,11),(2944,0,12),(1845,1,1),(1295,1,2),(2317,1,3),(3142,1,4),(2466,1,5),(789,1,6),(1307,1,7),(3109,1,8),(3213,1,9),(2325,1,10),(3547,1,11),(1889,1,12),(40205,1,55),(1518,2,2),(2672,2,3),(1663,2,4),(2087,2,5),(3930,2,6),(3156,2,7),(1938,2,8),(1948,2,9),(3058,2,10),(1360,2,11),(3062,2,12),(0x22dd5f,3,3),(2785,3,4),(2163,3,5),(2228,3,6),(2476,3,7),(2016,3,8),(2290,3,9),(2332,3,10),(2616,3,11),(2816,3,12),(0x8ac72,3,13),(0x50344,3,15),(0xc5876c,3,35),(0x7881ba,3,36),(0x120f75,3,45),(0x1d61f,3,47),(0x184d6b,3,50),(0xe6860,3,52),(0x30e04a,3,56),(809,4,4),(2572,4,5),(2551,4,6),(1911,4,7),(2447,4,8),(2477,4,9),(3531,4,10),(1809,4,11),(3319,4,12),(1179,5,5),(2059,5,6),(2205,5,7),(3111,5,8),(2893,5,9),(2421,5,10),(2839,5,11),(1713,5,12),(1801,6,6),(3690,6,7),(1820,6,8),(1754,6,9),(1632,6,10),(2220,6,11),(1922,6,12),(1560,7,7),(2110,7,8),(1948,7,9),(2622,7,10),(1682,7,11),(2570,7,12),(0xe547f,7,52),(1364,8,8),(2602,8,9),(1990,8,10),(2378,8,11),(2224,8,12),(1249,9,9),(2232,9,10),(2560,9,11),(2468,9,12),(557,10,10),(3284,10,11),(2034,10,12),(833,11,11),(3508,11,12),(0x8c6c5,11,54),(989,12,12),(97733,18,50),(0x6bf6c,18,51),(0x21004,24,36),(47614,24,51),(64693,24,52),(0x294b7,29,50),(4425,29,51),(0x71d23,29,54),(82319,29,55),(0x60c4c,31,36),(767,31,39),(0x29984,31,45),(0x1b5ef,31,54),(0xbfa6e,34,51),(55858,34,52),(0x3ec4a3,35,57),(15415,36,39),(0xa8c19,36,52),(0x7a040,36,53),(0x13efe0,36,54),(0x296e80,36,55),(6172,36,56),(61971,36,57),(125,39,39),(11345,39,54),(1861,40,52),(0x199d03,43,50),(0x4c610,43,54),(67572,43,55),(0x530b5,43,56),(0x2d8fc,44,46),(62219,45,46),(0x5466c,45,57),(35333,46,46),(0x27d17c,46,50),(0x198ef,46,53),(0xf9b60,46,56),(0x3c5ef,46,58),(0x7306b,47,50),(0xaf21d,47,54),(61849,47,55),(0x282ba,48,51),(0x292781,50,51),(0x20b57,50,55),(0x135295,51,53),(0x7982c,51,54),(0xf8862,51,55),(22228,51,56),(0xc66da,51,58),(0x1d82e,53,53),(0x9c96c,54,54),(0x253b4,54,57),(0x101d03,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(43057,![3,-4,-4,0,0,2,-2,3,-1,-1,2,-1,0]),(187,![10,40,-33,-2,8,10,-38,-29,15,17,3,16,-1]),(307,![26,-15,25,-6,35,-8,-21,11,-1,-1,-40,37,-32]),(631,![22,25,8,-9,-3,40,-6,7,-27,-26,-36,-23,28]),(406,![19,2,9,38,17,-31,-11,-6,-32,-5,19,15,40])]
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
theorem conclusion : AffineWireTree.Solves t17052 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17052

namespace W113Vega13.C00.N17053
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17053
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17053.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x2fea2a7c5cd25ef0,0x1000120111100,[.raw 2 0x1fdf55f 10 0x138022404013a020b04]⟩,⟨2,0x48a48cca5f5e0d98,0x1120100111100,[.raw 2 0x17df55f 23 0xf360a350a3405330532052c0213040f040d1413013a02]⟩,⟨2,0x11fc00aca3a7db4,0x1100102111100,[.raw 2 0x17df55f 29 0x1e353734018733052d502c01260a210a1f141a0c11140e01be17013a02]⟩,⟨2,0x63e5b9394c8f8e04,0x110101020011,[.raw 2 0x35ddff5 8 0x12f020104013802]⟩,⟨2,0x3254b642d2808850,0x20110101100,[.raw 2 0x3fd775f 16 0x13a013801360224080132020c020b06]⟩,⟨2,0x38d5da1b4d5bf584,0x110101020001,[.raw 2 0x35ddffd 8 0x12f020138020104]⟩,⟨2,0x67329694d25d05a4,0x10110201100,[.raw 2 0x3dd7f5f 20 0x13a0138013602240801330132012e020c020b0a]⟩,⟨2,0x6b6ccbec59f63fb8,0x1001010121100,[.raw 2 0x1f7775f 8 0x13802012f020104]⟩,⟨2,0x60bb790b87f06278,0x110101010002,[.raw 2 0x35dddff 19 0x12f02013501340133022e012b020b0203020f]⟩,⟨2,0x206c3e313493e74,0x1001010121110,[.raw 2 0x1f77757 8 0x138020104012f02]⟩,⟨2,0x6edb4b234aa6bb04,0x21011000011,[.raw 2 0x3f75ff5 23 0x13a020f360a350a3405330532052c0213040f040d1413]⟩,⟨2,0x1f9e40ff3699f2c4,0x110121000011,[.raw 2 0x35ddff5 10 0x13a0224020b06013802]⟩,⟨2,0x313da30cf70ca834,0x1001102111000,[.raw 2 0x1f5f57f 19 0x237013501340233012b02090203030f012d02]⟩,⟨2,0x48fabf3a40a01e98,0x1102110000,[.raw 2 0x3f5f5ff 19 0x13702013501340133022d012b020b0203020f]⟩,⟨2,0x36bf7cde30e20200,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x137020c04012d020304]⟩,⟨2,0x209899ac69d8b4e0,0x110012000111,[.raw 2 0x35f7fd5 19 0x12d020237013501340233012b02090203030f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17053.length) := [(0x1afe530a015321208,1,29),(0x149b937cab3e7e2a8,3,15),(0x13b1a73ff26b86f0,14,14),(0x6e80accf96650994,14,45),(0x2cea1eb1c5e8ca9a0,15,36),(0x5cae5c45317c4fd8,16,36),(0x16a8b99a8876c12ac,16,46),(0x60d5296748bf516c,16,51),(0x499162c8e37e79f0,16,52),(0x237cb617562f14bc,16,53),(0x12c4eeabbc815ca8,17,51),(0x19c79bf3fd8a39a00,18,35),(0xa4c258d47c17b9c8,18,45),(0x5a97ac289b36042c,18,50),(0x190fa62065ff7ea3c,19,50),(0x1e73becdfd5604444,19,51),(0x83d2d27ef391a2e4,20,51),(0x9feebf406eadcd0,21,58),(0x3157971365945ac8,22,58),(0x1e523a383c869635c,24,51),(0x609ba1e597d30a84,25,46),(0x12911a02466b73020,25,51),(0x27e23df334b07510,25,52),(0x122541381ee8cecf4,25,54),(0x1fe36c0b0df40cb8,26,36),(0x18d5350e645792170,26,51),(0x153d973d5f71dc47c,26,53),(0x2927506b8f279b24,28,58),(0x3265c30f31555c08,29,36),(0x6d5a8bc908c2694,29,55),(0xe7ffc7454d3b5668,29,58),(0x326b7dddd7bf1a28,30,52),(0x82debbf5239fa336,30,54),(0x9d683fc072c0ca10,31,45),(0x1538d03360dfb9c08,31,50),(0x21042473fb4b312d2,31,54),(0x44780a2e467d9bd8,31,58),(0x114732c17bfe7bdd8,32,36),(0x4b40850ad261cfb8,32,52),(0x67aef77d6929bca2,32,54),(0x19aedd74c96b374c,32,58),(0x3460e1afe3957450,33,36),(0x29ec29d874cc8a634,33,51),(0xa1d671e8d897ef90,33,54),(0x2bc5859a6c3087a20,34,34),(0x25c1a13b65897f4b0,34,47),(0x43e3f8fa9ad82c694,35,53),(0x2bb4177023e079c50,35,57),(0x734e64e1edc9d0de4,36,50),(0x19b7007885c28bec,39,45),(0x5302a473d7dda0,39,50),(0x4db07fda2d64d04,39,51),(0x8d5e269d629cba,40,47),(0x2489643409e9cc2c,40,56),(0x3eb21f4cf10b6a,40,58),(0xed2055ff57ab350,41,51),(0x28fb4de368843943,41,54),(0xf77a387bff3549ec,44,46),(0x765ddb5d0eaad65e,44,54),(0x1924ce87133010cda,44,57),(0x59caac4de423c94de,45,53),(0x181bcaedc9c1b61da,46,46),(0x1902ac8f255eb4a02,46,50),(0x151f80093c7f4bb1c,46,55),(0x3ebf45fab16795612,46,56),(0xb865ed112723e80,47,47),(0x16081667b4a22a4b1,47,54),(0xf9bdf5026fe80a34,50,52),(0x248eae0d62e765be,50,57),(0xe973ce068eb2f9a6,50,58),(0x22537c93d042ccd92,52,52),(0x16620174705fa903e,52,56),(0x117918133d35e7b26,53,56),(0x6e6594cf180fb2de,54,55),(0xac5af3770230a100,56,57),(0x192b093419bafc30a,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t17053 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17053

namespace W113Vega13.C00.N17054
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17054
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17054.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3306ca07829d6ac76e11a,0x1000110121100,[.raw 2 0x1fd775f 10 0x1380224040132020b04]⟩,⟨2,0x23f1c593132de004f88c,0x120100111100,[.raw 2 0x37df55f 21 0x5390f360532052c021d021a0218040f1411012b02]⟩,⟨2,0x6b8814e934f15b8b6f51e,0x110101020011,[.raw 2 0x35ddff5 21 0xa390530052f052c1424061d021902101911013802]⟩,⟨2,0x2562655d4c3cbe2aece3a,0x1021011000011,[.raw 2 0x1f75ff5 21 0x12b0205390f360532052c021d021a0218040f1411]⟩,⟨2,0x301d88a19458506ef742c,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1350134013106012d02]⟩,⟨2,0x1d91efed4aee404e9e210,0x1001102111000,[.raw 2 0x1f5f57f 19 0x237013501340233012b02090203030f012d02]⟩,⟨2,0x28386a1bbadfac033c4b2,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0201350134013106]⟩,⟨2,0x726552673cce8d37ca650,0x1020110101100,[.raw 2 0x1fd775f 10 0x1340207040132020b04]⟩,⟨2,0x420b37d757a0b1c3e9fd8,0x1102110000,[.raw 2 0x3f5f5ff 19 0x13702013501340133022d012b020b0203020f]⟩,⟨2,0x26f7fe8f99be67347a76,0x121001010011,[.raw 2 0x377ddf5 10 0x132020b040134020704]⟩,⟨2,0xb565f9e2706730d0ee18,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013602]⟩,⟨2,0x1262f190d7649bdbbc1ce,0x110012000111,[.raw 2 0x35f7fd5 19 0x12d020237013501340233012b02090203030f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17054.length) := [(0x1e4db8439b259bb5244a4,1,29),(0x262ddf1998921f7df41a,1,39),(0xff8de2b069222d2412554,3,25),(0x4f4ec377c816bbf1b2628,3,44),(0x3543d9c94cbfe4cda451fc,3,56),(0x54d8a79c95b250cb5d1e4,7,47),(0x22b6def49585adc84aee,14,39),(0xe2cd716b9a17ef81de5fc,15,36),(0x53d9bde3927136ef5d2de,15,54),(0x4c5bbe3331243efbe834,16,18),(0x8e6ffe472aacc6c0e11ca,16,46),(0x5409107de65e9789515da,16,51),(0x9d5a464355dfb6ac3c82e,16,52),(0x9a5b934e30368c5c0babe,16,57),(0xef180fbb4bf93df86734c,18,35),(0x314ed9f7555f779710968,18,55),(0x30f29c18e366f3d9be4f2,18,56),(0x62d780713c22c961fed84,18,57),(0x12c79b6d86871252f5578,19,55),(0xb2a1570b43ec7138b230,20,46),(0x1f3286371be56838d894a,20,54),(0x253e4ce20cbd59aa6e9d2,20,57),(0x1b44a4cac39fe3adb8c18,21,46),(0x7519aaa081b36f620cd38,23,35),(0x1f2ec249bfad81c032808,23,52),(0x5961e21b6e679b10139fe,23,57),(0xa461d2f2da0a33db3a42,24,45),(0xf6f5b984e3d290f6a8746,24,46),(0xa4bfae8ed2ba9056239e0,24,47),(0x6ab5008bd33afa64080de,24,54),(0xd158abc036a7583561114,24,56),(0x1a38f252c56fc9bcb359e,24,57),(0xd8c87f0b4c357f809bd90,25,36),(0x511f9abae27adc12952b0,25,46),(0x5b8c0da8e4691bb8ec44,25,51),(0x9a080b76c36e855db462,27,54),(0x68448dae7d9c736a3a72,29,39),(0xbde8dbff94b148ea100ee,29,54),(0x1302d61e66912159c9bbb2,29,55),(0x24ac1e3f0c94ec5047613c,29,57),(0xcdd7283a970e8c914cf38,30,36),(0x5cfd8b2a2712b47c51dc2,30,46),(0x7552c3d558c00b0b03f1c,30,52),(0x3314c4fe04d874e186cc,30,54),(0x4142f717b3bdcb53ead62,31,44),(0xa593530f14b88f16d8a6e,31,45),(0x44e1f04473d977a629204,31,52),(0x5748106f17cc3ec90f0d6,31,54),(0xe47d3e9a124e373b723ae,31,57),(0x1e4db8439b259bb5244a4,32,36),(0x6eba1ed0029fbc96d3088,32,46),(0x298da25f231ea4f78c00a,33,54),(0x5aeb71ed5325ada5bfa6,34,40),(0x65d2d248b47d32a50138,35,40),(0x1236fe32315318fa9e924,36,40),(0xd514979451be73e80f050,36,52),(0x28523a52a137a799221520,36,54),(0x4b66e028fe59c98703d1b2,36,55),(0x3c16f8533da29e28498762,36,57),(0x1c112064fcff11a9b8ab,39,44),(0xb1000c30087bb38a4083,39,51),(0x455e0513730e58048f13,39,55),(0x1a5be05291a0b0af6069,39,57),(0x1ef9d5f96f286bbca0e9,40,52),(0x9b6c6bb1935a288ab435,40,56),(0xc52cae7c3c15ea9c578f,41,46),(0x5dc90bf0f4ecf8f08f9a,41,54),(0x3fcd24f9336d04d41,42,46),(0xa90350c8c3c695443c0c6,43,43),(0x89047a01fa82e48011e9f,43,57),(0x1e609f652c127639a30f9,44,51),(0x60a62c0b0f4280ea5e33f,44,53),(0x53f51f2b30ff43a789554,45,53),(0x2a4cc3a0f39d623f4fb24,46,52),(0x82bbb6668d69da4eef80a,51,51),(0x14a1fa6947d42e5ccce9c9,51,52),(0xe7287fbd262d58cb2c0be,51,53),(0x278865029d1cdb3cd82fcd,51,56),(0x1e41bc19f71ec66abea01f,54,55),(0xf72fc156a7db66347f05a,55,55)]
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
theorem conclusion : AffineWireTree.Solves t17054 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17054

namespace W113Vega13.C00.N17055
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17055
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17055.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x4ba4d7ec7f2438,0x120100111100,[.raw 2 0x37df55f 8 0x136020404012b02]⟩,⟨2,0x133563eec6ceaa,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020136020404]⟩,⟨2,0x7dca0e279dcd24,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0x2b60f25b97f986,0x110101010002,[.raw 2 0x35dddff 14 0x12f02013601350133012e012b0a]⟩,⟨2,0x5a8305ed208ac,0x110101011002,[.raw 2 0x35ddd7f 12 0x12f02030401330130012e06]⟩,⟨2,0xa02b6206e8688,0x110110201100,[.raw 2 0x35d7f5f 14 0x136020704023301320130012e08]⟩,⟨2,0x4b0c0de899ea0,0x1020110101100,[.raw 2 0x1fd775f 10 0x1340207040132020b04]⟩,⟨2,0x24eed356b96bbe,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0x2ccdfac6b2b9ac,0x2100111100,[.raw 2 0x3fdf55f 12 0x1370136013506012b020b04]⟩,⟨2,0x30a08382e4c0a,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0201350134013106]⟩,⟨2,0x8abe61c154c20,0x1112011000011,[.raw 2 0x15f5ff5 12 0x12b020b0401370136013506]⟩,⟨2,0x1f92935bc74a0,0x1201110000,[.raw 2 0x3f7d5ff 14 0x1370201360135012b0224020b0a]⟩,⟨2,0x3f1a2d613430e,0x1110012001111,[.raw 2 0x15f7f55 14 0x13601350133012d012b0a013702]⟩,⟨2,0x1d2effa9815484,0x120100101100,[.raw 2 0x37df75f 19 0x1360205320a2b022102190218020f020d0f0f]⟩,⟨2,0x76a0f7fbb95e0,0x110100201100,[.raw 2 0x35dff5f 22 0x13602012a01290128012701261421141a461901af11]⟩,⟨2,0x36afb8fff3ac40,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013602]⟩,⟨2,0x222b8878b68e,0x1021011010011,[.raw 2 0x1f75df5 19 0x5320a2b022102190218020f020d0f0f013602]⟩,⟨2,0x1ea353acc5748,0x1021010111100,[.raw 2 0x1f7755f 21 0x53605340532052d0a230618040d0a030a11013802]⟩,⟨2,0x156e40a8699b6,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x25953ad158f938,0x110012000111,[.raw 2 0x35f7fd5 19 0x12d020237013501340233012b02090203030f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17055.length) := [(0x1f7121ffadf690,3,15),(0x5138425b80fe7c,3,20),(0x3c829832880188,3,21),(0x29fe07ea4f6f68,3,22),(0xdee7bf1be4e944,3,26),(0x2f01a11d212d284,3,32),(0xde3e7ece38bebc,3,33),(0x21efc57a6e2ba6,3,41),(0xfdcd1be42988,7,24),(0xfda27c9a272740,7,47),(0xc1552f5663d5fc,11,13),(0x25ddcc11687dfc,11,14),(0x1333da9cf5450b6,11,53),(0x7d6247acef1cc0,13,47),(0xc4e78a9dd86b0,13,53),(0x8822e4e15e8be,14,39),(0x19db013740416a,15,47),(0x147ef614f0899ac,15,54),(0x4694859df8c4c6,16,55),(0x285b4bed86e75c,17,50),(0xb6abadaf118a4,18,35),(0x5be11a79d9c3b4,18,50),(0x325c9bf60c0906,19,51),(0x3e3b105150df4c,24,24),(0x171b8de39368,24,40),(0x8a1b52b564c32,24,47),(0xa9dab9c539449c,24,54),(0xeb9289cf7b656,24,55),(0x2166395cba9d6c,25,46),(0x5074ef15b3bd2e,25,56),(0x49bb51c8fbd44c,26,35),(0x175a2f3174dbc18,26,51),(0x14dd1b8e33dd26,30,46),(0x2eb81cc5741e90,30,54),(0x251fea073a7a42,30,55),(0x3bffbb586a4c90,31,45),(0x91c0ac925935bc,32,55),(0x9ee901344d84fc,33,35),(0x1d70f28f328312,33,46),(0x4d467b80589cda,33,51),(0x197627fc4da7318,33,56),(0x1930dfee43e91a,34,47),(0x248fadcfc69fb3a,35,46),(0x505366ce15f7ba,35,52),(0xcbe58ac94ad3b8,35,53),(0x4058d2e206fb78a,35,56),(0x34f7173d1831e,36,46),(0x70dc3b3da378,39,56),(0x25a902ab1fe015,43,43),(0xa317bd63fdefb3,44,44),(0xac100de74ccd75,44,51),(0x1780c21282ec281,44,54),(0x61766ae0adcb5e,44,56),(0x1d880041d8cb38,45,45),(0x2267f50068c17c2,45,46),(0x17ad10b43691e3c,45,52),(0x23113064136d566,45,53),(0x3dd21cd7c015b7,46,46),(0x1b1aed4f071ff3f,46,50),(0x806773bdd476c8,46,52),(0xc107af855134fe,47,49),(0x24ab12ab4f3444,47,51),(0x528d115c7bb2a7,49,49),(0xaad0544d609646,49,53),(0xf39593454b7212,50,51),(0xd18010dd0e40e9,50,53),(0xc820de70eb16ac,50,56),(0x718d1f24748b9,51,52),(0x7ace6cc94e9b0f,52,55),(0xdc5806ebacd7e0,55,55),(0x1a39d444b0eec38,56,56)]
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
theorem conclusion : AffineWireTree.Solves t17055 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17055

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve17055 : AffineWireTree.Solves t17055 goal := N17055.conclusion
theorem solve17054 : AffineWireTree.Solves t17054 goal := N17054.conclusion
theorem solve17053 : AffineWireTree.Solves t17053 goal := N17053.conclusion
theorem solve17052 : AffineWireTree.Solves t17052 goal := N17052.conclusion
theorem solve17051 : AffineWireTree.Solves t17051 goal := AffineWireTree.combine t17051 l17051 goal solve17052 solve17053
theorem solve17050 : AffineWireTree.Solves t17050 goal := AffineWireTree.combine t17050 l17050 goal solve17051 solve17054
theorem solve17049 : AffineWireTree.Solves t17049 goal := AffineWireTree.combine t17049 l17049 goal solve17050 solve17055
theorem solve17048 : AffineWireTree.Solves t17048 goal := N17048.conclusion
theorem solve17047 : AffineWireTree.Solves t17047 goal := N17047.conclusion
theorem solve17046 : AffineWireTree.Solves t17046 goal := AffineWireTree.combine t17046 l17046 goal solve17047 solve17048
theorem solve17045 : AffineWireTree.Solves t17045 goal := N17045.conclusion
theorem solve17044 : AffineWireTree.Solves t17044 goal := N17044.conclusion
theorem solve17043 : AffineWireTree.Solves t17043 goal := AffineWireTree.combine t17043 l17043 goal solve17044 solve17045
theorem solve17042 : AffineWireTree.Solves t17042 goal := AffineWireTree.combine t17042 l17042 goal solve17043 solve17046
theorem solve17041 : AffineWireTree.Solves t17041 goal := AffineWireTree.combine t17041 l17041 goal solve17042 solve17049
theorem solve17040 : AffineWireTree.Solves t17040 goal := N17040.conclusion
theorem solve17039 : AffineWireTree.Solves t17039 goal := N17039.conclusion
theorem solve17038 : AffineWireTree.Solves t17038 goal := AffineWireTree.combine t17038 l17038 goal solve17039 solve17040
theorem solve17037 : AffineWireTree.Solves t17037 goal := N17037.conclusion
theorem solve17036 : AffineWireTree.Solves t17036 goal := N17036.conclusion
theorem solve17035 : AffineWireTree.Solves t17035 goal := AffineWireTree.combine t17035 l17035 goal solve17036 solve17037
theorem solve17034 : AffineWireTree.Solves t17034 goal := AffineWireTree.combine t17034 l17034 goal solve17035 solve17038
theorem solve17033 : AffineWireTree.Solves t17033 goal := N17033.conclusion
theorem solve17032 : AffineWireTree.Solves t17032 goal := N17032.conclusion
theorem solve17031 : AffineWireTree.Solves t17031 goal := AffineWireTree.combine t17031 l17031 goal solve17032 solve17033
theorem solve17030 : AffineWireTree.Solves t17030 goal := AffineWireTree.combine t17030 l17030 goal solve17031 solve17034
theorem solve17029 : AffineWireTree.Solves t17029 goal := N17029.conclusion
theorem solve17028 : AffineWireTree.Solves t17028 goal := N17028.conclusion
theorem solve17027 : AffineWireTree.Solves t17027 goal := AffineWireTree.combine t17027 l17027 goal solve17028 solve17029
theorem solve17026 : AffineWireTree.Solves t17026 goal := N17026.conclusion
theorem solve17025 : AffineWireTree.Solves t17025 goal := N17025.conclusion
theorem solve17024 : AffineWireTree.Solves t17024 goal := N17024.conclusion
theorem solve17023 : AffineWireTree.Solves t17023 goal := AffineWireTree.combine t17023 l17023 goal solve17024 solve17025
theorem solve17022 : AffineWireTree.Solves t17022 goal := N17022.conclusion
theorem solve17021 : AffineWireTree.Solves t17021 goal := AffineWireTree.combine t17021 l17021 goal solve17022 solve17023
theorem solve17020 : AffineWireTree.Solves t17020 goal := AffineWireTree.combine t17020 l17020 goal solve17021 solve17026
theorem solve17019 : AffineWireTree.Solves t17019 goal := AffineWireTree.combine t17019 l17019 goal solve17020 solve17027
theorem solve17018 : AffineWireTree.Solves t17018 goal := AffineWireTree.combine t17018 l17018 goal solve17019 solve17030
theorem solve17017 : AffineWireTree.Solves t17017 goal := AffineWireTree.combine t17017 l17017 goal solve17018 solve17041
theorem solve17016 : AffineWireTree.Solves t17016 goal := N17016.conclusion
theorem solve17015 : AffineWireTree.Solves t17015 goal := N17015.conclusion
theorem solve17014 : AffineWireTree.Solves t17014 goal := AffineWireTree.combine t17014 l17014 goal solve17015 solve17016
theorem solve17013 : AffineWireTree.Solves t17013 goal := N17013.conclusion
theorem solve17012 : AffineWireTree.Solves t17012 goal := N17012.conclusion
theorem solve17011 : AffineWireTree.Solves t17011 goal := AffineWireTree.combine t17011 l17011 goal solve17012 solve17013
theorem solve17010 : AffineWireTree.Solves t17010 goal := N17010.conclusion
theorem solve17009 : AffineWireTree.Solves t17009 goal := N17009.conclusion
theorem solve17008 : AffineWireTree.Solves t17008 goal := AffineWireTree.combine t17008 l17008 goal solve17009 solve17010
theorem solve17007 : AffineWireTree.Solves t17007 goal := N17007.conclusion
theorem solve17006 : AffineWireTree.Solves t17006 goal := N17006.conclusion
theorem solve17005 : AffineWireTree.Solves t17005 goal := AffineWireTree.combine t17005 l17005 goal solve17006 solve17007
theorem solve17004 : AffineWireTree.Solves t17004 goal := N17004.conclusion
theorem solve17003 : AffineWireTree.Solves t17003 goal := AffineWireTree.combine t17003 l17003 goal solve17004 solve17005
theorem solve17002 : AffineWireTree.Solves t17002 goal := AffineWireTree.combine t17002 l17002 goal solve17003 solve17008
theorem solve17001 : AffineWireTree.Solves t17001 goal := AffineWireTree.combine t17001 l17001 goal solve17002 solve17011
theorem solve17000 : AffineWireTree.Solves t17000 goal := AffineWireTree.combine t17000 l17000 goal solve17001 solve17014
theorem solve16999 : AffineWireTree.Solves t16999 goal := N16999.conclusion
theorem solve16998 : AffineWireTree.Solves t16998 goal := AffineWireTree.combine t16998 l16998 goal solve16999 solve17000
theorem solve16997 : AffineWireTree.Solves t16997 goal := N16997.conclusion
theorem solve16996 : AffineWireTree.Solves t16996 goal := N16996.conclusion
theorem solve16995 : AffineWireTree.Solves t16995 goal := AffineWireTree.combine t16995 l16995 goal solve16996 solve16997
theorem solve16994 : AffineWireTree.Solves t16994 goal := N16994.conclusion
theorem solve16993 : AffineWireTree.Solves t16993 goal := N16993.conclusion
theorem solve16992 : AffineWireTree.Solves t16992 goal := N16992.conclusion
theorem solve16991 : AffineWireTree.Solves t16991 goal := AffineWireTree.combine t16991 l16991 goal solve16992 solve16993
theorem solve16990 : AffineWireTree.Solves t16990 goal := AffineWireTree.combine t16990 l16990 goal solve16991 solve16994
theorem solve16989 : AffineWireTree.Solves t16989 goal := AffineWireTree.combine t16989 l16989 goal solve16990 solve16995
theorem solve16988 : AffineWireTree.Solves t16988 goal := AffineWireTree.combine t16988 l16988 goal solve16989 solve16998
theorem solve16987 : AffineWireTree.Solves t16987 goal := N16987.conclusion
theorem solve16986 : AffineWireTree.Solves t16986 goal := N16986.conclusion
theorem solve16985 : AffineWireTree.Solves t16985 goal := AffineWireTree.combine t16985 l16985 goal solve16986 solve16987
theorem solve16984 : AffineWireTree.Solves t16984 goal := N16984.conclusion
theorem solve16983 : AffineWireTree.Solves t16983 goal := N16983.conclusion
theorem solve16982 : AffineWireTree.Solves t16982 goal := AffineWireTree.combine t16982 l16982 goal solve16983 solve16984
theorem solve16981 : AffineWireTree.Solves t16981 goal := AffineWireTree.combine t16981 l16981 goal solve16982 solve16985
theorem solve16980 : AffineWireTree.Solves t16980 goal := N16980.conclusion
theorem solve16979 : AffineWireTree.Solves t16979 goal := N16979.conclusion
theorem solve16978 : AffineWireTree.Solves t16978 goal := AffineWireTree.combine t16978 l16978 goal solve16979 solve16980
theorem solve16977 : AffineWireTree.Solves t16977 goal := N16977.conclusion
theorem solve16976 : AffineWireTree.Solves t16976 goal := AffineWireTree.combine t16976 l16976 goal solve16977 solve16978
theorem solve16975 : AffineWireTree.Solves t16975 goal := N16975.conclusion
theorem solve16974 : AffineWireTree.Solves t16974 goal := N16974.conclusion
theorem solve16973 : AffineWireTree.Solves t16973 goal := AffineWireTree.combine t16973 l16973 goal solve16974 solve16975
theorem solve16972 : AffineWireTree.Solves t16972 goal := N16972.conclusion
theorem solve16971 : AffineWireTree.Solves t16971 goal := AffineWireTree.combine t16971 l16971 goal solve16972 solve16973
theorem solve16970 : AffineWireTree.Solves t16970 goal := AffineWireTree.combine t16970 l16970 goal solve16971 solve16976
theorem solve16969 : AffineWireTree.Solves t16969 goal := AffineWireTree.combine t16969 l16969 goal solve16970 solve16981
theorem solve16968 : AffineWireTree.Solves t16968 goal := AffineWireTree.combine t16968 l16968 goal solve16969 solve16988
theorem solve16967 : AffineWireTree.Solves t16967 goal := AffineWireTree.combine t16967 l16967 goal solve16968 solve17017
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1.H4 := by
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
    have v15748 : Valid t15748 x := by
      refine push_valid 38 t12104 ⟨negLinear l12104, true⟩ x v12104 ?_
      change 0 < evalLinear (negLinear l12104) x
      rw [evalLinear_neg, e12104]
      exact neg_pos.mpr (hneg 7512 (by decide))
    have e15748 : evalLinear l15748 x = signedMass w 3409 := eval_mask w 3409 l15748 (by decide +kernel)
    have v15749 : Valid t15749 x := by
      refine push_valid 38 t15748 ⟨l15748, false⟩ x v15748 ?_
      change 0 ≤ evalLinear l15748 x
      rw [e15748]
      exact hpos 3409 (by decide)
    have e15749 : evalLinear l15749 x = signedMass w 5767 := eval_mask w 5767 l15749 (by decide +kernel)
    have v15750 : Valid t15750 x := by
      refine push_valid 38 t15749 ⟨l15749, false⟩ x v15749 ?_
      change 0 ≤ evalLinear l15749 x
      rw [e15749]
      exact hpos 5767 (by decide)
    have e15750 : evalLinear l15750 x = signedMass w 5263 := eval_mask w 5263 l15750 (by decide +kernel)
    have v16282 : Valid t16282 x := by
      refine push_valid 38 t15750 ⟨negLinear l15750, true⟩ x v15750 ?_
      change 0 < evalLinear (negLinear l15750) x
      rw [evalLinear_neg, e15750]
      exact neg_pos.mpr (hneg 5263 (by decide))
    have e16282 : evalLinear l16282 x = signedMass w 1619 := eval_mask w 1619 l16282 (by decide +kernel)
    have v16283 : Valid t16283 x := by
      refine push_valid 38 t16282 ⟨l16282, false⟩ x v16282 ?_
      change 0 ≤ evalLinear l16282 x
      rw [e16282]
      exact hpos 1619 (by decide)
    have e16283 : evalLinear l16283 x = signedMass w 1671 := eval_mask w 1671 l16283 (by decide +kernel)
    have v16829 : Valid t16829 x := by
      refine push_valid 38 t16283 ⟨negLinear l16283, true⟩ x v16283 ?_
      change 0 < evalLinear (negLinear l16283) x
      rw [evalLinear_neg, e16283]
      exact neg_pos.mpr (hneg 1671 (by decide))
    have e16829 : evalLinear l16829 x = signedMass w 2771 := eval_mask w 2771 l16829 (by decide +kernel)
    have v16967 : Valid t16967 x := by
      refine push_valid 38 t16829 ⟨negLinear l16829, true⟩ x v16829 ?_
      change 0 < evalLinear (negLinear l16829) x
      rw [evalLinear_neg, e16829]
      exact neg_pos.mpr (hneg 2771 (by decide))
    exact solve16967 x (fun j => hw.nonneg _) (weights_mass w hw) v16967
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1.H4 := W113Vega13.PhysicalCase.solution
