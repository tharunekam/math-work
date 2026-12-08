import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
def t9032 := AffineClosure.positive t9031 l9031
def l9032 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t9232 := AffineClosure.negative t9032 l9032
def l9232 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t9233 := AffineClosure.positive t9232 l9232
def l9233 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t9234 := AffineClosure.positive t9233 l9233
def l9234 : Linear 13 := ![1,1,-1,-1,1,-1,-1,1,-1,1,-1,-1,1]
def t9235 := AffineClosure.positive t9234 l9234
def l9235 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,1]
def t9236 := AffineClosure.positive t9235 l9235
def l9236 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t9237 := AffineClosure.positive t9236 l9236
def l9237 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,1,-1]
def t9238 := AffineClosure.positive t9237 l9237
def l9238 : Linear 13 := ![-1,-1,1,-1,1,1,1,-1,1,1,-1,1,-1]
def t9239 := AffineClosure.positive t9238 l9238
def l9239 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t9240 := AffineClosure.positive t9239 l9239
def l9240 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t9241 := AffineClosure.positive t9240 l9240
def l9241 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t9242 := AffineClosure.positive t9241 l9241
def t9243 := AffineClosure.negative t9241 l9241
def t9244 := AffineClosure.negative t9240 l9240
def l9244 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t9245 := AffineClosure.positive t9244 l9244
def l9245 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t9246 := AffineClosure.positive t9245 l9245
def t9247 := AffineClosure.negative t9245 l9245
def l9247 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t9248 := AffineClosure.positive t9247 l9247
def t9249 := AffineClosure.negative t9247 l9247
def t9250 := AffineClosure.negative t9244 l9244
def t9251 := AffineClosure.negative t9239 l9239
def l9251 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t9252 := AffineClosure.positive t9251 l9251
def t9253 := AffineClosure.negative t9251 l9251
def l9253 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t9254 := AffineClosure.positive t9253 l9253
def t9255 := AffineClosure.negative t9253 l9253
def t9256 := AffineClosure.negative t9238 l9238
def t9257 := AffineClosure.negative t9237 l9237
def t9258 := AffineClosure.negative t9236 l9236
def l9258 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t9259 := AffineClosure.positive t9258 l9258
def t9260 := AffineClosure.negative t9258 l9258
def t9261 := AffineClosure.negative t9235 l9235
def l9261 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t9262 := AffineClosure.positive t9261 l9261
def l9262 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t9263 := AffineClosure.positive t9262 l9262
def t9264 := AffineClosure.negative t9262 l9262
def l9264 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t9265 := AffineClosure.positive t9264 l9264
def t9266 := AffineClosure.negative t9264 l9264
def l9266 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t9267 := AffineClosure.positive t9266 l9266
def t9268 := AffineClosure.negative t9266 l9266
def t9269 := AffineClosure.negative t9261 l9261
def l9269 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t9270 := AffineClosure.positive t9269 l9269
def t9271 := AffineClosure.negative t9269 l9269
def l9271 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t9272 := AffineClosure.positive t9271 l9271
def t9273 := AffineClosure.negative t9271 l9271
end W113Vega13.C00

namespace W113Vega13.C00.N9242
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9242
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9242.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x18bf09dfbfb48cbed1076,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x52121d2dae92eda311a0e,0x110101020011,[.raw 2 0x35ddff5 32 0x783b3c355a343c30012902e82401b4223a213020781d241903f9170133020304]⟩,⟨2,0x25ad4fba90dbf922b8c10,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x2f203da8d64770c9101ba,0x110021000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0x131a2cb973d61e67f5fc6,0x1001010121100,[.raw 2 0x1f7775f 32 0x133020304783b3c355a343c30012902e82401b4223a213020781d241903f917]⟩,⟨2,0x1648d9ac164f5c2b52c36,0x1021010001011,[.raw 2 0x1f77f75 32 0x12c0201af3901af3505d533162a082905bc240a2105d02001d21d46190cd915]⟩,⟨2,0x1eac0a0d1379509f0bf0,0x2011010000110,[.raw 2 0x3d77fd7 25 0x13a02053b05350534052d1e240a230220061202110a031415]⟩,⟨2,0x25bffc7b7b54096f8d83c,0x1021010000110,[.raw 2 0x1f77fd7 35 0x13a0201873b23352330692d012802d42401822226215020601c1a191a161a1203b31b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9242.length) := [(0x2e4f8f54f89a45895512c,1,19),(0x9ca5b04c46885a6594214,1,29),(0x26a4633569ccfbaab6f4,1,39),(0x68d783a33ced7fdc3ec0e,1,48),(0x2c213a268af466fcf810c,13,35),(0x1f2e19eea52a051f7e04c,13,53),(0x2a9cd08ecacfc60bcc47e,14,57),(0x6a422d6c86f577164110,17,17),(0xa79431bef263de8bf7a8,18,25),(0x63bf61304e3d622dff2a6,18,58),(0x11ba890a41764fefdcff4,18,59),(0x124789fb524ba6e9cbb1c,19,35),(0x352aa1835a6b91704104,19,52),(0x3ef18522e2e06413b332c,19,53),(0x4c3e853697a4ac642b37a,19,59),(0xc4609ad2016a2109aa50,20,36),(0x1a6ed16baeb27cf94248,21,36),(0x8fa42641c8f6da7fe53c,21,57),(0x12e1460f5f915d7cea5d8,21,59),(0xa4a501c5d91d98120c0b4,22,36),(0xb350549daa2a958633a4,22,52),(0x2d2a9166f96b544b69132,22,57),(0x15fba257642bd43557298,22,58),(0x2221e565fad50ef8c1d02,22,59),(0x1fcd0689dbd99c910b45e,23,51),(0x14ac9d23c9b4d87ca30c0,23,58),(0x48fbdaa9e6e2e66138210,24,24),(0x49f0ad3bbcfb1e03f8988,24,57),(0x44ad03594939c9fbdf818,25,35),(0x31ae03162e6ceedf2348a,25,44),(0x126a0567229abb8aa43e4,25,48),(0x1897146891741b5e7e8be,25,49),(0xce77ac5166ff94168980,25,52),(0xaa1c943687e0ffecec054,26,35),(0x4523c836e212f499b42fe,26,53),(0x11559ea7a112774eeb782,26,59),(0xa8499f645fb5f0ff0590,28,35),(0x2abf42f66a7f639949994,28,59),(0x1481847b3dd7025e360a0,29,36),(0x1a620a9eb60e75679beee,29,44),(0x2df54c1c2245b62ebc84a,29,49),(0x36db777efa776c934c66,29,53),(0x39f452a016cd50d1beb64,30,35),(0x804e5ba70d861db49c036,30,59),(0x3564b6b4b56c098cc116c,31,48),(0x22c48bcfbe0cddaf67800,31,53),(0x1f557b8eca4736d33c658,32,33),(0x1065d459c00a23ee051588,32,35),(0x1d5eb40b8c56c87ac39180,32,36),(0x4701d44caa34d20efb13e,32,44),(0xbbdd9a8a3f0b6fd6877e0,32,49),(0x4db1e280fb093d2af040,32,59),(0x8785a10725aebd009503c,33,34),(0x8fae75e725bddf8e33f30,33,35),(0x6d1afe6a89bbbc2a44f94,33,36),(0x25e30a480bbff06cb58dc,33,48),(0x4dcb9fc97a9d7eaff5622,33,53),(0x88f99134d6ffab27e2b70,33,59),(0xaf0fe049ce9f1331bbc6,35,41),(0x19498b900623e355d80b0,36,38),(0x4b5638e355ac66384272,36,39),(0xc83ac9d6e24cfc0643aaa,36,43),(0x859f7ef610163d0dc8522,36,58),(0x6ef24d22341accd2365,39,39),(0x246a5f246ae081e2e54e,39,49),(0x3bd082526bc292dc388,39,52),(0xc79b5abe999b0b144fd0,39,53),(0x39c7e451310e005b9539,39,59),(0x8d0ddd013779d41f90a,40,57),(0xedb527a0bbbc3cb10be1,41,49),(0x1a9e638e40b14797a33c,42,57),(0x7765113f84a5137fbfdd,42,58),(0x18ef6459614d7569bf6b4,43,44),(0x2d93b787da19e8ad54b7a,44,44),(0x84fe95caaf36f2324354b,44,52),(0x6a5acf58e043694e1fc89,44,58),(0x842df27c6d4d5399fa7ad,47,49),(0x50b10e00713edb880fcf2,48,49),(0xa6d2b3ae9c03b74489b44,49,58),(0x2858983176c1d39a6b143,50,53),(0x4b8b42b5f7e67eb310b9b,51,57),(0xb5c10fc6171f9318ea720,52,53),(0x2e64cf92ceeb2c9a8e2cb,53,54),(0x1671a5fa47669223fbd16,57,57)]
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
theorem conclusion : AffineWireTree.Solves t9242 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9242

namespace W113Vega13.C00.N9243
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9243
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9243.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xd37790813063f1e07c82,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x74bfb830675f5de78cf0,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0xd068c837fd56a5255c26,0x110010000211,[.raw 2 0x35f7ff5 8 0x13902013b020604]⟩,⟨2,0xc22d08ae9faed4fcc80c,0x110101020011,[.raw 2 0x35ddff5 21 0x539053014240a230221061d0219140f0133020304]⟩,⟨2,0x73be6861553fe7043dfc,0x1001010121100,[.raw 2 0x1f7775f 21 0x1330203040539053014240a230221061d0219140f]⟩,⟨2,0x4ee9a5907c4d8c3ae466,0x1021010001011,[.raw 2 0x1f77f75 32 0x12c0201af3901af3505d533162a082905bc240a2105d02001d21d46190cd915]⟩,⟨2,0x5c26e8da6329f1433082,0x1021011000011,[.raw 2 0x1f75ff5 21 0x12b02053b05390532053014220620021d02181411]⟩,⟨2,0x3785e16bd4b62782ba24,0x1001010020011,[.raw 2 0x1f77ff5 22 0x13402012a012901280127012614214620141a01af11]⟩,⟨2,0x1f2c8ffa022854183dd4,0x1021010000110,[.raw 2 0x1f77fd7 23 0x13a0205350a320530052d28240a2304200c1c04192313]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9243.length) := [(0xe4730d20004e30f98e,0,40),(0x21c93abfdca5f8e49705a,0,57),(0x1f1938234c27706d7eba,1,39),(0x10d02b5e2908d4b239f30,3,32),(0x6c30455619f59366032a,6,39),(0x20503dcbc4d7790339476,11,53),(0x14e8a56240303fe9c294,13,35),(0x9dc82150a2f380a7c5a8,13,49),(0x21024f382e4c19cedf36,17,53),(0x14beeda851cd50cf38cd6,18,58),(0x35f1c01346d42a5b5258,19,35),(0x4e21f448ab06c24c448,19,49),(0x1c20c5a52a4c6b08ce8ce,19,53),(0x78efdcfd1cf6e8bdb930,20,36),(0x233367744457a6ba0f62,21,57),(0xe4fb31f871213d507168,22,35),(0x1312a83cee8607bf4d800,22,48),(0x64a64726c1fe22be8f74,22,51),(0x4de128be1be29c792ab0,22,52),(0x357daddcd4f41e4ca17b8,22,57),(0x2b0a369d4517e7cef7f0,22,58),(0x58f32c55e820e8dfd224,23,36),(0x13669bed9faddda7de96,23,43),(0x11708a9b15373f494c28a,23,51),(0x450a623dea57bbebc3a4,23,57),(0xe1b03023bfc6b7f4de80,23,58),(0x1b800308c47e746ba6dbe,24,51),(0x122eb1e6717427930a68,24,57),(0x21efabe83933cecbfb60,25,25),(0x324446de64a1150196db8,25,35),(0x4b4d7a57b4fae940d2c,25,39),(0x1a4bf21469fbbd110e77c,25,44),(0xa9ae5b891e0309fbe8e0,25,48),(0x120873e7e210a58c651fe,25,49),(0x14a470c25b43753120d9c,26,35),(0x1086b201c64da9351db90,26,52),(0xce7c96585b7412c50c44,27,57),(0xa1cefc052e465b267374,28,35),(0x24d32e258e3b7ed91e3bc,28,36),(0xdc844a490ab4586fe65c,29,36),(0x1cb411413b0b0fd425a24,29,49),(0x48b7ff17a4845468169c,29,52),(0x92a2d2df443134235eba,29,53),(0x61bb3d09555ba4802178,30,49),(0x3198c99054c0bbce6ce94,31,36),(0x68d10f19af0a9d091c1c,31,49),(0xcbab6aa81d738307026c,31,58),(0x23f538cd1312854c88ffc,32,35),(0x20060bd7a28ed0b222ebc,32,36),(0xf0ab6b8369bffeb7d5d2,32,49),(0x69d30a36d8e54d9808df0,33,35),(0x13821c65389e7e86909b4,33,36),(0x1ee43e81ecce670a4b2cc,33,48),(0x78e14483624b4c05c41a,33,49),(0x3eeaa9482fff7e645b54,33,52),(0x489e9e4b94c850f210a6,35,41),(0x5ca5103d994fc370d8de,36,38),(0x7aca21bd257c2745a9a,36,40),(0x148a4e41a9158f99c43cc,36,43),(0x682341a827e1b974d06e,36,44),(0x231d20ff88ef0423ec6b,38,49),(0x19735f67db201123d83,39,39),(0x115ec9d80b3b4139ebff,39,53),(0x35bf66e6a4fa7263e0c0,39,59),(0x13245a6729647e915b2c,40,44),(0x1239cbc23dd374e08c48,40,59),(0x2acbe8387149a0fde088,41,49),(0x1973e5eabcbbc3e79d5e,42,58),(0x2330cdbc7f306dc184654,43,44),(0x5199b73854a7fc32a22,44,48),(0x1326c838f841cf0dd8da0,47,49),(0x476a96cbb275dff19a2a,48,53),(0x190bac5d401e11a4a26fb,48,59),(0x1ac6585b59e1bcddc37c,50,53),(0x8576999a4defa66677e0,51,59),(0xf517a3e84c464a1054f2,52,52),(0x24cdc2fb0bde0292feb9e,52,53),(0x26f8dc66aba8db6986fc8,52,59),(0x38cf08e87a09c15453dc6,53,54),(0x1c4493359be383763934e,53,57),(0x1417b1e2d8d41d158a747,55,59),(0x9f2ebdfba85200c32deb,56,56),(0x1e68643ed62b0482e9802,57,59)]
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
theorem conclusion : AffineWireTree.Solves t9243 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9243

namespace W113Vega13.C00.N9246
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9246
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9246.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x27cab1f55dbbbdfe,0x110101000211,[.raw 2 0x35ddff5 8 0x13b020133020304]⟩,⟨2,0x46789f73bff9890c,0x110101000112,[.raw 2 0x35ddfd7 6 0x13b02012d02]⟩,⟨2,0x6495e797d7982e54,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x40ce1c4ba9b956d2,0x110101020011,[.raw 2 0x35ddff5 17 0x1e3c01293c240a210c1d550b0133020304]⟩,⟨2,0x67b0821247fde46e,0x111021000011,[.raw 2 0x357dff5 10 0x1370201330224020306]⟩,⟨2,0x3954617a834b3b8,0x110001020011,[.raw 2 0x35fdff5 22 0x13c02012a01290128012701261421141a461801af11]⟩,⟨2,0x6cd657acee3e8a4,0x111001020011,[.raw 2 0x357dff5 14 0x13c0138012c0601330224020306]⟩,⟨2,0x1abffca12c54f160,0x1021010001011,[.raw 2 0x1f77f75 22 0x12c02193c4b3b7d33022a0329322464200a1d01fa11]⟩,⟨2,0xa008994fabe41d0,0x1012010001011,[.raw 2 0x1df7f75 6 0x12c02013802]⟩,⟨2,0x2b29b5a3a8d2d82e,0x110120001110,[.raw 2 0x35dff57 10 0x13602013a0133012b06]⟩,⟨2,0x16b192dafb7650b6,0x1011021000011,[.raw 2 0x1d7dff5 10 0x12b02013a0136013306]⟩,⟨2,0x2110f9b0741a40b2,0x1011010000112,[.raw 2 0x1d77fd7 10 0x13b0133012c06013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9246.length) := [(0x55aee18c6bd127ec,1,48),(0x3fcb26bf0574329f0,1,51),(0x526c306128671736,3,39),(0x13c17d4ba99c3717a,3,48),(0x26d8f31c13e362f10,3,51),(0x165299bc62cc5f68e,6,49),(0x12015103c5b7e7d08,13,35),(0xa40b3e3d835c130,16,53),(0x93b68e655affba16,16,57),(0xe738c68f358f68d4,17,35),(0xf6eccc221851ea,17,39),(0x179575e05fbcb030,17,49),(0x59a854d65aacfab2,17,52),(0xb70b5c68d1a8ce7a,18,52),(0x6b649105be833c48,19,53),(0x110f448bf1042ca20,20,36),(0x152937bcdbb6e38f4,22,60),(0xb7251dd537eb772c,24,34),(0x129985940d98283f0,25,35),(0x8bab00370787599a,25,44),(0x61b63a5b4b5b0510,25,49),(0x261b81abc1446e86,25,60),(0x8544a758670bc990,26,35),(0x354b759d0cce8f20,26,48),(0x6552479fc7585bd6,26,57),(0x66cb221cd310bf46,26,60),(0x45753426552c88fe,28,60),(0x98cdc7a1f035f3ca,29,53),(0x12cbed764659812f4,30,35),(0x2d42fb7d6e5fd50a,30,44),(0x7a4a344ad185a10,30,60),(0x28cbe2fd2a788bfc,31,43),(0x1c4326ca6b7f7126,31,49),(0x69090f3ccc02c2ce,31,57),(0x3eeef99867baccd8,32,34),(0x352d14df9866572d8,32,36),(0x31f05efd76220c64,32,60),(0x20fc28803aaf4cb8,33,48),(0x2b7eca85ec9c8ac4,33,51),(0x682f5d92508821e2,33,53),(0x1e0f8c0ddd54730c,33,57),(0x1d16a324e184ed38,34,48),(0x13a764133c67e891a,34,54),(0x88cd40eaf63f426,35,39),(0x45bdb14b15627126,35,58),(0x334bd383b5234296,36,38),(0x13272816c307c452,36,43),(0x38be10920a4ec7d48,36,44),(0xf6a6c60a5386f4e,36,51),(0x18647ae4a6be6bcec,36,57),(0xc052a5a6dacd70,39,39),(0x985ad9486ae3867,39,49),(0x931a69f4259afc4,39,53),(0x12c8122d4b5e0ff0,39,58),(0x19caa80ebca2e5b3,39,60),(0x22aa71a9c744a41,40,60),(0xc0e9190dfa0443c,42,53),(0x128b18597bed3e95e,43,43),(0xd05d9e6778cf87b,43,58),(0x5218cab77406113c,43,59),(0x30cc90dcdd6e1def,44,47),(0x124e4d4fe2454b7e2,44,48),(0x6a53a7a3935abb20,44,57),(0x9ea4f3eb08fcba3b,44,58),(0x1071b1d1d40f66c68,44,60),(0x41fd40908c312eb44,47,49),(0xa017a97e7ff0eeed,48,50),(0x1f473d7cc420e9827,48,58),(0xf0836217490036fb,49,56),(0x22ea998f4eb12c313,49,58),(0x2dba5a0bc0fbe61e,49,59),(0xf5ab2891545f6e46,51,59),(0xb01416ced5ecf9c6,52,52),(0x7b4bb789ac5f88ae,52,53),(0x73dd4f43f3004786,53,53),(0x1e6d7b66bcd5e5650,53,54),(0x7028495dfedd5e5d,53,59),(0x18493d7a380e725b,55,58),(0x3c0cc871531ce18ab,58,60),(0x2a219328b8027255d,60,60)]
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
theorem conclusion : AffineWireTree.Solves t9246 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9246

namespace W113Vega13.C00.N9248
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9248
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9248.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x44cfc8c83d2ce8b00732,0x110101000112,[.raw 2 0x35ddfd7 6 0x13b02012d02]⟩,⟨2,0x78ad0371e8f59877f5224,0x1021010001011,[.raw 2 0x1f77f75 26 0x12c02193b193919357d33032a0229642478201e1d0a19029315]⟩,⟨2,0x19410e2e6fdda8901eed7c,0x110101000211,[.raw 2 0x35ddff5 8 0x13b020133020304]⟩,⟨2,0x1508d7a408c355d7aeec0e,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x311b6785d78344bd7f04b8,0x1010010000211,[.raw 2 0x1df7ff5 8 0x13d020138020304]⟩,⟨2,0x1ea9cf3c1b54045640b986,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013b02]⟩,⟨2,0x36a472313907ddd8588e76,0x1010010000112,[.raw 2 0x1df7fd7 10 0x13d02013a0138012c06]⟩,⟨2,0x1c766acb35f9de39500252,0x1010010001112,[.raw 2 0x1df7f57 12 0x13d020304013a0133013106]⟩,⟨2,0x4f01f8277564dc5ddbc66,0x1001010111200,[.raw 2 0x1f7757f 8 0x133020304013b02]⟩,⟨2,0x2615746b862585631bcc86,0x111021000011,[.raw 2 0x357dff5 10 0x1370201330224020306]⟩,⟨2,0x37b5f456b1d87ced79393e,0x110101020011,[.raw 2 0x35ddff5 25 0x53d053a053905300a240220061d02190a0114130133020304]⟩,⟨2,0xa848b359305291d6a51e8,0x1001010020011,[.raw 2 0x1f77ff5 22 0x13402012a012901280127012614214620141a01af11]⟩,⟨2,0x8c88c141ed607e5a37f02,0x1001021110001,[.raw 2 0x1f7d5fd 10 0x13a0133012b06013602]⟩,⟨2,0x3af0cbe9a08a81458b0b5a,0x1001020010011,[.raw 2 0x1f7fdf5 21 0x134020a3d0f3c0a3a0f37053305300620041e1411]⟩,⟨2,0x1cfa3fd5673c065ad6350,0x100101111002,[.raw 2 0x37dd57f 10 0x13a02013b0133012c06]⟩,⟨2,0xbd7ebca4f9c8a3ca0784,0x2001010010011,[.raw 2 0x3f77df5 27 0x13402193d193c053a0f350a310f3001270a241e230e2008123217]⟩,⟨2,0x678e885201e1f85f3718e,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1330224020306013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9248.length) := [(0x2a8866c21cabf3b82a634,14,25),(0x3b355cb47dd957ea51249c,14,52),(0x1ca60513348b6ac3be439e,16,50),(0x1f10edce1df6c178a6e20,16,60),(0x4aed0befb872e926289b6,17,39),(0x1572a8786eadf1a1d1c9fc,17,48),(0x62f4b7487de2424b952e06,17,52),(0x632a2749e45bffe4c250d8,17,53),(0x21384abc00c2462d35d6e4,18,25),(0x1383dac86566024e3af9c0,18,30),(0x18f26f62395578ca729558,18,48),(0x128f9adc44039220a554ae8,18,52),(0x954c00ecd1a946d4ba0d0,18,57),(0x52e3549cab940aeb22e612,19,53),(0x3e320314c6d8b17bd3230,21,29),(0x34d9a10c84274e7189202,21,55),(0x23ab2eb0efefdab0fbb184,22,25),(0xf73f9f3230c87b6ba4360,22,57),(0x591cb9e14c8749d21e7c28,24,24),(0x8bc6a357cbd3653ca0bb6,24,61),(0x61b7c86f5744b7cfae2f8,25,25),(0x2a8866c21cabf3b82a634,25,28),(0x134339b96e16601b9dba7c,25,29),(0x2bcce58fcf8eb10e12d04,25,39),(0x10c20c1735eeabb054a3fa,25,55),(0x14e91dd357a690fe4679a14,26,35),(0x9e1207ecd577b36e51db0a,26,48),(0x81026fb1702a4868e5294c,26,52),(0x49252473570f54d9035030,26,57),(0x5b68cf76b2f224bfd7770e,26,61),(0x67e7d508448233bf9dac1a,27,43),(0x6c10ebbaa32d164238b64c,27,61),(0x1d35f6ce7ae623fb87e158,28,32),(0x2409bfe3ebb28590b92b68,29,29),(0x113351619ae6593bc964c4,29,43),(0x11f88c00d5eec85869c9c8,29,55),(0x557800b26809303d454cb4,30,44),(0x9c2529204f564948cc13ce,30,49),(0x2b32f6abb2b99d1f234c1c,31,34),(0x3c7894c0ba20ae4493a4e0,31,35),(0x2a0c6bb5c8cf76013788,31,40),(0x4f03a8fda01187576eed1a,31,44),(0x92e3f286d5f92f0637fc4,31,48),(0x320f43b48f86d8cc58b3e,31,51),(0xa125f194fffa481ae7054a,31,53),(0x5f85275718262acc1df4dc,31,61),(0x73a9b64c8b4107235bc24,32,42),(0x5f75dfcdfdb116597fb268,33,35),(0xcfabfcc813d263250fd52,33,48),(0xdae5c77ea4b43efc5032,33,53),(0xe83fc52d85b155f3059ce,35,39),(0x19b679b5b7f61811787496,35,41),(0xdae3d96a5a02a35a00f1b,38,49),(0x6b71e18f70166c4890de7,38,58),(0x31339694b1f2c4c69c319,38,59),(0x4f300165dcaa79bda32b5,38,60),(0x7ba412255ae02222ffa9,39,39),(0x11e7b0a82c0d0d2d1ee45f,39,46),(0x3db38cf1c3079c78e2294,39,50),(0x10853104e33347a8f1c76,39,53),(0x3dfe5b8b2f55ff3eab91,39,55),(0x73c12d1078120a4f0158a,39,56),(0x1673ce53be79198ba1dff,39,57),(0x1bc3d5f0b799c15d1e9cac,39,58),(0x1c82612c40a33f63cd9242,39,60),(0x2159160a0c2c862f50b1c,40,44),(0x4ece6fcb006df5949f349,40,50),(0x1491c6dd2b135e9b42639b,40,58),(0x10d0d387414eb19542bc75,41,49),(0x29f36e32b979614c721c0,41,58),(0x7e5c0e0c212089a9908fd,41,60),(0x1720bd59cddd1280ccf11e,42,52),(0x72c45e8ea7de4e0c85732,42,57),(0x17f79be680e5c69253574,42,61)]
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
theorem conclusion : AffineWireTree.Solves t9248 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9248

namespace W113Vega13.C00.N9249
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9249
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9249.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x187115b6ac7fe54638e3a38,0x1012010000111,[.raw 2 0x1df7fd5 10 0x13b0133012c06013d02]⟩,⟨2,0x12a23861f020fc6ffd8a63a,0x210010000111,[.raw 2 0x3df7fd5 25 0x13902193d053419300f2d01270a220219061304120a114b15]⟩,⟨2,0xd368e6192e5b272e1c8d06,0x110020000111,[.raw 2 0x35fffd5 19 0x13902053d0530052b021e0219041802170f0f]⟩,⟨2,0x975b1583c95538c136f184,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x1935894d7d216a249255b0,0x110201000111,[.raw 2 0x35fdfd5 12 0x13b02013d0133012c022408]⟩,⟨2,0xa99b36be7c7e947aa24e52,0x110101000211,[.raw 2 0x35ddff5 8 0x13b020133020304]⟩,⟨2,0x5ff5caff8c2c28172f6618,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013b02]⟩,⟨2,0x2e098819295a9a893290ea,0x1001010111200,[.raw 2 0x1f7757f 8 0x133020304013b02]⟩,⟨2,0x7636aee3b3a33e45e7ddfc,0x1021010001011,[.raw 2 0x1f77f75 26 0x12c02193b193919357d33032a0229642478201e1d0a19029315]⟩,⟨2,0x1cba327f7f20c141c2c278,0x1001010121100,[.raw 2 0x1f7775f 21 0x1330203040539053014240a230221061d0219140f]⟩,⟨2,0x22c0ab6af5082374a068990,0x110101020011,[.raw 2 0x35ddff5 21 0x539053014240a230221061d0219140f0133020304]⟩,⟨2,0x203b772b3f9bf0f0630630,0x1010010200111,[.raw 2 0x1df7fd5 14 0x13b0133012c022402230a013d02]⟩,⟨2,0x8f7d733a507f65b68f8cbc,0x1210010000111,[.raw 2 0x1df7fd5 33 0x503c01f53901e6350196340a330f30052d03280a240a222010180f038619013d02]⟩,⟨2,0x38d3714e82e389c507c1fe,0x111021000011,[.raw 2 0x357dff5 10 0x1370201330224020306]⟩,⟨2,0x8f631d8d5ec04c58809b16,0x1001010020011,[.raw 2 0x1f77ff5 22 0x13402012a012901280127012614214620141a01af11]⟩,⟨2,0xca5abf06d0efcc9d309a6c,0x1001020010011,[.raw 2 0x1f7fdf5 23 0x134020f3c0a3a0a390537053305300a2b0620041e1413]⟩,⟨2,0x67f73315e0a4478f030cbc,0x2110001010011,[.raw 2 0x35fddf5 23 0x539143514341930142432230221061d02192813013c02]⟩,⟨2,0xaf4917697c34fff7701602,0x110120001110,[.raw 2 0x35dff57 10 0x13602013a0133012b06]⟩,⟨2,0x41d617a9b082cc203a12c8,0x100120111100,[.raw 2 0x37df55f 10 0x13a0136013306012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9249.length) := [(0x171e5ba06765b4ab9d1e824,13,35),(0x814084d4268e0b28f63846,14,52),(0x3d5545bf56560b7c1abdf8e,14,57),(0x12196735c25616dd0d6a72a,16,53),(0x257a04884fe90a3a460cec8,16,57),(0x6621e592805b79e9a8a752a,17,52),(0x18966bf6519ea3a1d8e9c4a,17,53),(0x84c4019b5b570f06d19a04,18,34),(0x28253f5014b234695069a00,18,48),(0x96fea2360a79dc993a9ffe,18,52),(0x22630f0625431b9195f6e56,18,61),(0x6ad9bcef27034d9be0de9c4,19,35),(0x19882512cd8892f3bc3a6ac,19,53),(0x27676d90fdcedf41251a92e,19,61),(0x4110b86a5bdead4d9ad030,21,32),(0x2b7416b21ffa17bce58609c,21,36),(0x4f106c9cc6771aa1927886c,21,43),(0x1263fd3a18729764387bc2,22,47),(0xc815bd189b17f5b4a25f1a,22,48),(0x33c154e452fcc584a8afb0c,22,57),(0x1a6006d7f91eedf48043304,23,36),(0xa4eb55af7ba738eabb1dfa,23,43),(0x3022479ab103438441c1038,24,51),(0x1e3ba44bb6fe90dc82ddd9e,24,60),(0x3bffcb9b5fc654fbf5e761c,25,35),(0xe91601dce5b539b49e17e2,25,43),(0x1a97b42808bcdc6f37dd24e,25,44),(0x6c3052ced50a51cd7fdbb28,26,35),(0x30d92bc5f1bd55f265c2670,26,48),(0x20f7bd3489c393b48a4a9be,26,52),(0x177371fd8a7824dd6aa07ee,26,53),(0x1e8dae9fe111c2c31cbca4,27,35),(0x2e749907ccb83310e2622c,27,57),(0x47041e11d6bd32303ae2738,28,35),(0xab251eb62ba49f7ffc7034,29,29),(0x1917945b4da73b6ced3b86c,31,34),(0x46a9a0f0640381c4e9e1eec,31,35),(0x1ead9103d6575bcc86d98fe,31,43),(0x232838e03417c2657269baa,31,44),(0x18468febd56f240a34a9b40,32,32),(0x6960d59876d4a32330dabe,32,42),(0xaef06aa2e5fa64f7c9c658,32,43),(0x231e8450c5926186d5f6640,32,49),(0x832a3379b4a50ab5f02b60,33,35),(0x19fe25502ec507d4fe39bfa,33,43),(0x3691afaab8552a58223e9ca,33,48),(0x221828851383e60b8b2a804,33,53),(0x47f56a39c17919070143552,33,57),(0x14e73df661305f4dd62496,34,40),(0xa7b0c60f8811e615315d72,35,39),(0x457883e653c7ec9936e4e2,35,41),(0x830878fa82f7dd07450188,36,38),(0x45843e22e5fc7d80c239f8,36,40),(0x337684bd78dc21517ef329,38,60),(0x11174ebf483069c3b0fe47,39,50),(0x164c762ebbb0052b8e5355,39,52),(0x7b83c8c37779b39252e0af,39,53),(0xb2fe5ccc5410a2a9368a5,39,57),(0x42f6b6d39f30011d9469,39,58),(0x11e7e71a1a3fdce2af28a82,39,59),(0xebf65a4f69be3e122fae4b,39,60),(0x617351a8adb4ad56a691e7,39,61),(0x1e8efc708ee58833c1271d,40,44),(0xa0c88c3b8ad2d3fc9de01,40,49),(0x42f6b6d39f30011d9469,40,58),(0xba1122972adaedc5b06f6a,41,44),(0x20832214e7f40a4011fbe5,41,49),(0x4412e58c82cc68242a3a5f,41,57),(0xc3c7b0d5b73e81e9e72eb2,41,59),(0x11488192e929fe1a1e5f162,42,52),(0xb297d3c7f19640f5114ff,42,57),(0x200773b81f7f078eccbc23d,48,59),(0x78e15a934387f5a851d4d7,48,60)]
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
theorem conclusion : AffineWireTree.Solves t9249 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9249

namespace W113Vega13.C00.N9250
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9250
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9250.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x6c525180dad01a9e6a,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c2e012a012946240a210a1f0e1b0a187811013b02]⟩,⟨2,0x14615df1a166f2bbc82,0x110101020111,[.raw 2 0x35ddfd5 32 0x1af3901af3505d533162a082905bc24059421462001d21d46190cd915013b02]⟩,⟨2,0x49485f87eb9e1e29c4,0x1012010001011,[.raw 2 0x1df7f75 6 0x12c02013802]⟩,⟨2,0x1d78371cc2737afaed0,0x110101020011,[.raw 2 0x35ddff5 21 0x539053014240a230221061d0219140f0133020304]⟩,⟨2,0xc0775be9d418fe2a4e,0x1021010001011,[.raw 2 0x1f77f75 32 0x12c0201af3901af3505d533162a082905bc240a2105d02001d21d46190cd915]⟩,⟨2,0x1abf3e04e75639a9b94,0x1001020111000,[.raw 2 0x1f7f57f 21 0x13b023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x360aee5242a075b08e,0x1001010121000,[.raw 2 0x1f7777f 32 0x13b0201af3901af3505d533162a082905bc24059421462001d21d46190cd915]⟩,⟨2,0x3d525ce2b3069b901e,0x110121000011,[.raw 2 0x35ddff5 10 0x1370224040133020304]⟩,⟨2,0x8274b47af0ecc74b34,0x1001010121100,[.raw 2 0x1f7775f 21 0x1330203040539053014240a230221061d0219140f]⟩,⟨2,0x13ba0c48f540edfab90,0x210010000111,[.raw 2 0x3df7fd5 23 0x13902283b053a14300127061e081d08130e1210116413]⟩,⟨2,0x201e9c685bfbe4bc,0x110020000111,[.raw 2 0x35fffd5 30 0x13902463b1430142f03271e24082108200e1d1019161826173c0601a519]⟩,⟨2,0x3af9f0f951bd571e52,0x111021000011,[.raw 2 0x357dff5 19 0x137020a3b0535052e1e240220021a0618140f]⟩,⟨2,0x96f01f3dc941e31702,0x1001010020011,[.raw 2 0x1f77ff5 22 0x13402012a012901280127012614214620141a01af11]⟩,⟨2,0x63cc1bac37a38fd2c0,0x1001021110001,[.raw 2 0x1f7d5fd 10 0x13a0133012b06013602]⟩,⟨2,0x75ba119a30d2ff7484,0x1210010001110,[.raw 2 0x1df7f57 14 0x13b0136013506013a0133013106]⟩,⟨2,0x4c5a0ad20c89404ebc,0x1211010000110,[.raw 2 0x1d77fd7 14 0x13b01360135013301310a013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9250.length) := [(0x37319fcf98ff309e52,2,39),(0x906dd69cf74681aa88,13,53),(0xade3dd41d2af48e1c,16,53),(0x44cc33bb2839bb2d10,17,17),(0xba6a35c260472c88c2,17,49),(0x296064f17330f3a22c,18,52),(0x23d4e2d5f157d8fe5c4,18,53),(0x450c5b43a2276e5a60e,18,59),(0x1671a6eaacae867f94,21,29),(0x1533683c38a7918a1a,21,39),(0x2a18d50876e205a0806,21,49),(0x17eb13eec67869a2fb4,22,25),(0x22332356903c73e920,22,29),(0x1adbbe750cbff89687c,22,32),(0x54c9d499d0c0b4a5230,22,36),(0x1faf38d348fb4c42c,22,41),(0x14e74f3aab54640d22a,22,47),(0x154dfea01fcd45fa440,22,48),(0x4948b687eb5d55b12b0,22,57),(0xd870e43dbcd0c5131a,23,44),(0x2e19d87e96eccdb1e32,23,59),(0x150ba0ce78a10460d8,24,24),(0x48d362895d43af613c,24,39),(0x28fb8069359025288c2,24,49),(0x6cc4992cf8f76b255f0,24,51),(0xa0757f3fda89a9a784,25,25),(0x2740d2a21d8b9a7ed4,25,29),(0x19d17ac9e09bc850810,25,35),(0x14487e23ce7d12beada,25,49),(0x1fbc230f17b2aae5880,26,35),(0x413da78096da790325a,26,49),(0x863ff6256143a2afe0a,26,53),(0x32344ac24a9e8c2449e,26,57),(0x90d743846ec79465036,26,59),(0x17153613cbdc94a47a6,27,57),(0x2d71ef969cd4eeaffc,28,32),(0x27678a8093a5ea1154,28,36),(0x159c6cda7c1e5ac27c0,29,29),(0x1cd647f07f97d73826a,29,53),(0x4b2cbd088c633922a4,30,32),(0xb83d1c78f71e669540,30,35),(0x263622f4b2d5a5d60b4,31,36),(0xff5b821b04a34071a,31,39),(0x398704f910ab71867ea,31,43),(0x16d0c61916ecd9dc91c,31,57),(0x37f2266246a79e22076,31,59),(0x5ff8cfa51b252dd684,32,32),(0x1f25fcaca70e3fe14,32,34),(0x38fb3a10f3d8db9f296,32,49),(0x3666402c3385e1d33da,32,58),(0x328f06be99aade87484,33,34),(0x6e972b7d993a0e2b5d0,33,35),(0x7396bd6ba6540dc83a8,33,36),(0x11d18b745439c9f14a2,33,48),(0x2407643b566538a4bbe,33,49),(0x4d1a8120ce48dd1f542,33,53),(0xb6fe12edefb064d114,35,41),(0x11b4df55cada698bdee,36,38),(0x99372e5006dcb7a570,36,39),(0x393f4be00d5afb354,36,40),(0x71116998140ec61a0,38,49),(0x9cc912365effee5f1d,39,49),(0xca00e5f780c0606203,39,53),(0x66e6926ca974b3c2a1,39,57),(0x40cdb954a67b783929,40,44),(0x2f5a27585bd1b04dd,40,53),(0x96277cd4b5764ac76c,41,49),(0x656374c9921a77f30e,41,53),(0x44ebb152f1c4a1065e,42,49),(0x2b8c3a3b66cc5cdff9,42,50),(0x1e72621febfbb8e6e3,42,57),(0x6a6cc9a7b3ef20b642,42,59),(0xde4835f2c013dd23c2,44,48),(0xf62a7d3cba1dee1e95,50,57),(0x1e60c66d145cfa7306e,56,56)]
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
theorem conclusion : AffineWireTree.Solves t9250 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9250

namespace W113Vega13.C00.N9252
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9252
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9252.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x27b8e,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,79340,0x111021000011,[.raw 2 0x357dff5 21 0x13702053a0533053205301e241423021f08181411]⟩,⟨2,0x2e3ec,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013902]⟩,⟨2,44497,0x1001010121100,[.raw 2 0x1f7775f 25 0x133020304053505340a32053028240a2304200c1d04192313]⟩,⟨2,0x325f5,0x111001020011,[.raw 2 0x357dff5 40 0xf3a0a370a330f320530052c1e2304200e1d02112815053a0533053205301e241423021f08181411]⟩,⟨2,0x2cb46,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13902012e02]⟩,⟨2,68796,0x1021010001011,[.raw 2 0x1f77f75 32 0x12c02643503c233642e0b2a042903f4246423322202fc20018c1d0a19079d17]⟩,⟨2,65810,0x1001001020011,[.raw 2 0x1f7dff5 22 0x13a0219347d32192f0429012832223c203218019611]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9252.length) := [(1705,0,0),(6088,0,1),(5792,0,2),(4024,0,3),(3555,0,4),(6935,0,5),(6918,0,6),(6565,0,7),(6914,0,8),(6968,0,9),(4379,0,10),(3515,0,11),(5817,0,12),(0x600e0,0,36),(0x53169,0,47),(0x1986c7,0,48),(0x4dc7f6,0,51),(0x3c2de4,0,52),(0x5a979,0,54),(0x1434b7,0,55),(2475,1,1),(5144,1,2),(5984,1,3),(6043,1,4),(4908,1,5),(4910,1,6),(4883,1,7),(4915,1,8),(4884,1,9),(5877,1,10),(6269,1,11),(5489,1,12),(2661,2,2),(5790,2,3),(5813,2,4),(5016,2,5),(5030,2,6),(4865,2,7),(5029,2,8),(5032,2,9),(5639,2,10),(6203,2,11),(5653,2,12),(2063,3,3),(4041,3,4),(6613,3,5),(6604,3,6),(6675,3,7),(6618,3,8),(6676,3,9),(4631,3,10),(3541,3,11),(5329,3,12),(0x1a61cb,3,34),(0x3ca9c,3,44),(0x81f79,3,53),(1843,4,4),(6840,4,5),(6817,4,6),(6574,4,7),(6825,4,8),(6907,4,9),(4426,4,10),(3538,4,11),(5746,4,12),(0x2c4709,4,35),(2134,5,5),(4255,5,6),(4469,5,7),(4268,5,8),(4220,5,9),(6210,5,10),(6892,5,11),(5168,5,12),(2136,6,6),(4477,6,7),(4261,6,8),(4231,6,9),(6241,6,10),(6914,6,11),(5168,6,12),(2170,7,7),(4476,7,8),(4403,7,9),(6126,7,10),(6898,7,11),(5526,7,12),(2136,8,8),(4214,8,9),(6232,8,10),(6906,8,11),(5145,8,12),(2059,9,9),(6250,9,10),(6983,9,11),(5124,9,12),(2436,10,10),(4294,10,11),(5492,10,12),(1618,11,11),(5430,11,12),(0x21e1a6,11,35),(0x224299,11,58),(2469,12,12),(52499,14,58),(0x69131,16,34),(0x25ae6,17,35),(0x21e8f,17,58),(53292,18,32),(0x77cdb,18,34),(0x53605,18,36),(0x1ab3e,18,44),(0xcbffd,22,35),(0x35c0f,22,48),(0x19b8a,22,51),(0x20e24,22,52),(0x263e6,22,55),(0x5da3d,28,35),(0x1cbf5b,28,36),(5954,28,44),(0x395bd,28,58),(0xd200e,29,35),(45725,29,44),(0x30d50,29,49),(14341,29,50),(0xad73d,29,58),(0xd1664,32,35),(18776,32,40),(0x1d28e,32,48),(0x67a24,32,49),(0x5f38d,32,50),(35338,32,53),(0x22a79,32,55),(0x17ec33,34,34),(0x10bd43,34,36),(29666,34,39),(0x11d48a,34,44),(0x87199,34,48),(0x43d813,34,49),(0x9b236,34,50),(0x3a45c,34,53),(0x13bef7,34,58),(37763,35,39),(0x3b784,35,48),(0x1d2ad6,35,50),(0x211dcf,35,51),(0x10fa9b,35,53),(0x17d56f,35,58),(0xe2a3e,36,44),(0x7010b,36,45),(19486,36,49),(0x3ee2ef,36,50),(0x1b035b,36,53),(0x74d34,37,58),(20840,39,58),(0xc0ab3,43,50),(75783,44,48),(49315,44,49),(0x113851,44,55),(0x130deb,44,58),(0x3b8d4b,46,49),(0x36942,46,50),(0x732ab,48,57),(0x7fd74,49,49),(0x2239d,49,50),(0x4bd16,49,58),(0x2b296,50,50),(0x51eef,50,53),(0x115c0f,53,54),(0x10e8da,53,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(224,![40,-22,-15,28,36,-27,-27,-21,-27,-27,24,35,-4]),(265,![2,20,40,-24,-1,-12,-12,-6,-12,-12,-14,18,-7]),(1320,![18,20,31,-26,9,-10,-10,23,-10,-10,-5,-16,-40]),(756,![27,2,0,28,28,-27,-27,-28,-27,-30,11,40,-4])]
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
theorem conclusion : AffineWireTree.Solves t9252 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9252

namespace W113Vega13.C00.N9254
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9254
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9254.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xf27609f40e49cd7346c,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0xafa1b697806a1d87f46,0x110101020011,[.raw 2 0x35ddff5 25 0x53505340a32053028240a2304200c1d041923130133020304]⟩,⟨2,0xa1a9618d190cb5eb60,0x110020001111,[.raw 2 0x35fff55 12 0x13202013901370133022408]⟩,⟨2,0x207c9c681d1778346fa,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013902]⟩,⟨2,0x91690b6a78e72bcc922,0x110021000111,[.raw 2 0x35fdfd5 10 0x12e02013a0139013406]⟩,⟨2,0x1774426a969abb38bb6,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013902]⟩,⟨2,0x812fd19cb4d33a1ae4a,0x1001010121110,[.raw 2 0x1f77757 10 0x1330203020106013b02]⟩,⟨2,0x46db783b95f45c067be,0x111021000011,[.raw 2 0x357dff5 10 0x1370201330224020306]⟩,⟨2,0xa5585907f4b2b04926,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13902012e02]⟩,⟨2,0xb1c9b0fdf8f2f385a,0x1021010001011,[.raw 2 0x1f77f75 38 0x12c0201af3b01af3504d83301af2f112a032902de2402de221e2104a620018c1d46190adf19]⟩,⟨2,0x7518513818aa6cc4a8a,0x110101020001,[.raw 2 0x35ddffd 10 0x13b0201330203020106]⟩,⟨2,0x4ccce99c5fcfa09d0fe,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13a0135013406013902]⟩,⟨2,0x685b0b4263c51b9fea,0x1001010020011,[.raw 2 0x1f77ff5 22 0x13402012a012901280127012614214620141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9254.length) := [(0x435b596b27106f6b81d6,0,48),(0x67dcfe5e7e57692ce94,2,39),(0x17a42115839f552558d6,11,49),(0x11abea7f2451242ad1a2,13,53),(0x1fc5cdf5abf80f257298,14,35),(0x7626cc34d39f6a9a8a0,16,53),(0x5d90d96b38c7fc00fc0,17,34),(0xa26348321dcae9ee2bc,17,36),(0x7707e60b42306de520e,17,53),(0x1796507c58762614cbc8,18,32),(0x18ba5d5571085661cde4,18,35),(0x9ef4b0f75769bb01690,18,51),(0x3e2bd35eb7080dd0ff08,18,52),(0x23537b15e308953450c,18,53),(0x5d773a958bff12ffc3e,18,59),(0xc5b69d65bee3a49b994,19,35),(0x16737b13ff79c86ea17c,19,53),(0x93c16f1782d7cc0a688,21,35),(0x1532233df8b53d843b98,21,52),(0x3317ddbb2d597ee67308,22,35),(0x25e17241fbfa74436aa,22,39),(0x650a9f4fdd6f20a1150,22,51),(0x1edef2350423f2ea03dc,22,52),(0x420257502ae6025ea16a,22,59),(0x7b245a6329d2ce667c4,23,44),(0x153798dc30d664e9fa0c,24,36),(0x1608c87aebac4c9102c6,24,51),(0x290273278617c8aa38,25,25),(0x112df82386b1c7041050,25,35),(0xad5ae5ebf32ac13faa,26,39),(0x2c124e234998d141e6f6,26,52),(0x1146527b26ecab5fda1e,26,54),(0x2df3811fc60182ec4800,28,35),(0xfabfd7cfccc3d09c7c,28,53),(0x85f24382e8664b0e244,28,59),(0x1d8381904bbfbe94fcc4,29,34),(0x13832f9ecb8281c1e754,29,35),(0x216751cd49cb02292c,29,49),(0xd7b15f1dfdae50c134c,29,53),(0x4802e6426891570473a,30,53),(0x2d61a37060033b7057b0,31,35),(0x1e5276e6b3295fe0620,31,39),(0x1eb9ff2d9650c6a230c,31,43),(0x7a43ae450e48da8ca90,31,47),(0x15ab8347a447751f2da8,31,52),(0x3269443162707215c24,32,34),(0x594a4d63ccabd22d06c8,32,36),(0xea2eb18e94b0bd60124,32,50),(0xc9246c2780c88dea8d2,32,53),(0x2225ea89aa01e86be270,33,35),(0x9d1ce362753028cf5b2,33,52),(0x67af7818b6d76dccf990,34,51),(0x55f853a7b084abd55064,34,54),(0x4df191e5cd55b39d296,35,39),(0x14acf9df51bb747c5ea,36,38),(0x5096aae0cd8e4c85fe0,36,39),(0xee363b46daa5665ec490,36,44),(0x6d75ae0d75088f037b8,36,51),(0x5238c6b99dc2c856d6,38,53),(0xa372327a0f2acc878,39,42),(0x81e52aecdc60ac61f4f,39,49),(0xce986fcc4d181aef72,39,53),(0xddf335ec1ae1335e1a,39,56),(0x1c04cbc7a5282f969f5,39,57),(0xafeef75d80728d9316,42,51),(0x510d52a585b24483428,44,45),(0x12a839d87b3f710e18ea,44,58),(0x2b0d2916a0ac3d9ff734,44,59),(0x1db0e6e58f9bcce68105,47,49),(0x11b6f147c94e1d963c42,48,57),(0x7b6d3f9f06457a3fc55e,49,52),(0x115d044374d9c1fa2af6,49,56),(0xa2325aee933e306e1728,49,59),(0x171d0e0de57e755b31cc,50,50),(0x6752c9cd35e375a00fd9,50,53),(0xcb549419cc7470b0bb,50,54),(0x182ff9f81678fe21161,52,56),(0x4164e00e9b152eb2d658,59,59)]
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
theorem conclusion : AffineWireTree.Solves t9254 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9254

namespace W113Vega13.C00.N9255
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9255
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9255.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x178296bc0d7a9b7b30,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0xb3613429de97a4434,0x110021000111,[.raw 2 0x35fdfd5 10 0x12e02013a0139013406]⟩,⟨2,0x273e1284cf1d5f40,0x1021010001011,[.raw 2 0x1f77f75 32 0x12c02643503c233642e0b2a042903f4246423322202fc20018c1d0a19079d17]⟩,⟨2,0x6200d5f6e26dee7de,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013902]⟩,⟨2,0x35eec88cc145aa69c,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013902]⟩,⟨2,0xecba2a4abfa56428e,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13a0135013406013902]⟩,⟨2,0x2fa6ea55c88b92c262,0x1001010101120,[.raw 2 0x1f7775f 23 0x13b02053505340a32053028240a2304200c1d04192313]⟩,⟨2,0x92604ce5820f90850,0x110101020011,[.raw 2 0x35ddff5 25 0x53505340a32053028240a2304200c1d041923130133020304]⟩,⟨2,0x1c3891a060f511418c,0x111021000011,[.raw 2 0x357dff5 10 0x1370201330224020306]⟩,⟨2,0x3d9d2e877ff9c43dc,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13902012e02]⟩,⟨2,0x12486081f4b2086878,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1330224020306013702]⟩,⟨2,0xbd2ea92e016be2464,0x110101010021,[.raw 2 0x35dddfd 23 0x53505340a32053028240a2304200c1d04192313013b02]⟩,⟨2,0x1e85e85fffdb2ddd6,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x134020604013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9255.length) := [(0x824d10e689b8efc64,0,39),(0xa7f889733f381f26fa,0,48),(0x52c23c2d9ae3fcd486,13,53),(0x40d07ec8156d3339b8,14,35),(0x5193efa4a7a8ec1688,14,36),(0x7f985d28028923b30,15,34),(0x1ee128d5875647e6a0,15,36),(0x164b94dc5534b52dc,16,53),(0x5144b341836407e5a0,17,35),(0x1bdf9aae74246f2fc8,18,32),(0x56293e9097927299d0,18,35),(0x2789bde1a525287b96,19,53),(0x80588c9cca4c08890,21,55),(0xefc5643c23e75dddb8,22,35),(0xcff11f37886516bdd0,22,36),(0xf209f218652d2bd4,22,39),(0x34cbe4baad8eb055c8,22,48),(0x4140925b20603eb670,22,51),(0x6bfdaaaed1503a608,22,52),(0x35854b0313612fc88a,22,58),(0x10d353819da2257eb8,23,43),(0xc25fc8a4599a3bb5e,23,44),(0xd22cee7f4c1e8735c,23,51),(0xfc33bd6c425147df4,23,59),(0x1c0db70b7542b840a2c,24,36),(0x3d483b24cf56db3e30,24,44),(0x368afa969b92495888,24,51),(0x6ff1629edcf697870,24,52),(0x188bfaf73025668e74,25,44),(0x1fcc19a46df8b92db8,25,51),(0x3303e5261ffca07734,26,35),(0x946e52c0187d2d9b4,26,51),(0x336c683fdd3b680c8,27,35),(0x70bede0c897d9289c2,28,52),(0x1127ccd36518e624738,29,36),(0xfc7f66ca7f2b578fc,29,49),(0x760a931642d1ba11a0,29,51),(0x3c88562f715b31f36e,29,52),(0x25aa96f71e62f6369e,29,53),(0x9f587930740c8a6048,31,35),(0x4198c074856e3ed73c,31,43),(0x793a158220127c704,31,44),(0x54014de368fc06a2c,31,59),(0xad4de3bc310002ca,32,40),(0x1bf39444ce637d9d2,32,55),(0x2756f1b05985b2d820,32,58),(0xa8fa06e7b8f719287c,33,36),(0x1e8d124caab933c994,33,48),(0x1cbd288cc859a41a90,33,52),(0xe7c2b6dfa178a4000,34,48),(0x1f9a8c2b7173a57002,34,51),(0x628d608b6783a2f2f8,34,52),(0xd48721d956108c578,35,38),(0x3251567bfb1343360,35,39),(0x7f5a13f2c4a451f9c,36,38),(0x25f128be6db9e18870,36,44),(0xcbe7d8e75102051320,36,50),(0x1e7b4841a1a3c8e296,37,49),(0x1cc718b40db0655e,41,51),(0x19ac47a76847dd829,42,49),(0xd57da82c361efddf5,43,59),(0xfaf5051f8da0bd58a6,45,52),(0x17cfd3832c10a66579,47,49),(0x1f48e81b68eebbf5e,48,49),(0x337cca18cf5abb7c6,48,53),(0xb85acd292f0f684f0,49,49),(0xff6cbb843b30fa48a4,49,55),(0x3cc595ca05301835c5,49,56),(0x4a5de7e725a9320285,50,50),(0x5afe6f2dc1a6a3e617,50,53),(0x2812f07ea03bdc0d9,50,58),(0x1a349c6f2f4257af0f,51,52),(0x561844e1219953b156,52,53),(0x1ac213500dd5bd87ec,53,53),(0x685048fa5e5c79a9d0,53,54),(0xaaf9f57a3a9455c0b,54,58),(0x4533204387fe286eb1,57,57),(0x8d344acd05f52e8dc4,59,59)]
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
theorem conclusion : AffineWireTree.Solves t9255 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9255

namespace W113Vega13.C00.N9256
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9256
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9256.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x3c10b0ba73285397d0,0x1001010121100,[.raw 2 0x1f7775f 21 0x13302030405380534052e0a240420041d02130f0f]⟩,⟨2,0x36e4846421db918740,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x5b0d8afa667732b8ee,0x110121000011,[.raw 2 0x35ddff5 10 0x1370224040133020304]⟩,⟨2,0x15b7b83064aea30174,0x2011010000011,[.raw 2 0x3d77ff5 23 0x138013301310605380534052e14240a23022008110f0f]⟩,⟨2,0x38787852a36defd8c8,0x1021010000011,[.raw 2 0x1f77ff5 26 0x1380133013106012a012901280127012614214620141a01af11]⟩,⟨2,0x1b4facdb6860d38ba8,0x111021000011,[.raw 2 0x357dff5 21 0x13702053805330532142402200219041802110f11]⟩,⟨2,0x1853d4143a33a31f30,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9256.length) := [(0x1469c1f0b1edef82b1c,0,51),(0x1c2816197f0f8a5c80,3,48),(0x169c2f3b3ea1182ca0,11,25),(0x117faba8be199442eb8,13,35),(0x15c52ed0cf2fe733c,14,36),(0xa0504ebd861e417dc2,15,56),(0x13d4316d3381846bb60,17,35),(0x176fa6c2121bf7af964,17,36),(0xf2e5ed4261b228c66c,17,52),(0x2c1a407f336ba6e128,17,53),(0x4f913f6a24b50b4c8,18,25),(0x356dad524d9fa4b570,18,29),(0x118ce6814bfeda98,18,39),(0x64e8f87568788f00a6,18,47),(0x189d7bec55e6caf698,18,52),(0x4644cc31bfbda12a1a,18,53),(0x4dc2ea3f3d9d071b6e,19,53),(0xc6eb1e895bc49c3f4,21,51),(0x1aec353ea121e2012,21,56),(0x857517b6171fe37bb0,22,51),(0x4ea952c61c38fa3006,22,52),(0x1bdda7442f959d8aa6,24,46),(0x9857a3e32b38b089ae,24,51),(0x3edb79bb1997f7d118,25,35),(0x7f4ecbdd07881214,25,39),(0x1f6dbcdd8ccbfbe88c,25,48),(0x4ee74fe9f6e5a79d14,25,49),(0xc6eb1e895bc49c3f4,25,52),(0xb65e54efd118f937f4,25,56),(0x19304dbaf5ce2a3d17c,26,35),(0x189d7bec55e6caf698,26,47),(0xb33fbed7ff99e04e8,26,48),(0x72a4c024cd04c18626,26,52),(0xf34e23c7e699a8d6a,26,53),(0x3c7479123dc130338e,26,55),(0x637be6eafd51fd08b8,26,56),(0x9fba52e00568ffcdf0,28,36),(0x166b8c6bcd3e5760e78,29,35),(0x85778ff7abf74d0364,29,36),(0xa5d3ffd05bd97a789c,29,52),(0xdfcaba17f5b74419c8,30,35),(0x2f81a8788a10d4a1e,31,39),(0x42ab30d6b8aad36244,31,47),(0x6bcee37d9b2c66feb4,31,53),(0x49a37af0625be1e5b8,32,33),(0x3c9a45252cc07c75d0,32,34),(0x185a3fc8ee94adfe118,32,35),(0xa0e654c4bc6fc7de28,32,36),(0x5471b94255fb715ca6,32,52),(0x78a5a9a6ba376b2cd0,33,35),(0xa248f9d1603483dc9a,33,56),(0x4795e66386179b93c,35,38),(0xf0fe2d78fadd43aa8,35,39),(0x19d0349b001c5ee18,35,41),(0x2fb95a726be0af001c,35,48),(0x1fc81843e53d6ca83e,36,38),(0x182996973b9394f46a,36,39),(0x713890bf674a73338,36,44),(0x836ac531399ad7c612,36,48),(0xe7bcdbc74265a62274,36,50),(0x38feb26e007a17a4da,36,55),(0x6916407aea62c2eb,39,39),(0x1e69a334b4b88f364,39,46),(0x2a9fd7c07f8e8e4e8,39,53),(0x19458ac32ac54d34,40,49),(0x1e6bdbe1c362c86a5,40,56),(0x6df5ff1663063085d,41,49),(0xc83f25f29d6ebce,42,42),(0xa76af7d55e0711a18,42,46),(0xfb21ae1c44e8e07e4,42,49),(0x38dfca583711ac8716,46,56),(0x11a2973a97ceee2711b,47,49),(0x2a5ab5b642e488bd911,48,49),(0xf7e0d757b001640d11,49,51),(0x90f6edd160103a0b6c,49,52),(0x138bc7815575e896eb0,49,55),(0x1c433b0a0e495e37c8,50,50),(0xa62d8b0372e76a9ed0,50,53),(0x19d31cd41b270d55500,51,51),(0x23f84249503102d0c61,51,56),(0x972a31f71f3570d723,52,53),(0x3b0683fab13a62ecf,52,56),(0xcb51267a61f9d0f07,53,53),(0xd75c82e414d175405,53,56),(0x10b43960b2159aa41fd,56,56)]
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
theorem conclusion : AffineWireTree.Solves t9256 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9256

namespace W113Vega13.C00.N9257
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9257
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9257.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x15301e5f2baaaaa593e0a2,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d0201370131012e06]⟩,⟨2,0xeda5bcfc34d4a15925228,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x2d3a441263f93dc54a84e,0x1001010211001,[.raw 2 0x1f77d7d 12 0x12d0201370131012f022308]⟩,⟨2,0x261e174464127a2c4c31c0,0x2000100111100,[.raw 2 0x3fdf55f 37 0x1370201963503f4344b3201fa31643001fa2e4b2b1028132702de231e12460e140d06eb1b]⟩,⟨2,0x9c95595cdf7d2c63f2c68,0x1000200111100,[.raw 2 0x1fff55f 10 0x137020131012f012d06]⟩,⟨2,0x71040f94f1f215243ff2,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020137020b04]⟩,⟨2,0x5a563c1f97748a1fc9aec,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e020137020904]⟩,⟨2,0x9a11136136790623b3c60,0x111211000011,[.raw 2 0x3575ff5 10 0x131012f012d06013702]⟩,⟨2,0x925856b9aaba44085760a,0x1001200111001,[.raw 2 0x1f7f57d 10 0x1370131012d06012f02]⟩,⟨2,0x13a578efaf7198cb917034,0x110010001211,[.raw 2 0x35f7f75 12 0x13202013701330131020608]⟩,⟨2,0x21d11af29b8cfd5621a26,0x110101000211,[.raw 2 0x35ddff5 12 0x1370131012e060133020304]⟩,⟨2,0x61a18e613305027167658,0x110101000112,[.raw 2 0x35ddfd7 10 0x1370131012e06012d02]⟩,⟨2,0x1d151102186e10fccc7c1a,0x1021011000011,[.raw 2 0x1f75ff5 23 0x12b02053705330a320531053014220620021d02181413]⟩,⟨2,0x793781073cd0d9a43a5f6,0x1001001110021,[.raw 2 0x1f7d5fd 14 0x13701340131022302060a013602]⟩,⟨2,0x644b4ee8b18a26fe26690,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x6029b587bcb3c909b6db4,0x110110001120,[.raw 2 0x35d7f5f 14 0x13602013701340131022302060a]⟩,⟨2,0xf1e1fe63740a7566855f8,0x1001010020011,[.raw 2 0x1f77ff5 22 0x13402012a012901280127012614214620141a01af11]⟩,⟨2,0x78e322e237754afe4a928,0x1001011020011,[.raw 2 0x1f75ff5 25 0x134020604053705330a320531053014220620021d02181413]⟩,⟨2,0xaad887c5f1fb385d662c,0x110100121100,[.raw 2 0x35df75f 25 0x53705330a320531053014220620021d021814130134020604]⟩,⟨2,0x59ed04bc759816669ef6,0x110100101120,[.raw 2 0x35df75f 14 0x137013601310223080134020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9257.length) := [(0x5b9528aea8fda4e3a9e42,6,39),(0xd0b5476f66f6304ada62f8,13,35),(0x2b01fd950641d495f73b10,13,44),(0x265406e7bf50b69c3115fc,13,49),(0x4bab11c67e113814bd62c6,13,52),(0x1d8f07388cb7e337e81a70,14,44),(0x1b125020d6883bae84fa12,14,52),(0x487ab591a008cd407956ce,15,44),(0xd2a13937431379658d8aa,15,55),(0x235144de8b9ba69b53fba,16,50),(0x39f9fc40f255182bfceb8e,16,55),(0xe2081f29e3e42a487fe4,17,18),(0xd74d0a3d82379cdc7ba6,17,39),(0xbc4f76edd658341d3d20c,17,52),(0x4ba8456ad2f9ab97bc48ec,17,53),(0x26df7c26d07dfe4bcd344e,17,55),(0x1ad981adb663af7a24e714,18,29),(0x1912b832448a5a0e4c1b46,18,48),(0x4740060962d413367b41b8,18,52),(0x4f347c577b779d196980ec,19,35),(0x3430b306341dd0b2185c70,20,52),(0x7a405445a7b881588ff28,21,35),(0x13dfcd11226e21029c8648,22,52),(0x1e4982230ae280a9a0604,23,39),(0x43793e6cad53625c078e52,23,51),(0xbc984e412de93eb99c254,24,24),(0xfa3a6d09c2e66af20a278,24,36),(0x33ed81c3fe81ecb7fde24,24,39),(0xb7db834f4366e464a70f4,25,28),(0x225b5c93c722a38e573378,25,29),(0x22cecb218391c19549b2f0,25,35),(0xef45dd0aaf5fd873291e,25,39),(0x1006dc808e50acfdece62,25,40),(0x498ea38693c259fa10d766,25,44),(0x3555736a20626e36f5af16,25,49),(0x92b08f81d7a9682cdbabf4,26,35),(0x292a55819db169556b0bf6,26,52),(0x54f2fa0cb10e3cf29d2bb8,27,36),(0x4874dbc88321b518d7b8f0,27,49),(0xd194546d0707b24b69d00,28,36),(0xe9b4f28c8e336b2588408,29,48),(0x1b6e4ad488b8025358176,29,53),(0xe8df1ba76843fdc77d0,31,39),(0x3ed9202f47cea9866cb1ca,31,44),(0x1f8d1b536c2d494fe6c556,31,49),(0xc4b6c42c05310a016a0e2,31,54),(0x16f4b6e90ec94b40be9f24,32,32),(0x39788672d1f0bd80dd132,32,40),(0x532bd7a6d9ce954ba313cc,33,34),(0x936796b57cefc7f440a54,33,48),(0x2cccbbddc049c43a4dae40,33,49),(0xe486fef4a55a25d28597e,35,38),(0x1773bd1c0d3b760398a2e4,35,39),(0x719b273f918a602e6d754,35,40),(0x70c033a7beb78e60fbaf6,35,41),(0xd2567a0bdad7a005a602,38,44),(0x16cfe02472783ccded6626,38,49),(0x5c98c262a177ebd331da6,38,55),(0x2a580fb8951e6e8000d2,39,39),(0x1409be5763fbf3a5c1e22,40,44),(0x69577a2d399075e6e09b4,40,45),(0x94483d47d85e582ce87e3,40,50),(0x1c9c24693d8e255e1aded,40,52),(0x9590a295af45f1fab6059,40,55),(0x3461dd7875c4fffc70a21,41,49),(0xb62d6bfb331ef42d3e643,41,55),(0xd0489b161c21bd6336a00,42,49),(0xadb39a893f5734775c1e9,42,50),(0xb1f3edc66314e92a9ec24,42,51),(0x4374950eaa7fda2d091ef,42,52),(0x4b4cf1c9a292a362a97b06,50,53),(0x2f1088abc6777a8e142d81,53,53)]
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
theorem conclusion : AffineWireTree.Solves t9257 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9257

namespace W113Vega13.C00.N9259
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9259
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9259.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x2e9b5feccd2e83b8f6c824,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d0201370131012e06]⟩,⟨2,0x174562c583e28b75c615d8,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x13602012f020304]⟩,⟨2,0x670f82b52b03250053feba,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x984eae2e87634b364349c,0x110010001112,[.raw 2 0x35f7f57 21 0x13202193723360531012a0a240a1d02180a173c11]⟩,⟨2,0x42c9cc8f0a0cdca87ebf90,0x110010001211,[.raw 2 0x35f7f75 12 0x1320201370136012f020908]⟩,⟨2,0xb3e513176b8cf6ef501a2,0x1001200111001,[.raw 2 0x1f7f57d 10 0x1370131012d06012f02]⟩,⟨2,0x949eb0667a8c8ab778f80,0x1001100111002,[.raw 2 0x1f5f57f 10 0x1370131012d06012e02]⟩,⟨2,0x8144b49cae131395655668,0x2000100111100,[.raw 2 0x3fdf55f 23 0x1370219361935323419321931192e022803270a0d6413]⟩,⟨2,0x2a20cd4dce3a774dd41218,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13702012e020904]⟩,⟨2,0x25d1a3c4f9b8b3b57ff7f8,0x1000200111100,[.raw 2 0x1fff55f 10 0x137020131012f012d06]⟩,⟨2,0x4666661544cbb8959b98cc,0x110101000211,[.raw 2 0x35ddff5 12 0x1370131012e060133020304]⟩,⟨2,0xaada1ddf508e3111012a4,0x111211000011,[.raw 2 0x3575ff5 10 0x131012f012d06013702]⟩,⟨2,0x391c6780a5360ddd40219a,0x2111011000011,[.raw 2 0x3575ff5 23 0x19361935323419321931192e022803270a0d6413013702]⟩,⟨2,0x28ebfb34c0441ff617ca32,0x1001011020011,[.raw 2 0x1f75ff5 25 0x134020604053705330a320531053014220620021d02181413]⟩,⟨2,0x1c23a2d1224e3672c0414a,0x111010000211,[.raw 2 0x3577ff5 12 0x13301320131060137020604]⟩,⟨2,0xd40172795f47a61feedd0,0x2100100111100,[.raw 2 0x37df55f 8 0x137020b04012b02]⟩,⟨2,0x42ba3ec86a570ff117c822,0x1001001120001,[.raw 2 0x1f7d7fd 31 0x13602053701913464321930192f012708213020141e1e1d26181210019119]⟩,⟨2,0x125a8c0ac068d33bfe697a,0x2011010001011,[.raw 2 0x3d77f75 12 0x12c0201370136012f020b08]⟩,⟨2,0x9b32c7dff6451f9066bf50,0x1001010020011,[.raw 2 0x1f77ff5 22 0x13402012a012901280127012614214620141a01af11]⟩,⟨2,0x77d5bbd60438e3c00933f8,0x1021011000011,[.raw 2 0x1f75ff5 23 0x12b02053705330a320531053014220620021d02181413]⟩,⟨2,0x7ebeb27c5e5797b0a8128,0x110110021110,[.raw 2 0x35d7f57 31 0x53701913464321930192f012708213020141e1e1d26181210019119013602]⟩,⟨2,0x3c5beadbfe9625ee736ff6,0x110110201110,[.raw 2 0x35d7f57 17 0x5320a22041e021d021802100f0d013602]⟩,⟨2,0x857eae1571c1208f6e0b4,0x110100121100,[.raw 2 0x35df75f 25 0x53705330a320531053014220620021d021814130134020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9259.length) := [(0xe764600e1cc2f4ca656270,13,35),(0x12e38ce222a3641c99fa9ca,13,44),(0xe96dd3d1384089620955ae,13,50),(0x87d93e220548dbee8e063c,13,52),(0x3d1788ebf0cb03d7158ed8,13,54),(0x23840dac3f969b7ba29f38,14,50),(0xccd66b8c39394cc6caf76c,15,44),(0x62123615795385109aa638,15,50),(0x3607481de8e8595abd45fc,15,55),(0x7cd494bf3fdea13ec14384,16,34),(0xcf8f899ccd724be2408ce4,16,50),(0x8713f0811bbb84686b104a,16,52),(0x187c9494ecad12bb6b79bd0,16,55),(0xfd7d64f8bcaf2f6150250,17,18),(0x2f5d701520efa845e5ac44,17,19),(0x1d98ee766fb8d707d0b1790,17,35),(0x11d744f9bea4faecaaa7f86,17,53),(0x393ed28779ab2293dbfeb4,18,29),(0xbaf7a540665f59ad96ac52,18,48),(0x536fe2060ff74b4dffa988,19,29),(0x5c03da4372f0fd5c597a0,19,34),(0x7502e3b2dc37817947b220,19,51),(0xeb707892bcb84d80dd455a,19,52),(0xdc02f52d3de0253f906184,22,50),(0x7c447660964679d9440c4c,22,52),(0x113eaf7907f5037b51edb26,23,51),(0x787d7354c9371c40ad4c40,24,24),(0x57966e7616ae1e70a4b98,24,40),(0x1d926fb45a606f85b66edf4,25,44),(0x1584216f3b379c88488c56e,25,49),(0x6f815ea131d2b63cb1638,26,34),(0x92b954648ef8405afc920,26,39),(0x1394041e2f5302691fb4600,26,52),(0x2df06bb1970270a32618e,27,42),(0x541f3a11c0a057032ef02a,27,43),(0x78fb698da90b5ee4a02eaa,29,48),(0x3028426ebcbdc6fa68cc2,30,39),(0xf15cf025326e2b6c7d74da,31,44),(0x2cf8885519f96fb2b757e32,31,49),(0x57615e9e43bf2e31627eac,32,32),(0x1268afc7dc892e911a758a,32,40),(0x1c980ffc1f103d0d5eec340,33,34),(0x4e666a7bef200d17354502,33,49),(0x1cb548599a1a5b2904c2d2,34,41),(0x3c13c9de2572da17a1e25e,35,38),(0x33e41ac6ec2f596059754e,35,39),(0x6cae6fd3239509903a91b0,35,41),(0x382cc04a4caecac918e544,36,38),(0x23eb17b7ee660d86dd5e34,38,44),(0x5e3ba045d9862b5f591978,38,49),(0x1a21363b3455dd1ac374d,38,54),(0x1773c894b9c4496eed0c97,38,55),(0x14a1c87699abe17e248b3,39,39),(0x219e9cc8f83bcc0732ebbe,39,51),(0xfc776e8b3c0900e0efc47,39,52),(0x1e9a36da395079b6760673,40,50),(0x1481312bf671bc6475b7f2,40,52),(0x205bf1d0b2d9ee8dca01e7,40,55),(0x151ef1e6b29b9421214070,41,44),(0xcdfcef53ae0306d7038f7,41,49),(0x13a3e0b67c3425c3064806,41,52),(0x16a93669dbb5216dc02a7c,41,55),(0x3d8e2728a7a8b1817a7dc3,42,49),(0x14f17bf2c049d8293e30b1,42,50),(0x17d47970890e78014d8efb,42,51),(0x15794002bbadf1e4cfc879,42,52),(0x7eab65e2d2023c05e29f9,42,55),(0x2495026a42d17c9e0ab2d18,50,53),(0x91df75fd3a9225dc57f4e6,53,53)]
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
theorem conclusion : AffineWireTree.Solves t9259 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9259

namespace W113Vega13.C00.N9260
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9260
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9260.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x5b900bae630e4f40d4,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x3044e0b40394156fd4,0x1001010121100,[.raw 2 0x1f7775f 25 0x133020304053505340a32053028240a2304200c1d04192313]⟩,⟨2,0x1164836eef1c691344,0x1021010001011,[.raw 2 0x1f77f75 33 0x12c0219364b3502ac33192f4b2e072a032902ac246422028e205a1d0a19058a19]⟩,⟨2,0x2eef086415fca9c8cc,0x110010001112,[.raw 2 0x35f7f57 28 0x1320201c3362331022a01aa240a21141d22180a170a140a1201dc15]⟩,⟨2,0x4b344565e491d6aaa4,0x110101020011,[.raw 2 0x35ddff5 25 0x53505340a32053028240a2304200c1d041923130133020304]⟩,⟨2,0x20eb4962844b2f13e4,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x13602012f020304]⟩,⟨2,0x1d384877685aaaf05c,0x1001001210001,[.raw 2 0x1f7ddfd 17 0x1360205320a22041e021d021802100f0d]⟩,⟨2,0x23d247bcbd1c53910,0x1001001110002,[.raw 2 0x1f7d5ff 28 0x1360201b9321e31012a01a024141f1e1d2a180a160a120a1001d215]⟩,⟨2,0x6f5046bbf72ece95ec,0x111021000011,[.raw 2 0x357dff5 10 0x1370201330224020306]⟩,⟨2,0x3b7b8b899254d90870,0x1001010020011,[.raw 2 0x1f77ff5 22 0x13402012a012901280127012614214620141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9260.length) := [(0xdc3395cf1f6a5cbd0,1,34),(0x247a8af8dc381c70168,1,35),(0x7b9f0b8bfb5e553b40,1,48),(0x45fb4865f92efe647c4,3,48),(0x58c0ba7c5582bc63774,3,55),(0x4ea2a98f40313b9598,13,52),(0x50897ee88ccc39a39c,13,53),(0x2d5dd458ce175c82d8,13,54),(0x149bb5ce85858fb4b8,14,54),(0x5f998bdccad7fa53bc,15,44),(0x35fcedfc15dc47ba8,15,54),(0x8924af99c5049c8c70,16,34),(0x57966c6f4d431c7208,16,53),(0xda27dbb8ff989b6c0,18,29),(0x1e72a44a415fabf138,18,49),(0x12405cc7b6ceba7218,18,52),(0x6a03adeef99b00fd1c,18,53),(0x3dab0f9a9d04c37790,19,49),(0x81dae2373013181ffa,19,52),(0x74605157dc5677d458,20,34),(0xed679facfa4a269080,20,36),(0xeaaf2b352c656a02a2,22,52),(0x276b2f7c476698051c,22,53),(0x484af53d42cbe5ba7c,22,54),(0x224464bc9606e02ea4,23,44),(0x5c8cd35cf1989d585c,24,44),(0x1b63aeee7fa2063be18,24,51),(0x2f3a5a8ee0307054c8,25,44),(0x7e9c4d2bf2c0d57fe0,25,49),(0x382e3415a3776b5f4c,25,53),(0x259f665e07db03746c,26,51),(0x387d7dd4b78d488eb8,26,54),(0x5edf2e3af5ed5011dc,28,53),(0x260586a8291a30c1ae8,29,34),(0x7435b30a4b7c4ac408,29,48),(0x93cec721ff6d9a9db4,29,50),(0x402b6192e290cfd55a,29,52),(0x2652faac9f8ee8dd054,29,54),(0xac0301ad80901536f4,31,44),(0xeee6179cdb86740e00,31,51),(0xf6c19fe84c07c1e528,32,34),(0x16f7783f4160ce28e98,32,36),(0x59367eb35f981e07bc,32,48),(0x381e8bc46bebe70038,32,50),(0x335a1774e968506980,33,48),(0x3c6e4f5f294d6012b8,33,50),(0x49ed4d0f06d882efac,33,53),(0x32904ce0f1648010858,34,34),(0x15534dfc0bcb462aec0,34,36),(0xaada8574dac676b80,34,39),(0x3c0548d0520512913e8,34,48),(0x2db0d0df338450d9210,34,52),(0x39cff83f63140863d88,35,35),(0x2a9c24c12576aa1f20,35,39),(0x19b8c28e802e165306,35,52),(0x12dc752b7a299edf544,35,53),(0x4c643486d90b54bbfcc,36,44),(0x273b9dbbdfe73e5e7b0,36,48),(0x7c63a27ed59ca2ecc78,36,51),(0x165dcb2c0fb1e0d2e4,38,54),(0x131911b2e78df0d0,39,39),(0x766e7b8ac10ce2974,39,47),(0x1041c3fb8567775e36,39,49),(0x217a15b6ce9f4b6254,39,51),(0xba422db9756bfe60e,39,52),(0x367d30510da1ac4f2,40,53),(0x557c9c88f7faaca6a,40,54),(0xfa06fb47dbc98976a,41,54),(0x3403a02faa074de50,42,44),(0x10a6660f09e0eeec6d0,44,47),(0x5f83d344e326219c06,44,48),(0x3b0e7aa4e07698f4e4,46,50),(0x6911d1ea3dc5420388c,47,49),(0x978a1c79ffb2df3e18,47,50),(0xc71e849e8d0632235e,48,49),(0x3a9157dc6ef4e6a23ba,50,51),(0x102226f7b4aada95c4c,50,53),(0x41af5396514924fcfaa,51,54),(0x101ac63b33ba7bc23d1,52,52),(0x85a845dfbe2375c9a9,52,55),(0xc1fdbad6702c7b292c,53,53)]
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
theorem conclusion : AffineWireTree.Solves t9260 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9260

namespace W113Vega13.C00.N9263
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9263
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9263.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x4a66cecc29148d2,0x11012000011,[.raw 2 0x3d77ff5 19 0x136020137013401320130062404230211040f]⟩,⟨2,0x111408df058ea80,0x11021000011,[.raw 2 0x3d7dff5 25 0x1360205350f330f3205301e2402190212041102100a0b1415]⟩,⟨2,0x11c4af05a4f18a8,0x1021010001011,[.raw 2 0x1f77f75 23 0x12c0205370f330a310530052e0a240a22082002131413]⟩,⟨2,0xd8eefccdb73c6,0x20011000111,[.raw 2 0x3ff5fd5 32 0x137020f3528330a322d31019130732c03260a2303c2220620221d2e1101eb19]⟩,⟨2,0x277b3c2c131654,0x21011000011,[.raw 2 0x3f75ff5 10 0x1360201300222020206]⟩,⟨2,0x266fe23b315b366,0x110020001111,[.raw 2 0x35fff55 29 0x132023c36143546331930052f01276e240220061906130c1206114b19]⟩,⟨2,0xe1171849682cc0,0x1001010121100,[.raw 2 0x1f7775f 25 0x133020304053705340532053014240a230220061d02131413]⟩,⟨2,0x15d5f84781804bc,0x11010200011,[.raw 2 0x3d77ff5 21 0x1360222040137013401320130062404230211040f]⟩,⟨2,0x13daee71b3f1b60,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0xfa9d82036ad488,0x110021000111,[.raw 2 0x35fdfd5 35 0x12e020293357d34193301af30642c0328072701c82401fa223219018218281205bc19]⟩,⟨2,0xf3ccc74cddc4f4,0x110101020011,[.raw 2 0x35ddff5 25 0x53705340532053014240a230220061d021314130133020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9263.length) := [(0xc58166fded2ce4,1,17),(0x9f7db27e88f46e2,1,51),(0x44954d5b33403138,3,51),(0x38fbcb89771587b2,11,44),(0x1d7793ad2592838,13,49),(0x203bdc11ea1fa2,15,49),(0x51da132f69658c,17,17),(0x5dc26a920e6dbe,17,39),(0xa962c7e187698ba,17,49),(0xc10262e82e2c32,18,44),(0x31a3541c41dc470,18,48),(0x1fe5f07fb4fdafa,18,51),(0x4c2ffe48054d8c4,18,54),(0x956a7edefb1cd0,19,29),(0x58c4967fb511560,19,35),(0xcbf3448779f1d6,19,48),(0x5f3d772fb66067c,19,49),(0x6346a83883b88e0,20,36),(0x116ab7e4a1e861b0,22,35),(0x1117079489dbace8,22,36),(0x3d21ce9a540fb0,22,39),(0xaa3e4fe3c005eec,22,52),(0x2acc94ccd6ac38,23,55),(0xa44030a2f9bead0,24,36),(0x2dfcb4d71441562,24,52),(0x1e494ac6a7827ce,24,53),(0x2071660e180bd38,26,51),(0x5743ab6c994c1de,26,52),(0x2c7231bd5b345ba,28,52),(0xb63a74b5e1ec9bc,29,35),(0x1bf047742158b9dc,29,36),(0x46db2e81ff91d30,29,50),(0xd82140e0f690cb0,29,52),(0xb75ce2b507400ac,30,34),(0x4c2ffe48054d8c4,30,49),(0x6cef1da25444b5e,31,49),(0x6cae03c2cb4a93c,32,35),(0x163dd3724fa95a54,32,36),(0x420f859e144d27c,32,49),(0x607bc1bae7d530,32,50),(0x1a27ff182180564,32,55),(0x10ebd883fad9ce40,33,35),(0x6892d9a74405030,33,48),(0xbc7d1385364a34,33,49),(0x1195b8ca3a3ffee,34,40),(0xd93c1009357582,34,41),(0x12018a7b768c720,34,42),(0x1970a2f578191820,34,46),(0x520940b52756a40,34,53),(0x2774521f54e0363c,35,48),(0x4c1b16fb3eb405b6,36,44),(0x2013864fd96b14de,36,48),(0x65c98b7983c682e,36,51),(0x27ce9e72ffb45c,38,52),(0x2836c69dd9dc56,38,55),(0x14147b62b25a74,39,44),(0x4f6bb9c6cfc6d8,39,50),(0xf9aad3e57bf5d9,39,55),(0x84e9d64a43fdf,40,52),(0x4b629f9de86a15,40,55),(0x1417b80c87c8d9a,41,55),(0x156dbfb5b4db4e4,42,52),(0x9778fda0af4557,44,46),(0x82cf42c8179ae1,44,47),(0x122d9dcb8bf369b9,44,48),(0x3011840e813f598,44,53),(0x1f2f48b84af5dd24,44,54),(0xaf62fa2e8c942c4,46,49),(0x3a54090d4dd9322,47,55),(0x286747cb8dabf10,48,50),(0x1d467676e6b653a,48,55),(0x10f21cf7394cef00,50,50),(0x86fa16ef249dec1,50,51),(0x26467da934db70,50,54),(0x164d507652995f3,51,52),(0x317830cba269e81,51,53),(0xfbdd722a0cefcea,53,54),(0x562d91cefe24729,54,54),(0x228fa5a676acde5,54,55),(0x129c66479368de91,55,55)]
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
theorem conclusion : AffineWireTree.Solves t9263 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9263

namespace W113Vega13.C00.N9265
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9265
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9265.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x387459b69f524551061284,0x21011000011,[.raw 2 0x3f75ff5 25 0x136023c383737053004211a20041d0a16061306110e0f5a15]⟩,⟨2,0x8a0d934d77d02233dec68,0x11021000011,[.raw 2 0x3d7dff5 23 0x136020537053414330f3205301e24041e041202111413]⟩,⟨2,0x3a2a476682ac64423b0be,0x12011000011,[.raw 2 0x3df5ff5 19 0x136020538053705320a22021d021806110f0f]⟩,⟨2,0x2badd69b787b1c12b2ce02,0x110020001111,[.raw 2 0x35fff55 23 0x132020537143605350f33053005252824041906111913]⟩,⟨2,0x4446b193a21a902bbc1f18,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x5122a6719dbc854fc23836,0x2010010000111,[.raw 2 0x3df7fd5 19 0x138020a3705360530021e021902120411140f]⟩,⟨2,0x5243051bcc6fbdce1ac006,0x110121000011,[.raw 2 0x35ddff5 12 0x1360224020b060133020304]⟩,⟨2,0x762fc464f49800252aa608,0x1001010121100,[.raw 2 0x1f7775f 21 0x13302030405340530052e1e2414230221081d190f]⟩,⟨2,0x2ce1f22da472d1cf9db32c,0x1021010000011,[.raw 2 0x1f77ff5 26 0x1380137013606012a012901280127012614214620141a01af11]⟩,⟨2,0x8ab4604c59ac385071b432,0x1010020000111,[.raw 2 0x1dfffd5 23 0x138020536143505300a2e021e021902120411140b1413]⟩,⟨2,0x2bf4acaff99f6856d7b278,0x1001010020011,[.raw 2 0x1f77ff5 22 0x13402012a012901280127012614214620141a01af11]⟩,⟨2,0x1402409dd697d6bd3c75b6,0x1001010120100,[.raw 2 0x1f777df 21 0x133020f370f360532053014240a23082102191411]⟩,⟨2,0x4d0e2a79e8a966eeafb162,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x1432cd50388ac10ded324e,0x110101020011,[.raw 2 0x35ddff5 21 0x5340530052e1e2414230221081d190f0133020304]⟩,⟨2,0xa1a3bbe915cc7f22dfde,0x110101021011,[.raw 2 0x35ddf75 21 0xf370f360532053014240a23082102191411013302]⟩,⟨2,0x1df3c17f0884a62f146130,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13702012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9265.length) := [(0x19a9bed14fe51a268ed564,2,39),(0x6be0dc54b173b7df162f8,3,42),(0x668291efcc7715007fc150,13,49),(0x67170698ad5a08375936c0,14,50),(0x69c0cd9ba59620001da0a2,14,52),(0x5efe9acd1c5bb5f6e27432,15,50),(0x36d0da743f210034a64164,16,26),(0x19bda519ccd40f19414fec,17,19),(0x2ca133dfc36259a5d9d964,17,25),(0x8ace2b04bb729f2117862c,17,34),(0x1d1f4df36601f3bef65414,17,39),(0x5f592c9af6ede868366860,17,47),(0x2c40a39e2ef3d09ad15eca,17,52),(0x1580ed50b417aa00c2474c,18,25),(0x8149a55c34adb1be866a4,18,29),(0x192310e0cf72557cf56ec8,18,32),(0xaf8593a177e0b3871aef20,18,48),(0xc31190ea15b8f4579a21ca,18,52),(0x177b3e730264f3b8991270,19,19),(0x23874532c2535d93b8a6,19,39),(0x59167a31de35e00d12b886,20,54),(0x943ec33ee79528bdbcbfa0,20,56),(0x31ec876bc04b2a8c26a0aec,22,35),(0x4068c203b3d95e99ea51c0,22,36),(0x29ccf5419cd77b07643740,22,46),(0xb8801616a730e02845e0a2,22,47),(0xb5f15c441218bb233e0c28,22,52),(0x155b8bd2d5f7b55e16933a2,22,53),(0x3889619f36c07395dc79b4,23,54),(0x16ddc497032459930dd95be,24,51),(0x44c3b802c1fc00b13c37d6,24,53),(0xd92b3a8630de94e84c4c,25,39),(0x67170698ad5a08375936c0,25,44),(0x363bd1275490078e3708784,26,35),(0x448673348c003c9a79ad30,26,47),(0x18defbec49cabe1b84bef80,26,48),(0x1c7e684212c8536d39ff702,26,52),(0x438c377cacf4e7c93e6a26,26,56),(0x1237a85f53754533010468,27,50),(0x35bcc68057b8ccd168dc0,28,35),(0xdde8920c3a2df5e07d19c,28,53),(0x300082a026267095db5c2c,29,33),(0x572ab91bab8c44063fb4ec,29,49),(0x3499d3ffacb1a0514ce3a6,29,50),(0x75c57e1d5bc14d24cab754,29,54),(0x4917997a42738fdde4d738,30,49),(0xa485d123ddf9d6c76c644,31,39),(0xb5b0f36fec9bc5f416514a,31,55),(0xb488d3f2dc02f53272a366,31,56),(0x293e98c7ea82ee1d5b1c4c,32,32),(0x13c2d8f0fc9733b6cdf514,32,33),(0x49a60e219a244600c42ec,33,34),(0x390dd1430ab270793def7ec,33,35),(0x2b172fd623f2da3d0836258,33,36),(0xb07fd41173093e30d997a6,33,48),(0x34fc5aa8073b1b61b1ce64,34,38),(0x97890914b863e53408588,35,38),(0xaca351a83966defe68f2a,35,39),(0x3ec220ac53d2575727612a,35,41),(0xf519b1ff63d5de527802a,36,38),(0x4b4dcbf0d11efe1f2b3ce4,36,39),(0x4002ac792a1ab354187a40,36,40),(0x9766b4e02b0c2f348bb0e,38,53),(0x181b2539ddf3dc91a4a13d,38,54),(0x12bb7fcb568c55d0eeb2b9,38,56),(0x3886353a8801a061ef5c,39,42),(0x258f7a20a5f4b8ff617e28,39,46),(0x36456456887bb9d92c43e,39,49),(0x7a1527c0341703781080e,39,56),(0x2f7251a7e4964161c970ad,41,49),(0x106fd5ab691a4d85dd3090,42,52),(0x4be1f52d5794e986dd8f9,42,55),(0x148564f796e3de765f9d06,44,46),(0x745a1e12cbabc8a4457aa2,50,50),(0x9ea9808a4c2b491e1e4ccc,54,54)]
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
theorem conclusion : AffineWireTree.Solves t9265 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9265

namespace W113Vega13.C00.N9267
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9267
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9267.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2af25,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13902013802]⟩,⟨2,0x385e6,0x11021000011,[.raw 2 0x3d7dff5 25 0x136020538053414330f3205301e24021e0412021102101415]⟩,⟨2,6526,0x21011000011,[.raw 2 0x3f75ff5 25 0x136020a39053305320f300a2428220221042004110a0c1915]⟩,⟨2,56662,0x12011000011,[.raw 2 0x3df5ff5 8 0x136020137020204]⟩,⟨2,0x1d79e,0x110020001111,[.raw 2 0x35fff55 31 0x132027d3801af3601e13319317d30032a022703902432192818141202ac17]⟩,⟨2,96224,0x1001010121100,[.raw 2 0x1f7775f 21 0x13302030405340530052e1e2414230221081d190f]⟩,⟨2,96654,0x102101111000,[.raw 2 0x37dd57f 6 0x13802013902]⟩,⟨2,42530,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,24674,0x120101111000,[.raw 2 0x37dd57f 29 0x143814360a350532283032243c231e220c20021e041d021c4b19013902]⟩,⟨2,0x246d1,0x110101020011,[.raw 2 0x35ddff5 21 0x5340530052e1e2414230221081d190f0133020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9267.length) := [(5016,0,0),(9730,0,1),(9680,0,2),(9797,0,3),(9896,0,4),(9684,0,5),(10066,0,6),(9651,0,7),(9643,0,8),(9675,0,9),(10249,0,10),(9558,0,11),(9881,0,12),(82991,0,39),(87668,0,48),(0x4c390a,0,52),(4944,1,1),(9566,1,2),(10117,1,3),(9628,1,4),(10124,1,5),(9606,1,6),(10091,1,7),(10149,1,8),(10115,1,9),(8925,1,10),(10550,1,11),(9699,1,12),(11185,1,42),(0x855c0,1,49),(0x7cf63,1,54),(5023,2,2),(10105,2,3),(9704,2,4),(9923,2,5),(9282,2,6),(10343,2,7),(9939,2,8),(9916,2,9),(9439,2,10),(9882,2,11),(9641,2,12),(13084,2,39),(4919,3,3),(9939,3,4),(9719,3,5),(9677,3,6),(9719,3,7),(9720,3,8),(9732,3,9),(9814,3,10),(10015,3,11),(9881,3,12),(4888,4,4),(9850,4,5),(9766,4,6),(9980,4,7),(9819,4,8),(9845,4,9),(9753,4,10),(9786,4,11),(9750,4,12),(4969,5,5),(9841,5,6),(9708,5,7),(9927,5,8),(9931,5,9),(9543,5,10),(10099,5,11),(9882,5,12),(5160,6,6),(9643,6,7),(9819,6,8),(9834,6,9),(10121,6,10),(9574,6,11),(9851,6,12),(4860,7,7),(9716,7,8),(9711,7,9),(9956,7,10),(9773,7,11),(9904,7,12),(4961,8,8),(9944,8,9),(9584,8,10),(10073,8,11),(9904,8,12),(4965,9,9),(9528,9,10),(10102,9,11),(9881,9,12),(5439,10,10),(8793,10,11),(9716,10,12),(0xa8a585,10,36),(5476,11,11),(9879,11,12),(4888,12,12),(46865,14,33),(0x77e2c,18,34),(0x6e090,18,35),(94977,18,52),(0x19ece,18,53),(0x4c1cf,18,56),(0x5c814,19,36),(0x1b970,19,52),(0x292ee,20,52),(82002,21,35),(0x11bcdd,22,35),(0x10c918,22,36),(54732,22,47),(0x619c1,22,51),(15999,22,52),(77301,22,54),(0x4193b,24,52),(64086,26,36),(5148,26,39),(0x747bc,26,48),(0x1b58c,26,51),(38215,26,55),(0x18c02,28,36),(0x1dd883,29,35),(0x91bee,29,36),(0x43732,29,52),(0x3fd46,32,35),(0x10c2ed,32,36),(0x714e2,32,50),(0x30659,32,52),(0xd7613,33,35),(0x666c1,33,36),(0x4320c,33,46),(0x2ac51,33,48),(0x678d1,33,49),(71442,33,52),(0x4fa09,33,54),(0x1fec38,34,36),(4095,34,39),(0x276dfb,34,50),(0x8c0aa,34,52),(0xd24a8,34,56),(0x2b01e1,35,35),(0x2d6cde,35,36),(36553,35,43),(0x223f7e,35,54),(0x206a51,35,57),(0xdc5c3,36,44),(0x113a85,36,50),(0x8c105,36,55),(22855,39,50),(0xdfec3,44,46),(0x1ab2a,44,49),(0x3ede4,44,54),(0x130052,46,57),(0x152025,48,49),(0x812a5,49,49),(91858,49,52),(0xf44b2,49,54),(0x27073,50,50),(0xcf8d3,50,51),(62228,50,53),(0xc99ba,50,55),(0x23a51,52,53),(0x2b9ff,53,53),(20255,53,56),(0x443ae,54,54),(61883,54,57),(0x4f6c3,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(524,![10,-40,-32,21,-18,11,-8,33,11,11,-20,-1,-15]),(1252,![14,-25,-9,-6,1,-11,13,-1,-11,-11,40,-38,-1]),(453,![14,8,-40,-10,-1,6,37,-24,6,6,-4,14,7]),(1595,![30,6,-11,40,9,-27,-13,-3,-27,-27,12,36,-4])]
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
theorem conclusion : AffineWireTree.Solves t9267 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9267

namespace W113Vega13.C00.N9268
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9268
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9268.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x693195aa2d83e454e,0x1012010001111,[.raw 2 0x1df7f55 12 0x12c02020401390133013106]⟩,⟨2,0x4f57e49b14337cef4,0x11021000011,[.raw 2 0x3d7dff5 27 0x136020539053405330532052e0a240218021202110210020f0f17]⟩,⟨2,0x23e9183f445af782fe,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020139020204]⟩,⟨2,0x16b96eaa91fc4867f2,0x1011010002111,[.raw 2 0x1d77fd5 8 0x12c020204013902]⟩,⟨2,0xa7d6e9347f0ef77fe,0x1011010200111,[.raw 2 0x1d77fd5 19 0x5330a240a22021d04160215020e0f0f013902]⟩,⟨2,0x6515ec14ca934c2c4,0x1001010121100,[.raw 2 0x1f7775f 21 0x13302030405340530052e1e2414230221081d190f]⟩,⟨2,0x160cb14e107cd65460,0x100102111000,[.raw 2 0x37df57f 8 0x13902012b020204]⟩,⟨2,0x420fb231ae833a0ca,0x100102111100,[.raw 2 0x37df55f 8 0x139020204012b02]⟩,⟨2,0x214ff34f75b3902a82,0x100101211000,[.raw 2 0x37ddd7f 19 0x1390205330a240a22021d04160215020e0f0f]⟩,⟨2,0x3c4beb097fd65d7b70,0x1001020111000,[.raw 2 0x1f7f57f 25 0x1390133012c063c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x70c4394f8debb5b10,0x210010001111,[.raw 2 0x3df7f55 12 0x13202013901330131020c08]⟩,⟨2,0xd0d257c1827f8ab00,0x1211010000111,[.raw 2 0x1d77fd5 12 0x13301320131020c08013902]⟩,⟨2,0x129b5a3ad29d3f74dc,0x1120101011000,[.raw 2 0x17ddd7f 10 0x1300201360222020206]⟩,⟨2,0x244c8b16ec16b6eaac,0x110101020011,[.raw 2 0x35ddff5 21 0x5340530052e1e2414230221081d190f0133020304]⟩,⟨2,0xb75f8267ff3ef330,0x21010100111,[.raw 2 0x3f777d5 10 0x1360222020206013002]⟩,⟨2,0x136bdbdb3e5cacddc8,0x1201101110000,[.raw 2 0x1f5d5ff 12 0x13901330131020c08013202]⟩,⟨2,0x578b3ccc3d5cc5386,0x110121000111,[.raw 2 0x35ddfd5 25 0x3c2e012a012946240a210a1f0e1b0a18781101390133012c06]⟩,⟨2,0x7e228b488c1bda8b6,0x1110101021000,[.raw 2 0x15ddf7f 14 0x13002013901360134022204020a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9268.length) := [(0x1dc6e7e1cd8a7e8758,2,39),(0x8374c57e72b107db76,13,52),(0x21fee5f4d17b1ee028,14,17),(0xa6558257dfacf69ca,14,49),(0x118e13166390872bf4,15,44),(0x13bd375971317f8a6,17,42),(0x3da1a8c29f45cf2a22,17,52),(0x4d6ce1d1e7b629c5c8,17,57),(0x5d360ddcea106a6896,18,51),(0x4c4c955ab4a16fd0a4,18,52),(0x7e570f68e2be9ac632,18,55),(0x135d70e92c5955d2aa,19,52),(0x46619f2be895cce91c,20,34),(0x3a7b9e4c4ce0f0424,20,36),(0x51193982f9609405c,22,25),(0x439d3f9c84e18288c,22,32),(0x989641b5ad84d6d730,22,34),(0x91869bfd1372b30790,22,35),(0x19345a40e631645116c,22,36),(0xbc32a882125569709a,22,52),(0x24aa86cba1c001c33a,23,51),(0x1219fe81f6f733ba2,24,42),(0x1a9f5462d8b71e8cd6,24,50),(0x6873a1c9848f2848d4,24,51),(0xc393517e061d6ebdc,24,54),(0x1b7d10dc8f84b17010,25,29),(0x4a20289fe23134ee8c,26,34),(0x16d1f0dd9a66e1fc0a,26,48),(0x11680d4b710cb9f858,26,52),(0x5bd7180cb7dfdaf0e,27,49),(0x4b642d4024797d2354,28,34),(0x5ae02f3159907a592e,28,54),(0xcf8931ced6714a13c,29,33),(0x5028e143be3b03a38,30,34),(0x528d23a38c6bab7ebe,30,49),(0x4a3ed97dd82c94938e,31,50),(0xa2fb27976b702983c,32,32),(0xbc93ade253c3d82514,32,34),(0x28e16ce5e827bf6bf4,32,54),(0xae87d30757ece5020e,32,57),(0xfd0c9f174c5e51b38,33,33),(0x74fd1c187b862806b0,33,34),(0x754ec422886d4fa344,33,35),(0x682d91d53a30f5be5c,33,36),(0x58161b109325116ad2,33,48),(0x9cf5a30910913190a,36,38),(0x162cebdc56be45f03a,36,39),(0x168a7e7337394770a4,36,40),(0x4f7bd54fd8f85c07c,36,41),(0x395a402be2c687f79,38,50),(0x134b6b82472fea191,38,54),(0x26cd2fb44c13c1b68,38,57),(0x354a139e0913c8c97,39,49),(0x4d9efd059769d8904,39,50),(0x778e4764836253c77,39,51),(0x7a14222aba9be61aa,39,52),(0x583f7342c2b7f2e51,40,44),(0x4d9efd059769d8904,40,50),(0x38be338c0eb033e1a,40,54),(0x583f7342c2b7f2e51,40,57),(0xece0f4236edca203,41,44),(0x14c872986f3ab40d4,41,49),(0x89f14d21eb37ef92f,42,49),(0x100179ac8291e36122,42,54),(0x1a8ab8691e217daa5,42,57),(0x46233c09a898da8898,44,46),(0x533df6fe7fe6befc2f,44,50),(0xff0649ffdcbfb8781,44,52),(0x1a350ec669a06c77e3,47,49),(0x3dfcaa9927c8399aea,50,50),(0x784c296c3bf35a739e,55,57)]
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
theorem conclusion : AffineWireTree.Solves t9268 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9268

namespace W113Vega13.C00.N9270
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9270
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9270.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x4a275,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013602]⟩,⟨2,0x442ba,0x1001010101120,[.raw 2 0x1f7775f 19 0x1370205340530052e1e2414230221081d190f]⟩,⟨2,99367,0x2100100111100,[.raw 2 0x37df55f 6 0x13602012b02]⟩,⟨2,80057,0x1001120111000,[.raw 2 0x1f5f57f 35 0x293357d34193301af30642c0328072701c82401fa223219018218281205bc19012e02]⟩,⟨2,0x24685,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,88492,0x110021000111,[.raw 2 0x35fdfd5 35 0x12e020293357d34193301af30642c0328072701c82401fa223219018218281205bc19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9270.length) := [(5513,0,0),(10874,0,1),(11149,0,2),(10657,0,3),(10809,0,4),(10702,0,5),(10863,0,6),(10965,0,7),(10768,0,8),(10731,0,9),(10998,0,10),(11168,0,11),(10918,0,12),(0x10cf60,0,48),(0x22b39b,0,51),(0x256fa8,0,52),(5491,1,1),(10920,1,2),(10794,1,3),(10803,1,4),(10919,1,5),(10848,1,6),(10766,1,7),(11047,1,8),(11031,1,9),(10663,1,10),(11204,1,11),(10909,1,12),(5778,2,2),(10579,2,3),(10782,2,4),(10517,2,5),(10617,2,6),(10938,2,7),(10633,2,8),(10616,2,9),(10865,2,10),(11609,2,11),(10938,2,12),(0xac80af,2,35),(0xc0e8ec,2,36),(5599,3,3),(10964,3,4),(11087,3,5),(11000,3,6),(10925,3,7),(10964,3,8),(10965,3,9),(10938,3,10),(10491,3,11),(10901,3,12),(0xc9875,3,44),(5477,4,4),(11019,4,5),(10956,4,6),(10872,4,7),(10920,4,8),(10865,4,9),(10849,4,10),(10699,4,11),(10903,4,12),(5532,5,5),(10956,5,6),(10725,5,7),(11129,5,8),(11131,5,9),(10728,5,10),(10701,5,11),(10849,5,12),(5516,6,6),(10963,6,7),(10870,6,8),(10882,6,9),(11100,6,10),(10457,6,11),(10825,6,12),(5579,7,7),(10593,7,8),(10638,7,9),(11347,7,10),(10605,7,11),(10858,7,12),(5618,8,8),(11258,8,9),(10474,8,10),(10941,8,11),(10874,8,12),(5649,9,9),(10531,9,10),(10945,9,11),(10898,9,12),(5839,10,10),(10316,10,11),(10869,10,12),(5990,11,11),(10974,11,12),(5442,12,12),(0x230f8,17,36),(62497,18,22),(13970,18,29),(25185,18,32),(9783,18,33),(0x7c1bb,18,34),(0x202f3,18,52),(0x3d847,18,55),(42795,20,36),(0x53e9a,21,43),(21334,22,39),(877,22,40),(88557,22,43),(97272,22,48),(0x90881,22,52),(87446,22,53),(0x52093,24,35),(0xfc997,24,36),(0x728dc,24,52),(0x39d68,25,49),(29420,28,52),(0x5f373,29,36),(1246,29,42),(0x1bc08,29,43),(0x91b42,29,52),(0x86a6d,32,35),(19222,32,42),(80904,32,44),(19075,32,52),(0x4bcff,33,43),(0x311b90,34,36),(0x1b9868,34,46),(0x301f8,34,48),(0x118841,34,51),(0x75216,34,52),(0x25e99c,34,53),(0x276f48,35,43),(0x2b8717,35,44),(0x50716,35,48),(0x1b1b74,35,51),(0x10bde9,35,55),(0x4a9a94,36,44),(0x148d5b,36,49),(0x16fd49,36,50),(0x6113e,36,51),(0xc71a7,36,54),(0x13a392,36,55),(83939,37,49),(2240,39,50),(6201,42,49),(8805,42,53),(0x98a25,43,49),(0x13d2cd,44,46),(0x670c0,44,50),(0x8a6a3,44,51),(0x606f4,44,53),(0x4ed98,44,55),(72364,45,55),(0xdd41d,46,49),(0x1ab569,48,52),(0x40c69,49,49),(0x142665,49,51),(0x9a98f,49,52),(4643,49,53),(0x4135c,50,50),(0x5b850,50,51),(0x676d4,50,54),(0x68247,50,55),(0x1b8a73,51,52),(0x8f485,51,53),(0x13b7a6,51,55),(0x2bddd,52,54),(0x10960b,53,54),(0xd2174,54,54),(0x20386,54,55),(0x867e9,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(3334,![9,9,26,-14,-6,-7,-16,-9,1,1,-21,40,4]),(720,![19,-10,30,-12,-5,-24,-1,26,-35,-35,40,-3,0]),(53515,![1,1,0,4,2,4,-1,-1,-4,-4,-2,0,2])]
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
theorem conclusion : AffineWireTree.Solves t9270 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9270

namespace W113Vega13.C00.N9272
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9272
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9272.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,28388,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013602]⟩,⟨2,68482,0x1021010001011,[.raw 2 0x1f77f75 29 0x12c020a3805371e330f310530052f1e240a231420021d041504133219]⟩,⟨2,0x1bd33,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x22fa8,0x1001010121110,[.raw 2 0x1f77757 10 0x1330203020106013702]⟩,⟨2,0x205ec,0x2100100111100,[.raw 2 0x37df55f 6 0x13602012b02]⟩,⟨2,22828,0x110101021011,[.raw 2 0x35ddf75 21 0x532053014240a230221061d02191e031411013302]⟩,⟨2,0x18a9e,0x110101020001,[.raw 2 0x35ddffd 10 0x1370201330203020106]⟩,⟨2,0x23b01,0x110101020011,[.raw 2 0x35ddff5 21 0x538053014240a230221061d0219140f0133020304]⟩,⟨2,0x35c8e,0x110020000111,[.raw 2 0x35fffd5 27 0x1380201af3501af300b27042628216e1946186e1701960604f113]⟩,⟨2,22971,0x110021000111,[.raw 2 0x35fdfd5 35 0x12e020293357d34193301af30642c0328072701c82401fa223219018218281205bc19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9272.length) := [(5569,0,0),(11620,0,1),(11283,0,2),(12074,0,3),(11958,0,4),(11913,0,5),(12583,0,6),(11489,0,7),(12190,0,8),(10549,0,9),(11745,0,10),(11035,0,11),(11801,0,12),(0x11badb,0,48),(5470,1,1),(11925,1,2),(12338,1,3),(11634,1,4),(11083,1,5),(10935,1,6),(11013,1,7),(11556,1,8),(11463,1,9),(11881,1,10),(12573,1,11),(12021,1,12),(0x1b1ca7,1,56),(5897,2,2),(11105,2,3),(11101,2,4),(11968,2,5),(11362,2,6),(11988,2,7),(12100,2,8),(12485,2,9),(10956,2,10),(11600,2,11),(11306,2,12),(0x306a0c,2,35),(0x360f6,2,39),(5447,3,3),(11936,3,4),(11639,3,5),(11973,3,6),(11969,3,7),(10949,3,8),(11952,3,9),(11291,3,10),(10987,3,11),(11741,3,12),(0x123711,3,43),(0xea060,3,48),(0x1297a1,3,51),(5992,4,4),(11652,4,5),(12453,4,6),(11181,4,7),(11069,4,8),(10403,4,9),(12457,4,10),(11503,4,11),(11719,4,12),(5566,5,5),(10630,5,6),(11361,5,7),(11422,5,8),(12061,5,9),(11582,5,10),(12366,5,11),(11494,5,12),(5484,6,6),(10904,6,7),(10450,6,8),(11415,6,9),(12178,6,10),(12252,6,11),(12264,6,12),(5798,7,7),(11980,7,8),(12040,7,9),(11578,7,10),(12038,7,11),(11662,7,12),(5084,8,8),(12848,8,9),(11806,8,10),(12154,8,11),(11311,8,12),(5869,9,9),(11577,9,10),(11749,9,11),(11030,9,12),(5575,10,10),(10868,10,11),(11866,10,12),(5527,11,11),(11234,11,12),(5956,12,12),(0x3927f,12,49),(0x8d7a2,17,35),(0xdb93e,17,36),(74591,17,44),(0x71a08,17,52),(51116,18,20),(25970,18,21),(0x4565c,18,32),(0x41c77,18,51),(0x6e706,18,52),(36644,18,54),(9984,21,25),(0x1933c,21,52),(8778,21,53),(0x47f6e,22,25),(34269,22,39),(0x573c7,22,52),(88430,22,53),(0x747d5,22,55),(0x1cb1b,22,56),(2846,24,35),(0x231a7,24,36),(0x271f2,24,52),(17276,25,33),(0x2ed32,25,52),(82688,26,48),(0x8fe51,29,36),(0x761a1,31,35),(41709,31,54),(0x12fd23,32,36),(0x7ad53,33,35),(10820,33,39),(96696,33,43),(19519,33,46),(0x1bd8c,33,56),(0x7f476,34,56),(0x13532c,35,43),(0xc37b9,35,44),(0x15bdb4,35,49),(0xa36d6,35,52),(0x1e42a8,35,55),(23781,36,39),(0x2c29a1,36,44),(0xc800c,36,48),(7052,36,49),(0x145107,36,51),(0x4862f,36,53),(0x61d45,36,54),(0x41188,36,56),(6454,39,54),(0x1c93a,43,49),(0x3a6fe,44,46),(0x4517d,44,56),(0x1d8f2d,48,49),(0x1049b2,49,49),(0x45403,49,51),(0x6dbbb,49,52),(0x792e9,49,55),(0xc1d83,49,56),(0xfb96e,50,54),(37026,50,56),(0x19265,53,54),(0x277ea,54,56),(0x47a7c,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(629,![10,-40,-9,-5,6,7,-5,8,9,8,21,-30,-29]),(587,![24,2,-31,11,38,-17,32,-17,-22,-40,20,-17,22]),(736,![23,-29,9,10,7,-22,-40,-20,-29,10,13,38,6]),(161,![5,-8,-32,-14,28,6,-2,-34,40,19,-30,14,4]),(770,![24,22,-14,-39,9,3,-4,14,-40,33,-14,-15,-2]),(1006,![12,-35,-40,15,12,3,6,-4,-2,-2,33,-35,2]),(799,![19,-14,24,40,-3,-11,-20,18,-24,-24,-3,4,16]),(1194,![17,-15,-5,-5,30,7,-13,-40,-9,-11,-1,38,-15]),(788,![7,11,3,-1,-40,18,12,-3,-17,-14,40,15,-21]),(2931,![31,22,-12,-15,3,-40,0,6,-3,-4,8,1,-2])]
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
theorem conclusion : AffineWireTree.Solves t9272 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9272

namespace W113Vega13.C00.N9273
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9273
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9273.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,82767,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013602]⟩,⟨2,21133,0x1021010001011,[.raw 2 0x1f77f75 25 0x12c02053705360a330531052f0a240a230620021d02151415]⟩,⟨2,0x28cb9,0x110101020001,[.raw 2 0x35ddffd 12 0x13702013801330132020108]⟩,⟨2,74052,0x110101020011,[.raw 2 0x35ddff5 12 0x13702010401380133013206]⟩,⟨2,0x1bf4f,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13802012e02]⟩,⟨2,0x205fa,0x2100100111100,[.raw 2 0x37df55f 6 0x13602012b02]⟩,⟨2,0x24d4b,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x1af47,0x1001010121110,[.raw 2 0x1f77757 12 0x13801330132020108013702]⟩,⟨2,39320,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013802]⟩,⟨2,82389,0x110021000111,[.raw 2 0x35fdfd5 28 0x12e02643819367d3564341933192c0428012732241e181e1002c517]⟩,⟨2,24864,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9273.length) := [(1182,0,0),(3634,0,1),(1978,0,2),(4540,0,3),(3516,0,4),(4381,0,5),(3382,0,6),(3733,0,7),(4242,0,8),(4051,0,9),(3100,0,10),(2548,0,11),(3770,0,12),(0xa2988,0,35),(0x41ddd9,0,52),(1297,1,1),(4213,1,2),(2872,1,3),(3229,1,4),(3471,1,5),(3359,1,6),(3611,1,7),(3962,1,8),(4134,1,9),(3597,1,10),(2815,1,11),(3873,1,12),(0x828f1,1,50),(1859,2,2),(3570,2,3),(2911,2,4),(4486,2,5),(2689,2,6),(4218,2,7),(5064,2,8),(4163,2,9),(2068,2,10),(3063,2,11),(3715,2,12),(0x9bf079,2,35),(0x72e03,2,36),(44646,2,39),(2071,3,3),(3250,3,4),(2219,3,5),(4522,3,6),(4007,3,7),(2113,3,8),(2616,3,9),(5494,3,10),(2540,3,11),(3234,3,12),(0x1d2f8b,3,36),(2004,4,4),(3835,4,5),(3434,4,6),(3160,4,7),(3204,4,8),(3593,4,9),(3821,4,10),(3910,4,11),(2772,4,12),(1695,5,5),(3129,5,6),(3350,5,7),(2487,5,8),(3074,5,9),(3807,5,10),(4633,5,11),(2513,5,12),(2137,6,6),(3610,6,7),(3578,6,8),(3285,6,9),(3763,6,10),(2622,6,11),(4074,6,12),(1884,7,7),(3003,7,8),(2953,7,9),(3572,7,10),(3240,7,11),(4164,7,12),(1834,8,8),(3479,8,9),(3166,8,10),(4898,8,11),(3632,8,12),(1644,9,9),(2984,9,10),(4993,9,11),(3435,9,12),(0x41edc,9,36),(1766,10,10),(2581,10,11),(4159,10,12),(1684,11,11),(3148,11,12),(1561,12,12),(25155,18,20),(0x6d971,18,32),(48354,18,51),(0x6198b,18,52),(0x608b9,18,54),(12538,19,44),(8142,19,52),(0x596a8,20,36),(16182,20,50),(57019,20,53),(29711,21,50),(55457,21,52),(0x32da8,22,35),(23339,22,39),(1646,22,46),(76490,22,52),(0x4f45d,22,55),(9910,24,36),(0x382eb,25,44),(33147,26,39),(0x93c34,26,52),(10793,29,52),(29803,29,55),(0x234d3c,32,36),(676,32,42),(0x61e22,33,35),(30803,33,46),(0x1c9d7,33,52),(0x1ddfa,33,55),(0x29bfc,34,51),(0x2b2579,35,35),(0x2b25ba,35,44),(0xa6aaa,35,49),(0x1337ce,35,52),(0xe334a,35,53),(0x3ade5a,35,55),(0x37de0e,35,56),(0x1fe033,36,44),(0x103eb1,36,51),(0x482c2,36,53),(0x146bfe,36,56),(15160,39,49),(12669,39,54),(23713,39,56),(0x68a38,43,49),(34492,44,54),(0x1628f0,44,55),(29462,46,49),(0x9898a,47,49),(0x9e91c,48,49),(0x35eee,49,51),(0x168d7d,49,55),(0x237f3,50,51),(0xad91c,50,54),(0x444e7,51,53),(87219,52,52),(0xaeff9,52,54),(0x28f81,52,55),(0x16fa0e,52,56),(0x39a23,53,54),(7571,53,56),(0x20a8e,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(690,![16,-40,-9,-3,11,-4,-4,5,-4,0,24,-23,-14]),(35,![15,-10,-24,9,27,-1,-19,-40,-1,7,-6,35,8]),(702,![10,-30,-37,37,10,-9,27,1,-22,-9,36,-40,9]),(87,![40,-15,29,-11,11,-25,7,-30,-28,-14,11,30,20]),(882,![6,40,30,32,-37,-22,-10,36,-17,-31,13,-8,3]),(1600,![2,21,-5,-28,-26,8,40,-2,-20,19,13,-1,-9]),(204,![6,-7,-1,-10,15,27,-24,13,-34,-13,13,4,-40]),(117,![6,-40,3,-34,-4,-3,28,10,-10,27,38,-40,-16]),(25158,![3,-2,0,3,1,-4,3,-3,-4,-1,2,2,4]),(701,![24,34,38,-30,-19,-25,-4,23,-27,-26,18,28,-40])]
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
theorem conclusion : AffineWireTree.Solves t9273 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9273

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve9273 : AffineWireTree.Solves t9273 goal := N9273.conclusion
theorem solve9272 : AffineWireTree.Solves t9272 goal := N9272.conclusion
theorem solve9271 : AffineWireTree.Solves t9271 goal := AffineWireTree.combine t9271 l9271 goal solve9272 solve9273
theorem solve9270 : AffineWireTree.Solves t9270 goal := N9270.conclusion
theorem solve9269 : AffineWireTree.Solves t9269 goal := AffineWireTree.combine t9269 l9269 goal solve9270 solve9271
theorem solve9268 : AffineWireTree.Solves t9268 goal := N9268.conclusion
theorem solve9267 : AffineWireTree.Solves t9267 goal := N9267.conclusion
theorem solve9266 : AffineWireTree.Solves t9266 goal := AffineWireTree.combine t9266 l9266 goal solve9267 solve9268
theorem solve9265 : AffineWireTree.Solves t9265 goal := N9265.conclusion
theorem solve9264 : AffineWireTree.Solves t9264 goal := AffineWireTree.combine t9264 l9264 goal solve9265 solve9266
theorem solve9263 : AffineWireTree.Solves t9263 goal := N9263.conclusion
theorem solve9262 : AffineWireTree.Solves t9262 goal := AffineWireTree.combine t9262 l9262 goal solve9263 solve9264
theorem solve9261 : AffineWireTree.Solves t9261 goal := AffineWireTree.combine t9261 l9261 goal solve9262 solve9269
theorem solve9260 : AffineWireTree.Solves t9260 goal := N9260.conclusion
theorem solve9259 : AffineWireTree.Solves t9259 goal := N9259.conclusion
theorem solve9258 : AffineWireTree.Solves t9258 goal := AffineWireTree.combine t9258 l9258 goal solve9259 solve9260
theorem solve9257 : AffineWireTree.Solves t9257 goal := N9257.conclusion
theorem solve9256 : AffineWireTree.Solves t9256 goal := N9256.conclusion
theorem solve9255 : AffineWireTree.Solves t9255 goal := N9255.conclusion
theorem solve9254 : AffineWireTree.Solves t9254 goal := N9254.conclusion
theorem solve9253 : AffineWireTree.Solves t9253 goal := AffineWireTree.combine t9253 l9253 goal solve9254 solve9255
theorem solve9252 : AffineWireTree.Solves t9252 goal := N9252.conclusion
theorem solve9251 : AffineWireTree.Solves t9251 goal := AffineWireTree.combine t9251 l9251 goal solve9252 solve9253
theorem solve9250 : AffineWireTree.Solves t9250 goal := N9250.conclusion
theorem solve9249 : AffineWireTree.Solves t9249 goal := N9249.conclusion
theorem solve9248 : AffineWireTree.Solves t9248 goal := N9248.conclusion
theorem solve9247 : AffineWireTree.Solves t9247 goal := AffineWireTree.combine t9247 l9247 goal solve9248 solve9249
theorem solve9246 : AffineWireTree.Solves t9246 goal := N9246.conclusion
theorem solve9245 : AffineWireTree.Solves t9245 goal := AffineWireTree.combine t9245 l9245 goal solve9246 solve9247
theorem solve9244 : AffineWireTree.Solves t9244 goal := AffineWireTree.combine t9244 l9244 goal solve9245 solve9250
theorem solve9243 : AffineWireTree.Solves t9243 goal := N9243.conclusion
theorem solve9242 : AffineWireTree.Solves t9242 goal := N9242.conclusion
theorem solve9241 : AffineWireTree.Solves t9241 goal := AffineWireTree.combine t9241 l9241 goal solve9242 solve9243
theorem solve9240 : AffineWireTree.Solves t9240 goal := AffineWireTree.combine t9240 l9240 goal solve9241 solve9244
theorem solve9239 : AffineWireTree.Solves t9239 goal := AffineWireTree.combine t9239 l9239 goal solve9240 solve9251
theorem solve9238 : AffineWireTree.Solves t9238 goal := AffineWireTree.combine t9238 l9238 goal solve9239 solve9256
theorem solve9237 : AffineWireTree.Solves t9237 goal := AffineWireTree.combine t9237 l9237 goal solve9238 solve9257
theorem solve9236 : AffineWireTree.Solves t9236 goal := AffineWireTree.combine t9236 l9236 goal solve9237 solve9258
theorem solve9235 : AffineWireTree.Solves t9235 goal := AffineWireTree.combine t9235 l9235 goal solve9236 solve9261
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
    have v9032 : Valid t9032 x := by
      refine push_valid 38 t9031 ⟨l9031, false⟩ x v9031 ?_
      change 0 ≤ evalLinear l9031 x
      rw [e9031]
      exact hpos 7512 (by decide)
    have e9032 : evalLinear l9032 x = signedMass w 4284 := eval_mask w 4284 l9032 (by decide +kernel)
    have v9232 : Valid t9232 x := by
      refine push_valid 38 t9032 ⟨negLinear l9032, true⟩ x v9032 ?_
      change 0 < evalLinear (negLinear l9032) x
      rw [evalLinear_neg, e9032]
      exact neg_pos.mpr (hneg 4284 (by decide))
    have e9232 : evalLinear l9232 x = signedMass w 3215 := eval_mask w 3215 l9232 (by decide +kernel)
    have v9233 : Valid t9233 x := by
      refine push_valid 38 t9232 ⟨l9232, false⟩ x v9232 ?_
      change 0 ≤ evalLinear l9232 x
      rw [e9232]
      exact hpos 3215 (by decide)
    have e9233 : evalLinear l9233 x = signedMass w 4788 := eval_mask w 4788 l9233 (by decide +kernel)
    have v9234 : Valid t9234 x := by
      refine push_valid 38 t9233 ⟨l9233, false⟩ x v9233 ?_
      change 0 ≤ evalLinear l9233 x
      rw [e9233]
      exact hpos 4788 (by decide)
    have e9234 : evalLinear l9234 x = signedMass w 4755 := eval_mask w 4755 l9234 (by decide +kernel)
    have v9235 : Valid t9235 x := by
      refine push_valid 38 t9234 ⟨l9234, false⟩ x v9234 ?_
      change 0 ≤ evalLinear l9234 x
      rw [e9234]
      exact hpos 4755 (by decide)
    exact solve9235 x (fun j => hw.nonneg _) (weights_mass w hw) v9235
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1.H1 := W113Vega13.PhysicalCase.solution
