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
def t9431 := AffineClosure.negative t9233 l9233
def l9431 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t9432 := AffineClosure.positive t9431 l9431
def l9432 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t9433 := AffineClosure.positive t9432 l9432
def l9433 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t9434 := AffineClosure.positive t9433 l9433
def t9435 := AffineClosure.negative t9433 l9433
def t9436 := AffineClosure.negative t9432 l9432
def l9436 : Linear 13 := ![1,-1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t9437 := AffineClosure.positive t9436 l9436
def l9437 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,1,-1,-1,-1]
def t9438 := AffineClosure.positive t9437 l9437
def l9438 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t9439 := AffineClosure.positive t9438 l9438
def t9440 := AffineClosure.negative t9438 l9438
def l9440 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t9441 := AffineClosure.positive t9440 l9440
def t9442 := AffineClosure.negative t9440 l9440
def t9443 := AffineClosure.negative t9437 l9437
def t9444 := AffineClosure.negative t9436 l9436
def l9444 : Linear 13 := ![-1,1,-1,-1,1,1,1,-1,1,-1,-1,1,-1]
def t9445 := AffineClosure.positive t9444 l9444
def l9445 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t9446 := AffineClosure.positive t9445 l9445
def l9446 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t9447 := AffineClosure.positive t9446 l9446
def t9448 := AffineClosure.negative t9446 l9446
def t9449 := AffineClosure.negative t9445 l9445
def l9449 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t9450 := AffineClosure.positive t9449 l9449
def t9451 := AffineClosure.negative t9449 l9449
def t9452 := AffineClosure.negative t9444 l9444
def l9452 : Linear 13 := ![1,1,-1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t9453 := AffineClosure.positive t9452 l9452
def t9454 := AffineClosure.negative t9452 l9452
def l9454 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t9455 := AffineClosure.positive t9454 l9454
def t9456 := AffineClosure.negative t9454 l9454
def t9457 := AffineClosure.negative t9431 l9431
def l9457 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t9458 := AffineClosure.positive t9457 l9457
def l9458 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t9459 := AffineClosure.positive t9458 l9458
def l9459 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t9460 := AffineClosure.positive t9459 l9459
def l9460 : Linear 13 := ![1,-1,1,-1,1,-1,1,-1,-1,-1,1,1,1]
def t9461 := AffineClosure.positive t9460 l9460
def l9461 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t9462 := AffineClosure.positive t9461 l9461
def l9462 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t9463 := AffineClosure.positive t9462 l9462
def l9463 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t9464 := AffineClosure.positive t9463 l9463
def l9464 : Linear 13 := ![1,-1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t9465 := AffineClosure.positive t9464 l9464
def t9466 := AffineClosure.negative t9464 l9464
def l9466 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t9467 := AffineClosure.positive t9466 l9466
def t9468 := AffineClosure.negative t9466 l9466
def l9468 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,1,-1]
def t9469 := AffineClosure.positive t9468 l9468
def t9470 := AffineClosure.negative t9468 l9468
def t9471 := AffineClosure.negative t9463 l9463
def t9472 := AffineClosure.negative t9462 l9462
def t9473 := AffineClosure.negative t9461 l9461
def l9473 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t9474 := AffineClosure.positive t9473 l9473
def l9474 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t9475 := AffineClosure.positive t9474 l9474
def l9475 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t9476 := AffineClosure.positive t9475 l9475
def l9476 : Linear 13 := ![1,-1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t9477 := AffineClosure.positive t9476 l9476
def l9477 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t9478 := AffineClosure.positive t9477 l9477
def t9479 := AffineClosure.negative t9477 l9477
def t9480 := AffineClosure.negative t9476 l9476
def t9481 := AffineClosure.negative t9475 l9475
def t9482 := AffineClosure.negative t9474 l9474
def t9483 := AffineClosure.negative t9473 l9473
def t9484 := AffineClosure.negative t9460 l9460
def l9484 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t9485 := AffineClosure.positive t9484 l9484
def l9485 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t9486 := AffineClosure.positive t9485 l9485
def t9487 := AffineClosure.negative t9485 l9485
def t9488 := AffineClosure.negative t9484 l9484
def t9489 := AffineClosure.negative t9459 l9459
def l9489 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t9490 := AffineClosure.positive t9489 l9489
def t9491 := AffineClosure.negative t9489 l9489
def l9491 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t9492 := AffineClosure.positive t9491 l9491
def l9492 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t9493 := AffineClosure.positive t9492 l9492
def l9493 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t9494 := AffineClosure.positive t9493 l9493
def t9495 := AffineClosure.negative t9493 l9493
def l9495 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t9496 := AffineClosure.positive t9495 l9495
def t9497 := AffineClosure.negative t9495 l9495
def t9498 := AffineClosure.negative t9492 l9492
def t9499 := AffineClosure.negative t9491 l9491
def l9499 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,-1]
def t9500 := AffineClosure.positive t9499 l9499
def t9501 := AffineClosure.negative t9499 l9499
def l9501 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,1]
def t9502 := AffineClosure.positive t9501 l9501
def l9502 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t9503 := AffineClosure.positive t9502 l9502
def t9504 := AffineClosure.negative t9502 l9502
def t9505 := AffineClosure.negative t9501 l9501
def l9505 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t9506 := AffineClosure.positive t9505 l9505
def t9507 := AffineClosure.negative t9505 l9505
def t9508 := AffineClosure.negative t9458 l9458
def l9508 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t9509 := AffineClosure.positive t9508 l9508
def l9509 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t9510 := AffineClosure.positive t9509 l9509
def l9510 : Linear 13 := ![1,-1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t9511 := AffineClosure.positive t9510 l9510
def l9511 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t9512 := AffineClosure.positive t9511 l9511
def l9512 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t9513 := AffineClosure.positive t9512 l9512
def t9514 := AffineClosure.negative t9512 l9512
def t9515 := AffineClosure.negative t9511 l9511
def l9515 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t9516 := AffineClosure.positive t9515 l9515
def t9517 := AffineClosure.negative t9515 l9515
def t9518 := AffineClosure.negative t9510 l9510
def l9518 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t9519 := AffineClosure.positive t9518 l9518
def t9520 := AffineClosure.negative t9518 l9518
def t9521 := AffineClosure.negative t9509 l9509
def l9521 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,1,1]
def t9522 := AffineClosure.positive t9521 l9521
def t9523 := AffineClosure.negative t9521 l9521
def l9523 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t9524 := AffineClosure.positive t9523 l9523
def t9525 := AffineClosure.negative t9523 l9523
def t9526 := AffineClosure.negative t9508 l9508
def t9527 := AffineClosure.negative t9457 l9457
def l9527 : Linear 13 := ![-1,-1,-1,1,-1,1,-1,1,1,1,-1,-1,1]
def t9528 := AffineClosure.positive t9527 l9527
def l9528 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t9529 := AffineClosure.positive t9528 l9528
def t9530 := AffineClosure.negative t9528 l9528
def l9530 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t9531 := AffineClosure.positive t9530 l9530
def t9532 := AffineClosure.negative t9530 l9530
def l9532 : Linear 13 := ![-1,-1,-1,1,1,1,1,1,-1,1,-1,-1,1]
def t9533 := AffineClosure.positive t9532 l9532
def l9533 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t9534 := AffineClosure.positive t9533 l9533
def l9534 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t9535 := AffineClosure.positive t9534 l9534
def t9536 := AffineClosure.negative t9534 l9534
def t9537 := AffineClosure.negative t9533 l9533
def t9538 := AffineClosure.negative t9532 l9532
def t9539 := AffineClosure.negative t9527 l9527
def l9539 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,1,1]
def t9540 := AffineClosure.positive t9539 l9539
def l9540 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t9541 := AffineClosure.positive t9540 l9540
def l9541 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t9542 := AffineClosure.positive t9541 l9541
def l9542 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t9543 := AffineClosure.positive t9542 l9542
def t9544 := AffineClosure.negative t9542 l9542
def l9544 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t9545 := AffineClosure.positive t9544 l9544
def t9546 := AffineClosure.negative t9544 l9544
def t9547 := AffineClosure.negative t9541 l9541
def t9548 := AffineClosure.negative t9540 l9540
def t9549 := AffineClosure.negative t9539 l9539
def l9549 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t9550 := AffineClosure.positive t9549 l9549
def l9550 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,1,1,-1]
def t9551 := AffineClosure.positive t9550 l9550
def t9552 := AffineClosure.negative t9550 l9550
def t9553 := AffineClosure.negative t9549 l9549
end W113Vega13.C00

namespace W113Vega13.C00.N9434
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9434
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9434.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x3e74910568,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013502]⟩,⟨2,0x13a45f2470,0x112101000111,[.raw 2 0x35ddfd5 8 0x131020204013402]⟩,⟨2,0x91af270ca2,0x110101002111,[.raw 2 0x35ddfd5 8 0x133020204013402]⟩,⟨2,0x4a11992b84,0x1001020111000,[.raw 2 0x1f7f57f 21 0x134023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x8df80a6324,0x2100100111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,0x3636b3a392,0x110021000111,[.raw 2 0x35fdfd5 17 0x12e0223341933053101290a2416183c0d]⟩,⟨2,0x2f836ea4be,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1350201340131012e06]⟩,⟨2,0x739f1da1d2,0x211011000011,[.raw 2 0x3d75ff5 10 0x1340131012e06013502]⟩,⟨2,0x5cbabb0d8a,0x1002010111000,[.raw 2 0x1ff757f 8 0x134020131020204]⟩,⟨2,0x5dc55b6d26,0x1001010112000,[.raw 2 0x1f775ff 8 0x134020133020204]⟩,⟨2,0x3c513b400,0x110101002011,[.raw 2 0x35ddff5 8 0x133020134020204]⟩,⟨2,0xbe74bb0702,0x120101011000,[.raw 2 0x37ddd7f 10 0x13602012b0222020206]⟩,⟨2,0x49afa3d4e6,0x120100111100,[.raw 2 0x37df55f 10 0x1360222020206012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9434.length) := [(0x7e8ada6b9c,0,51),(0x329df0f7d8,1,33),(0x171f37ebc7c,1,35),(0x441bf578fa,1,53),(0xc4919c6caa,2,39),(0x1db0b905870,2,43),(0x193c6016124,13,51),(0x77abd0ca,14,39),(0x905dd72cae,14,53),(0xb4dc593950,17,29),(0x25a683b382c,17,34),(0x64e402aac8,17,44),(0xacb86ec4f8,17,53),(0x62deaa4ee8,18,34),(0x6c69dc53cc,18,36),(0x45b1432fa0,19,35),(0x1691cac3ee8,21,35),(0xf21728f1ea,21,43),(0x1b8b8612c8c,21,51),(0x40484e79870,22,35),(0x483c9caf200,22,36),(0x8b7cd802,22,39),(0xc31617187e,22,43),(0x7936f15f748,24,34),(0xea15039b20,24,46),(0x4bece973c4,24,47),(0x47314faa196,24,49),(0x40915b1fcc,24,50),(0x2d8a75eae5c,24,52),(0x12a8988580,25,29),(0x63836cc62c,25,33),(0x46f56d1190,25,49),(0xaaa5d235fc,25,51),(0x184e42696e2,25,53),(0x4a6465105e,27,49),(0xac6a9cdddc,28,36),(0xbf832e8bc4,29,29),(0x57a3a549958,29,35),(0x1abd80bfe48,29,51),(0xe4a0297a36,29,52),(0x69b302d57e,29,53),(0x48b3829488,29,54),(0x3040b95710,30,34),(0xe833bbb0b8,31,34),(0x59d9b46224,31,36),(0x163721478ce,31,49),(0x8faec2eeec,32,35),(0x5ee8b6614d8,32,36),(0xb8e49b5a08,33,35),(0x17a7708e538,33,51),(0x26e56830f7e,33,53),(0xf809832492,33,54),(0xbe3874ca2cc,34,51),(0x85992056420,35,35),(0x195bcf19ba,36,39),(0x466998a7c,36,42),(0x1ddd6e939cc,36,50),(0x3eb751678e4,36,51),(0x318a920c,39,46),(0x12b2d89f9,39,50),(0x2a61a396d,42,50),(0x92c3a334b8,43,44),(0x4a456eada9,43,51),(0x13a7c226142,44,52),(0xbdd047a16a,45,52),(0xa07bc818f08,46,49),(0x1ebc19ab7ea,48,51),(0x468d2a593cd,50,50),(0x2a2e0dd80ee,50,52),(0x29175a618d3,50,53),(0x5e663b5a57d,52,54),(0x47005c50aa2,53,53),(0xe19746721e,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 65
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9434 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9434

namespace W113Vega13.C00.N9435
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9435
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9435.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3c9f9,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013502]⟩,⟨2,0x31fb4,0x1001020111000,[.raw 2 0x1f7f57f 21 0x134023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,89469,0x1002010111000,[.raw 2 0x1ff757f 8 0x134020131020204]⟩,⟨2,27948,0x1001010112000,[.raw 2 0x1f775ff 8 0x134020133020204]⟩,⟨2,34131,0x1001010200111,[.raw 2 0x1f77fd5 25 0x1360232341e330f310530052e01291e2414231e20021d5015]⟩,⟨2,6390,0x2100100111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,0x28af8,0x110101211000,[.raw 2 0x35ddd7f 25 0x32341e330f310530052e01291e2414231e20021d5015013602]⟩,⟨2,29711,0x211011000011,[.raw 2 0x3d75ff5 10 0x1340131012e06013502]⟩,⟨2,0x18944,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1350201340131012e06]⟩,⟨2,22276,0x110101002111,[.raw 2 0x35ddfd5 8 0x133020204013402]⟩,⟨2,23605,0x112101000111,[.raw 2 0x35ddfd5 8 0x131020204013402]⟩,⟨2,46110,0x111021000011,[.raw 2 0x357dff5 14 0x1340131012e0601340224020206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9435.length) := [(5379,0,0),(15256,0,1),(10698,0,2),(10634,0,3),(10712,0,4),(10419,0,5),(10523,0,6),(10709,0,7),(10787,0,8),(10815,0,9),(10648,0,10),(10916,0,11),(10651,0,12),(0x2097c6,0,51),(4790,1,1),(10141,1,2),(10219,1,3),(10084,1,4),(11078,1,5),(10823,1,6),(11464,1,7),(10656,1,8),(10458,1,9),(11342,1,10),(10868,1,11),(10028,1,12),(0x3fd50,1,18),(5094,2,2),(10303,2,3),(10335,2,4),(11486,2,5),(11374,2,6),(10933,2,7),(10541,2,8),(10339,2,9),(11310,2,10),(10264,2,11),(10309,2,12),(93679,2,51),(5292,3,3),(10509,3,4),(11243,3,5),(11028,3,6),(10878,3,7),(10553,3,8),(10453,3,9),(11052,3,10),(10494,3,11),(10456,3,12),(5261,4,4),(10738,4,5),(10636,4,6),(11010,4,7),(10746,4,8),(10651,4,9),(10962,4,10),(10964,4,11),(10310,4,12),(0x553b6,4,51),(4764,5,5),(9469,5,6),(10828,5,7),(11035,5,8),(11183,5,9),(10012,5,10),(11646,5,11),(11101,5,12),(4719,6,6),(11039,6,7),(11113,6,8),(11145,6,9),(10153,6,10),(11793,6,11),(10912,6,12),(46713,6,44),(0x1e0841,6,49),(5062,7,7),(10577,7,8),(10708,7,9),(10433,7,10),(10187,7,11),(11106,7,12),(5288,8,8),(10522,8,9),(10871,8,10),(10372,8,11),(10637,8,12),(5249,9,9),(10976,9,10),(10291,9,11),(10502,9,12),(5079,10,10),(11034,10,11),(11129,10,12),(0x2a915d,10,51),(4858,11,11),(10665,11,12),(5160,12,12),(0x27135,13,51),(87949,17,29),(0x6331c,17,36),(0x1b42f,18,29),(6011,18,54),(0x5d3c7,20,36),(21415,20,46),(0x44388,22,36),(0x42616,24,34),(0xf05d0,24,35),(0x11c38a,24,36),(0x89cde,24,49),(0x9b860,24,52),(0x90ab4,24,54),(0x1f355,25,29),(0xc53bc,25,35),(0x6943f,25,44),(0x1f9e0,25,49),(0x4fa1f,25,53),(0x1b81c,25,54),(0x282e3,26,53),(21074,28,52),(0x217c6,29,35),(2601,29,39),(0x1e62f,29,49),(65045,29,51),(0x59b62,29,52),(0x34ae7,29,54),(0x2c25d,31,34),(0xd2a61,32,35),(0x8c684,32,36),(0xd7bb9,32,43),(0x42359,32,47),(0x2310b,32,48),(84262,32,49),(36200,32,52),(0x28330,33,34),(0x57bb6,33,52),(0x15dbd5,34,50),(0xe589c,34,51),(0xebfd0,35,48),(31520,35,53),(0x1d4254,36,44),(0x1770ab,36,49),(0x83a02,36,50),(0x31728,36,53),(23565,39,50),(0xc6db6,43,43),(0x8d759,43,44),(0x32477,43,49),(0x12ee68,44,46),(60121,44,47),(0x165455,44,52),(4928,45,52),(0x70026,45,53),(0x8c343,46,49),(0x8759b,46,51),(0xbdb4e,47,49),(11619,48,52),(29614,50,50),(0x3fac0,50,51),(0x25101,50,53),(0xc2acf,51,53),(0x5d026,52,52),(0xc9013,52,53),(0x11e228,53,53),(0x103f5f,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(703,![5,40,9,8,23,8,20,-34,-7,-1,-13,-28,20]),(598,![6,-20,-28,-17,-6,40,38,1,-11,-17,25,-28,-16]),(58766,![1,1,2,2,-2,1,-2,2,-1,-4,1,-2,3]),(326,![9,21,24,-40,-31,-20,20,9,13,12,11,-7,-2])]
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
theorem conclusion : AffineWireTree.Solves t9435 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9435

namespace W113Vega13.C00.N9439
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9439
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9439.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,32538,0x110101020011,[.raw 2 0x35ddff5 10 0x1380201040134020204]⟩,⟨2,0x29c3b,0x110101020001,[.raw 2 0x35ddffd 10 0x1380201340202020106]⟩,⟨2,0x2b1dd,0x11021000011,[.raw 2 0x3d7dff5 12 0x1350201340224020b020208]⟩,⟨2,35888,0x1001010121110,[.raw 2 0x1f77757 10 0x1340202020106013802]⟩,⟨2,0x26ed6,0x1001010121000,[.raw 2 0x1f7777f 10 0x1340201380202020106]⟩,⟨2,28994,0x110101002111,[.raw 2 0x35ddfd5 8 0x133020204013402]⟩,⟨2,9789,0x110201010001,[.raw 2 0x35fddfd 10 0x138020137020c020106]⟩,⟨2,19524,0x110021000111,[.raw 2 0x35fdfd5 25 0x12e020a3741342d330530052c02291424021d281802137815]⟩,⟨2,0x200bf,0x110020001101,[.raw 2 0x35fff5d 28 0x136021e301e2f0527782402210c20321d64193e180e10320101d717]⟩,⟨2,0x19713,0x21011000011,[.raw 2 0x3f75ff5 10 0x1350201300222020206]⟩,⟨2,84900,0x1120100111100,[.raw 2 0x17df55f 10 0x1300222020206013502]⟩,⟨2,45775,0x1120101011000,[.raw 2 0x17ddd7f 10 0x1300201350222020206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9439.length) := [(3246,0,0),(6279,0,1),(6026,0,2),(6500,0,3),(6758,0,4),(6173,0,5),(5753,0,6),(6547,0,7),(6003,0,8),(6823,0,9),(5558,0,10),(6235,0,11),(6312,0,12),(0x3cc68f,0,35),(3469,1,1),(7404,1,2),(5652,1,3),(5172,1,4),(6482,1,5),(6439,1,6),(6326,1,7),(6570,1,8),(5959,1,9),(6729,1,10),(6405,1,11),(5256,1,12),(0xc44fb,1,17),(0x5c587,1,54),(4151,2,2),(6451,2,3),(5815,2,4),(6485,2,5),(5049,2,6),(6937,2,7),(6711,2,8),(6003,2,9),(5338,2,10),(6394,2,11),(5007,2,12),(0x19bfa5,2,19),(0x15d65e,2,35),(46339,2,39),(0xd3cd4,2,48),(0x1908dc,2,51),(3208,3,3),(6937,3,4),(5931,3,5),(5971,3,6),(5746,3,7),(6209,3,8),(5883,3,9),(6623,3,10),(7360,3,11),(6225,3,12),(3863,4,4),(5749,4,5),(6072,4,6),(5594,4,7),(5790,4,8),(5373,4,9),(6623,4,10),(7433,4,11),(7597,4,12),(3342,5,5),(6983,5,6),(6029,5,7),(6403,5,8),(5616,5,9),(6874,5,10),(6157,5,11),(6524,5,12),(3817,6,6),(6109,6,7),(6612,6,8),(6257,6,9),(6464,6,10),(4852,6,11),(6978,6,12),(3104,7,7),(6252,7,8),(6688,7,9),(6747,7,10),(7025,7,11),(5061,7,12),(3345,8,8),(5658,8,9),(6644,8,10),(6001,8,11),(6206,8,12),(3666,9,9),(6900,9,10),(6526,9,11),(6004,9,12),(2586,10,10),(4650,10,11),(6732,10,12),(2948,11,11),(6994,11,12),(0x494d7,11,34),(0x1cb64,11,55),(3507,12,12),(0x53a19,12,29),(0x50471,12,32),(56563,12,34),(0x169190,12,35),(0x161fbf,12,52),(0x1e15a,14,51),(0x7887d,17,34),(76518,17,35),(0xbcf51,17,36),(0x209d6,17,47),(33402,17,48),(14932,17,50),(70851,17,52),(84052,17,56),(0x4ff29,18,52),(36828,19,22),(0x25575,19,29),(38815,19,32),(0x715ab,19,44),(871,20,54),(84318,25,34),(0x3359d,25,44),(11606,26,39),(0x1ef3c,26,52),(0x13bcb8,29,36),(0x6cb8f,29,51),(20816,29,54),(0xb6c89,32,36),(47043,32,54),(0x77276,33,35),(4293,33,39),(0x926d0,34,35),(0xb1178e,34,36),(29715,34,39),(0x1d176d,34,46),(0x1abaa,34,48),(0x3f6287,34,52),(0x1a1009,34,54),(0xa035e,35,44),(0x172603,35,49),(0x167f26,35,51),(0x21848,35,55),(0xc0f48,35,56),(0x33003b,36,44),(0xd6fab,36,48),(14694,36,52),(11649,39,54),(0x206a2,44,46),(0xe29ee,44,47),(0xc4a0e,44,54),(0x2ccc8,47,51),(0xe2f3f,47,55),(0xac1d2,48,51),(0x9956e,48,54),(0x407e3,48,56),(0x35fb3,50,54),(94977,51,52),(0xb31b3,51,53),(65738,51,56),(0x29e59,52,55),(0x29c6d,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(805,![4,1,-10,-16,14,32,2,-11,-25,40,-25,6,-8]),(1419,![13,-10,22,19,27,-16,-40,3,-12,-6,-16,33,2]),(3050,![8,-5,-13,-4,-11,-15,-10,15,-11,40,-4,-3,-15]),(1372,![12,-14,1,-27,2,1,13,-33,3,2,26,40,-39]),(368,![9,-23,-40,1,30,4,12,-15,-16,7,0,3,31]),(52346,![1,-3,-3,-4,-2,-1,4,0,0,4,2,-2,-2]),(1132,![15,-11,22,-7,-19,-15,8,-9,-9,-30,40,29,7]),(331,![23,33,40,-33,-30,23,-11,10,-18,16,-16,4,-40])]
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
theorem conclusion : AffineWireTree.Solves t9439 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9439

namespace W113Vega13.C00.N9441
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9441
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9441.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x264a1587ddc0,0x110101012000,[.raw 2 0x35dddff 8 0x139020138020004]⟩,⟨2,0x1cb51f1815c0,0x120101011000,[.raw 2 0x37ddd7f 10 0x13902012b0222020206]⟩,⟨2,0x1fc85e64f340,0x11021000011,[.raw 2 0x3d7dff5 12 0x1350201340224020b020208]⟩,⟨2,0x1d9e7df9ae0,0x1001010102111,[.raw 2 0x1f777d5 8 0x138020004013902]⟩,⟨2,0x165bdbb8ef40,0x1001020111000,[.raw 2 0x1f7f57f 21 0x134023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x4b43919fe20,0x120100111100,[.raw 2 0x37df55f 10 0x1390222020206012b02]⟩,⟨2,0x10f6affb380,0x1120100111100,[.raw 2 0x17df55f 10 0x1300222020206013502]⟩,⟨2,0xd58317fe4e0,0x111021000011,[.raw 2 0x357dff5 14 0x1340131012e0601340224020206]⟩,⟨2,0x757c0030980,0x110101002111,[.raw 2 0x35ddfd5 8 0x133020204013402]⟩,⟨2,0x100fff3bb9a0,0x1001010102110,[.raw 2 0x1f777d7 8 0x138020139020004]⟩,⟨2,0x133931d8280,0x21011000011,[.raw 2 0x3f75ff5 10 0x1350201300222020206]⟩,⟨2,0xa2d54d3b500,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b0201390222020206]⟩,⟨2,0x8a3b7785040,0x110020001101,[.raw 2 0x35fff5d 17 0x136020539052f04190218021402130a0d]⟩,⟨2,0x640c0155360,0x1000120111100,[.raw 2 0x1fdf55f 14 0x134022402020601340131012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9441.length) := [(0xfb47cdc1e2e0,0,57),(0x4c8371655900,2,19),(0xd5621a6afca0,2,56),(0xb881beb9d9a0,4,19),(0xc53c34ab96b4,4,56),(0x9e1b94dc980,11,33),(0x7a23660ac40,11,56),(0x314b38fdb9c0,12,18),(0xaf1b2baf3840,12,19),(0x60b12023ed80,12,25),(0x56a2d4f2c60,12,39),(0x10dd3ab455640,12,48),(0x18ef1cb686409,12,54),(0x3f6ff4f7f3ca0,12,56),(0x48ca1ce29e40,14,51),(0x1a520cef9ac,14,54),(0x8f20bbc4c00,14,56),(0x983a9c9982ec,15,36),(0x4a6c6e5e9053,15,54),(0x245fc485dc5a,16,54),(0x1a356e36ba00,17,29),(0x5393f50afdc0,17,34),(0x258ddbc1c580,17,47),(0x9c1654091940,18,34),(0x474197030898,18,36),(0x7a1f2339280,18,48),(0x22c0dc102160,19,24),(0x12131f2ef000,19,26),(0x62a7bb227320,19,29),(0x6c79956d521d,19,54),(0x6dfaaf685200,20,36),(0x2ba2535cb80,21,42),(0x32e6a6fbff80,21,49),(0xbe53bc0ce4b8,22,36),(0x1142841bd69d,22,54),(0x185106a03efc,24,36),(0x42558d6e6c00,24,52),(0x1dcc5a11625c,24,54),(0x619ee352dddc,24,56),(0x5f575e762c0,25,29),(0x66fa01ff64c0,25,34),(0x6e0a68c2d40,25,48),(0x29fb4f414460,25,49),(0x1c6e6a5126c0,26,34),(0xf9a1de6b920,26,52),(0x2b2502656fb0,26,54),(0xa48b1da22a4,28,36),(0x16c95b4d2708c,29,36),(0x372435867000,29,52),(0xba258ac1cbe4,29,54),(0x11fe2c25ec624,29,56),(0x8a2fcd347880,29,57),(0x39c32b011e40,32,35),(0x45371c74a2c8,32,36),(0x1bae3d106a60,32,57),(0x595ba7c6d138,33,36),(0x10c0453d8860,33,57),(0x4a7070ed2e0b8,34,36),(0x1b12d4e0917c5,34,54),(0x3ebad06954780,34,56),(0x1cc3cfcdc3280,35,35),(0x116197039b2a0,35,48),(0x14f31dfdfab40,35,49),(0xb9f6d689cd8a,36,48),(0xc4b8b4a90,42,42),(0x8c5375b8e20,42,49),(0x4f51cc4e32,42,54),(0x1657755705c0,44,54),(0x1d3c813c1330,46,51),(0xb38b45e8290,47,51),(0x2aaac80e0ae0,47,56),(0x2e31b9cfad0,48,48),(0x4bc9c8806aa0,49,53),(0x108f06b3c4b7c,50,56),(0x8c6a6d8d6e1d,54,54),(0x6ca22c1dbe34,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 70
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9441 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9441

namespace W113Vega13.C00.N9442
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9442
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9442.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x5a9c1,0x11021000011,[.raw 2 0x3d7dff5 12 0x1350201340224020b020208]⟩,⟨2,0x3cdc1,0x1001020111000,[.raw 2 0x1f7f57f 21 0x134023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,32385,0x1001010200111,[.raw 2 0x1f77fd5 30 0x1390205365a343c3319310a30052f0229322428233a20041d0219019b19]⟩,⟨2,0x3ea49,0x110101211000,[.raw 2 0x35ddd7f 30 0x5365a343c3319310a30052f0229322428233a20041d0219019b19013902]⟩,⟨2,37646,0x1120100111100,[.raw 2 0x17df55f 10 0x1300222020206013502]⟩,⟨2,52965,0x110020001101,[.raw 2 0x35fff5d 28 0x136021e301e2f0527782402210c20321d64193e180e10320101d717]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9442.length) := [(2256,0,0),(4256,0,1),(3837,0,2),(3911,0,3),(4537,0,4),(4536,0,5),(4675,0,6),(4015,0,7),(3868,0,8),(4422,0,9),(3764,0,10),(3963,0,11),(5200,0,12),(2067,1,1),(4037,1,2),(4113,1,3),(4353,1,4),(4290,1,5),(4301,1,6),(4111,1,7),(4170,1,8),(4330,1,9),(4198,1,10),(4239,1,11),(4144,1,12),(2107,2,2),(4208,2,3),(4203,2,4),(3893,2,5),(4035,2,6),(4203,2,7),(4338,2,8),(4692,2,9),(4614,2,10),(4578,2,11),(3199,2,12),(16616,2,19),(0x256c59,2,36),(0x62f40,2,56),(2110,3,3),(4231,3,4),(3927,3,5),(4059,3,6),(4193,3,7),(4265,3,8),(4665,3,9),(4510,3,10),(4514,3,11),(3429,3,12),(2121,4,4),(4466,4,5),(4303,4,6),(4217,4,7),(4175,4,8),(3808,4,9),(3937,4,10),(3982,4,11),(4884,4,12),(2192,5,5),(4633,5,6),(3962,5,7),(3882,5,8),(4491,5,9),(3972,5,10),(4143,5,11),(4770,5,12),(2260,6,6),(4128,6,7),(4114,6,8),(3839,6,9),(3820,6,10),(3896,6,11),(5039,6,12),(2095,7,7),(4251,7,8),(4542,7,9),(4484,7,10),(4452,7,11),(3570,7,12),(2097,8,8),(4659,8,9),(4454,8,10),(4417,8,11),(3728,8,12),(1428,9,9),(4153,9,10),(3902,9,11),(4563,9,12),(2235,10,10),(4280,10,11),(3744,10,12),(2075,11,11),(4148,11,12),(0x8ced9,11,34),(0xcf80d,11,44),(0x88b95,11,48),(14446,11,55),(2373,12,12),(82734,12,52),(39040,13,48),(0x837bb,14,51),(58103,15,48),(0x52e1d,17,29),(0x1713cf,17,34),(0x1f616,17,35),(0x7def8,17,36),(0x1a505,17,46),(6584,17,47),(57394,17,48),(14212,17,52),(11058,17,54),(0x49b93,19,24),(0x229c6,19,29),(0x22b2f,19,32),(44321,19,33),(0x5dec4,19,34),(0x57216,19,44),(0x41c7d,21,51),(43455,24,54),(0x4f9d9,24,56),(0x1bee2,25,48),(21286,25,51),(0x129fc1,29,35),(0x12323a,29,36),(0xa95ad,29,51),(0x33140,29,52),(0x78365,29,54),(0x52a1a,30,48),(0x53e59,32,35),(0x116951,32,36),(0x87037,32,48),(0x40abd,32,51),(0x58fa3,32,54),(0x30f18,33,35),(0x9fe7a,33,36),(66698,33,48),(0x61271,33,52),(0x86ca1,33,56),(0xdb7722,34,36),(0x19f441,34,46),(0x104c98,34,50),(0x358e5,34,51),(0x41ec72,34,52),(0x2abf98,34,54),(0x2d5463,34,56),(0xe868c,35,44),(64253,35,51),(0x4e8698,36,44),(0x2c172c,36,49),(0x15715c,36,54),(0x1d5dd,36,55),(0xa055f,44,52),(0x1944f,44,56),(0x1154a1,46,49),(21371,46,55),(54683,47,48),(0x1eca0,47,49),(54460,47,51),(71770,47,54),(0x889b9,47,55),(0xe1707,48,48),(0x9ab8a,48,50),(0x3adf0,48,52),(0xfadfe,48,54),(0xe3218,51,53),(69610,52,54),(0xc71ed,54,54),(0x34c75,54,55),(0x1170ad,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(219,![24,-14,-27,-14,14,20,-2,-11,14,-16,0,4,-40]),(0x1ebff,![2,1,1,2,2,-2,-4,0,1,1,-3,3,2]),(1006,![21,8,11,8,-13,2,-6,2,7,-40,7,3,-3]),(1163,![7,1,-13,17,34,4,-40,-2,0,2,-15,7,-3]),(64969,![1,-2,-1,-1,0,-4,0,3,2,2,-2,-2,1]),(440,![28,3,-22,-17,15,20,23,-13,-14,-1,-21,-11,40]),(1687,![3,-4,-18,-17,13,-11,13,-15,-15,40,9,17,-25])]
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
theorem conclusion : AffineWireTree.Solves t9442 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9442

namespace W113Vega13.C00.N9443
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9443
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9443.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1a112,0x110101002111,[.raw 2 0x35ddfd5 8 0x133020204013402]⟩,⟨2,0x4b836,0x11021000011,[.raw 2 0x3d7dff5 25 0x1350205370a360a340a2f14240a22021a0218021304110f15]⟩,⟨2,0x348c0,0x110101020011,[.raw 2 0x35ddff5 19 0x537053214240220061d0219140d0134020204]⟩,⟨2,3914,0x1001010121100,[.raw 2 0x1f7775f 19 0x1340202040537053214240220061d0219140d]⟩,⟨2,35424,0x110021000111,[.raw 2 0x35fdfd5 17 0x12e0223341933053101290a2416183c0d]⟩,⟨2,0x1ea3d,0x1001010121000,[.raw 2 0x1f7777f 25 0x134020537052e0f24052202210120051d011901181e021415]⟩,⟨2,37341,0x21011000011,[.raw 2 0x3f75ff5 10 0x1350201300222020206]⟩,⟨2,94927,0x1120100111100,[.raw 2 0x17df55f 10 0x1300222020206013502]⟩,⟨2,58604,0x110020001101,[.raw 2 0x35fff5d 28 0x136021e301e2f0527782402210c20321d64193e180e10320101d717]⟩,⟨2,12984,0x1120101011000,[.raw 2 0x17ddd7f 10 0x1300201350222020206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9443.length) := [(4488,0,0),(9013,0,1),(7460,0,2),(8092,0,3),(7946,0,4),(7970,0,5),(9617,0,6),(8136,0,7),(7128,0,8),(8365,0,9),(8942,0,10),(8215,0,11),(8815,0,12),(0x38ceb0,0,35),(4396,1,1),(7001,1,2),(7823,1,3),(8007,1,4),(8017,1,5),(9964,1,6),(8169,1,7),(6941,1,8),(8090,1,9),(9377,1,10),(7924,1,11),(9066,1,12),(9123,1,39),(0xdb848,1,54),(3999,2,2),(8418,2,3),(7925,2,4),(9426,2,5),(7655,2,6),(9479,2,7),(8560,2,8),(8949,2,9),(8122,2,10),(7081,2,11),(7798,2,12),(0x8696c,2,19),(0xaa24f,2,35),(70870,2,39),(0x1a4a34,2,51),(0x1bef0e,2,55),(4250,3,3),(7453,3,4),(9421,3,5),(7867,3,6),(9249,3,7),(8029,3,8),(8887,3,9),(8108,3,10),(7185,3,11),(7654,3,12),(3992,4,4),(7009,4,5),(9854,4,6),(8309,4,7),(8864,4,8),(6820,4,9),(9873,4,10),(8422,4,11),(9954,4,12),(3884,5,5),(9211,5,6),(8180,5,7),(9293,5,8),(9212,5,9),(7885,5,10),(8541,5,11),(7766,5,12),(3447,6,6),(7886,6,7),(6518,6,8),(8244,6,9),(7848,6,10),(8688,6,11),(8014,6,12),(3941,7,7),(9355,7,8),(9168,7,9),(7321,7,10),(9026,7,11),(7463,7,12),(4734,8,8),(7970,8,9),(8043,8,10),(7626,8,11),(8120,8,12),(4616,9,9),(7903,9,10),(7330,9,11),(7457,9,12),(4060,10,10),(9516,10,11),(8579,10,12),(3699,11,11),(9346,11,12),(0x11184a,11,34),(4485,12,12),(0x1fe3c9,12,52),(0x2e228,14,51),(8798,16,54),(34522,16,55),(46258,17,17),(81734,17,19),(27631,17,24),(0x1c8ea,17,29),(41481,17,33),(0x178ac0,17,34),(0x70be0,17,36),(0x3134c,17,50),(0x20db7,17,52),(0x27966,17,54),(37732,17,55),(21068,18,32),(68586,19,29),(62963,19,32),(0x9680d,19,44),(8078,19,54),(0x20e64,20,51),(0xa8b52,22,35),(0x2bb6f,22,55),(0x454a6,24,54),(0x3aa56,25,49),(367,26,55),(0x9e8e1,29,35),(0x8af67,29,36),(0x4d89a,29,51),(22456,29,54),(0x2087a0,32,36),(0x2656e,32,49),(0x38437,32,51),(13734,33,39),(15760,33,49),(0x1e672,33,54),(0x7d92f,33,55),(0x8dee0,34,34),(0xa8fa92,34,36),(0x1973d7,34,47),(0x225f21,34,50),(0x2b0169,34,52),(0xbd00f,34,54),(0xe6ed4,34,55),(0xe144d,35,44),(0x313b8,35,49),(0x1feaf0,35,55),(0x505afa,36,44),(0x55d96,36,52),(0x1c6561,36,55),(4218,39,51),(0x9610d,44,47),(0x75141,44,54),(0x131685,46,49),(0x36d2c,48,54),(0x1e093,49,53),(0xf748a,50,54),(3124,51,52),(0x1933f8,51,53),(0xfe679,51,55),(0xc53f6,52,54),(23780,54,55),(0x45ff5,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(104,![4,-40,-10,-18,-13,10,19,4,6,-8,23,-21,13]),(879,![6,-22,4,-33,25,-10,-40,15,10,8,-8,17,14]),(16830,![1,1,0,1,-3,-4,1,3,-2,3,-1,-1,4]),(828,![6,-5,-40,1,18,24,-5,3,-32,31,-10,-15,-15]),(166,![30,38,-38,-32,36,-27,25,-27,-37,-38,32,22,40]),(519,![16,23,17,8,36,6,-40,-23,1,9,-30,31,-18]),(98977,![0,2,4,-3,-2,3,2,-1,0,-2,1,0,-2]),(404,![23,19,-13,12,-19,12,17,-1,-40,34,-9,-10,-18]),(128,![5,2,-17,-27,15,34,-40,26,-28,-20,7,-27,4])]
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
theorem conclusion : AffineWireTree.Solves t9443 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9443

namespace W113Vega13.C00.N9447
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9447
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9447.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x99bf5c380f01ed1114a,0x1021010000111,[.raw 2 0x1f77fd5 24 0x13902193719357d347d3319300429012832226e2002ac13]⟩,⟨2,0x5679004fa112632f528,0x110101002111,[.raw 2 0x35ddfd5 8 0x133020204013402]⟩,⟨2,0x24e71d9352cf18ad852,0x112101000111,[.raw 2 0x35ddfd5 8 0x131020204013402]⟩,⟨2,0x2cca2cb5bb6dd5aa5f6,0x11021000011,[.raw 2 0x3d7dff5 12 0x1350201340224020b020208]⟩,⟨2,0x2d53ed3dd78f2e32a1c,0x21011000011,[.raw 2 0x3f75ff5 10 0x1350201300222020206]⟩,⟨2,0xabf2f2b44ebdc76266,0x1011010000121,[.raw 2 0x1d77fdd 21 0x13902053814370a3414330220041a021802111911]⟩,⟨2,0x96b5a11ce1611b20640,0x1001020111000,[.raw 2 0x1f7f57f 21 0x134023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x5abe2f99d3b7dfba50,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0xbb31e105dcdda30374,0x112101000011,[.raw 2 0x35ddff5 8 0x131020134020204]⟩,⟨2,0x18f71c1dd25a9fbf862,0x1120100111100,[.raw 2 0x17df55f 10 0x1300222020206013502]⟩,⟨2,0x6fd79c1d75042f0474,0x110101002011,[.raw 2 0x35ddff5 8 0x133020134020204]⟩,⟨2,0x748f1239eaac69ef3c,0x110101001021,[.raw 2 0x35ddf7d 12 0x13302013901370134020208]⟩,⟨2,0x2901c447f20a98f4c46,0x120101111000,[.raw 2 0x37dd57f 24 0x193719357d347d3319300429012832226e2002ac13013902]⟩,⟨2,0x7818fadbce95da7a8e,0x1100120111100,[.raw 2 0x17df55f 12 0x1340224020b020208013502]⟩,⟨2,0x605591788d9e3ce5abc,0x110010001121,[.raw 2 0x35f7f5d 6 0x13202013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9447.length) := [(0x44e55d9cec0b47c75192,0,48),(0x424ba5dc195b31b896a,2,39),(0x1ca118c3d2d91dfc428,2,48),(0x2c3450c88bcafde4f48,12,17),(0x4533a91a575f462a434,12,26),(0x12863de248564ead3ea,14,54),(0xfec4bf6afcfe8f4f9e2,14,57),(0x1562173bbfaf132999a,16,50),(0xe7e051e5a792d57589a,16,57),(0x53d3304ea70c973274,17,17),(0x9012f55573dd3e35930,17,55),(0x1e25e432933e246fb5a8,17,56),(0x25ce42d54eafefaa04e8,17,57),(0x3be12df41db4317bfe0,18,18),(0x7fa55f4db7434e0270e,18,49),(0xa5ea113436de076d492,18,51),(0x15c365e3754f3d9e47aa,18,52),(0x3a41a8aa228ebce7df6,18,54),(0x5b714a3827b3bece1ba,18,55),(0x2f991569cbae6a250b0,19,19),(0x63aef12745a768bcb44,19,57),(0x99f9aa5f77dfb1d22d4,20,36),(0x1cb3cb9e4f6c398940e8,21,36),(0x1af4d55e18be430a070,21,55),(0x1470136debb4b7fd1bc,22,36),(0x1c10dadaf076fc1cbb0,22,48),(0x12b9d29ffbc91a0640be,22,50),(0x4fdc550c725943c417a,22,56),(0x51bdda497c9c4c0abc0,23,49),(0x1c5070362119df61f12,23,51),(0xb670d88336be8490216,24,52),(0x33c1134bfc6a3670d00,24,56),(0xb385b49b2d8ad066f78,25,34),(0x27139b07080820f710b8,25,35),(0x19c34c0cf101048bd93c,25,57),(0x1caa63ea107a531da5f4,26,34),(0x124209f112027e75059e,26,48),(0x2707e22ef73a927108,26,52),(0x1045dfbe8bec3ddcd4cc,26,55),(0x75ba4147e9471ca1058,26,57),(0x76b82d3890990ae6ad2,27,55),(0x8f85e9ff969400e72a,28,53),(0xa2be25e01c053bf94,29,42),(0x409ad91a8afa3e69e6e,29,53),(0xb1663cf9b728e2d71e8,31,34),(0x2950412104809f86404,32,32),(0x1dee4737070b4621e64c,32,34),(0x17382a2af3b25808b39c,32,35),(0x30367f42763e14d6bd0c,32,36),(0xb631006adadbb39d0dc,32,51),(0x11886250ee13605075f4,32,52),(0xbe84b532a7118ea92f0,32,55),(0x8c9de5c9f3fa52b8c16,32,56),(0xfd3bf66b666f7dda734,33,34),(0x17577a948f3b0ca7b56c,33,35),(0x1654f3c680043a322f74,33,48),(0x1313bbd2c62082ff398,33,51),(0xb1e11c44be1f194bb46,33,55),(0xfea72dbace8b474a1c,34,40),(0x2bb3ce3863b34e518b0,34,46),(0x5a9f6fd1f6b852d140,35,40),(0x100018f812e1486e530,35,41),(0x3be9e06e09717f68576,36,39),(0x36bb0119cc96463613e,36,40),(0x82af8dab81c99f783b0,36,48),(0x759aeaf0f6ab0c416f,39,57),(0x1cae55042f6ac1e86d,40,53),(0x1d135ccb378408a238e,42,49),(0x5a65bcc18fcc10a741,42,53),(0x18554b004a54feb323,42,55),(0x10abbfbb2ae773b817d2,44,46),(0xc571b0c15e9b1f8f87d,45,52),(0x6c351dd935eb3eb23458,46,51),(0xd40841b9e3e3252bbb4,46,54),(0xc34277b639ecd3b0274,50,50),(0x8d6985143978a433cb6,50,52),(0x2756222d1c00d0269f53,53,53)]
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
theorem conclusion : AffineWireTree.Solves t9447 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9447

namespace W113Vega13.C00.N9448
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9448.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x3dab1f8,0x11012000111,[.raw 2 0x3d77fd5 10 0x1350202040139020c04]⟩,⟨2,0x96a2411,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12b0222020206013902]⟩,⟨2,0x6d6748,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020139020204]⟩,⟨2,0x3e79cb0,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013902]⟩,⟨2,0xe8f8644,0x1001020111000,[.raw 2 0x1f7f57f 21 0x134023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x1dce535,0x1011010002111,[.raw 2 0x1d77fd5 8 0x12c020204013902]⟩,⟨2,0xa07d9d7,0x110101002111,[.raw 2 0x35ddfd5 8 0x133020204013402]⟩,⟨2,0x15f639b,0x1120101011000,[.raw 2 0x17ddd7f 10 0x1300201350222020206]⟩,⟨2,0x3259d3,0x1001010112000,[.raw 2 0x1f775ff 8 0x134020133020204]⟩,⟨2,0x5d67506,0x1120100111100,[.raw 2 0x17df55f 10 0x1300222020206013502]⟩,⟨2,0x18e1f8,0x100102111000,[.raw 2 0x37df57f 8 0x13902012b020204]⟩,⟨2,0x3b46dc4,0x100102111100,[.raw 2 0x37df55f 8 0x139020204012b02]⟩,⟨2,0x196098,0x1002010111000,[.raw 2 0x1ff757f 8 0x134020131020204]⟩,⟨2,0xb778f1,0x110010001121,[.raw 2 0x35f7f5d 6 0x13202013602]⟩,⟨2,0x3864ef5,0x112101000111,[.raw 2 0x35ddfd5 8 0x131020204013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9448.length) := [(0x231da,0,0),(0x465f7,0,1),(0x461f1,0,2),(0x463a2,0,3),(0x45f83,0,4),(0x4616d,0,5),(0x45bef,0,6),(0x46304,0,7),(0x45dee,0,8),(0x46780,0,9),(0x465a2,0,10),(0x45fb9,0,11),(0x1817e968,0,12),(0x7aed7001,0,44),(0x3d4d50a8,0,49),(0x7b3181bd,0,51),(0x52a6baa9,0,56),(0x23280,1,1),(0x461bf,1,2),(0x46164,1,3),(0x45d8e,1,4),(0x461e1,1,5),(0x45f16,1,6),(0x46420,1,7),(0x45d73,1,8),(0x4656b,1,9),(0x46395,1,10),(0x461e8,1,11),(0x45d00,1,12),(0x9e118312,2,2),(0x460fc,2,3),(0x45ee6,2,4),(0x46205,2,5),(0x46575,2,6),(0x46397,2,7),(0x45fc0,2,8),(0x45dc5,2,9),(0x461d5,2,10),(0x461f1,2,11),(0xcf8de1e0,2,12),(0x4210c9e84,2,34),(0x3f98b0bb,2,44),(0x3ecbfadc,2,49),(0x91beb0fa,2,51),(0x1ec6b03e,2,54),(0x1e22c6dd7,2,56),(0x22f86,3,3),(0x461e3,3,4),(0x4625d,3,5),(0x463de,3,6),(0x461c3,3,7),(0x46228,3,8),(0x46029,3,9),(0x4602e,3,10),(0x462c6,3,11),(0x465f4,3,12),(0x85a03ed2,3,34),(0x232ea,4,4),(0x46150,4,5),(0x46060,4,6),(0x46027,4,7),(0x46812,4,8),(0x4642a,4,9),(0x45e7f,4,10),(0x462e8,4,11),(0x23a8c3cb,4,12),(0x2c6e1e7,4,44),(0x230c0,5,5),(0x46171,5,6),(0x4621d,5,7),(0x4618c,5,8),(0x4624d,5,9),(0x4623b,5,10),(0x461ad,5,11),(0x460c0,5,12),(0x2330f,6,6),(0x4636f,6,7),(0x462dd,6,8),(0x45b17,6,9),(0x4620b,6,10),(0x46038,6,11),(0x463b1,6,12),(0x230d1,7,7),(0x45e4f,7,8),(0x45fba,7,9),(0x4636a,7,10),(0x461a2,7,11),(0x461d5,7,12),(0x233fa,8,8),(0x46077,8,9),(0x45e67,8,10),(0x46255,8,11),(0x46694,8,12),(0x2351a,9,9),(0x46287,9,10),(0x461f7,9,11),(0x45ea1,9,12),(0x230fe,10,10),(0x462db,10,11),(0x4610e,10,12),(0x4a28020e,10,50),(0x22fd8,11,11),(0x4611a,11,12),(0xc7c10911,12,12),(0x7f37039e,12,26),(0x1cd6f8ec,12,29),(0x4c196891,12,50),(0x279aff23,14,36),(0x6b75256,14,53),(0xc79799f,14,54),(0x587ec8,17,29),(0x416475,17,36),(0x148ef00,17,55),(0x6d51ddb,18,29),(0x5942629a,22,36),(0x12a1d22,22,56),(0x32c2fb0,24,24),(0xe5cea13,24,56),(0xeb1d5ff,25,49),(0x48e549,26,29),(0x1ff9a58,26,34),(0x2b393b6,26,56),(0x2092d8a8,29,35),(0x1023c435,29,44),(0x22b4240,29,51),(0x66898805,32,36),(0xd923ed,32,51),(0x909c0ac,32,55),(0x12f8ffbd,33,34),(0x669ac3c,33,35),(0x6ddc7965,34,35),(0x1c13aca7,34,36),(0x1025d50,34,44),(0x570c9820,34,45),(0xe746e86,34,48),(0x60b1edb7,34,52),(0x5205fd61,34,53),(0xbb0adc3,34,56),(0x3bada815,35,35),(0x5410a407,35,36),(0x1e833f0,36,42),(0xd316aa28,36,49),(0x300f8e6f,36,50),(0x310ab05,42,49),(0x4ecde,42,56),(0x208cf8c,43,50),(0x692afab1,44,46),(0x14931b5b,44,50),(0x7448a75,48,50),(0x4191dd2,48,52),(0x16cf8dd9,48,57),(0x15908aa2,49,53),(0x6a671d64,49,56),(0x144a35c0,50,54),(0x35e753f1,50,56),(0x138257bc,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x9c62e,![7,-36,-9,-3,-40,-4,5,37,20,17,-30,28,-18]),(0x34c91e2,![1,-3,-4,1,2,1,0,1,-2,-2,1,-1,-1]),(0x61f93,![39,6,-13,-33,2,9,17,-7,-8,-6,-17,18,40]),(0x13a0ba,![5,0,3,23,8,-9,24,-32,-14,1,-6,40,-23]),(0x116bc4,![2,-11,-30,-1,40,-1,-30,-22,32,38,-15,4,1]),(0x11778c,![40,34,-7,-8,-18,2,-29,6,-34,37,17,-1,-32])]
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
theorem conclusion : AffineWireTree.Solves t9448 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9448

namespace W113Vega13.C00.N9450
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9450
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9450.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x42ff8f739c1c46cdb08,0x21011000011,[.raw 2 0x3f75ff5 10 0x1350201300222020206]⟩,⟨2,0xcf7d69ecab2a79115e8,0x11021000011,[.raw 2 0x3d7dff5 12 0x1350201340224020b020208]⟩,⟨2,0x12460c16505164ab4160,0x1021010000111,[.raw 2 0x1f77fd5 24 0x13902193719357d347d3319300429012832226e2002ac13]⟩,⟨2,0x183d3e3506c05f20a854,0x1001020111000,[.raw 2 0x1f7f57f 21 0x134023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x2d62d4a4a5182f1c214,0x1002010111000,[.raw 2 0x1ff757f 8 0x134020131020204]⟩,⟨2,0x6a3a015e303866eab4,0x1001010112000,[.raw 2 0x1f775ff 8 0x134020133020204]⟩,⟨2,0x5f12718d08acfc61850,0x110101002111,[.raw 2 0x35ddfd5 8 0x133020204013402]⟩,⟨2,0x2bfa7eb7cc59c4b708,0x110021000111,[.raw 2 0x35fdfd5 17 0x12e0223341933053101290a2416183c0d]⟩,⟨2,0x1386e607c2cdf2cd069c,0x110010001121,[.raw 2 0x35f7f5d 6 0x13202013602]⟩,⟨2,0x4ba99b16c0d4331fe38,0x112101000111,[.raw 2 0x35ddfd5 8 0x131020204013402]⟩,⟨2,0x5d8de481ea2bdc20c38,0x1120100111100,[.raw 2 0x17df55f 10 0x1300222020206013502]⟩,⟨2,0x9706388a702a5509ac8,0x120101111000,[.raw 2 0x37dd57f 24 0x193719357d347d3319300429012832226e2002ac13013902]⟩,⟨2,0x4969a12d662dabb5274,0x1011010000121,[.raw 2 0x1d77fdd 8 0x139020137020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9450.length) := [(0xb99be9c6cdaba5016ec,2,39),(0x2efd7698886b54367a8,12,14),(0x10d26f985bd9658f1cd8,12,19),(0x18096369a556fcf5fb68,12,48),(0x21c8365bb7f1b98cfbc0,13,35),(0x78e7b4d9a692109c224,13,56),(0x9acff4032229209f548,14,17),(0x1b3deaac0cd6a648058,14,19),(0x2c19e5e7bd17fbd96aa0,14,57),(0x31d8dae20f72b52e690,15,35),(0x59f04d1cc654a3d5288,15,51),(0x1027b4a313ecf0d0d3d0,16,50),(0x196eca9b73bf45f54a18,16,57),(0x3a75d463e291884685e,17,50),(0x3b2bec75a8a807c59650,17,55),(0x5daa9124564e88fc48e8,17,57),(0xd315ffd3ac8981701c4,18,49),(0xfa7b9c92cc8f2ba5794,18,51),(0x1020fa9fd0d3eb557ffc,18,52),(0x29858380ff65a89081c8,20,36),(0x38ac5cd19b85ec9fc42,20,50),(0x2402d8cee1ed44a5a4b0,21,36),(0x14c84654eb7d00ab5244,21,55),(0xb76882a5f7b9b262b40,21,57),(0x52a6765a7a5a1b471af8,22,36),(0x161759c3015aa11c6b04,22,50),(0xb957db88f52cd760fc,24,39),(0xd12b8d8dfd47914a5e4,24,52),(0x48ba20a2ebaba009abc,24,55),(0x885175a378a43fd5ad0,25,34),(0x32b79704a0a49b88f570,25,35),(0x9bebb7d218a63dd5d3c,25,56),(0x21f1b6775ed80b3a2a54,25,57),(0x5ac83a9d9878b20d40f8,26,34),(0x2ed7f18fe7b90f884cac,26,48),(0x409eb75a8f571a6793f4,26,52),(0x2cb9ea31f641df11f23c,26,55),(0x1f64f8cec8b8f6b871a8,26,57),(0x88fa421f768207d2bc4,28,52),(0x771f7f0d4dfb6074258,28,55),(0x22b7a2b9e57badc28040,29,55),(0xa7e472a3747131220b0,31,34),(0xe380744522321789608,32,32),(0x6d11bde899c2b41d1498,32,35),(0xa01409d33aa69c963700,32,36),(0xfcf1b17f7010c983bc0,32,44),(0x1e4395374e5f04bcba94,32,50),(0x268326e4a1e1d3745ee4,32,52),(0x165329051da8a62bef4,32,53),(0x176332e24de230093f90,32,55),(0x5fdfce64f914f25cc60,33,34),(0x1c16c1435525f652ceb8,33,35),(0x21f5b0ec4c849ab19908,33,48),(0x5f58e54c2be62c20b3e,33,50),(0x1ce7179a944f589d4260,33,55),(0x78a770f87ffdef87e00,33,57),(0x6cb07a5ed92f32df44,35,41),(0x7e5c4d7f322bfdd5dd8,35,48),(0x41adc6188f6d6c38f84,36,39),(0x27690feef63a547dc54,36,40),(0x5fbe702cd77a33eb534,36,41),(0x6a339691cbc21d351c,38,55),(0x173cc7675bb0a4ea320,39,46),(0x8d16c20ba79ab62bf6,39,57),(0x25d77b121f6e7b1912,40,51),(0xbe98cb487cc567203c,40,56),(0x4b9c3fd21bb76653e5e,41,56),(0x2c99d31d2a570b228f6,42,49),(0x3669b0c59cde01b7b64,42,53),(0x387327831fd4a11116c,42,55),(0x5ca17d8bf1a2491df666,44,46),(0x4df9815c3b7fcffc61ba,45,51),(0x9cbc0db155947d104c24,46,51),(0x416a109f195242aaff38,46,54),(0x3e0d9c3ee191bf9ace6,48,48),(0x16d41d3ae931e8b291ca,50,50),(0x1dfe74d566a7661fec7d,50,51),(0x15a656fcf93ebf002399,50,56),(0x6d88f71f1023c0d5a006,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t9450 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9450

namespace W113Vega13.C00.N9451
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9451
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9451.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x24856,0x110101002111,[.raw 2 0x35ddfd5 8 0x133020204013402]⟩,⟨2,0x437e8,0x1001020111000,[.raw 2 0x1f7f57f 21 0x134023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,16703,0x1001010112000,[.raw 2 0x1f775ff 8 0x134020133020204]⟩,⟨2,23456,0x1100120111100,[.raw 2 0x17df55f 12 0x1340224020b020208013502]⟩,⟨2,56922,0x1120100111100,[.raw 2 0x17df55f 10 0x1300222020206013502]⟩,⟨2,6435,0x112101000111,[.raw 2 0x35ddfd5 8 0x131020204013402]⟩,⟨2,0x195f6,0x11012000011,[.raw 2 0x3d77ff5 10 0x135020139020c020206]⟩,⟨2,92493,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020139020204]⟩,⟨2,81113,0x100102111000,[.raw 2 0x37df57f 8 0x13902012b020204]⟩,⟨2,30323,0x100102111100,[.raw 2 0x37df55f 8 0x139020204012b02]⟩,⟨2,8012,0x1100102111000,[.raw 2 0x17df57f 10 0x139020c040135020204]⟩,⟨2,17293,0x110010001121,[.raw 2 0x35f7f5d 6 0x13202013602]⟩,⟨2,35674,0x1120101011000,[.raw 2 0x17ddd7f 10 0x1300201350222020206]⟩,⟨2,0x18ce5,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12b0222020206013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9451.length) := [(10644,0,0),(20428,0,1),(18860,0,2),(19151,0,3),(20600,0,4),(20280,0,5),(20368,0,6),(20052,0,7),(19781,0,8),(20872,0,9),(19704,0,10),(20185,0,11),(21306,0,12),(0x17dc9b,0,44),(0x990f7,0,49),(10256,1,1),(20850,1,2),(19973,1,3),(19912,1,4),(20334,1,5),(20418,1,6),(20098,1,7),(20151,1,8),(20130,1,9),(20028,1,10),(20373,1,11),(0xbe320,1,12),(10378,2,2),(18123,2,3),(19832,2,4),(20830,2,5),(20758,2,6),(21380,2,7),(19799,2,8),(20774,2,9),(20258,2,10),(18815,2,11),(0x67228e,2,12),(0x238756,2,34),(0x7ec22,2,44),(0x158416,2,51),(0x1b3c3f,2,55),(10011,3,3),(21549,3,4),(19961,3,5),(19815,3,6),(20619,3,7),(19489,3,8),(21112,3,9),(20343,3,10),(19722,3,11),(20421,3,12),(10501,4,4),(19673,4,5),(19829,4,6),(19354,4,7),(20014,4,8),(19783,4,9),(20406,4,10),(21343,4,11),(20032,4,12),(10216,5,5),(20125,5,6),(20715,5,7),(20261,5,8),(19749,5,9),(20332,5,10),(19522,5,11),(20867,5,12),(9837,6,6),(21127,6,7),(20191,6,8),(19819,6,9),(20352,6,10),(19416,6,11),(21455,6,12),(0xadfda,6,34),(9709,7,7),(20805,7,8),(19766,7,9),(20200,7,10),(20543,7,11),(18476,7,12),(10232,8,8),(20801,8,9),(20089,8,10),(19520,8,11),(20005,8,12),(10082,9,9),(19928,9,10),(21221,9,11),(19658,9,12),(10219,10,10),(19973,10,11),(19824,10,12),(10395,11,11),(21411,11,12),(9804,12,12),(0x21206,12,26),(0xec8a1,12,54),(0x69c93,12,55),(17131,13,44),(0x10da95,14,36),(0x1a9f0,14,44),(0x191e7,14,53),(51166,16,50),(47928,17,55),(0x3d952,20,50),(0x2ebb9,22,34),(96222,22,36),(0x1057cf,24,34),(0x3ec44,24,48),(0x20b36,25,44),(0x2bc4b,25,49),(0xbb4f9,26,34),(3100,26,44),(0x43740,29,35),(8227,29,39),(56525,29,44),(0x1fd8e,29,51),(0x1e5b6,29,56),(0x89e8f,32,34),(0xb4b62,32,36),(0x79730,32,55),(50728,33,34),(0x229bdc,34,36),(0x2126e,34,43),(0x5b5e8,34,44),(0x11e8b3,34,45),(0x150a2a,34,53),(0x644e4,34,56),(0x24e8bd,35,36),(0x9f798,35,49),(0x19b173,35,50),(96579,35,55),(40790,36,39),(8267,36,42),(0x272842,36,44),(0x5e0fb,36,49),(7827,36,50),(0x20811d,36,51),(0x6b472,36,53),(10454,42,49),(11781,42,53),(4931,42,55),(0x1625d2,44,46),(0x159cd2,46,49),(0x600b7,46,51),(0xb0164,48,50),(0x7406b,48,52),(0x12895b,48,56),(0x4d1ef,51,55),(0x1d199,52,56),(0xee111,55,56),(0x243c1,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(28256,![1,-3,-1,-1,-4,-1,0,4,3,2,-3,1,-2]),(28698,![1,-4,-4,1,0,2,1,1,0,-4,2,-3,-1]),(366,![40,2,-6,-16,-7,8,8,-12,-1,-3,-11,8,26]),(671,![8,-12,-40,27,30,-23,-21,-15,-4,14,-2,37,-2]),(881,![18,-8,40,36,-17,5,14,-35,16,-31,3,32,-35]),(176,![11,-3,21,26,-10,-21,-40,26,10,-21,10,-4,36]),(1423,![1,6,-3,-26,-28,-8,-6,20,28,40,-18,-4,-17]),(23828,![4,2,0,-3,-2,1,1,0,0,-2,1,-2,1]),(1206,![18,22,-40,-7,24,-4,-3,-4,-28,30,-21,0,32]),(891,![4,-21,-40,20,1,3,-6,8,12,-6,5,-38,-13]),(696,![1,-1,-1,0,1,2,2,-3,-1,1,-1,1,-4])]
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
theorem conclusion : AffineWireTree.Solves t9451 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9451

namespace W113Vega13.C00.N9453
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9453
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9453.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2b2faac696e5c586c,0x1002010111000,[.raw 2 0x1ff757f 8 0x134020131020204]⟩,⟨2,0x868d8337659e004cb8,0x1001020111000,[.raw 2 0x1f7f57f 21 0x134023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x2166d5e738790d9e34,0x1001010112000,[.raw 2 0x1f775ff 8 0x134020133020204]⟩,⟨2,0xbfcdc9bccc2b2c738,0x11021000011,[.raw 2 0x3d7dff5 12 0x1350201340224020b020208]⟩,⟨2,0x23cc0884256eeefc20,0x21011000011,[.raw 2 0x3f75ff5 10 0x1350201300222020206]⟩,⟨2,0x2977198764c52dc2b4,0x110121000011,[.raw 2 0x35ddff5 12 0x1350224020b060134020204]⟩,⟨2,0x4f249ea1dab5e52f60,0x110010001121,[.raw 2 0x35f7f5d 6 0x13202013602]⟩,⟨2,0x466918f7ccc97d6ea,0x112101000111,[.raw 2 0x35ddfd5 8 0x131020204013402]⟩,⟨2,0x45fa0631248138b702,0x110101002011,[.raw 2 0x35ddff5 8 0x133020134020204]⟩,⟨2,0x10eca9101d929fd922,0x1100120111100,[.raw 2 0x17df55f 12 0x1340224020b020208013502]⟩,⟨2,0x8f173aa3cbfa24e2e4,0x1021010000011,[.raw 2 0x1f77ff5 22 0x13802012a012901280127012614214620141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9453.length) := [(0x312c5ef281e54487a,2,39),(0x2acb240f26fbe12f602,2,47),(0xabfc9be1222408cc3c,11,17),(0x15fa9cc6858eee602e0,11,26),(0x46028341ea2113e250,13,34),(0x2aef75234b7b59fa8c,13,54),(0xc24b1a651f621a4fbe,13,56),(0x11a3b564046b8a01e8,14,17),(0xd51d70a87045de3412,14,56),(0x5d59df0820a112484,15,34),(0xf06029509f8e5113c,16,36),(0x23c57cef85fffbf954,17,19),(0x8bc6b911db6e83e40,17,29),(0x108fcf8c40ea897541c,17,46),(0x97700184fc5c21fcfa,17,47),(0x94b5b4e9f647cb2538,17,56),(0xe0600babcd077fcdc,18,19),(0x8749be05806e26baa,18,48),(0x1f726caa2744efcc16,18,56),(0x493a69cc83b1187d88,19,19),(0x6972d48915280f7770,19,55),(0x7e35f83434a1f5c6dc,19,56),(0x28766de3b6cffc45d8,20,36),(0x14fad56e9a026e2874,21,36),(0x1494a9b943c36b658f0,22,36),(0xbc35d9d1ee3e56aebc,22,46),(0x168213f854ca8df7c,22,47),(0xaff6861cc1c3da1b7c,22,50),(0x3f55360e7b796c33c4,22,52),(0xde96fddb92be1a488,24,29),(0x39e2171619d4d9b48,24,47),(0x20d117d14ef4998aea,24,52),(0x16b43e3170135bd7a0,24,54),(0xb5226f5a4e5e242b6c,24,56),(0x51012eac6667804e70,25,32),(0x71042ced74e9d206fc,25,35),(0x13ce039187ed024f40,25,49),(0x26c1a25ad8c798a9a6,25,54),(0x7160cbc7647d9a4916,25,56),(0x51ac7a94f0bbafc64,26,29),(0x1cc763c9dd9d7da2738,26,35),(0x873731bebbdd466f2a,26,48),(0xccdb136e36009b6e4,26,50),(0x1ba83e86a41e1dd88c,26,52),(0x5d4b9820bc62c05a46,26,54),(0x1087aed0c8542010e4c,26,56),(0x2798f48b7240421ba,27,54),(0x28e233bf69b05c3dd0,28,35),(0x15fa0331200d075866,28,52),(0x1b6f3280b1b9b1cc10,29,29),(0x1768e36fb8019f5320,29,32),(0xaee2b290f2ae68d64,29,54),(0x4d8344b5b18f31534c,30,34),(0x3360b562b2c6956418,30,35),(0x3338affe610e002b94,32,32),(0x1297f79ed96643ba7c,32,34),(0x7fb398e1c05f25f594,32,35),(0x10a059039f5336df15c,32,36),(0x56bd9eb9790f7c5bf6,32,50),(0xa56347ca8a172dcfbe,32,52),(0x2f566aefdff12fc03d8,33,35),(0x233edb28d3c24185a60,33,36),(0x4a784eb0269c8693c0,33,48),(0x1846dac07f06876714,34,38),(0x27d1659fc37138652a,35,41),(0x318f4e8d96de608362,36,39),(0x32bc7bbc70e14e06bc,36,40),(0xa24e85c6c1e26cc18,36,42),(0x562ac2df61cfcc2c76,36,51),(0x418d8a85e83848c33,39,56),(0x4eddee539819ab626,40,51),(0xa41bc2e1f236494eb,41,51),(0xd3273a80e4df9f41,42,42),(0x22ec62a091712723cd,42,53),(0x5f94108c79d31b7c65c,46,51),(0x1601b7d65b030c92067,48,51),(0x8e67ab8b92e647c68c,48,56),(0xd0b9abf27a62f97918,51,51),(0x1ca08d77e04d1054178,52,55),(0x10137eb9530aaf5bea1,53,53)]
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
theorem conclusion : AffineWireTree.Solves t9453 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9453

namespace W113Vega13.C00.N9455
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9455
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9455.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1e54f,0x11012000011,[.raw 2 0x3d77ff5 8 0x135020138020c04]⟩,⟨2,0x1a244,0x110101002111,[.raw 2 0x35ddfd5 10 0x1390138013306013402]⟩,⟨2,42235,0x21011000011,[.raw 2 0x3f75ff5 12 0x13502013901380130022208]⟩,⟨2,0x273cf,0x1001020111000,[.raw 2 0x1f7f57f 21 0x134023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,94748,0x1001010112000,[.raw 2 0x1f775ff 10 0x1340201390138013306]⟩,⟨2,69,0x1002010111000,[.raw 2 0x1ff757f 10 0x1340201390138013106]⟩,⟨2,0x224fb,0x110010001121,[.raw 2 0x35f7f5d 6 0x13202013602]⟩,⟨2,0x335a6,0x1011012000011,[.raw 2 0x1d77ff5 6 0x12b02013802]⟩,⟨2,65362,0x1100120111100,[.raw 2 0x17df55f 14 0x139013801340224020b0a013502]⟩,⟨2,37591,0x1100102111100,[.raw 2 0x17df55f 8 0x138020c04013502]⟩,⟨2,17079,0x100102111100,[.raw 2 0x37df55f 6 0x13802012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9455.length) := [(674,0,0),(655,0,1),(294,0,2),(906,0,3),(981,0,4),(793,0,5),(883,0,6),(1075,0,7),(1143,0,8),(1090,0,9),(939,0,10),(1114,0,11),(846,0,12),(0x18ef6e,0,54),(597,1,1),(1407,1,2),(1109,1,3),(866,1,4),(1000,1,5),(982,1,6),(986,1,7),(902,1,8),(941,1,9),(994,1,10),(975,1,11),(711,1,12),(1001,2,2),(1014,2,3),(728,2,4),(1239,2,5),(1178,2,6),(910,2,7),(717,2,8),(746,2,9),(1137,2,10),(743,2,11),(1230,2,12),(516,3,3),(1176,3,4),(909,3,5),(866,3,6),(474,3,7),(1417,3,8),(1408,3,9),(767,3,10),(1385,3,11),(664,3,12),(408,4,4),(801,4,5),(883,4,6),(1047,4,7),(1354,4,8),(1218,4,9),(778,4,10),(1393,4,11),(242,4,12),(0x1c5dca,4,34),(0x23305f,4,51),(574,5,5),(1110,5,6),(1170,5,7),(690,5,8),(684,5,9),(1137,5,10),(647,5,11),(1450,5,12),(546,6,6),(1177,6,7),(645,6,8),(693,6,9),(1106,6,10),(623,6,11),(1420,6,12),(288,7,7),(1152,7,8),(1150,7,9),(950,7,10),(830,7,11),(1890,7,12),(399,8,8),(838,8,9),(1002,8,10),(1119,8,11),(169,8,12),(415,9,9),(1076,9,10),(1157,9,11),(183,9,12),(432,10,10),(835,10,11),(1307,10,12),(673,11,11),(29,11,12),(0x7d9e8,11,26),(0x2b0cd4,11,51),(0x10f457,11,54),(0x5eca9,11,57),(1135,12,12),(90454,14,57),(0x24ea6,15,34),(0x21e21,16,57),(24329,17,29),(43714,18,54),(66039,19,19),(4609,19,54),(0x5c286,19,57),(0x1122d0,24,34),(88253,24,47),(0x91991,25,34),(41549,25,44),(61967,25,49),(33586,25,52),(0xe7d7d,25,57),(4050,26,39),(0x45ee9,26,48),(62889,26,49),(0x1a1cf,29,35),(33641,29,51),(0x5bc82,29,52),(20644,29,55),(0x21651,32,34),(0x424db,32,35),(0x176d93,32,36),(0xffc48,33,35),(11701,33,48),(0x1f2a70,34,34),(0x29a6c1,34,36),(0x48bba,34,45),(0x35bcb0,34,46),(0x1c3316,34,56),(0x1f1edd,35,35),(0x151618,35,36),(0x273991,35,51),(0x218fe4,35,52),(0x97f56,35,53),(0x76dac,35,54),(0x934f3,35,55),(0x84dd1,36,36),(15848,36,39),(0x48ea9d,36,44),(0x81fe3,36,48),(0x256587,36,51),(0x2c0fd4,36,53),(0x186f12,36,54),(0xe65ed,36,55),(0x1756d0,36,57),(6958,39,50),(26897,39,57),(29860,42,53),(21565,42,57),(0x57ecb,44,52),(0x352f7,45,54),(0x1749de,46,51),(0x5c678,46,54),(56495,47,53),(0x6770c,47,57),(19415,48,52),(47931,48,55),(0x58c39,50,51),(0x198f2e,50,55),(0x9e32f,50,57),(0x5e8c9,51,56),(0x11c8b8,52,52),(0x85891,52,53),(0x1c452d,52,57),(0x1219e7,53,53),(0xdd454,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1165,![4,8,-3,1,40,-9,-9,-20,-16,-16,21,-4,12]),(1877,![27,-22,-40,-8,1,-2,-2,12,1,1,-3,-4,16]),(143,![1,8,2,-25,4,7,7,-40,31,31,-12,11,30]),(686,![8,0,-15,13,16,-14,-14,-11,15,15,-8,22,-40])]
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
theorem conclusion : AffineWireTree.Solves t9455 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9455

namespace W113Vega13.C00.N9456
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9456
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9456.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x68b17e4,0x11012000011,[.raw 2 0x3d77ff5 8 0x135020138020c04]⟩,⟨2,0x1276be7f,0x1001020111000,[.raw 2 0x1f7f57f 21 0x134023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x4df650f,0x1011012000011,[.raw 2 0x1d77ff5 6 0x12b02013802]⟩,⟨2,0x1c740a6,0x1011010200111,[.raw 2 0x1d77fd5 12 0x1370136012e022208013902]⟩,⟨2,0xf42667,0x1001010112000,[.raw 2 0x1f775ff 8 0x134020133020204]⟩,⟨2,0x342c17c,0x100101211000,[.raw 2 0x37ddd7f 12 0x1390201370136012e022208]⟩,⟨2,0x6c3f3d7,0x110101002111,[.raw 2 0x35ddfd5 8 0x133020204013402]⟩,⟨2,0x15e61b9,0x1011010002111,[.raw 2 0x1d77fd5 10 0x1370136013206013902]⟩,⟨2,0x58bd17b,0x100102111100,[.raw 2 0x37df55f 6 0x13802012b02]⟩,⟨2,0x569f9a0,0x1120100111100,[.raw 2 0x17df55f 10 0x1300222020206013502]⟩,⟨2,0x35ff725,0x110010002111,[.raw 2 0x35f7fd5 10 0x1320201390137013606]⟩,⟨2,0x1434e36,0x110010201101,[.raw 2 0x35f7f5d 12 0x1390137012e022208013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9456.length) := [(0x60ccd,0,0),(0xc0eb6,0,1),(0xc092e,0,2),(0xc0cf5,0,3),(0xc0e05,0,4),(0xc0a64,0,5),(0xc0aaa,0,6),(0xc118e,0,7),(0xc117f,0,8),(0xc100c,0,9),(0xc1276,0,10),(0xc0ec7,0,11),(0xc168b,0,12),(0x608a6,1,1),(0xc0e07,1,2),(0xc0907,1,3),(0xc0ba1,1,4),(0xc0f04,1,5),(0xc0f20,1,6),(0xc1358,1,7),(0xc138b,1,8),(0xc11d0,1,9),(0xc111e,1,10),(0xc0cc5,1,11),(0xc0a7f,1,12),(0x60c8a,2,2),(0xc126c,2,3),(0xc0771,2,4),(0xc12d1,2,5),(0xc1299,2,6),(0xc0fc9,2,7),(0xc0dfb,2,8),(0xc0dce,2,9),(0xc12d7,2,10),(0xc1438,2,11),(0xbc349f0f,2,12),(0xf595ff5,2,16),(0x4871770f,2,35),(0x23cb3b50,2,36),(0x82066b4b,2,51),(0x57633df1,2,54),(0x60fe3,3,3),(0xc138a,3,4),(0xc101d,3,5),(0xc0fc9,3,6),(0xc092f,3,7),(0xc07ec,3,8),(0xc088b,3,9),(0xc12f9,3,10),(0xc1562,3,11),(0xc0f59,3,12),(0x60f01,4,4),(0xc12f1,4,5),(0xc12d9,4,6),(0xc03db,4,7),(0xc1020,4,8),(0xc10a9,4,9),(0xc0a57,4,10),(0xc10e8,4,11),(0xc1762,4,12),(0x3aa3de4a,4,34),(0x3a2b913,4,54),(0x60a6d,5,5),(0xc1498,5,6),(0xc09cb,5,7),(0xc0fb9,5,8),(0xc10ee,5,9),(0xc0ae5,5,10),(0xc127b,5,11),(0xc0c76,5,12),(0x60a6f,6,6),(0xc09c9,6,7),(0xc0fb0,6,8),(0xc10db,6,9),(0xc0aef,6,10),(0xc12ab,6,11),(0xc0c61,6,12),(0x60f6f,7,7),(0xc1179,7,8),(0xc0f68,7,9),(0xc152c,7,10),(0xc08a5,7,11),(0xc0b1c,7,12),(0xe78b2b,7,34),(0x60963,8,8),(0xc1394,8,9),(0xc0bdd,8,10),(0xc0cfc,8,11),(0xc12ae,8,12),(0x609ab,9,9),(0xc0b82,9,10),(0xc0e59,9,11),(0xc102f,9,12),(0x60b30,10,10),(0xc0dc5,10,11),(0xc120b,10,12),(0x60b68,11,11),(0xc0cc8,11,12),(0x2bbc1b9,11,44),(0x20e7ecaa,11,54),(0x60d40,12,12),(0x4a9b68a,12,24),(0x1c10ba2a,12,26),(0x1a864733,12,29),(0x3b9d5bbd,12,50),(0xbf5cbb8,16,55),(0x91568bc,19,49),(0x636577f,21,34),(0x59364b2,24,48),(0x151ace62,25,44),(0x5d4ae03,25,49),(0x60f653a0,26,34),(0xcf6ae04,26,48),(0xdac7e30,29,35),(0x36968d,29,39),(0x150841c5,29,44),(0x4821689,29,50),(0x2a0f416,29,52),(0x88a44e3,29,57),(0x163f450a,30,34),(0x2f174281,32,34),(0x21ceb49c,32,36),(0xe2ced6,32,57),(0x3146174e,33,34),(0x1697150e,33,57),(0xa0a6fa77,34,36),(0xf251fe6,34,46),(0xbb95d42,34,47),(0x13535136,34,48),(0xa4eae4d2,34,52),(0x18792715,34,55),(0x12fc108a5,35,36),(0x615e9fa,36,39),(0x3f600d5a,36,44),(0x413e93b,36,48),(0x157f66c8,36,49),(0xcadbff53,36,51),(0x5a1e5aeb,36,54),(0x6f8eea26,36,55),(0x126206,39,55),(0xbf904a,42,49),(0x4814366f,44,46),(0x728ee26,44,52),(0xbc0d688,46,49),(0x6680a606,46,51),(0x753bcd6,46,54),(0x1b6b7872,47,55),(0x13dcde6b,48,52),(0x17b841ae,48,54),(0x2c7abc23,48,57),(0x1ff9fef5,49,50),(0x5be83e7,50,51),(0x1ff050a1,50,55),(75940,52,52),(0xf818a42,52,54),(0xb852848,52,55),(0x40f6da0,54,55),(0xc6a9ed6,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x69389,![40,-15,-29,6,13,-11,-11,-16,5,5,-9,18,26]),(0x382c4,![2,27,-17,-16,7,-20,-20,40,3,3,-6,-35,24]),(0x1664c91,![4,0,1,-3,-4,1,1,1,-2,-2,2,0,1]),(0x13b22d,![4,4,-2,-40,-33,2,2,38,17,17,-14,-14,-20]),(0x198cbb,![5,-22,-40,11,11,-13,-13,16,3,3,4,-19,4]),(0x974f6,![9,1,29,36,-40,-25,-25,40,-29,-29,35,0,-9]),(0x25c9c09,![0,0,0,1,0,-2,-2,-1,2,3,-1,4,2]),(0x10da67,![3,-21,-30,28,34,-2,-2,-17,-11,-12,3,-8,40]),(0x9a66a,![40,8,-30,-40,-20,-24,-24,22,21,8,29,-24,31]),(0x7a75d,![3,-40,-39,-15,-3,13,13,-32,29,13,15,14,-37]),(86746,![7,0,-14,1,4,-2,-2,6,-40,37,0,-7,-13])]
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
theorem conclusion : AffineWireTree.Solves t9456 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9456

namespace W113Vega13.C00.N9465
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9465
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9465.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x5e933,0x21011000011,[.raw 2 0x3f75ff5 23 0x13502053905380a301e22022102200218021402111413]⟩,⟨2,0x209e8,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x31597,0x1020010001101,[.raw 2 0x1ff7f5d 27 0x13c020530052f0127282314220820181d0819081804100a012d17]⟩,⟨2,0x22f79,0x110021000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,67311,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,66342,0x1120100111100,[.raw 2 0x17df55f 23 0x53905380a301e22022102200218021402111413013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9465.length) := [(1013,0,0),(2793,0,1),(2580,0,2),(2481,0,3),(2324,0,4),(2607,0,5),(2603,0,6),(2454,0,7),(2654,0,8),(3005,0,9),(2513,0,10),(2336,0,11),(1787,0,12),(1087,1,1),(2788,1,2),(2345,1,3),(2358,1,4),(1818,1,5),(1821,1,6),(3093,1,7),(3195,1,8),(2356,1,9),(2363,1,10),(1642,1,11),(3042,1,12),(0x13140c,1,17),(0x2e386a,1,24),(0x31230,1,26),(0x3109e,1,29),(0x9c15f,1,32),(0x5c9bf7,1,35),(0x318255,1,50),(0x2fca17,1,52),(25158,1,55),(0x22c14a,1,59),(1292,2,2),(2295,2,3),(2308,2,4),(3075,2,5),(3051,2,6),(2161,2,7),(1972,2,8),(2826,2,9),(2245,2,10),(2139,2,11),(2391,2,12),(1245,3,3),(2529,3,4),(2191,3,5),(2193,3,6),(2574,3,7),(2433,3,8),(2137,3,9),(2718,3,10),(3186,3,11),(2408,3,12),(1207,4,4),(2341,4,5),(2339,4,6),(2502,4,7),(2557,4,8),(2666,4,9),(2645,4,10),(2684,4,11),(2205,4,12),(1172,5,5),(2347,5,6),(2367,5,7),(3109,5,8),(2208,5,9),(2476,5,10),(2001,5,11),(2961,5,12),(1190,6,6),(2353,6,7),(3127,6,8),(2218,6,9),(2486,6,10),(2015,6,11),(2961,6,12),(1347,7,7),(2101,7,8),(2705,7,9),(2422,7,10),(2775,7,11),(2169,7,12),(775,8,8),(2527,8,9),(2328,8,10),(2831,8,11),(2172,8,12),(787,9,9),(2190,9,10),(2296,9,11),(3555,9,12),(1246,10,10),(2600,10,11),(2664,10,12),(1067,11,11),(2851,11,12),(534,12,12),(0x59f16,17,29),(0x343a7,17,36),(0x2dd4c,17,53),(0x8b5ae,17,59),(2723,19,25),(11021,23,34),(0x23384,24,29),(0x140d4a,24,34),(68779,24,44),(17386,24,51),(0x24785,24,60),(0x462d4,25,29),(0x91086,25,34),(7860,25,35),(0xabaa4,25,44),(0x5ac96,25,51),(0x1dcada,26,34),(1626,26,39),(0x5e15d,26,48),(90900,26,57),(75941,29,29),(0x56c7b,29,50),(0x6b5fd,29,51),(48925,29,52),(0x5ad23,29,53),(0x8f9dd,29,54),(0xcc237,29,59),(0x154f3f,30,34),(0x61123,33,34),(2080,33,39),(0x81708,33,48),(0x1b2984,34,36),(0xa9c06,34,44),(0x2d10f,34,47),(0x1468a1,34,48),(26334,34,54),(0x50c775,34,55),(0x342143,34,59),(0x7b576,35,36),(0x1b5e7,35,48),(0x1e7ac2,36,48),(0x15da63,36,56),(0xeba3d,36,57),(0x2b9e0,36,58),(0xaf89d,36,60),(8838,39,50),(39597,39,51),(11134,39,54),(29310,39,60),(23102,44,54),(0x350f3,47,51),(66503,47,60),(0x71b7c,48,50),(8511,48,51),(0x721d3,48,52),(3486,48,54),(0x551a8,48,60),(0x3eaf4,50,53),(0xdd108,50,58),(0xe9889,50,59),(0x49c44,51,53),(0x47fae,57,60),(0x81aa0,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(930,![19,0,-7,7,10,9,9,-14,-25,-25,-9,11,40]),(311,![18,0,23,-40,-17,8,8,-7,3,8,-8,-1,5]),(621,![1,-4,-1,0,-3,1,1,-1,0,3,1,-2,-1]),(477,![7,-2,-40,19,1,-28,-28,37,-27,15,0,21,6]),(250,![17,-33,17,-8,1,-24,-24,15,28,-27,-2,-19,40]),(68964,![1,4,1,-3,-2,-2,-2,2,3,3,0,-2,-3]),(401,![11,40,12,-29,-16,-23,-23,25,32,29,-3,-23,-34]),(1806,![10,14,19,-13,-5,10,10,14,-40,18,-21,-23,30]),(1496,![22,-4,-22,-8,-19,-11,-11,19,-19,40,-2,-3,-2]),(396,![19,9,-3,-24,2,16,16,-2,-40,-22,-8,28,17]),(18656,![2,0,2,0,0,-4,-4,3,1,-3,0,0,4]),(1252,![9,13,26,-40,-16,-5,-5,-7,23,7,4,15,-18])]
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
theorem conclusion : AffineWireTree.Solves t9465 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9465

namespace W113Vega13.C00.N9467
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9467
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9467.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,63396,0x21011000011,[.raw 2 0x3f75ff5 23 0x13502053905380a301e22022102200218021402111413]⟩,⟨2,0x53a17,0x11021000011,[.raw 2 0x3d7dff5 27 0x13502143d053c0a3b0a300a2d1e240a23021a0818081102101917]⟩,⟨2,0x3b103,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,93706,0x110020000111,[.raw 2 0x35fffd5 34 0x13d027d3c323b7d3501fa300727032614201e1e641901aa1801961701fa0305ee19]⟩,⟨2,35184,0x1021010000111,[.raw 2 0x1f77fd5 25 0x13a02053c053b053705350a330a3014230a22042006181415]⟩,⟨2,76668,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,57645,0x1120100111100,[.raw 2 0x17df55f 23 0x53905380a301e22022102200218021402111413013502]⟩,⟨2,31404,0x1011020001011,[.raw 2 0x1d7ff75 23 0x12c02053d053c0a3b053705360a240a23061804110a13]⟩,⟨2,57523,0x1120101011000,[.raw 2 0x17ddd7f 21 0x13002053d0a360a351e22021d0218021604110f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9467.length) := [(3455,0,0),(7306,0,1),(7660,0,2),(7134,0,3),(6887,0,4),(7184,0,5),(7464,0,6),(7035,0,7),(7549,0,8),(7495,0,9),(7329,0,10),(7017,0,11),(7131,0,12),(3506,1,1),(6985,1,2),(7138,1,3),(7381,1,4),(7494,1,5),(7602,1,6),(7184,1,7),(7081,1,8),(7079,1,9),(7284,1,10),(6759,1,11),(6897,1,12),(0x1ec488,1,17),(0x36c77,1,18),(10592,1,24),(0x65050,1,36),(1359,1,39),(10542,1,42),(0xa9489,1,54),(0x1a09b,1,55),(0xb4699,1,56),(0x223108,1,61),(3234,2,2),(7286,2,3),(7735,2,4),(7455,2,5),(7150,2,6),(7405,2,7),(6722,2,8),(6818,2,9),(7120,2,10),(7217,2,11),(7142,2,12),(3582,3,3),(7145,3,4),(7393,3,5),(7476,3,6),(7189,3,7),(7238,3,8),(7200,3,9),(7292,3,10),(6923,3,11),(7060,3,12),(0x4ff15,3,44),(3420,4,4),(7069,4,5),(7267,4,6),(7038,4,7),(7633,4,8),(7545,4,9),(7266,4,10),(7218,4,11),(7268,4,12),(0x58273,4,51),(3355,5,5),(6427,5,6),(7315,5,7),(7356,5,8),(7342,5,9),(7018,5,10),(8046,5,11),(7773,5,12),(2981,6,6),(7423,6,7),(7156,6,8),(7276,6,9),(6870,6,10),(8579,6,11),(8002,6,12),(3583,7,7),(7319,7,8),(7286,7,9),(7305,7,10),(6990,7,11),(7111,7,12),(3432,8,8),(6933,8,9),(7144,8,10),(7192,8,11),(7133,8,12),(3492,9,9),(7161,9,10),(7109,9,11),(7070,9,12),(3550,10,10),(7570,10,11),(7423,10,12),(2848,11,11),(6332,11,12),(3344,12,12),(0x469ee,17,29),(0x137337,17,34),(0x35136,17,51),(0x9f538,17,61),(54525,19,29),(0x2d3fc,20,61),(0xb6753,24,34),(0x644cc,24,51),(0x8ddac,24,60),(0x95814,24,61),(94046,25,29),(0x81155,25,35),(26928,25,44),(0x1b970,25,51),(47504,25,53),(0x17021b,26,34),(0xc4dd0,26,44),(0x7271e,26,48),(33176,26,51),(0x678bf,26,60),(0x25073,29,35),(0x43910,29,36),(4201,29,39),(0xb1fe8,29,59),(0x20935,29,60),(88551,29,61),(0xe17e4,32,34),(0x18dadd,32,36),(7671,32,48),(0x42cdb,32,51),(47997,33,34),(0x51621,33,48),(0x51cc5,33,61),(0x994bad,34,36),(0x1220fa,34,48),(0xeb9fb,34,50),(0x3ed91e,34,59),(0x1a99f7,34,60),(0x23ccf4,34,61),(0x33d9fe,35,35),(0x24d658,35,44),(0x140340,35,48),(0x2c7635,36,44),(0x29f26b,36,48),(0x7c0c3,36,54),(0x37341b,36,58),(11661,39,54),(0x1df49,43,54),(0x12e822,44,59),(74794,45,51),(0x71ba5,48,48),(84887,48,54),(0x72560,48,61),(0x19458,49,54),(0x17b860,51,53),(0x2dd02,51,55),(0x10cb63,51,59),(0xad090,51,60),(39534,51,61),(0xa01a9,52,52),(0x276b3,52,60),(14648,52,61),(0x2de36,53,54),(0xd2a0e,54,54),(0x1898e2,54,60),(0x1cafaa,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(90288,![3,-1,-4,0,3,1,-1,1,-3,-2,-1,0,0]),(208,![25,-10,-40,2,31,9,-5,8,-25,-21,-5,3,-5]),(41064,![2,-3,-3,-3,-4,0,0,2,3,3,-3,1,-2]),(398,![5,12,1,8,0,-23,-37,6,1,3,-10,40,24])]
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
theorem conclusion : AffineWireTree.Solves t9467 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9467

namespace W113Vega13.C00.N9469
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9469
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9469.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1313313f,0x11021000011,[.raw 2 0x3d7dff5 30 0x13502283e0f3c1e391e321e3001822446231422061a1c1810110a105f19]⟩,⟨2,97497,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13902013d02]⟩,⟨2,0x97c4b60,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x892f11c,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013d02]⟩,⟨2,0x9b6c724,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x496c07c,0x1021010000111,[.raw 2 0x1f77fd5 25 0x13a02053d053c0a3b053505330a30052d1422082002181915]⟩,⟨2,0x661babb,0x1120100111100,[.raw 2 0x17df55f 23 0x53905380a301e22022102200218021402111413013502]⟩,⟨2,0xf246c2,0x1120101011000,[.raw 2 0x17ddd7f 10 0x1300201350222020206]⟩,⟨2,0xd5564f,0x1010120101110,[.raw 2 0x1ddf757 19 0x536053014240a23021a06140210140f013e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9469.length) := [(0x15e5cb,0,0),(0x2bc6bf,0,1),(0x2bbd58,0,2),(0x2bc300,0,3),(0x2bc13b,0,4),(0x2bbe57,0,5),(0x2bbca5,0,6),(0x2bc6de,0,7),(0x2bc179,0,8),(0x2bc6f7,0,9),(0x2bc141,0,10),(0x2bc8c0,0,11),(0x2bbfc4,0,12),(0x15e487,1,1),(0x55ac80a1,1,2),(0x2bc0d5,1,3),(0x2bc133,1,4),(0x2bbffd,1,5),(0x2bbe93,1,6),(0x2bc5b7,1,7),(0x2bc2a7,1,8),(0x2bc58d,1,9),(0x2bc23c,1,10),(0x2bc591,1,11),(0x2bc1c5,1,12),(0x3365194a,1,17),(0x429aa879,1,24),(0x20e1573,1,29),(0x2747486,1,32),(0xa5cdb1b7,1,34),(0x4aa67844,1,35),(0x97944bc9,1,50),(0x45f1edc9,1,56),(0x41dc130d,1,58),(0x99a772d,1,60),(0x15e569,2,2),(0x2bc718,2,3),(0x2bc163,2,4),(0x2bc23d,2,5),(0x2bc0a3,2,6),(0x2bc3fc,2,7),(0x2bc6b1,2,8),(0x2bbdb9,2,9),(0x2bc903,2,10),(0x2bc01a,2,11),(0x2bc61e,2,12),(0x15e174,3,3),(0x2bc147,3,4),(0x2bc345,3,5),(0x2bc6dd,3,6),(0x2bbff4,3,7),(0x2bc14f,3,8),(0x2bc2eb,3,9),(0x2bc52f,3,10),(0x2bc420,3,11),(0x2bcb00,3,12),(0x15e0fe,4,4),(0x2bc6d2,4,5),(0x2bc5c2,4,6),(0x2bc3d1,4,7),(0x2bc921,4,8),(0x2bc609,4,9),(0x2bbeb4,4,10),(0x2bbfb7,4,11),(0x2bbfef,4,12),(0x15e54c,5,5),(0x2bc8ed,5,6),(0x2bc16c,5,7),(0x2bc3e1,5,8),(0x2bc197,5,9),(0x2bbfef,5,10),(0x2bc08f,5,11),(0x2bbf0f,5,12),(0x15e34b,6,6),(0x2bc3f2,6,7),(0x2bc736,6,8),(0x2bbfe6,6,9),(0x2bc24f,6,10),(0x2bbd99,6,11),(0x2bbde7,6,12),(0x15e132,7,7),(0x2bbe46,7,8),(0x2bc494,7,9),(0x2bc407,7,10),(0x2bc5a0,7,11),(0x2bc4a0,7,12),(0x15df1b,8,8),(0x2bc0d9,8,9),(0x2bc641,8,10),(0x2bc3f0,8,11),(0x2bc7a0,8,12),(0x15e2b3,9,9),(0x2bc06d,9,10),(0x2bc926,9,11),(0x2bbc24,9,12),(0x15e44a,10,10),(0x2bbfe9,10,11),(0x2bca6d,10,12),(0x15e283,11,11),(0x2bc574,11,12),(0x15e2e4,12,12),(0x43ffc989,17,34),(0x1e296f79,17,44),(0x5e6679ef,24,34),(0x2914362,24,48),(0x28c1c49f,24,51),(0xd3a7f86,25,35),(0x17c00889,25,44),(0x360b808d,26,34),(0x18366514,26,44),(0x19863ee0,26,48),(0xd9bba63,26,59),(0xc2f2a62,26,60),(0x2c99da38,29,35),(0x19e74a43,29,36),(0x94307,29,39),(0x1c16ed8f,29,51),(0x151e292e,29,57),(0x5c7e7ee,29,59),(0x201aec5,29,60),(0x57df21d9,32,36),(0xdae028e,33,48),(0x5052c3f,33,59),(0x4e66a9d,33,60),(0x1a6bc2d3d,34,35),(0x29558b97f,34,36),(0x8791452c,34,48),(0xae7c280b,34,50),(0x16b98d5b,34,57),(0x71d70610,34,59),(0x42d325dc,34,62),(0x21328d3a,35,36),(0xc42a19aa,35,44),(0x7f39cdd,35,61),(0xcd32da4d,36,44),(0x300ff272,36,48),(0x90205135,36,58),(0x17af8f3,39,54),(0x7babb5,39,58),(0x41b1c4d,44,51),(0x84a4d3d,44,54),(0x1c59e301,44,59),(0xfc5cf10,44,62),(0x1ac97a37,48,51),(0x8fafe92,48,52),(0x19b14aea,48,61),(0x2ffb68,50,51),(0x1992bbe1,51,53),(0x414fac7e,51,54),(0x680bebd6,51,59),(0x6ef9aeb,51,62),(0x14555a63,52,57),(0x12bafc8,52,59),(0x3e4855ba,52,60),(0x1d14b550,54,54),(0x3768d756,54,57),(0x14fc7d13,54,59),(0x40865ea,56,60),(0x50187b67,59,61),(0x181a8a3a,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x4f0a3,![2,-24,-40,11,3,31,31,11,-17,-12,2,-40,-28]),(0x875d4,![6,-39,-33,40,-14,-31,-20,9,19,-2,21,0,32]),(11642,![6,7,5,-31,-40,-8,5,17,40,37,-18,-27,-5]),(0x1fa7b,![20,7,-10,-30,18,20,31,-19,-40,30,-19,-7,15]),(0x9d7a0,![14,13,-34,7,-4,7,-5,12,-9,3,1,0,-40]),(0x2cdc0,![33,7,-40,-2,11,9,-6,-1,-30,27,-29,27,-18]),(0x158119,![3,9,-2,-40,-15,-9,9,15,29,31,-14,-27,-22]),(16175,![2,16,36,-40,8,-4,19,-23,-11,-7,1,37,-6]),(0x1c0cca,![30,27,10,3,-31,-40,-40,22,-2,-2,21,16,7]),(0x91a97,![21,-10,-28,-1,40,18,0,-11,-27,-26,-1,4,9]),(0xa489f,![31,16,-30,-31,-3,-3,3,9,-6,40,-26,-1,-26]),(0xafba7,![5,1,24,-40,23,-16,-4,-23,30,-13,-7,38,-3])]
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
theorem conclusion : AffineWireTree.Solves t9469 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9469

namespace W113Vega13.C00.N9470
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9470
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9470.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x57f940e883419f015953f1e,0x110021000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0x3cc013fdd46d41253440ed0,0x110012000011,[.raw 2 0x35f7ff5 27 0x13b020a3e233d05381e360534041d021c041a0a18021612114117]⟩,⟨2,0x10bf54acc09c53eadbf38e8,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013d02]⟩,⟨2,0x179316ec439dc4de1133458,0x21011000011,[.raw 2 0x3f75ff5 31 0x135023c3e37382332323001aa220620101d021c021a0c1818111c0f01be19]⟩,⟨2,0x3f5167bdc8286083ec92014,0x120101010001,[.raw 2 0x37dddfd 29 0x13702233e193c283a283528321e300a2c01276e23021a181806115519]⟩,⟨2,0x3c92b406640062b5dc826e4,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x1ccadbd28d490114cdadaf8,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0xd42c04e49466aac306ff74,0x1120010000111,[.raw 2 0x17f7fd5 19 0x139020a3d0a35052c0a220620021d02180f0f]⟩,⟨2,0x30e300b65ae081952aaf2fc,0x1021010101110,[.raw 2 0x1f77757 29 0x233e193c283a283528321e300a2c01276e23021a181806115519013702]⟩,⟨2,0x31bf209ba166d6a7215c54,0x1120100111100,[.raw 2 0x17df55f 31 0x3c3e37382332323001aa220620101d021c021a0c1818111c0f01be19013502]⟩,⟨2,0x5b0bec09598c7736ef2e56,0x120011000011,[.raw 2 0x37f5ff5 25 0x13b02053e0a3d0f3a05380a2c14220820041d061802111915]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9470.length) := [(0x9f64baab52139e31beb94c,13,19),(0xc89615ffea330fbe8c8934,13,25),(0x3db52adeb650aad96473b36,14,57),(0x10c296e6f7b9833bfa7e1ec,14,60),(0x3f8ad635a0673f7e9216f2,15,54),(0x952ea8998b9162ee4a0082,15,55),(0x4ea95a7dd8cb9c27d975974,15,62),(0x2879bf863accc0ed7d7f6e6,16,54),(0x11c0a3dcdd6e3dd3fe3ccf4,17,17),(0xafc8471576c82297217fa,17,39),(0x699f98220147ccab4c26f54,17,62),(0x1bd33379ec05a5f362fae3c4,18,35),(0x534cfc93989c987959d1a,18,39),(0xfcc0350af5abee6a26e0ec,18,44),(0x729e27d6dfbd48dcfdb3f90,18,48),(0x373734b21b8f921d0ffb964,18,60),(0x1e5349833d496d4185ce7b8,19,29),(0x3017126c59aba93c76eb9e8,19,48),(0x53f630e7fab5f592484a1c6,19,56),(0x15d2cd186b7f5ee2e30167a,19,60),(0x3925a3cbbba492dbb011b0,20,24),(0x273eff3b46af24d98dedc48,22,57),(0x413d9500b6b956a0f4e720,23,35),(0x5ea920c705e73c6d4a6637a,23,44),(0x56cc18f82ecb48dbde493a0,24,24),(0x3d5f119e19bed448be63b28,24,29),(0x11874239ae3905b62cff3a0,24,34),(0x78736bae502ad56830ab8,24,40),(0x2e68b5cc6cf8ac91da884a,24,41),(0x10c505c8c3ac4b1428291206,24,55),(0x7cba4de5976cb120360e558,24,62),(0x5f588330926a34ae4071d0,25,25),(0x9d2ee7ba0e2e3196a6bc98,25,29),(0x11b7675116e5f56263fc254,25,32),(0x43b1a5dbae66b979839e01a,25,44),(0x1db058bb044e7eed6d010,26,26),(0xe9e87da992e6ce8438156a4,26,34),(0x157890346bedac71e60cfcb4,26,35),(0x5a778bba1c270cc2f63306a,26,44),(0x509da4db0a9810a019d0892,26,62),(0x8c813b1e20ce610c36dcc4,27,29),(0x2d8f839ecc12b3db3749bcc,28,59),(0xd1f0d3af5d6d9a385c20cc,29,29),(0x252e7a8fa11c59ecf72930c,29,33),(0x54d9fa7064c399b3ea7e0,29,56),(0x2d476df22efbeb371de012a,29,60),(0x417ee94c93f0d4b15c6f10,31,34),(0x4d607ecf9667e61ac4f7340,31,62),(0xf93f3ff77d05abaf0b298c,32,51),(0x1a8f6f6d3fbb5c03d4ca35e,32,54),(0x8a336b79ed2661a50a3d32a,32,55),(0xc98b3fe8b0b9713e53ca40,32,59),(0x25cab73e542c2c233b2da00,33,33),(0x5968af03e80b2114fffb430,33,56),(0x87842e21ebd4612641106dc,33,57),(0x8770db5e3147f3be5f18990,33,59),(0x1a43fbcda841f6d4cd10f22,34,38),(0x1786e3880f99257ff116fa,34,40),(0x1c2ac0d03e8b9aeb419993a,35,39),(0x128d3ec18cab6c015cc8888,35,40),(0xc238a761917d8c5aaae0bb,38,51),(0x8d2290a78af00ed05fe62c,38,53),(0xb5ec8bafb149593bc9500f,38,62),(0x89f64043806ecb00f06586,39,49),(0x3387066af336888c3e6d03,39,52),(0x1aa59dec0269579ce846a4,39,56),(0xc9adb20ec0a9a25293d5f9,39,58),(0x4e563366e155f281552aa,39,61),(0x8d1dd7dd5503d115cb9cde,39,62),(0x85dfedb0ade480a17c6420,40,44),(0x1d85121bf8f4162a4aaba7,40,50),(0x1147545e9897a1fda5dd67d,40,59),(0xcdac8f0ce7de874acade52,41,50),(0xc419e06d2a4f190678a6a3,41,54),(0x6150bf3790a6e84bca8037,42,44),(0x1b20bae5b6ba6a2d6f2a9,42,57),(0xaa8992ae02d0ffd59c98b6,42,58),(0x11998ee0f0524a90582d17d,42,60),(0x3dde5f0cca85a00f6346d3,42,62),(0x147b8b21c368354a9ad4157,56,60),(0x49df7d08fade87a96f65b48,57,57)]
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
theorem conclusion : AffineWireTree.Solves t9470 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9470

namespace W113Vega13.C00.N9471
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9471
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9471.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x61914,0x12011000011,[.raw 2 0x3df5ff5 8 0x13502013b020b04]⟩,⟨2,0x1b950,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,68525,0x110011000211,[.raw 2 0x35f5ff5 6 0x12e02013b02]⟩,⟨2,2496,0x112011000011,[.raw 2 0x35f5ff5 8 0x135020b04013b02]⟩,⟨2,0x1b104,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x2009c,0x1120100111100,[.raw 2 0x17df55f 31 0x503b41380f323730018c2214200e1d041a041604121e100e0f01c319013502]⟩,⟨2,52974,0x1021010101110,[.raw 2 0x1f77757 12 0x13b012f012c022308013702]⟩,⟨2,0x1d9e0,0x120101010001,[.raw 2 0x37dddfd 12 0x13702013b012f012c022308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9471.length) := [(19513,0,0),(37862,0,1),(36729,0,2),(37415,0,3),(37985,0,4),(37514,0,5),(37755,0,6),(37775,0,7),(36565,0,8),(38727,0,9),(37831,0,10),(38393,0,11),(37186,0,12),(19354,1,1),(37873,1,2),(37469,1,3),(37425,1,4),(36980,1,5),(37611,1,6),(38049,1,7),(38111,1,8),(38305,1,9),(37497,1,10),(38071,1,11),(38016,1,12),(0x133d08,1,18),(63382,1,39),(0x7bd93,1,48),(0x104a1c,1,53),(0x124cad,1,54),(0x85677,1,55),(19546,2,2),(38380,2,3),(38114,2,4),(37886,2,5),(37942,2,6),(37391,2,7),(38664,2,8),(36719,2,9),(37179,2,10),(37508,2,11),(38482,2,12),(19983,3,3),(38170,3,4),(38118,3,5),(37516,3,6),(37647,3,7),(37680,3,8),(36743,3,9),(36855,3,10),(37654,3,11),(39292,3,12),(19725,4,4),(37538,4,5),(37737,4,6),(37574,4,7),(37704,4,8),(36552,4,9),(37408,4,10),(38004,4,11),(37063,4,12),(19517,5,5),(38104,5,6),(37040,5,7),(37258,5,8),(37868,5,9),(37595,5,10),(37659,5,11),(38049,5,12),(19536,6,6),(36875,6,7),(36847,6,8),(37448,6,9),(38321,6,10),(37607,6,11),(37924,6,12),(19359,7,7),(38514,7,8),(37857,7,9),(37847,7,10),(37676,7,11),(37515,7,12),(19895,8,8),(37066,8,9),(37460,8,10),(37290,8,11),(37807,8,12),(20112,9,9),(37568,9,10),(38514,9,11),(37532,9,12),(19496,10,10),(37197,10,11),(37136,10,12),(19213,11,11),(37606,11,12),(0x507cf,11,19),(0x149fb3,11,59),(19827,12,12),(0x25ce4a,12,50),(0x28fa5,13,51),(0x224cc,17,57),(32166,19,25),(0x1d5ff,19,50),(0xbb3f7,24,34),(0x9c604,24,51),(0x5be28,24,57),(17695,25,29),(0x23731f,25,34),(0xd00d2,25,35),(0x3f9b9,25,44),(0x8b958,25,48),(42737,25,51),(0x2bf72,25,56),(0x307fb,25,57),(0x97aee,25,59),(0xc7411,29,36),(91956,29,53),(43154,29,54),(0x1ad67,29,55),(4656,29,57),(0x2f592,32,36),(0x30ee9,32,51),(79781,32,57),(0x249369,34,36),(94087,34,39),(0x125946,34,46),(0xa233c,34,47),(0x1b0167,34,48),(0x5989cb,34,50),(0x1d8058,34,53),(0x1a5131,34,54),(0x72f3b,35,35),(0x418946,35,36),(0xa82e0,35,44),(0xc483a,35,45),(0xb5e22,35,48),(0x15c61b,35,51),(0x7e2ab,35,55),(56491,35,56),(0x2c364b,35,59),(0xfbf15,36,48),(0x48959f,36,59),(16114,39,44),(3350,39,50),(23876,39,54),(38629,39,59),(0x7247d,44,48),(0x2a495,44,50),(0x186235,46,51),(0x7cd31,47,57),(0x1b6be,48,50),(0x1331a8,48,51),(0xc2c58,48,54),(0x50e79,48,55),(0x29f01,48,57),(0x2bb10,50,51),(0x3eb64,50,57),(0xa8cad,51,53),(0xd5477,51,54),(0x5ba63,51,55),(17225,51,56),(0x93df0,53,53),(0x1b5674,53,54),(0x3e12d,54,54),(0x19da30,54,57),(0x60249,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1272,![25,5,-6,23,40,-16,-21,9,-8,-5,-28,24,-9]),(1198,![5,-37,-40,31,-13,12,-31,33,-6,-11,23,-24,0]),(780,![0,20,0,19,-35,2,-20,9,5,40,-25,11,37]),(31188,![1,-1,0,2,0,2,2,-3,-4,0,0,1,2]),(1038,![11,-14,-3,20,2,25,24,-26,-40,2,-3,5,17]),(663,![30,5,-33,-36,-11,-6,2,3,-24,40,14,13,-28]),(728,![12,24,-7,10,-7,-40,19,10,-14,-16,21,-6,21])]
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
theorem conclusion : AffineWireTree.Solves t9471 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9471

namespace W113Vega13.C00.N9472
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9472
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9472.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x35384,0x11012000011,[.raw 2 0x3d77ff5 21 0x135020a3a053805360a24021a061102100a0c1411]⟩,⟨2,77846,0x110201000111,[.raw 2 0x35fdfd5 21 0x134020a3a05390a350530052c0a22081802130f11]⟩,⟨2,2252,0x1011010002111,[.raw 2 0x1d77fd5 8 0x12c020204013a02]⟩,⟨2,12907,0x1011010200111,[.raw 2 0x1d77fd5 17 0x5390a22021d0218021604150f0d013a02]⟩,⟨2,0x27907,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x2b6c5,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02013a020204]⟩,⟨2,63389,0x1120100111100,[.raw 2 0x17df55f 23 0x53905380a301e22022102200218021402111413013502]⟩,⟨2,0x1d38c,0x1100120111100,[.raw 2 0x17df55f 23 0xf3a0f390532021f0219081802130211040f1913013502]⟩,⟨2,0x2887b,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9472.length) := [(12108,0,0),(24395,0,1),(24132,0,2),(24142,0,3),(24244,0,4),(24252,0,5),(24187,0,6),(24095,0,7),(24043,0,8),(24459,0,9),(24050,0,10),(24453,0,11),(24322,0,12),(12571,1,1),(23995,1,2),(23969,1,3),(24579,1,4),(24321,1,5),(24299,1,6),(23501,1,7),(23508,1,8),(25020,1,9),(23721,1,10),(25243,1,11),(24649,1,12),(0x110bb7,1,17),(0x52238,1,18),(0x11fd23,1,24),(1705,1,42),(0xca307,1,50),(0x1b0098,1,52),(0x1afd44,1,53),(0x10353b,1,54),(0xb4b3c,1,56),(12186,2,2),(24384,2,3),(24236,2,4),(24173,2,5),(24199,2,6),(24193,2,7),(24375,2,8),(23844,2,9),(24524,2,10),(23735,2,11),(24128,2,12),(12186,3,3),(24226,3,4),(24173,3,5),(24167,3,6),(24229,3,7),(24355,3,8),(23840,3,9),(24494,3,10),(23727,3,11),(24140,3,12),(12282,4,4),(24305,4,5),(24234,4,6),(23695,4,7),(23859,4,8),(24373,4,9),(24126,4,10),(24491,4,11),(24476,4,12),(0x3636cc,4,34),(12101,5,5),(24216,5,6),(24040,5,7),(24118,5,8),(24249,5,9),(24127,5,10),(24324,5,11),(24243,5,12),(12119,6,6),(24081,6,7),(24114,6,8),(24280,6,9),(24145,6,10),(24340,6,11),(24238,6,12),(12493,7,7),(24761,7,8),(23781,7,9),(24407,7,10),(23568,7,11),(23789,7,12),(9026,7,34),(12371,8,8),(23585,8,9),(24592,8,10),(23389,8,11),(23848,8,12),(12529,9,9),(23491,9,10),(25346,9,11),(24506,9,12),(12396,10,10),(23283,10,11),(23990,10,12),(12905,11,11),(24589,11,12),(12222,12,12),(0x1a4d2,12,19),(0x8c52f,15,34),(0x37178,15,44),(71106,18,29),(0x251b0,19,35),(18508,19,56),(0x1f224,24,44),(0xe3f58,24,49),(0x62ba3,24,57),(0x9ff90,24,58),(14594,25,25),(11207,25,34),(0xa49f5,25,35),(0x102141,25,44),(3289,25,48),(0x1d1df,25,58),(0x1287a2,26,34),(0x58320,26,48),(0x1a664,26,58),(0xd8bed,29,36),(82,29,42),(0x46376,29,43),(0x805a1,29,52),(0x2c2c8,29,53),(15948,29,54),(26344,29,55),(0xa3300,29,57),(0x1324c6,29,58),(0x4b600,30,34),(0x5cd29,32,57),(0xfce12,32,58),(0x1fa99,33,57),(25654,34,38),(22033,34,46),(0xd6779,34,47),(0x2ee26,34,50),(0x1e248e,34,54),(0x446171,35,36),(0x1a4fe2,35,44),(0x31b768,35,58),(52418,36,39),(0x1ccd12,36,48),(0x19989,36,52),(0x4ef2f,36,54),(48726,38,44),(6744,39,44),(38553,39,54),(0x1238ad,44,44),(0x6d138,44,45),(0xbe0c4,44,50),(0x202e4,44,53),(0xed2a0,44,54),(0x1ea7bc,44,57),(0x4335ae,44,58),(0x56db2,48,57),(0x187de,48,58),(0xb3c6a,49,50),(0x6b74f,50,52),(42554,50,57),(0x526ef,52,52),(0x20911,52,57),(0xd82d9,53,53),(0xa94ed,53,54),(0x13f745,54,57),(0xbb559,54,58),(0x8347e,56,58),(0x43f25,57,57),(0x831e6,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1280,![0,17,20,18,32,3,3,-40,-13,-15,27,-21,16]),(37618,![4,-3,-3,-3,-1,3,3,-1,-1,-1,-1,-2,4]),(1794,![7,30,-10,-10,11,4,4,-21,-23,29,-21,40,13])]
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
theorem conclusion : AffineWireTree.Solves t9472 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9472

namespace W113Vega13.C00.N9478
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9478
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9478.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xe0be50586a765db38efa,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13a020139020b04]⟩,⟨2,0x14fbecce912bef077edb8,0x110010001102,[.raw 2 0x35f7f5f 23 0x13d02053e143a193905381e240221041902160c132313]⟩,⟨2,0xa2c014b67befd2031c56,0x110201000111,[.raw 2 0x35fdfd5 19 0x134020a3b05390530052c0a22081802130f0f]⟩,⟨2,0x11f825fb244021e820b68,0x1110010002101,[.raw 2 0x15f7fdd 10 0x13d020c040139020104]⟩,⟨2,0x54c8003b307bd68568fdc,0x120101010001,[.raw 2 0x37dddfd 33 0x1370201873e0a3d6e3c233a19390a2c05270a231e22041a28182016041101fa1b]⟩,⟨2,0x29680a012d6609501e77e,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x500b60a783e2e68f814d0,0x110021000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0x2c9d3dad95c32a5eb2ee4,0x110012000011,[.raw 2 0x35f7ff5 29 0x13b02053e053a1e39053805360a340221021a061802150811280c2819]⟩,⟨2,0x609810d782d7ff3fbc578,0x1020010101110,[.raw 2 0x1ff7757 27 0x13e020a3d0a3a05391437053505250a230a1d0418021204112317]⟩,⟨2,0x1dec227564b145b5c3ea8,0x1001210111000,[.raw 2 0x1f7757f 19 0xa3b05390530052c0a22081802130f0f013402]⟩,⟨2,0xe23f52eaa162fdb3fb3a,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x9ca9bd204de4fadccb24,0x110020001101,[.raw 2 0x35fff5d 23 0x13d02053905300a2f021d081904180214021302101413]⟩,⟨2,0x13f53edaf0ea6f06fbea,0x1120100111100,[.raw 2 0x17df55f 23 0x53a05380a301e22022102200218021102101413013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9478.length) := [(0x1478ba3609b7b76572596,1,42),(0xf35fde4d88d89416edfe,12,39),(0x259afd29e8b83cbdcd64,13,19),(0x17fe56262b0b79939db90,13,51),(0x43c870e654a71e456a3de,13,61),(0xc5783b0c278c13024b48,14,29),(0xaa0926082eb46ccec8fa,14,60),(0x427d066336c88bcf2ac82,15,54),(0x4b933aaf01aef66acfcfe,16,56),(0x8546c8213103e297d1ff6,16,62),(0x1af7aa3939bfd1048b370,17,19),(0x9da86e5175f96d984b390,17,34),(0xc9270ff494a2d2d406e,17,39),(0xadb04481fd9079968e4,17,44),(0x1179695401b47bc3a8fb78,18,35),(0x1871f4be9b4c271205308,18,44),(0x54c29da9759f98864a9ce,18,48),(0x13e23dce1ab408e66d456,18,60),(0x1d9c83635b5c017521b6e,18,62),(0x34a8476d277bca690f4c,19,19),(0x3ad015e10e9fa532d81bc,19,48),(0xae6e35a95dbeb856498,19,60),(0x7f6d435ec314ae63eea34,20,24),(0xee43ba473fe2d51305ca,21,59),(0x31522cc9fb5fd41d13b66,21,62),(0x3c2943bc03975cc1034bc,22,59),(0x8e70ab6ae9077c12652f4,22,61),(0x7d02ee8f535062ca2818,23,34),(0x108e928281bf50d7f53f8,23,59),(0x7176f3bb273f904ab9d24,23,62),(0x1b80eedf5f4c82cc1fef4,24,24),(0x5841b9b13ac41cc73a254,24,29),(0x390e7910ed5f9d0d6450a,24,44),(0xd2fbb00dbed627ce0d94a,24,55),(0x15700585674cbb723cd10,24,58),(0x33c6bd1632d0a193b3190,25,25),(0x1b8f53e8f79cc793e264,25,41),(0x9fa2dd2140de545132874,25,44),(0x1106886217196949fd43e8,26,34),(0x31974ba975ba2a52877fc,26,44),(0x2539c12984e19358a0a14,26,48),(0xb210a132cdf1457569238,26,56),(0x1272a9e420750378c8b9e,26,59),(0x10aee2e7eb0bc0de59e0,27,29),(0x576eb6684777f67f7bc40,28,61),(0x6f1973d56a6e9feafea1c,29,29),(0x4139ef486352d08ca5ec2,29,46),(0x17e7db3e7b12b07f7efe6,29,47),(0x6077706447a2caf48f9d4,29,54),(0x445ea405d96770229cade,29,61),(0x13f3327aff5bf4a9a9e7c,30,62),(0x1ce333254b89e8d6ebedc,31,34),(0x6889cfbb39eb4ac017e,31,62),(0x9f51298022509817f6c4,32,54),(0xe24ac999939d7fbdd954,32,62),(0x54c9d36730ca8e21cff86,33,48),(0x4d579dde0e6060675d79e,33,56),(0x673abdde455f761a18b5a,33,59),(0x22a8b13dacc204eadb318,33,60),(0x4ce2585724c68b5ae47a,34,38),(0x122944272bcbaa976691a,35,39),(0xe7573a5353ed4b54968e,35,42),(0x4b5575e6a41b4f168cb0,38,44),(0x756a5535f29ae43db53f,38,51),(0xcab3cb48e7d18d810ef0,38,57),(0x1349dbe38a2ac8b6e4a,39,39),(0xe6c721dcdd89e0adf7ec,39,44),(0xfd68ec550cfdaa273b40,39,52),(0xa7e7629afea280878cd3,39,58),(0x9a7409c7985efeacae83,40,57),(0x16698ebdec14b49af6740,40,59),(0x4e676320e13c2cb2c65d,40,61),(0x54b03f2d1a7e20b59bc,41,54),(0xc57cae1fa3e44d0710c6,42,62),(0x53a73239873e6f5a56711,44,45),(0x10feab515891d078d7233e,47,52),(0x13579485c4dde314dc2bba,52,60),(0x1938b76e454568a0ea91f,53,61)]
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
theorem conclusion : AffineWireTree.Solves t9478 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9478

namespace W113Vega13.C00.N9479
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9479
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9479.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x8533256b0d5318d0,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x13717f887e4f80e50,0x110010001102,[.raw 2 0x35f7f5f 21 0x13d020a3a0f39053814240219021606130a011411]⟩,⟨2,0x16c723ca674bb8aa4,0x110010002111,[.raw 2 0x35f7fd5 8 0x132020139020c04]⟩,⟨2,0x295190bfb179e7988,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13a020139020b04]⟩,⟨2,0x9352ecc39cf38ce94,0x21011000011,[.raw 2 0x3f75ff5 23 0x13502053a05380a301e22022102200218021102101413]⟩,⟨2,0xe35022abbafbb298,0x110020001101,[.raw 2 0x35fff5d 23 0x13d02053905300a2f021d081904180214021302101413]⟩,⟨2,0x2406b19e1de30da04,0x110012000011,[.raw 2 0x35f7ff5 23 0x13b020f39053805360534021a021802140411140c1413]⟩,⟨2,0x1b9431b6d4ba84728,0x110021000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0x56626cd88e595fec8,0x110101001012,[.raw 2 0x35ddf77 23 0x13302053e053d053a053805340a230a22041906180f13]⟩,⟨2,0x41f792ca6ede5cc34,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0xcb7a8d9d7467b18c,0x1120101011000,[.raw 2 0x17ddd7f 23 0x13002053c193a1439143605321e234622081b02182d13]⟩,⟨2,0xd0e1c2316d8a5b30,0x1001210111000,[.raw 2 0x1f7757f 19 0xa3b05390530052c0a22081802130f0f013402]⟩,⟨2,0x7c164bacc4fb4b98,0x1010010101102,[.raw 2 0x1df775f 18 0x13d013a013902240223020c0c013e020104]⟩,⟨2,0x1fc079ed91b717124,0x101201010001,[.raw 2 0x377ddfd 19 0x13e020536053014240a23021a06140210140f]⟩,⟨2,0x3d919a193416ca218,0x1010210101110,[.raw 2 0x1df7757 19 0x536053014240a23021a06140210140f013e02]⟩,⟨2,0x9e0ee8431aa338b8,0x1120100111100,[.raw 2 0x17df55f 23 0x53a05380a301e22022102200218021102101413013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9479.length) := [(0x8953968d19792bd70,1,13),(0x246c7e33469cb69548,1,16),(0xaf7c753e6e2e76a80,1,26),(0x1b5f8675734e9470a4,1,56),(0x47023fd7734479409c,1,58),(0xf0c752f355bb1bd68,15,34),(0x141de8635762754d4,16,16),(0x2a6e796f4f4999150,16,36),(0xec6c18b719134dbac,16,48),(0xb9f86ecba5f8f874c,16,54),(0x113d4aaaf6c44a8310,19,35),(0x16ba528df5d340dec0,22,59),(0x300c6ced979e9f6290,24,34),(0x1274b63d96d3fe0ae4,24,44),(0x3045d21ddde1c2a68,24,48),(0x72d09ba0de7b59194,24,51),(0x140614942c572760e6,24,54),(0x171fd36c1ecc1aed8c,25,34),(0xc56a9cdb0339ac320,25,35),(0x2e8a4c3c7c1f5724c,25,56),(0x6de096e1adb3b9c44,25,58),(0x1456b098ee16ef4df0,26,35),(0x1944cc258e7bb89260,26,48),(0xbf264cbcd8ad48ab0,26,58),(0x1249c15fd1c66f184,29,29),(0x17427e80a7a218c782,29,54),(0x66a4024c31b47a7bc,29,60),(0x204377045fe6bc6720,31,34),(0x6bc7edaa3a1967038,32,36),(0x80bf32b9e9ba36530,32,48),(0x37b42aa263e6057be,32,54),(0x84510a1d92a85b274,32,61),(0x95974001ba765d698,33,34),(0x168fc2beded5609ec,33,48),(0xcdab36bdc7c60b3a,34,40),(0x1a24fbb319a598876a,34,45),(0x24296d104e3738f932,34,50),(0x189ec09f7706594efa,34,59),(0xecdef4763307e6b10,35,62),(0x360f2d892c049fe0d0,36,48),(0x5c4711db50d0f98c4,36,61),(0x2584cc738a3b944e,38,44),(0x1fc1d644d32a3c,39,39),(0x2f07cc704ee848ca,39,44),(0x7381cbade8ac55ba,39,54),(0x8e3c25135d1d7dbe,39,57),(0x11961dfea7d491e2a,39,58),(0x521030bb86c5231a,40,44),(0x294ce7625a094d55d,44,44),(0x5aab3a0cce208ed06,44,45),(0xe8fd4481cecd85108,44,53),(0x64de50f063d9132c4,44,57),(0x6e631e72d66d25c6e,44,59),(0x16aebb7ddc54cb1f04,44,61),(0x1459e8e3b0883c280a,44,62),(0xbb962cd6e680cdf1b,47,54),(0xe4d3cd7b162d6fe10,47,58),(0x9be37c6b7733913d6,48,48),(0x2329646e10a4121384,48,51),(0x2a4a2d09d1881779a6,49,62),(0x72efcb1be3bac0e6c,50,50),(0x6edee29fc9dfed4d0,50,54),(0xd90ff5359034cb60,50,58),(0x22a6d19bcccb533e9a,51,59),(0x87f5b6051ddbc968,51,61),(0xb8dfd9532be241b3a,53,57),(0x6b21bfa389583a6a2,53,62),(0xb1ca58c04bf3eeda7,54,56),(0x1d2af02937388dc7de,54,58),(0x3a1349e524c7e4fbc,54,60),(0x171ae10549c7cfd0e,54,61),(0xe65bef391be8f8f8d,56,56),(0x9a27bb5d41f5c6252,57,57),(0x12cf2614cc4bb226c,57,61),(0x57d241d3c04aca063,61,61),(0xd042b0c31ff01cf8d,62,62)]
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
theorem conclusion : AffineWireTree.Solves t9479 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9479

namespace W113Vega13.C00.N9480
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9480
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9480.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x32dc0,0x110010002111,[.raw 2 0x35f7fd5 8 0x132020139020c04]⟩,⟨2,0x2071c,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x52f5c,0x21011000011,[.raw 2 0x3f75ff5 23 0x13502053a05380a301e22022102200218021102101413]⟩,⟨2,37253,0x110012000011,[.raw 2 0x35f7ff5 21 0x13b02053d05390538053605330418021604110f11]⟩,⟨2,85991,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13a020139020b04]⟩,⟨2,0x2ae3b,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,8251,0x1001210111000,[.raw 2 0x1f7757f 19 0xa3b05390530052c0a22081802130f0f013402]⟩,⟨2,11814,0x1120100111100,[.raw 2 0x17df55f 23 0x53a05380a301e22022102200218021102101413013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9480.length) := [(6040,0,0),(12203,0,1),(12149,0,2),(12157,0,3),(12049,0,4),(12011,0,5),(12025,0,6),(12060,0,7),(12131,0,8),(11995,0,9),(12111,0,10),(12191,0,11),(12247,0,12),(5984,1,1),(11976,1,2),(11948,1,3),(12159,1,4),(12194,1,5),(12180,1,6),(12173,1,7),(11733,1,8),(12171,1,9),(12076,1,10),(11946,1,11),(11828,1,12),(0xa7a3d,1,24),(0x416c3,1,29),(0x63f8f,1,47),(0x326153,1,50),(0x137571,1,52),(0x19c460,1,54),(0x13f4ef,1,56),(5972,2,2),(11922,2,3),(12094,2,4),(12161,2,5),(12171,2,6),(12143,2,7),(11918,2,8),(12224,2,9),(12084,2,10),(11952,2,11),(11810,2,12),(0x26e460,2,61),(5958,3,3),(12106,3,4),(12157,3,5),(12183,3,6),(12119,3,7),(11928,3,8),(12236,3,9),(12068,3,10),(11956,3,11),(11786,3,12),(5932,4,4),(11905,4,5),(11901,4,6),(12057,4,7),(12614,4,8),(12074,4,9),(12104,4,10),(12154,4,11),(12118,4,12),(5953,5,5),(11897,5,6),(12007,5,7),(12628,5,8),(12010,5,9),(12094,5,10),(12194,5,11),(12234,5,12),(5940,6,6),(12065,6,7),(12610,6,8),(11988,6,9),(12100,6,10),(12182,6,11),(12234,6,12),(6015,7,7),(12251,7,8),(12007,7,9),(12107,7,10),(12131,7,11),(12175,7,12),(5262,8,8),(12252,8,9),(12010,8,10),(11794,8,11),(11770,8,12),(5963,9,9),(12096,9,10),(12204,9,11),(12322,9,12),(6048,10,10),(12042,10,11),(12040,10,12),(5977,11,11),(11844,11,12),(0x2fa8e7,11,44),(56613,11,54),(5778,12,12),(0x2472b,14,61),(0x74aa2,15,34),(29920,17,59),(0x8adda,17,61),(0x1a7d2,19,29),(0x5f42f,19,59),(0x1c69c,19,60),(0x3ef84,24,34),(91216,24,35),(4079,24,39),(0x102cd8,24,44),(0x75fdf,24,51),(0x24bb1,24,52),(0x63047,24,54),(21739,24,61),(0x1ce876,25,34),(0x1e588,25,35),(0x6f2fc,25,44),(0xf2f15,26,34),(0x2b606,26,48),(0x5293b,26,59),(53002,26,60),(25101,27,61),(0x37682,29,58),(4204,29,60),(0x11b546,30,34),(0x1aaaf,32,34),(0x3da4c,32,50),(0x35f8c,33,34),(0x60bb6e,34,36),(0x62b0c,34,46),(0x9c6e3,34,50),(72410,34,54),(0x16ee58,34,56),(0x3034cf,35,44),(0x2578ec,35,48),(0x63bee,35,55),(0x99d62,35,59),(10272,36,39),(0x5b43e9,36,48),(0x10612a,36,50),(0xf53d0,36,58),(0x15370f,44,44),(0x494d5,44,45),(0x20983,44,57),(0x1aea89,44,59),(0x77469,44,60),(60979,47,50),(0x15b1ac,47,58),(0x4f8ee,48,51),(0x85599,48,52),(0x76468,48,54),(0xe24bd,48,56),(0x112c6f,48,57),(18613,50,50),(0x96df6,50,52),(0xa1479,50,56),(0xca1a2,51,59),(0x52bf1,51,60),(0x14396e,52,58),(0x25b91d,52,59),(53752,54,56),(0xab308,54,58),(0x55227,54,61),(0xb6060,55,58),(0x1b565,56,58),(0x34a73,56,59),(0x205d76,57,59),(0xc2a8f,57,61),(97842,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(38455,![3,0,-2,-2,-1,0,0,0,-1,1,-3,4,2]),(1721,![14,-12,-21,-21,-17,-5,-5,6,26,18,0,-14,-40]),(1123,![5,-11,-8,-8,13,14,14,5,-40,7,-2,-10,-15])]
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
theorem conclusion : AffineWireTree.Solves t9480 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9480

namespace W113Vega13.C00.N9481
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9481
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9481.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x642513ba1a98b3fd709516,0x110201010001,[.raw 2 0x35fddfd 10 0x13702013c0209020106]⟩,⟨2,0x49d4c53db0331b4dc4e4c,0x1001210101100,[.raw 2 0x1f7775f 10 0x13c0209040137020104]⟩,⟨2,0x15b31b456ff8610e3e8e1e,0x1001210101110,[.raw 2 0x1f77757 10 0x13c0209020106013702]⟩,⟨2,0xdddf3bda187ab831417d0,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13a020139020b04]⟩,⟨2,0x3a35563bf75bc091e412bc,0x11012000011,[.raw 2 0x3d77ff5 14 0x13502013c01390138020b02010a]⟩,⟨2,0x39fc41255364879505b5c4,0x110010001112,[.raw 2 0x35f7f57 25 0x132020f3c0f3a14390a380a3705310a220419041302121915]⟩,⟨2,0xba0ff3d305ee21ed37ed0,0x110010002111,[.raw 2 0x35f7fd5 8 0x132020139020c04]⟩,⟨2,0x1582161b3bce747f21f7c0,0x1000210111100,[.raw 2 0x1ff755f 8 0x13c020404013102]⟩,⟨2,0x122a1c4837187643780bf0,0x1000120101100,[.raw 2 0x1fdf75f 25 0x13c021e3b05390532052e01260a230e1d0a1a0418040d2815]⟩,⟨2,0x2887cbba838f022ecde370,0x1000210101100,[.raw 2 0x1ff775f 22 0x13c02012a01290128012701261421461d141a01af11]⟩,⟨2,0x4a689cd52a23d2f9244cf0,0x111201000011,[.raw 2 0x357dff5 8 0x13102013c020404]⟩,⟨2,0x144da797dc29daccb5fd26,0x110021000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0x40909d297b73b2ec410e4e,0x110012000011,[.raw 2 0x35f7ff5 21 0x13b02053c053a0a39053802210219021404110f11]⟩,⟨2,0x1b239d0021536cdab507a6,0x1100120111100,[.raw 2 0x17df55f 10 0x13c020b020406013502]⟩,⟨2,0x83ebb4bd6c2e0cf9ae47a,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x38f9c65a228427e54d7d42,0x1021010001011,[.raw 2 0x1f77f75 19 0x12c020a3c0538052f14230220061d02180a0f]⟩,⟨2,0x47f917ef33e4abfdb4a10e,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x42ca8c94426895d3af36c8,0x110201010011,[.raw 2 0x35fddf5 10 0x137020104013c020904]⟩,⟨2,0x20b1f34550a9efd2d3dac,0x11010200011,[.raw 2 0x3d77ff5 16 0x135022204013c01390138020b02010a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9481.length) := [(0x657bbcabb0d5596259459e,1,39),(0x36cf5938a733312da3c700,13,26),(0x1ad048ba42c18bb37889a4,14,14),(0x71be34fabc6fdeabe10e5e,14,44),(0x508c43bcc12b1607a3570,14,56),(0x58de59fdb176fd0c05240c,14,58),(0x9ca5057ecbfcfff7dd0e6,15,50),(0xe0561e8f418ef9032de3e2,15,51),(0x3115e326ba0cd709940460,15,52),(0x7404357b11cc66f54ad798,15,60),(0x2cb554dd3d52661eb3bc6c,16,26),(0x12d57b93dd0e241f1d3dc0,16,33),(0x28c4a95ad791c0ce5fd2b6,16,50),(0xb2e8534d8c2fa52c355100,16,56),(0x340b5691d5453552db52d0,17,17),(0x1396699e62da4d3288c28,17,39),(0x13b1786fdb70e078613e04,18,29),(0xa348423dcb2901de3b2514,18,48),(0x46c4a24af2f774f359a574,18,56),(0x1999bf1fb026c71fb05050,19,25),(0x3094f8cc238422897f32c0,19,26),(0xbfc0234bc77a5739d47bac,19,29),(0x12d4cfa22c74fafbd9a1890,19,35),(0x7ddbde71ea073619fe5778,19,56),(0x7a5e535f34209960081b26,20,60),(0x652746bc2c31df3308ef6c,21,59),(0x6a5b6f0d698f954dfe34e,22,56),(0x9c942f66b5000a23e28610,22,59),(0x62dcb0d5fdbbe817125898,23,44),(0xc4bd0c91282efd1bf2d98,23,59),(0x4241a05ec3482b53e1b768,25,44),(0x1c86de58c5cf4854295da2c,26,35),(0x4772870cfde14e4942f49a,26,56),(0x6e89c57f8952f105ed94e0,27,29),(0x10d88dada25056765595a4,27,35),(0x1f04920e13764d70c9de9c,28,29),(0x1bf9df34683fc9cdebb6a4,28,59),(0xb128229363642b2bfb5e2,29,42),(0x13e2f02fcb5253c0f0e57c,29,57),(0x1c82b78952b1a2a2e0ff32,31,59),(0x314672260d883dcc36a970,32,33),(0xdca0218cb2b91c1414100,32,50),(0xca231692f26a8e9deaf36,32,51),(0x19c0aeb90abf3a58645a8e0,33,35),(0x528aafb28da3693e398664,33,50),(0xc0711d7594fe3f2ce1c922,33,56),(0xcea98ff0165be6234417a8,33,59),(0x2f4f13e1a3107e99d8377c,35,38),(0x8275d63b63ec0d81c90a0,35,39),(0x4a8101535b0f4833262f3e,35,40),(0x1e28bc04d9ef9542278116,35,41),(0x22fb756c12d72b9a034286,35,42),(0x80f859358312b6a61d5ba,38,44),(0x599ae951bb7174ef866df,38,57),(0x47bab762dc2cb07ee69fc0,38,60),(0x5bbf463ecc1432312cc1,39,39),(0x1df37fb41205bdbcd2df8,39,57),(0x103a558feab827b7466c50,39,58),(0xa4a311f460e4a4b1ec3ee,40,44),(0xbfd40087faf2252cc76e5,40,54),(0x14b66ebbdf5ca6ba14149,40,56),(0x3b255be39e769f8c943b4,40,57),(0xd82d2773259123fc50029,40,59),(0x611d097018888527ecee2,41,50),(0x635e42f97eb3816e21401,41,57),(0x2ab1a3711f45a78d3d840e,41,60),(0xc14b420786c12e0250315,42,54),(0x133c122259d1c35345b3f,42,56),(0x1d6df577cbeae9969705c,42,59),(0x857c4de4e57f9b8c082c0,53,53),(0xcc7ff564676eecf26c43d5,54,54),(0xf302af41c62ea672629d88,55,55),(0x197f18d7fd4a68d3a63dd7,56,56)]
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
theorem conclusion : AffineWireTree.Solves t9481 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9481

namespace W113Vega13.C00.N9482
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9482
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9482.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x240724566a4a00cff0,0x12011000011,[.raw 2 0x3df5ff5 8 0x13502013b020b04]⟩,⟨2,0xcd22243b992aa98d4,0x21011000011,[.raw 2 0x3f75ff5 31 0x13502503b41380f323730018c2214200e1d041a041604121e100e0f01c319]⟩,⟨2,0x5eafa5070d527c978,0x112011000011,[.raw 2 0x35f5ff5 8 0x135020b04013b02]⟩,⟨2,0x10576a0557ab730a00,0x1120100111100,[.raw 2 0x17df55f 31 0x503b41380f323730018c2214200e1d041a041604121e100e0f01c319013502]⟩,⟨2,0x19761c1b45ca930638,0x110010002111,[.raw 2 0x35f7fd5 8 0x132020139020c04]⟩,⟨2,0xf26f2207414622b50,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0xb31af6fcc88b9a394,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0xd161761b9252c05e4,0x120101010001,[.raw 2 0x37dddfd 12 0x13702013b012f012c022308]⟩,⟨2,0x2419ca5a6b2a5f7f8,0x1021010101110,[.raw 2 0x1f77757 12 0x13b012f012c022308013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9482.length) := [(0x26866edc8c1e07ca40,1,13),(0x2aa7980b07b8c29860,1,14),(0x542fca82748deeb240,1,17),(0x279ce33992a7eb371c,1,18),(0x2c5d27c33db12e4844,1,19),(0x2dcebf2bb82b123df4,1,24),(0x205ae4559f0d7d22a4,1,25),(0x11e638efd343b296412,1,46),(0x15eb8f49e7a81a2a6,1,56),(0x1df6e44494e6426f68,11,29),(0xb5d4e84416fe28e930,11,59),(0x152736ad70f183c7c8,13,51),(0x42b0698cb161802108,15,34),(0x1cc4b7554f0d86f20,15,44),(0xe76b9b935ff4af22c,16,44),(0x12b8e612727432963a,16,48),(0x5b173aa4a150e43b6,16,50),(0x3ebab636ad6c226f50,16,54),(0x85994d02390df93c0,19,29),(0x2805eb28177bf1f2ce,19,50),(0xddb3e07606495ae50,19,56),(0x31e2185aaf6bbecd68,22,35),(0x269ac59e45127d004,22,48),(0x2447da028197deae20,23,35),(0xf7f52281e221a69e,23,48),(0x4f1e5889bf21625e00,24,34),(0x7eee6869166352d498,24,36),(0x1481350f966a023020,24,51),(0x1229f62b44afdbe10,24,57),(0x1f448966442ca5c,25,25),(0x62085abebd5ff05e4,25,26),(0x269d9a5d4be3514c8,25,29),(0x13a63f721de3da03088,25,34),(0x51be28eb33e45b068,25,44),(0x1c660090364f5ec902,25,48),(0x2018c1d9f2defcc45c,25,56),(0x56007eae7263713cda,25,59),(0x1fdb499d6fcf6c5590,26,48),(0x36b4fb57177d3fefd0,26,50),(0x240517cab1e87d70,29,29),(0x76199a59d47c18c520,29,36),(0xc0368eb7b57d8d200,29,47),(0x3d21dce2d6d1799d40,29,50),(0x27aff95ae2dbbeb1b4,29,55),(0x69cf421515988d8e78,30,34),(0x1348f656e72312e68,32,35),(0x553c25bd47290a5660,32,36),(0x105dd5a7c11e483186,32,48),(0x1519eefa16a669c76a8,34,36),(0x25b893c4229168fbc,34,40),(0x15fccd2e5769a53496c,34,50),(0x3ad4bbb5a9fff687c0,34,53),(0x1196c490db8d3b7096c,34,54),(0x107979d13e475e92424,35,48),(0x14cd8c91f90566f8470,35,51),(0x453b59db703d3ddebc,35,56),(0x10b25bc56f09a0aecfc,36,44),(0xfa49d5681c8bffc524,36,48),(0xaedb5b7760bcb2d32c,36,50),(0xa59b2c7ded2f526,39,39),(0x6c57cf412ac4f186,39,58),(0x6fa450b36323e02ba,39,59),(0x39f8f2c15a9ffc8b0,40,44),(0x7300b28ebd389593ef,44,50),(0x291309c0c6d16e79e2,44,53),(0x5ee180b0bd8cb8310,44,55),(0x406429d80c57ed2ebb,45,48),(0x669f21bcfcdd6be43c,47,51),(0x72113d7fd1551f8f62,47,52),(0x44831810b8de4d1cb4,47,58),(0x3da2d1793b56056e0c,47,59),(0x421dfb1cca7ee650fd,48,48),(0x20c6c6ad29ad95367f,48,51),(0xb484cdf112fb9d9be2,48,54),(0x2b181c8c26adee3b0c,48,57),(0x330380354526933eb8,50,50),(0x3cdb654efac5d2c742,51,56),(0x2aee9fab5b18b2fa2,51,58),(0x109c3c508d9cb4c6e7c,53,53),(0x6803421ba6ec435f88,54,54),(0x277f3552e9140bdf52,54,58),(0x18ee7b084f8e1e5470,56,56),(0x199af228f4b8c326c6,57,57)]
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
theorem conclusion : AffineWireTree.Solves t9482 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9482

namespace W113Vega13.C00.N9483
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9483
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9483.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x2d5b2,0x11012000011,[.raw 2 0x3d77ff5 21 0x135020a3a053805360a24021a061102100a0c1411]⟩,⟨2,0x28fd1,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02013a020204]⟩,⟨2,0x2f869,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,10682,0x1120100111100,[.raw 2 0x17df55f 25 0xa38053405320f30282202200418021402110a011915013502]⟩,⟨2,0x228cb,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,87711,0x110010002111,[.raw 2 0x35f7fd5 8 0x132020139020c04]⟩,⟨2,0x33b31,0x1100120111100,[.raw 2 0x17df55f 21 0x53a053805320a24021906180210140b0f11013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9483.length) := [(9933,0,0),(19328,0,1),(19129,0,2),(19715,0,3),(19695,0,4),(19124,0,5),(19181,0,6),(19072,0,7),(19131,0,8),(19430,0,9),(19823,0,10),(19884,0,11),(20258,0,12),(9785,1,1),(19536,1,2),(19298,1,3),(19379,1,4),(19536,1,5),(19560,1,6),(19565,1,7),(19534,1,8),(19586,1,9),(19176,1,10),(19415,1,11),(19133,1,12),(0x2e217,1,16),(0x149dfc,1,17),(0x609e2,1,24),(3014,1,39),(0x4f65a,1,47),(0x89540,1,52),(0x1fca34,1,54),(0x3ddc4e,1,56),(0x1cc646,1,58),(9937,2,2),(19126,2,3),(19216,2,4),(19576,2,5),(19570,2,6),(19579,2,7),(19893,2,8),(19422,2,9),(19291,2,10),(19153,2,11),(18897,2,12),(9949,3,3),(19554,3,4),(19184,3,5),(19102,3,6),(19381,3,7),(19313,3,8),(19424,3,9),(19571,3,10),(19795,3,11),(19907,3,12),(9779,4,4),(19445,4,5),(19368,4,6),(19383,4,7),(19172,4,8),(19503,4,9),(19378,4,10),(19681,4,11),(19759,4,12),(0x4d9ae0,4,34),(9927,5,5),(19843,5,6),(19660,5,7),(19402,5,8),(19495,5,9),(19051,5,10),(18964,5,11),(18804,5,12),(9934,6,6),(19674,6,7),(19384,6,8),(19523,6,9),(19065,6,10),(18983,6,11),(18790,6,12),(9840,7,7),(19464,7,8),(19405,7,9),(19238,7,10),(19056,7,11),(18884,7,12),(10008,8,8),(19307,8,9),(19616,8,10),(19337,8,11),(19206,8,12),(9768,9,9),(19323,9,10),(19530,9,11),(19445,9,12),(9950,10,10),(19757,10,11),(20022,10,12),(10105,11,11),(20290,11,12),(0x62615,11,57),(10369,12,12),(0x2d635,12,29),(0xedac2,12,57),(0x6d0bc,16,57),(26615,19,29),(0x71481,20,34),(0x1a463,20,58),(0x29d3c,24,34),(0x1a5b6,24,44),(11061,24,48),(0x27fdd,24,49),(0x8ad1f,24,51),(8727,24,58),(1647,25,25),(0x12591d,25,34),(0x1780cb,25,44),(0x1a829,25,53),(0x4041a,25,54),(86796,25,57),(0x14b4c9,26,34),(0x751fe,26,48),(0xb3345,29,36),(982,29,39),(872,29,42),(95063,29,50),(0x51d47,29,52),(0xab601,29,58),(0x6a624,30,34),(77055,32,58),(0x224415,34,36),(0x64f12,34,44),(0xb61cf,34,47),(0x1a0c78,34,48),(0x3887d1,34,50),(0xa8b64,34,54),(0x16cd32,34,58),(0x4afa58,35,36),(0x1b6454,35,44),(0x60862,35,57),(0xaf1e8,35,58),(0x200962,36,47),(0x1cd155,36,48),(0x87043,36,56),(36124,39,54),(0xc2cf9,44,44),(0x150677,44,47),(0x100e3f,44,48),(0x1b9b98,44,50),(0x3922f,44,53),(0x2e710,44,54),(0x18ddc4,44,58),(71865,47,52),(0xcd2e6,48,50),(0xc0c65,48,56),(0x757a2,48,58),(0x1eb0e,50,50),(0x1d1289,50,52),(38799,50,54),(0x51ac7,51,54),(0xdbd17,53,54),(0x2a365,54,54),(0x60c0f,54,58),(16569,56,56),(0x130d65,56,58),(0x1ca879,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(8301,![4,-3,-2,-2,-2,-1,-1,2,2,2,-2,1,-2]),(236,![40,-26,-19,-21,-21,-9,-9,22,19,17,-23,11,-18]),(0x1888d,![1,-4,-2,0,-1,1,1,0,-1,-2,3,-4,1]),(527,![8,-38,-18,-4,-6,11,11,4,-8,-23,28,-40,7]),(63847,![1,0,-3,0,2,2,2,0,-4,1,-2,0,0]),(2222,![8,3,-25,4,20,16,16,2,-40,12,-23,0,-2]),(1755,![11,-1,18,-40,6,10,10,-22,-2,8,1,1,15]),(623,![24,-8,-17,16,9,-20,-20,-16,-8,0,18,27,40]),(55839,![1,3,1,-1,-3,-2,-2,4,-2,3,1,-4,4])]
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
theorem conclusion : AffineWireTree.Solves t9483 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9483

namespace W113Vega13.C00.N9486
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9486
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9486.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x70f4634fc7757dcc,0x110021000111,[.raw 2 0x35fdfd5 29 0x12e02053a323814372d301e2d052c0a251e22081924180213040d7d19]⟩,⟨2,0xf052ba3799d90432,0x10012000111,[.raw 2 0x3df7fd5 25 0x1360223380537233005252823021804130c121811080d6415]⟩,⟨2,0x18225bb143d0b6588,0x110201010001,[.raw 2 0x35fddfd 23 0x1370205390f3805360534021a021804110210140c1413]⟩,⟨2,0x3d0305f4cf8ca8e5a,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x8b86a3a8866f4336,0x110201000111,[.raw 2 0x35fdfd5 29 0x13402053a323814372d301e2d052c0a251e22081924180213040d7d19]⟩,⟨2,0x11697cddb9e7c6be4,0x1001210111000,[.raw 2 0x1f7757f 29 0x53a323814372d301e2d052c0a251e22081924180213040d7d19013402]⟩,⟨2,0x4b5a2df2e933fb622,0x21011000011,[.raw 2 0x3f75ff5 23 0x13502053a05390a301e2202210420021802110a0c1413]⟩,⟨2,0x3d09535727b6bed14,0x1110020000111,[.raw 2 0x15fffd5 25 0x13a020a380a3705360535053205300a230219041804110a15]⟩,⟨2,0x907a1b8b3691c652,0x1120100111100,[.raw 2 0x17df55f 23 0x53a05390a301e2202210420021802110a0c1413013502]⟩,⟨2,0x2e659358d4c5c929e,0x120101010001,[.raw 2 0x37dddfd 27 0x1370219390f38053605320f30282302200218021404110a011917]⟩,⟨2,0x50b0b0bf005bda46,0x1001210101110,[.raw 2 0x1f77757 23 0x5390f3805360534021a021804110210140c1413013702]⟩,⟨2,0x2109fef06a8a29a10,0x1021010101110,[.raw 2 0x1f77757 27 0x19390f38053605320f30282302200218021404110a011917013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9486.length) := [(0x1ecba03e2668c4b254,1,17),(0x5bd8b1f26389a9964,1,33),(0x1070c4a086dc128d8,13,34),(0xa39e84f76c6f1ac8,13,56),(0x151e296d852872408,15,58),(0x59c8fa267633f9c0,16,17),(0x9e11ef19d78c3b39a,16,58),(0xbd4da7b188901b10,17,20),(0x2c71c6eb157aa0874,17,29),(0x88c2a0d4d616f6da8,17,34),(0x89d98e8fe7f6813c,17,39),(0x36f0b617f1174bdc2,17,58),(0x1464651c04ffb2bd8c,18,35),(0x3fd9286dd6c43b4bc,18,44),(0xb8466e2d73252f7e6,18,48),(0x3d325a10a2637a802,18,53),(0x3e9f95a920a847a82,20,54),(0x6d801223cbf23e60c,20,56),(0x11b67a4dfb0af42b7c,22,35),(0x493af62032063629a,22,48),(0x8aed36f6a4a2a0f22,22,56),(0x497e99be90aeafa,23,48),(0x13a96cedbdfd6ac84,24,24),(0xb5e5303e435b7adc,24,36),(0xc4fe38eee827ce36,24,47),(0x34a365f1a8e4c4286,24,48),(0x4e856d979f883d5c6,24,56),(0x3c2dced09f7151fac,25,26),(0x896d2fd969116e88,25,29),(0x6e4f6c26d63ad3d0,25,33),(0x38420ec9dd1d882e6,25,44),(0xeea041173b8218d8,25,51),(0xbe689f97d82cbc918,26,35),(0x5628bdd33c1acb0fa,26,48),(0x2b70cdf8fdb4d83c8,26,55),(0x89f29f5b74ab8ce,26,56),(0xa93c6e634c222b540,26,58),(0x79a2f12634697dce,27,56),(0x1168bd13deb7861c4,28,54),(0xe3bd7457f8482c9c,29,29),(0x127b2ddd545bed0790,29,46),(0x53d323ddc12b927ba,29,55),(0x5010eca94d34714ee,29,56),(0x84d836bdbda844284,31,35),(0x39f66f10b7c84803c,31,48),(0x1772bfcb33c88c788,31,58),(0x2775b596e977af688,32,32),(0x1add78cf719c557f00,32,36),(0x159fdf97978a25c58,32,48),(0x28a9f337634b90f96,32,54),(0x3a941bc1f5ec15cc8,32,58),(0x27a91075a40845e7c,33,36),(0x1b484e642e561b9e6,33,47),(0xadfa8f2f68fc7a86,33,55),(0x1de6c6e2aed146e0,33,58),(0x299d4bb05dc03d96,34,38),(0x2d33323a57e89476ec,34,46),(0xf32eb38f65dd255dc,34,47),(0x6353d856a8444934,35,39),(0x12493bccea7690e06,35,40),(0x1fa9bff1e7db7a202c,36,48),(0x535d4100f66a4979,38,56),(0x128166498ad4e5342,39,54),(0x9957fe0d8c7275ac,39,57),(0x4618776cca19fc41,40,44),(0x66f28282088a7efb,40,56),(0x414659098781fb41,41,56),(0x1bf3b785cff172be,42,56),(0x2b6a77646f599c71d,44,46),(0x9d11d8db75037a97d,44,53),(0x1b8fac8358b705263,44,54),(0x23be4620f23b4364a,45,53),(0xfbd242ceb773744f4,45,55),(0x77f0b7877413c3927,47,52),(0x11cf1a991a62ab6c95,47,57),(0xa8b58faac40bc04cd,48,54),(0xf22b6426d762c43be,50,50),(0x81d43c2f225cd66f1,50,55),(0x1b72501048697d1cd,50,58),(0x2d5ea037e8dc5e2da,53,53)]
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
theorem conclusion : AffineWireTree.Solves t9486 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9486

namespace W113Vega13.C00.N9487
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9487
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9487.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x3e43c,0x21011000011,[.raw 2 0x3f75ff5 10 0x1350201300222020206]⟩,⟨2,97214,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,49794,0x1001210111000,[.raw 2 0x1f7757f 25 0x23380f371930142d0525142204191618040d140c5015013402]⟩,⟨2,0x1d19c,0x110010002111,[.raw 2 0x35f7fd5 8 0x13202013a020c04]⟩,⟨2,24572,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,298,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13902013a020b04]⟩,⟨2,95318,0x1110010002111,[.raw 2 0x15f7fd5 8 0x132020c04013a02]⟩,⟨2,0x1b733,0x1120100111100,[.raw 2 0x17df55f 10 0x1300222020206013502]⟩,⟨2,0x222f3,0x120101010001,[.raw 2 0x37dddfd 27 0x1370219390f38053605320f30282302200218021404110a011917]⟩,⟨2,0x19e87,0x110201010001,[.raw 2 0x35fddfd 23 0x1370205390f3805360534021a021804110210140c1413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9487.length) := [(4880,0,0),(10537,0,1),(10418,0,2),(10518,0,3),(9336,0,4),(10066,0,5),(9726,0,6),(10309,0,7),(9952,0,8),(9765,0,9),(10230,0,10),(10435,0,11),(9387,0,12),(5171,1,1),(10114,1,2),(10373,1,3),(9694,1,4),(9852,1,5),(9513,1,6),(10345,1,7),(9633,1,8),(9584,1,9),(10409,1,10),(0x7865e4,1,11),(9281,1,12),(12899,1,14),(0x2e26ec,1,36),(4916,2,2),(10335,2,3),(9772,2,4),(9814,2,5),(9679,2,6),(10327,2,7),(9686,2,8),(9907,2,9),(10327,2,10),(10235,2,11),(9381,2,12),(5052,3,3),(9880,3,4),(9510,3,5),(9803,3,6),(10216,3,7),(9759,3,8),(9631,3,9),(10335,3,10),(10343,3,11),(9914,3,12),(5031,4,4),(10198,4,5),(10475,4,6),(9841,4,7),(10382,4,8),(10652,4,9),(9666,4,10),(9507,4,11),(10424,4,12),(4317,5,5),(10775,5,6),(10027,5,7),(10464,5,8),(10830,5,9),(9965,5,10),(9211,5,11),(11046,5,12),(5004,6,6),(9689,6,7),(10351,6,8),(10035,6,9),(9662,6,10),(9779,6,11),(10002,6,12),(5074,7,7),(9756,7,8),(9556,7,9),(10240,7,10),(10423,7,11),(9690,7,12),(4787,8,8),(10470,8,9),(9776,8,10),(9810,8,11),(10655,8,12),(4892,9,9),(9587,9,10),(9867,9,11),(10253,9,12),(5146,10,10),(10448,10,11),(9532,10,12),(5149,11,11),(9547,11,12),(0x7a9d7,11,26),(67667,11,33),(0xd07d3,11,50),(0x2b0fae,11,57),(0x444576,11,58),(4845,12,12),(0x1177fd,12,24),(0x599f4,12,29),(0x36e338,12,34),(0x37f6e0,12,35),(0x34bb4e,12,50),(61814,13,50),(212,14,29),(0x1ea0b,14,57),(47531,16,50),(0x503e5,17,34),(61751,17,35),(0x196fa,17,47),(0x325f5,17,48),(0x43bcc,17,54),(0x20f01,17,56),(0x219cf,18,29),(0xbf00f,18,35),(0x9a8c0,18,48),(60831,18,57),(0x294ab,19,50),(0x59b5c,24,34),(0xc965c,24,35),(0x94f49,24,36),(0x2cd7d,24,48),(0x85e37,24,56),(0x32d2b,25,44),(0x9006b,26,35),(0x2bdbd,26,48),(0x3a607,29,36),(16016,29,50),(53096,29,52),(0x1c9db,29,54),(16134,32,56),(0x21cd2,33,46),(0x34a7c3,34,35),(0x36191d,34,36),(725,34,39),(0x3e3344,34,46),(0xc5f76,34,48),(3826,34,50),(0xed133,34,54),(0xc54a1,34,56),(58213,35,35),(0x1f9b32,35,36),(0x33412a,35,51),(0x3b5f4f,36,48),(0x139de7,36,50),(0x4f073,36,57),(0xfb931,44,54),(0x55131,44,56),(0x11b1f2,46,57),(0x7c120,46,58),(0x340ae,47,50),(0x15a591,47,52),(0xf661c,47,58),(0x8594a,48,50),(0x32530,48,52),(0x1a754,48,56),(0xd0767,50,55),(0x83f54,50,56),(0x37753,51,53),(0x2f103,51,54),(0x5fd65,51,57),(0x5eefe,55,56),(0x1b9a17,56,57),(0xa835e,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(54353,![1,2,3,-1,4,0,-1,0,0,-3,-2,0,2]),(0x1a3ec,![4,1,-3,-2,2,-1,-1,0,0,3,-3,3,-3]),(436,![4,5,2,-6,-3,-40,9,6,18,8,4,-13,9]),(1510,![26,-22,-40,2,8,-10,-7,8,-11,17,7,-9,-24]),(1168,![35,-7,5,-22,39,8,-15,-14,5,-40,-2,11,8]),(1331,![20,7,5,-10,2,-30,19,1,-32,16,7,0,40]),(1176,![31,39,27,29,-35,-29,-29,27,-29,-32,32,39,-40])]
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
theorem conclusion : AffineWireTree.Solves t9487 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9487

namespace W113Vega13.C00.N9488
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9488
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9488.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,57729,0x11012000011,[.raw 2 0x3d77ff5 10 0x135020139020c020206]⟩,⟨2,93310,0x110201010001,[.raw 2 0x35fddfd 10 0x137020138020c020206]⟩,⟨2,0x2c3d5,0x110201000111,[.raw 2 0x35fdfd5 25 0x1340223380f371930142d0525142204191618040d140c5015]⟩,⟨2,0x3d840,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020139020204]⟩,⟨2,43579,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x413d1,0x1120100111100,[.raw 2 0x17df55f 10 0x1300222020206013502]⟩,⟨2,25819,0x1011010002111,[.raw 2 0x1d77fd5 8 0x12c020204013902]⟩,⟨2,79172,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9488.length) := [(5524,0,0),(10641,0,1),(10333,0,2),(10480,0,3),(10655,0,4),(10297,0,5),(10402,0,6),(9716,0,7),(10202,0,8),(11115,0,9),(9584,0,10),(11028,0,11),(9788,0,12),(5415,1,1),(10457,1,2),(10150,1,3),(11352,1,4),(9872,1,5),(10072,1,6),(10560,1,7),(10085,1,8),(10326,1,9),(9583,1,10),(10853,1,11),(0x9f5e6,1,12),(0xe888a,1,17),(0x7a72f,1,34),(0x20e561,1,52),(5207,2,2),(10201,2,3),(10699,2,4),(10136,2,5),(10201,2,6),(10583,2,7),(10253,2,8),(10130,2,9),(10185,2,10),(10373,2,11),(10796,2,12),(97178,2,19),(0x32f2e1,2,34),(0x1464ef,2,57),(5260,3,3),(10122,3,4),(10528,3,5),(10445,3,6),(10078,3,7),(10257,3,8),(10466,3,9),(10436,3,10),(10316,3,11),(10023,3,12),(5268,4,4),(9984,4,5),(10178,4,6),(9930,4,7),(10904,4,8),(11667,4,9),(9153,4,10),(11237,4,11),(9583,4,12),(5313,5,5),(10514,5,6),(10186,5,7),(10205,5,8),(10075,5,9),(10820,5,10),(10043,5,11),(10174,5,12),(5228,6,6),(10185,6,7),(10203,6,8),(10256,6,9),(10540,6,10),(10199,6,11),(10205,6,12),(5348,7,7),(10894,7,8),(10331,7,9),(10456,7,10),(10078,7,11),(10237,7,12),(4932,8,8),(9405,8,9),(10623,8,10),(10059,8,11),(11474,8,12),(4986,9,9),(9797,9,10),(10887,9,11),(11366,9,12),(5765,10,10),(9337,10,11),(9926,10,12),(5553,11,11),(10494,11,12),(0x3b82e,11,24),(49589,11,26),(4636,12,12),(0x58beb,12,24),(0x13684a,12,26),(0x6586a,12,29),(0x11a191,12,44),(0x1c07bb,12,48),(0x11b469,12,54),(0x1e4bb,14,29),(0x24d45,14,36),(0x83053,14,44),(71144,14,50),(0x44000,16,34),(0x3bdba,17,57),(50383,18,29),(61421,19,29),(90541,19,35),(0x2a382,19,54),(0x3a456,20,50),(0x1d7ed,24,34),(0x64a17,24,48),(98144,24,50),(0x95580,24,52),(0xc8ed5,24,56),(0x8fff0,25,44),(0x1c6c5e,26,34),(0x81efc,26,35),(0x5f246,26,48),(25745,26,52),(0x899d6,29,36),(0xcc4a0,29,50),(0x355fa,29,52),(0x9e4ca,29,57),(0x7634a,32,34),(71429,32,50),(0x497d4,32,57),(0x2ee22,33,34),(0x93b49,33,57),(0x3aed4,34,34),(0x3a2b0c,34,36),(0x15aaa7,34,48),(0x1adfa,34,57),(0x754a63,35,36),(0x306f69,35,57),(0x802de,36,44),(0x307d07,36,48),(0xd4e50,36,54),(11435,38,50),(20359,39,50),(3883,39,56),(0x2d992,44,45),(0x1911ff,44,50),(0xddcfa,44,54),(0x42436,44,55),(0x25c73a,44,57),(0x33b2a,45,48),(0x74730,47,56),(0x47406,49,54),(0x67550,50,50),(0x45d80,50,52),(26670,50,53),(0x135d4d,50,54),(0x2d7d0,50,55),(0x862f1,52,52),(0xfb842,52,54),(44614,52,57),(0x144f54,53,56),(0x24a29,54,55),(0x11ad06,55,55),(0x1562ad,55,56),(46157,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(73608,![2,-3,-2,-2,-1,-1,0,4,0,1,-1,2,-1]),(931,![24,25,5,-3,33,-14,-6,-8,-6,24,-40,32,5]),(227,![39,-29,-23,26,-5,24,19,-40,-30,10,7,8,-29]),(330,![11,-15,-9,4,29,-2,-1,10,-30,-32,7,-3,40]),(355,![16,5,19,-40,0,-1,22,-11,-3,-16,7,-1,-6])]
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
theorem conclusion : AffineWireTree.Solves t9488 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9488

namespace W113Vega13.C00.N9490
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9490
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9490.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x4d2377a9e19a8446,0x11021000011,[.raw 2 0x3d7dff5 21 0x13502013801320130012e062404230218060b0411]⟩,⟨2,0x1864819ce7edf8aa0,0x11012000011,[.raw 2 0x3d77ff5 21 0x1350205380536053205301e241423021808111411]⟩,⟨2,0xc1fee7ea5a8c8f26,0x111021000011,[.raw 2 0x357dff5 21 0x135020b040138013601320130062404230218040f]⟩,⟨2,0x749358c5a7a06d80,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0xa77d5b37028027c2,0x111201000011,[.raw 2 0x357dff5 19 0x131020138013601320130062404230218040f]⟩,⟨2,0xdc52f34ff40988e0,0x1001010101120,[.raw 2 0x1f7775f 23 0x13702053805360532053014240a220220061d02191413]⟩,⟨2,0xa7996081a82ac29a,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x928ec573b4a4eb76,0x110101010021,[.raw 2 0x35dddfd 23 0x53805360532053014240a220220061d02191413013702]⟩,⟨2,0x14bc194c28c6f7fa,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0xc7e16b340367a184,0x20011000111,[.raw 2 0x3ff5fd5 10 0x1360201300222020906]⟩,⟨2,0x7f7fc0cf50c133e8,0x10110121100,[.raw 2 0x3dd775f 23 0x5360a35053205300a241422042006180a040f13013802]⟩,⟨2,0x33413a1f273f811a,0x11010200011,[.raw 2 0x3d77ff5 23 0x13502220405380536053205301e241423021808111411]⟩,⟨2,0xa1be92598950ee8c,0x1100120111100,[.raw 2 0x17df55f 21 0x13801320130012e062404230218060b0411013502]⟩,⟨2,0x17280e00cb65786e,0x1121100111000,[.raw 2 0x175f57f 10 0x1300222020906013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9490.length) := [(0x23c38fe078eff61ac,11,29),(0x497a41b1f97eeaa4,12,32),(0x1c1f38107d5ec6b60,13,34),(0xd99073da1617bb72,13,50),(0x7b1d95bfbd62c6ea4,14,36),(0x218c05f47dd8d68a,14,50),(0x5b2ac546a84ff35a,14,51),(0x4cfc60163850fe86,14,55),(0x55f3115cc32a4c514,15,34),(0x1255e170d3ec0ae54,17,35),(0xbd9b36984b0a1414,17,49),(0x4b85057dab7cf46a2,17,51),(0x39407c5ce5cebd96e,17,55),(0xd9a701b24cde0d5c,18,24),(0x4748b4d93e49da04,18,32),(0x292ea037ada5fed80,18,35),(0xbd34acff21a1cf2e,18,48),(0x57b1448b6e795707e,18,53),(0x2f779f9a91aca72aa,18,56),(0x16fbf7905938c70c,19,56),(0x18633419c8cf97ab6,20,54),(0x92e164cc662d2f6,21,54),(0x7b5e6ca323dcf9198,22,35),(0x2fcd2b95620a27be4,22,36),(0x2b37f20023bcaea26,22,48),(0xe6df96884a3ae7c6,22,54),(0x1e82513efea3d410c,22,56),(0x51a70de66fad06220,23,34),(0xc4cc0a8884b53f64,24,24),(0x3ac9e553e0e8b4274,24,34),(0x44ec6b7737d97380,24,36),(0x3d6e8441465f6e0c,24,44),(0xbb754888dee952a6,24,49),(0x1691e857671970f4a,24,52),(0x1c048793744d09914,25,34),(0xe4309630969235fc,25,35),(0x1841e416a5f76ed6a,25,44),(0x111b7ffd48414b158,26,34),(0x3dcc39922d72f4ea,26,48),(0x127bba97fc2cd03b4,28,35),(0x724102e7603be31a,28,55),(0xb72f01cf0d57495b8,29,36),(0x56e7fbaa58c8e4a,29,42),(0xd2147847b8a677be,29,46),(0x31153e99d472bf742,29,56),(0x8039a2d68265caab0,31,34),(0x177fd16f00f5cedd8,32,35),(0xef6a6ab34ee13f9b4,32,36),(0x1b05ac3e864cdb122,32,48),(0xc333115f90a9db00,32,54),(0x2d55461f2d3f420fa,32,56),(0x1d7c9b181bbda16a0,33,34),(0x8b3600ba56b2875c,33,48),(0xc066a9b1c3477f8b8,35,55),(0x242532f0ac230d5854,36,44),(0x41ad640bb2533cd2a,36,48),(0xeff01373c12a2aaa,37,50),(0x9c2cad0d2015f88,38,51),(0x33db3b573fc2b24,42,52),(0xfca8f11bd57ffc5,42,54),(0x14c07a80339b02181,44,45),(0x69c0f909464d36c1b,44,46),(0x934773c6118881d13,44,55),(0x11da287427095b7c1,45,45),(0x60f6be3e00ac3759f,45,48),(0x50726e0abe3c0abcd,45,51),(0x3bbc3d94b9a9d0d59,47,52),(0x4dc1bbd8318737701,48,48),(0x1c022d1cb36aef756,48,50),(0x77bb57981bb61439e,48,54),(0x12a7b1e67ca867a1c,49,55),(0x33cdb2566458996ee,49,56),(0x5c69ba940107baa46,50,50),(0x7ecdf4c0ab6bea94d,50,53),(0x2f7fd0af0494a243c,52,52),(0xf93c43a7bff064e89,53,53),(0x383257bc129016bcc,53,55),(0x5b8bc63fd7202d3db,56,56)]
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
theorem conclusion : AffineWireTree.Solves t9490 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9490

namespace W113Vega13.C00.N9494
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9494
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9494.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0xb5157092b22a024,0x1020010000111,[.raw 2 0x1ff7fd5 23 0x13b0205370a3505300a220420021d021802120a0b0a13]⟩,⟨2,0x12ddadefbc75a27e,0x21011000011,[.raw 2 0x3f75ff5 27 0x135020a3b05390f30282202210420021d021802160611020f1e17]⟩,⟨2,0x3b069b3739be4da,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x61b11c70afa3ef2,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x6348e0749c4e23e,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9494.length) := [(0xe73384418ae7458,1,32),(0x19b264c8a0ee0dc4,1,33),(0x20e437ea43c23f2,11,39),(0xa105ffda114e75e,13,55),(0x9726311b0b503c4,14,36),(0x6c2d2c3606740fc,14,55),(0x936623f96e91624,15,35),(0x225afcde113d1b70,15,36),(0xa62443a3a339986,15,50),(0x281a576fb9cd394,17,19),(0xd0fbaeba0be847c,17,25),(0x3829809bb38eac4,17,29),(0x305d1c44ade107e4,17,36),(0x14b2c679591cfa9c,17,47),(0x117b39680c4b08e0,17,55),(0x199259fd0bd576c8,17,59),(0x10a3f5eb5699e98,18,25),(0x26e657e8a9dbd1c,18,29),(0x41bf6ecc33ff964,18,48),(0x921a76659fbacd4,18,51),(0x2f5da29fef3def0,18,53),(0x59a94bcad61bd68,19,29),(0x3504861d7d92810,19,47),(0x2da2b1616a104da,19,52),(0x220d44e9a316de0,22,36),(0x3e7bff0663fcea4,22,58),(0x1059399ec6f6371c,24,29),(0x15fc9e0c54877754,24,34),(0x897429c653a7d82,24,50),(0xf0762c5dd91f5c,24,51),(0xb066a570af1f266,24,53),(0x384f9982b1ee0e8,24,55),(0x29866eab3a87dee,24,58),(0xd96d676b663b30,25,26),(0x21042ddd20be732,25,29),(0x20fc9219ef0e566,25,33),(0x778eecfc3d876964,25,34),(0x27f4feac3f1110a0,25,35),(0x2864d2f36feb265d,25,44),(0x253747e12de9482,25,48),(0xdf29d7e916dbe8,25,50),(0x13333648a11e7d0d,25,59),(0x24cc67b3731ad04,26,48),(0x7c29d70cac06078,26,55),(0xb2708daf5646698,26,58),(0x6a818419ead97b0,29,29),(0x63d9238af7d6080,29,31),(0x34b45428ec36424e,29,46),(0xbeaa7cd84ca126a,29,54),(0xebdad81795c3004,31,34),(0x1311d3e05da6a88,32,32),(0x23ab3a8c58bdf324,32,34),(0xc1ee98822c39f38,32,35),(0x4fdeed6b42f8006,32,58),(0x380405b5a2c4d65c,33,35),(0x1c4438a36c13c696,33,48),(0x37146e76896e38e,34,40),(0x569a99ad367522a4,34,50),(0x1f20aa212f813b36,34,54),(0x19e7711e6921d758,34,56),(0x24065899cec066de,34,58),(0x3c15cd4988aa03a2,35,48),(0x80dd3a5c1f894e,36,42),(0x5e62649a58cf3a24,36,48),(0xa57f3dc0ac28e1ee,36,59),(0x19e9b1e7f2a6b5,38,55),(0x49b363ff5fb9f9,41,50),(0xd5047e17fad5ab,42,58),(0x2225332d83296ac8,44,50),(0x4ec9bef94f9c51b,45,50),(0xb5a535816fa4a57,45,51),(0x64c8ee369c9c0b,45,53),(0x2836d8afb396544d,46,55),(0xcb77b5e2e3837d8,47,49),(0x285689ac8930ecd1,47,52),(0xaa2c58076bf5d0b,48,50),(0x14c4cb6409c209c2,48,54),(0xfdc277e862135b4,48,59),(0x279ffb9bab0498c2,49,53),(0xed34c51fd2b576e,50,58),(0x1fce538380276ca4,53,53),(0x18dfa878daf5d33d,54,55),(0x1a4404246e438cea,56,58),(0x2149225d19f47e7a,57,57),(0x125f1b98d5ac63a9,57,59),(0x17dbe4b6763bbf4b,59,59)]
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
theorem conclusion : AffineWireTree.Solves t9494 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9494

namespace W113Vega13.C00.N9496
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9496
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9496.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x2fffd,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13902013b02]⟩,⟨2,0x3bbab,0x21011000011,[.raw 2 0x3f75ff5 10 0x1350201300222020206]⟩,⟨2,0x3bed0,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x33fc9,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x187ff,0x1120100111100,[.raw 2 0x17df55f 10 0x1300222020206013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9496.length) := [(3028,0,0),(6570,0,1),(5767,0,2),(4842,0,3),(6202,0,4),(5042,0,5),(5106,0,6),(4490,0,7),(5071,0,8),(5320,0,9),(4581,0,10),(4237,0,11),(5817,0,12),(0x98f33,0,29),(3152,1,1),(4875,1,2),(4206,1,3),(4834,1,4),(4890,1,5),(4956,1,6),(5284,1,7),(4219,1,8),(6546,1,9),(4591,1,10),(5661,1,11),(4341,1,12),(2066,2,2),(4804,2,3),(4017,2,4),(5025,2,5),(5010,2,6),(5928,2,7),(3910,2,8),(6365,2,9),(5063,2,10),(6908,2,11),(3706,2,12),(0x35c32,2,29),(0xe43d5,2,48),(0x705484,2,55),(0x234c4f,2,60),(2773,3,3),(5764,3,4),(6151,3,5),(6109,3,6),(4434,3,7),(5243,3,8),(3762,3,9),(5040,3,10),(5037,3,11),(7190,3,12),(2434,4,4),(5317,4,5),(5281,4,6),(5270,4,7),(4505,4,8),(5288,4,9),(4579,4,10),(5913,4,11),(5047,4,12),(2454,5,5),(4824,5,6),(5386,5,7),(5482,5,8),(4915,5,9),(5131,5,10),(4966,5,11),(5112,5,12),(2424,6,6),(5371,6,7),(5468,6,8),(4906,6,9),(5140,6,10),(4983,6,11),(5055,6,12),(2453,7,7),(5603,7,8),(5003,7,9),(5566,7,10),(4705,7,11),(5632,7,12),(2117,8,8),(5921,8,9),(5292,8,10),(6394,8,11),(3898,8,12),(2880,9,9),(5239,9,10),(4084,9,11),(4703,9,12),(0x88248,9,29),(2795,10,10),(5524,10,11),(4871,10,12),(2096,11,11),(6268,11,12),(2313,12,12),(0x15e007,12,48),(0x375cf,15,34),(0x36f87,17,29),(0x41359,17,34),(0xf1507,17,36),(36397,17,48),(0x4186a,17,54),(0x4a8ce,17,55),(0x39760,17,57),(0x31e9c,17,60),(0x47111,19,35),(88305,22,48),(0x10fe26,24,34),(25633,24,36),(0xa78c1,24,44),(0x11d70b,24,52),(46176,24,55),(0x65f45,24,57),(0x16f1d2,25,34),(83401,25,35),(0x60d37,25,44),(0x7897d,26,34),(0x131b64,26,35),(0xea505,26,48),(99239,26,55),(13825,28,29),(0x7599a,29,35),(0x438ae,29,50),(0xe45e8,29,52),(0x2027c,29,56),(0x6512e,30,34),(0xf562d,32,34),(0xd7244,32,36),(0x2e9eb,32,48),(60209,32,55),(39586,32,60),(0x8795d,33,48),(74905,33,53),(59560,33,55),(20260,34,38),(0x182f5c,34,45),(0x1af818,34,48),(0x34bb7e,34,50),(0x149155,34,54),(0x68006,34,55),(0xef964,35,48),(0x16bf34,35,51),(0x106922,36,44),(0x367987,36,57),(61054,44,44),(0xa8bb8,44,45),(0xd7503,44,55),(0x35cba2,44,60),(0x67d83,45,55),(0x6c690,47,52),(0x482dd,48,52),(0x2eef6,49,54),(94139,50,54),(25023,50,55),(14239,51,54),(0x9d921,52,53),(0x643af,52,54),(0x57523,52,56),(0x147f3f,52,57),(0x3ca10,52,58),(0x3102a,52,60),(0x77141,54,57),(0x415f0,54,58),(62062,55,57),(0x2c0f8,56,56),(0xf59b9,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(232,![24,28,-6,39,40,-8,-8,-3,-22,-26,-27,0,-13]),(590,![24,8,-2,-23,2,17,17,-14,15,-22,-19,-16,40]),(255,![17,-18,-40,22,-14,-3,-3,14,9,10,-3,-24,4]),(256,![14,-6,-28,-17,-3,15,15,-3,-40,18,-10,34,2]),(712,![24,32,2,-30,2,-6,-6,-4,13,40,-16,-20,-32]),(544,![40,18,-16,18,27,7,7,-16,-22,-17,-31,0,26]),(264,![23,-17,-40,22,-27,-7,-7,22,-14,15,-7,20,-29]),(325,![6,4,-13,15,2,-30,-30,15,40,28,-12,-36,28]),(1383,![23,40,15,-38,-8,-12,-12,6,-22,32,-1,3,-9])]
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
theorem conclusion : AffineWireTree.Solves t9496 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9496

namespace W113Vega13.C00.N9497
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9497
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9497.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0xa443c75c4e1d0b0,0x12011000011,[.raw 2 0x3df5ff5 10 0x13502013c013b013906]⟩,⟨2,0x57a12d5ace63c2a,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13902013b02]⟩,⟨2,0x1a53fd89f0bee2,0x112011000011,[.raw 2 0x35f5ff5 10 0x13b0139013506013c02]⟩,⟨2,0x270c093a45fb7f0,0x21011000011,[.raw 2 0x3f75ff5 29 0x135022d3c2d3928303c221620041d021a0616041302120210080f6419]⟩,⟨2,0x7b1ed61b7614afc,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x641cba05289cb68,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x121358c522399be,0x1110020000111,[.raw 2 0x15fffd5 25 0x13902193b053a05380a360a350530052d0a24041906181915]⟩,⟨2,0x3424d9db856e9da,0x1120100111100,[.raw 2 0x17df55f 29 0x2d3c2d3928303c221620041d021a0616041302120210080f6419013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9497.length) := [(0xbbcc7600d52b528,1,33),(0x194d2aff5fbed80,13,34),(0x458175c8de44906,13,51),(0xee5c9134e28d3f8,14,36),(0x3ec2a67e283b58,14,55),(0x80de1e3ee200c1e,15,51),(0x81e40f978e0ea6a,16,54),(0xd72443afceb7624,17,29),(0x1ae24fe0d303ddd2,17,55),(0x403dd55fb3a0d0,19,25),(0x43a252a80c7f8a4,20,36),(0x5f01e2cbdadf748,20,54),(0x273e6fe77c8abcc,24,29),(0x6a612e1286a3092,24,51),(0x3cc15d3f15bdb6e,24,55),(0x133d1bcdef47817c,24,57),(0x5588b064d981eec,25,26),(0x2087e31ae9eb0c,25,29),(0x3158b61de8d5fac0,25,34),(0x284b50ecb2371ce4,25,35),(0x148fe7d9284651c6,25,44),(0xa2773db9fbec344,25,48),(0x1378b946bd87ffde,25,51),(0x10d08b62f734ab5e,25,57),(0x1843fb884e6c15dc,25,60),(0x140943d8f4eae40c,26,35),(0x5b66d80f713d872,26,48),(0x6a9e1ed7497f894,26,55),(0xac90512111ec98,27,55),(0x5d02c7336a83d5a,27,57),(0x4793039bec237d4,29,29),(0x11864a526fc13f7e,29,46),(0x72609542f7c2662,29,47),(0x78194f6cd6a9d0c,29,52),(0xdcf1cc311b5e6e0,29,54),(0x324a11cf36c5f740,32,34),(0xa7262ec5e2b398,32,35),(0xa7d49abe245ec96,32,48),(0x8a418308ce0ae6c,32,54),(0xc1536caa8a2858a,32,55),(0x17cd58ae198912f0,33,34),(0x3dd4775b0684c0c,33,35),(0xb4d4a594e381ad6,33,48),(0x175e6574627aaee,34,38),(0x110b902308d6162,34,40),(0x81d8508ad5a1af80,34,45),(0x6ea3afa1abe0e61a,34,53),(0x80fceb6fe65c6c18,34,58),(0x3daa59b792901e98,35,48),(0x14a9f5ea1260aac,36,38),(0x11dc3d7996861a2,36,42),(0xf66e48a8fb64544,36,48),(0xb0b17df7403126e,36,57),(0x3ffae7643761e67c,36,60),(0xc446ec6ba4137b,38,55),(0xa780267351c18f,39,54),(0x336b79b5f0a0be,42,57),(0xb763eade435343a,44,45),(0xc5b387db2aad41a,44,48),(0xc140b044bf81f72,44,50),(0x13d319713bd78113,44,58),(0x278086797183f667,45,48),(0x94f1366d56ffe8a,45,51),(0xa2aec8816315c1c,47,52),(0x90361400229383,47,54),(0x1cfafae0d3069421,47,57),(0x2ae3d246ae10f47a,47,60),(0xb2dd51c4d668ee3,48,48),(0x1c2a1061e51015ab,48,51),(0x3883ecebd4429172,48,54),(0xa17dda1cc6f4083,50,50),(0x13cf39fff1e508ef,50,51),(0xc080abc082062a9,50,55),(0x267761ed6a322a6,51,59),(0x20b7f3682b01a9a,52,58),(0x4c0263dc02e3a491,53,53),(0x147c0b5474eb0bcc,53,56),(0xe69dcdb2162cb94,53,57),(0x10fe391fcb051607,54,54),(0x18cb5d40c6e69aea,55,57),(0x6c94539ec63aefd,56,58),(0x2847c43ce7cb7f25,57,57),(0x1f74cf6469de739,58,60)]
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
theorem conclusion : AffineWireTree.Solves t9497 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9497

namespace W113Vega13.C00.N9498
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9498
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9498.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x244f104f5a97789657c,0x21011000011,[.raw 2 0x3f75ff5 31 0x135020a3a1939053705341930052c3c2204210a20021d0818021404112d1b]⟩,⟨2,0x1ccdf7623ccd99953e8,0x10110201100,[.raw 2 0x3dd7f5f 10 0x13802013a020b020106]⟩,⟨2,0xa5be88387168ff28ce,0x20110101100,[.raw 2 0x3fd775f 27 0x138020f3a0f390f370a30052c0a23022102200a1d0211040d1e17]⟩,⟨2,0xb938f7109ba1486ff2,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x19e19857ef8c8f8c856,0x110010001112,[.raw 2 0x35f7f57 26 0x13202733a14340533012a5a24121d1418081708140812018715]⟩,⟨2,0xe797713d6ecc73fbe0,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x4c5e72e29aaf6c5ed6,0x1120010000111,[.raw 2 0x17f7fd5 25 0x13902053a053805370535053305300a230220041d04180a15]⟩,⟨2,0x1a398fda222b56ba37c,0x1001010201110,[.raw 2 0x1f77f57 27 0x13702143a0f3805300a2e052d1e240a230a220220081d1e0b1917]⟩,⟨2,0xbecf7ed37ad524ee0c,0x1120100111100,[.raw 2 0x17df55f 31 0xa3a1939053705341930052c3c2204210a20021d0818021404112d1b013502]⟩,⟨2,0x122ebe729286d5dc928,0x110201001011,[.raw 2 0x35fdf75 17 0x133020a3a05390a2f0a22021d08180f0d]⟩,⟨2,0xdbc3e3325734254914,0x1121001010011,[.raw 2 0x177ddf5 27 0xf3a0f390f370a30052c0a23022102200a1d0211040d1e17013802]⟩,⟨2,0x2b66bfe57c5d9f9c94,0x110101210001,[.raw 2 0x35dddfd 27 0x143a0f3805300a2e052d1e240a230a220220081d1e0b1917013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9498.length) := [(0x14dbacf8a374d4e8440,13,24),(0x1a8e19fa52c9fb6336,13,58),(0x240ea5fef31b82a04c0,15,48),(0x73e6ce9d9ed7f24102,15,58),(0xb5e7f1fc67f56e91d4,16,24),(0x4e50e24cf1bf56c060e,16,57),(0x10fcdd139327a2e0f0,17,19),(0x226b7d508a16f3ea868,17,25),(0x109ab0527a53055f160,17,32),(0x24e77419ed1bd2eca48,17,36),(0x7fa325b6ba7ee74978,17,55),(0x19f8ddd10932113bcf0,18,29),(0xae1c580c4d9284b890,18,32),(0x41ad8bfec1f89f7e76,19,57),(0x34d1b6d2d0fd0f03828,20,36),(0x144aad3a770e1fe7f50,20,47),(0xba9c7428e60b36c686,20,57),(0x5509176e1bfc5c5ac,21,48),(0x163ef2e8e99e4c53020,22,47),(0x18b8478ea5a495260ee,22,48),(0x3617228f5a8ff13f680,23,34),(0x26fa6fd406b359b266,23,48),(0x1553abfd0c81859450,24,25),(0x10a805e992dbda5bba8,24,29),(0x35bc71c154ab5bea80,24,32),(0x8ea18fe59aa66b5fa44,24,35),(0xfc7b7d1fb638813c4,24,39),(0x1282adfb213ee58be4,24,41),(0x3373d44b0de8ec1262a,24,48),(0x220f958e8d8a232b4a4,24,54),(0xe1570f95a8d28dd174,25,29),(0xa33300a0cd612b36ac,25,32),(0x8916fe3f411dc5f7a9c,25,34),(0x2bfe8cc6a3777785d3a,25,48),(0x2f9cfded6cf22598152,25,50),(0x32c4636d3717eb09a9a,25,55),(0x1c84bd99bae24e0e856,25,57),(0x26c83f9f5902bd29072,25,58),(0x304d76800343a80f8a8,26,50),(0x2712d6f311435ec854e,26,55),(0x6217f23af1c4ad11c0,26,57),(0x138725af206abbe1b44,27,29),(0x31090d194670aabc68,29,29),(0x7f0d2ec732cc6a8368,29,31),(0x3fbd04407f7845bc4c,29,36),(0x832078de3385a04a48a,29,47),(0x14208a0dc24f33df960,29,53),(0x337c58bcfe3f6f4bede,30,50),(0x30e9bc34c5d76a0b1e,30,55),(0x83aa390a9138f4aac,31,32),(0x2410ece558308fde5e8,31,34),(0x37e16525bc002e4d560,31,35),(0x5ce8f151e1e436294fc,31,58),(0x187d7be93efb63e5f40,32,32),(0xa8ddf0d6f25dcf28ab4,32,36),(0x4477905814e8188561a,32,50),(0x36749ae27ae205dfe8c,33,48),(0x8db07ab092063a11e54,33,57),(0x256e35b64681f3006,36,38),(0x32e91cccb83b384e76,36,42),(0x491526118aaa72d920,36,57),(0x2e456be98e46ff3050,38,50),(0x19eff760fc706788d2,38,54),(0x190de151c8aaf3aa76,38,56),(0x40d1d1304f9572c41b,40,48),(0xa2bcb45aebc5565efd,40,50),(0x374be2d988072fa3cc,40,56),(0xa6e80ac5d3d9d0b49,40,58),(0x107348838ff7f15408d,41,58),(0xae35371ea3540426446,47,52),(0x11a238fbe638c8fa3bc2,47,55),(0x9489918062336b6433,48,48),(0x30212b095f9f9bbd199,48,54),(0x4b93159dc4279035099,50,50),(0x1b898a10627e082cc54,50,53),(0xa6bd2805e2b558031a6,53,53),(0x47eba27d6e3a4bbc646,54,57),(0x4e85ccbd67d136f0d2,55,55),(0xbaaea5ea6fd92c26952,56,56),(0xbd0283835f43de9027,57,57)]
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
theorem conclusion : AffineWireTree.Solves t9498 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9498

namespace W113Vega13.C00.N9500
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9500
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9500.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,58410,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020139020c04]⟩,⟨2,0x4cba5,0x21011000011,[.raw 2 0x3f75ff5 10 0x1350201300222020206]⟩,⟨2,38765,0x10012000111,[.raw 2 0x3df7fd5 23 0x136020f390a370f30052d05250413021204111e0b2813]⟩,⟨2,60618,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,30894,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,7639,0x1110010002111,[.raw 2 0x15f7fd5 8 0x132020c04013902]⟩,⟨2,0x37bdb,0x1120100111100,[.raw 2 0x17df55f 10 0x1300222020206013502]⟩,⟨2,0x25fea,0x10010002111,[.raw 2 0x3df7fd5 23 0x13a020f390a370f30052d05250413021204111e0b2813]⟩,⟨2,0x19bf0,0x110010002111,[.raw 2 0x35f7fd5 8 0x132020139020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9500.length) := [(7642,0,0),(15619,0,1),(15658,0,2),(15213,0,3),(15700,0,4),(15387,0,5),(15367,0,6),(15240,0,7),(15270,0,8),(15118,0,9),(15471,0,10),(15340,0,11),(15499,0,12),(7485,1,1),(0x35b021,1,2),(15596,1,3),(14785,1,4),(15354,1,5),(15328,1,6),(15589,1,7),(15743,1,8),(15635,1,9),(15238,1,10),(15369,1,11),(14962,1,12),(7368,2,2),(15749,2,3),(14635,2,4),(15314,2,5),(15317,2,6),(15731,2,7),(15498,2,8),(15913,2,9),(15170,2,10),(15396,2,11),(15082,2,12),(0x7138d9,2,36),(0xb7626,2,48),(0x21c8bd,2,55),(7595,3,3),(15716,3,4),(15371,3,5),(15402,3,6),(15168,3,7),(15364,3,8),(15023,3,9),(15507,3,10),(15323,3,11),(15415,3,12),(7228,4,4),(15293,4,5),(15346,4,6),(15764,4,7),(15713,4,8),(15944,4,9),(15163,4,10),(0x8cb4d,4,11),(0x13079e,4,12),(92921,4,19),(0x65f2c2,4,34),(0x35ead5,4,48),(7667,5,5),(15389,5,6),(15411,5,7),(15340,5,8),(15441,5,9),(15383,5,10),(15403,5,11),(15356,5,12),(7683,6,6),(15393,6,7),(15339,6,8),(15439,6,9),(15354,6,10),(15389,6,11),(15412,6,12),(7589,7,7),(15436,7,8),(15021,7,9),(15476,7,10),(15294,7,11),(15407,7,12),(7254,8,8),(15630,8,9),(15374,8,10),(15485,8,11),(16128,8,12),(7368,9,9),(15564,9,10),(15267,9,11),(15313,9,12),(7645,10,10),(15399,10,11),(15337,10,12),(7682,11,11),(0xeab61,11,12),(0x10dfac,11,24),(0x22bfc3,11,29),(0x9118b,11,58),(7354,12,12),(0x864272,12,35),(0x4d79d1,12,36),(0x10e81e,12,48),(0x953a2,13,58),(0x52201,14,55),(31929,15,34),(0x36ac9,16,58),(0x100494,17,35),(0x68ae8,17,47),(0x84a73,17,48),(43910,18,25),(0x21eda,18,29),(0x25dbe,18,48),(0x311f0,19,34),(0x1add5,19,54),(4735,24,25),(28637,24,29),(0x2ff77,24,34),(0xc287a,24,36),(0x497f5,24,47),(38778,24,50),(12374,24,51),(0x9529e,24,53),(0x66b6b,24,55),(0x2f1d7,24,57),(23140,25,29),(0x10d025,25,34),(0x437f4,25,58),(0xcb993,26,34),(87890,26,48),(0xf0666,29,36),(66995,29,45),(0xa28b4,29,46),(0x88abe,29,53),(0x6decf,29,55),(0x2fda0,29,57),(0x6bf42,31,34),(0xd3ddf,31,58),(0xd99e1,32,34),(85405,32,55),(0x8c58b1,34,36),(0x64a57,34,45),(0x145f1b,34,46),(0x100cf0,34,50),(0xf4ecb,34,56),(0x507c6f,35,36),(0x191a3a,35,48),(0x1c0fa5,35,50),(0x11b20d,35,55),(0x4b9f11,36,48),(0xf027e,36,58),(27223,41,58),(0x334ee,44,58),(0x24968,45,48),(0x4789b,45,55),(0x23e1c,46,55),(0x23e1c,46,58),(0x1590af,47,52),(0x517e4,47,58),(96043,48,48),(0xe9290,49,53),(89355,49,54),(48886,53,53),(0x21893,53,57),(18723,54,55),(0x2be44,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(662,![15,-27,-33,17,-40,-2,-2,16,17,24,-10,2,-21]),(69648,![2,2,0,-2,2,-3,-3,4,3,0,-2,2,2]),(300,![3,7,-9,9,-2,-3,-3,12,-40,27,-5,7,30])]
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
theorem conclusion : AffineWireTree.Solves t9500 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9500

namespace W113Vega13.C00.N9503
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9503
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9503.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x36e2b4be94716c,0x110021000011,[.raw 2 0x35fdff5 22 0x13c02012a01290128012701261421141a461801af11]⟩,⟨2,0x2a74c4846673fe,0x110012000011,[.raw 2 0x35f7ff5 12 0x13c02013b01390137020208]⟩,⟨2,0x28a7c6f7dcdd6,0x110012000111,[.raw 2 0x35f7fd5 10 0x12e02013b0139013706]⟩,⟨2,0x49d5373ca0f174,0x110101012001,[.raw 2 0x35dddfd 10 0x13b0139013206013702]⟩,⟨2,0x36195a6b565dfa,0x21011000011,[.raw 2 0x3f75ff5 10 0x1350201300222020206]⟩,⟨2,0x10cf42e7b71d2a,0x110201000111,[.raw 2 0x35fdfd5 19 0x134020a3c05390530052c0a22081802130f0f]⟩,⟨2,0x3d6ea7c19f6cb4,0x210010001111,[.raw 2 0x3df7f55 6 0x13202013a02]⟩,⟨2,0x4fbd21240f4090,0x1001210111000,[.raw 2 0x1f7757f 19 0xa3c05390530052c0a22081802130f0f013402]⟩,⟨2,0x96d4b4d592f1a,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x33aafab963d80,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x8218b1e275184,0x1120100111100,[.raw 2 0x17df55f 10 0x1300222020206013502]⟩,⟨2,0x98e055073aaca,0x110121010001,[.raw 2 0x35dddfd 17 0xf3c053b0220021d06180a000a0d013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9503.length) := [(0x9eb91a1208aa32,12,55),(0x243971901388aa,13,44),(0xf872e30b5708a,13,55),(0x7d720e0d1c28b0,14,35),(0x4193b2bce84ec,14,44),(0x146231a9782cdc,14,54),(0x182117507f82a8,14,55),(0x70db8b609e2c8e,16,48),(0x9a390adf002e28,16,54),(0x42c85698edac90,17,29),(0x124d278199416f8,17,48),(0x97a67449826cf6,17,54),(0x3a1032a028d408,18,29),(0x2207d9007f49da4,18,35),(0x9c94625e2b74a,18,48),(0x3818696ba4fc34,18,60),(0x37ae164178a094,19,29),(0x7809dc27bf8f9e,19,48),(0x76d1e7d0648894,19,54),(0x8182da94e31d90,21,35),(0x250403aaf65294,22,35),(0xad8906d2bfb67e,22,48),(0x34dd0566270d44,22,59),(0x523aff96ee1f8,24,24),(0x12bb985027464,24,34),(0x1788c91be4c1fc,24,36),(0x1ed298007bdc672,24,44),(0x439b412eef41a8,24,55),(0x1a7df2fced19f8,24,57),(0x408d1e8b60542e,24,58),(0x12b7de48cef270,25,34),(0x24e9e6568c7594,25,50),(0x8cf080964df7a8,25,59),(0x12f3d9c917f3e0,26,26),(0x2b9e6911b12110,26,29),(0x31a3a515288cdcc,26,34),(0x5f07bf514921c8,26,48),(0x2cf5b74c00872,26,59),(0x3a4fbda9c77900,27,34),(0xda7e87c8d549a,28,59),(0x3c9769d57a8e0c,28,60),(0x1bfe6cc5e33e4,29,42),(0x10a13cee00bb3d2,29,52),(0xdbf765db1a4ed2,29,55),(0x8a54cce1bda85c,31,34),(0xb878b16a3a765c,32,36),(0x128d4756a930c0,32,51),(0x28c7bdf34eee80,32,60),(0x3980e43d5056dc,33,34),(0xa8db27b988dc08,33,35),(0xedbd1b313b8f6,33,48),(0x7ca7057c3eb822,33,54),(0x1d3a295366366,34,38),(0x475c14fb3ac5f2,34,39),(0x123b3c339822fa,34,41),(0xa15529238d00e,34,42),(0x1df418775d62b2a,35,52),(0x765ddafa3dd192,35,59),(0x4300a6aca81a06,36,48),(0x1280cf8a448c6fa,36,50),(0xd9077dc5f6daa,38,44),(0x2433469d71db13,44,45),(0x61c384a307204a,44,59),(0x3ecaf75f08d08cd,44,60),(0x2ddbb0bf898d1f,45,45),(0xd6247dc8510a81,45,59),(0x10fe0894cf6dec2,48,51),(0x1018a6f7f55bc90,48,52),(0x3b411fac7d4879,50,54),(0x1bfa531a6bb7793,50,60),(0x4c7d28dee7ea39,51,54),(0x143dcfe8cd09876,51,59),(0x68e154b4c1cc3c,52,54),(0x440bb4483e3194,52,60),(0x2307e508d5f90db,53,53),(0x274c53eb69fdf09,55,55),(0x73ae95b361d4fe,56,56),(0xdceeffc4049df,56,60),(0x401f85e73aa819,57,59),(0x51513ee8afd83,59,60)]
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
theorem conclusion : AffineWireTree.Solves t9503 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9503

namespace W113Vega13.C00.N9504
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9504
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9504.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x110faf46bb163c,0x12011000011,[.raw 2 0x3df5ff5 10 0x13502013c013a013206]⟩,⟨2,0x74fc72ca0dcb2,0x21011000011,[.raw 2 0x3f75ff5 19 0x13502023c013b01320130012f02230222020f]⟩,⟨2,0x2ac7afca0794e,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x682c1bb9cc108,0x1120100111100,[.raw 2 0x17df55f 19 0x23c013b01320130012f02230222020f013502]⟩,⟨2,0x13db0fc89ae0a,0x1110010002111,[.raw 2 0x15f7fd5 10 0x13b0137013206013902]⟩,⟨2,0x27c5422b0f622,0x210010001111,[.raw 2 0x3df7f55 6 0x13202013a02]⟩,⟨2,0x2c764b44daae4,0x110010001211,[.raw 2 0x35f7f75 10 0x13202013c013a013606]⟩,⟨2,0x4ebe0ddb24b28,0x110010002111,[.raw 2 0x35f7fd5 10 0x13202013b0139013706]⟩,⟨2,0x63410b9b9ecf0,0x110101012001,[.raw 2 0x35dddfd 10 0x13b0139013206013702]⟩,⟨2,0x7ede44c419dbc,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x1d9eda5550228,0x1001010102110,[.raw 2 0x1f777d7 10 0x13702013b0139013206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9504.length) := [(0x64e1037b88e806,1,55),(0x39af949b0bf59a,4,55),(0xf149584632f94,11,19),(0x8279f071e7054,13,19),(0x35c258d139e690,13,36),(0x5c0b0488edb18,13,50),(0x4a49a8e32919c,13,55),(0x1fcf12db405d94,15,36),(0x15948843a0ecde,15,44),(0xfa9041d902084,16,34),(0x18e97762a2356,16,48),(0x21362aa54be6ec,16,54),(0x63808fa4aea7a,17,60),(0xd95c300fc15f0,18,35),(0x10cefc876ce838,18,48),(0x9a27d2b94e7ac,18,50),(0x6597f62eefc78,19,29),(0x33ec3616b934,19,50),(0x71e6391499e08,20,34),(0x51fca36445aa0,22,35),(0x1017aa1b0a2a7a,22,48),(0xaf10d4f50d5ea,22,54),(0x4ef83de903430,23,34),(0x20bd48038c4b40,24,34),(0x3cd395c3a682e,24,50),(0x14a1ec23c45d22,24,51),(0x554e0be3390750,25,34),(0x2a146915218358,25,35),(0xb058f506bf31a,25,48),(0x219a243603ed30,25,59),(0x409f79160f3182,25,60),(0x2069fd6df10104,26,50),(0xbcd9b7fba848,29,29),(0x27726865575a78,29,36),(0x27ba376b7f435e,29,46),(0xaf7546eda059c,29,50),(0x12aa6191b90906,29,58),(0x3892a10cbc28e8,31,34),(0x33a8481fb77f8,32,35),(0x1d71f7d5215208,32,36),(0x135c6ae0e45cea,32,48),(0x46df4cb587dca,32,51),(0x240ebc908904c,32,54),(0x38dc3adfdc698,32,59),(0x1be54ac002678,32,60),(0x1322fb9a84ac30,33,35),(0x1eadcb1018a2c,33,60),(0x5be7569588dc,34,39),(0x2372ae8029f5a,34,40),(0x78319d38636e4,34,54),(0x540ae32db4c6ce,34,56),(0x85bbf92858ea7c,35,35),(0x31f2143ee56ade,35,48),(0x3eaed94785e90,35,54),(0x194268e7c1e7dc,35,59),(0x534c008b8f90,36,38),(0x1fe0a8416696fa,36,60),(0x2ecbac6eb578d,41,50),(0x7492171306325,45,45),(0x5b228ab459a21,45,48),(0x3074dbbf5ded6,45,57),(0x24259245c53944,46,52),(0x74d4d45adca91,47,52),(0x1facc231907148,47,55),(0x56261968d38c92,47,60),(0xf895bd8a90c32,48,48),(0xc9693d4958732,48,51),(0x3570123d51ec22,48,54),(0x278323660e77,48,56),(0x312bf7532c69ea,51,59),(0x275ab195f216e7,52,54),(0x170a77981c1282,52,58),(0xa2fe7cc18c0124,53,53),(0x4b90e7bbf6228,53,59),(0x4113606d08288,54,54),(0x2e229458a32dec,54,59),(0xb488643b5643c,55,55),(0x202bc7c8db313a,55,58),(0xcf2f34bebbacf,57,57),(0xceeae8c10aa64,57,59),(0x577b4e07957c61,58,60)]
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
theorem conclusion : AffineWireTree.Solves t9504 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9504

namespace W113Vega13.C00.N9506
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9506
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9506.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x559c5,0x21011000011,[.raw 2 0x3f75ff5 10 0x1350201300222020206]⟩,⟨2,0x18d7b,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,98659,0x1010010002111,[.raw 2 0x1df7fd5 10 0x13c02013a0139013206]⟩,⟨2,32258,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020139020c04]⟩,⟨2,86099,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x24f8b,0x1120100111100,[.raw 2 0x17df55f 10 0x1300222020206013502]⟩,⟨2,72240,0x110010002111,[.raw 2 0x35f7fd5 8 0x132020139020c04]⟩,⟨2,83162,0x2010010001111,[.raw 2 0x3df7f55 6 0x13c02013a02]⟩,⟨2,23733,0x10010201110,[.raw 2 0x3df7f57 14 0x13b01360130022208013a020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9506.length) := [(6185,0,0),(12499,0,1),(12548,0,2),(12367,0,3),(12524,0,4),(12328,0,5),(12347,0,6),(12353,0,7),(12337,0,8),(12232,0,9),(12455,0,10),(12427,0,11),(12495,0,12),(5913,1,1),(12408,1,2),(12783,1,3),(11929,1,4),(12027,1,5),(12043,1,6),(12846,1,7),(12915,1,8),(11937,1,9),(12700,1,10),(12448,1,11),(12512,1,12),(13136,1,34),(5738,2,2),(12013,2,3),(11987,2,4),(12747,2,5),(12756,2,6),(12319,2,7),(12255,2,8),(13351,2,9),(12094,2,10),(12242,2,11),(11783,2,12),(0x9d2fd4,2,36),(0x5391a,2,47),(90895,2,48),(0x9a31a,2,55),(0x3e62da,2,58),(0x19858d,2,59),(5977,3,3),(12608,3,4),(12800,3,5),(12772,3,6),(12068,3,7),(11923,3,8),(13067,3,9),(12077,3,10),(12295,3,11),(12074,3,12),(5943,4,4),(12320,4,5),(12268,4,6),(12683,4,7),(12727,4,8),(12463,4,9),(12456,4,10),(12357,4,11),(12230,4,12),(0x1da85,4,17),(0x4dbda9,4,34),(6053,5,5),(12059,5,6),(12665,5,7),(12747,5,8),(11780,5,9),(12638,5,10),(12457,5,11),(12730,5,12),(6029,6,6),(12654,6,7),(12773,6,8),(11781,6,9),(12651,6,10),(12471,6,11),(12684,6,12),(6030,7,7),(11965,7,8),(12775,7,9),(12177,7,10),(12345,7,11),(12286,7,12),(5942,8,8),(12956,8,9),(12076,8,10),(12330,8,11),(12143,8,12),(5539,9,9),(12892,9,10),(12594,9,11),(13133,9,12),(0x1114f2,9,59),(6091,10,10),(12299,10,11),(12110,10,12),(6181,11,11),(12264,11,12),(5989,12,12),(98822,13,17),(0x1b8e1,13,18),(91342,13,50),(0x27cce,13,60),(0x458e7,14,29),(57473,14,33),(24739,14,50),(22943,14,52),(0x740dd,14,59),(15904,15,60),(0x4f6fe,16,34),(0x5a5ae,16,60),(3993,17,25),(77474,17,34),(72173,17,48),(0x6e4a6,17,54),(0x195ad,17,59),(0x7adab,18,34),(0x1bdce,18,35),(0x24747,18,48),(0x48b27,19,34),(0x10ab89,24,35),(0x16b377,24,36),(0xa9e43,24,44),(0x6d1c9,24,50),(57396,24,51),(0x2b58d,24,59),(17151,25,29),(0x1b329f,25,34),(0x31641,25,60),(0x5759c,26,48),(6631,26,58),(0x28197,28,59),(0x1bcad5,29,36),(39105,29,44),(0x4b8cf,29,45),(0xaba7d,29,50),(0xbb778,29,53),(0x335bd,29,59),(0x1444cf,32,34),(0x727dd,32,48),(89906,32,54),(36580,32,59),(0x683ce,33,48),(0x3a1f7,33,58),(42854,33,60),(0x7140ce,34,36),(0x21ac92,34,46),(0x4a8d0,34,48),(0x3ed551,34,50),(0xf0a5a,34,60),(0x10895c,35,36),(0xb7f9f,35,48),(0x10a959,35,57),(0x2b3b30,35,60),(0x2ed651,36,48),(0xed282,36,60),(2819,41,60),(0x9197d,44,45),(0x16ec4a,44,54),(0x19f63c,46,60),(0xaa3c6,48,50),(0x747c1,50,50),(0x11a5db,50,54),(0x4ccf3,50,59),(0x14cd0a,52,54),(0x63f2e,56,59),(0x64132,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1117,![12,-31,-36,9,-40,-4,-4,22,22,15,3,-4,-18]),(40464,![2,2,1,-3,-1,-2,-2,2,1,3,-2,4,3]),(0x27747,![1,-1,-3,2,0,1,1,-1,-2,-1,-1,1,4]),(460,![3,19,-25,-23,3,20,20,-15,-22,40,-17,-6,-21])]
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
theorem conclusion : AffineWireTree.Solves t9506 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9506

namespace W113Vega13.C00.N9507
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9507
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9507.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,10376,0x110201000111,[.raw 2 0x35fdfd5 23 0x134020f3c053b0530052d0f2c142402190618020f1913]⟩,⟨2,0x2a1da,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,57978,0x1010010201110,[.raw 2 0x1df7f57 14 0x13701360130022208013c020004]⟩,⟨2,12717,0x110021000111,[.raw 2 0x35fdfd5 23 0x12e020f3c053b0530052d0f2c142402190618020f1913]⟩,⟨2,22522,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020139020c04]⟩,⟨2,0x1f8a1,0x1001210111000,[.raw 2 0x1f7757f 23 0xf3c053b0530052d0f2c142402190618020f1913013402]⟩,⟨2,0x37e51,0x21011000011,[.raw 2 0x3f75ff5 10 0x1350201300222020206]⟩,⟨2,0x29930,0x1120100111100,[.raw 2 0x17df55f 10 0x1300222020206013502]⟩,⟨2,0x200f0,0x1012010001111,[.raw 2 0x1df7f55 8 0x12c020204013c02]⟩,⟨2,41775,0x1210010001111,[.raw 2 0x1df7f55 8 0x132020c04013c02]⟩,⟨2,22396,0x110101210001,[.raw 2 0x35dddfd 14 0x13c01360130022202000a013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9507.length) := [(3266,0,0),(5452,0,1),(4765,0,2),(5186,0,3),(6219,0,4),(5385,0,5),(5317,0,6),(5416,0,7),(5110,0,8),(5723,0,9),(4419,0,10),(6303,0,11),(4880,0,12),(0x2f17c,0,59),(2735,1,1),(5250,1,2),(5623,1,3),(5514,1,4),(5288,1,5),(5259,1,6),(5573,1,7),(5153,1,8),(5596,1,9),(5255,1,10),(5333,1,11),(5639,1,12),(3035,2,2),(5135,2,3),(4819,2,4),(5606,2,5),(5574,2,6),(5207,2,7),(5914,2,8),(4900,2,9),(6045,2,10),(5121,2,11),(5225,2,12),(0x86bf89,2,36),(0xdfae9,2,48),(0x417ee,2,50),(0x35aeb2,2,55),(0x13eb26,2,59),(2937,3,3),(5250,3,4),(5145,3,5),(5254,3,6),(5686,3,7),(4955,3,8),(5840,3,9),(5551,3,10),(4927,3,11),(6176,3,12),(3023,4,4),(5261,4,5),(5317,4,6),(5392,4,7),(5185,4,8),(5760,4,9),(4744,4,10),(6030,4,11),(5094,4,12),(2857,5,5),(5648,5,6),(5138,5,7),(5557,5,8),(4974,5,9),(5524,5,10),(5493,5,11),(5061,5,12),(2823,6,6),(5154,6,7),(5517,6,8),(4963,6,9),(5511,6,10),(5466,6,11),(5075,6,12),(2872,7,7),(5118,7,8),(5824,7,9),(5302,7,10),(5202,7,11),(5908,7,12),(3034,8,8),(4960,8,9),(5700,8,10),(5472,8,11),(4838,8,12),(3046,9,9),(4935,9,10),(5415,9,11),(5946,9,12),(3092,10,10),(4694,10,11),(5606,10,12),(3149,11,11),(4596,11,12),(0x2b5901,12,12),(0xe3174,12,26),(0x1b9f1f,12,48),(20913,14,26),(90382,14,33),(0x893c2,14,50),(0x2e37d,14,59),(0x5ee9e,15,34),(14097,16,24),(0x2481f,17,34),(52815,17,48),(0x71867,17,54),(0x25795,18,48),(38050,18,60),(0x573dc,22,48),(4824,24,25),(46211,24,34),(76264,24,35),(0x23cc4,24,36),(0x39f93,24,46),(0x21ac9,24,47),(0x40b1e,24,50),(0x1ed00,24,53),(0x50993,24,59),(94224,24,60),(0x25cbeb,26,34),(0x90cc1,26,35),(0xd624f,26,48),(7396,29,42),(0x62c23,29,50),(0x4b23f,29,52),(23748,29,54),(59835,29,56),(90193,29,59),(90728,29,60),(0x8da1e,31,34),(0xa8874,32,34),(0x53084,32,36),(0x907f2,32,48),(53918,33,34),(0x42277,33,48),(0x5f48b,33,54),(0x56f221,34,36),(0x12af9c,34,46),(0x96fe9,34,48),(0x1550d1,34,50),(0x1ee700,34,54),(0x107bd5,34,55),(0x105e66,35,36),(0x4b4ff,36,44),(0x384722,36,48),(0x12f374,44,45),(0x807ee,44,50),(0x5e411,44,53),(0x25dd69,44,54),(0xc7807,44,56),(0x5a06f,44,59),(0x22dec8,44,60),(0x22fde0,48,50),(38461,50,50),(78810,50,52),(0xd12d9,50,54),(0xb16c2,50,56),(0xafeb9,50,59),(0x16e769,52,54),(0xae842,52,59),(35934,54,57),(0x93962,54,59),(0x70ad8,57,60),(0x7d7ab,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(79171,![1,-4,-3,1,-3,0,0,3,1,0,0,-1,-1]),(632,![8,2,-15,19,1,28,28,-16,-40,-29,0,-5,5]),(1342,![40,4,-23,-8,28,-3,-4,2,-10,15,-33,31,-15]),(3381,![4,-10,17,-28,-2,16,15,-21,25,-28,6,18,-40])]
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
theorem conclusion : AffineWireTree.Solves t9507 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9507

namespace W113Vega13.C00.N9513
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9513
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9513.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x398eeeea085d0,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x2318248b5f550,0x110201000111,[.raw 2 0x35fdfd5 23 0x13402053a0f360f350530052d14240a23021908181913]⟩,⟨2,0x608e1ea9dc6c,0x21011000011,[.raw 2 0x3f75ff5 23 0x13502053b05370a301e220221042002180211140c1413]⟩,⟨2,0x3ea6440f48536,0x12011000011,[.raw 2 0x3df5ff5 19 0x13502053b05370a360a22022102180611140f]⟩,⟨2,0x417b7083d5998,0x11021000011,[.raw 2 0x3d7dff5 31 0x135020f3b053a0a390a36053205301e2402200a19061808110210020f1e1b]⟩,⟨2,0x68249c3be5f4,0x1021010000111,[.raw 2 0x1f77fd5 27 0x13702053a05391436143505330a3014240a230a220e2006192317]⟩,⟨2,0x29119244ee782,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0xb8a02e11e5f8,0x1120100111100,[.raw 2 0x17df55f 23 0x53b05370a301e220221042002180211140c1413013502]⟩,⟨2,0x106325d89a5e8,0x1102100111100,[.raw 2 0x17df55f 19 0x53b05370a360a22022102180611140f013502]⟩,⟨2,0xe6b4976f8c96,0x1120101011000,[.raw 2 0x17ddd7f 21 0x13002053b0a350a3414230a22021d061802160f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9513.length) := [(0x27eaa104b2769c,1,17),(0xbac8bd341ab9c,1,22),(0x22aa637a325b4,1,26),(0xdf4dc042ad068,1,33),(0x1798d0cfe7edc,1,55),(0x13deb9c71275a,13,59),(0x41e626abbd246,14,59),(0x18db066ae757c,15,36),(0x6620887d34332,16,59),(0x328c98fa9ba8c,17,29),(0xacbfd03a510b4,17,54),(0x1e504fb31184c,19,29),(0x1791f1c06fdaa,19,59),(0x5bcd4d00a4d8c,20,36),(0x4084b8c7bd20,24,34),(0x524875ce6e7c4,24,36),(0x30e10621c78c,24,39),(0x1341f94d6603a0,24,54),(0xf6915e0858572,24,59),(0x2c71bd8ee266c,25,29),(0x236b22de3a1648,25,34),(0x18cb6e0cb91c44,25,35),(0xe00ce68bb987a,25,44),(0x7faf38a466d3a,25,48),(0x827718d8a5056,25,51),(0x1eaf970520f52,25,52),(0xc977ed1e7dce2,25,54),(0x1f9dec1eb5cd0,25,56),(0x8ed686ed1d158,26,35),(0xaf2be9e59074,26,36),(0x2b5b4d5718698,26,59),(0xb4fd4b68105c,28,51),(0xea55e3ff0ddbc,29,36),(0x2b44d197284,29,39),(0x14ae61dd9d650,29,47),(0x63124145f6382,29,51),(0xb5889a6a6796,29,54),(0x7d59b7f657adc,29,59),(0x12b16ed092c590,30,34),(0xe2a4deec5db94,32,34),(0x524fb1298d0c8,32,35),(0x16bbedb1f82930,32,36),(0x7faf38a466d3a,32,48),(0x61c44eba82a4e,32,53),(0x6d4f866ca9178,33,35),(0x6afc00e5c5c68,33,48),(0xc01f459ab210,33,54),(0x9b4849363f4e0,33,59),(0x9f9447e9ee574,34,36),(0xa56f753f53a2e,34,48),(0x313f3ae2f7b376,34,57),(0xb8a3c4ffcc9c2,34,58),(0x339ed9e3af4ab2,35,44),(0x215bfecb7c62ca,35,48),(0x27f8db7cf28d02,36,44),(0x1ac3278053e802,36,48),(0x1d8a505e78aad6,36,55),(0x899c36cee1f7,38,51),(0x6a6b913a9082,39,52),(0x23abf6c7bdf5,39,53),(0x12f67156edb4,39,55),(0x209040b88bd52c,44,48),(0xd6d0534299db7,44,50),(0x427d0c27e04ff,44,58),(0x2d52ae9d73e4e,45,51),(0xbc5dc22447d0,48,53),(0x23b5d1f4078e7,48,56),(0x49ceab87251f7,50,51),(0x9029f506d53cb,51,54),(0xf32442baa0f54,51,57),(0xe1e40a2810407,52,52),(0x1cb6f775aab154,53,53),(0x26f62520c31e7,53,57),(0x225ad5c3bc6d1,54,54),(0x211a54ec2ca0d9,54,57),(0x597cb904f7920,54,58),(0xb91351a772b76,54,59),(0x3e4bd6225f910,55,55),(0x773404eb454c,55,59),(0x325e4afbbf0a0,58,59),(0xb8640672fdae9,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t9513 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9513

namespace W113Vega13.C00.N9514
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9514
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9514.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x363281c60e69000,0x21011000011,[.raw 2 0x3f75ff5 10 0x1350201300222020206]⟩,⟨2,0x17b1e6ca3ce21c34,0x12011000011,[.raw 2 0x3df5ff5 8 0x135020136020204]⟩,⟨2,0x89d0f55fe512cee,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x547d23906b6d2de,0x110010002101,[.raw 2 0x35f7fdd 8 0x13902013b020104]⟩,⟨2,0x22bcee86f2c7b82,0x110010001102,[.raw 2 0x35f7f5f 23 0x139020f3b05370a340a240a22021d021a041902131413]⟩,⟨2,0x8d8bb0cbfddeb36,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0xe22f01d579a5bcc,0x120101010001,[.raw 2 0x37dddfd 12 0x13802013b013a0137022308]⟩,⟨2,0x738d034e3024b76,0x1001210111000,[.raw 2 0x1f7757f 23 0x53a0f360f350530052d14240a23021908181913013402]⟩,⟨2,0x98b59a416aa03a4,0x1120100111100,[.raw 2 0x17df55f 10 0x1300222020206013502]⟩,⟨2,0xc3cf0987806372,0x1021010101110,[.raw 2 0x1f77757 12 0x13b013a0137022308013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9514.length) := [(0x3efe6f9213b3cb74,1,17),(0x823bcf825b735a8,1,19),(0x70bf572a8c77108,1,33),(0x319de523380fff0e,1,52),(0x1d85307e0173a2ec,11,33),(0x251783a074cb8098,12,26),(0xc37874ade6c5004,12,55),(0x1f1cc26d1a9bba6,14,52),(0xa63b9e09e9266b4,16,24),(0x41ddd1032a692bc,16,34),(0x502e89a6f6cfe54,17,52),(0x193a3d3bc5173554,17,54),(0x3a139e4d0d4e67b8,18,35),(0x47b57766f4090c4,19,33),(0x7c627ea2a7c1f49c,22,35),(0x47f1d6b865088a8,23,35),(0x2c377385b37311c0,24,36),(0xd0fd0f61af4796,24,39),(0x976859c03a37ff6,24,44),(0x1681cca478e17284,24,51),(0xeced766e600b764,24,53),(0x3ab7427da1d98e76,24,54),(0xd7cdb6da634a994,24,57),(0x8cc68c82bf66a78,25,26),(0xbb5fd6b30e589e0,25,33),(0xa88c057dabc05ab8,25,34),(0x1c481edfef3e4f52,25,44),(0x18b00942bb1f2384,25,48),(0x561d3ab4f02f1518,25,54),(0x29e25c82fe2fbea,25,55),(0xb9db450e393c948,26,48),(0xb6198aa9a6514f0,26,50),(0xdccdd58b43f110e,26,57),(0x156f42c34beb3e0,29,50),(0x1815b45bc729b346,29,52),(0xbe55b180533ff4a,29,54),(0x82898e8c741825e,29,56),(0x98ed1a9517e80b0,29,57),(0x1fd29da79188554,30,34),(0xca8872380b5e340,32,35),(0x75e5b39327a44ac4,32,36),(0xc48b8cdedbdd508,33,48),(0x46be559ff21a5bc,33,54),(0x482c2320858b431c,34,36),(0x2babf697b0f6307c,34,47),(0xab647e888f1b9f94,34,53),(0x7985b79b4042e61c,34,57),(0xce8dc7f7869d3e54,34,58),(0xc03819840df06d1c,35,36),(0xe4356a0f3e3a432e,35,48),(0x94c0113bb3007ba2,35,51),(0xa04c2d58f78f0e2,35,56),(0x20af407544b70466,35,59),(0xc48e3adf76f2531c,36,44),(0x5d0e9cade5a13420,36,48),(0x9e6a6c19f3d42290,36,55),(0xea69f5b54c790,39,39),(0x1113779c5f90285,39,44),(0x84a30720d92bab,39,53),(0x2defd6af5dfddee,39,55),(0x59afd424b7a4f6dc,44,48),(0x48c93fe521c32109,44,53),(0x3c7ba5f70a95cbb7,44,57),(0x1cf12b7078d0414e,46,55),(0xcedaa815eaf315e,47,51),(0x181489894c4265cc,47,59),(0x58cae85d1432777e,48,51),(0x1ddb4f7ab381c8da,48,56),(0x5337eda1fce91cb,48,59),(0x17b4f405528fb16,49,58),(0x98d3a1c35e68d23,50,52),(0x2bc384e864494b96,50,57),(0x77033a7032ef063,51,55),(0x547637bb5028e4f8,51,58),(0x2877c343b732a94d,52,58),(0x731e078ee3be9b72,53,53),(0x2d36e45686ce9ebd,54,54),(0x5abc6ce845d61a26,54,57),(0x2af28c6d56a03de6,54,58),(0x9cc98dfaa3d7e14,55,57),(0x19891e16314b46cf,56,56),(0x4b3daa4a8a6ce78,57,57)]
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
theorem conclusion : AffineWireTree.Solves t9514 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9514

namespace W113Vega13.C00.N9516
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9516
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9516.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x96975a1f6fad9d4,0x12011000011,[.raw 2 0x3df5ff5 8 0x135020136020204]⟩,⟨2,0xb0a2f56ea6171c8,0x21011000011,[.raw 2 0x3f75ff5 10 0x1350201300222020206]⟩,⟨2,0x5a88378085bfc80,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x651c631ff65fbb8,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x3276fd6ef171450,0x110010001102,[.raw 2 0x35f7f5f 27 0x139020f3a053405330a240221021d04190418041404130a011917]⟩,⟨2,0x67f59e19d39728,0x210010001101,[.raw 2 0x3df7f5d 12 0x13902013a0136012f020108]⟩,⟨2,0x2d816288d603350,0x210010001111,[.raw 2 0x3df7f55 10 0x13202013a0136012f06]⟩,⟨2,0x4b505e10de36098,0x1001210111000,[.raw 2 0x1f7757f 21 0x53b05360535053305300a22021908180f11013402]⟩,⟨2,0x56672e4e441998,0x1120100111100,[.raw 2 0x17df55f 10 0x1300222020206013502]⟩,⟨2,0x280de627eae438,0x1120101011000,[.raw 2 0x17ddd7f 10 0x1300201350222020206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9516.length) := [(0x117e527f2e6d2f10,1,13),(0x1955ec4008aa390,1,15),(0x37018813e8cff4d8,1,17),(0x282e754cbe5cbd0,1,19),(0xbaac4a7ba774908,1,32),(0x219919069c525758,1,33),(0x10aba89be3c496d4,15,34),(0x4e2ce273763b6e0,15,44),(0x4fcdeab82fcb3c8,16,36),(0x6613a662341a278,16,55),(0x746c1cb07cd36b0,17,54),(0xe74cbb2b5561f10,19,54),(0xb106c7e240e2d4,20,53),(0x38d6fd15e43e8d0,20,59),(0xcbb2989329412ac,22,34),(0xa66a2717cc4e2fc,22,59),(0xfeaefb36b8bff48,24,34),(0x29b6b9e96ca87222,24,44),(0x7f18c76b93ae0d4,24,51),(0x18deb92ba31f2a82,24,54),(0x1d5504b788a4248,24,59),(0x3537b070ea4477d0,25,34),(0x8e48723afa35ad8,25,35),(0x2851a7fa5cdbba5a,25,44),(0x9538c7e239a0710,25,52),(0xd10e348a76e10ea,25,54),(0x53cc1c527c96568,25,55),(0xbccc2bf7f0bc744,25,58),(0x1e3fc853714858b0,26,34),(0x23b89427854aebe8,26,35),(0x53d3eea94d27b48,26,48),(0xda7d922feecc048,29,52),(0xffdd5e49249ced8,29,53),(0x11edc0afe44d0fb8,29,58),(0x7d02c434dcdc604,30,34),(0x240bfad8d1158144,31,34),(0x263491a21e27b558,32,35),(0x3542e2f6a76be0d8,32,36),(0x7eb8b181b935448,32,44),(0x80490f23f56542c,32,48),(0xeccd1ca7d037cf4,33,48),(0xf7e6e441f5c1e80,33,55),(0x21eeb3ed93d10ac,33,58),(0xe2cc63078b836d0,33,59),(0x77ea52b79de4b218,34,36),(0x117bee58ea72a7e,34,41),(0x5246da5e8e10f062,34,53),(0x141c13ae539beb6,34,57),(0x54b2ddf7a860c09a,34,59),(0x1bf288fa61a783f0,35,35),(0x3b3471f76e6b1808,35,44),(0x8deb459d49f11a30,35,48),(0x84e83ad7edbdc6e0,36,48),(0x166bc64e788c3a48,36,52),(0x369b033374eb9d90,36,55),(0x328e12e4374070,38,44),(0x154913bdcfc3a,39,39),(0x6ded7b15f951a1,39,44),(0x105f259ad9e7960,39,53),(0x42aabf9c2815f1,39,54),(0x14643e351e5410a,39,58),(0x7fecb2ca06c18a,41,55),(0x1bed5966e3b5f697,44,44),(0x31400a34e3bbe156,44,48),(0x1c26e0f139768993,44,57),(0x3827e745b73d7d2e,44,59),(0x214a793e80f7f8f2,47,55),(0x17ed8f7c758c43d6,48,51),(0x1df7f5e8674d85a4,48,58),(0xe99a03261dc290,51,58),(0x1ebaa6863eb18476,51,59),(0xd2af6e374ad94dc,52,55),(0x1f813cc06eba29a6,53,53),(0x43e031af23fc29c,53,58),(0x17b592b22b5254d,54,54),(0x1784240ca4f28841,54,57),(0x3bc83a12a32c5e54,54,59),(0xacdc680b9fcfde,55,55),(0x5a543ad648e8f3c,55,59),(0x67a3e0980998ac0,57,57),(0x1622ec96584605a0,58,58),(0xb8eec4100c34aa2,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t9516 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9516

namespace W113Vega13.C00.N9517
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9517
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9517.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2d884362720e19cf24,0x12011000011,[.raw 2 0x3df5ff5 8 0x135020136020204]⟩,⟨2,0x7c49c7fb8aaf1bffec,0x21011000011,[.raw 2 0x3f75ff5 10 0x1350201300222020206]⟩,⟨2,0x2b4f391be1a0b4b1e0,0x1001210111000,[.raw 2 0x1f7757f 21 0xf360f350532053014240a23021908181411013402]⟩,⟨2,0x53673c1510cc946e10,0x120101010001,[.raw 2 0x37dddfd 12 0x13802013b012f012c022308]⟩,⟨2,0x249289fdfa66d4bf98,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x1bab9c12a443d3ff72,0x110010001201,[.raw 2 0x35f7f7d 12 0x13902013b013a012f020108]⟩,⟨2,0x16e5e5e2883cce7b1e,0x210010001101,[.raw 2 0x3df7f5d 12 0x13902013a0136012f020108]⟩,⟨2,0x16d4048132c7f16e20,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0xb8a9dafa62e959e00,0x1120100111100,[.raw 2 0x17df55f 10 0x1300222020206013502]⟩,⟨2,0x942827c67151947b0,0x110011000201,[.raw 2 0x35f5ffd 12 0x13a0139012f06013b020104]⟩,⟨2,0xf80c982dc5cc843c0,0x110011000211,[.raw 2 0x35f5ff5 6 0x12e02013b02]⟩,⟨2,0x4210fef93ec37fd418,0x110110201100,[.raw 2 0x35d7f5f 31 0x53a23390f380a360a350a2f012714243c220420081e0a183c19013a020104]⟩,⟨2,0xec1af4739ed182140,0x110110201110,[.raw 2 0x35d7f57 17 0x5320a22041e021d021802100f0d013a02]⟩,⟨2,0x27599aaba7294a5540,0x1021010101110,[.raw 2 0x1f77757 12 0x13b012f012c022308013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9517.length) := [(0x418ac964a3a2a6fb90,1,14),(0x186722c0077b79590c0,1,19),(0x181d02e93c35ebcad68,1,33),(0x26b72812313e34c8f8,1,42),(0xae6efd4f533b4cf60,13,51),(0x95716e1a02c61ae34,13,57),(0x37fc8c0970f7480f30,13,58),(0x5686fa52ca80189c30,15,36),(0x314db608284afd8fcc,15,48),(0xb6bf79c447e95a8288,15,50),(0x192c123ecd3c15529e,15,57),(0x1f98437bc422ec8640,16,16),(0x13572436047aa5ef6a8,16,35),(0x8c3a08e09a0f2acc28,16,44),(0x19223f0737c6d3cab4,16,48),(0x3d488687b6db8e0190,16,57),(0x17121217a443483f20,17,54),(0x1e753376d7a36cc7e0,17,58),(0xa6dbe2ef9bc48562d0,17,59),(0x8f61758c3d570263cc,18,35),(0x30cad6ab3957f35080,20,36),(0x1394e44ef68d8de67ac,21,35),(0x5c3a76fc4d50309ca4,22,48),(0x1056de503814103f4b6,22,57),(0x837590185d7488a888,23,35),(0x11768bd37a5987b5e4,23,48),(0x29b9695afeb1e15b750,24,34),(0x2acad9a60c5be77ca0,24,36),(0x15c54458b700627c1a0,24,44),(0x763d2ec9214186f98,24,51),(0xe4b983d71d9001f110,25,34),(0x4abacefb1d19ea7bfc,25,35),(0x1738cc56d00e92aebf8,25,44),(0x1e87c3cff4ca0186520,25,59),(0xf7e0b8cb18073e8d8,26,35),(0x73c18c76ae3da747d8,26,48),(0x843e40fb93210be6c8,26,58),(0x10c4944b54f2552ffc,28,57),(0x1361d4549021d12c50,29,29),(0x60d741495be47d6a60,29,47),(0x99f4bcf57e33e286da,29,57),(0x5f23ae75badc2f7e14,30,35),(0x195728a8d02f4b809a8,31,35),(0x52e1f311965ff30960,31,55),(0x32857029925c4a96d4,32,35),(0x2bd66600c42aa973cc0,32,36),(0x64e9a5ca1ceb379288,32,48),(0x3345293b59ce1ac840,33,48),(0x405594c182558a15ec,33,50),(0x113a6c5ae1c2b572814,34,53),(0x2dd6b0927032e44f348,36,48),(0x38bc9a96ccfb7355250,36,55),(0x173f0311b13debb8ac,37,44),(0xa95b75e93bd2a82c,39,39),(0x7ba3bb67001587d50,39,44),(0xaae2ef204fa59a2dc,39,53),(0x62cf9cc233ed31d3c,39,54),(0x969e3252287b7f9d8,39,55),(0x193239d1c990028630,39,59),(0x31008d961732cf24b,40,57),(0x39953135b906c828e,41,57),(0x6166c7bce0a235328,42,53),(0x77a93c9c432f851148,44,53),(0xcc7010508711385f6e,44,57),(0x1a7e1e84cd41e51ec0,46,50),(0x1145ac057aa7f8f094c,47,55),(0x2f1a9802c175aa92f5c,47,59),(0x4634b83227c5725432,48,48),(0x14116e915019ce9b4a8,48,51),(0xb0a92c3a586a336c00,48,58),(0x5917d19dfaef9ba8c8,49,53),(0x40ce540e33ae8ce468,51,55),(0x2074060360291174a8,52,55),(0x22f013614428caffde8,53,53),(0xe6bdd9ae114091621a,53,54),(0x3f8d8411028c6a525c,54,54),(0x65db78833e68748d3d,54,57),(0x45de9caedd8b5b20ec,58,58)]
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
theorem conclusion : AffineWireTree.Solves t9517 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9517

namespace W113Vega13.C00.N9519
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9519
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9519.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,90851,0x1021010000111,[.raw 2 0x1f77fd5 21 0x13702023a013902360135012d012c022402200411]⟩,⟨2,0x30505,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x5f706,0x12011000011,[.raw 2 0x3df5ff5 8 0x135020136020204]⟩,⟨2,5173,0x1120100111100,[.raw 2 0x17df55f 10 0x1300222020206013502]⟩,⟨2,0x3d2fa,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,26118,0x110010001121,[.raw 2 0x35f7f5d 6 0x13202013902]⟩,⟨2,38431,0x1120101011000,[.raw 2 0x17ddd7f 21 0x1300205370f350f3405321e231422021d08181411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9519.length) := [(9297,0,0),(19971,0,1),(20498,0,2),(20398,0,3),(18982,0,4),(19894,0,5),(20049,0,6),(20350,0,7),(20326,0,8),(19908,0,9),(20018,0,10),(19790,0,11),(19961,0,12),(9570,1,1),(19153,1,2),(19415,1,3),(19155,1,4),(19974,1,5),(19929,1,6),(20089,1,7),(20181,1,8),(20543,1,9),(19905,1,10),(19993,1,11),(19454,1,12),(0x3bd18a,1,35),(0xa6930,1,50),(9450,2,2),(19214,2,3),(19558,2,4),(19966,2,5),(19848,2,6),(19876,2,7),(19987,2,8),(20472,2,9),(19852,2,10),(20022,2,11),(19429,2,12),(0x3201c6,2,57),(9711,3,3),(19748,3,4),(19903,3,5),(19831,3,6),(19846,3,7),(19893,3,8),(20250,3,9),(19878,3,10),(20024,3,11),(19587,3,12),(9239,4,4),(19985,4,5),(20088,4,6),(20466,4,7),(20550,4,8),(20576,4,9),(19970,4,10),(19968,4,11),(19559,4,12),(0x6f17a,4,51),(0x78904,4,52),(9942,5,5),(19879,5,6),(19826,5,7),(19848,5,8),(19778,5,9),(19865,5,10),(19883,5,11),(19932,5,12),(9925,6,6),(19779,6,7),(19810,6,8),(19831,6,9),(19848,6,10),(19874,6,11),(19891,6,12),(9816,7,7),(19604,7,8),(19650,7,9),(19834,7,10),(19850,7,11),(19953,7,12),(9792,8,8),(19562,8,9),(19840,8,10),(19878,8,11),(19997,8,12),(9650,9,9),(19850,9,10),(19786,9,11),(20233,9,12),(9934,10,10),(19890,10,11),(19859,10,12),(9931,11,11),(19929,11,12),(9853,12,12),(0xc4421,12,50),(14032,14,57),(0x20748,16,50),(0x10f087,17,34),(0x290e1,17,57),(79866,17,58),(0x311d3,18,34),(77101,18,57),(92882,18,58),(0x292cd,19,54),(0xef653,22,58),(0x26fb09,24,34),(0xe7b24,24,44),(0xdd6ee,24,52),(0x5a9af,24,54),(52594,24,55),(0x4203c,24,58),(0x98d74,25,34),(0x4e267,25,35),(0x53b75,25,44),(0x880b7,25,48),(621,25,51),(0x2da17,25,54),(99151,25,57),(0xfa51d,26,35),(0x1c89a,26,44),(0x1b29e,26,51),(0xb2fdf,26,54),(0x1cd35,26,57),(0x6e972,29,52),(0x327db,29,55),(0x1f8ec,29,58),(1600,30,34),(39999,31,34),(0x6d9ac,32,34),(0x7a372,32,36),(0x2ec55,32,58),(0x2909e1,34,35),(0x369915,34,36),(0xb012e,34,51),(0x56a78,34,52),(0x3cb6fb,34,53),(0x3f4927,34,58),(0x12a699,35,35),(0x3b1e0d,35,44),(0x98d27,35,48),(0xfc7bf,35,56),(36571,36,39),(0x1147fb,36,44),(0x76599,36,48),(0xe2567,36,50),(0xa317a,36,54),(0x13a531,36,55),(15298,39,54),(0xab32c,44,45),(0x712d7,44,48),(0x12c257,44,53),(0x82745,44,55),(0x98c2e,47,55),(0x186421,48,51),(0x55c2c,48,55),(0x1e558c,49,58),(0x9ca31,50,50),(0x7e7ee,51,56),(0x1ef031,52,55),(0xca1c7,52,57),(91952,52,58),(44316,53,56),(0xf2664,53,57),(46176,53,58),(0x57df7,54,54),(0x3437a,54,55),(0x83e06,55,55),(3917,56,56),(0x5015a,56,57),(0xc6d50,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(550,![11,30,24,14,40,-4,-4,-14,-18,-28,-2,-4,16]),(0x2802f,![1,1,2,-1,-1,-1,-1,0,1,2,-4,3,2]),(748,![40,-10,-27,-21,18,0,-4,-11,-11,6,-3,3,-8])]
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
theorem conclusion : AffineWireTree.Solves t9519 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9519

namespace W113Vega13.C00.N9520
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9520
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9520.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x18e68118b23090,0x21011000011,[.raw 2 0x3f75ff5 12 0x13502013a0130012e022208]⟩,⟨2,0x37556c7ed66bf8,0x12011000011,[.raw 2 0x3df5ff5 8 0x13502013a020b04]⟩,⟨2,0xfb539e5314fa0,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0xc9e16e7ea125c,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x20a032a23fb8d8,0x110010001121,[.raw 2 0x35f7f5d 6 0x13202013902]⟩,⟨2,0xfc53151460350,0x1120100111100,[.raw 2 0x17df55f 12 0x13a0130012e022208013502]⟩,⟨2,0x14ee96ef6eb000,0x1001210111000,[.raw 2 0x1f7757f 21 0xf360f350532053014240a23021908181411013402]⟩,⟨2,0x158793ed97efb0,0x120101010001,[.raw 2 0x37dddfd 12 0x13802013a012f012c022308]⟩,⟨2,0x95ec3b2e5c0c,0x1021010101110,[.raw 2 0x1f77757 12 0x13a012f012c022308013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9520.length) := [(0xd1b1af96a6db4,13,51),(0x26e0570ba8840,14,50),(0x39a7385bba698,14,57),(0xc3d47191a12d4,14,58),(0x15d8d24cedab18,15,36),(0xbf8b3c09e0124,15,50),(0x1e264943e69f0,16,24),(0x1627774ce7f300,16,34),(0x37141a0cb9ee04,16,50),(0x5158946fe4f388,16,53),(0x19701072ee5f3c,17,54),(0x6dd014a710ff00,17,57),(0x628d5c2450a030,18,35),(0x188f32085a5474,18,50),(0x7cbcfc61bbcf0,18,57),(0x3f5d0c30fa101c,19,50),(0x47d9341e844b80,20,36),(0x1146600ecf3cc68,22,35),(0x6523a1e7456390,24,34),(0x399eda5aa3a518,24,36),(0x91dfabc6813880,24,44),(0x195e4452aae05c,24,51),(0x6d81a5d7186674,24,54),(0x1521ba695c4af0,25,26),(0x14718d2c7a57080,25,34),(0x1ec8e3bcd2bd10,25,44),(0x2f17698d55bdfa,25,48),(0x58c90379ffbbc8,25,54),(0x48b23c06f84b10,25,55),(0x66b24d13f1cc68,25,56),(0x54bfd59fb2ac08,25,57),(0x3661158ea120bc,25,58),(0x13027fbeb4b920,26,50),(0x2bd52636d59c6c,26,54),(0xe02040b24bcc8,28,50),(0x3cf43a88f7c3b4,29,52),(0x8b2200e30244,29,54),(0x4078e9a58bdd58,29,56),(0x29d5e0579ff6a0,30,34),(0x3bec2e2caf8c,30,50),(0xd948b24efdf318,32,36),(0x1ada754824ec0,32,50),(0x62ccfe35f461c8,33,35),(0x33c80e7291f966,33,48),(0x1a753a06de4f0c,33,50),(0xa19199fc7548,34,34),(0x3d1e76c75b394a0,34,36),(0x1941f7bf1f308,34,42),(0x71413865ecfbbc,34,47),(0x1e9bbdbe065a3e8,34,53),(0x80182e27eb36b8,35,36),(0x2f2841efbe2a354,35,48),(0x11a5cd0f37d1cc,35,56),(0x4a119ce5a471c0,36,44),(0x259b15856d88aa4,36,48),(0x177bdb061e2ba24,36,55),(0x503cb357bd7e7c,36,57),(0x7fbb60a59d8,39,39),(0xef7aca7d878e,39,53),(0x3d4af0b247bdc,39,55),(0xa4b3f93dc07e,40,50),(0x3f07b219f2f9a,42,50),(0x138577b2145614,43,44),(0xbe6b06c1ee7ef,43,48),(0x8fa308b8622c0,43,55),(0x6d1c4924062fba,44,46),(0x11c67fa0030df4d,44,48),(0x71dec1037a1056,44,53),(0x1c7fcde39ee056,44,56),(0x21d5cca06fd1c3,45,48),(0xf0e5dfe9fd6664,46,57),(0x5182a0a6467272,46,58),(0x13c34d0281b82c,47,52),(0x122934d277340f8,47,58),(0x35840c3348d48f,48,51),(0x4a3e6169427211,48,52),(0x1e85e571735785,48,56),(0x1585da026f1dec,49,54),(0xba02654a31f576,50,50),(0xacaf7729275fa4,52,57),(0x17f97f638c58e14,53,53),(0x2bc9b922696c86,53,54),(0x91e6fcbab3acce,54,54)]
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
theorem conclusion : AffineWireTree.Solves t9520 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9520

namespace W113Vega13.C00.N9522
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9522
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9522.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x1cdc6,0x21011000011,[.raw 2 0x3f75ff5 10 0x1350201300222020206]⟩,⟨2,0x3d056,0x12011000011,[.raw 2 0x3df5ff5 8 0x135020136020204]⟩,⟨2,0x24286,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x2851e,0x1120100111100,[.raw 2 0x17df55f 10 0x1300222020206013502]⟩,⟨2,1195,0x1001210111000,[.raw 2 0x1f7757f 21 0xf360f350532053014240a23021908181411013402]⟩,⟨2,0x4d7d6,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9522.length) := [(6707,0,0),(13403,0,1),(13443,0,2),(13491,0,3),(13331,0,4),(13429,0,5),(13384,0,6),(13442,0,7),(13320,0,8),(13336,0,9),(13523,0,10),(13505,0,11),(13325,0,12),(6916,1,1),(13489,1,2),(13203,1,3),(13877,1,4),(13519,1,5),(13611,1,6),(13024,1,7),(13336,1,8),(13362,1,9),(13444,1,10),(13048,1,11),(13743,1,12),(6600,2,2),(13145,2,3),(13613,2,4),(13405,2,5),(13538,2,6),(13326,2,7),(13663,2,8),(13640,2,9),(13160,2,10),(13098,2,11),(13596,2,12),(6521,3,3),(13297,3,4),(13254,3,5),(13394,3,6),(13643,3,7),(13997,3,8),(13958,3,9),(12842,3,10),(13222,3,11),(13533,3,12),(6977,4,4),(13599,4,5),(13624,4,6),(12957,4,7),(13216,4,8),(13200,4,9),(13518,4,10),(13008,4,11),(13841,4,12),(0x11f03d,4,36),(0x99b58,4,56),(0x125e64,4,57),(6669,5,5),(13451,5,6),(13299,5,7),(13571,5,8),(13565,5,9),(13262,5,10),(13254,5,11),(13563,5,12),(6732,6,6),(13171,6,7),(13320,6,8),(13315,6,9),(13513,6,10),(13325,6,11),(13530,6,12),(6890,7,7),(13437,7,8),(13496,7,9),(13403,7,10),(13799,7,11),(13068,7,12),(6394,8,8),(12743,8,9),(14036,8,10),(13866,8,11),(13045,8,12),(6418,9,9),(14000,9,10),(13822,9,11),(13080,9,12),(6429,10,10),(13070,10,11),(13674,10,12),(6763,11,11),(13230,11,12),(0x78808,11,56),(6797,12,12),(0x8f9fd,12,24),(6275,14,29),(7341,16,24),(57102,19,29),(68600,22,48),(0x14cb25,24,34),(0x12f0f4,24,35),(0x120b03,24,36),(0x398df,24,43),(0xabd2a,24,51),(64119,24,52),(0xa1c1b,24,54),(0xe4d2b,24,56),(14440,24,57),(32147,25,29),(0x4d597,25,32),(0xeba67,25,34),(0x5c1c6,25,44),(0x314da,25,48),(0x38df1,25,51),(0x6887e,25,52),(0x412ed,25,54),(0xbcc2a,25,56),(0xa4882,25,57),(0x696b9,26,36),(0x25ddd,26,57),(24727,29,29),(4384,29,42),(7928,29,47),(0x2a7a1,29,54),(1911,29,55),(0x54934,31,34),(0xfe552,32,34),(0x6bdcf,32,36),(0x6bbbc,32,48),(0x5175d,33,48),(0x6c8f5,34,35),(0x3e705c,34,36),(0x11542e,34,45),(0x270834,34,46),(0x10ee87,34,50),(0x143ed4,34,53),(0x8e5ed,34,57),(0x1c74ba,35,36),(0x29b327,35,44),(0x13722c,35,48),(0x9106c,35,51),(0x12ddc0,35,54),(0x26893b,35,56),(0x145b51,35,57),(0x95b34,36,44),(0x4dad79,36,48),(0x105ab7,36,50),(0x1ed59a,36,55),(0x134a0a,36,56),(0x1d9e75,36,57),(0x108842,44,46),(0xe17fb,44,48),(0x128701,44,53),(0x1625cb,47,52),(0x2f8a2,47,54),(0x4d65e,47,55),(0x4e48f,48,51),(0x12ac86,48,56),(0x19bc15,48,57),(0xc092d,50,51),(0x31cd2,50,52),(0x114e76,50,54),(0x32f3d,50,55),(0x113486,50,56),(0x33b4d,50,57),(0x22e2f,53,55),(47540,54,54),(0x5ea47,54,56),(0x5f77d,55,55),(0x70966,56,57),(0x38500,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(297,![5,-34,-13,5,-40,-13,-16,34,19,19,-13,26,-25]),(0x1aff0,![1,2,4,-3,2,1,2,-4,0,0,-2,1,3]),(1329,![4,-6,40,9,-11,-33,-30,-3,13,13,-5,38,-12]),(1007,![7,-8,-19,-30,-4,-12,1,10,40,40,-36,-14,9])]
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
theorem conclusion : AffineWireTree.Solves t9522 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9522

namespace W113Vega13.C00.N9524
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9524
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9524.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x392cb,0x12011000011,[.raw 2 0x3df5ff5 8 0x135020136020204]⟩,⟨2,0x1968e,0x1021010000111,[.raw 2 0x1f77fd5 19 0x13702053a0a360535052c0a24082002190f0f]⟩,⟨2,0x42c5b,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x34c21,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x28076,0x1120100111100,[.raw 2 0x17df55f 10 0x1300222020206013502]⟩,⟨2,8180,0x1001210111000,[.raw 2 0x1f7757f 10 0x1390136012d06013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9524.length) := [(19275,0,0),(38450,0,1),(38469,0,2),(38899,0,3),(38412,0,4),(38800,0,5),(38807,0,6),(38852,0,7),(38806,0,8),(38804,0,9),(38932,0,10),(38617,0,11),(38368,0,12),(0x40d78,0,58),(19139,1,1),(38351,1,2),(38793,1,3),(38242,1,4),(38821,1,5),(38817,1,6),(38994,1,7),(38930,1,8),(38933,1,9),(38930,1,10),(38471,1,11),(38352,1,12),(0x5b728d,1,35),(0x1acc03,1,52),(19261,2,2),(38644,2,3),(38264,2,4),(38831,2,5),(38792,2,6),(38990,2,7),(38907,2,8),(38947,2,9),(38872,2,10),(38611,2,11),(38548,2,12),(0xf4fb8,2,56),(19327,3,3),(38878,3,4),(38703,3,5),(38748,3,6),(38764,3,7),(38832,3,8),(38838,3,9),(38624,3,10),(38411,3,11),(38838,3,12),(0xb8824,3,34),(0x140ff7,3,48),(19121,4,4),(38826,4,5),(38844,4,6),(38963,4,7),(38945,4,8),(38909,4,9),(39024,4,10),(38509,4,11),(38237,4,12),(0xeb76e,4,52),(19363,5,5),(38714,5,6),(38686,5,7),(38732,5,8),(38686,5,9),(38679,5,10),(38727,5,11),(38845,5,12),(19356,6,6),(38710,6,7),(38689,6,8),(38705,6,9),(38666,6,10),(38730,6,11),(38817,6,12),(19259,7,7),(38569,7,8),(38547,7,9),(38705,7,10),(39060,7,11),(38826,7,12),(19284,8,8),(38591,8,9),(38713,8,10),(39003,8,11),(38822,8,12),(19271,9,9),(38738,9,10),(39014,9,11),(38770,9,12),(19247,10,10),(38605,10,11),(39047,10,12),(19164,11,11),(38872,11,12),(19159,12,12),(0x6d9ba,12,36),(0x45e4a,12,56),(0x36351,17,34),(0x8abf6,17,36),(0x71e40,17,54),(40587,18,36),(0x2e838,22,36),(0x29a2fd,24,34),(0x460cf,24,44),(0x364f1,24,48),(0x93c9d,24,51),(0x48be1,24,54),(0xed7aa,24,56),(15382,24,57),(0x142a63,24,58),(0x9f7bf,25,35),(0x3c2ec,25,44),(0x2d1b9,25,51),(0x4dd08,25,54),(0x94bd4,26,48),(0x3fe81,26,54),(0x3fb36,26,56),(33407,28,58),(0x1b771,29,32),(7194,29,42),(49720,29,50),(0x38cd0,29,54),(0x294e9,29,55),(0x32362,29,58),(79969,32,34),(0x15c625,32,36),(0x61955,32,57),(0x49303,33,34),(0x42097,33,35),(0x71c5a,33,54),(0x3125a6,34,45),(0xcb1d4,34,50),(35729,34,53),(0x27d453,34,58),(0x6df29e,35,35),(0x3cc3d5,35,36),(0x2ca292,35,44),(0x2a49f2,35,48),(0x209fd5,36,48),(0x8ce6d,36,52),(0x14cae8,36,55),(0x38027,44,45),(0x10c73b,44,48),(0x911c1,44,53),(0xe17ac,44,58),(0x796cb,45,48),(0x3a48f,45,56),(70630,45,58),(0xbeaa0,46,54),(0x4970b,48,48),(0x22f53,48,50),(88020,48,56),(0x3ade5,49,58),(0xcf456,50,52),(0x193ec,50,55),(0x98f52,50,56),(0x117c5f,50,58),(0x1f8e39,51,58),(0x111443,52,54),(0x1ade59,52,55),(0x172338,52,57),(0x1c58e,53,53),(0x2dda5,53,54),(0x59257,53,58),(0x76b3c,54,57),(0x41753,55,55),(0x761a8,55,56),(0xa294f,55,57),(93984,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(38032,![2,4,3,0,4,-1,-1,-2,-2,-2,-2,2,3]),(304,![24,36,28,-2,40,-7,-7,-20,-16,-16,-17,17,29]),(942,![23,7,-30,40,25,4,4,-10,-7,-7,3,-37,-20]),(986,![10,-2,-3,-24,7,-3,-3,17,16,16,-22,-40,25])]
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
theorem conclusion : AffineWireTree.Solves t9524 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9524

namespace W113Vega13.C00.N9525
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9525
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9525.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,45245,0x21011000011,[.raw 2 0x3f75ff5 12 0x13502013a0130012e022208]⟩,⟨2,0x4bcdc,0x12011000011,[.raw 2 0x3df5ff5 8 0x13502013a020b04]⟩,⟨2,0x2825e,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x4547e,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x2fdcb,0x1120100111100,[.raw 2 0x17df55f 12 0x13a0130012e022208013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9525.length) := [(10725,0,0),(21758,0,1),(21642,0,2),(21895,0,3),(22342,0,4),(21537,0,5),(21547,0,6),(20952,0,7),(20817,0,8),(20827,0,9),(21439,0,10),(21075,0,11),(21632,0,12),(11079,1,1),(22128,1,2),(21461,1,3),(22428,1,4),(21250,1,5),(21421,1,6),(20758,1,7),(21094,1,8),(21105,1,9),(20981,1,10),(21387,1,11),(21858,1,12),(0x25134f,1,35),(11266,2,2),(20841,2,3),(21682,2,4),(20971,2,5),(21255,2,6),(20916,2,7),(21727,2,8),(21687,2,9),(20701,2,10),(21849,2,11),(21868,2,12),(10677,3,3),(21593,3,4),(21370,3,5),(21342,3,6),(21427,3,7),(21350,3,8),(21342,3,9),(21392,3,10),(21358,3,11),(21293,3,12),(11561,4,4),(21295,4,5),(21389,4,6),(20612,4,7),(20816,4,8),(20824,4,9),(20911,4,10),(21217,4,11),(21934,4,12),(0x200ab2,4,52),(0x9c485,4,56),(10715,5,5),(21368,5,6),(21534,5,7),(21423,5,8),(21405,5,9),(21484,5,10),(21359,5,11),(21254,5,12),(10679,6,6),(21426,6,7),(21432,6,8),(21436,6,9),(21345,6,10),(21420,6,11),(21367,6,12),(10930,7,7),(21548,7,8),(21568,7,9),(21761,7,10),(21349,7,11),(21038,7,12),(10797,8,8),(21552,8,9),(21539,8,10),(21492,8,11),(21313,8,12),(10794,9,9),(21516,9,10),(21459,9,11),(21322,9,12),(10809,10,10),(21376,10,11),(21068,10,12),(10740,11,11),(21460,11,12),(0x12ea63,11,34),(10852,12,12),(0x464ef,12,26),(0x455f4,12,33),(0x150751,12,58),(15109,14,50),(0x91981,15,36),(78268,19,50),(0x566a1,22,36),(0x216cfb,24,34),(0xa40b0,24,51),(0x42a98,24,54),(0x66158,24,56),(0x29e5e,25,34),(0xb8284,25,35),(0x4b4bd,25,48),(0x22f42,25,50),(0x64173,25,51),(0x18828,25,52),(0x102e78,25,54),(0x22bd8,25,55),(0x9d539,25,58),(0x133f3d,26,35),(0x499ea,26,36),(17549,26,54),(6970,26,56),(26829,29,48),(0x4f1fb,29,52),(0x3794d,32,34),(0x4b2f3,32,36),(0x62829,32,54),(0x30dce,33,48),(0x6abb0,33,54),(0x42f25,34,36),(0x32b83,34,45),(0x29d687,34,46),(0x33fc73,34,53),(0x4e099e,35,35),(0x5e8fa3,35,36),(0x23e444,35,44),(0x40cc53,35,48),(0x51b29,35,51),(0x61890,35,56),(0x19ac15,35,58),(0x272e4,36,44),(0x2df45,36,45),(0x230ca7,36,48),(0xdfc7a,36,50),(0x76efe,36,54),(0xa92ca,36,55),(0x1c9ef0,36,58),(83930,43,50),(0x7f805,44,45),(0x1073da,44,46),(0x136981,44,48),(0x3b00d,44,50),(0x545d7,44,53),(0x6c453,45,54),(0x7e3c7,45,56),(5417,46,51),(0x6890f,46,52),(73917,46,58),(39045,47,58),(0x4aab4,48,51),(9953,48,55),(0xb80ad,48,58),(0x98b6a,50,50),(0x5a45e,50,51),(0x1ac798,50,54),(0x4b253,50,56),(0xf2d72,51,57),(0x4ea1e,52,52),(0x1acc5,52,55),(0x1b6ed,52,57),(0xe321a,53,53),(0x1068a5,54,54),(0x1b321,55,55),(0xa0ad2,55,57),(0x1eba2,56,58),(20848,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(30376,![2,3,2,0,4,0,0,-2,-1,-1,-2,0,2]),(459,![19,28,19,2,40,-5,0,-22,-11,-11,-15,-1,16]),(2764,![16,-6,-40,17,17,10,2,4,-16,-16,13,-15,-9]),(603,![40,9,-25,-26,-5,-13,-11,6,18,18,-17,14,-4])]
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
theorem conclusion : AffineWireTree.Solves t9525 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9525

namespace W113Vega13.C00.N9526
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9526
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9526.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,24826,0x11012000011,[.raw 2 0x3d77ff5 10 0x135020137020c020206]⟩,⟨2,0x28426,0x12011000011,[.raw 2 0x3df5ff5 8 0x135020136020204]⟩,⟨2,29026,0x1001210111000,[.raw 2 0x1f7757f 21 0x5370a360a35052c0a2402190618020f1411013402]⟩,⟨2,0x2c592,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020137020204]⟩,⟨2,0x305de,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x347d6,0x1120100111100,[.raw 2 0x17df55f 10 0x1300222020206013502]⟩,⟨2,0x2d877,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9526.length) := [(4335,0,0),(7649,0,1),(7305,0,2),(7660,0,3),(8107,0,4),(7385,0,5),(7606,0,6),(7618,0,7),(7702,0,8),(7869,0,9),(7080,0,10),(8124,0,11),(7693,0,12),(3836,1,1),(0x5e2463,1,2),(7748,1,3),(0x249d3,1,4),(7858,1,5),(7859,1,6),(7356,1,7),(7469,1,8),(7613,1,9),(7819,1,10),(7783,1,11),(8047,1,12),(36283,1,24),(7078,1,25),(30896,1,26),(0x22245,1,35),(0xb13f2,1,45),(49700,1,46),(0x40444,1,55),(3933,2,2),(7765,2,3),(7720,2,4),(7797,2,5),(7731,2,6),(7677,2,7),(7647,2,8),(8000,2,9),(7718,2,10),(7897,2,11),(7665,2,12),(3843,3,3),(7607,3,4),(7738,3,5),(7714,3,6),(7824,3,7),(7784,3,8),(7517,3,9),(7909,3,10),(7602,3,11),(7840,3,12),(4081,4,4),(7751,4,5),(7878,4,6),(7257,4,7),(7569,4,8),(6904,4,9),(8157,4,10),(7591,4,11),(8468,4,12),(0xd8215,4,34),(0xb50a6,4,52),(0xdec1d,4,54),(4017,5,5),(7948,5,6),(7520,5,7),(7589,5,8),(7134,5,9),(8342,5,10),(7321,5,11),(8158,5,12),(3958,6,6),(7482,6,7),(7559,6,8),(7134,6,9),(8237,6,10),(7349,6,11),(8154,6,12),(4122,7,7),(8000,7,8),(8637,7,9),(7005,7,10),(8034,7,11),(6860,7,12),(3908,8,8),(8389,8,9),(7171,8,10),(8047,8,11),(7253,8,12),(4190,9,9),(7263,9,10),(8015,9,11),(6831,9,12),(4185,10,10),(7280,10,11),(8331,10,12),(0x1ba4af,10,36),(3952,11,11),(7360,11,12),(4373,12,12),(0xab1c5,12,26),(0x66f27,12,50),(0x28601,15,34),(0x4d8a6,15,44),(13014,16,24),(0x373d5,17,36),(32929,19,29),(0x77f3a,22,36),(0x1fb439,24,34),(70758,24,36),(4890,24,39),(26523,24,44),(0xa7b97,24,51),(50937,24,54),(0x731a2,25,34),(0xa6c00,25,44),(0x2fffd,25,48),(2057,25,52),(0x7c5ad,25,54),(0x131339,26,35),(0x6f0d9,26,54),(16419,26,55),(0x4195a,29,36),(31003,29,47),(0x48177,29,50),(0x74aca,29,52),(0x18901,29,54),(0x710e5,29,55),(0x2d548,32,34),(0x3bcdf,32,36),(0x48f47,32,55),(0x238f6,33,35),(0x5b32d,33,55),(0x230410,34,35),(0x250f2,34,45),(0x261b73,34,46),(0x1b4c52,34,48),(0xf333c,34,50),(0x17a2db,34,53),(0x144841,34,55),(0x16d1af,35,36),(0x289786,35,44),(0x3c1192,35,55),(0xa5bf2,36,44),(0x545c2,36,45),(0xa240d,36,48),(0x4ed24,36,53),(11864,44,45),(0xbbbd6,44,46),(0xc31e6,44,48),(0x17b833,44,50),(0x98384,44,53),(0xcca30,44,55),(97923,45,54),(0x48cd3,47,50),(0x80331,47,52),(0x3d293,48,50),(0xa2b22,48,55),(34891,50,50),(0xb6c14,50,52),(0x12631f,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(91,![8,32,12,17,27,15,13,-40,-12,-13,-4,-29,12]),(53,![40,2,-9,-3,16,-16,-10,-2,5,3,-26,15,3]),(478,![16,-18,-40,9,-7,16,16,10,-8,-14,-2,-23,0]),(41438,![3,0,0,0,4,0,0,-3,-2,-2,1,0,2]),(11594,![2,-1,-1,1,1,-4,-4,-1,2,2,2,4,-2]),(88683,![1,1,3,-4,-2,2,0,-1,1,-3,3,0,-4]),(19089,![0,1,0,0,3,2,2,-3,-2,-4,3,-2,4]),(654,![1,-15,1,-4,-29,-18,-18,35,19,37,-26,17,-40]),(92917,![0,1,4,-3,0,1,1,-2,1,1,-2,1,1]),(207,![18,26,27,-19,-28,-20,-20,25,31,-40,29,-21,4])]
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
theorem conclusion : AffineWireTree.Solves t9526 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9526

namespace W113Vega13.C00.N9529
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9529
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9529.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x6a4bd0598ec55c0,0x1001210111000,[.raw 2 0x1f7757f 27 0x3c373c3605350532052c02290a22021d121a06191c187d17013402]⟩,⟨2,0xc25905ef558f5d8,0x120101011000,[.raw 2 0x37ddd7f 10 0x13702012b0222020206]⟩,⟨2,0x649c19e29944438,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x4bdce227b242f98,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013502]⟩,⟨2,0x6291260bcff5258,0x110201000111,[.raw 2 0x35fdfd5 27 0x134023c373c3605350532052c02290a22021d121a06191c187d17]⟩,⟨2,0x7498e3c30840038,0x120100111100,[.raw 2 0x37df55f 10 0x1370222020206012b02]⟩,⟨2,0x361e8a8a0e09ef0,0x2100100111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,0x33a209fa9ad0f20,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9529.length) := [(0x1cc0e586c237f030,11,24),(0x941f2be5286f090,13,17),(0x191762ab1c726b0,13,29),(0x11299259ed6b00d0,13,50),(0x79b0f3220c83b70,13,53),(0xd70bbb995850330,13,54),(0x398929d8919dd20,14,14),(0xa359093cffe9678,14,54),(0x1345d228c1ab2c40,15,35),(0xb569f0ccc203ff8,15,51),(0x1795b2f0203ddd60,15,54),(0xc07e83ef907db2a,15,55),(0x363374bccb5deb0,16,26),(0x3a9cb44ad23fdb0,16,50),(0x32b1841ea1717a0,17,25),(0x93188e3bd422300,17,29),(0x216a492dd0fb18f0,17,34),(0xfb5e80c31f53350,17,36),(0x669537615993470,17,47),(0x1100ea0bc5a68070,17,53),(0x6dd324214c2eb30,18,25),(0x57ae4356f42c7b0,18,34),(0x5b8820c175175f8,18,50),(0x8b0f367b4209f40,18,55),(0x8c0ea433c201560,19,50),(0x4c03ade0f9577ba,19,55),(0x2a1d5ff19fa00e00,20,35),(0x10f45a70a2443280,20,52),(0x121849f0f7e1d5a0,21,54),(0x4e7f5495c7bf7b0,22,25),(0x8b1b143cee326a0,22,35),(0x27085448e84d468,22,44),(0xbe8d2360c2c66a0,23,35),(0x7cd43b137ead620,24,29),(0xeede3dd266ff610,24,35),(0x14843e46ab83db0,24,39),(0xe6a51dd3f11d028,24,53),(0x2866277b15d1a8a8,24,54),(0x433afe06fc5b8f0,25,25),(0xa426bfa1fce3540,25,29),(0x27b13703b8110c0,25,32),(0x1fb187b74ef5d4e0,25,35),(0x43ec6ed31d3d948,25,44),(0x3e40aacc164cae8,25,48),(0x36dd3c74bf95db0,25,51),(0x58e57fa6fa8dea0,26,34),(0x86387075e5aa048,26,50),(0x209f51896c525fd8,26,53),(0x18045fbdef974388,26,55),(0x1285de85fed4aa0,27,29),(0xbe70299f8fe76d0,28,34),(0x135a0f3d3e49c40,29,29),(0x49a01d6cd388c60,29,46),(0x2479ff19e876ad0,29,47),(0x9f5f2747d9dbfc8,29,53),(0x1cf20809345c8010,31,34),(0x13ba4b1834db618,31,44),(0x8b953f9c6f0cf50,32,34),(0x14caf79c13faaab0,33,34),(0xb062ee5eceafbc0,33,36),(0x11cd4719281047f0,33,55),(0x1c416f4455d8e8,35,41),(0x74b996b94e4890,36,39),(0x3214abec0fee208,36,51),(0xa421f2355c1ed8,39,43),(0xd8cdd2f32d77ac,39,46),(0x70115e4d4e3144,41,50),(0x21e62f8e6f947cf,41,55),(0x16935cfcb950a70,42,52),(0x19dc88c8f231b4e4,43,43),(0x9fded45e2df7678,43,44),(0x1fdd54070d81e10,43,51),(0x6fafb50409419b0,44,44),(0x1272dad5ad187224,44,46),(0xb3d8ba16da73f54,44,51),(0x200ea14e6bfe0630,45,54),(0x825add0dfe1a060,48,55),(0xee11442d6612408,50,50),(0xf47e335b4110228,50,53),(0x2594a3e46e54698c,52,52),(0xa1b6542f62a7c7c,53,53),(0xa1bead79c7c8993,53,55),(0x20aa590a4c496ff4,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t9529 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9529

namespace W113Vega13.C00.N9531
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9531
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9531.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x4f0f510,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013502]⟩,⟨2,0x15578c4,0x110101011002,[.raw 2 0x35ddd7f 8 0x138020304013702]⟩,⟨2,0x14f598e,0x110201010001,[.raw 2 0x35fddfd 10 0x1380201360202020106]⟩,⟨2,0x96f5422,0x110101010002,[.raw 2 0x35dddff 8 0x138020137020304]⟩,⟨2,0x6646644,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x80e75a6,0x110021000111,[.raw 2 0x35fdfd5 21 0x12e020f360a320a300a220220041d061908181911]⟩,⟨2,0x1bd1dc4,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0xf4759e,0x1001210111000,[.raw 2 0x1f7757f 21 0xf360a320a300a220220041d061908181911013402]⟩,⟨2,0x7f7c3aa,0x1001010101112,[.raw 2 0x1f77757 8 0x137020304013802]⟩,⟨2,0x9cb936a,0x2100100111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,0x14f598e,0x110201010011,[.raw 2 0x35fddf5 10 0x1380201040136020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9531.length) := [(0x4ef063a8,1,24),(0x20bfbede,1,46),(0x246b05f2,2,44),(0xd5fac8f2,2,47),(0x22d7eab6,3,25),(0x26961358,3,35),(0x19a2d6ea,3,50),(0x50ee2b90,4,54),(0x2319e092a,6,35),(0x59250220,6,44),(0x384bac16,6,47),(0x4bf41398,11,53),(0x22dfe70,13,17),(0xa671740,13,54),(0x32cc204,13,55),(0x69f440,17,25),(0x5081786,17,50),(0x15048732,17,53),(0xeaefd4,18,50),(0x7522b62,21,44),(0x3584bb00,22,35),(0x84f0300,24,34),(0x28a05a9e,24,35),(0xad052f0,24,36),(0x68a4d40,24,44),(0xd11640a,24,51),(0x5a55078,24,52),(0x1ef0d886,24,53),(0x33497e32,24,54),(0x35fdb26,24,55),(0x296f3c2,25,25),(0x9a63066,25,29),(0x44c749e,25,33),(0x70c0ad8,25,45),(0x8ea971b,25,48),(0x108e4689,25,50),(0xca43880,25,53),(0xac30a8c,25,56),(0xaac7550,26,35),(0xb656480,29,29),(0x208665bc,29,46),(0xc7084d6,29,50),(0x2621d95c,29,53),(0xa450740,29,54),(0xa66c6d2,29,56),(0x153773d8,31,35),(0x12479610,32,36),(0xb07ae30,32,44),(0x27fdcb46,32,54),(0xb42559e,32,56),(0x5fecec,33,35),(0x1933d286,33,48),(0x26706914,35,36),(0x2407786,35,39),(0x3fe94b9a,35,44),(0x5603484,35,53),(0x69b7f93,35,54),(0x39f10723,35,55),(0x35c99a8e,36,44),(0x1081c5a8,36,48),(0x6fe1315,43,43),(0x3489c630,43,44),(0x42607b64,44,54),(0x177bc12e,46,48),(0x1a00f10d,47,49),(0x2c85b57a,47,52),(0x261dfd1e,47,54),(0xdf8eb9a,48,50),(0x1dad594a,48,51),(0x13a1d41c,48,52),(0xb8314d5,48,55),(0x521019bb,50,50),(0x27ce35c,50,51),(0x62213501,50,53),(0x216378d5,50,54),(0xe1487dd,50,56),(0xfda0872,53,53),(0x5c44c436,54,56),(0x105fdf6f,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 53
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9531 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9531

namespace W113Vega13.C00.N9535
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9535
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9535.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x4a4cdb0f24,0x1001010111200,[.raw 2 0x1f7757f 6 0x13b02013402]⟩,⟨2,0x2f004a596c,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013502]⟩,⟨2,0x168b3d2700,0x2100100111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,0xfa980dbe4,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x5a7c2e6d0,0x1021010000111,[.raw 2 0x1f77fd5 21 0x13a020f360a320a300a2414230a20061d04191911]⟩,⟨2,0x139f9644c,0x110201000111,[.raw 2 0x35fdfd5 21 0x134020f360a320a300a220220041d061908181911]⟩,⟨2,0x13262c2a88,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x12fece0e3c,0x110101211000,[.raw 2 0x35ddd7f 21 0xf360a320a300a2414230a20061d04191911013702]⟩,⟨2,0x12156d239c,0x1000210111100,[.raw 2 0x1ff755f 8 0x13b022404013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9535.length) := [(0x1873012d190,3,48),(0xed47ce38,15,44),(0x1a4ea87856,15,54),(0x57e8118da8,17,36),(0x2d4c5666d8,17,47),(0x16e022cbc0,17,50),(0xf2b03ffb0,18,25),(0x10a32c1790,18,36),(0x12537e37288,24,35),(0x3475c7cdc,24,53),(0xd6d41c7116,24,54),(0x40579f81b0,24,56),(0x8c1a4fa60,25,25),(0x1f92549bdc,25,26),(0x209c00343c,25,32),(0x10651774be4,25,35),(0x11ccae72538,25,44),(0x407898fea,25,51),(0x8e33611fcc,25,53),(0x246b34ead8,25,56),(0x14a3977aac,26,54),(0x22322565a8,27,35),(0x32acef682e,27,54),(0x1afd684030,28,35),(0x3852787038,29,29),(0x100c37c12e8,29,35),(0x27377063a0,29,45),(0x7215c402c,29,48),(0x19801756f8,29,50),(0xcb229dae98,29,53),(0x136b281348,29,54),(0x6c64cfa8d4,29,57),(0x7cfedc3770,29,59),(0xeb0f2941b8,31,35),(0x1d6abcae3a0,32,35),(0x18b39a21168,32,36),(0x540db0da7c,32,43),(0xd7d04aadc8,32,44),(0x805945fa4,32,46),(0x3143bda78,32,47),(0x20b5141600,32,48),(0x28aa1f1344,33,54),(0x2dcba076a4,34,45),(0xa9e0661dc4,34,56),(0x1b1b5300b5c,35,44),(0x161d786a314,35,46),(0x4bddde6ed4,35,50),(0x1706c7aeaf8,35,57),(0x404cbd7a2fc,36,51),(0xe555bc9914,36,52),(0x31141fc0d64,36,58),(0x926cdf993,41,54),(0x9ec7f24480,43,43),(0x153bc2b1c2,43,58),(0xe199eb65ba,44,44),(0x5519cdc648,44,45),(0x422e7dd0e6,44,46),(0x1b49f9f920,44,48),(0x58d356db74,44,50),(0x3b516a039c,44,58),(0xb736a551c,45,48),(0x10c441ae356,45,53),(0x89cba3d180,45,54),(0x146c6d4681e,46,52),(0x1ae2d714355,46,54),(0x2400362580,46,56),(0xcb8c75f848,46,58),(0x791a03ebc8,47,51),(0x5f72d643c8,48,50),(0x17eed65096,48,57),(0x86625fc2b8,48,59),(0xeee5d9e62e,50,50),(0x174b628f894,50,53),(0xc21f85f75a,50,54),(0x138c86a980,52,54),(0x18fb25454aa,53,53),(0x6c3e270baa,53,54),(0xca78e35cd6,53,56),(0xd28ce2572a,53,59),(0x1062828b52,55,55),(0x848d6e40e4,56,58),(0x4aebf1104,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 62
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9535 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9535

namespace W113Vega13.C00.N9536
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9536
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9536.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x7fd3e1673ffca4488,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013502]⟩,⟨2,0x6343cd1af9086c9fe,0x1001010111102,[.raw 2 0x1f7755f 8 0x12d020204013b02]⟩,⟨2,0x42bdbfa52b68e300a,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013b02]⟩,⟨2,0x2f5cf9a12a947160c,0x1001010111120,[.raw 2 0x1f7755f 8 0x138020404013b02]⟩,⟨2,0xdddb0e495df6a4460,0x110021000111,[.raw 2 0x35fdfd5 21 0x12e020f360a320a300a220220041d061908181911]⟩,⟨2,0x282d1c827746bac8c,0x110101000012,[.raw 2 0x35ddff7 8 0x13b02012d020204]⟩,⟨2,0xed4d7f649e333ecc4,0x110201000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0x86cc4849614f4a912,0x120101000011,[.raw 2 0x37ddff5 17 0x13b02053a052c0a2304200418020d0a0d]⟩,⟨2,0xced71c05a04de924,0x1021010000111,[.raw 2 0x1f77fd5 23 0x13a02053b05390536053205300a220620021d02190f13]⟩,⟨2,0x5111892ef0cd7ea12,0x1001010101120,[.raw 2 0x1f7775f 8 0x13802013b020404]⟩,⟨2,0x672678ea04687fd84,0x110201010011,[.raw 2 0x35fddf5 10 0x13b0204040136020204]⟩,⟨2,0xc38998c9c3a4d5f08,0x2100100111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,0x33cca0ad070adf8cc,0x110101211000,[.raw 2 0x35ddd7f 23 0x53b05390536053205300a220620021d02190f13013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9536.length) := [(0x1afe72ed19e8253714,11,29),(0x2976250ba98a618c4,13,17),(0x6f824b7660f6b8b90,13,18),(0x3cfcb0f0bbba585ec,13,29),(0xf0fa040cf293460dc,13,53),(0x3b0bad96cacd1d7e0,14,47),(0x17951f1e1fad31fc52,14,50),(0x2e6f0c33eeaf11000,15,24),(0x852de150fc5df5728,15,32),(0x56574ccc2ac9d3f1c,15,44),(0x14988d7e1b737baa06,15,50),(0x83883e85115183400,15,54),(0x10277bc56338b46d6,15,58),(0xe39db6d71021967e4,16,50),(0xe747af44691564ce8,16,58),(0x8bb3c9f9184301a0,17,25),(0x2047dfa7cd69326b00,17,47),(0xba9739feb5e701a4,17,50),(0x2803157b49839aa9d8,17,53),(0x3a5c40a34cd6a7b0,18,48),(0xeeaa7fe65a71c5b18,18,50),(0x4c5b18140122aca70,20,32),(0x70bffbf5f527a4c42,20,58),(0x240ff30d5bcb97d208,21,35),(0x3c04dad9154a8685e,21,43),(0xbbd953406b2109104,21,57),(0x3c41832fa15ef34,22,36),(0x96d54f993e463e4a2,22,48),(0xeb435ffa26761bd7a,22,57),(0x51e6fe5314c536a0d8,23,35),(0xb72debdebefd13f26,23,48),(0x5f6293809896711b0,24,24),(0x24beed41877f1b90,24,38),(0x4411708a162cc7e0,24,40),(0x474c565b2a8c8baa96,24,54),(0x6b192ae22534adfe4,25,29),(0x223db38448e03fee0c,25,44),(0x6606c563a27e4c6b0,25,49),(0x5ff7e9b3cd908ec24c,26,35),(0x1a6334e9ddd21f5e5e,26,48),(0x17ecbc5db1cede2490,26,50),(0x792540c34e419ec0a,27,59),(0x1b4b9f355ffcb673c,28,47),(0x4265c6274583ba3de,28,48),(0xb0cc90f4a502f334,28,57),(0x67feee0c2cde69fc,29,29),(0xb3885f88b406ff70,29,40),(0x1b0191e56cf058a8,29,41),(0x11687e28faab12b8,29,54),(0x28c41454e5c9acb84,30,32),(0x330dd5034a3bebb9c,31,35),(0x93e247fedd28b38cc,31,48),(0xd4c5b79c731d0c0ec,31,50),(0xd0f77358120fec8dc,31,59),(0x573d6130655edda6,32,38),(0x4bad156e40fb5e16,32,40),(0x31d0e01a4a31cc9c,32,41),(0x2d498776747d6b03a8,32,43),(0x69f597bb9d84d2b34,32,47),(0x1cd5df562b718c4258,32,54),(0x57a7017a8c9893efdc,33,35),(0x123c84dd54e0592140,33,48),(0x6c0685bce5eead73a,33,50),(0x7e7388905eeecaf8c,33,54),(0xcc0a71e8c37f2de00,33,57),(0x24ee4aea64a9bda9ce,33,59),(0x4e3057183a1bdc3b4,35,39),(0x2b8a10435ee1c6aae,35,42),(0xd94b764fa3fd12f98,36,44),(0x10528c4799ca1b9fa,38,54),(0x1e294ade87282ec46,39,46),(0x79a69c3f6803ad22,39,59),(0x8b54aabe4550c574,40,54),(0x75c4a28b62a7270d18,43,43),(0x1af27c6262cd748c97,47,58),(0x13db9c3b634164fee,50,50),(0x7d5eda656c4270344,53,53),(0x3974c8290c167ebebf,54,58),(0x443d0e056ff7c8216,56,56)]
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
theorem conclusion : AffineWireTree.Solves t9536 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9536

namespace W113Vega13.C00.N9537
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9537
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9537.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x145a5e7,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013502]⟩,⟨2,0xc9c27bb,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02013a020204]⟩,⟨2,0xdac2438,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x11d3ce40,0x2100100111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,0xe3909e6,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9537.length) := [(0x69cce,0,0),(0xd389f,0,1),(0xd389c,0,2),(0xd395a,0,3),(0xd392c,0,4),(0xd38fe,0,5),(0xd3932,0,6),(0xd39e1,0,7),(0xd3992,0,8),(0xd393a,0,9),(0xd396e,0,10),(0xd3988,0,11),(0xd396f,0,12),(0x13bd760c,0,47),(0x69d78,1,1),(0xd3af6,1,2),(0xd3940,1,3),(0xd39ca,1,4),(0xd3a0e,1,5),(0xd39c9,1,6),(0xd37f5,1,7),(0xd38c8,1,8),(0xd397a,1,9),(0xd3909,1,10),(0xd38e7,1,11),(0xd38f7,1,12),(0x1d6b6e48,1,32),(0x69d7b,2,2),(0xd3938,2,3),(0xd39cf,2,4),(0xd3a04,2,5),(0xd39ae,2,6),(0xd37ee,2,7),(0xd38b2,2,8),(0xd3986,2,9),(0xd38f1,2,10),(0xd38e8,2,11),(0xd38f9,2,12),(0xd730d351,2,34),(0x2e8f1b4c,2,36),(0x4138cb6a,2,56),(0x69ca1,3,3),(0xd393d,3,4),(0xd3937,3,5),(0xd393d,3,6),(0xd3954,3,7),(0xd3958,3,8),(0xd3950,3,9),(0xd395b,3,10),(0xd3952,3,11),(0xd393d,3,12),(0x69cb7,4,4),(0xd396d,4,5),(0xd3972,4,6),(0xd38e9,4,7),(0xd391a,4,8),(0xd395e,4,9),(0xd3927,4,10),(0xd393e,4,11),(0xd3938,4,12),(0x14fe5e6ba,4,35),(0xbaa3f550,4,44),(0x1501831a,4,52),(0x20c37083,4,54),(0x69cef,5,5),(0xd3975,5,6),(0xd38b7,5,7),(0xd3911,5,8),(0xd3955,5,9),(0xd396f,5,10),(0xd38c2,5,11),(0xd38e8,5,12),(0x69cc3,6,6),(0xd38d1,6,7),(0xd392a,6,8),(0xd3968,6,9),(0xd3957,6,10),(0xd392d,6,11),(0xd391b,6,12),(0x69d4b,7,7),(0xd39c0,7,8),(0xd3933,7,9),(0xd3980,7,10),(0xd399f,7,11),(0xd39b9,7,12),(0x69cba,8,8),(0xd3945,8,9),(0xd3975,8,10),(0xd395a,8,11),(0xd396b,8,12),(0x69cab,9,9),(0xd3914,9,10),(0xd3963,9,11),(0xd3966,9,12),(0x69ce8,10,10),(0xd3900,10,11),(0xd38fc,10,12),(0x69cf3,11,11),(0xd39af,11,12),(0x69cda,12,12),(28558,14,29),(0x60085aa,14,36),(0x950a42e,14,50),(0xb5a4571,16,24),(0x482fc95,17,58),(0x2409156,18,29),(0x4ae35e1,19,24),(0x3069345,22,47),(0x10a6a85a,24,29),(0x49b0b255,24,35),(0x360942c,24,47),(0x7dc477f,24,48),(0x21163fda,24,49),(0x30ca343,24,52),(0x15494e1d,24,53),(0x2990aab1,24,54),(0x329f616,24,56),(0x24b0f589,24,58),(0x8bd812,25,25),(0x4324cab,25,29),(0x95f2cb,25,32),(0x59eed224,25,35),(0xbb8c520,25,43),(0x4776b6ad,25,44),(0x53932d0,25,54),(0x67ac915,25,56),(0x7da2b71,26,48),(0x32bbab9,26,53),(0x8a276fd,26,58),(0xbf24b84,29,29),(0x4571bf2,29,33),(0x2fc7da77,29,46),(0xaccf462,29,50),(0xccf0cf,29,52),(0x415965f2,29,53),(0x367b600,29,55),(0x2edd9fef,29,58),(0x1b4ee5eb,32,35),(0x1867efa0,32,36),(0x28efdcb,32,47),(0xfcee0a8,32,50),(0xbcb105c,33,34),(0x338f527,33,47),(0xb0d95f8,34,45),(0x360e117e,34,46),(0x1397630d,34,50),(0x22d2a133,35,36),(0x132516498,35,44),(0x1451a83d0,35,58),(0xb0183ad,36,43),(0x3dc8e64f,36,45),(0x6119dde2,36,48),(0x1f2e193e,36,57),(0x142c71b4,44,44),(0xa6d464,44,47),(0x478d3053,44,48),(0x36a50516,44,50),(0x18471523,44,57),(0x12c3a046,44,58),(0x1d324bd5,45,58),(0x297fd4b3,46,56),(0x4441ffc6,47,52),(0x1bfdb1ae,48,50),(0x3dfc1865,48,58),(0x33926aa9,50,50),(0xaafdd0c,50,52),(0x4b01391e,50,53),(0x7083288b,50,54),(0x1189013c,52,53),(0x2136860b,53,53),(0x2c3a8611,53,55),(0xf3e9ec6,53,56),(0x1ec247e3,53,58),(0x2f272259,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x145a80,![2,-6,-13,0,-7,26,2,3,6,-8,36,-40,-26]),(0xcb50d,![2,-4,-4,0,-1,-2,-1,3,1,0,1,1,1]),(0x291ad,![17,-40,-40,2,-11,-19,-11,34,13,-4,5,12,10])]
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
theorem conclusion : AffineWireTree.Solves t9537 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9537

namespace W113Vega13.C00.N9538
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9538
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9538.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xc10798b5d02b4bc,0x110021000111,[.raw 2 0x35fdfd5 21 0x12e020f360a320a300a220220041d061908181911]⟩,⟨2,0x44c669281bf9396,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x15b77bd0ffc14272,0x1021011000011,[.raw 2 0x1f75ff5 21 0x12b020539053205300a230a220420021d04180f11]⟩,⟨2,0xf8d8e3ac7e6602c,0x1001010101120,[.raw 2 0x1f7775f 19 0x138020539053205300a240220041d04190f0f]⟩,⟨2,0x9c8bc62704b5e88,0x120100111100,[.raw 2 0x37df55f 21 0x539053205300a230a220420021d04180f11012b02]⟩,⟨2,0x5d5f23a1405b1dc,0x2100100111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,0xa50f516571c4364,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x29d197d4ffd332c,0x1001210111000,[.raw 2 0x1f7757f 21 0xf360a320a300a220220041d061908181911013402]⟩,⟨2,0x9e2561178dc98be,0x110201010011,[.raw 2 0x35fddf5 21 0x539053205300a240220041d04190f0f0136020204]⟩,⟨2,0x13212fcbf58055a,0x110101211000,[.raw 2 0x35ddd7f 21 0xf360a320a300a2414230a20061d04191911013702]⟩,⟨2,0x4c079d280014404,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9538.length) := [(0x68e162075a8df8,13,14),(0x2e5177601bd0598,13,17),(0x51f1c38e0b712e0,13,18),(0xb3427caf88bdd26,13,57),(0x6a1eb3bd0d07210,14,14),(0x1414e3e0c6c4b94,14,29),(0x148846a1605e2f24,14,48),(0x93ad01f0445efc,15,45),(0x2837ba59ff08ad9a,15,50),(0xef062a6825b5578,17,25),(0x5ef74f98b59f3d4,17,29),(0x1d70c7876762061c,17,47),(0x1ae9fa01046b44a6,17,56),(0x5d7413c9e007504,18,29),(0xe0676159abcc58e,18,48),(0x1c8830cb4ee416c,19,48),(0x157117d56988130,21,35),(0xae3450ac5d24c7e,21,56),(0x144149d8a3d15374,22,25),(0x10694992fed0dd70,22,35),(0xfd58ca3a5518d2,22,48),(0x25fbafbdbf3fc430,22,54),(0x19f4ca3a06361d70,23,35),(0x4b2953fda263c1e,23,50),(0x4e59dfe275cb0e0,24,24),(0x7b8f98c178e932c,24,25),(0xc74e5ea9df6aefc,24,29),(0x3f0a4c9bc255d518,24,34),(0x2463edac86da2570,24,36),(0xea62f2ecbf9280,24,41),(0x1df458b96c0e8586,24,54),(0x222d2c9226d3188,24,57),(0x1393919661af12c,25,26),(0x6baebf7c69cced0,25,28),(0x1bc848931b94a0bc,25,29),(0xb9254ba94d82350,25,32),(0x6695aa71f29484,25,38),(0x7034b9ce5c0cf06,25,44),(0xf37977feb7aa780,25,50),(0x6183f83bcf9317f8,26,35),(0x1ff20445598b4d54,26,36),(0x2009022982537c9a,26,48),(0x3038394dab91da4e,26,50),(0x131878fc1024bffc,26,53),(0xc029608c4579bbe,26,54),(0x3a83035497f9d88,27,48),(0x1d5e2e1299472912,27,57),(0x40892f909b6f5b0,29,29),(0x468f055487d3c28a,29,46),(0xdbcd2d0f7cfd4aa,29,48),(0x421eac09fb7d7d2,29,57),(0x8b027f70b49e9d0,30,35),(0x426b1534cb72f52,30,50),(0x2956db1df500099c,31,35),(0xa47708938511e08,31,48),(0x101b2a38a3ca7f66,31,50),(0x25430952c77da160,32,32),(0x24f917fccd8f6b78,32,50),(0x227fd186be65eeb6,32,54),(0x3832fded6e44f42,32,56),(0x36794c52e279078,33,36),(0x11a0b037f941deba,33,48),(0x57bed422411dbd4,33,53),(0x1ba7362cfb276cb4,33,54),(0x2e1847a03e2fe448,33,57),(0x6a7671ad425661b,38,54),(0x49ed39a6429f17b,38,57),(0x22bb5f01d654438,39,43),(0x286eb2ee03534fe,39,46),(0x1111908b6024c52,41,57),(0x16c987208c025c6,42,57),(0x3e980d944349857,43,43),(0x32c1e2018f8378f6,43,44),(0x2f8d955ce41e91d,43,54),(0x18f60d6d41ae9cf3,44,54),(0x72b715f6b85fbb0,45,47),(0x332ef039f292bbe2,46,56),(0x2a3b98956e5de993,47,57),(0x2688d893b0459bd,48,57),(0x1246f0fb268f1df1,53,53),(0x72b715f6b85fbb0,56,56)]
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
theorem conclusion : AffineWireTree.Solves t9538 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9538

namespace W113Vega13.C00.N9543
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9543
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9543.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x724a997,0x110101020011,[.raw 2 0x35ddff5 21 0x53a0a3605331e240a22061d0219020d1e11013902]⟩,⟨2,0x14430a73,0x2100100111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,0x78efbab,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0xe9aee1,0x110101000211,[.raw 2 0x35ddff5 6 0x13402013902]⟩,⟨2,0xced2cfb,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x44d1164,0x110101021000,[.raw 2 0x35ddf7f 21 0x13a020538053605350a22021b021a041902180f11]⟩,⟨2,0x12afff4,0x1021011000011,[.raw 2 0x1f75ff5 21 0x12b02053a05380535053214220620021d02181411]⟩,⟨2,0x5552d18,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9543.length) := [(0xcca4b,0,0),(0x199670,0,1),(0x199595,0,2),(0x1995cf,0,3),(0x199577,0,4),(0x1993e1,0,5),(0x199728,0,6),(0x199626,0,7),(0x199456,0,8),(0x199679,0,9),(0x199797,0,10),(0x1993da,0,11),(0x1996a4,0,12),(0xccaa2,1,1),(0x199586,1,2),(0x1994d6,1,3),(0x1995eb,1,4),(0x199635,1,5),(0x1995c0,1,6),(0x199506,1,7),(0x19967f,1,8),(0x19967f,1,9),(0x19947c,1,10),(0x19975d,1,11),(0x19954a,1,12),(0x447d1df5,1,55),(0xcca80,2,2),(0x19962d,2,3),(0x199607,2,4),(0x19949d,2,5),(0x1996ae,2,6),(0x19959d,2,7),(0x1994c8,2,8),(0x1996cc,2,9),(0x199577,2,10),(0x19954d,2,11),(0x199658,2,12),(0xcc615,3,3),(0x199823,3,4),(0x199653,3,5),(0x199674,3,6),(0x1993f7,3,7),(0x199623,3,8),(0x19976c,3,9),(0x199864,3,10),(0x199524,3,11),(0x19928a,3,12),(0x6ee08282,3,58),(0xcca96,4,4),(0x1995b5,4,5),(0x19955d,4,6),(0x199665,4,7),(0x19955a,4,8),(0x199489,4,9),(0x199573,4,10),(0x19949a,4,11),(0x1996d1,4,12),(0xcc94b,5,5),(0x199839,5,6),(0x199643,5,7),(0x1992fd,5,8),(0x1998f7,5,9),(0x1996de,5,10),(0x1994b4,5,11),(0x199746,5,12),(0xcc945,6,6),(0x1995be,6,7),(0x1997bf,6,8),(0x19927b,6,9),(0x1994aa,6,10),(0x199795,6,11),(0x199402,6,12),(0xcca6b,7,7),(0x199670,7,8),(0x19963f,7,9),(0x199551,7,10),(0x19963e,7,11),(0x1994e0,7,12),(0xcc99c,8,8),(0x1997fc,8,9),(0x199728,8,10),(0x199483,8,11),(0x199726,8,12),(0xcc770,9,9),(0x199716,9,10),(0x199349,9,11),(0x1994c5,9,12),(0xcc84e,10,10),(0x199a9e,10,11),(0x1995ce,10,12),(0x7a3f78ff,10,35),(0x57571313,10,51),(0xcc7b0,11,11),(0x19970f,11,12),(0x79b10942,11,58),(0xcc9a5,12,12),(0x3542b4c,13,51),(0x2f88129,13,58),(0x323eacd2,17,34),(0x2c37083,17,49),(0x6806717,17,53),(0x4919b6b,18,25),(0x1489fc34,18,58),(0x1edb3d21,20,35),(0x3562899,20,49),(0x2a7a9fe,20,51),(0x18b2b2d,22,35),(0xbfc967,22,49),(0x3839621,24,25),(0x757b74d1,24,34),(0x2bb03e96,24,36),(0x337d1cb,24,39),(0x1478c1a4,24,49),(0x28a9eeff,24,55),(0x49d9454,25,34),(0xae3e73d5,25,35),(0x26f7258f,25,44),(0x3772674,25,53),(0x20b8eca2,25,58),(0x225cd06,28,35),(0x493f66d,29,34),(0xcb86080,29,35),(0x3e580674,29,36),(0x3a270a,29,39),(0x4d5fa,29,42),(0x8034059,29,51),(0x6db8ac,29,53),(0x4196a97,29,58),(0x95d9bed,30,35),(0xab79998,30,58),(0x1f38fc9a,31,35),(0x1992a4a7,32,34),(0x3760eb3d,32,36),(0x288cb7,32,39),(0xe4c6104,32,49),(0x6fe6e3,33,39),(0x4cef249,33,49),(0x34d82ec,33,55),(0x6bcd2280,34,50),(0x39b991a5,34,51),(0x67fd4153,34,58),(0x1ec961b7,35,43),(0xa4f2061a,35,44),(0x2350ffdb,35,51),(0x27798bcd,36,50),(0x1c36ff52,36,52),(0x15b257a1,36,54),(0x577136,39,50),(0x53cb981,39,52),(0xe35eb6,39,58),(0x1db47163,43,44),(0x19b2c699,44,45),(0x1db2e4bf,44,46),(0xa4925c4,44,50),(0x1fd4a133,44,51),(0x175c2c2a,44,58),(0x3f5c8e2b,45,58),(0x2d2a3632,47,51),(0x141bcaa1,47,52),(0x6509c446,49,54),(0x467afa1,50,51),(0x5502100b,50,53),(0x31c101ae,51,56),(0x39adf658,51,57),(0x20ea783d,52,55),(0x1c89dd55,53,53),(0x2efa3c4b,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2b50263,![1,-3,0,-1,-2,1,1,0,1,-1,3,-4,0]),(0x2476a5,![10,-6,3,8,4,3,-14,0,4,12,-27,40,-8]),(0x4759b2f,![1,1,-4,0,3,3,2,-3,3,0,-4,-2,2]),(0x67ccd,![11,-2,12,-40,8,26,-23,-8,22,-28,12,2,-29]),(0xffb36,![4,5,4,40,-10,12,-20,9,6,-36,-5,-7,5]),(0x2165bb6,![1,3,2,-1,4,-2,-2,-2,-2,-2,-2,4,1]),(0x94d0a,![18,-17,-3,8,2,27,-2,-14,28,-2,-40,16,2])]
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
theorem conclusion : AffineWireTree.Solves t9543 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9543

namespace W113Vega13.C00.N9545
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9545
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9545.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0xd1506a1,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013502]⟩,⟨2,0xe5ef5e1,0x2100100111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,0x535da33,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x9cf7028,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x7b9a7bb,0x1001010101120,[.raw 2 0x1f7775f 19 0x13b020536053205301e240a23081d0219190f]⟩,⟨2,0x73bdb15,0x110101010021,[.raw 2 0x35dddfd 19 0x536053205301e240a23081d0219190f013b02]⟩,⟨2,0x22c0053,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9545.length) := [(0xb7694,0,0),(0x16ec0f,0,1),(0x16e951,0,2),(0x16ec36,0,3),(0x16eee6,0,4),(0x16ecb3,0,5),(0x16ed7a,0,6),(0x16eb03,0,7),(0x16eded,0,8),(0x16edd4,0,9),(0x16ed16,0,10),(0x16ec19,0,11),(0x16eb83,0,12),(0xb7559,1,1),(0x16ec49,1,2),(0x16ed6e,1,3),(0x16eb35,1,4),(0x16ed09,1,5),(0x16ee6f,1,6),(0x16ef88,1,7),(0x16ed43,1,8),(0x16ed2c,1,9),(0x16ee28,1,10),(0x16ea55,1,11),(0x16eade,1,12),(0xb744d,2,2),(0x16edb0,2,3),(0x16ec8b,2,4),(0x16eee6,2,5),(0x16f02e,2,6),(0x16ec9e,2,7),(0x16ee65,2,8),(0x16f220,2,9),(0x16ec7c,2,10),(0x16e71e,2,11),(0x16ed21,2,12),(0xb7663,3,3),(0x16ec30,3,4),(0x16eaaa,3,5),(0x16ead1,3,6),(0x16eb31,3,7),(0x16efdd,3,8),(0x16eb60,3,9),(0x16ed4a,3,10),(0x16f1c0,3,11),(0x16ea1c,3,12),(0xb765f,4,4),(0x16ec49,4,5),(0x16ecd5,4,6),(0x16edf3,4,7),(0x16eba2,4,8),(0x16e9c2,4,9),(0x16ef02,4,10),(0x16ee43,4,11),(0x16eabb,4,12),(0xb75f3,5,5),(0x16ed5d,5,6),(0x16ebd0,5,7),(0x16ed37,5,8),(0x16eafd,5,9),(0x16ed12,5,10),(0x16efea,5,11),(0x16eb46,5,12),(0xb7668,6,6),(0x16ec21,6,7),(0x16e8f0,6,8),(0x16ebae,6,9),(0x16ea75,6,10),(0x16ec80,6,11),(0x16f02d,6,12),(0xb7449,7,7),(0x16ef2f,7,8),(0x16eee0,7,9),(0x16ea4d,7,10),(0x16ee74,7,11),(0x16ed94,7,12),(0xb74a2,8,8),(0x16ebd5,8,9),(0x16eb42,8,10),(0x16eae6,8,11),(0x16f10b,8,12),(0xb74a8,9,9),(0x16ed29,9,10),(0x16ef7d,9,11),(0x16ec13,9,12),(0xb752a,10,10),(0x16ece2,10,11),(0x16efe0,10,12),(0xb7396,11,11),(0x16ee15,11,12),(0xb739c,12,12),(0x33b5c96,15,51),(0x3740123,18,25),(0x10a89da1,18,36),(0x247bd43,22,35),(0x1ff156cf,23,35),(0xaf50ca5,23,44),(0x6199c63c,24,34),(0x38b90d4,24,35),(0x64c81ed4,24,36),(0x1c60e77,24,39),(0x240f2029,24,51),(0x27f7d7fd,24,55),(0x299d9ab,25,29),(0x879df5c,25,32),(0x35eeae61,25,35),(0x2088bd27,25,44),(0x9d1802f,25,48),(0x6112709,26,35),(0x4fcb68ac,29,36),(0x4503d43,29,49),(0x1caddc6b,29,55),(0x24388300,31,35),(0x32e9f9eb,32,34),(0x1b5eba82,32,36),(0xa9627f,32,39),(0xd1ad810,32,51),(0x135ae5b7,32,55),(0xdbd486,33,55),(0x73d991f,34,46),(0xbf2fafb,34,47),(0x438ca3ff,34,50),(0x15c60156,34,55),(0x1d3a8a1e,34,59),(0xa397ebca,35,44),(0x14bc2c93,35,50),(0x6678acf,35,51),(0x12367ef4,35,58),(0x5047e7df,35,59),(0x734d13,36,45),(0x5d15d68e,36,50),(0x1b503b11,36,52),(0x50262e65,36,53),(0x35ca5570,36,54),(0x2ba74bb5,36,55),(0x1d82d96f,36,56),(0x511e78,39,50),(0x5b8e1f,39,52),(0xad1e2,39,54),(0x24d89473,43,43),(0x36627ea,43,51),(0x1bbae761,43,52),(0x21ad5b8,43,54),(0x3d1cd1df,44,46),(0x40b274a,44,51),(0x39be043,46,51),(0x1a54a884,47,49),(0x1c207c3c,47,51),(0x18492bcd,47,52),(0xcec1f2c,47,58),(0x30f1ed78,48,50),(0x31f5623a,48,51),(0x1cbcd45a,49,50),(0x29f97c3e,49,54),(0x72b669c,50,53),(0xe3f226e,51,56),(0x10cb3432,51,57),(0x9dd82c7,52,59),(0x9f20b9a,53,59),(0xccd302d,54,55),(0x17e92d43,55,59),(0x2827fe7,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1327f0,![1,4,4,-3,1,-1,-2,-4,-1,-1,-3,4,3]),(16991,![10,40,36,-27,10,-13,-22,-37,-11,-11,-31,37,28]),(0x2fc50,![6,-19,-6,-1,-22,9,20,5,6,3,21,-40,9]),(0x3d8aaa3,![1,2,4,-4,-2,-3,0,1,-1,-2,3,0,-1]),(0x1513e6,![7,-5,-14,-40,31,8,34,-31,-2,-3,5,4,-11]),(0x1e7a58,![4,3,21,-4,1,1,-11,-10,7,5,-34,40,1]),(0x5af43,![17,-23,-37,35,31,-3,-40,-3,8,-13,7,17,-7]),(0x3a70802,![0,1,2,4,-2,-1,0,2,-3,-3,0,0,1]),(0x73b299a,![0,1,0,-1,-3,1,3,1,-1,0,3,-4,-1]),(0x61d25,![5,6,-3,-13,-28,13,34,14,-12,0,27,-40,-11]),(0xce4d1,![17,-5,40,7,-26,-11,-19,34,-19,-35,8,17,-1]),(47913,![15,20,21,-40,-4,-36,-16,6,34,11,-14,-32,30]),(0x100e71,![4,3,-10,33,3,15,-23,14,-32,11,-16,-33,40])]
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
theorem conclusion : AffineWireTree.Solves t9545 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9545

namespace W113Vega13.C00.N9546
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9546
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9546.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0xa749416,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0xc7978d8,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013502]⟩,⟨2,0x20a38ec,0x110101020011,[.raw 2 0x35ddff5 19 0x536053205301e240a23081d0219190f013902]⟩,⟨2,0x86a6b8e,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0xf2d6adf,0x2100100111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,0x84a0d31,0x110101020001,[.raw 2 0x35ddffd 8 0x13b020139020104]⟩,⟨2,0x2c0a088,0x1001010121110,[.raw 2 0x1f77757 8 0x139020104013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9546.length) := [(0x4c2b2,0,0),(0x981bb,0,1),(0x97f1c,0,2),(0x98070,0,3),(0x986b0,0,4),(0x9801e,0,5),(0x9840f,0,6),(0x97eb2,0,7),(0x98462,0,8),(0x987ee,0,9),(0x97e10,0,10),(0x98336,0,11),(0x98434,0,12),(0x4c1ec,1,1),(0x9804b,1,2),(0x97f7f,1,3),(0x984cf,1,4),(0x98411,1,5),(0x98834,1,6),(0x97e37,1,7),(0x98307,1,8),(0x986eb,1,9),(0x97e09,1,10),(0x98579,1,11),(0x98231,1,12),(0xbfa0345,1,59),(0x4c17a,2,2),(0x98264,2,3),(0x9826a,2,4),(0x987ce,2,5),(0x98533,2,6),(0x97dc1,2,7),(0x98516,2,8),(0x98288,2,9),(0x98111,2,10),(0x989a5,2,11),(0x97edb,2,12),(0x4c3e3,3,3),(0x985ac,3,4),(0x9819e,3,5),(0x97ccb,3,6),(0x983b7,3,7),(0x985b8,3,8),(0x97f54,3,9),(0x9811d,3,10),(0x9858d,3,11),(0x982b5,3,12),(0x4c44d,4,4),(0x97e22,4,5),(0x97bc1,4,6),(0x983ea,4,7),(0x982b9,4,8),(0x97fe9,4,9),(0x97b5c,4,10),(0x98276,4,11),(0x9882c,4,12),(0x4c192,5,5),(0x980fa,5,6),(0x984f5,5,7),(0x982fc,5,8),(0x97e86,5,9),(0x98566,5,10),(0x982ed,5,11),(0x981bc,5,12),(0x4c3c4,6,6),(0x9867c,6,7),(0x97c6b,6,8),(0x984d5,6,9),(0x987cf,6,10),(0x97b16,6,11),(0x9825f,6,12),(0x4c09d,7,7),(0x983fb,7,8),(0x98466,7,9),(0x9857b,7,10),(0x9822b,7,11),(0x97ffa,7,12),(0x4c11b,8,8),(0x97d4d,8,9),(0x9809a,8,10),(0x98427,8,11),(0x983ec,8,12),(0x4c382,9,9),(0x9824d,9,10),(0x97d7a,9,11),(0x985b9,9,12),(0x4c8eb,10,10),(0x97b0a,10,11),(0x97bef,10,12),(0x4c5e9,11,11),(0x983b5,11,12),(0x4c2c6,12,12),(0x7f9d28a,17,25),(0x17eeb4a9,17,34),(0x103b243,17,36),(0x70b90f8,24,25),(0x2d3ad0d9,24,34),(0x1a0a758c,24,35),(0x1846bfd,24,36),(0x2ce0d9a,24,39),(0x3044504,24,48),(0x200bd6c4,24,51),(0x9b99550,24,53),(0x114442f3,24,55),(0x1e93eb5,25,29),(0xaf08af6,25,32),(0x68ad632b,25,35),(0x43f35d3a,25,44),(0x3dd2eb6,29,35),(0x21aa374f,29,36),(0x7aaed96,29,51),(0xa66a986,29,55),(0xfbec216,29,59),(0x1ef8f906,31,35),(0x2e67cd90,32,34),(0xcd62a17,32,36),(0x710eae,32,39),(0x30143f4d,32,51),(0x1a291a8e,32,55),(0x510115,33,39),(0xe39bdbf,34,47),(0x16d46461,34,50),(0x10f4689c,34,53),(0x11b66687,34,54),(0xecba002,34,55),(0x3daa8dcf,34,57),(0xc1377e5,35,43),(0xa8b5acc4,35,44),(0x63cce4db,35,51),(0xe96132,35,55),(0x6fd7a797,35,59),(0x50354a,36,39),(0x14510cd1,36,50),(0x16d9cd67,36,54),(0x2dff2c83,36,57),(0x53a176,38,51),(0x23250f7,39,50),(0x1c7ed6,39,52),(0xcaa59f,39,54),(0x968770,39,59),(0x6910c16,43,43),(0xad8c41d,43,44),(0x2113c265,43,51),(0x91fa617,44,45),(0x3e66d344,44,46),(0x398391af,44,51),(0x14aae37a,44,55),(0x6ef3fe3,44,59),(0x21eea92e,47,49),(0x221b8ad3,47,51),(0x140e3981,47,52),(0x2937647e,47,58),(0x4ca4c0c,47,59),(0xf3a70f,48,50),(0x40a78a7a,48,51),(0x1ab05b7c,49,54),(0x1bf3304d,50,53),(0x37b0a8c1,51,56),(0x137fba46,51,57),(0x249acdb,53,55),(0x107e6b7,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x107cd7b,![0,2,1,1,2,-1,-1,-1,0,1,-4,4,1]),(0x1498bb,![1,-23,-10,-9,-16,7,6,10,1,-6,40,-36,-6]),(0x6dba5c,![0,2,0,-2,-1,1,4,0,-2,1,-1,-1,0]),(0x23ae06,![4,-24,3,25,7,-9,-40,2,17,-14,8,9,-1]),(0xaf851,![14,15,31,-17,-2,1,-20,-17,14,2,-40,32,10]),(0x46f2493,![1,0,4,-4,-2,-4,3,0,-4,1,3,0,1]),(0x2d969,![40,6,-37,-5,35,-26,4,-5,-15,34,-32,-30,32]),(0x37530,![17,-14,16,38,-3,-30,-40,26,-18,-15,5,5,13]),(0x13c978,![1,-10,-4,32,14,-3,-20,1,9,4,-39,40,4]),(0xe4fee,![29,7,-29,17,10,18,7,1,-40,4,-10,-17,2]),(0x1946684,![1,0,3,3,-4,1,-4,2,-3,-3,4,2,-2]),(0x6ad7a,![8,6,7,-25,-40,-4,32,-1,-20,37,32,-13,-18]),(0x24a17,![16,-15,-40,26,10,-9,22,12,-27,-34,34,-35,14]),(0x44d9c,![21,29,40,-1,-25,-21,-36,30,-17,-25,4,-16,17])]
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
theorem conclusion : AffineWireTree.Solves t9546 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9546

namespace W113Vega13.C00.N9547
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9547
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9547.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x40406,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013502]⟩,⟨2,66366,0x1001010111102,[.raw 2 0x1f7755f 8 0x12d020204013902]⟩,⟨2,0x22bdd,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013902]⟩,⟨2,0x3438f,0x110201000011,[.raw 2 0x35fdff5 22 0x13902012a01290128012701261421141a461801af11]⟩,⟨2,0x1e911,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x1abee,0x2100100111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,79504,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9547.length) := [(14905,0,0),(29724,0,1),(29944,0,2),(29938,0,3),(29960,0,4),(30001,0,5),(30065,0,6),(29891,0,7),(29896,0,8),(29847,0,9),(29948,0,10),(29710,0,11),(29942,0,12),(15263,1,1),(29665,1,2),(29919,1,3),(30441,1,4),(29993,1,5),(29318,1,6),(29493,1,7),(29992,1,8),(30279,1,9),(29587,1,10),(30307,1,11),(30138,1,12),(0x4245f,1,55),(15237,2,2),(29816,2,3),(29331,2,4),(29803,2,5),(30414,2,6),(30115,2,7),(29856,2,8),(29658,2,9),(29981,2,10),(29713,2,11),(30095,2,12),(55828,2,39),(14954,3,3),(30031,3,4),(29890,3,5),(29932,3,6),(29889,3,7),(29961,3,8),(29932,3,9),(30015,3,10),(29813,3,11),(29789,3,12),(0x2aff5e,3,48),(15402,4,4),(29867,4,5),(29551,4,6),(29317,4,7),(29798,4,8),(30064,4,9),(30142,4,10),(29646,4,11),(29787,4,12),(14952,5,5),(29774,5,6),(29979,5,7),(29956,5,8),(29974,5,9),(29828,5,10),(30162,5,11),(29881,5,12),(15254,6,6),(30230,6,7),(29769,6,8),(29527,6,9),(30265,6,10),(29181,6,11),(29868,6,12),(9212,6,29),(0x3cd91,6,54),(79558,6,56),(15189,7,7),(30018,7,8),(29810,7,9),(29897,7,10),(30061,7,11),(29823,7,12),(0x85b77,7,44),(14970,8,8),(30001,8,9),(29821,8,10),(30155,8,11),(29920,8,12),(15070,9,9),(29750,9,10),(30364,9,11),(29927,9,12),(0xc3026,9,25),(0xad55b,9,55),(15207,10,10),(29048,10,11),(29695,10,12),(0x1d9db7,10,57),(15727,11,11),(30205,11,12),(0x6850b,11,55),(15046,12,12),(14320,15,44),(0x22708,17,25),(0x277d3,17,47),(0x50c39,17,50),(42442,17,53),(0x1bae5,23,35),(57137,24,32),(0xbda0a,24,34),(60028,24,38),(17099,24,39),(0x217cd,24,48),(0x4e6a1,24,49),(0xd780d,24,50),(0xc5d09,24,57),(0x1ebe8,25,32),(0xed080,25,35),(0xd2fcf,25,44),(21446,25,49),(52756,26,48),(2589,27,39),(0x7bc44,28,35),(0x5ea37,29,48),(0x205d7,29,51),(0x1b700,29,55),(0x8ac64,29,57),(25969,30,32),(0xba3f4,30,35),(0x1a412,31,57),(59270,32,32),(0x71e47,32,35),(43742,32,36),(0xb1675,32,43),(0x842e0,32,44),(24583,32,46),(0x5732f,32,47),(0x6da47,32,57),(0xfcde1,33,35),(0xa3ecd,33,57),(0xa758c,34,55),(35957,35,40),(52114,35,41),(0x3ae64e,35,44),(0x144d25,35,47),(0x91ec0,35,50),(0x11b366,35,54),(0x1638e3,36,44),(21672,38,50),(12068,39,46),(12109,39,52),(9499,39,55),(0xeec6f,43,43),(0x16bb40,43,44),(90444,43,54),(1851,43,56),(53639,44,44),(0xb77a5,44,47),(16944,44,48),(0x13ac83,44,50),(0x6a386,45,48),(0xa5a04,46,56),(0x1e06bd,46,57),(0x647eb,47,56),(0xcb460,47,57),(0x21320,49,55),(0xdd8f3,50,50),(0xd6a4a,50,53),(0xa8aec,50,57),(0xbaf86,53,53),(13689,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(807,![6,-25,16,1,-10,-6,30,9,-6,-17,22,-40,-7]),(225,![1,31,40,-13,-3,-13,8,-31,-13,-9,-11,-9,36]),(451,![0,17,-19,6,40,-4,-8,-24,-4,5,19,-29,-9]),(240,![40,0,-1,22,-3,-23,-31,14,-23,-19,7,4,9])]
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
theorem conclusion : AffineWireTree.Solves t9547 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9547

namespace W113Vega13.C00.N9548
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9548
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9548.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x37eab,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020138020204]⟩,⟨2,0x3d70f,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x32fc5,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,3202,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013502]⟩,⟨2,0x4b03f,0x2100100111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9548.length) := [(5820,0,0),(11742,0,1),(11865,0,2),(11849,0,3),(11903,0,4),(11747,0,5),(11721,0,6),(11688,0,7),(11783,0,8),(11818,0,9),(11628,0,10),(11808,0,11),(11835,0,12),(5748,1,1),(11308,1,2),(11773,1,3),(11604,1,4),(11885,1,5),(11754,1,6),(12081,1,7),(12038,1,8),(11720,1,9),(11816,1,10),(11442,1,11),(11682,1,12),(44188,1,18),(44487,1,28),(0x47d27,1,32),(0x2efcbd,1,35),(0x7c576,1,49),(0x2f907,1,55),(5455,2,2),(11562,2,3),(11422,2,4),(11939,2,5),(11713,2,6),(12425,2,7),(12312,2,8),(11819,2,9),(11764,2,10),(11109,2,11),(11784,2,12),(5712,3,3),(11880,3,4),(11593,3,5),(11835,3,6),(11707,3,7),(12008,3,8),(12035,3,9),(11418,3,10),(11725,3,11),(12094,3,12),(5624,4,4),(11956,4,5),(11698,4,6),(12179,4,7),(11714,4,8),(11403,4,9),(12257,4,10),(11475,4,11),(11290,4,12),(0x10d821,4,34),(0x29bf4f,4,56),(5814,5,5),(11786,5,6),(11549,5,7),(11754,5,8),(11966,5,9),(11465,5,10),(11904,5,11),(12031,5,12),(5882,6,6),(11769,6,7),(11741,6,8),(11707,6,9),(11845,6,10),(11710,6,11),(11657,6,12),(5607,7,7),(11438,7,8),(11919,7,9),(11506,7,10),(12246,7,11),(12011,7,12),(0xd8490,7,44),(5580,8,8),(11432,8,9),(12153,8,10),(12116,8,11),(11367,8,12),(5653,9,9),(12331,9,10),(11731,9,11),(11202,9,12),(0xc6191,9,34),(64990,9,36),(5507,10,10),(11847,10,11),(12461,10,12),(5628,11,11),(11669,11,12),(5553,12,12),(59510,14,24),(0x1c0cb,15,44),(0x67101,17,34),(0x29258,17,36),(0x47901,17,56),(0x1e8a8,19,24),(36477,20,25),(18756,20,50),(83150,24,25),(0x1c4af8,24,34),(31742,24,39),(3693,24,42),(59314,24,44),(0x32d31,24,49),(11791,24,50),(0x79157,24,51),(76432,24,56),(59207,25,29),(0x1969b8,25,35),(0x2e3b0,25,43),(0x196cc2,25,44),(32947,25,48),(0x33d69,26,48),(0x3a3a2,28,34),(33344,29,29),(32840,29,34),(0x30941,29,36),(36369,29,50),(0x561bd,29,52),(0x5ca3f,29,53),(59668,29,54),(0x2326e,29,55),(0x5b3c7,29,56),(0x38ab4,32,34),(0x4dd66,32,44),(65378,32,50),(80268,32,56),(0x51514,33,34),(0x148ab8,34,50),(0xd7bb2,34,54),(0x351bc,34,55),(0x1c63aa,35,36),(0x1d5119,35,44),(0x1f8116,35,56),(79037,36,44),(0x6963a,36,48),(0x4a3cd,36,49),(0x191c08,36,53),(0x38f31,36,55),(17947,38,56),(27929,39,50),(4955,39,54),(93153,44,45),(0x27ca1,44,46),(0x194ba0,44,48),(0x20a454,44,50),(0xa595b,44,56),(0x69d3c,45,56),(22333,47,49),(0x183d60,47,52),(65565,48,50),(30333,48,54),(0x3a9b1,48,56),(0x49f6c,49,50),(0xbb355,49,54),(0x12033f,50,53),(11891,52,53),(20601,53,56),(0x4bc6b,54,56),(0x107219,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x22a88,![1,0,1,0,-1,-2,-1,0,0,1,-3,4,1]),(45315,![1,1,-1,-1,1,3,3,-2,-2,-1,0,-4,2]),(29312,![1,-2,-3,2,-3,2,-1,3,0,-3,4,-2,-4]),(563,![7,-16,-25,16,-34,19,-5,31,-4,-30,40,-22,-38]),(324,![2,-18,-40,-19,-3,0,1,24,38,20,-21,-27,22])]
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
theorem conclusion : AffineWireTree.Solves t9548 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9548

namespace W113Vega13.C00.N9551
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9551
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9551.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,64755,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x40073,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013502]⟩,⟨2,0x1b797,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x402c2,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x41a90,0x2100100111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,28657,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b0201390137013506]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9551.length) := [(2313,0,0),(4871,0,1),(5884,0,2),(4672,0,3),(4828,0,4),(4962,0,5),(4705,0,6),(5320,0,7),(5588,0,8),(5277,0,9),(4432,0,10),(5266,0,11),(5187,0,12),(2521,1,1),(4636,1,2),(4892,1,3),(5289,1,4),(5370,1,5),(5238,1,6),(4920,1,7),(5045,1,8),(5366,1,9),(4861,1,10),(4479,1,11),(5313,1,12),(2063,2,2),(6391,2,3),(5112,2,4),(5155,2,5),(4607,2,6),(5452,2,7),(3735,2,8),(4002,2,9),(5837,2,10),(4994,2,11),(5268,2,12),(2265,3,3),(4530,3,4),(4378,3,5),(4791,3,6),(5531,3,7),(5659,3,8),(5306,3,9),(4475,3,10),(5778,3,11),(4993,3,12),(0x9e63c,3,44),(2508,4,4),(5086,4,5),(5503,4,6),(4596,4,7),(5512,4,8),(5361,4,9),(4958,4,10),(5172,4,11),(4553,4,12),(2393,5,5),(5527,5,6),(4488,5,7),(5526,5,8),(5275,5,9),(5064,5,10),(5459,5,11),(4450,5,12),(2614,6,6),(4625,6,7),(5147,6,8),(5406,6,9),(4763,6,10),(4279,6,11),(5384,6,12),(2708,7,7),(4724,7,8),(4454,7,9),(5453,7,10),(5546,7,11),(4914,7,12),(2190,8,8),(4796,8,9),(5447,8,10),(4553,8,11),(5085,8,12),(2565,9,9),(5449,9,10),(4485,9,11),(4907,9,12),(0x45572,9,25),(2179,10,10),(4706,10,11),(5618,10,12),(2678,11,11),(5525,11,12),(2157,12,12),(50426,17,25),(96398,17,36),(0x244a1,17,47),(82701,18,29),(64409,18,47),(0x2d22fe,24,34),(0x5d3e6,24,35),(18356,24,39),(0x3a720,24,44),(70380,24,48),(58081,24,49),(0xd825c,24,51),(83275,24,53),(5868,25,29),(0x4e310,25,32),(0x1a5765,25,35),(0x254f1,25,43),(0xb53e9,25,44),(56878,25,45),(48987,25,54),(0x3cb82,25,56),(27924,25,57),(0x98a31,29,35),(0xd7b87,29,36),(1717,29,39),(73942,29,48),(58383,32,44),(0x5e014,33,34),(47523,34,48),(0x2232e9,34,50),(0x76225,34,51),(0x16352f,35,36),(0x1ce9ee,35,44),(0x108cfe,35,55),(0x47992,36,48),(0xa51ef,36,53),(0x1929c,36,54),(0x9008c,36,55),(0x5bc14,36,56),(12607,39,50),(8730,39,51),(14849,39,55),(6732,39,57),(19567,40,55),(0x5f55f,43,43),(0x378fb,43,46),(0x55863,43,51),(0x64cb1,43,55),(0x34407,44,45),(0x172168,44,46),(72655,44,50),(0xa6038,44,54),(0x3b9f3,45,48),(0x30f11,45,55),(0x2faa5,46,49),(0x14d7c7,46,55),(0x7229c,47,49),(0x35597,47,51),(0x1c830,47,52),(0x3d4e7,47,54),(0xb26ba,48,50),(0x5f246,48,51),(0x9421e,48,55),(0x3eecd,48,57),(0x15c5bd,49,54),(0x5f996,50,53),(16774,50,55),(0x39e3b,51,55),(52751,51,56),(0x4e564,51,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(610,![14,13,-18,-21,-7,-40,33,-8,-10,11,30,22,-10]),(439,![3,13,-25,17,40,5,-22,-39,1,-15,-8,5,17]),(90821,![1,-1,1,-1,1,0,-2,0,2,0,-3,4,-1]),(668,![10,-10,12,-11,8,3,-18,-3,20,-2,-27,40,-9]),(361,![8,17,-1,-5,-14,-17,22,-19,0,-16,35,27,-40]),(51999,![0,0,3,-4,-3,-2,2,0,-1,3,2,-3,1]),(70429,![0,1,4,-1,2,-3,-2,-1,2,0,-4,2,3]),(960,![3,2,2,3,-2,-2,-4,2,-4,-1,1,-1,2]),(2448,![1,2,26,-14,-12,-9,7,-3,-5,-36,25,40,-31]),(91224,![2,0,0,-4,-2,-2,1,3,0,1,3,-4,-1]),(647,![18,-1,4,-36,-25,-20,7,25,-2,5,35,-40,-10]),(1554,![17,-3,-40,34,8,14,0,0,-32,-15,22,-22,8]),(877,![6,-20,29,28,-22,-16,-31,40,-15,-18,-1,16,15])]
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
theorem conclusion : AffineWireTree.Solves t9551 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9551

namespace W113Vega13.C00.N9552
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9552
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9552.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x480a8,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013502]⟩,⟨2,0x1d948,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,64505,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x3d501,0x2100100111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,0x41756,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9552.length) := [(8936,0,0),(17933,0,1),(16657,0,2),(17013,0,3),(16461,0,4),(16269,0,5),(16618,0,6),(16961,0,7),(15723,0,8),(16283,0,9),(17750,0,10),(16730,0,11),(16683,0,12),(9090,1,1),(16559,1,2),(16395,1,3),(16492,1,4),(16231,1,5),(17177,1,6),(16413,1,7),(16012,1,8),(16224,1,9),(17567,1,10),(16571,1,11),(16785,1,12),(8289,2,2),(17677,2,3),(16936,2,4),(17051,2,5),(16371,2,6),(17678,2,7),(16439,2,8),(16454,2,9),(18297,2,10),(16402,2,11),(16034,2,12),(9440,3,3),(15968,3,4),(16430,3,5),(15695,3,6),(17689,3,7),(16391,3,8),(17008,3,9),(16573,3,10),(17700,3,11),(17077,3,12),(0xd6034,3,34),(21139,3,48),(8562,4,4),(17183,4,5),(17398,4,6),(16504,4,7),(17740,4,8),(17372,4,9),(15891,4,10),(16732,4,11),(17218,4,12),(8665,5,5),(16960,5,6),(16831,5,7),(17641,5,8),(17523,5,9),(15842,5,10),(16829,5,11),(17199,5,12),(9016,6,6),(15660,6,7),(17545,6,8),(16786,6,9),(16330,6,10),(16873,6,11),(17174,6,12),(8827,7,7),(16469,7,8),(17327,7,9),(16309,7,10),(17573,7,11),(17066,7,12),(8970,8,8),(17194,8,9),(16495,8,10),(16604,8,11),(16803,8,12),(8766,9,9),(16510,9,10),(16076,9,11),(16933,9,12),(8013,10,10),(18803,10,11),(17399,10,12),(8041,11,11),(15815,11,12),(0x19e592,11,24),(58955,11,32),(0x1a97d,11,54),(8323,12,12),(52862,17,25),(0x29bcc,17,47),(43363,18,29),(83215,19,29),(58601,23,44),(0x26c53,24,25),(0x1e9f12,24,34),(0x1d7ca,24,35),(0x1c2da,24,36),(4712,24,37),(0x64253,24,49),(0x6f46e,24,51),(0xb9aac,24,57),(61998,25,28),(20403,25,29),(0x41667,25,32),(0x2629c7,25,35),(19015,25,43),(0x14738c,25,44),(72502,25,48),(0x1add5,25,49),(72798,25,55),(19945,25,56),(8325,29,29),(0x617ec,29,35),(0x45e5f,29,36),(0x64a7c,29,46),(0x5b893,29,48),(0x36d0d,29,52),(18666,29,53),(0x23fc6,29,57),(0xa1f39,32,34),(0x6b9a3,32,44),(0x19261,32,47),(43891,33,34),(0x28fb01,34,50),(0x24379,34,54),(0x1b0401,35,36),(0xe1bfb,35,50),(0x17bda2,35,51),(0x118d2a,35,57),(0x3e2f4,36,44),(0x28474,36,45),(608,36,55),(0x3aada,37,50),(20089,40,55),(3984,42,50),(0xadbd9,43,43),(0xf1d7a,43,55),(0xbdb5a,44,45),(0x17fe30,44,46),(53747,44,54),(0x3f375,44,55),(0x108646,45,48),(60913,46,49),(0x3362b,46,55),(0x43520,46,56),(0x408f9,47,51),(0x10b8b8,47,52),(4235,47,54),(0x10521f,48,50),(0x69709,48,51),(0xc3dd5,48,57),(0xdd6f6,49,54),(0x19b60,49,55),(0xf2dee,50,57),(16946,51,55),(0x3e35c,53,57),(0x4a3de,54,57),(0x22629,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(608,![9,5,27,-19,-9,-8,-5,-16,5,10,-40,34,20]),(716,![9,-16,-3,1,-16,4,22,7,4,2,24,-40,-14]),(547,![11,-12,21,-40,-9,10,-12,15,29,-8,-9,8,-17]),(67529,![1,2,3,0,-3,-3,-2,4,-3,2,1,1,0]),(959,![28,40,-5,-34,-8,-20,21,-27,-12,-21,12,2,1]),(1426,![15,15,-13,-27,13,15,-8,9,-12,39,-40,-40,25]),(72502,![0,1,0,2,0,1,-1,-1,1,1,-4,3,-1]),(26,![0,5,-25,40,2,-2,8,-6,-13,-1,6,-11,6]),(0x2d52b,![1,0,0,1,2,0,-3,-1,2,-1,-3,4,0]),(1137,![14,8,32,-40,-26,-17,0,7,18,-2,-14,-1,4]),(860,![30,15,19,35,-29,-21,-39,29,-40,-12,24,13,-7])]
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
theorem conclusion : AffineWireTree.Solves t9552 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9552

namespace W113Vega13.C00.N9553
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9553
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9553.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 4 → CachedRows.Data := ![⟨2,0x2f96c,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020138020204]⟩,⟨2,0x5f7d7,0x2100100111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,0x2ee1f,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x362de,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9553.length) := [(32706,0,0),(65604,0,1),(65635,0,2),(65896,0,3),(65286,0,4),(65481,0,5),(65463,0,6),(65859,0,7),(65619,0,8),(65652,0,9),(65478,0,10),(65894,0,11),(65701,0,12),(0x47ebe,0,47),(32736,1,1),(65391,1,2),(65612,1,3),(65648,1,4),(65674,1,5),(65795,1,6),(65740,1,7),(65504,1,8),(65358,1,9),(66025,1,10),(65221,1,11),(65634,1,12),(47787,1,29),(32809,2,2),(65756,2,3),(65393,2,4),(65514,2,5),(65495,2,6),(65809,2,7),(65668,2,8),(65551,2,9),(65728,2,10),(65844,2,11),(65373,2,12),(32321,3,3),(66146,3,4),(66093,3,5),(65722,3,6),(64914,3,7),(65840,3,8),(65922,3,9),(65414,3,10),(65094,3,11),(65408,3,12),(0x24123e,3,56),(32852,4,4),(65473,4,5),(65618,4,6),(65771,4,7),(65350,4,8),(65394,4,9),(65594,4,10),(65336,4,11),(65979,4,12),(32629,5,5),(65560,5,6),(65799,5,7),(65417,5,8),(65368,5,9),(65637,5,10),(65801,5,11),(65689,5,12),(32886,6,6),(65560,6,7),(65407,6,8),(65459,6,9),(65701,6,10),(65409,6,11),(65832,6,12),(32571,7,7),(65804,7,8),(65973,7,9),(65248,7,10),(65656,7,11),(65422,7,12),(32816,8,8),(65577,8,9),(65573,8,10),(66001,8,11),(65432,8,12),(32728,9,9),(65720,9,10),(65858,9,11),(65475,9,12),(0x2afb4,9,25),(0x19338d,9,36),(0x7264c,9,56),(32658,10,10),(65658,10,11),(65750,10,12),(32973,11,11),(65080,11,12),(0x80c87,11,52),(32862,12,12),(0x5bc25,13,44),(19268,13,45),(0x326b7,13,56),(0x2acef,15,44),(16850,17,29),(40352,18,24),(96482,18,47),(43642,19,24),(0x1ec795,24,34),(0x52525,24,35),(29760,24,39),(11792,24,42),(0x62516,24,44),(0x85337,24,49),(0x20125,24,50),(0x33bd2,24,51),(0x85905,24,53),(0x28d45,24,55),(0x700f6,24,56),(15061,25,28),(0x1fd22,25,32),(0x12ed4a,25,35),(0x48a80,25,43),(0x89e8c,25,44),(0x6bb49,25,45),(96449,25,48),(0x1f51a,26,56),(85572,29,29),(74705,29,47),(43757,29,50),(97156,29,52),(0x8d0eb,29,53),(63646,29,54),(17413,29,55),(0x859c2,29,56),(82866,32,44),(23250,32,55),(0x5c2d9,32,56),(0x4b133,33,34),(0x5189a,34,45),(0x60de6,34,50),(0x2466e9,34,54),(0x2e12b2,34,56),(0x2e9115,35,44),(0x5848e,35,45),(0xdd5e2,35,55),(0x13d9db,35,56),(0x775fa,36,48),(0x21051,37,54),(22652,39,50),(5188,39,52),(18138,39,54),(42503,40,55),(0x1d286,43,43),(0x1162d6,43,55),(0x193287,44,45),(0x63980,44,46),(0x48027,44,48),(0x39d60,44,50),(0x5452e,44,54),(0x8f3c6,45,48),(0x44b30,45,55),(0xb3424,45,56),(0xe8cea,46,55),(0x4443c,47,52),(0xbb5b1,48,50),(0xb9296,48,56),(0x90dd6,49,50),(0x5daa5,49,53),(0x105317,49,54),(0x8424b,50,50),(0x129c97,50,53),(0x975ca,52,53),(0xdaa88,53,53),(0x32d49,53,56),(0xdf895,55,55),(0x48457,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(709,![16,-40,-13,-8,6,11,3,22,5,-13,39,-24,-19]),(1059,![12,-19,18,-9,-25,-2,-22,14,22,16,-8,40,-28]),(327,![12,3,8,-40,15,20,4,-26,11,16,-9,-13,-8])]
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
theorem conclusion : AffineWireTree.Solves t9553 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9553

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve9553 : AffineWireTree.Solves t9553 goal := N9553.conclusion
theorem solve9552 : AffineWireTree.Solves t9552 goal := N9552.conclusion
theorem solve9551 : AffineWireTree.Solves t9551 goal := N9551.conclusion
theorem solve9550 : AffineWireTree.Solves t9550 goal := AffineWireTree.combine t9550 l9550 goal solve9551 solve9552
theorem solve9549 : AffineWireTree.Solves t9549 goal := AffineWireTree.combine t9549 l9549 goal solve9550 solve9553
theorem solve9548 : AffineWireTree.Solves t9548 goal := N9548.conclusion
theorem solve9547 : AffineWireTree.Solves t9547 goal := N9547.conclusion
theorem solve9546 : AffineWireTree.Solves t9546 goal := N9546.conclusion
theorem solve9545 : AffineWireTree.Solves t9545 goal := N9545.conclusion
theorem solve9544 : AffineWireTree.Solves t9544 goal := AffineWireTree.combine t9544 l9544 goal solve9545 solve9546
theorem solve9543 : AffineWireTree.Solves t9543 goal := N9543.conclusion
theorem solve9542 : AffineWireTree.Solves t9542 goal := AffineWireTree.combine t9542 l9542 goal solve9543 solve9544
theorem solve9541 : AffineWireTree.Solves t9541 goal := AffineWireTree.combine t9541 l9541 goal solve9542 solve9547
theorem solve9540 : AffineWireTree.Solves t9540 goal := AffineWireTree.combine t9540 l9540 goal solve9541 solve9548
theorem solve9539 : AffineWireTree.Solves t9539 goal := AffineWireTree.combine t9539 l9539 goal solve9540 solve9549
theorem solve9538 : AffineWireTree.Solves t9538 goal := N9538.conclusion
theorem solve9537 : AffineWireTree.Solves t9537 goal := N9537.conclusion
theorem solve9536 : AffineWireTree.Solves t9536 goal := N9536.conclusion
theorem solve9535 : AffineWireTree.Solves t9535 goal := N9535.conclusion
theorem solve9534 : AffineWireTree.Solves t9534 goal := AffineWireTree.combine t9534 l9534 goal solve9535 solve9536
theorem solve9533 : AffineWireTree.Solves t9533 goal := AffineWireTree.combine t9533 l9533 goal solve9534 solve9537
theorem solve9532 : AffineWireTree.Solves t9532 goal := AffineWireTree.combine t9532 l9532 goal solve9533 solve9538
theorem solve9531 : AffineWireTree.Solves t9531 goal := N9531.conclusion
theorem solve9530 : AffineWireTree.Solves t9530 goal := AffineWireTree.combine t9530 l9530 goal solve9531 solve9532
theorem solve9529 : AffineWireTree.Solves t9529 goal := N9529.conclusion
theorem solve9528 : AffineWireTree.Solves t9528 goal := AffineWireTree.combine t9528 l9528 goal solve9529 solve9530
theorem solve9527 : AffineWireTree.Solves t9527 goal := AffineWireTree.combine t9527 l9527 goal solve9528 solve9539
theorem solve9526 : AffineWireTree.Solves t9526 goal := N9526.conclusion
theorem solve9525 : AffineWireTree.Solves t9525 goal := N9525.conclusion
theorem solve9524 : AffineWireTree.Solves t9524 goal := N9524.conclusion
theorem solve9523 : AffineWireTree.Solves t9523 goal := AffineWireTree.combine t9523 l9523 goal solve9524 solve9525
theorem solve9522 : AffineWireTree.Solves t9522 goal := N9522.conclusion
theorem solve9521 : AffineWireTree.Solves t9521 goal := AffineWireTree.combine t9521 l9521 goal solve9522 solve9523
theorem solve9520 : AffineWireTree.Solves t9520 goal := N9520.conclusion
theorem solve9519 : AffineWireTree.Solves t9519 goal := N9519.conclusion
theorem solve9518 : AffineWireTree.Solves t9518 goal := AffineWireTree.combine t9518 l9518 goal solve9519 solve9520
theorem solve9517 : AffineWireTree.Solves t9517 goal := N9517.conclusion
theorem solve9516 : AffineWireTree.Solves t9516 goal := N9516.conclusion
theorem solve9515 : AffineWireTree.Solves t9515 goal := AffineWireTree.combine t9515 l9515 goal solve9516 solve9517
theorem solve9514 : AffineWireTree.Solves t9514 goal := N9514.conclusion
theorem solve9513 : AffineWireTree.Solves t9513 goal := N9513.conclusion
theorem solve9512 : AffineWireTree.Solves t9512 goal := AffineWireTree.combine t9512 l9512 goal solve9513 solve9514
theorem solve9511 : AffineWireTree.Solves t9511 goal := AffineWireTree.combine t9511 l9511 goal solve9512 solve9515
theorem solve9510 : AffineWireTree.Solves t9510 goal := AffineWireTree.combine t9510 l9510 goal solve9511 solve9518
theorem solve9509 : AffineWireTree.Solves t9509 goal := AffineWireTree.combine t9509 l9509 goal solve9510 solve9521
theorem solve9508 : AffineWireTree.Solves t9508 goal := AffineWireTree.combine t9508 l9508 goal solve9509 solve9526
theorem solve9507 : AffineWireTree.Solves t9507 goal := N9507.conclusion
theorem solve9506 : AffineWireTree.Solves t9506 goal := N9506.conclusion
theorem solve9505 : AffineWireTree.Solves t9505 goal := AffineWireTree.combine t9505 l9505 goal solve9506 solve9507
theorem solve9504 : AffineWireTree.Solves t9504 goal := N9504.conclusion
theorem solve9503 : AffineWireTree.Solves t9503 goal := N9503.conclusion
theorem solve9502 : AffineWireTree.Solves t9502 goal := AffineWireTree.combine t9502 l9502 goal solve9503 solve9504
theorem solve9501 : AffineWireTree.Solves t9501 goal := AffineWireTree.combine t9501 l9501 goal solve9502 solve9505
theorem solve9500 : AffineWireTree.Solves t9500 goal := N9500.conclusion
theorem solve9499 : AffineWireTree.Solves t9499 goal := AffineWireTree.combine t9499 l9499 goal solve9500 solve9501
theorem solve9498 : AffineWireTree.Solves t9498 goal := N9498.conclusion
theorem solve9497 : AffineWireTree.Solves t9497 goal := N9497.conclusion
theorem solve9496 : AffineWireTree.Solves t9496 goal := N9496.conclusion
theorem solve9495 : AffineWireTree.Solves t9495 goal := AffineWireTree.combine t9495 l9495 goal solve9496 solve9497
theorem solve9494 : AffineWireTree.Solves t9494 goal := N9494.conclusion
theorem solve9493 : AffineWireTree.Solves t9493 goal := AffineWireTree.combine t9493 l9493 goal solve9494 solve9495
theorem solve9492 : AffineWireTree.Solves t9492 goal := AffineWireTree.combine t9492 l9492 goal solve9493 solve9498
theorem solve9491 : AffineWireTree.Solves t9491 goal := AffineWireTree.combine t9491 l9491 goal solve9492 solve9499
theorem solve9490 : AffineWireTree.Solves t9490 goal := N9490.conclusion
theorem solve9489 : AffineWireTree.Solves t9489 goal := AffineWireTree.combine t9489 l9489 goal solve9490 solve9491
theorem solve9488 : AffineWireTree.Solves t9488 goal := N9488.conclusion
theorem solve9487 : AffineWireTree.Solves t9487 goal := N9487.conclusion
theorem solve9486 : AffineWireTree.Solves t9486 goal := N9486.conclusion
theorem solve9485 : AffineWireTree.Solves t9485 goal := AffineWireTree.combine t9485 l9485 goal solve9486 solve9487
theorem solve9484 : AffineWireTree.Solves t9484 goal := AffineWireTree.combine t9484 l9484 goal solve9485 solve9488
theorem solve9483 : AffineWireTree.Solves t9483 goal := N9483.conclusion
theorem solve9482 : AffineWireTree.Solves t9482 goal := N9482.conclusion
theorem solve9481 : AffineWireTree.Solves t9481 goal := N9481.conclusion
theorem solve9480 : AffineWireTree.Solves t9480 goal := N9480.conclusion
theorem solve9479 : AffineWireTree.Solves t9479 goal := N9479.conclusion
theorem solve9478 : AffineWireTree.Solves t9478 goal := N9478.conclusion
theorem solve9477 : AffineWireTree.Solves t9477 goal := AffineWireTree.combine t9477 l9477 goal solve9478 solve9479
theorem solve9476 : AffineWireTree.Solves t9476 goal := AffineWireTree.combine t9476 l9476 goal solve9477 solve9480
theorem solve9475 : AffineWireTree.Solves t9475 goal := AffineWireTree.combine t9475 l9475 goal solve9476 solve9481
theorem solve9474 : AffineWireTree.Solves t9474 goal := AffineWireTree.combine t9474 l9474 goal solve9475 solve9482
theorem solve9473 : AffineWireTree.Solves t9473 goal := AffineWireTree.combine t9473 l9473 goal solve9474 solve9483
theorem solve9472 : AffineWireTree.Solves t9472 goal := N9472.conclusion
theorem solve9471 : AffineWireTree.Solves t9471 goal := N9471.conclusion
theorem solve9470 : AffineWireTree.Solves t9470 goal := N9470.conclusion
theorem solve9469 : AffineWireTree.Solves t9469 goal := N9469.conclusion
theorem solve9468 : AffineWireTree.Solves t9468 goal := AffineWireTree.combine t9468 l9468 goal solve9469 solve9470
theorem solve9467 : AffineWireTree.Solves t9467 goal := N9467.conclusion
theorem solve9466 : AffineWireTree.Solves t9466 goal := AffineWireTree.combine t9466 l9466 goal solve9467 solve9468
theorem solve9465 : AffineWireTree.Solves t9465 goal := N9465.conclusion
theorem solve9464 : AffineWireTree.Solves t9464 goal := AffineWireTree.combine t9464 l9464 goal solve9465 solve9466
theorem solve9463 : AffineWireTree.Solves t9463 goal := AffineWireTree.combine t9463 l9463 goal solve9464 solve9471
theorem solve9462 : AffineWireTree.Solves t9462 goal := AffineWireTree.combine t9462 l9462 goal solve9463 solve9472
theorem solve9461 : AffineWireTree.Solves t9461 goal := AffineWireTree.combine t9461 l9461 goal solve9462 solve9473
theorem solve9460 : AffineWireTree.Solves t9460 goal := AffineWireTree.combine t9460 l9460 goal solve9461 solve9484
theorem solve9459 : AffineWireTree.Solves t9459 goal := AffineWireTree.combine t9459 l9459 goal solve9460 solve9489
theorem solve9458 : AffineWireTree.Solves t9458 goal := AffineWireTree.combine t9458 l9458 goal solve9459 solve9508
theorem solve9457 : AffineWireTree.Solves t9457 goal := AffineWireTree.combine t9457 l9457 goal solve9458 solve9527
theorem solve9456 : AffineWireTree.Solves t9456 goal := N9456.conclusion
theorem solve9455 : AffineWireTree.Solves t9455 goal := N9455.conclusion
theorem solve9454 : AffineWireTree.Solves t9454 goal := AffineWireTree.combine t9454 l9454 goal solve9455 solve9456
theorem solve9453 : AffineWireTree.Solves t9453 goal := N9453.conclusion
theorem solve9452 : AffineWireTree.Solves t9452 goal := AffineWireTree.combine t9452 l9452 goal solve9453 solve9454
theorem solve9451 : AffineWireTree.Solves t9451 goal := N9451.conclusion
theorem solve9450 : AffineWireTree.Solves t9450 goal := N9450.conclusion
theorem solve9449 : AffineWireTree.Solves t9449 goal := AffineWireTree.combine t9449 l9449 goal solve9450 solve9451
theorem solve9448 : AffineWireTree.Solves t9448 goal := N9448.conclusion
theorem solve9447 : AffineWireTree.Solves t9447 goal := N9447.conclusion
theorem solve9446 : AffineWireTree.Solves t9446 goal := AffineWireTree.combine t9446 l9446 goal solve9447 solve9448
theorem solve9445 : AffineWireTree.Solves t9445 goal := AffineWireTree.combine t9445 l9445 goal solve9446 solve9449
theorem solve9444 : AffineWireTree.Solves t9444 goal := AffineWireTree.combine t9444 l9444 goal solve9445 solve9452
theorem solve9443 : AffineWireTree.Solves t9443 goal := N9443.conclusion
theorem solve9442 : AffineWireTree.Solves t9442 goal := N9442.conclusion
theorem solve9441 : AffineWireTree.Solves t9441 goal := N9441.conclusion
theorem solve9440 : AffineWireTree.Solves t9440 goal := AffineWireTree.combine t9440 l9440 goal solve9441 solve9442
theorem solve9439 : AffineWireTree.Solves t9439 goal := N9439.conclusion
theorem solve9438 : AffineWireTree.Solves t9438 goal := AffineWireTree.combine t9438 l9438 goal solve9439 solve9440
theorem solve9437 : AffineWireTree.Solves t9437 goal := AffineWireTree.combine t9437 l9437 goal solve9438 solve9443
theorem solve9436 : AffineWireTree.Solves t9436 goal := AffineWireTree.combine t9436 l9436 goal solve9437 solve9444
theorem solve9435 : AffineWireTree.Solves t9435 goal := N9435.conclusion
theorem solve9434 : AffineWireTree.Solves t9434 goal := N9434.conclusion
theorem solve9433 : AffineWireTree.Solves t9433 goal := AffineWireTree.combine t9433 l9433 goal solve9434 solve9435
theorem solve9432 : AffineWireTree.Solves t9432 goal := AffineWireTree.combine t9432 l9432 goal solve9433 solve9436
theorem solve9431 : AffineWireTree.Solves t9431 goal := AffineWireTree.combine t9431 l9431 goal solve9432 solve9457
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
    have v9431 : Valid t9431 x := by
      refine push_valid 38 t9233 ⟨negLinear l9233, true⟩ x v9233 ?_
      change 0 < evalLinear (negLinear l9233) x
      rw [evalLinear_neg, e9233]
      exact neg_pos.mpr (hneg 4788 (by decide))
    exact solve9431 x (fun j => hw.nonneg _) (weights_mass w hw) v9431
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1.H3 := W113Vega13.PhysicalCase.solution
