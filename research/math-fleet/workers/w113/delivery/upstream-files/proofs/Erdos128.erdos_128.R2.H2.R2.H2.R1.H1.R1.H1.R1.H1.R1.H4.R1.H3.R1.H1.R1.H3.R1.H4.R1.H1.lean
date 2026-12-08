import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
def t9554 := AffineClosure.negative t9232 l9232
def l9554 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t9555 := AffineClosure.positive t9554 l9554
def l9555 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t9556 := AffineClosure.positive t9555 l9555
def l9556 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t9557 := AffineClosure.positive t9556 l9556
def t9558 := AffineClosure.negative t9556 l9556
def l9558 : Linear 13 := ![1,1,-1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t9559 := AffineClosure.positive t9558 l9558
def t9560 := AffineClosure.negative t9558 l9558
def l9560 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,1]
def t9561 := AffineClosure.positive t9560 l9560
def t9562 := AffineClosure.negative t9560 l9560
def t9563 := AffineClosure.negative t9555 l9555
def l9563 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t9564 := AffineClosure.positive t9563 l9563
def l9564 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t9565 := AffineClosure.positive t9564 l9564
def l9565 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t9566 := AffineClosure.positive t9565 l9565
def l9566 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,1,1]
def t9567 := AffineClosure.positive t9566 l9566
def t9568 := AffineClosure.negative t9566 l9566
def l9568 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t9569 := AffineClosure.positive t9568 l9568
def l9569 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t9570 := AffineClosure.positive t9569 l9569
def t9571 := AffineClosure.negative t9569 l9569
def t9572 := AffineClosure.negative t9568 l9568
def t9573 := AffineClosure.negative t9565 l9565
def l9573 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t9574 := AffineClosure.positive t9573 l9573
def l9574 : Linear 13 := ![1,-1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t9575 := AffineClosure.positive t9574 l9574
def l9575 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t9576 := AffineClosure.positive t9575 l9575
def l9576 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t9577 := AffineClosure.positive t9576 l9576
def l9577 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t9578 := AffineClosure.positive t9577 l9577
def t9579 := AffineClosure.negative t9577 l9577
def t9580 := AffineClosure.negative t9576 l9576
def t9581 := AffineClosure.negative t9575 l9575
def t9582 := AffineClosure.negative t9574 l9574
def l9582 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t9583 := AffineClosure.positive t9582 l9582
def t9584 := AffineClosure.negative t9582 l9582
def t9585 := AffineClosure.negative t9573 l9573
def t9586 := AffineClosure.negative t9564 l9564
def l9586 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t9587 := AffineClosure.positive t9586 l9586
def l9587 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t9588 := AffineClosure.positive t9587 l9587
def l9588 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t9589 := AffineClosure.positive t9588 l9588
def l9589 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,1,1]
def t9590 := AffineClosure.positive t9589 l9589
def l9590 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t9591 := AffineClosure.positive t9590 l9590
def t9592 := AffineClosure.negative t9590 l9590
def t9593 := AffineClosure.negative t9589 l9589
def l9593 : Linear 13 := ![-1,1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t9594 := AffineClosure.positive t9593 l9593
def l9594 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t9595 := AffineClosure.positive t9594 l9594
def t9596 := AffineClosure.negative t9594 l9594
def t9597 := AffineClosure.negative t9593 l9593
def t9598 := AffineClosure.negative t9588 l9588
def t9599 := AffineClosure.negative t9587 l9587
def l9599 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t9600 := AffineClosure.positive t9599 l9599
def l9600 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t9601 := AffineClosure.positive t9600 l9600
def t9602 := AffineClosure.negative t9600 l9600
def t9603 := AffineClosure.negative t9599 l9599
def l9603 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,1,1]
def t9604 := AffineClosure.positive t9603 l9603
def t9605 := AffineClosure.negative t9603 l9603
def l9605 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t9606 := AffineClosure.positive t9605 l9605
def t9607 := AffineClosure.negative t9605 l9605
def t9608 := AffineClosure.negative t9586 l9586
def l9608 : Linear 13 := ![1,-1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t9609 := AffineClosure.positive t9608 l9608
def l9609 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t9610 := AffineClosure.positive t9609 l9609
def t9611 := AffineClosure.negative t9609 l9609
def t9612 := AffineClosure.negative t9608 l9608
def t9613 := AffineClosure.negative t9563 l9563
def l9613 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t9614 := AffineClosure.positive t9613 l9613
def t9615 := AffineClosure.negative t9613 l9613
def l9615 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t9616 := AffineClosure.positive t9615 l9615
def l9616 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,1]
def t9617 := AffineClosure.positive t9616 l9616
def l9617 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,1,-1,-1,1,-1]
def t9618 := AffineClosure.positive t9617 l9617
def l9618 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t9619 := AffineClosure.positive t9618 l9618
def l9619 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t9620 := AffineClosure.positive t9619 l9619
def t9621 := AffineClosure.negative t9619 l9619
def t9622 := AffineClosure.negative t9618 l9618
def t9623 := AffineClosure.negative t9617 l9617
def l9623 : Linear 13 := ![1,-1,-1,-1,-1,-1,1,1,-1,1,1,1,-1]
def t9624 := AffineClosure.positive t9623 l9623
def l9624 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t9625 := AffineClosure.positive t9624 l9624
def l9625 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t9626 := AffineClosure.positive t9625 l9625
def t9627 := AffineClosure.negative t9625 l9625
def t9628 := AffineClosure.negative t9624 l9624
def l9628 : Linear 13 := ![1,-1,-1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t9629 := AffineClosure.positive t9628 l9628
def l9629 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t9630 := AffineClosure.positive t9629 l9629
def l9630 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t9631 := AffineClosure.positive t9630 l9630
def t9632 := AffineClosure.negative t9630 l9630
def t9633 := AffineClosure.negative t9629 l9629
def t9634 := AffineClosure.negative t9628 l9628
def l9634 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t9635 := AffineClosure.positive t9634 l9634
def t9636 := AffineClosure.negative t9634 l9634
def t9637 := AffineClosure.negative t9623 l9623
def t9638 := AffineClosure.negative t9616 l9616
def t9639 := AffineClosure.negative t9615 l9615
def l9639 : Linear 13 := ![1,-1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t9640 := AffineClosure.positive t9639 l9639
def l9640 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t9641 := AffineClosure.positive t9640 l9640
def l9641 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t9642 := AffineClosure.positive t9641 l9641
def l9642 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t9643 := AffineClosure.positive t9642 l9642
def t9644 := AffineClosure.negative t9642 l9642
def t9645 := AffineClosure.negative t9641 l9641
def t9646 := AffineClosure.negative t9640 l9640
def l9646 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,1]
def t9647 := AffineClosure.positive t9646 l9646
def l9647 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t9648 := AffineClosure.positive t9647 l9647
def t9649 := AffineClosure.negative t9647 l9647
def t9650 := AffineClosure.negative t9646 l9646
def t9651 := AffineClosure.negative t9639 l9639
end W113Vega13.C00

namespace W113Vega13.C00.N9557
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9557
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9557.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,90405,0x1001020111000,[.raw 2 0x1f7f57f 21 0x134021935192f052e012a0a240a1f021b0a1a3c11]⟩,⟨2,0x3a789,0x1001010121000,[.raw 2 0x1f7777f 10 0x1340201350202020106]⟩,⟨2,0x350f9,0x110101020001,[.raw 2 0x35ddffd 10 0x1350201340202020106]⟩,⟨2,13440,0x1000120111100,[.raw 2 0x1fdf55f 14 0x134022402020601340131012e06]⟩,⟨2,43224,0x1001010101112,[.raw 2 0x1f77757 8 0x133020104013502]⟩,⟨2,81445,0x1001102111000,[.raw 2 0x1f5f57f 8 0x132020304012e02]⟩,⟨2,0x2619e,0x110010201111,[.raw 2 0x35f7f55 10 0x12e0222020306013202]⟩,⟨2,14066,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013202]⟩,⟨2,0x1d80a,0x111021000011,[.raw 2 0x357dff5 14 0x1340131012e0601340224020206]⟩,⟨2,23682,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13202012e020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9557.length) := [(707,0,0),(970,0,1),(2027,0,2),(2856,0,3),(1981,0,4),(804,0,5),(2330,0,6),(1672,0,7),(776,0,8),(633,0,9),(1498,0,10),(1785,0,11),(2336,0,12),(506,1,1),(909,1,2),(2158,1,3),(1805,1,4),(876,1,5),(2608,1,6),(1656,1,7),(860,1,8),(1663,1,9),(2034,1,10),(0xc7e67,1,11),(558,1,12),(0x2f36a,1,14),(31498,1,39),(0x3ff64,1,46),(0x4e46d,1,51),(551,2,2),(735,2,3),(1262,2,4),(1335,2,5),(2301,2,6),(297,2,7),(1292,2,8),(2445,2,9),(2479,2,10),(0x7baf0,2,11),(2173,2,12),(13660,2,39),(10,3,3),(2503,3,4),(1379,3,5),(1230,3,6),(206,3,7),(1396,3,8),(2842,3,9),(1360,3,10),(2453,3,11),(0x261f4c,3,12),(1240,4,4),(707,4,5),(1745,4,6),(1531,4,7),(726,4,8),(835,4,9),(1675,4,10),(2282,4,11),(879,4,12),(922,5,5),(1910,5,6),(1825,5,7),(1851,5,8),(1881,5,9),(2031,5,10),(923,5,11),(1165,5,12),(165,6,6),(1292,6,7),(1910,6,8),(1259,6,9),(1032,6,10),(2125,6,11),(2008,6,12),(500,7,7),(1829,7,8),(2977,7,9),(2048,7,10),(1551,7,11),(155,7,12),(948,8,8),(1884,8,9),(2038,8,10),(938,8,11),(1186,8,12),(103,9,9),(1226,9,10),(585,9,11),(780,9,12),(76,10,10),(969,10,11),(3218,10,12),(982,11,11),(2965,11,12),(0x314efd,11,35),(0x136c62,11,44),(1363,12,12),(81912,12,17),(0xc55b7,12,33),(0x52237,12,50),(0x10e96d,12,51),(0x4993d,13,35),(0x20687,15,35),(2236,16,26),(85862,16,33),(0x23709,16,46),(0x4dd0c,17,35),(0x69634,19,34),(0x580e5,27,35),(0x1ccc0,28,35),(76518,31,36),(0x1da6c7,32,36),(0x128156,33,35),(0x11e3f1,34,36),(66772,34,39),(0x12c174,34,44),(0x2526d,34,46),(0x22d7f,34,51),(23933,35,40),(0x43431,35,45),(0x17aa87,35,46),(0x2d2761,35,51),(0x273250,35,52),(0xaa869,35,53),(24631,36,39),(0x480d0c,36,44),(67777,36,46),(0x3d639,36,49),(0x50efd,36,51),(0x3555f8,36,52),(0x49642,36,53),(337,39,43),(13175,39,46),(17620,39,47),(38423,39,50),(18541,39,52),(11534,40,44),(7160,42,44),(95249,44,44),(0x19dd25,44,46),(22128,44,49),(0xad510,44,51),(0x1bf690,44,52),(0x837b1,44,53),(0x4ac60,46,48),(0x23daf3,46,49),(0x20c87,47,49),(0x169136,47,51),(0x269ae,48,48),(0x10ef08,48,49),(65027,48,51),(0x2c2a3,50,50),(16855,50,51),(0x121a12,50,52),(0x127b09,51,52),(63087,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(32,![26,-5,8,23,31,-26,7,-27,-26,-17,5,40,30]),(324,![24,25,5,-40,17,14,-29,-16,14,30,-33,1,31]),(0x1b32f,![3,-1,-2,-3,-2,0,1,-3,0,1,4,1,-2]),(270,![29,-9,-17,-30,-20,3,10,-32,3,9,40,11,-19]),(769,![13,28,20,10,-12,13,-40,5,13,-33,11,21,-19]),(1092,![1,20,-4,-40,-10,19,5,14,19,22,-35,-39,9]),(166,![16,-6,-30,-35,2,-3,6,-35,-3,40,23,19,-12]),(127,![16,40,30,-9,-5,-13,21,-13,-13,-4,-4,15,7]),(83676,![3,4,0,-1,2,-1,0,-4,-1,0,1,3,1]),(12221,![1,-2,1,-2,-2,1,0,-2,1,1,1,0,4]),(193,![7,-16,15,-18,-24,11,4,-17,11,8,9,-2,40]),(905,![4,4,-15,-27,13,0,10,-5,0,40,-26,-23,-5])]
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
theorem conclusion : AffineWireTree.Solves t9557 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9557

namespace W113Vega13.C00.N9559
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9559
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9559.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x80877806a8cba478e,0x1001020111000,[.raw 2 0x1f7f57f 21 0x134023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x22ac9d072d92b256a,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013202]⟩,⟨2,0x549cd8ab0a5ab944,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020132020304]⟩,⟨2,0xe39afabe47fd8694,0x111021000011,[.raw 2 0x357dff5 14 0x1340131012e0601340224020206]⟩,⟨2,0x192434d90618d5c,0x1002010111100,[.raw 2 0x1ff755f 8 0x134020204013102]⟩,⟨2,0x8e17a36809e122c,0x1001010211000,[.raw 2 0x1f77d7f 12 0x13402013102240223020208]⟩,⟨2,0x9f882d3a37b0b7d2,0x110101200111,[.raw 2 0x35ddfd5 12 0x13102240223020208013402]⟩,⟨2,0x35eae1994a258eff4,0x1021010000011,[.raw 2 0x1f77ff5 22 0x13602012a012901280127012614214620141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9559.length) := [(0x8a070d263ab25c718,11,17),(0x257b718b6f5b8ce70,11,33),(0x1c35e50340f53f324,13,33),(0xd8dc90784c8da97c,13,35),(0x338e6bbe50f112254,13,51),(0x685585e2251b2982c,13,54),(0x867092355408c75f4,14,53),(0x2ff3a742a7a2c7f68,14,54),(0x18c6dd46dee1dade,15,51),(0xdb1f13039c33646,15,53),(0x3c6e23571a0ef3558,16,33),(0x2532314f30d73ce1c,16,54),(0x201a3de7618ab0a54,17,19),(0x937fc08075f392e4,17,29),(0x30d7ea178377349a4,17,34),(0x90ecda28e56997c00,18,36),(0x1a9318b9ab6f4b56,18,46),(0x77aa0fc987215e80,18,48),(0xafafeda788534ba2,18,52),(0x987a44171218aabc,18,54),(0xd76a0a483230b850,19,19),(0xab3588c397a1a8b8,19,26),(0x54483ad94c2ce238,19,33),(0x25f88e8646afdaede,19,50),(0xcd5dfc35b27bb970e,19,54),(0x24897792cf1b616c8,20,34),(0xc30da0032548c1fd4,22,36),(0x25b7ae1444825a8dc,22,52),(0x31e9d909179198ea8,24,34),(0x405989d7b41accc26,24,50),(0x83cecc7cba53ff376,24,53),(0xd08498513ad83d85e,24,54),(0x2a3fc31381889f2dc,25,35),(0x3776ed189864ed980,25,48),(0x179c478c61705c9aa,25,52),(0x4dd6d3adf4b4f1ac,26,26),(0x7e28cfa51b8e89d94,26,34),(0x77a86022a75e12c34,26,35),(0x15060e35bb5898e8c,26,52),(0x8684ee532aee13b8,27,54),(0x5b64b80b26d3dc14,28,34),(0x9532094041997853c,28,36),(0x66d003cf83e9c266,28,46),(0x1596f9be44849afc8,29,29),(0x5f979c5a9775d02,29,42),(0x81728134681ac686e,29,50),(0x8942efa49e315f82c,30,35),(0x898227ff3caea8a4,31,31),(0x1597a8a4c091000c70,31,36),(0x42f4d5d2b53495eba,31,51),(0x15172be2078921f00,31,54),(0x1d685308e79c907e4,32,46),(0x457a26bf4d3cfd06e,32,52),(0x26ca6acdcee0d8624,33,33),(0x11208e866680e1fff0,33,35),(0x605d881a69f8c54dc,33,46),(0xa0ca235f12098896,33,48),(0x9b68648a9e5fe14ec,33,52),(0xcc54b49945f5a82e,34,38),(0x3e6fd67342e676,34,42),(0x64816d25ebc86d78,35,40),(0x1b69530e1a501dc00,35,41),(0x25ebb81be72bd787e,36,39),(0x2520f793489d5e58,36,40),(0x88823a058189134c,36,44),(0x3b000d09653b9437,38,53),(0x180ba0e7a52081468,39,46),(0x115e547b26617280,39,54),(0x97eb114bc2dfa67,40,51),(0x3da2695df2b75c70,40,54),(0x6b2c225eb9a8798b,41,51),(0x3afb069846010107,41,53),(0x124ac64e34bbf06b1,42,49),(0x1a9e09d3e1c75b24,42,53),(0x6f72e92882579e638,44,46),(0x4febd1cfba6c5eb1a,44,54),(0x38ec4853413b3fd94,45,48),(0x1ee0c4dfae9a64059f,46,49),(0x1b58357822a06fb6e1,46,51),(0xed5f4b06607d740f,47,51),(0x338ef2ab25c30dbe9,48,48),(0x2b23a44b806be118e,48,52),(0x24ccb2331a0ce2de5,50,53)]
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
theorem conclusion : AffineWireTree.Solves t9559 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9559

namespace W113Vega13.C00.N9561
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9561
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9561.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x840f2,0x1001020111000,[.raw 2 0x1f7f57f 21 0x134023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,88185,0x1011012000011,[.raw 2 0x1d77ff5 6 0x12b02013602]⟩,⟨2,53183,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1360132012c06012e02]⟩,⟨2,9196,0x110012001111,[.raw 2 0x35f7f55 10 0x136012e012c06013202]⟩,⟨2,0x1b3fc,0x100102111100,[.raw 2 0x37df55f 6 0x13602012b02]⟩,⟨2,4946,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x132020136012e012c06]⟩,⟨2,0x2eddc,0x110010201111,[.raw 2 0x35f7f55 12 0x136012e012c022208013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9561.length) := [(4487,0,0),(8172,0,1),(11405,0,2),(10141,0,3),(8600,0,4),(10012,0,5),(10007,0,6),(10168,0,7),(9351,0,8),(10243,0,9),(7461,0,10),(8062,0,11),(9933,0,12),(5295,1,1),(8519,1,2),(8281,1,3),(10258,1,4),(9310,1,5),(9307,1,6),(8550,1,7),(10409,1,8),(8449,1,9),(10865,1,10),(10260,1,11),(8251,1,12),(0x21ef4a,1,34),(4164,2,2),(10718,2,3),(9597,2,4),(9240,2,5),(9241,2,6),(10301,2,7),(7946,2,8),(10364,2,9),(8230,2,10),(8141,2,11),(10782,2,12),(0x59ca63,2,35),(0x3f2518,2,53),(5352,3,3),(8671,3,4),(9568,3,5),(9564,3,6),(10131,3,7),(8335,3,8),(9788,3,9),(8938,3,10),(8551,3,11),(9646,3,12),(4625,4,4),(9297,4,5),(9256,4,6),(8842,4,7),(10625,4,8),(8379,4,9),(10721,4,10),(10494,4,11),(8483,4,12),(4609,5,5),(9228,5,6),(9585,5,7),(9082,5,8),(9412,5,9),(9862,5,10),(9425,5,11),(9475,5,12),(4619,6,6),(9594,6,7),(9089,6,8),(9422,6,9),(9869,6,10),(9436,6,11),(9492,6,12),(4981,7,7),(8391,7,8),(10179,7,9),(8517,7,10),(9022,7,11),(10163,7,12),(4242,8,8),(9349,8,9),(11546,8,10),(10843,8,11),(8766,8,12),(5323,9,9),(8146,9,10),(8627,9,11),(10530,9,12),(4127,10,10),(9769,10,11),(8908,10,12),(4506,11,11),(8541,11,12),(0x1b2768,11,35),(95981,11,44),(0x2980c,11,51),(0x5d86b,11,53),(0xefd61,11,55),(4968,12,12),(0x6e59a,12,29),(0x51d5c,12,44),(0x18eb96,12,52),(0x642fa,12,53),(0x2873c,13,44),(0x87304,14,44),(12445,14,46),(78287,14,49),(0x20143,14,51),(4644,14,53),(5390,15,35),(0x1f987,15,53),(80419,16,34),(0x1a124,16,46),(0x3ec85,19,34),(64736,19,52),(0x41689,22,34),(0xc98fa,24,35),(0x86ca9,26,34),(0x2ea36,26,48),(0xac1e9,28,34),(0x21cf5,29,35),(54861,29,50),(0x4b6c0,29,51),(0x4c585,29,53),(82320,31,55),(0x75b78,32,36),(0x18e364,33,34),(0x55191,33,35),(0xc2b64,33,48),(0xac665,34,34),(0x68588,34,36),(0x277dae,34,44),(0xddf55,34,49),(0x1b8eb,34,53),(1178,34,55),(0x15a0da,35,46),(0x2dad5a,35,52),(0x1e576,36,39),(0x452d2f,36,44),(0x1fd93f,36,46),(0x259604,36,49),(0x42894e,36,51),(0xa921e,36,53),(0x17494f,36,55),(1734,42,51),(0x19667e,44,46),(0x2cc53,44,50),(0x1cf8dc,44,52),(22700,46,48),(0x3ba6a4,46,49),(0xb7cde,46,51),(0x108d0d,46,53),(0x64100,46,55),(0x58897,47,51),(0x19f40,47,53),(0x26cea,49,50),(0x2caf0,49,55),(0xa8990,50,50),(0x43c42,50,51),(0x9ab12,50,52),(0x3eca7,50,53),(0x79304,51,52),(0x171e80,52,55),(75532,53,55),(0x728cf,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(22273,![2,2,0,1,4,-1,-1,-2,-1,1,-3,3,2]),(1397,![1,1,-5,-40,-5,-2,-2,5,8,23,-7,3,17]),(136,![40,-2,-29,2,-4,-18,-18,9,-14,0,36,-1,4]),(76,![34,-40,35,31,-30,3,3,29,-29,31,-36,-31,30]),(61766,![2,1,-3,1,4,-1,-1,0,-1,-1,-1,-2,1]),(36326,![0,1,0,2,3,-2,-2,-2,-3,3,0,4,2]),(1842,![11,2,39,3,-35,-2,-2,-3,2,-12,17,40,0]),(460,![20,16,-40,16,20,1,1,-7,-7,-4,-31,15,25]),(3940,![5,2,9,19,-4,7,7,9,-12,-40,2,9,-10]),(1212,![8,0,-4,-6,11,-2,-2,-10,-40,12,28,18,-4])]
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
theorem conclusion : AffineWireTree.Solves t9561 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9561

namespace W113Vega13.C00.N9562
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9562
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9562.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x7b799,0x1001020111000,[.raw 2 0x1f7f57f 21 0x134023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x1cc62,0x1011012000011,[.raw 2 0x1d77ff5 6 0x12b02013602]⟩,⟨2,62323,0x1011010200011,[.raw 2 0x1d77ff5 8 0x12b022204013602]⟩,⟨2,52303,0x110012001111,[.raw 2 0x35f7f55 27 0x53705350534053305300f2e052c0a2304210220041f1917013202]⟩,⟨2,0x26e35,0x100102111100,[.raw 2 0x37df55f 6 0x13602012b02]⟩,⟨2,66445,0x110010201111,[.raw 2 0x35f7f55 27 0x537053405330a2e052c0a231e2204210220021f02101417013202]⟩,⟨2,10399,0x1011010002011,[.raw 2 0x1d77ff5 6 0x12c02013602]⟩,⟨2,25634,0x1210101011000,[.raw 2 0x1dddd7f 10 0x1300201370222020206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9562.length) := [(4793,0,0),(10528,0,1),(11943,0,2),(10590,0,3),(12041,0,4),(11867,0,5),(11886,0,6),(10442,0,7),(10630,0,8),(12965,0,9),(10702,0,10),(12091,0,11),(11447,0,12),(1992,0,53),(5265,1,1),(11625,1,2),(10768,1,3),(11083,1,4),(11827,1,5),(11826,1,6),(10950,1,7),(11143,1,8),(12102,1,9),(11014,1,10),(11701,1,11),(11175,1,12),(5406,2,2),(11737,2,3),(11560,2,4),(11301,2,5),(11287,2,6),(11549,2,7),(11154,2,8),(10358,2,9),(11529,2,10),(10870,2,11),(11196,2,12),(0x60e1d7,2,35),(0x155fe3,2,36),(0xac118,2,49),(0x12b7a7,2,51),(0x4433a8,2,53),(0x2ad11d,2,55),(5334,3,3),(11051,3,4),(11604,3,5),(11575,3,6),(10812,3,7),(11419,3,8),(12274,3,9),(11138,3,10),(11961,3,11),(11505,3,12),(0x3f29be,3,34),(4147,4,4),(10693,4,5),(10662,4,6),(12275,4,7),(13093,4,8),(10872,4,9),(12051,4,10),(11978,4,11),(11478,4,12),(0x73520,4,44),(0xa6303,4,51),(0x115bf1,4,53),(5310,5,5),(10611,5,6),(11713,5,7),(12135,5,8),(10905,5,9),(11626,5,10),(11488,5,11),(11686,5,12),(5307,6,6),(11734,6,7),(12113,6,8),(10929,6,9),(11621,6,10),(11485,6,11),(11701,6,12),(5221,7,7),(10821,7,8),(12416,7,9),(10854,7,10),(11677,7,11),(11561,7,12),(4863,8,8),(11519,8,9),(10857,8,10),(10721,8,11),(10742,8,12),(4411,9,9),(12164,9,10),(10426,9,11),(11003,9,12),(0x2a6696,9,34),(5373,10,10),(11249,10,11),(11207,10,12),(5018,11,11),(10536,11,12),(0x1b4063,12,12),(0x42f6c,12,48),(0x14524f,12,52),(0x1666f3,12,55),(0x316ce,13,34),(73150,13,44),(0x5321d,14,44),(0x2ba89,14,51),(69879,14,55),(0x3dd47,20,36),(0x2ff51,21,34),(0xa548e,22,36),(0xbcab6,24,35),(0x1b1d9,24,44),(17821,24,51),(0x245e8,25,44),(73332,25,50),(0x1267ef,26,34),(0x6e667,26,48),(22122,26,51),(0x5cfbc,28,34),(0x97e5a,29,34),(0x8c086,29,50),(41985,29,51),(0x44384,29,53),(1499,29,55),(0x55d0a,32,34),(0xb4792,32,36),(0xf213a,33,34),(0xaf50b,33,48),(82235,33,51),(80628,33,52),(0x258919,34,35),(0x1ff5c6,34,44),(0xbcea2,34,53),(0x3c706,34,55),(0xab2da,35,46),(0x39751,35,50),(0x5ea55,35,52),(0x7d20c,35,55),(0x1a9a0,36,39),(20005,36,42),(0x113cc2,36,46),(0x2a2f07,36,49),(0x399e7b,36,51),(0x1c639f,36,53),(30566,43,50),(30908,44,45),(0x1c889a,44,46),(0x36b19,44,50),(0xf9bda,44,52),(0xa6b97,44,55),(0x348daf,46,49),(0x1e47e,46,51),(0xb89c4,46,53),(0x9bbaa,47,51),(0x6639a,49,55),(0x20c0d,50,50),(0xcd880,50,52),(0x692b2,50,53),(0x4986a,50,55),(0x6760c,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(13146,![2,2,-1,2,3,-1,-1,-2,0,0,-4,3,2]),(449,![20,5,-17,14,32,18,18,1,-30,-27,-2,-40,-26]),(0x30217,![2,0,-4,-4,1,0,0,0,1,3,-1,-2,2]),(778,![39,20,-12,16,-29,-21,-21,23,28,-40,19,-7,6]),(685,![3,-19,3,-12,-40,8,8,7,13,1,4,5,-9]),(2171,![7,1,14,-10,2,-6,-6,-19,22,40,-16,-1,8]),(1151,![18,3,-32,25,40,-3,-3,1,-13,-13,-27,-10,8]),(1060,![4,30,-35,-17,-12,-25,-25,19,15,15,26,-26,40]),(232,![7,8,13,23,-21,-13,-13,36,0,0,-12,-37,-40])]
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
theorem conclusion : AffineWireTree.Solves t9562 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9562

namespace W113Vega13.C00.N9567
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9567
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9567.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x38ac4,0x11021000011,[.raw 2 0x3d7dff5 10 0x1350201380224020206]⟩,⟨2,73220,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020132020304]⟩,⟨2,27557,0x110201000111,[.raw 2 0x35fdfd5 23 0x134020f380a350a32052c1e240a22021d081814031e13]⟩,⟨2,8773,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,83060,0x21011000011,[.raw 2 0x3f75ff5 10 0x1350201300222020206]⟩,⟨2,0x290b8,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,42231,0x1001010111020,[.raw 2 0x1f7757f 10 0x1380137013506013402]⟩,⟨2,94369,0x1001210111000,[.raw 2 0x1f7757f 23 0xf380a350a32052c1e240a22021d081814031e13013402]⟩,⟨2,0x1f7c0,0x1100120111100,[.raw 2 0x17df55f 10 0x1380224020206013502]⟩,⟨2,19377,0x2010010001111,[.raw 2 0x3df7f55 8 0x136020132020b04]⟩,⟨2,8353,0x1120100111100,[.raw 2 0x17df55f 10 0x1300222020206013502]⟩,⟨2,48180,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013202]⟩,⟨2,65667,0x2110010001111,[.raw 2 0x35f7f55 8 0x136020b04013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9567.length) := [(11506,0,0),(21825,0,1),(21773,0,2),(20675,0,3),(22364,0,4),(21462,0,5),(20847,0,6),(20746,0,7),(21548,0,8),(21626,0,9),(21303,0,10),(22549,0,11),(22582,0,12),(0x25a8f2,0,35),(10803,1,1),(21558,1,2),(21480,1,3),(21733,1,4),(21593,1,5),(21460,1,6),(21429,1,7),(21573,1,8),(21579,1,9),(21548,1,10),(21718,1,11),(21779,1,12),(10750,2,2),(21534,2,3),(21711,2,4),(21568,2,5),(21558,2,6),(21473,2,7),(21557,2,8),(21514,2,9),(21584,2,10),(21606,2,11),(21645,2,12),(0x232a6e,2,55),(11041,3,3),(21051,3,4),(21628,3,5),(22050,3,6),(22081,3,7),(21643,3,8),(21590,3,9),(21724,3,10),(21034,3,11),(20919,3,12),(0x14abb3,3,54),(10971,4,4),(21450,4,5),(21213,4,6),(21160,4,7),(21567,4,8),(21585,4,9),(21459,4,10),(22099,4,11),(22072,4,12),(0x37e6da,4,49),(73837,4,55),(10773,5,5),(21672,5,6),(21678,5,7),(21581,5,8),(21579,5,9),(21624,5,10),(21491,5,11),(21463,5,12),(10952,6,6),(21973,6,7),(21607,6,8),(21576,6,9),(21696,6,10),(21135,6,11),(21108,6,12),(11022,7,7),(21607,7,8),(21571,7,9),(21731,7,10),(21049,7,11),(21052,7,12),(10786,8,8),(21555,8,9),(21590,8,10),(21504,8,11),(21527,8,12),(10802,9,9),(21593,9,10),(21561,9,11),(21637,9,12),(10798,10,10),(21440,10,11),(21401,10,12),(11045,11,11),(22189,11,12),(0x21f2a,11,55),(11134,12,12),(0x19565,15,34),(80653,15,55),(58183,17,34),(8350,17,56),(30721,18,50),(0x7eac9,24,34),(0x678f9,24,35),(0xc16a5,24,36),(0x552d5,24,44),(5287,24,49),(392,25,39),(0xd7b4f,25,44),(49944,25,49),(48002,28,35),(0xcb60f,29,35),(0x113798,29,36),(0x57623,29,56),(0x57b78,31,34),(0x2af77,32,34),(0x1072cb,32,35),(0x14134a,32,36),(0xcfb58,32,54),(0x398bf,32,55),(0xe6a76,32,56),(0x5acce,33,34),(0x3a0ec,33,48),(0x1ca5f,33,56),(0x3389f,34,36),(0x3f9cca,34,46),(0xc87da,34,51),(0x11f509,34,52),(0x22a722,34,54),(0x3aa19a,34,55),(0x4f5a0c,34,56),(0x342580,35,36),(0x150f2b,35,45),(0x257f9,35,48),(0x3b0602,35,50),(0x2b0a3,35,51),(0x48a0ce,35,53),(0x70f69,35,54),(0x37e7c8,36,44),(0x88084,36,45),(0x48be3,36,50),(0x83254,36,51),(0x118585,36,55),(5699,39,46),(38412,39,53),(18967,39,54),(55648,44,56),(21677,45,48),(0xaca72,45,50),(0xc4970,45,55),(0x432d1,46,52),(0x115ba1,46,54),(0xd55a2,46,55),(0x66e26,47,51),(0x576d1,48,53),(66325,48,55),(0x5a37e,48,56),(0x61c02,50,51),(0x57ceb,50,53),(0x1f4e3a,50,55),(0x1a94d1,51,53),(0x256dd4,51,56),(0x186939,54,54),(0x1c5718,54,56),(0x15045a,55,56),(0x177e17,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(772,![40,7,3,-25,21,-4,-19,-22,-2,1,-7,24,27]),(1251,![17,-19,-40,23,12,3,10,-19,0,-24,20,-15,7]),(0x254b4,![1,-3,-1,-1,-2,1,-3,2,4,0,0,-1,-1])]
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
theorem conclusion : AffineWireTree.Solves t9567 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9567

namespace W113Vega13.C00.N9570
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9570
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9570.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1b773,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x1a943,0x1001010110002,[.raw 2 0x1f775ff 8 0x139020134020304]⟩,⟨2,97431,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,64161,0x110101001112,[.raw 2 0x35ddf57 8 0x134020304013902]⟩,⟨2,0x1dba2,0x2110010000111,[.raw 2 0x35f7fd5 8 0x13a020132020304]⟩,⟨2,88541,0x1120010000111,[.raw 2 0x17f7fd5 21 0x13a020a350a32052c0a220620021d021814030f11]⟩,⟨2,0x43636,0x21011000011,[.raw 2 0x3f75ff5 31 0x13502373a053905380f3705333730642218200a1d0e180a1602120a11641b]⟩,⟨2,5956,0x110121001110,[.raw 2 0x35ddf57 8 0x12f020304013902]⟩,⟨2,3304,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013202]⟩,⟨2,84132,0x1120100111100,[.raw 2 0x17df55f 31 0x373a053905380f3705333730642218200a1d0e180a1602120a11641b013502]⟩,⟨2,37325,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x13902012f020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9570.length) := [(4625,0,0),(9113,0,1),(10046,0,2),(8922,0,3),(9223,0,4),(10194,0,5),(9937,0,6),(9979,0,7),(9239,0,8),(9279,0,9),(9355,0,10),(9035,0,11),(9588,0,12),(4473,1,1),(10205,1,2),(8803,1,3),(9180,1,4),(10309,1,5),(9990,1,6),(10014,1,7),(9234,1,8),(9166,1,9),(9308,1,10),(9022,1,11),(9633,1,12),(0x17a4b6,1,44),(4525,2,2),(10366,2,3),(10015,2,4),(8881,2,5),(9159,2,6),(9147,2,7),(9967,2,8),(9952,2,9),(9899,2,10),(10226,2,11),(9522,2,12),(4089,3,3),(8797,3,4),(11027,3,5),(10183,3,6),(10447,3,7),(8795,3,8),(9264,3,9),(8987,3,10),(8234,3,11),(9566,3,12),(0xce13c,3,34),(10344,3,39),(0x7fe7b,3,48),(4564,4,4),(10368,4,5),(9946,4,6),(10112,4,7),(9116,4,8),(9399,4,9),(9274,4,10),(8837,4,11),(9583,4,12),(0x160c83,4,49),(0x39a5c,4,58),(3993,5,5),(9043,5,6),(8684,5,7),(10502,5,8),(9825,5,9),(10281,5,10),(11152,5,11),(9685,5,12),(4654,6,6),(9230,6,7),(9894,6,8),(9812,6,9),(9814,6,10),(10095,6,11),(9561,6,12),(4530,7,7),(10088,7,8),(9767,7,9),(9946,7,10),(10440,7,11),(9615,7,12),(0x2ba73,7,44),(4553,8,8),(9505,8,9),(9220,8,10),(8717,8,11),(9523,8,12),(4633,9,9),(9522,9,10),(9461,9,11),(9674,9,12),(4633,10,10),(8918,10,11),(9555,10,12),(4030,11,11),(9474,11,12),(0x1e9839,11,17),(0x1eaa8,11,29),(0x1033a2,11,32),(0x760cb,11,54),(0x8fb38,11,56),(0x1c8af1,11,58),(4790,12,12),(0x1aa04,15,55),(3378,17,25),(0x2f5f8,17,36),(75235,17,47),(0x168db3,17,53),(0xffefe,17,55),(66867,18,55),(0x6b047,24,35),(0xbc781,24,36),(8640,24,39),(51468,24,49),(0x2b02a,24,58),(11925,25,50),(50244,29,29),(0x87ef2,29,36),(0x4b116,29,46),(74652,29,52),(2687,29,58),(0x19874,32,36),(0x5e883,32,55),(0x60342,33,48),(0x41b69b,34,45),(0x376dca,34,46),(0x377965,34,47),(0x281f1,34,48),(0x3175a,34,54),(0x16ac23,34,55),(0xefd34,35,35),(0x202e6c,35,36),(0x1b1eb,35,45),(0xa349f,35,47),(0x20b0b5,35,48),(77461,35,53),(0xeab92,35,55),(0x2b30ef,35,57),(0x1834bd,36,44),(0x1c3a13,36,48),(10705,39,46),(3145,39,47),(6223,39,53),(0x72e64,44,45),(0x207316,44,46),(0x11aabc,44,53),(0x72e1e,44,57),(0x64226,45,48),(0x1fe42b,47,56),(0x69534,47,58),(0xaff7e,48,51),(21881,48,54),(0x81ab9,48,55),(0x7aaec,48,58),(0xce023,49,57),(0x67da4,50,55),(0x83235,50,57),(88627,51,53),(29460,51,55),(0x12f947,54,55),(0x29425,55,55),(0x110c28,55,57),(0x5ce2e,55,58),(0x7476a,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(61346,![1,2,2,-1,-1,-3,3,-1,1,3,-4,1,3]),(83979,![3,-3,-4,-1,2,0,1,-2,0,-2,-1,-2,3]),(91936,![1,4,1,-3,2,1,2,-3,-4,-2,1,2,0]),(28532,![2,4,-3,0,0,2,-2,0,-2,4,-1,-3,-1]),(930,![22,38,-30,5,3,19,-17,3,-18,40,-12,-33,-14]),(79,![18,21,-21,38,21,-40,-16,-23,22,9,17,38,1])]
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
theorem conclusion : AffineWireTree.Solves t9570 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9570

namespace W113Vega13.C00.N9571
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9571
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9571.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2a1d7,0x1120100111100,[.raw 2 0x17df55f 10 0x1300222020206013502]⟩,⟨2,0x39641,0x21011000011,[.raw 2 0x3f75ff5 10 0x1350201300222020206]⟩,⟨2,0x3571c,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,53050,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,2857,0x2010010001111,[.raw 2 0x3df7f55 8 0x136020132020b04]⟩,⟨2,59827,0x1010010002111,[.raw 2 0x1df7fd5 8 0x13602013a020b04]⟩,⟨2,33137,0x1010010001112,[.raw 2 0x1df7f57 12 0x13602013a01390134020b08]⟩,⟨2,99506,0x1110010002111,[.raw 2 0x15f7fd5 8 0x136020b04013a02]⟩,⟨2,50058,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013a02]⟩,⟨2,70784,0x110101001112,[.raw 2 0x35ddf57 8 0x134020304013902]⟩,⟨2,4297,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x13902012f020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9571.length) := [(1270,0,0),(2176,0,1),(1625,0,2),(2460,0,3),(2579,0,4),(2421,0,5),(2014,0,6),(1976,0,7),(1974,0,8),(2082,0,9),(2198,0,10),(2067,0,11),(2457,0,12),(1304,1,1),(2831,1,2),(1614,1,3),(2287,1,4),(1818,1,5),(2946,1,6),(1874,1,7),(2143,1,8),(1840,1,9),(2080,1,10),(2417,1,11),(2063,1,12),(1705,2,2),(1503,2,3),(1758,2,4),(1744,2,5),(3200,2,6),(2087,2,7),(2326,2,8),(2069,2,9),(2185,2,10),(2356,2,11),(1400,2,12),(1211,3,3),(2415,3,4),(2411,3,5),(1571,3,6),(2406,3,7),(2121,3,8),(2392,3,9),(2058,3,10),(2127,3,11),(2755,3,12),(0x182d1c,3,48),(1335,4,4),(2309,4,5),(2274,4,6),(1743,4,7),(1926,4,8),(1806,4,9),(2285,4,10),(0x19489f,4,11),(2338,4,12),(15380,4,52),(1159,5,5),(1752,5,6),(2282,5,7),(2163,5,8),(2187,5,9),(2256,5,10),(2142,5,11),(2460,5,12),(1741,6,6),(1465,6,7),(2113,6,8),(1363,6,9),(2406,6,10),(2397,6,11),(1558,6,12),(1430,7,7),(2460,7,8),(2818,7,9),(2122,7,10),(2162,7,11),(2263,7,12),(0x26443,7,35),(1151,8,8),(2525,8,9),(2053,8,10),(2205,8,11),(2154,8,12),(1339,9,9),(2136,9,10),(2345,9,11),(2395,9,12),(1079,10,10),(2030,10,11),(2193,10,12),(1123,11,11),(2105,11,12),(0x11d768,11,15),(0x879b9,11,29),(0x288f7,11,32),(0x623525,11,34),(0x61676,11,46),(0xebf87,11,48),(0x1e07b6,11,54),(0x7e338,11,57),(1255,12,12),(97192,13,56),(0x20d13,14,55),(29389,16,35),(0x4d500,16,54),(55113,17,46),(0x5a196,17,47),(0x4303d,17,53),(0x91059,17,55),(10457,17,57),(0x47bcf,24,34),(0xbc75c,24,35),(0x13b703,24,36),(0x1ed05,24,55),(13857,26,39),(0x2eb5d,26,44),(0x71fd9,29,36),(0x1e842,29,47),(9553,32,46),(88721,32,47),(0x28300,32,55),(0x4fc00,33,44),(0xfd792,34,35),(77354,34,36),(0x9a3099,34,46),(0xf4384,34,47),(0x326a2a,34,48),(0x670de7,34,55),(0x3a00b8,34,57),(0x6856c4,34,58),(0x51ba9,35,36),(0x5d986,35,44),(0x943b2,35,45),(46599,35,48),(0xcf93a,35,54),(0x17f134,35,55),(0x14af0c,35,57),(0x13b78a,35,58),(0xac644,36,48),(0x1d6f90,36,54),(35190,44,45),(0x18fd67,44,46),(0x22f42,44,51),(0x7be30,44,54),(0x15dfcf,44,57),(0x230c3,44,58),(8903,45,48),(0x1a8de4,46,48),(0x87045,47,51),(0x53367,47,52),(0x7f98f,47,54),(0x116258,47,56),(0x23601,48,51),(0x1ec907,48,55),(0x29d1a1,48,58),(0x19db27,49,57),(0x4c339,51,55),(0x6606f,51,57),(0x19323b,54,55),(0x300de,54,58),(0x20d4a5,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(25,![37,-30,-20,-19,32,-7,-2,-19,-11,-29,-4,0,40]),(104,![2,-17,-29,20,-6,11,-40,26,5,36,-16,0,24]),(227,![34,-14,-35,5,40,6,-4,-26,-16,-31,3,0,32]),(38668,![1,4,0,-2,1,-2,1,-2,1,1,-1,0,0]),(1301,![17,-24,-16,-11,28,3,5,-3,-15,-1,-25,3,40]),(2332,![2,36,28,-21,10,-21,40,-22,-3,-15,-15,23,2]),(2580,![3,40,10,-19,-14,-18,-6,-5,23,4,14,3,-29]),(2961,![17,-1,2,-7,19,-9,3,-19,-1,-40,16,13,9])]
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
theorem conclusion : AffineWireTree.Solves t9571 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9571

namespace W113Vega13.C00.N9572
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9572
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9572.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x11b815a5,0x21011000011,[.raw 2 0x3f75ff5 10 0x1350201300222020206]⟩,⟨2,0x340d5af,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0xaadbc57,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x71dc41c,0x2010010001111,[.raw 2 0x3df7f55 8 0x136020132020b04]⟩,⟨2,0x5587210,0x110012000111,[.raw 2 0x35f7fd5 10 0x12e0201390132012d06]⟩,⟨2,0x543bcf7,0x110101002110,[.raw 2 0x35ddfd7 6 0x13902012d02]⟩,⟨2,0xa3a2f33,0x1120100111100,[.raw 2 0x17df55f 10 0x1300222020206013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9572.length) := [(0x135c2f,0,0),(0x26c133,0,1),(0x26c42f,0,2),(0x26b6a6,0,3),(0x26c00d,0,4),(0x26bb3f,0,5),(0x26b612,0,6),(0x26ba5a,0,7),(0x26bedc,0,8),(0x26b980,0,9),(0x26b443,0,10),(0x26bb45,0,11),(0x26be9d,0,12),(0x1357f6,1,1),(0x26b6c9,1,2),(0x26ba56,1,3),(0x26c554,1,4),(0x26bafe,1,5),(0x26b9fc,1,6),(0x26b5cc,1,7),(0x26bae1,1,8),(0x26b0a7,1,9),(0x26ba36,1,10),(0x26bd30,1,11),(0x26c68b,1,12),(0x135a99,2,2),(0x26b16b,2,3),(0x26c364,2,4),(0x26b72f,2,5),(0x26bccf,2,6),(0x26b458,2,7),(0x26bbbc,2,8),(0x26b56c,2,9),(0x26bc84,2,10),(0x26c060,2,11),(0x26c1af,2,12),(0x4cce0b82,2,36),(0x31ff4056,2,55),(0x135efa,3,3),(0x26b5a7,3,4),(0x26bf28,3,5),(0x26c266,3,6),(0x26b6cf,3,7),(0x26b93f,3,8),(0x26c329,3,9),(0x26bba1,3,10),(0x26b5a9,3,11),(0x26b258,3,12),(0x135fe4,4,4),(0x26b4dd,4,5),(0x26b658,4,6),(0x26ba0f,4,7),(0x26bb65,4,8),(0x26b555,4,9),(0x26b83e,4,10),(0x702eef2a,4,11),(0x26c04a,4,12),(0xdeebdc4,4,54),(0xae45c5e,4,57),(0x135b6d,5,5),(0x26bbbc,5,6),(0x26c05b,5,7),(0x26b64f,5,8),(0x26be66,5,9),(0x26bfb7,5,10),(0x26bbb4,5,11),(0x26b68e,5,12),(0x135c64,6,6),(0x26bfd8,6,7),(0x26b908,6,8),(0x26bb63,6,9),(0x26bb64,6,10),(0x26b9ae,6,11),(0x26b916,6,12),(0x1359ca,7,7),(0x26bda4,7,8),(0x26bc26,7,9),(0x26bb4f,7,10),(0x26b6fb,7,11),(0x26b727,7,12),(0x135c83,8,8),(0x26b8dd,8,9),(0x26bcb0,8,10),(0x26bd2b,8,11),(0x26bcc6,8,12),(0x135c41,9,9),(0x26bf9e,9,10),(0x26b466,9,11),(0x26b7c1,9,12),(0x135b9c,10,10),(0x26b7d6,10,11),(0x26b736,10,12),(0x136173,11,11),(0x26c072,11,12),(0x45d634b4,11,24),(0x52a6a8b0,11,29),(0xf07cbd4,11,32),(0x2aa79659,11,35),(0x135fab,12,12),(0x2096ac8f,12,35),(0x54696cd,13,51),(0x9bbaf3c,13,54),(0xf9b3aa7,13,57),(0x9eb154a,14,46),(0x7e02d1,14,55),(0x2e2925b,16,29),(0xa35d198,17,25),(0x9e6ff28,17,55),(0x71793ca7,24,34),(0x73fb04,24,35),(0x3f0fb013,24,36),(0x14840593,24,44),(0x20027cb,24,54),(0x1a47db63,24,57),(0x7de15bb,25,29),(0x1e68f1d0,25,34),(0x9b7fe6d,25,51),(0x106d648,25,54),(0x3baf238,26,44),(0x2b3651dd,29,36),(0x479fb8c,29,44),(0x102eb9eb,29,47),(0x1a075830,29,53),(0x1168871,30,34),(0x2d9a501a,32,34),(0x1cc231f,32,36),(0x2e4ad18,32,44),(0x23b07969,33,48),(0x7149444,33,50),(0x6f3dd64a,34,35),(0x15b5dd797,34,36),(0x150ed28ff,34,45),(0x20585ef11,34,46),(0x163a4930,34,48),(0x27ccd45e,34,51),(0x6b9b64e,34,54),(0x94c12d7c,34,55),(0x4919281d,34,57),(0x24e47380,35,36),(0x77e01c8e,35,44),(0x1ca8648,35,45),(0xda78e063,35,48),(0xc33da09,35,50),(0xe93edf99,35,55),(0xc47a4c22,36,48),(0x22c6d425,36,54),(0x25b53d23,44,45),(0xf75a6f,45,48),(0x162a5c9,46,54),(0x44d8d82c,46,57),(0x28444342,47,51),(0x5629ba10,47,54),(0x2504fe0a,47,57),(0x285fc2df,48,51),(0x5a087cc5,48,55),(0x17c7bb75,50,55),(0x23d20618,51,53),(0x28c4822,51,55),(0xd8c4f4,53,57),(0x1b0fa503,54,54),(0x1e69c72,54,55),(0x475a5c0,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(56632,![21,-40,-26,12,5,13,13,-27,-6,-38,12,0,19]),(0x6b1e8,![30,40,38,-38,38,-27,-25,-8,13,-25,-15,13,31]),(0x4fd08,![2,-19,-20,36,29,10,12,-23,-15,-28,-11,16,40]),(0x99011,![23,-3,-40,2,11,-21,-15,-14,28,11,15,-22,0]),(0x6112d,![7,0,17,-31,10,0,2,-8,6,-26,-2,40,28]),(0x10fd48,![3,-40,-18,37,15,-5,-10,14,-13,-23,15,5,26]),(38517,![4,26,40,18,-21,-24,-28,38,-11,-11,7,7,-2]),(0x27296,![40,7,-36,-20,-8,-40,17,8,-22,14,32,19,-12]),(97804,![14,-13,8,-17,8,1,1,-6,-1,-40,16,-10,21]),(0x635bc,![1,-5,-16,5,-3,4,4,-6,3,8,1,-40,1]),(0x1408ac,![5,40,14,-23,-14,-7,-7,-10,15,-4,16,-13,-26]),(0xa55c1,![18,13,-40,-6,22,3,3,-26,-9,5,14,18,-4])]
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
theorem conclusion : AffineWireTree.Solves t9572 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9572

namespace W113Vega13.C00.N9578
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9578
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9578.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1fc5b27cfd3e4846906,0x2010010001111,[.raw 2 0x3df7f55 8 0x136020132020b04]⟩,⟨2,0xa4a00b67f4e1508aa3,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020132020304]⟩,⟨2,0x181686f9d83ad639790,0x110101010002,[.raw 2 0x35dddff 10 0x13a0224040133020104]⟩,⟨2,0x1c1ceaacd04ef0e2eac,0x110012000011,[.raw 2 0x35f7ff5 23 0x13c020536053505330a3202210220021804110a010f13]⟩,⟨2,0x29c6523802aeb1e83ee,0x110021000011,[.raw 2 0x35fdff5 22 0x13c02012a01290128012701261421141a461801af11]⟩,⟨2,0x153020a0f8a8f379b,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013202]⟩,⟨2,0xaf879d75b40a09ff2b,0x110101000102,[.raw 2 0x35ddfdf 8 0x13902012d020104]⟩,⟨2,0x997e7fd91a8e512a30,0x1001010110002,[.raw 2 0x1f775ff 8 0x13b020134020304]⟩,⟨2,0xf25713f8120c439902,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x13b02012f020304]⟩,⟨2,0xa1fe27c987a846a098,0x21011000011,[.raw 2 0x3f75ff5 10 0x1350201300222020206]⟩,⟨2,0xad5838cf47a316f9d7,0x110101001112,[.raw 2 0x35ddf57 8 0x134020304013b02]⟩,⟨2,0xb9a04ae86fb7f5828c,0x1020110101100,[.raw 2 0x1fd775f 29 0x233c1439283605331e3205300f2c012714243c220c2014183719013802]⟩,⟨2,0x24e7bb52a1f6e996b51,0x1001010101102,[.raw 2 0x1f7775f 8 0x133020138022404]⟩,⟨2,0x17cce436fdcd2d6473,0x1001010101112,[.raw 2 0x1f77757 10 0x133020104013a022404]⟩,⟨2,0xb4ee785685330de9e6,0x120011000011,[.raw 2 0x37f5ff5 23 0x13c02053a0a3605320a220220021d0218021402110a13]⟩,⟨2,0x1adf39419c08f5c0b62,0x121001010011,[.raw 2 0x377ddf5 29 0x13802233c1439283605331e3205300f2c012714243c220c2014183719]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9578.length) := [(0xd55ff6adc3d6cae3f50,1,14),(0xfa913397fc93097a26,1,42),(0x239d5198737cbaa5e9a,3,39),(0xd5008b89093e3fb540,13,26),(0x39a78a4052177429cc,14,19),(0xe3ea70d20526208018,14,56),(0x1d9f5992abb39f109c,16,26),(0x362bcc428885dacd9c,16,36),(0xbd31e1b166d8b91952,16,51),(0x33a402b4f016606573e,16,52),(0xe3ea70d20526208018,16,54),(0xd99295815ae1ca2c98,17,17),(0x1245616a6c64b7ee13c,17,35),(0x332bb13a41d9faeed94,18,48),(0x22ec4c7b71cdf5043d8,18,50),(0x4a3b07c73bbd86af1ee,18,58),(0x1418b050b83a0362e38,19,19),(0x281d76664e9032328a8,20,24),(0x3c2c7c7427d1beb0c0,21,44),(0x50402f7a0d75b58594,21,54),(0x41d9118c0c1ea20f3c2,22,54),(0x7501f54e918b8a710f4,23,34),(0x11b33a3f4d8ec6b7152,23,44),(0x3a80faa748c5c53887a,23,50),(0x8d69cae7f52ba9aa18,24,29),(0x73066853fa1a68721fc,24,34),(0x11a3454ed7abcb39282,24,44),(0x23d65163dfe8d4ca570,24,50),(0x3e8e1c1b42591f2887a,24,53),(0x16b0ee8a613d1911c4a,25,44),(0x32ee936e2e2e094591a,25,58),(0x1cb281fe8938e44c5cc,26,34),(0xe87d595adbb929c4a94,26,35),(0x8d7f6394bd74a8f1a6,26,44),(0x5451c591cb9f96057e,26,54),(0x2d4a88eebb4bf3fea58,26,58),(0x323bb9b77609094ae36,26,59),(0x111b6f9217605cff0c4,27,29),(0xef5e2b37d7838da3ae,27,50),(0x24ea3ee79e014cd0900,28,60),(0x1e726175614fcacdd9c,29,29),(0x3d68cff19ba39e5984a,29,53),(0x2f295c57adefa068944,30,34),(0x1794ae2bd6f7d0344a2,30,44),(0x50a0fc0c3697af3ce2,31,48),(0x4aa63ffee266eae4d0,31,50),(0x52eb5d45f3131afb192,31,54),(0x303c3e1615af82cd3ea,32,51),(0x1f834087c45f198ff0,32,57),(0x263c00c1d7e1dcad86c,33,48),(0x10e00d2cf0607baaaa4,34,38),(0x675588b2b0dafc1790,34,40),(0x49126e30e11c6f636a,34,42),(0x27456051b0a011ca016,35,39),(0x4ab677e7d08904fb30,36,39),(0x15ad60511a694e36d6,36,42),(0x2d747fe83ad515c0a7,38,49),(0x795d54762e073897c8,38,52),(0x92779ab8c3db4d536c,38,54),(0x466b7f443438051fff,38,57),(0x23b1a3f2881ec37553,38,60),(0xfc107138b75cb292,39,39),(0x8b943b238bd0f9826b,39,50),(0xa12bba84d38ee3735,39,52),(0x27beea5a623f3b432d,39,53),(0xfc0e4e46b82b264f7,39,54),(0x7c7710eec59b38d2b8,39,57),(0x83a79cf990dc8fd820,40,54),(0x7469e0eabaa41213b1,40,60),(0xc72129527aaae8833,41,54),(0x55f15573cac7c9017f,41,60),(0x31a3d0ce3007bcc6b8,42,52),(0x547d8938b6c4ba6264,42,54),(0x5ec12779c06826497b,42,60),(0x1968ac6d409ea971f38,47,52),(0x74e5a56e6cd4c017dbb,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t9578 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9578

namespace W113Vega13.C00.N9579
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9579
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9579.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,81839,0x112011000011,[.raw 2 0x35f5ff5 8 0x137020104013c02]⟩,⟨2,45821,0x110211000011,[.raw 2 0x35f5ff5 10 0x1370224020106013c02]⟩,⟨2,0x29029,0x12011000011,[.raw 2 0x3df5ff5 8 0x13502013c020b04]⟩,⟨2,0x22191,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,16321,0x110011000211,[.raw 2 0x35f5ff5 6 0x12e02013c02]⟩,⟨2,71488,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013202]⟩,⟨2,56207,0x110101001112,[.raw 2 0x35ddf57 8 0x134020304013b02]⟩,⟨2,81721,0x110101010002,[.raw 2 0x35dddff 10 0x13a0224040133020104]⟩,⟨2,0x25b11,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x13b02012f020304]⟩,⟨2,36918,0x2010010001111,[.raw 2 0x3df7f55 8 0x136020132020b04]⟩,⟨2,36290,0x1020010001111,[.raw 2 0x1ff7f55 27 0x13602143b0a370a320530052f0127142314220c20101d04182d17]⟩,⟨2,23851,0x1102100111100,[.raw 2 0x17df55f 8 0x13c020b04013502]⟩,⟨2,31008,0x1120100111100,[.raw 2 0x17df55f 12 0x13c0130012e022208013502]⟩,⟨2,56509,0x1020110101110,[.raw 2 0x1fd7757 17 0x5360a2402200219041402100f0d013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9579.length) := [(9711,0,0),(18712,0,1),(18092,0,2),(18334,0,3),(19254,0,4),(18665,0,5),(17126,0,6),(18991,0,7),(18862,0,8),(18884,0,9),(18349,0,10),(18863,0,11),(18250,0,12),(9783,1,1),(18874,1,2),(18305,1,3),(18592,1,4),(18746,1,5),(19194,1,6),(18351,1,7),(17941,1,8),(18348,1,9),(19105,1,10),(19253,1,11),(17698,1,12),(0x1c9ab6,1,14),(0x235768,1,35),(0x2ec42c,1,46),(0x241a47,1,48),(0x229a24,1,50),(9223,2,2),(18771,2,3),(18424,2,4),(18809,2,5),(19094,2,6),(18691,2,7),(18614,2,8),(18268,2,9),(19115,2,10),(18283,2,11),(18104,2,12),(9367,3,3),(18488,3,4),(18584,3,5),(18950,3,6),(18520,3,7),(18811,3,8),(18614,3,9),(18444,3,10),(18326,3,11),(19231,3,12),(0xad425,3,16),(0x5d1ebc,3,34),(7351,3,39),(0x10b8f1,3,48),(9372,4,4),(18368,4,5),(18366,4,6),(18649,4,7),(18195,4,8),(18820,4,9),(18825,4,10),(19133,4,11),(18118,4,12),(9238,5,5),(19448,5,6),(18340,5,7),(18058,5,8),(18540,5,9),(18963,5,10),(18925,5,11),(18399,5,12),(9219,6,6),(18969,6,7),(19841,6,8),(18168,6,9),(18175,6,10),(17625,6,11),(19076,6,12),(9177,7,7),(18215,7,8),(18791,7,9),(18632,7,10),(18940,7,11),(18875,7,12),(8802,8,8),(18769,8,9),(19324,8,10),(19098,8,11),(18372,8,12),(9368,9,9),(18559,9,10),(18483,9,11),(18650,9,12),(8916,10,10),(18372,10,11),(19377,10,12),(9219,11,11),(18263,11,12),(51872,11,54),(0x64635,11,60),(9104,12,12),(0xcaab7,16,35),(0x5244c,16,36),(21882,18,48),(0x1d07d,19,58),(0xf1c05,24,35),(3375,24,39),(0x38440,24,44),(86625,24,49),(90675,24,57),(0x104c04,25,34),(53283,25,50),(0x49313,25,58),(516,30,39),(0x31486,32,44),(0xa7f25,34,35),(0xf69d2,34,36),(0xd44a7,34,46),(0x2330a6,34,47),(0x1b9c4e,34,53),(0xa91f8,34,54),(0x7dc0a,34,55),(0x7916c,35,35),(0xbf78d,35,47),(0xe9c94,35,48),(0xb558b,35,50),(0x68f8e,35,54),(0x9767a,35,56),(0x1b72d9,35,59),(44439,36,39),(0xc4ec4,36,44),(0x3f47e,36,47),(0x17fb1f,36,48),(73380,36,54),(0x355253,36,58),(27990,39,53),(0x11eac6,44,46),(0xfbed3,44,47),(0x1da48,44,48),(0xc7edd,44,53),(0x49775,44,54),(62486,44,55),(0x1a3ee,44,58),(0xdab04,44,59),(0xa631c,45,54),(0x46784,46,54),(0x74c7f,47,52),(0x4aa35,47,53),(0x2c2cd,47,54),(0x21b39a,47,57),(0x9599e,48,49),(0xf3734,48,51),(0x3736e,48,54),(0x9666e,49,58),(0x5e872,49,59),(0x54c0c,53,53),(0x479fa,53,57),(0x3f49c,54,54),(0x7532f,54,55),(0x57c4a,56,58),(0x8b6d2,57,59),(0x2a720,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(881,![15,5,29,-14,4,-8,13,-20,-6,8,-27,18,40]),(886,![40,3,-15,-14,21,-8,-36,4,-8,11,-5,20,-14]),(1048,![19,12,-37,-28,25,-9,26,-15,5,-24,5,-40,15]),(2962,![15,-19,-5,3,-11,-20,38,-13,-40,5,28,21,-18]),(490,![4,-40,-12,11,-2,-12,-7,5,5,12,-3,-11,20])]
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
theorem conclusion : AffineWireTree.Solves t9579 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9579

namespace W113Vega13.C00.N9580
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9580
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9580.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x22588491e547ddb1bf94,0x110101002110,[.raw 2 0x35ddfd7 6 0x13b02012d02]⟩,⟨2,0x5ef5856f2d42f2e05934,0x110102001110,[.raw 2 0x35dff57 29 0x13b02053a2d390f370f3305320a30232d0126042030190618040f7319]⟩,⟨2,0x3cd6d9fe3970861f106c,0x120101010001,[.raw 2 0x37dddfd 27 0x13a022404053b143819360535053201271e2314220a1802142315]⟩,⟨2,0x76970e961bc580e4a9bc,0x21011000011,[.raw 2 0x3f75ff5 10 0x1350201300222020206]⟩,⟨2,0x3f6c38000e84ff87f244,0x110101010002,[.raw 2 0x35dddff 10 0x13a0224040133020104]⟩,⟨2,0x2da248a95644309deb76,0x1001010112001,[.raw 2 0x1f775fd 6 0x12d02013b02]⟩,⟨2,0x3f0dd12d9da6ebef1d8,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x1c6c8c06e602ec71022,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013202]⟩,⟨2,0x117702419cc9591cb626,0x2010010001111,[.raw 2 0x3df7f55 8 0x136020132020b04]⟩,⟨2,0x92e5c5a1a350d06f08a,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020132020304]⟩,⟨2,0x2e0c8ee240e13ca03e88,0x2110010001111,[.raw 2 0x35f7f55 8 0x136020b04013202]⟩,⟨2,0x1cf0ceb87ca7122554a0,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0xc774ee73437be946cec,0x1001012110001,[.raw 2 0x1f775fd 29 0x53a2d390f370f3305320a30232d0126042030190618040f7319013b02]⟩,⟨2,0x376570bfe4f9d5188094,0x1020110101100,[.raw 2 0x1fd775f 25 0xa3b0f3714360f3214240a2314220220061802101415013802]⟩,⟨2,0x14fd7751303d8b4ccd5e,0x1120100111100,[.raw 2 0x17df55f 10 0x1300222020206013502]⟩,⟨2,0x12b2993e2c6a33e18040,0x1021001010001,[.raw 2 0x1f7ddfd 14 0x13a0136013206012f0222020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9580.length) := [(0x1b879045107526c79ac68,1,14),(0x113b399ba713f4ef8e664,11,13),(0x197e6ebc2cfffcf2f3de8,11,15),(0x2d7c5650ed42805230a2c,11,26),(0xc04d76e2f4e08adb9080,11,32),(0x1f445631bc68f7e60994,11,33),(0x7e17cc1f508a1bd1fb6,13,57),(0xf02fdce6f20c232f430,14,25),(0x22367b55898f479de0a4,14,26),(0x3e6f1440df46d34dc71c,14,46),(0x19b79e6033657fc0f956c,15,36),(0x35deb05113cfd5ea0d84,15,54),(0x3859787062047cfe4e6e,15,57),(0x24e8464f63f520a96914,16,24),(0x30a07cfdb99e260927c90,16,35),(0x67adbb23368fc7c1ccb8,16,51),(0xb189f238f872640e2a50,16,54),(0x53b824d9733cb2d555cc,16,57),(0x3d67a08a98da210acfc6,17,54),(0x8b1cf8132fd25ee8650c,18,48),(0x4d60b6ec1082b7e7214c,18,50),(0xd04e6a98b84908f57ee6,18,58),(0x5aaf1eccc2d4e7459d44,19,47),(0xbc49cbd324d4e14b86d0,23,34),(0x409045fa6f7325a125a8,24,24),(0x9fbe7b04eee73d249284,24,34),(0x416f9b7bda6a5a40e63a,24,44),(0x16278bd03ed44c6f5768,24,47),(0x70cc1d05040df7af8968,24,49),(0xdc957b36cffdbcfa2216,24,55),(0xc70caf8b6feabbf6a2a,24,57),(0x7bff0cb1b75dcb19bd82,24,59),(0x14841584e755826c7697c,25,34),(0x5c7608384f594297c2e8,25,44),(0x11c90e69aa97ccb9311da,25,50),(0x227af1a2872b4702db38,26,54),(0x836eee33b47a696296fa,26,58),(0x77f23eb5a18e6f92b9c,29,29),(0xc09f0a256cb9437745f4,29,46),(0x6019bb7fdaf92cc32ac,29,57),(0x284f048a8a44372cc110,30,57),(0x252e9383400e2a8803820,31,34),(0xe44b7a247c5d954c8ec8,31,58),(0x4b84d12d8113096507a4,32,36),(0x44247b119e2128c0d94c,32,44),(0x832fb2fd0a93963b0e6,32,54),(0x13fe7a8424b5e32f7726,34,38),(0x9c4ead98513fe163b02,35,39),(0xce5c187f656e695dd9a,35,44),(0x1f0cfd45dcb1973d6488,36,38),(0xb159bc1cbe125397e5c,36,39),(0x2ccd1e7d0b662138eb126,36,48),(0x698a88e12e6896eb068c,36,50),(0x1ed6d1af2e868cc8db3f,38,59),(0x207a8a9c358d526338,39,39),(0xe529c4e2388716936ca,39,51),(0x380d26083f2f30db6b1,39,53),(0x2629ae9bef2f4ef5ec2,39,54),(0x26fd1ee3008d992c1df,39,55),(0x71c437d00d1ccb7077d,41,57),(0x3805e20283569a5fdb56,44,51),(0x1eefa466fd8d7337ea2a,44,53),(0x2a89bb079079935df714f,44,55),(0x152d83a771a7958ccf64a,47,49),(0x15ea4701db2af074c135,47,52),(0x10dce801163bca3c9aea0,47,59),(0x97667dffab0814780b7a,48,51),(0x5a22fac912ec37df094a,48,54),(0xabdc21bb19b8e0c93e49,49,55),(0x8f6b8b1a1c0fd1d3afd9,50,51),(0x11a424ec26b12a5492e6,50,55),(0x88ebf2e2433df1d9e7ef,51,55),(0x947b34d1504425d2e973,53,55),(0x154e30927a868b94a0220,54,54),(0xbbb5a6684e26cefab55e,55,55),(0x31980b459731ac0c0968c,59,59)]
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
theorem conclusion : AffineWireTree.Solves t9580 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9580

namespace W113Vega13.C00.N9581
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9581
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9581.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x23041,0x110101010012,[.raw 2 0x35dddf7 8 0x138022404013302]⟩,⟨2,43308,0x1001010101102,[.raw 2 0x1f7775f 8 0x133020138022404]⟩,⟨2,80371,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x1e068,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x3148a,0x21011000011,[.raw 2 0x3f75ff5 10 0x1350201300222020206]⟩,⟨2,0x2a3f1,0x1020110101100,[.raw 2 0x1fd775f 27 0xa3a05390a370f3605350a32053014220420041802101417013802]⟩,⟨2,67561,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020132020304]⟩,⟨2,21554,0x2010010001111,[.raw 2 0x3df7f55 8 0x136020132020b04]⟩,⟨2,0x1924b,0x2110010001111,[.raw 2 0x35f7f55 8 0x136020b04013202]⟩,⟨2,5091,0x1020010001111,[.raw 2 0x1ff7f55 36 0x1360201fa3701fa324b304b2f04290727042603f42303f422018c2001f01d6418068719]⟩,⟨2,37810,0x111021000001,[.raw 2 0x357dffd 8 0x13702013a020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9581.length) := [(745,0,0),(2672,0,1),(3522,0,2),(2439,0,3),(1886,0,4),(1689,0,5),(1679,0,6),(3068,0,7),(2306,0,8),(3069,0,9),(3104,0,10),(2677,0,11),(1127,0,12),(1556,1,1),(2274,1,2),(2427,1,3),(3450,1,4),(3112,1,5),(3061,1,6),(1088,1,7),(1551,1,8),(1187,1,9),(1422,1,10),(2781,1,11),(3535,1,12),(0x58f2e,1,48),(563,2,2),(1437,2,3),(2602,2,4),(3139,2,5),(3035,2,6),(1264,2,7),(2628,2,8),(1875,2,9),(940,2,10),(2065,2,11),(3893,2,12),(412,3,3),(1525,3,4),(2914,3,5),(2964,3,6),(1879,3,7),(3115,3,8),(3682,3,9),(1477,3,10),(992,3,11),(2588,3,12),(7790,3,13),(0x2dcda6,3,34),(15876,3,44),(0x21007,3,47),(0x3189a4,3,48),(0x17a48e,3,50),(0x263d68,3,55),(1299,4,4),(3124,4,5),(3087,4,6),(1350,4,7),(1981,4,8),(2677,4,9),(1562,4,10),(2053,4,11),(2885,4,12),(66913,4,54),(1294,5,5),(2638,5,6),(1802,5,7),(1366,5,8),(1655,5,9),(2419,5,10),(2777,5,11),(2398,5,12),(1313,6,6),(1823,6,7),(1399,6,8),(1642,6,9),(2409,6,10),(2672,6,11),(2460,6,12),(1567,7,7),(3465,7,8),(2987,7,9),(2420,7,10),(1773,7,11),(1987,7,12),(57682,7,35),(1230,8,8),(2216,8,9),(3342,8,10),(2764,8,11),(1381,8,12),(467,9,9),(2975,9,10),(3008,9,11),(2308,9,12),(905,10,10),(1417,10,11),(2693,10,12),(1037,11,11),(2978,11,12),(19336,11,32),(0x1c2b84,11,34),(0x1d5a8,11,36),(0x55009,11,47),(18631,11,48),(0x7b228,11,50),(0x258bb5,11,54),(920,12,12),(99308,13,57),(22186,14,35),(0x3f2f3,16,35),(0xa0387,17,35),(16018,17,36),(21661,17,53),(0x24011,17,55),(0x1f25e,17,58),(0x2e6b4,24,35),(0x1e0ea,24,44),(0x28ed7,24,54),(0x226a8,24,55),(97533,24,57),(0xcdd4c,24,58),(0x37847,25,44),(0x2ca0a,25,57),(0x4a6e9,26,35),(0x27619,26,55),(0x6c7b6,32,34),(0x19c93,32,54),(84770,32,58),(0x2e93b,33,48),(0x5d9b96,34,36),(0x1a0853,34,46),(0x46c0e,34,48),(0x71b59,34,51),(0x14133d,34,54),(0x239b36,34,55),(0x3e147,34,57),(0x16ec39,34,58),(24523,35,38),(49135,35,39),(0x32370e,35,45),(82974,35,51),(0x11691d,35,54),(0x5c679,35,55),(0x3268d7,35,58),(50067,39,46),(36318,39,58),(6024,44,45),(0x64bb2,44,46),(0x4030e,44,53),(0xc90af,44,55),(0x103ffb,44,58),(0x8f297,46,54),(0x328eb,47,51),(0x5a593,47,54),(0x1df4ce,47,57),(0x3c042,48,51),(0x9a965,48,57),(0x1037e7,48,58),(0x204ae,50,57),(0x86edf,50,58),(0xb2ff6,54,54),(0x8c39e,54,58),(0x15b8b7,55,56),(0x116f90,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(11,![38,-29,-38,13,14,6,4,-10,4,-40,-15,4,36]),(30612,![2,3,0,-4,0,0,3,-2,1,2,-4,0,2]),(937,![6,17,29,1,16,-7,-10,-4,-12,-18,-1,40,8]),(2250,![4,-40,-17,15,3,5,5,-9,3,-27,3,-1,30]),(459,![10,-3,-34,-40,-20,19,19,-14,24,32,-27,-38,15]),(145,![16,-38,-13,0,-30,-30,-30,40,30,17,21,-1,-25])]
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
theorem conclusion : AffineWireTree.Solves t9581 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9581

namespace W113Vega13.C00.N9583
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9583
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9583.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1e6de3a0d596e,0x1001010101120,[.raw 2 0x1f7775f 8 0x13a020138022404]⟩,⟨2,0x1ba0b5fc7c5ec,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x3dac772e5d622,0x21011000011,[.raw 2 0x3f75ff5 10 0x1350201300222020206]⟩,⟨2,0xd98c0db58766,0x2010010001111,[.raw 2 0x3df7f55 8 0x136020132020b04]⟩,⟨2,0x1007a589ac23a,0x2110010001111,[.raw 2 0x35f7f55 8 0x136020b04013202]⟩,⟨2,0x1762cdc9a11fc,0x1120100111100,[.raw 2 0x17df55f 10 0x1300222020206013502]⟩,⟨2,0x32b0a7135d0d0,0x110101010021,[.raw 2 0x35dddfd 8 0x138022404013a02]⟩,⟨2,0x10741aa2dc388,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020132020304]⟩,⟨2,0x704c1037aaf0,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x160ddcb5c7c,0x1000110101120,[.raw 2 0x1fd775f 8 0x13a022404013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9583.length) := [(0x85a4c62c37b8c,2,11),(0x144bbf8bf82320,3,48),(0xa0f5fb8b75814,3,55),(0x64a81895979ea0,4,11),(0x42ee627a3c6eec,11,11),(0xb8f1feccaed0,11,15),(0x4cc432a8a974,11,17),(0x8b84fe5d1fd6c,11,26),(0x26f27e8ffca36,11,46),(0x122de27c4cb88,13,33),(0x2a181aa8c657a,13,52),(0xec9209a4a37a,14,52),(0x3fc5adf2e7f4,14,54),(0x34127f1362c04,15,36),(0x56221579bf52,15,54),(0x863cb25230d78,16,54),(0x38d1f1bb301d0,17,35),(0x224c983e08a6c,17,36),(0x1102713c2c4c8,17,48),(0x2a7ffd66acbc6,17,54),(0x150a15303604c,18,46),(0x237a75d0c79a,18,47),(0x2b8d98f96a0ae,18,50),(0x24008feed120c,18,54),(0x19ab1c806b736,18,57),(0x1f1908cc439c,19,25),(0x611c43aa8d1ec,19,50),(0x6604adb9d4838,22,36),(0x3292b3fabfa90,24,35),(0x26616e9d71f244,24,36),(0x10cb61756191a,24,44),(0xa653b3456aeee,24,55),(0x31ee2772c4a5e,24,56),(0xaf5f98602384,25,26),(0x1dc2ffe00dcd0,25,29),(0x956cbae25fc2c,25,34),(0x498da6dbf8eae,25,54),(0x36535d7e50720,25,56),(0xbb1989524b04,26,54),(0x1ebe11453b3c,29,29),(0x7cd3a006bf44,29,47),(0x54da59f32e384,30,34),(0x7efe20c7fa090,31,34),(0x6fb4b1a714b4,32,34),(0x67611f82af568,32,35),(0x9a410be855e18,32,36),(0x111ba085b354a,32,55),(0x5aaddade8c52,32,57),(0x7f66383032dcc,32,58),(0x3588fbcc42230,33,48),(0x388576d3b7e1e,33,50),(0xa9ad3782634,33,57),(0x2102777de94b58,34,34),(0x2031d28d1fad40,34,36),(0x20f73f60a9dad2,34,46),(0x361da1e96a412,34,53),(0x1087521f5255a4,34,57),(0x3bcc0896af9550,35,48),(0x469968545eaec4,35,51),(0x3b2fa4df2c260,35,58),(0x653993576584,36,38),(0x30924673c904c4,36,48),(0x76916a6021b1a,36,50),(0xf1b2ae120618e,36,51),(0x26991b8d0729c6,36,56),(0x22e051ecc94,44,53),(0xcb1815173ff33,44,55),(0x524e815c00cc,46,51),(0xc709ef6c270e7,46,52),(0x54824ad5ba792,46,54),(0x402908796721f,47,49),(0xea596f45c8d72,47,52),(0x4b1bfc8cb9187,48,51),(0x199b723fbb943,48,58),(0x12f001c4daad9f,49,55),(0x13ff4d7119913d,50,58),(0xa5230efdbc3c5,51,57),(0xa1f3edfcec63c,53,55),(0xbd2c96c568de9,53,58),(0x5c5b0ddb80ae8,54,54),(0x10b59cead2812c,55,58),(0x1f633c754901f9,58,58)]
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
theorem conclusion : AffineWireTree.Solves t9583 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9583

namespace W113Vega13.C00.N9584
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9584
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9584.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x2b7ae,0x2010010001111,[.raw 2 0x3df7f55 8 0x136020132020b04]⟩,⟨2,0x2e718,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x2a048,0x21011000011,[.raw 2 0x3f75ff5 10 0x1350201300222020206]⟩,⟨2,0x3b895,0x110101020001,[.raw 2 0x35ddffd 8 0x13a020139020204]⟩,⟨2,96489,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020132020304]⟩,⟨2,11635,0x1001102111000,[.raw 2 0x1f5f57f 8 0x132020304012e02]⟩,⟨2,0x1a441,0x1120100111100,[.raw 2 0x17df55f 10 0x1300222020206013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9584.length) := [(1254,0,0),(2270,0,1),(1325,0,2),(1279,0,3),(1284,0,4),(1381,0,5),(1799,0,6),(2338,0,7),(1944,0,8),(2983,0,9),(2749,0,10),(1473,0,11),(895,0,12),(1166,1,1),(1337,1,2),(1679,1,3),(2038,1,4),(1390,1,5),(2192,1,6),(1968,1,7),(1852,1,8),(2509,1,9),(2279,1,10),(1889,1,11),(1643,1,12),(10504,1,34),(0x1e1e0,1,50),(0x221144,1,57),(927,2,2),(2778,2,3),(2299,2,4),(2859,2,5),(1839,2,6),(1515,2,7),(2115,2,8),(960,2,9),(2356,2,10),(1788,2,11),(1942,2,12),(1495,3,3),(2259,3,4),(2061,3,5),(2251,3,6),(2359,3,7),(1733,3,8),(1362,3,9),(1226,3,10),(2624,3,11),(2778,3,12),(0xe6426,3,47),(0x278143,3,48),(0x310178,3,50),(0x129507,3,55),(725,4,4),(1644,4,5),(2284,4,6),(2748,4,7),(2138,4,8),(2329,4,9),(1761,4,10),(2003,4,11),(1729,4,12),(1526,5,5),(2004,5,6),(1898,5,7),(2388,5,8),(1380,5,9),(1434,5,10),(1521,5,11),(2306,5,12),(765,6,6),(1764,6,7),(2250,6,8),(1650,6,9),(2269,6,10),(2433,6,11),(1931,6,12),(786,7,7),(1539,7,8),(1480,7,9),(2331,7,10),(2539,7,11),(2133,7,12),(1106,8,8),(1841,8,9),(1561,8,10),(1584,8,11),(2423,8,12),(1287,9,9),(2643,9,10),(2015,9,11),(1751,9,12),(680,10,10),(2102,10,11),(2230,10,12),(1065,11,11),(1712,11,12),(0x15326a,11,24),(0xae6bc,11,32),(0xc154e,11,35),(0x7ed31,11,46),(0x5aba6,11,53),(0x53d7a,11,56),(0xd06bc,11,58),(873,12,12),(77479,13,52),(0x5ee82,14,52),(0x44e31,15,35),(0x21e44,16,26),(9158,16,51),(64894,16,54),(0xa7f05,17,35),(0x1bf70,17,57),(0x57d0e,18,34),(0x6668a,18,35),(0x31efe,18,57),(67826,19,57),(0x669f2,24,35),(0x19b311,24,36),(21770,24,44),(0x37569,24,49),(0x44310,26,35),(97962,26,57),(67711,30,34),(0x25d59,31,34),(0x243b1,32,36),(0x824f6,32,54),(92497,33,35),(0xb3916,34,35),(0x6fd4c2,34,36),(8403,34,39),(0xf2b2a,34,44),(0x21e83c,34,46),(41953,34,48),(0x13bc84,34,53),(0x7830b,34,54),(0x234ad,34,57),(0x2337d7,35,36),(0xb3d33,35,45),(0x7614c,35,48),(0x35bd1,35,57),(0x1ecd0e,35,58),(5067,36,39),(33305,36,47),(0x412cdf,36,48),(0x1e3640,36,54),(0x21b11f,36,56),(5791,39,46),(0xb6317,44,46),(0xdf87f,44,55),(0xd293b,46,49),(0x1fa82,47,51),(0x130782,47,52),(0x3d4de,48,51),(24220,48,54),(0x82beb,49,50),(0xc7d97,49,57),(0x17f83d,49,58),(0x5ef54,50,52),(0x889f4,51,55),(0x1cdf5f,51,57),(0x23d20,52,54),(0xf6ae3,52,55),(0x4e4ef,52,57),(0x36609,53,54),(0xa9896,54,54),(0xa8a3a,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1087,![31,12,10,-16,26,-6,5,-21,-11,-3,-27,19,40]),(623,![14,-12,-39,22,32,10,-15,-34,-15,-27,40,2,-4]),(117,![11,-26,-12,1,-5,-1,32,-2,-25,15,-6,-40,10]),(13,![33,18,-14,-40,-9,-10,-9,-3,-1,20,17,-5,-25]),(863,![10,0,-1,11,26,5,12,-40,-9,-19,-4,8,38]),(1061,![19,-13,-11,-20,-11,8,6,-16,2,21,-2,-40,8]),(529,![13,-37,-11,29,-2,12,-7,6,-40,-20,32,-11,-17]),(993,![23,16,-28,1,12,-40,5,4,-20,26,11,13,0])]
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
theorem conclusion : AffineWireTree.Solves t9584 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9584

namespace W113Vega13.C00.N9585
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9585
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9585.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x36bc6,0x11021000011,[.raw 2 0x3d7dff5 10 0x135020138020b020406]⟩,⟨2,73722,0x111021000011,[.raw 2 0x357dff5 10 0x135020b040138020404]⟩,⟨2,20034,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1380204040135020b04]⟩,⟨2,0x34171,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,20077,0x1000210111100,[.raw 2 0x1ff755f 8 0x138020404013102]⟩,⟨2,87255,0x1000210101100,[.raw 2 0x1ff775f 22 0x13802012a01290128012701261421461d141a01af11]⟩,⟨2,0x1efeb,0x2010010001111,[.raw 2 0x3df7f55 8 0x136020132020b04]⟩,⟨2,25912,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020132020304]⟩,⟨2,14169,0x1020010001111,[.raw 2 0x1ff7f55 36 0x1360201fa3701fa324b304b2f04290727042603f42303f422018c2001f01d6418068719]⟩,⟨2,0x1b3e7,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,82727,0x1000120101100,[.raw 2 0x1fdf75f 10 0x138020135020b020406]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9585.length) := [(5804,0,0),(10464,0,1),(10463,0,2),(10839,0,3),(11200,0,4),(10938,0,5),(11023,0,6),(10919,0,7),(10991,0,8),(10272,0,9),(11547,0,10),(10636,0,11),(11508,0,12),(5799,1,1),(0x7964f,1,2),(11225,1,3),(10604,1,4),(10993,1,5),(11083,1,6),(11445,1,7),(10990,1,8),(12112,1,9),(10447,1,10),(11828,1,11),(10936,1,12),(0x36968,1,17),(0x1ec880,1,24),(0x6396fa,1,35),(0x7a417,1,50),(71517,1,51),(0x1c5c1,1,54),(0xd1f8f,1,55),(6084,2,2),(10754,2,3),(10264,2,4),(10879,2,5),(11505,2,6),(11572,2,7),(10873,2,8),(12354,2,9),(10183,2,10),(11495,2,11),(10980,2,12),(0x1f2ac2,2,34),(5596,3,3),(10190,3,4),(10739,3,5),(12261,3,6),(11860,3,7),(10687,3,8),(11422,3,9),(10785,3,10),(10117,3,11),(10736,3,12),(0x1c8f4,3,13),(0x3093a8,3,48),(0x173f10,3,53),(0x5fc80,3,55),(5685,4,4),(11703,4,5),(11309,4,6),(10511,4,7),(11757,4,8),(10702,4,9),(10958,4,10),(10455,4,11),(10802,4,12),(0x174cb4,4,34),(0x1b5f10,4,35),(0x803c8,4,44),(0x50379,4,49),(5875,5,5),(10634,5,6),(10404,5,7),(11721,5,8),(10951,5,9),(10968,5,10),(11221,5,11),(10715,5,12),(4963,6,6),(11154,6,7),(10640,6,8),(11001,6,9),(11559,6,10),(12274,6,11),(11449,6,12),(5861,7,7),(10387,7,8),(11349,7,9),(11200,7,10),(11257,7,11),(11209,7,12),(0x678091,7,35),(5852,8,8),(10941,8,9),(10951,8,10),(11221,8,11),(10699,8,12),(6157,9,9),(10410,9,10),(12057,9,11),(10688,9,12),(5692,10,10),(10000,10,11),(11146,10,12),(5331,11,11),(10575,11,12),(0x3b853a,11,34),(5839,12,12),(75770,13,52),(95749,13,56),(53159,17,25),(0x2229a,17,46),(0x2d6ab,24,35),(86991,24,52),(26800,24,54),(0xf97cc,24,56),(0xc1a1d,25,35),(0x6baf8,25,44),(0x9535a,25,49),(53891,25,56),(417,26,39),(98992,26,48),(59865,26,50),(83816,29,46),(49276,29,52),(82897,30,35),(0x222cc,32,34),(0x2c3e2,32,53),(0x11f522,33,34),(0x205b8,33,44),(53710,33,47),(0x3d8a4,33,48),(0x5da3e,33,50),(0x57592,34,35),(0x8bf51,34,45),(0x51b7e,34,46),(0x6008a,34,48),(0xecaef,34,54),(0x40933b,34,56),(0x3086cd,35,35),(0x1b70d0,35,44),(0x11f5b7,35,45),(0x2063ae,35,48),(0x9e79b,35,53),(0x1382d4,35,56),(0x15191d,36,44),(0x98347,44,45),(0xf22b3,44,46),(0x5e7d7,44,56),(37386,46,48),(0x1cd10,46,49),(0x1d84b0,47,52),(0x16c565,47,54),(0x23f5e,48,53),(0x4cac4,48,54),(0x1363f6,48,56),(0x5b716,52,53),(0xd0823,53,56),(0x6a2c6,54,54),(0x958d9,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(534,![24,-27,-33,-7,16,3,-5,-13,3,-40,22,-23,13]),(244,![16,1,35,-40,4,-2,-12,-14,-2,0,-1,0,19]),(321,![2,6,-8,-26,-16,0,40,7,0,5,-13,-36,-9]),(644,![5,16,19,-22,-4,-4,4,-7,-4,7,-26,30,40]),(23451,![0,1,4,-2,-2,0,-1,1,0,2,0,1,-4]),(27414,![2,4,4,2,4,-2,-2,-3,-2,-4,4,1,0]),(361,![18,40,40,20,39,-16,-21,-30,-16,-38,36,5,-2]),(0x18ef8,![1,1,0,-3,1,-1,4,-2,-1,0,0,-2,-1]),(426,![10,2,7,24,-33,-40,21,36,-40,-2,12,-15,22])]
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
theorem conclusion : AffineWireTree.Solves t9585 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9585

namespace W113Vega13.C00.N9591
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9591
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9591.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xcf573d5,0x1001010111200,[.raw 2 0x1f7757f 6 0x13902013402]⟩,⟨2,0x268e8a3,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x13b02012f020304]⟩,⟨2,0xa0d3b96,0x110101020001,[.raw 2 0x35ddffd 10 0x1380224040139020104]⟩,⟨2,0x369dda,0x110101010002,[.raw 2 0x35dddff 10 0x1380224040133020104]⟩,⟨2,0x6f2bf7f,0x11021000011,[.raw 2 0x3d7dff5 10 0x1350201390224020b06]⟩,⟨2,0x6677332,0x21011000011,[.raw 2 0x3f75ff5 10 0x1350201300222020206]⟩,⟨2,0x17c127c,0x110101020011,[.raw 2 0x35ddff5 8 0x137022404013902]⟩,⟨2,0x33d63d5,0x110101001112,[.raw 2 0x35ddf57 8 0x134020304013b02]⟩,⟨2,0xb5d969,0x110121001110,[.raw 2 0x35ddf57 8 0x12f020304013b02]⟩,⟨2,0x2fb24b9,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013202]⟩,⟨2,0x32cc851,0x1010010201111,[.raw 2 0x1df7f55 12 0x12c02240223020208013602]⟩,⟨2,0x460a51,0x1012010001111,[.raw 2 0x1df7f55 8 0x12c020204013602]⟩,⟨2,0x1e63c3d,0x1100120111100,[.raw 2 0x17df55f 10 0x1390224020b06013502]⟩,⟨2,0x2f826ca,0x1001102111000,[.raw 2 0x1f5f57f 8 0x132020304012e02]⟩,⟨2,0xed6c1e,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020132020304]⟩,⟨2,0x2f54b2c,0x110010201111,[.raw 2 0x35f7f55 10 0x12e0222020306013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9591.length) := [(68361,0,0),(0x21768,0,1),(0x216c3,0,2),(0x21520,0,3),(0x21747,0,4),(0x213af,0,5),(0x213d5,0,6),(0x213be,0,7),(0x213da,0,8),(0x2150d,0,9),(0x21241,0,10),(0x21618,0,11),(0x21640,0,12),(0xbf70231c,0,35),(0xab4d1b4,0,44),(68368,1,1),(0x2176d,1,2),(0x218bb,1,3),(0x21921,1,4),(0x2133b,1,5),(0x2124e,1,6),(0x2120e,1,7),(0x2133b,1,8),(0x21227,1,9),(0x21483,1,10),(0x2158e,1,11),(0xb1bc4bee,1,12),(0x1877df6c,1,16),(0x48114bf9,1,50),(0x3ab73d53,1,59),(68501,2,2),(0x21644,2,3),(0x21858,2,4),(0x2136d,2,5),(0x21361,2,6),(0x21303,2,7),(0x2134f,2,8),(0x21472,2,9),(0x2128e,2,10),(0x2160f,2,11),(0x21655,2,12),(0x96eed2e1,2,36),(0x2756fded,2,58),(67830,3,3),(0x215db,3,4),(0x213fe,3,5),(0x2153c,3,6),(0x21519,3,7),(0x213f5,3,8),(0x21802,3,9),(0x21044,3,10),(0x21661,3,11),(0x21657,3,12),(0x4e16408f,3,16),(0x29976406,3,47),(0x2b4e24c0,3,48),(68830,4,4),(0x212ee,4,5),(0x21312,4,6),(0x2127b,4,7),(0x212fc,4,8),(0x2152f,4,9),(0x210b0,4,10),(0x2171f,4,11),(0x21741,4,12),(68252,5,5),(0x21567,5,6),(0x2157c,5,7),(0x2155e,5,8),(0x214b1,5,9),(0x215fb,5,10),(0x213ef,5,11),(0x213bd,5,12),(68202,6,6),(0x2153e,6,7),(0x2153a,6,8),(0x2139a,6,9),(0x216db,6,10),(0x21392,6,11),(0x213a4,6,12),(68277,7,7),(0x2157a,7,8),(0x21393,7,9),(0x2177d,7,10),(0x21356,7,11),(0x21346,7,12),(68252,8,8),(0x214d7,8,9),(0x215ba,8,10),(0x213d2,8,11),(0x213ed,8,12),(67773,9,9),(0x2181d,9,10),(0x213d2,9,11),(0x213c3,9,12),(68049,10,10),(0x213ff,10,11),(0x21411,10,12),(68250,11,11),(0x2157c,11,12),(0x30155b59,11,57),(68280,12,12),(0x887087f0,12,34),(0x33406cb2,12,35),(0x13bc753f,12,58),(0x1ab46a9,16,16),(0x11501d91,16,34),(0x26bbfa4e,16,36),(0x641457b,16,51),(0x12e57bb,18,35),(0x328068f,18,48),(0x2710db7,19,56),(0xd042972,21,35),(0xb950c36,23,44),(0x3dc4955,25,35),(0x286b7e7,25,44),(0x554702f,25,50),(0x212cc7f5,32,36),(0x47c3559,32,44),(0x44d28d89,33,35),(0xd6925b7,33,44),(0x6df7c6,33,48),(0x2516bf75,34,34),(0x11c1f50ad,34,36),(0x9af3f797,34,46),(0x6b0ce9d3,34,58),(0x3193b3c5,35,43),(0x1473a84,35,48),(0x47fa2f3a,35,50),(0xae5c2af,35,51),(0x43db2813,35,52),(0x6eef2c1f,35,56),(0xf6d50e7,36,44),(0x665140c6,36,48),(0x21ff12a4,36,55),(0x7e8ffa50,36,56),(0x6b6f7c,36,57),(0x8e0234,39,46),(0xfe0b74,39,53),(0x66414eac,44,46),(0x2295d201,44,48),(0x16ed028,44,51),(0x2c4fa279,44,52),(0x1016e09f,44,53),(0x13439550,44,56),(0x5813326b,44,59),(0x58171f2,46,49),(0x65f5d585,46,52),(0x1e3808c9,47,51),(0x52167a7e,47,52),(0x1a4ad81b,48,48),(0x17f9403a,48,51),(0x58ec6d93,48,52),(0x1101230a,48,56),(0x1c693edc,50,50),(0xae595b1,50,58),(0x13c5d7a6,52,59),(0x1547298a,54,56),(0x24525e6b,55,58),(0x404924d,56,56),(0x1611f043,56,58),(0x49045150,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xc6969,![22,30,28,17,40,-14,-15,-19,-14,-3,-24,16,18]),(0xca7b6,![9,-26,0,40,11,-2,-14,-15,-2,-38,36,-9,-9]),(0x195bf5c,![4,-2,-3,-3,2,0,1,-3,0,1,0,-4,1])]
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
theorem conclusion : AffineWireTree.Solves t9591 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9591

namespace W113Vega13.C00.N9592
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9592
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9592.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2a9907da2d586a0,0x1001010111200,[.raw 2 0x1f7757f 6 0x13902013402]⟩,⟨2,0x25adbcc76ed851c,0x110101020001,[.raw 2 0x35ddffd 10 0x1380224040139020104]⟩,⟨2,0xde9c2a61c38816c,0x110101010002,[.raw 2 0x35dddff 10 0x1380224040133020104]⟩,⟨2,0x3f2d73023506d08,0x110101000211,[.raw 2 0x35ddff5 6 0x13402013902]⟩,⟨2,0x53c185efd1dfc12,0x1001010112001,[.raw 2 0x1f775fd 6 0x12d02013b02]⟩,⟨2,0x2e518efc8b9ae96,0x1001012110001,[.raw 2 0x1f775fd 31 0xf3a14396e380f356e331e320530142e032601f0240a234c1901dc19013b02]⟩,⟨2,0x375b4657c5adca2,0x1021010110001,[.raw 2 0x1f775fd 14 0x1390138012b022402220a013b02]⟩,⟨2,0xce6c2eddc951be8,0x1000120111100,[.raw 2 0x1fdf55f 15 0x139022404013a01350131012e0209]⟩,⟨2,0x86add06cce00068,0x21011000011,[.raw 2 0x3f75ff5 10 0x1350201300222020206]⟩,⟨2,0x437d1565bb80832,0x110101002110,[.raw 2 0x35ddfd7 6 0x13b02012d02]⟩,⟨2,0x403bc8c4ccf80cc,0x11021000011,[.raw 2 0x3d7dff5 10 0x1350201390224020b06]⟩,⟨2,0x37cfc5755f99a42,0x111021000011,[.raw 2 0x357dff5 15 0x13a01350131012e02090139022404]⟩,⟨2,0x8a44a0f1cb159d8,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013202]⟩,⟨2,0x463e36b39a9b1a0,0x120100111100,[.raw 2 0x37df55f 14 0x13b01390138022402220a012b02]⟩,⟨2,0x2e2507c0d850e80,0x110010201111,[.raw 2 0x35f7f55 10 0x12e0222020306013202]⟩,⟨2,0x19dae3f28d6f894,0x1012010001111,[.raw 2 0x1df7f55 8 0x12c020204013602]⟩,⟨2,0x1c84aeb8e6aa2be,0x1010010201111,[.raw 2 0x1df7f55 12 0x12c02240223020208013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9592.length) := [(0x31227049e7b5190,1,19),(0x2512042aa3d8323c,12,19),(0x2796537ce123acac,12,25),(0x10c13c6dbea4cb8c,12,26),(0x1b80dd1a092c4c18,13,35),(0x21d7c4d1595ff6de,13,52),(0x192e87eecab3d584,14,35),(0x10196e05dbc39902,14,58),(0x1816e3ca0a193e8a,14,59),(0xd3fc0c5942887c0,15,34),(0x622bb615db70dc64,15,36),(0xfdc797a954a0004,15,44),(0x1d90f01b4404580a,15,51),(0x118f4ca73afc2dca,15,58),(0xb464eee6566618,15,59),(0x182fdcfa3faf8ad0,16,35),(0x1df1dc4b22b5672,16,58),(0xf1dd0c5def55d4c,18,35),(0x605fc805f3073ec,18,48),(0x16816ef7508cda7c,18,56),(0x6f6ba25af19256c,19,35),(0x131a655893f9be28,21,35),(0x196632d39969183c,22,36),(0x182de911f02f0ae0,24,36),(0x1f712ea2462d242,24,51),(0x11b46675f6d5b89c,25,34),(0xdbc7a223b97fd8c,25,52),(0xd5065e62742a664,25,56),(0x8e087b421a81b10,26,26),(0x2d7d3768b49460c0,26,34),(0x2ad8e70ce77b0c80,26,58),(0x18f4cecb57e689e,27,58),(0x489854a0991224dc,29,36),(0x1007f7c0468c0f80,31,34),(0x112569db8110cbb8,32,34),(0xba36ebe3a53684c,32,35),(0x53a742d3b486e94c,32,36),(0x5c521702eccb3fe,32,44),(0x2ff539fe48a5afa,32,58),(0x2130c5d7dd68afa2,32,59),(0x179a70cfaa4bb9a4,33,34),(0x39bd18af1b17d84,33,36),(0xdc50dab621caf00,33,48),(0x58e142efaa5ca0a,34,38),(0x201b611d3effceac,34,46),(0x3480786e3fcad548,35,35),(0x2c6ab4e473fc80e8,35,46),(0x2ed20f6ebc6aa32,36,48),(0x3150d31d2f00d8bc,36,56),(0xe6e8076798e642,38,59),(0x1534e22c9a3c4fe,39,53),(0x44f335f176f1c9,40,44),(0x9f58ebf342887457,44,46),(0x3d276868604c1c5c,44,48),(0x58fc3b63afb1890d,44,51),(0x33f9835a970f5472,44,53),(0x1bb8f4210203615a,46,51),(0x7f8b49e26be35182,46,52),(0xa6563ce396384a6,46,58),(0x68daa0fe9a49d5d1,46,59),(0x5af9ef4448b2de9d,47,51),(0xcde4d07bc53065,47,59),(0x366b94f984ad0c0,48,48),(0x16f2da0285f892ef,50,50),(0x207a45cc8547235e,51,51),(0x2c54d0c05b265b34,51,53),(0x49a870e78b09f2fb,51,56),(0x14468df48d9e1ec4,53,53),(0x3344c4c54dd39290,53,54),(0x157f5e0c1bda34db,54,54),(0x3c92436f94ae8330,56,58),(0x51625d133d8e948,57,58),(0x420007a701646e3b,57,59),(0x1ed6ee213aa9e31f,58,59),(0x2deea7b049afaafb,59,59)]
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
theorem conclusion : AffineWireTree.Solves t9592 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9592

namespace W113Vega13.C00.N9595
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9595
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9595.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xd708ab9,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0xcc67e8d,0x110101020001,[.raw 2 0x35ddffd 10 0x1380224040139020104]⟩,⟨2,0x64b112f,0x11021000011,[.raw 2 0x3d7dff5 10 0x1350201390224020b06]⟩,⟨2,0x533a083,0x21011000011,[.raw 2 0x3f75ff5 23 0x135020a3c053a053805330f301e220421021104101413]⟩,⟨2,0xb80298,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x5019fb,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1390224040136012e012c06]⟩,⟨2,0x2edccac,0x1100120111100,[.raw 2 0x17df55f 10 0x1390224020b06013502]⟩,⟨2,0x30100e,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013202]⟩,⟨2,0x1d0804f,0x1001102111000,[.raw 2 0x1f5f57f 8 0x132020304012e02]⟩,⟨2,0x24b4c07,0x1010010201111,[.raw 2 0x1df7f55 27 0xa3a05330530052e0a2c14241e23041a02160210020f1917013602]⟩,⟨2,0x679e180,0x1010210001111,[.raw 2 0x1df7f55 23 0x53c053a05330f2c1e24042102180210020e1413013602]⟩,⟨2,0x1fc455f,0x1012010001111,[.raw 2 0x1df7f55 8 0x12c020204013602]⟩,⟨2,0x143ba31,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x1f74a73,0x102101110000,[.raw 2 0x37dd5ff 8 0x13602012c020204]⟩,⟨2,0x1f21de4,0x1020110101110,[.raw 2 0x1fd7757 17 0x53a052c02200219021804100a0d013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9595.length) := [(0x3f8d2,0,0),(0x7eb6b,0,1),(0x7eccc,0,2),(0x7f354,0,3),(0x7f1b8,0,4),(0x7eddf,0,5),(0x7ed9a,0,6),(0x7f097,0,7),(0x7ea27,0,8),(0x7ea70,0,9),(0x7ebe7,0,10),(0x7f23c,0,11),(0x7f0c4,0,12),(0x3f8c4,1,1),(0x7f171,1,2),(0x7ec5e,1,3),(0x7eaad,1,4),(0x7ee61,1,5),(0x7ecc6,1,6),(0x7eff8,1,7),(0x7f151,1,8),(0x7ef42,1,9),(0x7ec72,1,10),(0x7ed41,1,11),(0x1de920d63,1,12),(0x6c29700b,1,34),(0xd456d8f,1,60),(0x3f9b2,2,2),(0x7ebb5,2,3),(0x7ead6,2,4),(0x7ecef,2,5),(0x7ebac,2,6),(0x7f047,2,7),(0x7f166,2,8),(0x7ecbb,2,9),(0x7ed67,2,10),(0x7eda4,2,11),(0x7ed44,2,12),(0x6baeb4dc,2,36),(0x3f61f,3,3),(0x7f248,3,4),(0x7ec8b,3,5),(0x7eb40,3,6),(0x7eacc,3,7),(0x7eb78,3,8),(0x7eaf5,3,9),(0x7f1cc,3,10),(0x7f0fb,3,11),(0x7eedd,3,12),(0x32aebee3,3,16),(0xd656ef63,3,35),(0x2536d5a7,3,44),(0x9b10c1cc,3,48),(0x951f2a6e,3,60),(0x3f9fc,4,4),(0x7eebe,4,5),(0x7ecb8,4,6),(0x7eefb,4,7),(0x7e92e,4,8),(0x7edb8,4,9),(0x7eaab,4,10),(0x7f030,4,11),(0x7f236,4,12),(0x3f6ef,5,5),(0x7ef7a,5,6),(0x7ec8e,5,7),(0x7ed9c,5,8),(0x7f00c,5,9),(0x7ed9a,5,10),(0x7ec6f,5,11),(0x7ee63,5,12),(0x3f80d,6,6),(0x7ebe1,6,7),(0x7ed1d,6,8),(0x7ef01,6,9),(0x7f0b3,6,10),(0x7eb46,6,11),(0x7ed96,6,12),(0x3f677,7,7),(0x7ee1e,7,8),(0x7eb97,7,9),(0x7ef74,7,10),(0x7eea9,7,11),(0x7ee9b,7,12),(0x3f9b6,8,8),(0x7ee51,8,9),(0x7efdf,8,10),(0x7ed54,8,11),(0x7e9ff,8,12),(0x3fa36,9,9),(0x7ecbc,9,10),(0x7e887,9,11),(0x7eea4,9,12),(0x3f7db,10,10),(0x7efdf,10,11),(0x7ea8f,10,12),(0x3fa32,11,11),(0x7ecf2,11,12),(0x388d47b3,11,46),(0x305da0a,11,47),(0x273f47e3,11,57),(0x6c99ee66,11,60),(0x3f977,12,12),(0xe55c3a,12,25),(0x15ec2e2,16,25),(0x1b191a95,16,36),(0x19d96a0,19,60),(0x9b7592f,25,35),(0xc3dc181,25,44),(0x33f1b73,25,51),(0x6f763c4,25,52),(0x4064c9e,25,58),(0x9876a87,26,44),(0x591b562,31,48),(0x91fb713,32,35),(0x12a213aa,32,36),(0x16a5b231,33,36),(0x1706f65a9,34,36),(0x7991827e,34,46),(0xaed11e1,35,35),(0xaa3ceeae,35,36),(0xce6bfade,35,45),(0x5f288dc,35,46),(0x59b09876,35,48),(0x2368f631,35,51),(0x49ff12dc,35,53),(0x126788ff,35,56),(0x97d7a0f7,35,57),(0x299ec74c,35,58),(0xbcf7840c,36,44),(0x102f6918e,36,48),(0x6c10d05f,36,51),(0x775984a3,36,57),(0x1f12178c,36,58),(0x2db32589,36,60),(0xdc4112,39,53),(0x704c9f,39,54),(0x143678a,39,60),(0xa08938c,44,44),(0x388b1f2e,44,45),(0x9fea59f3,44,46),(0x34da36ab,44,48),(0x546bf558,44,51),(0xc5faa65,44,57),(0xa43646e,46,48),(0x99c1327f,46,52),(0xa243488,47,51),(0x2226a4dc,48,51),(0x4780806d,48,52),(0x304d92e4,48,56),(0x14c5aaff,48,58),(0x10a9bfa7,51,59),(0x3361a1e9,51,60),(0x124cdb9e,52,53),(0x596b7329,52,60),(0x4cdb30d7,53,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x81e6c,![17,24,17,-4,40,-11,-9,-20,-12,-12,-9,-2,25]),(0x52160,![29,5,-7,-36,23,-2,-40,-38,-2,-12,38,6,-9]),(0xc143a,![10,40,18,-27,8,-3,-1,5,-2,8,-30,-1,14]),(0x1cb13,![14,-4,-35,-13,12,-12,40,-18,-12,29,-6,-2,-10]),(0x93624,![4,-18,-40,-33,-21,11,-11,-14,13,14,39,6,-34]),(46185,![32,-20,-26,-3,13,-6,40,-5,-35,-19,7,6,14]),(0xa23c0,![20,12,3,-40,7,-12,10,-17,-10,-10,13,-2,11]),(6879,![36,-9,4,29,40,-8,-32,8,-22,-33,-9,34,23]),(0x819ca,![9,-10,-40,4,4,0,3,-19,3,6,24,27,-34]),(0x9bcf3,![2,-14,-31,3,31,10,13,-15,-28,40,-22,-24,24])]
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
theorem conclusion : AffineWireTree.Solves t9595 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9595

namespace W113Vega13.C00.N9596
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9596
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9596.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x212de,0x110101020001,[.raw 2 0x35ddffd 12 0x138022404013c013b013906]⟩,⟨2,0x1aeb6,0x110101020011,[.raw 2 0x35ddff5 8 0x137022404013902]⟩,⟨2,0x1e247,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x23b27,0x11021000011,[.raw 2 0x3d7dff5 10 0x1350201390224020b06]⟩,⟨2,36695,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,96993,0x21011000011,[.raw 2 0x3f75ff5 10 0x1350201300222020206]⟩,⟨2,0x21c08,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1390224040136012e012c06]⟩,⟨2,67412,0x110012000111,[.raw 2 0x35f7fd5 10 0x12e02013c0139013206]⟩,⟨2,5332,0x110012001111,[.raw 2 0x35f7f55 10 0x13c0139012e06013202]⟩,⟨2,37528,0x1010010201111,[.raw 2 0x1df7f55 27 0xa3a05330530052e0a2c14241e23041a02160210020f1917013602]⟩,⟨2,31026,0x1012010001111,[.raw 2 0x1df7f55 8 0x12c020204013602]⟩,⟨2,52712,0x1010210001111,[.raw 2 0x1df7f55 10 0x12c0224020206013602]⟩,⟨2,15600,0x1120100111100,[.raw 2 0x17df55f 10 0x1300222020206013502]⟩,⟨2,2612,0x102101110000,[.raw 2 0x37dd5ff 8 0x13602012c020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9596.length) := [(10947,0,0),(22270,0,1),(21357,0,2),(22156,0,3),(22044,0,4),(22074,0,5),(21320,0,6),(21416,0,7),(22110,0,8),(22268,0,9),(21405,0,10),(21427,0,11),(21463,0,12),(10910,1,1),(22131,1,2),(21704,1,3),(22470,1,4),(21200,1,5),(22064,1,6),(21864,1,7),(21172,1,8),(21202,1,9),(21995,1,10),(22241,1,11),(22491,1,12),(0x5f60f,1,50),(11605,2,2),(21751,2,3),(21439,2,4),(21879,2,5),(22221,2,6),(21943,2,7),(21825,2,8),(20925,2,9),(21740,2,10),(22244,2,11),(22142,2,12),(10768,3,3),(22196,3,4),(21429,3,5),(22112,3,6),(21778,3,7),(21419,3,8),(21676,3,9),(21899,3,10),(21979,3,11),(22233,3,12),(11215,4,4),(21927,4,5),(21412,4,6),(21226,4,7),(21943,4,8),(22188,4,9),(21327,4,10),(21547,4,11),(21757,4,12),(10616,5,5),(22290,5,6),(22154,5,7),(21237,5,8),(21438,5,9),(22325,5,10),(22170,5,11),(22347,5,12),(10729,6,6),(21802,6,7),(22316,6,8),(21724,6,9),(21627,6,10),(21711,6,11),(21325,6,12),(10920,7,7),(22178,7,8),(21954,7,9),(21681,7,10),(21621,7,11),(21489,7,12),(10613,8,8),(21452,8,9),(22349,8,10),(22204,8,11),(22319,8,12),(11061,9,9),(22171,9,10),(21777,9,11),(21857,9,12),(10745,10,10),(21516,10,11),(21294,10,12),(0xbb164,11,11),(21548,11,12),(0xa614a,11,44),(0x1296fe,11,59),(10718,12,12),(0x11b9df,12,55),(0x2fe4da,12,59),(22569,14,60),(50831,15,60),(30168,16,32),(0x34bee,16,34),(0x6deb1,16,46),(0x1a86c,16,51),(0x5bbcc,16,57),(0x660ce,16,60),(0x1a9dc,17,36),(0x8c53e,18,35),(0x1a5f3,21,35),(0x74852,25,35),(0x20372,25,44),(2143,25,56),(0x290cf,25,58),(0x356cd,26,44),(0x2bf00,26,48),(0x55446,32,35),(0x2bc9a,32,36),(0x71bf2,33,35),(0xd811c,33,36),(0xa45ac4,34,36),(0x1456f1,34,46),(0xea9fb,34,48),(15892,35,40),(0x157e47,35,44),(0x219eca,35,45),(0xe7254,35,46),(0x228ae,35,48),(0xfd5ee,35,55),(38698,35,56),(0x59265,35,60),(0x2b0622,36,44),(0x37f7f0,36,48),(0x23d813,36,57),(0x117412,36,58),(0x40d6c,36,59),(4279,39,54),(7431,39,58),(9852,39,60),(0x589da,43,60),(0x7e77f,44,45),(0x1ea548,44,46),(0x2c5df,44,48),(0xcbc69,44,51),(0xe6c47,44,60),(0x1f05d,46,51),(0x1d9a04,46,52),(0x6da82,46,58),(0x27e37,47,58),(0x8f3a5,48,48),(0xc2dd6,48,51),(0x5802b,48,56),(0xb4e16,48,58),(0x18d120,48,60),(26666,50,53),(4046,50,58),(0xa6749,50,60),(0x4aa63,51,59),(0x88591,53,58),(0x52e97,53,60),(20433,54,54),(0x21dde,54,58),(0x12812a,56,60),(0x48162,58,60),(0x1065bf,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(775,![14,36,16,13,40,-8,-7,-22,-8,-12,-19,5,18]),(528,![2,-14,2,22,15,2,-40,20,2,-24,14,10,-18]),(75082,![1,-1,0,4,-1,0,1,2,0,1,-4,1,1]),(337,![26,-34,-4,-22,19,-40,27,19,-40,-21,30,23,36]),(541,![17,-6,-40,1,18,-4,-11,-7,-4,24,-1,-11,-5])]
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
theorem conclusion : AffineWireTree.Solves t9596 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9596

namespace W113Vega13.C00.N9597
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9597
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9597.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x3d7f42164779f532140,0x110101020001,[.raw 2 0x35ddffd 10 0x1380224040139020104]⟩,⟨2,0x50f15f54f0571009740,0x110101020011,[.raw 2 0x35ddff5 8 0x137022404013902]⟩,⟨2,0x1873e207faa3d099780,0x110121000011,[.raw 2 0x35ddff5 12 0x136012e012c022408013902]⟩,⟨2,0x2159c0d4c4606760280,0x110101010002,[.raw 2 0x35dddff 10 0x1380224040133020104]⟩,⟨2,0x14d1e5645c80cff7a40,0x21011000011,[.raw 2 0x3f75ff5 10 0x1350201300222020206]⟩,⟨2,0x2d1abc7e15dad244500,0x11021000011,[.raw 2 0x3d7dff5 10 0x1350201390224020b06]⟩,⟨2,0x83c13fc5025c3a48000,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1390224040136012e012c06]⟩,⟨2,0x188dabb75873cb9a40,0x1120100111100,[.raw 2 0x17df55f 10 0x1300222020206013502]⟩,⟨2,0x2c0921e6bbc7553a780,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x29a98b39674c8987e40,0x110101002001,[.raw 2 0x35ddffd 8 0x13b020139020104]⟩,⟨2,0x25beb2dce84383985c0,0x121001010001,[.raw 2 0x377ddfd 17 0x13802053a052c02200219021804100a0d]⟩,⟨2,0x366251e81121ca5c000,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020132020304]⟩,⟨2,0xa07f350705983ac40,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013202]⟩,⟨2,0x2470a1ef870faedd240,0x1012010001111,[.raw 2 0x1df7f55 8 0x12c020204013602]⟩,⟨2,0x6e4b0850ce09d63200,0x1010010201111,[.raw 2 0x1df7f55 29 0x53b233a0f330a300a2e1e2c1e2450230c1a02190810080f4119013602]⟩,⟨2,0x9caafa6beafc1a8f40,0x1020110101110,[.raw 2 0x1fd7757 17 0x53a052c02200219021804100a0d013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9597.length) := [(0x789b84e8644d2de0000,1,14),(0xabb9725b9a128290080,1,19),(0x344ee4c4eb229508280,1,25),(0x27c90ad0acb470abc00,11,14),(0x8402c95e059105b8c00,11,26),(0x93f6f30930725089100,12,33),(0x6cc7ce8f5637b2f0780,13,35),(0x883d06ce25e099ec178,13,59),(0x20018938ab0eeaf0000,14,14),(0x1749f422cf9b22b31a00,14,35),(0x3d248dbe2c4c087940,14,39),(0xcd128f9eb4468962740,14,46),(0x12096bc8c00b1580680,15,16),(0x13b85352de46e5a89900,15,36),(0x2352a6c7b1a9a8ac00,16,16),(0x3d25861ed7238576500,16,32),(0x2c3e58ae4880a716a80,16,36),(0x61877f2a1cfcb422780,16,44),(0x75a39ccb93a145b6c0,16,46),(0x2cfde70a6f7a341dd00,16,57),(0x2469d7afce03db0f600,16,58),(0x274e079ce37a67b5b24,16,59),(0x6ad24cf7aea17835080,18,35),(0x8cd0f66d34f67f93f00,19,35),(0xe364325131ccdea5840,19,48),(0x578cce481ba2abc3f00,19,55),(0xb8b23670eff7eb7c08e,21,59),(0x1f64db2f56b4af6bf500,22,35),(0x6e163478b03ee25800,24,24),(0x27a43dd09e2cc6d4600,25,34),(0x12ac15593270e86e4200,25,35),(0x5dfdf02a9ee52d71e80,25,44),(0xfd9ebc3806642db0a80,26,35),(0x5fe4755c9045d1842c0,26,48),(0x80f3d6ca43cf2af0480,29,36),(0x7793e069afbf228d180,29,58),(0xc635150dbd7cd22b900,31,35),(0x2313e732d63ac0bd3400,32,36),(0x1013c4eea0013de99106,32,59),(0x152cd38f8a86fb8f9b00,33,35),(0xa9a1824bd958049d2c0,33,48),(0x249dd1d0b2b1d16a5000,34,36),(0x15de2c2d1b501dc67340,34,46),(0x190080e9ede4f01d4880,34,47),(0xdba61fad6cd463bf100,34,48),(0x2edce8daf852dab2f80,35,41),(0x23b63dd799522b2ed1f4,35,59),(0x45788d72eceefe0800,36,41),(0xfc1a05e2eb16a672680,36,44),(0x1ec14d8fe3977b35580,36,48),(0xb3726fcb890b90ad2a,38,59),(0x2ced3b1c7ed8f87c0,39,39),(0xb3aa85e3208ebc1440,39,47),(0x1c0cbb504c2837ebc0,39,58),(0x21bcbdae8da35ff056,39,59),(0x1278484f0cf9e51796,40,59),(0x22ae92a04793ff007ec0,44,46),(0x779fdac2d5ba90c1680,44,48),(0x1f919f136c7a42623946,44,59),(0xb2f7f925e4b63079fa0,45,48),(0x1a12a20c4b22ab3a6e40,46,52),(0x18267f54ac35e644eb40,47,58),(0x58124cc7630c9df2a40,48,48),(0xd13ab4d63f72ae72cc0,48,58),(0x11caaf94c7777975417,48,59),(0x9800a014dda338338e0,50,50),(0x65bb869452293b56e80,50,53),(0x564e6812f3a7440c680,50,58),(0xbfd3c71abad08696460,51,57),(0xec669dc309074722fe0,53,58),(0x1939c6f1f2d1bb43f4d7,53,59),(0x12fd82395b46a1c7a1a0,54,54),(0x334dca3349efafaf5c0,54,56),(0xeeaf6f11870287f1fba,56,59),(0x2b0f6b0463c134f0ac0,57,57),(0x16bc5587bca55863a0,58,58)]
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
theorem conclusion : AffineWireTree.Solves t9597 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9597

namespace W113Vega13.C00.N9598
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9598
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9598.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x18a28990fb3cd80eda,0x110101000012,[.raw 2 0x35ddff7 19 0x1390205380a330221021a02190218020f0f0f]⟩,⟨2,0x2ccc1a622e7dae2ce,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x2d7370d8f93d3c8f9e,0x110201000011,[.raw 2 0x35fdff5 22 0x13902012a01290128012701261421141a461801af11]⟩,⟨2,0x1b21b8c8e76c46a3a4,0x21011000011,[.raw 2 0x3f75ff5 10 0x1350201300222020206]⟩,⟨2,0x74e729a090330445e,0x110101010002,[.raw 2 0x35dddff 10 0x1380224040133020104]⟩,⟨2,0xbf147ff1f402d2e3e,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x524a269228fd11e76,0x1001010111102,[.raw 2 0x1f7755f 19 0x5380a330221021a02190218020f0f0f013902]⟩,⟨2,0x109350b897772a9778,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020132020304]⟩,⟨2,0xabe8df370de9cdc26,0x1120100111100,[.raw 2 0x17df55f 10 0x1300222020206013502]⟩,⟨2,0x76d52584c0fbf2dfe,0x1012010001111,[.raw 2 0x1df7f55 8 0x12c020204013602]⟩,⟨2,0x149995d9de5c39750,0x101101210000,[.raw 2 0x375ddff 12 0x13602012c02240223020208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9598.length) := [(0x6b93848a0d850e3cb0,1,1),(0x254388b4ca009b22cc,1,14),(0x475bedd116bbf2dc6,1,39),(0xf42b54b6e912816baa,1,55),(0x671f21144da36696d8,11,26),(0x8187f21d67781f8d0,13,44),(0x8f5982000f0912340,14,14),(0x508db748b4c49a5e8,14,17),(0x240cdbc11e28ae9b0,14,33),(0x1dc8dbf7214ae1bb42,14,55),(0x70f3d77a1304f45a4,15,16),(0x58dd96eda2cafe55c,15,24),(0xd4a7ba2a9465c9f76,15,48),(0xd071169bf9e274778,16,24),(0x6b4ca63ef0e063990,16,32),(0x267e8e6b74766596e8,16,35),(0x58a805bf122af68a2c,16,36),(0x6e16223a2a0d9aad7c,16,46),(0x363f24801a936d2ae6,16,48),(0x8730cbfb3a43a31bc,17,25),(0x22e46cecd22e7132,17,39),(0x6de47f7f231c94c1a,17,48),(0x1b41f59f2e4980852c,18,35),(0x317a97d912491fc61a,18,48),(0x3c30c49168639f4438,19,35),(0x18c77cbcddd5fa3e2c,19,48),(0x15fdc30af4e836e6ec,19,57),(0x33338f3fa01590cd2,21,57),(0x858995ccf13a119ef8,22,35),(0x599b140831da5a27c,22,47),(0x36248a16799affeba0,22,48),(0x37ca071546721e3d3c,23,35),(0x240dcdad6a66f0b63a,23,57),(0xe577dfbe581439014,24,24),(0x269fc9839e5b82962,24,39),(0x2cd0b4322be0347f70,24,47),(0x283888c9994d03d556,24,53),(0x3c248fb23e2e665cf6,24,56),(0x6b4ca63ef0e063990,25,33),(0x17cb83e15f389498fc,25,44),(0x1ba09fcf8454e7b05e,25,56),(0x23d1d68e360ecb3678,25,57),(0x111320c93dd684b12f0,26,35),(0x6ab6c936eb895206,26,39),(0x37711045f39ffc6ebc,26,48),(0x112d3a2fb141fce06e,27,47),(0x2e00541153adf225c6,29,46),(0x6ee135ebf1080bf71e,29,57),(0x487375f390f444c29e,31,44),(0x34af0c506be92baecc,31,56),(0x15111f54ca29b9ed70,32,35),(0x23137d8e8f9d92079c,32,47),(0x459f7000dad69490ba,32,48),(0x68f12f1bddac116640,33,35),(0x20488441890e2a7608,33,46),(0x28cccfec1ac5608aba,33,48),(0xcd630e27d64053714,33,57),(0x7c1a66a2d0d41295e,34,40),(0x5035145d07ad01e0cc,34,47),(0x583e80575edbdee682,34,53),(0x44293e36b040811c8,35,42),(0xd3b50d7bcf74ab00,38,51),(0xd0ba4482779b33f8,39,50),(0x14640111ca1de8782,39,51),(0x5a5d0dbfd4c123ba2,39,53),(0x1f520e1cdcfe4da4f,39,54),(0x2d05b0c3cb983a4a3,39,57),(0x16aee272431579343,40,56),(0x5b7e8bdbb6f9ee28,42,57),(0xc8ce78d02d122998a,44,45),(0x257186266422e7aba2,44,53),(0x5f5b4941e5e5bf0ef3,45,56),(0x87d7fbce5bdaa98921,46,52),(0x71ca2717345890bd14,47,51),(0x1471825bd2deda5b23,47,52),(0x43cad53f4bb419c30f,47,56),(0x5fbd668c77410cab34,48,50),(0x2f1cda44effebd953a,51,53),(0x3a200235bf2a2d3955,53,56),(0x477cfc3b8859faf6ad,54,54),(0x140d1e0f985fd7737d,54,56)]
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
theorem conclusion : AffineWireTree.Solves t9598 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9598

namespace W113Vega13.C00.N9601
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9601
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9601.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1e604,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,62471,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,50172,0x1001010101120,[.raw 2 0x1f7775f 8 0x139020137022404]⟩,⟨2,0x3e6a5,0x21011000011,[.raw 2 0x3f75ff5 10 0x1350201300222020206]⟩,⟨2,0x2a856,0x110101010021,[.raw 2 0x35dddfd 8 0x137022404013902]⟩,⟨2,58231,0x110101002110,[.raw 2 0x35ddfd7 6 0x13a02012d02]⟩,⟨2,12783,0x1012010001111,[.raw 2 0x1df7f55 8 0x12c020204013602]⟩,⟨2,39265,0x110012000111,[.raw 2 0x35f7fd5 10 0x12e02013a0132012d06]⟩,⟨2,12924,0x110012001111,[.raw 2 0x35f7f55 10 0x13a012e012d06013202]⟩,⟨2,0x1f3e7,0x1120100111100,[.raw 2 0x17df55f 10 0x1300222020206013502]⟩,⟨2,64546,0x1010010201111,[.raw 2 0x1df7f55 12 0x12c02240223020208013602]⟩,⟨2,15937,0x110010201111,[.raw 2 0x35f7f55 12 0x13a012e012d022208013202]⟩,⟨2,1455,0x110102001110,[.raw 2 0x35dff57 10 0x13a020132012e012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9601.length) := [(395,0,0),(1592,0,1),(1476,0,2),(2756,0,3),(2287,0,4),(2311,0,5),(2111,0,6),(1148,0,7),(1922,0,8),(2118,0,9),(1641,0,10),(1254,0,11),(2225,0,12),(1268,1,1),(2430,1,2),(2384,1,3),(2699,1,4),(1746,1,5),(1635,1,6),(1250,1,7),(1523,1,8),(866,1,9),(1989,1,10),(2620,1,11),(2951,1,12),(0x82a61,1,48),(1804,2,2),(2192,2,3),(1915,2,4),(1436,2,5),(1901,2,6),(1978,2,7),(1473,2,8),(514,2,9),(1755,2,10),(3496,2,11),(2437,2,12),(0x8a0ce7,2,36),(481,3,3),(1257,3,4),(1649,3,5),(1845,3,6),(2326,3,7),(1201,3,8),(2797,3,9),(1581,3,10),(1638,3,11),(2173,3,12),(1794,4,4),(2156,4,5),(2168,4,6),(343,4,7),(1462,4,8),(1058,4,9),(1832,4,10),(0x36f3d5,4,11),(2810,4,12),(854,5,5),(1774,5,6),(2014,5,7),(1960,5,8),(1844,5,9),(1903,5,10),(1943,5,11),(1492,5,12),(929,6,6),(1843,6,7),(2195,6,8),(949,6,9),(2117,6,10),(2364,6,11),(1442,6,12),(1238,7,7),(2246,7,8),(2755,7,9),(1787,7,10),(720,7,11),(1689,7,12),(933,8,8),(2742,8,9),(1673,8,10),(2021,8,11),(802,8,12),(1175,9,9),(2421,9,10),(224,9,11),(1348,9,12),(799,10,10),(1965,10,11),(1710,10,12),(1455,11,11),(2673,11,12),(0x18a728,11,24),(0x5729e,11,48),(0x100f3c,11,53),(0x169e3d,11,55),(1614,12,12),(61229,13,44),(0x319ad,13,51),(0x7cee8,13,52),(0x6067a,14,58),(60852,15,44),(0x859ca,17,35),(90349,18,35),(0x2c0b2,18,48),(4509,19,48),(0x1fa7c,24,35),(0xaaf21,24,36),(0x5a042,24,44),(0x4b4eb,24,52),(84967,25,51),(91727,26,34),(0x66265,26,35),(22348,29,46),(0x3faa0,29,53),(0x8fb6a,32,34),(0x294fc,32,36),(20548,33,34),(0x26f82,33,35),(0x5f07c,33,48),(0x1317aa,34,35),(0x5a6f7c,34,36),(14967,34,44),(0x2b083f,34,45),(0x4d65fd,34,46),(0x77369,34,48),(0xc08e2,34,51),(0x34e3e,34,53),(0x1e3751,34,56),(0x11afce,35,44),(0x2968b8,35,48),(0x105605,35,51),(0x16fd5c,35,57),(0x4181e3,36,48),(0x2116c7,36,55),(0x70b8e,44,44),(0x389be,44,45),(0x1a4883,44,46),(72196,44,53),(0x10f923,45,48),(0x6d22d,46,51),(0x3c701,46,52),(0x161dc4,46,58),(5051,47,51),(0x84632,47,52),(13030,47,58),(0x1d6f2,48,54),(0x61abb,48,56),(37063,50,55),(14150,50,58),(0x9018d,51,53),(0x6b002,51,57),(0x444cf,52,53),(57749,52,57),(87545,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(46368,![0,3,2,0,3,0,0,-2,-3,-2,0,2,4]),(166,![5,33,19,-4,31,-1,-1,-24,-26,-16,-3,24,40]),(809,![21,7,-40,-32,33,5,5,-19,3,17,-1,-3,-19]),(571,![31,-3,13,-18,-3,-7,-7,2,23,-40,16,2,-7]),(609,![35,-6,14,10,30,-4,-5,8,-19,-40,-6,8,17]),(153,![6,-14,-37,27,8,-20,-23,40,11,0,1,7,-39]),(39,![13,-26,-40,-1,30,18,19,-26,-3,11,-10,-35,-1]),(3663,![0,4,-1,-1,2,2,3,-4,-2,1,-3,-1,4]),(411,![40,-21,-28,-39,28,-38,20,26,-11,36,-18,32,-15]),(756,![4,3,29,-23,11,0,15,-17,10,-40,4,34,-9]),(452,![5,3,-4,8,17,13,14,-36,-21,-4,1,-6,40]),(464,![20,-9,11,17,13,-6,-21,18,-17,-37,13,40,9]),(1748,![29,20,-4,-40,12,-4,5,0,-19,17,-8,18,-8])]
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
theorem conclusion : AffineWireTree.Solves t9601 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9601

namespace W113Vega13.C00.N9602
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9602
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9602.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x29555,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,42495,0x1001010101120,[.raw 2 0x1f7775f 8 0x139020137022404]⟩,⟨2,0x1c42f,0x1001010110002,[.raw 2 0x1f775ff 8 0x13a020134020304]⟩,⟨2,0x37f21,0x21011000011,[.raw 2 0x3f75ff5 10 0x1350201300222020206]⟩,⟨2,0x1e70a,0x110101010021,[.raw 2 0x35dddfd 8 0x137022404013902]⟩,⟨2,67378,0x110101210001,[.raw 2 0x35dddfd 25 0x143a05340a310530052e1e2414230620021d021c1915013902]⟩,⟨2,61503,0x1012010001111,[.raw 2 0x1df7f55 8 0x12c020204013602]⟩,⟨2,44162,0x1010010201111,[.raw 2 0x1df7f55 12 0x12c02240223020208013602]⟩,⟨2,34458,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020132020304]⟩,⟨2,34253,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013202]⟩,⟨2,74801,0x1120100111100,[.raw 2 0x17df55f 10 0x1300222020206013502]⟩,⟨2,2055,0x1010210001111,[.raw 2 0x1df7f55 10 0x12c0224020206013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9602.length) := [(11657,0,0),(23310,0,1),(23280,0,2),(23279,0,3),(23245,0,4),(23288,0,5),(23296,0,6),(23317,0,7),(23321,0,8),(23313,0,9),(23341,0,10),(23290,0,11),(23302,0,12),(11649,1,1),(23296,1,2),(23295,1,3),(23257,1,4),(23288,1,5),(23292,1,6),(23327,1,7),(23315,1,8),(23311,1,9),(23369,1,10),(23302,1,11),(23282,1,12),(0x159317,1,52),(11651,2,2),(23363,2,3),(23291,2,4),(23332,2,5),(23299,2,6),(23309,2,7),(23312,2,8),(23317,2,9),(23335,2,10),(23278,2,11),(23326,2,12),(0x1f2021,2,36),(11636,3,3),(23276,3,4),(23269,3,5),(23320,3,6),(23326,3,7),(23340,3,8),(23323,3,9),(23336,3,10),(23297,3,11),(23327,3,12),(11628,4,4),(23338,4,5),(23287,4,6),(23344,4,7),(23322,4,8),(23321,4,9),(23316,4,10),(23301,4,11),(23315,4,12),(0x316698,4,52),(11664,5,5),(23296,5,6),(23309,5,7),(23325,5,8),(23301,5,9),(23266,5,10),(23284,5,11),(23344,5,12),(11651,6,6),(23315,6,7),(23283,6,8),(23300,6,9),(23302,6,10),(23303,6,11),(23278,6,12),(11638,7,7),(23315,7,8),(23307,7,9),(23290,7,10),(23318,7,11),(23331,7,12),(11637,8,8),(23300,8,9),(23274,8,10),(23307,8,11),(23288,8,12),(11647,9,9),(23284,9,10),(23316,9,11),(23304,9,12),(11656,10,10),(23285,10,11),(23295,10,12),(11655,11,11),(23297,11,12),(0x10f606,11,24),(20759,11,33),(0x11fdd5,11,47),(0x1ee9f7,11,48),(0xb0623,11,53),(0x1be278,11,55),(11653,12,12),(0x52d0f,12,48),(0xb6336,14,36),(8453,14,56),(0x2d359,15,44),(1537,16,44),(32173,17,57),(15635,17,58),(62774,18,48),(17612,18,57),(0xa8b78,18,58),(0x41fc5,19,48),(64652,19,55),(0x2f257,19,57),(35269,22,57),(0xb95d8,24,35),(0x149619,24,36),(0x82c26,24,44),(0x1e578,24,56),(0x44007,25,34),(0x6f8e9,26,35),(0x1cd37,26,57),(0x295fe,29,54),(0x59a19,29,58),(0x35655,32,35),(80020,32,56),(0xf86e9,33,48),(0x6e00e,33,58),(0x22a230,34,35),(0x6f2e2f,34,36),(0x78bed,34,45),(0x2eee22,34,46),(0x36716,34,48),(0x7b8bc,34,51),(0x70e16,34,53),(0x1a671c,34,56),(0x1c2f0a,34,58),(0x56fcdd,35,48),(0xb8216,35,51),(0x24ba76,35,57),(0x277f13,35,58),(0x3de07b,36,48),(38790,44,44),(0xe582d,44,46),(0xd53e5,44,48),(0x6e807,44,51),(0x1069e4,44,53),(0x24111,44,56),(0x1405fc,46,51),(0x1dccdd,46,52),(0x9e9a5,47,51),(0x1fa88,47,52),(0xf208a,48,51),(0x55c68,48,52),(0xce99e,49,53),(0x4247f,50,50),(24983,50,58),(0xcc76a,51,57),(0x5b9bd,51,58),(0x1a1697,52,55),(0x492ec,52,58),(0x1f446,53,54),(0x53f4b,54,54),(0x5af20,55,56),(0xc5dc4,55,57),(0x118847,55,58),(0x1dc28,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(586,![23,35,16,12,40,-8,3,-24,-13,-16,-25,3,17]),(72586,![1,-1,-1,4,1,2,-2,0,-3,-1,2,1,-3]),(316,![7,-9,-13,40,11,18,-21,3,-28,-13,16,11,-28]),(34684,![0,2,-1,0,0,-1,-3,2,2,1,-1,4,0])]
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
theorem conclusion : AffineWireTree.Solves t9602 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9602

namespace W113Vega13.C00.N9604
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9604
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9604.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,72619,0x1001210111000,[.raw 2 0x1f7757f 27 0xa3a0a390f38053605350532052d0a2c0220021d06181917013402]⟩,⟨2,56312,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x25ad4,0x110101010002,[.raw 2 0x35dddff 8 0x139020133020104]⟩,⟨2,0x20420,0x1100120111100,[.raw 2 0x17df55f 12 0x13a01390138020208013502]⟩,⟨2,0x1fe8a,0x1001010101112,[.raw 2 0x1f77757 8 0x133020104013902]⟩,⟨2,42428,0x110201000111,[.raw 2 0x35fdfd5 27 0x134020a3a0a390f38053605350532052d0a2c0220021d06181917]⟩,⟨2,96958,0x21011000011,[.raw 2 0x3f75ff5 10 0x1350201300222020206]⟩,⟨2,0x26e83,0x11021000011,[.raw 2 0x3d7dff5 12 0x13502013a01390138020208]⟩,⟨2,56552,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013202]⟩,⟨2,64247,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020132020304]⟩,⟨2,34372,0x1010010201111,[.raw 2 0x1df7f55 14 0x1390138012c022302020a013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9604.length) := [(1149,0,0),(2318,0,1),(2345,0,2),(1680,0,3),(1680,0,4),(2946,0,5),(2447,0,6),(2454,0,7),(2420,0,8),(2645,0,9),(2441,0,10),(2145,0,11),(1852,0,12),(547,1,1),(3279,1,2),(2874,1,3),(1028,1,4),(2866,1,5),(2921,1,6),(2592,1,7),(1528,1,8),(1917,1,9),(3339,1,10),(1963,1,11),(1646,1,12),(874,2,2),(493,2,3),(1801,2,4),(3682,2,5),(3098,2,6),(1921,2,7),(2501,2,8),(3001,2,9),(1846,2,10),(0x9b1d2,2,11),(2129,2,12),(0x76663d,2,35),(0x5ea7b0,2,56),(0xbdd05,2,58),(671,3,3),(2606,3,4),(1905,3,5),(1955,3,6),(2910,3,7),(4072,3,8),(3542,3,9),(1559,3,10),(2839,3,11),(2892,3,12),(0x27024f,3,35),(0x43854,3,48),(0x102177,3,57),(631,4,4),(2216,4,5),(2589,4,6),(3090,4,7),(2901,4,8),(2690,4,9),(2869,4,10),(2437,4,11),(2210,4,12),(0x3a218b,4,52),(1651,5,5),(2162,5,6),(1943,5,7),(1481,5,8),(2153,5,9),(2496,5,10),(2270,5,11),(1440,5,12),(354,6,6),(2845,6,7),(2779,6,8),(2835,6,9),(2190,6,10),(3892,6,11),(1353,6,12),(1033,7,7),(2343,7,8),(2059,7,9),(2165,7,10),(2013,7,11),(3339,7,12),(994,8,8),(1545,8,9),(2811,8,10),(2305,8,11),(3211,8,12),(760,9,9),(2819,9,10),(2031,9,11),(2812,9,12),(878,10,10),(2362,10,11),(2569,10,12),(568,11,11),(3629,11,12),(86784,11,24),(0x527da,11,48),(1070,12,12),(0xaefea,12,26),(88797,12,33),(0x1c77ec,12,34),(0x1daa43,12,55),(0x40227,15,56),(79048,17,35),(15858,17,46),(14193,17,58),(37213,19,55),(0x38beb,24,35),(0x51ae0,24,44),(0x44f42,24,56),(0x58fda,24,57),(0x760f2,24,58),(13240,25,25),(0x68e46,25,34),(0x444d0,25,44),(0x206b9,25,54),(73623,26,56),(0x58892,26,58),(0x7a847,32,35),(0x2f18f,32,36),(0x2c616,32,44),(0x8eefb,32,56),(94003,33,46),(0x19976,33,57),(0x63953,33,58),(0xf2ead,34,46),(0x2c19a,34,48),(0x506c8,34,51),(0x25fe25,34,56),(0x3c86f0,34,57),(0x24cd47,34,58),(0x1d1abe,35,35),(0x21deb0,35,44),(0x199226,35,48),(0x6b5af,35,50),(0x1e7abb,35,51),(0x2419e4,35,53),(0xd3260,35,56),(0xb91f8,36,48),(0x163095,44,46),(0xe9756,44,48),(0x64b17,44,50),(0xcd670,44,51),(0xc91f1,44,53),(0x25ca03,44,56),(0x89a2b,44,57),(69582,46,48),(0x9036f,46,52),(0x3259c,47,51),(0x58f44,47,52),(0x5ebaf,48,48),(0x84ffe,48,51),(0xe7742,48,57),(0x217a2,48,58),(0xab3c6,50,54),(0xa4cc2,51,53),(0x1f89a,51,55),(0x4ea58,53,53),(9642,53,54),(50623,55,56),(0x34ede,56,57),(0x274db,56,58),(0x72f64,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(642,![17,32,13,8,40,-9,-12,-17,-9,-11,-13,8,12]),(1242,![2,-14,35,16,-6,-12,-39,18,-3,-1,14,40,-31]),(174,![7,-26,20,40,-2,-4,24,-8,-30,-29,20,-18,11]),(212,![40,-30,-17,2,16,14,-38,-6,23,-10,3,-36,-12]),(230,![15,18,32,-30,-15,40,4,-16,-26,-2,1,-15,-30])]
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
theorem conclusion : AffineWireTree.Solves t9604 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9604

namespace W113Vega13.C00.N9606
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9606
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9606.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x29e26,0x110101010002,[.raw 2 0x35dddff 8 0x139020133020104]⟩,⟨2,90768,0x11021000011,[.raw 2 0x3d7dff5 10 0x13502013b0224020b06]⟩,⟨2,0x1a831,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13b0224040136012e012c06]⟩,⟨2,0x19df8,0x21011000011,[.raw 2 0x3f75ff5 10 0x1350201300222020206]⟩,⟨2,47602,0x111021000011,[.raw 2 0x357dff5 12 0x136012e012c06013b022404]⟩,⟨2,63830,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,38452,0x1001010111200,[.raw 2 0x1f7757f 6 0x13b02013402]⟩,⟨2,14313,0x110101000211,[.raw 2 0x35ddff5 6 0x13402013b02]⟩,⟨2,38528,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,35101,0x1100120111100,[.raw 2 0x17df55f 10 0x13b0224020b06013502]⟩,⟨2,73951,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020132020304]⟩,⟨2,398,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013202]⟩,⟨2,41095,0x1001210111000,[.raw 2 0x1f7757f 12 0x13b0136012c022408013402]⟩,⟨2,92921,0x1010010201111,[.raw 2 0x1df7f55 27 0xa3a05330530052e0a2c14241e23041a02160210020f1917013602]⟩,⟨2,1606,0x1010210001111,[.raw 2 0x1df7f55 10 0x12c0224020206013602]⟩,⟨2,67837,0x1001010101112,[.raw 2 0x1f77757 8 0x133020104013902]⟩,⟨2,7473,0x102101110000,[.raw 2 0x37dd5ff 8 0x13602012c020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9606.length) := [(6480,0,0),(13114,0,1),(12917,0,2),(12822,0,3),(13268,0,4),(12736,0,5),(12552,0,6),(12697,0,7),(12720,0,8),(12886,0,9),(12573,0,10),(12884,0,11),(12897,0,12),(6830,1,1),(13041,1,2),(12686,1,3),(13592,1,4),(12632,1,5),(12652,1,6),(12363,1,7),(12582,1,8),(13018,1,9),(12261,1,10),(12910,1,11),(13319,1,12),(6455,2,2),(12815,2,3),(13121,2,4),(12735,2,5),(12735,2,6),(12637,2,7),(12770,2,8),(12717,2,9),(12732,2,10),(12827,2,11),(12956,2,12),(6472,3,3),(13008,3,4),(12820,3,5),(12770,3,6),(12812,3,7),(12795,3,8),(12490,3,9),(12983,3,10),(12764,3,11),(12729,3,12),(0x5de89b,3,35),(0x19edf3,3,48),(0x3dfd4,3,50),(0xef0cf,3,57),(7224,4,4),(12571,4,5),(12252,4,6),(12275,4,7),(12621,4,8),(12262,4,9),(12475,4,10),(12838,4,11),(13307,4,12),(6437,5,5),(12862,5,6),(12940,5,7),(12877,5,8),(12845,5,9),(12926,5,10),(12774,5,11),(12709,5,12),(6835,6,6),(12490,6,7),(12887,6,8),(12691,6,9),(13018,6,10),(12659,6,11),(13116,6,12),(6678,7,7),(12886,7,8),(13093,7,9),(12953,7,10),(12906,7,11),(12234,7,12),(6468,8,8),(12802,8,9),(12902,8,10),(12829,8,11),(12654,8,12),(6833,9,9),(12421,9,10),(12946,9,11),(12733,9,12),(6607,10,10),(12724,10,11),(12570,10,12),(6466,11,11),(12735,11,12),(24249,11,13),(0x119f4b,11,44),(0x55289,11,46),(0x127037,11,47),(0x18b35b,11,59),(6700,12,12),(0x2f03c,12,33),(0xba21f,12,35),(0x24f793,12,55),(0x2bef8,13,35),(0x3a9bb,14,35),(0x420a0,14,56),(0x57723,15,56),(0x1a736,18,25),(0x1b35a,18,48),(16069,19,25),(79437,20,56),(0xe2c16,22,35),(0x34df7,22,56),(98892,24,56),(0x573fa,25,35),(64998,25,44),(0x462c1,26,34),(0x36f5f,29,56),(45662,32,56),(0x330b7,33,34),(0x20f97,33,48),(0x54dd1,33,56),(56514,33,57),(0x765170,34,36),(0x113daf,34,46),(0x6f4cd,34,48),(0x1158f8,34,51),(0x15cb24,34,57),(38958,35,39),(0x23d0d,35,44),(0xbb5d1,35,46),(0x6babc,35,48),(0x19b8f,35,51),(0x13dd0b,35,59),(0x2a0282,36,48),(0x1212d0,36,59),(0x23011,37,44),(1083,39,46),(0x1079d1,44,45),(0x184ac9,44,46),(0xa1162,44,48),(0x42547,44,51),(0xb3724,44,53),(0x1cfa5,44,54),(0x8bd71,44,56),(0x9e921,44,59),(0x25bd9,46,51),(0x1e8375,46,52),(0x4e94e,47,51),(36114,48,48),(0x5edf7,48,51),(0x88f9f,48,52),(0x4fedd,48,57),(0x8ff00,48,58),(0x30456,51,55),(0x2f8ec,53,54),(0x150157,53,58),(0x634e5,54,54),(0xfefaa,56,58),(0x121ea4,56,59),(0x3a067,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(26058,![1,3,1,0,4,-1,-1,-2,-1,-1,-1,0,2]),(762,![13,29,10,0,40,-8,-9,-18,-8,-7,-14,1,19]),(335,![8,-16,1,15,26,-1,-40,23,-1,-23,15,4,-31]),(26,![10,15,-2,-13,-8,-1,-26,18,-1,40,-21,11,-10])]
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
theorem conclusion : AffineWireTree.Solves t9606 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9606

namespace W113Vega13.C00.N9607
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9607
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9607.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2edf06fb2d90b15b8,0x110101010002,[.raw 2 0x35dddff 8 0x139020133020104]⟩,⟨2,0x1e34913d729fdf766,0x110101000012,[.raw 2 0x35ddff7 17 0x13b0205390a330220041a0218020d0f0d]⟩,⟨2,0x2be7d4aaefab1c158,0x110201000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0x19483a9374ed83048,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x2af8d47d3ec6994f6,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020132020304]⟩,⟨2,0x1655ac8abf514c168,0x1120100111100,[.raw 2 0x17df55f 10 0x1300222020206013502]⟩,⟨2,0xd2842a9f71ecf578,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x1716d8247d3201f86,0x1001010111102,[.raw 2 0x1f7755f 17 0x5390a330220041a0218020d0f0d013b02]⟩,⟨2,0x1e34abbc2e2af4a40,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013b02]⟩,⟨2,0x4a45c0078d7e476ce,0x21011000011,[.raw 2 0x3f75ff5 10 0x1350201300222020206]⟩,⟨2,0x4bbd213d70d57a6c,0x1001102111000,[.raw 2 0x1f5f57f 8 0x132020304012e02]⟩,⟨2,0xe8540d2c564afe0,0x101101210000,[.raw 2 0x375ddff 27 0x136020a3a05330530052e0a2c14241e23041a02160210020f1917]⟩,⟨2,0xa8f9ccb76dde3db8,0x111001010021,[.raw 2 0x357ddfd 6 0x13702013802]⟩,⟨2,0xff8e17d4a9294320,0x1012010001111,[.raw 2 0x1df7f55 8 0x12c020204013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9607.length) := [(0x874fb397eb6142602,1,55),(0x1559591e922a2f1f0,11,13),(0xfc05ef6b6f927698,11,15),(0x1886c08fd7a83f0d80,11,26),(0x332c428398b9bf4b0,11,29),(0x34eb4bd0b568157d4,11,33),(0xc809a874b57b0920,14,17),(0xc7f4b70856519ac,14,33),(0x2baf4a944190b520,14,39),(0x3383924229530968e,14,47),(0x2116a4a5d29d39426,14,55),(0x2c72519c018d9f94,15,15),(0x2292ad0bdbd4844,15,16),(0x3496a0e1e4adba0ce,15,51),(0xbec367fd194e7a676,16,46),(0x2076e9fe7e9809f38,16,48),(0x3d35f9d98636d5be0,17,25),(0x6d7ee1e77f81ba9a8,17,35),(0x14bc08e512bb9b65e,17,56),(0x3c0aa14dd037f3772,17,59),(0xc5f4d700632e6df8c,18,35),(0xbbee7590a38e32bda,18,48),(0x1b3becaad5e8cc6e4,19,35),(0x22f651745ea937e60,19,48),(0xf2f7d8377c6882458,22,35),(0x8fe6e2b09faf14e2a,22,48),(0x5a9dda3ca2d41482,24,39),(0x4a30659a51d543d2c,24,47),(0x11aad515707a17a3e,24,51),(0x1b2e6a379242715ce,24,54),(0x276181d8769d1669c,25,34),(0x777b961fba5c36ee2,25,44),(0xb6805d52c0f37ff8,25,51),(0x834e904a5b9cf9584,25,55),(0x6fbc9ef0b388b345a,25,59),(0xe73e57f619af12a8,26,26),(0x2a485805aed6e80b0c,26,35),(0xa71c5fc71429ba4a0,26,48),(0x374527918e659a1e,26,56),(0x23ccebc9d6ba91456,27,46),(0xcafdcfda4e31af47c,29,59),(0x5a44c5d6a1fc4d3d0,31,44),(0xc0bece8671363e0cc,32,35),(0x1470259507d4570c4,32,44),(0x1a5b1462f6597b944,32,46),(0x6c5d70f4a3b5ec6b6,32,47),(0xc2af2059486301da0,32,48),(0xc3c27742a007a7d4a,32,59),(0x13f1e10ccda1e17b4,33,35),(0x673f4dc4f4340e8a,34,38),(0x231f7862575d1f5f8,34,40),(0xd0faea01fa9cc243a,34,46),(0xf525d4b627de84326,34,47),(0x93ad36d431f13e584,34,48),(0x3acd1f72a44c03eec4,34,56),(0x10edc8f829cff7c6ec,35,56),(0xee230361008246aca,35,58),(0xc9d37537ed429b3,38,44),(0x103fa7a3f66c87cf,39,47),(0x3dc141eb77141b7d,39,58),(0xf97acdc459566409e,44,46),(0x1bc88a6e03d63c3be5,44,53),(0x4bb6e416849c98e27,44,54),(0x1a4bd8b7b02a34ed76,46,52),(0x702dfd5ee827624f8,47,51),(0xd97020d71520dd276,48,48),(0x192158e7c330a68209,48,56),(0x4e1b977f41b7e073,50,50),(0x61dd5c93e6b7f5aff,50,59),(0x144dd34be82ae5d407,51,53),(0x672f587c0b82a28c,53,53),(0x18942a663ee9b5ac38,53,54),(0xe4fd0b55437aeb96e,54,54),(0x8bff8f06320c5d520,55,56),(0x9e4194cff6481b1ba,55,59),(0x1183553fb4773f6cbd,56,58),(0x56ca876eb71dce1c1,57,57),(0x6b86ae20933d00465,57,59)]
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
theorem conclusion : AffineWireTree.Solves t9607 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9607

namespace W113Vega13.C00.N9610
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9610
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9610.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x10755522532ae3693d852,0x1002010101110,[.raw 2 0x1ff7757 21 0x139020f380a3305320a300a220e1d021c04181e11]⟩,⟨2,0x28d4c07652aed69ff86e,0x112101010001,[.raw 2 0x35dddfd 21 0xf380a3305320a300a220e1d021c04181e11013902]⟩,⟨2,0x17035c55b8eb06202fd4c,0x1000210101100,[.raw 2 0x1ff775f 22 0x13702012a01290128012701261421461d141a01af11]⟩,⟨2,0x44f0cb8beacf3717baa,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x8ca49ad98107362aa46c,0x110121010001,[.raw 2 0x35dddfd 14 0x1380136012c022402040a013902]⟩,⟨2,0x491abc0e7ae17bd56020,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x14767606a57c7c063254,0x11021000011,[.raw 2 0x3d7dff5 10 0x135020137020b020406]⟩,⟨2,0x751f5980cb492c3eae84,0x111021000011,[.raw 2 0x357dff5 12 0x136012e012c060137020404]⟩,⟨2,0x4f14bde24d649822549c,0x1001210111000,[.raw 2 0x1f7757f 12 0x1370136012c020408013402]⟩,⟨2,0xd5022901d7d5164feba,0x1012010001111,[.raw 2 0x1df7f55 8 0x12c020204013602]⟩,⟨2,0x6f51a25f4f8b17f1670,0x111201000011,[.raw 2 0x357dff5 8 0x131020137020404]⟩,⟨2,0xa6f365ca7c305f07460,0x1012010001011,[.raw 2 0x1df7f75 8 0x12c020136020204]⟩,⟨2,0x13dfde350c8590c6ae5c,0x1210100111,[.raw 2 0x3f777d5 23 0x53905380f370536053505340a22061d041a0a13013002]⟩,⟨2,0x30f8332f21d3e4d2c388,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9610.length) := [(0x1e47a621e7439ee7dc28,13,17),(0x1112172a148c66cfc71b0,13,48),(0xbe2f6fd617c63a930d9a,13,52),(0x1973a7580348c32f33de,13,56),(0x1a86f2a00364ded482ba0,14,35),(0x6205deb990622276b7da,14,46),(0xb2ad23623f3ea02d69ba,14,57),(0x11c2367badcb3a715408,15,19),(0x3fafc3520272b2619888,15,33),(0x7766081c3700b5c26ac0,15,52),(0x6a59316b62aa944c3780,16,33),(0x4e52658b2ce3fa33cd12,16,50),(0x47d68f8e40a028e47920,16,51),(0x87575c16180f4c10ef4,16,52),(0x2b0234cfb12ec7a05bc6,16,56),(0x62b6c43172ce117aa4bc,17,25),(0x59029b25f284d79d2428,18,32),(0x9268ce1114a82d44df12,18,48),(0xfe55afbda0d6c916f82,18,53),(0x150bfd3a754d76acb22da,18,56),(0x456666a5d726d4fd7798,19,32),(0x84855bb10056c7def0dc,20,55),(0x3b1d8344276298915ddc,21,33),(0x48f3e97e65d3dae64fb6,21,57),(0x28a470d6e1169d4bae7a,23,44),(0xb22d69b8c7f21d7ff42a,23,48),(0x756648c1494539107630,24,55),(0x4af5b489283340359c3c,24,57),(0x1a5338c1de2ac33fef74,25,48),(0x235030bb7bb53293714c,25,50),(0x238f699a2728b852710fa,25,51),(0x6808a2bbd9c615b171a8,26,26),(0x14723e189dc0aa4e45518,26,35),(0xa8e82b8e801d3f4a19ce,26,55),(0x756648c1494539107630,27,35),(0x66504e213b6e6c1efba4,28,53),(0x1d43789c83316fdcb60,28,56),(0xed71c9297e1dbe0ec638,29,29),(0x952ac99cbfe12d913800,29,32),(0x588dca27e65a4d05078,29,42),(0x259e3d91082c1b5a7323a,29,50),(0x463460141b54527e5df78,29,54),(0x15f14b0e0d16f1e1ad0f0,29,56),(0x3ce9dda12d9f76585be0,30,44),(0x842459db1376ff69ee0e,30,50),(0x2a72d6d91c90bc09de66,30,51),(0x9a17eeee0fe406e202,30,55),(0x134b358636cbc6449bf74,30,56),(0xa58b34b6e15bdf2a3e4a,31,48),(0x95456ad8f451c4843090,31,56),(0x7721a0643fb2c5107e20,32,33),(0x1bf501be00bde321b3180,33,35),(0x1024c53a6807bdf3dd4,33,42),(0xdfa333e7050ad9bbfe86,33,52),(0x50d1959e395858999624,34,40),(0x1b40bf4d522c6f1777fe,34,42),(0xacc5d37eb98eeaa6a378,35,38),(0x5e312a24eeff2fe2cd7c,35,40),(0xbd1c1b83d9b46395d8c,35,42),(0x64bb55e187746a8dc4d,38,44),(0xa03611c15f28f7773a9,38,48),(0x9f74c5ea85d8fe8a5805,38,55),(0xea90d59b1073b442b2a,39,44),(0xf6b338c0cea4ee8bf0,39,48),(0x8e5aac557df67e4a72f,39,50),(0xb2fcf338a99d3a4e8ef,39,55),(0x1015fbf476f7c46f77ae,39,56),(0x1f14165c26f78c36678,39,57),(0xf99e582f8dc087da4e9,40,45),(0xde76d5969090283d1eb,40,48),(0xeba2f92dd7bcf8027f9,40,55),(0x4aa99326a68caface51,40,56),(0xe8d221c1f23daaff014,41,50),(0x7e1559627c930cbe99c,41,55),(0x298e28185ac716575ce6,41,56),(0xa5711d405ac2a2b138eb,45,45),(0x16b4e475a4f89015e5a89,53,53),(0x1ab90c550cc32e46a4ff,53,54)]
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
theorem conclusion : AffineWireTree.Solves t9610 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9610

namespace W113Vega13.C00.N9611
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9611
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9611.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x56f28f04f90b186864ea,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1370204040136012e012c06]⟩,⟨2,0x9478cc76969a4d5c9072,0x110101010002,[.raw 2 0x35dddff 8 0x139020133020104]⟩,⟨2,0x32b83aae00c95c8ba450,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0xcb91dcad8fe6264de0c,0x110201010001,[.raw 2 0x35fddfd 10 0x1390201370209020106]⟩,⟨2,0x36427c39340e84093058,0x110201010011,[.raw 2 0x35fddf5 10 0x1390201040137020904]⟩,⟨2,0xd392dbe28801d24f668,0x1001210101100,[.raw 2 0x1f7775f 10 0x1370209040139020104]⟩,⟨2,0xca5e9ca3d54837f6a85e,0x1000210101100,[.raw 2 0x1ff775f 22 0x13702012a01290128012701261421461d141a01af11]⟩,⟨2,0x10fcfd5b51eb0c0f750a6,0x1001010101102,[.raw 2 0x1f7775f 8 0x133020139020104]⟩,⟨2,0x19b6a8582b9cf20b62f2,0x110201000111,[.raw 2 0x35fdfd5 12 0x1340201370136012c020408]⟩,⟨2,0x276396fde0e4d38d1dd6,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x14bca843dd9ed1144762,0x11021000011,[.raw 2 0x3d7dff5 10 0x135020137020b020406]⟩,⟨2,0x899b160b2c24b7b35d08,0x111021000011,[.raw 2 0x357dff5 12 0x136012e012c060137020404]⟩,⟨2,0x2b7d579ab8c6020fa696,0x21011000011,[.raw 2 0x3f75ff5 10 0x1350201300222020206]⟩,⟨2,0x110392bc40bd2484cd7c,0x1001210111000,[.raw 2 0x1f7757f 12 0x1370136012c020408013402]⟩,⟨2,0xc3ebee8f490488279c8,0x1010010201101,[.raw 2 0x1df7f5d 16 0x1390137012c022302020a0136020104]⟩,⟨2,0x136f6de0c4ca6e30bcc8,0x1012010001111,[.raw 2 0x1df7f55 8 0x12c020204013602]⟩,⟨2,0x3238941ff362bdcaf030,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020132020304]⟩,⟨2,0xa4be009aba99b7605c8,0x111201000011,[.raw 2 0x357dff5 8 0x131020137020404]⟩,⟨2,0x2960543216746f8559a,0x1100120101100,[.raw 2 0x17df75f 10 0x137020b040135020404]⟩,⟨2,0x636bb48823bf6884542,0x102101110000,[.raw 2 0x37dd5ff 8 0x13602012c020204]⟩,⟨2,0x6301346ddcbc7b383a0,0x1001102111000,[.raw 2 0x1f5f57f 8 0x132020304012e02]⟩,⟨2,0x50c8e89fa9f290c0158,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13202012e020304]⟩,⟨2,0x14eea4941654b9ded09e,0x1011020001011,[.raw 2 0x1d7ff75 12 0x12c0201370136012e020408]⟩,⟨2,0xe1392bd6bb6c73b3f38,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9611.length) := [(0x212fb5d8c1782c746d92,1,38),(0x10fb71b78f641b14e0684,11,13),(0xea579bb9468293f4eedc,11,14),(0x44c1ca5a0aa1792fb34,13,26),(0xed980481fda0d8fe768,13,33),(0x18f29d5c15185fa7ea18,14,14),(0xc9c778f91160e772888,14,16),(0x13fd82a316956be6cb25c,14,35),(0x64fe8f7d118fb5f91a6,14,39),(0xc77abcb7b29d0683ebec,14,46),(0xde1ed907d431a82fc22c,15,55),(0x1ebca4ba95a332f76948,16,16),(0x76fea6b979a5770ed19c,16,33),(0x783d29dac2e350e4bc08,16,52),(0x5acc4bb10594aa2696c,17,17),(0x76cc1bdc425dfe62ee8c,17,25),(0x424e5248e4e19e58aaf0,17,26),(0x212f8652e9767b0d2c774,17,35),(0x112ec7ce4ee6a94f470c,17,39),(0x12cacdb238b103a317410,18,48),(0x687eee4c8702e06fac52,19,56),(0x142b0c426278b3891c070,20,55),(0x7cdf5af069cf3d373bb0,21,35),(0x7a7ef5488aaca8c6c9da,22,56),(0x48bd2faa7c5836291252,24,54),(0x7d46be5ad7fc60798044,24,55),(0x17a0fdc62c92cb6105826,25,44),(0x588e3c77cdc9b4c7042a,25,51),(0x7afb289c6c8e8ad1d958,26,26),(0x7671377410b26b3cfd234,26,35),(0x724f7eb6fb44fe2c3734,26,48),(0x1eddf8aba5f5e33613730,26,55),(0x530b190ef6e28e83426,27,54),(0x17722b6493baf016553c,28,55),(0x8a82cf45010dcc61c8ec,28,56),(0x5396cc6061e250eb5770,29,29),(0x2df5bde442da3a9e8be0,29,47),(0x1c2c57bec2787e245f348,29,50),(0x26e4ac2eaa122dee94b6a,29,54),(0xadedffd7785e2d2ff2ca,29,55),(0x824a207c1fdd5a412466,30,44),(0x3858ccbee061c96e910a,30,51),(0xe2b3ede6ae10ad9a66b8,31,35),(0x29e00049b12205d55ef4,31,44),(0x39266d38c9115b87f0c4,31,56),(0x4fa25b94d52e38c059c,33,39),(0x32f3c46733d2e552d8a,33,44),(0xfa97118536bb0d99e6f2,33,48),(0x7066cbc8ca886b247e92,33,56),(0xeaf088a41945d501bfe,35,38),(0xb66624a64a5060d4d4a4,35,39),(0x96f3b5e6553e4ea78dba,35,40),(0x594d1efef7e44784c1a,35,42),(0xf174bed5fbe44086642,38,44),(0x26dbebfe0e4e24fe3e,38,51),(0x9af24550c54f48dd8661,38,55),(0x6f336ff54cd53b42e0b,39,44),(0x1839586945cc2b8f9b75,39,53),(0x36aa17bc1e5ddfc1a65,39,56),(0x12bac052e8fcdf81e529,40,44),(0x66107b52ccc5561db4b,40,55),(0x31fb8908cac932e5eef,41,55),(0xc680d8e3f7d54dd3f445,44,48),(0x68b1fb75e7d8c3b45c7f,47,52),(0x1824e3bd204972b64d786,49,53),(0x636e73894c902e13584c,53,53),(0x1731a559097a82bfd4e97,54,54)]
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
theorem conclusion : AffineWireTree.Solves t9611 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9611

namespace W113Vega13.C00.N9612
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9612
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9612.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2aaab,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x200bb,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x223bb,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1370204040135020b04]⟩,⟨2,54235,0x1000210101100,[.raw 2 0x1ff775f 22 0x13702012a01290128012701261421461d141a01af11]⟩,⟨2,0x2946a,0x11021000011,[.raw 2 0x3d7dff5 10 0x135020137020b020406]⟩,⟨2,0x1be88,0x111021000011,[.raw 2 0x357dff5 10 0x135020b040137020404]⟩,⟨2,0x1b796,0x1001210111000,[.raw 2 0x1f7757f 12 0x1370136012c020408013402]⟩,⟨2,23346,0x1010010201111,[.raw 2 0x1df7f55 14 0x1370134012c022302040a013602]⟩,⟨2,20649,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013202]⟩,⟨2,23539,0x111021010011,[.raw 2 0x357ddf5 10 0x135020b020406013702]⟩,⟨2,36079,0x1010210001111,[.raw 2 0x1df7f55 12 0x1370134012c020408013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9612.length) := [(8369,0,0),(14663,0,1),(14149,0,2),(16116,0,3),(15711,0,4),(15738,0,5),(15871,0,6),(15265,0,7),(15649,0,8),(14589,0,9),(16142,0,10),(14292,0,11),(14607,0,12),(7960,1,1),(15472,1,2),(15483,1,3),(15730,1,4),(15015,1,5),(15872,1,6),(15586,1,7),(14978,1,8),(16376,1,9),(15545,1,10),(16797,1,11),(16340,1,12),(0x1136e1,1,44),(0xa774c,1,51),(7921,2,2),(15687,2,3),(16009,2,4),(15754,2,5),(14701,2,6),(15908,2,7),(15775,2,8),(16850,2,9),(14380,2,10),(16149,2,11),(16843,2,12),(0x7445f,2,55),(7398,3,3),(15328,3,4),(15825,3,5),(15598,3,6),(15453,3,7),(15878,3,8),(15481,3,9),(15111,3,10),(15006,3,11),(14912,3,12),(0x89bd6,3,48),(7149,4,4),(15113,4,5),(16344,4,6),(16140,4,7),(15090,4,8),(15019,4,9),(15976,4,10),(15666,4,11),(14712,4,12),(0xde130,4,34),(0xd7640,4,44),(0x30c5f4,4,52),(0x1689d1,4,55),(0x20f756,4,56),(7998,5,5),(14943,5,6),(16011,5,7),(16030,5,8),(15153,5,9),(15086,5,10),(14576,5,11),(15186,5,12),(8022,6,6),(14565,6,7),(14955,6,8),(15328,6,9),(16674,6,10),(16518,6,11),(15781,6,12),(7661,7,7),(16007,7,8),(15916,7,9),(14873,7,10),(15305,7,11),(16168,7,12),(0x4be81b,7,35),(0x76e65,7,44),(8031,8,8),(15144,8,9),(15106,8,10),(14589,8,11),(15177,8,12),(7846,9,9),(15677,9,10),(16453,9,11),(16132,9,12),(8038,10,10),(15915,10,11),(15100,10,12),(8634,11,11),(16388,11,12),(0x14cf68,11,35),(0xd76c2,11,44),(0x164d81,11,55),(7930,12,12),(0x43eee,13,35),(0x27308,14,55),(0x347ac,14,56),(0x7634a,16,35),(17379,17,25),(0x8c173,24,55),(52681,24,56),(61822,25,32),(0x84d12,25,35),(0x8790b,25,44),(88754,25,49),(0x4bac2,25,51),(0x2078e,25,54),(1578,25,56),(0x1af10,26,34),(0x3a4a7,26,35),(0x3f464,26,48),(0x4b9d8,26,56),(0x53832,29,55),(0x32676,30,35),(0x27a56,32,34),(0x8bbd9,32,36),(57855,32,56),(0xfac53,33,34),(0x4138f,33,48),(85461,33,50),(0x7d8c6,34,48),(0x36d9de,34,55),(33344,35,38),(5989,35,39),(28707,35,40),(0x269684,35,45),(0x2084c,35,54),(0x72db9,35,56),(0x4e6ae,36,44),(0x16c8ee,36,48),(36433,36,50),(9490,38,56),(0x146fee,44,45),(0x1f986e,44,46),(11811,44,48),(0xac12c,44,54),(0x28f84a,44,55),(0x3a389,45,48),(0x1a1be,45,54),(0x7dab8,46,51),(0x12036f,46,52),(0x2fbb2,46,56),(0x48b06,47,51),(0x6a1f0,47,52),(0x7467a,47,55),(0x7414c,48,51),(0xcd2ce,48,53),(0xd04d6,48,55),(0x4e6b1,48,56),(0x3b338,51,53),(0x9108c,52,53),(0x9800c,53,56),(0x57695,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(158,![36,-25,-34,12,6,10,5,-9,10,-26,11,-40,-28]),(52679,![2,-2,1,2,4,-1,-4,1,-1,0,0,2,1]),(1015,![2,10,2,3,10,3,16,-13,3,-14,9,-40,-10]),(769,![11,34,40,-14,18,5,-37,-29,5,-19,17,17,16]),(2308,![9,7,2,-40,3,7,12,-11,7,21,-24,-1,-11]),(2255,![0,13,32,-10,-40,-8,14,21,-8,-14,6,2,-20]),(2682,![7,17,-23,-8,11,-27,40,-21,-27,0,35,34,-2])]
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
theorem conclusion : AffineWireTree.Solves t9612 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9612

namespace W113Vega13.C00.N9614
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9614
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9614.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x4849a,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13602012b020b04]⟩,⟨2,48971,0x1000200111100,[.raw 2 0x1fff55f 10 0x136020131012f012d06]⟩,⟨2,10399,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13602012e020904]⟩,⟨2,0x32fb3,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,89988,0x1001010211001,[.raw 2 0x1f77d7d 12 0x12d0201360131012f022308]⟩,⟨2,29405,0x111211000011,[.raw 2 0x3575ff5 10 0x131012f012d06013602]⟩,⟨2,81054,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013602]⟩,⟨2,2,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e020136020904]⟩,⟨2,0x18b36,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,39347,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013202]⟩,⟨2,62052,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013502]⟩,⟨2,32700,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9614.length) := [(3876,0,0),(9451,0,1),(9273,0,2),(8758,0,3),(8251,0,4),(8888,0,5),(8943,0,6),(8499,0,7),(9017,0,8),(9689,0,9),(8452,0,10),(8653,0,11),(8835,0,12),(4151,1,1),(8612,1,2),(8457,1,3),(9022,1,4),(8399,1,5),(8476,1,6),(8536,1,7),(8370,1,8),(8134,1,9),(8897,1,10),(9078,1,11),(9062,1,12),(0x325fd,1,35),(0x950ef,1,44),(0xa1fd7,1,48),(4507,2,2),(8224,2,3),(8809,2,4),(8244,2,5),(8519,2,6),(8122,2,7),(8204,2,8),(8318,2,9),(8773,2,10),(9293,2,11),(9596,2,12),(0x11eaf2,2,34),(4563,3,3),(8866,3,4),(9055,3,5),(8752,3,6),(9323,3,7),(8992,3,8),(8615,3,9),(8817,3,10),(8309,3,11),(7969,3,12),(0x42b05,3,25),(0x4c4316,3,34),(0x4d7836,3,35),(0x6a6e4,3,36),(0xcbb15,3,44),(0x2aaeec,3,48),(4351,4,4),(8957,4,5),(8752,4,6),(8656,4,7),(9085,4,8),(9398,4,9),(8484,4,10),(8493,4,11),(8416,4,12),(0x89831,4,36),(0x116cd8,4,44),(4492,5,5),(8648,5,6),(9163,5,7),(8936,5,8),(8585,5,9),(8777,5,10),(8423,5,11),(8127,5,12),(4457,6,6),(9026,6,7),(8618,6,8),(8150,6,9),(8986,6,10),(8677,6,11),(8594,6,12),(4852,7,7),(9114,7,8),(8564,7,9),(8965,7,10),(8145,7,11),(7660,7,12),(0x65d642,7,35),(0x3473fc,7,44),(0x2f090,7,54),(4464,8,8),(8546,8,9),(8759,8,10),(8391,8,11),(8056,8,12),(4187,9,9),(8693,9,10),(8883,9,11),(8702,9,12),(4397,10,10),(8579,10,11),(8611,10,12),(4543,11,11),(9553,11,12),(0xd5dd5,11,29),(0x3f502,11,32),(0x251765,11,35),(0x3e2ef,11,36),(0x13c768,11,46),(0x1ea0c1,11,54),(5146,12,12),(0x14bc80,13,35),(0x842d6,13,49),(0x1b1dd,14,46),(0x1cea2,14,49),(5912,17,25),(0x2fe01,19,35),(0x521fa,24,34),(0x16ae6d,24,36),(25373,24,39),(0xfc3df,24,49),(0x2324a,25,29),(41767,25,32),(0x82d8a,25,35),(0x2b4ba,25,44),(53949,25,45),(0x26788,25,48),(0x2abe9,25,51),(0x3ff8c,25,54),(0x266c0,26,34),(0x286c7,26,50),(0x2e360,29,35),(0x12394f,29,36),(1394,29,39),(0x46b62,29,49),(0x317ed,29,50),(0x33767,30,35),(13525,30,44),(0xb59ca,32,36),(4114,32,39),(0x9579f,34,34),(0x83579,34,46),(0x46572,34,51),(0x16be55,34,54),(71037,35,39),(61958,35,41),(0x5feb8,35,44),(0x42647,35,48),(77905,36,44),(0x80cef,36,48),(36720,39,46),(0x6192d,44,45),(0x1e0860,44,46),(0x5d406,44,48),(0x2fa52,44,53),(0xa9235,44,54),(0x3b34e,46,47),(0x1e790a,46,49),(88505,46,50),(0x136344,47,52),(0x2b62f,47,53),(0x5903e,47,54),(0x28387,48,48)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(90668,![1,1,2,-2,0,-2,0,-3,-2,0,0,2,4]),(187,![5,9,23,-21,-5,-17,-5,-30,-17,1,-4,22,40]),(41150,![1,-3,2,-4,-3,1,-1,-1,1,1,2,-4,-1]),(723,![40,-30,-18,-5,24,-10,-13,0,-10,-34,10,9,-1]),(417,![13,-3,-6,3,27,11,-39,-21,11,40,-26,-4,-6]),(0x2e61c,![0,1,-4,-1,1,0,2,-4,0,2,3,0,-1])]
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
theorem conclusion : AffineWireTree.Solves t9614 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9614

namespace W113Vega13.C00.N9620
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9620
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9620.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,32931,0x1001210111000,[.raw 2 0x1f7757f 12 0x1370132012c020b08013402]⟩,⟨2,0x2570f,0x211011000011,[.raw 2 0x3d75ff5 6 0x13602013502]⟩,⟨2,0x1951e,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013502]⟩,⟨2,65124,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13502013602]⟩,⟨2,0x1ccc2,0x2100100111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,0x3a296,0x1001010111200,[.raw 2 0x1f7757f 6 0x13a02013402]⟩,⟨2,96585,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,88216,0x110101000211,[.raw 2 0x35ddff5 6 0x13402013a02]⟩,⟨2,27492,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,62395,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013202]⟩,⟨2,14003,0x2110010001111,[.raw 2 0x35f7f55 10 0x135012e012c06013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9620.length) := [(9122,0,0),(16807,0,1),(18041,0,2),(17784,0,3),(17535,0,4),(18154,0,5),(18399,0,6),(18566,0,7),(18166,0,8),(18238,0,9),(18943,0,10),(17920,0,11),(17686,0,12),(9125,1,1),(19728,1,2),(16597,1,3),(16636,1,4),(18377,1,5),(17758,1,6),(18533,1,7),(18405,1,8),(18845,1,9),(19096,1,10),(17367,1,11),(18229,1,12),(9117,2,2),(18520,2,3),(18744,2,4),(18099,2,5),(17874,2,6),(17497,2,7),(18081,2,8),(17663,2,9),(17026,2,10),(18171,2,11),(18819,2,12),(8577,3,3),(16989,3,4),(18216,3,5),(18263,3,6),(18804,3,7),(18225,3,8),(18744,3,9),(19482,3,10),(17709,3,11),(17472,3,12),(0x3b75b,3,25),(0x10a88e,3,48),(8434,4,4),(18236,4,5),(18110,4,6),(18897,4,7),(18204,4,8),(18999,4,9),(19578,4,10),(17705,4,11),(17413,4,12),(0x2b1719,4,44),(9045,5,5),(18098,5,6),(17972,5,7),(18108,5,8),(17944,5,9),(17904,5,10),(18135,5,11),(18244,5,12),(9149,6,6),(18151,6,7),(18088,6,8),(17853,6,9),(18176,6,10),(18099,6,11),(18089,6,12),(8869,7,7),(18018,7,8),(17732,7,9),(17399,7,10),(18476,7,11),(18230,7,12),(9032,8,8),(17956,8,9),(17898,8,10),(18075,8,11),(18276,8,12),(9089,9,9),(17291,9,10),(18628,9,11),(18118,9,12),(8326,10,10),(18713,10,11),(18499,10,12),(0x105b96,10,44),(9025,11,11),(17656,11,12),(9186,12,12),(0x98269,13,35),(11369,13,44),(0x1ee22,13,55),(93422,13,59),(0x54027,15,44),(0x6d366,21,35),(0x48f2f,21,44),(87658,21,50),(0x43851,23,44),(0x6b8d1,24,50),(46902,25,29),(29758,25,32),(0x55d7e,25,34),(0x81838,25,35),(0x76124,25,44),(0x7502e,25,49),(0x564e7,25,50),(0x27e4b,25,53),(9235,25,59),(1385,29,29),(0x53b32,29,48),(0xa75dd,29,50),(0x7cc40,29,53),(0x33707,29,55),(0x22f50,30,35),(33936,31,44),(0x602e3,32,35),(0x1ee29c,32,36),(0x22235,32,50),(0x1b97a4,33,35),(0x25151,33,48),(0x1c5de1,34,45),(0xad7c9,34,55),(0x119ba0,34,57),(0x3eeb0,34,59),(27418,35,38),(0x7086b,35,43),(0x28b4c,35,47),(0xc1810,35,48),(0x17c9b1,35,50),(0xd371e,35,56),(0x216f7d,35,58),(0x8814c,36,49),(92906,36,51),(0x327b3d,36,52),(0xb37c7,36,53),(0xe493e,36,59),(0x91c2a,44,46),(0x31ead,44,47),(0xc6f14,44,48),(0x10886e,44,55),(0x2a39c,45,50),(0x159881,46,49),(93899,46,59),(0x40efc,47,51),(0x95dc9,47,52),(0x21121,47,55),(0x9db7e,47,59),(0x42ec9,48,53),(0x70271,48,55),(0x304bf,48,57),(0x16d292,49,54),(0x1febb,50,50),(0x6e4a2,50,55),(0x29469,50,56),(0xa997a,50,58),(0xbc3a4,51,57),(0x139e32,53,53),(0x1b2ae4,54,55),(0x7ca51,55,55),(0x5474c,55,57),(0x5e8af,56,57),(0xad18b,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(451,![18,34,-23,34,38,-5,-1,-20,-5,-20,-40,15,13]),(1591,![17,-7,3,0,-16,6,20,-1,6,-40,4,-21,23]),(138,![22,-40,-29,14,9,-4,11,7,-4,-1,9,10,-19])]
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
theorem conclusion : AffineWireTree.Solves t9620 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9620

namespace W113Vega13.C00.N9621
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9621
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9621.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x2640bbee175b472f0c,0x1001210111000,[.raw 2 0x1f7757f 12 0x1370132012c020b08013402]⟩,⟨2,0x1aefe096826ea4f250,0x110101000211,[.raw 2 0x35ddff5 6 0x13402013a02]⟩,⟨2,0x2125332ee892b7f04c,0x110101010002,[.raw 2 0x35dddff 8 0x13b020133020104]⟩,⟨2,0xf21fe0cbaeae3adf0,0x110201010001,[.raw 2 0x35fddfd 12 0x13b0201390132012c020208]⟩,⟨2,0x37749ae66a2d81d148,0x110101020001,[.raw 2 0x35ddffd 8 0x13b02013a020104]⟩,⟨2,0x14a6333606e2b9b190,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x1c6e4ce2506043400c,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020132020304]⟩,⟨2,0x3796e99b1f98628f30,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013502]⟩,⟨2,0x1d7abe8e0e34d2726c,0x211011000011,[.raw 2 0x3d75ff5 6 0x13602013502]⟩,⟨2,0x1f6112f1b954a2ff04,0x2100100111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,0x19d06dd3af3265e70c,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13502013602]⟩,⟨2,0x307fe8e53200ea7438,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x15c10257f4325a0dbc,0x1001010111200,[.raw 2 0x1f7757f 6 0x13a02013402]⟩,⟨2,0x517e0d8e94e4981120,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137020c04013602]⟩,⟨2,0x1c52a99ca9c9262be6,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013202]⟩,⟨2,0xa2d1bd957503fd96a,0x2110010001111,[.raw 2 0x35f7f55 10 0x135012e012c06013202]⟩,⟨2,0x100adcfe3681ff1c0,0x111021000011,[.raw 2 0x357dff5 8 0x136020137020c04]⟩,⟨2,0x11a761b9e8f14e3510,0x110210001111,[.raw 2 0x35f7f55 27 0xa3b0f390f3714350a3405330f2e232c0220041d041b2317013202]⟩,⟨2,0x2a7a71b4941d6c8264,0x1001010101112,[.raw 2 0x1f77757 8 0x133020104013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9621.length) := [(0x11519048d9cd509e5b0,1,25),(0xa5ee31c8948cbe931c,1,53),(0x534cb60b580b8afec,2,39),(0x2b0fafd0370529646c,13,53),(0x8568d32fb554c71780,14,35),(0x6be9eaf4616e796e04,14,49),(0x10f0fe346704f6863d0,15,44),(0x1663ecfbd0189a464c,15,57),(0x1b27e00082b866a658,16,35),(0x133d8d6ab6dcce9ec50,17,35),(0x1220e7d0f1ab42cbb4,17,48),(0x4323465fc53434bba0,17,53),(0x3b5b8cdc509ed2ff98,18,35),(0x33fc4e0c9aa6b15f14,18,48),(0x1b5e4f8b933e556c0,19,29),(0x174a0870974335549b8,21,35),(0x58f85aa59f8293aa6c,21,44),(0xdc059c8e1bb2a4044,21,50),(0x5b013b57883faa3f14,22,46),(0xefb637d16f064587e0,23,35),(0x928d89600b53d70560,23,44),(0xbf5c3effd824742230,24,50),(0xc543bb2c69940349c4,24,57),(0x3c7188770306d1f668,25,33),(0x39b9337af2256ca760,25,35),(0x126b0d9835b8318ac54,25,44),(0x45d1837bcb0c82af94,25,50),(0x3237255c43a4836e68,25,53),(0x10e43a070b72f8243e0,26,35),(0xdf95207e71f448ef5c,26,53),(0x7e036dd0f204a78562,26,57),(0x6f98e443ae6138c6c0,28,59),(0x34b370ba8637e5d00,29,29),(0x121c4faeb319cf898,29,49),(0xfedf3a770340e04b3c,29,50),(0x511dda83f87d850988,29,53),(0xbe12236e76cbab8b9c,29,57),(0x35e7d04d9a76cc7a30,29,59),(0xaf1831009070e327a0,31,44),(0x2d09fdd295679ec98b8,32,36),(0x99fdd2f1ed2612ddc,32,39),(0x380e54f37b7d6e7b70,32,44),(0xac55cd1554bb1b8d8,32,51),(0x13ce5c7982f6a00fd30,33,35),(0x11d9023074221415c8,33,44),(0x9f6f926deece8c3760,33,48),(0x12c93c5b426aa6609c,33,57),(0x50224514851e8a660,35,39),(0x3082a9a82aeac6f4cc,35,40),(0x67e3dee71918712dc,35,42),(0x1cf2443c7805ba9e030,36,56),(0x1c420d290ed28531dc,38,44),(0x148e006504ce4b57eb,38,50),(0x13c808f92d70cec707,38,57),(0x10124f1ecef3462b5a,39,46),(0x4acb534bd68ef734e,39,55),(0xd2353ced0e6a619ae,39,58),(0x174e3fbb41fc723a6,40,44),(0x9a27c4b8c74bc982a,40,55),(0x85d1f6ea14a5c8b5a,42,55),(0x700c59e8604fc7e8e,47,49),(0x189238130a5ec7caca8,47,51),(0x38d6924db0c8a762c90,47,52),(0x337fd3a588924549c0,48,51),(0x2dda12884125bf13d8,49,54),(0x17a1c526fb01ea9a975,50,50),(0x6ef20832b1953bf762,51,54),(0x2511f942783069abf84,53,53),(0xcb2fae30bea0575f10,55,55),(0x4fa1999c988c25d1f8,55,59),(0x67b72e2b98c335b2e8,57,57),(0x4ee09e4301e20c0211,57,58),(0xc796fffaf9ae570718,59,59)]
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
theorem conclusion : AffineWireTree.Solves t9621 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9621

namespace W113Vega13.C00.N9622
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9622
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9622.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x39b2c928fe9bae8eb867c,0x211011000011,[.raw 2 0x3d75ff5 6 0x13602013502]⟩,⟨2,0x1fd8b585ad18fc9a326a0,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013502]⟩,⟨2,0xfdbf26c59a2c15611478,0x110021000111,[.raw 2 0x35fdfd5 12 0x12e0201370132012c020b08]⟩,⟨2,0x3449f2f52667f8ef81894,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020132020304]⟩,⟨2,0x43d3d918897ab883a2dc0,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x192cbb49899ac13b39a6a,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013a02]⟩,⟨2,0x5211c96dfa7a3ad56a868,0x110101000012,[.raw 2 0x35ddff7 8 0x13a020133020404]⟩,⟨2,0x7038ada0570c0430ff3dc,0x110201000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,0xefddbc6b9f0ea4b99b4e,0x111021000011,[.raw 2 0x357dff5 10 0x1360201370135012b06]⟩,⟨2,0x2a3e77d4f179a90fbe0e0,0x1000210111100,[.raw 2 0x1ff755f 10 0x1370135012b06013102]⟩,⟨2,0x176f5acea15a92c77e2e2,0x2100100111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,0x64e3ec4f7c5b7e85d2068,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1370135012b06013602]⟩,⟨2,0x99d7c95adcf4f7172082,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13502013602]⟩,⟨2,0x2b8dd86cb864facb67386,0x1011020001011,[.raw 2 0x1d7ff75 12 0x12c0201370132012e020b08]⟩,⟨2,0x14846521f0dbea6fca81e,0x1001010101102,[.raw 2 0x1f7775f 8 0x13302013a020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9622.length) := [(0xc25c8c1bf909772fe752,9,39),(0xc21833605690fe8cfbeb0,13,35),(0x151f7f4258accdfb78f36,13,44),(0x2301425ccd057a9f1d24,13,51),(0x2ac2a829ee9010e231930,13,53),(0x4af5e3616a9e1ed90770c,14,14),(0xe6180cbea7db8de0b368,14,17),(0x94853a1b7c42a0708f72,14,39),(0x32684e195fcc8192c77a8,14,46),(0xbbfaa5622760fc96d906,14,54),(0x38cf03172d122f5776236,14,57),(0x3415ad32804a026e46e9c,15,32),(0x4a6056abd613ee26d0f1a,15,44),(0x13e29a88a62aa16b886c,15,58),(0x8d739d650feb0ca02598,16,32),(0x159630b4a161479135f4,16,33),(0x641e6d803767c71d68c9c,16,56),(0x41017d38a135b797df84,17,17),(0x21bca83b142efd0eb952c,17,25),(0x38158686999a662da4ca,17,39),(0x45ed964a527161877c298,17,50),(0xd4af6dd3c2daf6c552d8,17,54),(0x10c0167c6bf27013cd3e90,18,35),(0x2e5c23b1dcc0721dd1100,19,29),(0x29d347ce16b2e5d052f2,19,53),(0xfb64bdbd550224ed4523c,20,55),(0x7ccb7d14a81080135e288,21,35),(0xedfa9175e03ef2ec839c,22,25),(0x3ed64b87e0d4aa51ae49a,22,44),(0x1127cd6782042efec4ccb6,22,46),(0x2630cd8efa5147e2a78ea,22,48),(0x80ab56e054e60fb8dc904,23,35),(0x63a5c433907b7a358d88,25,32),(0x29f76cdd46dbd6272057c,25,33),(0x1729a702440f1e8b7037d0,25,35),(0x161c58bc3de9fabec7bcd0,25,44),(0x7be3be2d5103d12bb7eac,25,56),(0x2e16bf71bdb834017ade44,26,35),(0x148fba8e107ed558eeabc,26,44),(0x1cc0476b7d3f934ba00e9e,26,48),(0x94ce1ac9c96a4151f2130,26,53),(0x1ce61729b13676fe571b6,27,58),(0x48942b84a97b63ebd150,28,50),(0xb1cbd5132472973eeaff6,29,50),(0x4f5abc447fb2859853dd6,30,44),(0x4475f20f73059da42da8,32,39),(0x2d5c12adfa203b694c4,32,40),(0x9fd8a338f12caaf829e26,32,48),(0x2903a897b6e4a9cef3d0ec,33,35),(0x386969407d9c105992a1c,33,48),(0x23d07e47298557fe700030,33,58),(0x708e214d72b9c4c5d916,35,38),(0x35ec17773477adb36b6d0,35,39),(0x15e4d7404eb2c3acca282,35,40),(0x28c32ea325301ccac90fa,35,41),(0xf77260c05c7d46ae3d9f,38,44),(0xba0006307e89ecc54f6e,38,50),(0x1289ba7a2b0f87f91fb49,38,51),(0x1d368917f3cefa44deb70,38,55),(0x20f6bb561fb50d1ca0ba0,38,58),(0x742045a10f2bd312e88,39,50),(0x92f27283d82814e3deac,40,44),(0x3f0269258f5482fd80cd,40,48),(0xa4d6b2d071e319a4c564,40,55),(0x409d1d715cca166c3924,40,58),(0x107abea690f04c79d593,41,51),(0x139159380a057469e183e,41,58),(0x4b3aa63130a33c14f64b,42,46),(0x9fde17d00cd26344d411,42,55),(0x3a278ace149aac8ffc0d,44,44),(0x1c9b232b85dbabf69fffba,48,48),(0xa31cfec15ea9bb0348822,48,56),(0xebde0fa604236e7812546,50,50),(0x1c726bc77d08111cd0d193,53,53),(0x2186a185ee2b43254292c,55,56),(0x2b3642031e412a42fe962,56,56)]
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
theorem conclusion : AffineWireTree.Solves t9622 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9622

namespace W113Vega13.C00.N9626
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9626
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9626.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2d776f35a579d004a22,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x94f8afbf96d1efe3f6,0x2110010001111,[.raw 2 0x35f7f55 10 0x135012e012c06013202]⟩,⟨2,0x11b40a68c8c6cbd808e,0x1001210111000,[.raw 2 0x1f7757f 25 0x3c3b233a2337233523321e31232c01283c2416187815013402]⟩,⟨2,0xa906e9404a45874810,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013202]⟩,⟨2,0x1958097481c6fdea048,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013502]⟩,⟨2,0xf0cafa7c10f6abe8a2,0x110210001111,[.raw 2 0x35f7f55 14 0x13701350131012e012c0a013202]⟩,⟨2,0x283ba85dc57cdc2e8a2,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13502013602]⟩,⟨2,0xa08a63d63ccf4c1192,0x1001010101102,[.raw 2 0x1f7775f 8 0x13302013c022404]⟩,⟨2,0x1453be7f91863d2194,0x110201000111,[.raw 2 0x35fdfd5 25 0x134023c3b233a2337233523321e31232c01283c2416187815]⟩,⟨2,0x166d9753613156e1be6,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x16896c02b96c59ff4f0,0x211011000011,[.raw 2 0x3d75ff5 6 0x13602013502]⟩,⟨2,0x10b9c4d00ef1d0541b4,0x110101010012,[.raw 2 0x35dddf7 8 0x13c022404013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9626.length) := [(0x6a25ffeb50991e2a02,2,39),(0x24014380ef0c7bc23124,3,36),(0x152b0beaf2896cb73f3a,3,48),(0xcc2741faff04e741aa2,3,57),(0x12c59dd7dad869a44fa6,3,58),(0x81b164451d692585074,3,59),(0x246b805f39002879448,13,49),(0x463f2a674b69de97ab8,15,44),(0xcd2b4d2138434a12a2,16,35),(0x8c80c0debe4601dc5a2,16,44),(0x58269370536776fec0,16,51),(0xa11bd1506eadab1a08,17,59),(0x45b5c2fa279bc3b74b4,18,36),(0xbac7a7b2616b84220,18,50),(0xe877e61af02af7d7e,18,53),(0x1d684a341afeb71b0f6,18,59),(0x61bc58826435379e45c,19,34),(0x1ba87145ee201722236,19,53),(0x2245d512ac71a213be,21,44),(0x186aaaacaa6311be598,22,35),(0x4462c7962889ecc5c0,24,39),(0x9664fdc3532318f390,25,29),(0x33f5ee268f4c1ab460c,25,34),(0x81a11934e3e35d29f82,25,35),(0xa51cbcd1eaa19413a80,25,44),(0x1144503bf3b7862938e,25,49),(0x1918c0703d1f844ef8c,25,55),(0x2c168221d2934af44c0,26,34),(0xc3a2aed7684990c1adc,26,35),(0x61f3d2bd3b2b6cd8a8,29,29),(0x1e517c23e9d03586f5c,29,36),(0x15f8419759d61bcac1a,29,58),(0x195a7951a5137c26b7e,30,35),(0x2692557e228f7be4660,30,59),(0x474e17e1e000272bebc,32,35),(0x1400e787a6ebbb546ed4,32,36),(0x818c1877ceb8d713b8,32,59),(0x35f6f9e04ca74709fa,33,59),(0x9a01fb0d43ff50bfc74,34,34),(0x7cf2d5bf1c43bbff06c,34,46),(0x2ca6106023a66ce5226,34,51),(0x1d8866ef7454c4dfcc10,34,52),(0x1cca0b871c1840bbbfbe,34,55),(0xd42b43d55dd44bb27dc,35,35),(0x1563bc08b9b7d390973,35,38),(0x7d01341892e2a1cc9e,35,39),(0x34de3c5713a41c2bb8a1,35,48),(0x1e5256b9a439ddbbe1df,35,51),(0x96aa5cfe245f7725831,35,59),(0xdc8a3799a634d439c14,36,53),(0x2454526382bb41967bc2,36,55),(0x1c6fc9a47e886d6a0752,36,57),(0x228a4770ba8e437b8,38,44),(0x4e837344816e45ca8,39,46),(0x3c7a1d605fef31609a,39,47),(0xbe15b47e16385945a2,39,55),(0x170c3485c6731a6fdc,39,57),(0x30e24a1a7cf0c8c059,40,44),(0x12819af1e6c108ac438a,44,46),(0xda9ab84da17635622be,44,48),(0x7eb31038b7d6f18ca91,44,51),(0x13b9bbae3b4aea60d28e,44,55),(0x57c469c4354431a858f,44,58),(0x5b379c67141e12b4192,47,49),(0x50b8c6dd08dd928f22a,47,51),(0x223715306bf32810829c,47,52),(0x49a5080a0660168697,48,50),(0x8853457a342d5d76cbe,49,57),(0x166cb31ffeaeee11523c,49,58),(0xd3e724f7a4f552fa9b9,49,59),(0x9515bb98019e8a66377,50,50),(0x4684a8db8fef2cc971b,50,57),(0x209b10b1a64ec30fbf,50,58),(0x2b4491ea3eecd46a79d,51,58),(0x32687fe5040fc8ae1f6,51,59),(0xf00745f7549cff592e7,53,53),(0x4d4483dcc0c9d8e6e65,55,55),(0x1d7d98d001fcb74ed9be,55,58),(0xc6c6f502e7c3108bffb,55,59),(0x143de3d2b84ce19b14c,58,58)]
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
theorem conclusion : AffineWireTree.Solves t9626 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9626

namespace W113Vega13.C00.N9627
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9627
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9627.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2074bd631337a5d57c,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x9bacef6b4c02f142a,0x1001210111000,[.raw 2 0x1f7757f 32 0x1c33c01af3b193a05370a321430142d052814224a1d021c401802d919013402]⟩,⟨2,0x7112c6a12dbb7f8f4,0x2110010001111,[.raw 2 0x35f7f55 10 0x135012e012c06013202]⟩,⟨2,0x1643db6336364936ac,0x1000210111100,[.raw 2 0x1ff755f 21 0xf3c05380a370535022102190218040d1911013102]⟩,⟨2,0x8cd354a3d55c368fe,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013202]⟩,⟨2,0x501895b52ab707538,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13502013602]⟩,⟨2,0x2c4ef12d6ba6c3e2e,0x1000120111100,[.raw 2 0x1fdf55f 21 0xf3c05380a370535022102190218040d1911013602]⟩,⟨2,0x7e00cc34eef5b162c,0x211011000011,[.raw 2 0x3d75ff5 6 0x13602013502]⟩,⟨2,0x860c5aa5704faa376,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013502]⟩,⟨2,0x1a6a1e10ac277f71e,0x111021000011,[.raw 2 0x357dff5 21 0x136020f3c05380a370535022102190218040d1911]⟩,⟨2,0x7c6786e2965dcb366,0x110201000111,[.raw 2 0x35fdfd5 32 0x1340201c33c01af3b193a05370a321430142d052814224a1d021c401802d919]⟩,⟨2,0x37e4b705a707137b0,0x110210001111,[.raw 2 0x35f7f55 14 0x13701350131012e012c0a013202]⟩,⟨2,0x72da38e10c47625b6,0x111021010011,[.raw 2 0x357ddf5 17 0x5370a360220021d021a040d0f0d013c02]⟩,⟨2,0x2f958b00b6996c42c,0x11011200011,[.raw 2 0x3d75ff5 12 0x1370131012b022308013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9627.length) := [(0xf34421302c4ff61d0,3,25),(0x25198955aae1ec0f46,3,48),(0x125f53cdcf6a04a3ae0,3,58),(0x22076f475a3412a368,9,14),(0x32adf2b83eb28810f4,13,35),(0x2689b5fdc884af9b18,13,44),(0x10eb25a90c92e6a,14,39),(0x4ce7306571d84c62f6,14,52),(0x537b12aaf44a6ce204,15,44),(0x39b4e320c8ab7043e,15,60),(0x1403c080034213c0de,17,46),(0x42b88c79a3f2a126a,17,57),(0x362fc73eab35176c26,17,59),(0x1de683c8565df95bec,18,29),(0x13d7049980195c7a02,18,53),(0x1d3035d9b9ba429b24,18,57),(0x183e4a00633dfb9a6e,18,58),(0x2fa55c4ae78134ef06,18,59),(0x476115caf5ab8bbbc,19,57),(0x90155a83c9fbba2e0,20,52),(0xa810343ea28aee180,20,60),(0x2f43e1cd142ca2df52,22,59),(0xf199d4dcad68fe814,23,35),(0x2a34b811cdfe1f72ce,24,49),(0x1174e44db7b5493fa2,24,52),(0x1225754044bc0ff878,25,34),(0x54903f2f2f5b83c240,25,44),(0xad0065911e320098e,25,50),(0x678837caf1b60ffce,25,51),(0x14b84cd20746c1186a,25,53),(0x6f5d37f552b7b0794,25,59),(0x1d7fce67219aa2650,26,34),(0x48883ea7e437850610,26,35),(0x2a6c75b787d8e23a,26,49),(0xf243ddd88383dc7a0,26,59),(0x34956eb21b3a66197c,26,60),(0x242c6f2cb51ac91004,29,29),(0x10bd271e7bbe76b324,29,50),(0x85bba0a9765ceb42a,29,51),(0x3e4acee87b81ffbf58,29,52),(0x24ac3e1e8a77258da,29,57),(0xfd5173fc4e2e0d82c,30,60),(0x1ad2f0b3b2049c42b0,31,34),(0x30fbe331d74fab08ac,31,44),(0x3afc43b4f9677e988,32,36),(0x7e3d15abb674b616e,32,58),(0x2e5d49736391bd64a0,32,59),(0x1013cab9e1adf6c1bb4,33,35),(0x7d9679a3be2db96f28,33,36),(0x44fffb41b5a4b73c76,33,48),(0x491530aaa387acdf0,33,53),(0x3e178de348e060b36,33,58),(0x2bf68c97ab5cfd72,33,60),(0x9f17232db7182b118,35,38),(0xe686c8bf7b223432a,35,40),(0xfeca18f01f8f5c5b2,35,41),(0x49f33762e834a20ac,38,60),(0x25697059ab02588bc,39,46),(0x10d389d7c745e236d,39,57),(0x2040a2846a4e39789,39,59),(0xddc950dab1ecadb3,40,44),(0xa80aa55dd04c08b23,40,60),(0xb7066d3467920a0,41,60),(0x1d28619616f693af7c,44,48),(0x41a934354d49489dd9,44,55),(0x7830e50df87deddd7c,46,49),(0x218de1551dbeb3e4fa,47,51),(0x1160989d67fa416577,48,48),(0x3093b13221ed74d77f,48,55),(0x22b5139fc9595b71da,48,57),(0xaf1b6a74b8afc25c33,49,55),(0x6eb53c4956b3ac7fc,49,57),(0x56b25d2a289878b733,50,50),(0x424d447367333363f,50,57),(0x5036e1ea6a7eba220,51,59),(0x79577d9e115ed8c87,52,52),(0xbad977e516790fe59d,53,53),(0x4be36b6d3d1a40fb78,55,60)]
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
theorem conclusion : AffineWireTree.Solves t9627 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9627

namespace W113Vega13.C00.N9631
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9631
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9631.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x158ed787c1a49b998,0x1001210111000,[.raw 2 0x1f7757f 14 0x137013601350132012c0a013402]⟩,⟨2,0x1504b2500bab2a750,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x60f1e96dfd4a95d4,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x144b3af6818d40e14,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013502]⟩,⟨2,0x2f765d227006c48a,0x211011000001,[.raw 2 0x3d75ffd 8 0x13a020135020104]⟩,⟨2,0x944842184dc79ab6,0x211011000011,[.raw 2 0x3d75ff5 6 0x13602013502]⟩,⟨2,0x70229a2fb17c3160,0x2111001010001,[.raw 2 0x357ddfd 27 0x53d053c0a3a1439143505301423041d040e020d2315013e020104]⟩,⟨2,0x1945c4f173b7a40e8,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013e02]⟩,⟨2,0x21b520798f133956e,0x1000120111100,[.raw 2 0x1fdf55f 21 0xf3e05380a370535022102190218040d1911013602]⟩,⟨2,0x382a9897b61a8a7a,0x1000120111110,[.raw 2 0x1fdf557 29 0x53e05380a370a3505300a2f052c0a24041a0419021828011e19013a02]⟩,⟨2,0x184513ed9882f63c,0x2100100111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,0x3596c1d31aee5f2c,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13502013602]⟩,⟨2,0x78272b90658db758,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013202]⟩,⟨2,0x35c858cfd0c01ab4,0x11011020011,[.raw 2 0x3d75ff5 12 0x13901370136020108013502]⟩,⟨2,0x17fb9138dc131f0c,0x110201000111,[.raw 2 0x35fdfd5 14 0x134020137013601350132012c0a]⟩,⟨2,0xc5082b5beb32be00,0x1000210101100,[.raw 2 0x1ff775f 22 0x13e02012a01290128012701261421461d141a01af11]⟩,⟨2,0x2e2760cc20b29168,0x1000210101110,[.raw 2 0x1ff7757 34 0x13e02010403a93b02de3a01af3901af3511280326462003e01d641a018c180adf15]⟩,⟨2,0x878b8b58109d79f8,0x110121010100,[.raw 2 0x35ddddf 31 0xa3a0f3914370f35192f052e0220021d0218040d1e15013e013d012c022308]⟩,⟨2,0x1145748d15939de28,0x1001010101002,[.raw 2 0x1f7777f 27 0x13e013d013c0223080538053505340a2e0221041d021902180f11]⟩,⟨2,0xcc5bff925db13ef8,0x1001010201001,[.raw 2 0x1f77f7d 35 0x13e013d013c0223080f380f350a340a32282f32230a2208200c1d061a041914013219]⟩,⟨2,0x3969aeb0dfa52770,0x1001010201011,[.raw 2 0x1f77f75 29 0x13e013d012c022308053905350a32052f0f2e14220620021d02181413]⟩,⟨2,0x17f05c2b7b737204,0x110110201100,[.raw 2 0x35d7f5f 24 0x13c013701350131012f02230c013e013d0139022302010a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9631.length) := [(0xe417747820a859e,1,39),(0x2377c4115a41eede,1,42),(0xd126bd31dcbd42bb8,13,35),(0x17299c085bef260a4,13,53),(0x31f55a880f44a66c8,13,60),(0x2a364b81ecc1b1db0,13,61),(0xa5042244af381ba8,14,14),(0x96602303ec187d6a,15,44),(0x54c3607a5b33a8094,15,62),(0x151da566ba7caa0bc,16,44),(0x22a39424efe91da40,17,25),(0x294ccf1981eb4ed8,17,29),(0x847067d6a5b04d60,17,35),(0x25387940637013660,17,61),(0x4c6f6085f62f874c,20,62),(0x1243ae5ddb159a40,22,47),(0xdd19779609e6edb8,22,62),(0x8aa26c10de154b008,23,35),(0x695c0736a6dafd50,24,50),(0x6630af6094829a264,24,61),(0xd511c34ddb2c3168,25,32),(0xb2f519befe12b8a92,25,44),(0x1aad4453bca4bd34c,25,53),(0x8258e2b1cf6b2760,26,34),(0x12faf50afc31220c8,29,33),(0x3bfc83b58c99a41b8,29,50),(0x1cb102863788ea5a4,29,57),(0x414fa4b80a4668f18,29,59),(0x3aa3640efe63fd02c,29,61),(0xf9be8574ced7b12c,29,62),(0x1b2aebf45abb9ff6,30,44),(0x983b2d076fa396f8,30,55),(0x3b61fc4df9c544308,31,60),(0x6e2ddac8e268ed78,33,34),(0x791650f035b9ce328,33,35),(0x510d8193f50c54d60,33,36),(0x45709abf1e66a839c,33,48),(0x5c92c2ed82102310,35,38),(0x1bc2f195e4fb245f8,35,39),(0x1127d951bf25bb8d0,35,40),(0xbe092d120f242550,35,41),(0x53342f291d1a8d790,35,48),(0x54a21bd7e472a190,36,55),(0x32d72d99ff582906,38,60),(0x37b26c3d78b47b0e,38,61),(0xfd864216e6f7ee6e,38,62),(0x22e75851749b4fec,39,44),(0x95ac0a1d8ba53314,39,47),(0x3ed5f1a7bd8b7220,39,57),(0x36241c3d42db26b6,40,44),(0x24d9542faae59ede,40,55),(0x37091967037b23e1,40,60),(0x43806359baac63a2,41,55),(0x42d885d50ef65f6e,41,61),(0x6d45cd4092bcd9d2,42,57),(0x30ef2de6dac066c2,42,61),(0x67ef67d701aeefe84,44,62),(0x21a9aba5af819e8de,46,49),(0x5a2af41db39a8f5c2,46,52),(0x9355414a1aad7edec,47,49),(0x25193fcf1252e3254,47,59),(0x9f9b21c2cc62d4d7a,48,48),(0x61e674d8d894cac6c,48,55),(0x20704d46f8ca06a0d,48,60),(0x5faf3167487295d6e,49,55),(0x5043d85e307c58440,50,50),(0x70d7642364195e3f6,50,55),(0x3829c433bd13cd756,50,57),(0xdd99aedc5509dfbc2,53,53),(0xb0114d3966573ec0a,55,62)]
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
theorem conclusion : AffineWireTree.Solves t9631 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9631

namespace W113Vega13.C00.N9632
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9632
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9632.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x137a97177ffa443d4,0x1001210111000,[.raw 2 0x1f7757f 14 0x137013601350132012c0a013402]⟩,⟨2,0x19a319be8ea5473ce,0x2100100111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,0x18b2e986244c9f7ee,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13502013602]⟩,⟨2,0x2523d2cccfc2d5406,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x331cc436b03f99c2,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013502]⟩,⟨2,0x2121d231225da26d2,0x211011000011,[.raw 2 0x3d75ff5 6 0x13602013502]⟩,⟨2,0xe82b5f124ff2034e,0x2110010001111,[.raw 2 0x35f7f55 10 0x135012e012c06013202]⟩,⟨2,0x1ea4806b5cd52fb12,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x18389510b2e16a9c,0x110210001101,[.raw 2 0x35f7f5d 16 0x13c013701350131012e0a0132020104]⟩,⟨2,0x65de4d06cc832372,0x1001010101102,[.raw 2 0x1f7775f 8 0x13302013e022404]⟩,⟨2,0x77cbfe106cae5042,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013202]⟩,⟨2,0x105c3918bd92e08a4,0x110101010012,[.raw 2 0x35dddf7 8 0x13e022404013302]⟩,⟨2,0x101cc19f3952286cc,0x121001010011,[.raw 2 0x377ddf5 20 0x13e02013c0137013501340132012f012c022310]⟩,⟨2,0xd179879c320622e0,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x245d4490a8718988,0x101201010011,[.raw 2 0x377ddf5 20 0x13d02013c0137013501340132012f012c022310]⟩,⟨2,0x15e364e52e0bb7260,0x1010210101100,[.raw 2 0x1df775f 20 0x13c0137013501340132012f012c022310013d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9632.length) := [(0x61915acabc2239390,1,14),(0x2896b2871926ddc4c,1,16),(0x19f172d1e41a5d798,1,25),(0x14a329f8ab17381142,1,53),(0x38f922df9b439fd68,3,16),(0xe7cd2eb2e94b7e8e4,3,25),(0x291ac19fff33b1a634,3,34),(0xd1541fcdcab8ab522,3,47),(0x43e31b52e44631bba8,3,48),(0xadb16ec276713cf46,3,53),(0x752d10054caed183c,13,35),(0x6dd295014fc2df3c0,13,60),(0x17389851ed4922c16,15,35),(0x22281452cf7ad2d02,16,44),(0x29f601c8c9552296,24,39),(0xcd5cdd631bcda7fe,24,61),(0x187b4becb4e35b644,25,34),(0xa4f8e62ae8310825a,25,35),(0x25dd75f9057a70ca,25,39),(0x95a1fa96457333eba,25,44),(0x82cf7f0e6c296994,25,49),(0x4eed2c72f33005ad8,25,50),(0x1074d5a8220818ba0,25,51),(0x1adefc4f129803760,25,52),(0x1ea12d4588debf182,25,55),(0x131ffa209634372d74,26,35),(0x1daed522cafb48ca,26,39),(0x5849c27817875f84,29,50),(0x40a2a5f215ae46b6,29,60),(0x15b964cb0ec3fb92,29,61),(0x2ef893a49b06690ae,30,35),(0x20654f3fdab55b2b2,30,60),(0x134ea8a316ebc88ac,31,34),(0x3bacbde5f71b96de,31,60),(0x1213564586d029e10,33,60),(0x3bf18a6fd42e21d70,34,46),(0x945da65094de9e3c0,34,55),(0xbf1e2a58fceee2dbe,34,59),(0x41dc17e22666c90a0,34,61),(0x3548c14fb40dd6ec,35,38),(0xb9993e5e96d4fad6,35,39),(0x94f56ebe398a5223,35,40),(0x29717a039ddf22e8eb,35,48),(0x2a44b8c609877546ac,35,55),(0x164c706f3894bc3932,36,48),(0x20c90e08c8a086c4fa,36,53),(0x367a65567d70b0adec,36,55),(0x153c6a105678ab181a,36,57),(0xb0699a82a466432aa,36,62),(0x3b723898fa86bc16,38,60),(0x25d0a2625c2a560,39,39),(0x52ee005f14c97f02,39,44),(0x4dc9eab00d018f3c,39,46),(0x65a2d7472a1cc6c6,39,47),(0x109cff07406f2dd9e,39,55),(0x125c3de0260c64f5,39,62),(0xbcb1f729d7f07e411,44,46),(0xd495a42e509e6e70e,44,55),(0xa84a3d2ed1ff27d5a,44,58),(0x58c406cf9727c4e4e,44,60),(0x44b7d10fbde6f65c3,46,53),(0x7c43120f7d4fa194d,47,49),(0x11588b4a684b1b9d1d,47,52),(0xc9f3b16585bb688ba,47,59),(0x1d4acfdc26f29c955,48,60),(0x7fb8c0636a52f5055,50,50),(0x4e82216bff71532bd,50,55),(0x77cd1675893ed4001,50,61),(0xf7578cc41709ec33b,53,53),(0x1849a7850291f97ff,53,61),(0x18a2d26c58c1a2fbc0,54,55),(0xd5633bf383d9ba967,55,55),(0x13174ca975f96d73ee,55,60),(0x16652c42662b061fc8,55,61),(0x7e323a4087ed63dd5,58,61),(0x20931abbcf4d369e6b,61,62)]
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
theorem conclusion : AffineWireTree.Solves t9632 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9632

namespace W113Vega13.C00.N9633
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9633
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9633.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x2a753,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,16833,0x1001010111012,[.raw 2 0x1f77577 8 0x12d020104013b02]⟩,⟨2,65700,0x1001210111000,[.raw 2 0x1f7757f 14 0x137013601350132012c0a013402]⟩,⟨2,15326,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013202]⟩,⟨2,29898,0x2110010001111,[.raw 2 0x35f7f55 10 0x135012e012c06013202]⟩,⟨2,0x26b57,0x110101000102,[.raw 2 0x35ddfdf 8 0x13b02012d020104]⟩,⟨2,14464,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,11450,0x211011000001,[.raw 2 0x3d75ffd 8 0x13a020135020104]⟩,⟨2,63136,0x211011000011,[.raw 2 0x3d75ff5 6 0x13602013502]⟩,⟨2,0x1e2c7,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013502]⟩,⟨2,22071,0x2100100111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,63907,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13502013602]⟩,⟨2,22495,0x110210001111,[.raw 2 0x35f7f55 14 0x13701350131012e012c0a013202]⟩,⟨2,63321,0x20110101100,[.raw 2 0x3fd775f 16 0x13d0137013106013901360135020108]⟩,⟨2,37438,0x1020010101100,[.raw 2 0x1ff775f 22 0x13d02012a01290128012701261421461d141a01af11]⟩,⟨2,63913,0x1020010101110,[.raw 2 0x1ff7757 34 0x13d02010403a93b02de3a01af3901af3511280326462003e01d641a018c180adf15]⟩,⟨2,50444,0x1121001010011,[.raw 2 0x177ddf5 16 0x13901360135020108013d0137013106]⟩,⟨2,3555,0x121101010001,[.raw 2 0x375ddfd 34 0x3a93b02de3a01af3901af3511280326462003e01d641a018c180adf15013d020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9633.length) := [(6479,0,0),(12927,0,1),(13400,0,2),(14196,0,3),(13344,0,4),(13695,0,5),(11821,0,6),(12865,0,7),(12904,0,8),(12438,0,9),(11664,0,10),(13082,0,11),(14031,0,12),(6462,1,1),(12933,1,2),(12913,1,3),(12933,1,4),(12934,1,5),(12930,1,6),(12942,1,7),(12907,1,8),(12945,1,9),(12939,1,10),(12935,1,11),(12934,1,12),(0xff31a,1,14),(7278,2,2),(12205,2,3),(12072,2,4),(12872,2,5),(11755,2,6),(13695,2,7),(12903,2,8),(14062,2,9),(11664,2,10),(13812,2,11),(13013,2,12),(7297,3,3),(14254,3,4),(12525,3,5),(12562,3,6),(11805,3,7),(12522,3,8),(11552,3,9),(13187,3,10),(13779,3,11),(12607,3,12),(0xcb55d,3,25),(0x2c1421,3,34),(0x6f55c,3,35),(0xfaf26,3,36),(0x292d36,3,48),(88808,3,50),(0x10adea,3,54),(0x90e43,3,58),(0x637aa,3,60),(7092,4,4),(12841,4,5),(12981,4,6),(12147,4,7),(12668,4,8),(11748,4,9),(13332,4,10),(12894,4,11),(12745,4,12),(6059,5,5),(13120,5,6),(12634,5,7),(12774,5,8),(12741,5,9),(13610,5,10),(13628,5,11),(12122,5,12),(7126,6,6),(12878,6,7),(13129,6,8),(12869,6,9),(13979,6,10),(11629,6,11),(12816,6,12),(6554,7,7),(13007,7,8),(13519,7,9),(12825,7,10),(13247,7,11),(13354,7,12),(6483,8,8),(13040,8,9),(13155,8,10),(12943,8,11),(12781,8,12),(6902,9,9),(12880,9,10),(12996,9,11),(13183,9,12),(6660,10,10),(11406,10,11),(13371,10,12),(6649,11,11),(13783,11,12),(0x4d5d8,11,35),(0x1b1bd6,11,44),(0x68d90,11,60),(5342,12,12),(74911,13,44),(0x1c15a,25,29),(37980,25,32),(0x22e4c9,25,35),(1045,25,39),(0x7e469,25,44),(0x26a1f,25,49),(0x62bfb,25,60),(0x3c338,26,34),(12856,26,35),(0x209e3,26,60),(0x44e1f,29,46),(53556,29,51),(0x2ce88,29,52),(0x18b5d,29,59),(0x32003,30,60),(0x92738,34,46),(0x6b95b,34,61),(0xd9c15,35,35),(0x2290e,35,39),(0x54a10,35,46),(0x192a03,35,48),(0x2041a8,35,53),(0x47f827,35,55),(0x1a966c,35,60),(0x21cad5,36,55),(61537,36,61),(2967,39,44),(10840,39,46),(16103,39,54),(76209,39,55),(18153,39,60),(4943,39,61),(0x9c653,44,48),(0x1f3df,44,55),(0x58fcd,44,58),(0x3abf5,44,60),(0xa0220,44,61),(0x77601,46,61),(0x7c83b,47,49),(0x2f9f4,47,51),(0xcd6e2,47,52),(72294,48,49),(0x21a7f,48,52),(0x44396,49,55),(46277,49,57),(0x1ebb3,50,50),(0x6ba8b,51,58),(0x1bf4c4,52,61),(0x8577f,53,53),(0x107a1b,55,60),(35027,58,61),(0xcc7e5,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(214,![1,0,-40,28,12,11,12,-8,7,-28,8,-8,-7]),(128,![35,0,20,37,18,-1,-40,-14,-10,-20,-27,36,12]),(3488,![27,0,-5,-11,2,-25,7,-4,-6,1,21,21,-40]),(588,![1,0,-38,31,40,-5,21,-28,-8,-29,29,-15,-9]),(681,![13,0,19,-6,2,-17,-7,-29,-10,-16,9,24,40]),(185,![1,0,27,-1,-20,-20,-4,15,-2,-30,40,7,-37]),(1779,![6,0,-15,-40,-7,-35,39,-12,12,27,14,-3,-5])]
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
theorem conclusion : AffineWireTree.Solves t9633 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9633

namespace W113Vega13.C00.N9635
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9635
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9635.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x7f77f781abcb53b0be,0x110101001112,[.raw 2 0x35ddf57 8 0x134020304013d02]⟩,⟨2,0x39bac22df62a0ec020,0x1001010110002,[.raw 2 0x1f775ff 8 0x13d020134020304]⟩,⟨2,0xbfddd0bc463259f14e,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013502]⟩,⟨2,0xf0c49b79262dd658fc,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x24e17f9ef1f8c6c85e,0x110101001102,[.raw 2 0x35ddf5f 10 0x13b020304013d020104]⟩,⟨2,0x4128ec6974c667e32c,0x2110010001111,[.raw 2 0x35f7f55 10 0x135012e012c06013202]⟩,⟨2,0x2de6a6cd14ba660dfa,0x1001210111000,[.raw 2 0x1f7757f 14 0x137013601350132012c0a013402]⟩,⟨2,0x4e2b48f8799094f902,0x211011000011,[.raw 2 0x3d75ff5 6 0x13602013502]⟩,⟨2,0x99ffe65a3de776f2ca,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13502013602]⟩,⟨2,0x2494d769a8e46fcde2,0x111021000011,[.raw 2 0x357dff5 8 0x136020137020c04]⟩,⟨2,0x19ba9c8cedd4acdcd8,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013202]⟩,⟨2,0x5177e00b8826c9edfe,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x13d02012f020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9635.length) := [(0x27ae64c73dfd78bc560,3,29),(0x3cb307a78d82ed6f878,3,48),(0x5ae96eb4eaac51d480,3,57),(0x17e5a922b05488763f8,13,34),(0xf959f48ec268ea444c,13,35),(0x57d53c42eb6e7b5b82,13,49),(0x1cb8b30e34c758205e,13,50),(0x13281f672f758b8ae8e,14,60),(0x2fb7f1d8ac151e29b08,15,44),(0x6d6e762900b76e4d8e,16,55),(0x16597581cb90492098,18,29),(0x3fc81811e2c8cf47c,18,53),(0xfd056f5bd8264afe4e,20,60),(0x16e2df4f723f61cdd62,21,44),(0xa7e30057ad1b41c84,24,36),(0x2629a4f1308fa8e9bc6,24,49),(0x74bfe7d94797b89172,24,50),(0x5e0450bed90a8ef468,24,51),(0x8f178671d7e43b8836,24,59),(0x5dfdd09b50c3236124,25,29),(0x43e58a919a487d78578,25,34),(0x176897e35d8942c93a0,25,35),(0x2da38943c896cd184,25,39),(0x139b0027fd7d55e2c60,25,44),(0x200cd4b8f0b5ecbc708,25,50),(0x2562fa21df3ae98a64,25,57),(0x155876e8e05c2ddd07c,26,34),(0x27eb14d682422c2ce0,29,33),(0x1292c24cc1e2b20ad24,29,36),(0xadf8beed96aed5ecc2,29,49),(0x1036124f6d0d797eb6c,29,59),(0x1cb3ecec0e0d8379aac,29,60),(0x855cef6ebd2e58b57a,31,44),(0x1b7d45e2c2b54c91e30,32,35),(0x38cae0dc49b59cf8294,32,36),(0x833626a8a24f721ff8,32,44),(0xa08d4cbd8a7dc220dc,32,48),(0x7b0065f736c56aa3e0,32,55),(0xcc9e6731b5030ab970,33,35),(0x1ce2e3282bf76025e7a,33,44),(0x19d7b6c5cb30995dec8,34,46),(0x2f7871da35e008ff1a6,34,53),(0x8d370c73e230edd7f42,34,55),(0x5074f9cbb18782ed7e,35,38),(0x3b49e024b178046558,35,41),(0x5a685100e6ddf1859ec,35,48),(0x3b3e6aa798f9adf0e94,35,56),(0x18b9d903c53b34830c,36,48),(0x6f44e503faf3aa957a,36,53),(0x16d83259b53ac175586,36,55),(0x1584d90c52606a20aca,36,57),(0x1ea5fe3847a3dbe4a8,38,44),(0xca5d5132a8af150e,39,39),(0xc518dcd60e5181a6f,39,47),(0x658e254ec763cdf86,39,50),(0x29013e8ee3799aed19,39,51),(0x4c703cfe971dbabdc7,39,55),(0x2efa2f0c32aca35bbd,39,60),(0x91ea737d1d0de5888,40,55),(0x300c5df015c2b3ba4e,42,44),(0x1e722e222b9b395b7b7,44,47),(0x62eeb3377492303bf9c,44,48),(0x340605b39f5eb8d0864,47,49),(0x6f8df9262cfa4842afe,47,52),(0x3a79fcd983c384614bc,47,59),(0x33b89887544dfd0f2c0,48,50),(0x19efb38b8fedd43d154,48,55),(0x1545822d0142ef7b8e4,48,59),(0x1cb87030b94f1382dd9,49,53),(0x447a223de4555cfccb5,49,58),(0x20434c92424df29d485,50,55),(0x2a8fc324b236d57218b,50,57),(0x4805259bf612ae531db,52,53),(0x6317cb76814ae0b125b,52,57),(0x8568aa06091e15fe0df,53,53),(0x26b2f705f12f32c8798,53,60),(0x1f5e0d764f05d8b197b,55,55),(0x21799fbb99f1456e205,55,59),(0x416b6e5c039eb682517,57,60),(0x18e74f46af99552f407,60,60)]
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
theorem conclusion : AffineWireTree.Solves t9635 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9635

namespace W113Vega13.C00.N9636
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9636
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9636.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xc729a54bb7aabbdd598be98,0x110102001110,[.raw 2 0x35dff57 26 0x13d02643b193a19391937193519334b2d012804266e19029315]⟩,⟨2,0x83041b71fb29a0eb376fac8,0x110101002110,[.raw 2 0x35ddfd7 6 0x13d02012d02]⟩,⟨2,0x2c343c2b82495b66e391590,0x1000210111100,[.raw 2 0x1ff755f 8 0x137020c04013102]⟩,⟨2,0x319847a0401dbaf26f165b2,0x2100100111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,0xe2f3a58a52080b43e2b4268,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13502013602]⟩,⟨2,0xa5225fd84f0fda9d85bc3f2,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0xad3174ce736c017b6902c8e,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137020c04013602]⟩,⟨2,0x64c9fbec5ff28feb2604e58,0x1001010112001,[.raw 2 0x1f775fd 6 0x12d02013d02]⟩,⟨2,0xeb20593a0eb7ee70fac166,0x20110101110,[.raw 2 0x3fd7757 16 0x13d0137012b02220801390136013506]⟩,⟨2,0x5d1a4be933f9de02dbe5de8,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013202]⟩,⟨2,0x154779e25d8d5861a602765,0x11211000011,[.raw 2 0x3d75ff5 10 0x1370131012b06013502]⟩,⟨2,0x26bed0794a7e1b9977c7886,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013502]⟩,⟨2,0x90fed993bce14aa642ec1a,0x1001210111000,[.raw 2 0x1f7757f 14 0x137013601350132012c0a013402]⟩,⟨2,0x32fdc27ef2554d1f0ff7d32,0x120100111100,[.raw 2 0x37df55f 25 0x233d0f3a14391937143546220220021d021a040d2315012b02]⟩,⟨2,0xe1c0c45c74faccad3deb92,0x1100100121100,[.raw 2 0x17df75f 12 0x13502013901370136020108]⟩,⟨2,0x29f3fa901fb4b696873fd56,0x1001012110001,[.raw 2 0x1f775fd 26 0x643b193a19391937193519334b2d012804266e19029315013d02]⟩,⟨2,0x97dbc52b2a48e47c012a708,0x120110101100,[.raw 2 0x37d775f 31 0x143d0a3b2d3a233705350533052c32220620021c041812104b190139020104]⟩,⟨2,0x9ee71ef9f123e1015290e66,0x120101001110,[.raw 2 0x37ddf57 30 0x13d02373a0191395a37232c032901fa22081a0e190816160f0e0e01c817]⟩,⟨2,0x538148772d7478afa8fdd0,0x120100101110,[.raw 2 0x37df757 23 0x13d022204053a14390f370a2b0217020f020e040d1e11]⟩,⟨2,0x1faeb50cf3c4a372db9e9ba,0x1021010110001,[.raw 2 0x1f775fd 30 0x373a0191395a37232c032901fa22081a0e190816160f0e0e01c817013d02]⟩,⟨2,0x4c1faa362afe8d1e7138e5b,0x11011200011,[.raw 2 0x3d75ff5 12 0x1370131012b022308013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9636.length) := [(0x12b44a8f05422d60aaca155a,13,44),(0x4f508524ad6de3118c4f7e4,14,14),(0x8e46cc73053285445322cfe,14,44),(0x8f7e42f21f464f0a4002ac,15,34),(0x230c9fcb056fb7ee19eff59b,15,53),(0x123d73a3a205d59531d10920,16,26),(0x70d3dc33c9f82fd45b5a32c,16,51),(0x76a63e1f40dd462ca79cec0,16,57),(0x4e60faf015f17755f0abb62,16,59),(0x3dcc7a0a4857084dacec6d0,17,29),(0x1dbdc8fee54d97fe167da145,17,53),(0x24dd8bc1636f968ba8d0054,18,29),(0x330ca7bba60016a9dd9384a6,18,53),(0x1dadf6c3da60ff47082edf3c,18,57),(0x377a11c378621d38dac17d3e,18,58),(0x392f53007b3331cc46f70d4,19,24),(0x2bf37805fcf80e6d24e6b30,19,29),(0x15805376cc2159b1e75e8c5c,19,57),(0x1ef309936e43eb05e1a1c682,20,59),(0xd31650e166d35e2d55250ee,21,44),(0x320075a9fc5d8d1d5395bbc8,23,34),(0x3c1eccb0755bf6a30172b5fc,24,34),(0xf7455db6ef8cc02a57380a8,24,49),(0xb5ffe01ba3a36e300f42206,24,50),(0x3327fb449e3cab2b9557cba0,24,51),(0x372a64fb86626fd3e75700,25,39),(0x29333e78f75435e2a38c7f6,25,43),(0x5109339cb6ef6c3d5a0d78,25,44),(0x13e9e47f6fd54d0428215c62,25,50),(0x1686535921ac00da96942a40,25,57),(0x6b48369edb930602b517e10,26,29),(0x5ffe820fd9cc5bbc1e21b8a4,26,34),(0x120237b056137a982cafb988,26,44),(0x93807b62fc6090c7059ee10,27,49),(0x1a980a7dcd4f3df682995b0c,27,58),(0x19487e8cbee464ab1175b120,27,59),(0x184dfaac5e38b2337e29077c,28,55),(0x9f980befa1040fb5adff6a8,29,29),(0x1dfef7dc0406192551bba28,29,33),(0xe76bb051f901395868bc710,29,53),(0x31984a4bd5a1093e2d12ad4,31,59),(0x3bb5468ab3d81fb2f778c324,32,36),(0x6e87ae8c934fed9f2db3cda,32,44),(0x51252190a48b3403dc31cb0,32,48),(0x2fb00e53d334d24e2d559c58,33,34),(0x92e984c1d7ad3736e603d26,33,44),(0x8748a7f677bd3d351ea364,33,57),(0x9a30251111a9499a751f440,34,38),(0x2a280e013f97c152bf23fa6,35,38),(0x6164b698817a66c175d0146,35,39),(0xd1266e7a13c350659f99a3a,35,41),(0xcdb23b98e2aaed736a69ca,36,40),(0x6ead92c557d428c5495c46a,38,44),(0x1ee401e15bccdcd39511bd1,38,50),(0x7ef1e4b66c000fa659b7570,38,61),(0x176ddf66a922dc039f32a23,39,55),(0x97633f4df963f8ee952b18,39,58),(0x2b2b1757a6549822ec692e1,39,60),(0x63e7e5f7da5c94aa36bcac0,40,44),(0x88842d8e600d3c81a7e7259,40,55),(0x181da7eacc9791821db97d2,40,57),(0x5b9673c5a7f79b594db102c,41,50),(0x1d9977bd1d913aead73251c,41,59),(0x22e52f24aa3d1d3c3e10cd2,42,55),(0x46c6b2680e05aea89e1a24,42,59),(0x48fb07ab70e3d06220a65646,44,46),(0x2b3fa5ddd943fe93c8c134ee,48,57),(0x3b6e5cae25011aee8394d231,50,55),(0x8abd9e814d1526a6381cef1,53,53),(0xccf11033d01ee8610b8e21a,56,56),(0x3a5c68942d8e1c9788b1644,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t9636 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9636

namespace W113Vega13.C00.N9637
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9637
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9637.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x386ae,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13502013602]⟩,⟨2,84281,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,39564,0x1001210111000,[.raw 2 0x1f7757f 12 0x1370132012c020b08013402]⟩,⟨2,24696,0x2110010001111,[.raw 2 0x35f7f55 10 0x135012e012c06013202]⟩,⟨2,95886,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013502]⟩,⟨2,0x3e176,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x1d5db,0x211011000011,[.raw 2 0x3d75ff5 6 0x13602013502]⟩,⟨2,45599,0x111021000011,[.raw 2 0x357dff5 10 0x1360201370135012b06]⟩,⟨2,77903,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013202]⟩,⟨2,26377,0x110210001111,[.raw 2 0x35f7f55 14 0x13701350131012e012c0a013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9637.length) := [(2172,0,0),(2589,0,1),(3629,0,2),(2089,0,3),(2868,0,4),(2453,0,5),(1491,0,6),(2351,0,7),(2380,0,8),(3227,0,9),(2242,0,10),(4065,0,11),(3093,0,12),(1570,1,1),(2328,1,2),(2568,1,3),(2555,1,4),(3016,1,5),(2871,1,6),(2952,1,7),(3012,1,8),(2720,1,9),(3309,1,10),(2682,1,11),(1918,1,12),(0x35ab5,1,34),(0x17aac0,1,35),(0x9ba78,1,55),(0x320af,1,57),(1724,2,2),(2805,2,3),(3061,2,4),(2460,2,5),(2070,2,6),(2490,2,7),(2468,2,8),(3063,2,9),(1835,2,10),(3584,2,11),(3576,2,12),(1558,3,3),(2851,3,4),(2659,3,5),(3438,3,6),(2649,3,7),(2690,3,8),(2251,3,9),(2971,3,10),(2062,3,11),(3507,3,12),(0x354bd,3,29),(0x204a23,3,48),(0x220cd,3,55),(1417,4,4),(2612,4,5),(2743,4,6),(2579,4,7),(2577,4,8),(2695,4,9),(2616,4,10),(2747,4,11),(3383,4,12),(1449,5,5),(3035,5,6),(2838,5,7),(2932,5,8),(2509,5,9),(3333,5,10),(2455,5,11),(2302,5,12),(1897,6,6),(3200,6,7),(3058,6,8),(2662,6,9),(2895,6,10),(1734,6,11),(2526,6,12),(0xc4fe6,6,44),(1336,7,7),(2822,7,8),(2155,7,9),(3681,7,10),(2262,7,11),(2680,7,12),(0x41c2eb,7,44),(1484,8,8),(2507,8,9),(3350,8,10),(2480,8,11),(2290,8,12),(973,9,9),(3641,9,10),(2878,9,11),(3289,9,12),(1243,10,10),(2643,10,11),(993,10,12),(1973,11,11),(3026,11,12),(0xbcffc,11,55),(2277,12,12),(0xb39c0,12,58),(0x67d34,13,49),(0x21fb7,13,58),(38487,14,58),(0xd311b,15,35),(0x1d5bf,15,44),(0x260b6,16,58),(87161,20,35),(0x28e18,21,44),(59176,23,35),(0xafa16,24,35),(0x2fb62,24,36),(0x67765,24,49),(0x30b31,24,58),(71950,25,32),(0x130063,25,35),(0x3e7e7,25,44),(0x7f2a3,25,49),(74270,25,51),(0x39a5c,25,58),(0x8c1cd,26,35),(0x27b1d,26,44),(0x9e2fc,28,35),(0x26e9e,29,29),(0x1d4a7,29,35),(0xf5e6d,29,36),(56968,29,48),(5449,29,57),(0x22ec6,30,44),(0x5937e,31,34),(0x9ac54,32,36),(40878,32,44),(43023,32,48),(15729,33,35),(0x3fe04,34,46),(0x1b00cf,34,51),(0x19c49,34,55),(0xd3959,34,58),(0x3f0a63,35,48),(0xfbda6,35,55),(0x162f7b,35,58),(0x1d5f6d,36,44),(0x3717ab,36,53),(0x41f7e7,36,55),(0x2db1e4,36,57),(8574,39,46),(5391,39,47),(1393,39,51),(57272,39,55),(0x68a09,44,46),(0xfbd7b,44,48),(0x1590e3,44,55),(0x5ba95,47,49),(0x3a42e,47,51),(0x2305d9,47,52),(14077,48,48),(0x1b3ba,48,53),(94764,49,57),(0xb644d,50,50),(0x20a03,50,51),(0xe8dd4,50,55),(0x2f64c,51,54),(0x7470a,53,53),(0xf4ce9,53,58),(0x1d3969,54,55),(0x13b2d9,55,55),(0x54772,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(510,![23,-13,-40,26,14,6,-4,-7,6,-28,-4,14,-3]),(36,![40,-15,33,-9,8,-15,-31,-16,-15,8,-26,34,34]),(433,![3,0,9,-15,-6,-7,6,-22,-7,-36,40,-6,19]),(427,![22,16,-5,-26,-10,6,-21,0,6,5,20,21,-40])]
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
theorem conclusion : AffineWireTree.Solves t9637 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9637

namespace W113Vega13.C00.N9638
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9638
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9638.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xf45ebc7db33f7ebac,0x1001210111000,[.raw 2 0x1f7757f 28 0x37385037503237304b2d372c01273c22141d2018141001b917013402]⟩,⟨2,0x690a7165d2d4d8da,0x110201000111,[.raw 2 0x35fdfd5 28 0x1340237385037503237304b2d372c01273c22141d2018141001b917]⟩,⟨2,0x79b6e95785ae85838,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0xc7751dbec8a53d574,0x211011000011,[.raw 2 0x3d75ff5 6 0x13602013502]⟩,⟨2,0xbb039702508f917b0,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013502]⟩,⟨2,0x8afa801ca3661b748,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x2e964d6aea8dbc984,0x2100100111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,0x9bd92e0217e5887d0,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13502013602]⟩,⟨2,0x43fb45ac19bc118de,0x1000210111100,[.raw 2 0x1ff755f 10 0x1370135012b06013102]⟩,⟨2,0x51b2471acc57fc360,0x2011010001011,[.raw 2 0x3d77f75 10 0x12c0201350132012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9638.length) := [(0x14632020b94266dde4,1,26),(0x3169df12f24cd8182,2,39),(0x1160dc3d455b29e31c,13,34),(0x7611ae6adfa83ab28,13,35),(0x2e865d64f037d0fb8,13,44),(0x112a2cce05e4b008e,13,50),(0x16da221a52f69cdb5c,13,56),(0x119a9824a9fec00574,14,50),(0x4809c046669e2ca30,15,34),(0x3850c0892c536cda66,15,44),(0xa3b6015ce908b42fe,17,50),(0x17ce197201daa29c,18,56),(0x6ad60d179bf97cd8,19,53),(0x1c899854054497eb0,19,56),(0x4da3a2c8ee28a93f8,20,46),(0x8a49a7116d8d03b6,20,47),(0xbdc6f9a52a3726aa4,20,55),(0x63812278c2fa6ed10,21,35),(0xafb8311979e68c7fe,21,52),(0xdf09ff6df5fec9d24,22,47),(0x33de0455a7d866ae68,24,34),(0x449598d942c4631e8,24,47),(0x127e073f37ed48230c,24,50),(0x333e726b51283a3f36,24,56),(0x570e9806195187332,25,29),(0xe8cce14dd15a6eee4,25,32),(0x5d22468e478e1e7254,25,35),(0x8220d54324040965c6,25,44),(0xe6c81b763462e4a5c,25,49),(0x431af4196d8d43f84e,25,50),(0x4d3a334a599d3359e,25,51),(0x4ab6f98600c85ff592,25,53),(0x1ecf6f747509bda678,26,35),(0x1195f8957de18977f6,26,44),(0x6e7b6cf027f4f826,26,50),(0xa2a4be1bf68e090b4,27,34),(0x1519631dec04fbb54,28,36),(0x772ed61e84aad0dfa,29,29),(0x516ee39064b83306e,29,33),(0x121326700628fb8b3e,29,36),(0x112a3c706edf5e53fe,29,50),(0x20434261f4d9bd6f8e,29,52),(0x3971990c5f090402f,29,53),(0xa218de6a1bbd327da,29,55),(0x18ae7ab6ef8bab5b67,29,56),(0xc02ac869f80b84870,30,35),(0x11fee8bd6b16377c00,31,44),(0x4406182e4a0d4bbcc4,32,36),(0x197fb004f618bb68c,32,46),(0x25790eb31bb9dbb4a8,32,48),(0x28252240083672924,33,33),(0x686f87fa41b7dbb87c,33,35),(0x2780cf629665cfcd3c,33,36),(0x219024fd5aa4dc3de,33,48),(0x1221ea0d1863384dd8,33,50),(0x49bf318ab943fc6c2,34,38),(0xf720a4211ec3d786,34,40),(0x112d50d412f878d9c,35,38),(0x1f2c3a9e64391d492,35,39),(0x53024edd58a482534,35,40),(0x34745a7a909081842,35,41),(0x1789a8cde64419ca52,36,51),(0x412e77952b337498c,38,44),(0x475a4769a72c31c60,38,50),(0x32b981162adbc6465,38,56),(0x3ada806c01ad8322,39,44),(0x88bbc9faf9774919,39,46),(0x19515e6b4899ac399,39,55),(0x236eff2fcca29b28d,40,44),(0x3404afb66f621ba06,40,55),(0x8703136d4d5a28ac,40,56),(0x184ae727da809a711,41,55),(0x23c864447f41bdf8b,42,55),(0x6a45599e8fba2345,42,56),(0x5749845d47b3fe3008,44,48),(0xc5e35fa1ed665de22,46,49),(0x159b821ab91e08947,47,51),(0xf0f3f0f60de210399,48,48),(0x127fa08f6cbbe62a5f,52,52),(0xc3e584ff463e4f7b78,53,53),(0x2cb1e2d586b8088268,56,56)]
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
theorem conclusion : AffineWireTree.Solves t9638 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9638

namespace W113Vega13.C00.N9643
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9643
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9643.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1e76b64b6f5ab02b4a,0x110101000211,[.raw 2 0x35ddff5 6 0x13402013b02]⟩,⟨2,0x1c1940c50ffac1b28e,0x110101020011,[.raw 2 0x35ddff5 8 0x139020104013b02]⟩,⟨2,0x32aa7abcf9b7721bba,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x174feb361da6987b04,0x1001010111200,[.raw 2 0x1f7757f 6 0x13b02013402]⟩,⟨2,0x8aff9abf7cbd9afce,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x7270ff54d5be3746a,0x110101010002,[.raw 2 0x35dddff 8 0x139020133020104]⟩,⟨2,0x49c3494bc60937ec8,0x1001010101112,[.raw 2 0x1f77757 8 0x133020104013902]⟩,⟨2,0x407668b2e93c3cf5c,0x2100100111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,0x212fe2ea3837e57366,0x110101020001,[.raw 2 0x35ddffd 8 0x13902013b020104]⟩,⟨2,0xa2de97ebe77f3ed6e,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020132020304]⟩,⟨2,0xa7d76126cec76e51a,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013202]⟩,⟨2,0x1f10cf353007e49508,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13b022404013602]⟩,⟨2,0x1c4450c4e912622646,0x211011000011,[.raw 2 0x3d75ff5 6 0x13602013502]⟩,⟨2,0x11ca3a6c151ae84674,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013502]⟩,⟨2,0x7fd87004b58a94c76,0x2110010001111,[.raw 2 0x35f7f55 10 0x135012e012c06013202]⟩,⟨2,0x1b9dfee0f2b774f642,0x111021000011,[.raw 2 0x357dff5 8 0x13602013b022404]⟩,⟨2,0x6f4126c3793fd930a,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9643.length) := [(0x11900b682b7a6410396,1,48),(0x4ace9a937ae9839d6a,1,58),(0xae66120da87a2858,3,39),(0x1b9bdecb1688045f588,3,48),(0x3c49ad1c40574b6662,3,54),(0x352b00e630ed461ac60,10,36),(0x151ef959c0c23c5dc3c,13,35),(0x8e5ba1006041861488,13,36),(0x423ea4b2f7cbd1f984,15,36),(0x65a8b8dc61210c6248,15,44),(0x11d743642f114859d6c,18,35),(0x1d14d2230f6a2025ba,18,50),(0x8beb64d3e81a3df808,20,36),(0x3500f5c29c58180aa,20,58),(0xf14af17b009726c44c,22,35),(0xd116f3b948e466bc,24,39),(0x540345f2184616d97c,25,35),(0x1dec11e037ecc8d0a,25,39),(0xb61a75a0fced6b29d0,25,44),(0x4f4e1e57e49d76ceac,25,49),(0x4a2e26dbea59031eb6,26,58),(0x37b12deb8888cee31c,29,36),(0x5a7c106ecc5e3cd0f4,29,50),(0xc1fb22b90686b5c630,30,35),(0xc945f7ea8ebdb2226,30,54),(0x511bf56c91c30e43ee,31,44),(0x17c81dbfc8a9d7bb60,32,35),(0x1d40f1ef89bfabc1924,32,36),(0x2771e0b9ad451a5fce,32,48),(0x165efd32387a29edcf8,33,35),(0x3d25df080b9aaa22ac,33,36),(0x17552b6ed8e0a80cf4,33,48),(0x608c911f50f0a2ab46,33,58),(0x45973f01bf8c4f6f46,34,46),(0x9abc96f5e359ce20e,34,48),(0xcc460fa0a239c39526,34,59),(0xd6ea9b32a89db2964,35,40),(0x108581be49ccf339b4,35,46),(0x1b39b965afc5d666a2,35,55),(0xaba80222abb2aa3f9e,36,44),(0x4512dc129895880f94,36,48),(0x12c0e7d96626204d3a,36,59),(0x30ddc01b5afd89368,39,47),(0x5a477d6a95fbd0118,39,54),(0xa193427ccdc68c572,39,59),(0x36e40b01465a294c9,40,44),(0x34e00c614df846122f,43,55),(0x75705fdb589a59301c,44,46),(0x6a91466e969c0b0e4e,44,48),(0x4ae537c53bee9265d3,44,53),(0xd4157fcfb4297242c5,44,56),(0x474d4fbde6c1dbc7b7,44,57),(0x201f5d1b9e93af1e3e,46,52),(0xc7b85cc259f60ab7e9,46,55),(0xc66b96e1cd293fbbcc,47,49),(0xeb4042e67654bbf0d8,47,51),(0x21d450a96890238092e,47,52),(0x4af9c8b5a9e5338d97,47,56),(0xe0e18d9ee0901e8c3b,48,49),(0x6f4af4ec58a85fb80,48,50),(0x1429b59e635e3dd5a71,49,54),(0x11e33ec18e17012a305,49,59),(0xa4bb90c30728272002,50,50),(0x18c771018710b6acdf,50,56),(0x1366a77aacdae963c1,50,57),(0x47d5f7baee0f7d71ed,50,58),(0x3787a04abfdc6ab4ae,51,54),(0xfad352c94199fe7b5b,52,55),(0x59fba6c75792976c30,52,57),(0xcfe1e2d374b3842c69,53,53),(0x9407d76afdb0390bbb,53,58),(0x6bd58ad6dfc630e4b5,55,55),(0xba3236269883d08076,55,57),(0x8915a0c5108693c7fe,56,57),(0x60c9eeac5187355149,57,57)]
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
theorem conclusion : AffineWireTree.Solves t9643 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9643

namespace W113Vega13.C00.N9644
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9644
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9644.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x4d25d887813fa7243a778,0x110201000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0x192675d272777ac373e24,0x110101000012,[.raw 2 0x35ddff7 17 0x13b0205390a330220041a0218020d0f0d]⟩,⟨2,0x1c50e3078a88e00b455e6,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013502]⟩,⟨2,0xf9ae3b91133cdbe103fc,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13502013602]⟩,⟨2,0x1d8530e95d451c67e961e,0x211011000011,[.raw 2 0x3d75ff5 6 0x13602013502]⟩,⟨2,0x81b63fdd909c363dfbd6,0x2100100111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,0x11e8e80317766f03c6486,0x110101010002,[.raw 2 0x35dddff 8 0x139020133020104]⟩,⟨2,0x864b80fd6993451b3590,0x1001010111102,[.raw 2 0x1f7755f 17 0x5390a330220041a0218020d0f0d013b02]⟩,⟨2,0x13382c262d3e536a39ae6,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013b02]⟩,⟨2,0x21b72fe4ea9f372af9a78,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x1d0fd500de8f2bbe693de,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020132020304]⟩,⟨2,0x6c0efbbef55a5e71fa64,0x1001010101112,[.raw 2 0x1f77757 8 0x133020104013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9644.length) := [(0x1bcd81568593a2ff86de,2,39),(0x120858c14c52aba21ad8,13,31),(0x6532be29d855ee4df8a4,14,14),(0x1caf1fda6809169893496,14,46),(0x19d27d7772262e5e9288c,14,47),(0x4d55570ef5a784d49944,14,58),(0x28c7fcd4a25754c3a7b42,15,44),(0x28e103e7b5add7ceb5f78,15,53),(0x701838db8e15b54753c4,16,32),(0x149d790f933722570e424,16,48),(0x4ce733098ac4943ada,16,58),(0x14559679cd6c9dfe6563a,17,58),(0x19ada0d4a86f3d390f116,18,48),(0x28cb89a9582557d4ea42c,19,58),(0x13a804a3ee86314e6347c,20,44),(0x15e2b07838deb3ebc907c,21,35),(0x159463a36a7fbd2acd5b4,21,43),(0xa1c1ae4a52c1ea4d4c2c2,22,46),(0x2a6a12949435f840f5210,22,47),(0x7e69d310a5bc4f804bbba,22,48),(0x14cad263f45bba5cf3e4,23,29),(0x4b1f400a718cb913675dc,23,35),(0x1c3333a33e91ee08ac642,23,44),(0x7f335d8e76c3942f5d24,23,50),(0x1d6916864a8eef03e33ac,23,54),(0x8ab33345e1a930e0b1ac,24,38),(0x5289f23d29d63c8b331c,24,39),(0x29a30cc21cc6defca544,24,40),(0x51252600e972b6b2f98dc,24,54),(0x15697f7d8f566215a499c,25,29),(0x541fa2af03d6fd6b4f4f8,25,32),(0x8a957a43b0f34f12008,25,33),(0xc022990fd2dbe7b1ef50a,25,44),(0x3ccc5a157ad55c3749f6e,25,55),(0x1ff94f5d74a15693876d18,26,35),(0x197f266a5dfa3782ff2,26,39),(0x25abd33cf0fa04d240ef4,26,44),(0x9134f32d1202b985d2a2,26,55),(0x1a1db33c82ae1eb71f29c,26,58),(0x5fa6a226cce3fd6893770,27,47),(0x2f54bb0565697eabf7e44,27,54),(0x2a7c4f219bce4abd1e08,29,31),(0x1271c0a80bcdfb285642,29,40),(0x427e00d49d5f2872aead8,29,54),(0x29c457e99340b3f1436fe,29,59),(0x62f7407f7ca81de67c54,30,44),(0x2b1c9466ccadf16d79bf0,31,44),(0x29c4a56fd1a9c5b5f9c4,32,39),(0x86517ca820e401c1b6c,32,40),(0x2be67b7517f3bf10d48d6,32,48),(0x15f714f8e3a92eac7fd640,33,35),(0x1181bd4636ddeb8b90c8c,33,46),(0x2feb9a687f769771a538,33,47),(0x9a18d854236cc2ac89a56,33,48),(0x142cf3f5f40c5ef8c176e,33,58),(0xc2a5d65516e6175abaca4,33,59),(0x292af708a80bc58969428,35,39),(0x1d751d74bfeb596c34d74,35,40),(0x8f5503aea82c49b471c0,35,41),(0xaf95b696223e15c4db48,35,42),(0x12675671db9c3a733824,38,44),(0x106ae6241c1dc15f9053,38,50),(0x5e61712daab6b1acfe1,38,51),(0x9d6a3bcec351a4a05660,38,59),(0xcb85627d8ad286b22ea,39,43),(0x615e495182c8d6c199f0,39,44),(0x33beb7b4036d0bb8806,39,46),(0x3ec6d598a4ae5f8ea041,39,48),(0x6b03eb21670d9c7c6ff,39,51),(0x4b9c2259a057f67df0df,39,57),(0x3a6d4072ae162add48a4,39,58),(0x73b8a0e38c598948c130,40,44),(0x5b1ac7c0ee6f6d62c27f,40,57),(0x95c6fb29ca2cd70851d8,41,59),(0x9758a48da6e375b6d42,42,46),(0x19485fc3560ec544495f,42,47),(0xdc2807b26f4557d609b9,47,56),(0x997dfa6621f31ba67b96d,50,50),(0x7dc5f3e327b55bafa5679,53,53),(0x4999aed5f877e47e69bbe,58,58)]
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
theorem conclusion : AffineWireTree.Solves t9644 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9644

namespace W113Vega13.C00.N9645
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9645
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9645.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2a2ff,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x347d1,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,76948,0x1001010101112,[.raw 2 0x1f77757 8 0x133020104013902]⟩,⟨2,29259,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13502013602]⟩,⟨2,0x1e030,0x211011000011,[.raw 2 0x3d75ff5 6 0x13602013502]⟩,⟨2,63116,0x2100100111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,69726,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013502]⟩,⟨2,0x1f82b,0x20110101100,[.raw 2 0x3fd775f 8 0x13a020137020404]⟩,⟨2,30948,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020132020304]⟩,⟨2,50314,0x110101010002,[.raw 2 0x35dddff 8 0x139020133020104]⟩,⟨2,39901,0x1121001010011,[.raw 2 0x177ddf5 8 0x137020404013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9645.length) := [(1913,0,0),(6137,0,1),(5210,0,2),(4854,0,3),(5162,0,4),(4989,0,5),(5344,0,6),(4918,0,7),(5028,0,8),(5341,0,9),(5604,0,10),(4838,0,11),(3925,0,12),(1660,1,1),(3275,1,2),(4156,1,3),(4562,1,4),(6253,1,5),(5413,1,6),(6661,1,7),(4052,1,8),(4620,1,9),(5233,1,10),(4065,1,11),(3644,1,12),(0x54303,1,14),(0x198a38,1,24),(0x12fe71,1,46),(7761,1,48),(0xb984d,1,57),(722,2,2),(5856,2,3),(5460,2,4),(5690,2,5),(6495,2,6),(3538,2,7),(5245,2,8),(3335,2,9),(6146,2,10),(3674,2,11),(6266,2,12),(0x79a22,2,53),(2694,3,3),(3357,3,4),(6603,3,5),(4325,3,6),(6997,3,7),(3113,3,8),(4236,3,9),(5157,3,10),(4019,3,11),(5603,3,12),(0x69af7,3,24),(0x49edb,3,25),(0x963692,3,35),(0x12221a,3,44),(0xf22e1,3,48),(2025,4,4),(5565,4,5),(5224,4,6),(6717,4,7),(4497,4,8),(5572,4,9),(4897,4,10),(4573,4,11),(3485,4,12),(2652,5,5),(4225,5,6),(4880,5,7),(3561,5,8),(4315,5,9),(4613,5,10),(5859,5,11),(5452,5,12),(2124,6,6),(4940,6,7),(5264,6,8),(5558,6,9),(4101,6,10),(6245,6,11),(4513,6,12),(1556,7,7),(4421,7,8),(3707,7,9),(5594,7,10),(5266,7,11),(5826,7,12),(3631,8,8),(6257,8,9),(4694,8,10),(4744,8,11),(4917,8,12),(2394,9,9),(5609,9,10),(4391,9,11),(5071,9,12),(0x6af67,9,25),(1906,10,10),(5782,10,11),(4917,10,12),(2067,11,11),(4411,11,12),(3060,12,12),(0x1923b,24,31),(0xe8562,24,35),(0x96462,24,36),(7090,24,39),(0x718d6,24,49),(0x56e60,24,55),(51768,25,29),(26171,25,32),(0x1598ef,25,35),(0x87946,25,44),(0x1c364,25,55),(70350,25,56),(36746,26,53),(0x20565,26,55),(48125,29,36),(0x39837,29,46),(40309,29,48),(19772,29,50),(0x8a570,29,55),(18470,29,57),(0x148331,32,36),(7111,33,48),(0x33ecf,33,55),(0x7b4ed,34,46),(0xd18b3,34,51),(0x2489a,34,56),(87375,34,58),(0x17c837,35,36),(86498,35,39),(0xdd81b,35,44),(0x76b82,35,45),(0x5c083,35,48),(0x4df6f,35,53),(0xef797,35,58),(0x18286a,36,44),(44204,36,55),(5288,39,44),(7999,39,46),(0xbeca1,44,46),(0x7c9c5,44,47),(0x10b5cc,44,48),(0xc049e,44,51),(0x27eac,44,54),(0x60321,44,58),(0x122a55,46,55),(51493,47,49),(0x7800b,47,51),(0x1b185a,47,52),(0x3e449,47,56),(16000,47,58),(0x5236f,48,49),(34249,49,50),(0x7f2b9,50,50),(0x38d2d,50,54),(74053,50,56),(67076,52,55),(0xacb10,53,53),(52622,54,58),(56949,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(60387,![1,0,4,-3,-1,-1,-1,-2,0,-1,1,-2,3]),(76,![9,-36,-40,-23,-14,18,24,1,2,-21,20,-31,9]),(567,![6,3,-10,-29,2,-28,1,0,40,36,-2,-14,-23]),(1618,![14,14,-28,17,24,-18,13,-40,13,-8,-9,9,26]),(1058,![15,-40,-39,13,3,9,9,14,2,4,-5,-7,-12]),(286,![40,-10,3,5,19,-8,-29,-15,-8,-21,-15,27,19]),(101,![20,-16,33,-28,-28,-1,-11,40,-4,24,-29,3,-8]),(434,![14,15,-11,-35,22,-8,20,-10,5,5,-3,22,-40]),(501,![5,27,-3,22,10,21,-14,27,-40,-6,4,0,-25])]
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
theorem conclusion : AffineWireTree.Solves t9645 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9645

namespace W113Vega13.C00.N9648
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9648
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9648.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x222e28645faa0,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0xb97153699b94,0x1001010201110,[.raw 2 0x1f77f57 25 0x139022d3b1e3805370536053101295a24462312200e1d4b15]⟩,⟨2,0x33e5da9fb8c50,0x2001010101110,[.raw 2 0x3f77757 10 0x13902013b0134013006]⟩,⟨2,0x34ae7ac82cbd2,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x13b02012f020304]⟩,⟨2,0xb25b2ce80ac2,0x1001010210001,[.raw 2 0x1f77dfd 21 0x13b020f3905370a3114240a2302210620021e1411]⟩,⟨2,0x2e2c0351fee1c,0x1001010110002,[.raw 2 0x1f775ff 21 0x13b020f390f3805370a3114240a230821021f2311]⟩,⟨2,0x17c93d2ed1fce,0x2100100111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,0x38391fbf74ac0,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13502013602]⟩,⟨2,0x1cff6dd4fe0fc,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020132020304]⟩,⟨2,0x13f2c661d7d8,0x110101001112,[.raw 2 0x35ddf57 21 0xf390f3805370a3114240a230821021f2311013b02]⟩,⟨2,0x1a4a829d52400,0x110101201110,[.raw 2 0x35ddf57 21 0xf3905370a3114240a2302210620021e1411013b02]⟩,⟨2,0x2c3005588d31c,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013502]⟩,⟨2,0x78675ea4d0c2,0x2110101010001,[.raw 2 0x35dddfd 10 0x13b0134013006013902]⟩,⟨2,0x15b142bfedb94,0x211011000011,[.raw 2 0x3d75ff5 6 0x13602013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9648.length) := [(0x58b5ef924c7d0,13,34),(0x33cd59bd11180,13,52),(0x1885b0602ca02,13,57),(0x96d605599dfa0,14,36),(0x5c7336ea5be78,14,57),(0x150aa600edf24,15,44),(0x11c54cd908adc,16,46),(0xe9a643d66070,18,29),(0x25bb9574e2e2e,18,48),(0x1721821a59c58,19,29),(0x8afc99802ca32,20,46),(0x9e50aa7f87f5a,22,48),(0x22cb2380f5cd0,22,59),(0x4375ec1597d6e,23,59),(0xb2e55986de8,24,31),(0x1a42bb8b2e9c00,24,34),(0xc541a7ea4ce98,24,35),(0x29919a695e1d84,24,36),(0x163171359c561a,24,49),(0x270ae1f470622,24,51),(0x78e2169689ec4,24,54),(0x5fc1309d85478,24,56),(0xa722d12b9da0,24,57),(0x135d4ec16b514,25,29),(0x568be93923320,25,44),(0x530f980b25746,25,50),(0x799cc274f364a,25,55),(0x8f90577f94c68,25,58),(0xa592e3ef18aa4,26,59),(0x34dd4684d74d8,28,59),(0x25857d71b042c,29,29),(0x6b5bcba3e2dc0,29,36),(0xa80ac53e0efe,29,48),(0x2d56c09b6c40,29,50),(0x1d02ab4215c4a,29,52),(0x681a631556130,29,55),(0x2a7c4db04368,30,32),(0x8e075830ba4fa,31,44),(0x44f850e5518b0,31,56),(0x12d8bb4266d26,31,59),(0x25bb3eae9487c,32,32),(0x3e428e6495b64,32,34),(0x8a7e7df0b78b4,32,35),(0x26ef43dd283d90,32,36),(0xa62941ad4f060,32,44),(0xded7449b82bea,32,50),(0xda382d1ed3b04,32,54),(0x418a8a0183f7a,33,48),(0x5e8b48eb51842,33,53),(0x5f4c452cd37c6,33,55),(0x3fd23bdc8e722,34,47),(0xa9962222a454,35,38),(0x8a2c61f20124c,35,48),(0x4b6840b15e1be,35,58),(0x11b43072d23e68,36,44),(0x36cfdd38577d,39,59),(0x3d6a7d9f3dc8,40,44),(0x3cd6b465d276,41,44),(0x7f7b5659946f1,44,46),(0x4d87bd3696cf8,44,58),(0x2cc080dd123248,46,52),(0x15320df6dcdb83,47,49),(0xbf1ec87d93de,47,51),(0xae1c4687d1cc,47,52),(0xc52eb4d900686,47,57),(0x7a5f56cd05ba1,48,50),(0x5c049b1a8a86b,48,55),(0xbe0cf036b6c0f,48,56),(0x35af0549dee4e,50,50),(0xf1e42d2ae9c09,50,57),(0x24c55be36693f0,53,53),(0x29544106a6ee5,53,57),(0x7fbfea2abf43d,54,54),(0x8679e3645edd3,54,56),(0x4a1ed2b8c11e9,55,58),(0xd47327c319c11,57,57),(0xe0467e11ddf75,57,58),(0xb7ce442f25b85,58,58)]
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
theorem conclusion : AffineWireTree.Solves t9648 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9648

namespace W113Vega13.C00.N9649
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9649
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9649.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x26ee4,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x1b960,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013502]⟩,⟨2,79791,0x2100100111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,0x1e594,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13502013602]⟩,⟨2,0x1c3c6,0x110101002110,[.raw 2 0x35ddfd7 6 0x13b02012d02]⟩,⟨2,39268,0x1001010112001,[.raw 2 0x1f775fd 6 0x12d02013b02]⟩,⟨2,0x3380d,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x26783,0x211011000011,[.raw 2 0x3d75ff5 6 0x13602013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9649.length) := [(4019,0,0),(7892,0,1),(8332,0,2),(7270,0,3),(7646,0,4),(7516,0,5),(7362,0,6),(7117,0,7),(7719,0,8),(7697,0,9),(7485,0,10),(7716,0,11),(8226,0,12),(3935,1,1),(8184,1,2),(7444,1,3),(7610,1,4),(7607,1,5),(7418,1,6),(7315,1,7),(7670,1,8),(7629,1,9),(7597,1,10),(7674,1,11),(8082,1,12),(0xbd40f,1,35),(4563,2,2),(6916,2,3),(7598,2,4),(7500,2,5),(6888,2,6),(6557,2,7),(7741,2,8),(7697,2,9),(7167,2,10),(7996,2,11),(8582,2,12),(0x92464,2,34),(4100,3,3),(7738,3,4),(7938,3,5),(7998,3,6),(8483,3,7),(7587,3,8),(7709,3,9),(7899,3,10),(7656,3,11),(6986,3,12),(0x58449,3,50),(3899,4,4),(7749,4,5),(7727,4,6),(7723,4,7),(7731,4,8),(7803,4,9),(7537,4,10),(7930,4,11),(7398,4,12),(0x4e9c95,4,34),(0x84cb5,4,50),(0xc1049,4,55),(3947,5,5),(7655,5,6),(8044,5,7),(7609,5,8),(7766,5,9),(7640,5,10),(7873,5,11),(7235,5,12),(4120,6,6),(8130,6,7),(7741,6,8),(7606,6,9),(8046,6,10),(7357,6,11),(7491,6,12),(4416,7,7),(7528,7,8),(7726,7,9),(8014,7,10),(7663,7,11),(6639,7,12),(3889,8,8),(7692,8,9),(7636,8,10),(7727,8,11),(7773,8,12),(3901,9,9),(7504,9,10),(7953,9,11),(7433,9,12),(4108,10,10),(7077,10,11),(7897,10,12),(4257,11,11),(7038,11,12),(4613,12,12),(0x3ce27,13,59),(4692,20,35),(0x2d062,23,35),(0x10303b,24,34),(0x9a6f4,24,35),(0x14f0e4,24,36),(0xaf651,24,44),(0x1b1e6,24,45),(0xb5ac6,24,49),(0x1ba08,24,54),(0x1e28d,24,55),(0x2d7e0,25,29),(0x279e0,25,32),(0xb7304,25,35),(0xa3c73,25,44),(0x53c78,25,55),(51216,25,58),(0x1aaea,26,48),(25099,29,29),(22640,29,35),(0x6bfe3,29,46),(0x473ff,29,50),(0x445ed,29,52),(0x45ad9,29,54),(0x38d4c,29,56),(80350,29,59),(0x94fe8,30,35),(0x31c01,32,34),(0x96ec8,32,36),(0x769da,32,44),(0x2f1e4,32,50),(97104,32,55),(0x71374,33,34),(0x5cd60,33,48),(19038,34,44),(0x25aecb,34,46),(0xe2ae8,34,48),(0x58757,34,51),(0x5888e,34,53),(6210,34,56),(0x13f66e,35,36),(0x1ba5c6,35,44),(0x1f907,35,48),(0x1493b0,35,50),(0xd9195,35,58),(0xc54d5,36,44),(0xa09ca,36,48),(0xc6b4c,36,55),(0xa898b,36,58),(2341,43,44),(0xa147f,44,44),(0x167ef1,44,46),(0x13b005,44,54),(0x57ff7,45,45),(0x3efbd,45,50),(0x1de47,46,46),(0x7215f,46,52),(0x35ea5,46,55),(0x7fced,46,57),(69461,46,58),(0x7f163,46,59),(0xe0cb0,47,52),(36867,47,55),(0x9488f,47,56),(0x2fcc2,48,50),(0x27ba7,48,56),(73250,48,59),(0x4817c,50,57),(0x460ea,53,53),(0xac6c8,53,57),(70288,55,58),(0x96b33,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1173,![20,14,40,-25,-4,-10,-18,-37,3,-2,-10,0,36]),(0x1a2db,![4,-4,-1,-2,-1,0,-2,2,1,0,1,0,0]),(0x2c927,![2,-1,-3,4,2,1,-2,-3,-2,-2,1,2,2]),(1026,![2,0,16,0,11,11,-19,0,0,13,-30,40,-32]),(515,![0,19,23,17,-23,24,-40,27,-27,-13,18,-10,-1])]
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
theorem conclusion : AffineWireTree.Solves t9649 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9649

namespace W113Vega13.C00.N9650
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9650
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9650.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x3977e,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x2c938,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013502]⟩,⟨2,0x3c50b,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,30802,0x1001210111000,[.raw 2 0x1f7757f 25 0xf3a05320a300f2c0f2419220520011d03190b181915013402]⟩,⟨2,0x25352,0x2100100111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,0x250db,0x211011000011,[.raw 2 0x3d75ff5 6 0x13602013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9650.length) := [(1557,0,0),(3054,0,1),(3019,0,2),(3120,0,3),(3108,0,4),(3124,0,5),(3139,0,6),(3181,0,7),(3153,0,8),(3122,0,9),(3132,0,10),(3082,0,11),(3074,0,12),(1335,1,1),(2386,1,2),(3375,1,3),(3014,1,4),(3320,1,5),(3325,1,6),(3524,1,7),(3344,1,8),(2976,1,9),(3240,1,10),(2954,1,11),(2717,1,12),(0x755b7,1,35),(963,2,2),(3628,2,3),(2927,2,4),(3480,2,5),(3478,2,6),(3777,2,7),(3461,2,8),(2836,2,9),(3305,2,10),(2882,2,11),(2453,2,12),(1485,3,3),(3184,3,4),(3004,3,5),(2959,3,6),(2843,3,7),(2991,3,8),(3188,3,9),(3038,3,10),(3207,3,11),(3379,3,12),(1538,4,4),(3179,4,5),(3173,4,6),(3195,4,7),(3181,4,8),(3063,4,9),(3150,4,10),(3078,4,11),(3008,4,12),(0x103627,4,32),(2316,4,33),(0x45ba1e,4,34),(0x4c431,4,44),(0x30cef4,4,50),(0x1e4b50,4,52),(0x902af,4,53),(1516,5,5),(2997,5,6),(2911,5,7),(3018,5,8),(3182,5,9),(3033,5,10),(3164,5,11),(3325,5,12),(1501,6,6),(2922,6,7),(2996,6,8),(3213,6,9),(3039,6,10),(3185,6,11),(3335,6,12),(1382,7,7),(2914,7,8),(3262,7,9),(3009,7,10),(3240,7,11),(3456,7,12),(0xc8d56,7,44),(1496,8,8),(3190,8,9),(3038,8,10),(3198,8,11),(3327,8,12),(1539,9,9),(3160,9,10),(3048,9,11),(2935,9,12),(1534,10,10),(3168,10,11),(3246,10,12),(0xd67b2,10,44),(0xaddde,10,57),(0x1ced6,10,58),(1540,11,11),(2975,11,12),(1352,12,12),(3219,13,33),(46925,13,36),(99093,13,44),(0x27a1a,13,58),(0xbe8d7,14,36),(0x47cec,14,58),(0x588b4,15,44),(54423,21,29),(0x25f77,24,29),(0x18f16a,24,34),(0xc51b5,24,35),(0x17d1be,24,36),(0x380ab,24,44),(0x37ea6,24,48),(35926,24,55),(0xf6c99,24,57),(0x16c828,24,58),(0x1d1a2,25,29),(0x431ff,25,32),(0x2853c7,25,35),(0x1c5fa5,25,44),(93777,25,50),(38753,25,55),(78382,25,56),(97651,26,29),(0x1b1ca,26,48),(42957,26,55),(65290,27,29),(19045,29,30),(18934,29,32),(0x1bfe0,29,34),(0x438a8,29,36),(0x8a1db,29,46),(5326,29,52),(0x83082,29,58),(0xe4351,32,34),(0x17fb82,32,35),(0xdd580,32,44),(72830,32,47),(0x70ce1,32,48),(0x312d6,32,57),(0x3bb8a,33,48),(0x4f077,33,50),(0x9e35e,34,45),(0x1db3b7,34,46),(0x5a542,34,48),(0x300c7b,34,53),(0x31acd,34,56),(0xbaa0b,34,58),(0x43dd85,35,36),(0x3b4657,35,44),(0x153a1d,35,57),(0x3c2851,35,58),(0x3b3da,36,46),(1994,38,58),(0x2d167,43,57),(0x153482,44,44),(0x4014a,44,46),(0x55797,44,47),(0x57bd3,45,48),(16441,45,58),(5712,46,47),(0x13f3e3,46,57),(0x13134d,47,52),(0x3201c,47,56),(0x1372d4,50,50),(0x539e4,50,57),(0x6e207,50,58),(56755,51,57),(0x3728d,53,53),(0x518d7,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2973a,![1,2,-3,4,2,-1,-1,-1,-1,-1,-4,3,1]),(1988,![3,24,40,-16,6,-12,-12,-22,-12,9,-7,8,23])]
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
theorem conclusion : AffineWireTree.Solves t9650 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9650

namespace W113Vega13.C00.N9651
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9651
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9651.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x3e21c,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x26962,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,35667,0x2100100111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,0x1a602,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,97239,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13502013602]⟩,⟨2,63695,0x1001010201101,[.raw 2 0x1f77f5d 19 0x133020a38053714240a230420021e041d0f0f]⟩,⟨2,73240,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020132020304]⟩,⟨2,0x2ff8b,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013502]⟩,⟨2,13092,0x211011000011,[.raw 2 0x3d75ff5 6 0x13602013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9651.length) := [(4972,0,0),(9924,0,1),(9938,0,2),(9921,0,3),(9955,0,4),(9924,0,5),(9914,0,6),(9939,0,7),(9912,0,8),(9938,0,9),(9900,0,10),(9914,0,11),(9959,0,12),(4968,1,1),(9908,1,2),(9939,1,3),(9939,1,4),(9960,1,5),(9918,1,6),(9933,1,7),(9930,1,8),(9952,1,9),(9912,1,10),(9912,1,11),(9945,1,12),(4944,2,2),(9983,2,3),(9907,2,4),(9971,2,5),(9980,2,6),(9935,2,7),(9942,2,8),(9927,2,9),(9928,2,10),(9936,2,11),(9937,2,12),(4948,3,3),(9940,3,4),(9907,3,5),(9952,3,6),(9916,3,7),(9981,3,8),(9896,3,9),(9967,3,10),(9973,3,11),(9922,3,12),(0x1416b4,3,32),(0x1c3779,3,34),(0x382db8,3,35),(0x98734,3,44),(0x27ab7a,3,48),(0x7ba3f,3,50),(0x40025e,3,56),(4974,4,4),(9929,4,5),(9931,4,6),(9960,4,7),(9947,4,8),(9945,4,9),(9931,4,10),(9945,4,11),(9942,4,12),(4954,5,5),(9958,5,6),(9927,5,7),(9971,5,8),(9920,5,9),(9969,5,10),(9935,5,11),(9923,5,12),(4948,6,6),(9959,6,7),(9928,6,8),(9938,6,9),(9912,6,10),(9924,6,11),(9945,6,12),(4955,7,7),(9933,7,8),(9949,7,9),(9941,7,10),(9923,7,11),(9942,7,12),(4970,8,8),(9929,8,9),(9930,8,10),(9946,8,11),(9937,8,12),(4973,9,9),(9945,9,10),(9913,9,11),(9939,9,12),(4949,10,10),(9926,10,11),(9941,10,12),(0x453ff,10,52),(4981,11,11),(9935,11,12),(4965,12,12),(0x66f5c,14,52),(0x41307,17,56),(0x34159,19,56),(35109,20,56),(0x7cb5e,22,56),(0x165e28,24,34),(0x12339f,24,36),(0x5901b,24,49),(48841,24,53),(0xec2a1,24,55),(28551,25,35),(0x468fa,25,44),(24483,25,48),(71319,25,50),(24454,26,34),(12546,29,29),(0x5f18b,29,36),(0x22fd9,29,50),(0x94d69,29,55),(0x23208,29,56),(0x291c9,31,44),(0x1cde79,32,36),(0x4a182,32,49),(49989,32,51),(0x25a7c,32,52),(41391,32,55),(0x7a4d3,32,56),(63404,33,34),(90905,33,53),(9535,33,55),(71015,33,56),(0x26fff,34,36),(0x33e0c7,34,46),(0x78aca,34,53),(0x14ec11,34,56),(0x279294,35,35),(0x1ba27e,35,44),(0x186450,35,45),(0x2f5323,35,48),(0x142037,35,50),(0xecab5,35,54),(0xe7d09,35,56),(0x441c43,36,44),(0x1eb357,36,50),(0x9821c,36,55),(12375,39,46),(2116,39,47),(29695,39,51),(0x35259,44,44),(0xc460e,44,45),(0x19ce0d,44,46),(0xfdcbd,44,48),(0x33af4,44,51),(0x77a60,44,54),(70863,45,45),(8593,45,53),(0x92210,46,49),(0x145d6b,46,52),(0x31fb4,46,55),(0x5e1b3,47,47),(0x875c3,48,49),(0x61fa6,48,51),(0x55fce,48,52),(57372,49,56),(0x69946,50,54),(0x5bd3e,50,55),(0x3194a,50,56),(0x128afa,52,55),(0xaee64,53,53),(0xa4f54,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(30748,![1,0,4,-4,2,-1,-2,-3,-1,0,3,-1,2]),(75919,![4,0,-3,2,3,-1,-2,-3,0,-2,-4,4,3]),(59421,![3,-1,0,-4,-1,0,-3,2,4,3,-2,2,-4]),(0x2a974,![2,-1,-4,-1,2,0,3,-2,-1,2,2,-1,-1])]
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
theorem conclusion : AffineWireTree.Solves t9651 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9651

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve9651 : AffineWireTree.Solves t9651 goal := N9651.conclusion
theorem solve9650 : AffineWireTree.Solves t9650 goal := N9650.conclusion
theorem solve9649 : AffineWireTree.Solves t9649 goal := N9649.conclusion
theorem solve9648 : AffineWireTree.Solves t9648 goal := N9648.conclusion
theorem solve9647 : AffineWireTree.Solves t9647 goal := AffineWireTree.combine t9647 l9647 goal solve9648 solve9649
theorem solve9646 : AffineWireTree.Solves t9646 goal := AffineWireTree.combine t9646 l9646 goal solve9647 solve9650
theorem solve9645 : AffineWireTree.Solves t9645 goal := N9645.conclusion
theorem solve9644 : AffineWireTree.Solves t9644 goal := N9644.conclusion
theorem solve9643 : AffineWireTree.Solves t9643 goal := N9643.conclusion
theorem solve9642 : AffineWireTree.Solves t9642 goal := AffineWireTree.combine t9642 l9642 goal solve9643 solve9644
theorem solve9641 : AffineWireTree.Solves t9641 goal := AffineWireTree.combine t9641 l9641 goal solve9642 solve9645
theorem solve9640 : AffineWireTree.Solves t9640 goal := AffineWireTree.combine t9640 l9640 goal solve9641 solve9646
theorem solve9639 : AffineWireTree.Solves t9639 goal := AffineWireTree.combine t9639 l9639 goal solve9640 solve9651
theorem solve9638 : AffineWireTree.Solves t9638 goal := N9638.conclusion
theorem solve9637 : AffineWireTree.Solves t9637 goal := N9637.conclusion
theorem solve9636 : AffineWireTree.Solves t9636 goal := N9636.conclusion
theorem solve9635 : AffineWireTree.Solves t9635 goal := N9635.conclusion
theorem solve9634 : AffineWireTree.Solves t9634 goal := AffineWireTree.combine t9634 l9634 goal solve9635 solve9636
theorem solve9633 : AffineWireTree.Solves t9633 goal := N9633.conclusion
theorem solve9632 : AffineWireTree.Solves t9632 goal := N9632.conclusion
theorem solve9631 : AffineWireTree.Solves t9631 goal := N9631.conclusion
theorem solve9630 : AffineWireTree.Solves t9630 goal := AffineWireTree.combine t9630 l9630 goal solve9631 solve9632
theorem solve9629 : AffineWireTree.Solves t9629 goal := AffineWireTree.combine t9629 l9629 goal solve9630 solve9633
theorem solve9628 : AffineWireTree.Solves t9628 goal := AffineWireTree.combine t9628 l9628 goal solve9629 solve9634
theorem solve9627 : AffineWireTree.Solves t9627 goal := N9627.conclusion
theorem solve9626 : AffineWireTree.Solves t9626 goal := N9626.conclusion
theorem solve9625 : AffineWireTree.Solves t9625 goal := AffineWireTree.combine t9625 l9625 goal solve9626 solve9627
theorem solve9624 : AffineWireTree.Solves t9624 goal := AffineWireTree.combine t9624 l9624 goal solve9625 solve9628
theorem solve9623 : AffineWireTree.Solves t9623 goal := AffineWireTree.combine t9623 l9623 goal solve9624 solve9637
theorem solve9622 : AffineWireTree.Solves t9622 goal := N9622.conclusion
theorem solve9621 : AffineWireTree.Solves t9621 goal := N9621.conclusion
theorem solve9620 : AffineWireTree.Solves t9620 goal := N9620.conclusion
theorem solve9619 : AffineWireTree.Solves t9619 goal := AffineWireTree.combine t9619 l9619 goal solve9620 solve9621
theorem solve9618 : AffineWireTree.Solves t9618 goal := AffineWireTree.combine t9618 l9618 goal solve9619 solve9622
theorem solve9617 : AffineWireTree.Solves t9617 goal := AffineWireTree.combine t9617 l9617 goal solve9618 solve9623
theorem solve9616 : AffineWireTree.Solves t9616 goal := AffineWireTree.combine t9616 l9616 goal solve9617 solve9638
theorem solve9615 : AffineWireTree.Solves t9615 goal := AffineWireTree.combine t9615 l9615 goal solve9616 solve9639
theorem solve9614 : AffineWireTree.Solves t9614 goal := N9614.conclusion
theorem solve9613 : AffineWireTree.Solves t9613 goal := AffineWireTree.combine t9613 l9613 goal solve9614 solve9615
theorem solve9612 : AffineWireTree.Solves t9612 goal := N9612.conclusion
theorem solve9611 : AffineWireTree.Solves t9611 goal := N9611.conclusion
theorem solve9610 : AffineWireTree.Solves t9610 goal := N9610.conclusion
theorem solve9609 : AffineWireTree.Solves t9609 goal := AffineWireTree.combine t9609 l9609 goal solve9610 solve9611
theorem solve9608 : AffineWireTree.Solves t9608 goal := AffineWireTree.combine t9608 l9608 goal solve9609 solve9612
theorem solve9607 : AffineWireTree.Solves t9607 goal := N9607.conclusion
theorem solve9606 : AffineWireTree.Solves t9606 goal := N9606.conclusion
theorem solve9605 : AffineWireTree.Solves t9605 goal := AffineWireTree.combine t9605 l9605 goal solve9606 solve9607
theorem solve9604 : AffineWireTree.Solves t9604 goal := N9604.conclusion
theorem solve9603 : AffineWireTree.Solves t9603 goal := AffineWireTree.combine t9603 l9603 goal solve9604 solve9605
theorem solve9602 : AffineWireTree.Solves t9602 goal := N9602.conclusion
theorem solve9601 : AffineWireTree.Solves t9601 goal := N9601.conclusion
theorem solve9600 : AffineWireTree.Solves t9600 goal := AffineWireTree.combine t9600 l9600 goal solve9601 solve9602
theorem solve9599 : AffineWireTree.Solves t9599 goal := AffineWireTree.combine t9599 l9599 goal solve9600 solve9603
theorem solve9598 : AffineWireTree.Solves t9598 goal := N9598.conclusion
theorem solve9597 : AffineWireTree.Solves t9597 goal := N9597.conclusion
theorem solve9596 : AffineWireTree.Solves t9596 goal := N9596.conclusion
theorem solve9595 : AffineWireTree.Solves t9595 goal := N9595.conclusion
theorem solve9594 : AffineWireTree.Solves t9594 goal := AffineWireTree.combine t9594 l9594 goal solve9595 solve9596
theorem solve9593 : AffineWireTree.Solves t9593 goal := AffineWireTree.combine t9593 l9593 goal solve9594 solve9597
theorem solve9592 : AffineWireTree.Solves t9592 goal := N9592.conclusion
theorem solve9591 : AffineWireTree.Solves t9591 goal := N9591.conclusion
theorem solve9590 : AffineWireTree.Solves t9590 goal := AffineWireTree.combine t9590 l9590 goal solve9591 solve9592
theorem solve9589 : AffineWireTree.Solves t9589 goal := AffineWireTree.combine t9589 l9589 goal solve9590 solve9593
theorem solve9588 : AffineWireTree.Solves t9588 goal := AffineWireTree.combine t9588 l9588 goal solve9589 solve9598
theorem solve9587 : AffineWireTree.Solves t9587 goal := AffineWireTree.combine t9587 l9587 goal solve9588 solve9599
theorem solve9586 : AffineWireTree.Solves t9586 goal := AffineWireTree.combine t9586 l9586 goal solve9587 solve9608
theorem solve9585 : AffineWireTree.Solves t9585 goal := N9585.conclusion
theorem solve9584 : AffineWireTree.Solves t9584 goal := N9584.conclusion
theorem solve9583 : AffineWireTree.Solves t9583 goal := N9583.conclusion
theorem solve9582 : AffineWireTree.Solves t9582 goal := AffineWireTree.combine t9582 l9582 goal solve9583 solve9584
theorem solve9581 : AffineWireTree.Solves t9581 goal := N9581.conclusion
theorem solve9580 : AffineWireTree.Solves t9580 goal := N9580.conclusion
theorem solve9579 : AffineWireTree.Solves t9579 goal := N9579.conclusion
theorem solve9578 : AffineWireTree.Solves t9578 goal := N9578.conclusion
theorem solve9577 : AffineWireTree.Solves t9577 goal := AffineWireTree.combine t9577 l9577 goal solve9578 solve9579
theorem solve9576 : AffineWireTree.Solves t9576 goal := AffineWireTree.combine t9576 l9576 goal solve9577 solve9580
theorem solve9575 : AffineWireTree.Solves t9575 goal := AffineWireTree.combine t9575 l9575 goal solve9576 solve9581
theorem solve9574 : AffineWireTree.Solves t9574 goal := AffineWireTree.combine t9574 l9574 goal solve9575 solve9582
theorem solve9573 : AffineWireTree.Solves t9573 goal := AffineWireTree.combine t9573 l9573 goal solve9574 solve9585
theorem solve9572 : AffineWireTree.Solves t9572 goal := N9572.conclusion
theorem solve9571 : AffineWireTree.Solves t9571 goal := N9571.conclusion
theorem solve9570 : AffineWireTree.Solves t9570 goal := N9570.conclusion
theorem solve9569 : AffineWireTree.Solves t9569 goal := AffineWireTree.combine t9569 l9569 goal solve9570 solve9571
theorem solve9568 : AffineWireTree.Solves t9568 goal := AffineWireTree.combine t9568 l9568 goal solve9569 solve9572
theorem solve9567 : AffineWireTree.Solves t9567 goal := N9567.conclusion
theorem solve9566 : AffineWireTree.Solves t9566 goal := AffineWireTree.combine t9566 l9566 goal solve9567 solve9568
theorem solve9565 : AffineWireTree.Solves t9565 goal := AffineWireTree.combine t9565 l9565 goal solve9566 solve9573
theorem solve9564 : AffineWireTree.Solves t9564 goal := AffineWireTree.combine t9564 l9564 goal solve9565 solve9586
theorem solve9563 : AffineWireTree.Solves t9563 goal := AffineWireTree.combine t9563 l9563 goal solve9564 solve9613
theorem solve9562 : AffineWireTree.Solves t9562 goal := N9562.conclusion
theorem solve9561 : AffineWireTree.Solves t9561 goal := N9561.conclusion
theorem solve9560 : AffineWireTree.Solves t9560 goal := AffineWireTree.combine t9560 l9560 goal solve9561 solve9562
theorem solve9559 : AffineWireTree.Solves t9559 goal := N9559.conclusion
theorem solve9558 : AffineWireTree.Solves t9558 goal := AffineWireTree.combine t9558 l9558 goal solve9559 solve9560
theorem solve9557 : AffineWireTree.Solves t9557 goal := N9557.conclusion
theorem solve9556 : AffineWireTree.Solves t9556 goal := AffineWireTree.combine t9556 l9556 goal solve9557 solve9558
theorem solve9555 : AffineWireTree.Solves t9555 goal := AffineWireTree.combine t9555 l9555 goal solve9556 solve9563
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
    have v9554 : Valid t9554 x := by
      refine push_valid 38 t9232 ⟨negLinear l9232, true⟩ x v9232 ?_
      change 0 < evalLinear (negLinear l9232) x
      rw [evalLinear_neg, e9232]
      exact neg_pos.mpr (hneg 3215 (by decide))
    have e9554 : evalLinear l9554 x = signedMass w 4781 := eval_mask w 4781 l9554 (by decide +kernel)
    have v9555 : Valid t9555 x := by
      refine push_valid 38 t9554 ⟨l9554, false⟩ x v9554 ?_
      change 0 ≤ evalLinear l9554 x
      rw [e9554]
      exact hpos 4781 (by decide)
    exact solve9555 x (fun j => hw.nonneg _) (weights_mass w hw) v9555
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1.H1 := W113Vega13.PhysicalCase.solution
