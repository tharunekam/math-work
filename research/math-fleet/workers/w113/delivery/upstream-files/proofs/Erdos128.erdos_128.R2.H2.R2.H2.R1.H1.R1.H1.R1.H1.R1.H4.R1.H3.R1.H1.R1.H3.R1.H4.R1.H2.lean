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
def t9652 := AffineClosure.negative t9554 l9554
def l9652 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t9653 := AffineClosure.positive t9652 l9652
def l9653 : Linear 13 := ![-1,-1,1,1,-1,-1,-1,1,1,-1,1,1,1]
def t9654 := AffineClosure.positive t9653 l9653
def l9654 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t9655 := AffineClosure.positive t9654 l9654
def t9656 := AffineClosure.negative t9654 l9654
def l9656 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t9657 := AffineClosure.positive t9656 l9656
def t9658 := AffineClosure.negative t9656 l9656
def t9659 := AffineClosure.negative t9653 l9653
def l9659 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t9660 := AffineClosure.positive t9659 l9659
def t9661 := AffineClosure.negative t9659 l9659
def t9662 := AffineClosure.negative t9652 l9652
def l9662 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t9663 := AffineClosure.positive t9662 l9662
def l9663 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,1,1]
def t9664 := AffineClosure.positive t9663 l9663
def l9664 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t9665 := AffineClosure.positive t9664 l9664
def l9665 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t9666 := AffineClosure.positive t9665 l9665
def l9666 : Linear 13 := ![1,-1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t9667 := AffineClosure.positive t9666 l9666
def t9668 := AffineClosure.negative t9666 l9666
def l9668 : Linear 13 := ![1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t9669 := AffineClosure.positive t9668 l9668
def t9670 := AffineClosure.negative t9668 l9668
def t9671 := AffineClosure.negative t9665 l9665
def t9672 := AffineClosure.negative t9664 l9664
def l9672 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t9673 := AffineClosure.positive t9672 l9672
def l9673 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t9674 := AffineClosure.positive t9673 l9673
def l9674 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t9675 := AffineClosure.positive t9674 l9674
def t9676 := AffineClosure.negative t9674 l9674
def t9677 := AffineClosure.negative t9673 l9673
def l9677 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t9678 := AffineClosure.positive t9677 l9677
def t9679 := AffineClosure.negative t9677 l9677
def t9680 := AffineClosure.negative t9672 l9672
def t9681 := AffineClosure.negative t9663 l9663
def l9681 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,1,-1]
def t9682 := AffineClosure.positive t9681 l9681
def l9682 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t9683 := AffineClosure.positive t9682 l9682
def l9683 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t9684 := AffineClosure.positive t9683 l9683
def l9684 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t9685 := AffineClosure.positive t9684 l9684
def t9686 := AffineClosure.negative t9684 l9684
def l9686 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t9687 := AffineClosure.positive t9686 l9686
def t9688 := AffineClosure.negative t9686 l9686
def t9689 := AffineClosure.negative t9683 l9683
def t9690 := AffineClosure.negative t9682 l9682
def t9691 := AffineClosure.negative t9681 l9681
def t9692 := AffineClosure.negative t9662 l9662
def l9692 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,1]
def t9693 := AffineClosure.positive t9692 l9692
def l9693 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t9694 := AffineClosure.positive t9693 l9693
def l9694 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t9695 := AffineClosure.positive t9694 l9694
def t9696 := AffineClosure.negative t9694 l9694
def l9696 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t9697 := AffineClosure.positive t9696 l9696
def t9698 := AffineClosure.negative t9696 l9696
def l9698 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t9699 := AffineClosure.positive t9698 l9698
def t9700 := AffineClosure.negative t9698 l9698
def t9701 := AffineClosure.negative t9693 l9693
def t9702 := AffineClosure.negative t9692 l9692
end W113Vega13.C00

namespace W113Vega13.C00.N9655
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9655
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9655.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,58595,0x1001020111000,[.raw 2 0x1f7f57f 21 0x134023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x24255,0x1001010121000,[.raw 2 0x1f7777f 10 0x1340201330202020006]⟩,⟨2,29854,0x1001010121100,[.raw 2 0x1f7775f 10 0x1340202040133020004]⟩,⟨2,35726,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,62988,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1360201340131012e06]⟩,⟨2,31304,0x1001010121001,[.raw 2 0x1f7777d 8 0x12d020133020204]⟩,⟨2,74017,0x2100100111100,[.raw 2 0x37df55f 6 0x13602012b02]⟩,⟨2,80076,0x110101020111,[.raw 2 0x35ddfd5 10 0x1330202020006013402]⟩,⟨2,56443,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013202]⟩,⟨2,17221,0x2110010001111,[.raw 2 0x35f7f55 10 0x136012e012c06013202]⟩,⟨2,98243,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c2e012a012946240a210a1f0e1b0a187811013402]⟩,⟨2,0x1a5e3,0x1001102111000,[.raw 2 0x1f5f57f 8 0x132020304012e02]⟩,⟨2,65984,0x110101020011,[.raw 2 0x35ddff5 10 0x1330200040134020204]⟩,⟨2,85253,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013602]⟩,⟨2,15724,0x211011000011,[.raw 2 0x3d75ff5 10 0x1340131012e06013602]⟩,⟨2,32515,0x2011010001011,[.raw 2 0x3d77f75 10 0x12c0201360132012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9655.length) := [(9354,0,0),(16676,0,1),(16229,0,2),(18724,0,3),(18197,0,4),(18286,0,5),(18592,0,6),(19170,0,7),(18138,0,8),(17795,0,9),(18669,0,10),(17238,0,11),(16996,0,12),(0x2c03c8,0,44),(0x16db35,0,49),(0x164bf9,0,51),(0x15f541,0,52),(9977,1,1),(19105,1,2),(17570,1,3),(18053,1,4),(17545,1,5),(18588,1,6),(16876,1,7),(17437,1,8),(18523,1,9),(18503,1,10),(18086,1,11),(19238,1,12),(9193,2,2),(18907,2,3),(18307,2,4),(17674,2,5),(18560,2,6),(17703,2,7),(17519,2,8),(17518,2,9),(18796,2,10),(17845,2,11),(18285,2,12),(0x7eb53,2,44),(0x22dee2,2,49),(0xc5521,2,54),(9247,3,3),(17926,3,4),(18205,3,5),(17711,3,6),(18335,3,7),(18268,3,8),(17719,3,9),(17381,3,10),(18700,3,11),(18559,3,12),(0x63ac4b,3,36),(0x30e341,3,53),(9081,4,4),(17810,4,5),(17952,4,6),(18202,4,7),(17743,4,8),(18435,4,9),(17531,4,10),(18512,4,11),(18674,4,12),(9270,5,5),(18195,5,6),(18475,5,7),(18537,5,8),(17898,5,9),(18639,5,10),(17460,5,11),(17324,5,12),(9195,6,6),(17396,6,7),(18281,6,8),(18118,6,9),(18270,6,10),(17983,6,11),(18617,6,12),(0xb8005,6,35),(9406,7,7),(18670,7,8),(17812,7,9),(17397,7,10),(18558,7,11),(17352,7,12),(9261,8,8),(17923,8,9),(18775,8,10),(17334,8,11),(17196,8,12),(9264,9,9),(18271,9,10),(18012,9,11),(17822,9,12),(9279,10,10),(17699,10,11),(18269,10,12),(9309,11,11),(18220,11,12),(9452,12,12),(16441,14,33),(0x5be22,18,34),(0xb6698,18,35),(0x71f5d,18,50),(0x657e7,20,35),(0x222d5,21,35),(0xb3dd8,22,35),(0x668fe,22,36),(0x1ae7e,22,46),(0x90f38,22,51),(0x3691a,22,53),(38218,23,35),(0x37f34,24,34),(975,24,36),(83377,25,32),(37137,25,35),(0x30fbe,25,44),(32649,25,50),(0xf09d5,26,35),(14627,26,53),(0x49820,29,35),(66605,29,49),(84647,29,50),(0x31079,29,54),(67303,31,34),(0x1174e1,32,36),(97297,32,44),(0x1d5c8,32,46),(0x41cda,32,49),(55764,32,51),(0x15a66f,33,35),(48196,33,44),(0x5bd4c,33,49),(93448,33,51),(0x28da1,33,53),(0x48242,33,54),(0x3d397,34,36),(15083,34,42),(81457,34,45),(0x10d580,34,52),(0xd6e41,34,53),(18808,35,38),(0x2b9c9,35,44),(0xbc148,35,50),(94307,36,36),(1732,36,39),(0xec541,36,50),(0x529c3,43,44),(0x84a41,44,45),(0xa17d9,44,46),(0xcbc40,44,50),(0x19ffb7,46,49),(0x53a7b,49,50),(0x183b12,49,51),(37076,50,50),(0x59556,50,51),(0x4ae3a,50,52),(0x6a380,51,54),(0x88620,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(190,![9,-40,-11,1,-28,27,-2,34,27,-2,20,-28,-36]),(321,![40,-16,-37,24,28,-8,13,-4,-8,-22,-5,2,-1]),(844,![19,19,-26,-40,3,3,14,-23,3,29,19,-20,-6]),(417,![17,-39,-32,-5,14,-5,-32,39,-4,19,-40,29,-23]),(514,![40,24,15,-13,24,-8,-10,-39,-1,-1,-30,33,28]),(1965,![3,6,-40,27,34,-15,16,-11,-17,-22,8,-3,-8])]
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
theorem conclusion : AffineWireTree.Solves t9655 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9655

namespace W113Vega13.C00.N9657
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9657
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9657.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x19a3e,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013202]⟩,⟨2,0x32f4b,0x1001010121000,[.raw 2 0x1f7777f 10 0x1340201330202020006]⟩,⟨2,67324,0x1001020111000,[.raw 2 0x1f7f57f 21 0x134023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,23501,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,79814,0x110010201111,[.raw 2 0x35f7f55 10 0x12e0222020306013202]⟩,⟨2,0x1a345,0x110101020011,[.raw 2 0x35ddff5 10 0x1330200040134020204]⟩,⟨2,61850,0x110101020111,[.raw 2 0x35ddfd5 10 0x1330202020006013402]⟩,⟨2,47757,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c2e012a012946240a210a1f0e1b0a187811013402]⟩,⟨2,0x1a28f,0x1021010000111,[.raw 2 0x1f77fd5 23 0x137020f3405330a310530142414230620021f021c1913]⟩,⟨2,0x2ec2b,0x1001102111000,[.raw 2 0x1f5f57f 8 0x132020304012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9657.length) := [(16383,0,0),(32399,0,1),(32572,0,2),(31922,0,3),(32048,0,4),(31296,0,5),(31813,0,6),(31301,0,7),(31296,0,8),(31794,0,9),(31183,0,10),(32753,0,11),(31690,0,12),(0x323ed4,0,34),(0x2365fe,0,44),(0x11e890,0,49),(0x1f0720,0,51),(15756,1,1),(32045,1,2),(31935,1,3),(31813,1,4),(31369,1,5),(31648,1,6),(32134,1,7),(31349,1,8),(32207,1,9),(31272,1,10),(31840,1,11),(31461,1,12),(0x2a5138,1,35),(0x56ca6,1,55),(16627,2,2),(32524,2,3),(32314,2,4),(30853,2,5),(31156,2,6),(32483,2,7),(30818,2,8),(32518,2,9),(30411,2,10),(0x13f8df,2,11),(31368,2,12),(0xc8ec2,2,34),(0x6f77e,2,44),(0x142afa,2,51),(16144,3,3),(32132,3,4),(31373,3,5),(31332,3,6),(31979,3,7),(31402,3,8),(31910,3,9),(31093,3,10),(32121,3,11),(31462,3,12),(0x635e0f,3,35),(0x9a673e,3,36),(0xb652d,3,51),(0x35db36,3,53),(16294,4,4),(31397,4,5),(31200,4,6),(31123,4,7),(31472,4,8),(31876,4,9),(31529,4,10),(32216,4,11),(31960,4,12),(15980,5,5),(31819,5,6),(31818,5,7),(31988,5,8),(31862,5,9),(32053,5,10),(30942,5,11),(32188,5,12),(16096,6,6),(31834,6,7),(31773,6,8),(31665,6,9),(32022,6,10),(31396,6,11),(31892,6,12),(16450,7,7),(31822,7,8),(31273,7,9),(31102,7,10),(32108,7,11),(30369,7,12),(15977,8,8),(31902,8,9),(32021,8,10),(30892,8,11),(32225,8,12),(15564,9,9),(31601,9,10),(32743,9,11),(31044,9,12),(0x2dcbf0,9,35),(16381,10,10),(30750,10,11),(32563,10,12),(15958,11,11),(32157,11,12),(97551,11,22),(0x30cfe,11,33),(0x519c0,11,55),(15945,12,12),(0xcf772,12,34),(0x635df,12,49),(0x264b5,16,35),(20677,17,34),(70507,17,53),(0xa68d8,18,35),(70572,18,48),(0x1b65e,18,50),(39334,18,52),(0x4a3da,21,34),(0x1b513,22,46),(0x76908,22,51),(89877,23,35),(0x8c602,24,35),(0x2e434,24,36),(0x26ec2,24,53),(0xb9b40,26,35),(0x36f9f,26,53),(0xd6840,29,35),(0x1fe10,30,35),(0x4d1e4,31,35),(58047,31,46),(0x20b6d,31,53),(0x1a54e,32,34),(0xbbde4,32,36),(15553,32,44),(20880,32,51),(94666,32,52),(0x34a5c,33,51),(0x6bc55,34,36),(0x1c6b6,34,46),(0xb8f39,34,49),(0x61248,34,50),(0x146f2a,34,53),(0x1f5c70,35,45),(0xd71ef,36,49),(0x3e251,36,50),(0x183612,36,52),(0x7a28a,36,54),(2193,39,53),(37411,39,55),(0x11b17a,44,45),(0x87dc5,44,46),(0x6707f,44,50),(0x12a462,46,49),(0x8bcb1,46,55),(0x3af02,48,49),(0x15a865,49,51),(39993,49,55),(0x74a09,50,50),(0x274e3,50,52),(0x31da8,53,54),(0x1f353,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(578,![8,-36,-9,3,-15,6,6,29,6,-1,3,-8,-40]),(4,![21,10,37,21,8,-18,-12,26,-18,20,-40,19,-11]),(64357,![2,1,1,-4,-2,0,0,-2,0,3,2,3,-2]),(1587,![11,-7,-30,-18,6,10,-19,7,10,40,-27,-23,18]),(38822,![2,1,1,0,3,-1,-1,-4,-1,1,0,2,3]),(900,![19,11,11,3,29,-10,-9,-40,-10,6,2,18,28]),(804,![26,-9,-37,40,17,-1,0,5,-1,-26,-4,-4,-7]),(391,![4,12,35,13,19,-20,-20,19,-20,0,-6,6,-40]),(83,![40,14,-3,-18,-21,-10,28,4,-10,1,-1,14,-9]),(2281,![14,-9,-8,3,2,-16,-9,25,-16,40,-22,-24,24])]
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
theorem conclusion : AffineWireTree.Solves t9657 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9657

namespace W113Vega13.C00.N9658
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9658
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9658.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x24a32,0x110101020011,[.raw 2 0x35ddff5 10 0x1330200040134020204]⟩,⟨2,2508,0x110101020111,[.raw 2 0x35ddfd5 10 0x1330202020006013402]⟩,⟨2,82946,0x1001010121000,[.raw 2 0x1f7777f 10 0x1340201330202020006]⟩,⟨2,31344,0x1001010121001,[.raw 2 0x1f7777d 8 0x12d020133020204]⟩,⟨2,0x21bf9,0x1001020111000,[.raw 2 0x1f7f57f 21 0x134023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,95102,0x100102111000,[.raw 2 0x37df57f 8 0x13702012b020204]⟩,⟨2,14604,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020137020204]⟩,⟨2,50726,0x100101211000,[.raw 2 0x37ddd7f 10 0x13702012b0222020206]⟩,⟨2,40103,0x1100102111100,[.raw 2 0x17df55f 10 0x137020c020206013602]⟩,⟨2,70530,0x110010201111,[.raw 2 0x35f7f55 10 0x12e0222020306013202]⟩,⟨2,61736,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013202]⟩,⟨2,5315,0x1011010002111,[.raw 2 0x1d77fd5 8 0x12c020204013702]⟩,⟨2,20145,0x1001102111000,[.raw 2 0x1f5f57f 8 0x132020304012e02]⟩,⟨2,8471,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013702]⟩,⟨2,15900,0x1120100111100,[.raw 2 0x17df55f 10 0x1300222020206013602]⟩,⟨2,0x1c0bb,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12b0222020206013702]⟩,⟨2,20330,0x1100120111100,[.raw 2 0x17df55f 12 0x1340224020b020208013602]⟩,⟨2,77067,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c2e012a012946240a210a1f0e1b0a187811013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9658.length) := [(14438,0,0),(0x1ac9a4,0,1),(29073,0,2),(27584,0,3),(27951,0,4),(28541,0,5),(28586,0,6),(28501,0,7),(29079,0,8),(28493,0,9),(29277,0,10),(28904,0,11),(0x10c229,0,12),(0x46e0b,0,19),(0x29cb5a,0,44),(0x234016,0,51),(13779,1,1),(28038,1,2),(28093,1,3),(27401,1,4),(28916,1,5),(28889,1,6),(30136,1,7),(28831,1,8),(28517,1,9),(29112,1,10),(27144,1,11),(27429,1,12),(0x6b794,1,53),(14120,2,2),(28641,2,3),(28279,2,4),(28789,2,5),(28792,2,6),(29212,2,7),(28657,2,8),(28461,2,9),(28722,2,10),(0x4904e8,2,11),(27997,2,12),(0x2af975,2,36),(0x9b68f,2,46),(64134,2,53),(13970,3,3),(28070,3,4),(28838,3,5),(28791,3,6),(28777,3,7),(29327,3,8),(29075,3,9),(28749,3,10),(28167,3,11),(28368,3,12),(0x932db,3,34),(0x20406b,3,53),(13858,4,4),(28982,4,5),(29013,4,6),(29497,4,7),(29243,4,8),(28917,4,9),(28793,4,10),(27555,4,11),(27830,4,12),(14316,5,5),(28613,5,6),(28060,5,7),(28661,5,8),(28518,5,9),(28508,5,10),(29358,5,11),(28718,5,12),(14318,6,6),(28053,6,7),(28677,6,8),(28512,6,9),(28498,6,10),(29386,6,11),(28725,6,12),(13902,7,7),(28061,7,8),(28907,7,9),(28528,7,10),(29132,7,11),(30183,7,12),(14186,8,8),(28232,8,9),(28351,8,10),(29677,8,11),(28642,8,12),(14394,9,9),(28384,9,10),(28076,9,11),(29172,9,12),(0x32bfb,9,34),(0x1997f2,9,36),(14351,10,10),(28908,10,11),(28691,10,12),(14379,11,11),(26391,11,12),(14291,12,12),(11465,14,46),(74145,17,34),(20615,19,50),(0x88537,22,34),(0x30837,22,46),(0x3f008,22,51),(11906,22,53),(0x399fc,24,34),(10365,25,50),(0xa73fb,26,35),(0x21629,26,53),(0x1b847,28,34),(0x1de5a,29,44),(15601,29,49),(0x472dc,31,53),(0x829ce,32,34),(0xbd0b1,32,36),(38648,32,55),(5246,33,33),(0x10fb3a,33,35),(0x76ae8,33,51),(0x55df6,33,53),(21409,33,55),(4424,34,38),(0x1dbe7d,34,44),(0x48e99,34,45),(0x1f0c1,34,52),(0x58a23,34,53),(0x81ade,34,54),(0x303251,35,36),(0xe03b3,35,51),(31640,36,39),(0xbca19,36,44),(0x104f02,36,50),(0x9ee22,36,52),(0xfaa45,36,53),(0x4b3ac,36,54),(23511,39,46),(2967,42,54),(0x58102,44,45),(0x161135,44,46),(0x43564,44,50),(0x662ad,44,51),(65133,44,53),(0x19057,44,54),(0x5bb17,45,52),(0xf9745,46,49),(98560,49,50),(0xf7fd5,49,51),(0x2b844,50,50),(81521,52,52),(0x2ca70,54,54),(0x4d99b,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(717,![2,40,16,15,32,-12,-12,-34,-16,-1,-8,36,35]),(663,![26,-18,-20,-22,-1,-3,-3,-5,1,40,-2,19,15]),(1151,![38,-17,-20,40,17,2,2,15,-27,-16,-13,-2,-4]),(7633,![2,0,0,0,-1,1,1,-2,2,-2,0,4,-4]),(1402,![17,-1,3,-4,-6,10,10,-17,16,-19,5,40,-37]),(2488,![40,35,8,-20,-19,-11,-11,14,-11,-9,23,-13,-1])]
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
theorem conclusion : AffineWireTree.Solves t9658 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9658

namespace W113Vega13.C00.N9660
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9660
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9660.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,83629,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013202]⟩,⟨2,0x2bcf3,0x1001010121000,[.raw 2 0x1f7777f 10 0x1340201330202020006]⟩,⟨2,0x2d5fe,0x1001020111000,[.raw 2 0x1f7f57f 21 0x134023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x1c0ca,0x1021010000111,[.raw 2 0x1f77fd5 23 0x136020f3405330a310530142414230620021f021c1913]⟩,⟨2,62074,0x111021000011,[.raw 2 0x357dff5 14 0x1340131012e0601340224020206]⟩,⟨2,76183,0x110101020011,[.raw 2 0x35ddff5 10 0x1330200040134020204]⟩,⟨2,68965,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13202012e020304]⟩,⟨2,0x27e1b,0x1001102111000,[.raw 2 0x1f5f57f 8 0x132020304012e02]⟩,⟨2,11774,0x120101111000,[.raw 2 0x37dd57f 23 0xf3405330a310530142414230620021f021c1913013602]⟩,⟨2,53832,0x110010201111,[.raw 2 0x35f7f55 10 0x12e0222020306013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9660.length) := [(2901,0,0),(5278,0,1),(4313,0,2),(4876,0,3),(4748,0,4),(4589,0,5),(5270,0,6),(4698,0,7),(4605,0,8),(4747,0,9),(5033,0,10),(5203,0,11),(4540,0,12),(2581,1,1),(4745,1,2),(4828,1,3),(4694,1,4),(4679,1,5),(5251,1,6),(4598,1,7),(4694,1,8),(4683,1,9),(5185,1,10),(5327,1,11),(4648,1,12),(2879,2,2),(5161,2,3),(4795,2,4),(4647,2,5),(4769,2,6),(5181,2,7),(4539,2,8),(4694,2,9),(5114,2,10),(5044,2,11),(4576,2,12),(2683,3,3),(5250,3,4),(4633,3,5),(4618,3,6),(4970,3,7),(4600,3,8),(4634,3,9),(4907,3,10),(4811,3,11),(4653,3,12),(0x330906,3,35),(0xa7c8bd,3,36),(0x4c174,3,48),(2792,4,4),(4967,4,5),(4210,4,6),(4686,4,7),(4975,4,8),(4945,4,9),(4627,4,10),(4347,4,11),(5309,4,12),(0xabe18,4,44),(2597,5,5),(4680,5,6),(4770,5,7),(5317,5,8),(5010,5,9),(4618,5,10),(4558,5,11),(5221,5,12),(2858,6,6),(4667,6,7),(4786,6,8),(4468,6,9),(5326,6,10),(5672,6,11),(4270,6,12),(2908,7,7),(4630,7,8),(4964,7,9),(4555,7,10),(4479,7,11),(4428,7,12),(2810,8,8),(4650,8,9),(4625,8,10),(4664,8,11),(4980,8,12),(2903,9,9),(4554,9,10),(4313,9,11),(5788,9,12),(2676,10,10),(5544,10,11),(4551,10,12),(2927,11,11),(4238,11,12),(0x310c6,11,17),(0x20da2,11,32),(0x1a1282,11,35),(89858,11,44),(0x96d49,11,53),(3113,12,12),(0xaeb43,12,17),(0xd7340,12,54),(0x5f60d,14,53),(0x5f279,16,34),(73139,17,35),(0x4a0f1,17,36),(0x1a1b3,17,48),(0x19279,17,51),(0x3bbaf,17,52),(63450,18,34),(0x4db9d,18,35),(0x38293,18,51),(0x385ea,18,52),(45086,19,34),(0x3a509,19,54),(0xa05e4,22,34),(0x1d92a,22,51),(0x862e3,22,52),(30548,23,34),(0x1279cf,24,35),(0x90f4f,24,36),(99081,24,52),(0xce875,25,34),(44679,26,34),(0x5b6f6,28,35),(0x1aefe,32,35),(0x144f56,32,36),(0x2a7ea,32,51),(0x116f1a,33,35),(5015,33,48),(49748,33,51),(0x2c8b8e,34,36),(26987,34,44),(0x27765,34,45),(0x1352fc,34,48),(0x68cd3,34,50),(0x8e3f6,34,53),(0x1140fa,35,49),(0xcdf19,35,52),(0x8097c,35,53),(822,36,39),(0x222120,36,44),(0x22054a,36,49),(0x3c092,36,52),(0xa4d1e,36,53),(35999,39,46),(37898,39,54),(0xf3e73,44,45),(0x1dfabd,44,46),(0x82d0d,44,48),(23626,44,50),(0x40322,44,51),(77028,46,49),(0x24382,46,53),(0x4a313,48,53),(0x20457,49,53),(0x83214,50,52),(0x130cd7,50,53),(0x82fb6,50,54),(0x63e1b,51,53),(84513,51,54),(0x4bee1,52,52),(0x20fbf,52,53),(84755,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(21199,![0,4,3,2,3,-1,-1,-3,-1,0,-2,2,3]),(25529,![4,-2,-3,-4,0,1,1,-3,1,4,-1,4,4]),(533,![25,21,4,-2,-25,-19,37,-5,-19,-19,26,40,-33]),(807,![5,13,18,35,40,-17,-17,-39,-20,-10,20,12,18]),(750,![22,13,-40,-24,-2,11,11,-37,12,22,1,4,37]),(646,![40,4,-31,16,17,-6,-6,13,-4,-10,-15,-14,-21]),(0x21854,![3,3,2,-3,-2,-1,-1,-1,-2,2,3,3,-4]),(1309,![6,-2,7,3,-5,-12,-12,21,-35,40,-7,-15,23])]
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
theorem conclusion : AffineWireTree.Solves t9660 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9660

namespace W113Vega13.C00.N9661
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9661
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9661.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,17735,0x100102111100,[.raw 2 0x37df55f 8 0x136020204012b02]⟩,⟨2,56210,0x100101211000,[.raw 2 0x37ddd7f 10 0x13602012b0222020206]⟩,⟨2,63800,0x100102111000,[.raw 2 0x37df57f 8 0x13602012b020204]⟩,⟨2,0x2a3a6,0x1001010121000,[.raw 2 0x1f7777f 10 0x1340201330202020006]⟩,⟨2,0x29b73,0x1001020111000,[.raw 2 0x1f7f57f 21 0x134023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x1b69b,0x1001102111000,[.raw 2 0x1f5f57f 8 0x132020304012e02]⟩,⟨2,21404,0x110101020011,[.raw 2 0x35ddff5 10 0x1330200040134020204]⟩,⟨2,29502,0x110101020111,[.raw 2 0x35ddfd5 10 0x1330202020006013402]⟩,⟨2,56145,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c2e012a012946240a210a1f0e1b0a187811013402]⟩,⟨2,13382,0x111021000011,[.raw 2 0x357dff5 14 0x1340131012e0601340224020206]⟩,⟨2,22484,0x1001010121001,[.raw 2 0x1f7777d 8 0x12d020133020204]⟩,⟨2,0x29e7c,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020136020204]⟩,⟨2,87751,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013202]⟩,⟨2,3827,0x110010201111,[.raw 2 0x35f7f55 10 0x12e0222020306013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9661.length) := [(12665,0,0),(25236,0,1),(25129,0,2),(25267,0,3),(25391,0,4),(25180,0,5),(25156,0,6),(25075,0,7),(24737,0,8),(25024,0,9),(25112,0,10),(24783,0,11),(25020,0,12),(0x26953,0,48),(0x869da,0,51),(0x76436,0,54),(12993,1,1),(25509,1,2),(25637,1,3),(25665,1,4),(24770,1,5),(24756,1,6),(24239,1,7),(24900,1,8),(25283,1,9),(24594,1,10),(25971,1,11),(25830,1,12),(12839,2,2),(24318,2,3),(24864,2,4),(25167,2,5),(25205,2,6),(24170,2,7),(25454,2,8),(26001,2,9),(24723,2,10),(26828,2,11),(25676,2,12),(0x7df60,2,44),(0x1b7175,2,51),(13221,3,3),(25896,3,4),(24292,3,5),(24362,3,6),(24850,3,7),(24980,3,8),(25169,3,9),(24989,3,10),(24866,3,11),(26612,3,12),(0x39268b,3,34),(12689,4,4),(24557,4,5),(24608,4,6),(24794,4,7),(25170,4,8),(25476,4,9),(24373,4,10),(25820,4,11),(26237,4,12),(12699,5,5),(25471,5,6),(25319,5,7),(25336,5,8),(25472,5,9),(25143,5,10),(25441,5,11),(24834,5,12),(12711,6,6),(25287,6,7),(25367,6,8),(25453,6,9),(25119,6,10),(25377,6,11),(24838,6,12),(13299,7,7),(25219,7,8),(24752,7,9),(25685,7,10),(23198,7,11),(24546,7,12),(12487,8,8),(24557,8,9),(25717,8,10),(24604,8,11),(24317,8,12),(12242,9,9),(25346,9,10),(24993,9,11),(24095,9,12),(12572,10,10),(25357,10,11),(25130,10,12),(33228,10,34),(13260,11,11),(24719,11,12),(0xf0b20,11,53),(12456,12,12),(0xf7339,12,24),(0x18762,12,26),(20009,12,31),(0x1fa8d1,12,44),(0xf7170,12,52),(0xd5677,12,53),(0x6a5ef,12,54),(0x1f8fd,14,14),(0x19867,14,53),(0x2662f,16,36),(0x509a6,17,36),(0x38732,17,46),(11615,18,53),(0x6344a,21,34),(0x67e2b,22,34),(0xe432a,22,36),(93470,22,46),(0x42b29,22,51),(0x56230,23,34),(0x32bcd,24,34),(0x2c93b,24,35),(0x7c322,26,34),(0x4a5e6,26,35),(0x53604,27,34),(0xa092f,29,35),(62957,29,50),(0x240d0,29,53),(24758,31,34),(0x831e3,32,34),(95171,32,36),(0x40d57,33,34),(81372,33,48),(97830,33,54),(0x107d3c,34,52),(0x7304c,34,53),(0x304cd5,35,36),(5708,35,44),(95211,35,45),(0x36c49,35,52),(0x140c33,35,54),(12724,36,39),(0x303d03,36,44),(0x1f2ed4,36,48),(0x237cbf,36,49),(0xf3ce4,36,54),(0xcd10d,44,45),(0x35ffee,44,46),(66687,44,48),(0x93de7,44,50),(0x1e6506,44,52),(29109,45,50),(0x9ddb9,46,49),(0x63ee0,46,50),(0x5257d,48,53),(0x10381f,48,54),(0x711d8,49,51),(0x4c9f2,50,52),(0x101e85,50,53),(0x76e47,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(94,![1,40,19,20,28,-16,-16,-37,-11,5,-24,31,30]),(163,![10,-9,-19,-16,-38,-6,-6,22,32,34,-34,40,26]),(20886,![1,0,3,4,-1,0,0,3,0,-3,-4,0,-1]),(20174,![1,-2,-4,4,0,0,0,0,-1,-1,1,2,-1]),(358,![40,5,-25,-1,15,5,5,11,-30,19,-25,-33,14]),(5795,![4,3,-1,0,-2,-1,-1,0,2,-3,2,0,0]),(74640,![0,1,1,3,2,0,0,-4,-1,0,1,2,1]),(1294,![2,12,12,29,22,-4,-4,-40,-13,-4,10,21,13]),(3106,![6,2,-24,-21,3,-6,-6,-10,8,32,2,1,40]),(493,![0,0,29,-38,-16,17,17,-19,4,16,-5,40,-17])]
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
theorem conclusion : AffineWireTree.Solves t9661 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9661

namespace W113Vega13.C00.N9667
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9667
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9667.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xf1a58b8484dff66,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020132020304]⟩,⟨2,0x4a691b5cf804d8,0x110021000111,[.raw 2 0x35fdfd5 10 0x12e0201380132012d06]⟩,⟨2,0x2a704a0be629c6,0x110201000111,[.raw 2 0x35fdfd5 10 0x1340201380132012d06]⟩,⟨2,0x14a147e5ce074398,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0xece9f2955df7824,0x2010010001111,[.raw 2 0x3df7f55 10 0x1370201360134013206]⟩,⟨2,0x1ce49f071ce440a,0x1020010001111,[.raw 2 0x1ff7f55 27 0x13702053905360533053205310a230a220420021d021b02180f17]⟩,⟨2,0x1f581c70b1a2c0c,0x2110010001111,[.raw 2 0x35f7f55 10 0x1370136013406013202]⟩,⟨2,0xd606441746d97e,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013202]⟩,⟨2,0xaea2024493cc766,0x1001210111000,[.raw 2 0x1f7757f 10 0x1380132012d06013402]⟩,⟨2,0x341e33d180a26b4,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x280229dd21b4cca,0x1001010121101,[.raw 2 0x1f7775d 8 0x12d020204013302]⟩,⟨2,0x521deae36d2fa0,0x110101020010,[.raw 2 0x35ddff7 8 0x13302012d020204]⟩,⟨2,0x32c759d0cec4372,0x1001021110001,[.raw 2 0x1f7d5fd 10 0x132012e012d06013802]⟩,⟨2,0xedb2e8fdb51f62,0x110210001110,[.raw 2 0x35f7f57 10 0x1380201340132012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9667.length) := [(0x2381fe2d8c45b778,2,53),(0xd41a6d460613e9b4,3,57),(0x1c61690846b66d9c,13,35),(0x4fa4072acb66970,14,26),(0x11fbd2fae6c46852,14,52),(0x1039ee61b94bf8fe,14,56),(0x63fb5ecf965b06c,15,35),(0xb7ec964c45b06c8,17,17),(0x19a9dfec31892d1a,17,51),(0xc1ad3b3871d3dc0,17,53),(0x107f43cd89e2e328,18,36),(0x1c3af1867aa0e864,18,51),(0x1720af177687a7b6,18,54),(0x2627ee4de116df8,19,19),(0x2b1cef8769c431a,19,52),(0x5e23c30360084b4,20,35),(0xcff6e5127d84972,21,51),(0x198e4f02bce9d9b8,21,56),(0x326c564339d21f9c,22,35),(0x214bac3316c91898,22,51),(0x179256f37855e3c8,23,34),(0xcab44748dbde5f4,23,57),(0x8b02f996f3d194,24,39),(0x1edb91e1d4147e76,24,53),(0x3090e1e095975ea0,24,56),(0x31d3e53d996d678,25,25),(0xc7cfcb7415e29e,25,49),(0x2a8cef2ac37dfaf2,25,57),(0x3869304bb12b6a0,26,34),(0x7d5f0bd702c84df0,26,35),(0x37816833b4db41ca,26,51),(0x5dee38b8cf04cb0,26,53),(0x260c846a7cda687e,26,54),(0x36ca798cb2da72e4,27,34),(0x110398cc811f3902,27,51),(0x805095537a4a7c,27,53),(0x1b7136ebf5763aa,27,56),(0x741c9035b9b283a,28,51),(0x11878121331989e4,28,57),(0x81fd32781920a4c,29,46),(0x2157e9b5e84a42e,29,53),(0x10b496042de9ac96,29,57),(0x7f499d50b2cee50,30,57),(0x1682148de536c20,31,36),(0xd51c34add137870,31,55),(0x1464c999d7317f32,31,57),(0x4826ecb1bb31bfc,32,32),(0xec512b9322a4974,32,44),(0x186cd5a7b3e5ffaa,32,55),(0x2ff1b9eff0a858de,32,56),(0x597cc0278f4d7298,33,34),(0x3c999d24e51d089e,33,51),(0x2d41e8c180bbfd2,33,57),(0x1bc027f49039e6c,34,38),(0x985328401b29ee,34,40),(0x1a3d55fa2cb83e8,34,42),(0x381593dff3dea4a,35,38),(0x1a79f9312ed7a5e,35,39),(0xf40a1c43d00cbe,35,40),(0x387e22fbc603098,35,41),(0x6078d6dd7ce458e0,36,44),(0x13cc7224ff4ee3d,39,56),(0x770266391689e7,42,52),(0x83d4f170372065,42,56),(0x4482952d86d7d380,44,45),(0x2003907b0f94848f,44,48),(0x3fdbc05cd6abbb11,44,54),(0xc2f6588fb6bb7ee,44,55),(0x762bed51c0418ec,44,57),(0x290195864f753123,45,57),(0xc68d8db3e8817e4,46,49),(0x1f7745a777b254b2,46,53),(0x77ce2b51f89c4c92,46,56),(0x1736f090cec7b3c8,51,57),(0x7567e2559f192800,53,53),(0x3298aa6495c27dfa,53,56),(0x18e8c555cab6151b,54,55),(0x16929c3d8e92527d,55,55)]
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
theorem conclusion : AffineWireTree.Solves t9667 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9667

namespace W113Vega13.C00.N9669
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9669
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9669.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xcde3090,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020132020304]⟩,⟨2,0xd913161,0x110021000111,[.raw 2 0x35fdfd5 10 0x12e0201380132012d06]⟩,⟨2,0x118e76fc,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x7539eb1,0x2010010001111,[.raw 2 0x3df7f55 8 0x137020132020b04]⟩,⟨2,0x215eccb,0x1001120111000,[.raw 2 0x1f5f57f 10 0x1380132012d06012e02]⟩,⟨2,0x2ab1c71,0x2101101110000,[.raw 2 0x375d5ff 8 0x132020b04013702]⟩,⟨2,0xd4ffdf,0x2110101011000,[.raw 2 0x35ddd7f 6 0x13002013a02]⟩,⟨2,0x1edf8b1,0x1011011000021,[.raw 2 0x1d75ffd 6 0x12b02013902]⟩,⟨2,0xc55095,0x100100111120,[.raw 2 0x37df55f 6 0x13902012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9669.length) := [(0x2217e,0,0),(0x445c5,0,1),(0x44b24,0,2),(0x44670,0,3),(0x44403,0,4),(0x44867,0,5),(0x4473a,0,6),(0x449dc,0,7),(0x4489d,0,8),(0x44761,0,9),(0x44a2d,0,10),(0x44419,0,11),(0x44270,0,12),(0x2226d,1,1),(0x4467b,1,2),(0x44a05,1,3),(0x44558,1,4),(0x4496f,1,5),(0x446c4,1,6),(0x448dd,1,7),(0x44980,1,8),(0x444bc,1,9),(0x4483a,1,10),(0x443c0,1,11),(0x44629,1,12),(0x22263,2,2),(0x44900,2,3),(0x445af,2,4),(0x44710,2,5),(0x449a2,2,6),(0x44860,2,7),(0x44728,2,8),(0x44571,2,9),(0x44221,2,10),(0x44797,2,11),(0x449ae,2,12),(0x21ff2,3,3),(0x44881,3,4),(0x4449f,3,5),(0x44643,3,6),(0x4456e,3,7),(0x4449c,3,8),(0x44b4d,3,9),(0x4498d,3,10),(0x44aed,3,11),(0x44504,3,12),(0x1f6fa3646,3,34),(0x7dcdbcb0,3,51),(0x43c3876,3,54),(0x127dcc5a,3,55),(0x22434,4,4),(0x446f0,4,5),(0x446d1,4,6),(0x447d1,4,7),(0x446f8,4,8),(0x4474e,4,9),(0x4492c,4,10),(0x44602,4,11),(0x44715,4,12),(0x22330,5,5),(0x44707,5,6),(0x444c3,5,7),(0x4465d,5,8),(0x44802,5,9),(0x447f0,5,10),(0x447f0,5,11),(0x44693,5,12),(0x2234a,6,6),(0x447f6,6,7),(0x446bc,6,8),(0x44723,6,9),(0x44503,6,10),(0x4487f,6,11),(0x44644,6,12),(0x41030416,6,34),(0x2229f,7,7),(0x444d1,7,8),(0x44829,7,9),(0x4439d,7,10),(0x44a17,7,11),(0x4491a,7,12),(0x22316,8,8),(0x4480a,8,9),(0x447cc,8,10),(0x447b8,8,11),(0x44699,8,12),(0x22258,9,9),(0x444c4,9,10),(0x445f4,9,11),(0x4495d,9,12),(0x22379,10,10),(0x4465e,10,11),(0x44959,10,12),(0x221d5,11,11),(0x44841,11,12),(0x2229d,12,12),(0x10b9cbe3,13,35),(0xbc3c638,16,35),(0xa9dfd9e,21,35),(0x127e6805,22,51),(0x34e66d6,22,54),(0x321b6a9,23,34),(0x63c5738,23,35),(0x631f6512,24,34),(0x1b645531,24,51),(0x48268f8,24,53),(0x495f4c3,24,55),(0xd7e7aaf,25,34),(0x114f9c00,26,34),(0x287db116,26,35),(0x1c98c7b,26,48),(0x1642a95b,28,51),(0x252136d8,29,34),(0x14ff7412,29,48),(0xbe8a8c6,29,50),(0x1053d4a9,29,55),(0x823e1b6,30,35),(0x1cd32b58,32,34),(0x3d4f03b,32,44),(0x621097b,32,51),(0x863b494,32,53),(0x126a28bb,32,54),(0x1cf81067,32,55),(0x79919fe,33,34),(0x1dc058d0,33,51),(0x9187522a,34,45),(0x2808612f,34,50),(0x279e9de,35,38),(0x3dce11d0,35,46),(0x6f958de2,35,54),(0x60bd474c,35,55),(0x3ecb9689,36,44),(0x959b5f0,36,50),(0x5024f2,39,45),(0xe6aa1039,44,45),(0x4f200728,44,46),(0x52d8d53,44,48),(0x872faf28,44,50),(0x43b43600,45,50),(0x21aea362,45,55),(0x4f6229ff,46,49),(0x1cea5e3f,48,58),(0x18631c4b,49,50),(0xd6ca31,49,51),(0x72cc9bb,49,53),(0x1ddc927b,49,54),(0x125f4fbc,50,50),(0x700c895,50,51),(0x5a0dae36,50,57),(0xa4fa9464,51,52),(0x66534388,51,58),(0x60de5227,52,53),(0x9a029db0,52,54),(0xa21c196,53,53),(0x52aca149,53,56),(0xad9c2b5,53,57),(0x820de0bc,53,58),(0x1752ef36,54,55),(0x46aa359b,54,57),(0x9bf04dc8,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(13884,![18,25,8,2,22,-18,-9,-40,-18,3,-34,34,33]),(0x6c373,![40,0,-23,1,-10,16,3,3,16,-22,-17,-1,-1]),(0x1908fe,![14,16,3,-40,-6,-2,0,-4,-2,14,11,25,-29]),(0x30ac906,![4,2,-3,-1,1,-1,1,-2,-1,0,-2,2,2]),(0x70da2,![40,19,-30,-6,10,-11,6,-23,-11,-1,-19,22,20]),(0xaec66,![40,24,-4,-31,-37,30,-15,3,30,-16,10,-10,-39]),(64568,![15,-13,-21,2,-9,12,3,29,12,-5,14,-27,-40]),(0x7521d11,![4,0,-1,-1,-1,0,3,-2,0,-2,1,0,1]),(0x530e0,![17,-5,37,-13,-22,4,8,24,4,-4,-40,19,-12]),(0xa0b47,![4,24,5,-40,-4,-6,-6,-2,-6,19,16,-1,-12]),(0x59798,![1,11,40,-36,19,-23,3,-38,-23,13,-3,34,28]),(0x518e7,![40,6,-26,-12,0,8,20,-24,8,-18,-2,18,-17]),(0xacd46,![11,0,40,-20,-20,17,-21,23,17,-9,-23,18,-30])]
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
theorem conclusion : AffineWireTree.Solves t9669 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9669

namespace W113Vega13.C00.N9670
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9670
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9670.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,60185,0x110021000111,[.raw 2 0x35fdfd5 10 0x12e0201380132012d06]⟩,⟨2,10281,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013202]⟩,⟨2,2800,0x2110010001111,[.raw 2 0x35f7f55 8 0x137020b04013202]⟩,⟨2,0x3255f,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,22901,0x1001210111000,[.raw 2 0x1f7757f 10 0x1380132012d06013402]⟩,⟨2,0x21cfd,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020132020304]⟩,⟨2,0x1ed82,0x2010010001111,[.raw 2 0x3df7f55 8 0x137020132020b04]⟩,⟨2,88955,0x120101011000,[.raw 2 0x37ddd7f 21 0x13a023c35012a012946220a200a1a0a160e157811]⟩,⟨2,88911,0x110101021000,[.raw 2 0x35ddf7f 14 0x13a02013901350132012e012d0a]⟩,⟨2,12768,0x110210001111,[.raw 2 0x35f7f55 8 0x138020004013202]⟩,⟨2,42616,0x110210001110,[.raw 2 0x35f7f57 8 0x138020132020004]⟩,⟨2,66777,0x120100111100,[.raw 2 0x37df55f 10 0x13a0222020206012b02]⟩,⟨2,32008,0x1001102111000,[.raw 2 0x1f5f57f 8 0x132020304012e02]⟩,⟨2,45902,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b02013a0222020206]⟩,⟨2,52488,0x2101101110000,[.raw 2 0x375d5ff 8 0x132020b04013702]⟩,⟨2,2400,0x1001021110001,[.raw 2 0x1f7d5fd 10 0x132012e012d06013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9670.length) := [(29162,0,0),(58320,0,1),(58263,0,2),(59118,0,3),(60112,0,4),(59510,0,5),(58251,0,6),(57486,0,7),(57733,0,8),(58569,0,9),(58115,0,10),(59330,0,11),(58921,0,12),(0xa6e29,0,51),(29240,1,1),(58361,1,2),(59020,1,3),(59564,1,4),(58988,1,5),(58621,1,6),(57852,1,7),(57837,1,8),(58751,1,9),(58243,1,10),(59296,1,11),(59007,1,12),(29059,2,2),(59137,2,3),(59507,2,4),(58905,2,5),(58810,2,6),(58079,2,7),(57630,2,8),(58938,2,9),(58260,2,10),(59277,2,11),(59022,2,12),(29174,3,3),(58372,3,4),(57902,3,5),(58663,3,6),(58558,3,7),(58925,3,8),(58507,3,9),(58507,3,10),(58744,3,11),(58875,3,12),(0xb9a68a,3,34),(0x87622,3,36),(0x20bc8e,3,51),(0x193228,3,54),(0x24ff82,3,58),(29469,4,4),(56878,4,5),(58577,4,6),(57958,4,7),(58609,4,8),(58571,4,9),(57699,4,10),(59398,4,11),(60045,4,12),(28832,5,5),(58823,5,6),(59968,5,7),(60025,5,8),(58431,5,9),(59241,5,10),(57562,5,11),(58171,5,12),(29292,6,6),(58615,6,7),(58599,6,8),(58623,6,9),(58704,6,10),(58597,6,11),(58514,6,12),(29780,7,7),(59055,7,8),(58579,7,9),(59633,7,10),(57562,7,11),(57175,7,12),(29218,8,8),(58697,8,9),(59168,8,10),(58049,8,11),(57666,8,12),(29296,9,9),(58630,9,10),(58681,9,11),(58632,9,12),(29693,10,10),(57705,10,11),(57684,10,12),(29878,11,11),(59939,11,12),(29856,12,12),(0x6e75a,18,50),(55041,18,54),(0x19482,18,58),(0x3db40,23,34),(0xbe0ec,24,35),(0x87b4e,24,36),(4009,24,39),(0x5131c,24,51),(0x1fa1a,24,55),(0x997a8,24,56),(48234,25,34),(0x2e1ba,26,54),(0x1caba,31,34),(0x98109,34,36),(0x14cda5,34,45),(0x90d96,34,49),(0xc9eac,34,57),(0x2187ef,35,36),(0xa76b8,35,43),(0xdeb70,35,47),(0x36c21,35,50),(0xf2019,35,53),(0xabfca,35,54),(0x17f396,35,55),(0xb9fcf,35,56),(0x68342,35,58),(0x772aa,36,44),(0x3542c,36,45),(0x191643,36,49),(0x26f88,36,57),(0x81861,36,58),(12907,39,45),(35933,39,53),(0xde373,44,45),(0x6fd91,44,46),(0x173755,44,50),(41381,44,53),(0x39929,44,55),(0x89ae3,44,58),(0x93ae3,45,55),(0x10b271,46,49),(0x5e3f3,46,52),(0xb7f4a,46,56),(0x975d2,46,57),(34844,49,50),(0x6c827,49,51),(0x142eda,49,53),(0x80af9,49,54),(0x3637b,50,50),(0x164082,50,57),(25418,50,58),(0x1f5ae1,51,52),(0x7c768,51,57),(0x134dd4,52,54),(0x3615a,52,56),(0x32236,53,56),(0x330ef,53,57),(0xcfaf5,54,57),(0x77457,55,55),(0x16228d,55,56),(0x8b4df,55,58),(50555,57,58),(0xa47a8,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(36274,![2,2,1,1,4,-3,0,-4,-2,0,-3,4,4]),(154,![20,17,15,6,36,-26,-2,-40,-24,1,-31,39,40]),(899,![40,-2,-23,-2,13,16,-19,-11,16,-21,-3,-9,-7]),(79198,![2,-1,-4,1,-1,-1,2,2,-1,2,-1,0,2]),(411,![17,-9,-40,13,-6,-13,20,21,-15,19,-6,-2,15]),(1715,![30,20,22,-16,-29,-40,3,15,26,-4,0,-8,10])]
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
theorem conclusion : AffineWireTree.Solves t9670 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9670

namespace W113Vega13.C00.N9671
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9671
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9671.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x67d03,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,15852,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x5caa3,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020132020304]⟩,⟨2,54118,0x2010010001111,[.raw 2 0x3df7f55 8 0x137020132020b04]⟩,⟨2,0x1e947,0x2101101110000,[.raw 2 0x375d5ff 8 0x132020b04013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9671.length) := [(2119,0,0),(4860,0,1),(4812,0,2),(4520,0,3),(4433,0,4),(4450,0,5),(4485,0,6),(4655,0,7),(4292,0,8),(4318,0,9),(4670,0,10),(4867,0,11),(4597,0,12),(2015,1,1),(3764,1,2),(5078,1,3),(4587,1,4),(4794,1,5),(4795,1,6),(4353,1,7),(4930,1,8),(4494,1,9),(4106,1,10),(4187,1,11),(4661,1,12),(4440,1,48),(1786,2,2),(5570,2,3),(4795,2,4),(4786,2,5),(4780,2,6),(3959,2,7),(4951,2,8),(4614,2,9),(4062,2,10),(4227,2,11),(4911,2,12),(1658,3,3),(4313,3,4),(4281,3,5),(4315,3,6),(4967,3,7),(4307,3,8),(4816,3,9),(5156,3,10),(4487,3,11),(3865,3,12),(0xd2088,3,35),(0x13a5ee,3,50),(0x623375,3,51),(0x47d31c,3,54),(0x219c2d,3,55),(0x2ef7cd,3,56),(2045,4,4),(4751,4,5),(4772,4,6),(4878,4,7),(4625,4,8),(4525,4,9),(5167,4,10),(4012,4,11),(3846,4,12),(0x2fa205,4,34),(2114,5,5),(4261,5,6),(4439,5,7),(4248,5,8),(4534,5,9),(4373,5,10),(5056,5,11),(4840,5,12),(2100,6,6),(4462,6,7),(4217,6,8),(4526,6,9),(4369,6,10),(4990,6,11),(4863,6,12),(2110,7,7),(4557,7,8),(4421,7,9),(3799,7,10),(4932,7,11),(5234,7,12),(2089,8,8),(4507,8,9),(4527,8,10),(5058,8,11),(4813,8,12),(2264,9,9),(4738,9,10),(4555,9,11),(4527,9,12),(1997,10,10),(4855,10,11),(5247,10,12),(1739,11,11),(3728,11,12),(1729,12,12),(0x84f83,17,34),(2699,17,48),(0x96fee,17,51),(0x89b71,17,56),(0x593b3,18,50),(0x23934,19,34),(89560,19,50),(14406,19,56),(0x3d4a7,20,34),(0x34aa6,20,54),(22427,20,56),(0x52a1b,22,51),(42613,22,54),(0x466dd,23,34),(0x2dcba,23,44),(0x6a7e0,24,34),(0x16e9ba,24,35),(30209,24,39),(19066,24,54),(0x81fa9,24,55),(0x2a999,25,35),(0x4ae46,25,44),(52498,25,50),(0x3015e,25,53),(11614,26,34),(89412,26,48),(7951,26,54),(0x30051,26,55),(19649,26,56),(68388,28,34),(0x7ef7c,29,50),(0x28f0a,29,53),(35374,30,35),(65174,30,55),(14860,32,34),(0x5bbb7,32,44),(10435,32,51),(0x5f47d,32,55),(0x81ccb,33,34),(0x4c6ba,33,51),(0x23df22,34,45),(0x1391c9,34,50),(0x1e4e93,34,51),(0x451033,35,35),(0x13ff03,35,36),(0x412922,35,44),(0x1b99be,35,45),(0xcb481,35,50),(0x1e412c,35,54),(0x30786e,36,44),(0xe2f21,36,49),(0x793e8,36,52),(6584,39,56),(0x122890,44,44),(0x977f5,44,45),(0x359f6,44,50),(0x70bb6,46,49),(0xdf3e5,46,52),(0x8b211,46,53),(46817,47,49),(0x82a18,47,52),(0x19458,49,51),(0xa6818,49,53),(0x82e6d,49,54),(0x876de,49,56),(0xd0460,50,51),(0x31353,50,54),(0x30616,51,51),(0x1e2300,51,52),(0x1888ee,51,56),(0x1b5a5e,52,53),(0x2cb8e4,52,54),(0xd4573,53,53),(13581,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(531,![17,9,-23,-23,-29,17,17,40,17,-23,-20,-16,-15]),(2807,![19,-28,-40,28,14,7,7,-20,15,4,-27,-10,17]),(774,![11,-6,-6,-13,-27,20,20,25,20,-3,16,-40,-38]),(791,![16,7,16,-40,8,-11,-11,4,-5,14,-3,1,-7])]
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
theorem conclusion : AffineWireTree.Solves t9671 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9671

namespace W113Vega13.C00.N9675
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9675
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9675.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,19050,0x110101002110,[.raw 2 0x35ddfd7 6 0x13a02012d02]⟩,⟨2,3422,0x110201000111,[.raw 2 0x35fdfd5 23 0x134020a370536053305320a2d0f2c1424021e08181e13]⟩,⟨2,53451,0x110021000111,[.raw 2 0x35fdfd5 23 0x12e020a370536053305320a2d0f2c1424021e08181e13]⟩,⟨2,0x19ccf,0x110012000111,[.raw 2 0x35f7fd5 10 0x12e02013a0132012d06]⟩,⟨2,7735,0x110012001111,[.raw 2 0x35f7f55 10 0x13a012e012d06013202]⟩,⟨2,0x20d1a,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,13329,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13a0132012d06012e02]⟩,⟨2,0x1e154,0x2110010001111,[.raw 2 0x35f7f55 6 0x13802013202]⟩,⟨2,1493,0x1012010001111,[.raw 2 0x1df7f55 10 0x13a0135012d06013702]⟩,⟨2,0x1de51,0x102101111000,[.raw 2 0x37dd57f 10 0x13a0137012d06013502]⟩,⟨2,81224,0x1001120111000,[.raw 2 0x1f5f57f 23 0xa370536053305320a2d0f2c1424021e08181e13012e02]⟩,⟨2,33297,0x1210010001111,[.raw 2 0x1df7f55 6 0x13802013702]⟩,⟨2,0x2fdbe,0x110101020001,[.raw 2 0x35ddffd 21 0x139020a3a0536053505330a23041a021904180f11]⟩,⟨2,83919,0x120101010001,[.raw 2 0x37dddfd 25 0x13902053a0f350f330f2c012728230420041a081806162d15]⟩,⟨2,21278,0x201101110000,[.raw 2 0x3f5d5ff 6 0x13702013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9675.length) := [(32051,0,0),(64062,0,1),(64113,0,2),(64250,0,3),(64071,0,4),(64492,0,5),(64350,0,6),(64717,0,7),(64467,0,8),(64300,0,9),(64658,0,10),(63977,0,11),(64005,0,12),(0x200ece,0,35),(0x202ab5,0,51),(0xcf8ca,0,54),(32027,1,1),(64157,1,2),(64244,1,3),(64025,1,4),(64500,1,5),(64372,1,6),(64755,1,7),(64509,1,8),(64290,1,9),(64698,1,10),(63941,1,11),(63955,1,12),(32113,2,2),(64339,2,3),(64096,2,4),(64426,2,5),(64361,2,6),(64646,2,7),(64433,2,8),(64271,2,9),(64599,2,10),(64068,2,11),(64060,2,12),(32173,3,3),(64271,3,4),(64295,3,5),(64316,3,6),(64379,3,7),(64328,3,8),(64290,3,9),(64374,3,10),(64337,3,11),(64273,3,12),(31997,4,4),(64537,4,5),(64390,4,6),(64752,4,7),(64529,4,8),(64303,4,9),(64699,4,10),(63908,4,11),(63866,4,12),(32095,5,5),(64263,5,6),(63975,5,7),(64197,5,8),(64353,5,9),(64021,5,10),(64584,5,11),(64564,5,12),(32147,6,6),(64204,6,7),(64291,6,8),(64338,6,9),(64223,6,10),(64388,6,11),(64406,6,12),(31872,7,7),(63998,7,8),(64308,7,9),(63801,7,10),(64866,7,11),(64918,7,12),(32088,8,8),(64332,8,9),(64040,8,10),(64599,8,11),(64591,8,12),(32169,9,9),(64307,9,10),(64268,9,11),(64260,9,12),(0xa7b57,9,34),(31931,10,10),(64841,10,11),(64821,10,12),(31898,11,11),(63760,11,12),(31883,12,12),(0x27765,16,58),(0x4fe5a,18,35),(0x22ae8,18,51),(84587,18,54),(0x32c61,18,57),(87166,19,50),(0x7dbd0,24,34),(0x8639d,24,36),(0x60c42,24,51),(0x325fe,24,52),(7904,24,56),(16762,24,58),(0x22cb4,25,50),(0x4c170,26,50),(0x4daa1,26,51),(60997,29,34),(0x2d7f7,29,35),(0x5bb91,31,35),(54615,31,57),(0x5943b,32,34),(0x70ae1,32,36),(0x88a3e,33,54),(0x117654,34,34),(0xe288e,34,35),(0x418ca,34,44),(0xed693,34,45),(0xb30cc,34,46),(0x399ac,34,53),(0xa6f96,34,54),(0x7d40b,34,55),(0xaafb9,35,36),(0x1d5dce,35,44),(0xda088,35,49),(0x4c998,35,55),(0x187671,35,56),(0x1cd2b8,35,57),(0x15b7fd,36,36),(0x2a8e45,36,44),(0x2ba54f,36,45),(0x27a2e,36,48),(0x8f888,36,51),(0x280b04,36,58),(0x2cfab,43,44),(0x6d1cb,44,44),(0x198f7,44,47),(0x6c4c5,44,50),(0x1ebdf,44,53),(0x373b4,44,54),(0x182be0,44,57),(0x10721a,45,54),(0x6eb88,46,46),(0x53aa4,46,52),(0x17e5c6,46,53),(0x51c1a,46,56),(0x37776,47,58),(0x537e2,49,53),(0x24f3c,49,57),(0x43672,50,51),(0x391fa,50,55),(0x292ea8,51,52),(0xc4551,51,55),(0x80814,52,53),(35179,53,53),(0x3908d,54,56),(86552,54,57),(0x1ebb8a,54,58),(43207,56,57),(0x163802,57,57),(0x1bc527,57,58),(0xcaa43,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(558,![23,26,18,2,29,-19,-6,-40,-19,2,-36,37,38]),(28637,![2,4,-3,-2,1,2,1,2,2,-4,-4,-2,-1])]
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
theorem conclusion : AffineWireTree.Solves t9675 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9675

namespace W113Vega13.C00.N9676
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9676
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9676.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,28373,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013202]⟩,⟨2,29957,0x110021000111,[.raw 2 0x35fdfd5 23 0x12e020a370536053305320a2d0f2c1424021e08181e13]⟩,⟨2,48068,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020132020304]⟩,⟨2,59786,0x110201000111,[.raw 2 0x35fdfd5 23 0x134020a370536053305320a2d0f2c1424021e08181e13]⟩,⟨2,18818,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,80035,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,31686,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x13a02012f020304]⟩,⟨2,0x27ecc,0x1001010120001,[.raw 2 0x1f777fd 10 0x13a0201330203020206]⟩,⟨2,69948,0x1001010110002,[.raw 2 0x1f775ff 8 0x13a020134020304]⟩,⟨2,50137,0x2110010001111,[.raw 2 0x35f7f55 6 0x13802013202]⟩,⟨2,0x1f1e5,0x1210010001111,[.raw 2 0x1df7f55 6 0x13802013702]⟩,⟨2,54551,0x1001102111000,[.raw 2 0x1f5f57f 8 0x132020304012e02]⟩,⟨2,33132,0x201101110000,[.raw 2 0x3f5d5ff 6 0x13702013802]⟩,⟨2,19381,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13202013802]⟩,⟨2,63098,0x102101111000,[.raw 2 0x37dd57f 8 0x137020304013502]⟩,⟨2,34697,0x120101111000,[.raw 2 0x37dd57f 27 0x5390f3705330530052d0f2c142414230820021e0a031e17013502]⟩,⟨2,57923,0x1021010000111,[.raw 2 0x1f77fd5 27 0x1350205390f3705330530052d0f2c142414230820021e0a031e17]⟩,⟨2,29417,0x1012010000111,[.raw 2 0x1df7fd5 8 0x135020137020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9676.length) := [(6927,0,0),(14267,0,1),(15507,0,2),(15244,0,3),(16017,0,4),(14028,0,5),(13821,0,6),(14950,0,7),(14480,0,8),(14798,0,9),(16317,0,10),(14268,0,11),(13841,0,12),(7539,1,1),(15271,1,2),(14072,1,3),(13371,1,4),(15458,1,5),(15244,1,6),(15444,1,7),(15522,1,8),(14942,1,9),(14740,1,10),(14047,1,11),(14669,1,12),(0x108100,1,35),(0x2a54e3,1,53),(0x14a4cf,1,58),(8021,2,2),(13649,2,3),(12371,2,4),(15269,2,5),(15800,2,6),(15941,2,7),(15257,2,8),(14382,2,9),(13795,2,10),(14848,2,11),(15248,2,12),(7839,3,3),(15754,3,4),(14986,3,5),(14527,3,6),(14994,3,7),(13722,3,8),(14479,3,9),(15258,3,10),(15193,3,11),(14193,3,12),(0x351500,3,34),(0x55e358,3,51),(0xd41f8,3,54),(7301,4,4),(14888,4,5),(15876,4,6),(15712,4,7),(14972,4,8),(13869,4,9),(14509,4,10),(14968,4,11),(14875,4,12),(7610,5,5),(14340,5,6),(14145,5,7),(14743,5,8),(15421,5,9),(14639,5,10),(14492,5,11),(15339,5,12),(6901,6,6),(14044,6,7),(14674,6,8),(15403,6,9),(15655,6,10),(14594,6,11),(14286,6,12),(6946,7,7),(13996,7,8),(14997,7,9),(14600,7,10),(15581,7,11),(15303,7,12),(7756,8,8),(15397,8,9),(14570,8,10),(14773,8,11),(14701,8,12),(7434,9,9),(14294,9,10),(14477,9,11),(15068,9,12),(6748,10,10),(15951,10,11),(15887,10,12),(7069,11,11),(14012,11,12),(6720,12,12),(0x195df,16,24),(0x20812,17,51),(3298,18,51),(10747,22,51),(0xf9047,24,34),(0x101eb8,24,35),(7143,24,39),(45091,24,48),(30610,24,50),(0x385b3,25,34),(58116,25,44),(0x44b4f,25,58),(0x269ea,26,34),(8280,26,39),(0x5e8f5,26,48),(0x6fe0f,26,50),(0x30c71,26,51),(0x31d94,26,53),(88238,30,44),(0x1ec97,31,34),(90498,31,44),(0x81ac6,32,34),(38914,32,51),(47463,33,51),(0x3143d,33,54),(0x174fb7,34,35),(0x853b4,34,36),(0x4a3c8,34,44),(0x179d30,34,51),(0xa3880,34,55),(0xe0908,35,44),(0x2c604a,35,51),(0x7e81c,35,53),(0xda3f0,35,54),(0x4346c,35,55),(0x182c87,36,36),(0x13267f,36,44),(0x122a44,36,46),(37081,36,47),(0x18527c,36,58),(18369,39,46),(27315,40,44),(16600,42,44),(18216,44,49),(0x9c429,44,55),(0x65062,44,57),(0x11c3ac,44,58),(18663,46,46),(0x165a20,46,53),(80688,48,54),(0x2cf4e,49,58),(0x159c83,50,51),(0xd63c8,50,55),(0x3d7059,51,52),(0xc0508,52,54),(0x1da30,52,55),(0x2ae66,52,58),(0x9a3f9,53,53),(0x22c73,53,55),(0x65011,55,57),(0x65970,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(732,![15,25,12,5,22,-14,-9,-40,-12,10,-28,31,33]),(392,![39,-7,-33,2,-40,12,39,17,10,-18,-38,15,25]),(670,![14,-26,-40,33,34,-11,-4,0,-19,-12,13,10,-7]),(1638,![20,7,-10,-40,9,27,-3,-1,-24,7,-5,26,-40]),(20,![20,-8,40,4,-9,-22,-4,26,-25,-23,8,16,-3]),(1069,![13,-8,-3,-28,14,-40,12,-9,38,-7,5,5,-12])]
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
theorem conclusion : AffineWireTree.Solves t9676 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9676

namespace W113Vega13.C00.N9678
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9678
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9678.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xee7adf5a0a807c,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0xac28acd0f893864,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x729437d5db920f0,0x110021000111,[.raw 2 0x35fdfd5 23 0x12e020a370536053305320a2d0f2c1424021e08181e13]⟩,⟨2,0xcff51c93f132a70,0x1001210111000,[.raw 2 0x1f7757f 23 0xa370536053305320a2d0f2c1424021e08181e13013402]⟩,⟨2,0x2db50af87e1d24,0x1210010001111,[.raw 2 0x1df7f55 6 0x13802013702]⟩,⟨2,0xd60c899be80c15c,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x8c4af0d84b17084,0x1001010101120,[.raw 2 0x1f7775f 8 0x139020133020004]⟩,⟨2,0x7df9d69afa06c,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013202]⟩,⟨2,0x462c1d1c4d1eb38,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x13526bcf119ddd0,0x110101010021,[.raw 2 0x35dddfd 8 0x133020004013902]⟩,⟨2,0xaebcf1a88d89678,0x2100100111100,[.raw 2 0x37df55f 6 0x13a02012b02]⟩,⟨2,0x4f295d52732afd0,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13a020137012e012c06]⟩,⟨2,0x1e8ad0005ee1d0c,0x120101111000,[.raw 2 0x37dd57f 23 0xf3705330530052d0f2c142414230820021f1913013502]⟩,⟨2,0x5c68cdd7063f848,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013a02]⟩,⟨2,0xc06a8029e6404b4,0x211011000011,[.raw 2 0x3d75ff5 10 0x137012e012c06013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9678.length) := [(0x3ed446a3e4c7880,14,34),(0xe3a7edf48280d2c,14,51),(0x30aafe66775f111e,15,44),(0x701ae4017b553c0,16,57),(0x93406c0ce4caec8,17,51),(0x36eeefaf1d46f28,18,25),(0x123b830678cacebc,18,51),(0x8cd4b7959ee6864,18,58),(0x124cd259a386668,19,25),(0x137aa7d82f66bf88,19,35),(0xf9478aec54e9400,23,36),(0x1f66b278c0f791f0,23,44),(0x6545bcfcd39ef970,24,34),(0x40c44dba2551478,24,36),(0xa179924c5c777c,24,39),(0x18e5f73d103144c,24,42),(0x12d0f73d3d661aac,24,44),(0xc4c95e16a1a3f1c,24,47),(0x324515fe9b5a6168,24,55),(0x4f6e24b8396e9a00,25,35),(0x64d8a0de2e95877a,25,44),(0x12e035db5d8ccec,25,49),(0x12928f892c39c1c0,25,50),(0xb4f0b81e07c384c,25,58),(0x72d4abd303104040,26,35),(0xb2b10754644c080,26,36),(0x76d7bb722c09e4a,26,44),(0x59a71f8462ac5ec,26,51),(0xbd1033bf3c76cd0,27,34),(0x12d7d1aad83d3878,27,36),(0xdb0e7ebb251038,28,36),(0xc612433edcb7d04,29,50),(0xc3a7bb08542825c,29,51),(0xa916c0b729423f4,29,52),(0x221c7ee7cf3baa00,29,55),(0x20cdbc26fba3562,30,44),(0xeddc829e1cb600,31,36),(0x854e60158c5d7688,32,35),(0xd8aa88ee48618bc0,32,36),(0x7ee7a088fe4cc0,32,39),(0x18a056ffab0cd7fc,32,43),(0x303a7533e4138bdc,32,44),(0xe27f832d6d63864,32,50),(0xf708b3e04307db4,32,55),(0x190656ba618778f0,33,35),(0x9a47633fd9092dc,33,48),(0x87cd5cf3c415fbc,33,50),(0x1e503abc69ca1dd0,33,51),(0x23f9e931b6ebd298,33,58),(0x3235130ff2876410,34,46),(0xf9795dfa423295c,34,53),(0x318a5d57835e0e4,35,38),(0x2fa8f996c7fa908,35,39),(0x1c469df79455974,35,40),(0x16df7a7baa95ac4,35,41),(0x644bb653171135fc,35,48),(0x1f7a50f1fc25caa,38,44),(0x21fa7de3d5b90de,39,46),(0x11f6213d68225e6,39,57),(0xd9b9d088e7b782,40,55),(0x10f84c9141e10320,43,57),(0x20f509e9907704d6,44,44),(0x40531f5c97bc3deb,44,45),(0x9d768c3ac73b27f,44,48),(0x1b317fb8f0c41b0a,45,55),(0x8d900f6878541f06,46,49),(0x414c088660c1704c,46,55),(0xa43939d6d60f2c,46,57),(0x726022b03e0800a,48,57),(0x40fadeb211fd8922,50,50),(0x965a46b06303df4,51,52),(0x4009eb8186365406,51,53),(0x144b83bb9a2d6a34,52,52),(0x5fcdbe91be3d6594,52,53),(0x1ab8800cf5f63204,52,58),(0x1c2d622b5e0c56f4,55,55),(0x7d91d4d75c1d979c,58,58)]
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
theorem conclusion : AffineWireTree.Solves t9678 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9678

namespace W113Vega13.C00.N9679
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9679
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9679.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x346beb842fced62628,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020132020304]⟩,⟨2,0x695992cdfaaa1f2a30,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x355a0c96ab2d2866d8,0x110021000111,[.raw 2 0x35fdfd5 23 0x12e020a370536053305320a2d0f2c1424021e08181e13]⟩,⟨2,0x1d19568e92186560f2,0x2110010001111,[.raw 2 0x35f7f55 6 0x13802013202]⟩,⟨2,0x33b7e3e372a6f580ae,0x1210010001111,[.raw 2 0x1df7f55 6 0x13802013702]⟩,⟨2,0x2dbb6608bed807c9dc,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x8f09860df2b7bac9fe,0x1001210111000,[.raw 2 0x1f7757f 23 0xa370536053305320a2d0f2c1424021e08181e13013402]⟩,⟨2,0x181c973a11f881a6b8,0x1012010000111,[.raw 2 0x1df7fd5 8 0x135020137020304]⟩,⟨2,0x16409264c440c6c72e,0x1001010101120,[.raw 2 0x1f7775f 8 0x139020133020004]⟩,⟨2,0x65f34b2f5e9b779468,0x11021000011,[.raw 2 0x3d7dff5 10 0x13a0201360224020206]⟩,⟨2,0x850c4e5a495a9d5304,0x21011000011,[.raw 2 0x3f75ff5 10 0x13a0201300222020206]⟩,⟨2,0x16edb61dd9c081ddee,0x110101010021,[.raw 2 0x35dddfd 8 0x133020004013902]⟩,⟨2,0x123c5dee0875a4268c,0x120101111000,[.raw 2 0x37dd57f 23 0x53a0537053605330a2c14240a23082002121413013502]⟩,⟨2,0x16ab8168d4f237f0b8,0x102101111000,[.raw 2 0x37dd57f 8 0x137020304013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9679.length) := [(0x1cd5e11fcd14e39230c,15,34),(0x141b7a075fc7c185860,15,36),(0x53408fbf19f5d06046,15,56),(0x9a48ebf177a829779c,17,51),(0x18cd3822ad61e6150c,18,18),(0x5967e5ac180a53b164,18,25),(0xfb676948e338ad7560,18,35),(0xcc290345a24e97d0e,18,45),(0xc2b2e7512ee53b44ae,18,51),(0x35ddcaf3c80513830,19,19),(0x898f4b92dd67367f0e,19,52),(0x7728f1064c07c312e4,20,36),(0x63a33d3ce9d2ee51dc,22,35),(0x228c1d91a492755486c,24,34),(0xe430516aed67124000,24,53),(0x1dc65f2154aba65fc8,25,29),(0x1024fdd473c63148630,25,34),(0x2b2948c8fb884e0a9b4,25,35),(0x1df7a709d28540d1fc0,25,44),(0x4a97391b225e6a9ed6,25,48),(0x60e1f7fa5ee09067fc,25,50),(0x3c671c229406f9e576,25,52),(0x80ce75bb299bc3f24,25,53),(0x1314daaf9e66589c3a6,26,34),(0x1780e2653754267d9f6,26,50),(0x1d20d30091e0fdf58da,26,51),(0x6f27e67a988ef45d70,26,53),(0x47ece9af6d085b4c42,26,54),(0x1105f442a5f4d4a1830,26,56),(0x1c7229f1dddea05378,28,35),(0x311d483e8d14c07ee0,28,36),(0x76213c181e01986218,29,46),(0xe3ba1a4b8a196c706c,29,55),(0x1443e0dcc2850c6d8a8,31,34),(0x2f853695f818f094cdc,32,35),(0x352b471f793f453446c,32,36),(0x2edb46f7421ba02300,32,44),(0x155261e583d7ba52e80,32,51),(0xde77d50229395cc106,32,56),(0x23c991951d24077d9a4,33,35),(0x120c945eab5d3c5a9a,33,48),(0x5ec125958f99dc4390,33,51),(0x6a3e09c3f9660af5de,33,56),(0x3f35311ef109d63ef,34,40),(0x14060b9056f0f2fa1e,34,42),(0x2199f727e3e311b0a1f,34,45),(0x54c92e8925a6196779a,34,46),(0x99fcb1ce1f19bd4b2,34,54),(0x867fbac547a089116,35,39),(0x284d384b1dbbc063334,35,44),(0xc80a0157956d30d9f4,35,54),(0x36345ff99db1098cc,36,40),(0x73508b52635dad66db8,36,44),(0x192867d413db17b4c52,36,48),(0xc6c577997f1f512cd,38,44),(0xe2030e7e44e8e354a,38,57),(0xc65d2e88ff9abf1e7,39,58),(0x18b088de31588c594e,40,44),(0x2e55c5175486b7010b1,44,45),(0x149e18bc3884e619511,44,46),(0x9a8bef7bec95d7a6c7,44,48),(0x41f01abad81e91bf47,44,50),(0x98819020ce1597965,44,54),(0x108bbf0b763e456dc80,45,49),(0x183e8c1f4454776b3ac,45,54),(0x1411207dd6896d8aa62,46,49),(0x3d86e29cb2138df0195,46,53),(0x70fe04fa7d2e1b2c8f,46,56),(0xdc98513c385bad7771,46,57),(0xdabdf7328f3903b2a0,48,48),(0x389303810a0f9dc4bfb,51,52),(0x3f133c935394498694a,51,53),(0x27f57bc10ddb1b6488f,53,57),(0x9dc644348cf6f83409,54,54),(0x1c94246d609d0f324c5,54,57),(0x1fee5e02eca000c9c2e,56,56),(0x12bd63aef583cee6f85,57,57),(0x10479c6a1d09a97879d,58,58)]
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
theorem conclusion : AffineWireTree.Solves t9679 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9679

namespace W113Vega13.C00.N9680
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9680
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9680.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,17770,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020132020304]⟩,⟨2,0x41495,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,6626,0x1001210111000,[.raw 2 0x1f7757f 25 0xf380f360533052d0f2c1424021d0a18041704102d15013402]⟩,⟨2,0x28fc1,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,808,0x1110010201111,[.raw 2 0x15f7f55 12 0x12e0222020c020308013802]⟩,⟨2,0x20796,0x1110210001111,[.raw 2 0x15f7f55 12 0x1350224020b020308013802]⟩,⟨2,0x1b832,0x21011000011,[.raw 2 0x3f75ff5 14 0x138012e012c0601300222020206]⟩,⟨2,0x25ed4,0x11021000011,[.raw 2 0x3d7dff5 14 0x138012e012c0601360224020206]⟩,⟨2,0x1f213,0x2101110000,[.raw 2 0x3fdd5ff 10 0x138020135020b020306]⟩,⟨2,10950,0x102101111000,[.raw 2 0x37dd57f 8 0x137020304013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9680.length) := [(6883,0,0),(14430,0,1),(14595,0,2),(14655,0,3),(13701,0,4),(14495,0,5),(14620,0,6),(14911,0,7),(14530,0,8),(14239,0,9),(14615,0,10),(13976,0,11),(14329,0,12),(7224,1,1),(14356,1,2),(14560,1,3),(14472,1,4),(14398,1,5),(14391,1,6),(14558,1,7),(14404,1,8),(14478,1,9),(14394,1,10),(14461,1,11),(14478,1,12),(0x253169,1,53),(7490,2,2),(14130,2,3),(14327,2,4),(14720,2,5),(14748,2,6),(14166,2,7),(14682,2,8),(14005,2,9),(14360,2,10),(14867,2,11),(14258,2,12),(0x349e6d,2,34),(0x24ebb8,2,51),(7136,3,3),(14919,3,4),(14221,3,5),(14133,3,6),(14148,3,7),(14229,3,8),(14942,3,9),(14688,3,10),(14115,3,11),(14618,3,12),(0x4a4d4a,3,35),(0x40b3e9,3,36),(0xe474f,3,48),(0xa0d02,3,53),(0x45c16,3,54),(6887,4,4),(14366,4,5),(14494,4,6),(15131,4,7),(14394,4,8),(14448,4,9),(14537,4,10),(13914,4,11),(14417,4,12),(7290,5,5),(14597,5,6),(14242,5,7),(14577,5,8),(14248,5,9),(14453,5,10),(14580,5,11),(14340,5,12),(7282,6,6),(14157,6,7),(14588,6,8),(14220,6,9),(14444,6,10),(14641,6,11),(14363,6,12),(6994,7,7),(14256,7,8),(14870,7,9),(14620,7,10),(14315,7,11),(14610,7,12),(7282,8,8),(14250,8,9),(14449,8,10),(14582,8,11),(14362,8,12),(7356,9,9),(14375,9,10),(14270,9,11),(14590,9,12),(7069,10,10),(14899,10,11),(14450,10,12),(6959,11,11),(14313,11,12),(0x1912c,11,26),(7246,12,12),(0x10e20c,12,26),(0x24a9a,12,29),(58830,12,33),(0xb4f07,12,45),(0x7c7de,12,46),(66388,14,56),(86455,16,24),(8337,16,26),(0x1b8b6,16,36),(0x4210d,16,46),(80491,16,48),(0x33e51,16,53),(0x2963c,17,46),(0x23c27,17,51),(99773,17,53),(0x41a27,18,51),(0x2c3d2,18,54),(0x2a5c2,19,54),(0x9e767,24,34),(0x43b05,24,35),(0x4ba48,24,44),(0x6e376,25,44),(0xb03b7,25,52),(0xb0ea4,26,35),(218,26,46),(78158,26,48),(0x227e6,26,53),(0x6dbb4,26,54),(0x3e5d7,29,52),(0x66815,32,35),(14054,32,51),(0x4e8eb,33,36),(0x1be53,33,48),(0x26d9d,33,51),(0x247fb5,34,35),(0x8457f8,34,36),(0x187b5b,34,46),(0x3317c,34,48),(0x51f01,34,51),(0x117ba0,34,54),(0xfe056,35,35),(0x387f2e,35,44),(0x393b4f,35,45),(0x43f7e7,35,51),(0x24ebcc,35,54),(0x7d79b,35,56),(0x2bc1ef,36,44),(0x2d372b,36,48),(13232,39,54),(0x77c36,44,44),(0x129856,44,45),(0x261a9f,44,46),(0xe1886,44,48),(0x15b4e9,44,54),(0x106ee3,44,56),(0x911bc,45,52),(0x126641,46,52),(0x3060c,46,53),(0x438cc,48,51),(0x2eae6,49,56),(0x4378b,50,56),(0x1009a7,51,52),(0x1ec9d,51,56),(0x27f774,52,53),(0x1729f7,52,54),(0x2d1bb,54,56),(0xa3a4b,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(67965,![2,-3,-4,-3,-2,1,1,1,1,1,0,0,0]),(539,![39,2,-5,-19,40,-3,-9,-31,-3,10,-4,20,5]),(0x1a9a5,![1,0,0,1,-1,-1,3,-1,-1,0,0,-1,4]),(148,![9,-5,-7,27,1,2,4,22,2,-11,-31,40,-1]),(1404,![3,-6,40,-25,-17,20,23,-20,20,-33,0,20,-15])]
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
theorem conclusion : AffineWireTree.Solves t9680 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9680

namespace W113Vega13.C00.N9685
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9685
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9685.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x102c466074,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x629297e6,0x1001010121001,[.raw 2 0x1f7777d 8 0x12d020133020204]⟩,⟨2,0xa8884380d6,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x9c5b74b3cc,0x10012000111,[.raw 2 0x3df7fd5 10 0x139020132020b020306]⟩,⟨2,0x105d31c1e0,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020132020304]⟩,⟨2,0x5ccd300498,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x5ec64fa7d4,0x21011000011,[.raw 2 0x3f75ff5 10 0x1380201300222020206]⟩,⟨2,0x1ed6892b9e,0x10010201111,[.raw 2 0x3df7f55 12 0x13902220203060132020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9685.length) := [(0x1594ca09604,1,48),(0x20c4ef28e22,3,48),(0xbeab422a38,11,14),(0x5452f38f346,11,53),(0x23aeb37028,11,54),(0x18c3460c888,13,34),(0x8cf6e35534,13,54),(0xfb916d36ec,15,34),(0xdc4386994c,16,44),(0x2c531c3890,17,35),(0x5f79047bfc,17,36),(0x66f07718f0,17,44),(0xb93e6df75c,17,51),(0x9e6565de30,17,58),(0x3d20c162c,18,18),(0x1b9fbaed48,18,19),(0x1686c1ccf98,18,50),(0x1a3994b4676,18,51),(0x2f6bd17c10c,24,34),(0x13d1baf92b4,24,44),(0x424fb51c6,24,54),(0xdfaf95d960,24,57),(0x11bc250cf4c,24,58),(0x131818a7d44,25,34),(0x4a8606dd0,25,35),(0xeacdb8b448,25,44),(0x255de56604,25,58),(0xbd6bdd368,26,33),(0x3defb34be5c,26,35),(0x6aee375f06,26,51),(0x298f0c1b5c,26,58),(0x6fd10575e4,27,34),(0x74cbd58f32,27,58),(0x57c2930ab6,29,52),(0x9e19e32026,29,54),(0xdb9dd5d8a,30,44),(0x451c261ae0,31,34),(0x257978efdc8,31,36),(0xc4c56203a6,31,46),(0x22514feacc8,32,35),(0x2e4f9b7dd70,32,36),(0x31d65483d4,33,33),(0x4304fcefd0,33,36),(0xde60141948,33,51),(0xd953db4cbe,33,58),(0x9570f00b4,34,38),(0x9499a8a0,34,41),(0xfa1d89c322,34,46),(0x282e51586f4,34,47),(0x16653b4130a,34,57),(0x12c0d95515c,35,35),(0x354856a68a,35,39),(0x50b56b850ea,35,44),(0x6d72470bece,35,45),(0x397141c7b0a,35,48),(0x76352e33606,35,51),(0x268a4557008,36,44),(0xaba0db2418,36,48),(0x60081073ffa,36,52),(0x14d54625,39,44),(0x1f91fa33c,40,54),(0x19b251052,41,54),(0x76cf995d9e1,44,45),(0xa4147dc009,44,46),(0x23258424a46,44,48),(0x5551e317ea,45,51),(0x53440532257,45,52),(0x3ca4e54909,46,49),(0xd624278a7b,46,52),(0x271a806e561,46,53),(0x244845306d1,47,58),(0xaca6504b02,48,48),(0x7757459afb,48,51),(0x2115d2e4698,49,55),(0x2e8aa5b78a,50,54),(0x26fb66eeb3c,51,53),(0x18780aa2dc9,51,58),(0x3fc3525335e,52,58),(0x3d11c094ef3,54,58),(0xb2f844ec37,55,56),(0xd9e2b2a1fd,56,56),(0xc94e22ed55,57,58),(0x8a6b5688e4,58,58)]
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
theorem conclusion : AffineWireTree.Solves t9685 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9685

namespace W113Vega13.C00.N9687
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9687
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9687.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xb020776073bc762a98c0,0x110012000011,[.raw 2 0x35f7ff5 17 0x13b020536052c02200219021804110a0d]⟩,⟨2,0x2a2cdb6f821e4804bfb44,0x110021000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0xf2c785d1315696f17b50,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0xbea6796ee994e49544bc,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x3fb0a4cac2c4f3b12324,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013202]⟩,⟨2,0x852bca3e472f594de6ac,0x1021010000111,[.raw 2 0x1f77fd5 23 0x135020a3b05330532052c0a220620021802120a030f13]⟩,⟨2,0x8b0eabed62a191bce8a4,0x1001010121101,[.raw 2 0x1f7775d 8 0x12d020204013302]⟩,⟨2,0x8b00230b4a7dc6b19dc,0x21011000011,[.raw 2 0x3f75ff5 10 0x1380201300222020206]⟩,⟨2,0xb42ce462c1c5a1e326a0,0x120011000011,[.raw 2 0x37f5ff5 25 0x13b02053605350530052c0a230a220220021d041802110a15]⟩,⟨2,0x862400a6c8af95ecf3b0,0x110101020010,[.raw 2 0x35ddff7 8 0x13302012d020204]⟩,⟨2,0x2343e668473e048aa9c4,0x10010201111,[.raw 2 0x3df7f55 12 0x13902220203060132020b04]⟩,⟨2,0x474fb9e13afee7de1de0,0x1011010000112,[.raw 2 0x1d77fd7 6 0x13502013a02]⟩,⟨2,0x18fa5199b5fb4441b450,0x21010100111,[.raw 2 0x3f777d5 10 0x1380222020206013002]⟩,⟨2,0x24137f8284040b3b100c,0x1120101011000,[.raw 2 0x17ddd7f 10 0x1300201380222020206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9687.length) := [(0x20c7b6a67e38cc9ae5a98,11,19),(0x3dd509fcdb3fe51546a8,12,17),(0x70bbe5d04171661d28,14,17),(0xcf715ed98cdabbcda68,14,51),(0x51b92fbb72b7cd3b26484,14,52),(0xcee7d0ba5c561f5cde74,14,53),(0xc5e96095686d7b165dc2,15,44),(0x2b7a262538b38c5c7114,15,54),(0x9f1f60e07925258d11b0,16,33),(0x13f16b5d67fb204e72ca,16,44),(0x19a5cec36e55df5c7681c,16,53),(0x15064483a43367add2094,17,48),(0x10414c544754ffc67e58c,18,48),(0xe5da3d6c7dc80d27ccf8,18,50),(0x3adade4e94e7c0f546c8,19,19),(0x6f710bd94554f5d8c4b0,19,29),(0x25428ae145a9a1e4517e0,19,35),(0xb64a99e540dac97c34bc,19,52),(0xe90d60ef01d3b0870d6c,19,53),(0x2d113707481acf26aec70,22,51),(0x78a9786083eb91026f60,23,34),(0x11395bd9b7a484730a0fe,23,44),(0x18dc1db8e28eb502d928,23,48),(0x17b953ab8a1cffc55512c,23,59),(0x25ab24bd9e653e1005048,24,24),(0x950cc152efa2110879930,24,34),(0x27ad9472a87c9b5f09da2,24,44),(0xc3de8ca1c9002af38af8,24,53),(0x85f0d2d9b10cb7672c808,24,54),(0x545c19540d9288d6ea610,25,35),(0x16bb8a8ec00337ea8a86a,25,44),(0xe4716e19c261f2c49394,25,48),(0xc74d325854d9073411c0,26,33),(0x5637368d8ed4b4f0dbf60,26,34),(0x37f505648370cecbb3ab8,26,35),(0x2960782637f383c07f75a,26,44),(0xd418a9149690697508d8,26,48),(0x14184d837451b8085075c,26,53),(0x44f0ea761b570f0772c8,27,34),(0x4a44fc6395dfc87ab82c,27,53),(0xf8a3ed0d5fc851dc33d4,27,54),(0x2c0c42d38ae68c74c5290,28,34),(0x292bc04e4ae892c05f78c,28,59),(0x8b7ba699dd4e57cfbc70,29,29),(0x1de6e5bb56a031b890df4,29,50),(0xecde6c07db5f9e3bc7e8,30,34),(0x42e20ce41dc6b3d6dd070,31,34),(0x2ac6406b06b8d7b7a9160,31,44),(0x1bcd6b85c86f652e2dd34,31,54),(0x10f472c6111c01b37ab8c,31,59),(0x755c5e2a5b7930bb5e30,32,32),(0x294863906819b31f76f20,32,36),(0x103149261ebb10df805a0,32,51),(0x5f04dd31a17482659b2b0,33,35),(0x3283c51105aa2ba4e8998,33,48),(0x2d4e05d0cb7f6e41fcb74,33,51),(0x131f784c51237d6d13140,33,54),(0xd25f7977add10a20c20c,33,59),(0xe52e47513396da47a2f0,34,38),(0x2367f72a47cae957399c,34,40),(0x2d552208928f0006842c,34,41),(0xde50378e556ca59953d4,35,39),(0x5f3b5de7f423d2de47f1,38,44),(0x1282e66c96f068aa7950,38,54),(0x1c7e7d19559644f11312,39,48),(0x1298067123b381129c70,39,51),(0x3a2eacd3788e77d7138,39,53),(0x21d9fbb49f4878429bf4,39,59),(0x19e87509cac4e7cc0090,40,45),(0x182551eb28774975619c,40,54),(0x16889e4008578b3583e6,40,59),(0x2f2f00d2bb0871d8ae2c,41,44),(0x3372aaa150a1442eb140,41,54),(0xe104b6113ba0ef33d99,42,44),(0x2da9e88678f66f33b4d6,42,51),(0x24fddbb1e8ba603d5b2,42,54),(0x23435f92382d094549118,45,45),(0x1038535d5b2a7542a25ea,50,50)]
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
theorem conclusion : AffineWireTree.Solves t9687 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9687

namespace W113Vega13.C00.N9688
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9688
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9688.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,6736,0x10012000111,[.raw 2 0x3df7fd5 10 0x139020132020b020306]⟩,⟨2,1872,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020132020304]⟩,⟨2,0x3a1c8,0x12011000011,[.raw 2 0x3df5ff5 8 0x13802013b020b04]⟩,⟨2,32120,0x110011000211,[.raw 2 0x35f5ff5 6 0x12e02013b02]⟩,⟨2,95761,0x112011000011,[.raw 2 0x35f5ff5 6 0x13702013b02]⟩,⟨2,0x2f61a,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,20951,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013202]⟩,⟨2,0x315a6,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,16972,0x1120100111100,[.raw 2 0x17df55f 10 0x1300222020206013802]⟩,⟨2,47391,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13b02012e02]⟩,⟨2,17625,0x1101100111200,[.raw 2 0x175f57f 8 0x13b020b04013902]⟩,⟨2,34827,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13b02013702]⟩,⟨2,21199,0x1102100111100,[.raw 2 0x17df55f 8 0x13b020b04013802]⟩,⟨2,61781,0x10010201111,[.raw 2 0x3df7f55 12 0x13902220203060132020b04]⟩,⟨2,8519,0x110010201111,[.raw 2 0x35f7f55 10 0x12e0222020306013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9688.length) := [(7248,0,0),(14291,0,1),(14022,0,2),(13372,0,3),(14412,0,4),(13801,0,5),(14647,0,6),(13256,0,7),(13766,0,8),(14608,0,9),(13318,0,10),(14000,0,11),(14797,0,12),(6698,1,1),(13521,1,2),(13377,1,3),(13571,1,4),(13999,1,5),(14307,1,6),(14177,1,7),(14011,1,8),(14247,1,9),(14209,1,10),(13987,1,11),(13926,1,12),(83667,1,34),(0x1d941c,1,48),(6736,2,2),(14028,2,3),(13650,2,4),(14240,2,5),(13480,2,6),(14524,2,7),(14327,2,8),(13733,2,9),(14444,2,10),(13960,2,11),(13355,2,12),(7130,3,3),(13236,3,4),(14051,3,5),(13954,3,6),(14712,3,7),(13992,3,8),(13553,3,9),(14792,3,10),(13952,3,11),(0x1a87cd,3,12),(0x68097,3,35),(6979,4,4),(13959,4,5),(14711,4,6),(13672,4,7),(13901,4,8),(14495,4,9),(13748,4,10),(14008,4,11),(14427,4,12),(6957,5,5),(14228,5,6),(13941,5,7),(13846,5,8),(14006,5,9),(13981,5,10),(13962,5,11),(14181,5,12),(6641,6,6),(13727,6,7),(14332,6,8),(14079,6,9),(13468,6,10),(13994,6,11),(13932,6,12),(7175,7,7),(13906,7,8),(13490,7,9),(14440,7,10),(14006,7,11),(13643,7,12),(0x41a8f6,7,34),(6931,8,8),(14014,8,9),(14014,8,10),(13983,8,11),(14172,8,12),(7205,9,9),(13381,9,10),(13979,9,11),(14403,9,12),(7237,10,10),(14016,10,11),(13477,10,12),(7005,11,11),(13973,11,12),(7107,12,12),(86196,12,59),(0x42b35,14,51),(0x341f4,15,44),(11521,16,16),(0x2fb0e,16,59),(0xc8ea3,17,35),(0x3f8ae,24,44),(0x53119,24,54),(91889,25,34),(0xc06e2,25,35),(87139,25,48),(0x13361e,26,34),(14846,28,35),(0x75fd5,28,51),(0x21d3a,29,50),(2901,29,51),(39925,29,56),(0x41060,31,34),(0xe4a31,32,35),(0x183f71,32,36),(10864,32,51),(85286,32,57),(26543,33,50),(0x1a6d15,34,36),(0x9eacc,34,46),(0x51e48,34,47),(0x23537f,34,55),(0x2a6696,34,57),(0x186902,35,35),(10307,35,39),(0x362f08,35,44),(0x31b777,35,45),(0xb5cbe,35,48),(0x16c475,35,51),(0x1845ec,35,56),(0x187173,36,44),(26289,39,53),(14435,40,44),(0x245d7e,44,45),(0x1ad6c9,44,46),(0x128175,44,48),(0x1c652,44,50),(0x9907d,44,51),(0xda25e,44,56),(0x1c35e4,44,57),(0x5f687,45,49),(0x48b56,45,52),(0x1d718,45,54),(0x1e118,45,58),(0x1e9bb,46,46),(0x2f481,46,48),(0x40e1b,46,51),(0x2794d0,46,52),(0x221be,48,51),(0x1a358,48,55),(0xabd63,48,57),(0xf8ab1,48,58),(34994,49,53),(0x9505d,50,54),(0xc0821,51,53),(0x76684,51,54),(0x1bc1a,51,56),(0x361db,51,57),(0x128d9a,52,53),(0x4dd0d,52,57),(0x460d6,54,55),(0x7b271,54,56),(0x7bdc4,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1161,![14,-40,-33,-28,-23,7,8,17,8,7,16,0,-15]),(586,![40,7,-18,-36,26,-1,18,-32,0,31,-35,0,31]),(289,![18,8,-22,9,20,14,-40,3,17,-8,-8,0,-18])]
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
theorem conclusion : AffineWireTree.Solves t9688 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9688

namespace W113Vega13.C00.N9689
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9689
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9689.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,37290,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020132020304]⟩,⟨2,0x2e7c1,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,3705,0x21011000011,[.raw 2 0x3f75ff5 10 0x1380201300222020206]⟩,⟨2,0x4e67b,0x12011000011,[.raw 2 0x3df5ff5 8 0x138020139020204]⟩,⟨2,13845,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013202]⟩,⟨2,0x3de38,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,65685,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13902012e02]⟩,⟨2,0x1beff,0x1120100111100,[.raw 2 0x17df55f 10 0x1300222020206013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9689.length) := [(24176,0,0),(49888,0,1),(49915,0,2),(49674,0,3),(49207,0,4),(49353,0,5),(50063,0,6),(48884,0,7),(48458,0,8),(49957,0,9),(49788,0,10),(48266,0,11),(50170,0,12),(0xfff8f,0,51),(23920,1,1),(47953,1,2),(48646,1,3),(48631,1,4),(49801,1,5),(49473,1,6),(50006,1,7),(49706,1,8),(49779,1,9),(50192,1,10),(49216,1,11),(48776,1,12),(28133,1,48),(0x1a7e6a,1,53),(24218,2,2),(48103,2,3),(48734,2,4),(49754,2,5),(49488,2,6),(49607,2,7),(49703,2,8),(50214,2,9),(50009,2,10),(49325,2,11),(48917,2,12),(0x4003b6,2,57),(25019,3,3),(48979,3,4),(49624,3,5),(49375,3,6),(50355,3,7),(49598,3,8),(48798,3,9),(49928,3,10),(49286,3,11),(48861,3,12),(0x3f34f2,3,35),(0x4ec0d6,3,36),(24379,4,4),(49679,4,5),(49772,4,6),(49512,4,7),(49131,4,8),(49999,4,9),(50087,4,10),(48735,4,11),(49348,4,12),(0xd7e1c,4,57),(24668,5,5),(49384,5,6),(49278,5,7),(49364,5,8),(49345,5,9),(49187,5,10),(49507,5,11),(49577,5,12),(24451,6,6),(49701,6,7),(50070,6,8),(48955,6,9),(48963,6,10),(50325,6,11),(49057,6,12),(24691,7,7),(48964,7,8),(49064,7,9),(49490,7,10),(48948,7,11),(49761,7,12),(24281,8,8),(49943,8,9),(49851,8,10),(48355,8,11),(50054,8,12),(24752,9,9),(48702,9,10),(50348,9,11),(49413,9,12),(24360,10,10),(50268,10,11),(49352,10,12),(23951,11,11),(50066,11,12),(24442,12,12),(61865,12,33),(66905,14,33),(15891,15,44),(1798,16,24),(0x38515,17,57),(0x3f72a,18,51),(0x6f6c6,24,34),(0xb06ea,24,35),(0x4a2db,24,36),(0x6b11a,24,44),(0x1ebf4,24,52),(0x68f5a,24,54),(0x805c8,24,57),(0x51608,25,34),(0xfb684,25,35),(8302,25,45),(0x5aa0c,25,48),(0x1a792,25,53),(0x24d7e,25,54),(0xf64e2,25,57),(0x16cb90,26,35),(0x6f112,26,36),(0x23953,29,51),(0x1b452,31,53),(0x10d758,32,35),(0x189b93,32,36),(0x3269e,32,44),(0x33016,32,46),(0x5c85b,32,51),(70828,33,51),(0x6743e,34,34),(0xf1d1c,34,36),(39574,34,39),(0x19e439,34,46),(0x1f28cd,34,56),(0x94b86,35,35),(0x32b6c,35,36),(0x2c3add,35,44),(0x2b60fb,35,45),(0x286131,35,48),(0x162efb,35,50),(0x102646,35,51),(0x22ff6,35,54),(0x11ba34,36,44),(0x129001,36,45),(0xa8e09,36,48),(0x11dcaf,36,53),(0x586fa,36,57),(1674,39,48),(0x1cdfcb,44,45),(0x88e42,44,46),(0x14ff47,44,48),(0xb1cb6,44,51),(0x86922,44,56),(0x11400d,45,54),(0xf5d42,45,57),(0x1753ec,46,53),(0x17f70b,46,54),(0x1919a,46,56),(0x72993,46,57),(0x274c6,48,51),(0x9c9a1,48,54),(0xa1fe0,48,57),(0x19250b,50,54),(0x18e05,50,57),(0x4d750,51,52),(0xbff4f,51,54),(0xfab2b,53,54),(87908,53,56),(0xbec74,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(76035,![1,-4,-4,-2,-2,1,0,1,1,1,2,0,-2]),(178,![15,-40,-36,-22,-19,10,-1,15,10,9,17,-1,-18]),(1084,![4,-3,21,-40,2,1,-1,-21,3,29,-7,7,6]),(70709,![4,-1,-2,2,2,-1,4,-4,-1,0,-1,0,0]),(647,![30,4,4,-2,17,-2,-23,10,28,-20,-22,40,-16]),(51931,![3,3,3,-3,-3,-4,3,2,-1,-3,3,-1,-3])]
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
theorem conclusion : AffineWireTree.Solves t9689 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9689

namespace W113Vega13.C00.N9690
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9690
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9690.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1c23f9bc6dd56d2fe,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020132020304]⟩,⟨2,0x4db0ac253de90adec,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x28cbe054f09e84c7c,0x211011000011,[.raw 2 0x3d75ff5 6 0x13702013802]⟩,⟨2,0x3d4d8355eb92f6942,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802013702]⟩,⟨2,0x5f6d2db69d379368,0x1000100111102,[.raw 2 0x1fdf55f 10 0x1380136012d06013702]⟩,⟨2,0x6619871f90cb7a76,0x2100100111100,[.raw 2 0x37df55f 6 0x13802012b02]⟩,⟨2,0x3c33170a71d349286,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013802]⟩,⟨2,0x2dfcbe390984dad40,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x522ac4b1d2c1480b6,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x138e62385ff275b92,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9690.length) := [(0x3ad8d27df16f44e34,1,53),(0xf0a16a4d2a1420c46,3,48),(0x1aef879f8b3a6ec90,14,29),(0x8e1ec12832006130,14,49),(0xaa32b27a1c3d669fa,14,54),(0xbceb01c352b931aaa,14,56),(0x7e3ada7929fc78734,15,34),(0x1de9982254db478,15,36),(0x23e26656eed85f3c2,15,44),(0x8d2bf69f3410e58f6,16,44),(0x34878d241ef498046,16,46),(0x107498679ac14c672,16,54),(0x37acecf48337bd80,16,56),(0x7c3b0d457a645228,17,17),(0xc9b7105e78cc75c1c,17,35),(0x79caa2d5c9781d4b2,18,50),(0xde071fe623f200666,18,51),(0x6516b24e96db6c04,19,24),(0x269b8d50b305a63da,19,51),(0x85504b7488666008e,19,56),(0x44e3a09a4b987bc9a,21,51),(0x34b63cd51b4c598d0,22,51),(0x1f353b4acded6933c8,24,34),(0x16ea53c947cad4a14,24,36),(0xcf91420e75c7693a,24,39),(0x40e93b49786285ea6,24,49),(0x790a903428ee6e28a,24,52),(0xa8b549451ac592078,24,54),(0x7ffee5ce198c2ae44,24,55),(0x224f3e3c3c05c9ee4,25,29),(0x5e59b3f7090bbc88,25,32),(0x59361a26548a50358,25,34),(0x2747ce9acc390f27f0,25,35),(0x1d9b189d15c9cd865e,25,44),(0x20b52baa18ae8c358,25,50),(0x114390a86ea55923a,25,54),(0x18d00fd961c367b514,26,35),(0x136136242816babe,26,39),(0x4209a5c3d169411a0,26,44),(0x75b465d4648d836e8,26,51),(0x22a988512793f0978,26,53),(0xa4760452cadf2c760,26,56),(0xc3dc9d6ca332d95aa,27,55),(0x43add120e33b8acf8,28,35),(0x22ffc5765eff05f0c,29,29),(0x23b8bf46eb627d96c,29,35),(0x59bfad6ba8f76c9a8,29,50),(0x5aa1645683d59258,29,55),(0x42a235c977cb0a704,30,44),(0x23eb72e53d17ab84,31,44),(0x2252ea2f7d20430d24,32,35),(0x304e131a058a326078,32,36),(0x126bdf73f55860b2be,32,44),(0xbe12a68cde6a294d0,32,51),(0x2556928b836a628d6,33,51),(0x1562e3c5b8691aef26,34,46),(0x7a0302d3762ee0644,34,53),(0x4a89c0f2e69f576a,35,38),(0x1f4564c5e28f1e0a2,35,39),(0x3535318e1379b6bc76,35,48),(0x419e8e5055b746868,36,36),(0xe1fd1937f2c70e,39,39),(0x8630db2a5d99df76,39,46),(0x81e6507618dcad4e,41,54),(0x274f9bc561313e91,42,54),(0x14d9b5666c8dd82f30,44,45),(0x10c63f36aab9082aef,44,46),(0x223a777c2dad2367a4,44,48),(0x20587afc32f540a57a,45,45),(0x8b305063480b59c0,45,48),(0x203dcc5e3fc0bc1a82,46,49),(0xdce8d5ebbb6987e77,46,53),(0x30e7153110d77157,47,47),(0x63d10d97ec4c8a5df,47,54),(0x24db0a4c7f8895a52,48,48),(0x8e6795799c3b0d426,48,54),(0xa5047da1d5e59136e,50,50),(0x708d6c39af710e235,50,54),(0x15ee219035671f0af2,52,53),(0x22856b421b4565729,53,53),(0x4ba59b1339db6f1ad,55,55),(0x19fed587ea3db84848,56,56)]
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
theorem conclusion : AffineWireTree.Solves t9690 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9690

namespace W113Vega13.C00.N9691
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9691
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9691.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1f45c8d8ffe2efe7768,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020132020304]⟩,⟨2,0x37340757e9959a6ff2c,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e020137020904]⟩,⟨2,0xa462a510eb275f83014,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13702012b020b04]⟩,⟨2,0x1af3034916d63db4e66,0x111211000011,[.raw 2 0x3575ff5 10 0x131012f012d06013702]⟩,⟨2,0x12cff5951e8af843d16,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013702]⟩,⟨2,0x10f1bead1358dd4078e,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020137020b04]⟩,⟨2,0x3021df8d69a5a356ad8,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x13ff2ed9c020095cebc,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0xd615f9e7180a8912a4,0x2010010001111,[.raw 2 0x3df7f55 12 0x137012e012c060132020b04]⟩,⟨2,0x4b2beaf0a2a6016b480,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x5579cf29a35091d7bca,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x122aab3af029ae08596,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13202012e020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9691.length) := [(0x4fde72a65ffae52f940,3,25),(0x2e6e1462ef84ffeaaa,3,39),(0x22bf644d863401a7168,3,40),(0x1797a7b97367b2f29b60,11,14),(0xbc0920c7397a9473bcc,11,17),(0x23a3b69252720ed9124,11,19),(0x1c3ece704c5776d16dd0,11,33),(0x32d39a3bcf6b7d95ae40,13,35),(0xf59ecf725da6a3418f6,13,44),(0x25c5fdbcd7da11adcf0,13,51),(0x5f411a6f51b232a3d8a,13,55),(0x26bfa2ebce604d7f0d8,14,14),(0xca099d3acfe7f2379b4,14,49),(0x19fcefed9d9676cbdb0,14,55),(0xa97172c2c178a484b8c,15,34),(0x8041171835a63bc9f6a,15,44),(0x80214a0f851a45b45c,16,51),(0x86bf106d722f34887fe,16,55),(0xfea118520ea1e2d834,17,19),(0x520591e37476bcc66a0,17,50),(0x5d14afb61956c6f59b6,17,55),(0x157ab582adc7a461cd58,18,35),(0xcb1a13e324f226ffb8,18,50),(0x100101c7dc858bcefbae,18,51),(0xf64e7da30e2c4bd1d4,19,29),(0x47272728ec7df670fe8,19,55),(0x2ab1ea2781d87c4159c,24,24),(0xdaf11cccfbdbbc26f8,24,31),(0x2d477287bf4db5652508,24,34),(0x1126c90cb0b54afe2f50,24,36),(0xcdd9a5471be4acc080,24,39),(0x1559706958017d5d9688,24,49),(0x650ed6db3af28bbd072,24,54),(0x2397e4b8e5b667eb32c,25,29),(0x89ab2965f2fe8f9fef8,25,35),(0x11893514fd7ee6ddead6,25,44),(0x63ffbdfb76861de86b6,25,45),(0x6759f72070b43e53b7e,25,51),(0x595eeddee2f211024e8,26,34),(0x1ae1997f96b3783170e0,26,35),(0x5043ba542724a708544,26,44),(0x57636ebf9c5e7212074,26,51),(0x808808fb4e1f0ff2f4c,27,34),(0x2b986412bcaa4f2bf98,27,54),(0x2ede038efb6fd991a1c,28,35),(0x2fb2d22758d79c734bc,28,45),(0xfe1166a834ee97ebcec,28,51),(0xf34d2e7bd952ead6c98,29,34),(0x896b13c260554a9754,29,42),(0x936647c4317d83bffda,29,50),(0xd8efdab58586f9b294,30,30),(0xb925004727d76fdd2b8,30,35),(0x8abab582d745e7bf2b6,30,44),(0x77faf00b0fa9959a9e,31,44),(0x314fa4d746ad4b24e0a,31,47),(0x290fbdcb2370b61b7f4,32,34),(0xf4ce9bbb94633f40a54,32,35),(0x1aa5a912830badfba6c8,32,36),(0x831368716c022bebc76,32,44),(0x19c74d60412644eabb6,32,51),(0xc8b22d649e0b9bd3502,33,44),(0xd644406a637cd57bb62,33,51),(0x50cfadaa78b9721a826,35,39),(0x8ce4cee287da3be7f6,35,40),(0x12a51d1845ea9423e36,35,41),(0x2b26c7bd180b6af0d7,38,44),(0x58c97900f263c6d76,39,39),(0x4dc6c8597592539a80,39,46),(0xc51c8420e8851f58a2,39,51),(0x5ded15252fc4d47910,39,55),(0xea1bf9f2c3dfac4b30,40,45),(0xcbf3324c5a64b2a140,40,54),(0x1a3bbf557ec2d8bd01b,42,46),(0xac3fcf670055dc645e1,44,46),(0x66b9308c2e94bc57911,44,48),(0xa0c5b01138ff61f2e10,45,45),(0x26a13c8c2f62e403b0d1,46,49),(0x16a0bb668c65bf70bd7e,47,54),(0xc4725940153ca76b07,48,51)]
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
theorem conclusion : AffineWireTree.Solves t9691 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9691

namespace W113Vega13.C00.N9695
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9695
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9695.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,15619,0x110201000111,[.raw 2 0x35fdfd5 27 0x134020a380f350533052d0f2c05250a22041d02190c18020d2317]⟩,⟨2,0x1d2ef,0x1000210111100,[.raw 2 0x1ff755f 8 0x138020404013102]⟩,⟨2,0x1d267,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x3eefe,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,82635,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020132020304]⟩,⟨2,67293,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013502]⟩,⟨2,17049,0x1011010002111,[.raw 2 0x1d77fd5 8 0x12c020204013502]⟩,⟨2,0x1deb8,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020135020204]⟩,⟨2,2575,0x110201010011,[.raw 2 0x35fddf5 12 0x1340133012d060138020904]⟩,⟨2,0x22d5d,0x1000120101100,[.raw 2 0x1fdf75f 19 0x1380205350a2e052c0a23041d0418020d0a0f]⟩,⟨2,52870,0x100102111100,[.raw 2 0x37df55f 8 0x135020204012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9695.length) := [(19256,0,0),(37640,0,1),(37608,0,2),(37776,0,3),(38130,0,4),(37725,0,5),(37766,0,6),(37374,0,7),(37723,0,8),(37035,0,9),(37949,0,10),(37849,0,11),(38500,0,12),(19116,1,1),(38240,1,2),(37916,1,3),(38044,1,4),(37618,1,5),(37664,1,6),(37736,1,7),(37622,1,8),(37943,1,9),(37705,1,10),(37935,1,11),(37908,1,12),(19185,2,2),(38089,2,3),(38175,2,4),(37566,2,5),(37584,2,6),(37666,2,7),(37562,2,8),(37735,2,9),(37742,2,10),(0x3817db,2,11),(38082,2,12),(0x282a2b,2,34),(0x5031c9,2,51),(19342,3,3),(37879,3,4),(37686,3,5),(37685,3,6),(37518,3,7),(37686,3,8),(37027,3,9),(38421,3,10),(37920,3,11),(37293,3,12),(0x49ed25,3,34),(19249,4,4),(37567,4,5),(37558,4,6),(37324,4,7),(37570,4,8),(37357,4,9),(37577,4,10),(37958,4,11),(38799,4,12),(56246,4,35),(18948,5,5),(37903,5,6),(37950,5,7),(37900,5,8),(37949,5,9),(37822,5,10),(37719,5,11),(37559,5,12),(18940,6,6),(37924,6,7),(37893,6,8),(37931,6,9),(37811,6,10),(37716,6,11),(37539,6,12),(19147,7,7),(37920,7,8),(38525,7,9),(37663,7,10),(37656,7,11),(37288,7,12),(0x36ef47,7,35),(18952,8,8),(37951,8,9),(37811,8,10),(37711,8,11),(37534,8,12),(19666,9,9),(37093,9,10),(37646,9,11),(37429,9,12),(0x1d491,9,34),(19213,10,10),(37815,10,11),(37121,10,12),(18932,11,11),(37928,11,12),(0x280c1,11,24),(86462,11,26),(0x1aea0,11,48),(0x254ac,11,50),(0x4a46b,11,54),(19948,12,12),(0x21a7f,12,14),(0x30911,12,26),(0x35a24,13,35),(0x40ad3,13,44),(0x1bccc,13,56),(0x1d057,14,14),(3921,14,25),(0x39522,14,46),(62755,14,51),(50792,14,56),(0x812b0,15,35),(0x327f6,15,44),(0x211c1,15,56),(0x2ebc1,17,26),(0x27c88,21,34),(0x1deab,23,35),(0x33b86,24,34),(0x9f7fc,24,35),(0x7f88c,24,44),(0xd9538,24,52),(34786,24,53),(0x101130,24,56),(0x4f96f,25,35),(0x9ad2d,25,44),(577,26,34),(0x109720,26,35),(0x6d58d,26,44),(0x36244,26,48),(0x20d2f,27,34),(0x459dd,27,56),(0x1d8d8,29,29),(0x66456,30,35),(0x2286e,31,44),(71265,32,35),(0x23c81,33,56),(0x57ddf,34,49),(0x2bdde0,35,45),(0x241164,35,51),(0xefb49,35,53),(4797,38,56),(1874,39,45),(0x74917,43,56),(0x114bb9,44,45),(0x1a2b12,44,46),(0x110286,44,48),(0xf33b9,44,51),(0x1000e9,44,53),(0x122b02,44,56),(0x65776,45,49),(0x45084,45,50),(0x2b8b7,45,53),(0x30f98,46,49),(0x1169d1,46,52),(0x116304,46,56),(38924,47,56),(0x103f14,48,53),(0x30214,50,50),(0x5bbc9,50,51),(0xa916a,50,53),(0xa9026,51,52),(0x38da3,51,54),(0x51e30,51,55),(0xd386c,53,53),(0x35f40,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(22813,![2,0,1,1,3,-1,-1,-2,-1,-3,0,1,4]),(472,![21,4,10,6,26,-8,-8,-21,-8,-29,-1,6,40]),(297,![29,-34,-40,-23,-15,12,12,0,12,-15,4,-10,10]),(1007,![6,-5,-1,39,-9,0,0,-10,0,-40,37,2,-37])]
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
theorem conclusion : AffineWireTree.Solves t9695 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9695

namespace W113Vega13.C00.N9697
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9697
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9697.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x11dd2fa035fdc9b2b2bc72,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13902012b020b04]⟩,⟨2,0x10ec2d090e2f02aecd124,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020132020304]⟩,⟨2,0x27564f2ef70ef800761b6,0x1000100211100,[.raw 2 0x1fdfd5f 23 0x139020a35052e0a2c05251e230a22021d061b02191413]⟩,⟨2,0xe0cb9da75ab2d7852f42,0x1000210111100,[.raw 2 0x1ff755f 21 0xa3905350a2e052c0a2402190618020f1411013102]⟩,⟨2,0x967e1f9eabdc25f91aad4,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x3a2bf9a16603650bf828e,0x100102111000,[.raw 2 0x37df57f 8 0x13502012b020204]⟩,⟨2,0x39c9042133e226be3c442,0x1001010121001,[.raw 2 0x1f7777d 10 0x12d0201390138012f06]⟩,⟨2,0x11672fddc5575d2bc91b4,0x100101112000,[.raw 2 0x37dd5ff 8 0x13502012c020204]⟩,⟨2,0x23d6bbd357308c94e45fc,0x111011200011,[.raw 2 0x3575ff5 23 0xa35052e0a2c05251e230a22021d061b02191413013902]⟩,⟨2,0x5fa3c257a59f03bb5fe8,0x110101020110,[.raw 2 0x35ddfd7 10 0x1390138012f06012d02]⟩,⟨2,0x26ba26d261cb5def1c0b2,0x111201000011,[.raw 2 0x357dff5 21 0x131020a3905350a2e052c0a2402190618020f1411]⟩,⟨2,0x329609540100c53a5614,0x1010010002111,[.raw 2 0x1df7fd5 12 0x139012e012c060135020904]⟩,⟨2,0x1fb59c1f1ac3a481f717c,0x2010010001111,[.raw 2 0x3df7f55 12 0x139012e012c060132020b04]⟩,⟨2,0x3a12d95ae7d892806532,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013502]⟩,⟨2,0x2f77f39e8e61eacd084ee,0x110101020010,[.raw 2 0x35ddff7 8 0x13302012d020204]⟩,⟨2,0x298ec246b98685f7c700,0x111001020011,[.raw 2 0x357dff5 21 0x138020a3905350a2e052c0a2402190618020f1411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9697.length) := [(0x1524a7d8958b6fa8a0d8c,11,19),(0x1087937f46ff7f26cca9c,13,18),(0x26474a98c6adc57228114c,13,35),(0x462a4815af13d8d96b894,13,44),(0xd5115b68bcf39915efb0,13,53),(0x98afdd64a5dbd9202811c,13,56),(0x12546d3f1020bcf0add838,14,14),(0x1bf8241bfde8976584760,14,19),(0x76d8371c8968cd5f1d6b6,15,44),(0x60e99c93429fb565f4872,15,57),(0x1f78c8536d657c85a1418,16,33),(0x8a34f9080410debf9894,17,19),(0xf7ae8c092fbbe8407828,17,25),(0xb4060c875130e9580f0c,18,25),(0xb7f36ed543d499eee958,18,26),(0x174153b179b653d040ea0,18,51),(0x7e6171c5fa69dbe793334,19,53),(0x6a15fb3c926eff3e3f376,19,57),(0x95cbca190535cbcf6444,20,27),(0x1c20f1f524afa475c259e,21,50),(0x16872529b842501bed22c,23,24),(0x3841e3ea495f48eb84b3c,23,34),(0x705a468182ff79719748c,24,24),(0x4a268a64408f2f94b569c,24,28),(0x2db3e59f93f904c38cabc,24,30),(0x416ec2cd3223898c572f0,24,42),(0x4f01bc001eb5c491f350c,24,50),(0x3bf539bcd3639ff9f23d0,25,44),(0x2669fc5528bbd771cfa08,25,56),(0x65e18611fa993eecfa340,26,34),(0x12b91b8a99bfd1d28e46e8,26,35),(0x277afff0a19ebae7b9301e,26,44),(0x337f80fb577a1ca5316a7e,26,53),(0x233a436838884ecf18244,27,32),(0x2e4681f0ec88d42a2e3d2,27,47),(0x5957e2e978af68cc5bf06,27,50),(0x24c33a74c1e8bdc4f7774,28,51),(0x42c9e91ec77a0172e2954,29,29),(0x37b247588a864b08663e,29,40),(0xa67e8105850bff996ddc,29,41),(0x1db362c771343930e0e9a,29,42),(0xa1258e20d2daa8cd502e6,29,50),(0xaece2b600c6f524dfd60a,30,44),(0x222b82f443e9d7dd0cb00,30,49),(0xcbbd533a9a8061a212d3c,31,34),(0x41e8575573ee9e238519c,31,36),(0x39f0c2d3f5bb4c80d626,32,42),(0x813f63764173000b0feec,33,34),(0x1423f095696cb8b398dfbe,33,51),(0x2fd49c798f34536217c4e,33,53),(0x25ed231a0c5c769679db8,34,38),(0x12fe9020fd496a04e340,35,38),(0x69e405fc5ed0e7809698c,35,39),(0x767f15900fa56f3a67eb8,35,41),(0x32e497688f0874d46c85c,35,42),(0x6419f0ff705cfa8ffffdf,38,44),(0xccfdc0e1892cc2a28605,38,50),(0x6e73f5d612dc32a32c74a,38,53),(0x2c67f007f193ea3f79dca,38,57),(0x3283ee282228bfed1a7e7,39,46),(0x175c871feb0279727cf62,39,51),(0xe55caa8874987063c5cf,39,53),(0x1d05eab2b6e814f4ea561,39,57),(0xa3ccf1afeb9fc2cca9e7,40,44),(0x95d055f85b8290734a0b,40,45),(0x4ffd8c87baca1f103fea1,40,46),(0x2424027a7bb557446ce30,40,53),(0x18f6866c92d4e31a4f864,40,57),(0x40dcc62c4c78c7318a183,41,44),(0x21fbd97535820ecaa895b,41,53),(0x5d1a6b7a47b74db247f2,41,56),(0x24c2e07bcf4500a8c82fc,41,57),(0x3fe6320086eb69f64c4ac,42,46),(0x415a55e798ca63a673,42,51),(0x683d0706f6902e87aa65,42,57)]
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
theorem conclusion : AffineWireTree.Solves t9697 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9697

namespace W113Vega13.C00.N9699
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9699
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9699.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,86323,0x110201000111,[.raw 2 0x35fdfd5 29 0x134020f3919350f330f320f2d232c05251e24142202191c18140b4b19]⟩,⟨2,0x2e232,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x2c3f9,0x11012000011,[.raw 2 0x3d77ff5 10 0x13a020135020c020206]⟩,⟨2,14029,0x21011000011,[.raw 2 0x3f75ff5 8 0x13a020136020b04]⟩,⟨2,0x1f8d7,0x1120100111100,[.raw 2 0x17df55f 8 0x136020b04013a02]⟩,⟨2,422,0x1001102111000,[.raw 2 0x1f5f57f 8 0x132020304012e02]⟩,⟨2,52959,0x1001120111000,[.raw 2 0x1f5f57f 29 0xf3919350f330f320f2d232c05251e24142202191c18140b4b19012e02]⟩,⟨2,43436,0x100102111000,[.raw 2 0x37df57f 8 0x13502012b020204]⟩,⟨2,0x239e7,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,54213,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013202]⟩,⟨2,0x19363,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020135020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9699.length) := [(13092,0,0),(24749,0,1),(23889,0,2),(23498,0,3),(25698,0,4),(24458,0,5),(24568,0,6),(22614,0,7),(24225,0,8),(25357,0,9),(23697,0,10),(25108,0,11),(25661,0,12),(0xfc21a,0,51),(12064,1,1),(23512,1,2),(23605,1,3),(24041,1,4),(24561,1,5),(24571,1,6),(24929,1,7),(24162,1,8),(24978,1,9),(24378,1,10),(24779,1,11),(24534,1,12),(1156,1,48),(12139,2,2),(24669,2,3),(23907,2,4),(24596,2,5),(24564,2,6),(24659,2,7),(24914,2,8),(23716,2,9),(24768,2,10),(23725,2,11),(24443,2,12),(0x239b4d,2,34),(0x10070b,2,51),(12529,3,3),(23800,3,4),(24546,3,5),(24458,3,6),(24908,3,7),(24623,3,8),(23165,3,9),(25287,3,10),(23668,3,11),(24360,3,12),(12673,4,4),(24666,4,5),(24688,4,6),(22842,4,7),(24275,4,8),(24575,4,9),(24351,4,10),(24720,4,11),(25968,4,12),(12228,5,5),(24364,5,6),(24012,5,7),(24294,5,8),(24378,5,9),(24385,5,10),(24469,5,11),(24698,5,12),(12190,6,6),(24008,6,7),(24196,6,8),(24408,6,9),(24373,6,10),(24467,6,11),(24645,6,12),(13567,7,7),(24349,7,8),(24301,7,9),(24701,7,10),(24192,7,11),(21990,7,12),(12858,8,8),(24555,8,9),(23675,8,10),(24163,8,11),(23596,8,12),(13155,9,9),(23073,9,10),(25485,9,11),(24252,9,12),(0x47642,9,51),(12711,10,10),(23676,10,11),(24490,10,12),(12492,11,11),(24555,11,12),(0x51177,11,26),(0x343985,11,35),(0x3d7b7,11,45),(0x5d031,11,53),(0x11da2c,11,54),(0x74577,11,55),(0xa7302,11,58),(13410,12,12),(39441,12,24),(0xf90d0,12,35),(0x4a162,12,48),(6088,12,50),(0xbaa20,12,54),(0x4b979,14,51),(78248,15,44),(58192,15,53),(87521,16,54),(84251,17,36),(43251,17,51),(65858,21,51),(12939,22,51),(45178,23,51),(0x89ec0,24,34),(0x42740,24,35),(0x92739,24,44),(0x69d00,24,52),(45009,24,53),(0x5007e,25,35),(0x3f87f,25,44),(22541,25,48),(0x1207a0,26,34),(0xa148a,26,35),(5632,26,39),(0x51034,26,48),(0x1fcf1,26,53),(43396,28,51),(0xddcfd,32,36),(0x8e836,32,53),(0x1a3e7,33,51),(0x1b19b9,34,36),(2020,34,39),(0x24abae,34,46),(0x13a72a,34,48),(0x1538fe,34,53),(0x257be2,34,54),(0x22f0e4,34,58),(0x792c6,35,44),(0xe1554,35,45),(0x12cbb7,35,53),(0x39b6d,36,44),(0xc4ef7,36,48),(0xfc115,36,49),(0xeb8de,36,56),(0x72a77,44,44),(0x1a42cd,44,45),(0x3b2502,44,46),(0xbd7f6,44,48),(0x1a0bf,44,51),(0x143647,44,53),(0x2064b,44,58),(0x91bcc,45,53),(913,46,49),(0x1b477b,46,52),(0x313f8,46,57),(0x4f55e,46,58),(0x7ba6a,48,53),(0x49d09,51,54),(0x2e220,51,56),(0x102d00,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(375,![14,-40,-35,-33,-25,6,6,30,20,6,5,1,-8]),(706,![40,-4,-15,-18,26,3,3,-31,-3,7,-5,5,26]),(1046,![6,1,-21,-28,-21,-4,-4,39,17,35,-22,16,-40]),(963,![25,19,-6,-19,22,4,4,-38,-8,40,-29,28,30]),(7945,![0,1,4,0,-1,-1,-1,0,0,0,1,3,-1]),(3348,![1,-10,-40,0,7,12,12,-1,1,-2,-8,-26,6]),(46,![2,-17,13,3,0,-1,-1,-17,40,0,-16,-8,-4])]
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
theorem conclusion : AffineWireTree.Solves t9699 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9699

namespace W113Vega13.C00.N9700
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9700
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9700.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x38856ffdcf49e14da0,0x110201000111,[.raw 2 0x35fdfd5 29 0x134020f3919350f330f320f2d232c05251e24142202191c18140b4b19]⟩,⟨2,0xc98f3477b02090fb20,0x1001210111000,[.raw 2 0x1f7757f 29 0xf3919350f330f320f2d232c05251e24142202191c18140b4b19013402]⟩,⟨2,0x10d371f1cfa62dcba30,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x11a80395427b834be18,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x632f07bbbf95d63cf6,0x110021000111,[.raw 2 0x35fdfd5 29 0x12e020f3919350f330f320f2d232c05251e24142202191c18140b4b19]⟩,⟨2,0x3b3c726e908da82142,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020132020304]⟩,⟨2,0x35e027c49f60292a82,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0xda96ba315a8e4350c6,0x2100100111100,[.raw 2 0x37df55f 6 0x13a02012b02]⟩,⟨2,0x4d08cd07ebbcab16de,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13a02013902]⟩,⟨2,0x3053faeb962b1ca792,0x100102111100,[.raw 2 0x37df55f 8 0x135020204012b02]⟩,⟨2,0x13c9b6adc123dbbf2,0x110101020010,[.raw 2 0x35ddff7 8 0x13302012d020204]⟩,⟨2,0x74cc890d170121ca60,0x211011000011,[.raw 2 0x3d75ff5 6 0x13902013a02]⟩,⟨2,0x516c77268186e71478,0x100101211000,[.raw 2 0x37ddd7f 10 0x13502012b0222020206]⟩,⟨2,0xa964b9e6975191540,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x9f9a8912de2b8a5e,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12b0222020206013502]⟩,⟨2,0x44362d58f3e7deb94,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013502]⟩,⟨2,0x8d43d5c8d1123887ec,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020135020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9700.length) := [(0x192840878b7742168c,14,29),(0xcf981105db8ba8ec16,14,58),(0x3b0e2282c2cb4bf8404,15,44),(0x85036cf0d18373eb42,16,46),(0x218fdf658ba2eb085b0,17,51),(0x12026934d6262168518,17,58),(0xb4d16c9155f574c42e,18,51),(0xdfd6546e8592d67c0c,19,56),(0x3ab714ee82267358aa,19,58),(0x3a93c3b3764e8a70348,20,35),(0xaa9c809cacadf9e516,21,51),(0xea91eacc794a50080,21,54),(0x60da64923d6a4fadba,22,44),(0x1b290a523aa761aa300,22,51),(0x62faef4bf5c6896610,22,54),(0x156799dc91e3bd68fa8,23,34),(0x96e2223354d587fbec,24,24),(0x5b1faec6da197c9f028,24,34),(0x1e5b428e5f1b82e990,24,39),(0x1f6bf2cbe999ab69d4,24,42),(0x378bdcf5e32e9b443c0,24,49),(0x5e4a6c8debfbb3da6cc,25,35),(0x6f98f645f1996a29628,25,44),(0x4154d8a14790bd20ee,25,48),(0x243b12252b2c9b04b8a,25,50),(0xac80d09dffcf3212d2,25,53),(0x48c729c5156fbfca24,25,55),(0x7275b948e671ddcb8ac,26,35),(0x8f73c50ff153d490,26,39),(0x262f0d1e79c83698528,26,44),(0x133575e2ebb9642ed92,26,51),(0x27a8cda7ca1c7d19196,26,53),(0x226329bddf4c249e2d4,26,58),(0x1a3d5b087ec3c95bdf8,27,34),(0xa6c6f112c3764e03bc,29,29),(0xe084c856ce6c3bc3e6,29,50),(0x3bcfa8cdb826e282b2,30,44),(0xbd85bdb73bbaa23858,31,36),(0x1949417a3f470f86390,31,44),(0x31f4e00472bc789ce20,32,34),(0x2ad66a940e2fd5206d0,32,35),(0x4d57a5866361dc9e0d0,32,36),(0x187bfb3f1de4b3df884,32,44),(0x1b392f84fd7085c5566,32,51),(0x1620d65d28f5fc7774c,32,53),(0x2628dfc06234b23b26c,33,34),(0xf569ecf72c43801200,33,35),(0x92ec9f52af42272596,33,51),(0xe761d59bcaebbda9b8,33,58),(0x5dc0aeb286e7029ca,34,40),(0x152636f051a1e159c4,35,38),(0x332dadf4da1e51bf2,35,39),(0x4ce0c0c286af7e4a0a,35,40),(0x1765c9228dbdf36138a,35,48),(0x2b9387644324e264484,36,54),(0x1ca48f5d549c6f844a,39,46),(0x12b33ef729d4ddbe64,40,45),(0x335d956d9377fb5fec,40,53),(0x4f4f63f51cbec4e9ca4,44,45),(0x6afac7f27f44e5c7672,44,48),(0x1703aeddf29832f1ae0,45,50),(0x9def60c8769a96cd2ef,46,49),(0x57f4c1c2fe30bffa8b5,48,53),(0x181d79b0a63984fac17,50,50),(0xefb4d9017a93c8c0ca,50,54),(0x179b0f8f2afc7a8666c,50,55),(0x435eca2082b2c703d3e,51,52),(0x358b9231a33117e8056,52,52),(0x29b60fd02cb836251e5,52,58),(0x2b5e4ffbf64f0d8ce06,53,53),(0x1594605ffe881384bad,54,54),(0x94e31fc166e8d0fcca,56,56),(0x31397bb5d3b1c903ed6,56,58),(0x52d61abcb2f2c8d3c4d,58,58)]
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
theorem conclusion : AffineWireTree.Solves t9700 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9700

namespace W113Vega13.C00.N9701
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9701
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9701.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x18944,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x28a6c,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x1da96,0x1001210111000,[.raw 2 0x1f7757f 26 0x32377d351933192d7d2c0329022832240a1d6418029315013402]⟩,⟨2,0x2a24f,0x110201000111,[.raw 2 0x35fdfd5 26 0x1340232377d351933192d7d2c0329022832240a1d6418029315]⟩,⟨2,59503,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020132020304]⟩,⟨2,0x31167,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020135020204]⟩,⟨2,9220,0x1001010200110,[.raw 2 0x1f77fd7 27 0x1370205350a340a2d052c01283224322308210420021d081c3717]⟩,⟨2,0x1d948,0x100102111100,[.raw 2 0x37df55f 8 0x135020204012b02]⟩,⟨2,39017,0x1001010200111,[.raw 2 0x1f77fd5 27 0x1370134012d0601963519337d2c192b0429012832226e2002ac11]⟩,⟨2,173,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013202]⟩,⟨2,8562,0x110010201111,[.raw 2 0x35f7f55 10 0x12e0222020306013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9701.length) := [(14554,0,0),(28705,0,1),(28293,0,2),(27897,0,3),(28349,0,4),(27892,0,5),(28634,0,6),(27952,0,7),(28708,0,8),(28761,0,9),(27493,0,10),(29073,0,11),(29347,0,12),(14639,1,1),(29030,1,2),(29044,1,3),(29128,1,4),(28287,1,5),(27909,1,6),(27419,1,7),(27779,1,8),(28202,1,9),(27958,1,10),(28820,1,11),(28838,1,12),(14528,2,2),(29216,2,3),(29050,2,4),(28589,2,5),(27837,2,6),(27747,2,7),(27642,2,8),(28055,2,9),(28482,2,10),(28405,2,11),(28274,2,12),(0x22be7b,2,34),(72577,2,48),(14808,3,3),(29158,3,4),(28879,3,5),(27651,3,6),(27793,3,7),(27452,3,8),(27771,3,9),(28956,3,10),(28045,3,11),(27708,3,12),(0x6a05b,3,48),(0x1a18ae,3,53),(14500,4,4),(28497,4,5),(27905,4,6),(27685,4,7),(27740,4,8),(28031,4,9),(28442,4,10),(28527,4,11),(28308,4,12),(14384,5,5),(28160,5,6),(28585,5,7),(28122,5,8),(28081,5,9),(28999,5,10),(27921,5,11),(27718,5,12),(14439,6,6),(28825,6,7),(29010,6,8),(28785,6,9),(28153,6,10),(28523,6,11),(28694,6,12),(14734,7,7),(28986,7,8),(28545,7,9),(28911,7,10),(27817,7,11),(27853,7,12),(14592,8,8),(28878,8,9),(28118,8,10),(28515,8,11),(28729,8,12),(14355,9,9),(27991,9,10),(28685,9,11),(28828,9,12),(14688,10,10),(27553,10,11),(27326,10,12),(14542,11,11),(29278,11,12),(0x2ad34,11,24),(0x3c3f8,11,27),(0x100dcf,11,32),(54560,11,40),(0x342d5,11,43),(0x105ae0,11,44),(0xe6a24,11,46),(0x1e538c,11,55),(14768,12,12),(68290,13,44),(0x1eae9,14,45),(0x72fa7,14,51),(0x1cec3,15,44),(0x496d1,17,45),(0x34dc8,18,45),(75121,18,46),(0x8d73d,18,51),(0x21b25,21,34),(99129,22,55),(0x13f096,24,34),(0x24bd5,24,44),(0x7bd31,24,48),(0x1a910,24,53),(90548,24,55),(99483,26,34),(0x27cbc,26,35),(36831,26,48),(0x41ff7,26,55),(84245,28,48),(0x1d7d4,28,55),(32907,29,29),(0x44e88,29,34),(0x1df0b,29,48),(859,29,51),(10947,29,55),(38528,30,55),(0x2db9c,31,48),(0x61d15,32,34),(0x1d0ef,32,36),(0x420a4,32,48),(0x7910e,32,53),(0xfe53d,33,34),(0x16b7e4,34,46),(0x1ced5,34,50),(0x266fc4,35,36),(0x3a8ead,35,45),(0x261b84,35,51),(31398,36,38),(0x4873a9,36,44),(0x35c8c,36,46),(26799,38,55),(61072,39,55),(18623,40,44),(49781,40,45),(46541,40,55),(0x2d4dfd,44,45),(0x330408,44,46),(0x194d82,44,48),(0x2030d,44,50),(0x180e97,44,51),(0x9297d,44,53),(0x163071,44,55),(0xcea41,45,48),(0x168cb3,45,49),(0xcbe35,45,50),(0xe9357,45,55),(0x235e4,46,48),(0x1334fc,46,52),(0xf0084,46,53),(1464,49,51),(0x17241c,50,51),(0x1b42a6,51,52),(0xa2e46,53,53),(0xe85ce,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1200,![23,36,20,11,22,-13,-11,-40,-16,-1,-27,27,28]),(1289,![24,-12,-24,-40,-21,-19,23,9,29,22,-27,18,30]),(17126,![4,-1,4,0,-1,0,-1,2,0,-3,0,0,0])]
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
theorem conclusion : AffineWireTree.Solves t9701 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9701

namespace W113Vega13.C00.N9702
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9702
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9702.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,72313,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013502]⟩,⟨2,0x1c0c2,0x110201000111,[.raw 2 0x35fdfd5 35 0x13402323601fa354b333232192d02ac2c07290328322464220a1901fa180a10058a1b]⟩,⟨2,0x28ce0,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x2c55a,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,29530,0x1001210111000,[.raw 2 0x1f7757f 35 0x323601fa354b333232192d02ac2c07290328322464220a1901fa180a10058a1b013402]⟩,⟨2,0x4fd9a,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020135020204]⟩,⟨2,47020,0x1011010002111,[.raw 2 0x1d77fd5 8 0x12c020204013502]⟩,⟨2,60459,0x100102111100,[.raw 2 0x37df55f 8 0x135020204012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9702.length) := [(23210,0,0),(47540,0,1),(46738,0,2),(48635,0,3),(47978,0,4),(47871,0,5),(47919,0,6),(47578,0,7),(46542,0,8),(47947,0,9),(47509,0,10),(46912,0,11),(46544,0,12),(0x33fc18,0,51),(23507,1,1),(47231,1,2),(46724,1,3),(47156,1,4),(47546,1,5),(47595,1,6),(48061,1,7),(47880,1,8),(47473,1,9),(47873,1,10),(47226,1,11),(47751,1,12),(23045,2,2),(46501,2,3),(48026,2,4),(47929,2,5),(47960,2,6),(47742,2,7),(47098,2,8),(48649,2,9),(47424,2,10),(46427,2,11),(48967,2,12),(0x6bcaea,2,34),(24028,3,3),(47931,3,4),(47827,3,5),(47779,3,6),(47205,3,7),(47546,3,8),(47142,3,9),(47652,3,10),(47183,3,11),(46908,3,12),(23493,4,4),(47405,4,5),(47404,4,6),(47746,4,7),(47935,4,8),(46679,4,9),(47885,4,10),(47938,4,11),(46412,4,12),(23694,5,5),(47334,5,6),(47349,5,7),(47670,5,8),(47148,5,9),(47460,5,10),(47872,5,11),(47160,5,12),(23655,6,6),(47331,6,7),(47627,6,8),(47107,6,9),(47450,6,10),(47850,6,11),(47143,6,12),(0xfe79d,6,34),(23466,7,7),(47467,7,8),(47829,7,9),(47045,7,10),(47698,7,11),(48381,7,12),(23423,8,8),(48268,8,9),(47207,8,10),(47059,8,11),(48065,8,12),(23383,9,9),(47801,9,10),(48189,9,11),(47187,9,12),(23575,10,10),(47515,10,11),(47837,10,12),(0x5685fb,10,36),(23325,11,11),(48108,11,12),(23698,12,12),(0x7186f,12,29),(0x4be1b6,12,44),(0xc30d6,12,45),(0x1dadea,12,50),(0x39af4,13,54),(0x481e1,14,26),(0xecf80,14,36),(0x8b9b8,14,46),(0x5773f,14,54),(0x40eca,15,44),(96647,15,54),(34349,16,29),(11118,17,54),(0x3a326,18,54),(90345,21,34),(2525,21,51),(0x6f5f3,22,51),(0x2b3fd,22,54),(0x6452c,23,34),(0x7e497,24,34),(4833,24,39),(0xd0df3,24,44),(0x237f3,24,48),(0x1faf7,24,50),(0x51767,24,52),(6459,24,54),(21203,25,34),(49545,25,48),(94007,25,51),(7265,26,29),(21489,26,32),(0x5e0ba,26,34),(0x8e877,26,35),(16572,26,48),(15032,26,49),(0x415a9,29,51),(37508,29,54),(0x2775f,32,34),(0xa5e67,32,35),(0x8b54b,32,51),(0x28d94,32,53),(0x1935b,33,35),(0x28b099,34,35),(36686,34,38),(0x1aa808,34,45),(0x24df32,34,46),(0xcb4bb,34,54),(0x60e44,35,35),(0x2b4e10,35,36),(0x3cc3f0,35,44),(0x211d8c,35,45),(0xbeb52,35,51),(0x13c8af,35,53),(809,36,38),(0x38ec2b,36,44),(0x82b0a,36,48),(0xad46d,36,50),(20085,37,54),(14719,39,45),(28336,40,54),(0x58ce6,43,44),(0x7b7c6,43,46),(0x53434,44,44),(0x25d399,44,45),(0x2a6a9f,44,46),(0x9db75,44,51),(0x18f9b8,44,54),(0x7845e,45,48),(0x11ed36,45,50),(0x7593c,46,50),(0x7d6a3,46,51),(0x6fe08,46,52),(0x1922a1,50,54),(0x6c838,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(29521,![1,4,2,2,2,-1,-1,-4,-1,1,-3,2,2]),(719,![12,36,19,15,20,-11,-11,-40,-12,8,-28,19,19]),(2276,![28,-13,-24,40,17,8,8,-16,-10,-12,0,-4,-39]),(1119,![40,-14,-14,-22,4,0,0,-10,17,-6,1,-2,22]),(1434,![20,1,40,3,-24,-13,-13,5,22,-30,7,28,-24])]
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
theorem conclusion : AffineWireTree.Solves t9702 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9702

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve9702 : AffineWireTree.Solves t9702 goal := N9702.conclusion
theorem solve9701 : AffineWireTree.Solves t9701 goal := N9701.conclusion
theorem solve9700 : AffineWireTree.Solves t9700 goal := N9700.conclusion
theorem solve9699 : AffineWireTree.Solves t9699 goal := N9699.conclusion
theorem solve9698 : AffineWireTree.Solves t9698 goal := AffineWireTree.combine t9698 l9698 goal solve9699 solve9700
theorem solve9697 : AffineWireTree.Solves t9697 goal := N9697.conclusion
theorem solve9696 : AffineWireTree.Solves t9696 goal := AffineWireTree.combine t9696 l9696 goal solve9697 solve9698
theorem solve9695 : AffineWireTree.Solves t9695 goal := N9695.conclusion
theorem solve9694 : AffineWireTree.Solves t9694 goal := AffineWireTree.combine t9694 l9694 goal solve9695 solve9696
theorem solve9693 : AffineWireTree.Solves t9693 goal := AffineWireTree.combine t9693 l9693 goal solve9694 solve9701
theorem solve9692 : AffineWireTree.Solves t9692 goal := AffineWireTree.combine t9692 l9692 goal solve9693 solve9702
theorem solve9691 : AffineWireTree.Solves t9691 goal := N9691.conclusion
theorem solve9690 : AffineWireTree.Solves t9690 goal := N9690.conclusion
theorem solve9689 : AffineWireTree.Solves t9689 goal := N9689.conclusion
theorem solve9688 : AffineWireTree.Solves t9688 goal := N9688.conclusion
theorem solve9687 : AffineWireTree.Solves t9687 goal := N9687.conclusion
theorem solve9686 : AffineWireTree.Solves t9686 goal := AffineWireTree.combine t9686 l9686 goal solve9687 solve9688
theorem solve9685 : AffineWireTree.Solves t9685 goal := N9685.conclusion
theorem solve9684 : AffineWireTree.Solves t9684 goal := AffineWireTree.combine t9684 l9684 goal solve9685 solve9686
theorem solve9683 : AffineWireTree.Solves t9683 goal := AffineWireTree.combine t9683 l9683 goal solve9684 solve9689
theorem solve9682 : AffineWireTree.Solves t9682 goal := AffineWireTree.combine t9682 l9682 goal solve9683 solve9690
theorem solve9681 : AffineWireTree.Solves t9681 goal := AffineWireTree.combine t9681 l9681 goal solve9682 solve9691
theorem solve9680 : AffineWireTree.Solves t9680 goal := N9680.conclusion
theorem solve9679 : AffineWireTree.Solves t9679 goal := N9679.conclusion
theorem solve9678 : AffineWireTree.Solves t9678 goal := N9678.conclusion
theorem solve9677 : AffineWireTree.Solves t9677 goal := AffineWireTree.combine t9677 l9677 goal solve9678 solve9679
theorem solve9676 : AffineWireTree.Solves t9676 goal := N9676.conclusion
theorem solve9675 : AffineWireTree.Solves t9675 goal := N9675.conclusion
theorem solve9674 : AffineWireTree.Solves t9674 goal := AffineWireTree.combine t9674 l9674 goal solve9675 solve9676
theorem solve9673 : AffineWireTree.Solves t9673 goal := AffineWireTree.combine t9673 l9673 goal solve9674 solve9677
theorem solve9672 : AffineWireTree.Solves t9672 goal := AffineWireTree.combine t9672 l9672 goal solve9673 solve9680
theorem solve9671 : AffineWireTree.Solves t9671 goal := N9671.conclusion
theorem solve9670 : AffineWireTree.Solves t9670 goal := N9670.conclusion
theorem solve9669 : AffineWireTree.Solves t9669 goal := N9669.conclusion
theorem solve9668 : AffineWireTree.Solves t9668 goal := AffineWireTree.combine t9668 l9668 goal solve9669 solve9670
theorem solve9667 : AffineWireTree.Solves t9667 goal := N9667.conclusion
theorem solve9666 : AffineWireTree.Solves t9666 goal := AffineWireTree.combine t9666 l9666 goal solve9667 solve9668
theorem solve9665 : AffineWireTree.Solves t9665 goal := AffineWireTree.combine t9665 l9665 goal solve9666 solve9671
theorem solve9664 : AffineWireTree.Solves t9664 goal := AffineWireTree.combine t9664 l9664 goal solve9665 solve9672
theorem solve9663 : AffineWireTree.Solves t9663 goal := AffineWireTree.combine t9663 l9663 goal solve9664 solve9681
theorem solve9662 : AffineWireTree.Solves t9662 goal := AffineWireTree.combine t9662 l9662 goal solve9663 solve9692
theorem solve9661 : AffineWireTree.Solves t9661 goal := N9661.conclusion
theorem solve9660 : AffineWireTree.Solves t9660 goal := N9660.conclusion
theorem solve9659 : AffineWireTree.Solves t9659 goal := AffineWireTree.combine t9659 l9659 goal solve9660 solve9661
theorem solve9658 : AffineWireTree.Solves t9658 goal := N9658.conclusion
theorem solve9657 : AffineWireTree.Solves t9657 goal := N9657.conclusion
theorem solve9656 : AffineWireTree.Solves t9656 goal := AffineWireTree.combine t9656 l9656 goal solve9657 solve9658
theorem solve9655 : AffineWireTree.Solves t9655 goal := N9655.conclusion
theorem solve9654 : AffineWireTree.Solves t9654 goal := AffineWireTree.combine t9654 l9654 goal solve9655 solve9656
theorem solve9653 : AffineWireTree.Solves t9653 goal := AffineWireTree.combine t9653 l9653 goal solve9654 solve9659
theorem solve9652 : AffineWireTree.Solves t9652 goal := AffineWireTree.combine t9652 l9652 goal solve9653 solve9662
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
    have v9652 : Valid t9652 x := by
      refine push_valid 38 t9554 ⟨negLinear l9554, true⟩ x v9554 ?_
      change 0 < evalLinear (negLinear l9554) x
      rw [evalLinear_neg, e9554]
      exact neg_pos.mpr (hneg 4781 (by decide))
    exact solve9652 x (fun j => hw.nonneg _) (weights_mass w hw) v9652
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1.H2 := W113Vega13.PhysicalCase.solution
