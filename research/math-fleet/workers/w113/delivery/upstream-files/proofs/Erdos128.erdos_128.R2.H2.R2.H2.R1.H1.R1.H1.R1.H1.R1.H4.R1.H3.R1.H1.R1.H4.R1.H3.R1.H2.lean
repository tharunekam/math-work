import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
def t9882 := AffineClosure.positive t9881 l9881
def l9882 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t9916 := AffineClosure.negative t9882 l9882
def l9916 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t9917 := AffineClosure.positive t9916 l9916
def l9917 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t9918 := AffineClosure.positive t9917 l9917
def l9918 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t9919 := AffineClosure.positive t9918 l9918
def l9919 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t9920 := AffineClosure.positive t9919 l9919
def l9920 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t9921 := AffineClosure.positive t9920 l9920
def t9922 := AffineClosure.negative t9920 l9920
def t9923 := AffineClosure.negative t9919 l9919
def l9923 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t9924 := AffineClosure.positive t9923 l9923
def l9924 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t9925 := AffineClosure.positive t9924 l9924
def l9925 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t9926 := AffineClosure.positive t9925 l9925
def l9926 : Linear 13 := ![-1,1,1,1,1,-1,-1,-1,1,-1,1,1,-1]
def t9927 := AffineClosure.positive t9926 l9926
def t9928 := AffineClosure.negative t9926 l9926
def t9929 := AffineClosure.negative t9925 l9925
def t9930 := AffineClosure.negative t9924 l9924
def t9931 := AffineClosure.negative t9923 l9923
def t9932 := AffineClosure.negative t9918 l9918
def l9932 : Linear 13 := ![1,-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1]
def t9933 := AffineClosure.positive t9932 l9932
def l9933 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t9934 := AffineClosure.positive t9933 l9933
def l9934 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t9935 := AffineClosure.positive t9934 l9934
def l9935 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t9936 := AffineClosure.positive t9935 l9935
def t9937 := AffineClosure.negative t9935 l9935
def l9937 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t9938 := AffineClosure.positive t9937 l9937
def t9939 := AffineClosure.negative t9937 l9937
def t9940 := AffineClosure.negative t9934 l9934
def t9941 := AffineClosure.negative t9933 l9933
def l9941 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t9942 := AffineClosure.positive t9941 l9941
def l9942 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t9943 := AffineClosure.positive t9942 l9942
def l9943 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t9944 := AffineClosure.positive t9943 l9943
def t9945 := AffineClosure.negative t9943 l9943
def t9946 := AffineClosure.negative t9942 l9942
def t9947 := AffineClosure.negative t9941 l9941
def t9948 := AffineClosure.negative t9932 l9932
def l9948 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t9949 := AffineClosure.positive t9948 l9948
def l9949 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,1]
def t9950 := AffineClosure.positive t9949 l9949
def l9950 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t9951 := AffineClosure.positive t9950 l9950
def t9952 := AffineClosure.negative t9950 l9950
def l9952 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t9953 := AffineClosure.positive t9952 l9952
def t9954 := AffineClosure.negative t9952 l9952
def l9954 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t9955 := AffineClosure.positive t9954 l9954
def t9956 := AffineClosure.negative t9954 l9954
def t9957 := AffineClosure.negative t9949 l9949
def t9958 := AffineClosure.negative t9948 l9948
def l9958 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t9959 := AffineClosure.positive t9958 l9958
def t9960 := AffineClosure.negative t9958 l9958
def t9961 := AffineClosure.negative t9917 l9917
def l9961 : Linear 13 := ![-1,1,-1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t9962 := AffineClosure.positive t9961 l9961
def l9962 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t9963 := AffineClosure.positive t9962 l9962
def l9963 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t9964 := AffineClosure.positive t9963 l9963
def t9965 := AffineClosure.negative t9963 l9963
def l9965 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t9966 := AffineClosure.positive t9965 l9965
def l9966 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t9967 := AffineClosure.positive t9966 l9966
def t9968 := AffineClosure.negative t9966 l9966
def l9968 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t9969 := AffineClosure.positive t9968 l9968
def l9969 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t9970 := AffineClosure.positive t9969 l9969
def l9970 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t9971 := AffineClosure.positive t9970 l9970
def t9972 := AffineClosure.negative t9970 l9970
def t9973 := AffineClosure.negative t9969 l9969
def l9973 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t9974 := AffineClosure.positive t9973 l9973
def t9975 := AffineClosure.negative t9973 l9973
def t9976 := AffineClosure.negative t9968 l9968
def t9977 := AffineClosure.negative t9965 l9965
def l9977 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t9978 := AffineClosure.positive t9977 l9977
def l9978 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t9979 := AffineClosure.positive t9978 l9978
def t9980 := AffineClosure.negative t9978 l9978
def t9981 := AffineClosure.negative t9977 l9977
def l9981 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t9982 := AffineClosure.positive t9981 l9981
def t9983 := AffineClosure.negative t9981 l9981
def t9984 := AffineClosure.negative t9962 l9962
def l9984 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t9985 := AffineClosure.positive t9984 l9984
def l9985 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t9986 := AffineClosure.positive t9985 l9985
def t9987 := AffineClosure.negative t9985 l9985
def l9987 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t9988 := AffineClosure.positive t9987 l9987
def t9989 := AffineClosure.negative t9987 l9987
def t9990 := AffineClosure.negative t9984 l9984
def t9991 := AffineClosure.negative t9961 l9961
def l9991 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t9992 := AffineClosure.positive t9991 l9991
def l9992 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t9993 := AffineClosure.positive t9992 l9992
def t9994 := AffineClosure.negative t9992 l9992
def l9994 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t9995 := AffineClosure.positive t9994 l9994
def t9996 := AffineClosure.negative t9994 l9994
def l9996 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t9997 := AffineClosure.positive t9996 l9996
def l9997 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t9998 := AffineClosure.positive t9997 l9997
def t9999 := AffineClosure.negative t9997 l9997
def l9999 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t10000 := AffineClosure.positive t9999 l9999
def t10001 := AffineClosure.negative t9999 l9999
def t10002 := AffineClosure.negative t9996 l9996
def l10002 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t10003 := AffineClosure.positive t10002 l10002
def t10004 := AffineClosure.negative t10002 l10002
def l10004 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t10005 := AffineClosure.positive t10004 l10004
def l10005 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t10006 := AffineClosure.positive t10005 l10005
def t10007 := AffineClosure.negative t10005 l10005
def l10007 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t10008 := AffineClosure.positive t10007 l10007
def t10009 := AffineClosure.negative t10007 l10007
def t10010 := AffineClosure.negative t10004 l10004
def l10010 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t10011 := AffineClosure.positive t10010 l10010
def t10012 := AffineClosure.negative t10010 l10010
def l10012 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t10013 := AffineClosure.positive t10012 l10012
def l10013 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t10014 := AffineClosure.positive t10013 l10013
def t10015 := AffineClosure.negative t10013 l10013
def t10016 := AffineClosure.negative t10012 l10012
def t10017 := AffineClosure.negative t9991 l9991
def l10017 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t10018 := AffineClosure.positive t10017 l10017
def t10019 := AffineClosure.negative t10017 l10017
def l10019 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t10020 := AffineClosure.positive t10019 l10019
def l10020 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t10021 := AffineClosure.positive t10020 l10020
def l10021 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,1]
def t10022 := AffineClosure.positive t10021 l10021
def l10022 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t10023 := AffineClosure.positive t10022 l10022
def t10024 := AffineClosure.negative t10022 l10022
def l10024 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t10025 := AffineClosure.positive t10024 l10024
def t10026 := AffineClosure.negative t10024 l10024
def t10027 := AffineClosure.negative t10021 l10021
def t10028 := AffineClosure.negative t10020 l10020
def l10028 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t10029 := AffineClosure.positive t10028 l10028
def t10030 := AffineClosure.negative t10028 l10028
def l10030 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t10031 := AffineClosure.positive t10030 l10030
def t10032 := AffineClosure.negative t10030 l10030
def t10033 := AffineClosure.negative t10019 l10019
def t10034 := AffineClosure.negative t9916 l9916
def l10034 : Linear 13 := ![1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t10035 := AffineClosure.positive t10034 l10034
def l10035 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t10036 := AffineClosure.positive t10035 l10035
def l10036 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t10037 := AffineClosure.positive t10036 l10036
def t10038 := AffineClosure.negative t10036 l10036
def t10039 := AffineClosure.negative t10035 l10035
def t10040 := AffineClosure.negative t10034 l10034
def l10040 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t10041 := AffineClosure.positive t10040 l10040
def t10042 := AffineClosure.negative t10040 l10040
def l10042 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t10043 := AffineClosure.positive t10042 l10042
def l10043 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t10044 := AffineClosure.positive t10043 l10043
def t10045 := AffineClosure.negative t10043 l10043
def t10046 := AffineClosure.negative t10042 l10042
end W113Vega13.C00

namespace W113Vega13.C00.N9921
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9921
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9921.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1a97f,0x211011000011,[.raw 2 0x3d75ff5 10 0x1370133012b06013202]⟩,⟨2,60814,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x2b5aa,0x1021011000011,[.raw 2 0x1f75ff5 19 0x12b0205370532052c0a220620021d02180f0f]⟩,⟨2,0x25ca2,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1320201370133012b06]⟩,⟨2,0x249b0,0x210010000111,[.raw 2 0x3df7fd5 10 0x1370201330132012b06]⟩,⟨2,0x1a50f,0x110101010002,[.raw 2 0x35dddff 12 0x1350201320130012c020608]⟩,⟨2,97058,0x1001010101112,[.raw 2 0x1f77757 12 0x1320130012c020608013502]⟩,⟨2,66189,0x110010000112,[.raw 2 0x35f7fd7 8 0x137020131020604]⟩,⟨2,76921,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9921.length) := [(1300,0,0),(3530,0,1),(3808,0,2),(3587,0,3),(3053,0,4),(3414,0,5),(2405,0,6),(3496,0,7),(3936,0,8),(3097,0,9),(2594,0,10),(3308,0,11),(4274,0,12),(1717,1,1),(2632,1,2),(3027,1,3),(3056,1,4),(2955,1,5),(0xbbbbbd,1,6),(2787,1,7),(3262,1,8),(3200,1,9),(3793,1,10),(3697,1,11),(3023,1,12),(0x39191,1,24),(18648,1,38),(0x13ffc2,1,43),(71302,1,45),(0x3deb9f,1,50),(0xad385,1,51),(0xc5ff3,1,53),(706,2,2),(3621,2,3),(3139,2,4),(2499,2,5),(5445,2,6),(1818,2,7),(3544,2,8),(3884,2,9),(4917,2,10),(3436,2,11),(1948,2,12),(27575,2,39),(1384,3,3),(4284,3,4),(2730,3,5),(2422,3,6),(3933,3,7),(2965,3,8),(4357,3,9),(1914,3,10),(3041,3,11),(2655,3,12),(0x6609e,3,34),(0x7979ba,3,35),(0xe6f83,3,56),(2125,4,4),(2961,4,5),(2296,4,6),(3553,4,7),(3719,4,8),(3894,4,9),(2399,4,10),(3365,4,11),(2663,4,12),(0x1eac66,4,36),(0x5a670,4,44),(0xa3682,4,51),(1458,5,5),(4163,5,6),(3008,5,7),(3789,5,8),(3177,5,9),(4055,5,10),(2839,5,11),(3002,5,12),(955,6,6),(4339,6,7),(2983,6,8),(2080,6,9),(2251,6,10),(2719,6,11),(5441,6,12),(1434,7,7),(3416,7,8),(3095,7,9),(4696,7,10),(3208,7,11),(1708,7,12),(789,8,8),(3202,8,9),(3089,8,10),(3482,8,11),(2378,8,12),(1986,9,9),(1908,9,10),(3614,9,11),(3591,9,12),(1337,10,10),(2407,10,11),(4864,10,12),(1936,11,11),(3696,11,12),(1209,12,12),(0x6b7cf,13,44),(69565,13,48),(89220,15,36),(91527,20,25),(0xed4fe,24,35),(0x1a0dd5,24,36),(0x88c0c,24,44),(0x41b7e,24,48),(89814,24,51),(0x4b0da,24,55),(0x47f99,25,29),(70248,25,34),(0x58c6f,25,35),(0x226bf,25,36),(0x83088,25,49),(0x2765a,25,50),(0x4a01a,25,52),(0x1be38,25,53),(0x2a4d8,25,55),(0x73eea,25,56),(143,26,39),(0x53657,26,44),(36672,27,44),(0xc880b,29,36),(40928,29,44),(0x57b61,29,51),(0x4e53a,29,54),(0x6da6d,29,55),(0x2f655,31,44),(0x2180bf,32,36),(230,32,39),(0x1b016,32,48),(0x62f91,32,55),(12345,33,39),(0x180837,34,36),(47099,35,39),(86635,35,47),(0x6e19b,35,48),(0x457d04,36,44),(0x2d07b,36,47),(0x132a77,36,51),(0x8af35,36,53),(0x3b9da5,36,55),(6352,39,50),(4278,39,52),(54078,39,56),(9312,43,55),(0x2186e,44,46),(0x4af40,44,47),(0x5bbff,44,48),(0x154650,44,55),(0xcc786,44,56),(0x18cb3c,47,48),(0x39626,47,55),(0x67bc8,47,56),(0x4111a,48,50),(0x117ec7,51,56),(0x7927d,53,55),(0x16d3db,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(675,![7,10,1,-11,-23,0,6,-34,5,5,-7,20,40]),(184,![16,22,-12,3,34,-32,-34,3,14,14,-39,40,-10]),(1998,![4,13,35,10,2,34,-40,12,-39,-39,-16,8,18]),(102,![10,-9,-32,6,22,27,-40,24,17,-33,7,-14,-27]),(672,![18,-12,-37,13,3,-4,40,-28,-13,6,38,8,-38]),(476,![22,10,-26,-29,12,-40,-1,-3,34,0,-13,15,7]),(568,![2,16,0,-30,-24,8,15,7,-4,-40,26,0,14]),(1589,![22,0,10,-37,14,1,-1,17,-40,12,-12,-5,-22])]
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
theorem conclusion : AffineWireTree.Solves t9921 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9921

namespace W113Vega13.C00.N9922
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9922
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9922.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x278e964169b080,0x1021011000011,[.raw 2 0x1f75ff5 19 0x12b0205370532052c0a220620021d02180f0f]⟩,⟨2,0x95d1e9cf5f3a0,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x1840aa15314560,0x211011000011,[.raw 2 0x3d75ff5 10 0x1370133012b06013202]⟩,⟨2,0x31885e40dad190,0x1001010101112,[.raw 2 0x1f77757 12 0x13801340130020308013502]⟩,⟨2,0x2a3ce82b620270,0x120100111100,[.raw 2 0x37df55f 19 0x5370532052c0a220620021d02180f0f012b02]⟩,⟨2,0x80606b4e6238,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,0xaeb163b477cb8,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1320201370133012b06]⟩,⟨2,0x3d2d1dd0441640,0x110101010002,[.raw 2 0x35dddff 12 0x13502013801340130020308]⟩,⟨2,0x2885837e161460,0x210010000111,[.raw 2 0x3df7fd5 25 0x1370223381933192c0a250a23041d041804131011020d5515]⟩,⟨2,0x3c1d91687456b0,0x110020000111,[.raw 2 0x35fffd5 23 0x1370205380533052f052c052b02200219041802170f13]⟩,⟨2,0x53f23f0428c40,0x110101011002,[.raw 2 0x35ddd7f 12 0x13502030401380134013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9922.length) := [(0x2792c94fae51c80,1,17),(0x168dc030cd5f5c0,1,24),(0x12fabc9374b0a0,1,33),(0x4dbed4a478f4d50,1,54),(0x1bc1f826e2fc9c0,3,32),(0x79ca9f07b004ba0,3,35),(0x224c3f7200cf060,6,35),(0x26990fd9b61270,13,48),(0x21ca4d6a360620,15,55),(0x2dc3edd58cb9f0,16,55),(0x15f5b9631e2b0,17,39),(0x10b2a00e1a1dc0,19,44),(0x60049b1fca6db2,23,44),(0x1e4bdbf254aeb0,24,24),(0x416d6d5f391a20,24,25),(0x58393508b421c0,24,32),(0x132d28176ddbd20,24,36),(0x805134e8fadc8e,24,44),(0xc04522f2e28e78,24,48),(0x538bc7cf5b1f50,24,51),(0x2321f7a4c46f90,24,54),(0xa6fa28385b1f10,24,55),(0x10739c0a0a8b70,25,25),(0x40d22ceabccce0,25,29),(0x3e5e45f258d6a0,25,33),(0x1e6ad9db527a540,25,36),(0x55748a21872c4a,25,44),(0x917757a4c6e288,25,48),(0x1e5806b3d400,25,49),(0x3b8c3b76e2bae8,25,50),(0x3d372894046100,25,52),(0x4eff23c7f9de98,26,44),(0x26146559252bf0,29,29),(0x8f8108b5d8f8a0,29,36),(0x257cf407780c60,29,43),(0x4fd0d944429440,29,47),(0x6cbe09bca582a0,29,48),(0x411fa6de791720,29,53),(0x6925e1c3f71be0,29,55),(0x9274292b78a680,29,56),(0xa34877311a27c0,31,44),(0xc0b618b0f1910,32,32),(0x30b3f7d1d3b5640,32,36),(0x605ae5f8fd930,32,39),(0x186ba9efc61020,32,47),(0xa32c1d1ffd3638,32,48),(0x4854196af2c360,32,56),(0x63ffa46093ef0,33,39),(0x19310162e42de0,33,51),(0x81d54d1cc8b070,33,55),(0x319cd1bb030ec0,33,56),(0x38d0b278da16760,34,36),(0x37901f67496ddc0,35,35),(0x2e10f921b076908,35,48),(0xc49a3b49a0a300,35,56),(0x6d600141ad8c60,36,36),(0x24bdd618d6b8d10,36,44),(0x1f285035900e670,36,47),(0x1f743437262a380,36,53),(0x58984b319e3d4,38,48),(0x2bb605fb094,39,39),(0x11f5bffe3e90e8,39,43),(0xf02d10e19f288,39,48),(0x15d861a4e2da80,39,52),(0x866dc8daa25b6,41,44),(0x24ccc5e07c11d,42,44),(0x711a2050013942,44,49),(0x2c5d530fc5cb64,44,52),(0xf3a587ade31a79,44,53),(0x211ee54653bc02,44,55),(0x4088f0d835ddc8,47,48),(0xb43a8974ce620,47,53),(0xc6b589459ef8e0,48,56),(0x11fac93f64ce2d8,49,55),(0x286163d2d9cfe88,50,56),(0x934fc0b2cf48,51,51),(0x1dee97943e72468,51,53),(0x48be846b0ec508,52,55),(0x20df79bf37e1dc8,52,56),(0x498324daecccc,53,53),(0x2d1eabecc127844,55,55)]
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
theorem conclusion : AffineWireTree.Solves t9922 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9922

namespace W113Vega13.C00.N9927
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9927
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9927.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x28918,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,50518,0x1021011000011,[.raw 2 0x1f75ff5 35 0x12b0201963b01963819364b35193301af32322c0328022603c2220196200a1804bf19]⟩,⟨2,0x4d1c8,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,12773,0x1110210001110,[.raw 2 0x15f7f57 14 0x132012f012c0601370135013006]⟩,⟨2,60474,0x1001010121100,[.raw 2 0x1f7775f 8 0x139020135020104]⟩,⟨2,20574,0x1010010001112,[.raw 2 0x1df7f57 21 0x13a021e350f331930052d05250413021204112811]⟩,⟨2,65855,0x110201010001,[.raw 2 0x35fddfd 14 0x13502013701320130012f012c0a]⟩,⟨2,46873,0x110010002111,[.raw 2 0x35f7fd5 6 0x13602013702]⟩,⟨2,91531,0x110010001112,[.raw 2 0x35f7f57 12 0x13602013701350130020c08]⟩,⟨2,0x283e1,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,4551,0x1001010121110,[.raw 2 0x1f77757 27 0x233b053a233905320a30052c0127041a101902110a033c17013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9927.length) := [(1900,0,0),(3231,0,1),(2496,0,2),(3169,0,3),(3969,0,4),(2675,0,5),(3090,0,6),(2608,0,7),(3137,0,8),(3126,0,9),(2858,0,10),(3849,0,11),(2915,0,12),(1985,1,1),(3023,1,2),(2696,1,3),(2986,1,4),(2410,1,5),(3753,1,6),(2721,1,7),(3196,1,8),(3331,1,9),(2775,1,10),(4218,1,11),(3380,1,12),(0x54af4,1,53),(2261,2,2),(3281,2,3),(2383,2,4),(3072,2,5),(2283,2,6),(3395,2,7),(3349,2,8),(3484,2,9),(2251,2,10),(3434,2,11),(4066,2,12),(1466,3,3),(3036,3,4),(3623,3,5),(2580,3,6),(3574,3,7),(3096,3,8),(3101,3,9),(3014,3,10),(1907,3,11),(3477,3,12),(2352,4,4),(3027,4,5),(2223,4,6),(2859,4,7),(3151,4,8),(3179,4,9),(2441,4,10),(3068,4,11),(3248,4,12),(1991,5,5),(3071,5,6),(3430,5,7),(2920,5,8),(2784,5,9),(3893,5,10),(1984,5,11),(2459,5,12),(2565,6,6),(3086,6,7),(2826,6,8),(2680,6,9),(4537,6,10),(2856,6,11),(2385,6,12),(1616,7,7),(3113,7,8),(3050,7,9),(3427,7,10),(2996,7,11),(2687,7,12),(1613,8,8),(3271,8,9),(2760,8,10),(3429,8,11),(3396,8,12),(1674,9,9),(2515,9,10),(3666,9,11),(3567,9,12),(2458,10,10),(1549,10,11),(2006,10,12),(2054,11,11),(4973,11,12),(0x335359,11,59),(1792,12,12),(0x80839,15,36),(0x1d950,24,34),(0xab3b3,24,35),(0xb11e1,24,36),(6413,24,39),(0x89588,24,44),(0x23993,24,48),(0x6f64f,24,51),(39245,25,29),(0xedfc1,25,34),(0x11902c,25,35),(899,25,39),(0xc42e9,25,44),(0x3ce35,25,53),(0xff10e,25,55),(0x77413,25,56),(34953,25,59),(0x2eb16,29,48),(0x2a86d,29,53),(49048,30,53),(0x64c20,31,35),(0x20d22,31,47),(0x20dda,32,36),(0x8a18f,32,44),(0x36968,33,44),(0x92636,34,36),(0x97b33,34,51),(0x152b98,35,47),(58888,35,53),(0x26c16b,35,55),(0x1f153f,35,56),(0x2259d3,35,58),(0x15e621,35,59),(0x83148,36,49),(0x220461,36,50),(0x56047,36,52),(0x1357bb,36,53),(0xf64ca,36,56),(0x1036a9,36,57),(0x1e9e5,36,58),(0x347c10,36,59),(27075,39,47),(12690,39,48),(8762,39,58),(43007,39,59),(7194,41,48),(1513,42,48),(0x39fcd,44,47),(0xc52ee,44,53),(0x4ab3b,44,55),(0xc784a,44,56),(0xb1883,44,57),(0x1378f7,44,58),(0x9e9b7,44,59),(0x2de7a3,47,48),(0x90e69,47,51),(0x11c0eb,47,53),(0x2860d7,47,55),(0x222f64,47,58),(0x160d1e,48,50),(0x18fef,48,52),(0x62aab,48,53),(0x56a9c,48,56),(0x1403d6,50,51),(66042,50,54),(0xccbe3,51,53),(0xaead7,51,59),(23378,53,55),(0x463b4,53,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(445,![7,20,14,-10,5,-25,-14,-10,9,16,-36,40,27]),(1967,![34,15,-40,-22,20,-16,25,-11,-5,-6,7,4,-7]),(1370,![13,-6,-18,-9,-23,17,39,-16,-10,-10,40,-20,-33]),(581,![14,5,-27,-15,40,11,-8,-3,-5,-3,-7,-27,3]),(443,![26,7,8,10,5,-6,-6,7,-36,-40,10,17,9]),(29621,![3,2,0,-3,-4,-4,0,2,1,1,1,-4,4]),(2254,![13,-21,2,13,28,4,-40,-1,3,3,-21,0,5]),(199,![19,21,27,-11,-4,-10,7,-12,-22,-22,-27,37,40]),(133,![21,10,-20,-33,9,3,3,9,-3,-3,-6,-40,25])]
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
theorem conclusion : AffineWireTree.Solves t9927 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9927

namespace W113Vega13.C00.N9928
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9928
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9928.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x2ae01,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,85790,0x1001010121100,[.raw 2 0x1f7775f 8 0x139020135020104]⟩,⟨2,0x46d39,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,0x19aed,0x1001010121110,[.raw 2 0x1f77757 8 0x139020104013502]⟩,⟨2,0x1f1a3,0x110201010001,[.raw 2 0x35fddfd 14 0x13502013701320130012f012c0a]⟩,⟨2,47180,0x110101020001,[.raw 2 0x35ddffd 8 0x135020139020104]⟩,⟨2,54476,0x110010002111,[.raw 2 0x35f7fd5 6 0x13602013702]⟩,⟨2,0x1be41,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9928.length) := [(856,0,0),(1466,0,1),(1446,0,2),(3775,0,3),(3827,0,4),(2762,0,5),(3149,0,6),(1396,0,7),(3086,0,8),(2901,0,9),(2068,0,10),(3878,0,11),(2598,0,12),(1160,1,1),(2358,1,2),(2203,1,3),(2399,1,4),(3522,1,5),(3375,1,6),(2210,1,7),(3324,1,8),(2847,1,9),(2284,1,10),(2118,1,11),(2020,1,12),(0x3f9f45,1,47),(0xac439,1,55),(0x4988e,1,59),(1448,2,2),(2139,2,3),(2071,2,4),(3737,2,5),(3141,2,6),(2736,2,7),(3006,2,8),(2686,2,9),(2156,2,10),(1172,2,11),(2648,2,12),(1500,3,3),(2984,3,4),(2044,3,5),(1862,3,6),(2675,3,7),(1665,3,8),(2013,3,9),(2549,3,10),(2275,3,11),(3463,3,12),(1461,4,4),(1715,4,5),(2078,4,6),(2363,4,7),(1619,4,8),(2004,4,9),(2905,4,10),(2771,4,11),(3177,4,12),(0x12a4e5,4,51),(0x13d939,4,59),(686,5,5),(1885,5,6),(3134,5,7),(2160,5,8),(2374,5,9),(3001,5,10),(3003,5,11),(2312,5,12),(497,6,6),(3923,6,7),(2387,6,8),(2704,6,9),(1911,6,10),(2865,6,11),(2093,6,12),(788,7,7),(2759,7,8),(2590,7,9),(3068,7,10),(2022,7,11),(2592,7,12),(1058,8,8),(2392,8,9),(3306,8,10),(2147,8,11),(1826,8,12),(1025,9,9),(3050,9,10),(2023,9,11),(2601,9,12),(674,10,10),(2992,10,11),(2104,10,12),(846,11,11),(2442,11,12),(1848,12,12),(0x24a39,12,54),(69875,17,36),(26402,24,39),(0x48449,24,44),(0x3a4d5,24,50),(0x559ad,25,35),(0xf4ed1,25,44),(0x1df5a,25,48),(0x4899d,25,49),(0x93a2a,25,50),(0x5fdc9,25,55),(0x592f2,25,58),(0x1edf9,29,36),(0x1bd46,29,51),(0x7e93c,32,35),(0x1ac91b,32,36),(0xf2fe3,32,44),(22563,32,51),(84272,32,54),(0x7b2e5,32,59),(0x58d92,33,35),(0x32a97,34,51),(0x7a61b,34,59),(0x241cac,35,47),(0x33c80,35,48),(0x2ef36,35,54),(0x3bcba5,35,55),(0x373dc8,35,56),(0x32efc,35,57),(0x39b5b,35,58),(508,36,38),(0xa55b5,36,44),(0x21be0c,36,50),(0x5e63d,36,52),(0x22b459,36,53),(0xe52f3,36,55),(0x243f7a,36,56),(0x2200e0,36,57),(21329,39,47),(5910,39,50),(60645,39,58),(0x59246,44,47),(0x9be63,44,53),(0x7d70e,44,54),(0x5252f,44,56),(0x1f3d2,44,57),(0x116d06,44,58),(0x1d5cda,47,48),(0x48597,47,50),(0x14dc57,47,51),(0xd543e,47,55),(0x12ed64,47,58),(0x21323,47,59),(0xb23eb,48,50),(0x65e98,48,57),(0x3219b,48,58),(0x166dae,50,50),(0x1524b5,50,51),(0x2321d5,50,54),(0x58a98,51,53),(0x9b4ef,51,57),(0x7b20b,53,54),(37689,54,55),(0x2a4dc,54,57),(0xc4268,54,58),(0xf0c37,56,59),(0x32aa3,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x3d549,![2,1,-1,-1,1,1,0,2,-4,1,-1,-2,1]),(1340,![24,12,-12,-11,7,10,2,15,-40,13,-14,-17,12]),(446,![6,-3,-5,-5,-10,6,40,-33,-13,-15,40,-26,2]),(831,![25,3,-33,-1,11,-12,0,-18,1,5,12,40,-37]),(96,![40,5,-20,-16,-2,19,-18,19,-29,9,-8,-34,-9]),(1048,![24,8,-7,-18,-8,-22,40,-32,-14,-13,23,19,6]),(143,![25,-30,-27,39,39,-9,-14,-10,-20,-8,-12,8,40]),(0x4f4b8,![0,1,0,1,2,0,-4,0,1,1,-2,0,1]),(78743,![2,1,-4,0,2,0,0,-2,0,-1,3,-1,-2]),(307,![17,-8,-8,-11,-4,15,-5,17,5,-23,-9,-40,27]),(436,![36,32,26,-19,-23,-40,-28,21,-24,-14,21,6,-4])]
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
theorem conclusion : AffineWireTree.Solves t9928 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9928

namespace W113Vega13.C00.N9929
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9929
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9929.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,83081,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x2b2c6,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,0x30a1f,0x211011000011,[.raw 2 0x3d75ff5 10 0x13a012e012c06013202]⟩,⟨2,34510,0x110010001112,[.raw 2 0x35f7f57 12 0x13602013701350130020c08]⟩,⟨2,48259,0x110010002111,[.raw 2 0x35f7fd5 6 0x13602013702]⟩,⟨2,64191,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013702]⟩,⟨2,133,0x110101020001,[.raw 2 0x35ddffd 8 0x135020139020104]⟩,⟨2,55578,0x110101020011,[.raw 2 0x35ddff5 8 0x135020104013902]⟩,⟨2,44431,0x1001010121100,[.raw 2 0x1f7775f 8 0x139020135020104]⟩,⟨2,58191,0x1000120111100,[.raw 2 0x1fdf55f 12 0x139022404013a012e012c06]⟩,⟨2,23952,0x110201010001,[.raw 2 0x35fddfd 14 0x13502013701320130012f012c0a]⟩,⟨2,0x198d5,0x1001010121110,[.raw 2 0x1f77757 8 0x139020104013502]⟩,⟨2,0x1a1e0,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9929.length) := [(3617,0,0),(8312,0,1),(8064,0,2),(8684,0,3),(8063,0,4),(7474,0,5),(7877,0,6),(8366,0,7),(8518,0,8),(8516,0,9),(7465,0,10),(8371,0,11),(7916,0,12),(3948,1,1),(7816,1,2),(7526,1,3),(7877,1,4),(7976,1,5),(7775,1,6),(7880,1,7),(8004,1,8),(7986,1,9),(8121,1,10),(7919,1,11),(0x46f484,1,12),(0x1c9680,1,36),(33872,1,39),(0x33269,1,43),(0x15f1ae,1,46),(0xad06b,1,53),(0x224f39,1,58),(4207,2,2),(7646,2,3),(7820,2,4),(8297,2,5),(7804,2,6),(7812,2,7),(7646,2,8),(7626,2,9),(8099,2,10),(7631,2,11),(8370,2,12),(0x7d168,2,35),(3633,3,3),(7752,3,4),(8235,3,5),(8336,3,6),(7612,3,7),(7612,3,8),(7628,3,9),(8721,3,10),(7585,3,11),(7648,3,12),(0x191abe,3,44),(0x13ee5d,3,47),(0x116e4c,3,50),(0x5be78,3,58),(3948,4,4),(7827,4,5),(7868,4,6),(7995,4,7),(8166,4,8),(8159,4,9),(8037,4,10),(8013,4,11),(7637,4,12),(0x24df5b,4,36),(3804,5,5),(7862,5,6),(8036,5,7),(8286,5,8),(8307,5,9),(7870,5,10),(8068,5,11),(8052,5,12),(4471,6,6),(7961,6,7),(7776,6,8),(7816,6,9),(8541,6,10),(7785,6,11),(7805,6,12),(0x1bef91,6,35),(0x802c2,6,47),(3820,7,7),(7786,7,8),(7752,7,9),(8209,7,10),(8019,7,11),(8004,7,12),(3831,8,8),(7700,8,9),(7954,8,10),(8004,8,11),(7980,8,12),(3840,9,9),(7956,9,10),(8068,9,11),(7984,9,12),(3949,10,10),(7986,10,11),(8141,10,12),(3950,11,11),(7591,11,12),(3986,12,12),(0x225bc8,12,35),(0x99dc2,20,36),(22642,24,25),(32141,25,32),(0xa0314,25,35),(0x12f8ef,25,44),(0x22aa4,25,48),(0x3d260,25,49),(84670,25,53),(0x54a8d,25,55),(0x13fd3a,25,56),(0x1ea2c,25,58),(0x8d27f,29,36),(0x7c10a,32,35),(0x122d07,32,36),(0xef709,32,44),(0x99826,33,35),(0x34c51,33,36),(40921,33,44),(13354,33,58),(0x29b348,35,47),(0x994e3,35,50),(0x46c52,35,53),(0x1b2ed9,35,55),(0x222693,35,57),(27156,36,38),(0x31fd43,36,44),(0x10f738,36,47),(0x273a33,36,50),(0x12d6aa,36,54),(0x101dcf,36,56),(0x22b0b9,36,57),(2014,39,47),(42413,39,54),(77089,39,56),(0xf71d7,43,44),(0x9edcb,43,47),(0x25f0b,44,44),(58435,44,53),(0x9d73f,44,54),(0x170e83,44,56),(0x1c31c0,44,57),(0x3963e,46,56),(0x197ac2,47,48),(0x143c42,47,55),(0xbf4ba,48,50),(0x2a201,48,56),(0x96c23,48,57),(0x1e4e1,48,58),(0x90857,50,54),(0x288a7,53,54),(0x276c6a,54,56),(0x1006a5,55,58),(0x11bf80,56,58),(0x7f325,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(732,![12,12,-10,-15,12,-1,-40,-2,11,11,-25,18,-2]),(821,![40,-9,-31,-29,4,7,9,-21,-14,-14,24,3,-15]),(948,![11,10,5,5,11,40,-3,14,-28,-28,-21,-14,19]),(0x19792,![0,2,2,-1,-3,-1,4,-2,-1,-1,2,0,2]),(90754,![0,3,-1,3,3,-1,0,-2,-1,-1,-2,4,3]),(296,![3,-25,14,-28,-28,7,2,17,7,7,21,-40,-30]),(2176,![30,-4,-40,-12,9,-5,18,-15,-4,-3,19,13,-23]),(34204,![0,0,4,1,-1,-3,-1,0,-3,2,1,4,-4])]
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
theorem conclusion : AffineWireTree.Solves t9929 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9929

namespace W113Vega13.C00.N9930
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9930
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9930.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x221ecf0efda094e7a,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x91f51cb95f70a52c,0x110011000211,[.raw 2 0x35f5ff5 10 0x12e0201380137013206]⟩,⟨2,0x3137bed5b44c42f8,0x110201000011,[.raw 2 0x35fdff5 22 0x13902012a01290128012701261421141a461801af11]⟩,⟨2,0x1bbcb9c526e27ca6c,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,0x154c372dd232ad688,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013902]⟩,⟨2,0xb1317b7a15664fbc,0x1001010111102,[.raw 2 0x1f7755f 8 0x12d020204013902]⟩,⟨2,0x23299acb3078c673e,0x110101000112,[.raw 2 0x35ddfd7 8 0x139020204012d02]⟩,⟨2,0x2cf2717e6cd1b7c4,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020139020204]⟩,⟨2,0xece5797c9a195f50,0x110201010001,[.raw 2 0x35fddfd 14 0x13502013701320130012f012c0a]⟩,⟨2,0xf545a5b00a024ad8,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013702]⟩,⟨2,0xcb0bc6ce93dbab28,0x11211000011,[.raw 2 0x3d75ff5 29 0xf390f38053705350533052f052c052b021e0219041802171419013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9930.length) := [(0x1337657b936a065bc,1,14),(0x888c3d764e1b5d354,1,50),(0x7e3050fab2e87ba8,13,48),(0x42a56ccf862b74998,13,50),(0x3c8c80a1338dc307c,13,51),(0x11a2bf25881aef9f8,13,54),(0x1d0926309cfcfbfe8,13,55),(0x3fcfa389e1b4a598,15,24),(0xdb345aa781977f0,15,36),(0x87d87c1bd9df4a5e,15,44),(0x5a49aeb7081b039ee,15,54),(0xb0d3b9b9ca0becc8,16,24),(0x2b2669748185c0dce,17,47),(0x1bfd9cbe20468f0e,18,54),(0x1f101bf12edfc5496,20,47),(0x7d09e21caa8974aa4,21,35),(0x52f5e5e0cc6f7830c,21,47),(0x1d0764eb9e32d8ea6,21,57),(0x1a55efc2aa7c15664,22,35),(0xc275cd291d032f978,23,35),(0x3c6f4adc203dbe3e,23,44),(0x164615b2feced8ee,23,53),(0x23758f94b2bee3574,24,24),(0x2036bfb6d0b1de2d4,24,34),(0x26e23aa588ac462c,24,40),(0x7d0c57bb79c056686,24,57),(0x17034495670d4ab54,25,25),(0x27037c27feca02f10,25,29),(0x4c6accd9dcd5efe28,25,32),(0x4bb9a5d9b79aaf1c8,25,35),(0xb0bc667d15b3bcc,25,41),(0x7629b8eaed22ea80,25,43),(0x139ba9018e28cdaaf4,25,44),(0x1550e946e9410c02e,25,53),(0xcdf1f4ba61574bc8,25,55),(0x1f916f8d20dde9fd8,25,57),(0x2016e3907f9f55e8c,26,35),(0x1e902b1731ef50b42,26,54),(0x7b01038ae4d0491a,29,50),(0x211316df7f102e9e6,29,54),(0x3bb0c3390e2be42a6,31,44),(0x407cea1bae81bf25a,31,57),(0x3121a6da224d550e8,32,32),(0x8aa58e1e2fb100600,32,36),(0x15c4d02f34169a0c,32,39),(0x3d22684ec3602af6e,32,43),(0xe14f2073f6ff9de84,32,44),(0x45fca2bf5b2ab1308,32,57),(0x3691ef2a127b0d5ec,33,35),(0x1a73845dc494b6ea,33,39),(0x7f8c226e776912cd2,33,57),(0xa1a7b3f2b9f56154,36,38),(0x2f90fdec67b80824,38,44),(0x4001cbb1a99d06df,38,57),(0x6d7837d092f582b1,39,50),(0x35f6488956b76138,39,55),(0x65ef4dac24bf2b37,39,56),(0x2131c8e27cca2ed1,40,44),(0x31e4dd41e16c4834,40,53),(0x5bfe59f52fdb0c0d,40,56),(0x9ffee28dc340dd,42,47),(0x7d8d7d20c9f3aea,42,56),(0x99a0cc9dafd0e7778,43,43),(0x6544dc0035045830d,43,44),(0xd76b94d7262f8a3ef,44,44),(0x6318a3eb076504034,44,46),(0xd95ed12c53ceb556,45,53),(0x3ee74635451fad759,46,56),(0xb8e9f597c45d6c05,46,57),(0x87fc523acee502362,47,48),(0x6708f4a1fcfe2f4ca,47,56),(0xa5b188dd541d53d2,48,53),(0x820811d1a443cb16f,50,50),(0x3f0fcb3c7bbfb2e3f,50,51),(0x1369daad8c67e6e67,50,54),(0x6dcf13d89d5e13919,51,51),(0x4e0b52bc89882281,51,53),(0xc6486e0b5edf7334,53,53),(0x1192ab7c6001fa22ba,53,57),(0x31f480adbb500d899,54,54),(0x9dedd6293d392452,56,57)]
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
theorem conclusion : AffineWireTree.Solves t9930 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9930

namespace W113Vega13.C00.N9931
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9931
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9931.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x30b69,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x336dd,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,0x3221a,0x110201010001,[.raw 2 0x35fddfd 14 0x13502013701320130012f012c0a]⟩,⟨2,31987,0x110101010002,[.raw 2 0x35dddff 14 0x13502013801370136013401300a]⟩,⟨2,0x2aa3e,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013702]⟩,⟨2,1018,0x110010002111,[.raw 2 0x35f7fd5 6 0x13602013702]⟩,⟨2,0x257d7,0x1001010101112,[.raw 2 0x1f77757 14 0x13801370136013401300a013502]⟩,⟨2,23262,0x1001210101110,[.raw 2 0x1f77757 14 0x13701320130012f012c0a013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9931.length) := [(3155,0,0),(5247,0,1),(4649,0,2),(4481,0,3),(5943,0,4),(4379,0,5),(5901,0,6),(5179,0,7),(4684,0,8),(4725,0,9),(4839,0,10),(5083,0,11),(4822,0,12),(2137,1,1),(4959,1,2),(5072,1,3),(5568,1,4),(5206,1,5),(3562,1,6),(5627,1,7),(6061,1,8),(4341,1,9),(5302,1,10),(4544,1,11),(5158,1,12),(0x261a9,1,14),(0x828a9,1,24),(0x2315cd,1,43),(0x174446,1,48),(18378,1,51),(0x27d4b9,1,56),(2768,2,2),(5188,2,3),(4756,2,4),(5613,2,5),(4719,2,6),(4830,2,7),(4823,2,8),(4910,2,9),(5288,2,10),(5158,2,11),(5855,2,12),(0x1034a0,2,47),(2262,3,3),(4316,3,4),(4417,3,5),(4963,3,6),(5666,3,7),(6827,3,8),(5424,3,9),(5856,3,10),(4404,3,11),(4209,3,12),(3086,4,4),(3951,4,5),(5747,4,6),(5880,4,7),(5355,4,8),(4690,4,9),(4602,4,10),(4788,4,11),(4695,4,12),(0x3034e3,4,48),(2710,5,5),(5949,5,6),(5061,5,7),(4849,5,8),(4872,5,9),(6218,5,10),(4558,5,11),(5370,5,12),(2224,6,6),(5609,6,7),(4800,6,8),(3155,6,9),(5962,6,10),(3800,6,11),(5356,6,12),(0x868b8,6,44),(2784,7,7),(4509,7,8),(5162,7,9),(4102,7,10),(5272,7,11),(5061,7,12),(2583,8,8),(7256,8,9),(3263,8,10),(6751,8,11),(4362,8,12),(2852,9,9),(5406,9,10),(5060,9,11),(4335,9,12),(2533,10,10),(5724,10,11),(5583,10,12),(2385,11,11),(4909,11,12),(3260,12,12),(0x90757,12,48),(0x341bc,13,36),(91889,13,48),(29028,16,48),(34976,24,25),(0xb05e9,24,34),(0x4d5e2,24,35),(0x5e934,24,36),(0xbfbf5,24,44),(0x79c2c,24,47),(0x54c52,24,48),(0x6f889,24,54),(0xedcf5,24,56),(7333,25,25),(0x1beb7,25,43),(0x5d034,25,44),(0x57615,25,53),(8821,25,55),(0x1ee7b,29,46),(28081,29,47),(0x99afa,29,56),(0x19d6ec,31,35),(0x60581,32,43),(0xbf9c0,32,44),(0x3bb60,32,47),(0xcbb71,32,48),(0xf2eeb,32,56),(1718,33,39),(86762,33,43),(0x6ccfc,33,44),(0xaccf8,33,47),(548,33,51),(31828,33,53),(0x55f06,33,56),(0x93aa1,35,36),(0x345424,35,43),(0x15910b,35,48),(0xc840d,35,55),(0x104362,36,44),(0x118195,36,51),(0x14660a,36,53),(0x148213,36,54),(19139,39,54),(0x23a312,43,44),(0x4feeb,44,44),(0x101f79,44,46),(0x1e169,44,48),(0x9f77a,44,53),(0x2c1c4,47,47),(0xb801e,47,48),(38882,47,50),(0x9c1ef,47,52),(0x5cb4c,47,54),(0x730ef,48,50),(0x115828,48,52),(0x2ff8b,48,54),(67814,50,51),(0x16d07c,50,54),(0x172ad2,50,56),(0xf0db9,52,54),(0x18c589,52,56),(0x11e425,53,53),(0x120955,53,54),(0xb3f30,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(44398,![1,-3,0,1,-4,3,3,0,-1,-2,3,-4,-2]),(54,![9,-5,-21,12,32,-12,-5,40,27,-17,-13,-27,-31]),(334,![24,5,1,-23,30,0,19,10,-40,-38,-8,-7,32]),(1084,![2,-25,0,38,16,32,-40,-8,-17,-6,-16,5,10]),(1032,![40,0,-30,1,14,-2,11,-33,-15,17,0,14,-33]),(625,![15,12,-2,2,21,-38,-28,0,33,27,-40,28,-1]),(71,![5,-30,-9,-6,11,1,-40,23,39,-30,18,-29,-8]),(475,![1,5,-17,1,23,-16,-40,12,36,15,-17,12,-20]),(1010,![40,-10,-24,-13,16,-18,28,-1,-9,-3,0,-2,-23]),(901,![13,2,-13,40,29,24,-10,-17,-40,2,-35,29,14])]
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
theorem conclusion : AffineWireTree.Solves t9931 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9931

namespace W113Vega13.C00.N9936
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9936
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9936.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x8595b8e33a6b1472,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x1953730583af8ffe,0x11211000011,[.raw 2 0x3d75ff5 27 0x53a14360f3505330f300a2f192c041f021e021d02181917013202]⟩,⟨2,0x9e041efaab7ebc2,0x1100100111200,[.raw 2 0x17df57f 10 0x13202013a0134013306]⟩,⟨2,0x117ce96a359851c0,0x1001010121100,[.raw 2 0x1f7775f 8 0x139020135020104]⟩,⟨2,0x2ab9d9d7ccdc2eb8,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,0x3127f510f3a7850,0x110101020001,[.raw 2 0x35ddffd 8 0x135020139020104]⟩,⟨2,0x27c7a15c9badc892,0x110101010002,[.raw 2 0x35dddff 27 0x13502323a053805373c323c30372c0227101a0217101214036917]⟩,⟨2,0xdd0fb57a616c77c,0x110201010001,[.raw 2 0x35fddfd 32 0x135021e381936193205315530372c052778240c21021a241832033c0101961b]⟩,⟨2,0x155e3397f68df84c,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x13702012f020304]⟩,⟨2,0x1d15493fcff51090,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13402013302]⟩,⟨2,0x3596380fbc5aca7a,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x2111dfbb0e76ca16,0x110110201110,[.raw 2 0x35d7f57 10 0x12f0222020306013702]⟩,⟨2,0x307512d11daade0,0x1001010101112,[.raw 2 0x1f77757 27 0x323a053805373c323c30372c0227101a0217101214036917013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9936.length) := [(0x620bc9ccab856a88,1,25),(0x19c359013ac90a81c,11,24),(0x26f4dde09a3341bc,13,44),(0x10abf0ce43657fd4,13,48),(0xf3b1cf81f342c4,13,56),(0x34c47de4e74008ec,15,36),(0x647eff08d24e4d24,16,34),(0x158aa4cf9a1f86e2,16,50),(0xaa6cd8297a132ed6,17,56),(0x50cbaeae4cd52ee,18,56),(0x5e6d87200b9a47a,19,56),(0x1fd37dcd17193386,20,44),(0x28f63cd92475982a,20,47),(0x78680e4a87e02e58,21,58),(0xa9328b29d00724a0,24,36),(0x27c794c3f7f3afe,24,45),(0xa6a559025cae6c0e,24,48),(0x1d81701d60a56fb2,24,56),(0x615b67be356dcd78,25,29),(0x3e0feea179bd43dc,25,32),(0x12fcb071c9dab7630,25,34),(0x5d927af4fca457d4,25,35),(0x1927deccdb1ff6d88,25,44),(0x45fdf3d3a2013062,25,50),(0x6e54a61b5e301f96,25,57),(0x7c7dbe8d4374852c,25,58),(0x4a8686a182a516ac,26,56),(0x2dfafcdf1d019124,27,56),(0x7cd45c4645f6940e,28,58),(0x8008dc2790934,29,35),(0x2ea73d54eb556b3fc,29,36),(0xa5caaa6ce7731a0,29,39),(0xf4b63dfc09438e26,29,44),(0x186d63795165e89c2,29,46),(0x6e0815d09b2e3554,29,48),(0x1179004eab0950040,29,51),(0x982d4077b1b084d2,29,53),(0x4baa940cd273e5ec,29,58),(0xa85b657f48fb45b0,30,35),(0x5a77b9b757678622,30,44),(0x145716480c731b424,32,36),(0x4df73cec138a10,32,39),(0x920cfaaf8fdd4c3e,32,44),(0x77fca2bfcfd3053a,32,47),(0xa8500a9d274422cc,32,51),(0xc989ff19f3917908,32,58),(0x595b60505acbda44,33,35),(0x86ffcdaad2491a66,33,44),(0x80be5b99464cb7f4,34,47),(0x1436d97ed5cfff800,36,52),(0x2fc03e16eb38080b2,36,57),(0x20e1325ec456fd07,38,44),(0x12d2e965779f3b88,38,48),(0xb5dc17b6885164,38,51),(0xacd555164d6c32,39,39),(0x88def4863d832d4,39,51),(0x2c944f65244e7ecb,39,58),(0xb597793c444348c,41,44),(0x838e57385029e973,43,44),(0x249ae151d870d5dcd,43,58),(0x1620767859046ba99,44,58),(0x98998820a62fc868,45,57),(0x128be7c6864e9f74c,47,48),(0x1c8d54215c5a9ce98,47,50),(0x5cafe3def8f55e48,48,48),(0x12c1118f3426f89cf,48,56),(0x8e59afc1170432ef,48,57),(0x3f27884ef802a84c,50,50),(0x1f6990830e1c7a9bf,51,54),(0x8cfe6f3c289a47cd,51,56),(0xd112dd184c8d9697,51,57),(0x3db7458f82be7926,53,53),(0x1c7d5f9dc865b43b,53,54),(0x1005af86a3799b6a5,54,54),(0x1e583f9b623eb8b9a,54,55),(0x71552d4096403042,54,58),(0x219074bacbf7054f7,55,58),(0x76cb297cc8cf9e09,56,56),(0x15331ddd13516b254,58,58)]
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
theorem conclusion : AffineWireTree.Solves t9936 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9936

namespace W113Vega13.C00.N9938
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9938
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9938.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xbf880a92e3c48ec32,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x155981b40d117323ac,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x13b02012f020304]⟩,⟨2,0x2a985e9abfb28b1f4,0x1001010121100,[.raw 2 0x1f7775f 8 0x139020135020104]⟩,⟨2,0x404a5a00616fc1392,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,0x49f290810f094200,0x110201010001,[.raw 2 0x35fddfd 32 0x135021e381936193205315530372c052778240c21021a241832033c0101961b]⟩,⟨2,0x4e0cebb9858a6bcfa,0x110101010002,[.raw 2 0x35dddff 31 0x1350205390538193719322330052e1e2c01271424061f061a1e030a02371b]⟩,⟨2,0x160e933f16d4da1e6,0x110101011002,[.raw 2 0x35ddd7f 10 0x1350203040130020c04]⟩,⟨2,0xfd8c535a4e7b7e9a,0x1001010101112,[.raw 2 0x1f77757 31 0x5390538193719322330052e1e2c01271424061f061a1e030a02371b013502]⟩,⟨2,0x7ac854c4478220be2,0x1001010121110,[.raw 2 0x1f77757 8 0x139020104013502]⟩,⟨2,0x7fc614df1fe446138,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020136020304]⟩,⟨2,0x359f09def18e43e4,0x1011010001012,[.raw 2 0x1d77f77 25 0x12c0205370f350a320f30052e0a240220021f021904111415]⟩,⟨2,0x9f9bdcbf7387a4bc,0x210011000111,[.raw 2 0x3df5fd5 6 0x12e02013a02]⟩,⟨2,0x11707b6e3eef35320,0x1001002111001,[.raw 2 0x1f7f57d 8 0x137020304012f02]⟩,⟨2,0xad92e70fae65b8dc,0x110211001110,[.raw 2 0x35f5f57 16 0x12f0203040136013501320130012c0a]⟩,⟨2,0x2f5e3640f85b9f548,0x11211000011,[.raw 2 0x3d75ff5 16 0x13601350130012f012c02030c013202]⟩,⟨2,0x13655bd6b6d4d9dd6,0x1001200111001,[.raw 2 0x1f7f57d 6 0x13102012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9938.length) := [(0xf6831b92aec9566e4,1,58),(0x4865089a6a4f39206,3,39),(0x14b7246932fc9140a,4,59),(0x5069132141f3729a2,13,44),(0xb34173ac3b83e1112,14,44),(0x660fc881d9cffc3d2,15,50),(0x8dec9cf431d5b43da,16,50),(0x136fe59d9af69d72f8,16,57),(0xd5f689df1cb057b68,17,56),(0x4f488f193bc8de848,20,35),(0x6d47f450820adade6,20,47),(0x2d2829005e87289d1c,21,44),(0x63b2c224f645f1bec,21,56),(0x30520032de83181020,22,47),(0x16784b1f96ef4152ce,23,44),(0x28697be304edcc2508,24,35),(0x163d2a29b9c28b7874,24,36),(0x3c356c22bb4686d6,24,44),(0x876e26b31978c7450,24,50),(0xf733620357cee0b1c,24,53),(0x59d27f1ae176fd630,25,29),(0xf4755a437aa50a1c,25,32),(0x3c5dad418a35a06818,25,35),(0x75c1c531496da89a0,25,44),(0x2e311493813ba4a934,25,52),(0x23d3398b10e251ea56,25,54),(0x9eb938ddba8e22030,26,35),(0x1636ee63a64e19df00,26,44),(0x175a9c77c1f4699b6e,26,56),(0xcb87434e0c28d0e12,27,56),(0xce16c5a381b3c5df4,29,35),(0x301021ef1a0a6ac7a8,29,36),(0x32109aadb8b124758,29,51),(0x4ae4639544d060c60,29,53),(0x52218b0f9dfa82fa4,29,54),(0x141122e37ceedea30,29,56),(0x1340f04c2d6b4fc63e,29,58),(0x1de7e3d5d4bf744476,29,59),(0x2e25f8a206756b1da8,32,35),(0x12d108a5ec0e6ca70,32,39),(0x30f765ac9bb7c20c30,32,43),(0x11e5865e72d2e1728,32,53),(0x2bd70737116d050e,32,54),(0x24ea14f173c4f3fae6,32,55),(0xcf2b79125f0f1ac,33,39),(0x2f320b52cf7248bce,33,47),(0x309ffe2f129280398,33,59),(0x449fab08d5c225dc,36,38),(0x5ca8888795bcbac766,36,57),(0x67704a913d5a053b,38,44),(0xf86fec8676e2593f,38,48),(0x2cf126593a7c15eba,39,47),(0xea48f6b7cfc5b31b,39,54),(0x19791f72825e1c346,40,44),(0x2de097abd942d4f90,42,47),(0xbe5431e278ddcf94,42,56),(0x4a52807b6686aa7f5,43,55),(0x1302f9e5c80105b2ed,44,59),(0x6e9f28c7af35ac7b63,47,48),(0x1e7045d3a16830da2,47,50),(0xa8e51ff1c4bb6cc49,48,51),(0xa1933a266297353ba,48,56),(0x93621f14bbf517a6da,48,57),(0x7bdfee97abfb4a815,48,58),(0x28956ac8ef9b51e1c3,50,50),(0x4ce7477e242a493bb5,50,57),(0xd8c1dafba744e1507,50,59),(0x252f0da5bca915be7d,51,54),(0x227bc2044eac9a6,52,53),(0x4b13a35c181240bb8,52,56),(0x23ddac37a8404a9651,53,53),(0xcbb2584d85bd90927,54,54),(0x2d41df1abb4a97171,54,56),(0x130209c269fa92a25d,56,56),(0x5d7f0c00df091df8b8,57,59),(0xe37268773a9988d2e,58,58)]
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
theorem conclusion : AffineWireTree.Solves t9938 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9938

namespace W113Vega13.C00.N9939
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9939
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9939.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x734206da6ffa3f39e311b4,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x145ef3a8c106ba998e106bc,0x1001012110001,[.raw 2 0x1f775fd 10 0x136012e012d06013b02]⟩,⟨2,0xea582ca28395c84ab92574,0x1021011000011,[.raw 2 0x1f75ff5 12 0x12b02013b01390135022208]⟩,⟨2,0xaeabad2e2f5fb17d102d74,0x1000210111100,[.raw 2 0x1ff755f 37 0x13902240403a93b01af3a01af3801af3606873504d83003a92c032a11273c1d1e1205ee17]⟩,⟨2,0x132e8a40fd541c511a99ff8,0x120101010001,[.raw 2 0x37dddfd 19 0x135020a3b0a390534052c1e230814020d1e0f]⟩,⟨2,0x8c13c291723700f7dea342,0x110101020001,[.raw 2 0x35ddffd 8 0x135020139020104]⟩,⟨2,0xd7a813c2b5926df874f00e,0x110201010001,[.raw 2 0x35fddfd 29 0x13502233b0a380a312330192c02273224061a04191818061304105519]⟩,⟨2,0x2d79dbf60e16c2dbd91c28,0x1001010111002,[.raw 2 0x1f7757f 29 0x12d02463b0a38143732351434143228300a2e0a2c012a282402215519]⟩,⟨2,0xe0950747eddbc8db256e84,0x1001010111200,[.raw 2 0x1f7757f 29 0x13902463b0a38143732351434143228300a2e0a2c012a282402215519]⟩,⟨2,0x1711e5351cf03900abb9fe8,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,0x114bc935adafca24d75b124,0x1001010112001,[.raw 2 0x1f775fd 6 0x12d02013b02]⟩,⟨2,0x103580b1f28128a3379d50,0x1100100111200,[.raw 2 0x17df57f 14 0x13202013b013901350130012b0a]⟩,⟨2,0x16cfc82d1dd8ccbffb5e420,0x110102001110,[.raw 2 0x35dff57 10 0x13b020136012e012d06]⟩,⟨2,0x4e1e9ad4ce730158a346e4,0x1001100111200,[.raw 2 0x1f5f57f 18 0x13b01390136013501320130012c0e012e02]⟩,⟨2,0x7b74c2261e978233ddb960,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13402013302]⟩,⟨2,0x8d000c2e7364d8a8afec10,0x110110201110,[.raw 2 0x35d7f57 10 0x12f0222020306013702]⟩,⟨2,0x842479a1d2204ff0c2afa0,0x110112001110,[.raw 2 0x35d7f57 8 0x12f020304013702]⟩,⟨2,0xfb4a3f32e59d82dffb00d4,0x11211000011,[.raw 2 0x3d75ff5 27 0xf3b14361e3505331e30192f282c02200219021804172317013202]⟩,⟨2,0x8c178a73e25476d506c62c,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13a02012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9939.length) := [(0x99120d6ca3a5c8ac4fa9dc,13,56),(0x1cab502c25947d413e6b918,13,58),(0x5c20684d9ebaa4eea1f9b8,14,14),(0x1643179400ca11388cbcc6e,14,44),(0x1d28e9634903e6c13752d0,14,56),(0xe859256aaff6d556eba498,15,36),(0xacff60e0697fac57cbd5b0,15,44),(0x3d7a6dfd0a4e6b216698094,15,50),(0x1f2b4dc5bd4335f5356c3a4,17,56),(0x1a41ba924b66c33e35ab108,18,53),(0x263a5bd8bc4fee763c67eac,18,57),(0x4b34f90aceeff4a29eae54c,20,35),(0xda59a794d4e09c859440b0,21,35),(0x4267a7efaaee27b9b0d0568,21,44),(0x56c00fb91fc49d3d1acbcc4,23,35),(0x23f6a8518ebd4ce0ad83744,23,44),(0x3a9cf288b9d6c4da1b87648,23,53),(0xa856ad6cdbf3ddcbe0eb4,24,39),(0xf1157f833fa850aafb4db0,24,46),(0x27cdd32dc149216a17caf3c,24,48),(0x4bc77605fff59fd19fd55d0,24,58),(0xb1b67e75de63810824a568,25,29),(0x475c8a2224a947ad42115d0,25,34),(0x5857372e65116538c8baecc,25,35),(0x28f20399e94719fc5e22468,25,44),(0x35245ad64bdd0035c0cbe54,25,48),(0x158cc13d57a249dea3c8c10,25,52),(0x578e0beda40765c3c780284,25,54),(0xf4a35c9e82d1f9462afd1e,26,44),(0x14d1b42dc2bea4ebf01555c,26,56),(0x20b74b4867e54f0a2516f08,27,48),(0x286b30f7a61a916a9f51ec4,28,47),(0x2400bcec52592562c42a0d8,28,53),(0x1dbf35682b39bd3c45ccd8,29,47),(0xebb66d881e93815c251ae8,29,51),(0x821799feb457a53ad67a7c,29,56),(0x3098db9e4c272b7f8a70f80,31,44),(0xaa41410494dfc2e49b010c,32,35),(0xf3755e76920a1877a454f6,32,53),(0x7dc6c94e1e04838d3b017a0,32,59),(0x2f874ab923cdd4c16c979c4,33,35),(0x10a7015ce592a1b0602ce08,33,53),(0x11789a026bd70612453e578,33,56),(0x105fafe91a9914d44e44a72,35,41),(0x1ee9b9741d6786197073ef4,36,38),(0x33dcac1b15ab0bc87a37c,38,39),(0xa45452bf851eef7ce15413,38,44),(0xcfd12678b5b6d2e6dcde88,38,48),(0x2da423f5aba82f4ef6e791,38,53),(0x97c5c7e6f769bae49d0bfe,38,55),(0x2f2db56e1bc91c0dbee388,38,58),(0x6173ca0759726301c1a210,39,47),(0x31f1aa1febde3bee8048fa,39,48),(0x28af69cd51d8bcb0667104,39,53),(0xcc4cde2a5cda59e593e782,39,57),(0x4480fe9bf6755a7e2ba774,39,59),(0x3681fe7d1a2aa444c92a9b,40,44),(0x2362958a41e1f80e96a5a8,40,48),(0x2716f50d0fb75e4dfad379,40,53),(0xb51e398348ec0259b55d12,40,57),(0x44c8bc8d05cba1b676cb5b,41,44),(0x146f63f8e6af5acec4776a,41,48),(0x51e14f75fa0006488fc1bd,41,53),(0x813e212e72572cbe4996c,41,58),(0xaaefabf10f564673fea22,42,44),(0x3595f8fa6352b91ad9df58,42,47),(0xde812264354747e7e6ad6,42,57),(0x24bec4015c4612bbed6dcd4,50,50),(0x5919573441817deb5e3da8,51,51),(0x9086244fae24385823da280,51,58),(0x838f2d7c1739bc9df04f6ac,54,54),(0x24e3da5961da533327072ee,55,55),(0x2c189a16861eda7e1a705b4,56,56)]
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
theorem conclusion : AffineWireTree.Solves t9939 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9939

namespace W113Vega13.C00.N9940
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9940
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9940.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x17732f08046725c,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x42ae20ab1ddce4,0x110201010001,[.raw 2 0x35fddfd 31 0x1350205390538053605320f300a2c012714240221021a08180a030a011e1b]⟩,⟨2,0x184087dc3071c,0x110101010002,[.raw 2 0x35dddff 31 0x13502053819370534193223300a2e192c01271424041f061a02183203371b]⟩,⟨2,0x435044029ca70c,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,0xf47697302ade96,0x110101000112,[.raw 2 0x35ddfd7 8 0x139020204012d02]⟩,⟨2,0x4e1ebc3fb80d8e,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020139020204]⟩,⟨2,0x11f002c2969237a,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013902]⟩,⟨2,0x62dc00506ba7fa,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020136020304]⟩,⟨2,0x460736ef3bc14,0x1001010111102,[.raw 2 0x1f7755f 27 0x5370534053205300a2e0f2d052c02210220041802111417013902]⟩,⟨2,0x507fdc33062614,0x110112001110,[.raw 2 0x35d7f57 8 0x12f020304013702]⟩,⟨2,0x372554c2cc8b00,0x1100200111100,[.raw 2 0x17ff55f 16 0x13202013601350130012f012c02030c]⟩,⟨2,0x2efe38f297fe6a,0x11211000011,[.raw 2 0x3d75ff5 16 0x13601350130012f012c02030c013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9940.length) := [(0x200b85d99ad460,4,39),(0x8868817a4245db0,11,24),(0x38581145f184318,13,35),(0xc56f7374f4e8a0,13,51),(0x16f6781acf316c,15,24),(0x3654faca5849752,15,44),(0x33880cacac0f00,16,24),(0x1b224de2242bc78,16,46),(0x117118414c52fb2,16,56),(0x17578ddd20f9142,17,47),(0xede7cca288604,20,46),(0x1bc5e853ecde882,21,47),(0x12d8eb2072f7f8,22,47),(0x17c095fd5835714,23,44),(0x1487934c582840,23,53),(0x5fb2b987a9834,24,24),(0x1a56df971585bf4,24,34),(0x26f5dc27ed9a75a,24,47),(0x15667aa42d00498,24,50),(0x8057bb92c603e4,25,29),(0x1b19014a7062d5c,25,32),(0x39ced67b4c07818,25,35),(0x6cf9688acf618ea,25,44),(0x35432dc3988f5a,25,48),(0x371daeadcb2b3a,25,52),(0x5feb6160c6130,25,53),(0x995a704fcb95d6,25,54),(0xb736e3bd43ad66,25,55),(0x3db30618e482354,26,35),(0xa3f53b90b8c012,27,47),(0x5f06c056f55ccc,28,35),(0x3393eb055789a80,29,36),(0x1047d90c16c096,29,46),(0x129c3e44c7c0ab4,29,56),(0x20a74e48b62fc28,30,35),(0x16ee3aaa9fdd4a8,31,44),(0x45bacf2ae2c9e0,31,53),(0xf3de38f6cee3f0,32,32),(0x49d186f7c7435c4,32,36),(0xec40fac77de7e,32,39),(0x2e0925e33b225d0,32,43),(0x25ce70c1647747c,32,44),(0xf27e94f698513c,32,47),(0x45abecc2485846,32,54),(0x4902ece17eb7172,32,57),(0x5198c61849b3ee0,33,35),(0x195c1490f98ff5c,33,44),(0xc8420e0aa07896,33,47),(0x2b906f5e22652c4,33,57),(0x198667e438aa644,34,45),(0x13f9ed7bd2d720a,34,46),(0x1346cd065276c,35,38),(0x71523e1f741a6,35,39),(0x63e4e3e6d972e8,35,40),(0x1d5f59fa9c430fe,36,52),(0x39f869a3603e5f9,37,48),(0x3afd4d89bcc5b3,38,44),(0x5da76695266a6,39,44),(0xabd56a49c67c,39,56),(0x774db6f75123cc5,43,44),(0x4e4d16096dda831,43,54),(0xe00f44dd1b62c,44,44),(0x5c0cace533bd749,46,52),(0x6131cb9aaa4e1d0,46,57),(0x1f97efee2ce8375,47,48),(0x17a74feb4460327,47,52),(0x19cffbef0bc992,48,48),(0x53079b5f93fc10,48,50),(0x1ef3d1e8face9d3,48,54),(0x10b54a095db29be,48,56),(0x7acf25e16b84a9b,50,50),(0x1909009200f5eb0,51,51),(0x3936413cc9c63a2,51,53),(0x143687df9ebfbb7,51,56),(0x298a236fae0f588,52,57),(0x30e2da81c18e482,53,53),(0x2a9726426371362,54,54),(0x316c69b6fa38f50,54,55),(0x1882d3ff8084749,55,57),(0x397a0c7707f25a1,56,56)]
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
theorem conclusion : AffineWireTree.Solves t9940 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9940

namespace W113Vega13.C00.N9944
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9944
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9944.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x31740,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,99545,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,0x358d4,0x1001010121100,[.raw 2 0x1f7775f 8 0x13a020135020104]⟩,⟨2,0x1a607,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x13702012f020304]⟩,⟨2,0x1e69b,0x10110201100,[.raw 2 0x3dd7f5f 10 0x138020137020b020106]⟩,⟨2,96231,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,5978,0x110101020011,[.raw 2 0x35ddff5 8 0x135020104013a02]⟩,⟨2,56214,0x2110010001111,[.raw 2 0x35f7f55 10 0x132012e012c06013602]⟩,⟨2,29343,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020136020304]⟩,⟨2,24112,0x110011000211,[.raw 2 0x35f5ff5 6 0x12e02013902]⟩,⟨2,12596,0x1001010121110,[.raw 2 0x1f77757 8 0x13a020104013502]⟩,⟨2,12677,0x10110201110,[.raw 2 0x3dd7f57 10 0x1380201040137020b04]⟩,⟨2,8786,0x110110201100,[.raw 2 0x35d7f5f 10 0x138020b040137020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9944.length) := [(1603,0,0),(3030,0,1),(3630,0,2),(3623,0,3),(3563,0,4),(3277,0,5),(3110,0,6),(3598,0,7),(3152,0,8),(3160,0,9),(3594,0,10),(3410,0,11),(3042,0,12),(2088,1,1),(3880,1,2),(3071,1,3),(3009,1,4),(3381,1,5),(4002,1,6),(3908,1,7),(3191,1,8),(3715,1,9),(2216,1,10),(0xed624,1,11),(3910,1,12),(0x54ec5,1,36),(0x7d8ec,1,45),(0x7c794,1,51),(0x1e90a,1,53),(1287,2,2),(2819,2,3),(2901,2,4),(3606,2,5),(3822,2,6),(2878,2,7),(3939,2,8),(3334,2,9),(3249,2,10),(2859,2,11),(3230,2,12),(1717,3,3),(3890,3,4),(3659,3,5),(2149,3,6),(2909,3,7),(3646,3,8),(3683,3,9),(2904,3,10),(3558,3,11),(3421,3,12),(0xea796,3,35),(0xbe7db,3,59),(1868,4,4),(3067,4,5),(2631,4,6),(2987,4,7),(3732,4,8),(3063,4,9),(3885,4,10),(3861,4,11),(2709,4,12),(1508,5,5),(3295,5,6),(3270,5,7),(3563,5,8),(3148,5,9),(3489,5,10),(3743,5,11),(3448,5,12),(1975,6,6),(3406,6,7),(3302,6,8),(3780,6,9),(2854,6,10),(3150,6,11),(4254,6,12),(0x129882,6,44),(1388,7,7),(3970,7,8),(3491,7,9),(3026,7,10),(3524,7,11),(3676,7,12),(1343,8,8),(3549,8,9),(2596,8,10),(3168,8,11),(3584,8,12),(1622,9,9),(3289,9,10),(3491,9,11),(3137,9,12),(2106,10,10),(3090,10,11),(3480,10,12),(1498,11,11),(2904,11,12),(0x19f28,11,33),(1402,12,12),(67185,13,48),(0x9f6a3,15,44),(39793,16,44),(0x29085,21,44),(81321,24,35),(57327,25,29),(21623,25,33),(0x95e00,25,35),(0x5eddc,25,44),(48358,25,48),(0x3ef43,25,52),(0x2bc73,25,55),(0x5f878,25,57),(0x4c5df,29,36),(82975,29,54),(0x22813,29,55),(72356,31,59),(0x33828,32,36),(0xbae00,32,47),(0xc0e34,33,35),(0x9c11e,33,36),(7873,33,39),(0x7d150,33,44),(0x3a3d7f,35,36),(84332,35,44),(0x4543b,35,47),(0x32ec4,35,56),(0x13c90e,35,58),(0x62291,36,44),(0x40c60,36,48),(0xf43b3,36,50),(0x29959f,36,57),(0x9450a,36,59),(49570,39,48),(56118,39,59),(0x3e6e8,44,46),(0xf083d,44,47),(0xd601e,44,56),(0x4e857,44,59),(0xfa920,45,59),(65942,46,54),(0x8bfa2,46,55),(0xdf836,47,48),(0x25ba5,47,56),(0x886d8,48,50),(0x1e10f,48,51),(0x48f55,48,53),(18647,48,54),(0x126918,48,59),(0xda5b5,50,50),(0xfed09,50,51),(0x1155c1,50,59),(22451,51,54),(0x23f78,51,55),(0x4e3ba,53,57),(0x5b656,55,59),(0x6dea4,56,59),(0x35af4,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(26955,![1,2,-2,-2,1,0,-4,-2,2,2,-1,2,0]),(136,![14,16,-16,-23,5,2,-40,-17,16,15,-14,22,-1]),(203,![5,8,39,24,15,-21,-5,13,-21,2,-40,33,28]),(1040,![18,3,-16,8,32,-11,-40,-7,5,11,-23,35,-5]),(41887,![0,4,2,-1,-2,-1,1,1,1,1,-4,1,2]),(439,![4,-35,-17,7,16,8,-14,-8,-10,-10,40,-10,-23]),(2511,![3,-9,40,7,-12,-8,-27,19,-1,-23,4,8,-1]),(502,![10,18,3,-23,-8,-16,-15,-22,21,14,-27,26,40]),(341,![1,-4,-4,40,16,7,-30,-2,10,1,-19,11,-7]),(1356,![17,-1,-40,-8,18,14,9,-23,1,10,-7,-16,-2]),(343,![7,24,-22,22,-27,-23,20,-21,40,-25,28,21,-25])]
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
theorem conclusion : AffineWireTree.Solves t9944 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9944

namespace W113Vega13.C00.N9945
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9945
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9945.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x42401,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,75340,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,0x2e338,0x1001010121100,[.raw 2 0x1f7775f 8 0x13a020135020104]⟩,⟨2,16506,0x110201010001,[.raw 2 0x35fddfd 16 0x13502013601320130012f012c02030c]⟩,⟨2,49092,0x110101020011,[.raw 2 0x35ddff5 8 0x135020104013a02]⟩,⟨2,1304,0x2110010001111,[.raw 2 0x35f7f55 10 0x132012e012c06013602]⟩,⟨2,65166,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020136020304]⟩,⟨2,54563,0x110011000211,[.raw 2 0x35f5ff5 6 0x12e02013902]⟩,⟨2,0x26b28,0x10110201100,[.raw 2 0x3dd7f5f 10 0x138020137020b020106]⟩,⟨2,25870,0x110112001110,[.raw 2 0x35d7f57 8 0x12f020304013702]⟩,⟨2,13750,0x1101001210011,[.raw 2 0x177ddf5 10 0x137020b020106013802]⟩,⟨2,61499,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,17804,0x10110201110,[.raw 2 0x3dd7f57 10 0x1380201040137020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9945.length) := [(501,0,0),(1354,0,1),(2455,0,2),(2423,0,3),(2350,0,4),(2268,0,5),(865,0,6),(2688,0,7),(2752,0,8),(2531,0,9),(1928,0,10),(1439,0,11),(2489,0,12),(1106,1,1),(2698,1,2),(2308,1,3),(1632,1,4),(2074,1,5),(1849,1,6),(2112,1,7),(2439,1,8),(2511,1,9),(1555,1,10),(2178,1,11),(2889,1,12),(12849,1,25),(0x2acda,1,36),(31604,1,39),(0x55f81,1,47),(0x113735,1,51),(0x120431,1,59),(375,2,2),(1956,2,3),(1543,2,4),(1467,2,5),(3570,2,6),(764,2,7),(2964,2,8),(2271,2,9),(2389,2,10),(2364,2,11),(2133,2,12),(1298,3,3),(2343,3,4),(2315,3,5),(1984,3,6),(1824,3,7),(1718,3,8),(1745,3,9),(1797,3,10),(2512,3,11),(2223,3,12),(1501,4,4),(2402,4,5),(1177,4,6),(2340,4,7),(1985,4,8),(1638,4,9),(2402,4,10),(1891,4,11),(1413,4,12),(0x2bc6e1,4,44),(1044,5,5),(1815,5,6),(1713,5,7),(2504,5,8),(2015,5,9),(2032,5,10),(2099,5,11),(2032,5,12),(1201,6,6),(2805,6,7),(2178,6,8),(2521,6,9),(2049,6,10),(1778,6,11),(2848,6,12),(712,7,7),(2522,7,8),(1971,7,9),(2733,7,10),(1972,7,11),(1395,7,12),(0x44458,7,48),(317,8,8),(1707,8,9),(1734,8,10),(2509,8,11),(1855,8,12),(924,9,9),(2137,9,10),(2386,9,11),(1874,9,12),(1234,10,10),(1681,10,11),(1678,10,12),(1111,11,11),(2777,11,12),(0x11bd45,11,48),(0x67047,11,58),(1282,12,12),(0x2afa7,12,48),(66298,15,44),(0x19cd20,24,35),(76779,24,44),(4642,24,50),(3545,25,33),(0x124869,25,35),(0x205be,25,44),(0xb0503,25,52),(0x344c7,25,57),(0x8ff35,29,36),(69581,29,56),(94782,31,35),(0xdd54b,32,36),(0x278ac,32,44),(0xe7c04,32,46),(0x69757,33,35),(0xa10ad,33,36),(10321,33,39),(64602,33,44),(0x1dfc5,33,45),(45453,33,46),(0x302c0,33,47),(0x86fa4,35,36),(0x1b1a4b,35,47),(0x6f2d8,35,48),(0x27d957,35,59),(13772,36,39),(0x14848f,36,44),(0xfe430,36,57),(0x9afec,36,58),(12436,37,48),(9847,38,48),(677,39,52),(0x10e404,43,44),(0x98f1a,43,46),(0x2ae34d,44,46),(0x46a7a,44,55),(0x1b1771,44,56),(0x7e193,44,58),(0xad6bf,45,50),(6337,45,57),(3928,45,58),(81745,46,46),(90473,46,48),(0x2d352,46,55),(0x12ab7a,47,48),(0x49ae2,47,52),(0xf41f9,47,55),(0x615a5,47,59),(89764,48,50),(0x4159d,48,53),(0xe99dc,48,55),(0x8110c,48,58),(43111,50,50),(0x169b5d,52,59),(10047,53,58),(0x8c8c3,54,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(207,![6,-10,-24,-5,33,4,-40,8,9,1,8,-3,-29]),(2574,![14,16,10,8,9,-11,-26,-3,7,6,-40,30,18]),(94,![3,6,-21,40,20,-7,19,-16,-10,-23,14,23,0]),(6885,![19,2,-40,-5,20,-3,30,-26,-8,17,-6,0,-1]),(24961,![0,1,-1,3,-1,-2,1,-2,2,-4,4,3,-2]),(897,![17,-3,-18,27,31,21,-40,-10,-2,-15,-20,6,4]),(14420,![1,-4,-2,-1,3,0,0,2,-1,-1,4,-4,-4]),(32,![6,-38,-15,-11,30,1,-1,24,-10,-11,39,-35,-40]),(1509,![38,23,-40,-2,-3,-8,34,-33,-1,-20,15,19,-20]),(1908,![18,7,24,-8,-2,11,3,13,-40,-12,-7,9,-6])]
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
theorem conclusion : AffineWireTree.Solves t9945 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9945

namespace W113Vega13.C00.N9946
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9946
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9946.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x11c4771c98eb060e,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x749d89c2d917f6,0x110201000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,0x811c51a65cab2e0,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,0x1d46175dfb99444,0x11211000011,[.raw 2 0x3d75ff5 16 0x13601350130012f012c02030c013202]⟩,⟨2,0x9876075304fdf5e,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d02013a0139012e06]⟩,⟨2,0x14c16d2f038198,0x1001010111102,[.raw 2 0x1f7755f 10 0x139012e012d06013a02]⟩,⟨2,0xeb3ba9f4e05016c,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013a02]⟩,⟨2,0x944c1fc7d514a9e,0x110101000112,[.raw 2 0x35ddfd7 10 0x13a0139012e06012d02]⟩,⟨2,0x75f82ab3afcc7bc,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020136020304]⟩,⟨2,0x5e57730a80466c4,0x110011000211,[.raw 2 0x35f5ff5 6 0x12e02013902]⟩,⟨2,0x9c00caeff7c7c50,0x10110201100,[.raw 2 0x3dd7f5f 10 0x138020137020b020106]⟩,⟨2,0x2ba8c5417ab8e5a,0x110101010002,[.raw 2 0x35dddff 12 0x1350201320130012c020608]⟩,⟨2,0x53ef1ea3e8f50e,0x110101200110,[.raw 2 0x35ddfd7 12 0x13a0139012f022308012d02]⟩,⟨2,0x19bae5f6e302b58,0x110112001110,[.raw 2 0x35d7f57 8 0x12f020304013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9946.length) := [(0x19749ba19804ecc4,3,13),(0x3bc05f3461f5dc0,4,39),(0x18fc0d4ccf750bb4,11,24),(0x44c76626b5dc46de,11,48),(0xbf93833813ea5c,13,33),(0xfb26c310180dab2,13,48),(0x13094eaf6d65f856,13,50),(0x40e435349156afc,13,51),(0x78bc84fb9d23516,14,48),(0x33d340fdcb26bf9a,15,44),(0x3602e68f4c04850,16,24),(0x1efa1d13dda83244,16,46),(0xe59f4f0de66f19e,17,47),(0x8e481a0e706bb74,21,47),(0x2f0366821976f53c,23,35),(0x1649a5ef8072bd1e,23,44),(0x2b6bc58f42dbfdc,24,29),(0x34f7412897d4b534,24,34),(0x1c421f5c647702,24,39),(0xfb4cd6a4fb83e54,24,50),(0x45275a88f134ea4,24,58),(0x29cd8e3e9380b50,25,25),(0x91a2164e2f27a76,25,29),(0x19f4c1283d8920f8,25,32),(0x9a402d460435126,25,33),(0x4bf73affac86b79c,25,35),(0x70c1dc74947d7bf3,25,44),(0xce8be56e23527fc,25,48),(0xfabe0f219349b33,25,51),(0x5acf6a53df68c96,25,54),(0x125963e728cebb28,25,55),(0xada6fc33d557404,26,35),(0x1ace6073d9abd4,26,39),(0x116e9f1b39e1ace4,26,44),(0x262cf7c5738b8c5a,26,50),(0x5ebb2d758d6959c,27,47),(0x1569c19dc3492c0c,29,50),(0x6c528284b73fd04,29,51),(0xb288ab7c31b51e6,29,53),(0x866f17795468b66,29,54),(0x1a9ff7e9a6634e48,30,35),(0x767ec345f4ed178,31,35),(0x13445294d245cbb0,32,32),(0x99d653f5af7d8c,32,35),(0x30ff5cea96961870,32,36),(0x760ed142c06e678,32,43),(0x6046c542d5135180,32,44),(0x1c70d0ce1e4782d2,32,47),(0xf75b542ec2a1a98,32,53),(0x190f51c1ba81d29c,32,58),(0x32d511eafb6e4ac4,33,35),(0x1c7cb0682c54272e,33,44),(0x1154c683b12da5ee,33,47),(0x439f100fd6fd048e,33,58),(0x357935f42e49046,35,38),(0x6cb8ac81f4b7b13,37,48),(0x29481d4bb4e3100,38,44),(0x146c8b8aa4e3923,41,48),(0x1edfe44c5ae1d5,42,46),(0x3962ef1b2216f148,43,43),(0x483364f0d8c04ff5,44,44),(0x26cf5f04b841e5cb,46,52),(0xb95653c0a5148d8,46,56),(0x52af0a95f14802e,46,58),(0xd181bb109abd6b9,47,48),(0x4892ba21f1e581cc,47,52),(0x17a435afa473ff42,47,55),(0x4892a6f7a9863508,47,57),(0xdb73d8e3a23628c,48,50),(0x8be22fd043d2af12,50,50),(0x5282b2659a77a2e0,50,51),(0xfd2020aa8ed0940,51,51),(0x18c144c45157204a,52,56),(0x1bbd62aea553f671,53,53),(0x334fb0346562198,53,56),(0x314ca3d4976a6d36,54,54),(0x28bf373f0e55129,55,58),(0x3448122a160ddcce,56,56)]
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
theorem conclusion : AffineWireTree.Solves t9946 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9946

namespace W113Vega13.C00.N9947
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9947
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9947.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xc3043511fd403091fee80,0x1001010101112,[.raw 2 0x1f77757 12 0x1320130012c020608013502]⟩,⟨2,0x19a25f5d72c96eccf30490,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13402013302]⟩,⟨2,0x111dcb5de1d024761653b0,0x1021010000111,[.raw 2 0x1f77fd5 23 0x134020a390538053605330a320a2c0620021d02190f13]⟩,⟨2,0x2ca05fb6e908d172c7a7b8,0x1011020001011,[.raw 2 0x1d7ff75 23 0x12c020a39053505320530052f02200219041802110a13]⟩,⟨2,0xc2bb7aec8c1e241ca408a,0x1011010001012,[.raw 2 0x1d77f77 25 0x12c02053705360f350f320f30052e0220041f021902111415]⟩,⟨2,0x1558f4157fe1ffad7de2a,0x1021010001011,[.raw 2 0x1f77f75 30 0x12c02283946361e354134413241301e2f01294c20021d020f0c0d01a019]⟩,⟨2,0x3d229c5cdd9f4208ef1b20,0x110201010001,[.raw 2 0x35fddfd 16 0x13502013601320130012f012c02030c]⟩,⟨2,0x2d790975f3e461c5b6f592,0x120011000011,[.raw 2 0x37f5ff5 21 0x13902053605340532052c0420021d021802160a11]⟩,⟨2,0x316f58aef39ba45c677f9a,0x110021000011,[.raw 2 0x35fdff5 22 0x13902012a01290128012701261421141a461801af11]⟩,⟨2,0x27a9406289384a6ba27a3e,0x210011000011,[.raw 2 0x3df5ff5 10 0x1390201340133013206]⟩,⟨2,0x24d8993bc4a27240a055aa,0x1001010200011,[.raw 2 0x1f77ff5 30 0x139013601320130012c0a012a012901280127012614214620141a01af11]⟩,⟨2,0x6e33e6002aa51131c97d0a,0x1001010100012,[.raw 2 0x1f777f7 18 0x139013601320130012c0a01350203020206]⟩,⟨2,0xd2f59249bc08cdea98a0e,0x2011010000111,[.raw 2 0x3d77fd5 12 0x13402013901360132020308]⟩,⟨2,0x19fde4951a39755a45ea5c,0x11011200011,[.raw 2 0x3d75ff5 29 0x193919380f3719300f2c0a2b01270a200a1d041c0e1904163c19013202]⟩,⟨2,0x6716252705bcd94ff3926,0x1110020000111,[.raw 2 0x15fffd5 27 0x13901340132060f390a3605330530052c0221022006180a030a13]⟩,⟨2,0x22bfbddc7a92fe52823d1a,0x11211000011,[.raw 2 0x3d75ff5 23 0x53905380a360530052c052b041f041d02180f13013202]⟩,⟨2,0xd8869fb869280e7d83214,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1320201390134013306]⟩,⟨2,0x1d26f5c1838626e6ce416,0x1110010001012,[.raw 2 0x15f7f77 27 0x1390132012c0605380a37053605350a300421021b021802110f13]⟩,⟨2,0xe31caf5c0c170de031368,0x1021100111100,[.raw 2 0x1f5f55f 21 0x53605340532052c0420021d021802160a11013902]⟩,⟨2,0x164133979c51ddb2431354,0x110101211100,[.raw 2 0x35ddd5f 30 0x12a012901280127012614214620141a01af110139013601320130012c0a]⟩,⟨2,0x6187e83907da7f67ecaf8,0x10110201110,[.raw 2 0x3dd7f57 10 0x1380201040137020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9947.length) := [(0x1db9ce9f962e444066ea20,1,39),(0x1a9198c08e41e702ea54c,1,42),(0x5915b0a028aeaa4072a82c,13,33),(0x3874a007f436aaf36a70e8,13,36),(0x55bce78741f41ebba82028,13,48),(0x1f5c4f011b62a9bb590ebc,14,33),(0x5714abdaee8d97b597238,14,39),(0xb23eba7c6613d6c72c9abc,15,36),(0x117dcb1046809c5d16848,16,24),(0x1de49bd5deae6be9e83c2a,16,52),(0xd852d61056806b6e5fc61c,17,50),(0x32a3bac6bebea5b4938044,19,29),(0x9c2775ebd956a7a6199c6a,19,54),(0x623ea61288380368a95404,20,24),(0x10ea3b55a16223feabe3dc,20,25),(0x859d1dd51986d01cc761c0,20,57),(0x48c98f4c847bba53bafd46,21,54),(0x26428b21969bc95b3e0f3c,22,57),(0x1f40ed5c5fdba66036d4b8,23,29),(0xe5519a683f5687b2520da,23,54),(0x1ec2de6c026a7dcb8eca4c,24,25),(0x477d5058acf5930af2b860,24,26),(0x61e76dcd9c535215968670,24,29),(0x80b74d990884283efbc9a0,24,34),(0xbf78d96df885ad6339472,24,41),(0x2b13a815e730dccd2b3572,24,56),(0x1e057d6dde96de589707c4,25,25),(0x333e79595c4621796b04,25,26),(0x7d906a86f41cc38b1ae8c,25,29),(0x1af348ce8b475f0699f46e,25,48),(0x92c7f17e019d2d40f0a0e2,25,52),(0xa2c1a57d38759465e565a8,26,44),(0x14258a72e65ed1b1c59e38,26,52),(0x31de2c1e909c7af6747acc,27,29),(0x4d6d2a643f33f1a9c404bc,28,54),(0x3574cee6b957ba58ec22e,28,55),(0x10191c66a2dce281bbd866c,28,57),(0x23a6957d4416c2d9631acc,29,31),(0x4041ce468424c933ef2,29,39),(0x1b9dfbad692a5d580aab8a,29,51),(0x27ed8337b0e55c8939cdc,29,57),(0xc54957f3ec74fdb318f3ae,31,44),(0x75aa425e6a90c5bfdd2480,31,52),(0x492fe6a9d177240cd0f86,32,39),(0xf68ba73c408d8fb34f2,32,55),(0x27c7f8ae1b366370c88bcc,32,56),(0xb7714d17c95abb37b74ec8,33,36),(0xf1b6e2a1f55c6d4e48a946,33,43),(0x7fe5d311ae5155798b7e78,33,47),(0x5fa7e307cc9bdbdf861ed6,33,53),(0x15a0a124b3f77071ea75be,33,57),(0xff2d7ad7550158b29192,35,39),(0x1d59d9e1122024a45173c2,35,42),(0xf74a7db0176da0e554ba2,36,38),(0xfc44c91712a9c254a69d8,38,44),(0x68c904a36b5bfab5399d0,38,50),(0x180387e1776b00f097cd1,38,56),(0x74d0595a9d1ec459c24c5,38,57),(0x28b480640c9a47b4eb7a,39,39),(0x5007d0553e1cca3aab315,39,48),(0x109e41d4247ba4b6f6de83,39,54),(0x32046febde8ea87fd754c,39,55),(0x31b3bbafa3903924df827,40,50),(0x1191c4e3f37ca0097ae0f3,40,55),(0x1d4073f218f3fe63873b88,41,44),(0x17d9d0c5bbe5ff8d78505d,41,48),(0xd1a227914a48e28da8879,41,50),(0x2ba12126ac371c85a611c2,41,57),(0x13d0433429e1d9be951498,42,52),(0x2ebc3f4b452e1029df6d9,42,57),(0x1598641e5336cabbed0620b,56,56)]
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
theorem conclusion : AffineWireTree.Solves t9947 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9947

namespace W113Vega13.C00.N9951
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9951
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9951.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xf41628cd459c148180fc,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x4f321e45251eb07c8ffc,0x11211000011,[.raw 2 0x3d75ff5 29 0x1e3a1e372836233505332330052f282c0127021f0a1d0a174119013202]⟩,⟨2,0x4975749fbfdd1cda8bda,0x1010010002111,[.raw 2 0x1df7fd5 10 0x13a0132012c06013302]⟩,⟨2,0x49f10947288de76816c6,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13802013302]⟩,⟨2,0x11ecf56303a95529b5e,0x2110010000111,[.raw 2 0x35f7fd5 8 0x138020136020304]⟩,⟨2,0x8d5e586add0dd8e34dd4,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13402013302]⟩,⟨2,0x40aabd02b528c62c9882,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020136020304]⟩,⟨2,0x15f75dd7ebff07d3a8a8,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013a0133013206]⟩,⟨2,0x377d882b3518d79eb76c,0x1100100111200,[.raw 2 0x17df57f 10 0x13202013a0134013306]⟩,⟨2,0x4074628d25dfe3873a24,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,0x209f566d0dfbfcfa93ec,0x120101010001,[.raw 2 0x37dddfd 31 0x135020a3a1e371936283405320530372c01276e230e200c1806113c01551b]⟩,⟨2,0x2fe2af9bb85c91dd141e,0x110201010001,[.raw 2 0x35fddfd 31 0x13502053a0f370f360a322330232c01273224021908180c110a0328013c1b]⟩,⟨2,0x25a096b2883c72f38b62,0x110101010002,[.raw 2 0x35dddff 25 0x135021e3a23322330232c0127081a02190a1202110a033c15]⟩,⟨2,0xa15cfde05cef8b16ec34,0x1001010101112,[.raw 2 0x1f77757 25 0x1e3a23322330232c0127081a02190a1202110a033c15013502]⟩,⟨2,0x93e4fab09153f7b6dda6,0x110210001110,[.raw 2 0x35f7f57 26 0x137023c3a0538463637356e310530022a14190412141101af15]⟩,⟨2,0x202f46708f3bcbf611ba,0x110120001110,[.raw 2 0x35dff57 10 0x137020136012e012d06]⟩,⟨2,0x44f796ccdff4948530f0,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9951.length) := [(0x6055ac995e825feee580,1,14),(0x5cbc47ec3d322df53dd8,13,25),(0x689bc9e2917d0ff7d02c,13,48),(0x1f68c3c5317608b1f3a9e,13,58),(0x4b0af4bb925f92c50c44,15,35),(0xc470c90b2bc4763764bc,15,44),(0x425276f0664653fa5ba4e,15,55),(0x1dcc219bc418151cd2ff0,16,35),(0x1974a6d6a84262fcc5e4,17,39),(0x1866091ff0180105e4ae2,18,54),(0x17aeed4493aba65a7aa48,19,56),(0x121bda50fe2219f4fd87c,20,35),(0x16a0cfb2828dbdb6c6b52,20,58),(0x7675feac9f27f3a47372,21,58),(0xdd7653d798291e184f70,22,35),(0x7a25dad41c0712ab9364,22,55),(0x1f293495a0598a42f3e3e,22,58),(0x29250416a27e7aa2a8858,23,35),(0x5e1a7ebfa46a3073e9e8,23,44),(0xe90cecfcce4d13b9a0a0,23,53),(0xaff5565e8e5d0d202d00,24,25),(0x1b1601c5051ff7cce9fa8,24,34),(0x3bf41ffd7ec531eb47280,24,36),(0x515b73ef2a4e3e8ec2c4,24,45),(0x63da1e88751f107498fa,24,55),(0x602446f19acf4d53ae5c,25,26),(0x15a6c7f72356a4f193504,25,29),(0xc84990a44693051b7ef4,25,32),(0x9c5bd841a3aa2e476b64,25,33),(0xf18f133f3fd9f0b545e0,25,44),(0x3027c72fb4828b86e2fbc,25,52),(0xf0342c6bb76e8895180,26,44),(0xab1ee2d4018d56c15532,26,55),(0x10377b90052293d097f5c,26,56),(0x1ccab674b349871182e68,27,55),(0x27d4ef236fd707553ec2,29,39),(0x341191e0beea657a164,29,40),(0x47526d8d786d58b706ba,29,48),(0x3f4ec2db3e6650737618,29,51),(0x25882637225e126ffb362,29,53),(0x216e2c0364c82733e25b8,29,55),(0x51a3a02304f5ba0aea2,29,57),(0x1397ba4b3f8ba5d79e5b8,30,35),(0x4e1f7c9d10c21b1cca12,30,58),(0x3faa3496a64cd6b20fee8,31,44),(0x210ed5e6196376783c904,32,36),(0xe8244a229823c411a36,32,45),(0x2ba8eafcaf7cbce0d0888,32,58),(0x109f9becb180141e6e536,33,56),(0x6c0976e6413f00935046,35,40),(0x184133685768582a8d4,35,42),(0xac705570d9916503b5c,36,38),(0x451c674c77835f4fac62,38,44),(0x2deaf3b6a783ebf082a8,38,48),(0x33f89da383777104d3a8,38,50),(0x38b57733f0fa51b010,38,55),(0xfd1dce24d9e4b4c5a59,39,48),(0x28a7160a46787d8b479c,39,50),(0x2333727bc4bb21a2bee0,39,54),(0x7a800e315e5c952a5e56,39,58),(0x3074c4ae15982367be46,40,44),(0x31fb1afee9a817c552c5,40,54),(0x20aa9794d0969200ef47,40,58),(0x2ef75085fe625d98055c,41,44),(0x221be0bceb35a068f645,41,48),(0x223d1bed9db9732b72cf,41,58),(0x95d97d11bfee7dc064b,42,44),(0xc016148057f9d7c6d65,42,54),(0x1d28a5d69a3d08ab9748,42,55),(0x41c4a6ce87f4bf4ba264,49,53),(0x1fd20817a0c2ae241ea45,50,50),(0x30f993774030dd5a800e2,50,57),(0x42c83f3d9f5b1617e0227,51,51),(0x706dad9730d69471d9a1e,53,53),(0x32ee9ca6503c979fe3a17,58,58)]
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
theorem conclusion : AffineWireTree.Solves t9951 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9951

namespace W113Vega13.C00.N9953
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9953
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9953.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x13e6c9eab10,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020136020304]⟩,⟨2,0x111aed464c,0x2110010000111,[.raw 2 0x35f7fd5 8 0x138020136020304]⟩,⟨2,0x72e143fddc,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13802013302]⟩,⟨2,0xabb729ac48,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0xa291bd7100,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13b02013302]⟩,⟨2,0xb55e962c08,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,0x458682e808,0x110201010001,[.raw 2 0x35fddfd 31 0x13502053b0f370f36053223301e2c01273224021908180c110a0328013c1b]⟩,⟨2,0xf4a8044a80,0x1001010101112,[.raw 2 0x1f77757 25 0x1e3b05322330052c0127081a02190a1202110a033c15013502]⟩,⟨2,0x510eb597fc,0x110210001110,[.raw 2 0x35f7f57 30 0x13702553b01f53601873519315530022a0a21141a0a170a152c1202a717]⟩,⟨2,0x3775697204,0x110120001110,[.raw 2 0x35dff57 10 0x137020136012e012d06]⟩,⟨2,0x2bfcef9ed0,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9953.length) := [(0x2939191998,1,46),(0xab83e065828,1,56),(0x12cf27d55184,7,59),(0x6dfa10981c,15,48),(0xd3c69b8abc,15,55),(0x8482a2e50c,21,55),(0xefeb615090,23,44),(0x1ea2e5e5640,23,54),(0x18297ff2490,24,25),(0x719b4b00f98,24,35),(0x1b81c0b9ca0,24,36),(0x1ef2149d3d0,24,48),(0x21823e6f48c,24,53),(0x6cd23bc9ca0,24,55),(0x521faa70ac,25,25),(0x21ca1d001c8,25,29),(0xd360f51050,25,32),(0x7673bf7ef14,25,35),(0x26ef24beb1a,25,44),(0x2105a03a176,25,48),(0x1baf217b7a0,25,52),(0x262a5a58660,25,53),(0x19a609e53d0,25,54),(0x4a90ddf871a,25,59),(0x28f4a034338,26,55),(0xdea23d6338,26,56),(0x48b5d379348,27,35),(0x164d425dee4,27,54),(0x5c4d408eb68,27,55),(0x4149fba754,28,54),(0x160166fb08,29,39),(0x12c32233ae8,29,46),(0x135e941c65a,29,54),(0x1de120a151c,29,56),(0x7922e992d80,31,35),(0x1a1eb5ff292,31,54),(0x9e52c6e9d60,32,35),(0x7651d639640,32,44),(0x2a4514f2908,32,47),(0x58485260ac,32,53),(0x140dddc324a,32,54),(0x13ca8411064,32,55),(0x9d0c134580,33,54),(0x26b9b3fcbb4,33,55),(0x5fe4d9f4b0,35,38),(0xa68366e3220,35,48),(0x63c9fec57ac,36,59),(0x271b8103282,37,48),(0x18c597c108,38,48),(0x39c77a6353,38,54),(0x5b00087968,39,59),(0x683f798a6,40,48),(0x2e2fec8bc6,40,59),(0x10a9f3c2ad,43,43),(0xe1754a9cb2,43,59),(0x6c7425a763d,44,44),(0x16af0e61d36,44,45),(0x71e4c55cb5e,44,48),(0xae58936602c,44,53),(0x26994573852,45,53),(0x30b748d7106,45,59),(0x22ccccb408f,46,47),(0x1ffac79d96d,46,55),(0x361d67d2798,46,59),(0x39e2ec16860,47,52),(0x6d7f6f4f1bc,48,53),(0x1f790ee17b1,48,54),(0x22695815b7e,48,55),(0x2ea6d7a5eea,48,56),(0x43cbff4fe48,50,50),(0xda485a9e20,50,56),(0x5b4b7644cce,51,53),(0xdf103d7878,51,54),(0xfcbd5569f0e,53,53),(0xadb206b972e,53,55),(0x20e8146b2fc,56,57),(0x58db3b20dea,56,59),(0xb7da30f3d0,57,57),(0x40e14882928,58,58),(0x817f971f0c,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t9953 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9953

namespace W113Vega13.C00.N9955
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9955
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9955.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,40257,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,93711,0x211011000011,[.raw 2 0x3d75ff5 10 0x13b012e012c06013202]⟩,⟨2,78589,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013602]⟩,⟨2,34923,0x110210001111,[.raw 2 0x35f7f55 25 0x28385037053528312330052d01280c21121f021c7815013602]⟩,⟨2,20728,0x110011000211,[.raw 2 0x35f5ff5 14 0x12e02013c013601320130012c0a]⟩,⟨2,84405,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13402013302]⟩,⟨2,46267,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b02013c022204]⟩,⟨2,86753,0x120100111100,[.raw 2 0x37df55f 8 0x13c022204012b02]⟩,⟨2,95182,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,0x1c40e,0x110101010002,[.raw 2 0x35dddff 10 0x135020130020c020306]⟩,⟨2,47436,0x1001010100211,[.raw 2 0x1f777f5 8 0x130020c04013c02]⟩,⟨2,80795,0x1001010101112,[.raw 2 0x1f77757 10 0x130020c020306013502]⟩,⟨2,34977,0x110120001110,[.raw 2 0x35dff57 10 0x137020136012e012d06]⟩,⟨2,65446,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,74804,0x110210001110,[.raw 2 0x35f7f57 10 0x1370201360131012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9955.length) := [(2206,0,0),(4325,0,1),(4401,0,2),(4698,0,3),(4472,0,4),(4799,0,5),(4522,0,6),(4614,0,7),(4268,0,8),(4230,0,9),(4522,0,10),(4127,0,11),(4191,0,12),(2569,1,1),(3946,1,2),(3337,1,3),(4167,1,4),(3902,1,5),(4965,1,6),(4471,1,7),(4927,1,8),(4797,1,9),(4499,1,10),(4628,1,11),(4360,1,12),(0x4664c,1,25),(48963,1,39),(0x169d7d,1,45),(0x2a7006,1,56),(0x16de3d,1,59),(2806,2,2),(4935,2,3),(4429,2,4),(4243,2,5),(3719,2,6),(3888,2,7),(4209,2,8),(4522,2,9),(4035,2,10),(4876,2,11),(5709,2,12),(0x132214,2,55),(2992,3,3),(4812,3,4),(5270,3,5),(3612,3,6),(4499,3,7),(3858,3,8),(3919,3,9),(4408,3,10),(4067,3,11),(4144,3,12),(0x82904,3,50),(0x3a793,3,54),(0x19dd49,3,55),(2418,4,4),(4753,4,5),(4304,4,6),(4984,4,7),(4172,4,8),(4152,4,9),(4438,4,10),(3973,4,11),(4025,4,12),(0x122232,4,36),(2442,5,5),(3951,5,6),(4389,5,7),(4237,5,8),(4218,5,9),(4462,5,10),(4321,5,11),(3786,5,12),(2318,6,6),(4292,6,7),(5017,6,8),(4923,6,9),(4438,6,10),(4767,6,11),(3991,6,12),(2420,7,7),(4501,7,8),(4372,7,9),(4361,7,10),(4374,7,11),(3777,7,12),(0x1aa44b,7,44),(0xf5164,7,48),(2278,8,8),(4481,8,9),(4634,8,10),(4451,8,11),(4478,8,12),(2244,9,9),(4555,9,10),(4472,9,11),(4873,9,12),(2232,10,10),(4541,10,11),(4028,10,12),(2205,11,11),(5041,11,12),(3115,12,12),(0xd62c8,24,35),(0xe4be0,24,36),(0xabb65,24,44),(0x37df8,24,48),(0x29b03,24,55),(59727,25,33),(0x6c0a4,25,35),(0x583dd,25,44),(0x6cc61,25,48),(0x518ad,25,50),(52166,25,54),(0xe3e86,25,60),(0x2a804,26,35),(0x375e4,29,36),(75522,29,46),(0x3e20d,33,56),(0x19f98,33,59),(55271,34,36),(0xb59a8,35,35),(0x5e834c,35,36),(12206,35,39),(0x1e8a7a,35,44),(0x28c06a,35,48),(0x1c5a4,35,52),(0x135805,35,55),(0x96d64,35,56),(0x1fe19c,35,60),(0x2f1e9,36,44),(0xe0754,36,52),(0x23a770,36,53),(0x18556c,36,54),(0x3a634f,36,55),(0x183ac7,36,56),(0x21ee07,36,60),(19043,39,48),(23925,39,56),(70743,39,60),(9841,43,44),(0x185b5c,44,44),(0x211989,44,46),(0x1d1ed5,44,47),(0xb3683,44,48),(0xa92c4,44,53),(6339,46,48),(432,46,52),(0x75cba,46,56),(0x15fccd,46,60),(0x24569f,47,48),(0x4caa1,48,55),(0x9528a,48,56),(33354,50,50),(0x11eda2,50,55),(0x2cb8f,53,53),(95433,54,55),(0x27c013,55,60),(0x2d290,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(12936,![1,-1,-1,1,4,-1,-2,2,0,0,-1,0,-2]),(628,![7,-6,-11,7,40,-9,-20,25,-1,-3,-14,-1,-16]),(26545,![0,4,-2,-1,1,-2,0,-2,1,1,-2,4,2]),(19965,![1,0,-2,-4,-2,-1,-1,1,4,3,0,-2,-3]),(33,![6,1,-17,-40,-22,-9,-7,9,37,29,-5,-16,-34]),(1049,![20,-5,-18,3,33,-25,-40,-7,15,19,-22,28,-15]),(1200,![8,-7,-24,17,7,20,2,10,-3,-10,9,-14,-40]),(2075,![3,-28,28,40,8,16,-24,-7,-19,-12,-5,-2,16])]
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
theorem conclusion : AffineWireTree.Solves t9955 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9955

namespace W113Vega13.C00.N9956
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9956
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9956.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2d457,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x24f20,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013602]⟩,⟨2,68750,0x2110010001111,[.raw 2 0x35f7f55 8 0x138020304013602]⟩,⟨2,19214,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13402013302]⟩,⟨2,57641,0x110021000111,[.raw 2 0x35fdfd5 10 0x12e0201370136012d06]⟩,⟨2,84571,0x211011000011,[.raw 2 0x3d75ff5 10 0x13b012e012c06013202]⟩,⟨2,0x1d506,0x1001010101112,[.raw 2 0x1f77757 10 0x13c0203020206013502]⟩,⟨2,60983,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13c02012a012901280127012614214620141a01af11]⟩,⟨2,0x1dbbd,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,4628,0x1001010100012,[.raw 2 0x1f777f7 10 0x13c0201350203020206]⟩,⟨2,0x199c1,0x110101011102,[.raw 2 0x35ddd5f 10 0x1350203020206013c02]⟩,⟨2,1649,0x110120001110,[.raw 2 0x35dff57 10 0x137020136012e012d06]⟩,⟨2,19052,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9956.length) := [(12268,0,0),(24311,0,1),(23990,0,2),(23711,0,3),(24239,0,4),(24018,0,5),(24298,0,6),(24561,0,7),(24413,0,8),(24088,0,9),(24220,0,10),(24026,0,11),(23989,0,12),(12383,1,1),(24125,1,2),(23666,1,3),(24074,1,4),(23801,1,5),(24285,1,6),(24024,1,7),(24236,1,8),(24435,1,9),(24007,1,10),(24791,1,11),(24520,1,12),(1309,1,38),(0x1a068e,1,53),(12208,2,2),(24601,2,3),(24136,2,4),(24386,2,5),(24173,2,6),(24105,2,7),(24102,2,8),(24236,2,9),(24300,2,10),(24260,2,11),(24323,2,12),(0xd6a12,2,55),(12704,3,3),(24347,3,4),(24783,3,5),(23902,3,6),(23966,3,7),(23829,3,8),(24345,3,9),(24323,3,10),(24203,3,11),(24338,3,12),(0x18ec59,3,52),(0x29be72,3,53),(0x9db8a,3,56),(12211,4,4),(24241,4,5),(24053,4,6),(24290,4,7),(24253,4,8),(24249,4,9),(24116,4,10),(24226,4,11),(24098,4,12),(0x800d6,4,36),(0x3d9aba,4,60),(12336,5,5),(24150,5,6),(24260,5,7),(24038,5,8),(24141,5,9),(24403,5,10),(23801,5,11),(24133,5,12),(12239,6,6),(24289,6,7),(24308,6,8),(24086,6,9),(24395,6,10),(24027,6,11),(24189,6,12),(0x38e55,6,53),(0xe0953,6,54),(94973,6,55),(12417,7,7),(24463,7,8),(23861,7,9),(24403,7,10),(23535,7,11),(23716,7,12),(0xa9966,7,35),(0x324363,7,44),(12257,8,8),(24062,8,9),(24239,8,10),(24075,8,11),(24002,8,12),(12230,9,9),(24030,9,10),(24704,9,11),(24501,9,12),(12239,10,10),(23796,10,11),(24099,10,12),(12689,11,11),(24797,11,12),(12329,12,12),(0x2428ab,12,55),(0x27968,14,55),(67342,17,55),(0xe4b43,24,35),(0x80bf0,24,36),(0x56bc2,24,44),(0x9a383,24,55),(0x43127,25,32),(0x7daf6,25,35),(0x86153,25,44),(0x2494b,25,48),(0x6b4a3,25,52),(0xa9584,25,54),(0x66540,26,55),(0x261b0,29,36),(0x7ffe4,29,46),(0x4f51b,29,54),(0x70e92,29,60),(0xb0363,31,35),(0xa693b,31,55),(0x3369b,32,43),(0x5fced,32,44),(0x5b686,32,53),(0x33215,32,54),(0x126037,32,55),(16228,33,38),(12104,33,53),(0x1c4f2,33,54),(0x6f266,33,55),(0x7c048,33,57),(0x3b6a2d,35,36),(0x7ef9a,35,43),(0x10524a,35,44),(0x4422d6,35,46),(0x34a57,35,48),(0x589d6,35,53),(0x7336a,35,60),(0x1c9bb,36,44),(0x81697,36,48),(0x4bd56,36,50),(0x17e709,36,52),(0x138a77,36,53),(25751,38,48),(49266,39,48),(17370,39,53),(0x17af88,43,44),(0x816ff,44,46),(0x78272,44,47),(0x125043,44,53),(0x5dc8b,44,55),(0x122472,44,60),(0xea770,46,52),(0x2fa52,46,54),(0x2b26d,48,57),(0x7d4f4,48,60),(0xdcddc,50,50),(0x148bc0,50,60),(0x30775,51,54),(0xad355,52,55),(0x26c1d,52,60),(0xca22f,53,53),(24480,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1383,![14,-10,-17,12,40,-8,-39,20,5,12,-30,14,-24]),(1236,![8,-21,-1,1,2,13,5,26,8,-18,14,-40,-23]),(5866,![17,17,-12,-40,-3,-21,9,12,16,-5,-4,2,-6])]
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
theorem conclusion : AffineWireTree.Solves t9956 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9956

namespace W113Vega13.C00.N9957
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9957
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9957.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x4166cac309efdc8c62,0x2110010000111,[.raw 2 0x35f7fd5 8 0x138020136020304]⟩,⟨2,0xe048e0c01d3547bd24,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13802013302]⟩,⟨2,0x9da35f04b83270fd66,0x1120010000111,[.raw 2 0x17f7fd5 21 0x1380205390533052c052b0420021d021902180a11]⟩,⟨2,0x58acdc4783036bd26c,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013602]⟩,⟨2,0x15c99799e0666a9a80,0x2110010001111,[.raw 2 0x35f7f55 10 0x132012e012c06013602]⟩,⟨2,0x294d560acca7443c7dc,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020136020304]⟩,⟨2,0x1b75ac8bf314af90ae4,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x11cb62bbec16498f1a0,0x110021000111,[.raw 2 0x35fdfd5 10 0x12e0201370136012d06]⟩,⟨2,0x1b11b53e74bf3b1b136,0x120100111100,[.raw 2 0x37df55f 21 0xa3905370a320530052d0420021d040d0f11012b02]⟩,⟨2,0xfd8684539f384163f4,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,0x66daa291829bf71186,0x1001010211001,[.raw 2 0x1f77d7d 16 0x12d020139013801360133012e02010c]⟩,⟨2,0x106c43b1b2cc33bdaf0,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0xc8ba593b4fb001a708,0x11211000011,[.raw 2 0x3d75ff5 29 0x5390a360a3505330a300a2f0f2c052b041f021d021902181419013202]⟩,⟨2,0x1a226ddc301abcaa7e8,0x1001010101112,[.raw 2 0x1f77757 21 0x5390a320a30052e0f2c021f041904110f11013502]⟩,⟨2,0x11300cb58bd36a296ae,0x1001210101110,[.raw 2 0x1f77757 25 0x5390a370a360a320a30052f0f2c021f041904110f15013502]⟩,⟨2,0x5fba1e288e668ae076,0x1001010211011,[.raw 2 0x1f77d75 31 0x53705330532052d0a2c0a220221021a061914130139013801360133012e0a]⟩,⟨2,0x1f9fec13b78c562e62c,0x110100201100,[.raw 2 0x35dff5f 26 0x1390138013306012a01290128012701261421141a461901af11]⟩,⟨2,0x16f44d3646a4deaf264,0x110101011002,[.raw 2 0x35ddd7f 12 0x13502030401320130012b06]⟩,⟨2,0x14086b25284950b630,0x110101010002,[.raw 2 0x35dddff 21 0x1350205390a320a30052e0f2c021f041904110f11]⟩,⟨2,0x3511019d567b0b5a66,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13602012e020304]⟩,⟨2,0x6a23013cadf5852a64,0x110120001110,[.raw 2 0x35dff57 10 0x137020136012e012d06]⟩,⟨2,0x15d0a003fef92d0a172,0x110210001110,[.raw 2 0x35f7f57 25 0x13702053905380f3605350534053002210219021704121415]⟩,⟨2,0xc5a5a06c1d2783fcc2,0x1021011010011,[.raw 2 0x1f75df5 21 0x539052b022102190218040d0a0d01390138013306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9957.length) := [(0x68c0f5fa909f1f0a3c0,1,14),(0x9241d22bdc4d327c00,1,39),(0x87154bd9ef7d32d1e14,11,33),(0x10d4023a3e291109418,13,14),(0x4698013076bc25fdef4,13,31),(0x13340fb084b2078661a,13,48),(0x8339cbcc7ca9495946,14,39),(0x3add6e2cd94415471cc,14,55),(0x9d9cad2afc23b40744,14,56),(0x16b857897198c58cdaa,15,44),(0x652aa244accdc025bb4,15,55),(0xb77351de85197937aa,15,57),(0x4c24f6a6694578beac,17,25),(0x3619b51def2b1ef464,17,29),(0x582d2c8bf8d8101b87c,17,50),(0x313701885309f422a90,17,51),(0x33d7ba4c77ff3c974bc,17,54),(0x36196faa0be5807f64a,18,53),(0x67b3cb4b7d625c7cec,19,29),(0x1fa746f66610f0738dc,21,25),(0x5e19ec6dd25add4650,23,25),(0x85381deb891fece8560,23,44),(0x84249d832e8f5f5316,23,53),(0x291677f9ee5498481e8,23,57),(0x8127c4b5508df9f34d0,24,25),(0x5c1e38c98a505207e8c,24,34),(0x73348d61604e24ef4c,24,45),(0x86c9ef078b844b63cc,24,50),(0xb20423be95ffee2e082,24,55),(0x24d5f678745403fd7de,24,56),(0x3c0bba82e080ebe5700,24,57),(0x42ae69cc5630b74b018,25,33),(0x842356e8ec8c2c67390,25,43),(0x17d667bff24d34900cc,25,48),(0xaac8aa7372f389ce78,25,54),(0x113c18c6cf489bd7cf0,25,57),(0x89e0ae53329791a48cc,26,35),(0x718d0a8da72d1ecaa7e,26,55),(0x3681ac8e5f50d3a9e90,26,56),(0x5916f794202b144ac3a,27,55),(0x639599ebb66a103890,29,29),(0x3545eccf32ad1f9ae08,29,51),(0x317ebee37f473900e2c,29,54),(0xf1ae8fb1cf11e46c78,30,33),(0x320ffc09fc4c450dfd6,30,46),(0x1e30c21975485dfcc16,30,48),(0x86540b081dd8741f830,30,57),(0x54ae539a7e9756fffc,31,53),(0x77e9cc71222d554748e,31,57),(0x269817075988f73cea,33,39),(0x378933e6adb59d13ce,33,40),(0xa2a9baae895dd8f882,33,46),(0x8f3f2a3a766586a5e52,33,55),(0x10a61db8f524119d00a,33,56),(0x4a366fc9cdcc0efa9d,38,44),(0x80c7956461f48e30c1,38,48),(0x223071fd0b79081e0c,38,56),(0xb1b6e39b82e4127b73,38,57),(0x26c70769dcbdbda3fa,39,57),(0x11e1ba9eba2a29f75d,40,44),(0xbfe43438e0bcd853cf,40,57),(0x37a00e42b0c4362b88,41,48),(0x38539988e777721b0b5,44,53),(0x7787111c4f455d59146,45,45),(0x5547565e15d6d137d1b,48,48),(0xc5d59103f5317b0b1ee,50,50),(0xd4c897bf7b043ff8210,52,56),(0xb23370fcc4a1661c1e5,53,53),(0x2d48ba86459e3d54786,55,56)]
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
theorem conclusion : AffineWireTree.Solves t9957 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9957

namespace W113Vega13.C00.N9959
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9959
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9959.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x9a3e1f7,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x2e464d1,0x120100111100,[.raw 2 0x37df55f 16 0x138013701350134013202230c012b02]⟩,⟨2,0x380a2fc,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,0x9f22a7,0x1021011000011,[.raw 2 0x1f75ff5 16 0x12b020138013701350134013202230c]⟩,⟨2,0x6b27258,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201380132012e06]⟩,⟨2,0x83e7e24,0x1001010121100,[.raw 2 0x1f7775f 8 0x139020135020104]⟩,⟨2,0x558bdd8,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13402013302]⟩,⟨2,0x81502a,0x110012000111,[.raw 2 0x35f7fd5 15 0x12e02013801360132012c0206020b]⟩,⟨2,0x222e43,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013602]⟩,⟨2,0x13b0998,0x110101020001,[.raw 2 0x35ddffd 8 0x135020139020104]⟩,⟨2,0x49e887,0x110101020011,[.raw 2 0x35ddff5 8 0x135020104013902]⟩,⟨2,0x198c581,0x110101010002,[.raw 2 0x35dddff 12 0x1350201320130012c020608]⟩,⟨2,0x277e709,0x110101011002,[.raw 2 0x35ddd7f 12 0x13502030401320130012b06]⟩,⟨2,0x568aceb,0x110120001110,[.raw 2 0x35dff57 10 0x137020136012e012d06]⟩,⟨2,0x5c9226a,0x110210001110,[.raw 2 0x35f7f57 10 0x1370201360131012e06]⟩,⟨2,0x53e22d7,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9959.length) := [(0x87a28,0,0),(0x10f091,0,1),(0x10f261,0,2),(0x10f4f2,0,3),(0x10f093,0,4),(0x10ef56,0,5),(0x10f4b7,0,6),(0x10eea1,0,7),(0x10f4dc,0,8),(0x10f083,0,9),(0x10f317,0,10),(0x10f27b,0,11),(0x10f3f1,0,12),(0x87a6b,1,1),(0x10f416,1,2),(0x10f151,1,3),(0x10f1bc,1,4),(0x10f235,1,5),(0x10ef60,1,6),(0x10f0dc,1,7),(0x10f28f,1,8),(0x10f4a2,1,9),(0x10ef2c,1,10),(0x6bb63b18,1,11),(0x10f5e2,1,12),(0x475398e,1,25),(0x2a0e77ca,1,53),(0x876bd,2,2),(0x10f019,2,3),(0x10f56e,2,4),(0x10f594,2,5),(0x10f32e,2,6),(0x10f6b9,2,7),(0x10ed3e,2,8),(0x10ee7a,2,9),(0x10f69c,2,10),(0x10f158,2,11),(0x10eaa7,2,12),(0x879a0,3,3),(0x10f817,3,4),(0x10f007,3,5),(0x10ed85,3,6),(0x10f3a4,3,7),(0x10f359,3,8),(0x10f11b,3,9),(0x10ef6f,3,10),(0x10f37b,3,11),(0x10f108,3,12),(0x8799e,4,4),(0x10ef3f,4,5),(0x10f56e,4,6),(0x10f24a,4,7),(0x10f2c2,4,8),(0x10f365,4,9),(0x10edae,4,10),(0x10f1a8,4,11),(0x10f59c,4,12),(0x879e2,5,5),(0x10f33d,5,6),(0x10f4ba,5,7),(0x10efde,5,8),(0x10f23c,5,9),(0x10f31a,5,10),(0x10f0f0,5,11),(0x10f3a8,5,12),(0x872f9,6,6),(0x10f248,6,7),(0x10f4da,6,8),(0x10f3e3,6,9),(0x10ee70,6,10),(0x10f2b2,6,11),(0x10f480,6,12),(0x87bf1,7,7),(0x10ee58,7,8),(0x10f169,7,9),(0x10f0cd,7,10),(0x10ef53,7,11),(0x10f318,7,12),(0x87a41,8,8),(0x10f253,8,9),(0x10f3b6,8,10),(0x10f320,8,11),(0x10ef20,8,12),(0x87aa3,9,9),(0x10f20a,9,10),(0x10f260,9,11),(0x10eff1,9,12),(0x8794f,10,10),(0x10f186,10,11),(0x10f60b,10,12),(0x87ac9,11,11),(0x10f3a5,11,12),(0x18f18fde,11,33),(0x9349d45,11,55),(0x874e3,12,12),(0x65345e,12,48),(0x44bfe8,14,36),(0x96ccf73,24,44),(0x1040813,25,33),(0x14b4b522,25,35),(0x23f46faa,25,44),(0x211bf7c3,25,50),(0xf5698e9,25,52),(0xc912346,25,54),(0x8e01ae9,25,56),(0x1fda7d3a,29,36),(0x69b4d789,32,36),(0x7f12516,32,44),(0x3458bdbd,33,35),(0x89f417b,33,36),(0x205dc4,33,39),(0x3bf0db7,33,46),(0x2c5d3aab,35,35),(0x9013df5e,35,36),(0x42d1bb58,35,44),(0x4cd08479,35,46),(0x70c5f01e,35,48),(0x47b36606,35,52),(0x9e4c257,35,53),(0x1ede0bf5,35,55),(0x615a0cda,35,57),(0x4d7747,36,39),(0x84482aea,36,44),(0x1fe32d6c,36,46),(0x482973a,36,48),(0xe437c027,36,52),(0x40a43764,36,55),(0x14458b0d,36,56),(0x53886b,38,48),(0xa1677e,39,52),(0x1c12574,39,55),(0x5a0ce3a2,43,44),(0x298c777f,43,48),(0x21fb4f0a,44,47),(0x2c401c84,44,52),(0x681a1206,44,53),(0x34bafe09,44,55),(0x392c94c,44,56),(0x6c0da503,44,57),(0x227b6807,45,50),(0x33f35599,45,55),(0xa697adb5,46,52),(0x1229aaee,46,55),(0x25d30899,46,56),(0xb6e75b9,47,48),(0x16ab6261,48,53),(0x5354beb4,48,54),(0x5786ac80,48,55),(0x482ff546,48,57),(0x123fd673,50,54),(0x593eef5a,50,55),(0x4065d29,50,56),(0x144d61c3,52,56),(0x306ef3d8,53,56),(0x2a284896,55,55),(0xe4d6627,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xa7212,![3,39,-12,-2,15,-13,-15,-23,7,24,-28,40,8]),(0x29dff,![1,-6,-17,-15,40,2,-35,29,0,-10,-2,-4,-12]),(0xa9d3f,![32,11,-23,-13,21,2,-40,-16,4,0,-8,24,-20]),(0x32689,![7,15,-11,-28,-40,0,24,-36,7,12,26,11,-7]),(0xd1b1a,![3,-1,-34,18,14,16,24,10,-16,-23,27,-14,-40]),(62028,![5,14,28,-9,-19,24,-17,14,-31,-40,18,22,8]),(0x1a77d0,![3,-3,3,0,-4,1,0,-1,0,-1,2,-3,-2]),(0x29ab76,![3,23,-26,-16,-11,-5,40,-9,-9,1,26,8,-31]),(0xa8635,![40,-8,-21,18,10,-20,-13,-31,24,-15,0,17,-5])]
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
theorem conclusion : AffineWireTree.Solves t9959 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9959

namespace W113Vega13.C00.N9960
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9960
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9960.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x9554c61c87297eb5ded6,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0xb609645f0183835f0ac2,0x120100111100,[.raw 2 0x37df55f 16 0x138013701350134013202230c012b02]⟩,⟨2,0x2060a4d09d966b8ea83a,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201380132012e06]⟩,⟨2,0x10414d532c50a0a58749a,0x1021011000011,[.raw 2 0x1f75ff5 16 0x12b020138013701350134013202230c]⟩,⟨2,0x3efaa020fcb651dcc3ae,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,0x7588b6a7fc2342f9649c,0x110011000211,[.raw 2 0x35f5ff5 10 0x12e0201380134013206]⟩,⟨2,0x95671fc864f470898b3a,0x100102111100,[.raw 2 0x37df55f 10 0x1380132012e06012b02]⟩,⟨2,0x10c769501a2362f6316a2,0x110101000112,[.raw 2 0x35ddfd7 8 0x139020204012d02]⟩,⟨2,0x7d07c7a1d853e9b5931e,0x1001210111000,[.raw 2 0x1f7757f 12 0x1370136012d060139020204]⟩,⟨2,0x3ae22f93570498bb4fdc,0x11211000011,[.raw 2 0x3d75ff5 30 0x3739503850355030372f372c692b0129141f0a1d20180a1401b919013202]⟩,⟨2,0x1010c020169d0bda950c,0x11011002011,[.raw 2 0x3d75ff5 10 0x138012e012c06013202]⟩,⟨2,0xc12ce7cb8c817d31eb08,0x110012000111,[.raw 2 0x35f7fd5 15 0x12e02013801360132012c0206020b]⟩,⟨2,0x6d2866b872b5db4dfa8a,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020139020204]⟩,⟨2,0x1f9c40abb291d8767c56,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013902]⟩,⟨2,0x7eb12acb4ac49405c3e0,0x110201000011,[.raw 2 0x35fdff5 22 0x13902012a01290128012701261421141a461801af11]⟩,⟨2,0x69052f609f8e8a2e9c3c,0x1001010111102,[.raw 2 0x1f7755f 8 0x12d020204013902]⟩,⟨2,0xa4f89f53a5029a7132f0,0x110101010002,[.raw 2 0x35dddff 12 0x1350201320130012c020608]⟩,⟨2,0x1d9ea7c12520de2f3c94,0x120101010001,[.raw 2 0x37dddfd 16 0x13502013801340132012f012c02230c]⟩,⟨2,0xe570cac08d35b61b2e2,0x1011010002011,[.raw 2 0x1d77ff5 10 0x12c0201380132012e06]⟩,⟨2,0x5bc0881e70c4b12a9ca4,0x110210001110,[.raw 2 0x35f7f57 10 0x1370201360131012e06]⟩,⟨2,0x73d50e3c4bc8c5b3e8e2,0x1001010101112,[.raw 2 0x1f77757 12 0x1320130012c020608013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9960.length) := [(0x1d09b044ad94ff4b82e94,1,17),(0xfc3eca6eb0fb34ac2b14,13,17),(0x56e27a9d8512cb2585fc,13,29),(0x50041b06fccc745d991e,13,44),(0x269c292923a8560e2d358,13,50),(0x9489e452fbcdd9ccd8b4,14,14),(0x13ebdc34cda2e2b6bcf24,15,36),(0x7cc16441be127d3c7e5e,15,44),(0x31b011b7e14aac761a820,15,55),(0x8c263f6c6ff02215568,16,24),(0xd4056c72d0ab79b6c98,17,17),(0x2d7e96ad1f1ac4318eac0,17,50),(0x77cb83c19604937cc3a4,17,55),(0x1e54f2466aaae681cfade,17,56),(0xec49d4c7d77008ac008,18,55),(0x102e9278509f1e6963482,20,46),(0x221fa4c990e3763a97336,22,46),(0x19692a90d5955c1f01b34,22,55),(0x6ce6112c01235e8c8ec48,23,35),(0x842abde289d877d7c49e,23,44),(0xef6791b2e91b2ca35710,23,53),(0x10a4dd1b2ee1c8b4168d8,24,24),(0x403ac4de63e58b286c2bc,24,34),(0x11896947fec8bfe61bb0,24,40),(0x4f00a623da622c282a44,24,55),(0xbc2bc1a8e07772326550,24,57),(0x22120aa16e6a89370eb6c,25,29),(0x8bbc03df88a136eff6bbe,25,44),(0xfde13a7fa582a86966e8,25,56),(0x10843b609f817161a023cc,26,35),(0x30542661ee41df8f00054,26,50),(0x229640757860b900a103a,26,55),(0x5df1e421a189717eb19c,27,55),(0xf448ff6b5b1c64d938b4,29,46),(0xc5b543e2b18cf8f17448,29,51),(0x119e3ce3116507cdf80f0,29,57),(0x2abff69d2742bd1a88f94,30,35),(0x1d8fb9126f328dcc07af2,31,44),(0x1da510d788ee437f05ac,31,55),(0x32eed994993d166283b8,32,32),(0xafa96830bd508baa7adc4,32,35),(0x8eef7cf36431557d5ebbc,32,36),(0x1db53c63520dbd10c9032,32,56),(0xac2c119bf975712895f4,33,51),(0x37b03535c686cf77fda02,33,55),(0x5ca2c51361c89f26b4664,33,57),(0x2a50ae8cb2a94c5fdb48,35,40),(0x3e547f257c0c0b9a6f33,38,44),(0x1344e4b66176aa29f4eb,38,48),(0x482f4a38fd773326d3c7,38,55),(0x380087f3166b901c3afc,38,56),(0x7e573840ef7e8a5f8c5e,38,57),(0x143b408995ccee428cb2,39,46),(0x159d826f93f8f11c4b2,39,50),(0x43549d3b19e979c4eba8,39,52),(0x3970627b674b8208afe4,39,54),(0x4e3bfdde18a0e6d09680,40,44),(0x4e43ede2867f57a273e,40,53),(0x12176f1cc73eb330868,41,48),(0x37ae6a36ff3f5f4d5b8f,41,53),(0xf292133583b4bfbca1c,42,48),(0x1d4d9d2fd9c51317a528,42,54),(0x2ef46d4973abc0bdf3ddc,44,44),(0x8a055e2c324afb5999665,47,48),(0x21984d7cef0be499c0f6a,47,52),(0x1a5e9bc8dada76625f8b9,48,53),(0x19d0f97a5df24634f3e2,51,56),(0x25e7437759d57cd95cc86,52,57),(0x1cf051eca82593f695760,53,53),(0xd622aba609cf0d5f3d23,54,54),(0x12595cf1afd81e7a53d1,56,56)]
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
theorem conclusion : AffineWireTree.Solves t9960 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9960

namespace W113Vega13.C00.N9964
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9964
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9964.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x53383,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13402013302]⟩,⟨2,38648,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x43604,0x1021011000011,[.raw 2 0x1f75ff5 19 0x12b0205380532052c0a220620021d02180f0f]⟩,⟨2,0x18e46,0x210010000111,[.raw 2 0x3df7fd5 10 0x1380201330132012b06]⟩,⟨2,77799,0x110020000111,[.raw 2 0x35fffd5 21 0x1380205360533052b022004180217020d0a060f11]⟩,⟨2,46634,0x110010000112,[.raw 2 0x35f7fd7 8 0x138020131020604]⟩,⟨2,81218,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,36904,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9964.length) := [(29305,0,0),(60821,0,1),(60613,0,2),(59670,0,3),(59887,0,4),(59812,0,5),(60239,0,6),(59784,0,7),(59675,0,8),(60234,0,9),(60334,0,10),(59167,0,11),(59697,0,12),(51794,0,44),(29289,1,1),(58935,1,2),(59780,1,3),(60146,1,4),(60046,1,5),(59160,1,6),(60300,1,7),(60018,1,8),(59347,1,9),(59873,1,10),(59634,1,11),(59495,1,12),(29621,2,2),(59830,2,3),(60167,2,4),(59872,2,5),(59200,2,6),(60050,2,7),(60050,2,8),(59534,2,9),(59586,2,10),(59950,2,11),(59745,2,12),(29910,3,3),(59862,3,4),(59900,3,5),(59919,3,6),(59870,3,7),(59823,3,8),(59761,3,9),(60089,3,10),(59575,3,11),(59639,3,12),(57768,3,35),(29897,4,4),(59436,4,5),(59526,4,6),(59471,4,7),(59881,4,8),(60136,4,9),(58915,4,10),(60700,4,11),(60456,4,12),(0xbc52b,4,36),(29876,5,5),(60117,5,6),(59567,5,7),(59678,5,8),(59853,5,9),(59632,5,10),(60158,5,11),(60002,5,12),(30047,6,6),(59946,6,7),(59771,6,8),(59400,6,9),(60206,6,10),(59643,6,11),(59459,6,12),(0xd99cf,6,29),(0x194997,6,35),(0x754cd,6,52),(29737,7,7),(59683,7,8),(60047,7,9),(59283,7,10),(60437,7,11),(60275,7,12),(29933,8,8),(59950,8,9),(59592,8,10),(60055,8,11),(59994,8,12),(29811,9,9),(59909,9,10),(59604,9,11),(59590,9,12),(29395,10,10),(61163,10,11),(60624,10,12),(29096,11,11),(58798,11,12),(29561,12,12),(48992,13,25),(0x59420,13,33),(0x6750f,13,48),(45423,15,54),(0x69725,15,56),(95244,17,25),(0x567c7,18,29),(0x4feb2,18,54),(0x1bfc4,19,54),(0x368a8,20,56),(20117,21,54),(68469,23,54),(48100,24,25),(81343,24,33),(0x56879,24,35),(0x27e96,24,48),(32803,24,49),(0x47302,24,50),(0xa2b27,24,52),(0x2545d,24,56),(91338,25,29),(0x13fa95,25,34),(85475,25,37),(0x63f8e,25,44),(0x2a4a5,25,49),(0x4457d,25,50),(4980,25,52),(0x5d5cd,26,54),(0x847e6,27,54),(22384,28,44),(0x35d40,28,56),(0x437a1,29,31),(0x2ff91,29,43),(38587,29,46),(0x2d958,29,48),(0x5f641,31,54),(0x2a6c3,32,32),(0x68fdc,32,33),(0x152c1f,32,36),(0x9a68b,32,44),(0xe6acb,32,48),(0x84683,32,54),(0x557bd,32,56),(0x7947e,33,35),(2918,33,38),(0x1aa03,33,43),(0x9d7f6,33,52),(0x43eea,33,53),(0x287aa,33,54),(2824,33,55),(0x6a0b1,33,56),(0x3221f7,34,56),(0x106689,35,43),(0xefbe7,35,46),(0x1b62c8,36,44),(0x20f5e,36,50),(0x9143f,43,44),(0xc5ceb,43,48),(0x180ce6,43,52),(0x8c4b1,43,53),(0x127971,44,45),(0x4bdee,44,48),(0xefffe,44,49),(0xa4cef,44,56),(17589,47,48),(0x216a90,47,52),(0x4f885,49,54),(16646,50,50),(0x7ef95,50,54),(91278,52,53),(0x16f28c,52,55),(0x8bbc0,53,53),(0x48614,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1837,![7,13,4,6,-22,-10,8,-18,-6,9,-33,40,27]),(461,![40,-39,-30,3,1,4,-17,7,5,-15,-11,12,-1]),(23308,![0,1,2,-1,4,-1,-4,0,1,1,-2,0,1]),(208,![1,-5,-18,8,-37,14,40,-4,-14,-12,19,-3,-8])]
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
theorem conclusion : AffineWireTree.Solves t9964 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9964

namespace W113Vega13.C00.N9967
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9967
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9967.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x60728,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x3ad0e,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013802]⟩,⟨2,0x1aea3,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13402013302]⟩,⟨2,0x1fe8c,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,2676,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13902013302]⟩,⟨2,0x1d667,0x110010002111,[.raw 2 0x35f7fd5 6 0x13a02013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9967.length) := [(2861,0,0),(6713,0,1),(6909,0,2),(6535,0,3),(6150,0,4),(6406,0,5),(7659,0,6),(6462,0,7),(6473,0,8),(7191,0,9),(6666,0,10),(5843,0,11),(6627,0,12),(2980,1,1),(6150,1,2),(6338,1,3),(6621,1,4),(7004,1,5),(6958,1,6),(6869,1,7),(6357,1,8),(6294,1,9),(7105,1,10),(5800,1,11),(6456,1,12),(3126,2,2),(5622,2,3),(7115,2,4),(6899,2,5),(6296,2,6),(6986,2,7),(6679,2,8),(5711,2,9),(6894,2,10),(6473,2,11),(6584,2,12),(0x1c1e51,2,54),(3485,3,3),(6171,3,4),(7036,3,5),(8608,3,6),(5800,3,7),(5298,3,8),(7963,3,9),(6686,3,10),(5285,3,11),(6894,3,12),(3551,4,4),(6347,4,5),(5959,4,6),(7196,4,7),(7230,4,8),(5957,4,9),(7130,4,10),(6455,4,11),(5991,4,12),(0x1cd75e,4,36),(3096,5,5),(6053,5,6),(6380,5,7),(6795,5,8),(6784,5,9),(6204,5,10),(7078,5,11),(6440,5,12),(2312,6,6),(5771,6,7),(6586,6,8),(6658,6,9),(5503,6,10),(8396,6,11),(6220,6,12),(0x349da7,6,29),(3137,7,7),(6652,7,8),(6629,7,9),(5353,7,10),(7662,7,11),(7548,7,12),(3218,8,8),(6268,8,9),(6129,8,10),(6739,8,11),(7359,8,12),(3217,9,9),(7414,9,10),(5843,9,11),(5582,9,12),(2123,10,10),(8525,10,11),(8058,10,12),(2094,11,11),(5893,11,12),(2525,12,12),(0x1c883,12,48),(0x9705c,13,48),(0x49bcd,13,57),(39894,14,32),(54803,14,48),(0x1dfc0,15,29),(26993,16,29),(0x303d9,17,54),(0x395b7,18,35),(0x498b1,18,54),(0x407f7,21,48),(53515,21,54),(0x25ade,23,29),(40831,24,25),(0x3f7a8,24,48),(0x77715,24,50),(0x34c5f,24,54),(0x4e51b,24,55),(0x29573,24,58),(0x28c77,25,32),(0x1190cd,25,34),(3422,25,40),(0x146fa7,25,44),(35635,25,45),(47781,25,48),(0x2927f,25,54),(0x796d2,25,58),(0x305dc,26,48),(72759,29,30),(0x2abf2,29,33),(17064,29,36),(9633,29,40),(19151,29,41),(0x21032,29,47),(16372,29,50),(0x4ebea,29,55),(0x71457,31,35),(0x1b912,32,35),(0x8d6f0,32,43),(33400,32,46),(82256,32,48),(0x529b8,32,53),(0x6f2fb,32,54),(0x53c57,32,55),(0xed71f,32,58),(0xaedbf,33,35),(0x48d0c,33,55),(0x310c23,35,36),(0x1cc3f2,35,46),(0x109a51,35,57),(0xbed3d,36,53),(0xf8345,36,54),(0x1b7333,36,58),(12684,39,48),(67216,40,57),(4901,42,54),(0x1933ad,43,57),(0xa7bf2,44,46),(0xd1529,44,57),(0x73f46,46,47),(0x34349,46,53),(0x13106c,47,48),(0x2e1516,47,57),(64786,48,53),(0x603a6,48,55),(0x7d384,49,54),(72888,50,50),(0x16ad06,50,58),(0x867cf,52,54),(0x340da1,52,58),(0x627a9,54,55),(0x35380,55,57),(0xd8280,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(168,![4,-7,25,12,-1,-16,-40,19,6,20,-6,30,-35]),(94163,![2,-3,-2,-1,0,2,1,2,0,-2,4,-4,-2]),(261,![19,-27,-22,-9,-3,18,10,20,2,-25,40,-37,-21]),(1496,![1,4,-14,40,-6,3,13,-13,-18,26,3,-14,-10]),(515,![40,-11,-35,1,13,17,-16,-6,-27,-11,-19,24,18]),(59299,![1,1,0,3,-1,-1,-4,1,2,-2,1,2,-3]),(4500,![13,9,3,33,-11,-12,-40,7,19,-19,10,20,-31]),(1841,![15,4,2,4,8,-5,-32,-22,-2,8,-40,40,24]),(927,![18,-5,-22,28,-40,3,26,-20,-19,16,-6,-3,3])]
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
theorem conclusion : AffineWireTree.Solves t9967 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9967

namespace W113Vega13.C00.N9971
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9971
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9971.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x307437505b09c2db2678,0x1000100111200,[.raw 2 0x1fdf57f 21 0x13d02053305300a2e052c0220021d0218040e0f11]⟩,⟨2,0xc13020572ec429cedf6c,0x2000100111100,[.raw 2 0x3fdf55f 10 0x13d0201370133012b06]⟩,⟨2,0x181229955aaef713c330,0x1000200111100,[.raw 2 0x1fff55f 26 0x13d024b3619331930322e192c04280127281d3c1b0a0d01e115]⟩,⟨2,0x4a0a5b4dcacfad9a44ae,0x1000100211100,[.raw 2 0x1fdfd5f 31 0x13d0201e13603c23003c22e01291028122706d22301a01d6e1c640d078415]⟩,⟨2,0x253d2d9973ef1f2f124,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013802]⟩,⟨2,0x2e3158f5b501d35ca0ac,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13702013302]⟩,⟨2,0xf4692c2e6c110035daa,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13902013302]⟩,⟨2,0x537f6f47164bd5f9bb2a,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13402013302]⟩,⟨2,0x18baa8af70bfce49cb34,0x111211000011,[.raw 2 0x3575ff5 26 0x4b3619331930322e192c04280127281d3c1b0a0d01e115013d02]⟩,⟨2,0x10064e67d143fce10ea0,0x2111011000011,[.raw 2 0x3575ff5 10 0x1370133012b06013d02]⟩,⟨2,0x1053451d7fc02a0a5cf0,0x110012001111,[.raw 2 0x35f7f55 10 0x1390133012e06013a02]⟩,⟨2,0x311dcfbb8cae5a64802e,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x3f3c2475ec8681c83e12,0x1021010001011,[.raw 2 0x1f77f75 19 0x12c020a3a05370530052e0620021d020f0f0f]⟩,⟨2,0x1619df202b04af2d8bc0,0x110211000110,[.raw 2 0x35f5fd7 6 0x12f02013102]⟩,⟨2,0xb64078f8608c064e4ac,0x1011010200011,[.raw 2 0x1d77ff5 12 0x12b022204013d0133012e06]⟩,⟨2,0x318f2d41e78efd33a6a,0x1001200111001,[.raw 2 0x1f7f57d 6 0x13102012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9971.length) := [(0x19e63fbcf73e670bbdfc,4,40),(0x1c273c319511df924992,4,41),(0x35ca342b31d47b676e58,13,13),(0x6658b78db8aa9f43ac2c,13,33),(0x2e9d5e46820d3dfebb620,13,35),(0x9174d3920292b1189c66,13,44),(0x3fadacf5833e8b7c1b0e,13,57),(0x47d0fb1ceff05f5e2bb0,14,14),(0x31773ab144c5bae55fac,14,53),(0x20a68a3aff805414b9e0,15,33),(0x7a2479e0cb5225a27074,15,57),(0x190895c3f32a5a00a986,17,51),(0x8aea98d7fc995eb8512a,18,51),(0x8aea98d7fc995eb8512a,18,59),(0xe470582260c60d883cb4,20,48),(0x12fac393091d336c7c716,22,46),(0x8552061e3710bccdffbe,22,57),(0x153374afe8d517d51898,24,29),(0x177ea5116a80b581704e,24,49),(0x9e767eca49ff7eb8350a,24,60),(0x20a68a3aff805414b9e0,25,29),(0x7a2479e0cb5225a27074,25,44),(0x4b4875308895d1326968,26,29),(0x2b7fee2b3c835ffcad62,26,44),(0x12c34f813c548ccd4ac72,26,54),(0x767beb323c979128c560,26,57),(0x29e366efa7830fa7840e,27,48),(0x7c5f96219fbf1c2395ec,29,29),(0x22e36962b8e7c9039b70,29,30),(0x5570be45e0a99788fe28,29,31),(0x16211dff955058e1a8c,29,40),(0x74e154376dc14858c3c,29,41),(0x10b5a34471325ddb20280,29,60),(0x57e4ba0afc67e656efcc,30,32),(0x69478fb250aa99183332,31,46),(0x5f48d6263bcc78a182c,32,33),(0xfc5f76d4a49a60b18a,32,40),(0xfd55ecb74849f7227d4,32,41),(0xd4cfed86454b545615f0,33,35),(0xb99e63af2d5d02e10,33,41),(0x12f312e9933b26d4049fe,33,54),(0xef9de45fcc84a4b3cbfe,33,60),(0xead0c56250a07788b5c,35,38),(0x22e99dbb188ce8e4aac3,38,44),(0x8c5582b3c97b2d8eebf,38,48),(0xb15d94ccc040e616055,38,51),(0x254656b1d3539af1cd65,38,54),(0x280252341743fb4a3bff,39,46),(0x686f0a91a470ce760cd,39,48),(0x1037dba1bfe57f2a5d2f,39,53),(0x74fe2e7f7f2770a7da4,39,59),(0x125b9b2c4be4693c7543,39,61),(0x4bb4bcc83c304851704,40,45),(0x11e5910b2dcaac1ae275,40,46),(0x262c979ca7fb31d5ac9,40,48),(0x1c55ee017333b5a5371,40,59),(0x272663d51f01a2a4fff3,41,45),(0x5f0f7a7e247d9485a82,41,46),(0x1d2130c4026b05e48af4,41,48),(0x1ff77a63be9810e42ac6,41,54),(0x23c4f3f7bf2eb08b642,41,57),(0x3f3acacf8f603fa2a4c,41,59),(0x163c01dd532845b6f7f,41,61),(0x12313d936721298202dd,42,46),(0x43c99da315fd8acbfac,42,48),(0x690c4a0f990a3f572fe,42,59),(0x1baee49a9410e31cd5be0,60,60)]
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
theorem conclusion : AffineWireTree.Solves t9971 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9971

namespace W113Vega13.C00.N9972
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9972
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9972.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x462dc,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,91452,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13902013302]⟩,⟨2,57124,0x211011000011,[.raw 2 0x3d75ff5 6 0x13d02013202]⟩,⟨2,42331,0x2010010001111,[.raw 2 0x3df7f55 10 0x13902013a0137013306]⟩,⟨2,0x2d7a9,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202013d02]⟩,⟨2,0x3db1c,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013802]⟩,⟨2,42607,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,40054,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9972.length) := [(1836,0,0),(1078,0,1),(1004,0,2),(953,0,3),(2921,0,4),(2382,0,5),(196,0,6),(1870,0,7),(2281,0,8),(772,0,9),(1972,0,10),(2405,0,11),(2247,0,12),(1657,1,1),(1854,1,2),(1855,1,3),(599,1,4),(1102,1,5),(3322,1,6),(1440,1,7),(1911,1,8),(2066,1,9),(1962,1,10),(2173,1,11),(1477,1,12),(1458,2,2),(2490,2,3),(1222,2,4),(2271,2,5),(2436,2,6),(1539,2,7),(1143,2,8),(2358,2,9),(1405,2,10),(1530,2,11),(1873,2,12),(1863,3,3),(2206,3,4),(1465,3,5),(2098,3,6),(216,3,7),(2153,3,8),(2493,3,9),(2023,3,10),(988,3,11),(2226,3,12),(0xd1b4e,3,29),(1844,4,4),(1993,4,5),(183,4,6),(1500,4,7),(2707,4,8),(1426,4,9),(2327,4,10),(1448,4,11),(2364,4,12),(0x89c7c,4,50),(0x254cce,4,55),(0x1b6582,4,60),(1457,5,5),(1153,5,6),(2021,5,7),(1321,5,8),(1581,5,9),(1309,5,10),(2004,5,11),(2155,5,12),(1946,6,6),(2086,6,7),(1318,6,8),(2711,6,9),(1658,6,10),(1921,6,11),(1224,6,12),(0x269b0c,6,29),(2355,7,7),(1320,7,8),(1913,7,9),(1829,7,10),(2066,7,11),(1183,7,12),(0x319902,7,57),(1345,8,8),(1629,8,9),(2365,8,10),(1792,8,11),(2012,8,12),(1296,9,9),(1827,9,10),(1408,9,11),(1662,9,12),(1135,10,10),(1727,10,11),(1795,10,12),(1170,11,11),(1838,11,12),(0xae9c4,11,48),(1113,12,12),(51400,13,48),(16883,14,48),(0x2d4eb,15,48),(0x8ad3d,17,54),(0x25a7e,17,59),(97670,18,59),(0x6c6eb,24,29),(77905,24,32),(0xc069e,24,48),(0x2fd92,24,54),(0x4fc39,25,29),(0x17ab41,25,35),(0x7920b,25,44),(0xec607,25,57),(0x3d979,25,58),(29175,25,60),(76615,27,32),(27425,27,57),(0x2cd89,29,32),(0x2d688,29,33),(0x8b15c,29,43),(0x36d18,29,45),(0x88959,29,46),(0xa81d1,29,48),(0x8cd25,29,51),(0x89ffe,29,60),(0x74db4,30,57),(437,31,48),(9087,32,40),(0x6f10e,32,44),(0x5441e,32,46),(91725,32,47),(0x38afa,32,51),(0xc22f2,32,54),(0x6a493,32,58),(0x50a7a,32,60),(0x1c7ee1,33,35),(0xa6bfb,33,55),(0x1d4df3,35,58),(0x46527,35,59),(0x1b4130,35,60),(52827,39,46),(13445,39,57),(3703,39,59),(10134,40,48),(1571,41,57),(0x26acd,44,48),(0x113940,44,57),(0x15808f,45,54),(0x85401,46,55),(0xe7f95,46,58),(0xf9b70,46,59),(0x1c8d91,46,60),(0x1405ea,47,48),(0x55c6f,47,57),(0x153672,48,54),(0xa6c3a,48,55),(0x11fc48,48,61),(0x3df49,49,54),(0xde3dd,50,54),(0x11a500,50,59),(0xc519a,52,54),(0x139ab2,54,58),(0xcc357,54,60),(54314,55,59),(0x146ee0,57,60),(0x6836b,57,61),(0x40a15,58,59),(0x1bd6d,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(524,![10,2,8,-11,-37,9,40,-40,3,-8,-6,-26,18]),(763,![40,-12,-7,-13,13,22,-33,-24,3,-26,-7,14,16]),(15809,![1,-1,-4,2,0,2,1,1,-3,1,2,-2,0]),(609,![26,-32,-22,-20,38,4,-39,40,11,-11,11,-1,-1]),(0x21390,![0,1,2,-1,0,0,-3,-1,0,-1,-2,4,2]),(818,![1,11,0,-39,-31,9,17,40,-19,-5,-10,18,-12]),(3881,![12,39,-40,-13,-1,-39,10,-10,34,-15,24,17,-7])]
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
theorem conclusion : AffineWireTree.Solves t9972 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9972

namespace W113Vega13.C00.N9974
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9974
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9974.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x7741abc47d6e1b6d79229e,0x2000100111100,[.raw 2 0x3fdf55f 13 0x13d02013c012e012c01250209]⟩,⟨2,0xc34478f104a4ded6114ce,0x1000200111100,[.raw 2 0x1fff55f 26 0x13d024b3619331930322e192c04280127281d3c1b0a0d01e115]⟩,⟨2,0x526338ac1e85f160a6c60c,0x1000100111200,[.raw 2 0x1fdf57f 21 0x13d02053305300a2e052c0220021d0218040e0f11]⟩,⟨2,0xf935ce97e628aab7ee8fc,0x1011010000211,[.raw 2 0x1d77ff5 10 0x13402013d0133012e06]⟩,⟨2,0x136e415b11f534254c59f4,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013d0133012e06]⟩,⟨2,0x13235bcb356599af3bf768,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13402013302]⟩,⟨2,0x1758a18dcda4d672f416b8,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13702013302]⟩,⟨2,0x11ae8284b215478ab574c,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,0x9294f0fa53ce769c473cc,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013802]⟩,⟨2,0x44e9873bff8b961ad228,0x110011000112,[.raw 2 0x35f5fd7 6 0x12e02013102]⟩,⟨2,0x1ed94509ac9f7ba1f9f48e,0x1011010200011,[.raw 2 0x1d77ff5 12 0x12b022204013d0133012e06]⟩,⟨2,0x3da1ec17ef4392e37ba714,0x1101001010021,[.raw 2 0x177ddfd 27 0x13c020a391936053419300a2f0f2c052b1220061d0418020f2317]⟩,⟨2,0x1d37fce932acbd7d2c5d44,0x1021010001011,[.raw 2 0x1f77f75 19 0x12c020a3a05370530052e0620021d020f0f0f]⟩,⟨2,0x2f26a957bcfc4d6a6cd46,0x2010010001111,[.raw 2 0x3df7f55 10 0x13902013a0137013306]⟩,⟨2,0x23b6318a7ff0dd2b685808,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x7eaf31c30725a06d3e7bc,0x100101111200,[.raw 2 0x37dd57f 10 0x13d0133012e06013402]⟩,⟨2,0x51390669770bb8eb1669a,0x110012001111,[.raw 2 0x35f7f55 10 0x1390133012e06013a02]⟩,⟨2,0x1b011c847f798aeed7669c,0x110211000110,[.raw 2 0x35f5fd7 6 0x12f02013102]⟩,⟨2,0x7b8e4d9e0ef467956e96a,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9974.length) := [(0x207a255299a480a79205a4,4,40),(0x5c2496ee89c67f8c64ac0,13,13),(0x1b7762dcb81b5165d2095cc,13,35),(0x588407c5dc0729995346c,13,44),(0x786ae6921bfd2994d661ee,13,45),(0x13b690a9610be7abec857a,13,55),(0x7bae095fd4b74539fbd5cc,13,57),(0xaf67a7802a43e9c3063bb4,13,60),(0x878c0ef344a2b36696f6d8,15,57),(0x38ceeb6f3ddfe4218fd6,15,61),(0x1ada66e1b757a166253b50,16,57),(0x3d06f667f60ff27c605df8,17,61),(0x29b9a82e452caa4d31cbd0,18,32),(0x4ecb52494986625071284c,18,59),(0x2202d37d22a42e292c211a,19,59),(0x336f3dad6e80afdd08c60e,20,48),(0xaacb432cf9cd9837e84964,21,44),(0x46ac14798d3e8d8a4c7ba6,22,57),(0x23ab7a6843928d9b4cc088,23,29),(0xdbe6a090ae9818850b152,23,48),(0x7a0fa367ac673e38765b0,24,28),(0x129d4ee3175692e7e22a4c,24,29),(0x186e7c69444ba2c5f0ae4,24,42),(0x8a4ee9fb1bb26537775884,24,49),(0x235d0509642a8f156ae98,25,25),(0xb0d1192ef4d4cb6b168f8,25,35),(0x13a7f94c06a76ec9cffaf8,25,44),(0x17513b0c56d0a5ae06c18,25,45),(0xdf738f47a27616c724128,25,60),(0x7946a3d90c31dfd91610,26,44),(0xafd7c10ff48896f0776598,26,54),(0x54db9de0868c6773724a6,26,55),(0x2178c027454b592871709e,26,57),(0x6555e00142caf09c9c54f0,27,44),(0x62f041a35357f475de362,28,54),(0x886852a73106696773134,29,29),(0x2beed2151be14fb4e15f84,29,31),(0x30c2b7a0febe918be2504c,29,32),(0x13a240d3e074647f2b9e,29,40),(0xe674f0636a03f822f00da,29,41),(0x54e6ba78ee114136b6e514,30,32),(0x66acb47fad8482aee9dcc,30,54),(0xc21b1526efa9505029b14,31,31),(0xfc42243c5a1ce53826f64,31,32),(0x1d250d4dab397db724ae8a,31,44),(0x22578ffdc0c7b0446ff462,31,47),(0xbd994dc4bdc5c4c9f8d4,32,39),(0x386f4899ab2bfdeeba030,32,40),(0xa5052067ff200eb0f6d90,32,41),(0x8873b92be3669fc328ff30,33,34),(0x6b037ea09197b9b9f75cc2,33,48),(0x47cdf4107c070982c3f1d0,33,54),(0xdf5faf3884778b5ec5703,38,48),(0x140bc80870383576d456ea,38,54),(0x3587f783dfef0eb9fb8ae,38,58),(0x14594951fcf5642e5a0cc,38,61),(0x1958fb68d9693ac43182bb,39,46),(0x47e4e97beb0293ab0751c,39,47),(0x4606f130239bbc95bcebf,39,48),(0x30dc0fe03fa3710788164,39,51),(0xb81e048269ff2455c3268,39,53),(0x254ec4e08ae76f7cd79c,39,58),(0x55b86e51ad0394f0f16c7,40,45),(0xb82f0885390931300fc26,40,46),(0x111941850f3426546a1f77,41,45),(0xbc8af3e594f4f55ce6440,41,48),(0x12da0c6d17f850cfcd3516,41,54),(0xb91c1e2475add40b9ae96,41,57),(0xc9c760802e71210464b45,41,61),(0x10912d5976f46d5b16b717,42,46),(0x1fd71430e88b00a8f4be30,42,48),(0x6a8e1527e1246f81f5d4e0,51,58),(0x47d20988ee66e87120e20b,60,60)]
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
theorem conclusion : AffineWireTree.Solves t9974 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9974

namespace W113Vega13.C00.N9975
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9975
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9975.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x1c715,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13702013802]⟩,⟨2,46597,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13402013302]⟩,⟨2,0x47ca4,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x3454a,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013802]⟩,⟨2,0x264bd,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202013d02]⟩,⟨2,39562,0x211011000011,[.raw 2 0x3d75ff5 6 0x13d02013202]⟩,⟨2,71368,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,60714,0x10110101120,[.raw 2 0x3dd775f 27 0xa391936053419300a2f0f2c052b1220061d0418020f2317013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9975.length) := [(4264,0,0),(8551,0,1),(8566,0,2),(8495,0,3),(8526,0,4),(8480,0,5),(8542,0,6),(8501,0,7),(8525,0,8),(8510,0,9),(8543,0,10),(8556,0,11),(8469,0,12),(4314,1,1),(8546,1,2),(8517,1,3),(8470,1,4),(8470,1,5),(8478,1,6),(8572,1,7),(8483,1,8),(8547,1,9),(8487,1,10),(8484,1,11),(8534,1,12),(4211,2,2),(8493,2,3),(8477,2,4),(8534,2,5),(8503,2,6),(8567,2,7),(8516,2,8),(8598,2,9),(8487,2,10),(8498,2,11),(8608,2,12),(4276,3,3),(8536,3,4),(8551,3,5),(8502,3,6),(8542,3,7),(8543,3,8),(8503,3,9),(8518,3,10),(8487,3,11),(8555,3,12),(4275,4,4),(8564,4,5),(8549,4,6),(8499,4,7),(8538,4,8),(8515,4,9),(8522,4,10),(8535,4,11),(8552,4,12),(0x370aae,4,34),(0x238878,4,36),(0x3652ac,4,44),(4280,5,5),(8526,5,6),(8502,5,7),(8559,5,8),(8502,5,9),(8524,5,10),(8515,5,11),(8517,5,12),(4269,6,6),(8518,6,7),(8529,6,8),(8557,6,9),(8533,6,10),(8544,6,11),(8531,6,12),(4247,7,7),(8517,7,8),(8530,7,9),(8522,7,10),(8499,7,11),(8480,7,12),(4261,8,8),(8530,8,9),(8532,8,10),(8505,8,11),(8522,8,12),(4241,9,9),(8536,9,10),(8531,9,11),(8454,9,12),(4272,10,10),(8581,10,11),(8533,10,12),(49413,10,57),(4289,11,11),(8518,11,12),(4248,12,12),(0x5e289,13,48),(53263,14,48),(8442,15,32),(0x5ad59,15,48),(33519,15,54),(0xb3be1,15,57),(69002,17,54),(0x2c192,20,54),(98227,21,54),(24862,22,54),(0x5d434,23,29),(40393,24,29),(0x5109c,24,48),(0x2b67e,24,54),(0x510ec,24,57),(75005,25,29),(23060,25,32),(0x93156,25,35),(0x28a1f,25,44),(0x4b0c4,25,58),(32324,26,48),(0x2026a,27,48),(68241,29,29),(0x3066c,29,31),(0x19799,29,32),(0x21c44,29,43),(0x2b38a,29,46),(0x37407,29,47),(0x67efe,29,58),(0xb4dd7,29,61),(91401,30,32),(0x84ed4,30,48),(95352,31,32),(0x3db3a,31,48),(0x3b94d,31,54),(0x2cd9b,31,59),(0x21a91,32,33),(0x3ef0a,32,36),(5687,32,40),(24696,32,41),(0x2a8c3,32,46),(0x47783,32,47),(0xaebe9,32,57),(0x5039e,33,35),(0x4574b,33,44),(0x254ed,33,54),(0x7796f,33,55),(0x4a9e1,33,59),(0x1333d8,35,36),(0xfb919,35,58),(75385,36,55),(0x19b440,36,57),(7979,38,48),(10664,40,54),(11811,42,54),(0x1d3b00,43,57),(0x1bdb60,44,46),(0x815d7,45,57),(0x9df03,46,47),(0xeefe5,46,52),(0x6469c,46,55),(6564,47,47),(18230,47,55),(0x8edde,48,52),(0x19161,48,53),(53509,48,59),(0x148fe0,49,54),(0x1b872,49,59),(0x87faf,50,59),(0x7681d,50,60),(0xb2035,54,57),(0x15fb61,57,58),(0x2f7162,57,61),(82169,58,60),(0x7327f,59,60),(0x1f47c,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1bcdd,![0,1,1,1,-3,0,1,-4,0,1,-2,1,1]),(0x56469,![0,0,1,-1,1,0,-4,0,1,-1,-1,3,1]),(0x21a53,![4,-2,-2,2,1,1,-1,0,0,-1,-1,0,-1])]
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
theorem conclusion : AffineWireTree.Solves t9975 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9975

namespace W113Vega13.C00.N9976
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9976
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9976.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x6cc37,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x4befa,0x1001010201110,[.raw 2 0x1f77f57 33 0x135026e3b143a50375f310a304624018c2328224a202a1d1e190215021301cd1b]⟩,⟨2,82870,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013802]⟩,⟨2,70362,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,62240,0x2110010001111,[.raw 2 0x35f7f55 8 0x137020304013a02]⟩,⟨2,27998,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9976.length) := [(7652,0,0),(14735,0,1),(14957,0,2),(14799,0,3),(14902,0,4),(14887,0,5),(14813,0,6),(15278,0,7),(14853,0,8),(14731,0,9),(14678,0,10),(15544,0,11),(15031,0,12),(7854,1,1),(14934,1,2),(15800,1,3),(16029,1,4),(15204,1,5),(14302,1,6),(14041,1,7),(15268,1,8),(15402,1,9),(14641,1,10),(13909,1,11),(15190,1,12),(7481,2,2),(14927,2,3),(14847,2,4),(14946,2,5),(15017,2,6),(15002,2,7),(14980,2,8),(14953,2,9),(15001,2,10),(15025,2,11),(14940,2,12),(0x251c37,2,54),(7877,3,3),(15957,3,4),(15182,3,5),(14281,3,6),(14084,3,7),(15271,3,8),(15411,3,9),(14620,3,10),(14010,3,11),(15178,3,12),(0x38f8cc,4,4),(15265,4,5),(13911,4,6),(13838,4,7),(15309,4,8),(15569,4,9),(14324,4,10),(13790,4,11),(15317,4,12),(13245,4,33),(0x147fa4,4,48),(0xb07e3,4,50),(0x3c358,4,59),(7523,5,5),(14837,5,6),(14643,5,7),(15028,5,8),(15109,5,9),(14932,5,10),(14534,5,11),(14973,5,12),(7963,6,6),(15582,6,7),(14695,6,8),(14699,6,9),(15588,6,10),(15278,6,11),(14695,6,12),(7984,7,7),(14647,7,8),(14371,7,9),(15251,7,10),(16273,7,11),(14680,7,12),(7550,8,8),(15139,8,9),(14856,8,10),(14690,8,11),(15072,8,12),(7646,9,9),(14936,9,10),(14182,9,11),(15034,9,12),(7721,10,10),(14954,10,11),(14812,10,12),(0x2c1615,10,59),(8532,11,11),(14798,11,12),(0x6b509,11,48),(7495,12,12),(71081,13,48),(0x2a06c,13,57),(96987,14,25),(0x3b984,14,29),(0x39c36,15,48),(0x2df7b,19,48),(30983,20,59),(0x1ec73,22,59),(0x32b8f,23,59),(60175,24,29),(0x63331,24,48),(0x3ce96,24,50),(0xaaf05,24,54),(0xae2e4,24,55),(4899,24,59),(0x3b574,25,29),(0x47c81,25,32),(11133,25,39),(0x140729,25,44),(0x7c02e,25,48),(0x25ed4,25,52),(0x20eff,25,55),(0xd2dbe,25,58),(8632,28,59),(0x20be9,29,31),(13823,29,38),(0x3adc3,29,43),(82598,29,44),(0x23973,29,46),(0x7d8cc,29,47),(0x5827c,29,53),(0x41867,29,57),(0x790f1,29,59),(66221,30,59),(29616,31,48),(7733,31,59),(0x2a65d,32,33),(0x45cd4,32,45),(0x83346,32,46),(0x5b2c0,32,54),(0x1b1c6,32,57),(0x4fe86,32,59),(0x6fcd3,33,55),(0x8f17c,33,58),(0x2e05a,34,59),(0x18e55a,35,43),(0x13e724,35,44),(0x28718b,35,46),(0xe6df2,35,47),(0x136097,35,57),(0x28ab08,36,44),(0xa705a,36,45),(46617,38,57),(0x3e29a,43,57),(28399,44,46),(0x1f2ef6,44,57),(0x25461,45,54),(0x2a4a6,45,55),(0xac970,46,47),(0xf5ea3,46,48),(0x16d6d4,46,52),(0x1de5a,46,54),(0x2f079b,46,57),(0x108606,46,58),(0x6b38d,47,48),(0x181d2f,47,57),(0x9f339,48,50),(60462,48,55),(0x14e8a0,50,55),(0x7248e,51,55),(0xa13be,52,54),(0x99094,54,55),(20493,54,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(47374,![4,0,0,1,-3,1,4,-4,0,-2,-4,-1,2]),(2446,![24,1,-1,6,19,-6,-35,4,5,-10,-29,40,7]),(0x3b481,![3,-4,-1,1,2,1,0,0,-1,0,2,-2,-1]),(763,![8,-30,2,-29,-39,-9,23,34,-11,-18,11,40,-8])]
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
theorem conclusion : AffineWireTree.Solves t9976 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9976

namespace W113Vega13.C00.N9979
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9979
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9979.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x37cd0052d9e904f1a4a97d8,0x1001010121000,[.raw 2 0x1f7777f 19 0x13b0205370a2402210220041d021914020f0f]⟩,⟨2,0x3b1997ac757c1ce81af0bc,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13402013302]⟩,⟨2,0x10448521a6d8b6fff0c2168,0x1200100111100,[.raw 2 0x1fdf55f 10 0x132020139012e012c06]⟩,⟨2,0x127e651cef36d1c865b8b64,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,0x3500dc038b84348354b8b8,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x3b99b5bef3abb4d4cebe0c,0x110010002111,[.raw 2 0x35f7fd5 6 0x13a02013802]⟩,⟨2,0x9e0944d96d3c0dd865be8,0x1012010001011,[.raw 2 0x1df7f75 8 0x12c020139020204]⟩,⟨2,0x235a92af03a91bd2bbe528,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13702013802]⟩,⟨2,0x8735839e7e13250cc7bbf8,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13702013302]⟩,⟨2,0xeb3272c6b61ba1bdb6e1f0,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013802]⟩,⟨2,0x5e89c62e370a3015332c04,0x1002101111000,[.raw 2 0x1fdd57f 10 0x13802013a0139013406]⟩,⟨2,0x12778713cdcd11096ad1a34,0x1021010001011,[.raw 2 0x1f77f75 17 0x12c020a3905370a340a24082002190f0d]⟩,⟨2,0xa6b03f8876d869eaa695a0,0x1011020000111,[.raw 2 0x1d7ffd5 23 0x13402193b0f3905360f2e142402210220041f02121413]⟩,⟨2,0xa216b919eb1b6f7ede7450,0x1000120111100,[.raw 2 0x1fdf55f 14 0x13b02240202060139012e012c06]⟩,⟨2,0x15c88a7889543a39315dd8c,0x1010200111,[.raw 2 0x3f77fd5 21 0x13002053b05370536052b0620021d02120a0c0a11]⟩,⟨2,0x4f07d55e78e73e69f8c9b0,0x1110101211000,[.raw 2 0x15ddd7f 21 0x53b05370536052b0620021d02120a0c0a11013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9979.length) := [(0xf331eb2de828b9d6df679c,15,44),(0x577d2214d77983ea362480,15,54),(0xcff166344111a04cf1cca8,17,29),(0x26e85f33d62513e92d4f070,17,50),(0x9d5c2da8fc4565de91a2fc,17,54),(0xc124415179ae4fc86f710c,18,57),(0x3a42df7a8611ceee74d448,19,29),(0xf1206134dea8f09295ee8,19,33),(0x27247b3fd754130175be904,19,50),(0x1cf8392caf33e270b263ed0,20,32),(0xcaf1f52fefce07ddbe43b4,20,48),(0x5f9402511b108c571572b8,20,55),(0x8c06016fedfdaad5f3648,21,33),(0xef9162de68f07bc4d810d8,21,43),(0x2241238c6d8aeeb1f39624,21,54),(0xa2d95a79fe88c75d600f30,22,25),(0x5c090f0b69b74f26f09b0a8,22,36),(0xbc639a9f326328e95877a0,23,32),(0x834dbeb7994ffde7da0780,23,54),(0x3d49ef241ce573ee0a2b878,24,35),(0xc0be39b82bf01bff41634,24,39),(0x1cc3c44f79a1730a5613d0c,24,48),(0x4a5fca5f7797958e2f45fc,24,53),(0x7aa45eee627236e693ee1f0,24,54),(0x2fc8d858012d9787ae7f10,24,58),(0x35f62aedf0ae5e594c120,25,25),(0x723fe10de20a7b373ca328,25,33),(0x324bae513b30727dbc5df58,25,35),(0x36cf6fd6756b3b847477180,25,44),(0x1c7db36105ca9fcc34d5b0,25,49),(0x4f165735ff863b5f6316244,25,56),(0x125d19f6e6138ea4dce3a40,26,29),(0x2852be170ac7b48635b3e60,26,52),(0x398400004be92f22453e8a8,26,54),(0x3abf0377b5e5c0c896d15c6,26,55),(0x273b72c1beff938b746a610,26,59),(0x849a8b39351723c2db665c,27,48),(0x1c8ec3c4e95c9a81c6264c4,27,57),(0x8b5464904fd5037716b6370,28,36),(0xde5cbb2c53c81fb31dd0b4,28,48),(0x1c9be3fd7dbed4e1f68b0c0,29,29),(0xaf85a51b0ca47520d2bd9c,29,48),(0x37dfa9e3206f460686b3ea0,29,49),(0xdf273e523570e93ad40420,30,48),(0x8b8cd2bc9011560da949d8,31,54),(0x1f12c584c5143226d02cf10,32,32),(0x18f9280ffa7434d04532ef8,32,33),(0x20b3740e99ad728f8b2378,32,41),(0x8b4aa7df156fefa51b3538,32,54),(0x1a1db617b930b9c699f69d8,33,34),(0x489eb70df6683016db9ba00,33,35),(0xb94707df2a7d1eaa12c32c,33,50),(0x47c380008222c77188ee790,33,54),(0x28b1d5f3f9677ab8738bf50,33,55),(0x1729cc188289a74d663fdc,36,39),(0x95b25434f122aa287ffdb8,36,40),(0x5366c765d0cef9d82b7d88,38,59),(0x3617b5c241d09faeaaba74,39,46),(0xd215fdf28ee6630c900c0,39,47),(0x34120e4544b9f91acee22a,39,52),(0x1876160418595ff8c6168d,39,55),(0x3b12fa30f5d25b90ca38fc,40,44),(0x4f5bb30103038b1ca2be4,40,48),(0x50db10957e48ad561df8b6,40,58),(0xe63c71d7927ec2af381568,40,59),(0xa73aea9f15964a4318f06,41,44),(0x91d080c4cb5772fe623604,41,48),(0xe69e703250e5eb2a28360,41,49),(0x11e37a24452a47e8693f6,41,59),(0x10cb9b6b603e27278dfb4c,42,44),(0x695b5620c9c0e27768842,42,54),(0x3913f8e8f144b98697beb6,42,59),(0x50dff8dd219d6a6418b5dea,44,46),(0x48a5f5d1c9d3270ff0652f0,48,48),(0x3fbb8a5f1fb33b794cead04,50,50),(0x50edc926b98ae257c560fd7,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9979 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9979

namespace W113Vega13.C00.N9980
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9980
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9980.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2020eb0097c,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13402013302]⟩,⟨2,0x1a76e4186f8b6,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0xa0a41a6b58be,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,0x66d9300a6d22,0x110021000111,[.raw 2 0x35fdfd5 21 0x12e020a390536052d0a2c0a2402200618020d1411]⟩,⟨2,0xcf7597e57258,0x1200100111100,[.raw 2 0x1fdf55f 10 0x132020139012e012c06]⟩,⟨2,0x8174c516c42,0x1001210111000,[.raw 2 0x1f7757f 21 0xa390536052d0a2c0a2402200618020d1411013b02]⟩,⟨2,0x4501aa1e1b14,0x211011000011,[.raw 2 0x3d75ff5 10 0x139012e012c06013202]⟩,⟨2,0xc6f93f69cda,0x110010002111,[.raw 2 0x35f7fd5 6 0x13a02013802]⟩,⟨2,0xf0300a75cef2,0x110101000112,[.raw 2 0x35ddfd7 6 0x13b02012d02]⟩,⟨2,0x17af8747cd036,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9980.length) := [(0x127e6d6fba07bc,4,35),(0x716eb48b0f670,4,49),(0x301584d98fa9a,4,54),(0xb0fbfa950c84,13,29),(0x10f72649312e6,13,44),(0x13ad7477bbb14,13,54),(0x787bbe5472b30,24,34),(0x3fff634cdd510,24,44),(0x2f519d5f2ec2,24,48),(0x17a377164b4cc,24,54),(0xc3895e80e746,24,55),(0x568489eb30552,24,57),(0x3ae67a3306ce2,24,59),(0x5847b0ca293c,25,29),(0x19d7520197294,25,32),(0xb1b7e984d1f9c,25,35),(0xa28e3f213abec,25,44),(0x13a3af68495ce,25,49),(0x275c55e345990,25,50),(0x142a5b0429ca,25,54),(0x19d18e65fa562,25,56),(0xfe6e39e3ca64,25,57),(0x1cd6822bea650,25,59),(0x20e054c747c4,29,32),(0xcc4b0344ac24,29,33),(0x1e945452c42a8,29,36),(0x42ccde1e7ab32,29,46),(0x133d78c61f4d4,29,50),(0x1d881020d688c,29,56),(0x15cefddc00a64,29,57),(0x1a3f7f5fc8ffe,29,59),(0x2b4bbd8f0c228,32,32),(0x194545d728764,32,34),(0x7b1788cac6dc8,32,36),(0x5f163f15a197c,32,43),(0x8d9b35ce934ae,32,44),(0x1b520f544227c,32,45),(0x75ca9f857430,32,46),(0x2b133b55a4082,32,54),(0x77635d21c6d0,32,55),(0xc1bc72b6f6c0,33,35),(0x18e309f29649a,33,53),(0x18c6f95c047ba,33,55),(0x1daaa1b55142c,33,57),(0x5e8996326849c,34,58),(0xd31c43cf0fa2,35,45),(0xd36b706a38e86,36,44),(0x987af2a67f5ba,36,48),(0x3db27bc7b1cbe,36,52),(0x65bf16f4ceb8c,36,54),(0x335130b416c6,38,48),(0x157c6a9f84e9,39,58),(0x264e4b6c1a14,40,58),(0x4613e9d77c6da,43,43),(0xda47309bcd58,43,44),(0x28d914523274f,43,52),(0x151e3f7bbc249,43,54),(0x2c765b4360b03,44,44),(0x77ef0d8b3c348,44,45),(0x9d81dc90d42a6,44,58),(0x8265968e3d92,45,45),(0x53c70b6b9fe57,45,54),(0x314f173791905,45,57),(0x158c49c9057a3,46,48),(0x21601ab3dc3da,46,52),(0x9e057f9500bf,46,54),(0x11db2db5ad5e6,47,48),(0x10894bb9397d5,47,52),(0x3a297c2f84dcd,47,59),(0x285ab8c90cacb,48,55),(0x3ef6531a33e62,48,57),(0xd6b23a9a2c5d4,50,50),(0x173966f54572,50,53),(0x621d70c4e3c9c,50,58),(0x264b0b0cd1384,52,52),(0x226c018e09597,52,54),(0x2f22ac9a212d0,52,59),(0x4ba0b202bc0c5,53,53),(0x631ed4397de3,53,59),(0x23dae1310d0dc,57,57),(0x4fbbbd280186f,57,58),(0x3c00ea3ecb105,58,58)]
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
theorem conclusion : AffineWireTree.Solves t9980 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9980

namespace W113Vega13.C00.N9982
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9982
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9982.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x8f2aa6b28cc51ca,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x71c98bcd00babec,0x110021000111,[.raw 2 0x35fdfd5 21 0x12e020a390536052d0a2c0a2402200618020d1411]⟩,⟨2,0x11f36b1a6ffa98c,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,0x83524f06edd13ec,0x1200100111100,[.raw 2 0x1fdf55f 10 0x132020139012e012c06]⟩,⟨2,0xb9625514278204,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13702013302]⟩,⟨2,0x15d006cabfc378,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13702013802]⟩,⟨2,0x1ba333ed6f8884,0x210011000111,[.raw 2 0x3df5fd5 10 0x12e0201390132012c06]⟩,⟨2,0xedd235eec58b0ea,0x1001010200110,[.raw 2 0x1f77fd7 23 0x13b02052e052d052c14240a230420021d021c02120f13]⟩,⟨2,0xe065197c443948,0x1021010001011,[.raw 2 0x1f77f75 19 0x12c020a3a05370530052e0620021d020f0f0f]⟩,⟨2,0x8de1d2b0c893c4,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013a02]⟩,⟨2,0x120bc0ffc1b9360,0x2110010001111,[.raw 2 0x35f7f55 8 0x137020304013a02]⟩,⟨2,0x4ae54618487bcfe,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9982.length) := [(0x248c903fe7b430,13,26),(0xe93b928191fcc8c,13,33),(0x70b577f56a5cd66,13,44),(0xb5f1f6ef7a7c3c2,13,48),(0x642d5acabc9a2fe,13,55),(0x158acafa23b216ae,13,59),(0x3abd339638b7404,14,33),(0x1f1941301db4cac,15,24),(0xc31364d9878ee8,15,45),(0xd8dd6f324c4408,15,48),(0x15702f3572a164c,15,55),(0x2bf23631d193638,17,33),(0x29491a34fdc7dd0,17,54),(0x4a14012dd6c62ce,18,58),(0x2e11f60493cc4fc,22,36),(0x2bb3ad9374efaf8,23,32),(0xe4dac418d9bc26c,24,29),(0x2ea8d28490c2028,24,32),(0x2c3c2074c72a8464,24,34),(0xd309ecc96928ddc,24,44),(0x1019355f9094555e,24,45),(0x5fd456346602fce,24,48),(0x2142fc16ba2ab440,24,54),(0x37fb092d662fa34,25,32),(0x319776c3061c4c,25,33),(0x1bbd182e78314bd2,25,44),(0x8478498e51b42a0,25,52),(0xdf754d04799e4ce,25,55),(0x2358bf5041edc822,25,58),(0xeabdb66c86a3e38,26,55),(0xea75976bb49f8d6,28,46),(0x2e1a773a0393fe8,29,29),(0x5458e9ea9523850,29,31),(0xf1f4dd69fd6a938,29,44),(0x1668095c9dfea91c,29,45),(0x7ebc96ac7ac5ce4,29,46),(0x115c0c81a02dfab4,29,57),(0xe02bb4df3ab8fbc,32,32),(0x3d3978d6a480662c,32,36),(0x30514059c7b794,32,40),(0x222b2c6322244d12,32,43),(0x4e79be9e4db8da4,32,44),(0x1d8bf1dccbf77626,32,45),(0x12f8f369e41fd25c,32,52),(0x25549b18d582e1c,33,35),(0x231c4125a95bdc,33,43),(0x76df4fa85c30f3e,33,53),(0x20158209de29c364,33,54),(0xf2141ae26728422,33,59),(0x1d9e1932effd4e9e,35,58),(0x4215f48d397d72c,36,40),(0x4db5f405800a85d4,36,48),(0x770c28f32018fbc2,36,52),(0x1ee20ae59180ad1,38,44),(0x9a270dda1c6c88,38,46),(0x174839c91221fb,38,48),(0x11af99b94b0e528,39,46),(0xb5afa4ac24eb03,40,44),(0x9e8ecada94efb2,40,45),(0x60b1e696e22442,40,46),(0xe5bd98f9f4e94e,40,55),(0x660e74898ee485,41,44),(0x26f7bf375a4709,41,55),(0x26ceb163114b7,42,46),(0x20d763c0c2fb54d,43,43),(0x2ceda64f9b20d77a,43,44),(0x88653dde8112364,44,47),(0x399eb03d6938943b,45,45),(0x1a15bf22884f1205,47,48),(0x3e1f00a2abdd6e1c,50,50),(0xcc4143d5f2eb6df,50,59),(0x1c6f538c8e5fc14e,52,54),(0x635c56fa5295732,53,54),(0x4906202f5c882485,53,59),(0x1b102988d6a20cb6,54,59),(0x8f85fea11960c60,55,55),(0x93de18ed435edce,56,58),(0x10c560b9d247cad0,57,57),(0x1d98b0cf1977598,58,58),(0x66588edf03d1e63,59,59)]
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
theorem conclusion : AffineWireTree.Solves t9982 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9982

namespace W113Vega13.C00.N9983
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9983
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9983.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x7dca8a6bf22,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x9e3f315ee24,0x110021000111,[.raw 2 0x35fdfd5 27 0x12e02053b0f390f360a2d0a2c052b0220021d0c18020f020d2817]⟩,⟨2,0xe663a333de,0x1021010000111,[.raw 2 0x1f77fd5 23 0x134020f3b0f390f360a2c052b0a230a221020040d2813]⟩,⟨2,0x768abfa6032,0x1001010100112,[.raw 2 0x1f777d7 8 0x130020c04013b02]⟩,⟨2,0x88099b966d8,0x1001010102110,[.raw 2 0x1f777d7 6 0x13502013b02]⟩,⟨2,0x37473da188e,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,0x75a2249df62,0x1200100111100,[.raw 2 0x1fdf55f 10 0x132020139012e012c06]⟩,⟨2,0x20fc944dade,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013a02]⟩,⟨2,0x46330619b2,0x110101012001,[.raw 2 0x35dddfd 6 0x13b02013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9983.length) := [(0x3a5aee4c91bc,4,24),(0x6a27b04dc3a,13,29),(0x44e807e2fac,13,44),(0x2d28b5b5fe4,13,46),(0x12b7d0d0b02,14,29),(0x133b9981900,15,24),(0x856fc63258a,16,55),(0x1f5f6841a1e,17,55),(0x3fbf4d2a62e,18,55),(0x1dcad9cd2c08,21,35),(0x8e09edf8fe,22,55),(0x66c3f336a38,23,35),(0xf89cabb0842,23,54),(0x3032c82eb74,24,24),(0xcd28a768b52,24,29),(0x8d1291a9580,24,32),(0x32412d805e08,24,34),(0x2da1898d4b56,24,44),(0x23b0c2a04a24,24,48),(0x1dd65fd0086a,24,54),(0xe5c776c7d8e,24,55),(0x263caa16e44,25,25),(0x91a9c88da4,25,29),(0x34a195d8fe8,25,43),(0x2033b00f76d0,25,44),(0x74faa425e4,25,54),(0xd4fd191e4e2,25,58),(0x7be065e856e,25,59),(0x2a9a6bd9116c,26,55),(0x80707ec7212,26,58),(0x319a0075352,29,29),(0x1d438174310,29,31),(0x5820454338c,29,33),(0x9c4c615acf4,29,44),(0xb361dbe3706,29,46),(0x108d54f9beaf,29,53),(0xb22920cd76b,29,54),(0x546af28b9a0,31,55),(0x835fee6c010,32,32),(0x44c8ae268c64,32,36),(0x2e4110db47c6,32,43),(0x1a5aaeedc4fc,32,45),(0x99e496e24d6,32,46),(0x11a4f7fa4206,32,52),(0x890245a2a64,32,54),(0x469948d4d14,32,55),(0x5503dbac5ec,32,59),(0x1abb75d13652,33,46),(0x14d6c8f32326,33,53),(0x11777516951a,33,54),(0x49b3b5c9182,33,55),(0x17e5ea4e4ea8,33,57),(0x677a020329e,34,48),(0x21649bb0919c,35,36),(0x182533fddaf2,35,52),(0xa4bf13d43ec,35,58),(0xae431d4dc10,36,45),(0x14a781acf61,37,48),(0x1a969257bfc,40,48),(0x81c044580c,41,48),(0x745e4a2869,42,48),(0x92ec4bc259,42,55),(0x649a5707265e,43,52),(0x2c9fb86b43db,44,46),(0x6d0cb8b17abf,44,59),(0x36bc8f406b59,45,59),(0x12f1cc8a0ca7,46,47),(0x6aaed910c5a,46,52),(0xec01da1a4a,48,48),(0x5ba4e94bb29,48,52),(0xbf199c90a86,48,54),(0x20fbec33c8a0,48,57),(0x283ea0ea428,49,54),(0xdbd015c8093,49,58),(0x28db8d4361ba,50,50),(0x10b1990da21d,50,55),(0x124b6d1cfece,50,58),(0x6d0cb8b17abf,52,54),(0x6f353b99c5c0,53,53),(0x9138f7d7fc,54,58),(0x1ebe7ff9b6f2,54,59),(0x18ea36571014,56,58),(0xfde195b8563,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9983 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9983

namespace W113Vega13.C00.N9986
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9986
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9986.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x18da8,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,95861,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,0x5d7ac,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201370132012e06]⟩,⟨2,36927,0x110012000111,[.raw 2 0x35f7fd5 10 0x12e0201370132012b06]⟩,⟨2,23908,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1370134013206012e02]⟩,⟨2,0x2b08a,0x110010002111,[.raw 2 0x35f7fd5 10 0x1390201370132012b06]⟩,⟨2,91121,0x110121001110,[.raw 2 0x35ddf57 8 0x12f020304013802]⟩,⟨2,91225,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x13802012f020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9986.length) := [(11528,0,0),(23142,0,1),(23212,0,2),(23356,0,3),(23033,0,4),(23114,0,5),(23681,0,6),(23414,0,7),(23352,0,8),(23323,0,9),(23373,0,10),(22944,0,11),(23186,0,12),(11565,1,1),(23218,1,2),(23336,1,3),(23099,1,4),(23160,1,5),(23619,1,6),(23346,1,7),(23346,1,8),(23287,1,9),(23421,1,10),(23050,1,11),(23154,1,12),(11609,2,2),(23190,2,3),(23348,2,4),(23348,2,5),(23344,2,6),(23289,2,7),(23194,2,8),(23087,2,9),(23543,2,10),(23061,2,11),(23119,2,12),(11519,3,3),(23528,3,4),(23544,3,5),(22926,3,6),(23209,3,7),(23096,3,8),(23039,3,9),(23463,3,10),(23267,3,11),(23263,3,12),(11295,4,4),(22759,4,5),(23998,4,6),(23414,4,7),(23489,4,8),(23819,4,9),(22920,4,10),(23159,4,11),(23286,4,12),(0x198367,4,44),(11412,5,5),(23804,5,6),(23361,5,7),(23495,5,8),(23652,5,9),(22941,5,10),(23273,5,11),(23263,5,12),(10924,6,6),(22836,6,7),(22958,6,8),(22895,6,9),(22962,6,10),(23985,6,11),(23550,6,12),(11559,7,7),(23213,7,8),(23230,7,9),(23017,7,10),(23607,7,11),(23392,7,12),(11575,8,8),(23039,8,9),(23418,8,10),(23247,8,11),(23257,8,12),(11368,9,9),(23757,9,10),(22962,9,11),(23132,9,12),(11172,10,10),(24059,10,11),(23587,10,12),(11151,11,11),(22893,11,12),(0xc00c9,11,52),(11555,12,12),(0x21adac,12,54),(0x29e4e,13,48),(0x5b2ea,13,52),(0x1d343,14,50),(0x4e9c5,14,52),(0x2149b,14,54),(46091,17,29),(85192,23,29),(56823,24,29),(0xa5031,24,35),(7315,24,48),(0x4257e,25,29),(0x2fd0a,25,35),(0xcb9af,25,44),(6494,27,29),(0x3448f,29,31),(0x2895c,29,32),(38990,29,33),(77328,29,36),(0x1129e0,29,46),(24644,29,48),(0xcdf9d,29,50),(0x38cd0,29,51),(0xa6a4b,31,52),(0xbf15f,32,36),(0x7dc27,32,46),(0x2bae8,32,48),(0x59f06,32,54),(0x41fd3,32,55),(94890,32,56),(0x62762,32,57),(0x7295c,33,34),(15306,33,37),(8173,33,39),(9104,33,42),(0x427ab,33,47),(0x4414f,33,56),(20776,33,57),(0x3c6e9a,34,55),(0x674159,35,46),(59117,35,56),(0x195bef,36,47),(0x3128c,36,52),(0x10060f,36,54),(0x6c67f,36,55),(0x23d2b7,36,56),(0x4b8e8b,36,57),(0xae612,37,54),(28602,39,57),(874,40,52),(266,40,54),(2937,42,54),(5235,42,57),(0x8dc5e,43,54),(0x4f1a2,44,46),(0xec1b5,44,47),(25188,44,48),(0x48091,44,55),(0xa0852,44,56),(0x1a2b4a,44,57),(0x8b1b5,46,52),(0x994b4,46,54),(0x13ec14,47,48),(0x14cca1,47,52),(0x1f880,47,54),(0xae91d,48,50),(0x115a73,48,53),(0x3cb25,48,55),(0x1811ca,49,57),(0x42e5c,50,50),(0x140b49,50,53),(0x2957d,50,57),(0x12b8eb,52,54),(0x3384f7,52,56),(0x67969,52,57),(0x10e6d0,54,56),(0x5cd2f,55,56),(0xeee3b,56,56),(0xd8630,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1452,![2,3,12,13,-24,-22,4,-6,11,29,-40,30,12]),(2809,![13,10,2,-10,21,15,-40,-13,-8,-8,-10,24,9])]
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
theorem conclusion : AffineWireTree.Solves t9986 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9986

namespace W113Vega13.C00.N9988
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9988
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9988.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x32260,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x1d469,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201370132012e06]⟩,⟨2,0x1fff1,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,51721,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13402013302]⟩,⟨2,36262,0x2110010001111,[.raw 2 0x35f7f55 10 0x132012e012c06013902]⟩,⟨2,0x1d24f,0x110012000111,[.raw 2 0x35f7fd5 15 0x12e02013901370132012c0206020b]⟩,⟨2,80001,0x1001102111000,[.raw 2 0x1f5f57f 15 0x13901370132012c0206020b012e02]⟩,⟨2,0x3e906,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x13802012f020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9988.length) := [(1948,0,0),(3755,0,1),(3868,0,2),(4036,0,3),(4052,0,4),(4062,0,5),(3658,0,6),(3830,0,7),(3948,0,8),(4005,0,9),(3911,0,10),(3808,0,11),(3820,0,12),(1529,1,1),(3226,1,2),(4754,1,3),(4935,1,4),(4375,1,5),(3589,1,6),(2915,1,7),(3987,1,8),(4981,1,9),(3440,1,10),(3165,1,11),(4253,1,12),(1654,2,2),(4585,2,3),(4856,2,4),(4324,2,5),(3466,2,6),(3044,2,7),(3989,2,8),(4814,2,9),(3564,2,10),(3283,2,11),(4020,2,12),(1483,3,3),(2770,3,4),(3476,3,5),(4152,3,6),(4954,3,7),(3739,3,8),(2835,3,9),(4350,3,10),(4559,3,11),(3572,3,12),(1255,4,4),(3417,4,5),(4024,4,6),(5324,4,7),(3770,4,8),(2496,4,9),(4539,4,10),(4868,4,11),(3320,4,12),(0x139d95,4,34),(0x519f26,4,35),(0xaa75b,4,36),(0x46337,4,48),(1838,5,5),(3712,5,6),(4513,5,7),(3873,5,8),(3177,5,9),(4257,5,10),(4366,5,11),(3356,5,12),(2467,6,6),(3238,6,7),(3829,6,8),(4454,6,9),(3383,6,10),(3558,6,11),(4930,6,12),(0x71683,6,29),(1325,7,7),(4032,7,8),(5205,7,9),(3407,7,10),(3008,7,11),(4023,7,12),(1960,8,8),(3815,8,9),(4041,8,10),(4004,8,11),(3782,8,12),(1169,9,9),(4525,9,10),(4874,9,11),(3488,9,12),(1883,10,10),(3593,10,11),(3769,10,12),(0x7b57e,10,44),(1609,11,11),(4130,11,12),(0x6a6f9,11,33),(2204,12,12),(0x30cee,13,29),(0x25e95,13,36),(0x1ca11,13,48),(0xab2ff,13,52),(0x53aae,14,58),(2035,18,33),(0x4d27d,18,58),(0x1cbf3,23,29),(0x20c25,24,34),(0x2fafb,24,35),(0x11804a,24,36),(0xad226,24,44),(0x4df50,24,48),(88325,24,49),(0xc0f3c,24,50),(0x92d42,25,44),(48988,29,32),(0x1bd1c,29,33),(0xbdb27,29,36),(1251,29,38),(0x3f7cc,29,45),(5014,29,46),(0xd2ac5,29,50),(0x47831,29,54),(0x6378a,29,55),(0x6f3ef,31,44),(0xc9e6a,32,44),(0x13ec19,32,46),(0x8844f,32,54),(46428,32,55),(13283,32,56),(0x43834,33,34),(3072,33,42),(0x47c14,33,44),(36105,33,48),(0xecc0e,35,47),(0x12f5bc,35,54),(0x2e036f,35,55),(0xd08a3,35,58),(0x9ddd2,36,44),(0x3df0a1,36,46),(0xb1705,36,47),(0x6e2be,36,54),(0x301a49,36,55),(0x6b04b,36,56),(27314,42,46),(25993,42,54),(547,42,58),(0x13ead0,43,44),(0x347be7,44,46),(0x73251,44,48),(0x2ab1d7,44,54),(0x109633,44,55),(0x10ffb7,44,56),(0xac5d9,46,48),(0x220e9,46,52),(0x2ea816,46,57),(0x25d6df,47,48),(0x3ea57,48,55),(0x8f85a,48,58),(0x48fad,49,58),(0x68810,50,50),(0x22eb05,50,54),(0x6070b,52,54),(0x22827,52,55),(0x116bc1,54,57),(0x2723e5,55,57),(0xd17f0,56,56),(0x406f7,56,57),(0x24624,56,58),(0x8616d,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(31798,![1,0,0,2,-2,-1,-1,0,0,2,-4,4,-1]),(1373,![9,2,3,22,-15,-10,-7,4,4,21,-35,40,-7]),(933,![7,-1,5,2,10,13,-40,8,5,-3,13,3,-32]),(62224,![4,0,-2,-3,4,1,-2,1,-2,-2,-3,2,4]),(585,![4,29,25,-29,-38,-17,12,36,-3,-40,16,26,-11])]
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
theorem conclusion : AffineWireTree.Solves t9988 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9988

namespace W113Vega13.C00.N9989
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9989
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9989.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xa3efcd146035bfe,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,0x28e50fc00cdfe4,0x1001200111100,[.raw 2 0x1f7f55f 21 0x13701340132061e3a1e361e2e01290a1f0c1d550d]⟩,⟨2,0x8a8886861d94b08,0x11011000211,[.raw 2 0x3d75ff5 10 0x1370134012e06013202]⟩,⟨2,0x1971b30404220dba,0x1001010201110,[.raw 2 0x1f77f57 27 0x13502193a0f380a340a3128243c2302210e200a1d04130a0c3217]⟩,⟨2,0x786653af4813c0e,0x110012000111,[.raw 2 0x35f7fd5 15 0x12e02013901370132012c0206020b]⟩,⟨2,0x11d010b36c0c68b8,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201370132012e06]⟩,⟨2,0x486a4e6fbda5770,0x2110010001111,[.raw 2 0x35f7f55 10 0x132012e012c06013902]⟩,⟨2,0xade56e4a1935dd6,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x13802012f020304]⟩,⟨2,0xaed88470fb9e52,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013902]⟩,⟨2,0x58df5b6efae401e,0x110121001110,[.raw 2 0x35ddf57 8 0x12f020304013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9989.length) := [(0x1e99bdcca5d3a58,4,48),(0x10d12def8de9f374,13,29),(0x1349167d5fb910e6,13,46),(0x9a1a56bcbba4e60,13,48),(0x1aa50002eadf5104,13,50),(0x20daac77a3d68f7c,13,52),(0x16f2e3230d45125e,13,54),(0x42a5832f03f1028,15,33),(0x1dcb6b8c3563bdaa,15,44),(0xad5c8fed82570f8,15,46),(0xf06a68edb87defa,15,52),(0xf2b547e85c703cc,17,29),(0x3596c0d9f591fe4,17,54),(0x369134c9b4440aa,17,58),(0x85c6e2a9b3997b4,20,36),(0x23d1e4fed7b3224c,20,46),(0x9f3fb866efa1f8e,21,46),(0x8faa116e06d4d4,23,44),(0x145e0ea97140abe4,24,29),(0x28b70dc7e2272ef4,24,34),(0x3ce6a8d7616160c0,24,35),(0x156e0221860b1e4,24,36),(0x24c4739b6f1a4d4,24,44),(0x1a2b995a54e6f1a8,24,50),(0x3a9a8d0dd7e04e20,24,52),(0x35d31dd624b0829c,24,54),(0xd51c1914e8b8bca,24,56),(0x1a7ddb3b26df5136,24,58),(0x588696d90f68798,25,25),(0x61ec785724cf0e4,25,29),(0x11e382b4be344802,25,43),(0x174388667bc946d0,25,44),(0x2c6297b4e39b4cc2,25,52),(0xa1daa93d3452048,26,54),(0x12a39a9100fc5274,28,58),(0x15d7aa85faca344,29,29),(0x1728c48c8f63a75c,29,47),(0x19009130ffe61a9c,29,48),(0x105b6f1129eec554,29,50),(0x369683f2d54d8fa,29,56),(0xfec66b26f939930,31,52),(0x498db20468454de,31,58),(0x1b09a53b673e529c,32,32),(0x6d75dfe04011c89c,32,36),(0x2f8e9c0655f693ce,32,44),(0x352f99ec5a568476,32,46),(0xa8b554457d928e,32,52),(0x1873f6a6b4f67cae,32,55),(0x63f8f7becef8bfb0,32,56),(0xdc903f32c7ee3d0,33,35),(0x206063d036998ad2,33,44),(0x619d41ae7867f7c,33,50),(0x10cd1957313f3d5e,33,52),(0x7fffef92d5d373e,33,54),(0x123858ee1f81b842,33,56),(0x267e8fd06054c616,33,58),(0x33df586a00d67e02,35,47),(0x5bb7d7ebf080c6,36,38),(0xb77032187e6252,38,44),(0x15a0d68a001db75,38,46),(0xc901e69614dbc7,38,54),(0x27894acf55fb601,39,54),(0x37065933a5491e1a,43,43),(0x4898d097b005d03,43,46),(0x50896289459f87a,44,50),(0x7e2151d31892b6ac,44,56),(0x5774a1f68852cfe1,44,58),(0x4fc7a0f0b93a01e9,46,52),(0xd487e9463ca8205,46,57),(0x5db8c05bd00dd628,47,48),(0x69074c7f33186b58,47,50),(0x123d48741a550e2b,47,52),(0x75d01903ae38656,49,58),(0x4e15952cda3ad847,50,50),(0x7bf6d65b5bcfda82,52,54),(0x6baae13692e0455,53,54),(0x11896806212d43ec,54,57),(0x70665e43508e846,55,56),(0x5077c686d963f2e7,55,57),(0xdb65ebb80281a32,55,58),(0x8c165018c631619b,56,56),(0x377fb6a750972b14,58,58)]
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
theorem conclusion : AffineWireTree.Solves t9989 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9989

namespace W113Vega13.C00.N9990
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9990
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9990.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xd9b00c0,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,0xfa2a18e,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x12ad110,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201370132012e06]⟩,⟨2,0x2d1ecbb,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13402013302]⟩,⟨2,0x2c37d23,0x1011010000211,[.raw 2 0x1d77ff5 10 0x1340201370132012e06]⟩,⟨2,0x4caac73,0x110012000111,[.raw 2 0x35f7fd5 10 0x12e0201370132012b06]⟩,⟨2,0x54e763,0x110011000211,[.raw 2 0x35f5ff5 10 0x12e0201370134013206]⟩,⟨2,0xbfe90b,0x1110010002111,[.raw 2 0x15f7fd5 10 0x132012e012c06013702]⟩,⟨2,0x80bfbb0,0x1001010112001,[.raw 2 0x1f775fd 6 0x12d02013802]⟩,⟨2,0x9b17432,0x110101002110,[.raw 2 0x35ddfd7 6 0x13802012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9990.length) := [(0x941b6,0,0),(0x127fef,0,1),(0x1280a7,0,2),(0x12872f,0,3),(0x128015,0,4),(0x128589,0,5),(0x127eef,0,6),(0x128892,0,7),(0x12862d,0,8),(0x128099,0,9),(0x12844b,0,10),(0x1280ac,0,11),(0x127e15,0,12),(0x29c37cf3,0,54),(0x94463,1,1),(0x128822,1,2),(0x12808c,1,3),(0x128384,1,4),(0x128080,1,5),(0x128616,1,6),(0x127d73,1,7),(0x1281da,1,8),(0x1281fc,1,9),(0x12816e,1,10),(0x12879b,1,11),(0x128698,1,12),(0x943da,2,2),(0x127c78,2,3),(0x128567,2,4),(0x128191,2,5),(0x1286cc,2,6),(0x127c41,2,7),(0x127eea,2,8),(0x128956,2,9),(0x127b72,2,10),(0x128609,2,11),(0x128bd2,2,12),(0x940df,3,3),(0x128767,3,4),(0x128051,3,5),(0x128844,3,6),(0x128195,3,7),(0x127ffc,3,8),(0x1283c0,3,9),(0x1289a4,3,10),(0x1282a1,3,11),(0x12820c,3,12),(0x93f44,4,4),(0x1283ed,4,5),(0x127e02,4,6),(0x1286d2,4,7),(0x1287db,4,8),(0x127ebd,4,9),(0x128266,4,10),(0x12839d,4,11),(0x1280a9,4,12),(0x40348382,4,34),(0x2c6a48e,4,42),(0x32ef442,4,44),(0x10d1376,4,49),(0x7aa12b91,4,56),(0x94445,5,5),(0x1280a5,5,6),(0x12862e,5,7),(0x128021,5,8),(0x128552,5,9),(0x127f9c,5,10),(0x127fea,5,11),(0x128239,5,12),(0x9416b,6,6),(0x128264,6,7),(0x128807,6,8),(0x127edc,6,9),(0x12856a,6,10),(0x12839f,6,11),(0x12810b,6,12),(0x178d9efb,6,29),(0x94314,7,7),(0x127fa4,7,8),(0x12861b,7,9),(0x1283e5,7,10),(0x127fb1,7,11),(0x12810f,7,12),(0x93f71,8,8),(0x12875d,8,9),(0x128583,8,10),(0x12832a,8,11),(0x12858b,8,12),(0x94020,9,9),(0x128085,9,10),(0x1280e7,9,11),(0x12829a,9,12),(0x94675,10,10),(0x128255,10,11),(0x127b74,10,12),(0x9446f,11,11),(0x1285b4,11,12),(0xf0c446f,11,33),(0x944d7,12,12),(0x19cb82d7,13,36),(0x66a9f25,13,44),(0x412ff55,13,48),(0xc4fac3,13,56),(0x8ed8234,14,33),(0x5591ca9,14,48),(0x1e3330e,14,54),(0x7d8b213,14,55),(0x12877e2,24,29),(0x5fbfc51e,24,34),(0xc10d2a1,24,44),(0xbc70e2b,24,49),(0x91fd01e,24,50),(0xbcc5383,25,29),(0x8c4d640,25,34),(0x1f7aceaa,25,35),(0x20593065,25,44),(0x6e94613,25,56),(0xe7ce231,29,32),(0x70d5784,29,33),(0xa4dae6b,29,43),(0x19b75163,29,45),(0xc606a53,29,46),(0x5e7adba,29,50),(0x8e0dfe3,29,54),(0x4359f17,29,56),(0x144e08b,32,36),(0x2aa69497,32,44),(0x4b2f4815,32,46),(0x1b186370,32,54),(0x42c72bbf,33,34),(0x36296c3,33,35),(0x213695,33,42),(0x2f63f2c,34,55),(0x1096fec0,35,36),(0x13c26c22,35,46),(0x1295823c,35,48),(0x13397011,35,54),(0x1ceae59,36,38),(0x46f5bfdc,36,44),(0xdfb84a8,36,51),(0x6c2359d5,36,55),(0x1484458e,36,56),(0x217ad5f5,37,48),(0xe3ad60,38,48),(0x69c3f,42,54),(0x4cf78fad,43,44),(0x16e5623a,43,48),(0x48858582,44,45),(0x15431616,44,46),(0x2a508032,44,52),(0xe31ed4c6,46,52),(0x511de4e7,46,54),(0x14c453e3,46,55),(0x7e30ede,46,56),(0x1232b4f1,48,52),(0x1c394025,48,54),(0x4d8b2449,50,54),(0x500bc9,50,55),(0x434bcb44,52,54),(0x24b46c6f,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(30957,![22,-40,2,3,0,-12,-31,32,22,12,5,17,-20]),(0x8e70b16,![3,-1,1,0,1,-2,-4,1,2,0,-3,4,1]),(0x367a0,![26,-26,-27,14,13,13,-36,27,2,-16,27,3,-40]),(0x1265cb,![6,-7,-12,-7,-9,-1,33,8,-7,-12,27,-40,7]),(0x18dca5,![17,-29,0,-17,9,17,-18,11,-9,40,-28,-30,20]),(0x15f82a,![28,-26,7,1,19,7,-40,15,1,-13,9,7,0]),(0x41c7182,![2,1,-3,-4,0,2,2,1,0,-3,3,-4,0]),(0x2baca,![4,-13,-21,29,5,-39,12,-7,18,-3,40,1,0]),(0x4225d,![13,-9,-25,3,13,-2,-3,-4,-16,40,-11,-13,17]),(0x63040,![17,-24,-40,14,-8,14,14,23,-2,1,28,-39,-30]),(0x70df9,![25,-28,-11,3,19,16,-40,30,-5,-6,-24,10,25]),(0x9513e,![24,-8,-19,-40,36,-4,34,-22,-37,30,2,-1,21])]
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
theorem conclusion : AffineWireTree.Solves t9990 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9990

namespace W113Vega13.C00.N9993
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9993
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9993.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,72628,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,70166,0x211011000011,[.raw 2 0x3d75ff5 10 0x1380133012b06013202]⟩,⟨2,0x36cfa,0x1021011000011,[.raw 2 0x1f75ff5 19 0x12b0205380532052c0a220620021d02180f0f]⟩,⟨2,71017,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1320201380133012b06]⟩,⟨2,61011,0x120100111100,[.raw 2 0x37df55f 19 0x5380532052c0a220620021d02180f0f012b02]⟩,⟨2,60404,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13402013302]⟩,⟨2,0x2960e,0x210010000111,[.raw 2 0x3df7fd5 10 0x1380201330132012b06]⟩,⟨2,35702,0x110101010201,[.raw 2 0x35dddfd 8 0x136022404013502]⟩,⟨2,0x2cd3f,0x1001010101210,[.raw 2 0x1f77777 8 0x135020136022404]⟩,⟨2,49659,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,1806,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9993.length) := [(12748,0,0),(28008,0,1),(27861,0,2),(27612,0,3),(29800,0,4),(28144,0,5),(28020,0,6),(28123,0,7),(29127,0,8),(29021,0,9),(26263,0,10),(27169,0,11),(28817,0,12),(13235,1,1),(27517,1,2),(27942,1,3),(27590,1,4),(29716,1,5),(28892,1,6),(26635,1,7),(28161,1,8),(28117,1,9),(26449,1,10),(27293,1,11),(28633,1,12),(14020,2,2),(28923,2,3),(27469,2,4),(27579,2,5),(27814,2,6),(26929,2,7),(27805,2,8),(27857,2,9),(28313,2,10),(28439,2,11),(27795,2,12),(13207,3,3),(27608,3,4),(28516,3,5),(27005,3,6),(29356,3,7),(27244,3,8),(27242,3,9),(27570,3,10),(27684,3,11),(26518,3,12),(0x3404c,3,29),(0x7371e,3,34),(0x48dae2,3,35),(0xed9af,3,50),(13173,4,4),(27987,4,5),(28254,4,6),(27887,4,7),(27006,4,8),(26951,4,9),(28875,4,10),(27695,4,11),(27025,4,12),(12343,5,5),(26787,5,6),(28823,5,7),(27460,5,8),(27512,5,9),(30418,5,10),(28720,5,11),(27299,5,12),(13591,6,6),(29258,6,7),(27463,6,8),(27457,6,9),(28569,6,10),(27833,6,11),(27366,6,12),(0x1dad51,6,29),(13130,7,7),(27879,7,8),(27928,7,9),(27841,7,10),(27311,7,11),(28574,7,12),(13712,8,8),(27454,8,9),(28085,8,10),(28306,8,11),(27697,8,12),(13739,9,9),(28125,9,10),(28338,9,11),(27738,9,12),(12980,10,10),(26668,10,11),(27841,10,12),(13999,11,11),(28027,11,12),(13889,12,12),(0x17e988,12,56),(10672,13,48),(0x715ae,14,44),(0x13dc9c,15,36),(0x2e7bc,17,56),(0x46305,18,44),(82121,20,56),(0x243cf,21,56),(0xbf58f,22,36),(0x9486d,24,35),(0xa21f6,24,44),(0x24fb8,24,50),(0x59666,24,53),(0x55a2f,24,56),(0x2f811,25,29),(52524,25,34),(3937,25,42),(61263,25,48),(0x96949,25,49),(0x63df7,25,50),(0x62810,25,52),(0x20407,25,55),(0x820cd,25,56),(12140,26,36),(0x1d614,26,56),(3196,29,44),(0x5aad2,29,45),(0x2999a,29,46),(0x47bf2,29,47),(73295,29,51),(0xb1ab5,32,36),(27298,32,45),(0xc342d,32,56),(0x2666b,33,35),(0xe976e,33,36),(8436,33,39),(0x3ccbd,33,51),(0x18d34,33,56),(0xdbff0,35,45),(0x134f0e,35,54),(9039,36,38),(0x21b282,36,44),(0xc83f4,36,45),(0x11307b,36,49),(0x306a7,36,50),(0x2060d4,36,54),(0x85303,36,55),(31358,37,44),(49664,38,48),(201,38,55),(22687,39,48),(0x8f5e9,43,44),(0x28b05,43,48),(0x1be741,43,53),(0x7771d,44,44),(0x2a0dd,44,49),(0x136b67,44,54),(0x5234f,45,53),(0x650fc,47,48),(0xba838,47,52),(99384,47,55),(0x9cc71,49,56),(0x27bf4,50,56),(0xb1ebb,51,52),(0x25b3e,51,55),(0xf9dc4,53,56),(0x1be0c,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(63303,![1,1,0,-1,-4,0,-1,-3,2,2,-3,2,2]),(220,![40,-30,-10,13,-31,30,23,-22,-20,-20,12,-7,-10]),(155,![25,19,-40,-27,4,-10,21,20,5,5,0,-31,17]),(144,![8,11,-18,39,2,-40,4,-21,3,3,35,13,11]),(627,![13,-34,-10,30,0,35,30,7,-35,-35,40,-31,-37]),(1447,![9,-10,-22,13,14,9,-40,16,14,14,-17,-6,-32]),(411,![2,-11,24,17,33,3,-31,-19,-26,-26,-1,40,8]),(4516,![36,32,2,-24,-23,-40,-25,33,-20,-20,37,14,-24])]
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
theorem conclusion : AffineWireTree.Solves t9993 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9993

namespace W113Vega13.C00.N9995
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9995
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9995.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x36088e9b2e18ea21b0be,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13902012b020b04]⟩,⟨2,0x13358218e3c31c397c6a,0x1000100111200,[.raw 2 0x1fdf57f 25 0x139021e360535053319300f2e052c0127081f041b0a0d4615]⟩,⟨2,0x20e04779155ca755800,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x53f31bee30e4a266d6e,0x110211000110,[.raw 2 0x35f5fd7 6 0x12f02013102]⟩,⟨2,0x19eade91a3ce3bb89a6,0x111011000211,[.raw 2 0x3575ff5 25 0x1e360535053319300f2e052c0127081f041b0a0d4615013902]⟩,⟨2,0x734815a1573fb474146,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13402013302]⟩,⟨2,0xf2bf6f6b8df7369c5d4,0x1010010002111,[.raw 2 0x1df7fd5 10 0x139012e012c06013302]⟩,⟨2,0x56b0bb86f8a2236a14,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013802]⟩,⟨2,0xc106916850ebe16b38a,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0xe3b53e5842f0de263cc,0x1001010101210,[.raw 2 0x1f77777 8 0x135020136022404]⟩,⟨2,0x5fe44679a17ac387e54,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201390133012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9995.length) := [(0x1c919cf665a65974598,13,13),(0x29a31b3640d6fd94354,13,25),(0x5aba285636d33aaeda8,13,34),(0x81843d47a6e81dc93588,13,35),(0x29b9123dfc4652f539b8,13,36),(0x38fcab7076773034c6fe,13,44),(0x2325c60b784305915778,13,50),(0x183360b43e0fffd3671c,14,35),(0x1a60de7e80fcf097bf62,14,46),(0x118002c04aabf42eb6dc,15,25),(0x1cdcbaa4cc1a282dc690,15,34),(0x2ca2cf70b12576b567f4,15,36),(0x23deb99902fed26a58f0,15,44),(0x47894b75b952f19fe30,16,32),(0x4306f08c6492441ed00,18,57),(0xbecc8c4d56d2673584a,19,57),(0x3bb6cdc51848c936a42,20,48),(0x29527ce7c8cd0357f34,21,35),(0x5fdcfd22d2f8577dbfc,23,55),(0x635e85cae0e8656ff7c,24,29),(0x2a82dc834678cdba3724,24,34),(0xd1af1e1fe6a47762534c,24,36),(0xebf103ff8abbb19984e,24,44),(0x230c63d9d27b5e3a55e8,24,51),(0x22275a5ce3b97abc3ece,24,57),(0xf8e5ceb6e25cf8acee8,25,25),(0xfd28b55068c8be4f2f4,25,29),(0x38c2b9e6474751af76a4,25,44),(0x2857b4f04bc182ee6600,26,34),(0x3862a2953cba95b5cad4,26,36),(0x20c41c9fdc4257bbbf22,26,44),(0x1555470e490162510484,27,44),(0x92a7e34de5f9c9e277c,29,29),(0x1e7475bfb63cf8f20234,29,34),(0x39b6cb1eb44a7715dd80,29,36),(0x807f6056eceda092ae,29,45),(0xb5ad0784de011a419c2,29,47),(0x638833424dcf32ff734,29,48),(0x1c08b81f35ff3e85e67e,29,51),(0x3337f1f33c16d266bdc0,29,55),(0x1628d10f8108ba6dae8,31,44),(0x2bb7b5ab7a4fab348,31,55),(0x24330ba9f1602d5158c,32,35),(0xb0dcf2aed7714fbd45a8,32,36),(0x531c1a10d96e1e76fc,32,39),(0x9368abe5c006bf597630,33,35),(0xe0ac75b477d6aff04690,33,36),(0x34105c909d3165398a04,33,44),(0x6be476c571402cff444,35,38),(0xaad9aced120227e600c,35,40),(0x1dbd27edda546a23c3a,36,38),(0x58562bf876936bfcd6,36,40),(0x65309c50065b181ce2f,38,44),(0xa55f6096eaaf6a1f5c8,38,51),(0x1af367dd069ddbf89e8,38,53),(0x537a7ce3e809a93e3,39,39),(0x9b24c10ccf41aa6d004,39,46),(0x3371904a75ae4f60dd1,39,48),(0xc9624dabce0a32a1b8,39,51),(0x6fb9f7f303542b76f53,39,53),(0x4de7602e2c8acbca9c7,39,54),(0x9438ab0214d99978c33,39,57),(0x40d8a6050c1790cc0aa,40,46),(0x10742c8b4a013fbd8f,40,48),(0x4b69756611d4ea015ab,40,57),(0x3c3edb39be00bbfcb07,41,51),(0x20f2470f9313e9205bd,41,55),(0x681c01a288e181fd278,42,46),(0x3aef766c67061c09a65,42,48),(0x333618f27de509f2675,42,53),(0x1c131ca431b868a896c,42,57),(0x1c1c05e5f5625f897a3,43,46),(0x36d945d46c43ce372596,44,46),(0x22a521233815cc9d70ee,44,47),(0x12240285586c4b09954d,44,55),(0x27fbf426f9c09b3b84c9,48,55),(0x6c15cb9a80eac58452fb,48,57),(0x1c19afafbd61581fd81,50,50),(0x13594e9761f77166d33a,51,56),(0x5fd9eb3c5097c729e91d,55,55)]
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
theorem conclusion : AffineWireTree.Solves t9995 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9995

namespace W113Vega13.C00.N9998
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9998
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9998.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,94862,0x211011000011,[.raw 2 0x3d75ff5 6 0x13902013202]⟩,⟨2,0x424b7,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x2e8bb,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202013902]⟩,⟨2,32573,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13b0138013206013902]⟩,⟨2,80202,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013802]⟩,⟨2,57949,0x110010002111,[.raw 2 0x35f7fd5 6 0x13a02013802]⟩,⟨2,19624,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x33324,0x1001010101210,[.raw 2 0x1f77777 8 0x135020136022404]⟩,⟨2,42897,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9998.length) := [(3283,0,0),(7046,0,1),(6548,0,2),(6410,0,3),(6360,0,4),(6332,0,5),(7824,0,6),(7492,0,7),(7136,0,8),(7143,0,9),(7832,0,10),(6519,0,11),(6301,0,12),(0xbc1d5,0,36),(3413,1,1),(7132,1,2),(7186,1,3),(7160,1,4),(7086,1,5),(6746,1,6),(6528,1,7),(6473,1,8),(6504,1,9),(6878,1,10),(7105,1,11),(7427,1,12),(3966,2,2),(6928,2,3),(7064,2,4),(7204,2,5),(6875,2,6),(5920,2,7),(6681,2,8),(6711,2,9),(5922,2,10),(7769,2,11),(7269,2,12),(0x2b6c2e,2,36),(3217,3,3),(6648,3,4),(6649,3,5),(7166,3,6),(6864,3,7),(7593,3,8),(7547,3,9),(6294,3,10),(7181,3,11),(6253,3,12),(0x98a71,3,34),(3752,4,4),(6865,4,5),(7066,4,6),(5942,4,7),(7318,4,8),(7292,4,9),(5962,4,10),(7849,4,11),(7243,4,12),(3485,5,5),(7140,5,6),(6673,5,7),(7063,5,8),(7084,5,9),(6593,5,10),(7030,5,11),(6979,5,12),(2736,6,6),(7216,6,7),(6932,6,8),(6936,6,9),(6039,6,10),(7020,6,11),(6887,6,12),(0x242c4,6,59),(4174,7,7),(6862,7,8),(6894,7,9),(8444,7,10),(5527,7,11),(5679,7,12),(2951,8,8),(5897,8,9),(8258,8,10),(6126,8,11),(8054,8,12),(2956,9,9),(8247,9,10),(6113,9,11),(8047,9,12),(2931,10,10),(6719,10,11),(4559,10,12),(3899,11,11),(8338,11,12),(3316,12,12),(0xe10c1,12,35),(0x72688,12,53),(0xc922a,12,58),(0x2f132,13,44),(52160,13,56),(7482,13,58),(0x15331b,15,36),(0x37ae4,21,36),(0x4d24b,22,36),(0x144abf,24,35),(0x7fac4,24,44),(0x41d37,24,48),(0x40c32,25,29),(0x40de7,25,34),(9238,25,42),(0x6e699,25,43),(0x435d4,25,44),(50722,25,49),(0x1d569,25,52),(0x4dd21,25,55),(51274,25,56),(3740,25,59),(3638,29,38),(2382,29,40),(0x3cd2f,29,45),(0x7ad41,29,46),(17887,29,51),(0x1f5aa,32,35),(0xb579a,32,36),(0x3b08d,32,43),(54420,32,57),(0x1072e3,33,36),(0x3eaca,33,43),(0x6b9e3,33,57),(0x1a88ad,34,36),(68907,34,51),(95552,34,58),(21382,35,38),(0x134eef,35,45),(0x2ec628,35,46),(0x322e2,35,50),(0x127474,35,54),(0xaa17d,35,56),(0x63023,36,45),(0xafbcd,36,52),(0x1f9097,36,54),(0x807a0,36,55),(0xb533d,36,58),(0x2a7e7,37,58),(10767,38,48),(9861,40,53),(7216,40,58),(5338,42,53),(40960,43,58),(7519,44,45),(0x12952b,44,46),(0x6abfe,44,54),(0x9cae0,44,55),(0xee8e5,46,59),(0x295b2,47,48),(0xd8bb7,47,59),(0x1298c6,48,50),(0x3d00c,50,51),(0x1d543,50,53),(0x4b22e,51,59),(0xd6ed2,52,53),(0x81f7b,53,54),(0x654b2,55,59),(0x1ab727,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(202,![17,-1,-5,-5,-7,6,-23,4,21,21,-40,12,-28]),(279,![2,-6,-8,12,-9,15,-22,16,4,4,-9,-40,29]),(75499,![1,-1,-1,1,3,0,-4,2,1,1,-2,1,-2]),(925,![30,-16,4,30,16,15,-26,-4,-40,-40,25,-12,30]),(865,![19,-9,-20,-1,-26,-7,2,40,0,0,33,-29,-35]),(99,![19,14,-20,-3,14,-40,11,-6,1,1,13,12,12]),(859,![2,-1,-23,4,40,-7,-7,4,-15,-15,25,8,7]),(3216,![2,7,9,2,12,-2,-40,15,4,4,-25,1,18]),(1118,![7,5,40,3,-1,2,0,-20,-27,-27,-1,30,2])]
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
theorem conclusion : AffineWireTree.Solves t9998 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9998

namespace W113Vega13.C00.N10000
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10000.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1ed88e17ce66ba0da,0x211011000011,[.raw 2 0x3d75ff5 6 0x13902013202]⟩,⟨2,0x58eff67d31cec5e6a,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x23071e9f2e9662ef6,0x1001010200110,[.raw 2 0x1f77fd7 27 0x13c020a3b05360a2e0a2d0a2c3c241e2302210420021d0c1c2d17]⟩,⟨2,0x846a0c7f49ae6b350,0x1001010100120,[.raw 2 0x1f777df 19 0x13c020a3b053a0537052c0421041d02190f0f]⟩,⟨2,0x14d84e082c0a3d59a,0x1001010100210,[.raw 2 0x1f777f7 12 0x13c02013a01380136022408]⟩,⟨2,0x5321f0f1360cfe424,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013802]⟩,⟨2,0x2c034d18f4cd11e56,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202013902]⟩,⟨2,0x4eb3236d627a444c2,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,0x19f578de4678ce208,0x110010002111,[.raw 2 0x35f7fd5 6 0x13a02013802]⟩,⟨2,0x94eccf25276e86ae,0x110010001211,[.raw 2 0x35f7f75 12 0x13a02013c01380136022408]⟩,⟨2,0xc23fe5d5a9fae0bc,0x110101011201,[.raw 2 0x35ddd7d 12 0x13a01380136022408013c02]⟩,⟨2,0xc6843f363dca642a,0x110101011021,[.raw 2 0x35ddd7d 19 0xa3b053a0537052c0421041d02190f0f013c02]⟩,⟨2,0x29394694df9d5800,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x266687d5f0d4a462e,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10000.length) := [(0x54689284275883d64,13,25),(0x1aa65197e0e78c8f8,13,26),(0x2b767e4ecfe0d231c,13,33),(0x8b58e892a5b597e54,13,44),(0x1ee009570edafc006,13,48),(0xae5721e3860a65540,13,49),(0x73768273816cae092,14,58),(0x145a4dbee9f5885b58,15,36),(0xe72257df225ec1fd6,15,58),(0x50d0ff6b8c132b238,17,59),(0x13d41ed7a33396318,18,29),(0xc1e4572bef53d9ac8,21,35),(0xd66afc5676e447a0,21,36),(0x745479517446a3afe,21,55),(0xb4cda72c869c0782c,22,36),(0x6cbcfb6fb6b103244,22,59),(0x1f40c4ddb0010e2be,23,44),(0x536b3f6373863b78,23,55),(0x3acb1a90e3c584d54,24,25),(0xc2ed22234d8d82c78,24,29),(0x227789d6d9625eebd4,24,34),(0x64171ff3998e74e,24,41),(0x5d52a32695d7df610,24,44),(0x38a314b431b42a05a,24,51),(0xcb8928a754f00fce8,24,55),(0x7149ca7ffeeead8ac,24,57),(0xefb525f7a2bf81068,24,58),(0x101f613114139922ec,24,59),(0x12f4d3b4c7069b610,25,25),(0xaf876ecaece003474,25,44),(0xe29f71728cbdc246,25,45),(0xf5e7b79619e8e7b20,25,52),(0xdb55dcaa05f69d094,25,55),(0x16888817bd86bb6908,26,36),(0x417faa299945da106,26,59),(0xcefd83000be78ecfe,26,60),(0xa157f1809befbdd84,27,58),(0x1cb703078dacd162c,29,29),(0x478884248bf409bfc,29,31),(0x1211a73149fa6b88f8,29,57),(0x10418ed30c2724a022,29,59),(0x22783d3b30da489e0,30,54),(0x3968a21343056a6e,31,60),(0x26c389511728e70d02,32,43),(0x4e260a04f761378c6,32,46),(0xb30d8c378674dcaf8,32,59),(0x9b303ea529c7498f4,33,36),(0xed31b8846cae3dfdc,33,44),(0xe34b9adc167649128,33,47),(0x69fdf212e082a792a,33,58),(0x2fc0c416c784d0cd4,33,59),(0x1bf5d57898eeaa9394,35,54),(0x1b377347973bc7b92,36,38),(0x4ca7e8ba9786a0a8,36,41),(0x21d5702fb2e6392dc,36,42),(0x10fe93f2bf899dc4f,38,44),(0x396e310968e2f4a1,38,55),(0x8f7b8f84fca2fb17,38,60),(0x1e47e3a7d5035c57,39,44),(0x1fd2047a38f442eca,39,60),(0x1829fd0ca10a34ee,40,48),(0x460e416ab45772e0,40,55),(0x4ca09760910332c1,40,60),(0x2cf808d2c7bcef4a,41,45),(0x21a3285fec93860b,41,48),(0xeeb29ec4a5ef774d,41,54),(0x12a8b108193ca6d3a,42,60),(0x26ebd5b8e212976cca,43,43),(0x152e1c2fa60ec2b526,44,44),(0x1d05a9ac878da3df3,44,56),(0x1e244ab88ce9b3f9be,46,52),(0x11b2cdaba634d5f62,49,59),(0x25312441c60296df87,50,50),(0xd6f6b10bb3b093901,54,55),(0x13e5fc4cdfdcbd0c87,54,59),(0x13dc0280e232bf22d2,55,55),(0x101a1c61213b0786af,56,59),(0xb5571d720a67ea9da,58,58)]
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
theorem conclusion : AffineWireTree.Solves t10000 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10000

namespace W113Vega13.C00.N10001
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10001
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10001.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x765ef38,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0xe4fecf0,0x1001010102110,[.raw 2 0x1f777d7 6 0x13502013c02]⟩,⟨2,0xfa9c19,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202013902]⟩,⟨2,0xcd9bbaa,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,0x4dbfbaf,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013802]⟩,⟨2,0xb12d995,0x211011000011,[.raw 2 0x3d75ff5 6 0x13902013202]⟩,⟨2,0x357bccc,0x110101012001,[.raw 2 0x35dddfd 6 0x13c02013502]⟩,⟨2,0x25a7fee,0x110101011002,[.raw 2 0x35ddd7f 8 0x13c020130020c04]⟩,⟨2,0x26f8418,0x110010002111,[.raw 2 0x35f7fd5 6 0x13a02013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10001.length) := [(0x3af5b,0,0),(0x755ce,0,1),(0x759d0,0,2),(0x75bb3,0,3),(0x75a16,0,4),(0x75de0,0,5),(0x759f2,0,6),(0x758fb,0,7),(0x75a2f,0,8),(0x75a85,0,9),(0x75a8f,0,10),(0x75a37,0,11),(0x7597a,0,12),(0x3afc4,1,1),(0x75d5e,1,2),(0x7592b,1,3),(0x75b60,1,4),(0x75b00,1,5),(0x75ad0,1,6),(0x759e9,1,7),(0x75bcb,1,8),(0x75c53,1,9),(0x75819,1,10),(0x75b05,1,11),(0x75ca4,1,12),(0x3ae1e,2,2),(0x759f3,2,3),(0x7595b,2,4),(0x75aac,2,5),(0x75c51,2,6),(0x7592f,2,7),(0x75a00,2,8),(0x759cb,2,9),(0x75bcf,2,10),(0x75abf,2,11),(0x75cae,2,12),(0x3ad9e,3,3),(0x75b4a,3,4),(0x75b27,3,5),(0x75a16,3,6),(0x75b4c,3,7),(0x75b09,3,8),(0x75b16,3,9),(0x75a66,3,10),(0x75ad4,3,11),(0x759f5,3,12),(0x3aeb8,4,4),(0x758be,4,5),(0x7588d,4,6),(0x75d5c,4,7),(0x75c1e,4,8),(0x75c20,4,9),(0x75919,4,10),(0x75c3f,4,11),(0x759a7,4,12),(0x14fbadbc5,4,36),(0x1b6b6a1f,4,59),(0x3acc8,5,5),(0x75c77,5,6),(0x7591a,5,7),(0x758cc,5,8),(0x757f3,5,9),(0x75e86,5,10),(0x75b3e,5,11),(0x75c13,5,12),(0x3ae88,6,6),(0x7594c,6,7),(0x759e1,6,8),(0x759ff,6,9),(0x75c03,6,10),(0x758e7,6,11),(0x75bdf,6,12),(0x3afa0,7,7),(0x75ca7,7,8),(0x75cc5,7,9),(0x75958,7,10),(0x75aac,7,11),(0x7583f,7,12),(0x3adbd,8,8),(0x75b36,8,9),(0x75a86,8,10),(0x75bbc,8,11),(0x75a44,8,12),(0x3ad68,9,9),(0x75b25,9,10),(0x75c21,9,11),(0x75a60,9,12),(0x3ad2f,10,10),(0x7585a,10,11),(0x75a95,10,12),(0x3add8,11,11),(0x75a7b,11,12),(0x3ae5b,12,12),(0xdd13e27,13,48),(0x160580f9,24,29),(0x13ca03eb,24,34),(0x28ff23da,24,35),(0x260bd3f8,24,44),(0x1e1e462e,24,48),(0x2ec8ea6,24,55),(0x1fb46aa,24,58),(0x22f43409,24,59),(0x23ab0af7,25,35),(0x6e16169,25,36),(0x293916,25,42),(0x2f643f58,25,43),(0x1965f99f,25,44),(0xf82da79,25,48),(0x1b8576b1,25,52),(0x11dc807f,25,55),(0x518ec11,25,60),(0x1e68e9a6,29,43),(0xb1ba057,29,46),(0x2c6ce933,29,48),(0x2afa8df,29,53),(0x2f32790,29,57),(0x11c7faa7,29,58),(0x24fac599,29,59),(0x215d198d,32,43),(0xb7af3f9,32,46),(0x145b6f90,33,36),(0x958e300,33,43),(0x46434d1,33,55),(0x2434eb33,33,57),(0x1bb5e264,33,59),(0x388a883f,34,36),(0x3349bf7,34,48),(0x2091e04e,34,53),(0x330e341,35,36),(0x36f68621,35,45),(0x17cbc58f,35,46),(0x1878f91d,35,54),(0xaa28b214,35,60),(0x3ec9637e,36,36),(0x60455a2,36,48),(0x12595e3f3,36,50),(0x14e01cc2,36,52),(0xa82a23df,36,54),(0x90c1d43f,36,55),(0x78518bd4,36,60),(0x32084420,43,44),(0x52afefc0,43,55),(0x14d0df0c,44,44),(0xba1080a,44,46),(0x43542c27,44,47),(0x12bdc988,44,60),(0x35061ebc,46,52),(0x23f5d40e,46,55),(0x5096456,47,47),(0x4d76698a,47,48),(0xd6ef650,47,53),(0x1725733f,48,50),(0x3216aa09,48,53),(0x21ebd2c9,48,58),(0x17586aec,48,59),(0x170efa35,49,58),(0x350d309b,50,53),(0x521d3e6a,50,58),(0x29c7834d,50,59),(0x30c51293,52,53),(0x3d28f288,52,58),(0x18d3d89f,52,59),(0x1efe7eb0,53,53),(0x104a36c9,53,55),(0x1259e246,54,58),(0x31643cf1,55,55),(0x1abe9ad3,55,58),(0x100d61ec,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xe3ba45,![2,-1,2,0,-3,3,3,-4,-2,-2,2,-2,2]),(0xc566f,![21,-13,15,-4,-35,29,26,-40,-21,-21,23,-16,17]),(0x1ea063,![32,-40,-20,12,4,4,-10,10,-1,-1,5,-1,-20]),(57145,![28,12,0,4,14,4,-31,-40,-1,-1,-24,36,13]),(0x1cd0a6,![20,21,-10,5,-3,-40,6,9,-11,-22,33,17,6])]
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
theorem conclusion : AffineWireTree.Solves t10001 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10001

namespace W113Vega13.C00.N10003
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10003
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10003.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2c806,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202013902]⟩,⟨2,0x21769,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,64212,0x211011000011,[.raw 2 0x3d75ff5 6 0x13902013202]⟩,⟨2,0x1a48a,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x252a8,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13b0224020306013902]⟩,⟨2,19132,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013802]⟩,⟨2,16759,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013a02]⟩,⟨2,80259,0x2110010001111,[.raw 2 0x35f7f55 10 0x132012e012c06013a02]⟩,⟨2,0x3ab15,0x1001010101210,[.raw 2 0x1f77777 8 0x135020136022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10003.length) := [(7382,0,0),(14644,0,1),(14763,0,2),(15002,0,3),(14761,0,4),(14971,0,5),(14981,0,6),(14924,0,7),(14842,0,8),(14826,0,9),(14866,0,10),(14641,0,11),(14734,0,12),(6969,1,1),(14403,1,2),(15482,1,3),(14423,1,4),(15431,1,5),(15691,1,6),(15300,1,7),(14790,1,8),(14798,1,9),(15100,1,10),(13959,1,11),(14258,1,12),(7312,2,2),(15169,2,3),(14532,2,4),(15155,2,5),(15198,2,6),(15133,2,7),(14906,2,8),(14903,2,9),(14881,2,10),(14380,2,11),(14455,2,12),(7188,3,3),(15137,3,4),(14392,3,5),(14227,3,6),(14512,3,7),(14843,3,8),(14830,3,9),(14640,3,10),(15457,3,11),(15254,3,12),(0x432d96,3,35),(0x20677d,3,50),(7144,4,4),(15209,4,5),(14928,4,6),(15289,4,7),(15346,4,8),(15347,4,9),(14465,4,10),(14316,4,11),(14067,4,12),(0x2c0785,4,44),(7203,5,5),(14320,5,6),(14438,5,7),(14752,5,8),(14735,5,9),(14765,5,10),(15458,5,11),(15344,5,12),(6902,6,6),(14627,6,7),(15291,6,8),(15265,6,9),(14185,6,10),(15594,6,11),(14973,6,12),(7205,7,7),(14488,7,8),(14475,7,9),(15054,7,10),(15393,7,11),(15500,7,12),(0x3b9fb,7,44),(7040,8,8),(14094,8,9),(15580,8,10),(14983,8,11),(15546,8,12),(7054,9,9),(15572,9,10),(14981,9,11),(15547,9,12),(7015,10,10),(14925,10,11),(14306,10,12),(6960,11,11),(14109,11,12),(6857,12,12),(0x1e0f2,13,44),(0x4ef5c,14,53),(0x1ea6b,24,35),(5384,25,29),(0x653ea,25,34),(0x2de51,25,44),(0x24f6c,25,50),(0xac59d,25,58),(14832,25,59),(0x3626d,29,45),(48601,29,46),(0x30910,29,59),(0x1474cc,32,36),(0x3a736,32,44),(2314,32,45),(0x4045c,32,46),(0x239d93,33,36),(8162,33,40),(0x190b5,33,50),(0x6d1c7,33,57),(0x87990,33,58),(0x1eb50,33,59),(0x3ab14a,34,36),(0x5b5bc,34,59),(0x44285a,35,36),(30827,35,38),(0xc2aaa,35,44),(0x97998,35,45),(0x225c15,35,50),(0x36fd3f,35,54),(0x193eb7,35,59),(0x3e9b34,36,36),(0x19321b,36,44),(0x258136,36,45),(0xc3046,36,49),(0x1ca550,36,50),(0x12c412,36,52),(0x23b450,36,54),(0x1256a4,36,55),(0x3425fa,36,59),(871,39,46),(20058,39,55),(0x315e8,43,46),(0x22ffd,43,47),(16021,43,55),(0xc68f9,44,45),(0x1300a1,44,46),(0x29874,44,55),(0x1b56f,44,57),(0x867ec,44,59),(0x2813a,45,45),(0x6fbb8,45,55),(0x7ed3f,45,59),(0x9628d,46,46),(0x73922,46,52),(0xd89c5,47,48),(0x3b47e,47,58),(0x3f4de,48,50),(0xccc19,48,57),(0x688c1,48,58),(0x5f6b7,48,59),(0xabbaf,49,59),(0xad72a,50,50),(0x8d820,50,53),(0xbb131,50,59),(79675,51,55),(0x76da5,51,59),(0xe11c8,52,53),(0x49ef1,53,54),(0xbb989,53,55),(0xd788e,53,58),(0x486fa,55,55),(0x8d7ba,55,57),(0x88df7,55,58),(0x3e5f2,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(65733,![1,0,2,-1,-4,0,2,-2,0,0,0,0,2]),(768,![4,20,5,-14,-16,-8,-38,8,36,36,-40,11,-23]),(348,![7,36,20,-26,28,-27,-25,-27,-15,-15,5,39,40])]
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
theorem conclusion : AffineWireTree.Solves t10003 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10003

namespace W113Vega13.C00.N10006
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10006.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3885cccf3fd157d6600,0x211011000011,[.raw 2 0x3d75ff5 6 0x13902013202]⟩,⟨2,0x351538fe96116f217c6,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x1cec5ce120bbe85b5d4,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202013902]⟩,⟨2,0x2fe0da86b93f3b1def0,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,0x9a49224cb76c1420a6,0x1001010110102,[.raw 2 0x1f775df 27 0xa3d143c143a14360a321430192d0a2402190618020f2d17013b02]⟩,⟨2,0x24230f49efd203d52b0,0x1001010101210,[.raw 2 0x1f77777 8 0x135020136022404]⟩,⟨2,0x32907477f52b276e6e,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13c02013802]⟩,⟨2,0x1647024e43c83187638,0x110101010201,[.raw 2 0x35dddfd 8 0x136022404013502]⟩,⟨2,0x1678f4c41e37e6ef56e,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13c02013302]⟩,⟨2,0xe02e8946d12b7f7fe2,0x1120010000111,[.raw 2 0x17f7fd5 25 0x13c02053d0f3a05370a330530192c0c20041d021902181915]⟩,⟨2,0xb48dd6c6231250f446,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0xcc3f010373fe70eb2c,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10006.length) := [(0xfc2f5230132b9d837c,13,32),(0x50458e003f9137f8350,13,35),(0x467d0eafa18df18f3b6,13,44),(0x118929e27b054cade80,13,61),(0x5381e77a6a8af2151a2,14,53),(0x158f3d45d7f2c1f3cee8,15,36),(0x3e857cf02066b57e190,15,44),(0x20bed3f73872c7be5ba,15,55),(0x181746f927747257bde,17,58),(0xd1941a71127e3eb6be6,19,50),(0xe2cdeac44ef107cc4a,20,59),(0xaaa2466657933cdc0e8,21,61),(0xb257911901b939a6e2,22,61),(0x169bdff97ef3511b1f6c,24,34),(0x6965048b55437b706b2,24,51),(0x14ac932ddaa14daa690,24,53),(0xd9802d07ff13984383e,24,57),(0x4adf50ecabc177d6220,25,29),(0xd9e3e603f6d6e82510,25,32),(0xd749b7cf78e869fbcfc,25,34),(0x4149d945daba70c5814,25,35),(0x132465531f612ed2593a,25,44),(0x3411c30a67522b1b65a,25,49),(0x4866cb20aeed85e5e22,25,54),(0x564e322ebbfc7e203be,25,58),(0x5004f9e735a97bad2e2,25,61),(0x9faecfb58d9ef659758,26,36),(0x168e0694dcff49ce5a8,27,51),(0x12130bcf8c8787681b4,27,53),(0x6e140795f2778a6b544,28,36),(0xce5547d8f9707dcd38,29,30),(0x12468373d7b9daf1e3b4,29,36),(0x24ec873b0930a78828,29,40),(0x76d56b60b9ed1692f88,29,45),(0x619f56da7211dba286e,29,47),(0x82ee36b4077fd6ddb44,29,51),(0xc8088a67441a933ef8,29,55),(0x14a99163b80c0bcec976,29,57),(0x3ccc6bfc7b74298185a,30,44),(0x493e40006bebebde4f8,31,44),(0xebe90396f0d64e0ea58,32,35),(0x4291855a72606a2b6ba,32,58),(0xa44f469670ea36d4654,32,59),(0x1ae0a47808a082f4c5c,32,61),(0x4d5ea4eadf558aa7c10,33,35),(0xbcddbc8951bbd0795f4,33,36),(0x2e0336aaf7383466aa,33,60),(0x4d6ebc34374466cbd5c,34,45),(0x17a52fc3059137b5716,35,40),(0xc24c85063dee908feb,39,48),(0x5a544bb15f4c901ed6,39,53),(0x49d78816d0b4e5930f,39,59),(0x40e2526ddb78ea1d43,39,61),(0x277f60cddf5486b9b6,40,44),(0x1aa1bab28f8f81a8fb,40,55),(0xb885c3c94070197f28,40,61),(0x930c4fe183f48e558c,41,50),(0x1341ad3cbc4bb3bda83,41,61),(0x3d446bc9bc7f799a4c2,43,59),(0x40786a7691095e08da8,44,44),(0x1cef0f8e627ed987253,44,55),(0x8953e68d2a5ec9ec2d6,45,45),(0x154d2aaa6c3aa8d85e1,45,55),(0x51ffdbbdb4ae5f1e1b5,47,48),(0x1fc05410615e81cb5e0,48,48),(0x9d9b4a3ef4f1e419b85,48,51),(0x235551aa8b29805f0a1,48,57),(0x4f52f13d278760e9c6b,50,50),(0x41a333826e60e940c0b,50,60),(0xb4edc99e1a78d609e29,53,58),(0x14009595de30b546b9f1,54,59),(0x6ee3e7f9d2f011ade45,55,55),(0x11cd739c75d813b7204b,56,58),(0x98e6e1f53c19a70f3cb,56,59),(0x5d7254bf495e0d7367f,56,61),(0x102d777e7a2beb2ce65,57,57),(0x4701c0d1bb27f533fe1,58,58),(0xd76dfb8e49bfd03d78,58,59),(0x85f9e274bf1dfa76288,58,61),(0x4f94137e18623b76c34,59,59)]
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
theorem conclusion : AffineWireTree.Solves t10006 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10006

namespace W113Vega13.C00.N10008
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10008
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10008.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x359fa212a82aa,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x39061217e6bac,0x211011000011,[.raw 2 0x3d75ff5 6 0x13902013202]⟩,⟨2,0x4784849ce15c,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202013902]⟩,⟨2,0x237f0fc42f1f2,0x1001010112100,[.raw 2 0x1f775df 6 0x13e02013b02]⟩,⟨2,0x47c913391396,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13402013302]⟩,⟨2,0x31edf5d8fa86,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13c02013302]⟩,⟨2,0xef65a55142be,0x2110010001111,[.raw 2 0x35f7f55 10 0x132012e012c06013a02]⟩,⟨2,0x4e98008f192ec,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13e022404013902]⟩,⟨2,0x14ed779ec8578,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013a02]⟩,⟨2,0x293ffff6cbb68,0x1001010101210,[.raw 2 0x1f77777 8 0x135020136022404]⟩,⟨2,0x63cdc43fe110,0x110101010201,[.raw 2 0x35dddfd 8 0x136022404013502]⟩,⟨2,0x1079046c08210,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x23a4338fc2d6,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10008.length) := [(0xb5f3ae693298,1,60),(0x5683827f7e512c,4,36),(0xe309c051257c,7,44),(0x138d5d99d305da,7,48),(0x1af70aa7cfb728,12,35),(0x12a7f680ad966c,13,35),(0xf2093f196852a,13,44),(0x546ab3739eaee,14,53),(0x4fcdeda441ba4,14,59),(0xa64ab81b1c22c,23,35),(0x332455f9a2880,25,29),(0x326fa77250060,25,32),(0x5dc3138d53428,25,34),(0x10bf5b59d50172,25,44),(0x3c4a9b4c4c04a,25,50),(0x481ebae40d9a2,25,54),(0x343fc85bb0cb0,25,55),(0xd870ae38ed56e,25,58),(0x3445948fd5b72,25,60),(0xedd5e7ad6a8c,26,36),(0x45d6ca06b3474,29,36),(0x1e501ecd7bc28,29,61),(0x2dd5ed2e7869e,29,62),(0x12067427f62f94,32,35),(0x299cb0c15642c,32,36),(0x9d913d93d0994,32,44),(0x6891133ad7022,32,59),(0x8d6d7ecfe1e30,33,35),(0x27e7814e5df5b4,33,36),(0x4952216b24e32,33,58),(0xd280d62db5de,33,60),(0x9e2ba7787a486c,34,36),(0x1194bcfabecf14,34,62),(0x1068191c5874bc,35,46),(0x2156d69f6ee658,35,50),(0x17b6b20d8e3dce,35,54),(0xa12e80e08b6c4,35,60),(0xe09fb02a7836a,36,44),(0x2391e1fe084086,36,49),(0x1ae45273329636,36,52),(0x26e4dbc3366e92,36,62),(0x99079691a18b,38,44),(0x6fc9ed1bc9bd,38,59),(0x12454d79b59f,39,53),(0x4f9a9ec6eab,39,59),(0x14f39319f844a4,43,46),(0xe60cdddaa4898,43,55),(0x10324839e1dd68,43,59),(0xf08318b049e07,44,45),(0x174e10007122b,44,51),(0x745942d91069b,44,62),(0x9c96f80015e10,45,48),(0x4a101a140ab71,46,46),(0x41217c512972c,46,52),(0x897e8467f514c,46,53),(0xe0c693d45bb8e,46,54),(0x14adce23538a05,46,55),(0x338cb6e279eb32,46,58),(0x27fbc6e0cf0687,46,59),(0x1d39a2116fbfcb,46,60),(0x170e958425fd07,48,53),(0x29f9a560e57d3c,48,57),(0xfcc5bb7242789,48,58),(0x3762e84a5e6bf,48,60),(0x933e0e16a0433,48,61),(0xaaa1a738e9ee,48,62),(0xe65f5fa401bb3,50,50),(0x8338cb1c15af1,52,53),(0xac534bd7af9a6,53,53),(0x7ae6d393f38e5,53,54),(0x5172054be3fa3,53,55),(0xce7c5621c7458,53,58),(0x49abebca770f0,53,59),(0x6278a6c64383f,53,60),(0x12142536f98400,55,55),(0x426bf77eb1dd6,55,57),(0x1b4130efe1eb06,58,58),(0x3791871593822,58,59),(0x306300f73cdd0,60,60)]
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
theorem conclusion : AffineWireTree.Solves t10008 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10008

namespace W113Vega13.C00.N10009
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10009
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10009.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x10201e7247566f9d0f86,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x7a23c0803d528a3d548,0x211011000011,[.raw 2 0x3d75ff5 6 0x13902013202]⟩,⟨2,0x42a911a0a2792a1695e,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d02013e020204]⟩,⟨2,0xc1e2450f0e0b29150f4,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013e02]⟩,⟨2,0xbc512c4bbbcc8bec382,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202013902]⟩,⟨2,0xf9da5aa8102785e6a06,0x110101000112,[.raw 2 0x35ddfd7 8 0x13e020204012d02]⟩,⟨2,0x279893af24dc3d8ba68,0x110201000011,[.raw 2 0x35fdff5 22 0x13e02012a01290128012701261421141a461801af11]⟩,⟨2,0x6768579f2502af6b84e,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013802]⟩,⟨2,0x4d86b24dde1bf55183a,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13c02013802]⟩,⟨2,0x40fe03cd972202de4dc,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13c02013302]⟩,⟨2,0x2df8e13e1cc4cfbfc04,0x110101010021,[.raw 2 0x35dddfd 8 0x13e020404013502]⟩,⟨2,0x63e777d23ec8f4faf6a,0x110101010201,[.raw 2 0x35dddfd 8 0x136022404013502]⟩,⟨2,0x7bf154e666133ccaa7a,0x1001010101120,[.raw 2 0x1f7775f 8 0x13502013e020404]⟩,⟨2,0xaf0f577918d0a0d0fcc,0x10110201100,[.raw 2 0x3dd7f5f 25 0x137020a3e053d053b0a360a350a320a2306190213020d1415]⟩,⟨2,0x2f26904e42cdf6d7c22,0x110101200110,[.raw 2 0x35ddfd7 34 0x1aa3e6e3c6e3a0191355530232f01276a20181d0a19041504130e1001f01b012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10009.length) := [(0x785dd6f132f90f4707c,13,33),(0x303a4b3a89fc5a922310,13,45),(0x7d69bfa4fe13cb6aeb4,16,32),(0x16b64eb3a242055cde7a,16,46),(0x516424604653b7ff8da,16,60),(0x47c061aab2402dfce74,17,25),(0x6189c522e6e045eb49e,17,53),(0x10a76cc6bfda38e7e89e,17,62),(0xb25dc0092043f8ca45a,19,58),(0x4e74727bf1e560c11e,20,46),(0x25d5a332d0a6d62726c,20,60),(0x7823515a4e2b22c2e88,21,36),(0x27ea0f3198afed108280,22,36),(0x1bffe59b36a1f9b29544,22,60),(0x2dc87f09852fbb9780e4,23,35),(0x22f45afbb92335a1953a,23,44),(0x355a75c29814b64dc4e,23,62),(0xa489649de8ca8767000,24,34),(0x5043be951d53476e380,24,48),(0x965c337aa0151645d78,24,57),(0x1c7157ed2120fc188466,24,61),(0xed261d178c50222580e,24,62),(0xc2d92beae79fa92c220,25,32),(0x3a102b4b2e2c94d358,25,39),(0x2f71dbea40a4396e820c,25,44),(0xbdaec226f873cf06478,25,56),(0x1039edc588105b049552,25,59),(0x695550dc547736329c34,26,35),(0x89148e6cc6e994db5fa,26,60),(0x48936ffdbc6b7fb33da,27,62),(0x9e4a057091ec1788308,29,36),(0x27405abc5a56f510a93a,29,46),(0x1dcc4cbf029d956cf414,29,47),(0x22edcac7d986331a1072,29,51),(0x36098792e750a33efc8,29,58),(0x710606afe767d565f4,31,32),(0xfdd2779121be613e9fc,31,35),(0x60e7b3ad11647d05100,32,32),(0x4f5d803e7e68ffc4990,32,33),(0x231a25448f13705a48f8,32,36),(0x36567625a58d4f06e7a8,32,43),(0xded56ffa95b89ec5b46,32,44),(0x38b198ca58172ff68894,32,59),(0x313d4413525dc79e469c,33,36),(0xc9825fc91a7bfa8d38,33,39),(0xc71b20562fc8fa1ec66,33,44),(0xbf63fbf52359d91a07a,33,50),(0xd79ff8650b1712f834a,33,58),(0x7577f586c4082f706c4,33,60),(0x2308d8810124e9b21486,33,62),(0xdc9d993007ac0c679e,35,38),(0x84e5a7b45bf5546d44,38,44),(0x1123d163869e22adea1,38,53),(0x40fe873193b91fe917e,38,55),(0x32e3b7e9ddb19ae0408,39,46),(0xed40cf598445ea3c99,39,50),(0x5251e6e27dca777a144,39,53),(0x31cdf7555a70e8ee9c,39,58),(0xa2d7aa9f270f99a2b4,40,54),(0x1aa178cfff957045889,41,46),(0x8f4ac264613ad30586,42,58),(0x1391596524757c0e591f,43,44),(0xec446f4fe8cb3495f1e,43,55),(0x43405215b09d755630a2,44,44),(0xb516486938fbd343a352,47,52),(0x267f352175ee78e97847,47,54),(0x1616e4432a76cf7cd598,48,51),(0x164d698783520604f2dd,48,57),(0x161d567548394900d795,48,61),(0x934e5d9dfbeb69f0c50c,50,50),(0x374a89e6b825ee62ffc5,50,53),(0xdf2c8596f98797121a6,51,51),(0x8db230f6bcf80767565,53,53),(0x1ecdc8dd77d59bdfbc24,54,62),(0x4b7e6083d7f7e8beb7f0,55,55),(0x4879663e3383b3c94287,58,58),(0x128b776710d63f166d2,58,62)]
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
theorem conclusion : AffineWireTree.Solves t10009 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10009

namespace W113Vega13.C00.N10011
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10011
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10011.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x394f8ea41fc856880b14,0x1100200111100,[.raw 2 0x17ff55f 31 0x13202193d143c233a1e390f370f300a2f322c46240c1d0c1b021804175a1b]⟩,⟨2,0x184256c5f4cedcf10362,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202013902]⟩,⟨2,0x43b487b961eb5e27a40e,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,0x445e64f1418ec433a572,0x11011000211,[.raw 2 0x3d75ff5 33 0x2933d7d3c4b3632344b304b2c032702261e1d141b141a0a181e0e03901b013202]⟩,⟨2,0x745895b86a6c96ad7d0,0x211011000011,[.raw 2 0x3d75ff5 6 0x13902013202]⟩,⟨2,0x7195503e0a381aa30888,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x6ba3ffebf95e1bea51a0,0x11011002011,[.raw 2 0x3d75ff5 10 0x13c012e012c06013202]⟩,⟨2,0x9dbeed8f50c810717ba6,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13c0134013206013902]⟩,⟨2,0x161c6d5fa706b255629e,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013c0132012e06]⟩,⟨2,0x722b640a539279329510,0x1110010002111,[.raw 2 0x15f7fd5 10 0x132012e012c06013c02]⟩,⟨2,0x95b26826a5d8f6e2c8a,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013c02]⟩,⟨2,0x2bf4bbce1ec08b03bac0,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x1cc87f460aff67761528,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x3cabfc7f24bf2620fbae,0x110101010201,[.raw 2 0x35dddfd 8 0x136022404013502]⟩,⟨2,0x84a6b0dae53a2efc2992,0x1001010101210,[.raw 2 0x1f77777 8 0x135020136022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10011.length) := [(0x1c5b2f4b2e3659c22b9cc,7,29),(0x4de3f9ef389be76f5d0,13,13),(0x9feda71b639491cae3cc,13,34),(0x216dea5d065fa9886ce1c,13,35),(0x727d862c001e599b36,13,44),(0x197c61690349daec451b8,13,45),(0x5e289040bd51f14f9400,14,53),(0x1451ccc02280ce82c8334,15,34),(0x498c1fc778882ef4a4598,15,36),(0x4a4e716dd40deeffdcc6,15,44),(0x1524c73783f99757790,15,45),(0x1cac70cb64adcc5ba3ae,15,55),(0x18cd71cec73bac58ffea0,17,58),(0x6e67b008eda880843690,21,35),(0x57be63a8e09cf5445102,21,59),(0x26f6b3ff5dfedccd5ef6a,21,61),(0x3ebbf0493a0a4d362120,24,24),(0x2d628954cceeb09d440f8,24,34),(0x6d3cfa1b3c6b1ecb0fe,24,47),(0x17802f3a0fcac1890700,24,48),(0x3aaa18f0db45ed648910,24,51),(0x26fa20884fca6f1155aa,24,57),(0x33187b625b4153caa468,24,60),(0xd8113a8bc133ba3b7944,25,29),(0x1e94b990cefa834d37068,25,34),(0x3a8520688ee6dfb024cb8,25,44),(0x13190a34672402ca3d636,25,54),(0x18e4072f81e4439fadf1c,25,58),(0x5c77f715018271d282e8,25,61),(0x318661f55c98355ba24c4,26,36),(0x8e9f0c49c9a84b29070c,28,36),(0x254c0e670639db01a52c8,29,36),(0x12c6fe8ab44a9b0eacbf6,29,47),(0x7c1b4ca7d8c5ee992bae,29,51),(0x3291a9131c64225314e44,29,57),(0x6d9c6693400c36e3f694,31,34),(0x12fbd9516d531e72a6bdc,31,44),(0x71885a23b27a9decda4,32,32),(0xc5635d9da5e3a9cb62d4,32,35),(0x1b4a6ba08ffc0ec766d4,32,58),(0x16871747793067836b23e,32,59),(0x1163bad683775f9ea9b42,32,61),(0x173ddaad4dae05f3020e0,33,35),(0x418ffcdc27e688af6c91c,33,36),(0x133ad0eda0603f72b3cd6,33,44),(0x5dfe08399d80e68eb300,34,40),(0x37e3015994b5db20910,34,41),(0x2222ba1cabc3b0895734,35,40),(0x4229e77143bc3adc88a0,35,58),(0x6dcb939b04e06594d8a,38,44),(0x8b4b154e7c9db092163,38,60),(0x1424f25de04f1ab4f14a,39,48),(0x1e55fe3f925f93107dd7,39,53),(0x58b0d2fa47c8564112b,39,58),(0x8ba75b9fc55257ac9b6,39,60),(0x44973bf71156db112d6,39,61),(0x189cfec32242d07962bb,40,44),(0x2c5184c76d45a39a0b6b,40,60),(0x3b579fdf89f493e73060,40,61),(0x72b8861442ec1b14937,41,50),(0x241240f7ed62e908130e,41,61),(0x8950dfd2fa16f7476d,42,53),(0x22fb46fb33a154394cf,42,59),(0x25f82b0b54ebbc3c041ae,43,61),(0x101002de48947d4485c65,47,48),(0x223d50004e708e8f5a3f7,48,48),(0x309510b7d895ff559ea38,52,53),(0x1c577d516c99ba8adbf28,52,59),(0x64412e0da686426af103,53,58),(0x2e153fdb896d67d20ee54,54,59),(0x640c3af8c92d220e551c,55,55),(0x123541e0703f073b85d9e,55,60),(0x1f168773f2c24195abc90,56,61),(0x2a9b4e346217c11290def,58,59),(0x1ec2156678d8591c08557,58,60),(0x1210dd14c1a25dab8d70d,58,61),(0x20bf146083b37e8d7f5b6,59,61)]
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
theorem conclusion : AffineWireTree.Solves t10011 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10011

namespace W113Vega13.C00.N10014
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10014
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10014.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x616f3,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,45728,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,0x2ac9d,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202013902]⟩,⟨2,21249,0x2110010001111,[.raw 2 0x35f7f55 10 0x132012e012c06013a02]⟩,⟨2,18656,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013802]⟩,⟨2,44671,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013a02]⟩,⟨2,23905,0x110101010201,[.raw 2 0x35dddfd 8 0x136022404013502]⟩,⟨2,0x30bf0,0x1001010101210,[.raw 2 0x1f77777 8 0x135020136022404]⟩,⟨2,71776,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10014.length) := [(701,0,0),(3085,0,1),(2683,0,2),(1767,0,3),(2541,0,4),(2683,0,5),(1661,0,6),(4453,0,7),(2998,0,8),(2942,0,9),(2765,0,10),(2604,0,11),(1783,0,12),(793,1,1),(1702,1,2),(3640,1,3),(2962,1,4),(2432,1,5),(1930,1,6),(2692,1,7),(3091,1,8),(3097,1,9),(3134,1,10),(2467,1,11),(2056,1,12),(973,2,2),(2134,2,3),(1760,2,4),(3393,2,5),(4485,2,6),(3125,2,7),(2309,2,8),(2337,2,9),(4235,2,10),(1410,2,11),(869,2,12),(1056,3,3),(2376,3,4),(1709,3,5),(3299,3,6),(2539,3,7),(3047,3,8),(3071,3,9),(2835,3,10),(2748,3,11),(2949,3,12),(1249,4,4),(2214,4,5),(2703,4,6),(2812,4,7),(2980,4,8),(2905,4,9),(3122,4,10),(2563,4,11),(2284,4,12),(0x2a1be0,4,36),(0x8ad24,4,44),(2074,5,5),(3299,5,6),(3250,5,7),(1567,5,8),(1589,5,9),(2739,5,10),(2010,5,11),(2186,5,12),(958,6,6),(2653,6,7),(2046,6,8),(2032,6,9),(2406,6,10),(2677,6,11),(3483,6,12),(748,7,7),(1987,7,8),(2019,7,9),(1583,7,10),(2884,7,11),(3190,7,12),(1678,8,8),(3335,8,9),(1829,8,10),(3406,8,11),(3065,8,12),(1693,9,9),(1831,9,10),(3390,9,11),(3081,9,12),(779,10,10),(3177,10,11),(4659,10,12),(1281,11,11),(1652,11,12),(0x7ed52,11,48),(883,12,12),(15510,14,60),(0x7e72a,15,36),(2150,21,36),(0x1ec35,24,34),(0x78919,24,35),(0x23855,24,44),(0x31f12,24,48),(0x27755,24,59),(0x1de5b,25,29),(0x8b851,25,52),(2,25,55),(0x101b4e,29,46),(0x3fb98,29,58),(84455,29,63),(0x1ab666,32,36),(27825,32,44),(0x65894,33,36),(0x2e430,33,46),(0xd323a,33,57),(0xe47fc,34,36),(0x13dfa0,34,63),(0xc1c21,35,46),(0x1d383a,35,52),(0xe4a7f,35,54),(0x191d3,35,55),(5112,36,41),(0x187220,36,49),(0x1a3028,36,50),(0x454360,36,52),(0xebc9d,36,54),(0x2f4a3,36,58),(0xb3b05,36,62),(645,38,48),(27531,39,48),(27943,40,48),(0x18dfc,43,44),(0x31062,43,55),(0x165d4a,44,46),(0x25e76,44,47),(0xb7c96,44,52),(0x8aef6,44,54),(0x122daf,44,55),(0x1440c3,44,58),(0xb2215,44,63),(0x9d9ce,45,62),(0x4ad18,46,46),(0x859b7,46,48),(0xf58b2,46,52),(0x169c7e,46,55),(0x22ee1,46,59),(0x24e8c,46,62),(0x11e22b,48,50),(0xb8307,48,55),(0xec466,48,58),(0x40bd0,52,53),(0x5f6a3,52,57),(0x929f7,52,60),(0xa65cb,53,54),(0x2cd9f,54,60),(0x66d2f,55,59),(0x5915e,57,60),(0xc0641,58,60),(0x877d7,58,62),(0x5f1a5,59,60),(52300,59,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(434,![3,-24,-18,11,18,17,15,8,-24,-24,40,-23,6]),(1169,![7,-3,-16,-34,5,10,40,-10,11,11,-9,-16,-40]),(325,![34,-40,-5,27,14,21,-22,5,-14,-14,7,-4,-13]),(827,![1,8,-9,1,16,-18,-40,15,19,19,-13,20,-10]),(292,![7,7,24,9,25,2,-5,-21,-14,-14,-33,19,40]),(319,![34,-9,-6,8,-8,9,38,-40,-13,-13,4,-9,8]),(43856,![1,1,3,1,0,0,-2,-3,0,0,-4,3,2]),(579,![10,9,33,8,0,-4,-24,-28,3,3,-40,25,25]),(37695,![2,-3,-3,3,4,3,-4,1,-1,-1,-1,0,1]),(594,![20,-31,-32,28,40,33,-39,9,-14,-14,-8,-4,11]),(5149,![12,1,-22,-8,0,-3,40,-9,-9,-9,19,-10,0]),(386,![1,15,-40,-12,-7,-20,-24,38,20,20,22,-17,-20]),(172,![11,-40,-21,33,28,18,-19,3,-9,-9,16,-11,2]),(44,![16,-9,20,-29,-13,40,0,29,-19,-19,-2,-14,-37])]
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
theorem conclusion : AffineWireTree.Solves t10014 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10014

namespace W113Vega13.C00.N10015
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10015
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10015.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x14aa779fabc007f1772,0x211011000011,[.raw 2 0x3d75ff5 6 0x13902013202]⟩,⟨2,0x10d45ab28cd5ea00d3ec,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x96b7868432fa3d479a,0x11011000211,[.raw 2 0x3d75ff5 10 0x13c0134012e06013202]⟩,⟨2,0x1116fdcab6b043926e5a,0x120100111100,[.raw 2 0x37df55f 27 0x143f0f3e05360a2d0f2c02210a20021d0218040f0a042d17012b02]⟩,⟨2,0x7a7c557617b38ae2a,0x11011200011,[.raw 2 0x3d75ff5 29 0x143f0f3c0f3b283919370a30142c0a20041d1819041608154b19013202]⟩,⟨2,0x964c2aef44be0a0ba68,0x112011000011,[.raw 2 0x35f5ff5 10 0x13902013c0134013206]⟩,⟨2,0x1531675bd114c73cee96,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13c0134013206013902]⟩,⟨2,0x1b1ab153f9775eb8d4e,0x1021011000011,[.raw 2 0x1f75ff5 27 0x12b02143f0f3e05360a2d0f2c02210a20021d0218040f0a042d17]⟩,⟨2,0xd1840fc13cc7b030bc,0x210011000111,[.raw 2 0x3df5fd5 6 0x12e02013d02]⟩,⟨2,0x13b56c6db85cfd494fca,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013802]⟩,⟨2,0x1ab04474a056858561a,0x110011000211,[.raw 2 0x35f5ff5 10 0x12e02013c0134013206]⟩,⟨2,0x237d6c99fa64aa4fb04,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013a02]⟩,⟨2,0xb26b4e69b9601591e56,0x1001010211001,[.raw 2 0x1f77d7d 25 0x12d02233f053b0a3a05350a2e01270a2102200a1914012815]⟩,⟨2,0xc464f257a91d854e100,0x1001210110100,[.raw 2 0x1f775df 30 0x463f1e361e341e321e2f012946240e1d28195c180e0e020d01c319013b02]⟩,⟨2,0xd5f424f37b5772875dc,0x1001010101210,[.raw 2 0x1f77777 8 0x135020136022404]⟩,⟨2,0x1c9aa12c048960e84636,0x110201001011,[.raw 2 0x35fdf75 30 0x13b02463f1e361e341e321e2f012946240e1d28195c180e0e020d01c319]⟩,⟨2,0xc4aea8dc03ff776b9d6,0x1021011010011,[.raw 2 0x1f75df5 10 0x12b020404013f020304]⟩,⟨2,0x153b0b3f14b27995ad0,0x110100201110,[.raw 2 0x35dff57 29 0x2d3f283e0f3b05351e2c012706210620061904164615013a012e012d06]⟩,⟨2,0x7ca1f48d1895880ce0,0x110101200110,[.raw 2 0x35ddfd7 25 0x233f053b0a3a05350a2e01270a2102200a1914012815012d02]⟩,⟨2,0x1a2991a49e0d797b8056,0x110100201100,[.raw 2 0x35dff5f 24 0x13f020304012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10015.length) := [(0xc97d3a015aa10f61ac0,13,29),(0x14d1806908cbec390144,13,44),(0x6a8d474e3bb3fadfe90,13,54),(0x4889667cecb68388690,13,59),(0x18495f0db6f8da807c0,13,63),(0x49f193ee3c17bf0546c,14,50),(0x1db00f51ac633db8396a,14,53),(0x22565f326867ed309d88,15,36),(0x174f2ed7b154377e7d64,15,44),(0x8b16dada20834a78d12,15,50),(0x2c51b0a98537d42c880,16,54),(0x45b6927353b1da8354a,17,53),(0x2ae56e7440952c285a6,17,58),(0x2df5081a77eb0c12638,17,63),(0x149967b73dea50bf4470,21,36),(0x5c66fcbf8614f135a8c,21,46),(0x883a1cef1670778acba,22,46),(0x151839e3471ff32697fc,24,24),(0xf9870ea3568bcabff56,24,44),(0x1b9b95e373e6e511b64,24,46),(0x2f32809bdd8a41f50ea2,25,43),(0x37e59613f448964e7a2e,25,48),(0xe5257cdf01ca2ff977e,25,49),(0x3ccc519501ce907f5d50,25,54),(0xb3bd21cd379b2ac1d9c,25,55),(0x18da318ec4195863e65e,25,58),(0x533a6c7191d963af0e44,25,59),(0x2223fce71435fdd5884e,25,60),(0xb6c364f30f7eb8997a50,26,36),(0x27a5f9951a6e9c315d36,26,50),(0x176c15dcf5b758b9ac,29,47),(0x179be9c7eb5a34229a0,29,61),(0x1d9dc3ac6228b885557a,30,63),(0x546172aa4d70b6e43e4,31,52),(0x5a4452086b81af1de6e8,31,63),(0xa65d54da54c4b0164c0,32,32),(0xdc11fb095522ac65fb0,32,35),(0x11d4338e48a3b1c3d4f4,32,59),(0x814c03926161153319a,32,63),(0x60194233e379c02ebb54,33,35),(0x5b8f1ea6ccf9abf807ec,33,36),(0x58cbb0aa7c4a35e04c,33,38),(0x10e6361ec47870b3d48,33,39),(0x553fe6144c745756f2,33,40),(0xf06c6d9afac36ce9c9c,33,44),(0x1764b9d47e708baedf06,33,58),(0x7525ce97ba7214767982,33,59),(0x2b8ca4ddfe59cdf3858,36,40),(0xde4ab33181367dc20e,38,52),(0xd24003dbaf4e000178,38,62),(0xf7ad28820a6e2c47e6,38,63),(0x6240f86104c933973c1,39,52),(0x3d05239d404c0764c12,40,44),(0xf968ae5c06f6066f07,40,52),(0x3e56f783f119e637cd8,40,63),(0x59f09904fc114e65ba,42,46),(0x24bf3831b0855f6ede61,44,45),(0x247e527ba65d26d97d18,44,54),(0x4feb381240be65e9d9f7,45,45),(0xe35c5c106a89e153b01a,46,52),(0xdc15dd918e06d09556c,47,48),(0x3fb5d0aa3226521a6592,50,50),(0x61ef72ba9a40c6e071d3,50,54),(0x9b5f2965405e2dbfdc4,50,63),(0x47bb8ea64667d25591ec,51,63),(0x59116a0500c42038a694,53,53),(0x4a065a96a6b0fd33dcc2,53,58),(0x5c0cb388d970e254dbf3,55,55),(0x7c3e2d1f2b3fd912c83e,58,58),(0x107ad974240c887f328f,58,59),(0x15dcff5972c7bbd1ae61,58,60),(0x36fb9aa7991d3cdf988e,61,62)]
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
theorem conclusion : AffineWireTree.Solves t10015 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10015

namespace W113Vega13.C00.N10016
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10016
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10016.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x161534c95d7f12,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0xcdbc78579be,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,0xf15b314f9a1ce,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202013902]⟩,⟨2,0x174e21cb0f5f0,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13c0134013206013902]⟩,⟨2,0x41802d8c8dfd2,0x1001010110102,[.raw 2 0x1f775df 12 0x13e01320130020408013b02]⟩,⟨2,0x158a9785b72c00,0x1001010101210,[.raw 2 0x1f77777 8 0x135020136022404]⟩,⟨2,0x2e2a0240bcfec,0x110101010201,[.raw 2 0x35dddfd 8 0x136022404013502]⟩,⟨2,0x3abf1a6aff70c,0x110011000211,[.raw 2 0x35f5ff5 10 0x12e02013c0134013206]⟩,⟨2,0xac57292fa0a,0x1100100111200,[.raw 2 0x17df57f 10 0x13202013c0134012e06]⟩,⟨2,0x43ec4cdb986ce,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10016.length) := [(0x478b036b732080,4,44),(0x1c8cd95aec630,13,13),(0x104b8ca75633f0,13,44),(0x1bd907cf461d8,13,45),(0xed7d255c4280,13,55),(0x3e3ef8920b8bd4,15,36),(0xa8843b523c400,16,46),(0xd33dc84aab83c,22,36),(0x352b903b52b968,24,34),(0xa8df5d92d0f0c,24,35),(0x792bc5545206c,24,44),(0x25eb967feba358,24,57),(0xfcf2d03b9928c,25,29),(0x4512382c361d0,25,32),(0x4a35dd52444,25,33),(0x62699fac8c0ec,25,34),(0x395f9b2b22d440,25,35),(0x4a323eb3faf21c,25,36),(0x68ad8515da704,25,44),(0x310742d50e3ee,25,50),(0xf419aad227e26,25,52),(0x1a39215dccf534,25,54),(0x28a5fa9336fa18,26,36),(0x7a4471f80dc54,29,46),(0x2d88605b55f7dc,29,47),(0x48c045069c9c4,29,57),(0x7fd237449ab82,29,60),(0x621409fb65e7f0,32,35),(0xa0efe3f7428080,32,36),(0x6b715b37fa95a,32,46),(0xdbed502e9b562,32,53),(0x12008ca5545ef4,32,62),(0x4d35c6faae2e34,33,35),(0x54a961c3f7d104,33,36),(0x8934d02fa70fe,33,59),(0x3c84649c7faa5a,33,62),(0x939d16531ec072,34,45),(0x1422a60a935e90,34,46),(0x7467d47763bfa0,35,52),(0x432c06a45f3830,35,54),(0x12af3916569c84e,35,62),(0x7374a8fbd9dca8,36,49),(0xb010d46affc1f2,36,52),(0x12112a605b950c,36,54),(0xb31fa2a9fcb40c,36,62),(0x10a5a771ff19f4,44,47),(0x1d382ea877fa20,45,45),(0x137d6824b77588,46,50),(0x56b98118425e5b,46,52),(0x88ff58fff9133,46,55),(0x60c74c1e36d7a5,46,59),(0x38294730e46e6,46,61),(0x730811b5062c9,47,47),(0x4e401a6013899b,47,48),(0x308e66cb71dcc,47,55),(0x445902fc5721e,47,61),(0x253834cb40af35,48,48),(0x80ea264060c21f,48,50),(0x2117047b197ec4,48,51),(0x30478b07c68bf8,48,53),(0x1613bb0338f05d,48,61),(0x3c3889f0853cdb,48,62),(0x930d268e15b143,50,50),(0x467ddf0a389f8e,50,53),(0x112d884e473cd,50,59),(0x3b740de28b7299,52,53),(0x265bb58251ef0,52,60),(0x6b323820e78ab,52,62),(0x2e8f124e44fc91,53,53),(0x34b7db2e56e50,53,54),(0x5fc9d09343e12f,53,58),(0x6d8ea93b17a864,53,62),(0x2e6718a678e656,54,59),(0x1c916d55988305,55,55),(0x14eebe7203debc,55,57),(0x1c64e10ed514f5,55,62),(0x2403adf847e9fb,58,58),(0x9ec6f955a426d,58,59),(0x2aff26d8f951a4,58,62),(0x25be4f3e6a18b1,59,60),(0x1646f8ab9be6f4,59,62),(0x41f3369e836440,62,62)]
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
theorem conclusion : AffineWireTree.Solves t10016 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10016

namespace W113Vega13.C00.N10018
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10018
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10018.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x4058f,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x1ef47,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,80318,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13402013302]⟩,⟨2,79167,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x24773,0x1001200111001,[.raw 2 0x1f7f57d 6 0x13102012f02]⟩,⟨2,29270,0x110211000110,[.raw 2 0x35f5fd7 6 0x12f02013102]⟩,⟨2,20967,0x1001010101210,[.raw 2 0x1f77777 8 0x135020136022404]⟩,⟨2,46009,0x110110101120,[.raw 2 0x35d775f 10 0x12f0222020306013802]⟩,⟨2,0x31f04,0x1001001010021,[.raw 2 0x1f7ddfd 10 0x13802012f0222020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10018.length) := [(36879,0,0),(73544,0,1),(73916,0,2),(74021,0,3),(74705,0,4),(74766,0,5),(74024,0,6),(74840,0,7),(74299,0,8),(74345,0,9),(73987,0,10),(73268,0,11),(74824,0,12),(37383,1,1),(73757,1,2),(74946,1,3),(73951,1,4),(74641,1,5),(74492,1,6),(74157,1,7),(74299,1,8),(74301,1,9),(73523,1,10),(73928,1,11),(74139,1,12),(36848,2,2),(73990,2,3),(74558,2,4),(74797,2,5),(74587,2,6),(74684,2,7),(74108,2,8),(74137,2,9),(74668,2,10),(73272,2,11),(74184,2,12),(37390,3,3),(73707,3,4),(74351,3,5),(74800,3,6),(73820,3,7),(74038,3,8),(74043,3,9),(74155,3,10),(74315,3,11),(73596,3,12),(37155,4,4),(73761,4,5),(73928,4,6),(74193,4,7),(74133,4,8),(74205,4,9),(74577,4,10),(74502,4,11),(74308,4,12),(36678,5,5),(73805,5,6),(73568,5,7),(74322,5,8),(74305,5,9),(73973,5,10),(75546,5,11),(74119,5,12),(36671,6,6),(73897,6,7),(74705,6,8),(74683,6,9),(72863,6,10),(75183,6,11),(74925,6,12),(36982,7,7),(74174,7,8),(74120,7,9),(74502,7,10),(74880,7,11),(74075,7,12),(36955,8,8),(73924,8,9),(74856,8,10),(73946,8,11),(73693,8,12),(36946,9,9),(74825,9,10),(73953,9,11),(73644,9,12),(36478,10,10),(74633,10,11),(75627,10,12),(36221,11,11),(73965,11,12),(0x1368e1,11,34),(36615,12,12),(0x62d91,13,56),(0x3c3dd,14,44),(28637,14,48),(45301,15,36),(0x90ec6,15,44),(0x2191a,15,48),(0x1b59c,18,24),(0x1dd85,18,29),(0x7099e,18,34),(0x3ea63,20,36),(40645,21,44),(0x27c97,21,48),(0x3e5c3,21,56),(9116,23,29),(0xe09e5,24,34),(0x32341,24,36),(0x60d99,24,44),(67674,24,45),(0x346c9,24,48),(0x19731,24,51),(0x53e34,24,55),(11349,25,44),(0x3a5b6,26,36),(0x1ebc5,28,36),(31475,28,56),(10698,29,31),(0x35c7c,29,35),(0x4c5e1,29,36),(7379,29,40),(45375,29,45),(0x52600,29,46),(39311,29,53),(0x33d68,29,56),(50745,31,32),(0x6112b,31,34),(73978,32,32),(0x31dfe,32,36),(5158,32,39),(0x18ee0a,32,43),(0x3e5df,32,47),(0x602a4,32,48),(84081,32,54),(0x93c97,34,36),(0x7a9b6,34,45),(0x84925,34,55),(0x18f774,35,44),(0x653b6,35,52),(0x2006e7,36,44),(0x32b09,36,49),(0xe39a9,36,52),(0xa5dc0,36,54),(0x8ec68,37,48),(0x5187f,37,56),(34634,39,48),(5825,39,51),(7474,40,44),(4886,42,44),(0x29404c,43,44),(0x80ba5,43,47),(0xd7b4f,43,48),(0x67c73,43,56),(98778,44,45),(0xba291,44,46),(0xc6105,44,56),(0x41ea9,45,45),(0x38d2f,45,49),(0x6ec35,45,50),(0xda457,45,54),(0xadf50,45,56),(51757,46,54),(0x4421d,47,48),(0xeeac1,48,52),(0xaab68,48,56),(0xb38f2,49,56),(0xe424e,50,50),(0x1a7d3,51,51),(0xfc771,54,56),(0x8cad3,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1496,![11,4,21,5,-6,-26,-32,-12,13,13,-29,40,20]),(888,![20,-40,14,-40,25,-10,-20,17,0,0,26,-7,17]),(376,![34,20,14,-14,-14,-27,17,-23,-16,-16,40,28,-39])]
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
theorem conclusion : AffineWireTree.Solves t10018 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10018

namespace W113Vega13.C00.N10023
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10023
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10023.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2b6eb,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x2a0e7,0x1001010200110,[.raw 2 0x1f77fd7 19 0x13c02053b052d14240a230220021f061c140f]⟩,⟨2,72187,0x1001010100210,[.raw 2 0x1f777f7 10 0x13c0201360224020306]⟩,⟨2,0x25890,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,25001,0x110211000110,[.raw 2 0x35f5fd7 6 0x12f02013102]⟩,⟨2,0x26e8e,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,73806,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13402013302]⟩,⟨2,32188,0x110011000112,[.raw 2 0x35f5fd7 6 0x12e02013102]⟩,⟨2,6787,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13102012e02]⟩,⟨2,47790,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13702013802]⟩,⟨2,78959,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13a02013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10023.length) := [(8069,0,0),(15796,0,1),(16073,0,2),(16488,0,3),(16457,0,4),(16360,0,5),(15784,0,6),(16360,0,7),(16337,0,8),(16337,0,9),(16162,0,10),(16366,0,11),(16238,0,12),(7918,1,1),(15992,1,2),(17015,1,3),(16471,1,4),(16477,1,5),(16398,1,6),(16075,1,7),(16330,1,8),(16264,1,9),(16140,1,10),(15826,1,11),(16349,1,12),(8469,2,2),(17522,2,3),(16760,2,4),(16274,2,5),(15864,2,6),(16261,2,7),(15327,2,8),(15321,2,9),(16122,2,10),(16653,2,11),(16760,2,12),(8303,3,3),(16077,3,4),(15894,3,5),(16433,3,6),(16065,3,7),(14885,3,8),(14973,3,9),(16187,3,10),(16674,3,11),(16592,3,12),(0x191d56,3,47),(67204,3,56),(0x42776,3,59),(8104,4,4),(16023,4,5),(15979,4,6),(16297,4,7),(15725,4,8),(15733,4,9),(16221,4,10),(16693,4,11),(16295,4,12),(8048,5,5),(16347,5,6),(16187,5,7),(16158,5,8),(16174,5,9),(16235,5,10),(16246,5,11),(16144,5,12),(8587,6,6),(15833,6,7),(16519,6,8),(16525,6,9),(16160,6,10),(15314,6,11),(16147,6,12),(71397,6,29),(8183,7,7),(16193,7,8),(16171,7,9),(16203,7,10),(16548,7,11),(16203,7,12),(8591,8,8),(17248,8,9),(16332,8,10),(15684,8,11),(15670,8,12),(8589,9,9),(16342,9,10),(15742,9,11),(15622,9,12),(8082,10,10),(16188,10,11),(16185,10,12),(8477,11,11),(16516,11,12),(0x47cf6,11,24),(0x204b47,11,50),(0x849e4,11,55),(8205,12,12),(99603,13,55),(0x38fe0,14,44),(0x23337,15,44),(0x2ba71,16,36),(0x1ec0b,18,29),(0x20b92,22,36),(0x1087da,24,34),(0x51d55,24,45),(0x404a1,24,50),(0x618aa,24,55),(0x3ce18,24,59),(93606,25,44),(0x25ca6,26,36),(0x49fa3,27,36),(0x42586,29,43),(0x2eb3a,29,45),(0x4ddf7,29,46),(6430,29,50),(0x2f426,29,60),(0xbbc0a,31,36),(30510,31,47),(13558,31,56),(74711,31,59),(0x8ec64,31,60),(0x197bb3,32,43),(20062,32,46),(0x27517,32,58),(64377,33,36),(319,33,40),(0x2bccc,33,45),(0x503d8,33,60),(0x5979a,35,44),(0xa8a63,35,54),(0x1e631,35,58),(0x2871f,36,44),(65680,36,48),(0x17882a,36,50),(0x1d1305,36,52),(0xa2947,36,53),(0x21cf8f,36,54),(0x15150d,36,56),(65292,38,48),(8841,40,48),(12766,41,44),(92607,43,43),(0x117d9a,43,44),(0x8277c,43,48),(0x24592c,43,58),(0x1482d1,43,60),(0x39ec1,44,45),(0x14d79c,44,46),(0xa7ce5,44,52),(0x2ad5e,44,57),(94113,44,59),(0x4fefe,44,60),(0x219fd,46,48),(0xdd805,46,54),(0x51dd5,48,60),(0x1552c5,49,58),(0x442a2,49,59),(43059,50,50),(8811,50,55),(0x41934,54,59),(0x5d1d6,55,55),(0x7331e,55,60),(0x1b097,58,59),(50730,58,60),(0x197c32,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(13573,![1,-2,0,-2,1,0,-4,2,1,1,0,3,0]),(699,![14,-16,-4,-20,9,-2,-40,17,7,7,2,28,-4]),(56639,![2,-4,-1,-3,1,4,1,1,-3,-3,4,-4,1]),(568,![2,1,37,37,15,-2,-15,3,-40,-40,-3,25,19]),(2316,![20,33,19,-40,-20,-15,10,-3,-13,-13,3,11,-7])]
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
theorem conclusion : AffineWireTree.Solves t10023 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10023

namespace W113Vega13.C00.N10025
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10025
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10025.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xaa375c8ad84b482c5cf2734,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x4f08b051912fec4c9651cd06,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13402013302]⟩,⟨2,0xe598f7b793c635f7573e438,0x1001010121000,[.raw 2 0x1f7777f 36 0x13d0205a33b01e13603c23001e12f0e2a0129058a2402ca215a2001821d01e61809e217]⟩,⟨2,0x3efb18110c256bd41d179d54,0x1001020111000,[.raw 2 0x1f7f57f 21 0x13d023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,0xf9ab6f2026f4448afc24bd2,0x110021000111,[.raw 2 0x35fdfd5 33 0x12e0202c53d01af33193001c82c07290128022704a6241e1d01b4180a1205d517]⟩,⟨2,0x10aef336b37936ffe55aecfe,0x1001010102110,[.raw 2 0x1f777d7 6 0x13502013c02]⟩,⟨2,0x16e1875c0b57a18c2daa37d4,0x1011021000011,[.raw 2 0x1d7dff5 14 0x12b02013d013c01320130012f0a]⟩,⟨2,0x1bb36a5f71ec9b5993d37d7a,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,0xeb60b3e172170611d7ac0d0,0x1001010101120,[.raw 2 0x1f7775f 25 0x135020a3d053c143b0a30052e322402210220021e0e1d3215]⟩,⟨2,0xb2f965a99b71fbdaefc98bc,0x110101012001,[.raw 2 0x35dddfd 6 0x13c02013502]⟩,⟨2,0x3256256434eeac486f9bd00e,0x110101011002,[.raw 2 0x35ddd7f 8 0x13c020130020c04]⟩,⟨2,0x118b2e9471205fd134af5cca,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x17b4b557103ea9897fc66248,0x1001200111001,[.raw 2 0x1f7f57d 6 0x13102012f02]⟩,⟨2,0x1288c628acbe19a59e8f8926,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13102012e02]⟩,⟨2,0x1196535ac90cbe61cd432efc,0x1101001020011,[.raw 2 0x177dff5 25 0x137020f3d0a3c05390a340a30052f14240620021d02180f15]⟩,⟨2,0x9639f730a11a70b4b644ce8,0x1010010200111,[.raw 2 0x1df7fd5 10 0x1340224022306013302]⟩,⟨2,0xac2982ef14aa50821f88eb6,0x110101020011,[.raw 2 0x35ddff5 27 0xa3d053c143b0a30052e322402210220021e0e1d3215013d020204]⟩,⟨2,0x1a336a7354e1fd68bb58a2b8,0x110101010021,[.raw 2 0x35dddfd 25 0xa3d053c143b0a30052e322402210220021e0e1d3215013502]⟩,⟨2,0xba959567d349066ff86238,0x1010210000111,[.raw 2 0x1df7fd5 8 0x134022404013302]⟩,⟨2,0x1ef337d35d68a6e8f6efb870,0x210110101100,[.raw 2 0x3dd775f 6 0x13802013702]⟩,⟨2,0xa6d3c8cc296039c684a8d90,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13702013802]⟩,⟨2,0x43c137142d2e662b2898ac,0x110120101100,[.raw 2 0x35df75f 6 0x13802013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10025.length) := [(0x3e3dd14cdff6c7b926795a46,14,57),(0xe339f0b914a8b6e2a0343b4,16,44),(0x5b480489007455c400307856,16,50),(0x1cd2a108eb4cec78fbfee62,17,39),(0x61ef8b99cf28374323ca5b1e,17,59),(0x2b38f9ccca0557f833493108,17,61),(0x1eb867a125045bc424826ebc,18,29),(0x7dc865c73c93954a4fefeff8,18,36),(0x3f47c2565efd44f6068e5228,18,61),(0x65af23d2c15239e51e321e6c,19,55),(0x5717cb6d37199423e0c8baa0,20,36),(0x88ab36a105f93622012ee3ca,21,43),(0x3a4c77b5c4b4189052bd2bc6,21,48),(0x231850fd35c578aefd9c7472,21,57),(0x1737b9a0165fa7790e489138,22,46),(0x38217ed35b388b7075a38bb6,22,48),(0x365c0dc2bfd8917e1d9071a8,22,57),(0x88726164831dab53f4b31262,22,59),(0x62752b895bb3872661d780e8,23,36),(0x54bcbaec0d5495b4ef9b7e8c,24,50),(0x366fd39331dbb61c2bd439de,24,59),(0xaa3ac4c2a6a666dbb360b8,25,29),(0x110ef5d26b8900a661aca96,25,39),(0x1a659c51fdead2a360f8c06e,25,49),(0x65edce731402c3b03e7e7bca,26,50),(0xe1be577d0f0eec2b439239fa,26,61),(0x16a45f01118b762cd61056dc4,28,36),(0x32920abaf0bc8cfdc556ab94,28,61),(0xcf77d92fc8b2ab44a4ff2a,29,42),(0x23db8b9766b9d15c1cfc1fe8,29,43),(0x102ea77d0495d4a233424b2,29,55),(0x133aa6bfcb852427f5450060,30,48),(0x2f16323878db3187dd7b8960,30,61),(0x58bdd2508e2f33162ac3674c,31,35),(0x3baae064602b2773043cff96,31,44),(0xb65747834b3274086b082bc0,31,56),(0x12241e61c089b1710175da298,31,59),(0x90f157beeab667bdf5d3fa,32,40),(0x950f741e33c8548afa29be,32,42),(0x6d823827f199395c13f53f38,32,43),(0x25f87228a222819a47f697e,32,48),(0x10eed98cb3526ab0f5ea4a954,33,36),(0x12720c8325a29a6e1c425134,33,61),(0x5cec2faf9267b89445eef2,35,38),(0x8a9196fea3a807e89c93c6c,36,38),(0x36d6e0269bee2a702b1dd774,36,39),(0x664893755e2c465a30bfaa0,36,40),(0xf49e562238ccdbb961320c5,38,48),(0x5aae6bc0807c4b4fdb6cbf,39,39),(0x9ab5861ddc5896a1622c209,39,47),(0xd2e382923017a4151e6176b,39,48),(0x5870ca4406793d386282215,39,51),(0x7433e8c8465d35ea77e9351,40,60),(0x14070f4f48141e1f6742f02a,40,61),(0xa5c1726ebf4712dd60e0912,41,48),(0x7a41fa108d0c3dc2dcbdb36,41,49),(0x772f072febbbab727fd6c96,42,48),(0x15dc297b324e8ba3970735e,42,52),(0x10d70d20a46611be553f8875,42,54),(0x994947fd624c78b62831082,42,61),(0x1b8504525b7fd03ce8b2bfd4,44,59),(0x16c7561573e7febbea497a29,46,56),(0x1a0b1437b09da5eea99437b4,49,59),(0x8e030ae130ec5ed1ffe554cd,50,50),(0x9ff944f21b13cfcf0657cbd3,51,51),(0xae554d4252674f680c26bdab,52,52),(0x26e43651e58f0c19dfcad99e,52,59),(0x443ca148dc6cb8b9d5ceb886,54,59),(0x120b16af8270ce881410eab8b,55,55),(0x38acde5a52065106b3687da2,56,56)]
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
theorem conclusion : AffineWireTree.Solves t10025 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10025

namespace W113Vega13.C00.N10026
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10026
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10026.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x49f28,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x1b2df,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,78849,0x110101000112,[.raw 2 0x35ddfd7 6 0x13d02012d02]⟩,⟨2,0x270bc,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013d02]⟩,⟨2,68600,0x210110101100,[.raw 2 0x3dd775f 6 0x13802013702]⟩,⟨2,39322,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13a02013802]⟩,⟨2,57453,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13702013802]⟩,⟨2,59114,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13402013302]⟩,⟨2,0x1de94,0x1001010102110,[.raw 2 0x1f777d7 6 0x13502013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10026.length) := [(21836,0,0),(42496,0,1),(42029,0,2),(42060,0,3),(42588,0,4),(41706,0,5),(42372,0,6),(42611,0,7),(43040,0,8),(41486,0,9),(43071,0,10),(42541,0,11),(42118,0,12),(21712,1,1),(43556,1,2),(41287,1,3),(42144,1,4),(41313,1,5),(42570,1,6),(41538,1,7),(42924,1,8),(42872,1,9),(42263,1,10),(42613,1,11),(43321,1,12),(22467,2,2),(40610,2,3),(42091,2,4),(41664,2,5),(42186,2,6),(41713,2,7),(41794,2,8),(42883,2,9),(42191,2,10),(43202,2,11),(43032,2,12),(22602,3,3),(43042,3,4),(43712,3,5),(41805,3,6),(43157,3,7),(42385,3,8),(42850,3,9),(41838,3,10),(42643,3,11),(42132,3,12),(21184,4,4),(42680,4,5),(42025,4,6),(43063,4,7),(43041,4,8),(41740,4,9),(42745,4,10),(42262,4,11),(42118,4,12),(22641,5,5),(42657,5,6),(43259,5,7),(41669,5,8),(42948,5,9),(41620,5,10),(41627,5,11),(40916,5,12),(22031,6,6),(42488,6,7),(42653,6,8),(41791,6,9),(43725,6,10),(40503,6,11),(42407,6,12),(0x140831,6,44),(21619,7,7),(40754,7,8),(42263,7,9),(42893,7,10),(43214,7,11),(41753,7,12),(21717,8,8),(44181,8,9),(40715,8,10),(42894,8,11),(43125,8,12),(21710,9,9),(40991,9,10),(42036,9,11),(42858,9,12),(22503,10,10),(42154,10,11),(42582,10,12),(22161,11,11),(42681,11,12),(0x60a53,11,24),(22016,12,12),(0x224d72,12,48),(75660,13,53),(56512,14,48),(56748,17,55),(9388,18,29),(4507,23,29),(0x3b0b3,24,34),(0xb8c1d,24,35),(0x81b7c,24,36),(0xebe44,24,44),(91331,24,47),(53416,24,48),(0x1b762,24,51),(6164,24,53),(0x3d250,24,55),(44820,25,32),(0x7261e,29,43),(0x53086,29,46),(0x6b0c6,32,36),(0xcb8ab,32,43),(0x22329,32,46),(41908,32,47),(0x538c7,32,48),(0x1f0742,34,36),(0x1687d6,34,45),(0x27683,34,50),(0x1a704,34,51),(0x22515a,34,53),(0x3ea9e6,35,44),(0x56bff,35,48),(0x65c1b,35,53),(0x125dbd,35,58),(0x294a70,35,60),(0x338295,36,44),(0xd86e3,36,48),(0x2dc7e8,36,50),(0x2dfe0d,36,54),(0x213ad8,36,56),(0x273dd,36,60),(26933,38,48),(18667,39,46),(2324,39,47),(21552,39,58),(25638,42,48),(0x16ce95,43,44),(0x4b610,43,46),(0xa873c,43,48),(0x1a0e9,43,54),(0xcd726,43,58),(0x67d8f,43,59),(38864,44,45),(0x17a003,44,46),(0x3685f,44,53),(52808,44,58),(0x2f7cc,45,51),(0xa109f,46,57),(0x70315,47,48),(0x4cd4f,47,49),(0x61531,47,61),(0x30d45,48,52),(17580,48,57),(0x3a758,49,55),(0x128979,49,58),(0x54cd3,50,50),(0x73358,50,51),(0x5bbf4,53,53),(0x31025,53,55),(0x7a3b1,53,58),(0x32daa,55,55),(89458,56,56),(0xfcd94,58,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(727,![4,-3,-2,0,-1,-11,-28,15,4,3,-11,40,2]),(299,![16,-39,-40,38,20,36,-2,37,-36,-30,23,3,-40]),(2082,![12,2,-33,21,2,-40,7,-2,18,-14,29,-3,30]),(2171,![8,9,23,9,7,-23,-40,-6,4,-2,-15,37,8]),(70649,![3,-4,-1,2,1,2,-2,1,-1,-2,2,1,-3]),(1278,![14,10,24,-39,-2,-27,13,3,-25,-29,40,5,3]),(460,![40,5,-17,-20,8,-14,6,-18,33,-4,-14,-6,-15]),(40256,![1,-1,-1,-1,2,0,2,-2,-4,3,-1,2,0]),(1006,![11,-6,-9,-5,25,2,17,-22,-40,25,-12,19,-3])]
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
theorem conclusion : AffineWireTree.Solves t10026 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10026

namespace W113Vega13.C00.N10027
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10027
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10027.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x56a6c,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x19b71,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,67318,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13402013302]⟩,⟨2,45815,0x12110101100,[.raw 2 0x3dd775f 23 0xf3b05380534052c0a2b0a220620021d02181413013702]⟩,⟨2,0x190b3,0x210110101100,[.raw 2 0x3dd775f 6 0x13802013702]⟩,⟨2,169,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,1737,0x110101010201,[.raw 2 0x35dddfd 8 0x136022404013502]⟩,⟨2,0x2aef2,0x1001010101210,[.raw 2 0x1f77777 8 0x135020136022404]⟩,⟨2,65868,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13a02013802]⟩,⟨2,80405,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10027.length) := [(6694,0,0),(13881,0,1),(13829,0,2),(13573,0,3),(13338,0,4),(13253,0,5),(13290,0,6),(13546,0,7),(13694,0,8),(13750,0,9),(13166,0,10),(13939,0,11),(13835,0,12),(6523,1,1),(13334,1,2),(13636,1,3),(13915,1,4),(13988,1,5),(13667,1,6),(13841,1,7),(13268,1,8),(13286,1,9),(14037,1,10),(13186,1,11),(13122,1,12),(0x10a7d2,1,59),(6821,2,2),(13770,2,3),(13985,2,4),(13543,2,5),(12975,2,6),(13817,2,7),(13335,2,8),(13294,2,9),(13491,2,10),(14174,2,11),(13670,2,12),(6847,3,3),(13685,3,4),(13355,3,5),(13053,3,6),(13647,3,7),(13527,3,8),(13496,3,9),(13259,3,10),(14208,3,11),(13828,3,12),(0xd22e5,3,54),(6596,4,4),(13265,4,5),(13148,4,6),(13610,4,7),(13727,4,8),(13773,4,9),(13044,4,10),(14017,4,11),(13877,4,12),(6633,5,5),(13727,5,6),(13280,5,7),(13836,5,8),(13845,5,9),(13375,5,10),(13600,5,11),(13773,5,12),(7319,6,6),(13332,6,7),(13857,6,8),(13827,6,9),(14170,6,10),(12435,6,11),(13005,6,12),(6622,7,7),(13609,7,8),(13618,7,9),(13132,7,10),(14027,7,11),(14103,7,12),(6738,8,8),(13402,8,9),(13935,8,10),(13194,8,11),(13262,8,12),(6704,9,9),(13917,9,10),(13120,9,11),(13277,9,12),(6767,10,10),(13145,10,11),(13675,10,12),(7342,11,11),(13844,11,12),(6659,12,12),(0x48f41,14,48),(63319,20,36),(0x40bdf,22,36),(0xa2740,24,35),(0x657b3,24,44),(0x1f5bb,24,46),(0x65aaf,24,59),(0x22938,26,36),(49787,26,59),(0x39431,29,35),(57632,29,43),(0x23602,29,45),(0x30c19,29,46),(0x5576b,29,58),(58873,29,59),(0x2e077,32,44),(0xa0081,32,46),(0x5b514,32,48),(0x38c29,32,55),(0x15e067,33,36),(0x9714c,33,43),(0x841b32,34,36),(0xcc037,34,58),(0x3ceb38,34,59),(0x290f69,35,44),(0xfbd9b,35,48),(0x168acc,35,52),(0x113da8,36,44),(0x22c59c,36,50),(0x182afa,36,52),(0xb26d2,36,53),(0x1fcf02,36,54),(0x1a28ca,36,56),(0x2ca46,36,57),(0x207313,36,59),(37791,38,48),(3025,39,58),(12909,42,48),(0xd26f6,43,44),(0x19e1b,43,47),(0x6cb6b,43,48),(66697,43,57),(0xaeefd,43,58),(0x9270b,44,46),(0x70c04,44,47),(0xc861a,44,52),(0x3c667,44,54),(0xb5780,44,56),(0x2ab5f,44,59),(0x26132,45,50),(0xa1733,45,57),(0x20dd1,46,48),(0x5258a,46,49),(0x4b01e,46,52),(0x670b5,46,57),(0x1d38c,47,48),(0x885f9,47,52),(0x80a7a,48,54),(0x11c3fe,48,55),(0x7e7d0,48,59),(0x118626,49,58),(65979,49,59),(0xe6e6b,50,55),(0x1c0a21,50,59),(0xb0fe1,52,58),(0x64bce,52,59),(0x872ef,54,57),(0xca6e2,55,55),(0x1e3076,55,59),(0x55367,57,58),(0x24e18,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(309,![8,-13,-10,0,21,-7,-40,34,-7,-7,3,39,-15]),(3148,![16,2,-22,-9,40,-8,10,-31,-6,-6,-6,14,25]),(1318,![9,-6,14,14,14,-6,-38,15,-9,-9,-15,40,10]),(557,![28,-40,-12,11,31,31,0,21,-26,-26,31,-20,-25]),(25842,![1,-1,1,0,-2,-2,4,-1,1,1,2,-2,-2]),(0x5dae6,![0,0,1,1,2,0,-4,-1,0,0,-2,2,2]),(16214,![1,3,0,0,-3,-4,2,-3,3,3,-4,3,-2]),(0x1f4d7,![1,4,1,-4,-1,-2,0,0,-2,-2,2,1,3])]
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
theorem conclusion : AffineWireTree.Solves t10027 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10027

namespace W113Vega13.C00.N10029
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10029
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10029.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x86583010c2d5375ef58,0x1021011000011,[.raw 2 0x1f75ff5 19 0x12b02053b0532052c0a220620021d02180f0f]⟩,⟨2,0x9e497e41452ff35b4e,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x4f3568b8bc5356745c0,0x210010000111,[.raw 2 0x3df7fd5 8 0x13b020133020c04]⟩,⟨2,0x1f86620f52b0f53615e,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13402013302]⟩,⟨2,0x2e3a2063b34c3ec750e,0x120100111100,[.raw 2 0x37df55f 19 0x53b0532052c0a220620021d02180f0f012b02]⟩,⟨2,0x13fa4fd53386d76530a,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,0x122fac4c2dadcd6eb8,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x1d92e1106876ff8c818,0x110010000112,[.raw 2 0x35f7fd7 8 0x13b020131020604]⟩,⟨2,0x2be575732e16f0eb260,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013a02]⟩,⟨2,0x1228dc540b5b0408a18,0x110101010021,[.raw 2 0x35dddfd 19 0x53b0537052c14240420041d02190f0f013502]⟩,⟨2,0x293456ffea1a2634466,0x110101010201,[.raw 2 0x35dddfd 8 0x136022404013502]⟩,⟨2,0x1697c7ef775e9b34a86,0x1001010210011,[.raw 2 0x1f77df5 21 0x53b0532052c0a22021d061902180f0f013a020604]⟩,⟨2,0xc28c81b331fa6b9af8,0x210110101100,[.raw 2 0x3dd775f 6 0x13802013702]⟩,⟨2,0x471262a1f47439da5c,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x294b0b2cfbdaa3a84fa,0x1001010101210,[.raw 2 0x1f77777 8 0x135020136022404]⟩,⟨2,0x31733c978efee19c49a,0x1001010101120,[.raw 2 0x1f7775f 19 0x13502053b0537052c14240420041d02190f0f]⟩,⟨2,0x2972934b4d08b99bd6e,0x110211000110,[.raw 2 0x35f5fd7 6 0x12f02013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10029.length) := [(0x492323e3ee088c81fe6,13,52),(0x765d873985281a61e34,14,36),(0x152e5428d583a8e1f282,14,44),(0x9fe1a3a1e691d29620,15,44),(0xffe9a134b3135a3986a,15,59),(0x5709cc609160a73592c,16,24),(0x11a2715ef30b03aeb89a,17,55),(0x6339f9a3a8ebdf68fe8,18,44),(0xd4bfae7eda4756956c,18,57),(0x1c845584a96f0424cc4,19,24),(0x89594f876a9614fbb48,19,55),(0x1c974528406c8dbe0ea,20,59),(0x2e6b17cdcfaf9eea44c,22,25),(0xc2e00bc9c0d979b0e0,22,36),(0x5f79c5588b96d48026c,23,29),(0x1aec0074ac2ade1b9c8,23,32),(0x3cad0d2086ca306dd38,23,44),(0x36651ddf193cfcfe642,23,57),(0x9820dc09ebe9647db8,24,24),(0x1f9ed9cfa5f791338a,24,41),(0x46ba36b334aee912a,24,42),(0x398735d7b5e91d1c36,24,48),(0x4389cc57a9bc3bdf57e,24,53),(0x30eb4a46247c6829576,24,59),(0x1ce18ca0636bd26f0b4,25,33),(0x7a2ae3bf0e8c3dead9c,25,44),(0xb2c2e2d68a599f891e0,25,48),(0x4c0c3488072e279aca6,25,49),(0x106b328b01f2800b061e,25,54),(0x20f088e80bfd2c01266c,26,36),(0x57815f1c7a4cc969e12,26,44),(0x28f3853ecece846990e,26,45),(0x97bc2fb0d15e1d78588,26,59),(0x3799cbd1946438bc7ba,27,59),(0x25071a1ad5ed76c7ad4,29,31),(0x729a02a00e4eed868a4,29,43),(0x6938482d52cc1009628,29,46),(0xd0ab4cd45be544229e8,29,47),(0x7c9194bce22024b26b6,29,55),(0x32c711eae4177c8214,30,32),(0x4c0d72aa641f7de8ff4,30,48),(0x59356af6ca49e54b2fa,30,58),(0x2f59d8a6366379369dc,31,32),(0xaaed59b71677aa4211c,31,57),(0x6cb1414f4335ba8f9f8,32,32),(0x6ab1f8a8fdef14af162,32,51),(0x149d850b297e601750d0,33,36),(0x4437f9702a02f8be4a,33,40),(0x8922117a7c4ac0f7738,33,55),(0xa62e6289e6c374b5bc8,33,59),(0x2ec6ea36f1413b7f042,36,38),(0x9d7577ffadc55d6fb2,36,39),(0x2d1ca69d40d4e895ec6,36,41),(0x143af083c382f999c2,36,42),(0x4bf7a0717b65ac026b,38,44),(0x1559cabd169193d55f2,38,48),(0x170de026ebd3ffc744e,38,58),(0x139cec7273bae321aa4,39,43),(0xf2aeea9bfe00655b18,39,48),(0x108f9582d89478ccaf9,39,52),(0x17c68275f2bbb426096,39,53),(0x11d6e372e3653ee9ca8,39,55),(0x13e28592ae81f1cea6,40,44),(0xf914d0e8b5d9b4be8,40,48),(0x12dd676ec4ba457180b,40,49),(0x295295066b308109b3,41,48),(0x4596c3777f225fc176,41,55),(0x10592ddda396a04ac0,42,44),(0x350320be7e8432b814,42,55),(0x1fe1bc814e87aacfa07,44,54),(0x885f5747d7e22be0454,45,45),(0xc09c35fe973c01d5be5,47,52),(0x27fbea15151e0d2ed61,52,59),(0x11a4e79a802915c7bbf3,59,59)]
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
theorem conclusion : AffineWireTree.Solves t10029 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10029

namespace W113Vega13.C00.N10031
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10031
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10031.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,15102,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x3ec06,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b02013a020404]⟩,⟨2,63542,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,63520,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x25149,0x2000110111100,[.raw 2 0x3fd755f 12 0x13c022404013a0137012b06]⟩,⟨2,86284,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013b02]⟩,⟨2,21827,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13402013302]⟩,⟨2,24363,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013a02]⟩,⟨2,86147,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,30219,0x2010110101100,[.raw 2 0x3dd775f 12 0x13c013a012b022408013702]⟩,⟨2,50879,0x210110101100,[.raw 2 0x3dd775f 6 0x13802013702]⟩,⟨2,0x246d6,0x1001010101210,[.raw 2 0x1f77777 8 0x135020136022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10031.length) := [(4440,0,0),(8839,0,1),(8837,0,2),(8917,0,3),(8950,0,4),(8983,0,5),(8803,0,6),(8864,0,7),(8869,0,8),(8890,0,9),(8733,0,10),(8819,0,11),(8817,0,12),(27499,0,36),(4454,1,1),(8880,1,2),(8868,1,3),(8859,1,4),(8910,1,5),(8804,1,6),(8879,1,7),(8837,1,8),(8882,1,9),(8800,1,10),(8816,1,11),(8886,1,12),(4439,2,2),(8872,2,3),(8803,2,4),(8878,2,5),(8900,2,6),(8845,2,7),(8894,2,8),(8875,2,9),(8860,2,10),(8862,2,11),(8934,2,12),(4420,3,3),(8855,3,4),(8782,3,5),(8914,3,6),(8849,3,7),(8874,3,8),(8831,3,9),(8974,3,10),(8912,3,11),(8846,3,12),(4431,4,4),(8729,4,5),(8945,4,6),(8878,4,7),(8835,4,8),(8798,4,9),(9101,4,10),(8943,4,11),(8813,4,12),(4273,5,5),(9042,5,6),(8849,5,7),(8808,5,8),(8783,5,9),(9294,5,10),(9008,5,11),(8866,5,12),(4390,6,6),(8911,6,7),(8889,6,8),(8922,6,9),(8648,6,10),(8798,6,11),(8894,6,12),(4403,7,7),(8876,7,8),(8885,7,9),(8853,7,10),(8901,7,11),(8863,7,12),(0x128fc4,7,58),(4445,8,8),(8832,8,9),(8984,8,10),(8888,8,11),(8882,8,12),(4419,9,9),(8991,9,10),(8923,9,11),(8875,9,12),(4138,10,10),(8666,10,11),(8818,10,12),(4410,11,11),(8892,11,12),(0x237ea,11,55),(4457,12,12),(0x1bd8d,13,44),(8684,14,44),(0x3639e,14,48),(0x53a0d,15,36),(22828,15,48),(53627,23,57),(93956,24,25),(0x134461,24,36),(0x3842b,24,44),(0x83e53,24,48),(0x5c356,24,53),(0x4f753,24,55),(0x7be17,24,58),(0x21a74,25,33),(20308,25,44),(59953,25,48),(0x21ba5,25,49),(0x298b9,25,52),(70380,25,54),(0x18ccd,25,58),(0x1d6a3,26,55),(0x19506,27,55),(0xddc09,29,36),(71639,29,43),(0x29f57,29,46),(0x2f216,29,53),(0x5d4bd,29,59),(0x44915,31,36),(83723,31,55),(0x3f579,31,58),(0xb005b,33,36),(0x4aa71,33,46),(0x6f7b2,33,58),(0x1f22c4,36,44),(0x70c9e,36,48),(0x1d36e0,36,50),(0x93e18,36,52),(0xe82e3,36,54),(0x1fa80,36,58),(0xb1068,37,48),(25460,38,44),(11257,40,57),(0x2facd,43,52),(0x56b8e,43,53),(0x6ecf0,43,59),(0x2c495,44,45),(0xd1ee9,44,46),(0x24f24,44,50),(0x16e222,44,52),(0xeddb5,44,55),(0xe1b25,44,60),(0x5aec7,45,57),(0x787e8,46,47),(0x91e5b,46,48),(0x385f8,46,52),(0x8e1f6,46,57),(0x89261,46,58),(0x23322,47,48),(0x826ba,47,52),(0x704e0,47,53),(0x44cb0,47,54),(0x75515,47,55),(0xd3d52,47,58),(75415,48,50),(0x606df,48,52),(54396,48,55),(0x33412,50,58),(0x353ba,51,52),(0x1bfae,52,55),(0xa1516,53,55),(0x9c496,54,55),(0xfe448,55,55),(0xba890,58,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(97453,![1,-2,1,-1,2,-1,-4,2,-1,-1,0,2,2]),(1431,![24,-9,-23,12,35,4,-8,-2,-8,-8,14,-7,-40]),(131,![10,5,-1,-7,-15,-28,14,0,-9,-9,40,11,1])]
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
theorem conclusion : AffineWireTree.Solves t10031 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10031

namespace W113Vega13.C00.N10032
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10032
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10032.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x2b127500468afba88138,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b02013a020404]⟩,⟨2,0x2d16b6c2ce3b7ccfd8c8,0x110201000011,[.raw 2 0x35fdff5 22 0x13c02012a01290128012701261421141a461801af11]⟩,⟨2,0x3e0e75d22173a4c6f20,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x1349da0f8990fd7efc44,0x110101000112,[.raw 2 0x35ddfd7 8 0x13c020204012d02]⟩,⟨2,0x1a425cfb5af8497588b0,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013a02]⟩,⟨2,0x3b760899fb938ee6c50,0x1201011010011,[.raw 2 0x1f75df5 8 0x137020704013a02]⟩,⟨2,0x63bdc15ee77de03afd4,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,0x1c905f19d0710a572a1c,0x120100111100,[.raw 2 0x37df55f 8 0x13a020404012b02]⟩,⟨2,0xbd9d845a93ee50ca1cc,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013c02]⟩,⟨2,0xa2651e73cdb260ba958,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d02013c020204]⟩,⟨2,0x1e59009b2a0390471f14,0x1001010111102,[.raw 2 0x1f7755f 8 0x12d020204013c02]⟩,⟨2,0x15931dfbfdceeeb62dbc,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013b02]⟩,⟨2,0x784b78fd7e9a9cf883c,0x1001010211001,[.raw 2 0x1f77d7d 27 0x12d020a3c053b0f3a05390a37053405300a2f0420041902180f17]⟩,⟨2,0xc64aa78adda064afad4,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13402013302]⟩,⟨2,0x12a34b6cf685bdb10718,0x110211000110,[.raw 2 0x35f5fd7 6 0x12f02013102]⟩,⟨2,0xc2ae193577469767ec,0x110011000112,[.raw 2 0x35f5fd7 6 0x12e02013102]⟩,⟨2,0x163ea10d45036248988,0x210110101100,[.raw 2 0x3dd775f 6 0x13802013702]⟩,⟨2,0x21b64c43b9c9326d3edc,0x110100201100,[.raw 2 0x35dff5f 22 0x13a02012a01290128012701261421141a461901af11]⟩,⟨2,0x69434f4105bb0cf84bc,0x1001010101210,[.raw 2 0x1f77777 8 0x135020136022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10032.length) := [(0xf0e7c66f41b0449c7bc,13,50),(0x126fe351cbee865cd134,13,55),(0x17b5ba2de93b19a3dae8,14,44),(0x4ffa848bb829c2277a14,14,47),(0x460aa72dcfa94c0e898c,14,52),(0xd254d01143a91fb89b0,15,24),(0x3a6e4b78b1e3d8a69f48,15,44),(0x2c915fbc86b6f5af3b80,15,50),(0xab02acc1b10e768e35bc,15,58),(0x5cd240646f9f8cf1fddc,16,46),(0x2e2cd214dd2030417de0,17,44),(0x4ba92a87bbb5c1b59b98,17,55),(0x4f73f99696f0b691fc1c,18,55),(0x16ca46e8730d2f4765c0,20,46),(0x396d391428751016714,21,44),(0xd5de4199a5cc698aeec,21,60),(0xf19b3bbc70ca16f95fc,23,44),(0x55e277afea11017b370,23,51),(0x8111b0022b7cdf45444,24,38),(0x3c09ada6c1b20cb2bdc,24,39),(0x279885f8627834c4e4,24,40),(0x8a30fef1cf2eea59e4,24,41),(0x3916f67a3df1ab228e8,24,42),(0x51cc67d3af29ff4c48fc,24,50),(0x471a7ed85e777579bf2c,24,58),(0x65aa2e68c5d0f3bf4fb0,25,44),(0x694101fa085844c0b6c4,25,48),(0x6b417122d37b2af5b144,25,58),(0xedbe2088af29facc2bfc,25,59),(0x176231e6892dc165a8d8,26,35),(0x3961c9c05397d5bbfa5e,26,45),(0x7350019705f27c7da854,26,46),(0x3864df9afa00de72ba0,26,50),(0x254cee0c3694ad6a8dc8,26,57),(0x72ba99f5b11595b265ec,27,60),(0x341ca0c17c4fffcd60f8,28,36),(0x25061eb7911deb911608,29,36),(0xddcebbc2b2ce2f763c8,29,43),(0x609eaf7c27e6cc9f0b4,29,46),(0x28b3e3142ce9091de03c,29,60),(0x65523fbcb09210fb9e4,31,57),(0x19e9829d82bf4b27256c,31,58),(0x35a214bdb25b26ba6bb0,32,32),(0x8586583653a236dd88,32,45),(0x897120fef4647c7be2fc,32,51),(0x1939f539aa3edac7ea8,33,40),(0x2cfca42c6b6626c8147c,33,45),(0x6fed3fd67f54885751f0,33,55),(0x9b0e55362d5ff5d6bffc,33,57),(0x723b4f81ddd86c649b04,33,60),(0x7ad0c2ee0990797b560,38,44),(0xa51f06259a1753f9890,38,48),(0x1cd38c1dca47140dd62,38,54),(0x6e08ad02f89187bf6d4,38,58),(0xfbabfc1869b048cf0f2,38,60),(0x5b438ec70f1ec81b090,39,44),(0x15f130683ca45399ea2,39,47),(0x7b1b40f5d5e32ea938,39,48),(0x2ce2059949ad7a59672,39,52),(0x85c837efd45bb9d0282,39,53),(0x10c1399f30b9c499ca6,39,54),(0x4a1778298e50385edd4,39,55),(0xafbccc50bc5d9d16ef4,40,44),(0x1149b704132da887e1b,40,45),(0x1736fc3c51d8066e74c,40,54),(0x221345d743fbdd799e,40,55),(0xb72afbea5428f7739a,41,54),(0x6b88c454026ecbcb8a6,41,55),(0x2e8744429829daa0a83d,45,45),(0x5cc7b9c3ec1b5aeb1690,46,48),(0x1c968669ef84e1ea464e,47,48),(0xae1f8f8a1cca64a735e,59,59)]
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
theorem conclusion : AffineWireTree.Solves t10032 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10032

namespace W113Vega13.C00.N10033
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10033
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10033.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x5196e,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x193f2,0x1200100111100,[.raw 2 0x1fdf55f 12 0x132020139012f012c022308]⟩,⟨2,93303,0x1002010101110,[.raw 2 0x1ff7757 21 0x1350214390534052c0a2b0a220620021d020f1411]⟩,⟨2,0x1b162,0x1001010101210,[.raw 2 0x1f77777 8 0x135020136022404]⟩,⟨2,22505,0x112101010001,[.raw 2 0x35dddfd 21 0x14390534052c0a2b0a220620021d020f1411013502]⟩,⟨2,1776,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13402013302]⟩,⟨2,26697,0x110101010201,[.raw 2 0x35dddfd 8 0x136022404013502]⟩,⟨2,24976,0x110101010102,[.raw 2 0x35ddddf 16 0x13602240401390135012c022402230a]⟩,⟨2,31450,0x110011000112,[.raw 2 0x35f5fd7 6 0x12e02013102]⟩,⟨2,60744,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,95399,0x210110101100,[.raw 2 0x3dd775f 6 0x13802013702]⟩,⟨2,51051,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13702013802]⟩,⟨2,43552,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10033.length) := [(376,0,0),(29,0,1),(1994,0,2),(4424,0,3),(4823,0,4),(3375,0,5),(2010,0,6),(1381,0,7),(3387,0,8),(3372,0,9),(1605,0,10),(2213,0,11),(2142,0,12),(0x37a5b,0,36),(842,1,1),(3283,1,2),(2675,1,3),(2962,1,4),(2490,1,5),(3461,1,6),(1892,1,7),(3373,1,8),(3366,1,9),(2022,1,10),(2892,1,11),(1657,1,12),(388,2,2),(1544,2,3),(2234,2,4),(422,2,5),(3438,2,6),(3521,2,7),(3261,2,8),(3277,2,9),(4035,2,10),(1527,2,11),(3362,2,12),(0x25d99d,2,36),(107,3,3),(2022,3,4),(2354,3,5),(3352,3,6),(2747,3,7),(2028,3,8),(2030,3,9),(2697,3,10),(2643,3,11),(1392,3,12),(652,4,4),(2996,4,5),(1692,4,6),(3292,4,7),(1222,4,8),(1193,4,9),(3023,4,10),(1865,4,11),(2153,4,12),(306,5,5),(1322,5,6),(3093,5,7),(3593,5,8),(3580,5,9),(2343,5,10),(1603,5,11),(3624,5,12),(18,6,6),(2998,6,7),(2964,6,8),(2974,6,9),(1244,6,10),(2566,6,11),(3781,6,12),(431,7,7),(2274,7,8),(2279,7,9),(1522,7,10),(3584,7,11),(2435,7,12),(0x1fea5,7,48),(430,8,8),(894,8,9),(2821,8,10),(2693,8,11),(2105,8,12),(436,9,9),(2862,9,10),(2712,9,11),(2122,9,12),(289,10,10),(3812,10,11),(2481,10,12),(583,11,11),(3051,11,12),(3,12,12),(0x97d07,15,36),(0x9b779,24,34),(0x13fd1d,24,35),(0xd81f1,24,36),(0xa1bea,24,44),(0x2b063,24,50),(95371,24,55),(24118,25,29),(0x1afb5,25,32),(0x2c07e,25,34),(0x61c8b,25,44),(0x68b69,25,52),(0x41d37,25,57),(0x84d5a,29,36),(0x4b779,29,43),(20230,29,45),(0x65158,29,46),(0x7afec,29,57),(0x4e6d3,32,36),(0x627ea,32,43),(0x6222f,32,44),(82290,32,45),(0x115c30,32,46),(0x65925,32,53),(0xb914f,32,57),(0x8114b,33,35),(0xccd69,33,36),(2409,33,38),(4579,33,39),(0x439e1,33,43),(0x1ca9df,34,36),(0x1208fa,34,46),(46113,35,46),(0x25ba1,35,57),(0x12364a,36,48),(0x14fef7,36,52),(0x17854c,36,54),(0x192bb3,36,56),(0x13ac27,36,57),(64366,38,48),(0x139543,43,44),(0x5c580,43,46),(0x5eac1,43,55),(0x22432b,44,46),(0x3fa92,44,52),(0x23b1e,45,48),(0xad239,46,48),(26773,46,49),(0xee963,46,52),(18615,48,50),(0x12b84f,48,53),(73398,48,55),(0x9fc6b,48,57),(0x77734,50,53),(0x13cafd,52,53),(0x6ceaf,52,55),(0xc7760,52,57),(0x139391,53,57),(0xaea38,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(307,![6,36,-6,26,-36,-18,-34,40,-7,-7,29,-38,40]),(723,![22,-17,6,0,24,-3,-40,15,-11,-11,-3,16,1]),(536,![8,-29,-40,3,9,11,8,23,4,4,34,-29,-20]),(213,![8,7,-24,22,28,35,19,-40,-37,-37,11,2,40]),(834,![40,27,12,-38,-39,10,14,19,-33,-33,22,8,-23]),(25073,![1,0,2,3,2,-1,-4,-1,-1,-1,-2,3,2]),(1137,![8,1,17,30,19,-7,-40,-10,-10,-10,-23,31,20]),(0x20f1b,![1,1,-1,-1,-1,1,4,-2,-1,-1,1,-2,1]),(328,![13,7,-9,-6,-12,10,40,-21,-8,-8,9,-16,9]),(1400,![5,-17,-7,10,-8,5,-4,18,-9,-9,40,-8,-22]),(33143,![3,-4,-4,2,4,3,-2,-2,0,0,-2,-1,0]),(311,![32,-37,-40,19,39,27,-17,-20,1,1,-20,-14,3]),(58,![26,16,-32,-10,-4,-40,-12,14,10,10,14,-9,24]),(585,![22,2,17,6,1,9,-40,-11,-6,-6,-39,12,16]),(10975,![2,-1,-3,-2,4,4,-1,2,-4,-4,2,-1,2]),(283,![14,12,-36,-40,20,-29,8,0,22,22,-24,-2,25])]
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
theorem conclusion : AffineWireTree.Solves t10033 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10033

namespace W113Vega13.C00.N10037
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10037
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10037.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2fa08,0x1011012000011,[.raw 2 0x1d77ff5 15 0x12b0201370134013201300206020b]⟩,⟨2,9606,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020137022204]⟩,⟨2,0x20ac7,0x120100111100,[.raw 2 0x37df55f 8 0x137022204012b02]⟩,⟨2,0x2b486,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,0x3ad95,0x110101011002,[.raw 2 0x35ddd7f 14 0x1350134012c0601320130012b06]⟩,⟨2,0x23469,0x11011000211,[.raw 2 0x3d75ff5 10 0x1370130012b06013202]⟩,⟨2,65518,0x110101011200,[.raw 2 0x35ddd7f 10 0x1370201320130012b06]⟩,⟨2,82,0x1001010100112,[.raw 2 0x1f777d7 14 0x1320130012b0601350134012c06]⟩,⟨2,4157,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13102012e02]⟩,⟨2,28905,0x110011000112,[.raw 2 0x35f5fd7 6 0x12e02013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10037.length) := [(3128,0,0),(5045,0,1),(5770,0,2),(5954,0,3),(6014,0,4),(5647,0,5),(5697,0,6),(5926,0,7),(5788,0,8),(5620,0,9),(6027,0,10),(5559,0,11),(5194,0,12),(3442,1,1),(5593,1,2),(5607,1,3),(5677,1,4),(6156,1,5),(6034,1,6),(5575,1,7),(5821,1,8),(6009,1,9),(5332,1,10),(0x85f96,1,11),(6539,1,12),(3300,2,2),(5516,2,3),(5614,2,4),(5275,2,5),(5786,2,6),(5807,2,7),(5701,2,8),(5869,2,9),(6265,2,10),(6056,2,11),(5996,2,12),(2989,3,3),(5866,3,4),(5941,3,5),(5730,3,6),(5861,3,7),(5853,3,8),(5681,3,9),(5687,3,10),(5598,3,11),(5626,3,12),(2917,4,4),(5883,4,5),(5721,4,6),(5865,4,7),(5778,4,8),(5747,4,9),(5731,4,10),(5612,4,11),(5589,4,12),(0x46989,4,36),(0x2dc638,4,44),(0x174ee8,4,48),(0x22b301,4,52),(3074,5,5),(5861,5,6),(5730,5,7),(5856,5,8),(5794,5,9),(5435,5,10),(5698,5,11),(5907,5,12),(2906,6,6),(5794,6,7),(5762,6,8),(5866,6,9),(5697,6,10),(5825,6,11),(5982,6,12),(2918,7,7),(5795,7,8),(5751,7,9),(5885,7,10),(5766,7,11),(5613,7,12),(0x42cbc,7,36),(0xdb85a,7,44),(2901,8,8),(5761,8,9),(5714,8,10),(5734,8,11),(5799,8,12),(2939,9,9),(5830,9,10),(5924,9,11),(5971,9,12),(3092,10,10),(5824,10,11),(5663,10,12),(0xb787d9,10,36),(0x219376,10,48),(0xf3951,10,52),(2995,11,11),(6150,11,12),(0x199e5,11,24),(0x160936,11,44),(3198,12,12),(36339,13,24),(0x6168c,14,29),(0x375fb,15,36),(0x23369,15,44),(0x1ba5c,16,44),(8727,17,47),(25178,18,29),(0x51aab,21,48),(29112,24,24),(0x61574,24,29),(0x19dc5,24,36),(0xd85c7,24,44),(18906,24,47),(0x37417,24,48),(0xb6321,24,50),(0x12d54a,24,52),(0x20310,25,29),(0x23ad9,25,34),(0x19021,25,36),(0x40a78,25,50),(1047,27,47),(0x89ea5,27,48),(2952,28,36),(0x1ffbc,28,44),(25027,29,29),(0x1dda7,29,31),(0x43ef0,29,33),(0xb2a15,29,44),(0x698bf,29,50),(0x19d2b2,29,52),(17566,29,54),(87704,30,36),(0x8df1f,31,44),(0xb0e9a,32,44),(0x98279,32,48),(0xc0247,32,52),(0x74dbe,32,55),(0x5d06f,33,34),(0xb7f11,33,52),(59051,34,43),(69149,34,48),(0x212bd2,34,52),(34650,36,41),(0x36d57,36,51),(0xe3763,36,52),(0x1b0e0,37,55),(5468,38,44),(1174,38,48),(24297,39,55),(22058,41,48),(2869,42,48),(76821,42,55),(0x175d45,43,43),(0x10774e,44,54),(0x128d2d,44,55),(0x7a71f,47,48),(30066,47,49),(0x193885,47,50),(0x1b8da,47,53),(0x10bb4c,47,55),(0x4a4f6,48,53),(0x1103d9,50,50),(0x1a2452,50,54),(0x27f1f,52,53),(0xe7ec4,52,55),(0x152589,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(85209,![0,0,1,1,-3,3,2,-4,-1,-1,3,-3,0]),(127,![27,-40,4,7,7,-11,-8,8,-1,-8,15,-12,-29]),(68,![5,4,-40,15,12,23,0,0,5,-7,-21,-15,-11])]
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
theorem conclusion : AffineWireTree.Solves t10037 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10037

namespace W113Vega13.C00.N10038
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10038
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10038.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x47608,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020134020204]⟩,⟨2,0x1d757,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,70280,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,53854,0x110101011002,[.raw 2 0x35ddd7f 14 0x1350134012c0601320130012b06]⟩,⟨2,61442,0x1001120111000,[.raw 2 0x1f5f57f 19 0x5370a34052c052b021d0618020f0f0f012e02]⟩,⟨2,0x25595,0x1001010100112,[.raw 2 0x1f777d7 14 0x1320130012b0601350134012c06]⟩,⟨2,0x282a4,0x110101011102,[.raw 2 0x35ddd5f 8 0x135020304013702]⟩,⟨2,83904,0x110021000111,[.raw 2 0x35fdfd5 19 0x12e0205370a34052c052b021d0618020f0f0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10038.length) := [(2080,0,0),(3901,0,1),(4215,0,2),(3971,0,3),(4521,0,4),(4600,0,5),(3212,0,6),(5296,0,7),(4316,0,8),(3640,0,9),(3417,0,10),(4051,0,11),(4511,0,12),(2483,1,1),(4637,1,2),(4376,1,3),(4286,1,4),(3845,1,5),(4015,1,6),(3876,1,7),(4139,1,8),(4482,1,9),(3214,1,10),(4670,1,11),(4691,1,12),(0x2e80b,1,14),(0x89f3b,1,24),(2071,2,2),(4317,2,3),(3874,2,4),(3559,2,5),(5169,2,6),(2894,2,7),(3937,2,8),(4785,2,9),(4794,2,10),(4398,2,11),(3883,2,12),(0x1e0217,2,47),(0xbf10a,2,55),(2286,3,3),(3622,3,4),(3926,3,5),(4927,3,6),(3034,3,7),(4088,3,8),(4641,3,9),(4814,3,10),(4172,3,11),(3767,3,12),(2681,4,4),(3769,4,5),(3287,4,6),(5404,4,7),(4329,4,8),(3624,4,9),(3096,4,10),(4786,4,11),(4969,4,12),(0xf3575,4,36),(0x344285,4,44),(0x31bc0,4,47),(0x1e4f9f,4,52),(1845,5,5),(5520,5,6),(3042,5,7),(3991,5,8),(4614,5,9),(5945,5,10),(4043,5,11),(3307,5,12),(1652,6,6),(4674,6,7),(4280,6,8),(4008,6,9),(3303,6,10),(3427,6,11),(4357,6,12),(2225,7,7),(4147,7,8),(3918,7,9),(4933,7,10),(4817,7,11),(4081,7,12),(0xd4c04,7,44),(2077,8,8),(4126,8,9),(4320,8,10),(4201,8,11),(4118,8,12),(2177,9,9),(3706,9,10),(3999,9,11),(4291,9,12),(2059,10,10),(2838,10,11),(3800,10,12),(0x50ea25,10,36),(0x8c78f,10,47),(0x16ebe0,10,52),(2285,11,11),(4970,11,12),(2303,12,12),(0xc0881,12,55),(26327,13,14),(0x2baef,13,44),(0xe9292,13,55),(0x727ca,14,29),(0x6a60e,14,50),(0x3af2f,14,54),(0x28a3b,14,55),(0x2c1a6,24,24),(0x868af,24,29),(0x32238,24,36),(0x555dd,24,44),(84291,24,47),(9749,24,48),(0xc1565,24,50),(0x262dd,24,52),(0x5ba5e,24,54),(0x685b9,24,55),(0x1cbea,25,29),(1152,25,38),(3036,25,42),(0x4360f,25,44),(32252,25,53),(17857,25,55),(8876,29,29),(0x4c2d7,29,33),(0x63048,29,36),(0x39fde,29,46),(0x196ea3,29,52),(14700,29,53),(0x3da2f,29,54),(74804,32,36),(0x3d7e3,32,47),(0x32177,32,48),(0x664ac,32,52),(0x614b1,32,54),(0x2287e,33,34),(0x42d43,33,50),(0x303be,34,36),(0x18405c,34,43),(0x1b13bf,34,48),(0x74abd,34,52),(0x11e3a2,35,36),(0x1882a4,35,43),(0x1dfe8b,35,48),(0x125e06,36,44),(0xeb321,36,47),(12520,38,48),(2723,38,54),(37083,39,54),(0xa6b0d,43,44),(0xb8e92,43,47),(0x16ad81,44,44),(0x11dad9,44,47),(0x1b3479,44,52),(0x1bf518,44,53),(0x116982,44,54),(0x7ad1b,47,48),(0x6dafb,47,53),(0x9a071,48,50),(0xbc7eb,50,50),(0x132d93,50,52),(0x15c879,50,54),(0x3d676,50,55),(0x43d9f,52,53),(0x39e1b,53,54),(0x6f370,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(537,![16,-40,-24,-18,5,16,-7,31,4,-22,32,-21,-18]),(520,![17,9,-15,-21,40,-23,-16,27,2,-11,-26,24,22]),(72322,![2,1,-3,3,1,0,-4,-3,4,0,-1,0,-3]),(21,![23,5,-26,-16,12,-39,40,-33,-5,14,39,18,-13])]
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
theorem conclusion : AffineWireTree.Solves t10038 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10038

namespace W113Vega13.C00.N10039
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10039
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10039.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x71d2e19,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0xd389903,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,0xdd8d9d9,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020134020204]⟩,⟨2,0xd17a9e5,0x110101011002,[.raw 2 0x35ddd7f 14 0x1350134012c0601320130012b06]⟩,⟨2,0x22163e1,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020136020304]⟩,⟨2,0x8d75a49,0x1001010100112,[.raw 2 0x1f777d7 14 0x1320130012b0601350134012c06]⟩,⟨2,0xf1ad8e,0x1001010101012,[.raw 2 0x1f77777 14 0x13401320130012c012b0a013502]⟩,⟨2,0x6a136d,0x1001210101010,[.raw 2 0x1f77777 16 0x136013401320130012f022c0c013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10039.length) := [(32909,0,0),(65594,0,1),(66465,0,2),(65909,0,3),(66131,0,4),(65521,0,5),(65071,0,6),(67084,0,7),(65690,0,8),(64694,0,9),(65556,0,10),(66363,0,11),(66237,0,12),(33012,1,1),(65851,1,2),(65925,1,3),(65829,1,4),(65697,1,5),(65743,1,6),(65404,1,7),(65664,1,8),(66258,1,9),(65544,1,10),(66115,1,11),(65867,1,12),(0x220dff4a,1,14),(0x18adea1,1,54),(32455,2,2),(65544,2,3),(66235,2,4),(65678,2,5),(66110,2,6),(64753,2,7),(65309,2,8),(66714,2,9),(65565,2,10),(66133,2,11),(65329,2,12),(0x6e6ac036,2,48),(33299,3,3),(65067,3,4),(66088,3,5),(65964,3,6),(64197,3,7),(65177,3,8),(66588,3,9),(65691,3,10),(66339,3,11),(65071,3,12),(33472,4,4),(64976,4,5),(64673,4,6),(67087,4,7),(66626,4,8),(65291,4,9),(65361,4,10),(66091,4,11),(66510,4,12),(0x103cec02,4,14),(0xff560b9,4,36),(0x782195ea,4,43),(0x12d458859,4,44),(0x20d2a067,4,47),(0xb09fdf13,4,48),(0xbc480d2d,4,52),(0x5580f983,4,54),(33103,5,5),(66222,5,6),(65271,5,7),(65607,5,8),(65604,5,9),(66124,5,10),(65309,5,11),(65431,5,12),(32954,6,6),(65581,6,7),(66508,6,8),(65312,6,9),(66346,6,10),(64599,6,11),(65786,6,12),(33097,7,7),(66573,7,8),(65486,7,9),(65896,7,10),(65087,7,11),(65724,7,12),(0xed3940d8,7,44),(32452,8,8),(66129,8,9),(65548,8,10),(65891,8,11),(65942,8,12),(33256,9,9),(65430,9,10),(66294,9,11),(66077,9,12),(33068,10,10),(65125,10,11),(65631,10,12),(0x869d81a9,10,36),(33602,11,11),(65754,11,12),(0x1f9b0183,11,24),(0x547cd8f,11,33),(32914,12,12),(0xc8f27a2,12,48),(0x15c54f9,13,24),(0xe4149b9,13,36),(0xcf8c4f8,13,54),(0x6f13d0f,14,48),(0x59087a2,15,36),(0x74257b,15,44),(0xde1b91a,15,48),(0xf947f45,24,29),(0x30c83841,24,34),(0x34ca4bd4,24,36),(0xf81c019,24,44),(0x19acf07d,24,47),(0x12534727,24,48),(0x299156df,24,50),(0x3b0ffcb2,24,52),(0x2368c3d,25,34),(0x9737c5,25,44),(0x3095e3b,26,47),(0x86cc46f,29,31),(0x5e3e16b,29,33),(0x210a5a3d,29,36),(0x26ba9f3,29,43),(0x129b3b4e,29,44),(0x113f47d7,29,46),(0x68acc4a1,29,52),(0x3d4ef5d7,32,36),(0x16aaba0f,32,44),(0xc132e32,32,46),(0x6975031,32,48),(0x26d0f88e,32,52),(0x7d32fcb,33,34),(0xa1d9774,33,47),(0x6bde6a6,33,50),(0x98014920,34,46),(0x9b55c0a2,35,36),(0x1113b195,35,43),(0x47c7c62,35,46),(0x995f0b4b,35,48),(0x90abefc2,36,44),(0x26789a70,36,47),(0x10c558bc,36,50),(0x12598a47,43,44),(0xd8da303,44,44),(0x1ac74b7b,44,45),(0x388599d5,44,52),(0x4f26232,45,47),(0x30527c7c,46,47),(0x1d5d4587,46,48),(0xe5f8eff,47,48),(0xd7dca3a,47,50),(0x19745fff,47,53),(0x7c6bb9f0,48,54),(0x2d909b7,50,50),(0x8229eb6f,50,52),(0x3fe3420,50,54),(0x1af3c150,52,53),(0x55a58d6,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xa5bf372,![0,0,0,4,-2,1,-2,0,1,-2,0,1,-3]),(0x9d11d,![22,-7,-15,-40,23,1,28,14,-12,-11,-8,-21,33]),(0x1e8735a,![1,-1,1,1,2,-2,-3,1,0,2,-2,4,-1]),(0x4d001,![11,-6,5,13,20,-17,-26,9,-3,17,-16,40,-9]),(0x1730104,![0,4,1,-1,1,0,0,-2,-1,0,-2,2,4]),(27973,![2,-1,-7,-40,38,-18,-1,38,21,1,-3,-18,19]),(0x69227,![17,7,2,-4,-6,-5,-27,-28,40,0,3,-10,-1]),(0x5357b,![27,-2,-40,-20,18,0,23,-31,-16,30,0,-2,-19]),(0x1aeeb8,![23,16,13,-1,27,-21,-37,-4,9,3,-22,40,16]),(0x83e15,![23,-16,-6,-14,11,0,-5,30,-2,-40,7,-7,0])]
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
theorem conclusion : AffineWireTree.Solves t10039 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10039

namespace W113Vega13.C00.N10041
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10041
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10041.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x2e8e7,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020134020204]⟩,⟨2,64518,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,0x1d1b0,0x100120111100,[.raw 2 0x37df55f 21 0xa360f340530052e052c0220021d06180a11012b02]⟩,⟨2,0x32412,0x1001010200111,[.raw 2 0x1f77fd5 23 0x1320130012b060f34052c0a2b0a220620021d020f140f]⟩,⟨2,0x40c1e,0x110021000111,[.raw 2 0x35fdfd5 19 0x12e0205360f34052c0a2b0a22021d08180f0f]⟩,⟨2,0x25b73,0x1001010101020,[.raw 2 0x1f7777f 19 0x1350205360a2402210220041d021914020f0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10041.length) := [(4152,0,0),(8307,0,1),(8473,0,2),(8374,0,3),(8372,0,4),(8423,0,5),(8307,0,6),(8419,0,7),(8358,0,8),(8413,0,9),(8548,0,10),(8342,0,11),(8273,0,12),(0xede4d,0,54),(4191,1,1),(8573,1,2),(8376,1,3),(8261,1,4),(8373,1,5),(8406,1,6),(8361,1,7),(8371,1,8),(8474,1,9),(8411,1,10),(8347,1,11),(8311,1,12),(4210,2,2),(8327,2,3),(8073,2,4),(8334,2,5),(8782,2,6),(8308,2,7),(8441,2,8),(8277,2,9),(8177,2,10),(8322,2,11),(8513,2,12),(0x4e1705,2,53),(4158,3,3),(8164,3,4),(8448,3,5),(8631,3,6),(8422,3,7),(8390,3,8),(8331,3,9),(8288,3,10),(8305,3,11),(8527,3,12),(4080,4,4),(8687,4,5),(8751,4,6),(8665,4,7),(8286,4,8),(8151,4,9),(8682,4,10),(7990,4,11),(8393,4,12),(0xad586,4,24),(4147,5,5),(8036,5,6),(8325,5,7),(8391,5,8),(8406,5,9),(8363,5,10),(8554,5,11),(8329,5,12),(3774,6,6),(8104,6,7),(8514,6,8),(8905,6,9),(7979,6,10),(8993,6,11),(8420,6,12),(4168,7,7),(8371,7,8),(8371,7,9),(8427,7,10),(8504,7,11),(8278,7,12),(4217,8,8),(8335,8,9),(8381,8,10),(8361,8,11),(8413,8,12),(4072,9,9),(8406,9,10),(8128,9,11),(8410,9,12),(0x1e841b,9,36),(4210,10,10),(8554,10,11),(8345,10,12),(4008,11,11),(8378,11,12),(4173,12,12),(0x1bd58e,12,54),(26382,13,48),(4328,13,54),(0x2ba41,14,29),(0x46046,14,53),(0x3ee6e,14,54),(80797,18,29),(0x37b94,19,48),(53946,19,54),(37800,21,52),(15001,21,53),(0x1fa0d,22,53),(50144,23,48),(0x37791,24,29),(0x18963,24,33),(0x1113bc,24,34),(0x7a190,24,35),(0x1f1691,24,36),(0x6400c,24,44),(0x3d0a9,24,48),(69001,24,49),(56535,24,53),(18852,24,54),(0x1cb09,25,29),(0x39e89,25,43),(0x1f718,25,44),(12883,25,48),(0x33d9b,25,49),(0x4b0fa,25,54),(0x5d6dc,26,53),(0x1d124,26,54),(18841,27,33),(37627,27,53),(0x32329,27,54),(7851,29,29),(0x3a56e,29,33),(0xa2961,29,36),(29393,29,44),(0x4c5ad,29,48),(0x76cd1,29,52),(0x3cf4d,29,54),(0x18ca8,31,53),(0x496c6,31,54),(70479,32,36),(0x40ff8,32,46),(0x199e5,32,47),(0x35823,32,52),(58956,32,53),(745,33,42),(0x46272,33,43),(0x2c3be,33,47),(0x5a3ec,33,52),(0xa4e27,33,54),(0x3aeee,34,36),(0x1ab986,34,44),(0xa766b,34,46),(0x116dcb,35,36),(0xf35ab,35,52),(0x3418ce,36,44),(0x14b6f9,36,48),(0x1a8f99,36,50),(437,40,48),(10127,41,48),(0x2527e6,43,44),(0x9a6b8,43,48),(0x5860e,43,52),(0x1e79e,43,53),(0x11a4cd,44,45),(0x49835,44,48),(0x64924,44,49),(0x156d93,44,52),(0x1872b,45,53),(45622,48,53),(0x129ed3,49,52),(0x1c4ad,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(589,![0,17,20,9,-18,-19,18,-21,9,10,-40,14,17]),(1935,![7,7,-14,-10,-21,8,40,6,-3,-20,3,-20,5]),(62391,![2,2,0,0,1,-2,-1,-2,1,1,-4,3,2]),(22,![16,22,-1,1,10,-21,-15,-17,8,8,-40,30,15]),(35927,![3,1,-3,3,-4,2,3,-1,-4,-3,-1,4,-4]),(85799,![2,1,-4,-4,0,0,3,1,-1,0,0,-1,2])]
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
theorem conclusion : AffineWireTree.Solves t10041 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10041

namespace W113Vega13.C00.N10044
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10044
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10044.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xe82ae634bea235270,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201360132012e06]⟩,⟨2,0x1e2b467b9e84033aa8,0x1001020111000,[.raw 2 0x1f7f57f 21 0x138023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x11ee6c5c487aa8ad0,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,0xfcf5cd9d9f9b75708,0x1001010200111,[.raw 2 0x1f77fd5 23 0x1320130012b060f34052c0a2b0a220620021d020f140f]⟩,⟨2,0xecfa1ead648305500,0x100102111100,[.raw 2 0x37df55f 10 0x1360132012e06012b02]⟩,⟨2,0x12f13311014587594,0x1011010200011,[.raw 2 0x1d77ff5 12 0x12b02220401360132012e06]⟩,⟨2,0x8bc484c70334b0b0c,0x11011002011,[.raw 2 0x3d75ff5 10 0x136012e012c06013202]⟩,⟨2,0x182b75ee45e894a54,0x1110010002111,[.raw 2 0x15f7fd5 10 0x132012e012c06013602]⟩,⟨2,0x3345442a24495518c,0x110012000111,[.raw 2 0x35f7fd5 10 0x12e0201360132012b06]⟩,⟨2,0x37633e4ccef9f6f98,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13102012e02]⟩,⟨2,0x56f36acc97efd6034,0x110101211000,[.raw 2 0x35ddd7f 23 0xf34052c0a2b0a220620021d020f140f01320130012b06]⟩,⟨2,0x227a239a4e3a3c450,0x1100100112100,[.raw 2 0x17df5df 10 0x132020136012e012c06]⟩,⟨2,0x11023d05425e63858,0x1001200111001,[.raw 2 0x1f7f57d 6 0x13102012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10044.length) := [(0x5384a4d0f5f03daee4,2,53),(0x16517b1324e550c1c0,13,44),(0x8d4e3b105992e39c8,13,49),(0x12b38078c4307f05f4,13,50),(0x62defe40a21acf7c8,14,27),(0x4bd52232ef8681b28,14,47),(0x85fc6e453f385b088,14,53),(0xba1efae92dfd3d4a8,15,44),(0x1a421f1acbfb6001b4,15,56),(0x15dadba14a9846730,17,29),(0x10663842f102a039c8,17,36),(0xf75a3d81e94d3a7d0,17,50),(0x1b5a4847f9f12cffb0,18,36),(0x5beef27e868e59ae4,18,48),(0xe67bfc2d08f3d9e8,18,50),(0x2dd3d1b19de547a88,19,24),(0x3447ce520c8e96cf80,20,36),(0x4e87cd356a8de4338,21,25),(0x12ffd2817f0008f350,21,53),(0x1e3877b1345a65780,21,56),(0x8359ec91425e845700,22,36),(0x198a785a1d6cd2620c,22,48),(0x4d63e022491b87fc4,22,52),(0x12ec19b82bc2b083e4,22,56),(0xa45a1d48c8fa2ee0,23,29),(0x467877a57abd371c48,24,34),(0x27d416c94f27f3c08,24,50),(0xb18ca95d5f00d14f8,24,52),(0x17f3c8bd7ec27b10c4,24,53),(0x1b51ce2ca4a9984a08,25,29),(0x25e30501cce9014e40,25,43),(0x13e64e7dac08fccd38,25,49),(0x18509b5c3f5dd00be0,25,55),(0x54562c7806fd8a018,26,29),(0x775843c76d2d5738,26,35),(0x21083aefe9676d2604,26,50),(0x18e3018191443bd518,26,53),(0x2752d31a87fc24c48,27,27),(0x11060806445574608,27,42),(0x20701366891cb840e8,28,36),(0x808f4d56f37ec209e,28,48),(0x123b84260f50ed564,29,38),(0x3d19eaf364fc71a8,29,40),(0x227e7ceb3c2251ed7c,29,51),(0x808e08dcae73c0880,29,53),(0x4a3194fc214791170,29,56),(0x2db4534463edb3d128,31,36),(0x2c16effdc29f8420,31,42),(0x6a8cbd9ac3dd25f8,31,44),(0x1eb593f92563a747e,31,48),(0x154368717a44a6964,31,49),(0x73bfc76d806fd8a10,31,50),(0x1f424e99c424035520,32,32),(0x9fc5cafe18bf1de00,32,35),(0x1503cc99f8e0d38b20,32,52),(0xb9ec9353ecc3937cc,32,56),(0xa33383f747abbc08,33,33),(0x1a0f4387ef1eca1668,33,35),(0x3c2248eac6ebef114c,33,44),(0x257448139382f60968,33,48),(0x236f34f426f7e10f94,33,50),(0x1110d8ca2a8c559198,33,53),(0x46198939589e52d00,34,54),(0x64981d7e3ddf25f728,35,55),(0x24fe104c7ad4e3778,36,38),(0x6b49843d37fe74c,36,39),(0x112b676720ecede82,39,46),(0xe11e7f583d5b785d,39,48),(0x22994ed1d51396766,40,44),(0x3d6120e070fee1bae,41,44),(0xefa0e028b1d7244,42,46),(0xf18235fd0de9c6e0,42,48),(0x6da0f38f6f77833290,44,46),(0xd49bfac1bd9bdc04c,45,49),(0x1c0ea9239c64f6db35,48,48),(0x44fc6edaed82317ea,49,52),(0x233697520e0a1acee8,49,56),(0x2071296cdf8ed3820a,53,55),(0x3203b0bd1e5039cb5c,56,56)]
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
theorem conclusion : AffineWireTree.Solves t10044 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10044

namespace W113Vega13.C00.N10045
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10045
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10045.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x3ce7608d697ab7e8,0x100102111100,[.raw 2 0x37df55f 10 0x1380137013406012b02]⟩,⟨2,0x136be64741cde7476,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,0x408c715382e62d64,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013802]⟩,⟨2,0x238a00640b8bd403c,0x1001010111200,[.raw 2 0x1f7757f 6 0x13702013802]⟩,⟨2,0x16da475ebfb2ffee8,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201380137013406]⟩,⟨2,0xa0ce47b379954168,0x11011002011,[.raw 2 0x3d75ff5 10 0x136012e012c06013202]⟩,⟨2,0x3b21f783528eba82,0x110101000112,[.raw 2 0x35ddfd7 6 0x13802012d02]⟩,⟨2,0x73c0a7a02ba55dd2,0x1001010200111,[.raw 2 0x1f77fd5 23 0x1320130012b060f34052c0a2b0a220620021d020f140f]⟩,⟨2,0x1a059acf02182884,0x110101010121,[.raw 2 0x35ddddd 8 0x138020404013502]⟩,⟨2,0x121d63f15d7efc124,0x110012000111,[.raw 2 0x35f7fd5 10 0x12e0201360132012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10045.length) := [(0xfe1e24897d06a34,13,24),(0x56b5b8d695815944,13,29),(0x1fa1e3795b4482c54,13,34),(0x15c23d4129c4150ce,13,48),(0x12b1c10b21dd3cac0,13,50),(0x377c875ab90ee8a0a,13,55),(0x2abf6425e0c76c18,14,14),(0xec16cf0edc3bd996,14,50),(0xb3e7c315604200ac,14,53),(0x168fa7c5757c43f58,15,34),(0x152f8b8aef33786,15,40),(0x3d0b6a80223fc52ee,15,44),(0x41e4bc15e03ec2d0,15,48),(0x982c1824b145e3ce,16,46),(0x8fb7aa8610c15498,17,29),(0x12fc2bfa33063a7e6,17,50),(0x102600ed612dde924,17,53),(0x2438ead031dcfa318,21,53),(0x7134200fe045f45b0,22,36),(0x339d8083231a5606,22,44),(0x3654bc12fad20fba,22,46),(0x1eb91da1cef6332a0,22,48),(0x68f70cc00d39d4eb8,24,34),(0x865389526cd30974,24,35),(0x556eb0ec8428da26,24,37),(0x101d910808783852,24,41),(0x83a7106a06307f04,24,50),(0x130eddf98987d94e,24,52),(0x1554615e97e678b52,24,53),(0x1ded12072abfdba48,25,29),(0x1fe008a584c948174,25,32),(0x697fa274111398430,25,35),(0x3c41fbaf6d43ba8ea,25,43),(0x4c79c1436264344fe,25,44),(0x35c23c8d53fd7cdcc,25,49),(0xecaad85334a7c5e,25,54),(0x79ab8173fa621320,26,35),(0x2d0d5881ac87f5c60,26,53),(0xd2ccc66a4a572dce,27,48),(0x1264755ed9bf4db0,28,36),(0x644e9044f774dba8,29,29),(0x39e38f90336fb9c,29,38),(0x94807b69e4381844,29,45),(0x307ccb7c88639a93a,29,50),(0x14570565670c6718a,29,51),(0x152188a7e59cd7d64,29,52),(0x825957e6cff6c0e0,29,55),(0x1114628db09a8c1bc,31,34),(0x13b4d7961965cca10,31,36),(0xd50eb7f522cc398c,31,46),(0x925892377358defa,31,50),(0x26e32fa1e98013728,32,32),(0xfac419ee18b87574,32,34),(0x25aea297738d4b064,32,35),(0x33fe04af983b9fd58,32,36),(0x1cac19c9f469241da,32,44),(0x758ba1dfef3c1cd0,32,52),(0x1eb4239774bab1654,33,34),(0x4ec4e634b0d91b554,33,35),(0x610f0e328395b8924,33,36),(0x51e087f566661788c,33,44),(0x8dcfb29885eb202,33,52),(0x1c8ac474a4cdf3780,33,53),(0x317ef6c1cf418c86,34,40),(0x72778453ce5f5826,35,44),(0xaed42373e059bbfe,36,42),(0x623f03041c8127b1e,36,56),(0x48e5abb23686c09b,38,48),(0xa9ecbde89c266ef,39,48),(0x57da6c9ecf5be926,40,44),(0x243f7e36f346693f,41,44),(0x4d951870ceb093e,41,48),(0x2ad6768e551a962b,42,46),(0x7f82756d76c633a,42,48),(0x68a12623598b22582,43,43),(0x666db343c10770dee,44,46),(0xb42e012829129b3ba,46,56),(0x34fff01ff2251e620,48,48),(0x571601011a49d73d4,49,52),(0x529c8e515ff6f8f73,50,50),(0x2a66fcde5a4ec1b05,52,56)]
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
theorem conclusion : AffineWireTree.Solves t10045 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10045

namespace W113Vega13.C00.N10046
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10046
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10046.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xb3d5e431f8fc322e,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0x32934ebb6b0b7bca,0x1001010111102,[.raw 2 0x1f7755f 8 0x12d020204013702]⟩,⟨2,0x65e1fdc8cbbb37e2,0x1001010101120,[.raw 2 0x1f7775f 10 0x1350202040137020404]⟩,⟨2,0x1269f7fe10da54152,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201360132012e06]⟩,⟨2,0x3643c43a4d1f15d8,0x100102111100,[.raw 2 0x37df55f 10 0x1360132012e06012b02]⟩,⟨2,0x639f05b73450ea1c,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,0x432b901fcd250ed6,0x1001010200111,[.raw 2 0x1f77fd5 25 0x1320130012b06053705350534052d052b0620021d020f0f11]⟩,⟨2,0x16db35b909e7b2f8,0x110101010021,[.raw 2 0x35dddfd 10 0x1370204040135020204]⟩,⟨2,0x43c118eaefa31270,0x110101211000,[.raw 2 0x35ddd7f 25 0x53705350534052d052b0620021d020f0f1101320130012b06]⟩,⟨2,0x1b8758eda1b2068,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020137020204]⟩,⟨2,0x10982674f32636878,0x110201000011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x27364848dc594faa,0x110021000111,[.raw 2 0x35fdfd5 21 0x12e02053705350534052d052b021d0618020f0f11]⟩,⟨2,0x520c4c91cc21ef40,0x11011002011,[.raw 2 0x3d75ff5 10 0x136012e012c06013202]⟩,⟨2,0x3be4795fb9772092,0x110012000111,[.raw 2 0x35f7fd5 10 0x12e0201360132012b06]⟩,⟨2,0xdf61a4c16b0cc34,0x1011200011,[.raw 2 0x3f75ff5 12 0x1340130012b060132020a04]⟩,⟨2,0x1a35fc162377aee0,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10046.length) := [(0x123c01747af155c0,13,13),(0xf194f3a137405d50,13,14),(0x648fc60f4bd0cab8,13,29),(0x3b6971f820d06a72,13,50),(0x766cfda13d5b0c2e,14,47),(0x89927531ea535d6a,14,50),(0x2cd29fd3d40059a1e,14,52),(0x776eccf413839b1c,14,53),(0x620455f42b922cc4,15,15),(0x28743bb09c00870f8,15,44),(0x5ffbc1199b2a4a14,15,46),(0x3948f5ed2bbd1c54,15,55),(0xb9e907bc8085f538,17,50),(0x858052b5a7c4e716,17,53),(0x718d57221ecdada2,18,50),(0xa5a31520ef4433ec,21,43),(0x59ed46a2e55bab24,21,53),(0xd5fa55a293ca6d5c,21,55),(0x13b84b077a9c22b48,22,36),(0x34e777275a58f23ba,22,46),(0x8733c9b36c30fd64,22,52),(0x7a4c04eace48e4b2,22,53),(0x38af5f693df7b62ac,23,35),(0x167e1095029d5dca8,24,37),(0x23b269b7928952bc,24,38),(0xcd100ab7a2db296,24,40),(0xf922bc6fabaaba,24,41),(0x6acc0983a1c0ce6,24,42),(0x11483197f8240016,24,53),(0xa014baf706c4fbe0,25,29),(0x632b3c52b4a65000,25,32),(0x55ee957d757372c0,25,35),(0x18f43c09e3452ded0,25,43),(0x2af4c44bc4f50e67a,25,44),(0xcb7a9dc5042958c6,25,49),(0x142ed33c45d39584c,26,35),(0xb58018655057fb80,26,50),(0x1c9911557ffb97044,26,53),(0x21d984bba8b43686,28,45),(0x2990391d68c41724,28,46),(0x6434e0234bb551a,29,40),(0x7bf7797fe6e7bca,29,41),(0x127ded9bea3daeb0,29,45),(0xa532a7f68fbc3c56,29,48),(0x3c78dcafe4ea462d8,29,52),(0x10174a74620fbba1a,29,55),(0x9d1dd3119b91775c,30,35),(0x3cc7c33034489f8c,30,44),(0xed068a1f9e521ae8,31,44),(0x11f84e8188615e0b0,32,32),(0x25667312f8cee5d34,32,35),(0x1f8f64d3a4f912d38,32,36),(0x8081a1e1fb01f186,32,46),(0x26013779a360358aa,32,52),(0xbb8958f00781f5c0,32,53),(0xcc4b13bb9df763d4,33,35),(0x14ca17add43ff328e,33,44),(0x174f0ec2e030340e2,33,46),(0x56e2dc38f6995404,33,50),(0x3480c1c93a1c8cfe6,33,55),(0x8149d4285ea1df8,35,39),(0xc162d1dd9252736,38,44),(0x98205f064ee6e7b,38,46),(0x55866e581339ee4,38,48),(0x1030fc018e3fc416,38,53),(0x2d9e4e0b736d1f94,38,55),(0xc26c7a47b214903,39,48),(0x2959566f6c80ea30,40,44),(0x29d81e66bafbb80,40,48),(0x38c1502a227b5c5,41,48),(0x353228437536c516,42,46),(0xe229146d12ba596,42,48),(0x1a4859db3b7f24ee9,43,43),(0x497371e2efd7eded,49,52),(0x549fcbd525c2884f,49,53)]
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
theorem conclusion : AffineWireTree.Solves t10046 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10046

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve10046 : AffineWireTree.Solves t10046 goal := N10046.conclusion
theorem solve10045 : AffineWireTree.Solves t10045 goal := N10045.conclusion
theorem solve10044 : AffineWireTree.Solves t10044 goal := N10044.conclusion
theorem solve10043 : AffineWireTree.Solves t10043 goal := AffineWireTree.combine t10043 l10043 goal solve10044 solve10045
theorem solve10042 : AffineWireTree.Solves t10042 goal := AffineWireTree.combine t10042 l10042 goal solve10043 solve10046
theorem solve10041 : AffineWireTree.Solves t10041 goal := N10041.conclusion
theorem solve10040 : AffineWireTree.Solves t10040 goal := AffineWireTree.combine t10040 l10040 goal solve10041 solve10042
theorem solve10039 : AffineWireTree.Solves t10039 goal := N10039.conclusion
theorem solve10038 : AffineWireTree.Solves t10038 goal := N10038.conclusion
theorem solve10037 : AffineWireTree.Solves t10037 goal := N10037.conclusion
theorem solve10036 : AffineWireTree.Solves t10036 goal := AffineWireTree.combine t10036 l10036 goal solve10037 solve10038
theorem solve10035 : AffineWireTree.Solves t10035 goal := AffineWireTree.combine t10035 l10035 goal solve10036 solve10039
theorem solve10034 : AffineWireTree.Solves t10034 goal := AffineWireTree.combine t10034 l10034 goal solve10035 solve10040
theorem solve10033 : AffineWireTree.Solves t10033 goal := N10033.conclusion
theorem solve10032 : AffineWireTree.Solves t10032 goal := N10032.conclusion
theorem solve10031 : AffineWireTree.Solves t10031 goal := N10031.conclusion
theorem solve10030 : AffineWireTree.Solves t10030 goal := AffineWireTree.combine t10030 l10030 goal solve10031 solve10032
theorem solve10029 : AffineWireTree.Solves t10029 goal := N10029.conclusion
theorem solve10028 : AffineWireTree.Solves t10028 goal := AffineWireTree.combine t10028 l10028 goal solve10029 solve10030
theorem solve10027 : AffineWireTree.Solves t10027 goal := N10027.conclusion
theorem solve10026 : AffineWireTree.Solves t10026 goal := N10026.conclusion
theorem solve10025 : AffineWireTree.Solves t10025 goal := N10025.conclusion
theorem solve10024 : AffineWireTree.Solves t10024 goal := AffineWireTree.combine t10024 l10024 goal solve10025 solve10026
theorem solve10023 : AffineWireTree.Solves t10023 goal := N10023.conclusion
theorem solve10022 : AffineWireTree.Solves t10022 goal := AffineWireTree.combine t10022 l10022 goal solve10023 solve10024
theorem solve10021 : AffineWireTree.Solves t10021 goal := AffineWireTree.combine t10021 l10021 goal solve10022 solve10027
theorem solve10020 : AffineWireTree.Solves t10020 goal := AffineWireTree.combine t10020 l10020 goal solve10021 solve10028
theorem solve10019 : AffineWireTree.Solves t10019 goal := AffineWireTree.combine t10019 l10019 goal solve10020 solve10033
theorem solve10018 : AffineWireTree.Solves t10018 goal := N10018.conclusion
theorem solve10017 : AffineWireTree.Solves t10017 goal := AffineWireTree.combine t10017 l10017 goal solve10018 solve10019
theorem solve10016 : AffineWireTree.Solves t10016 goal := N10016.conclusion
theorem solve10015 : AffineWireTree.Solves t10015 goal := N10015.conclusion
theorem solve10014 : AffineWireTree.Solves t10014 goal := N10014.conclusion
theorem solve10013 : AffineWireTree.Solves t10013 goal := AffineWireTree.combine t10013 l10013 goal solve10014 solve10015
theorem solve10012 : AffineWireTree.Solves t10012 goal := AffineWireTree.combine t10012 l10012 goal solve10013 solve10016
theorem solve10011 : AffineWireTree.Solves t10011 goal := N10011.conclusion
theorem solve10010 : AffineWireTree.Solves t10010 goal := AffineWireTree.combine t10010 l10010 goal solve10011 solve10012
theorem solve10009 : AffineWireTree.Solves t10009 goal := N10009.conclusion
theorem solve10008 : AffineWireTree.Solves t10008 goal := N10008.conclusion
theorem solve10007 : AffineWireTree.Solves t10007 goal := AffineWireTree.combine t10007 l10007 goal solve10008 solve10009
theorem solve10006 : AffineWireTree.Solves t10006 goal := N10006.conclusion
theorem solve10005 : AffineWireTree.Solves t10005 goal := AffineWireTree.combine t10005 l10005 goal solve10006 solve10007
theorem solve10004 : AffineWireTree.Solves t10004 goal := AffineWireTree.combine t10004 l10004 goal solve10005 solve10010
theorem solve10003 : AffineWireTree.Solves t10003 goal := N10003.conclusion
theorem solve10002 : AffineWireTree.Solves t10002 goal := AffineWireTree.combine t10002 l10002 goal solve10003 solve10004
theorem solve10001 : AffineWireTree.Solves t10001 goal := N10001.conclusion
theorem solve10000 : AffineWireTree.Solves t10000 goal := N10000.conclusion
theorem solve9999 : AffineWireTree.Solves t9999 goal := AffineWireTree.combine t9999 l9999 goal solve10000 solve10001
theorem solve9998 : AffineWireTree.Solves t9998 goal := N9998.conclusion
theorem solve9997 : AffineWireTree.Solves t9997 goal := AffineWireTree.combine t9997 l9997 goal solve9998 solve9999
theorem solve9996 : AffineWireTree.Solves t9996 goal := AffineWireTree.combine t9996 l9996 goal solve9997 solve10002
theorem solve9995 : AffineWireTree.Solves t9995 goal := N9995.conclusion
theorem solve9994 : AffineWireTree.Solves t9994 goal := AffineWireTree.combine t9994 l9994 goal solve9995 solve9996
theorem solve9993 : AffineWireTree.Solves t9993 goal := N9993.conclusion
theorem solve9992 : AffineWireTree.Solves t9992 goal := AffineWireTree.combine t9992 l9992 goal solve9993 solve9994
theorem solve9991 : AffineWireTree.Solves t9991 goal := AffineWireTree.combine t9991 l9991 goal solve9992 solve10017
theorem solve9990 : AffineWireTree.Solves t9990 goal := N9990.conclusion
theorem solve9989 : AffineWireTree.Solves t9989 goal := N9989.conclusion
theorem solve9988 : AffineWireTree.Solves t9988 goal := N9988.conclusion
theorem solve9987 : AffineWireTree.Solves t9987 goal := AffineWireTree.combine t9987 l9987 goal solve9988 solve9989
theorem solve9986 : AffineWireTree.Solves t9986 goal := N9986.conclusion
theorem solve9985 : AffineWireTree.Solves t9985 goal := AffineWireTree.combine t9985 l9985 goal solve9986 solve9987
theorem solve9984 : AffineWireTree.Solves t9984 goal := AffineWireTree.combine t9984 l9984 goal solve9985 solve9990
theorem solve9983 : AffineWireTree.Solves t9983 goal := N9983.conclusion
theorem solve9982 : AffineWireTree.Solves t9982 goal := N9982.conclusion
theorem solve9981 : AffineWireTree.Solves t9981 goal := AffineWireTree.combine t9981 l9981 goal solve9982 solve9983
theorem solve9980 : AffineWireTree.Solves t9980 goal := N9980.conclusion
theorem solve9979 : AffineWireTree.Solves t9979 goal := N9979.conclusion
theorem solve9978 : AffineWireTree.Solves t9978 goal := AffineWireTree.combine t9978 l9978 goal solve9979 solve9980
theorem solve9977 : AffineWireTree.Solves t9977 goal := AffineWireTree.combine t9977 l9977 goal solve9978 solve9981
theorem solve9976 : AffineWireTree.Solves t9976 goal := N9976.conclusion
theorem solve9975 : AffineWireTree.Solves t9975 goal := N9975.conclusion
theorem solve9974 : AffineWireTree.Solves t9974 goal := N9974.conclusion
theorem solve9973 : AffineWireTree.Solves t9973 goal := AffineWireTree.combine t9973 l9973 goal solve9974 solve9975
theorem solve9972 : AffineWireTree.Solves t9972 goal := N9972.conclusion
theorem solve9971 : AffineWireTree.Solves t9971 goal := N9971.conclusion
theorem solve9970 : AffineWireTree.Solves t9970 goal := AffineWireTree.combine t9970 l9970 goal solve9971 solve9972
theorem solve9969 : AffineWireTree.Solves t9969 goal := AffineWireTree.combine t9969 l9969 goal solve9970 solve9973
theorem solve9968 : AffineWireTree.Solves t9968 goal := AffineWireTree.combine t9968 l9968 goal solve9969 solve9976
theorem solve9967 : AffineWireTree.Solves t9967 goal := N9967.conclusion
theorem solve9966 : AffineWireTree.Solves t9966 goal := AffineWireTree.combine t9966 l9966 goal solve9967 solve9968
theorem solve9965 : AffineWireTree.Solves t9965 goal := AffineWireTree.combine t9965 l9965 goal solve9966 solve9977
theorem solve9964 : AffineWireTree.Solves t9964 goal := N9964.conclusion
theorem solve9963 : AffineWireTree.Solves t9963 goal := AffineWireTree.combine t9963 l9963 goal solve9964 solve9965
theorem solve9962 : AffineWireTree.Solves t9962 goal := AffineWireTree.combine t9962 l9962 goal solve9963 solve9984
theorem solve9961 : AffineWireTree.Solves t9961 goal := AffineWireTree.combine t9961 l9961 goal solve9962 solve9991
theorem solve9960 : AffineWireTree.Solves t9960 goal := N9960.conclusion
theorem solve9959 : AffineWireTree.Solves t9959 goal := N9959.conclusion
theorem solve9958 : AffineWireTree.Solves t9958 goal := AffineWireTree.combine t9958 l9958 goal solve9959 solve9960
theorem solve9957 : AffineWireTree.Solves t9957 goal := N9957.conclusion
theorem solve9956 : AffineWireTree.Solves t9956 goal := N9956.conclusion
theorem solve9955 : AffineWireTree.Solves t9955 goal := N9955.conclusion
theorem solve9954 : AffineWireTree.Solves t9954 goal := AffineWireTree.combine t9954 l9954 goal solve9955 solve9956
theorem solve9953 : AffineWireTree.Solves t9953 goal := N9953.conclusion
theorem solve9952 : AffineWireTree.Solves t9952 goal := AffineWireTree.combine t9952 l9952 goal solve9953 solve9954
theorem solve9951 : AffineWireTree.Solves t9951 goal := N9951.conclusion
theorem solve9950 : AffineWireTree.Solves t9950 goal := AffineWireTree.combine t9950 l9950 goal solve9951 solve9952
theorem solve9949 : AffineWireTree.Solves t9949 goal := AffineWireTree.combine t9949 l9949 goal solve9950 solve9957
theorem solve9948 : AffineWireTree.Solves t9948 goal := AffineWireTree.combine t9948 l9948 goal solve9949 solve9958
theorem solve9947 : AffineWireTree.Solves t9947 goal := N9947.conclusion
theorem solve9946 : AffineWireTree.Solves t9946 goal := N9946.conclusion
theorem solve9945 : AffineWireTree.Solves t9945 goal := N9945.conclusion
theorem solve9944 : AffineWireTree.Solves t9944 goal := N9944.conclusion
theorem solve9943 : AffineWireTree.Solves t9943 goal := AffineWireTree.combine t9943 l9943 goal solve9944 solve9945
theorem solve9942 : AffineWireTree.Solves t9942 goal := AffineWireTree.combine t9942 l9942 goal solve9943 solve9946
theorem solve9941 : AffineWireTree.Solves t9941 goal := AffineWireTree.combine t9941 l9941 goal solve9942 solve9947
theorem solve9940 : AffineWireTree.Solves t9940 goal := N9940.conclusion
theorem solve9939 : AffineWireTree.Solves t9939 goal := N9939.conclusion
theorem solve9938 : AffineWireTree.Solves t9938 goal := N9938.conclusion
theorem solve9937 : AffineWireTree.Solves t9937 goal := AffineWireTree.combine t9937 l9937 goal solve9938 solve9939
theorem solve9936 : AffineWireTree.Solves t9936 goal := N9936.conclusion
theorem solve9935 : AffineWireTree.Solves t9935 goal := AffineWireTree.combine t9935 l9935 goal solve9936 solve9937
theorem solve9934 : AffineWireTree.Solves t9934 goal := AffineWireTree.combine t9934 l9934 goal solve9935 solve9940
theorem solve9933 : AffineWireTree.Solves t9933 goal := AffineWireTree.combine t9933 l9933 goal solve9934 solve9941
theorem solve9932 : AffineWireTree.Solves t9932 goal := AffineWireTree.combine t9932 l9932 goal solve9933 solve9948
theorem solve9931 : AffineWireTree.Solves t9931 goal := N9931.conclusion
theorem solve9930 : AffineWireTree.Solves t9930 goal := N9930.conclusion
theorem solve9929 : AffineWireTree.Solves t9929 goal := N9929.conclusion
theorem solve9928 : AffineWireTree.Solves t9928 goal := N9928.conclusion
theorem solve9927 : AffineWireTree.Solves t9927 goal := N9927.conclusion
theorem solve9926 : AffineWireTree.Solves t9926 goal := AffineWireTree.combine t9926 l9926 goal solve9927 solve9928
theorem solve9925 : AffineWireTree.Solves t9925 goal := AffineWireTree.combine t9925 l9925 goal solve9926 solve9929
theorem solve9924 : AffineWireTree.Solves t9924 goal := AffineWireTree.combine t9924 l9924 goal solve9925 solve9930
theorem solve9923 : AffineWireTree.Solves t9923 goal := AffineWireTree.combine t9923 l9923 goal solve9924 solve9931
theorem solve9922 : AffineWireTree.Solves t9922 goal := N9922.conclusion
theorem solve9921 : AffineWireTree.Solves t9921 goal := N9921.conclusion
theorem solve9920 : AffineWireTree.Solves t9920 goal := AffineWireTree.combine t9920 l9920 goal solve9921 solve9922
theorem solve9919 : AffineWireTree.Solves t9919 goal := AffineWireTree.combine t9919 l9919 goal solve9920 solve9923
theorem solve9918 : AffineWireTree.Solves t9918 goal := AffineWireTree.combine t9918 l9918 goal solve9919 solve9932
theorem solve9917 : AffineWireTree.Solves t9917 goal := AffineWireTree.combine t9917 l9917 goal solve9918 solve9961
theorem solve9916 : AffineWireTree.Solves t9916 goal := AffineWireTree.combine t9916 l9916 goal solve9917 solve10034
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
    have v9882 : Valid t9882 x := by
      refine push_valid 38 t9881 ⟨l9881, false⟩ x v9881 ?_
      change 0 ≤ evalLinear l9881 x
      rw [e9881]
      exact hpos 6460 (by decide)
    have e9882 : evalLinear l9882 x = signedMass w 5255 := eval_mask w 5255 l9882 (by decide +kernel)
    have v9916 : Valid t9916 x := by
      refine push_valid 38 t9882 ⟨negLinear l9882, true⟩ x v9882 ?_
      change 0 < evalLinear (negLinear l9882) x
      rw [evalLinear_neg, e9882]
      exact neg_pos.mpr (hneg 5255 (by decide))
    exact solve9916 x (fun j => hw.nonneg _) (weights_mass w hw) v9916
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1.H2 := W113Vega13.PhysicalCase.solution
