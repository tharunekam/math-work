import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
def t16284 := AffineClosure.positive t16283 l16283
def l16284 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t16285 := AffineClosure.positive t16284 l16284
def l16285 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t16305 := AffineClosure.negative t16285 l16285
def l16305 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,1,-1,-1]
def t16547 := AffineClosure.negative t16305 l16305
def l16547 : Linear 13 := ![1,-1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t16548 := AffineClosure.positive t16547 l16547
def l16548 : Linear 13 := ![1,-1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t16549 := AffineClosure.positive t16548 l16548
def l16549 : Linear 13 := ![-1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t16550 := AffineClosure.positive t16549 l16549
def t16551 := AffineClosure.negative t16549 l16549
def l16551 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,-1]
def t16552 := AffineClosure.positive t16551 l16551
def l16552 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,1,-1,1]
def t16553 := AffineClosure.positive t16552 l16552
def l16553 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t16554 := AffineClosure.positive t16553 l16553
def t16555 := AffineClosure.negative t16553 l16553
def t16556 := AffineClosure.negative t16552 l16552
def t16557 := AffineClosure.negative t16551 l16551
def l16557 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t16558 := AffineClosure.positive t16557 l16557
def t16559 := AffineClosure.negative t16557 l16557
def t16560 := AffineClosure.negative t16548 l16548
def l16560 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,-1]
def t16561 := AffineClosure.positive t16560 l16560
def t16562 := AffineClosure.negative t16560 l16560
def l16562 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t16563 := AffineClosure.positive t16562 l16562
def t16564 := AffineClosure.negative t16562 l16562
def l16564 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t16565 := AffineClosure.positive t16564 l16564
def t16566 := AffineClosure.negative t16564 l16564
def t16567 := AffineClosure.negative t16547 l16547
def l16567 : Linear 13 := ![1,1,-1,-1,1,-1,-1,1,-1,1,-1,1,1]
def t16568 := AffineClosure.positive t16567 l16567
def l16568 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,-1]
def t16569 := AffineClosure.positive t16568 l16568
def l16569 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t16570 := AffineClosure.positive t16569 l16569
def t16571 := AffineClosure.negative t16569 l16569
def l16571 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t16572 := AffineClosure.positive t16571 l16571
def t16573 := AffineClosure.negative t16571 l16571
def l16573 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t16574 := AffineClosure.positive t16573 l16573
def t16575 := AffineClosure.negative t16573 l16573
def l16575 : Linear 13 := ![1,-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1]
def t16576 := AffineClosure.positive t16575 l16575
def t16577 := AffineClosure.negative t16575 l16575
def t16578 := AffineClosure.negative t16568 l16568
def l16578 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t16579 := AffineClosure.positive t16578 l16578
def t16580 := AffineClosure.negative t16578 l16578
def l16580 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t16581 := AffineClosure.positive t16580 l16580
def t16582 := AffineClosure.negative t16580 l16580
def t16583 := AffineClosure.negative t16567 l16567
def l16583 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t16584 := AffineClosure.positive t16583 l16583
def l16584 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t16585 := AffineClosure.positive t16584 l16584
def t16586 := AffineClosure.negative t16584 l16584
def l16586 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t16587 := AffineClosure.positive t16586 l16586
def t16588 := AffineClosure.negative t16586 l16586
def t16589 := AffineClosure.negative t16583 l16583
def l16589 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,-1]
def t16590 := AffineClosure.positive t16589 l16589
def l16590 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t16591 := AffineClosure.positive t16590 l16590
def t16592 := AffineClosure.negative t16590 l16590
def t16593 := AffineClosure.negative t16589 l16589
def l16593 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t16594 := AffineClosure.positive t16593 l16593
def t16595 := AffineClosure.negative t16593 l16593
def l16595 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t16596 := AffineClosure.positive t16595 l16595
def l16596 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t16597 := AffineClosure.positive t16596 l16596
def t16598 := AffineClosure.negative t16596 l16596
def t16599 := AffineClosure.negative t16595 l16595
def l16599 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,-1]
def t16600 := AffineClosure.positive t16599 l16599
def t16601 := AffineClosure.negative t16599 l16599
end W113Vega13.C00

namespace W113Vega13.C00.N16550
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16550
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16550.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2d662c0f920abc86a,0x120101010001,[.raw 2 0x37dddfd 30 0x12f024b391937643564334b320327022601c8232816461003900302ac17]⟩,⟨2,0x1bb22fd49aadf1658,0x110101020001,[.raw 2 0x35ddffd 32 0x12f024639233605352333052e01270a233c221a20241a0e181010140301871b]⟩,⟨2,0x18246c47d5ce63ad6,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x7d34a5057d5b0a0e,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0xd74c11bb316ea450,0x1101001021011,[.raw 2 0x177df75 25 0x136020a3905370a33052f052e1424142206200218020f0f15]⟩,⟨2,0x2e6d5ed3ca68d750,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x23b6d225130a56b66,0x102101110000,[.raw 2 0x37dd5ff 8 0x131020130020304]⟩,⟨2,0x7d808a39acb9f6f6,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x10cadce19a856f246,0x1001010121110,[.raw 2 0x1f77757 32 0x4639233605352333052e01270a233c221a20241a0e181010140301871b012f02]⟩,⟨2,0x1d0bbae89caeb2926,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020135020304]⟩,⟨2,0x2155e6d3b44ecb972,0x101101210000,[.raw 2 0x375ddff 12 0x13102013002240223020308]⟩,⟨2,0xf8c69bab849f8ce0,0x1001100111200,[.raw 2 0x1f5f57f 8 0x135020304012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16550.length) := [(0x45d2241daf59bad8,11,19),(0x91cb1c68a3254290,11,32),(0x154f5c1cd76942b7f6,11,44),(0x8b4520bd30deaad58,11,50),(0x4e85c1e8100b2de4e,11,53),(0xb55c58fc2957e2e90,11,54),(0x8f6d7eaed18ec46f0,12,54),(0x10129978def695f1dc,13,36),(0xcdb23699a771a6cc,14,36),(0x9413d91b507f8f68,14,47),(0x584682e48fad199e0,15,34),(0x63962db2dc05b217c,15,36),(0x478b5b4868d42766,15,56),(0x6fdbb15d0f48734cc,16,46),(0x5355baea9bf136f70,16,55),(0x97bf7abf649ccfc0,16,57),(0x9b3bbe466b79654d0,18,34),(0x16c380e1c8abed47d8,18,35),(0x6a51fbfb6db25b42c,18,57),(0x484034f397ac78a10,19,57),(0x9790427ba1856f6a,20,57),(0x72adaabfbad995a00,22,36),(0x2beb3cd350d834b0c,24,34),(0x1039366cb392266f6,24,44),(0x5dc8b77490ea9a0a6,24,57),(0x6ca58f89f147880e0,25,51),(0x7b05145117ea69324,26,34),(0x331c79dabdadb840c,26,36),(0x13b08e1db5fe8d8b4,26,57),(0x25a0e62bd32e16290,27,36),(0x4f4e6e76ba6be9af4,27,57),(0x53af96eba2a8ff84,29,44),(0x32b8b3595ee21552,29,47),(0x3f6f2d38b95bb7d6c,30,36),(0x2f015c23dd745e694,31,35),(0x3157be519d09f688,31,44),(0xeb6119cea05f0eb2,31,45),(0x1df91f2b93cfd10b4,31,47),(0x51bba89e38fdbe7b4,32,36),(0x1a6967ea8347745fe,32,46),(0x333ff2e529cd522d2,33,44),(0x1f4bab59aa38c30d0,33,46),(0x11fe5285931f38a96,34,53),(0x783e696ba60530458,34,56),(0x44ee44ddba25a66,35,40),(0x35308baf097db57da,35,46),(0x11ff8a43018057410c,35,48),(0x2edf26d424b9c91350,35,51),(0x154a6fbaeb2c2bf736,35,55),(0x8be131ae6ea5f0b20,35,56),(0x558aa3ea2ebce3be,36,38),(0x3ed13639661d7ebe,36,41),(0x3ee43989c57fc75,39,39),(0x8a1d475b58d6b20c,39,47),(0x8ef745fba0539deb,40,47),(0x82334d35dd609ce,41,57),(0x21ecc8265b084ceb,42,57),(0x621b7397023cda67b,44,46),(0x2bdf57589424fc3ff,44,49),(0x20ab4eb8d1e148a04,45,46),(0x32414fcc437100a7f,45,50),(0xf4afb6a41dc3c9721,45,54),(0x78abf99334f3bce97,46,48),(0x1bab4e17bb5183386,46,50),(0xea7bf0a0e6cc67c4,46,51),(0x12a4490bba12513619,47,47),(0x8d79cb87ae61b5b34,47,49),(0xcdd28474903e2d754,47,54),(0x179a762d5ee15ddf,48,54),(0x10560eb0c2bbfc4b0,48,57),(0x9fdf94de116953a0d,49,49),(0x5561688ff72bf61f4,50,55),(0x11240e53b034002c62,51,55),(0x55639011df72efd79,51,56),(0x17b9eafd24d884eca,53,54),(0x1051d5e7b92e263bb,53,56),(0x4124d28466c6f8e5a,54,54),(0x8c6b319039a9e8714,54,57),(0x2717bb2a01cd4c98a,55,55),(0x8a2a82787cd4fad79,56,56)]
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
theorem conclusion : AffineWireTree.Solves t16550 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16550

namespace W113Vega13.C00.N16554
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16554
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16554.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x14e9b00d46f489d6604448,0x1101001020011,[.raw 2 0x177dff5 14 0x13c02013b01330131022402030a]⟩,⟨2,0x21c24f952441de3e586082,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x33b0b99dc3e11547392876,0x1101001010012,[.raw 2 0x177ddf7 29 0x13c02053b0a3a143914370a330a2e322414220420021e041828032319]⟩,⟨2,0x1f99a953a3ed58b9cc8b5a,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x20b3bbee752b2e2363b968,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0xbee8e7b2d11570c2ab510,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020135020304]⟩,⟨2,0xa82adfec620bc66ba7d52,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020131020304]⟩,⟨2,0x5124597ccbd963ead94ba,0x1012010001111,[.raw 2 0x1df7f55 8 0x130020304013102]⟩,⟨2,0x22473854603f3625eea12,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13002012c020304]⟩,⟨2,0x9ee0fd701a256c9b48d24,0x1001021011001,[.raw 2 0x1f7dd7d 21 0x13802013a03330231012f012c0224022302100411]⟩,⟨2,0x4c464d3437214dde25586,0x102101110000,[.raw 2 0x37dd5ff 8 0x131020130020304]⟩,⟨2,0xd6273e83ff0ab886a9f0a,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0xacf71740e8dec281471f2,0x1021010011,[.raw 2 0x3f7ddf5 23 0x13a020a3905380f37052c022004180c10020f140b2313]⟩,⟨2,0xfb437d1d16e4febed39e,0x21001010011,[.raw 2 0x3f7ddf5 23 0x132020a3905380f37052c022004180c10020f140b2313]⟩,⟨2,0x24ebb160d7599c96ca59c,0x1001100110200,[.raw 2 0x1f5f5ff 8 0x13502012d020304]⟩,⟨2,0x673a38f05297cf9f359fe,0x1001100111200,[.raw 2 0x1f5f57f 8 0x135020304012d02]⟩,⟨2,0x19616abfde0fc78187264,0x10110101102,[.raw 2 0x3dd775f 29 0x53b0a3a143914370a330a2e322414220420021e041828032319013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16554.length) := [(0x87d8f25f329c41bf05e08,3,38),(0x29c13676874697cd2f9f6,3,39),(0x12e9bef36e6f026e014404,3,40),(0x4f5058d2741a6bd0f2ea4,3,41),(0x5df56159b38906596da59c,13,36),(0x9a9f948d31c54f3f3cb068,13,46),(0x8c8a147c7edc83fda641c,13,55),(0x3af24e4033209b5b7bff24,14,35),(0x5569b81df704a29c410468,14,36),(0x375e4784d7fe0c65c1602,14,46),(0x1120b5ea1343db27d368f2,14,51),(0x3c9440ea514caa0ba511e,14,58),(0x2a98c6cdb1ecca5c733c2e,15,55),(0x1e14bc9ff58b13d185243e,15,56),(0x29dab2f47aaee3330eb99c,16,16),(0x686f25fc2750e5e220d0,16,18),(0x5dce837e31899afb27f98,16,24),(0x2552d1b2b960c456a984,16,36),(0x56e536a3e6464695e2c,16,39),(0x1cd5b4073bd34f5d5511a8,16,55),(0x2c6327a12abe4934146f72,16,57),(0xa86a6326845fe925c5258,17,36),(0x57e7e29b57c6cb6803eb88,17,50),(0x8133ef048524f500c1dbd8,18,34),(0x594114bd66ada18290af7a,18,58),(0x271b1ba704b9910956322e,20,55),(0x4ba6284ad651384d70307a,21,46),(0x118a97f9efd8e30ca749b0,21,51),(0x1036f870116700c4302224,24,24),(0x1b9b69df8599f33b1b3c0a,24,53),(0x2aa1a81f4d7fd92bd99cec,25,46),(0x3032cf36beb4dde73c1c60,25,51),(0x477710c3e7f380cc2d7286,25,60),(0xfc9a7b1de162069a270b4,26,60),(0x2ab5e7ebc86734037fe05c,27,36),(0x7cab6bca8c026d06c37c,27,58),(0xffd32b3ef01b425d57c374,29,36),(0x2d10ee8a311f6b39c66758,29,47),(0x4daf782dfde7e7343c1ba4,29,56),(0x6f6ad459b45837514c6c04,30,57),(0x16258a1de41dd30f38650c,31,32),(0x23392b692b4472d04a55e4,31,45),(0x11d2bb7307a7099391f86c,31,47),(0x332c01d97fe4937dfc7a4c,31,50),(0x20652b26b399bdf27c384e,31,54),(0x575e4534302b81aa8ee318,31,58),(0x679ca6e4b6d064f3c457c,32,32),(0x41b2fe6ddd75f8611eb64,32,44),(0x52af5ddd9c338a82155bc0,32,46),(0x57f4c66e336ac55f52fab4,32,49),(0xff25836336a1ba0227010,32,57),(0x4dea812ccfb0e5e782026,34,42),(0x4b07f78ca2175ca5023e,35,39),(0x14d045b3bbe1b02a62005c,36,38),(0x43e598c602793fed680a8,36,39),(0x9d023de64ab90fc63685e,36,40),(0x51c3837d647fd84fc831c,36,41),(0x3b4d2b4335746f8cefea,38,58),(0x4bf73f30055aa72f256d,39,39),(0x99790f52e2d5285f45b00,39,50),(0x7cbf400a6f630c44ff3,39,51),(0xc64baef7f615088c14cfd,39,58),(0x48a973aa9663635ad96a8,40,47),(0x3caa22c5885c826ac6ac2,40,58),(0x895dbabc43b2b7415a0f8,41,55),(0xc59938fc2378206dc6d8,42,51),(0x90fe10998ad5124c6d21c9,46,59),(0x392a65c9d437a9f0fb3b8,46,60),(0x60922e9d85c500dac9778e,49,49),(0xaaded301bec688d5e9478c,49,58),(0x8c7a194398f673a942f319,50,55),(0x4d951185c761e7c7a4146d,51,55),(0x11e0ed3608d28bea81a6b6,55,59),(0x1272f97d7f268f47bf12092,56,59),(0x432aaafac6e3e812940562,57,59)]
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
theorem conclusion : AffineWireTree.Solves t16554 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16554

namespace W113Vega13.C00.N16555
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16555
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16555.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x50cea1c8acee87c2e,0x1101001210011,[.raw 2 0x177ddf5 17 0xa360535052d1e230813020d1e0d013c02]⟩,⟨2,0x18fc8235b7e4fb112c,0x1101021010011,[.raw 2 0x177ddf5 8 0x134020b04013c02]⟩,⟨2,0x8b92c804c5728c454,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13402013c020b04]⟩,⟨2,0x9cd653ed8b17b0cf4,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013c0136012c06]⟩,⟨2,0x2546b6a3e934af951c,0x110101010002,[.raw 2 0x35dddff 12 0x12f02013c0136012e020c08]⟩,⟨2,0x7bfb64855f1011400,0x1012010001111,[.raw 2 0x1df7f55 10 0x13c0136013006013102]⟩,⟨2,0xffdd1a9ceb639dc50,0x1001100111200,[.raw 2 0x1f5f57f 10 0x13c0136013506012d02]⟩,⟨2,0x22bed7403bc717998,0x1010010201111,[.raw 2 0x1df7f55 14 0x13c01360130022402230a013102]⟩,⟨2,0x5c72087a94d1f78dc,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d02013c0136013506]⟩,⟨2,0x5b079d4f843ebb6d8,0x102101111000,[.raw 2 0x37dd57f 10 0x13c0136013106013002]⟩,⟨2,0x748fdca76586db03e,0x20110101100,[.raw 2 0x3fd775f 25 0x13c0205370f360a350f320a2f0a230610020e020d0a0b1915]⟩,⟨2,0x5cfda030262cc7b8e,0x10210101100,[.raw 2 0x3df775f 29 0x13c020a3728360f350534143314314624021d02130410020e0a0b2819]⟩,⟨2,0x3b2aa45684a5c128a,0x1001010101112,[.raw 2 0x1f77757 12 0x13c0136012e020c08012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16555.length) := [(0x18a34e1f670b051f0cc,11,12),(0xbb06d2ab27bdb6da6c,11,34),(0xbbc82d1f94124bd56c,11,35),(0x4dee97b0e1bb2cbb14,12,34),(0x868e4b250ef177f058,13,36),(0x264d084df35cc3a69a,13,46),(0x17897097ff25ab2ca,13,53),(0x926080fdb41ed43f5c,13,54),(0x29d71d21b5eea344ca,13,55),(0x279bdbe3129e6b6538,14,35),(0x15c1a33276650bf71c,14,54),(0x1a79634e3354bddcc,16,16),(0x35d0927fadd0eb43bc,16,46),(0x365dcaddcc92697b52,16,55),(0xb93a70d918c31ac4e,17,54),(0x316427412765099a2c,24,35),(0xc07ac0905d599c188,24,47),(0x2e44406748c0ce4d48,25,46),(0x2a9e0f940b1251976,25,51),(0x2ad7ec93dfcb4c2d84,25,54),(0x3970c36cbf5a4ac562,26,54),(0x54a09d71504815166,26,55),(0x25dfba1a0b7f4cf9f0,28,36),(0x3cbb48efc16a7ce82,28,54),(0x5017c7e3fa1c29ad68,29,36),(0x1f47e9b0022a561c6a,29,44),(0xee83d8871b82ee888,29,54),(0xf21b79d498cddd1cc,31,50),(0x62328dd31dae0a9760,32,36),(0x26a4d8ce4b08ff685e,32,46),(0x46bca094abbc30b92,32,51),(0x3352fdaf9822931dce,32,54),(0x2b567cab2accbb538e,33,54),(0xe6b9571fa70263d88,33,55),(0x1efb6ca155b0301dde,34,53),(0x9ce1e1730da4ca1784,34,56),(0xb67ed3d987a27a6e5a,35,46),(0x850bb1bae4b8e02e9c,35,56),(0x73808f2cc02cf988ea,35,57),(0xcfe9beecd50c612,36,39),(0x45f7e6f738099ec4e,36,41),(0x375f927911b94e16,36,42),(0xe6a109f21395edbb10,36,45),(0x209b2a2cd35e77e40,36,51),(0x2bfc0c015937422578,36,57),(0x2e88f34502ba312,39,39),(0x2b7e69c7a42fa5d30,39,44),(0x12e429936812af153,39,46),(0x9420cd328ca492235,39,50),(0x328a834d243222b085,44,45),(0x9a7f7a1496e0d8f6b,44,49),(0xfb7f7aa5eda0a2c4d2,44,54),(0x634771d84c90b706c,44,55),(0x1430cb6abd6dc64229,44,58),(0x496bfe1fa53bd81d5b,45,45),(0x5ced3b6a65b9e41754,45,46),(0x80a2107faae2b27cb8,46,50),(0x29aabd07eee5f57644,46,59),(0x483b4fa3d5a669f107,47,47),(0x5dc0737ca142bc6c53,47,49),(0x435da7f32ab1cf2228,47,53),(0x637de327510bfb2375,47,58),(0x4f9bedb38609985ad2,49,49),(0x6a18fe18521424ae23,49,58),(0x4145268b50436d741b,50,54),(0xab1b6d161ef3877187,50,55),(0x4a80bd90a3e2063219,50,57),(0x3c65a94e35d66809ca,51,55),(0x1dca16a8d9ffafde91,51,56),(0x796b17a89f61693e58,53,53),(0xcf10065b4cd24c72ea,53,58),(0x600012609eb6abdb87,53,59),(0xcc18930642c0cd8cb,54,54),(0x31c0d0840fbc65ff3c,54,58),(0x4d49b7a258c328914d,55,58),(0x1c17b81435316e70f6,55,59),(0x2e3dfb1d65fffa7a19,56,56),(0x2e2a966d30b0be2a7f,56,58),(0x2cf6c1cf1f0c1055dd,56,59)]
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
theorem conclusion : AffineWireTree.Solves t16555 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16555

namespace W113Vega13.C00.N16556
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16556
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16556.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xe24c93bd742f8ce37a18a1c,0x1021010011,[.raw 2 0x3f7ddf5 23 0x13a020a3905380f37052c022004180c10020f140b2313]⟩,⟨2,0x722e391cf2c82f953e12d56,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x22680fce1eac3238f60cb300,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x2e853796e2a0cf18e777a70,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020135020304]⟩,⟨2,0xc8dd27eb47bdc0886a84884,0x21001010011,[.raw 2 0x3f7ddf5 23 0x132020a3905380f37052c022004180c10020f140b2313]⟩,⟨2,0xa1b496ca91d0e037bb5d7d8,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x9022cc2390222f245273d6,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x3e4e7e01dcb900079ed0944,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0x62c8aa29083dc195151db70,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13002012c020304]⟩,⟨2,0x2efad75b748b528bab99384,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,0x3fe0f5ab4c570954005a6a2,0x1101001011012,[.raw 2 0x177dd77 25 0x13602053914370a33052f142e3224142206200218020f1e15]⟩,⟨2,0x2f8f49d7ee6a06dc0a31a6,0x100101111200,[.raw 2 0x37dd57f 8 0x12c020304013002]⟩,⟨2,0x52892d9b99d3918534d353e,0x1011010012,[.raw 2 0x3f75df7 8 0x13a020139020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16556.length) := [(0x2e77b0515de9bd543f32a2e0,11,26),(0x17ac1d77dcb0902c8d08860,13,36),(0x9174a9fccea27ffba3368b6,13,46),(0x77e9d510af75d50187ea9a,13,55),(0x2909aca0024c96ed580f35a2,13,56),(0x5623494959d35e8b51886b74,13,59),(0x63b5dec08b033fc7ba37be6,14,48),(0x7b4fb9c2cf0d26e2fee138,14,53),(0x5a8549386d057a035368084,15,56),(0xc1a04afa77be5fcd9fd83ba,15,57),(0x177e5b56c800359fc5e9c168,16,16),(0x40450c808619eeaa1aa2a264,16,55),(0xff20e98956f9085fadd2aca,16,57),(0x9c525c09978da7267c44700,16,59),(0x6cd3943a8f6cd70d883bdda,17,44),(0x4ffc227063e796f51b137a0,17,54),(0x70c0cb9d9cb524b4d49f944,17,58),(0xa4b895feccc751b2e6db828,18,54),(0x1310cf08d407cc8178675492,19,44),(0x2ac05d704a2e3ce5257f40d6,20,59),(0x6193f1a43086391a89d5ba,21,45),(0x241e4cbfacfd5fe0bdcd3e20,22,35),(0x1a04b859e45ac801496f6206,22,45),(0x5103952b53a1bb935fb42f4,23,47),(0x197727c90a81158524a60ec0,23,50),(0x9f9f396c60b5e026947c9b6,23,54),(0x6f21d8c4297c3e06600ea00,24,24),(0xebcbab5d0c7e0a38b323c26,24,49),(0x845f66ffdf43f139c48e5fa,24,54),(0xe809aaeccbb42ad8745ab96,25,44),(0xd88e077160960c887dfb9bc,25,50),(0x113f8452ce4ae813b44893f6,25,51),(0x181c53a936c39746fa2ca20,25,53),(0xe17600accfc833a7fb809c,25,55),(0x719766afd1e8451bf0eefec8,26,35),(0x260ad7aa7a3f2899de50264,26,44),(0x7b8ab7b436eadb4f675753c,26,45),(0x78fe781c58dc01f1b5d02c,26,46),(0x18274e078b91c30b9cc1d5e6,26,54),(0x12105ab66e38190dd2248920,26,56),(0x4d3b5ffb8ef4ab5c53b585c,28,35),(0x372d6e12be8917eb9e505cc,28,58),(0x7307ce6ccc02614679e5ba0,29,36),(0xdf3c573665b2219142f7614,29,58),(0x2b01ee851f336720ba3f3f8,30,32),(0xdd4b8f320e73b011917762c,32,32),(0x191ad066376a44008410b10,32,46),(0x771e67f37cf8864c8c0b75a,32,58),(0x388735d47070f8619979bb04,32,59),(0x8a41a79f1ceba14ca8d6e78,33,36),(0x3f1e9e50cf9300c05520394,33,44),(0xc3aa1dc3144a16bdfd8fb04,33,45),(0x243886cbe5a184f7abf4fe62,33,59),(0x1d72d554a141db768d70c2e,34,40),(0x1edb2e23691d616b6827a88,35,38),(0x6fabec4611bf30747e30164,35,39),(0x1a8e7410ff8fa256194d772,35,42),(0x86ef4bb87c8aded8416507c,36,38),(0x9c6a8867ed731ec5ccca0a,36,40),(0x83cdf38a217025a4134b484,36,41),(0xb10c01707c2e1dd2ba7ae,38,46),(0x1966a1e472cde328660159e,38,58),(0x2785ce8025c4719735db1d,38,59),(0x114b2b635737b13e8b9db8e,39,50),(0x983d415ae88f405325eb83,39,53),(0x1422a93f09d60417b43c9b6,39,54),(0xe22ea6c8067cb658f9ed18,39,59),(0x1a44c8af1d4afbd8b4603df,40,47),(0x1486c1cc5da37207566e134,40,51),(0x1b62daa1e1af7fbb949766,41,47),(0x352f694ccaa9f903e09a500,41,55),(0x2c1ff48b6ad4beb57fe884,41,56),(0x2595d9c91fcb82c17c2ef19,41,59),(0x2511a08a94a1f442ccdcc9c,42,51),(0x444298deb0c6e5685590ed,42,54),(0x5b7f0de6d0959676e8d9eb5,44,44),(0x22f59f69275f421a82a731d2,50,55),(0x5444a020e0deca142e5de3c,53,53),(0x19e26702cd2cf33f41fa4686,53,58)]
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
theorem conclusion : AffineWireTree.Solves t16556 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16556

namespace W113Vega13.C00.N16558
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16558
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16558.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1bafec6aa63fde7b38928,0x21011000011,[.raw 2 0x3f75ff5 23 0x13b02193a0a360a350a320a220421022002190c0f2d13]⟩,⟨2,0x10d44e36ef84a9a896bfc,0x11012000011,[.raw 2 0x3d77ff5 10 0x13b02012c020c020306]⟩,⟨2,0xd5b2839a772fe2f4fb00,0x12011000011,[.raw 2 0x3df5ff5 25 0x13b020a3a0a360535053305310a22022106180211140b1915]⟩,⟨2,0x1c20ae3e4f569d13a8de,0x112011000011,[.raw 2 0x35f5ff5 10 0x13b020b040135020304]⟩,⟨2,0x2ad7c30c45c92593d420e,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x13dffb7f5a735983d1132,0x1001010210011,[.raw 2 0x1f77df5 14 0x134022204013b013a012c020308]⟩,⟨2,0x7277f3760281f89801a2,0x1001012010011,[.raw 2 0x1f77df5 12 0x13402013b013a012c020308]⟩,⟨2,0x101ae0b67ece26231d2ce,0x1001010111002,[.raw 2 0x1f7757f 18 0x138022204013b013a01360133012c02240c]⟩,⟨2,0x48cc9b80bd9b6f7e4cea,0x1120100111100,[.raw 2 0x17df55f 23 0x193a0a360a350a320a220421022002190c0f2d13013b02]⟩,⟨2,0x68ca4be8c63eba626426,0x1102001011011,[.raw 2 0x17fdd75 27 0x136020f3b0a3a05370f330a31052c0a240a220220061802101417]⟩,⟨2,0x3277684d0bef34f1cdf6,0x1101001011012,[.raw 2 0x177dd77 25 0x13602053914370a33052f142e3224142206200218020f1e15]⟩,⟨2,0x649b5d02c4d297056da,0x110101000112,[.raw 2 0x35ddfd7 18 0x13b013a01360133012c02240c0138022204]⟩,⟨2,0x1370935c176cd0c1402,0x21001010011,[.raw 2 0x3f7ddf5 25 0x13202053a0a3905380f37052c021e04180a10040f140b2815]⟩,⟨2,0xaae874c20b6c35bd6d82,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020135020304]⟩,⟨2,0x21b0a7b69133d1bc4d9c,0x110102101100,[.raw 2 0x35df75f 12 0x13b013a012c020308013402]⟩,⟨2,0x88df62c7c8ca731d4028,0x12110100100,[.raw 2 0x3dd77df 27 0xf3b0a3a05370f330a31052c0a240a220220061802101417013602]⟩,⟨2,0x466f46a7eeebf1cb75e2,0x10110001112,[.raw 2 0x3dd7f57 16 0x133022402030601370136012c022208]⟩,⟨2,0x9be8a5b22b684ab12440,0x1120110101100,[.raw 2 0x17d775f 25 0x53a0a3905380f37052c021e04180a10040f140b2815013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16558.length) := [(0xc64c23ecf012c298077fc,13,36),(0xa4f25bfb787c3426d0cda,13,46),(0xac99716aa26ad0ac2fe16,13,54),(0x21a258b180c82c865586a,13,55),(0x2483e46305b71669b6e64,13,59),(0x1af668aaba17e1afbbae4,15,36),(0x3b44c59e47e2d7da723ec,15,55),(0x2c952a35788c55b1ae150,15,58),(0x5f59ed21b914eff28af84,16,34),(0x3f14d04bf1e184de3ca72,16,58),(0xb927f16a39754bcb7262,17,44),(0x44b86c3d974f0e0847f10,17,54),(0x58b47bef1faf04c3de954,21,36),(0xdacbb75387b046161874,21,55),(0x1509bafebe012b3425368,22,35),(0x1d66a73c4d678daed5374,23,35),(0x2e93a016293549faa97c,25,35),(0x3ba3850c2ff99868bd8cc,25,46),(0x234860464238533fecd6e,25,54),(0x42ab0a2278ec1c13ad26,25,55),(0x4e2cbe4cb0bf443f9986c,25,58),(0x50ce4813bfdcf8b76ff3c,26,35),(0x2af078a0d4fd5865f1ca6,26,46),(0x48f8b90e8277199b3220,26,54),(0x51d1f2619f7de2c6c4b2e,27,51),(0xb49c3752b16714fd2e38c,29,36),(0xa87fca131f0b528f5e12,29,59),(0x533b8fdcf7580777e820,30,46),(0x37ef20e2ca00fb394324,30,58),(0x6b567ad57b1c4e858b92,31,49),(0xe93b5fc639d4dc9ff566,31,50),(0x1a435fae0eae6206bd64c,32,46),(0x28240346f4d2414b7e722,32,54),(0xcd75b4d8d718ea2b2ac2,32,55),(0x4130fad0322abbdd86d98,32,58),(0x3b878dd52baf5cd10c6f0,33,36),(0x16ae6201e654070c7e254,33,44),(0x1439bc625aa82757acfec,33,54),(0x13bb1e8efd175f6057ff80,34,56),(0x22903dca1c6ca09afce6c,35,56),(0xdf086aae69cd24304568,36,38),(0x7e74c2656fe680fc6058,36,41),(0x18a24ad79e15e7ef3deb0,36,50),(0xb4e510aa55f06edaa9c24,36,53),(0x1b2ccedd173456db03f4,38,46),(0x14d8facea24901a95e8,38,54),(0x131d207b8b7f26c3fefe,38,55),(0x30a864af9e179a9f18,39,39),(0x5996850a2b3fb4c95394,39,44),(0x228fe1ff0e772b592240,39,49),(0x51bd9390674a96e29622,39,50),(0xf1fef5102dd0d606b47,39,51),(0xb21e6255e9e84cc4de1,39,54),(0x3dd0a8c55233d33d31ed,39,55),(0x5d110a0487003069c551,39,58),(0x6e02d8bd58dc5693d67b,39,59),(0x15f001c3e0ecc332e8a4,41,51),(0x5ec49cb39c5e345c9ef,42,50),(0x2aeb96e925c6fdce7848,42,51),(0x2871d17421412353fa0fb,44,44),(0xd589cefedda09f2dd3e3c,44,50),(0x5c3397e277101d57ee574,44,53),(0x344ccda5ec8ad00f38928,44,57),(0x7283d0ca701a18b6cc129,44,58),(0x1b6a3f166737f691206a,45,46),(0xccc4525cbd808c358742,45,57),(0x8f91388cdca689e942a72,45,58),(0x592955d744618007b768d,47,47),(0x94b548f1ac1238f98b3e7,49,49),(0x5158fc5865c2b38a88cd8,49,51),(0xe290974472790966024c2,50,55),(0x2db63ed819649282644b9,52,53),(0x9e0fc1e93dae05cfa44f1,52,58),(0x1c7a61e19c38ce66cfb32,53,53)]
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
theorem conclusion : AffineWireTree.Solves t16558 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16558

namespace W113Vega13.C00.N16559
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16559
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16559.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xe7e5ab6,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0xb0798ff,0x2100100111100,[.raw 2 0x37df55f 6 0x13b02012b02]⟩,⟨2,0x657eae,0x1100100121100,[.raw 2 0x17df75f 8 0x13b020132020704]⟩,⟨2,0x1134780,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x5f609bf,0x2001011010011,[.raw 2 0x3f75df5 6 0x13402013a02]⟩,⟨2,0x75d3931,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013b02]⟩,⟨2,0x48f34db,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0xab01b6d,0x1101001011012,[.raw 2 0x177dd77 25 0x13602053914370a33052f142e3224142206200218020f1e15]⟩,⟨2,0x4097ce6,0x1012010001111,[.raw 2 0x1df7f55 8 0x130020304013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16559.length) := [(0x33201,0,0),(0x664ec,0,1),(0x663cd,0,2),(0x66549,0,3),(0x6660f,0,4),(0x6664e,0,5),(0x6645f,0,6),(0x6638f,0,7),(0x66514,0,8),(0x664a7,0,9),(0x6628d,0,10),(0x66166,0,11),(0x667c3,0,12),(0x332ff,1,1),(0x6669f,1,2),(0x662e4,1,3),(0x660d9,1,4),(0x66128,1,5),(0x666fd,1,6),(0x66631,1,7),(0x66408,1,8),(0x663db,1,9),(0x66999,1,10),(0x66c0e,1,11),(0x65dbd,1,12),(0x332c0,2,2),(0x663cb,2,3),(0x6636a,2,4),(0x66405,2,5),(0x66668,2,6),(0x6641e,2,7),(0x66451,2,8),(0x6645a,2,9),(0x66666,2,10),(0x6657f,2,11),(0x6632c,2,12),(0x332e5,3,3),(0x66682,3,4),(0x665d0,3,5),(0x662a8,3,6),(0x664a3,3,7),(0x664b2,3,8),(0x664e8,3,9),(0x66269,3,10),(0x661f4,3,11),(0x6675d,3,12),(0x369ed51d,3,16),(0x177e48ac4,3,35),(0x552afea2,3,44),(0xbc0c344,3,45),(0x559e5171,3,52),(0x3339f,4,4),(0x6661b,4,5),(0x66116,4,6),(0x6656e,4,7),(0x6650f,4,8),(0x66500,4,9),(0x66126,4,10),(0x66297,4,11),(0x667c8,4,12),(0x3327a,5,5),(0x66178,5,6),(0x66625,5,7),(0x664d3,5,8),(0x66501,5,9),(0x662d5,5,10),(0x66498,5,11),(0x665a1,5,12),(0x333e2,6,6),(0x66578,6,7),(0x663ec,6,8),(0x663f8,6,9),(0x6696a,6,10),(0x66b0d,6,11),(0x65e3c,6,12),(0x3317a,7,7),(0x664d1,7,8),(0x664dc,7,9),(0x66374,7,10),(0x660e5,7,11),(0x6675e,7,12),(0x33251,8,8),(0x664db,8,9),(0x66411,8,10),(0x663f6,8,11),(0x6653d,8,12),(0x3326e,9,9),(0x6641c,9,10),(0x66421,9,11),(0x6655e,9,12),(0x33489,10,10),(0x6679d,10,11),(0x66092,10,12),(0x33130,11,11),(0x663d9,11,12),(0x333b5,12,12),(0x1f476d64,13,36),(0x57363e9,15,46),(0x2b2801c,15,49),(0x4c0ff9c0,16,46),(0x57d96b3,21,55),(0x145b324a,24,46),(0xde24e7c,24,49),(0x4c3c3d1,24,54),(0x143d5a31,24,55),(0x876a674,24,58),(0xa619464,25,55),(0xc6b6882,26,55),(0x3609488,29,44),(0xff26bf4,30,55),(0xba5d34e,31,51),(0x430999,32,39),(0xdd61ee3,34,35),(0x1b036ff5,34,44),(0x7f42c03,34,49),(0x1b72160,35,39),(0xb6b3f2b1,35,46),(0x19a4ed5a,35,49),(0x25fc4f5b,35,50),(0x23b1a1df,35,51),(0x2025cf66,35,53),(0x3ba302dd,35,54),(0xf1620238,35,55),(0x910d794f,35,58),(0x61f6db6,36,38),(0x1b97b65,36,39),(0x5a04985,36,41),(0x159a4d6,36,42),(0x93a4fdf1,36,44),(0x152dffb0,36,45),(0x6e8ac3dc,36,47),(0x5487e087,36,49),(0xb106ccba,36,50),(0xc62a825d,36,51),(0x68ad53c1,36,55),(0xd1d3d415,36,58),(0x1cf31b3,39,44),(0xe5217,39,47),(0x2f76254,39,50),(0xfa1bca,39,51),(0x1cb6b85,39,55),(0xd84ca2,39,58),(0x865c7,39,59),(0xba6d56b4,44,46),(0x1042e9c9,44,49),(0x7ba7e93,44,50),(0x35fb278e,44,54),(0x18c3870e,44,55),(0x3093958,44,58),(0x26a33a6,45,46),(0x1671685a,45,50),(0xa7e6039d,46,50),(0x4d5dc94d,46,51),(0x72497808,46,52),(0x585dedb,46,55),(0x3f64f3fe,47,49),(0x2b2474ca,49,49),(0x29ac986b,49,50),(0x2d37212e,49,51),(0x2e6aea30,49,52),(0x2155cf0d,50,50),(0x125ce27e,50,54),(0xa8c65153,50,55),(0x3f43a414,51,54),(0x82cd8e8d,51,55),(0x641d4282,51,58),(0x5be8c2a,52,54),(0x1eb27762,52,55),(0x2f2ab2d9,52,58),(0x137dc510,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xeb17b,![40,21,-20,6,34,-12,19,-9,-22,-22,-7,-10,-13]),(0x11015f,![18,-32,3,6,-4,-14,-23,25,0,0,5,40,-24]),(0xe601d,![14,-39,-15,20,29,18,-40,8,6,6,-39,-31,40])]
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
theorem conclusion : AffineWireTree.Solves t16559 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16559

namespace W113Vega13.C00.N16561
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16561
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16561.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x8ff9d8336a1a82d69b4cf4,0x12011000011,[.raw 2 0x3df5ff5 16 0x139013801370203080135020b020306]⟩,⟨2,0x60170227f68df6c59cfed4,0x11012000011,[.raw 2 0x3d77ff5 16 0x13901380137020308012c020c020306]⟩,⟨2,0x1cc1d61dfd67b9f89222ce,0x112011000011,[.raw 2 0x35f5ff5 16 0x13901380137020b02030a0135020304]⟩,⟨2,0x7d2852e1fe0daeb09e2bc2,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020135020304]⟩,⟨2,0x7732dd8285740a63b1a0ec,0x1101001011012,[.raw 2 0x177dd77 16 0x1360201370133012c0224022202030c]⟩,⟨2,0xa2e824d328470b397fb2d4,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x1684bba84b55e75bc2ca2e,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0xb7e08cc9953efedad52e8,0x1112001000011,[.raw 2 0x15fdff5 25 0x13801370136060539053305310a220220021f06180a030f11]⟩,⟨2,0x4720e0b98f7e44cd894c,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020131020304]⟩,⟨2,0x188be0522bbe99529176ba,0x1001012010011,[.raw 2 0x1f77df5 12 0x1340201380137012c040308]⟩,⟨2,0x2c31e06354f8b3efa1d3d2,0x102101110000,[.raw 2 0x37dd5ff 8 0x131020130020304]⟩,⟨2,0x131ffd53c495c32ef04152,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x80e5809826050d2b9c200,0x1001100111200,[.raw 2 0x1f5f57f 8 0x135020304012d02]⟩,⟨2,0x1cb60fa9787378dafa2e6,0x101101210000,[.raw 2 0x375ddff 12 0x13102013002240223020308]⟩,⟨2,0x194444c64c49ac841e255c,0x10110100102,[.raw 2 0x3dd77df 16 0x1370133012c0224022202030c013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16561.length) := [(0x11c63b9213a7c55f3924324,3,16),(0x133e0168eafd3306783bdd0,13,34),(0x21fb06e27716b5b0b7c58f8,13,36),(0x193a476709054a660a66948,13,46),(0x105e0dc04a5c71cd28bebf0,15,34),(0x261fe8900c52aae62aafa4,15,36),(0xb8b397248c08a6d52cc9ee,15,46),(0x35a5c7c677fc8fb15c2dc,15,54),(0x10f90b7dd10c53e6e77dc2,15,55),(0xf3d3a56bd19b77522650d8,16,34),(0x118ef39270a1fb920edf532,16,51),(0x6e2e9d3c207ca3502cc8ae,16,54),(0x281e24e0929c6a4291a36c,17,54),(0x3ad05c0338e43510873c74,17,56),(0x13d145678d058c0dc6ada50,18,35),(0xc364ae95c2b57629aa03dc,18,44),(0x75c615730290a302d2e77a,18,54),(0x18f040e3a89fb5af45ddac,18,57),(0x1865eacb3d3840c1b1aa84,20,55),(0xa0e7185caa7ef379cb5230,21,55),(0x2fdd9e573ade22d39d2335c,22,35),(0x24780c2fcde7a3187293858,22,36),(0xffd8ec57e64068c837d9ce,22,45),(0xe890c35ebb91fdf6a9e588,22,55),(0x3af3bbf5dd654bb38f713c,22,57),(0x1e40de5c1e93c4a13ecf95a,23,56),(0x9326f3272a3dcc56d282e8,24,24),(0x10d531ac9116ccc9c86f6a6,25,51),(0x13e568d6820fdcd7508aa42,25,54),(0x8466064bcca0cb9d87e28c,26,46),(0xefa84f9e3eccb81892e7aa,28,57),(0x8be6f8847ec3ac4940a7a4,29,36),(0x148b6c0e733bb4726f6c9bc,31,35),(0x198f9e47b299c1501adf73a,31,47),(0x79d3261fd9c007b70834,32,44),(0x6b641e90e89992542a836,32,46),(0x4978649186e4fb9293f8d0,32,54),(0x508dafc4fd6bafbfaeaf8a,32,55),(0xcc6c8a485cdc1582d263f6,32,56),(0x2141455e9b0ea1183c17930,33,36),(0xdef67d48f0fec20ab47df2,33,45),(0xff612f48d7fadb76ed1400,33,54),(0xe857ea82114768961c5836,33,55),(0xcdea146cfcd7e99993eb9e,33,56),(0x5ced72f79c3b18a843e2a,35,42),(0x5d984e97beabbb5dca0f88,36,38),(0x6bddfa0736702fe120bb28,36,41),(0x257f5625234ead7f3a5b4c,36,50),(0x10ebcd232d3dc658d2eeaae,36,53),(0x78a2d534aa39d9e624f55,38,47),(0x2c78614d40ca4aa535aa6d,38,54),(0x19265c1169a68cfb10ec3f,38,55),(0x28f19993cb3665e81f11b,39,47),(0x1796bd14bf4a045c54d4ab,39,50),(0x75a70a56f89a0722be7ef,39,51),(0x2385b78fe8b06a6b340302,39,56),(0x11e1c3b10b0ea36f10fe7c,40,47),(0x198bca1fcb97917d0866e9,40,57),(0x8418da1ccb7941c39c4eb,41,47),(0x246668326df088c0d08a4c,41,55),(0xe1683894e77d4203df333,42,50),(0xa87ce1c48d5fa67b56557,42,51),(0x295f606ff23f7b35b8b833,42,56),(0xf88c37b0b9a81a392326d,42,57),(0x173eaf0a971fd99e1da6dc3,44,44),(0x1e10faf1b524d169073f98a,44,46),(0x20d228288d12ef3da72c0bc,44,50),(0x81228f3ec0988c58aa6360,44,53),(0x27a775f4828503c4c7e73e9,44,56),(0xac585bf56a3b4effe5467f,45,50),(0x85eba9c35ccfeca5c64d3f,45,51),(0x3627bb3a1b55183eaafea,46,53),(0xda2dfc6b123cf114b81054,50,55),(0x2c6eac0b57b19bc254c3e4d,51,57),(0x3a4bb5980e8549d4beefd0,53,53),(0x1a034b26fad3f9fb2fc756f,53,57),(0x18132b96e23133045f36a46,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t16561 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16561

namespace W113Vega13.C00.N16563
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16563
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16563.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xe8bb4f3e0508a6,0x1102001011011,[.raw 2 0x17fdd75 25 0x136020a380f370f330a310a240a220220021e06180a031415]⟩,⟨2,0x124820640fea670,0x1001012010011,[.raw 2 0x1f77df5 12 0x1340201380137012c040308]⟩,⟨2,0x1deeeda89d6112,0x1101001011012,[.raw 2 0x177dd77 27 0x13602053914370a330a2f192e3224142206200218020f0a031e17]⟩,⟨2,0x134e81e091b9388,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x7caa8675e988b2,0x1001011010021,[.raw 2 0x1f75dfd 8 0x134020138020304]⟩,⟨2,0x90e234354b343c,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x9edbd4a745d26,0x21001010011,[.raw 2 0x3f7ddf5 27 0x132021439143705310a2414230a22081f08180810060f1e0b3717]⟩,⟨2,0xb4cd63acfc0fe2,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13a020131020304]⟩,⟨2,0x3ba7b9fedbbc1c,0x1010010201111,[.raw 2 0x1df7f55 12 0x13002240223020308013102]⟩,⟨2,0x5939c55510cb80,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020135020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16563.length) := [(0x49b319187dfde70,3,54),(0x8f1271c4936e06c,7,54),(0x164aa71cafe44e6c,7,55),(0x1520bf659b12e62,7,57),(0x418f49b26acd168,13,36),(0x3b0cc084ac19d32,13,46),(0x4e06eeadc9b243e,13,54),(0x4caa2fab14cd92,15,46),(0x183f38c246c3986,15,55),(0x9a7d21897fd8e4,16,36),(0x2fa2b706257e298,16,46),(0x358e9ce8f3381c,16,47),(0x1dcb366f7fa17da,16,54),(0x50d20d4fc2290ee,16,55),(0xec71d0b7a5bff4,16,58),(0x2166a9140b324d8,18,49),(0x96b04beb05b06c,23,49),(0x13b1e9233875d14,24,24),(0x38d82ccf1954bfc,24,34),(0x1b0d7453e3e398,24,36),(0x9c89be4a4c1196,24,53),(0x4b6e9177cefeec,24,55),(0x373c7ce416ab686,24,56),(0x3efc2ef60e3d3f6,24,58),(0x1546668183b78ba,25,46),(0x1bded6eb1704b86,25,51),(0x5c6bc77ff023aa,26,58),(0x1235e40ef340bea,27,56),(0xca71250c8f81f4,29,36),(0x567e537deb9a1a,29,56),(0x9af30ce8f2779e,29,58),(0x8f323b0ef24da0,30,44),(0x191e46dc5f9f204,30,46),(0x204fb0bab3914e,30,51),(0x56f22855739d64,31,50),(0xdb4d3179db6df6,31,56),(0x168bcd133f94e28,34,49),(0x98fe701f7c1a7a4,34,55),(0x3308fa54612b368,34,57),(0xf14d74f36196466,34,58),(0x25e352df1eff90c,35,44),(0xfe39a0b6addfe70,35,46),(0x78c0dfb5692f160,35,54),(0xe06235fa3ab9f70,35,57),(0xba7d8cf12dd320,36,41),(0x3e6a1ec0b367d32,36,52),(0x25c5fe87f3da092,36,55),(0x74c82525ab46c48,36,56),(0x103ecc2c07a37fe8,36,58),(0xd93937607e130,39,44),(0x146b8167b7876b,39,51),(0x84329526193d5f,39,56),(0xb969e30cc87dc,42,51),(0x7113accf84b12b2,43,51),(0x1b98ef57ae55da3,44,44),(0x121caa2b2e6850b,44,45),(0x25ed2ee778075c0,44,50),(0x462cdd22a52fcd9,44,51),(0x26eab03e0e73ad3,45,51),(0x18a93c6d124fbb9,45,54),(0xb900f1d7b84ba5,46,49),(0x646a73681b14eea,46,50),(0x89a10f076624fc,46,52),(0x1f4b98614deb260,47,47),(0x4c1339305624f1c,47,49),(0x453ad8934b45b96,47,51),(0x277c2793a611c29,47,55),(0x3636f19eb9b4d6e,47,56),(0x9c0101f975c7c55,49,50),(0xa106c1f69540a6,49,53),(0x21bd3afefc9104a,50,51),(0xa5035cfb3d5fa03,50,55),(0xc1af56dbd33f549,50,57),(0x459a926799a33a9,51,55),(0x1a91fed7880a4b4,51,56),(0x8a9b351e980fee9,52,53),(0xb535479c2952f38,52,55),(0x10de839843440ef,52,58),(0x3422770cc10b4a,53,56),(0x5855b9776936e91,54,58),(0xcb46d95f6508c9,55,56),(0x21170a6ee7377f1,58,58)]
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
theorem conclusion : AffineWireTree.Solves t16563 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16563

namespace W113Vega13.C00.N16565
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16565
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16565.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x10a7a5a2ede9d38a90,0x1102001010011,[.raw 2 0x17fddf5 27 0x13b02233a0f390f3723331422041f041e06180210040f140b2817]⟩,⟨2,0x100a2b44a887de49fc,0x1101001010012,[.raw 2 0x177ddf7 27 0x13b02053914370a330a2f192e3224142206200218020f46031e17]⟩,⟨2,0x1138040fb1a272610,0x1102001011011,[.raw 2 0x17fdd75 29 0x136020a3a05391438193719330a310a2f052e0a22061e0c18020f2819]⟩,⟨2,0x1596350faf7342e72,0x1001012010011,[.raw 2 0x1f77df5 10 0x13402013a0139012d06]⟩,⟨2,0x3aa4936e0a59486ca,0x1101001011012,[.raw 2 0x177dd77 27 0x13602053914370a330a2f192e3224142206200218020f0a031e17]⟩,⟨2,0x811e200a5322fd06e,0x21011010011,[.raw 2 0x3f75df5 8 0x132020704013902]⟩,⟨2,0xa6dab1fe6a3b44734,0x1001011010021,[.raw 2 0x1f75dfd 8 0x134020138020304]⟩,⟨2,0x63488546d5e76719e,0x1001011210001,[.raw 2 0x1f75dfd 32 0x41370f360f2f0a2e052d322c022814242823101a1a190c180182190138020304]⟩,⟨2,0x10c5e222e75093b648,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x78a6e46b42bf723b2,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0xa2a898e9e9012c768,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0x4cf3a4f3d6cd23caa,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x3ca1257b506facea,0x21001010011,[.raw 2 0x3f7ddf5 27 0x132021439143705310a2414230a22081f08180810060f1e0b3717]⟩,⟨2,0x28bcf52f48360ffce,0x1112010000111,[.raw 2 0x15f7fd5 8 0x130020b04013a02]⟩,⟨2,0x4a211d4235a3eb48a,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d02013a020c04]⟩,⟨2,0x870aa6fd64dea54be,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020135020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16565.length) := [(0x31a6573ef390734de,3,39),(0x10cd52cf425b6d78ee,3,40),(0x30c1767257de6bf8c,3,41),(0x2d793ff81f0f6d8668,11,25),(0x1c7a9bed93ad99740,13,31),(0x436e13d4d032b16ff6,13,46),(0x1de992b503ae6c808a,13,54),(0x4e9c7bf10c75c7c70,13,59),(0x8ea05d18528e9bd74,15,24),(0x20ba3ce992e73bf436,15,46),(0x3eb0af04ce6723cb56,15,55),(0x2035a5bfe4714ed02a,15,57),(0x16d6a5cc527a6de6ca,15,59),(0xc72c4466ceb593742,16,46),(0x397622dcb55351f65a,16,55),(0x45db9109614d3bf852,16,57),(0x5c0bd3e83609480b94,17,35),(0x14e5f3134f38f84908,17,50),(0x104eeacd320f48230,18,35),(0x10e044767ef8526b88,18,50),(0x1c7bbcbcb596f47556,18,52),(0x1d3499eb11cadf1e22,21,51),(0x5a622a6b028040f36,22,51),(0x1df392d6ecc0f414ce,23,51),(0xfc64c1d803122179c,24,24),(0x205914666273a28b08,24,36),(0x2317372aa5f2d3a156,24,50),(0x15a8e8bfdd69f10858,24,52),(0x7baec0b4c0b74bfd8,24,53),(0x5f76a82cc4b895f0f6,25,46),(0x26ccb571c858c9c4ea,25,49),(0x355e4181174375be84,25,55),(0x51ac17cc4ca09c1408,25,57),(0x55bc314a13cc0fc0e0,29,36),(0x189b8dc8b2cce301c8,29,47),(0x81cac594af0f64bb2,29,55),(0x911b317bc6c7f4dac,29,58),(0x1e5d32de952defd02c,29,59),(0x6af2c9bf1f8aa5a50,30,31),(0xc4e3c6374b031ad98,30,46),(0x23ae4e5bc82e13ee40,30,54),(0x932911561d898b928,30,55),(0xf363739ec8164d754,31,35),(0x138357b916dfe0b7f6,31,45),(0x115e737e0a123c1c48,31,47),(0x62298c47fd00337e0,31,50),(0xe16397ed60656f01e,31,56),(0x183d43c534ca28cafa,32,44),(0x3b3211f42c39931fce,32,46),(0x4f6e6deb3dd0a963a,32,49),(0x8ee5f222a9afbcf42,32,54),(0x31e9c605f5bdf705c2,34,55),(0x4a88ff0e6f6e24c908,35,46),(0x6a8fdf96d5b0d4538,36,38),(0x495dc3d031ce3fdcc,36,39),(0x2f7e5b7132a2e71ca,36,40),(0x7833eb1cdbf348ed4,36,41),(0x4264f8359fe5efd1b,38,47),(0x515a207622c74d0e,38,58),(0x69d164e477e7b1feb,39,51),(0x714c741c22444ac40,39,56),(0x9a3832ceba01156e2,39,58),(0x2889cda2ba379f6fb,40,47),(0x1242210019c929b8b,40,58),(0x114c04f7d8a4d0b7a,41,55),(0x3fe1528147df9102b,42,51),(0x285703ead24ba8aee,43,51),(0x1405297efe624416ab,44,47),(0x19cad9ab2920eaf206,45,46),(0x3d7a3425888f55239,47,47),(0x50ade1f42041531002,47,49),(0xddd65d85b1fbef66dc,50,55),(0x260d4b87a5ad798133,50,58),(0x4943f48a02d168012,51,55),(0x27391959ae594c4d6d,55,58),(0x80c93b703953f83f9,58,58)]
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
theorem conclusion : AffineWireTree.Solves t16565 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16565

namespace W113Vega13.C00.N16566
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16566
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16566.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x1669e275a60b39b7a46f8,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13402013b020b04]⟩,⟨2,0x108faa0818c86ea699930,0x1101021010011,[.raw 2 0x177ddf5 8 0x134020b04013b02]⟩,⟨2,0x8f82a7b0df01f35d93f4,0x1101001210011,[.raw 2 0x177ddf5 27 0x53819360535052f052c4623021a02191213040e040d4b17013b02]⟩,⟨2,0xbe745edd3e8ffd5d614,0x1101201010011,[.raw 2 0x177ddf5 30 0x233823377d361e351e3423332331012a01be240a1d0c183c0b7819013b02]⟩,⟨2,0x7be7c7a21e8faf04d88,0x121001010011,[.raw 2 0x377ddf5 10 0x132020b04013b020c04]⟩,⟨2,0x1d8f581aa4e5bfd8230f0,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x2b1b18489a6c4d18b164,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x1506b96b655cfdd0edac,0x1121001000011,[.raw 2 0x177dff5 12 0x1380137013606013b020404]⟩,⟨2,0x4bc43f87162c5a86398c,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x82381f7916de9b67100c,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x212776cd0fc839171d88,0x10110201100,[.raw 2 0x3dd7f5f 27 0x13b02053819360535052f052c4623021a02191213040e040d4b17]⟩,⟨2,0x3b04c0a3bb6cafe64bd8,0x1020110101100,[.raw 2 0x1fd775f 10 0x13b020c040132020b04]⟩,⟨2,0x3c5c8cfe801ed954e414,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13a020c04012d02]⟩,⟨2,0x4989ce4d1e2765e950e0,0x20110111100,[.raw 2 0x3fd755f 12 0x13b02040401380137013606]⟩,⟨2,0x2c0f336068db33bf4a00,0x110110201100,[.raw 2 0x35d7f5f 29 0x13b020b04013a013801370336023501340132012e012b062406230417]⟩,⟨2,0x11c4592f9bf0889f1c78,0x1012010001111,[.raw 2 0x1df7f55 8 0x130020304013102]⟩,⟨2,0x21b7466e4e8e13f99bd0,0x1112010000111,[.raw 2 0x15f7fd5 8 0x130020b04013a02]⟩,⟨2,0x3290ede0bb5fc0d3da08,0x10110201110,[.raw 2 0x3dd7f57 14 0x13b02010401370136012c022208]⟩,⟨2,0x46ba00bfbf4671be8e44,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d02013a020c04]⟩,⟨2,0x8d7bb49e8ab751309ecc,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020135020304]⟩,⟨2,0x49c1744b3b515960f94,0x1010010201111,[.raw 2 0x1df7f55 12 0x13002240223020308013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16566.length) := [(0xde87833c2bb3843c53f0,13,36),(0x2d078abe63bef0fb5ab54,13,44),(0x526771ca83ea44e409ff0,13,46),(0x43c36e285a625c1bfcce8,13,54),(0x300a141c25130486a7530,13,55),(0x410732021bb0128eb0a0c,14,54),(0x73225c111cc2b3a0b638,15,24),(0x286c8681580975164a900,15,55),(0x10d4f4f66e2ae2c350edc,15,57),(0xe87ef69431b129654434,16,46),(0x23e353440dfb8957fee88,16,55),(0x1785f0180652cf9074c1c,16,57),(0x167c0872ac405d5c08d50,18,35),(0x33cefc068d3885e9d40,18,56),(0x21dabb393fafbd14ad8c,19,47),(0x1f53586d9329db2f1fe14,19,54),(0x138f47283ed80938856f0,22,46),(0x40e01db29cfdc41fb6890,24,35),(0x68388328f522163e513c,24,47),(0xb804f529af88e25e8070,24,50),(0xc5bbe7b115c82ff025a8,24,51),(0x17352e00b112a6a1eceec,24,53),(0x37822510a3b1f3129ed0,24,55),(0x116dbfaea438c2b958ebc,25,44),(0x3f3c4847737fd12ffc518,25,46),(0x75a4ea40c2b9fb78af4d4,25,54),(0x252c6d1fb9c144d041564,25,55),(0x4df0cb517eff579350cc,25,57),(0x124088177344ddb36b04,26,55),(0xabf4c18d822acc6a75ca,27,54),(0x159d1b071bb5898048116,28,54),(0x5eaf62c653b781be52b98,29,36),(0x15cd5aeb382a888d43d40,29,44),(0x2bccc418751c59e265cb4,29,47),(0x1608ebc20291b5cf112c0,29,55),(0x1428deeb738650d674428,30,46),(0x1dcddf7f2d6096feb7b3e,30,54),(0x22dd550f097d27301f800,30,55),(0x185c78cdd34c101d20af0,31,35),(0x242a88cb173041779d2b8,31,45),(0x284b293d89d1428e8dfa8,31,50),(0x1b7468bb21f0d8b462414,31,56),(0x37756c16df5b90fac4ea0,32,36),(0x54262825a661860f5ff54,32,46),(0x2bcbdf0adbcecc08cb844,32,54),(0x421da1ac0ad41e1456c52,33,54),(0xa786ab56b702abd2830dc,34,57),(0x82f7f292a4b0a7112ccb4,35,46),(0x6475d787bec7a783ac90,36,38),(0x2745179a3082213ac134,36,39),(0xa445dd60346c38fc5f08,36,41),(0x5549d849a8f87785fbc5,38,54),(0x353b115f235ba546c0da,39,50),(0x28d059e37b561a0ee314,39,51),(0x8acf9c3bc0ec88806098,39,56),(0x4f86080bae919da9806e,39,58),(0x93756cecef5f17bfdd5,41,54),(0x557c3074e8780156b23c,42,51),(0x646d07eec86ff4a815142,44,44),(0x301f79f27e704036cb46e,44,50),(0xa639adc195ce885eca5e,45,46),(0x57aba8db7af72ac3cd70c,47,49),(0x9c2284906395a960632,49,49),(0x2e0034db9f942a3703308,49,50),(0x33ea0ee8ee0cdd7479c9a,50,53),(0xbc4add16783c62d1b017e,50,55),(0x563be586af58d501a4b0,50,58),(0x55f11f8d9c6cde55b8138,52,53),(0x12ab582afc3dd0422403a,55,58),(0x8080911c65ff6571904b2,55,59),(0x35f44761a72c731b75cda,58,58)]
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
theorem conclusion : AffineWireTree.Solves t16566 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16566

namespace W113Vega13.C00.N16570
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16570
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16570.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x172e623d80d89cc50fb6c6,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xd28d02969fd11b8c3068a,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0xa5d62c9426574a990f8c2,0x102101110000,[.raw 2 0x37dd5ff 8 0x131020130020304]⟩,⟨2,0x4b116e57141fabaecf2d8,0x102101111000,[.raw 2 0x37dd57f 8 0x131020304013002]⟩,⟨2,0xef6330dc16d3dfdfbc84,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020135020304]⟩,⟨2,0x1013e421e2b7a044a164d8,0x110011001211,[.raw 2 0x35f5f75 8 0x12d020304013502]⟩,⟨2,0x12c0f0159d182d626c01ce,0x101001020011,[.raw 2 0x377dff5 23 0x13a0205320530052b14240a2302200418040f0a030f13]⟩,⟨2,0x403076847af5c1b414684,0x100101111200,[.raw 2 0x37dd57f 8 0x12c020304013002]⟩,⟨2,0x11e6a22a2c76e9f26b500,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x5a4381f1e5e451533fbf8,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020131020304]⟩,⟨2,0x32dae6593277b6c11751a,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16570.length) := [(0x4140c6030e5e966e9ac8d0,3,31),(0x14d9d62bae57b773ae894c,3,33),(0x4c7877f1378fc238c7066,3,38),(0x7652d584bb238fe5a0bd2,3,39),(0x3e14f6b5cb780dd9ce91c,3,40),(0x2609eb1c3f92ebbd3ee2e,3,42),(0x1335fa7cf1d67824d9ce0,6,39),(0x8c9bdc60481045dc1ff5b0,12,56),(0x51f7ba052df13408a04114,13,36),(0xaa66efd8a98c48bb004ce,14,43),(0x1665b6cffed2bccdf18908,15,36),(0x9ab13e1fcee89f439f79c,15,46),(0x39a0080319fd832f2ef8c,16,18),(0x3e24629786c153a5b17fd6,16,46),(0x24bf88356d0d8cc2daa064,18,35),(0x2a3045ae7d83c7126705c4,18,57),(0x26f307667bafa3c09f8032,19,58),(0x5f30cda422a15e7cea38b4,22,35),(0x1591c51c2f201e066d5c3a,22,45),(0x552094a96878e49776780,22,57),(0xa625b70da421f644f523a,23,56),(0xc3abffba0cb5c089fbe74,24,24),(0x60560f847f04b2c5fea380,24,34),(0x13d90e4f357dd24a5cfe,24,40),(0x71f02e95877527fcc9f62,24,43),(0x5704e5dfb56343cdf79e0,24,50),(0x1906d1c030a9ffc7faba06,25,51),(0x43b51f3bd57d6c26b5b60,25,56),(0x32171899b900350e7ecfc8,27,36),(0x2b57fce32b1a9efb83d3b0,28,36),(0x9f901b880a19b102bf3b0,29,35),(0x2cf34795973f15a7fa6aa,29,57),(0x258098d5721ce2cf5708,30,36),(0x170b609021adb54389442a,30,47),(0x9f159a8cbbddcd5cf43c2,30,58),(0x343df152b4e77b9e18ab48,31,35),(0x2c73d17c7e5de5efd9de2,31,45),(0x17b4fc17a344d4c2138ac6,31,47),(0x1045e496504774f1c0d0ea,31,50),(0x10a38e61fed3d6ab397d50,32,36),(0x14250ee6e5e70550f9ca08,32,47),(0x106e76aceea3958429c7c0,33,35),(0x20c918f4e6fa4048af4b1c,33,36),(0x12b84741a1f480d20f00c2,33,58),(0x4a83ae28c5e1189ffea3e,34,40),(0x59dcf95f3db1aac8be04,35,40),(0xa26646a7db424239a4ac,35,42),(0xb8370a2e8c193d303ae4,35,48),(0x191e2be2d660c36b990ba0,35,51),(0x3af64e15851bdfb3286cc,36,38),(0x653775c2113c92e9c9916,36,39),(0x87eda021d26bbc7d190a,36,40),(0x656cfea326739bcec1f20,36,41),(0x9d832bf897739d000cc72,36,42),(0x2c5464cc2c75f827373e8,38,51),(0x1881a6f2a11d0bdf6c08,39,39),(0x1c785959a662f0a66a8dc,39,44),(0x1cf77f17e3f2f43f1b872,39,50),(0x3c60b1db8b421c20a8f9b,39,53),(0x54ae31c477a461b5f5056,39,58),(0x22805130db62b465ba988,40,43),(0x356ed0dba3cc2efd88c8d,40,47),(0x1ada35ebbd4c765cc2fef,40,50),(0x127120bbab908eb3dd64d,40,57),(0x5b2ca655a466ba6db2060e,43,43),(0x294ad46cfb40b369c2c9b,43,51),(0x47b9ad96f817a578e2df83,43,56),(0x782c2669c850206f4e755,43,57),(0x3c7cfbdd11958cb82c9565,44,50),(0x68feab40bb0dbef8fb2ea7,44,58),(0x745cd02046fcfec75cc74c,45,48),(0x5fb157738f4e3c4115ec3,45,54),(0x8550bd95d31fcbeb0ad63c,46,50),(0x3f32ba6400eda70156f5b9,47,55),(0x1779f2d2b6107639ff324c,50,57),(0x6881aaeffeffa98498e278,51,57),(0xdfc76aefd29e9099f6b51,52,56),(0x1e344dbec3220093152bba,54,56),(0xfb5ffd378bea8c3d2d0f2,54,58),(0x30cf7edeb16df797d047ea,55,58),(0x16fa3279464334aedd26,56,56)]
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
theorem conclusion : AffineWireTree.Solves t16570 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16570

namespace W113Vega13.C00.N16572
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16572
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16572.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x3af2a,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,87751,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020135020304]⟩,⟨2,0x33bc8,0x121001010011,[.raw 2 0x377ddf5 31 0x143b1438053605350a3323321e2f01271423142206200210040e3c1b013a02]⟩,⟨2,84171,0x110101010002,[.raw 2 0x35dddff 10 0x12f02013a0136012e06]⟩,⟨2,71274,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,58472,0x102101110000,[.raw 2 0x37dd5ff 8 0x131020130020304]⟩,⟨2,0x1fe88,0x102101111000,[.raw 2 0x37dd57f 8 0x131020304013002]⟩,⟨2,0x1be62,0x1012010001111,[.raw 2 0x1df7f55 8 0x130020304013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16572.length) := [(6837,0,0),(13917,0,1),(13677,0,2),(13726,0,3),(13670,0,4),(13577,0,5),(13902,0,6),(13825,0,7),(13884,0,8),(13980,0,9),(13712,0,10),(13613,0,11),(13855,0,12),(6916,1,1),(13534,1,2),(14087,1,3),(13775,1,4),(13288,1,5),(13671,1,6),(14168,1,7),(13736,1,8),(13762,1,9),(14069,1,10),(13538,1,11),(13710,1,12),(6662,2,2),(14175,2,3),(13853,2,4),(13671,2,5),(13553,2,6),(14204,2,7),(13959,2,8),(13920,2,9),(14023,2,10),(13428,2,11),(13378,2,12),(6721,3,3),(13466,3,4),(13521,3,5),(14188,3,6),(13519,3,7),(13739,3,8),(13679,3,9),(13736,3,10),(13865,3,11),(14047,3,12),(0x7047e0,3,35),(0x1a3abf,3,36),(0x7ca2c,3,50),(0x3d7ce9,3,51),(8752,3,57),(6876,4,4),(14075,4,5),(13858,4,6),(13483,4,7),(13822,4,8),(13892,4,9),(13476,4,10),(13887,4,11),(13865,4,12),(7412,5,5),(13550,5,6),(13218,5,7),(13937,5,8),(13879,5,9),(13286,5,10),(14024,5,11),(13348,5,12),(6716,6,6),(14201,6,7),(13673,6,8),(13668,6,9),(14076,6,10),(13633,6,11),(13629,6,12),(6850,7,7),(13650,7,8),(13586,7,9),(13857,7,10),(13832,7,11),(14272,7,12),(6781,8,8),(13550,8,9),(13709,8,10),(13989,8,11),(13904,8,12),(6774,9,9),(13722,9,10),(13943,9,11),(13850,9,12),(6991,10,10),(13687,10,11),(13973,10,12),(6837,11,11),(13418,11,12),(6883,12,12),(14108,15,36),(47990,15,47),(0x41609,16,35),(0x1a0396,16,36),(0x24938,16,46),(0x69d8b,16,47),(0x12331a,17,36),(92940,17,59),(0xc04a5,18,35),(9384,18,49),(38334,18,50),(90251,18,56),(0x3583e,18,57),(38134,22,35),(33690,22,36),(0x8887a,23,36),(0x24d24,23,56),(0x5f6ef,24,59),(0x46c39,27,59),(0x1a8a75,28,36),(60092,28,59),(0x5f73c,29,59),(39055,31,35),(0x24c2b,32,35),(31540,32,46),(67611,32,47),(0x7c502,32,59),(0x2797c,33,35),(79099,33,59),(0x246d5d,34,57),(0x2e211,35,36),(14109,35,39),(0x38bc1,35,47),(0x28efa8,35,51),(0x180c92,35,58),(52462,36,39),(19795,36,40),(0x22c55d,36,45),(0x33601,36,46),(69518,38,59),(2128,39,44),(20112,39,46),(9082,39,47),(17158,39,57),(0xb6644,43,43),(0x34a8b,43,45),(0xbd12f,43,56),(0x12bdff,43,57),(0x527ae,44,49),(0x1a2f28,44,51),(0x260c4,45,45),(0xc377f,45,50),(0x9d057,45,51),(0x4a731,45,56),(0x2021fb,46,50),(95175,46,55),(0xfd6ce,46,56),(0xee73c,47,47),(0x24b90,47,49),(0x9cf59,47,50),(0x1b0325,47,57),(0x31ef5,47,58),(0x40667,48,57),(0xa1117,49,53),(0x8ac6f,51,52),(0x26043d,51,58),(0x56498,52,56),(0xcbbfa,53,57),(0x61b94,54,56),(32527,54,57),(0x27f78,55,59),(0x2dbfc,56,56),(71173,56,57),(0xe2087,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(547,![1,-22,-40,35,16,0,-29,34,10,10,15,-21,-29]),(478,![32,-7,19,19,17,7,-33,1,-40,-40,14,24,11]),(190,![18,-1,-22,-21,23,-4,-14,10,6,6,-27,-8,40]),(2083,![6,17,3,8,-12,-40,9,21,-4,-4,18,-11,15])]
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
theorem conclusion : AffineWireTree.Solves t16572 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16572

namespace W113Vega13.C00.N16574
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16574
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16574.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0xf82345254f1200b91eeb734,0x1012011000011,[.raw 2 0x1df5ff5 12 0x12b02013c01350131040308]⟩,⟨2,0xbc60b7f4b2e0401fe398102,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x2a575c6bb1cb6a79ed92598,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13002012c020304]⟩,⟨2,0x536ec9440884959eddeabe6,0x110010000211,[.raw 2 0x35f7ff5 10 0x13c0201350206020306]⟩,⟨2,0x2e1385c8fe68ed91b6ece78,0x210010000111,[.raw 2 0x3df7fd5 10 0x13c02013a0136013106]⟩,⟨2,0xd20714ce4c1e8c6846efd28,0x110020000111,[.raw 2 0x35fffd5 12 0x13c02013a01340131020308]⟩,⟨2,0x400b20989334ecd1e8b0d06,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020131020304]⟩,⟨2,0x2916a55b55497c49523969c,0x1012010001111,[.raw 2 0x1df7f55 10 0x13a0136013306013102]⟩,⟨2,0x1a41376a1f830f2e1c0066,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020135020304]⟩,⟨2,0xfbd7101733a60b1b4e83f1a,0x120010000111,[.raw 2 0x37f7fd5 12 0x13c02023a01360132013108]⟩,⟨2,0x12978fcad4d962005f4ef2e,0x102100111100,[.raw 2 0x37df55f 12 0x13c01350131040308012b02]⟩,⟨2,0x1a5c08307a8a69dddcc01b6,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x29559d515086b78917ba9d6,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x158ee1a68614888fab007bc2,0x110101010002,[.raw 2 0x35dddff 10 0x12f02013a0136012e06]⟩,⟨2,0x6c3e6e2610ddc3644256e86,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0x42797a38e7cfee6b689bcb0,0x210110100100,[.raw 2 0x3dd77df 10 0x13c013a013106013602]⟩,⟨2,0x32c342af5116fef5c95588a,0x2010110100100,[.raw 2 0x3dd77df 6 0x13b02013602]⟩,⟨2,0x166cc886c86a8ca6327567e,0x1201001011011,[.raw 2 0x1f7dd75 10 0x13602013c013a013106]⟩,⟨2,0x24ae0a6f7f8591b2e3e6c2,0x101201010011,[.raw 2 0x377ddf5 12 0x13601330131022408013a02]⟩,⟨2,0xc83ec5cc3e91d1b39c1c288,0x121001010011,[.raw 2 0x377ddf5 28 0x7d3c7d360196321931192f0127042601962332223c1d02c515013a02]⟩,⟨2,0x252951bd7bfe0e4323fc48a,0x2101001011011,[.raw 2 0x377dd75 6 0x13602013b02]⟩,⟨2,0x3b4e96de8f8f5c25056bc52,0x100100111120,[.raw 2 0x37df55f 6 0x13702012b02]⟩,⟨2,0x33104b1dcb3ca90052c3456,0x1101001011012,[.raw 2 0x177dd77 10 0x13602013a012f012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16574.length) := [(0x21285895c918282beb4eaa4,2,39),(0xd4b8a1341411368ff2e1456,3,40),(0x79750ff206354164f66e8b6,6,39),(0xe0ab8fef769b82f4e8c9008,13,46),(0x59555aa9e79d5b96ec247b8,15,36),(0x1310a50c9c810380c75a5e90,15,46),(0x9142f8d7b2f32dc4a8d0ea4,16,22),(0x1bff581fcc89676af704cefc,16,31),(0xe9179f94c536bfda431b60c,16,46),(0x1c27ea75065857f22e79b8c6,16,54),(0x14b868a0df879e69d4a6bf0,17,39),(0x1d1eb5764f2be54f78436ba8,17,55),(0x3391604424cfec6cf0be4842,18,49),(0x4885e56d2b7982b17ad694c,18,55),(0x28dada30bfeb21ca9a9ac640,18,56),(0x9197327303c155bc4731122,19,54),(0x65f3e4b018fdcdd6b5055104,20,36),(0xd17eb4bb500801c04b3538,21,39),(0x8390910a79ea845af69d7b2,21,57),(0x6033645fb6db8b263ee4c8,22,25),(0x5f788f14578e702fc3860c58,22,35),(0x3e93c8aea57324fae753b4c,23,34),(0x1dec26a2016bf135051f58c2,23,50),(0x547bd8f13a65c83b813b640,24,24),(0x3dc4686bba09bca1218aafc,24,25),(0x11f4f6348c095026dae03572,25,46),(0x14c3dd607216e1a3787bb014,25,51),(0x1dbbd520ffe3bdf095c898d4,25,53),(0x2a142b37532ba5ffcde257d8,26,57),(0x7f8e75ac088d555743730f4,27,50),(0x1749a005b1ace0ff4fa07a0a,28,57),(0x1b3fe4e8b0cb12ab2dba15aa,29,47),(0x3b67e46a30c9c98e2488366,29,57),(0x383bd3ff2d3529626e5f6d8,31,32),(0x428b2e901653fa39476ebb28,31,50),(0x6be5aa9e9a38a7d29f72c40,31,55),(0xe07c811c5183083373599f6,31,60),(0xc240acbb5a09ec0984e0f58,32,44),(0x11f5c99a199d8c99423e34f8,32,46),(0x4d1566662700aa166bb2e62,35,40),(0x35610c167fc6ba36b79398e,35,42),(0x6363ee57ab7dc3b16544aa0,36,38),(0x122a2efc18e80e20019d36b2,36,40),(0x7e530ce19a0f79f3c5a3f42,36,41),(0x6ff6e089cf2283be972fc32,36,42),(0x2c9179c60d46aeaf0d28f4d,38,57),(0x51aaf8c982fa263f344a21,39,43),(0x2b01dcd628c0c9acd64a54,39,44),(0x1794fb7acf8383c9e5bb663,39,46),(0x2de59f6904004773927dad8,39,50),(0x611f53e1722deb7a408992b,39,51),(0x4e6c7a2b1fceb7b0bd69b1c,39,53),(0x3ee5d6a5ef236039225ac2f,40,43),(0x1b8e539edc8232c490a7ef9,40,46),(0x74096f15125c044f2af0ee,40,47),(0x1e764e86118887a30308215,40,50),(0xf98756a88e43fd9aa1253a,40,58),(0x3b2e12715675089a1f509e,41,43),(0xc2102f06313bc606287ea4,41,46),(0x3cd67897673c0e04d64f3c1,41,60),(0x39319a03796d8817378926d,42,50),(0x6a09030d61c2e74b0dabb066,44,55),(0x7961eabb022ddef55b7ee466,48,56),(0x3bc5195b2d5cbc4118950ed3,49,50),(0x58228506a0143172989c9b30,50,57),(0x18542cb53c732208701a3b2b,53,57),(0x47f43d519f901d1a9303140a,54,54),(0x180e2cdd1cecee59110af86a,54,55),(0x60e04a32132f67bd0e5b8f,54,56)]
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
theorem conclusion : AffineWireTree.Solves t16574 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16574

namespace W113Vega13.C00.N16576
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16576
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16576.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xafa6dca5dc5fa15bd8,0x2101001011011,[.raw 2 0x377dd75 6 0x13602013b02]⟩,⟨2,0x18cbe863571d9de3afc,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x9dbf782722c7096532,0x121001010011,[.raw 2 0x377ddf5 8 0x132020b04013a02]⟩,⟨2,0x15c27b28f28f731de06,0x1001001210001,[.raw 2 0x1f7ddfd 25 0x13d02053805370f3305310a2f14220a1e021808101e032815]⟩,⟨2,0xa5434acb44c23a25d6,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013c02]⟩,⟨2,0x122475a691e59a603bc,0x110101010002,[.raw 2 0x35dddff 10 0x12f02013a0136012e06]⟩,⟨2,0x28220d7f7fd9aba7e8,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020135020304]⟩,⟨2,0x491213eb3cf6e38ce,0x1001010100112,[.raw 2 0x1f777d7 12 0x13b0136012e06012f020304]⟩,⟨2,0x82c1cb2160371ed56a,0x1001010101112,[.raw 2 0x1f77757 10 0x13a0136012e06012f02]⟩,⟨2,0xad42ec9892fb365192,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13c02012d02]⟩,⟨2,0x26c6f1e8ec8b4ffbc2,0x1001001110002,[.raw 2 0x1f7d5ff 12 0x13d0201330224020b020308]⟩,⟨2,0x129f8612cf32617a92,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020131020304]⟩,⟨2,0xf2785d02155174012,0x1020110101100,[.raw 2 0x1fd775f 8 0x13a020132020b04]⟩,⟨2,0x1e6751ddeeecb17242,0x110210000111,[.raw 2 0x35f7fd5 10 0x1330224020b06013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16576.length) := [(0x1e113bb5b244c03dea,13,56),(0x176e91fd1b4b092966,14,56),(0x14a12224c815ac3fd5a,14,57),(0xbb32e0e1e3ac040c36,15,47),(0x42587cc47728ed70da,15,51),(0x1e422e5c4c9b3b998aa,16,56),(0x2dcb9eedd13095a6,17,54),(0x16e7dc7ab5571f54c,18,35),(0x28323d1c56b4fcc97be,18,50),(0x3fb874dcd1f5ae79e4,18,54),(0x198546d7d36cae5ae0,18,56),(0x8b7c77734c909262e0,18,57),(0xe68d9ec08d045cc9ce,18,61),(0x17df45c9432cce74434,19,56),(0x10bfafce6d849f451c0,20,56),(0x26e35ea5bafb021428c,22,35),(0x1fc12951d5d1d66d0cc,22,56),(0x277122f6f803ef1fef8,23,56),(0x1d42db19e71bc34f824,23,61),(0x3e5c82fb71fca99a7f0,24,35),(0x51c6f1b233edff342a,24,54),(0x1bf7571abe0f58088ae,24,57),(0x399619846f7cdae360,31,35),(0x2e3dec92faeb116445a,31,50),(0xfcac244dd26d4d6380,31,56),(0x20cbaf4d31ea9427dc8,32,46),(0x28901972e0bc97303f8,34,59),(0x2937d914155ad0d208,35,38),(0x1526e3183cfe5df756,35,40),(0x2fdba3c3d727e1233fe,35,46),(0x33a3b5b521c83e2afd4,35,51),(0x3c117c4219f1b3697a,36,38),(0x96e47157ad5f555cf6,36,39),(0x5af7f9a8634714c754,36,40),(0x2187edc4462b71e3380,36,43),(0x7fcb31e95d8a2422e12,36,47),(0x1b60151adae980d3c6c,36,49),(0xcd1de4c09a295e2b22,36,50),(0x3915902bd5ed0402392,36,53),(0xbb709b1100163750782,36,59),(0x24c8f7098080057e402,36,60),(0xc9865636ab9dc4db3,38,46),(0xc8b08a99b1922760,38,47),(0x2c7d75bffbe2fe3e1d,39,46),(0x34bb818f60d54b3ff2,39,49),(0x41871c4e49a621174a,39,50),(0x5dbec8abbb33335b1,40,57),(0x12da172b15f99b7d35,42,56),(0x261960fddcc96228b35,43,43),(0x2ada34bdc5f2dd63573,43,61),(0x20f0f6d5e37f4eaa16a,44,44),(0x1627f12f5d7bc04949c,44,46),(0x31c84c66900e8947359,44,47),(0x65946adb02f6c924150,44,49),(0xb6c0360ae07fcfcfffc,44,51),(0xd3fa075659aa73a3b53,44,54),(0x350deebabeb63770759,44,55),(0x19bfe01c621bf6f6037,45,45),(0xe5a694125f028c9cc9,45,47),(0x78a010605ea0202f136,45,51),(0x5b1711a15002d3b399d,45,54),(0x561e9c0bc9bb8acc2b9,46,50),(0x6321ac20d6865ef7eb,46,54),(0x46fd7a2a60ce326f4f6,46,59),(0x5f5f795f8cf489b9f3a,47,47),(0xa9304033ba6577ecc04,47,57),(0x3f70ae4a04fc87afd67,48,56),(0x6c1266119b11c6aa87a,49,50),(0xe4bee81e1dd0254b105,51,52),(0x1d39f1454fcb572c4cf,51,57),(0x71e7a0f9ca0a5bed417,51,59),(0xcc715c3d81d2fe0269,54,54),(0x31b349e42e85860d249,54,56),(0x17659f71e299ccc6c1a,54,57),(0x5f915bed96fe75bfd66,54,61),(0x281a4a20647785761d4,56,56),(0x214d1dd4484f3407504,57,57),(0x43724591733e7e75334,61,61)]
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
theorem conclusion : AffineWireTree.Solves t16576 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16576

namespace W113Vega13.C00.N16577
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16577
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16577.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x10849a579a6f290f0,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013c02]⟩,⟨2,0x1891abdf453ece780,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x5f5f8c68918ef4c8,0x1021011000011,[.raw 2 0x1f75ff5 14 0x12b02013d0135012f022302030a]⟩,⟨2,0x7a2a967154a450,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020135020304]⟩,⟨2,0x99328a27714085f0,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13c02012d02]⟩,⟨2,0x4ff06c825ae739f0,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x56dae7dc5c877588,0x1101001021011,[.raw 2 0x177df75 29 0x13602053d143b0f390537053305320a2f0a230a2204200418020f1919]⟩,⟨2,0xb65ce4ba88e0d5a2,0x110101020001,[.raw 2 0x35ddffd 16 0x12f02013d013a01390136013502230c]⟩,⟨2,0x13697840987f9fcd6,0x110101010002,[.raw 2 0x35dddff 10 0x12f02013a0136012e06]⟩,⟨2,0xcf7caa886e5c880,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020131020304]⟩,⟨2,0x14c987d7b525808f0,0x1001201110001,[.raw 2 0x1f7d5fd 14 0x13c013b0136012f012e0a013d02]⟩,⟨2,0x33ff24e70b076e18,0x1001010101112,[.raw 2 0x1f77757 10 0x13a0136012e06012f02]⟩,⟨2,0x5d86c14a71cde8b0,0x110210000111,[.raw 2 0x35f7fd5 17 0x13d0130012f012e0224020b020d013c02]⟩,⟨2,0x18834e12fd3940a0,0x1001010121110,[.raw 2 0x1f77757 16 0x13d013a01390136013502230c012f02]⟩,⟨2,0x5e1451f212666688,0x1020110101100,[.raw 2 0x1fd775f 8 0x13a020132020b04]⟩,⟨2,0x44b794f5ecc6f20,0x2101001011011,[.raw 2 0x377dd75 6 0x13602013b02]⟩,⟨2,0x8d80c770158830,0x1102001011011,[.raw 2 0x17fdd75 10 0x13602013a0133013106]⟩,⟨2,0xfa34fecd6516a38,0x1010010201111,[.raw 2 0x1df7f55 14 0x13a01360133022402230a013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16577.length) := [(0x5e2743ce04da64f5c,0,56),(0xa8ff8c1a0e8153dc0,3,3),(0x7d657dea9ae705c30,3,35),(0x5a87b73eb60d9c7c0,3,57),(0x168bb6e0a4d9cb0b58,12,46),(0x47ccfd54cfac9cee0,15,36),(0x21b04cdac6a95f500,18,35),(0x3ba035a138e586710,18,50),(0x1df82ed1126a10fbc,18,56),(0x2e73795c510c6361c,22,56),(0x7d5995f20f2172f8,24,35),(0x9435ba8c6e47ca00,24,36),(0x7186dc95d54ff51ec,26,35),(0x1bde651d43da961b4,28,35),(0x1b7a60073eeb1b0cc,31,35),(0x2b825566373512ae0,31,50),(0x24b298badd8a72730,32,46),(0x157cdf84d4ccce1c,35,40),(0x1e1ee070cf3cc9fba,35,46),(0xc9ee64cbfc2a52cdc,35,51),(0x1290d810838add57cc,35,61),(0x196574e27f724e08,36,38),(0x7985c8bb551d27b0,36,40),(0x1692af9a56e70ee8f0,36,50),(0x30e1056dc3ddaf2dc,36,56),(0x2e368e8bf5fe01b08,36,60),(0x10bb02e681feb23df8,36,61),(0x18f02c451badef18,38,46),(0x9aabd7a6331fd0d,38,47),(0xe7c0d067f12f490,38,51),(0x62fe7710e11a908,39,46),(0xa0a808c754743c0,39,47),(0x272bbf40cf89e3ac,39,50),(0x9f7dfaa1c383ef0,39,53),(0x2fa51b25b6ccd79f,40,47),(0x377c1454b278a9c58,43,43),(0x3016b21e85e2df94c,43,56),(0x2948cf73de0f799e4,43,59),(0x5a8277017a5bc1f18,44,44),(0x74939aa0038a67edc,44,46),(0x1221ff1a09d9bdd37,44,47),(0x5a559b47759b52ac8,44,50),(0xa3c02dd7d1072708c,44,54),(0xb6f4cd617afc68194,44,61),(0x442abe1af04c3c288,45,47),(0xd6d7d0e9c7661849c,45,51),(0x72dde2a6be2f5bf8c,45,61),(0x12c4505d3c2f7478,46,53),(0x5cd9775d3f1f6b8dc,46,56),(0x40c881a4a119fd748,46,59),(0x4792eb3910953f774,46,60),(0x22f98645761a09551,47,47),(0x11f848589d912270c,47,57),(0x1795a7357318d6b2c,47,61),(0x1d118d1d67b7d9038,48,56),(0x3442aaf31fcfd0260,49,49),(0x45bd327590b771dfc,49,50),(0x5d7c41af35b68a28,49,54),(0xf39a9bdd862657f8,49,55),(0x1ff88b7e62e841c2c,50,57),(0xf1619890a31ffe56c,51,57),(0x1bf6263496d985d4,51,61),(0x98ccc7cefa78af66c,52,56),(0x19f1502a309ab845c,53,54),(0x43db05242849d3d24,54,54),(0x6cd2af640d59808fe,54,56),(0x1d5bfe64876d47e34,54,57),(0x422a6de7c9a203e34,55,61),(0x88d5c89280c3884c,56,56),(0x266924d49a60f3c9a,56,58),(0x758b101be9927faf0,56,59),(0xe21575fe35986e84,57,57),(0x761820365532b3c38,57,61),(0x8eadd87feb2593e68,61,61)]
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
theorem conclusion : AffineWireTree.Solves t16577 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16577

namespace W113Vega13.C00.N16579
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16579
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16579.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x8bcd08f,0x112011000011,[.raw 2 0x35f5ff5 12 0x13a0131012b060135020304]⟩,⟨2,0x3cb1173,0x1021011000011,[.raw 2 0x1f75ff5 25 0x12b020a3a0a3905370a320531052f0a2204200418020f1915]⟩,⟨2,0x8d0af11,0x110010001211,[.raw 2 0x35f7f75 8 0x13a020135020604]⟩,⟨2,0x427ff7,0x120100111100,[.raw 2 0x37df55f 25 0xa3a0a3905370a320531052f0a2204200418020f1915012b02]⟩,⟨2,0xe30df7b,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0xb744560,0x210010001111,[.raw 2 0x3df7f55 8 0x13a020131020c04]⟩,⟨2,0x99ef866,0x1001011020011,[.raw 2 0x1f75ff5 25 0x134020a3a0a3905370a320531052f0a2204200418020f1915]⟩,⟨2,0x9ad0be,0x2110100101100,[.raw 2 0x35df75f 6 0x13902013402]⟩,⟨2,0x220caf8,0x1100110121100,[.raw 2 0x17d775f 32 0x643a19394b3832364b2c01280127032602ac240196233c18320c01c819013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16579.length) := [(0x1f468,0,0),(0x3eab9,0,1),(0x3e9e7,0,2),(0x3ea95,0,3),(0x3ea6f,0,4),(0x3e921,0,5),(0x3e8a3,0,6),(0x3ead4,0,7),(0x3e970,0,8),(0x3e968,0,9),(0x3e73e,0,10),(0x3e7a3,0,11),(0x3ea54,0,12),(0x1f2eb,1,1),(0x3e760,1,2),(0x3e670,1,3),(0x3e6fc,1,4),(0x3ea5a,1,5),(0x3eb58,1,6),(0x3e5b3,1,7),(0x3e95e,1,8),(0x3e97c,1,9),(0x3edd5,1,10),(0x3ed94,1,11),(0x3e761,1,12),(0x1f42f,2,2),(0x3e7d4,2,3),(0x3e814,2,4),(0x3e9fa,2,5),(0x3ea58,2,6),(0x3e7a9,2,7),(0x3e988,2,8),(0x3e96e,2,9),(0x3ebb5,2,10),(0x3eb90,2,11),(0x3e833,2,12),(0x1f3e1,3,3),(0x3e7fa,3,4),(0x3e99e,3,5),(0x3eadc,3,6),(0x3e625,3,7),(0x3e918,3,8),(0x3e93a,3,9),(0x3ed0f,3,10),(0x3ed06,3,11),(0x3e87f,3,12),(0x571f8f76,3,35),(0x40750c51,3,43),(0x1f42d,4,4),(0x3e9b4,4,5),(0x3ea9c,4,6),(0x3e685,4,7),(0x3e943,4,8),(0x3e949,4,9),(0x3ec07,4,10),(0x3ec4e,4,11),(0x3e889,4,12),(0x1f495,5,5),(0x3e8d2,5,6),(0x3ea63,5,7),(0x3e956,5,8),(0x3e95a,5,9),(0x3e849,5,10),(0x3e814,5,11),(0x3e963,5,12),(0x1f421,6,6),(0x3eb6b,6,7),(0x3e94f,6,8),(0x3e947,6,9),(0x3e6eb,6,10),(0x3e6de,6,11),(0x3ea59,6,12),(0x42ba46a,6,39),(0x116d2adc,6,56),(0x1f2ab,7,7),(0x3e935,7,8),(0x3e94f,7,9),(0x3ee5c,7,10),(0x3ee29,7,11),(0x3e70c,7,12),(0x10f3e3c,7,43),(0x1f4ae,8,8),(0x3e949,8,9),(0x3e981,8,10),(0x3e968,8,11),(0x3e907,8,12),(0x1f4a3,9,9),(0x3e96f,9,10),(0x3e94e,9,11),(0x3e919,9,12),(0x1f1d5,10,10),(0x3e3bf,10,11),(0x3ec08,10,12),(0x1f1e8,11,11),(0x3ebe3,11,12),(0x1f47e,12,12),(0x15f0b411,14,50),(0xd4a722,15,46),(0x26417c3b,16,36),(0x162fe2ca,16,43),(0x16bdeac2,16,54),(0x7df50d,17,39),(0x9f192e,18,39),(0x205fb9fa,18,50),(0x650b3b6,20,43),(0x2d3b50c,24,43),(0x367f58a,24,50),(0x6ffc3a9,24,58),(0x544846,31,39),(0xd6dddb2,31,50),(0x17c70fed2,34,36),(0xfdb096d8,34,43),(0x393cb212,34,44),(0x10aea375,34,45),(0xf8d82230,35,46),(0x35a54ae4,35,51),(0x9b2f2c67,35,54),(0xccdbc7ab,35,57),(0x7694296b,35,58),(0x3feab8e6,36,37),(0x1e5427,36,41),(0xc00b43,36,42),(0x8fef50a1,36,43),(0xa4f6ffd7,36,44),(0x905ea5bb,36,45),(0xcda0916,36,46),(0xa2e61d09,36,47),(0x7ec52f7a,36,49),(0xedcb5df2,36,51),(0x5e6e6c15,36,56),(0x299f87a,38,46),(0x1c9d1ac,39,43),(0x54a96e0,39,44),(0x1cd3505,39,46),(0x71b33c,39,50),(0x78049f1,39,51),(0x59b0e9f,39,54),(0x6229d5e,39,57),(0x125f66,40,43),(0x186ed0e,40,58),(0x3e3e074d,43,43),(0xc040caa5,43,50),(0x3ef4ee3d,43,56),(0x4cf68d33,43,58),(0x35a2f806,44,46),(0x949d6d6a,44,50),(0x40e512f8,44,54),(0x1126e88,44,56),(0x1dfcedf4,44,57),(0x33e595a3,46,47),(0x43c0d3ba,46,50),(0x90a37ed8,46,56),(0x35ac3fbd,47,49),(0x1ffdfc5c,47,50),(0x929d7503,47,54),(0x164502a0,47,56),(0x8a1d13d0,47,57),(0x6a2ad47a,47,58),(0x2839df,48,56),(0x68eb347f,49,50),(0xf3e4054,49,51),(0x40b605e5,49,57),(0x1e67cbb,51,54),(0x2557d014,51,56),(0x70959d50,51,58),(0x14ca286f,53,56),(0x6d4c3ace,54,56),(0x3d117d63,56,57),(0xd3c1c53,57,58),(0x4bec567,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x811e2,![13,-31,-16,-22,-18,6,17,-36,-1,-1,40,40,-14]),(0xa85c7,![13,-34,-40,-8,-18,11,8,24,9,9,30,5,-30]),(81539,![7,-20,-18,26,4,-17,14,-37,-8,-8,29,38,40])]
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
theorem conclusion : AffineWireTree.Solves t16579 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16579

namespace W113Vega13.C00.N16581
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16581
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16581.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xd92d3b267007d8d799564e4,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x2d591ed47f259b2c2ec17122,0x2001001010011,[.raw 2 0x3f7ddf5 8 0x13b020139020704]⟩,⟨2,0x7859082c9e48eedebd14596,0x1002001010011,[.raw 2 0x1ffddf5 14 0x13b02013901330131020702030a]⟩,⟨2,0x213656b5479310e6e4e42716,0x1001001010021,[.raw 2 0x1f7ddfd 25 0x13b02053805370f3305310a2f14220a1e021808101e032815]⟩,⟨2,0x7a603a0a4b2eeae6f3da60c,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x1042ab918e01816af528f644,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x415102673832770a246a142,0x1001100110200,[.raw 2 0x1f5f5ff 8 0x13502012d020304]⟩,⟨2,0x1319b124e8343e300e7e4d3e,0x1001100111200,[.raw 2 0x1f5f57f 8 0x135020304012d02]⟩,⟨2,0x24639eb75c43b73161e3482,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13002012c020304]⟩,⟨2,0x1df262b6b80a41b71b5a445c,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d02013a020304]⟩,⟨2,0x8537c766b7dba7ebd6042f2,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013a02]⟩,⟨2,0x3933a346e70be05ad7b7410,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0x5f28bb4b3561c40ee709e22,0x110101020001,[.raw 2 0x35ddffd 23 0x12f020a3b053805330a230220021e041802100a030a13]⟩,⟨2,0x423b28f49953d621ee25404,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0xe787063b296258094574fb2,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x9afbce8263f46e076dc39d8,0x102101110000,[.raw 2 0x37dd5ff 8 0x131020130020304]⟩,⟨2,0xcdefca5b22bfc7fd3b081e4,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020131020304]⟩,⟨2,0x30b1e4a1c30340a67d1c834,0x1012010001111,[.raw 2 0x1df7f55 8 0x130020304013102]⟩,⟨2,0x16fd43daf297814b8ba11ca,0x100100111120,[.raw 2 0x37df55f 6 0x13702012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16581.length) := [(0xe0aee55bfa1b3e06970d40e,3,38),(0xe6df737064122385e443b76,3,39),(0x18bae2b04f22abef65537bb2,3,40),(0x69eb4a211ead5e3e73af16c,3,41),(0x20237f0c80211a0a357fcfa,14,50),(0x81db89f87d5ca2355902d90c,14,56),(0x1c61d115ea4d051ccc5c5384,15,24),(0x44869e4ee6ffe18df45f0818,15,46),(0x102211afd246ccdc8ab44872,15,57),(0x12772bb878c123357f581b58,16,31),(0xd73dd0231a13ffe3ffcb88,16,40),(0x62d5ed7946229c1394f1364,16,46),(0x4b83720f5e628c64f22abfda,16,51),(0x544dcb70c79f747cd3f003c,16,56),(0x969f697604ccc61913572edc,16,57),(0x20a055f8e55a57139ca73068,17,35),(0x32a43f47c2c6eb93efc1b50,17,49),(0x1c1412b9b4f71b10bf6104ca,18,49),(0x3f56668542f3717b5affb3c0,18,50),(0x89f9ba460afcfa9230cf0e88,18,55),(0x25f181d24c1b66ba00f9c6a,18,56),(0x18739144cd9fa48c44f9860e,20,46),(0x14077286e962033db1413a50,21,35),(0x13c074aba91a8bc9079c7c64,21,51),(0x27dd470855a190d14015d6b2,23,50),(0x31465077568b28bb01f7b7ae,23,56),(0x368b2236cf4b43ee7d961a88,24,35),(0x3b5013a196c2feddebf480,24,40),(0x354fa865bf2bd7831840141a,24,56),(0xfb1c286cfec887359b2f5c2,25,46),(0x2ab4a93feed7b36836d9785e,25,51),(0x17999f91a4a53e97ba367d8,27,36),(0x319cd0991a5f945b28d71364,27,47),(0xfcd3ef37029d14cc060e80c,28,57),(0x99d716593be072c4ab64958,29,45),(0x22f13d606497ef1de235611c,30,31),(0x1bccd37e71cf60a038808c98,30,36),(0x2e88d654b8911c5aba1aa204,30,46),(0x349cc33357b913b2259385be,30,51),(0x8880461221c8a29b3f938c8,30,59),(0x55b7883e998fa26242a811c,31,31),(0x13f73a8806075ab9717bb55a,31,47),(0x14651a56788327b82cd15410,32,44),(0x6573d68e003a08b6598c89e,32,46),(0x881e8b019cc718fd9f978a4,33,35),(0x36cd92f37f033c4f61a79e6,34,38),(0xa4f1bd74e934b7174893f0,34,39),(0x1130c18adfc4b26204f63042,34,40),(0x1053c0b5f68536107d910932,35,42),(0xbf2c04465b3905241d35c08,36,39),(0x16aebdbf58483f69cd5925aa,36,40),(0x14ebdf98f27ce003903e9872,36,41),(0x8a29a2bb824398d0283ff9d,38,47),(0x7cd5bf9163c7b51eb9344c5,38,51),(0x4370fa3202743409b5020e0,38,57),(0x2d15d456b31cdcfaba54a1,39,39),(0xa984104b25c8fc7d22b317d,39,49),(0x218360751395f0c4a6f6ff2,39,51),(0x14969491919c94b039d4026,39,56),(0x85805a6a39bf07070ac6549,39,59),(0x75b9cd0b0ffeb70ce844e7,40,40),(0x150522291b671632f2e376a,40,43),(0x720975764ca7159032113a9,40,50),(0x42ddd8255a8a0d62018ae44,40,56),(0x80ec30acf5b08d04a3d3cc2,40,59),(0x2a48bc14cda35ef4a06cb21,41,46),(0x822d943809c0cf2d14fbcb9,41,59),(0x1066601280008a7845208bc,42,47),(0x86b4b27fe20f7968d257995,42,51),(0xdb0769cac1c54adcb54a35f,45,50),(0xbcc3cf7d1d718c1154fdf71b,49,58),(0xef768e0f00c316ee0e3acc0,55,57),(0x9159546c8eb004684008e106,56,57)]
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
theorem conclusion : AffineWireTree.Solves t16581 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16581

namespace W113Vega13.C00.N16582
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16582
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16582.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x27611,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x2aa22,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13a020304012d02]⟩,⟨2,0x19003,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d02013a020304]⟩,⟨2,13768,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013a02]⟩,⟨2,0x1d134,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,39307,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x1baa6,0x110210001111,[.raw 2 0x35f7f55 33 0xf3b2d39373823375f33052f01286e240a22261f021d0212018203019b1b013a02]⟩,⟨2,25469,0x1102001011011,[.raw 2 0x17fdd75 10 0x13602013b013a013306]⟩,⟨2,26376,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x1cc3e,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13402013b02]⟩,⟨2,0x1a019,0x1001001210011,[.raw 2 0x1f7ddf5 19 0x13a01360132012e02240223020c020f013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16582.length) := [(1578,0,0),(2944,0,1),(2159,0,2),(3790,0,3),(3667,0,4),(4545,0,5),(3423,0,6),(2618,0,7),(3834,0,8),(3781,0,9),(2930,0,10),(2829,0,11),(4747,0,12),(0x228be4,0,56),(1917,1,1),(3789,1,2),(2812,1,3),(3587,1,4),(3472,1,5),(4065,1,6),(2804,1,7),(3452,1,8),(3468,1,9),(2718,1,10),(3683,1,11),(3273,1,12),(2292,2,2),(2105,2,3),(4230,2,4),(3874,2,5),(4274,2,6),(1909,2,7),(3640,2,8),(3669,2,9),(1953,2,10),(3258,2,11),(3024,2,12),(1250,3,3),(3743,3,4),(4446,3,5),(3023,3,6),(3572,3,7),(4015,3,8),(4015,3,9),(2860,3,10),(2063,3,11),(3487,3,12),(0x5eceb4,3,35),(0x2a7462,3,36),(0x46c2b,3,47),(0x175324,3,56),(0xeb317,3,57),(2376,4,4),(2151,4,5),(2226,4,6),(3939,4,7),(3125,4,8),(3083,4,9),(2439,4,10),(4278,4,11),(3916,4,12),(899,5,5),(2674,5,6),(5299,5,7),(2622,5,8),(2626,5,9),(5592,5,10),(4226,5,11),(2417,5,12),(1899,6,6),(3901,6,7),(3039,6,8),(3044,6,9),(4347,6,10),(4064,6,11),(2816,6,12),(0x7e4ae,6,56),(777,7,7),(4139,7,8),(4156,7,9),(2452,7,10),(2413,7,11),(4955,7,12),(0x95a01,7,51),(1564,8,8),(3079,8,9),(4065,8,10),(3869,8,11),(3086,8,12),(1563,9,9),(4073,9,10),(3864,9,11),(3110,9,12),(1943,10,10),(1589,10,11),(3391,10,12),(1544,11,11),(3718,11,12),(1226,12,12),(0x345f5e,12,56),(0x28713,14,50),(16187,14,55),(0x2263e,14,56),(0x7ad65,18,35),(0xc3100,18,50),(50768,23,56),(0x5b6c1,24,35),(44016,24,54),(43269,28,36),(57616,30,46),(0x2cfde,30,51),(0x91477,31,36),(0x41507,31,50),(0x6b63f,32,46),(0xd6590,34,36),(0x1ac5e0,35,36),(0x14880f,35,43),(0x1efa3d,35,46),(0x210240,35,51),(0x1c2839,35,54),(0x1d73db,35,57),(0x19c22b,35,58),(48355,36,39),(4146,36,40),(0x24d883,36,43),(0x235747,36,46),(0x2d2c0f,36,47),(0x209a70,36,54),(0x6ec69,36,57),(0x112f44,36,59),(40879,39,46),(11915,39,47),(18022,39,51),(41551,39,54),(23017,39,57),(0x1b65c,43,55),(0x3b9f2,43,56),(0x3a997,44,50),(0x14ffb2,45,50),(0x141500,45,51),(400,45,55),(0x72d94,45,56),(0x45ed2,46,50),(0x1dda7,46,52),(0x1c1c35,46,56),(0xae058,47,49),(0x8ed20,47,55),(0x32698,48,56),(0x5209f,49,54),(0x31733,49,57),(0x1246d9,50,52),(0x431bc,50,58),(0x577d5,51,52),(0x47cb5,52,54),(66805,54,55),(0x20dd6,54,58),(0x83e93,55,57),(41711,55,58),(0x6fd5b,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(225,![33,-32,-27,10,20,17,-40,20,-19,-19,25,-22,28]),(422,![20,-12,-40,25,-27,9,-9,21,2,2,32,-10,15]),(817,![19,3,10,10,2,-26,4,29,-12,-12,9,13,-40]),(2,![7,-29,-1,14,39,-5,-40,2,7,7,-10,-14,-4]),(30344,![1,3,3,0,3,-3,1,2,-1,-1,-4,-1,-1]),(1826,![6,0,-15,20,6,3,-23,18,3,3,-1,-40,28]),(444,![18,-2,16,33,-9,-40,-26,22,-15,-15,37,29,-2]),(1573,![7,-11,-23,40,36,-4,9,-27,2,2,-25,30,15]),(54686,![0,4,2,0,0,-1,4,-1,-1,-1,-2,1,-3]),(1423,![16,12,6,-5,-23,-21,-13,40,-9,-9,18,9,-3]),(197,![14,-14,4,-40,23,-2,-17,10,8,8,-13,-18,-36]),(274,![16,10,-11,6,34,-20,-16,11,-2,-2,-40,25,29])]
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
theorem conclusion : AffineWireTree.Solves t16582 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16582

namespace W113Vega13.C00.N16585
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16585
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16585.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x914ba64cd85c7624e030,0x12011000011,[.raw 2 0x3df5ff5 10 0x13a020135020b020306]⟩,⟨2,0x4c610aef160e27093a2,0x112011000011,[.raw 2 0x35f5ff5 10 0x13a020b040135020304]⟩,⟨2,0x6ccd9e13b8a76bcb5836,0x11012000011,[.raw 2 0x3d77ff5 10 0x13a02012c020c020306]⟩,⟨2,0x797ca3395e834d91bf4,0x1100102111100,[.raw 2 0x17df55f 10 0x12c020c020306013a02]⟩,⟨2,0x4c886a4c58c401b9c894,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020135020304]⟩,⟨2,0x77f3608dd7f4fb9b6246,0x1101002010011,[.raw 2 0x177fdf5 8 0x139020138020704]⟩,⟨2,0x3a12829c3780560d9cc6,0x110011001211,[.raw 2 0x35f5f75 8 0x12d020304013502]⟩,⟨2,0x37527f590121fbdf1e34,0x102101110000,[.raw 2 0x37dd5ff 8 0x131020130020304]⟩,⟨2,0x1bfda42be49be2ca0b86,0x100101110200,[.raw 2 0x37dd5ff 8 0x12c020130020304]⟩,⟨2,0xbea7b5b8dce1a7c50b4,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x4299286071a4f388766,0x1102100110100,[.raw 2 0x17df5df 10 0x135020b04013a020304]⟩,⟨2,0x56028aa0d92d84626b2a,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x156215387cd1f3afce7c,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x9158cfd9d65fac9425e,0x1001100110200,[.raw 2 0x1f5f5ff 8 0x13502012d020304]⟩,⟨2,0x487d6e10041a3e530db2,0x10112101100,[.raw 2 0x3dd775f 8 0x138020704013902]⟩,⟨2,0x1f640aad5309baf5185e,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0x8283e80d891be4db36,0x1011010001211,[.raw 2 0x1d77f75 8 0x130020304012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16585.length) := [(0x232087756abeb57945798,3,31),(0x4b732a3332d36feacf74,3,38),(0x5e979f317c2eb45cc79e,3,40),(0x111dec89ba7b423ae3d30,12,57),(0x2d3ad985703d5a36559d8,13,36),(0x2c32b119166e53f8ed04,14,50),(0xee4c49b26cad0f41660c,14,54),(0x8925a464de6d1c99e114,15,36),(0x9bf194e8d86dfa60ac1a,15,46),(0xda03547d3df62e5ec50,16,22),(0x2355531db22c4e89c806,16,46),(0x66f392e15af71ca9af78,17,57),(0x65d58efb74f0e9c67a40,18,35),(0x37834738eb59ed83d85e,18,50),(0x10e21dea06fb46d082582,18,55),(0x395a09cc84a72f0012da8,22,35),(0x1e3a5f5b9c4d04e70d1a4,22,36),(0xd76c1fde712f6b71d60,22,43),(0x132af6c8819cd39f11380,22,58),(0x1c6b1ac57d86cb1e0208,23,50),(0x3c5df67fb6a7a92346c8,24,24),(0x46b9811e54a9307c16568,24,34),(0x197ce2c9e68673602be5c,24,51),(0x4590411a58c3362839c0,24,55),(0xf65e59111fd66db20e08,25,34),(0x74b34a5e89f1e57642e2,25,47),(0x167c38dc342747b3d2ee4,25,51),(0x1745bc989b6e4711ff726,28,36),(0x5ac9a14da4a732178392,28,58),(0xe33800f884620ce1bcd6,29,36),(0x26b51913d1bb65b824528,31,35),(0x96c43cf638208d203324,31,47),(0x30f40b7969c9f8a08cde,31,50),(0x1db3a7e82e32be84e5b00,31,51),(0xda9e7569301f17c400fe,31,55),(0x23ac5ed722092ccf7788,31,56),(0x4c8f1e2cc3665f9107da,32,36),(0x72068995f6e7cdf89122,32,46),(0x10822e25cb94192596f8,32,58),(0x2dd2648ad011d59d4896a,33,36),(0x626e70e380eb39b059f8,33,56),(0x7ab8f744460ce89119ae6,34,45),(0xc1fb3e45232457037c64,34,52),(0xbdd9b1ba48bbd9941bc,35,40),(0x1204c71407eb1d057892,35,42),(0xa0e4ca6644d131e5a3a,36,38),(0x57989f142ac5c6e8e025,36,39),(0x3d2d3533d8a14f92d3c0,36,40),(0x9eaeefa8aef23eafdb2,36,41),(0x3bb67c55ffa7c8cdcd6b,36,42),(0x1b08501f2ce551f8de9,39,50),(0x32fa9568a4af1424e5b4,39,51),(0x6cc57ae1fb821eb8fcb,39,55),(0x240fd276034b8263916d,39,56),(0x100ac5de68e5a8a95685,39,57),(0x14370b61eb73829540c2,40,47),(0x261d42aaebd32b4af37,40,50),(0x1741433006f25e327ace,40,51),(0x1a713a1e23aa5f5eed98,40,58),(0x540d3f10f5ab5fef11f,42,54),(0x13c13c70134ae8fd1eb5,42,57),(0xb6a57d0c14693a8e8292,43,48),(0x6b42e2be6517b19ec08c,43,50),(0x1ff6460dc2720fa42f763,44,56),(0x363c0beaf6051d228ad60,45,47),(0x3dab2f0cb188300d11cf6,45,51),(0x1034d5ab1711494983ca9,45,56),(0xc689086031187beba0dc,46,55),(0x1de5dffcbd39ce90b36bf,49,49),(0xbf9ea5cec1f803f15ce9,51,58),(0xc3b346c7600cdf1a39d,53,57),(0x187cf5fa040d4b0abbd0,56,56),(0x253104dc57a1d75c951f5,56,57),(0x34156b904a5e320c662a2,57,57),(0xfe2f9a5d2f311a6e6ac7,58,58)]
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
theorem conclusion : AffineWireTree.Solves t16585 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16585

namespace W113Vega13.C00.N16587
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16587
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16587.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x65fe1,0x1101002010011,[.raw 2 0x177fdf5 8 0x139020138020704]⟩,⟨2,0x20a9c,0x1100100121100,[.raw 2 0x17df75f 8 0x13a020132020704]⟩,⟨2,32251,0x11011020011,[.raw 2 0x3d75ff5 8 0x132020704013a02]⟩,⟨2,87151,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,23693,0x201101110000,[.raw 2 0x3f5d5ff 8 0x13102013b020304]⟩,⟨2,0x23a51,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13b020131020304]⟩,⟨2,0x26e7a,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020135020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16587.length) := [(2937,0,0),(5675,0,1),(5759,0,2),(5596,0,3),(5722,0,4),(5820,0,5),(5530,0,6),(5053,0,7),(5501,0,8),(4877,0,9),(4963,0,10),(6618,0,11),(5546,0,12),(2553,1,1),(5955,1,2),(5578,1,3),(5165,1,4),(6476,1,5),(6989,1,6),(5638,1,7),(6056,1,8),(4874,1,9),(5027,1,10),(7354,1,11),(2415,1,12),(3265,2,2),(5570,2,3),(5399,2,4),(5117,2,5),(5999,2,6),(4779,2,7),(4789,2,8),(4056,2,9),(5870,2,10),(7424,2,11),(5093,2,12),(2753,3,3),(5562,3,4),(5525,3,5),(5530,3,6),(5534,3,7),(5515,3,8),(5562,3,9),(5540,3,10),(5508,3,11),(5532,3,12),(0xc5c5e,3,16),(0x1ecd8,3,18),(13602,3,24),(0x1542f6,3,31),(78770,3,38),(0x1f343,3,39),(0x26c4a,3,40),(0x1aff29,3,44),(0x18d8bc,3,46),(0x6302f,3,56),(0x3692c,3,59),(2884,4,4),(5196,4,5),(4681,4,6),(5967,4,7),(4480,4,8),(5667,4,9),(6499,4,10),(5110,4,11),(6906,4,12),(2650,5,5),(5417,5,6),(5651,5,7),(5957,5,8),(6473,5,9),(5178,5,10),(4170,5,11),(6152,5,12),(3206,6,6),(4781,6,7),(6455,6,8),(5582,6,9),(4813,6,10),(5634,6,11),(4549,6,12),(2769,7,7),(5993,7,8),(6558,7,9),(5095,7,10),(3902,7,11),(7737,7,12),(0x1bb3b7,7,46),(0x12b9d1,7,56),(2246,8,8),(6111,8,9),(6228,8,10),(4553,8,11),(6531,8,12),(3584,9,9),(5238,9,10),(3557,9,11),(6560,9,12),(2687,10,10),(5656,10,11),(6063,10,12),(3741,11,11),(5456,11,12),(1219,12,12),(0x18a53,14,36),(0xd260c,16,46),(0x1c228,16,56),(7153,18,25),(0x9e09b,18,35),(0x75c5d,18,50),(0x4354d,18,52),(23360,24,25),(0x58456,24,34),(0x423f5,24,35),(2540,24,39),(4703,24,43),(4234,24,46),(62714,25,43),(0x2ddf3,25,51),(0x198b3,25,56),(0x7dadf,30,47),(0x1edd7,30,51),(47222,30,56),(0x1a947,31,34),(0x85092,31,35),(0xf9349,31,36),(64487,31,47),(0x69006,31,50),(0xf765a,34,43),(0x23ee4,34,56),(48447,35,40),(0x11f810,35,43),(0x101dc0,35,51),(0x57855,35,56),(0x1e9dc,36,39),(0x486b4,36,40),(0xee746,36,45),(70005,36,46),(0x1787f1,36,49),(0x27555a,36,51),(0x87d85,36,54),(0xb1581,36,57),(0x25609e,36,59),(12599,38,51),(42431,39,50),(73730,39,51),(97283,40,50),(56275,40,51),(32625,40,52),(22661,40,55),(0x53fe8,43,50),(0x45252,43,52),(0x1130a0,44,51),(0x1c1df,45,51),(0x15a1fd,46,50),(0x43b5e,46,52),(66424,46,55),(0x49385,47,49),(55021,47,51),(0x17bb77,49,56),(0x42dbe,50,56),(0x72c03,51,52),(0x6d95d,51,54),(0xadd50,51,56),(0xe01ee,52,59),(0x14d568,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(250,![7,-30,-7,0,10,10,11,27,-5,-5,6,10,-40]),(733,![15,40,11,0,-30,5,34,-20,-6,-21,-15,38,-28]),(2969,![29,23,8,0,-27,-32,-6,21,-25,18,40,-28,-15]),(3346,![2,-4,-4,0,-15,14,17,7,-2,-3,6,30,-40]),(1065,![40,-16,-7,0,22,0,-31,4,-17,-18,1,26,5]),(1364,![0,9,-4,0,-21,9,22,-4,-40,-13,19,7,30]),(2508,![6,40,-7,0,-13,-9,9,-14,-7,-5,-10,-1,30]),(572,![3,-2,32,0,7,-20,-7,-18,-19,-37,17,40,-5]),(22,![22,-10,3,0,33,-2,-40,12,-14,3,-27,-2,28])]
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
theorem conclusion : AffineWireTree.Solves t16587 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16587

namespace W113Vega13.C00.N16588
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16588
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16588.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,85977,0x11011020011,[.raw 2 0x3d75ff5 8 0x132020704013a02]⟩,⟨2,74999,0x1100100121100,[.raw 2 0x17df75f 8 0x13a020132020704]⟩,⟨2,41541,0x2100100111100,[.raw 2 0x37df55f 6 0x13a02012b02]⟩,⟨2,84380,0x1102111000,[.raw 2 0x3f5f57f 8 0x13b02012d020c04]⟩,⟨2,0x18c65,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x51035,0x1101002010011,[.raw 2 0x177fdf5 8 0x139020138020704]⟩,⟨2,7381,0x1201111000,[.raw 2 0x3f7d57f 10 0x13b0201300224020b06]⟩,⟨2,74169,0x1101211000,[.raw 2 0x3f5dd7f 10 0x13b02012d0222020c06]⟩,⟨2,34881,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013a02]⟩,⟨2,50241,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013b02]⟩,⟨2,42851,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020135020304]⟩,⟨2,70274,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d02013b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16588.length) := [(7052,0,0),(13328,0,1),(13520,0,2),(13852,0,3),(13995,0,4),(13458,0,5),(12882,0,6),(13645,0,7),(13555,0,8),(13510,0,9),(13525,0,10),(12867,0,11),(14657,0,12),(6771,1,1),(13604,1,2),(13538,1,3),(13483,1,4),(13648,1,5),(13762,1,6),(13815,1,7),(13591,1,8),(13650,1,9),(13565,1,10),(13853,1,11),(13011,1,12),(6679,2,2),(14114,2,3),(13283,2,4),(13754,2,5),(13528,2,6),(14027,2,7),(13626,2,8),(13659,2,9),(13871,2,10),(12973,2,11),(13839,2,12),(0x145535,3,3),(14203,3,4),(13174,3,5),(13534,3,6),(0x14bea5,3,7),(13461,3,8),(13436,3,9),(13025,3,10),(0x62a96b,3,11),(13191,3,12),(0x12927c,3,16),(0x58a28,3,31),(0x7e59e,3,34),(0x486641,3,36),(40823,3,40),(0x20f3d,3,43),(0x9fc17,3,51),(0x221db9,3,59),(6817,4,4),(13611,4,5),(13047,4,6),(13776,4,7),(13598,4,8),(13549,4,9),(13828,4,10),(12502,4,11),(14816,4,12),(6756,5,5),(13840,5,6),(13343,5,7),(13578,5,8),(13541,5,9),(13437,5,10),(14143,5,11),(13045,5,12),(7167,6,6),(13719,6,7),(13667,6,8),(13654,6,9),(13679,6,10),(14189,6,11),(12419,6,12),(6287,7,7),(13453,7,8),(13432,7,9),(13196,7,10),(14382,7,11),(13428,7,12),(0x25dad6,7,36),(0x3f09c,7,46),(0x2596e,7,47),(0xb3ec2,7,51),(6796,8,8),(13573,8,9),(13532,8,10),(13804,8,11),(13411,8,12),(6785,9,9),(13535,9,10),(13751,9,11),(13462,9,12),(6630,10,10),(14312,10,11),(13064,10,12),(6339,11,11),(13336,11,12),(0x45bc8e,11,36),(0x19a6e6,11,47),(7424,12,12),(0x82586,12,52),(0x285e0,16,36),(0x8ff20,16,46),(48150,16,47),(0x9a85c,18,35),(0x67963,18,52),(0x44815,23,51),(0x29f7e,24,35),(0x1a621,24,46),(0x5465c,24,47),(0x68888,24,51),(1512,24,57),(0x35fe1,29,36),(27526,30,56),(0x8f0a2,31,35),(0x219ac,31,45),(0x8f3c5,31,47),(0x33a9f,31,50),(67857,31,55),(0x2653e,34,52),(36583,35,39),(0x2d672,35,40),(0x24991c,35,51),(0x210f64,36,36),(0x1c105,36,39),(0x3bebb,36,40),(0x24862e,36,43),(0xc6778,36,47),(0x1dcaa2,36,51),(95740,36,54),(876,39,50),(63561,39,51),(39591,39,52),(75161,40,50),(82274,40,51),(48858,40,59),(0x217391,43,50),(0x7cb87,43,51),(0x230e3,43,54),(0x6555e,44,47),(0x22282c,45,51),(0x2e99a,45,56),(0x105673,46,50),(22105,46,51),(0x8b109,46,52),(0x1452e8,46,55),(0x207ed,46,59),(0x799b1,47,49),(0xdcc29,47,55),(55524,47,58),(0xa997c,49,56),(0x20168,50,56),(0x9a7d9,51,56),(0x26c1e,52,57),(0x2cf20,52,58),(0x14628d,55,56),(0xa0bf3,56,59),(0x74788,57,58),(0x37152,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1633,![1,-27,-4,4,21,-1,-11,40,5,5,-7,9,-22]),(2049,![26,-11,2,0,24,-10,-29,-3,-3,-3,-7,-18,40]),(104,![9,-2,19,-38,22,-14,-3,-28,-5,-5,-20,40,-14])]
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
theorem conclusion : AffineWireTree.Solves t16588 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16588

namespace W113Vega13.C00.N16591
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16591
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16591.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,68868,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x238f1,0x120101010001,[.raw 2 0x37dddfd 27 0x12f022d3b05371436143319320227012628220a180e16020d6417]⟩,⟨2,93947,0x110101020001,[.raw 2 0x35ddffd 37 0x12f02029d3b01be3a01cd3701af365f3550330f320527052601a023441a6c182c0d04e71b]⟩,⟨2,93398,0x1101021010011,[.raw 2 0x177ddf5 8 0x134020b04013902]⟩,⟨2,2641,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,47433,0x102101111000,[.raw 2 0x37dd57f 8 0x131020304013002]⟩,⟨2,0x22051,0x1001100111200,[.raw 2 0x1f5f57f 8 0x135020304012d02]⟩,⟨2,0x1e7e8,0x1012010001111,[.raw 2 0x1df7f55 8 0x130020304013102]⟩,⟨2,0x1abd4,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020135020304]⟩,⟨2,0x2a8d3,0x20110101100,[.raw 2 0x3fd775f 10 0x139020132020c020b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16591.length) := [(1223,0,0),(3482,0,1),(3140,0,2),(3012,0,3),(3085,0,4),(3446,0,5),(3921,0,6),(2843,0,7),(3541,0,8),(2665,0,9),(2497,0,10),(3038,0,11),(3106,0,12),(1373,1,1),(2926,1,2),(3382,1,3),(3445,1,4),(2908,1,5),(2705,1,6),(3433,1,7),(2927,1,8),(3101,1,9),(3351,1,10),(2746,1,11),(3240,1,12),(1819,2,2),(3322,2,3),(2933,2,4),(3491,2,5),(3012,2,6),(2589,2,7),(2780,2,8),(3186,2,9),(3091,2,10),(3792,2,11),(2664,2,12),(275,3,3),(3815,3,4),(3607,3,5),(2732,3,6),(3511,3,7),(2604,3,8),(3596,3,9),(1817,3,10),(3912,3,11),(3214,3,12),(1269,4,4),(2679,4,5),(3483,4,6),(2626,4,7),(3664,4,8),(3741,4,9),(3444,4,10),(2249,4,11),(2305,4,12),(1991,5,5),(3474,5,6),(3164,5,7),(2280,5,8),(2006,5,9),(3157,5,10),(4264,5,11),(3110,5,12),(1358,6,6),(3943,6,7),(2218,6,8),(2346,6,9),(3148,6,10),(3427,6,11),(3832,6,12),(1429,7,7),(3794,7,8),(3130,7,9),(2958,7,10),(2375,7,11),(2873,7,12),(1468,8,8),(3910,8,9),(3459,8,10),(2455,8,11),(3220,8,12),(1658,9,9),(3453,9,10),(2749,9,11),(3561,9,12),(1250,10,10),(3261,10,11),(3547,10,12),(2391,11,11),(2542,11,12),(0x34d845,11,36),(0x30c295,11,46),(0x1d3b7f,11,47),(0x27867d,11,54),(0x1d0f45,11,56),(1506,12,12),(0x5a023,12,51),(11766,14,47),(0x72531,14,54),(87875,14,58),(68336,14,59),(0x3bb20,15,54),(0x288c2,16,54),(2085,16,56),(0x3aa65,18,47),(0x46d91,18,55),(0x738d4,18,58),(0x90daf,18,59),(0x82e49,24,34),(63661,24,54),(82397,24,55),(0x29088,24,59),(87975,29,47),(0x4dc3f,31,35),(0xa8167,31,47),(0xd3f2c,31,59),(0x4579f,32,36),(0x3f894,34,44),(0xf877a,35,51),(46081,36,39),(0x55d12,36,44),(0x132039,36,45),(0x1244c3,36,49),(0x168415,36,50),(0xb891e,36,51),(0x82f15,36,54),(0xcc1dd,36,55),(0x8641f,36,58),(0x200ffb,36,59),(19696,38,54),(30323,39,46),(0x41dc8,43,51),(39322,43,58),(0x7598f,44,54),(65751,44,55),(4306,45,46),(10410,45,47),(0xa99b4,45,51),(95047,45,54),(0x679dd,46,47),(0xda20c,46,58),(0xcad87,46,59),(0x64968,47,47),(0x71fc3,47,49),(0x79f09,47,54),(0xc1ac4,47,58),(0x42c06,48,58),(0x5a973,51,56),(0xaf67f,51,59),(0x4a570,52,58),(0x5f911,53,58),(0xa51b9,54,54),(0xe9bdf,54,58),(12599,55,56),(99875,56,58),(47015,56,59),(42373,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(320,![27,5,-28,0,-40,21,31,24,-27,-27,21,-1,16]),(25942,![4,-2,-3,1,1,2,-3,4,-3,-3,2,0,2]),(15,![22,17,20,16,-36,33,24,-6,-30,-30,-6,35,-40]),(957,![3,18,26,0,-14,-40,-1,4,-15,-15,38,3,21]),(48,![3,15,7,-40,7,0,-4,13,-4,-5,-20,14,7]),(365,![40,-14,2,16,-1,12,3,8,-36,-36,24,-20,22]),(553,![8,17,5,-40,-26,10,18,8,-8,-8,-8,23,16]),(325,![6,-30,-19,-28,29,30,-38,-11,9,9,-18,3,40]),(14,![14,14,-17,-24,15,-20,4,30,4,4,-14,-40,-4]),(320,![28,-6,7,-2,10,-18,-17,40,-40,-38,32,8,37]),(123,![4,-2,-14,22,12,-30,-23,-3,18,17,22,-40,3]),(264,![36,-26,-5,26,22,-17,-40,19,-17,-7,28,-21,18]),(16579,![3,1,0,2,-4,1,2,0,-2,-1,2,0,-1]),(655,![25,10,-1,23,-40,11,18,-4,-16,-13,21,3,-15]),(468,![24,-3,-13,-40,-2,12,1,19,-28,22,-8,-5,-14])]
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
theorem conclusion : AffineWireTree.Solves t16591 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16591

namespace W113Vega13.C00.N16592
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16592
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16592.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x37df3,0x1101021010011,[.raw 2 0x177ddf5 8 0x134020b04013902]⟩,⟨2,9563,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x3a383,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,83815,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x278f1,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020135020304]⟩,⟨2,57032,0x10210101100,[.raw 2 0x3df775f 27 0x139020f3b0f360a350534052b1424021d02130410020e0a011e17]⟩,⟨2,0x1b1bf,0x10120101100,[.raw 2 0x3ddf75f 8 0x139020134020b04]⟩,⟨2,0x1a254,0x102101111000,[.raw 2 0x37dd57f 8 0x131020304013002]⟩,⟨2,2108,0x1001100111200,[.raw 2 0x1f5f57f 8 0x135020304012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16592.length) := [(9221,0,0),(16739,0,1),(17541,0,2),(18161,0,3),(18371,0,4),(17621,0,5),(16962,0,6),(17951,0,7),(16913,0,8),(16989,0,9),(17382,0,10),(16746,0,11),(17328,0,12),(9160,1,1),(17342,1,2),(17012,1,3),(16366,1,4),(17620,1,5),(18177,1,6),(17070,1,7),(17723,1,8),(17703,1,9),(17779,1,10),(18155,1,11),(17449,1,12),(9189,2,2),(16966,2,3),(18056,2,4),(17477,2,5),(16960,2,6),(17456,2,7),(17224,2,8),(17254,2,9),(17053,2,10),(18021,2,11),(17981,2,12),(9530,3,3),(17668,3,4),(17579,3,5),(17290,3,6),(17600,3,7),(17466,3,8),(17428,3,9),(17623,3,10),(16727,3,11),(16435,3,12),(0xddd36,3,35),(0x14bc1e,3,47),(0x7b818,3,51),(0x175dbe,3,55),(9574,4,4),(17315,4,5),(16384,4,6),(18046,4,7),(17039,4,8),(17097,4,9),(16925,4,10),(16809,4,11),(17901,4,12),(8820,5,5),(17630,5,6),(17413,5,7),(17277,5,8),(17321,5,9),(17603,5,10),(17609,5,11),(17318,5,12),(9139,6,6),(17216,6,7),(17670,6,8),(17652,6,9),(17950,6,10),(17706,6,11),(17291,6,12),(8866,7,7),(17278,7,8),(17302,7,9),(17393,7,10),(17075,7,11),(17563,7,12),(9028,8,8),(17955,8,9),(17516,8,10),(17576,8,11),(17360,8,12),(8955,9,9),(17480,9,10),(17596,9,11),(17414,9,12),(8909,10,10),(17426,10,11),(17198,10,12),(9255,11,11),(17798,11,12),(0x8a6648,11,36),(0x65e337,11,54),(9163,12,12),(0xc9e39,12,47),(0x2aa6ec,12,50),(0xba117,12,51),(0x14a512,12,55),(0x14f036,12,58),(0x26197,13,54),(0x26175,13,59),(78890,14,54),(40625,16,36),(0xa2bb6,16,56),(0x32ea7,16,59),(19810,21,54),(0x551f9,24,34),(0x4397c,24,35),(0x27580,24,55),(0xab082,25,54),(73148,28,36),(0xb4df3,29,36),(0x37e1c,30,36),(0x23501,30,54),(98623,31,36),(0x19e73,32,46),(0x97e41,32,54),(0x105785,32,59),(0x26009,33,54),(0xd8191,35,36),(0x1513aa,35,45),(0x18441c,35,46),(0xd739c,35,51),(0xf1209,35,55),(78999,35,56),(0x1e43c7,36,47),(0x8beb1,36,49),(0x2193c,36,55),(0x641ea,36,56),(0xe9904,36,57),(21871,39,44),(31470,39,47),(29767,39,50),(44565,39,51),(20915,39,55),(15731,39,56),(2852,39,59),(0xae099,43,51),(84224,44,44),(0x199d0,44,55),(0x312ea,44,59),(0x7f73b,45,45),(0x7dcec,45,46),(0xd14ae,45,47),(0x88883,45,50),(74983,45,51),(0x9fa6b,45,54),(23937,45,55),(14550,45,56),(0x105dc4,46,47),(65376,46,50),(0x5d987,46,55),(0x21873,46,56),(0xc82a7,46,58),(15755,47,57),(0x5cf38,47,59),(0x54e8c,50,54),(0x9f32c,50,56),(0x1cfbe4,50,59),(0x79f56,51,57),(71026,54,54),(0x25fd5,55,56),(28202,55,59),(55849,56,58),(0xaed86,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(38543,![3,-3,1,2,4,0,-3,1,-1,-1,-1,-2,0]),(100,![30,-30,7,18,40,-2,-25,15,-13,-12,-10,-23,0]),(946,![9,0,-31,40,-17,4,13,0,5,4,15,-22,-33]),(813,![13,-1,-36,-40,2,-3,29,19,-15,-13,21,-34,28]),(382,![22,13,17,4,-12,28,10,-2,-40,-33,11,19,-8])]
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
theorem conclusion : AffineWireTree.Solves t16592 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16592

namespace W113Vega13.C00.N16594
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16594
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16594.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x4fb47496424ea4337f35116,0x112011000011,[.raw 2 0x35f5ff5 12 0x13b0131012b060135020304]⟩,⟨2,0x2ed20bc4f95618ecca650fc,0x1012011000011,[.raw 2 0x1df5ff5 12 0x12b02013b01350131020308]⟩,⟨2,0x1a9e94682246b8f6f5d676a,0x20110101100,[.raw 2 0x3fd775f 19 0x139020f3a0a360f320530052c0213080d1e0f]⟩,⟨2,0x33eedcf1076df11a4c0d748,0x10110201100,[.raw 2 0x3dd7f5f 17 0x139020a360530052c1e230813020d1e0d]⟩,⟨2,0x3dcde32ef26a551d8e6913e,0x10120101100,[.raw 2 0x3ddf75f 8 0x139020134020b04]⟩,⟨2,0x16555245e96f4ea5648f58,0x110211000011,[.raw 2 0x35f5ff5 14 0x13b0131012b0224080135020304]⟩,⟨2,0x6c8ffb14c5c735449c34ec2,0x120100111100,[.raw 2 0x37df55f 25 0xa3b0a3a05370a320531052f0a2204200418020f1915012b02]⟩,⟨2,0x5a9b720ef3713ce4a8c0e0,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020135020304]⟩,⟨2,0x3dd506655d621a41e1fb7e0,0x1101021010011,[.raw 2 0x177ddf5 8 0x134020b04013902]⟩,⟨2,0x2e3621149880e44ac77c98c,0x1121001010011,[.raw 2 0x177ddf5 19 0xf3a0a360f320530052c0213080d1e0f013902]⟩,⟨2,0x491505d7ba040f5d433b380,0x121001010011,[.raw 2 0x377ddf5 29 0x233b0f3a0f36053532321e31052c1423081d020e0a0d55170139020c04]⟩,⟨2,0x3ba6375154c521187043ef0,0x1002100111100,[.raw 2 0x1fdf55f 12 0x135020304013b0131012b06]⟩,⟨2,0x39dbb6b765489439b9b5c10,0x110101010002,[.raw 2 0x35dddff 25 0x12f020a3b0f3a05380f36142e0a2b0a24041906180a031915]⟩,⟨2,0x23fd488a49f0e35fe2de986,0x110100121100,[.raw 2 0x35df75f 25 0xa3b0a3a05370a320531052f0a2204200418020f1915013402]⟩,⟨2,0x1270e914755d212fee3e402,0x102101110000,[.raw 2 0x37dd5ff 8 0x131020130020304]⟩,⟨2,0x6d222e402042a4b889cbf4,0x102101111000,[.raw 2 0x37dd57f 8 0x131020304013002]⟩,⟨2,0x9000c8bba0de254eab70fc2,0x120010001111,[.raw 2 0x37f7f55 12 0x13b02013901320131040c08]⟩,⟨2,0x2bb09dbdd0e371d12c640b8,0x110020001111,[.raw 2 0x35fff55 12 0x13b02013901340131020c08]⟩,⟨2,0x51e1e443eec54cd335b4bbc,0x110010001211,[.raw 2 0x35f7f75 37 0x13b0205ee380aad3505ee3401af2f01af2c092a072709265a2101a01901e611460e0eec19]⟩,⟨2,0x193abc6371e6a6224d00d84,0x1001012010011,[.raw 2 0x1f77df5 29 0x134027d3b7d3a01fa3819367d31642d192c012804271e201e1203c217]⟩,⟨2,0x1e8c1b6b3d81b0a4742841e,0x1012010001111,[.raw 2 0x1df7f55 8 0x130020304013102]⟩,⟨2,0x10a4bf4e994dcbbc9134e28,0x1110100201100,[.raw 2 0x15dff5f 31 0x13a021e3b0a39053719321e310a2e0220061f021e021c1e1906180217461b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16594.length) := [(0x6398dedf5ad20f9af05118,13,51),(0xbdf09aaefebed83855365b2,13,54),(0x817436549ad57a5b9a4552,14,39),(0x1b2f6237578ef35c8cddd96,14,50),(0xf1292ff1efdcfe9a4b15fc,15,59),(0x578b5b4ea1fbc192489e540,16,36),(0x228bf71aec22478724f7a,16,46),(0x9fb8753f9a7acfb8dbd23da,16,51),(0x305d7512c6a4dab97694ea4,16,53),(0x146d69a1b8a0a698495c6f2,16,58),(0x65ddb6522bf1fa0fa889cda,16,59),(0x1a372c0dedf3973ed404666,17,49),(0x91d4836582d60df44257c0a,17,55),(0x4019b9fbf2e28be3373f0c4,18,25),(0x228158f62bff1470f1f31b2,18,49),(0xf8e95cc76ec3049ee0c325a,18,55),(0x35b379067db77f906b5bb8,19,49),(0x6dcb9b474340f97a3124208,19,53),(0x101ea6c38998a11b7fb0bf98,19,54),(0xc740cedf413096acd3d4b0,20,24),(0x1c3db6ae0d0b67742f4ed964,20,36),(0x221aae740a14d379ab0fbc4,21,46),(0x371f73c80e511a77fa2980,22,24),(0x22b2c9fd1de489d62e8a70,22,52),(0x8b66cb4b5b6898ba8ee873e,23,50),(0xaa488ebc90f18820577dfac,24,24),(0x6e1ce2f78574783d87701e0,24,25),(0x1552c6040a879389b9d42,24,40),(0x1de06d227c2135e661243f1c,24,56),(0x9f5baccae65443038fea24,25,25),(0x11d18634c1da8f524279f5e6,25,46),(0x2486b397a2d4c8dcc53c5676,27,50),(0xf6b464abbedfacb61ca3668,28,36),(0xdfcc3e8ff8b3ff5d18afc02,29,44),(0xb26f54f2775cb8e1d83e688,30,56),(0x36ced32ae1500df5c09eeb4,31,35),(0x24fc04cb048ff1543228814,31,55),(0x1385711122a6d2f7b96d7212,31,58),(0x43edfed426e7f2cfcdd2ca,32,46),(0x329f953b7a054d227aa1c00,33,49),(0x537444c9d6e0b3dcdf6c0c2,33,59),(0x1a1afad8449ce0d10671204,36,38),(0x368249ba20f9b63f51ac68,36,39),(0x5b9078d7eaa63c24224f214,36,41),(0x3d7b9d118601414d52fe1dc,36,42),(0x4c8d84dc4d088e63452a0ca,38,54),(0x1055228cc4f97b71875fb2,38,56),(0x13a43e997fae12f4e6d7a3d,39,43),(0x6069552589ef9d6de81a01,39,44),(0xb283bae3ca17250eb08d08,39,46),(0x230a505d8f544de7c41d464,39,51),(0x3a88110feb004946e41fea,39,52),(0x1e3b1075f353310e73399da,39,53),(0xd30828be6e288009d130c0,39,54),(0x2d49fae7787300f02d7f162,39,56),(0x18e422e0be46b3a97ce0509,40,47),(0x1a694d32f0e014f19bd365a,40,50),(0x1c6ba30bc0c942883b9e1c,40,52),(0x1e112ce16c7272071b3cbf4,40,57),(0x1e522f4e30f86b99b87ec0f,41,46),(0x48518a9e116f6551984691,41,47),(0x791fe894992801d2e7edc0,41,51),(0x13c23545bbdf3b6dc869db5,41,54),(0x6ba424fb202392abc18be8,42,55),(0x3eb9ab78948f5a6a9e86bb,42,58),(0xfc3d47538e53681d30c68d,42,59),(0x33980c93458bd989445247d2,44,55),(0xe79089672efd2c64dbebc79,44,56),(0x89809abfaee900c1980a35a,49,56),(0x1c8a9ddb5d2bf75cf7ec703f,57,57)]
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
theorem conclusion : AffineWireTree.Solves t16594 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16594

namespace W113Vega13.C00.N16597
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16597
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16597.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x4c4817864361e36def799d6,0x21011000011,[.raw 2 0x3f75ff5 29 0x13d02373a05370f360f351932052f04210420041a02190213180f5a19]⟩,⟨2,0x56c549e19785f57fccb0de2,0x12011000011,[.raw 2 0x3df5ff5 27 0x13d02053c0a3a05370a3605350a330a31041802120211020f1917]⟩,⟨2,0x1ee6722fabcbb93375c4b2e,0x11012000011,[.raw 2 0x3d77ff5 35 0x13d0201e13c7d3b193a7d3801fa3602932c01280127032602ac240196233c18039019]⟩,⟨2,0x24d44e14a24eaa7726efebc,0x1120100111100,[.raw 2 0x17df55f 29 0x373a05370f360f351932052f04210420041a02190213180f5a19013d02]⟩,⟨2,0x27f3cf5b16aad86f75af5cc,0x1102100111100,[.raw 2 0x17df55f 27 0x53c0a3a05370a3605350a330a31041802120211020f1917013d02]⟩,⟨2,0x178a0e35108c9f79e7c2dec,0x1101021010011,[.raw 2 0x177ddf5 10 0x13c0134013106013902]⟩,⟨2,0x6846d757923556080b13506,0x10110201100,[.raw 2 0x3dd7f5f 29 0x139020f3c37360f350a32052e142c01b42302193213060e0c0d01be17]⟩,⟨2,0x60a51f60e14a66dc5059464,0x1121001010011,[.raw 2 0x177ddf5 23 0x53c193a0f3605351e32052c0413020e0e0d3713013902]⟩,⟨2,0x16c473e955c98b0a1182570,0x10120101100,[.raw 2 0x3ddf75f 10 0x13902013c0134013106]⟩,⟨2,0xe057be58d99858b36745e0,0x1110010001211,[.raw 2 0x15f7f75 27 0x13c02053d0a3b0a3805360a330532052e142c021d061802111e17]⟩,⟨2,0x208a557d31a60cdd61217e2,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0201390136013506]⟩,⟨2,0x508880aec3a7a78aa26b96a,0x2110010001111,[.raw 2 0x35f7f55 6 0x13c02013b02]⟩,⟨2,0x29b89621554eafa58277128,0x1002100111100,[.raw 2 0x1fdf55f 14 0x1390136013506013d013c013106]⟩,⟨2,0x4ca505782d3c79e31066ef0,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x13402013c0139013106]⟩,⟨2,0x4522bebac9e258a97a2ea08,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013b0139013606]⟩,⟨2,0x1c8f476c5cc34c4885c648c,0x1101110002,[.raw 2 0x3f5d5ff 14 0x13b01390136012f012e0a013c02]⟩,⟨2,0x275c3454fbeb4c8a7dd5d6c,0x1110020001111,[.raw 2 0x15fff55 10 0x13c0201390134013106]⟩,⟨2,0x78ecd4094f82ca167b315d2,0x110101010002,[.raw 2 0x35dddff 25 0x12f020a3c0f3a0f3905381e361e2e0a2b0a24041906182315]⟩,⟨2,0x8c16850809c88c5706f29a,0x1101110020,[.raw 2 0x3f5d5ff 10 0x13d013b013706013c02]⟩,⟨2,0x104fda2a8ebe59fcc9cb15c,0x1110010001121,[.raw 2 0x15f7f5d 10 0x13c02013d013b013706]⟩,⟨2,0xf506b9896f1573f6806ff8,0x110012001111,[.raw 2 0x35f7f55 10 0x1390136012d06013b02]⟩,⟨2,0xb97e69ccfd3816878dcb54,0x110102101100,[.raw 2 0x35df75f 17 0x13a0139013801360131012d020d013402]⟩,⟨2,0x1c4d0c96b63b4284b08926,0x1001010210011,[.raw 2 0x1f77df5 19 0x134022204013a0139013801360131012d020d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16597.length) := [(0x2af3241ee669813d973777e,3,40),(0x12fb8d5a59bf3022e2861e08,13,51),(0x12540e61cbd9ec508ae2813a,13,54),(0x2204f163b17a822a68c9fe2,13,61),(0x236698908448797e9544ce8,14,45),(0xb44c407953a26e43c7568fe,14,54),(0xb631a86e118e86e9200c902,15,60),(0x43d67270d8b265656268fa0,16,56),(0xc9b5d21f451f911740396c,16,58),(0x77ee84a33973a4b904244a8,16,60),(0x2786e609f230edbc21cd735a,17,54),(0xfb77e72f27bbedd72882266,17,55),(0xdaf45ff654df002efe413b6,18,55),(0x16806f31e61fea21ee8d95e0,20,36),(0x16fea9737d124312f599b3c,22,25),(0x7827beb40a852c327474778,22,52),(0x507562bbf5ef8cdab48b23c,23,35),(0x831dd5b61ae221cf703f238,23,47),(0x116e1813caa720d7b0e0e712,23,50),(0x1e852251c34f8e8afdfc82c,24,24),(0x467d25d3721874ce2a8c8d4,24,53),(0x21272fbceae200672241060,25,26),(0x2f9430d4e64a384ec914e84,25,48),(0x1cee6a9a4bb349d641dc058,25,50),(0x9160120a4cdea0388369452,25,53),(0x1105ed8cf1452de811a381d2,25,54),(0x7f868ed71b9fde06197a65a,26,60),(0x19480ac4fa6cdced4ce7d34,28,36),(0x4903bb7ab73c86c9f85b76,29,44),(0xd55f3cc242cd2e059aafe94,29,47),(0x73a08f214d8dc83ba186f52,30,46),(0x86c74a76af6abc4762ad7c0,31,47),(0x1bf1905d2bb49c6fbae5b0c2,31,50),(0xbeff181e196eacefa8887a4,31,55),(0x165c6d21d181fb961b2dc0d8,31,58),(0xdc641f06fed0af2936621f2,33,44),(0x12421392250971b2f786b34,35,40),(0x1aa5e56c421e3321e014a88,35,42),(0x34cb0ce227ecab3e3afc7dc,36,38),(0x817072a54aee747a205a8c,36,40),(0x5a177488e88c519fc8113fc,36,41),(0x1b65c669d5d9f26de6876ba,36,42),(0x10856be670418f6150ca49f,38,46),(0xb1d3737ac8a51548168789,38,51),(0x769209e351bd077457a894,38,54),(0x785809ca80351a5f6a4af9,39,44),(0x38b2385b0feb800c0bf6d4,39,47),(0x5f55da79f5f8a63d88f6a,39,50),(0x4ed5af4ffdf059be3a3478e,39,51),(0x11a401764aa4b3eb719a97b,39,54),(0xa2d63f0cd742a92e4e50c9,39,55),(0x32fa46fc7c90038a90f4abe,39,56),(0x2266701b623d6ddd0742fe,40,47),(0x1bab31c3088687c73a9673e,40,57),(0xa16e22a15be01c33a0ccb6,40,60),(0x12ad52e2310f0641dfd6df1,40,61),(0x2ec1df0497ab1e7282f19c4,41,46),(0x1172f91283128abffdee60b,41,47),(0x2d8c579a349e10426a67474,41,54),(0x4abc23763564ea32b70105,41,56),(0xd5f32bee76f2530ac295d9,42,50),(0x13f876971c575f74182fc90,42,55),(0x38359e5a0d7ddb18a9c859e,44,55),(0x18f4db56b2726fa141cd5594,45,51),(0x122437af77aa06e9d7568860,46,46),(0x7c542fd837c47042e138e28,50,52),(0x7bed616e88abbccc741a5b6,52,53),(0x434a3d319348e0fc4296b7be,59,59),(0x17064af0ed7343779c65d58b,61,61)]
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
theorem conclusion : AffineWireTree.Solves t16597 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16597

namespace W113Vega13.C00.N16598
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16598
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16598.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x8e6ce1a0b3fbcd03f6,0x1100100121100,[.raw 2 0x17df75f 8 0x13d020132020704]⟩,⟨2,0x16a84b163cb8b02262e,0x2100100111100,[.raw 2 0x37df55f 6 0x13d02012b02]⟩,⟨2,0x95afea13568b10c644,0x11011020011,[.raw 2 0x3d75ff5 8 0x132020704013d02]⟩,⟨2,0x76d8b45cf584b479ac,0x10110201100,[.raw 2 0x3dd7f5f 25 0x139020f3d19360a32052e052c5a2302191a13060e060d6415]⟩,⟨2,0xb3d6cd87e9a946b486,0x20110101100,[.raw 2 0x3fd775f 19 0x13902053d0a3a05360f320213020e060d190f]⟩,⟨2,0xb9a137bd8b45c224ec,0x1121001010011,[.raw 2 0x177ddf5 19 0x53d0a3a05360f320213020e060d190f013902]⟩,⟨2,0x182fad1074381f0b11c,0x110101010002,[.raw 2 0x35dddff 25 0x12f020a3c0f3a0f3905381e361e2e0a2b0a24041906182315]⟩,⟨2,0x15eea93cf40989d9254,0x1101021010011,[.raw 2 0x177ddf5 10 0x13c0134013106013902]⟩,⟨2,0x2a70012e864a60fd62,0x1101001210011,[.raw 2 0x177ddf5 25 0xf3d19360a32052e052c5a2302191a13060e060d6415013902]⟩,⟨2,0x55f9623a4f0ee294b6,0x1110010001112,[.raw 2 0x15f7f57 14 0x13c02013b01390136012f012e0a]⟩,⟨2,0xc0dd2262a287561ea2,0x1000110121100,[.raw 2 0x1fd775f 14 0x13d0139013406013c0132013106]⟩,⟨2,0x2c0560be6c79366592,0x201101110000,[.raw 2 0x3f5d5ff 6 0x13102013c02]⟩,⟨2,0x5e08fa439dfcb355ea,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13b02013c02]⟩,⟨2,0x18a0af15ca96f4400a4,0x2110010001111,[.raw 2 0x35f7f55 6 0x13c02013b02]⟩,⟨2,0x479808f640aae5f1e8,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x13402013c0139013106]⟩,⟨2,0x615550eec04315a202,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013b0139013606]⟩,⟨2,0xe2186b13e0ff005c9a,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0201390136013506]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16598.length) := [(0x7f2f4cab111fc5eb9e,3,40),(0x327d583f672b1859eb0,11,47),(0xd4ec321d490ac04af4,13,51),(0x933e30e73102640a34e,13,54),(0xe516dabfc5591a876c,14,55),(0x75cacac08dbe9c9236,15,46),(0x4154a961f85efd913c,16,46),(0x96de25a24af3776bc4,16,47),(0x3b26de8643b8eb932ac,16,51),(0x23e4c87c6180a6401ca,16,56),(0x30a343b2f6bab3431c8,17,54),(0x426359d58b484d8ad0e,18,50),(0x2229efebdd5072a3440,18,55),(0x67b80e84f6c21671ac,19,36),(0x293860ebcf86cafec80,19,54),(0xe7694ff1d6300a214a,22,46),(0x3ed87dd7ba5db285f0,24,24),(0x1471c8ec267141c7db2,24,52),(0xb2e4ecf508a92af27a,24,59),(0x244490c0329e850932,24,61),(0x27488f733a2e974bba,25,43),(0x35fd08c4d2957514f22,25,46),(0x132e025d9a47d86882,25,52),(0x877e602ecfda624bae,26,46),(0x10e73704b5a3095ee6c,27,54),(0x2b2a8916e65c797fcf4,28,36),(0x53f4392ea069fa3c604,29,47),(0x59e01b861ba682fa44,30,46),(0x2246e6fd9bf8ac046bc,30,51),(0x354f722989bbfa0043c,30,54),(0x599dfad41ea24fb81d8,31,35),(0x22a06aa8fa26804855e,31,45),(0x532a7059684b5281824,31,47),(0x15b6837acb55faad1ca,31,50),(0x302ebd597ec658e4954,31,55),(0x15a9dd0c8479677e208,32,36),(0x31bb5ae85d2a4afba48,32,46),(0x9b8ba299a4e01cf316,32,54),(0x9ebef08a9a0c80f41a,33,46),(0x75d96a9f398e8c069d4,35,36),(0x715f6f6f03335c37f4,35,40),(0x13f92432527d98b1080c,35,43),(0x3b7e1e841c27cbc4ed0,35,52),(0x568706cacec296587f6,35,60),(0xdfc976831893e4e71a,36,39),(0xdeadddbadb42459e8e,36,41),(0x1d1ec456025c07321c,36,58),(0xc8696a839772873898a,36,59),(0x447b09e4a87979791a,38,54),(0xfa007ef7f26e25d4d3,39,51),(0x48e04ee5c22f2550f0,39,54),(0x45bfb6d6699910299a,39,55),(0xd00e8bd19b2d26d6a3,39,56),(0x46cfad720ce32fcd64,40,50),(0x8a195c26acbf616329,40,57),(0x5a9cb3a6f93195f138,41,46),(0x105c9514434919365b,42,54),(0xe5c368f38515da05c4b,43,50),(0xd2646d9f3e9919fd77f,43,52),(0xe509c02270784f0d183,43,57),(0x262df84761facc61190,44,49),(0x24319181593dc631f27,45,49),(0xb3788051bbeaadb458,45,51),(0x513563014ae0b15862f,46,50),(0x19d73a6a14b9fc6a760,47,60),(0x35e82f4be14d2d95a11,49,54),(0x62cdfb29cd37a032311,49,55),(0x54d6706daafe555acf5,49,56),(0x2148ddcb344eba3d67b,51,51),(0x3faabd044a25916bda3,52,56),(0x4b72564a7fcad0760b0,52,59),(0x485a47c112935340363,55,58),(0x3a17decea9bc0227d23,57,57),(0x3587773a5fa52bf3c11,57,60),(0x95703e7743b2eb95365,60,60)]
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
theorem conclusion : AffineWireTree.Solves t16598 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16598

namespace W113Vega13.C00.N16600
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16600
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16600.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,60948,0x1101021010011,[.raw 2 0x177ddf5 8 0x134020b04013902]⟩,⟨2,56360,0x1121001010011,[.raw 2 0x177ddf5 25 0x193a05370f3605351932052f02190213040e0c0d3215013902]⟩,⟨2,0x1ef06,0x20110101100,[.raw 2 0x3fd775f 25 0x13902193a05370f3605351932052f02190213040e0c0d3215]⟩,⟨2,31290,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201390136012c06]⟩,⟨2,12280,0x2101110000,[.raw 2 0x3fdd5ff 12 0x13c02013a01360133020708]⟩,⟨2,22445,0x1102110000,[.raw 2 0x3f5f5ff 14 0x13c02013a013901360134012d0a]⟩,⟨2,0x1c88d,0x100102111100,[.raw 2 0x37df55f 10 0x1390136012c06012b02]⟩,⟨2,56885,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13b0139013606012d02]⟩,⟨2,75552,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0201390136013506]⟩,⟨2,96014,0x1110012001111,[.raw 2 0x15f7f55 14 0x13a013901360134012d0a013c02]⟩,⟨2,44872,0x1110210001111,[.raw 2 0x15f7f55 14 0x13a01360133022402070a013c02]⟩,⟨2,17972,0x12011001011,[.raw 2 0x3df5f75 8 0x13d020135020b04]⟩,⟨2,24317,0x112011001011,[.raw 2 0x35f5f75 8 0x13d020b04013502]⟩,⟨2,6722,0x1100102110100,[.raw 2 0x17df5df 10 0x13a0134012c06013d02]⟩,⟨2,13296,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1390136013506012d02]⟩,⟨2,0x2219a,0x110101010002,[.raw 2 0x35dddff 14 0x12f02013a013901360134012e0a]⟩,⟨2,97772,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x134020139020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16600.length) := [(396,0,0),(2476,0,1),(3612,0,2),(2093,0,3),(3255,0,4),(2160,0,5),(1365,0,6),(1138,0,7),(3058,0,8),(3126,0,9),(1319,0,10),(2958,0,11),(3204,0,12),(0x413fc,0,36),(938,1,1),(1872,1,2),(3111,1,3),(2533,1,4),(2488,1,5),(2635,1,6),(2552,1,7),(2336,1,8),(2346,1,9),(2427,1,10),(1582,1,11),(2532,1,12),(137,2,2),(2033,2,3),(1791,2,4),(3371,2,5),(3554,2,6),(3156,2,7),(1998,2,8),(1962,2,9),(2881,2,10),(1286,2,11),(1528,2,12),(1071,3,3),(1104,3,4),(3016,3,5),(3397,3,6),(1619,3,7),(2203,3,8),(2131,3,9),(2780,3,10),(3175,3,11),(427,3,12),(1140,4,4),(2341,4,5),(2321,4,6),(3129,4,7),(2168,4,8),(2183,4,9),(2398,4,10),(2077,4,11),(2709,4,12),(855,5,5),(1758,5,6),(2301,5,7),(2286,5,8),(2266,5,9),(2573,5,10),(3032,5,11),(2468,5,12),(1121,6,6),(1656,6,7),(2525,6,8),(2497,6,9),(2324,6,10),(2763,6,11),(2230,6,12),(721,7,7),(2973,7,8),(3013,7,9),(1401,7,10),(2606,7,11),(3160,7,12),(36576,7,51),(10176,7,54),(1037,8,8),(2022,8,9),(2654,8,10),(2144,8,11),(2343,8,12),(1022,9,9),(2640,9,10),(2132,9,11),(2344,9,12),(1043,10,10),(2895,10,11),(1883,10,12),(1001,11,11),(1798,11,12),(0x274440,11,35),(0x14aa5d,11,36),(0x348a23,11,51),(0x1f36fe,11,54),(0x307e1f,11,56),(1570,12,12),(0x1bd294,12,54),(53335,13,36),(0x349fb,13,46),(0xa334a,13,54),(0x36233,14,36),(0x3339f,14,51),(0x1901e,14,54),(95777,14,55),(0x72b9e,15,36),(14097,15,46),(0x197c3,15,54),(0x32cea,16,36),(0x2b841,16,46),(39332,18,50),(0x8eedb,18,55),(2523,24,34),(0xe402e,24,35),(0x40530,24,51),(88957,24,55),(74591,26,36),(0x853cd,27,36),(0x1a183,29,36),(0x206ad,29,47),(0xa050b,31,35),(0x302ab,31,50),(223,31,51),(0x4585e,31,55),(0x7ee56,34,36),(0x217106,35,46),(9324,36,41),(0x13179e,36,45),(0x7c5a1,36,48),(34629,38,54),(6354,39,47),(59416,39,51),(16938,40,51),(0xb0e56,43,47),(0x74410,44,54),(0x859b7,45,47),(0xbc35e,45,51),(0x6bc88,45,54),(0x64cec,46,47),(0xb42f0,46,50),(87642,46,55),(0x5dc0f,47,47),(0x123e83,47,49),(0x1e4b1,47,51),(0x68a18,47,54),(0x33738,47,60),(0x65673,47,61),(0xabc60,50,60),(0x11fe06,51,52),(0x1497f0,52,54),(0x3881a,52,58),(0x93b70,55,58),(0x637c8,58,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(994,![1,1,-4,1,-3,3,1,0,0,0,1,-1,-1]),(1286,![29,26,14,4,-33,-40,-5,27,-16,-16,39,10,9]),(40118,![2,-2,-4,1,-1,1,-2,1,0,0,3,-2,4]),(646,![0,11,-16,40,-33,-1,33,4,-10,-10,27,-16,-29]),(365,![29,-1,38,37,3,-34,-33,32,-23,-23,19,40,4]),(357,![38,-31,-39,38,0,4,4,40,-13,-13,24,-38,15]),(1588,![2,11,-15,-40,5,1,16,6,6,6,-15,-31,14]),(13442,![3,-1,-1,0,2,-1,-2,3,-1,-1,0,-1,4]),(1156,![25,-14,-13,0,16,-9,-25,33,-5,-5,4,-14,40]),(211,![33,12,-40,-37,-22,15,33,21,-12,-12,9,-15,-25])]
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
theorem conclusion : AffineWireTree.Solves t16600 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16600

namespace W113Vega13.C00.N16601
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16601
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16601.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x550c8319b5370a954189a,0x1100100121100,[.raw 2 0x17df75f 12 0x13d01390136060132020704]⟩,⟨2,0x1a6a64ce4cff0756abab6,0x120100111100,[.raw 2 0x37df55f 14 0x13d023901360132020b0a012b02]⟩,⟨2,0xb279a46ccebc2aa60330,0x2100100111100,[.raw 2 0x37df55f 10 0x13d0139013606012b02]⟩,⟨2,0x105b728ecddd506310cfc,0x1101201010011,[.raw 2 0x177ddf5 27 0x233d3236143428330f310f2b01275a240a1d02180a124617013902]⟩,⟨2,0x458ede95f22b8c3d5c004,0x1121001010011,[.raw 2 0x177ddf5 25 0xf3d323a1e3641320221021608130211060e1e0d7815013902]⟩,⟨2,0x3dfa1b2e0afacd951c6c4,0x10110201100,[.raw 2 0x3dd7f5f 23 0x13902053d14360532052c4623021a1413040e040d4b13]⟩,⟨2,0xcf15e3031ca21c67ba5a,0x10120101100,[.raw 2 0x3ddf75f 8 0x139020134020b04]⟩,⟨2,0x5058ee6c53ac9fae2ed8,0x20110101100,[.raw 2 0x3fd775f 25 0x139020f3d323a1e3641320221021608130211060e1e0d7815]⟩,⟨2,0x41d4fd5bd130cb4be2792,0x1201110000,[.raw 2 0x3f7d5ff 14 0x13c02013a01360133022402070a]⟩,⟨2,0x22d16d4f2a714dd7578bc,0x1102110000,[.raw 2 0x3f5f5ff 14 0x13c02013a013901360134012d0a]⟩,⟨2,0x20f821e42fa5fa53516e,0x1000110121100,[.raw 2 0x1fd775f 14 0x13d023901360134080132020b04]⟩,⟨2,0x2bfb783ce336f0dedd46e,0x2011011000011,[.raw 2 0x3d75ff5 10 0x12b02013d0139013606]⟩,⟨2,0x4fa3df73ed161cc2fa154,0x110101010002,[.raw 2 0x35dddff 14 0x12f02013a013901360134012e0a]⟩,⟨2,0x7469aebee762ab96aea6,0x110101011002,[.raw 2 0x35ddd7f 14 0x1390136012f06013a0134012e06]⟩,⟨2,0xb6532fdcd76514cca058,0x1001011020011,[.raw 2 0x1f75ff5 14 0x13402013d023901360132020b0a]⟩,⟨2,0x2f5943e228c979288a632,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x134020139020b04]⟩,⟨2,0x661b2f314ea3d1ce8d26,0x1110210001111,[.raw 2 0x15f7f55 14 0x13a01360133022402070a013c02]⟩,⟨2,0xdc31979b710a053118b6,0x1001010101112,[.raw 2 0x1f77757 14 0x13a013901360134012e0a012f02]⟩,⟨2,0x15535ec678313476b76e,0x1110012000111,[.raw 2 0x15f7fd5 14 0x13a0134012d06013c0139013606]⟩,⟨2,0x18f0a82b5f47599fca5be,0x110210000111,[.raw 2 0x35f7fd5 14 0x1330224020b06013b0139013606]⟩,⟨2,0xb3057336072e6433dd2e,0x1112010001111,[.raw 2 0x15f7f55 12 0x13a01360133020708013c02]⟩,⟨2,0x1a4790663f97aea03d3e,0x1110010201111,[.raw 2 0x15f7f55 31 0xf3d0a3a373950362830052e2d2d01283c2446233222021a0a104b1b013c02]⟩,⟨2,0x2a80b4a896aac4463e27e,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013b0139013606]⟩,⟨2,0x1e4ed0f954df877067f1e,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0201390136013506]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16601.length) := [(0x187e913c2bd0477bb6a06,3,40),(0x61ed66292eaeb336402ae,13,46),(0x79f1269dbd497bc2f1594,13,54),(0x1bb71fd5ae34205b85162,14,51),(0x81a6be35b8e5afe1c16dc,14,54),(0x122a05598c5cc0138bedc,14,55),(0x42b514d339b5c15e45440,15,46),(0x123bbb97302e750cd2f5c,16,46),(0x17b00531d420d2392fa86,16,56),(0x15c6e1f7c471e26260604,16,57),(0x13ed7f5061385eef758312,17,54),(0xb4cd51ea8dc959336fe6c,18,35),(0x11e5e0f47281f034904350,18,50),(0xdd5f6a83352b1efefd824,18,55),(0xa2ff16efbad073c48c6ec,21,36),(0xdd03916d12c58319a775c,22,36),(0x382815e4427c93f26047e,22,46),(0xc2fb9c716c414d1fc8dc,22,52),(0x26e36b23f5ad851466eba,23,54),(0x1a183d5bda5341449639fc,24,35),(0x1f919db28d68ee8d8f764,24,52),(0xc50e45089af4d358e2e0a,24,61),(0x9c59055a1588deffcbad0,25,43),(0xedc29d763970f68e8df6a,25,51),(0x7b391b8df8da2351359a8,25,54),(0x8741a4b47b3cb5a6e179a,26,54),(0x3e0b94c3319472c850e5e,27,47),(0x3f32226368dd1f905edde,27,54),(0x131e01f0396e3bd4b4de,28,46),(0x2776e8837ee76266941e0,29,47),(0xc7afa29b4d524b564ae10,30,51),(0x42b8f1715a508760bcaac,31,35),(0xa99681822f7829a5a172e,31,45),(0xbfefcfc63c709f53606e0,31,47),(0x26a4077bad6212218deba,31,51),(0x12dc6e7b4cb1d6bb06e384,31,55),(0xaa807a14692abf905da14,32,36),(0x28f1c8ab685f87cdcb88,32,46),(0x123b044ae8908d29ad830,35,40),(0x407496ed414e783854401a,35,46),(0x14eaf60dea796611a006c,36,40),(0x29b85d6916e56f31701fa,36,41),(0x1a35c449e23b0a71c9ee,36,50),(0x1d0b0643c30a0c745e8b2,38,51),(0x149b38ec868512f64c67e,38,54),(0x1eb7a04b2ef148b35ea7,39,47),(0x2372a7896b9e0d211a68,39,50),(0xb04da83c52cba5b17526,39,51),(0xcf71397ef226dd48590,39,54),(0x6bf607f79e2f0e725d8e,39,55),(0x230ced41c1b1fed60f431,39,56),(0x4d711ed5ac3310dc775,39,60),(0x114f3dc58b2a0d23f6383,40,47),(0x492fade63db6b13789c2,40,51),(0xdef87f56da99bce57b5b,40,52),(0x21b43df9dab578494672c,40,57),(0x162c5e03b39203d1ebea,41,46),(0x1b1b43d78bbda9650aa84,41,54),(0x13081ec3a939f65e9feda,42,51),(0x16b02e2bb5b731b6695724,43,50),(0x178dfd49ac4681303de1f,44,60),(0x1fcc6f44991b43b0643b4,44,61),(0xefc8748f43e4e3f8046c0,46,55),(0x7905bf8252b728815812d,47,49),(0x22f22e291f77940016454e,49,60),(0xb06c1d790e4970ed84ab2,55,61),(0x1384edf22d2e65dd9bd1df,60,60),(0x10212030f4eabe34599a80,61,61)]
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
theorem conclusion : AffineWireTree.Solves t16601 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16601

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve16601 : AffineWireTree.Solves t16601 goal := N16601.conclusion
theorem solve16600 : AffineWireTree.Solves t16600 goal := N16600.conclusion
theorem solve16599 : AffineWireTree.Solves t16599 goal := AffineWireTree.combine t16599 l16599 goal solve16600 solve16601
theorem solve16598 : AffineWireTree.Solves t16598 goal := N16598.conclusion
theorem solve16597 : AffineWireTree.Solves t16597 goal := N16597.conclusion
theorem solve16596 : AffineWireTree.Solves t16596 goal := AffineWireTree.combine t16596 l16596 goal solve16597 solve16598
theorem solve16595 : AffineWireTree.Solves t16595 goal := AffineWireTree.combine t16595 l16595 goal solve16596 solve16599
theorem solve16594 : AffineWireTree.Solves t16594 goal := N16594.conclusion
theorem solve16593 : AffineWireTree.Solves t16593 goal := AffineWireTree.combine t16593 l16593 goal solve16594 solve16595
theorem solve16592 : AffineWireTree.Solves t16592 goal := N16592.conclusion
theorem solve16591 : AffineWireTree.Solves t16591 goal := N16591.conclusion
theorem solve16590 : AffineWireTree.Solves t16590 goal := AffineWireTree.combine t16590 l16590 goal solve16591 solve16592
theorem solve16589 : AffineWireTree.Solves t16589 goal := AffineWireTree.combine t16589 l16589 goal solve16590 solve16593
theorem solve16588 : AffineWireTree.Solves t16588 goal := N16588.conclusion
theorem solve16587 : AffineWireTree.Solves t16587 goal := N16587.conclusion
theorem solve16586 : AffineWireTree.Solves t16586 goal := AffineWireTree.combine t16586 l16586 goal solve16587 solve16588
theorem solve16585 : AffineWireTree.Solves t16585 goal := N16585.conclusion
theorem solve16584 : AffineWireTree.Solves t16584 goal := AffineWireTree.combine t16584 l16584 goal solve16585 solve16586
theorem solve16583 : AffineWireTree.Solves t16583 goal := AffineWireTree.combine t16583 l16583 goal solve16584 solve16589
theorem solve16582 : AffineWireTree.Solves t16582 goal := N16582.conclusion
theorem solve16581 : AffineWireTree.Solves t16581 goal := N16581.conclusion
theorem solve16580 : AffineWireTree.Solves t16580 goal := AffineWireTree.combine t16580 l16580 goal solve16581 solve16582
theorem solve16579 : AffineWireTree.Solves t16579 goal := N16579.conclusion
theorem solve16578 : AffineWireTree.Solves t16578 goal := AffineWireTree.combine t16578 l16578 goal solve16579 solve16580
theorem solve16577 : AffineWireTree.Solves t16577 goal := N16577.conclusion
theorem solve16576 : AffineWireTree.Solves t16576 goal := N16576.conclusion
theorem solve16575 : AffineWireTree.Solves t16575 goal := AffineWireTree.combine t16575 l16575 goal solve16576 solve16577
theorem solve16574 : AffineWireTree.Solves t16574 goal := N16574.conclusion
theorem solve16573 : AffineWireTree.Solves t16573 goal := AffineWireTree.combine t16573 l16573 goal solve16574 solve16575
theorem solve16572 : AffineWireTree.Solves t16572 goal := N16572.conclusion
theorem solve16571 : AffineWireTree.Solves t16571 goal := AffineWireTree.combine t16571 l16571 goal solve16572 solve16573
theorem solve16570 : AffineWireTree.Solves t16570 goal := N16570.conclusion
theorem solve16569 : AffineWireTree.Solves t16569 goal := AffineWireTree.combine t16569 l16569 goal solve16570 solve16571
theorem solve16568 : AffineWireTree.Solves t16568 goal := AffineWireTree.combine t16568 l16568 goal solve16569 solve16578
theorem solve16567 : AffineWireTree.Solves t16567 goal := AffineWireTree.combine t16567 l16567 goal solve16568 solve16583
theorem solve16566 : AffineWireTree.Solves t16566 goal := N16566.conclusion
theorem solve16565 : AffineWireTree.Solves t16565 goal := N16565.conclusion
theorem solve16564 : AffineWireTree.Solves t16564 goal := AffineWireTree.combine t16564 l16564 goal solve16565 solve16566
theorem solve16563 : AffineWireTree.Solves t16563 goal := N16563.conclusion
theorem solve16562 : AffineWireTree.Solves t16562 goal := AffineWireTree.combine t16562 l16562 goal solve16563 solve16564
theorem solve16561 : AffineWireTree.Solves t16561 goal := N16561.conclusion
theorem solve16560 : AffineWireTree.Solves t16560 goal := AffineWireTree.combine t16560 l16560 goal solve16561 solve16562
theorem solve16559 : AffineWireTree.Solves t16559 goal := N16559.conclusion
theorem solve16558 : AffineWireTree.Solves t16558 goal := N16558.conclusion
theorem solve16557 : AffineWireTree.Solves t16557 goal := AffineWireTree.combine t16557 l16557 goal solve16558 solve16559
theorem solve16556 : AffineWireTree.Solves t16556 goal := N16556.conclusion
theorem solve16555 : AffineWireTree.Solves t16555 goal := N16555.conclusion
theorem solve16554 : AffineWireTree.Solves t16554 goal := N16554.conclusion
theorem solve16553 : AffineWireTree.Solves t16553 goal := AffineWireTree.combine t16553 l16553 goal solve16554 solve16555
theorem solve16552 : AffineWireTree.Solves t16552 goal := AffineWireTree.combine t16552 l16552 goal solve16553 solve16556
theorem solve16551 : AffineWireTree.Solves t16551 goal := AffineWireTree.combine t16551 l16551 goal solve16552 solve16557
theorem solve16550 : AffineWireTree.Solves t16550 goal := N16550.conclusion
theorem solve16549 : AffineWireTree.Solves t16549 goal := AffineWireTree.combine t16549 l16549 goal solve16550 solve16551
theorem solve16548 : AffineWireTree.Solves t16548 goal := AffineWireTree.combine t16548 l16548 goal solve16549 solve16560
theorem solve16547 : AffineWireTree.Solves t16547 goal := AffineWireTree.combine t16547 l16547 goal solve16548 solve16567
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
    have v16284 : Valid t16284 x := by
      refine push_valid 38 t16283 ⟨l16283, false⟩ x v16283 ?_
      change 0 ≤ evalLinear l16283 x
      rw [e16283]
      exact hpos 1671 (by decide)
    have e16284 : evalLinear l16284 x = signedMass w 4819 := eval_mask w 4819 l16284 (by decide +kernel)
    have v16285 : Valid t16285 x := by
      refine push_valid 38 t16284 ⟨l16284, false⟩ x v16284 ?_
      change 0 ≤ evalLinear l16284 x
      rw [e16284]
      exact hpos 4819 (by decide)
    have e16285 : evalLinear l16285 x = signedMass w 3275 := eval_mask w 3275 l16285 (by decide +kernel)
    have v16305 : Valid t16305 x := by
      refine push_valid 38 t16285 ⟨negLinear l16285, true⟩ x v16285 ?_
      change 0 < evalLinear (negLinear l16285) x
      rw [evalLinear_neg, e16285]
      exact neg_pos.mpr (hneg 3275 (by decide))
    have e16305 : evalLinear l16305 x = signedMass w 1444 := eval_mask w 1444 l16305 (by decide +kernel)
    have v16547 : Valid t16547 x := by
      refine push_valid 38 t16305 ⟨negLinear l16305, true⟩ x v16305 ?_
      change 0 < evalLinear (negLinear l16305) x
      rw [evalLinear_neg, e16305]
      exact neg_pos.mpr (hneg 1444 (by decide))
    exact solve16547 x (fun j => hw.nonneg _) (weights_mass w hw) v16547
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1.H3 := W113Vega13.PhysicalCase.solution
