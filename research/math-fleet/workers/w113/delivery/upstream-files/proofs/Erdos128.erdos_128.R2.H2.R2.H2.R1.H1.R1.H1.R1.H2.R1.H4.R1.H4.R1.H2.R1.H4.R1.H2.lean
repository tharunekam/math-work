import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1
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

namespace W113Vega13.C04
open QuadraticCertificate FlatCases
def t0 := roots 4 true
def l0 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t1792 := AffineClosure.negative t0 l0
def l1792 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t2808 := AffineClosure.negative t1792 l1792
def l2808 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t2809 := AffineClosure.positive t2808 l2808
def l2809 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2887 := AffineClosure.negative t2809 l2809
def l2887 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t3261 := AffineClosure.negative t2887 l2887
def l3261 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t3517 := AffineClosure.negative t3261 l3261
def l3517 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t3518 := AffineClosure.positive t3517 l3517
def l3518 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t3556 := AffineClosure.negative t3518 l3518
def l3556 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t3557 := AffineClosure.positive t3556 l3556
def l3557 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t3558 := AffineClosure.positive t3557 l3557
def l3558 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t3559 := AffineClosure.positive t3558 l3558
def l3559 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,1,1]
def t3560 := AffineClosure.positive t3559 l3559
def l3560 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t3561 := AffineClosure.positive t3560 l3560
def l3561 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t3562 := AffineClosure.positive t3561 l3561
def t3563 := AffineClosure.negative t3561 l3561
def l3563 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t3564 := AffineClosure.positive t3563 l3563
def t3565 := AffineClosure.negative t3563 l3563
def t3566 := AffineClosure.negative t3560 l3560
def t3567 := AffineClosure.negative t3559 l3559
def t3568 := AffineClosure.negative t3558 l3558
def t3569 := AffineClosure.negative t3557 l3557
def l3569 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t3570 := AffineClosure.positive t3569 l3569
def l3570 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,1,1]
def t3571 := AffineClosure.positive t3570 l3570
def l3571 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,1,-1]
def t3572 := AffineClosure.positive t3571 l3571
def l3572 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t3573 := AffineClosure.positive t3572 l3572
def t3574 := AffineClosure.negative t3572 l3572
def l3574 : Linear 13 := ![1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t3575 := AffineClosure.positive t3574 l3574
def t3576 := AffineClosure.negative t3574 l3574
def t3577 := AffineClosure.negative t3571 l3571
def t3578 := AffineClosure.negative t3570 l3570
def t3579 := AffineClosure.negative t3569 l3569
def l3579 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t3580 := AffineClosure.positive t3579 l3579
def t3581 := AffineClosure.negative t3579 l3579
def l3581 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3582 := AffineClosure.positive t3581 l3581
def t3583 := AffineClosure.negative t3581 l3581
def t3584 := AffineClosure.negative t3556 l3556
def l3584 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t3585 := AffineClosure.positive t3584 l3584
def l3585 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,-1]
def t3586 := AffineClosure.positive t3585 l3585
def l3586 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t3587 := AffineClosure.positive t3586 l3586
def l3587 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,-1,1,1,1]
def t3588 := AffineClosure.positive t3587 l3587
def t3589 := AffineClosure.negative t3587 l3587
def l3589 : Linear 13 := ![-1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t3590 := AffineClosure.positive t3589 l3589
def l3590 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t3591 := AffineClosure.positive t3590 l3590
def t3592 := AffineClosure.negative t3590 l3590
def t3593 := AffineClosure.negative t3589 l3589
def l3593 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t3594 := AffineClosure.positive t3593 l3593
def t3595 := AffineClosure.negative t3593 l3593
def t3596 := AffineClosure.negative t3586 l3586
def l3596 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,-1,1,1,1,-1]
def t3597 := AffineClosure.positive t3596 l3596
def l3597 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,-1,1,-1,1,-1]
def t3598 := AffineClosure.positive t3597 l3597
def l3598 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3599 := AffineClosure.positive t3598 l3598
def t3600 := AffineClosure.negative t3598 l3598
def t3601 := AffineClosure.negative t3597 l3597
def l3601 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3602 := AffineClosure.positive t3601 l3601
def t3603 := AffineClosure.negative t3601 l3601
def t3604 := AffineClosure.negative t3596 l3596
def t3605 := AffineClosure.negative t3585 l3585
def l3605 : Linear 13 := ![1,1,-1,1,-1,-1,1,-1,-1,1,1,1,1]
def t3606 := AffineClosure.positive t3605 l3605
def l3606 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3607 := AffineClosure.positive t3606 l3606
def t3608 := AffineClosure.negative t3606 l3606
def t3609 := AffineClosure.negative t3605 l3605
def l3609 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,1,1,1,1]
def t3610 := AffineClosure.positive t3609 l3609
def l3610 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,1,1,1]
def t3611 := AffineClosure.positive t3610 l3610
def l3611 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t3612 := AffineClosure.positive t3611 l3611
def t3613 := AffineClosure.negative t3611 l3611
def t3614 := AffineClosure.negative t3610 l3610
def t3615 := AffineClosure.negative t3609 l3609
def l3615 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3616 := AffineClosure.positive t3615 l3615
def l3616 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t3617 := AffineClosure.positive t3616 l3616
def t3618 := AffineClosure.negative t3616 l3616
def t3619 := AffineClosure.negative t3615 l3615
def t3620 := AffineClosure.negative t3584 l3584
def l3620 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,1,-1,1]
def t3621 := AffineClosure.positive t3620 l3620
def l3621 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,-1,1,1]
def t3622 := AffineClosure.positive t3621 l3621
def l3622 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,1,1,1]
def t3623 := AffineClosure.positive t3622 l3622
def l3623 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,-1,1,1,1,1]
def t3624 := AffineClosure.positive t3623 l3623
def t3625 := AffineClosure.negative t3623 l3623
def t3626 := AffineClosure.negative t3622 l3622
def l3626 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,1,1]
def t3627 := AffineClosure.positive t3626 l3626
def t3628 := AffineClosure.negative t3626 l3626
def l3628 : Linear 13 := ![1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3629 := AffineClosure.positive t3628 l3628
def l3629 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3630 := AffineClosure.positive t3629 l3629
def t3631 := AffineClosure.negative t3629 l3629
def t3632 := AffineClosure.negative t3628 l3628
def t3633 := AffineClosure.negative t3621 l3621
def l3633 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,1,1]
def t3634 := AffineClosure.positive t3633 l3633
def l3634 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t3635 := AffineClosure.positive t3634 l3634
def t3636 := AffineClosure.negative t3634 l3634
def l3636 : Linear 13 := ![-1,1,-1,1,-1,-1,1,-1,1,-1,1,1,1]
def t3637 := AffineClosure.positive t3636 l3636
def t3638 := AffineClosure.negative t3636 l3636
def l3638 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t3639 := AffineClosure.positive t3638 l3638
def t3640 := AffineClosure.negative t3638 l3638
def l3640 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,1,-1,1]
def t3641 := AffineClosure.positive t3640 l3640
def t3642 := AffineClosure.negative t3640 l3640
def t3643 := AffineClosure.negative t3633 l3633
def l3643 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t3644 := AffineClosure.positive t3643 l3643
def l3644 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,1,-1,-1,-1]
def t3645 := AffineClosure.positive t3644 l3644
def l3645 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,1,1]
def t3646 := AffineClosure.positive t3645 l3645
def t3647 := AffineClosure.negative t3645 l3645
def l3647 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t3648 := AffineClosure.positive t3647 l3647
def t3649 := AffineClosure.negative t3647 l3647
def t3650 := AffineClosure.negative t3644 l3644
def t3651 := AffineClosure.negative t3643 l3643
def l3651 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,-1]
def t3652 := AffineClosure.positive t3651 l3651
def t3653 := AffineClosure.negative t3651 l3651
def t3654 := AffineClosure.negative t3620 l3620
def l3654 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t3655 := AffineClosure.positive t3654 l3654
def l3655 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,1,1,-1,1,-1]
def t3656 := AffineClosure.positive t3655 l3655
def t3657 := AffineClosure.negative t3655 l3655
def l3657 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,1,1]
def t3658 := AffineClosure.positive t3657 l3657
def t3659 := AffineClosure.negative t3657 l3657
def l3659 : Linear 13 := ![1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3660 := AffineClosure.positive t3659 l3659
def t3661 := AffineClosure.negative t3659 l3659
def t3662 := AffineClosure.negative t3654 l3654
def l3662 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,1,-1]
def t3663 := AffineClosure.positive t3662 l3662
def l3663 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,-1,1,1]
def t3664 := AffineClosure.positive t3663 l3663
def l3664 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,1,1]
def t3665 := AffineClosure.positive t3664 l3664
def t3666 := AffineClosure.negative t3664 l3664
def l3666 : Linear 13 := ![1,-1,1,-1,-1,1,-1,1,1,-1,-1,-1,1]
def t3667 := AffineClosure.positive t3666 l3666
def t3668 := AffineClosure.negative t3666 l3666
def t3669 := AffineClosure.negative t3663 l3663
def l3669 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,1,1,1,1]
def t3670 := AffineClosure.positive t3669 l3669
def t3671 := AffineClosure.negative t3669 l3669
def l3671 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,1,-1,-1,1]
def t3672 := AffineClosure.positive t3671 l3671
def t3673 := AffineClosure.negative t3671 l3671
def t3674 := AffineClosure.negative t3662 l3662
end W113Vega13.C04

namespace W113Vega13.C04.N3562
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3562
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3562.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x15db35b,0x11021000011,[.raw 2 0x3d7dff5 32 0x13202323973375a31282e022b1e24041f0a1d101a04192e18280f240d01ff1b]⟩,⟨2,0xf03a010,0x11012000011,[.raw 2 0x3d77ff5 29 0x13202193905373231022b012602210c2002190a1702110a0e6e0c5519]⟩,⟨2,0x37facf8,0x1200100111101,[.raw 2 0x1fdf55d 6 0x13902012d02]⟩,⟨2,0x55c266f,0x1100100111120,[.raw 2 0x17df55f 32 0x7d3941387831372f072b28245a220c1d021a0a1808132210280d01c81b013202]⟩,⟨2,0xc7773fd,0x1100120111100,[.raw 2 0x17df55f 32 0x323973375a31282e022b1e24041f0a1d101a04192e18280f240d01ff1b013202]⟩,⟨2,0xd4fad51,0x1011010200110,[.raw 2 0x1d77fd7 35 0x7d35039033102b0b26089a220a1d32180a166e150a0f01c80a06a01701390132013106]⟩,⟨2,0x22bdbca,0x1011012000110,[.raw 2 0x1d77fd7 15 0x1930012b0126190701390132013106]⟩,⟨2,0x4a0b836,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x82cb04,0x1100100112101,[.raw 2 0x17df5dd 10 0x1390201380132013106]⟩,⟨2,0x14722db,0x1100120101100,[.raw 2 0x17df75f 8 0x137020132020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3562.length) := [(0x22b28,0,0),(0x4569f,0,1),(0x45688,0,2),(0x4565a,0,3),(0x45658,0,4),(0x4565f,0,5),(0x4566d,0,6),(0x45650,0,7),(0x45675,0,8),(0x4564d,0,9),(0x45670,0,10),(0x4568a,0,11),(0x45650,0,12),(0x34afb1e3,0,48),(0x185935db,0,51),(0x22ac1,1,1),(0x45555,1,2),(0x4552f,1,3),(0x4562d,1,4),(0x45716,1,5),(0x45712,1,6),(0x45575,1,7),(0x457da,1,8),(0x456e0,1,9),(0x456e9,1,10),(0x453e7,1,11),(0x458f1,1,12),(0x22b4e,2,2),(0x457ca,2,3),(0x456a4,2,4),(0x4562e,2,5),(0x455f2,2,6),(0x45862,2,7),(0x4560e,2,8),(0x456c0,2,9),(0x455b6,2,10),(0x4577a,2,11),(0x454a2,2,12),(0x22d4d,3,3),(0x453cc,3,4),(0x4583e,3,5),(0x45814,3,6),(0x45632,3,7),(0x453e2,3,8),(0x4554e,3,9),(0x455be,3,10),(0x4570e,3,11),(0x81c73c32,3,12),(0x22a72,4,4),(0x456a4,4,5),(0x456a6,4,6),(0x45488,4,7),(0x458c1,4,8),(0x45667,4,9),(0x4574e,4,10),(0x453cc,4,11),(0x4592c,4,12),(0x1a90dfe7a,4,34),(0x5e58f0a9,4,56),(0x22c5f,5,5),(0x458b2,5,6),(0x452e4,5,7),(0x45217,5,8),(0x4568f,5,9),(0x45674,5,10),(0x455ac,5,11),(0x4572f,5,12),(0x22c71,6,6),(0x452fa,6,7),(0x45214,6,8),(0x456ac,6,9),(0x45694,6,10),(0x455b0,6,11),(0x45749,6,12),(0x22de2,7,7),(0x45ab2,7,8),(0x454da,7,9),(0x456fc,7,10),(0x45ae6,7,11),(0x4512c,7,12),(0x22d89,8,8),(0x455a6,8,9),(0x4577f,8,10),(0x459c6,8,11),(0x4551c,8,12),(0x22b8d,9,9),(0x4564d,9,10),(0x45634,9,11),(0x45782,9,12),(0x225b8b7,9,43),(0x22a4d,10,10),(0x453fc,10,11),(0x457ae,10,12),(0x1218b622,10,49),(0x22b02,11,11),(0x45374,11,12),(0x22e32,12,12),(0x129e60b42,12,49),(0x18a89d0,13,29),(0x1650c21f,13,49),(0x5f77740,13,52),(0xf3a33a0,13,56),(0x1bb7c4ee,13,57),(0x18cedf73,15,34),(0x7523ca,15,43),(0x24b8621,15,49),(0x259b42a4,15,56),(0x26dcc7,16,43),(0x4c95a9,17,43),(0x1d6b5adb,17,49),(0x170c1fbf,17,56),(0xb1b1d58,17,57),(0x78e8c6e,18,57),(0x9100b5,19,43),(0x35d64fa,19,52),(0x1c6b67fc,19,57),(0x1f853cd,20,43),(0x16b41bc,21,49),(0x2e193f9,22,36),(0x2bdecd48,23,34),(0x57a92,23,43),(0x55c1f007,24,34),(0x1c7dbfeb,24,36),(0x249053,24,43),(0x735fee66,24,48),(0x7f7a610c,24,49),(0x116338fb,24,55),(0x2d6b117d,24,57),(0x90cb03b,25,52),(0x79f61e6,26,29),(0x1b1f270d,26,56),(0x1d56c8d,26,57),(0x10e1f461,27,56),(0x86dae8f,29,34),(0x25c3c6,29,43),(0x9798bb,29,48),(0x723e1231,29,49),(0xa427af7,29,52),(0x1a6c21c9,29,55),(0x792fcf6,30,56),(0x14527a6d,31,34),(0x1a9a855,31,56),(0x110e07ec,31,57),(0x966eedf0,32,36),(0x57dac39,33,51),(0x222de6b3,34,36),(0x2f6949f,34,40),(0x439fbe38,34,49),(0x7ee44a42,34,54),(0xcd780117,35,36),(0x7efc1c6b,36,46),(0xfa39cd6,36,50),(0xbdaef1ff,36,52),(0x973eb23,36,54),(0xc8b5bc9,36,55),(0x213f2e8,37,43),(0x2dba0789,40,55),(0x4f71da2,41,50),(0x17218bd,43,53),(0xa21d34f,47,49),(0x2c5d0c75,48,50),(0x4fa496b1,50,51),(0x2fa416eb,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x47e73,![0,1,-1,-1,0,3,3,-2,-4,-4,2,-2,4]),(0x12acdc,![0,9,-7,-5,4,28,28,-20,-35,-35,23,-21,40]),(0x1553e0,![0,1,6,-9,4,-12,-12,18,1,-32,40,34,-9]),(0x2a9c44,![0,14,-11,-40,25,-17,-17,-2,24,10,3,-8,34]),(86797,![0,24,-18,0,40,-7,-7,6,-6,2,-12,-6,11]),(0xd9540,![0,1,2,0,3,-27,-27,40,35,-9,3,25,-29]),(0x46423,![0,35,-28,0,40,7,7,-26,-11,-11,10,-28,35]),(82395,![0,12,-3,0,16,-13,-13,0,-10,-10,31,40,-10])]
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
theorem conclusion : AffineWireTree.Solves t3562 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3562

namespace W113Vega13.C04.N3564
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3564
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3564.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x12231b36dd1edd785806,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13a020404012c02]⟩,⟨2,0xd4ee81bae4bf77330146,0x1000120111101,[.raw 2 0x1fdf55d 10 0x13a0204020006012d02]⟩,⟨2,0x255302efd1c05935c3efc,0x1000210101100,[.raw 2 0x1ff775f 24 0x13a020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x43e8087fb7f09e1026b0,0x1000210101101,[.raw 2 0x1ff775d 25 0x13a02000419381931192f192d022b01290126281d0a0f6413]⟩,⟨2,0x3e37c964d7e532cd644e,0x11021000011,[.raw 2 0x3d7dff5 31 0x132023c373231052e022b0221021d021a021916180212180f140d5a00731b]⟩,⟨2,0x8f29df8d48b2e492bf20,0x11012000010,[.raw 2 0x3d77ff7 25 0x13902193a012b02210a2002190c12020f020e080d32001e15]⟩,⟨2,0x5823fa85498d7e094c4,0x11012000011,[.raw 2 0x3d77ff5 27 0x13202693a042b04212a2004192a1204110210020f020e280d7317]⟩,⟨2,0x319dfd9e952560cbd06e,0x111021000011,[.raw 2 0x357dff5 8 0x12c02013a020404]⟩,⟨2,0x15cbc54dda527651ef4be,0x1011010200110,[.raw 2 0x1d77fd7 33 0x7d35039033102b0b26089a220a1d32180a166e150a0f01c80a06a0170131020004]⟩,⟨2,0x15e125b7352fb890b64b4,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13402013102]⟩,⟨2,0x8e78c7e5545e6a637848,0x100102111100,[.raw 2 0x37df55f 28 0x4b31462e032b1e20021b021a1a1802171c120211020f019617013002]⟩,⟨2,0x6eb1a51a736234004030,0x100102111101,[.raw 2 0x37df55d 23 0x1431192e012b0528082008180a12020f50002d13013302]⟩,⟨2,0x2d27abc7714cd82b2ba0,0x111021010011,[.raw 2 0x357ddf5 8 0x12c020404013a02]⟩,⟨2,0x14565624bdcb9229baae8,0x111201010011,[.raw 2 0x357ddf5 24 0x329012702261e21661d0a1b141a0a160a12029813013a02]⟩,⟨2,0x550504d7ea85e43f6a7a,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x6a7c4f18bbdfd3c5b80a,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0xeca9322fdd9365ea9a56,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13a02482b25290dd62314200a1e05da1c141a0a160a130a0e02f20d0ea117]⟩,⟨2,0x8e47174d3df72e3e7c2,0x111001210011,[.raw 2 0x357ddf5 31 0x482b25290dd62314200a1e05da1c141a0a160a130a0e02f20d0ea117013a02]⟩,⟨2,0xc0d28e43549325f1ff0,0x1011010200010,[.raw 2 0x1d77ff7 25 0x1330222041431192e012b0528082008180a12020f50002d13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3564.length) := [(0x6eead804e08889fc8ca2,0,41),(0x4048fb50735e00050f68,3,38),(0x28f6dc1f319127f549750,13,14),(0x484f396937d17d5906d0,13,17),(0x14e57ce92c1b420441f08,13,18),(0x2318321f4e41c44bb744,14,45),(0x317571b50afbca897404,15,15),(0x6106b4ae82beec6f9e8,15,22),(0xadbc8c968b906d4fe658,15,33),(0xe6a3b8495e58f18be2f2,15,58),(0x9037a3ca607b27079f20,16,32),(0x1c7a43e9823696e063e4,16,43),(0x3ae705061572533ce882,17,43),(0x115e09b52474e06434434,17,49),(0x2c94d89d6b9d919278f00,18,18),(0x14665e909ddfe444e7030,18,24),(0x24e3b809a7f9517390bc,18,26),(0x2e6b7cb3e398279642f0,18,43),(0x525e98d97e2778889578,18,45),(0x1c75599772fbf15bf6a2,20,43),(0xc31a465c4a2a8bc8b6dc,21,35),(0x10132ff21d3b9cfafc24e,21,49),(0x3a99106706e213c763b0,22,32),(0x191cc9ecbac01eaf7c530,23,34),(0x1160c2f6c91c7a1b177f4,23,57),(0x60460c5cbc7040cdaec0,24,25),(0xa2a472014b2ca0a131f0,24,29),(0xa5bdc88f08ee9387424,24,51),(0xc31b583bdd9c297cf284,25,56),(0x6e4b72ace03dd775be20,25,57),(0x127b93a46d7e1118c45c4,26,26),(0xcb08bb127044a7d93c,26,43),(0x26ade079f9a5f18719400,26,56),(0xc7c488bdb730d6fc4e,27,43),(0x317e6b3f878dc00864450,28,29),(0x1757d6cec9e731356c76,28,43),(0x1c25f3957b36b583fd6dc,28,49),(0xb008dd9195eab9b0e624,29,29),(0x3342b002318ac1d1512a8,29,40),(0x5f60d79695bdd1df7926,29,43),(0x24c35f2b69146bfc981c2,29,45),(0x301f2cdaaaaba89dc4f5c,29,57),(0x1133b82d528f47817cc70,30,35),(0x3c0bb3ea31fd0baac9d04,30,52),(0x18457a219720579273614,31,53),(0x96aeebb6f7bfdcb0add4,32,33),(0x9ff14c73e6bc50dc194c0,32,36),(0x1fbcc58cda31db84e09bc,32,46),(0x22897a01070f931730a88,33,34),(0x44a33b1f1242b6f281f5c,33,35),(0x82f990e43f7e87766a6,33,43),(0x58f71639933a4227d9a4,34,38),(0xab21da7257bc19f077a0,34,41),(0xeb5e8c36de86cd44950e,35,38),(0x4b2efde043580afefc6a,35,39),(0xba8e2fb4bf5420aca25e,35,41),(0x13262df4466f4c91989,38,43),(0x12c389f9be2249f1523e9,38,49),(0x2d1a0e99d1b7860ef4b2,38,50),(0x1135be06a1415505330b1,38,58),(0x2d9385941ff8ff7d447,39,43),(0x3a4f37022869deccd8d6,39,52),(0xc5a7a3f0d2aa3f61cba,39,56),(0x14905a59838c2d591e34,39,57),(0x99ae60197b863cc0b7f,40,41),(0x1602e4a58a0a01b26b1,41,43),(0x929c3614c167d427ed0,41,50),(0x568c6edee4d264eabbcb,41,52),(0x521ba153b7686eb3a1be,41,58),(0x4a7d3aa82ced428075a,42,43),(0x2dd2b7b8ad2d18c11967,42,49),(0x16709ea4c32410e19e77,42,50),(0x27add23b1b7b1c2cfb97,42,57)]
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
theorem conclusion : AffineWireTree.Solves t3564 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3564

namespace W113Vega13.C04.N3565
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3565
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3565.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1e7416d4c4fe11cd8,0x11021000010,[.raw 2 0x3d7dff7 32 0x139023c373231052e022b0221021d021a021916180212180f140d02c000731b]⟩,⟨2,0x3e4779012c7d24500,0x11021000011,[.raw 2 0x3d7dff5 31 0x132023c373231052e022b0221021d021a021916180212180f140d5a00731b]⟩,⟨2,0x6dd49a3036691bc90,0x11012000010,[.raw 2 0x3d77ff7 25 0x139020f31142e012b0820061802170a12020f460c46002815]⟩,⟨2,0x7cbe9b614c7e98780,0x1001010101120,[.raw 2 0x1f7775f 34 0x78395a3878371e31062b01273c233c22221a0c190c181816301202891b013a022404]⟩,⟨2,0xe8ccb0bdf702a488,0x1200110101100,[.raw 2 0x1fd775f 6 0x13702013a02]⟩,⟨2,0x63b86f6645136fa78,0x1020110101100,[.raw 2 0x1fd775f 6 0x13602013a02]⟩,⟨2,0xc98fefe4359ca500,0x100102111100,[.raw 2 0x37df55f 28 0x4b31462e032b1e20021b021a1a1802171c120211020f019617013002]⟩,⟨2,0x15991998fa82c15d8,0x121001010011,[.raw 2 0x377ddf5 6 0x13a02013602]⟩,⟨2,0x2ca4758aa35a98318,0x100102111101,[.raw 2 0x37df55d 23 0x1431192e012b0528082008180a12020f50002d13013302]⟩,⟨2,0x5cd21a121606f2ba8,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x4b3db9a107ff9e58,0x110101010021,[.raw 2 0x35dddfd 34 0x13a02240478395a3878371e31062b01273c233c22221a0c190c181816301202891b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3565.length) := [(0x111ce0bca8cd625c00,0,28),(0x3baa69127d334c060,0,32),(0x2903019cac8061c50,0,38),(0x1281dff590a416528,0,41),(0x739428e0df545b4cb8,12,54),(0x83207f2cd134a4d8,13,13),(0x4027eac8a1bbdb560,13,24),(0x2e59eb8175336e940,13,34),(0x1a4ba4fd3a20d40a0,13,53),(0x73391083321f26390,14,57),(0x5f70fbcc11d6ab6e,15,43),(0xa5b1e606d723a9be8,15,46),(0xd71f0d4e63c9d22b0,15,52),(0x387f4b9c74df6d530,15,53),(0x51c766ae31c98c568,15,55),(0xf1485f0da8702b600,15,58),(0x7c237f212f1d8714,16,43),(0x9067b3c3e87cb4a6,17,43),(0x124c3f11f51f4a6de8,18,18),(0xc12c765b83d55e9c0,18,35),(0x18e0ad5aef2b2368a,18,43),(0xb023fd037847ad888,18,51),(0x1486ba0ce1017166e8,18,54),(0x4557ced8a3deb3990,18,57),(0x22251525bd4de0e610,22,35),(0xb7d31278e741cda6,22,43),(0x1fc683956e7eaa17e8,22,49),(0xbbb3f644ed5ebc420,22,55),(0x1f8e5e522e97113810,23,34),(0xb2404807b1f94fe78,23,56),(0x9e9ecd831a3f2fe58,23,57),(0x52af29e7a0e40a30,24,29),(0x46ce8d1cdd999dab30,24,34),(0x9a5adc2e070a5288,24,43),(0x33f0171eeef5997d0,24,44),(0x123ee27d4bcc318788,24,49),(0x3ea2aafdf00247a28,24,50),(0x6b66a20ae0c62c008,24,55),(0x2cb4bf35b3db76268,24,57),(0x481eb61994f233870,25,34),(0x88a396e6d6ad24b20,25,50),(0x395d41227bf0db1a8,25,56),(0x946e6339c0171d8,26,43),(0x2adb90c4ef1efeba0,26,50),(0xd511e5085423c97b0,26,52),(0x1c3ec8763a0f87658,26,55),(0x589b215dff88519a0,27,34),(0x8d5464762bb4306f0,27,50),(0x30458c0e7d7c0fb68,27,57),(0x6f42bd4f7df0a7a80,28,36),(0x1b3581e1f08389d0,28,43),(0x4bb8aa6690849d628,28,50),(0xcaa502a6ff576c668,28,55),(0x3d112bf89455ac010,29,29),(0x2d02d3cf95613ae2,30,43),(0xb2dcc365a705a6210,31,34),(0x5a2ba88b31c7ffde,31,43),(0x5e4f9ec29101b3f28,31,52),(0x120cd80785bead4fc0,32,36),(0x736014cfffc65f06,32,43),(0xed017a0fc314c3a50,32,49),(0x4f17e88cf7440128,33,52),(0x15bb8801ce3bc7d580,34,46),(0x320a6d2dc31e1ba310,34,55),(0x72cfa8e36d2e43d90,35,35),(0x3a58560d6228ad90a0,35,54),(0xfb5a29818c7d0310,36,56),(0x14c3fdebc3c3e1f7a0,36,58),(0x212de34e935efcfcc,38,49),(0x3d31720662082a20,38,55),(0x1632c455a788934b,42,43),(0x20683aead4258ed3,43,55),(0xe8725e7b2624a0b98,45,55),(0x7c7de39a6a60c4ea8,46,46),(0x1748c766b4b7197f18,46,52),(0x8a388aade0d668b5c,48,54),(0x1d3c7c28f734b942c,48,56),(0x606b161491043b8e,51,51),(0x700581fa87f6da938,53,55),(0x37d8cb9029ee99e75e,54,54),(0x11637f2708392fe336,57,57)]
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
theorem conclusion : AffineWireTree.Solves t3565 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3565

namespace W113Vega13.C04.N3566
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3566
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3566.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,55616,0x11012000011,[.raw 2 0x3d77ff5 25 0x132021431142e012b08200618021708120211020f500c2d15]⟩,⟨2,0x3a1c5,0x11021000011,[.raw 2 0x3d7dff5 27 0x13202143837371431012b0621021f081a10180212120f100d6417]⟩,⟨2,81833,0x1100120111100,[.raw 2 0x17df55f 27 0x143837371431012b0621021f081a10180212120f100d6417013202]⟩,⟨2,0x1a224,0x1100102111100,[.raw 2 0x17df55f 25 0x1431142e012b08200618021708120211020f500c2d15013202]⟩,⟨2,11037,0x1011012000110,[.raw 2 0x1d77fd7 15 0x1930012b0126190701380134013106]⟩,⟨2,0x3e75d,0x1001010201110,[.raw 2 0x1f77f57 33 0x19371e3419330f3219310a2d022b1e231e22041a0a1802160a123c1b0138020a04]⟩,⟨2,91842,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,15935,0x110010200111,[.raw 2 0x35f7fd5 8 0x12e022204012f02]⟩,⟨2,51017,0x1100120101100,[.raw 2 0x17df75f 8 0x137020132020404]⟩,⟨2,91818,0x1010110201100,[.raw 2 0x1dd7f5f 25 0x136022d382d2d022b50230e1d041c121a02131012020d5a15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3566.length) := [(7040,0,0),(14658,0,1),(14669,0,2),(14210,0,3),(14102,0,4),(14223,0,5),(14226,0,6),(14163,0,7),(14239,0,8),(14237,0,9),(14213,0,10),(14206,0,11),(14199,0,12),(0x7101d,0,31),(14922,0,41),(0x904cb,0,55),(7088,1,1),(14243,1,2),(14310,1,3),(14495,1,4),(14266,1,5),(14256,1,6),(14223,1,7),(14061,1,8),(14222,1,9),(14169,1,10),(14098,1,11),(14238,1,12),(7105,2,2),(14225,2,3),(14669,2,4),(14135,2,5),(14135,2,6),(14363,2,7),(14152,2,8),(14146,2,9),(14210,2,10),(14163,2,11),(14266,2,12),(7295,3,3),(14354,3,4),(14490,3,5),(14364,3,6),(14092,3,7),(14135,3,8),(14575,3,9),(14135,3,10),(14422,3,11),(0x45136d,3,12),(0x98378,3,24),(0x26650,3,32),(0x891ac,3,53),(6925,4,4),(14429,4,5),(14382,4,6),(14016,4,7),(14209,4,8),(14403,4,9),(14124,4,10),(14307,4,11),(14169,4,12),(7182,5,5),(14278,5,6),(14229,5,7),(14315,5,8),(14588,5,9),(14218,5,10),(14471,5,11),(14278,5,12),(7107,6,6),(14332,6,7),(14422,6,8),(14518,6,9),(14274,6,10),(14503,6,11),(14265,6,12),(7241,7,7),(14535,7,8),(14199,7,9),(14466,7,10),(14299,7,11),(14387,7,12),(7293,8,8),(14053,8,9),(14572,8,10),(14303,8,11),(14474,8,12),(7088,9,9),(14399,9,10),(14170,9,11),(14476,9,12),(7181,10,10),(14427,10,11),(14293,10,12),(7136,11,11),(14412,11,12),(7169,12,12),(0x5b3e8,12,24),(0x54aec,12,26),(0x281552,12,35),(85756,13,13),(95365,13,24),(43564,13,29),(0x4053e,13,34),(11389,13,43),(0x2f332,13,52),(14263,13,53),(49243,15,34),(0x68643,15,52),(983,16,43),(9740,17,52),(55455,18,18),(0x51874,18,35),(59615,18,49),(42350,18,56),(17495,19,43),(0x1bf65,20,56),(0x3276d,23,56),(0x23abd6,24,34),(0xbd99e,24,36),(7980,24,43),(0x308b5,24,44),(0x5d6d7,24,48),(0x7ad0a,24,49),(29062,24,55),(81129,25,34),(0x56e76,25,52),(0x4d1d9,26,34),(17202,26,43),(13571,27,43),(83260,27,56),(0x3b5ff,28,56),(0x32fd2,29,36),(371,29,43),(0x35a1b,29,49),(0x62b80,29,55),(0x37144,29,56),(0x19125,30,52),(6649,31,43),(0x17f68c,32,36),(0x1e26d,32,55),(0x46151,33,52),(0x24b5f6,34,36),(0x1d091f,34,46),(0x25fb1,34,50),(0x21a4db,35,36),(98385,36,50),(0x1ecaef,36,52),(0xbca8b,36,53),(1262,39,43),(0x3dbb0,40,51),(423,43,43),(14096,43,45),(27851,43,51),(30713,43,55),(0x337e8,45,56),(0x28e9e,46,52),(0x659ed,47,50),(0x92c11,48,50),(0x403dd,49,53),(0x180fc0,50,50),(0x2f912,50,51),(0xb6e73,52,55),(0x40f27,52,56),(0x34581,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(69474,![0,1,-1,0,0,-2,-3,4,2,1,-3,3,-2]),(0x22f50,![0,2,-2,-1,1,0,0,-2,1,4,-4,-3,3]),(532,![0,15,-10,0,40,-12,-14,8,-3,-9,4,-1,4]),(1016,![0,4,-3,-7,-2,-18,-22,1,20,40,-17,25,-16]),(41129,![0,1,-2,-4,0,0,2,1,-2,2,-3,-2,3]),(238,![0,7,-3,40,17,23,6,-31,-37,26,-23,2,-6])]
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
theorem conclusion : AffineWireTree.Solves t3566 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3566

namespace W113Vega13.C04.N3567
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3567
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3567.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x53221,0x11012000011,[.raw 2 0x3d77ff5 25 0x132021431142e012b08200618021708120211020f500c2d15]⟩,⟨2,60113,0x1011012000011,[.raw 2 0x1d77ff5 28 0x130024b31462e032b1e20021b021a1a1802171c120211020f019617]⟩,⟨2,0x25282,0x11011000021,[.raw 2 0x3d75ffd 31 0x132021e344631052b1e243c220a1d041a061816120a10100f0c0d500c5f1b]⟩,⟨2,0x19486,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,61901,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,2668,0x100102111100,[.raw 2 0x37df55f 28 0x4b31462e032b1e20021b021a1a1802171c120211020f019617013002]⟩,⟨2,12721,0x1100100111120,[.raw 2 0x17df55f 31 0x1e344631052b1e243c220a1d041a061816120a10100f0c0d500c5f1b013202]⟩,⟨2,38307,0x1011010200111,[.raw 2 0x1d77fd5 26 0x193719363235012b012964220a180a161e153200019615013102]⟩,⟨2,0x37ab7,0x1020110101100,[.raw 2 0x1fd775f 8 0x136020137020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3567.length) := [(15727,0,0),(31410,0,1),(31456,0,2),(31483,0,3),(31531,0,4),(31507,0,5),(31496,0,6),(31425,0,7),(31491,0,8),(31470,0,9),(31437,0,10),(0xdbdad,0,11),(31486,0,12),(0x6467a,0,18),(0x121123,0,24),(0xf874a,0,28),(0x23c9f2,0,29),(0x94ee7,0,31),(21887,0,33),(0x4f818,0,40),(0x6b9b0,0,44),(0x231e43,0,45),(0x16d015,0,52),(0x1c349b,0,53),(15917,1,1),(31653,1,2),(31432,1,3),(31451,1,4),(31299,1,5),(31352,1,6),(31603,1,7),(31471,1,8),(31603,1,9),(31283,1,10),(31417,1,11),(31301,1,12),(15870,2,2),(31469,2,3),(31306,2,4),(31404,2,5),(31432,2,6),(31454,2,7),(31492,2,8),(31267,2,9),(31694,2,10),(31452,2,11),(31435,2,12),(15743,3,3),(31511,3,4),(31496,3,5),(31491,3,6),(31473,3,7),(31474,3,8),(31464,3,9),(31471,3,10),(31507,3,11),(31442,3,12),(0x2b7e4b,3,54),(0xe01c2,3,55),(15998,4,4),(31229,4,5),(31244,4,6),(32076,4,7),(31599,4,8),(31665,4,9),(31328,4,10),(31734,4,11),(31121,4,12),(15861,5,5),(31710,5,6),(31106,5,7),(31406,5,8),(31443,5,9),(31553,5,10),(31348,5,11),(31725,5,12),(15832,6,6),(31160,6,7),(31413,6,8),(31457,6,9),(31512,6,10),(31330,6,11),(31769,6,12),(16032,7,7),(31641,7,8),(31586,7,9),(31256,7,10),(31784,7,11),(30983,7,12),(15747,8,8),(31434,8,9),(31515,8,10),(31560,8,11),(31405,8,12),(16081,9,9),(30759,9,10),(31355,9,11),(31357,9,12),(16130,10,10),(31626,10,11),(31652,10,12),(15838,11,11),(31326,11,12),(0xdf2e2,11,55),(15900,12,12),(0x3c6d6,12,15),(0x152056,12,18),(33607,12,24),(0x52d29b,12,34),(0x712709,12,49),(0x32b6a1,12,52),(0x3814d,13,52),(0x3e539,13,55),(0x252c0,15,18),(20625,15,43),(0x1faa5,15,49),(0x6197a,15,52),(17838,17,43),(0x49af6,18,18),(98984,18,24),(0x2fb3d,18,35),(71086,18,43),(0x670ae,18,49),(0xb2f27,18,54),(2601,19,43),(25104,20,43),(40443,22,49),(0x6bc02,23,34),(0x3e9de,23,52),(0xfe5cb,24,34),(0x26c63,24,35),(0x28435,24,44),(0x6524a,24,49),(0x3b843,24,53),(0x7bf11,24,55),(0x9625a,25,34),(0x6d38d,25,52),(0x9e20f,26,34),(0x39360,26,50),(44069,26,52),(10762,27,43),(0x14b52f,28,49),(5709,29,43),(281,29,46),(0x6554d,29,49),(24085,32,36),(14487,32,43),(28496,33,43),(0x1c35d,33,49),(0x55737,33,52),(0x1e2566,34,36),(44145,34,43),(0x2c00f0,34,46),(0x218680,34,49),(0x37c0e8,34,54),(0x332d8b,35,36),(0x17190b,35,52),(0xa68be,35,53),(0x10960d,36,46),(0x40465,36,52),(0x3c6fda,36,54),(0x3d17ec,36,55),(1447,40,43),(30783,43,49),(0x1916f,46,50),(0x99947,46,55),(0xfc53c,49,55),(34428,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(27,![0,10,-4,0,34,-22,-20,40,7,17,-20,14,-29]),(26982,![0,1,-1,0,3,0,1,-1,-2,2,-4,-4,2]),(0x2e4ba,![0,2,-2,0,0,-2,-2,3,1,2,0,3,-4]),(3152,![0,6,-12,0,-5,7,7,-9,-6,37,-40,-15,5])]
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
theorem conclusion : AffineWireTree.Solves t3567 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3567

namespace W113Vega13.C04.N3568
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3568
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3568.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x107ab42e40ec9afb7e1e,0x11012000011,[.raw 2 0x3d77ff5 25 0x132021431142e012b08200618021708120211020f500c2d15]⟩,⟨2,0x990f1bacb408551af4a,0x1011012000011,[.raw 2 0x1d77ff5 28 0x130024b31462e032b1e20021b021a1a1802171c120211020f019617]⟩,⟨2,0x1beea2d449c38b720fa,0x11011000021,[.raw 2 0x3d75ffd 31 0x132020a3605340a31052f012b0a240a22021d021a04120410060f140c191b]⟩,⟨2,0x785f1196b710edd87fe,0x1011010200110,[.raw 2 0x1d77fd7 33 0x7d35039033102b0b26089a220a1d32180a166e150a0f01c80a06a0170131020004]⟩,⟨2,0xa7e7c4753b306af17d0,0x1011010200111,[.raw 2 0x1d77fd5 27 0x19351930012b6422021d0a1802161615020f280a32006917013102]⟩,⟨2,0x2689e4cb53d9c84f00,0x1011012000111,[.raw 2 0x1d77fd5 21 0x3730012b02210a200c1802150c0e32003c11013102]⟩,⟨2,0xeae0487302086c9798e,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x3546ab8bb7d39db5de8,0x100102111100,[.raw 2 0x37df55f 28 0x4b31462e032b1e20021b021a1a1802171c120211020f019617013002]⟩,⟨2,0x4facf7c3fd6ec38897c,0x1100102111100,[.raw 2 0x17df55f 25 0x1431142e012b08200618021708120211020f500c2d15013202]⟩,⟨2,0x1f2aec87571dc510a20,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x63dfa09ff291d1639e6,0x100102111000,[.raw 2 0x37df57f 21 0x131023730012b02210a200c1802150c0e32003c11]⟩,⟨2,0x17e7ed568a110b537d0e,0x101001010021,[.raw 2 0x377ddfd 29 0x1360219330f31012b6424042104200419041714160e1408100a0f5f19]⟩,⟨2,0x428592e7c2719463a6e,0x1100100111120,[.raw 2 0x17df55f 31 0xa3605340a31052f012b0a240a22021d021a04120410060f140c191b013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3568.length) := [(0xa520f9688768b980830c,0,13),(0x485a6254b43062be7030,0,15),(0x2b7530baedf4a043e5e,3,42),(0xa35958fc1b68ae8f93c6,12,51),(0x2a4140df5b848e194d40,13,54),(0xe0737c8c4f80715c348,14,34),(0x66803d962d1f8c1b6b4,15,15),(0x302d5bb0363d0d450a8,15,29),(0xaac15ecd922838a160e,15,52),(0x27d94fe2880f67a39fbc,15,53),(0x161fabd871d7fe101ba0,15,54),(0xe6084220cb16765f74,16,43),(0x1cdd1b3877cc6674eff8,16,52),(0x1f7abdf30eb43ce4fbc,17,43),(0x2c31a5b0e4226aa95734,18,18),(0x13ff6d15215ea478c74c,18,24),(0x3aabc79b71527e043ea,18,43),(0x24d944f939df9836511c,18,51),(0x22855297271b90d971fa,18,52),(0x6c73c8b9e0026bdfc4,19,43),(0x67d722c1bb7773cd6ee,19,52),(0x442a8a7de390fe94e334,22,34),(0x7fafae76a4851be14a1c,22,36),(0xaa5fe7940f5539c16,22,43),(0x7938691bf2f2df01bc28,23,34),(0x58ac25bc21114c4cb70,24,24),(0x2b7e6035c163df4db4f0,24,34),(0x1ecc956ff783aa631350,24,36),(0x199b7529416e549e622a,24,45),(0x41b82a3c6cc567d04004,24,50),(0x93854c1bdc24bf579ae,24,51),(0x29009df59aba4106e66,24,52),(0x425c36e6c4214908b7c8,24,54),(0x6fd07b24474bd0c095c,26,29),(0x28119a4d2d29896e52b6,26,52),(0x8d6c38b2fe2fa446fac,26,53),(0x6da373af5bb34f0a89c0,27,36),(0x143f6e1c6a69adf6d470,27,50),(0x1da8ad0d1a8b8f3b88e0,27,52),(0x16d5a5d28d63d33af998,28,36),(0x8290cd698c843e438c,28,43),(0x37e7058a45d23419e218,28,49),(0x2941d420901012ee2f20,29,35),(0x48097533afb141f4e3f8,29,36),(0x1136e77e905438097d04,29,46),(0x5b73bf2afb7ee9d5ee0,29,49),(0x293325f7e86ff4280e12,29,54),(0xdb392cd124bc727fcea,30,52),(0x4b2f62dd4089c9a79c4,31,34),(0x17245568263a8473dec,32,32),(0x2631acd8169c5063bfc0,32,35),(0x634fc932cf6039cc84,32,43),(0x6fe18a8c1cb879f7308,32,46),(0xa421fc172aa04ae8ef6,32,49),(0xa440910e801c91674,34,39),(0x47be8e5e3380b1fdbee,34,42),(0xe0b39c1ed14e8b3fd4,34,43),(0x435a2a30c066d613ca4a,34,51),(0x42d531a041cc7dad01e,35,43),(0x624e794734adf6899aa,36,38),(0x24f0ccf9ad4d1cad0c8,36,39),(0x1f885aa1ce0a284eaf8,36,41),(0x22eae6253c2fb9c28a6,36,42),(0xaa792acf2866a0c9fc,36,45),(0x1703a1704249223814,39,43),(0x1393d3c64b49b2fdbc,42,43),(0x145e9daf32ef7bc01c2,42,49),(0xeb1bf78a6d3f67116,43,43),(0x407d07f7066aa6cf2be,43,53),(0x337a4f059e608369151b,46,53),(0x3a9dfe0325b422168cf0,48,48),(0x6a6ddec4add29eb0c2b,48,51),(0x1c0e72ade199cd44d5b1,49,52),(0x25496c81cc3076e9078a,49,53),(0x9540d05e4352a34a58e7,50,50),(0xbfc5225274685f62f981,50,53),(0x316f1b57ba46026114c9,50,54),(0x16c9aebb12a09c0f529b,51,51),(0x102aa9042f7a383a6c8f,51,54)]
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
theorem conclusion : AffineWireTree.Solves t3568 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3568

namespace W113Vega13.C04.N3573
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3573
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3573.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x258a3,0x11012000011,[.raw 2 0x3d77ff5 25 0x1320205393c35022b02210219141204110210160f180e4115]⟩,⟨2,67794,0x21011000011,[.raw 2 0x3f75ff5 6 0x13202013702]⟩,⟨2,0x60c49,0x1120100111100,[.raw 2 0x17df55f 6 0x13702013202]⟩,⟨2,0x1a37f,0x1011012000011,[.raw 2 0x1d77ff5 27 0x1300205393c31322e022b1620021b021a12180217101204117317]⟩,⟨2,0x19c75,0x1102111000,[.raw 2 0x3f5f57f 10 0x135020904012e020c04]⟩,⟨2,34237,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,31988,0x1111012000111,[.raw 2 0x1577fd5 26 0x42a012703261e210a1f1e1a0a160a126a0e1e0d02d415013502]⟩,⟨2,16667,0x1011010200111,[.raw 2 0x1d77fd5 29 0x1939143705342d321930012b6e22021d0a180e15020f0a0e5519013102]⟩,⟨2,36793,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c040135020904]⟩,⟨2,19429,0x1111010002111,[.raw 2 0x1577fd5 8 0x134020b04013502]⟩,⟨2,29988,0x1111010200111,[.raw 2 0x1577fd5 23 0x1938022a01aa220a1c141a0a102c0e0a0d018711013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3573.length) := [(36269,0,0),(73880,0,1),(73779,0,2),(73111,0,3),(73733,0,4),(73142,0,5),(73128,0,6),(73755,0,7),(73762,0,8),(72310,0,9),(74721,0,10),(74268,0,11),(73380,0,12),(35841,1,1),(71858,1,2),(74479,1,3),(74321,1,4),(73855,1,5),(73949,1,6),(73586,1,7),(73670,1,8),(73897,1,9),(73895,1,10),(73678,1,11),(73775,1,12),(35790,2,2),(74604,2,3),(74700,2,4),(73656,2,5),(73726,2,6),(73948,2,7),(73863,2,8),(73714,2,9),(73798,2,10),(73844,2,11),(73678,2,12),(36517,3,3),(73078,3,4),(73289,3,5),(73235,3,6),(73246,3,7),(73293,3,8),(73095,3,9),(73455,3,10),(73364,3,11),(73275,3,12),(36311,4,4),(73605,4,5),(73561,4,6),(72920,4,7),(73022,4,8),(73902,4,9),(72746,4,10),(72811,4,11),(73437,4,12),(0x3fe4fa,4,34),(0x3f2a3,4,54),(36645,5,5),(73269,5,6),(73740,5,7),(73670,5,8),(73053,5,9),(73789,5,10),(73808,5,11),(73396,5,12),(36626,6,6),(73764,6,7),(73644,6,8),(73047,6,9),(73762,6,10),(73771,6,11),(73424,6,12),(36571,7,7),(73322,7,8),(73837,7,9),(73262,7,10),(73226,7,11),(73610,7,12),(0x1a3830,7,34),(36663,8,8),(73877,8,9),(73131,8,10),(73208,8,11),(73595,8,12),(36015,9,9),(75010,9,10),(74502,9,11),(73301,9,12),(35912,10,10),(72483,10,11),(73617,10,12),(0x37cfe7,10,34),(36406,11,11),(73647,11,12),(36729,12,12),(0x27f9b0,12,51),(0xc2a3a,12,53),(0x5ca68,12,55),(0x280814,12,57),(0xe0c1b,13,36),(0x9d977,13,54),(0xb25e8,13,57),(27607,14,18),(83882,15,34),(0xaebae,15,36),(13147,16,57),(0x98c19,18,24),(0x6fd5a,18,35),(34752,18,43),(0x31093,18,46),(0x143f53,18,50),(0x8815a,18,52),(0x52510,18,53),(0xffd71,19,53),(0x14ac86,19,57),(0x3931f,21,34),(0x891bc,23,34),(0x115817,24,34),(0x1a87a7,24,36),(16173,24,43),(0x1992a,24,44),(0x6b6d5,24,45),(0x84d0f,24,50),(45380,25,29),(0x6cbf7,25,54),(54421,26,29),(0xa83d7,26,34),(0xbc0bc,26,54),(1886,27,43),(15760,28,43),(0x4f051,29,35),(0x124b5c,29,44),(0xc235e,29,45),(66088,29,46),(0xb6672,29,49),(0x8375a,29,57),(83105,30,34),(0x5cb4e,32,34),(0x722da,32,54),(29944,33,54),(13824,34,41),(0x4ff0c,35,53),(0x63bd0,35,54),(0x28aca,36,43),(0xbd019b,36,50),(0x32f816,36,52),(0x58646a,36,56),(0x1e87ce,36,57),(1826,40,43),(4758,42,43),(8048,42,45),(1161,43,43),(22827,43,53),(73142,43,54),(21017,43,56),(0x71ee4,45,50),(0x7bb9d,45,52),(0xd1873,45,56),(0x21760,46,54),(0x121299,49,53),(0x3689a,49,54),(0x174079,49,57),(0x2d72f,51,53),(0xbde6b,53,53),(0x370020,53,55),(0x103d18,54,56),(0x3999cc,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(17271,![1,3,-3,1,4,-3,-3,4,2,0,-4,0,-1]),(217,![11,33,-27,13,36,-26,-26,40,16,5,-39,2,-12]),(0x43d39,![2,-1,1,3,-3,0,0,1,1,0,1,0,-4]),(43,![32,-3,2,4,-18,12,12,-11,-11,40,-40,-27,5])]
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
theorem conclusion : AffineWireTree.Solves t3573 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3573

namespace W113Vega13.C04.N3575
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3575
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3575.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x8ecbfe3b87f7de01534,0x11012000010,[.raw 2 0x3d77ff7 27 0x139022d3a28372d352d2e022b0221121f02152812040f5a0c5f17]⟩,⟨2,0x293b69ad361f60e10ac4,0x11021000011,[.raw 2 0x3d7dff5 14 0x13202013a013601310224020b0a]⟩,⟨2,0x2b8d0f229a57090db8a0,0x111021000011,[.raw 2 0x357dff5 12 0x12c02013a01360131022408]⟩,⟨2,0xabe37b1db3726541c2c,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x15393ed4e32d7480da90,0x1100102111101,[.raw 2 0x17df55d 27 0x2d3a28372d352d2e022b0221121f02152812040f5a0c5f17013902]⟩,⟨2,0x7b6cb173d11fbe1a650,0x1011012000010,[.raw 2 0x1d77ff7 27 0x133021e3a0f3814350531142e012b0a22022104200c1f14123717]⟩,⟨2,0x3d2c1e16dc32f58dc0,0x1100120111101,[.raw 2 0x17df55d 14 0x13a013401310224020b0a013902]⟩,⟨2,0x6febb487063ea50483d8,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13a01360131022408012c02]⟩,⟨2,0x63a7f088da04e3525f34,0x1102111000,[.raw 2 0x3f5f57f 35 0x3903903a935102b01270a1d01aa1c0a1a01a0180a170196120a1106d217012e020c04]⟩,⟨2,0x443efa88ee70419cee64,0x1011010200110,[.raw 2 0x1d77fd7 30 0x1963a01963803c233112b062a05290b2604d8226e1605d5130131020004]⟩,⟨2,0x36340b6d917e7e0889c,0x120100111100,[.raw 2 0x37df55f 6 0x13802013002]⟩,⟨2,0x1f94c95e04048477728,0x120100111101,[.raw 2 0x37df55d 8 0x138020004013302]⟩,⟨2,0x129d10a07a9cc6d6f090,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x135ec82688798671666c,0x1110012000111,[.raw 2 0x15f7fd5 35 0x12e020c0403903903a935102b01270a1d01aa1c0a1a01a0180a170196120a1106d217]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3575.length) := [(0x254cc4b6909640815f598,12,13),(0xffe03e07d2ec62bf5818,12,15),(0x17c0ec817ba2285cd190,12,24),(0xdd036fcaa9551df5eb0,12,43),(0xd3a1a0faaf6fe966e08,13,13),(0x1abe5cd9446481fa5288,13,24),(0x598ca63c5c5ad21c7e40,13,29),(0xd61f2663f7435d3fcab0,13,54),(0xd78b29bb94bed96ee914,13,58),(0x49e4b8508f2cd7babab0,14,14),(0x17d8104ac4b7d05ba62,14,43),(0x67547eaf4449ba343fb4,15,34),(0x268a18e8b816452436760,15,36),(0xdc3472655e726d37b9d8,15,52),(0xc8e3a9380db968fb6e8c,15,53),(0x117e33082ec1b472387c,15,54),(0x2be1fdec8388b5a1467c,15,55),(0x2c8110fc67f65aa986a,16,43),(0x618df730d34e49ef25e0,18,18),(0x4448627acffc41552658,18,26),(0x55f1d2294b69fcd041c,18,43),(0xed73ad261ff1aac3e88,18,45),(0x4c33c9316f8cf18c2d74,18,49),(0x8bbd45d819bd4e055258,18,58),(0x49c4cd902c5f6aabaa2,19,43),(0x148958f42007a9c29708,19,54),(0x57ff4c26b28184acc538,20,34),(0x76ac2e117b43324686,20,43),(0x58c9328dc5fc47fdbbd2,20,53),(0x8f7e55f948755800b3d8,22,36),(0x2f51cc51438331445bd8,23,52),(0x13aca1a122755b55e826,23,53),(0x7afe3b7069cf59409e0,24,24),(0x12a8c7de6dcc07fdaa00,24,26),(0x15fc196e77f593c994dcc,24,34),(0x122f7d4a4f79866037bc8,24,36),(0xc7324736ed85c6fc792,24,43),(0x4d7f9770ed7246072288,24,53),(0xa58a1e816e8980c3864,25,54),(0x1a58ab957468fd91b3e0,26,29),(0x2b92c67d37e06f222802c,26,34),(0x99d4823c2fb89e8b9576,26,53),(0xfe5c89a1f1abe90d30b4,26,54),(0x493fd495517f6965787c,28,34),(0x1db80b30df5659ae362f0,29,35),(0x2b34aeab8395bd1f35f48,29,36),(0x32ea291ed6047755f10,29,43),(0x10a30000a4d876942fd0,29,46),(0x1132a82834e7867fafb3c,29,49),(0x124107fcc3df3a85c624,29,54),(0xed53590ad3cb7397d58,30,34),(0xcd16d01b0fed17c1099c,33,34),(0x21c136955522881191f90,33,36),(0x3e36b0fcad59f5a79b0,33,43),(0x73c01c9783cc03247684,33,53),(0xa960d0a50c5aecd24154,33,54),(0x37efe173c78a698172a6,34,38),(0x6635332267f89ecc142,34,39),(0x22a7b0b37b1a7bb16216,34,41),(0x73bf0558350f77a01300,35,56),(0x7018ffd66cdb1aba8a8,36,41),(0x3a49c8730bb68da35138,36,52),(0x4db0e166dc0c9ad82ecc8,36,58),(0x10d53b3c2f8e7add6ef0,41,52),(0x1b6e7c518fe4537e315e,41,53),(0x416f4e37c23f94b8d04,41,54),(0xd0efb63c3b31553c20,42,43),(0x6d858f27c9cbe96ab8e,42,50),(0x4556276ad4bfbe0541c,42,57),(0x10dbe594c1aa7e7ce227,43,48),(0xd33786e09fccd3ab1af,43,52),(0xfea264fc749613af33b,43,55),(0x40044088445a2f5558e0,45,45),(0x2715fc89edd7bbbab579e,47,53),(0x974ee23d6360f0df76ee,49,56),(0x6b2e819d52c52f986afc,50,50),(0x17aadb04a1008c565758c,52,53),(0x73230cf3b6352e3f2815,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3575 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3575

namespace W113Vega13.C04.N3576
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3576
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3576.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1a18bbb2f112778b80,0x11012000010,[.raw 2 0x3d77ff7 25 0x139020f35052e012b022002170a12080f060e0a0c28001915]⟩,⟨2,0x70a13ae7ce829f580,0x1120100111100,[.raw 2 0x17df55f 6 0x13702013202]⟩,⟨2,0x13f71d3edeee6436e0,0x21011000011,[.raw 2 0x3f75ff5 6 0x13202013702]⟩,⟨2,0x40daa38562c64ac00,0x1120100111101,[.raw 2 0x17df55d 8 0x137020004013902]⟩,⟨2,0x143faa007496094b20,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x76d25257af5441c20,0x1110012000111,[.raw 2 0x15f7fd5 35 0x12e020c0403903903a935102b01270a1d01aa1c0a1a01a0180a170196120a1106d217]⟩,⟨2,0x1d901caa86662b140,0x1011012000010,[.raw 2 0x1d77ff7 21 0x13302193814352d2e012b08180217121228002d11]⟩,⟨2,0x74349784527b4b180,0x1011012000011,[.raw 2 0x1d77ff5 28 0x130024b31462e032b1e20021b021a1a1802171c120211020f019617]⟩,⟨2,0x3492fde2306dcbda0,0x1021011000011,[.raw 2 0x1f75ff5 6 0x13002013802]⟩,⟨2,0x128df389e715678080,0x120100111100,[.raw 2 0x37df55f 6 0x13802013002]⟩,⟨2,0x8b939858fa02a2460,0x1011010200110,[.raw 2 0x1d77fd7 32 0x6438029333072b022604d8220a1d32180a163c150a0f320e03c2170131020004]⟩,⟨2,0x27ab6f296b81ef080,0x1111010200110,[.raw 2 0x1577fd7 29 0x1933192d072b0527072605ee220a110a10500e3c0d02f7150135020004]⟩,⟨2,0xce8dc153d9c5b340,0x1001010110120,[.raw 2 0x1f775df 23 0xd2b0729012602ac230a1a78183c0d02c50f013a020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3576.length) := [(0x23fcb84cfb397c4980,0,20),(0x3598ac5e1dcbda040,0,22),(0x508de63753534dec0,0,30),(0x3ff3626344d31dfb80,0,33),(0x1fa1474fac3d8ff160,0,38),(0x9baa28a68210fb700,0,41),(0x913b6b7ecf7789b40,7,29),(0xe08e3808d7edf9af40,11,29),(0x1384f462b1278ecfd40,11,54),(0xecc27936a80479b100,12,12),(0x167a020f1e755f72300,12,55),(0xa97a5f2b3daa6cc00,13,13),(0x159e29c8a6d9537200,13,24),(0xa79a79b02cd5c0f80,13,29),(0xf255a91726b8e2580,13,36),(0x7f2a21ce5c8eff80,13,43),(0x4cc08098bbf4027ac0,13,52),(0x206582721c087bfa40,13,53),(0x2100fd92ecb26d1e0,13,58),(0x94c9c611efcb85380,14,14),(0x22612b7b1dc0a15ec0,15,15),(0x33555d6971f77179c0,15,34),(0x7393fae69d703e200,15,36),(0x15211b2f56ae87c5a0,15,58),(0x5c835d411824d2d6,16,43),(0x21283a10e2ba66a36,17,43),(0x33317e1bdd3ddeaf80,18,18),(0x143c8c4bba3db0700,18,43),(0x4777d30daf9ecc8920,18,53),(0x41f5245004ba63e880,18,54),(0x3f3def52082ef740,20,43),(0x1e8a80a796337c5980,21,58),(0x4b9e93ad4f49e736,22,43),(0x4284d21375bede48c0,23,34),(0x2703229368ab7b7c0,23,43),(0x1f94fdb7b8b3c97cc0,24,24),(0x2ad251678ceac0a80,24,29),(0xa133103b4e433f1180,24,34),(0x36c60a29a46a542560,24,44),(0x3c2f58c35c3da5c000,24,50),(0x46b4ec485a5af2f1e0,24,57),(0x32b01794db193f92a0,24,58),(0x28507d96253db75180,25,34),(0xe1f95181f3915c9c0,26,29),(0x6187455ab7a9a78340,26,34),(0xf823f99c77667a40,26,43),(0x31084a2ec575186fe0,26,52),(0xccf9cf63660d69920,26,58),(0x9542c16e0867058580,29,36),(0x1248dee67328df8980,29,44),(0x68e302066d2dbd3780,29,49),(0x4dd7b8d42e51877f80,31,34),(0x150fde16029673e540,31,52),(0x4419ca02173f2b7200,32,34),(0x5933d28b3e40b180,32,58),(0x695683c491480e4980,33,34),(0x23df4d6d2637441d6,33,43),(0x1ebbb33dab097ea2a0,33,58),(0x904dfabead8f55bc0,34,41),(0x271e40c79c25736c20,34,50),(0x637013accf75ec7600,35,55),(0x955afbd9668573a580,36,48),(0x19e4ddb7d3b765ca7e0,36,52),(0x1b77b3522e8b1afb60,36,54),(0x1e5cb1fa47e7664f,38,43),(0x7cdaada9f7be0c2a0,38,58),(0x5e11f330c0776fb1,39,43),(0x1dc351de8804d7ff,41,43),(0x80d976d5d950f8b99,43,55),(0x505b454826af5cfa30,44,54),(0x9dbcb140ba82ad4510,46,56),(0xfbb3873f3e61a5e90,49,53),(0x30e1415e0f2ea85540,49,54),(0x3416176980a95abc30,49,56),(0x9f03ba1300cc7796f0,50,50),(0xedaf6da4cd691ecb20,50,58),(0x16cb8520a6eddae730,52,58),(0x5140347176cb887420,53,53),(0x14f364039943546fe50,53,55)]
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
theorem conclusion : AffineWireTree.Solves t3576 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3576

namespace W113Vega13.C04.N3577
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3577
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3577.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x596cf9acce4659d83cf6,0x21011000011,[.raw 2 0x3f75ff5 6 0x13202013702]⟩,⟨2,0x37776715a95d327d57ee,0x11021000011,[.raw 2 0x3d7dff5 27 0x1320219381931052e012b0a24021a0c180212160f3c0b28003c17]⟩,⟨2,0xa745879b3e9d174db090,0x111021000010,[.raw 2 0x357dff7 20 0x12d0214381435012b08180217120f0182002d0f]⟩,⟨2,0x1621cf22425eed28241fa,0x111021000011,[.raw 2 0x357dff5 19 0x12c0214381435012b08180217120f28002d0f]⟩,⟨2,0xb178219c19f1635d7d60,0x11012000011,[.raw 2 0x3d77ff5 29 0x1320201af38072b04214620021f041902154812061102104a0f01be17]⟩,⟨2,0x648d5904d6fa6db5661e,0x111012000010,[.raw 2 0x3577ff7 22 0x12d0241382d371435012b1220081802170182002d11]⟩,⟨2,0x12b27dfb7b251feefa7ac,0x1001010200110,[.raw 2 0x1f77fd7 17 0x1938012b0126322219090131020a020006]⟩,⟨2,0xf8bc00c1a1dcdf8564a4,0x1011010200110,[.raw 2 0x1d77fd7 33 0x293330b2b062606a0220a1d32180a163c150a0f320e01c80a04a6170131020004]⟩,⟨2,0x1665a17500c2900095fc,0x1011012000110,[.raw 2 0x1d77fd7 13 0x1930012b012619070131020004]⟩,⟨2,0x18e05f5c316ca90e73d48,0x1111010002111,[.raw 2 0x1577fd5 8 0x134020b04013502]⟩,⟨2,0x12b1a5b0bdf08012628c6,0x1001012000011,[.raw 2 0x1f77ff5 24 0x13802012a022903261e2166200a1e141a0a160a12029813]⟩,⟨2,0x119e9d184011a004e36b0,0x2001011000011,[.raw 2 0x3f75ff5 6 0x13802013702]⟩,⟨2,0x10d8cea235d0f3e35516c,0x1000120111100,[.raw 2 0x1fdf55f 19 0x14381435012b08180217120f28002d0f012c02]⟩,⟨2,0x62676e3d6d58dd8fad4,0x1000120111101,[.raw 2 0x1fdf55d 20 0x14381435012b08180217120f0182002d0f012d02]⟩,⟨2,0x5e6e7be69c6098cfeac6,0x1100120111100,[.raw 2 0x17df55f 27 0x19381931052e012b0a24021a0c180212160f3c0b28003c17013202]⟩,⟨2,0x23074ce5a24fff0f3360,0x11012000110,[.raw 2 0x3d77fd7 17 0x1932012b01261907013801370131020008]⟩,⟨2,0x5d9d84541442488f3582,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x1313c1114778e13556f16,0x1102111000,[.raw 2 0x3f5f57f 12 0x13502090401380137012e06]⟩,⟨2,0x5a3090e435071b832c4e,0x100102111101,[.raw 2 0x37df55d 23 0x1431192e012b0528082008180a12020f50002d13013302]⟩,⟨2,0x1565d307e7f162d45648,0x1001010200011,[.raw 2 0x1f77ff5 26 0x138022204012a022903261e2166200a1e141a0a160a12029813]⟩,⟨2,0x8206cfff2d3a03911ab4,0x1001010100021,[.raw 2 0x1f777fd 37 0x13802220402ac3603a93502ac311d2b0527222603fe2101aa1d321a01aa1001aa0d0ca717]⟩,⟨2,0x86464ef56a29e8d0830a,0x110100111120,[.raw 2 0x35df55f 25 0x5351e31022b0e1d061c021a0c160410100f020d2d15013802]⟩,⟨2,0x89859d11c47c430c75a,0x1010010101120,[.raw 2 0x1df775f 36 0x13602240223064b384b31052e032b0a24401d021b041a1e18041201960b01820001a019]⟩,⟨2,0xf30a31d15f7baeff4fe4,0x101101010021,[.raw 2 0x375ddfd 36 0x4b384b31052e032b0a24401d021b041a1e18041201960b01820001a01901360224022306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3577.length) := [(0x102755a220cfe231b0378,0,41),(0x2aa487f76e5a754163344,13,18),(0x24878c3e9b56e39d1e9f8,13,29),(0x3dc1b73d45fe557a7eec,13,43),(0xb48c70992fb16b45dcfa,13,52),(0x2ebd26a5e09785d136ea2,13,56),(0x27f5eda2e0b025ee0ac0,14,31),(0xeecb5a0090dcec32cad4,14,45),(0x123cd32ece4af93ff76c8,14,46),(0x40a3725f2917a7cf4ac8c,15,15),(0x226471713ac5511ee0c8,15,24),(0x3d65cd0fdc76f09fc2c8c,15,29),(0x493fbd112d6b7c500fe8,15,33),(0x15ba5e4778321f43f29ea,15,52),(0x1b853b424f946ae5e5b8,16,24),(0x313fdc6887832f1b7552,16,43),(0x1f22afb87c435f780a816,16,52),(0x3f5ba5be26ff3a9ca73e,17,43),(0x2ae54f9507c7af0aa9ed4,18,18),(0xb0164fde9756130a80d4,18,24),(0x31008beaaa071298117c,18,43),(0x2614b4f66856cbffd6d6,19,43),(0x605cd42b594ce4c0b793c,23,34),(0x641e27cf7ce6dc7bf2dc,24,24),(0x274847bba4d4b92924d00,24,26),(0x2baa540fd22728ac840a0,24,29),(0x2d346003ffa6a44170994,24,34),(0xbe68b31444bfeaa0a2e94,24,36),(0x553c4b0ce98236f1e1118,24,53),(0x132c8614285376ebbcc20,24,54),(0x2bd73074a9e6414954124,25,29),(0x63f8e62977edaad426f7e,25,52),(0x1d3e857d63315330f45e4,25,54),(0x1586b48fdc0ebe7ab6c34,25,56),(0xe30f0316b513b18469f04,26,34),(0x43309c35594e164b24c4,26,52),(0x432a52ca5c8c194f36426,26,54),(0x3c940873b15608413e826,26,56),(0x5ca2f0cfa810a11fdbe6e,28,49),(0x2e22f4e45468663a31ed4,29,31),(0xe8c0403f11df01e64f4,29,38),(0x4a751552bdec881ff2c,29,41),(0x2304ea3cd097c7f8a768,29,43),(0x1d88e0cd4c36e0bf6d160,29,49),(0x37e41c0c00ebf8272619c,30,34),(0xee41ca9db6cbeae8fb6,31,43),(0x5f256c0049e3d346b547c,31,52),(0x22f532456d2d846993c70,32,32),(0x1ce2e38045e5962468530,33,55),(0x1fa35b4639fbfd78fc412,34,38),(0xef0d3547645dbf8bfae2,34,41),(0x4e3e84ff40aacd0a8a56,36,43),(0x696c35c903ebdcf77bf,38,49),(0xe0a0df7ec24fbb236b37,38,53),(0x40dead9615d38fba591f,38,54),(0x1fca21d5d79ff228fad20,38,56),(0x2ccbd7bb4fc3e8b4189,39,43),(0x2bbfff359eca42a3498,41,43),(0x28ea4aebf333d9ba4191,41,53),(0x72f22081fe730301ad11,41,56),(0xf51b41bb5bd753bfe7,42,43),(0xe5cc56700f2b1e20752,42,45),(0xd70a48378e935bb6a5b,42,46),(0x218026d8befe1a13b7c6,42,50),(0x23b6f2fa940f65b6bf0e,42,53),(0x2bf4a48a06f84cfb76bb,43,56),(0x319bd9df623a7d47dda03,45,45)]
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
theorem conclusion : AffineWireTree.Solves t3577 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3577

namespace W113Vega13.C04.N3578
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3578
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3578.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x9df1147b210fbc4e72d8,0x11012000110,[.raw 2 0x3d77fd7 15 0x1932012b012619070131020c020006]⟩,⟨2,0x404fc61d2ad5a59e76a4,0x1011000021,[.raw 2 0x3f75ffd 33 0x1370219365f35092b64230a210420481d2a1634122610560f120d01aa0c01d71b]⟩,⟨2,0x14343beb2ceff506e8cf6,0x1021000011,[.raw 2 0x3f7dff5 26 0x13702012a032904261e210a1f1e1a0a160a120a107e0f02d415]⟩,⟨2,0x1fcabafe32c90fc5a91e,0x1012000011,[.raw 2 0x3f77ff5 21 0x137021933012b0a2112200a151412140f280c4611]⟩,⟨2,0x57e84f55eb1965501ba4,0x1001012000011,[.raw 2 0x1f77ff5 26 0x137020c04012a022903261e2166200a1e141a0a160a12029813]⟩,⟨2,0xc72ff305e2e90afbca4,0x1011012000010,[.raw 2 0x1d77ff7 23 0x133021431192e012b0528082008180a12020f50002d13]⟩,⟨2,0x118925809f1d74d9abd6,0x101021000011,[.raw 2 0x377dff5 27 0x137020b041e3505341930012b021d0a180215180f280a32003715]⟩,⟨2,0xc7d781ff7e772354b0c0,0x111021000011,[.raw 2 0x357dff5 21 0x12c0214371435012b08180217120f280c28002d11]⟩,⟨2,0x131f6f22b8b5ff19195a,0x1001010200110,[.raw 2 0x1f77fd7 19 0x1937012b01263222320c190b0131020a020006]⟩,⟨2,0xa79dbe386ef2a5b56808,0x1011010200110,[.raw 2 0x1d77fd7 33 0x293330b2b062606a0220a1d32180a163c150a0f320e01c80a04a6170131020004]⟩,⟨2,0x3e824364dfc7a57b18c,0x1111010002110,[.raw 2 0x1577fd7 10 0x136020b040135020004]⟩,⟨2,0x9afb3fa8e390cfeb6672,0x1111010002111,[.raw 2 0x1577fd5 8 0x134020b04013502]⟩,⟨2,0x494ebc045c8b1850818,0x1100120111100,[.raw 2 0x17df55f 21 0x5037032b021f021a02131e120211420f5511013202]⟩,⟨2,0x640c66d01240af5bf550,0x1000120111100,[.raw 2 0x1fdf55f 21 0x14371435012b08180217120f280c28002d11012c02]⟩,⟨2,0xc9351ee3c1ee7feeae04,0x1102111000,[.raw 2 0x3f5f57f 31 0xf37053628350f33052d012b0a22021d101c0c18041204114119012e020c04]⟩,⟨2,0x422efcdd278c99629858,0x110120111100,[.raw 2 0x35df55f 25 0x6937042b0220021e021d2a1c021b041a580f73130137020c04]⟩,⟨2,0x3c1c75cc637140fab89c,0x1001011000021,[.raw 2 0x1f75ffd 27 0x137020c0405351e31022b0e1d061c021a0c160410100f020d2d15]⟩,⟨2,0x42f091bbffd99209c198,0x100102111100,[.raw 2 0x37df55f 28 0x4b31462e032b1e20021b021a1a1802171c120211020f019617013002]⟩,⟨2,0x6ad1c66f666b6798409e,0x1001010100021,[.raw 2 0x1f777fd 39 0x1370222020c0602ac3603a93502ac311d2b0527222603fe2101aa1d321a01aa1001aa0d0ca717]⟩,⟨2,0x6326fe9e71e0ea5b0ff4,0x1010010101120,[.raw 2 0x1df775f 33 0x13602240223065f370531042b021f2a1d021b021a021802132812260f020d6e19]⟩,⟨2,0x6d04d0c68b007f2918e6,0x101101010021,[.raw 2 0x375ddfd 33 0x5f370531042b021f2a1d021b021a021802132812260f020d6e1901360224022306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3578.length) := [(0xe3c5b155cd2b499a3a6a,0,41),(0x1f0e64de50ad31a365228,12,25),(0xe53434998d8f72967d1a,12,38),(0x73d2fe8f646c61dcb7a0,12,41),(0x136757bb7c844443011c4,13,18),(0x2d5636c8212ef21d0f50,13,24),(0x1cee72f9032b13a1d93c8,13,29),(0x6f89c0e7f110aca71d4,13,43),(0xc452d840f8b14c603d54,13,52),(0x13111fcada91a530776a0,13,55),(0x1ead9065aa8232bd09cc,14,14),(0xe55e3f6258d06258414,14,43),(0x6d95dccdd464a7aeadd8,14,45),(0x1697ddbcff72bafc207f2,14,46),(0x2230ba76b71467b15b71c,15,15),(0x43e019d839847d39b88,15,16),(0x2910dc80d769b3c1b6088,15,29),(0x1a18bbd5f4588bf4095a6,15,52),(0xf6c3eb6c138788603020,16,52),(0x17b779ef2a7b1982837ec,18,18),(0x4f13ec81ab308ebf2670,18,25),(0x1373ac26a7177374e196,18,43),(0x265f21f5a6a2d9f3912e,19,43),(0x31a610187c7e6742be88,21,53),(0x13ea1adc9d9be5617886e,21,55),(0xf7b5a7b4cc120a6f3658,23,29),(0x121b8bc7af682c02aac,23,43),(0x40dc6022d48f72e8e650,24,24),(0x11ef883e5c36fea74a62c,24,26),(0x637eb20f3a91718a38c,24,29),(0x5ed6d894e116da92541c,24,34),(0x55f69cb653777e8bd9f20,24,36),(0xa15349071c651ca21d8,24,41),(0x781f7e7157ecec81c64,24,43),(0x12ed758df9d27590de226,24,53),(0x2578c5db9614c8455058,25,29),(0x36675e001ae62dd43a990,25,54),(0xdfa66018733d640d4d6e,25,55),(0x7b0c237ef119e79a7de40,26,34),(0x2066bc8d33fee9dabf15e,26,52),(0xa3fead336666caa62fdc,26,54),(0xaa6bb1ea518700f77e80,26,55),(0x1d0a0e45c84d230805792,28,49),(0x1716a4d122e39b55fe336,28,53),(0x1086a4d8b44572efd22ba,28,55),(0x111b37fee25f51ef62a08,29,31),(0x14f5afdb43f7b778a586,29,38),(0xf856d4c18913fc7133e,29,41),(0x22103509de804313adc2,29,43),(0x34363ec7ae38a08883bc8,30,34),(0x1628d757b93d51c13a80,31,32),(0x18184f1e72f993f5198a,31,43),(0x2fc453d60b7e575b81d44,31,52),(0x7f1ad4545fd02dcb49fc,32,32),(0x1ac2df3cb2aff613ca66,32,45),(0x10ca7a386a64f9a962e8,33,43),(0x101f8fcc99488c9e3b78e,34,38),(0x85f9b80ed08a668a3448,34,41),(0x2f8cf8f19e7d22c15ad,38,43),(0x3f83a15cbcbb136cc801,38,53),(0x255c6110dd21bc8ce967,38,54),(0xc192a48a574f977277f9,38,55),(0x6476cc1774c1c947a,39,43),(0x1125e32d0ab1d5ee30f3,39,54),(0x21e35d6654410c764ac,41,43),(0x2f5822602cfc1eb0567,41,52),(0x52f4b73a10108ea8c748,41,55),(0x79fbe406062af2f535b,42,49),(0xe4e6480032e851af237,42,53),(0x22276077f6b0cc54f944,43,51)]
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
theorem conclusion : AffineWireTree.Solves t3578 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3578

namespace W113Vega13.C04.N3580
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3580
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3580.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x2be45b4cf39e55ecdc50,0x1000210101100,[.raw 2 0x1ff775f 24 0x137020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x677cd8eb20644d71168,0x1000120111100,[.raw 2 0x1fdf55f 27 0x1e371936193514340530012b0221021a0c180c0f0a0d3c17012c02]⟩,⟨2,0x61b911feeccce261db0,0x11012000011,[.raw 2 0x3d77ff5 27 0x1320205376435042b0421022004192a12041102102a0f2a0e7317]⟩,⟨2,0x93f52b868c07ae4b334,0x1011010200110,[.raw 2 0x1d77fd7 35 0x293330b2b062606a0220a1d32180a163c150a0f320e01c80a04a61701360134013106]⟩,⟨2,0x3968dca9a1bec4e6490,0x1111010002111,[.raw 2 0x1577fd5 8 0x134020b04013502]⟩,⟨2,0x202b85259ae976a2c60,0x11021000011,[.raw 2 0x3d7dff5 29 0x13202373714361431012b0621021f081a10180212120f100d6e0b6419]⟩,⟨2,0xea8a23f6ba98842a6cc,0x111021000011,[.raw 2 0x357dff5 27 0x12c021e371936193514340530012b0221021a0c180c0f0a0d3c17]⟩,⟨2,0xbee925e2c9d8e0d2f8,0x1000210101101,[.raw 2 0x1ff775d 28 0x137013601340619317d2f7d2d062b0126781d0a14320f0a0d02ac13]⟩,⟨2,0x94e0b7f351441fb9d4,0x1011012000011,[.raw 2 0x1d77ff5 25 0x1300205361e31192e012b0c20021f021a0a18081204114115]⟩,⟨2,0x90597cad386d5d87d7c,0x1001010201110,[.raw 2 0x1f77f57 33 0x1e3714340f330f31232d022b14231422081a061806160e12020f411b0136020a04]⟩,⟨2,0xe5dbfaeeae20b5c5190,0x1011010001211,[.raw 2 0x1d77f75 11 0x134021936012b01261907]⟩,⟨2,0x129067b3ffa19124cf5c,0x111201010011,[.raw 2 0x357ddf5 24 0x329012702261e21661d0a1b141a0a160a12029813013702]⟩,⟨2,0xcd0205a50836e84a7d0,0x100102111100,[.raw 2 0x37df55f 25 0x5361e31192e012b0c20021f021a0a18081204114115013002]⟩,⟨2,0x4de1a52b032400fd1c,0x1102111000,[.raw 2 0x3f5f57f 10 0x135020904012e020c04]⟩,⟨2,0x61b911feeccce261db0,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x80ffa3df530634c3668,0x1000120111101,[.raw 2 0x1fdf55d 27 0x1e375536193550340530012b0221021a0c180c0f0a0d3c17012d02]⟩,⟨2,0x4c7e7de86a45800e130,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13702482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117]⟩,⟨2,0xb44fc64a75e78da578,0x100101211001,[.raw 2 0x37ddd7d 35 0x13601340131060293330b2b062606a0220a1d32180a163c150a0f320e01c80a04a617]⟩,⟨2,0x16f823c42d7e7a8c0ec,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x2d92e78baab42ca7710,0x101211001,[.raw 2 0x3fddd7d 31 0x13601350134061933192d072b0527072605ee220a110a10500e3c0d02f715]⟩,⟨2,0x201ae3a7729afb07250,0x102111000,[.raw 2 0x3fdf57f 26 0x13502042a012703261e210a1f1e1a0a160a126a0e1e0d02d415]⟩,⟨2,0x2bf9654af3696d52770,0x100102110100,[.raw 2 0x37df5df 15 0x1936012b0126190701340131013006]⟩,⟨2,0x59f19bacc541596c2c0,0x100101210001,[.raw 2 0x37dddfd 31 0x1360202932f02932d0b2b01260a200a1a01e6160a140a10640f0a0d04d817]⟩,⟨2,0x528605a920654e8045c,0x100101110020,[.raw 2 0x37dd5ff 11 0x1931012b01291907013402]⟩,⟨2,0x6b8391a66483cc5baf0,0x1101211000,[.raw 2 0x3f5dd7f 12 0x135020904012e0222020c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3580.length) := [(0x1d7c35ff32259fc55d30,13,14),(0x1d124ab846960b92f6e8,13,18),(0xc2c6a713918c91d18a0,14,14),(0x234f4914d7582330843c,14,45),(0xd2dab9f9123902482d4,15,15),(0xd06594f9f98b940e860,15,22),(0xe249dd3cdba026580f0,15,33),(0x8c7b32492b9be48582,15,43),(0x1186363af7647d67f64c,15,46),(0x3d0d79ac309c57af7104,15,55),(0xcaef6ca411515fdfb28,16,32),(0xd9a3dfdd74496843a6,16,43),(0x9cd77eaaa3b66476460,17,18),(0x1a8cb713812da972726,17,43),(0x99c76b2db7cc4649ba0,17,49),(0xdfe9301cb93888dc95c,18,18),(0xef293e323a5fd7f8ed0,18,24),(0x1567ce3e46c0203d8a,18,43),(0x20942f1f696a46c1a6c,19,43),(0xeb11d6c3f7fcaef6b4,20,43),(0x67d380e7aecc896fe48,20,53),(0x102f574efe9f4bd495a8,21,53),(0x875cd048d4be4593ed8,22,24),(0x1b7a4a615b5ee7dec050,24,25),(0xd25685b777bf0e10148,24,29),(0x207af936c229ce67d10,24,43),(0x26ab34a5e7632619894,25,52),(0x6702287521dba05b398,26,26),(0x26eddd247d513fc44bf8,26,34),(0x3308a67f4a2c75dd6dd0,28,29),(0x145ea52da933ebc5f5e,28,43),(0x20413b2e923b3e27fed0,28,54),(0x18964f6c099a0cd70a90,29,40),(0x687b61441325fc0d85e,29,43),(0x2d42d5d90cc409a05318,29,45),(0xfd0d566473c03dcd5c8,29,50),(0x6f3f51487354feb06bc,29,53),(0xd7c30d14c4c34ea45f4,29,54),(0x1e8301d23d9a327f923c,30,52),(0x11a02b87ffccba88388,31,32),(0x1178ddd92ca336ba7e20,32,33),(0x5f207b58dcf33dbb7e,32,43),(0xc2adbb0637b28805d30,32,54),(0x238f44e48bf2f0f066f8,33,35),(0x524c978375e21cb76a,33,43),(0x3954e294e88b36cf1624,33,54),(0x92b5838abaf0b4b66a0,34,38),(0xd9584739e7227402964,34,41),(0x1221c6dd0abcca31e70,35,38),(0x363327a0eb9fa8d720c,35,39),(0x54b027c3f70c2276ff0,35,41),(0x208065f10fe3a830640,38,45),(0x37c9cf18fa498e85ffa,38,49),(0x6272e649a7c387473e,38,50),(0xa4f7ae1b1a75f00ca44,38,53),(0x29f52f3f31e562b111e,38,54),(0xd40370a112024a6c3fc,38,55),(0x42cce254d84b725ae8,39,43),(0x2ea31d5b017704d16c,39,54),(0x1659fd7e05363d4cc5c,41,52),(0x520d3b9f3c2706553b8,41,53),(0x35898d464ea7afb4f7,42,43),(0x30d19c8395c383ff506,42,50),(0x756e85b8f1461245da,42,53),(0x3aa108c867fe1f6df6a,42,54),(0x15909b32d58ec54c20,42,55),(0x15e7c3c9b53d9cc1f3df,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3580 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3580

namespace W113Vega13.C04.N3582
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3582
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3582.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2ea7da0b257f7dd2a4,0x111021000011,[.raw 2 0x357dff5 8 0x12c020138022404]⟩,⟨2,0x13dfd29163bd5de94,0x11012000011,[.raw 2 0x3d77ff5 29 0x1320201af35072b0421021f041902154812061102104a0f460e01be17]⟩,⟨2,0xa2d922b2705086472,0x1100120111100,[.raw 2 0x17df55f 10 0x1380224020b06013202]⟩,⟨2,0x67c8fe5bf473954c8,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138022404012c02]⟩,⟨2,0x68e8fd1b2b7443b2,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c040135020904]⟩,⟨2,0xaa4d90c0576b0e658,0x1011012000011,[.raw 2 0x1d77ff5 26 0x130027d38019636019631062b01263c203c1f0a1a3c1103c213]⟩,⟨2,0x3dfe30ef10d0f42da,0x100102111101,[.raw 2 0x37df55d 27 0x373869362834022b04211420161f021804161612020e6e17013302]⟩,⟨2,0x23f7aaa2ee726621ae,0x1102111000,[.raw 2 0x3f5f57f 10 0x135020904012e020c04]⟩,⟨2,0x7eb36aa76d49de45e,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x14c633e69150a1f690,0x1000110121100,[.raw 2 0x1fd775f 8 0x138022404013702]⟩,⟨2,0x24041b1d727057100,0x1111010200111,[.raw 2 0x1577fd5 23 0x1937022a01aa220a1c141a0a100a0f2c0e018711013502]⟩,⟨2,0x117b5fe66022a9be42,0x1011010200110,[.raw 2 0x1d77fd7 35 0x293330b2b062606a0220a1d32180a163c150a0f320e01c80a04a61701360134013106]⟩,⟨2,0x13489650fd4a56fe2,0x100101211001,[.raw 2 0x37ddd7d 35 0x13601340131060293330b2b062606a0220a1d32180a163c150a0f320e01c80a04a617]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3582.length) := [(0x7c2284ea83004c2f48,0,24),(0xd00941e5bdad0792a4,12,13),(0x4ed8a92a1b0ec6a3c6,12,55),(0x180190e00372bfbed6,12,56),(0x2163674b402fa85b00,13,29),(0x17b25e5263a1ab3f40,13,34),(0x477196cd91e4493c,13,43),(0xc675113f2c76c9f0c,14,14),(0x325c58f0cb8b0f634,14,43),(0x63922165857ac57548,15,34),(0xc86c14cf2581e49818,15,36),(0x1c93323ebc4aae4e86,15,52),(0x2b40b4c46b1aab4450,15,53),(0xae0ecd7703803112,16,43),(0x872e61ca546a1985c,16,55),(0x4c6720c2e519402a0,17,54),(0x2fc10a7713a7b9eed4,18,18),(0x5b4c2d37be3d1cb08,18,43),(0x2dc2bfbe990734ec7a,18,45),(0x3b1a5c9436c35b0bae,18,50),(0x341a34926e41bba98,18,54),(0x2b89e3013ea05a3e44,18,56),(0x19e8ea05f656746492,19,53),(0x466cc42d5c9dac9c18,20,34),(0x33b5b887905fc0990,20,43),(0x570004e1c6dec1c7e8,20,53),(0xd692d2096f1e05d20,22,52),(0x2660b9323e3a863efa,22,53),(0x381026ff40cc5232,23,43),(0xc7e313d215cecefac,24,24),(0x1909bc2de8d1151eb0,24,26),(0x211a1931b12f74f6d8,24,34),(0x28deb102887aa0bf8c,24,36),(0x3232a3ff1dbf9a404,24,43),(0x4328e2ad01eab53186,24,48),(0x65298418ac889a99c,24,52),(0x3ac79b09b7585517dc,24,53),(0xe4f9b304070784f888,26,34),(0x157a0e7a1a3d5344f8,26,52),(0x3549ed0cea57fef352,26,53),(0x2d903cbf6381d81276,28,49),(0x2d15ee6a6f010a7376,28,53),(0xd3c615f9dc04ed5c80,29,35),(0xe35a283dcaefa7fba8,29,36),(0x46d2cdd6448604ff0,29,43),(0x4a8c14b603d98ca2fc,29,49),(0x4c180a6027c62945d4,29,54),(0x13c7f796ca73ce8504,31,52),(0x57215a3bc8a90fa7c8,32,36),(0xb47eb7f9e5ba8eab4,32,46),(0x20c7af4e19ed523b30,33,34),(0x16f06c1574fb48fbe,33,43),(0x5f21ada4eba9a90890,33,52),(0x12943b358633f2db60,33,53),(0xc651790e1339001ea,34,38),(0x2c4f9ed27a217d446,34,39),(0x40cb381a173fbf4b4,34,41),(0x9a3dad64f8f253a432,34,47),(0x7f97b3af73f8f66c6,36,55),(0x1b96c34cdc9c97d4,39,43),(0x1faed04c803ecbf44,39,54),(0x117479193e88867723,41,52),(0x73a66f46916ecf0b,41,53),(0x1aa40a604bbd262d,42,43),(0x5ddb7f5cab4840f07,42,50),(0x593f12ff67dda3e63,42,54),(0x256cc88da3889e2c8,43,51),(0x288144a4c05b5b722e,45,45),(0x8686b363832eeae90,47,53),(0x213c3e7a5393d6ba1c,48,50),(0x846882137d56b100f7,49,55),(0x25b408966f94696a5a,50,50),(0x232d755df9bda1e647,50,51),(0x32630abf221995e440,51,51),(0x50eccbece5f42aca3a,51,55),(0x71ca784b9d7012a4e5,51,56),(0x333d96c4f356a578cb,53,53),(0x191bfce518d05bb049,55,55)]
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
theorem conclusion : AffineWireTree.Solves t3582 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3582

namespace W113Vega13.C04.N3583
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3583
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3583.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x74f85c1190f18423a,0x11012000011,[.raw 2 0x3d77ff5 29 0x1320201af35072b0421021f041902154812061102104a0f460e01be17]⟩,⟨2,0x2de2712427251ae112,0x111012000011,[.raw 2 0x3577ff5 23 0x12c02143628351434012b0a2008180217080e5a0c2d13]⟩,⟨2,0xb79c33a4ef9e7b92a,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0xcad4021c91b468f66,0x11011000021,[.raw 2 0x3d75ffd 27 0x132020538053505340531012b0a22021806120210040f040d0f17]⟩,⟨2,0x15dfe3fddde24b2750,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c040135020904]⟩,⟨2,0x30258a871ae10f45fc,0x1011012000011,[.raw 2 0x1d77ff5 25 0x1300205361e31192e012b0c20021f021a0a18081204114115]⟩,⟨2,0x18a46df92777c646e4,0x100102111100,[.raw 2 0x37df55f 25 0x5361e31192e012b0c20021f021a0a18081204114115013002]⟩,⟨2,0x13448b64af0c86f38c,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a0229032614210a1f1e1a66180a140a12029813013802]⟩,⟨2,0x46a94e9ecb4bd5036,0x1102111000,[.raw 2 0x3f5f57f 10 0x135020904012e020c04]⟩,⟨2,0x220491f370633122,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x13f398dcb7da76b272,0x1001010111120,[.raw 2 0x1f7755f 24 0x19317d2f7d2d062b0126781a0a14320f0a0d02ac13013802]⟩,⟨2,0x3a061edb4d316aa3de,0x110201000011,[.raw 2 0x35fdff5 24 0x13802012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x5ffb0871e529086e0,0x110101000021,[.raw 2 0x35ddffd 24 0x1380219317d2f7d2d062b0126781a0a14320f0a0d02ac13]⟩,⟨2,0x7a8dde708de9ad56,0x1111010200111,[.raw 2 0x1577fd5 23 0x1937022a01aa220a1c141a0a100a0f2c0e018711013502]⟩,⟨2,0x1cc81c46e0af5a47e,0x1011010200110,[.raw 2 0x1d77fd7 35 0x293330b2b062606a0220a1d32180a163c150a0f320e01c80a04a61701360134013106]⟩,⟨2,0x5d14cb6c597f17e94,0x1111010200110,[.raw 2 0x1577fd7 31 0x1933192d072b0527072605ee220a110a10500e3c0d02f71501360135013406]⟩,⟨2,0xfdf70c7563deb63aa,0x100101211000,[.raw 2 0x37ddd7f 27 0x1310219361e341930012b6e22021d0a180e15020f0a0e280a5517]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3583.length) := [(0x73237e5e7a7e49824,0,32),(0x118abe2dd508a8be42,11,43),(0x44344b0b64a3751184,12,13),(0xa6bd60bdb9ec252730,12,18),(0x2c60fd3ee41bfeac4,12,33),(0x9ac0661e97f7881ca,12,43),(0x23a11da39a3918b5d8,13,13),(0xd049421d13c9ff3c4,13,36),(0x73cb788c58ed9fc65a,13,48),(0x53bb7cb6151b2e5726,13,52),(0x4cafec0fef348779d8,13,56),(0x3d4747703d78c82ac,14,14),(0x31c493249d3a30632,14,43),(0x14df1fe42ee3dccf94,15,15),(0x358ee06af88e8b1b68,15,22),(0x19e8e246a80c4e00e0,15,32),(0x1a935465e7aba8389c,15,33),(0x69724b039260156e14,15,52),(0x1e28031b02209310a8,15,53),(0x1dd941e0b60931224c,15,55),(0x3a6d9f7f6fa250bbc,17,52),(0x3d7141320a5c8decfc,18,18),(0xdb05a7f571756f262,18,43),(0x507f72609b58b15d0,18,52),(0x405407d064fb43ea14,18,53),(0x7f44e4e13cbd1fdf4,22,35),(0x44fdae14f72b703ad2,22,46),(0x5c32e6b48ab9073078,22,53),(0x31cca6bb91a32e82c8,22,54),(0x706a2471c6f9ae74ba,24,45),(0x4783ff4b5df319988c,24,51),(0x10ea6251ea2ed8b7728,25,34),(0x2cebfb100db2bd3592,25,51),(0x5da0b0df0108748ba4,25,52),(0x6969f4b820d54dea24,26,34),(0x29df6fc88d9d0009c6,26,52),(0x65ba06c6e94bc988b8,26,55),(0x1ac0e5a081da1b2bec,28,49),(0x4b3472ba35872d596a,29,53),(0x25106e470db489f8b2,29,54),(0x2136fe1cb6638fcaa0,30,34),(0x46ed135a267ff27a78,30,52),(0x83ad46b6794e7d9e0c,31,34),(0x2747f5546ace727e86,31,52),(0x92f6cbdf8cadb52ba,31,55),(0x14dad7f36e9d954a5e,31,56),(0x2d2909e47145569870,32,34),(0x2c7d3cd8e9039cd794,32,35),(0xa987ade3c7fb16c84,32,43),(0x8b4d51e0179794755a,32,49),(0x2543810cfa42d1d822,32,53),(0x29dbaca27fa9df25aa,32,54),(0xdb50e09ccd4cdd55cc,33,35),(0x3167ce5b2d475c1e6c,33,52),(0xbb9656bfae83b1ff18,33,56),(0x905c941f2284f8902,34,41),(0x2a47f99e48b4eebe0,34,43),(0x58754231083806e4a2,34,50),(0x20ce016782961f75a,35,43),(0x7e69642180c9dd5290,36,51),(0xa1caae9034e3a1d24,38,54),(0x89daa58f2209d5542,41,56),(0x977ce7b719ba4635,43,43),(0xbf9581504201e0906,43,51),(0x601fdf6110b9a73ca,43,52),(0x2bbd0812a47759456,43,55),(0x5b905bb6a4625b270,43,56),(0x351da61d44e0114979,44,50),(0x17979147e04e9174011,46,56),(0x81646f697fed27183a,47,53),(0x4ef4b70c0b09967fdd,49,52),(0x26d17c48d87085b2ae4,49,55),(0xa47d9927b2b370e650,50,50),(0x6672b621650e27eed4,51,54),(0x1a32067c9f10d1bc66,56,56)]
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
theorem conclusion : AffineWireTree.Solves t3583 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3583

namespace W113Vega13.C04.N3588
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3588
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3588.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x3c88f,0x1011010200110,[.raw 2 0x1d77fd7 34 0x2ac3704d833172b0c2a05290b260784223c203c1d01e6163c0f0997170131020004]⟩,⟨2,0x27f13,0x1011010200111,[.raw 2 0x1d77fd5 19 0x53705350a240a22021d04160415140f013102]⟩,⟨2,18080,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x4b40b,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201370224020306]⟩,⟨2,17666,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13502013102]⟩,⟨2,78606,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1370224020306012c02]⟩,⟨2,5414,0x110210000111,[.raw 2 0x35f7fd5 8 0x136022404012f02]⟩,⟨2,0x272bd,0x1100102111100,[.raw 2 0x17df55f 29 0x23381e370534022b3c241020041710120e11040f020e0a0c5019013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3588.length) := [(5767,0,0),(11739,0,1),(11742,0,2),(11542,0,3),(11505,0,4),(11499,0,5),(11556,0,6),(11515,0,7),(11552,0,8),(11533,0,9),(11534,0,10),(11544,0,11),(11532,0,12),(0x1dbf9,0,13),(0x15e494,0,24),(0x48335,0,29),(0x9ac467,0,34),(0x155d88,0,54),(0x8d2bd,0,56),(5436,1,1),(10909,1,2),(11751,1,3),(11590,1,4),(11897,1,5),(11728,1,6),(11785,1,7),(11778,1,8),(11904,1,9),(11611,1,10),(11675,1,11),(11810,1,12),(5460,2,2),(11749,2,3),(11745,2,4),(11899,2,5),(11698,2,6),(11758,2,7),(11744,2,8),(11814,2,9),(11730,2,10),(11664,2,11),(11838,2,12),(5770,3,3),(11545,3,4),(11505,3,5),(11570,3,6),(11545,3,7),(11543,3,8),(11506,3,9),(11554,3,10),(11580,3,11),(11529,3,12),(0x3d2bf,3,14),(0x2403e5,3,24),(0x2a56a0,3,55),(0x194da3,3,56),(5491,4,4),(11616,4,5),(11801,4,6),(11535,4,7),(11673,4,8),(11637,4,9),(11179,4,10),(11795,4,11),(11428,4,12),(0x2e564,4,51),(5732,5,5),(11489,5,6),(11492,5,7),(11484,5,8),(11427,5,9),(11582,5,10),(11499,5,11),(11511,5,12),(5725,6,6),(11567,6,7),(11499,6,8),(11464,6,9),(11699,6,10),(11460,6,11),(11579,6,12),(5741,7,7),(11538,7,8),(11522,7,9),(11518,7,10),(11580,7,11),(11525,7,12),(5769,8,8),(11489,8,9),(11603,8,10),(11533,8,11),(11522,8,12),(5736,9,9),(11609,9,10),(11507,9,11),(11507,9,12),(0x1af958,10,10),(11688,10,11),(11457,10,12),(0x8468ef,10,34),(0x224e0,10,43),(0x6cf61,10,54),(0x85f69,10,56),(5742,11,11),(11587,11,12),(5755,12,12),(0x15c499,12,13),(0x17f58b,12,34),(0x3859b0,12,36),(40595,12,43),(0x3ac97,12,50),(0x282636,12,55),(0x14aefb,12,56),(33437,13,43),(0x94ce5,15,36),(16334,16,43),(10751,17,43),(0x82ca5,18,18),(0x226aa,18,24),(200,18,29),(63816,18,43),(0x6039e,18,50),(0x52840,18,52),(2638,19,43),(32822,20,43),(0x3116f,20,50),(66919,21,36),(0x166c45,22,36),(32299,22,43),(0x6a944,22,55),(0x73778,22,56),(0x2ac62,24,24),(0x4aed4,24,29),(0x324700,24,34),(0x8bce9,24,36),(0x117cf1,24,48),(0x64a4d,26,51),(41040,28,54),(0x1591a2,28,56),(0xab6da,29,34),(0x1023a8,29,50),(0x1d8c0,29,54),(0x1ebc4,29,55),(0x1b189,29,56),(0x244c1,32,34),(0xd3831,32,36),(0x161899,33,36),(6291,33,43),(0x13e2f3,34,48),(0x524e8,34,53),(0x8a519,34,55),(3379,36,38),(0x18a13,36,47),(0x251e2a,36,48),(0x164650,36,55),(20494,36,56),(0x5453d,40,54),(1705,42,50),(895,43,43),(81790,43,53),(23365,43,56),(0x1d9c7c,48,50),(0xa5f2e,48,56),(0x123d86,49,51),(0x3b3f8,49,54),(0x2ab93,50,51),(0x17906c,50,53),(0xadcd4,51,52),(0x1e97dd,52,54),(0x312002,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(37300,![0,1,0,0,4,-1,-2,0,-1,-1,3,-2,1]),(702,![3,9,-3,0,40,-7,-16,1,-8,-8,26,-15,7]),(41121,![0,3,-2,1,1,-4,-4,3,4,4,-4,1,1])]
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
theorem conclusion : AffineWireTree.Solves t3588 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3588

namespace W113Vega13.C04.N3591
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3591
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3591.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x62c2e80ebf177b36cf820e,0x1000210101100,[.raw 2 0x1ff775f 24 0x13a020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x67cdbcb1fdef19201c618,0x1000120101100,[.raw 2 0x1fdf75f 31 0x13a0205390f360a340f320a310420041f041d021c081a0218020f0e0d2d1b]⟩,⟨2,0x1ce19482a0b824c4777c6e,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13a02482b25290dd62314200a1e05da1c141a0a160a130a0e02f20d0ea117]⟩,⟨2,0xe89ce03f2307a226ab480,0x11012000011,[.raw 2 0x3d77ff5 27 0x13202693a042b04212a2004192a1204110210020f020e280d7317]⟩,⟨2,0x19ec47aa55b8e606eed2f0,0x1001010200111,[.raw 2 0x1f77fd5 44 0x6d23a03a93701c83604bf35058a32332b0b2a01962307e82201fa19501602d41206d2000eec1b0131020a04]⟩,⟨2,0x362d83f7c32452a6649f0,0x1001010201111,[.raw 2 0x1f77f55 31 0x3a93a03a92c112b012a01270a1f01c81a01b41601b412079d130134020a04]⟩,⟨2,0x1975b22eeb2487678d3aec,0x1001010201110,[.raw 2 0x1f77f57 35 0x1e3a05370f33232d022b0a231422081a041808160e12020f2803411b0134020a020006]⟩,⟨2,0xdeef137dc6f5af212a28c,0x111001210011,[.raw 2 0x357ddf5 31 0x482b25290dd62314200a1e05da1c141a0a160a130a0e02f20d0ea117013a02]⟩,⟨2,0xacd1bf0433c7a8f864fe4,0x11021001011,[.raw 2 0x3d7df75 27 0x1320203040a3a05370f3514340a240221021a0218020f020d1415]⟩,⟨2,0x120082d996fa232ad8ea8,0x1000120110100,[.raw 2 0x1fdf5df 10 0x137022404012c020304]⟩,⟨2,0xa37f5bff22de7a7115322,0x1000120110101,[.raw 2 0x1fdf5dd 12 0x1370224020006012d020304]⟩,⟨2,0x3a3977ad6bab8afec11ea,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13a020404012c02]⟩,⟨2,0x3f0e86c80728da2d9fad2,0x111021000011,[.raw 2 0x357dff5 8 0x12c02013a020404]⟩,⟨2,0x10fbc8d09a757ead32e7b8,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13502013102]⟩,⟨2,0x11f5b6d4f698b06bc5284c,0x100102110100,[.raw 2 0x37df5df 30 0x193a193832376434322e012b012a14210a200a120a110196170130020304]⟩,⟨2,0x9b5a3b086b02360a4f07e,0x100102111100,[.raw 2 0x37df55f 25 0x5341931192e012b0c20021f021a0a180a1202113c15013002]⟩,⟨2,0x36ca94e1803b1283cbf20,0x11012001111,[.raw 2 0x3d77f55 34 0x143a14370a365532052e012b19280e210a2008180616140e01aa03641b0134020c04]⟩,⟨2,0x85058dfaf8a6e24fb2018,0x1102111000,[.raw 2 0x3f5f57f 19 0x13901380131012f01280203030d012e020c04]⟩,⟨2,0x702833ff711c2a2eea702,0x1101211000,[.raw 2 0x3f5dd7f 21 0x13901380131012f01280203030d01350224022306]⟩,⟨2,0x292f6330c6ec10d25adde,0x1011010201011,[.raw 2 0x1d77f75 32 0x1300222020306193a193832376434322e012b012a14210a200a120a11019617]⟩,⟨2,0x1b25b9d125240f643687a,0x1011010201010,[.raw 2 0x1d77f77 32 0x1330222020306193a193832374b34322e012b012a14210a20141201c8007d17]⟩,⟨2,0xe0cbe47ee624c4ee8bc3f,0x100101210000,[.raw 2 0x37dddff 25 0x13402012a0329012703261e210a1f1e1a0192160a1202d413]⟩,⟨2,0x51e46bfcb1dfd2500bd21,0x100101210001,[.raw 2 0x37dddfd 33 0x13402000402932f02932d0b2b01260a200a1a01e6160a140a10640f0a0d04d817]⟩,⟨2,0xff340cbabcb9bfa8e0c2,0x200101110000,[.raw 2 0x3fdd5ff 8 0x134020135020304]⟩,⟨2,0x9b15aada4d4727bcc1bc,0x1002101111000,[.raw 2 0x1fdd57f 6 0x12f02013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3591.length) := [(0x8b55489c66bceb699a24d,0,39),(0x2061f45dbf39be72e08500,0,41),(0x19d3ec84a72c539eed6b00,3,41),(0x5711088d8e23af8199bb6,12,38),(0x1335b65d0210bfb06f0340,13,13),(0x38c13a55d8f77905cf4594,13,14),(0xdd6044209f2602cb9c834,13,18),(0x3c52bb05020114e184e124,14,49),(0x12c45567d4264ec2cfa694,15,15),(0x1b921ef4e0b2281707bdfc,15,22),(0x13c50f882d66577fe15912,15,58),(0x7ee73cd3081530781c1b0,16,22),(0x17ecc616ffabcf6f65bc8,16,43),(0x2803af70166dab805de3fa,16,55),(0x109f67e9adb6152b56f9a,17,43),(0x1da159aeef84e077b64da4,17,52),(0xfe1b99cb546137e65c834,18,18),(0x128f91e97ea40bf9c5a180,18,29),(0x4d77d523f003f25bd992c,19,43),(0x4b613d16f113d843b2d6,20,43),(0x793f8c39bd63d571f9736,20,57),(0x90c9e20bb9881e4f72b4e,21,57),(0x286d8a8c2cffe5ac080726,21,58),(0x151b11768efbb48e5239a8,22,25),(0x6604999c9cb44d6ff4868,22,31),(0x8a4462c9ae8ea74b3072,22,41),(0x7fc521dd300232699899c,22,57),(0x806808ab846e382ab2db2,22,58),(0x42ef55a99f678e718f182,24,43),(0x9d788ce7b6b657212c66c,25,51),(0x8bfbfd8e9e5811e826066,25,55),(0x22565cc55a4b9be1ab54d8,26,26),(0xf5cfad9f6c2383b5722,26,43),(0x4629f5471b0402b15d7a30,26,58),(0x14b0dabcef51f7a78daf1c,27,34),(0x6a6d3322e5167c5c76f2a8,28,29),(0x1de245bbb11c4c74482b48,28,52),(0x411addc8c1c260a57c6370,28,56),(0xba96cca2652a70bc9f54c,29,43),(0x2bc99e48cf12ab074798d2,29,52),(0x4cf3eb2447d4d721ba3c8,29,54),(0x3a0cde9ee3287b7c192428,29,57),(0xf4e1e54a1020bcbe0fe6c,31,53),(0x1adce51413b221fb0f0d4c,31,54),(0x4b5e65fb9098d54942ac54,32,33),(0x79122e0fc0f2a249373814,33,35),(0x37c55d78833aa6d5f18526,33,58),(0x20df235a283ba31d726284,35,38),(0x149914da04fe4b99f684fa,35,41),(0x303036c378c5fc7b3839,38,43),(0x599df0ed673147335c925,38,49),(0x3124883cf4dc64ef3ffc6,38,51),(0x91460382351e950f26ffc,38,52),(0x1699fa095d32f2e04629fb,38,58),(0x189f09e40a0ae5aef1cd,39,43),(0xc2691a60de25b65073fd,39,56),(0x189ad604348c7d9d2ef00e,40,56),(0xf01bbfbd720e0616ed52d,41,56),(0x14bf25d494e4a5386c09b,41,58),(0x7f656e82113f9b1bcf6e,42,43),(0x6ffed61e44e3a7c23e9e,42,56),(0x9699dae9eeb2e4a25dc0,42,57),(0x432c29fa0d53e00457c1,43,43),(0x2344b5bd12af90ee29f42,43,53),(0x15a8bf55798b358c4c90c,43,54),(0x587f5f9eb19a9cfd5927d1,52,56),(0x3a1dcebbe158ce5b8b60cd,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t3591 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3591

namespace W113Vega13.C04.N3592
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3592
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3592.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x4d1358e,0x11021000011,[.raw 2 0x3d7dff5 12 0x1320201370224020b020308]⟩,⟨2,0x4fb6b10,0x1100102111100,[.raw 2 0x17df55f 25 0x1431142e012b08200618021708120211020f500c2d15013202]⟩,⟨2,0x453e46,0x100120111100,[.raw 2 0x37df55f 14 0x13701360131022402030a013002]⟩,⟨2,0x90e6f4,0x1100120111100,[.raw 2 0x17df55f 12 0x1370224020b020308013202]⟩,⟨2,0x16c537a,0x100102110100,[.raw 2 0x37df5df 36 0x7d3801af3703db3402ac2e0c2b022a01fa241421782046187812320e0687190130020304]⟩,⟨2,0x8afa58,0x1100102110100,[.raw 2 0x17df5df 31 0x32373734022b642402211220021514120211020f140e640c69190132020304]⟩,⟨2,0x67c659e,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201370224020306]⟩,⟨2,0x343cfc5,0x111001020011,[.raw 2 0x357dff5 10 0x13a0201370224020306]⟩,⟨2,0x51e4a1f,0x100120110100,[.raw 2 0x37df5df 14 0x137013601310224080130020304]⟩,⟨2,0x9a83a55,0x1102110000,[.raw 2 0x3f5f5ff 17 0x13801340132012f0209012e020c020306]⟩,⟨2,0x570059d,0x1000110121100,[.raw 2 0x1fd775f 10 0x1370224020306013a02]⟩,⟨2,0x22c4b5c,0x1110012000111,[.raw 2 0x15f7fd5 19 0x12e020c04013901380131012f01280203030d]⟩,⟨2,0x15b45fd,0x1110012001111,[.raw 2 0x15f7f55 17 0x12e020c020306013801340132012f0209]⟩,⟨2,0x721ad4,0x1110210001111,[.raw 2 0x15f7f55 17 0x1350224020306013801340132012f0209]⟩,⟨2,0x63069a,0x1110210000111,[.raw 2 0x15f7fd5 19 0x135022404013901380131012f01280203030d]⟩,⟨2,0x6a7fbc,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13502013102]⟩,⟨2,0x63069e5,0x1011010200110,[.raw 2 0x1d77fd7 35 0x1e1384b3503c233112b062a0829082602ac2302ac2201aa165a0f06eb170131020004]⟩,⟨2,0x30016af,0x1011010201110,[.raw 2 0x1d77f57 35 0x193a1933193101962f01962d072b02260a1a0196160a140a103c0f0390190134020004]⟩,⟨2,0x31243ce,0x110101020011,[.raw 2 0x35ddff5 10 0x13a0224040137020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3592.length) := [(19686,0,0),(39392,0,1),(39874,0,2),(39748,0,3),(39804,0,4),(39648,0,5),(39660,0,6),(39623,0,7),(39560,0,8),(39579,0,9),(39396,0,10),(39580,0,11),(39621,0,12),(0x221b26e6,0,16),(0x43bd164a,0,18),(0x6917290,0,19),(0x1a975de,0,29),(0x1678a4d2,0,34),(0x3d090872,0,51),(0x2f8704af,0,53),(0x56fd0f4c,0,56),(19869,1,1),(39916,1,2),(39140,1,3),(39470,1,4),(40042,1,5),(39730,1,6),(39815,1,7),(39710,1,8),(39811,1,9),(40166,1,10),(38966,1,11),(40203,1,12),(20081,2,2),(39170,2,3),(38804,2,4),(39542,2,5),(39746,2,6),(39845,2,7),(39841,2,8),(39816,2,9),(39696,2,10),(40850,2,11),(39577,2,12),(19972,3,3),(39930,3,4),(39723,3,5),(39743,3,6),(39749,3,7),(39729,3,8),(39694,3,9),(39732,3,10),(39760,3,11),(39729,3,12),(0x2c733f5e,3,15),(0xfdc434a1,3,34),(0xa3b9b276,3,35),(0x2a0a0c33,3,52),(20155,4,4),(39676,4,5),(39496,4,6),(39735,4,7),(39631,4,8),(39586,4,9),(40312,4,10),(39652,4,11),(39855,4,12),(0x15cc81e6,4,36),(19877,5,5),(39692,5,6),(39323,5,7),(39647,5,8),(39602,5,9),(39357,5,10),(39086,5,11),(39595,5,12),(0x3b163587,5,36),(19869,6,6),(39513,6,7),(39655,6,8),(39620,6,9),(39281,6,10),(39260,6,11),(39510,6,12),(19750,7,7),(39560,7,8),(39581,7,9),(39325,7,10),(40489,7,11),(39434,7,12),(19862,8,8),(39682,8,9),(39095,8,10),(39189,8,11),(39495,8,12),(19856,9,9),(39074,9,10),(39124,9,11),(39543,9,12),(20347,10,10),(40452,10,11),(39548,10,12),(0x8430065,10,34),(0x183e0290a,10,36),(0x24c94c6,10,43),(0x26a6ea83,10,50),(0x22b67e39,10,57),(20187,11,11),(39226,11,12),(19865,12,12),(0x25a3451b,12,26),(0x1d2172cd,12,49),(0x9b9d8dca,12,55),(0x27e7306,12,56),(0x3308c2,14,43),(0x1570e68a,15,34),(0x2db85327,15,36),(0x86f472,17,43),(0x54c82b,18,43),(0xe18d9e2,18,49),(0x2f38be9,18,52),(0x101c888,20,43),(0x84378da,24,34),(0x79992,24,43),(0x1c429da8,29,35),(0x123847ed,29,52),(0xc92c6ae,32,34),(0x19221910,32,36),(0x11928368,33,34),(0x6270e7,33,43),(0x114312865,34,36),(0xc438e5d5,34,50),(0x11a791e46,34,55),(0xd970b09c,34,56),(0x1af127a7,35,53),(0x1ebae2,36,41),(0x48bc7dc,36,43),(0x5521c8dc,36,46),(0x31d58924,36,54),(0x1b7edade,36,58),(0x10f736,38,43),(0x40604,42,43),(0x10ed9a4,43,48),(0x432a6f5,43,53),(0x1d9f6b4,43,56),(0x7c9fea3,48,55),(0x380c4d31,48,56),(0x229c8a59,49,53),(0x91bcd64f,49,56),(0x162f9286,50,51),(0x3cbcdbde,50,58),(0x637415b,51,55),(0xb9bf631,52,53),(0x28520f8a,52,56),(0xf5fa96c,57,57),(0x14fe7005,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x38d36,![0,30,-20,0,28,-9,-18,-10,-11,-11,40,19,7]),(0x8164e,![0,23,-28,0,6,15,6,-20,7,7,-12,-40,12]),(0xc9cf8,![5,1,-5,0,7,-10,-10,15,19,19,-40,-18,0]),(0x11d248,![13,-10,23,0,21,-29,-29,14,4,4,7,40,1]),(0x1179df,![12,40,-35,0,11,-5,-5,-23,4,4,-2,20,1]),(0x6ed9d,![40,19,-10,0,-20,-12,-12,36,-1,-1,35,-29,-1]),(0x206e20,![0,20,-13,0,1,0,0,-25,-10,-10,29,40,0])]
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
theorem conclusion : AffineWireTree.Solves t3592 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3592

namespace W113Vega13.C04.N3594
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3594
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3594.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x1467b9d33dac37c764f20d4,0x1000210101100,[.raw 2 0x1ff775f 24 0x13a020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x48a5760f28aa02fd5e996c,0x1000120101100,[.raw 2 0x1fdf75f 31 0x13a0219360f3423321431052d0820061f081d021c0e1a0418040f180d501b]⟩,⟨2,0xdc9639668cf9f8919c814,0x11021000011,[.raw 2 0x3d7dff5 29 0x132021e3a05390f360a341431012b041f041a061808120e0f0c0d3719]⟩,⟨2,0x4582613d464efbc61c1fac,0x11012000011,[.raw 2 0x3d77ff5 27 0x13202693a042b04212a2004192a1204110210020f020e280d7317]⟩,⟨2,0x1bed2857ec2ad7b7f49258,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13a020404012c02]⟩,⟨2,0x15d784e611b87c52b64054,0x111021000011,[.raw 2 0x357dff5 8 0x12c02013a020404]⟩,⟨2,0x5220f420d85f88a31ac6ec,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13a02482b25290dd62314200a1e05da1c141a0a160a130a0e02f20d0ea117]⟩,⟨2,0x9c7a8f6178df0399cb730,0x1000210101101,[.raw 2 0x1ff775d 26 0x13a02000419317d2f7d2d062b0126781d0a14320f0a0d02ac13]⟩,⟨2,0x4f0a7d94cefc6ce88f74c4,0x1001010200111,[.raw 2 0x1f77fd5 44 0x6d23a03a93701c83604bf35058a32332b0b2a01962307e82201fa19501602d41206d2000eec1b0131020a04]⟩,⟨2,0x77efddd24b02873f3774dc,0x1001010201110,[.raw 2 0x1f77f57 35 0x1e3a05370f33232d022b0a231422081a041808160e12020f2803411b0134020a020006]⟩,⟨2,0x2bae1f6990c672daa2e660,0x100102110100,[.raw 2 0x37df5df 31 0x64394b38193702ac344b2e082b032632200a1b2817280e0390170130020304]⟩,⟨2,0x3a420fe0e15e7d4fa67e70,0x100102111100,[.raw 2 0x37df55f 25 0x5341931192e012b0c20021f021a0a180a1202113c15013002]⟩,⟨2,0x27a06af2ae765a0fc0dd58,0x111201010011,[.raw 2 0x357ddf5 24 0x329012702261e21661d0a1b141a0a160a12029813013a02]⟩,⟨2,0x1f66610bd1e733f0ec1ee8,0x111001210011,[.raw 2 0x357ddf5 31 0x482b25290dd62314200a1e05da1c141a0a160a130a0e02f20d0ea117013a02]⟩,⟨2,0x4cd4e64e792a43e6050b6c,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13502013102]⟩,⟨2,0x2834a88ffd39b44c0e4b84,0x1000120110101,[.raw 2 0x1fdf5dd 12 0x1370224020006012d020304]⟩,⟨2,0x1b545d4831bc7b1b620770,0x11021001011,[.raw 2 0x3d7df75 36 0x13202030402f73a01c83932384b377d3602c534082b03291e1b1e18500f01960d048d19]⟩,⟨2,0x10994927edf684d98d699c,0x1102111000,[.raw 2 0x3f5f57f 17 0x13801320131012f0203020b012e020c04]⟩,⟨2,0x1f63c23120bf4db74c4a4,0x1101210000,[.raw 2 0x3f5ddff 19 0x13801340132012f0209013502240223020308]⟩,⟨2,0x5410250bae985deaf7868,0x1011010200011,[.raw 2 0x1d77ff5 27 0x13002220405341931192e012b0c20021f021a0a180a1202113c15]⟩,⟨2,0x10fd926b164e7046f25b44,0x1011010201011,[.raw 2 0x1d77f75 33 0x130022202030664394b38193702ac344b2e082b032632200a1b2817280e039017]⟩,⟨2,0x2c76039183b12dbc5ad934,0x1101211000,[.raw 2 0x3f5dd7f 19 0x13801320131012f0203020b01350224022306]⟩,⟨2,0x3835bd08817303427483ae,0x100101210000,[.raw 2 0x37dddff 25 0x13402012a0329012703261e210a1f1e1a0192160a1202d413]⟩,⟨2,0xa9428720b0893250c53b4,0x200101110000,[.raw 2 0x3fdd5ff 8 0x134020135020304]⟩,⟨2,0x273fd984d62d303a01332,0x100101210001,[.raw 2 0x37dddfd 33 0x13402000402932f02932d0b2b01260a200a1a01e6160a140a10640f0a0d04d817]⟩,⟨2,0x636934075de0e3296a240,0x1002101111000,[.raw 2 0x1fdd57f 6 0x12f02013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3594.length) := [(0x41e105f141b2e0a9b36580,0,41),(0x7a8bd5902ad1552f44de40,3,41),(0x6c0c841d79daa6be623cb0,13,13),(0xd03d7eb8476e34346d8090,13,14),(0x46e551ad092a652918f208,13,18),(0xa75e8b3665c10c8c016e04,14,49),(0x1a34cec3301450b95c4110,15,15),(0x8d9dd3971868635076cdf0,15,22),(0x8d1eef19c565704314b782,15,57),(0xaf85dab10cf6708342a654,15,58),(0xa5e1bd83e1e407508c3e8,16,22),(0x54efbee24852191ae7708,16,43),(0x2e98f04b81b0a7e568b0b0,16,54),(0x6ae4a9a98c626352d40728,16,55),(0x8c37e9d43e6f8d0e41944a,16,57),(0xa5d6fda6ee76b85444a50,17,43),(0x92c40c3216ab38db155868,18,18),(0x1d967f99d800c3856d878,18,25),(0x26895a89a8a82cd40d97c,18,43),(0x15750ab32664bdb70d98bc,19,43),(0x44076dd314d27353185468,19,56),(0x259f6e51e798eff6dab7b8,20,50),(0x9009e124272d6ca4017bb0,21,58),(0x5cacfd73d3b183d4ce3f8,22,23),(0x54fdd7b5f908b9a9b288e8,22,25),(0x48463362cb71d0f8dfd380,22,31),(0x57697523dcc8c2ed21fac,22,41),(0x912f19da6adb80750ccec,24,43),(0x2c3e34be73b5c3275383a8,25,51),(0x7af412b9def88ff5d99b88,26,26),(0x6b618125065b967ce89648,26,58),(0x36af6a6df8b9617d85544,27,43),(0x1a01629693027c71c38a1c8,28,29),(0x612c0834b8d5fa3433be04,28,52),(0x2477bead06cec47f4fc178,29,43),(0x7f54297908737cfd42ffb0,29,50),(0x15d3b02feb6b1c20720c610,29,52),(0xfe1d398022c9bd199a040,29,54),(0x9cb8f02e30e6773616f9c,29,56),(0x6d35de5d82178993a608ac,30,57),(0x20d9ff75e83c531279d3a4,31,54),(0x22396a51a5019e79cfff50,32,32),(0xe34e2c65acbacc3f1fb1e8,32,33),(0x1532d49a09f66ada0aeca58,33,35),(0x10e7dcc3a236857d4359800,33,58),(0x6c745a869efb1fee2d9898,35,38),(0x47fe32cc03934478221364,35,41),(0x251475ae4187bb1f2f7e88,38,49),(0x138909660005f9038d2f30,38,51),(0x28fa7448ff8f8a4c14ec72,38,52),(0xd6b361ecd8d9764eec9ff,38,57),(0x54766bbe05a8ed3c6e4408,38,58),(0x1e22a404f5a3f78912a16,39,43),(0x18f76ecac96f8578c4970f,39,50),(0x17fa22fc5e6813fd36fded2,40,56),(0x9820be3621ea8a1f0e91c,41,50),(0x4f9acb60d1b5057fa0b14,41,55),(0x2e8400d6a66bfdbf1282e4,41,56),(0x15eae268ef840bb3a42832,41,58),(0x6475e1271dc64695d66e,42,43),(0x42622a8f318422931eef0,42,50),(0x40d268f88fe3894e7cafa,42,56),(0xbd379eb4cc19749f5c4e4,43,53),(0x6cf4be299fad78f03930,43,54),(0x8e7a2087e1d1301608a7f0,45,54),(0xaf7e4784304baddb823800,52,56)]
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
theorem conclusion : AffineWireTree.Solves t3594 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3594

namespace W113Vega13.C04.N3595
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3595
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3595.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,16160,0x11021000011,[.raw 2 0x3d7dff5 12 0x1320201370224020b020308]⟩,⟨2,86954,0x11012000011,[.raw 2 0x3d77ff5 28 0x132024b3901af31072b0226282028170a110a0f280e02de0c029315]⟩,⟨2,0x1cc77,0x1100120111100,[.raw 2 0x17df55f 12 0x1370224020b020308013202]⟩,⟨2,62010,0x111001020011,[.raw 2 0x357dff5 10 0x13a0201370224020306]⟩,⟨2,56994,0x100120111100,[.raw 2 0x37df55f 14 0x13701360131022402030a013002]⟩,⟨2,12694,0x100120110100,[.raw 2 0x37df5df 14 0x137013601310224080130020304]⟩,⟨2,394,0x11021001011,[.raw 2 0x3d7df75 12 0x13202030401370224020b06]⟩,⟨2,78496,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201370224020306]⟩,⟨2,33661,0x1100102110100,[.raw 2 0x17df5df 17 0x193919341930012b0126190b0132020304]⟩,⟨2,78820,0x1000110121100,[.raw 2 0x1fd775f 10 0x1370224020306013a02]⟩,⟨2,0x275d4,0x1102110000,[.raw 2 0x3f5f5ff 17 0x13801340132012f0209012e020c020306]⟩,⟨2,0x22372,0x1011010200110,[.raw 2 0x1d77fd7 35 0x1e1384b3503c233112b062a0829082602ac2302ac2201aa165a0f06eb170131020004]⟩,⟨2,36290,0x1011010200111,[.raw 2 0x1d77fd5 35 0x1963902ac3801963502c53001962e062b0b2902de2201e61678153c0f089a17013102]⟩,⟨2,50352,0x110101020011,[.raw 2 0x35ddff5 10 0x13a0224040137020304]⟩,⟨2,399,0x1110012001111,[.raw 2 0x15f7f55 17 0x12e020c020306013801340132012f0209]⟩,⟨2,56921,0x1110210001111,[.raw 2 0x15f7f55 17 0x1350224020306013801340132012f0209]⟩,⟨2,8169,0x110120000111,[.raw 2 0x35dffd5 14 0x136022404013701310130020308]⟩,⟨2,2424,0x110120001111,[.raw 2 0x35dff55 14 0x136022402030601370131013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3595.length) := [(3231,0,0),(7191,0,1),(7634,0,2),(7449,0,3),(7589,0,4),(7691,0,5),(7632,0,6),(7430,0,7),(7649,0,8),(7663,0,9),(7457,0,10),(7940,0,11),(7443,0,12),(0xa98ac,0,34),(0x18ac45,0,51),(0x1720cd,0,52),(0x1b871d,0,53),(3744,1,1),(6983,1,2),(8128,1,3),(8950,1,4),(6076,1,5),(7273,1,6),(7813,1,7),(7696,1,8),(7768,1,9),(6628,1,10),(8867,1,11),(6616,1,12),(3583,2,2),(8125,2,3),(7569,2,4),(8675,2,5),(7770,2,6),(6900,2,7),(7323,2,8),(7335,2,9),(7621,2,10),(5840,2,11),(7925,2,12),(3636,3,3),(7230,3,4),(7470,3,5),(7435,3,6),(7459,3,7),(7440,3,8),(7450,3,9),(7440,3,10),(7405,3,11),(7462,3,12),(0xad9c0,3,15),(0x70360,3,16),(0xf32d0,3,25),(0x2b064,3,26),(0x7186c,3,28),(0xc82b4,3,35),(7763,3,41),(0x1f637a,3,45),(3799,4,4),(6946,4,5),(7793,4,6),(6777,4,7),(7428,4,8),(7456,4,9),(7194,4,10),(8099,4,11),(7482,4,12),(0x30a220,4,34),(0x127f3f,4,51),(3789,5,5),(6913,5,6),(9289,5,7),(7484,5,8),(7478,5,9),(8452,5,10),(7839,5,11),(7200,5,12),(4283,6,6),(7402,6,7),(7621,6,8),(7561,6,9),(7009,6,10),(7638,6,11),(7673,6,12),(3284,7,7),(7345,7,8),(7295,7,9),(8885,7,10),(7188,7,11),(8283,7,12),(3592,8,8),(7218,8,9),(8686,8,10),(8841,8,11),(7626,8,12),(3602,9,9),(8716,9,10),(8871,9,11),(7606,9,12),(2814,10,10),(4845,10,11),(7648,10,12),(0x13d9e6,10,34),(0x3d3ffe,10,36),(75903,10,43),(0x1e1125,10,50),(2600,11,11),(8559,11,12),(0xb22db,11,57),(3378,12,12),(0x205f5,12,43),(0x69339,12,49),(0xf25a3,12,50),(11676,12,52),(0x190224,12,55),(0x438e0,12,57),(0x46806,13,57),(0xcbcc4,15,36),(4211,15,43),(0x1d447,18,49),(96528,18,57),(16525,20,43),(0x93cac,24,57),(0x1e60c,26,57),(12336,27,43),(0x3de1e,29,35),(4870,29,43),(0x390bd,29,52),(0x11b6d4,32,36),(0xb763d,34,34),(0x42b786,34,36),(0x214405,34,48),(0x26c700,34,50),(0x289455,34,55),(0x289a32,34,56),(0x78e1a,35,36),(31592,35,54),(0x142f01,35,56),(175,36,38),(10525,36,41),(45378,36,43),(0x37b3a,36,45),(6365,36,46),(0xc54d5,36,53),(0x417c6,36,58),(335,42,43),(11184,43,48),(57247,43,53),(12849,43,56),(0x12135f,49,53),(0x2405e7,49,56),(0x1afc72,50,51),(0x16b6f4,51,55),(17455,51,56),(0x1e746,52,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(6,![2,29,-32,0,6,18,14,-36,9,9,-23,-40,30]),(34935,![0,1,-1,0,1,-1,-1,1,2,2,-4,-2,0]),(618,![0,39,-31,0,18,-17,-17,-12,3,3,4,40,3]),(94,![21,16,-24,0,-1,30,30,-40,-7,-7,-17,-16,-21]),(3391,![40,10,1,0,-7,-6,-6,12,-1,-1,10,-9,7]),(732,![0,20,-15,0,-5,7,12,-40,-16,-16,36,38,2]),(897,![0,3,-8,0,-11,27,26,-24,-5,-5,-12,-40,25]),(1688,![0,16,-5,0,7,-9,-7,-8,-16,-16,40,37,12]),(858,![0,21,-23,0,18,-14,37,-40,1,1,-24,4,9])]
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
theorem conclusion : AffineWireTree.Solves t3595 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3595

namespace W113Vega13.C04.N3599
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3599
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3599.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x5364bb2261e70fa128228,0x11012000011,[.raw 2 0x3d77ff5 27 0x132020f3a1431142e012b1e240820021708120811020f500c3c17]⟩,⟨2,0x7f10c56edb0ccd984f7b50,0x1011012000011,[.raw 2 0x1d77ff5 25 0x1300205341931192e012b0c20021f021a0a180a1202113c15]⟩,⟨2,0x175fada0027da824b65f678,0x111021000011,[.raw 2 0x357dff5 8 0x12c02013a022404]⟩,⟨2,0xbb2bec5936f9acebca9bd0,0x111001000211,[.raw 2 0x357dff5 10 0x138020004013a022404]⟩,⟨2,0x6f0d01570bb85fb2c1dc20,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0xf05b6049ecf6532b349cb8,0x110101000210,[.raw 2 0x35ddff7 10 0x138022404013a020004]⟩,⟨2,0x1072fc07f718aab723db8,0x110101000211,[.raw 2 0x35ddff5 10 0x1380224020006013a02]⟩,⟨2,0x22be09bb541c1d86aaaa0,0x110101002011,[.raw 2 0x35ddff5 6 0x13702013a02]⟩,⟨2,0x50ffebaf0b1b5c2efdc6f8,0x100120111100,[.raw 2 0x37df55f 12 0x13a01360131022408013002]⟩,⟨2,0x614cb665a80377816fb968,0x1100120111100,[.raw 2 0x17df55f 10 0x13a0224020b06013202]⟩,⟨2,0x94aa58fce4654736687520,0x100102111100,[.raw 2 0x37df55f 25 0x5341931192e012b0c20021f021a0a180a1202113c15013002]⟩,⟨2,0xe6686fadd61521fb17988,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13a022404012c02]⟩,⟨2,0x28716466bf584acd4ea130,0x110101011021,[.raw 2 0x35ddd7d 16 0x137020404013a01390130022402220a]⟩,⟨2,0x6f23b9ae173a2ff27e838,0x1001010111201,[.raw 2 0x1f7757d 10 0x13a0200040138022404]⟩,⟨2,0x4a446548b100b3d0e9a558,0x1010200111,[.raw 2 0x3f77fd5 20 0x13a013901320224022202000c0131020c020a06]⟩,⟨2,0x71c8305132cf0073291e00,0x1001010200110,[.raw 2 0x1f77fd7 18 0x13a01390130022402220a0131020a020006]⟩,⟨2,0x123fd676b947a090f598a0,0x1001010200111,[.raw 2 0x1f77fd5 18 0x13a013901300224022202000c0131020a04]⟩,⟨2,0x175dd661899a79a80b8108,0x1010100120,[.raw 2 0x3f777df 18 0x13a01390132022402220a0137020c020406]⟩,⟨2,0x247a444295a8e7e27f2aa0,0x1001010100120,[.raw 2 0x1f777df 16 0x13a01390130022402220a0137020404]⟩,⟨2,0xbc1bd6b4a911cf5957160,0x110101001021,[.raw 2 0x35ddf7d 11 0x13702193a012b01291907]⟩,⟨2,0x264ed296fd6ad22b121e40,0x1110101001021,[.raw 2 0x15ddf7d 44 0x137020c0405ee3a02c53608b33408b33202c52d382b0b2905ee226e2001961d03861a02841801960f0dbd1b]⟩,⟨2,0x175dd661899a79a80b8108,0x1100100111120,[.raw 2 0x17df55f 31 0x193714310a2f042b0a243222021a081812120410100f0e0d140c411b013202]⟩,⟨2,0x6846556041a554acf4c5f8,0x1011010201110,[.raw 2 0x1d77f57 27 0x53a192f192d012b0220161602140210080f020d3c150134020004]⟩,⟨2,0x1be7a834d5e86660687580,0x1001012001111,[.raw 2 0x1f77f55 18 0x13a013901300224020302000c0134020a04]⟩,⟨2,0x562df0c7b53b8ac94f278,0x100101211000,[.raw 2 0x37ddd7f 27 0x1310219351930012b6422021d0a1802161615020f280a32006917]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3599.length) := [(0xe3a894e8373fb1aae64290,0,41),(0x518756f35b821194f5d1a0,0,42),(0x47704588bfe3deca4be010,12,41),(0xbe94827c82dad246428920,13,13),(0x89bb0e50d8afe86f49afa0,13,26),(0xc5d45276be9c432de4046,13,43),(0xacc000d210793686168a60,13,53),(0x569a2d23b1ad622a563d30,13,55),(0x4fc02d372f6e365f5767828,14,55),(0x17300a8e555318b798a2990,15,15),(0x1724abdb95da19fa832e160,15,34),(0x7171375aa1ae58d930a830,15,35),(0x2660737e799a95091bb996,15,43),(0x55410a3c0f28d49ecf2628,16,58),(0x45d44b6134968904662d818,18,57),(0x2af1b6d0d07e76e68210e,20,43),(0xca33d4c2d6b62bab4ec600,21,51),(0xb85afeba40fe8ef7eff578,21,57),(0x74a77503b4011f38d28b0,22,32),(0x1efce35012f1822f1e78eb0,22,35),(0x24feca037022123d13914c,22,43),(0x11338e1765cd74339ea2270,22,49),(0xce2282956a1ec9b720dce0,23,29),(0xa8a30fb9e3235ed5538f540,23,34),(0x8061cd60a930de803591e0,24,24),(0x1f80e0801bec95f3f5dfc4,24,43),(0xae066640676b533c7e7080,25,51),(0xc4660aafc8b274f0605458,25,53),(0x11445609b44e172671c6960,26,34),(0x207baaf581e08c88c26f38,26,53),(0x25c45dd39fe92b58a3507b4,26,55),(0x12d38a44ec03a0912eabfb8,26,58),(0x446645d2d52e2f7f39e520,28,51),(0x703d65c3052a16f531fff8,28,55),(0xee234656d4be73608b43c0,29,36),(0x5341768b13ef1d0ce978d28,29,49),(0x210ab18f2949b545a19dd70,29,58),(0x6992e8e2dfda19328485fa0,32,35),(0x817195024425e315ddff530,32,36),(0xa57aa278347de5f4fe0c78,32,50),(0x1bdd5cb030b4982e2b73be0,33,34),(0x45a3379cb7424caadea37c8,33,55),(0xb635e7700985a014f70ad0,33,57),(0x6bfcb5623cea707278d2fc,34,43),(0xaac3d95bb1a4350808930,38,52),(0x799000513982b90249a552,38,55),(0x473306dd4c4ddd5758e6c,39,50),(0x2b59fe58388d61a168d16,41,43),(0x428e7740a374954eb4bfac,42,50),(0x8979bce32415d44f79184,42,57),(0x37ce0b566e3c99a496b3e,43,43),(0x2c7e8a166843ca640d1c74,43,45),(0x361cda157217989d60dd47,43,53),(0x2c3a3fb41ef9dd76105696,43,56),(0x13253ad41d030c11bb7a81,43,57),(0x4b41e069c886ab028980b08,46,54),(0x5df9e3e5cd43200275df074,46,56),(0x20a32b6a827c5ac2c62ac24,47,51),(0x15bc0444315bfc3f9a4a344,47,57),(0x8af6e94ad57e164766c404,48,52),(0x10358304f9df77f82afbd88,48,57),(0xf92b3c5666928047c68f7c,50,50),(0x3a7e54cd4ab006b10ddcb50,50,51),(0x29703df239556df0e699d70,51,51),(0xac0fc00d03366d664b7e630,52,56),(0x98093f1b783b343ff3dc52,55,58),(0x4561c657fe16d9bcac9d18,56,57)]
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
theorem conclusion : AffineWireTree.Solves t3599 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3599

namespace W113Vega13.C04.N3600
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3600
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3600.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x150b31eb6321e67b32,0x11012000011,[.raw 2 0x3d77ff5 25 0x132021431142e012b08200618021708120211020f500c2d15]⟩,⟨2,0xed452f1c8cb5520ca,0x1011012000011,[.raw 2 0x1d77ff5 25 0x1300205341931192e012b0c20021f021a0a180a1202113c15]⟩,⟨2,0x486c0879872800a8e,0x1100100111120,[.raw 2 0x17df55f 31 0x193714310a2f042b0a243222021a081812120410100f0e0d140c411b013202]⟩,⟨2,0x10fcecc3700f44bfbe,0x100102111100,[.raw 2 0x37df55f 25 0x5341931192e012b0c20021f021a0a180a1202113c15013002]⟩,⟨2,0x2e5dc1aae84655188,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x1b88b816c6ac25ca4,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a0229032614210a1f1e1a66180a140a12029813013a02]⟩,⟨2,0x2348c3274fb398fc84,0x110201000011,[.raw 2 0x35fdff5 24 0x13a02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0xb0c7218efa98ece9c,0x110101000021,[.raw 2 0x35ddffd 24 0x13a0219317d2f7d2d062b0126781a0a14320f0a0d02ac13]⟩,⟨2,0x1d3170f8bb00200ce,0x110101001021,[.raw 2 0x35ddf7d 21 0x137020d2b0729012602ac230a1a78183c0d02c50f]⟩,⟨2,0x7ad16c213eb5e66da,0x11010200111,[.raw 2 0x3d77fd5 27 0x19362d32012b05285a22082008180a15020f280046150131020c04]⟩,⟨2,0x24f1673e481ac0b5e,0x1011010200110,[.raw 2 0x1d77fd7 32 0x37381435018233032b02ac22061d1e1806162c151c0f0a0a0284170131020004]⟩,⟨2,0x9b4b4fa39929101d6,0x1011010201110,[.raw 2 0x1d77f57 33 0x2932f02932d0b2b01260a200a1a01e6160a140a10640f0a0d04d8170134020004]⟩,⟨2,0x1b2e4ad239e9ffff6,0x1011010201111,[.raw 2 0x1d77f55 25 0x12a0329012703261e210a1f1e1a0192160a1202d413013402]⟩,⟨2,0x1e47c94b45e5114e2,0x100101211000,[.raw 2 0x37ddd7f 27 0x1310219351930012b6422021d0a1802161615020f280a32006917]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3600.length) := [(0x2e018110b403b38d0,0,28),(0x385d6ad166cea32a80,0,32),(0x36fe427064453343a,0,39),(0x4c803d46ea2b6932,0,42),(0x24f2589ae8cd9895e8,3,33),(0x6e40261fe922ca968,10,16),(0x3c2d4c5ee92c51d108,10,31),(0x57f207ebad75e099e8,10,36),(0x82e19f25a42d90eca,10,43),(0x9a95415cc4c4f5763c,10,46),(0xd0b50098b8f15a3fa6,10,49),(0x110b400524bc9639a2,10,52),(0x1afd05beb3cf9afba0,12,18),(0x707e9e71210818ca4,12,43),(0x17c51bf36cfd663c44,13,13),(0x257ed4aa5a1c1de38,13,22),(0x3ce4703705404dd7a4,13,34),(0x7894c2744857d1f2,13,43),(0x17fea5eb96e05b9838,13,51),(0x1c4dfe2ece3ecfefd8,13,53),(0x465559b8938b15960,13,54),(0x1e596ca8a03448aede,13,55),(0x108590fbc0f6b4ff76,14,58),(0x122350eb90ef6a4c50,15,22),(0x331f431d00b4573478,15,24),(0x15716e06c6ad1e3524,15,32),(0x12afe03817ff59106,15,43),(0x2581dd5943726d6b20,15,55),(0x110a857655410a09f8,15,56),(0x42abaa969d8c65820,15,57),(0x8ce49486e648ad8bc,18,18),(0xc3b5f39a1ad96d050,18,35),(0x463e3c231ed5d317d8,18,57),(0xe10a21e0108959010,21,34),(0x1727d09626cffccd8,22,34),(0x4ac8700e7b7bd6aca8,22,35),(0xe1814af97c0c8383a,22,52),(0xef7fcf4f15a5c48c6,23,58),(0x16b3cee30cb37bad68,24,45),(0x1b8f3738a09f1eab68,24,51),(0x157b52013b6ae361f4,24,55),(0x62b69f5d699d26db9a,24,57),(0x17b00b40e0a22057d8,26,54),(0x54ae1652752e524cc,26,55),(0x49ccb874d260cba40,28,36),(0x36c83ea3b84d5fc12a,28,49),(0x1820225fbb80363ff8,28,52),(0x3132068652958acc8,29,35),(0x42351f574a434c3774,29,36),(0xd000f22a74e7d2894,31,54),(0x28341e4a0a07d52476,31,58),(0x3e9275831377ef50,32,43),(0x8575e7e25951fb5b60,33,35),(0x7290144504c09486,33,43),(0x3258e9e2722df09eba,33,55),(0x4043eb6dc4c5feab2,33,57),(0x342941b54420c75e1c,34,48),(0x5f94b9bd58ba6ad3ac,34,50),(0xf276d6f5fb0ad332e,35,43),(0xcebfbe7583884a1e64,36,56),(0x9b5915bc6f7b6f6,42,58),(0x2eb38d3b660096bed,43,55),(0x8cb7b2072d157039c,43,56),(0x715853d350d93513a,43,58),(0x2092dc19f489c93336,44,54),(0xbf4faf536323e1eae,45,54),(0x1484fa78bb7c500fca,46,53),(0x106c28ccd1f16bf68b,46,56),(0x2f005a7d879a1a3d52,48,58),(0x7911e7164a5eb6bb3e,49,56),(0x1aef00b9a8fa787bea,50,50),(0x5b4e83266214efb4af,50,51),(0x4e53d4fb9b886786f8,50,54),(0x17554dfca7cda5a399,51,51),(0xe54e6df8f10d5f1b,52,56),(0x7340debff1b946e5a8,53,55),(0x1c34cb7db863adbfbe,54,54),(0x42ebecde3525c81e0b,57,57)]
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
theorem conclusion : AffineWireTree.Solves t3600 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3600

namespace W113Vega13.C04.N3602
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3602
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3602.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x2b21d7fd6726da6a9e6c,0x1100102111100,[.raw 2 0x17df55f 27 0xf3a1431142e012b1e240820021708120811020f500c3c17013202]⟩,⟨2,0xa29760380c94ca7dcb78,0x111021000011,[.raw 2 0x357dff5 8 0x12c02013a022404]⟩,⟨2,0x3c70614a27a932169df0,0x1011012000011,[.raw 2 0x1d77ff5 25 0x1300205341931192e012b0c20021f021a0a180a1202113c15]⟩,⟨2,0x29fe7afb1987d994dd74,0x111001000211,[.raw 2 0x357dff5 10 0x138020004013a022404]⟩,⟨2,0x13724dbb4f3cedc61918,0x1100120111100,[.raw 2 0x17df55f 10 0x13a0224020b06013202]⟩,⟨2,0xdfab406074c5e052660,0x100102111100,[.raw 2 0x37df55f 25 0x5341931192e012b0c20021f021a0a180a1202113c15013002]⟩,⟨2,0x5ce00dcc0fc3f9caa8a8,0x110101000210,[.raw 2 0x35ddff7 10 0x138022404013a020004]⟩,⟨2,0xd6800fdcb8fb21e93cc,0x110101000211,[.raw 2 0x35ddff5 10 0x1380224020006013a02]⟩,⟨2,0x2c1726f08ae2a05d1e1c,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x2bf9437f4f0fdf17cdf4,0x100120111100,[.raw 2 0x37df55f 12 0x13a01360131022408013002]⟩,⟨2,0x3a89655c0408c2513624,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13a022404012c02]⟩,⟨2,0x13f49007c01062d59eb8,0x110101001021,[.raw 2 0x35ddf7d 11 0x13702193a012b01291907]⟩,⟨2,0x68eb9c555058e1f34eec,0x1011010200110,[.raw 2 0x1d77fd7 32 0x5393c381435018233032b02ac22061d1e1806162c151c0f0284170131020004]⟩,⟨2,0x3a75401ee7d783f2bb0,0x1011010200111,[.raw 2 0x1d77fd5 27 0x193914381e351430012b6422021d0a180216181528006e17013102]⟩,⟨2,0x1934863faa5e1da08d98,0x1011010201111,[.raw 2 0x1d77f55 25 0x12a0329012703261e210a1f1e1a0192160a1202d413013402]⟩,⟨2,0x4da9ba8274225dfa1cc,0x1110201001011,[.raw 2 0x15fdf75 29 0x137020c0414390f381e3632341932012b0220021d2018021528003717]⟩,⟨2,0x809a0222b64fcbb3fa4,0x100101210000,[.raw 2 0x37dddff 25 0x13402012a0329012703261e210a1f1e1a0192160a1202d413]⟩,⟨2,0x1e18a968618e348422ec,0x100101211000,[.raw 2 0x37ddd7f 27 0x13102193914381e351430012b6422021d0a180216181528006e17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3602.length) := [(0x18d613294fe85ac3cdb0,0,41),(0x3761a92c353960f97c4c,0,42),(0x28bbdcc0613c7185ca1f0,12,13),(0x7a7e1292c0aa41717cb8,12,43),(0xd777c7491774344d7220,12,45),(0x55f6f5d266c84cf9a4d0,13,13),(0x29b399f526ecdf9837d0,13,35),(0x9d5eb37361393fa5f30,13,43),(0x1b1ed7beb788a87a8c40,13,53),(0x67f8ae2f7e86eed1c338,13,55),(0x10b8d1f7cd7328ee8c088,13,58),(0x18b1acdabb961953af4,14,53),(0x1f828a40d31cbc3b6d7dc,14,55),(0x26e4d910334a0811fb78,15,15),(0x173b07ef2ec5df918dc30,15,35),(0x196766bdbe01e41f8008,15,43),(0x1d9ff7bcdf131ed84d570,15,57),(0x3fea332caf1c29cbf4c,15,58),(0x101a309026a21782edc4,16,56),(0x2f80158c9147916aa84,17,43),(0xa4817f60c45a18d37678,18,18),(0x3774a2dba93c533864,18,43),(0x63f9036702c4fa164c14,18,58),(0x64d7b4887083f0c5630,21,43),(0x3925fc7c2a34ad4728ac,21,51),(0x14936eb438a6cccf97a18,22,35),(0x21a00589539403a84c48,22,43),(0x167a3a7809051cd65e1d4,22,51),(0x1cb504f1ddc9c2247138,22,58),(0x26c6a1d064f41549f3f40,23,34),(0x6c68e7f52565eda41020,23,55),(0x7f3db1810aa180153e90,24,24),(0x7744d8544e5ac574d360,24,34),(0xb3afc35727bc0fc9d30,24,43),(0xb29e837c21be3723f38,25,55),(0x12836270f89d8140f6c78,26,34),(0x1cf5b294c3ce6e6d47f0,26,54),(0xab801e16f08a4782a906,26,55),(0x1dfe384afc1909805968,28,51),(0x174d7983cb516a10fb0b0,29,36),(0x1783b23e9fc5d44490ec,29,43),(0x7b4583887f00c8c10d1c,29,48),(0x1ef3956296cc0bfd0bbdc,29,49),(0x10c18e3eefd110cd718fc,29,50),(0x17bbc46b1fd8b7929069c,29,58),(0x5c363b24cb7cefaa1318,31,54),(0xc45ac5ebee30f4232fc8,32,35),(0x32653897722bf27756b98,32,36),(0x1ad3fb0356bec5a3c3d0,32,52),(0x29cb6e50626768aa24ca8,33,34),(0x309f39643ef2e39f2db0,33,35),(0x1d59bc793b52288bf15fc,33,55),(0x25e94c65a55e5e1f3d8,34,38),(0x204e553b76c65efb0960,35,51),(0x5364b20936f81977b814,35,57),(0x1615563adff1362c123dc,36,56),(0x466de00a0f7164c8ce,38,43),(0x253bac78fb58f832ee61,38,55),(0x4783f5a67a29e9ae50,41,43),(0xba5ed57c193f7b40602,42,50),(0xf1204495c6eacd2fb78,43,47),(0x9b74423a201899fb2d0,43,58),(0xb1884a0d9d685d268a5a,46,53),(0x404d21fdb74aefa1c5b94,46,56),(0x163ef78136d8e83784dda,47,51),(0x2fbff55fd07af37c807f0,48,50),(0x29857d6857c5b422ff96e,48,52),(0x303d5ca06fd9e458200ee,49,56),(0x1b845b04f7f39fa4729dc,50,57),(0x3355f85d01489f671d932,52,56),(0x3e6129b87e818bba3800,53,53),(0x4a332ac96b22bb8a6852,54,57),(0x1244103f1314cc9fd8089,55,58),(0x14b9bd323579e8482879c,57,57)]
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
theorem conclusion : AffineWireTree.Solves t3602 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3602

namespace W113Vega13.C04.N3603
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3603
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3603.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x388ef69736478d6c2,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0xe23213e1299021c50,0x11012000011,[.raw 2 0x3d77ff5 25 0x132021431142e012b08200618021708120211020f500c2d15]⟩,⟨2,0x1c576c3aba2fa93362,0x110201000011,[.raw 2 0x35fdff5 24 0x13a02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0xd0b16b0ae17d45b3c,0x1011012000011,[.raw 2 0x1d77ff5 25 0x1300205341931192e012b0c20021f021a0a180a1202113c15]⟩,⟨2,0x506c4e8e7345a0d34,0x110101000021,[.raw 2 0x35ddffd 24 0x13a0219317d2f7d2d062b0126781a0a14320f0a0d02ac13]⟩,⟨2,0x911d4e154747ac238,0x100102111100,[.raw 2 0x37df55f 25 0x5341931192e012b0c20021f021a0a180a1202113c15013002]⟩,⟨2,0x2a6b944849b77c3c,0x1100102110100,[.raw 2 0x17df5df 25 0x5392834012b0820081802120a0e460c1e0028130132020304]⟩,⟨2,0x30b3cb06f1dee7cc8,0x1100102111100,[.raw 2 0x17df55f 25 0x1431142e012b08200618021708120211020f500c2d15013202]⟩,⟨2,0x3744168a017361df6,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a0229032614210a1f1e1a66180a140a12029813013a02]⟩,⟨2,0x37c68c3a89037228,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x13f363c8276ffd3ce,0x1011010200110,[.raw 2 0x1d77fd7 32 0x5393c381435018233032b02ac22061d1e1806162c151c0f0284170131020004]⟩,⟨2,0x98119a64cba29ef5e,0x1011010200111,[.raw 2 0x1d77fd5 27 0x193914381e351430012b6422021d0a180216181528006e17013102]⟩,⟨2,0x42992d54f06bd130e,0x1011010201110,[.raw 2 0x1d77f57 33 0x2932f02932d0b2b01260a200a1a01e6160a140a10640f0a0d04d8170134020004]⟩,⟨2,0x4c54db4aee46306d2,0x100101210000,[.raw 2 0x37dddff 25 0x13402012a0329012703261e210a1f1e1a0192160a1202d413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3603.length) := [(0x3688084fa474997b84,0,15),(0x3bfaeca95ef784026,0,43),(0x179df26865bbec88e0,0,45),(0x30705150861d08df6,3,38),(0xafa7f823c78314922c,10,46),(0x24e0865d656d9f5b94,12,18),(0x1bc7107d7c2bd8dd8,12,39),(0xfa6e7ec4bc912b70e,12,43),(0xe546a76402f5d4f64,13,13),(0x31138e03aa9fc3bda4,13,34),(0x2fea813109460d2e76,13,48),(0x4a6275711a878df6,13,50),(0x13cbcd8962a2ba1662,13,53),(0x1608f6b83c036f08bc,13,55),(0x1b7ab100366358ae7c,14,34),(0xa20e1400243e92cc6,14,55),(0x2451b808d49d90a30,15,22),(0x151bd76ea2f081b61c,15,24),(0xe2a2774ff02089b38,15,32),(0x1340a7c35be52f49c,15,33),(0x187f7e6f940124fda4,15,57),(0xe7633d680a11b750c,18,18),(0x9950f53d99f0efb2,18,43),(0x14fbcdccd616a19ea,18,49),(0xaf7b1b8dbad522394,20,54),(0x1d838ee9d69b9e490,21,58),(0x3bae0c849651c430a8,22,35),(0xdf002b10ba4c87600,22,49),(0xdca136f6472fa3dbe,22,52),(0x92fe53519c1b21e9c,23,58),(0x1262faab262a2519f6,24,45),(0x2cb538e4e4ae47e05e,24,51),(0x7fb0a33e360e239f0,24,54),(0x4be29eb41fbc582c0,24,56),(0xac10d22038e78b5fe,25,58),(0x5555515b5b99e6be4,26,35),(0xc87c2408ddce0cd3c,26,51),(0xf3464d911e5b9e7d6,26,54),(0xfd7a2e78c975f7d10,28,49),(0x12a3b4d95b51dab7cc,28,52),(0x75868f36946ac3d4,29,43),(0x7bdd97e49dce7d40a,29,46),(0x230a4beb194aa6e6a0,29,49),(0x3db147f734472868c,29,54),(0xb6424a2c2fe2de27a,31,54),(0xd03ec8585d16652d6,31,58),(0x524092d02c9ed2fff8,33,35),(0xc897ca629c311108,33,43),(0x29f4634d7fbffeed28,33,55),(0x164604ff622981f60,34,43),(0x13953e25ebf136da50,34,48),(0x30abb437b0910f28aa,34,50),(0x912887d1d2b776df2,35,43),(0x6a47ea4715e36ddd96,35,57),(0x112af6cfea5adf96588,36,56),(0xa4391e46a51ab826,42,58),(0x1d2fb08e2b55a71aa,43,53),(0x3296c53eea747f228,43,55),(0x97703595c615778b8,43,56),(0x8f71d0b792ef077a4,43,57),(0x37f2e27438b41ef1f,43,58),(0xcaa10dd39c2c70e7a,45,53),(0x191b1c9f11d08abf1b,46,56),(0xe984ae107039ce65e,46,58),(0x2a4ac06b8d336851ad,48,58),(0xa03470504b63936a04,49,56),(0xd80cdbad2888750c0,50,50),(0x35c322e5c118eb94a4,50,51),(0x4da2e83908133d5680,50,54),(0x429096c1857aadefa0,50,57),(0x2b6ddfe20fa972811b,50,58),(0xd84cdadb3d882f04d,51,57),(0x24da34e18c61510407,53,53),(0x514b45500704076303,53,55),(0x7a53be5b6519c6e92,54,54),(0x60f37e5adf6698a224,55,57),(0x4a5ba36ca9c5e96acc,57,57),(0x5c4c768dd5a5cdd36d,57,58)]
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
theorem conclusion : AffineWireTree.Solves t3603 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3603

namespace W113Vega13.C04.N3604
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3604
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3604.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x81c077adf424bf61b8,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13502013102]⟩,⟨2,0x14d8054e7fd6c989cf64,0x1011010200111,[.raw 2 0x1d77fd5 27 0x5381e351430012b6422021d0a1802161815320a28006e17013102]⟩,⟨2,0x3eeaa5a4f1813f557e9c,0x111021000011,[.raw 2 0x357dff5 11 0x12c021938012b01261907]⟩,⟨2,0x5f7adf4697fda563610,0x112010000111,[.raw 2 0x35f7fd5 6 0x13602012f02]⟩,⟨2,0x31476d88a1824087f00,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x8836f6c23cf8a30b094,0x1211010001111,[.raw 2 0x1d77f55 8 0x135020304013402]⟩,⟨2,0xa76c5223a563c07b07c,0x1011010201110,[.raw 2 0x1d77f57 33 0x2932f02932d0b2b01260a200a1a01e6160a140a10640f0a0d04d8170134020004]⟩,⟨2,0x9c404184988c12a69d0,0x1011010201111,[.raw 2 0x1d77f55 25 0x12a0329012703261e210a1f1e1a0192160a1202d413013402]⟩,⟨2,0x744c6911c051de50dd0,0x1000120111100,[.raw 2 0x1fdf55f 11 0x1938012b01261907012c02]⟩,⟨2,0xe7b293b7bc196f0d400,0x100102111100,[.raw 2 0x37df55f 25 0x5341931192e012b0c20021f021a0a180a1202113c15013002]⟩,⟨2,0x1423343625bae2f18470,0x1100102111100,[.raw 2 0x17df55f 25 0x143805330f31012b082004120611020f080e140c2315013202]⟩,⟨2,0xfbb88255cb135be4b1c,0x11010200110,[.raw 2 0x3d77fd7 17 0x1932012b0126322219090131020c020006]⟩,⟨2,0x5485f84d9d772089c9c,0x100102111000,[.raw 2 0x37df57f 21 0x131023730012b02210a200c1802150c0e32003c11]⟩,⟨2,0x42330ce8c45400ea730,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x16de493fa7971005628,0x110101001021,[.raw 2 0x35ddf7d 21 0x137020d2b0729012602ac230a1a78183c0d02c50f]⟩,⟨2,0x201407dbdf99dc7d024,0x110201001011,[.raw 2 0x35fdf75 27 0x137020538193532341430012b021d20180215020e320a28003717]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3604.length) := [(0x339723d341abe2a3af48,0,16),(0x858e8d28e8777377f18,0,39),(0x121dc7ee17a4777527a4,0,41),(0x672689ee98ba8a55be8,10,15),(0x37ce23f0eca512837818,10,16),(0xcfb19ce216d35d825a8,10,41),(0x1c8ef7872f74abcaf70,13,13),(0x73387ed968ee8d95180,13,22),(0x20a5bd6fdb2ad6a1bfb0,13,51),(0x5bc3d567c0df04b48d44,13,53),(0xf2e3f8b822f414b599c,14,55),(0x1f3b33a0c807bcc3eeb0,15,22),(0x1b036bafddbb01fac520,15,32),(0x2b893501e349f46d4ae0,15,33),(0x3f68543e6045220f8a,15,43),(0x3bb36d57523e24457870,15,56),(0x4c963aaf52a979c6d04,16,43),(0x4d6bcb867d4e5f82918,17,43),(0x58721693bb493e470da8,18,18),(0x1a63a0a201dbab095b70,18,24),(0x42d352bade82e9293c4,18,43),(0x51e95f8f34e6013f76f4,18,45),(0x12579897df710b379600,18,52),(0x221bce0f90bba96e74c0,18,54),(0x24f171b09869e17fca2,20,43),(0x8e51affe870e4c746d8,22,22),(0x1b1931251e1fbedf558,22,29),(0xc2c1c09a2692ea868d6,22,43),(0x70d175a747b30ffeb14,22,50),(0x3e6d2b1b1bb1687aa18,22,51),(0x13a42a49c6ea0c9421868,22,56),(0x382bf18aee891ee27900,24,24),(0x532e0bdbfef96a2fcb48,24,34),(0x23df28443b63bd3f28,24,39),(0xc2016a64efbc3cb112c,24,45),(0x608d27de91dd21359cb8,24,51),(0x768c11af8c144cfad4ac,24,52),(0x96ef928f7452bb695ad4,24,56),(0x9e0060c98a445bd57a8,25,29),(0x127432f34c74ffaf04c0,25,51),(0x73387ed968ee8d95180,26,29),(0x1ed7cf2e360df6bd40a,26,43),(0x473ab677556c7300a0d4,26,51),(0x594078dd32d48ba89a,28,43),(0x4f2b8ba0c5b8cd75a24,28,45),(0x31f905e60f0c01a72e9c,28,50),(0xe3329342decd62dbc10,29,43),(0x480ca7a63b160074a678,29,45),(0x15dfe868c61db58fbc88,29,49),(0xa2c053314bb4f1d87424,29,50),(0x1600eee8b8a5b42f62f4,29,55),(0x1096a538df3fc8bcc9f94,29,56),(0x249426083bf68346f2c0,31,53),(0xf000eb1e1b19cb484b8,31,54),(0x9b28944cc1b6eede8d0,32,32),(0x5cce1b508edc7ddb68,32,34),(0x1b15d43770ff7551e858,32,35),(0x94319d13731bf1b5878,32,56),(0x8ecad5a3ed475af6d30,33,34),(0x3070a3276cd46216a0,33,43),(0xe4aedc7c8be6a035d90,33,55),(0x228951f6a723fcc470f0,33,56),(0x1796231597553c09b2bc,34,38),(0x23abf7e072d6632589c,35,38),(0x835cfe59bad749e475,38,43),(0x98167be954b39cdbdf4,38,51),(0x13612e896b4be53622a2,38,55),(0x7e8acf10632d639e2a0,39,50),(0x30756a71d5429c243c0,39,54),(0x3e1eb3780bf6eb24fa,42,43),(0x35590ba935043fe02ac,42,50),(0x44b66be07ee5d0ff38,42,55),(0x92be3c2f3862914225,43,53),(0xd3dfd736ee42b9fa904,45,54),(0x394de89d5638981ec84e,49,53),(0x1c757f0ee799aa0017e8,50,50)]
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
theorem conclusion : AffineWireTree.Solves t3604 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3604

namespace W113Vega13.C04.N3607
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3607
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3607.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x130964450215c5a8,0x111021000011,[.raw 2 0x357dff5 8 0x12c020138022404]⟩,⟨2,0x2baf8288d604210,0x11011000021,[.raw 2 0x3d75ffd 31 0x132020f3705361431032b1e241e22041d041a06180e1206100c0f080d371b]⟩,⟨2,0x26bda57c78ea3c0,0x1100120111100,[.raw 2 0x17df55f 10 0x1380224020b06013202]⟩,⟨2,0xe4820fde785d20,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138022404012c02]⟩,⟨2,0xa4c21649690cf0,0x1011010200110,[.raw 2 0x1d77fd7 33 0x7d35039033102b0b26089a220a1d32180a166e150a0f01c80a06a0170131020004]⟩,⟨2,0xbbd53183638198,0x1211010001111,[.raw 2 0x1d77f55 8 0x135020304013402]⟩,⟨2,0xe96a93ac29e778,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3607.length) := [(0x35f64785b2314d8,0,13),(0x201f4f8224f13e68,0,15),(0x19f3da9f5b338c8,0,20),(0x37807d28bbd3a6e4,0,22),(0x165f5204c9754eb0,0,24),(0x191085fbdb6af7f8,0,26),(0x162683ea8c26c708,0,27),(0x525dcd73e8f9cd4,0,29),(0x5b3bce804a5fe08,0,38),(0x23be8708a227f92,0,41),(0x2b5fa8645bc7a4a,0,53),(0x33f8189442504270,3,10),(0x114c5acb22393e24,3,29),(0x2d6aa780af6300,10,13),(0x60ed5e6aa9c9660,10,26),(0x16803ec1b6a97e30,10,36),(0x450634dae0c2e378,10,46),(0x8508ad32f69ea3a4,10,54),(0x477c318076fc260,13,15),(0xbdb84e70943edcc,13,55),(0x7610616308af750,14,52),(0x1b1cb4832e20a74,15,15),(0x44553f5a4daefaa8,15,34),(0x56c2e3708dd6c4,15,43),(0xcb7e0a8ae148c18,15,54),(0x232f5273bbee1a,17,43),(0x1c02183c87c4ce90,17,50),(0x1536648f3322762c,17,55),(0xdf1c55298007634,18,18),(0x1f28bbb2f1bf020,18,24),(0xe292e31bfc0a3e,18,43),(0xf3cf48ac82a23ec,18,50),(0x6ffc1362313d28,19,43),(0x2d711ecf99e2272,19,50),(0x774145d21b1293a,19,55),(0x11faca9b9f22e4,22,43),(0xde57f1e3e74b228,23,34),(0x4ab74a38f5b2d84,23,50),(0xd7252d21975df38,24,24),(0x15807b9bd6568f78,24,34),(0x7dd254e5cf90150,24,36),(0xe46dd2d2d7d488,24,43),(0x10f482bf267e5528,24,54),(0x10c5dcd4ddcdbb52,25,50),(0xeb8b3b08a4622a,25,55),(0x7eb7575d5a17760,26,29),(0x16ea57e67daf4080,26,34),(0x13fc10364d9df00,26,43),(0x1c6f07ecd0ec2c0,26,55),(0xb2c82b89d2a1d94,27,50),(0x15be671ff15a860,27,52),(0x1337344f35a8ea0,28,36),(0xd2520014733f14,28,43),(0xbb036052981da38,28,49),(0x2ff1c2f13c7af8c,28,50),(0x25012a47d817b040,28,52),(0x3260f8f069984a8c,29,36),(0x9c49a22a6544a6c,29,46),(0x1fd54855c60349a,29,48),(0xd7c227f635de696,29,54),(0xe3be52b12ce6852,29,56),(0x711d8b969f6cd9a,30,55),(0x1adfb32660d37e88,31,34),(0x1368da99773e6bd0,32,36),(0x200bd41cb0b4b0,32,43),(0x88470223ff5c360,32,46),(0x624a271943cd4d0,32,55),(0x15a577f2cb501900,33,36),(0xbb036052981da38,33,53),(0x5c541198b9ebeb14,34,48),(0x58c86daa28b27de6,34,54),(0xb7f527aafbe3d,38,43),(0xc1e0a6400c892,39,43),(0xc855db1382b60f,39,50),(0x1bac1c6e3a7535,41,55),(0x1215aa60103776,42,43),(0x35c0d72de219eaa,43,52),(0x3ed6cfad6b2d6713,46,55),(0x425fdede55f5f226,52,52),(0x65ca05db058f0fb4,52,53),(0x925612b2f624555,52,55),(0x145fe8150105af8d,54,54),(0x1c8ad26498b7ee6a,54,56)]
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
theorem conclusion : AffineWireTree.Solves t3607 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3607

namespace W113Vega13.C04.N3608
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3608
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3608.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1007cf6c57d3d7d0ba0,0x11012000011,[.raw 2 0x3d77ff5 25 0x132022d36282e022b0220021f021914121211140f020e5f15]⟩,⟨2,0x5fed1062dc59deaf990,0x1011012000011,[.raw 2 0x1d77ff5 25 0x1300205341931192e012b0c20021f021a0a180a1202113c15]⟩,⟨2,0x94c910945035c5838f8,0x110201000011,[.raw 2 0x35fdff5 24 0x13802012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x52647b2e980568bfa48,0x11011000021,[.raw 2 0x3d75ffd 32 0x132025a382d37233650310c2b5a220a1d1c1a2418381218103c0f200d01dc1b]⟩,⟨2,0x1d74991e6f0e17f40f0,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x18ebf49ea1cfbe246e0,0x1100100111120,[.raw 2 0x17df55f 32 0x5a382d37233650310c2b5a220a1d1c1a2418381218103c0f200d01dc1b013202]⟩,⟨2,0x3a8cf1ce4472bd1a08,0x1100102111100,[.raw 2 0x17df55f 25 0x2d36282e022b0220021f021914121211140f020e5f15013202]⟩,⟨2,0x1bc07d06473151ffce8,0x110101000021,[.raw 2 0x35ddffd 24 0x1380219317d2f7d2d062b0126781a0a14320f0a0d02ac13]⟩,⟨2,0x233abe92d71efd940c8,0x100101211000,[.raw 2 0x37ddd7f 27 0x1310219351930012b6422021d0a1802161615020f280a32006917]⟩,⟨2,0x1085853c7c7cebe538,0x100102111100,[.raw 2 0x37df55f 25 0x5341931192e012b0c20021f021a0a180a1202113c15013002]⟩,⟨2,0xd5a56f7c9192a60370,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a0229032614210a1f1e1a66180a140a12029813013802]⟩,⟨2,0x31a3ad8378475198398,0x1001010111120,[.raw 2 0x1f7755f 24 0x19317d2f7d2d062b0126781a0a14320f0a0d02ac13013802]⟩,⟨2,0xca6eb8df47fa728968,0x1011010200111,[.raw 2 0x1d77fd5 27 0x19351930012b6422021d0a1802161615020f280a32006917013102]⟩,⟨2,0x165e776cbd1b9f8b850,0x1011010200110,[.raw 2 0x1d77fd7 33 0x7d35039033102b0b26089a220a1d32180a166e150a0f01c80a06a0170131020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3608.length) := [(0x8da19c64bf16aeb5e00,0,21),(0x679154f22884e140000,0,25),(0x11f34ac533dffc047de0,0,32),(0xe980e13bb9453ec89f0,0,33),(0x58b5e99c5ad7df90320,3,32),(0x18e398b248df979da330,10,15),(0xbea16892601c6be630,10,26),(0x2ad7ba0cee9d5306d710,10,36),(0x4a829319b42d7031c330,10,46),(0x4ef4bb22a9a59227b250,10,54),(0x8221e7bb89a1cf28338,12,54),(0x53af0d4dd877925dda0,13,13),(0x208e4667de463e4767a0,13,34),(0x6a062bf8e108fa0ce0,13,43),(0x38ca4789081ac4fc750,13,50),(0x4164575e4c0e05945d8,13,54),(0xe3994983dcd649c90d0,13,55),(0x810b7e12faa76c01c,14,43),(0x695b2e36eaef788c678,14,52),(0x7c26b79c514c6abc2d8,14,56),(0x4341c343684ae46400,15,15),(0x44f07186e5d53509060,15,22),(0x4204dbbad2000925d60,15,33),(0x947428eaf8003d604d0,15,34),(0x3875592317856c88080,15,50),(0x15f40a7c3aba35568c80,18,52),(0x20abdf257cd473f7018,18,53),(0x154876536a1abb1321a0,18,55),(0x205c0440eccfa76b30,19,43),(0x132d4a174635ef1d76,21,43),(0x13708d386a90d292470,21,54),(0x4458d5b7b04beec570,21,56),(0x1848f85af6837a8995b0,22,35),(0x2e3514eeb7ddcb3ee28,22,54),(0x3490ec02b35d7078b38,23,53),(0x621a66cffb5d307bd68,23,55),(0x8b91e1e191e4fc04d40,24,24),(0x814101c28a396ff5aa0,24,45),(0x1ac35134effd91a0298,24,51),(0x233be32cbe199d20ffb0,24,52),(0x8eece72227f24427400,24,53),(0x132567f268098de128a0,24,55),(0x38c315ab9f6bb5a0d20,25,34),(0x3cdf0da95a7d41b73a,25,43),(0x95655affec13e375330,26,34),(0xb51b96d58eddd8b97f8,26,55),(0x7b4e010e09c6b7b4cc0,28,52),(0xbfc8395763800d45830,29,35),(0x2cb640ffb03531eada0,29,46),(0xa34404a8b0a89b4a2c0,29,49),(0x465f29211ac1a6db5e8,29,56),(0xd2e514d41973a019720,31,34),(0xca4c0d7cf7c665a54a0,31,53),(0x9f0c6d214e7bbb32950,31,55),(0x1272815b70876f026fa,32,43),(0x1e3b2cd077d41981d5b0,32,49),(0xc39cfe8c31656f35d8,32,54),(0x5e4e285f5aa992b2a00,33,34),(0x41600a3b769f0610650,33,55),(0x81746a7d7361287c30,34,41),(0x79ec492ef89ea780698,35,40),(0x90be8bf4dec5fef2e4,35,43),(0x9c4f273479451715a0,39,53),(0x469191393b8646f0f,42,43),(0x6a300f1b7f7a72ec0,42,56),(0x7287822cbdfe12268,43,43),(0x1071c2cb70dcfbb79ef,43,52),(0x7fbe3ec103f4489f0,43,54),(0x26ce9a23511a0acf0bc,43,55),(0x1017a4a55d54c053410,43,56),(0xc799420d962db17870,45,50),(0x267f9286725dc826e74,46,56),(0x7d6eb9194488308cef4,49,53),(0x1cc84ec84d8098e3a9c4,50,56),(0x42ebbce268dd84de4c0,52,53),(0x15fa5ec302508ee52668,52,55),(0x5313437bed562f2db98,54,54),(0x1b1ff4f19a105b4e8c58,56,56)]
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
theorem conclusion : AffineWireTree.Solves t3608 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3608

namespace W113Vega13.C04.N3612
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3612
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3612.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x8f114aa583fd2677ba3ec,0x1000120111100,[.raw 2 0x1fdf55f 21 0xa3a053705360221021a0218020f020d1411012c02]⟩,⟨2,0x32ab9f46e43abaaa45018,0x11012000011,[.raw 2 0x3d77ff5 25 0x132022d36282e022b0220021f021914121211140f020e5f15]⟩,⟨2,0xc2384f0559da9fd8bf94,0x11021000011,[.raw 2 0x3d7dff5 29 0x13202373a143828371431012b0621021f081a1212120f100d460b6419]⟩,⟨2,0x48f973b6d6f51b4552500,0x111021000011,[.raw 2 0x357dff5 21 0x12c020a3a053705360221021a0218020f020d1411]⟩,⟨2,0x22e2e47ff7dbfbe54a000,0x1000120111101,[.raw 2 0x1fdf55d 23 0xf3a05390a3705360221041a020f020d28001913012d02]⟩,⟨2,0x3180fe85efa7883c66a84,0x1001010200111,[.raw 2 0x1f77fd5 33 0x193a1437233519320f30022b1e231e2204190218021612120a003c1b0131020a04]⟩,⟨2,0x4c7720ea28b7ff2f064e0,0x1001010201110,[.raw 2 0x1f77f57 35 0x323a0f3814360533462d032b14231422101a0a18121614120a03731b0134020a020006]⟩,⟨2,0xca800fb965c089ba8ee9e,0x1001010201111,[.raw 2 0x1f77f55 31 0x3a93a03a92c112b012a01270a1f01c81a01b41601b412079d130134020a04]⟩,⟨2,0x544ce88bb5dda26c63b2a,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13502013102]⟩,⟨2,0x2b5d789f6c70a0e72ead0,0x1011012000111,[.raw 2 0x1d77fd5 21 0x3730012b02210a200c1802150c0e32003c11013102]⟩,⟨2,0x6545f6684adc7c5bf10dc,0x1011012000110,[.raw 2 0x1d77fd7 13 0x1930012b012619070131020004]⟩,⟨2,0x4ee39aff4e654c4b8e6ee,0x100102110100,[.raw 2 0x37df5df 25 0x37373234052e022b1620021314120211140e6e130130020304]⟩,⟨2,0x9ba1ff5a709e82cddb71c,0x100102111101,[.raw 2 0x37df55d 25 0x5371431192e012b0c20021f021a08180e125a003715013302]⟩,⟨2,0x191190e34b28a7b4bf096e,0x1000210101100,[.raw 2 0x1ff775f 24 0x13a020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x11af5b1474763958390920,0x111201010011,[.raw 2 0x357ddf5 24 0x329012702261e21661d0a1b141a0a160a12029813013a02]⟩,⟨2,0x3572d98009dfdd499be12,0x100102110101,[.raw 2 0x37df5dd 26 0x37372d34052e022b162002131612140e01c80069130133020304]⟩,⟨2,0x358be7d3e45ef578fb1de,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x2f9b370d79abb3a6f515c,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13a02482b25290dd62314200a1e05da1c141a0a160a130a0e02f20d0ea117]⟩,⟨2,0xb5a52bb280382685954a,0x100101210000,[.raw 2 0x37dddff 25 0x13402012a0329012703261e210a1f1e1a0192160a1202d413]⟩,⟨2,0x5a80174afad7e02757d0c,0x100101210001,[.raw 2 0x37dddfd 21 0x134020004053805330a230220021a02160414140f]⟩,⟨2,0x4a510a06ea52110ef62e,0x11021001011,[.raw 2 0x3d7df75 27 0x1320203042d3a37372d352d34022b16120210140f020e140d6415]⟩,⟨2,0x117e0080caf8f762b5a12,0x121110001,[.raw 2 0x3fdd5fd 31 0x53a19370a360f3419320a31052e0a2402190417020f020d46002d1b013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3612.length) := [(0x164dfcb9b16c50dce85890,0,16),(0x8a9a58162069b36e81288,13,14),(0x114d572b694f1575be4884,13,18),(0x28a8f9559eb65ab013c5ba,13,53),(0x9d0c7b8c4f43b6ac95252,13,56),(0xc241a90c36e68ab7bfd56,14,45),(0xe9176317af2b16af31260,15,32),(0x40cd1ed98d06aa1699c820,15,58),(0x1c8082b4d24f9cef73848,16,22),(0x268e110e87fd3abfd0c7a,16,43),(0x5414ac5ab9878a8bdfe8c,16,57),(0x19db111aa1023d6029b6,17,43),(0xba5aec37f7feadbe8f704,18,18),(0xa49344b5bcc364cf5f21c,18,24),(0x16047b9ee526c27e27c50,18,25),(0x985d3fb4588cd6624c7b8,18,29),(0x3bb1fed8e0649fe28d8c4,18,43),(0x3b603163ffd0d20c3068a,18,51),(0x11c33c8df55ed58911ccd4,20,34),(0xb8ae08389538e745ea2c,22,22),(0xd0dac10fb8442d3d227f2,22,54),(0x65f61066bc8ae1815556e,22,58),(0xb8dad3e8a355ef0603108,24,25),(0x2c5b13bd334b74eef2c8,24,26),(0x15a887f3b7edf9a34f86f8,24,29),(0x564073e9c69e2657f72cc8,24,34),(0x2b3fae7288ad2242673ec,24,43),(0x1c744b3360471d1463035c,24,45),(0x126a1aae15ee2e81e4aee6,24,51),(0x1968f5841323fefc65a580,24,54),(0x370b350d3ce0e63b636c8,25,50),(0xe0c33c004aaadef0874c4,26,26),(0xff5e2acf4dad22d2ea57c,26,58),(0x210fbf731065b3ab643ad8,28,29),(0x2990c3c0a2316351a87b60,28,34),(0x1f8b750574f8c4c7a5c67e,28,49),(0x3c39869df6202d9c7e8bb2,28,52),(0x12a4a246471826015fa340,29,40),(0x4c66a0dc03bb728819cbe,29,43),(0x2c3856c7a10d181726be06,29,50),(0x752035691565cb320e7c,31,43),(0x7b248a41a8abd514648ee,31,53),(0x4d06854176823aec08590,32,32),(0x80660e98b8ffd19f88fd8,32,33),(0xcfaa02f8796b7987a9fa,32,43),(0xca007b75f3881516f3792,32,46),(0x52d68fa8e664e56b2c0d0,33,34),(0x22557ff751ec99ec6a8cf0,33,35),(0x1c51bbf309ca6497bd0a,33,43),(0x1859a5e0cd7d65a358e2aa,33,56),(0xfa8a642afd78b8250eafc,33,58),(0x3b7e45f8173aadce02ad8,34,38),(0x2fd70fd690862fee4eabc,35,41),(0x3d4ec8a37c32cee7ae616,35,42),(0x25dc2069882b8dc1eb44,38,49),(0x39d684f8d4c35771a6042,38,52),(0x28b5433403c43d6b53285,38,54),(0x1e93ef1df89a5c935298,38,56),(0xe33fc5534ece993e4e9ae,38,58),(0x21106378c3b355c634ca,39,43),(0x36f32671b706dd8869bd2,39,50),(0x3a28384425c8e76a6101,42,43),(0x284bc1e49d682db68f8d,43,43),(0x755d0aa965b3db0042baa,43,52),(0x1b7b8912b722d7d6924fe,43,58),(0x1de382a6a5adf02f7d706,45,50),(0x636283cd35454b457d30d5,49,57),(0x6c1a51ca57db6ba2239a4,50,50),(0x4ca417687322f9422bc7c,51,51),(0x6a17e6079b3a5a0e1c6c6,56,56)]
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
theorem conclusion : AffineWireTree.Solves t3612 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3612

namespace W113Vega13.C04.N3613
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3613
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3613.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3079c,0x111021000011,[.raw 2 0x357dff5 12 0x12c02013801370136020008]⟩,⟨2,0x198fd,0x1100102111100,[.raw 2 0x17df55f 25 0x2d36282e022b0220021f021914121211140f020e5f15013202]⟩,⟨2,3459,0x1100102110100,[.raw 2 0x17df5df 30 0x539283705362d34022b0e2002151212040f120e018c0c55170132020304]⟩,⟨2,0x19034,0x1100120111100,[.raw 2 0x17df55f 14 0x13801370131020c02000a013202]⟩,⟨2,96198,0x111001020011,[.raw 2 0x357dff5 12 0x13a02013801370136020008]⟩,⟨2,90426,0x1011010200110,[.raw 2 0x1d77fd7 33 0x7d35039033102b0b26089a220a1d32180a166e150a0f01c80a06a0170131020004]⟩,⟨2,50251,0x1011010200111,[.raw 2 0x1d77fd5 19 0x53705350a22021d041604150a0c140f013102]⟩,⟨2,0x24e4d,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,80934,0x1000110121100,[.raw 2 0x1fd775f 12 0x13801370136020008013a02]⟩,⟨2,45925,0x111021001011,[.raw 2 0x357df75 10 0x12c0203040137020c04]⟩,⟨2,64175,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,11805,0x1100100111120,[.raw 2 0x17df55f 29 0x53805360531012b0a240a22021d021a06120210040f020d1419013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3613.length) := [(4413,0,0),(8700,0,1),(8683,0,2),(8778,0,3),(8744,0,4),(8746,0,5),(8715,0,6),(8837,0,7),(8725,0,8),(8764,0,9),(8823,0,10),(8752,0,11),(8785,0,12),(0x590b5,0,18),(0x5bb75,0,20),(0xbfa42,0,24),(0x37ef0,0,26),(0x183935,0,29),(0x548d0,0,31),(0x22929c,0,53),(0xa1030,0,56),(0x1c0e67,0,57),(4017,1,1),(8980,1,2),(8836,1,3),(8798,1,4),(8588,1,5),(8700,1,6),(9516,1,7),(9213,1,8),(8419,1,9),(8951,1,10),(8088,1,11),(9181,1,12),(4116,2,2),(8802,2,3),(8894,2,4),(9100,2,5),(9274,2,6),(7618,2,7),(8419,2,8),(9477,2,9),(8293,2,10),(9520,2,11),(8473,2,12),(4379,3,3),(8755,3,4),(8757,3,5),(8693,3,6),(8778,3,7),(8733,3,8),(8727,3,9),(8759,3,10),(8731,3,11),(8759,3,12),(0xf3234,3,15),(48179,3,22),(0x9062c,3,24),(0x11aade,3,36),(0xd91f4,3,48),(0x37557c,3,53),(0x242253,3,54),(0x99728,3,57),(4427,4,4),(8734,4,5),(8689,4,6),(8948,4,7),(8493,4,8),(7916,4,9),(9501,4,10),(8608,4,11),(9061,4,12),(0x4c0c83,4,34),(4065,5,5),(8103,5,6),(9871,5,7),(9743,5,8),(8545,5,9),(8773,5,10),(8316,5,11),(8507,5,12),(4008,6,6),(9861,6,7),(9703,6,8),(8479,6,9),(8703,6,10),(8241,6,11),(8496,6,12),(3108,7,7),(7011,7,8),(9791,7,9),(8345,7,10),(10432,7,11),(8437,7,12),(3698,8,8),(9236,8,9),(8258,8,10),(9319,8,11),(8759,8,12),(3716,9,9),(10058,9,10),(8114,9,11),(9444,9,12),(3793,10,10),(8955,10,11),(8484,10,12),(3327,11,11),(10155,11,12),(0x246d0e,11,57),(3792,12,12),(0x1dbf1,12,57),(11710,13,43),(0x54c06,15,34),(11564,16,43),(12164,17,43),(0xc3b25,18,35),(0xdc92d,18,54),(0x1d93a,18,55),(9923,19,43),(0x394c0,20,34),(2309,20,43),(0x3302f,21,34),(0x3eda0,22,34),(0x8b597,22,36),(8754,22,43),(0x1968a,22,54),(0x63319,23,34),(7228,23,43),(0x45c3f,23,50),(0xd04b2,24,34),(5023,24,50),(0xf03b3,24,54),(39,25,57),(0x247e6,26,34),(19364,28,43),(0x867e2,28,48),(0x35c9b,28,54),(8880,30,43),(0xfab5a,32,36),(574,32,43),(23056,34,38),(0xf0416,34,40),(0x1cc956,34,54),(0x3a1ab,34,57),(0x88962,35,36),(0x751a9,35,57),(0x1ba433,36,55),(0x1a5818,36,58),(1649,39,43),(13665,42,50),(32896,43,54),(24067,43,57),(0x37ee3,47,50),(90684,48,57),(0x321d50,49,57),(5217,50,50),(0xb6f74,50,51),(0x115dea,50,54),(0x16a802,51,58),(0x3c848,53,58),(0x98b98,54,56),(0x5926d,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(257,![0,0,1,0,5,-21,-21,25,39,-22,20,18,-40]),(1449,![0,19,-19,0,11,4,4,-31,-10,15,-7,40,-27]),(908,![0,6,-7,0,21,-18,-18,14,21,37,-40,-19,1]),(2976,![0,15,-9,0,12,-2,-2,-14,-15,4,9,-13,40]),(232,![0,18,-13,0,30,-12,-12,0,-10,-35,40,10,7]),(47,![0,10,-14,0,-2,20,20,-40,-20,2,-1,24,-18]),(1541,![0,7,-3,0,0,-4,-4,5,3,-38,40,-2,15]),(5069,![0,4,-10,0,0,7,7,-14,10,-15,3,18,-40])]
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
theorem conclusion : AffineWireTree.Solves t3613 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3613

namespace W113Vega13.C04.N3614
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3614
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3614.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1691a3e44fda9d95c,0x111021000011,[.raw 2 0x357dff5 12 0x12c02013801370136020008]⟩,⟨2,0x5b67c76a9939dec8,0x11021000011,[.raw 2 0x3d7dff5 14 0x13202013801370131020c02000a]⟩,⟨2,0x7cd078e953427884,0x1011010200110,[.raw 2 0x1d77fd7 33 0x7d35039033102b0b26089a220a1d32180a166e150a0f01c80a06a0170131020004]⟩,⟨2,0x1fbe3c46150dd88c,0x1011010201110,[.raw 2 0x1d77f57 21 0x53805330a230220021a02160414140f0134020004]⟩,⟨2,0x98f8c6d4156445ec,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13801370136020008012c02]⟩,⟨2,0x3d93da62a10f7bc8,0x1100102111100,[.raw 2 0x17df55f 25 0x2d36282e022b0220021f021914121211140f020e5f15013202]⟩,⟨2,0x1002e10405a9eeeb0,0x1100120111100,[.raw 2 0x17df55f 14 0x13801370131020c02000a013202]⟩,⟨2,0x5a78d8651c21ab6c,0x1211010001111,[.raw 2 0x1d77f55 8 0x138020004013402]⟩,⟨2,0x18746f23ed2f652d4,0x1001010200110,[.raw 2 0x1f77fd7 34 0x5f393c355533032b012a1e23462204191e1804161e12081101b4190131020a020006]⟩,⟨2,0x373dfa52f8a45560,0x1001010201110,[.raw 2 0x1f77f57 34 0x196390196384b334b31062b01270a1a1e181e173c163c1202c5170134020a020006]⟩,⟨2,0x51fe5e51cc8c8fe0,0x1001010200111,[.raw 2 0x1f77fd5 33 0x1fa3901fa3702933501e1300b2b012a0a190a176e1601c81204a6150131020a04]⟩,⟨2,0x42190042ccc50294,0x111101010020,[.raw 2 0x355ddff 30 0x19317d2f7d2d062b0126781d0a14320f0a0d02ac13013901380136040008]⟩,⟨2,0x446046bc660ecca4,0x111101010021,[.raw 2 0x355ddfd 28 0x329012702261e21661d0a1b141a0a160a120298130139020c020306]⟩,⟨2,0x10f76c612b8bf4e58,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3614.length) := [(0x202bb9eb5d147aaa0,0,15),(0x7a6f7049a26be1d28,0,22),(0x1459c9fcd62a957ad8,0,24),(0x8c16bba3224253640,0,29),(0xae574a99d5e70a4a4,0,55),(0x1bedfa3cf2b28a648,3,22),(0xfead2a1f05b7b6c58,3,24),(0xa2dacb98082ae86c0,3,29),(0x546e6aac5835a4,3,41),(0x9994894f72c86eb44,10,10),(0x316ce89132be94788,10,36),(0x6d4e172107efbe60,11,43),(0x7a119e327b69d8748,12,26),(0x2014cb51d6ddccf0,12,43),(0xfa3194b6c604ad70,13,18),(0x125b6295f258ad9a0,13,24),(0x1a710612d27740380,13,29),(0x1e9ee008b38751c58,13,34),(0x4dab5286effe98394,13,54),(0x1a9ad0483ce7fef00,13,56),(0x2d6550fcb4bf45714,14,50),(0xa43bc0c716ad7e70,15,22),(0xe841abef57532a38,15,53),(0x1450deded597dbdc,16,43),(0x23deaf679d99b3e7c,18,18),(0x454fcdeb5cadf0a8,18,43),(0x6b4b7cc943ce0fde8,18,50),(0x495b3ac6d78183a0,18,54),(0x1b29cc3b7f2ae1c80,18,57),(0x11ba32c0e06fa154,22,22),(0x2c915c61c2b884c50,22,48),(0x92d34174009075d58,22,54),(0x4bc3eebda480bacf8,22,57),(0x1b6a8a829573df814,24,24),(0x55a9412b641e823a0,24,29),(0x9cc762a1f208883c0,24,34),(0x44cadb3497b090b70,24,36),(0x4f31c69a8f606208,24,48),(0xee1c5f1a29b71bebc,24,54),(0x4ed630b333c99ea74,24,56),(0xd34349bdefe9c897c,24,57),(0x5062bd8cb225fb98,26,51),(0x58381df05adb4ac5c,26,53),(0x1fded3e80af0ee40c,26,56),(0x3229fb534bdf5598,26,57),(0x1902c04b9331c2a14,29,29),(0xeba228f405bcd4,29,43),(0x5b9c3fd3c5a8dce14,29,53),(0x783692c5c93adbf64,29,54),(0x95d52063ac12d97f8,29,57),(0x3030857109a60224,31,50),(0x9bd1b00693fa5de0,31,53),(0x143c9685891760bc,32,32),(0x8360b0839ad01b610,32,36),(0x5f50feeaff51049f8,33,36),(0x7dc1da8a12f7d65c,33,53),(0xe2d560e7b8a2ae4,34,43),(0x935730725a8f6ba40,35,54),(0x81c0e1371a3966450,36,53),(0x7bf8aadbf6455eb50,36,55),(0x55d413e216af5decc,36,56),(0x539b5ec1a12c42c,43,43),(0xb730231b80849576,43,48),(0x6539e6f1d71d72f4,43,49),(0x37f74d1d871038f0,43,51),(0x886daccc9886caa,43,52),(0x62f8e3b1f2193eba,43,57),(0x10728e4b04c0e9cd4,48,56),(0xad69cbb57e74ca2b6,50,50),(0x4203e84e1961a8fba,50,53),(0xa0d525e41478da8e2,50,57),(0x2459591dc72da0481,51,51),(0x4d11bae87c782c672,53,56),(0x5f954afb82794b62c,53,57),(0x12e8f3fdae7b7400b,54,54),(0xbfb707fd668e9daa,56,56),(0xbb97a3c7fc3fff28,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3614 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3614

namespace W113Vega13.C04.N3617
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3617
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3617.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xa70c6ca25c1cabb4b9ed58,0x111021000011,[.raw 2 0x357dff5 8 0x12c020139022404]⟩,⟨2,0xfd7a501abc40c4b698d068,0x11021000011,[.raw 2 0x3d7dff5 10 0x1320201390224020b06]⟩,⟨2,0x72b87c0de31c033dc3d4e0,0x11012001011,[.raw 2 0x3d77f75 25 0x132020304323805362d34022b02131411160f160e500c6413]⟩,⟨2,0x737c2763920b79389cfa8,0x1011012000010,[.raw 2 0x1d77ff7 25 0x133020a390f370a310f2e012b0c20061f021a121246003715]⟩,⟨2,0x1221243d29a4c8e14d39828,0x1000120111100,[.raw 2 0x1fdf55f 8 0x139022404012c02]⟩,⟨2,0x15cae9b245d95d9a99a79b8,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x6153c9aae74029e2bef958,0x1111010000211,[.raw 2 0x1577ff5 13 0x135021938012b012632031909]⟩,⟨2,0x7d98f7dbbf22e8b6657258,0x1111010001211,[.raw 2 0x1577f75 13 0x1350203041938012b01261907]⟩,⟨2,0x14502577c32fbede9e64ef8,0x1011010200110,[.raw 2 0x1d77fd7 28 0x1963801963502ac33112b0529112604d8226e1604bf110131020004]⟩,⟨2,0xed2490aa86ceecda7cba18,0x1011010201110,[.raw 2 0x1d77f57 27 0x539192f192d012b0220161602140210080f020d3c150138020b04]⟩,⟨2,0x82383d3aa2635770b2c5c8,0x100102111100,[.raw 2 0x37df55f 25 0xa390f371e310f2e012b0c20061f021a0a1208114b15013002]⟩,⟨2,0xb7ebd3e463c61b982a5028,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0xbaeb55e8b7a5492ff82b08,0x100101211000,[.raw 2 0x37ddd7f 25 0x1310202ac3802ac3519330b2b0a290b26322201dc1604bf11]⟩,⟨2,0xff66a63918f52a0a185cf8,0x110101020011,[.raw 2 0x35ddff5 10 0x13a0224020a06013902]⟩,⟨2,0x3e90d3cf8d264655e6ccff8,0x101001020011,[.raw 2 0x377dff5 17 0x13a0205380533022102180216040f0a0d]⟩,⟨2,0x8c4b8a5a5ad45789a2a0e0,0x101001010021,[.raw 2 0x377ddfd 28 0x13a020293367d320b2b062901fa243c1f6e166e1432106e0f05a315]⟩,⟨2,0x22ca785521fca5a6721be8,0x101111200,[.raw 2 0x3fdd57f 13 0x1938012b012632031909013502]⟩,⟨2,0x8f3574ad75b95b88eb2630,0x1010110101120,[.raw 2 0x1dd775f 28 0x293367d320b2b062901fa243c1f6e166e1432106e0f05a315013a02]⟩,⟨2,0x3e7c969c6bba33e0cea888,0x1100100111120,[.raw 2 0x17df55f 31 0x323a2836052b0a2414220e1d0c1a02181e121e10200f140c14037d1b013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3617.length) := [(0x1a4fb0d05e252de62454a0,3,39),(0x68cc0bdcefca8ac15d7e28,3,41),(0x390d928087f28a99507178,13,53),(0x636b5b5ea1f1a3dc5bda50,13,58),(0x7fabf4bdcfcd9ee01d16e0,15,32),(0x5df6d03e3476afc17511e0,15,33),(0x38613dcf6b1603c55826cc0,15,53),(0x1c2cb6ada37e149988b4eb0,16,18),(0x229465580dfea49df1f12c,16,43),(0x2ce3f2c2b502c8f1f8298c0,17,54),(0x2c0cbb638d3f973418d3b50,18,18),(0xa67d502f89297ac8f0cc30,18,24),(0x2614e43e4e6d76f0b1f7710,18,25),(0x5d2a11dc7f7da3105705cd0,18,34),(0x87af1347f9ac82932cc0d8,18,43),(0x58136eb272492e50898958,18,45),(0x5eeb9dcd80b3e405228750,18,49),(0x35d0056fe18141bf56d0090,18,51),(0x39b1d0a24ef098a01735a00,18,58),(0x5bc028e2143baef8d69c0,19,43),(0xc44a3e5fd7f52e9ff50990,20,34),(0x2c90ec936415172435ec870,20,50),(0x106e7fc4fbbedd52d1b4080,22,22),(0x1ea399f3b9c5dca3cc5d8b0,22,24),(0x9786d051cc281044a59658,22,51),(0x92f7eb6dbf2fec69518460,23,50),(0x1d698df03d815a350930960,24,24),(0x9e4ddc7deecb3aa1453da,24,43),(0xa20e627d41627cdac40b18,24,54),(0x332807087caf6185416cf98,24,56),(0x337e0e1cb63b628151c3700,25,50),(0x62787d997e79b69a456e430,25,53),(0x74004fd1e04b7df0adc98,26,53),(0x1963984173f684745b8bd48,26,56),(0x29a0ac2fa09675ddc1362a8,27,56),(0xdf9cf8c6de3c7c4ea8d4100,28,36),(0x2bb4ceada50ea64c8ce6020,28,54),(0x192a5d4a42ecede88069840,29,34),(0x3319b8076af0be147e13750,29,35),(0x2412fe40464090292cd70a,29,43),(0xe8f4e8fbc68b51915aeb30,29,45),(0x1198a8944fdff31d7da880,29,49),(0x3d7b9fa92a783191207dc08,29,50),(0x649be3dbb4a1affc9d0900,29,58),(0x90aa94cd60404b0ad9c0e0,31,31),(0x11d6c2826c1782404236e60,31,32),(0x6112a0a641d67b94e293b28,31,53),(0x28346d6e59d4b0c39db090,32,32),(0x1982211ba17923b3fd789c0,32,46),(0x19e89de1399dc1c2103df30,33,46),(0x405a998b2291449bde4dd0,34,42),(0xd40f73c41257626f0c9f3e,34,43),(0x4fdcaf50ed9a02382fcb48,36,38),(0x62af8f0494f2666ddd5f8,36,39),(0x2307ffa8776f118d7525a8,36,42),(0xf04b53fe9937e8a7ad45cc,36,43),(0x9f8c1df224e2749e6e03d8,38,56),(0x3fd067fcdf7decff40a4,39,39),(0x10cb96e41ce0728be35628,39,45),(0x3fb3caf0669aee0d64c340,39,50),(0x296a51fc801a91eeeb1264,41,56),(0x826a183f9b5077cf250fb,42,43),(0x4ceea68a3dfe5c4f7ef4ec,42,50),(0x8239da021a3af7edfd3d5,43,43),(0x5a48691dc7b4d0bdfa5c9c,43,45),(0xc37e6001e7cee1cf7a6555,43,51),(0xa463c4ea4a392f62c3db2,43,52),(0xabee39caee6b2693b3a17f,43,58),(0x148d59204c0f7144dbd4d98,47,51),(0xda221085cf93156be61b348,48,58),(0x4b6fbcc0616ba4ad73971b0,50,50),(0x52c0e61efb2a3106f12a0c8,51,51),(0x6b84cfc1bb99124b3fb8754,58,58)]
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
theorem conclusion : AffineWireTree.Solves t3617 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3617

namespace W113Vega13.C04.N3618
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3618
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3618.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,61239,0x1100120111100,[.raw 2 0x17df55f 10 0x1390224020b06013202]⟩,⟨2,48376,0x1100102111100,[.raw 2 0x17df55f 25 0x2d36282e022b0220021f021914121211140f020e5f15013202]⟩,⟨2,91061,0x111021000011,[.raw 2 0x357dff5 8 0x12c020139022404]⟩,⟨2,57362,0x111021001011,[.raw 2 0x357df75 10 0x12c0203040137020c04]⟩,⟨2,0x1938e,0x1000120111100,[.raw 2 0x1fdf55f 8 0x139022404012c02]⟩,⟨2,68367,0x1100102110100,[.raw 2 0x17df5df 25 0x323805362d34022b02131411160f160e500c64130132020304]⟩,⟨2,86704,0x1000120110100,[.raw 2 0x1fdf5df 10 0x137020c04012c020304]⟩,⟨2,48473,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x2de94,0x1011010200111,[.raw 2 0x1d77fd5 25 0x2ac3802ac3519330b2b0a290b26322201dc1604bf11013102]⟩,⟨2,0x1a622,0x1010110201100,[.raw 2 0x1dd7f5f 25 0x13a022d342d2c022b50230e1d041c121a02131012020d5a15]⟩,⟨2,0x205af,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,6464,0x101001210011,[.raw 2 0x377ddf5 25 0x2d342d2c022b50230e1d041c121a02131012020d5a15013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3618.length) := [(616,0,0),(1545,0,1),(1730,0,2),(1617,0,3),(1719,0,4),(1406,0,5),(1335,0,6),(1533,0,7),(1684,0,8),(1514,0,9),(1418,0,10),(1537,0,11),(0x858c11,0,12),(0xc827e,0,13),(0x71397c,0,34),(0x1c7f26,0,51),(1129,1,1),(1583,1,2),(1078,1,3),(1682,1,4),(1219,1,5),(1402,1,6),(1332,1,7),(1571,1,8),(2477,1,9),(811,1,10),(2208,1,11),(1262,1,12),(1082,2,2),(1111,2,3),(465,2,4),(1579,2,5),(1804,2,6),(1883,2,7),(1891,2,8),(725,2,9),(2444,2,10),(1081,2,11),(1659,2,12),(913,3,3),(1822,3,4),(1724,3,5),(1613,3,6),(1616,3,7),(1644,3,8),(1644,3,9),(1589,3,10),(1614,3,11),(1732,3,12),(0x2b224,3,33),(41969,3,38),(0x2ac4a8,3,53),(0x44ff1,3,58),(1696,4,4),(939,4,5),(852,4,6),(1756,4,7),(2007,4,8),(2583,4,9),(565,4,10),(1562,4,11),(1942,4,12),(0x2b479d,4,34),(1075,5,5),(2085,5,6),(1219,5,7),(879,5,8),(1482,5,9),(1768,5,10),(2151,5,11),(1038,5,12),(1006,6,6),(1178,6,7),(814,6,8),(1401,6,9),(1721,6,10),(2070,6,11),(971,6,12),(1060,7,7),(2071,7,8),(883,7,9),(1947,7,10),(970,7,11),(1650,7,12),(1415,8,8),(963,8,9),(1682,8,10),(45,8,11),(2613,8,12),(1012,9,9),(912,9,10),(997,9,11),(2929,9,12),(1070,10,10),(1981,10,11),(311,10,12),(0x412e32,10,34),(0x57a34c,10,36),(0x111a1e,10,51),(529,11,11),(2156,11,12),(0x26084,11,53),(0x1e68c3,11,56),(290,12,12),(0x3bbee,12,13),(4026,12,33),(0x1b72e5,12,34),(13890,12,43),(0x6b5e6,12,54),(0x35d73,12,56),(0x33a12,13,53),(40672,13,56),(0x42a00,13,58),(24643,15,43),(37761,15,58),(8963,16,53),(0x53b19,18,49),(18669,18,52),(0x4d155,18,56),(12030,19,43),(5738,20,43),(0x24b52,21,34),(9099,21,43),(0x2066e,23,34),(0x25471d,24,34),(4228,24,43),(0x3becd,24,56),(0x18c52,25,53),(0x19ee3,26,53),(6735,27,43),(0x19ead4,28,36),(1329,28,43),(54118,28,45),(0x268f4,28,49),(5707,29,36),(80077,29,54),(0x38a9f,29,56),(0x1efed,29,57),(1415,32,43),(0x97e4d,33,34),(0x20711,33,36),(42941,33,54),(0x20624,33,58),(0xb18bd,34,48),(0x19a3d5,34,56),(0xe8a5f,34,58),(0x4dd9c,35,51),(0x1d5673,35,53),(0xa3e3d,35,58),(0x36a3b,36,43),(0x1b2ad3,36,56),(0x254aca,36,57),(295,38,43),(2114,42,43),(0x78c77,46,53),(0x69ea4,49,53),(0xdd3d2,50,50),(0xfd0a2,51,56),(0x97e5c,51,57),(0x21d36,52,56),(0x6ee35,54,54),(0x18d77,54,56),(0x1f152e,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1374,![0,17,-15,0,40,-16,-16,10,-2,-3,-5,-14,15]),(0x2a46a,![0,1,-1,0,0,1,1,-2,-2,4,-3,-1,2]),(651,![0,17,-16,0,17,2,2,-1,-19,-25,18,-31,40]),(654,![6,6,1,0,18,-22,-22,2,40,23,-26,-19,22]),(1391,![2,-29,28,0,-20,-9,-9,34,38,-40,34,-23,-7]),(2458,![40,11,-12,0,-5,3,3,4,-4,7,0,-27,-25])]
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
theorem conclusion : AffineWireTree.Solves t3618 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3618

namespace W113Vega13.C04.N3619
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3619
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3619.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x23a7544dfbe358c7c0,0x100102111100,[.raw 2 0x37df55f 25 0x5371e31192e012b0c20021f021a08180a1204114115013002]⟩,⟨2,0x101d7a581eca8d7d98,0x1100102110100,[.raw 2 0x17df5df 25 0x323805362d34022b02131411160f160e500c64130132020304]⟩,⟨2,0x359a85c2e8a7b38c58,0x1100102111100,[.raw 2 0x17df55f 25 0x2d36282e022b0220021f021914121211140f020e5f15013202]⟩,⟨2,0x17ad1b3c2b610abc54,0x111021000011,[.raw 2 0x357dff5 10 0x12c020137020c020306]⟩,⟨2,0x94b8186301112e220c,0x1111021000011,[.raw 2 0x157dff5 10 0x12c020c040137020304]⟩,⟨2,0x4cdd6bf8d227149a50,0x110201000011,[.raw 2 0x35fdff5 24 0x13902012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x31401af4a0124da5c0,0x110101000021,[.raw 2 0x35ddffd 24 0x1390219317d2f7d2d062b0126781a0a14320f0a0d02ac13]⟩,⟨2,0x2d14c56937cdf51660,0x111201000011,[.raw 2 0x357dff5 12 0x1390209040137020c020306]⟩,⟨2,0x25ca7e3d614bc005f0,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x3ce5f3dda7bf3718a0,0x1100120111100,[.raw 2 0x17df55f 12 0x137020c020b020308013202]⟩,⟨2,0x87919dba3a315afa0,0x100101211000,[.raw 2 0x37ddd7f 25 0x1310202ac3802ac3519330b2b0a290b26322201dc1604bf11]⟩,⟨2,0xb1d1065d4e582ecd8,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13502013102]⟩,⟨2,0x155f6920cf9578b7f8,0x1211010001111,[.raw 2 0x1d77f55 8 0x135020304013402]⟩,⟨2,0x4feab045483061f910,0x1011010200110,[.raw 2 0x1d77fd7 28 0x1963801963502ac33112b0529112604d8226e1604bf110131020004]⟩,⟨2,0xddcc557220ccd9850,0x1011010200111,[.raw 2 0x1d77fd5 25 0x2ac3802ac3519330b2b0a290b26322201dc1604bf11013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3619.length) := [(0x552ec85e00cf10d3880,0,35),(0x3480356d7b8477d5fb0,3,13),(0xc668c126b89aea3c50,3,14),(0x2f657c1fffed7e9ab40,3,15),(0x47bb99a108c1f7cfee0,3,22),(0x302516a4d193df05050,3,29),(0x3c132cc6c2c1e36aae0,3,32),(0x3a859fefc3ce666d43c,3,53),(0x5419a4f889862651e0,10,13),(0x9d8334705223a7b4e0,10,26),(0x127ea9ec3f7366aad210,10,34),(0x3a74cde86df049750,10,36),(0x2fce1b8d9604a068ce0,10,46),(0xcc0af418bd6d185f54c,10,54),(0xc25190305493e2ea7c8,10,55),(0xc2ef024006472efa300,12,35),(0x765ad3387e1b5df4a0,13,13),(0x9a74774b3b5c8dfe0,13,29),(0xb33b12eb259f6d810,13,34),(0x113205508cfe33cc40,13,43),(0x47e8c5603e53eddb6c,13,53),(0x21a101c3c709e2e5c0,13,57),(0x3e79fa377be6fa8f60,14,18),(0x493bc13520fa15fc2,14,43),(0x10e68bd657c21cf19c0,14,57),(0x1d85dd4c6ae116ca10,15,34),(0xf4224fb0a2b133e198,15,53),(0x29843df26888c3bb84,16,53),(0x348ee7607991b8c0c,17,43),(0xebd32f9691c2c84d60,18,18),(0xa723943cd594df34e,18,43),(0x1c86aa78093c94f66e0,18,50),(0x318163e1caea6d52b0,18,51),(0x739213c1a030fb86e,19,43),(0x1e5d2db60628f5a8b0,22,34),(0x7ef4efd348e6167a4,22,43),(0x44ddc9e02db7ec4990,22,50),(0x4512391d21c563123c,22,53),(0x58b7af26d9d7e8bab0,22,55),(0x58e6d0628fbe5c3e40,24,24),(0x1c5af82ece747dc3b0,26,53),(0x52a2c1348dddb44168,26,57),(0x42a139b239feb08058,27,57),(0x3abcb4e5c0d14bbf8,28,43),(0x13776d8820d75cc3670,28,45),(0xaf33a4b76ee66b33e0,28,46),(0xac7f5e96960c157890,28,49),(0x7d4d412778cdd50100,28,54),(0x1efa53f8e01250ac78,28,57),(0xff39a0e1a11dd49ed0,29,34),(0x1b52122a3e4767f820,29,51),(0x1090e4078b7f4888b0,29,54),(0x4db6c21cbaeae7f238,29,57),(0x17a1e7da831214dc4e0,32,46),(0x14841f3205e6ec1a690,33,34),(0x4bb86de74d582ab1c0,33,35),(0x218d2ed3a03599b0bb0,33,57),(0x1d4350eb8fa71eb8000,34,50),(0x584d2e52e2f392020a0,34,56),(0x234fee685e460a9aba,35,43),(0x15bcfb67da557041ca0,35,48),(0x1c46e448925a39cc8d4,35,53),(0xa498311cecc79a7,38,43),(0x1f4dbb7b39a5bb4ae0,38,57),(0x201289a4e50dd7751,39,43),(0x1070f56ccbf31186c,43,45),(0x76c580c587ebdccda,43,51),(0x8ec08f089a1bf4e4e8,45,56),(0x256ae5476b9a89b201a,46,53),(0x3f301e4a57fbcefe408,50,50),(0x2871b3f624a00c7b0b0,50,51),(0x2cc9cadd37920ffd418,50,53),(0x1db0217ca43880270ec,50,57),(0xb8a43c18c92036498,51,56),(0x2540e66b92d4c2672,53,54),(0x2b030bb51fd3de70e16,53,57),(0xd365389ca048e61580,55,57)]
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
theorem conclusion : AffineWireTree.Solves t3619 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3619

namespace W113Vega13.C04.N3624
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3624
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3624.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x34a4ee2f218e79174551870,0x11021000011,[.raw 2 0x3d7dff5 25 0x13202193705341431012b021f021a0a180212160f28003715]⟩,⟨2,0x145e5280444bbf846c112e4,0x111012000010,[.raw 2 0x3577ff7 22 0x12d022835012b0a2008180217080e5a0c0182002d11]⟩,⟨2,0x4698ac77c13441c972e87f8,0x11011000021,[.raw 2 0x3d75ffd 31 0x132020a393c3732363c35092b0a241422161d02182a121210300f1403731b]⟩,⟨2,0x23061deb42b5760f05e12e4,0x1110012000111,[.raw 2 0x15f7fd5 25 0x12e020c0405391e3505330a320a2d012b0a1c0c1806122d13]⟩,⟨2,0x608d4689d0d9932d1153b8,0x1111002000011,[.raw 2 0x157fff5 17 0x139020535052e0220021f021904180a0d]⟩,⟨2,0x1c5767036ca938ad380c924,0x1100120111100,[.raw 2 0x17df55f 25 0x193705341431012b021f021a0a180212160f28003715013202]⟩,⟨2,0x15a9b98591dd6e4db72a54,0x1100102111100,[.raw 2 0x17df55f 29 0x1af35072b0421021f041902154812061102104a0f460e01be17013202]⟩,⟨2,0x1195c356798a9237ea20c78,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x12049609f55eef5c471e33c,0x1001102110000,[.raw 2 0x1f5f5ff 33 0x37390536193532341930012b0a240220021d201802151e0a2800371b012e020304]⟩,⟨2,0xb83d6abca4569918b5218c,0x1011010201110,[.raw 2 0x1d77f57 13 0x1936012b012719070134020004]⟩,⟨2,0x21f0809892e214a685424c4,0x1001010201111,[.raw 2 0x1f77f55 27 0x193705341431012b021f021a0a1816160212280037150134020a04]⟩,⟨2,0x4f58e98b8cd72cdb03ea664,0x1111001000021,[.raw 2 0x157dffd 43 0x1390209b03501e13401e13206872d302b08290ac62408cc2203861f01dc1d05941a02de1802de0f0fb71b]⟩,⟨2,0x424170223107cfc665fc4,0x1100102110100,[.raw 2 0x17df5df 34 0x538018234032b18201818021702150212040f1a0e01f00c78000182190132020304]⟩,⟨2,0x3508efd5b50e5e42a34dfc,0x11011001021,[.raw 2 0x3d75f7d 27 0x13202030414391434032b282428220818061308120e0f080d3715]⟩,⟨2,0x892369c9814eba5abb3414,0x1001000110120,[.raw 2 0x1f7f5df 27 0x1e13902933601e134162b02265a18141302930f012c0224020306]⟩,⟨2,0x72eebc59a99d13936cfec,0x1100100110120,[.raw 2 0x17df5df 27 0x14391434032b282428220818061308120e0f080d37150132020304]⟩,⟨2,0x1b54433e3b215d5fa29784,0x1101000110120,[.raw 2 0x177f5df 27 0xa390a360a34012b0a2204180211020d140b0f1301320224020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3624.length) := [(0x677a93af27e830178848710,0,26),(0x79deda2f988d514d7263e40,0,33),(0x3f9ab19b1a3d0b52e289300,0,39),(0x23636e6319171ae6c3435b0,0,41),(0x9a26f0ec22f2fb72ce45358,3,26),(0x704260cce159d8dc31170,11,31),(0x62a006057e2839c9e519c88,13,34),(0x36fb96eec7ac58d741dd188,13,54),(0x29dbd358c85a7f3059a0278,13,57),(0x7454b8721e2c92ad98f8108,15,15),(0x3e4dafe154a5bafccf4c380,15,29),(0x2e6f4d23e2c4aad17419400,15,31),(0x2c838704bf0b6c1927124,15,43),(0xee62bb218e5a4199f464a0,16,24),(0xe724ad3a5305db7643e7f4,16,55),(0x276cda5268229a91e8f4e10,18,18),(0x37a550b4f09bf4ec86ced0c,18,55),(0x325233e0bcc075e3feb3218,19,24),(0x614736fab257385abe88c4,19,43),(0x9c2fe79da05275cce93a,20,43),(0xb09a78a12868304f8f87af0,20,53),(0x1bad1a310dd6095ed909e,21,43),(0x43cf5c6a3126edf842c95f4,21,50),(0xbe456b50ec094563517fd0,21,53),(0xcaea46305468c97b3bc81b8,22,36),(0x23dc623a151221b0a7fbbc,22,43),(0x16bc9a8113703a17bf230b8,22,55),(0x31f5bf80c02172af4869fd8,23,29),(0xd8f9d2d19e60b08151d3a0,23,34),(0x558ab07486663094d0745e,23,43),(0xd012da0fa7bd95eadca46fc,23,54),(0x28a13b2d81fe39a863ae838,24,24),(0x204438e873d8f9fd33d76c0,24,26),(0x6637c299665a2c0cfdf4358,24,34),(0x368ed15ee6df1eedd7e5ac,24,41),(0x1606513bf07090bf3a957fc4,24,55),(0x58e1087cad1c0a745b1b0,25,29),(0xa9ef682ad18b652b1ed8080,25,57),(0x2a33c3e0ee1bcb38ddf5c88,26,29),(0x11a6ae9f4bb547c6efc0f878,26,34),(0x569f6afea9a2dbb6b0ecc40,26,36),(0x7a4688a10292ddf3dce0be,26,43),(0x1aa8605a8403f66becfe7f0,26,54),(0x1ac74cc0f96e4b3d06a3760,27,55),(0x6a2b6fe16b33b2d0377770,28,36),(0xb134ed4c7f72a5330e5eabc,28,52),(0x6b53303d734f152d1188ddc,28,53),(0x513184f1379bb7b2e097b50,29,31),(0x171081c2b865ca5087bfac8,29,36),(0xe5186e36ba1247cf4c64ab4,29,52),(0x3eedcefe0eaff60c1bf1f88,29,53),(0xb6bd55c46fe1e3ecf5087cc,29,55),(0x114b35b40537216f7b11858,31,31),(0x61e31f393b7030191bb5128,31,34),(0x7154bccfc2a737a5c3171d0,31,44),(0x1e2ae1f99905ad944cc163c,31,54),(0x13b99acde6080b8ec76b8e8,33,33),(0x9342343ea2795db2a397c8,33,43),(0x5d479f4e696773ba2a89da8,33,54),(0x24cd05589085653c95f7c14,34,38),(0x179951490bd6b6bc6c23264,34,41),(0xae540af3f0ae711b5db09c,36,41),(0x19396bab02efa22d346b51,38,43),(0xc59a151db96e9419d5126e,38,50),(0x47c44c6c511c72489bc02a,38,52),(0x1e4fd6794fbcb0ecd41d808,38,53),(0xb603da722c8e108aa5b5e,39,43),(0x197e2f8ec0cd6d6a4c7db9,41,43),(0xcf9820aa79420b25c6d0e4,41,54),(0x16f1aba3a440460104c28,42,43),(0x179519c5b36fd91bc8dc3e,42,53),(0x3e7a2aac4b70b3b269c24a,43,56),(0x9d69524ede8aa659b225882,45,45),(0x66f2ecd8f5be616111baf66,47,53),(0xb376fd97890e08f5d26ad60,53,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3624 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3624

namespace W113Vega13.C04.N3625
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3625
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3625.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xd9fa938881fe8e0,0x111021000011,[.raw 2 0x357dff5 8 0x12c020139020c04]⟩,⟨2,0x9ffa04e7c0897dc,0x1011010200110,[.raw 2 0x1d77fd7 19 0x19361933022b012a01263222320d0131020004]⟩,⟨2,0x2a4bee8a22cc2d4,0x1011010200111,[.raw 2 0x1d77fd5 11 0x1936012b012a1907013102]⟩,⟨2,0x51df7bd72f05812,0x1000120111100,[.raw 2 0x1fdf55f 8 0x139020c04012c02]⟩,⟨2,0x472ca944d29d934,0x1100120111100,[.raw 2 0x17df55f 23 0x143919370534012b021f021a02180a12160f3713013202]⟩,⟨2,0x5dea74968148cb8,0x1102111000,[.raw 2 0x3f5f57f 10 0x135020904012e020c04]⟩,⟨2,0x30cf5b5597559e0,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x201a37a1ebffe5c,0x1100102111100,[.raw 2 0x17df55f 29 0x1af35072b0421021f041902154812061102104a0f460e01be17013202]⟩,⟨2,0x2862454c2eff9e8,0x1001010201111,[.raw 2 0x1f77f55 30 0x3a93903a937112b012a01270a1f1e1a02de1601b412079d130134020a04]⟩,⟨2,0xb043884db71e60,0x1011010201111,[.raw 2 0x1d77f55 25 0x12a0329012703261e210a1f1e1a0192160a1202d413013402]⟩,⟨2,0x3b4c75f1c9138e,0x120111100,[.raw 2 0x3fdf55f 15 0x13902013801370133012e0222020b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3625.length) := [(0xfb84d5f8759debc,9,55),(0x37b1fba5c39bcfa,12,43),(0xfaa6bcadedeedfa,12,54),(0xd31917abe1cb994,13,51),(0x2c6173b5aae234,13,54),(0x116c653efb376b7c,14,55),(0x482e52caeb258800,15,36),(0x919f5c619833e0,15,43),(0x28cc48cc71903000,15,56),(0x17fb3f9b0e9adc0,16,43),(0x13712696e1833380,16,54),(0xb305ba5d5dda240,18,18),(0xb382dbb1df33ce0,18,50),(0xed4496596a03e62,18,53),(0xd600810ad6107a0,18,55),(0x762155793a0d48,20,43),(0x4dd41ddd53ae022,20,53),(0x2975ec9596e81c70,22,36),(0x26fc324c4532d8e,22,48),(0x820635c1bf96e3a,22,50),(0xc400a4fa1818e44,22,53),(0x75ce6ed9e45e2c4,22,55),(0x894b54e1040384,23,43),(0x6dd41d2e86fdfc0,24,24),(0x484fa2bcb7e51100,24,34),(0x382bab8d2eac7ea0,24,36),(0x2740cb1e9ca4ff4,24,43),(0xd39b0f32ab330e8,24,48),(0x418c01546fdb0cc6,24,53),(0x2beea440e0d91978,24,54),(0x3362958749c942c0,24,55),(0x8b4c572953bfdf0,24,56),(0xac24ce5242e8970,25,34),(0x138d8d48d621564,25,51),(0x1010075153437968,25,56),(0x356212aa3a03e600,26,34),(0xc10f7c3a521a5c,26,43),(0x353d3c54f8a9d48,26,51),(0x6b21653f4bd3f28,26,56),(0x241569618f5fc880,27,36),(0xba36646542cab0,28,51),(0x103e627021a8f2e,28,53),(0x262ab291875ec790,29,36),(0x111d4c2d76bc6e66,29,53),(0x119f28212413a6dc,29,54),(0x1938a2e66e58499c,29,55),(0x1a59d0207c4aa70,29,57),(0x954b794b6c001b0,32,36),(0x91db026edf5e304,32,51),(0x34a13a5d5e82cf0,33,36),(0x5052c79084beb20,34,38),(0x222f9c626a270f0,34,41),(0x1e0555bf438e488,34,57),(0x1a3c78c57c1f5da4,35,51),(0x6fb66adac87d993c,36,54),(0x5a6e759c0c30e8,38,51),(0x322eee510392b4,41,43),(0x1d27a2ac63e7864,42,50),(0x8054e882ae9c15,42,53),(0x2b1f5e2f7b15fa,43,43),(0x423a2080975f730,43,48),(0x276cb9f067ed9e,43,51),(0x1dab93d187e7738,43,54),(0x509815b0935502c,43,56),(0xe5e58fec5096904,45,45),(0x2222e50f56afdf0e,48,48),(0x1e46ce9896b8d758,48,54),(0xc12c9a809bdb5ac,49,51),(0xd4c5de9f1d5cc8e,50,50),(0x6549a22f0b3e72a,50,53),(0xc3bc92c97167e96,51,53),(0x150d27cc9f723d68,51,54),(0x1cb4a52ae2922259,53,56),(0x3aec5e8b5ea3dd3c,54,54),(0x193e12e48a828f7e,54,55),(0x1b64c5e54d1f7610,54,56),(0x128c1da6bc362c6a,55,55),(0x25be90ce4afadad8,55,56),(0x6560690060d8484,56,57)]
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
theorem conclusion : AffineWireTree.Solves t3625 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3625

namespace W113Vega13.C04.N3627
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3627
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3627.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,80626,0x1111012000111,[.raw 2 0x1577fd5 26 0x42a012703261e210a1f1e1a0a160a126a0e1e0d02d415013502]⟩,⟨2,17841,0x1111010002111,[.raw 2 0x1577fd5 6 0x13902013502]⟩,⟨2,71655,0x1011010200110,[.raw 2 0x1d77fd7 19 0x19361933022b012a01263222320d0131020004]⟩,⟨2,72769,0x1011010200111,[.raw 2 0x1d77fd5 11 0x1936012b012a1907013102]⟩,⟨2,0x2597e,0x11021000011,[.raw 2 0x3d7dff5 17 0x1320205380537022102180212040f0a0d]⟩,⟨2,67042,0x11012000011,[.raw 2 0x3d77ff5 29 0x1320201af35072b0421021f041902154812061102104a0f460e01be17]⟩,⟨2,39799,0x1001010200110,[.raw 2 0x1f77fd7 33 0x553805375033032b01a0222218041604131a120411200e01af170131020a020006]⟩,⟨2,90506,0x1100120111100,[.raw 2 0x17df55f 17 0x5380537022102180212040f0a0d013202]⟩,⟨2,35501,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,16888,0x100102111100,[.raw 2 0x37df55f 25 0x5341931192e012b0c20021f021a0a180a1202113c15013002]⟩,⟨2,79773,0x1100102111100,[.raw 2 0x17df55f 29 0x1af35072b0421021f041902154812061102104a0f460e01be17013202]⟩,⟨2,76044,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x303c4,0x101101010021,[.raw 2 0x375ddfd 25 0x53805370221041d021802120a0d013901380135020c020a0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3627.length) := [(2523,0,0),(5232,0,1),(5252,0,2),(5490,0,3),(5007,0,4),(5041,0,5),(5184,0,6),(4607,0,7),(4718,0,8),(4780,0,9),(4903,0,10),(4972,0,11),(4947,0,12),(0xeedec,0,13),(32810,0,27),(0x60dcf,0,29),(0x2028d,0,31),(0x2020d2,0,34),(67444,0,41),(0xd896a,0,44),(0x81054,0,45),(0x14e1f0,0,55),(0x2e3eb,0,56),(2765,1,1),(5213,1,2),(4225,1,3),(4118,1,4),(5299,1,5),(5466,1,6),(5090,1,7),(4792,1,8),(5033,1,9),(5189,1,10),(4968,1,11),(5238,1,12),(2820,2,2),(4714,2,3),(4804,2,4),(4854,2,5),(4764,2,6),(5072,2,7),(5963,2,8),(5058,2,9),(5259,2,10),(5962,2,11),(4964,2,12),(3147,3,3),(5282,3,4),(4994,3,5),(5322,3,6),(4712,3,7),(5556,3,8),(4477,3,9),(5573,3,10),(6184,3,11),(4783,3,12),(2806,4,4),(4974,4,5),(4668,4,6),(5522,4,7),(5786,4,8),(4950,4,9),(5389,4,10),(5536,4,11),(4943,4,12),(2398,5,5),(5132,5,6),(5052,5,7),(4818,5,8),(5129,5,9),(5063,5,10),(4864,5,11),(4621,5,12),(2827,6,6),(4618,6,7),(4105,6,8),(5007,6,9),(4861,6,10),(4510,6,11),(4953,6,12),(2567,7,7),(4981,7,8),(5471,7,9),(4501,7,10),(4438,7,11),(5358,7,12),(2892,8,8),(4686,8,9),(4852,8,10),(5539,8,11),(5184,8,12),(2344,9,9),(5358,9,10),(4501,9,11),(4828,9,12),(2184,10,10),(4827,10,11),(5493,10,12),(0x5d43f,10,13),(0x5b54ce,10,36),(0xacb26,10,54),(0xefda2,10,55),(0x40505,10,56),(2923,11,11),(5123,11,12),(2030,12,12),(76564,12,14),(0xb5203,12,18),(0xf1f32,12,24),(57253,12,43),(0x14caae,12,49),(0xca3f7,12,52),(0x23b732,12,54),(0xb4dea,12,55),(0x17ffbd,12,56),(0xc5434,12,57),(28847,13,22),(0x4d4db,13,29),(13143,13,43),(62263,13,57),(0x13abfb,14,36),(24280,14,43),(37456,14,48),(0x44a19,14,51),(0x21474,14,54),(0x8abbe,14,57),(8904,15,43),(6208,16,43),(18059,20,43),(32390,22,33),(0x89783,22,53),(0x3267c,22,54),(0x5178a,24,29),(0x504a8,24,34),(0xb917e,24,36),(1949,24,43),(56120,24,52),(0xa98b1,24,53),(0xa6f58,24,54),(0xe9be7,24,55),(0x84154,24,56),(0x45668,28,36),(12644,29,43),(0x13413e,29,53),(92536,29,54),(0xa4a2e,29,55),(50489,29,56),(0x36a86,33,34),(0x29c40,34,36),(23648,34,43),(24839,34,50),(0x3c763,34,54),(11359,36,43),(2855,42,43),(21363,42,53),(21669,42,54),(2886,43,51),(12995,43,57),(0x14c580,48,57),(0x6874c,53,57),(0x131ac8,54,57),(0x1a159a,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(38774,![0,0,0,2,-2,1,4,-2,-3,0,-1,-2,2]),(22616,![0,1,-3,0,-4,0,3,2,-2,2,-3,-3,0]),(253,![5,-10,7,4,-22,20,20,2,-26,-40,19,-3,11]),(2287,![1,3,-11,-23,-13,-14,2,25,8,-6,27,4,-40]),(4013,![1,11,-31,-32,-22,8,25,13,-37,13,2,-40,-2]),(1435,![3,-6,3,-23,-3,4,3,7,6,-38,40,5,-15]),(239,![20,6,-1,40,-23,11,36,-35,-28,-25,4,14,4])]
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
theorem conclusion : AffineWireTree.Solves t3627 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3627

namespace W113Vega13.C04.N3630
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3630
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3630.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xb6d46e6550a,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13b022404012c02]⟩,⟨2,0x227884511e8,0x111012000111,[.raw 2 0x3577fd5 28 0x7d3a01962e02932c0b2b06263c1c3c1b0a1a3c0e04bf130135020c04]⟩,⟨2,0x284be4ee0e,0x11012000111,[.raw 2 0x3d77fd5 29 0x53a05393732012b02210a20021b0a1802160c0e28003c170131020c04]⟩,⟨2,0x575bca5ff0,0x1011012000111,[.raw 2 0x1d77fd5 17 0x5390530022102180216040e0a0d013102]⟩,⟨2,0x6bbf3e8e3e6,0x111021000011,[.raw 2 0x357dff5 8 0x12c02013b022404]⟩,⟨2,0x2061e198874,0x1011010200110,[.raw 2 0x1d77fd7 19 0x19361933022b012a01263222320d0131020004]⟩,⟨2,0x717cafc8ab2,0x1011010200111,[.raw 2 0x1d77fd5 11 0x1936012b012a1907013102]⟩,⟨2,0x2606db45404,0x1011010201110,[.raw 2 0x1d77f57 13 0x1936012b012719070134020004]⟩,⟨2,0xd97135692,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x4eabb8fc17c,0x1102111000,[.raw 2 0x3f5f57f 10 0x135020904012e020c04]⟩,⟨2,0x3ed49b1d660,0x101101210001,[.raw 2 0x375ddfd 27 0x5380534021d021c02180212020e0a000a110138020c020a020308]⟩,⟨2,0x6403f04d212,0x101101010021,[.raw 2 0x375ddfd 23 0x53805370221041d021802120a0d0138020c020a020308]⟩,⟨2,0x746eebbb2,0x1000010101120,[.raw 2 0x1ff775f 28 0x138020c0203060329012702261e21661d0a1b141a0a160a12029813]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3630.length) := [(0xc46ca05f8a8,0,0),(0x23b5cdbea310,0,15),(0x150b42a036d0,0,29),(0xbde3db56d38,0,31),(0x75b329a2d44,0,33),(0x680694f4c6,0,41),(0xe20d9ad4118,3,22),(0x18df86249cc,3,54),(0xf6b184e3f44,9,51),(0xc88444496c0e,9,53),(0x158b52b2b310,10,16),(0x17c4490b4828,10,31),(0xbe91b4d661e,11,54),(0x11e1d66e6e40,12,13),(0x191d2659c354,12,15),(0xc01edcbdfcc,12,26),(0x176f5f46204,12,29),(0x191d2659c354,12,33),(0x7caa4136034,12,43),(0x83c078e20a92,12,54),(0x24d4082c0fa,12,58),(0x274a8e1cd18,13,22),(0x921bb76ff30,13,29),(0x31dec879490,14,14),(0xbce88f75e4,14,43),(0xc8e932ce1aa,14,50),(0x161d4d655e3e,14,55),(0xc8e932ce1aa,14,56),(0x4c52155b3e8,15,24),(0x15bbbf195b64,15,36),(0x86b3063dbe,16,43),(0x4bad67aad10,18,18),(0x95dc364fba,18,43),(0x1d1457a6f94,18,54),(0x1cbace4f6dde,18,55),(0xe0feefe6cab,18,57),(0x6f03b1b586e,18,58),(0x6e367b2dbe8,18,59),(0xda3670abd6,20,43),(0x6bb049bedfb,20,57),(0xf56407f412,22,43),(0x13ee8673e6f4,22,50),(0x8ddf8a9f4a,22,53),(0x228ae235ced0,22,54),(0xdba150182fe,22,55),(0xeb4ef4cc798,22,56),(0x5db563755f0,24,24),(0x3c6cf380bb4,24,29),(0x11792b6734b8,24,34),(0x49ba1c012eec,24,36),(0x2a684165e70,24,43),(0x1ff792a58986,24,53),(0x2f7b40b0be78,24,54),(0x22b137fa8ec0,24,55),(0x5634481f3fb,24,57),(0x1815bd18b01,27,57),(0x2d61ef7ebcb4,29,36),(0x207a02fd004,29,43),(0xcd7e3885f32,29,53),(0x1a833e8337d2,29,54),(0x1150a3faaee2,29,55),(0xe5f87121507,29,57),(0x1693e57e1974,29,58),(0x32f0b06bc,31,43),(0xf50696f633c,32,36),(0x109897493550,33,36),(0x13e604ea170,34,58),(0x147e5e3c76c,36,43)]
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
theorem conclusion : AffineWireTree.Solves t3630 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3630

namespace W113Vega13.C04.N3631
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3631
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3631.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x340708e3dcd5150292f4,0x11021000011,[.raw 2 0x3d7dff5 17 0x1320205380537022102180212040f0a0d]⟩,⟨2,0xd9591634c37d1c8487a,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0xc90f7b9fa5b72261652,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c040135020904]⟩,⟨2,0x1b7e49adbc6850a4472c,0x1111012000111,[.raw 2 0x1577fd5 26 0x42a012703261e210a1f1e1a0a160a126a0e1e0d02d415013502]⟩,⟨2,0x7b550c2d6bff34d437e,0x1100120111100,[.raw 2 0x17df55f 17 0x5380537022102180212040f0a0d013202]⟩,⟨2,0x6da2f26c55465e04812,0x1111010200110,[.raw 2 0x1577fd7 29 0x1933192d072b0627062605ee220a110a0f500e3c0d02f7150135020004]⟩,⟨2,0x140d417830a032d989dc,0x1001010101120,[.raw 2 0x1f7775f 38 0xf3805370a330a2d012b061808160a12040f1e0323150a3b05390221021d021a020f020d0f0f]⟩,⟨2,0x1323161bdf6ea97d028a,0x1011010200110,[.raw 2 0x1d77fd7 19 0x19361933022b012a01263222320d0131020004]⟩,⟨2,0x1e3b7c234e6da680e73c,0x10120111100,[.raw 2 0x3ddf55f 21 0x53b053805360532022102200418020f0a11013702]⟩,⟨2,0xfd6772b9c8013b0fcc6,0x1001010201111,[.raw 2 0x1f77f55 52 0x3a93803a937112b012a012701b41f01c81a01aa1804881602de120def15053b053905360a3405330a220420021d020f020e1415]⟩,⟨2,0x8ce50863edb339f9db8,0x1101012000011,[.raw 2 0x1777ff5 17 0x137020539053002210420021802160a0d]⟩,⟨2,0x497f1ff187619a7d598,0x1101021000011,[.raw 2 0x177dff5 21 0x13702053b053805360532022102200418020f0a11]⟩,⟨2,0xa4731db05e134ff6260,0x1000102111100,[.raw 2 0x1fdf55f 31 0x53a0a392d35012b02210a20021f0a18021602120a0e6e0c1e00371b012c02]⟩,⟨2,0x12aa771ddc8062505102,0x102111100,[.raw 2 0x3fdf55f 48 0x53a0a392d35012b02210a20021f0a18021602120a0e1e003719233b233723360533052d012702120210100e0c0d6e15]⟩,⟨2,0x15a0ccc7a0d97be488ca,0x100102111100,[.raw 2 0x37df55f 21 0x193a1e341931012b0c200c1f021a0c115511013002]⟩,⟨2,0x71247530efc31e99ab8,0x110201000110,[.raw 2 0x35fdfd7 24 0x193b012b012619070f3b05370a360531021a08180a000f0f]⟩,⟨2,0x3f4db8621b3e38fabe76,0x110201000011,[.raw 2 0x35fdff5 24 0x13b02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x98190e78dc3520d574,0x100102110100,[.raw 2 0x37df5df 29 0x53a05392834012b0820021b06180212020f080e1e002d170130020304]⟩,⟨2,0x2a37ca27236f8926fe2,0x1001010111120,[.raw 2 0x1f7755f 24 0x19317d2f7d2d062b0126781a0a14320f0a0d02ac13013b02]⟩,⟨2,0x5539cc86b2b31ff23c0,0x1001012111100,[.raw 2 0x1f7755f 29 0x233a0a370196350a33012b06260a232e1a340e020d0a0301a017013b02]⟩,⟨2,0x1195b518fb8efe125978,0x110101010021,[.raw 2 0x35dddfd 38 0xa3b05390221021d021a020f020d0f0f0f3805370a330a2d012b061808160a12040f1e032315]⟩,⟨2,0xeb433415dafe6479e94,0x101101210001,[.raw 2 0x375ddfd 49 0x5380534021d021c02180212020e0a000a11283b41381e360f352d33052e022b14230a201616180f018c0c01960301821b]⟩,⟨2,0x17621d3f915914c1b9a,0x1001010110120,[.raw 2 0x1f775df 28 0x196380196360d2b072901260a1a3c183c113c0d02c513013b020304]⟩,⟨2,0x2dcce1d208f429d5cb2,0x100101210001,[.raw 2 0x37dddfd 13 0x1340200041936012b01271907]⟩,⟨2,0x196a9e676f29b87665b2,0x102111000,[.raw 2 0x3fdf57f 26 0x13502042a012703261e210a1f1e1a0a160a126a0e1e0d02d415]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3631.length) := [(0x148e4cd87371c0416a8c,3,33),(0x21d34cc4f845d14e3728,3,38),(0xa02f60da65db422f858,11,18),(0x10a2f7f540d816ef57e8,13,18),(0x4e3230ca4a89846ffddc,13,29),(0x1412d27068e9eb7971f4,13,54),(0x1489f529d5375d2071ec,13,55),(0x290d3e0240354467b2c4,14,14),(0xfb56bdb2a7ba15bb028,14,15),(0x5a08f699c79005930a4e,14,46),(0x1d13c421b235fac1d5d8,14,55),(0x30c75d4ea178c4423056,14,56),(0x4291bb38cea4d16f9494,15,15),(0x1d21b40c00676e60bec,15,18),(0x1b7720b2a6843fbb2a68,15,22),(0x69f6f42973b87b35eb4,15,24),(0x8117cdf90652495ed38,15,27),(0xccfeb2f3dc65e8eb5f8,15,29),(0x28597b126d21608ac9bc,15,33),(0xbfc6aa719754ebcd738,16,43),(0x35e1a2f16508c91d8520,16,54),(0x2e537654b058e27a57c8,16,58),(0x2fb9867ca4320d8f55b4,18,18),(0x3ceb3e93edd5650e00b,18,43),(0xf9493a2c8aacc00937,21,43),(0x442bdd3f1e9ac342131a,22,53),(0x341dc6de9a2850feb0a,22,56),(0x10eb124a922cb12bda0,23,43),(0x5ecf5c737c680fdafe8e,23,54),(0xec5fb5c50033fb9f2b2,23,59),(0x9208dfb4a9048fb6ba4,24,32),(0x11c71537f4e86bfb08ba,24,38),(0xa0b02359cd90d4e79e,24,39),(0x4f5e7f34334a30177f0,24,41),(0xa4c35255da201a96bc,24,42),(0x21e3b87d1269ca4b787e,24,45),(0x3a53b47f6153ec21ea36,24,56),(0x184c8b522937fb4afad,25,43),(0xa6240899e7647f2f972e,27,59),(0x6cba624c265bffe2afe8,28,49),(0xbf886934059bd5ebd0aa,28,53),(0x6bd5e1097caa68a515f2,28,56),(0x37546388461400a9456c,29,53),(0xa908591c70e5b8c750c,29,56),(0x2351b074d052e8443e1,30,43),(0x1e0528f4371f76081c0,31,43),(0x8caa875a1f2fb89b6818,31,54),(0x4da41b295c0eb50cefda,31,59),(0x2ca43c475598b48f8bc,32,38),(0x9041edd9118d0f797b,32,43),(0x1cd1ad2af885cf8ca00a,32,59),(0x2d951851429e98759e6,33,43),(0x8b8205cac66afacb47e2,33,59),(0x43139ea28d682ba3fee,38,53),(0x74d9714cfb00e1326b0,38,56),(0x2608bfe32c2a2cd8f681,38,59),(0x188a31262641d1ef28,39,43),(0x3f86205654810432a8,39,54),(0x41d7bfaec3665f47ad,41,43),(0x8b64b642c9fa3a364ec,41,54),(0xee61f52cd77de43c47c,41,59),(0xf3e82b6310676e5a202,43,53),(0x131acf7cf13820598afd,45,58),(0x1133d3d462897d575867b,48,51),(0x1a886e8f865a9c5f89ad,50,51),(0x7285300faced528b0cad,51,57)]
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
theorem conclusion : AffineWireTree.Solves t3631 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3631

namespace W113Vega13.C04.N3632
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3632
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3632.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 31 → CachedRows.Data := ![⟨2,0xc15d64d1ce175b98cf6a,0x11021000011,[.raw 2 0x3d7dff5 17 0x1320205380537022102180212040f0a0d]⟩,⟨2,0x329b9041b320606cd2452,0x110021000111,[.raw 2 0x35fdfd5 27 0x12e02143a0f371436053505310a240a22021d021a10180a032317]⟩,⟨2,0x734e44aa39039ff135e2,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0xc8ebfd360e3a8e188854,0x11012000011,[.raw 2 0x3d77ff5 29 0x1320201af35072b0421021f041902154812061102104a0f460e01be17]⟩,⟨2,0x226f21d6e3170d7582b2,0x1011012000010,[.raw 2 0x1d77ff7 19 0x133020538052e02210220021804120a000a0f]⟩,⟨2,0x102143005208f5b2723b8,0x1100120111100,[.raw 2 0x17df55f 17 0x5380537022102180212040f0a0d013202]⟩,⟨2,0x2920fb60ca6a11422ba6,0x1001120111000,[.raw 2 0x1f5f57f 27 0x143a0f371436053505310a240a22021d021a10180a032317012e02]⟩,⟨2,0x1bd421a33a32b954dcf21,0x1011010200110,[.raw 2 0x1d77fd7 19 0x19361933022b012a01263222320d0131020004]⟩,⟨2,0x39e7aec6742ddec9882d,0x1011010200111,[.raw 2 0x1d77fd5 11 0x1936012b012a1907013102]⟩,⟨2,0x1027e196a17ef743cf886,0x1101012000011,[.raw 2 0x1777ff5 17 0x137020539053002210420021802160a0d]⟩,⟨2,0xf529c71e529ddbbffc09,0x1001010200110,[.raw 2 0x1f77fd7 50 0x553805375033032b01a0222218041604131a120411200e01af17053a0a3605350534052e02210220021c0212021014001417]⟩,⟨2,0x19def8f32c34149760bc1,0x1001010200111,[.raw 2 0x1f77fd5 45 0x7d38193732366430072b022a01c82232183212280e01fa00029317053a0536053505310420021c0210020d1411]⟩,⟨2,0x84deaa5aea3bb901a214,0x1001010100120,[.raw 2 0x1f777df 46 0x553805375033032b01a0222218041604131a120411200e01af170a3a05370a3605310a240621021d021a0a031413]⟩,⟨2,0xd7d4efed141aa802b64,0x1000102111101,[.raw 2 0x1fdf55d 22 0x2835012b0a2008180217080e5a0c0182002d11012d02]⟩,⟨2,0xd1a3782fb3bcfc3e59b0,0x1001210111100,[.raw 2 0x1f7755f 26 0x12a0229032614210a1f1e1a66180a140a12029813013a020004]⟩,⟨2,0x241bb5a4f2c3930a57f6,0x110201000110,[.raw 2 0x35fdfd7 43 0x2ac3a062b012a0a213c203c183c0e01fa0002c511053a053805370a360a24021d061802120a0314000f15]⟩,⟨2,0x1b397af603af132faed98,0x110201000111,[.raw 2 0x35fdfd5 45 0x2ac3a062b012a0a213c203c183c0e07840002c511143a0f371436053505310a240a22021d021a10180a032317]⟩,⟨2,0x58a62fbbb841a684050a,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0xbf5db9fe1a91f52eec22,0x102111100,[.raw 2 0x3fdf55f 36 0x2835012b0a2008180217080e28002d0f053a053705360530052c02120210040e020d1913]⟩,⟨2,0x6df1b1fde7162a9f50ba,0x1102111000,[.raw 2 0x3f5f57f 10 0x135020904012e020c04]⟩,⟨2,0xfeea10f046522795d7ba,0x10120111100,[.raw 2 0x3ddf55f 23 0x53a053805360532022102200418020f0a000a13013702]⟩,⟨2,0x2526bde5a95312af71fe,0x102111101,[.raw 2 0x3fdf55d 22 0x2835012b0a2008180217080e0182002d0f0133020b04]⟩,⟨2,0x1f63cbc0fe02bebe06774,0x110201000010,[.raw 2 0x35fdff7 27 0x13a021936022a14210a1b141a40180a170a120a0f01dc0001b915]⟩,⟨2,0xf81b0fbd1f4cd6bee06a,0x110101010021,[.raw 2 0x35dddfd 40 0x53a05390a240a220421021d040d0a0014110f3805370a330a2d012b061808160a12040f1e032315]⟩,⟨2,0x449d5b05a657ae8419fa,0x110101001020,[.raw 2 0x35ddf7f 27 0x13a0203043239012b012932220a1d281a0a180a0f1e0e32006415]⟩,⟨2,0x8fdcd5cf8fa93471636,0x1001012111100,[.raw 2 0x1f7755f 25 0x193719363235012b01260a200a1a0a18140e3213013a020004]⟩,⟨2,0x459240fd17a65543c366,0x1101210001,[.raw 2 0x3f5ddfd 29 0x13902090200062d3a2d37022b6e2312160610260f020e020d6e036e15]⟩,⟨2,0x2d62a42fe7fc0eccea6a,0x110101210000,[.raw 2 0x35dddff 55 0x3c3a3c393c363c34012a32230a221820161d160f0e0e01af1703a93803a937112b012a012701b41f01c81a01aa1804881602de120def15]⟩,⟨2,0x19d7809f0e5b628ba007e,0x102111000,[.raw 2 0x3fdf57f 27 0x13502012a0329012703261e210a1f1e1a0a160a1201880e02d415]⟩,⟨2,0x66be1d4b8192457ddac0,0x100102111001,[.raw 2 0x37df57d 13 0x1310200041930012b01261907]⟩,⟨2,0x19fd5887def0cdae261e0,0x120101000010,[.raw 2 0x37ddff7 26 0x13a0204d8360b2b012a0a2178200a1a7818780e04a60004d813]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3632.length) := [(0x6c24867fb8b39eca24d8,13,13),(0x1a106166dca56eb00c114,13,14),(0x2344b98a5769ff5ab8e54,13,18),(0x1c1c7a4de9e54b3f906f0,13,29),(0xb032a28a18133793f9fe,13,43),(0x11206ae270a60f1d6aa60,13,48),(0x45f68fef35c754af131b6,13,54),(0x3bdd6034975cd3c18b574,14,15),(0x53d9183281b846d2c560,14,16),(0x275013ff7bcd0e59cc214,14,31),(0x2c2852fa15b196e5c0a8,14,41),(0x7e36a309e64317b80e5fa,14,55),(0x3423215d25f464a6b5ec8,15,15),(0x318ee53d890dede0e1648,15,24),(0x2ba1674c95f149824e1a0,15,28),(0x6d21030b5dae5d462660,15,29),(0x293ee8ebd2bd49c0491fc,15,33),(0xe4afda48cb1fdc8c2c2,15,43),(0x9973fd9b15dfe2011c96,16,43),(0x239a1356afbc79df24df0,17,18),(0x12a0343f976ad0572c60,17,43),(0xc16ebe796eb49cfcdf4,18,38),(0x2f13816e4bf2ee7cd8d02,18,49),(0x29bc1bd7a9e547067e65c,18,52),(0xaf64f0f109784a6405c,19,43),(0x1b9930c7b1344271f0d34,20,54),(0x199edd5aa8ce023721548,21,58),(0x8694c698493f4f611c30,22,24),(0x8827703dbf50c881b7c,22,38),(0x9cc70eb1fe96b55772ada,23,54),(0x6fc3b66a8e4f8bc0b4e46,23,58),(0x36e99707873ffc418a714,24,24),(0xd5558e9bda398232c48,24,41),(0xa1c6224daf7a57db0160,24,56),(0x29bc1bd7a9e547067e65c,27,56),(0x3fd62f3495f212a29e44c,27,58),(0xf3505cc05065a1fee79c,28,31),(0x353241447455f8e916992,28,49),(0x1c634fa94efe9aaf272c6,28,53),(0x132b55151a5ab2aab4b5c,28,56),(0xb07af6b7b310c0eef28,29,41),(0xa82835b1df167d5ba0a,32,43),(0xcc0748d1bc08ccbdd934,33,33),(0x72f22d634c243818ff5bc,33,58),(0x94569ec5722ce102784c,34,38),(0x184ad1fcc17c05ea285d2,35,43),(0x594455f254e9397d8d01,38,53),(0x3d389e9596b0160d41aa,38,56),(0x1b39d6799f346338aa6fe,38,58),(0x5f32ae1f42bb1fb46e5,39,43),(0xe77ac503abbe25481b2d,39,54),(0x8b20c02e6ea7034a3a4,39,57),(0x77bab122d7569491f735,41,54),(0x31bc307bd947809367ba,42,57),(0x44d439ecccb4d9d80479,42,58),(0x4ca0468c1ab2fd560f7,43,43),(0x8b1b9cbeda2c7a0d73fb,43,47),(0x18103cdd4b9b7dbae207,43,54),(0xcb73fd736261d57a0112,43,58),(0x512f6e8777b4bc50f5942,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t3632 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3632

namespace W113Vega13.C04.N3635
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3635
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3635.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0x8d07c8cafc48834bc8852,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0xa6ddc4ed16d0b134a79870,0x110012000110,[.raw 2 0x35f7fd7 37 0x193919341932012b0126190b69376930052f042b042102182c17021602150213561201e117]⟩,⟨2,0x193a39d0ddf24aa2b5c7d0,0x1110020001111,[.raw 2 0x15fff55 32 0x1390201b93401b932012901260a200a1f0a1e0a1d0a1c0a1b1e196818028419]⟩,⟨2,0x3639cfec5af2d423ba4e9e,0x1120010001111,[.raw 2 0x17f7f55 38 0x1390206a03703a93403903303a932012b062a02ac236422018c1d01961801aa12640e068719]⟩,⟨2,0x1234ae6b54bec966173310c,0x1110010001121,[.raw 2 0x15f7f5d 31 0x139020f3523340533052f0a2d022b0a280e1d061c0e1906180e140212461b]⟩,⟨2,0x3d04d8af3b76b535040c0c,0x111021000011,[.raw 2 0x357dff5 23 0x12c020a39053705350534052e0a24021908180a0c1413]⟩,⟨2,0x31033021b21f449edcaf52,0x110021000111,[.raw 2 0x35fdfd5 23 0x12e020a3905350534053305320a22021d061802120a13]⟩,⟨2,0x908357f7dadc0119a22ea4,0x11021000011,[.raw 2 0x3d7dff5 29 0x132025f39019134012b141f141a3a1814120a101e0f0a0e0a0d01c317]⟩,⟨2,0xd5ce092c3e6bf601d38198,0x11011000021,[.raw 2 0x3d75ffd 28 0x132021e394135082b3c220e1d021a0c1836121c101c0f1a0d018717]⟩,⟨2,0x1c477237ea47833386e37c,0x1111010002111,[.raw 2 0x1577fd5 6 0x13802013502]⟩,⟨2,0x19e9dc7a7f6e00f87f59e0,0x1000120111100,[.raw 2 0x1fdf55f 23 0xa39053705350534052e0a24021908180a0c1413012c02]⟩,⟨2,0xe5cbbdb369d6e47072210e,0x1011010200110,[.raw 2 0x1d77fd7 21 0x19361933022b012a01263222320d01390134012806]⟩,⟨2,0x3fa116a26b8855802a40be,0x110021000011,[.raw 2 0x35fdff5 28 0x1390134013206012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x38f8cc8c780e981cc19b82,0x110012000011,[.raw 2 0x35f7ff5 27 0x139013401320619371930052f012b022102180a17021516113c13]⟩,⟨2,0x4db3c4f545f1a6d1dd0700,0x1021100111100,[.raw 2 0x1f5f55f 35 0x1e3801a0373c33012b3c22101d1a18041622120411180e500c01871901390134013206]⟩,⟨2,0x308913d5620f8343402af6,0x120011000011,[.raw 2 0x37f5ff5 35 0x13901340132061e3801a0373c33012b3c22101d1a18041622120411180e500c018719]⟩,⟨2,0x83a78fd4cb96cfe8cb28c,0x10010201110,[.raw 2 0x3df7f57 48 0x283914371e3523341432052e192d012b0a2208181216020f321919363234012b012a0a1d0a1814120a0e320c32004b15]⟩,⟨2,0x172c2613e5215605eaa2ac,0x11010200110,[.raw 2 0x3d77fd7 36 0x1932012b012632221909193905370a3514340a2402210219021702150c12140c0a002819]⟩,⟨2,0x3e2bace1bef15f20aff9e2,0x102111000,[.raw 2 0x3fdf57f 26 0x13502042a012703261e210a1f1e1a0a160a126a0e1e0d02d415]⟩,⟨2,0x13b5569f4111783c51aab6,0x101211001,[.raw 2 0x3fddd7d 29 0x1350200041933192d072b0527072605ee220a110a10500e3c0d02f715]⟩,⟨2,0xe68c012666fa4fe4f8fc3e,0x120100111100,[.raw 2 0x37df55f 10 0x1380137013406013002]⟩,⟨2,0x42e84bafc621f07c0be25a,0x1101011020011,[.raw 2 0x1775ff5 23 0x143914340f32052c012b0818021708120a0d1913013702]⟩,⟨2,0x2407d42768d56d28a72d30,0x101101210001,[.raw 2 0x375ddfd 34 0x13402090200064b390537503537344b33032b142302193616021506101e0f01a519]⟩,⟨2,0x2b989b8421c444225d85f6,0x100101210001,[.raw 2 0x37dddfd 13 0x1340200041936012b01271907]⟩,⟨2,0xc8f95a21648829f3cfc5e,0x110101010020,[.raw 2 0x35dddff 42 0x2d39323532343233022b0221281d0210140f020d6915143914340f32052c012b081802170a1608121913]⟩,⟨2,0xa3d6f6705190eaa95f48,0x1100101210000,[.raw 2 0x17dddff 33 0x134020c040f390a3728321931192e142c022b3222041f141c041a14181c165f1b]⟩,⟨2,0x54fa0ed357eb1d079e82fa,0x10010101120,[.raw 2 0x3df775f 52 0x283914371e3523341432052e192d012b0a2208181216020f32193c39373405333730032b14241a1d021b1a1802132012060d5019]⟩,⟨2,0x2e02d34cd498adfaba3e00,0x1001110211000,[.raw 2 0x1f57d7f 46 0xa3905350534053305320a22021d061802120a132d392d372d3428320530052e022b012a3223021c1212080e3219]⟩,⟨2,0x2368d0b51bc4915df5a236,0x1010100211100,[.raw 2 0x1ddfd5f 25 0x137020c0414392d340f321e2c012b081802170a1608121913]⟩,⟨2,0x896e3466bf25b53273f294,0x101101010021,[.raw 2 0x375ddfd 47 0x143914340f32052c012b0a1d08180217081219134b390537503537344b33032b142302193616021506101e0f01a519]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3635.length) := [(0x13c99cfe011ec2f8c0b9078,0,41),(0x119050c9a012884676bda34,13,29),(0x3d2f206f30fcf4733bdeb8,14,14),(0x4366f22051b968b47aeda8,14,31),(0x32c618dbb611fbf3087376,14,39),(0x2f19b8dc923ad2a2adac44,15,16),(0x5339956aa672da1db0c118,16,24),(0xac900cb0ed54eaefba362,16,43),(0x12cb58c7f36e643895d7e50,17,18),(0x10a5c1f6bab0ec25e01b414,17,52),(0x102a6327bae99d781e11740,18,18),(0x15ff5e2e92ab2904f998d8,18,25),(0x40b719e1e5060f0897cb1a,19,43),(0x8e08ff561952a7e0448ce4,20,24),(0xfa2eae76f291bbd62792e,21,51),(0x5196beb4db2c822e1a1490,22,22),(0x176d3f09a97f667cdc8c04,22,25),(0x21294aeaf89b6f607073db2,23,51),(0xeb109ade86316d3971194c,24,24),(0x4f3aa107e66b8c13f32a4a,24,41),(0x79791f062518ddfcc6338,24,43),(0x1c4c3a2007366ecbe4c8b8,24,53),(0x611aff3a5456e43784070c,25,29),(0x11b46a2497aebb380344048,25,51),(0x46576fe2f6b1ec70bd9de14,26,34),(0xc58636db409e4ef9f610,27,43),(0x9960c176592b161bf15a6c,27,50),(0x43a629f4569c95405829bac,28,52),(0xeceee6c448244a3ccd844c,29,31),(0x42ac9d2591f27ab215f6e0,29,32),(0x267f0fb7a0faee1c78103c,29,38),(0x2f865bb68708d1eee4b00c,29,41),(0x12b1784fd34a9aeac5970a,29,43),(0x162631c3b85a3207efec834,29,52),(0x218a3800f77d42f917cc964,30,34),(0x483fb503dfb12f4e238443c,30,55),(0x1f40bc0b9df4ea2db860ace,30,57),(0x7fe9f37fc0a41e41baebb2,31,57),(0x106522f3f306aa22ae4d2,33,43),(0x176f06f3ac9c4ed47970254,33,57),(0x971ba963b2d98b427819ea,34,38),(0x3d3be429bd5b5915f5372e,34,41),(0x2f7a079aa7b3822fd0cfc0,36,41),(0x8df080fd1159180e8e227,38,43),(0x8999c1e8b71f12da52898d,38,53),(0x2bff9b03b873f4250b1d9f,38,55),(0x5b0a5df4088be0797bfceb,38,57),(0x1780cc2b1b71b3da0c879,39,43),(0x367da6cd17bcd749522039,39,50),(0x25d2a62921fe5a4e2dd909,39,51),(0x14d6dd15612d81dd615b3b,39,57),(0x390ffb4dc28d0edd07dc7,41,43),(0x1f6043738482969499b56b,41,53),(0x1898209c49a4d7c34d4e4f,41,57),(0x182cab9ba63c687b94537,42,43),(0x1ce6c1a12876770aad503a,42,48),(0x385c7896f0adb87c071102,42,50),(0x8c9199903cc8755bbe59ba,42,52),(0x43e2f53eb40db287fe186a,42,53),(0x333b018da018b34d3a3fe3,42,57),(0x2afa3ae4bcd4126c4cf4f,43,43)]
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
theorem conclusion : AffineWireTree.Solves t3635 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3635

namespace W113Vega13.C04.N3637
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3637
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3637.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x222f0,0x21011000011,[.raw 2 0x3f75ff5 10 0x132020137020c020b06]⟩,⟨2,0x6e2a0,0x11012000011,[.raw 2 0x3d77ff5 27 0x13202053a5035052e042b04200219041726120211260f220e6417]⟩,⟨2,0x31e36,0x1120100111100,[.raw 2 0x17df55f 10 0x137020c020b06013202]⟩,⟨2,0x2a9c0,0x1110012001111,[.raw 2 0x15f7f55 12 0x1380135012e020c08013902]⟩,⟨2,15230,0x1111010002111,[.raw 2 0x1577fd5 6 0x13802013502]⟩,⟨2,14652,0x1110101001020,[.raw 2 0x15ddf7f 27 0x13a020a3919361934142e192c022b1422041d081a0e1832002d17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3637.length) := [(16531,0,0),(32951,0,1),(32910,0,2),(32826,0,3),(32865,0,4),(33052,0,5),(33059,0,6),(33051,0,7),(33063,0,8),(33068,0,9),(33074,0,10),(33081,0,11),(33055,0,12),(0x147a6e,0,13),(0xd2475,0,15),(0x100ed4,0,16),(0x8ee4a,0,20),(0x142656,0,21),(0x235a7,0,26),(0x8b627,0,33),(26809,0,38),(0x55a53f,0,55),(0x15b422,0,56),(0x1c7cb0,0,58),(16021,1,1),(33490,1,2),(33602,1,3),(33005,1,4),(33817,1,5),(33801,1,6),(31518,1,7),(31110,1,8),(32912,1,9),(33123,1,10),(33952,1,11),(32820,1,12),(16068,2,2),(33692,2,3),(33780,2,4),(31903,2,5),(31872,2,6),(34356,2,7),(34567,2,8),(32836,2,9),(32621,2,10),(31664,2,11),(32884,2,12),(16377,3,3),(32852,3,4),(32563,3,5),(32566,3,6),(33362,3,7),(33393,3,8),(32494,3,9),(32973,3,10),(32332,3,11),(33076,3,12),(15554,4,4),(33463,4,5),(33492,4,6),(32500,4,7),(32653,4,8),(33309,4,9),(32972,4,10),(33027,4,11),(32017,4,12),(0x3a2018,4,34),(16291,5,5),(32590,5,6),(33415,5,7),(33648,5,8),(33798,5,9),(32469,5,10),(33152,5,11),(32898,5,12),(16299,6,6),(33426,6,7),(33659,6,8),(33772,6,9),(32499,6,10),(33174,6,11),(32913,6,12),(16548,7,7),(32761,7,8),(31526,7,9),(34101,7,10),(32388,7,11),(33700,7,12),(0x3c134,7,29),(0x2913ed,7,34),(16155,8,8),(31290,8,9),(34289,8,10),(32660,8,11),(33948,8,12),(16857,9,9),(32789,9,10),(34688,9,11),(33098,9,12),(16560,10,10),(32145,10,11),(33104,10,12),(17118,11,11),(32341,11,12),(41259,11,43),(0x29c498,11,54),(16317,12,12),(0x14da21,12,15),(0x1f368e,12,18),(0xb4688,12,43),(0x230b05,12,52),(0x5b3c6,12,53),(0x75290f,12,54),(0x40e460,12,55),(0x60697,12,58),(0x2c66a,14,53),(0xf1dea,14,58),(83150,15,54),(0x9195e,15,55),(0x11dc83,15,58),(18282,16,43),(53345,17,43),(0x80e95,18,18),(0xb86f3,18,52),(0x60670,18,58),(0x1f8f0,22,58),(25447,24,24),(66590,24,29),(0x155800,24,34),(0x9984a,24,50),(0xef7d7,24,56),(0x612db,25,34),(123,25,43),(31185,28,43),(0x1963b,29,31),(0x4b119,29,36),(15766,29,43),(62658,29,45),(13137,29,46),(0x7fc04,29,49),(0xa0ad0,29,50),(0xa0f61,29,52),(4812,32,43),(14210,33,43),(0x213951,34,36),(0x1eb92,34,43),(0x1bbbe1,34,46),(0x2c3037,34,50),(0x2e5731,34,52),(0xdad19,34,53),(0x17d99e,34,55),(0xa29be,34,57),(0xa19dd,35,55),(0xa877f,35,58),(0x23e4e8,36,50),(0x137137,36,54),(0x226e4b,36,56),(848,42,43),(50473,43,56),(43691,43,58),(0x30980c,44,56),(0x43789a,49,55),(0x1bb56b,49,56),(0x80429,50,50),(0x2399e,50,56),(0x2026d4,51,53),(0x1b056,52,55),(0x296ff,53,55),(0x100018,53,58),(0x162a79,54,56),(46942,55,58),(0x1e392,56,56),(0x27894,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(578,![0,36,-35,-7,13,-25,-25,29,40,22,-20,-14,-9]),(1346,![0,6,1,-5,40,-7,-7,-3,-10,-13,1,6,24]),(186,![0,21,-22,-14,6,10,10,-30,-29,38,-21,40,-14])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t3637 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3637

namespace W113Vega13.C04.N3639
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3639
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3639.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 31 → CachedRows.Data := ![⟨2,0x1cc9b86826ece47834626a,0x1000120111100,[.raw 2 0x1fdf55f 33 0x1873b193a19373235022b32240e210a1a041918180a12180f280d01c31b012c02]⟩,⟨2,0x17091cb5730cf175256614,0x120100111100,[.raw 2 0x37df55f 8 0x137020b04013002]⟩,⟨2,0x21bc52093dcd50c8015dbc,0x1001010200110,[.raw 2 0x1f77fd7 39 0x1eb3b733a1e34028933782d132b3c2304d8220e1932185e123e0e160d03fe1b0131020a020006]⟩,⟨2,0x633b39b1994cba39fbff0,0x11012000011,[.raw 2 0x3d77ff5 27 0x13202693b042b04212a2004192a1204110210020f020e280d7317]⟩,⟨2,0x594db8c4fbf1a2a58c3ac,0x111021000011,[.raw 2 0x357dff5 33 0x12c0201873b193a19373235022b32240e210a1a041918180a12180f280d01c31b]⟩,⟨2,0x31e6bc85acd8964aa79a2,0x111012000011,[.raw 2 0x3577ff5 27 0x12c020a3b0a3a0a372835012b0421062006170411080e6e0c3717]⟩,⟨2,0x50eb74c07d4864213aa86,0x11012001011,[.raw 2 0x3d77f75 31 0x132020304053b053a0f372834012b0221041704120211040f0c0e3c0c2819]⟩,⟨2,0x1d9da9ab93091782d1e08e,0x1000120110100,[.raw 2 0x1fdf5df 36 0x5ee3b02933a0293370293340b2b012a64245a1d141801dc0d04a60c04bf17012c020304]⟩,⟨2,0x4bb5f7f7e1884e3fdb9000,0x1001010200111,[.raw 2 0x1f77fd5 37 0x3a93b02c53a7d3803a930642c1a2b012a06d22232192813018212500e06eb190131020a04]⟩,⟨2,0x38ab135075a4ef16c4e94e,0x1000120101100,[.raw 2 0x1fdf75f 25 0x13b020a3a053605310a2d0221021f021e041d021a080d1e15]⟩,⟨2,0x5ab93f9307b033e81ac88a,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13b02482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117]⟩,⟨2,0x1ddf624231d5488b7069d6,0x10210101100,[.raw 2 0x3df775f 35 0x13b0137012c0601aa3b0530072b0421021f461d0618061348120210020e480d01be19]⟩,⟨2,0x7fe570a31e2500aad4d520,0x1000210101100,[.raw 2 0x1ff775f 24 0x13b020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x2969b598f234d3189e9636,0x1111010001211,[.raw 2 0x1577f75 29 0x13802143b193a0a3919372d351934012b0a240221061d140e320c3719]⟩,⟨2,0xe129a905f75ca6dee86be,0x1011010201111,[.raw 2 0x1d77f55 25 0x12a0329012703261e210a1f1e1a0192160a1202d413013402]⟩,⟨2,0xfcec3cef8d822d59b4328,0x1111010002111,[.raw 2 0x1577fd5 6 0x13802013502]⟩,⟨2,0x10c66a4d2d1b52239a0a,0x1111010020111,[.raw 2 0x1577fd5 33 0x4b3a50380a36042b221d041802130212260f060e240d01820c140001af1b013502]⟩,⟨2,0x4812a76d7575ed9dfcb94,0x11011000021,[.raw 2 0x3d75ffd 25 0x13202053b0535012b0a22021d06120210040f040d0a030f15]⟩,⟨2,0x4a6398d2224b6d8df5d76,0x102111100,[.raw 2 0x3fdf55f 27 0xa3b0a3a0a372835012b0421062006170411080e3715012c020c04]⟩,⟨2,0xd3ee27574f3792211cdd8,0x100102111100,[.raw 2 0x37df55f 29 0x53b143a3c31142e022b02210e20061f061706121011060f7319013002]⟩,⟨2,0x15e3bc5a725ded7686eaf4,0x11021001011,[.raw 2 0x3d7df75 31 0x132020304553b233a2834022b0a22101d0612140f040e140d280c320b5019]⟩,⟨2,0xb711ceebcbeb1349b45d6,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13902012e020c020306]⟩,⟨2,0x56e52737452cbd756e232,0x120100111101,[.raw 2 0x37df55d 10 0x137020b020006013302]⟩,⟨2,0x1ecd97f9a816dcd81d01cc,0x1101210000,[.raw 2 0x3f5ddff 10 0x1390201380224022306]⟩,⟨2,0x1fbfa54d06084f2f73515a,0x111001210011,[.raw 2 0x357ddf5 31 0x482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117013b02]⟩,⟨2,0x4844a412e55f31e45bf7e,0x1001011200011,[.raw 2 0x1f75ff5 31 0x1963b7d34193101963001962c062b012a46193c163c1202c5150137020b04]⟩,⟨2,0x1fbf4ba6cb37dd3992e1fa,0x1101011200011,[.raw 2 0x1775ff5 30 0x4b3b19340530732c032b3223322218192e121010100e0c0d018719013702]⟩,⟨2,0x33f2ea9f7953dfac31240,0x110012001111,[.raw 2 0x35f7f55 10 0x12e0203040139020c04]⟩,⟨2,0xcb74d4db911daf513ec10,0x200101110000,[.raw 2 0x3fdd5ff 6 0x13402013802]⟩,⟨2,0x63abc83979a495c556763a,0x102111000,[.raw 2 0x3fdf57f 26 0x13502042a012703261e210a1f1e1a0a160a126a0e1e0d02d415]⟩,⟨2,0x206e5957cb44385113e074,0x100102110001,[.raw 2 0x37df5fd 25 0x13402000419353233012b01260a210a180a16140e64034b13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3639.length) := [(0x100ab45c6c1adab6bbc1e40,13,14),(0xc736a9b3299d299b13c68,13,18),(0x48e4296e8a2ed4fc58a6fc,14,14),(0xb01dd1c48a1710746d65c,14,51),(0x726b3d2a91957ad9d3587c,15,15),(0x300e9d08a8c334d07ced18,15,18),(0x1549b821281868cb8db920,15,22),(0x34f8db9afb343288813f24,15,32),(0x23e9bde630d622ed34c60,16,22),(0x8efe3cfb5c7e66e5494cd2,16,58),(0xd5c5f3527d87e34ed7e74,17,43),(0x5ba3cc6e555b4f4f02d170,18,19),(0xb398299fab67cbbc6bc78,18,24),(0x54fd96493beb4b72bc1e4,18,26),(0x700553027f021a33b32ec,18,41),(0x442d218c3bb80a0a391c10,21,59),(0x5ecdb2a6d2860b78261eb8,22,24),(0x463bb75e37d045d3e2fc44,22,31),(0x2fcf1719efea921eaad196,23,54),(0x154c324de891bb846ae384,24,26),(0x60d8b370555bb7359ec348,24,53),(0x48f2a109dc4b5ed846644c,26,26),(0x277ffe9c03bb07a272ca36,27,52),(0xbb531cfcc1b72248004c70,28,29),(0x174b866e70c5a93e48e6d8,28,31),(0xa9cf78c630eb10ccd85408,28,52),(0x1407eedc20250dcce4cfe,29,39),(0xd27d70ed76ca0740c8618,29,42),(0x11b7b4c6b76eed87bba03c,29,43),(0x1c1d8ec8a2f7e166e05a24,29,45),(0x86386f666c2a2cd4fd54e,30,58),(0x6c9482d1b33be8af88414,31,35),(0x556166aada4fce94122a,31,43),(0x25b83b8bc1c6630fdeb8b4,32,33),(0xd44e0a9876c414d50eb2e,33,43),(0x1b6a064b5bd7b44acf8a60,34,41),(0x8961c60dbf61974c5050,35,41),(0x6d4c764304a4cd205e13,38,43),(0x65f0d7803edbf5a739696,38,52),(0x48a593317f978ba1e3d95a,38,53),(0x112cb929456deaf8d1c4da,38,59),(0x461b38440a7742864e0f,39,43),(0x1e1f7869220b0d0ebc7d4,39,54),(0x472756cbe099ee154a682,39,56),(0x12ec95182e300319025fe,39,58),(0x503fbb0c5ed2109bb4d73,41,43),(0x21e8858b7fbe258b42b49a,41,53),(0x254bbd49ae60acc6567aa3,41,54),(0x115cbceb8d24d44eb6d8b2,41,58),(0x184984dc6d6bd98a7f26a,41,59),(0x61a92f49a47fe1b4b2d1,42,43),(0x7462e5e7fb91a5b76cc20,42,45),(0x25825dca0e51a72b06eb7,42,50),(0x172c10652de483c948e87,42,52),(0x1e6aaf6f8a5aa57aab147,42,55),(0x1ca3dfd8473f9b57022037,42,59),(0xf011a45ea005a05fe38a,43,43),(0x426e08c7cb747f0adb9cb,43,52),(0x3968ec4f51ab1e2fca9cc,43,53),(0x2e09ec29d95375cee86688,43,59)]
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
theorem conclusion : AffineWireTree.Solves t3639 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3639

namespace W113Vega13.C04.N3641
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3641
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3641.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1eb10807589ad3f1763c88,0x111021000010,[.raw 2 0x357dff7 14 0x12d02013a013801350224020c0a]⟩,⟨2,0x28ed4acce84ea397a574ce,0x11012000011,[.raw 2 0x3d77ff5 29 0x1320201af35072b0421021f041902154812061102104a0f460e01be17]⟩,⟨2,0x80179906ac3ac66887f54,0x1011012000011,[.raw 2 0x1d77ff5 27 0x130020a3a053519310a2e012b0620041f021704120811040f3717]⟩,⟨2,0x60ab1d7e9cebe7262e134,0x1000120111101,[.raw 2 0x1fdf55d 14 0x13a013801350224020c0a012d02]⟩,⟨2,0x19568f213d3e818957138,0x11012001011,[.raw 2 0x3d77f75 33 0x1380135013206193c0f3a19352d34022b06210e1206110a0f100e040d460c4619]⟩,⟨2,0x143a6fbedfda0ca129afb8,0x1100100111120,[.raw 2 0x17df55f 31 0x1e3828351431052b1e243c22061d06181a120a10100f100d280c551b013202]⟩,⟨2,0x21a093c65a4c5129a759a,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x139020c0401380135012e06]⟩,⟨2,0x1fcd788fe4563020f3c994,0x1102110000,[.raw 2 0x3f5f5ff 12 0x1390201380135012e020c08]⟩,⟨2,0x1fb043af39b84991c10ebc,0x1102111000,[.raw 2 0x3f5f57f 25 0xa37193505330f320f2d012b061c0a180c122d13012e020c04]⟩,⟨2,0x4b545b9771673c93423f34,0x1020110101100,[.raw 2 0x1fd775f 10 0x13c0138013506013b02]⟩,⟨2,0x26bb003c24c9245a5bcd0,0x1101210000,[.raw 2 0x3f5ddff 10 0x1390201380224022306]⟩,⟨2,0xa29c29f68b20a2877868,0x1110210001111,[.raw 2 0x15f7f55 8 0x138022404013902]⟩,⟨2,0xa0f56298100f961803b04,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0xc18550efa3b120ebc9048,0x110012001111,[.raw 2 0x35f7f55 12 0x1380135012e060139020c04]⟩,⟨2,0xb05d8a3032fc48f97c22a,0x121001010011,[.raw 2 0x377ddf5 10 0x13b02013c0138013506]⟩,⟨2,0x104520863398558c11ce78,0x101001211011,[.raw 2 0x377dd75 21 0x373b6431322c022b021e161a141616126911013c02]⟩,⟨2,0x41dc29fcbb38b7905366c,0x1111010200110,[.raw 2 0x1577fd7 29 0x1933192d072b0627062605ee220a110a0f500e3c0d02f7150135020004]⟩,⟨2,0x11942f308d3add7817e5d2,0x1011010200110,[.raw 2 0x1d77fd7 27 0x193c19393233042b012a03260196221e16140d0196130131020004]⟩,⟨2,0x4995efee6a0c9b07618,0x1110120001111,[.raw 2 0x15dff55 12 0x138022404013a0133013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3641.length) := [(0xa23787373c0e3b4cc8b5a8,0,24),(0x195d842d13c1e5e19cda8c,0,26),(0x911a5269a1cc57493f5e8c,0,29),(0x36d20e165c2a4b0318b80,13,13),(0x9517b3881f755a7ad9110,13,29),(0x847c022e13177008c9bc0,13,54),(0x466ebff79846206459cafc,13,56),(0x3a39eebb416dcbc2f0a464,14,51),(0x2fc04f81d65502961881e,15,43),(0x2f235faee7dff19a91e358,15,55),(0x8d8121a8411683d5621d74,16,34),(0xcaa7d36dd4a6f36d1a30,16,43),(0x3d4b0062c8f3d6c02a800,17,43),(0x6341926d6a0fe248bbf05a,17,53),(0x65e93750978b8739e1740c,18,18),(0x30ed44b97d3bc5ab42a874,18,24),(0x62c0bd3cd064c224077ff4,18,34),(0x61ef8b762bc744c028472,18,43),(0x5733803fda66db5a06e048,18,45),(0xbdb922dd1a7a775e4ef5c,18,51),(0x226de5a4d8ef582373ede,18,53),(0x9899518e29806f42eaa066,18,60),(0x23f31d8feb37f6bafed7c,19,43),(0x662d9481dc605d070281e,19,53),(0x5cc9c018954e50e19a5a0,20,34),(0xcad659c007170ce5a054,20,43),(0x76d3ea8e22ae934b025742,20,53),(0xee7a195433ebd0cae4c654,22,34),(0x38a033ba4bd639d327450c,22,36),(0x78cce2ec88c22069e737b0,23,34),(0x13e989a3c481d4d5ed22ac,24,26),(0xa7d0fbe16ef0a95a006fcc,24,34),(0x161359f604c6b9fdc788068,24,35),(0x9a1473c1b4a8992f4a588,24,43),(0x14f6e1ebb017b57ea3baa4,24,50),(0x89f40e6056e221923f93d0,24,54),(0x25fc09740a3ef9a1d72fde,25,56),(0x98e29516b82b6671357e,26,50),(0xfdd3f88d7b8def1d33c34,27,45),(0x183d7b28791a37b191cd8,28,43),(0x3663ce5a199c661e880ec6,28,49),(0x470db52e53d6fc68db8568,28,52),(0xdb799e0722e22f7ea8dac,29,29),(0xd8d27b1f04dbdcc2312f8,29,31),(0x301c4efb47d5807a054e1c,29,36),(0x6793dfe605f64fa620f56,29,43),(0x15d72af94ac28f4f425be2,29,44),(0x9ebdd5bcfd8f530a07367a,29,49),(0xe129662a580cc4c114e66,29,50),(0x84000703a693cc1a8aeac6,29,58),(0x5da3b9babe34050f8705b0,31,34),(0x43a60fe74a2918b516683c,31,56),(0xd1e4b447dc3a9ea965e02,32,56),(0x132bac16d8be59d65fe0c4,33,33),(0x525a82b9705e70ab4bf554,33,56),(0x6da4a3696e4a242049158,34,42),(0x104d8708c5b38da48fc2ba0,36,54),(0x224cdceef97e127ab20d9b6,36,55),(0x891684eda9421c4bb1e19,38,56),(0x455319893b86ca6197d0,39,43),(0x1cc65d1680ea15e6c6902,41,53),(0xe8c557390d37ab25ac97,42,43),(0x6e676f8e2c633c1ccf391,42,53),(0x25ef6236e92aa36ff4fa6,43,56),(0x3c06f6acb944030c8ec392,44,58),(0x4f147c20972b1c7cc107cc,45,45),(0x51243b0b49aa826b733767,46,56),(0x55efa18ecf63f58c53de25,48,48),(0xb406b6d402244950578522,49,55),(0x35442466520837d3631f5a,50,50),(0xb79d87667bbd92fc7000b5,50,58),(0xbd09962330c1416ffff91,51,51),(0xe2515b8758b83131efa7c9,60,60)]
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
theorem conclusion : AffineWireTree.Solves t3641 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3641

namespace W113Vega13.C04.N3642
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3642
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3642.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xd5ff9e,0x21011000011,[.raw 2 0x3f75ff5 12 0x13202013801370134020c08]⟩,⟨2,0xcb9b1c8,0x11012000011,[.raw 2 0x3d77ff5 29 0x1320201af35072b0421021f041902154812061102104a0f460e01be17]⟩,⟨2,0x3fe93c0,0x111021000010,[.raw 2 0x357dff7 14 0x12d02013a013801350224020c0a]⟩,⟨2,0x617b2f1,0x1102111000,[.raw 2 0x3f5f57f 25 0xa37193505330f320f2d012b061c0a180c122d13012e020c04]⟩,⟨2,0x9dae825,0x1120100111100,[.raw 2 0x17df55f 12 0x13801370134020c08013202]⟩,⟨2,0x16eaf1b,0x1112010001111,[.raw 2 0x15f7f55 6 0x13802013902]⟩,⟨2,0x9a8f2a,0x1011010200111,[.raw 2 0x1d77fd5 11 0x1936012b012a1907013102]⟩,⟨2,0x893312f,0x1111010002111,[.raw 2 0x1577fd5 6 0x13802013502]⟩,⟨2,0x161e45,0x1111012000111,[.raw 2 0x1577fd5 26 0x42a012703261e210a1f1e1a0a160a126a0e1e0d02d415013502]⟩,⟨2,0x1946590,0x120100111100,[.raw 2 0x37df55f 10 0x1380137013406013002]⟩,⟨2,0x2da6f5d,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x3d73ed4,0x1110012000111,[.raw 2 0x15f7fd5 25 0x12e020c040a37193505330f320f2d012b061c0a180c122d13]⟩,⟨2,0x721484a,0x1010110100120,[.raw 2 0x1dd77df 35 0x2ac3704d8331930182b182a05290bdc24058a223c193c186e1601b40f09b019013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3642.length) := [(0xa1c96,0,0),(0x143313,0,1),(0x1439d8,0,2),(0x14343e,0,3),(0x143667,0,4),(0x1437a4,0,5),(0x1437f5,0,6),(0x143676,0,7),(0x1433a9,0,8),(0x1433bb,0,9),(0x143b3b,0,10),(0x14338e,0,11),(0x143685,0,12),(0x178a29ca,0,13),(0x3ed355f5,0,24),(0x2652658d,0,51),(0xa1ac8,1,1),(0x14314d,1,2),(0x143a15,1,3),(0x1439a0,1,4),(0x143741,1,5),(0x1436b8,1,6),(0x1436b1,1,7),(0x1439d0,1,8),(0x143928,1,9),(0x1432bc,1,10),(0x143879,1,11),(0x143785,1,12),(0xa1bac,2,2),(0x14358f,2,3),(0x1436e4,2,4),(0x1438ab,2,5),(0x1437f2,2,6),(0x1436fc,2,7),(0x1435a3,2,8),(0x14350d,2,9),(0x1439a7,2,10),(0x143549,2,11),(0x14374c,2,12),(0xa1bcc,3,3),(0x14362b,3,4),(0x1435b6,3,5),(0x1435f0,3,6),(0x14366d,3,7),(0x143868,3,8),(0x1438c6,3,9),(0x1432fb,3,10),(0x1437b9,3,11),(0x14365c,3,12),(0xa1c25,4,4),(0x1434db,4,5),(0x1434e3,4,6),(0x143772,4,7),(0x14362e,4,8),(0x143660,4,9),(0x1435c4,4,10),(0x14370c,4,11),(0x143649,4,12),(0xa1b4f,5,5),(0x1436d1,5,6),(0x14364b,5,7),(0x1435f8,5,8),(0x143614,5,9),(0x14377f,5,10),(0x143644,5,11),(0x143663,5,12),(0xa1b76,6,6),(0x14366c,6,7),(0x14363a,6,8),(0x143658,6,9),(0x1437a0,6,10),(0x14366a,6,11),(0x14366c,6,12),(0xa1b4b,7,7),(0x143581,7,8),(0x1435a9,7,9),(0x14381b,7,10),(0x143651,7,11),(0x14366a,7,12),(0x36bb8292,7,55),(0xa1bb4,8,8),(0x1437be,8,9),(0x1434f7,8,10),(0x14385e,8,11),(0x143660,8,12),(0xa1bda,9,9),(0x143509,9,10),(0x143866,9,11),(0x143675,9,12),(0xa1cb1,10,10),(0x14332b,10,11),(0x1436c6,10,12),(0xa1b5a,11,11),(0x143683,11,12),(0x86c9835c,11,55),(0x18345667d,12,12),(0x77e7a665,12,15),(0x9480464d,12,18),(0x2d139a653,12,34),(0x92333d14,12,36),(0xc9219cd,12,43),(0x688cb64,12,49),(0x1c2be426,12,52),(0x6955c1a4,12,53),(0xde8d3d98,12,60),(0x1c5af7d9,14,34),(0xa69dea,14,43),(0xcb1b8ee,14,51),(0x2bf6430d,15,36),(0x1d161e5,15,43),(0xfa1d92,17,34),(0x8a2403,17,43),(0x2e60169,18,24),(0x154ac63,19,43),(0x55d148,20,43),(0xb8ac769,21,34),(0xfbae016,21,36),(0x2eb27cff,22,36),(0x8d0ad88,22,51),(0x37980ac,23,34),(0x4b45e09e,24,34),(0x1109a5,24,43),(0x107372cb,24,48),(0x15bc5fc4,24,50),(0xbbfbdb8,24,53),(0x3ac16ce,24,56),(0x103d0b,29,43),(0xaec9843,29,46),(0xdd4b778,29,52),(0x1b149940,29,53),(0xb61206f,29,58),(0x181efd8,29,60),(0x132a4f0,34,38),(0x1fcec28,34,43),(0x408080c2,34,48),(0x13476e745,34,53),(0xd7f879b8,34,55),(0x8d05db9f,34,57),(0x103b02f33,34,58),(0x37b8db3,36,42),(0x19cdf27d,36,46),(0x9f6ba4e9,36,48),(0x11aff65fd,36,51),(0x148a53da,36,53),(0x1eb42d8de,36,55),(0xb90e9dbc,36,58),(0x1bbdc1,42,43),(31957,43,43),(0x768b94,43,55),(0x7f14ec4,43,56),(0xc75f6df,45,55),(0x2c95e0e2,46,55),(0x75019deb,49,55),(0x49ad30da,50,51),(0x91bfd900,51,56),(0x55285257,51,58),(0x1e7cc8a8,52,56),(0x32669403,53,56),(0x85a9708,54,54),(0x57526553,54,56),(0x822c704f,55,56),(0x1ef2a69a,55,60),(0x7c3b0735,56,58),(0x3f4d00e,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x12e7d5,![3,7,-7,-7,40,-16,-16,16,-10,-10,2,-4,0]),(0xa67bf,![25,-6,5,-24,-7,-3,-3,25,22,22,-40,-20,0]),(0x6aa2c,![40,-34,32,-28,-8,9,9,5,-24,-24,40,-25,0]),(0x92eb6a,![39,25,-6,1,-20,-13,-13,13,2,2,16,40,0])]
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
theorem conclusion : AffineWireTree.Solves t3642 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3642

namespace W113Vega13.C04.N3646
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3646
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3646.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x25fab0f5cf183394e238,0x1001100110200,[.raw 2 0x1f5f5ff 10 0x13a020c04012e020304]⟩,⟨2,0x14271da29a03bbfb2530,0x2100111100,[.raw 2 0x3fdf55f 10 0x13a020304012c020c04]⟩,⟨2,0x1adde0d33211949b6f5c,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13902012c02]⟩,⟨2,0x1d90e7e81f451509b198,0x120100111100,[.raw 2 0x37df55f 8 0x137020b04013002]⟩,⟨2,0x8ec4feaa2ce5cd65fe0,0x21011000011,[.raw 2 0x3f75ff5 10 0x132020137020c020b06]⟩,⟨2,0x177f3b37c51e52f9f184,0x11012000011,[.raw 2 0x3d77ff5 29 0x13202053b019b35062b0621041902153e1206110210400f3e0e01aa17]⟩,⟨2,0x13cf7672ec4cab2bf5c4,0x11012001011,[.raw 2 0x3d77f75 30 0x132020304039038102b012a0a210a1901a0120a1101aa0f01a00e03a913]⟩,⟨2,0x19179e553b8b77b90638,0x1100110201100,[.raw 2 0x17d7f5f 21 0x13b021938012b0220021d0a1c02190c160a0d1e11]⟩,⟨2,0x40aeeb4b81feedce2978,0x1100210101100,[.raw 2 0x17f775f 24 0x13b0264375f30042b0221521d2a1702150214020d01cd13]⟩,⟨2,0x157af812e987401aba34,0x1011012000010,[.raw 2 0x1d77ff7 21 0x13302053b053a053705350f2e0221021a06120f11]⟩,⟨2,0x1841e1e41eba1fa2ae50,0x1100120101100,[.raw 2 0x17df75f 27 0x13b020a38053705361432052e052d0421021d041a0418060d1e17]⟩,⟨2,0x23a4a7c2704bb63204c,0x1021011000011,[.raw 2 0x1f75ff5 8 0x130020137020b04]⟩,⟨2,0x1cfe2d4c410e7103afac,0x1111012000110,[.raw 2 0x1577fd7 26 0x1933192d072b062706260a110a0f500e3c0d02f7130135020004]⟩,⟨2,0x5405a9fa180d38c8a54,0x1001010200111,[.raw 2 0x1f77fd5 31 0xf3b053a05380a360a320530012b0a220412020e020d0a000f190131020a04]⟩,⟨2,0x3873977d5c377f6c3fe4,0x1001010201110,[.raw 2 0x1f77f57 31 0x233b19360f350f3305321e2d032b041a06180a160e123c170134020a020006]⟩,⟨2,0x7874e54735162a3746c,0x1011010200110,[.raw 2 0x1d77fd7 35 0x2ac3a04d833172b0c2a05290b2602ac2304d82201e616780f3c0d0997170131020004]⟩,⟨2,0x4f9d4296a871610c6ac0,0x10110201100,[.raw 2 0x3dd7f5f 31 0x13b0137013206072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0xa9e9130a088f111b298,0x100102110100,[.raw 2 0x37df5df 29 0x143a0f381934232e012b0220021708120611080f020e3c170130020304]⟩,⟨2,0xddd0376fe95e6202364,0x100102111100,[.raw 2 0x37df55f 25 0x5341931192e012b0c20021f021a0a180a1202113c15013002]⟩,⟨2,0x10cad2e116b98ed05708,0x1111010200110,[.raw 2 0x1577fd7 29 0x1933192d072b0627062605ee220a110a0f500e3c0d02f7150135020004]⟩,⟨2,0x29d1d158bd2dfbab7e38,0x2100111101,[.raw 2 0x3fdf55d 12 0x13a02030200060133020b04]⟩,⟨2,0x26e9aba35ce8c624b10,0x1002100110101,[.raw 2 0x1fdf5dd 12 0x13a020c020006012d020304]⟩,⟨2,0x2d553b71eb61ab9668ec,0x1101210000,[.raw 2 0x3f5ddff 34 0x1913a0191383c333c2d5528012701260a1d0a19181202bb15012e0222020c020308]⟩,⟨2,0xffa5ca660c343e82848,0x1110010200111,[.raw 2 0x15f7fd5 27 0x12e0222020c060a39233505330f320f2d012b0a1c0a1808123713]⟩,⟨2,0x28bc48c924f1ffeb9404,0x1101001210011,[.raw 2 0x177ddf5 31 0x72b02de230420021e041a02164c134812020e4a0d02ed15013b0137013206]⟩,⟨2,0x3b73c92cc63f02b18e90,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0xac0a1efd6c42a913594,0x1110012000111,[.raw 2 0x15f7fd5 25 0x12e020c040a39233505330f320f2d012b0a1c0a1808123713]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3646.length) := [(0x70abeedc96d4b5ea3e50,0,16),(0x297af44ef61d2ab3ae14,0,41),(0x5588ca90b2d7e82b898,0,42),(0x1991199d1a8325aafae0,3,41),(0xa4610a3ccfcfa178df6,13,43),(0xb05f398ec9307e738494,13,54),(0x461a5b8cc120a2de0bd0,14,36),(0xb3396e30856cf2057038,14,59),(0x82d40733c6e9f22f3804,15,59),(0x16b29b80908b8ea9a44,16,43),(0x505a98bfebc396c270b0,16,57),(0xcf04f5fffb20a6d3450,17,34),(0xeee94a951ce56818a7e,17,56),(0xa468f6d8266efd1f2920,18,18),(0x5f8bc2dd9b2db308f9c8,18,24),(0x6f81acf22864927533c0,18,29),(0x154269fcc07bd7430b4e,18,43),(0xd14f2e90243ae1a8a28,18,49),(0xc2c34c89dad2a57550bc,18,53),(0x3ddbd7053283a20646a6,18,56),(0x942cea0d85cf804f28e,19,43),(0x419c41871922bc0a804,21,51),(0x2b7fdbec77841f0bc370,22,24),(0x84f0f27a9dbd376d5888,22,36),(0x447eb04c37539b357a60,22,59),(0x3c1d493346d52999bc2,23,43),(0x3f909976db4924b4428,23,51),(0x905ed4e1349067dc1640,23,53),(0xf5005db108196b8daa04,23,54),(0x25985a9e655f152ca5b88,24,34),(0x102103fdc85af64de40e,24,43),(0xa3a383d4ea943596db98,24,51),(0x6c5e649e5b8979e6f678,24,53),(0x77154af36ddb2d121a88,24,54),(0x74c37f0824c2e490cc08,25,51),(0xfdfbd248782df127b8,25,54),(0xc8ef94cccab9c9f33d2,26,43),(0x176fd9653328bd3cbe08,28,29),(0x1a30fef79c28f8b56838,29,29),(0x401f308926648598bc90,29,45),(0xf694f832cef09b30043c,29,52),(0xda408e861c5b01db6c,31,43),(0x17ad04da98e6988281e50,31,55),(0xc522e31801578d995ce,33,43),(0xa66c6d7b9e7dcf73e58c,33,59),(0x4caa1975465d16cc74c,34,38),(0x4d388745eae94264adc,38,51),(0xca60a93d88a8355c1c5,38,56),(0x912ac395dd4c209a038,38,59),(0x1b706a6b9ba6c4d0b4e,39,43),(0x8da4df815adc8780456,39,54),(0x45fc1c551f57a8a201c,39,55),(0xcc3552f647cc2a973fe,39,56),(0x1a474cac5d6b2dd8c1d,41,43),(0x1ca714780f9c7077969e,41,54),(0xf954381b42f81c4988,42,43),(0x6351ef0df3fdeeeeb50,42,50),(0xb9cd1ebd24cac7fa7b6,42,56),(0x33eb993a346c70c1710,42,59),(0x54f66409e4b7221c89e2,47,53),(0x6a76ac02a47240acfeb8,47,56),(0x100eef8be67975c828004,50,50),(0x90b60d2eccb857e48ec8,51,51),(0x3926c46a0d56e7209552a,55,55),(0x199a49fa0a2589f6497a8,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3646 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3646

namespace W113Vega13.C04.N3648
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3648
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3648.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x301a4e6110,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13902012c02]⟩,⟨2,0x3b710793e0,0x1102100111100,[.raw 2 0x17df55f 8 0x139020b04013202]⟩,⟨2,0x1850ab1ef0,0x1100110200,[.raw 2 0x3f5f5ff 10 0x13a02012e020c020306]⟩,⟨2,0xcb485fe970,0x111021000011,[.raw 2 0x357dff5 10 0x12c02013c0224020306]⟩,⟨2,0x83f850e61,0x1001102110000,[.raw 2 0x1f5f5ff 25 0x53c323937381e33012a021d0c12080d0a0c5513012e020304]⟩,⟨2,0x6cd2606af,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x1fdce24b30,0x1100120111100,[.raw 2 0x17df55f 12 0x13c0224020b020308013202]⟩,⟨2,0x17accb61ccb,0x1102110000,[.raw 2 0x3f5f5ff 32 0x1913a0191383c333c2d5528012701260a1d0a19181202bb15012e020c020306]⟩,⟨2,0x446f5d5bc5,0x1102111000,[.raw 2 0x3f5f57f 25 0xa39233505330f320f2d012b0a1c0a1808123713012e020c04]⟩,⟨2,0x3b7df9b420,0x1120100111100,[.raw 2 0x17df55f 10 0x137020c020b06013202]⟩,⟨2,0xa6a4a36150,0x111001020011,[.raw 2 0x357dff5 12 0x13b020b04013c0224020306]⟩,⟨2,0x2151140bf0,0x1011010200110,[.raw 2 0x1d77fd7 30 0x4b3c4b3b01e1330b2b062a0229082603c22250161e0f03f4150131020004]⟩,⟨2,0x29d1e0e124,0x1101210000,[.raw 2 0x3f5ddff 34 0x1913a0191383c333c2d5528012701260a1d0a19181202bb15012e0222020c020308]⟩,⟨2,0x5e214a9dc,0x1101211000,[.raw 2 0x3f5dd7f 27 0xa39233505330f320f2d012b0a1c0a1808123713012e0222020c06]⟩,⟨2,0x6b52ec2fd0,0x1110010200111,[.raw 2 0x15f7fd5 27 0x12e0222020c060a39233505330f320f2d012b0a1c0a1808123713]⟩,⟨2,0x2c782b6dcc,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x1393720ce4,0x110012001111,[.raw 2 0x35f7f55 25 0x12e020304053c323937381e33012a021d0c12080d0a0c5513]⟩,⟨2,0xf40ba0050,0x1110012001111,[.raw 2 0x15f7f55 32 0x12e020c02030601913a0191383c333c2d5528012701260a1d0a19181202bb15]⟩,⟨2,0x8cd50e8ff0,0x1000110121100,[.raw 2 0x1fd775f 12 0x13c0224020306013b020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3648.length) := [(0x16033b39ae0,0,13),(0xb942074bb60,0,24),(0x3c4874a76e0,0,29),(0x371ab9d1f0,0,41),(0x90999867ee0,0,48),(0x5dd6aeabd0,0,51),(0xa242abc11c,3,13),(0x5c49ed5b228,3,26),(0x878dd935ae,3,38),(0x3552abd826a,3,54),(0xa4ef7b0e26c,3,59),(0x12ecb754cc0,11,29),(0x5390fcb0c80,11,59),(0x60b89319300,12,13),(0x331879013a0,12,18),(0x1f8000c0180,12,29),(0x34d9766b60,12,44),(0x3c4b6420f80,12,58),(0xf0e2d3ec840,12,59),(0x1d71e1aea0,14,43),(0x3b897eb0020,15,36),(0x1bbdd2a30,16,43),(0x4a23f8a080,18,18),(0x1ae2018e50,18,43),(0x2c1a66ef64e,18,53),(0x193f54d4c72,18,56),(0x16964443d0,20,43),(0xd741dad8b0,20,56),(0x67cc8884a0,22,34),(0xf55ea30300,24,24),(0x1ae2018e50,24,43),(0x6545408b3e,24,53),(0x27226a41ea2,24,56),(0xe7f1384490,24,60),(0x4234195ea80,26,34),(0x15843fe5b40,28,34),(0x1d38defc420,29,34),(0x3f19634a5e0,29,35),(0x1ae2018e50,29,43),(0x14df6618f60,29,46),(0x27d1cd21892,29,49),(0x8ddc6627ee,29,52),(0x2b402a9ea30,29,59),(0xd9763ed000,31,36),(0xaadb7ef00,33,34),(0x53659f28fc0,33,36),(0xca0b71fef0,34,40),(0x8bc182ff80,34,41),(0x5bb398b1f10,34,55),(0x8a69978eb80,34,56),(0x136e53a50d0,35,51),(0x4804dc8c400,35,57),(0xd6af7c50250,35,58),(0x36f0472bc0,36,43),(0x1d50136f240,36,46),(0x21fa79d0800,36,54),(0x5d06ddd7370,36,55),(0x2b12408f610,36,56),(0x1514403ca0,43,48),(0x667b050c8,43,51),(0xabd593a40,43,57),(0x455e16be988,45,59),(0x42ed500f340,48,50),(0x1a29cc71ee8,48,54),(0x11178b18278,50,50),(0x7b574262948,50,56),(0x6663c735fe8,51,53),(0x455e16be988,51,60),(0x525e3f4cc80,53,58),(0x2cb12abbac8,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 66
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t3648 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3648

namespace W113Vega13.C04.N3649
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3649
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3649.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x24c73d1faf3c3ec0fe442,0x11012000011,[.raw 2 0x3d77ff5 29 0x1320201af35072b0421021f041902154812061102104a0f460e01be17]⟩,⟨2,0x25ab02446c44db489beb6e,0x21011000011,[.raw 2 0x3f75ff5 10 0x132020137020c020b06]⟩,⟨2,0x72b16868505b94232a938,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13902012e02]⟩,⟨2,0x29162db08555a7045acaa0,0x2100111100,[.raw 2 0x3fdf55f 10 0x13a020304012c020c04]⟩,⟨2,0x169ecbf07c8985f78263ac,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13902012c02]⟩,⟨2,0xc040802c2f0bb483b3374,0x1021011000011,[.raw 2 0x1f75ff5 8 0x130020137020b04]⟩,⟨2,0x10d993a23e54def31f06a,0x112011000010,[.raw 2 0x35f5ff7 8 0x12d020139020004]⟩,⟨2,0x123845419ab7589e3574,0x1100111200,[.raw 2 0x3f5f57f 10 0x13a020304012e020c04]⟩,⟨2,0xa190bc5deeabc5714ac40,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x676368642a7e07c8cb7a4,0x1001102110000,[.raw 2 0x1f5f5ff 23 0x53a323937381e33012a0c120a0d0a0c5511012e020304]⟩,⟨2,0xb25db91deeae93f6445b6,0x1012011000010,[.raw 2 0x1df5ff7 12 0x13302013a020b0203020008]⟩,⟨2,0x10d3b0fbf52fc6193c1df2,0x1011012000011,[.raw 2 0x1d77ff5 25 0x1300205341931192e012b0c20021f021a0a180a1202113c15]⟩,⟨2,0xbe474c7b9a8351158b18a,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x131888d441bc332c8d71a2,0x1102111000,[.raw 2 0x3f5f57f 25 0xa39233505330f320f2d012b0a1c0a1808123713012e020c04]⟩,⟨2,0x1d4f8c3017b2f8c5876246,0x120100111100,[.raw 2 0x37df55f 8 0x137020b04013002]⟩,⟨2,0xb7ab493858812194a4302,0x1111010200110,[.raw 2 0x1577fd7 29 0x1933192d072b0627062605ee220a110a0f500e3c0d02f7150135020004]⟩,⟨2,0xd257961fd01d2a316bcc8,0x1111010200111,[.raw 2 0x1577fd5 25 0x12b022a01d222141c141a0a100a0f340e0a0d019b13013502]⟩,⟨2,0x238c6fb92272e767eaede2,0x110101001021,[.raw 2 0x35ddf7d 21 0x13c020d2b0729012602ac230a1a78183c0d02c50f]⟩,⟨2,0x889a48781fbf79048d6a4,0x110201001011,[.raw 2 0x35fdf75 25 0x13c02373a0538012a3c240a220a1924180a0f0e0e0c0d7315]⟩,⟨2,0x9794c0d82e227d6359910,0x1011010201110,[.raw 2 0x1d77f57 13 0x1936012b012719070134020004]⟩,⟨2,0x597461c291b28c0adaa8a,0x110102001011,[.raw 2 0x35dff75 21 0x13c020a3805350a230220021a0618080e020d0f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3649.length) := [(0x97453b9cc03a67ee11d72,0,42),(0x7c85331910d7e0cf0c508,12,38),(0x32077c7046b1267c927a14,13,13),(0x7bad5ed3162f959d83da64,13,34),(0x1390b15a9082e7f6fd3d50,13,51),(0x36335ae641dc39191c8174,13,60),(0x3760db34a452ace0fa28b0,14,14),(0x2b6307694f7401d3078b8,14,43),(0x32c0bd8e447bae9eb5b2d2,14,56),(0x25b2b9157c6d59ac5e9908,15,15),(0xf4e364f0337faf33189c,15,18),(0x7b6551e28ba90a76e0bd0,15,26),(0x1e74b1a2e3209716ae304c,15,31),(0x242d1789010fb7eb809670,15,33),(0x3720d11b9793e549de3a2,15,43),(0x40a67ef3d1f16adf163f34,15,60),(0x539ccfcc9f4fb805f9702,16,43),(0x42626d648313c886aafaee,16,54),(0x8b03b5a9465139cd55726,16,59),(0x499a9cc02a30efc01a828,17,18),(0x260687b936a2bdf039144,17,43),(0x2ac71d076be2c614189a68,18,18),(0x6465ef4316f8a2e4d7d0,18,32),(0x7f5ee8ed2f3c0d4d658e0,18,43),(0x1cb2e12a192ce8505383fc,18,49),(0x231431c489fb6f919c90e2,18,55),(0x147112271637f19fbcb07c,21,34),(0x950842d4fd3cad56daafa,21,56),(0x169e542a9b243558d4a96,22,43),(0x1f1749eb79c0f7a73a2fba,22,55),(0x18243c07862e5cdac9d612,22,58),(0x1e9c22a79f0c7dfadaf694,24,24),(0x19c83b0d3cfb2b2565f7a4,25,34),(0x1b764e6c7ac26d54a3b81c,25,59),(0x2ae0ec4508695720033f10,26,29),(0x10f0ce88e91d6c42127e610,26,34),(0x22ed95b5e54a11f3d3bcde,28,52),(0x4c493b18b274afdf2e0a,29,43),(0x43d4abe8a81738271b42f4,29,45),(0x31bbf28ceaabf738094ea2,29,52),(0x37d0889a195ecf9029d792,29,53),(0xc317b08151a91e4155976,29,56),(0x29bfa21932ad8c9fe33b30,30,34),(0x1b4cae865c320877ea9ca0,30,58),(0x768213f86a4b5503c58eb6,31,55),(0x2d386f44b805559b0a04de,31,58),(0x9a7b2cbdda164cb8218fa4,31,60),(0x2a50b228a6e1bcbf9736a,32,43),(0xabea5657cf2999899e4c,32,55),(0x8dad452b6664978b57ac8,32,56),(0xab484ce96b6181d74dc560,33,34),(0x1e48d692f4094acb348ee,33,43),(0x407334d6ac6633cc32394a,33,56),(0x39765c1faa5b6297fecf06,33,60),(0x271e299069a67081e73c80,34,38),(0x17e851845b2bf4b1289b2a,34,41),(0xb9e119427f8f7303f2ddd,38,56),(0x803468675489c01d305f3,38,60),(0x5e9d0f6917ade4f7157a,39,58),(0x4f837a4d3da728855871,42,43),(0x6f0e94fe924b7c178545d,42,56),(0x52fcee7f14e73e85b33e,43,43),(0x2fd4a4ae2a1dddbc7d6fc,43,51),(0x7140ce36966a33c4742c,43,55),(0x294d77f9147040233ae25e,45,45),(0x111ed3ce101a68341343845,46,58),(0x9fe2bac5b9347a683e0ba6,49,55),(0x2ef7c5966e119ced1daeb6,50,50),(0xccc9a838883a665a4c685,51,51),(0x8720d942b40886e3225534,53,55),(0x1eb97335abd50a00c0f3e9a,53,57)]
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
theorem conclusion : AffineWireTree.Solves t3649 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3649

namespace W113Vega13.C04.N3650
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3650
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3650.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x4d30895f0365da1a,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13902012c02]⟩,⟨2,0x34bc3c30b4d97076,0x111021000011,[.raw 2 0x357dff5 19 0x12c02143a1438012b101802170a0f28002d0f]⟩,⟨2,0x1fe98701049b434,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x5ce6d6d15aef9a2,0x1111012000111,[.raw 2 0x1577fd5 27 0x12a0329012703261e210a1f1e1a0a160a1201880e02d415013502]⟩,⟨2,0x2b35a92b52a0dd36,0x1011010200110,[.raw 2 0x1d77fd7 19 0x19361933022b012a01263222320d0131020004]⟩,⟨2,0xd8f7264ca293842,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x1855bb7596dfa68,0x1110012000111,[.raw 2 0x15f7fd5 48 0x643a5f38052e042b0a2402210219021502122a0f520e01be0001d2190a39233505330f320f2d012b0a1c0a1808123713]⟩,⟨2,0x1216edf10398005c,0x111012000111,[.raw 2 0x3577fd5 28 0x1962e01962c062b01263c1c0a1b0a1a32183c0e02c5130135020c04]⟩,⟨2,0x12271c31e28c4894,0x1100120111100,[.raw 2 0x17df55f 27 0x193a1934052e012b0a24021a161802120c0f3c0b28003c17013202]⟩,⟨2,0x1060f04c44615f2,0x1110010201111,[.raw 2 0x15f7f55 33 0x643a692e042b01be22021c021a2a160213281202102a0f01cd1701390138012c06]⟩,⟨2,0x276068e39a18d0e4,0x101101210000,[.raw 2 0x375ddff 32 0x1390134012c0602ac3a02ac380b2b012a0a210a1a01f016780f04a60004d813]⟩,⟨2,0x68542e367623c66,0x1110010201110,[.raw 2 0x15f7f57 19 0x193a012b01263222190901390138012c020008]⟩,⟨2,0x86fe3bc3b35cbf6,0x1101210001,[.raw 2 0x3f5ddfd 19 0x1390138012c020008193a012b012632221909]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3650.length) := [(0x6964805a9a07dc6,3,43),(0xd139a130cbde2328,3,54),(0x1d008b74a0775aac,12,31),(0xacb6402a74dce78,12,38),(0x48a29d3693b91728,13,29),(0x16b2d1210e29d73c8,13,34),(0x188b3e352f46cd96,13,51),(0xdfa2e1c7d927475e,13,58),(0xb02c7d882dd9392,14,43),(0x42a3923716d6996,14,51),(0x5cb319c683442dc,14,58),(0x31481d336ab578e8,15,29),(0xb7e9736181fa6304,15,36),(0x27a8d09d939d9e6a,15,58),(0x645216278378e56,16,43),(0x7b2dfa33e4b54936,16,55),(0x34aa4f4610a2006,17,58),(0x5f204a065346201c,18,18),(0x51c6cc2b4575c128,18,24),(0x86fdfbbe65a6d46,18,43),(0x8c0a4ac33f31f54,18,45),(0x6bbc8fe3a02acab0,18,50),(0x2cefdb2166a40f8,20,43),(0xc01bffabfea2784,20,56),(0x1363531d34940d55c,22,36),(0x9ec550fd9a2ae56,22,43),(0x7f6729a28103974,22,50),(0xce3b0ad7e025a7a2,22,54),(0x846fb4a8805c194,22,55),(0x46a892eabb2edd26,22,56),(0xfb0e78666e83070,22,58),(0x40d00737e6d2a4ac,24,24),(0x1bf5d967fb2489f4,24,29),(0x4ca9f8c03eeba6ac,24,34),(0x1332618d69f004400,24,36),(0x12f9bcda3b33b162,24,43),(0x28468df97f21e51a,24,48),(0x3dc80b536412d3ba,24,50),(0x4e684ef4391e36,24,53),(0x1077697f64937a6bc,24,54),(0x2c25033efc787dd4,24,57),(0x166dbc17db183a5c,25,51),(0x24da2dcfebae1ab8,26,29),(0x932304433a0a327c,26,34),(0xc9cb71e3a8eae550,26,36),(0x579d76b752c65d2a,26,51),(0xa07df9c2fb15bcc,27,34),(0x365ca6b81c51e2cc,27,56),(0x213100c97efe2a3c,28,36),(0x9ae1145d974c37e,29,43),(0x1163ddab511c88a2,29,49),(0x7d2dc7d898d5f6f4,29,53),(0x9244fe336ae34b12,29,56),(0x2d9b936bf5910fb0,29,58),(0x5e4bb62f6e84e90c,31,34),(0xc9cb71e3a8eae550,31,36),(0x5e6f0374022ca2,31,43),(0x273292bb87881e0c,33,36),(0x1a7b85ce9320ea86,33,58),(0x422110ea0d38200,34,41),(0x6753aa6db4a7b200,34,46),(0xc79263f759f15090,35,51),(0x20ec3f9037665724a,36,55),(0x285c0adeae32a3e,38,58),(0xd608ef1a4583d5,39,58),(0x152a96334fde1ab3,43,57),(0xa0abb9980c3cc12,43,58),(0x7997fff42997ff0c,45,51),(0x56db1733285928bb,45,56),(0xd91c9fffc8033230,48,50),(0x997e08bb29f241f3,50,50),(0x74284a94c54b2bc,51,54),(0x1a109b13b4422eb15,53,57),(0x23d9b1dd90e26a77,54,57),(0x889f0750e390a746,55,57),(0x2038e61fa200d1618,57,58)]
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
theorem conclusion : AffineWireTree.Solves t3650 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3650

namespace W113Vega13.C04.N3652
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3652
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3652.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x13ad55c9fe6159a7,0x1001120111100,[.raw 2 0x1f5f55f 24 0x12a0229032614210a1f1e1a66180a140a12029813013902]⟩,⟨2,0xd6a1b312ffcecbd,0x111021000011,[.raw 2 0x357dff5 21 0x12c0214391435012b101802170a0f280c28002d11]⟩,⟨2,0x9f49a2f8489cce0,0x1120111100,[.raw 2 0x3f5f55f 33 0x1963a1938012b012919286422281f0a1e1e1d0a1c0a1b641802ac190139020c04]⟩,⟨2,0x17735fa678b5e3d,0x1001120110100,[.raw 2 0x1f5f5df 25 0x3238012b012932220a1d32180a0f1e0e320064130139020304]⟩,⟨2,0xdb5d99b503fb7c4,0x111012000111,[.raw 2 0x3577fd5 28 0x323a322e232c022b061e1a1c1a1b061a2e0e060d01d7150135020c04]⟩,⟨2,0x99c61f3ed62455,0x111012001111,[.raw 2 0x3577f55 21 0x53a052d0221021f02160212020e0a0f0138020c04]⟩,⟨2,0x17180fb6335deb0e,0x1011010200110,[.raw 2 0x1d77fd7 19 0x19361933022b012a01263222320d0131020004]⟩,⟨2,0x153bc1403a86692,0x1111012000111,[.raw 2 0x1577fd5 27 0x12a0329012703261e210a1f1e1a0a160a1201880e02d415013502]⟩,⟨2,0x12a3084da0bf2e72,0x1000120111100,[.raw 2 0x1fdf55f 21 0x14391435012b101802170a0f280c28002d11012c02]⟩,⟨2,0xb6ffcc9fd8e907d,0x11010200110,[.raw 2 0x3d77fd7 48 0x323a3237193619331932322d032b032a64227d13373905383235052e022b0a240221021a02163012160f6e0c5a00731b]⟩,⟨2,0x4733e7a87660f63,0x11010200111,[.raw 2 0x3d77fd5 37 0x2933a7d390196377d3601af320b2b102a02de22321d32160a0e02ac0004bf190131020c04]⟩,⟨2,0x105b53b1def2f261,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x75489b1bb381098,0x1102111000,[.raw 2 0x3f5f57f 25 0xa37193505330f320f2d012b061c0a180c122d13012e020c04]⟩,⟨2,0x2cefd1dea7b16653,0x110101020011,[.raw 2 0x35ddff5 29 0x1e390f380f36012b1e240821121d02130412060f1e0c4117013a020c04]⟩,⟨2,0x5e3c930dd33d39c,0x10010201111,[.raw 2 0x3df7f55 49 0x193a55390a3823372835022b32220e1f041a2c1604120a0f500001871b0a3405330a22021d021802120211020e0a0c0f13]⟩,⟨2,0xcec115ce357f9a1,0x1101210001,[.raw 2 0x3f5ddfd 21 0x13802090200061939012b01263222320c3203190d]⟩,⟨2,0x1126fc0b66f72b1e,0x101101210000,[.raw 2 0x375ddff 33 0x134020904373905383235052e022b0a240221021a30160212160f6e0c5a00731b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3652.length) := [(0x928a3c5c144ead9e,0,24),(0xafdbdab3da08526,0,26),(0xc037a70e8bad6a4,3,16),(0xb91d8de28d4888,9,42),(0x1571245a4f98d1b3b,9,56),(0x499edab5a58ba2cc,11,14),(0x53de1b5e0b704430,11,16),(0x2a1062f262909ea2,12,13),(0x5633690d7216b3f,12,43),(0x3bf552a9c7428cc,13,22),(0x1ecf3dae384c8882,13,29),(0x8e6de27d070ce9a,14,14),(0xf36a86d4a1cb14c,14,16),(0xb9f7be97f0ad244,14,31),(0x44c2bda1ad64ab0,14,43),(0x5bc8722af071acd,14,45),(0x6bba42ce7d74fc1b,14,57),(0x9121d40913318d2,15,16),(0x57835e9c40b32246,15,36),(0x1338c3e7dac48aa,16,22),(0x2166ca2007d08748,16,29),(0x368f5a7ab2f0f56,16,43),(0x4ad8126c0c0d8ca4,16,55),(0x2ad79c996176f082,18,18),(0xf69a71290a8d40a,18,24),(0x1508e06a5c7acf26,18,29),(0x1ba211cd69cd723,18,43),(0x3df1c6551432611c,18,45),(0x150be2890a6b2713,18,50),(0x1390da7a69f18f26,18,51),(0x5c478a55dfd65b6,19,34),(0xafdc584a98aa844,20,34),(0x39e537373f48e91,20,43),(0x4f2346cc5aa777b5,20,51),(0x1d84ad71ff4bdbe0,20,55),(0x30a450641ef2f911,20,57),(0xd3b08a71118864a,22,24),(0x72ba193859ee652e,22,36),(0x4b02740d93cbf31,22,43),(0x86f812589533b9a7,22,54),(0xb86b5fa3bee0018d,22,57),(0x3530c799cb13efa8,24,24),(0xa32d842a77a3772,24,26),(0xe6ad734f511a8c6,24,34),(0xb50b7c92aa37fe,24,43),(0x4d0f66b1e5dd8cb8,24,57),(0x12c643b620ec30e0,26,34),(0x111200e088300304,27,45),(0x3355b182349c135,27,52),(0x1fcf3feb1d6a7110,27,55),(0x25ba80b0c55e035e,27,56),(0x441804ed9ae9b73e,27,57),(0xa151b9d9758e9ee,29,35),(0x93068607af5a0ff,29,43),(0x350e8aab2602e087,29,51),(0x47866ee8cf4d42b2,29,53),(0x7856ebe8e498189e,29,54),(0x423609b228139dde,29,55),(0x112b84b29f47cecc,29,56),(0x68e5f1de25f41d45,29,57),(0x79a55c34ec0751,31,43),(0x200f9463f7c9c353,31,55),(0x2c0f5caeae067d0a,31,57),(0x56dbbfde067cc618,33,36),(0x27a667e4220f605,34,39),(0x620751bd666f6,34,41),(0xe3c8a3d3aed700f,36,38),(0x21421aff84f441c89,36,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t3652 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3652

namespace W113Vega13.C04.N3653
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3653
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3653.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x8794dd92427884a5be6c18,0x1001120111100,[.raw 2 0x1f5f55f 24 0x12a0229032614210a1f1e1a66180a140a12029813013902]⟩,⟨2,0x48f86b230a6ee2d64b8c40e,0x1001102111100,[.raw 2 0x1f5f55f 23 0x19371e2f012b022102180a1702150c110a0e3c13013902]⟩,⟨2,0x117cf35c911ce4057e9148a,0x1021100111100,[.raw 2 0x1f5f55f 10 0x137020c020906013902]⟩,⟨2,0x56c1968ab0690342c66179c,0x1000120111100,[.raw 2 0x1fdf55f 21 0x14391435012b101802170a0f280c28002d11012c02]⟩,⟨2,0xd045d449b488e97af3e26c,0x1120100111100,[.raw 2 0x17df55f 10 0x137020c020b06013202]⟩,⟨2,0x36b4b021bfb354fe1208292,0x110021000011,[.raw 2 0x35fdff5 24 0x13902012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x4b1734d753baa1941155cda,0x1111012000111,[.raw 2 0x1577fd5 27 0x12a0329012703261e210a1f1e1a0a160a1201880e02d415013502]⟩,⟨2,0x24c230b44d265af9786dbbc,0x11021000011,[.raw 2 0x3d7dff5 27 0x132025f390a34042b041f041a2a182a1202102c0f020e020d7317]⟩,⟨2,0x44d3c55a99bc901c6a9bb2c,0x1011010200111,[.raw 2 0x1d77fd5 11 0x1936012b012a1907013102]⟩,⟨2,0x16df8e070e5f3e1b71177be,0x1001120110100,[.raw 2 0x1f5f5df 25 0x3238012b012932220a1d32180a0f1e0e320064130139020304]⟩,⟨2,0x5d3dd58776e8f4d62f09216,0x110012000011,[.raw 2 0x35f7ff5 23 0x1390219371e2f012b022102180a1702150c110a0e3c13]⟩,⟨2,0x1f8c860908a6de26654fdf4,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0xf7819aed9e8038c9845d78,0x1111012000110,[.raw 2 0x1577fd7 26 0x1933192d072b052707260a110a10500e3c0d02f7130135020004]⟩,⟨2,0x37b0b56eb4adef23eb32a9c,0x1011010200110,[.raw 2 0x1d77fd7 19 0x19361933022b012a01263222320d0131020004]⟩,⟨2,0x2521c4cf2a0aec5895a8ea,0x1000102111100,[.raw 2 0x1fdf55f 25 0x19375035022b061804170a120a0f1a0e500c1e004115012c02]⟩,⟨2,0x22740c55ad6bd06cd80c590,0x120011000011,[.raw 2 0x37f5ff5 10 0x139020137020c020906]⟩,⟨2,0x14e40f10126e3e98ce6fcfa,0x1111201000011,[.raw 2 0x157dff5 25 0x13a02090437391e3705341931012b021f021a221832003c13]⟩,⟨2,0xba01b23dda55948f3d6828,0x1010010200111,[.raw 2 0x1df7fd5 58 0x53a1e3919380a370536012b1e2206180a16040f080e320c2800281b06a03105d52d1b2b0227141d02ac1c0a1b1e1a02a21802981214110c8e17]⟩,⟨2,0x66c7a22534f84c6ea48084,0x1110010200110,[.raw 2 0x15f7fd7 15 0x1939012b01263222320c190b012802]⟩,⟨2,0x44f24db82bb0f5e2cbd13e,0x1000102111101,[.raw 2 0x1fdf55d 26 0x19375035022b061804170a120a0f1a0e500c01a0004115012d02]⟩,⟨2,0x13784bc162c9070e543921e,0x1101211001,[.raw 2 0x3f5dd7d 15 0x128021939012b01263222320c190b]⟩,⟨2,0x2985f14bd60e44d6a5f4ed4,0x110101210000,[.raw 2 0x35dddff 43 0x1e3a3c371e365a341e2d01290a200c0e731103a939112b012a01270a1f1e1a01aa1801b41601b41203f413]⟩,⟨2,0x48437182598368e3429da22,0x100101210001,[.raw 2 0x37dddfd 13 0x1340200041936012b01271907]⟩,⟨2,0x5fd7af0cb9cd632b208d832,0x1110101000021,[.raw 2 0x15ddffd 29 0x13a024b394b374b3101a02d062b0420041e041d1e1c661a401801f517]⟩,⟨2,0xdfc4b23afcf7638ef5d52a,0x1110101001021,[.raw 2 0x15ddf7d 28 0x13a02030419377d3601963401af2c0c2b01290126141a3c1801af13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3653.length) := [(0x103cd8ea039e31cabdd07ee,0,42),(0x19970129d3395ea2c411be,3,39),(0x8d3d963b0ae9b99dbfd82a,3,41),(0x1f31e7b780b168b155a2ee0,13,29),(0x13b57c5f1d2eb62da1f97e8,13,43),(0x80215b63f7a2443009c18c2,13,54),(0x9ef99be1d142069fba3568,14,18),(0xbab177904e9b6ee9d4d9c66,14,57),(0x5a0919caef449031588cce0,15,15),(0x34620f0a28a260a374b4210,15,31),(0xac1857c83dbc7a9432a49a,15,43),(0x2ac9151cab86d80a6e77d82,15,58),(0x3938831e9840d0c9295f7a8,16,29),(0xf08f6f7db92086f6202db6,16,43),(0x8fbdd3b247cdb4bbe6328bc,16,54),(0x98ec8e6b63cd2de85df9e24,17,18),(0x21ef199a9342704ef3ecaac,17,43),(0x583787d862c29d41c0d8db0,18,18),(0x4d9c5f939d4c1c7acae89fe,18,52),(0x819ad41415b33fd23ddf864,20,24),(0x3fe8fc1f3702642166768e,20,43),(0x4a39a92bd793e7e8cd0bda8,20,50),(0x89a9cd2597af5dc47c8c2ec,20,55),(0x13a57ca7ef85882fc9ec828,21,24),(0xb23938cd25ee79ddf14a5c,22,26),(0x9e81c912cd4827f1c90cc2,22,43),(0x550154fc6f75fa238e558d2,22,51),(0x91d908c297568a24185fec,23,24),(0x53d1f07b469e45b1581cc44,24,24),(0xb14afdd537269021c05b00,24,41),(0x248a9eee1c4c7e5efe2e74,24,42),(0xc839a3d0196d4d7eed2af6,24,43),(0x177f4dda0a9baaa467e3042,25,50),(0x117cd934c8f10294dc04e10,26,43),(0x2a72354d298164de439b6df6,26,54),(0x1c79346fd45e01f0d26b8592,26,58),(0x33ce17cf2bb71c8ff76ceb74,27,57),(0x98ccaed9f4f28b09e8b0e16,27,58),(0x7e36392fc317d423fef4a6c,28,45),(0xb2f38ba1c0f968f60e656fc,28,52),(0x66eb795eaeb85c87cabbfe,28,56),(0xb6b833cac49e2cffecfe58,29,41),(0x189e12be22fcb1e6563bc35c,29,53),(0x5576f4b8dc4da8dce19cf6c,30,55),(0x1c62bb0fd60842946908ee46,31,55),(0x10ef2a60e9f20c9ed0947432,32,55),(0x1df2bee903b66eef69df540,33,34),(0x9fe794d73cd579805b22d0c,33,58),(0x2fcf9d52a1c9fc4e7af37a8,34,38),(0x6d8aa89d7c7c2fa52176a2,34,41),(0x1001fa64728d258a4141684,34,42),(0x12fb166c7b679edbfe53132,38,56),(0x165f6f7aefc7ce9032f1943,38,58),(0x5557ee7be40a661d35904,39,43),(0x3b6ef7629f41a881ed8235,39,45),(0xaf67d4154e2a23af7a37c5,39,50),(0x16143dd9e3a1d9d2f0041d,41,43),(0x1983da9dc8934b0bf07bbd4,41,54),(0xb202983576c69596593cf1,41,55),(0x10ca42c82cf24d1a33a449,42,43),(0xca45d25f5d23fce787883e,42,55),(0x17a1624fe774d6647b2927,42,56),(0x12d6c30e8281e55cb808c6e,42,58),(0xe3c30a0118921f6790e4d,43,43),(0xb4bd3ab04d9437b0c2b61e,43,58),(0xa1afe696b6a095488182a7a,50,51),(0x26a466d83e82aab935a9aba,55,56)]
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
theorem conclusion : AffineWireTree.Solves t3653 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3653

namespace W113Vega13.C04.N3656
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3656
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3656.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x22aa5,0x1100102111100,[.raw 2 0x17df55f 29 0x1af35072b0421021f041902154812061102104a0f460e01be17013202]⟩,⟨2,0x4711c,0x101001020011,[.raw 2 0x377dff5 27 0x1370237353730022b0221021d1618021602152e0f5a0a64006e17]⟩,⟨2,0x275a6,0x1102111000,[.raw 2 0x3f5f57f 21 0x53705360a350533041c041802160f0f012e020c04]⟩,⟨2,9997,0x100102111100,[.raw 2 0x37df55f 25 0x5341931192e012b0c20021f021a0a180a1202113c15013002]⟩,⟨2,37074,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x18ca2,0x1110012000111,[.raw 2 0x15f7fd5 21 0x12e020c04053705360a350533041c041802160f0f]⟩,⟨2,54667,0x1010110121100,[.raw 2 0x1dd775f 27 0x37353730022b0221021d1618021602152e0f5a0a64006e17013702]⟩,⟨2,17474,0x1111012000110,[.raw 2 0x1577fd7 26 0x1933192d072b052707260a110a10500e3c0d02f7130135020004]⟩,⟨2,9632,0x1111012000111,[.raw 2 0x1577fd5 27 0x12a0329012703261e210a1f1e1a0a160a1201880e02d415013502]⟩,⟨2,0x1bdd9,0x1011010200110,[.raw 2 0x1d77fd7 33 0x293330b2b062606a0220a1d32180a163c150a0f320e01c80a04a6170131020004]⟩,⟨2,18806,0x1011010200111,[.raw 2 0x1d77fd5 27 0x1930012b6422021d0a1802160c15020f0a0e280a32005017013102]⟩,⟨2,42396,0x1010110101120,[.raw 2 0x1dd775f 31 0x7d357d30062b012901c8241421141732160a153c1446103c0f03a919013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3656.length) := [(10204,0,0),(795,0,1),(823,0,2),(97643,0,3),(911,0,4),(963,0,5),(925,0,6),(960,0,7),(910,0,8),(954,0,9),(913,0,10),(0x828d4b,0,11),(0x71e197,0,12),(0x1a0cc,0,13),(72213,0,14),(0x107228,0,15),(0x7b3e6,0,18),(0xb15a6,0,24),(0x623e1,0,31),(0x2a88f,0,33),(629,1,1),(398,1,2),(835,1,3),(810,1,4),(601,1,5),(826,1,6),(1244,1,7),(788,1,8),(1319,1,9),(338,1,10),(1198,1,11),(1233,1,12),(733,2,2),(731,2,3),(1174,2,4),(1188,2,5),(986,2,6),(665,2,7),(1256,2,8),(308,2,9),(1643,2,10),(582,2,11),(467,2,12),(3550,3,3),(814,3,4),(783,3,5),(849,3,6),(1281,3,7),(1102,3,8),(1309,3,9),(1082,3,10),(426,3,11),(0x431f71,3,12),(0x8e8c8,3,18),(0x6b4b1,3,22),(0x566fc,3,28),(0xc4ebd,3,32),(0x2a885f,3,34),(0xa4bd2,3,53),(0x1ba7a4,3,54),(454,4,4),(1004,4,5),(914,4,6),(749,4,7),(964,4,8),(737,4,9),(1134,4,10),(685,4,11),(691,4,12),(515,5,5),(937,5,6),(835,5,7),(1066,5,8),(675,5,9),(1374,5,10),(695,5,11),(572,5,12),(453,6,6),(898,6,7),(936,6,8),(888,6,9),(1026,6,10),(820,6,11),(769,6,12),(459,7,7),(589,7,8),(1056,7,9),(472,7,10),(1221,7,11),(1466,7,12),(449,8,8),(543,8,9),(1172,8,10),(865,8,11),(873,8,12),(633,9,9),(212,9,10),(1429,9,11),(1585,9,12),(838,10,10),(592,10,11),(541,10,12),(0xe7192,10,15),(0x1c91b,10,43),(0xf7011,10,56),(351,11,11),(737,11,12),(381,12,12),(0xe6f4b,12,14),(0x81ed5,12,18),(0x14d325,12,24),(0x50626,12,43),(0xd5830,12,53),(0x3c5945,12,55),(0x26793,14,15),(91073,14,34),(0xc6e6e,14,36),(68775,15,24),(27258,15,28),(53801,15,32),(16562,15,43),(56346,15,54),(95746,18,24),(0x159b43,18,34),(0x73de1,18,53),(60495,18,54),(0x4fefd,22,24),(23741,22,34),(0x6b4ae,22,36),(12552,22,43),(0xbe709,22,50),(0xe30ea,22,55),(5062,24,32),(0x96baa,24,35),(17879,24,46),(0x956ad,24,49),(60683,24,52),(6825,24,53),(7452,24,54),(0xd1cc1,28,34),(0xca720,29,50),(0x912f6,29,53),(0x1e5be,29,55),(15950,29,56),(0x4d924,32,54),(0x2d502,33,54),(17645,33,56),(0x29bf9,34,43),(0xa9b65,34,54),(16772,36,43),(0x130af0,36,56),(56621,43,51),(58468,43,54),(82946,43,56),(0x103a6c,48,55),(0x63233,50,56),(0x1ae1c,53,54),(0x766fa,53,56),(0x231824,54,55),(0x177d70,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(772,![0,2,-17,-6,-30,37,20,-34,1,6,-18,-40,13]),(377,![0,31,-34,-2,-13,-21,-5,19,-16,32,-40,17,21]),(953,![0,4,8,40,3,7,5,-23,-14,-23,-7,26,31]),(0x2ca0f,![0,1,-2,2,3,1,-1,-3,0,0,-1,0,-4])]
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
theorem conclusion : AffineWireTree.Solves t3656 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3656

namespace W113Vega13.C04.N3658
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3658
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3658.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x2fe437ce32dce87c9a206b0,0x11012000011,[.raw 2 0x3d77ff5 30 0x132020a386935142e052b021f0417021534120a110210320f260e018c19]⟩,⟨2,0x2a38964596940507ae241fc,0x1110012000111,[.raw 2 0x15f7fd5 21 0x12e020c04053705360a350533041c041802160f0f]⟩,⟨2,0x16d2619598619ded97de84e,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x1a9347e11c379e3a704f59c,0x1100102111100,[.raw 2 0x17df55f 30 0xa386935142e052b021f0417021534120a110210320f260e018c19013202]⟩,⟨2,0x65b4a5af0e6d84fff9f3534,0x101001020011,[.raw 2 0x377dff5 27 0x137020a380a3205281424022102200818041602150c0f0a002317]⟩,⟨2,0x191496c980a1e5d53395918,0x101001010021,[.raw 2 0x377ddfd 41 0x137020687380687352f2b102a10290bdc240a2102b61f02c01704ec1604ec1403d61003d60f1ea31b]⟩,⟨2,0x18a7a95cdceae5dbe771b6,0x100102111101,[.raw 2 0x37df55d 25 0x5341431192e012b0c20021f021a0a180c1264003715013302]⟩,⟨2,0x19cd905f67252a0156ca2ee,0x1100100111120,[.raw 2 0x17df55f 32 0x1e383c371935072b1e240a2202210e1d141a08183c1232102a0f01b41b013202]⟩,⟨2,0x14743d30ec6deec9af6aa28,0x1101211000,[.raw 2 0x3f5dd7f 23 0x53705360a350533041c041802160f0f012e0222020c06]⟩,⟨2,0x17e1dc26abf7c519be3737e,0x100102111001,[.raw 2 0x37df57d 13 0x1310200041930012b01261907]⟩,⟨2,0x118250497e5b4ae1494ed14,0x100101211000,[.raw 2 0x37ddd7f 31 0x1310219381932012b012a0196220a1d1418141614150a0f140e6400019619]⟩,⟨2,0x124d1df181ee5a790a3b95e,0x1211010001111,[.raw 2 0x1d77f55 6 0x13902013402]⟩,⟨2,0x8aa53dbb78aa3c172f3ed4,0x1111010200110,[.raw 2 0x1577fd7 32 0x1938322d0b2b0a270b2609e2220a180a110a10018c0e640d04f1170135020004]⟩,⟨2,0xf89d1fcf79078f1542ce8,0x1111010002111,[.raw 2 0x1577fd5 6 0x13902013502]⟩,⟨2,0x5491920465fd4f2bbea6d6,0x1011010200110,[.raw 2 0x1d77fd7 29 0x14380a320a2d012b012a01263c2208180a16020e020d37170131020004]⟩,⟨2,0x1762ba71f3bbd187e1f1fdc,0x1011010201110,[.raw 2 0x1d77f57 37 0x2c538193102de2d0d2b0b270c26781c6e1a018c18039a160a110182100a94190134020004]⟩,⟨2,0x7ea7c8cecd927cb7b13a3a,0x1011010201111,[.raw 2 0x1d77f55 25 0x12a0329012703261e210a1f1e1a0192160a1202d413013402]⟩,⟨2,0xa0648dcc79df0c9bfbed4c,0x1010110101120,[.raw 2 0x1dd775f 41 0x687380687352f2b102a10290bdc240a2102b61f02c01704ec1604ec1403d61003d60f1ea31b013702]⟩,⟨2,0x14916fe1948115ab84b1a4c,0x1110001020010,[.raw 2 0x15fdff7 21 0x138020b04053705320a220220021f061814000a0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3658.length) := [(0x1768552e41b0b24d77e6d680,0,15),(0xfea663523df7a837fee474,0,30),(0x28575a48131116b8b43ada8,0,38),(0x5b9f008c541b69ff69a816e,0,41),(0xa496cc645d193e7c79102e,0,42),(0x1401d3928e2b70b173c4f70,0,43),(0x297c70d8ddf98e850678ba,3,42),(0x29335189320aea70730ff22,13,55),(0x126018f52d41caea3b3dc2c,13,56),(0x4626b156455cee206b5a86c,14,31),(0x7cf4f38a1997336c088acc,14,43),(0x74bf9cd48f2784f60cd5d34,14,56),(0x7eca32b942a90e925e48420,15,32),(0x8cce41185c289f38304dbc,15,33),(0x5f490cf7b82706c9ea6cbe6,15,57),(0x9962ba35fa97d640aed770,16,18),(0xf2565670e2c59c87823d2c,16,28),(0x264f7b79a7614d757a62ad8,17,56),(0x82d0b9e80c10accdc86f130,18,18),(0x17e0078d97264296a9196cc,18,43),(0x131ccd842f50cca9facf0fe,18,53),(0x13155707d5a4c09c2710ace,19,56),(0x6b02909d93d8bcb4b61448,21,54),(0x56ea4b23a5f809e0a1fb0c,22,22),(0x3d63b246b7e5f348f2ef7e8,23,34),(0xfb8f688a1f5c899b83bdfe,23,54),(0x1c95819a85611bb5eeb8cf8,24,24),(0x265934bdbc4fd70374c02c0,24,25),(0x96d6f7271fd67d06c94030,24,42),(0x133605f103b2c8ff4a602ee,24,45),(0x8ea336c5d8a739b9373c004,24,51),(0x407d9874bdb4f275e1363d0,25,56),(0x30cb357bd21cd2093b97c86,26,54),(0x8b2cf377f32ad1ed01aac4c,26,57),(0x3780137ac7684912a2f6b8,27,34),(0x133dd9a5f74c7a7642429ca2,28,53),(0x115d776477b3743bb02000,29,34),(0x1b71327cdf8e8384389718,29,43),(0x9e510e790ea83b3410293ee,29,45),(0x12b81098c7405e942792136,29,46),(0x415d58e1bb5e9c255741f30,29,50),(0x12ed9031aebd2f69f42bb04,29,52),(0x61595afd8de42182d021418,29,53),(0x4eba01b6a679774b5834d36,29,55),(0x599c90dba5251a3439f09f6,30,54),(0xd43196755c4d86b62f733c,30,57),(0x7383b880e0e679dac668fc0,31,57),(0x3b0cfcb75b91833b32647ec,32,54),(0x78f98ced166b079895cec04,33,34),(0x68aa75959e99fe002b29e8e,33,54),(0x37944fbfcf11eb83cb65a80,33,57),(0x2eedeecd5f260573b261c86,34,39),(0x9f4ad3c7c6538446bddcdc,34,41),(0x3b26cfa15e8546adb97e2d4,34,43),(0x6520c435bb177ad9040c9e,36,38),(0x6c5ccced03b28ef09e7c54,38,54),(0x100fc358153eff6763bef38,39,54),(0x1141328a28724b31e044c76,39,56),(0x7727c4dd5ebaea304a92d,41,50),(0x3bfdf67b819e767f4ab09d,41,54),(0x879a09165e6ae64fa088c8,41,55),(0xe3dc32520b29a7cc243f95,41,57),(0x14989eb5a168a5642c2a2a6,42,50),(0x8036868d707ef31f5b14f,42,57),(0x7feab7b71c30df8cc4a2,43,43),(0x1acd7ff1353788450c3684,43,48),(0x37622c2a50dc2059e72f7f,43,50),(0x14a4b0e5c00316a11fdbbf2,43,54),(0x587973f9334301dcf61a79,43,55),(0xaca217552239022b072b75,43,56),(0xd5bcd1480870c610d44a111,45,50),(0x294a166740dca8c6e031ee9,50,50),(0x386ddbb30f0789942808b8d,55,56)]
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
theorem conclusion : AffineWireTree.Solves t3658 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3658

namespace W113Vega13.C04.N3660
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3660
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3660.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x8c8642796d24e2,0x111021000010,[.raw 2 0x357dff7 8 0x12d02013a022404]⟩,⟨2,0x7034840f5e68e8,0x1100102111100,[.raw 2 0x17df55f 30 0xa386935142e052b021f0417021534120a110210320f260e018c19013202]⟩,⟨2,0x90eaf34f577af4,0x101001020011,[.raw 2 0x377dff5 17 0x1370205390530022102180216040f0a0d]⟩,⟨2,0x5f53ff92ec4748,0x1000120111101,[.raw 2 0x1fdf55d 8 0x13a022404012d02]⟩,⟨2,0x3911768053cfb6,0x1102111000,[.raw 2 0x3f5f57f 21 0x53705360a350533041c041802160f0f012e020c04]⟩,⟨2,0xe9ea865290102,0x1101211000,[.raw 2 0x3f5dd7f 23 0x53705360a350533041c041802160f0f012e0222020c06]⟩,⟨2,0x2a1a3c6ec9322c,0x101001010021,[.raw 2 0x377ddfd 41 0x13702068739068738252b062a062907b624782102b61f03ae1704ec1604ec1405a81002f20f1ea31b]⟩,⟨2,0x230d8df96053a4,0x100102111100,[.raw 2 0x37df55f 21 0x193a1e341931012b0c200c1f021a0c115511013002]⟩,⟨2,0x321e962ca96e72,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x715490b6ee50d0,0x1110012000111,[.raw 2 0x15f7fd5 21 0x12e020c04053705360a350533041c041802160f0f]⟩,⟨2,0x98c1edfe6b158,0x100102110100,[.raw 2 0x37df5df 27 0x4b3a193932364b34012b012a14200a1d0a0f0a0e7d150130020304]⟩,⟨2,0x8128851c5dcfb4,0x110101010021,[.raw 2 0x35dddfd 31 0x53805340a240a220221021f041d020d0a001413013a01360133022202030a]⟩,⟨2,0x494bf4229d98c,0x100102111101,[.raw 2 0x37df55d 29 0x2ac3a02ac340b2b012a0a217820781f0a1a781204a60004d815013302]⟩,⟨2,0x746c8afb424fbe,0x1110121100,[.raw 2 0x3f5775f 21 0x53705320a220220021f06180a0d0138020b020006]⟩,⟨2,0x47a3ccbc82d692,0x100101210001,[.raw 2 0x37dddfd 37 0x13402000402c538193102de2d0d2b0b270c26781c6e1a018c18039a160a110182100a9419]⟩,⟨2,0x46d0596d61f5fa,0x1111010200110,[.raw 2 0x1577fd7 32 0x1938322d0b2b0a270b2609e2220a180a110a10018c0e640d04f1170135020004]⟩,⟨2,0x44bf7b0913146a,0x1011010201111,[.raw 2 0x1d77f55 25 0x12a0329012703261e210a1f1e1a0192160a1202d413013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3660.length) := [(0x83ca706b2284368,0,15),(0x75003a84351edc,0,24),(0x5c300673e0dfed0,0,29),(0x5ee642ced15dcf0,3,15),(0x13aa91ff453aba8,3,17),(0x1db42ebab148370,3,18),(0x36dd61e490414fc,3,28),(0x5f7934bf02ed70,3,33),(0x100f7da4fe7cb92,3,43),(0x2971e867f98ef8c,9,45),(0x12f1b86345ef776,9,50),(0x2e9f1719a71de02,9,53),(0x8cf203ae0cde9bc,10,15),(0xc76fddc1675954,10,32),(0x180229f3d3cb88,10,38),(0xa7cf4d819f1d3e,10,57),(0x1f3108e314a45c4,11,18),(0x29680431200758,11,43),(0x6090d1a077d3da8,11,55),(0x29eb782b426cafc,12,18),(0x16bf01b15649eec,12,43),(0xb84c0ebe6cf2c4,12,58),(0x5f7934bf02ed70,14,34),(0x60438347bec9cc,14,44),(0x6c4e5f383576b6,14,50),(0x91154477835294,15,15),(0x98b43aead7688,15,28),(0xf48cc0dc5dbb0e,15,54),(0x315ec0b9f682f18,17,34),(0x8915726e919bc0,18,18),(0x2d777a8b746dee2,18,56),(0x5d9e0353de46d0,22,24),(0x1bde48b8c52e674,22,34),(0xbbce039b64086a,22,45),(0x18abe64fe85d448,22,50),(0xa3bfd4f56f1f8e,22,51),(0x5ecc8c4e0c6a4c,22,54),(0x9ef28d35e24286,22,57),(0x3fcfd236f43a30,24,24),(0x1f8e16cf01b0cc,24,31),(0xfd535c302d8bb4,24,34),(0x33fc2fdd6eba6c,24,36),(0x326e4d622fb500c,24,57),(0x8c8d09413bdba2,24,58),(0xb442f64e497848,27,54),(0x4dabb5ece350c,28,28),(0x48c41bc860cdd4c,28,34),(0xc9cc90f58746d8,28,45),(0x9a489eeca092d6,28,51),(0x28131e947a88d16,28,53),(0x932bba0bca8832,28,54),(0xfbd000ee0d0154,29,34),(0x39e93d47cea1bf0,29,36),(0x23bed5fc48c56,29,46),(0x1b5d620b6c0f882,29,50),(0x4a0a3ca522e5f8,29,53),(0x24d142598aa267c,29,55),(0xaa2f5ccff5f054,29,56),(0xfffcd285053516,29,57),(0x1e4037dba48294,30,54),(0x2f6ecbf5f354abc,32,54),(0x1cda45d4804a68,34,38),(0xee1585c4e69f42,34,43),(0x2106e61f4087b0,36,43),(0x960e00467c66d,38,51),(0x3c072ffdc3e763,38,54),(0x21a0196c56f224,43,44),(0x1b0f896034e1c4,43,51),(0x48f2e1fc7fe401,43,54),(0x1531b0d36d5969f,45,45),(0x20da75d3c9166ee,45,54),(0x170961062266653,45,56),(0xa126aadcd44b31,51,56)]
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
theorem conclusion : AffineWireTree.Solves t3660 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3660

namespace W113Vega13.C04.N3661
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3661
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3661.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x30dbe811cadd37523d8,0x11012000011,[.raw 2 0x3d77ff5 30 0x132020a386935142e052b021f0417021534120a110210320f260e018c19]⟩,⟨2,0xe9429349af929c1170,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x305de3461895a44bf64,0x1100102111100,[.raw 2 0x17df55f 30 0xa386935142e052b021f0417021534120a110210320f260e018c19013202]⟩,⟨2,0x2d2a5ed84244babecd8,0x1110012000111,[.raw 2 0x15f7fd5 21 0x12e020c04053705360a350533041c041802160f0f]⟩,⟨2,0x3fcef3fb409e483e1dc,0x110201000011,[.raw 2 0x35fdff5 26 0x13a020004012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x7ac354c6e2f07cba0,0x1000102111100,[.raw 2 0x1fdf55f 21 0x2835012b0a2008180217080e5a0c28002d11012c02]⟩,⟨2,0x2293c1ae546b209a654,0x1102111000,[.raw 2 0x3f5f57f 21 0x53705360a350533041c041802160f0f012e020c04]⟩,⟨2,0x26328878e775a8020f8,0x110201000010,[.raw 2 0x35fdff7 33 0x13a02032a1e210a1d0a1c0a1b281a7e181e170a160a121e0f0a0e03e00002ed1b]⟩,⟨2,0xc01a5dd12f57c9ae88,0x110101000020,[.raw 2 0x35ddfff 25 0x13a02012a0329012703261e210a1f01a61a0a160a1202d413]⟩,⟨2,0x157bce2c5133b5a2aec,0x102111101,[.raw 2 0x3fdf55d 22 0x2835012b0a2008180217080e0182002d0f012d020c04]⟩,⟨2,0xb6e7d6be2daf0c1ed8,0x102111001,[.raw 2 0x3fdf57d 29 0x1350200041938322d0b2b0a270b260a180a110a10018c0e640d04f115]⟩,⟨2,0x50c9981f76629d58348,0x100101210000,[.raw 2 0x37dddff 25 0x13402012a0329012703261e210a1f1e1a0192160a1202d413]⟩,⟨2,0x1332cbf039f147c07a0,0x101210001,[.raw 2 0x3fdddfd 19 0x1390200040537052d041602110210020f0a0d]⟩,⟨2,0x2ca43bce9c788378708,0x101001010021,[.raw 2 0x377ddfd 41 0x13702068739068738252b062a062907b624782102b61f03ae1704ec1604ec1405a81002f20f1ea31b]⟩,⟨2,0x5a3cf9e30839340983c,0x101001020011,[.raw 2 0x377dff5 17 0x1370205390530022102180216040f0a0d]⟩,⟨2,0xe7c34945bb77a2d4ac,0x1011012000110,[.raw 2 0x1d77fd7 13 0x1930012b012619070131020004]⟩,⟨2,0x14a94f342955d9dd36c,0x1011012000111,[.raw 2 0x1d77fd5 17 0x5390530022102180216040e0a0d013102]⟩,⟨2,0x252c4ec636940a52874,0x1001010111121,[.raw 2 0x1f7755d 25 0x12a0329012703261e210a1f01a61a0a160a1202d413013a02]⟩,⟨2,0x21b2f443ccef0f843c8,0x1010110101120,[.raw 2 0x1dd775f 41 0x68739068738252b062a062907b624782102b61f03ae1704ec1604ec1405a81002f20f1ea31b013702]⟩,⟨2,0x3216e3355f541b047ec,0x1011010200110,[.raw 2 0x1d77fd7 31 0x64383232322d052b042a0129052602ac2228183216140e0293170131020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3661.length) := [(0xfa9a0adaefe2970ca00,0,33),(0x415b9913be4de626688,0,38),(0xc956d4fa6ef0cad498,0,42),(0x1b1cde125775643e0a4,3,43),(0x15e9905889f5b785808,11,33),(0x2bd6bf4f87bee0b0706,11,43),(0x1ca5c3709e6b615b318,13,14),(0x13c0882e1dbb4080b56c,13,55),(0x497662c5cd8ee9b4770,14,15),(0x21c801d0f4301770d418,14,36),(0xf7badc86a04aa08bf78,14,46),(0x44fa0756e862529a7c4,14,56),(0x3fefd50a40853e73c7c,14,57),(0x24fafafefd0402b2b0c,15,15),(0x396ff791c2b63d33ca0,15,18),(0x552673fe4ab3dc09b50,15,22),(0x2ab6d91344ef4dca4f0,15,28),(0x411e0ca0270a6e820b8,15,32),(0x5c59dce0e2608a4a060,15,33),(0x889437c7bb7ffdc0814,17,56),(0xa630008446f751c9adc,18,18),(0x219568d3373722c7090,18,43),(0x3850dfa30e5f3bbb38c,18,55),(0x7e5d17b32bf311ddf0,18,56),(0x18df22b0b3f324fe74,21,58),(0x2afdeb04f0e398bc658,22,22),(0x77b82496ab352143098,22,24),(0x2b3d60b8fb26029aad8,22,26),(0x12c21aa4cf82cd63e80,22,34),(0x22eabd42763fe63e9c,22,41),(0x709a28519f7118c95c,22,43),(0xe8ce1ac80f083e09124,22,50),(0xd7d1b2ba5b7089c334,22,56),(0x21c5e7280cd3e89c1fc,23,58),(0xe7f9f841fd88739bb20,24,35),(0x12607785b07bdb09ccc,24,38),(0x2989a2fc3acb7b8d60,24,39),(0x4321a9def3e8a1fd68,24,42),(0x5c32fcd64c6bae30cc8,24,45),(0x4b7cd9da25d61392f28,24,57),(0x138eab898dcc6395ee0,26,56),(0x6807b0e70ec3d577fb0,27,58),(0xce2536d8af26d35300,28,31),(0xc04b4b3837c69ef17f8,28,34),(0xf508b3a223773cb8fd0,28,49),(0x13f1dc0052d6c0b1f028,28,53),(0x355492b19aa04c320dc,28,58),(0x5675070b41bb596e710,29,34),(0x264ebeb328d0bed9500,29,35),(0x6ea96e0f58e245ae39c,29,44),(0x1816b963d1d7ac1b4af8,29,50),(0x11132e03885dd40d880,29,55),(0x5434eeb7e91ebb0d410,30,58),(0x5afc820bface7a870c,32,43),(0x9a8c95f86aa421cb26,34,43),(0x117414b2d0cb222157e,35,43),(0x1355b85b8b2273d2f6c,38,54),(0x2c3475f6ae7ade4176,38,55),(0x161b390b4d5936b2dc,38,56),(0x1435b9b8f50ab4bfb6,39,56),(0x99dda1655bc61d63de,39,58),(0x27cb6ab4531ea1972,41,55),(0x1990d95cefdc80461e,43,43),(0x548a530884f06b3983,43,54),(0x28eae35ac7ff7b4dc62,43,58),(0x3afe01dd3334ce5ccd,50,50),(0x9c1fd8263f3986e33a,50,58),(0x52a746353bba323578,51,56),(0x4b986dc7e8c97a0da70,55,56)]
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
theorem conclusion : AffineWireTree.Solves t3661 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3661

namespace W113Vega13.C04.N3665
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3665
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3665.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x3e2cf,0x1100120111100,[.raw 2 0x17df55f 23 0x53a0a39053505310221021a0218020f020d0f13013202]⟩,⟨2,0x2fc10,0x11021000011,[.raw 2 0x3d7dff5 23 0x13202053a0a39053505310221021a0218020f020d0f13]⟩,⟨2,17639,0x120100111100,[.raw 2 0x37df55f 6 0x13802013002]⟩,⟨2,0x4d241,0x1001010201110,[.raw 2 0x1f77f57 35 0x553a23394b3528331e32052d032b32233222041a10180e125519013801340130020008]⟩,⟨2,11981,0x1011010200110,[.raw 2 0x1d77fd7 34 0x19397d38029333072b022604a6220a1d321814163c15280e0a0d03c2190131020004]⟩,⟨2,1686,0x1011010200111,[.raw 2 0x1d77fd5 29 0x53919382d30012b5a22021d0a1804160c15080e020d32005019013102]⟩,⟨2,0x19f60,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,9122,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c040135020904]⟩,⟨2,86996,0x1010110201100,[.raw 2 0x1dd7f5f 25 0x137022d342d2c022b50230e1d041c121a02131012020d5a15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3665.length) := [(824,0,0),(1599,0,1),(1665,0,2),(1699,0,3),(1703,0,4),(1685,0,5),(1679,0,6),(1619,0,7),(1716,0,8),(1666,0,9),(1648,0,10),(1718,0,11),(1645,0,12),(0x14363a,0,22),(0x2dd01,0,25),(0x4162b,0,26),(0xb7d54,0,31),(0x3be9b,0,44),(0x40c2c,0,45),(0x1f6bb8,0,49),(0x1e0cd6,0,57),(0x2f090,0,58),(972,1,1),(1750,1,2),(1444,1,3),(1672,1,4),(1670,1,5),(1572,1,6),(1757,1,7),(1479,1,8),(1671,1,9),(1621,1,10),(1519,1,11),(1652,1,12),(1033,2,2),(2271,2,3),(1564,2,4),(1270,2,5),(1656,2,6),(2108,2,7),(1793,2,8),(1478,2,9),(1705,2,10),(1566,2,11),(1741,2,12),(1621,3,3),(1786,3,4),(747,3,5),(1694,3,6),(2445,3,7),(2198,3,8),(1183,3,9),(1915,3,10),(1732,3,11),(1753,3,12),(62278,3,13),(0xdab90,3,57),(1107,4,4),(1487,4,5),(1543,4,6),(1946,4,7),(1628,4,8),(1425,4,9),(1973,4,10),(1667,4,11),(1454,4,12),(1172,5,5),(1761,5,6),(1056,5,7),(1437,5,8),(2031,5,9),(1450,5,10),(1699,5,11),(1695,5,12),(862,6,6),(1563,6,7),(1746,6,8),(1755,6,9),(1566,6,10),(1730,6,11),(1786,6,12),(1075,7,7),(1851,7,8),(1228,7,9),(1922,7,10),(1639,7,11),(1526,7,12),(950,8,8),(1620,8,9),(1720,8,10),(1754,8,11),(1752,8,12),(980,9,9),(1466,9,10),(1750,9,11),(1750,9,12),(968,10,10),(1688,10,11),(1490,10,12),(890,11,11),(1674,11,12),(930,12,12),(0x1c693,12,13),(0x19f25,12,18),(0x15fa61,12,26),(0x8b093,12,35),(0x46c50,12,53),(0x25b4f,13,24),(0x88908,13,34),(0x350d7,13,55),(0x55633,13,58),(0x5cd05,14,34),(0x97da1,14,36),(0x8c72b,15,58),(34338,16,43),(0x291c9,18,29),(90250,18,34),(0x338b8,18,36),(19,18,43),(0x5b948,18,48),(79624,18,51),(31743,18,53),(10144,19,43),(0x81219,22,50),(0x61ee5,22,53),(0x2e80a5,24,34),(0x9f344,24,35),(0x1e8373,24,36),(11236,24,45),(8535,24,46),(0x3fa20,24,51),(0xa4ef5,24,53),(0x7ccda,24,54),(0x24d18,24,57),(0x82883,24,58),(13102,25,43),(5850,25,53),(33926,26,29),(8222,26,43),(53979,26,53),(72003,28,34),(53034,29,34),(0x4614f,29,53),(0x62ecf,29,57),(0x1cf28,32,36),(22321,34,43),(0x1f87c,34,50),(0xf9174,35,55),(5908,36,43),(0x48713c,36,56),(0xd32bd,36,58),(24934,43,48),(84878,43,50),(34889,43,51),(47511,43,54),(18881,43,57),(71146,43,58),(51691,48,48),(0x175e12,48,50),(0xc1239,48,51),(0xc695d,48,53),(0x9b2c3,50,50),(0x4bd7f,50,55),(0xd7096,50,57),(93231,56,57),(0x3fb7c,57,58),(0x1b818,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(192,![0,5,-18,-40,7,22,-3,-15,-15,7,1,-2,-7]),(0x321a8,![0,1,-1,0,2,-1,-1,0,0,4,-4,1,0]),(343,![0,3,9,32,40,-32,-14,39,1,-31,30,-4,-19]),(1322,![0,21,-21,-16,40,-11,-10,-13,-1,18,-15,17,-7]),(63800,![0,1,-1,0,1,0,1,1,-1,-1,-1,-3,4]),(444,![0,10,-7,2,13,0,6,8,-13,-6,-10,-27,40])]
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
theorem conclusion : AffineWireTree.Solves t3665 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3665

namespace W113Vega13.C04.N3667
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3667
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3667.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x32d53acf48fade56823e96,0x1000120111100,[.raw 2 0x1fdf55f 25 0x193b1e35012b021f021a0c180c0f0a0d0a0c28033c15012c02]⟩,⟨2,0x23776a8babead7aa48a5a4,0x1100120111100,[.raw 2 0x17df55f 21 0xa3905310221021a0218020f020d0a030f11013202]⟩,⟨2,0x47d2a547c0719e85f25974,0x111021000011,[.raw 2 0x357dff5 25 0x12c02193b1e35012b021f021a0c180c0f0a0d0a0c28033c15]⟩,⟨2,0x2ab44d7d44f9817ebce41c,0x120100111100,[.raw 2 0x37df55f 6 0x13802013002]⟩,⟨2,0x274504f4752f8b8f750ce,0x1100102110100,[.raw 2 0x17df5df 30 0x3903a102b012a0a210a1901a0120a1101aa0f01a00e03a9130132020304]⟩,⟨2,0x2d03b7b4f9b074d5ea7d6,0x1100120110100,[.raw 2 0x17df5df 36 0x1963b03c2397d3802ac34062b01263c210a1d461a6e18460f01aa0d05ee190132020304]⟩,⟨2,0x85dc1b4da36e9676e29a2,0x1001010201111,[.raw 2 0x1f77f55 23 0x53b0536052d041a041602120a030f0f01380134013006]⟩,⟨2,0x8a77e504c88315f490df2,0x1000210101101,[.raw 2 0x1ff775d 26 0x13b02030419317d2f7d2d062b0126781d0a14320f0a0d02ac13]⟩,⟨2,0x191fc06485cd04f3c6f342,0x111201010010,[.raw 2 0x357ddf7 26 0x19317d2f7d2d062b0126781d0a14320f0a0d02ac13013b020304]⟩,⟨2,0x7641422b74d701162278a,0x1011010200110,[.raw 2 0x1d77fd7 35 0x1963b01963a03c2331d2b052a1d2609b0223c1d01e6160a0e6e0d0881170131020004]⟩,⟨2,0x1fe4fd5df4fdf8c1ef5472,0x1011010201110,[.raw 2 0x1d77f57 25 0x19381933192f192d012b01270a1a1e160a0f64130134020004]⟩,⟨2,0x225fb9ea64fca16a9c70aa,0x1000120101101,[.raw 2 0x1fdf75d 21 0x13b020304053a05380f2d0221021a0218040d0f0f]⟩,⟨2,0x2cbb7515ef887d63a0ff84,0x111021001011,[.raw 2 0x357df75 33 0x12c02030403a93b03903a112b012901260a210a1901aa1801aa0f01a00d06d215]⟩,⟨2,0x11dad68abd3ef0b440201a,0x1111010200110,[.raw 2 0x1577fd7 29 0x1933192d072b0627062605ee220a110a0f500e3c0d02f7150135020004]⟩,⟨2,0x127e51895a6cce87064d6,0x1111010200111,[.raw 2 0x1577fd5 23 0x1938022a01aa220a1c141a0a102c0e0a0d018711013502]⟩,⟨2,0x16ea3764caaa89289fd3aa,0x1111012000111,[.raw 2 0x1577fd5 26 0x42a012703261e210a1f1e1a0a160a126a0e1e0d02d415013502]⟩,⟨2,0x1260302f06efcf0d3d783c,0x100102111100,[.raw 2 0x37df55f 25 0x5341931192e012b0c20021f021a0a180a1202113c15013002]⟩,⟨2,0x268388886500e5ab281322,0x1000210100101,[.raw 2 0x1ff77dd 27 0x13b0205381e2f1e2d012b0221161d02180210080f020d6e033c17]⟩,⟨2,0x20f52374dbfb8c57104244,0x1101211000,[.raw 2 0x3f5dd7f 12 0x135020904012e0222020c06]⟩,⟨2,0x363251ca2bcb305899ddc,0x1100120100100,[.raw 2 0x17df7df 21 0x13902053805350f320221021a0218040d14030f11]⟩,⟨2,0x12533c7be24a520d98e190,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x1b14aeb4f228ef1a791a0,0x111010200111,[.raw 2 0x3577fd5 32 0x1963b01af3803db2c0c2b012a062604d8223c1c461a3c0e03db150135020c04]⟩,⟨2,0x61dee42684b33f512aa12,0x10101210001,[.raw 2 0x3ddddfd 35 0x13a013801300200080f390a330f2d012b0a230a22041a041804160612320b32032319]⟩,⟨2,0x189d18f89a329d6283a2be,0x100101210001,[.raw 2 0x37dddfd 25 0x13402000419381933192f192d012b01270a1a1e160a0f6413]⟩,⟨2,0x1a45a174942db1c2efb1b2,0x1010110200100,[.raw 2 0x1dd7fdf 31 0x13b01380133061931142c012b1e23061d021c081a02160812020d1e032817]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3667.length) := [(0x2eb6b159cf6476017d3b06,3,38),(0xc33c6f211001ee3d04b230,12,15),(0x2201c76303a0f9e74547798,12,26),(0x16c0d2e9d238f618370d950,13,34),(0x388ea8171484e87db0ec46,14,45),(0xbc5af4839469140fc89230,14,54),(0x1cd5e1ac28041e0786857c,15,22),(0x167dc5ac22a053f55b581c,15,56),(0x69f4439e831af0d4caeec,16,43),(0x1dc4decfd302c33d43005aa,16,56),(0x714101d9b8353247db16a,17,53),(0x7554262fc4be24a8583080,18,18),(0x1a56b33331bdda751b696c,18,24),(0xd32b746734dfee8b648c,18,29),(0xd5d4c5cb2a9744d632d20,18,43),(0xbd6c9f7f9bc8e5c40b7d6a,18,45),(0x196e98533cb32e11342162,18,52),(0x74ef8e21c3abc78aec1fa,19,43),(0x9a1c656969bca68701a20,20,43),(0x36abd4efa50e6b2d6bb5fa,20,51),(0x52c9c6501db7e270383c4e,20,58),(0xf5732b5c51c5e82c249862,22,50),(0x53b15a5258e029629cfe0c,22,53),(0x4cfe7e0ca43bb2bf6b0918,22,55),(0x4cec2943dd0cbf06b312e4,24,24),(0xe2f3a31dd59097cb8aa64,24,26),(0x4ac4bc49ed70962563e8c0,24,29),(0x38019b462f19a8b5aaa9c38,24,34),(0xe8bc71986708aaf4f317e,24,43),(0x432f737446b00d07e32a32,24,51),(0x1a6bfa318ba046ff547aac6,24,53),(0x6b27cc91c4b0cb1ffdd544,24,59),(0x354a07a04b347f78837766,25,51),(0x1a04602f273126784b3ea4,26,29),(0xe314ec8653f6693fb64938,26,34),(0xc9d5407c7ad51dcd8f61e0,28,34),(0xb33e143041e5548832193e,28,45),(0xfc80c62416d5c377d0aaf4,28,54),(0x1f1a94a0145c0b6ee26fbe,28,57),(0x1998117be5a72d0c5962fa8,28,58),(0x2d05406c3ca85c7d8d2d2,29,43),(0xcd49db9eca9b754ac9c5f4,29,53),(0x19771c6addeba110b19562,32,57),(0x60ff0b9a9000a8e63e1004,33,34),(0xb54989c3f3fe01ea4bb61e,33,56),(0x2346bc13f11253bb51dd0c,33,59),(0x82ba02387d660d410fa3d,38,51),(0xb5128eb9ce5717997702,39,43),(0xc7eb636391feccee246b4,39,50),(0x90b29bfa2d2eddd6e9e4b,39,51),(0xeed57d56f6767d6ef7f3,43,43),(0x214f0fb0b8809a84f9df02,43,45),(0x6bf49d5d95ea18ee451b3,43,51),(0x1265e3d4a694362d6e4596,43,52),(0x2b9aa270a7aa9263f290b,43,57),(0xa78f8612df3a504e67c5e,43,58),(0x95dae23b567f13f8bcdc6e,47,58),(0x4b9506e97e69b71b498500,50,51),(0x9813874d7724bd13984bc5,50,57),(0x10a9dae9a4f05c500bc39d,51,51),(0xd473eb447cbd86e71c1b02,51,58),(0x1a3aefa89fa13ac3967fa77,53,56),(0x2c9900baaa0ce81c8e1ecb,55,55),(0xc05b6dfe94ff5845b1fb3d,55,59),(0x50e1b7368bb6a6492132f,58,58),(0xeb0f751ea1805f179b9b83,59,59)]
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
theorem conclusion : AffineWireTree.Solves t3667 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3667

namespace W113Vega13.C04.N3668
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3668
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3668.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1d746,0x1100102111100,[.raw 2 0x17df55f 31 0x53701aa35072b04210220021f0619481206110210480f460e01be19013202]⟩,⟨2,0x2e918,0x1100120111100,[.raw 2 0x17df55f 21 0xa3905310221021a0218020f020d0a030f11013202]⟩,⟨2,0x24741,0x11021000011,[.raw 2 0x3d7dff5 21 0x132020a3905310221021a0218020f020d0a030f11]⟩,⟨2,11433,0x1111012000111,[.raw 2 0x1577fd5 26 0x42a012703261e210a1f1e1a0a160a126a0e1e0d02d415013502]⟩,⟨2,47951,0x1011010200110,[.raw 2 0x1d77fd7 25 0x193a19391933022b022632220a1d1e160a0d4b130131020004]⟩,⟨2,41558,0x1011010200111,[.raw 2 0x1d77fd5 19 0xa3a0539041d021a0816020f040e0f0f013102]⟩,⟨2,94673,0x1011010201110,[.raw 2 0x1d77f57 39 0x6b93b02933a02de33212b08292c270b260196226e1901dc1808cc1602ca0f189c190134020004]⟩,⟨2,3701,0x111012000111,[.raw 2 0x3577fd5 28 0x1962e01962c062b01263c1c0a1b0a1a32183c0e02c5130135020c04]⟩,⟨2,70150,0x111001011021,[.raw 2 0x357dd7d 32 0x13b020004193a7d394b3332300b2b012901c82401c8220a1832171410029317]⟩,⟨2,34782,0x1000110100120,[.raw 2 0x1fd77df 32 0x193a7d394b3332300b2b012901c82401c8220a1832171410029317013b020004]⟩,⟨2,6842,0x211001011011,[.raw 2 0x3d7dd75 8 0x13b020004013902]⟩,⟨2,89505,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x21dcf,0x1010110201100,[.raw 2 0x1dd7f5f 25 0x137022d342d2c022b50230e1d041c121a02131012020d5a15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3668.length) := [(7826,0,0),(15632,0,1),(15615,0,2),(0x13afed,0,3),(15639,0,4),(15639,0,5),(15650,0,6),(15684,0,7),(15639,0,8),(15664,0,9),(15651,0,10),(15642,0,11),(15655,0,12),(0xb34a3,0,16),(0x13133f,0,18),(0xcb937,0,22),(0x6b3fd,0,24),(0x1875f3,0,26),(0x6fa07b,0,34),(0x10251f,0,44),(0xc2c98,0,45),(0x4317d8,0,54),(0x1eb93,0,57),(7806,1,1),(15520,1,2),(15719,1,3),(15355,1,4),(15752,1,5),(15919,1,6),(15419,1,7),(15653,1,8),(15807,1,9),(15370,1,10),(15493,1,11),(15893,1,12),(7867,2,2),(15683,2,3),(15843,2,4),(15595,2,5),(15442,2,6),(15751,2,7),(15775,2,8),(15281,2,9),(15964,2,10),(15881,2,11),(15338,2,12),(7818,3,3),(15793,3,4),(15638,3,5),(15581,3,6),(15663,3,7),(15601,3,8),(15560,3,9),(15637,3,10),(15644,3,11),(0x5af9b4,3,12),(0x23043,3,13),(0x17086a,3,14),(0x1145c9,3,24),(0x668567,3,56),(0x267ac3,3,59),(7310,4,4),(15954,4,5),(16045,4,6),(15218,4,7),(15855,4,8),(15815,4,9),(15839,4,10),(15482,4,11),(15617,4,12),(7783,5,5),(15500,5,6),(15780,5,7),(15521,5,8),(15633,5,9),(15586,5,10),(15647,5,11),(15761,5,12),(7812,6,6),(15797,6,7),(15309,6,8),(15643,6,9),(15395,6,10),(15512,6,11),(16054,6,12),(7737,7,7),(15828,7,8),(15686,7,9),(15833,7,10),(15592,7,11),(15487,7,12),(7908,8,8),(15633,8,9),(15849,8,10),(15942,8,11),(15134,8,12),(8117,9,9),(14893,9,10),(15588,9,11),(15925,9,12),(88325,9,43),(0x1008cd,9,57),(8288,10,10),(15927,10,11),(14934,10,12),(7926,11,11),(15081,11,12),(8396,12,12),(0xa95e3,12,24),(0xf8e61,12,26),(32648,12,34),(0x295110,12,35),(0x16d252,12,56),(0x32656,13,24),(0x61750,13,34),(2401,13,43),(0x31d54,14,34),(0x68ebf,14,36),(36787,14,43),(0x46ec9,14,57),(32237,16,43),(89864,18,24),(0x4b1df,18,54),(0x3f11e,18,58),(17594,20,43),(0x56908,22,36),(16991,22,43),(0x2d1bf,22,50),(0x342e3,22,53),(0xb1291,22,55),(75494,22,57),(0x10fad5,22,58),(0x292055,24,34),(4370,24,43),(0x580c5,24,49),(0x7fe8e,24,53),(0x6c5a8,24,54),(0x1ab77,24,57),(2783,26,43),(43686,29,35),(9032,29,43),(0x4e06f,29,53),(1733,29,57),(92186,29,58),(53546,34,35),(0xbf22d,34,58),(0x22360a,34,59),(64640,35,55),(0x4c1ad7,36,56),(31166,43,45),(26241,43,56),(29590,43,57),(15743,43,59),(0x7c3c3,48,50),(0xf83a6,50,50),(0x16a6de,50,55),(66083,54,54),(0x1eb9bb,54,58),(99787,55,56),(0x84660,55,57),(0x288b4,55,58),(0x12ee3b,56,57),(0xb4431,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(569,![0,12,-8,-5,40,-12,-17,18,-9,-7,-5,7,2]),(1614,![0,4,-4,-4,-3,-3,-14,0,21,40,-27,17,-27]),(2481,![0,14,-15,0,-1,2,14,-6,-17,21,-37,-18,40]),(120,![0,10,5,12,-31,-13,-19,40,-21,27,26,14,19])]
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
theorem conclusion : AffineWireTree.Solves t3668 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3668

namespace W113Vega13.C04.N3670
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3670
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3670.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x2799e,0x1120100111100,[.raw 2 0x17df55f 8 0x138020c04013202]⟩,⟨2,0x501e5,0x11012000011,[.raw 2 0x3d77ff5 29 0x1320201af35072b0421021f041902154812061102104a0f460e01be17]⟩,⟨2,48063,0x21011000011,[.raw 2 0x3f75ff5 8 0x132020138020c04]⟩,⟨2,99873,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x39133,0x1010110201100,[.raw 2 0x1dd7f5f 25 0x137022d342d2c022b50230e1d041c121a02131012020d5a15]⟩,⟨2,0x1f3aa,0x1111010002110,[.raw 2 0x1577fd7 8 0x13a020135020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3670.length) := [(7597,0,0),(15091,0,1),(15136,0,2),(15130,0,3),(15117,0,4),(15190,0,5),(15212,0,6),(15248,0,7),(15199,0,8),(15187,0,9),(15204,0,10),(15195,0,11),(15189,0,12),(0x85a52,0,13),(0x134328,0,15),(3684,0,21),(0x247358,0,22),(0x21962,0,24),(0xb93c5,0,27),(0x47c94,0,29),(0x25330,0,41),(0x17265c,0,50),(0x249b6e,0,56),(0x1ca13f,0,58),(7562,1,1),(15074,1,2),(15351,1,3),(15498,1,4),(15219,1,5),(15075,1,6),(15052,1,7),(15141,1,8),(14947,1,9),(15251,1,10),(15056,1,11),(15230,1,12),(7428,2,2),(15404,2,3),(15412,2,4),(15300,2,5),(15154,2,6),(14977,2,7),(15169,2,8),(15354,2,9),(14757,2,10),(15347,2,11),(15310,2,12),(7522,3,3),(14950,3,4),(15138,3,5),(15169,3,6),(15023,3,7),(15198,3,8),(15225,3,9),(14912,3,10),(15374,3,11),(15214,3,12),(0x16572c,3,14),(0x2b8b24,3,56),(7539,4,4),(15053,4,5),(15117,4,6),(15099,4,7),(15108,4,8),(15191,4,9),(14951,4,10),(15171,4,11),(15252,4,12),(7588,5,5),(15218,5,6),(15086,5,7),(15116,5,8),(15281,5,9),(14950,5,10),(15236,5,11),(15313,5,12),(7635,6,6),(15117,6,7),(15186,6,8),(15292,6,9),(14994,6,10),(15279,6,11),(15339,6,12),(7816,7,7),(15272,7,8),(14957,7,9),(15881,7,10),(14831,7,11),(14933,7,12),(7556,8,8),(15193,8,9),(15382,8,10),(15068,8,11),(14903,8,12),(7545,9,9),(15008,9,10),(15380,9,11),(15642,9,12),(0xfd74d,9,54),(8104,10,10),(14857,10,11),(14065,10,12),(0x4fb30d,10,58),(7855,11,11),(14953,11,12),(0x22bde0,11,57),(8186,12,12),(0xfdecb,12,49),(0x78e1d1,12,53),(0x67442,12,56),(84729,13,24),(0x9d8b9,13,34),(0x8b99b,13,58),(0xe52ee,14,34),(0xb9ce1,14,36),(30259,14,43),(0x2dfa5,14,53),(0x48a58,14,58),(0x29e838,15,34),(27600,16,43),(0x3189c,18,18),(10279,18,24),(0x18b17a,18,34),(15936,18,43),(0x45841,18,54),(24601,19,43),(5350,22,43),(0xda51d,22,53),(0x384e3,22,58),(0x1809ed,24,34),(0x1a341,24,36),(15020,24,43),(73221,24,48),(43676,24,50),(0x20085,24,53),(0x23534,24,54),(0x68c0e,24,57),(0x85010,24,58),(44502,26,29),(0x52c32,26,57),(7646,29,35),(10912,29,44),(0x52185,29,49),(85947,29,52),(98765,29,53),(879,31,43),(407,33,43),(0x11f517,34,35),(0x214db,34,43),(73364,34,46),(0x18f4a3,34,53),(0x30610,34,57),(0x12d568,34,58),(0x12ac75,35,36),(0xa1376,36,50),(0x2d8904,36,56),(0x2d8e15,36,57),(137,41,43),(1090,42,43),(26916,43,44),(30040,43,58),(0x14dbe7,49,57),(0x2a685,50,58),(0x1c2aa,52,55),(0x22f42c,53,56),(0x2086ea,54,56),(0x4fba6,54,57),(35423,55,56),(0x2c5a4,57,58),(0x33018,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2858,![0,1,7,1,25,2,2,-20,-11,4,-31,16,40]),(534,![0,1,1,-10,-12,0,0,-11,18,-4,-2,40,-10]),(25177,![0,2,-3,-1,-2,0,0,2,0,4,-3,-1,-3]),(2540,![0,20,-29,-7,-16,-3,-3,19,1,40,-31,-7,-27]),(2898,![0,4,-9,-8,2,-9,-9,18,5,-14,40,-7,-35]),(182,![0,2,-4,1,8,-1,-1,14,-11,1,3,-40,19])]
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
theorem conclusion : AffineWireTree.Solves t3670 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3670

namespace W113Vega13.C04.N3672
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3672
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3672.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x3b5e4,0x11012000011,[.raw 2 0x3d77ff5 31 0x13202053701aa35072b04210220021f0619481206110210480f460e01be19]⟩,⟨2,11877,0x120100111100,[.raw 2 0x37df55f 6 0x13802013002]⟩,⟨2,95853,0x1120100111100,[.raw 2 0x17df55f 8 0x138020c04013202]⟩,⟨2,96009,0x1100102111100,[.raw 2 0x17df55f 31 0x53701aa35072b04210220021f0619481206110210480f460e01be19013202]⟩,⟨2,13532,0x21011000011,[.raw 2 0x3f75ff5 8 0x132020138020c04]⟩,⟨2,18674,0x1102111000,[.raw 2 0x3f5f57f 27 0xa3b0a392335053305320f2d012b0a1c0a1808123715012e020c04]⟩,⟨2,0x29362,0x1002110100100,[.raw 2 0x1fd77df 8 0x13b020139020b04]⟩,⟨2,74929,0x1010110201100,[.raw 2 0x1dd7f5f 25 0x137022d342d2c022b50230e1d041c121a02131012020d5a15]⟩,⟨2,51036,0x1011010200110,[.raw 2 0x1d77fd7 32 0x1963b01963802ac330d2b0129072604d82246163c153c0d04f1150131020004]⟩,⟨2,0x21fd9,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,13406,0x1110012000111,[.raw 2 0x15f7fd5 27 0x12e020c040a3b0a392335053305320f2d012b0a1c0a1808123715]⟩,⟨2,33754,0x1110012001111,[.raw 2 0x15f7f55 14 0x12e020c020306013b0139013406]⟩,⟨2,39730,0x101001210011,[.raw 2 0x377ddf5 25 0x2d342d2c022b50230e1d041c121a02131012020d5a15013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3672.length) := [(4958,0,0),(9798,0,1),(9772,0,2),(9861,0,3),(9913,0,4),(9879,0,5),(9911,0,6),(9851,0,7),(9865,0,8),(9892,0,9),(9863,0,10),(9865,0,11),(9871,0,12),(0xad81d,0,15),(0x2d3cb,0,16),(0xcd464,0,24),(0x33697,0,26),(0xc58f71,0,34),(0x19b5bd,0,36),(62186,0,43),(0x600cb8,0,44),(72848,0,45),(0xe1a5a,0,49),(0xd1bed,0,52),(0x2627e8,0,54),(4774,1,1),(10635,1,2),(9764,1,3),(9903,1,4),(9783,1,5),(9790,1,6),(9848,1,7),(10076,1,8),(9442,1,9),(9865,1,10),(10043,1,11),(10285,1,12),(4811,2,2),(10134,2,3),(9807,2,4),(9600,2,5),(9556,2,6),(9953,2,7),(9270,2,8),(10087,2,9),(10372,2,10),(10693,2,11),(9650,2,12),(4907,3,3),(9562,3,4),(9616,3,5),(9619,3,6),(10619,3,7),(9779,3,8),(9650,3,9),(10727,3,10),(9920,3,11),(9851,3,12),(0x193bda,3,14),(0x2e193,3,29),(0x27020c,3,56),(0x2d3158,3,57),(0x1178d6,3,58),(0x10e60d,3,59),(5069,4,4),(9549,4,5),(9568,4,6),(10414,4,7),(9434,4,8),(9798,4,9),(10771,4,10),(10780,4,11),(9902,4,12),(5019,5,5),(10028,5,6),(9883,5,7),(10106,5,8),(9874,5,9),(9665,5,10),(9396,5,11),(9509,5,12),(5028,6,6),(9907,6,7),(10120,6,8),(9876,6,9),(9671,6,10),(9425,6,11),(9496,6,12),(4757,7,7),(9583,7,8),(9976,7,9),(9757,7,10),(9600,7,11),(10387,7,12),(5129,8,8),(10385,8,9),(8984,8,10),(9282,8,11),(9166,8,12),(4994,9,9),(9459,9,10),(9902,9,11),(9872,9,12),(5381,10,10),(9833,10,11),(10920,10,12),(6119,11,11),(11096,11,12),(0x53c04,11,43),(4976,12,12),(0x8f023,12,18),(0x4301a1,12,34),(0x37e245,12,35),(44941,12,43),(0x1317e4,12,52),(0xb2273,12,53),(0x306cf9,12,56),(0xa799d,12,58),(0xe1df2,14,34),(66389,15,22),(0xce8dd,15,34),(0x1c004,15,56),(0x7655d,15,57),(11259,16,43),(0x19244,18,18),(28275,18,54),(91138,22,24),(0xb90ab,22,36),(0x27241,22,58),(0x2e7803,24,34),(49826,24,54),(14020,25,43),(8484,26,43),(0x207e5,26,57),(0x352c6,29,35),(73739,29,53),(0x7bdeb,29,58),(0x13b44c,32,34),(0x2278c2,34,35),(0x13c2fa,34,55),(0x1b24d4,34,56),(0x300e90,34,57),(0xd3a61,34,58),(236,35,43),(0x2a4ec,35,54),(0x56b8e,35,55),(0x6714b,35,56),(26737,36,43),(0xdd502,36,56),(0x54dc5,36,57),(11426,43,46),(0x1a000,43,48),(43870,43,54),(35991,43,55),(36975,43,59),(0x13cc46,53,56),(30363,53,57),(13133,53,59),(0x3b0c90,54,56),(0x1231dc,54,57),(0x556e4,54,58),(0x20c4fe,54,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2452,![0,34,-40,9,8,6,6,-30,-17,26,-25,14,-18]),(7363,![0,0,1,1,2,1,1,-3,-1,-2,-1,2,4]),(884,![0,0,9,11,17,9,9,-32,-15,-20,-7,19,40]),(722,![0,9,0,-10,20,-14,-14,17,-25,-5,40,25,-2]),(2989,![0,14,-19,-25,-17,-13,-13,36,-5,9,34,14,-40]),(1155,![0,9,-5,-9,6,-3,-3,-11,1,16,-22,40,-1]),(1067,![0,8,-34,-26,-9,18,18,-24,15,8,-36,-38,-40])]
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
theorem conclusion : AffineWireTree.Solves t3672 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3672

namespace W113Vega13.C04.N3673
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3673
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3673.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x25283,0x11012000011,[.raw 2 0x3d77ff5 31 0x13202053701aa35072b04210220021f0619481206110210480f460e01be19]⟩,⟨2,0x223ae,0x1100102111100,[.raw 2 0x17df55f 31 0x53701aa35072b04210220021f0619481206110210480f460e01be19013202]⟩,⟨2,0x19afe,0x100102111100,[.raw 2 0x37df55f 25 0x5341931192e012b0c20021f021a0a180a1202113c15013002]⟩,⟨2,8464,0x100102111101,[.raw 2 0x37df55d 25 0x193a1938322e012b0220021f021a0a18161228033715013302]⟩,⟨2,0x20209,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,45296,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c040135020904]⟩,⟨2,69916,0x1001110120100,[.raw 2 0x1f577df 38 0x3f43a0196340196330e2b082a0126058a2201821d04d81801820f01fa0e500d099719013b02]⟩,⟨2,98095,0x1010210101100,[.raw 2 0x1df775f 23 0x13702053b0a3605320a22021d04180212020d0a000a13]⟩,⟨2,0x22fd7,0x101201010011,[.raw 2 0x377ddf5 23 0x53b0a3605320a22021d04180212020d0a000a13013702]⟩,⟨2,4975,0x1111012000111,[.raw 2 0x1577fd5 26 0x42a012703261e210a1f1e1a0a160a126a0e1e0d02d415013502]⟩,⟨2,93805,0x1011010200110,[.raw 2 0x1d77fd7 32 0x643a03db33132b0e2609b022321d32185a163c15320f5a0e06d2170131020004]⟩,⟨2,6922,0x1011010200111,[.raw 2 0x1d77fd5 34 0x3903a7d330b2b062a06a0226e1d6e1802ca163c156e0f01d20e3c0d08cc19013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3673.length) := [(12064,0,0),(24222,0,1),(24270,0,2),(24153,0,3),(24136,0,4),(24171,0,5),(24184,0,6),(24171,0,7),(24201,0,8),(24135,0,9),(24182,0,10),(24174,0,11),(24139,0,12),(0x1dc85,0,16),(59229,0,30),(0x4e2218,0,34),(62403,0,42),(0x194d0,0,43),(0x174ba9,0,44),(0xd95c1,0,45),(0x26eecb,0,46),(0xc0afb,0,52),(0x80da7,0,54),(0x80efa,0,56),(11870,1,1),(24706,1,2),(24585,1,3),(24458,1,4),(24101,1,5),(24053,1,6),(24563,1,7),(24475,1,8),(24499,1,9),(23648,1,10),(23998,1,11),(24532,1,12),(11723,2,2),(23876,2,3),(24080,2,4),(24278,2,5),(24282,2,6),(23911,2,7),(23827,2,8),(24153,2,9),(24506,2,10),(24457,2,11),(23795,2,12),(11873,3,3),(23863,3,4),(24200,3,5),(24262,3,6),(23937,3,7),(24022,3,8),(23845,3,9),(24607,3,10),(24392,3,11),(0x2c0575,3,12),(0x1334ef,3,14),(0x12eef6,3,56),(0x1fb7df,3,58),(11969,4,4),(24162,4,5),(24184,4,6),(24053,4,7),(24053,4,8),(23873,4,9),(24584,4,10),(24465,4,11),(23895,4,12),(12137,5,5),(24344,5,6),(23877,5,7),(24142,5,8),(24037,5,9),(24085,5,10),(23889,5,11),(24504,5,12),(12167,6,6),(23835,6,7),(24164,6,8),(24005,6,9),(24103,6,10),(23882,6,11),(24463,6,12),(12435,7,7),(24138,7,8),(24442,7,9),(24521,7,10),(24806,7,11),(23434,7,12),(11914,8,8),(24064,8,9),(24705,8,10),(24566,8,11),(23944,8,12),(11962,9,9),(24799,9,10),(24840,9,11),(23674,9,12),(0xfaecf,9,54),(11630,10,10),(23536,10,11),(24450,10,12),(3834,10,34),(11959,11,11),(24049,11,12),(60447,11,43),(0x21c606,11,57),(12032,12,12),(0x1a722,12,18),(0x41095,12,24),(0x2c861b,12,34),(0x13f6ec,12,35),(0x54e0e,12,43),(57971,14,24),(0x1b43b3,14,34),(66694,15,55),(0x65fde,18,18),(0x380e0,18,24),(21250,18,43),(0x42f77,18,54),(0xc3dc9,18,59),(0xef71d,22,24),(0x1d277d,22,34),(76414,22,36),(0x12336b,22,54),(0x1a3b16,22,59),(0x14a302,24,34),(67296,24,51),(0x97523,24,54),(26627,24,55),(0x11fb91,24,56),(0x68326,24,58),(0x3c35d,24,59),(4781,25,43),(4385,26,43),(0xa22ce,28,34),(0x351eb,28,54),(33158,29,35),(44939,29,44),(0x72f26,29,50),(0x2c5e9,29,58),(0x6e167,29,59),(0x13fb9b,34,35),(33905,34,38),(0x3180df,34,56),(0x120c67,34,57),(0x1fa01e,34,58),(14559,35,43),(0x10b4e2,35,54),(0x12f596,35,55),(0x8c5f2,36,56),(0x1aef4,43,44),(39275,43,49),(84607,43,54),(0xa781d,46,55),(13238,49,56),(0x8e3d4,50,50),(0xc2d48,53,56),(0xcc40c,54,54),(0x3732d5,54,56),(0x687e4,55,55),(0x3466e,55,59),(0x23c653,56,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(32096,![0,1,0,0,0,-2,-2,4,1,2,0,2,-3]),(1390,![0,7,1,-2,2,-19,-19,40,6,21,2,23,-25]),(2299,![0,24,-40,-7,9,3,3,-17,5,28,-32,-28,-30]),(110,![0,4,-18,29,19,-1,-1,2,-40,24,13,5,21]),(249,![0,26,-29,-23,-18,6,6,-17,-20,-23,40,29,-23])]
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
theorem conclusion : AffineWireTree.Solves t3673 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3673

namespace W113Vega13.C04.N3674
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3674
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3674.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x2182eab9f17a96c8,0x1100120111100,[.raw 2 0x17df55f 21 0x53805360531021a0218060f0a0b0a000f11013202]⟩,⟨2,0x26ac1c7d9aca0998,0x1000120111100,[.raw 2 0x1fdf55f 19 0x14381435012b08180217120f28002d0f012c02]⟩,⟨2,0x96f5420be3fbbb80,0x111021000011,[.raw 2 0x357dff5 19 0x12c0214381435012b08180217120f28002d0f]⟩,⟨2,0x28e69c1990987c90,0x1001010200110,[.raw 2 0x1f77fd7 17 0x1938012b0126322219090131020a020006]⟩,⟨2,0x19c7b5b089e88b60,0x1011010200110,[.raw 2 0x1d77fd7 33 0x293330b2b062606a0220a1d32180a163c150a0f320e01c80a04a6170131020004]⟩,⟨2,0xad417e2000d9660,0x1100102111100,[.raw 2 0x17df55f 29 0x1af38072b04214620021f041902154812061102104a0f01be17013202]⟩,⟨2,0x9e5aa4f4387b078,0x1001010201110,[.raw 2 0x1f77f57 36 0x32381e370f33232d042b46233c221c1808160e1202103c0b018203781b0134020a020006]⟩,⟨2,0x38b89f61cec95cf0,0x1001010201111,[.raw 2 0x1f77f55 23 0x53805360531021a021806160a0b0a000f110134020a04]⟩,⟨2,0x12b2f14f1f7dc588,0x1000120111101,[.raw 2 0x1fdf55d 20 0x14381435012b08180217120f0182002d0f012d02]⟩,⟨2,0xfa2685cffb5128,0x100102111100,[.raw 2 0x37df55f 25 0x5341931192e012b0c20021f021a0a180a1202113c15013002]⟩,⟨2,0x291838fff138bd30,0x100102111101,[.raw 2 0x37df55d 25 0x5341431192e012b0c20021f021a0a180c1264003715013302]⟩,⟨2,0xbb31a51cfc81ac8,0x110102111100,[.raw 2 0x35df55f 24 0x12a022903261e2166200a1e141a0a160a12029813013802]⟩,⟨2,0x1b253622d555cf8,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x1aeab37d44a33b38,0x1102111000,[.raw 2 0x3f5f57f 10 0x135020904012e020c04]⟩,⟨2,0x5d8b4af2b8aa1980,0x1010210101100,[.raw 2 0x1df775f 21 0x13702053805360531061d021a02180a0b0a000f11]⟩,⟨2,0x62dd2a067e85bf8,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x144839b8c6ecc1a0,0x1101211000,[.raw 2 0x3f5dd7f 12 0x135020904012e0222020c06]⟩,⟨2,0x390f46882f6ef00,0x1100102110100,[.raw 2 0x17df5df 29 0x3234012b012109200a1801150112010f0a0e5f0c2d0032170132020304]⟩,⟨2,0x20c0e7e5e7467940,0x110101210001,[.raw 2 0x35dddfd 36 0x134020a02000632381e370f33232d042b46233c221c1808160e1202103c0b018203781b]⟩,⟨2,0xe22e1470ca80380,0x101201010011,[.raw 2 0x377ddf5 21 0x53805360531061d021a02180a0b0a000f11013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3674.length) := [(0x16584b14d849bc30,0,22),(0x4309e61a7e04a760,0,33),(0x3359b917cdd4feb0,3,13),(0x12364e3bcdbe394a0,3,15),(0x5dfe403c18fca760,3,24),(0xb0f8f014d86540f0,3,26),(0x23a98c151da55600,3,33),(0x1919e19de6b2a78,3,38),(0x3a98a394170e5bce,3,43),(0xaf85106413b30da0,12,24),(0x84c902779e9fc070,12,26),(0xfd2b870e8402196,12,43),(0x25e61c7d74317ee0,13,18),(0x66b3722f9ba9fd60,14,34),(0xdb25a7c7e3d4b3a0,14,54),(0x2c9fabda3ec30380,15,15),(0x1c3eab85888f250,15,24),(0x7d7640b9db7ae3f0,15,33),(0x14f5801f51085a18,15,43),(0xf62e3bf29f483530,15,55),(0x8305874349f769a,16,43),(0x22dd3c2c5d638100,18,18),(0x6a73ccbb34c81550,18,26),(0x5d90e6ebcb46242,18,43),(0x3c455f975c782240,18,49),(0x42dde6a797960140,18,52),(0x45e2eed90a4d1520,22,24),(0x5912824d71fbdf90,22,26),(0x11c4c3ca5824a4958,22,46),(0x235d7079d9f49630,22,50),(0x1005f7496c569ad80,22,53),(0x2567470afdc600a8,22,56),(0x4a85cb831caf29a0,24,24),(0x21729d19208b2490,24,26),(0x48a1e61ec1da25ae0,24,34),(0x22cb173c37fa62070,24,36),(0x1152962fe7101a08,24,43),(0xb53a7e8dfa5c0138,24,51),(0x1f8da15ed3d99d300,24,53),(0x6a49a20f1ee58d18,24,56),(0x86bca4232cd452b0,26,29),(0xe452a92ca63a3fa0,26,34),(0x1040befee46fb5b0,28,28),(0x173c4ce2a430d5f0,28,29),(0x2063ff0551926650,28,50),(0x19acdc8be6ea7f58,28,52),(0xe713591adad2fd90,28,53),(0x274bdf3fbda0823d0,28,54),(0xa452504c2c432f0,29,29),(0x3359b917cdd4feb0,29,34),(0xc6b34746fa9fcc8,29,43),(0x710d5dc716a369e8,29,50),(0xc415c958a9fc1688,29,53),(0x7d17e29597cac3e0,32,54),(0x46669a0223c13196,34,43),(0x89b89240c7393a0,36,43),(0xa5e7bc5de2f2b04,38,53),(0xcd61da36a6a9588,38,56),(0x31ed5db72981120,42,50),(0x193f819d52d0135,43,43),(0x1e4e7993cca5fba4,43,53),(0x34ffc57002cc935b,43,54),(0x5589109e1214928c,43,56),(0x3c7a3cae678e24a8,45,45),(0x3ad3c150007d66ec,45,54),(0x1cac5a42562423fc,50,54),(0x677c9bc9d186c160,50,55),(0x2a2c12c8403fd718,51,51),(0x15f5942bdb889241c,51,56),(0x77e069ec65e723f4,53,55)]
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
theorem conclusion : AffineWireTree.Solves t3674 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3674

namespace W113Vega13.C04
open QuadraticCertificate FlatCases
theorem solve3674 : AffineWireTree.Solves t3674 goal := N3674.conclusion
theorem solve3673 : AffineWireTree.Solves t3673 goal := N3673.conclusion
theorem solve3672 : AffineWireTree.Solves t3672 goal := N3672.conclusion
theorem solve3671 : AffineWireTree.Solves t3671 goal := AffineWireTree.combine t3671 l3671 goal solve3672 solve3673
theorem solve3670 : AffineWireTree.Solves t3670 goal := N3670.conclusion
theorem solve3669 : AffineWireTree.Solves t3669 goal := AffineWireTree.combine t3669 l3669 goal solve3670 solve3671
theorem solve3668 : AffineWireTree.Solves t3668 goal := N3668.conclusion
theorem solve3667 : AffineWireTree.Solves t3667 goal := N3667.conclusion
theorem solve3666 : AffineWireTree.Solves t3666 goal := AffineWireTree.combine t3666 l3666 goal solve3667 solve3668
theorem solve3665 : AffineWireTree.Solves t3665 goal := N3665.conclusion
theorem solve3664 : AffineWireTree.Solves t3664 goal := AffineWireTree.combine t3664 l3664 goal solve3665 solve3666
theorem solve3663 : AffineWireTree.Solves t3663 goal := AffineWireTree.combine t3663 l3663 goal solve3664 solve3669
theorem solve3662 : AffineWireTree.Solves t3662 goal := AffineWireTree.combine t3662 l3662 goal solve3663 solve3674
theorem solve3661 : AffineWireTree.Solves t3661 goal := N3661.conclusion
theorem solve3660 : AffineWireTree.Solves t3660 goal := N3660.conclusion
theorem solve3659 : AffineWireTree.Solves t3659 goal := AffineWireTree.combine t3659 l3659 goal solve3660 solve3661
theorem solve3658 : AffineWireTree.Solves t3658 goal := N3658.conclusion
theorem solve3657 : AffineWireTree.Solves t3657 goal := AffineWireTree.combine t3657 l3657 goal solve3658 solve3659
theorem solve3656 : AffineWireTree.Solves t3656 goal := N3656.conclusion
theorem solve3655 : AffineWireTree.Solves t3655 goal := AffineWireTree.combine t3655 l3655 goal solve3656 solve3657
theorem solve3654 : AffineWireTree.Solves t3654 goal := AffineWireTree.combine t3654 l3654 goal solve3655 solve3662
theorem solve3653 : AffineWireTree.Solves t3653 goal := N3653.conclusion
theorem solve3652 : AffineWireTree.Solves t3652 goal := N3652.conclusion
theorem solve3651 : AffineWireTree.Solves t3651 goal := AffineWireTree.combine t3651 l3651 goal solve3652 solve3653
theorem solve3650 : AffineWireTree.Solves t3650 goal := N3650.conclusion
theorem solve3649 : AffineWireTree.Solves t3649 goal := N3649.conclusion
theorem solve3648 : AffineWireTree.Solves t3648 goal := N3648.conclusion
theorem solve3647 : AffineWireTree.Solves t3647 goal := AffineWireTree.combine t3647 l3647 goal solve3648 solve3649
theorem solve3646 : AffineWireTree.Solves t3646 goal := N3646.conclusion
theorem solve3645 : AffineWireTree.Solves t3645 goal := AffineWireTree.combine t3645 l3645 goal solve3646 solve3647
theorem solve3644 : AffineWireTree.Solves t3644 goal := AffineWireTree.combine t3644 l3644 goal solve3645 solve3650
theorem solve3643 : AffineWireTree.Solves t3643 goal := AffineWireTree.combine t3643 l3643 goal solve3644 solve3651
theorem solve3642 : AffineWireTree.Solves t3642 goal := N3642.conclusion
theorem solve3641 : AffineWireTree.Solves t3641 goal := N3641.conclusion
theorem solve3640 : AffineWireTree.Solves t3640 goal := AffineWireTree.combine t3640 l3640 goal solve3641 solve3642
theorem solve3639 : AffineWireTree.Solves t3639 goal := N3639.conclusion
theorem solve3638 : AffineWireTree.Solves t3638 goal := AffineWireTree.combine t3638 l3638 goal solve3639 solve3640
theorem solve3637 : AffineWireTree.Solves t3637 goal := N3637.conclusion
theorem solve3636 : AffineWireTree.Solves t3636 goal := AffineWireTree.combine t3636 l3636 goal solve3637 solve3638
theorem solve3635 : AffineWireTree.Solves t3635 goal := N3635.conclusion
theorem solve3634 : AffineWireTree.Solves t3634 goal := AffineWireTree.combine t3634 l3634 goal solve3635 solve3636
theorem solve3633 : AffineWireTree.Solves t3633 goal := AffineWireTree.combine t3633 l3633 goal solve3634 solve3643
theorem solve3632 : AffineWireTree.Solves t3632 goal := N3632.conclusion
theorem solve3631 : AffineWireTree.Solves t3631 goal := N3631.conclusion
theorem solve3630 : AffineWireTree.Solves t3630 goal := N3630.conclusion
theorem solve3629 : AffineWireTree.Solves t3629 goal := AffineWireTree.combine t3629 l3629 goal solve3630 solve3631
theorem solve3628 : AffineWireTree.Solves t3628 goal := AffineWireTree.combine t3628 l3628 goal solve3629 solve3632
theorem solve3627 : AffineWireTree.Solves t3627 goal := N3627.conclusion
theorem solve3626 : AffineWireTree.Solves t3626 goal := AffineWireTree.combine t3626 l3626 goal solve3627 solve3628
theorem solve3625 : AffineWireTree.Solves t3625 goal := N3625.conclusion
theorem solve3624 : AffineWireTree.Solves t3624 goal := N3624.conclusion
theorem solve3623 : AffineWireTree.Solves t3623 goal := AffineWireTree.combine t3623 l3623 goal solve3624 solve3625
theorem solve3622 : AffineWireTree.Solves t3622 goal := AffineWireTree.combine t3622 l3622 goal solve3623 solve3626
theorem solve3621 : AffineWireTree.Solves t3621 goal := AffineWireTree.combine t3621 l3621 goal solve3622 solve3633
theorem solve3620 : AffineWireTree.Solves t3620 goal := AffineWireTree.combine t3620 l3620 goal solve3621 solve3654
theorem solve3619 : AffineWireTree.Solves t3619 goal := N3619.conclusion
theorem solve3618 : AffineWireTree.Solves t3618 goal := N3618.conclusion
theorem solve3617 : AffineWireTree.Solves t3617 goal := N3617.conclusion
theorem solve3616 : AffineWireTree.Solves t3616 goal := AffineWireTree.combine t3616 l3616 goal solve3617 solve3618
theorem solve3615 : AffineWireTree.Solves t3615 goal := AffineWireTree.combine t3615 l3615 goal solve3616 solve3619
theorem solve3614 : AffineWireTree.Solves t3614 goal := N3614.conclusion
theorem solve3613 : AffineWireTree.Solves t3613 goal := N3613.conclusion
theorem solve3612 : AffineWireTree.Solves t3612 goal := N3612.conclusion
theorem solve3611 : AffineWireTree.Solves t3611 goal := AffineWireTree.combine t3611 l3611 goal solve3612 solve3613
theorem solve3610 : AffineWireTree.Solves t3610 goal := AffineWireTree.combine t3610 l3610 goal solve3611 solve3614
theorem solve3609 : AffineWireTree.Solves t3609 goal := AffineWireTree.combine t3609 l3609 goal solve3610 solve3615
theorem solve3608 : AffineWireTree.Solves t3608 goal := N3608.conclusion
theorem solve3607 : AffineWireTree.Solves t3607 goal := N3607.conclusion
theorem solve3606 : AffineWireTree.Solves t3606 goal := AffineWireTree.combine t3606 l3606 goal solve3607 solve3608
theorem solve3605 : AffineWireTree.Solves t3605 goal := AffineWireTree.combine t3605 l3605 goal solve3606 solve3609
theorem solve3604 : AffineWireTree.Solves t3604 goal := N3604.conclusion
theorem solve3603 : AffineWireTree.Solves t3603 goal := N3603.conclusion
theorem solve3602 : AffineWireTree.Solves t3602 goal := N3602.conclusion
theorem solve3601 : AffineWireTree.Solves t3601 goal := AffineWireTree.combine t3601 l3601 goal solve3602 solve3603
theorem solve3600 : AffineWireTree.Solves t3600 goal := N3600.conclusion
theorem solve3599 : AffineWireTree.Solves t3599 goal := N3599.conclusion
theorem solve3598 : AffineWireTree.Solves t3598 goal := AffineWireTree.combine t3598 l3598 goal solve3599 solve3600
theorem solve3597 : AffineWireTree.Solves t3597 goal := AffineWireTree.combine t3597 l3597 goal solve3598 solve3601
theorem solve3596 : AffineWireTree.Solves t3596 goal := AffineWireTree.combine t3596 l3596 goal solve3597 solve3604
theorem solve3595 : AffineWireTree.Solves t3595 goal := N3595.conclusion
theorem solve3594 : AffineWireTree.Solves t3594 goal := N3594.conclusion
theorem solve3593 : AffineWireTree.Solves t3593 goal := AffineWireTree.combine t3593 l3593 goal solve3594 solve3595
theorem solve3592 : AffineWireTree.Solves t3592 goal := N3592.conclusion
theorem solve3591 : AffineWireTree.Solves t3591 goal := N3591.conclusion
theorem solve3590 : AffineWireTree.Solves t3590 goal := AffineWireTree.combine t3590 l3590 goal solve3591 solve3592
theorem solve3589 : AffineWireTree.Solves t3589 goal := AffineWireTree.combine t3589 l3589 goal solve3590 solve3593
theorem solve3588 : AffineWireTree.Solves t3588 goal := N3588.conclusion
theorem solve3587 : AffineWireTree.Solves t3587 goal := AffineWireTree.combine t3587 l3587 goal solve3588 solve3589
theorem solve3586 : AffineWireTree.Solves t3586 goal := AffineWireTree.combine t3586 l3586 goal solve3587 solve3596
theorem solve3585 : AffineWireTree.Solves t3585 goal := AffineWireTree.combine t3585 l3585 goal solve3586 solve3605
theorem solve3584 : AffineWireTree.Solves t3584 goal := AffineWireTree.combine t3584 l3584 goal solve3585 solve3620
theorem solve3583 : AffineWireTree.Solves t3583 goal := N3583.conclusion
theorem solve3582 : AffineWireTree.Solves t3582 goal := N3582.conclusion
theorem solve3581 : AffineWireTree.Solves t3581 goal := AffineWireTree.combine t3581 l3581 goal solve3582 solve3583
theorem solve3580 : AffineWireTree.Solves t3580 goal := N3580.conclusion
theorem solve3579 : AffineWireTree.Solves t3579 goal := AffineWireTree.combine t3579 l3579 goal solve3580 solve3581
theorem solve3578 : AffineWireTree.Solves t3578 goal := N3578.conclusion
theorem solve3577 : AffineWireTree.Solves t3577 goal := N3577.conclusion
theorem solve3576 : AffineWireTree.Solves t3576 goal := N3576.conclusion
theorem solve3575 : AffineWireTree.Solves t3575 goal := N3575.conclusion
theorem solve3574 : AffineWireTree.Solves t3574 goal := AffineWireTree.combine t3574 l3574 goal solve3575 solve3576
theorem solve3573 : AffineWireTree.Solves t3573 goal := N3573.conclusion
theorem solve3572 : AffineWireTree.Solves t3572 goal := AffineWireTree.combine t3572 l3572 goal solve3573 solve3574
theorem solve3571 : AffineWireTree.Solves t3571 goal := AffineWireTree.combine t3571 l3571 goal solve3572 solve3577
theorem solve3570 : AffineWireTree.Solves t3570 goal := AffineWireTree.combine t3570 l3570 goal solve3571 solve3578
theorem solve3569 : AffineWireTree.Solves t3569 goal := AffineWireTree.combine t3569 l3569 goal solve3570 solve3579
theorem solve3568 : AffineWireTree.Solves t3568 goal := N3568.conclusion
theorem solve3567 : AffineWireTree.Solves t3567 goal := N3567.conclusion
theorem solve3566 : AffineWireTree.Solves t3566 goal := N3566.conclusion
theorem solve3565 : AffineWireTree.Solves t3565 goal := N3565.conclusion
theorem solve3564 : AffineWireTree.Solves t3564 goal := N3564.conclusion
theorem solve3563 : AffineWireTree.Solves t3563 goal := AffineWireTree.combine t3563 l3563 goal solve3564 solve3565
theorem solve3562 : AffineWireTree.Solves t3562 goal := N3562.conclusion
theorem solve3561 : AffineWireTree.Solves t3561 goal := AffineWireTree.combine t3561 l3561 goal solve3562 solve3563
theorem solve3560 : AffineWireTree.Solves t3560 goal := AffineWireTree.combine t3560 l3560 goal solve3561 solve3566
theorem solve3559 : AffineWireTree.Solves t3559 goal := AffineWireTree.combine t3559 l3559 goal solve3560 solve3567
theorem solve3558 : AffineWireTree.Solves t3558 goal := AffineWireTree.combine t3558 l3558 goal solve3559 solve3568
theorem solve3557 : AffineWireTree.Solves t3557 goal := AffineWireTree.combine t3557 l3557 goal solve3558 solve3569
theorem solve3556 : AffineWireTree.Solves t3556 goal := AffineWireTree.combine t3556 l3556 goal solve3557 solve3584
end W113Vega13.C04

namespace W113Vega13.PhysicalCase
open scoped BigOperators
open AffineClosure QuadraticCertificate CanonicalCaseTable C04 FlatVega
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1.H2 := by
  intro w cut hpos hneg h1 h2 low0 low3 low4 hn hmass hp h10 h30 h43 hP hD hI
  have hQ' : 4 < 25 * (∑ x, ∑ y, if Adj x y then w x * w y else 0) := by
    rw [quadratic_eq_classical]
    exact hD
  have hw : Admissible w := ⟨hn, hmass, hp, h10, h30, h43, hP, hQ', hI⟩
  have fixed : chosen w = OuterForms.bits 4 := by
    funext j
    fin_cases j
    · change decide (11 / 50 ≤ pairMass w 0) = false
      rw [pair0]
      exact decide_eq_false (not_le.mpr low0)
    · change decide (11 / 50 ≤ pairMass w 1) = false
      rw [pair1]
      exact decide_eq_false (not_le.mpr h1)
    · change decide (11 / 50 ≤ pairMass w 2) = true
      rw [pair2]
      exact decide_eq_true h2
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
    have v0 : Valid t0 x := CanonicalCaseTable.valid 4 true w hw hc
    have e0 : evalLinear l0 x = signedMass w 4412 := eval_mask w 4412 l0 (by decide +kernel)
    have v1792 : Valid t1792 x := by
      refine push_valid 38 t0 ⟨negLinear l0, true⟩ x v0 ?_
      change 0 < evalLinear (negLinear l0) x
      rw [evalLinear_neg, e0]
      exact neg_pos.mpr (hneg 4412 (by decide))
    have e1792 : evalLinear l1792 x = signedMass w 4413 := eval_mask w 4413 l1792 (by decide +kernel)
    have v2808 : Valid t2808 x := by
      refine push_valid 38 t1792 ⟨negLinear l1792, true⟩ x v1792 ?_
      change 0 < evalLinear (negLinear l1792) x
      rw [evalLinear_neg, e1792]
      exact neg_pos.mpr (hneg 4413 (by decide))
    have e2808 : evalLinear l2808 x = signedMass w 3271 := eval_mask w 3271 l2808 (by decide +kernel)
    have v2809 : Valid t2809 x := by
      refine push_valid 38 t2808 ⟨l2808, false⟩ x v2808 ?_
      change 0 ≤ evalLinear l2808 x
      rw [e2808]
      exact hpos 3271 (by decide)
    have e2809 : evalLinear l2809 x = signedMass w 3207 := eval_mask w 3207 l2809 (by decide +kernel)
    have v2887 : Valid t2887 x := by
      refine push_valid 38 t2809 ⟨negLinear l2809, true⟩ x v2809 ?_
      change 0 < evalLinear (negLinear l2809) x
      rw [evalLinear_neg, e2809]
      exact neg_pos.mpr (hneg 3207 (by decide))
    have e2887 : evalLinear l2887 x = signedMass w 2364 := eval_mask w 2364 l2887 (by decide +kernel)
    have v3261 : Valid t3261 x := by
      refine push_valid 38 t2887 ⟨negLinear l2887, true⟩ x v2887 ?_
      change 0 < evalLinear (negLinear l2887) x
      rw [evalLinear_neg, e2887]
      exact neg_pos.mpr (hneg 2364 (by decide))
    have e3261 : evalLinear l3261 x = signedMass w 5767 := eval_mask w 5767 l3261 (by decide +kernel)
    have v3517 : Valid t3517 x := by
      refine push_valid 38 t3261 ⟨negLinear l3261, true⟩ x v3261 ?_
      change 0 < evalLinear (negLinear l3261) x
      rw [evalLinear_neg, e3261]
      exact neg_pos.mpr (hneg 5767 (by decide))
    have e3517 : evalLinear l3517 x = signedMass w 1731 := eval_mask w 1731 l3517 (by decide +kernel)
    have v3518 : Valid t3518 x := by
      refine push_valid 38 t3517 ⟨l3517, false⟩ x v3517 ?_
      change 0 ≤ evalLinear l3517 x
      rw [e3517]
      exact hpos 1731 (by decide)
    have e3518 : evalLinear l3518 x = signedMass w 2365 := eval_mask w 2365 l3518 (by decide +kernel)
    have v3556 : Valid t3556 x := by
      refine push_valid 38 t3518 ⟨negLinear l3518, true⟩ x v3518 ?_
      change 0 < evalLinear (negLinear l3518) x
      rw [evalLinear_neg, e3518]
      exact neg_pos.mpr (hneg 2365 (by decide))
    exact solve3556 x (fun j => hw.nonneg _) (weights_mass w hw) v3556
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1.H2 := W113Vega13.PhysicalCase.solution
