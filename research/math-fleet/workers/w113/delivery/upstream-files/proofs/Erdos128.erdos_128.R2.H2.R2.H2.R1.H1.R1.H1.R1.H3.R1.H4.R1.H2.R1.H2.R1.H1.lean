import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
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

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
def t0 := roots 8 true
def l0 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t1 := AffineClosure.positive t0 l0
def l1 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t565 := AffineClosure.negative t1 l1
def l565 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t643 := AffineClosure.negative t565 l565
def l643 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t644 := AffineClosure.positive t643 l643
def l644 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,1,-1]
def t645 := AffineClosure.positive t644 l644
def l645 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t646 := AffineClosure.positive t645 l645
def l646 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t647 := AffineClosure.positive t646 l646
def l647 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t648 := AffineClosure.positive t647 l647
def l648 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t649 := AffineClosure.positive t648 l648
def t650 := AffineClosure.negative t648 l648
def l650 : Linear 13 := ![1,1,-1,1,1,-1,-1,-1,-1,1,1,1,-1]
def t651 := AffineClosure.positive t650 l650
def l651 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t652 := AffineClosure.positive t651 l651
def t653 := AffineClosure.negative t651 l651
def t654 := AffineClosure.negative t650 l650
def t655 := AffineClosure.negative t647 l647
def l655 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t656 := AffineClosure.positive t655 l655
def l656 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t657 := AffineClosure.positive t656 l656
def l657 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t658 := AffineClosure.positive t657 l657
def t659 := AffineClosure.negative t657 l657
def l659 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,1]
def t660 := AffineClosure.positive t659 l659
def l660 : Linear 13 := ![1,-1,1,1,-1,-1,1,-1,1,1,1,1,-1]
def t661 := AffineClosure.positive t660 l660
def l661 : Linear 13 := ![1,-1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t662 := AffineClosure.positive t661 l661
def l662 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t663 := AffineClosure.positive t662 l662
def t664 := AffineClosure.negative t662 l662
def l664 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t665 := AffineClosure.positive t664 l664
def t666 := AffineClosure.negative t664 l664
def t667 := AffineClosure.negative t661 l661
def t668 := AffineClosure.negative t660 l660
def t669 := AffineClosure.negative t659 l659
def t670 := AffineClosure.negative t656 l656
def t671 := AffineClosure.negative t655 l655
def l671 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t672 := AffineClosure.positive t671 l671
def l672 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t673 := AffineClosure.positive t672 l672
def t674 := AffineClosure.negative t672 l672
def l674 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t675 := AffineClosure.positive t674 l674
def l675 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t676 := AffineClosure.positive t675 l675
def t677 := AffineClosure.negative t675 l675
def l677 : Linear 13 := ![1,1,-1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t678 := AffineClosure.positive t677 l677
def t679 := AffineClosure.negative t677 l677
def t680 := AffineClosure.negative t674 l674
def t681 := AffineClosure.negative t671 l671
def t682 := AffineClosure.negative t646 l646
def t683 := AffineClosure.negative t645 l645
def l683 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t684 := AffineClosure.positive t683 l683
def l684 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t685 := AffineClosure.positive t684 l684
def l685 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t686 := AffineClosure.positive t685 l685
def l686 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t687 := AffineClosure.positive t686 l686
def t688 := AffineClosure.negative t686 l686
def t689 := AffineClosure.negative t685 l685
def t690 := AffineClosure.negative t684 l684
def t691 := AffineClosure.negative t683 l683
end W113Vega13.C08

namespace W113Vega13.C08.N649
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t649
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t649.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x249426af551a4c81eb2,0x121011000011,[.raw 2 0x3775ff5 19 0x130020534052d0a2c0420021d021802100a0f]⟩,⟨2,0xe712a033a4f2753c84,0x111011000012,[.raw 2 0x3575ff7 30 0x1300201e1344b327d2c062b012a322701fa240a1f1e1e1e18461101fa17]⟩,⟨2,0x1f2e64621799b40df24,0x1001001020011,[.raw 2 0x1f7dff5 28 0x133027d30052b3220041e021d021c021b041a32183010080f018c17]⟩,⟨2,0x19ef371857c0ea514fe,0x1001001010021,[.raw 2 0x1f7ddfd 8 0x133020127020b04]⟩,⟨2,0x2bf39085bb9f17aa94,0x1101001020011,[.raw 2 0x177dff5 13 0x133020b04012b192701261907]⟩,⟨2,0x10d16909e57376041fe,0x1101001010021,[.raw 2 0x177ddfd 8 0x133020b04012702]⟩,⟨2,0x20b0c751ebb2784aa46,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x12e020127020b04]⟩,⟨2,0x11805d7af2e6b591016,0x1000100111102,[.raw 2 0x1fdf55f 30 0x1e1344b327d2c062b012a322701fa240a1f1e1e1e18461101fa17013002]⟩,⟨2,0x2e0e174cf618111dd2,0x1001010111002,[.raw 2 0x1f7757f 8 0x134020704013202]⟩,⟨2,0xa805f8e5fa2b891f54,0x1020100111100,[.raw 2 0x1fdf55f 19 0x534052d0a2c0420021d021802100a0f013002]⟩,⟨2,0x1367f169c68b5ccfdbc,0x1001000111002,[.raw 2 0x1f7f57f 27 0x134021932192f062b012a01fa240a1f3c1e3c1b0a0f320e02c515]⟩,⟨2,0x14183b01c87269ee68,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04012e02]⟩,⟨2,0x111f97867edc02f3f4c,0x110101000112,[.raw 2 0x35ddfd7 8 0x132020134020704]⟩,⟨2,0x85e3807620cfe4e8e6,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x10f53ca928d6deddb8e,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x250f28e5439c9f94f68,0x1020010000111,[.raw 2 0x1ff7fd5 19 0x12c0205340a30052d0420021d021802100a0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t649.length) := [(0x1fadb7eab8ed4f2d4a,3,40),(0x8bb974b9c601fc58ec,13,14),(0x8eba6f8af969da61d6,13,49),(0x28b3fe0b40961038672,14,44),(0xee1c13392a13e694e,15,43),(0x5ffd5fc41439a62dd78,15,44),(0x13375f0e4c40b08757e,15,52),(0x54a10612d48d3a70328,16,16),(0x499d7eba5e9991b2be8,16,17),(0x5193be9f41b4fbe2b0,16,26),(0x8dd11def32bed8dcce,16,43),(0x71227cbbb2257f05dca,16,44),(0x6634a3cdf190d765ba6,16,52),(0x18a8f987d76cc8debd0,17,17),(0x2c990d441fa6346fac,17,19),(0x29a3f695798dbbc0014,17,32),(0x46af99006a3e70d428,17,43),(0x3f5b6fd571da9e5a94,19,32),(0x27d37872009917002d0,19,51),(0x30c91a2194f622688c,20,20),(0x13bb43dfbea20058e50,20,26),(0x987db35c020673b6e8,20,27),(0x366db2448f1cae8fe4,20,30),(0x1ce5f56df69f9065108,20,31),(0x80fe42fd6c15f34e4,21,29),(0x88c69524d69f695fb2,21,39),(0xfc82db2d692ddcbb70,22,25),(0x1da00d7a7f55940315c,23,24),(0x10e8bc8e749f2ee1c04,23,39),(0x465f3545e81e276268,24,30),(0xc4488e8f4526e478c,24,31),(0x36064cc08def40b55c,24,38),(0x137e5fa08a8d41b9c4,24,41),(0x3c25f046d40ceb0e82,24,42),(0x7ac1e2640ef6a4c134,25,29),(0x98f84d89d396753618,25,49),(0x2864b53a30df6aaa360,25,52),(0x27718263c707d958238,26,45),(0xb63830061f41a002794,26,51),(0x44441f59f2f46392260,26,52),(0x13afa0169a4b065ff4,27,38),(0x1099d6f7323b4ffc0b4,27,45),(0x12477a8a3fa7afe6f88,27,51),(0x421b400b6cc939f1974,28,30),(0x32ff0703a45ccd30db2,28,51),(0x235780e06e5ba413fac,29,31),(0x161ffd22792d7b83dc,29,38),(0x58eee1fc2f9307a9b6,29,42),(0x2c81870150a8fb24f6,29,43),(0x35d00c931db47b8d8a4,29,47),(0x150ea30ef00a6aa1aa6,30,52),(0x3657e0a0c5f643c8f0,32,32),(0x18d8506ab35ca4b350,32,43),(0x4107088e39310b6410,33,43),(0x33ee09b1d56242101c4,33,51),(0x12fd2e03cc56ee20c08,33,52),(0x65b389eda16c3bc66e,36,43),(0xf97ed3e73dc13ce11d,38,39),(0xac96288aef1dd60fb,38,43),(0x2ede59c100ffcb714f,38,48),(0x25321c11609077241c,38,49),(0x424ec2c883ecc724f,39,40),(0xf3bdc940c12b4b42b,39,42),(0x10ad511543cd3d08af,40,43),(0x2764f0a554ed0900f1,40,48),(0x24702c2ff2d274ec61,40,49),(0xe2282853cc4579a5d4,40,52),(0x292f01373c3ee84675,41,50),(0x29b14efc684fb8d4d,41,51),(0x397aaec82b3b4744bf,41,52),(0x22b41059002ce51061,42,44),(0x1acebdc40bc2e4b699,42,51),(0x69b94ee8b1560d7930,43,44),(0x613137e8540370e662,43,51),(0x6f8e9c5325e13da43d,43,52)]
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
theorem conclusion : AffineWireTree.Solves t649 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N649

namespace W113Vega13.C08.N652
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t652
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t652.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1f7d8,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,43076,0x1001001210001,[.raw 2 0x1f7ddfd 19 0x12e02053505341422021f041e02180210140f]⟩,⟨2,0x2dbae,0x1001001010021,[.raw 2 0x1f7ddfd 19 0x13302053505341422021f041e02180210140f]⟩,⟨2,0x285cd,0x1101001010021,[.raw 2 0x177ddfd 8 0x133020b04012702]⟩,⟨2,65652,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x4e553,0x110012000111,[.raw 2 0x35f7fd5 8 0x136020b04012d02]⟩,⟨2,43692,0x1020010000111,[.raw 2 0x1ff7fd5 25 0x12c020f350f30142d0a250a220a20021e021d021c04182815]⟩,⟨2,50,0x1001102111000,[.raw 2 0x1f5f57f 8 0x12d020136020b04]⟩,⟨2,45061,0x110110201110,[.raw 2 0x35d7f57 19 0x53505341422021f041e02180210140f012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t652.length) := [(21436,0,0),(42861,0,1),(42576,0,2),(43070,0,3),(43496,0,4),(42712,0,5),(43432,0,6),(42626,0,7),(43069,0,8),(42898,0,9),(41965,0,10),(43916,0,11),(42774,0,12),(20917,1,1),(42529,1,2),(43227,1,3),(43735,1,4),(42877,1,5),(43225,1,6),(43293,1,7),(43203,1,8),(43900,1,9),(42484,1,10),(42571,1,11),(42453,1,12),(20967,2,2),(43210,2,3),(42514,2,4),(43899,2,5),(43611,2,6),(42322,2,7),(43740,2,8),(43681,2,9),(43185,2,10),(42614,2,11),(42396,2,12),(0x19a048,2,53),(21513,3,3),(42808,3,4),(42175,3,5),(42583,3,6),(43252,3,7),(42841,3,8),(42176,3,9),(42693,3,10),(43560,3,11),(43574,3,12),(0x47830,3,34),(0xe302c,3,37),(7497,3,38),(68325,3,43),(0xf5237,3,51),(21095,4,4),(42995,4,5),(42677,4,6),(42274,4,7),(43009,4,8),(42126,4,9),(43341,4,10),(42812,4,11),(43246,4,12),(21800,5,5),(42351,5,6),(43001,5,7),(41834,5,8),(43567,5,9),(43791,5,10),(41182,5,11),(42137,5,12),(20979,6,6),(43475,6,7),(42364,6,8),(42379,6,9),(43493,6,10),(42040,6,11),(43349,6,12),(21213,7,7),(43664,7,8),(42279,7,9),(42665,7,10),(44294,7,11),(43430,7,12),(21234,8,8),(42071,8,9),(42561,8,10),(43593,8,11),(43709,8,12),(21087,9,9),(43976,9,10),(42262,9,11),(42924,9,12),(0x1c394a,9,16),(0x72942,9,24),(0x1ec35,9,38),(0x24139,9,40),(0x630c7b,9,51),(0x3408de,9,52),(21423,10,10),(42793,10,11),(41899,10,12),(21319,11,11),(44172,11,12),(0x4c3e2,11,43),(21689,12,12),(0x1450fc,12,53),(26781,14,52),(84828,14,53),(6420,15,53),(0x90abf,16,44),(5320,17,38),(0x34532,17,52),(45148,17,53),(0xd3858,18,34),(0x97d13,18,36),(1524,18,40),(0x567a3,18,48),(89656,18,51),(73291,18,53),(0x3224f,19,48),(0x44d9e,20,53),(2920,22,48),(0x1c322,22,53),(24829,23,53),(58128,24,29),(8950,24,32),(0x15ef6f,24,34),(0x82b50,24,44),(0x55078,24,46),(56107,24,53),(0x139a05,24,54),(0x5afe6,25,44),(96724,26,48),(1491,26,53),(0x274c9,28,48),(0x255ad,28,51),(10121,31,43),(0x20961,31,53),(0x4e342,32,35),(29228,32,43),(0x23119,33,48),(13326,34,34),(6755,34,40),(0x16a75a,34,44),(0xe09ee,34,45),(0xd6d1b,34,46),(0x282d92,35,48),(0x1ef123,35,50),(0x8c493,35,54),(65109,36,44),(0xaf343,36,46),(2600,38,43),(14954,38,50),(23403,38,54),(0xa0044,39,48),(3315,40,43),(9978,41,44),(19220,42,53),(75698,43,44),(70400,43,48),(19531,43,50),(0x32d5a,43,51),(0xb5c51,44,44),(0x177d4e,44,52),(0xeb4b5,45,51),(0xa0753,46,51),(0x405e4,48,50),(0x2f3b37,48,54),(0x32daa,50,51),(0x16eeba,50,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1305,![23,-8,-40,15,-22,5,-3,-4,35,3,22,-34,6]),(99,![14,-3,-14,20,2,-40,-1,20,23,-23,-25,38,33]),(503,![6,-36,6,7,32,-23,-10,40,-4,34,-12,-30,-9]),(722,![25,20,28,-15,-13,-21,-40,16,-25,-32,25,-29,24])]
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
theorem conclusion : AffineWireTree.Solves t652 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N652

namespace W113Vega13.C08.N653
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t653
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t653.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x708e4645a52f0cb50242e,0x121011000011,[.raw 2 0x3775ff5 23 0x130022d3605332d2d5f2c022b282016140212020f6413]⟩,⟨2,0x5540fc2d84eeeb214eddc,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x12e020134020304]⟩,⟨2,0x93c6f8452c40bd8bc07da,0x1001001210001,[.raw 2 0x1f7ddfd 19 0x12e02053505341422021f041e02180210140f]⟩,⟨2,0x13260370599a3ad8ce79e,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0x3679981e7c47f73ce7bae,0x1001002111001,[.raw 2 0x1f7f57d 8 0x12e020304013402]⟩,⟨2,0x18565b82616a423c0b2b6,0x1001000111021,[.raw 2 0x1f7f57d 10 0x1330222020306013402]⟩,⟨2,0x71bd9bda8f44fce651952,0x1101001010021,[.raw 2 0x177ddfd 8 0x133020b04012702]⟩,⟨2,0x1bcbae264f68b5989795c,0x1001001010021,[.raw 2 0x1f7ddfd 19 0x13302053505341422021f041e02180210140f]⟩,⟨2,0x62dfc446e6a23ab038c86,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c020136020604]⟩,⟨2,0x575776653f0218adeceaa,0x1020010000111,[.raw 2 0x1ff7fd5 29 0x12c0214360a351e30192d0f2701260a230e20061d081c021902144b19]⟩,⟨2,0x111d5ea3e16be0c73a536,0x121101111000,[.raw 2 0x375d57f 29 0x14360a351e30192d0f2701260a230e20061d081c021902144b19012c02]⟩,⟨2,0x4b85922e76b88acf6e008,0x1001001020011,[.raw 2 0x1f7dff5 25 0x1330205351430012b0a220820061e021b0a180410080f2815]⟩,⟨2,0x71379ded7bbf90f78bb8,0x2101100111000,[.raw 2 0x375f57f 8 0x13602012c020604]⟩,⟨2,0x106d521e6b419c4f498a0,0x2010010001111,[.raw 2 0x3df7f55 12 0x12c02030401360134012e06]⟩,⟨2,0x28df920d2380aea90408a,0x1020100111100,[.raw 2 0x1fdf55f 23 0x2d3605332d2d5f2c022b282016140212020f6413013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t653.length) := [(0x10f580b0a401fabe7ba70,3,40),(0xaad763e798ed873f1ac0,14,43),(0x7f056fdf77928dd83935c,14,44),(0x14b528ed85e3cd36c306e8,16,34),(0x6b61af8a6d67962f3fce,16,43),(0x2673f0cbe593d257d6a00c,16,44),(0x33dfa50bceb6db810a25f2,16,54),(0x264c06e0b33475b19cf3c,17,17),(0x2238c0c749baa7958434,17,30),(0x34e9ddabd991788cbc62,17,51),(0x14b6590191be7ba41a9e2,18,43),(0x55b8d0482156f07fef196,18,45),(0x6d588f8d52506667d40a0,18,51),(0x227616c6116b1128ac230,18,54),(0x1c0858d4072325f38649a,19,46),(0x1896081dc6536079d04e0,19,54),(0x5d6a2c5191ce2c23808c8,20,22),(0x7073766286f58a3acef88,21,24),(0x6e6fb43724f97d1b8dbaa,21,53),(0x10c1293a653c903a88c9c,22,25),(0xbb87d7427a26cfaa3570,22,40),(0x174a4b3cb700933633e4,22,41),(0xb58e20173a3e098900876,22,44),(0x5bf0837b63ae5f524f790,22,51),(0x264c06e0b33475b19cf3c,23,24),(0x4652ec8f0d522cc638fec,24,25),(0x4baba6a87033fac560eb4,24,26),(0x3e3d68364ab5b7eee6e4,24,27),(0x5e9c25d3d1adf06a442cc,24,31),(0x141b7b34d90f9ee256920,24,33),(0x1881511f472310d23d8ae,24,38),(0xff8ab982799e2d4634f6,24,41),(0x11986f968d3f976891b0,24,42),(0x14b4eab18ac19deffffd2c,25,46),(0x1ba3e54568dbcf2a30e90e,25,53),(0x42a0c79c80a2d5c5cedb4,26,32),(0x22df46f9691931d2748ae2,26,51),(0xe24deb6f890bb87e4df88,26,54),(0x1de782678409fe4dbad9c,27,32),(0x4f7306883dbffdbcdbc,27,38),(0x83e16efd265247678c49e,27,39),(0x10bcebb5a492701deb72dc,27,45),(0x1a611a27a5d362e4798ae2,27,48),(0x3d8a72a14209a316a1c62,27,51),(0x12e8f33c7129e02571bc4c,27,52),(0x725d900505820d943812e,28,48),(0x4b5b9497379c53f393c72,28,51),(0x39d4c3a27a22920a561b4,29,31),(0x97163bd2aeb011b4e41c,30,32),(0x85b18418314cdb2c9a16,30,53),(0x808ebdbdcf2a2398434,31,43),(0x87b7421608244b897d2d8,31,53),(0x18a1fac67d4ace1cc8e64,32,32),(0x1ef5d7c1cd813f12477eb4,32,35),(0x29da8aa18ea346dd0cc2,32,43),(0xd0cec1dbed37b405fafc,33,43),(0x11a20cd872a3586f8c4e86,33,51),(0x88c587353aed89e66cb80,33,53),(0x11182372247edb0a85ff6,34,42),(0x1915a6996e0083723fcf0,35,38),(0x5e2e00ac5166e18555d4,35,42),(0x5608c1f79352cbff3259,38,39),(0x22f1371a4b2c4e81de36,38,43),(0x2c521a7492d82c653cf0a,38,50),(0x199e5f736449893dfc793,38,53),(0x3cd6321056126deadb95,39,42),(0x2f3b6330ba5edd550175,40,43),(0x2bcf24360efa4177a16f,40,46),(0x1738cf1413b72cbb8afb2,41,46),(0xfbb8069cc1fd0f399768,41,50),(0x3ae1744924fa200883c40,42,51),(0x51c483b1bc95de148af7b,43,44),(0x6bc4709adb2515e6f568,43,50),(0x25c596da1f456fb35f427,43,51),(0x1c13da7b0c7a675ce5752,43,52),(0x46d7829fb82d9033d8f8d,43,54),(0x1585dd8e28c0de0f0a6526,44,44)]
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
theorem conclusion : AffineWireTree.Solves t653 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N653

namespace W113Vega13.C08.N654
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t654
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t654.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xb082f4613bb570f747ee,0x111012000011,[.raw 2 0x3577ff5 23 0x130020a350f33052c0a240a220620021802111e031413]⟩,⟨2,0x67c880954cfe5205f30,0x1001001010021,[.raw 2 0x1f7ddfd 8 0x133020127020b04]⟩,⟨2,0x8181ae56057f214ad906,0x1101001010021,[.raw 2 0x177ddfd 8 0x133020b04012702]⟩,⟨2,0x3082a56989b63368c7cc,0x1000102111100,[.raw 2 0x1fdf55f 23 0xa350f33052c0a240a220620021802111e031413013002]⟩,⟨2,0x2af44bd2e66be6a1aa9c,0x1001001020011,[.raw 2 0x1f7dff5 28 0x133027d30052b3220041e021d021c021b041a32183010080f018c17]⟩,⟨2,0x44eff8e5301d2d5d432c,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x12e020127020b04]⟩,⟨2,0x164eb910f2cee6150d02,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0x180f29506c6900488192,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x12e020134020304]⟩,⟨2,0x3364d7113d660be1a3b4,0x1001001021011,[.raw 2 0x1f7df75 15 0x1330203041934012b012632221909]⟩,⟨2,0xc487137e3f4385b91cd0,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t654.length) := [(0x2038706f21ee85d664b78,3,16),(0x630e018a83c1c0c83108,3,18),(0x27b6ecdfefe67aa917c0,3,23),(0x10af665af741c0b9698,3,26),(0x3bfa122059ce80807b70,3,40),(0x383ebf6b720315c2f8428,9,25),(0x1610796a8f77f5ad29108,9,30),(0x169d94a2e49eb79cd4dc4,11,16),(0x3f81a03f3074d1c0d20,11,43),(0xb85e5c31bf125faf2fa,13,43),(0x553b365a5e625c67118,14,29),(0x132688640cb0c8c474fca,14,39),(0x1aafd6c5ddd92e5fe65e,14,43),(0x77707034cd577792607a,15,44),(0x5a6059200ca13557eeca,15,50),(0x18f96d0613b993f37d30,16,16),(0x2629d2b280513badf480,16,17),(0x3adde7ffcf7adff48088,16,18),(0x2dd1d755243f7e401b4c4,16,34),(0xa52b1efcd7ed0f37a6c,16,43),(0x27161431affe1e071468,16,50),(0x5ede6cd333a9530b9502,16,51),(0x654c072a574567f88324,17,17),(0x4de85a45ff6dd8831884,17,32),(0x4a5bd153be4bbb0816a6,17,51),(0x630e018a83c1c0c83108,18,34),(0xa0e1abbca81f6e024f6,18,43),(0x893c3c9d7a150059cfca,18,51),(0x14e340e1ed05498467784,19,51),(0x29c37241e70eb91110e8,20,24),(0x1a69e1bca870cbac2183c,20,44),(0x22e7de834f65133ef826,20,51),(0xb7ad4b9686be6b4944c,22,24),(0xc434cce45750936073c8,22,39),(0x9d4db5275852d59ae24e,22,51),(0x1a90d8b54a30f72b8e9a,22,52),(0x1c4a6b2ab1070146a644,23,24),(0x5e22753003680b1bd784,24,24),(0x22293d1e1cde632a8708,24,27),(0x51e2ada71857414a4680,24,28),(0x163782136d12258ce178,24,31),(0x5b5c8fec633e08e80cfa,24,45),(0x24ce8adc3013ff7e1c68,26,29),(0x12aceec6a3730f4197258,26,51),(0xff7007e6f970dd1ec48,27,29),(0x3568adb205ed005312e,27,39),(0x1c77139ede8b22000f90c,27,45),(0xace43f088026ab323ad6,27,48),(0xdc36cfee4265b1fe03e6,28,39),(0x128285181d9ec82ac8650,28,51),(0x87ef9c1c53fbc93111c4,28,53),(0x894596200310db3ec6a4,29,31),(0x74c6688eaadfebcb9b7c,29,44),(0x4e26376cd3af45543b9e,29,53),(0x70980d0d72be219e607c,31,48),(0x35f468923566adf20e68,32,32),(0x32b5fc673682c24361e8,32,35),(0x730f55a83351540ffa6,32,43),(0x35f79fa3fa35a6cd5af4,32,46),(0x45ddaa811420dea6e62e,32,50),(0x1206cec3c7c679eb0c3ac,33,34),(0x53ee893367df1794a126,34,40),(0x5bb28ba8b94438054a6,34,41),(0xd192a01dc776a77c904,34,42),(0x353cf430ba4201693aad6,34,53),(0x7c59b7190fd38d2227e,35,43),(0x2b6f2952c7120b8ef977,38,44),(0x2152b032bbdfac67daf6,38,48),(0x4fb7c89cd2551cb43e2,39,40),(0x148b33783a264ea63a192,39,48),(0x33f20cde665e6698dfd,40,43),(0x15b8394935548ffdd234,40,48),(0x5d3c522fedcb263f75,41,43),(0x22990a52511f6d37cd,42,51),(0x63036d9af23a1c618,43,43),(0x828724fb5354286bb8f,43,48),(0x2140811db82cf8ae595b,43,49),(0x22b460a80248b36697916,44,44),(0xe36be78a886ee8c57852,44,49),(0x27ddf516dd08b3818972a,48,48),(0x235e38269da4f14b4b055,48,52),(0x206e42d161b59db51e7c3,48,53)]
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
theorem conclusion : AffineWireTree.Solves t654 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N654

namespace W113Vega13.C08.N658
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t658
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t658.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,41357,0x111021000011,[.raw 2 0x357dff5 12 0x1300201360134012d022408]⟩,⟨2,89845,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1360134012d022408013002]⟩,⟨2,86032,0x1001001210001,[.raw 2 0x1f7ddfd 17 0x12e0205360a22041e021d021802100f0d]⟩,⟨2,33844,0x1001001210011,[.raw 2 0x1f7ddf5 8 0x12e020104013302]⟩,⟨2,34594,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,30819,0x1001010110002,[.raw 2 0x1f775ff 12 0x13502220401360132012d06]⟩,⟨2,59763,0x1000110121100,[.raw 2 0x1fd775f 12 0x1360134012d022408013102]⟩,⟨2,30791,0x110010001112,[.raw 2 0x35f7f57 11 0x13602192d012b012a1907]⟩,⟨2,0x22efd,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,51169,0x110010002111,[.raw 2 0x35f7fd5 6 0x13602012d02]⟩,⟨2,42732,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x27f70,0x121001010011,[.raw 2 0x377ddf5 10 0x131020133012d012c06]⟩,⟨2,18233,0x1020010000111,[.raw 2 0x1ff7fd5 10 0x12c0201330131012d06]⟩,⟨2,63112,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x12f02013302]⟩,⟨2,12874,0x110101020011,[.raw 2 0x35ddff5 12 0x13102240401360134012d06]⟩,⟨2,25478,0x110101021011,[.raw 2 0x35ddf75 12 0x1360131012d022408013402]⟩,⟨2,16488,0x110101001112,[.raw 2 0x35ddf57 12 0x1360132012d060135022204]⟩,⟨2,40484,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,9168,0x110110201100,[.raw 2 0x35d7f5f 8 0x13302012e020104]⟩,⟨2,4244,0x1001010111200,[.raw 2 0x1f7757f 10 0x1360134012d06013202]⟩,⟨2,2175,0x1001010120100,[.raw 2 0x1f777df 12 0x1340201360131012d022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t658.length) := [(2629,0,0),(2495,0,1),(3008,0,2),(4244,0,3),(5952,0,4),(3280,0,5),(4043,0,6),(3768,0,7),(3752,0,8),(4385,0,9),(3495,0,10),(5241,0,11),(3425,0,12),(3308,1,1),(3762,1,2),(4096,1,3),(1442,1,4),(4701,1,5),(6095,1,6),(3939,1,7),(3459,1,8),(0x543f6d,1,9),(5036,1,10),(4221,1,11),(5269,1,12),(0x2d04f,1,17),(32718,1,32),(0x23ce02,1,48),(75915,1,49),(2118,2,2),(4160,2,3),(2082,2,4),(5008,2,5),(3062,2,6),(4742,2,7),(5289,2,8),(3465,2,9),(5107,2,10),(2437,2,11),(3757,2,12),(1958,3,3),(4242,3,4),(3835,3,5),(3856,3,6),(3842,3,7),(3868,3,8),(3861,3,9),(3863,3,10),(3857,3,11),(3817,3,12),(6129,3,40),(0xe7718,3,53),(0x864f0,3,54),(2799,4,4),(3839,4,5),(2866,4,6),(3976,4,7),(4678,4,8),(3711,4,9),(4427,4,10),(4031,4,11),(2497,4,12),(2028,5,5),(3881,5,6),(4215,5,7),(3641,5,8),(3914,5,9),(3537,5,10),(3870,5,11),(4867,5,12),(3250,6,6),(3263,6,7),(3140,6,8),(5050,6,9),(4717,6,10),(4587,6,11),(4016,6,12),(81993,6,54),(2065,7,7),(4229,7,8),(3371,7,9),(3805,7,10),(3217,7,11),(4207,7,12),(2100,8,8),(3610,8,9),(3114,8,10),(3969,8,11),(3911,8,12),(2082,9,9),(4392,9,10),(4090,9,11),(3774,9,12),(0xc5dff,9,35),(0xd2830,9,47),(1576,10,10),(4374,10,11),(4686,10,12),(0x3a0a1,10,54),(2315,11,11),(3284,11,12),(49566,11,43),(2593,12,12),(64557,12,43),(0x1455fd,12,54),(4752,13,43),(0x39fd1,13,46),(0x6c04b,13,54),(19,15,43),(637,16,43),(0x508f7,16,44),(0x4107d,16,46),(57128,16,54),(87217,17,45),(0x2a6dd,18,35),(69244,19,35),(0x2a4c6,19,45),(0x1ad12,20,54),(2321,24,44),(0x23516,24,45),(0x37290,26,45),(0x43bb3,27,45),(0x291b2,29,44),(0x2655c,29,45),(47578,29,53),(32740,31,54),(0x1e1b5,32,34),(72386,32,45),(0x2154c,33,45),(0xf8cde,34,35),(98682,34,36),(10082,34,43),(22704,34,44),(0xdfb77,39,44),(249,40,43),(5123,40,44),(11563,40,54),(433,43,43),(44568,43,45),(31373,43,49),(0x44b1e,44,44),(96415,44,53),(0x3dae5,44,54),(0x102ef1,46,47),(0xf4cef,46,48),(0x1370e8,46,53),(83727,47,49),(0x2990b,48,50),(0x874ee,48,54),(0x135918,49,50),(0x27376,50,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(270,![10,6,-20,0,1,13,-18,-15,1,-26,-8,38,40]),(693,![19,-9,-40,0,-23,19,-10,-3,19,-13,33,-24,-15]),(329,![3,-40,16,0,18,-4,-34,6,24,-18,-15,1,-16]),(572,![40,-11,-32,0,34,-24,21,-22,-12,15,-5,29,-34]),(430,![17,10,1,0,-4,32,-40,-34,24,-32,-19,35,29]),(118,![0,13,-5,0,0,-6,35,-19,0,8,-6,40,-14]),(401,![1,-3,-13,0,-10,-6,7,24,-6,40,17,-33,-33]),(496,![1,2,-2,0,-1,4,-2,-3,1,-1,2,-1,-1]),(397,![26,-33,-3,0,40,-6,-39,0,-1,-14,-8,-18,-18])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t658 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N658

namespace W113Vega13.C08.N663
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t663
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t663.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1a2fc,0x1101201010001,[.raw 2 0x177ddfd 6 0x13702012702]⟩,⟨2,88389,0x111021000011,[.raw 2 0x357dff5 10 0x1300201340224020306]⟩,⟨2,0x21655,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,46718,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x1bd1c,0x2010010001111,[.raw 2 0x3df7f55 10 0x12c0203040136020b04]⟩,⟨2,22096,0x2101101110000,[.raw 2 0x375d5ff 10 0x136020b04012c020304]⟩,⟨2,18991,0x2101101111000,[.raw 2 0x375d57f 8 0x12d020b04012c02]⟩,⟨2,93189,0x110101001211,[.raw 2 0x35ddf75 8 0x132020304013402]⟩,⟨2,92325,0x110101020011,[.raw 2 0x35ddff5 17 0x1e3a01293c240a210c1d550b0134020304]⟩,⟨2,52437,0x1001001210011,[.raw 2 0x1f7ddf5 8 0x12e020104013302]⟩,⟨2,99828,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1340224020306013002]⟩,⟨2,16152,0x121001011011,[.raw 2 0x377dd75 12 0x13102030401360133012c06]⟩,⟨2,26223,0x121001010011,[.raw 2 0x377ddf5 10 0x131020133012d012c06]⟩,⟨2,49824,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x12f02013302]⟩,⟨2,1013,0x121101110000,[.raw 2 0x375d5ff 12 0x1360133013106012c020304]⟩,⟨2,34817,0x1101021010001,[.raw 2 0x177ddfd 8 0x135020b04012702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t663.length) := [(16679,0,0),(32550,0,1),(31134,0,2),(31422,0,3),(32476,0,4),(30598,0,5),(32896,0,6),(30988,0,7),(30946,0,8),(32528,0,9),(31245,0,10),(32250,0,11),(30791,0,12),(15107,1,1),(31040,1,2),(31599,1,3),(33055,1,4),(31990,1,5),(31836,1,6),(31042,1,7),(32309,1,8),(32093,1,9),(30787,1,10),(33062,1,11),(31276,1,12),(0x5ce24,1,17),(0x1c269d,1,35),(61461,1,45),(53288,1,48),(0x13a1cb,1,52),(0x5f24bd,1,54),(15880,2,2),(31862,2,3),(30868,2,4),(33598,2,5),(30820,2,6),(31982,2,7),(32750,2,8),(31338,2,9),(31585,2,10),(31027,2,11),(32909,2,12),(15927,3,3),(31726,3,4),(31884,3,5),(31866,3,6),(31861,3,7),(31888,3,8),(31898,3,9),(31892,3,10),(31878,3,11),(31888,3,12),(0x38339,3,13),(0xc38d1,3,16),(0x3f9a8,3,21),(9194,3,41),(0x1addbc,3,44),(0x2fb788,3,48),(0x1d22f4,3,58),(15248,4,4),(32026,4,5),(32376,4,6),(31886,4,7),(31281,4,8),(32073,4,9),(32140,4,10),(31054,4,11),(31553,4,12),(15657,5,5),(31024,5,6),(31876,5,7),(31959,5,8),(31263,5,9),(31818,5,10),(31553,5,11),(32691,5,12),(15693,6,6),(32280,6,7),(30940,6,8),(31314,6,9),(32403,6,10),(33350,6,11),(30705,6,12),(15901,7,7),(32382,7,8),(32244,7,9),(31591,7,10),(31451,7,11),(31731,7,12),(15868,8,8),(30965,8,9),(32471,8,10),(30684,8,11),(32460,8,12),(15753,9,9),(32196,9,10),(32478,9,11),(31614,9,12),(0xeee27,9,53),(15789,10,10),(32537,10,11),(31083,10,12),(16470,11,11),(31224,11,12),(0x362ad,11,29),(96645,11,43),(0x977f5,11,44),(0x1aeca3,11,58),(16831,12,12),(29786,12,43),(14966,16,43),(0x25f6a,16,51),(0x2a838,16,57),(31763,18,58),(0x39c43,19,48),(47955,20,31),(0x38e79,24,44),(0x246eb,24,57),(21206,25,48),(59177,26,54),(0x4045e,26,58),(0x215b7,29,31),(0x82f06,29,35),(0x4fbcf,29,44),(0x1de6c,29,53),(44181,29,57),(35988,31,48),(0x1b39c,31,54),(0x6159e,31,58),(0xa1e88,34,34),(51733,34,43),(0x2664dd,34,44),(0x48466,34,51),(0xe1257,34,53),(0x1cc307,34,58),(67475,35,45),(0x256a73,35,48),(0x268ce,36,52),(820,38,43),(0x30217,39,51),(0x23ef2,43,45),(8266,43,48),(1640,43,54),(61707,43,58),(0x13f542,44,44),(0xcef61,44,48),(0x66c2b,44,51),(0x18cac6,44,58),(0x95037,45,50),(0xbad1e,46,53),(0x458a7,46,55),(0xab938,47,48),(0x1c1e6c,48,50),(0xdebc4,48,58),(0x7e4b5,50,54),(0x157225,50,58),(0x3d3de,53,55),(0x1ec4a,53,56),(0x51887,55,58),(0x6481d,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1475,![14,18,7,0,-8,11,-5,-22,-15,11,-20,32,40]),(627,![24,-10,-40,0,-18,36,-18,9,3,-11,4,-1,0]),(721,![13,-22,6,0,34,-16,-40,6,4,-23,-10,29,-7]),(1486,![25,-17,-18,0,25,-20,-1,16,-19,30,-24,-40,25]),(1136,![14,40,8,0,-7,-16,-21,18,-33,-24,27,-16,5]),(327,![31,12,-34,0,9,-25,35,-5,-25,18,11,39,-40])]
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
theorem conclusion : AffineWireTree.Solves t663 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N663

namespace W113Vega13.C08.N665
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t665
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t665.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x259d2af8bb58dd5063a6,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13b02013302]⟩,⟨2,0x1c8bf30c686e82b70b2bc,0x1101001010021,[.raw 2 0x177ddfd 6 0x13b02012702]⟩,⟨2,0x350ca824ea2e386ffca2,0x1101201010001,[.raw 2 0x177ddfd 6 0x13702012702]⟩,⟨2,0xed5652e59ec673a080de,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x12f02013302]⟩,⟨2,0x24a7e4b02c2a78455a08,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0x16d1c0ea326e71db34630,0x1101001010012,[.raw 2 0x177ddf7 34 0x13b02733a73392830052e232c062b032801a5270a246e230a22041201820301be1b]⟩,⟨2,0x271b1de7f7421f1cac2bc,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1340224020306013002]⟩,⟨2,0xd71bbafe0bd7c299e60a,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x12e020127020b04]⟩,⟨2,0x8653029bcd05f053641c,0x1001001210011,[.raw 2 0x1f7ddf5 8 0x12e020104013302]⟩,⟨2,0xa3ab03b2716da7b55ff0,0x111021001011,[.raw 2 0x357df75 10 0x1300203040134022404]⟩,⟨2,0x5cb4014df680af25dd8a,0x121001011011,[.raw 2 0x377dd75 12 0x13102030401360133012c06]⟩,⟨2,0x193d4604596485a87184a,0x110101020011,[.raw 2 0x35ddff5 10 0x1310224040134020304]⟩,⟨2,0x488b2b1ac5a8ced8e608,0x1001010121100,[.raw 2 0x1f7775f 10 0x1340203040131022404]⟩,⟨2,0x127f96562ce18979d7d04,0x112001010011,[.raw 2 0x35fddf5 6 0x13102013a02]⟩,⟨2,0x8280cbcde3633efa8b70,0x1001010110002,[.raw 2 0x1f775ff 10 0x1350222040132020304]⟩,⟨2,0x8d55faf13dc309d6cd5e,0x1001010111002,[.raw 2 0x1f7757f 10 0x1350222020306013202]⟩,⟨2,0x142030b738a83336ba0de,0x10210101110,[.raw 2 0x3df7757 6 0x12702013702]⟩,⟨2,0x9887f6fb10f13c3f9ef8,0x1001010110200,[.raw 2 0x1f775ff 8 0x134020132020304]⟩,⟨2,0xa3225bf9e858de24500,0x1001010111200,[.raw 2 0x1f7757f 8 0x134020304013202]⟩,⟨2,0x84b6a1626ac3e2ff611c,0x110101001211,[.raw 2 0x35ddf75 8 0x132020304013402]⟩,⟨2,0x8fb56ab533f85ebd2c94,0x110101001112,[.raw 2 0x35ddf57 10 0x1320203040135022204]⟩,⟨2,0x2a9913a5d90e41aeb91be,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x91729c28197312a81a08,0x1020010000111,[.raw 2 0x1ff7fd5 10 0x12c0201330131012d06]⟩,⟨2,0xcec06d4aea35bb297b6a,0x1020010001111,[.raw 2 0x1ff7f55 12 0x12c02030401360133013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t665.length) := [(0x1216da75ffaf1bed5be6a,3,38),(0x150103488c81a2521d808,3,40),(0x15021216e312c1f69af36,3,42),(0x24d18267f2817c36fa076,13,57),(0x34c87100179b42b286c84,14,59),(0xc8a6b4c67092c1147a8,15,43),(0x20e1ec05e737d74901d68,16,16),(0x30b076b19b3cd08d14f5c,16,34),(0x298f84080b1ff8b75ff8,16,43),(0x7d115169b93c53fe7148,17,30),(0x1cd72398e73adea636554,17,32),(0x4ae50fb0aa979842ba150,20,44),(0x74bec8ae9e04cf3d4f9c,20,45),(0x10051c8b545aef8eb174e,20,54),(0x1e31334fabce35abe38d2,21,48),(0xa25b64cc0499fa0cc7c8,21,59),(0x4a15ec634382e0f246138,22,44),(0x3a19a9706f9883e7220d4,22,48),(0x1f40532afde310d446bc4,22,53),(0x602210537b64f9d3c40c,23,35),(0x2ab77ec078e09dfb9024,24,32),(0x3877237e456f918934122,24,54),(0x6f109b3a91b7665ce5b94,24,58),(0x19da3090e4ff46a49ef0,25,34),(0x96336b25cd732733291bc,25,35),(0x24d4ba846f0e13d4e4500,25,45),(0x28caa2c05dd32fef8105a,25,54),(0x3618067183d7f7aeaa2b8,25,58),(0x2c6ba5f47bd4adb600ae6,25,59),(0x1cfdc67af73935b65a78,26,35),(0x3af035828c859dfc0e256,26,45),(0x14bf11aad204d76018850,26,59),(0x73b19e520084f78b8c1e0,27,35),(0x65ff86365d315b6f4ef36,27,54),(0x599585e232d11f637cc8,29,29),(0xed52de0e45631d705bc8,29,30),(0x945429f41f6674de8ef78,29,44),(0x7c3fd04ccb27f15c714f2,29,45),(0x82564f41dac218fcf8e,29,46),(0x3ce877467257e05db925e,29,48),(0x6ded978d766b7c982c02,29,50),(0x433e7487c70b7b13b8cc0,29,54),(0x6bc4a0091b968dbc62f86,29,57),(0xb85caffdc2db5e17bc508,30,48),(0x16f345f0812e8c6a63d44,30,57),(0x3d35c9b8a328f3db8a350,30,58),(0x9ec43972b8b921a9af54,31,32),(0x23652b69b2035930122d0,31,35),(0x8e0f845297cdd7c6f28,32,33),(0x13c13c7e054c1fe6f1c2,32,43),(0x2fd612c7077d71b9e83c,34,40),(0x54d7de08c6454df4684a,34,43),(0x12588b11b0cb11fda6292,35,41),(0x21e182557398702c34c,35,43),(0x848e405c45c8814aa16,38,43),(0x1521e094399f2be95e5d,38,57),(0x4d0e09b6b0f16d501d3a,38,58),(0x1b5626c818306ab21d72f,39,56),(0xa5d578a8405dce9b8ec2a,39,57),(0x11d868db38bfde1f11c6,40,43),(0x31138ae0465c2a5bf681,40,44),(0x4c8ecc90bf7181285385,43,54),(0x1665446c2ba689ad2484e,43,59),(0xbb26ee1e20466d67a1b6f,44,44),(0x75df639ecd5eb336d189a,47,56),(0x8a78658992d7bdb09e6f4,48,48),(0x6da5449a284c3ac149261,54,58),(0x1ae083b2a8e2d5a4154dc,59,59)]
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
theorem conclusion : AffineWireTree.Solves t665 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N665

namespace W113Vega13.C08.N666
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t666
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t666.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,69821,0x111021000011,[.raw 2 0x357dff5 10 0x1300201340224020306]⟩,⟨2,0x22be7,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,59875,0x1020010000111,[.raw 2 0x1ff7fd5 10 0x12c0201330131012d06]⟩,⟨2,44768,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,42946,0x1000120110100,[.raw 2 0x1fdf5df 10 0x1340224040130020304]⟩,⟨2,0x1d29b,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1340224020306013002]⟩,⟨2,38090,0x1001001210011,[.raw 2 0x1f7ddf5 8 0x12e020104013302]⟩,⟨2,54012,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x12e020127020b04]⟩,⟨2,10348,0x1101201010001,[.raw 2 0x177ddfd 6 0x13702012702]⟩,⟨2,47902,0x1121001010011,[.raw 2 0x177ddf5 8 0x131020c04013b02]⟩,⟨2,2266,0x121001010011,[.raw 2 0x377ddf5 8 0x13102013b020c04]⟩,⟨2,18051,0x121001011011,[.raw 2 0x377dd75 12 0x13102030401360133012c06]⟩,⟨2,6416,0x1001010120100,[.raw 2 0x1f777df 10 0x1340201310224020306]⟩,⟨2,14158,0x1001010121100,[.raw 2 0x1f7775f 10 0x1340203040131022404]⟩,⟨2,2047,0x10210101100,[.raw 2 0x3df775f 8 0x13b020137020104]⟩,⟨2,21587,0x10110201100,[.raw 2 0x3dd7f5f 10 0x13b02012e020b020106]⟩,⟨2,96618,0x110101020011,[.raw 2 0x35ddff5 10 0x1310224040134020304]⟩,⟨2,63321,0x10210101110,[.raw 2 0x3df7757 6 0x12702013702]⟩,⟨2,5813,0x110101000112,[.raw 2 0x35ddfd7 10 0x1320201350222020306]⟩,⟨2,33171,0x110101001112,[.raw 2 0x35ddf57 10 0x1320203040135022204]⟩,⟨2,32015,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x12f02013302]⟩,⟨2,74096,0x1101021010011,[.raw 2 0x177ddf5 8 0x12f020b04013b02]⟩,⟨2,917,0x1001010110002,[.raw 2 0x1f775ff 10 0x1350222040132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t666.length) := [(1085,0,0),(2879,0,1),(3472,0,2),(3711,0,3),(3454,0,4),(4067,0,5),(4081,0,6),(3302,0,7),(3979,0,8),(3960,0,9),(3278,0,10),(4013,0,11),(3482,0,12),(1647,1,1),(3554,1,2),(3540,1,3),(2859,1,4),(3535,1,5),(3591,1,6),(3483,1,7),(3773,1,8),(3614,1,9),(3453,1,10),(0x1d6e15,1,11),(3586,1,12),(0x6d6ed,1,14),(0x539bd,1,17),(0x18d16d,1,35),(0x5735fa,1,45),(0x29c368,1,48),(0xcd7bb,1,57),(1899,2,2),(3331,2,3),(3166,2,4),(3180,2,5),(2986,2,6),(3550,2,7),(3547,2,8),(3184,2,9),(3484,2,10),(3331,2,11),(3782,2,12),(1686,3,3),(3565,3,4),(3334,3,5),(3290,3,6),(3323,3,7),(3349,3,8),(3348,3,9),(3363,3,10),(3350,3,11),(3363,3,12),(0x1bc92,3,15),(0xfd943,3,34),(94793,3,36),(75764,3,42),(0xdfaf8,3,51),(0x198e4,3,59),(2142,4,4),(3629,4,5),(3782,4,6),(3074,4,7),(3344,4,8),(3530,4,9),(3206,4,10),(4161,4,11),(3392,4,12),(1556,5,5),(3402,5,6),(3277,5,7),(3188,5,8),(3262,5,9),(3514,5,10),(3455,5,11),(3194,5,12),(1773,6,6),(3331,6,7),(3037,6,8),(3467,6,9),(3350,6,10),(3029,6,11),(2933,6,12),(1772,7,7),(3689,7,8),(3360,7,9),(3606,7,10),(3111,7,11),(3318,7,12),(1415,8,8),(3220,8,9),(3581,8,10),(3056,8,11),(3662,8,12),(1639,9,9),(3512,9,10),(3305,9,11),(3082,9,12),(0x144614,9,53),(1739,10,10),(2787,10,11),(3234,10,12),(1962,11,11),(4003,11,12),(2070,12,12),(290,12,43),(11013,13,43),(21323,13,57),(35833,16,43),(0x64519,16,44),(78240,17,45),(0x21de4,17,54),(5880,26,54),(0x463e0,29,35),(0x2f090,29,44),(80589,31,35),(32841,31,49),(18049,32,34),(45882,32,58),(0xd21ac,34,44),(0x498a0,34,53),(16308,35,43),(38330,35,44),(0xafa6b,35,47),(0x2460a2,35,48),(0x19085,35,50),(0x963c0,35,55),(0x93bc6,35,58),(0x1c9243,36,49),(0x7489b,36,58),(191,38,43),(24581,43,44),(0x1e09b,43,45),(2074,43,52),(12184,43,53),(47939,43,54),(0x5e87c,44,48),(0x1f1b4,44,49),(0x9a6e4,44,54),(0xe2cf1,45,58),(0x56142,46,48),(0x8d136,46,53),(0x2118f,47,57),(89825,48,48),(0x112534,49,50),(62111,49,53),(0x18769,49,57),(0x5a9a9,50,54),(0x36277,54,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2619,![0,0,1,0,3,-1,-4,0,2,-1,-1,-4,1]),(2898,![40,0,-17,0,26,-40,6,-6,-15,5,4,-1,-10]),(440,![5,3,8,0,16,1,-16,-11,-6,-7,-21,37,40]),(0x33a7b,![0,1,-1,0,0,-2,4,0,-2,4,-1,0,2]),(612,![18,2,-10,0,-13,-24,21,-17,5,-16,27,40,-17]),(1059,![33,-40,-12,0,22,-12,-2,0,-21,-1,-4,-12,-4]),(2181,![28,38,12,0,-18,-15,-20,24,-40,-15,22,-15,15]),(1048,![18,5,-14,0,28,16,1,-13,-40,9,-25,24,27]),(64611,![1,0,-3,0,-4,0,3,1,0,1,3,-1,-3]),(1841,![26,-10,-33,0,40,10,21,-26,-18,10,-21,22,-18])]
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
theorem conclusion : AffineWireTree.Solves t666 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N666

namespace W113Vega13.C08.N667
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t667
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t667.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,74202,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,49226,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x189b2,0x1020010000111,[.raw 2 0x1ff7fd5 10 0x12c0201330131012d06]⟩,⟨2,83015,0x2010010001111,[.raw 2 0x3df7f55 10 0x12c0203040136020b04]⟩,⟨2,0x1fa2d,0x111021000011,[.raw 2 0x357dff5 10 0x1300201340224020306]⟩,⟨2,93248,0x1001001210011,[.raw 2 0x1f7ddf5 10 0x1390132012e06013302]⟩,⟨2,60819,0x2101101110000,[.raw 2 0x375d5ff 10 0x136020b04012c020304]⟩,⟨2,15921,0x2101101111000,[.raw 2 0x375d57f 8 0x12d020b04012c02]⟩,⟨2,7101,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x12e0201390133013206]⟩,⟨2,64743,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1340224020306013002]⟩,⟨2,83948,0x1101201010001,[.raw 2 0x177ddfd 6 0x13702012702]⟩,⟨2,26200,0x121101111000,[.raw 2 0x375d57f 10 0x1330131012d06012c02]⟩,⟨2,4658,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x12f02013302]⟩,⟨2,13463,0x121001010011,[.raw 2 0x377ddf5 10 0x131020133012d012c06]⟩,⟨2,36403,0x110101020011,[.raw 2 0x35ddff5 10 0x1310224040134020304]⟩,⟨2,22790,0x110101021011,[.raw 2 0x35ddf75 10 0x1310224020306013402]⟩,⟨2,33190,0x1001010110002,[.raw 2 0x1f775ff 10 0x1350222040132020304]⟩,⟨2,0x18963,0x1001010111002,[.raw 2 0x1f7757f 10 0x1350222020306013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t667.length) := [(1425,0,0),(1393,0,1),(1464,0,2),(1730,0,3),(2535,0,4),(1131,0,5),(1980,0,6),(1007,0,7),(1910,0,8),(1490,0,9),(836,0,10),(1821,0,11),(3138,0,12),(834,1,1),(1099,1,2),(1799,1,3),(1070,1,4),(2826,1,5),(652,1,6),(2406,1,7),(1941,1,8),(1512,1,9),(2903,1,10),(1923,1,11),(410,1,12),(0x57e82,1,48),(521,2,2),(1764,2,3),(1191,2,4),(2334,2,5),(1005,2,6),(2717,2,7),(2305,2,8),(2021,2,9),(3040,2,10),(498,2,11),(51,2,12),(905,3,3),(1717,3,4),(1796,3,5),(1759,3,6),(1799,3,7),(1759,3,8),(1781,3,9),(1742,3,10),(0x16b782,3,11),(1809,3,12),(0x3f2c0,3,30),(0x667d0,3,32),(0x515e4,3,33),(0x3dcb00,3,44),(0x78293,3,49),(0x589c7,3,52),(0xafd9a,3,53),(992,4,4),(1212,4,5),(2153,4,6),(1762,4,7),(2127,4,8),(2071,4,9),(1439,4,10),(850,4,11),(2169,4,12),(1117,5,5),(1962,5,6),(1737,5,7),(1110,5,8),(1650,5,9),(1611,5,10),(3371,5,11),(2041,5,12),(341,6,6),(2146,6,7),(2467,6,8),(1677,6,9),(2799,6,10),(55,6,11),(393,6,12),(0x1751bc,6,48),(815,7,7),(1320,7,8),(1902,7,9),(1667,7,10),(2193,7,11),(1640,7,12),(820,8,8),(1871,8,9),(1014,8,10),(1840,8,11),(2716,8,12),(966,9,9),(2127,9,10),(902,9,11),(1042,9,12),(0x72869,9,54),(659,10,10),(2778,10,11),(2023,10,12),(0x10bdfa,11,11),(1030,11,12),(28538,11,43),(0xacf62,11,44),(1042,12,12),(90625,12,43),(0x34f92,12,48),(40052,16,31),(6664,16,43),(17739,17,48),(0x3147e,18,57),(0x36ff4,19,57),(9139,20,30),(0x3323c,21,57),(0x5c0c8,22,57),(0x2dbc9,23,57),(0x5fc49,24,54),(38913,25,57),(0x72b59,26,54),(0x48c9e,29,31),(0xabf21,29,35),(0x26875,29,53),(0x4402c,29,57),(0x62380,32,34),(0x52ec6,32,39),(0x142098,34,36),(34250,34,43),(0x16d7ae,34,44),(0xd1dd0,34,53),(12729,35,43),(0x35f45,35,44),(0x1044ee,35,48),(0x105e06,35,56),(0x4420a,36,56),(0x4620a,39,44),(0x5107b,39,51),(1573,40,43),(584,41,57),(57590,43,45),(38173,43,49),(0x1a286b,44,44),(0x465cf,44,48),(0x31052,44,49),(0xba9fd,44,50),(0x4254a,45,57),(0x33e98,46,46),(0xcbf9a,46,48),(0x5fefd,46,53),(0x3ac7b,46,55),(0xaaff2,46,57),(66203,47,48),(17724,48,49),(0xb384a,48,50),(0x1bf7f6,49,50),(0x2d2c5a,50,54),(0x125aca,50,55),(0x2e688,50,57),(0x97033,53,56),(0x4e6d8,54,54),(21139,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(821,![24,2,-26,0,-4,15,-21,-11,1,-23,-9,40,29]),(507,![11,-29,-38,0,-5,20,-40,16,21,-9,32,-28,-34]),(841,![10,-1,-24,0,-40,-1,28,26,5,22,-5,1,9]),(354,![34,-31,-12,0,28,-31,10,-15,18,1,-23,-40,33])]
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
theorem conclusion : AffineWireTree.Solves t667 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N667

namespace W113Vega13.C08.N668
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t668
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t668.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xbe5f46414ab0e49920bce,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x2c44fe2ff6e7d7eaccac3c,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x2c3eb2f368ffa4a9d0f2f6,0x2010010001111,[.raw 2 0x3df7f55 10 0x12c0203040136020b04]⟩,⟨2,0x3033d6c2b8f6081f1e78c2,0x111021000011,[.raw 2 0x357dff5 17 0x130020538052c0220021f041802120a0d]⟩,⟨2,0x216d5f0a500bc7bc4983c4,0x111021001011,[.raw 2 0x357df75 10 0x1300203040134022404]⟩,⟨2,0x1ae96117dc7747c37edd40,0x1101201010001,[.raw 2 0x177ddfd 6 0x13702012702]⟩,⟨2,0x4e6047b100259ab3a1dde2,0x1020010000111,[.raw 2 0x1ff7fd5 10 0x12c0201330131012d06]⟩,⟨2,0x48cbc3764309a5d7985b44,0x1000120111100,[.raw 2 0x1fdf55f 17 0x538052c0220021f041802120a0d013002]⟩,⟨2,0x2fcebde7c5570584f06ad2,0x2101101110000,[.raw 2 0x375d5ff 10 0x136020b04012c020304]⟩,⟨2,0x4d1f551f725947810402c,0x1001001210011,[.raw 2 0x1f7ddf5 8 0x12e020104013302]⟩,⟨2,0xdfedb09baa1a9f50eb7ca,0x1001010120100,[.raw 2 0x1f777df 19 0x134020538052c0220021f041d021214030a0f]⟩,⟨2,0x1023d5c113e5bb1cdd6b84,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x12e020127020b04]⟩,⟨2,0x63b21ec2e383938f103b6,0x121101110000,[.raw 2 0x375d5ff 12 0x1360133013106012c020304]⟩,⟨2,0x2d135245a2015e349cde8a,0x110101020011,[.raw 2 0x35ddff5 19 0x538052c0220021f041d02120a0d0134020304]⟩,⟨2,0x116628c1f1f31907c1ee6,0x110101021011,[.raw 2 0x35ddf75 19 0x538052c0220021f041d021214030a0f013402]⟩,⟨2,0x9cf20afaee6f8775bdaca,0x110101001211,[.raw 2 0x35ddf75 8 0x132020304013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t668.length) := [(0x3be90a5f503621e720bdb8,3,14),(0x4e0d0873c3f942c6a84fec,3,38),(0x11a953bfc0338bd164e730,3,40),(0x2b78dd0c52d6f6f5d09faa,3,41),(0x5dec07e3c85668b4a2b4,3,42),(0x9fd88d4c18e7daba2625e,10,43),(0x11c677ade34ec05efca424,14,14),(0x2c8c644cbd52a0c837eadc,14,35),(0x313625a2d61b9d651f4734,14,48),(0xac47ff1038cd98bb37f470,15,56),(0x6addf59cb3c9de82f25f4,16,43),(0x94b589f1483fe6a1cae3f8,16,44),(0xc3ff66fd865162c07e4d48,16,50),(0x11e093ca26804f2e7e184a,16,56),(0x1ca7d96ee2e51b63bededc,17,17),(0x12b9fb17e2a971ab53fac4,17,19),(0xaeb4724ce889f457b463c,17,27),(0xbb4f8f1de67395a48fe278,17,50),(0xa25620a10c900f967a7838,17,56),(0x1adbdcecd053003ffb96f4,18,18),(0x84aa7af9409330e1e8614,18,19),(0xaafbfaa7a31db7467e240,19,35),(0x96e0b67541de3a7fc40b58,19,56),(0xd04b57142f530990d8b410,20,39),(0x2e2131f81029fe7e35efa,20,43),(0xb1de33a2d3a6a488340c5c,20,56),(0x391ce2ae92895fc3b3e536,21,48),(0x5b56380d95fbf6abea0526,22,44),(0x57594d0b63f7cedc2b7b44,22,46),(0x5799e18b9608e6ea0605f8,24,24),(0x1721066982168af3540f88,24,32),(0x191d3ab800f258cd88e1c6,24,51),(0xe309d971ebd56298a1ef4c,24,54),(0x3c448221f8b08f3f25f048,25,35),(0x4b6a8bd7e2548b7d51550,25,45),(0x3dc4d4b4efc03405923824,25,48),(0x6c33ddb5448e137ce1ed4,26,45),(0xc9528c134c583ed6247be,26,48),(0x1ade3e62c35dd60236e5d2,26,49),(0x650ea39e0dc1a9fd0d8dc,27,32),(0x1d00f54b22214f72b0ff5a,27,45),(0x119a50e85a84091ea7a6472,27,54),(0x12601fb3e6233bdcccda0,28,48),(0x4a98f0bf49c4de6fb97874,28,56),(0x66fa99442c4fb5ce5743bc,29,30),(0xdaae5ce58e230817f9e74,29,31),(0xc8e7078745642a8da86178,29,35),(0x1270f2fa24a7426a12e9ca,29,43),(0x954d70fb8028fa069b521e,29,46),(0x134d36106654906c121fd2c,29,50),(0x7111bed24d806139683374,30,48),(0xe04500cd8eb61727e3444c,31,34),(0xa014b78b284ed03e9780ce,31,49),(0x36e2a5c9aa9e1f5ef73218,31,51),(0xefae3b4abbff2d896b62aa,32,39),(0x43bf86701f39179527fcdc,33,56),(0x93bffe6b08fb59d83a9b4,34,40),(0x4c1162942a8e72a7e2e56,34,41),(0xa5ed069dca67b7dc77b34,34,43),(0x549e1ce4062fe3ea7f92a,35,42),(0x14e80c6eef8902156953a9,38,50),(0x9966983ebab43b6e0e85c2,39,54),(0x123e88417615b0060975a,40,43),(0x4d8634ccbd28681d0ab00,40,48),(0xde89fbbe26344010059ab,40,50),(0xa9175a22ecd5f9289da0e,42,45),(0xca11c329bffe1f0a7ba74,42,48),(0xf6b2fcd60d3a4c298708e,42,56),(0x181a945fe93fce245d024f,43,44),(0x26923fee4f02964189c145,43,45),(0x10b4c5f6ed834828ceedf8,43,51),(0x1aae858fc3c1fb2cc40fd2,43,56),(0x1b71e591b1e4ca7612fa891,44,44),(0x2d13a4016123a7f3f65350,44,49),(0x62b129951df20808eb2a5b,46,46),(0x12c4109e233185788bc9604,51,51)]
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
theorem conclusion : AffineWireTree.Solves t668 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N668

namespace W113Vega13.C08.N669
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t669
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t669.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0xed03fe12a3f5227b3f0,0x111021000011,[.raw 2 0x357dff5 25 0x1300223372835052d052c022b4624041e1218101112105515]⟩,⟨2,0x1098f0abc6cca47dc1de,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x7d4d2ac6ee44a4f08dc,0x2010010001111,[.raw 2 0x3df7f55 10 0x12c0203040136020b04]⟩,⟨2,0x7c896371e28de4c9024,0x10012001111,[.raw 2 0x3df7f55 14 0x137013501320203080136020b04]⟩,⟨2,0x542ba427dd97cdef2f2,0x110012000111,[.raw 2 0x35f7fd5 12 0x13701350132020b08012d02]⟩,⟨2,0x77943a24a4b35ef5e8,0x110012001111,[.raw 2 0x35f7f55 14 0x13701350132020b02030a013602]⟩,⟨2,0xbb515410c0d825b2b44,0x1000120111100,[.raw 2 0x1fdf55f 25 0x23372835052d052c022b4624041e1218101112105515013002]⟩,⟨2,0xc9d7152587f583c332,0x1020010000111,[.raw 2 0x1ff7fd5 10 0x12c0201330131012d06]⟩,⟨2,0x35a9e8cfcf5237ed68e,0x1001102110000,[.raw 2 0x1f5f5ff 14 0x13602013701350132020b02030a]⟩,⟨2,0x19434b43f41cce29d0e,0x1001001210001,[.raw 2 0x1f7ddfd 21 0x12e0205370a22021f021e021d021802100a0b0f11]⟩,⟨2,0x2a233048a35f7104314,0x1000110121100,[.raw 2 0x1fd775f 25 0x23372835052d052c022b4624041e1218101112105515013102]⟩,⟨2,0x9a36b6b37f91e62db8,0x120110101100,[.raw 2 0x37d775f 10 0x133020131012d012c06]⟩,⟨2,0x687298350bf885ccb1e,0x110110201100,[.raw 2 0x35d7f5f 8 0x13302012e020104]⟩,⟨2,0x4351b4f28d0241a5ae8,0x1000120110100,[.raw 2 0x1fdf5df 10 0x1340224040130020304]⟩,⟨2,0xe39c88feb7e321b0bc,0x1001101210001,[.raw 2 0x1f5ddfd 13 0x192d012b012a19070137020b04]⟩,⟨2,0x3063629fc22f28c4b30,0x1101101210001,[.raw 2 0x175ddfd 19 0x32b022a01261925141314120a117d0f013702]⟩,⟨2,0x76c07d5e79113ae8634,0x1101121010001,[.raw 2 0x175ddfd 21 0xf350a24021d021b021802120210140b0f11013702]⟩,⟨2,0xa75958a99b51d6cfa0,0x10020101110,[.raw 2 0x3dff757 21 0x137020f350a24021d021b021802120210140b0f11]⟩,⟨2,0x45982b2396fd54f0694,0x1020110101100,[.raw 2 0x1fd775f 10 0x133012d012c06013102]⟩,⟨2,0xdb462e795e73f8e9e0,0x110110201110,[.raw 2 0x35d7f57 21 0x5370a22021f021e021d021802100a0b0f11012e02]⟩,⟨2,0x20095805bc5778a4700,0x1020110100100,[.raw 2 0x1fd77df 12 0x1360133012c060131020304]⟩,⟨2,0x25b2c80f121cf1d57e4,0x1001010110200,[.raw 2 0x1f775ff 8 0x134020132020304]⟩,⟨2,0x2542ce0c4f45fdb3a18,0x110101020011,[.raw 2 0x35ddff5 10 0x1310224040134020304]⟩,⟨2,0x547332ec0c818d1c0,0x110121001011,[.raw 2 0x35ddf75 10 0x1300224020306013402]⟩,⟨2,0x4414b4ab4ed26b6f28,0x1001010120100,[.raw 2 0x1f777df 10 0x1340201310224020306]⟩,⟨2,0x7de503a3458aaef3312,0x1001010121100,[.raw 2 0x1f7775f 10 0x1340203040131022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t669.length) := [(0xb654c2d1ec476db0fa4,1,17),(0x16130cbc6afc9cf73e10,3,13),(0xb1fcb2af17031ad7812,3,38),(0xa429c9a98bdd56c49e,3,40),(0x201f7f88972770cf186,3,43),(0x11a73780798b284b3050,13,44),(0x35b140093db6423b112,13,50),(0x56525099efdb91c1cec,14,47),(0x1a2e4dba788ce4248de6,14,48),(0x6e2ceea9bc95c1a57e8,14,53),(0x1ac33d45174f39c86162,14,55),(0x2222375a71f897c3ac9e,15,44),(0xeaa4bd7e4c00e113f0c,16,16),(0x18a38e33a3cbb0478a68,16,17),(0xc1e72b4126e5d3a2d28,16,22),(0x12b46386135b4172b5a4,16,34),(0x6b7b46c854d3a2d2358,16,43),(0xa432c6f9e97f8df9b26,16,50),(0x601670a67b2ae18b208,16,55),(0x7db9fe022072838b79c,17,24),(0x11879ec59cc41a5ef178,17,47),(0xde522889a6b54b5f3b8,18,18),(0xaad95de37ad5c7b0bc,18,25),(0x38a005f74d621b35681c,18,48),(0x96b33329d3e067e2f5a,18,55),(0x7ba793dc4f729842994,19,19),(0x190216027818a812446,19,46),(0x2f2687fe75bd6d3ba5ca,19,54),(0x1b75273e439d44c7b634,20,36),(0x4551783118156273a8a,20,44),(0xb5e917ea8877fe88662,20,54),(0x72581813f25b77b7fa00,20,55),(0xa860364eca9beb8e2d0,22,44),(0xd55b4f7aa07baeec700,22,47),(0x340bfabe8e68e3f29d82,22,53),(0xa3ebc0e4d4b08faaaec,24,24),(0xde00a53c882397a304,24,43),(0x3885f6ea03a693d06132,24,54),(0xa8c0755cd3d4247be0,25,48),(0xa124b29c46b2827fa2c,26,47),(0x1555c80081358058e0ac,26,55),(0x7954ff403010a0166cc,27,54),(0x150d51bd02d53ce38916,27,55),(0x30f8ec760f208397c400,28,36),(0x711ad698c9801a289b0,29,33),(0x3ebd8c492337be552cc0,29,36),(0x258ad02ee01f6b468a2,29,43),(0xc20854f84f662ad9f4c,29,50),(0x8c0ffdeed0159d9836,31,38),(0x183d681204d53e7f2db6,31,55),(0x4fc6800ee10c5a32d38,34,43),(0x13fec1fb44a55c00053,38,50),(0x1eeaaeccf38842595a,40,43),(0x115a964ecec035990ec,40,44),(0x4d45efdc715319e6072,40,55),(0x38d4f4c0ef9df47446,41,44),(0x1d7ed487c3818817fcd,42,55),(0x300566cdafe9cf06ef,43,43),(0x319ab2bf0ec3064eeb,43,44),(0x87b6fd41d42287b25e2,43,45),(0x63b280f45716b65cdff,43,53),(0x760014ff0cd02fe4741,43,55),(0x15683be191112b3245c,44,44),(0x21f5f91ee4fe8096719b,46,48),(0x3290ddca117d29eb60a9,48,48),(0x81e553ef74580a9f5ac,51,51)]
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
theorem conclusion : AffineWireTree.Solves t669 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N669

namespace W113Vega13.C08.N670
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t670
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t670.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,54190,0x121011000011,[.raw 2 0x3775ff5 15 0x130021935192d192c012b0126190b]⟩,⟨2,24584,0x111021000011,[.raw 2 0x357dff5 10 0x1300201340224020306]⟩,⟨2,0x34b8b,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1340224020306013002]⟩,⟨2,14958,0x110101020011,[.raw 2 0x35ddff5 10 0x1310224040134020304]⟩,⟨2,7954,0x1001001211001,[.raw 2 0x1f7dd7d 14 0x12e020304013501340130022408]⟩,⟨2,746,0x1001010120100,[.raw 2 0x1f777df 10 0x1340201310224020306]⟩,⟨2,1611,0x1001010121100,[.raw 2 0x1f7775f 10 0x1340203040131022404]⟩,⟨2,37050,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,22709,0x1001001210011,[.raw 2 0x1f7ddf5 10 0x135012f012e06013302]⟩,⟨2,622,0x1000110120100,[.raw 2 0x1fd77df 10 0x1340224040131020304]⟩,⟨2,25,0x1000110121100,[.raw 2 0x1fd775f 10 0x1340224020306013102]⟩,⟨2,58300,0x110101021011,[.raw 2 0x35ddf75 10 0x1310224020306013402]⟩,⟨2,82905,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x261b0,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,69414,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x12f02013302]⟩,⟨2,48071,0x1020010000111,[.raw 2 0x1ff7fd5 10 0x12c0201330131012d06]⟩,⟨2,62670,0x121001010011,[.raw 2 0x377ddf5 10 0x131020133012d012c06]⟩,⟨2,99262,0x110110201110,[.raw 2 0x35d7f57 23 0x193505331930012b0c1e021d021a0a180c103c13012e02]⟩,⟨2,180,0x110110201100,[.raw 2 0x35d7f5f 10 0x133020135012f012e06]⟩,⟨2,42723,0x1001011020011,[.raw 2 0x1f75ff5 11 0x12f021935012b01261907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t670.length) := [(1824,0,0),(5325,0,1),(5946,0,2),(5271,0,3),(5158,0,4),(5805,0,5),(5079,0,6),(5843,0,7),(6118,0,8),(5878,0,9),(4561,0,10),(4221,0,11),(6298,0,12),(2248,1,1),(5166,1,2),(5284,1,3),(6254,1,4),(5486,1,5),(5186,1,6),(4727,1,7),(5873,1,8),(4774,1,9),(4982,1,10),(4992,1,11),(4956,1,12),(0x150338,1,48),(2243,2,2),(5278,2,3),(5673,2,4),(5975,2,5),(5478,2,6),(4527,2,7),(4739,2,8),(5215,2,9),(5386,2,10),(5722,2,11),(4622,2,12),(2658,3,3),(5288,3,4),(5312,3,5),(5285,3,6),(5319,3,7),(5292,3,8),(5296,3,9),(5274,3,10),(5278,3,11),(5334,3,12),(0x1dede,3,15),(0x14146f,3,16),(0x7bfd8,3,24),(4913,3,40),(24687,3,41),(40181,3,43),(0x257cdb,3,44),(0x7262a,3,47),(0x211a55,3,48),(0x8575b,3,52),(2091,4,4),(4947,4,5),(5436,4,6),(6240,4,7),(4533,4,8),(5808,4,9),(5774,4,10),(5404,4,11),(5393,4,12),(1620,5,5),(5121,5,6),(6038,5,7),(5544,5,8),(4751,5,9),(5978,5,10),(5729,5,11),(5354,5,12),(2519,6,6),(5725,6,7),(5402,6,8),(5432,6,9),(5098,6,10),(5252,6,11),(5236,6,12),(0xdc249,6,53),(1649,7,7),(5656,7,8),(4858,7,9),(4929,7,10),(5819,7,11),(5455,7,12),(2081,8,8),(5725,8,9),(5785,8,10),(5790,8,11),(4788,8,12),(2289,9,9),(5518,9,10),(5168,9,11),(4801,9,12),(0xb2a46,9,35),(2271,10,10),(5118,10,11),(5952,10,12),(1904,11,11),(5370,11,12),(0xab93a,11,53),(1753,12,12),(2128,13,43),(0x356c4,13,53),(93300,14,48),(9630,15,43),(25159,16,24),(45046,16,43),(0x1020ba,16,44),(0xab3a0,16,53),(0x254c7,17,53),(0x7d5c3,18,35),(64393,24,34),(0x2e55f,24,39),(0x48ecb,24,45),(0x3e8c0,25,45),(0x33de8,26,45),(49650,26,48),(57684,29,35),(14836,29,43),(90824,29,53),(0x62f17,30,44),(0xf90a8,31,45),(0x38a22,31,48),(0x6f895,31,49),(1616,32,43),(0x1c8f3,32,44),(0x4545a,32,53),(36199,35,44),(0x1876fd,35,48),(0x21f53,35,50),(31740,36,51),(0xc91cd,36,52),(0xddbcf,36,53),(0x25301,37,53),(0x408f6,39,45),(1604,43,43),(79647,43,44),(0x1bce6,43,45),(0x7a600,44,44),(0x298bcb,44,48),(63070,44,51),(0xadc15,44,52),(0x82045,45,53),(0x17eef4,46,47),(0x62cce,47,49),(0x3e262,48,48),(0x10dc03,48,53),(0x6d4b1,50,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(389,![15,-23,-21,0,-31,14,-10,24,30,11,14,-40,-35]),(56780,![2,-4,-1,0,2,0,-2,-1,1,-4,0,1,1]),(6,![32,13,-25,0,-16,25,37,-40,-30,-10,23,-7,-4]),(35163,![2,1,-1,0,0,-2,0,2,-2,1,1,4,-4]),(39361,![0,2,0,0,0,-1,0,-2,-1,1,-1,4,4]),(419,![5,16,4,0,-1,-11,5,-22,-6,9,-10,40,38]),(589,![0,9,-20,0,-8,40,-2,1,-26,24,-7,9,-11]),(78049,![4,0,-1,0,0,-2,0,-1,-2,-1,2,3,-3]),(1636,![40,-3,-14,0,3,-19,0,-5,-15,-13,18,26,-33]),(357,![3,-25,-14,0,34,22,2,-40,18,-13,-18,0,-4])]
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
theorem conclusion : AffineWireTree.Solves t670 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N670

namespace W113Vega13.C08.N673
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t673
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t673.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2af0e,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x12f02013302]⟩,⟨2,0x266a6,0x121011000011,[.raw 2 0x3775ff5 19 0x130020536052d0a2c0420021d021802100a0f]⟩,⟨2,0x1983b,0x1101021010001,[.raw 2 0x177ddfd 8 0x135020b04012702]⟩,⟨2,0x2e8bb,0x1001010111002,[.raw 2 0x1f7757f 27 0x2ac36019635019630062b01283c1e0a1a3c183c1002c513013202]⟩,⟨2,53886,0x1000100111102,[.raw 2 0x1fdf55f 30 0x1e1364b327d2c062b012a322701fa240a1f1e1e1e18461101fa17013002]⟩,⟨2,23511,0x110101001112,[.raw 2 0x35ddf57 10 0x1340202040135022204]⟩,⟨2,64713,0x121001010011,[.raw 2 0x377ddf5 10 0x131020133012d012c06]⟩,⟨2,35447,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04012e02]⟩,⟨2,57009,0x1020010000111,[.raw 2 0x1ff7fd5 10 0x12c0201330131012d06]⟩,⟨2,76973,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,31493,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,8215,0x110110201100,[.raw 2 0x35d7f5f 8 0x13302012e020104]⟩,⟨2,20359,0x110101001012,[.raw 2 0x35ddf77 21 0x134020d2b072a012602ac230a1a78183c0e02c50f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t673.length) := [(22815,0,0),(44501,0,1),(44486,0,2),(45878,0,3),(45080,0,4),(44556,0,5),(45450,0,6),(45624,0,7),(45757,0,8),(44484,0,9),(45459,0,10),(44526,0,11),(44971,0,12),(23259,1,1),(46589,1,2),(43924,1,3),(45394,1,4),(46302,1,5),(44778,1,6),(44521,1,7),(44120,1,8),(46555,1,9),(44774,1,10),(46445,1,11),(45660,1,12),(0x16f00d,1,14),(50214,1,32),(0x1387ab,1,35),(0x197db2,1,45),(0x7fae8,1,48),(23407,2,2),(43889,2,3),(45593,2,4),(46371,2,5),(44690,2,6),(44372,2,7),(44005,2,8),(46487,2,9),(44653,2,10),(46793,2,11),(45820,2,12),(22239,2,29),(0x37391,2,45),(23249,3,3),(45073,3,4),(44156,3,5),(45556,3,6),(45877,3,7),(46289,3,8),(43803,3,9),(45643,3,10),(44053,3,11),(44763,3,12),(0xbafb5,3,46),(0x12be78,3,54),(22636,4,4),(45297,4,5),(45126,4,6),(45101,4,7),(44965,4,8),(45170,4,9),(45095,4,10),(45790,4,11),(45498,4,12),(23084,5,5),(44928,5,6),(44627,5,7),(44350,5,8),(46437,5,9),(44844,5,10),(46168,5,11),(45607,5,12),(22671,6,6),(45442,6,7),(45564,6,8),(44924,6,9),(45328,6,10),(44687,6,11),(44971,6,12),(22809,7,7),(45789,7,8),(44545,7,9),(45491,7,10),(44353,7,11),(44876,7,12),(23110,8,8),(44203,8,9),(45652,8,10),(43971,8,11),(44720,8,12),(23480,9,9),(44855,9,10),(46096,9,11),(45548,9,12),(0xfcdf3,9,47),(0xaf7f9,9,53),(22713,10,10),(44613,10,11),(44924,10,12),(23509,11,11),(45882,11,12),(0x302c8,11,32),(0x2e321,11,44),(22745,12,12),(0x42974,13,50),(0x1f17d,13,54),(6576,14,43),(0x27e95,15,44),(0x37afb,16,34),(0x1f588,16,39),(4264,16,43),(0x67a78,16,44),(0x6b507,16,52),(0x135a5a,16,54),(0x1f778,17,17),(66547,17,29),(0x3f2ba,17,36),(22905,17,43),(0x2123e,17,45),(0x287b8,17,46),(0x1ac9a,20,24),(0x2e662,24,35),(0x2cfdd,24,39),(13748,24,42),(0x3d46f,24,44),(0x6b939,24,52),(77664,24,54),(0x51df1,26,45),(0x4f0ae,27,44),(0x3a463,29,35),(19334,29,43),(49803,29,44),(0x610e6,29,50),(0x23e73,29,52),(24622,29,53),(0x2057c,30,44),(0x454f2,30,54),(33077,31,44),(0x31b05,32,44),(0x1ca8a,32,52),(0x23fc3,32,54),(0x1885c1,35,54),(0x85434,36,44),(0x26264,36,52),(0x6d8d3,39,48),(0x2f22d,39,52),(0xfd370,39,54),(29177,43,44),(59867,43,45),(10026,43,49),(0x1b127,43,54),(0xb3918,44,44),(0x88448,46,47),(13066,46,53),(0x1db93,47,48),(0x27d05,47,49),(0x244fa,47,53),(0x501cf,48,48),(0xe9973,48,54),(0x1fca9,49,49),(0x49df3,49,50),(0x100b39,49,53),(0x7361b,50,53),(0x35884,52,52),(0x38a9c,53,53),(0x23b455,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1858,![2,-9,10,14,23,-11,-10,-5,-6,-40,-10,34,16]),(36905,![1,-2,-1,-1,-4,3,-4,3,2,0,-1,3,0]),(259,![20,-36,-40,35,-6,-30,11,20,31,-36,13,-38,-15])]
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
theorem conclusion : AffineWireTree.Solves t673 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N673

namespace W113Vega13.C08.N676
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t676
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t676.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x14bf227c95e35ffd16,0x11011000012,[.raw 2 0x3d75ff7 27 0x13702233805330532282c022b46244622021a1212201104105517]⟩,⟨2,0x5b8a46f1e95c2079c,0x1021001010011,[.raw 2 0x1f7ddf5 10 0x131012d012c06013302]⟩,⟨2,0xcb6558e340409a98c,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x12f02013302]⟩,⟨2,0xdfd72072a469ca546,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x9aac18e07a0f7bc18,0x110010002111,[.raw 2 0x35f7fd5 6 0x13802012d02]⟩,⟨2,0x455ac1d9a752834d4,0x110012000111,[.raw 2 0x35f7fd5 10 0x1380136012e06012d02]⟩,⟨2,0x1fc0d31089543f204,0x1020010000111,[.raw 2 0x1ff7fd5 10 0x12c0201330131012d06]⟩,⟨2,0x22ee0580063e7cb5c,0x110010001112,[.raw 2 0x35f7f57 11 0x13802192d012b012a1907]⟩,⟨2,0x847b533d05da57e84,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0x710ab9be650d2948,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,0x7fc86416313459f1a,0x110201001011,[.raw 2 0x35fdf75 19 0x134020a360a2e052c0a22021d08180a0b0f0f]⟩,⟨2,0x3a414f088d611789c,0x1100100111102,[.raw 2 0x17df55f 27 0x233805330532282c022b46244622021a1212201104105517013702]⟩,⟨2,0xad4cc48095ad3ea8,0x1101021010001,[.raw 2 0x177ddfd 8 0x135020b04012702]⟩,⟨2,0x27e6e7730a50e806c,0x110110201100,[.raw 2 0x35d7f5f 8 0x13302012e020104]⟩,⟨2,0x65c7c6bb9649baf88,0x110110201110,[.raw 2 0x35d7f57 17 0x5380a22041e021d021802100f0d012e02]⟩,⟨2,0xe4561dc41a963657e,0x121001010011,[.raw 2 0x377ddf5 10 0x131020133012d012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t676.length) := [(0x896d9ccd18bfefad10,1,14),(0x954113f5b314f5b20,1,17),(0x1219eb20a693208c8c,1,29),(0x5744145b32586fbb30,9,25),(0x32d5e96a55ec2be640,11,17),(0x3134314b00bfbed998,11,18),(0xc4d79a021db1be20,11,26),(0x3dd0d60c0c42dced0,11,43),(0x722ea8a0fbc56afbc,12,43),(0xaa6b2cf5ff870d664,13,17),(0x15fe15310a8dc88a6,13,43),(0x1dafbc7c8a3fc3bde,13,44),(0xb1f007e4e3ad14db4,13,46),(0x16fde7a7649bf507aa,13,56),(0x2d30da9d9d481d930c,15,44),(0x27f65d22822943780,16,18),(0x89c2378525e82864c,16,22),(0x5c1c227bdbd849d34,16,24),(0x49c99f279482e7cdf4,16,34),(0xa52bfe0db1865ae0,16,42),(0x3d7e360999fc4239c,16,50),(0x3106d21e9458ff3498,16,52),(0x14b10945b2806b679a,16,56),(0x150e1c922718074fd4,17,17),(0x4f2aa4d7038b8fc6c,17,25),(0x8d3c45695972e0918,17,29),(0xf17b78b50232d6f4,17,30),(0x7e79e46a04c1adf9a,17,47),(0xad3abdff6b584b76c,17,49),(0x2817606cccbd49c8c,18,24),(0x1aaa79c7deb739468,18,43),(0x11f962065fa46dd86a,18,52),(0x13d8bb4bc2262dded6,20,53),(0xa7f293ec31bc5a38a,22,47),(0x769554e07a22b38de,22,52),(0x3d4637d8e682a2d30,22,53),(0x24dd96e2489b379a6,22,54),(0x5c7f4c7140ade9502,22,56),(0x72440a1febfd5124c,24,24),(0x1d1b9c2f9faf7542,24,40),(0x3f0809d334513fc74,24,45),(0x5830e3fbd4d659e48,24,53),(0xb16f8f244c2d235d4,25,29),(0x2559c2994c2a63438,25,44),(0x2908aea254fa683450,25,46),(0x6c585a1b5e4f3711c,26,49),(0xaeb0febbe947cb3ea,26,56),(0x15cd2bcec2e8400f5a,27,49),(0x2ae58a93cdc75e8c6,28,56),(0x1e083e4cd343d7d62,29,56),(0x304756b1fedd99cef4,30,34),(0xe387c2a0a7ddad878,30,44),(0x7302310f9cef7f674,31,34),(0x2662c229567ae29402,31,49),(0x4fcdcee614a1d00d8,32,32),(0x72021b4b8694a655e,32,54),(0x1585d4f2c1fe074630,33,49),(0x338283bf06607088c,33,56),(0x520dee5fc92d7838,35,42),(0x1cc1218514a105d0e,35,43),(0x13a0a7290a565292e,38,44),(0x3940ff6978646f53,40,43),(0x1af5aee8d77a26b3e,40,52),(0x2200412786748fa18,41,44),(0x3227753c3bebb29cb,42,52),(0xa3ae19acf2ef541,43,45),(0x648e636d2b47641a,43,46),(0x13f373b9852874036,43,48),(0x31a4c22c88a090284,43,49),(0xe656f6eb79eeb116,43,52),(0x23b6dc172f9641afda,44,44),(0x9c65c2d38f88ce33c,44,54),(0x3a9ac198de0a00e16,45,53),(0x1361a6b6dd73f54970,46,47),(0x3927cec621fcb6c79a,47,49),(0x1aa050c5b8fb03e555,49,54)]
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
theorem conclusion : AffineWireTree.Solves t676 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N676

namespace W113Vega13.C08.N678
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t678
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t678.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x3bd1677ccf849ab7bf04e,0x21011000011,[.raw 2 0x3f75ff5 25 0x137024b39052e032b02211e20021d021620112010040f5515]⟩,⟨2,0x15ad2be0aa671b47f3f3c,0x1001010110002,[.raw 2 0x1f775ff 10 0x1350222040134020204]⟩,⟨2,0x255fcd47bde7ceac88ab2,0x110201001011,[.raw 2 0x35fdf75 30 0x1340202933802933632310d2b032a322303c2220284181410640e04d815]⟩,⟨2,0x264cb991c3780be836a72,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x12f02013302]⟩,⟨2,0xb12a8ea64db45299af7e,0x110101001012,[.raw 2 0x35ddf77 21 0x134020d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,0x291827e767130de4328e0,0x110101000112,[.raw 2 0x35ddfd7 10 0x1320201350222020306]⟩,⟨2,0xc1f977e297234c4b4930,0x110101001112,[.raw 2 0x35ddf57 10 0x1340202040135022204]⟩,⟨2,0xeb424f3fb3dcddf44784,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x12e020133020104]⟩,⟨2,0x1a5f755964e0ee870db70,0x1120100111100,[.raw 2 0x17df55f 25 0x4b39052e032b02211e20021d021620112010040f5515013702]⟩,⟨2,0x28692823720115b2848e2,0x1001021010001,[.raw 2 0x1f7ddfd 8 0x135020133020104]⟩,⟨2,0x9e6e3374b36a6eecfa90,0x1101021010001,[.raw 2 0x177ddfd 8 0x135020b04012702]⟩,⟨2,0x30f157236fdf9b0e59b74,0x1021010000011,[.raw 2 0x1f77ff5 26 0x13902012a0129012803261e2166200a1e141a0a160a13029815]⟩,⟨2,0x228c054006e2740cd4b40,0x1121010000011,[.raw 2 0x1777ff5 23 0x139020b040537052e052d052c05270221062002180f11]⟩,⟨2,0x3c2ce4c895bca7609b6ac,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x16812e84bff82eb3389d4,0x2010010001111,[.raw 2 0x3df7f55 10 0x12c0203040138020b04]⟩,⟨2,0x63b0dbd28eb40bc07a40,0x1020010000111,[.raw 2 0x1ff7fd5 10 0x12c0201330131012d06]⟩,⟨2,0x15c3a0a95270adea9b482,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x1350222040136020304]⟩,⟨2,0xf4d3b415ef280254f478,0x121001010011,[.raw 2 0x377ddf5 10 0x131020133012d012c06]⟩,⟨2,0x428d5bc543c7edd99286,0x110110201100,[.raw 2 0x35d7f5f 8 0x13302012e020104]⟩,⟨2,0x174c3f8c1b5293d10aa58,0x110211000110,[.raw 2 0x35f5fd7 25 0x136021439053828340f2e012b282210180216021208112d15]⟩,⟨2,0x8f0cbefea1b4f27d213c,0x1001200111001,[.raw 2 0x1f7f57d 25 0x1439053828340f2e012b282210180216021208112d15013602]⟩,⟨2,0xfea1b5ecd114cfff03d6,0x120101001011,[.raw 2 0x37ddf75 32 0x134026439193832363231322c022b022601962332221e2032180a110a0e7d1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t678.length) := [(0x18e06cb4cdcb955269a2bc,1,14),(0x76c226c7a276c5ef468c,1,42),(0x20af245d78358284083d0,11,13),(0x106b8a6fb2cdb95cf9d3f8,11,18),(0x104bcf5cdb6fc3cc59c654,11,26),(0x46966b18e2f053264e04,11,40),(0xe49364a48af21a40ef98,13,26),(0xef771e6347f77343a824,13,43),(0x19157bfd5591fe382e5fc,14,29),(0x9e2aaa9f978b12d6cb38,14,49),(0xcfc2ab54eaa31e6d0b02a,14,57),(0x5cf04ac4a4e44475bd5fc,15,44),(0x398d0ba56d6d0241268a,15,52),(0x2e54c911f57eefc2a8c30,16,16),(0x35d624f7b81c9922031c,16,22),(0xf4e04e5205fc97ecd2bfc,16,35),(0x92e463928b5c54777cc6,16,43),(0xa466c66b46b03b92d90b0,16,44),(0x2856648602115a3bac5dc,16,52),(0x8d065de7a0e9f7a5b10c,17,17),(0x2e9ff9f554af781802704,17,19),(0x11322dc35ba9f434ea73d0,17,47),(0x5d41d9dfa80f94f97fe6,18,52),(0x692d0a5a736b7ee9ba12,20,44),(0x368c0772007dc56d886b6,22,54),(0x95356494686ca6816b632,23,57),(0x32ab15babba65efe6e24,24,46),(0xbe1adfe6579877ff3dbc4,24,51),(0x30a585c5ba50448cc3602,24,53),(0x34b70977899b9274dda2,24,55),(0x5cfde17a3270aade83fa8,25,46),(0x82db68f3555897a2ef6c6,25,49),(0x93df1476b4621919c557a,25,56),(0x6461094687f481ea4eaa4,26,35),(0x78a6354d217e668c747dc,26,49),(0x26ac0b83b4b3f563918ca,26,56),(0xfdcc3b67ba72006973bb4,26,57),(0x50e32ce865db1ab662498,29,31),(0x517f0103096d69a233f3e,29,50),(0x48dd3146ffc98767b73c6,29,54),(0xc01ac81eb71e6092e670,29,55),(0x22d23620c41d256f2938,30,32),(0xf62f3d2b7158577a1d478,30,35),(0x7e9738b9c6b545dd78f8,32,32),(0x234adc4083356e81640a4,32,39),(0xc19d3012641a300a7ee0,32,43),(0x6595769aac0cfd15d1af6,32,50),(0x344ec7305f8160c1ea8d0,32,54),(0x5d23182367f07b050a188,33,35),(0x3eb42a2aed852fdf86b4a,33,44),(0xbf7784f781908e1da00c,34,40),(0x6038a4fc8227a51e90a4,35,41),(0x178f7977fb6020bc6c842,35,43),(0xd14698977b5d8687c385,40,52),(0x3e5516f82cbf3fd31eea,40,57),(0x9a9fcc9f4b25d0d3d389,42,54),(0x617687c40b0328795c61,42,57),(0x63874c4f1d177b32035,43,43),(0xa0658c17995957e08a0f,43,44),(0x11403e33f8dbec41a58d2,43,45),(0x11fd4ade9f2296acf6922,43,46),(0xcba21b4504c1fc866b22,43,52),(0x72194300fc2a7f939020,43,53),(0x45994e36b0e46f9e2d62,43,56),(0x4f164aad39ee1606e875,43,57),(0x3a348015663a889289b38,48,48),(0x44ecea0decb366667107a,50,54),(0x28b5d898b5562877737d,51,51),(0x1456615e0f3253c5229299,55,55),(0x8c8bc255021b03e402f28,57,57)]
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
theorem conclusion : AffineWireTree.Solves t678 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N678

namespace W113Vega13.C08.N679
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t679
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t679.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0xdd3de0be30784bd60ab2d6,0x11021000011,[.raw 2 0x3d7dff5 25 0x137022d392d35022b021f0219141802112610020f640b6415]⟩,⟨2,0xeb34c893b774c222c09f08,0x111012000011,[.raw 2 0x3577ff5 10 0x130020139012d012c06]⟩,⟨2,0x128ec1ebcec896a952fa67c,0x1100120111100,[.raw 2 0x17df55f 25 0x2d392d35022b021f0219141802112610020f640b6415013702]⟩,⟨2,0x3fe67d922f8ba031a87330,0x1010010000211,[.raw 2 0x1df7ff5 8 0x12c020139020904]⟩,⟨2,0x3650dfad9013af1b5f4b6e,0x1010010000112,[.raw 2 0x1df7fd7 35 0x12c0201a539503750345530032b01a022021d041c021b041a22184412018c0901ff1b]⟩,⟨2,0x1c79c726d4ae2a72698333a,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x12f02013302]⟩,⟨2,0x969742bc6b42a9e0bd565e,0x1110010000112,[.raw 2 0x15f7fd7 29 0x12c020b042339373737341e2e012b3222021d18180216021208113c17]⟩,⟨2,0xb2623d008506f64e64e916,0x110201001011,[.raw 2 0x35fdf75 30 0x1340202933802933632310d2b032a322303c2220284181410640e04d815]⟩,⟨2,0x272257ff420fb590ac8ebe,0x100102111100,[.raw 2 0x37df55f 8 0x139020137020c04]⟩,⟨2,0x7178c58e1fb5ffebe8f25c,0x100101111200,[.raw 2 0x37dd57f 8 0x13902012c020904]⟩,⟨2,0x920b6b81a1c0ea1536aadc,0x110101001112,[.raw 2 0x35ddf57 10 0x1340202040135022204]⟩,⟨2,0x5225cb81a4127382106064,0x1100100111102,[.raw 2 0x17df55f 27 0xf390f34232c012b2822021f061808120a1102101e0b2817013702]⟩,⟨2,0x9403cd8a07f0ac824d7094,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0x3050ff2084c26121d803dc,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0xbe57c52fc1ecf533e57206,0x10012001111,[.raw 2 0x3df7f55 14 0x1390137012c0203080138020b04]⟩,⟨2,0x236c61a5cd51157344d958,0x2010010001111,[.raw 2 0x3df7f55 10 0x12c0203040138020b04]⟩,⟨2,0x537315d45c44cc890334da,0x110012000111,[.raw 2 0x35f7fd5 10 0x1390130012c06012d02]⟩,⟨2,0x771cd9102726116145e0ba,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x189ee2728bc4168fffae22,0x110012001111,[.raw 2 0x35f7f55 12 0x1390130012c020308013802]⟩,⟨2,0x43a72d76a8ce2a64995338,0x2001101111000,[.raw 2 0x3f5d57f 8 0x12d02012c020b04]⟩,⟨2,0x1729aa779d85f1ea7b7084,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,0x1dcca67db47a106f2479cf8,0x121001010011,[.raw 2 0x377ddf5 10 0x131020133012d012c06]⟩,⟨2,0x83fa5b030abc9a0efeb8b0,0x110102001011,[.raw 2 0x35dff75 25 0x134020539053805370a360a3505310a2c1e23061804111415]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t679.length) := [(0x74b85d5fe5f018684e80cc0,1,14),(0x320e6bcef663f3875924b04,1,17),(0x3f43a46d0c8e3e0de05809c,1,18),(0x24e08a3780a68f98fd15fa4,1,22),(0x616af0bba480b2b97a10e8,1,42),(0x16c0343e3f7b2e18f3d00a,3,40),(0x48a02288534a77b2c9f198,3,43),(0x423f4305affdd54129613c,9,25),(0x495c17d771bfee27354324,11,43),(0x8318f2ae553acf6221ad14,12,43),(0x430ac498340c032725a6d8,13,43),(0x6af2928695b163c5b733ce,14,47),(0x2862719af196ba645bff688,14,49),(0x1e024ca732cadfcbd695068,14,54),(0x11bca959c88caea3890cb78,16,22),(0x1587f8c71a644c17c6133c,16,43),(0x1f4d2cfd89fc0aadcbae9ac,16,44),(0x3abc46fb7b873590d7a8866,16,51),(0x57e7df6eb7d07f30dcc95c,17,17),(0x1687dcf41cdd49fa601de08,17,47),(0x300f6c854eb88b9cfedcf64,17,49),(0x4940a4980666911f765758,17,52),(0xb770655fbc779f1d80c02c,19,29),(0x6492caae8a01bde256fe36,19,49),(0x620566c6b7872176fca7e,19,52),(0x166bc78ffa70803c5777184,20,35),(0x241bbf0d44f8208563cee26,20,52),(0x2606b2660e307c8db4f8fce,20,55),(0xe2ba3564accc131375dc7c,21,35),(0xb3eb3d3f2f7d71f2d5c302,21,44),(0x93498b9c15ebf311cd5e,22,47),(0x104c868ab38527593503e10,24,24),(0x69fa2e1aa5abf34893906,24,40),(0xb61b0b06af1387ddbc6992,24,48),(0x32b0882ccb227b46c81b052,25,46),(0x2b61db779d175bdc0b94728,25,55),(0x2bd837a0eb6461912e8eaba,25,56),(0x8408740c301172b38d797a,29,48),(0x90e1f24968658178fea3adc,29,57),(0x17fa8b9fa5ff0da4f377384,30,34),(0x112f914d3fc22fd65d09e46,30,44),(0x724c617961550996354630,30,56),(0x54ae050db9dc29934c1afe,31,49),(0x157bbba99018f7097b8f4d8,32,35),(0xd02d5bbed739c935880ee6,32,50),(0x14367cb89a04b621983b158,32,52),(0x1cceb9b4ccfe458eff73ed0,33,35),(0x1fde26246e6a9224868594,33,49),(0x9961fca399b523da11084e,33,52),(0x73e2028187e7c45db7706c,34,41),(0x4dd20e0ac5ad6af452e864,34,43),(0x18359a5a47b59ec85167c8,35,42),(0x36b37a4bbd8b9076d6610e,35,43),(0x10d4d395c1c2414e69f6a,38,43),(0x1b47f775c59dedc3d400af,38,55),(0xd256082a80b330e7b5ed5,38,57),(0xea1c3c90a4083a8c40ac30,39,46),(0x7f9c757f8afafe0c46195,40,43),(0x439e1966f1214bd46248a2,40,52),(0x44576e09d315c1c71e58d6,41,52),(0x412afbbbfd7bd83df99513,42,44),(0x244d771761096590bc896d,43,44),(0x1ec1253aec695f59b1d354,43,48),(0x4c3c9a87ea292c19fd50b7,43,49),(0x1a3c6df95f2d303ba12b744,46,56),(0xd5df9c7575f1f921acdc734,47,49),(0x1119bde878f7cf8cebca323d,55,55),(0x7332abf3ef197b16044f225,56,56)]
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
theorem conclusion : AffineWireTree.Solves t679 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N679

namespace W113Vega13.C08.N680
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t680
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t680.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x40d1cecc3a454634,0x211011000011,[.raw 2 0x3d75ff5 6 0x13002013702]⟩,⟨2,0xafa4d4ebded13768,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13702013002]⟩,⟨2,0x8dd63166c8cc0444,0x111021000011,[.raw 2 0x357dff5 10 0x1300201370135012706]⟩,⟨2,0x2618246b35a09378,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1370135012706013002]⟩,⟨2,0xa0aaf4abcd93dab0,0x111001020011,[.raw 2 0x357dff5 10 0x1310201370135012706]⟩,⟨2,0x40684e6ad155d372,0x1101001210001,[.raw 2 0x177ddfd 10 0x1370130012e06012702]⟩,⟨2,0x87caf7915a2dd60,0x1001010110002,[.raw 2 0x1f775ff 10 0x1350222040132020304]⟩,⟨2,0x27245778bbd34198,0x1001010111002,[.raw 2 0x1f7757f 10 0x1350222020306013202]⟩,⟨2,0x39c01894b7dbe3b8,0x1020010000111,[.raw 2 0x1ff7fd5 10 0x12c0201330131012d06]⟩,⟨2,0x6bcdbeee22d24642,0x2110010000111,[.raw 2 0x35f7fd5 10 0x1370130012c06012d02]⟩,⟨2,0x896f7e8a189978e8,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x12f02013302]⟩,⟨2,0x73f119d260b927dc,0x2010010000111,[.raw 2 0x3df7fd5 10 0x12c0201370130012d06]⟩,⟨2,0x1e49b8b1e2adb954,0x110112001110,[.raw 2 0x35d7f57 8 0x136020304012e02]⟩,⟨2,0xb03653c2e405636,0x121101111000,[.raw 2 0x375d57f 10 0x1330131012d06012c02]⟩,⟨2,0x4f00491073f96dea,0x110201001011,[.raw 2 0x35fdf75 23 0x134020537143605350f2e052c1e22041d0e18020e1e13]⟩,⟨2,0x22807816301ed7f6,0x110101001112,[.raw 2 0x35ddf57 10 0x1320203040135022204]⟩,⟨2,0x1029755d6b5bbda2,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x1350222040136020304]⟩,⟨2,0x102786126ef64498,0x110110201100,[.raw 2 0x35d7f5f 8 0x13302012e020104]⟩,⟨2,0xbfdad10fa0fcf00,0x1100100121100,[.raw 2 0x17df75f 10 0x1370201350131012706]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t680.length) := [(0x279d91bd0a2bb2590,1,14),(0x34c863831ce3f7c04,1,17),(0x19905fa258765d730,1,22),(0x7574e05480bd7e56a,1,46),(0xdcfb9310d19cf90c,1,49),(0x16a92ef66ff185ed0,3,16),(0x3c0f7666339163a00,3,48),(0x2e318f84bc1328e68,9,25),(0x47c52b7b595b8c38,9,26),(0x6e6157dbaf669f218,9,54),(0x149165246bfac6a8a,11,55),(0x2503e518323158e38,13,35),(0x1ecfca8869b6f746,13,43),(0x12334858e671548d8,13,44),(0xf58dbf3b293fe60,13,52),(0x351d3c9af2cf2c10,14,17),(0xc0db1ddb4aa9b41c,14,44),(0x12a6161b2feff62d0,15,35),(0x104ee967f4ff39d60,15,44),(0x2171fd92ed2d1a368,15,52),(0x5ba4145232eabb20,16,34),(0x3b41c9e3660782d24,16,35),(0x21208eabaf97c2a70,16,44),(0x9f9c3ea8de47f2d2,16,52),(0x3ad735d5ffdc0556,16,55),(0x10cc0177e91c26fc,17,17),(0x116063db881945428,17,35),(0xf7c66e0e23f234a2,17,46),(0x87877de60645cb0c,17,49),(0x689f6e91ae678de0,17,52),(0xf72b8a1f8443cec4,18,52),(0xc3b35eb89274e7dc,19,35),(0x4f7df708eb8ef64,20,24),(0x10c06a6cd2dd46fca,20,39),(0x130ed5224a8390f98,24,24),(0x635dbaf5972b2c18,24,34),(0x1a5d32452f42b42d4,24,45),(0x9b87231528efe114,25,34),(0x1ab6c180e2971882a,25,45),(0x58e1548379f4ac5a,25,46),(0x97600df7e17fd788,26,44),(0x19bcbf0dd4b0149f6,26,45),(0x1a6431c18e71fbe02,26,48),(0x24550680a6e8eb0de,26,52),(0x3d1ba4ff23589c70,29,31),(0x38e8bbfd78c171cf4,29,35),(0x304cbac3aa327d10e,29,52),(0x2ecd544a3ba664a60,29,54),(0x3754a6e5756b8810,30,34),(0x190e85c8b257d541a,31,48),(0xba317bd5e588b9e,31,52),(0x13257f72b1adb5c3c,32,35),(0xe5a78624111a9930,32,44),(0x5a40b41e142d8ce2,33,52),(0x1c2922342f6426604,34,39),(0xa18b0eb2c354d402,34,43),(0x1ab6fc1434a97e062,35,44),(0xb4aae780110a2c5,38,52),(0x2afeaa06c9951f4d,39,46),(0x38de5089a19676a1,39,51),(0x1f3303085abc927,40,43),(0x25998f18344d5450,43,44),(0x507397bcec2fce07,43,45),(0xd00c6c840fab603,43,49),(0xf15fee647fd61c3e,44,44),(0xd5058aee482d383a,44,55),(0x1008633772b945e32,45,46),(0x3542a4cf259572f82,45,50),(0x650bc69542c74a9d,46,54),(0x349e96071eb204b91,47,49),(0xf02124aca3832706,49,50),(0xc9ee0be66b06596c,51,51),(0x5066c6034f6b920e6,55,55)]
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
theorem conclusion : AffineWireTree.Solves t680 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N680

namespace W113Vega13.C08.N681
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t681
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t681.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x4b64f,0x121011000011,[.raw 2 0x3775ff5 15 0x130021935192d192c012b0126190b]⟩,⟨2,0x22de6,0x110101001012,[.raw 2 0x35ddf77 21 0x134020d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,4945,0x110110201100,[.raw 2 0x35d7f5f 10 0x133020135012f012e06]⟩,⟨2,52847,0x110110201110,[.raw 2 0x35d7f57 23 0x193505331930012b0c1e021d021a0a180c103c13012e02]⟩,⟨2,15593,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0x21c5f,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x12f02013302]⟩,⟨2,26585,0x1020100111100,[.raw 2 0x1fdf55f 15 0x1935192d192c012b0126190b013002]⟩,⟨2,44794,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x1a869,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,28138,0x1001011020011,[.raw 2 0x1f75ff5 11 0x12f021935012b01261907]⟩,⟨2,62007,0x1020010000111,[.raw 2 0x1ff7fd5 10 0x12c0201330131012d06]⟩,⟨2,66470,0x121001010011,[.raw 2 0x377ddf5 10 0x131020133012d012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t681.length) := [(3020,0,0),(5535,0,1),(4929,0,2),(4817,0,3),(4890,0,4),(4635,0,5),(4904,0,6),(4986,0,7),(5057,0,8),(4855,0,9),(5022,0,10),(4686,0,11),(4198,0,12),(2370,1,1),(5185,1,2),(4797,1,3),(6372,1,4),(4665,1,5),(4983,1,6),(4534,1,7),(5319,1,8),(4485,1,9),(4707,1,10),(5051,1,11),(5436,1,12),(0xc479d,1,46),(2687,2,2),(5062,2,3),(5691,2,4),(5213,2,5),(5117,2,6),(4735,2,7),(4681,2,8),(5013,2,9),(4890,2,10),(5512,2,11),(5730,2,12),(2663,3,3),(4931,3,4),(5437,3,5),(4979,3,6),(5433,3,7),(5218,3,8),(5246,3,9),(5204,3,10),(4912,3,11),(5146,3,12),(0x22202,3,25),(0x6c6ef,3,36),(0xc5b3c,3,48),(2312,4,4),(4993,4,5),(5214,4,6),(4566,4,7),(4461,4,8),(5020,4,9),(4929,4,10),(5693,4,11),(5332,4,12),(2847,5,5),(4743,5,6),(5524,5,7),(5388,5,8),(5111,5,9),(5035,5,10),(4576,5,11),(5316,5,12),(2726,6,6),(4930,6,7),(5497,6,8),(4985,6,9),(5186,6,10),(5410,6,11),(5350,6,12),(0x1eb0e,6,53),(2930,7,7),(5408,7,8),(5486,7,9),(5417,7,10),(4499,7,11),(4611,7,12),(0x24ccab,7,44),(2092,8,8),(6041,8,9),(5591,8,10),(5760,8,11),(4835,8,12),(2451,9,9),(5136,9,10),(4462,9,11),(5032,9,12),(0x3c4840,9,35),(0x40c31e,9,47),(0xe6684,9,48),(2655,10,10),(4928,10,11),(4893,10,12),(2763,11,11),(5867,11,12),(1157,11,43),(0x2763e,11,46),(0x1fc8e5,11,52),(0x361b1f,11,53),(3119,12,12),(3820,13,24),(17800,13,43),(0x3a866,13,44),(6307,15,43),(43225,16,24),(3068,16,43),(0xe1ecf,16,44),(18344,17,52),(0x3828e,18,52),(40849,19,35),(0xc7b28,24,35),(0x84f49,24,36),(0x1c995,24,48),(0x37d9d,24,52),(79802,25,44),(60599,25,45),(0x5ead7,25,49),(36405,26,48),(0x324eb,29,31),(0x26319,29,35),(1048,29,43),(0x5a654,30,44),(0x1aae2,30,46),(0x604e4,31,44),(0xc22e2,31,45),(0x6885f,31,49),(0x45382,31,53),(3412,32,43),(6397,35,42),(93541,35,44),(0x15892a,35,46),(0xbbc8b,35,50),(0x237333,35,53),(0x189a04,36,45),(0x1bca60,36,46),(0x25bf0c,36,53),(12474,37,43),(1932,38,43),(57913,38,53),(37,40,43),(50403,43,44),(18206,43,46),(0x19597,44,44),(0x9047f,44,48),(0x82ddd,44,51),(0x8e8bb,44,52),(0x25369,45,50),(0x189cd3,46,47),(0x444a5,46,48),(87843,46,49),(77648,47,49),(0x600ef,47,53),(0x14a2d9,48,53),(0x76547,49,50),(0x7d1a7,51,52),(38670,52,52),(0xd701b,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(778,![18,-21,-25,9,-23,10,-11,33,9,15,13,-32,-40]),(135,![4,19,-10,-1,-18,6,14,2,-40,30,12,28,-8]),(39663,![2,-3,0,0,0,0,-2,-2,1,-4,0,3,3]),(78924,![1,0,-2,4,0,-1,-2,3,1,-1,0,-1,-2]),(601,![13,-2,-21,40,-3,-12,-20,25,8,-5,2,-6,-16]),(1334,![33,8,-23,-20,2,-40,28,-11,-3,5,14,25,-25]),(24515,![3,-1,-4,2,-3,3,-4,2,2,0,-1,0,0]),(0x4c9e8,![1,-1,0,1,2,1,-1,-2,-1,-4,0,1,1]),(19410,![2,0,-1,-2,0,1,1,0,-4,1,1,2,-3])]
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
theorem conclusion : AffineWireTree.Solves t681 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N681

namespace W113Vega13.C08.N682
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t682
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t682.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2b5f2,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,11136,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x2c892,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x12e020127020b04]⟩,⟨2,0x1b4ca,0x111021000011,[.raw 2 0x357dff5 27 0x130021932192c012b32240220021f081e02190c180a1102103717]⟩,⟨2,9984,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0x1c714,0x1020010000111,[.raw 2 0x1ff7fd5 23 0x12c020a320a30052d0620041d041c0214021102101913]⟩,⟨2,4956,0x2001101111000,[.raw 2 0x3f5d57f 8 0x12d02012c020b04]⟩,⟨2,69748,0x2101101111000,[.raw 2 0x375d57f 8 0x12d020b04012c02]⟩,⟨2,0x1a56d,0x1000120111100,[.raw 2 0x1fdf55f 27 0x1932192c012b32240220021f081e02190c180a1102103717013002]⟩,⟨2,0x1bca2,0x110101020011,[.raw 2 0x35ddff5 10 0x1310224040132020204]⟩,⟨2,94079,0x1001020111000,[.raw 2 0x1f7f57f 27 0x13202192f0c2b022a04a6240a210a1f781e781b0a0f6e0e04f115]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t682.length) := [(14229,0,0),(28144,0,1),(27851,0,2),(28400,0,3),(28078,0,4),(27959,0,5),(28366,0,6),(27974,0,7),(28041,0,8),(28074,0,9),(27942,0,10),(28251,0,11),(28313,0,12),(14039,1,1),(28098,1,2),(28145,1,3),(28157,1,4),(28068,1,5),(28065,1,6),(28118,1,7),(28043,1,8),(28021,1,9),(28107,1,10),(28105,1,11),(0x30ffbc,1,12),(0x719ad,1,16),(0x118a31,1,17),(0x66018,1,20),(0xa5771,1,29),(0x2ea16,1,32),(0x54006,1,34),(0x199ff,1,37),(73278,1,45),(0xe6451,1,46),(0x8d613,1,49),(0x100243,1,50),(14117,2,2),(27930,2,3),(28029,2,4),(28160,2,5),(28083,2,6),(28164,2,7),(28170,2,8),(28222,2,9),(28231,2,10),(27941,2,11),(27946,2,12),(14194,3,3),(28042,3,4),(28021,3,5),(28198,3,6),(28062,3,7),(27887,3,8),(27948,3,9),(27908,3,10),(0x1372a2,3,11),(28420,3,12),(88334,3,19),(0x5ab2c,3,25),(0x39a5f,3,29),(0x58a126,3,35),(0x6b5039,3,36),(48921,3,43),(0x247b7c,3,44),(0xa858f,3,48),(14186,4,4),(28204,4,5),(27493,4,6),(28013,4,7),(28220,4,8),(27792,4,9),(28164,4,10),(28677,4,11),(28007,4,12),(14073,5,5),(27849,5,6),(28134,5,7),(28126,5,8),(27989,5,9),(28229,5,10),(28056,5,11),(27885,5,12),(14737,6,6),(28108,6,7),(28009,6,8),(28844,6,9),(27780,6,10),(27217,6,11),(28529,6,12),(14075,7,7),(28116,7,8),(28166,7,9),(28138,7,10),(28036,7,11),(28106,7,12),(14068,8,8),(28113,8,9),(28155,8,10),(27953,8,11),(27909,8,12),(14298,9,9),(28048,9,10),(27299,9,11),(28078,9,12),(99080,9,30),(0x1fa68,9,35),(0x1154cc,9,36),(14053,10,10),(28295,10,11),(28131,10,12),(14372,11,11),(27758,11,12),(0x28e8b,11,31),(13997,12,12),(0x1a1f6,12,43),(9746,16,43),(0x2c8ce,16,44),(49107,17,24),(43083,17,50),(997,18,43),(54205,18,47),(20102,18,48),(5429,19,46),(16988,20,39),(47722,20,50),(0x418be,24,45),(2314,24,50),(0x5be86,26,50),(0x36909,27,35),(0x43f88,27,45),(68182,27,46),(0x2d051,27,50),(21047,29,29),(0x3465e,29,31),(96677,29,34),(0xef3a3,29,35),(0x89b7d,29,36),(0x3e903,29,39),(27261,29,43),(0x4f4d8,29,44),(0x2337e,29,48),(16722,31,46),(0x3e8cc,31,48),(0x2b43d,31,49),(0x655f6,31,50),(0x6c0c2,32,34),(0x240ab,32,39),(5264,32,43),(0x53bc87,34,36),(0x1f0f7f,34,44),(0x36cfce,34,50),(0x11d0f4,35,44),(0x485c6,39,39),(0x87cdc,39,44),(64428,39,45),(26200,43,44),(70807,43,45),(34068,43,46),(38419,43,50),(0x173018,44,44),(0xbc6dc,44,48),(0x22e5a,44,50),(0xc671e,46,46),(0x32e49,46,47),(0x1401ff,46,48)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(883,![33,4,-22,40,-1,-13,13,-5,-21,-21,-13,22,22]),(897,![5,-1,1,1,-19,-6,40,1,-1,24,-7,-28,10]),(634,![4,-4,-8,17,10,-15,8,2,-5,-15,22,-23,-40]),(0x1b657,![2,4,-2,-3,-2,1,1,-1,-3,3,2,4,-3])]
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
theorem conclusion : AffineWireTree.Solves t682 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N682

namespace W113Vega13.C08.N687
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t687
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t687.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x5ebe7f6ab081135180,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x6abecfa99887f2aacc,0x1020010000111,[.raw 2 0x1ff7fd5 23 0x12c020a350a30052d0620041d041c0214021102101913]⟩,⟨2,0x7cfa8feaa8551959c,0x1000100111102,[.raw 2 0x1fdf55f 29 0x28310f2e052d142c012b28220a21061d02160212081114032d19013002]⟩,⟨2,0x540f65e18c4bf45506,0x1000120111100,[.raw 2 0x1fdf55f 23 0x1e31192f012b02210a2002190c180a10020f3c13013002]⟩,⟨2,0x18d8297f431b0e870e,0x1020100111100,[.raw 2 0x1fdf55f 23 0x5350531052d0f2c0a220420041d02110a030a13013002]⟩,⟨2,0x2ad5ae8c64f33c105c,0x111021000011,[.raw 2 0x357dff5 23 0x130021e31192f012b02210a2002190c180a10020f3c13]⟩,⟨2,0x197aef582d88eb0e10,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x12e020127020b04]⟩,⟨2,0x1d3a32d30102f6e7c,0x2001101111000,[.raw 2 0x3f5d57f 8 0x12d02012c020b04]⟩,⟨2,0xb3f6e70c05690567e,0x121011001011,[.raw 2 0x3775f75 21 0x13002030405350a310a2c0a230220061d0211050f]⟩,⟨2,0x2b141b22f83fa4f7e0,0x1010010001112,[.raw 2 0x1df7f57 25 0x12c02030428311930052e012b1e230a22021e101d0a111913]⟩,⟨2,0x999c9758a24d80370,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215013102]⟩,⟨2,0x13b5056865089ac8e4,0x1001010121000,[.raw 2 0x1f7777f 27 0x135023234192c012b012a322428210a200a1e141d0a130a0e7d17]⟩,⟨2,0x996c06bda33e3e53e,0x1001010121010,[.raw 2 0x1f77777 28 0x1350201047d31192c072b012a01263c200a1f3c1d0a11320e01af15]⟩,⟨2,0xc3723d07cbe374d9a,0x1001021010001,[.raw 2 0x1f7ddfd 8 0x132020127020b04]⟩,⟨2,0xd5b265569f3eeb8c6,0x1101021010001,[.raw 2 0x177ddfd 8 0x132020b04012702]⟩,⟨2,0x282bf57a7f38aa430,0x1001020111010,[.raw 2 0x1f7f577 28 0x13502010402ac31019630072b012a01263c200a1f3c1d3c0e01af13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t687.length) := [(0x54df868b824eab883c,1,13),(0x266dba22a0fb627ee2c,1,16),(0x5e0a80591433040adc4,1,17),(0x13c0833294dc4c5e78,1,18),(0x1080ec9bdaa222b4a6,1,40),(0x232f07397f5d3aa5d8,1,41),(0x199bf4ed268481c634,1,42),(0x1455630a0de8066040,3,13),(0x1b4a5a99bbaa06ef84c,3,31),(0x1f0a9271e1b4355b56,3,41),(0x3131fe15fc05881292,3,43),(0x11454a0117cba289464,11,16),(0x1e63874ab7c782bd6a,14,44),(0x1ed156f2507c953b88,16,43),(0x128f4019839ea3cbf0,16,44),(0x2b6f55c0a66899665e,16,49),(0x104dca3981ebb4bd46,16,53),(0x185338853619aae574,17,17),(0x779b0fef3abe707e42,17,45),(0xedda029e4b18bca0b2,17,49),(0xab17c90dbd4e9f5ce,18,43),(0xddc02d723b2b894ea6,18,48),(0xf11b2416741f38088,19,19),(0x1cb3b996b80ee525c2,19,49),(0x1ebb353cc5a61bad52,20,39),(0x7bd0a99859f3b5f56e,20,49),(0x4886edee7efdf97662,20,53),(0xc9ea87bb80e0e7938,21,29),(0x69043558e7f6475638,22,30),(0x1ea7194c03a3af796e,22,44),(0xcd0f3eea5272563b8,22,53),(0x4f52065a42d3e3a068,24,29),(0x44b8058f82268c02b4,24,32),(0x11ff6d23466ac046cfe,24,49),(0x39cb952ceabc6ef9ec,25,29),(0x28e2ff8b01b8e0dc9c,25,46),(0xce9d723b6b815ad14,26,29),(0x189bf02ce89076ebc10,26,44),(0xf7fb917082838f4e8a,26,45),(0x169c3b98898685e427a,26,53),(0x7d65e5c4bef59ea574,27,29),(0xb1e18e064b5038cc8c,27,35),(0x3a7e9e13c363c0bf20,27,45),(0xade60f7ead3926157a,27,53),(0x1b3a7011562a46542c,28,29),(0xbae121066f4c9a3b0,28,49),(0x1a8c6809650e8e9564,29,30),(0x16bbcea7d60e28cfdb4,29,39),(0x94bd9c85dac0e380,29,42),(0x21642e0d177ec13f04,29,43),(0x47a716f5488c8c3398,29,46),(0x2b420f5b53ee536a82,31,45),(0xd607a07171406a30,31,46),(0x251da7ce026a19b340,32,32),(0x1deac03b0b3cc74aca,32,39),(0x21c020713572f5e04,32,43),(0x92fb04f2eedd72e50,32,52),(0x8c0c0c67d4f47754b8,33,44),(0x605f7b548a60d5d016,33,53),(0x1426852451304b6bc,35,38),(0x1e540c5fed8f989986,35,40),(0xee911e8dd34823008,35,41),(0x14d64f8b6d026d125a,35,43),(0x4162d5402b0e1a61dc,36,43),(0x1be91387eadec05682c,39,39),(0x3ffb0b570ae8cc9cb0,39,53),(0x16adfca231c63f6fbe,40,49),(0x1b7d272ec01d2141fe,41,49),(0x794998e47741dd83,42,49),(0x20b8cdc66520db212e,43,45),(0x1968032ac870429121,43,46),(0x2d81fb91220bb9334f,43,53),(0x1f902dfb34e157a39f8,44,44),(0x2e66203fc90c997dd8,46,47),(0xbf28824a8a4e916f76,46,48),(0x140c42397a2b1351c99,48,48)]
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
theorem conclusion : AffineWireTree.Solves t687 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N687

namespace W113Vega13.C08.N688
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t688
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t688.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1e223a4,0x111021000011,[.raw 2 0x357dff5 23 0x130021e31192f012b02210a2002190c180a10020f3c13]⟩,⟨2,0x101e483e,0x1000120111100,[.raw 2 0x1fdf55f 23 0x1e31192f012b02210a2002190c180a10020f3c13013002]⟩,⟨2,0x88c0801,0x111021010011,[.raw 2 0x357ddf5 23 0x7d33019630062b01263c1e3c1d0a1a3c0d02ac11013102]⟩,⟨2,0x390243e,0x1000210101100,[.raw 2 0x1ff775f 26 0x13102012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x1b80f73,0x1010010000112,[.raw 2 0x1df7fd7 27 0x12c025f313230022b5a23021e261d021c021a021214115a033717]⟩,⟨2,0x12c3e55,0x1010010001112,[.raw 2 0x1df7f57 25 0x12c02030428311930052e012b1e230a22021e101d0a111913]⟩,⟨2,0x2e96f21,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x12e020127020b04]⟩,⟨2,0x2e8dbaf,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0xfd191e3,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x225a7e,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,0xdfb210,0x1001010110002,[.raw 2 0x1f775ff 10 0x1320222040135020304]⟩,⟨2,0x15a1f31,0x1001010111002,[.raw 2 0x1f7757f 10 0x1320222020306013502]⟩,⟨2,0x66650e,0x111021001011,[.raw 2 0x357df75 10 0x1300203040134022404]⟩,⟨2,0x2337698,0x1001021010001,[.raw 2 0x1f7ddfd 8 0x132020127020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t688.length) := [(0x42133,0,0),(0x830c1,0,1),(0x82ff0,0,2),(0x83261,0,3),(0x8412a,0,4),(0x82df3,0,5),(0x83160,0,6),(0x82dae,0,7),(0x82dda,0,8),(0x82ffc,0,9),(0x83629,0,10),(0x83243,0,11),(0x82ca5,0,12),(0x41c59,1,1),(0x834a0,1,2),(0x8340f,1,3),(0x82fbe,1,4),(0x83403,1,5),(0x83527,1,6),(0x83537,1,7),(0x8341d,1,8),(0x123ac4938,1,9),(0x83514,1,10),(0x32cb462d,1,11),(0xde5b96a1,1,12),(0x28f7e6fb,1,17),(0x550a6bfe,1,29),(0x101d706b6,1,34),(0x4676376,1,38),(0xb7d88977,1,45),(0x3df23eb,1,51),(0x4195d,2,2),(0x83429,2,3),(0x82e62,2,4),(0x83467,2,5),(0x837a7,2,6),(0x8371a,2,7),(0x83485,2,8),(0x838a0,2,9),(0x830a7,2,10),(0x83493,2,11),(0x83777,2,12),(0x4b57856b,2,45),(0x41a21,3,3),(0x83279,3,4),(0x83418,3,5),(0x83433,3,6),(0x83423,3,7),(0x83414,3,8),(0x83439,3,9),(0x8342e,3,10),(0x8341a,3,11),(0x8342b,3,12),(0xdba7e24,3,14),(0x4e2b4ccf,3,16),(0xdcd6258,3,25),(0x25d35119,3,30),(0x2259f46,3,31),(0x151ef125,3,37),(0x44b5da41,3,45),(0x5f708cb1,3,47),(0xe3e13ff4,3,48),(0xbd6e96c1,3,49),(0x42158,4,4),(0x82e39,4,5),(0x8311c,4,6),(0x83018,4,7),(0x82e02,4,8),(0x83498,4,9),(0x82dfd,4,10),(0x82f51,4,11),(0x83481,4,12),(0x41ba9,5,5),(0x833e6,5,6),(0x836f9,5,7),(0x8372a,5,8),(0x834b6,5,9),(0x830c2,5,10),(0x835fd,5,11),(0x836ff,5,12),(0x4197f,6,6),(0x833f1,6,7),(0x833fe,6,8),(0x83150,6,9),(0x837d6,6,10),(0x832ce,6,11),(0x8333d,6,12),(0x4194f,7,7),(0x83701,7,8),(0x831e6,7,9),(0x83861,7,10),(0x8344f,7,11),(0x8310b,7,12),(0x41ba7,8,8),(0x834ad,8,9),(0x830e6,8,10),(0x83617,8,11),(0x83714,8,12),(0x41812,9,9),(0x837c9,9,10),(0x83235,9,11),(0x83415,9,12),(0x6b25c4e9,9,45),(0x41946,10,10),(0x8372c,10,11),(0x835c0,10,12),(0x41a73,11,11),(0x83034,11,12),(0x705278c,11,43),(0x41a02,12,12),(0x1305357fb,12,35),(0x190fa74,12,43),(0xc45c92,13,43),(0x8afc192,13,53),(0x2a158a29,16,35),(0x1f39565,16,43),(0x53e47fd,16,49),(0xca5d36,17,35),(0x21b20adf,17,45),(0xade5dc,17,47),(0x6bb36f7,20,35),(0x66441d6,22,35),(0x3d489fe,29,30),(0xd00e00c,29,39),(0x9c7ef7,29,43),(0xcdd3aaf,29,48),(0x56d044d4,29,49),(0x150a8191,30,34),(0x6e6ba1,30,35),(0x55ae388,32,46),(0x69f11f7,34,43),(0xe7d2b63,34,48),(0xdc0d278b,34,49),(0x1680bb8c,35,37),(0x151e93a6,35,45),(0x4d7912df,35,47),(0x877b18f4,35,48),(0x5569377,35,49),(0xbd8130c,35,51),(0x36013c12,39,44),(0x3d5a8a55,39,49),(0x22c607,43,43),(0xe85957b,43,45),(0x3a5fdca,44,44),(0x1b8cb923,44,49),(0x3a6d67b,44,50),(0x9d11a838,45,49),(0x1e33bbc,45,53),(0x74d15a30,46,48),(0xa9d64d1,46,50),(0x17443e84,48,53),(0x5cf37c1c,49,51),(0x21bf634,50,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x24e7a3,![3,0,30,0,-38,-10,-34,40,-10,-23,4,-26,34]),(0xb21d37,![1,0,0,0,0,-1,0,1,-1,-1,-2,4,2]),(0x15945e,![6,0,1,0,2,-9,4,8,-9,-15,-18,40,20]),(0x90994,![12,-3,-29,0,-21,-6,11,30,-6,40,-21,-8,5]),(0x25cad,![7,-6,-3,0,-40,5,2,16,5,-14,25,24,-37]),(0x2a6a46,![40,20,-14,0,22,-25,6,-13,-25,4,18,2,-17]),(23522,![2,0,-18,0,0,15,-40,7,15,0,26,-9,-33]),(0x55dd6,![1,0,1,0,-14,-15,6,19,-15,25,12,-40,3]),(0x31264,![1,0,27,0,-16,-16,1,-3,-16,-30,40,10,-2]),(0x1046f6,![6,-1,-14,0,-1,-9,23,8,-9,22,-40,8,37]),(0x4577f6,![0,0,1,0,0,-2,-1,1,-2,2,2,-4,2]),(0x12c932,![37,-29,-14,0,40,-15,-4,-16,-15,-5,-4,-2,-14])]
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
theorem conclusion : AffineWireTree.Solves t688 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N688

namespace W113Vega13.C08.N689
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t689
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t689.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xdbf4d8efc0e9daefa,0x111021000011,[.raw 2 0x357dff5 23 0x130021e31192f012b02210a2002190c180a10020f3c13]⟩,⟨2,0xec6584da693d79c40,0x1000120111100,[.raw 2 0x1fdf55f 23 0x1e31192f012b02210a2002190c180a10020f3c13013002]⟩,⟨2,0xee76d9c30b921a9dc,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215013102]⟩,⟨2,0x253e9a989f29b6292,0x1001020111100,[.raw 2 0x1f7f55f 8 0x133020130022404]⟩,⟨2,0x3f09e0fad17cf1e7e,0x1000210101100,[.raw 2 0x1ff775f 26 0x13102012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x1bc11fbb82ea9507c,0x1001010110002,[.raw 2 0x1f775ff 10 0x1320222040134020204]⟩,⟨2,0x3316606601a06b4ac,0x1010010000112,[.raw 2 0x1df7fd7 29 0x12c022d3432313230022b5a23021e141d021c021a1218021214113719]⟩,⟨2,0x356e0aad5afd86020,0x1001010112100,[.raw 2 0x1f775df 6 0x13302013402]⟩,⟨2,0x3e1c440aad1df38b8,0x1000100111102,[.raw 2 0x1fdf55f 29 0x14342831052e142c032b0a220221062006160814061310113c19013002]⟩,⟨2,0x49f128e6887757f90,0x1001021010001,[.raw 2 0x1f7ddfd 8 0x132020127020b04]⟩,⟨2,0x1d548d10863e7d54a,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x128d4438ea7c48f700,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x3db6ee6ec2a4cd51a,0x1001010110102,[.raw 2 0x1f775df 11 0x1933012b012a1907013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t689.length) := [(0x2df3edcba830db523c,1,16),(0x266f2fe75c25c8be2c,1,17),(0x7b2a8171e7e096943c,1,18),(0x21df9bd634f2072d4,1,20),(0x20e5964f730514e998,1,22),(0x147f9103ece0f398a,1,40),(0x3ac27ee6871d5db914,2,29),(0x25817adc422c9a3794,9,25),(0x13b4772a343eab1464,9,30),(0xdb20e0d1f2d0333b10,9,47),(0x51473f714b96878b58,11,11),(0x2aece77d5d32253d14,11,13),(0x52fce7e6fb74a0eb8,11,16),(0x7328465762981f7a0,11,17),(0x40b43f83e4ffb8488,13,17),(0x349c650612872df444,13,35),(0x20767d44b1c67fa,13,43),(0x1d1da7601f1d8c7b1a,13,44),(0x8ca8d83204579ba0,13,51),(0x2ab93b74837fb20566,13,52),(0x4513ef0156623aaec4,14,35),(0x104c6b8da9f88c89f6,14,48),(0xdb64dfca80655a46c,14,52),(0x526fd33b3e2f94de8,15,44),(0x1146204807e409f06e,15,49),(0x224901b7767c50d4,15,52),(0x61b8b7f0c2fa078ac,16,17),(0x33bc41fd055fb2729c,16,35),(0x31e46244f2e5113ba,16,43),(0x19645afe5b02cc9b0e,16,49),(0x3ed8660da9d60dc04,17,17),(0x2b5476fc3d5d738240,17,45),(0x26841b4c46aa51ea5c,20,39),(0x125aa5fd4aaaf3cba4,20,49),(0xb431ac67ad200a68c,22,35),(0x14c95452cc656be070,25,45),(0x9116d865b92fa9140,25,51),(0x11e2672d19ed639950,26,35),(0x104d9252307a79fb2a,26,45),(0xe4b98da04b4527292,26,52),(0x272f07f5cccd82d28,27,29),(0x10a39c6f9ede61b312,27,45),(0x15865b919b335c754,29,30),(0x35481cb959814e1b4,29,32),(0x124435c954065ed918,29,39),(0x1ef72a24d463254508,30,34),(0x1644138ac42f86eafc,30,35),(0xee398f436f8684526,30,44),(0x57ff1b48b3bedd0fe,30,46),(0x1e2f93dbac844869ce,30,52),(0x8aeace79adc8374fe,31,44),(0x13bc5baacee9dff668,31,52),(0x28ff2207d9c1e7314,32,32),(0x13dda27131c506edec,32,44),(0x986995beb6c361b36,32,49),(0x18f1e2eb9719bf9698,33,35),(0x7b6db6559adbdc81e,33,44),(0xa9ca22af8974291be,34,43),(0x18bc9251fa23b52832,34,47),(0x2c88fc6a3b07f653ca,34,49),(0x59ebc1a53e77cb626,35,38),(0x3ae83bcf076374796,35,40),(0x4239ed80a1329502a,35,42),(0x71dd482597a25c6b,38,44),(0xb6d4af2215fea88d3,38,49),(0x163384957e23df6f1,38,52),(0x1ae9f34849d3224897,39,46),(0x3391703833718f01,40,43),(0x34a5d4b10d821293b,40,52),(0x2ca243b8f833da4e,43,43),(0xbca845fc59255fb33,43,45),(0x51be13504576a18e23,44,44),(0x1f96a4ff38896c4e8d,44,51),(0x45914cf80ef0a69288,46,48),(0x7d0e58729c44ddfb8,46,51),(0x94fe41eda7e3e5247,47,51),(0x12f47246d24451808e,48,48),(0xe47da88a3079d126a,50,50),(0x19b6104ff17f63bde8,50,51)]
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
theorem conclusion : AffineWireTree.Solves t689 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N689

namespace W113Vega13.C08.N690
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t690
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t690.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2d76330be7ccc88a3108,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913013102]⟩,⟨2,0xad09c4cd5bf11f24d42e,0x111021000011,[.raw 2 0x357dff5 23 0x130021e31192f012b02210a2002190c180a10020f3c13]⟩,⟨2,0xbf48c1b6832b11ec5df2,0x1000120111100,[.raw 2 0x1fdf55f 23 0x1e31192f012b02210a2002190c180a10020f3c13013002]⟩,⟨2,0x5831cee1b239e6fd2e3a,0x110201010011,[.raw 2 0x35fddf5 26 0x1963301962f062b01290a213c203c1d3c1002c5110131020904]⟩,⟨2,0x502d00a992469e426cee,0x110201010001,[.raw 2 0x35fddfd 15 0x1933012b0126190701310209020106]⟩,⟨2,0x19cdbb1216f795072f8,0x110101001012,[.raw 2 0x35ddf77 23 0x1330203040d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,0x1b3cd39f928355705cde,0x1001210101110,[.raw 2 0x1f77757 15 0x13102090201061933012b01261907]⟩,⟨2,0x8df29ec99e73dd4b4c8,0x1001210111100,[.raw 2 0x1f7755f 26 0x12a02290128022614210a1f1e1a66180a140a11029815013302]⟩,⟨2,0x707af48990d4d789bf6,0x1001010111102,[.raw 2 0x1f7755f 31 0x3a93103a930242b012a012813260a1f01c81a01b41601b411079d15013302]⟩,⟨2,0x14ebda361771d50665a2,0x1010010001112,[.raw 2 0x1df7f57 25 0x12c02030428331930052e012b1e230a22021e10180a111913]⟩,⟨2,0x1b6873c79b54e9ee1220,0x1001021010001,[.raw 2 0x1f7ddfd 8 0x132020127020b04]⟩,⟨2,0x6bccc30b4c4ee60b026,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x714b978972ce2250d4bc,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x3b517625a08e896d84be,0x1001010110102,[.raw 2 0x1f775df 23 0xd2b072a012602ac230a1a78183c0e02c50f0133020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t690.length) := [(0x23195c6922e5b5d1101a8,1,16),(0x9dbc19a102c87d8e98e4,1,17),(0x2c370122faab7bb4cbb44,1,18),(0xc73bab822bb4c55915ec,1,19),(0x37fa64aa4eaecdf5f2cb8,3,13),(0x95d6d22109ff344a0004,3,14),(0xa4134b24b2f6ceab7f1c,3,18),(0x187f7c2fb693a519b574c,3,31),(0x4307b2d8850e04665630,3,33),(0x3ac8b53ebcc3e3168478,3,40),(0xf1a6a7fc9795bc2a16fc,11,18),(0xbbef1249ba2d43aaeeac,13,17),(0x17ed8c1be5219bce808f4,13,35),(0xf8100a1d5546b45c28,13,43),(0x12b024dea0519e59f3278,14,35),(0x71aa3620a53df57a1ae8,14,44),(0x17c53c7a2d90037481cae,14,48),(0x6fe9b70ac6f61a0eabd0,14,50),(0x193731cba497a3ac28f8,15,43),(0x3adda811aaabcfed158c,15,44),(0xb7b9c742f2ae60d0580e,15,49),(0x238e3178c5ac4f05d0d0,16,16),(0x149f679dd595221b1a20,16,17),(0x39aead356fe347d2cfc,16,33),(0xa593898ca9413143e5e8,16,35),(0x9709f6b1669438b3d4a,16,43),(0x13de825fdb1c92e085a5e,16,44),(0x340f2507974a803eb33c,17,17),(0x2f891b9a165d13277f28,17,25),(0xa5d824f47ac9ebff24,17,30),(0x888a87665cf87825df68,17,32),(0x5d29074223d560075a20,17,35),(0x49eaabfe0df0b44e06d8,20,39),(0xc1c830cfa5eb715224e2,20,49),(0x501fd1b67191b13781cc,22,30),(0xa2d971392e35b9b59d04,22,32),(0xf196191fea10d8945540,22,44),(0xd133ab9c1c41773d3ad4,22,47),(0x7207106b965c8342262c,22,50),(0xe6669f42367e4717bc88,24,24),(0x4171d02f470b01f9f0f0,24,32),(0x11bfd73a3a88140c80,24,43),(0x12257e31ca2b3bd522dec,24,45),(0x91181ee63d225c2655c4,25,29),(0xe191e37e1e6b60869ba0,26,35),(0xe8a41c10fcb3e270b03c,26,45),(0x85b7433bcf368784348,27,29),(0x766910886908bc8086b6,27,45),(0x902b18e6363c3e8a8a5c,27,51),(0x329ede154de726871f7a,28,51),(0x2ad90fb8bec06e71d4dc,29,30),(0x1baf8b4460eb2bece050c,29,49),(0xd2afea75f51f031c0f48,29,51),(0xc8771c253d17ae931fa0,30,34),(0x15743fc6a5dc5e13fe32,30,44),(0x152078d99b0d57d8d176c,31,35),(0x1d964cdc8e52c8aa3d3c,31,44),(0x32479d213e650d819f00,31,51),(0xea0eb584f7c1d021bc0,32,32),(0x70fcdf4e0b16d98e1124,32,49),(0x184f8b9f93057c02253ba,33,51),(0x324276320a3d0f6a3a4c,34,43),(0xf70f5345dd484516df4,35,38),(0x4fa826124dee91d07656,35,40),(0x45c161a0a0178eebe7f0,35,42),(0x55d3fb6935d650f0dc88,38,49),(0x6084b65b96c11d5558e5,38,51),(0x645db107fc4345eff4,40,43),(0x80f65876332d05aefdc,40,48),(0x13a6184262abe2b188d9,40,51),(0xd61149675828cf7e0c,42,44),(0x1cf4d653a09a2a970f2,43,43),(0xae4737449831fbdcf96,43,44),(0x3c37da343d613a5f5a59,43,45),(0xd45dcedb80d5a0ec274,43,50),(0x387ad5ca3fe3aee012bf,43,51),(0xcc98ea6d15ce21f42357,46,47),(0x194b773372fc5c4394cf,46,48)]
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
theorem conclusion : AffineWireTree.Solves t690 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N690

namespace W113Vega13.C08.N691
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t691
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t691.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2592d07ab19ad8,0x111021000011,[.raw 2 0x357dff5 23 0x130021e31192f012b02210a2002190c180a10020f3c13]⟩,⟨2,0x11ea34b50376a32,0x1000120111100,[.raw 2 0x1fdf55f 23 0x1e31192f012b02210a2002190c180a10020f3c13013002]⟩,⟨2,0x6f3bd3099b848,0x1021011000011,[.raw 2 0x1f75ff5 15 0x130012d012c061932012b01261907]⟩,⟨2,0x1a0e3336889de8,0x1010010001112,[.raw 2 0x1df7f57 29 0x12c020304053228311e30052e012b14230a2202200e1d02190a111917]⟩,⟨2,0x1d03232fc7f7f0,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,0x61a5a0ca82e80e,0x1000100111102,[.raw 2 0x1fdf55f 30 0x23326431232e322c062b1421062006161414061314121411019619013002]⟩,⟨2,0x4a45861de06446,0x1001021010011,[.raw 2 0x1f7ddf5 15 0x12f02193219311930012b0126190b]⟩,⟨2,0x39ec318a57a13e,0x1001011020011,[.raw 2 0x1f75ff5 11 0x12f021932012b01261907]⟩,⟨2,0x3aa561e6cf42ac,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0xa9de8b46cec020,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x554900df800b00,0x1020010000111,[.raw 2 0x1ff7fd5 15 0x12c0219321930192d012b0126190b]⟩,⟨2,0x31fd3071f02ff0,0x111021010011,[.raw 2 0x357ddf5 25 0x14323230142f012b0a20021e021d021a0a180c0d3715013102]⟩,⟨2,0x42e4fd913be44c,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t691.length) := [(0x1e26cab13cd99e8,1,20),(0x12b9e9af56ec278,3,13),(0x137d961eb4acedc,3,16),(0x19aec9460b81c44,3,22),(0x19aec9460b81c44,3,31),(0x3e754cf02ab75a,3,40),(0xf09753989cb52,3,41),(0x6a429d0deebf13a,3,44),(0x17ec4711e2a9008,9,39),(0x110488ef30190588,11,11),(0xf4fa08840fc68,11,43),(0x1aad2695ea975a4,13,35),(0x1749eb408289be8,13,44),(0x1b18bd613a167e2,13,47),(0x1a7eb89316ce4,15,43),(0xa2eb731b1a17ac,15,49),(0x11b4b197fde9a9a,15,50),(0x1e619056c8d8084,16,35),(0x30194f819fc3c8,16,43),(0x36188e568a2694,16,44),(0x1224034bfe041f4,16,50),(0x3a2025c8ae3b258,17,45),(0x12e042db898c15a,17,47),(0x46a9bcfae3ba,17,49),(0x2ccd3045a9b19d6,17,50),(0x310a9a16525e388,18,35),(0x72622f758f9e8,18,43),(0x288f65b0fa7851e,18,47),(0x29da03abdf1da0,19,47),(0x19f26e2899352,20,47),(0x147b1f48f7c0230,20,49),(0x267d451b24d891e,23,50),(0x12a86b8134f308,24,43),(0xd5a96a1f8d657c,24,44),(0x1aee5e4fc12a88c,24,45),(0x25f9a3c53f31304,24,49),(0x5e223283b2e450,25,45),(0x9fff2ebfc26b44,26,45),(0xf7c2f407d70896,26,47),(0x12f0a73408e678,26,49),(0x39a3adc807b86a,26,50),(0x10eef43cc4c14a4,27,45),(0x1aeb62590756540,29,39),(0x214c571311f300,29,43),(0x3a6069393c522,30,43),(0xbedd71fe6e5f16,30,44),(0x29b72c3f510ca38,30,45),(0x84b9fb806176cc,31,48),(0xf0264eda12de6,32,43),(0x6359a85a5abcce,32,44),(0x146164f215f604,32,48),(0x7b7ad3440ecf0,32,50),(0x36e864a154596e,33,47),(0xe7b82f4b9d7cac,33,49),(0x16fb00656e94ed6,33,50),(0x4c77cbf29158c,35,40),(0x7f7208bd1c8e6d8,35,44),(0x33158af026baa9c,35,48),(0x20b5e274997609,38,49),(0x28a31f8ca378314,39,39),(0x14b4d18e60130fe,39,45),(0x27ca7adbef7b3e4,39,46),(0x19a2b1d72632729,39,48),(0x20cc7c235b642,40,43),(0xed5dbcf1232e,41,43),(0x2661066628affc,41,49),(0x242a009d408fda,42,50),(0x34e53d427580a,43,43),(0xb498bbb47368ac,43,45),(0x2eff5c09cd506c,43,49),(0x2eab0d0341e3852,44,44),(0x1bab722c3b2da0f,45,47),(0x3f84e31015ada53,46,48),(0x2650418b0f45b44,48,48)]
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
theorem conclusion : AffineWireTree.Solves t691 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N691

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve691 : AffineWireTree.Solves t691 goal := N691.conclusion
theorem solve690 : AffineWireTree.Solves t690 goal := N690.conclusion
theorem solve689 : AffineWireTree.Solves t689 goal := N689.conclusion
theorem solve688 : AffineWireTree.Solves t688 goal := N688.conclusion
theorem solve687 : AffineWireTree.Solves t687 goal := N687.conclusion
theorem solve686 : AffineWireTree.Solves t686 goal := AffineWireTree.combine t686 l686 goal solve687 solve688
theorem solve685 : AffineWireTree.Solves t685 goal := AffineWireTree.combine t685 l685 goal solve686 solve689
theorem solve684 : AffineWireTree.Solves t684 goal := AffineWireTree.combine t684 l684 goal solve685 solve690
theorem solve683 : AffineWireTree.Solves t683 goal := AffineWireTree.combine t683 l683 goal solve684 solve691
theorem solve682 : AffineWireTree.Solves t682 goal := N682.conclusion
theorem solve681 : AffineWireTree.Solves t681 goal := N681.conclusion
theorem solve680 : AffineWireTree.Solves t680 goal := N680.conclusion
theorem solve679 : AffineWireTree.Solves t679 goal := N679.conclusion
theorem solve678 : AffineWireTree.Solves t678 goal := N678.conclusion
theorem solve677 : AffineWireTree.Solves t677 goal := AffineWireTree.combine t677 l677 goal solve678 solve679
theorem solve676 : AffineWireTree.Solves t676 goal := N676.conclusion
theorem solve675 : AffineWireTree.Solves t675 goal := AffineWireTree.combine t675 l675 goal solve676 solve677
theorem solve674 : AffineWireTree.Solves t674 goal := AffineWireTree.combine t674 l674 goal solve675 solve680
theorem solve673 : AffineWireTree.Solves t673 goal := N673.conclusion
theorem solve672 : AffineWireTree.Solves t672 goal := AffineWireTree.combine t672 l672 goal solve673 solve674
theorem solve671 : AffineWireTree.Solves t671 goal := AffineWireTree.combine t671 l671 goal solve672 solve681
theorem solve670 : AffineWireTree.Solves t670 goal := N670.conclusion
theorem solve669 : AffineWireTree.Solves t669 goal := N669.conclusion
theorem solve668 : AffineWireTree.Solves t668 goal := N668.conclusion
theorem solve667 : AffineWireTree.Solves t667 goal := N667.conclusion
theorem solve666 : AffineWireTree.Solves t666 goal := N666.conclusion
theorem solve665 : AffineWireTree.Solves t665 goal := N665.conclusion
theorem solve664 : AffineWireTree.Solves t664 goal := AffineWireTree.combine t664 l664 goal solve665 solve666
theorem solve663 : AffineWireTree.Solves t663 goal := N663.conclusion
theorem solve662 : AffineWireTree.Solves t662 goal := AffineWireTree.combine t662 l662 goal solve663 solve664
theorem solve661 : AffineWireTree.Solves t661 goal := AffineWireTree.combine t661 l661 goal solve662 solve667
theorem solve660 : AffineWireTree.Solves t660 goal := AffineWireTree.combine t660 l660 goal solve661 solve668
theorem solve659 : AffineWireTree.Solves t659 goal := AffineWireTree.combine t659 l659 goal solve660 solve669
theorem solve658 : AffineWireTree.Solves t658 goal := N658.conclusion
theorem solve657 : AffineWireTree.Solves t657 goal := AffineWireTree.combine t657 l657 goal solve658 solve659
theorem solve656 : AffineWireTree.Solves t656 goal := AffineWireTree.combine t656 l656 goal solve657 solve670
theorem solve655 : AffineWireTree.Solves t655 goal := AffineWireTree.combine t655 l655 goal solve656 solve671
theorem solve654 : AffineWireTree.Solves t654 goal := N654.conclusion
theorem solve653 : AffineWireTree.Solves t653 goal := N653.conclusion
theorem solve652 : AffineWireTree.Solves t652 goal := N652.conclusion
theorem solve651 : AffineWireTree.Solves t651 goal := AffineWireTree.combine t651 l651 goal solve652 solve653
theorem solve650 : AffineWireTree.Solves t650 goal := AffineWireTree.combine t650 l650 goal solve651 solve654
theorem solve649 : AffineWireTree.Solves t649 goal := N649.conclusion
theorem solve648 : AffineWireTree.Solves t648 goal := AffineWireTree.combine t648 l648 goal solve649 solve650
theorem solve647 : AffineWireTree.Solves t647 goal := AffineWireTree.combine t647 l647 goal solve648 solve655
theorem solve646 : AffineWireTree.Solves t646 goal := AffineWireTree.combine t646 l646 goal solve647 solve682
theorem solve645 : AffineWireTree.Solves t645 goal := AffineWireTree.combine t645 l645 goal solve646 solve683
end W113Vega13.C08

namespace W113Vega13.PhysicalCase
open scoped BigOperators
open AffineClosure QuadraticCertificate CanonicalCaseTable C08 FlatVega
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro w cut hpos hneg h1 h2 low0 low3 low4 hn hmass hp h10 h30 h43 hP hD hI
  have hQ' : 4 < 25 * (∑ x, ∑ y, if Adj x y then w x * w y else 0) := by
    rw [quadratic_eq_classical]
    exact hD
  have hw : Admissible w := ⟨hn, hmass, hp, h10, h30, h43, hP, hQ', hI⟩
  have fixed : chosen w = OuterForms.bits 8 := by
    funext j
    fin_cases j
    · change decide (11 / 50 ≤ pairMass w 0) = false
      rw [pair0]
      exact decide_eq_false (not_le.mpr low0)
    · change decide (11 / 50 ≤ pairMass w 1) = true
      rw [pair1]
      exact decide_eq_true h1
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
    have v0 : Valid t0 x := CanonicalCaseTable.valid 8 true w hw hc
    have e0 : evalLinear l0 x = signedMass w 5255 := eval_mask w 5255 l0 (by decide +kernel)
    have v1 : Valid t1 x := by
      refine push_valid 38 t0 ⟨l0, false⟩ x v0 ?_
      change 0 ≤ evalLinear l0 x
      rw [e0]
      exact hpos 5255 (by decide)
    have e1 : evalLinear l1 x = signedMass w 3207 := eval_mask w 3207 l1 (by decide +kernel)
    have v565 : Valid t565 x := by
      refine push_valid 38 t1 ⟨negLinear l1, true⟩ x v1 ?_
      change 0 < evalLinear (negLinear l1) x
      rw [evalLinear_neg, e1]
      exact neg_pos.mpr (hneg 3207 (by decide))
    have e565 : evalLinear l565 x = signedMass w 3470 := eval_mask w 3470 l565 (by decide +kernel)
    have v643 : Valid t643 x := by
      refine push_valid 38 t565 ⟨negLinear l565, true⟩ x v565 ?_
      change 0 < evalLinear (negLinear l565) x
      rw [evalLinear_neg, e565]
      exact neg_pos.mpr (hneg 3470 (by decide))
    have e643 : evalLinear l643 x = signedMass w 4819 := eval_mask w 4819 l643 (by decide +kernel)
    have v644 : Valid t644 x := by
      refine push_valid 38 t643 ⟨l643, false⟩ x v643 ?_
      change 0 ≤ evalLinear l643 x
      rw [e643]
      exact hpos 4819 (by decide)
    have e644 : evalLinear l644 x = signedMass w 3779 := eval_mask w 3779 l644 (by decide +kernel)
    have v645 : Valid t645 x := by
      refine push_valid 38 t644 ⟨l644, false⟩ x v644 ?_
      change 0 ≤ evalLinear l644 x
      rw [e644]
      exact hpos 3779 (by decide)
    exact solve645 x (fun j => hw.nonneg _) (weights_mass w hw) v645
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H1 := W113Vega13.PhysicalCase.solution
