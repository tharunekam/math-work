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
def t692 := AffineClosure.negative t644 l644
def l692 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t693 := AffineClosure.positive t692 l692
def l693 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t694 := AffineClosure.positive t693 l693
def l694 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,-1,-1,-1,1]
def t695 := AffineClosure.positive t694 l694
def l695 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,-1,1,-1,-1]
def t696 := AffineClosure.positive t695 l695
def t697 := AffineClosure.negative t695 l695
def t698 := AffineClosure.negative t694 l694
def l698 : Linear 13 := ![1,-1,-1,-1,-1,-1,1,1,-1,1,1,1,1]
def t699 := AffineClosure.positive t698 l698
def t700 := AffineClosure.negative t698 l698
def l700 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t701 := AffineClosure.positive t700 l700
def t702 := AffineClosure.negative t700 l700
def t703 := AffineClosure.negative t693 l693
def l703 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t704 := AffineClosure.positive t703 l703
def l704 : Linear 13 := ![1,-1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t705 := AffineClosure.positive t704 l704
def l705 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,1,1,1,-1]
def t706 := AffineClosure.positive t705 l705
def t707 := AffineClosure.negative t705 l705
def l707 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,1,-1]
def t708 := AffineClosure.positive t707 l707
def t709 := AffineClosure.negative t707 l707
def l709 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t710 := AffineClosure.positive t709 l709
def t711 := AffineClosure.negative t709 l709
def t712 := AffineClosure.negative t704 l704
def l712 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,1,-1]
def t713 := AffineClosure.positive t712 l712
def l713 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t714 := AffineClosure.positive t713 l713
def t715 := AffineClosure.negative t713 l713
def t716 := AffineClosure.negative t712 l712
def l716 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t717 := AffineClosure.positive t716 l716
def l717 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t718 := AffineClosure.positive t717 l717
def t719 := AffineClosure.negative t717 l717
def l719 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,1,-1]
def t720 := AffineClosure.positive t719 l719
def t721 := AffineClosure.negative t719 l719
def l721 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t722 := AffineClosure.positive t721 l721
def t723 := AffineClosure.negative t721 l721
def t724 := AffineClosure.negative t716 l716
def t725 := AffineClosure.negative t703 l703
def l725 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t726 := AffineClosure.positive t725 l725
def l726 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t727 := AffineClosure.positive t726 l726
def t728 := AffineClosure.negative t726 l726
def t729 := AffineClosure.negative t725 l725
end W113Vega13.C08

namespace W113Vega13.C08.N696
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t696
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t696.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x90c2b47,0x1101001010021,[.raw 2 0x177ddfd 8 0x131020b04012702]⟩,⟨2,0x8556cc7,0x1001001010021,[.raw 2 0x1f7ddfd 8 0x131020127020b04]⟩,⟨2,0x47f3047,0x1001001020011,[.raw 2 0x1f7dff5 13 0x13102012b19270126320b1909]⟩,⟨2,0x152e96b,0x1101001020011,[.raw 2 0x177dff5 13 0x131020b04012b192701261907]⟩,⟨2,0x34f007e,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x12e020127020b04]⟩,⟨2,0x63e13a4,0x1000100121100,[.raw 2 0x1fdf75f 10 0x130020134020b020906]⟩,⟨2,0x5b9006c,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x6283684,0x110011020011,[.raw 2 0x35f5ff5 10 0x134020b040130020904]⟩,⟨2,0x402ad78,0x111011020011,[.raw 2 0x3575ff5 10 0x134020b020906013002]⟩,⟨2,0x1491783,0x2101101111000,[.raw 2 0x375d57f 8 0x12d020b04012c02]⟩,⟨2,0x7aa4e90,0x1001000111002,[.raw 2 0x1f7f57f 27 0x13202192f0c2b022a04a6240a210a1f781e781b0a0f6e0e04f115]⟩,⟨2,0x202b9a3,0x1000000111002,[.raw 2 0x1fff57f 22 0x13302012902260a210a1f421b0a1a0a160a1301a511]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t696.length) := [(0x6f422,0,0),(0xde27a,0,1),(0xde09c,0,2),(0xde2a4,0,3),(0xde631,0,4),(0xde2bb,0,5),(0xde3a8,0,6),(0xde28d,0,7),(0xde16b,0,8),(0xde234,0,9),(0xde210,0,10),(0xde222,0,11),(0xde1e0,0,12),(0x6eec9,1,1),(0xde7b4,1,2),(0xde25a,1,3),(0xde55f,1,4),(0xde2fd,1,5),(0xde660,1,6),(0xde0cd,1,7),(0xde1bf,1,8),(0xde347,1,9),(0xde214,1,10),(0xde351,1,11),(0xde1be,1,12),(0xbbfbd9e,1,27),(0x10c6f0c90,1,51),(0x6ed5b,2,2),(0xde40b,2,3),(0xddea1,2,4),(0xde3da,2,5),(0xde142,2,6),(0xdebcb,2,7),(0xde0d8,2,8),(0xde3f8,2,9),(0xdeac6,2,10),(0xde3f5,2,11),(0xde62a,2,12),(0x62a13f6d,2,50),(0x6f0a2,3,3),(0xde340,3,4),(0xde42d,3,5),(0xde2c4,3,6),(0x4629216c,3,7),(0xde32a,3,8),(0xde332,3,9),(0xde322,3,10),(0xde343,3,11),(0xde2d8,3,12),(0x1215d165,3,14),(0x7baf917,3,27),(0x177e05a2,3,37),(0xc682ef,3,40),(0x20ba7b43,3,47),(0x75d906ba,3,51),(0x6f0f8,4,4),(0xde3de,4,5),(0xde21d,4,6),(0xde46a,4,7),(0xde286,4,8),(0xde317,4,9),(0xde441,4,10),(0xde300,4,11),(0xde3bc,4,12),(0x6f0a1,5,5),(0xde161,5,6),(0xde319,5,7),(0xde623,5,8),(0xde34a,5,9),(0xde20f,5,10),(0xde346,5,11),(0xde4b8,5,12),(0x6edda,6,6),(0xde411,6,7),(0xde869,6,8),(0xde355,6,9),(0xde29c,6,10),(0xde362,6,11),(0xde76c,6,12),(0x6eea2,7,7),(0xde5a1,7,8),(0xde347,7,9),(0xdde4b,7,10),(0xde344,7,11),(0xde207,7,12),(0x18d10da9,7,44),(0x6ee73,8,8),(0xde35a,8,9),(0xde7e9,8,10),(0xde36e,8,11),(0xde05b,8,12),(0x6f1ac,9,9),(0xde359,9,10),(0xde33d,9,11),(0xde33e,9,12),(0x4b4edbc5,9,14),(0x26f69dde,9,16),(0x43c60b1d,9,30),(0x54b1e4de,9,37),(0xde97fbca,9,45),(0x5c8cceab,9,46),(0x84c9e2d3,9,47),(0x1617ccb,9,48),(0xb3c38fbf,9,51),(0x6eedb,10,10),(0xde356,10,11),(0xde34c,10,12),(0x6f1b1,11,11),(0xde32b,11,12),(0x4d64b240,11,14),(0x1d188b4b,11,18),(0xc08645f,11,19),(0x197213b,11,21),(0xc1acec1,11,29),(0x200f91a8,11,33),(0x331f6f8,11,43),(0x1b7874c1,11,46),(0x1a994b7e,11,49),(0x6f032,12,12),(0x5edcb68,14,29),(0x2b1a53a6,14,39),(0x5c529f,14,43),(0x1ed78545,14,44),(0x17df9b3d,14,52),(0x31215b4,17,49),(0x119a621b,24,27),(0x580c8f,24,35),(0xa1d4d71,24,49),(0xdf4e15b,24,50),(0x7868b2a,24,51),(0x5481819,25,49),(0xf3b3273,26,49),(0x120928dc,27,29),(0xc8c41d4,27,35),(0x2973e472,27,39),(0xc0da90a,27,49),(0x69f5d12,27,52),(0xb5ebbc5,29,31),(0x19aa1dd6,29,35),(0x9ab6d2,29,38),(0x302d7e,29,43),(0x39d078c,29,47),(0x2842816b,29,49),(0x5595863,29,52),(0x3f23547,31,52),(0x6e2e5b5,32,50),(0x937d0e7,32,51),(0xb64e6d,35,38),(0x39d3660,35,40),(0x417fca11,35,49),(0x1696092,37,43),(0x201cdf,38,43),(0x1ad2e55,39,40),(0x3859291b,39,51),(0x4b1a89,40,43),(0x57062eb,43,49),(0x1b816c4,43,51),(0x29e1f200,44,50),(0x1b20c5f9,48,50),(0x82f6740,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(32719,![3,15,16,0,-1,-12,-28,-14,40,0,-27,0,13]),(0x252de59,![0,1,-4,0,0,-1,-2,4,0,0,2,0,2]),(0x917e7,![3,9,-40,0,-3,-14,-24,36,3,0,21,0,22]),(10503,![3,-14,6,-40,-3,11,-11,5,-10,0,3,0,2]),(0x1d4971a,![0,4,-3,0,-2,1,-2,1,0,0,1,0,1]),(0xa9162,![0,40,-29,-1,-16,14,-22,14,-3,0,15,0,7]),(0xd45ee,![18,-14,7,-9,-2,-10,-40,-11,8,0,0,0,24]),(0x14714b,![10,25,-40,1,-21,12,1,22,-20,0,31,0,-9]),(0x8aeb5,![13,-11,17,-38,-8,-17,-40,26,-14,0,13,0,34])]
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
theorem conclusion : AffineWireTree.Solves t696 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N696

namespace W113Vega13.C08.N697
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t697
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t697.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x8658a,0x1101001010021,[.raw 2 0x177ddfd 8 0x131020b04012702]⟩,⟨2,88713,0x1001001010021,[.raw 2 0x1f7ddfd 8 0x131020127020b04]⟩,⟨2,91539,0x2001001010011,[.raw 2 0x3f7ddf5 24 0x13102323419334b2c02283227032632240a1e01960b7d13]⟩,⟨2,54547,0x10110121100,[.raw 2 0x3dd775f 13 0x12b1927012619070131020b04]⟩,⟨2,30783,0x110110121100,[.raw 2 0x35d775f 13 0x12b19270126320b1909013102]⟩,⟨2,14121,0x2001101111000,[.raw 2 0x3f5d57f 8 0x12d02012c020b04]⟩,⟨2,0x249d1,0x1000010111002,[.raw 2 0x1ff757f 25 0x1330207040a3405330a31052c0420021e041d081b02161413]⟩,⟨2,20046,0x111101000112,[.raw 2 0x355dfd7 25 0xa3405330a31052c0420021e041d081b021614130133020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t697.length) := [(3051,0,0),(5545,0,1),(5377,0,2),(5360,0,3),(5636,0,4),(6129,0,5),(5489,0,6),(4949,0,7),(5654,0,8),(5269,0,9),(4877,0,10),(6676,0,11),(5470,0,12),(3276,1,1),(5208,1,2),(6305,1,3),(4869,1,4),(6234,1,5),(5846,1,6),(6900,1,7),(5751,1,8),(6273,1,9),(5454,1,10),(4323,1,11),(5345,1,12),(0x35d94b,1,51),(3159,2,2),(5344,2,3),(6068,2,4),(4843,2,5),(5710,2,6),(5246,2,7),(5717,2,8),(5463,2,9),(6214,2,10),(5999,2,11),(5998,2,12),(0x21e39d,3,3),(5147,3,4),(5993,3,5),(5893,3,6),(7020,3,7),(5644,3,8),(6402,3,9),(6035,3,10),(3982,3,11),(5414,3,12),(89016,3,31),(0x11ee67,3,37),(23330,3,38),(10344,3,40),(0xc1801,3,44),(0x19b316,3,52),(3132,4,4),(5142,4,5),(5625,4,6),(4686,4,7),(5667,4,8),(5115,4,9),(5833,4,10),(6881,4,11),(5890,4,12),(3325,5,5),(5492,5,6),(6077,5,7),(5515,5,8),(5931,5,9),(4892,5,10),(5070,5,11),(5235,5,12),(2876,6,6),(6154,6,7),(5677,6,8),(0xd25cb7,6,9),(5960,6,10),(4961,6,11),(5637,6,12),(3962,7,7),(5897,7,8),(6879,7,9),(6258,7,10),(2865,7,11),(5302,7,12),(0xc8747,7,44),(2816,8,8),(5695,8,9),(5755,8,10),(5456,8,11),(5659,8,12),(3162,9,9),(6055,9,10),(4197,9,11),(5494,9,12),(0x7d7a1,9,30),(0x7e6e5,9,37),(0x1edab,9,38),(0x4b203a,9,44),(0x159ae3,9,45),(0x2c5bf6,9,47),(0x22beb9,9,49),(0x2703b8,9,51),(3428,10,10),(4739,10,11),(5951,10,12),(4373,11,11),(6029,11,12),(0xaa06c,11,27),(0x454cd,11,31),(61042,11,38),(0x4a156,11,43),(0x1780ab,11,51),(0x2efd2,11,52),(2946,12,12),(0x66c51,13,51),(0x1bb87,13,52),(0x1b2a5,14,24),(0x4bab5,14,29),(0x62fe2,14,39),(23402,14,43),(0x209e9,24,27),(0x2e5ea,24,29),(41258,24,32),(26293,24,37),(12281,24,38),(0xb65f7,24,44),(0x370f1,24,45),(0x3e5a8,24,46),(0x9e2fc,24,50),(0x50239,24,51),(0xd2390,24,52),(0x45ef6,27,29),(0x67d08,27,35),(0x1ce396,27,39),(43582,27,43),(5614,29,31),(25010,29,38),(47132,29,43),(0xae8f4,29,49),(51960,29,51),(0xc10ff,29,52),(0x4f364,31,35),(0x1aac3,31,39),(43256,31,43),(8700,32,43),(17303,32,49),(0xd17cc,34,51),(30693,35,38),(0x5642e,35,47),(0x24079,35,49),(0xd0248,35,51),(0xa713a,35,52),(44589,37,43),(5808,38,39),(11355,38,43),(70393,39,40),(0x13ba25,39,49),(0x31d55f,39,51),(0x163d92,39,52),(18362,40,44),(0x3de79,43,49),(0x3bde0,43,51),(30168,43,52),(0x186204,44,44),(0x18a848,44,52),(0x46056,49,49),(0x25411,50,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(316,![25,29,-22,6,-22,35,-7,10,-3,6,-40,-15,-20]),(999,![18,-7,-5,-21,11,-1,-8,-32,3,-20,-26,40,0]),(380,![9,-28,-7,-3,3,30,-10,18,-40,-3,17,13,0]),(0x1efbc,![1,-1,3,0,1,0,4,3,-2,0,-3,2,-3]),(160,![18,-11,-31,5,-2,40,-13,-1,-23,0,-12,8,-6]),(281,![6,-23,14,-20,14,-9,-8,-36,-7,-16,0,40,8])]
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
theorem conclusion : AffineWireTree.Solves t697 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N697

namespace W113Vega13.C08.N699
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t699
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t699.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2d9c9,0x1101001010021,[.raw 2 0x177ddfd 8 0x131020b04012702]⟩,⟨2,12174,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0x56c86,0x1001001010021,[.raw 2 0x1f7ddfd 8 0x131020127020b04]⟩,⟨2,78248,0x2001001010011,[.raw 2 0x3f7ddf5 19 0x131020a3405300a220220021f021804100f0f]⟩,⟨2,3941,0x2101001010011,[.raw 2 0x377ddf5 12 0x131020b0401340130012706]⟩,⟨2,52308,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x12e020127020b04]⟩,⟨2,38185,0x2111011000011,[.raw 2 0x3575ff5 8 0x134020104013002]⟩,⟨2,66747,0x1001000211001,[.raw 2 0x1f7fd7d 10 0x1320201330224022306]⟩,⟨2,0x2b95e,0x2000100111100,[.raw 2 0x3fdf55f 8 0x130020134020104]⟩,⟨2,7816,0x2100100111100,[.raw 2 0x37df55f 12 0x130020b0401340131012706]⟩,⟨2,19768,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t699.length) := [(9104,0,0),(18284,0,1),(18373,0,2),(18372,0,3),(18345,0,4),(18394,0,5),(18593,0,6),(18381,0,7),(18436,0,8),(18470,0,9),(18425,0,10),(18508,0,11),(18329,0,12),(9082,1,1),(18253,1,2),(18377,1,3),(18571,1,4),(18340,1,5),(18542,1,6),(18563,1,7),(18137,1,8),(18340,1,9),(18453,1,10),(18352,1,11),(18267,1,12),(0x247826,1,52),(9161,2,2),(18388,2,3),(18544,2,4),(18353,2,5),(18367,2,6),(18450,2,7),(18224,2,8),(18337,2,9),(18352,2,10),(18275,2,11),(18335,2,12),(0x6a936,2,29),(9166,3,3),(18374,3,4),(18348,3,5),(18315,3,6),(18409,3,7),(18340,3,8),(18364,3,9),(18373,3,10),(18324,3,11),(18369,3,12),(0xc4d0f,3,18),(0x1dc556,3,27),(0x2835a,3,30),(0x2c44fa,3,49),(9044,4,4),(18417,4,5),(18289,4,6),(18173,4,7),(18693,4,8),(18435,4,9),(18335,4,10),(18490,4,11),(18409,4,12),(9185,5,5),(18319,5,6),(18400,5,7),(18293,5,8),(18344,5,9),(18358,5,10),(18327,5,11),(18375,5,12),(9117,6,6),(18137,6,7),(18463,6,8),(18354,6,9),(18251,6,10),(18360,6,11),(18429,6,12),(0x276b1d,6,51),(9103,7,7),(18544,7,8),(18361,7,9),(18278,7,10),(18335,7,11),(18506,7,12),(0xb420e,7,32),(0x2e13d,7,48),(0x1ccf88,7,49),(9036,8,8),(18315,8,9),(18418,8,10),(18267,8,11),(18251,8,12),(9150,9,9),(18349,9,10),(18335,9,11),(18350,9,12),(0x104f88,9,44),(0x1cdb63,9,45),(0x19f90,9,46),(0x352381,9,49),(0x4c648b,9,52),(9163,10,10),(18335,10,11),(18415,10,12),(0x4abf1,10,50),(9158,11,11),(18346,11,12),(0x97ab4,11,16),(0x1f0b9,11,27),(0x1def5,11,31),(0x227cce,11,44),(0x13b9c8,11,52),(9183,12,12),(0x49b3a,15,50),(0x67e2b,16,34),(0xe3aa0,16,50),(20608,17,43),(57062,18,43),(0x68862,18,51),(0x3233e,19,51),(0xaf811,22,50),(0x20283,24,24),(0x4a030,24,27),(9309,24,29),(87511,24,31),(0xeb5b5,24,34),(60148,24,39),(0x4b936,24,44),(0x60ea9,24,48),(0x9eadf,24,49),(8408,25,35),(0xbbf19,25,50),(0x26c95,27,29),(0x1a965,27,32),(0x1ad86a,27,35),(0xcf6ee,27,39),(3919,27,43),(0x225e3,27,44),(6679,29,34),(0x9f0c9,29,35),(39505,29,39),(15513,29,43),(0xaa175,29,48),(0xa0243,29,49),(0x39dab,29,51),(0xc8dbb,30,35),(0x903e3,30,50),(0x1e881,31,34),(0x3febd,31,39),(0x31955,31,51),(0x9e44e,32,50),(0x1b0783,34,36),(34466,34,48),(0x117fbf,34,52),(0x2ee520,35,49),(0x14d06c,36,39),(0xc83e3,36,51),(29198,38,50),(0xa3162,39,49),(0x60105,39,50),(0x6c886,39,52),(33524,42,51),(2040,43,43),(6699,43,45),(0x243a4,43,49),(0x2a089,43,52),(0x11018f,44,44),(0x3d01a,47,49),(0x10b61a,48,50),(0xb2b71,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(63290,![1,0,3,0,0,3,3,-2,0,0,-4,0,-4]),(852,![16,40,16,0,-37,4,-36,-38,38,0,-17,0,20])]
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
theorem conclusion : AffineWireTree.Solves t699 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N699

namespace W113Vega13.C08.N701
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t701
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t701.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x179708ab2cafc504c78,0x1000100121100,[.raw 2 0x1fdf75f 8 0x130020135020704]⟩,⟨2,0x2f524f357226688cef4,0x1001001010021,[.raw 2 0x1f7ddfd 8 0x131020127020b04]⟩,⟨2,0x167d422aeecd3e86dd0,0x1101001010021,[.raw 2 0x177ddfd 8 0x131020b04012702]⟩,⟨2,0xf7077d4a7abfdbbafe,0x1000110121100,[.raw 2 0x1fd775f 8 0x130020704013502]⟩,⟨2,0x41c074c42a17387490,0x111011020011,[.raw 2 0x3575ff5 8 0x135020704013002]⟩,⟨2,0x1e073a912d3bcdbcd14,0x1001000111002,[.raw 2 0x1f7f57f 29 0x1320202ac33192f182b0e2a04a6240a2101821f781e0a0f6e0e079d15]⟩,⟨2,0x15fc405a1bcbd8f60a6,0x1001000211001,[.raw 2 0x1f7fd7d 10 0x1320201330224022306]⟩,⟨2,0x1f7907580eb2da612e,0x2001101111000,[.raw 2 0x3f5d57f 8 0x12d02012c020b04]⟩,⟨2,0x1002c0b69a2ebbe3c0c,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x23d75e7dd82fa4991a,0x10110121100,[.raw 2 0x3dd775f 13 0x12b1927012619070131020b04]⟩,⟨2,0x6da9b23462d29bce44,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t701.length) := [(0x4389695ed5859f15ab0,3,13),(0x2ab29d91e5d8871dbe4,3,25),(0x2c90a95509a57ce3bd4,3,30),(0xe128a0f5c8a8a375ac,3,38),(0xb3156f0141fb349ce0,7,25),(0xdac46eba2bce42594c,7,40),(0x9aea799f5d7f113bbfa,7,47),(0x2aaf29e0ea2bca590,11,15),(0x8808d7f660093a6d0a8,11,16),(0x192ee969857b871ef0,11,33),(0x2a42c3d2733ae70fc6,11,41),(0x36c8bbb82c793a0ec6,11,43),(0x328c50faa1cb7de9d78,11,48),(0x77fa8fe530fff6e056a,11,49),(0x2dff325825ea552f504,14,15),(0x1a132bcb6bc5b67da8,14,38),(0x2bbec00f5efc3c744e,14,43),(0x559a0780bc0291afe2,14,44),(0x278310666465679842a,14,52),(0x17a6631af375e4403ba,14,53),(0xde26410cd190110e4,15,44),(0x441f5bc6c44df8598e,15,50),(0x2a049b5bb2607c51a72,16,44),(0xa4b5227324738e51dae,16,50),(0x1963036cb4c5a98628,17,43),(0x4daca65f50aaf9f9b42,17,52),(0x4cfbb0dd8c8849eda46,19,50),(0x2ece17171de9c1235c,20,20),(0x1f5c9ca8e1162abcdd0,20,39),(0x6b724a6b22194bea154,21,50),(0x1328df0c2176d4ecf8e,22,44),(0x12bae2cd986df18,23,24),(0x838354740dc91639dc,24,24),(0x1321e302041d0a006f0,24,31),(0x1b53743542c2296e6e,24,38),(0x158116ca892698ab4e,24,42),(0xed43eb26817a5dbe7c,24,44),(0x53a8b053d0ca82a731e,24,46),(0x53b5f8356c6e856d4f6,24,48),(0x3dcb909a3285562e6e8,24,49),(0xb6ebbf0120b230ef18,25,51),(0x3a2e99afab6cb8f826e,26,49),(0x1e5e6792505480c0968,27,44),(0xda579cb4d8aa43d5a8,27,49),(0x630fb01bebc1963a48,29,29),(0xc9d19daa186976c234,29,31),(0x291fc3eaef9d71e7720,29,36),(0x18de2439a60aa17f2,29,42),(0x515f6009f3e72f85a0,29,43),(0x2075ee392ab5be5dc12,29,44),(0xb87de80031ef69e778,30,30),(0x13bf15ef50b9b323dc6,30,49),(0x155e31e23d19267040,30,51),(0x1c01074ae5046d168ee,31,52),(0x1d5edb057332261d4c,32,32),(0xd727fc19658972639e,33,50),(0x61879dbb5664abc974,34,44),(0x6abe89ecbe9d51ca5ba,35,37),(0x1a72428e4b3fe3b646,35,40),(0x6e4d3d5a1cd1aadc6fe,35,45),(0x3a8a4a12f8fc62d9bba,35,49),(0x962e849d03e41d02aa3,37,51),(0x143dbf2ff59593dff7a,37,52),(0xa77aed1fbe774e2ec85,37,53),(0x7c36d4752a31f4f88,38,43),(0x49388fee5f9aafd12,38,52),(0x54fc5ee716e981827,40,43),(0x916b041cbe670493d4,40,50),(0x40fb89697079ea0835,40,52),(0xb892d3e8c86b3d8d3,41,50),(0xfb6d307cd00ee3ce17,42,51),(0x757b6c15ccc898753,42,53),(0x2efe2a3a84447c303,43,48),(0xa234dc6b8bca1a8d01,43,49),(0x740c9ebba7f4a382f3,43,50),(0x538c74734a1d969c1f1,44,44),(0x14faede3b113e8147f1,44,53),(0x94f2449a943eb0d8a51,45,51),(0x7eff1de1760cec24b7f,45,53),(0x2bef2863654ebbcc4b4,48,50),(0x13029e6fef43b34e3216,49,53)]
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
theorem conclusion : AffineWireTree.Solves t701 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N701

namespace W113Vega13.C08.N702
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t702
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t702.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1700d7ef9379844bb2,0x1101001010021,[.raw 2 0x177ddfd 8 0x131020b04012702]⟩,⟨2,0xf10085183a99afe52,0x1001001010021,[.raw 2 0x1f7ddfd 8 0x131020127020b04]⟩,⟨2,0x712bb019ab0d2d72a,0x2001001010011,[.raw 2 0x3f7ddf5 10 0x131020135020b020a06]⟩,⟨2,0x54564375fb3f2be14,0x2000110101100,[.raw 2 0x3fd775f 19 0x13502053205310220021d0210020e020d0a0f]⟩,⟨2,0x11cf3e2e28bfbf3800,0x1000210101100,[.raw 2 0x1ff775f 26 0x13502012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x6b68fca11822b2122,0x1001000211001,[.raw 2 0x1f7fd7d 10 0x1320201330224022306]⟩,⟨2,0x158731d8283448b8e2,0x1001000111002,[.raw 2 0x1f7f57f 29 0x1320202ac33192f182b0e2a04a6240a2101821f781e0a0f6e0e079d15]⟩,⟨2,0xc8a974e164879fd12,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x10c5147660694d7d6,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x2ebb5a14c9d2e1d94,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t702.length) := [(0x2c292671a6a83e8ba4,3,14),(0x570f91cb4985ae7f6c,3,25),(0x2bf6d11b09da2f4944,3,26),(0xd0ac108cb9ece1634,3,31),(0xa816ccfef5923b91c,3,33),(0xa78e00e94aeedd730,3,38),(0x1754a11f3b141b541a,3,49),(0x754045b4e28c4b629c,9,32),(0x3c4021460ea66bf948,11,15),(0xa7b2cc9fc41d06e5c,11,16),(0x13eb376079e22b5b86,11,43),(0x19cd70c2018224e9b8,13,14),(0xf6a07f1fd8250c600,13,17),(0xd763a8883fb7e654c,13,35),(0x2265c889a006cf047e,13,53),(0xe6e69ddfdabbbb918,14,24),(0x3ede4d2568f1e9ea,14,38),(0xc4e49cd10fa589266,14,39),(0x134fbe230c4b564dc,14,43),(0x2dd8d17983207f2962,14,52),(0xaaa2ab0e88b14952,15,50),(0x91ddf2f1f292f3028,16,44),(0x340054501e21de6c88,16,53),(0x3103bc9f635236704,17,24),(0x189c939a21f4b124cc,17,35),(0x20ed2f7b773c32fbba,17,50),(0x31680f2e99a154f486,17,52),(0x18a0e957fe0da3bb4,18,24),(0x1be2fc17aaa12ce288,18,35),(0x86f373471c1eeab0e,20,44),(0x393bc870cc1c5349c2,20,50),(0x15d6f5b3e2f34b0de0,21,50),(0xf76776cdce21ab106,21,51),(0x13825a5c9ace8086c0,22,44),(0x1fd06e75ffa268ce3e,22,50),(0xc35e39f072092a4e6,23,51),(0x197d852d4ac6d4c4ca,24,46),(0x31d2a46a47893232d0,24,49),(0x58fcc0cbc5308681a2,24,53),(0x3f8363f28e8dbcb01c,25,35),(0x1b2b88392a864123f6,25,51),(0x19694eb9171ac5518c,27,29),(0xe68ceaa267ed4a82,27,43),(0xf6dd8efe6bf6e272e,27,44),(0x48fe6c77e435174fe,27,52),(0xaeccf713b34cc5b80,28,52),(0x62f3e029f48a28c,29,32),(0x28543f462857dcd508,29,44),(0x12123ee2760d4053e4,29,49),(0x3352be49d179c3a32e,29,52),(0x23b5fd40bbd42e19c,30,49),(0x425c877f2b55fd0e,31,43),(0x915492894d6567fe8,31,52),(0x6c7661c9e5d2f322,32,38),(0x5a164eca1baa2ce58,32,44),(0x3b8af87e4d1e1a88,32,51),(0x1e6c140c5a789666b2,33,50),(0x833ee73c7f76ab1252,34,44),(0x442561d5c54a49cae,35,38),(0xf1053771fcc5196ba,35,47),(0x4322c045eeb3a643a8,35,49),(0x708fded1d50aa00,38,38),(0xad58efe27ae26b2f,38,43),(0x3c78e816c56900450,38,44),(0x10e966f0a190eb87e,38,50),(0xb22ecde202446ddda,38,51),(0x1736b73db6b1a8d9,38,52),(0x3554f26f6173afaf,40,43),(0x1164c54f662c11a27,40,52),(0xd735eb2587995a84f,41,50),(0x29b55bb0cff658451,41,51),(0x9e01f1b2625afed5c,42,51),(0x30e261e38b3b61df,43,43),(0x27f9fbe01121c94de,43,46),(0xb6cf3532b430519f,43,47),(0xe4730e5caff96466f,43,49),(0x248cc2dcf60467f43,43,53),(0x56e877657720dedede,44,44),(0x198cb88c9d15db4d7,45,51),(0xd19f7fc7b524489f3,47,49),(0x22e480ac2db802ba51,48,50),(0x6e083c45f0a3fd46c5,49,51)]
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
theorem conclusion : AffineWireTree.Solves t702 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N702

namespace W113Vega13.C08.N706
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t706
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t706.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x23b12a66ad1668d3bce1326,0x1101001010021,[.raw 2 0x177ddfd 8 0x131020b04012702]⟩,⟨2,0x22ee3cc842caeddf3195f98,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,0xaad92af608ca6fad5371b4,0x110110200110,[.raw 2 0x35d7fd7 10 0x132022204012e020304]⟩,⟨2,0x9221e27d7cb464f7c40418,0x1001001010021,[.raw 2 0x1f7ddfd 30 0x1310205a3351b2b012a012909e2220a2004921e0a1c141a0298100fd015]⟩,⟨2,0x1185b9612d29e1d0cdd9bc4,0x1001001020011,[.raw 2 0x1f7dff5 32 0x1310205a3354f2b012a0129342609e2220a2004921e0a1c141a02980f0fd017]⟩,⟨2,0xa4c6677bcebb8c4a809c1a,0x1100100111200,[.raw 2 0x17df57f 12 0x130020b0401350133012e06]⟩,⟨2,0x1c6b4f4818fb9a4e2af59f6,0x1000100111200,[.raw 2 0x1fdf57f 12 0x1300201350133012e020b08]⟩,⟨2,0x78e7a6a612f15e02a15de04,0x2001001010011,[.raw 2 0x3f7ddf5 31 0x13102323501af340128042664220a20281e0a183c1250100a0f320b02de19]⟩,⟨2,0x152239c3ec953935454aabe,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x12e020132020304]⟩,⟨2,0x230de2bf5ee7ba6e6048b46,0x1000100121100,[.raw 2 0x1fdf75f 17 0x13002193519321931012b01283223190d]⟩,⟨2,0x897a6913329735cd0b683a,0x110112000110,[.raw 2 0x35d7fd7 8 0x13202012e020304]⟩,⟨2,0x508440f05b89fb79afb18e,0x110112001110,[.raw 2 0x35d7f57 8 0x132020304012e02]⟩,⟨2,0xcfc87629d5e47a8b299e8a,0x1101100111200,[.raw 2 0x175f57f 27 0x4b35193432313230012b01260196220a122811640b019615013302]⟩,⟨2,0x22fc675c47f0b07cd77c054,0x2001001011011,[.raw 2 0x3f7dd75 19 0x13102030401340132013001250222020b020d]⟩,⟨2,0x2ead043c20b786ce63f224,0x111011020011,[.raw 2 0x3575ff5 17 0x193519321931012b01283223190d013002]⟩,⟨2,0xf064dab6f13f52d4a1efd4,0x110110121100,[.raw 2 0x35d775f 32 0x5a3354f2b012a0129342609e2220a2004921e0a1c141a02980f0fd017013102]⟩,⟨2,0x20fad84b42a44ff9797f0ec,0x110012000111,[.raw 2 0x35f7fd5 8 0x133020b04012d02]⟩,⟨2,0x4e6fe1b1c4c291ea7b63e4,0x110011000211,[.raw 2 0x35f5ff5 12 0x133020b0401350130012e06]⟩,⟨2,0x4e87b5d16c3193513d234f2,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x5ca0c46a2e67ce82d3dd90,0x110110120100,[.raw 2 0x35d77df 15 0x1932012b0126322219090131020304]⟩,⟨2,0x9d7404b69a912c4d61c52,0x2001000111011,[.raw 2 0x3f7f575 16 0x131022202030601340132012d020b08]⟩,⟨2,0xc83b4aba3b7d260c54187c,0x121010101110,[.raw 2 0x3777757 27 0x13502230423342331142d0a2c0128052732240a200a1d02103215]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t706.length) := [(0x1d28b62445ce7cd26e76682,3,40),(0x1acb685c15395ce23068336,3,41),(0x34390972c29bb80e73637a,9,41),(0x1c04227add553bc3c0f546a,11,43),(0x37eb94f7da355b1529453d6,13,52),(0x47d2bf2bca56fb0fdbf3270,14,35),(0x942e228e14a1c12af936ec0,15,34),(0xb1d2e051b291524ab0cdea4,15,35),(0xa7f916c10aa226822a4896a,15,52),(0x1142448f4df948e2cb4a7030,15,53),(0x94b428135b0f8ed08317bc,16,17),(0x143b3acb1139393c27a3f4e4,16,34),(0x756f29a9615a5cf27c0e82,16,43),(0x6ade509eb963bee9b084798,16,52),(0x2720ee02f057fa641ec0000,16,53),(0x29340e9dbce0702aa077308,17,17),(0xce8f526f5158378e7e78e8,17,43),(0xc193a3032ca0f4265f3f32,17,48),(0xa72b11fa0b271320da5eb0e,20,52),(0x109956411a5e9cf005abc4ac,21,53),(0x3ceadbc48595a2722d8cb3e,22,39),(0x28794ceafe38f1ddf6f21c6,22,44),(0x1f741deb19d496a9c7af234,22,52),(0x1de673553d81ef715d6a1b8,23,25),(0x182a51005140463add7ad2c,23,29),(0x10d9153313b9614e7bcd7d1c,23,35),(0x278c840116a6385e602dbbc,24,24),(0x9ff05afafa2c9dc37529ac,24,28),(0x14d05b0aacfb203d3110cf8,24,32),(0x220fcc672f05a5c84c2aa8,24,38),(0x19ee15c9c1a1550801b4e1c,25,28),(0xdfa0a50b3169747d701040e,25,46),(0x548e63b135eaacd6a86ddb4,25,51),(0x1cb9c340007d23ece19c8d0,26,49),(0x44d5a5d061a4e8fde2cc618,27,29),(0x2b85ec9b268b9ab3b6cb3a0,27,30),(0xa0bd0dfb828ac096c9b104,27,39),(0x8be858409bb5938fcf0598c,28,36),(0x6522bada56eae0756c0f552,28,39),(0x57c007bf1a2d12351bf708e,28,45),(0x2266f595b737d9442968688,28,50),(0x58f503d67e80ef348efa8,29,29),(0xb1bdb2a44d8dc9d556c4d0,29,32),(0x1a6a171f921aca0f7ba9e8,29,42),(0x418cc0b9d20071a193f0b6,29,43),(0x3b1a837a9f339bf729d7b30,31,53),(0x2cd95aba4378a4a3e596d6,32,38),(0x5b239abbedcd4b7c801c3c,32,43),(0x3a9268e2195da21ecd13584,32,52),(0x15dc9f58e58a9056c4d30d0,33,35),(0x267f84d7dc726894a22dc76,34,42),(0xb35c50409eb7da27b5fa10,35,38),(0x5d9eb455d920175f636e80,35,40),(0x100d0c47e480b73931ea932,35,42),(0x3ac245ffd3773b96b5956,38,43),(0x667cd40c204be2b429e2,38,48),(0x4b3fb18d609b522414bf9,38,53),(0x2cb0bf9c66e1c881566306,40,43),(0x47480f1aaea19de4a83703,40,45),(0x6e25427c169a55f74efe8f,40,49),(0x57f5403347cd87f1dbef30,40,51),(0x193d8883b51fdfe3dd00293,40,53),(0x81185665b3bfddfdbf79ef,41,46),(0xf2cab82cecc4b25bcfa69a,41,52),(0xb9e9770217803b288b839c,42,45),(0x7a41d09743b36a742d44f3,42,49),(0x97c0025e3f0256686f36d3,42,53),(0x2f26ef934aed30c408ce37,43,48),(0x219c0d77cd7cc14979c4228,43,52),(0x19ab49fb388dff6900cc381c,51,51)]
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
theorem conclusion : AffineWireTree.Solves t706 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N706

namespace W113Vega13.C08.N708
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t708
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t708.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x36e7449c19730c481c2e58,0x1101001010021,[.raw 2 0x177ddfd 8 0x131020b04012702]⟩,⟨2,0x2e32c0c164e10c881d1812,0x1001001010021,[.raw 2 0x1f7ddfd 8 0x131020127020b04]⟩,⟨2,0x5009eeb9708d0a48248d6,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0x8091a0d7c5d78b042b0fb8,0x2001001010011,[.raw 2 0x3f7ddf5 25 0x131020f3405250220021e021c041802120810140b0a031e15]⟩,⟨2,0x2e9255d68772460d8e40b0,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1300201360132012e06]⟩,⟨2,0xf596b56943b33fcfca2d6,0x1001001021011,[.raw 2 0x1f7df75 15 0x1310203041932012b012632221909]⟩,⟨2,0x29a89eb2034cb94bc264e8,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,0x18308822d1010133ebd972,0x2001001011011,[.raw 2 0x3f7dd75 19 0x13102030401340132013001250222020b020d]⟩,⟨2,0x5844f2f2f20788a703852,0x10110101120,[.raw 2 0x3dd775f 8 0x127020131020b04]⟩,⟨2,0x29661d4520268b148aef62,0x110011000211,[.raw 2 0x35f5ff5 10 0x133020b040130020904]⟩,⟨2,0x59d7ab8a77a47a088ef5c,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1300209040133020b04]⟩,⟨2,0x2fdd548021ec1d827f9ec,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x12e020132020304]⟩,⟨2,0x311ce6d03cc4e68d7b0096,0x110112000110,[.raw 2 0x35d7fd7 10 0x1320201360135012d06]⟩,⟨2,0x943f53e160db7190eec7c,0x110112001110,[.raw 2 0x35d7f57 8 0x132020304012e02]⟩,⟨2,0x4fdf85f9dfa37534427ee,0x110012000111,[.raw 2 0x35f7fd5 8 0x133020b04012d02]⟩,⟨2,0x43579fad0b2937970c595a,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t708.length) := [(0x5a1d5ce3cc75912677220,3,38),(0x183df6b8056ec57f2591e0,3,40),(0x17d59aa10bdd97ceb33f2b0,9,25),(0xde287cf44a62452b9186c,9,43),(0x176b579c716a90cf16a74cc,11,17),(0x5b315a5978ddee877403da,11,43),(0x4bd916b1f8645f0ebdb2f0,13,35),(0xd615da7785c56cc735c1a,13,49),(0x8fe13e92320885e53c8650,13,52),(0x7c0930ea9e8fa9a29a9bd6,15,52),(0x436d766a5a5a048f2112c0,15,54),(0x27eb37a39bc04efb7f50e10,16,34),(0x398ce55d81c59c3ac4d0a2,16,45),(0x460572ea3e60fce8440372,16,48),(0x11339c2039e35ff49b32f74,16,52),(0x1f3c7ae6d0b77127a0540a,16,54),(0x1f028012607237e737e394,17,24),(0x2afa3ed16a44a9baca2338,17,29),(0x2d31b0de3f9c762a251998,17,34),(0x9a695c428cd7355b741430,18,34),(0x283e12230e1e3aab8866b8,20,20),(0x3dbd2ac509f197bdacc782,20,52),(0xaae0ed317d8a65ee553532,20,54),(0x140739682046f425cac6a4,21,29),(0x3f6fb6b6320ed71da55004,23,29),(0x52b81a4c5317705d12350,24,24),(0x192aa52b329091b778155c,24,29),(0x1ce3da76ff9e1f075e9b68,24,32),(0x304994d7a4a73618c83004,24,34),(0xc7395d75d7e317becd28e,24,38),(0x4fe935ada9fbdf4d0efc38,24,48),(0x1058d81274d18cc0891ed46,24,52),(0x7e41ec2da1c7736bbf3ca,24,54),(0xc098bf4033c6a3902e4c26,25,46),(0x3342f338d3d94de7e5f612,25,51),(0x2626d2cd8dc464c2e91702,26,49),(0xf16e23e20abd204841fc8,27,29),(0x4d5c5ec3f81e87b3b94420,27,30),(0x40ca30d1b5d6f94e5384,28,43),(0xa27c70438bac060673d36,28,50),(0x21291f1d8fb1355cf17a58,29,32),(0x4f2995960f5adb79b96320,29,33),(0x8685b06e26783b0aa5c62,29,38),(0x9a431f13f4bb9d2d4309a,29,42),(0x2c43cdd1e32c17e33f07e,29,43),(0x7336ae2ed5b0c960054ff6,29,45),(0x139d241155c5ba849373338,29,52),(0x4d92f9c0f81f62751adfbc,30,45),(0x16b32b0e6508c29b4854134,31,35),(0x5eb814adfdcbc208ac2f16,31,54),(0x49e66a62ba930190c03b2c,33,54),(0x5bd49340ec27509ddc0e,34,38),(0x15a20e8df3773cc0e316a4,34,42),(0x9a85fc47aec78df1ccf0f6,34,52),(0x1cbc29053c03faaa2d8e3a,35,38),(0x539e2d08b92f486d49a5a,35,41),(0xc542dae083af97db7ff70,35,43),(0x166116b98ee83d2fbfd201,37,39),(0x5bbe9d7783ca33a5cfb2,38,43),(0xa7ec1d58106c77869a2e8,38,48),(0x88b4ab3ed8467720eda11,38,49),(0xe755039daa5baebedf99d,38,54),(0xd3d6a5003990af40a24f4,39,40),(0x5f84959b78ac1388af69ac,39,46),(0x981e4e400f05072e695de1,39,52),(0x136cdb5f0b1f8120ac03e,40,43),(0x764a3384aabff3b57104d,41,45),(0x28e07db918a70707747b7,41,49),(0x12aca5b3f0f1da12909970,41,54),(0x6969e4e6facf0ba389ad6,42,54),(0x6ccaab7553c6606232fb,43,43),(0x2295fda0ae2f4a26133db0,43,45),(0x1d84ba73bfea2cef685dfd,43,52),(0xec4d86a12d81b42fb8ca73,44,54),(0x18eaccb64783f31b501f409,51,51)]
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
theorem conclusion : AffineWireTree.Solves t708 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N708

namespace W113Vega13.C08.N710
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t710
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t710.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x33a41,0x1000100111200,[.raw 2 0x1fdf57f 10 0x130020133020b020906]⟩,⟨2,9403,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0x19a8a,0x2001001010011,[.raw 2 0x3f7ddf5 25 0x131020f3405250220021e021c041802120810140b0a031e15]⟩,⟨2,0x19466,0x2001001011011,[.raw 2 0x3f7dd75 31 0x13102030414362d341432142546220420021d041b061804110a10460b4b19]⟩,⟨2,0x22ab6,0x1001001010021,[.raw 2 0x1f7ddfd 8 0x131020127020b04]⟩,⟨2,7411,0x1101001010021,[.raw 2 0x177ddfd 8 0x131020b04012702]⟩,⟨2,33346,0x1000100121100,[.raw 2 0x1fdf75f 8 0x130020137020704]⟩,⟨2,67486,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x12e020132020304]⟩,⟨2,20772,0x1001002111001,[.raw 2 0x1f7f57d 8 0x12e020304013202]⟩,⟨2,19965,0x111011020011,[.raw 2 0x3575ff5 8 0x137020704013002]⟩,⟨2,2352,0x111001020011,[.raw 2 0x357dff5 31 0x137020a3605350a340f300f2f012b021f0a1e12180610020f140b14033c1b]⟩,⟨2,22071,0x111001021011,[.raw 2 0x357df75 36 0x13702030401c8364b3401c832192c062b012a32230196221e1a64180a1001c80b02c519]⟩,⟨2,19980,0x1020110101100,[.raw 2 0x1fd775f 19 0xf340a2d0527021e021c02180410140f013702]⟩,⟨2,0x21245,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,69000,0x110112000110,[.raw 2 0x35d7fd7 8 0x13202012e020304]⟩,⟨2,24989,0x110112001110,[.raw 2 0x35d7f57 8 0x132020304012e02]⟩,⟨2,5327,0x111112001110,[.raw 2 0x3557f57 10 0x1320209020306013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t710.length) := [(8635,0,0),(17726,0,1),(15169,0,2),(16663,0,3),(16940,0,4),(16440,0,5),(16475,0,6),(15974,0,7),(15533,0,8),(16663,0,9),(15623,0,10),(15754,0,11),(17758,0,12),(9124,1,1),(14993,1,2),(16479,1,3),(16878,1,4),(16547,1,5),(16586,1,6),(15326,1,7),(15627,1,8),(16539,1,9),(15241,1,10),(15602,1,11),(17326,1,12),(8916,2,2),(16363,2,3),(15487,2,4),(16350,2,5),(16314,2,6),(17616,2,7),(17311,2,8),(16285,2,9),(17513,2,10),(17176,2,11),(15310,2,12),(8175,3,3),(16513,3,4),(16345,3,5),(16284,3,6),(16322,3,7),(16332,3,8),(16287,3,9),(16309,3,10),(16322,3,11),(16332,3,12),(0x6e7c1,3,13),(0x4ba96,3,22),(65446,3,38),(24841,3,40),(0x361a9,3,43),(63458,3,49),(0x400e3,3,51),(0x9b7a9,3,52),(0x12caa7,3,55),(8860,4,4),(16400,4,5),(16436,4,6),(14994,4,7),(15648,4,8),(16508,4,9),(15765,4,10),(16020,4,11),(17536,4,12),(8446,5,5),(16835,5,6),(15941,5,7),(16913,5,8),(16343,5,9),(16006,5,10),(16310,5,11),(15732,5,12),(8434,6,6),(15951,6,7),(16948,6,8),(16366,6,9),(16097,6,10),(16301,6,11),(15680,6,12),(9539,7,7),(16797,7,8),(16354,7,9),(17580,7,10),(16993,7,11),(15458,7,12),(0x7a5aa,7,52),(8745,8,8),(16334,8,9),(16697,8,10),(17148,8,11),(15079,8,12),(8184,9,9),(16298,9,10),(16259,9,11),(16360,9,12),(48748,9,13),(0x2aef0,9,16),(0x15311e,9,19),(0x62f99,9,24),(0x4e9ea,9,27),(0x1a353f,9,39),(17869,9,41),(0x3611ef,9,50),(0xe492f,9,55),(8727,10,10),(17229,10,11),(15902,10,12),(8137,11,11),(15467,11,12),(0x19dba4,11,34),(0x1bca3,11,43),(0x1ddc1d,11,48),(0x246be3,11,49),(0x79571,11,52),(8937,12,12),(73338,13,35),(97639,15,34),(0xe99a7,16,34),(6142,16,43),(26588,17,24),(0x4797a,17,34),(0x9e653,18,34),(0x7c999,18,55),(0x34ef2,20,35),(0x6cb4a,22,34),(24954,24,24),(0x445f9,24,35),(33874,24,43),(0x9611a,24,45),(0x5be4b,24,52),(96731,25,29),(0x4c563,25,35),(0x31088,26,52),(9821,28,34),(14724,29,29),(31744,29,43),(0xa2d3c,29,51),(31422,34,40),(4961,34,42),(0x5fc28,34,46),(0x28f9e1,34,52),(0x1eaab7,34,55),(0xbebf0,35,39),(0x1074d8,35,47),(0x207707,35,49),(0xc5f2d,35,54),(15665,37,43),(587,38,43),(87810,39,52),(11570,40,49),(17241,40,55),(19366,43,45),(20665,43,52),(0x18bc4,43,54),(0xc956c,44,52),(0xb2432,45,49),(0x2e8d9,46,55),(0x65d89,47,52),(0xb048c,49,49),(0x5dd4d,51,51),(0x181c0f,52,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(659,![31,21,-13,0,-22,10,10,40,7,0,-18,-6,-23]),(561,![14,-6,2,0,-4,-32,-32,40,-31,0,21,-3,31]),(874,![2,2,3,0,-4,6,6,1,-12,0,-15,40,11]),(57,![40,39,-39,0,32,-3,-3,-39,-28,0,-31,-24,31])]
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
theorem conclusion : AffineWireTree.Solves t710 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N710

namespace W113Vega13.C08.N711
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t711
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t711.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x13d04b87,0x1000100111200,[.raw 2 0x1fdf57f 10 0x130020133020b020906]⟩,⟨2,0x3a2cae9,0x2001001010011,[.raw 2 0x3f7ddf5 33 0x1310203a93703a934042a1526281f01aa1c2816281202fc10500f06d20b0ca717]⟩,⟨2,0x5a98ba6,0x1001001010021,[.raw 2 0x1f7ddfd 8 0x131020127020b04]⟩,⟨2,0x12abe07,0x1001001011021,[.raw 2 0x1f7dd7d 10 0x1310203040132022204]⟩,⟨2,0x3687383,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1300209040133020b04]⟩,⟨2,0x1fea087,0x2101001011011,[.raw 2 0x377dd75 37 0x131020b020306323701963601e1343232042a6427062601fa221e1d0a1814140a1002f719]⟩,⟨2,0x17657d1,0x1001001011012,[.raw 2 0x1f7dd77 39 0x13102030403f43719350293340b2b062803c223058a223c203c1e018c1d01b41b04a60b04bf19]⟩,⟨2,0x18365f9,0x1001200111001,[.raw 2 0x1f7f57d 23 0xa3705340a311422041d021c0218021214030f13013202]⟩,⟨2,0x2f2cb3d,0x1000210101100,[.raw 2 0x1ff775f 26 0x13702012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x1a3480b,0x2110010001111,[.raw 2 0x35f7f55 12 0x12c020b0203060136020904]⟩,⟨2,0x45cbf30,0x2010010001111,[.raw 2 0x3df7f55 12 0x12c0203040136020b020906]⟩,⟨2,0x17864bf,0x10201010011,[.raw 2 0x3dfddf5 36 0x2ac36019633193101962c062b012801af270a2101b41d04a60303db150137020b020906]⟩,⟨2,0x1d0f307,0x11201010011,[.raw 2 0x3d7ddf5 32 0x4f13304f12d1a2b0126142104921d0a190a170a15028e140aad150137020b04]⟩,⟨2,0x4cebabb,0x110201010011,[.raw 2 0x35fddf5 31 0x5360f350a320531012b0220041f021e121d0a10020d140332190137020904]⟩,⟨2,0xfe84f2,0x110211000110,[.raw 2 0x35f5fd7 23 0x132020a3705340a311422041d021c0218021214030f13]⟩,⟨2,0x2e92e24,0x110112000110,[.raw 2 0x35d7fd7 8 0x13202012e020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t711.length) := [(0x116ebd,0,0),(0x22e692,0,1),(0x22e9a6,0,2),(0x22e7c1,0,3),(0x22e403,0,4),(0x22e736,0,5),(0x22e419,0,6),(0x22e523,0,7),(0x22e6da,0,8),(0x22e725,0,9),(0x22e90e,0,10),(0x22e6f0,0,11),(0x22eab9,0,12),(0x117133,1,1),(0x22e45b,1,2),(0x22e5c6,1,3),(0x22ecf5,1,4),(0x22e578,1,5),(0x22e32f,1,6),(0x22e332,1,7),(0x22e585,1,8),(0x22e59c,1,9),(0x22e788,1,10),(0x22e5ba,1,11),(0x22e87a,1,12),(0x307fba40,1,52),(0x117266,2,2),(0x22e551,2,3),(0x22eaca,2,4),(0x22e52e,2,5),(0x22e5a2,2,6),(0x22e534,2,7),(0x22e54f,2,8),(0x22e59a,2,9),(0x22e5cd,2,10),(0x22e59c,2,11),(0x22e5cd,2,12),(0x117311,3,3),(0x22e798,3,4),(0x22e61b,3,5),(0x22e661,3,6),(0x22e602,3,7),(0x22e644,3,8),(0x22e64f,3,9),(0x22e643,3,10),(0x22e642,3,11),(0x22e629,3,12),(0x51ac29d7,3,15),(0x11990bdc,3,23),(0x563e3c1,3,33),(0xb7130643,3,39),(0xfccc1b,3,43),(0xa3b34d7,3,48),(0x66a50a8b,3,51),(0x5aa7b8c6,3,52),(0xc40a5ad9,3,53),(0x61d72545,3,55),(0x116e00,4,4),(0x22e7f5,4,5),(0x22e9a4,4,6),(0x22eaae,4,7),(0x22e79b,4,8),(0x22e706,4,9),(0x22e503,4,10),(0x22e711,4,11),(0x22e40d,4,12),(0x117320,5,5),(0x22e5cb,5,6),(0x22e595,5,7),(0x22e66d,5,8),(0x22e672,5,9),(0x22e6b2,5,10),(0x22e66c,5,11),(0x22e69a,5,12),(0x1172c7,6,6),(0x22e4d0,6,7),(0x22e5d5,6,8),(0x22e65f,6,9),(0x22e7db,6,10),(0x22e66c,6,11),(0x22e889,6,12),(0x117227,7,7),(0x22e5bb,7,8),(0x22e646,7,9),(0x22e7d0,7,10),(0x22e646,7,11),(0x22e865,7,12),(0xd63d86,7,52),(0x117334,8,8),(0x22e66a,8,9),(0x22e6bf,8,10),(0x22e674,8,11),(0x22e6bd,8,12),(0x11732a,9,9),(0x22e675,9,10),(0x22e684,9,11),(0x22e66d,9,12),(0xe5ae63,9,28),(0x35206c63,9,34),(0x3b0eab50,9,37),(0x2e375b39,9,39),(0x20b4604,9,42),(0x1f6614d,9,54),(0x3ae77359,9,55),(0x11727e,10,10),(0x22e664,10,11),(0x22e462,10,12),(0x11732a,11,11),(0x22e661,11,12),(0xa0adc57,11,31),(0x2c93f479,11,33),(0x525174f,11,43),(0x6865af79,11,44),(0x581dbe3,11,51),(0x151c532b,11,52),(0x18b6fd63,11,55),(0x1171a0,12,12),(0x21c0143,13,49),(0xaf9112,16,49),(0x31c7293,17,24),(0x9240002,17,29),(0xb1cf4f,17,34),(0x3292645,17,35),(0x78ec9cac,19,35),(0x4ece027d,20,35),(0x385a7d,20,49),(0x9f3eccd,23,35),(0x192ed5c,24,32),(0x12d7eac0,24,35),(0x1816121,24,43),(0x1c422d4e,24,45),(0x34c8b533,24,55),(0x18d1828,25,49),(0x1d78ee49,27,29),(0x220e8e2,29,29),(0x25166a01,29,30),(0x4007c8a3,29,39),(0x215eae4,29,43),(0x2a008000,29,49),(0x2b3abf78,29,50),(0x2f213c16,29,55),(0x5c1227c3,30,35),(0x174b9c7d,31,35),(0x1a70862,32,47),(0x7981549,34,43),(0x300dba36,34,45),(0x1297b299a,34,52),(0x12f6ce7,35,49),(0xf757583a,35,50),(0xcff8494a,35,55),(0x15c0b58c,39,49),(0x5b87f740,39,55),(0x10800a,40,43),(0x54d54,43,43),(0x2ed1ac0,43,45),(0x17dfa7,43,52),(0x6af85e8,43,54),(0x15219e2c,47,52),(0x1333293a,49,49),(0x113e1b6a,49,50),(0xc493d6e,49,54),(0x1bc29f070,50,55),(0x2b44619d,51,51),(0x61865abc,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x89d75,![34,32,5,0,-40,5,25,27,5,0,-22,0,-33]),(0x6bccf,![21,21,-21,0,-2,17,-40,-18,17,0,4,0,-2])]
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
theorem conclusion : AffineWireTree.Solves t711 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N711

namespace W113Vega13.C08.N714
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t714
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t714.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x1c61ef9470e5cf0d6ff6,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1300209040133020b04]⟩,⟨2,0x342846a39ffe2259220a,0x1000100111200,[.raw 2 0x1fdf57f 10 0x130020133020b020906]⟩,⟨2,0x6025c2cc5a61eada5dca,0x1000100121100,[.raw 2 0x1fdf75f 10 0x1300201360209020706]⟩,⟨2,0x76d3f22e0c8106940d1e,0x1101001010021,[.raw 2 0x177ddfd 8 0x131020b04012702]⟩,⟨2,0x1c7379db2d97efd86d02,0x1001102111000,[.raw 2 0x1f5f57f 8 0x12d020133020b04]⟩,⟨2,0xe7d48b1b9c7d3b6500,0x111011020011,[.raw 2 0x3575ff5 10 0x1360209020706013002]⟩,⟨2,0x48c108bc63ce1180554,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x12e020127020b04]⟩,⟨2,0x2edb382997117aba39dc,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0x16f621dadb7fe062a10c,0x1010010000211,[.raw 2 0x1df7ff5 8 0x12c020135020604]⟩,⟨2,0x2cb9562c12597679e772,0x1010010001211,[.raw 2 0x1df7f75 12 0x12c02030401350132012e06]⟩,⟨2,0xb7db76f6b9a1b6b13ec,0x1110010000211,[.raw 2 0x15f7ff5 12 0x12c020b0401350133012d06]⟩,⟨2,0xc407a52826f047a9e78,0x110110200110,[.raw 2 0x35d7fd7 10 0x132022204012e020304]⟩,⟨2,0x167566ee08e977a38d98,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x12e020132020304]⟩,⟨2,0x2d5120af1bfa9e0e3208,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0xc7afc3b58850bb01268,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x15a1e30486baba458496,0x110112000110,[.raw 2 0x35d7fd7 8 0x13202012e020304]⟩,⟨2,0x208907d60a1a8041e2d2,0x110112001110,[.raw 2 0x35d7f57 8 0x132020304012e02]⟩,⟨2,0xca0b3c7055c2e95c268,0x110110101120,[.raw 2 0x35d775f 8 0x127020b04013102]⟩,⟨2,0x8023c6f4529035d85e6,0x110012000111,[.raw 2 0x35f7fd5 8 0x133020b04012d02]⟩,⟨2,0x19f2801e5edf1cf3fa66,0x110110120100,[.raw 2 0x35d77df 15 0x1932012b0126322219090131020304]⟩,⟨2,0x2657efd26b1fc8c5dd1e,0x110001020011,[.raw 2 0x35fdff5 26 0x13602012a01290128032614210a1f1e1a66180a140a13029815]⟩,⟨2,0x2aaac2a87a9f00b86d2,0x110001021011,[.raw 2 0x35fdf75 27 0x13602030432354b321931322e322c012b01291925322232187d15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t714.length) := [(0xa05a27e6ac10ff7e66b4,3,14),(0xa803aef7d34455d9dbe4,3,15),(0x185deda2a098ca6119030,3,16),(0x4cbd667c1ac8d4347160,3,22),(0x220c1cc7182cf3a516f4,3,40),(0x2ae8c0a0d722c6e9acc,3,42),(0xf2be685731d3932d3f2,3,43),(0x54ac2af55dd4410912a,3,44),(0x9d182405edb9210a3a0,7,38),(0xb5f45d4d9acc970630fc,9,20),(0x163b28c88777813a85fb4,9,39),(0x414a170408da7361a02e,9,40),(0x493824b7909462acc616,11,43),(0xf7c786cd8ce724a5c6b4,11,48),(0x8b85d9c9ec91579e8047a,11,54),(0x302066f3e17978e02af8,14,34),(0x356bc5a223661cf88cda,14,53),(0x1a868149678f3019be40,16,34),(0x1309840382537f0359b18,16,35),(0xa341f99c15dfb58164e,16,43),(0x80035361768262dbcf02,16,49),(0x567aafedf88c2374c31a,16,53),(0x2571cc84d4642df5701e,17,53),(0x72236183f57501014b40,18,34),(0x41147a4b0d125a44f4b4,19,35),(0x14acde4d018f52ce69250,20,34),(0xb0cca855289e71399dc,24,24),(0xfb16f70aed091cb65414,24,35),(0x6701403f5dec780b714,24,38),(0x2480a351560314712efe,24,44),(0xd2097fa4dd0b55e51314,24,49),(0x2413938d8b5b04ffc3e,25,40),(0x153f52fe25f51b65db9c,27,30),(0x2e8df555ecd453a37be2,27,39),(0x140aa4642ae0d562afb8,27,51),(0x46f86d7493098a8f2e04,29,29),(0x84b4714aa318343bc538,29,34),(0x1f52137d78059738c6d0,29,35),(0x2413938d8b5b04ffc3e,29,40),(0xe1359d6a86e81724c700,29,51),(0x3d9eab22761ee6e860,30,51),(0xd0418756903aba76424,31,31),(0xe641ee8aa0b7f6bc9bc,34,40),(0xdd2886352ce2f8e3246,34,42),(0x1c1c8402796d3aaaf4512,34,44),(0x97241239a76ca7f76a4e,34,48),(0x149a41dc7fed2392e8036,34,49),(0x8b8c27818cbe848b1e3e,35,37),(0x1941629e4a882f5654de,35,41),(0xb9171dd0da0358dfc2e,35,45),(0x4efa822d8bd88bdad6768,35,49),(0x28b0bfcc5268c5306e26,35,52),(0xd638572fe30cb2769a61,37,51),(0xd8db960f4c071df230d,37,52),(0xc2eb69d8b65657bf1b2,39,40),(0x1334adf760d23f59b4ec0,39,51),(0x2f9054aff1f7a47e429,40,43),(0x11efb74289be58e782e0,40,49),(0x264ba1c4b43894f09cf,40,51),(0x4cc9d310b63e706afb8,40,52),(0x83465b20b70fc078326,42,53),(0x10873461fa73649b5c12,43,48),(0x293924f92270c07d629c,43,49),(0x73ea458dce3e9db280,43,54),(0x2ef42f7d29df8cd485d97,44,44),(0xd7f08a82bc86f79c92b,48,49),(0x3d2a0ec18479616a3556f,48,53),(0x41735b2870f592592e303,49,49),(0x1bdb813ddb7979ed84d6a,49,53),(0x1b52e373087d5bb11f50c,50,53)]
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
theorem conclusion : AffineWireTree.Solves t714 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N714

namespace W113Vega13.C08.N715
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t715
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t715.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x3cd21,0x1101001010021,[.raw 2 0x177ddfd 8 0x131020b04012702]⟩,⟨2,26331,0x1001001010021,[.raw 2 0x1f7ddfd 8 0x131020127020b04]⟩,⟨2,0x319f4,0x1000100111200,[.raw 2 0x1fdf57f 10 0x130020133020b020906]⟩,⟨2,0x19d1e,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,50554,0x110110101120,[.raw 2 0x35d775f 8 0x127020b04013102]⟩,⟨2,75351,0x110110121100,[.raw 2 0x35d775f 13 0x12b19270126320b1909013102]⟩,⟨2,50601,0x1001110101200,[.raw 2 0x1f5777f 31 0x136021e351e3319323731372c012b3c23042116200a1d020d6e0b28035a1b]⟩,⟨2,8915,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x12e020132020304]⟩,⟨2,199,0x1001002111001,[.raw 2 0x1f7f57d 8 0x12e020304013202]⟩,⟨2,72474,0x1010010000211,[.raw 2 0x1df7ff5 8 0x12c020135020604]⟩,⟨2,49799,0x110110100120,[.raw 2 0x35d77df 10 0x1320222040131020304]⟩,⟨2,71953,0x1010010001211,[.raw 2 0x1df7f75 12 0x12c02030401350132012e06]⟩,⟨2,10284,0x101100111200,[.raw 2 0x375f57f 8 0x13502012c020604]⟩,⟨2,25411,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t715.length) := [(4305,0,0),(10035,0,1),(10347,0,2),(10035,0,3),(11279,0,4),(10037,0,5),(9939,0,6),(9417,0,7),(9813,0,8),(9189,0,9),(10132,0,10),(10532,0,11),(10629,0,12),(4673,1,1),(9853,1,2),(10008,1,3),(10522,1,4),(10341,1,5),(10456,1,6),(10148,1,7),(9844,1,8),(10480,1,9),(10555,1,10),(9599,1,11),(9587,1,12),(4938,2,2),(10067,2,3),(10222,2,4),(10352,2,5),(9804,2,6),(10140,2,7),(10067,2,8),(10242,2,9),(9992,2,10),(9721,2,11),(10123,2,12),(5064,3,3),(10093,3,4),(10086,3,5),(10132,3,6),(10125,3,7),(10061,3,8),(10085,3,9),(10098,3,10),(10091,3,11),(10102,3,12),(0xb5349,3,13),(0x50af5,3,15),(0x67447,3,16),(0x7ac8f,3,18),(60319,3,20),(7881,3,29),(0x6402c,3,34),(64990,3,40),(0x1e5d85,3,44),(0x101691,3,53),(4116,4,4),(10607,4,5),(10486,4,6),(10881,4,7),(10211,4,8),(10978,4,9),(9975,4,10),(9483,4,11),(9104,4,12),(4148,5,5),(9848,5,6),(9721,5,7),(10662,5,8),(9747,5,9),(11000,5,10),(10866,5,11),(10072,5,12),(4174,6,6),(9765,6,7),(10810,6,8),(9910,6,9),(9953,6,10),(10045,6,11),(11444,6,12),(4726,7,7),(10442,7,8),(9274,7,9),(9975,7,10),(11040,7,11),(10354,7,12),(49157,7,28),(0xd641f,7,32),(21963,7,40),(0x28333,7,44),(0x107025,7,46),(4301,8,8),(10089,8,9),(9461,8,10),(9266,8,11),(10976,8,12),(4404,9,9),(9285,9,10),(11355,9,11),(10910,9,12),(10569,9,40),(0xca828,9,44),(0xb983b,9,45),(39112,9,46),(0x29e1d,9,49),(0x30b8a5,9,54),(4137,10,10),(10320,10,11),(11208,10,12),(4079,11,11),(10653,11,12),(0x228313,11,35),(0x3ff63,11,43),(0xca059,11,51),(0xbfd58,11,53),(3662,12,12),(0x44e30,13,54),(15963,16,43),(38021,18,29),(81206,18,53),(0x989ef,24,49),(0x2c61c,24,54),(0x31c80,28,39),(0x47729,28,51),(59754,29,29),(65702,29,31),(2211,29,35),(2823,29,42),(0x57b69,29,49),(40636,31,34),(72431,31,35),(0x630a3,31,51),(0x46718,32,34),(14697,32,52),(0x7590b,32,53),(0xcb308,34,36),(0x363abe,34,44),(7379,34,50),(0xfff5b,34,51),(44394,35,40),(42179,35,43),(0xd21d7,35,47),(0x2b37c4,35,49),(0xcb728,35,50),(0xc8d68,35,52),(0x431eb,35,53),(0x2581d1,35,54),(0x181ecb,36,53),(1880,38,43),(0x376ad,39,46),(0x190ae8,39,54),(4583,40,43),(14937,40,51),(20541,40,53),(34799,43,44),(48378,43,48),(0x23dee,43,49),(14622,43,54),(0x8fedb,44,51),(0x7caf1,44,54),(0x65d7d,45,53),(0x3a84e,49,49),(39334,49,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(539,![27,25,2,0,-28,10,0,-2,10,-16,-40,24,-6]),(486,![27,-10,-3,0,-37,12,23,24,2,36,19,-23,-40]),(571,![21,11,-5,0,-7,-20,-40,3,23,12,13,-11,16]),(229,![6,-1,-8,0,-6,31,-8,15,-33,9,-28,-39,40]),(2087,![15,11,11,0,-4,-40,21,9,-26,-6,4,-1,13])]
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
theorem conclusion : AffineWireTree.Solves t715 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N715

namespace W113Vega13.C08.N718
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t718
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t718.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xc11be28bf864eafe1c678,0x1000100111200,[.raw 2 0x1fdf57f 12 0x1300201370132012e020908]⟩,⟨2,0xeda7423931925f24659b6,0x1001100111200,[.raw 2 0x1f5f57f 12 0x13002090401370132012e06]⟩,⟨2,0x13b162eecefa3c1a5244ce,0x2110011000011,[.raw 2 0x35f5ff5 10 0x135020b040130020904]⟩,⟨2,0xd746e068368200c805a94,0x1101001010021,[.raw 2 0x177ddfd 8 0x131020b04012702]⟩,⟨2,0x1aea666c286705a20f550,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0x227133abe862a97288d19e,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x3e0342fd98c5876ab1360,0x110110201110,[.raw 2 0x35d7f57 17 0x5370a22041e021d021802100f0d012e02]⟩,⟨2,0x43d47e7907de5532b4b0e,0x2000100111100,[.raw 2 0x3fdf55f 10 0x1300201370131012506]⟩,⟨2,0x20d831bd81c2bed7d49f0a,0x2001001010011,[.raw 2 0x3f7ddf5 10 0x1310201370130012506]⟩,⟨2,0x41faa6a374514af6bae5e,0x110112001110,[.raw 2 0x35d7f57 8 0x132020304012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t718.length) := [(0x13d5b38140d2328278fb0,3,41),(0x46f708f9998ad47210844c,9,21),(0x5e77e147e11059dc9ee68,9,25),(0x17dcce11887e54a8a10e,9,43),(0x53d65ba7de287797d641e,13,48),(0x87d673063991e4a1617fa,13,49),(0x503ca6f0e7b24b76a4966c,14,35),(0xa9a0efacc3cc20234a456,14,49),(0xec66aa92dda467219c77a,14,53),(0x64f0780d0f13d6bd594b74,15,34),(0x9c9b3d4e819c58f778ba4,15,49),(0x3a1ba9019bf20a73c90c82,16,55),(0x879495de5a6e68bf63c0,18,34),(0x591c30c28638817c54cc78,18,52),(0x3b0c684083de5af0650c0,20,20),(0x14544048b7a622a3ae05dc,20,24),(0x8064d48660fc493acdd68,20,29),(0x431cadcb2398bacfcc4e98,20,34),(0xa6ef4396d4290cda49ca,20,43),(0xde7b5cbf3998a820b9648,20,55),(0x2340f60667efd584c4acd6,21,53),(0x1d742ad4bae8a13351dc96,21,55),(0xe587be332d18a3e71a7cc,22,24),(0x23f40d6833cf969b0fd58,22,25),(0x1597008fda916a699b740,22,29),(0x2a5ee0ce2355d4676c8ee,22,52),(0x2f917ac16c2ec8e1d7f8ba,22,53),(0x1e2eebb47dc3d6f3adf66c,22,55),(0x828fde135818f8a66a810,24,24),(0x1d0cf97874c93013fa4b6,24,38),(0x1ab627aea90359bda18a,24,40),(0x93d333d1f1e8c1ddb18,24,43),(0x1aa6528cc21dc97d8bcc5e,24,48),(0x828fde135818f8a66a810,25,28),(0x480d744841ca5fb9367252,25,45),(0x4d8ee5fd486b00d90a33c,25,46),(0x28eb3c62afc64d2bd0164,26,49),(0x227d5e9fb33486fb89320,27,28),(0x7177861a27866f54ad278,27,35),(0xb0b949aeb77177feff51c,27,39),(0x1d0cc480b210d1df423c30,27,45),(0x1a8776854c1916f3374396,28,39),(0xad03faeefbae5d3fb0022,28,50),(0x88f84f23176de34e92ac2,28,52),(0x1fc8f4cd70c89b51502fa,29,38),(0x179109aed9fd3ce00122a,29,40),(0x18e23a32064b87d14431a,29,42),(0xdf31bbb2577134c369a92,29,44),(0x436733cc067dd0c74d4ace,29,51),(0x5a1743be51e427ca6e8c,30,35),(0x2482e5631122219f263f3e,30,51),(0x19b77ba5c93e886a71ad30,30,53),(0x11d57921fcfd03bad44f1a,31,52),(0x71c4b81d799257daffc4,32,40),(0x2cafd5ebeb6766888bcba,32,52),(0x617162e3c07d63d2eedbc,32,53),(0x3531b81d86778de7a78780,33,55),(0x19b39866d79b58320784,34,38),(0xf22c7b7baee919940d96,34,40),(0xad5c88df67ef1f2249542,34,42),(0x22c353aad8af86c0742e4,34,43),(0x8d1107066d078b02bda8,35,38),(0x1f3359641122ee4ea636c,37,43),(0xcf429d6163620ff782,38,38),(0xb5cc86e3f24f192dfbb,38,40),(0x36306aad3d627bf25dc,38,43),(0x122f797af9cfa883fefbc,38,49),(0x1ad9a932eff702ed26820,38,53),(0x18310ae88df77f8a195e8,38,55),(0x1c027f369b2f13bba93f,40,40),(0xa7895302ab5a6cd169d1,40,43),(0x554faf5f99ba99d960515,40,44),(0x7dc63bf8e03b4c3865f4,40,48),(0x6b516698bc847ac4d8a22,40,55),(0x5983aa04bfeecba4619d1,41,55),(0x2db3c64f31dfad1bce18c,42,52),(0x31e8bf490781c4810e90b,42,53),(0x5af24e1241b72d3cb4fe,43,45),(0x530cd8d25bbf7fc421b41,43,48),(0x7102eeb36c48ecff699ad,43,49),(0x34b590d5b639535bf8fefa,46,52),(0x5478c76788a807130172e,51,51)]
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
theorem conclusion : AffineWireTree.Solves t718 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N718

namespace W113Vega13.C08.N720
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t720
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t720.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x65a3a63171376c80c2e4,0x111011000211,[.raw 2 0x3575ff5 10 0x133020b020906013002]⟩,⟨2,0x5738362901e3782b86868,0x1100100111200,[.raw 2 0x17df57f 10 0x130020b040133020904]⟩,⟨2,0x44aab0d90676e9ed4a2f4,0x2111011000011,[.raw 2 0x3575ff5 15 0x1380131012c0125020b020b013002]⟩,⟨2,0x16b587e9a85d403ee42c0,0x111011020011,[.raw 2 0x3575ff5 34 0x2f73802de32102b012605ee23141e01a01d0a1b0a1a01961801aa0d06a017013002]⟩,⟨2,0x8de7daa63b1a04b688bec,0x2000100111100,[.raw 2 0x3fdf55f 15 0x1300201380131012c0125020b020b]⟩,⟨2,0x576ec36d07d723040222c,0x1000100121100,[.raw 2 0x1fdf75f 34 0x1300202f73802de32102b012605ee23141e01a01d0a1b0a1a01961801aa0d06a017]⟩,⟨2,0x73fac763d902d92fa6968,0x110011000211,[.raw 2 0x35f5ff5 10 0x133020b040130020904]⟩,⟨2,0x17aa54943420425298ba0,0x2110011000011,[.raw 2 0x35f5ff5 10 0x135020b040130020904]⟩,⟨2,0xbb6dbe8e7e9f18149dec,0x2010011000011,[.raw 2 0x3df5ff5 10 0x135020130020b020906]⟩,⟨2,0x3c09a8c97ed8e0a10eec0,0x1001001010021,[.raw 2 0x1f7ddfd 8 0x131020127020b04]⟩,⟨2,0xe8ee6222df3a8d7a0aeb4,0x1101001010021,[.raw 2 0x177ddfd 8 0x131020b04012702]⟩,⟨2,0x4daf7b34663b02a551f7c,0x1001001020011,[.raw 2 0x1f7dff5 33 0x1310202933819360293320d2b032604d8226e20141e0a1d0a1a6e18780f04f119]⟩,⟨2,0xba574098d6dc75e3e3d8,0x1001001211001,[.raw 2 0x1f7dd7d 12 0x1380130012e060132022204]⟩,⟨2,0x32a153acb058b97202dc4,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0xc7230cce9ffa69b104724,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x12cc4fda7225abfd63688,0x1001002111001,[.raw 2 0x1f7f57d 10 0x1380130012e06013202]⟩,⟨2,0x10b4128532e8a4b86a598,0x2010010001111,[.raw 2 0x3df7f55 12 0x1380130012c060137020b04]⟩,⟨2,0x76fa7ea9b3ce37cdc42cc,0x1010010000121,[.raw 2 0x1df7fdd 6 0x12c02013402]⟩,⟨2,0x545020c84d5ae88d9e38,0x110012000111,[.raw 2 0x35f7fd5 8 0x133020b04012d02]⟩,⟨2,0xde0ef06a0209cbb1fd2c,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,0x146455b8b44e1d4ed1e94,0x1001000110021,[.raw 2 0x1f7f5fd 12 0x13102220401380132013006]⟩,⟨2,0x18a06d56ca7a2449ab368,0x10110121100,[.raw 2 0x3dd775f 13 0x12b1927012619070131020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t720.length) := [(0x341f76b7be02b30da575a,11,43),(0x9bfbea7b884792ded018,13,13),(0x118ce2270e110d6e54a050,13,35),(0x7c4769f00dc276eb6895c,13,44),(0x24a0ac62a91e77a425190,13,49),(0x6361f0e5e425993db24b8,13,56),(0x73a5cb1ca3a6aa3c6c96,15,43),(0x60b78de2268a44b84f688,16,16),(0x83ac5015dca58debbca20,16,34),(0x32bdec91399b7222ba514,16,43),(0x10819dcd1d28f4dba5108,17,43),(0xd600a9c932a2f21863220,17,52),(0x4373bb9d7cfe1272a1e90,18,24),(0x2f5932641807c4a970fe,18,43),(0x284f6e0c5731e95ecf40b4,18,52),(0xad8c477248d264b998288,20,20),(0xfb06c8f827f1a2025eae8,20,24),(0x399254a9e8bfc0e2f6ca0,20,56),(0x1968e9e8c8c5b27bd87d20,21,56),(0x18b17a7db7cba98704990,22,25),(0x1c647236c31f768843f8e0,22,34),(0x11a8c7694dca1fb7d76fc0,22,53),(0x98fc3e75e5f4bca9ca99c,22,56),(0x17da6f60807ebacc9f8920,23,34),(0x35963a9f5a6c11018e098,24,24),(0x6481dd8d2e5fb514fcf0,24,28),(0xb4a9771e108741b1da00,24,40),(0x1145b77aa75b4f75fd19c,24,43),(0x1659bd1088ffe5f02b5c4,24,45),(0x14049f6bad7781f7bebd8,25,29),(0x1f77ee616ff38de161ba5c,26,49),(0x4672757a10c70b901eb10,27,30),(0x8ec2c67d4f20599c410,27,31),(0x2128e7f8e8075cb31a70,27,32),(0x58f7873b013884029356c,27,39),(0xc828ed59a1326228eb8c,27,51),(0xc4c603a231f1f5a93d574,27,53),(0xf8567d06c80163d36dc80,27,55),(0x153e4411a26a25a2cad550,28,50),(0x1b014aae2feb9cc53d2510,28,51),(0x34f1065e87f496a48f718,28,53),(0x733b5c1d8630759c89d14,28,55),(0xca5dc3d89d885882b908,29,29),(0x4dfeb8d388f636606cb80,29,31),(0x1a25aa2e40a22c5a43980,29,43),(0x63d65ffcf9c1bf21aba1c,29,47),(0x379fe2cfcaba0f17e704c,29,49),(0x7051aa36943ae3bbffe54,29,50),(0x1d995fd87f71a40119688,29,51),(0xd4a9a7bfd2ffc9e38e31c,30,56),(0x71b4165a079c3d4c69924,31,56),(0x670848085dfb0d4dc294,32,42),(0x2fe64fea9de2166198e200,33,34),(0x257b13be4f2f7d0ba2c9b0,33,56),(0x66741fb2a87c3c77152f4,34,40),(0x2370274b0368418e0d23c,34,42),(0x2d3d6b47fbbd815d06df0,35,41),(0x30d461cf97a583bc9ec38,39,42),(0x7971a3b6d583bf4e5e23,40,43),(0x890bc45fa1e963671c02,40,51),(0x47e5f10e073b21a2883e6,40,56),(0x2ae81a5d11537ade0666a,41,49),(0x1ec432d9b1062a73157d6,41,56),(0x8425bfccbafec1eed4f8,42,55),(0x10e8e3a7aee1ea8cfbc02,43,44),(0x342e93dbce95f748b3d,43,48),(0x481c5779c8c279e608fc2,43,49),(0x21bf0e5ddb2db8ad0116,43,50),(0x1274984441e09f283189c,43,55),(0x14299b9262ca3b7417a3c,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t720 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N720

namespace W113Vega13.C08.N722
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t722
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t722.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x7270835,0x1000100111200,[.raw 2 0x1fdf57f 10 0x130020133020b020906]⟩,⟨2,0x9f5dfe,0x1000100121100,[.raw 2 0x1fdf75f 8 0x130020139020704]⟩,⟨2,0x96d5bc9,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1300209040133020b04]⟩,⟨2,0x7006cf7,0x1101001010021,[.raw 2 0x177ddfd 8 0x131020b04012702]⟩,⟨2,0x2048656,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x12e020132020304]⟩,⟨2,0xb7d39f,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x12e020127020b04]⟩,⟨2,0x44f4f56,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0x80dcdc3,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x12a2827,0x2010010001111,[.raw 2 0x3df7f55 10 0x12c0203040137020b04]⟩,⟨2,0xb376e9,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x192639f,0x111001020011,[.raw 2 0x357dff5 21 0x1390214350f30012b081e1018021102101e0b2811]⟩,⟨2,0x45036ad,0x111011020011,[.raw 2 0x3575ff5 8 0x139020704013002]⟩,⟨2,0x3312089,0x1000110121100,[.raw 2 0x1fd775f 21 0x14350f30012b081e1018021102101e0b2811013902]⟩,⟨2,0x16e989c,0x2000100111100,[.raw 2 0x3fdf55f 10 0x130020135020b020906]⟩,⟨2,0x278c921,0x1001001020011,[.raw 2 0x1f7dff5 13 0x13102012b19270126320b1909]⟩,⟨2,0x16fc5a6,0x1001001010021,[.raw 2 0x1f7ddfd 8 0x131020127020b04]⟩,⟨2,0x3e6875b,0x110112000110,[.raw 2 0x35d7fd7 8 0x13202012e020304]⟩,⟨2,0x1e1b5e,0x110112001110,[.raw 2 0x35d7f57 8 0x132020304012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t722.length) := [(0xa1358,0,0),(0x142b4f,0,1),(0x142b3f,0,2),(0x14279d,0,3),(0x142727,0,4),(0x1426e8,0,5),(0x142724,0,6),(0x1427a2,0,7),(0x1426e0,0,8),(0x142791,0,9),(0x142876,0,10),(0x1427b3,0,11),(0x14287e,0,12),(0xa1374,1,1),(0x142654,1,2),(0x1427e6,1,3),(0x142af8,1,4),(0x1427c5,1,5),(0x142799,1,6),(0x142819,1,7),(0x1427d5,1,8),(0x142798,1,9),(0x1427ed,1,10),(0x1427c0,1,11),(0x1427d9,1,12),(0xa138d,2,2),(0x1427d1,2,3),(0x142b2b,2,4),(0x14280f,2,5),(0x1427b8,2,6),(0x1427a9,2,7),(0x1427f7,2,8),(0x1427c4,2,9),(0x1427a5,2,10),(0x1427dc,2,11),(0x142740,2,12),(0xa145e,3,3),(0x1427b0,3,4),(0x1428af,3,5),(0x1428b6,3,6),(0x1428b4,3,7),(0x1428c5,3,8),(0x1428c4,3,9),(0x1428bc,3,10),(0x32102cb2,3,11),(0x1428c0,3,12),(0x10dc056e,3,14),(0x8723e9b,3,15),(0x3681d20f,3,16),(0xef10fa0,3,17),(0x2e660ef5,3,18),(0x619a4b72,3,47),(0x1b7668fe,3,53),(0x2e96f664,3,56),(0xa1301,4,4),(0x1428d8,4,5),(0x1428b7,4,6),(0x1427b8,4,7),(0x14289f,4,8),(0x1427c3,4,9),(0x1426bb,4,10),(0x14276a,4,11),(0x142674,4,12),(0xa13ed,5,5),(0x1427db,5,6),(0x142853,5,7),(0x1427f0,5,8),(0x1428ad,5,9),(0x142924,5,10),(0x1428ee,5,11),(0x142a11,5,12),(0xa1404,6,6),(0x142858,6,7),(0x1427e6,6,8),(0x1428ad,6,9),(0x142910,6,10),(0x1428f2,6,11),(0x1429f5,6,12),(0xa1477,7,7),(0x142878,7,8),(0x14289f,7,9),(0x14293c,7,10),(0x1428a7,7,11),(0x142911,7,12),(0xa1412,8,8),(0x14289e,8,9),(0x14292c,8,10),(0x1428e9,8,11),(0x1429e6,8,12),(0xa146b,9,9),(0x1428d7,9,10),(0x1428de,9,11),(0x1428ef,9,12),(0x4967ecdb,9,24),(0x7de2b4b7,9,34),(0xd8cc0e8a,9,35),(0x76f2114f,9,39),(0x4498323a,9,49),(0xb4c2e842,9,53),(0x590e0e1d,9,55),(0x284813d,9,56),(0xa1469,10,10),(0x142863,10,11),(0x1427be,10,12),(0xa1460,11,11),(0x14286b,11,12),(0xfa6ec58,11,28),(0xaa9fe0bb,11,34),(0xf90ea0,11,43),(0x7eb94e9d,11,51),(0x32d11bc9,11,53),(0xa1386,12,12),(0x1eb10428,13,34),(0x195b9310,14,34),(0x41061d26,16,35),(0x1058a1d,16,43),(0x52ab577,17,34),(0x128c18ea,18,35),(0x1929884,18,52),(0x2034c453,18,57),(0xe7ebf00,20,35),(0x127369d,22,34),(0x2dddfa5,24,24),(0xe337b7e,24,34),(0x1605edaa,24,45),(0xf1315cb,24,49),(0x955edc,24,55),(0xddcc2b9,28,52),(0x32f5b60,28,54),(0x920fb7,29,31),(0x1df5af,29,43),(0x14d41fa,29,51),(0x6d66349,29,54),(0x2a230b,34,38),(0x238545b,34,43),(0x289eca25,34,48),(0x28347a37,34,49),(0x3c9add5c,34,56),(0x1d33ddf,34,57),(0x3162016,35,40),(0x6f60aeb8,35,49),(0x419ef1eb,35,53),(0x3a69b0,40,43),(0x353c82,40,49),(0x9c4058,40,51),(0x2dac557,43,45),(0x1d819d5,43,48),(0x10ebabc,43,49),(0x91ee96,43,53),(0xc0c18b6,44,53),(0x4ea2e1b,45,49),(0x1eae02c2,49,49),(0x50614063,49,57),(0x1aa990aa,51,53),(0x1c56b52,51,54),(0x514ad3e,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2560d30,![2,0,-1,0,-3,3,3,1,3,0,-2,-1,-4]),(7540,![20,1,-8,0,-31,28,28,9,27,3,-19,-7,-40]),(0x1538617b,![1,2,0,0,-2,-1,-1,2,-1,0,4,-2,-1]),(0x5219e,![11,15,2,0,-17,-11,-13,16,-5,-1,40,-16,-14]),(0x7fd98bd,![1,0,-1,0,2,-2,-2,1,-2,0,-1,0,4]),(0x77a6e,![11,40,-31,0,-34,-2,-2,31,12,-6,15,-4,3]),(0x2787f,![40,-13,30,0,-21,-13,-13,9,-38,14,40,3,-13])]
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
theorem conclusion : AffineWireTree.Solves t722 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N722

namespace W113Vega13.C08.N723
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t723
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t723.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x249cb4682a6a2a667f0,0x2000100111100,[.raw 2 0x3fdf55f 10 0x130020135020b020906]⟩,⟨2,0x120a5bd29bf35759f16,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x138020133020b0209020308]⟩,⟨2,0xd2257ecacab1a72f02,0x1000100111200,[.raw 2 0x1fdf57f 10 0x130020133020b020906]⟩,⟨2,0x11a3c558522b4f59f34,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1300209040133020b04]⟩,⟨2,0xab7db40e49e5fa52c4,0x2001001010011,[.raw 2 0x3f7ddf5 10 0x131020139020b020a06]⟩,⟨2,0xf8e49a5a9a62261c48,0x1101001010021,[.raw 2 0x177ddfd 8 0x131020b04012702]⟩,⟨2,0x168ec8f19851cefbf50,0x1000210101100,[.raw 2 0x1ff775f 26 0x13902012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x279ca88b1370793044,0x1001210101100,[.raw 2 0x1f7775f 31 0x1390209040f35053405320531012b0a240620021f0c1d021306100a0b2d19]⟩,⟨2,0x2120314a0c8e586edb6,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x3c81b162f2421cf35c,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x707a06b549fbfa6248,0x2000110101100,[.raw 2 0x3fd775f 10 0x139020131020b020a06]⟩,⟨2,0x31d92800a855309720,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x12e020127020b04]⟩,⟨2,0x4cf4039e6c55473d72,0x2010010001111,[.raw 2 0x3df7f55 10 0x12c0203040137020b04]⟩,⟨2,0xf225e3483206708a74,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x12e020132020304]⟩,⟨2,0x140216e2b8927c966,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x137020133020b020306]⟩,⟨2,0x1f9b2fc7d1b726215a,0x1001102111000,[.raw 2 0x1f5f57f 8 0x12d020133020b04]⟩,⟨2,0x2303f8fcb30dce49ec,0x110012000111,[.raw 2 0x35f7fd5 8 0x133020b04012d02]⟩,⟨2,0x588faa9b0d9241224c,0x110201010011,[.raw 2 0x35fddf5 31 0xf35053405320531012b0a240620021f0c1d021306100a0b2d190139020904]⟩,⟨2,0x113ba18857279eea4c8,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t723.length) := [(0x48845bc7bb2390be924,3,13),(0xca3511e42276e7e9464,3,16),(0x20d94f3e2f413288e44,3,21),(0x734e0d7dccdb781e0b0,3,22),(0x3491db0d960141cc678,3,31),(0x8e96768069c16ee4d8,3,40),(0x3c54d200e0e608c57a,3,41),(0xe21f4f151bdcf8254c,3,42),(0x9d5a9e88289a5fa032,3,43),(0xc0b834ad7e8f9595bd8,9,20),(0x444becdea64f6f316d0,9,30),(0x948e6fdf1eb6c0e8a0,9,42),(0x8ba3de9cc27a4882b88,11,13),(0x366c6acd96e7666a80,11,18),(0x16cc37a56d4bbbbb178,11,43),(0xae7a44b6569c13f948c,13,35),(0xd3f170981c44cab76d4,14,35),(0x664f10419a6977cef18,16,34),(0x696404508c1369d471c,16,35),(0x1c0082b5b39201ce08,16,43),(0x2ce8ce1627aabc965b8,17,52),(0x2912a954531fd56a5c8,18,52),(0x28e48f7eb69be6f9c0,19,35),(0x9538e7667255c395e78,20,35),(0x843ece8f3bc32f2a7c,22,44),(0xb02cc5cd07938e9164c,23,35),(0xc2227f58d67ae63030,24,24),(0x3e12514f781deaa824,24,40),(0x6c8f646de1c4057c3d4,24,49),(0x2e7fadf340cbd1429e6,24,57),(0x12a462f715f4133ef70,26,53),(0x2d5885d2877f657640e,26,57),(0x23dda041c7a37020850,27,29),(0x123cd965fd036c282f8,27,52),(0x1abdf27da138c48b560,28,39),(0xd6c37af24a5b3117dc,28,50),(0x1ff59810837b418e654,28,51),(0x1e9d0c5eedee37b739c,28,52),(0x1321d7cb58be8d7630,29,29),(0x4acd38b1d1906e017e8,29,34),(0x60c7903e08867ea4430,29,39),(0x2333caa42a3a0320e8,29,43),(0x6fed62db70b94735054,29,51),(0x989df602e095ee52f0,29,56),(0x3d009bdf5f30e0ab346,30,57),(0x82ad6ce19618b19b30,31,31),(0xe8e9bb7957c96786fc,31,51),(0x22334c17d63b163f210,32,34),(0x1050920994b41517f70,32,52),(0x13a2123683c18ccc34c,34,43),(0x144dc31c266caf116cf4,34,56),(0xdcf5d21b1bf21f95c2,35,42),(0xc8ff42de7e6be94c514,35,53),(0x25922e582b7f219dbc,38,49),(0xe2d629e5024d87f87b,38,57),(0x95e269e4812bbcdb922,39,57),(0xbc2e8e221ce45a2b4,40,43),(0x4421950dd71130b22c,40,49),(0xf501a38a2880c06caa,43,45),(0x28bfc35f0d43f2dfe0,43,48),(0x217360590a86c86782,43,49),(0x5454f220921c88ab66,43,52),(0x66563198c1417dd88e,43,57),(0x4a1e4d5f7eca432efda,44,53),(0xa7d1f19aa0a623e43c,46,49),(0x25e8dde172216c325be,46,52),(0x9046a89b426e8e29572,49,49),(0x1794b890215731dc27a3,50,57),(0x15ff85afd687fb087b0,51,53),(0x8a3444b96828b2797d4,52,52),(0x2cdad1071c31b06943c,52,57),(0x5474f335c982e10de9c,53,54)]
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
theorem conclusion : AffineWireTree.Solves t723 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N723

namespace W113Vega13.C08.N724
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t724
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t724.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1e0e75145340,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1300209040133020b04]⟩,⟨2,0xc8fd31d65c0,0x1000100111200,[.raw 2 0x1fdf57f 10 0x130020133020b020906]⟩,⟨2,0xd2fb8452fc0,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x12e020132020304]⟩,⟨2,0x2a68781ca3c0,0x1101001010021,[.raw 2 0x177ddfd 8 0x131020b04012702]⟩,⟨2,0xb31538fe110,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x70f34f8c1a0,0x2000100111100,[.raw 2 0x3fdf55f 10 0x130020135020b020906]⟩,⟨2,0x29b4d5d59c0,0x10110201110,[.raw 2 0x3dd7f57 28 0x1270203f436152b0a2a012604a6230a1301d2126e0e07e80b089a13]⟩,⟨2,0x2a7a6d7c88,0x110110200110,[.raw 2 0x35d7fd7 30 0x13202220404bf3619310b2b01280a20781f0a1a7816781204a60304d815]⟩,⟨2,0x565075a6ea8,0x110112001110,[.raw 2 0x35d7f57 8 0x132020304012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t724.length) := [(0xa4d6755a76ac,3,13),(0x9b6ed49900c8,3,14),(0x2917e35dcab8,3,20),(0x100a076f241e0,3,24),(0x93131b9abf70,3,29),(0xb9cb944d74,3,38),(0x1c4d3a27a020,3,40),(0x4df4e98c950,3,43),(0x2045c3fe5c47c,3,44),(0x2e2f86c5227be,3,48),(0x30cb5431df0bc,3,49),(0x450810d9d278,9,16),(0xba33e9e9e5f8,9,18),(0x11e58d3a8b24,9,19),(0x5a2e9371b7d8,9,20),(0x41b0d7de5ae8,9,21),(0x1e412c2a1940,9,32),(0x11896cf378a,9,38),(0x892772e0fb0,9,41),(0xfc122686e86,9,45),(0x101c9524540c,11,11),(0x116c72cc9c3f8,11,16),(0x18e68cc81adc,11,18),(0x341100788bc0,11,24),(0xfff26b3f80e,11,40),(0x31bf417473f8,11,43),(0x7aee54d655de,11,48),(0x2864491603b2e,11,49),(0x2e2344e097cfe,11,54),(0x4105b142195c,16,34),(0x43144c76670,16,43),(0x2cd536cfb312,16,54),(0x2d6d9c4aa880,17,34),(0x1deb8b8463d8,18,35),(0x86bfda40501c,18,39),(0xa9f7dcca094,18,43),(0x414378a40450,18,50),(0x9eb1e5533a0,18,52),(0x4df1f85be61c,18,54),(0x42d20f7be2dc,20,34),(0x4957320ced4c,22,34),(0x2e57b4a512c2,22,54),(0x1dc50d266450,24,24),(0x35e456529420,24,29),(0x9e183df4f30,24,39),(0x5d5b8723e38,24,43),(0xa3f711fa263c,24,44),(0xc392abb5ed0,24,50),(0xd24c3373580,24,52),(0xe05c0bf76b18,24,54),(0x1bda32ea920,27,52),(0x181f492c2fd0,29,29),(0x1808733a0e10,29,39),(0x6709fbac3d8,29,43),(0x97d47ae67a1c,29,44),(0xd24c3373580,29,49),(0xd3b56dee830,29,50),(0xb786003d1268,29,54),(0x9354f6590ea,34,38),(0xb14cfd61ffb6,34,44),(0x54e9341fa348,34,48),(0xdec8b86a6b1a,34,49),(0x12dd0379c5a78,34,53),(0x178c40eac520,35,49),(0x11aadc2a1b90,39,53),(0x408b08e258,40,43),(0x27691489bbc,40,44),(0x67cc8c68128,40,54),(0x8e56d803cba,43,44),(0x54faa6f2f08,43,49),(0x9d46c56abf1,43,54),(0x12efe7c93b78c,44,44),(0x45a44c4c3a0c,44,49),(0x7c12a73ef2c,44,53),(0x1947fcabfaac9,44,54),(0x1784e64c53d8,48,54),(0x119a67c08bff0,49,54),(0x78ffd8ec2d80,51,53),(0xe8435b4b3c14,54,54)]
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
theorem conclusion : AffineWireTree.Solves t724 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N724

namespace W113Vega13.C08.N727
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t727
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t727.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2bbd0b7e7ea185115e4ec,0x2001100111000,[.raw 2 0x3f5f57f 25 0x1350205340a310a2c05250a240a230220041f040e140b1415]⟩,⟨2,0x2f306984829b9f4360f06,0x1001200111000,[.raw 2 0x1f7f57f 24 0x1350203c232122b172a05290526322101e61f321a088111]⟩,⟨2,0x8e64384a3f797c786ae28,0x1001100211000,[.raw 2 0x1f5fd7f 29 0x13502492b242a02290dd623142005e41e141a0a160a1202fc0e0ea115]⟩,⟨2,0x8ef3164244605f5a43b78,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x12e020132020304]⟩,⟨2,0x24799edc406a429a20d6e,0x1001001010021,[.raw 2 0x1f7ddfd 8 0x131020127020b04]⟩,⟨2,0x4dc303530201472316aec,0x1101001010021,[.raw 2 0x177ddfd 8 0x131020b04012702]⟩,⟨2,0x118aea2c44bba93e61f04,0x1001000110021,[.raw 2 0x1f7f5fd 10 0x1310222040132020304]⟩,⟨2,0x5c1435c21b70a96d622ea,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x9a081db085cb9d0115a8,0x2010010001111,[.raw 2 0x3df7f55 12 0x12c02030401330132012e06]⟩,⟨2,0x8ba524014f7ae08711fc,0x110110200110,[.raw 2 0x35d7fd7 10 0x132022204012e020304]⟩,⟨2,0xa4a2076960e8dedb1502,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,0x2275b13ed119466aeb924,0x10110101120,[.raw 2 0x3dd775f 8 0x127020131020b04]⟩,⟨2,0x920844106f2c1266f2ab4,0x1000010121100,[.raw 2 0x1ff775f 26 0x13402012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x2755860026209d64b220,0x2010011000111,[.raw 2 0x3df5fd5 8 0x12c020604013302]⟩,⟨2,0x1dc651b21c7f64625920,0x110211000110,[.raw 2 0x35f5fd7 21 0x1320202ac35092b042a281f28160a14321202c50f]⟩,⟨2,0xd311e8f11fa1852f61d2,0x110011200111,[.raw 2 0x35f5fd5 29 0x492b242a02290dd623142005e41e141a0a160a1202fc0e0ea115013502]⟩,⟨2,0xa8cffb25f9646db559b8,0x110211001110,[.raw 2 0x35f5f57 13 0x1320203041935012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t727.length) := [(0x363a8109e64b115c0b99c,3,33),(0x2020263bfcf03bd17a886,3,40),(0xa7bb13303bfeee1f7e38,7,40),(0x5516eaab47f982a1b54c,9,38),(0x426206b43e8d22920a84a,9,42),(0x9a8cdee04add639e717d0,13,14),(0x58135897f849ca4630be8,13,22),(0x14f76266077fddc3efc70,13,33),(0x8d26369a5abdf400487c4,13,35),(0x5013837d935d45a12111a,13,49),(0x17155e2175713e08e0a0,13,51),(0x8ee7a062b6bd68f777f8,14,43),(0x25595da686d4f0dda0904,16,22),(0x13872d935b7060bd0ac5e,16,43),(0x2d2d0218bae558b3ba3e4,16,44),(0x37ee552074c09759ad48c,16,51),(0x15218bd1944f71d958ccea,17,52),(0x1b411047691f64eec3f2,18,43),(0x238ac6fd02c0835da1f84,18,52),(0x11d7db25a2baa403a78ac,19,29),(0x208511d34833372a779018,19,35),(0x26201f59691ba0f9c2f8c,19,49),(0x9153aa3218291edcd0aae,19,51),(0x8d736e83f44a911b8334,19,53),(0x4c78502def87cae996604,20,22),(0x249e52e0bfd9f609ba74,20,43),(0x7fbaff22549fee0f8ff4,22,22),(0x68038841fe8e77da91374,22,32),(0x4c708b1d4c9375b1f96c,22,33),(0xd7cf47c061004faff8cea,22,44),(0x1e9a815f38ab9bb5f4bf4,22,52),(0xd71b9f3ebebab622319c,24,32),(0x1ce99af11b740fcf2f84,24,40),(0x7a45c8dbe4dc97eac8a66,24,46),(0xb106bcc33723e161d734,26,32),(0x144295cc5067aec2cd314c,26,35),(0xcd5e33f51ab6204d03a32,26,49),(0x17a2b97e5ba061f52752aa,26,52),(0x1359742802560606d7c90,27,30),(0x133e3a541e4537c5e9378,27,46),(0x97a1215257965690fea48,27,50),(0x5d684eac353efd6fb2ee8,27,52),(0xd7d545d00334260f7cfbc,28,49),(0x134aeb6e30f0a84b30468,29,29),(0x92031f4a1bf626406058c,29,32),(0x6efcfe6ac6d53e2df50,29,41),(0x1400df3cb87d1e7a5376,29,43),(0xeb00538efafa62cf47e1e,29,49),(0xf4671d47c0c99601477ec,30,31),(0x47a4d1f94d1d32d270e0,31,31),(0x117f630d140d0d030e10a,31,39),(0x4ac144d8bf99c8d6824c,31,40),(0x8d7d26751e823452044c,31,43),(0x24e4bbb6875ac510dd0ee,31,52),(0x7bed95708753e8701b50,32,44),(0x7a5188b0a6db4aa392f2,33,43),(0x85982f08b103071e56d4,33,44),(0xb9e35f4eb8743a9c747da,33,51),(0x5668fb6fec891c7ffff0,34,38),(0x249b5132a0d7e9d3c8ae,34,42),(0x4e27d2ae7e8a341af2442,35,38),(0x23e1914989ac3edeb6b92,35,41),(0x3ea136e2339fedec2b33a,35,42),(0x1aa90c1670e54f08b3b9e,38,52),(0xecbcadde10d581814091,39,40),(0x33b54475f6a7790fcf8c,40,43),(0x7d64ed341c5728e34bd6,40,51),(0x388b37b028b54e705c,41,43),(0x17307a908eb968974679,41,51),(0x1aa9a787b6dd2c2b41580,41,53),(0x3b0f5d1172a243ee044,42,43),(0x271018797c32ff8571ded,42,53),(0x8aae7719350db5707e7c,43,44),(0x263569ebaf5732b1895e9,43,49)]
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
theorem conclusion : AffineWireTree.Solves t727 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N727

namespace W113Vega13.C08.N728
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t728
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t728.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1b4eb,0x1001100111200,[.raw 2 0x1f5f57f 8 0x130020904013502]⟩,⟨2,64040,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x12e020132020304]⟩,⟨2,52371,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0x25790,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020135020904]⟩,⟨2,0x233f0,0x1101001010021,[.raw 2 0x177ddfd 8 0x131020b04012702]⟩,⟨2,0x1d5e5,0x1001001010021,[.raw 2 0x1f7ddfd 8 0x131020127020b04]⟩,⟨2,0x20b2c,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,9380,0x2010010001111,[.raw 2 0x3df7f55 12 0x12c02030401330132012e06]⟩,⟨2,6055,0x110110200110,[.raw 2 0x35d7fd7 10 0x132022204012e020304]⟩,⟨2,0x1b1ca,0x1000010121100,[.raw 2 0x1ff775f 26 0x13402012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,13478,0x110012000111,[.raw 2 0x35f7fd5 6 0x13502012d02]⟩,⟨2,31812,0x110112000110,[.raw 2 0x35d7fd7 8 0x13202012e020304]⟩,⟨2,47881,0x110112001110,[.raw 2 0x35d7f57 8 0x132020304012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t728.length) := [(3117,0,0),(5864,0,1),(5912,0,2),(6026,0,3),(6178,0,4),(5992,0,5),(6012,0,6),(6119,0,7),(5890,0,8),(5985,0,9),(6299,0,10),(5859,0,11),(6114,0,12),(3141,1,1),(5888,1,2),(6036,1,3),(6068,1,4),(5966,1,5),(5856,1,6),(5815,1,7),(6072,1,8),(6173,1,9),(6705,1,10),(5999,1,11),(6126,1,12),(3000,2,2),(6080,2,3),(6100,2,4),(6019,2,5),(5911,2,6),(6103,2,7),(5970,2,8),(6053,2,9),(6493,2,10),(5831,2,11),(6228,2,12),(0xeb45e,2,51),(3036,3,3),(6063,3,4),(6074,3,5),(6026,3,6),(6036,3,7),(6036,3,8),(6049,3,9),(6037,3,10),(6051,3,11),(6045,3,12),(0x299a5,3,13),(0x19633,3,15),(0x18ac2,3,21),(0x4741b,3,26),(0x81b24,3,33),(0x19e03,3,40),(52235,3,41),(9818,3,43),(0x11f80a,3,52),(0x282a95,3,53),(2958,4,4),(6017,4,5),(6178,4,6),(6175,4,7),(6079,4,8),(5985,4,9),(5857,4,10),(6179,4,11),(5954,4,12),(3318,5,5),(5982,5,6),(6024,5,7),(5330,5,8),(6036,5,9),(6235,5,10),(6084,5,11),(6158,5,12),(3001,6,6),(6044,6,7),(6053,6,8),(6073,6,9),(6285,6,10),(5865,6,11),(6185,6,12),(3091,7,7),(5977,7,8),(5982,7,9),(5914,7,10),(5882,7,11),(6095,7,12),(51076,7,32),(0x14665a,7,46),(3439,8,8),(6144,8,9),(6283,8,10),(5846,8,11),(6117,8,12),(3038,9,9),(6010,9,10),(6144,9,11),(5987,9,12),(0x89ddc,9,20),(0x629f2,9,37),(0x3e145a,9,44),(0x446e9a,9,45),(78928,9,49),(0xba59c,9,51),(0x136c41,9,52),(2330,10,10),(6798,10,11),(5483,10,12),(0xe1f53,10,49),(2903,11,11),(6273,11,12),(2931,12,12),(0x49843,14,35),(0x1e650,20,49),(37491,22,35),(0x3acfa,22,39),(32559,24,50),(41929,24,52),(67189,26,51),(49746,28,34),(69509,29,34),(0x47657,29,44),(0xcb29c,29,46),(0x394ff,29,48),(0x3f46f,29,51),(0x2dc39,31,35),(18264,31,43),(66310,32,34),(26522,32,35),(33931,32,39),(21898,32,43),(0x33b6c,33,51),(0x1dbb2,34,40),(0x6cdc8,34,51),(0x6abc8,35,35),(0x1dc08,35,42),(0x11b431,35,44),(0xf8584,35,48),(0x29cc8f,35,49),(0x1e27c3,35,51),(1648,36,43),(47534,37,43),(1087,38,52),(0x316e4,39,44),(0x2c603,39,46),(0x65424,39,48),(1205,40,43),(572,40,44),(12808,40,49),(43589,43,44),(0x21faf,43,49),(3409,43,50),(73603,43,51),(0x18e0be,44,44),(0xfdee2,44,51),(0xd8015,44,52),(0x43c10,45,49),(0x16600d,46,52),(0x80c45,48,51),(0x7dd23,48,52),(0x56f10,49,49),(0x1606e1,49,51),(0x1f3d7,49,52),(0x89d0f,51,51),(0xe471e,51,52),(0xdc527,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(555,![8,13,13,0,-7,5,8,1,6,-3,-40,19,-15]),(397,![8,-40,4,0,7,-7,9,25,3,-9,-21,-19,9]),(395,![5,-6,1,0,0,33,-2,2,-40,-3,-2,4,3])]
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
theorem conclusion : AffineWireTree.Solves t728 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N728

namespace W113Vega13.C08.N729
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t729
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t729.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x922e8fe,0x1000200111100,[.raw 2 0x1fff55f 8 0x130020134020704]⟩,⟨2,0x49051b1,0x1101001010021,[.raw 2 0x177ddfd 8 0x131020b04012702]⟩,⟨2,0x47c488b,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0x2fefe64,0x1001001010021,[.raw 2 0x1f7ddfd 8 0x131020127020b04]⟩,⟨2,0x106106f,0x1001001011021,[.raw 2 0x1f7dd7d 10 0x1310203040132022204]⟩,⟨2,0xd893d3,0x1001002111001,[.raw 2 0x1f7f57d 8 0x12e020304013202]⟩,⟨2,0x5c051c0,0x1001001020011,[.raw 2 0x1f7dff5 13 0x13102012b19270126320b1909]⟩,⟨2,0x18b33df,0x2101101111000,[.raw 2 0x375d57f 8 0x133020604012c02]⟩,⟨2,0x9bea90e,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c020133020604]⟩,⟨2,0x178a3ee,0x111211000011,[.raw 2 0x3575ff5 8 0x134020704013002]⟩,⟨2,0x4985abd,0x2101101110000,[.raw 2 0x375d5ff 12 0x1330132012e06012c020304]⟩,⟨2,0x9f240d,0x2010010001111,[.raw 2 0x3df7f55 12 0x12c02030401330132012e06]⟩,⟨2,0x7f66a4,0x110110200110,[.raw 2 0x35d7fd7 10 0x132022204012e020304]⟩,⟨2,0x3103879,0x110112000110,[.raw 2 0x35d7fd7 8 0x13202012e020304]⟩,⟨2,0x236f59a,0x110112001110,[.raw 2 0x35d7f57 8 0x132020304012e02]⟩,⟨2,0x70cbe05,0x1000210111100,[.raw 2 0x1ff755f 8 0x130020704013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t729.length) := [(0x80e46,0,0),(0x101287,0,1),(0x101437,0,2),(0x101625,0,3),(0x1018c8,0,4),(0x101248,0,5),(0x101815,0,6),(0x10173b,0,7),(0x101239,0,8),(0x100ef3,0,9),(0x101857,0,10),(0x1017f7,0,11),(0x101202,0,12),(0x80d60,1,1),(0x101852,1,2),(0x101613,1,3),(0x100f03,1,4),(0x1015d0,1,5),(0x10172a,1,6),(0x1019a2,1,7),(0x1015c7,1,8),(0x101948,1,9),(0x101864,1,10),(0x10124a,1,11),(0x1014e7,1,12),(0x80bb0,2,2),(0x10160b,2,3),(0x1011f9,2,4),(0x10156a,2,5),(0x101912,2,6),(0x101882,2,7),(0x101515,2,8),(0x1015ac,2,9),(0x101708,2,10),(0x1014d2,2,11),(0x101317,2,12),(0x80aa4,3,3),(0x10162a,3,4),(0x10154b,3,5),(0x10151d,3,6),(0x101553,3,7),(0x101541,3,8),(0x101546,3,9),(0x101530,3,10),(0x10152d,3,11),(0x10154c,3,12),(0x2fc43592,3,13),(0x1152bd9f,3,22),(0x1c16ec1,3,28),(0x3cb5d644,3,39),(0x1c07a9a,3,40),(0x78bb8c0,3,43),(0x102a34aa,3,51),(0x20c8a42e,3,52),(0x80dcf,4,4),(0x1014d1,4,5),(0x101399,4,6),(0x1013a9,4,7),(0x101502,4,8),(0x1010a3,4,9),(0x101525,4,10),(0x101a6b,4,11),(0x101886,4,12),(0x80c55,5,5),(0x101512,5,6),(0x101275,5,7),(0x1018e8,5,8),(0x101a4e,5,9),(0x10133c,5,10),(0x10146d,5,11),(0x1016b4,5,12),(0x80ad3,6,6),(0x1011d6,6,7),(0x10154b,6,8),(0x10162e,6,9),(0x101744,6,10),(0x1011ba,6,11),(0x1012ad,6,12),(0x80e4e,7,7),(0x101248,7,8),(0x101650,7,9),(0x1018c6,7,10),(0x100f4e,7,11),(0x101727,7,12),(0x80c7d,8,8),(0x101a4f,8,9),(0x10131f,8,10),(0x1014a0,8,11),(0x1016cb,8,12),(0x81086,9,9),(0x1013de,9,10),(0x101046,9,11),(0x10170b,9,12),(0x12a9b158,9,30),(0x1f305e05,9,35),(0x3e6093f,9,40),(0x22578c09,9,44),(0x35395084,9,45),(0x1b489eeb,9,49),(0x4b47bc97,9,50),(0x80b77,10,10),(0x10142c,10,11),(0x101233,10,12),(0x80d77,11,11),(0x101845,11,12),(0x80d18,12,12),(0x19693f04,13,35),(0x40d302f,13,49),(0x1db4886,14,49),(0xfd3df89,18,51),(0x739e2a4,19,35),(0x8edc0c4,20,35),(0x889ab87,22,35),(0xff42d5,22,49),(0x14fc1fd3,23,35),(0x115a748,24,40),(0x1834fbf3,24,44),(0x152814b,24,45),(0x253a591,24,49),(0x9589b8f,26,49),(0xb75569d,29,46),(0x26ff9de,29,52),(0x9ec2c33,30,51),(0x1d280451,31,51),(0xc24535b,32,44),(0x1095c81,32,46),(0x56f97de,32,52),(0x1a7af35,35,40),(0x124b54a,35,41),(0x41343fd,35,43),(0x99c0c6e9,35,44),(0x16052074,35,49),(0x688d7590,35,51),(0x5ff36b6a,35,52),(0x2e926ce,37,43),(0x44f701,38,44),(0x11ecbec,39,40),(0xbdbe5,39,43),(0x2fa4527c,39,44),(0x2265c65c,39,46),(0x3d9512,40,43),(0x1771759,40,50),(0x56f0df,43,44),(20039,43,45),(0x56112ab,43,49),(0x1c1fe39,43,50),(0x677e7d7,43,52),(0x1606955a,44,44),(0x1b5c9795,44,49),(0x531c833,46,50),(0x35dfeffa,46,51),(0x4d52f492,48,51),(0x217caf1d,49,49),(0x4074e4cd,49,51),(0x4c580115,50,52),(0x1941e281,51,52),(0x2495a567,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xbb494,![22,-15,-5,0,28,-20,-5,-1,-20,-40,2,33,-2]),(0x2c951ef,![0,1,1,0,0,-1,-4,1,-1,0,1,-1,2]),(79361,![1,11,10,0,-1,-14,-40,9,-14,2,14,-7,25]),(0x9a6ae,![8,-16,1,0,2,12,33,-40,12,-9,-9,10,-31]),(29614,![7,-7,21,0,-19,5,-25,-40,5,3,16,-30,19]),(0x1be1c1,![4,33,7,0,-40,-2,25,11,-2,33,27,-14,-28]),(0x10ee48,![36,5,9,0,1,-23,-3,5,-23,-40,19,-2,-13]),(0x399cfb,![9,6,3,0,-7,-5,-40,3,-5,0,17,-21,25]),(4899,![19,17,23,0,-12,-18,22,40,-18,-7,16,-38,-35])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t729 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N729

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve729 : AffineWireTree.Solves t729 goal := N729.conclusion
theorem solve728 : AffineWireTree.Solves t728 goal := N728.conclusion
theorem solve727 : AffineWireTree.Solves t727 goal := N727.conclusion
theorem solve726 : AffineWireTree.Solves t726 goal := AffineWireTree.combine t726 l726 goal solve727 solve728
theorem solve725 : AffineWireTree.Solves t725 goal := AffineWireTree.combine t725 l725 goal solve726 solve729
theorem solve724 : AffineWireTree.Solves t724 goal := N724.conclusion
theorem solve723 : AffineWireTree.Solves t723 goal := N723.conclusion
theorem solve722 : AffineWireTree.Solves t722 goal := N722.conclusion
theorem solve721 : AffineWireTree.Solves t721 goal := AffineWireTree.combine t721 l721 goal solve722 solve723
theorem solve720 : AffineWireTree.Solves t720 goal := N720.conclusion
theorem solve719 : AffineWireTree.Solves t719 goal := AffineWireTree.combine t719 l719 goal solve720 solve721
theorem solve718 : AffineWireTree.Solves t718 goal := N718.conclusion
theorem solve717 : AffineWireTree.Solves t717 goal := AffineWireTree.combine t717 l717 goal solve718 solve719
theorem solve716 : AffineWireTree.Solves t716 goal := AffineWireTree.combine t716 l716 goal solve717 solve724
theorem solve715 : AffineWireTree.Solves t715 goal := N715.conclusion
theorem solve714 : AffineWireTree.Solves t714 goal := N714.conclusion
theorem solve713 : AffineWireTree.Solves t713 goal := AffineWireTree.combine t713 l713 goal solve714 solve715
theorem solve712 : AffineWireTree.Solves t712 goal := AffineWireTree.combine t712 l712 goal solve713 solve716
theorem solve711 : AffineWireTree.Solves t711 goal := N711.conclusion
theorem solve710 : AffineWireTree.Solves t710 goal := N710.conclusion
theorem solve709 : AffineWireTree.Solves t709 goal := AffineWireTree.combine t709 l709 goal solve710 solve711
theorem solve708 : AffineWireTree.Solves t708 goal := N708.conclusion
theorem solve707 : AffineWireTree.Solves t707 goal := AffineWireTree.combine t707 l707 goal solve708 solve709
theorem solve706 : AffineWireTree.Solves t706 goal := N706.conclusion
theorem solve705 : AffineWireTree.Solves t705 goal := AffineWireTree.combine t705 l705 goal solve706 solve707
theorem solve704 : AffineWireTree.Solves t704 goal := AffineWireTree.combine t704 l704 goal solve705 solve712
theorem solve703 : AffineWireTree.Solves t703 goal := AffineWireTree.combine t703 l703 goal solve704 solve725
theorem solve702 : AffineWireTree.Solves t702 goal := N702.conclusion
theorem solve701 : AffineWireTree.Solves t701 goal := N701.conclusion
theorem solve700 : AffineWireTree.Solves t700 goal := AffineWireTree.combine t700 l700 goal solve701 solve702
theorem solve699 : AffineWireTree.Solves t699 goal := N699.conclusion
theorem solve698 : AffineWireTree.Solves t698 goal := AffineWireTree.combine t698 l698 goal solve699 solve700
theorem solve697 : AffineWireTree.Solves t697 goal := N697.conclusion
theorem solve696 : AffineWireTree.Solves t696 goal := N696.conclusion
theorem solve695 : AffineWireTree.Solves t695 goal := AffineWireTree.combine t695 l695 goal solve696 solve697
theorem solve694 : AffineWireTree.Solves t694 goal := AffineWireTree.combine t694 l694 goal solve695 solve698
theorem solve693 : AffineWireTree.Solves t693 goal := AffineWireTree.combine t693 l693 goal solve694 solve703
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
    have v692 : Valid t692 x := by
      refine push_valid 38 t644 ⟨negLinear l644, true⟩ x v644 ?_
      change 0 < evalLinear (negLinear l644) x
      rw [evalLinear_neg, e644]
      exact neg_pos.mpr (hneg 3779 (by decide))
    have e692 : evalLinear l692 x = signedMass w 4691 := eval_mask w 4691 l692 (by decide +kernel)
    have v693 : Valid t693 x := by
      refine push_valid 38 t692 ⟨l692, false⟩ x v692 ?_
      change 0 ≤ evalLinear l692 x
      rw [e692]
      exact hpos 4691 (by decide)
    exact solve693 x (fun j => hw.nonneg _) (weights_mass w hw) v693
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H2 := W113Vega13.PhysicalCase.solution
