import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H4_R1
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
def t1 := AffineClosure.positive t0 l0
def l1 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t3089 := AffineClosure.negative t1 l1
def l3089 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t5985 := AffineClosure.negative t3089 l3089
def l5985 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t7441 := AffineClosure.negative t5985 l5985
def l7441 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,1]
def t8427 := AffineClosure.negative t7441 l7441
def l8427 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t8607 := AffineClosure.negative t8427 l8427
def l8607 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,1,1,-1,1]
def t8608 := AffineClosure.positive t8607 l8607
def l8608 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,1]
def t8609 := AffineClosure.positive t8608 l8608
def l8609 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t8610 := AffineClosure.positive t8609 l8609
def l8610 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t8611 := AffineClosure.positive t8610 l8610
def t8612 := AffineClosure.negative t8610 l8610
def l8612 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t8613 := AffineClosure.positive t8612 l8612
def t8614 := AffineClosure.negative t8612 l8612
def l8614 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t8615 := AffineClosure.positive t8614 l8614
def t8616 := AffineClosure.negative t8614 l8614
def t8617 := AffineClosure.negative t8609 l8609
def l8617 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t8618 := AffineClosure.positive t8617 l8617
def l8618 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,-1]
def t8619 := AffineClosure.positive t8618 l8618
def l8619 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t8620 := AffineClosure.positive t8619 l8619
def l8620 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t8621 := AffineClosure.positive t8620 l8620
def l8621 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t8622 := AffineClosure.positive t8621 l8621
def l8622 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t8623 := AffineClosure.positive t8622 l8622
def t8624 := AffineClosure.negative t8622 l8622
def l8624 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t8625 := AffineClosure.positive t8624 l8624
def t8626 := AffineClosure.negative t8624 l8624
def t8627 := AffineClosure.negative t8621 l8621
def t8628 := AffineClosure.negative t8620 l8620
def l8628 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t8629 := AffineClosure.positive t8628 l8628
def t8630 := AffineClosure.negative t8628 l8628
def l8630 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t8631 := AffineClosure.positive t8630 l8630
def t8632 := AffineClosure.negative t8630 l8630
def t8633 := AffineClosure.negative t8619 l8619
def l8633 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t8634 := AffineClosure.positive t8633 l8633
def t8635 := AffineClosure.negative t8633 l8633
def t8636 := AffineClosure.negative t8618 l8618
def t8637 := AffineClosure.negative t8617 l8617
def l8637 : Linear 13 := ![-1,-1,-1,1,-1,1,-1,1,-1,1,-1,1,1]
def t8638 := AffineClosure.positive t8637 l8637
def l8638 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t8639 := AffineClosure.positive t8638 l8638
def l8639 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,1]
def t8640 := AffineClosure.positive t8639 l8639
def l8640 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t8641 := AffineClosure.positive t8640 l8640
def t8642 := AffineClosure.negative t8640 l8640
def t8643 := AffineClosure.negative t8639 l8639
def t8644 := AffineClosure.negative t8638 l8638
def t8645 := AffineClosure.negative t8637 l8637
def l8645 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t8646 := AffineClosure.positive t8645 l8645
def l8646 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t8647 := AffineClosure.positive t8646 l8646
def t8648 := AffineClosure.negative t8646 l8646
def t8649 := AffineClosure.negative t8645 l8645
def l8649 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,1]
def t8650 := AffineClosure.positive t8649 l8649
def l8650 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t8651 := AffineClosure.positive t8650 l8650
def t8652 := AffineClosure.negative t8650 l8650
def t8653 := AffineClosure.negative t8649 l8649
def l8653 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,1,-1]
def t8654 := AffineClosure.positive t8653 l8653
def l8654 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t8655 := AffineClosure.positive t8654 l8654
def l8655 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t8656 := AffineClosure.positive t8655 l8655
def l8656 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t8657 := AffineClosure.positive t8656 l8656
def t8658 := AffineClosure.negative t8656 l8656
def l8658 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,-1]
def t8659 := AffineClosure.positive t8658 l8658
def t8660 := AffineClosure.negative t8658 l8658
def t8661 := AffineClosure.negative t8655 l8655
def l8661 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t8662 := AffineClosure.positive t8661 l8661
def l8662 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t8663 := AffineClosure.positive t8662 l8662
def t8664 := AffineClosure.negative t8662 l8662
def l8664 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,1,-1,-1,1]
def t8665 := AffineClosure.positive t8664 l8664
def l8665 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t8666 := AffineClosure.positive t8665 l8665
def t8667 := AffineClosure.negative t8665 l8665
def t8668 := AffineClosure.negative t8664 l8664
def t8669 := AffineClosure.negative t8661 l8661
def t8670 := AffineClosure.negative t8654 l8654
def l8670 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t8671 := AffineClosure.positive t8670 l8670
def t8672 := AffineClosure.negative t8670 l8670
def t8673 := AffineClosure.negative t8653 l8653
def l8673 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t8674 := AffineClosure.positive t8673 l8673
def t8675 := AffineClosure.negative t8673 l8673
end W113Vega13.C00

namespace W113Vega13.C00.N8611
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8611
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8611.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1c9666c7a3817a4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x326e3e215542e0,0x1001010210001,[.raw 2 0x1f77dfd 23 0x12d020a32052f282e01270a210220021f021d10192813]⟩,⟨2,0x92f0b2fd4f913c,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1340224020306012c02]⟩,⟨2,0x11991af88803bd8,0x2001010110001,[.raw 2 0x3f775fd 6 0x12d02013202]⟩,⟨2,0x122ce7949888ebe,0x1001200111000,[.raw 2 0x1f7f57f 23 0x1330205340a2c052b1e240221021f021b0215020e1413]⟩,⟨2,0xb036fe2f523cce,0x1002100111000,[.raw 2 0x1fdf57f 19 0x13302052f052d052c02210220021b040e0f0f]⟩,⟨2,0x8f7ee4af997cb0,0x110101201110,[.raw 2 0x35ddf57 23 0xa32052f282e01270a210220021f021d10192813012d02]⟩,⟨2,0xe1272f67ddc4cc,0x1001020110100,[.raw 2 0x1f7f5df 10 0x13402012c0224020306]⟩,⟨2,0x79aedfd3c1f728,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x371cf7afde0920,0x110211000111,[.raw 2 0x35f5fd5 23 0x5340a2c052b1e240221021f021b0215020e1413013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8611.length) := [(0x3e537f6c3659d40,3,14),(0x22e0c46d592e70,3,18),(0x19e75d3e1311a80,3,33),(0x73306f183b5544,3,40),(0x333a344a3ed788,13,22),(0x4919f5586a9b40,13,29),(0x22ed753857d3788,13,35),(0x37ff23ddd91063c,13,50),(0xccbe957079b134,13,51),(0xf8dd14c8ef2834,14,49),(0x4fc271765f7450,14,50),(0x254ad13a0980820,15,35),(0x1adb853c9596ee0,15,51),(0x1241ee3418bdef0,16,33),(0x12cc5805aea4afc,16,46),(0x49e263f38dd3fc,16,47),(0x43443e3a257498,17,50),(0x635a2d234d30b0,18,33),(0xe64c2670388cf8,18,52),(0x32aee0899b0ab4,20,51),(0x311d33884d5f40,21,32),(0x28c7f6df1e270a8,21,36),(0x461cb185b702ac,21,43),(0xcb76b6242fca34,21,47),(0x64ab67fcabb578,22,33),(0x3ed9aaa82d26dc,22,50),(0xa577f6cf5d3700,22,52),(0x448541579715348,23,36),(0x4dc762af4285d4,23,45),(0x5ca7845ecc96178,24,35),(0x535c81c5c879be8,24,36),(0x4c5452627ea9e74,24,46),(0x5f03454da9cf40,25,25),(0x2d3c974eaac7818,25,32),(0x2e01643b3f7180,25,33),(0x534af869fef538,25,36),(0x1fd6ec56f60c0,25,43),(0x4886732eb435b40,25,47),(0x415021159188078,25,51),(0x26c62cf99c9f920,25,52),(0x43062f39a7e4d0,26,35),(0x2a2c6376c6f630,26,36),(0x15c693335051f84,26,50),(0x3e62fade14b91b6,26,51),(0x8459dc384d67b8,29,29),(0x16927c33efe5ab8,29,32),(0x4fafac4181ce2c,29,47),(0x634461c0350434,29,50),(0x2bbe131eadf0e38,30,36),(0x1057753f02f8d90,30,47),(0xb8c318d6300718,31,31),(0xbe9aafacf668,31,32),(0x483fe4bc493d668,32,36),(0x1c59238c478cb74,32,44),(0x6cbfd424a329158,32,46),(0x4dc4d1105b7130,32,47),(0x3e26d1ccd9d34,32,48),(0x342130f203c5eb0,32,50),(0x899325234933d2,32,51),(0x1639d0cfa6dc80,33,33),(0x8c4e32559097ed0,33,35),(0x7734419435c4a98,33,36),(0x51360186393fd5c,33,51),(0x7b089fb54a43ea4,35,50),(0xe2bcc914a05e74,35,52),(0x2e86d1d3310e48,36,42),(0x31ee2814d0f5d48,36,47),(0x7cb6fb39281cc2,38,51),(0x2f3f2bca1e125c,39,50),(0x8115eee57d602,40,49),(0x8b1da5462521a,41,47),(0x142860b94ac791,41,51),(0x1ff6b94959d17c,42,47),(0x163890c8a297f3c,43,46),(0x127ec1126f6d0fa,43,50),(0x3637e5ce71f8a96,44,52),(0x7bea884055670aa,46,47),(0x20e610961292e36,46,52),(0xca1665117926d6,47,50),(0xaf47bbce4986ae,49,49),(0x7ffc4f5bfa646,50,50),(0x9ed7d5ba4bb392d,51,51)]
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
theorem conclusion : AffineWireTree.Solves t8611 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8611

namespace W113Vega13.C00.N8613
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8613
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8613.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,32034,0x1200100111100,[.raw 2 0x1fdf55f 10 0x132012d012b06012c02]⟩,⟨2,0x3bb09,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020132012d012c06]⟩,⟨2,0x2e587,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020134020204]⟩,⟨2,24409,0x1001010210001,[.raw 2 0x1f77dfd 29 0x12d020a340f320f2f0f2e02210820041e021d04190415041302102d19]⟩,⟨2,0x25a54,0x110101001112,[.raw 2 0x35ddf57 8 0x134020204012d02]⟩,⟨2,0x24209,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020204012c02]⟩,⟨2,0x20a0f,0x1211011000011,[.raw 2 0x1d75ff5 10 0x132012d012c06012b02]⟩,⟨2,22171,0x1001010210011,[.raw 2 0x1f77df5 12 0x12d0201040135012e012c06]⟩,⟨2,51245,0x1011010201100,[.raw 2 0x1d77f5f 19 0x131020534052e0a2b0a24021d0619020e0a0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8613.length) := [(5743,0,0),(11104,0,1),(9352,0,2),(10010,0,3),(10927,0,4),(8774,0,5),(11181,0,6),(10837,0,7),(11170,0,8),(11154,0,9),(10651,0,10),(10718,0,11),(10286,0,12),(5314,1,1),(10606,1,2),(10366,1,3),(10953,1,4),(11408,1,5),(9955,1,6),(9597,1,7),(9540,1,8),(9546,1,9),(10389,1,10),(11638,1,11),(10002,1,12),(0x3f0eb,1,45),(5207,2,2),(0x3783b2,2,3),(10016,2,4),(9637,2,5),(11259,2,6),(11862,2,7),(11543,2,8),(11561,2,9),(10566,2,10),(9073,2,11),(11530,2,12),(0x24d850,2,36),(35460,2,43),(0x185ea7,2,45),(0x346ce0,2,47),(0x2e403,2,52),(0x111aa4,2,53),(5931,3,3),(10243,3,4),(10559,3,5),(9935,3,6),(10969,3,7),(10335,3,8),(10336,3,9),(10528,3,10),(10203,3,11),(11595,3,12),(5530,4,4),(10614,4,5),(10486,4,6),(10187,4,7),(10032,4,8),(10017,4,9),(10521,4,10),(11236,4,11),(10136,4,12),(0x4ca44,4,25),(0x2d470e,4,35),(0x303fc,4,36),(0x4ee3ea,4,45),(0x1a4552,4,46),(0x19809a,4,47),(0x2dd2ca,4,51),(0x1fdf05,4,52),(4960,5,5),(11767,5,6),(12042,5,7),(11171,5,8),(11150,5,9),(10584,5,10),(9305,5,11),(11400,5,12),(4973,6,6),(9330,6,7),(9893,6,8),(9931,6,9),(10416,6,10),(11249,6,11),(9537,6,12),(4727,7,7),(9707,7,8),(9696,7,9),(10447,7,10),(11102,7,11),(10224,7,12),(5266,8,8),(10530,8,9),(10465,8,10),(10642,8,11),(9926,8,12),(5263,9,9),(10495,9,10),(10672,9,11),(9921,9,12),(5307,10,10),(10539,10,11),(10412,10,12),(5373,11,11),(10691,11,12),(5554,12,12),(0x208844,12,45),(0x15a446,12,47),(42510,13,13),(0x243d3,13,14),(17610,13,22),(8033,13,29),(0x187f9,13,49),(41442,13,50),(0xa4483,13,51),(0x85619,14,24),(56870,14,33),(0x37f50,14,49),(0x704e6,14,50),(0x21841,14,53),(0x22189,15,36),(0x26069,24,25),(0x2757d,24,29),(0xfd0d2,24,36),(17944,24,44),(0xb10c8,24,46),(0x198f0,24,47),(0x77d38,24,51),(0x112e20,24,52),(75038,25,29),(0xc1be4,26,36),(25290,29,29),(0x29fb1,29,31),(24475,29,33),(0x49b18,29,43),(0x39346,29,53),(0x58314,31,36),(9179,31,49),(98312,32,33),(0x70f9c,32,36),(0x4c1b9,32,51),(0x28c15,33,36),(0x1e967,33,46),(57703,33,49),(0x11029f,33,50),(14892,36,38),(0x1819e6,36,43),(0x38e26,36,47),(0x248dde,36,49),(0x135e4c,36,53),(0x8c14d,43,46),(0xb9bf8,43,47),(0xe7725,43,49),(0x64909,43,51),(0x10e55d,43,53),(0x7ffe1,45,47),(0x3c4a4,45,49),(0x608e0,45,50),(0x5dacd,45,51),(0xbaa19,45,53),(0x5b335,46,53),(78953,47,47),(0xbdfec,47,49),(0x11dde5,47,51),(0x2508f,47,53),(0x1ad0b8,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1071,![38,-8,1,37,-4,-40,-26,1,4,4,2,11,21]),(250,![23,-37,25,-30,-27,-15,9,-9,40,40,3,-24,-28]),(28973,![0,2,2,-2,-1,0,0,-1,0,0,-4,1,2]),(1116,![2,19,16,-15,-14,-4,4,-8,3,3,-40,12,21]),(318,![22,-25,33,1,-6,40,-32,-38,-23,-23,-3,24,-20]),(2197,![40,21,-36,-36,26,-21,13,-17,-5,-5,1,32,-33])]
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
theorem conclusion : AffineWireTree.Solves t8613 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8613

namespace W113Vega13.C00.N8615
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8615
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8615.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x902b7d5b5bed963a38,0x1001020111000,[.raw 2 0x1f7f57f 21 0x13602053514240220021f021b0219020e0a020f11]⟩,⟨2,0x224060adc21ad5e6f0,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b0205350f3405330a31052e05250a240a190815020d0a0a2317]⟩,⟨2,0x22badd847a9283837dc,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020134020204]⟩,⟨2,0x3f5abdb92da3ee6b5b4,0x1001010112000,[.raw 2 0x1f775ff 8 0x136020134020204]⟩,⟨2,0x77506d331b53ff93748,0x200100111100,[.raw 2 0x3fdf55f 23 0x12b02053605350a340532052d05250219060e020d1913]⟩,⟨2,0x2f576edd3a205ed1b06,0x110101001112,[.raw 2 0x35ddf57 8 0x134020204012d02]⟩,⟨2,0xf27b6a2e514f013ed2,0x110101201110,[.raw 2 0x35ddf57 29 0xa340f320f2f0f2e02210820041e021d04190415041302102d19012d02]⟩,⟨2,0x223b7340256ea293020,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1360224020206012c02]⟩,⟨2,0x21e4929808395e8f536,0x1001010211000,[.raw 2 0x1f77d7f 21 0x136020534052e0a2b0a24021d02190415020e0a11]⟩,⟨2,0x3b8d06cfc33d58f65a2,0x1002100111000,[.raw 2 0x1fdf57f 19 0x13302052f052d052c02210220021b040e0f0f]⟩,⟨2,0x1a298cfffd0e682c6c0,0x1011011200011,[.raw 2 0x1d75ff5 27 0x5350f3405330a31052e05250a240a190815020d0a0a2317012b02]⟩,⟨2,0x1fdba94482719a3ab52,0x1211011000011,[.raw 2 0x1d75ff5 23 0x53605350a340532052d05250219060e020d1913012b02]⟩,⟨2,0x28d88a36dbb5e228c36,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x254058b5d4715f8890,0x110101201100,[.raw 2 0x35ddf5f 10 0x12e020604012d020104]⟩,⟨2,0x13e5f252b0a96f33a9c,0x110101002011,[.raw 2 0x35ddff5 8 0x134020136020204]⟩,⟨2,0x1111e6108e919e3570,0x110211000111,[.raw 2 0x35f5fd5 21 0x53514240220021f021b0219020e0a020f11013302]⟩,⟨2,0xa644ba61eb0faffd28,0x112011000111,[.raw 2 0x35f5fd5 19 0x52f052d052c02210220021b040e0f0f013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8615.length) := [(0xa0f3719bad705a219c,2,39),(0x4af1a85f4d1e3a7a32,2,41),(0x16bfda4ed8cb542aab0,2,42),(0x3e283456436c721bea,6,42),(0x4fec5d7c693749fc080,12,26),(0x2f2d4bfd0ec85e4e18,13,13),(0xb732f20fde531d7eb4,13,14),(0x2c08230b7c95ca062f4,13,51),(0x8084c8a8e00bbf40390,14,14),(0x17edfa59b7a59dc328,14,39),(0x438264fd00af1492fa,14,40),(0x35a8ccfa620eba46e4e,14,53),(0x2b4777e9ec3c3581920,15,22),(0x9194c071e3d0af7960,15,33),(0x3c41e21455a1b2655cc,15,35),(0x33cc2b533b08ae713de,15,46),(0x633ed052ced61f6c53c,15,50),(0x584e6c0b91ccb96adc,16,32),(0x2d3bcc5abcdf69842ac,16,33),(0x2a24470adbe32f6430,16,49),(0x375ffafae6db0435cc,17,50),(0x1df98357e1fd12d564,17,51),(0xe004de41691bc6dad4,18,24),(0x29793537ca8001bb390,19,33),(0x6ad407d0ce2337e1b0,21,21),(0x3b969cd2f3a2d1a2e28,21,25),(0x14e5d7122189818c554,21,29),(0x52370274e0ff0e4470c,21,32),(0x66b4d0027d43cfafb08,21,47),(0x47c8a804e8785a4a36c,22,33),(0xab7021f7cfedbce9714,22,36),(0x65e114c37c94526296c,22,45),(0x2341daa6be8ad2a3dd4,22,54),(0x1237215b6e7a9bc9fc08,23,36),(0x375ffafae6db0435cc,23,48),(0x1accb541caa975e198,24,39),(0x33c9493c45928d47c0,24,42),(0xdbfd979c64064384d8a,24,46),(0x4c528bbe7eba861682,24,51),(0x20be6da7eafbaa8b800,25,29),(0xe89dac024297cc7ff4,25,32),(0x6a7ef75b0bb0d1a630,25,33),(0xfa731ae4372125d7c40,25,51),(0xc5526486f6c521255a4,26,35),(0x21c92e245a7588bddea,26,50),(0x1073ff4dc690485f454a,26,51),(0xe6443a3e676dfebaaa,26,54),(0xf2908826c05ac1b2d04,28,36),(0x580ed1c027f2069ac36,28,45),(0x8d094b36d561a2ba1c,29,29),(0x4219fb17939819bae60,29,32),(0x23c07fb603f6c53fd3e,29,45),(0x2ff8a2b84ae55e8aaea,29,48),(0x6d785a9464bce24a03c,31,36),(0xc93721bcb4eecff60b6,31,49),(0x2e2e84a94cc89a75d0c,32,32),(0xcdf25a45e397bd5c2,32,42),(0x3e0ed9db22b94da8202,32,43),(0x5a10e33ea83d5cc73b6,32,46),(0x62aaa3f370b3ffd58e,32,47),(0x1855d8ce6e37c25c56,33,41),(0x10eb416ba7d4c0d8f8c,33,45),(0x7c1d00ad5dd67232e68,33,50),(0x14e468377936d2553aa,33,51),(0x127d913d3107af243cb8,33,52),(0x8ca3c3ac50d772d45e,36,39),(0x15be759926834a59250,36,42),(0x1b4691c11da0527b6,38,46),(0x306e3b7e56169ebeb82,38,51),(0x13933e7f6d7f0e16945,38,52),(0x8bb2072e89e0d8f517,38,53),(0x13a6cdb5e40ef05836,39,45),(0x1355b321a76ee8fc076,42,47),(0x1380edafa0a534b7388c,43,43),(0x5f58fb96bbe5d0688fa,49,53)]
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
theorem conclusion : AffineWireTree.Solves t8615 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8615

namespace W113Vega13.C00.N8616
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8616
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8616.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xccefeb4158,0x1001210111000,[.raw 2 0x1f7757f 8 0x133020704013602]⟩,⟨2,0x13d4a1ce300,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020132012d012c06]⟩,⟨2,0x8f4b1ceb68,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020134020204]⟩,⟨2,0x5e7dfca2b8,0x110201000111,[.raw 2 0x35fdfd5 8 0x136020133020704]⟩,⟨2,0xcf42af8dc8,0x110101001112,[.raw 2 0x35ddf57 8 0x134020204012d02]⟩,⟨2,0x2fff6e6590,0x110101201110,[.raw 2 0x35ddf57 32 0x32360191344b3201aa2f052e012774200a1d0c19261526133010038619012d02]⟩,⟨2,0xd5fa8573b0,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020204012c02]⟩,⟨2,0x177ee9940,0x1001010210011,[.raw 2 0x1f77df5 10 0x12d020104012e020604]⟩,⟨2,0xfdcfae58,0x110211000111,[.raw 2 0x35f5fd5 21 0x53514240220021f021b0219020e0a020f11013302]⟩,⟨2,0xc3e5d78178,0x1211011000011,[.raw 2 0x1d75ff5 10 0x132012d012c06012b02]⟩,⟨2,0x3c60bac538,0x112011000011,[.raw 2 0x35f5ff5 8 0x12c020133020204]⟩,⟨2,0x726e773470,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8616.length) := [(0x9916cdd6b78,2,54),(0x1094faeb2400,4,35),(0x6e1fb0f44b4,4,46),(0x2035bfb86b8,6,29),(0x6b8d5d29fd0,12,26),(0xdad59f9570,13,13),(0x42aa73fe40,13,14),(0x80ad8f9610,13,48),(0x1634e3f17b0,13,49),(0x911560970c,13,51),(0x3b2ba0c4c3c,13,52),(0xce7f8daba0,13,53),(0x1135a179c20,14,24),(0x9ac9af97f8,14,29),(0xef23686038,14,50),(0x1e9e292af18,14,51),(0x67dae75030,15,36),(0x18696891520,15,45),(0x9a62450f18,15,47),(0x1f6405cc3c0,15,49),(0xf5008dfcc,16,45),(0x49ac9fda20,20,24),(0x8b419b830,20,47),(0x11619dc370,21,25),(0x2656a33baa4,21,47),(0xf57c89070c,22,45),(0x5028db06c4,24,24),(0x71890cf0,24,39),(0x5efbe52a54,24,47),(0xb8a7150fd0,24,49),(0x666dad9b740,24,51),(0x49de2a9b2b0,24,52),(0x9e6d8b507c,24,53),(0xce118e6810,25,25),(0x15eab1166c0,25,29),(0x1b9972f3210,25,45),(0x1bd43ecc1b8,25,49),(0x208df07fde8,25,51),(0x176aad2ca8,26,26),(0x15121eb7a62,26,43),(0x19a6e471454,26,50),(0x120488b78d8,28,36),(0xde277ad978,29,32),(0x2a59fd26f80,31,36),(0x3598e9bdb70,31,49),(0xf1a408bbb4,31,51),(0x33bcdc92f4,32,32),(0x39f90fd1a50,32,35),(0x579b04be428,32,36),(0xd1cbebc9e8,32,46),(0xd374a99410,32,47),(0x6ccfcc1f370,32,51),(0x1e57b433ad4,32,54),(0x5747c79178,33,33),(0x2d557aa4a68,33,35),(0x3a36c3bfca0,33,36),(0x5ba5627356,33,43),(0x7659d9c770,33,45),(0x2aa968c1b9c,33,51),(0x37fbaad6f64,33,52),(0x23473c38e18,33,54),(0x1817a73dc1c,35,35),(0x12bb34e2ef8,35,43),(0x3094e940d4,36,42),(0x16f5d4a2e28,36,43),(0x16c91ea44cc,36,46),(0x21d4fdff98,43,43),(0x2c876f4ed1d,43,47),(0x21d4fdff98,43,49),(0xe51d762057,43,50),(0x3dd256e95a0,45,51),(0x1663a4f5212,45,52),(0x74c5e08690,46,47),(0x37857133c1,47,47),(0x389842c2c3c,47,54),(0x230f948a4cd,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t8616 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8616

namespace W113Vega13.C00.N8623
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8623
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8623.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x42d8a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,32690,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,13438,0x1001010210001,[.raw 2 0x1f77dfd 25 0x12d0205350a32052f282e01270c21021e021d0e1902152d15]⟩,⟨2,99322,0x110101012001,[.raw 2 0x35dddfd 8 0x13402012f020c04]⟩,⟨2,80756,0x110101201110,[.raw 2 0x35ddf57 25 0x5350a32052f282e01270c21021e021d0e1902152d15012d02]⟩,⟨2,76450,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x48083,0x1001010102110,[.raw 2 0x1f777d7 8 0x12f020c04013402]⟩,⟨2,60576,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013302]⟩,⟨2,67924,0x100100111200,[.raw 2 0x37df57f 6 0x12b02013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8623.length) := [(3295,0,0),(5606,0,1),(4718,0,2),(4372,0,3),(5963,0,4),(4935,0,5),(7479,0,6),(4746,0,7),(5623,0,8),(5098,0,9),(5617,0,10),(5364,0,11),(5263,0,12),(0x5f79f,0,49),(2582,1,1),(5312,1,2),(5596,1,3),(5755,1,4),(5535,1,5),(4307,1,6),(5656,1,7),(5627,1,8),(5512,1,9),(5429,1,10),(5816,1,11),(5043,1,12),(0x2fb21,1,50),(3485,2,2),(5860,2,3),(3985,2,4),(6773,2,5),(4849,2,6),(5750,2,7),(5090,2,8),(5261,2,9),(5787,2,10),(4746,2,11),(5132,2,12),(3304,3,3),(5379,3,4),(5515,3,5),(4149,3,6),(6086,3,7),(5271,3,8),(5964,3,9),(5175,3,10),(5676,3,11),(6320,3,12),(54155,3,56),(3552,4,4),(4080,4,5),(6336,4,6),(5217,4,7),(5688,4,8),(5731,4,9),(4948,4,10),(6139,4,11),(6525,4,12),(63239,4,50),(3235,5,5),(6010,5,6),(5475,5,7),(5081,5,8),(5182,5,9),(5812,5,10),(4579,5,11),(5353,5,12),(2935,6,6),(4801,6,7),(5609,6,8),(4216,6,9),(5540,6,10),(5363,6,11),(4476,6,12),(2923,7,7),(5404,7,8),(5843,7,9),(5393,7,10),(5558,7,11),(5844,7,12),(2837,8,8),(5654,8,9),(5515,8,10),(5722,8,11),(5208,8,12),(2963,9,9),(5320,9,10),(5957,9,11),(5425,9,12),(2875,10,10),(5279,10,11),(4778,10,12),(3027,11,11),(5787,11,12),(3466,12,12),(0x357e49,12,24),(0x110e24,12,29),(0x1f3602,12,47),(88857,12,50),(0x18c46,13,46),(63631,13,47),(0x253b3,13,50),(0xb8887,14,36),(0x9b468,14,52),(0x7372e,14,57),(0x1bb11,18,49),(17546,22,24),(0x90196,24,25),(0x21468e,24,36),(0x11390f,24,44),(0x1987f,24,45),(0xc323b,24,46),(0x123671,24,47),(0x3733c,24,48),(0x23fd5,24,49),(0x4df88,25,47),(44609,25,57),(0x500a8,29,36),(28950,29,39),(93427,29,44),(0x282b7,29,45),(0x999d9,29,47),(0x4c7d4,29,48),(0x3e535,29,53),(0x1802b9,32,36),(35603,32,46),(0x55011,32,47),(0x2eafe,32,54),(0x11729f,33,36),(0x1d22f,33,53),(0xf1ddc,36,49),(0x315bc4,36,52),(0x4bd20,36,55),(0x1488b7,36,56),(0x286aae,36,57),(31260,38,46),(8672,38,52),(0x26979,44,51),(0xcbf39,44,55),(0x813d8,44,56),(0x56137,45,49),(0x9eaaf,45,50),(0x130820,45,52),(0x11520a,45,56),(0x5fc9b,46,47),(0x3b53e,46,49),(0x9040a,46,51),(54286,46,52),(0x28c998,46,56),(0xcf86d,47,50),(0x62fe1,47,53),(0xff35a,47,57),(0x5b475,48,49),(0x1c2f15,48,56),(0x19d920,48,57),(0x1db250,49,52),(0x2de52,49,54),(0x12d973,50,57),(0x4b989,51,52),(0xae9ad,52,52),(0x181901,52,53),(0x24b29,52,56),(0x47a50,53,55),(0x4d43d,53,56),(0x5dc24,54,56),(0x647a4,54,57),(0xbc11f,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(31642,![2,1,2,1,2,2,-1,-4,-2,-2,-2,-1,2]),(294,![3,0,-3,-2,3,-3,2,-2,1,-2,0,4,-2]),(705,![25,-10,23,-35,-33,32,37,-17,-3,-26,19,-27,-40]),(4164,![19,-26,-4,-3,15,16,-40,2,2,-14,-3,6,-16]),(365,![5,-17,9,9,12,17,12,-1,-18,-21,-13,-16,40]),(3675,![36,-4,-40,-25,39,-26,34,-16,10,-8,-5,13,1])]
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
theorem conclusion : AffineWireTree.Solves t8623 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8623

namespace W113Vega13.C00.N8625
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8625
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8625.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x33b85d846b7856d07e8,0x1000120111100,[.raw 2 0x1fdf55f 14 0x13a0132012f022d02240a012c02]⟩,⟨2,0x4940b6696553dee998e,0x120111100,[.raw 2 0x3fdf55f 16 0x13a012f012d0224080132012d012c06]⟩,⟨2,0x9368c97bf02a79ab320,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020132012d012c06]⟩,⟨2,0x332f58627861d711ce8,0x110101021110,[.raw 2 0x35ddf57 8 0x13a020104012d02]⟩,⟨2,0x4aa1471bfa94680dc90,0x110121001110,[.raw 2 0x35ddf57 17 0x13a0132012f012c02240207020d012d02]⟩,⟨2,0x108038f1f7ff12e0c74,0x1001010210001,[.raw 2 0x1f77dfd 25 0x12d0205350a32052f282e01270c21021e021d0e1902152d15]⟩,⟨2,0x42fc396ad4666ae39a2,0x110101012001,[.raw 2 0x35dddfd 10 0x134020132012f012d06]⟩,⟨2,0x4f88f4a8b9de3d01e9e,0x1001010102110,[.raw 2 0x1f777d7 10 0x132012f012d06013402]⟩,⟨2,0x397a3358393a58270c,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013302]⟩,⟨2,0x2304e508dec807a34e2,0x110101021100,[.raw 2 0x35ddf5f 8 0x13a02012d020104]⟩,⟨2,0x27703caf22cb7317d42,0x110121010001,[.raw 2 0x35dddfd 16 0x13a012d012c0224080132012f012d06]⟩,⟨2,0x12ee70308e4c4ad62c,0x100100111200,[.raw 2 0x37df57f 6 0x12b02013702]⟩,⟨2,0xc77d9a32cd8f6e02a0,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0xa35d7242a90848aee6,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0xb227fd13a43acbcfe8,0x1011010200111,[.raw 2 0x1d77fd5 8 0x137022204013502]⟩,⟨2,0x65a00a7aee46675c2e,0x1110012000111,[.raw 2 0x15f7fd5 10 0x1330132012d06013902]⟩,⟨2,0x454d6ad4c09908a0ba,0x100102111000,[.raw 2 0x37df57f 6 0x13502013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8625.length) := [(0xe7db7c7a869862bb652,13,54),(0x74482444e66b491016,13,57),(0xf8014528a012efb6a8,14,22),(0x1b4e027ce9d6cc4e4d12,14,44),(0x1022e6ccfc181b772eda,14,46),(0x19961c13eabe90a92cc,14,49),(0x180c03067b19e0e7de5a,14,50),(0xa6439b4ce1613f646be,14,52),(0x8b9c977e87628539b18,15,36),(0x85c456984ce2a39d268,15,47),(0x8ac5e335696e0e0af10,15,54),(0x4d674057865ba70dd4c,16,24),(0x13f9c180d0e110e8e6a,16,43),(0x473986e3367220eb4c0,16,47),(0x17467abc6063544d6b0,17,29),(0x96d7ca4330a7f33227e,17,46),(0x107e5edde1e6e1c2d9c,17,47),(0xa680552b521911fbd5a,18,58),(0x471e49d5e454e956b60,19,56),(0x1f1a7f5230ff085f67a,19,58),(0x2355efa1ecf97839648,20,24),(0x46ac5fb5e95eddb77a4,20,50),(0x19246aa1b5cf5b3448e,21,50),(0x1d119bbaef380a9e8b0,22,24),(0x84768af2774fabd25ec,22,46),(0x307eed1eb973dba564,22,49),(0x1576e7031ed597a7a722,23,45),(0x656332b52941f864f14,24,47),(0x7cf09574921112fc3b4,24,54),(0x1d5fb988a74494c0228,25,29),(0x9bafda9e9064c8f1d56,25,53),(0xc2777804d7cf891f8,25,56),(0x299b07370a83f1eecbe,25,57),(0x193b99781c6a665e2f42,26,46),(0x5b47ae645758b7158c,26,47),(0x60129b86bc267994e58,26,54),(0xcddf2569aed15402772,28,46),(0x1fae0ded9fe8e866ce4,29,29),(0x9f378bf91c7bfcf0f6,29,39),(0x3b635f666030c8b8c1e,29,43),(0xf29c4ee47cab0c59a00,29,47),(0x139bdcaecfbf642f7dc,29,50),(0x9c0e132cc589b9db180,29,53),(0x8742000512986af2bdc,29,56),(0x3eade2ecae4abbcdab2,29,58),(0x401fa3a51a0e287ce90,31,45),(0xc15ac48e71fb5c4ee74,31,46),(0xe6378c86446caaeff6,31,51),(0x295ca68aa69f59af0810,32,36),(0xe283842239c6252095e,32,46),(0x4d6b6f2e116978a50c,32,53),(0x33c146352690696933a,32,57),(0x4bf4e325cd4400c888e4,33,36),(0x8b2137202c993ec3056,36,38),(0x28229674e6a8c48ead2,36,42),(0x174e81997fb1f3f8809,38,46),(0xe06a031b05f04c042e,38,57),(0x91ca721bb1140a9420,39,47),(0x2e07b27c43637cef5d,39,49),(0x3ef001457e4106b41,39,55),(0x1f729339e548a896c41,39,58),(0x661e986f7242d7703a,40,45),(0x10f8860b772420156f,40,49),(0x1a31730031dd52234c7,40,58),(0xb56afbd4a646010b2,41,56),(0x75790b75457102f0c2,41,57),(0x4d62503aa3890f3ac7,42,50),(0x7c312111c2adbde44a9,43,54),(0x1862f3030aed9c34fa39,44,55),(0xd18952a20d7a9d6510b,44,58),(0x147872fe262a3149408d,45,52),(0x489b2340bbc9b419632,49,49),(0x4130dba7f3239d15181,49,54),(0x1ba22df50f7adee9978,51,52),(0x2ed5d2f3c84509a895f8,52,52)]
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
theorem conclusion : AffineWireTree.Solves t8625 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8625

namespace W113Vega13.C00.N8626
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8626
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8626.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xeaf169f65bfd0,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020132012d012c06]⟩,⟨2,0x58a477958ea08,0x1200100111100,[.raw 2 0x1fdf55f 10 0x132012d012b06012c02]⟩,⟨2,0x413d574dcab5c,0x2001010110001,[.raw 2 0x3f775fd 6 0x12d02013202]⟩,⟨2,0x9b4180dfd07a4,0x1001010210001,[.raw 2 0x1f77dfd 25 0x12d0205350a32052f282e01270c21021e021d0e1902152d15]⟩,⟨2,0x783af250b74bc,0x110101012001,[.raw 2 0x35dddfd 10 0x134020132012f012d06]⟩,⟨2,0x1643d9e453bc,0x110101011002,[.raw 2 0x35ddd7f 10 0x13402013a0137012b06]⟩,⟨2,0x54c07e0123d90,0x1010110201100,[.raw 2 0x1dd7f5f 25 0x1310224040a3a053905360a330a2b1423061d021902111413]⟩,⟨2,0x56ff9e051de8,0x112101001110,[.raw 2 0x35ddf57 21 0x53905340a320a2f052e041d0218040e0f11012d02]⟩,⟨2,0xef7fcff883274,0x1211011000011,[.raw 2 0x1d75ff5 10 0x132012d012c06012b02]⟩,⟨2,0xcb7c3bb8287e4,0x1001010102110,[.raw 2 0x1f777d7 10 0x132012f012d06013402]⟩,⟨2,0x26cc933bdecbc,0x1001010100112,[.raw 2 0x1f777d7 10 0x13a0137012b06013402]⟩,⟨2,0x212e605a5ec18,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013302]⟩,⟨2,0x34e939b267c50,0x110101011102,[.raw 2 0x35ddd5f 10 0x1370134012b06013a02]⟩,⟨2,0x11d9934d142f0,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0x4867b3b0873c,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13702012b02]⟩,⟨2,0x48b830a441c0,0x1011011200011,[.raw 2 0x1d75ff5 29 0x2d3a0a390a35143414320f31142c052514240e191015500a5519012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8626.length) := [(0x4941ec48b36ea0,2,58),(0x215c4e0af2dea8,4,58),(0x28ba52d384ba08,12,26),(0x10d0b3e8786310,13,24),(0x5cc97402adfb0,13,29),(0x11a36bdd477e0,13,33),(0x1d7ff864670af8,13,47),(0x394b36cc443720,13,50),(0x27c00605dc5490,13,52),(0x1e419687577b0,13,54),(0x39f4ad13707d78,13,58),(0x1ece617516300,14,14),(0x91ed964ab6430,14,29),(0x992784beb8868,14,36),(0x65be40f4bc170,14,54),(0x114148c8f5d210,14,55),(0x3f68e32ced0f0,15,36),(0x10394d8253994,20,24),(0x16224dc7605368,20,47),(0x10e975dc31b004,22,24),(0x3e1c49996f558,24,25),(0xa803521adc8e4,24,29),(0x442d8792d0684,24,31),(0x18ae4299c2dca,24,39),(0x5398a1730dbe,24,41),(0x1395ab93eab9d2,24,44),(0x1c8c5b66b3bfea,24,50),(0x2289372fa6f9e8,24,52),(0x48f0a58bf7139e,24,58),(0x63c32cf1a54c0,25,29),(0x1fb756f7a7862,26,50),(0xf6be86e89c20,27,51),(0x31b473dba67a18,29,36),(0x13f324226e6bd8,29,47),(0x143696c1886fb0,29,50),(0xabddb8488ed48,29,51),(0x29208eb094bca8,29,53),(0x1888307f91618,29,54),(0x1e5c826e077e50,29,57),(0x6b6d59803a7c0,31,55),(0xdeb1b306bd6d8,32,36),(0x1a388c265861f0,32,46),(0x156fa770af24c6,32,47),(0x7748f1de29708,32,57),(0x58b07dcdc5c750,33,36),(0xe79ded67f5fc,33,45),(0x86f000c6adee2,33,50),(0xb48e15770a788,33,58),(0x6e750440d3d6a,35,47),(0x213d2a5f1e4c8,36,38),(0x4d62f234ffede0,36,46),(0xa9eaa1c13c2b28,36,49),(0xc1144bd25ad4,39,47),(0x1f717cb2b55fee,43,43),(0x2b6ef457d841fa,43,47),(0x19f1409e093e42,43,54),(0x4e312cfd4af7f0,43,56),(0x108453710e881a,43,58),(0x5c802b43c87cb0,44,55),(0x3ae161bf5690ae,45,52),(0x21ac2b5fefce2a,45,54),(0x3a47a474958176,45,56),(0x2ca6f054cb4b80,46,51),(0x36f37d7d45a61c,46,56),(0x142701111fac7d,47,47),(0xc8ce718733bb8,47,49),(0x3c497aa58c1644,47,50),(0x1623e060dd048a,49,49),(0x3da8f0d91a32da,49,52),(0x1c00ae2c4ca1ac,49,53),(0x391ad4816d05ed,50,50),(0x5c3ce6cde64bf8,51,52),(0x6794d8d45eacbe,52,52),(0x123d714b9a365a,54,54),(0x47800b3dc8e078,56,56),(0x25493130362df4,56,57)]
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
theorem conclusion : AffineWireTree.Solves t8626 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8626

namespace W113Vega13.C00.N8627
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8627
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8627.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xb506fa5,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020132012d012c06]⟩,⟨2,0x5d9a64f,0x1200100111100,[.raw 2 0x1fdf55f 10 0x132012d012b06012c02]⟩,⟨2,0xfdd6f16,0x1001010102110,[.raw 2 0x1f777d7 10 0x132012f012d06013402]⟩,⟨2,0x2bc8f3d,0x1001010210001,[.raw 2 0x1f77dfd 25 0x12d0205350a32052f282e01270c21021e021d0e1902152d15]⟩,⟨2,0x4151232,0x110101012001,[.raw 2 0x35dddfd 10 0x134020132012f012d06]⟩,⟨2,0x6cd699e,0x110101201110,[.raw 2 0x35ddf57 25 0x5350a32052f282e01270c21021e021d0e1902152d15012d02]⟩,⟨2,0x5a70982,0x1211011000011,[.raw 2 0x1d75ff5 10 0x132012d012c06012b02]⟩,⟨2,0x32b6b9,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0x14113f5,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013302]⟩,⟨2,0x4a3204,0x1011012000111,[.raw 2 0x1d77fd5 6 0x13702013502]⟩,⟨2,0x5241dee,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13702012b02]⟩,⟨2,0x6b15c8,0x1012011000111,[.raw 2 0x1df5fd5 10 0x1370201380130012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8627.length) := [(0x4e2d4,0,0),(0x9c83e,0,1),(0x9c700,0,2),(0x9c777,0,3),(0x9c810,0,4),(0x9c8f9,0,5),(0x9c523,0,6),(0x9c643,0,7),(0x9c683,0,8),(0x9c6fa,0,9),(0x9c56a,0,10),(0x9c7cd,0,11),(0x9c63f,0,12),(0x100cf8a3,0,49),(0x4e2e4,1,1),(0x9c28e,1,2),(0x9caad,1,3),(0x9ca72,1,4),(0x9c41b,1,5),(0x9c6af,1,6),(0x9c837,1,7),(0x9c7b7,1,8),(0x9c7bc,1,9),(0x9c778,1,10),(0x9c8c3,1,11),(0x9c6eb,1,12),(0x4e382,2,2),(0x9c825,2,3),(0x9c816,2,4),(0x9c7d1,2,5),(0x9c9bb,2,6),(0x9c579,2,7),(0x9c889,2,8),(0x9c842,2,9),(0x9c7fa,2,10),(0x9c723,2,11),(0x9c556,2,12),(0x3370b646,2,36),(0x5fc9721a,2,47),(0x4e322,3,3),(0x9c5cc,3,4),(0x9c713,3,5),(0x9c63f,3,6),(0x9c8bf,3,7),(0x9c632,3,8),(0x9c609,3,9),(0x9c7d9,3,10),(0x9c6df,3,11),(0x9c7ac,3,12),(0x4e2d9,4,4),(0x9c68f,4,5),(0x9c69e,4,6),(0x9c8d4,4,7),(0x9c670,4,8),(0x9c6a8,4,9),(0x9c7aa,4,10),(0x9c68c,4,11),(0x9c967,4,12),(0x4e2f0,5,5),(0x9ca9d,5,6),(0x9c7b5,5,7),(0x9c867,5,8),(0x9c815,5,9),(0x9c9a5,5,10),(0x9c5b9,5,11),(0x9c785,5,12),(0x4e2fe,6,6),(0x9c52a,6,7),(0x9c6e7,6,8),(0x9c6f7,6,9),(0x9c4fb,6,10),(0x9c7b2,6,11),(0x9c72e,6,12),(0x221021ac,6,46),(0x4e343,7,7),(0x9c6c9,7,8),(0x9c6b5,7,9),(0x9c5c5,7,10),(0x9c898,7,11),(0x9c5c4,7,12),(0x4e3a5,8,8),(0x9c740,8,9),(0x9c66e,8,10),(0x9c740,8,11),(0x9c7e8,8,12),(0x4e3cf,9,9),(0x9c61f,9,10),(0x9c6f4,9,11),(0x9c85b,9,12),(0x4e2c0,10,10),(0x9c895,10,11),(0x9c5cd,10,12),(0x4e362,11,11),(0x9c764,11,12),(0x4e40c,12,12),(0xc7b5b1d5,12,24),(0x39abf229,12,33),(0x1452132d,12,54),(0x2ad3d011,12,55),(0x163b0205,13,47),(0x2121e45c,13,50),(0x1681114,13,52),(0xd6f2ac8,13,56),(0x1488c31,14,22),(0x43690fd,14,33),(0x4925fa91,14,36),(0x2d8c889,14,47),(0x856b41f,14,50),(0xd748c03,14,55),(0xb5bf9d,15,36),(0x1af0d22,22,45),(0x724019f,22,51),(0x26c02f06,24,25),(0x6fe4e3f3,24,36),(0x3a7b80aa,24,46),(0x34f4109f,24,47),(0x15269d7f,24,48),(0x6accc4,24,54),(0x5307dd62,24,56),(0x5f2c4f2,25,29),(0x17650aa1,29,47),(0xf8e3956,29,50),(0x18820e18,29,51),(0x2594c6d8,29,53),(0x1df3685,29,56),(0x452efb64,32,36),(0x826a9a3,32,47),(0x10e886a1,32,50),(0x64c68f3a,33,36),(0xed98530,33,49),(0x2c91f12,33,50),(0x25784c0,33,53),(0x22fafd30,36,43),(0x286c4e17,36,45),(0x65d1c1e2,36,46),(0x5d129562,36,49),(0x7ea37d6,36,51),(0x618fb5db,36,52),(0x4ad631,38,50),(0x1ebfef5,38,52),(0x1b5d909,39,55),(0x5784483c,43,49),(0x72f368c5,45,52),(0x2c01a351,45,55),(0x25b26151,46,49),(0x89ac4c3,46,51),(0x2d3ade4b,46,53),(0x241a83fd,47,49),(0x5295b869,47,50),(0x16a6771c,47,51),(0x8cd4028,47,56),(0x1944a4c6,48,49),(0x4bb107ce,48,55),(0x695efec,49,54),(0x176c70f4,50,50),(0x27f2fd0,50,51),(0x20f125d,50,54),(0x1f539d9e,50,56),(0x2353092d,51,52),(0x15ec1de,51,56),(0x153e2a5b,52,52),(0x863d47e9,55,56),(0x200ab449,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x10232e,![21,-40,19,15,3,20,12,-10,-24,-24,21,-7,12]),(0x290152b,![2,-3,-2,1,1,-4,-1,2,1,1,0,3,2]),(0xf61df,![2,19,15,3,-7,16,-40,3,-20,-20,-27,19,31]),(0xb9a79,![30,34,29,-33,-40,-26,20,37,-5,-5,31,-27,30]),(0x351f2,![10,40,-32,20,15,-24,-32,22,-14,-15,-4,16,14]),(0xb0880,![24,-40,-21,23,13,-30,23,10,10,6,21,2,7]),(0x2511e0,![1,-1,6,13,-9,1,-4,9,-8,-16,17,4,-40])]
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
theorem conclusion : AffineWireTree.Solves t8627 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8627

namespace W113Vega13.C00.N8629
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8629
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8629.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x20ca8,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020132012d012c06]⟩,⟨2,79411,0x1200100111100,[.raw 2 0x1fdf55f 10 0x132012d012b06012c02]⟩,⟨2,0x31729,0x1001010102110,[.raw 2 0x1f777d7 10 0x132012f012d06013402]⟩,⟨2,504,0x1200100111000,[.raw 2 0x1fdf57f 32 0x1370132012d06053437333c2f1e2d01260a2102200c1d0a1c0c1b240e019117]⟩,⟨2,63162,0x1001010210001,[.raw 2 0x1f77dfd 25 0x12d02233705350a32052f052e01270c21021e021d10152d15]⟩,⟨2,50992,0x110101012001,[.raw 2 0x35dddfd 10 0x134020132012f012d06]⟩,⟨2,69761,0x1010110201100,[.raw 2 0x1dd7f5f 25 0x13102240405380f3705360533052f052d041d0415020e0a13]⟩,⟨2,6947,0x110101201110,[.raw 2 0x35ddf57 25 0x233705350a32052f052e01270c21021e021d10152d15012d02]⟩,⟨2,80606,0x2110101001110,[.raw 2 0x35ddf57 6 0x13202012d02]⟩,⟨2,0x217dd,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013302]⟩,⟨2,21309,0x1211011000111,[.raw 2 0x1d75fd5 22 0x12a01290128012701261421141a460e01af11013702]⟩,⟨2,69525,0x1011010201100,[.raw 2 0x1d77f5f 27 0x13102053819370f33052f14240221041d0419041506130a001e17]⟩,⟨2,83753,0x1211011000011,[.raw 2 0x1d75ff5 10 0x132012d012c06012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8629.length) := [(1736,0,0),(4894,0,1),(4516,0,2),(3660,0,3),(3122,0,4),(3920,0,5),(3498,0,6),(4834,0,7),(3941,0,8),(5371,0,9),(4468,0,10),(2968,0,11),(2917,0,12),(0xafaa0,0,55),(1792,1,1),(3460,1,2),(3800,1,3),(4542,1,4),(3416,1,5),(4704,1,6),(3962,1,7),(3395,1,8),(3603,1,9),(3828,1,10),(4106,1,11),(5699,1,12),(1822,2,2),(4206,2,3),(4233,2,4),(4276,2,5),(3718,2,6),(3727,2,7),(3715,2,8),(4135,2,9),(5207,2,10),(3083,2,11),(4328,2,12),(91504,2,25),(0x408d47,2,36),(0x979b7,2,45),(0x108588,2,47),(0x210239,2,50),(1952,3,3),(4049,3,4),(4207,3,5),(4212,3,6),(3444,3,7),(4292,3,8),(3107,3,9),(2875,3,10),(5037,3,11),(3633,3,12),(1692,4,4),(3978,4,5),(3474,4,6),(4339,4,7),(4378,4,8),(4409,4,9),(3837,4,10),(4025,4,11),(2836,4,12),(2608,5,5),(3192,5,6),(3150,5,7),(4170,5,8),(4008,5,9),(5341,5,10),(2983,5,11),(2655,5,12),(1774,6,6),(5044,6,7),(4023,6,8),(4973,6,9),(4332,6,10),(3550,6,11),(3917,6,12),(2141,7,7),(3303,7,8),(3760,7,9),(3107,7,10),(4349,7,11),(5823,7,12),(2122,8,8),(2970,8,9),(3580,8,10),(4770,8,11),(4116,8,12),(1997,9,9),(4078,9,10),(3324,9,11),(5435,9,12),(2027,10,10),(3196,10,11),(2956,10,12),(2709,11,11),(4130,11,12),(1761,12,12),(77270,12,33),(0x2e483c,12,47),(0x272613,12,54),(0x502d3,13,47),(0x8826b,13,50),(0x2b9f2,14,29),(42991,14,33),(41230,14,47),(0x1a6bf,14,50),(0x25eac,22,24),(91346,22,45),(34024,22,51),(96039,22,55),(0x4c79d,22,56),(0x3afe9,24,25),(0xf5c5f,24,35),(0x107fb1,24,36),(0x860ab,24,44),(0xdd386,24,45),(0x293d9,24,46),(0x1ebcc,24,49),(0xa7941,24,50),(0x477d9,24,55),(30337,25,56),(0x367b5,29,36),(0x5ecd1,29,47),(89580,29,48),(17934,29,51),(0xb471b,29,53),(15821,29,56),(0x5ffce,32,36),(22095,32,52),(0xb3315,33,36),(0x32ec3,33,45),(0xe144b,35,47),(0x1590cf,36,43),(0x43011,36,46),(0x1141d1,36,49),(0x17bb75,36,52),(0x1c8c8,36,56),(0xda7bf,43,47),(0x1f730,43,50),(0x3ec60,44,56),(0x47635,45,46),(0x150d89,45,54),(0xf7410,46,49),(0x621c8,46,51),(0x14c6dc,46,55),(0x10e44a,46,56),(0x5f263,47,47),(0x1c51f,47,49),(0xfc6da,47,50),(45282,47,56),(0x3c425,48,55),(0x122700,48,56),(76543,49,49),(0x21356,49,51),(0x11e0f9,49,52),(75049,49,56),(0x92f6d,50,50),(0x58c5c,50,56),(0x1c79e5,51,52),(0x94d85,52,52),(0xa690d,52,55),(0x670b5,52,56),(0xe05e6,54,55),(0x192592,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(27847,![0,4,1,0,1,1,-4,-3,-1,0,0,1,3]),(1053,![1,9,32,-31,-8,15,22,-10,-5,-7,-40,14,-16]),(115,![12,-15,18,-9,1,40,-9,-26,-5,4,35,-34,-30]),(1400,![32,-28,-9,-5,25,7,21,-25,-14,-29,-1,6,40]),(107,![26,19,11,-30,-9,-15,20,29,-30,40,9,-37,30])]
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
theorem conclusion : AffineWireTree.Solves t8629 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8629

namespace W113Vega13.C00.N8631
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8631
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8631.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x6448cdaadab972ba079f0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xd82943d05efb39b94806,0x110101201110,[.raw 2 0x35ddf57 25 0x5350a32052f282e01270c21021e021d0e1902152d15012d02]⟩,⟨2,0x3a0fc1341a017f1d71f6a,0x110121001110,[.raw 2 0x35ddf57 17 0x1390132012f012c02240207020d012d02]⟩,⟨2,0x61ff70c156aa1d0bce092,0x110101021100,[.raw 2 0x35ddf5f 8 0x13902012d020104]⟩,⟨2,0x4a61c5cf4f93fc28f9d8e,0x110101012001,[.raw 2 0x35dddfd 8 0x13402012f020c04]⟩,⟨2,0x2d54b9655ee78275f2d90,0x1000120111100,[.raw 2 0x1fdf55f 14 0x139012f012d0224020c0a012c02]⟩,⟨2,0x3e104d9b60951486e1362,0x120111100,[.raw 2 0x3fdf55f 14 0x139012f012d022408012c020c04]⟩,⟨2,0x3c030c46001dc9a6b0978,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d020139020104]⟩,⟨2,0x93f6c84d54cc425a94dc,0x1010112001,[.raw 2 0x3f775fd 10 0x134012f012d06013202]⟩,⟨2,0x16237f8a6be50e448a94c,0x1001020110001,[.raw 2 0x1f7f5fd 17 0x12d0201390132012f012c02240207020d]⟩,⟨2,0x35812297717ba93ee4bd0,0x1001020111100,[.raw 2 0x1f7f55f 14 0x139012f012d020c08012c022404]⟩,⟨2,0x14e72892bbf49a95590f0,0x1001010102110,[.raw 2 0x1f777d7 8 0x12f020c04013402]⟩,⟨2,0x3f1fb97e4cc7d4eeb5384,0x1010102110,[.raw 2 0x3f777d7 8 0x12f020134020c04]⟩,⟨2,0xd2ec49be946500759b78,0x111021000011,[.raw 2 0x357dff5 14 0x12c020139012f012d0224020c0a]⟩,⟨2,0x1b7383c4969486a277fc,0x1002101111000,[.raw 2 0x1fdd57f 8 0x130020138020204]⟩,⟨2,0x193ac03a7dba6b09847ee,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0x10a8e2396a046a1e2a91c,0x112010000111,[.raw 2 0x35f7fd5 8 0x138020204013002]⟩,⟨2,0x46b3b17b9b5702c66c23c,0x200100111000,[.raw 2 0x3fdf57f 22 0x13702022a0128012701261421141a3c0e0a0d01af11]⟩,⟨2,0x1e740a39eb2a53f9582ba,0x100100211000,[.raw 2 0x37dfd7f 22 0x13702012a01290128012701261421141a461501af11]⟩,⟨2,0x499fdef80d75cc6b903c,0x1200100111000,[.raw 2 0x1fdf57f 28 0x137020c041e396e33552f1e2d0126161d161c161b0a1a380e01fa15]⟩,⟨2,0x504d87c428d7c6fe9a4,0x111021010001,[.raw 2 0x357ddfd 14 0x139012d012c06012f0224020c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8631.length) := [(0x33df6c0112ba001a56ff6,13,48),(0x7476a0bc16af9951355ea,13,54),(0x3ab0cadc2e6a26a112658,14,14),(0x55a22b7a06cbe0c0e9134,14,22),(0x4b4738ccaefc2c1474f74,14,31),(0x9527c0a78d02c0e130ce4,14,50),(0x2263c18e1935ab18d563c,14,52),(0x160a23442d33cf4488748e,14,56),(0x1e4d60c27ec09cf4cc238,15,22),(0x92de0b9fa7c4152b4542a,15,50),(0x2b2eb91b23b4baca6d73c,15,54),(0x2d63c4ea73d58225b9c60,17,29),(0xa4faf056df4f8e07f3f42,17,50),(0x56763bcdd776fc00965ca,18,56),(0xdb9b5aed8e89f631ee21e,18,57),(0x1001aebd219935be07930,19,24),(0x2343269767bd2c72de9d8,20,24),(0x5c346acb32ca2413082a0,20,43),(0x9a788376366aa3f4fbb94,20,47),(0x1f7a4e97a6764ec95a6ae,21,48),(0x2383a5adeb1bb9da48028,22,22),(0x6165d29ecab9c7fe9a384,22,24),(0x7e98d4753089270d62018,22,33),(0x58737ac7a654b2e070188,23,36),(0xb6d7ea9c034ce73c54a72,23,45),(0x5642ed4529380a0fe1af4,24,26),(0x5d0eecbb8964c39e45560,24,47),(0x135c532c683df9be75b74,25,25),(0x12a31db542281cad01168,25,29),(0xe698fc0a0031b1df9134,26,36),(0x4d1a88cd297f3b21474c4,26,50),(0x2c383c9a673444670f9f1a,26,55),(0x3928968513a0ec216a632,26,56),(0x1e2aac535da43ccaf0db0,27,46),(0x2b01f84dca1f95861ffc2,27,56),(0x16579f2efc4e050b14994,29,29),(0x149fe075a45aa8026532c,29,32),(0x7e219332be7ed46a0d6e,29,39),(0x8b22a1da45f515fa5cf2e,29,47),(0x9a6c6d9c66ac6a0c31958,29,53),(0x87a6ea273ec681456258c,31,46),(0x7ef42dbeeed42936c6d4,31,49),(0x1ba109fb26e0bf83b5f98,31,56),(0x11c3c8c4ce738ca8e551b2,32,46),(0x6b7611f3a97343e958a12,32,48),(0x2aa132f50854edecc8a2,32,55),(0x3edd1aaa92996178b48db8,33,36),(0x93e3c9b6d18cd20041a4,33,50),(0x774ad9cbcf5f402827c00,33,52),(0x589aabe387a6a9836a77a,36,38),(0x28c3b06c41d9c1502c5bc,36,40),(0x4d73ce01c733ccee39604,36,42),(0x12aad765a0aeceb94ae6c,38,46),(0x83bbe6ba360ebad56257,38,47),(0x7652bf02c092f4207d8,38,48),(0x5d1bcd03e6706861a397,38,50),(0x61854580acc80b8b3f80,38,55),(0x3a54595272660d5155a2,39,46),(0xdc987527ebcc59c4adba,39,47),(0x1630afa3d88141d57c11d,40,45),(0x129a3dde94f46bdaa00a8,40,49),(0x7286fb41c9e8b0928896,40,51),(0xed893d904161f9a70bbb,40,52),(0xc27e31accab016a83f76,40,57),(0x1a5abcaafac3ac8ac953e,41,47),(0x2b7728b091e025188a554,41,48),(0xac1eb30694e14fb0203f,41,55),(0xc33a42dad4b32e4bb29f,42,47),(0x17b8e25558c83c8338480,42,57),(0x18536bf50fd1d2a48207ab,43,55),(0x96b65a7e08de6eb5b1ad1,52,52)]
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
theorem conclusion : AffineWireTree.Solves t8631 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8631

namespace W113Vega13.C00.N8632
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8632
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8632.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2b1ae,0x200100111100,[.raw 2 0x3fdf55f 25 0x12b020a39053705340532053105300a2c0a24060e040d1915]⟩,⟨2,11947,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,65064,0x1001010210001,[.raw 2 0x1f77dfd 25 0x12d0205350a32052f282e01270c21021e021d0e1902152d15]⟩,⟨2,0x265dd,0x110101011102,[.raw 2 0x35ddd5f 8 0x134020204013902]⟩,⟨2,0x25d0b,0x1001010102110,[.raw 2 0x1f777d7 8 0x12f020c04013402]⟩,⟨2,23529,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x1ae91,0x1001120111000,[.raw 2 0x1f5f57f 25 0x53905380537053405310a30052f14240618040d1415013302]⟩,⟨2,0x198c0,0x1211011000011,[.raw 2 0x1d75ff5 25 0xa39053705340532053105300a2c0a24060e040d1915012b02]⟩,⟨2,13524,0x110100211100,[.raw 2 0x35dfd5f 10 0x12e0204040139020604]⟩,⟨2,90538,0x110021000111,[.raw 2 0x35fdfd5 25 0x13302053905380537053405310a30052f14240618040d1415]⟩,⟨2,75095,0x1011010201100,[.raw 2 0x1d77f5f 25 0x13102053905350533052e052b0a240221021d041902130f15]⟩,⟨2,16840,0x1011011200111,[.raw 2 0x1d75fd5 22 0x12a01290128012701261421141a461501af11013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8632.length) := [(9342,0,0),(17659,0,1),(18385,0,2),(18706,0,3),(18592,0,4),(18333,0,5),(18206,0,6),(18578,0,7),(18325,0,8),(18353,0,9),(18756,0,10),(18377,0,11),(18342,0,12),(0x501f8,0,36),(9889,1,1),(17582,1,2),(18173,1,3),(18387,1,4),(18484,1,5),(17971,1,6),(18651,1,7),(18896,1,8),(18940,1,9),(17405,1,10),(18056,1,11),(18847,1,12),(0x1296a2,1,24),(9054,2,2),(18453,2,3),(18655,2,4),(19465,2,5),(18031,2,6),(18206,2,7),(18286,2,8),(18259,2,9),(18115,2,10),(18005,2,11),(18230,2,12),(0x8daf13,2,36),(0x1a89e3,2,47),(0x96a23,2,50),(0x2946a7,2,55),(9337,3,3),(18472,3,4),(17883,3,5),(18404,3,6),(18644,3,7),(18380,3,8),(18382,3,9),(18842,3,10),(18506,3,11),(18444,3,12),(0xf777a,3,45),(9190,4,4),(17954,4,5),(18638,4,6),(18457,4,7),(18359,4,8),(18346,4,9),(18773,4,10),(18629,4,11),(18397,4,12),(0x195775,4,47),(0x906d2,4,48),(0xeef07,4,50),(0x3aee02,4,52),(0x41c9a8,4,57),(9390,5,5),(19309,5,6),(17708,5,7),(18053,5,8),(18002,5,9),(18477,5,10),(18903,5,11),(18122,5,12),(8994,6,6),(18274,6,7),(18417,6,8),(18407,6,9),(17960,6,10),(18023,6,11),(18330,6,12),(0x65ab0,6,29),(9364,7,7),(18585,7,8),(18559,7,9),(18650,7,10),(18428,7,11),(18496,7,12),(9262,8,8),(18570,8,9),(18334,8,10),(18424,8,11),(18575,8,12),(9285,9,9),(18330,9,10),(18422,9,11),(18507,9,12),(9380,10,10),(18171,10,11),(18290,10,12),(0xf7e35,10,24),(0xe0df5,10,47),(0xca668,10,52),(9037,11,11),(18398,11,12),(9260,12,12),(51022,13,14),(4900,13,29),(7375,13,49),(0x28d1f,13,50),(0x25e17,13,52),(0x48d53,13,57),(65108,14,14),(4982,14,25),(7625,14,33),(2369,15,50),(0x5f2e8,22,51),(0x1f65a,24,29),(0x36cce,24,34),(42818,24,43),(0x9da10,24,45),(5624,24,49),(0x62040,24,50),(0x1d027,24,55),(19704,24,56),(0x1ca0d,25,29),(8060,25,46),(0x23ece,26,45),(0x3211b,26,50),(0x31cd4,29,51),(98970,32,48),(0x4402b,32,55),(3974,33,38),(0x3b3a7,33,49),(0x9d6b3,33,50),(0x1e1df,33,51),(52415,33,52),(0x1890f,33,53),(0x89d22,33,55),(0x10791f,35,36),(0x23fe66,36,36),(0xdea70,36,45),(41107,36,46),(0xef2ab,36,47),(0x5c06c,36,48),(0x283aca,36,49),(0x3cd008,36,52),(0x599f5,36,53),(35301,43,47),(30538,43,50),(0x24b51,45,47),(0x3a7a5,45,52),(0x9d6cf,45,54),(0x20702,46,55),(0x6f686,47,49),(0x86121,49,49),(0x6f897,49,50),(0x634d5,49,51),(0x1f784,49,52),(0x221ec,50,50),(0x666df,50,51),(0x30b39,50,56),(0x4a338,51,52),(0x80693,51,56),(0x24103,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1022,![18,-10,-15,24,11,-40,-16,25,7,7,23,-2,6]),(31806,![2,1,1,2,2,0,-2,-2,-3,-3,-3,3,4]),(2874,![14,-40,14,5,3,12,4,-7,-12,-12,17,3,-11]),(1078,![5,21,40,-9,-18,-37,37,-6,-6,-6,22,29,-1])]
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
theorem conclusion : AffineWireTree.Solves t8632 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8632

namespace W113Vega13.C00.N8634
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8634
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8634.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1d723d539d0a7670,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020132012d012c06]⟩,⟨2,0x6deb3df6b61207c,0x110101021110,[.raw 2 0x35ddf57 8 0x137020104012d02]⟩,⟨2,0x17e6eecfb0e61c20,0x110121001110,[.raw 2 0x35ddf57 25 0x537053605350a320a2f052c0a24041f0218040d1415012d02]⟩,⟨2,0x1431ac7c520f5a54,0x110101012001,[.raw 2 0x35dddfd 10 0x134020132012f012d06]⟩,⟨2,0xbe2cdf58662e092,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d020137020104]⟩,⟨2,0x93562ae598ceae,0x1001020110001,[.raw 2 0x1f7f5fd 25 0x12d020537053605350a320a2f052c0a24041f0218040d1415]⟩,⟨2,0x45e66aa0f6a7e4,0x1001010210001,[.raw 2 0x1f77dfd 25 0x12d0205350a32052f282e01270c21021e021d0e1902152d15]⟩,⟨2,0x477b9a1bb37e1d8,0x1010112001,[.raw 2 0x3f775fd 10 0x134012f012d06013202]⟩,⟨2,0xc50741900635c14,0x1001010201110,[.raw 2 0x1f77f57 27 0x132012f012d060f361434053305320a2d14230220021d06131913]⟩,⟨2,0xc035388f13d4dc8,0x1001010102110,[.raw 2 0x1f777d7 10 0x132012f012d06013402]⟩,⟨2,0x6867903d69c8bb8,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013302]⟩,⟨2,0x1a7bed4a7b04928,0x100101211000,[.raw 2 0x37ddd7f 23 0x1350205360532052d0a22021d021a02160215020e0f13]⟩,⟨2,0x1e41b5d49dfd1880,0x120111100,[.raw 2 0x3fdf55f 16 0x137012f012d0224080132012d012c06]⟩,⟨2,0x22d2b022569354,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c020132012d012b06]⟩,⟨2,0x7e30fe39f7d78b0,0x110121010001,[.raw 2 0x35dddfd 16 0x137012d012c0224080132012f012d06]⟩,⟨2,0x4575c3694e261c0,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0x235ef6f323c6eb0,0x1011010200111,[.raw 2 0x1d77fd5 23 0x5360532052d0a22021d021a02160215020e0f13013502]⟩,⟨2,0x7e747517d0e674,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8634.length) := [(0x17c7979c2144d278,3,24),(0x6a23ae1d133c9eb8,12,26),(0x1894809186017544,13,47),(0x50122c1067aa0b80,13,48),(0x276d18d2e9458b5c,13,50),(0x395c5ed24c6ef0,14,29),(0x8285d03025166cf4,14,44),(0x57574f905c422940,14,50),(0x41c64c519885afc8,14,52),(0x264f11d1e51f5958,15,47),(0x15d67bba2f42048,16,24),(0x20145ccc37e9318c,16,43),(0xc9fd469b0d67c6c,16,48),(0x11166ed9248b5ed0,17,29),(0x2a0479590738d508,17,36),(0x25d0d467b4235438,17,46),(0xbddfad4f24fa3e8,17,50),(0x2e493dd59d0f69c8,17,53),(0x6261af4fa45b8314,18,55),(0x243a9331b6dc439c,19,50),(0x4b311c50a4ad880,19,53),(0xb38d5757c74aae4,20,47),(0x2062e676dccf65a4,20,50),(0xda4f921129a0374,21,46),(0x4d1a889c4a5f240,21,50),(0x14a74edf0ea5bc3c,22,43),(0x374679395c1076b0,22,46),(0x653bd82754482fc,22,55),(0x2f3ec33ec9c59034,23,45),(0x105ac18b944d3fcc,23,46),(0x4f91a9587370d950,24,34),(0x19bc42221f30d3fc,24,47),(0x1ecdc391af096d20,24,50),(0x218194f297f30e48,25,29),(0x166a4e9c37f5c790,25,43),(0x198e8283d085c734,25,53),(0x1274b0194d991658,25,54),(0x3372a71d0f9dcd48,26,45),(0x7e6ad8f3d9e80,26,46),(0x23e2e2da568140d8,27,36),(0x5e85c1ec3012b80,29,29),(0x8b9ac3d0c1c3560,29,32),(0x271972edb8c5fa04,29,43),(0x3e20554427d953a4,29,47),(0x14986afacf6c08f4,29,54),(0x161ca2869eaf9764,29,55),(0x1bcf32dec46fcb40,31,36),(0x9709a75d9df44be,31,45),(0x22840eee81fb0660,31,54),(0x5e2680916861bc10,32,36),(0x272594986138a4c,32,46),(0x6fc5a22cface03e8,33,36),(0x4a6188f3b91af0b8,33,46),(0x2322dffa8a6663b8,33,53),(0xab613062645e318,36,38),(0x238397778794ac220,36,55),(0x9a515dc647f39ba,38,46),(0x1efc01cee4557d6,38,47),(0xcc6a092f67a472,39,47),(0x5160b25257c928,39,48),(0x4b18c4bfb1d45e1,40,45),(0x51d663e158413e6,40,52),(0x3f44c5bc20eef90,42,54),(0x32c87d1163c77e72,43,47),(0xb22290435c43a62,43,53),(0x7816d046fb3badc0,44,55),(0x43f26fb1dd98f889,45,52),(0x5f00d3253fe0816,47,47),(0xfd6b2db3055513c,47,49),(0x589271f7852d16e2,48,48),(0x33a7c3004f847b8a,48,53),(0xa381d49ad81fa7bc,48,54),(0x87757f4c428c1e0e,52,52),(0x26a3a8890f788f74,53,54)]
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
theorem conclusion : AffineWireTree.Solves t8634 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8634

namespace W113Vega13.C00.N8635
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8635
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8635.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x8f20cda106a,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020132012d012c06]⟩,⟨2,0x29df6065e30,0x1001010210001,[.raw 2 0x1f77dfd 25 0x12d0205350a32052f282e01270c21021e021d0e1902152d15]⟩,⟨2,0x1dd944811de,0x110101011002,[.raw 2 0x35ddd7f 8 0x134020137020204]⟩,⟨2,0x3ec383d839a,0x110101012001,[.raw 2 0x35dddfd 10 0x134020132012f012d06]⟩,⟨2,0x35aa5736bfc,0x110101201110,[.raw 2 0x35ddf57 25 0x5350a32052f282e01270c21021e021d0e1902152d15012d02]⟩,⟨2,0x3b1127345e,0x2110101001110,[.raw 2 0x35ddf57 6 0x13202012d02]⟩,⟨2,0xfb255326e0,0x2001010110001,[.raw 2 0x3f775fd 6 0x12d02013202]⟩,⟨2,0x878eec65caa,0x1001010102110,[.raw 2 0x1f777d7 10 0x132012f012d06013402]⟩,⟨2,0x4375cbcd6a8,0x1211011000011,[.raw 2 0x1d75ff5 10 0x132012d012c06012b02]⟩,⟨2,0x3b0331508,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013702]⟩,⟨2,0x3b390b0c568,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013302]⟩,⟨2,0xc0f41818a8,0x1110101002110,[.raw 2 0x15ddfd7 10 0x132020134012f012d06]⟩,⟨2,0x1e2fcc9b41c,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0x27daee8a986,0x1011011200011,[.raw 2 0x1d75ff5 38 0x2933701963602de340196327d31012809270196233c1d01961928165a151e0d04d81b012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8635.length) := [(0x166e4c998a42,3,49),(0x6079a7da4a4,6,29),(0x5d89fa7892c,13,14),(0xd7dae3681f0,13,24),(0x6844b0a85cc,13,29),(0x1ff4474fd30,13,31),(0x1d614b70a5ca,13,47),(0x23976a8dc10e,13,50),(0x14dea54458f2,13,52),(0x1a466f39c9a0,13,55),(0x26271290f88,14,14),(0x4acabe28d0c,14,29),(0x186096c3524,14,31),(0x1c66d399448,14,36),(0xdd1a4a582f4,14,52),(0x3a746288cf0,14,55),(0x13dfe6d76d8,15,33),(0x40fc30c2ffc,15,50),(0x340bf528b06,15,52),(0x72883deb1e8,16,24),(0x6b473d9fd4,16,50),(0x20dc6e7fed4,20,50),(0x1950e94a238,21,54),(0x860310f32c,23,54),(0xf0b4946998,24,24),(0x36f66f11498,24,29),(0x29a9bfaedb4,24,31),(0x349eee1060a,24,47),(0x906448dd6b6,24,52),(0x2dc89940b5d4,24,55),(0xb45f6df7cf8,25,29),(0x8b4becf7d00,25,45),(0x2299f388252,26,43),(0xccc1d87f4ba,26,49),(0x65961786836,27,54),(0x5f6e4e5165a,29,44),(0x154c463584e4,29,47),(0x1382e843084a,29,50),(0x72a2d9a1b5a,29,51),(0x99707adcb70,29,53),(0x25929dcecac,29,54),(0x3acc24c588e,31,49),(0x9a45c601f94,31,54),(0x53ad5348dec,32,46),(0x8e296c3ba28,32,48),(0x1167e002de5c,32,54),(0x327384d5fdc,32,55),(0x24472b194f4c,33,36),(0x20b0354440c,33,45),(0x11e0f996cf26,33,50),(0xa94ca8b5c40,33,51),(0xfc2e3cf5ffc,33,53),(0xc825f39abdc,33,55),(0x3f48b34b6168,36,49),(0x13bba017f3b,39,50),(0x2e6f2869d2,40,50),(0x3ebf442f98,40,52),(0x297a8835e0f4,43,43),(0xec73b62d458,43,47),(0x1c70e003dd4d,43,48),(0x388f104a4e8,43,49),(0x17b772089ee0,44,54),(0x3c6ef680092,45,45),(0x368de3a70c13,45,52),(0x1188dc88b62c,46,48),(0x59a72e149ae,46,49),(0xf013ba82082,47,47),(0x10983a0b2899,47,49),(0x2d957c7b976c,47,50),(0xd799115e308,47,54),(0x23a23eb2f990,48,48),(0x28d2f1fe032,48,53),(0xe2ecb3882c9,48,54),(0xc928960a441,49,53),(0x11d32af9f47f,49,55),(0x5178bee3785c,52,52),(0x131df957d46d,52,54),(0x1cf581819b4,54,54)]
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
theorem conclusion : AffineWireTree.Solves t8635 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8635

namespace W113Vega13.C00.N8636
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8636
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8636.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2c4f3,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020132012d012c06]⟩,⟨2,541,0x1200100111100,[.raw 2 0x1fdf55f 10 0x132012d012b06012c02]⟩,⟨2,19417,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201350133013006]⟩,⟨2,90961,0x110101201110,[.raw 2 0x35ddf57 23 0xa32052f282e01270a210220021f021d10192813012d02]⟩,⟨2,81702,0x110101012001,[.raw 2 0x35dddfd 10 0x134020132012f012d06]⟩,⟨2,9719,0x1001010210001,[.raw 2 0x1f77dfd 23 0x12d020a32052f282e01270a210220021f021d10192813]⟩,⟨2,0x2af2b,0x1001010102110,[.raw 2 0x1f777d7 10 0x132012f012d06013402]⟩,⟨2,44815,0x110100201110,[.raw 2 0x35dff57 12 0x12e02010401330130012d06]⟩,⟨2,0x1d520,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1350130012b06012c02]⟩,⟨2,57001,0x1011011200011,[.raw 2 0x1d75ff5 23 0x2350134013201310130032e022c022402190313012b02]⟩,⟨2,23402,0x1211011000011,[.raw 2 0x1d75ff5 10 0x132012d012c06012b02]⟩,⟨2,28628,0x110210000111,[.raw 2 0x35f7fd5 12 0x135012c012b022408013002]⟩,⟨2,73219,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,82046,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,11047,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8636.length) := [(3507,0,0),(7358,0,1),(7633,0,2),(6479,0,3),(6832,0,4),(8179,0,5),(8057,0,6),(6836,0,7),(8176,0,8),(8156,0,9),(8529,0,10),(6930,0,11),(6872,0,12),(4117,1,1),(6973,1,2),(7727,1,3),(8174,1,4),(6621,1,5),(7125,1,6),(8240,1,7),(7983,1,8),(7927,1,9),(7207,1,10),(8576,1,11),(7324,1,12),(4009,2,2),(7105,2,3),(6989,2,4),(8533,2,5),(8193,2,6),(6823,2,7),(7561,2,8),(7571,2,9),(8216,2,10),(6655,2,11),(7533,2,12),(0xeff52,2,46),(3228,3,3),(7194,3,4),(7588,3,5),(7648,3,6),(7373,3,7),(8565,3,8),(8550,3,9),(8211,3,10),(7680,3,11),(6633,3,12),(0x46b99,3,32),(0x8abaf,3,43),(0xbf237,3,53),(3876,4,4),(6910,4,5),(7184,4,6),(8078,4,7),(8255,4,8),(8301,4,9),(7577,4,10),(8324,4,11),(7034,4,12),(0x24dbd,4,47),(4512,5,5),(8401,5,6),(6620,5,7),(7027,5,8),(7017,5,9),(8162,5,10),(6221,5,11),(8106,5,12),(3985,6,6),(7084,6,7),(7163,6,8),(7219,6,9),(7818,6,10),(6719,6,11),(7910,6,12),(0xef82a,6,46),(4159,7,7),(8259,7,8),(8307,7,9),(7359,7,10),(8660,7,11),(7070,7,12),(3579,8,8),(7111,8,9),(6819,8,10),(8229,8,11),(8159,8,12),(3586,9,9),(6819,9,10),(8223,9,11),(8205,9,12),(3713,10,10),(6971,10,11),(8309,10,12),(0xd947b,10,36),(4532,11,11),(7132,11,12),(3483,12,12),(0x20164,12,32),(0x517032,12,43),(0x1a97c8,12,52),(0x3e22f6,12,53),(67142,13,29),(66310,13,36),(0x3f72e,13,47),(0x38200,13,50),(609,14,47),(69470,15,47),(0x4c34c,15,50),(0x19fe8,15,52),(0x536fb,16,47),(0x57b82,16,53),(9487,17,47),(0x1cb0e,17,50),(46795,18,49),(0x354ac,20,50),(0x4db7a,23,36),(0x29b3a,24,25),(4294,24,29),(60403,24,34),(0x13ee90,24,36),(0x128f00,24,45),(0xa10af,24,46),(0xa8c76,24,47),(0x5f0c4,24,50),(71078,25,47),(0x4e835,28,36),(0x2ebfe,29,36),(6072,29,38),(0x21cb2,29,43),(0x3ae49,29,47),(32928,29,48),(0x2b651,29,50),(0x18afa3,32,36),(0x8458e,32,44),(0x2acbb,32,45),(0x4a0d8,32,46),(0x8569a,32,47),(0xa3b78,33,36),(0x20bb3,33,50),(0x3930b,35,48),(0xea05e,36,45),(0x238be8,36,51),(0xffe94,36,52),(0x1fafa7,36,53),(15026,38,50),(16931,38,52),(22323,39,53),(0x16d933,43,46),(0xad448,43,47),(0x15d798,44,53),(0x1f84fd,45,52),(0xc0787,45,53),(0x3a1f3,46,49),(42241,46,51),(0x80360,46,52),(0x1755aa,47,53),(0x99bdf,48,48),(0x10c045,49,52),(0x4aa6c,49,53),(0x6253c,50,50),(0x88905,51,52),(0x64a19,51,53),(0xd81df,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(545,![15,-25,24,-6,-22,38,22,-29,-14,-14,18,-40,9]),(26488,![3,0,1,4,2,-1,-1,1,-3,-3,-2,1,3]),(26,![34,0,12,40,18,-5,-5,13,-29,-29,-24,5,32])]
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
theorem conclusion : AffineWireTree.Solves t8636 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8636

namespace W113Vega13.C00.N8641
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8641
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8641.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x253b07dcf9425a29721e02,0x110101021100,[.raw 2 0x35ddf5f 8 0x13802012d020104]⟩,⟨2,0x37ae19e358b5ee16677f9a,0x1001010100210,[.raw 2 0x1f777f7 8 0x134020138020004]⟩,⟨2,0x4fbe8508d5b95965e007f2,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020132012d012c06]⟩,⟨2,0x2012e1d5f653c05c06abb0,0x1001020110001,[.raw 2 0x1f7f5fd 23 0x12d02233805360532232f0a2c012746240a1f0c0d4113]⟩,⟨2,0x17b839e49b935e10d76c84,0x110121001110,[.raw 2 0x35ddf57 23 0x233805360532232f0a2c012746240a1f0c0d4113012d02]⟩,⟨2,0x48e984241831c92642994a,0x1000210101100,[.raw 2 0x1ff775f 22 0x13602012a01290128012701261421461d141a01af11]⟩,⟨2,0x6f8145ca5a411f22fda44,0x110101011201,[.raw 2 0x35ddd7d 8 0x138020004013402]⟩,⟨2,0xfb41c82b4a847ebe2f42c,0x2001010110001,[.raw 2 0x3f775fd 6 0x12d02013202]⟩,⟨2,0x14b5b85f88918c41c8d0b4,0x1001010100211,[.raw 2 0x1f777f5 8 0x134020004013802]⟩,⟨2,0x1d49a75297a65103946436,0x1001010120011,[.raw 2 0x1f777f5 8 0x12d020104013802]⟩,⟨2,0x2531c7dcd1485be9f3d9fc,0x1000120101100,[.raw 2 0x1fdf75f 17 0x13602052f052d0220021f021d040d0a0d]⟩,⟨2,0x35772fa123f2aded1ff04,0x1200100110100,[.raw 2 0x1fdf5df 12 0x137012d012b06012c020304]⟩,⟨2,0xd79e561de31a7f871c88,0x1010111200,[.raw 2 0x3f7757f 12 0x138012f012d060137020004]⟩,⟨2,0xc7943f4e967ad4ffa8484,0x110101200110,[.raw 2 0x35ddfd7 31 0x37370a340f331e2f502e012a1e2404211020041e101d20196919012d020304]⟩,⟨2,0x2d73c71f176c559744e72,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013302]⟩,⟨2,0x739425b6c1ae0610992c,0x1000120110100,[.raw 2 0x1fdf5df 14 0x1380134012d022408012c020304]⟩,⟨2,0x124bcadfef6fd44e5e33e0,0x1000110201100,[.raw 2 0x1fd7f5f 29 0x136021933192f01290284231e203e1d0a1c0a1a14161413140d01cd17]⟩,⟨2,0xa0849fe83d5230da6e54e,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0x5e8a2ec7b03e102f40050,0x110010200111,[.raw 2 0x35f7fd5 8 0x133022204013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8641.length) := [(0x10c2f458a513959b5f46a0,0,15),(0x5d7dcda144b3dc8aa6b0e,3,40),(0x39b83790e4a502b4cff0e8,13,14),(0x28e517a822662b7bec014,13,25),(0x3b191591f1294140e57ec2,13,53),(0x1051be4ede700c20d41304,14,16),(0x2df32f5071f9040f7f5c6c,14,22),(0x1c3b4432caafb03032d80c,14,29),(0x34783ca6187281eb1382e8,14,31),(0x415f1ae179a9cc246c2a72,14,44),(0x4a1ad4215db43ac67d0704,14,50),(0x1716bb228ab164f64054e6,14,55),(0x13fc538e939e7a9a2af270,15,18),(0x1c430fc9c3dcc357d39610,15,22),(0xc21215016375c7d34b1b4,15,33),(0x24740ed3f101a24eeb42a8,16,33),(0x26b39377bffe81b1c5554,16,47),(0x3d12c7178c3b083a6c52ac,17,29),(0x1f6bd6509c8dc3336fe398,17,46),(0x60a6e01baae6850731ccb8,17,55),(0x2c77204d2ee816cb70cb28,18,24),(0x1ab36796a61c6f1be5dd78,18,33),(0x3ee3d4211bcc61a71ad70,18,56),(0x15612c762d5da3e75e4668,19,47),(0x10b92083ffd973f12bf4f6,20,47),(0xabaffbca3f20d594a4a88,20,53),(0x2577a97cbec748d6df2b10,21,29),(0x44accb1db2d9ef0841dd0,22,22),(0x4b5c46c6f6c571d5363080,22,24),(0x3330ce90412391c77e9354,22,33),(0x4cc1d21b50f48f7b6af62,22,50),(0xc488082cf58406452a9f8,23,54),(0x691882f1852060eb0f4320,24,35),(0x23f8c92e3520d1b51b2a6a,24,46),(0x4e4998ecf3555590163b12,24,47),(0xbd145d8f607c205e800a0,25,25),(0x30b5974b7dfc9b2458e848,25,45),(0x134e2bdb835be227038930,26,26),(0xc428585d6676664cc43c90,26,53),(0x619cba090afcb8c979efd2,26,54),(0x4779578cc38415d37c9c8e,27,46),(0x77e1670ce15f7c6424fce,27,53),(0x255c6cc26cc11948336188,28,29),(0x6be293f6e08193d770f2,28,55),(0x23ebbd67e9980e6b0e2b08,29,29),(0x1b5b1066d5dbfb1084b12,29,42),(0xcd1d9da704a5cf05da6f0c,29,47),(0x252115fa9ac32e585c968,31,31),(0x7aff50fd9e8dd874f9b176,31,54),(0x1467826e4e8c89c48446e0,32,32),(0x6aa39b7e3b1dc1a527b14e,32,46),(0xf8d2f10df3c40f8a93888,32,48),(0x3374d27bc3c5b1a651e584,33,33),(0x15caebb39234c8a3e89e2,33,40),(0x13d5a015fd102347c076b6,33,46),(0x3389591759bbb051d6eb58,35,38),(0x50cc2242fd20468a7a3c9,38,46),(0x1b25d5939de9c125b9f96,38,48),(0x7f7d84656a22aa231f095,38,50),(0x2206a241b88e52ae4022af,38,54),(0x7d96d0b3a39c9c83d19a8,39,47),(0x122bb7b06a856188623ba,39,53),(0x1ff5afb69873dbf9aef22,40,48),(0x2869138dc338856a576c8,40,56),(0x679cc2a11de8684f4c12d,41,45),(0x4f4f5dd12bc86bd21f6c1,41,47),(0xb57ae341593d2a745b600,41,48),(0x8bdd41048d75181377e3,41,53),(0x19a049ebf7065dbb4336e0,41,56),(0x53ad7c4b6221b993f32f4,42,46),(0x9a456d7949e096bea2db0,42,47),(0x1220e6ad1897d84f0bfbbc,42,54),(0x72c8b5b7303fb58e2782,42,56)]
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
theorem conclusion : AffineWireTree.Solves t8641 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8641

namespace W113Vega13.C00.N8642
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8642
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8642.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xd2d834c2f0,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020132012d012c06]⟩,⟨2,0x3c087abd98,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136020404012c02]⟩,⟨2,0x4b60909420,0x1001010210001,[.raw 2 0x1f77dfd 21 0x12d0228380a32052f01270a211220021f021d2811]⟩,⟨2,0x6efbbd8450,0x1000210101100,[.raw 2 0x1ff775f 22 0x13602012a01290128012701261421461d141a01af11]⟩,⟨2,0x4da1681638,0x1000120101100,[.raw 2 0x1fdf75f 17 0x13602052f052d0220021f021d040d0a0d]⟩,⟨2,0x82b8b6b438,0x2001010110001,[.raw 2 0x3f775fd 6 0x12d02013202]⟩,⟨2,0x17bb10c08,0x1011010200011,[.raw 2 0x1d77ff5 12 0x138020a0401330130012b06]⟩,⟨2,0x4f26dde170,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13802012a012901280127012614214620141a01af11]⟩,⟨2,0x432ff7d850,0x1000110201100,[.raw 2 0x1fd7f5f 29 0x136021933192f01290284231e203e1d0a1c0a1a14161413140d01cd17]⟩,⟨2,0x16a8b767b8,0x1011011200011,[.raw 2 0x1d75ff5 12 0x13801330130020a08012b02]⟩,⟨2,0x5ddf3561e0,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013802]⟩,⟨2,0x73a6895828,0x1211011000011,[.raw 2 0x1d75ff5 10 0x132012d012c06012b02]⟩,⟨2,0x739af6ad50,0x1010201110,[.raw 2 0x3f77f57 27 0x12f021e370530052e1e2d01281e24282306210220041d14002317]⟩,⟨2,0x402556fa28,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8642.length) := [(0x27952d9cc40,0,29),(0x188a602d570,2,29),(0x266bfe2a180,3,13),(0x3d5763ecfc0,3,14),(0x2aa9ce48ab0,3,24),(0x1a8d68a6b20,3,26),(0x3e2eda7444,10,49),(0x3a3d853690,13,48),(0x163316f8584,13,49),(0xa695696f18,13,50),(0xba77b0cce0,14,14),(0x8c8b34e000,14,29),(0x7e6c017f6,14,31),(0x648c848f41,14,44),(0x3a5f4b3d38,14,53),(0x13bf23edca1,14,54),(0x7e83e837b0,15,48),(0x90722bea06,16,33),(0xab3e21b3c8,16,47),(0x1aa5258fb2,18,33),(0x72ef7448,19,33),(0x2ab6f7ff30,21,29),(0x2031fe922c,21,49),(0x835deb6d98,21,54),(0x62fa29af9c,22,45),(0xbec5f468,22,47),(0xe162483e8,22,49),(0xae24072420,22,54),(0x550e218f04,23,33),(0x66b20bfec2,24,33),(0x19e125e0680,24,35),(0x2bd8649e1e8,24,46),(0x1222db26678,24,48),(0x8496b9e68,24,50),(0x97173de6f0,24,54),(0x4806d4fee48,24,56),(0xf45e87ead0,25,47),(0x7064400c84,25,49),(0xf6e6c290b0,26,45),(0x112bd31de88,26,50),(0x1acdaf9fc80,27,54),(0xda136eece0,29,29),(0x70c1a5781e,29,33),(0x330dfdaa08,29,46),(0x2b39594ad90,29,47),(0x26e98823a58,29,48),(0x1edb0d63518,29,51),(0xd19df9f78,30,47),(0xab5bc9f23c,30,49),(0xb8be795e52,31,33),(0x2782e8dde18,31,49),(0x814205d390,31,54),(0xbbbe6ac3c0,32,32),(0x1cb1373f2c8,32,46),(0x15875a921c0,32,47),(0x10519b35370,32,48),(0x9b2e543b10,32,55),(0x233d1b289,33,41),(0x7e5e8cd773,33,43),(0x219a4e60f4,33,47),(0x7962fdf760,33,53),(0x215b8e04a14,33,56),(0x23010f8a768,36,47),(0x5b92b74d1c,43,43),(0x1eef0618e5c,43,50),(0x1381f6204c8,45,53),(0xad6d5ec3c2,45,56),(0x2b146498ca8,47,47),(0xc469e3cec4,47,51),(0x2a2ca636aa4,47,55),(0x3827366fab4,47,56),(0x1f10592d194,48,48),(0x347a2e6b6c,49,49),(0x2b9461b196,49,51),(0x3d26b365ec,50,55),(0x1f534b704a0,52,55),(0x92af661524,52,56),(0xaee6efd04,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 63
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t8642 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8642

namespace W113Vega13.C00.N8643
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8643
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8643.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x13aa101e60e24,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020132012d012c06]⟩,⟨2,0x136e858fc1c3c,0x1000210101100,[.raw 2 0x1ff775f 22 0x13602012a01290128012701261421461d141a01af11]⟩,⟨2,0x3667714f4fb0,0x1000120101100,[.raw 2 0x1fdf75f 29 0x1360219370f330f2f02210620041e0c1d041b02190218020f1a0d4b19]⟩,⟨2,0xa8e42b46f032,0x1001010210001,[.raw 2 0x1f77dfd 23 0x12d020a32052f282e01270a210220021f021d10192813]⟩,⟨2,0x15a78d208e7cc,0x1001010200110,[.raw 2 0x1f77fd7 25 0x13402053705330a300a2e01281e2428230821041d0a002315]⟩,⟨2,0x37cbf0001762,0x110101201110,[.raw 2 0x35ddf57 23 0xa32052f282e01270a210220021f021d10192813012d02]⟩,⟨2,0x4f9d018685be,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013302]⟩,⟨2,0x4a8f6871642c,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0x47b276d8f5e4,0x1211011000011,[.raw 2 0x1d75ff5 10 0x132012d012c06012b02]⟩,⟨2,0x20fcd959bdb4,0x110010200111,[.raw 2 0x35f7fd5 8 0x133022204013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8643.length) := [(0xe5b2be111b7c,0,14),(0xa5ecc3bb6ec0,0,32),(0x3906e03bbef20c,2,36),(0x4974752d6eef0,3,49),(0x51064573b16ce,12,53),(0x3c2f0f98d274,13,33),(0x1146eaaa69810,13,47),(0x408c995cfe0c,14,14),(0x3d6974c7cc48,14,29),(0xfdb79694fd44,14,44),(0x107ba7ea2689a,14,53),(0x123f47efb91c6,14,55),(0x3f40c432c212,17,46),(0x1944e7a468da,18,48),(0x12905892b7c90,18,55),(0x1233159e7eb4,19,33),(0x81dad4ce0e6,19,43),(0x5f48cd27077c,21,32),(0x14c94d00f1ed0,22,24),(0xcb9a50d89248,22,33),(0x53e48461f82,22,43),(0x2d2f0dce93f70,22,45),(0x974614c3eb9a,22,49),(0x58105fa970e9c,24,35),(0x338296008036c,24,36),(0x98f2ab540d9e,24,46),(0x4a374b22477c2,24,50),(0x3d7ee8d3bc110,24,55),(0xb920bf7d1394,25,43),(0x62063ef82770,25,47),(0x8efe8618f4fc,25,49),(0x3b83f5a75a44,25,52),(0x33defa3e9c676,26,50),(0x843a70c009b8,28,33),(0x29064c364e00,28,55),(0x795258185d68,29,29),(0x8b289829d3f0,29,33),(0x250ebbef78d50,29,46),(0x1a9f736461f58,29,47),(0x30a0ddf3d80c0,29,48),(0xefe833fb0b38,29,55),(0x3d34be30ed84,32,35),(0x2747c273ca130,32,46),(0x24c0ea03b6274,32,48),(0x3bd77cac3e238,33,35),(0xbe27c3ade48,33,41),(0xc148a7c36822,33,44),(0x25ab3b2dbe4c2,33,45),(0x266b351168c36,33,51),(0x1d7cff5c5ca94,33,53),(0x176610834630,33,55),(0x5b1952bf991c0,35,43),(0x255461594d38,35,45),(0x26231b0c62dac,35,48),(0x952b391086a88,35,49),(0x996eaac6207d2,36,47),(0x86263d2d553e0,36,49),(0x5c63713e86f46,36,54),(0xa0b77aa3c75,38,54),(0x576d90994128,40,54),(0x32d2485a77bb2,43,46),(0x1014e29c8d6d7,43,52),(0x716256e04c643,44,49),(0x5ebdca00a5f7d,45,45),(0x4b8c204a401f4,45,48),(0x2a382a1d84db5,45,53),(0xf58655d9ae4b,45,54),(0x1cbe04c20ccf5,46,55),(0x29688cc52263f,47,47),(0x3e0bee0759693,47,52),(0x1e69b5f9a39cb,48,48),(0x1a89569a74141,48,53),(0x28697d94af052,49,50),(0x293523c960581,49,51),(0x1815db07ab07b,49,53),(0x597fc4c70308d,50,50),(0x26f366970c70c,50,52),(0x196c48100c9d,51,51),(0x255d5d28e8d25,51,54),(0x42c0afe3fa1e0,52,52),(0xcace55deaa19,54,54),(0x1c02238d7c8e3,54,55)]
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
theorem conclusion : AffineWireTree.Solves t8643 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8643

namespace W113Vega13.C00.N8644
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8644
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8644.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2ee1b,0x1001010101120,[.raw 2 0x1f7775f 10 0x1340203040136022404]⟩,⟨2,68254,0x1200100111100,[.raw 2 0x1fdf55f 10 0x132012d012b06012c02]⟩,⟨2,0x1e086,0x1001010100120,[.raw 2 0x1f777df 10 0x1340201360224020306]⟩,⟨2,0x35868,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020132012d012c06]⟩,⟨2,0x1e794,0x1001010210001,[.raw 2 0x1f77dfd 23 0x12d020a32052f282e01270a210220021f021d10192813]⟩,⟨2,73037,0x2110101001110,[.raw 2 0x35ddf57 6 0x13202012d02]⟩,⟨2,49914,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013302]⟩,⟨2,54273,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,52092,0x1211011000011,[.raw 2 0x1d75ff5 10 0x132012d012c06012b02]⟩,⟨2,1710,0x1210101001110,[.raw 2 0x1dddf57 10 0x13202012d012c012b06]⟩,⟨2,41619,0x110101211001,[.raw 2 0x35ddd7d 16 0x136012e012d0224020602030c013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8644.length) := [(10110,0,0),(20142,0,1),(20139,0,2),(20325,0,3),(20661,0,4),(20717,0,5),(20534,0,6),(19777,0,7),(20279,0,8),(20350,0,9),(20038,0,10),(20238,0,11),(20974,0,12),(19820,0,13),(0x74f68,0,24),(0x1e85c,0,32),(0x130415,0,49),(0xb93dd,0,53),(10159,1,1),(20215,1,2),(20617,1,3),(20427,1,4),(20629,1,5),(20322,1,6),(20099,1,7),(20455,1,8),(20282,1,9),(19914,1,10),(20150,1,11),(20546,1,12),(10086,2,2),(20410,2,3),(20601,2,4),(20708,2,5),(20460,2,6),(19833,2,7),(20314,2,8),(20357,2,9),(19939,2,10),(20164,2,11),(20862,2,12),(0x90d74a,2,36),(0x5e619,3,3),(20231,3,4),(20582,3,5),(20044,3,6),(20305,3,7),(20317,3,8),(20000,3,9),(19887,3,10),(20234,3,11),(20026,3,12),(23046,3,24),(0x2cd473,3,45),(0x25c284,3,49),(0x25aaee,3,50),(0x9fd2a,3,53),(10155,4,4),(20349,4,5),(20146,4,6),(20235,4,7),(19895,4,8),(20067,4,9),(20471,4,10),(20504,4,11),(20258,4,12),(89911,4,47),(0xe43c8,4,48),(10274,5,5),(19968,5,6),(20073,5,7),(19815,5,8),(19740,5,9),(20187,5,10),(20474,5,11),(20144,5,12),(10121,6,6),(20660,6,7),(20163,6,8),(20372,6,9),(20762,6,10),(20484,6,11),(20019,6,12),(0xa12d5,6,46),(0x2b664,6,49),(0x9cc77,6,52),(10325,7,7),(21089,7,8),(20846,7,9),(20273,7,10),(20060,7,11),(20289,7,12),(10300,8,8),(20470,8,9),(20628,8,10),(20345,8,11),(19530,8,12),(10268,9,9),(20853,9,10),(20446,9,11),(19885,9,12),(10257,10,10),(20226,10,11),(20772,10,12),(10129,11,11),(20691,11,12),(10073,12,12),(0x269c9,12,49),(33044,13,14),(0x254e1,13,29),(95938,13,33),(89988,13,47),(0x4fb30,13,50),(45645,14,36),(0x2a818,14,51),(0x3ff44,15,50),(7707,20,50),(0x55a07,22,24),(18575,22,50),(0x1b44e,22,51),(35485,22,53),(66376,24,25),(0x24d0a,24,29),(0x17581e,24,35),(0x254c23,24,36),(85788,24,44),(18611,24,50),(0xb5e5f,24,53),(0x5486b,24,54),(0x1e440,25,49),(83305,27,50),(11191,29,29),(33191,29,50),(35600,29,51),(91080,31,51),(0x3802f,32,36),(0x97ab7,32,46),(0x5be46,32,47),(0x52b31,32,48),(15420,32,50),(0x221f8,32,52),(0x1035b2,33,36),(0x2c6aa,33,44),(0x2ae36,33,48),(31975,33,51),(0x2dc3f,33,53),(0x9cd7d,35,49),(0x2c966,35,52),(0x9dc06,36,47),(0x54583,36,48),(0xdf0ae,36,49),(0x3cbf3,43,48),(0x187f6,43,49),(0x9a711,45,45),(72089,46,51),(0xdd056,46,52),(67075,47,50),(24116,47,51),(0x7e281,47,52),(68538,47,53),(0xaca21,48,52),(0x2ee78,49,50),(64912,49,51),(0x2dcaf,49,52),(0x229b0,50,53),(0xb7597,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(44882,![2,1,2,2,2,4,-2,-4,-4,-3,-2,0,2]),(541,![21,12,20,17,16,36,-16,-40,-38,-34,-24,4,23]),(1088,![30,18,29,-5,-19,-21,-24,26,-28,-21,27,18,-40]),(178,![12,-15,4,-40,12,-10,14,-14,-21,10,31,12,27])]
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
theorem conclusion : AffineWireTree.Solves t8644 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8644

namespace W113Vega13.C00.N8647
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8647
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8647.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x5a9e9,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201360130012c06]⟩,⟨2,24289,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1360130012b06012c02]⟩,⟨2,0x1e75b,0x110101201110,[.raw 2 0x35ddf57 23 0xa32052f282e01270a210220021f021d10192813012d02]⟩,⟨2,0x3927a,0x1000210101100,[.raw 2 0x1ff775f 22 0x13702012a01290128012701261421461d141a01af11]⟩,⟨2,2134,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137020404012c02]⟩,⟨2,61271,0x1001010210001,[.raw 2 0x1f77dfd 23 0x12d020a32052f282e01270a210220021f021d10192813]⟩,⟨2,0x2994c,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13602013002]⟩,⟨2,11943,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1360130012c06012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8647.length) := [(4594,0,0),(10442,0,1),(9670,0,2),(9878,0,3),(10443,0,4),(10534,0,5),(10323,0,6),(9560,0,7),(9720,0,8),(9639,0,9),(9856,0,10),(9719,0,11),(10399,0,12),(0x14b3bc,0,49),(4685,1,1),(10014,1,2),(9898,1,3),(9825,1,4),(9858,1,5),(9499,1,6),(9922,1,7),(10344,1,8),(10335,1,9),(9912,1,10),(9933,1,11),(9383,1,12),(4811,2,2),(9990,2,3),(10479,2,4),(10475,2,5),(9999,2,6),(9548,2,7),(9939,2,8),(9915,2,9),(9790,2,10),(9611,2,11),(9975,2,12),(4895,3,3),(9884,3,4),(10003,3,5),(9894,3,6),(9861,3,7),(9974,3,8),(9912,3,9),(10001,3,10),(10010,3,11),(9824,3,12),(0x13f34f,3,13),(0x6177c,3,26),(0x2720d,3,32),(0xe4269,3,33),(0xad65f9,3,35),(0x305729,3,43),(0x2e87b5,3,45),(0x251511,3,49),(0x245cd2,3,51),(0x2487a,3,54),(4503,4,4),(8944,4,5),(9860,4,6),(10481,4,7),(10116,4,8),(10262,4,9),(10045,4,10),(10418,4,11),(9934,4,12),(4359,5,5),(9915,5,6),(10437,5,7),(10272,5,8),(10540,5,9),(9896,5,10),(10361,5,11),(10056,5,12),(4796,6,6),(9953,6,7),(10179,6,8),(10146,6,9),(9993,6,10),(9982,6,11),(9462,6,12),(0x67c6f,6,46),(4590,7,7),(10441,7,8),(10507,7,9),(9578,7,10),(9517,7,11),(9979,7,12),(4476,8,8),(8734,8,9),(10424,8,10),(10145,8,11),(10106,8,12),(4186,9,9),(10569,9,10),(10166,9,11),(9958,9,12),(4787,10,10),(9701,10,11),(10125,10,12),(4797,11,11),(10012,11,12),(4584,12,12),(0x50006,13,46),(3868,13,47),(0x72d78,13,53),(10746,14,47),(35361,14,54),(0x2198c,17,29),(40231,17,47),(0x3d31c,19,55),(76417,20,47),(78213,20,55),(0x44e80,21,47),(8240,21,55),(0x89bb9,22,43),(0x5216f,22,49),(0x4625c,22,55),(26172,23,47),(0x3da03,23,55),(55503,24,35),(0x96c87,24,46),(0x72bbb,24,55),(0x6369a,25,43),(39720,25,46),(98938,25,55),(0x1b2e30,29,33),(0xb6872,29,35),(0x5caa8,29,46),(0x632f8,29,47),(0x4d9e9,29,48),(0x4c7d1,29,49),(0x245cd,30,47),(0x2022e,32,50),(0x6c22a,32,55),(0x2566d,33,47),(0xaa2e0,33,50),(7931,33,54),(0x2b1675,33,55),(0x5a441b,35,43),(0x1675b7,35,50),(0x60221e,35,53),(0x14ef39,36,43),(0x2247e9,36,49),(0x23d203,36,53),(47589,37,47),(26549,38,47),(0x1b0d3,43,44),(0x15319d,43,46),(0xf3d57,43,50),(0xdf18a,44,49),(0x1328ee,44,53),(0xde4a0,45,53),(0xdb08d,46,51),(7459,46,53),(0x40ce3,47,50),(0x65960,47,53),(0x444d8,48,48),(0xb474f,48,53),(0x12e9d8,48,55),(0x18c31c,49,50),(0x6eab0,49,53),(0x2c843,49,54),(0x6b834,50,50),(0x1809e5,50,51),(88839,50,54),(0x7b8a8,53,55),(0x5ab4b,54,54),(0x90d7c,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(16627,![3,0,2,0,-1,-1,-2,-3,2,4,-2,1,2]),(1532,![22,11,-14,40,15,-20,14,19,-12,5,-12,-15,29]),(336,![26,-18,14,0,-29,-36,-12,4,30,40,-9,7,-8]),(1006,![15,5,21,0,-27,-23,1,40,-30,-36,23,25,-2]),(1258,![22,-30,-4,0,13,20,-25,2,-1,-11,10,-3,-40])]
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
theorem conclusion : AffineWireTree.Solves t8647 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8647

namespace W113Vega13.C00.N8648
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8648
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8648.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,63156,0x2110101001110,[.raw 2 0x35ddf57 6 0x13202012d02]⟩,⟨2,0x3f6bc,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201360130012c06]⟩,⟨2,0x1ccab,0x1020110101100,[.raw 2 0x1fd775f 8 0x131022404013702]⟩,⟨2,67840,0x1001010100120,[.raw 2 0x1f777df 10 0x1340201370224020306]⟩,⟨2,0x1b65d,0x1001010101120,[.raw 2 0x1f7775f 12 0x1360130012f060137022404]⟩,⟨2,75406,0x1001010210001,[.raw 2 0x1f77dfd 23 0x12d020a32052f282e01270a210220021f021d10192813]⟩,⟨2,94422,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,41688,0x110101010021,[.raw 2 0x35dddfd 12 0x13702240401360130012f06]⟩,⟨2,51135,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1360130012c06012b02]⟩,⟨2,0x1ab0c,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13002013602]⟩,⟨2,7106,0x121001010011,[.raw 2 0x377ddf5 8 0x137020131022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8648.length) := [(8350,0,0),(16644,0,1),(16726,0,2),(16666,0,3),(16658,0,4),(16901,0,5),(16632,0,6),(16537,0,7),(16505,0,8),(16446,0,9),(16565,0,10),(16624,0,11),(16897,0,12),(0x363531,0,36),(0x22e41,0,49),(8340,1,1),(16618,1,2),(16639,1,3),(16690,1,4),(16593,1,5),(16670,1,6),(16643,1,7),(16660,1,8),(16705,1,9),(16655,1,10),(16688,1,11),(16623,1,12),(8434,2,2),(16682,2,3),(16740,2,4),(17125,2,5),(16610,2,6),(16353,2,7),(16455,2,8),(16189,2,9),(16470,2,10),(16558,2,11),(16983,2,12),(0x3b4a3d,3,3),(16702,3,4),(16661,3,5),(16608,3,6),(16592,3,7),(16620,3,8),(16621,3,9),(16612,3,10),(16646,3,11),(16638,3,12),(94897,3,13),(0x1ff15,3,15),(89235,3,16),(0x8dd3f,3,24),(0x226985,3,36),(4403,3,40),(0x2c9801,3,45),(0xde2cc,3,49),(0x194da1,3,54),(8353,4,4),(16783,4,5),(16561,4,6),(16491,4,7),(16562,4,8),(16476,4,9),(16549,4,10),(16675,4,11),(16797,4,12),(8849,5,5),(16531,5,6),(16054,5,7),(16109,5,8),(15685,5,9),(16237,5,10),(16387,5,11),(17446,5,12),(8343,6,6),(16753,6,7),(16707,6,8),(16748,6,9),(16751,6,10),(16660,6,11),(16541,6,12),(0x47586,6,36),(0x2375f6,6,46),(8538,7,7),(16940,7,8),(17228,7,9),(16935,7,10),(16739,7,11),(16194,7,12),(8456,8,8),(17105,8,9),(16881,8,10),(16773,8,11),(16232,8,12),(8767,9,9),(17014,9,10),(16858,9,11),(15934,9,12),(8426,10,10),(16735,10,11),(16307,10,12),(8360,11,11),(16427,11,12),(8641,12,12),(0xba586,12,47),(11663,13,29),(48058,13,31),(98806,13,33),(75031,13,53),(50313,18,47),(0x2a6cc,21,47),(31399,22,24),(0x47e8e,22,43),(0x2ef5b,22,49),(6342,23,47),(74956,23,50),(0x9ecb0,24,25),(0x40d26,24,35),(0x35c40,24,44),(0x10224e,24,46),(98019,24,50),(25943,24,54),(88019,29,32),(32691,29,43),(0x22284,31,47),(36939,31,49),(15393,31,50),(0x19440,31,54),(10548,32,44),(0x2a6c3,32,46),(95614,32,47),(0x101bd5,35,36),(0x1c0780,35,47),(0x608f9,36,36),(0x3bd71d,36,43),(0x4eaf3,36,46),(0xa79d7,36,47),(0xd24ed,36,48),(0x2b6222,36,49),(0x6e2ee,36,50),(0x2eba47,36,53),(12667,38,50),(30410,39,50),(9823,39,53),(13915,40,50),(491,40,53),(1897,40,54),(0x163362,43,46),(73093,43,47),(0x5e8cc,43,50),(0xe1e24,44,53),(0x9870a,45,45),(0xd430a,45,46),(90354,45,54),(0xc6009,46,47),(0x5dd9e,46,48),(0x6e30c,46,49),(0x4556b,46,52),(0x581b8,46,53),(0x3f921,47,51),(0x260c5,47,53),(0x2f308,47,54),(0x40312,48,48),(0x58ac7,48,53),(53166,49,49),(0xb2ba8,49,54),(0x23919,52,52),(0xd8994,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1071,![10,-1,18,1,7,40,-5,-24,-20,-37,-16,-9,31]),(429,![1,24,-1,17,40,-17,-29,-28,-4,9,-18,24,-8])]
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
theorem conclusion : AffineWireTree.Solves t8648 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8648

namespace W113Vega13.C00.N8651
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8651
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8651.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,63486,0x1001010211001,[.raw 2 0x1f77d7d 34 0x12d0203044b3705360f3505341433192f6e2e0f2b012a0a200c1e121d2a1901871b]⟩,⟨2,38314,0x110121001110,[.raw 2 0x35ddf57 10 0x1380132012c06012d02]⟩,⟨2,77025,0x110101201110,[.raw 2 0x35ddf57 27 0x5360f32052f142e0a230421061e021d0419021502132317012d02]⟩,⟨2,0x1b993,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020132012d012c06]⟩,⟨2,0x2eeb3,0x1001010200110,[.raw 2 0x1f77fd7 23 0x1340205360a2e012814241e230821021d02190a001e13]⟩,⟨2,0x36642,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1380132012d06012c02]⟩,⟨2,16126,0x110121000110,[.raw 2 0x35ddfd7 12 0x1380137012c06012d020304]⟩,⟨2,25012,0x110101200110,[.raw 2 0x35ddfd7 34 0x4b3705360f3505341433192f6e2e0f2b012a0a200c1e121d2a1901871b012d020304]⟩,⟨2,38163,0x1102111000,[.raw 2 0x3f5f57f 10 0x1360201330132012d06]⟩,⟨2,73078,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013302]⟩,⟨2,34322,0x1211011000011,[.raw 2 0x1d75ff5 10 0x132012d012c06012b02]⟩,⟨2,33896,0x110101211001,[.raw 2 0x35ddd7d 23 0x5360a2e012814241e230821021d02190a001e13013402]⟩,⟨2,330,0x110100201110,[.raw 2 0x35dff57 12 0x12e02010401330130012d06]⟩,⟨2,39506,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,32736,0x1110010200111,[.raw 2 0x15f7fd5 12 0x1330132012d022208013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8651.length) := [(1444,0,0),(3566,0,1),(3493,0,2),(2882,0,3),(2532,0,4),(2800,0,5),(2138,0,6),(3512,0,7),(2485,0,8),(2945,0,9),(2444,0,10),(2669,0,11),(3547,0,12),(1353,1,1),(2715,1,2),(2886,1,3),(3868,1,4),(3396,1,5),(2396,1,6),(1988,1,7),(2309,1,8),(2249,1,9),(4088,1,10),(2909,1,11),(3805,1,12),(1406,2,2),(2909,2,3),(2936,2,4),(2913,2,5),(2696,2,6),(3064,2,7),(2508,2,8),(2487,2,9),(3734,2,10),(3033,2,11),(3350,2,12),(0x19a64c,2,46),(1440,3,3),(2895,3,4),(2885,3,5),(2920,3,6),(2903,3,7),(2883,3,8),(2879,3,9),(2923,3,10),(2909,3,11),(2882,3,12),(0xad58a,3,13),(0x5f137,3,17),(83235,3,24),(0x8aeb7,3,33),(0x42a9d3,3,43),(0x1bb061,3,45),(0x58c71d,3,49),(1884,4,4),(3140,4,5),(3130,4,6),(1745,4,7),(2653,4,8),(2958,4,9),(2796,4,10),(2437,4,11),(2077,4,12),(0x10b6a3,4,54),(1425,5,5),(3173,5,6),(2535,5,7),(2706,5,8),(2937,5,9),(2939,5,10),(2748,5,11),(2189,5,12),(1601,6,6),(2323,6,7),(3713,6,8),(3251,6,9),(2044,6,10),(2853,6,11),(2756,6,12),(53711,6,55),(2170,7,7),(2807,7,8),(2778,7,9),(3077,7,10),(3472,7,11),(3930,7,12),(1802,8,8),(3271,8,9),(2531,8,10),(3186,8,11),(1907,8,12),(1429,9,9),(3083,9,10),(3002,9,11),(2866,9,12),(1020,10,10),(2503,10,11),(3320,10,12),(0xb3af3,10,54),(1392,11,11),(3085,11,12),(1079,12,12),(0x373bf,12,24),(0x28f71b,12,43),(0x223988,12,49),(0x231566,12,53),(0xa6f65,13,50),(22054,13,53),(77684,13,54),(39691,14,50),(0x19af2,17,46),(68759,22,43),(75585,22,56),(0xe2231,24,35),(0x18e8fd,24,36),(0x45649,24,45),(0x2fbbc,24,46),(34504,27,55),(10573,29,32),(6731,29,35),(0xae38a,29,43),(0xb6f01,29,49),(29546,29,50),(0x2f53a,29,51),(49167,29,54),(0x5972c,30,55),(89981,31,55),(0x67c19,32,46),(0x2420b,32,54),(0x2971b4,33,36),(0x29f6e,33,44),(10305,35,47),(3758,35,53),(13191,35,54),(0x374061,36,43),(0x390d38,36,49),(0x4d6af,36,51),(0x2ba133,36,54),(0x59389,36,56),(53783,43,45),(79726,43,46),(0x9fc84,43,47),(0x84fc1,43,48),(0x2854f,44,51),(0x50786,44,53),(0x2df8d,44,56),(0x3bbbe,45,49),(0x8b1f0,45,53),(0xa8095,45,56),(0x4dc95,46,49),(0x12f0f9,46,51),(0x59e18,46,56),(63043,47,47),(0x129dfc,47,49),(0xf63ce,47,55),(56723,51,55),(0x577ea,52,56),(77602,53,55),(0xd34f6,54,54),(0x5b308,54,55),(0x6850b,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(71,![7,-40,-15,0,-29,-13,18,32,20,3,4,16,-4]),(614,![25,-40,-27,0,-15,-12,29,22,9,-10,38,13,-12]),(2352,![1,24,7,0,-13,-15,9,8,-14,8,-2,5,-40]),(88,![23,13,19,0,-23,-10,-30,40,-28,-10,13,1,31]),(90376,![2,-2,-1,0,-4,-1,2,3,1,0,1,0,-2]),(1539,![14,-40,-14,0,10,6,0,-25,0,-5,23,30,0])]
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
theorem conclusion : AffineWireTree.Solves t8651 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8651

namespace W113Vega13.C00.N8652
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8652
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8652.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x12e09150e6aac,0x1200100111100,[.raw 2 0x1fdf55f 10 0x132012d012b06012c02]⟩,⟨2,0x7dbc0b5b4337a20,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b020138020704]⟩,⟨2,0x48a30b112e92bbc,0x1001010210001,[.raw 2 0x1f77dfd 29 0x12d020538053705360532052f0f2e04210220061e0419021602131e19]⟩,⟨2,0x35ce77e16d3e00c,0x2001010110001,[.raw 2 0x3f775fd 6 0x12d02013202]⟩,⟨2,0x3cda21c9cb8b1f0,0x1211011000011,[.raw 2 0x1d75ff5 8 0x138020704012b02]⟩,⟨2,0x5764ef0431130e4,0x2110101001110,[.raw 2 0x35ddf57 6 0x13202012d02]⟩,⟨2,0x84113cf495e8c0,0x1011011200011,[.raw 2 0x1d75ff5 35 0x191383c365f313c2e782c022802e8240a1e741922162c150a1401aa0a03901b012b02]⟩,⟨2,0x8803b086abbabbc,0x1001010200110,[.raw 2 0x1f77fd7 27 0x1340205380a36232e0a2d02281e2428231421021f021d0a193c17]⟩,⟨2,0x3cf2d8ea406aecc,0x1001010201110,[.raw 2 0x1f77f57 27 0x132012f012d0605380533052e0a2d14240420021d021c02190f13]⟩,⟨2,0x4efe2016d39930,0x1210111100,[.raw 2 0x3f7755f 19 0x52f052d0220021f021d04180a0d0138022404]⟩,⟨2,0x15886000d98f8c0,0x1112001000011,[.raw 2 0x15fdff5 17 0x13802052f052d0220021f021d04180a0d]⟩,⟨2,0x9f88b1586609418,0x2110111100,[.raw 2 0x3fd755f 17 0x52f052d0220021f021d04180a0d013802]⟩,⟨2,0x26226ce8827e034,0x200110111100,[.raw 2 0x3fd755f 8 0x12b020704013802]⟩,⟨2,0x20fc06ce76cce44,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x1494049997c868,0x1010101120,[.raw 2 0x3f7775f 10 0x12f0201380224020406]⟩,⟨2,0x2341e96a91d8f64,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0x9c91acde9e371c,0x110012001111,[.raw 2 0x35f7f55 12 0x13302030401370136012d06]⟩,⟨2,0x3afe0154fe818c4,0x1110012000111,[.raw 2 0x15f7fd5 10 0x1330132012d06013602]⟩,⟨2,0x7ce715b72cf60,0x1110101010021,[.raw 2 0x15dddfd 10 0x1380224020406012f02]⟩,⟨2,0x7ae1f333750c7c,0x101001210011,[.raw 2 0x377ddf5 21 0xa380533052f0f2b021d021c06190f0f0131022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8652.length) := [(0xd13de9fed4e0778,3,15),(0x3ac85b420ced5d80,3,24),(0x13c90d4071aa1400,3,26),(0x32e026c07b06c9c,3,38),(0x569fd65fc82eac,3,40),(0xe4a0363b9b865c,3,41),(0x13008317844890f4,13,47),(0x5b2a84fcf7f2680,13,49),(0xb4c4023298281cc,13,50),(0xa36faf81831e7b8,13,53),(0x49ad1e92aa29636c,13,56),(0x2616202574ef9b0,14,31),(0x42ebd707eec1ab78,14,36),(0x283d422ef4f6b9c,14,44),(0xaad1abe28b11490,14,47),(0x6c13b02c825d99c,15,47),(0x81c94162713baf0,15,49),(0x141acbee8675ae0,16,24),(0xe1f571cc5448818,16,43),(0x150395f72dbce698,16,53),(0x1a155b0ad437578,16,55),(0x1f9c3802a1d7e988,17,36),(0x4163e8aed1d8e74,18,43),(0x6db4859629e88f8,22,24),(0x1bae7a0b19f3e680,22,36),(0x6e11a39df702d7b8,24,36),(0x1dd04ac460a8bae4,24,45),(0x120a976a84cb15f4,24,47),(0x2b78550125fe39a8,24,56),(0x56ddaca27cf4ac4,25,49),(0x50705e0b4c97808,25,50),(0x4b9a29c0be86c48,25,53),(0x1f6defbc3f20184,26,43),(0xaac2eb40cb4f82a,26,47),(0x5c131fd33e34a0,29,33),(0xadebf6527fba31c,29,50),(0x1a3628edaf2234c0,29,54),(0x122efaf39524f08,30,49),(0x14840ccf0448e04,30,53),(0x27c2eb1b2925408,30,55),(0x9993b4e63d97650,31,31),(0x45253d004176d84,31,44),(0x1c3656add91b78f0,31,49),(0x12721378a8b4635c,32,46),(0x6263525152515c,32,53),(0x15f9a4d1a0002884,32,54),(0x2c9078023b699fc0,33,36),(0x927a5e820291df8,33,43),(0x918f91ef1f1b5f0,33,45),(0x612fdbeb5434e20,33,46),(0x1facee1eeb70868,36,38),(0x29585804860e9fc,38,46),(0x586243aa7df0b8,38,47),(0x20e80248fb2b76,38,56),(0x1e7856d2193a685,39,47),(0x730c4032983702,40,49),(0x23b437ea3bf154c,43,43),(0x1642006ecd1299ce,43,50),(0xedb68242b3a8274,43,56),(0x1db0772cc949b34,44,51),(0x545ee84b8be2014,46,51),(0xec80188eb7aead,47,50),(0x37d384ba5d2905f7,47,52),(0x236d7a90a1013429,47,55),(0x30fe16a37de778c,48,54),(0xb5b775ed0021d10,49,51),(0x5dec5940769702c,50,52),(0xfde584ac723c21c,52,55),(0xa56e1752feea200,53,54),(0x16003d0919fd9e66,54,54),(0x26cf8c25126f3880,55,55)]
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
theorem conclusion : AffineWireTree.Solves t8652 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8652

namespace W113Vega13.C00.N8657
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8657
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8657.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x308428f5ef36c81368853ae86,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x25cd289cabce291714f870a24,0x1001010121000,[.raw 2 0x1f7777f 25 0x13b0201e13801e1350b2a0229022601dc21141a5a0d05d511]⟩,⟨2,0x16c7914cc0163316bdd915f4a,0x1001010211000,[.raw 2 0x1f77d7f 19 0x13b02053505330f2e021f0219021504130f0f]⟩,⟨2,0x387d6cba5469e531c90cb09a,0x2101111000,[.raw 2 0x3fdd57f 21 0x136020a390534052e052d041d0218040e140c0f11]⟩,⟨2,0xe118d5c8ded885aa7d40ab48,0x1102111000,[.raw 2 0x3f5f57f 8 0x136020133020c04]⟩,⟨2,0x172672bb680b4705f4c93e6fe,0x1001010120001,[.raw 2 0x1f777fd 25 0x12d020a3b053805350a32052f02210220021f021d020d0f15]⟩,⟨2,0x20e59c21e54574ccc23650996,0x110010002111,[.raw 2 0x35f7fd5 6 0x13902013002]⟩,⟨2,0x132b7dfe7398fe46ad2cc176a,0x100100121100,[.raw 2 0x37df75f 12 0x12b02013b0135012c020c08]⟩,⟨2,0x3b62cce6edfa882668265b3e8,0x1001010200110,[.raw 2 0x1f77fd7 25 0x13402053a053605330a2e012814241e230821021d02191e15]⟩,⟨2,0x295d5420a932a9f55c02cd80,0x1110101002110,[.raw 2 0x15ddfd7 6 0x13202013702]⟩,⟨2,0xd5bbed7450853522f75b0784,0x1110101001120,[.raw 2 0x15ddf5f 25 0x13202023b033901380135042f022e042d0424021d02190715]⟩,⟨2,0xb4e0c4ead178435a69580cbe,0x1100100121100,[.raw 2 0x17df75f 12 0x12b020c04013b0135012c06]⟩,⟨2,0x300c148634d98f884e682db50,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13b0224020206012c02]⟩,⟨2,0x8e0df92c008219730cd99bda,0x110101020111,[.raw 2 0x35ddfd5 25 0x1e13801e1350b2a0229022601dc21141a5a0d05d511013b02]⟩,⟨2,0xd08ec88da4f1c029a20a0e14,0x110101200111,[.raw 2 0x35ddfd5 19 0x53505330f2e021f0219021504130f0f013b02]⟩,⟨2,0x4f0433755974534004b840,0x110121000111,[.raw 2 0x35ddfd5 26 0x193819352833022a01291e24281f061b0a180a0d019b15013b02]⟩,⟨2,0x5d59d77a4ba7cd58594fa9d6,0x110010001121,[.raw 2 0x35f7f5d 25 0x13902023b01380135043403320430022e0424021d02190715]⟩,⟨2,0x16b068672ccac9ddfbf1eae48,0x1201101110000,[.raw 2 0x1f5d5ff 12 0x1380130012c020c08013902]⟩,⟨2,0x2567a2f2d00fa0cfdfb2d502,0x210010001111,[.raw 2 0x3df7f55 12 0x1390201380130012c020c08]⟩,⟨2,0x4226a8fcd4caed9f03bc690,0x110020001111,[.raw 2 0x35fff55 25 0x139020f3b0538143605350534052d05252824080e020d1415]⟩,⟨2,0x11ab1a748ee857ddf3358011c,0x110101201110,[.raw 2 0x35ddf57 27 0x5360f32052f142e0a230421061e021d0419021502132317012d02]⟩,⟨2,0x9a788c9853cb479d56768dbe,0x21010110001,[.raw 2 0x3f775fd 14 0x13b0135012e012d012c0a013202]⟩,⟨2,0x17f2b1f27ea40cbc8a5bc4dbc,0x110101211001,[.raw 2 0x35ddd7d 25 0x53a053605330a2e012814241e230821021d02191e15013402]⟩,⟨2,0x4c4c914c689df054210a717e,0x11011020011,[.raw 2 0x3d75ff5 12 0x13b0135012c06012b020c04]⟩,⟨2,0x1948ed046bd45b7a9544532e4,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8657.length) := [(0x5029f6b81868b3d9d5616458c,13,14),(0xa556f1baae5a88c38f4c6c64,13,18),(0x97d6cef2461aff160fcf048,13,29),(0x9a594352b28df349d53059e68,13,50),(0xf2b4abae3ce36cbfdcac6018,14,29),(0x834fb11bb437fc7f8723e8a4,14,40),(0x2de3763a31af8ebbab5b5948,14,41),(0x3ac57119f5c31a4c9c7c0ee84,14,44),(0x44959b7be9ca5d71038c06e6,15,46),(0xcadc8b0e8366d9191b1db8096,15,58),(0x21f3e800a0eccfaae434f011c,16,53),(0x7384c23d78b7a5446ac8ce488,16,57),(0x122df45ca1a430c79dfaa500c,17,29),(0x45265bef6c532147bdc5e4e78,17,50),(0x1c3a7839ceaa32254469b1342,17,56),(0x7cfd3f17a1dd4783db3a0150,18,29),(0x6060ab1e0feac502fbbddfeac,19,53),(0x494e60e913556bce381ac0dec,19,56),(0x12497ac6656d4710c72d3b6d0,21,36),(0x2332fea369806c0223645cc88,22,36),(0x2d1799f0ed5dbcbf1323d0ed6,22,53),(0x20d7e9fafb129e325bb6b3358,22,56),(0x54cc47771d2e5bee6f137b26c,24,25),(0x30f2321ee7e4719fc67cd6774,24,52),(0x69e8520e3d17e496f5411306,25,48),(0x1cce99e074c362b1ed280a876,25,53),(0xb64776d8d3367746e155fb4e,25,58),(0x35267e1af6911f282925ca938,26,46),(0x34ea700543c5e07e10158eb26,26,50),(0xeeccab431813cb2930c1d36a,26,52),(0x33e0e4157158bbe6b0cb29936,26,56),(0x1bc81b25647ff3a9b380c9228,26,58),(0x67cba8d7bb0cf864d13ef874e,26,59),(0x20b6d4611a1050bb3528ceab8,27,46),(0x134f11930a7968f3aaced1b7c,29,29),(0x41c56078cdf117fea7b1b950,29,32),(0x900595233192a6c44df148f8c,29,35),(0x526e9245c9fb77b65ac2d7862,30,53),(0x1fee65c3488a055d5f45efd60,31,31),(0x26cc2d4b6d78cd02a71da45e8,31,36),(0x48e142eca61adcce4b3eb92,31,40),(0x27c503f7ea8e49a6174c0f000,31,49),(0x4978133bf23d4c0a127d7122a,32,58),(0x10333f4741e7d12d1c020c0d36,33,46),(0x929be678ffb0dffd4c59879a8,33,50),(0x3c949b5b558512fb5a409042a,36,38),(0x2b946a191c7c025046cb1c913,38,46),(0xbca5cd9c74041579c58f5f9a,38,50),(0x11baea4a1bd83ca947c4aa8f7,38,54),(0xf3796302877e9fb8d0e59064,38,59),(0x1cd1a5c77e4fbe614d5904b9c,39,52),(0x256d1b182fd2de6524976528,39,56),(0x67fdccbd54d70bbd6f9c87c,40,40),(0x58ea6a20680c1fa657f7c68c,40,51),(0xd37a6b41217e8dabb86db12c,40,54),(0x8d9efe601278493ac4de036f,40,55),(0xb9e2e26428f95fcc7aee604,41,49),(0x1c347a6e27d1897079374308,41,50),(0xc31a1c4dad466a2b865d6545,41,53),(0x14fb58a45ea1596e83d35fa56,41,54),(0x70e25ee132f686d737cbd11a,41,57),(0x2a44d512507379cc1fee4e39,41,58),(0xed6e78bfb04388558eaebf5b,41,59),(0xdfbdf10052bee85f04285d97,42,46),(0x27a359f876a4bd78c496b495,42,53),(0x6334273c9d7f969d088fffc51,52,52),(0x10182690c6cb7908ad4ef0fa7,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 121
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t8657 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8657

namespace W113Vega13.C00.N8659
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8659
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8659.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0xa007e9327642370323341e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2a0c11f796b5bce45b246,0x120111100,[.raw 2 0x3fdf55f 10 0x13c020404012c020c04]⟩,⟨2,0x13b554ea65825f2c8abd84,0x110101001112,[.raw 2 0x35ddf57 10 0x13b0137013206012d02]⟩,⟨2,0x2db536c0404ec39d874ffe,0x110121001110,[.raw 2 0x35ddf57 23 0x283c0a32052f01270a210220021f021d100d2813012d02]⟩,⟨2,0x4ff90d5b513b5eec349792,0x1001010200110,[.raw 2 0x1f77fd7 27 0x134020a3b053a05370a361e2e0328322450231821041d08195517]⟩,⟨2,0x8ef5e90c9df04f951ef752,0x210101100,[.raw 2 0x3ff775f 33 0x13c0201dc3a553501aa32042a0621661d141422131411220f0e0e01800d048d19]⟩,⟨2,0x7befbcbe89054fa18bee82,0x120101100,[.raw 2 0x3fdf75f 22 0x13c02012a01290128012701261421141a460d01af11]⟩,⟨2,0x23938321459bd41cb25c42,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x6a7b29d4133d1761c64ca,0x1110100201100,[.raw 2 0x15dff5f 29 0x12e020c0405381e37053505330f2f02210620061e081d061b20195017]⟩,⟨2,0xafa37abdf93ef11b85668,0x1110101001210,[.raw 2 0x15ddf77 25 0x132020a3c2338373705361e350a340a310f2d0211120e3c15]⟩,⟨2,0x1dd8b82612392c65833520,0x1010110201,[.raw 2 0x3f775fd 25 0xa3c2338373705361e350a340a310f2d0211120e3c15013202]⟩,⟨2,0x414a212b98886d0d73c95a,0x1001020110001,[.raw 2 0x1f7f5fd 23 0x12d02283c0a32052f01270a210220021f021d100d2813]⟩,⟨2,0x2e565a4a5a066d61191f4c,0x1001010210001,[.raw 2 0x1f77dfd 27 0x12d02053b05360f32052f462e02270a231621041e021d1a195017]⟩,⟨2,0x633751bce908481c23780,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d02013b0137013206]⟩,⟨2,0x58eab74c41c4a46a0ad8c,0x1001010111002,[.raw 2 0x1f7757f 8 0x137020c04013b02]⟩,⟨2,0x2133886765e8eeda74708c,0x110101000112,[.raw 2 0x35ddfd7 8 0x13b020137020c04]⟩,⟨2,0x1a8c713580b1d646c2313e,0x110010001211,[.raw 2 0x35f7f75 21 0x13902013c04380335013401310730012d020e0611]⟩,⟨2,0x20594f899909a351c96eac,0x210010001111,[.raw 2 0x3df7f55 12 0x1390201380130012c020c08]⟩,⟨2,0x2268625bac1cc64cd2b376,0x110010002111,[.raw 2 0x35f7fd5 6 0x13902013002]⟩,⟨2,0x5a7209029a034825f228,0x1102111000,[.raw 2 0x3f5f57f 8 0x136020133020c04]⟩,⟨2,0x1fafd039a37f26f9d7fbb6,0x2101111000,[.raw 2 0x3fdd57f 21 0x136020a390534052e052d041d0218040e140c0f11]⟩,⟨2,0x3b53836496c11b61d6006,0x1201101110000,[.raw 2 0x1f5d5ff 12 0x1380130012c020c08013902]⟩,⟨2,0x1ae3a10a1860b8dd9400f4,0x1011010201100,[.raw 2 0x1d77f5f 23 0x13102053c0539053805320a240a23041d041902120a13]⟩,⟨2,0x3ae2dfb643e9ae7bcd37e,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x2ff3b4c40841ca916efb88,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x335f2ab9955e7338644274,0x110101211001,[.raw 2 0x35ddd7d 27 0xa3b053a05370a361e2e0328322450231821041d08195517013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8659.length) := [(0xbfcc4f01beac763a2f1314,13,14),(0x6dc8abc37ab36c800ca950,14,29),(0x106a12919e07ca58e6585a,14,40),(0x44ca068bf76eb1b0313a80,14,44),(0x488b7568dcee39af30cd46,14,57),(0x19473716caaad1dafcc6abc,15,35),(0xa767c8d5a0c80f8dba15ea,15,57),(0x7a98b04db40eeac62febd2,15,58),(0x98db8dc6db9e75fa39700,16,26),(0x7608a799b64b887db7086c,16,33),(0x523efe68fa08331c10d55c,17,29),(0xda16096090dab565003742,17,50),(0x60e00797f903d07a857c8a,17,58),(0x49cc0c1621f587fa8eb944,18,29),(0x1190a3aebfed4b95e014588,19,56),(0x198a766c26f89e3db47b0c,21,29),(0x642934eb345e52050d3bc,21,60),(0x6b86588c4d297b32902528,22,24),(0x2f0b9080a8deceebc83668,22,29),(0x1b0308b45a6ecc397ba884,22,33),(0x929815b984f11d0a1d40c4,22,56),(0xb23269157b29c8a433b416,22,57),(0xca14feab85295908418ab8,24,35),(0x4b1585b85b176b1cce6aba,24,58),(0x4a7a633e2cb7ba2f42dd6c,25,26),(0x2bc043e301462c504faf52,25,53),(0x1618b869b81e614ff8d7908,26,35),(0x646e82cd6bb37353674ca2,26,50),(0x7fb9259ba1209436b0bf7c,27,60),(0x3f5459d8d7e12cfc76ded4,28,33),(0x3c2014f4da65af1727f1b6,28,55),(0x9718072d27af294290e54,28,56),(0x599d71b087be928baaafd4,29,32),(0x32dbe139168b3351db161e,30,53),(0x1bd118f3a7f0b6d8b0197e,31,49),(0x2b748b7159c7497f543dce,31,57),(0x7b74af95085f3a105f6374,31,60),(0x16f695009b0fd34720001c,32,32),(0x8350d8430e4d3eef1f0e04,32,56),(0x6262c6fdea8efc13cb36a,33,40),(0x83a51400ee69ebfab4d062,33,46),(0x4cee09c6c1702d4d98d34a,35,38),(0xf529d0bf7c208407d67ef,38,46),(0x3f93350cff69c7550833f1,38,50),(0x1f4c1ffd453c0cd38bff62,38,54),(0x11aef242e7aed9e4d0ea5b,38,57),(0x1677dde527c82fc89e396d,38,58),(0x4d3c923038a496c7344d5e,38,60),(0x108db5ac6fcac8feaaa993,39,50),(0x791f7153a0c767d1a899,39,53),(0x13210f9ccc98360aaed160,40,45),(0x113c779b624ce2e9564191,40,49),(0x1094886e97db33c0034ff3,40,55),(0x22ced876ed9a7e6db93d3,40,58),(0x9b8a2af0068ec6c4e151,40,60),(0x2cd932a79c719373c88111,41,49),(0x26230f1b5ff5bae33c088,41,53),(0x39ddeb3870aafecb64be9a,41,54),(0xf2702334dd696fe265f2d,41,56),(0x2c113c2e89267c2665e18f,42,50),(0x140c87528d56f8a3753428,42,53),(0x1549cfaf537f980da2e139,42,57),(0x1d9a49c95ec631ea868523,42,60),(0x10cc6083e26db058bbc8f70,47,47),(0x32e0f1db2b5702e80f718c9,52,52),(0x1eaf59c822250ba50fabc10,60,60)]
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
theorem conclusion : AffineWireTree.Solves t8659 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8659

namespace W113Vega13.C00.N8660
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8660
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8660.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x4ba52,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x24488,0x110101001112,[.raw 2 0x35ddf57 10 0x13b0137013206012d02]⟩,⟨2,0x26834,0x1001010100120,[.raw 2 0x1f777df 12 0x13402013c01390136022408]⟩,⟨2,5709,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d02013b0137013206]⟩,⟨2,96378,0x1001010111002,[.raw 2 0x1f7757f 8 0x137020c04013b02]⟩,⟨2,38986,0x110100201110,[.raw 2 0x35dff57 10 0x12e020104012d020604]⟩,⟨2,3734,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013602]⟩,⟨2,26363,0x1112010000111,[.raw 2 0x15f7fd5 21 0xa390534052e052d041d0218040e140c0f11013602]⟩,⟨2,7293,0x110010002111,[.raw 2 0x35f7fd5 6 0x13902013002]⟩,⟨2,35372,0x1110010002111,[.raw 2 0x15f7fd5 8 0x139020c04013602]⟩,⟨2,53860,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,72737,0x110101011021,[.raw 2 0x35ddd7d 12 0x13c01390136022408013402]⟩,⟨2,23391,0x110101211001,[.raw 2 0x35ddd7d 27 0xa3b053a05370a361e2e0328322450231821041d08195517013402]⟩,⟨2,19971,0x110101120,[.raw 2 0x3fd775f 8 0x12f022404013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8660.length) := [(5956,0,0),(12151,0,1),(12300,0,2),(11983,0,3),(11887,0,4),(12524,0,5),(12161,0,6),(12068,0,7),(11885,0,8),(11888,0,9),(12013,0,10),(11864,0,11),(12080,0,12),(5901,1,1),(11997,1,2),(12120,1,3),(11720,1,4),(11975,1,5),(12112,1,6),(12393,1,7),(12284,1,8),(12285,1,9),(12212,1,10),(12099,1,11),(12107,1,12),(5920,2,2),(12260,2,3),(12319,2,4),(11599,2,5),(11949,2,6),(12192,2,7),(12259,2,8),(12317,2,9),(12149,2,10),(12378,2,11),(12150,2,12),(0x28b5e1,2,36),(5948,3,3),(11703,3,4),(12313,3,5),(12206,3,6),(12106,3,7),(12054,3,8),(12014,3,9),(12102,3,10),(11857,3,11),(11964,3,12),(0x59c45,3,24),(0x2d6f84,3,49),(5426,4,4),(12594,4,5),(12524,4,6),(12423,4,7),(12261,4,8),(12179,4,9),(12250,4,10),(11557,4,11),(11853,4,12),(5584,5,5),(11959,5,6),(12109,5,7),(12479,5,8),(12487,5,9),(12279,5,10),(12616,5,11),(12127,5,12),(6011,6,6),(11957,6,7),(12101,6,8),(12094,6,9),(12100,6,10),(12305,6,11),(12147,6,12),(5945,7,7),(11905,7,8),(11933,7,9),(11941,7,10),(12068,7,11),(12128,7,12),(5894,8,8),(11804,8,9),(11980,8,10),(12000,8,11),(12114,8,12),(5920,9,9),(11929,9,10),(11899,9,11),(12110,9,12),(6016,10,10),(12079,10,11),(12089,10,12),(5857,11,11),(11940,11,12),(6010,12,12),(0xf21e1,12,57),(0x2332a,13,14),(23688,13,29),(20087,13,40),(0xbd8eb,13,54),(58893,13,57),(0x2acdf,13,58),(79415,14,44),(0x5968e,14,50),(61876,15,54),(0x2af58,15,57),(0x1eab8,16,57),(0x2d48d,17,36),(7826,18,49),(79339,22,56),(0xe7923,24,35),(0x1a2d67,24,36),(0xeff3b,24,44),(0x8e419,24,46),(0x4f244,24,48),(0xd3cc7,24,50),(0x1a4ac,24,54),(37843,24,58),(0x196c5,25,49),(0x3f8b1,25,56),(3241,29,38),(1027,29,40),(0x89a82,29,50),(0x65a2c,29,57),(0x3cd0b,31,50),(0x78602,32,36),(0xb1651,32,46),(0xe3a46,33,36),(0x20c61e,36,45),(0x232430,36,48),(0x19947e,36,49),(0x61b94,36,51),(0x60dcf,36,53),(8741,39,53),(8815,40,53),(44165,40,57),(0x316e1,43,46),(0x47cf3,43,54),(0xa2295,43,58),(36256,44,50),(0xfa16d,44,53),(0x71a96,44,56),(49364,45,47),(0x43b3b,45,49),(72522,45,53),(0xaca5e,46,50),(0x17961c,46,51),(56478,46,53),(0x11f6c4,46,54),(0x3bba1,46,56),(36243,46,57),(0x46433,47,56),(0x919e4,48,54),(0x1e184a,49,52),(0x75561,49,55),(0x141c93,49,58),(0x58620,50,50),(0x86b41,50,57),(98297,50,58),(0xe4fe4,51,52),(65275,52,52),(0xf7af2,52,56),(0xd8078,54,55),(27754,54,58),(0x109a33,56,58),(0xeeb9d,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(69073,![1,-3,-1,-1,-4,-2,1,2,3,3,2,0,-1]),(424,![11,-27,-13,-8,-40,-19,13,22,29,25,17,-2,-8]),(708,![18,-2,-23,16,40,-39,-12,-3,12,14,4,29,7])]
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
theorem conclusion : AffineWireTree.Solves t8660 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8660

namespace W113Vega13.C00.N8663
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8663
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8663.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x5b6d62f10786de0e80,0x1110101001210,[.raw 2 0x15ddf77 30 0x132023c3c3c3b0a3a7338733705363c350f2d022614190211160e01b419]⟩,⟨2,0xc53896df8bf50b2636,0x110101201110,[.raw 2 0x35ddf57 25 0x53a05360f32052f692e03272021021f021d28196415012d02]⟩,⟨2,0x2928826c977710c98e,0x110121001110,[.raw 2 0x35ddf57 23 0x143a053914360a320c1f021d06180610040d2d13012d02]⟩,⟨2,0x6a205b6b693f6065ee,0x112101001110,[.raw 2 0x35ddf57 25 0xa3c05390a361432052f052e0a2c041d021804111915012d02]⟩,⟨2,0x1a0618af4f5208c86e0,0x1001010200110,[.raw 2 0x1f77fd7 23 0x1340205360a2e012814241e230821021d02190a001e13]⟩,⟨2,0xc55fa2691d2e518030,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x50dfb5477d076468e0,0x1001010210001,[.raw 2 0x1f77dfd 25 0x12d02053a05360f32052f692e03272021021f021d28196415]⟩,⟨2,0x32ecc0db7a65657b56,0x1012110001,[.raw 2 0x3f775fd 10 0x1360133012d06013202]⟩,⟨2,0x5be6fbc6784f81f54c,0x120111100,[.raw 2 0x3fdf55f 20 0x13c013a01370130012b0224020c0e012c020c04]⟩,⟨2,0x6c4bc40c1ffb324ad8,0x112101000110,[.raw 2 0x35ddfd7 16 0x13c013801320130012c0a0137020c04]⟩,⟨2,0xa96b29f912e374b68e,0x2100111100,[.raw 2 0x3fdf55f 12 0x13c0130012b06012c020c04]⟩,⟨2,0x17fb8eebe30c02de38,0x1002100110100,[.raw 2 0x1fdf5df 16 0x13c01380130020c0801370132012c06]⟩,⟨2,0xd79908ae2dd7a0540,0x1002100111100,[.raw 2 0x1fdf55f 12 0x13c0130012b020c08012c02]⟩,⟨2,0x7e708396c6410d27da,0x110010002111,[.raw 2 0x35f7fd5 6 0x13902013002]⟩,⟨2,0x22849b66dadb4b1cc6,0x110010001211,[.raw 2 0x35f7f75 27 0x13902013c013b013a05380335013401310930012d0224020e0717]⟩,⟨2,0xd75a7b59472435e76e,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0xbcddba6e771ee5944,0x1011011200011,[.raw 2 0x1d75ff5 16 0x13c0130012c02240223020c0c012b02]⟩,⟨2,0x12202da818ced3f2de,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x4fdf815f8ad7d7e2c6,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xea7b954f7fdc1715a,0x1011210011,[.raw 2 0x3f75df5 29 0x53c053814370a2f02210620021f041e061d041b1a193c17012e020c04]⟩,⟨2,0x7b3ea273802b6271e,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x38da60bc02ffba9b4e,0x110101211001,[.raw 2 0x35ddd7d 23 0x5360a2e012814241e230821021d02190a001e13013402]⟩,⟨2,0x9540802f99799a058,0x100101211011,[.raw 2 0x37ddd75 35 0xf390a360532052b14240a23021d0419021302120f15013c013a0130012e012d020c0c]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8663.length) := [(0x3940e8f8fab6c4be060,13,50),(0x1469bc72636e32c13b4,14,29),(0x183daa32fafedbe8e74,14,36),(0xba5c01a20f698a13c,14,50),(0x16135b9712194d80f90,14,57),(0x2095933bad6dce70576,15,50),(0x12e0f433e3a04417bd6,15,57),(0xee0f43125f89ae2b8,16,53),(0x3329e4cd6e5575a1dfe,16,56),(0x3108cd5faf054014c8e,16,60),(0x69177bac8ad8465588,17,29),(0x457ced3fe6ad4eaedcc,17,36),(0x2ab3ea99dfb84ad4ba8,17,46),(0x15b369fe826f2d71a3e,20,56),(0x124ac714a7ce6649f92,20,60),(0x7b1b0300076f215060,21,36),(0x3af37dfd880a076450,22,24),(0xe3853e57be171f4efe,22,55),(0xc19d9694f6d4be612a,22,57),(0x147b73c91e32b22727a,22,58),(0xa033a0ef0f3c1a5ab8,22,60),(0x5f67cabb11b3f1c0ae,23,45),(0xc37e157d4c90366200,24,25),(0x55c1375d839139a196,24,45),(0x2f9aa4faa5f19e402,24,48),(0x2c8c4a46162f5b92a2e,24,55),(0x455d70c5a5dd913e07e,25,58),(0x1db88a7f35c63365d6a,26,48),(0x2472b75240e051e2b86,26,50),(0x1638916e7822f51f7f0,26,52),(0x26d63dc46b0116f420,26,60),(0x2555c2934847c4bf52,28,54),(0x1ad1755b756ee6fb0ac,29,33),(0xb5d94c773ea576a36,29,38),(0x13c7ec3f54d3979461c,29,54),(0x3771d2ea0f8f2547e08,29,58),(0xcc4f1abbbecefe4924,29,59),(0x1aab194aa2649c0d08,30,60),(0x2a61cdfb303b013a9a0,31,36),(0x27ae4e3f4189c81e040,31,46),(0x1561968c651b40bd04c,32,36),(0x2a3d164f7976f21168e,32,46),(0x4017a92cd7c918805d4,33,46),(0x21a7a16c2b49b0ed944,33,57),(0x100565b2e366ad5fb3a,36,38),(0x2fa07b127912073a2,36,42),(0x13c93f9b1cf3b35c1f5e,36,53),(0xd6a55bad798ba012cde,36,59),(0x6620a387b5a8c83c14,38,46),(0x65a0c7e3b0b30aa704,38,50),(0xa0270d059005fb0bbb,38,54),(0x4cc48906da008b55c1,38,57),(0xb2d45eca1943248c08,39,50),(0x2660a03f0e53e1baef,39,58),(0x37a4d3b6e3794cfad5,39,60),(0x5631d360bc34bd7c6,40,40),(0x5f503f02503834baf,40,46),(0x59b87dc1f5da632276,40,60),(0x5ec107c97eb659c362,41,54),(0x85028f78eb8082c9f,41,58),(0x9e22aaf76eab92271,41,60),(0xfa8fb8da120a2d15a,42,58),(0x14d1abda8d55addca67,44,58),(0x11681f367ea2a9373e5,46,59),(0xca5a865ab6c7ae2381,47,52),(0xcc9b3d30a23743157a,47,53),(0x6ce8f33095d34fa5c8,48,56),(0x9997800615519a6a19,52,52),(0x1cf5b288944b669f68f,57,57)]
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
theorem conclusion : AffineWireTree.Solves t8663 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8663

namespace W113Vega13.C00.N8666
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8666
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8666.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x86afca93ee9bea6a6b2,0x1110101001210,[.raw 2 0x15ddf77 29 0x132020f3b0a3a2d383c370a3623350a340a31142d021b0218100e4b19]⟩,⟨2,0x7e06cd8dfcec15e2098,0x110101021110,[.raw 2 0x35ddf57 8 0x13e020104012d02]⟩,⟨2,0xc54a58248d7db116c58,0x110121001110,[.raw 2 0x35ddf57 28 0x53e413d463a05360a32052f022714211e1f021d0210018c17012d02]⟩,⟨2,0x727ecfb70d5fe8f2724,0x110101201110,[.raw 2 0x35ddf57 25 0x53a05360f32052f692e03272021021f021d28196415012d02]⟩,⟨2,0x1c826871d7d8b6b9674a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x38c276f6e4e6715c3a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x92bfeb17f85a6e5eb5c,0x110101011201,[.raw 2 0x35ddd7d 8 0x13e020004013402]⟩,⟨2,0x3f6ff119e3143babd96,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d02013e020104]⟩,⟨2,0x16dc36cfedec4052f8be,0x120111100,[.raw 2 0x3fdf55f 14 0x13e01370134022408012c020c04]⟩,⟨2,0x979c8e77487c7c6a92,0x1010110201,[.raw 2 0x3f775fd 29 0xf3b0a3a2d383c370a3623350a340a31142d021b0218100e4b19013202]⟩,⟨2,0xae909f7237175bcec34,0x1001010200110,[.raw 2 0x1f77fd7 27 0x134020a3c0f3905360f35142e01280a230221021d061902121e17]⟩,⟨2,0x1b185ba07228c8f686a4,0x1001010100210,[.raw 2 0x1f777f7 8 0x13402013e020004]⟩,⟨2,0x5f8998f6299d00b3602,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x2ef572f07e67ab483d2,0x210010001111,[.raw 2 0x3df7f55 12 0x1390201380130012c020c08]⟩,⟨2,0x23609e8c348411f6bd0,0x110010002111,[.raw 2 0x35f7fd5 6 0x13902013002]⟩,⟨2,0x20e899e99977c12044a,0x201101110000,[.raw 2 0x3f5d5ff 12 0x1380130012c060139020c04]⟩,⟨2,0x4bca45e086e218e3464,0x1102111000,[.raw 2 0x3f5f57f 8 0x136020133020c04]⟩,⟨2,0x1dbb65c340e84c1d782,0x112010000111,[.raw 2 0x35f7fd5 23 0x53b053a0a390534052e052d061d0218020e0f13013002]⟩,⟨2,0x12e85571ffb44974b48,0x1112010000111,[.raw 2 0x15f7fd5 21 0xa390534052e052d041d0218040e140c0f11013602]⟩,⟨2,0x4db36405be869948708,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0x1c2f34dff33b81f3d3a,0x110121010001,[.raw 2 0x35dddfd 16 0x13e012d012c02240801370134013206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8666.length) := [(0x12d3961314a054d7993c,13,29),(0x5a2fddc70c53b65ee72e,13,50),(0x324814c241025e25f10,13,57),(0x3f97f4b67fa55ba78502,14,44),(0x2c8c3f0af895e38d0d14,14,50),(0xe0a84ba92ac4348da94,14,57),(0x34ad110d129857321674,15,55),(0x222b5cf657c9373d37c4,15,57),(0x9bc656c1cfa30383ec8,16,24),(0x9aa5ee2844b1c0a395e,16,56),(0x189bc0d8c7af887b628e,16,59),(0x48938e20248978044092,16,62),(0x62b2cc863d4a5078fb0,17,29),(0x16cc3c4573f5b3dde628,17,36),(0x2e81aca81bb654bd06d4,17,46),(0x111673f0a765f682caaa,17,50),(0xba0b111cb480c1c9ac4,20,59),(0xc163546165934d06060,22,24),(0x1ea114c693ae5e48013a,22,46),(0x135a40fef3d94a329d20,22,56),(0x132572568696e5c51d96,22,57),(0x4704f94df7056a11d92,22,58),(0xd1de404fa5e06add744,23,36),(0xeb42c3b541607862bf8,23,45),(0x190e6feea84daa74cb80,24,34),(0x42c88f105147c261aa2,24,46),(0x1393ba369515265e9f12,24,47),(0x1329d653f4f5795951e4,24,52),(0x17627da1ed8450c41476,24,60),(0x496447ab9e6b8a2b24d0,25,62),(0x669f917eae3199f92c4,26,29),(0xd1353b072ecd97417c6,26,45),(0x22722ba55915082cf0c,27,36),(0x9ca666c65046d8c6a18,29,32),(0x80ab311f1dd62fe942c,29,33),(0x247df3dd392dca25638,29,38),(0x27a96c98510ef4b950,29,39),(0x4a6e36a0c96964b5ea38,29,47),(0xdc0452b04f8bb5ba44a,29,58),(0x653090265300a4374d0,29,60),(0x3a4dc3284f3484116b8,31,36),(0xf5c28ace34326b8cc7e,31,58),(0x1d05a55ad7e298d1cafc,32,36),(0x155812857eebf3d17712,32,46),(0x1339e4c1be2417f4ef74,32,54),(0xcfa48799b76275ef1828,33,36),(0x648f1a017ec928e8484a,33,46),(0x10304f57bc2df74dfc88,33,57),(0x167bfa9563a0ab2b7dd0,36,38),(0xb7d5648df3f9d14ce98,36,42),(0xacbdd0a7c8f1cef43fb4,36,53),(0x51f2d577ddc3790ca83,38,46),(0x2716ab15c8e0fac6c21,38,50),(0x6aa91cf8960288948b4,38,54),(0x577245aa0f59eeb0ecb,38,57),(0x53014425979c4932f60,39,49),(0x21b131610b964edc776,39,50),(0x7d060d974dd08e3366f,40,45),(0x304cee688e6faf49602,40,53),(0x287566347a7d8c62dc9,40,54),(0x4199a003f02fc2260a0,40,59),(0x2896461b793a9adf638,40,62),(0x505b648fe90213f6db7,41,54),(0x6083d777dbaa05c6c5a,42,46),(0x3650542b275546f556e,42,58),(0x306a625ce6b00226ca8,47,56),(0xffdcb11ce566fd15375,48,56),(0x95acc5daa25ee1050bbb,52,52),(0x3061a27d619f397e88d0,56,60),(0x130adf3593209d050e96,57,57),(0x3cd240444eec1767022e,60,62)]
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
theorem conclusion : AffineWireTree.Solves t8666 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8666

namespace W113Vega13.C00.N8667
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8667
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8667.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x77e7c16f16753cad9bec,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2a9cd3fe6165fb2e5f3e,0x110101201110,[.raw 2 0x35ddf57 21 0x53e053a053605323c2e0227162116193c11012d02]⟩,⟨2,0x79fedaa23931c307b8c,0x110121001110,[.raw 2 0x35ddf57 28 0x3c3d463a05390a360a32022714211c1f021d02180210018717012d02]⟩,⟨2,0x120d63d62707d86323b8,0x112101001110,[.raw 2 0x35ddf57 21 0x5390a360a32052f052e041d0218040e0f11012d02]⟩,⟨2,0x5720448f0254eb0ae2e4,0x1001010200110,[.raw 2 0x1f77fd7 31 0x13402143e143c053a0a37053614350533322e03281e231821021d0a19501b]⟩,⟨2,0x26dd5388ad718d51230,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1ba358576076a59ef0e0,0x210010001111,[.raw 2 0x3df7f55 25 0x13902053e053d0a3c053a0a380f30052e052d041d060e1415]⟩,⟨2,0x248e33613359567ef8c,0x110020001111,[.raw 2 0x35fff55 34 0x13902323e06eb3a06eb3004d82d0b2a07290228058a2401821d01dc185a1708cc17]⟩,⟨2,0xf89a149468ff5b609d0,0x110010002111,[.raw 2 0x35f7fd5 6 0x13902013002]⟩,⟨2,0x156dff01f329a6bef3ca,0x1001120111000,[.raw 2 0x1f5f57f 6 0x13d02013302]⟩,⟨2,0x13a394ebc0981f818438,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013602]⟩,⟨2,0x6718853710f9778a538,0x1112010000111,[.raw 2 0x15f7fd5 21 0xa390534052e052d041d0218040e140c0f11013602]⟩,⟨2,0x8dfb0d933031dc19880,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x18f936da5f108d339a82,0x1011010201100,[.raw 2 0x1d77f5f 21 0x13102053e053c0538052e0221021f021d04190a11]⟩,⟨2,0x38985915705aa220888,0x1011011200011,[.raw 2 0x1d75ff5 31 0x323e193a0f3614351932053102281423041d061906160815140a461b012b02]⟩,⟨2,0x10b5ebd368afe97dd90,0x100101210011,[.raw 2 0x37dddf5 21 0x53e053c0538052e0221021f021d04190a11013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8667.length) := [(0x173ae044c304ab4084254,1,56),(0x23bab0ae4a638b4b229b8,10,24),(0x6fc6c497387f23a8cf42,10,53),(0x2462af9f28818c04beac,13,24),(0xc74ded2f1f3058cb5096,13,50),(0x2ec162892828f34718da,13,57),(0x2d09032480dad4a44e5c,14,29),(0x62fa72df2c7b3bbe7b4c,14,36),(0x500a064a82cad65462a2,14,50),(0xa4a7bd2c72dd7dc4418c,14,57),(0xd74668f3306e3f9a45e,14,58),(0x21cb0ebc781f5b1d92,15,53),(0x8966d98201eb1c191c2,15,54),(0xce75e5e376c9df54f294,15,57),(0x3b91232cde814e19ab0c,16,50),(0xa42657bcf5fb59998e9e,16,53),(0x10ea888720fc3be15a1a,16,57),(0x5e66839d75a81a922944,17,50),(0x2732e94a51293041cbec,19,50),(0xc12d21d0ea370c8fb4c,20,54),(0x52d7cc2cfb19e55b4fb4,20,58),(0x2097c44cbc9bcc22c3cc,22,57),(0x10e53761cd3036d5ebc,23,29),(0xf15da7e5322b00c90d4,24,29),(0x1cfae4024c56ca9e4fec,24,36),(0x8979f2ab43130299f9e0,24,46),(0x9454814305cb226529da,24,60),(0x785a5b4b63650b7e0ce6,24,61),(0x11ed4184f5a67794f268a,24,62),(0xad4ffa92a8976311750,26,57),(0x550fae9b67925d497ba8,27,36),(0x1ed990c9b746ea9ee40,27,58),(0x2b66ee7ffd7f835189c0,29,29),(0xe2475594f79cc0bcdb8,29,31),(0x24d76c05362a5cf97ebc,29,36),(0x174d4b0ed2b6a5c2b44,29,40),(0x23cb8b216a622e20d91a,29,58),(0x5693e9a64a69fadf60,29,60),(0x5f06842fe8e7cb6b52a,29,62),(0xa74db86e76e96646360,31,46),(0xec26f6735eecfa76c60e,32,46),(0x4ed38a726d16c785411a,32,54),(0x8c6cb7960df4920463e4,33,36),(0xcc8c0ae0954a5993b2,33,45),(0x6f1880ee32c24076f4ae,33,46),(0x2e3173657d5a11796172,33,58),(0x8117c01b7e76fcc0d1f2,33,61),(0x4c3e82f4acfc8483a60a,33,62),(0x1485867cbef0fa84d93e8,35,53),(0x24c3775bae422aa6f894,36,38),(0x2bc79ad04452f6d3deb6a,36,53),(0x52f19493f5332a7623a92,36,59),(0xb6446d4e38a16a58cb8,38,54),(0x137d4bcf38ea451c63ee,39,50),(0x161f34913ef1f14638dc,39,57),(0x2325f9f00dd58278512,39,58),(0x5134945cb4a131ddf3,40,40),(0x82388630eccb0abdc75,40,49),(0x171f1ba05454c00f991,40,59),(0x2928c55001e70400826,41,50),(0xd63280641c7940711e8,41,54),(0x329a4d79335a5f94cf6b,46,46),(0x7a2f1469c0679ed1b79c,46,54),(0xc8212c683a176631b5a6,46,56),(0xfd5d9982e546dfe94ad4,46,59),(0x5ea70195a5dd1d8fb5c3,47,52),(0x402473ae119f0589b656,47,56),(0x9d9edc17a39081927e04,50,56),(0x183dc626b5b6206968942,52,52),(0xe847bf4418f95f388dc6,53,58),(0x62bac45d5aa3bb622723,53,60),(0x2d51088c2b97762e9662,53,61),(0x96c57e218c2735fae2b,56,56),(0x192db5daf3380d846d8dc,56,60),(0x154e822c4c71a8c81deed,56,62),(0x6a84161401cc6880a58,58,58)]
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
theorem conclusion : AffineWireTree.Solves t8667 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8667

namespace W113Vega13.C00.N8668
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8668
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8668.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x5044a0bd08aa0fd4174a6,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020132012d012c06]⟩,⟨2,0x7b797275ec546cb0f8e4,0x1200100111100,[.raw 2 0x1fdf55f 10 0x132012d012b06012c02]⟩,⟨2,0x1bfd831f0d057759190f2,0x110121000110,[.raw 2 0x35ddfd7 35 0xcd93a6438643564320c2917270da424781f01be1d01be1b028e1811fc17012d020304]⟩,⟨2,0x22c3a893cd177fd981258,0x110101001112,[.raw 2 0x35ddf57 31 0x143d0f3b05390a361432052f052e1e240621081f081d041604123c1b012d02]⟩,⟨2,0x102cf916797fd413377ee,0x110101201110,[.raw 2 0x35ddf57 23 0x373d373601270a210a200a1e0a160a1316106913012d02]⟩,⟨2,0x2ae95326833432f6bf72,0x110121001110,[.raw 2 0x35ddf57 23 0x143a053914360a320c1f021d06180610040d2d13012d02]⟩,⟨2,0xbece5333628e81245578,0x1110101001210,[.raw 2 0x15ddf77 27 0x13202193d053a19382d370a350f2d021d021b0e180615060e3717]⟩,⟨2,0xc1bf380c7c7e63fa6954,0x110101200110,[.raw 2 0x35ddfd7 40 0x3f43d02933801af3602c53502f72e09291a271420141e141d01961914135a10079d1b012d020304]⟩,⟨2,0x337f1f165ff9769715762,0x1010110201100,[.raw 2 0x1dd7f5f 31 0x1310224040f3d053c05380a370f2f0a230220041d021906130212040d1e19]⟩,⟨2,0x399744486cb2bd1c4262,0x1010201110,[.raw 2 0x3f77f57 36 0x12f0206eb3d06a03c06eb3505d53205d52e0baa2d262920281e161e155a125a0f0dd619]⟩,⟨2,0x4ddde14e31098539a2680,0x1001010200110,[.raw 2 0x1f77fd7 27 0x13402053d053c0537142e01280a2408210220021d081902161e17]⟩,⟨2,0xcdeb6da6960f0d661d88,0x1001010111002,[.raw 2 0x1f7757f 36 0x12d02030401aa3d413b19380a36193537320a2f0a2e032a01c824121f361d0e18029d1b]⟩,⟨2,0x125033ebdeae3e85f3764,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c020132012d012b06]⟩,⟨2,0x5635b0a2b7d3a3495044,0x1211011000011,[.raw 2 0x1d75ff5 10 0x132012d012c06012b02]⟩,⟨2,0x182c84903b9e5dab37226,0x210010001111,[.raw 2 0x3df7f55 14 0x13902013801320130012d012c0a]⟩,⟨2,0x438a6f1d7ca1c3bbbb7e,0x1001110111002,[.raw 2 0x1f5757f 23 0x5390a2d0a24021d02180217021402120a030f13013d02]⟩,⟨2,0x3e338e97cfc2a0cd2e7a,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0xc821c1f701093e9d4626,0x101001210011,[.raw 2 0x377ddf5 31 0xf3d053c05380a370f2f0a230220041d021906130212040d1e190131022404]⟩,⟨2,0x6b1edf1b6951ac008bd8,0x110101210001,[.raw 2 0x35dddfd 25 0x323d193c193819373235322e022903280a1964130134020304]⟩,⟨2,0x1711c9da863a9cdbffcde,0x1110101210001,[.raw 2 0x15dddfd 36 0x6eb3d06a03c06eb3505d53205d52e0baa2d262920281e161e155a125a0f0dd619012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8668.length) := [(0x487cb6277823723d0da28,13,13),(0x4ceaad0a62e9d59208de2,14,50),(0x8a10086c731288bb63f0,14,57),(0x284ab99397d664d30c3a8,14,60),(0x421325c7c365b6211eee0,15,57),(0x1d282ef412ff2723f38d0,15,61),(0x64c2bf68b009fea3223ac,16,24),(0x3740f2b7cd0b6a38a1386,16,57),(0xc858a243161d6de8fbd16,16,61),(0x5f96d3e9b6f741778d2f0,17,60),(0x1c2df928da1328eb34720,18,29),(0x52e2df075df4cfee065a4,18,60),(0x65e3fbf01f844e19a1a04,19,56),(0x16e2137154910e8bc9dae,20,49),(0x26049b3cf374100b60ac4,20,58),(0xb9bb6c1ba0f05cc631108,21,36),(0x63c0b2bc87ef03dd13ba0,22,24),(0x3305dbcf436fd4bdc1c2c,23,29),(0x270be7f6be986b2c10432,23,58),(0x294fff0216e66bd0f248c,24,25),(0x50df1bb00185ad7b3cc6,24,39),(0xdcd3c14281d979de38a6,24,40),(0x701dca50577c29931e8,24,41),(0x2c4b835c7d7bd6e78ec6a,24,44),(0xda38a2f4af5bc58bd8aa2,24,46),(0x3ccd26b687f597c8e358e,25,52),(0x284ab99397d664d30c3a8,25,56),(0x13d76aa635ee2fc4592b8,26,52),(0x14b338e4d7d84ceb8328e,26,57),(0x2b3f5ac37af3171e00aec,26,58),(0x52af72068e539e2726ecc,26,60),(0x3013bc039580a02ad4b78,27,29),(0x3fbda22e5666a7731518,28,29),(0x400a895473cd58b2c9558,29,31),(0x6101b8e148f2d4f42bc8,29,33),(0x8259ea5f52411bc23f38,29,38),(0x83e0d632b779811cc2e8,29,39),(0xbbe44bf620d70d1290e,29,40),(0xab7614fadaebbba4676,29,42),(0x6b06a27140ac3bfbd396,31,50),(0x4f3c45675c7821474c728,31,57),(0x235b35fb677a32651317c,31,61),(0xfe560fea7080891e20c8c,32,36),(0xaa257676f581ff00b294c,32,46),(0x154f17aad9a5741d7bc3c,33,46),(0xe011be43774d1e2e88c2,33,57),(0x68408d802ba78d9453452,33,61),(0x41e27bd585c2c67cae9e2,36,38),(0x33530064aa159c136f770,36,40),(0x4bcd45f1b053ef9057740,36,53),(0x3de6b8c03c667ba5fcb5,38,50),(0x179e8eb41290081782e50,38,54),(0x12bfe2cae2d1f699a385d,38,57),(0x56a77258fb0bee4b4b2d,38,61),(0x9bc0f7dbe07eab8c4692,39,50),(0x11eeae1a91076802d2f8e,39,58),(0x1001079d1cef56b96235,40,40),(0x11dbb3b955df16b6710a,40,46),(0x1db700bae4cef51e61001,40,49),(0x59ac06642afc408dc953,40,54),(0xa3833a159043ab4c63c8,40,55),(0x5fddb5eef72d0fa298cc,40,57),(0x2d82286791ade94d3f281,40,61),(0xced1289ea522a465b2d2,41,54),(0x9310e19b90cc513a2bcf,41,61),(0x431659a4fe30f229b8b3,42,50),(0x31f4cf1dd1fd70d097d5,42,54),(0x8b756e04718644d6439a,42,57),(0xffdc15f8f5250a5c0930,42,61),(0x99ff25e75332c730757e6,46,53),(0xae322c4b79b49d67cb02b,47,52),(0x29effe5251f9f02fed875,49,49)]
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
theorem conclusion : AffineWireTree.Solves t8668 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8668

namespace W113Vega13.C00.N8669
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8669
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8669.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xf121e7e9a914e0f053c,0x1112010000111,[.raw 2 0x15f7fd5 21 0xa390534052e052d041d0218040e140c0f11013602]⟩,⟨2,0x5bc905ddb6a95dedf84,0x110020001111,[.raw 2 0x35fff55 29 0x139024b3b01af3a01af3001af2d042a01276424141d32182817029315]⟩,⟨2,0x3c80983012251d5616ea,0x210010001111,[.raw 2 0x3df7f55 12 0x1390201380130012c020c08]⟩,⟨2,0x335df3feb0688a63d9ee,0x110010002111,[.raw 2 0x35f7fd5 6 0x13902013002]⟩,⟨2,0x1204cab011ade19bf7a0,0x110101201110,[.raw 2 0x35ddf57 25 0x53a05360f32052f692e03272021021f021d28196415012d02]⟩,⟨2,0x19604a898a224400f53e,0x110101021110,[.raw 2 0x35ddf57 27 0x283b053a0f3205310f2f01261621061a021802110a034b17012d02]⟩,⟨2,0xfdae5a1d7a98e0373a6,0x1110101002110,[.raw 2 0x15ddfd7 6 0x13202013702]⟩,⟨2,0x3a4c94ece72882427a5e,0x1001010100120,[.raw 2 0x1f777df 10 0x13402013b0203020006]⟩,⟨2,0x2a6c3486da5896ca7566,0x1001010101120,[.raw 2 0x1f7775f 10 0x12f020c04013b020004]⟩,⟨2,0x43dd870438c2a73a182,0x1001010121001,[.raw 2 0x1f7777d 29 0x137020c043c3b053a143814351e3405310126142102180211080e5f17]⟩,⟨2,0x7935b4207d01d9813a74,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x391b4fc7a26fc543610,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x20624509ddbc5c584418,0x1001010120001,[.raw 2 0x1f777fd 27 0x12d02283b053a0f3205310f2f01261621061a021802110a034b17]⟩,⟨2,0x941e243d99c41a73930,0x1110101020110,[.raw 2 0x15ddfd7 23 0x53b0a380a3505340f3202200218060d140c1913013702]⟩,⟨2,0x2004c222388daa09e164,0x2101111000,[.raw 2 0x3fdd57f 21 0x136020a390534052e052d041d0218040e140c0f11]⟩,⟨2,0x9dd1b33a2a81b9dd8d8,0x1102111000,[.raw 2 0x3f5f57f 8 0x136020133020c04]⟩,⟨2,0x8df30c46ace47901c42,0x1101112000,[.raw 2 0x3f5d5ff 8 0x136020139020c04]⟩,⟨2,0x4bb3f7c90794b8491a0,0x1010112001,[.raw 2 0x3f775fd 6 0x13702013202]⟩,⟨2,0x4162b99f73c38de35da8,0x110101010021,[.raw 2 0x35dddfd 10 0x13b020004012f020c04]⟩,⟨2,0x53e7030db8b9d2f1ffa,0x1110101010021,[.raw 2 0x15dddfd 10 0x13b020c020006012f02]⟩,⟨2,0x219e7786502f3d42c5f6,0x110101211001,[.raw 2 0x35ddd7d 23 0x53b05360f2e01280a2414230821041914001e13013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8669.length) := [(0x1f588634968f0c558a02,0,40),(0x7bfa4474538e8f4cde4,3,38),(0x5dcb5759dd9f06a9ab8c,13,14),(0x5a9e87eb3496b06d72dc,13,18),(0x5db860d31fb1ffad58c,13,29),(0x9a2c6ed7bededcb4eda8,13,50),(0x166d5ff96e538e3a90e4,14,29),(0x20603f46f61b10f47a68,14,31),(0x49d578037b740b1cda3c,14,57),(0xc1ba1d32db753d10eed8,15,57),(0x5bd33a7a0ea52abc2746,16,53),(0x14ffd54b4d717300ec0c,17,18),(0xd34991e8bdbd7d60dfca,17,46),(0x89ff465ca5a8ef3cf892,17,50),(0x7a53b743cccf305d9932,17,59),(0x6efb2c9272e7dee76ac8,18,49),(0x35aafd949cf8e260b9be,18,59),(0xba87ea62af1f926fcd68,19,56),(0x31a816e4aa7600ac878,21,52),(0x921f05bc3826cd137c8,22,46),(0x25829c3636c3854a90b2,22,52),(0xb5d14ca99bfed0564b52,22,56),(0xba9fa7ff6aeffeff7d4a,22,57),(0x45d3c7ad3ef0992f7f72,22,58),(0x4a36ee16781b33c0afc8,24,25),(0xcd8d1641589d44cbc720,24,35),(0xc016fb4640f014f4b9e,24,40),(0x755088c97624bfe30ae,24,46),(0x524bed53f3a63829b4c0,25,52),(0x45d3c7ad3ef0992f7f72,25,56),(0x4a1734784d2b131526bc,26,46),(0x1c2adcabd34ffb7001dc,26,52),(0x37406974f4affb987330,26,58),(0x22bce96f2aab2fc38af6,26,59),(0x2fc5cf4fa59a32beee58,27,58),(0x9252424add04d5b32e4a,27,59),(0x22584a7aeadd1ed1c7e4,29,29),(0xbf252eee5a3b3b69984,29,40),(0x9a8b0e70dcd5d84e67ba,29,58),(0xc42ded5fc15db0ef18c,29,59),(0xae796f3d697ed0b0d618,31,36),(0x2f4ad53d6a294afcf05c,31,53),(0x27f36305d841ef8d7b3c,31,57),(0x2a2373f0585bcf47d09e,31,58),(0x748376d377bdbba054fa,32,46),(0x52d9b464243b9f1821e6,32,52),(0x15b3d86f4994d32c836a,33,45),(0x19a48785e535a0d540ae,33,57),(0xc91adb7f95256856e4ee,33,59),(0x5a0d348602874354ff08,36,38),(0x124eda48dad6ffe56a7d2,36,53),(0x8c9d0a08bae44294c9a,38,48),(0xd5658c66ce1a92c3ec1,38,54),(0x16aad06078efc97d38f,38,55),(0xa5b94e54a879a702948,39,46),(0x28f8ecaf5a0b28c1b829,39,49),(0x6d1eac276ca6d5cb0dc,39,53),(0xc9b65c4c814edfd4e23,40,53),(0x2151208e6153ea2ca9ee,40,55),(0x7328e65b1dd24aab5f9,40,57),(0x96a543b02d89892f646,41,50),(0x94e81bdc4de63bbc147,41,53),(0x16823266a8b561532c7,41,54),(0x3beb5dfa499731b3474,42,46),(0x5341916e5457c1809e4,42,49),(0x74ec5c9299f53050e41,42,53),(0x866c7008cb6cb93d0272,43,43),(0x9c6137b54bc3b78cd5d7,43,46),(0xf5257a25e90d6522c321,47,52),(0x54aed7bfc2f2a0c1022d,47,56),(0x3f7d8cbfe347388a2b33,53,59)]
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
theorem conclusion : AffineWireTree.Solves t8669 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8669

namespace W113Vega13.C00.N8671
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8671
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8671.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,79216,0x1001010210001,[.raw 2 0x1f77dfd 27 0x12d0205360f32052f142e0a230421061e021d0419021502132317]⟩,⟨2,0x1cf25,0x110101201110,[.raw 2 0x35ddf57 27 0x5360f32052f142e0a230421061e021d0419021502132317012d02]⟩,⟨2,81613,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020132012d012c06]⟩,⟨2,3895,0x1200100111100,[.raw 2 0x1fdf55f 10 0x132012d012b06012c02]⟩,⟨2,35637,0x1210101001110,[.raw 2 0x1dddf57 10 0x13202012d012c012b06]⟩,⟨2,0x3a86f,0x1001010200110,[.raw 2 0x1f77fd7 23 0x1340205360a2e012814241e230821021d02190a001e13]⟩,⟨2,0x382bf,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13a0224020306012c02]⟩,⟨2,15386,0x110101211001,[.raw 2 0x35ddd7d 23 0x5360a2e012814241e230821021d02190a001e13013402]⟩,⟨2,0x1c026,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013302]⟩,⟨2,32957,0x1211011000011,[.raw 2 0x1d75ff5 10 0x132012d012c06012b02]⟩,⟨2,40364,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,7836,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8671.length) := [(1183,0,0),(1786,0,1),(1356,0,2),(1630,0,3),(1664,0,4),(2412,0,5),(2808,0,6),(1817,0,7),(1743,0,8),(2092,0,9),(2097,0,10),(2964,0,11),(1955,0,12),(1123,1,1),(2740,1,2),(2442,1,3),(2382,1,4),(1568,1,5),(1344,1,6),(2539,1,7),(2537,1,8),(2074,1,9),(2081,1,10),(1030,1,11),(2119,1,12),(0x720b0,1,49),(1284,2,2),(2228,2,3),(2772,2,4),(1829,2,5),(1186,2,6),(2119,2,7),(2159,2,8),(2075,2,9),(2177,2,10),(1338,2,11),(1945,2,12),(551,3,3),(1814,3,4),(1975,3,5),(2380,3,6),(1769,3,7),(2282,3,8),(2246,3,9),(1931,3,10),(2082,3,11),(1245,3,12),(10667,3,40),(0x388e39,3,57),(1032,4,4),(1541,4,5),(1840,4,6),(1913,4,7),(2039,4,8),(2655,4,9),(2183,4,10),(1584,4,11),(1425,4,12),(915,5,5),(2660,5,6),(2230,5,7),(2098,5,8),(2202,5,9),(2345,5,10),(2320,5,11),(1726,5,12),(1277,6,6),(2141,6,7),(2068,6,8),(1431,6,9),(1905,6,10),(2782,6,11),(2877,6,12),(927,7,7),(1758,7,8),(2190,7,9),(1856,7,10),(2249,7,11),(1740,7,12),(549,8,8),(2652,8,9),(2258,8,10),(2470,8,11),(1625,8,12),(695,9,9),(1783,9,10),(1551,9,11),(2921,9,12),(785,10,10),(1977,10,11),(2504,10,12),(1267,11,11),(2677,11,12),(454,12,12),(0x21d593,12,43),(0x103f57,12,54),(0x120f2b,12,55),(0x34ef91,12,58),(0x87cd4,13,50),(0xaf734,13,54),(0x93b1b,14,36),(0x70b2c,15,50),(36571,17,36),(0x3c2bf,20,50),(61450,22,56),(0x6d40a,23,46),(0x11e36b,24,35),(0x1a9999,24,36),(0x4f7da,24,46),(80690,24,47),(0x85cd6,24,50),(0x2a84e,24,52),(0x15b8ae,24,55),(26426,25,50),(0x63a6a,26,50),(0x2501e,28,50),(2962,29,32),(0x3c13d,29,36),(0x5e835,29,43),(0x56581,29,49),(0x1e0fc,29,50),(8746,29,51),(18324,29,54),(0x2d68d,29,55),(0x69539,29,58),(25385,30,46),(0x47a93,31,46),(0xcce63,32,46),(20978,32,54),(7943,32,55),(0x17a613,33,36),(21614,33,44),(43293,33,46),(0x81c51,33,55),(0x457d4,34,49),(0x94f54,35,54),(0x41e3a,36,46),(0x7b4f1,36,47),(0xfefc6,36,53),(0x28440b,36,54),(0xf1443,36,56),(0x37424a,36,58),(5726,40,53),(40680,40,55),(4692,43,45),(0x34897,43,46),(0x1da0c,43,57),(0x88db7,44,51),(63391,44,53),(0x1d114,44,56),(0x773e5,45,53),(0x19f452,45,55),(0xa5ae9,45,58),(21674,46,53),(0x9df06,46,55),(0x1e0da,47,47),(0x32f67,47,52),(36625,48,50),(0x6b524,48,53),(0x4ff18,49,52),(0x66b73,52,58),(56835,53,57),(0x7a0f7,54,56),(0x118d18,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(24,![33,-38,2,1,-40,-7,31,12,14,3,-12,2,1]),(1700,![16,-28,-15,1,18,6,-6,-15,6,-7,8,12,40]),(123,![34,-39,-28,-1,-33,4,40,11,6,-6,3,25,3]),(963,![27,-40,-24,3,-22,-18,31,25,18,0,28,6,-9]),(1292,![13,-15,-6,18,17,8,-17,8,18,-26,-7,-11,40]),(1449,![7,-1,1,40,2,-3,-7,5,-35,15,14,9,6])]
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
theorem conclusion : AffineWireTree.Solves t8671 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8671

namespace W113Vega13.C00.N8672
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8672
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8672.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x20ad5761e4a294d0,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020132012d012c06]⟩,⟨2,0x45fe3059412a17a,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b02233a0539053405331e31052d01290c190a150a0a3c15]⟩,⟨2,0x93597d1e68ee5b6,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d02013a020204]⟩,⟨2,0xcce724151cb3f06,0x1211011000011,[.raw 2 0x1d75ff5 10 0x132012d012c06012b02]⟩,⟨2,0x5061a587cdfcfe2,0x1001210110100,[.raw 2 0x1f775df 28 0x323832353234322d012a0229022632240a1d5018140e01e117013a02]⟩,⟨2,0x10277000a1029bb4,0x110101001112,[.raw 2 0x35ddf57 8 0x13a020204012d02]⟩,⟨2,0xf5e9ce27c669d6,0x1011011200011,[.raw 2 0x1d75ff5 25 0x233a0539053405331e31052d01290c190a150a0a3c15012b02]⟩,⟨2,0x2c6ec11f4138e2a,0x110101201110,[.raw 2 0x35ddf57 23 0x373a1e34192f01270a2120200a150a130a106913012d02]⟩,⟨2,0x56f64043b64e98a,0x110101011021,[.raw 2 0x35ddd7d 8 0x13a020404013402]⟩,⟨2,0x7331dbb3a90b8b4,0x1001010200110,[.raw 2 0x1f77fd7 19 0x13402053a192e052d01280a2102200a191e0f]⟩,⟨2,0xcf3774f0464b0ca,0x1001010100120,[.raw 2 0x1f777df 8 0x13402013a020404]⟩,⟨2,0x12b8c7a193b2a58,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x12cb9bbcab18510,0x110101211001,[.raw 2 0x35ddd7d 19 0x53a192e052d01280a2102200a191e0f013402]⟩,⟨2,0x2931dbb17b46038,0x110012001111,[.raw 2 0x35f7f55 8 0x133020304013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8672.length) := [(0x187a58b483405998,13,13),(0x7b67b866ea6f08,13,14),(0x1c59de630c1da380,13,24),(0x33be8f29174ba0c,13,29),(0x24010d37031ee3be,13,48),(0x3f6b8faf369cd54,13,54),(0xce20621dc4bed9c,14,14),(0x20ebf6f074383de0,14,24),(0x33428f5f8c4d6a84,14,36),(0x299ffb0a967e2fd8,14,44),(0x218e9860a8a54500,14,50),(0x2181a74f4d05d386,14,58),(0xc9899283217d688,16,24),(0x1670a458d8a1e850,17,36),(0x6f12de134e160a,17,49),(0x915de504cd8ed54,18,56),(0x161619bc3f54bf0,20,50),(0x3294724de2447334,21,36),(0x128c2bdb08039f50,21,52),(0x19db21b5cfd1fec,22,55),(0x159e19cb9d2d7356,23,49),(0x5e7bb284a721896,23,56),(0xe887ea03724cbf0,24,24),(0x1d5a0e76b6d18d4,24,39),(0x23b7855e4961cf6,24,40),(0x3a675e5e770e440a,24,46),(0x43b878075f71fcc,24,50),(0x228efd265b72f47c,24,58),(0x1484f2b9f0f83d66,25,45),(0x23792185a33924d4,25,49),(0x16a1012f1e322728,25,53),(0x15f133d0e18f7ca2,25,54),(0x28ab050fa5c09daa,25,56),(0x1675c05825100b2,25,57),(0x1a2b0bb91ccd0d68,26,43),(0x8fcc9b3174d7724,26,45),(0x17fe32fd0b7727a6,26,49),(0x178fb9edf6bb8362,26,50),(0x149230415fb37a78,27,36),(0x1062a8991543cec4,29,48),(0x2ac1c3eb03c77e52,29,50),(0x24553c9089dbfdd8,29,51),(0x80b3ca21bfcfdd4,29,54),(0x1b04bd0a46caba48,29,55),(0x3f7ab8afd080d34,30,53),(0x19fd018f053fa58c,31,49),(0x1ac3edd5489550bc,32,36),(0xb1e39b44c324390,32,45),(0x5e08168742a885b8,32,49),(0x1445c17f904e3de4,32,52),(0x5a60e42e6ebc7668,32,56),(0x3d37aa29d760ddc4,33,36),(0x7ded8246dd5bb96a,33,58),(0x100f76114dbc3d44,35,53),(0x4326273f4591d33a,36,53),(0x65080e8485877dc,36,56),(0x75585a38d5447b,38,49),(0xac1ecd4d236fff,38,53),(0x11ec7bc642c43ca9,38,58),(0x17839d47cadf1f7,39,53),(0x1956403e7692c5c,40,45),(0x1cef02ad2bcd807,40,53),(0x204d37bbf21df80,41,55),(0x22fae74b9de4f7f3,43,43),(0x2aa711a82fa64b8a,43,50),(0x37b9ea5656cce3d5,46,51),(0x355aaeb2d1898ce,47,49),(0xdd5d9c32d0201c2,47,53),(0x2a293067b7b53d15,48,56),(0xa149c6d7e58fb3c,49,49),(0x1a12ef16b8b3fb3d,50,52),(0x52e35084253633c,50,56),(0x27589131d877ea19,51,52),(0x415e4da795e28e8c,52,52),(0x280a1ee36f30701b,54,54),(0x16ae1febd80d45eb,54,57),(0x4e9170adaef5882,55,55),(0x1b45dc97cd5f5a3a,57,57)]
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
theorem conclusion : AffineWireTree.Solves t8672 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8672

namespace W113Vega13.C00.N8674
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8674
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8674.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,91731,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,67490,0x110121001110,[.raw 2 0x35ddf57 10 0x1390132012c06012d02]⟩,⟨2,0x2fe77,0x1000120111100,[.raw 2 0x1fdf55f 8 0x139020c04012c02]⟩,⟨2,95456,0x110101201110,[.raw 2 0x35ddf57 27 0x5360f32052f142e0a230421061e021d0419021502132317012d02]⟩,⟨2,76301,0x1001010210001,[.raw 2 0x1f77dfd 27 0x12d0205360f32052f142e0a230421061e021d0419021502132317]⟩,⟨2,0x1bc6e,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x38328,0x1001010200110,[.raw 2 0x1f77fd7 31 0x1340205380a370a360a350533372e042850246e232021081d0c1906127d1b]⟩,⟨2,49457,0x1102111000,[.raw 2 0x3f5f57f 8 0x136020133020c04]⟩,⟨2,27403,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013302]⟩,⟨2,22600,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013602]⟩,⟨2,22582,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,6807,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1330222020c06013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8674.length) := [(8362,0,0),(17466,0,1),(17410,0,2),(16630,0,3),(16916,0,4),(17175,0,5),(17336,0,6),(17209,0,7),(16857,0,8),(17127,0,9),(17077,0,10),(17025,0,11),(16751,0,12),(24408,0,13),(8468,1,1),(16916,1,2),(17590,1,3),(17212,1,4),(17007,1,5),(16942,1,6),(17089,1,7),(17303,1,8),(17057,1,9),(17279,1,10),(17153,1,11),(17465,1,12),(8475,2,2),(17472,2,3),(17254,2,4),(17072,2,5),(16944,2,6),(17103,2,7),(17305,2,8),(17104,2,9),(17171,2,10),(17171,2,11),(17399,2,12),(8206,3,3),(16860,3,4),(17218,3,5),(17422,3,6),(17173,3,7),(16837,3,8),(17162,3,9),(16975,3,10),(17079,3,11),(16627,3,12),(0x1a8668,3,43),(0x124e8c,3,49),(0x3aa95,3,53),(0x901c6,3,54),(8551,4,4),(17200,4,5),(17212,4,6),(17159,4,7),(17009,4,8),(17172,4,9),(17055,4,10),(17089,4,11),(16945,4,12),(8556,5,5),(17101,5,6),(17131,5,7),(17174,5,8),(17159,5,9),(17166,5,10),(17170,5,11),(17227,5,12),(8512,6,6),(17081,6,7),(17293,6,8),(17105,6,9),(17199,6,10),(17213,6,11),(17333,6,12),(0x5cb2c,6,29),(0x274d0d,6,46),(8551,7,7),(17121,7,8),(17090,7,9),(17112,7,10),(17128,7,11),(17154,7,12),(8523,8,8),(17138,8,9),(17064,8,10),(17132,8,11),(16873,8,12),(8560,9,9),(17140,9,10),(17154,9,11),(17132,9,12),(8518,10,10),(17094,10,11),(17014,10,12),(8569,11,11),(17084,11,12),(8385,12,12),(0x43436b,12,43),(0x1ebefd,12,49),(0x1f5ee8,12,53),(0x390e5,13,47),(0x7c582,13,50),(0x21da2,13,53),(0x1eaa3,13,54),(0x1c98b,13,56),(0xa6276,14,36),(0x4ce2e,14,44),(18161,14,47),(0xa1a8e,14,56),(0x20839,16,50),(54088,17,50),(30316,18,32),(820,18,38),(0xf7e7d,24,35),(0x239745,24,36),(0x52a81,24,45),(0x72e20,24,46),(0x4ef28,24,52),(62818,24,55),(0x7391d,24,56),(0x7b141,29,43),(0x7d650,29,49),(0x39737,29,50),(0x258c7,29,51),(0x4b705,29,54),(0x23245,29,57),(9721,31,44),(0x3b954,32,46),(0x26ed1,32,50),(37808,32,54),(0x3c39a,32,56),(0x13fa27,33,36),(23840,33,44),(0x66e83,33,52),(0x3d58a,35,53),(0x24f47,36,46),(0x2308ff,36,49),(0x19b53d,36,51),(0x138243,36,53),(0x25ae4e,36,54),(13186,38,50),(5908,38,56),(8495,39,50),(0xac1cb,43,43),(0x1bdf6,43,48),(0x723f4,43,49),(0x75591,43,53),(0x4dcc0,45,45),(0xd0cc1,46,46),(92804,46,49),(0x1dc52a,46,51),(0x76a9b,46,54),(0x7e4ea,46,57),(99502,47,47),(0x4c1b8,47,49),(0x72d68,47,50),(0x31440,47,52),(0x10dcb1,49,55),(84550,50,50),(0xe0ddf,50,52),(0xdd4c7,52,52),(3939,52,53),(0x421a7,52,56),(0x43c08,53,55),(0x9a2be,54,54),(0x43539,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(28714,![3,-3,1,0,-4,-1,3,1,1,1,-3,1,0]),(54407,![1,2,2,1,-1,-2,-4,2,1,1,-2,1,0]),(1593,![28,-27,-20,40,15,-5,-17,-3,18,-1,8,4,29])]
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
theorem conclusion : AffineWireTree.Solves t8674 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8674

namespace W113Vega13.C00.N8675
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8675
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8675.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1e4adfb5228567a68f54,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xe3918794e16c37137,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x21782da2b568f827d0aa,0x1001010210001,[.raw 2 0x1f77dfd 29 0x12d020a39053605350f320a2f192e042104200a1e0619021604133219]⟩,⟨2,0x17e845232a9abe26cf55,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xb92416d99d6fc86bcb6,0x1011011200011,[.raw 2 0x1d75ff5 32 0x14396e3805360a35053419317d2e052d142c042932243a19281501f51b012b02]⟩,⟨2,0x11e632e911cc82f3a02,0x1210111100,[.raw 2 0x3f7755f 27 0x1437053505330a2f052b0420041e061d041b161837150139022404]⟩,⟨2,0xa6d72f0481a9126cae,0x110111120,[.raw 2 0x3fd755f 10 0x12f0224020406013902]⟩,⟨2,0x3567d494eafa9cae1c82,0x2110111100,[.raw 2 0x3fd755f 25 0x1437053505330a2f052b0420041e061d041b16183715013902]⟩,⟨2,0xd7166d035f9e8789e86,0x200110111100,[.raw 2 0x3fd755f 8 0x12b020704013902]⟩,⟨2,0x2db02ed592469cff88d0,0x1001010200110,[.raw 2 0x1f77fd7 21 0x1340205390537192e01280a240a2102200a191e11]⟩,⟨2,0xf05c174045615468ecc,0x2110101001110,[.raw 2 0x35ddf57 6 0x13202012d02]⟩,⟨2,0x9223ea8ab5c07d9bede,0x1110101010021,[.raw 2 0x15dddfd 10 0x1390224020406012f02]⟩,⟨2,0xab73f149640a0adbf8a,0x1010101120,[.raw 2 0x3f7775f 10 0x12f0201390224020406]⟩,⟨2,0x3f8493e3c22fe603516,0x1102111000,[.raw 2 0x3f5f57f 8 0x136020133020c04]⟩,⟨2,0x6f6afe6e0809b07b788,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x15adc0cf29dafba5b5d1,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013002]⟩,⟨2,0x784ec187bdaceec7c0b,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013602]⟩,⟨2,0x6d66b73a1e7772c366a,0x110101211001,[.raw 2 0x35ddd7d 21 0x5390537192e01280a240a2102200a191e11013402]⟩,⟨2,0x3a5158ca153f588452e,0x101001210011,[.raw 2 0x377ddf5 21 0xa390533052f0f2b021d021c06190f0f0131022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8675.length) := [(0x1409109bd39573688ecc,3,26),(0x2a1af25486551d27dbe6,13,47),(0x181af6298aab4c626fc2,13,56),(0x14ae9a0faac3af94814b0,13,57),(0xd7a898989ca14911b99c,14,36),(0x79c49351fb69328a2ae,14,47),(0x166beec2af06cb136b22,14,55),(0x5263c036a8a996afc496,15,43),(0x91ed871995ac5210dc4,15,47),(0x22a810e4c384c18cd3b8,16,24),(0x1bf66651abab6176c20,16,33),(0xf21fb187bb4db494de6,16,43),(0x182648ca41c3fbc5c810,16,49),(0x2998118756443479837a,16,50),(0x40ba49fabddfbe84c272,16,53),(0x483995900c3d5bf7c17c,17,36),(0x1b08ca4d32de372a69a0,18,24),(0x3342e4f40de0f53b1ff4,18,43),(0x4942bf2f4663d84d920,18,54),(0x4fc772280b39b5d662c,19,50),(0x15429584b51348c19166,20,56),(0x1006a646515e8e5f2288,21,55),(0x10f4b98b75b35d2d3c91c,22,36),(0x4a74e793a5159787cc42,22,55),(0xb4899afb5f839e7663c,23,57),(0x1512aa7363663acd9c9c,24,25),(0x6a2e9bbc79d208489028,24,36),(0x36547f81e06fd1a893c0,24,45),(0xc03e18619d78939ec74,24,52),(0x8cb6c3a05ba24cd4b4fc,24,56),(0x2001a66345582c804eb4,25,53),(0xbc76b8686c9e4b1c14c,25,54),(0x4ecc2860cf5163969b28,25,57),(0x50e2e37857a716865354,26,47),(0x7c4076e30927409fa24,26,55),(0x240dbc4cf02a0f49b2e,26,56),(0x28e88380b3fac3851b00,27,36),(0x13ea2b49bf3a12cc6568,27,51),(0x325724588f85a5ad3264,29,36),(0x447c9da671ef74b735e2,29,50),(0x7091e75d29efea801e20,29,54),(0x634a80f561ef5af01ca,29,57),(0xcdb086d94a2ff3c557a,30,53),(0x21e91d27b8a8cd77f8c,31,31),(0x2348c5196af33073dbbe,31,49),(0x7357bde5ebb1b63a13b8,31,51),(0xd28c9fe58f17c04f0d4,32,32),(0x8a9479cc731a20559dd6,32,54),(0xb3a82d73511fbdcbf6e4,33,36),(0x5173f8886ecdd28a0b6,33,43),(0x432c1294566c292652b2,33,55),(0x249db4a8ce2d72bd131a,36,38),(0x15c9220b3bd2110fe689,38,46),(0x64b750de71c009da096,38,47),(0x168a3cfbcb1673f1c0b,38,51),(0x260ab556ea8885cbe35,38,55),(0x805607f2d7cb4f329fe,38,56),(0xc8c354f421525b732a4,38,57),(0xf3ab5841645fed37824,39,47),(0xec6cbb164e41802e63,39,53),(0x447f2130db6dc1a7694,40,53),(0x11ffc3d05f4440e9edcd,40,55),(0x301fcd0ac3a6e7e4fa8,40,56),(0xb4fe335a42ccd75f,41,50),(0x16ae901d00af78b6a75,41,53),(0x749f2f843374617e6,41,56),(0x8e60d09fc3636c3dc41,43,43),(0x489a939de14e8d75727d,44,51),(0x113d7cf15d9e0da27ca2,47,51),(0x8c3ebdf315b55d65c968,47,52),(0x141fa02684fb0deb0ada2,49,51),(0x1f56737a7e7ec410e0ad,54,54),(0x2ce42cd189c639ee7fe4,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t8675 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8675

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve8675 : AffineWireTree.Solves t8675 goal := N8675.conclusion
theorem solve8674 : AffineWireTree.Solves t8674 goal := N8674.conclusion
theorem solve8673 : AffineWireTree.Solves t8673 goal := AffineWireTree.combine t8673 l8673 goal solve8674 solve8675
theorem solve8672 : AffineWireTree.Solves t8672 goal := N8672.conclusion
theorem solve8671 : AffineWireTree.Solves t8671 goal := N8671.conclusion
theorem solve8670 : AffineWireTree.Solves t8670 goal := AffineWireTree.combine t8670 l8670 goal solve8671 solve8672
theorem solve8669 : AffineWireTree.Solves t8669 goal := N8669.conclusion
theorem solve8668 : AffineWireTree.Solves t8668 goal := N8668.conclusion
theorem solve8667 : AffineWireTree.Solves t8667 goal := N8667.conclusion
theorem solve8666 : AffineWireTree.Solves t8666 goal := N8666.conclusion
theorem solve8665 : AffineWireTree.Solves t8665 goal := AffineWireTree.combine t8665 l8665 goal solve8666 solve8667
theorem solve8664 : AffineWireTree.Solves t8664 goal := AffineWireTree.combine t8664 l8664 goal solve8665 solve8668
theorem solve8663 : AffineWireTree.Solves t8663 goal := N8663.conclusion
theorem solve8662 : AffineWireTree.Solves t8662 goal := AffineWireTree.combine t8662 l8662 goal solve8663 solve8664
theorem solve8661 : AffineWireTree.Solves t8661 goal := AffineWireTree.combine t8661 l8661 goal solve8662 solve8669
theorem solve8660 : AffineWireTree.Solves t8660 goal := N8660.conclusion
theorem solve8659 : AffineWireTree.Solves t8659 goal := N8659.conclusion
theorem solve8658 : AffineWireTree.Solves t8658 goal := AffineWireTree.combine t8658 l8658 goal solve8659 solve8660
theorem solve8657 : AffineWireTree.Solves t8657 goal := N8657.conclusion
theorem solve8656 : AffineWireTree.Solves t8656 goal := AffineWireTree.combine t8656 l8656 goal solve8657 solve8658
theorem solve8655 : AffineWireTree.Solves t8655 goal := AffineWireTree.combine t8655 l8655 goal solve8656 solve8661
theorem solve8654 : AffineWireTree.Solves t8654 goal := AffineWireTree.combine t8654 l8654 goal solve8655 solve8670
theorem solve8653 : AffineWireTree.Solves t8653 goal := AffineWireTree.combine t8653 l8653 goal solve8654 solve8673
theorem solve8652 : AffineWireTree.Solves t8652 goal := N8652.conclusion
theorem solve8651 : AffineWireTree.Solves t8651 goal := N8651.conclusion
theorem solve8650 : AffineWireTree.Solves t8650 goal := AffineWireTree.combine t8650 l8650 goal solve8651 solve8652
theorem solve8649 : AffineWireTree.Solves t8649 goal := AffineWireTree.combine t8649 l8649 goal solve8650 solve8653
theorem solve8648 : AffineWireTree.Solves t8648 goal := N8648.conclusion
theorem solve8647 : AffineWireTree.Solves t8647 goal := N8647.conclusion
theorem solve8646 : AffineWireTree.Solves t8646 goal := AffineWireTree.combine t8646 l8646 goal solve8647 solve8648
theorem solve8645 : AffineWireTree.Solves t8645 goal := AffineWireTree.combine t8645 l8645 goal solve8646 solve8649
theorem solve8644 : AffineWireTree.Solves t8644 goal := N8644.conclusion
theorem solve8643 : AffineWireTree.Solves t8643 goal := N8643.conclusion
theorem solve8642 : AffineWireTree.Solves t8642 goal := N8642.conclusion
theorem solve8641 : AffineWireTree.Solves t8641 goal := N8641.conclusion
theorem solve8640 : AffineWireTree.Solves t8640 goal := AffineWireTree.combine t8640 l8640 goal solve8641 solve8642
theorem solve8639 : AffineWireTree.Solves t8639 goal := AffineWireTree.combine t8639 l8639 goal solve8640 solve8643
theorem solve8638 : AffineWireTree.Solves t8638 goal := AffineWireTree.combine t8638 l8638 goal solve8639 solve8644
theorem solve8637 : AffineWireTree.Solves t8637 goal := AffineWireTree.combine t8637 l8637 goal solve8638 solve8645
theorem solve8636 : AffineWireTree.Solves t8636 goal := N8636.conclusion
theorem solve8635 : AffineWireTree.Solves t8635 goal := N8635.conclusion
theorem solve8634 : AffineWireTree.Solves t8634 goal := N8634.conclusion
theorem solve8633 : AffineWireTree.Solves t8633 goal := AffineWireTree.combine t8633 l8633 goal solve8634 solve8635
theorem solve8632 : AffineWireTree.Solves t8632 goal := N8632.conclusion
theorem solve8631 : AffineWireTree.Solves t8631 goal := N8631.conclusion
theorem solve8630 : AffineWireTree.Solves t8630 goal := AffineWireTree.combine t8630 l8630 goal solve8631 solve8632
theorem solve8629 : AffineWireTree.Solves t8629 goal := N8629.conclusion
theorem solve8628 : AffineWireTree.Solves t8628 goal := AffineWireTree.combine t8628 l8628 goal solve8629 solve8630
theorem solve8627 : AffineWireTree.Solves t8627 goal := N8627.conclusion
theorem solve8626 : AffineWireTree.Solves t8626 goal := N8626.conclusion
theorem solve8625 : AffineWireTree.Solves t8625 goal := N8625.conclusion
theorem solve8624 : AffineWireTree.Solves t8624 goal := AffineWireTree.combine t8624 l8624 goal solve8625 solve8626
theorem solve8623 : AffineWireTree.Solves t8623 goal := N8623.conclusion
theorem solve8622 : AffineWireTree.Solves t8622 goal := AffineWireTree.combine t8622 l8622 goal solve8623 solve8624
theorem solve8621 : AffineWireTree.Solves t8621 goal := AffineWireTree.combine t8621 l8621 goal solve8622 solve8627
theorem solve8620 : AffineWireTree.Solves t8620 goal := AffineWireTree.combine t8620 l8620 goal solve8621 solve8628
theorem solve8619 : AffineWireTree.Solves t8619 goal := AffineWireTree.combine t8619 l8619 goal solve8620 solve8633
theorem solve8618 : AffineWireTree.Solves t8618 goal := AffineWireTree.combine t8618 l8618 goal solve8619 solve8636
theorem solve8617 : AffineWireTree.Solves t8617 goal := AffineWireTree.combine t8617 l8617 goal solve8618 solve8637
theorem solve8616 : AffineWireTree.Solves t8616 goal := N8616.conclusion
theorem solve8615 : AffineWireTree.Solves t8615 goal := N8615.conclusion
theorem solve8614 : AffineWireTree.Solves t8614 goal := AffineWireTree.combine t8614 l8614 goal solve8615 solve8616
theorem solve8613 : AffineWireTree.Solves t8613 goal := N8613.conclusion
theorem solve8612 : AffineWireTree.Solves t8612 goal := AffineWireTree.combine t8612 l8612 goal solve8613 solve8614
theorem solve8611 : AffineWireTree.Solves t8611 goal := N8611.conclusion
theorem solve8610 : AffineWireTree.Solves t8610 goal := AffineWireTree.combine t8610 l8610 goal solve8611 solve8612
theorem solve8609 : AffineWireTree.Solves t8609 goal := AffineWireTree.combine t8609 l8609 goal solve8610 solve8617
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H4_R1.H1 := by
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
    have v1 : Valid t1 x := by
      refine push_valid 38 t0 ⟨l0, false⟩ x v0 ?_
      change 0 ≤ evalLinear l0 x
      rw [e0]
      exact hpos 2364 (by decide)
    have e1 : evalLinear l1 x = signedMass w 4412 := eval_mask w 4412 l1 (by decide +kernel)
    have v3089 : Valid t3089 x := by
      refine push_valid 38 t1 ⟨negLinear l1, true⟩ x v1 ?_
      change 0 < evalLinear (negLinear l1) x
      rw [evalLinear_neg, e1]
      exact neg_pos.mpr (hneg 4412 (by decide))
    have e3089 : evalLinear l3089 x = signedMass w 3406 := eval_mask w 3406 l3089 (by decide +kernel)
    have v5985 : Valid t5985 x := by
      refine push_valid 38 t3089 ⟨negLinear l3089, true⟩ x v3089 ?_
      change 0 < evalLinear (negLinear l3089) x
      rw [evalLinear_neg, e3089]
      exact neg_pos.mpr (hneg 3406 (by decide))
    have e5985 : evalLinear l5985 x = signedMass w 4819 := eval_mask w 4819 l5985 (by decide +kernel)
    have v7441 : Valid t7441 x := by
      refine push_valid 38 t5985 ⟨negLinear l5985, true⟩ x v5985 ?_
      change 0 < evalLinear (negLinear l5985) x
      rw [evalLinear_neg, e5985]
      exact neg_pos.mpr (hneg 4819 (by decide))
    have e7441 : evalLinear l7441 x = signedMass w 7505 := eval_mask w 7505 l7441 (by decide +kernel)
    have v8427 : Valid t8427 x := by
      refine push_valid 38 t7441 ⟨negLinear l7441, true⟩ x v7441 ?_
      change 0 < evalLinear (negLinear l7441) x
      rw [evalLinear_neg, e7441]
      exact neg_pos.mpr (hneg 7505 (by decide))
    have e8427 : evalLinear l8427 x = signedMass w 3207 := eval_mask w 3207 l8427 (by decide +kernel)
    have v8607 : Valid t8607 x := by
      refine push_valid 38 t8427 ⟨negLinear l8427, true⟩ x v8427 ?_
      change 0 < evalLinear (negLinear l8427) x
      rw [evalLinear_neg, e8427]
      exact neg_pos.mpr (hneg 3207 (by decide))
    have e8607 : evalLinear l8607 x = signedMass w 5804 := eval_mask w 5804 l8607 (by decide +kernel)
    have v8608 : Valid t8608 x := by
      refine push_valid 38 t8607 ⟨l8607, false⟩ x v8607 ?_
      change 0 ≤ evalLinear l8607 x
      rw [e8607]
      exact hpos 5804 (by decide)
    have e8608 : evalLinear l8608 x = signedMass w 7502 := eval_mask w 7502 l8608 (by decide +kernel)
    have v8609 : Valid t8609 x := by
      refine push_valid 38 t8608 ⟨l8608, false⟩ x v8608 ?_
      change 0 ≤ evalLinear l8608 x
      rw [e8608]
      exact hpos 7502 (by decide)
    exact solve8609 x (fun j => hw.nonneg _) (weights_mass w hw) v8609
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H4_R1.H1 := W113Vega13.PhysicalCase.solution
