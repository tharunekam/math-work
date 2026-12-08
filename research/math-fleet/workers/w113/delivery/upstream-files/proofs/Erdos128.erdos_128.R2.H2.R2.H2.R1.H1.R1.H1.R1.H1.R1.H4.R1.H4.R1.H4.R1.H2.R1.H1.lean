import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1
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
def t17325 := AffineClosure.negative t15749 l15749
def l17325 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t17326 := AffineClosure.positive t17325 l17325
def l17326 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t17327 := AffineClosure.positive t17326 l17326
def l17327 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,1]
def t17328 := AffineClosure.positive t17327 l17327
def l17328 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t17329 := AffineClosure.positive t17328 l17328
def l17329 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t17330 := AffineClosure.positive t17329 l17329
def t17331 := AffineClosure.negative t17329 l17329
def l17331 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t17332 := AffineClosure.positive t17331 l17331
def t17333 := AffineClosure.negative t17331 l17331
def l17333 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t17334 := AffineClosure.positive t17333 l17333
def t17335 := AffineClosure.negative t17333 l17333
def t17336 := AffineClosure.negative t17328 l17328
def l17336 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t17337 := AffineClosure.positive t17336 l17336
def l17337 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t17338 := AffineClosure.positive t17337 l17337
def t17339 := AffineClosure.negative t17337 l17337
def l17339 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t17340 := AffineClosure.positive t17339 l17339
def t17341 := AffineClosure.negative t17339 l17339
def l17341 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t17342 := AffineClosure.positive t17341 l17341
def t17343 := AffineClosure.negative t17341 l17341
def l17343 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,-1,1,1,1,-1]
def t17344 := AffineClosure.positive t17343 l17343
def t17345 := AffineClosure.negative t17343 l17343
def t17346 := AffineClosure.negative t17336 l17336
def l17346 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,-1,1,1,-1,-1]
def t17347 := AffineClosure.positive t17346 l17346
def l17347 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,-1,-1,1,1]
def t17348 := AffineClosure.positive t17347 l17347
def l17348 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t17349 := AffineClosure.positive t17348 l17348
def l17349 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t17350 := AffineClosure.positive t17349 l17349
def t17351 := AffineClosure.negative t17349 l17349
def l17351 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t17352 := AffineClosure.positive t17351 l17351
def t17353 := AffineClosure.negative t17351 l17351
def t17354 := AffineClosure.negative t17348 l17348
def t17355 := AffineClosure.negative t17347 l17347
def l17355 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t17356 := AffineClosure.positive t17355 l17355
def l17356 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t17357 := AffineClosure.positive t17356 l17356
def l17357 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,-1]
def t17358 := AffineClosure.positive t17357 l17357
def l17358 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t17359 := AffineClosure.positive t17358 l17358
def l17359 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,1]
def t17360 := AffineClosure.positive t17359 l17359
def t17361 := AffineClosure.negative t17359 l17359
def t17362 := AffineClosure.negative t17358 l17358
def l17362 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t17363 := AffineClosure.positive t17362 l17362
def t17364 := AffineClosure.negative t17362 l17362
def t17365 := AffineClosure.negative t17357 l17357
def l17365 : Linear 13 := ![-1,-1,1,1,-1,-1,1,-1,1,-1,1,1,1]
def t17366 := AffineClosure.positive t17365 l17365
def t17367 := AffineClosure.negative t17365 l17365
def t17368 := AffineClosure.negative t17356 l17356
def l17368 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t17369 := AffineClosure.positive t17368 l17368
def t17370 := AffineClosure.negative t17368 l17368
def t17371 := AffineClosure.negative t17355 l17355
def l17371 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t17372 := AffineClosure.positive t17371 l17371
def t17373 := AffineClosure.negative t17371 l17371
def t17374 := AffineClosure.negative t17346 l17346
def t17375 := AffineClosure.negative t17327 l17327
def l17375 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t17376 := AffineClosure.positive t17375 l17375
def l17376 : Linear 13 := ![-1,1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t17377 := AffineClosure.positive t17376 l17376
def l17377 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t17378 := AffineClosure.positive t17377 l17377
def l17378 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t17379 := AffineClosure.positive t17378 l17378
def l17379 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t17380 := AffineClosure.positive t17379 l17379
def t17381 := AffineClosure.negative t17379 l17379
def l17381 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t17382 := AffineClosure.positive t17381 l17381
def t17383 := AffineClosure.negative t17381 l17381
def t17384 := AffineClosure.negative t17378 l17378
def l17384 : Linear 13 := ![1,-1,-1,-1,1,1,1,-1,-1,1,-1,-1,-1]
def t17385 := AffineClosure.positive t17384 l17384
def l17385 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t17386 := AffineClosure.positive t17385 l17385
def l17386 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t17387 := AffineClosure.positive t17386 l17386
def l17387 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t17388 := AffineClosure.positive t17387 l17387
def t17389 := AffineClosure.negative t17387 l17387
def l17389 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t17390 := AffineClosure.positive t17389 l17389
def t17391 := AffineClosure.negative t17389 l17389
def l17391 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t17392 := AffineClosure.positive t17391 l17391
def t17393 := AffineClosure.negative t17391 l17391
def t17394 := AffineClosure.negative t17386 l17386
def t17395 := AffineClosure.negative t17385 l17385
def l17395 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t17396 := AffineClosure.positive t17395 l17395
def t17397 := AffineClosure.negative t17395 l17395
def t17398 := AffineClosure.negative t17384 l17384
def l17398 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t17399 := AffineClosure.positive t17398 l17398
def t17400 := AffineClosure.negative t17398 l17398
def l17400 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t17401 := AffineClosure.positive t17400 l17400
def t17402 := AffineClosure.negative t17400 l17400
def t17403 := AffineClosure.negative t17377 l17377
def t17404 := AffineClosure.negative t17376 l17376
def l17404 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t17405 := AffineClosure.positive t17404 l17404
def t17406 := AffineClosure.negative t17404 l17404
def l17406 : Linear 13 := ![1,-1,-1,1,-1,-1,1,1,-1,-1,1,1,1]
def t17407 := AffineClosure.positive t17406 l17406
def l17407 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t17408 := AffineClosure.positive t17407 l17407
def t17409 := AffineClosure.negative t17407 l17407
def t17410 := AffineClosure.negative t17406 l17406
def l17410 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t17411 := AffineClosure.positive t17410 l17410
def t17412 := AffineClosure.negative t17410 l17410
def t17413 := AffineClosure.negative t17375 l17375
def l17413 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t17414 := AffineClosure.positive t17413 l17413
def l17414 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1]
def t17415 := AffineClosure.positive t17414 l17414
def l17415 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t17416 := AffineClosure.positive t17415 l17415
def l17416 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t17417 := AffineClosure.positive t17416 l17416
def l17417 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t17418 := AffineClosure.positive t17417 l17417
def t17419 := AffineClosure.negative t17417 l17417
def l17419 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t17420 := AffineClosure.positive t17419 l17419
def l17420 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,1,1]
def t17421 := AffineClosure.positive t17420 l17420
def t17422 := AffineClosure.negative t17420 l17420
def t17423 := AffineClosure.negative t17419 l17419
def t17424 := AffineClosure.negative t17416 l17416
def l17424 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t17425 := AffineClosure.positive t17424 l17424
def t17426 := AffineClosure.negative t17424 l17424
def t17427 := AffineClosure.negative t17415 l17415
def l17427 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t17428 := AffineClosure.positive t17427 l17427
def l17428 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t17429 := AffineClosure.positive t17428 l17428
def l17429 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t17430 := AffineClosure.positive t17429 l17429
def t17431 := AffineClosure.negative t17429 l17429
def l17431 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t17432 := AffineClosure.positive t17431 l17431
def t17433 := AffineClosure.negative t17431 l17431
def l17433 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t17434 := AffineClosure.positive t17433 l17433
def t17435 := AffineClosure.negative t17433 l17433
def t17436 := AffineClosure.negative t17428 l17428
def t17437 := AffineClosure.negative t17427 l17427
def t17438 := AffineClosure.negative t17414 l17414
def t17439 := AffineClosure.negative t17413 l17413
def l17439 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t17440 := AffineClosure.positive t17439 l17439
def t17441 := AffineClosure.negative t17439 l17439
def t17442 := AffineClosure.negative t17326 l17326
def l17442 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t17443 := AffineClosure.positive t17442 l17442
def l17443 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t17444 := AffineClosure.positive t17443 l17443
def t17445 := AffineClosure.negative t17443 l17443
def t17446 := AffineClosure.negative t17442 l17442
def l17446 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t17447 := AffineClosure.positive t17446 l17446
def t17448 := AffineClosure.negative t17446 l17446
end W113Vega13.C00

namespace W113Vega13.C00.N17330
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17330
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17330.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x17fb7ddf,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0xb87f835,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x98c1768,0x1011021000011,[.raw 2 0x1d7dff5 23 0x12b020a3505340f30052e052c021d0618020f0a071413]⟩,⟨2,0x22df127,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xb325dd,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x629d6f,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x6d80564,0x1210010000111,[.raw 2 0x1df7fd5 8 0x134020130020904]⟩,⟨2,0x46f82ac,0x110020001111,[.raw 2 0x35fff55 19 0x1350205340f300a2c192b0a22021d08180f0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17330.length) := [(0xfb758,0,0),(0x1f6e5f,0,1),(0x1f6d0a,0,2),(0x1f6ce4,0,3),(0x1f6f12,0,4),(0x1f6db2,0,5),(0x1f6d44,0,6),(0x1f6e74,0,7),(0x1f6e94,0,8),(0x1f6d6a,0,9),(0x1f6db2,0,10),(0x1f6ecb,0,11),(0x1f6e04,0,12),(0xfb7aa,1,1),(0x1f6d6a,1,2),(0x1f6d41,1,3),(0x1f6f43,1,4),(0x1f6e17,1,5),(0x1f6da7,1,6),(0x1f6e0c,1,7),(0x1f6e61,1,8),(0x1f6d17,1,9),(0x1f6cc6,1,10),(0x1f6e32,1,11),(0x1f6f05,1,12),(0xf57a8b9,1,18),(0x5f2bf770,1,24),(0x2ce6374e,1,51),(0xfb869,2,2),(0x1f7103,2,3),(0x1f6bb6,2,4),(0x1f6ec4,2,5),(0x1f6f08,2,6),(0x1f6d53,2,7),(0x1f6bc4,2,8),(0x1f6edb,2,9),(0x1f6e08,2,10),(0x1f6c4e,2,11),(0x1f6e86,2,12),(0xfba8f,3,3),(0x1f6d5b,3,4),(0x1f6e31,3,5),(0x1f7090,3,6),(0x1f6b32,3,7),(0x1f66b7,3,8),(0x1f733e,3,9),(0x1f6c92,3,10),(0x1f6dd8,3,11),(0x1f6f03,3,12),(0x3740ebcd,3,24),(0x2ad95ee5,3,52),(0xfb89c,4,4),(0x1f6d45,4,5),(0x1f6d8c,4,6),(0x1f6dd8,4,7),(0x1f6d51,4,8),(0x1f6e73,4,9),(0x1f6c47,4,10),(0x1f7037,4,11),(0x1f6eb7,4,12),(0xb0139ea,4,29),(0x423bcdd9,4,46),(0xfb75f,5,5),(0x1f6d3a,5,6),(0x1f6e91,5,7),(0x1f6d31,5,8),(0x1f6d8e,5,9),(0x1f6da4,5,10),(0x1f6e2e,5,11),(0x1f6f42,5,12),(0xfb819,6,6),(0x1f6ba6,6,7),(0x1f6d03,6,8),(0x1f70a9,6,9),(0x1f6ee6,6,10),(0x1f6d19,6,11),(0x1f6c1e,6,12),(0xfb85f,7,7),(0x1f6fe7,7,8),(0x1f6b2c,7,9),(0x1f6d90,7,10),(0x1f6e24,7,11),(0x1f6f59,7,12),(0xfbbbf,8,8),(0x1f68ff,8,9),(0x1f712e,8,10),(0x1f6bea,8,11),(0x1f6a7c,8,12),(0xfb926,9,9),(0x1f6d3a,9,10),(0x1f6eae,9,11),(0x1f6dd9,9,12),(0xfb861,10,10),(0x1f6c4b,10,11),(0x1f6b1c,10,12),(0x6eb6bf97,10,43),(0x49a4a969,10,46),(0x9570d1b9,10,48),(0xf8adad72,10,53),(0xfb844,11,11),(0x1f6fd0,11,12),(0xfb923,12,12),(0x3aa1f86,13,36),(0x1bccd6b,13,46),(0x8dac921,13,49),(0xe8dc522,15,46),(0x9d4ab4,18,25),(0x1bba3c59,18,50),(0x328f2b4,18,52),(0x403b4d5,19,24),(0xcbe0c3,20,44),(0x470bc7,20,45),(0x5b044b8,20,46),(0x22c380b0,20,47),(0x546e470,20,51),(0x1ce35b57,22,43),(0x35e905f6,22,48),(0x2e3055,22,53),(0xc991e55,24,29),(0x2a769823,24,46),(0xbeef8b3,24,49),(0xc5d5597,24,51),(0x2e5cb97,25,29),(0x323ef5bf,25,43),(0x2e497ce,25,49),(0x21719348,29,43),(0xb52d7bf,29,44),(0x15b04d7d,29,45),(0x2251dea6,29,47),(0x128d089c,29,48),(0x11ba5833,29,52),(0x2894ae7b,32,36),(0x31e153c,32,48),(0x2ef9a49e,33,48),(0x6c108af,34,43),(0x6553707,34,45),(0x7a0ed96b,34,48),(0x38de4bd5,34,53),(0x11481761d,35,46),(0x50f968f6,35,51),(0x886050a,35,53),(0x3911926,36,39),(0x42b8ca97,36,43),(0x2093a73b,36,44),(0x562ee8a4,36,50),(0xbc2ebb98,36,52),(0x1d71506,39,51),(0xc90063,39,53),(0x15f5a8f,43,43),(0x1d4c4403,43,47),(0x6741dc2,43,52),(0x3d5aaacb,43,53),(0x19ea94cf,45,49),(0x8527d9,46,49),(0xf5aa20f4,46,50),(0x3c90c4c3,46,51),(0x9fc502a,46,52),(0x1f3f9fc4,46,53),(0x557dbd95,47,48),(0x27dfcad1,48,49),(0x5e4c5e02,48,50),(0x822fe5ad,49,52),(0xc0b1dffe,50,51),(0x27d9d720,50,53),(0x4ffc7e7,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(46975,![10,-6,-19,-35,8,-10,-16,32,40,-24,3,-11,-17]),(0xd9027,![20,13,-6,-4,40,-10,-7,4,-28,-7,-40,24,33]),(0x4e6a9,![4,28,-6,-32,9,0,-2,3,40,-32,-6,-15,0]),(0xafeb8,![12,13,-22,-12,32,7,-27,17,-24,-6,-33,36,40]),(0xba09b,![3,-5,7,20,-10,19,11,-15,-40,5,-6,-2,2]),(0x3747f,![8,-5,-10,-10,-12,19,12,4,5,-40,-4,-11,7]),(0x1de7cad,![3,-3,-2,-2,4,0,-4,2,-4,0,-2,3,3]),(0xd521e,![5,-5,-14,-40,-8,4,-13,14,38,-30,17,1,-8]),(0xe99a5,![11,1,-39,-9,40,-25,22,-32,16,29,9,18,-39])]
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
theorem conclusion : AffineWireTree.Solves t17330 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17330

namespace W113Vega13.C00.N17332
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17332
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17332.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x1efd4b957894b2f3b8,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020130020204]⟩,⟨2,0x1fcd937cbaa2e7172e,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201310130012e020c08]⟩,⟨2,0x1fc49ae160b54a31e,0x1001010101112,[.raw 2 0x1f77757 12 0x1310130012e020c08012f02]⟩,⟨2,0x44092d52569c6d5fa,0x110101011002,[.raw 2 0x35ddd7f 12 0x1310130012f06012e020c04]⟩,⟨2,0x995be9cb0a69e13c,0x1210010000111,[.raw 2 0x1df7fd5 8 0x134020130020904]⟩,⟨2,0x90dcad25f431b7dc,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201350131013006]⟩,⟨2,0x7f66a3265361a1b08,0x1110010000112,[.raw 2 0x15f7fd7 14 0x13402013502310230012f012e0a]⟩,⟨2,0xfb69e2c43811cae8,0x110012001111,[.raw 2 0x35f7f55 10 0x1310130012d06013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17332.length) := [(0x1aa8a499ede4bf9248,1,18),(0xdb7941bb7e5838c4c,3,26),(0x52f2dc4fb4c8a938ca,4,46),(0x4e0e7b980774c3ad48,10,31),(0x7e20bf13e636441644,13,36),(0x1e497035ebb7493a4e,13,46),(0x2323c87d6857a1ed88,13,49),(0x6514ab7e2758c6bba,13,52),(0x317371dcf62c3185f6,13,54),(0x12c51bbbebf0a7018,14,20),(0xa80137c0f33ddc94c,14,34),(0x3d4cd7bfb4b5fd47de,15,48),(0x82678ed9878ab499c,16,24),(0x2b3d8118992626e168,16,43),(0x5f78c9fd8b6416bae,16,53),(0x2ca3831d2f9cafa208,17,54),(0x2c796e55b0a340fb9c,18,35),(0x129feef5c5032af3a,18,43),(0x11d7e81b8d75a29e9c,18,54),(0xd62b2e41d251fe5d4,19,24),(0x88bb41bf38ee9aab2,19,54),(0x261eaf20000fce928,20,24),(0x9fa4d5e12436ed174,20,31),(0xd5267eec28d893e,20,39),(0x4f53ab01cadd39786,20,43),(0x152be1d99ceb0cb0fa,20,46),(0x11ecb7ef14a1387f92,20,52),(0x252cf2601b8a5f6050,22,35),(0x4ad25b1570fedcd3a2,22,48),(0x199e3f951477495f26,22,52),(0x908fce4d7c0e48e9c,24,24),(0x72b966487d24f9020,24,29),(0x10fdfc2c784cc96278,24,36),(0x8135e0af509c3fb6,24,40),(0x892a6ba7a046080c,24,41),(0x162f5454384de176fc,24,43),(0x4a00c2091af9cfc18,24,53),(0x1341838938809c252e,24,54),(0x1fb06fbf15d83afdd0,25,36),(0x2dce87a9bd078740a0,25,43),(0x5aee47697b4027c8,25,49),(0x12c2c672e5d229cf4,25,53),(0x187910d4d957bcd872,25,54),(0x1d93dbd7421940f488,26,49),(0x1d57d9ae805ca2d6fc,26,52),(0x24b19e2257a85091b4,26,54),(0x5a89ec37b89f12e98,27,52),(0x1e2951b241d8a61e80,28,48),(0x64b15e542b214dc3c,29,31),(0x32a5b99a0b7f32ba5c,29,36),(0x131744681b75fb402,29,39),(0x38fb1a70394fd6b9c8,29,47),(0x4d0aa73f5d8b7393c2,29,48),(0x2e6a1506442094e2c,29,52),(0xbe1f64696c248e314,31,34),(0x91487d5eecc201b0c,31,50),(0x1c6b4fda6a56b225b0,32,36),(0x647e5311c6efbaaf60,32,46),(0x35d1b465aec11af3ec,32,48),(0x2a0ccea65c379dd278,32,51),(0x5b64cf99facc47766,33,48),(0x6a0cc1592ee62bace,33,51),(0x4a3ec06d5a9e0ec4,34,39),(0x2145e2138aedff670,34,45),(0x54a37e8db44fec38be,35,46),(0x80c783b731f2bdf4,36,38),(0x11941078a7dfdb46e6,36,53),(0x28e6faef050b2e4dc,38,49),(0xb6dae1563db89dfc,39,43),(0x26d2b4ccdaec7557a,39,47),(0x3f696356c90006b4f,39,50),(0x2954398f4da3e7a9,39,52),(0x1945f00c9cffc3ab7,39,53),(0x57ebb3c903ba39570,40,43),(0x20b7edf38b7bffb20,40,49),(0x114d28cd404411abb,41,52),(0x2ceee682bc02d6653,42,52),(0x201a7cdfeae38fea57,43,46),(0x393ae22058b0347e46,45,49),(0x734d1fc49c52437fdb,46,50),(0x4cf3d7fc95f1e90254,47,47),(0xdc791e41efdefcbcd,51,51),(0x24e26c8c1371162b5d,51,54),(0x591e022d02b5c16c5,53,53)]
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
theorem conclusion : AffineWireTree.Solves t17332 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17332

namespace W113Vega13.C00.N17334
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17334
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17334.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x335a7,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201310130012e020c08]⟩,⟨2,96337,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201310130012c06]⟩,⟨2,80693,0x110101000211,[.raw 2 0x35ddff5 10 0x133012f012e06013702]⟩,⟨2,31070,0x110101020011,[.raw 2 0x35ddff5 8 0x12f020104013702]⟩,⟨2,0x2507d,0x1001010121100,[.raw 2 0x1f7775f 8 0x13702012f020104]⟩,⟨2,5575,0x111001020011,[.raw 2 0x357dff5 8 0x132020137022404]⟩,⟨2,51101,0x1020110101100,[.raw 2 0x1fd775f 6 0x13602013202]⟩,⟨2,27119,0x1001010101112,[.raw 2 0x1f77757 12 0x1310130012e020c08012f02]⟩,⟨2,0x18a95,0x100102111100,[.raw 2 0x37df55f 10 0x1310130012c06012b02]⟩,⟨2,54879,0x2110010000111,[.raw 2 0x35f7fd5 10 0x1340201350131013006]⟩,⟨2,81434,0x1210010000111,[.raw 2 0x1df7fd5 8 0x134020130020904]⟩,⟨2,3495,0x1110010000112,[.raw 2 0x15f7fd7 14 0x13402013502310230012f012e0a]⟩,⟨2,51160,0x121001010011,[.raw 2 0x377ddf5 6 0x13202013602]⟩,⟨2,54106,0x2110010001111,[.raw 2 0x35f7f55 10 0x1340131013006013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17334.length) := [(5115,0,0),(10289,0,1),(10250,0,2),(10338,0,3),(10188,0,4),(10389,0,5),(10240,0,6),(10370,0,7),(10425,0,8),(10339,0,9),(10505,0,10),(10336,0,11),(10269,0,12),(0x788e1,0,52),(5334,1,1),(10507,1,2),(10235,1,3),(10641,1,4),(10208,1,5),(10495,1,6),(10179,1,7),(9998,1,8),(10332,1,9),(9742,1,10),(10383,1,11),(10892,1,12),(0x96d38,1,18),(7337,1,39),(0x3d287,1,46),(0x680d1,1,49),(5239,2,2),(10300,2,3),(10526,2,4),(10257,2,5),(10438,2,6),(10244,2,7),(10103,2,8),(10299,2,9),(9897,2,10),(10356,2,11),(10681,2,12),(5159,3,3),(65182,3,4),(10319,3,5),(10318,3,6),(10326,3,7),(10361,3,8),(10293,3,9),(10381,3,10),(10336,3,11),(10219,3,12),(0x205a58,3,50),(0x28fef7,3,52),(0xa6c4f,3,55),(5446,4,4),(10248,4,5),(10619,4,6),(10040,4,7),(9923,4,8),(10365,4,9),(9395,4,10),(10332,4,11),(11121,4,12),(0xcda14,4,49),(5163,5,5),(10286,5,6),(10351,5,7),(10403,5,8),(10304,5,9),(10480,5,10),(10301,5,11),(10113,5,12),(5225,6,6),(10218,6,7),(10103,6,8),(10370,6,9),(9863,6,10),(10308,6,11),(10720,6,12),(5227,7,7),(10491,7,8),(10321,7,9),(10695,7,10),(10268,7,11),(10005,7,12),(33111,7,43),(0x19390,7,52),(5320,8,8),(10297,8,9),(11012,8,10),(10283,8,11),(9678,8,12),(5171,9,9),(10250,9,10),(10283,9,11),(10342,9,12),(5936,10,10),(10321,10,11),(8944,10,12),(0x3012e0,10,46),(0x8bd2e,10,51),(5171,11,11),(10305,11,12),(5728,12,12),(0x4f93c,12,55),(0x631e3,13,52),(0x4bffa,14,34),(92413,14,52),(76090,18,35),(0x353b2,18,48),(87432,18,55),(1502,20,43),(0xe28cc,22,48),(0x679d2,22,52),(0x3aa8c,23,43),(42333,24,24),(0x39fc6,24,43),(0x4c820,24,55),(66127,25,43),(13083,26,43),(0xa6924,26,48),(0x33b5e,26,52),(9994,28,48),(48449,28,52),(0x210c3,29,29),(0x4dcc9,29,43),(98920,29,47),(0x7a16b,29,48),(39409,31,34),(82132,31,54),(4641,32,39),(0x3739e,32,46),(0x158937,32,48),(0x80dd8,32,49),(0x3457d,32,52),(14330,33,39),(0x7abf9,34,43),(0x11dc50,34,47),(12780,34,48),(0x2e3aa7,35,36),(0x216a0b,35,46),(0x236cc3,35,49),(0x834c2,35,51),(20751,36,39),(0x1a5de,36,43),(5580,38,52),(28114,39,45),(9615,39,51),(29119,39,55),(12233,40,43),(0xc206a,43,43),(0x25389,45,51),(0x892a1,46,50),(0x3256e,46,51),(0x48015,46,53),(0x12042e,46,55),(0x90002,47,47),(0xd9cdc,47,48),(0xb3105,47,51),(0x3d15e,48,50),(0xcaf1c,48,53),(0x647d2,48,55),(0x5f2c2,51,54),(71218,52,55),(0x7442a,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1146,![4,-17,-11,2,-24,5,-12,10,19,-1,40,-1,-35]),(73180,![4,-1,-3,3,2,-1,0,2,-2,-1,0,-1,0])]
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
theorem conclusion : AffineWireTree.Solves t17334 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17334

namespace W113Vega13.C00.N17335
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17335
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17335.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2363429d586e64,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201310130012e020c08]⟩,⟨2,0x101c20872340c8,0x100102111100,[.raw 2 0x37df55f 10 0x1310130012c06012b02]⟩,⟨2,0x1490cf464c0080,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201310130012c06]⟩,⟨2,0x18e883ba16bef0,0x110201000011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x3f374bb5acab8,0x110101011002,[.raw 2 0x35ddd7f 12 0x1310130012f06012e020c04]⟩,⟨2,0xbceec3635320,0x1001010101112,[.raw 2 0x1f77757 12 0x1310130012e020c08012f02]⟩,⟨2,0xcd560e2b2ce4,0x1210010000111,[.raw 2 0x1df7fd5 8 0x134020130020904]⟩,⟨2,0xf9f1ff3ab22c,0x2110010000111,[.raw 2 0x35f7fd5 10 0x1340201350131013006]⟩,⟨2,0x7cf66509683f8,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201350131013006]⟩,⟨2,0x9716ba71031e0,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0x596fb1600834c,0x1011010200111,[.raw 2 0x1d77fd5 19 0x5350534052e021d04160215020f0f0f013002]⟩,⟨2,0x10027fd6e704ec,0x1020110101100,[.raw 2 0x1fd775f 6 0x13602013202]⟩,⟨2,0x3a965e8d4404,0x121001010011,[.raw 2 0x377ddf5 6 0x13202013602]⟩,⟨2,0x20ced01e73810,0x2001101111000,[.raw 2 0x3f5d57f 10 0x1350131013006013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17335.length) := [(0x684706c074167c,1,46),(0x5b1de5e6197fe0,3,22),(0x4431dfa6b8a780,3,26),(0x52d037411d4ac,3,38),(0x1ee247574be638,4,55),(0x22cb97ca98a008,13,43),(0x85a957a44ae40,13,46),(0x7d0aa30cfadfa2,13,48),(0xa293281389ec4,13,49),(0x12b3ad76f854a0,13,50),(0x19b3e693125a4c,13,52),(0x1e5b7ab11dbe10,14,24),(0x276fba817eddf8,14,35),(0x3bad5c148edab0,14,50),(0x3a04822d1fbe5c,14,52),(0x101394d7bf94c6,15,48),(0x390c780eed910,15,49),(0x40677b943a5608,17,35),(0x19fbe4ce249e2e,17,48),(0x181432842d0900,17,51),(0x29fe9c7c24ba8,18,50),(0x6e95a9388e018,20,46),(0xa1db880d55560,21,48),(0x4ff8855045b28,21,52),(0x7264f3f3bcd7f2,22,48),(0x57ae64fa286f30,22,52),(0x444cdb6188ad8,24,38),(0x23cafc83b2be0,24,39),(0x85ffa8dada3c30,24,50),(0x13d5fe292ffad8,25,52),(0x409d4720cfad10,26,35),(0x19ac56c2e9a29e,26,48),(0xac3896cfa98e4,26,50),(0xb835f3b254cb0,26,52),(0x1b38393e382e1a,29,48),(0x9a1fa2479da14,29,50),(0x278f1ec8551a98,29,55),(0x17075dc72d6ad4,30,49),(0x192aa22087c278,30,55),(0x13b52fbe1db274,31,47),(0x3f4e0034a43910,31,50),(0x1e0dabcc8cbeac,31,52),(0xee1ddddc9b4d0,32,32),(0xee4ac010f94c,32,39),(0x7aafac00a09854,32,46),(0x5d57189902f0a6,32,48),(0x29dee34317b248,32,49),(0x81b29f8aba8c28,32,55),(0x176f59054e68,33,39),(0x4712c5b0c0a1fa,33,48),(0x16ee5aa567500c,33,52),(0x3130896987ad8,33,55),(0xa1c9b954807aa4,34,43),(0x1e9d3f48ebbebc,34,45),(0xa1c39dfce02770,35,46),(0x62eabd646b398c,35,49),(0x26ee7b9668d824,35,51),(0xb6ab02c3d002,38,45),(0x29474f5921a9d,38,48),(0x498a9a50f3660,39,45),(0x21089e5ca347a,39,47),(0x95cc788187d0,40,48),(0xb4d09073eb0440,43,43),(0x5a93ba7132e5fa,43,46),(0x2d1f91a72494f8,43,55),(0x49b3eb80b95d20,45,49),(0x22ed4d5d29ee,45,52),(0x1b7d10e774d3d6,45,54),(0x101fb20e0279bc,46,50),(0xe2f76cbd644ce,47,47),(0xc00e3ec2737e2,47,54),(0x91f76ed400556,47,55),(0x3706270e9a5129,48,53),(0x78a7b7df0337a4,49,50),(0xc21f23bff1b62e,50,55),(0x256e00a4e8db1c,51,51),(0x875fa53f2d4ad0,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t17335 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17335

namespace W113Vega13.C00.N17338
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17338
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17338.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x7b0493be44a,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020130020204]⟩,⟨2,0xe5c9749ab1a,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201310130012e020c08]⟩,⟨2,0x42920841a1e,0x110021000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0xb57271c7ca,0x1001010100112,[.raw 2 0x1f777d7 12 0x12e020c0401310130012f06]⟩,⟨2,0x24dca7091c6,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12b0222020206013002]⟩,⟨2,0x7ce9d42c7a,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020134020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17338.length) := [(0xbd155743a4c,1,24),(0x8ad12156bcf6,4,46),(0x5e76a3dc190,4,53),(0x28766cc91d90,10,46),(0x2da0a09d970c,12,13),(0x75a2f4a2eec,12,14),(0xe054152d3f8,12,19),(0x1a35128b14f4,12,24),(0x505d06eb678,12,25),(0x71b48e7c63c,12,26),(0x18dfdd652996,12,49),(0x95b1a64db32,12,53),(0xbb31e560bc,13,24),(0x31241080f6dc,13,36),(0x134f4169e8a,13,46),(0x156849c9b780,13,53),(0x2ea381e23bc,14,51),(0xabcf4162608,14,54),(0x790e63f40c0,15,36),(0x4555166eb76,15,49),(0x223e6902c0,15,53),(0x10877d169684,15,54),(0x13808a9ea6c,16,24),(0x3bed37c4d0,16,43),(0x690122bac20,17,34),(0x108ba34848bc,18,35),(0x10bc80fc00ce,18,50),(0x95b02d4fe,20,39),(0x113b517fb6a4,20,47),(0x280b948d21c,20,54),(0x1a005b0821c,21,51),(0x52dea9b66e0,21,54),(0xba2e4d04110,22,36),(0x82bb0667040,22,49),(0x51ff1ae7732,22,51),(0x1b440d1255e0,22,54),(0x37a5f9d9392,23,49),(0x3d8ea507464,24,24),(0x136fb05b3930,24,29),(0x2744a435290,24,34),(0x80eadea13b6,24,43),(0xaab4c0bf1a6,24,49),(0x4850f31410,29,29),(0xd41307c8958,29,36),(0x70b87377c8,29,39),(0x122ef7df77c,29,44),(0x13c9667f1488,29,47),(0x143251176744,29,51),(0x247eacf80580,29,54),(0x17f31118a8,31,47),(0x6ab8268acc,32,36),(0xa01e630dc88,32,46),(0x127d03bc1a00,32,48),(0x440ed588d6,32,49),(0x13527a541de0,32,51),(0x6ef6fa41ae0,33,51),(0x755591a034,34,38),(0x273ba264902,34,39),(0x213ea99ce56,34,44),(0x1ed54e19d0e2,34,47),(0x3fd981d32b3e,35,46),(0x50f93459f7f8,35,49),(0xf88a53bd3ae,36,47),(0xbd2aedc62d4,36,50),(0xce79835c6a,38,54),(0x147fdb99321,39,43),(0x1fb2bb0072,42,43),(0x2d93742a4,42,54),(0xa1fdefb344,43,46),(0x119672a748f,43,49),(0x1de12c51560a,43,54),(0x10c32279932,46,47),(0x459a5be67da1,46,50),(0xc02c4fa1eb4,46,51),(0x2835f55f86e4,47,47),(0x1571b692675f,47,52),(0xfd1460051be,47,54),(0x742d61a8eaa,48,49),(0x7f3e1b1b200,48,52),(0x81cc9c1d05c,49,49),(0x112dfd47f045,50,51),(0x12c1d6b319ba,50,53),(0x959e2ec1b3,51,51),(0x95d10b6c08,52,52),(0x66bcead4f4a,53,53)]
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
theorem conclusion : AffineWireTree.Solves t17338 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17338

namespace W113Vega13.C00.N17340
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17340
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17340.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x7040b,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201310130012c06]⟩,⟨2,0x57db9,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201310130012e020c08]⟩,⟨2,34009,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013402]⟩,⟨2,17696,0x1001010101112,[.raw 2 0x1f77757 12 0x1310130012e020c08012f02]⟩,⟨2,29646,0x1102111000,[.raw 2 0x3f5f57f 8 0x13402012d020c04]⟩,⟨2,44005,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1360130012b06012d02]⟩,⟨2,11229,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201360130012b06]⟩,⟨2,43763,0x100101211000,[.raw 2 0x37ddd7f 12 0x130020131012c012b022208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17340.length) := [(7361,0,0),(14565,0,1),(15017,0,2),(15718,0,3),(15753,0,4),(15269,0,5),(14611,0,6),(14125,0,7),(14994,0,8),(15193,0,9),(14076,0,10),(14758,0,11),(15233,0,12),(6650,1,1),(14091,1,2),(15090,1,3),(15911,1,4),(15778,1,5),(14888,1,6),(14261,1,7),(15012,1,8),(15136,1,9),(15145,1,10),(15181,1,11),(14312,1,12),(0x126f4b,1,46),(24685,1,47),(6476,2,2),(14546,2,3),(14928,2,4),(15696,2,5),(15505,2,6),(15794,2,7),(14724,2,8),(14589,2,9),(15442,2,10),(14719,2,11),(14657,2,12),(7599,3,3),(13689,3,4),(15734,3,5),(16256,3,6),(14784,3,7),(13946,3,8),(13685,3,9),(15693,3,10),(14204,3,11),(13793,3,12),(0x1ed5a1,3,55),(6443,4,4),(14791,4,5),(15845,4,6),(15998,4,7),(14258,4,8),(13933,4,9),(16385,4,10),(14733,4,11),(13880,4,12),(76479,4,18),(60957,4,39),(0x2f6682,4,46),(6954,5,5),(14959,5,6),(14816,5,7),(14867,5,8),(15068,5,9),(14692,5,10),(14556,5,11),(15763,5,12),(7288,6,6),(13879,6,7),(15109,6,8),(15296,6,9),(13749,6,10),(14712,6,11),(15639,6,12),(7126,7,7),(15617,7,8),(15832,7,9),(14526,7,10),(15783,7,11),(15033,7,12),(0x19ee9,7,43),(13562,7,47),(0x30701d,7,49),(7451,8,8),(14756,8,9),(15718,8,10),(15198,8,11),(14477,8,12),(7196,9,9),(15915,9,10),(15121,9,11),(14136,9,12),(6462,10,10),(15104,10,11),(16566,10,12),(0xbe9d3,10,31),(0x48db07,10,36),(0x2ae878,10,46),(0xd9013,10,48),(7591,11,11),(15285,11,12),(0xee5f9,11,34),(0xf3dba,11,43),(6497,12,12),(0xbc1f2,12,24),(0x6f1624,12,34),(0x32b2b3,12,43),(0x23bd9e,12,49),(0x10119e,13,36),(0x7a722,13,55),(0x9b27b,14,55),(0x3447f,15,36),(47267,15,47),(0xbbeff,15,49),(0x20ee4,15,55),(0x49175,16,43),(1369,16,46),(8548,16,47),(0x581e3,17,55),(48875,18,24),(94143,20,31),(0x4c36e,20,48),(0x7898d,23,55),(0x8f08f,24,34),(0xd9958,24,36),(0x6d83c,24,43),(0x2a54c,24,47),(0x1a945,24,49),(1536,25,49),(0x48343,26,55),(11379,29,31),(0x4024d,29,48),(0x3e8cf,30,47),(0x1e963,31,47),(0x627a5,32,36),(2,32,39),(96381,32,46),(0xef98a,32,48),(0x4b4b8,32,55),(0x3e058,33,55),(0x23f2c0,34,45),(0x525fb,34,46),(0x4b6854,34,48),(16791,35,39),(0x11a526,35,46),(0x3f4c19,35,49),(20942,36,38),(0x2f1261,36,47),(0x5a3c4,36,49),(0x27b91d,36,50),(0xe922f,36,51),(61092,36,52),(29296,39,45),(20549,40,43),(20332,40,55),(0x1ef99,43,43),(0x91d9a,45,47),(53544,45,51),(0x7e9f1,45,52),(0x25675,46,48),(80057,46,51),(0x54f4f,48,50),(0xa9255,48,51),(0x194f18,48,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(85288,![2,0,-3,0,1,1,0,2,-2,-2,-2,1,4]),(831,![15,3,6,40,-5,12,21,-30,-18,-18,-6,-22,-10]),(1338,![8,-26,-27,-16,-13,12,19,8,-10,-10,40,1,-29]),(1502,![23,38,17,-3,-35,-40,14,22,-8,-8,23,-10,11]),(2839,![2,3,-40,-9,3,1,3,33,2,-1,-9,-9,22]),(8925,![1,0,1,-1,1,-4,0,2,4,0,0,-1,-3]),(850,![16,-4,-23,40,5,-1,9,-8,0,-13,14,-5,-14]),(6,![12,18,-1,-26,-40,16,19,16,-14,-28,19,-2,-31])]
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
theorem conclusion : AffineWireTree.Solves t17340 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17340

namespace W113Vega13.C00.N17342
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17342
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17342.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x5d73e,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201360130012d06]⟩,⟨2,0x551cd,0x110101010002,[.raw 2 0x35dddff 14 0x12f02013801360130012e012b0a]⟩,⟨2,33351,0x100102111100,[.raw 2 0x37df55f 10 0x1360130012d06012b02]⟩,⟨2,2649,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13602012d02]⟩,⟨2,91296,0x1020110101100,[.raw 2 0x1fd775f 6 0x13702013202]⟩,⟨2,91741,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13802013402]⟩,⟨2,12321,0x121001010011,[.raw 2 0x377ddf5 6 0x13202013702]⟩,⟨2,3190,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1360130012b06012d02]⟩,⟨2,34049,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201360130012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17342.length) := [(771,0,0),(1390,0,1),(1425,0,2),(1590,0,3),(1467,0,4),(1688,0,5),(1319,0,6),(1549,0,7),(1320,0,8),(1328,0,9),(1389,0,10),(1365,0,11),(1679,0,12),(710,1,1),(986,1,2),(1639,1,3),(1402,1,4),(1755,1,5),(1859,1,6),(1284,1,7),(991,1,8),(1741,1,9),(1413,1,10),(1487,1,11),(1374,1,12),(38664,1,18),(0x39631,1,24),(0x26c6e,1,31),(65269,1,39),(0x28ca87,1,56),(1259,2,2),(2273,2,3),(1255,2,4),(2067,2,5),(250,2,6),(1658,2,7),(1611,2,8),(375,2,9),(1672,2,10),(1530,2,11),(1956,2,12),(72910,2,46),(799,3,3),(1872,3,4),(826,3,5),(957,3,6),(1349,3,7),(1780,3,8),(1496,3,9),(1315,3,10),(1727,3,11),(1405,3,12),(707,4,4),(1894,4,5),(1452,4,6),(1445,4,7),(946,4,8),(1504,4,9),(1296,4,10),(1462,4,11),(1717,4,12),(0x7764f,4,46),(223,5,5),(1183,5,6),(1583,5,7),(2367,5,8),(1489,5,9),(1401,5,10),(1493,5,11),(1299,5,12),(1486,6,6),(1112,6,7),(1025,6,8),(2689,6,9),(1390,6,10),(1482,6,11),(798,6,12),(825,7,7),(1755,7,8),(987,7,9),(1560,7,10),(1372,7,11),(1672,7,12),(758,8,8),(537,8,9),(1832,8,10),(1309,8,11),(1819,8,12),(1315,9,9),(1276,9,10),(1585,9,11),(985,9,12),(16481,9,53),(836,10,10),(1412,10,11),(1374,10,12),(0x4f8ca7,10,36),(815,11,11),(1484,11,12),(926,12,12),(90424,12,46),(0x4fe46,13,43),(0x6467a,13,46),(0x7a0e5,13,53),(23948,14,29),(0x58f5e,14,34),(0x3f9e1,14,53),(0x3f899,15,46),(67729,16,43),(0x56f99,16,47),(28625,17,46),(19925,18,53),(26221,24,29),(0xb320e,24,34),(0x19c21,24,36),(0xbea5c,24,43),(58227,24,49),(27033,24,51),(43839,24,53),(79033,24,54),(4897,25,39),(0x186ad,25,46),(0x28f9d,26,46),(87414,29,31),(0x1904b,29,45),(0x45ec2,29,47),(0x7f28f,29,48),(0x8857a,31,34),(0x54fbf,31,50),(0x81ee2,32,46),(0xd1999,32,48),(1483,33,39),(0x5ae27,33,48),(0x365ff,34,45),(0x71f31,34,53),(0x21fc7,34,56),(0x212b1f,35,36),(0x27721f,35,46),(0x3f292,35,51),(0x144502,35,53),(0xe90e3,35,56),(0x1c244,36,45),(0x5a2ac,36,49),(0x249767,36,50),(1565,39,44),(8560,39,50),(0xe6bb4,43,43),(0x37b8f,43,53),(0x1520c0,43,56),(0x4fe83,44,46),(0xee38b,44,51),(0x18b91,44,52),(16396,44,54),(0xda202,45,47),(0x24a6b6,45,49),(0x36456,45,52),(0x10250e,46,50),(0x64894,46,51),(0x6908a,47,48),(0x1af70,47,50),(0x2aa25,47,53),(0x1e0446,48,49),(0x6e8b0,48,50),(0xb1af7,49,56),(16455,53,53),(0x175612,53,54),(0xddc05,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(64042,![1,0,-4,-1,1,0,0,4,0,-1,-1,-1,1]),(0x376cb,![2,1,-2,-1,2,0,-1,1,-1,0,-3,0,4]),(660,![15,5,-23,-12,17,0,-8,11,-5,-2,-25,0,40]),(1892,![7,14,16,-22,17,-40,-3,0,27,11,-5,3,-9]),(1223,![2,7,22,40,22,-11,-15,-22,-30,21,-20,22,1]),(53,![4,-11,34,10,-1,6,-40,11,18,-36,5,-1,16])]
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
theorem conclusion : AffineWireTree.Solves t17342 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17342

namespace W113Vega13.C00.N17344
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17344
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17344.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x713dcc88bfde4576686e,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201310130012c06]⟩,⟨2,0x15849d1199bcc4c28be7e,0x110201000011,[.raw 2 0x35fdff5 24 0x139022404012a01290128012701261421141a461801af11]⟩,⟨2,0x7f8478118ad401a752e2,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201310130012e020c08]⟩,⟨2,0x844ca2ef3b0e05d4e6de,0x112001000011,[.raw 2 0x35fdff5 22 0x13902012a01290128012701261421141a461801af11]⟩,⟨2,0x2826307356de4951a292,0x1002110111100,[.raw 2 0x1fd755f 22 0x12a01290128012701261421141a461801af11013902]⟩,⟨2,0x4f9fa3369dcd937b6e90,0x100102111100,[.raw 2 0x37df55f 10 0x1310130012c06012b02]⟩,⟨2,0x1a35d0b79567b342bb0e,0x112011000011,[.raw 2 0x35f5ff5 8 0x139020704013602]⟩,⟨2,0x2b262f94afdca3c98fe4,0x121001010011,[.raw 2 0x377ddf5 6 0x13202013702]⟩,⟨2,0x408195476009252d35ec,0x110011000211,[.raw 2 0x35f5ff5 6 0x12d02013602]⟩,⟨2,0xc47b36130735ae1eaba,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x138020c0401310130012d06]⟩,⟨2,0x522cd96f05dcf1ccd8b0,0x1020110101100,[.raw 2 0x1fd775f 6 0x13702013202]⟩,⟨2,0x3cb0ab051348db5334e,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020134020c04]⟩,⟨2,0xcaf3c08a1a3140fcc32,0x1001010101112,[.raw 2 0x1f77757 12 0x1310130012e020c08012f02]⟩,⟨2,0x1a10ac25ccc3defce49c,0x1001210101110,[.raw 2 0x1f77757 25 0x5390535053405330a2e052b0a24061804100a0c0f15012f02]⟩,⟨2,0xcad05a3cf71f65c779c,0x100101112000,[.raw 2 0x37dd5ff 6 0x13002013102]⟩,⟨2,0x451d09f24325c4072f54,0x1001010100112,[.raw 2 0x1f777d7 12 0x12e020c0401310130012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17344.length) := [(0xa12fe16105f1b27e0c0,13,14),(0x14badaa23230da746290,13,23),(0xc7d9019859d2d3addbae,13,43),(0x5ce516a7483a9861593e,13,45),(0x11ecc8deb2dbd5ba81c6c,13,53),(0x18c4e90b5e09ba449b18,14,25),(0x7552dc5963b45d084d0,15,51),(0x48ce91a0e3881c874944,15,53),(0x207e0f70f08b19f7ddc,16,32),(0x1823a74d6be3c09909d24,16,35),(0x7bbff797b734d91bd7b8,16,43),(0xdd6cece6229993355c24,16,47),(0x2053838c1e99c1ee7a44,16,49),(0x9d57c08ee5d782033dfe,16,51),(0xa8fd042940e8f98790,17,44),(0xba2df008ab077e831f0,17,48),(0x8f5c0ada5fd80bed8d2a,17,51),(0x239c0154d2dea11c7fe84,18,35),(0x509a4f843d1ce44f63e6,18,53),(0x2c0df33bc72f4002e9ce,19,53),(0xca86624be8fb7253060,20,55),(0x355a9dbcb30986724aac,21,36),(0x13c988d02716ed128f3a4,22,35),(0x265125488ad8121d3efcc,22,45),(0x187acb4749d60b1254f0a,22,48),(0x150bb742022d3124a1d8,22,55),(0x3cdc184082f4cfb9e528,24,24),(0x1524d858c838ff478b04,24,38),(0x90c817c7b85d6edd9be,24,39),(0xf383b88d69ef94500536,24,56),(0x13e3cd4fe50caeb4b2ac,25,49),(0x19bd91599013b8f2b398c,26,35),(0x3c5a204e4984f38bc574,26,45),(0x6fbf29cc1c268a80fb0,26,48),(0xe9e595fb99d1bdb5039e,26,51),(0x7801bba8da76c2f7eb48,26,53),(0x6aa228d2b4369a158f3c,28,35),(0xb112d51c1a2631d5a800,28,36),(0xed6331f39e30d0fe784a,29,48),(0x16c91767754bec44f8ef8,29,57),(0x766b505378e0380153e4,30,49),(0xb183baa1e70347fa8c0,30,57),(0x253620d04b46616c97f0,31,32),(0x256c88cbe610fdc1657c,31,33),(0xd565fcaae59e4cff4598,31,35),(0x54d2737e720eaceb3976,31,47),(0x83c8a4b557f02f0828ca,31,50),(0x3efe5482d79080f9f702,31,51),(0xb635954b200e7bac50be,31,57),(0x107812dfe77004208051a,32,46),(0x144ea4189622506628c1a,32,48),(0x22f76bebb93eaf90100a,32,51),(0x27f898c4f29b70e4b659c,33,36),(0x10c6b138853f221b21e86,33,45),(0x857f06dbcacc618443da,33,47),(0x1abbb0af9ef7aa6c89114,33,48),(0x61770a252be91d5e248e,33,51),(0x1fa941f5debd47dc33dcc,33,57),(0x44b11346ab951213cbba,35,42),(0x12d829e2cfe5342258d6,36,40),(0x4989f32268d4404ae8c0,36,41),(0x22019bd96f3d54e8ff78,38,48),(0x120ccbd0efc5f6d9581b,40,43),(0x1370da82060ef136a885,40,47),(0x324b23ccd44f1b8bbdf,40,49),(0xd09f27b99abc2a510ae,41,43),(0x19a23549d98b8ff6e653,41,45),(0x2e80c07afe4e7f544b6d,41,57),(0x111ba6c6b33cdf828b14,42,45),(0x1b14a7c667995f7626b0,42,51),(0x11a1ff1be24aeef2cc236,44,44),(0x1f2858575437c02abd0c,44,51),(0x4302c5322eb31c6198d4,46,56),(0x243820b0e10cd58485b4,48,54),(0x10e6b3af8b650b9f5e3d5,55,55),(0x1355feafb4a041ec59b4c,56,56)]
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
theorem conclusion : AffineWireTree.Solves t17344 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17344

namespace W113Vega13.C00.N17345
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17345
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17345.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x157c8e0e,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201310130012c06]⟩,⟨2,0x104dac18,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201310130012e020c08]⟩,⟨2,0x148552b,0x1011010200111,[.raw 2 0x1d77fd5 12 0x131012c012b022208013002]⟩,⟨2,0x60aea02,0x1000110121100,[.raw 2 0x1fd775f 6 0x13902013202]⟩,⟨2,0x30174c6,0x1001102111000,[.raw 2 0x1f5f57f 8 0x134020c04012d02]⟩,⟨2,0x3fd209,0x121001010011,[.raw 2 0x377ddf5 6 0x13202013702]⟩,⟨2,0x50535ea,0x1102110000,[.raw 2 0x3f5f5ff 12 0x1380201310130012d020c08]⟩,⟨2,0x765964,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020134020c04]⟩,⟨2,0x196db48,0x1001010101112,[.raw 2 0x1f77757 12 0x1310130012e020c08012f02]⟩,⟨2,0x4299f48,0x1020110101100,[.raw 2 0x1fd775f 6 0x13702013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17345.length) := [(0xb1a87,0,0),(0x16367f,0,1),(0x16364c,0,2),(0x163572,0,3),(0x1637f8,0,4),(0x1637a1,0,5),(0x1635c2,0,6),(0x163516,0,7),(0x163555,0,8),(0x16381c,0,9),(0x163371,0,10),(0x16370d,0,11),(0x1639b6,0,12),(0xb1bce,1,1),(0x1635c0,1,2),(0x163787,1,3),(0x163647,1,4),(0x16355d,1,5),(0x1635dd,1,6),(0x1637d6,1,7),(0x1636c3,1,8),(0x163613,1,9),(0x163645,1,10),(0x163630,1,11),(0x1636c9,1,12),(0xdfd5b75,1,18),(0x6f9b21e,1,31),(0xb1aed,2,2),(0x163bd4,2,3),(0x1633f6,2,4),(0x163878,2,5),(0x1636bc,2,6),(0x163664,2,7),(0x16378a,2,8),(0x163432,2,9),(0x163961,2,10),(0x163463,2,11),(0x16302c,2,12),(0x37d38741,2,53),(0xb1b16,3,3),(0x16370e,3,4),(0x16371b,3,5),(0x1634e4,3,6),(0x1631c8,3,7),(0x1636ef,3,8),(0x163646,3,9),(0x163397,3,10),(0x1637f7,3,11),(0x163988,3,12),(0x14016135,3,34),(0xb1a97,4,4),(0x163536,4,5),(0x1636db,4,6),(0x16390e,4,7),(0x163688,4,8),(0x16357d,4,9),(0x163915,4,10),(0x1635a5,4,11),(0x1633ba,4,12),(0xb1be4,5,5),(0x1636b2,5,6),(0x16333e,5,7),(0x1636bf,5,8),(0x16347b,5,9),(0x1637fd,5,10),(0x16365c,5,11),(0x163389,5,12),(0xb1b8d,6,6),(0x163568,6,7),(0x16362f,6,8),(0x163709,6,9),(0x163597,6,10),(0x1636c3,6,11),(0x163650,6,12),(0xb1c63,7,7),(0x163585,7,8),(0x16392d,7,9),(0x163297,7,10),(0x16380d,7,11),(0x163ea6,7,12),(0xb1b6b,8,8),(0x16369c,8,9),(0x16356c,8,10),(0x1636a7,8,11),(0x16369e,8,12),(0xb1ac4,9,9),(0x163930,9,10),(0x1635ac,9,11),(0x1633d1,9,12),(0xb1877,10,10),(0x1637f2,10,11),(0x163c7d,10,12),(0x73f18ef,10,53),(0xb1ab2,11,11),(0x1633e3,11,12),(0x24250786,11,56),(0xb1973,12,12),(0x19e4fed0,12,24),(0x1839b3d9,12,46),(0x13d5c6d6,13,46),(0x3164493,13,49),(0x77a8ec7,14,34),(0x1e4e4e50,14,53),(0x131f0380,15,46),(0xbe475f,16,47),(0x813a770,16,49),(0xebbc871,18,35),(0x525987,18,44),(0x5fc3a1e,18,57),(0x8956f5,20,53),(0xf563484,24,34),(0xbd3f3ec,24,36),(0x8a622aa,24,43),(0xd7a23b1,24,51),(0x83c5e56,25,46),(0x18c46c4a,25,49),(0x232fc44,28,53),(0x10a9ed77,29,36),(0x19aa260,29,48),(0x42835e8,29,53),(0x1968d104,31,34),(0x623178cd,32,36),(0x2f526fc,32,46),(0x6d4a1,32,53),(0x243f4931,33,48),(0x1fdefe5b,34,45),(0x48573f48,34,48),(0xb734da8,34,51),(0x156dffb,34,55),(0x4664bca,35,39),(0x7647d15c,35,46),(0x10063e70,35,49),(0x63905c1,36,47),(0x86f09f82,36,49),(0xc2296145,36,50),(0x14cc56c2,36,56),(0x8e38a2,38,53),(0xe87cf0,39,45),(0xd235a7,39,47),(0x587cf4,39,50),(0x40790,39,57),(0x4b66822,43,45),(0x2b8fc81,44,51),(0x1b714373,45,47),(0x905609a8,45,49),(0x4aff7d5,46,47),(0xc003c91,46,48),(0x3afb15a9,46,50),(0x32bb1da8,46,54),(0x37b17576,46,56),(0x3baaf789,46,57),(0x4600ffe,47,51),(0x1ebbadcd,47,56),(0x37a6e05,48,49),(0x4b9f8071,48,50),(0x169d46e,48,54),(0x44845165,48,56),(0x1478a4fd,49,53),(0x3690ae56,50,53),(0x165ced6c,51,56),(0x3653450a,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(75286,![2,-3,-40,34,-15,8,6,35,0,-9,24,-21,-33]),(0xce59136,![2,0,-4,0,1,0,-1,2,-1,0,0,0,4]),(0x28927,![23,1,-38,-2,7,5,-10,19,-14,-3,-3,-5,40]),(0x12bd55e8,![1,2,0,-4,-2,-2,1,1,2,-2,2,1,-1]),(0x1ad793,![4,5,-5,-11,11,-1,2,1,-10,7,-21,-1,40]),(0x47608,![1,12,-18,-4,-2,-28,0,40,7,2,8,-1,-1]),(0xd08a7,![19,3,-15,-40,18,-15,22,-20,6,7,-13,20,-28]),(0x127336,![5,-18,28,8,1,13,-12,-38,10,-5,13,7,-40]),(0x627a2,![7,-30,-28,-40,-3,0,27,10,-12,8,24,-5,-29]),(0x6558e,![11,1,-23,-28,16,-31,-6,39,-10,17,-1,2,40]),(0x3401c,![30,-2,-13,-1,-16,-23,8,22,6,-19,40,-6,-37])]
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
theorem conclusion : AffineWireTree.Solves t17345 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17345

namespace W113Vega13.C00.N17350
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17350
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17350.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x313214e00f8fb4a0a6978a,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13902012b020b04]⟩,⟨2,0x5c1bac2b5a8033fb7a9e40,0x1000100111200,[.raw 2 0x1fdf57f 19 0x1390205360534052e041f040e020d0a0b0f0f]⟩,⟨2,0x2c9f2ef713851228751a4e,0x1001102111000,[.raw 2 0x1f5f57f 8 0x134020c04012d02]⟩,⟨2,0x407b7d03b77090bbe1e0ba,0x1102111000,[.raw 2 0x3f5f57f 8 0x13402012d020c04]⟩,⟨2,0x27e4fd2db2dd7888809948,0x1000100211100,[.raw 2 0x1fdfd5f 32 0x139027d327d3001c82e7d2d4b2b0229082805270196231e1d14161e1002c519]⟩,⟨2,0x1e64adc53fc2ca5cb4314a,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201310130012e020c08]⟩,⟨2,0x395eb79a8ac058f3dca2a6,0x120101010001,[.raw 2 0x37dddfd 31 0x12f020f3814372d36503128300a2e052d192b02271423061908100a015a1b]⟩,⟨2,0x117ea0ace1a20f8d1d2b8e,0x1020110101100,[.raw 2 0x1fd775f 10 0x1350131013006013202]⟩,⟨2,0x36e239e02702427459550c,0x1000110121100,[.raw 2 0x1fd775f 21 0xf390a370536052d052b041f021904181411013202]⟩,⟨2,0x36a2c8488ff833becee244,0x1020110100100,[.raw 2 0x1fd77df 10 0x1350201320131013006]⟩,⟨2,0xf601e6c88c15e3d58e5fe,0x121001010011,[.raw 2 0x377ddf5 10 0x1320201350131013006]⟩,⟨2,0x21cf8a5f4ec0df479449da,0x121001011011,[.raw 2 0x377dd75 10 0x1320131013006013502]⟩,⟨2,0x19334cbd69d062c3e0e2fc,0x111011000211,[.raw 2 0x3575ff5 19 0x5360534052e041f040e020d0a0b0f0f013902]⟩,⟨2,0x5b4e24efe3bd80b64bee0,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020134020c04]⟩,⟨2,0x312c1816630e5d8adacd3a,0x1001010101112,[.raw 2 0x1f77757 12 0x1310130012e020c08012f02]⟩,⟨2,0x1d73abd510e8cf2c9f9a4e,0x1110010200111,[.raw 2 0x15f7fd5 10 0x12d0222020c06013402]⟩,⟨2,0x805a06b90d247193ef416,0x120101110000,[.raw 2 0x37dd5ff 10 0x1350132013006013102]⟩,⟨2,0x5f13027be72bb8cf41080,0x111011200011,[.raw 2 0x3575ff5 32 0x7d327d3001c82e7d2d4b2b0229082805270196231e1d14161e1002c519013902]⟩,⟨2,0x83a7b399609a042cd1b04,0x100101211001,[.raw 2 0x37ddd7d 16 0x130020004013701360133012e012b0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17350.length) := [(0x1d05e41ce5de54df1633b8,13,18),(0x57f26f9b33037449e2b064,13,43),(0x800f9507e5b3e4f2bd36d0,14,14),(0x1041824ea257111213bba6,14,55),(0x4aabd707521d578b5a61a4,15,55),(0x1af09961c953415ee61278,16,31),(0x3bef64f6fdbc155f3d7c72,16,53),(0x19620e6bc99fa5e3c5e102,17,43),(0x7a90b0cbc963a2d3dc3a4,17,57),(0x1982b1c43ef688cf5c352c,18,25),(0x21a880cb2feb4113d4ac15c,18,35),(0x9f92a447aac21ecc752832,18,45),(0x1093cff68d589d0df4c09a,18,48),(0x88a96624cfaffdb1ce7368,18,54),(0x3fc6bc6a9d6856066684ee,18,55),(0x5e15b73682c4f2c544b126,18,56),(0x12c21405fb581798b1f5354,20,46),(0x7256a42b27b55732b13de4,20,47),(0x1145e7942c795eda95637e4,21,46),(0x19e5b1db8e9fa7a74429f6,21,49),(0x14dee331b7ff9bd6cf04ae,21,55),(0x28be927d30ac4af7f6ab84,22,24),(0x59ca53d30921ad31342458,22,49),(0x2adefd8025699510cb524e,22,55),(0x2e0f1c9d564724be203330,23,48),(0x24a63c0cba817514d3bc3c,24,43),(0x2d0b85589c5543a010991aa,24,48),(0x5cbe6f21de272acfaceb16,25,43),(0x35def81711d02fe8495e30,25,49),(0x1f319c381da8ad2b07e892,25,55),(0x187036f94edd53d30491a4,26,43),(0x12d23093f06c209d8f83ec,26,46),(0x9f2da596b4f22cb1c0a3f8,26,55),(0x13891db926adae07c15fece,26,57),(0xb975c9e5ebaa6d64e31678,27,46),(0x7bd02195b7eb1dd0939380,27,48),(0x5e8fa3ed0cb1a02f6f6bac,29,29),(0x1b171c6aff31907b9f28ac,29,31),(0x13814625fa5175613b17b2,29,43),(0x2f311f0f8a3058dfd4174c,29,46),(0xbf4453e2d15bffa3a86a,29,47),(0x145a84b1dedbe71fbcc78c6,29,48),(0xabdc04f8dd73575a73568,29,52),(0xf6319a8ef027867cb921e,29,54),(0x1e57265fb7716688803da2,30,49),(0x319a9298569a0963538abc,31,31),(0x2da1aea4e7f3049ff4c60c,31,54),(0x260bad671392e3e47187d90,32,36),(0x2f253f0cca75657c84f7c6,32,49),(0x2093aef6162670983c336a,33,46),(0x5ceb18273d63ba5d49c380,33,48),(0x6b8afac9d134c99a8ee43a,33,55),(0x211ac1c33b0425af1a07fa,35,39),(0x2c635999f0c5e994d6977fa,35,55),(0x21c74f5af1c8e655c8b3d1,38,43),(0x11a1fc11e38a63be57aa1a,38,46),(0x146b35e055680c60605b10,38,57),(0x59f5a8ae20f4218c53ed,39,39),(0x8140dda0f159eb12c2ea5,39,45),(0x67bba8339b3f3ac74e059,39,46),(0x25e34ba00382867f18afa4,39,48),(0x1e4e4b042ba31aa68cb2f1,39,49),(0x102be2e0c13f99d9e48cde,39,51),(0x71285ab470e9870849e5c,39,53),(0x1289df194ddc8a8438b144,39,54),(0x1fc7f502e30d501d444959,39,57),(0x26ed3cd12e419380c85819,40,48),(0x1b39be5a2ccf7c76ab6499,40,49),(0x8a972e13b421be5267372,40,54),(0x167f5feb9c75fbee15c575,42,48),(0x90160d36a5f2884c4fd079,45,55),(0x4fc57308f0d78e4ed21a1e,52,52),(0xb137ec4e9600b2abe78c9a,53,53)]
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
theorem conclusion : AffineWireTree.Solves t17350 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17350

namespace W113Vega13.C00.N17352
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17352
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17352.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x874c916ebcb9a86c8f2a,0x1001102111000,[.raw 2 0x1f5f57f 8 0x134020c04012d02]⟩,⟨2,0x484d6ade8dc1c729db3a,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x7aa7e323b3880dcffea4,0x110201000110,[.raw 2 0x35fdfd7 27 0x13a02053814370a341431142f0f2e0a2b0a220418021704121e17]⟩,⟨2,0xdd3ef7d8c0d335ec7e60,0x120101000110,[.raw 2 0x37ddfd7 29 0x13a022d37143614343231282f052e142b3223021a0217041602123219]⟩,⟨2,0x34ff54979e6dbc0af4ae,0x120101011001,[.raw 2 0x37ddd7d 31 0x12f0203040f3a1438233732360a311e2e322b01270a230610060e140c4b19]⟩,⟨2,0x1c78fac5f3b9d9fb7706,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x5c9e15ce02f293c5bbea,0x120101010001,[.raw 2 0x37dddfd 29 0x12f02053a05380a3719361931052e0a2b01270a230619061032033219]⟩,⟨2,0xcdb53a04c4f1e3fe26a2,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0xfe585d44574d2eed876,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020134020c04]⟩,⟨2,0x2423f9539dbe3a16e8b0,0x110201010001,[.raw 2 0x35fddfd 16 0x12f02013a013701340131012e020c0c]⟩,⟨2,0x46d5c6e804efe6bb94ac,0x1102111000,[.raw 2 0x3f5f57f 8 0x13402012d020c04]⟩,⟨2,0x116db1d241d652668f74,0x1001210101110,[.raw 2 0x1f77757 16 0x13a013701340131012e020c0c012f02]⟩,⟨2,0x255897bb3c1a6b8efb3a,0x1021010111001,[.raw 2 0x1f7757d 29 0x2d37143614343231282f052e142b3223021a0217041602123219013a02]⟩,⟨2,0x1ee5e771921e8d65b74c,0x1020110100100,[.raw 2 0x1fd77df 8 0x135020132020304]⟩,⟨2,0x27c9cf31876d9a895b6c,0x1020110101100,[.raw 2 0x1fd775f 8 0x135020304013202]⟩,⟨2,0x100da7868dba9733b882,0x1020100111100,[.raw 2 0x1fdf55f 17 0x13801360135012f020c0403020d013902]⟩,⟨2,0x12bbff5aca430a9dca68,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0x5fd4243419f77d5929e,0x100101211000,[.raw 2 0x37ddd7f 30 0x130022d38373637352d2f232e0a2d032a0429041d1e1a5416240e02c019]⟩,⟨2,0x9a3d0883432f0633d892,0x1011010200111,[.raw 2 0x1d77fd5 30 0x2d38373637352d2f232e0a2d032a0429041d1e1a5416240e02c019013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17352.length) := [(0xd2375863144501f2d9b8,11,26),(0xd56f69045b7776566818,12,18),(0x264a89dc61220ff8a918,13,14),(0x2f257fafb4fc03a5942c,13,29),(0x110e51ee67abedde0d464,13,46),(0x4232eee3754cc358261c,14,14),(0x8c2a44f1dd5c8a9b9a1c,14,29),(0x14c66e2c46af9ea836ea4,14,49),(0x2dbcb754db7f335da506e,14,55),(0xdac35d887c59c31a0fd6,14,56),(0x5309408d755bbaa68e42,15,49),(0xe9b08a8e9e4cb113353a,16,49),(0x2efd7e359e36827634924,17,55),(0x62d26033afe16fca8a88,18,18),(0x728444c1c77962b5c838,18,25),(0x1237f4b78994ab530289c,18,35),(0xa55201c23d1d76251278,18,43),(0x8368abdb16b406ff98e6,18,48),(0x34130766f30789b96fcbe,18,54),(0x3f9c644d91cfa35cc9506,20,48),(0xf3a1ddf75905097b0250,20,54),(0x75566895ceb3c58e3778,22,46),(0x2b381709b89adc4453da2,22,49),(0x54bb1241c02d37d1ff00,22,53),(0x798994ae49249e0f2d3a,23,48),(0x193fb7655854c7afe32da,23,55),(0xbc64d09e75d32311d6d4,24,34),(0xee9c3f8f02d165eddbac,24,35),(0xaa5ddfac8d8f51ab00b0,24,43),(0x1aa21827429701f53583c,24,47),(0x5ab3eb1498e134bf2e82,24,50),(0x256c9f5e9c2102a964f2,24,57),(0x2ef24bb94bb0b64465a8,26,26),(0xb0a78b29a21fed736e48,26,50),(0x20d2cc663b8e0cd299e34,26,55),(0xbda32adf4ffe953a71f0,26,56),(0x23ce134c0e43906aa7830,29,45),(0xe2079d5b18bb1b99a562,29,47),(0x3e7b533143a841ceaf98,29,54),(0x27d2e71aaa438f5e49548,31,47),(0x7c4ab53d996ccd0f946a,31,54),(0x1b6435fca5ccd09c8f0b6,31,55),(0x13da6c3b9d77981749fc,31,58),(0xe813ba3a8c9af52c7d7a,32,49),(0x16a17e86d0a2749a6db70,32,55),(0xd3b7626b09fa1ed6da1e,32,58),(0xc00512cae636445a1a5a,33,55),(0x10c909f3febe10aec974,33,58),(0x531c07d37cc855a611554,34,53),(0x5074e2e9982e70a54bc3a,36,54),(0x2a930d51dc841be7742f,38,46),(0x550b749995df21e7647,38,55),(0x1a6751cc091bd5ed9fb9,38,58),(0x9dab6a0babddb07e0c2,39,43),(0x1291d92f820457bba450,39,46),(0x50ebfd501e9fd306b33,39,53),(0x184500a07c546a02e661,39,58),(0x12be48fa83037911d61f,40,43),(0x13a55a5aad0175d6d58f,40,47),(0x1288f0ed2dd1110fec2,40,48),(0x1f235b1ab38827ba6f88,40,52),(0x3531ca9864a3b2de866,40,53),(0x2cca3fc96674378f53b6,40,55),(0x2026d297e4646d726e08,42,49),(0x2761748622703e5fc91,42,55),(0x3f1f4a7d5cd3f337b7f21,43,43),(0x159146939e6fc864af477,43,57),(0x4b62eb44f094b195f2db9,45,46),(0x2bd64acac4e9d059af01,45,58),(0x42344ffa1408c2ce1b7ab,46,54),(0x1e749b6cd9a41b1d31082,47,47),(0x91bcc561f2d02142473a,49,54),(0x2006ce0b902b708f6dbcb,53,53)]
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
theorem conclusion : AffineWireTree.Solves t17352 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17352

namespace W113Vega13.C00.N17353
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17353
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17353.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2ec23,0x110101010002,[.raw 2 0x35dddff 10 0x12f02013a0133012e06]⟩,⟨2,6667,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x2615b,0x1001102111000,[.raw 2 0x1f5f57f 8 0x134020c04012d02]⟩,⟨2,23760,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,78578,0x120101010001,[.raw 2 0x37dddfd 27 0x12f020a380f3714361931052e0f2b01271423021e14030a012d17]⟩,⟨2,54660,0x1102111000,[.raw 2 0x3f5f57f 8 0x13402012d020c04]⟩,⟨2,0x199cd,0x1001010111002,[.raw 2 0x1f7757f 10 0x13a020133012f012e06]⟩,⟨2,40999,0x121011000011,[.raw 2 0x3775ff5 19 0x13902013a0138013601350133012f0203020f]⟩,⟨2,0x24aac,0x1020110101100,[.raw 2 0x1fd775f 8 0x135020304013202]⟩,⟨2,66596,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,56659,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013402]⟩,⟨2,24052,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020134020c04]⟩,⟨2,39557,0x1110010200111,[.raw 2 0x15f7fd5 10 0x12d0222020c06013402]⟩,⟨2,5856,0x1001010101112,[.raw 2 0x1f77757 10 0x13a0133012e06012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17353.length) := [(1478,0,0),(2974,0,1),(3261,0,2),(2780,0,3),(3463,0,4),(2724,0,5),(3460,0,6),(2951,0,7),(2827,0,8),(4190,0,9),(3423,0,10),(3805,0,11),(2437,0,12),(0x878a6,0,55),(1074,1,1),(3266,1,2),(2928,1,3),(3103,1,4),(3746,1,5),(3192,1,6),(3324,1,7),(2215,1,8),(3344,1,9),(3308,1,10),(3669,1,11),(3637,1,12),(9389,1,18),(54675,1,46),(2044,2,2),(2985,2,3),(3533,2,4),(3180,2,5),(2651,2,6),(3324,2,7),(3827,2,8),(1979,2,9),(2546,2,10),(3010,2,11),(3841,2,12),(1001,3,3),(3212,3,4),(2360,3,5),(3959,3,6),(3025,3,7),(3222,3,8),(4616,3,9),(3821,3,10),(3933,3,11),(1672,3,12),(0x96a77,3,34),(0x149490,3,43),(0x76efb,3,46),(0x6bca2,3,48),(0x872bd,3,55),(0x1147d2,3,56),(1736,4,4),(2944,4,5),(3341,4,6),(3175,4,7),(2675,4,8),(3240,4,9),(2932,4,10),(3726,4,11),(3139,4,12),(1578,5,5),(3416,5,6),(3068,5,7),(4252,5,8),(2884,5,9),(2803,5,10),(2673,5,11),(3481,5,12),(1642,6,6),(3029,6,7),(2093,6,8),(3816,6,9),(3031,6,10),(3469,6,11),(3589,6,12),(1509,7,7),(3625,7,8),(3221,7,9),(3282,7,10),(3106,7,11),(2981,7,12),(1760,8,8),(1771,8,9),(3516,8,10),(2572,8,11),(3909,8,12),(2037,9,9),(3447,9,10),(3531,9,11),(2625,9,12),(2040,10,10),(2740,10,11),(1928,10,12),(1707,11,11),(3128,11,12),(2380,12,12),(0x214fe,12,43),(0x18cc80,12,49),(0x4a6de,12,55),(0x5c4d4,13,46),(0x1db57,16,46),(20021,16,52),(0x49a54,18,35),(80190,18,43),(0x3b035,18,54),(0x217ed,18,55),(0x788c9,18,56),(0x46f3d,22,55),(0x2fcd6,24,34),(0x166bba,24,35),(0x44905,24,36),(0x259c4,24,43),(0x1d613,24,46),(0x1bfda,24,47),(43448,24,48),(75658,24,51),(0x63f3c,28,48),(21667,29,31),(0x4bb61,29,45),(0x2a165,29,47),(45717,29,48),(83410,29,54),(0x1a27aa,34,48),(0x15c536,35,46),(0x2ee4c1,35,49),(0x110a1c,35,55),(0x130cd7,36,36),(0xd4bc6,36,45),(0x15fd49,36,54),(0x9b9bc,36,55),(0xd9729,36,56),(1167,39,46),(1582,39,53),(72,39,54),(13590,39,56),(0x6b213,43,46),(0x3421b,43,49),(0x5df27,43,55),(0x24a07,43,58),(0x7a7e4,45,46),(0x105f8a,45,51),(0x1ecc6,46,49),(0x19288f,46,54),(0x2b98b,46,55),(0xffe02,46,57),(3063,47,51),(0x1294d1,47,57),(0x99af1,48,52),(0x32c0c,48,54),(0x770bb,48,56),(0x29ae8,48,58),(0x11b4ec,51,54),(0x967f7,51,55),(0xbbd3e,51,57),(53400,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(949,![14,15,34,-6,40,-31,-2,-3,-4,-2,-32,30,1]),(1742,![2,-6,11,6,3,-16,-19,8,20,-8,24,-3,-40]),(475,![24,5,-7,40,8,2,-10,17,-9,-29,-8,-19,10]),(18,![20,5,-29,26,6,-15,17,-5,-33,40,11,15,-26]),(309,![15,36,-16,-12,-17,-23,40,1,29,-13,-12,-16,-11]),(593,![9,-26,-21,31,-24,40,-1,5,-40,-8,10,-7,30]),(474,![24,35,-15,40,14,-11,-7,-13,-2,7,-13,-6,2]),(412,![35,-9,11,6,-1,-13,-11,23,-8,-33,1,40,-14]),(883,![25,-18,-40,-29,21,-16,32,-1,-34,40,-6,17,-11])]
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
theorem conclusion : AffineWireTree.Solves t17353 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17353

namespace W113Vega13.C00.N17354
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17354
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17354.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x52425,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201310130012e020c08]⟩,⟨2,56658,0x1001102111000,[.raw 2 0x1f5f57f 8 0x134020c04012d02]⟩,⟨2,0x1a89f,0x120101010001,[.raw 2 0x37dddfd 18 0x12f0201370136013301310130012e012b0e]⟩,⟨2,0x1cebd,0x1102111000,[.raw 2 0x3f5f57f 8 0x13402012d020c04]⟩,⟨2,19546,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201310130012c06]⟩,⟨2,0x29995,0x1020110101100,[.raw 2 0x1fd775f 10 0x1350131013006013202]⟩,⟨2,28003,0x100102111100,[.raw 2 0x37df55f 10 0x1310130012c06012b02]⟩,⟨2,0x23ba2,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020134020c04]⟩,⟨2,7282,0x1001010101112,[.raw 2 0x1f77757 12 0x1310130012e020c08012f02]⟩,⟨2,7689,0x21010110001,[.raw 2 0x3f775fd 18 0x137013601310130012f012e012b0e013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17354.length) := [(810,0,0),(2096,0,1),(2079,0,2),(1711,0,3),(1922,0,4),(2300,0,5),(2120,0,6),(1724,0,7),(2226,0,8),(2504,0,9),(2074,0,10),(1768,0,11),(2113,0,12),(0x95108,0,55),(560,1,1),(1966,1,2),(1752,1,3),(1553,1,4),(2157,1,5),(1952,1,6),(2707,1,7),(2138,1,8),(1512,1,9),(2396,1,10),(2516,1,11),(2388,1,12),(82760,1,18),(63532,1,24),(0x9b7e7,1,36),(0x3db415,1,46),(0x41004b,1,47),(330,2,2),(2218,2,3),(1226,2,4),(1904,2,5),(2267,2,6),(2135,2,7),(3028,2,8),(2120,2,9),(3188,2,10),(876,2,11),(1492,2,12),(623,3,3),(2198,3,4),(1746,3,5),(2213,3,6),(2305,3,7),(2456,3,8),(2090,3,9),(1998,3,10),(2354,3,11),(2046,3,12),(0x26a2b8,3,46),(0x762a2,3,49),(547,4,4),(2632,4,5),(1990,4,6),(1955,4,7),(2468,4,8),(2080,4,9),(2843,4,10),(1365,4,11),(2096,4,12),(541,5,5),(2302,5,6),(2659,5,7),(2528,5,8),(1816,5,9),(2063,5,10),(2289,5,11),(1536,5,12),(0x57b02,5,48),(927,6,6),(1952,6,7),(1778,6,8),(1970,6,9),(2046,6,10),(2266,6,11),(2171,6,12),(551,7,7),(1845,7,8),(2827,7,9),(1961,7,10),(1403,7,11),(2053,7,12),(516,8,8),(1844,8,9),(1267,8,10),(2895,8,11),(2658,8,12),(691,9,9),(2077,9,10),(2711,9,11),(2218,9,12),(500,10,10),(2882,10,11),(2510,10,12),(229,11,11),(1500,11,12),(693,12,12),(0x1bffc,13,46),(0x766d9,13,51),(0x369f9,16,24),(0x4e9ab,16,51),(0x71c38,18,35),(76933,18,45),(0x2f6f6,18,54),(0x47e34,19,48),(0x68d71,20,48),(0x3dd9c,20,51),(0xe41d5,24,35),(74836,24,45),(0x6ea7a,24,47),(0x4937a,24,50),(92849,24,54),(35332,25,48),(54361,26,48),(0x34402,28,48),(21320,28,51),(26098,29,29),(58270,29,33),(0x2d2e8,29,36),(0x22d52,29,47),(998,29,51),(0x52e78,31,36),(0x3a1ff,31,51),(0x2e81b,32,48),(0x53860,33,48),(0x2c2ca,33,51),(0x132975,34,48),(0x1c3743,34,51),(0xb8f97,35,46),(0x2ea4ba,35,49),(0x1b8762,35,55),(0x29fed5,36,36),(0x16e75d,36,45),(0x7e380,36,48),(0x341648,36,54),(0xa3e7b,36,55),(0x36f52f,36,56),(0x129b57,43,46),(0x45c47,43,49),(0x592f2,43,51),(0x56a94,43,55),(0x238909,45,46),(0x116680,45,51),(0x1054f2,45,56),(0x85744,46,49),(0x2d5f4,46,50),(0x33393f,46,54),(0x1e3beb,46,55),(0x75aff,47,55),(4480,47,56),(0x40733,48,52),(0x82ba7,49,55),(0x7a109,49,56),(0x186732,50,56),(9906,51,53),(0x162210,51,54),(0x43143,52,55),(38270,53,55),(0x16e13f,54,56),(72858,55,56),(0x4dea5,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(80314,![1,2,2,0,4,-3,1,2,-1,-1,-3,2,0]),(689,![12,20,19,-5,40,-34,15,18,-6,-6,-33,20,-1]),(7291,![1,-1,2,1,0,2,-1,-3,-4,1,0,4,3]),(42042,![1,2,-4,1,-2,2,3,2,-2,-1,-2,-1,4]),(872,![24,2,-14,40,-11,11,-6,3,-17,-16,6,-6,6]),(482,![20,25,11,12,34,-34,-11,-1,-2,-6,4,14,-40]),(336,![2,-7,40,0,14,14,-11,-1,-35,-8,-28,39,24]),(682,![12,-34,-7,-14,-7,-19,0,40,10,-31,14,25,1])]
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
theorem conclusion : AffineWireTree.Solves t17354 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17354

namespace W113Vega13.C00.N17360
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17360
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17360.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xefbd6198f163673f7964,0x120101011001,[.raw 2 0x37ddd7d 18 0x12f020304013c01360130012e012b020c0c]⟩,⟨2,0x121692e9bd1dae556540c,0x100102111100,[.raw 2 0x37df55f 8 0x130020204012b02]⟩,⟨2,0xe77b33eb1e8fa7fcc300,0x1021011000011,[.raw 2 0x1f75ff5 19 0x12b02013c01360130012f022202030202020f]⟩,⟨2,0x4d9463e5df881d95d1de0,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020130020204]⟩,⟨2,0xc8dd0b0d0d4d5b9a4db82,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x160b118e47e4b59cbc938,0x1102111000,[.raw 2 0x3f5f57f 8 0x13402012d020c04]⟩,⟨2,0x14afbbc333789520771c8,0x110201010001,[.raw 2 0x35fddfd 12 0x12f02013c0134012e020c08]⟩,⟨2,0x4f8b5daeb3759592b9ab8,0x1001102111000,[.raw 2 0x1f5f57f 8 0x134020c04012d02]⟩,⟨2,0x90a7a1696ac350cfd3da,0x121001010011,[.raw 2 0x377ddf5 8 0x132020135020304]⟩,⟨2,0x11bc693ca7e732432dec4,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013402]⟩,⟨2,0x242461ddf2cc8adf7af7e,0x1110110001120,[.raw 2 0x15d7f5f 16 0x13c02013b01360130012e012b02240c]⟩,⟨2,0x1b3dd6d180dd0aeba2842,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020134020c04]⟩,⟨2,0x17e1977a2c7367e29ab10,0x1020110101100,[.raw 2 0x1fd775f 8 0x135020304013202]⟩,⟨2,0x6e179f753c6ac1ca4952,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x9187216eba9126a849f4,0x1120110001110,[.raw 2 0x17d7f57 29 0x13c02053b0a37283623344b2f0a2e1e2b5a23021906170a1602125f19]⟩,⟨2,0x9078efce9d1130814090,0x1101210001,[.raw 2 0x3f5ddfd 14 0x134012f012e020c08013c022304]⟩,⟨2,0x12d904750553a045b5a8,0x120110000111,[.raw 2 0x37d7fd5 18 0x13c012f012e0601360130012b020c02030a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17360.length) := [(0xb258763373f59f08162c,3,40),(0x180c667706acbc49da7522,13,46),(0x4360a2892f1597ff3056,13,57),(0x2038c51512f606bfe6cd8,14,49),(0x444b99f76c71f1b6f2a1a,14,58),(0xd4a541d859c4fc4dc3cba,14,59),(0x47b3da152d142273c77e2,14,60),(0x30d6e8c418bf0c41c068c,15,46),(0xaf1d8508d14113c4e2d0c,16,49),(0x331dc9b7ff92bda90890,16,55),(0x1a6225d0bd8f8aa591ede,17,54),(0x7f144e27df40d4c5a90ec,17,59),(0xb70326c462b7b038ae5e4,18,35),(0xf6d5b25313a24b5b3440c,18,48),(0x143515bf2d314226929728,18,54),(0x28ad5b013fe4ce4286224,19,59),(0x1c5149bd1c0ac792df210a,20,48),(0x67fe03e58686bf50b6492,21,46),(0x67d231dd3dc8cbc237590,22,49),(0xa6b16d79463d46e24c3f6,23,47),(0x219a059fc351ce94074b2,23,48),(0x1de92a5b8c74c1cf668cc,23,59),(0x6ec1b0fb490b07ea20f08,23,60),(0x4cd92649b17fa6533a054,24,25),(0xc7c51ac6dc1db4ebf73c,24,26),(0x5e577c5b14a7df51f9cc,24,34),(0xb9a5356f49d672822fe68,24,45),(0x95773a78298fc9017cb08,24,54),(0x4e96274847ebb0d931724,24,57),(0x3e4cd53ecbc0bb7c496d4,24,58),(0x46ed2770dfbf6f8bbccbc,24,59),(0x2ab0b82dbe680cc5abfe0,25,36),(0x12f5429faf77d731ee93e,25,46),(0x7abc4c3c5c24c8236a226,25,59),(0x374709d5c5751b80e2782,26,46),(0xda50658c73b81061fb36e,26,59),(0xa29b346c56cd298499524,27,47),(0x8196711a1d1cc44f4f74,27,57),(0xb3144f201c84042c55098,28,48),(0x5e9d53f3ef70ec4dccf46,29,45),(0x87e7958ee71a41a6d039a,29,47),(0xcae95fca58868a283887c,29,57),(0x86ab87b9fd15f421bf436,30,46),(0xdc6be89c289b65494c0,31,33),(0x4cd6436f1dd6b08b813ac,31,45),(0x57a570f971c6dc747026a,31,47),(0x10c03654b6e5545c5200a,31,49),(0xcf9e23f2fca4de92124e8,31,54),(0x60d0ac5eece235a6e09b0,31,60),(0xaa255373e558e62a6c058,32,46),(0x96edb813f1ccb5503a4c0,33,46),(0x81ac63c2fd838c7a966e0,33,47),(0x1f5674cca4f3c8d3f5fd5c,33,48),(0xf995312d3dadaa7621c6,33,59),(0xd912620348517a3060c30,33,60),(0x1890fd51379a5977cd204,34,39),(0x1659d364f39604fa8bae4,36,38),(0x17706dff635e2091e7afe,36,41),(0x11972f47d66577415a447,38,57),(0xb712a90d18ddc25b0ddb,38,60),(0xa43be557b05e678ca104,39,43),(0xda10fe4e7e97032d9d98,39,54),(0xccffd2c43d1fed96b5a3,40,43),(0x6afe9a4a30d33369af5d,40,49),(0x9375432820c39bcbc792,41,48),(0x18dbf5d52613fef50b6204,43,43),(0xd90fabca27e80791a9800,45,46),(0x181f34a108aa1058a77709,45,55),(0x273eb0165a1ccffe1ba1ea,46,54),(0xa1cce26f48ec22ed568e6,47,58),(0x1babd997454d65d668d06,53,54),(0x73e67001365e1dbe50118,54,55),(0xe79bcf26751b188e5f0f9,57,57),(0xa0dbe6c5a68558ab4bf33,58,58),(0x8bedae52e6dc2a8f3aa5,59,59)]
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
theorem conclusion : AffineWireTree.Solves t17360 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17360

namespace W113Vega13.C00.N17361
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17361
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17361.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xd4eaf27ded46b0b2,0x120101010001,[.raw 2 0x37dddfd 23 0x12f02053b05380a36052e0f2b0a230418061014031413]⟩,⟨2,0x8ec48e3d241846f8,0x1021011000011,[.raw 2 0x1f75ff5 12 0x12b0201360224020b020308]⟩,⟨2,0x10e7a1e1c9fac239e,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020130020204]⟩,⟨2,0x2106ddc95d1d4ba3a,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x1859a069e618a068,0x2101001011011,[.raw 2 0x377dd75 6 0x13b02013502]⟩,⟨2,0x2134ffcd9b65abf2,0x1101001021011,[.raw 2 0x177df75 10 0x13b0201360224020706]⟩,⟨2,0xc1d793f7d71f30e0,0x1001012111001,[.raw 2 0x1f7757d 12 0x13c020c0207020308013902]⟩,⟨2,0x101d41dd89f4dbdbc,0x1001102111000,[.raw 2 0x1f5f57f 8 0x134020c04012d02]⟩,⟨2,0x33cf944dee48924e,0x121001010011,[.raw 2 0x377ddf5 8 0x132020135020304]⟩,⟨2,0x713d1c480495938e,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013402]⟩,⟨2,0x59f8b5a25b5dcc44,0x1020110101100,[.raw 2 0x1fd775f 8 0x135020304013202]⟩,⟨2,0x2ab711cfe01989cc,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020134020c04]⟩,⟨2,0x6cca920dd1fbfc0c,0x1110110001112,[.raw 2 0x15d7f57 10 0x1310224020b06013c02]⟩,⟨2,0x3530f3e1ef947f90,0x1010110201110,[.raw 2 0x1dd7f57 25 0x538053605350531142404190214041014031413013c020b04]⟩,⟨2,0x2736d887c71d3232,0x1110110201110,[.raw 2 0x15d7f57 22 0x12a0129012802271421141a3c100a0f01af11013c02]⟩,⟨2,0x49464774272934c,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17361.length) := [(0x13e48cfd18dbfddce,1,24),(0x46607cb662098c38,11,25),(0x6311216e2fdb2dd48,11,26),(0x6a5699e878cb6d97a,11,45),(0x70db6b5cad0045d64,11,54),(0x2bd719d9c1e82e306,11,57),(0x1d85820fb17b5012b4,12,59),(0xd6d140794665a38,13,24),(0x634915219b62a14b0,13,46),(0x19c9e575ed894cdf0,14,34),(0xfde869d751ac9e54,14,58),(0x6efa1b285995dd478,15,36),(0x131fb88191b0ed400,15,46),(0x105db900e26ad2ea,15,49),(0x8247b2a595da0ee6,15,59),(0x1830384949480ae8,16,40),(0x2427369cc7dc4215e,16,48),(0x2347462cc96271788,16,49),(0xfa09bee1b3b910d8,18,34),(0x32f8e6705bb05da64,18,54),(0x1b0717198dc4ac8e2,18,58),(0x4aa5378552fb99fc,19,48),(0x173bd651075c352cc,22,48),(0x564c4706371f4012,24,25),(0xc618de12d919f740,24,34),(0xca356eb422b2edd8,24,36),(0x1c40420be35ba297,24,43),(0x19b61ee033a3c8ff5,24,45),(0x29342aceebe3a0377,24,47),(0x1ab0eb99695fe9af2,24,54),(0x13b71e941b4671e10,24,57),(0x1490961a2e5fc5a7a,24,58),(0x26bc706b96f6c46cf,24,59),(0x28fd6be249542a7bc,25,46),(0x140b518d75623255c,25,59),(0x18c33ffc50d4bb750,26,59),(0x4050101f7c04a06f0,28,48),(0x5a40f2d794c8aa60,29,48),(0x74487def3bf5edca,29,54),(0x1c8b5f915a48e07c8,29,57),(0x29a550cc618b20c,29,60),(0xdbda86c6d1cde8dc,30,48),(0x4e3e81c28119453d8,31,34),(0x1ddaf8520eabcea16,31,49),(0x22068523805ec6b06,31,54),(0x278c842deaccf5948,31,58),(0x144e183b95925fb80,32,46),(0x21eda0b34f68ec516,33,48),(0x1faee888014c6cac,34,39),(0x2dbb8521ebe47741a,34,43),(0x242c9c9ce0ac36436,36,47),(0x445ce4a0059de7b26,36,60),(0x42818439072f06b,39,54),(0x5251094ad5677c63,40,43),(0x3b0025794929c9cc4,43,43),(0x8ce0e5d56c145bf5,43,58),(0x613c514f751a3601,44,59),(0x2530af9486bb86ce1,45,46),(0xefb7f56c20cfe5f89,45,49),(0x19c51a45942b4a562,45,59),(0x286034d9cb7bd7dd8,46,48),(0x7bede4861bda7c8f6,46,54),(0xbb8c3ed81f52b835,46,56),(0x74e14feeab808a8e3,46,57),(0xb0d6f07d18fbf7580,47,47),(0xb55f518df872f8a6b,47,56),(0x6103c90ef50e4be66,47,57),(0xe0eb7a24d9268a30c,47,58),(0x40a0d09453ce9847d,49,53),(0x163b018a465f8fdea,54,57),(0x540600d3e2f9c88bf,56,56),(0xb8339cdcce87c222f,57,57),(0x7c219e76886f02715,57,58),(0x493e09bf6dccebc41,58,59),(0x1d25907baa562808d,59,59),(0xdd019b9644612bc3,59,60)]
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
theorem conclusion : AffineWireTree.Solves t17361 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17361

namespace W113Vega13.C00.N17363
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17363
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17363.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x1fd4c71772a72ab94c,0x1021011000011,[.raw 2 0x1f75ff5 12 0x12b0201360224020b020308]⟩,⟨2,0xf41d763355fc22eb14,0x110201000011,[.raw 2 0x35fdff5 22 0x13c02012a01290128012701261421141a461801af11]⟩,⟨2,0x9b8f6ac981ca2aaff8,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x76383e100263cbb35e,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020130020204]⟩,⟨2,0x475e7d8e0cf27774c,0x1102111000,[.raw 2 0x3f5f57f 8 0x13402012d020c04]⟩,⟨2,0x2101e8571fcfd50256,0x110101210000,[.raw 2 0x35dddff 23 0x1e3c1e361e353c3001290a200c0d550f012e020c020306]⟩,⟨2,0x452eebc8ea6e7a1380,0x1001102111000,[.raw 2 0x1f5f57f 8 0x134020c04012d02]⟩,⟨2,0x261e32d94570ccef60,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020134020c04]⟩,⟨2,0x28a57d6d175d371972,0x20110100100,[.raw 2 0x3fd77df 10 0x13b020132020c020306]⟩,⟨2,0x9ff48d54597dd1a96,0x20110101100,[.raw 2 0x3fd775f 10 0x13b0203040132020c04]⟩,⟨2,0x2688882d8aea316ed8,0x1020110101100,[.raw 2 0x1fd775f 8 0x135020304013202]⟩,⟨2,0x2645f1cce67658920a,0x10120101100,[.raw 2 0x3ddf75f 10 0x13b020304013a020c04]⟩,⟨2,0x7b36ee5dbadaa06ba,0x120101000011,[.raw 2 0x37ddff5 29 0x13c0228361931052d0a2b01260a230a1906180e0f020d0a0c5a034b19]⟩,⟨2,0x53367a5627ab55f6c,0x1101011020011,[.raw 2 0x1775ff5 12 0x13a020c0401360224020306]⟩,⟨2,0x64ba589196cea91ea,0x20100110100,[.raw 2 0x3fdf5df 12 0x136022404012b020b020306]⟩,⟨2,0x29f0c402b4de05eb56,0x20100111100,[.raw 2 0x3fdf55f 12 0x1360224020306012b020b04]⟩,⟨2,0x1ac14b50c723aa6f8e,0x1021010111100,[.raw 2 0x1f7755f 29 0x28361931052d0a2b01260a230a1906180e0f020d0a0c5a034b19013c02]⟩,⟨2,0x110a6187bbaad6750c,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0xe53f691079d06f556,0x20101110000,[.raw 2 0x3fdd5ff 14 0x1360130012b0224080131020b04]⟩,⟨2,0x9437861cccd29a4d0,0x100101211000,[.raw 2 0x37ddd7f 24 0x130024b3c64366435092a01290a21501a5a16280d03a913]⟩,⟨2,0x36c686ca55ba128866,0x100101112000,[.raw 2 0x37dd5ff 6 0x13002013102]⟩,⟨2,0x201112fbf29e645ea,0x1001011200011,[.raw 2 0x1f75ff5 18 0x130012e012b020c0801360224020b020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17363.length) := [(0x3e4ce5561dcc2e7128,11,33),(0x711b62d5378b232f4,12,39),(0xbcb8619859f9d098a,12,42),(0x37c956d94395783ec8,13,14),(0xb5d5b06375d9d2e31c,13,24),(0xbeb957a4293e1554ec,13,49),(0xa6d3e634577cdefca6,13,58),(0xbf74c4a71fcd9d3da6,13,60),(0x52f386e1a137a8e408,14,14),(0x33e2048b578d14e210,14,24),(0x114cdfd80c208518ca,14,49),(0x82cb22180778a7213e,14,58),(0x402225f7e53cc8bd4,15,15),(0x17162af6cdc967a808,15,31),(0xbce74c9a364507358,16,31),(0x4810a82329d69344f4,16,45),(0xedc623da93f48e1210,16,49),(0x24540f078509eae8,16,51),(0x4810a82329d69344f4,16,53),(0x20d772eba44eb36aac,17,51),(0x2140763df5222410f8,17,57),(0x1e1725d2b93da4ed8a,18,51),(0x5ad805e86521c486a8,19,48),(0x93b4cd266cb318dba,19,54),(0x2b859a498efb311f4a,20,47),(0x2b4f60a63f47bfaf88,20,48),(0x20c9112ea049d6570,20,60),(0x578412a01732b2d3ce,21,60),(0x3349235d340ccbe94e,22,45),(0x16e8972a74a01343c0,24,38),(0x185f552e916155e2d68,24,48),(0x5e46e5d3378c462e0a,24,51),(0x14e4a5990014679d6e4,24,54),(0x2fb9ea23686342a3764,26,35),(0x459db66f78ee43c90,26,45),(0x10dd934296026dbe3b0,28,48),(0x3d7f325a618199107a,28,57),(0x14610606958fc9c1262,29,45),(0x3ca6cacdd579bbd058,29,47),(0x345f0f9b08405649de,29,48),(0x42f86d852b537f4124,29,55),(0x83cceccdd163b29c5c,30,60),(0x141dede7c8fd0678860,31,45),(0x121f564829032d7c320,31,54),(0x8cc56e72e9071cadda,32,46),(0x4b43df41c631c0cd38,32,48),(0x244ad136021feb60d0,32,57),(0x21d5623a203cad007c,33,33),(0x174ad5f790db1e8e17a,33,48),(0x6805df0ff61dbc082a,33,56),(0x161de6c738f13fb3e0c,33,60),(0x277838eb97785d29e4,38,48),(0x15744c7baac5aa2d4,38,60),(0x39fe1d0d00515a6af,39,43),(0x5edbe7851d7d291c1,39,53),(0x55d9ceafda06dee4d,39,57),(0x39c3fcf4f4494a8cb,40,43),(0x8218c85c5cb4f638a,40,47),(0x229b1979a2cba6e316,40,49),(0xd9ac6a593f07c2957,40,53),(0xd1db19f7642ba61c7,40,60),(0x227e0dbd86b07be94b,41,48),(0x146a1e54da8d3cb829,41,60),(0xa63a333e62890811c,42,48),(0x162de251f489a1aba3,42,54),(0x133f277179ec324f8d9,44,54),(0x3345da1143dc7aa4f7,45,46),(0x12c45e00e047f8b490,46,54),(0x59e769192ae5ebb08f,52,54),(0x147fc7ac6c1229d4d82,59,59)]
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
theorem conclusion : AffineWireTree.Solves t17363 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17363

namespace W113Vega13.C00.N17364
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17364
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17364.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x1b8bc7cab201fa68630,0x110101000211,[.raw 2 0x35ddff5 10 0x133012f012e06013c02]⟩,⟨2,0x36194b38ddffbca26,0x110101020001,[.raw 2 0x35ddffd 8 0x12f02013c020104]⟩,⟨2,0x1744e60223085b5ea90,0x120101010001,[.raw 2 0x37dddfd 12 0x12f02013c0138012b022208]⟩,⟨2,0x9bbe3c967ebf458f86,0x110101020011,[.raw 2 0x35ddff5 8 0x132022404013c02]⟩,⟨2,0x4686610c8a50c17066,0x110101000210,[.raw 2 0x35ddff7 8 0x13902013c020004]⟩,⟨2,0xcc91497aca02122536,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x18ca4ed413f7ad512e,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x110b9cb2db0e25a6a24,0x1102111000,[.raw 2 0x3f5f57f 8 0x13402012d020c04]⟩,⟨2,0x12fd3d8b5b7040e0874,0x1001102111000,[.raw 2 0x1f5f57f 8 0x134020c04012d02]⟩,⟨2,0x21286d8dc3e37b270,0x20110100100,[.raw 2 0x3fd77df 10 0x13b020132020c020306]⟩,⟨2,0x1ab84c843d05c42ba0,0x111001020011,[.raw 2 0x357dff5 8 0x13202013c022404]⟩,⟨2,0xe7ad944377272d20e,0x1020110100100,[.raw 2 0x1fd77df 8 0x135020132020304]⟩,⟨2,0xfc4c7231f644314266,0x1000110121100,[.raw 2 0x1fd775f 8 0x13c022404013202]⟩,⟨2,0x19eb396dc2d491c6f06,0x1020110101100,[.raw 2 0x1fd775f 8 0x135020304013202]⟩,⟨2,0x14a4162134beb2fb242,0x1011012000011,[.raw 2 0x1d77ff5 15 0x12b02013c01380130012c0200020b]⟩,⟨2,0x4751b929362b1f86a8,0x121001010011,[.raw 2 0x377ddf5 8 0x132020135020304]⟩,⟨2,0x85334837ff6ed2f132,0x1001010121110,[.raw 2 0x1f77757 8 0x13c020104012f02]⟩,⟨2,0x665f2c81018c09c3b4,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020134020c04]⟩,⟨2,0xaf5b9b486f27a3488e,0x1001010111201,[.raw 2 0x1f7757d 8 0x13c020004013902]⟩,⟨2,0x49cbde0050911d3e16,0x20101110000,[.raw 2 0x3fdd5ff 14 0x1360130012b0224080131020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17364.length) := [(0x993e036a854019c30f4,11,13),(0x6ea4491a94928a7dcd0,11,24),(0x40fa3b9a019553e6a3c,11,25),(0x165516fbeea861cf5c8,11,26),(0x1dd5e0d31b15d0415c,11,38),(0x886c1d2573d09d5708,11,54),(0x21289f8dae1f97db980,12,18),(0xa2e9e8cf245131ada70,12,24),(0x21839e36b745241bdb0,13,46),(0x549968d0fce86d1eb2,13,49),(0x2851bd94d72acb60c8,14,16),(0x383d51ce17896dfa46c,14,57),(0x791d948b0697909eb8,14,58),(0x140277cba2d97fa8944,15,49),(0x1aac418eb0050c00840,16,35),(0x1d477d53b834ba1e622,16,49),(0x21af6e6c088c5592e60,16,55),(0xa4c2aed100ad886cfc,17,57),(0x265394d555f965c6dc,18,25),(0xbb0bf7185152da22fec,18,35),(0x1257bbca1958f0c006a,18,54),(0xb5f2491c602b2b025c,18,60),(0xadc98d1adf6a4183bbc,20,48),(0x4a9a812932a6859f22a,22,49),(0x6df223d95a2bb03dfc,23,48),(0x10e54b83225aa6ed610,24,34),(0x1f120ab26fc306ebfce,24,54),(0x41e0c82072ca628f3e,24,60),(0x5fd0f41556ef7e7126,25,46),(0x436a83c0c8b99033f4,26,36),(0x320b6c464fcfa06270,26,46),(0x3ddba15da529bb1c4ce,28,48),(0x2ac51f54a0fc57c7184,29,35),(0x2a5fc0bee2f55dd7700,29,47),(0x45248b423b5482452a6,29,48),(0xdb7c2ddffeeca0cb1a,29,54),(0x5db97c87011b95f786a,29,55),(0xca83ec0532146dcd48,30,46),(0xb44c0b600609170374,31,45),(0x23112aeaeef34370908,31,47),(0x22bef26a6763f503d1e,31,57),(0x6dc3dcecffc8d9af378,32,36),(0x1071da8086cd571c9d4,32,48),(0x49a3f3606fc06971d42,33,48),(0x67584b0e0221e4e394,34,39),(0x553d7b91e8e17a9488,34,40),(0x302e3ac1b407085852dc,35,36),(0x2e0c5b4636950f31e0,35,39),(0x59db4f7cc39f2a62bd6,35,49),(0x1b16c31612626d9fb90,36,60),(0x1f6f42261f66370682,39,46),(0x5a2e2ff0a81bc4ecaf,39,53),(0x2a73a5d2a120cca3c6,39,57),(0x187a70db43a010cbf7,39,59),(0x39a647a5db5b349433,41,49),(0x1f92c1fa4d35aecd47,42,48),(0xa56f5e8e97597ecf8bb,43,43),(0x5f88730cab88f852780,45,46),(0x89de979b8a666dafdd5,45,49),(0xa0759ddb3fef1de8e0a,46,54),(0x63c05d16f15014076,46,56),(0x569a67fda3e17bfbca0,46,60),(0x9a0f9bdb3aa12c0264c,47,47),(0x23328fa4b6a10751ca5,47,49),(0x1e3c43637095d91a22b,47,58),(0x5cc9d19bc6b2a280e3,48,52),(0xc5e9e05cd2887eb687,48,59),(0x187770c8a679bdf0388,49,53),(0xbee0e4c04f6eedc5b2,56,57),(0x8bd447bfb0a31be78c,57,57),(0x2e29f7f7d3da0087dca,58,58),(0x4a622af556617f2a0f4,59,59)]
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
theorem conclusion : AffineWireTree.Solves t17364 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17364

namespace W113Vega13.C00.N17366
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17366
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17366.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x5b120,0x1020110101100,[.raw 2 0x1fd775f 8 0x135020304013202]⟩,⟨2,0x265bf,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x19627,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x2b470,0x1001102111000,[.raw 2 0x1f5f57f 8 0x134020c04012d02]⟩,⟨2,67807,0x1021011000011,[.raw 2 0x1f75ff5 12 0x12b0201360224020b020308]⟩,⟨2,31962,0x121001010011,[.raw 2 0x377ddf5 8 0x132020135020304]⟩,⟨2,8234,0x121001011011,[.raw 2 0x377dd75 8 0x132020304013502]⟩,⟨2,80616,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020134020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17366.length) := [(2443,0,0),(5164,0,1),(5059,0,2),(5141,0,3),(5026,0,4),(5436,0,5),(4996,0,6),(5233,0,7),(5038,0,8),(5032,0,9),(5195,0,10),(5185,0,11),(5355,0,12),(2616,1,1),(5363,1,2),(5147,1,3),(5362,1,4),(5196,1,5),(5328,1,6),(5095,1,7),(5014,1,8),(5092,1,9),(4547,1,10),(5135,1,11),(5769,1,12),(25264,1,24),(18679,1,49),(0x60cff,1,59),(2659,2,2),(5142,2,3),(5277,2,4),(5063,2,5),(5276,2,6),(5100,2,7),(5089,2,8),(5180,2,9),(4889,2,10),(5129,2,11),(5364,2,12),(2566,3,3),(5155,3,4),(5157,3,5),(5115,3,6),(5152,3,7),(5150,3,8),(5152,3,9),(5166,3,10),(5136,3,11),(0x22c076,3,12),(26801,3,26),(0x9a6dd4,3,34),(2657,4,4),(5110,4,5),(5293,4,6),(5129,4,7),(5102,4,8),(5159,4,9),(4828,4,10),(5162,4,11),(5371,4,12),(2314,5,5),(5193,5,6),(4919,5,7),(5458,5,8),(5363,5,9),(5704,5,10),(5080,5,11),(4059,5,12),(2633,6,6),(5148,6,7),(5062,6,8),(5126,6,9),(4797,6,10),(5158,6,11),(5508,6,12),(2545,7,7),(5259,7,8),(5262,7,9),(5423,7,10),(5139,7,11),(4628,7,12),(2525,8,8),(5011,8,9),(5042,8,10),(5185,8,11),(5545,8,12),(2524,9,9),(4924,9,10),(5186,9,11),(5562,9,12),(2644,10,10),(5183,10,11),(5571,10,12),(2563,11,11),(5041,11,12),(0x3b4e5,11,26),(0x1e1d4f,11,45),(0x277ce7,11,54),(0x1d5a5b,11,55),(0x116930,11,58),(1802,12,12),(0xa5ece,12,24),(0xeb861,12,46),(0x3417c,13,46),(7084,13,49),(0x31181,15,36),(0x2735b,15,48),(0x81882,16,46),(0x6f9e9,16,48),(0x5526b,16,49),(0x84c19,16,59),(27370,18,48),(0x383c0,19,46),(0x74fbe,19,48),(16735,19,49),(0x55610,20,48),(0x6b065,23,48),(0x33b89,24,26),(0x235f90,24,35),(0x212b4,24,47),(0x5203d,24,50),(21718,24,55),(0x52c23,24,57),(0x795be,24,58),(0x53439,25,46),(0x57c43,25,48),(0x5c4e3,25,49),(0x2a460,25,59),(0xaa3db,26,36),(0x3dfc8,26,43),(0x616ed,26,49),(0x90aa8,26,59),(61239,29,45),(14601,29,57),(58815,31,31),(0x57be3,31,57),(67270,33,46),(0xcce6e,33,48),(0x2ec7e,33,49),(0x71ed5c,34,36),(0xd87f7,34,49),(0x658f5,34,59),(0x26e71f,35,46),(0x17fc8a,35,49),(0x148982,36,36),(0x3db26a,36,46),(0xbcc62,36,47),(0x2f71f8,36,54),(0x14fbab,36,58),(0xe1960,36,59),(10390,41,48),(0xcc21b,43,45),(0x2fed3,43,47),(0x19f88,43,54),(0x9a6ee,43,55),(0x25b0b6,43,58),(0x2a8fa,45,46),(0x284846,46,54),(0x27ea0,46,57),(0x47970,46,58),(0x161490,47,56),(0x20dc82,48,58),(0xf8cee,54,59),(0x336f8,55,57),(0x166af4,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(221,![10,-40,-26,0,-26,25,-27,14,2,-8,38,1,-12]),(779,![2,-8,8,0,8,-29,6,11,11,15,11,1,-40]),(55892,![0,3,2,0,2,-4,1,-2,2,2,-1,-1,-3]),(2793,![0,1,3,0,-1,-2,1,4,0,-3,-1,4,-1]),(2652,![26,-7,5,0,8,-32,10,-9,14,13,8,-4,-40]),(0x22d04,![1,1,1,0,1,-2,2,4,-1,-2,-2,3,0]),(2736,![4,-19,-3,0,-3,24,-6,9,-9,-10,-16,1,40]),(19796,![4,0,0,0,3,-3,1,4,0,-1,-2,3,-1])]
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
theorem conclusion : AffineWireTree.Solves t17366 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17366

namespace W113Vega13.C00.N17367
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17367
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17367.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2790f,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,80011,0x1021011000011,[.raw 2 0x1f75ff5 12 0x12b0201360224020b020308]⟩,⟨2,23132,0x110101001120,[.raw 2 0x35ddf5f 8 0x13802013b020c04]⟩,⟨2,0x3620d,0x1001102111000,[.raw 2 0x1f5f57f 8 0x134020c04012d02]⟩,⟨2,0x4f45a,0x1020110101100,[.raw 2 0x1fd775f 8 0x135020304013202]⟩,⟨2,16616,0x121001010011,[.raw 2 0x377ddf5 8 0x132020135020304]⟩,⟨2,95811,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020134020c04]⟩,⟨2,9175,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013402]⟩,⟨2,66787,0x1001010111021,[.raw 2 0x1f7757d 10 0x13b020c020306013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17367.length) := [(2121,0,0),(4234,0,1),(4312,0,2),(4171,0,3),(4415,0,4),(4144,0,5),(3921,0,6),(4345,0,7),(4478,0,8),(3954,0,9),(3992,0,10),(4352,0,11),(4556,0,12),(2013,1,1),(4098,1,2),(0x1faea3,1,3),(4137,1,4),(4392,1,5),(4159,1,6),(4211,1,7),(4048,1,8),(4302,1,9),(4220,1,10),(4204,1,11),(4342,1,12),(2235,2,2),(4191,2,3),(4461,2,4),(4104,2,5),(3802,2,6),(4043,2,7),(4491,2,8),(4248,2,9),(4051,2,10),(4443,2,11),(4556,2,12),(2120,3,3),(4198,3,4),(4221,3,5),(4193,3,6),(4182,3,7),(4206,3,8),(4177,3,9),(4206,3,10),(4210,3,11),(4205,3,12),(0x91a44,3,49),(0xd8d23,3,58),(0x239ae0,3,59),(2289,4,4),(3995,4,5),(3705,4,6),(4220,4,7),(4734,4,8),(3945,4,9),(4006,4,10),(4490,4,11),(4531,4,12),(1969,5,5),(4630,5,6),(4259,5,7),(4042,5,8),(4267,5,9),(4535,5,10),(4006,5,11),(3340,5,12),(2360,6,6),(4083,6,7),(3554,6,8),(4460,6,9),(4347,6,10),(3850,6,11),(4056,6,12),(2349,7,7),(4155,7,8),(3894,7,9),(4222,7,10),(4283,7,11),(4181,7,12),(2379,8,8),(4008,8,9),(3907,8,10),(4561,8,11),(4770,8,12),(2210,9,9),(4241,9,10),(4009,9,11),(4155,9,12),(2030,10,10),(4059,10,11),(4487,10,12),(2199,11,11),(4310,11,12),(0xfb560,11,24),(0x5915b,11,26),(43951,11,33),(0x33a1f,11,36),(0x3332ab,11,45),(0x147ea4,11,54),(0x117286,11,55),(0x4f5ac,11,56),(0x576f1,11,58),(1638,12,12),(0x235fe,12,24),(0x646c3a,12,49),(0x98ca4,12,58),(0x781fe,13,46),(0x35de2,13,48),(0x47080,15,48),(97436,16,46),(6918,16,47),(0xa81ac,16,48),(0x7ee8a,16,58),(0xbe7a9,18,48),(0x53d27,18,58),(0x7ed92,18,59),(0x445ab,19,48),(0x243ed,22,48),(0x44741,24,26),(0x22e53c,24,35),(0x221e1,24,47),(0x256d8,24,50),(62650,24,55),(0x38f98,24,57),(0x9b101,24,58),(0x2c8ee,25,46),(0x88edf,25,48),(3277,26,39),(0x1a83d,26,43),(0x68522,26,48),(0x53c75,26,49),(95341,31,59),(0x4e5f1,33,36),(0x42126,33,48),(0xe3b6a,34,49),(0x6651e,35,46),(83069,35,48),(0x3c1354,35,49),(0x79a04,36,36),(0x2dfdc,36,45),(0x2462ea,36,46),(0x4933b,36,47),(0x12e065,36,48),(0x1eaf92,36,49),(0x26f974,36,54),(0x653b2,36,56),(0x156d82,36,58),(3205,39,47),(800,39,58),(0x6d7cc,43,54),(0x154745,43,58),(0x61461,45,46),(0x65299,45,49),(0x6d2ec,46,53),(0xc33e6,46,54),(0x101897,46,57),(0xecfc6,46,58),(0x9c833,46,59),(0xaae2d,47,56),(43197,47,57),(0x2c95cb,48,58),(73322,56,59),(0x59c6e,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(10721,![0,2,2,0,3,-4,0,-3,2,4,-1,0,-3]),(3,![10,-25,-21,0,-3,12,10,-22,-25,40,10,0,3]),(1514,![20,-15,0,0,6,-18,-3,-3,10,3,22,-7,-40]),(989,![16,0,-13,0,14,0,-14,40,10,-34,-5,0,5]),(3171,![4,14,8,0,8,-31,10,1,11,2,9,-1,-40]),(0x50484,![0,1,1,0,-1,-2,1,-1,1,0,2,1,-4]),(318,![5,6,10,0,-10,-21,6,-8,10,1,21,11,-40]),(817,![9,-15,-1,0,11,-7,2,-40,3,29,3,-19,5]),(405,![15,0,27,0,30,-22,-36,-1,40,-13,-13,21,17])]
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
theorem conclusion : AffineWireTree.Solves t17367 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17367

namespace W113Vega13.C00.N17369
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17369
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17369.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,4770,0x110101000112,[.raw 2 0x35ddfd7 10 0x133012f012e06013902]⟩,⟨2,80748,0x110101002110,[.raw 2 0x35ddfd7 6 0x13802013902]⟩,⟨2,18723,0x110102001110,[.raw 2 0x35dff57 10 0x138020139012c012b06]⟩,⟨2,0x1c053,0x110101010002,[.raw 2 0x35dddff 10 0x12f0201390133012e06]⟩,⟨2,8308,0x1102111000,[.raw 2 0x3f5f57f 8 0x13402012d020c04]⟩,⟨2,0x1ea90,0x1001102111000,[.raw 2 0x1f5f57f 8 0x134020c04012d02]⟩,⟨2,46671,0x1001010111002,[.raw 2 0x1f7757f 10 0x139020133012f012e06]⟩,⟨2,49071,0x1001010112001,[.raw 2 0x1f775fd 6 0x13902013802]⟩,⟨2,25639,0x121001010011,[.raw 2 0x377ddf5 10 0x1320201390138013506]⟩,⟨2,33757,0x111001020011,[.raw 2 0x357dff5 8 0x13202013a020c04]⟩,⟨2,0x3bfed,0x1020110101100,[.raw 2 0x1fd775f 10 0x1390138013506013202]⟩,⟨2,0x1e701,0x1011021000011,[.raw 2 0x1d7dff5 8 0x12b02013a020b04]⟩,⟨2,889,0x1111021000011,[.raw 2 0x157dff5 8 0x12b020b04013a02]⟩,⟨2,50094,0x1001012110001,[.raw 2 0x1f775fd 10 0x139012c012b06013802]⟩,⟨2,16438,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013402]⟩,⟨2,54124,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020134020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17369.length) := [(3092,0,0),(6082,0,1),(5225,0,2),(5810,0,3),(5899,0,4),(5546,0,5),(5412,0,6),(6043,0,7),(5383,0,8),(5565,0,9),(6246,0,10),(6304,0,11),(5115,0,12),(2733,1,1),(5321,1,2),(6166,1,3),(5653,1,4),(5630,1,5),(5570,1,6),(5825,1,7),(5803,1,8),(5733,1,9),(6272,1,10),(0x508608,1,11),(5143,1,12),(0xfbdb9,1,56),(3381,2,2),(5525,2,3),(5846,2,4),(5760,2,5),(5913,2,6),(5138,2,7),(6015,2,8),(6374,2,9),(4659,2,10),(5513,2,11),(6661,2,12),(3229,3,3),(5961,3,4),(5542,3,5),(5453,3,6),(5283,3,7),(5730,3,8),(5803,3,9),(6316,3,10),(5488,3,11),(5148,3,12),(2832,4,4),(5707,4,5),(5386,4,6),(5526,4,7),(5747,4,8),(6088,4,9),(6019,4,10),(6243,4,11),(5441,4,12),(2858,5,5),(6169,5,6),(5712,5,7),(5756,5,8),(5770,5,9),(5408,5,10),(5360,5,11),(5955,5,12),(2644,6,6),(6139,6,7),(6052,6,8),(5091,6,9),(5846,6,10),(5965,6,11),(6125,6,12),(3124,7,7),(5301,7,8),(5446,7,9),(5889,7,10),(6097,7,11),(5483,7,12),(2880,8,8),(6017,8,9),(5293,8,10),(5426,8,11),(6130,8,12),(2933,9,9),(5487,9,10),(5901,9,11),(6069,9,12),(3235,10,10),(5257,10,11),(4787,10,12),(2805,11,11),(5545,11,12),(73767,11,26),(0x270b4c,11,34),(73170,11,50),(0x1e3eb5,11,58),(3398,12,12),(0x7635f,12,24),(0x23d08b,12,48),(0x5c01a3,12,57),(0x38796,13,46),(0x33194,13,56),(65475,14,34),(28729,16,45),(27699,16,53),(0x6a0d4,16,55),(0x20d92,18,58),(14821,20,48),(0x174c26,24,34),(0x9dd0f,24,35),(0x58f50,24,55),(54863,24,57),(0x1997e,25,46),(5103,25,49),(0x19830,26,56),(58414,29,45),(0x2b0c4,29,47),(0x63928,29,48),(0xb75ee,29,55),(0x39cb6,31,34),(0x370790,34,36),(0x36c2dd,34,48),(0x21ac50,34,57),(45403,35,39),(0x23241a,35,49),(0x24c9c,35,56),(193,36,39),(0x8f1ac,36,46),(0x16357e,36,48),(0x102bf4,36,53),(0xbbde8,36,54),(0xe85e1,36,55),(0x24459e,36,56),(0x127fe8,36,57),(13258,39,47),(17070,39,55),(1178,39,57),(0xdad0c,43,46),(0x20881,43,47),(0x39271,43,48),(0x20aeb,43,54),(0x5318f,43,58),(0x1efe1,45,46),(0x20f4e,46,46),(98797,46,47),(0x104136,46,54),(0x72b17,46,57),(0x48d08,46,58),(0x71b70,48,49),(0x167ef0,48,52),(0x31897,48,53),(0x550c1,48,54),(0x22b35,48,57),(0x36b17,52,57),(86790,53,57),(0x1ac77,54,56),(0xb4f50,56,58),(0x31e38,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(221,![4,-31,-16,1,-40,16,10,17,3,-2,23,-3,-7]),(389,![24,18,-31,20,16,-17,-2,-1,-12,2,27,-7,-40]),(513,![17,0,-9,-40,2,-12,17,18,-14,4,-10,40,-8]),(388,![27,-3,9,2,26,-23,-23,7,-8,3,5,40,-29]),(1733,![12,11,-22,-6,5,-18,40,-8,-22,23,-8,-7,-15]),(604,![9,-11,-40,-4,-34,15,16,35,-11,-29,32,-2,-16]),(2197,![31,-11,-4,-4,26,-35,1,7,3,7,5,3,-40]),(1266,![3,-8,-8,19,9,2,1,0,1,-1,-5,-40,3])]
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
theorem conclusion : AffineWireTree.Solves t17369 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17369

namespace W113Vega13.C00.N17370
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17370
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17370.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x6356834c64d6dd35b20,0x110201010001,[.raw 2 0x35fddfd 25 0x12f020a3a05390a3805300a2e052b0a24081802100a010f15]⟩,⟨2,0x144d3cd37387952cd2f8,0x110101010002,[.raw 2 0x35dddff 10 0x12f0201390133012e06]⟩,⟨2,0x299e04fca41230679b2,0x110101011002,[.raw 2 0x35ddd7f 12 0x1390138012f06012e020c04]⟩,⟨2,0xa6c0fca0e8e68cd9c04,0x121001010011,[.raw 2 0x377ddf5 10 0x1320201390138013506]⟩,⟨2,0x8711b27bba45888c60c,0x1001010112001,[.raw 2 0x1f775fd 6 0x13902013802]⟩,⟨2,0x77f8e5967e40e067dbc,0x1001012110001,[.raw 2 0x1f775fd 10 0x139012c012b06013802]⟩,⟨2,0x1878c5a04733528aab0,0x110101000112,[.raw 2 0x35ddfd7 10 0x133012f012e06013902]⟩,⟨2,0x4c7a24144426da84a48,0x110101002110,[.raw 2 0x35ddfd7 6 0x13802013902]⟩,⟨2,0xa95cb92df4810b6b590,0x1001102111000,[.raw 2 0x1f5f57f 8 0x134020c04012d02]⟩,⟨2,0x2ce2a0ea6b305d824f4,0x110102001110,[.raw 2 0x35dff57 10 0x138020139012c012b06]⟩,⟨2,0x8e74e49682b8cd85da6,0x1112001000011,[.raw 2 0x15fdff5 23 0x13a020539053805360530052e021f021d06180a070f13]⟩,⟨2,0x22ac9a4cbc114982fc2,0x1021011000011,[.raw 2 0x1f75ff5 14 0x12b020139013801360224020b0a]⟩,⟨2,0x5216903f7cc749a144a,0x2110111100,[.raw 2 0x3fd755f 23 0x539053805360530052e021f021d06180a070f13013a02]⟩,⟨2,0xd9e9649941d5f9234c8,0x20110111100,[.raw 2 0x3fd755f 14 0x13901380136022402070a013a02]⟩,⟨2,0x2face7d29a8725a1f8,0x1021010110001,[.raw 2 0x1f775fd 23 0x3c391e361e351e2f052b01290a220a160c0d5a13013802]⟩,⟨2,0x3b44593977babeede4,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201390138012c06]⟩,⟨2,0x62befa67714695500a2,0x1001210101110,[.raw 2 0x1f77757 25 0xa3a05390a3805300a2e052b0a24081802100a010f15012f02]⟩,⟨2,0x21c212fe9edefbb753e,0x1110201000011,[.raw 2 0x15fdff5 25 0x13a0224040539053805360530052e021f021d06180a070f13]⟩,⟨2,0x7902640da9f4f731a2,0x10101000112,[.raw 2 0x3dddfd7 10 0x1370224040139020b04]⟩,⟨2,0x2971c20d0832b576656,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020134020c04]⟩,⟨2,0x74bdf8dacd9e964d34,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17370.length) := [(0x383cd4bd84ba5e5d46e4,11,26),(0x10e87a6a69e1d7000950,13,24),(0x54e95a0636bafb19755e,13,46),(0x79ad8f5d02cc90edb55c,13,58),(0x6231dcb70791bf0fe68,14,16),(0x16a3d1418ede06f147e0,15,36),(0x189cbc7024ab7bbe9ac4,15,58),(0x159c745eefcf173e156,16,45),(0xd5be0872a009e650394,16,51),(0xad440a8493471bfa71e,16,53),(0x23dcb251f01c0da87e6,16,55),(0x9f680c379957f857dfc,17,34),(0x177c38ac86dbdcdaa3d8,17,36),(0x13bf5f13f0546dc583a,18,47),(0x10b37d3d8075613106f2,18,54),(0x29762042323eb17df4c,19,24),(0x107adcaf9dfec77a36e2,20,48),(0x49c951cdf25021aa712,21,57),(0x6823b34354af67cd6f2,22,49),(0x95ef3605336a26fdabe,22,53),(0x4f4db4482546eeff930,22,57),(0x39b35216d67f122603a,23,54),(0x169db812425f36cb3a94,24,25),(0x1105e460490fd03ff18,24,26),(0x10a5b53b438c0d621a30,24,33),(0x1411845e8f918b24b0d0,24,44),(0xa6b34c4401ac6c0753a,24,54),(0x11529ca2905c60a3531e,24,58),(0x259d9ce8f2a1fe93474,25,29),(0x14e55ed7e690ae915c8e,25,46),(0x1cd0ddb3f4f63dc2f31a,25,58),(0x12b500a84d8cf1400188,26,26),(0x42593bde495747257a2c,26,48),(0x23adb62483b99adeccd0,29,36),(0x17c430460c3aaa664ebc,29,44),(0x28d1d9308ebd7b404c2,29,47),(0xbb6e1ed8532cf2303c0,29,48),(0x2e0f1e9595e4b1d3d05c,29,55),(0x1afd8abb550c6d96d6ce,30,48),(0x36772902276e7a063d6a,31,45),(0x8a34ce7a177305c7550,31,47),(0xaae01256c558115399e,31,54),(0x87d2272461c42aa40ec,31,58),(0x19ae17bbcf810316154,32,48),(0x27fbe220cc9c2e469764,33,36),(0x15514c520dfb60267be,33,47),(0x2f49a13f6b59731e3bf6,33,48),(0x2234bcc0da6a5111774e,33,58),(0x2923e5ae47573f9c577a,36,54),(0x32c51b8c0f536dcd7b5,38,46),(0x71c55dd07de32b0fa52,38,48),(0x3f67bc6ecbe66cb0f04,39,43),(0x208c81312a5d29e241e,39,46),(0x252bb6084fcd4661803,39,53),(0x1811111495700fc55ef,39,54),(0x32861d4718ccdf14160,39,56),(0x12a59391457533b0ab9,40,49),(0x19be99e4ea7dfee2c38,40,53),(0x4b365fbd4b8c05ded17,40,57),(0x8ceff53d229e21095ba,41,48),(0xc3ac9904290cd17395,41,58),(0x1669d3021cdf4c51c65,42,57),(0x59a7bdccd84622253bf,43,43),(0x4c1fdeb54e3d18f19f07,45,46),(0x3c35b26f939712737753,46,53),(0x69e6be54043c7f004baf,46,54),(0x5713ee511ab20bfed7f1,47,47),(0xb87410fd746760b4961,49,53),(0x2a9be316e51a54c746ce,51,54),(0x1a1f2f70d2138f2ec13a,53,53),(0x14661488fb15f8c4ba9b,53,57)]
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
theorem conclusion : AffineWireTree.Solves t17370 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17370

namespace W113Vega13.C00.N17372
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17372
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17372.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x13d35bf1b637076519c,0x1000100121100,[.raw 2 0x1fdf75f 8 0x139020132020704]⟩,⟨2,0x5daf382bbcff6a28308,0x1000100111200,[.raw 2 0x1fdf57f 19 0x1390205360534052e041f040e020d0a0b0f0f]⟩,⟨2,0xaa9f31218022e30b74,0x110101000112,[.raw 2 0x35ddfd7 14 0x133012f012e0601380131013006]⟩,⟨2,0x40ab146fb79072bbc7a,0x111011000211,[.raw 2 0x3575ff5 19 0x5360534052e041f040e020d0a0b0f0f013902]⟩,⟨2,0x1bead32f3b10b1bdcb6,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013902]⟩,⟨2,0xe8ce59a4fe73cba564,0x110101010002,[.raw 2 0x35dddff 14 0x12f020138013301310130012e0a]⟩,⟨2,0xb19e5e46dda74bd2ae8,0x1020110101100,[.raw 2 0x1fd775f 10 0x1350131013006013202]⟩,⟨2,0x1ea69727d2bace65ba6,0x121001010011,[.raw 2 0x377ddf5 10 0x1320201350131013006]⟩,⟨2,0x403746413fb2a404ae,0x121001011011,[.raw 2 0x377dd75 10 0x1320131013006013502]⟩,⟨2,0x269b8af913b2447c36e,0x111001020011,[.raw 2 0x357dff5 8 0x132020139020704]⟩,⟨2,0x33a9e78a2df2a73ab8e,0x1000110121100,[.raw 2 0x1fd775f 8 0x139020704013202]⟩,⟨2,0x2bdde9517e2fb1e9808,0x1102111000,[.raw 2 0x3f5f57f 10 0x1340201380133012d06]⟩,⟨2,0x117b2ee519d52f58d6e,0x110101201110,[.raw 2 0x35ddf57 23 0x3737373001270a210a200a1e0a160a1316106913013802]⟩,⟨2,0x46429e846e8b9750966,0x1101211000,[.raw 2 0x3f5dd7f 12 0x1340201380133012d022208]⟩,⟨2,0x253147bf93a1a6456c4,0x1001010211001,[.raw 2 0x1f77d7d 33 0x13801310130065a370a361e355530052e0a2d1e2c0e1d081906132c10080e6e19]⟩,⟨2,0xb87d8cb7fc6644c276,0x1001010110002,[.raw 2 0x1f775ff 14 0x13802013301310130012f012e0a]⟩,⟨2,0x16541e683698281d3a,0x110101200110,[.raw 2 0x35ddfd7 33 0x5a370a361e355530052e0a2d1e2c0e1d081906132c10080e6e1901380131013006]⟩,⟨2,0x28aa26c27359852d69c,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201380134013306]⟩,⟨2,0x2fcfa7397bcb8744168,0x1001001210001,[.raw 2 0x1f7ddfd 27 0x23801370133013008053605310a30052e021f021d06100a070f11]⟩,⟨2,0x9e68e62b295fc4334,0x111011200011,[.raw 2 0x3575ff5 32 0x7d327d3001c82e7d2d4b2b0229082805270196231e1d14161e1002c519013902]⟩,⟨2,0xeac50cdd85d5efc302,0x120101110000,[.raw 2 0x37dd5ff 10 0x1350132013006013102]⟩,⟨2,0x49f895e9c0075b137e,0x1010010200111,[.raw 2 0x1df7fd5 14 0x139012d012b0222080134020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17372.length) := [(0xda1ef360b01813377ac,3,33),(0x6b9c9dabb31c91f6ae,3,40),(0x2047a555b2ed044b578,14,14),(0x3de14641c69741d4f12,14,43),(0x80ff2e8dc7d63a450a0,14,51),(0x206027e243b2c45aa84,15,16),(0x4ef7626fdd542bdccba,15,57),(0x898a338957dcde88328,16,16),(0x20b96df43c9e3fefa46,16,49),(0x511d9ca20ef31171af0,16,54),(0xf87d5c9914a97b3faca,16,57),(0x98968a31a1b7045e5a4,18,35),(0xd3974343ecc4609a642,18,45),(0x520b52e0ec1073f9d84,18,56),(0x8b150f5fe39f796ed0a,18,57),(0xb6de6e0a05401f449fe,19,48),(0x944a283a4e5f243b3b8,19,57),(0x754497a39022a6929de,20,46),(0x15876c24925bca7b7dd0,20,48),(0x1a0d46e08561f2d35fe,21,46),(0x192eb21fcf6d39cfa0a,21,56),(0x6bb8464459068b689e,22,49),(0x19e7da2d74b721801f0,23,46),(0xbe9d001fb935d7c75fa,23,48),(0x1f9d604ac4476ffed84,24,34),(0x16ef4ed9ac9cd7a73e34,24,35),(0xc2cca1acc2cebc4b7c2,24,46),(0xed5545da47ba4288304,24,48),(0x1966b823c94ce7da1174,24,55),(0xce5d99bbb3c4c54d3ae,24,57),(0xd16d3227c8af7f2a2c,25,56),(0x1291a0b32ea98a5a8e4e,26,49),(0x9903ee31b10cda4e02,27,55),(0x868714d658266755c60,28,36),(0x106912b25c94222e80,28,48),(0x6afd30dc419cbbded54,29,29),(0x1095a01437d8af81ae0,29,31),(0xcf43c745bfa311e294,29,33),(0x7288ca84b7e34179410,29,46),(0x1cbfd52c3ac144d3e096,29,48),(0x748e40d8b2fd05bf8d4,29,50),(0x1a07c9c2cb61ca6fc142,29,55),(0x3304522f31688b87c38,31,31),(0x1dcbac0d7e6416ac795c,31,34),(0xba413929f03fb5bd260,31,47),(0x6c32dbd6e4db4e3507e,31,49),(0xacbaa7a081cb69f9d9c,31,55),(0x87e86031047969f77e0,32,36),(0xc0199a91a5afb1c6bee,33,48),(0x11d606aa172e130026c,34,40),(0x1fca5ffd006ff3d25a,35,39),(0x3921419d126502939010,36,54),(0x2933f55b07448c30b5,38,46),(0x1051005d8e965f23074,39,43),(0xd17e4927a85c6ebdd1,39,45),(0x24557c1c54e8aefadbf,39,48),(0xf8fee9196e87be9ba,39,54),(0x25f6f336ff198d64a7c,39,55),(0x1e51b9df3704f190dba,40,43),(0x99c9da82e434618d46,40,48),(0x959cde9825d12dd746,40,56),(0xbdcddc0cea6600e4be,40,57),(0x10e1a94959fa94ff164,41,46),(0x196c2f2cdbd9a9e5c9a,41,48),(0x2f19472c11b7aa1b91c,41,49),(0x17aafeae177d4401ce8,42,46),(0x10e3df3b7a0acc024b2,43,43),(0x16bad2e280bee277094a,43,55),(0x215a9f01df0650c5ba0,52,52),(0x40612f5e3b5b1b0c1ad,53,53)]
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
theorem conclusion : AffineWireTree.Solves t17372 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17372

namespace W113Vega13.C00.N17373
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17373
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17373.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1def6,0x110101010002,[.raw 2 0x35dddff 14 0x12f020138013301310130012e0a]⟩,⟨2,74124,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1380134013306012d02]⟩,⟨2,9373,0x110101000112,[.raw 2 0x35ddfd7 14 0x133012f012e0601380131013006]⟩,⟨2,87843,0x110101001112,[.raw 2 0x35ddf57 14 0x13301310130012f012e0a013802]⟩,⟨2,47469,0x1102111000,[.raw 2 0x3f5f57f 10 0x1340201380133012d06]⟩,⟨2,2314,0x1010110201110,[.raw 2 0x1dd7f57 29 0x53705360a310a30052b14240219021806100f13013801370130020b08]⟩,⟨2,0x1c2a4,0x1001010110002,[.raw 2 0x1f775ff 14 0x13802013301310130012f012e0a]⟩,⟨2,24232,0x1001010111002,[.raw 2 0x1f7757f 14 0x13801310130060133012f012e06]⟩,⟨2,64897,0x121001010011,[.raw 2 0x377ddf5 10 0x1320201350131013006]⟩,⟨2,61023,0x121011000011,[.raw 2 0x3775ff5 16 0x139020138013601330131013002240c]⟩,⟨2,87358,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201380134013306]⟩,⟨2,50600,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201310130012c06]⟩,⟨2,18248,0x110110201110,[.raw 2 0x35d7f57 27 0x53605310a30052e021f021d06100a070f11023801370133013008]⟩,⟨2,0x36a94,0x1020110101100,[.raw 2 0x1fd775f 10 0x1350131013006013202]⟩,⟨2,10371,0x1001001210001,[.raw 2 0x1f7ddfd 27 0x23801370133013008053605310a30052e021f021d06100a070f11]⟩,⟨2,277,0x1110010200111,[.raw 2 0x15f7fd5 12 0x1380133012d022208013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17373.length) := [(4530,0,0),(7954,0,1),(8137,0,2),(8523,0,3),(8557,0,4),(7811,0,5),(8664,0,6),(8035,0,7),(8746,0,8),(8152,0,9),(8230,0,10),(7909,0,11),(8742,0,12),(4208,1,1),(8439,1,2),(8279,1,3),(7579,1,4),(9019,1,5),(8094,1,6),(8667,1,7),(8570,1,8),(7708,1,9),(8430,1,10),(0x3b88db,1,11),(8384,1,12),(79718,1,24),(0xa1b3f,1,46),(4147,2,2),(8248,2,3),(7362,2,4),(8967,2,5),(8407,2,6),(8764,2,7),(8324,2,8),(7747,2,9),(8487,2,10),(8372,2,11),(8301,2,12),(4153,3,3),(8506,3,4),(7993,3,5),(8473,3,6),(8182,3,7),(8351,3,8),(8506,3,9),(8369,3,10),(8222,3,11),(0x406b17,3,12),(0xccaed,3,36),(0x69e12,3,49),(4159,4,4),(8848,4,5),(9092,4,6),(8086,4,7),(7750,4,8),(8467,4,9),(7845,4,10),(7500,4,11),(10225,4,12),(3879,5,5),(7766,5,6),(8375,5,7),(7869,5,8),(9085,5,9),(8505,5,10),(9558,5,11),(6741,5,12),(4123,6,6),(7911,6,7),(8522,6,8),(8507,6,9),(8124,6,10),(8267,6,11),(8765,6,12),(4273,7,7),(8530,7,8),(8099,7,9),(8527,7,10),(8704,7,11),(7589,7,12),(4544,8,8),(8001,8,9),(8906,8,10),(7703,8,11),(6675,8,12),(4121,9,9),(7830,9,10),(7627,9,11),(10196,9,12),(4287,10,10),(7923,10,11),(7874,10,12),(4535,11,11),(10337,11,12),(0x13021a,11,35),(0x4ad4c4,11,36),(0x1f25b5,11,51),(0x18d230,11,54),(4075,12,12),(0x69339,12,49),(0x2eb32,13,46),(53490,16,46),(0x27c2f,16,47),(0x5b0b7,16,49),(0x3f132,16,55),(0x5040b,18,48),(33364,18,49),(20267,18,54),(0x1c686,22,49),(0x14cdf8,24,34),(0xbfbab,24,35),(0x2b227,24,48),(34759,24,50),(0x535fa,24,51),(0x9a060,24,55),(74993,26,48),(0x1dd49,29,47),(0x541d0,29,48),(0xa1608,29,55),(0x252c7,31,34),(0x1b840,33,49),(0x431dc,34,36),(19897,34,39),(0x49e84,34,43),(0x4a73fa,34,48),(0xe9c64,34,49),(0x1cd835,34,56),(7804,35,39),(0x61d76,35,46),(0x157e8c,35,49),(13201,36,39),(0x292e31,36,48),(0x20c26a,36,51),(0x2328b,36,53),(0x16fafb,36,54),(0x70286,36,55),(6459,39,45),(3151,39,47),(0x6b46c,43,46),(0x3de1a,45,46),(30224,46,50),(0x5a6a5,46,51),(0xe2f59,46,54),(0x234a2,47,49),(0x30960,47,51),(70552,48,48),(0xe23b2,48,49),(0xe92df,48,51),(0xdab70,48,52),(0x7d9e4,48,54),(0x9150e,49,51),(0xc9c65,51,54),(44977,54,57),(37406,55,57),(0x87474,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(14258,![1,1,2,0,3,-4,-1,-1,1,1,0,2,-3]),(615,![13,9,21,0,31,-40,-14,-11,15,11,4,20,-35]),(316,![13,-11,-9,0,25,-13,15,-13,-29,20,-16,26,40]),(955,![32,4,14,0,8,-40,1,-5,28,-12,12,9,-38]),(1769,![5,0,-19,0,18,-19,24,-8,-29,40,-4,6,-12]),(18208,![0,2,2,0,3,-1,1,-2,-2,2,-4,3,3]),(375,![4,-24,-19,5,-29,11,-6,16,19,-20,40,-32,-30]),(3055,![15,8,5,-5,5,-27,7,-1,-2,6,10,21,-40]),(631,![15,-15,-24,10,29,-21,19,-19,2,26,-5,-40,2])]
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
theorem conclusion : AffineWireTree.Solves t17373 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17373

namespace W113Vega13.C00.N17374
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17374
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17374.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x6ce59,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201310130012e020c08]⟩,⟨2,26233,0x1001010101112,[.raw 2 0x1f77757 12 0x1310130012e020c08012f02]⟩,⟨2,0x4999a,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020130020204]⟩,⟨2,45277,0x100102111100,[.raw 2 0x37df55f 8 0x130020204012b02]⟩,⟨2,91419,0x1020110101100,[.raw 2 0x1fd775f 10 0x1350131013006013202]⟩,⟨2,10834,0x121001010011,[.raw 2 0x377ddf5 10 0x1320201350131013006]⟩,⟨2,6662,0x1102111000,[.raw 2 0x3f5f57f 8 0x13402012d020c04]⟩,⟨2,28700,0x1001102111000,[.raw 2 0x1f5f57f 8 0x134020c04012d02]⟩,⟨2,24205,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020134020c04]⟩,⟨2,11389,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13102013002]⟩,⟨2,7774,0x1011010200111,[.raw 2 0x1d77fd5 21 0x28352332052e012a0c1a10160213020e4b11013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17374.length) := [(6191,0,0),(10885,0,1),(10380,0,2),(11903,0,3),(11618,0,4),(11451,0,5),(11347,0,6),(11612,0,7),(10829,0,8),(11004,0,9),(11416,0,10),(11107,0,11),(12173,0,12),(6112,1,1),(12014,1,2),(11084,1,3),(11961,1,4),(10314,1,5),(11444,1,6),(11140,1,7),(12288,1,8),(12276,1,9),(11087,1,10),(11694,1,11),(10443,1,12),(0x668cf,1,14),(90939,1,24),(41123,1,54),(5870,2,2),(11365,2,3),(10410,2,4),(12474,2,5),(11676,2,6),(11314,2,7),(10925,2,8),(11078,2,9),(11336,2,10),(11763,2,11),(11845,2,12),(0x268eba,2,48),(6574,3,3),(10585,3,4),(12581,3,5),(11341,3,6),(11133,3,7),(9790,3,8),(10561,3,9),(12009,3,10),(11516,3,11),(12042,3,12),(97168,3,46),(0x421c4,3,51),(6349,4,4),(10030,4,5),(11660,4,6),(11562,4,7),(11929,4,8),(12612,4,9),(10256,4,10),(11527,4,11),(11833,4,12),(463,4,39),(0x1446a3,4,46),(0xb9cb0,4,54),(6655,5,5),(11121,5,6),(11058,5,7),(9901,5,8),(10054,5,9),(12507,5,10),(11428,5,11),(11349,5,12),(5679,6,6),(11294,6,7),(11535,6,8),(11626,6,9),(11257,6,10),(11458,6,11),(11149,6,12),(5882,7,7),(11775,7,8),(11214,7,9),(11384,7,10),(11163,7,11),(11235,7,12),(0x58677,7,51),(6718,8,8),(12129,8,9),(10985,8,10),(11144,8,11),(10766,8,12),(6566,9,9),(10330,9,10),(11721,9,11),(11281,9,12),(6178,10,10),(11115,10,11),(11503,10,12),(5848,11,11),(11354,11,12),(0x23582,11,26),(0x825c5,11,49),(0x3e848,11,52),(5630,12,12),(728,12,24),(0x3685b,13,46),(0x59522,13,54),(35760,14,43),(0x26710,15,46),(0x45d89,16,47),(0x22fcc,16,51),(5419,16,53),(8415,16,54),(0x87205,24,34),(66000,24,35),(461,24,39),(76816,24,43),(0x5a320,24,46),(0x877b1,24,50),(91517,24,51),(0x70c5c,24,54),(0x6da77,29,45),(0x9e60b,29,47),(25062,29,48),(0x46ae5,29,51),(2467,31,47),(0x2c271,31,51),(0x55304,32,46),(0x60e44,32,48),(0x410da,33,48),(0xdcf1c,34,45),(0x27fa26,34,48),(83152,34,49),(0x44e5b,34,51),(0x2767e0,35,46),(0x2d5740,35,49),(0x1e060b,35,54),(68043,36,51),(18320,39,45),(30020,39,47),(4480,39,53),(0x283a1,43,45),(0x8216f,45,46),(0xee437,45,47),(0x172a00,45,49),(0x29f59,45,53),(0xce742,46,48),(0x1956f6,46,50),(0x5a9f9,46,51),(0x3c7d5,47,47),(0x15eaef,47,48),(0x22ccd,48,49),(0xf13c9,48,50),(0x12f234,48,51),(0x128950,48,52),(0x90e29,49,54),(0x32e28,50,52),(0x106df5,50,54),(0x3d6d2,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(91,![27,-36,-12,38,-25,40,-9,-4,-38,-32,33,-12,16]),(80270,![0,1,3,1,4,-1,1,-2,-3,2,-3,2,1]),(866,![7,-15,36,10,5,-15,-10,-11,13,-3,20,-2,-40]),(50764,![1,-1,-1,1,2,1,0,0,-4,1,-3,1,4]),(817,![14,-9,-8,15,15,11,4,1,-40,5,-26,9,35]),(11683,![2,-1,-1,2,-1,0,-1,3,0,-4,1,-1,0]),(564,![23,-6,-14,18,-10,-2,-5,26,0,-40,12,-12,2]),(71204,![2,-1,-4,-3,3,-4,0,2,3,2,-2,-1,1]),(350,![22,-6,-39,-28,34,-40,0,15,29,19,-18,-15,11]),(367,![14,18,4,40,11,-26,1,-18,2,8,6,5,-9]),(80911,![1,0,4,0,2,-1,0,-4,1,1,-2,-1,-1]),(625,![1,25,-25,6,23,-21,3,-2,-6,40,-16,11,4])]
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
theorem conclusion : AffineWireTree.Solves t17374 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17374

namespace W113Vega13.C00.N17380
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17380
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17380.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,7933,0x11012000011,[.raw 2 0x3d77ff5 12 0x1370201310130012c020c08]⟩,⟨2,0x25567,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201310130012c06]⟩,⟨2,68306,0x1001010101112,[.raw 2 0x1f77757 12 0x1310130012e020c08012f02]⟩,⟨2,0x3cb58,0x110101020001,[.raw 2 0x35ddffd 8 0x12f020136020104]⟩,⟨2,85456,0x1100120111100,[.raw 2 0x17df55f 29 0x14380a3405330a300f2c0a240a1802120410040f280c140b2819013702]⟩,⟨2,10596,0x1011012000111,[.raw 2 0x1d77fd5 10 0x131012c012b06013002]⟩,⟨2,57446,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12e020c020a06013002]⟩,⟨2,48579,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201310130012e020c08]⟩,⟨2,37915,0x100102111000,[.raw 2 0x37df57f 10 0x130020131012c012b06]⟩,⟨2,67965,0x1100102111100,[.raw 2 0x17df55f 12 0x1310130012c020c08013702]⟩,⟨2,0x22478,0x110020001111,[.raw 2 0x35fff55 32 0x13802323564336430192f01962c02932b02290327322464180a13320c029319]⟩,⟨2,29105,0x111001020011,[.raw 2 0x357dff5 8 0x132020136022404]⟩,⟨2,16900,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602012f020104]⟩,⟨2,27791,0x1000110121100,[.raw 2 0x1fd775f 8 0x136022404013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17380.length) := [(14141,0,0),(27273,0,1),(26318,0,2),(26657,0,3),(28877,0,4),(26269,0,5),(26991,0,6),(27227,0,7),(28169,0,8),(26975,0,9),(27410,0,10),(27224,0,11),(27403,0,12),(13403,1,1),(27282,1,2),(27088,1,3),(26192,1,4),(27538,1,5),(27378,1,6),(27349,1,7),(28075,1,8),(26548,1,9),(28533,1,10),(27926,1,11),(0xb0cba,1,12),(14547,2,2),(28046,2,3),(25883,2,4),(27828,2,5),(28001,2,6),(26655,2,7),(27586,2,8),(26578,2,9),(28757,2,10),(27458,2,11),(26729,2,12),(14358,3,3),(26618,3,4),(27584,3,5),(27654,3,6),(27251,3,7),(26598,3,8),(27493,3,9),(27353,3,10),(28406,3,11),(26943,3,12),(0x12bc13,3,44),(13789,4,4),(27666,4,5),(27208,4,6),(27366,4,7),(26701,4,8),(26751,4,9),(27953,4,10),(27125,4,11),(27659,4,12),(14046,5,5),(28576,5,6),(26537,5,7),(27159,5,8),(28322,5,9),(26639,5,10),(26552,5,11),(27329,5,12),(14059,6,6),(27050,6,7),(26038,6,8),(28112,6,9),(26967,6,10),(25815,6,11),(28090,6,12),(13776,7,7),(28470,7,8),(27136,7,9),(27212,7,10),(29255,7,11),(26578,7,12),(13686,8,8),(26897,8,9),(27581,8,10),(27000,8,11),(27866,8,12),(13918,9,9),(26978,9,10),(28182,9,11),(27115,9,12),(13816,10,10),(26419,10,11),(27635,10,12),(13850,11,11),(27804,11,12),(13413,12,12),(0xb4575,12,24),(0xe5351,12,46),(0x15d4ce,12,49),(0x2a9889,12,52),(0x4671d2,12,54),(0x168b31,12,55),(0x1ad213,12,56),(0x644ac,14,34),(87570,14,49),(0x64126,14,53),(2571,16,18),(8785,16,29),(0x42a1b,16,47),(0xb7ae0,16,49),(0x587ca,18,35),(24136,18,44),(0x18f52,18,51),(0x677c0,18,53),(1987,18,54),(0x1e4c7,20,48),(8685,24,39),(77659,24,48),(4386,29,35),(0x1a0d3,29,44),(0x78a0f,29,48),(0x41df6,29,51),(0x281cc,29,56),(0x50b9f,32,36),(17619,32,48),(15199,33,39),(0x43c505,34,36),(0xb484f,34,47),(0x1be864,34,48),(0x3057d,34,56),(0x34837e,35,36),(0xd50a1,35,46),(0x509e3,35,49),(0x97954,35,55),(52968,36,39),(0x221118,36,44),(0xe407c,36,50),(0x2ed90,36,51),(0x22ea49,36,53),(0x21da28,36,54),(0x9bcc7,36,55),(59286,39,46),(6603,39,47),(11970,39,49),(19606,39,56),(46575,43,54),(0xd39aa,43,55),(0x85f34,44,49),(98273,44,55),(0x73bc6,46,51),(0xb622e,46,52),(0x25815,46,53),(0x230d45,46,54),(0xfb710,47,55),(0xc4af8,47,56),(0x344ffd,48,54),(0x1845e2,49,51),(0x9c595,49,52),(0x53878,51,55),(0x603aa,51,56),(0x2b14b,53,55),(0x91637,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(33,![4,-10,27,-9,-14,31,32,-40,-18,-25,36,-29,1]),(353,![2,-40,-29,11,-16,4,-4,18,7,1,20,-14,-1]),(1852,![13,10,-14,-40,5,0,-6,2,23,-7,3,-18,5]),(596,![17,15,18,3,-15,15,-30,34,-40,10,-10,-38,32]),(862,![15,-26,1,-14,-33,33,21,-26,-17,-33,40,6,-6]),(0x1c7ae,![2,3,2,-2,1,1,-1,-3,-2,1,-2,4,0]),(114,![22,15,20,-2,1,-40,-35,10,24,-40,33,13,-8]),(1355,![36,-18,-40,-13,38,-12,1,-8,-9,-6,0,-7,6]),(0x1e7a3,![0,2,-2,-4,-1,0,2,0,3,0,0,-1,-3])]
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
theorem conclusion : AffineWireTree.Solves t17380 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17380

namespace W113Vega13.C00.N17382
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17382
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17382.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x19f9a2fa2e9f44de4,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201310130012c06]⟩,⟨2,0x1ae2ecad3eed1f308,0x11021000011,[.raw 2 0x3d7dff5 10 0x1370201360224020b06]⟩,⟨2,0x159fb263d515eee14,0x11012000011,[.raw 2 0x3d77ff5 12 0x1370201310130012c020c08]⟩,⟨2,0x2103bcd4d980aa7c8,0x110101020001,[.raw 2 0x35ddffd 8 0x12f020136020104]⟩,⟨2,0x225bc1f061246bce4,0x111021000011,[.raw 2 0x357dff5 10 0x137020b040136022404]⟩,⟨2,0x4f38cb5fec943acb8,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201310130012e020c08]⟩,⟨2,0xbb029124b4efe1e4,0x110101020011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩,⟨2,0x182086e0eedeae3a4,0x111001020011,[.raw 2 0x357dff5 8 0x132020136022404]⟩,⟨2,0x8be5e1c12584b234,0x1011010200111,[.raw 2 0x1d77fd5 12 0x131012c012b022208013002]⟩,⟨2,0x19f4d0b851e129cc,0x1001010121100,[.raw 2 0x1f7775f 8 0x136020132022404]⟩,⟨2,0x110a3c87afb351744,0x1001010101112,[.raw 2 0x1f77757 12 0x1310130012e020c08012f02]⟩,⟨2,0x19e7e34aa94039668,0x100101211000,[.raw 2 0x37ddd7f 12 0x130020131012c012b022208]⟩,⟨2,0x257dce52ccd9c77f0,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1380131013006012d02]⟩,⟨2,0x122e5b2e2a3848b38,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x1380201310130012d06]⟩,⟨2,0x81e6230f42b4cbb4,0x1001010100112,[.raw 2 0x1f777d7 12 0x12e020c0401310130012f06]⟩,⟨2,0x9202591942a2077c,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13102013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17382.length) := [(0x2d7d604ab08cb38c,1,39),(0xf190a88b91010d88,14,16),(0x15d13a43b66d91f658,15,36),(0x17e741dbd778c2760,15,49),(0xd91b57ec528530a0,16,16),(0x8736975a5ea01ae8,16,24),(0x9c639b1c08f3d54,16,39),(0x13be788b63aebe02c,16,49),(0x56c02948e1eb124fc,16,51),(0x18f4f9d84b4dd0ae8,17,48),(0x10f164c000fd695648,18,35),(0x203b984c68bace460,18,51),(0x7eb5bb8bf1c584f48,18,53),(0xf855919a2a5b6be68,20,36),(0x346358b2bea386e84,20,46),(0x19d2770f0f9e20d58,22,22),(0x948b0ba74f1256a20,22,35),(0x3fcb9c2ca2b1a4600,22,36),(0x1447452fb9c094e7c,22,56),(0x3a1e3a94b41a34a8,23,55),(0x2eb25e578cf4ef538,24,24),(0x1584b4cb3b05f2184,24,46),(0xb2d31ad0f19cb1e40,24,48),(0x16bed2c015697f378,24,51),(0x27bdb19b9a1539e04,24,57),(0x22cb8bdb613d8d330,25,49),(0x48fe4ba343a53e00c,26,49),(0x10143dbfb718e241d6,26,57),(0x75e66dab04d029adc,27,55),(0xfe76ccaf95deb160,27,57),(0x1ce7a479773f4c7c4,28,48),(0x1b1b0650b934df9a38,29,36),(0xecbf7f3bebe39f8e4,29,45),(0xb5a3291283f35277c,29,48),(0x1e2fd21c852f28b90,29,55),(0xba00c35e72986b700,29,57),(0x5b93e5749e046aa90,31,45),(0x312d591859ce1a84,31,50),(0x34b37ad6ff196f110,31,51),(0x51eb1227d6851a2d4,31,53),(0x6fcbb6d3afead0a88,31,54),(0x71b515ebb1049820,32,36),(0x4538eba42ef574a04,32,46),(0x3292593ec3126f6d0,32,48),(0x2ee922e36bcf1caf8,33,46),(0xc81a98cef9b2408c0,34,43),(0x11c165ea9ecfd7c6c,36,38),(0x35566fc1bd655bc7c0,36,50),(0x1a6f31fd133255dc0c,36,51),(0x3129a3905eb26ec4,38,48),(0x117c77876e04319d9,38,57),(0x148c76e0a6057640,39,44),(0xce00fac50b0c1562,39,50),(0xb662e3ea1b4607be,39,51),(0x12822f4e4f835d54,39,53),(0x128f6461069a80a4,39,54),(0x8cb318b4a283c04e,39,57),(0x54cf34756bc46ac4,42,55),(0x1519315074f96a73d6,44,46),(0xf913b7566ace9f2a,45,49),(0x4c5f4d1bbf0f3e138,46,50),(0x9c7c26a5e96335ff2,46,53),(0x1c2b9a3d2afda6c696,46,54),(0x69405a7f367192eca,46,57),(0x5ba271c0c989ee222,47,47),(0x647263d42ff608b4e,48,49),(0x15e8118a7c02980586,49,51),(0x63b827ccea53dc3c2,49,52),(0x1caf774d6ade337cb2,51,51),(0x1396c7956522359330,51,57),(0x89a33d4500a6b8a73,54,57),(0x7ef07d194451b6d46,55,55),(0x2ce3471cb0b92ff02,55,56),(0xaa6aaf278e0220270,56,56),(0xb6d83f8436b7f3afc,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t17382 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17382

namespace W113Vega13.C00.N17383
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17383
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17383.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x77644f9,0x110101020001,[.raw 2 0x35ddffd 8 0x12f020136020104]⟩,⟨2,0x2b3628e,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201310130012e020c08]⟩,⟨2,0x223d734,0x110101011002,[.raw 2 0x35ddd7f 12 0x1310130012f06012e020c04]⟩,⟨2,0x3c6e921,0x110101020011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩,⟨2,0x7ac319a,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1380131013006012d02]⟩,⟨2,0x3419f74,0x1001010121100,[.raw 2 0x1f7775f 8 0x136020132022404]⟩,⟨2,0x28cd800,0x1001010101112,[.raw 2 0x1f77757 12 0x1310130012e020c08012f02]⟩,⟨2,0x102764b,0x1100120111100,[.raw 2 0x17df55f 10 0x1360224020b06013702]⟩,⟨2,0x246692d,0x11021000011,[.raw 2 0x3d7dff5 10 0x1370201360224020b06]⟩,⟨2,0x5c8186a,0x11012000011,[.raw 2 0x3d77ff5 12 0x1370201310130012c020c08]⟩,⟨2,0x2ae97c0,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201310130012c06]⟩,⟨2,0x1230586,0x1001010100112,[.raw 2 0x1f777d7 12 0x12e020c0401310130012f06]⟩,⟨2,0xacc6c8,0x100101211000,[.raw 2 0x37ddd7f 12 0x130020131012c012b022208]⟩,⟨2,0x58c590b,0x1020110101100,[.raw 2 0x1fd775f 8 0x139020c04013202]⟩,⟨2,0x33603c4,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x1380201310130012d06]⟩,⟨2,0x29ce022,0x1011010200111,[.raw 2 0x1d77fd5 12 0x131012c012b022208013002]⟩,⟨2,0x35badf5,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1360224040137020b04]⟩,⟨2,0xe7550f,0x121001010011,[.raw 2 0x377ddf5 8 0x132020139020c04]⟩,⟨2,0xda1d31,0x110121000011,[.raw 2 0x35ddff5 10 0x1370224020b06013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17383.length) := [(0x64eea,0,0),(0xc9bb9,0,1),(0xc9e52,0,2),(0xca101,0,3),(0xc9c78,0,4),(0xc9a99,0,5),(0xc99ed,0,6),(0xc9c88,0,7),(0xc9b19,0,8),(0xc9902,0,9),(0xc9cf6,0,10),(0xc9d2b,0,11),(0xc9ae8,0,12),(0x650a9,1,1),(0xc9ccb,1,2),(0xc9922,1,3),(0xc9893,1,4),(0xc9d4b,1,5),(0xc9e26,1,6),(0xc9acb,1,7),(0xc9cee,1,8),(0xc9cfa,1,9),(0xc9abf,1,10),(0xc9b8e,1,11),(0xc9875,1,12),(0xb673564,1,14),(0x64f56,2,2),(0xc9b5d,2,3),(0xc9ae6,2,4),(0xca07e,2,5),(0xc9851,2,6),(0xc9e9a,2,7),(0xc97b9,2,8),(0xc9f37,2,9),(0xc96cc,2,10),(0xc9b25,2,11),(0xc9769,2,12),(0x6513b,3,3),(0xc9feb,3,4),(0xc9962,3,5),(0xc990a,3,6),(0xc9e9d,3,7),(0xc954b,3,8),(0xc9ca0,3,9),(0xc9bb7,3,10),(0xc9eb0,3,11),(0xc9a5a,3,12),(0x132e07d0,3,48),(0xe8dff57,3,51),(0x38bae24f,3,54),(0x64ff0,4,4),(0xc9877,4,5),(0xc9b1b,4,6),(0xc9c16,4,7),(0xc9ba7,4,8),(0xc9a0c,4,9),(0xc9db2,4,10),(0xc9d4b,4,11),(0xc9f87,4,12),(0x6509a,5,5),(0xc9936,5,6),(0xc9dc8,5,7),(0xc9c28,5,8),(0xc9cfd,5,9),(0xc9826,5,10),(0xc99ed,5,11),(0xc9837,5,12),(0x6508f,6,6),(0xc98bf,6,7),(0xc9f94,6,8),(0xc9b5b,6,9),(0xc9f45,6,10),(0xc9c0f,6,11),(0xc9dfc,6,12),(0x64e74,7,7),(0xc9b79,7,8),(0xc9aab,7,9),(0xc9a82,7,10),(0xc9b55,7,11),(0xc9c1f,7,12),(0x64d91,8,8),(0xca0a4,8,9),(0xc9b05,8,10),(0xc9b92,8,11),(0xc9b1f,8,12),(0x64c1c,9,9),(0xc9cab,9,10),(0xc9a8f,9,11),(0xc9de8,9,12),(0x64fc3,10,10),(0xc9d75,10,11),(0xc9da0,10,12),(0x64e93,11,11),(0xc9d1b,11,12),(0x11f3e0c7,11,34),(0x5fe3293,11,46),(0xb43a124,11,51),(0x1430af6c,11,53),(0x64f72,12,12),(0xfe22201,12,24),(0x391b0933,12,34),(0x338babe7,12,49),(0x158996c0,12,53),(0x144188957,12,54),(0xfb213d4,12,57),(0x4ca0fab,14,46),(0xfd5a9,16,16),(0x14563d,16,39),(0x895ee7,16,46),(0xe59ccac,16,49),(0x8f16a04,16,51),(0x51f1919,16,55),(0xaad5ad,16,57),(0x4080745d,18,35),(0x13393f48,18,53),(0x117231bb,20,36),(0x3b5c0700,24,48),(0x9a40e42,29,45),(0x328d7de,29,47),(0x10302ffc,29,48),(0x57ed94e,32,48),(0x2cbe7a6,33,48),(0x81f03dcc,34,36),(0xa5ed4f,34,39),(0x1e9721ba,34,46),(0x509ccb9a,34,48),(0x912413d3,35,36),(0x2782558,35,39),(0x4bc16560,35,49),(0x810a72,36,39),(0xb5bfc95e,36,50),(0x216dfc5f,36,54),(0x8728b731,36,57),(0xcd90be,39,46),(0x180893,39,57),(0x190d1af8,44,46),(0x102c2ccf,45,55),(0x714ef0e,46,46),(0x1d4baab6,46,50),(0x84c19b83,46,54),(0x16adc011,46,56),(0xab66b38,47,48),(0xbf5b009,47,55),(0x101b948b,48,49),(0x3e2518a,48,53),(0x8fb585c,48,54),(0x1e564528,48,56),(0x453b56a9,49,51),(0x10cdff3f,49,52),(0x12f77f47,51,51),(0x7f75ff6,51,53),(0x19f2ede0,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xbd260c,![1,-1,-1,0,-3,4,1,-4,0,-1,3,-3,0]),(0x6dc45,![7,-11,2,40,12,-1,0,7,-9,-3,-15,-28,9]),(0x2c9a9f7,![2,2,-4,0,2,-1,0,-1,0,1,0,0,0]),(0x4bf6f,![22,31,14,40,-17,-23,8,-4,-6,-28,27,22,-39]),(0x23265a6,![0,4,1,1,2,-2,1,-1,0,1,-3,1,1]),(0xa1cc8,![5,40,6,13,19,-17,6,-8,2,7,-28,10,7]),(0x5a12a,![19,-27,11,40,23,-5,-31,17,-25,-7,-5,9,4]),(0x14f5133,![0,1,1,0,-1,-3,1,2,-1,0,2,2,-4]),(0x1ccc14,![1,8,6,0,-8,-25,9,15,-11,-1,16,21,-40]),(0x22e0cc,![12,-10,-27,-27,14,5,4,9,-31,40,-18,0,-6]),(21117,![1,16,38,-7,-24,40,-25,13,-5,5,-32,-13,-30])]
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
theorem conclusion : AffineWireTree.Solves t17383 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17383

namespace W113Vega13.C00.N17388
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17388
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17388.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,26579,0x1001020111000,[.raw 2 0x1f7f57f 21 0x13b023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,78179,0x1001120111000,[.raw 2 0x1f5f57f 30 0x6e3b143305310f2b01277824061f161d1c1806140e120610019119012d02]⟩,⟨2,0x1c3f2,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,99333,0x2100100111100,[.raw 2 0x37df55f 6 0x13702012b02]⟩,⟨2,0x1b212,0x110101020001,[.raw 2 0x35ddffd 8 0x12f020136020104]⟩,⟨2,89179,0x110101020011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩,⟨2,0x1bb94,0x1001001210001,[.raw 2 0x1f7ddfd 19 0x138020c04053b052e0220021f021d04100a0d]⟩,⟨2,52518,0x1001010121100,[.raw 2 0x1f7775f 8 0x136020132022404]⟩,⟨2,97274,0x100102111000,[.raw 2 0x37df57f 8 0x13002012b020204]⟩,⟨2,40537,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013702]⟩,⟨2,19687,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13102013002]⟩,⟨2,43074,0x1011010200111,[.raw 2 0x1d77fd5 19 0x53a0a240a22021d04160215020e0f0f013002]⟩,⟨2,30232,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013002]⟩,⟨2,312,0x100101211000,[.raw 2 0x37ddd7f 19 0x13002053a0a240a22021d04160215020e0f0f]⟩,⟨2,32154,0x1011010020111,[.raw 2 0x1d77fd5 12 0x13a01320131022408013002]⟩,⟨2,17538,0x110110201110,[.raw 2 0x35d7f57 19 0x53b052e0220021f021d04100a0d0138020c04]⟩,⟨2,23965,0x1110110001112,[.raw 2 0x15d7f57 10 0x1310224020b06013802]⟩,⟨2,9062,0x1010110001112,[.raw 2 0x1dd7f57 10 0x1310224040138020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17388.length) := [(2445,0,0),(5791,0,1),(6769,0,2),(7053,0,3),(5081,0,4),(7166,0,5),(6715,0,6),(5119,0,7),(5358,0,8),(6525,0,9),(5877,0,10),(6946,0,11),(5212,0,12),(3031,1,1),(5931,1,2),(5845,1,3),(5986,1,4),(5920,1,5),(5878,1,6),(6041,1,7),(6204,1,8),(6189,1,9),(6022,1,10),(6127,1,11),(6010,1,12),(0x1075eb,1,46),(0x212c4,1,52),(2873,2,2),(5828,2,3),(6202,2,4),(5715,2,5),(6022,2,6),(6280,2,7),(5954,2,8),(5450,2,9),(5993,2,10),(5378,2,11),(6299,2,12),(3085,3,3),(6128,3,4),(5929,3,5),(6294,3,6),(6220,3,7),(5598,3,8),(5064,3,9),(5927,3,10),(5140,3,11),(6297,3,12),(0x2080bd,3,55),(2979,4,4),(6283,4,5),(5856,4,6),(5580,4,7),(6092,4,8),(6735,4,9),(5950,4,10),(6731,4,11),(5597,4,12),(2831,5,5),(6131,5,6),(6367,5,7),(5837,5,8),(5045,5,9),(6004,5,10),(5099,5,11),(6428,5,12),(3150,6,6),(6102,6,7),(5590,6,8),(5311,6,9),(5982,6,10),(5431,6,11),(6187,6,12),(2837,7,7),(5995,7,8),(6635,7,9),(5975,7,10),(6684,7,11),(5635,7,12),(3214,8,8),(6688,8,9),(6045,8,10),(6479,8,11),(5878,8,12),(2888,9,9),(6152,9,10),(5514,9,11),(6518,9,12),(2989,10,10),(6097,10,11),(5994,10,12),(2612,11,11),(6625,11,12),(0x3ecc0,11,29),(2808,12,12),(16131,16,29),(0x42bb1,16,49),(61804,18,56),(80035,18,57),(0x34148,18,59),(0x155663,20,36),(44935,20,59),(1800,21,59),(0x226d0,23,59),(12389,24,48),(0x2ca48,24,55),(0x4e627,24,59),(0x4616b,26,59),(78755,27,59),(0x47d21,28,59),(75228,29,29),(0x44c3e,29,34),(0x33ced,29,43),(0x22e54,29,53),(54258,29,55),(15293,29,57),(34745,30,59),(94002,31,55),(0x27fa4,31,59),(0xbe26f,32,36),(6715,32,39),(41146,32,48),(0x7aa2a,33,43),(0x1e28b,33,46),(0x1d41a,33,48),(74028,33,55),(92523,33,59),(0x34122,34,36),(0x3aa02,35,36),(0x110b75,35,49),(22014,36,39),(0x141077,36,49),(0x22e7a,36,53),(0x1427e6,36,56),(0x183113,36,57),(654,39,39),(38323,39,46),(26235,39,58),(3924,42,59),(0x193a36,43,49),(0x16986d,43,52),(0x156402,43,56),(0x46b3e,43,57),(0xdf374,43,58),(1036,45,46),(0x152668,45,49),(0xbab10,46,49),(0x3cd84,46,52),(0x3b6f0,46,53),(0xf1b1c,46,55),(0x77985,46,56),(0x105c4e,46,58),(77897,46,59),(0x3f504,48,58),(0xd1736,49,55),(57707,51,56),(0x1fe2a5,52,55),(0x15ec0e,55,55),(46664,55,57),(0x7f079,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(84128,![0,1,2,0,0,-2,3,1,0,1,-4,0,2]),(409,![31,-14,13,39,-22,28,37,-9,-40,-38,-6,-24,-1]),(12498,![2,0,-1,2,2,-2,0,-1,-2,0,0,4,0]),(142,![40,0,-18,-18,22,-25,-10,20,8,-28,2,-32,20])]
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
theorem conclusion : AffineWireTree.Solves t17388 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17388

namespace W113Vega13.C00.N17390
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17390
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17390.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x184e1fe48c7f239b61fd48,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013b0136013006]⟩,⟨2,0x8bb55c255f2123c7824d2,0x1001001210001,[.raw 2 0x1f7ddfd 21 0x1380137012b06053c05330220021f021404100a0d]⟩,⟨2,0x1164e7a225592e7ba8d004,0x110101020001,[.raw 2 0x35ddffd 8 0x12f020136020104]⟩,⟨2,0x41a0f7a1f5d6610d8b86dc,0x101001020011,[.raw 2 0x377dff5 25 0x13c02053a053505330531052b1424042002180216020f0f15]⟩,⟨2,0x8e8d8894b3cdddc0e76d6,0x2100100111100,[.raw 2 0x37df55f 6 0x13702012b02]⟩,⟨2,0x18625fc7ea2817a728a316,0x110101010002,[.raw 2 0x35dddff 12 0x12f020137012e012b020308]⟩,⟨2,0xbfd17a3860c33a922e6a,0x110101011002,[.raw 2 0x35ddd7f 12 0x12f0203040137012e012b06]⟩,⟨2,0x230f16d32b0c509c2539fc,0x110101000211,[.raw 2 0x35ddff5 6 0x13b02013602]⟩,⟨2,0x190fb2e569c9fa1d59244e,0x1001010110002,[.raw 2 0x1f775ff 12 0x1370133012b06013b020304]⟩,⟨2,0x42b4d33ce4abdc76a1af0,0x1010120001,[.raw 2 0x3f777fd 10 0x13302013b0136013506]⟩,⟨2,0x16a9f030bbfb71ceefc9cc,0x1011010200111,[.raw 2 0x1d77fd5 17 0x1e3b1e3a052b01290a2216163c0d013002]⟩,⟨2,0xfd2f9606640c30e4bf30c,0x1011010001211,[.raw 2 0x1d77f75 6 0x13102012c02]⟩,⟨2,0x3828524bf63230d69a08c,0x1001010111200,[.raw 2 0x1f7757f 6 0x13602013b02]⟩,⟨2,0x1955f92f5f8eee8e1411a,0x1011010001112,[.raw 2 0x1d77f57 27 0x13102053c053b0f3805370a330a30052f1e2402120410040e1917]⟩,⟨2,0x9dfa6c07d4aa742c815f2,0x100100111102,[.raw 2 0x37df55f 12 0x13b01370133020308012b02]⟩,⟨2,0x1ddb92978261a290e9acc,0x1001010120100,[.raw 2 0x1f777df 27 0x13a02053c0a3505330530052f0a240221021f021d04160a031417]⟩,⟨2,0x91254c8e71e4e6e661502,0x1001010121100,[.raw 2 0x1f7775f 8 0x136020132022404]⟩,⟨2,0x2d167442426e06ea3c0f0,0x1001010101112,[.raw 2 0x1f77757 12 0x137012e012b020308012f02]⟩,⟨2,0x6279c425573b5fa909608,0x100102111000,[.raw 2 0x37df57f 10 0x13002013b0136012b06]⟩,⟨2,0x11acb05fbc73a07b9cb5ca,0x1001210001,[.raw 2 0x3f7ddfd 22 0x13802012a0129012802271421141a3c100a0f01af11]⟩,⟨2,0x1a11a73859399af6c14272,0x100101112000,[.raw 2 0x37dd5ff 6 0x13002013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17390.length) := [(0x666ea2b79c95a3d55a412,3,40),(0x5fc6888d168f9777dd2750,13,49),(0x27033588a2d4d199588da4,14,16),(0x9b65f1bd7e681d28553c,14,26),(0x160b818307883ea7dc57bc,14,31),(0x15251004c09105aeaf6ffa,14,49),(0x12fbbd5f3cb655630a01be,14,52),(0x15bb552d65ae85af347b40,14,53),(0x1b766ea7108949c51c954e,15,51),(0x4272bda62109acc335362c,15,55),(0x205176bcb8a2823b1e013c,16,16),(0x1a5a88a94e673767025512,16,60),(0xb4b2cd3c326c9a167fa9c,17,24),(0x480018b1183f3ff158e4,18,24),(0x2ce083083c9110681d8a10,18,52),(0x48363df1f71c589f53fd54,18,53),(0x1dd3c88837785ee7e537c8,18,58),(0x607d471e8748ef0c037a50,19,60),(0x4ab2cbd92ee9ede3fa869c,20,51),(0x1e01e5627e053f114cf4e2,20,56),(0x1d55f2dae58ce08db05df8,21,56),(0x188d0e9b0b86a61dfb1d24,22,22),(0x734ecd04929b0f241f2e4,22,31),(0x532c345b9c37a741cb8768,22,51),(0x23c28e03350e21c83e1c24,23,57),(0xe4dd267aed273e9b271a8,24,24),(0xa3aef81553594a49e190a,24,39),(0x28208d3441b310ed0856,24,40),(0x31191c190fbad8aff81a,24,42),(0x5e434092c10ad6a04e932,25,51),(0x94846a4164314f9a4cfbe6,25,60),(0x1c42f4009210041807828c,26,49),(0x49ee66185b08c8e68a1faa,26,55),(0xb04bd95a6984344f96e64,26,60),(0x335dbbeeefa6a3ba4176a4,27,53),(0x541f667d40119ae13fb07c,28,36),(0x533a3c084195499ecb3e,29,39),(0x80fad5289a508f14438d4,29,59),(0x1a6961a387ccf816d5426,30,39),(0x33f39e5897d3fcfb3d86,31,39),(0xb7f146e0f6af973ab29fa,31,49),(0x4aaad77d8e1a840d39a95c,31,57),(0x2233dc90d854abbaf2a6ba,31,60),(0x5a81cb0ddd898b9b73588,32,39),(0x68ad0c6f837cad971bb9b8,32,47),(0x2c08436662ae0c02da3a02,32,56),(0x2be0601e65574452412a0c,33,59),(0x21775867f167ae405c3730,36,38),(0x14b3aedcb39c366669a7ea,36,40),(0x10d4f90d9003d9e3a41db0,36,42),(0xb3b9f9fe8003d830df2d,38,47),(0x168a352eaa76704261265,38,48),(0xc5ecfa84d029497ce0e4c,38,51),(0x3f419394eb525ecfb9324,38,55),(0x308d605d1806814b633c9,38,56),(0x132ca14764f032d62153,39,39),(0x10219ec3767b19e40b6bb,39,45),(0x5d15f1b417c47af3466c3,39,53),(0x8a214ca6deddd0c60fd41,39,60),(0x468672cb73638df285013,40,43),(0x4bd42eac0230bf8f8bc6e,40,47),(0x4cdfa0cf65b594be778e8,40,49),(0x2aed3ab5e70c0323e25ff,40,51),(0x3c1f95cd0d1eb455b37ce,40,54),(0x1b8bed4d65878666166dc,41,43),(0x3cb09ccbeb82447b4c981,41,49),(0x562816ebe4d3aae94d1d4,41,51),(0x32d79acc0eb2a72f46dda,41,56),(0x1144cd4e8fdd72ec0026be,42,43),(0xe893f57f8b82e84c5ec6,42,53),(0x529f517d49c3dd7548d98,42,58)]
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
theorem conclusion : AffineWireTree.Solves t17390 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17390

namespace W113Vega13.C00.N17392
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17392
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17392.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,88455,0x110101000211,[.raw 2 0x35ddff5 6 0x13b02013602]⟩,⟨2,0x210a6,0x110101020001,[.raw 2 0x35ddffd 8 0x12f020136020104]⟩,⟨2,71224,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013702]⟩,⟨2,5289,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,48283,0x121001010011,[.raw 2 0x377ddf5 6 0x13202013c02]⟩,⟨2,41421,0x2100100111100,[.raw 2 0x37df55f 6 0x13702012b02]⟩,⟨2,65801,0x1001001210001,[.raw 2 0x1f7ddfd 25 0x1380137012b06053d05390530052e021f0218021404100a11]⟩,⟨2,29445,0x1001010110002,[.raw 2 0x1f775ff 12 0x1370133012b06013b020304]⟩,⟨2,63762,0x1001010111002,[.raw 2 0x1f7757f 12 0x1370133012b020308013b02]⟩,⟨2,15973,0x110101020011,[.raw 2 0x35ddff5 15 0x1e3d01293c240a210c1d550b013602]⟩,⟨2,95609,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13102013002]⟩,⟨2,8395,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013002]⟩,⟨2,52424,0x1000110121100,[.raw 2 0x1fd775f 8 0x136022404013202]⟩,⟨2,15311,0x100101211000,[.raw 2 0x37ddd7f 22 0x13002193d4b3b7d3a022a032932240a1d641601fa11]⟩,⟨2,11458,0x100101112000,[.raw 2 0x37dd5ff 6 0x13002013102]⟩,⟨2,40589,0x1001010121100,[.raw 2 0x1f7775f 15 0x136021e3d01293c240a210c1d550b]⟩,⟨2,4631,0x101001210011,[.raw 2 0x377ddf5 31 0x373d0a3814370a340f3323321930322e0227061a06130a1202115a1b013c02]⟩,⟨2,0x1a16f,0x101101211000,[.raw 2 0x375dd7f 16 0x130020904013d013c0137012e012b0a]⟩,⟨2,81404,0x1020110101100,[.raw 2 0x1fd775f 6 0x13c02013202]⟩,⟨2,3663,0x1100100121100,[.raw 2 0x17df75f 29 0x13702503d0a3914380a3414330531192b01270e1f021d1a180a143719]⟩,⟨2,7508,0x110110201110,[.raw 2 0x35d7f57 25 0x53d05390530052e021f0218021404100a1101380137012b06]⟩,⟨2,7159,0x1110110001112,[.raw 2 0x15d7f57 10 0x1310224020b06013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17392.length) := [(1331,0,0),(1577,0,1),(1413,0,2),(3106,0,3),(1798,0,4),(512,0,5),(1986,0,6),(2120,0,7),(1867,0,8),(816,0,9),(3035,0,10),(2020,0,11),(1916,0,12),(961,1,1),(1801,1,2),(2089,1,3),(2162,1,4),(1512,1,5),(1789,1,6),(1950,1,7),(1403,1,8),(1994,1,9),(1384,1,10),(2463,1,11),(2502,1,12),(909,2,2),(1426,2,3),(1530,2,4),(2281,2,5),(1575,2,6),(1805,2,7),(1942,2,8),(1786,2,9),(1759,2,10),(1650,2,11),(1537,2,12),(1680,3,3),(2175,3,4),(815,3,5),(2322,3,6),(1991,3,7),(1612,3,8),(851,3,9),(1707,3,10),(1632,3,11),(0x136599,3,12),(0x2d904,3,14),(0x66ef9,3,16),(0x14f097,3,51),(0x1ba06c,3,55),(1034,4,4),(1367,4,5),(1890,4,6),(2135,4,7),(1466,4,8),(1894,4,9),(1720,4,10),(2061,4,11),(1955,4,12),(1239,5,5),(1356,5,6),(2066,5,7),(1703,5,8),(2389,5,9),(1588,5,10),(2723,5,11),(1764,5,12),(928,6,6),(1800,6,7),(1785,6,8),(1526,6,9),(2215,6,10),(1940,6,11),(1848,6,12),(1052,7,7),(1265,7,8),(1695,7,9),(596,7,10),(1905,7,11),(2552,7,12),(1251,8,8),(1436,8,9),(2561,8,10),(1294,8,11),(1409,8,12),(1403,9,9),(1418,9,10),(2061,9,11),(1317,9,12),(1108,10,10),(115,10,11),(1158,10,12),(511,11,11),(1857,11,12),(940,12,12),(0x746f5,12,46),(0x107b72,12,49),(0x32475,12,51),(56553,16,24),(0x4ad21,16,49),(0x1be2c,17,48),(0x32e69,18,52),(0x19515,18,58),(0x309c8,18,61),(55804,22,48),(620,24,39),(0x93acf,24,43),(0x4586a,24,46),(0x5495e,24,48),(0x201b0,24,55),(81309,29,43),(0x1dae9,29,56),(0x69633,29,61),(8260,31,39),(0x2e761,31,43),(11918,31,53),(79305,31,57),(0x3f2c1,31,61),(0x24494,32,48),(27965,34,51),(0x275ed,36,39),(0xb4e41,36,49),(80032,36,55),(0x1b5a70,36,56),(0x6127f,36,57),(0x1941f3,36,60),(0x28347b,36,61),(65807,39,43),(27179,39,48),(7835,39,51),(19322,39,52),(0x48e81,43,46),(0x17eaf8,43,49),(0x22703e,43,56),(0xdf95b,43,57),(0x1207ed,43,61),(0xea455,46,49),(24016,46,51),(0x540b5,46,53),(0x27713,46,56),(0x87dfb,46,58),(0x1349aa,48,57),(1477,48,58),(0x821e8,49,51),(0xea5a9,49,61),(0x71f19,51,55),(0x54261,51,56),(0x4051e,51,61),(0x5bb83,52,55),(0x30049,56,61),(0x293df,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(617,![8,-20,2,-17,-15,-3,1,-27,27,-4,40,-27,-33]),(915,![8,-11,-24,14,-7,40,-35,24,-10,-38,16,-17,9]),(212,![31,-2,2,-8,12,15,8,-21,0,2,-36,-40,12]),(897,![32,-2,-6,40,13,-40,13,-6,6,-24,17,0,20]),(748,![19,12,-24,13,2,0,10,8,-29,16,1,-3,-40]),(733,![5,25,-2,9,13,18,-4,-6,-15,4,-40,-4,31]),(353,![25,-14,-3,17,-14,17,-10,21,-1,-40,2,-10,7]),(335,![2,-17,9,16,11,-27,0,-8,5,-6,11,26,40])]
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
theorem conclusion : AffineWireTree.Solves t17392 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17392

namespace W113Vega13.C00.N17393
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17393
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17393.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1ab10,0x110101020001,[.raw 2 0x35ddffd 8 0x12f020136020104]⟩,⟨2,67944,0x2100100111100,[.raw 2 0x37df55f 6 0x13702012b02]⟩,⟨2,78721,0x110101011002,[.raw 2 0x35ddd7f 12 0x12f0203040137012e012b06]⟩,⟨2,0x2fc13,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13d0138013506012d02]⟩,⟨2,12739,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013702]⟩,⟨2,32272,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,57230,0x110201010001,[.raw 2 0x35fddfd 8 0x12f02013d020104]⟩,⟨2,82208,0x1001010110002,[.raw 2 0x1f775ff 12 0x1370133012b06013b020304]⟩,⟨2,48350,0x1001210101100,[.raw 2 0x1f7775f 8 0x13d020132022404]⟩,⟨2,1336,0x110101000211,[.raw 2 0x35ddff5 6 0x13b02013602]⟩,⟨2,11038,0x101001210001,[.raw 2 0x377ddfd 10 0x138020b04013c020104]⟩,⟨2,40933,0x1001010121100,[.raw 2 0x1f7775f 8 0x136020132022404]⟩,⟨2,37045,0x1001010101112,[.raw 2 0x1f77757 12 0x137012e012b020308012f02]⟩,⟨2,41837,0x1001010121110,[.raw 2 0x1f77757 8 0x136020104012f02]⟩,⟨2,57951,0x121001010011,[.raw 2 0x377ddf5 6 0x13202013c02]⟩,⟨2,33452,0x100101211000,[.raw 2 0x37ddd7f 17 0x130021e3b1e3a052b01290a2216163c0d]⟩,⟨2,92013,0x1020110101100,[.raw 2 0x1fd775f 6 0x13c02013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17393.length) := [(14701,0,0),(30703,0,1),(31585,0,2),(29938,0,3),(30628,0,4),(30983,0,5),(31082,0,6),(31024,0,7),(31013,0,8),(31616,0,9),(29736,0,10),(30965,0,11),(31337,0,12),(15179,1,1),(31450,1,2),(30495,1,3),(29999,1,4),(31215,1,5),(31077,1,6),(30315,1,7),(31571,1,8),(30399,1,9),(30941,1,10),(29682,1,11),(30524,1,12),(0x64cb3,1,46),(15107,2,2),(31543,2,3),(31063,2,4),(31003,2,5),(30433,2,6),(30045,2,7),(30773,2,8),(30439,2,9),(31251,2,10),(30128,2,11),(30662,2,12),(15045,3,3),(30376,3,4),(31041,3,5),(31088,3,6),(30784,3,7),(31211,3,8),(31172,3,9),(30166,3,10),(30477,3,11),(0xedabd,3,12),(0x3e02a2,3,36),(0x15f799,3,51),(98824,3,52),(0x2c48dc,3,55),(15001,4,4),(31325,4,5),(30940,4,6),(30482,4,7),(31297,4,8),(30444,4,9),(31226,4,10),(29995,4,11),(30941,4,12),(14842,5,5),(30849,5,6),(31630,5,7),(30250,5,8),(30875,5,9),(30142,5,10),(31930,5,11),(30020,5,12),(15313,6,6),(30540,6,7),(30687,6,8),(30684,6,9),(31006,6,10),(30639,6,11),(30815,6,12),(15024,7,7),(30938,7,8),(30482,7,9),(31722,7,10),(29993,7,11),(31397,7,12),(15257,8,8),(30907,8,9),(30404,8,10),(31188,8,11),(30386,8,12),(15007,9,9),(31688,9,10),(30275,9,11),(30395,9,12),(14772,10,10),(32091,10,11),(30957,10,12),(14821,11,11),(31522,11,12),(0x113a76,11,56),(15052,12,12),(0x1cdbcf,12,49),(0x278c6f,12,53),(0x467f65,12,54),(0x284c1,12,55),(0x20a2d2,12,56),(83682,14,53),(90458,16,61),(0x4ebb9,18,35),(65001,18,51),(14422,18,53),(0x5222a,18,58),(0x2c4b3,20,61),(0x8fad8,22,48),(77039,24,46),(0xc8b87,24,48),(82922,26,48),(0x3cd23,28,48),(0x5538c,29,48),(53800,29,56),(48253,29,57),(0x25143,29,59),(26999,32,46),(31034,32,48),(0x3e4a8,33,46),(94075,33,48),(0x1b9f05,34,43),(0x8bc0d,34,51),(0x893ba,34,61),(0x76b89,35,55),(0x37c09a,35,61),(50673,36,39),(0x713c4,36,48),(0x12290a,36,55),(0x3b9b6,36,56),(13565,39,51),(16931,39,52),(13215,39,58),(0xed05c,43,54),(0x52ee0,43,56),(38961,46,51),(0x64668,46,53),(26950,46,54),(0x23becf,46,58),(630,46,60),(0x3aa8b,47,57),(0xfb054,48,53),(0x51041,48,56),(0x762fb,49,49),(0x643be,49,51),(0x37855,49,52),(0xe2d68,51,55),(0xb0ac4,51,56),(135,52,55),(0x90347,52,56),(0x55ea1,53,55),(0x5b4d6,53,56),(0x9ee1a,53,61),(0xf5752,55,55),(50870,57,57),(0x1ce77,57,59),(0x6c618,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(60387,![2,-2,-2,0,-2,3,-1,-3,1,-2,4,-4,1]),(376,![16,-18,-15,3,-20,29,-5,-28,14,-20,37,-40,10]),(666,![14,-36,29,-10,-26,-23,18,23,11,-27,9,3,-40]),(10663,![1,-2,2,3,1,0,3,1,-4,-2,-3,-2,4]),(295,![5,40,31,16,-1,-2,5,-20,21,-2,-23,-33,-24]),(613,![40,19,-24,33,18,-19,-11,1,-17,-18,19,12,-21])]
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
theorem conclusion : AffineWireTree.Solves t17393 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17393

namespace W113Vega13.C00.N17394
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17394
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17394.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x25d2509bf2bfaa9f290,0x111001020011,[.raw 2 0x357dff5 8 0x132020136022404]⟩,⟨2,0x861963308220913536,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013702]⟩,⟨2,0x46f8ab77aed0ac7dbc,0x110101020001,[.raw 2 0x35ddffd 8 0x12f020136020104]⟩,⟨2,0x1eae4773d9289d91f9c,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x245ee94ac55bee46bba,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1af28f6e3c76cfcb3b2,0x2100100111100,[.raw 2 0x37df55f 6 0x13702012b02]⟩,⟨2,0xaf65de72dfa08c0fb4,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x1c5bad60b511c9e0c98,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x26662c2d5768cd3544e,0x1001010110002,[.raw 2 0x1f775ff 12 0x133020c04013a0131012c06]⟩,⟨2,0x94b012c83435d3fbb0,0x110101002011,[.raw 2 0x35ddff5 6 0x13a02013602]⟩,⟨2,0xbafa9bf4681d9ea86a,0x1001010121110,[.raw 2 0x1f77757 8 0x136020104012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17394.length) := [(0x63bf7392b2ac160cd2,1,39),(0x4340292beea8682058,11,24),(0x3f4317dca8a49505fb0,13,55),(0x4d4d2d02d5fc60b67f4,13,58),(0x3d295b28aa14cfc2510,14,24),(0x196317a7d6dbc8a48ec,14,45),(0xa9bb73906cd1424774,14,46),(0x17c0c762bd4f2a4fb8,14,49),(0x2a16c58a624cd1d7d14,14,52),(0x1cf6f83a8dd4d5c8f7c,14,54),(0x9c1b4979917d0d7da,15,51),(0x183c03e4d39d94522f0,15,58),(0xdad5b9d06b21bacb5c,16,16),(0x36c0e6b340e22e84584,16,35),(0x508b4b75b3d7449ce,16,40),(0x2a65d7fafca37e5c400,16,43),(0x48c3828cf314d5b004c,16,51),(0x437126930e4927c1b0a,17,46),(0x6d3d0e81be63162a360,17,55),(0x20497f22755484a48ea,18,52),(0x11d44d6b72a94a684e8,18,54),(0x18dbd4fdce0b3cb8ede,19,52),(0x23b4ed42f3c5ccece1c,19,53),(0x337de18563a0931338,20,39),(0x4fdec481fd59227420,20,48),(0x49013e278216998da18,20,56),(0x1edab4ba7c7463c00b4,21,51),(0x2d3a6f0765dfb3d2cf4,22,35),(0x1f9ed1b3493a7101620,22,45),(0x201d6a36e9701800cd0,22,48),(0x35ee50ee47d334b024a,23,51),(0x3742ef697c302cb3a3c,24,24),(0x2c48e1bf8f24508a2e,24,39),(0xa33d734533d481ee854,24,48),(0x22ede20857c9ecc35ec,24,55),(0x3996df14f1dffc7113c,24,58),(0x13d1b0a34d157e6aa58,25,43),(0xc47759232480f9d29e,25,46),(0x4801eeda5f5c9fe5b0,25,51),(0x3c847a51d3ee26c3fb2,25,56),(0x7f0c1c7a1d84153326,26,46),(0x3de7157d0b346b45832,26,51),(0x16960d59785724f001c,26,52),(0x5943576c6013e381698,26,55),(0x83e8b23df94437d1fc,29,29),(0x3ed9b78b254555938,29,39),(0xbff528bca8d7b7be00,29,44),(0x1b1ae5f4b1a15293c78,29,46),(0x4b5d39ad7d07d8322ac,29,48),(0x1f297d8897afb77e62e,29,52),(0x13b893a84c213634a70,31,49),(0x3695cc87b76edb47fa,31,51),(0x50ea31fa1f56a909e6c,31,55),(0x2e44b7e1bb050029bae,31,57),(0x372dee59daecc46f4,32,39),(0x910daee092b6636a100,32,56),(0x4ab9660adca37c19aa,33,39),(0x775eec07e4c70046192,33,46),(0x5df19ee8ebfc888546,33,51),(0x64c6f000006892b9ec6,33,55),(0x1087aa49100b6c7eefb0,33,58),(0xdeb2214dbef5caa17a,36,38),(0x94e9f9b36724563940,36,42),(0xc4a8afd6ec9cd62f432,36,47),(0x2aad2d029756a4ba466,36,57),(0x462a6476c8afa71fb6,38,55),(0x129f9b238099d284d84,38,58),(0x47b7b47b8cda574a40,39,44),(0xa72daf2d12e08e13cd,39,45),(0x20cc1f4ab92e6a8595,39,46),(0xfdca2b04ab7132806,39,50),(0x56228fa0ab4372f979,39,52),(0x105478a5914ad08d893c,43,43),(0x6edf6e37b41e0e2c9fa,44,57),(0x5957bc1e34d0135840f,45,49),(0x193b43023228455733,46,52),(0x1ec91b618c80e7e11cd,47,47),(0x685c8d1247b54804e1c,49,52),(0xd34f51443c10a9eff6b,50,52),(0x2f0a9097948f4575b5a,53,58),(0x39032ca23409628dfef,54,58)]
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
theorem conclusion : AffineWireTree.Solves t17394 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17394

namespace W113Vega13.C00.N17396
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17396
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17396.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x28077,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x24d5f,0x1000110121100,[.raw 2 0x1fd775f 10 0x1390136012f06013202]⟩,⟨2,0x195e6,0x110201010001,[.raw 2 0x35fddfd 8 0x12f020139020904]⟩,⟨2,16770,0x110101010002,[.raw 2 0x35dddff 31 0x12f02193a19391e380a37053405331e31192e0127041a08120a030a01461b]⟩,⟨2,0x19e07,0x2100100111100,[.raw 2 0x37df55f 6 0x13702012b02]⟩,⟨2,76172,0x1001010101112,[.raw 2 0x1f77757 31 0x193a19391e380a37053405331e31192e0127041a08120a030a01461b012f02]⟩,⟨2,72401,0x1001010121110,[.raw 2 0x1f77757 8 0x136020104012f02]⟩,⟨2,24203,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,43082,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12e020c020a06013002]⟩,⟨2,8664,0x1011012000111,[.raw 2 0x1d77fd5 10 0x131012c012b06013002]⟩,⟨2,80537,0x111001020011,[.raw 2 0x357dff5 10 0x1320201390136012f06]⟩,⟨2,14998,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0x1dbe4,0x1110010001112,[.raw 2 0x15f7f57 21 0x13a0205390a38052f011d011b0118011401120a11]⟩,⟨2,16606,0x1101110002,[.raw 2 0x3f5d5ff 21 0x5390a38052f011d011b0118011401120a11013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17396.length) := [(24864,0,0),(49766,0,1),(49596,0,2),(49624,0,3),(49642,0,4),(49560,0,5),(49584,0,6),(49639,0,7),(49600,0,8),(49673,0,9),(49652,0,10),(49591,0,11),(49690,0,12),(25166,1,1),(49164,1,2),(48682,1,3),(49266,1,4),(50060,1,5),(49428,1,6),(49443,1,7),(50174,1,8),(49349,1,9),(50026,1,10),(49535,1,11),(48936,1,12),(24947,2,2),(50184,2,3),(49848,2,4),(49448,2,5),(49798,2,6),(49765,2,7),(49340,2,8),(49805,2,9),(49420,2,10),(49681,2,11),(49992,2,12),(0x110c48,2,57),(25371,3,3),(50196,3,4),(49202,3,5),(49924,3,6),(49863,3,7),(48939,3,8),(49948,3,9),(49166,3,10),(49693,3,11),(0x2d220,3,12),(0x19287b,3,36),(0x41fe0,3,47),(0xfd50f,3,48),(0x156d81,3,55),(41346,3,58),(24904,4,4),(49396,4,5),(49772,4,6),(49791,4,7),(49322,4,8),(49799,4,9),(49496,4,10),(49599,4,11),(50050,4,12),(24934,5,5),(49550,5,6),(49555,5,7),(50006,5,8),(49525,5,9),(49830,5,10),(49671,5,11),(49330,5,12),(24847,6,6),(49683,6,7),(49504,6,8),(49711,6,9),(49522,6,10),(49673,6,11),(49818,6,12),(24830,7,7),(49485,7,8),(49686,7,9),(49491,7,10),(49704,7,11),(49773,7,12),(0x83957,7,56),(0x2d3b4,7,57),(25083,8,8),(49429,8,9),(49918,8,10),(49663,8,11),(49146,8,12),(24817,9,9),(49601,9,10),(49586,9,11),(49747,9,12),(0x500d0,9,51),(24864,10,10),(49701,10,11),(49420,10,12),(0x30780,10,46),(24817,11,11),(49649,11,12),(25018,12,12),(0x11f994,12,49),(0x16d33f,12,51),(0x4794c,13,56),(0x7c221,14,56),(0xea03f,14,57),(163,17,57),(18459,18,51),(64556,18,53),(20245,19,56),(95358,20,46),(0x511d5,20,48),(0x5a387,21,57),(766,22,51),(32595,24,46),(0x5a1e5,24,48),(0x46f3e,24,51),(42708,24,56),(0x86a1d,24,57),(24843,25,56),(55617,26,51),(0x19a8d,26,57),(0xb7c9c,31,34),(2058,32,39),(0x67fc8,32,46),(0x63e82,32,48),(72255,32,58),(94358,33,43),(0x28787,33,58),(0xeacad,35,49),(0x145abd,35,56),(0x44086,36,46),(0x97891,36,58),(625,39,43),(55264,39,45),(59855,39,49),(278,39,53),(51138,39,54),(15483,40,56),(16227,42,56),(50005,43,43),(0x1df26,43,45),(0xbfeb7,43,49),(0x1443e5,43,51),(0x97aba,43,52),(0x102d4b,43,53),(0xf34cb,45,49),(0x87ce4,45,58),(96113,46,47),(0x31f30,46,51),(0x88472,46,53),(0x2ce3a,46,55),(0x9d904,47,48),(0x10dbfd,47,58),(20207,48,49),(0xeb6da,49,51),(0x5a9fc,49,58),(37561,50,57),(0x7b7cd,51,51),(0x3b5ff,51,54),(0x819d2,51,56),(0x190d10,54,57),(0x1d87c1,54,58),(0x95c98,55,56),(0x70aa9,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1305,![6,-34,5,12,-19,8,13,16,-3,-31,40,-34,-25]),(1431,![1,33,-19,-40,-18,17,-9,-8,25,-10,15,-1,-26])]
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
theorem conclusion : AffineWireTree.Solves t17396 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17396

namespace W113Vega13.C00.N17397
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17397
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17397.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x2078e,0x2100100111100,[.raw 2 0x37df55f 6 0x13702012b02]⟩,⟨2,0x1db4b,0x110101010002,[.raw 2 0x35dddff 12 0x12f02013901380131020b08]⟩,⟨2,24060,0x110101020001,[.raw 2 0x35ddffd 8 0x12f020136020104]⟩,⟨2,1251,0x1100100111200,[.raw 2 0x17df57f 10 0x13702013a0131012d06]⟩,⟨2,0x1a9e5,0x1001010121110,[.raw 2 0x1f77757 8 0x136020104012f02]⟩,⟨2,65680,0x1001010101112,[.raw 2 0x1f77757 12 0x13901380131020b08012f02]⟩,⟨2,26375,0x100101211000,[.raw 2 0x37ddd7f 10 0x13002012e020c020a06]⟩,⟨2,89033,0x1000110121100,[.raw 2 0x1fd775f 10 0x1390136012f06013202]⟩,⟨2,69054,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,2107,0x1011012000111,[.raw 2 0x1d77fd5 10 0x131012c012b06013002]⟩,⟨2,76291,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013702]⟩,⟨2,13658,0x111001020011,[.raw 2 0x357dff5 10 0x1320201390136012f06]⟩,⟨2,47686,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13a020c020306012d02]⟩,⟨2,10683,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602012f020104]⟩,⟨2,21607,0x2101110000,[.raw 2 0x3fdd5ff 8 0x13a020131020b04]⟩,⟨2,63517,0x1101210000,[.raw 2 0x3f5ddff 14 0x13a0201390131012f0223020b0a]⟩,⟨2,55778,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12e020c020a06013002]⟩,⟨2,42629,0x1102111000,[.raw 2 0x3f5f57f 10 0x13a020304012d020c04]⟩,⟨2,24872,0x11011000211,[.raw 2 0x3d75ff5 10 0x13a0131012d06013702]⟩,⟨2,2007,0x1110010201111,[.raw 2 0x15f7f55 14 0x1390131012f0223020b0a013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17397.length) := [(9698,0,0),(20054,0,1),(19567,0,2),(19296,0,3),(19961,0,4),(19224,0,5),(19487,0,6),(19566,0,7),(19571,0,8),(19758,0,9),(18952,0,10),(20101,0,11),(19625,0,12),(9238,1,1),(19367,1,2),(20118,1,3),(18791,1,4),(20015,1,5),(19837,1,6),(19488,1,7),(19754,1,8),(18708,1,9),(20838,1,10),(18333,1,11),(18675,1,12),(4841,1,43),(0x17db2d,1,57),(9749,2,2),(19541,2,3),(19538,2,4),(19650,2,5),(19548,2,6),(19405,2,7),(19435,2,8),(19673,2,9),(19587,2,10),(19514,2,11),(19666,2,12),(0x32371c,2,57),(0x1c68b8,3,3),(20005,3,4),(19254,3,5),(19377,3,6),(19600,3,7),(19425,3,8),(20004,3,9),(18798,3,10),(20239,3,11),(19983,3,12),(0x1ad312,3,51),(0x202355,3,55),(9573,4,4),(19897,4,5),(19736,4,6),(19305,4,7),(19612,4,8),(18983,4,9),(20453,4,10),(18640,4,11),(19086,4,12),(9706,5,5),(19359,5,6),(19433,5,7),(19293,5,8),(20076,5,9),(18899,5,10),(20157,5,11),(20199,5,12),(9715,6,6),(19717,6,7),(19560,6,8),(19661,6,9),(19209,6,10),(19830,6,11),(19624,6,12),(9898,7,7),(19876,7,8),(19190,7,9),(19746,7,10),(19415,7,11),(18973,7,12),(9911,8,8),(19369,8,9),(19378,8,10),(19698,8,11),(19206,8,12),(9618,9,9),(20492,9,10),(18643,9,11),(19461,9,12),(8954,10,10),(21081,10,11),(20355,10,12),(24851,10,57),(9051,11,11),(18814,11,12),(0x894a8,11,51),(0x1e6041,11,54),(9927,12,12),(0x2a898e,12,49),(0x2d4646,12,51),(0x5fdc4,12,57),(38558,13,51),(0x2f705,14,57),(0x30695,15,51),(0x54338,15,57),(61260,16,49),(50833,16,51),(0x4597d,18,35),(0x30fec,18,53),(0x5e236,20,57),(0x54969,22,51),(0xaf646,24,48),(28550,26,51),(0x81512,29,34),(0x40046,29,47),(54408,29,53),(0x4af66,31,34),(88548,32,48),(1233,33,39),(0x2b8f9,33,43),(0x2ce05,33,48),(0x4ec80,34,47),(0xa1ba2,34,51),(9558,35,39),(76652,35,46),(0x249c03,35,49),(0xc130f,35,58),(29544,39,45),(7868,39,53),(11377,39,54),(37916,39,56),(7365,40,51),(0x11c602,43,53),(0x10ab71,43,54),(0xc4f4b,43,58),(0x1587f7,45,49),(0x27927,46,47),(0x82748,46,54),(0x4c057,46,56),(0x87f92,46,58),(0x5f99e,47,48),(44473,48,48),(0x7a28f,48,55),(0x44847,48,58),(0x33743,49,49),(0x61f67,49,51),(0xa2fae,49,52),(0x3f63f,49,53),(0x389a6,49,54),(0x7f274,49,57),(0x6d7e2,50,57),(25818,51,51),(0x46507,51,54),(0x129cee,52,56),(4222,52,57),(0x10a16f,54,57),(0xb5fb1,55,55),(0x38cd5,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1402,![14,-33,-1,19,-23,17,8,-6,3,-22,40,-38,-18]),(654,![5,14,-11,-5,-1,-20,6,28,26,-20,-3,5,-40])]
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
theorem conclusion : AffineWireTree.Solves t17397 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17397

namespace W113Vega13.C00.N17399
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17399
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17399.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,4728,0x1001010121110,[.raw 2 0x1f77757 8 0x136020104012f02]⟩,⟨2,0x297ce,0x1001010101112,[.raw 2 0x1f77757 12 0x1310130012e020c08012f02]⟩,⟨2,40845,0x2100100111100,[.raw 2 0x37df55f 6 0x13702012b02]⟩,⟨2,0x1c69b,0x110101020001,[.raw 2 0x35ddffd 8 0x12f020136020104]⟩,⟨2,0x2c33d,0x100102111000,[.raw 2 0x37df57f 10 0x130020131012c012b06]⟩,⟨2,0x1c050,0x110101020011,[.raw 2 0x35ddff5 8 0x132022404013602]⟩,⟨2,7587,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013702]⟩,⟨2,0x1d139,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201310130012c06]⟩,⟨2,45084,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13102013002]⟩,⟨2,18684,0x1011010200111,[.raw 2 0x1d77fd5 12 0x131012c012b022208013002]⟩,⟨2,11853,0x1011012000111,[.raw 2 0x1d77fd5 10 0x131012c012b06013002]⟩,⟨2,87027,0x1001120111000,[.raw 2 0x1f5f57f 30 0x693914381933052b01276e24021f141d161806170a140c12019619012d02]⟩,⟨2,34310,0x1000110121100,[.raw 2 0x1fd775f 8 0x136022404013202]⟩,⟨2,48651,0x1110120001110,[.raw 2 0x15dff57 8 0x138020133020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17399.length) := [(4404,0,0),(10473,0,1),(10741,0,2),(8629,0,3),(9194,0,4),(9718,0,5),(10719,0,6),(9178,0,7),(10462,0,8),(10261,0,9),(9552,0,10),(9655,0,11),(10707,0,12),(5404,1,1),(10732,1,2),(9690,1,3),(8223,1,4),(8451,1,5),(10438,1,6),(10137,1,7),(9913,1,8),(9094,1,9),(11093,1,10),(10252,1,11),(9758,1,12),(5342,2,2),(10214,2,3),(8905,2,4),(8831,2,5),(10852,2,6),(9991,2,7),(9340,2,8),(8851,2,9),(9821,2,10),(10018,2,11),(10323,2,12),(0x6ee24,2,46),(4529,3,3),(10331,3,4),(10719,3,5),(10756,3,6),(8941,3,7),(9996,3,8),(10433,3,9),(8095,3,10),(8942,3,11),(11133,3,12),(0x364f5,3,45),(0x68fb4,3,46),(0x18b6e3,3,55),(0xbf1c6,3,57),(5582,4,4),(11341,4,5),(9008,4,6),(9534,4,7),(9413,4,8),(10236,4,9),(8562,4,10),(9117,4,11),(9514,4,12),(5516,5,5),(9016,5,6),(9712,5,7),(9045,5,8),(9981,5,9),(8382,5,10),(9293,5,11),(9702,5,12),(5293,6,6),(9919,6,7),(9080,6,8),(8860,6,9),(9615,6,10),(10350,6,11),(10193,6,12),(0x17fcb0,6,46),(4769,7,7),(10320,7,8),(10207,7,9),(10008,7,10),(9725,7,11),(9997,7,12),(4823,8,8),(9510,8,9),(10971,8,10),(10216,8,11),(9000,8,12),(4775,9,9),(10058,9,10),(9869,9,11),(8842,9,12),(5926,10,10),(10343,10,11),(9219,10,12),(4743,11,11),(10082,11,12),(4894,12,12),(0x25cd7,12,24),(0x4fefd,12,33),(0x2086f6,12,52),(0x194156,12,57),(84117,14,49),(0x23378,14,56),(0x599fa,16,49),(0x2fb70,17,56),(0x369a0,17,57),(77124,18,53),(0x4fadc,18,57),(0x445a0,20,36),(0x3c474,20,46),(0x27cab,22,57),(44059,23,57),(3062,24,39),(0x36c46,24,55),(0x5366c,24,57),(17459,29,29),(0x388f2,29,43),(0x1edaa,29,47),(0x1fab3,31,34),(0x85786,31,57),(0x14aacb,32,36),(2475,32,46),(0xe17a8,32,48),(73916,33,43),(0xf262c,34,48),(0xbe842,35,36),(0x90b48,35,46),(0x10676d,35,49),(29804,36,39),(0xa5623,36,46),(0x263ec9,36,49),(0x43276,36,53),(0x646bf,36,54),(0x9e9d5,36,56),(0xa7aa2,36,57),(528,39,44),(309,39,46),(11916,39,48),(4662,39,56),(0x86748,43,44),(0xa74af,43,45),(0x932e5,43,51),(47313,43,52),(0x97281,43,57),(0x239b2,44,46),(12678,44,49),(0x20de5,44,56),(0x128272,45,49),(0x3414e,46,53),(0x11419b,46,54),(0xcc358,46,55),(0x30100,47,53),(0xb2695,47,56),(0xa036d,48,49),(0x5fa29,48,51),(0x25df8,48,55),(0x75610,48,56),(0x4686f,49,57),(0x2010b,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(37294,![4,-2,-1,3,-2,3,-1,-1,-3,-3,4,-1,-1]),(11607,![0,1,4,2,-1,0,4,-1,-2,-1,-4,0,4]),(469,![4,8,40,24,-8,4,36,-11,-20,-14,-38,1,35]),(58457,![1,4,-1,-1,3,-2,-2,0,0,1,-3,4,1]),(17,![6,40,-12,-8,35,-22,-18,1,-3,11,-27,38,7]),(310,![39,-11,-17,40,1,-11,-23,22,-22,-25,18,14,-31]),(1205,![10,1,-40,-30,10,-6,0,10,18,3,13,-22,-12]),(736,![8,-1,-3,4,5,-15,-3,12,-24,9,9,-20,40]),(1541,![12,36,22,-17,-40,-39,17,6,12,-11,38,16,0])]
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
theorem conclusion : AffineWireTree.Solves t17399 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17399

namespace W113Vega13.C00.N17401
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17401
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17401.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,58956,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,96018,0x2100100111100,[.raw 2 0x37df55f 6 0x13702012b02]⟩,⟨2,38270,0x1001010121110,[.raw 2 0x1f77757 8 0x136020104012f02]⟩,⟨2,95794,0x110201010001,[.raw 2 0x35fddfd 14 0x12f02013a01380130012e012b0a]⟩,⟨2,91548,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x1baa3,0x110101020001,[.raw 2 0x35ddffd 8 0x12f020136020104]⟩,⟨2,11209,0x1001010121100,[.raw 2 0x1f7775f 8 0x13602012f020104]⟩,⟨2,5040,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,41614,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,2048,0x110101000211,[.raw 2 0x35ddff5 6 0x13902013602]⟩,⟨2,33125,0x1000110121100,[.raw 2 0x1fd775f 8 0x136022404013202]⟩,⟨2,663,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13a02012d02]⟩,⟨2,0x213e4,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13a0130012b06012d02]⟩,⟨2,95458,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,44202,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12e020c020a06013002]⟩,⟨2,26326,0x1011012000111,[.raw 2 0x1d77fd5 10 0x131012c012b06013002]⟩,⟨2,51501,0x110101001112,[.raw 2 0x35ddf57 10 0x1390203040133020c04]⟩,⟨2,57242,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013a0130012b06]⟩,⟨2,1509,0x1110010201110,[.raw 2 0x15f7f57 16 0x138022304013a0130012f012e012b0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17401.length) := [(2440,0,0),(5007,0,1),(5895,0,2),(7115,0,3),(6834,0,4),(6709,0,5),(6742,0,6),(5034,0,7),(7274,0,8),(5121,0,9),(5508,0,10),(6812,0,11),(6004,0,12),(2757,1,1),(5546,1,2),(7042,1,3),(6497,1,4),(6893,1,5),(6647,1,6),(5679,1,7),(7364,1,8),(4900,1,9),(5631,1,10),(6143,1,11),(5801,1,12),(15571,1,39),(0x12fd73,1,46),(2815,2,2),(6512,2,3),(6865,2,4),(6113,2,5),(5995,2,6),(5669,2,7),(6713,2,8),(5371,2,9),(6065,2,10),(7139,2,11),(5417,2,12),(2580,3,3),(5427,3,4),(5470,3,5),(5637,3,6),(6943,3,7),(4972,3,8),(7097,3,9),(6537,3,10),(5525,3,11),(6335,3,12),(0x2ddd5,3,51),(0x207431,3,55),(2633,4,4),(5821,4,5),(5758,4,6),(6464,4,7),(4877,4,8),(7230,4,9),(6604,4,10),(5308,4,11),(6992,4,12),(2827,5,5),(5735,5,6),(6844,5,7),(5490,5,8),(6713,5,9),(6208,5,10),(5811,5,11),(6085,5,12),(2906,6,6),(6718,6,7),(5735,6,8),(6344,6,9),(6422,6,10),(5870,6,11),(5736,6,12),(2862,7,7),(7237,7,8),(5109,7,9),(5486,7,10),(5996,7,11),(5936,7,12),(2360,8,8),(7344,8,9),(6662,8,10),(4837,8,11),(6546,8,12),(2457,9,9),(5666,9,10),(7222,9,11),(5603,9,12),(2867,10,10),(6764,10,11),(5946,10,12),(2777,11,11),(7064,11,12),(2756,12,12),(0xde5e9,12,49),(0x132b75,12,51),(0x498ee,12,58),(5032,16,29),(0xa8f0b,18,35),(0x5b73a,18,51),(0x89ae0,18,53),(20941,20,43),(0x61490,24,34),(0x61f30,24,56),(1883,29,39),(0x1c129,29,45),(60368,29,47),(0x1a716,29,57),(0x1af9f,30,56),(43723,31,56),(0x7af31,32,36),(23387,32,43),(0x50f55,32,46),(0x89549,32,48),(0x4d409,32,56),(0x38172,33,56),(8565,34,51),(0x33312,34,58),(0x13c596,35,36),(0x1df124,35,49),(0x77ec5,35,58),(0x1ad305,36,50),(0x889b2,36,51),(66050,36,53),(0x2e534,36,54),(0x154b56,36,56),(16611,38,48),(4436,39,46),(2407,39,49),(11728,39,56),(26622,39,57),(0x4d99d,43,50),(0x18a1d9,43,51),(0x11ed36,43,53),(0x1429bc,43,54),(0xcfc4b,44,46),(0x22afd,45,46),(0x519d7,45,56),(0x8626e,46,50),(0x8ca0b,46,51),(0x7f474,46,53),(0x1f43d7,46,54),(0x43ae0,46,56),(0x2e2a1,47,48),(0x1d7ff,47,57),(0xcebae,48,50),(0x100932,48,51),(0x3922b,48,53),(0xaf4fd,48,54),(0x3e7ac,48,56),(0x25519d,48,58),(0x612ff,49,55),(0x50a57,52,56),(0xc4d9d,54,56),(0x64c9c,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(834,![20,-25,-8,15,-27,22,-2,1,5,-28,40,-31,-16]),(16036,![4,-2,2,4,1,-3,1,2,-4,-1,-2,2,-1]),(49359,![1,3,-1,2,4,-1,-1,1,-2,-1,-4,0,3]),(766,![28,7,-22,-12,18,-23,-23,13,-1,-7,13,35,-40]),(620,![33,29,19,-30,-29,-18,-13,25,-40,36,17,-26,15]),(2076,![25,-3,0,0,-14,-12,8,3,6,-19,22,1,-40]),(908,![14,-22,12,-5,18,-16,-14,-24,-16,13,12,40,2])]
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
theorem conclusion : AffineWireTree.Solves t17401 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17401

namespace W113Vega13.C00.N17402
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17402
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17402.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1c6fe8a62b01c4ffa,0x1011012000111,[.raw 2 0x1d77fd5 10 0x131012c012b06013002]⟩,⟨2,0x46fc18a7a356b68d6,0x110101020001,[.raw 2 0x35ddffd 8 0x12f020136020104]⟩,⟨2,0x11a452cf0aefdccea,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12e020c020a06013002]⟩,⟨2,0x24e9dda693a14c618,0x110101000211,[.raw 2 0x35ddff5 6 0x13902013602]⟩,⟨2,0x180733b0cb53d5964,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x69d0402250d0c62e,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0xee80fcb82927e4c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x13702013a020904]⟩,⟨2,0x103488eb96abe8738,0x2100100111100,[.raw 2 0x37df55f 6 0x13702012b02]⟩,⟨2,0x5a97d0caed979578,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x935741bbe747f338,0x100101211000,[.raw 2 0x37ddd7f 10 0x13002012e020c020a06]⟩,⟨2,0x21742f86c0f8a6904,0x111001020011,[.raw 2 0x357dff5 8 0x132020136022404]⟩,⟨2,0x26882deb5776e9ba6,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x15567567e510a9ef0,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13102013002]⟩,⟨2,0x1157e0f536dd05f7a,0x1011010001211,[.raw 2 0x1d77f75 6 0x13102012c02]⟩,⟨2,0x77b26ad40308968,0x1011010001112,[.raw 2 0x1d77f57 12 0x131020130012f012e020c08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17402.length) := [(0x15c02632bae35da3d2,3,50),(0x39a312a64f0c834f50,3,55),(0x50f5cd7bf062a79a8,13,58),(0x49994509617c7fbca,14,43),(0x13b70620c6861f7f0,14,52),(0x369b771e951da1670,14,53),(0x4baa16803905f62c8,14,55),(0xa82f5dc7cebc4668a,14,56),(0x4f1962ca49c8b9e04,15,58),(0x8d7be5d09c49d782,16,58),(0xe7af89ed178ea2e4,18,35),(0x5700d91d6d5de2f40,18,43),(0x35d338a7a4cc97748,18,49),(0x1b9d52d65f8a91dc2,18,50),(0x62ffacadcf21585b8,18,51),(0x80fb4aecac4b3e660,18,53),(0x3f2c7c445da725c70,18,54),(0x1464d9f2e9fc92910,20,57),(0xb778cfc316ab5d18,22,22),(0x3b42a95a18f862ec0,22,49),(0x1084d321aa5953efd4,22,58),(0x3a78db4ab8c4edb8,24,39),(0x11425c4000dc7a38d0,24,56),(0xfe9b904a2326ca30,26,49),(0x507b47aec90f7bc38,26,55),(0x148a8252adae5a51c,29,29),(0x45e3041e922d12a7e,29,52),(0x37fc86cef89b25b52,29,56),(0x1959660e6a6ad3782,29,58),(0x1ae67b7b9991f605e0,32,36),(0x123445ce14efdfcc,33,39),(0xd710f92d1404789a2,33,58),(0x5ffaf4730c587e1e,34,57),(0x180cbab9a72f83132c,35,36),(0x19bd4b2da665284352,35,49),(0x39aa92f97e9964d2a4,35,57),(0x1b9bdbbb24ee1dcde,36,39),(0x375f3254e38bae00ba,36,47),(0x140229724c1e72346a,36,50),(0x385a26a198c559d5e,36,51),(0x251a05de1b86519c,38,48),(0x14e4e71c79d01d5f,39,44),(0x54e99a7c111fe684,39,47),(0x1d7c37a780a7e97ca,39,48),(0xc6a11a59f2d64b1e,39,52),(0xda731c935be04846,39,57),(0x9d30042e0003219,40,49),(0x8371a23da3c70f2e,40,58),(0x5ed0ccb2166064b93,43,43),(0x25587ce68c68bf3512,43,46),(0xf0f72394924b93336,43,51),(0x6e6f8909e309dd083,43,57),(0xdd7e692f199cefd85,46,46),(0x13bedcd78f6f7858c2,46,50),(0x7bb46d742bc4a96bc,46,52),(0x65ed587153eb9a6da,46,53),(0x25092b036b853ce9d7,46,54),(0x1e4cec1472e198f589,46,55),(0xac58c92da0f2485e1,46,56),(0x8f9e68ca1df4ca5a3,47,47),(0x66c3bb51cd954626d,47,49),(0x179216e1b7fee84f0b,48,50),(0xfb428bc8988e0bd97,48,51),(0x1ab8184edec66547dd,48,54),(0xce841764cc85328e0,48,55),(0xc886a3df82da5378e,49,53),(0xafd0c57eaef9e00ac,50,57),(0x35ddb4c324bafaedc,50,58),(0x4003a434e5b5ccee5,51,51),(0x18e7df4c216658648f,52,52),(0x1ffbede85c121a6f8e,52,55),(0x941d8931984775368,52,56),(0x250758628e09351c8,53,58),(0x1711e55c408080ad10,55,55),(0x5e2cb0532232b523d,55,58),(0x822bde76a55b34608,56,57),(0x31f639dc19f2c0932,57,57)]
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
theorem conclusion : AffineWireTree.Solves t17402 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17402

namespace W113Vega13.C00.N17403
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17403
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17403.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x54950,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020130020204]⟩,⟨2,0x4d9af,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201310130012e020c08]⟩,⟨2,88724,0x110201000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,25776,0x100102111100,[.raw 2 0x37df55f 8 0x130020204012b02]⟩,⟨2,37114,0x1001010110002,[.raw 2 0x1f775ff 14 0x133020c04013601310130020208]⟩,⟨2,0x1d2c1,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,64578,0x100101211000,[.raw 2 0x37ddd7f 10 0x13002012b0222020206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17403.length) := [(27825,0,0),(55403,0,1),(54201,0,2),(54657,0,3),(55565,0,4),(55097,0,5),(54244,0,6),(54094,0,7),(54070,0,8),(54210,0,9),(54348,0,10),(54841,0,11),(55191,0,12),(27147,1,1),(55944,1,2),(55662,1,3),(54896,1,4),(54550,1,5),(54957,1,6),(54341,1,7),(53857,1,8),(55259,1,9),(54743,1,10),(55174,1,11),(54170,1,12),(27599,2,2),(53540,2,3),(54756,2,4),(55134,2,5),(54657,2,6),(53539,2,7),(55503,2,8),(54439,2,9),(54283,2,10),(54300,2,11),(55014,2,12),(0xb5573,2,48),(27722,3,3),(54464,3,4),(55690,3,5),(54343,3,6),(55019,3,7),(53893,3,8),(54325,3,9),(54845,3,10),(55502,3,11),(0x738e6,3,12),(0x57615,3,44),(27864,4,4),(54766,4,5),(54369,4,6),(54013,4,7),(54431,4,8),(54435,4,9),(54279,4,10),(54516,4,11),(54722,4,12),(0x7f305,4,48),(27442,5,5),(54755,5,6),(54701,5,7),(53901,5,8),(54999,5,9),(54801,5,10),(55282,5,11),(54762,5,12),(27411,6,6),(54876,6,7),(55290,6,8),(54714,6,9),(54828,6,10),(54539,6,11),(54817,6,12),(28102,7,7),(55016,7,8),(54718,7,9),(55332,7,10),(54937,7,11),(55091,7,12),(28038,8,8),(55172,8,9),(54912,8,10),(53975,8,11),(53709,8,12),(27263,9,9),(54744,9,10),(54659,9,11),(55125,9,12),(0xa63be,9,45),(27495,10,10),(54861,10,11),(54961,10,12),(27670,11,11),(0x7a9c04,11,12),(0x9eb4c,11,24),(85790,11,32),(0x26ed8,11,35),(0x2bab7,11,43),(0xcf6a4,11,49),(0x121bc5,11,50),(0x1127b2,11,52),(0x4a93d,11,53),(27338,12,12),(69927,12,39),(0x10ba60,12,49),(0x416036,12,51),(0x2ee36a,12,52),(0x203292,12,53),(58495,14,43),(0x2d6df,14,50),(17968,15,24),(0x3a294,15,54),(5955,16,39),(0x2bc77,16,43),(62541,16,49),(0x66d74,16,51),(64946,17,45),(0x262fc,24,35),(10932,24,38),(1987,24,39),(0x55991,24,47),(0x239c4,24,48),(0x65b26,24,50),(0x3a2ec,24,51),(0x41c5b,24,53),(0x3fc5b,26,48),(0x1a4bb,26,49),(42847,29,54),(0x19216,32,45),(0xb2b2c,32,48),(0xa58cd,32,54),(67040,33,54),(0x17577a,34,45),(0x1489d1,34,48),(0xae69c,34,49),(0x862e0,35,45),(0x166d38,35,46),(0xa0221,35,48),(0x1fee75,35,49),(78703,36,39),(0xc1277,36,50),(25305,38,46),(653,39,39),(14238,39,45),(32940,39,51),(55571,43,51),(0xd36c5,43,52),(0x4fd23,44,48),(31768,44,54),(0x2048eb,45,49),(0x46414,45,50),(0x16ed90,45,54),(0xa1329,46,47),(0x17125a,46,50),(0x336ba,46,53),(0x17986a,47,54),(0x39367c,48,50),(0x2a47b,48,53),(0x12086f,49,51),(0x194f74,49,53),(0x6f560,50,52),(0x6e789,50,54),(0xa4bae,51,51),(0xcc010,51,52),(72897,51,53),(0x17914c,51,54),(20690,52,53),(0x1e8f43,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x18dc9,![1,2,3,0,1,1,0,-4,-1,0,-2,0,0]),(643,![13,20,29,-3,15,9,-5,-40,-12,-1,-15,1,0]),(0x1e279,![1,-1,1,0,-1,2,-1,0,-1,-4,3,-2,-1]),(601,![16,8,-20,37,2,18,-10,8,-40,-4,3,26,23]),(377,![19,-40,32,28,7,-20,10,7,-17,21,5,5,-30])]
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
theorem conclusion : AffineWireTree.Solves t17403 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17403

namespace W113Vega13.C00.N17405
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17405
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17405.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x77265,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201310130012e020c08]⟩,⟨2,37087,0x1001010101112,[.raw 2 0x1f77757 12 0x1310130012e020c08012f02]⟩,⟨2,0x3ff8e,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020130020204]⟩,⟨2,0x19a5b,0x100102111100,[.raw 2 0x37df55f 8 0x130020204012b02]⟩,⟨2,68290,0x111001010012,[.raw 2 0x357ddf7 14 0x132020135013101300224020c0a]⟩,⟨2,39506,0x1101001011012,[.raw 2 0x177dd77 10 0x1360201350224020a06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17405.length) := [(2618,0,0),(5825,0,1),(6310,0,2),(4874,0,3),(6197,0,4),(5512,0,5),(7056,0,6),(5812,0,7),(7912,0,8),(6429,0,9),(6161,0,10),(6161,0,11),(5634,0,12),(2838,1,1),(6080,1,2),(5469,1,3),(6410,1,4),(5497,1,5),(6614,1,6),(5853,1,7),(7221,1,8),(6380,1,9),(6253,1,10),(6173,1,11),(0x4f03b9,1,12),(0x1a7b9,1,14),(20827,1,38),(0x1bb83e,1,44),(0x1c5e4a,1,48),(2443,2,2),(6248,2,3),(5483,2,4),(6271,2,5),(6185,2,6),(7309,2,7),(5721,2,8),(6373,2,9),(6553,2,10),(4745,2,11),(6358,2,12),(2023,3,3),(5985,3,4),(5575,3,5),(7571,3,6),(5417,3,7),(8875,3,8),(6215,3,9),(6551,3,10),(5915,3,11),(5142,3,12),(0xcde62,3,16),(2759,4,4),(6552,4,5),(6452,4,6),(6500,4,7),(5614,4,8),(5940,4,9),(6352,4,10),(5704,4,11),(6272,4,12),(50248,4,39),(0x167978,4,53),(0x38bb8,4,54),(2517,5,5),(6278,5,6),(6217,5,7),(7680,5,8),(6849,5,9),(6270,5,10),(6450,5,11),(5927,5,12),(2640,6,6),(6361,6,7),(4434,6,8),(6179,6,9),(5706,6,10),(5954,6,11),(6700,6,12),(2263,7,7),(7021,7,8),(5427,7,9),(6168,7,10),(7520,7,11),(5332,7,12),(917,8,8),(5443,8,9),(5840,8,10),(5762,8,11),(7358,8,12),(2693,9,9),(6190,9,10),(6410,9,11),(5920,9,12),(2821,10,10),(6088,10,11),(6371,10,12),(2583,11,11),(6795,11,12),(0xf97a5,11,52),(2672,12,12),(44819,12,31),(0x150f50,12,48),(0xe0336,13,36),(0x9c7ff,13,53),(0x85d07,13,54),(0x2c904,14,52),(0x9079c,15,36),(8187,15,39),(21548,16,24),(39105,16,32),(0x24b74,16,35),(0x2e0e1,16,43),(0x320ba,16,45),(0x18968,16,49),(44447,16,52),(74857,20,45),(21033,24,44),(0x33ac5,24,46),(0x5d407,24,48),(0x23f6a,24,53),(0x8d85f,24,54),(8818,29,29),(0x1aa3a,29,44),(0x1f35d,29,45),(0x217ed,29,47),(0x4392b,29,52),(5237,31,32),(0x3f813,31,44),(83967,31,47),(0x4d987,31,50),(0x95be1,32,36),(12348,32,39),(0x9fb32,32,48),(0x138cbb,32,53),(0x802d0,32,54),(0x95826,33,48),(0x2028e4,34,45),(19111,35,39),(0x26e7d9,35,53),(0x24346c,35,54),(0x1b09f,36,38),(0x283301,36,47),(0x306799,36,50),(2831,39,45),(20569,39,47),(46009,39,50),(2722,39,52),(0xc5742,43,45),(0x5d52f,44,48),(92897,44,51),(0x1de327,45,49),(90046,45,54),(0xcd45f,48,49),(0x1b3fac,48,50),(0x2f679,49,53),(0xb21bd,49,54),(91505,50,53),(0x3dea6,50,54),(0x45079,51,52),(0x67955,51,54),(0x5e333,52,52),(0x54322,52,53),(0x4273a,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(317,![13,3,22,40,19,-16,-18,-6,-23,9,-10,18,6]),(946,![6,14,40,29,-3,6,10,-32,-18,-10,-2,-11,-17]),(270,![40,2,-24,21,10,-3,-24,4,-40,-7,10,6,11]),(44894,![1,0,0,-1,0,-4,3,-2,-1,3,2,3,0]),(497,![8,-2,0,-8,0,-40,30,-20,-7,25,20,32,1]),(144,![16,-40,-10,-8,39,4,-1,-26,13,-10,-18,5,-32]),(497,![14,12,12,20,-12,27,-1,-17,-40,-24,1,2,0]),(57609,![2,-1,3,0,4,-1,-1,-3,0,1,-4,3,-2]),(1401,![10,0,-6,9,12,-3,-17,22,-17,14,-24,-16,40]),(970,![7,19,40,24,7,18,-16,-24,-25,-12,-17,12,-4]),(705,![11,11,-25,25,-14,14,-15,37,-40,7,-2,-24,18]),(238,![39,8,-23,2,38,-40,20,-21,-24,19,-12,14,15])]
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
theorem conclusion : AffineWireTree.Solves t17405 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17405

namespace W113Vega13.C00.N17408
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17408
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17408.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,604,0x1001010121110,[.raw 2 0x1f77757 8 0x138020104012f02]⟩,⟨2,0x36b0c,0x110101020001,[.raw 2 0x35ddffd 8 0x12f020138020104]⟩,⟨2,28790,0x110101020011,[.raw 2 0x35ddff5 8 0x12f020104013802]⟩,⟨2,28834,0x110101011002,[.raw 2 0x35ddd7f 12 0x1310130012f06012e020c04]⟩,⟨2,77713,0x121001010011,[.raw 2 0x377ddf5 12 0x13202013601310130020c08]⟩,⟨2,0x2b900,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201310130012c06]⟩,⟨2,25374,0x1001010100112,[.raw 2 0x1f777d7 12 0x12e020c0401310130012f06]⟩,⟨2,81155,0x1001010101112,[.raw 2 0x1f77757 12 0x1310130012e020c08012f02]⟩,⟨2,0x1f5d6,0x1001010121100,[.raw 2 0x1f7775f 8 0x13802012f020104]⟩,⟨2,0x1c748,0x1020110101100,[.raw 2 0x1fd775f 12 0x13601310130020c08013202]⟩,⟨2,3300,0x1000110121100,[.raw 2 0x1fd775f 8 0x138022404013202]⟩,⟨2,68670,0x100101112000,[.raw 2 0x37dd5ff 6 0x13002013102]⟩,⟨2,38095,0x100102111000,[.raw 2 0x37df57f 10 0x130020131012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17408.length) := [(4066,0,0),(9187,0,1),(8956,0,2),(8962,0,3),(8137,0,4),(8845,0,5),(8781,0,6),(8722,0,7),(8907,0,8),(8440,0,9),(9007,0,10),(9052,0,11),(9184,0,12),(3830,1,1),(8859,1,2),(8117,1,3),(9162,1,4),(8327,1,5),(8758,1,6),(8610,1,7),(8296,1,8),(9248,1,9),(8472,1,10),(0x15f38b,1,11),(7616,1,12),(0xfef7e,1,17),(0x105bdf,1,49),(0x15df51,1,53),(4945,2,2),(9038,2,3),(8835,2,4),(8867,2,5),(8912,2,6),(8241,2,7),(8243,2,8),(8061,2,9),(8375,2,10),(8802,2,11),(9051,2,12),(4216,3,3),(8985,3,4),(8399,3,5),(8790,3,6),(8503,3,7),(8403,3,8),(8877,3,9),(8683,3,10),(8702,3,11),(8049,3,12),(0x100942,3,48),(0x1a2e7a,3,56),(4066,4,4),(8957,4,5),(8756,4,6),(8773,4,7),(8957,4,8),(8473,4,9),(8884,4,10),(8919,4,11),(9195,4,12),(4026,5,5),(8745,5,6),(8416,5,7),(8594,5,8),(8667,5,9),(9295,5,10),(9250,5,11),(8159,5,12),(4356,6,6),(8618,6,7),(8577,6,8),(8578,6,9),(8552,6,10),(8651,6,11),(8828,6,12),(4353,7,7),(8842,7,8),(8753,7,9),(9014,7,10),(8845,7,11),(8496,7,12),(4323,8,8),(9064,8,9),(8472,8,10),(8359,8,11),(8235,8,12),(4219,9,9),(9116,9,10),(8967,9,11),(9207,9,12),(3764,10,10),(7625,10,11),(8702,10,12),(3866,11,11),(0x221bed,11,12),(0x4918a,11,35),(5950,11,39),(0xe69b2,11,43),(0x23d957,11,48),(0x15d8f7,11,52),(3733,12,12),(39978,12,24),(93575,12,39),(0xc4694,12,52),(0x17cdb9,12,53),(0x189672,12,55),(0x5b3151,12,56),(11829,13,53),(4543,14,39),(95750,14,53),(15596,16,17),(52331,16,33),(4754,16,39),(86845,16,43),(0x90d64,16,49),(0x42904,16,53),(13229,17,46),(0x422e8,20,53),(18797,29,34),(12872,29,35),(0x70ee0,29,43),(0x2cedd,29,48),(0x2da5f,29,50),(0x212d8,29,51),(88542,29,54),(0x4293d,31,35),(0x8b89e,32,48),(6164,32,53),(0x72a67,34,36),(0x68421b,35,36),(0x23440b,35,53),(0x13dfb3,35,55),(47665,36,39),(0xa978e,36,54),(76,39,39),(1906,39,44),(54885,39,48),(42311,39,52),(26329,39,53),(40451,39,54),(0x1b13c,43,55),(0x24146,44,49),(0x1ce80,44,53),(0xf70f1,45,49),(0xf03d7,46,50),(0x23e9f4,46,56),(0x7899c,47,55),(0x12e0da,48,49),(0x8d4b2,48,50),(15638,48,54),(0x12a3b5,48,56),(0x6274c,49,52),(0x1080b3,49,55),(87676,50,53),(0x4b0ff,50,55),(0x74160,51,55),(0x83974,52,52),(0x73ef6,52,56),(0xfdb32,53,56),(0x7e40c,54,55),(5870,55,55),(0x5c493,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1307,![6,0,40,8,3,3,9,-14,-14,-14,-7,5,4]),(501,![10,-9,-2,-15,-31,21,14,-21,14,-31,30,-40,-15]),(1397,![3,7,-4,11,-2,31,-4,11,-4,4,-40,-34,18]),(9423,![2,-4,0,3,2,-2,-3,1,2,-3,1,-2,2]),(1626,![17,-39,8,-21,16,-7,2,1,-16,25,-16,-19,-40])]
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
theorem conclusion : AffineWireTree.Solves t17408 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17408

namespace W113Vega13.C00.N17409
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17409
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17409.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x16bd467b6b0c214f5a2ee,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201310130012e020c08]⟩,⟨2,0x3ae02a19532ba734b5d6,0x110101011002,[.raw 2 0x35ddd7f 12 0x1310130012f06012e020c04]⟩,⟨2,0x434598ad45fee4ff15a2,0x110101000012,[.raw 2 0x35ddff7 25 0x138021e371e3505313c2f01260a232e1a0e180a160c117815]⟩,⟨2,0x1e595a4e2a8eae891c13c,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0xb267805e1a74ba2f04c0,0x121001010011,[.raw 2 0x377ddf5 12 0x13202013601310130020c08]⟩,⟨2,0x5036279f5458e9066ece,0x1121001010011,[.raw 2 0x177ddf5 12 0x132020c0401360131013006]⟩,⟨2,0x18f6d4985162f3366f2ee,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201310130012c06]⟩,⟨2,0x52ca4f8ed59180be2d0c,0x1001021010011,[.raw 2 0x1f7ddf5 12 0x13402013601310130020b08]⟩,⟨2,0x3631d28ef5915a63a866,0x1001010110002,[.raw 2 0x1f775ff 14 0x133020c04013802310130012c08]⟩,⟨2,0x7523afd2875beae47ea,0x1001010111002,[.raw 2 0x1f7757f 16 0x13301310130020c0801380131012c06]⟩,⟨2,0x86d766a33e208fe11562,0x1001010111102,[.raw 2 0x1f7755f 25 0x1e371e3505313c2f01260a232e1a0e180a160c117815013802]⟩,⟨2,0x3f40f9903183902489ee,0x20110101100,[.raw 2 0x3fd775f 12 0x13601310130060132020c04]⟩,⟨2,0x2cf34e817df453795a8c,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13102013002]⟩,⟨2,0xe03c288d8b78323710e,0x1001010100112,[.raw 2 0x1f777d7 12 0x12e020c0401310130012f06]⟩,⟨2,0x157539446d5fa835849a,0x110101211000,[.raw 2 0x35ddd7f 10 0x130020a04012e020c04]⟩,⟨2,0x2dc60ecbae99156c697c,0x1101001210001,[.raw 2 0x177ddfd 18 0x13501320130040c08013601310130020108]⟩,⟨2,0xc46ff766a59678de64a4,0x100101211000,[.raw 2 0x37ddd7f 19 0x130020a360532021a04160213020e0a0c0f0f]⟩,⟨2,0x474fa0dfcfcf81e637c8,0x100101112000,[.raw 2 0x37dd5ff 6 0x13002013102]⟩,⟨2,0x5041e3b0dae23941c4c8,0x1000110101102,[.raw 2 0x1fd775f 14 0x135013101300224020c0a013202]⟩,⟨2,0xbc8f624d2bb6254eb3e,0x1100101211000,[.raw 2 0x17ddd7f 19 0x130020c0405360a2e0220021d0416020d0f0d]⟩,⟨2,0x184052ba4833eed637c2,0x111001010012,[.raw 2 0x357ddf7 14 0x132020135013101300224020c0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17409.length) := [(0x60e85783c5c7dde1f8e0,1,39),(0x11dee93d514f8a0a3ed40,11,33),(0x68dd44016883d1919284,13,13),(0xc738408cf7f6a292588,13,14),(0x47cf7d1e663a1e5ad19c,13,17),(0x758218834cf4a6fcce54,13,18),(0x26501b516d6fe75715ac,13,19),(0x2bdd1e31ebed1365ee4c,13,29),(0x1ce61170420243b559f12,13,53),(0xd77b8993e7d44e35f98,14,16),(0x610a6f96e9610abc0bb0,14,33),(0x3424f54a5880221a23a2a,14,52),(0x125a7726e60ab8013706e,15,55),(0x9bd0af293108ba97e1ca,15,56),(0x552d11904cc084814ab0,16,16),(0x2d67f2637da197b34120,16,17),(0x26dc331752733f6041e8,16,33),(0x1c3a10badff2b462d1aaa,16,49),(0x1816d637f63bad7946c9a,16,55),(0x8f603fc7766781878d8a,16,56),(0xd1a36cab93b7755afaf0,17,24),(0x90b04d08c6628e089058,17,33),(0x19f01b1fb3c1127603efc,17,44),(0x4c7e357d39eda5094436,17,48),(0x15059d0873459bed6e198,17,50),(0x1550309c3dd4f14c7b3b8,17,52),(0x15b632fcc71f364362326,19,50),(0x89a49cda04babe9029a0,20,53),(0x21fb73a2ee5ca7b84504,20,54),(0x622c716a70b8c0c453d4,20,55),(0x15603e937cacf3992f91a,22,45),(0xdde19b43111c141abe74,22,54),(0xb565c0c7f568e0dc8a60,22,55),(0x2bcca0814bdb5df0bd3c,24,38),(0xc902e1e16bf63873a684,25,43),(0x23a8f01a0ebd88a5afc0,25,53),(0xb014a196a93e2552beef4,26,35),(0x69f44c358d2270230596,26,50),(0xf2d72168866755854f48,26,55),(0x1f4afc61224315134984a,29,48),(0x34e41950967db5f1b53fe,29,52),(0x9259e37a967dca0d58da,30,56),(0xe9b3c63fb976dfa4ca,31,49),(0x409d33216358ebfb63b34,31,50),(0x1cf9a0fbb495597e95946,31,55),(0xf93dc94d2048d81a9fe0,32,33),(0xa182ab6a1b3df2a186e,32,39),(0x3379cc0040aafb357b0da,32,48),(0x3f868995c7c65b3a43964,32,53),(0x30059550fdd7302980f80,32,56),(0x19a03065392fc4a7f96c,33,33),(0x3b4e79b8d7aff1b7df6,33,53),(0x24c704b2555deb7e56972,33,56),(0x182eb01bcdcd95259b92,35,39),(0x640664b19ee3affb53b2,38,48),(0xf0ac17ec1ea14d2e9c4,38,52),(0x38bf186aaaa6c8e9379,38,53),(0x9c4c2315243c8ca5c5,39,39),(0x61f6f8199e1bce8b99b,39,48),(0x94692985ab54f43eb1f,39,50),(0x4b09707e68508e7615e,39,52),(0x3f6f9d84f287f59982e3,39,54),(0x136a8a95adcc8fd6f50d,40,52),(0x209dd4b6cf2cb28ad2e6,41,55),(0x5e4830a19116fb273988,41,56),(0xafb19a2d10c35fcfdf85,43,51),(0x12fe5fb0da2768a64d35f,43,54),(0x1bd7b8439652bb94b98a7,48,50),(0x3eaa4ef479e5760d0690f,54,54),(0x25204aeeb3ced5233f3aa,54,56)]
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
theorem conclusion : AffineWireTree.Solves t17409 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17409

namespace W113Vega13.C00.N17411
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17411
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17411.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x9b070ac,0x110101020001,[.raw 2 0x35ddffd 12 0x12f02013801310130020108]⟩,⟨2,0x1f99679,0x1001010121110,[.raw 2 0x1f77757 12 0x13801310130020108012f02]⟩,⟨2,0x28910e9,0x1001010101112,[.raw 2 0x1f77757 12 0x1310130012e020c08012f02]⟩,⟨2,0x9f8000,0x1001010100112,[.raw 2 0x1f777d7 12 0x12e020c0401310130012f06]⟩,⟨2,0x167d821,0x1001010120100,[.raw 2 0x1f777df 12 0x1380201310130012f020108]⟩,⟨2,0x5a718b7,0x1001010121100,[.raw 2 0x1f7775f 12 0x1380131013006012f020104]⟩,⟨2,0x9038c16,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201310130012c06]⟩,⟨2,0x3e04a8d,0x20110101100,[.raw 2 0x3fd775f 12 0x13601310130060132020c04]⟩,⟨2,0x3808445,0x1020110101100,[.raw 2 0x1fd775f 12 0x13601310130020c08013202]⟩,⟨2,0x109855b,0x1000110121100,[.raw 2 0x1fd775f 12 0x13801310130022408013202]⟩,⟨2,0x45ff7bf,0x110101020011,[.raw 2 0x35ddff5 12 0x12f02010401380131013006]⟩,⟨2,0x1756581,0x1101001210011,[.raw 2 0x177ddf5 16 0x1320130012e040c0801360131013006]⟩,⟨2,0x2d27498,0x121001010011,[.raw 2 0x377ddf5 12 0x13202013601310130020c08]⟩,⟨2,0x18f0f3,0x1121001010011,[.raw 2 0x177ddf5 12 0x132020c0401360131013006]⟩,⟨2,0x3c9b36,0x100101121000,[.raw 2 0x37dd77f 12 0x1300201380131012f020108]⟩,⟨2,0xb4e02d5,0x100101112000,[.raw 2 0x37dd5ff 6 0x13002013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17411.length) := [(0x7ec4b,0,0),(0xfd802,0,1),(0xfd7d4,0,2),(0xfd5e9,0,3),(0xfda4e,0,4),(0xfd4a6,0,5),(0xfd545,0,6),(0xfd3e1,0,7),(0xfd8e0,0,8),(0xfd81f,0,9),(0xfd521,0,10),(0xfd898,0,11),(0xfd833,0,12),(0x7e9f6,1,1),(0xfd40a,1,2),(0xfd647,1,3),(0xfd300,1,4),(0xfd780,1,5),(0xfd6b7,1,6),(0xfd715,1,7),(0xfd88e,1,8),(0xfd42a,1,9),(0xfdbd0,1,10),(0xfd44c,1,11),(0x656eab92,1,12),(0x75006e5,1,17),(0x6f3be3a9,1,53),(0x7e6d2,2,2),(0xfd577,2,3),(0xfd6b1,2,4),(0xfd562,2,5),(0xfd16c,2,6),(0xfd880,2,7),(0xfdd0b,2,8),(0xfd7d0,2,9),(0xfdc1f,2,10),(0xfd5ec,2,11),(0xfd6d5,2,12),(0x5f5edf11,2,48),(0x7ea01,3,3),(0xfd4fa,3,4),(0xfd691,3,5),(0xfd7f2,3,6),(0xfd64d,3,7),(0xfd82d,3,8),(0xfd761,3,9),(0xfd80f,3,10),(0xfd6d4,3,11),(0xfd60c,3,12),(0x334bc895,3,26),(0x682dc548,3,35),(0x5368bb04,3,52),(0xed3ba8ea,3,53),(0x6caeb74d,3,56),(0x7e9d6,4,4),(0xfd51d,4,5),(0xfd651,4,6),(0xfd190,4,7),(0xfdf00,4,8),(0xfd24c,4,9),(0xfde76,4,10),(0xfd203,4,11),(0xfd4fd,4,12),(0x7ec42,5,5),(0xfd8ac,5,6),(0xfd992,5,7),(0xfd304,5,8),(0xfd877,5,9),(0xfd509,5,10),(0xfd72d,5,11),(0xfd585,5,12),(0x7eb8d,6,6),(0xfdcad,6,7),(0xfd17f,6,8),(0xfd927,6,9),(0xfd4ff,6,10),(0xfd8a4,6,11),(0xfd6b1,6,12),(0x7ebb9,7,7),(0xfd3e8,7,8),(0xfd6d4,7,9),(0xfd603,7,10),(0xfd416,7,11),(0xfd4cd,7,12),(0x7eb98,8,8),(0xfd514,8,9),(0xfd3b5,8,10),(0xfdb88,8,11),(0xfda9e,8,12),(0x7e8f4,9,9),(0xfdaf2,9,10),(0xfd444,9,11),(0xfd408,9,12),(0x7e6e3,10,10),(0xfdbc1,10,11),(0xfdb4f,10,12),(0x7e848,11,11),(0xfd46a,11,12),(0x4ed5069,11,35),(0x87228c60,11,43),(0x7304aa43,11,49),(0x14ec4532,11,50),(0x1853abce,11,54),(0x3fb67961,11,56),(0x7eac8,12,12),(0x38b91a0,12,16),(0x1e6e6ee5,12,24),(0xd41e8fb8,12,49),(0x3b291b3e,12,51),(0x91fdc0b3,12,52),(0xc25b29f,12,54),(0x19b5919c,12,56),(0x5b71643,15,48),(0x949c7,16,32),(0x116f05be,16,48),(0x2d09bd4c,16,49),(0x7a2f511,17,36),(0x18d2cdec,17,48),(0xd37ba20,20,48),(0x2f701bb,20,53),(0x35d61e5,27,48),(0x28087f2,29,29),(0x2f5c6f2,29,50),(0x194579,32,53),(0x6abe0,33,39),(0x4e92819,33,48),(0x1b768679d,35,36),(0xa365fd4,35,49),(0x5b52dab7,35,53),(0x432eb73,36,39),(0x54a08fc5,36,49),(0x1a16ea3b,36,50),(0x1cc080d6,36,55),(0x4e2fb3d3,36,56),(0xb3b5ed,39,45),(0x1828466,39,52),(0x77501d,39,53),(0xca2f0e,39,56),(0xad60db1,43,51),(0xc22c847,43,53),(0x14a8447f,43,55),(0x9f84579,43,56),(0x1c5df411,45,49),(0x127bf826,46,49),(0x9c60d98,46,56),(0x38ba415,49,51),(0xa387a67,49,52),(0x1ad4efd2,49,53),(0xf5cd076,50,52),(0x1045fe71,52,52),(0x26a54b06,52,56),(0x2d94f41,53,54),(0x11ac3459,53,55),(0x99e93c4e,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x3e4e5,![5,-9,-40,0,-6,5,-19,9,15,8,19,-5,-3]),(72972,![5,2,-12,0,31,-11,-20,21,-25,7,-14,40,7]),(0x25875,![16,-9,5,0,-13,17,-6,-4,-23,-40,27,17,-3]),(96098,![22,-6,20,0,30,-29,-27,-30,40,-16,14,4,14]),(0x1bd08a,![13,-26,-22,0,-23,-3,1,6,17,-23,40,-21,-17]),(0x2c4d8a7,![0,4,-3,0,0,0,1,-2,1,4,0,-3,-4]),(0x264a4,![30,11,19,0,13,8,-40,-40,12,-13,9,9,-12]),(0x8e7c8,![40,-6,-31,0,15,-12,7,7,-29,5,-1,27,-6]),(0xa22b1,![18,-8,40,7,-1,-2,-1,-24,-1,-31,14,-7,-13]),(0x45564,![10,9,9,40,29,1,-19,13,-23,-3,-23,0,13]),(0x8d9948b,![4,0,-3,0,2,-3,3,-1,-3,1,1,1,-3])]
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
theorem conclusion : AffineWireTree.Solves t17411 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17411

namespace W113Vega13.C00.N17412
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17412
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17412.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x259e41952c5cf3b8,0x121001010011,[.raw 2 0x377ddf5 12 0x13202013601310130020c08]⟩,⟨2,0x13071ec76f1be2e0,0x1121001010011,[.raw 2 0x177ddf5 12 0x132020c0401360131013006]⟩,⟨2,0x4cda5a4c759230cc,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201310130012c06]⟩,⟨2,0x31d820129d22658c,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201310130012e020c08]⟩,⟨2,0x2248cc481e0713f0,0x110101011002,[.raw 2 0x35ddd7f 12 0x1310130012f06012e020c04]⟩,⟨2,0x1df36e6b71bbf444,0x100102111100,[.raw 2 0x37df55f 10 0x1310130012c06012b02]⟩,⟨2,0x3230192c6c827428,0x1001010110002,[.raw 2 0x1f775ff 12 0x133020c0401380131012c06]⟩,⟨2,0x458be9f3386004c,0x1210110100,[.raw 2 0x3f775df 23 0x537053605330530052d021d0618020e0f110138020c04]⟩,⟨2,0xe1ef1ceed54e14,0x1001210110100,[.raw 2 0x1f775df 29 0xa370f3605340533052f052c10180413020f060e020d140c2d19013802]⟩,⟨2,0x9662f7b2c31b80c,0x110201001011,[.raw 2 0x35fdf75 29 0x138020a370f3605340533052f052c10180413020f060e020d140c2d19]⟩,⟨2,0x22179f4b7fad1548,0x20110101100,[.raw 2 0x3fd775f 12 0x13601310130060132020c04]⟩,⟨2,0xdeb0101e9c9a350,0x1020110101100,[.raw 2 0x1fd775f 12 0x13601310130020c08013202]⟩,⟨2,0x18a221b3f8dcae4,0x100101211000,[.raw 2 0x37ddd7f 27 0x1300205370a36052f0a22021a081602150213040e020d0a0c1e17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17412.length) := [(0x3962a6a8e66902e0,3,26),(0xf32b53f458327c28,11,13),(0x9522b29e3fd7acd8,11,17),(0x96cbe3e8884cc2c0,11,24),(0x15b9b260c2f37ee8,11,29),(0xbf85942152370468,11,33),(0x1ac7286adcd51edf8,11,49),(0x1416fe08265f96fd0,12,15),(0xc564479890fd8cf8,12,24),(0x899a56fa03eb1a18,12,25),(0x4fc7a90f3ba6b9df0,12,52),(0xb023570d1a6cce36,13,53),(0xcce82eff1c5b2c0,14,14),(0x8fac601e25a1c54,14,47),(0x39de083827776210,14,49),(0x14a62c0b8bee50d0,15,53),(0xb54131b32b8a9074,15,56),(0xc3b5d6980a59530,16,16),(0x14385205127f464f8,16,35),(0x24f302a887edd7e0,16,43),(0x190b52fb1764c24,16,45),(0x26551222aac2bcf8,16,54),(0x68093205aeae450,17,17),(0x30316586b44a2a20,17,33),(0x9860f6e69f99afb8,17,55),(0x13ca68b05ba5bc0,18,52),(0x1bfa54050aa1af08,21,53),(0x25dcf6e8e1fe67a8,22,45),(0x6eaf81bc7065d408,22,48),(0x3306be7efbbfadee,22,53),(0x338ed2ea6ee596e0,24,48),(0x625ee0b54cd16840,24,50),(0x5dfcc690011a67a4,25,53),(0x10b725d950ef2708,26,26),(0x72fe3d5ba4274cb0,26,48),(0x777731687c117c44,26,53),(0x3d111504327b264c,28,48),(0x800dc6c2ebfdef00,29,52),(0x8716472e75b83994,29,56),(0x4dadca4fa7c00424,31,50),(0x522ba567dac0e9e0,32,48),(0xda77c85b320d9d76,32,53),(0x4090111ca6ffd33c,32,55),(0x2aee8a224709eea0,32,56),(0x137ff2494a9ec768,33,33),(0xe850141b7528b1c,33,49),(0x2f0bb38fb9c79214,33,50),(0x5fa0ee4c8d050bcc,33,56),(0xa34da1d5d346668,34,45),(0x1965a732d683e024c,34,52),(0x231023eef2b54eb4,35,45),(0x30838409eb20d226,35,53),(0xf7cf12917fc36f3c,36,43),(0xd4dddf25daa9ee2,38,48),(0x32469a045998d02,38,52),(0x58cedff943b11cb,38,53),(0x92385921b3283ea,38,56),(0xa4b6cc245bd36,39,39),(0x26c4782a06ad74e,39,45),(0x111242a294c88dc4,39,52),(0x8136f3799c2ea24,39,54),(0x4739c22508b492c,39,56),(0x153f44cdf4eb62e,40,52),(0xdb19b868a3e6b86a,43,52),(0xa3b9d8d4c049b79c,44,47),(0x458579e48d21b72,46,53),(0x11c1672d8d349a14a,48,50),(0x409f18316e8ce87a,48,55),(0x726f10d08fb2da5c,49,49),(0x970fd09841605b2,49,56),(0x22cf4c26c350d76b8,50,52),(0x87cd88fea6995380,50,55),(0x4cad28a9f6ce8c78,51,52),(0xf1747eb39c29c9f,51,53),(0x3f6a6e0d33bf60cd,53,54),(0x74ac7444ea1071e1,53,55),(0xa8b0aa6202576bd4,54,54),(0xef54b651292dd938,54,56),(0x4cbaaac2e63e2e74,56,56)]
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
theorem conclusion : AffineWireTree.Solves t17412 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17412

namespace W113Vega13.C00.N17418
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17418
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17418.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x4cbb4c0d045e2ee13148,0x20110101100,[.raw 2 0x3fd775f 25 0xa380a37053614340533052b14240818021419130132020c04]⟩,⟨2,0x16bc6a1d2d0e7b05568c,0x1020110101100,[.raw 2 0x1fd775f 27 0xf380f370a36233405330f2b2824101802160210460c2d17013202]⟩,⟨2,0x18a9e61aee0821fa401c,0x110101021110,[.raw 2 0x35ddf57 10 0x1350201040133020c04]⟩,⟨2,0xab31a343410aa8a053f4,0x110020001111,[.raw 2 0x35fff55 31 0x13902053619333730372c692b012901272824061d02192a18040d320c731b]⟩,⟨2,0x3ccb4b81283a7cbb03a0,0x120010001111,[.raw 2 0x37f7f55 23 0x139020f360a2f052b0a240218041402130211140c1413]⟩,⟨2,0x1e2e53da0a50a5d5e3c,0x100102111100,[.raw 2 0x37df55f 27 0x5390a38053419300f2c02210220021f041a021808113217012b02]⟩,⟨2,0x57bad382a191b4f6f35e,0x120100111100,[.raw 2 0x37df55f 8 0x135022204012b02]⟩,⟨2,0x27a46a987dd0497c1a8a,0x1011021000011,[.raw 2 0x1d7dff5 33 0x12b0201be391e337330052f692c02291424021d041b521802130e100a0d01e11b]⟩,⟨2,0x77479311465da0a3cdc0,0x1011012000011,[.raw 2 0x1d77ff5 27 0x12b0205390a38053419300f2c02210220021f041a021808113217]⟩,⟨2,0x30d67165bda7e57c1968,0x121001010011,[.raw 2 0x377ddf5 27 0x132020f380f370a36233405330f2b2824101802160210460c2d17]⟩,⟨2,0x268b19ba345a9b464a7c,0x1001010120001,[.raw 2 0x1f777fd 10 0x133020c040135020104]⟩,⟨2,0xb68a400c04a9ed51df8,0x100120111100,[.raw 2 0x37df55f 33 0x1be391e337330052f692c02291424021d041b521802130e100a0d01e11b012b02]⟩,⟨2,0x19596e7fa269d0054ede,0x1001010101112,[.raw 2 0x1f77757 12 0x1310130012e020c08012f02]⟩,⟨2,0x218ebe6dbfa8bdf97e24,0x10012000111,[.raw 2 0x3df7fd5 10 0x138020130020c020906]⟩,⟨2,0x2e21637d0e49caff9022,0x1011010200111,[.raw 2 0x1d77fd5 21 0x53805311e22021d02180415020e0a0c1411013002]⟩,⟨2,0xec7650edcd7c361738f6,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201310130012e020c08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17418.length) := [(0x250d6d2f0e3b7e659afc8,1,14),(0x217fe2abec7f6393df7b8,1,17),(0x70a22e07e0e50029cffc,1,24),(0x207ccc1d266171caa268,1,26),(0xb9cc4fe0da0cb0ac607fc,1,44),(0x1d6cbb6ceee19c82c2de8,3,24),(0x11ac3e1c10725d65b0d80,12,26),(0x6dc3d68d3630e6c38cd6,12,39),(0x1340d1a217c736d710e3c,13,46),(0x26f08e90c667268b8aaf0,13,49),(0x32a909418c0643245150,14,29),(0x5b8fccffc8b463183948,15,36),(0x16794b3473b46e8184b8,15,48),(0x1afd6ccdca76a71abe1ea,16,46),(0x176978e41ca002139fab0,16,49),(0xf50844dc5706ed4372c,17,17),(0x5210cd94eb03c9e65cc0,17,29),(0x64008fb5ef3e5d93216,17,39),(0x7b517e86a628a9e3408c,18,51),(0x547390f4ca243465250,19,46),(0x1f768773d840a9a0727ec,19,57),(0x2a929797bf89857b77ee4,20,36),(0xbc2710d9097251db9ac6,20,56),(0xe93ca48a68694294e8dc,22,48),(0x7d2e65f6f816fd9188,24,26),(0x1a597d0641dab5dfec94,24,33),(0x13eb263f442d1736fc788,24,46),(0x2c715ae0b6e459ffd25a,24,48),(0xdd0cecb4118ea82d5b80,24,54),(0x7939ac2b040d797435f0,24,56),(0x1642b89fe994ee7d05974,25,46),(0xc3be66ec5f5cd1eea6c,25,57),(0x78d5adfdc60ec380a1be,26,48),(0x11a567a64289de3b4218,28,48),(0xaf4a52b21a0130695e90,29,29),(0xec9e331c2f67228006cc,29,36),(0x6e952dbd8d038d94adc4,29,44),(0x2240d2699cc5a3edec08,29,46),(0x8007876480cb7fc14262,29,48),(0xb84fd337d75c8737a310,31,54),(0x4b08bd64830c0b480e62,31,56),(0xeb9ca2d1fdfe3cb2742,33,39),(0x8095ce9546283d82024,36,40),(0x7d5db64e3640e2047864,36,41),(0x465ce68c89b4ec35600e2,36,47),(0x45e3a2cf3baab6ce887a,36,51),(0x419f833e448c20aaf4d6a,36,54),(0x3913a8feaa862dd67da6,38,48),(0x78e6c080188425e38a0,39,46),(0x4f2e613f8888c8f53960,39,49),(0x6bbbfa2659e5267a5a,39,50),(0x2820628937d274f350db,39,52),(0x162ddd0f776c9bbefe83,39,54),(0xe74245869d18d1de990,39,56),(0x4bfc8d987802215b766,40,43),(0x118da59ef5b1a5921d9,41,46),(0x170fe77a74743a69c8bd,41,48),(0x6ca9179588025a7a73e,42,48),(0x5c60a3d03c4633f2da1f4,43,43),(0x5ced61ffa40e77341bd0,43,47),(0x1a3e8d87427e6ceecfb64,43,51),(0x756d71f864f8cee29473,44,46),(0x195becbb2311d90013f67,44,49),(0x5fe52102830921a1afaf2,46,54),(0x9555a495f677174020fe,47,55),(0x4873e69b23510d42f4cf2,48,54),(0x48fc075b60b06e4182af1,49,51),(0x18b79803d1e857b6f10ed,49,54),(0xf886a9d4e4563bcb38c3,51,52),(0x24e17296101bd60250286,52,52),(0x954c0f65e1bfa40c3eaa,52,55),(0x3cfaa2416cd1ad27ffd97,52,56),(0x30e72e3bab1a620dfa9e,53,56),(0x98692199bc7ff2268504,54,55),(0x1abb58c1d74ef79974421,56,56),(0x50878a0edb646ce2ebacd,57,57)]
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
theorem conclusion : AffineWireTree.Solves t17418 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17418

namespace W113Vega13.C00.N17421
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17421
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17421.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,85670,0x100120111100,[.raw 2 0x37df55f 12 0x13b0135012e022408012b02]⟩,⟨2,0x34400,0x120101010001,[.raw 2 0x37dddfd 16 0x12f02013b013901380134013102010c]⟩,⟨2,80876,0x1001010120001,[.raw 2 0x1f777fd 10 0x133020c040135020104]⟩,⟨2,35151,0x1001102111000,[.raw 2 0x1f5f57f 8 0x139020304012d02]⟩,⟨2,36196,0x20110101100,[.raw 2 0x3fd775f 25 0xa380a37053614340533052b14240818021419130132020c04]⟩,⟨2,62030,0x1020110101100,[.raw 2 0x1fd775f 27 0xf380f370a36233405330f2b2824101802160210460c2d17013202]⟩,⟨2,9085,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x26ee2,0x1011012000011,[.raw 2 0x1d77ff5 21 0x12b020538053505340f300a2c021f041a04111e11]⟩,⟨2,17783,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020139020304]⟩,⟨2,0x2e67b,0x110012001111,[.raw 2 0x35f7f55 23 0x5380f3705350534052d021f041a0211020e1913013902]⟩,⟨2,99177,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,5487,0x1001102110100,[.raw 2 0x1f5f5df 8 0x139020204013702]⟩,⟨2,4997,0x110012001011,[.raw 2 0x35f7f75 8 0x137020139020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17421.length) := [(22639,0,0),(45421,0,1),(45241,0,2),(45285,0,3),(45267,0,4),(45193,0,5),(45417,0,6),(45256,0,7),(45469,0,8),(45164,0,9),(45399,0,10),(45309,0,11),(45354,0,12),(22953,1,1),(45329,1,2),(45383,1,3),(45322,1,4),(44684,1,5),(45595,1,6),(45149,1,7),(46070,1,8),(44632,1,9),(45604,1,10),(0x1b5203,1,11),(45671,1,12),(0x11a890,1,14),(4959,1,17),(0x69e5c,1,18),(0x4a466,1,24),(0x16d065,1,31),(0x6ba4e9,1,36),(0x1ebca4,1,46),(0x173fb6,1,48),(22600,2,2),(45318,2,3),(45240,2,4),(45321,2,5),(45372,2,6),(45264,2,7),(45354,2,8),(45254,2,9),(45348,2,10),(45220,2,11),(45326,2,12),(22642,3,3),(45242,3,4),(45251,3,5),(45296,3,6),(45284,3,7),(45412,3,8),(45218,3,9),(45356,3,10),(45270,3,11),(45374,3,12),(0x4f081,3,48),(0x24a1d5,3,52),(0x2c35ea,3,59),(22598,4,4),(45346,4,5),(45364,4,6),(45281,4,7),(45346,4,8),(45277,4,9),(45346,4,10),(45248,4,11),(45373,4,12),(22945,5,5),(44974,5,6),(45457,5,7),(44534,5,8),(45990,5,9),(44972,5,10),(45352,5,11),(44947,5,12),(22698,6,6),(45221,6,7),(45672,6,8),(44985,6,9),(45430,6,10),(45320,6,11),(45479,6,12),(22678,7,7),(45095,7,8),(45517,7,9),(45231,7,10),(45301,7,11),(45168,7,12),(23133,8,8),(44399,8,9),(45668,8,10),(45250,8,11),(45785,8,12),(23034,9,9),(44971,9,10),(45335,9,11),(44901,9,12),(22713,10,10),(45332,10,11),(45443,10,12),(22614,11,11),(45295,11,12),(0x25b57,11,59),(22773,12,12),(0xdb4d0,12,43),(0x43df9,12,46),(0x2818a2,12,55),(0x1899d,14,46),(0x20219,14,49),(32983,14,51),(28276,14,54),(0x5d291,16,52),(0x5f34c,17,52),(0x479d0,18,56),(0x56a0f,18,59),(17734,24,50),(67608,24,51),(0x45574,24,52),(0x8984b,24,55),(0x55242,24,56),(0x773c8,26,36),(1899,26,39),(19243,29,29),(88165,29,33),(0x3f2f4,29,48),(49350,29,51),(0x2b153,29,53),(27533,29,59),(0x952a5,31,52),(0x60ce5,31,56),(42801,31,59),(28504,33,48),(0x203072,36,36),(0x8d315,36,49),(0x1c6176,36,51),(0x19d0e7,36,54),(0xea5c4,36,56),(0x2434c8,36,59),(32746,39,49),(14908,44,52),(0xb13e5,46,49),(0x4865b,46,52),(0x1544e2,46,54),(0xf728f,46,56),(0x1b65f5,46,59),(0x3e1b6,47,55),(0x3b634,48,48),(0xe687c,48,50),(0x7f44c,48,52),(0x57b29,48,53),(0x2e28a,48,54),(0xfa1a8,49,55),(0x12438e,49,56),(0x13defe,49,59),(0x97d91,51,55),(10947,52,52),(0x35409,52,53),(0x44603,52,55),(0xe4bb4,52,56),(0x3bd43,53,55),(30411,55,55),(0x2418fc,55,56),(0xe1e44,55,58),(0x8ed93,55,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1624,![22,-3,40,9,38,-28,-16,3,-3,1,-17,29,-15]),(28862,![2,-4,-4,-3,1,-2,-3,4,1,-2,3,1,-1]),(1242,![2,11,4,-40,0,3,-5,-20,16,15,3,1,-19]),(109,![6,1,31,-19,-20,7,-28,15,-1,1,1,-4,40]),(18,![6,31,2,4,1,-31,15,-9,40,-35,15,-1,20])]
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
theorem conclusion : AffineWireTree.Solves t17421 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17421

namespace W113Vega13.C00.N17422
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17422
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17422.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x90c248bd9fea2084,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020135022204]⟩,⟨2,0x4739d2c0151f75578,0x1011012000011,[.raw 2 0x1d77ff5 21 0x12b020538053505340f300a2c021f041a04111e11]⟩,⟨2,0x4934c036dca1ec378,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x201ab2468c18a6570,0x1001010111002,[.raw 2 0x1f7757f 12 0x133020c020306013b020b04]⟩,⟨2,0x4412c72a97ebcd73c,0x110101001112,[.raw 2 0x35ddf57 12 0x13b020b0203060133020c04]⟩,⟨2,0x356a54ecd5da14ac,0x1010110201110,[.raw 2 0x1dd7f57 27 0x53805361424021a041404100a0c0a031411013a0130012e020c08]⟩,⟨2,0x6e2f99b4adc62270,0x121001010011,[.raw 2 0x377ddf5 27 0x132020f380f370a36233405330f2b2824101802160210460c2d17]⟩,⟨2,0x2b436a2486bbe90e8,0x1121001010011,[.raw 2 0x177ddf5 25 0x132020c040a380a37053614340533052b1424081802141913]⟩,⟨2,0x2c2c894ae2d71af34,0x110101000112,[.raw 2 0x35ddfd7 12 0x13b020b040133020c020306]⟩,⟨2,0x9276411305b888008,0x20110101100,[.raw 2 0x3fd775f 25 0xa380a37053614340533052b14240818021419130132020c04]⟩,⟨2,0x8a257501fcaee1dc,0x10110201100,[.raw 2 0x3dd7f5f 29 0xa380a37053614340533052b142408180214191301320130012e040c08]⟩,⟨2,0x2e6fc58de1c21225c,0x110012001011,[.raw 2 0x35f7f75 29 0x13702233b32390f360534192c021d0a1a0e180a11020f0c0e1e0c5a19]⟩,⟨2,0x167bc5f3aa0128c34,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020139020304]⟩,⟨2,0x893ad4662ff0a840,0x1001102111000,[.raw 2 0x1f5f57f 8 0x139020304012d02]⟩,⟨2,0x1c5d4c68e002e606c,0x1001102110100,[.raw 2 0x1f5f5df 29 0x233b32390f360534192c021d0a1a0e180a11020f0c0e1e0c5a19013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17422.length) := [(0x1efba17f828f8edff8,1,14),(0x148ee4b4e71e7ba448,1,17),(0x145d4cb45c07246960,1,24),(0xaa2389266394b28c0,1,33),(0x330cad20435521a778,11,33),(0x110b9d7c2e89b183a0,12,16),(0x3267cf68b544d93c,12,39),(0x1cbbcdda7046e8c60,12,41),(0x242a771c388b0d578,14,14),(0x4bcfbdffc1130c758,14,29),(0x2f43223fe7fe9df0c,14,49),(0x19027580646406e08,15,46),(0x6c6bc828285b0f4b4,15,55),(0xed9c48bcb037788e4,16,46),(0x45fa6e2d64cfb3b90,16,55),(0x4fa0fae3bfbf6b08c,16,56),(0x4ded315021a34e468,16,59),(0x23826f5d60a382c98,17,29),(0x63d0d18adf0a2614,18,51),(0x1e2b54344636ea3c8,20,48),(0xe1f6bdd7d6b681a50,20,55),(0x8c03bcba2b02c009c,23,52),(0x234c57b206a8e4b9e8,24,35),(0xda65104007ed7e77c,24,50),(0x16fc00661621810410,24,52),(0x166b983efdf015698,24,55),(0xa360c63613ffba266,24,59),(0x97ef5b0c7b3392700,25,36),(0x43e8904fd30c9e084,25,51),(0x37e8878d1feb75e0,26,46),(0x364a79685df3642f4,26,55),(0x57d8769fb30d26dfc,28,48),(0xf9f3fa7368af9868,29,33),(0x682be5217713fc7a4,29,44),(0x5efaa8781fefc3cc4,29,48),(0x54f2a659344353b4c,29,58),(0x120be04a15a1684828,29,59),(0xceca355c289036be4,30,52),(0x1c08f4ab4adc29db0,30,59),(0x2785182c267501e00,31,52),(0x4cd25e4c7c0647e40,31,59),(0x475dde1a6c9ce5be0,32,36),(0x28ef70a2a2768bf80,32,52),(0xc5cd6e74b8e1e860,33,33),(0x41f2907f99989d07a8,35,46),(0x3acfedd1927dd805c,36,47),(0x31ae133dfe526c3438,36,52),(0x2aa384ff8dda429cfc,36,54),(0x196e7bd830fa1d764c,36,56),(0x517477c4349da284,39,54),(0x1bd0a6c0d044d54e,39,56),(0x4a34b993687e9c06,39,59),(0x34593422c67a0113d,43,43),(0x19fd1a7ca3fefab540,43,51),(0x19008c222c1e64ed00,44,46),(0xd69ca4e57d4c1acc6,44,52),(0x3f2a00165e4d8329f,44,59),(0x83ea2eab4cbf23de4,46,51),(0x1746aa5d103b780c66,46,54),(0x6c8c8b12be9550e66,46,56),(0xc1960a48a959a2feb,48,48),(0x27eee39c372c6c512,48,52),(0xd77513eb777c1b1e4,48,54),(0x600b36bcda9164922,48,59),(0x86ef04f06d17f9458,49,53),(0x1a22719b5438ca334,51,51),(0x1df0a52afebf840c,51,52),(0x258c7c3e9fe324294a,51,55),(0x1afcb2036e8f50a148,52,52),(0x3024988a16234f014,52,56),(0xfa2b082dd08eba161,52,59),(0x8dfe36c624a19bfd3,53,59),(0x1d19e3c2eeade14dfc,54,55),(0x327fe830c3032906e9,55,55),(0x7fa893f36d338e292,56,59),(0xcc485e18d1b504543,57,57),(0xe22720a517581ad03,59,59)]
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
theorem conclusion : AffineWireTree.Solves t17422 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17422

namespace W113Vega13.C00.N17423
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17423
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17423.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x1cb9d2a4a52e5e9393d8e,0x110101021110,[.raw 2 0x35ddf57 10 0x1350201040133020c04]⟩,⟨2,0x9950759a0ee87faf42aac,0x1000110121100,[.raw 2 0x1fd775f 12 0x13a01350133020c08013202]⟩,⟨2,0x16cadfd52ce9a474bda88,0x1110101021110,[.raw 2 0x15ddf57 10 0x135020c020106013302]⟩,⟨2,0xfa7f418b25b23c27424e,0x1110121001110,[.raw 2 0x15ddf57 27 0x233a0a371e35052f0127061f021d0218040e080d320c3717013302]⟩,⟨2,0x154515ea563e7791f35fa,0x100120111100,[.raw 2 0x37df55f 12 0x13a01350133020b08012b02]⟩,⟨2,0x30737993035a6aec978e8,0x110201010001,[.raw 2 0x35fddfd 8 0x12f02013a020904]⟩,⟨2,0x5e6ecab27c16c2438a49a,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x507aa96eada5b1bf54854,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x2d8767018c3c91f693838,0x120111100,[.raw 2 0x3fdf55f 12 0x13a0135013306012b020b04]⟩,⟨2,0xbd370242193d7ef7d26b6,0x1011012000011,[.raw 2 0x1d77ff5 21 0x12b020538053505340f300a2c021f041a04111e11]⟩,⟨2,0x65f56aa54040298cfe1e,0x20110101100,[.raw 2 0x3fd775f 27 0xa3a0a380a370536143405330a2f052b0818021419150132020c04]⟩,⟨2,0x2beb82ee8c62680f42c20,0x120100111100,[.raw 2 0x37df55f 8 0x134020404012b02]⟩,⟨2,0x24514756c8c5a4bfa33b8,0x1020110101100,[.raw 2 0x1fd775f 35 0x1a03a5f384637413601e63423331e31642f642b012850180c0f03900c02a21b013202]⟩,⟨2,0x315b18e6dd274886ffd42,0x1001102110100,[.raw 2 0x1f5f5df 10 0x1390131012c06013702]⟩,⟨2,0x34383d39c1dd794fe1564,0x1001010120001,[.raw 2 0x1f777fd 10 0x133020c040135020104]⟩,⟨2,0x37904ffa0a8ddd6ea7ec2,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020139020304]⟩,⟨2,0x4d341211319f7cfbae9e,0x110012001111,[.raw 2 0x35f7f55 23 0x5380f3705350534052d021f041a0211020e1913013902]⟩,⟨2,0x8a6159157f2ad7f2f426,0x1001102110000,[.raw 2 0x1f5f5ff 23 0x1390205380f3705350534052d021f041a0211020e1913]⟩,⟨2,0x11850bc5a496e1f63376e,0x11012000111,[.raw 2 0x3d77fd5 12 0x135012e012b060130020c04]⟩,⟨2,0x148374e06366c6fdf2970,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13102013002]⟩,⟨2,0x2125bc72afe81952d10ea,0x1011010200111,[.raw 2 0x1d77fd5 27 0x373937381e31012a01aa220a1d0a1a14160a0f160e018715013002]⟩,⟨2,0x256208a178c550c8127a4,0x110101021100,[.raw 2 0x35ddf5f 10 0x135020133020c020106]⟩,⟨2,0x11925a381381e48949b42,0x1110101021100,[.raw 2 0x15ddf5f 10 0x135020c040133020104]⟩,⟨2,0x8ce7d80e47fda5ece922,0x110010201111,[.raw 2 0x35f7f55 17 0x1e3737341e2d01290a22161a3c0d013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17423.length) := [(0x2203457de2e6a92ea3b658,11,26),(0x22fe8da386d86124de03a,12,39),(0x103d13d957b6466f2c880,13,14),(0x8c221aa84fab4878da778,13,49),(0xa71dcb1437c4123e96faa,13,55),(0x3fdf8b7daf04f7b389954,13,58),(0x10db0622af7b41fdbdbc4,14,14),(0x40ad6dc0dbaf54f63cc0,14,39),(0x1a921d41e46436fdcfcf0,14,55),(0x627254bcc16288c4b6204,15,56),(0x33c5da58ab36dba916e3e,15,58),(0x144c8b3fa6a157e3124c98,16,46),(0x7ed6e406ee1de966187b2,16,49),(0x292ebd9eca6abb06cd09c,17,17),(0x6aca9217c8ecff267ca8,17,19),(0x4322c4a07d3f9666d13fc,17,26),(0xa73cf9142accc0580789e,17,50),(0x290d221cf9f1b4106c898,18,26),(0x5e32fcfbf87560b89d9ca,18,54),(0x292a1b4ded95793ffeaf4,20,46),(0x124d41c9e3e9e293c91248,20,56),(0x93d245805fd3745f0ef78,23,51),(0x5fd71be36e14f96ec1f72,23,52),(0x18558dc40452b3e0e286a,24,46),(0x5d973ec3db5ab05f26470,24,47),(0x4bb68865b6a0d412dffe2,24,48),(0xbfadcb8984b9e5fd72cb0,24,51),(0xaf67f0d4a171ba942dae8,24,52),(0x3b1e5b42f7d076db0c788,26,26),(0x1dba9cfd14a199ef64ad82,26,58),(0xaf25367cacad0a203c2c4,27,52),(0xa84c4ab8f2061f891fc5c,29,29),(0x543863025d68aa46309ec,29,33),(0x2a42469b3f8ebae9c1d00c,29,48),(0xe666efbdb8a87abd16992,29,56),(0x3b72f86866c50cc58c3b8,29,58),(0x6cb5ccf64784df13f498a,30,52),(0x3d0b75470c8d26c7b9fa,30,56),(0x330a5bb8c673c78705520,31,51),(0x1d6503943efe29d00c962,31,52),(0x39d69fce99ec920edb3d0,31,56),(0x1b8eda918091f06fcc5ff0,32,52),(0x1880a8e5a2dcda87e0cbcc,32,58),(0x12c8fd5e2da12f458d814,33,33),(0x14b27df2245bb67bf7fec,33,44),(0x6cf7796e68c0058adb088,33,48),(0x241159b6ed25f918583b34,33,52),(0x145e824baea4453fd38f16,33,58),(0x203ee3c417b03b10f950f,38,52),(0xfc18daf4aa4741a18583,38,55),(0x43526a777dc12e25e7c38,38,58),(0x1510a25eb0a1e0bd99b6c,39,46),(0x972b46a829d36fca21d2,39,52),(0x1354f5c2989d858194478,39,57),(0x61d8b293bfd44f3aa736,40,49),(0x19604964a043fc45fea63,40,51),(0x1f1bd604eddacee0ecba8,40,55),(0x5c5d281caa304bae4b51,41,49),(0x242a1e3da0836e3fc062,41,58),(0x9f576d6520063dca0065,42,58),(0xc6e706537eeb87a6c3c5d,46,54),(0xd34e9e8d11b423d42e403,47,47),(0x33d50fa2f2fabe2c98f47a,48,54),(0x2628d1e9af7cd00962b8de,49,55),(0x225aaf7ec42df4ddaf60d,51,51),(0xde0bf0b5343228235ecdf,51,56),(0x2c9da2e7291905c15bba78,56,56),(0x93d21dda436569ac68e0d,57,57)]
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
theorem conclusion : AffineWireTree.Solves t17423 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17423

namespace W113Vega13.C00.N17425
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17425
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17425.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x5d293ac5bd6847cc,0x1001210111000,[.raw 2 0x1f7757f 21 0x338023701360133022b0424021802010511013902]⟩,⟨2,0x185246d8697d0170,0x1001010111002,[.raw 2 0x1f7757f 12 0x13301310130020c08013902]⟩,⟨2,0xe07fbe6960e2e3d4,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201310130012e020c08]⟩,⟨2,0x1cb71c631ea1a8da,0x1001010110002,[.raw 2 0x1f775ff 12 0x133020c0401390131013006]⟩,⟨2,0x15746de5253ab8f8,0x1001010101112,[.raw 2 0x1f77757 12 0x1310130012e020c08012f02]⟩,⟨2,0x999911a9b5f7f544,0x110101001112,[.raw 2 0x35ddf57 12 0x13901310130060133020c04]⟩,⟨2,0x787247b2e6028cf2,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020135022204]⟩,⟨2,0x40fda990dbd7281c,0x1012011000011,[.raw 2 0x1df5ff5 10 0x12b0201380135012e06]⟩,⟨2,0x6316831ef754c314,0x120100111100,[.raw 2 0x37df55f 8 0x135022204012b02]⟩,⟨2,0x4ca5dd293f8409c4,0x1001120111000,[.raw 2 0x1f5f57f 21 0x338023701360133022b0424021802010511012d02]⟩,⟨2,0x1f8877529fa02c4,0x1001010100211,[.raw 2 0x1f777f5 8 0x12e020c04013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17425.length) := [(0x341be8747990ead9c,1,17),(0x25110c753c5fd7f5c,1,26),(0x5309ed055ddd7320,1,33),(0x2c93c7c9fb50f2f42,1,44),(0x299326993d038bbe8,12,26),(0x3de1837713ef93928,12,35),(0x487dbb358e27672a2,12,55),(0xc68343f776291552,13,43),(0x1b7f6d9c3f6d5f5fe,13,46),(0x1b65043f587b1436a,13,56),(0x51d02b77df0acd9c,14,43),(0x700a718065bcbe3a,14,55),(0x1598df06d35970fce,14,56),(0xc5890fdf73e8178a,15,48),(0x4109bb722e6455cc,15,55),(0x46ad7d8fd00ae2b4,15,56),(0x1c77b58f8bd72faa8,16,36),(0xe4ae3c5a1585766,16,52),(0x98bd1e9ce0d331ae,16,55),(0x9c32eea5f2e5578,20,52),(0x3608066204021ca0,21,52),(0xc6bb919eb3eaeed8,22,52),(0x2d6d8162d6938fc8,23,52),(0x7a9667cdecf11ae4,24,24),(0x31c5b3b71679e75c,24,29),(0xd59158b31d4669ec,24,36),(0x2749f4463123dfe,24,39),(0xf1c4ad925fc8e136,24,52),(0xea2be4ae502eb46e,24,55),(0xbe67c78e25c6536c,24,56),(0x16560e7e45c0166a8,25,56),(0x2d1c89e644d85ccc,26,26),(0x17d681eb17300c114,26,35),(0xe0e29e724bf03208,26,52),(0x56617bb3730044ca,26,55),(0x2f1112aab8ac61744,29,36),(0xcb76afccb6c5ee,29,39),(0x8f7c34e4f1b73d30,29,48),(0x768a9936e8bf3074,29,53),(0xf23f6d20ebf0ac98,29,57),(0x5a36d1e325303a70,30,52),(0xe2ac54b521e97018,31,52),(0x18b414dd15657ad30,32,48),(0xf76a4797ea6ee8b8,32,52),(0x1a4d8949213220502,33,48),(0x1ee32e913cf6b88fe,35,46),(0xbb8a320c5e9116c,36,39),(0x23cb9a7112923e298,36,47),(0x2f7a9b1b90eff9e62,36,51),(0x2aea6bf4da5fb54aa,36,52),(0x13e8ca9666426af08,36,53),(0x28f94bdd3d3b471e4,36,54),(0x28108bdfdf4a2bca,36,55),(0x131625c324288094,38,56),(0xc81838fc23581a,39,39),(0x2331bb2a2b21cd6f,39,43),(0x138a5d909f739a8a,39,47),(0x13de02a6f8c9aa7,39,52),(0x2f8ec7214c5f035,39,53),(0x28eed11a886c698,40,55),(0x128387a15892c824,43,43),(0x47ad0e0910c7441a9,43,47),(0x170edd76b54043cf5,43,51),(0x3ccd2194c0b22b623,43,54),(0x177b5243772c91444,44,46),(0x32705060f7191d06,44,48),(0xf570ed23f9944203,44,56),(0x41de4e237cd6d6ff8,45,46),(0x3027580fec0925b75,45,49),(0x4379a7de5f201ebe6,46,54),(0x1dfd726515a4bdcf2,47,48),(0x2cbcfe4fa54fa9e94,48,51),(0x19d2999c3a1ad8812,48,54),(0x64bfa082720de562,49,53),(0x1542c57684f0b25a8,49,55),(0x72be49b11253223d,51,55),(0x34708ccfbd4bee3e5,51,56),(0x23229842d4baffde3,53,56),(0x4f2c457cb2edad074,53,57),(0x3daa7d1bf6b3dfe0,54,56),(0xfa537abf66398b01,55,55)]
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
theorem conclusion : AffineWireTree.Solves t17425 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17425

namespace W113Vega13.C00.N17426
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17426
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17426.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x1af03bf200fe9a7a64a4,0x1001010121100,[.raw 2 0x1f7775f 12 0x1390131012c060132022404]⟩,⟨2,0x630c1704f7b04c43b0a14,0x110101020011,[.raw 2 0x35ddff5 12 0x13202240401390131012c06]⟩,⟨2,0x1e469febfc9d27acd3d0,0x1001010101112,[.raw 2 0x1f77757 12 0x1310130012e020c08012f02]⟩,⟨2,0x4628a015a70953c8f45da,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201310130012c06]⟩,⟨2,0x6a999ef678d9532e80e28,0x1001020111000,[.raw 2 0x1f7f57f 21 0x139023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x953a0de8e4b660243ad4,0x1001120111000,[.raw 2 0x1f5f57f 34 0x3903901c8387d374b334b2b0229032704a624501d01b4183217321406d219012d02]⟩,⟨2,0x14bfc09c6385a6f0dc7d4,0x110101011002,[.raw 2 0x35ddd7f 12 0x1310130012f06012e020c04]⟩,⟨2,0x7564111fd05d74160c428,0x120101010001,[.raw 2 0x37dddfd 31 0x12f020f39193605342d31052e0a2c01270a240a23041a08100a0c1e013c1b]⟩,⟨2,0x243a57680becb4ccd1e50,0x110101021110,[.raw 2 0x35ddf57 10 0x1350201040133020c04]⟩,⟨2,0x21e2c8bb80901e3551204,0x102100111100,[.raw 2 0x37df55f 10 0x1380135012e06012b02]⟩,⟨2,0x33388b46abc81512f1d9a,0x1001010120001,[.raw 2 0x1f777fd 10 0x133020c040135020104]⟩,⟨2,0x146dc76b2dfc663ac7144,0x1021010101110,[.raw 2 0x1f77757 31 0xf39193605342d31052e0a2c01270a240a23041a08100a0c1e013c1b012f02]⟩,⟨2,0x5083d8bbbdfbe21fd168c,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c2d012a012946240a210a1f0e1b0a187811013902]⟩,⟨2,0x325f1f941e98892bb5470,0x1001010100211,[.raw 2 0x1f777f5 8 0x12e020c04013502]⟩,⟨2,0x36d2fd8b61a2d9b741c8e,0x120100111100,[.raw 2 0x37df55f 8 0x135022204012b02]⟩,⟨2,0x20303b1027fc28395246,0x1001010100112,[.raw 2 0x1f777d7 12 0x12e020c0401310130012f06]⟩,⟨2,0xe3be3b702d612ad7f1c4,0x100102111100,[.raw 2 0x37df55f 10 0x1310130012c06012b02]⟩,⟨2,0x95d8668609f6d1bcfc50,0x1001010120011,[.raw 2 0x1f777f5 10 0x133020c020106013502]⟩,⟨2,0x3e79e9048ff6592b17408,0x120111100,[.raw 2 0x3fdf55f 33 0x1390135012e02240814380f370a330a30052f232b021d02130610120e020d4117]⟩,⟨2,0xfb0d5849ebf410de6814,0x210011000111,[.raw 2 0x3df5fd5 6 0x12d02013802]⟩,⟨2,0x49805128ec072db93be8,0x110021000111,[.raw 2 0x35fdfd5 34 0x12d0203903901c8387d374b334b2b0229032704a624501d01b4183217321406d219]⟩,⟨2,0x20e850fbece6e7295f61c,0x11012000111,[.raw 2 0x3d77fd5 12 0x135012e012b060130020c04]⟩,⟨2,0x7523a6c496243f292bbc,0x1011010200111,[.raw 2 0x1d77fd5 25 0x5360a31052f0f2e0a22021d04150210020f1e0c1915013002]⟩,⟨2,0x1c170f2d8c754db017214,0x1010101112,[.raw 2 0x3f77757 12 0x1310130012e06012f020c04]⟩,⟨2,0x3b8b242aa853d53db6fea,0x1020110101100,[.raw 2 0x1fd775f 16 0x13901340131012c012b02240c013202]⟩,⟨2,0x20dd53be2b20539e4baac,0x110121100,[.raw 2 0x3fd775f 14 0x1390135012e0224080132020c04]⟩,⟨2,0x2f519eff443f6755f186,0x1000110121100,[.raw 2 0x1fd775f 12 0x1390131012c022408013202]⟩,⟨2,0x3d6b056ac7de3a8155d8c,0x11010200111,[.raw 2 0x3d77fd5 23 0x536052f0f2e052d021d04160214020f14110130020c04]⟩,⟨2,0x18b3a231c2812a3b9e0e6,0x100101211000,[.raw 2 0x37ddd7f 25 0x1300205360a31052f0f2e0a22021d04150210020f1e0c1915]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17426.length) := [(0x12599f45da9008f55193ac,1,33),(0x57feea6681bbdcd3603f2,13,55),(0x21be09c057eb862efd6d0,14,14),(0x7b4ca30cd76404dc194b0,14,31),(0xb68798cfbcaccba6d530e,14,55),(0x19df743260b49b0536cf18,14,56),(0x2eb4f6424f1712884a7f0,15,48),(0x23209ab9a32c83943ed3be,16,49),(0x4fc555ae9a607eaa392a,17,39),(0x13249d7d202fa06094c53a,17,56),(0x8f366751ed4ec37872082,18,45),(0x1ed7c8931ea009b0402b24,18,57),(0x17ce546dd659052152cac,19,33),(0xbd8274a944382e78fb1e,20,48),(0xcfca5e8c5b9597a00141a,20,52),(0x11569f265bc83b0d641e8e,22,55),(0x7719f6245a65c2dc4f87a,23,52),(0x5abe63a29af63f5ce2e54,23,57),(0x66acc3ed68a00ca1b8666,24,52),(0xf818c276f5224891b9870,24,57),(0x7cf88c492dd52d2a2396a,25,49),(0xdd34c26bf00b82d879990,26,46),(0x54f75808241e8afcd87d6,26,48),(0x78ae36c74ba8e4d6c74a,26,55),(0x9eecbeb97b5ead38ace18,28,36),(0x73b8a28848bf89800417c,29,29),(0x17cd9846ac9a7a3a4a38,29,39),(0x2161bd09c4ed0966707ae,30,46),(0x112f19ed6b5da3c07003a4,30,52),(0x7edab1378aacd77f15dee,31,50),(0x1f5838fb4d1fca024c196,31,52),(0x1338544df18ba089483534,32,36),(0x2214ecd10dad7f32d70a8,32,48),(0x30f6e756783be512148aa,32,52),(0x2468897b3be6cd28f34950,33,48),(0xd8c53ab51d8b24b5fc43e,33,52),(0x72e0b60a7265223251b24,36,38),(0x24d5222a3b2a03cd8688e,36,39),(0x4e012b58609891f50d36a,36,54),(0x28d1c5f0231a859b50d12,38,46),(0xfced8f024f5080680bcc,38,48),(0xe1f39b2564361085e2c9,38,52),(0x7c340aa42b19eb04b57,39,39),(0x2cc584893173c1a55a7d3,39,43),(0x3faa2101b5816050e61ce,39,44),(0xf61cefa344213b347094,39,46),(0x2dc2dbdfb08876466715,39,52),(0x58c5611bdb7055fe2404,40,43),(0x2e005aef26dbe93eaa0d,40,55),(0x590b7c797dafe3f28512,40,57),(0x1b0b764713490528e20ff,41,48),(0x11213a65fd3af2ea9ac72,42,43),(0x18cc708c1d301d3a546a2,42,46),(0x2aa531ed678bb97c6b64ae,43,43),(0x270095ac304c48fa869b5,43,54),(0x8625e8c0e02e0d96f48c8,44,56),(0x1569bd4c95c233d7bb9879,45,49),(0x6d1399bbb418e26af3d78,46,46),(0x7a300491f2fce22bdf2e9,47,55),(0x959e3699c7d48d39c0b81,51,51),(0xc8b0bfdc9d3118c63a048,51,55),(0x1a91f39cccf8d378cad91c,51,57),(0x43c176053115c59871e7e,55,55)]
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
theorem conclusion : AffineWireTree.Solves t17426 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17426

namespace W113Vega13.C00.N17430
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17430
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17430.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x4a99418fc8bffd1da50c,0x1020110101100,[.raw 2 0x1fd775f 27 0xf3a05380f3405330530192b021f02180210020f020e1417013202]⟩,⟨2,0x238eb65e4bb44cada068,0x110121100,[.raw 2 0x3fd775f 8 0x138020132020c04]⟩,⟨2,0x717b3fa70e84e4a1d284,0x1000100121100,[.raw 2 0x1fdf75f 27 0x13a024b387d3301c83203270226321f141e141d141a640d02f715]⟩,⟨2,0x40defeb512341fda114,0x1000100111200,[.raw 2 0x1fdf57f 22 0x13a02193519337d327d2e01270426321f3c0e029311]⟩,⟨2,0x3bbf93f8e0f65295812a,0x1000100211100,[.raw 2 0x1fdfd5f 36 0x13a024b3403f43201e13004bf2e01962d01e12b0b2914280e2704a623501f3c10079d19]⟩,⟨2,0x34f007275626dbd319b2,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1370130012b020308012d02]⟩,⟨2,0x53b64b9a0aba00efb7b0,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x1370130012b06012d020304]⟩,⟨2,0xb47dd3dc79154888aa5e,0x20110101100,[.raw 2 0x3fd775f 12 0x1380134012b060132020c04]⟩,⟨2,0xb3117a2037711712f70,0x110110201100,[.raw 2 0x35d7f5f 18 0x134020704013a01320130012e012b020c0c]⟩,⟨2,0x54ce53a7a47e0674ba00,0x1001010110002,[.raw 2 0x1f775ff 10 0x133020c040139020304]⟩,⟨2,0xe234fd42d0a0ea9fc18,0x1001010111002,[.raw 2 0x1f7757f 10 0x133020c020306013902]⟩,⟨2,0x15d43c0269b94787c582,0x110101021110,[.raw 2 0x35ddf57 10 0x1350201040133020c04]⟩,⟨2,0x4a453887262d21cb086,0x1001010211001,[.raw 2 0x1f77d7d 16 0x133020c0203060134012c012b020108]⟩,⟨2,0x2b7a37fc1fbf9611e9e2,0x111011020011,[.raw 2 0x3575ff5 27 0x4b387d3301c83203270226321f141e141d141a640d02f715013a02]⟩,⟨2,0x11efb5db0e0e4720406a,0x1000100121110,[.raw 2 0x1fdf757 14 0x13a02010401350133012b020b08]⟩,⟨2,0x354df196aecad275c498,0x110011001211,[.raw 2 0x35f5f75 8 0x12d020304013702]⟩,⟨2,0x244a58358b8874808f42,0x110101200110,[.raw 2 0x35ddfd7 16 0x134012c012b0201080133020c020306]⟩,⟨2,0x2b19c611568ce1f65eb6,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d0201370130012b020308]⟩,⟨2,0xc1967257aea5c159138,0x1001001210011,[.raw 2 0x1f7ddf5 18 0x13a01320130012e012b020c0c0134020704]⟩,⟨2,0x131b8f141a21d638675c,0x121001010011,[.raw 2 0x377ddf5 27 0x132020f3a05380f3405330530192b021f02180210020f020e1417]⟩,⟨2,0x3ee51944179f4c4736e0,0x111001020011,[.raw 2 0x357dff5 8 0x132020138020c04]⟩,⟨2,0x4631237bc28570f3e18,0x1000100211110,[.raw 2 0x1fdfd57 37 0x13a020104323601af340293333232193001fa2d7d2b012a0628082732233c12140e02f71b]⟩,⟨2,0x558778395a38fc1ee7e,0x1011011001012,[.raw 2 0x1d75f77 14 0x12b020304013a012f012e020b08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17430.length) := [(0xdf0af775ee0ec8286e6,1,39),(0x30db9dc7865c55c2421a,3,38),(0xa94a84ee3f9c8df3a64,3,39),(0x87c4c8da0d5e3279103e,3,40),(0x1f558ed67c14795a3230,11,13),(0x2869281ce3e9a23ae710,13,14),(0x9e5cc426c2f9c51d7c4,13,16),(0x77fff6a9b4681eb512e4,13,18),(0x90e892e52637ad5d3106,13,43),(0x963934e102f78cc8e760,13,49),(0x1132e550adb1e0f159b8,14,14),(0x160a45c38fd2c4a25238,14,16),(0x747479e577e723a1c348,15,52),(0x269539e2da9bae517bd9c,16,35),(0x170b7d7c970fe5510056,16,58),(0x5576edce5363076228e,17,39),(0x7c5b6bffa8560e9ee0d0,18,50),(0x367ec4db44cf9c9a7e91e,18,58),(0x1373ba0d992dbf4f6a350,20,46),(0x2ab7a77837f30bef5488,20,58),(0xb1f8e0948ddebd1eafb0,22,36),(0x211ac1367044dbc7c05ae,23,46),(0x44c0bd14e0e788e1abf90,24,35),(0x1c4b4c73db05258b99d14,24,52),(0x15b9d5831a53a36825034,24,58),(0xb4c7c478abc960da6c60,27,46),(0x8a4c832be7347f646eb6,27,48),(0x12e6301889392cafd4a96,28,48),(0x4a8fbb9a082162aac51c,29,29),(0xc5661d2def94220cd2d0,29,33),(0x4d8edf5a4a58340e93c,29,39),(0x20d9cc134037f33986b4,29,50),(0x4fcd58debc3dce8aedce,29,54),(0x2a7c47e6f512732979c6,30,46),(0x1fc4d4bb3ec4e20fd872,30,48),(0x4f7eb71f19d4371321dc,31,31),(0x45db2aca12bb22ef0e24,31,50),(0x101c402845837ac4922e2,31,52),(0x3127d8ffedf6e459a78d8,32,36),(0x4a1af9eba77b8879fe6,33,39),(0x16389de33a2484efb17f4,33,49),(0x13d5478f29d25eb852918,36,54),(0x15b474dc57a322ddbd68,38,43),(0x2d48f94d0ecc9e24b92,38,49),(0xb99de88b29d07b006ec,38,52),(0x7439e7e49138c67a25,39,39),(0x2dc6624823c97d3a561c,39,43),(0x94ec029dc15594765a7,39,46),(0x8d47def7d1d6532da58,39,48),(0x2f890abdfcab4fb4ee4d,39,50),(0x30da043470d8a673554,39,53),(0x3daf8e43e2575cf288c1,39,58),(0x2b4d7fb5f5b696aa2b5a,40,43),(0x6095fd1335351398812,40,48),(0x1838d888974e948710d6,40,51),(0xadbae581434ca0eb2f3,40,58),(0x1982b730bf66c9bfbc43,41,43),(0x18336800dcdc23a8d4ac,41,48),(0x1131a277aa07a1d9863c,41,51),(0xf7ff718aca4bfca6f7a,41,52),(0xb6614a626220e801fc5,42,46),(0xd60ccae8f760e4a285a,42,48),(0x2c4a1406321c154098ea,42,52),(0x78cb521e9e6590ab438,42,58),(0xafbf66e91ab06deffb3,46,54),(0x3dce20467fd884142cf2,51,54),(0x8fdcaec7b07b29fccb0e,52,56)]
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
theorem conclusion : AffineWireTree.Solves t17430 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17430

namespace W113Vega13.C00.N17432
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17432
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17432.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1c6edab66b6aef070f0,0x1002100111100,[.raw 2 0x1fdf55f 8 0x137020304013a02]⟩,⟨2,0x9cd04abb1c597bde6e,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x1370130012b06012d020304]⟩,⟨2,0x39f9093a6fdfa99074,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1370130012b020308012d02]⟩,⟨2,0x1233e6df1893fd2b950,0x110101001112,[.raw 2 0x35ddf57 10 0x1390203040133020c04]⟩,⟨2,0x1998047cb07bc4c55e6,0x1001010110002,[.raw 2 0x1f775ff 10 0x133020c040139020304]⟩,⟨2,0x16b99fb1fc8dbeb0ee,0x110101201110,[.raw 2 0x35ddf57 34 0x413b0182392d362d34143201823008275a232e21241e2c160a1302e3190133020c04]⟩,⟨2,0x2b6e82e85ff55324ec,0x1001100110200,[.raw 2 0x1f5f5ff 8 0x13702012d020304]⟩,⟨2,0x349da602d96628b5b6,0x1002100110100,[.raw 2 0x1fdf5df 8 0x13702013a020304]⟩,⟨2,0x2887c3db3c2d5fa106,0x120100111100,[.raw 2 0x37df55f 21 0x53b0f3405330a32022102200218040f1911012b02]⟩,⟨2,0xb9b185d11807c848da,0x112011000011,[.raw 2 0x35f5ff5 8 0x13a020137020304]⟩,⟨2,0xb5cd963cf1b7f6bc78,0x1021011000011,[.raw 2 0x1f75ff5 21 0x12b02053b0f3405330a32022102200218040f1911]⟩,⟨2,0x2bdfb74de4397e3c002,0x20110101100,[.raw 2 0x3fd775f 12 0x1380134012b060132020c04]⟩,⟨2,0x6919b75aa2ae48f5b2,0x1020110101100,[.raw 2 0x1fd775f 12 0x1380134012b020c08013202]⟩,⟨2,0xe8cd7b6fe83a508dac,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x10035024cee691f9ec8,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d0201370130012b020308]⟩,⟨2,0xd42f5f95906a7862ac,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020137020304]⟩,⟨2,0x3a89e7b667620c4c8,0x110010201111,[.raw 2 0x35f7f55 14 0x12d022202030601370130012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17432.length) := [(0x2d1db41258f420e67c,3,40),(0x51247c0e6b800b2ab10,11,14),(0x2c5010453d4233879d6,13,49),(0xee06d4288a5e1ffd0,14,29),(0x4cfc7ede8c5983a979e,14,49),(0x33e6810c6d0df9791aa,15,49),(0xe61cda66bca435088c4,16,35),(0xd9231b1c7bf4c7278,16,43),(0x28156ff695f5e826026,16,47),(0x22157beaff410a6d4c8,16,51),(0x1fbbf993c1180b70f42,16,59),(0x8d1613e93c2d2a9932,17,49),(0x13b1c27044caca812be,18,49),(0x21baec8b2b51c5cff8,18,50),(0x5689765010e747d27e,18,54),(0x16840deb3f8ae3f4f92,18,55),(0x21e30e2e98b030af0b8,18,59),(0x218b999260ff30dbb0,19,55),(0x1e78f2241274e3f1a46,19,59),(0x1c57d0d535088b9b8ba,20,43),(0x1a39690f657545aa26c,20,52),(0x1a2fccaa1b99063be0e,20,59),(0x2c49990ac257db4d440,22,51),(0x2ce1ff4971de10b34ea,23,43),(0x3c7077d67735fe65440,23,52),(0x1b155663fd9746101ce,23,59),(0x732d84fa4eb09e5010,24,35),(0x502447f1bba7285f576,24,43),(0xd3f01e2c34e603cd5a0,24,52),(0xc49a4e4ea5e033ef186,24,59),(0x400d06509578b43d02a,25,51),(0x145fdc789d595210272,26,48),(0x7e33a5322b09196262,26,49),(0x1ed4ccade3f15df0bb8,29,50),(0x3643f8f18cc2a07db1e,29,53),(0x896ad9dfe4c69214,29,55),(0x2ef6f93cfdd7b9f928c,29,57),(0x4e48f2b92cab041508,29,59),(0x910d00fd11ad8875e2,30,51),(0x14c4c911ed6f977701c,31,36),(0x2d0383c70af215523fe,31,49),(0x590da38565bec960702,31,52),(0x3d97d4f0c45d63a3500,31,59),(0x3efff8e5eac7f498a84,33,36),(0x74d121be3d3ee3e0a1c,33,48),(0x506c9ed9c5b246e6f02,33,49),(0x183e0331fc869db55bc,33,59),(0x9b66832cb5069a5f5c,35,39),(0x15952c840350150e3f62,36,45),(0x357602372c5563d84a4,36,47),(0x809061618e511d194c6,36,52),(0xf407740dc4ab134d4a8,36,54),(0x6b97ced9ab44a282274,36,57),(0x1aee99996ebe0098a4,38,46),(0x620949d2eaf13176c,39,46),(0x2a624f0cb1e031d826,39,54),(0x3fb66dfb30da1367cf,39,57),(0x255fd9974c9e794d62,40,43),(0xdbdbc7459ee90edc54,40,48),(0x5f98e7b582cc38d305,40,51),(0x4634e600aefa1460d,42,52),(0x5902ffb938fb40850,42,59),(0xdf1c99c9b70cf1ee42,43,43),(0x36478b90ddae208fd77,43,51),(0x30d08868701002aa40a,44,46),(0x432e0d7a4d774603328,45,46),(0x2f683bf51092851545,46,53),(0x3d1000f3413f6145e6b,46,54),(0x7d95421b97e9f1fbd9f,46,56),(0xb0f4960f3641781479,47,48),(0x97ebec6dc0f642ba7b6,48,55),(0x5416fc66c0b41ca1031,51,51),(0x1decf758212d30a9a05,52,52),(0x5711b66d9d041c54354,52,56),(0x77e9941ee70b19823a0,52,57)]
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
theorem conclusion : AffineWireTree.Solves t17432 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17432

namespace W113Vega13.C00.N17434
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17434
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17434.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0xc087aff38a42811f4e5d7e,0x110101020001,[.raw 2 0x35ddffd 8 0x12f02013c020204]⟩,⟨2,0x20aa0751cfd84675887390,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1370130012b020308012d02]⟩,⟨2,0xb96f49710fca2af37a878a,0x1001210111000,[.raw 2 0x1f7757f 14 0x13c013b0137022402030a013902]⟩,⟨2,0x17a1eabfe7e3fe762120d06,0x120101010001,[.raw 2 0x37dddfd 27 0x12f020f3c05380a370f361e31052d012714230221041606103717]⟩,⟨2,0x109f72c8904f865f93496be,0x1001010110002,[.raw 2 0x1f775ff 10 0x133020c040139020304]⟩,⟨2,0x668de4cb6a4c04717d8b82,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x1370130012b06012d020304]⟩,⟨2,0x5b7923bd37a8c826114e4,0x100102111100,[.raw 2 0x37df55f 8 0x130020204012b02]⟩,⟨2,0x50553966e7a7120f9bf0e8,0x110101001112,[.raw 2 0x35ddf57 10 0x1390203040133020c04]⟩,⟨2,0x5ca45a65f74a9d540d995e,0x1001010120001,[.raw 2 0x1f777fd 10 0x133020c040135020104]⟩,⟨2,0xacfc906a88d24d70ce5c1c,0x120100111100,[.raw 2 0x37df55f 21 0x53c05370f340533053204210220040f1911012b02]⟩,⟨2,0xb78502c765c18ec2ca33ec,0x1021011000011,[.raw 2 0x1f75ff5 21 0x12b02053c05370f340533053204210220040f1911]⟩,⟨2,0x10131e847229f2f461fc4f8,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d0201370130012b020308]⟩,⟨2,0x3e3b10e28044a837f4822c,0x110201000111,[.raw 2 0x35fdfd5 14 0x13902013c013b0137022402030a]⟩,⟨2,0x2390f2638b538d7017e944,0x1001100111200,[.raw 2 0x1f5f57f 8 0x137020304012d02]⟩,⟨2,0x5a9497ceaab7a6dfbbc8,0x1001120111000,[.raw 2 0x1f5f57f 14 0x13c013b0137022402030a012d02]⟩,⟨2,0xb0ba6f05d58a7ecc89e894,0x1002100111100,[.raw 2 0x1fdf55f 8 0x137020304013a02]⟩,⟨2,0x1dfb21afafe91584f0b72c,0x110101021110,[.raw 2 0x35ddf57 10 0x1350201040133020c04]⟩,⟨2,0x2d0ba50183ff456fc932c0,0x20110101100,[.raw 2 0x3fd775f 12 0x1380134012b060132020c04]⟩,⟨2,0x1222d459ae2ca5dfea59ae,0x10110201100,[.raw 2 0x3dd7f5f 16 0x1380134012b0601320130012e040c08]⟩,⟨2,0x32e81860a219917d3288da,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138020c04013a02]⟩,⟨2,0x97780a3857f3319885a1e2,0x1020110101100,[.raw 2 0x1fd775f 12 0x1380134012b020c08013202]⟩,⟨2,0x4493a0c16e8f9b3ed8a45e,0x1001010100211,[.raw 2 0x1f777f5 8 0x12e020c04013502]⟩,⟨2,0x190495e26c46429f03799e,0x110101201110,[.raw 2 0x35ddf57 33 0x143905370a3619341e30052e03271e2428231621061908161e015a1b0133020c04]⟩,⟨2,0x23e64cafeb9e13eb6dffba,0x1021010101110,[.raw 2 0x1f77757 27 0xf3c05380a370f361e31052d012714230221041606103717012f02]⟩,⟨2,0x1c698c5d63d8e0610bf900,0x1010100211,[.raw 2 0x3f777f5 8 0x12e020135020c04]⟩,⟨2,0x50beba74f3f14cec597a98,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020137020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17434.length) := [(0x2d8afaa181923c81e65f1b0,11,14),(0x550244c72006ca9d793260c,11,26),(0x99edd5da688ec19ad7b3c0,11,33),(0x2fcb66646786879260f46a4,12,26),(0x1397f39ced8a65e6afc5aa8,12,40),(0xdd62129e0a2cdcb4e61484,14,14),(0xa5ab289f919c791aa05a2,14,49),(0xa849d0b6b40646ac95d4b4,15,46),(0x20d13ca2d7384b602ac83a,15,52),(0x9c200ba1c4bdb740e791e8,15,60),(0x254c27f6cf6b3eecc4fba4,16,26),(0x1d958189da966cc434cee20,16,46),(0x2ec7b0d980604576ecdb6,16,49),(0x167f34b5344c39c9d4ed4b8,16,60),(0x28ae2db27262032e3f13e88,17,60),(0x525e7121246cc66482c0ff4,18,35),(0x992e2fe655c12ab565eecc,18,54),(0x13823c59703c92937f32b7c,18,60),(0x23aa914c4e5213042abb7d2,19,53),(0x16af93f3ea5c30957280058,19,55),(0xd96254bc906b859f9ded1a,21,52),(0x408ad68ea74cafb1a9233a,22,59),(0x723bab9cfb0e1b7d80b4c8,23,48),(0x312d9059009b1823f52048a,23,60),(0x4c1bbbadb4361d03af8fda,24,43),(0x3b4b3d8d036d2dd5868a52,25,52),(0x1dfce4829df597daf891a2,25,59),(0x23d07b5c3de63bd9598d8c,26,49),(0x32f7e7420c1083e0685acc,26,60),(0x399debd5329dabf4d1cbac,29,33),(0x47e42a77ee89d18f6f2154,29,47),(0x400156fc718a4b47d865a6c,29,48),(0x1fdae89d9c628e40069a368,29,50),(0x179019eff13c20beb50e1b4,29,53),(0x2e4a6ff543aa32ae77a70c,29,54),(0xb083bce50d47cd18636c4c,29,57),(0x1527353675c9d687aecd76e,30,52),(0x2c3467df5c01623a891f94,31,31),(0x157636ab140d6bec89f900e,31,45),(0x1548f0dec1a250d73cdd482,31,49),(0x244ccd2fbc303ba56ac3f8c,31,52),(0x8e809af5366652b4cfafbf0,32,36),(0x34e794966a6bb50f72e948,33,33),(0xa1abe6c16c80760bbe1cc0,33,48),(0x28751c3dc4144a75438db8,36,39),(0x3c6e9c7454414e1cdfbb31e,36,54),(0x627f50be543acce015be55,38,48),(0xcabbcfd96d8436e91429bf,38,52),(0xa2584859ead61ea16be455,39,43),(0x4edc583dcbc23aedbc8758,39,46),(0x66af26f337743cb7a9d1fa,39,55),(0xcc2ecbb0538809e18e316,41,48),(0x3fd511db691c8a5ffb6e8,41,52),(0x1aebc36a87c3dd5434a0dd,42,51),(0x52eeb1304f4f93bc432931,42,60),(0x15768138011167dabbaba72,43,43),(0x7259dd9713db0e980820ad3,43,51),(0x10a3ec2a0c67a8688b57b8b,43,54),(0x641e3685168de1c998ff09d,43,59),(0x3b7f2ecc2cec36e29012e30,44,46),(0x171dbb74cf66b72bf446ab,45,49),(0x19b0ade8bc868d556c95068,46,54),(0x903a057ea382eb748095d53,51,51),(0x3950a4490f9829ce3954f06,52,56),(0x147e776a6f1e8ea14b7de01,55,55),(0xe373de499deabb9a4ae8cd,59,59)]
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
theorem conclusion : AffineWireTree.Solves t17434 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17434

namespace W113Vega13.C00.N17435
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17435
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17435.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x763ad17,0x110101001112,[.raw 2 0x35ddf57 10 0x1390203040133020c04]⟩,⟨2,0x705f02b,0x1001010110002,[.raw 2 0x1f775ff 10 0x133020c040139020304]⟩,⟨2,0x52586f3,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d0201370130012b020308]⟩,⟨2,0x1350fee,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x1370130012b06012d020304]⟩,⟨2,0x227b03,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1370130012b020308012d02]⟩,⟨2,0x3bfa204,0x1001100111200,[.raw 2 0x1f5f57f 8 0x137020304012d02]⟩,⟨2,0xd59e51,0x1002100111100,[.raw 2 0x1fdf55f 8 0x137020304013a02]⟩,⟨2,0x7e27f74,0x20110101100,[.raw 2 0x3fd775f 12 0x1380134012b060132020c04]⟩,⟨2,0x7344e27,0x1020110101100,[.raw 2 0x1fd775f 12 0x1380134012b020c08013202]⟩,⟨2,0x6fd29a3,0x1011021000011,[.raw 2 0x1d7dff5 8 0x12b020138020b04]⟩,⟨2,0x8233b6,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020130020204]⟩,⟨2,0xa2a982f,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x15e1763,0x112011000011,[.raw 2 0x35f5ff5 8 0x13a020137020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17435.length) := [(0x852dd,0,0),(0x10a7e8,0,1),(0x10a5cf,0,2),(0x10a792,0,3),(0x10a96d,0,4),(0x10a9b1,0,5),(0x10a51f,0,6),(0x10a65e,0,7),(0x10a681,0,8),(0x10a897,0,9),(0x10a786,0,10),(0x10a5f1,0,11),(0x10a983,0,12),(0x84f06,1,1),(0x10a027,1,2),(0x10a71a,1,3),(0x10a04a,1,4),(0x10ad27,1,5),(0x10a70b,1,6),(0x10ae0a,1,7),(0x10a4b5,1,8),(0x10a45b,1,9),(0x10ab7a,1,10),(0x751c0acf,1,11),(0x10a684,1,12),(0x6d2bbebc,1,24),(0x11bf68d7,1,31),(0x3d837bbb,1,36),(0x2da0b1e0,1,52),(0xe9ce00,1,60),(0x84eff,2,2),(0x10a767,2,3),(0x10a290,2,4),(0x10b1e1,2,5),(0x10a4ba,2,6),(0x10b009,2,7),(0x10a195,2,8),(0x10a3ea,2,9),(0x10a8e5,2,10),(0x10a1aa,2,11),(0x10aa9c,2,12),(0x853b2,3,3),(0x10a6ad,3,4),(0x10a793,3,5),(0x10a756,3,6),(0x10a7d1,3,7),(0x10a769,3,8),(0x10a690,3,9),(0x10a7af,3,10),(0x10a776,3,11),(0x10a6c8,3,12),(0x651e613,3,26),(0x197697a7,3,33),(0x3244d926,3,49),(0x85150,4,4),(0x10a738,4,5),(0x10ab4c,4,6),(0x10aad5,4,7),(0x10a85a,4,8),(0x10a5e4,4,9),(0x10aa4b,4,10),(0x10a200,4,11),(0x10a54e,4,12),(0x84dd9,5,5),(0x10ab58,5,6),(0x10a036,5,7),(0x10adbc,5,8),(0x10a88e,5,9),(0x10a8de,5,10),(0x10af4c,5,11),(0x109f63,5,12),(0x851c0,6,6),(0x10a591,6,7),(0x10a5ce,6,8),(0x10aa46,6,9),(0x10a687,6,10),(0x10a488,6,11),(0x10ac24,6,12),(0x84e13,7,7),(0x10ab88,7,8),(0x10ad1b,7,9),(0x10aa3a,7,10),(0x10ae4e,7,11),(0x10a2d5,7,12),(0x850ba,8,8),(0x10a866,8,9),(0x10a4e4,8,10),(0x10a5cf,8,11),(0x10ac27,8,12),(0x851a4,9,9),(0x10a507,9,10),(0x10a147,9,11),(0x10aa2a,9,12),(0x850d9,10,10),(0x10a9ed,10,11),(0x10aac9,10,12),(0x85082,11,11),(0x10a863,11,12),(0x108419,11,33),(0x8273db34,11,49),(0x1b212ce5,11,54),(0x850c2,12,12),(0x2be905da,12,24),(0x47fd1d6b,12,46),(0xff02a93,12,56),(0xd5383e0,13,46),(0x473f77a,13,49),(0xa2a6c2,14,46),(0x11e9bbb,15,46),(0xd1fdea8,15,48),(0x22b267fb,16,35),(0x17a97363,16,60),(0x11a5129b,18,48),(0x649e9c1,22,48),(0x44a3b82,24,43),(0x43169ac6,24,52),(0xd02a40f,29,45),(0x737faab,29,48),(0x277b44a,29,52),(0xfa1e5,29,54),(0xb296054,29,60),(0x16987749,31,52),(0x243dd68e,33,36),(0x4acbcd,33,39),(0x3cb9263,33,49),(0x66fdb6d,33,59),(0x4dd4ba9,34,48),(0xd2b63982,35,36),(0x5c1b82b,35,39),(0x40505b5e,35,46),(0x84e89d24,35,49),(0x1a3ec591,36,45),(0x5bb92cc2,36,52),(0x3909870f,36,54),(0x68ca40f,36,57),(0x938cbb,39,57),(0x2b5c70,39,60),(0x2200ce5e,43,52),(0x3ce7791,44,46),(0xb2a6e09,45,46),(0x21bc373b,45,49),(0x177ce711,46,51),(0x4106785,46,53),(0x3c0d4f47,46,54),(0x2b69cef,46,55),(0x1e49fc1b,46,56),(0x19bacfc7,47,48),(0xaea88d,47,49),(0x3a793cf5,48,50),(0x19263040,48,51),(0x3458eaa4,48,52),(0x1e8ddf45,48,54),(0x30c53da0,48,55),(0x141a0014,49,51),(0x1abcbf1b,49,53),(0x17db4b5,49,59),(0xbcdb823,54,59),(0x4383a0f,57,59),(0x559795a,58,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2d06c,![11,9,24,3,9,-16,0,-4,-8,3,-16,40,-1]),(0x3dc63,![9,4,9,-1,-15,-13,17,28,15,-40,-7,-5,-5]),(0x82aa7,![11,31,38,0,5,-40,19,-20,19,2,-9,26,-24]),(0x7c152,![5,-18,-20,0,-10,35,-7,40,-9,-30,-20,-30,22]),(0x38b3456,![1,0,3,0,4,0,-4,-3,0,2,-2,1,1]),(0x102b96,![5,-11,27,0,-17,-30,-3,-34,40,0,36,-2,-35]),(0x7fb076c,![0,4,-1,0,0,-4,4,-2,3,0,2,0,-2]),(0x48b0d,![14,-40,-23,-3,-38,-2,25,25,-7,-5,18,-8,-23]),(0x155a3f,![1,19,32,8,-25,2,-16,12,-1,-36,9,40,-27])]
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
theorem conclusion : AffineWireTree.Solves t17435 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17435

namespace W113Vega13.C00.N17436
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17436
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17436.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x3e9edab916d247ff8fae,0x110101020011,[.raw 2 0x35ddff5 12 0x13202240401390131012c06]⟩,⟨2,0xca7e547f81f03317d4c0,0x1001020111000,[.raw 2 0x1f7f57f 21 0x139021938232d022a46240a210a1f0e1b0a0d7811]⟩,⟨2,0x36842c5d249a34f9c0aa,0x1001010121000,[.raw 2 0x1f7777f 21 0x139022337052f232d01291a21021d021902104611]⟩,⟨2,0x56cdbfb1866c07408060,0x1001102110000,[.raw 2 0x1f5f5ff 14 0x1370130012b0601310130012d06]⟩,⟨2,0xb166bde80a304b8c3cea,0x120101010001,[.raw 2 0x37dddfd 25 0x12f020539053805371436233101271423041a081014013715]⟩,⟨2,0x48130010a82aa5925f5e,0x1001010120001,[.raw 2 0x1f777fd 10 0x133020c040135020104]⟩,⟨2,0xdc8553ca7a2ccde6be2,0x1110101020011,[.raw 2 0x15ddff5 14 0x1320224020c0601390135012e06]⟩,⟨2,0x4aa45493616593d1e086,0x100102111000,[.raw 2 0x37df57f 10 0x130020131012c012b06]⟩,⟨2,0x96b16ca178a0e1dc694,0x110101021110,[.raw 2 0x35ddf57 10 0x1350201040133020c04]⟩,⟨2,0x111d5a8a08ecc5cfb6f0,0x120100111100,[.raw 2 0x37df55f 23 0x539053805370f340a320a2204210220040f1e13012b02]⟩,⟨2,0x174118da0f9721c02db2,0x1021010101110,[.raw 2 0x1f77757 25 0x539053805371436233101271423041a081014013715012f02]⟩,⟨2,0x160175eb573a22d4d7ac,0x1001010100112,[.raw 2 0x1f777d7 12 0x12e020c0401310130012f06]⟩,⟨2,0x7f435359b219ea92012,0x1001010120110,[.raw 2 0x1f777d7 16 0x1390137012d02010801310130012f06]⟩,⟨2,0xbb8538e8cfaefb261c,0x21010101110,[.raw 2 0x3f77757 18 0x13901350134012e012b02010c012f020c04]⟩,⟨2,0x5275577ca76b02318c3e,0x120111100,[.raw 2 0x3fdf55f 8 0x13802012b020b04]⟩,⟨2,0xd1c8d8bac7cb5096a28,0x110012001111,[.raw 2 0x35f7f55 14 0x1310130012d0601370130012b06]⟩,⟨2,0x71dff534bb9b0b2c0e6,0x1000110121100,[.raw 2 0x1fd775f 8 0x138020c04013202]⟩,⟨2,0x2d98f8ef0f7ec273acf6,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201310130012c06]⟩,⟨2,0x4f02e0970e5e122cc3e,0x20110101100,[.raw 2 0x3fd775f 12 0x1380134012b060132020c04]⟩,⟨2,0x6847b39ce7218ffd86e2,0x1020110101100,[.raw 2 0x1fd775f 12 0x1380134012b020c08013202]⟩,⟨2,0x279c8e439613252516ec,0x1010101112,[.raw 2 0x3f77757 12 0x1310130012e06012f020c04]⟩,⟨2,0x480bc2e18523040ee0de,0x1001010100211,[.raw 2 0x1f777f5 8 0x12e020c04013502]⟩,⟨2,0x1bc63484f21203ed568,0x110101011002,[.raw 2 0x35ddd7f 12 0x1310130012f06012e020c04]⟩,⟨2,0x1a7757db8144826d7c30,0x1100101211000,[.raw 2 0x17ddd7f 23 0x130020c040536052f0f2e052d021d04160214020f1411]⟩,⟨2,0x5d99ba91821cd606a232,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d02013701310230012b08]⟩,⟨2,0xa659182f5528da4d3f2,0x1011010020111,[.raw 2 0x1d77fd5 16 0x139013701320131012d02240c013002]⟩,⟨2,0x7bbfcef67f6c0ff7740,0x1010200111,[.raw 2 0x3f77fd5 26 0x12e020539373605343c30052f052b02281621161001e60c7315]⟩,⟨2,0xa30c3310e639fb18d72,0x11010200111,[.raw 2 0x3d77fd5 23 0x536052f0f2e052d021d04160214020f14110130020c04]⟩,⟨2,0xd45995362db0a6df3b6,0x110010201110,[.raw 2 0x35f7f57 18 0x1390134012d02010801370130012b020008]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17436.length) := [(0x3deacbb276c77c7f47f0,1,39),(0x13e659410605a5fb44e0,13,18),(0xa83d29802e888f4020f4,14,14),(0x14ddab9fd41f210d424c,14,29),(0x51fd4a814fa3b4b2d0e,14,39),(0x6ac7291bc06843604bd0,16,17),(0x3e8bccbec2818a94db28,16,18),(0x199e1c352daf13f49b08a,16,49),(0x40614c9707a8a01e1aa6,16,52),(0x4b7f630845adc599bb2c,17,19),(0x3e344fe213e377ea9f8,18,25),(0x1bc33ded4bfb0c8db94e8,18,35),(0x5e9354add5870e489ae,18,45),(0x5812c759045d41c11c04,19,33),(0x41654100696e9c3b9ea6,19,55),(0x1abdfbafc19aea4005568,20,36),(0x34361016ea8d4db92fd4,20,52),(0x1609228089bef5cd7f24c,21,36),(0x2c8b352f04146ccb580e,21,52),(0x6af20d29bfa8a9cfaf8,22,46),(0xe0c9ad471f494346a104,23,57),(0x2bf652403cede97d66df0,24,35),(0x8a4f95479240798bbca,25,55),(0xa816438a356d4b1eef0,26,26),(0x17d23ee32d00bf3ccc94,26,46),(0x2010a8da7db3710fa2836,26,57),(0xaf8fc9fc1f73e1a2fc68,27,46),(0x71a5c731d50f517f0268,29,29),(0x26b220e78779a8b462b8,29,48),(0x4161e0345b9c0d7ade8a,29,54),(0x950fe369af01a575441c,30,46),(0x1860babead75d0bf6edf2,30,52),(0xc6e97585e6bce83adc92,31,45),(0xee694e7a3abe4988ec4,31,52),(0x1e44a717d67b95a6742e8,32,36),(0x3d98543b0c1e4538bfd8,32,55),(0x12caa173f8881e630bec4,33,48),(0x43be08c9a0d3fc56a82,36,38),(0x33ccbbc85c4562a6f070,36,39),(0x11b11936def3ce8ac250,36,40),(0x108e1b2f7c34c6ff3d92,38,46),(0x323a51b4a5f8eaece713,38,48),(0x1364081d1d37fb542c3d,38,52),(0x49fe7dc5baa3e06afe5,38,55),(0x3f209ebd5227e262fe64,39,43),(0x2327ad536dfbf3c46c8a,39,44),(0x76e17876ddf2b7f4838,39,45),(0x161424c6b343685213f,39,46),(0x17ad9902f6435b6db90e,39,52),(0x18bc972f7e0436228b59,39,55),(0x10b8d9bb6c81b394261a,40,43),(0x24db0449d75c5ec639d4,40,57),(0x13469de54ca7c7ecdd8,41,46),(0x52b4d97e1e56d351bea,41,48),(0x6f739c096f41766b350,41,52),(0x329fa4aedcd2dc65f81,41,55),(0x2a345f18cc4eae696467,42,43),(0x347e1afaf84fb393d6a7,42,46),(0x974e56a85a741b9494f,42,52),(0x55440bfd80d90a3e5b5a,42,57),(0x744ec20e4abf820f7fe7,43,54),(0x497a4f8a88a35fed0fd77,45,49),(0x1e989421100120f44901f,55,55)]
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
theorem conclusion : AffineWireTree.Solves t17436 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17436

namespace W113Vega13.C00.N17437
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17437
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17437.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x273e8ab192d32cdd507d14,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201310130012e020c08]⟩,⟨2,0x1a5e76ce7edd50d59c3568,0x1001010110002,[.raw 2 0x1f775ff 18 0x133020c040138013501310130012e02240c]⟩,⟨2,0xf352f4c30717885e23b20,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020134020404]⟩,⟨2,0x7e420ea04f8256b36d5c4,0x1110201000011,[.raw 2 0x15fdff5 23 0x1380224040535053305310530052e021e021d06180f11]⟩,⟨2,0x1aa9c9d40584ead30ea84,0x110101001112,[.raw 2 0x35ddf57 18 0x138013501310130012e02240c0133020c04]⟩,⟨2,0x31261af63e6a5162af68c,0x1001100110200,[.raw 2 0x1f5f5ff 10 0x1370201310130012d06]⟩,⟨2,0x6c7f571e624b5fa99f924,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1370131013006012d02]⟩,⟨2,0x5094fb89cb7aded95c818,0x110101021110,[.raw 2 0x35ddf57 10 0x1350201040133020c04]⟩,⟨2,0x45db167acedc15a1c75dc,0x120100111100,[.raw 2 0x37df55f 8 0x134020404012b02]⟩,⟨2,0x191a07430cacf77890ec8,0x2110111100,[.raw 2 0x3fd755f 21 0x535053305310530052e021e021d06180f11013802]⟩,⟨2,0x91599057d4afe9802bfdc,0x20110111100,[.raw 2 0x3fd755f 23 0xa360a350a3305311424021f021a021804100f13013802]⟩,⟨2,0x599586a1f4bdf87eadeb8,0x110101021100,[.raw 2 0x35ddf5f 10 0x135020133020c020106]⟩,⟨2,0x5db793c032b7a3739b7d4,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0201370131013006]⟩,⟨2,0x82006236adde9fe441b1c,0x1112001000011,[.raw 2 0x15fdff5 21 0x138020535053305310530052e021e021d06180f11]⟩,⟨2,0x534d9422ba588c974aaa8,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013402]⟩,⟨2,0x65fa203420e75cb5de354,0x1001100111002,[.raw 2 0x1f5f57f 16 0x138013701330231023002240c012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17437.length) := [(0x4341811e220509411046a0,1,17),(0x1a273707f2ba7a054a0400,12,16),(0x25cd68ed9f4b2a97ec45d0,13,24),(0xb2d6bd4e33fd8333d8ad38,13,36),(0xa0772a0729625e3a067058,13,46),(0x78d7d1cdb92d36c2859b00,13,48),(0x43728b016be8d2563ffb28,13,49),(0xf007d59f338140564d97a8,13,56),(0xa4407c5bd50e88c4bf728,14,46),(0x23559d2099673180204908,14,49),(0x3e2777c4308e4259474a0,15,24),(0x13db380276d25ffb8c2e90,15,36),(0x98ae93018d690b5648e48,15,48),(0x728cf2d47dd3a62e3f390,16,16),(0x6ba07ec188bed34b6c4a8,16,22),(0xf1e34bac20238b787ce8,16,24),(0xb702c15d3487b005e6b00,16,51),(0x198954c4a53b4ad957498,17,24),(0xc6ffd338789a9e0e2bc04,18,54),(0xd5657f13ff683da27d2ec,20,54),(0x70df45900716b885d7e34,21,52),(0x6efb9c4c7b8aa9cb8b3fc,22,49),(0xce8f220f38e7e41bae808,22,51),(0xc9dfc55c53f04ee82b4c,22,52),(0x78b036d363cf4e801b3bc,24,24),(0x11d7f91ce0bee72e56a8,24,39),(0x4fdfb80e6bbb43296596c,24,44),(0x1f5b28c95166a6bbd11088,24,48),(0x105625fff71942e636e85c,24,50),(0x16ea0d6c95b9aeecd0e2a0,24,54),(0x13d7a6da94467e4c2f5dfc,24,55),(0x2df9078911f30ac134a34,25,51),(0x6dd8bcea2014141f7c844,25,52),(0x1a0d163f0dd1dfda893aec,26,26),(0x5d1831e5f7ff7df4ec3000,26,48),(0x28d83fa85eae1dbae2f9dc,26,56),(0x389de06cc81936dbb8678,29,29),(0x85490046ae62ba29485e68,29,36),(0x57a8733d7c7c1eedf634,29,39),(0x3204097c5989830678add4,29,43),(0xd83cf0abef6235ac58364,29,46),(0x28e6e4bb72dc6169254620,29,48),(0x584ebb06ea3ab2536e4518,29,53),(0x24422023ea267da22fb75c,29,55),(0x6dd0d658d2b4b2b3b733c,31,31),(0x8999118a60b956b5ab72c,31,45),(0x25bbe4a16d1e3c9709786c,31,52),(0x21c68a73f3a2867c62f104,31,53),(0x2bef4e572d0812f8f2ac00,33,48),(0x25f86fd56e2f3ec78f9358,33,56),(0x21bb4c1b6249a1636cbc0,36,41),(0x1314d1760dde199a64cdc8,36,54),(0x45b25e1fcf91957212478,38,48),(0x34d11eac675fefca98d90,38,52),(0x3995ca9b49f60d988be00,38,56),(0x3065efdc14ddb43271f,39,39),(0x4579c7d53c33572aefca2,39,43),(0x274c3dafc37d17edc0fac,39,46),(0x9a3e4cbe8277833dd4,39,49),(0x294c4906b44dbf59ed6b2,39,51),(0x2c3c57a7837f6ec82ffb0,39,52),(0x22283cd2060adcc6c4c68,39,53),(0x10e44bde2878e3d1df744,39,54),(0x3e061afeca995baed3d66,40,51),(0x81bda9e91264c6d265e00,41,48),(0x768783abfd91f59b0fb8,42,51),(0x472f9d0b26fd7acc0544a4,43,43),(0x100d4fc7f07049e60e7188,43,52),(0x3674ddafa23f4ecd485e28,44,46),(0x168924af431daf6052143d,46,46),(0x73a665387d369204a4edb6,46,54),(0x5ac6d051675b4642ffbfde,48,54),(0x1ba8c7082045d00276b03a,48,55),(0x708dde20e414c1d111425,51,51),(0x10d1477461a9ae799e33f8,54,56),(0x4ac1a639b534ce433ed8b,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t17437 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17437

namespace W113Vega13.C00.N17438
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17438
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17438.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x582b92a310aa1e5d2,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201310130012e020c08]⟩,⟨2,0x138b31195e5023390,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020130020204]⟩,⟨2,0x11894a913226d74ae,0x110101011002,[.raw 2 0x35ddd7f 12 0x1310130012f06012e020c04]⟩,⟨2,0x3662bdd112a6bef9e,0x120100111100,[.raw 2 0x37df55f 8 0x135022204012b02]⟩,⟨2,0x2448531ed8a654d66,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020135022204]⟩,⟨2,0x12f24df75fc14c478,0x110101021100,[.raw 2 0x35ddf5f 10 0x135020133020c020106]⟩,⟨2,0x326b8aac1effd426,0x110101011200,[.raw 2 0x35ddd7f 8 0x13502012e020c04]⟩,⟨2,0x2d825acf173cd688,0x1001010210001,[.raw 2 0x1f77dfd 12 0x133020c0401340206020106]⟩,⟨2,0xd926729eec6e173e,0x1001010101112,[.raw 2 0x1f77757 12 0x1310130012e020c08012f02]⟩,⟨2,0x4c8be516da7b1e50,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12b0222020206013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17438.length) := [(0x39e711399ffd8ba20,1,26),(0x2c3221486ec3f3b732,4,54),(0x72c2932f1058c098,12,39),(0xc5ae2f77d81f54688,12,46),(0xeaf42a44e57358f8,13,29),(0x39bb68408ef190056,13,46),(0x69aeb976c7c4fb354,13,48),(0xdfa05cafc8850f20a,13,54),(0x1c59305174c7ed2c,14,17),(0x7815bee4453554bcc,14,49),(0x92883f3c2e462660a,15,48),(0x1ee6b7cf40335ed58,15,52),(0x2b7786f6016d77054,16,24),(0x345562efd4e536678,16,46),(0xf871fb0623fcc198,16,52),(0xc852db06717a6a10,17,17),(0x1b68e2c8808df180a,17,50),(0x3fb22dac25bcf674,18,53),(0x42061efd2ffe132b2,20,53),(0xb97cc875b6a260ae,20,54),(0x1675e213766fc4768,23,53),(0x543da870cfa103aa4,24,29),(0x383cf226e99d2908,24,31),(0xb1c148cb2bc6afc,24,39),(0xf70d3b599c1250da,24,43),(0x1b07a43a8202cedee,24,45),(0x1c6bfc86fd79f2c1a,24,48),(0x7c932c66bbd5a2dc6,24,51),(0x4df768c78dda9a53c,24,54),(0x1e2c95a9e4548206,25,48),(0x29956928098df632e,26,46),(0x1352c5659a424393ca,26,48),(0x10b690e7f95d7da50,26,49),(0x1ecfaf5f9928984c2,27,43),(0x258b45d9b90a6fd94,29,29),(0x66519979f8da35edc,29,36),(0x378365306e21b9c0,29,39),(0x484cefd07a64bc00a,29,43),(0x7f81431005d2ca3c4,29,45),(0x4778212a6256cd212,29,47),(0xf890da68b777fe352,29,48),(0x101180659341ee6de,29,51),(0x19d29244992999f86,29,53),(0x22a315a90d162fb0,29,54),(0x275329680569f3a0,31,36),(0xb92f1e1173e72ac24,31,52),(0x1a5e3477c68e06dbe,31,53),(0xc33340f1ac6eebb10,32,48),(0x3e33f8acc4c0e6946,32,52),(0x5b49c9502b689c70,33,44),(0x3cb30abb599bb3330,33,46),(0x1e14bda1184c02224,33,54),(0x2a6a3c13437dfa77a2,35,46),(0x2a7e82abfd569c441c,35,49),(0x10e4c6a49141c14b4c,36,36),(0x58a3699639f522d0,36,39),(0x91c0ee87559b2ba98,36,47),(0x17d6a53d60ab92db50,36,52),(0xd4a64677469fa6eae,36,53),(0x621393fa53db84,39,39),(0x172ad90850a4f50dd,39,43),(0x2609be6037fd28b3,39,44),(0x2aec9f21ce4ceef5,39,53),(0x182e427ac520105e03,43,47),(0x97d73ec702bf6ee6a,43,51),(0x5299e2cb6acd8da9,43,52),(0x7e9f8fadbcb59fe89,43,54),(0x6a46a8ebe7e1f65c2,44,44),(0x6de9ee9bbdadc2d97,44,46),(0xa12b584f329936a7,45,49),(0x589b41b45fc51d344,45,52),(0x9b36f5f82987b6fc3,46,53),(0x272ea3b817ad9a3c8,47,48),(0x1b59832ececd63c87,47,54),(0x3038c8f4d55c9f26,48,48),(0x3b84e3acfa39e545,48,50),(0x661730c995c450cf4,49,49),(0x1291397ab5d188e49,49,51),(0x4a3969d95360b3d9c,49,54),(0x1496ba2d67bbd8c60,51,51),(0xfb6931b5d428d6da,52,52),(0x56a6102643fbcbda,53,54)]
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
theorem conclusion : AffineWireTree.Solves t17438 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17438

namespace W113Vega13.C00.N17440
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17440
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17440.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1856dfdfc9a9574,0x1001010121100,[.raw 2 0x1f7775f 8 0x136020132022404]⟩,⟨2,0xd1997d8af380b4,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020130020204]⟩,⟨2,0x6115d28d9588ec,0x120101010001,[.raw 2 0x37dddfd 12 0x12f0201360134012b020108]⟩,⟨2,0x223ff0a3cd5b86,0x110101020001,[.raw 2 0x35ddffd 8 0x12f020136020104]⟩,⟨2,0xf2aaa90a548a,0x110101010002,[.raw 2 0x35dddff 12 0x12f02013501310130020208]⟩,⟨2,0xffd8e26b99f1e0,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020134020404]⟩,⟨2,0x7c8b0d5defb524,0x1001010210001,[.raw 2 0x1f77dfd 14 0x1360135012f0601340206020106]⟩,⟨2,0x9f2cd0a8fc018,0x100102111100,[.raw 2 0x37df55f 8 0x130020204012b02]⟩,⟨2,0x994c4d09f4cbc0,0x110101011102,[.raw 2 0x35ddd5f 12 0x1310130012f020208013502]⟩,⟨2,0x50d44a072e6a0,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12b0222020206013002]⟩,⟨2,0x3d941bb06fc71c,0x1000110121100,[.raw 2 0x1fd775f 8 0x136022404013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17440.length) := [(0x20097b923ebbb0,1,39),(0x48724ebb84aafc,3,13),(0x1bf4c561acef608,3,14),(0xc815714785e300,11,13),(0x2fb510fd79124c8,12,13),(0x73c1e14d1b80,12,19),(0x3bc16b5fecb9b68,12,26),(0x2bdc1d859f0ba28,12,29),(0x6f4269cd8b2428,13,31),(0x1e7eae9e4e959ce,13,47),(0xf5c341ce8537e2,13,48),(0x6fc9e7c8a9d7fbc,13,53),(0xf6a56cee8dfd40,14,14),(0x1bcde0277002b88,14,24),(0xbd69a883164ec,14,49),(0x1c1f999c1175f6c,14,53),(0x345750b0ae507f4,15,48),(0x4c3a15963b79622,15,49),(0x3bda85f08f9c38,17,33),(0x18c2b499aaacac,17,45),(0x6c9566192b59c2,18,53),(0x7c0294d6dd6e10,20,53),(0x36c2317cd3bec6,21,43),(0x1a5a09e07486718,21,48),(0x59f8fdf2f2db2a,22,43),(0x1248356049c4746,23,53),(0x139a97dc577ff28,24,24),(0x374dcd859d29d0,24,31),(0x12978eedb991430,24,45),(0x63c1b5b42c254c,24,51),(0x391f0cd27f6e62,24,52),(0x324f81891564c16,24,53),(0x9cac2bcd082c02,24,54),(0x164e9f736940d0e,25,52),(0x25695498bccfb1a,26,48),(0x1f43f712840cc9c,26,53),(0x23e7c164c94a60,27,48),(0x36f2950f215b88,27,53),(0xa987b891d3fcb0,29,29),(0xc32d6a42d64f0,29,39),(0x20fff9b404e4e3a,29,43),(0x4ab5ea138fd194c,29,48),(0x1a219cd69914e0e,30,52),(0x1b5dc310ba308,31,39),(0x35a6e867556c8a,31,43),(0xdd5cbe7bdc1b0c,31,49),(0x64f2687e55210,31,51),(0x1a191b2dc42a2c,31,52),(0x36142f8f2da3ee,31,53),(0x32d668f3db6659e,31,54),(0xf7f0c177316de4,32,48),(0x5d666e6fc3679c,32,52),(0x134f65d8ea77e04,33,33),(0x11403f69da2aeb6,33,43),(0x2316af0308b9926,33,48),(0x2d30adca32c687e,33,53),(0x5b6d4707115258,35,44),(0x6f3550fac112fb4,35,46),(0x35b3ebf4704058,36,39),(0x4571c9516e30dfa,36,49),(0x1c7dc47e39a0580,36,50),(0x106f1e45746d85e2,36,52),(0xc1a14744fc1b44,36,54),(0x2dcb4c66aacdf4,38,48),(0x18cf3fdb51b3d,39,39),(0x1db2acc5771f16,39,53),(0x222c84c5c6d48,40,47),(0xc36cf86e3e23d,40,53),(0x9ebc09cf32e55,41,53),(0x2f3636e5060c3b4,43,43),(0x216a823a2efa9d0,43,45),(0x333c968edf50c11,43,46),(0xa16a715cb78066,44,46),(0x3c36dfdb56e212e,45,49),(0x9e2ea18d1fda4f6,45,52),(0x38aa1f30b50090f,45,54),(0x583e2fc329020f,47,47),(0x1b5df8a601c8ed3,47,49),(0x9c04a609596c8,48,51),(0x2d9030d2cd0026,51,51),(0x415408187eb4323,51,52)]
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
theorem conclusion : AffineWireTree.Solves t17440 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17440

namespace W113Vega13.C00.N17441
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17441
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17441.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1b03ac1be8cd0eb7c,0x110101010002,[.raw 2 0x35dddff 12 0x12f02013501310130020208]⟩,⟨2,0x1b2a7b597dbeef776,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020134020404]⟩,⟨2,0x34c8110812abdcb8,0x1001010110102,[.raw 2 0x1f775df 14 0x133020c02020601360131013006]⟩,⟨2,0x24d846adbc95ddb4c,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0x294514d3f69273412,0x110201000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0xaf8b600a98e7de82,0x110101001112,[.raw 2 0x35ddf57 14 0x136013101300202080133020c04]⟩,⟨2,0x1517c2fec543d216c,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020130020204]⟩,⟨2,0x125bf9b8c4abeee40,0x1001010110002,[.raw 2 0x1f775ff 14 0x133020c04013601310130020208]⟩,⟨2,0x11de995244c8515fc,0x120100111100,[.raw 2 0x37df55f 8 0x134020404012b02]⟩,⟨2,0xb0aac79cec8c10c,0x110101010102,[.raw 2 0x35ddddf 12 0x12f02020401350131013006]⟩,⟨2,0x98b472da22d971c0,0x100102111100,[.raw 2 0x37df55f 8 0x130020204012b02]⟩,⟨2,0xcb810f9bdf05ce18,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013502]⟩,⟨2,0x3b4069ad1bcc0030,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12b0222020206013002]⟩,⟨2,0xd532725453cf5202,0x110100201100,[.raw 2 0x35dff5f 22 0x13402012a01290128012701261421141a461901af11]⟩,⟨2,0x3987d676a7dd6048,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17441.length) := [(0xbd3a79cb614e90f00,11,13),(0x63d6356f0f523245c,12,26),(0x659df24fe7653f88,12,29),(0x97dd0eb1da4199ec,12,31),(0xa372f06f37eb1f4c,12,33),(0x8ef80a8d81d3822c,13,16),(0x144d4329657b9ea6c,13,18),(0x1c1ddff2c849da124,13,24),(0x37ad9a845d60fbb0,13,31),(0x1b12e4556d68cca0,13,39),(0x4d71464c8b5a5d4a8,13,49),(0x2cf8a37b413600814,13,54),(0x897a45b935130c1c,14,14),(0xc20165b16119dac0,14,17),(0x1252432b11b0a6df8,14,24),(0xe7857aee504e4720,14,31),(0x45090266b804dfc,14,39),(0x41a572aff185919a8,14,49),(0x36576f1678a7f039c,15,48),(0x27924ecdbbabe7a26,15,49),(0x2e4879fba8365fd6e,15,52),(0xbd978bf81b7d2d42,15,53),(0x43a39fcf994ca591a,16,49),(0x25bbe9ce4736ade0,17,17),(0x7e666215d087ae10,17,24),(0x740e81d182f92678,17,33),(0x45363a52b89a857e,18,45),(0x112b48062b9ce5874,20,48),(0x3e39a7af6bb8d12c,21,54),(0x8f10ea75c7b363c4,24,38),(0x1fe9d005f229e68c,24,39),(0xa94db849702f000,24,40),(0x6207ad792ef8554f8,24,52),(0x4cd57996d1e38d1f2,24,53),(0xe0a6fe0160f3d580,25,46),(0x1f997812ea4d0606a,25,50),(0x617f604bc2de4b36,25,52),(0x58db40607ff34d92,25,53),(0x2f9b07d1dd7a38f30,25,54),(0x9b9b6818bb236d8a8,26,35),(0x88c8df575b777fe94,26,48),(0x777b5de072fe6426,27,43),(0x62a64a2f76acfa0a,27,54),(0x191f8e30f96e2d32,29,45),(0x5db6324af87767d62,29,48),(0x2703d226a8b9e46e4,29,54),(0x1afadee51ff68d424,30,52),(0x4b65b7bcadd682240,31,49),(0x577f15d0907597622,31,52),(0x554366c723753f138,32,35),(0x17d53fac7532252ee,32,48),(0x64435c829bf8ad9e2,32,52),(0xaad1dcdab2041c1b6,32,54),(0xa915efdf6823ae64,33,33),(0x563b8dea694dd5dd4,33,48),(0x3357c46e92de33214,33,54),(0x67d7ebcf3f7acf92c,35,46),(0x5838d9d09331199b,38,43),(0x106e0bc0d686afa21,38,48),(0x30dfb4177452fb66,38,51),(0x65784c8ca17de832,39,43),(0x7beb8ab0e2a3aee1,39,44),(0x111537a9dcccc6e7,39,45),(0x514b283fec50ffa,39,47),(0xa296507fd8a1ff4,39,50),(0x4e9229e4701e302,41,51),(0x3a043472de9deea,41,54),(0x42161f689364c438d,43,43),(0x5b18ca5eec6c59a88,43,51),(0x6f959ee0c3fcf61e,44,46),(0x1478b91b99b352180,44,53),(0xc6404ad2a04e8863b,45,52),(0x59924b8e508bd70c7,45,54),(0x18cb0a04520119970,47,54),(0x862ffe183897dd35,49,49),(0x7f056ee3e13e8f6a,51,51),(0xfa053997c55eb32,51,53)]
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
theorem conclusion : AffineWireTree.Solves t17441 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17441

namespace W113Vega13.C00.N17444
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17444
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17444.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,29271,0x110201010001,[.raw 2 0x35fddfd 10 0x12f0201320209020106]⟩,⟨2,25388,0x110201010011,[.raw 2 0x35fddf5 10 0x12f0201040132020904]⟩,⟨2,0x18841,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,25976,0x1001210101100,[.raw 2 0x1f7775f 10 0x132020904012f020104]⟩,⟨2,80814,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,0x230a1,0x1000210101100,[.raw 2 0x1ff775f 22 0x13202012a01290128012701261421461d141a01af11]⟩,⟨2,0x384f1,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x1f781,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1ae3a,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,47977,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,10135,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013202]⟩,⟨2,43268,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013402]⟩,⟨2,23557,0x100101211000,[.raw 2 0x37ddd7f 12 0x130020131012c012b022208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17444.length) := [(4462,0,0),(9029,0,1),(9208,0,2),(9396,0,3),(8817,0,4),(9125,0,5),(9105,0,6),(10022,0,7),(10441,0,8),(8877,0,9),(9684,0,10),(8909,0,11),(9687,0,12),(4964,1,1),(10313,1,2),(9420,1,3),(9561,1,4),(9169,1,5),(9845,1,6),(8943,1,7),(9315,1,8),(9314,1,9),(8652,1,10),(9765,1,11),(10068,1,12),(0x25468,1,14),(0x581b5,1,17),(0x5b746,1,24),(77852,1,26),(0xbd8a2,1,44),(0xd0ede,1,46),(5337,2,2),(9393,2,3),(9824,2,4),(9156,2,5),(10111,2,6),(8638,2,7),(8808,2,8),(9528,2,9),(8267,2,10),(10165,2,11),(10200,2,12),(0x21e37,2,16),(4694,3,3),(9394,3,4),(9410,3,5),(9427,3,6),(9435,3,7),(9418,3,8),(9432,3,9),(9426,3,10),(9416,3,11),(9437,3,12),(0xa2032,3,24),(0x72548,3,26),(0xc317a,3,32),(0x1b28db,3,49),(0x39dc84,3,52),(4562,4,4),(9265,4,5),(9593,4,6),(9340,4,7),(9757,4,8),(9462,4,9),(9159,4,10),(9266,4,11),(10025,4,12),(0x28d18,4,43),(0x3aa54,4,46),(4693,5,5),(9263,5,6),(9690,5,7),(9808,5,8),(9533,5,9),(9502,5,10),(9160,5,11),(9584,5,12),(4899,6,6),(8980,6,7),(9219,6,8),(9536,6,9),(8744,6,10),(9779,6,11),(9909,6,12),(4857,7,7),(9350,7,8),(9170,7,9),(10262,7,10),(9106,7,11),(8510,7,12),(0xd4c07,7,43),(4280,8,8),(9501,8,9),(9940,8,10),(9628,8,11),(8312,8,12),(4998,9,9),(9158,9,10),(9129,9,11),(9917,9,12),(0xd605c,9,48),(5147,10,10),(8960,10,11),(8702,10,12),(4812,11,11),(9968,11,12),(82766,11,17),(0xc39ae,11,24),(4781,12,12),(0x16bb96,12,24),(0x3101d,13,35),(0x283af,13,43),(90089,13,46),(0x606fd,13,48),(0x55351,13,49),(0x26ace,13,50),(0xb92d7,14,35),(0x3fa16,14,52),(1595,16,17),(44865,16,32),(23576,16,33),(81917,16,49),(0x482ed,17,46),(45731,17,48),(0x190cb,22,45),(0x7f764,24,34),(0x4b0dd,24,43),(0x64a2d,24,46),(0x60a00,24,48),(0xade2d,24,50),(0x5c5b0,26,35),(0x3144f,26,46),(26737,26,48),(70543,28,48),(22958,29,29),(38941,29,32),(0x4bf0f,29,45),(10489,29,48),(0x26acb,30,49),(72927,32,34),(5527,32,39),(0xabc42,32,46),(0xef4bc,32,48),(0x78a10,32,50),(0xe792d,35,35),(0xc1bbd,35,43),(0x15c456,35,46),(0x17df37,35,48),(0x2c3c7f,35,49),(0x3a8323,35,50),(3146,38,50),(25799,39,45),(18775,39,50),(0x21e7e,43,43),(18587,44,46),(0x11128c,45,49),(0xac96b,45,50),(0x78dd4,45,52),(0x43d08,47,48),(0x96795,48,49),(0x51086,48,52),(0x1aa39d,49,50),(0x19e8b,50,50),(0x80be0,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(461,![13,-26,-40,0,-10,6,-22,26,15,-8,35,-18,-28]),(860,![9,-3,-21,0,23,-19,-17,40,1,11,-35,25,12]),(38086,![1,-2,-2,0,0,1,4,2,-4,-3,0,-2,4]),(1974,![13,12,13,0,-8,-13,0,8,4,-40,3,17,-9]),(434,![34,8,-6,0,19,12,2,-14,-40,10,4,15,-28])]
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
theorem conclusion : AffineWireTree.Solves t17444 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17444

namespace W113Vega13.C00.N17445
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17445
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17445.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x825f934cd14,0x1001210101100,[.raw 2 0x1f7775f 10 0x132020904012f020104]⟩,⟨2,0x9fa2979042e8,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0xc5fc1da46d48,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x42682cd8dc2e,0x11012000011,[.raw 2 0x3d77ff5 23 0x1340205320a30052c02210220021a0211020e1e0c1413]⟩,⟨2,0x4c68ce07f574,0x1000210101100,[.raw 2 0x1ff775f 22 0x13202012a01290128012701261421461d141a01af11]⟩,⟨2,0x6b4aedbdaeb6,0x1000120101100,[.raw 2 0x1fdf75f 12 0x13202013401330130020408]⟩,⟨2,0x198d641ea87c,0x11021000011,[.raw 2 0x3d7dff5 12 0x13402013301320130020408]⟩,⟨2,0x1deb81eab5b0,0x110201010011,[.raw 2 0x35fddf5 10 0x12f0201040132020904]⟩,⟨2,0x12849d830a68,0x111021000011,[.raw 2 0x357dff5 12 0x13401330130060132020404]⟩,⟨2,0x4f7ae1c693a,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x14dcaa9a52da,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x2ec87a5c4dd2,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x44a53fda9866,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13202040401340133013006]⟩,⟨2,0x72b94d0714e,0x111021010011,[.raw 2 0x357ddf5 12 0x13401330130020408013202]⟩,⟨2,0x1bda63c1dc64,0x200101111000,[.raw 2 0x3fdd57f 6 0x13002013302]⟩,⟨2,0x7c05d61daf2,0x11012000111,[.raw 2 0x3d77fd5 12 0x1340131012c060130020c04]⟩,⟨2,0x28587cd2e0ec,0x100101112000,[.raw 2 0x37dd5ff 6 0x13002013102]⟩,⟨2,0x2f208bbd5986,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13302013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17445.length) := [(0x6221178b7c6c,1,14),(0x1007b21559e14,1,17),(0xebea06732698,1,32),(0xc57d3a097d876,1,44),(0x116cd9bcb246c,3,26),(0x25a2018b722,3,48),(0x11be2a25d31a2,4,50),(0x248d64ed14f9c,12,17),(0x33162236cade0,12,24),(0x74c23d01cd44,12,44),(0x4c9eb12d016c,13,13),(0x2f2f7666fc40,13,26),(0x142a413392dda,13,49),(0x15196dc8b3632,13,50),(0xa59dac1bd876,13,51),(0x2eb1b5589f60,14,14),(0x3d8ef54c36c8c,14,35),(0xab7d994bc4be,14,49),(0x561eb7a24ce4,15,34),(0xf6dd8a6f6c24,15,50),(0x2f86e84db612,16,45),(0x3a36c51bb472,16,47),(0x1f20f4a8b9abe,16,49),(0x14771d5179dc0,17,35),(0x2879c6eb1aa0,17,48),(0x18e87acbad20,18,24),(0x1f7e5d9c7688,18,35),(0x8f1d784269d4,20,50),(0x513fde5393ae,21,50),(0x35d6957f5f2dc,22,35),(0xc4b5619c763e,22,50),(0x9ef8b705240,24,43),(0x212f2d9aa4ca0,24,46),(0x17bad7bd0940e,24,48),(0x3bee165d03aa,24,50),(0x557e04a32898,26,26),(0x22f36d536aaf0,26,35),(0x195361697c236,26,49),(0x1f6cb0892560,26,50),(0x710d2f89b2f2,28,48),(0x1ce480ae05ac,29,29),(0x525811a2e0b4,29,32),(0x2ae1b624fa,29,39),(0x760cede92058,32,35),(0x4e9cd13d810,32,39),(0x38482be4af4d4,32,50),(0x4d5837b58ad8,33,33),(0x71734d21235c,33,35),(0x310f8196caa,33,39),(0x3e93f28fd7484,34,34),(0x282410467f290,34,47),(0x434f417b809cc,34,52),(0x61614abde694,35,35),(0x2f3bbf3b1d4ba,35,45),(0xd4b22905ce738,35,48),(0x4544eb0a1d608,35,49),(0xb289a29a959,38,46),(0x1fa23dc0ac07,38,48),(0x44e55fb50a5,38,52),(0x2b6b4b9f24,39,39),(0x1abce2134779,39,46),(0x120afc2cf8ee,39,49),(0x2cab79b6c61,40,52),(0x1e6334fdecc26,43,52),(0x268ecc4b0330,45,45),(0x1994aa7d2ef47,45,49),(0x2787f925bc39,47,47),(0x1845357569cc3,47,48),(0x18cdd80cba6ec,47,52),(0x2e8c3d237d913,48,49),(0x1c736f0ef2e10,48,51),(0x48a31073f09af,49,50),(0x8fa8215b14cd,51,52),(0x9d60110d4a5d,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 72
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t17445 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17445

namespace W113Vega13.C00.N17447
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17447
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17447.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xae8008d2d67bc6e,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0xf71cfdc489f734c,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0xa66fdeead4ad2c8,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,0x1a3865bf161150f4,0x1000210101100,[.raw 2 0x1ff775f 22 0x13202012a01290128012701261421461d141a01af11]⟩,⟨2,0x925ab66b86d392,0x1001210101100,[.raw 2 0x1f7775f 10 0x132020904012f020104]⟩,⟨2,0x8c0ccdb429d4746,0x1011012000011,[.raw 2 0x1d77ff5 23 0x12b02053405330a30052e0a2d02210220021804111913]⟩,⟨2,0x616607f193fc51c,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013402]⟩,⟨2,0x2d0f111c801b59a,0x110201010011,[.raw 2 0x35fddf5 10 0x12f0201040132020904]⟩,⟨2,0x770539e48825714,0x1001102111000,[.raw 2 0x1f5f57f 10 0x133020c020906012d02]⟩,⟨2,0x182c19d78ae0f74,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013202]⟩,⟨2,0xc2fac17a21e5b4,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13102013002]⟩,⟨2,0x11a001f3ffdbb38,0x1111012000111,[.raw 2 0x1577fd5 22 0x12a01290128012701261421141a460e01af11013302]⟩,⟨2,0x340565c959f2e88,0x100101112000,[.raw 2 0x37dd5ff 6 0x13002013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17447.length) := [(0x2fff11f25ae30368,1,14),(0x7c69408638a2dac,11,15),(0x6b73e96d7996373c,11,24),(0x15da1095660e5f8c,11,26),(0x3f4f77216819614,13,13),(0x43fbcf37c2db398,13,24),(0x20a0746732a6e9e6,13,50),(0x16585a032b768c14,14,14),(0xa63ded6d4197d7c,14,20),(0x3b2108b7313f5af0,14,35),(0x6a5a2a79bf3a24,14,39),(0x1f1056028531404,14,46),(0x21c1c91ad7de7c6,14,49),(0x4fb44d0218c810c,14,52),(0xb4c7daa7501537a,15,46),(0x57cd929d64d78ca,15,48),(0x41fccddf7e7d1148,15,50),(0x114ecabd02bf1438,16,32),(0x3ac418ba16109b8,16,45),(0x3ac418ba16109b8,16,47),(0x15f4176a136ccff2,16,49),(0xa139f40841a1e14,17,46),(0x11d73b1b43aae3b2,17,51),(0x21df95ab14ce6d2c,17,52),(0x79a8f8b8404c5f4,18,35),(0x6efd3fe4632453d,18,49),(0x20b891900ebf3e44,20,46),(0x837b598484fac9c,20,50),(0x1f167d4b0f8d3adf,21,49),(0x4e8f8e20aeefe09e,21,51),(0x11160d1b75f50040,22,35),(0x1e88219f5d625d1c,23,35),(0xf4f40a190c4c5b8,24,35),(0x420d873cd299bd04,24,43),(0x473b64ef7127e1e0,24,48),(0x216deefa71900328,24,50),(0x28a62cdb3c727bb8,25,35),(0x1b7396fc34e87d6b,25,49),(0x84159d26c9c6404,26,26),(0x118ed6bad0cd82f8,26,35),(0xf8e942eb91194fe,26,46),(0x21f17b2c9e802dd0,26,49),(0x2e19027905a3a51c,26,52),(0x16789abf248a97c8,29,29),(0x167724d55a2036e8,29,32),(0x5a2b928d33eb7d4,29,34),(0x5425fbd9eeb4fc,29,39),(0x26686fb4d6da0d98,29,46),(0xa74115bd0cd892e,29,48),(0xc429279b807a9d2,29,52),(0x18ccb293c24d212b,30,49),(0x1dea3eeca258d08,31,32),(0x3e9876116b86c94,31,45),(0x10f9b59bac12c48,31,52),(0xee966b67f76216a,32,46),(0x1de63516e038b46f,32,49),(0x7306d791c55890,33,45),(0x2827db7b873769cc,33,48),(0xe92ca1b008dcda,33,51),(0xcb9e2f1c2a69e,34,38),(0x2ca3b36782b83c,34,40),(0x70b82d4ad9d8a42,35,39),(0x6a63fc9e99344d4,35,40),(0x941eb91a6303d9c,35,43),(0x187a3d73928a416,38,46),(0x168120a2418230e,38,51),(0xb003f948ac8aa8,39,46),(0x3df5a479664b4c4,39,51),(0x453b2af40afc50e,39,52),(0x1d172752135aea9,40,49),(0x5b6f475e30648593,44,46),(0x16432bdbcb7dad80,45,45),(0xc08e0af56e7f7f7,45,49),(0x41a3341ef32ac80,46,46),(0x92ea3dd1372984c,47,47),(0x3616398ea8951f2f,47,48),(0x28d89392c00f1927,48,48),(0x1436eb5dc64dda78,48,52),(0x3d31f80bc752aa19,49,50)]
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
theorem conclusion : AffineWireTree.Solves t17447 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17447

namespace W113Vega13.C00.N17448
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17448.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xc234caeb5984b2a0,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x131822d67207b60c,0x1001210101100,[.raw 2 0x1f7775f 10 0x132020904012f020104]⟩,⟨2,0x2e0ec17fe6bf31da,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1320204040134020b04]⟩,⟨2,0x1ed75095ce431556,0x110201010011,[.raw 2 0x35fddf5 10 0x12f0201040132020904]⟩,⟨2,0x10f7673045956d7a8,0x1000210101100,[.raw 2 0x1ff775f 22 0x13202012a01290128012701261421461d141a01af11]⟩,⟨2,0x1afde8105ec404e4,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x248dc08baa1e1eda,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xa19f5efe959d1f4,0x11021000011,[.raw 2 0x3d7dff5 10 0x134020132020b020406]⟩,⟨2,0xd2870d63e6545d92,0x111021000011,[.raw 2 0x357dff5 10 0x134020b040132020404]⟩,⟨2,0x89d137fbae1f09c,0x1102111000,[.raw 2 0x3f5f57f 10 0x133020904012d020c04]⟩,⟨2,0x1c21b614678ddc24,0x1001102111000,[.raw 2 0x1f5f57f 10 0x133020c020906012d02]⟩,⟨2,0x492cdceabfac4ab2,0x1001010200111,[.raw 2 0x1f77fd5 10 0x12e020c040130020a04]⟩,⟨2,0x8c16cac0715cf362,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0xba4e231d7aa6242,0x1011010201011,[.raw 2 0x1d77f75 10 0x12b0222020306012c02]⟩,⟨2,0x69221a6a4734416,0x1111010002111,[.raw 2 0x1577fd5 8 0x131020b04013302]⟩,⟨2,0x7be93e9f9c20709c,0x102111000,[.raw 2 0x3fdf57f 22 0x13302012a01290128012701261421141a460e01af11]⟩,⟨2,0x134defffbbc42f78,0x101211000,[.raw 2 0x3fddd7f 29 0x133020f2e46220220021d041c021a061606130410080f180e020d4119]⟩,⟨2,0x2def5778ad118f4,0x100101110200,[.raw 2 0x37dd5ff 6 0x12c02013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17448.length) := [(0x5bc52181f2ec9314,1,14),(0x103f784ea5874a194,1,17),(0x909b6f7af4f38632c,1,44),(0x1ea0f3206bb1d2d80,11,13),(0x82dbdbee4256ec4c,12,13),(0x2f535827267f70ba0,12,24),(0x3836e1777f30240,13,14),(0x194233d0cf631368,13,26),(0x1f4319a3f84ee8024,13,50),(0xd29515a66ed486d4,14,14),(0x1f668ff651ca5794,14,35),(0x3dddc4f8a2f7734,14,39),(0xc614ebf7327f48d8,15,34),(0x25c7d789e886368b8,15,50),(0x62686de4e20d3af0,16,32),(0x4d9c6785998dfa44,16,33),(0xe4ee940b7149fe3c,16,35),(0x7409504708e6c28e,16,47),(0x26c168083b53492b4,16,49),(0x199ff15d70cbdf9c,17,17),(0x3af06b023fe6137c,17,29),(0x3d5d9ff80fb30c26,17,48),(0x5ffa0f6540acc560,17,51),(0x210b4869389239e10,18,35),(0x5d19120932f9b898,18,49),(0x8dc92bd70125cb0,19,32),(0x6ab1bea9de08b372,20,46),(0x1321e32137a81c430,20,50),(0x2de6aa29c7e46bf0,20,51),(0x59a8d7afe5dc4dc0,23,49),(0x26aa9b1b65daa808,24,26),(0x7eec7e843b58a292,24,46),(0x1538402b1a7632fa2,24,50),(0x1279d9b6a55205442,24,51),(0x15a21a67d3c516c24,25,49),(0xbaa571eae814e904,26,26),(0x2160471f417bceac8,26,35),(0xa9ce325624cdd7c6,28,48),(0xc02b7155ccc1c7c4,28,51),(0x133a0e4e0d0f95d90,29,29),(0x26767a754b1f298,29,39),(0x9b7632869505a3ba,29,44),(0x86d033f2cdf5420e,29,46),(0xe3a85caa0ddd7c14,29,50),(0x4e9cf90ca914fee8,29,51),(0xb1a33ba114eca004,31,35),(0x2989d9feb4090174,31,49),(0x21a481087282c998,32,33),(0xbd778ae255c9c78,32,34),(0x7211303fc7624318,32,46),(0xeb30482ef6b3dd8,32,48),(0xa7cc8367a524ddda,32,50),(0x30a0dbbdee531068,33,33),(0x68476070379485d8,33,49),(0x254b2e1830ae5d0,34,40),(0x44b4ec70ef82a1c,34,41),(0x4772de8a5b8fb352,35,39),(0x224bd01cdd846b8c,35,40),(0x1b62ec6e91da8ba,35,41),(0x86eefb83fd72cf4,35,42),(0xaea90de190fdd2e,38,46),(0x1fef877749dde1d4,38,51),(0x170e21d0311f5b6,39,44),(0x2543394549e8fbc,39,46),(0x1db98d957accf9f,39,51),(0x5330197d21fd02b,40,47),(0x120d31e49fc12112,42,51),(0xa6e53923dab4ccbf,44,46),(0x47852c387c9b137b,46,46),(0xa01c20de11259230,47,47),(0x373e8f2cb1cfb0f1,48,49),(0x398382fb8d542d3d,49,50),(0x1b45ee250998318b0,49,51),(0x77f8933e90d7f6b8,52,52)]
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
theorem conclusion : AffineWireTree.Solves t17448 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17448

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve17448 : AffineWireTree.Solves t17448 goal := N17448.conclusion
theorem solve17447 : AffineWireTree.Solves t17447 goal := N17447.conclusion
theorem solve17446 : AffineWireTree.Solves t17446 goal := AffineWireTree.combine t17446 l17446 goal solve17447 solve17448
theorem solve17445 : AffineWireTree.Solves t17445 goal := N17445.conclusion
theorem solve17444 : AffineWireTree.Solves t17444 goal := N17444.conclusion
theorem solve17443 : AffineWireTree.Solves t17443 goal := AffineWireTree.combine t17443 l17443 goal solve17444 solve17445
theorem solve17442 : AffineWireTree.Solves t17442 goal := AffineWireTree.combine t17442 l17442 goal solve17443 solve17446
theorem solve17441 : AffineWireTree.Solves t17441 goal := N17441.conclusion
theorem solve17440 : AffineWireTree.Solves t17440 goal := N17440.conclusion
theorem solve17439 : AffineWireTree.Solves t17439 goal := AffineWireTree.combine t17439 l17439 goal solve17440 solve17441
theorem solve17438 : AffineWireTree.Solves t17438 goal := N17438.conclusion
theorem solve17437 : AffineWireTree.Solves t17437 goal := N17437.conclusion
theorem solve17436 : AffineWireTree.Solves t17436 goal := N17436.conclusion
theorem solve17435 : AffineWireTree.Solves t17435 goal := N17435.conclusion
theorem solve17434 : AffineWireTree.Solves t17434 goal := N17434.conclusion
theorem solve17433 : AffineWireTree.Solves t17433 goal := AffineWireTree.combine t17433 l17433 goal solve17434 solve17435
theorem solve17432 : AffineWireTree.Solves t17432 goal := N17432.conclusion
theorem solve17431 : AffineWireTree.Solves t17431 goal := AffineWireTree.combine t17431 l17431 goal solve17432 solve17433
theorem solve17430 : AffineWireTree.Solves t17430 goal := N17430.conclusion
theorem solve17429 : AffineWireTree.Solves t17429 goal := AffineWireTree.combine t17429 l17429 goal solve17430 solve17431
theorem solve17428 : AffineWireTree.Solves t17428 goal := AffineWireTree.combine t17428 l17428 goal solve17429 solve17436
theorem solve17427 : AffineWireTree.Solves t17427 goal := AffineWireTree.combine t17427 l17427 goal solve17428 solve17437
theorem solve17426 : AffineWireTree.Solves t17426 goal := N17426.conclusion
theorem solve17425 : AffineWireTree.Solves t17425 goal := N17425.conclusion
theorem solve17424 : AffineWireTree.Solves t17424 goal := AffineWireTree.combine t17424 l17424 goal solve17425 solve17426
theorem solve17423 : AffineWireTree.Solves t17423 goal := N17423.conclusion
theorem solve17422 : AffineWireTree.Solves t17422 goal := N17422.conclusion
theorem solve17421 : AffineWireTree.Solves t17421 goal := N17421.conclusion
theorem solve17420 : AffineWireTree.Solves t17420 goal := AffineWireTree.combine t17420 l17420 goal solve17421 solve17422
theorem solve17419 : AffineWireTree.Solves t17419 goal := AffineWireTree.combine t17419 l17419 goal solve17420 solve17423
theorem solve17418 : AffineWireTree.Solves t17418 goal := N17418.conclusion
theorem solve17417 : AffineWireTree.Solves t17417 goal := AffineWireTree.combine t17417 l17417 goal solve17418 solve17419
theorem solve17416 : AffineWireTree.Solves t17416 goal := AffineWireTree.combine t17416 l17416 goal solve17417 solve17424
theorem solve17415 : AffineWireTree.Solves t17415 goal := AffineWireTree.combine t17415 l17415 goal solve17416 solve17427
theorem solve17414 : AffineWireTree.Solves t17414 goal := AffineWireTree.combine t17414 l17414 goal solve17415 solve17438
theorem solve17413 : AffineWireTree.Solves t17413 goal := AffineWireTree.combine t17413 l17413 goal solve17414 solve17439
theorem solve17412 : AffineWireTree.Solves t17412 goal := N17412.conclusion
theorem solve17411 : AffineWireTree.Solves t17411 goal := N17411.conclusion
theorem solve17410 : AffineWireTree.Solves t17410 goal := AffineWireTree.combine t17410 l17410 goal solve17411 solve17412
theorem solve17409 : AffineWireTree.Solves t17409 goal := N17409.conclusion
theorem solve17408 : AffineWireTree.Solves t17408 goal := N17408.conclusion
theorem solve17407 : AffineWireTree.Solves t17407 goal := AffineWireTree.combine t17407 l17407 goal solve17408 solve17409
theorem solve17406 : AffineWireTree.Solves t17406 goal := AffineWireTree.combine t17406 l17406 goal solve17407 solve17410
theorem solve17405 : AffineWireTree.Solves t17405 goal := N17405.conclusion
theorem solve17404 : AffineWireTree.Solves t17404 goal := AffineWireTree.combine t17404 l17404 goal solve17405 solve17406
theorem solve17403 : AffineWireTree.Solves t17403 goal := N17403.conclusion
theorem solve17402 : AffineWireTree.Solves t17402 goal := N17402.conclusion
theorem solve17401 : AffineWireTree.Solves t17401 goal := N17401.conclusion
theorem solve17400 : AffineWireTree.Solves t17400 goal := AffineWireTree.combine t17400 l17400 goal solve17401 solve17402
theorem solve17399 : AffineWireTree.Solves t17399 goal := N17399.conclusion
theorem solve17398 : AffineWireTree.Solves t17398 goal := AffineWireTree.combine t17398 l17398 goal solve17399 solve17400
theorem solve17397 : AffineWireTree.Solves t17397 goal := N17397.conclusion
theorem solve17396 : AffineWireTree.Solves t17396 goal := N17396.conclusion
theorem solve17395 : AffineWireTree.Solves t17395 goal := AffineWireTree.combine t17395 l17395 goal solve17396 solve17397
theorem solve17394 : AffineWireTree.Solves t17394 goal := N17394.conclusion
theorem solve17393 : AffineWireTree.Solves t17393 goal := N17393.conclusion
theorem solve17392 : AffineWireTree.Solves t17392 goal := N17392.conclusion
theorem solve17391 : AffineWireTree.Solves t17391 goal := AffineWireTree.combine t17391 l17391 goal solve17392 solve17393
theorem solve17390 : AffineWireTree.Solves t17390 goal := N17390.conclusion
theorem solve17389 : AffineWireTree.Solves t17389 goal := AffineWireTree.combine t17389 l17389 goal solve17390 solve17391
theorem solve17388 : AffineWireTree.Solves t17388 goal := N17388.conclusion
theorem solve17387 : AffineWireTree.Solves t17387 goal := AffineWireTree.combine t17387 l17387 goal solve17388 solve17389
theorem solve17386 : AffineWireTree.Solves t17386 goal := AffineWireTree.combine t17386 l17386 goal solve17387 solve17394
theorem solve17385 : AffineWireTree.Solves t17385 goal := AffineWireTree.combine t17385 l17385 goal solve17386 solve17395
theorem solve17384 : AffineWireTree.Solves t17384 goal := AffineWireTree.combine t17384 l17384 goal solve17385 solve17398
theorem solve17383 : AffineWireTree.Solves t17383 goal := N17383.conclusion
theorem solve17382 : AffineWireTree.Solves t17382 goal := N17382.conclusion
theorem solve17381 : AffineWireTree.Solves t17381 goal := AffineWireTree.combine t17381 l17381 goal solve17382 solve17383
theorem solve17380 : AffineWireTree.Solves t17380 goal := N17380.conclusion
theorem solve17379 : AffineWireTree.Solves t17379 goal := AffineWireTree.combine t17379 l17379 goal solve17380 solve17381
theorem solve17378 : AffineWireTree.Solves t17378 goal := AffineWireTree.combine t17378 l17378 goal solve17379 solve17384
theorem solve17377 : AffineWireTree.Solves t17377 goal := AffineWireTree.combine t17377 l17377 goal solve17378 solve17403
theorem solve17376 : AffineWireTree.Solves t17376 goal := AffineWireTree.combine t17376 l17376 goal solve17377 solve17404
theorem solve17375 : AffineWireTree.Solves t17375 goal := AffineWireTree.combine t17375 l17375 goal solve17376 solve17413
theorem solve17374 : AffineWireTree.Solves t17374 goal := N17374.conclusion
theorem solve17373 : AffineWireTree.Solves t17373 goal := N17373.conclusion
theorem solve17372 : AffineWireTree.Solves t17372 goal := N17372.conclusion
theorem solve17371 : AffineWireTree.Solves t17371 goal := AffineWireTree.combine t17371 l17371 goal solve17372 solve17373
theorem solve17370 : AffineWireTree.Solves t17370 goal := N17370.conclusion
theorem solve17369 : AffineWireTree.Solves t17369 goal := N17369.conclusion
theorem solve17368 : AffineWireTree.Solves t17368 goal := AffineWireTree.combine t17368 l17368 goal solve17369 solve17370
theorem solve17367 : AffineWireTree.Solves t17367 goal := N17367.conclusion
theorem solve17366 : AffineWireTree.Solves t17366 goal := N17366.conclusion
theorem solve17365 : AffineWireTree.Solves t17365 goal := AffineWireTree.combine t17365 l17365 goal solve17366 solve17367
theorem solve17364 : AffineWireTree.Solves t17364 goal := N17364.conclusion
theorem solve17363 : AffineWireTree.Solves t17363 goal := N17363.conclusion
theorem solve17362 : AffineWireTree.Solves t17362 goal := AffineWireTree.combine t17362 l17362 goal solve17363 solve17364
theorem solve17361 : AffineWireTree.Solves t17361 goal := N17361.conclusion
theorem solve17360 : AffineWireTree.Solves t17360 goal := N17360.conclusion
theorem solve17359 : AffineWireTree.Solves t17359 goal := AffineWireTree.combine t17359 l17359 goal solve17360 solve17361
theorem solve17358 : AffineWireTree.Solves t17358 goal := AffineWireTree.combine t17358 l17358 goal solve17359 solve17362
theorem solve17357 : AffineWireTree.Solves t17357 goal := AffineWireTree.combine t17357 l17357 goal solve17358 solve17365
theorem solve17356 : AffineWireTree.Solves t17356 goal := AffineWireTree.combine t17356 l17356 goal solve17357 solve17368
theorem solve17355 : AffineWireTree.Solves t17355 goal := AffineWireTree.combine t17355 l17355 goal solve17356 solve17371
theorem solve17354 : AffineWireTree.Solves t17354 goal := N17354.conclusion
theorem solve17353 : AffineWireTree.Solves t17353 goal := N17353.conclusion
theorem solve17352 : AffineWireTree.Solves t17352 goal := N17352.conclusion
theorem solve17351 : AffineWireTree.Solves t17351 goal := AffineWireTree.combine t17351 l17351 goal solve17352 solve17353
theorem solve17350 : AffineWireTree.Solves t17350 goal := N17350.conclusion
theorem solve17349 : AffineWireTree.Solves t17349 goal := AffineWireTree.combine t17349 l17349 goal solve17350 solve17351
theorem solve17348 : AffineWireTree.Solves t17348 goal := AffineWireTree.combine t17348 l17348 goal solve17349 solve17354
theorem solve17347 : AffineWireTree.Solves t17347 goal := AffineWireTree.combine t17347 l17347 goal solve17348 solve17355
theorem solve17346 : AffineWireTree.Solves t17346 goal := AffineWireTree.combine t17346 l17346 goal solve17347 solve17374
theorem solve17345 : AffineWireTree.Solves t17345 goal := N17345.conclusion
theorem solve17344 : AffineWireTree.Solves t17344 goal := N17344.conclusion
theorem solve17343 : AffineWireTree.Solves t17343 goal := AffineWireTree.combine t17343 l17343 goal solve17344 solve17345
theorem solve17342 : AffineWireTree.Solves t17342 goal := N17342.conclusion
theorem solve17341 : AffineWireTree.Solves t17341 goal := AffineWireTree.combine t17341 l17341 goal solve17342 solve17343
theorem solve17340 : AffineWireTree.Solves t17340 goal := N17340.conclusion
theorem solve17339 : AffineWireTree.Solves t17339 goal := AffineWireTree.combine t17339 l17339 goal solve17340 solve17341
theorem solve17338 : AffineWireTree.Solves t17338 goal := N17338.conclusion
theorem solve17337 : AffineWireTree.Solves t17337 goal := AffineWireTree.combine t17337 l17337 goal solve17338 solve17339
theorem solve17336 : AffineWireTree.Solves t17336 goal := AffineWireTree.combine t17336 l17336 goal solve17337 solve17346
theorem solve17335 : AffineWireTree.Solves t17335 goal := N17335.conclusion
theorem solve17334 : AffineWireTree.Solves t17334 goal := N17334.conclusion
theorem solve17333 : AffineWireTree.Solves t17333 goal := AffineWireTree.combine t17333 l17333 goal solve17334 solve17335
theorem solve17332 : AffineWireTree.Solves t17332 goal := N17332.conclusion
theorem solve17331 : AffineWireTree.Solves t17331 goal := AffineWireTree.combine t17331 l17331 goal solve17332 solve17333
theorem solve17330 : AffineWireTree.Solves t17330 goal := N17330.conclusion
theorem solve17329 : AffineWireTree.Solves t17329 goal := AffineWireTree.combine t17329 l17329 goal solve17330 solve17331
theorem solve17328 : AffineWireTree.Solves t17328 goal := AffineWireTree.combine t17328 l17328 goal solve17329 solve17336
theorem solve17327 : AffineWireTree.Solves t17327 goal := AffineWireTree.combine t17327 l17327 goal solve17328 solve17375
theorem solve17326 : AffineWireTree.Solves t17326 goal := AffineWireTree.combine t17326 l17326 goal solve17327 solve17442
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1.H1 := by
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
    have v17325 : Valid t17325 x := by
      refine push_valid 38 t15749 ⟨negLinear l15749, true⟩ x v15749 ?_
      change 0 < evalLinear (negLinear l15749) x
      rw [evalLinear_neg, e15749]
      exact neg_pos.mpr (hneg 5767 (by decide))
    have e17325 : evalLinear l17325 x = signedMass w 5775 := eval_mask w 5775 l17325 (by decide +kernel)
    have v17326 : Valid t17326 x := by
      refine push_valid 38 t17325 ⟨l17325, false⟩ x v17325 ?_
      change 0 ≤ evalLinear l17325 x
      rw [e17325]
      exact hpos 5775 (by decide)
    exact solve17326 x (fun j => hw.nonneg _) (weights_mass w hw) v17326
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1.H1 := W113Vega13.PhysicalCase.solution
