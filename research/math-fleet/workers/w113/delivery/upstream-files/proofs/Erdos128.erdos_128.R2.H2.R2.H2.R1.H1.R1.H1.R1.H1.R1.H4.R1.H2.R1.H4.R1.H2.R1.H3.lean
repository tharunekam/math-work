import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1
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
def t7442 := AffineClosure.positive t7441 l7441
def l7442 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t8118 := AffineClosure.negative t7442 l7442
def l8118 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,1,-1,1]
def t8374 := AffineClosure.negative t8118 l8118
def l8374 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t8375 := AffineClosure.positive t8374 l8374
def l8375 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t8376 := AffineClosure.positive t8375 l8375
def l8376 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t8377 := AffineClosure.positive t8376 l8376
def l8377 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t8378 := AffineClosure.positive t8377 l8377
def l8378 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t8379 := AffineClosure.positive t8378 l8378
def l8379 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t8380 := AffineClosure.positive t8379 l8379
def l8380 : Linear 13 := ![-1,1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t8381 := AffineClosure.positive t8380 l8380
def t8382 := AffineClosure.negative t8380 l8380
def t8383 := AffineClosure.negative t8379 l8379
def t8384 := AffineClosure.negative t8378 l8378
def t8385 := AffineClosure.negative t8377 l8377
def t8386 := AffineClosure.negative t8376 l8376
def l8386 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t8387 := AffineClosure.positive t8386 l8386
def t8388 := AffineClosure.negative t8386 l8386
def t8389 := AffineClosure.negative t8375 l8375
def l8389 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t8390 := AffineClosure.positive t8389 l8389
def l8390 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t8391 := AffineClosure.positive t8390 l8390
def t8392 := AffineClosure.negative t8390 l8390
def t8393 := AffineClosure.negative t8389 l8389
def t8394 := AffineClosure.negative t8374 l8374
def l8394 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t8395 := AffineClosure.positive t8394 l8394
def t8396 := AffineClosure.negative t8394 l8394
def l8396 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t8397 := AffineClosure.positive t8396 l8396
def l8397 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t8398 := AffineClosure.positive t8397 l8397
def l8398 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t8399 := AffineClosure.positive t8398 l8398
def t8400 := AffineClosure.negative t8398 l8398
def l8400 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,1,-1,-1]
def t8401 := AffineClosure.positive t8400 l8400
def t8402 := AffineClosure.negative t8400 l8400
def t8403 := AffineClosure.negative t8397 l8397
def t8404 := AffineClosure.negative t8396 l8396
def l8404 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t8405 := AffineClosure.positive t8404 l8404
def l8405 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,1,-1,1]
def t8406 := AffineClosure.positive t8405 l8405
def l8406 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,1,-1,1]
def t8407 := AffineClosure.positive t8406 l8406
def l8407 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,1]
def t8408 := AffineClosure.positive t8407 l8407
def t8409 := AffineClosure.negative t8407 l8407
def t8410 := AffineClosure.negative t8406 l8406
def l8410 : Linear 13 := ![-1,-1,1,-1,1,1,1,1,-1,1,-1,-1,1]
def t8411 := AffineClosure.positive t8410 l8410
def t8412 := AffineClosure.negative t8410 l8410
def t8413 := AffineClosure.negative t8405 l8405
def l8413 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,1,-1,1]
def t8414 := AffineClosure.positive t8413 l8413
def t8415 := AffineClosure.negative t8413 l8413
def l8415 : Linear 13 := ![-1,-1,1,1,1,1,1,1,-1,1,-1,-1,1]
def t8416 := AffineClosure.positive t8415 l8415
def t8417 := AffineClosure.negative t8415 l8415
def t8418 := AffineClosure.negative t8404 l8404
def l8418 : Linear 13 := ![-1,-1,1,1,1,1,1,1,-1,1,-1,-1,1]
def t8419 := AffineClosure.positive t8418 l8418
def l8419 : Linear 13 := ![-1,-1,-1,1,1,1,1,1,-1,1,-1,-1,1]
def t8420 := AffineClosure.positive t8419 l8419
def t8421 := AffineClosure.negative t8419 l8419
def t8422 := AffineClosure.negative t8418 l8418
def l8422 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,1,-1,1]
def t8423 := AffineClosure.positive t8422 l8422
def t8424 := AffineClosure.negative t8422 l8422
def l8424 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,1]
def t8425 := AffineClosure.positive t8424 l8424
def t8426 := AffineClosure.negative t8424 l8424
end W113Vega13.C00

namespace W113Vega13.C00.N8381
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8381
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8381.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x4a31fbdb0a78f1af24,0x110101000112,[.raw 2 0x35ddfd7 29 0xa3814350a332331052e021d0816041502140210020e3217012d020304]⟩,⟨2,0x45d23a560667be922,0x110101020100,[.raw 2 0x35ddfdf 10 0x13302012d0203020106]⟩,⟨2,0x7a0821b401df45e3f2,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x76b914205ae54c9bbe,0x110101001112,[.raw 2 0x35ddf57 29 0x1e3837371e36018c311e301e2e01272021221f0a1c381601fa17012d02]⟩,⟨2,0x210c98976df1b552c2,0x110101021100,[.raw 2 0x35ddf5f 8 0x13202012d020104]⟩,⟨2,0x1c0a8418dfa91cd76a,0x110101021010,[.raw 2 0x35ddf77 21 0x13802053305310f2d0220021a02180216020e0f11]⟩,⟨2,0x1ffb4a865ca338c976,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x479e6fd033c6fff490,0x1001010111002,[.raw 2 0x1f7757f 29 0x12d0203040a3814350a332331052e021d0816041502140210020e3217]⟩,⟨2,0x130cf30fb85e7ac32e,0x1001010211001,[.raw 2 0x1f77d7d 21 0x12d0203040538053305310f2e06190214020e0a0f]⟩,⟨2,0x5d9eb2ce38f0066ce6,0x111001010002,[.raw 2 0x357ddff 21 0x136020a31052d1424021902180416021014030f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8381.length) := [(0x206e50ef08833d3c40,1,39),(0x125e49cb3a41d5c10f8,3,16),(0xc88519a34bd87d9bbc,3,26),(0xf233737cd0c6ee36,3,40),(0xb17fe3863958552f8,13,55),(0x173985bd1b09edb4f0,14,20),(0x14164d8901e89ea990,14,22),(0x37fd2c0ae50189296e,14,44),(0x2ba915e04d2313c924,14,49),(0x54b0cab5e979bafe80,14,55),(0xc58c2fef35bc8f7d76,15,49),(0x12d40f92b3d50098d3e,15,55),(0x2ebeb1c3311e81c1c4,16,22),(0x628a4fb180b0066d7c,16,26),(0x18f6823066e7ba62eb0,16,35),(0x11f867daeadc798c4,16,39),(0x10568cda141a57a9d0,17,49),(0x1515ade7a392da74ba,17,56),(0x4a07f8ce4ab65f3ba0,20,21),(0x222af94eebf484b3c0,20,31),(0x5c50d425825dbc21a,20,39),(0xf9083029db57123494,20,49),(0x1a1d28e8a21c563a9b4,20,50),(0x11b5a14a4897a83eba8,20,51),(0xa08127670b04fdb320,21,44),(0x125a1bd3fd2ef52bde,21,45),(0x109c3618af5b8392e1c,21,46),(0x130be21e6b61eb6248,22,22),(0x73a18e580f862b9580,22,24),(0xc924e73bfa7cee0b00,22,55),(0x4e9383c5579f786a28,23,24),(0xf46aeed38573ed437c,23,36),(0x3f380596cc95c9422e,23,46),(0xbfbb0be29ac86bfb8,23,48),(0xc21641d501adc5e74,24,25),(0xd35b61b99d8e56622,24,39),(0x6cf34ee724da3b62,24,40),(0x15ecf470a401e8c82da,24,44),(0x2114b6020a991d4ae3a,24,46),(0x56295ceb9ad13b9a14,25,25),(0x61993877d559108fe,25,39),(0x122c042d11e9ceb20be,25,45),(0x4f585653be55bb7c76,25,48),(0x808cd4de97150f81de,25,54),(0x98e31d51a85f2c8ee8,25,56),(0x4d1a81e64ba0218fac,26,34),(0xb6333d192f1172f198,26,43),(0x2bca4b0ba2d0d969e8,26,46),(0x7c0d602457722eb18e,26,49),(0x26de44879b4507e066,27,49),(0x12d6f2ab03352e0c6,29,49),(0x3386bf5999007d8ea0,29,50),(0x8d58848b6e1fed9df0,29,55),(0x26d6bc622cc1243042,30,45),(0x4bf7729f8192194d9e,30,46),(0x1a38ab2ef1de1b246b8,31,44),(0x9e202f5080d766bde,31,45),(0xf9f6b75b303f5550be,31,46),(0x163ff7c2d740ab32ea,31,52),(0x363bc973e065dfd974,31,53),(0x119e2361225f2418a54,31,55),(0x2324d33f7e1831f1708,32,45),(0x1b6686cf63abb03d4a4,32,46),(0x53d790cbf3ece43c12,32,48),(0x14e7178ea6f8036ba14,32,56),(0x15b19fddb51550bed84,33,49),(0x6caafffd29a0df0fe6,33,55),(0x3195e587cd58ec36cbc,35,56),(0x1c9a7a5128d85476f2,36,39),(0x26dbd8c2f9a6824a40,38,45),(0x26acfc62b771635b59,38,49),(0x1c98fa7a775cf00363,38,55),(0x15f194d97e85be8713,38,56),(0x833e9e9d5dc132a92,39,45),(0x1c03d8d3f166bd6c7,39,49),(0x1d4f79c8f0ce3ddc72,39,51),(0x22f51b05dd3ab9500,39,56),(0x4e38171cf3f37c2d0,40,55),(0x137e3bf9f63331d1e3,42,49),(0x2bd7e9b8a04b09e39,44,51),(0x379feb671a21abff49,48,48),(0x497acf0465f1d64af27,49,51)]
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
theorem conclusion : AffineWireTree.Solves t8381 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8381

namespace W113Vega13.C00.N8382
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8382
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8382.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x157a15a93a0916d5ff82,0x110101011002,[.raw 2 0x35ddd7f 10 0x1350203040138020104]⟩,⟨2,0xb40a3eba4855737e80a6,0x110101010002,[.raw 2 0x35dddff 10 0x1350201380203020106]⟩,⟨2,0x17d99fc9029033f3bd74,0x110101021100,[.raw 2 0x35ddf5f 8 0x13202012d020104]⟩,⟨2,0x23fb31f672b4b945b000,0x110101001112,[.raw 2 0x35ddf57 21 0x5370a310530052e052c0421021f04161411012d02]⟩,⟨2,0x780e63112c2349d817e,0x110101021110,[.raw 2 0x35ddf57 8 0x132020104012d02]⟩,⟨2,0x7e1fcd45205c2e29c6,0x110101020100,[.raw 2 0x35ddfdf 10 0x13302012d0203020106]⟩,⟨2,0x27628de4a0959a4345e6,0x110101010200,[.raw 2 0x35dddff 10 0x1330201380203020106]⟩,⟨2,0xfbd9f869f3ccbbca364,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1fb3f0f6b3c254e10458,0x110101200110,[.raw 2 0x35ddfd7 25 0x5370a330a310f2e052c0a23061904140a010f13012d020304]⟩,⟨2,0x308be2c85145c2c0ff06,0x1001010110002,[.raw 2 0x1f775ff 21 0x12d0205370a310530052e052c0421021f04161411]⟩,⟨2,0x44e5d5c68cfc237fe950,0x1001010111002,[.raw 2 0x1f7757f 29 0x12d020304053705350a331431052e052c0a24021d061602150a011e17]⟩,⟨2,0x122f8a274ded6eba22ae,0x1001010211001,[.raw 2 0x1f77d7d 25 0x12d02030405370a330a310f2e052c0a23061904140a010f13]⟩,⟨2,0x7f8e942b431ac6608b18,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0xda253473c1ee8ba93a6,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x281c165bc53a77ab07c,0x1001010101112,[.raw 2 0x1f77757 10 0x1380203020106013502]⟩,⟨2,0x3809e3218bccf3de23ac,0x111001010002,[.raw 2 0x357ddff 21 0x136020a31052d1424021902180416021014030f11]⟩,⟨2,0x421a97a7c570c3ad4022,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8382.length) := [(0x44ed199eecc64e26e954,1,39),(0x7f75e1b90cfe0661438c,3,26),(0x1ce106a009525abc7280,4,39),(0xb80ca4456b7e3ce2d2,13,39),(0x16873de90bcfc4d93758a,13,49),(0x6cc09b50fbb5b49ff2e8,14,22),(0x3d2f505e47c5ca4f1f44,14,26),(0x1150658af71b33b0654d0,15,46),(0x96cc06de328efb0fe51a,15,49),(0x9c4093f5e0568be49c82,15,55),(0x106b832f8e5ed2f051c,16,22),(0x213b3176a01773037210,16,35),(0x7ec104d3e61bb8070d3c,16,54),(0x747345d7d6b133c9413e,16,55),(0x5dfabf6bfb8bf30b352,16,56),(0x2f7cd67d29fb41ca056,19,51),(0xa361cc668e37b8261004,20,31),(0xb814b1c8e124fce0d72,20,39),(0x50d386c0a141561cdd20,20,46),(0x18829f866af37c9b76db8,20,51),(0x3eb28243f8a45d1fe274,20,55),(0x89b89136a1300cc3bddc,20,56),(0x72f4121d4f0d883d9796,21,45),(0x120c1995f1cd58ba3a58,21,46),(0x58925a4647b60a039646,22,44),(0x67cf60bbd76926e09b32,22,55),(0x105c1bc50472248c9bf4,23,29),(0x196086a776764cceb388,23,53),(0x85e8fbf19c9359bb88f8,24,25),(0xb55d634f97ddc0f5360,24,28),(0x4525055fa2d90e1955b0,24,29),(0xfd39f954e22eb1a5436,24,40),(0x6659033230eb73585014,25,25),(0x27aff78e113544e217dc,25,29),(0x315b9a0831417b4340dc,25,43),(0xf077582db32f6421f7e8,25,48),(0x611471edc5952e7d4610,26,26),(0x29b3944a9a2e9159920,26,39),(0x1eb500bca6adb63ca4196,26,43),(0x3c3e640edf55165c1f6a,26,49),(0x7bc7041ffd5231fc8b6c,26,55),(0x9e5ebe5d5e864cf34c66,27,44),(0x73caa859ca0d571bee68,29,48),(0x2c184eb5903732554d34,29,49),(0x45c7baa32354e058d4dc,29,51),(0x1a3362efabc17dc823c0,29,52),(0x5bf48a650c005f9c30,30,46),(0xac2637e97cad856ef444,31,44),(0x752eb7481472a42d377c,31,45),(0x1fe08d159ecc5b2c49a8,31,46),(0xf3d06758fb31cdd04ec,31,54),(0x98673cced1ff5c0ba2a,31,56),(0x4e582916b723fa4f94c4,32,46),(0x203c81a003d85b8be5d8,32,48),(0x14f0179d0ab734da3018,32,52),(0x1c50b4684d1cfa98126f2,33,49),(0x1d088b8337d28e0374886,33,55),(0x14b18d130f54354e687c,35,39),(0xed8733d7f70d97f6910,36,40),(0xaeac1811aaa8af855f7,38,46),(0x2138b6216e349da02181,38,49),(0x1ec327132804a59088eb,38,55),(0xa0851ffedb02028fa88,39,45),(0x19b01f3de263a459a8a6,39,51),(0x1c6596935e1c96949942,40,44),(0x8e389ed5099453b4d30,40,46),(0x13a922d72a9e2fb6b17b,40,55),(0x17d10df8472e4c922e75,41,49),(0xa1b252daf4733dd988e,41,55),(0x7c1aff0d89bda97a272,42,55),(0x3463d53fd159b896a708b,49,51),(0x2e054083d61d22b275570,51,52)]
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
theorem conclusion : AffineWireTree.Solves t8382 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8382

namespace W113Vega13.C00.N8383
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8383
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8383.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xaa57fa6d516ca,0x110101001112,[.raw 2 0x35ddf57 10 0x131020a020306012d02]⟩,⟨2,0x1c8610cc4918d94,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1333a15a5e4cef0,0x110101020110,[.raw 2 0x35ddfd7 10 0x133020104012d020304]⟩,⟨2,0x698b0194ddfb5a,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d020131020a020306]⟩,⟨2,0x70ab19a9e13e74,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x3c31788b39cb156,0x110101010002,[.raw 2 0x35dddff 10 0x135020137020c020306]⟩,⟨2,0x7088db6bbc70ba,0x110101011002,[.raw 2 0x35ddd7f 10 0x1350203040137020c04]⟩,⟨2,0x93436a67eaea54,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x5f5f62a9663666,0x110101000112,[.raw 2 0x35ddfd7 10 0x131020a04012d020304]⟩,⟨2,0x18901df621ead98,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x512dd237d44634,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0xa5696d8ccf5afe,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8383.length) := [(0x140f66362a3eaf0,1,25),(0x94d85d1c2a07a60,1,43),(0xafcc39b6fe75a2e,1,49),(0xeaade3803d4f38c,3,13),(0x2ea37698914c76c,3,15),(0x121f34664395060,3,17),(0x66ae1598f141960,3,18),(0x769a25573cef190,3,33),(0x163c3c1eacb5956,3,38),(0x3c151a897da68d4,12,13),(0x7e6460da80fe1ac,12,14),(0x54b4305e7ffffc0,12,16),(0x140ac28594c346,12,39),(0x512b48fbb6cf8ec,12,43),(0x8e76886f7b9f09c,12,50),(0x13457265718f14a6,12,54),(0xdd838e7bb4ecc,13,13),(0x2564caa0fe5d54,13,16),(0x778d98e8bcc7b8,13,29),(0x5dbc462af0f116e,13,49),(0x2864c4f2b97dcaa,14,46),(0x7c041b0322132c,16,24),(0x21db12fbd05a04c,16,43),(0x18c0fe209e9853a,16,50),(0x2969769a22cad6c,20,35),(0x3e7795d142da2a,20,39),(0x2bcc96beee2b48,20,47),(0x2f3fe4a18ca62da,20,49),(0x1f01d9103406b38,20,51),(0x4753139f7065744,20,53),(0x175fb88f551d0c4,20,54),(0x3ea4d3d320a4d08,22,35),(0x1e80225c323d50,22,39),(0x16037d067af3b26,22,49),(0x3466818a42c9d4,24,36),(0x205237a11a39e2,24,39),(0x1f82c72e6eaa28,24,40),(0x438c58fc55ae72a,24,44),(0xe2d8188bc0f2ba,24,47),(0x8fec22407bac9e,24,52),(0x5b53d6f5631782,24,53),(0x4debdb6ae8d56c,25,25),(0x51b59330fd075a8,25,43),(0x76a75bb87c22b74,25,48),(0x3c8b2b894226fc,26,43),(0x4a825a5fb4583a0,26,49),(0x18b0fbd8a7487fc,29,36),(0x32eedc39f00b22,29,39),(0x6a537025c8f5f84,29,50),(0x23174c11834de34,29,51),(0x104275d116d19fc,31,44),(0xfd1d3f2b5eeb30,32,48),(0x24afaaee14d544,33,39),(0xb9cf7337e18df2,33,49),(0x129afade7a460aea,35,49),(0x113ae73309ee664,36,39),(0x83e14b30173b496,36,48),(0x92d518282b92602,36,51),(0x2fa07457094d497e,36,53),(0xd98ac739a0513,38,46),(0xfabef127fd726c,39,51),(0x7a8dd2b2924bee0,43,43),(0x6a805f3fc1ebbea,43,45),(0x7d7964e034e685a,43,48),(0xca3bd268e7e8f70,44,44),(0x19c9f72f3b09584,44,52),(0xe191c82bf7305ed,45,51),(0xa48b7eac4e3f1b6,46,46),(0x1b7c3f00272ac58,46,47),(0xec5a849c65cdb2c,46,50),(0x9fa427d8ab6abe,46,51),(0x1650fc3909121b,48,48),(0x99b5ffb0b927916,49,50),(0x10c81699c61a2044,49,51),(0xd0837cdde656a,49,54),(0x432bd0afe0f1b1,49,55),(0xe6d8c9ad1916e9,51,52),(0x329aa17180b4c20,52,52),(0xe836111c5c6c23e,52,53),(0x2cce2f31cb7260b,52,54)]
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
theorem conclusion : AffineWireTree.Solves t8383 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8383

namespace W113Vega13.C00.N8384
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8384.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x9f0854028b7620c,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1360132012d06012c02]⟩,⟨2,0x90ee1c9133c4bb8,0x110101020110,[.raw 2 0x35ddfd7 10 0x133020104012d020304]⟩,⟨2,0x1cca333176556260,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x532f25be7ba67d4,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xd6035d95d8c6f0e,0x110101001112,[.raw 2 0x35ddf57 10 0x131020a020306012d02]⟩,⟨2,0x1389a6ad830848a0,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x33cc0685653464bc,0x110201010001,[.raw 2 0x35fddfd 8 0x135020136020904]⟩,⟨2,0x32ef0afdf87eea6,0x110101000112,[.raw 2 0x35ddfd7 10 0x131020a04012d020304]⟩,⟨2,0x653186bcaccab10,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x215e8d50a0da9d0,0x1001010210011,[.raw 2 0x1f77df5 10 0x12d020104012e020604]⟩,⟨2,0xcc3d1aa9dc4d96,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d020131020a020306]⟩,⟨2,0xe99b23a9efe412,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d0203040131020a04]⟩,⟨2,0x23e795d212c8394,0x101201010001,[.raw 2 0x377ddfd 8 0x134020136020a04]⟩,⟨2,0x2448941e8373a88,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1c6dd0f64d88818,0x111021010001,[.raw 2 0x357ddfd 10 0x132012d012c06013602]⟩,⟨2,0x6543e6c0451b50,0x1001010121001,[.raw 2 0x1f7777d 10 0x12d0203040133020104]⟩,⟨2,0x581140d8aa60870,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201360132012d06]⟩,⟨2,0x616cbaa0a7290c4,0x110121000110,[.raw 2 0x35ddfd7 12 0x1360133012c06012d020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8384.length) := [(0xc56c75764cd4b9c,1,39),(0x41fb67bb3663a808,3,13),(0x20683d4303d97900,3,14),(0xc5111265e2bd8158,3,33),(0x664a11f34081bfe,3,38),(0x21707a804d816ec,3,40),(0x14057d192ce17614,3,41),(0x721613ab7c32f5c8,12,13),(0x2d32c30e9d5c39c8,12,14),(0x331a24188b538b98,12,33),(0x19fbf0f0df8c088,13,14),(0x5746c90144d7e9a0,13,49),(0x2799f0ff08a16800,14,44),(0xc10d7ba0b5bf7ca,14,46),(0x1c65429a4ffc4aec,14,47),(0x11846dd16f1f009c,16,50),(0x13151e9c6acde28,17,29),(0x2c3c11ce21446b28,18,50),(0x24071ed86c7392ac,19,43),(0x5361c58d598121c,20,39),(0x10a1fb774aa1d424,20,49),(0x43770923986dd600,21,46),(0x24cc3ca5fc97c53c,21,49),(0x18b4b8a87ad1f47c,21,53),(0xbfb47476d7fb66c,22,47),(0x10fa4784e2ce6f08,22,49),(0x17a2a425f7430ab4,22,50),(0x9945fa7ab9d0954,23,46),(0x25d87ec6f9fbdf00,23,53),(0x4139c3ca8da6928,24,29),(0x2ebc6d2557dbb34,24,39),(0x12749b0f9fd19d24,24,48),(0x1cfa0f9fa1a1b1f8,25,25),(0xc8567f6d312edd0,25,29),(0x446fbcf854227ab4,25,48),(0x37c73dc287096a42,25,54),(0xa4041884eee10bc,26,43),(0x9c6bb32a242030,26,48),(0xcb2f2f06dea244,26,54),(0x3354a9bdaa86f148,29,35),(0x3fa1574b518e68c,29,43),(0x83d1209352e6680,29,48),(0x29c4392c0947cadc,29,49),(0x2b4a7b78a28b2ee4,29,50),(0x59e99fea7894ab38,29,51),(0x20255ae58f730b8,31,44),(0x132ceb0a5bb9380a,31,46),(0x96a5fa0d4af7740,31,49),(0x351c67ae0188cd00,32,46),(0x1c8f5a3a7d1aebb4,32,49),(0x12e6a75b0aceb8ea,32,54),(0x148940377606b680,33,46),(0xfb189dabe613f30,33,49),(0x2f0e911337491ccc,34,43),(0x6ed30840c7d988,39,44),(0x10cfdbece3de328,39,49),(0x6b3efd16617786b,39,50),(0x3a9e217b8aaaaf7,39,51),(0xc06a4af8b8fd08,39,54),(0x65444c9c17a8b8c,40,50),(0x9a367402f2cc9e,40,52),(0x55f371f859f32656,43,43),(0x18d7cb1f6a1dc5aa,43,48),(0x5dd3b40fd2d1c7ee,43,54),(0x3bf6ff48f230180e,44,44),(0x2e0829d0dafb0cd8,44,50),(0x2112c33ffd166686,44,52),(0x114e56ad463252d6,45,48),(0xa14192ae05222d8c,45,53),(0x681e0bca3e668a83,46,47),(0x5b52536c4993b0f0,49,50),(0x56d0af663792c81c,49,51),(0xf8b4fc744f5033b3,51,54),(0x6220cc69cba63b76,53,53)]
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
theorem conclusion : AffineWireTree.Solves t8384 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8384

namespace W113Vega13.C00.N8385
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8385
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8385.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xf954dbe50bcdad59e8,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1350132012d022408012c02]⟩,⟨2,0x706e65e38afd3e4680,0x1200100111100,[.raw 2 0x1fdf55f 10 0x135012f012b06012c02]⟩,⟨2,0x101a0dfd90fc229d098,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020135012f012c06]⟩,⟨2,0xa910362ae16bc5d200,0x110101020110,[.raw 2 0x35ddfd7 10 0x133020104012d020304]⟩,⟨2,0xdd3d6c4106f25e7772,0x110121001110,[.raw 2 0x35ddf57 12 0x1350132012c022408012d02]⟩,⟨2,0x551a142087678a030c,0x110101001112,[.raw 2 0x35ddf57 10 0x131020a020306012d02]⟩,⟨2,0x7493ffd3cc51c65dee,0x110101010201,[.raw 2 0x35dddfd 23 0x5340f330531052f0a2d02210220021f04161413013502]⟩,⟨2,0x5b6394042dcead69ea,0x110101000112,[.raw 2 0x35ddfd7 10 0x131020a04012d020304]⟩,⟨2,0x2a69db2f149a725558,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d0203040131020a04]⟩,⟨2,0x1621434a7fd908da9e8,0x112101010001,[.raw 2 0x35dddfd 8 0x134020a04013502]⟩,⟨2,0x8bab34576bb22de674,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x13251a4662684e6d220,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x10ed24a7acb0629d31e,0x1001010101210,[.raw 2 0x1f77777 23 0x1350205340f330531052f0a2d02210220021f04161413]⟩,⟨2,0x1b92b43884f2922396,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x381ee035fa9fa153ac,0x102101010001,[.raw 2 0x37dddfd 8 0x134020135020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8385.length) := [(0x744f81551d8aa4dd388,3,13),(0xd587108da6b8731590,3,33),(0x13cd18aecb733ce0c62,3,38),(0x6e91caffb4c6f6bfd8,3,40),(0x5948d72ce32295550,12,26),(0x2c1b3abb8d2127c44a6,13,47),(0x2342817af9b91857f8,13,48),(0xa3a7074debf8f4df92,13,49),(0xfa6cbcbb9e667745e0,13,53),(0x68f76ff9dae1ea110c,14,14),(0x87fd35f9f0614e30e,14,39),(0x15a4717e4fd4de1606,14,47),(0x148568d6efcbbb17e08,14,53),(0x461dc0677d7acc6c02,15,46),(0x239c7376ab10df7ad06,15,47),(0x47517d349f9e6b447c,16,47),(0x36a70340bac099dd78a,16,49),(0x3ceba1fdabef0288148,16,50),(0x8852da6cc47e651430,17,53),(0x23d17aa090d01f7ffc2,18,50),(0x3f6545c7d2a4990fa6,19,43),(0x16675ce7ad6446176,19,51),(0x1f22a416e4542ad04e,20,39),(0x5ef9701cd9336db234,20,49),(0x1070871ebab5bfd52cc,20,51),(0x115f7139956eba042e8,21,36),(0x6a7034ea1977fe462,22,39),(0x510977af48b78d5d296,22,46),(0x10f0e66c590dff05e78,22,47),(0x6f5436336c65132960,22,49),(0xb83b0fd3125dd8838,22,50),(0x898c4f02bffc3da030,22,51),(0x1a6f7b2fac19ad99e9c,23,36),(0x407b887738233db16bc,24,36),(0x376e7a89e89e9d5356,24,46),(0x1242817cc6fa1579436,24,48),(0x2c297174f609791a34,25,25),(0x4a352d7eae546fa8fc8,25,48),(0x13667f90d6426d50b26,26,43),(0x65e0ec37a6d7ebe64e,26,47),(0xa4de7c49b88cb55606,28,47),(0x1f7c990ebd83f3a002,29,39),(0x10ce80e6334a2f33534,29,43),(0x6d906ffa1c3e605d66,29,49),(0xe8d85cbce0a770331c,29,50),(0x57d21b408c938bb9aa6,29,51),(0x55edc51c1ed289c504,29,52),(0xe5253ac4f83ecbc56e,30,48),(0x394962438a2b4d99c4,31,31),(0x2bb97c1aaa43de6e3dc,31,44),(0x3381ff1cce7925be58,31,47),(0xad79a0c7c6621aceaf4,32,36),(0x526ff1c7dddeebe0f0,32,49),(0xc45560c085ea388686,32,52),(0x2e7d6ce9fe89824faa8,33,46),(0x3da97de4fa9f01055de,33,47),(0x29ea0d3cdb9b6f4fa12,33,49),(0xca77823bd815a1ae30,36,38),(0xbbd784b7617c8c280f,38,46),(0x3bbe421a649f40493,38,48),(0x179c57f1bd977b8ff4,39,44),(0xb2d4a70d3162d90efa,39,51),(0x1bf1142001134e4138,39,52),(0x12a2354214fa520692,40,44),(0x372f18ce271819b14b,40,46),(0x1b5d92a2e2d07150dc,40,47),(0xaf979755be2c4a883,40,50),(0x491faa6e65e2318774,40,52),(0x336907cd6a1ab2875a,41,51),(0x642d7614338430146,41,52),(0x422c6e3f7dc2d2413b9,43,43),(0x20726d27a5b945a450d,43,48),(0xa2cf7ba46addd36654,45,45),(0xd669c058e61cf7d779,46,46),(0x731044629cb5a4b1f0,46,47),(0x6d3a9adc2d42a324f22,49,51),(0x4880ba8b457a752e939,53,53)]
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
theorem conclusion : AffineWireTree.Solves t8385 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8385

namespace W113Vega13.C00.N8387
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8387
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8387.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x119980d23cfc,0x110101201110,[.raw 2 0x35ddf57 25 0x53405310530192e01270a230a21021e021d08192315012d02]⟩,⟨2,0xd6aebb4d42e8,0x110101021110,[.raw 2 0x35ddf57 8 0x132020104012d02]⟩,⟨2,0x1de2fba39c064,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x163efe6df2024,0x110101000112,[.raw 2 0x35ddfd7 25 0x53405330f31052f052e021f041d021602151913012d020304]⟩,⟨2,0x36c0d92da2294,0x110101011002,[.raw 2 0x35ddd7f 12 0x1350201340131012d020908]⟩,⟨2,0x12aeeb5ef6030,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1992c08d98680,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x1835c413f1d4,0x1001010111002,[.raw 2 0x1f7757f 25 0x12d020304053405330f31052f052e021f041d021602151913]⟩,⟨2,0x149ccf4fa09cc,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x7202efa58610,0x1010010201110,[.raw 2 0x1df7f57 30 0x13402019631193001af2d192c4b2b032702260a201e1d321c141901e117]⟩,⟨2,0x1d4644489d7c,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x35435d8d6014,0x101101010201,[.raw 2 0x375ddfd 12 0x1320131012d020908013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8387.length) := [(0x143bcd1c26fa0,1,43),(0x14d33b9e50b6b4,3,13),(0xe7411e8863a54,3,16),(0xe6a40f1aa41c8,3,24),(0x854d9fe7abb08,3,29),(0x296b9368a6bfe,3,43),(0x14650a1a7ab1e,3,46),(0x5861a0aaae588,3,47),(0x4def23e473baa,3,50),(0x2fce0bfdddc32,3,51),(0x147955bde5fa06,3,53),(0xf4bc7ce6aec8,7,29),(0x3251864b281b80,12,12),(0x28781011dc340,12,14),(0x1908c36dfaa58a,12,43),(0xf0e9aae8da82c,12,51),(0x2a062ba88b0f2,13,49),(0x49d248f371d6,14,49),(0x2c1c7d0ed0fd8,14,52),(0x9397fa529010,16,50),(0x18f42e097f690,16,53),(0x9e5b54e35c58,19,49),(0x149f96b2053e6,20,49),(0x50570ba8dbdfc,20,51),(0x3d5bfc22be84,21,49),(0x3645bdc512f8,22,39),(0x5d6a98dace0f0,22,46),(0x4c58105b5e30c,23,46),(0x9b0b13aab90b4,24,36),(0x130ff6239c665c,24,44),(0x5046dc5e94a44,24,48),(0x5e40dd767600,25,25),(0x247c2ac6dfc78,25,29),(0x6658f9fdb415c,25,45),(0x6f17b8fcf0ed8,25,48),(0x47bca60cee474,25,52),(0x4a0dddf8c8df6,26,49),(0x11f553db8eec8,29,35),(0x3b922e5f1700,29,39),(0x26347066be5c,29,40),(0x296ffbf6c2336,29,43),(0x631a947e3808c,29,44),(0x8208b1036117c,29,49),(0xc745dc1348038,29,50),(0x5299fb52f34f0,29,52),(0x13771602da6a4,29,53),(0x5608b2907a96c,30,36),(0xc76b56f319564,34,52),(0x6d5dea131a428,35,45),(0x23550b5b14d6a4,35,49),(0x60d7404207994,35,52),(0xa8d00e215174,36,43),(0x4985b85c87378,36,44),(0x69a70cb909cbe,36,48),(0x15d1a16d04e548,36,51),(0x13a456bfd012d6,36,53),(0x2b653bd4229c,38,46),(0xd4b2e65ee70,39,45),(0x5acfadf13b96,39,49),(0x14b2103db593c,39,51),(0xb099cb8136dc,39,52),(0x596e28cdd102,39,53),(0x6baf5f122fd0,42,49),(0x10aeaf8ad852e5,43,43),(0x77ba7deedeef1,43,45),(0xb7b8516fe6367,43,48),(0xe43b571fed52b,43,52),(0x1083b4fe4b6e5e,44,44),(0x17e5fd9134c0e2,45,51),(0x37143efc7a9d2,46,46),(0x4523d98fd8ba4,46,48),(0xe69d536d627ba,46,50),(0x57b37bfb9ce5a,48,48),(0x17ce997e4a076,48,51),(0x1c5f4a02fef16f,49,51),(0x2607bdc97a6cf,49,52),(0x35581deff8bac,51,52),(0x7cd17a5427c0a,52,52),(0x86499e52ebe68,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t8387 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8387

namespace W113Vega13.C00.N8388
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8388
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8388.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x19b7a6baf995fc1c5ac,0x1000120111100,[.raw 2 0x1fdf55f 14 0x1350132012d022402030a012c02]⟩,⟨2,0x4567e305bfdc332a70,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x3703008ff912418022,0x110121001110,[.raw 2 0x35ddf57 14 0x1350132012c022402030a012d02]⟩,⟨2,0x13c77addb5c3fd391ac,0x110121000110,[.raw 2 0x35ddfd7 14 0x1350132012c022408012d020304]⟩,⟨2,0x49e4b7c651969a1110,0x110101000112,[.raw 2 0x35ddfd7 25 0x53405330f31052f052e021f041d021602151913012d020304]⟩,⟨2,0x497ebaadf07a1b6a66,0x110101001112,[.raw 2 0x35ddf57 29 0x53405320f310530052f052e052c0221021f021d041614031919012d02]⟩,⟨2,0x9e806d74bdf81c2660,0x110101020110,[.raw 2 0x35ddfd7 10 0x133020104012d020304]⟩,⟨2,0x12668ea0374fe26e422,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xe43878727859d5e60,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b020f3405310f30052f052e0a2d142c0a24021d0219021604151919]⟩,⟨2,0x2fc25d18ffb4ea33d4,0x1200100110100,[.raw 2 0x1fdf5df 12 0x135012f012b06012c020304]⟩,⟨2,0x8cbd91dcb0b9005d2,0x1001010110002,[.raw 2 0x1f775ff 29 0x12d02053405320f310530052f052e052c0221021f021d041614031919]⟩,⟨2,0xb908c294b4b85fd26,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d020132020104]⟩,⟨2,0x2cd6d6ffd4e6c0982,0x1001010121001,[.raw 2 0x1f7777d 10 0x12d0203040133020104]⟩,⟨2,0x27f814072e6d3630d6,0x110101010201,[.raw 2 0x35dddfd 25 0x143305320a31052f0f2d0221021f021c041619130135020304]⟩,⟨2,0x4040e1338deeb26116,0x1001102111000,[.raw 2 0x1f5f57f 14 0x13002013401320131012d012c0a]⟩,⟨2,0x25fdecf240e10155a2,0x110012000111,[.raw 2 0x35f7fd5 14 0x13401320131012d012c0a013002]⟩,⟨2,0x92e24ae35bc94fbdfc,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0xa08335128e0688c2b4,0x1001010201110,[.raw 2 0x1f77f57 21 0x135020304052f0a2e052d0220021f021d04190a0f]⟩,⟨2,0x7a0f1fb91e3703c55c,0x1001010100210,[.raw 2 0x1f777f7 23 0x1350219320a31052f0f2d0221021f021c04160a031913]⟩,⟨2,0xaa35907ab146bdd17e,0x1001010101210,[.raw 2 0x1f77777 25 0x135020304143305320a31052f0f2d0221021f021c04161913]⟩,⟨2,0x8b5248cbc7346e3866,0x110121010001,[.raw 2 0x35dddfd 14 0x132012d012c0224080135020304]⟩,⟨2,0x72fc3c2d7942527544,0x2110101010001,[.raw 2 0x35dddfd 8 0x12f020135020304]⟩,⟨2,0x302ccbf3e650345618,0x101101210001,[.raw 2 0x375ddfd 30 0x19631193001af2d192c4b2b032702260a201e1d321c141901e117013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8388.length) := [(0x6b79a18d286f6404d20,12,13),(0x134646d3496137094c,13,47),(0x239d018a5a8de2d8d80,13,52),(0x17fe2cf01c45d56ac6,14,39),(0x1c363fcd6aa76f92e6,14,44),(0x19335f6cbb584ae972,14,47),(0x9d523c968ac254ec86,14,49),(0x107adf1a650dca96a84,14,52),(0x7042a30da26265c936,15,46),(0x22c5f99c97ce115d1b0,16,47),(0x2f314faa719c8738032,16,49),(0x69d9a43de4822dc06b6,16,50),(0x5be34a0a83f0035f7c,18,47),(0x38f20e128590f7b6ea,19,47),(0x2cd4d3221344e12f1a4,20,53),(0x36e74ecaac41bdcaafc,21,36),(0xdafd4cfea4828b560,21,46),(0x53c73d683ba32d13070,22,46),(0x263121bdf7e75dcabfc,23,36),(0xd3c624bc1280fdbdba8,24,36),(0x839521b36f58452d46,24,46),(0x27a3e328e7b307317b2,24,52),(0xbbc1d20ce5c7664e64,25,29),(0x115a9f34a07b2d0eaf0,25,48),(0x16ef79d4a7e7934e59e,26,43),(0x16afe61fed2fd2420e8,26,46),(0x1a0869e7d66ce5ad34e,26,47),(0xdd6425da55e0a66116,26,52),(0x14a603dbd0d2104c20,29,35),(0x19c0ebd323adb9ccec,29,38),(0x240aacf8a25b6a027a,29,39),(0x1fd7b3cbafb7d3265b4,29,43),(0x9aadffdf89f7d77cc0,29,48),(0x9d9e92a07a678fbf6e,29,49),(0x60e5d7c3ff950474574,29,51),(0x6d60e5b4f8bab4302c,29,53),(0xb07490c7523c5c0c04,30,48),(0x1a778634619531676dc,31,36),(0x5ca2bbec64cd50ec05c,31,44),(0x21c45710df08367ce1e,31,46),(0x182f2e5957d2a156776,31,47),(0x2bfaf128ee34bb4596,31,49),(0x11247bd0fe9d718661b0,32,36),(0x149fc22349936b4eec6,32,46),(0x27fd6b4c24cc76e1e4e,32,48),(0x1a0fbbf13f28bcfe268,33,36),(0xc11b8c4d4464587ec4,33,46),(0x3abda5c65ab55290fd0,33,47),(0xd9d78292223f7ba868,33,49),(0x5681933a2db76aaf4f2,35,47),(0x87d98c04545a7da960,38,46),(0x3d9243ee0f15e26a5,38,48),(0x5f3694a891d480a32,39,49),(0x2e317620c16ad20033,39,50),(0x36119c484532dfc43a,39,51),(0x12bcde125a7e52fcc7,40,44),(0x7145b22b666aa33fa3,40,45),(0x6375b91262e067a7c7,40,48),(0xb6c1ae2f7eac4cbdec,40,51),(0x18358a47997eb34dae,41,51),(0x61d5b2d8f6664d4714,42,46),(0x24d73ca5ad8fb6971e,42,49),(0x50684f2d1f097e209f0,43,43),(0x294d88d57a172820fce,43,45),(0xd4c41071e6bdf12461,43,48),(0x1fa08df4fc3a724ba14,43,52),(0x49a12108a263388e1a,44,44),(0xcfd780b41203a93b6be,49,51),(0x659a1c32b245c4e8296,53,53)]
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
theorem conclusion : AffineWireTree.Solves t8388 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8388

namespace W113Vega13.C00.N8391
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8391
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8391.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2c9fc8624911d6b4,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2812c6670ef440c2a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x137b2631a93169db4,0x110101001112,[.raw 2 0x35ddf57 10 0x131020a020306012d02]⟩,⟨2,0xae6643fc1782a0a2,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d0203040131020a04]⟩,⟨2,0xa3d385e7ae22f28e,0x110101010002,[.raw 2 0x35dddff 23 0x135020f330a310a23021f041a041806160211020e2313]⟩,⟨2,0x14e64cc17c3fd92a,0x110101021110,[.raw 2 0x35ddf57 8 0x132020104012d02]⟩,⟨2,0x1ff65a196225ceef8,0x110201010001,[.raw 2 0x35fddfd 28 0x135023733373103270821081d081a08192c18161408101e0101a517]⟩,⟨2,0x51d1a85f63234d92,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x15de9e41e1e5a3a2,0x1001210101110,[.raw 2 0x1f77757 28 0x3733373103270821081d081a08192c18161408101e0101a517013502]⟩,⟨2,0x241f2c2873c1fe84,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x12f71ee77e06d590,0x1001010101112,[.raw 2 0x1f77757 23 0xf330a310a23021f041a041806160211020e2313013502]⟩,⟨2,0x4aef21f2ecaada08,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x74eeec89892fc73c,0x1001010210011,[.raw 2 0x1f77df5 10 0x12d020104012e020604]⟩,⟨2,0x2a0bf7bd287e8700,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8391.length) := [(0x129616df259b78438,1,17),(0x72066abb16d8874,1,39),(0x54413f689f2db2908,12,13),(0x56f78597bfaa6b00,12,14),(0x1837cb92c89d9c7c0,12,15),(0xec5c0ece928f3d70,13,13),(0x55e9cd908e3e83bc,13,14),(0x16c94b05e2ab1f270,13,24),(0xd6fcfb55dbe293b0,13,29),(0x3b5774321784e5af4,13,49),(0x24030517b82a40756,13,50),(0x726555b4dda0c24a6,13,51),(0xa5e45200fef08648,14,14),(0x118959780eb1ecc8,14,31),(0x19b7ecd1434c4802a,14,49),(0x21f3fc0c6821f8d20,14,50),(0xf075057b4d91c1a,14,51),(0xbcb706712d814ff2,15,46),(0x9e943e586f42ee22,15,49),(0x2f9bfd1514392b00e,15,51),(0x59aee9089fd8b802,16,43),(0x77379b9571d9b498,16,49),(0x2b26d93723ea12b5e,16,50),(0x12b871b33f72522f0,17,36),(0x4b0c2ecfca2a45408,18,50),(0x349d790c400a31d2,19,43),(0x6a8711728ee3a62,20,38),(0x3e5fc68212663954,20,39),(0x950c53d971c35c90,20,44),(0x22fd7807e7c7c831c,20,49),(0x1c6d07ff8292e1316,20,50),(0x16c2524c697f48426,21,46),(0x3ccd0a2d78486f66,21,49),(0x54a45a9abae4d182,22,47),(0xc5df9572222b94de,22,51),(0x1c4c7cc3be8ccd80e,22,52),(0x421b95b88714b792,23,46),(0xdb0dcb7317dffec8,23,53),(0x31f0b9664cb80d13c,24,35),(0x51ad8ddbdaeeb036,24,39),(0x30d121298a9fda090,24,53),(0x1d44ff74320e60dcc,25,25),(0x94b1bb1acf7f53b4,25,29),(0x274e5820a56f7b068,25,43),(0x2897e9ab1c611746c,25,46),(0x2ed0620c68d1f1a20,25,48),(0x590ddfe71a018e,26,39),(0x1149e00a0e1850b66,26,43),(0x24fade3db5fdf9d78,26,46),(0x1b65d4764ee811d66,26,48),(0x3ae06b37845ed7492,26,51),(0x1a8760a7d0f88ef8,29,38),(0x961f2a7a407a2bec,29,48),(0x245a649cf33667742,29,49),(0x782d23c375c84784,29,50),(0x950c53d971c35c90,29,53),(0x5b9ce044e79a74,30,48),(0xc219f97689d47e54,31,44),(0x249ec0e7f9b1985f0,31,50),(0xbecb6dad563e6970,32,36),(0x14fce1150882b37e4,32,43),(0x30531f52036804b72,32,46),(0x76669a346c53c3d0,32,48),(0x73fd2cc55877a2ac,32,49),(0x3da1e71d0e171190,32,51),(0x692a51d4a20f98d8,33,47),(0x158a5e4b41161aaea,33,49),(0xc1c6c9c88213d88,36,38),(0x577d799495ac9801,38,51),(0x3b3fdce9a1140748,39,50),(0x2b2e58928afd290a,40,50),(0x5faddb263727af42,40,53),(0x13d267504163f531,41,50),(0x58c11ac0f43d2e1b8,43,43),(0x4e7c4b3a9682108f1,43,48),(0x25706fa115f3c599a,44,44),(0x25dadc4b74d56fbea,45,46),(0x124c570da39be2fcf,45,51)]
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
theorem conclusion : AffineWireTree.Solves t8391 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8391

namespace W113Vega13.C00.N8392
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8392
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8392.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x354bd16c06cf2b004,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020135012f012c06]⟩,⟨2,0x15809d3c0b1cad4f8,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1350132012d022408012c02]⟩,⟨2,0xca9d467840e33d7c,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d0203040131020a04]⟩,⟨2,0xef0b29c05772144c,0x110101012001,[.raw 2 0x35dddfd 6 0x13402013502]⟩,⟨2,0xca8be1d4ec5eeaa8,0x110101210001,[.raw 2 0x35dddfd 19 0x52f0a2e052d0220021f021d04190a0f013502]⟩,⟨2,0x1213eb49b10b8dd58,0x110101011002,[.raw 2 0x35ddd7f 12 0x1340201350131012d020a08]⟩,⟨2,0xfa0fc288319dc700,0x110101201110,[.raw 2 0x35ddf57 10 0x12e0206020106012d02]⟩,⟨2,0xa0ca0cd209f99f4,0x110121001110,[.raw 2 0x35ddf57 12 0x1350132012c022408012d02]⟩,⟨2,0x15a7565571031e14,0x110101021110,[.raw 2 0x35ddf57 8 0x132020104012d02]⟩,⟨2,0x91d2fcaa7e030d10,0x111021000011,[.raw 2 0x357dff5 12 0x12c0201350132012d022408]⟩,⟨2,0x20d8abaf187f31b0,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x46ba33a802db0464,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x12d0201350132012c022408]⟩,⟨2,0x150a87d5f7769df54,0x110101001112,[.raw 2 0x35ddf57 10 0x131020a020306012d02]⟩,⟨2,0x684d7503aacb6014,0x1200100111100,[.raw 2 0x1fdf55f 10 0x135012f012b06012c02]⟩,⟨2,0x1ad58afe7bc4968c0,0x1001010101210,[.raw 2 0x1f77777 12 0x1350201320131012d020a08]⟩,⟨2,0xc77797d5a1e17b68,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8392.length) := [(0x2ccae0860fa406d8,10,40),(0x61fcb8e828d522738,12,13),(0x2deb209c85156ff98,13,47),(0x2ba9b914a1979ba60,13,49),(0x4f64fe5cfe45c1dc4,13,51),(0xbf4b255a208b7b80,14,14),(0x1b22c2645aa34f58,14,39),(0x270b757e7a3ea9900,14,44),(0xfafc78d99e898a94,15,46),(0x22b9a02e559d54ba8,15,47),(0x25385aae5f97ead78,15,48),(0x53ee89037f6907370,15,51),(0xbedba45ddb18f768,16,49),(0x58d67267f7ff21808,16,50),(0x490705ae41a00d760,16,53),(0x1bf9f7767aec2908c,18,50),(0x27cb2d7be18d94ba0,19,50),(0x33afbd72484f0028,20,24),(0x133c1bcdab1e52f4,20,38),(0xd3b56a1e50ca024,20,39),(0xdff6629e4e342238,20,49),(0xfa84ce15ec085188,21,36),(0x3404d1020cb46097e,21,46),(0x3797735a7f492b1c8,21,49),(0x2b7f28f21a0cde422,22,46),(0x16e027f74ab372cf4,22,53),(0x30f1ccd8541fb7bb6,23,46),(0x447814751d1d35040,24,36),(0x23d5580022d715f0,24,39),(0xb16e41a13432b0ea,24,46),(0x1212e503c4d06b68c,24,48),(0x5bd758e46897a3f28,24,51),(0x118e49187a74880f0,25,25),(0x25a3e79244de652a0,25,29),(0x10daa2a2a5e4ed188,25,32),(0x215d2cdbdb04d36a6,25,45),(0x475a002c52ca1fac8,25,48),(0x1b748fbb4154d2260,26,43),(0x18b461e7bbb1ddab2,26,46),(0x1dcdac36917af27cc,26,47),(0x33c9a923e25c95138,27,36),(0x49fa13c54304db8,29,38),(0x59ecc448b984c600,29,39),(0x23916aad7f595409c,29,43),(0x25385aae5f97ead78,29,48),(0x14e3ccf9935803e44,29,49),(0x4d75a19539925ff1c,29,50),(0x1e3062a97e6e00b80,29,53),(0x761af8cff6a36d44,30,46),(0x6c9b4dc9cff16eec,30,49),(0x10292536c9be2f194,31,44),(0x754599a654f24e88,31,47),(0x21ef9d6e6acf387f0,31,50),(0x2dd52a5b173dc07ec,31,52),(0xcf5f2c077aa0a19f0,32,36),(0x38f8cfe4f80c6bffe,32,45),(0x477f0800acde7d5c8,32,46),(0x3121a8a81c5d52a04,32,48),(0x2f270e2e42df4560,33,43),(0x6ef8f6e6fd6d8919c,33,47),(0xeb192cc140cf341e,33,50),(0x80e2124ee3aec930,36,38),(0x6fac9a2b2181dc80,36,42),(0x5408baabff2b508f,38,46),(0x2d7a4fb8a79ebcc,39,44),(0x1133afcc857dc9347,39,50),(0x71fe245cb8092e9c,40,45),(0x6ab872f90844f6b4,40,50),(0x74896f646df235c,40,52),(0x1e00c5222a629a0a,41,49),(0xadf91fcafa6f11200,43,43),(0x10f84427887db954e,43,47),(0x3b688663e2594995c,44,44),(0x8076d81caf01bd136,45,48),(0x351bfd08c1add70c6,50,51),(0x9f2e754cd617e5b0a,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t8392 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8392

namespace W113Vega13.C00.N8393
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8393
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8393.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x5a3964d4e09da6eee16,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xf13d4319625be63d89e,0x1000120111100,[.raw 2 0x1fdf55f 14 0x1340132012d022402030a012c02]⟩,⟨2,0x1587a40622a407f7dde2,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x3a1235d7c75c0a29b8a,0x110101001112,[.raw 2 0x35ddf57 10 0x131020a020306012d02]⟩,⟨2,0x7ce11a9e29ba7a0c948,0x110101000112,[.raw 2 0x35ddfd7 10 0x131020a04012d020304]⟩,⟨2,0x28bacba1c3c3eeddc2c,0x110101210001,[.raw 2 0x35dddfd 21 0x52f0a2e052d0220021f021d04190a0f0134020304]⟩,⟨2,0x4dd1069e82381b9fb2,0x2110101010001,[.raw 2 0x35dddfd 8 0x12f020134020304]⟩,⟨2,0xb0f2b9e657b7e4eb5ea,0x2110101011001,[.raw 2 0x35ddd7d 8 0x12f020304013402]⟩,⟨2,0x577715b8069c90f2588,0x110101021110,[.raw 2 0x35ddf57 8 0x132020104012d02]⟩,⟨2,0x635508ed1687c0a4800,0x110121001110,[.raw 2 0x35ddf57 14 0x1340132012c022402030a012d02]⟩,⟨2,0x4d109aa6db9a847992a,0x1001020110001,[.raw 2 0x1f7f5fd 14 0x12d0201340132012c022402030a]⟩,⟨2,0xa698abec589d97abe4a,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x65bd178613300a627e2,0x1001010100210,[.raw 2 0x1f777f7 8 0x134020132020004]⟩,⟨2,0x112a93fc0f12df5d8348,0x1001010101210,[.raw 2 0x1f77777 14 0x13402030401320131012d020a08]⟩,⟨2,0x50487603da4b58c5e5a,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x3b86c68503deb6c6efc,0x111021000011,[.raw 2 0x357dff5 14 0x12c0201340132012d022402030a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8393.length) := [(0x8daac53e84f7729c740,12,13),(0x57a03670e0386086c3c,12,26),(0x23baba695d8f36f5f6c,13,29),(0x37e25d1f7b4c36dd7888,13,47),(0xfb7c45ee5805ff8d81a,13,48),(0x74b803eec5fe4773797e,13,51),(0xa2489c4e0990f947d4c,14,14),(0x6aeabcc072968940a,14,39),(0x1a99f6847b59c089035e,15,46),(0x19f0251900179c94c9f0,15,47),(0xc72df6b00b74c402658,15,51),(0x3442d09e414392b8b7ec,16,50),(0x18914597e6dedd8d7b5e,16,52),(0xed7be9174beb131a090,19,52),(0x53e69eec9d9b21c1708,20,24),(0x15b3bc3f035300f12938,20,49),(0x2a34b70dd469d18eba9c,20,50),(0x1ef4f47a21b711b9fd4a,20,52),(0x30489e4ee90bc36d5da8,21,36),(0x355c9d022b1dc22c092,21,49),(0xc77be3dd24d8e01ad0,22,39),(0x2ebd424e2957de051302,22,46),(0x25d0f227b04b617985f2,22,51),(0x3a6ae86da3cc15317858,23,36),(0x2a0247b1e1af752fdc54,23,46),(0x145794b249724f1d23c,24,24),(0x1e16f9787104b777e6dc,24,36),(0xfb4e1716d633cb7fe2,24,39),(0x70d63402f47a9e5c086,24,46),(0x47f84096bca4e26b68ee,24,51),(0x683e339ee70d70de944,25,29),(0xd6bb38eb65bb32bfa72,25,45),(0xf756fff74886350c6ee,25,48),(0x15c82a98667f95229ab8,26,47),(0xd0a2ce818a2a081c086,26,51),(0x76ae40557b38498ef50,27,36),(0x2bbf1b21cff5e19deddc,28,36),(0x70b3ac46777bbbd1f6,29,38),(0x1521658baae88616d26,29,39),(0x16297d26fc64cd31184,29,43),(0xf973b23ed1e062e2c98,29,48),(0xd37a96c4e2bc51f2fb8,29,52),(0x187cc462ca851a53c124,30,46),(0x6a4816c57c7345b4096,30,49),(0x283542b978b910d1dbc,31,31),(0x201eddca55eb00788fb6,31,44),(0x220446a52008310e41b8,31,47),(0x484783fb4f611054d6,31,49),(0xc1139ec422cc1ebc7b0,32,36),(0x252cf566f8f86311abea,32,45),(0x1190d6cc69cf5877e9c2,32,47),(0x26f4d35d1b28d2bac8c4,32,48),(0x20da5f71e3cd6b0075f6,33,43),(0x3e3d0c85503768a46440,33,47),(0x338cffc53aac88b5f73a,33,50),(0x18d67cb4b0f6fe82eb2,36,42),(0x170aa0f98f7dadcab0e,38,46),(0x133020066b43e4009b8,38,48),(0x5243134a019a0ff3325,38,51),(0x1e4d363e21adb19a62c,39,44),(0x217f8df7f6430da0646,39,49),(0xb0a141249839d5419b0,39,50),(0x3841b89a739d0a0ab1c,40,45),(0x1727a7b611f62cdcb9c,40,46),(0xe3b8bcf979d820893d,40,48),(0x532a9943131799bec9e,40,50),(0x2d8008dc67481c3df3c,41,48),(0x6f04e9ea13e3d6e644f,41,50),(0xb5077fea60f56858f3,42,46),(0x3e97cf25df0c28b1c879,43,43),(0x18f1bc17322ea93b02e4,43,47),(0x4598f8f8c0d3e2bb3bb2,44,44),(0xa136a1feb38096c5871,44,48),(0x7a1c5be627633ae0d56,44,49),(0x34905dd3026bb4f11473,45,48),(0x397fcc0613a4c757c87,52,52)]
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
theorem conclusion : AffineWireTree.Solves t8393 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8393

namespace W113Vega13.C00.N8395
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8395
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8395.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1da32,0x1000120111100,[.raw 2 0x1fdf55f 8 0x133022404012c02]⟩,⟨2,67327,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,32166,0x110101001112,[.raw 2 0x35ddf57 10 0x131020a020306012d02]⟩,⟨2,0x3896a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1c796,0x1001010111200,[.raw 2 0x1f7757f 8 0x133020131020a04]⟩,⟨2,0x29b22,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d020131020a020306]⟩,⟨2,26599,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,64069,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d0203040131020a04]⟩,⟨2,25261,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013202]⟩,⟨2,65178,0x111021000011,[.raw 2 0x357dff5 8 0x12c020133022404]⟩,⟨2,78804,0x110101000211,[.raw 2 0x35ddff5 8 0x131020a04013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8395.length) := [(10509,0,0),(22588,0,1),(21678,0,2),(22657,0,3),(23090,0,4),(23432,0,5),(23029,0,6),(22843,0,7),(23488,0,8),(23669,0,9),(22383,0,10),(21827,0,11),(21652,0,12),(63820,0,46),(11360,1,1),(22762,1,2),(0x1e6b70,1,3),(22468,1,4),(22648,1,5),(22639,1,6),(22643,1,7),(22623,1,8),(22670,1,9),(22719,1,10),(22683,1,11),(0xb6214,1,12),(0x6ef98,1,24),(0x2a969,1,47),(11128,2,2),(22656,2,3),(22484,2,4),(22864,2,5),(23201,2,6),(22699,2,7),(23143,2,8),(23398,2,9),(22547,2,10),(22249,2,11),(22045,2,12),(11330,3,3),(22594,3,4),(22621,3,5),(22650,3,6),(22652,3,7),(22695,3,8),(22620,3,9),(0x57446,3,10),(22664,3,11),(22597,3,12),(0xccfd1,3,13),(42941,3,30),(0x56d67,3,32),(0x82c13,3,33),(0x56e7e,3,35),(9707,3,39),(0x95dde,3,44),(0x21692f,3,51),(11860,4,4),(22934,4,5),(21941,4,6),(22433,4,7),(22307,4,8),(21982,4,9),(22543,4,10),(22769,4,11),(22834,4,12),(0x6f17e8,4,48),(11245,5,5),(22183,5,6),(22529,5,7),(22247,5,8),(22008,5,9),(22713,5,10),(22953,5,11),(22972,5,12),(11430,6,6),(22620,6,7),(22380,6,8),(22557,6,9),(22842,6,10),(23032,6,11),(23121,6,12),(11380,7,7),(22644,7,8),(22581,7,9),(22646,7,10),(22658,7,11),(22676,7,12),(11138,8,8),(22114,8,9),(22796,8,10),(23044,8,11),(23170,8,12),(11067,9,9),(22807,9,10),(23151,9,11),(23389,9,12),(11306,10,10),(22546,10,11),(22469,10,12),(11157,11,11),(22129,11,12),(10934,12,12),(0x313b7,12,13),(0x1ed08,12,14),(0xa0e11,12,33),(0x140444,12,51),(10685,13,49),(34684,14,16),(35480,14,49),(65152,15,46),(3051,16,49),(1272,17,46),(0x366bb,20,36),(2270,20,38),(1529,20,43),(0x26429,20,45),(27370,20,49),(0x383ee,20,51),(0x986b3,22,36),(8582,22,39),(0x40106,24,35),(0x35630,24,36),(19223,24,43),(0xccdb0,24,46),(0x3792c,24,50),(39124,24,51),(0x6d440,25,46),(0x5ab8f,25,50),(0x6f755,26,46),(0x20006,29,35),(19628,29,49),(62275,29,50),(0x1d974,29,51),(272,31,39),(91319,31,46),(14719,31,49),(0xa9145,32,46),(51988,32,48),(0x3a6c2,32,50),(25697,33,46),(46724,33,48),(0x640d8,33,50),(0x1f8c9,35,47),(0x69941,35,48),(0x98329,36,44),(0x1e2ce5,36,46),(0x297241,36,48),(0xfaa7e,36,49),(4643,43,46),(0x42fe3,43,48),(43323,43,50),(0x32741,44,49),(0x8b4fe,45,48),(0x71dc2,45,50),(0x1ad20,46,49),(86923,46,51),(0x49fdd,48,48),(0x96e8a,48,51),(0x267dc8,50,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(21088,![1,-4,1,0,-4,-2,2,3,2,2,0,-1,-1]),(22485,![2,4,0,0,-2,1,2,-2,3,-2,-2,-3,-2]),(210,![19,-19,-40,8,27,19,-39,38,26,-18,-12,-27,-31]),(93547,![3,1,1,3,0,-4,0,1,1,-4,3,2,0]),(0x4385c,![0,0,1,0,-4,-2,2,1,1,2,0,0,0]),(1370,![3,-1,-11,0,40,17,-21,-8,-7,-17,-3,0,-2]),(25341,![1,2,2,0,-1,1,0,1,3,-4,-3,-4,0]),(342,![40,-1,25,0,-10,-17,-14,-4,-22,-27,7,21,29])]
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
theorem conclusion : AffineWireTree.Solves t8395 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8395

namespace W113Vega13.C00.N8399
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8399
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8399.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x3d9e1,0x1001010110002,[.raw 2 0x1f775ff 23 0x12d02053305310530052e0421021f0216020e0a031413]⟩,⟨2,0x5c391,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x26c7d,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,87465,0x110201000111,[.raw 2 0x35fdfd5 10 0x1330202040136020704]⟩,⟨2,94030,0x110101011102,[.raw 2 0x35ddd5f 10 0x1340203020206013202]⟩,⟨2,82705,0x1001010210011,[.raw 2 0x1f77df5 10 0x12d020104012e020604]⟩,⟨2,26145,0x1001210111000,[.raw 2 0x1f7757f 10 0x1360207040133020204]⟩,⟨2,81080,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,46525,0x1002100111100,[.raw 2 0x1fdf55f 8 0x136020204012c02]⟩,⟨2,49350,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,47750,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1bbca,0x112011000011,[.raw 2 0x35f5ff5 8 0x12c020136020204]⟩,⟨2,9545,0x110101201100,[.raw 2 0x35ddf5f 10 0x12e020604012d020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8399.length) := [(0xcb458,1,14),(0x33dc5e,3,12),(0x28fe24,3,13),(46950,3,14),(0x4a18c,3,15),(0x19cc1a,3,24),(46950,3,26),(0x1e5348,3,33),(0x5652a2,4,35),(0x52fa3,4,43),(0xea218,4,46),(0x28f654,4,50),(0x428740,4,51),(0x11027e,4,52),(0xa4a7db,4,54),(0x20d708,6,24),(0x2d6036,7,10),(0x345e4,7,22),(0xc45fe,10,31),(0xa5f46,12,14),(0xe1000,12,24),(0xe1000,12,33),(27370,13,13),(0x52ed6,13,14),(0x19f6e,13,46),(0x1bf2b,13,51),(0x6ac4d,13,52),(0x2c0e2,13,53),(0x1d85d,13,54),(9390,14,14),(8410,14,16),(0x18c90,14,24),(0x3e31e,15,35),(0x8b0ce,24,35),(7611,24,38),(47009,24,39),(0x11eeb9,24,45),(0xce626,24,46),(98700,25,25),(0x3a49e,25,51),(0x7687c,25,53),(0x8aaf2,25,54),(46950,26,35),(0xbc480,26,36),(0x2d0b4,32,32),(0xd11cd,32,51),(99900,32,53),(0x70800,32,54),(0x622ff,33,49),(0x4b041a,35,35),(0x175796,35,36)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t8399 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8399

namespace W113Vega13.C00.N8401
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8401
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8401.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2ccce,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x27d5b,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x22799,0x110101001112,[.raw 2 0x35ddf57 23 0x53305310530052e0421021f0216020e0a031413012d02]⟩,⟨2,0x24530,0x110201010001,[.raw 2 0x35fddfd 30 0x134023732373114300327081f081d101a2c18161408104603460101b919]⟩,⟨2,42704,0x110101010002,[.raw 2 0x35dddff 25 0x134020f320a310a23021f041a041806160211020e1e032315]⟩,⟨2,99974,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,0x19a52,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,7472,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,87267,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d0203040131020a04]⟩,⟨2,958,0x1001210101110,[.raw 2 0x1f77757 30 0x3732373114300327081f081d101a2c18161408104603460101b919013402]⟩,⟨2,10527,0x1011011200011,[.raw 2 0x1d75ff5 32 0x4b37193419337d321930322f01280427322464230a193215640a01fa1b012b02]⟩,⟨2,9398,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8401.length) := [(16826,0,0),(33456,0,1),(33591,0,2),(33606,0,3),(33865,0,4),(33756,0,5),(33601,0,6),(33587,0,7),(33862,0,8),(33664,0,9),(33522,0,10),(33659,0,11),(33889,0,12),(16273,1,1),(33989,1,2),(33914,1,3),(33989,1,4),(33922,1,5),(33409,1,6),(33655,1,7),(34620,1,8),(33432,1,9),(33342,1,10),(33197,1,11),(34225,1,12),(16820,2,2),(33630,2,3),(33618,2,4),(33640,2,5),(33658,2,6),(33704,2,7),(33499,2,8),(33815,2,9),(33620,2,10),(33785,2,11),(33636,2,12),(0x1d37c,2,51),(16794,3,3),(0x5be70e,3,4),(33656,3,5),(33667,3,6),(33620,3,7),(33607,3,8),(33729,3,9),(0x18ba4b,3,10),(33786,3,11),(0x4a7750,3,12),(0xf9efd,3,24),(0x5c236,3,33),(0x7ab4b,3,47),(0x11098b,3,54),(0x1037c3,3,55),(16571,4,4),(33616,4,5),(34004,4,6),(33922,4,7),(33170,4,8),(33734,4,9),(34138,4,10),(33651,4,11),(33385,4,12),(0x14591d,4,48),(0x1524f1,4,50),(16796,5,5),(33683,5,6),(33676,5,7),(33483,5,8),(33709,5,9),(33733,5,10),(33764,5,11),(33560,5,12),(16805,6,6),(33524,6,7),(33938,6,8),(33654,6,9),(33459,6,10),(33742,6,11),(33806,6,12),(16736,7,7),(33877,7,8),(33643,7,9),(33402,7,10),(33767,7,11),(33787,7,12),(16426,8,8),(33905,8,9),(34117,8,10),(33927,8,11),(33201,8,12),(16776,9,9),(33625,9,10),(33533,9,11),(33744,9,12),(16626,10,10),(33749,10,11),(33942,10,12),(5398,10,39),(0xb8666,10,49),(16723,11,11),(33749,11,12),(16691,12,12),(0x1ab63,12,13),(41312,12,17),(0x2db3f,12,24),(42719,12,39),(0x62469,12,43),(0xb6cbc,12,49),(67269,12,53),(95882,13,13),(55145,13,24),(0x2d5b4,13,45),(94522,13,50),(41945,13,55),(74954,14,14),(37362,14,54),(13320,20,38),(3823,20,39),(14313,20,54),(0x58365,22,36),(6163,22,38),(0x3ee27,22,54),(31769,24,25),(0x18062c,24,35),(0xdafb6,24,36),(25812,24,39),(2300,24,40),(0x330ca,24,50),(0x7cbe9,24,51),(34289,25,46),(0x7371d,25,53),(0xaad72,32,43),(0x3ab88,32,46),(0x2aaa1,32,48),(0x28096,32,49),(0x51ba4,32,50),(0x9bf88,32,51),(16619,33,39),(0x1cb39,33,43),(37553,33,46),(39947,33,49),(0x32618,33,51),(0x11ccf4,35,48),(0x13ca51,36,53),(11983,38,55),(14150,39,55),(74824,43,48),(18611,43,53),(0x58fbc,44,55),(0x211c0,45,48),(8710,46,49),(0xbf5b8,46,54),(0x80de6,46,55),(94561,47,48),(0x2965f,47,49),(16194,48,48),(0x23f46,48,52),(0x476e0,48,53),(0x972da,49,53),(44254,51,52),(0x10be94,51,54),(0x9f1bd,52,52),(0xbb2d1,52,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(41519,![2,-4,0,3,1,-4,-3,2,-2,2,1,4,1]),(0x26c8f,![2,0,-1,2,2,4,-2,-2,-3,-4,1,0,1]),(205,![14,-37,20,20,-38,6,19,29,4,-17,36,-40,-6]),(32197,![0,3,4,1,-3,-2,-1,0,1,-3,0,2,4]),(1333,![13,40,-9,-2,-21,-8,12,9,-38,9,21,9,-22])]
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
theorem conclusion : AffineWireTree.Solves t8401 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8401

namespace W113Vega13.C00.N8402
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8402
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8402.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2094bfd8c8b16,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,0x721b58900b42,0x110101011002,[.raw 2 0x35ddd7f 25 0x1340203040537053605350a320531021a0418021602151413]⟩,⟨2,0x22f1d06d6e3be,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x879a67da2a30,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0xe4849274b2be,0x1001010110002,[.raw 2 0x1f775ff 23 0x12d02053305310530052e0421021f0216020e0a031413]⟩,⟨2,0x6ec9f9fd9ea4,0x211001010011,[.raw 2 0x3d7ddf5 10 0x1350201370207020306]⟩,⟨2,0x1de7554188c2,0x110101010102,[.raw 2 0x35ddddf 10 0x1340202040132020304]⟩,⟨2,0x49abb8a4fc74,0x110101011102,[.raw 2 0x35ddd5f 10 0x1340203020206013202]⟩,⟨2,0x3ea2d02c5068,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013202]⟩,⟨2,0xc8d0dadc96ea,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x7b6aac2373e,0x100101211100,[.raw 2 0x37ddd5f 12 0x1360130012b060132020a04]⟩,⟨2,0x13982fbfc64d6,0x110101001112,[.raw 2 0x35ddf57 23 0x53305310530052e0421021f0216020e0a031413012d02]⟩,⟨2,0x18cde878d9d4,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x7d85b82ebba0,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8402.length) := [(0x2fabd2569e08,1,53),(0xb0de5d0d948f0,3,10),(0x11b5626a8ca3dc,3,12),(0x10e3171a56fe08,3,13),(0xd5ec7f6c51320,3,15),(0x19376e91b9118,3,22),(0x710f396bf9658,3,24),(0x30ccc741fde20,3,32),(0x1227f958e35e50,3,33),(0x38eb4bd56bc0c,3,47),(0x1e692b067ca958,4,48),(0x67c2a5a044c76,4,50),(0x237a6d30b70576,4,55),(0x3a307debbad0,7,48),(0x48ba27cb3e440,10,24),(0x2eefe1dee59c8,10,48),(0x38eb4bd56bc0c,10,52),(0x10827dae6680,12,16),(0x28f09a77250,12,20),(0x1540eebd491cc,12,22),(0xc71175fc4b0,12,46),(0xcfb34b67e6fc4,12,55),(0x235ea5a71b98,13,13),(0xe927475f8f18,13,14),(0x4ea810c6ef9c,13,22),(0xfb22cfc06f46,13,44),(0x2182ede519074,13,45),(0x3513be7be421e,13,52),(0x3f322574af4b4,13,53),(0xecbeb68d4d7c,14,16),(0x971d04e04a6c,14,20),(0x103fddfe3256,14,39),(0x26946d15cff66,14,54),(0x1947391a7d24,21,54),(0x3dcfe0ce0870c,22,36),(0x749203c15fc,22,39),(0x20786f23d7cb4,22,54),(0x103ddd0f2d3bbc,24,35),(0x186c8b6c42a4,24,38),(0x608293a4f0b8,24,39),(0x3adf4d9b9922,24,40),(0x21199c6de526a,24,46),(0x198d45a5bdccc,24,47),(0x4dc2b798194a,24,48),(0x20a94b8e2c472,24,52),(0x8bcb8331fddc,25,25),(0x27aac9fa3be34,25,35),(0x8104c3da05d6,25,44),(0x1f8e6fc15143a,25,48),(0x1c5be46c58cb4,25,51),(0xb62425de259c,25,52),(0x228f0711aa3ba,25,53),(0xe44c5f61c20,26,55),(0x15ae5627bce26,29,48),(0xb62425de259c,30,48),(0x2510042562f94,32,35),(0x112b57418ffc8,32,43),(0x39fbfe58a3ab6,32,46),(0xca0ee46bc28c,32,48),(0xd3c0a1c077726,32,51),(0x387c00d8d759a,33,51),(0xf24c1dc7cb10,33,55),(0xbcc8afbeb9444,35,35),(0x5b34a531ca7e,35,43),(0x132ae4274e9a,39,54),(0x5c425dcf30388,46,54),(0x5ea466821417c,48,53),(0x20c277855d6c1,48,54),(0x265a7290d7e32,51,53),(0x59a8b0ac04f1a,51,54),(0xbf2ec828c56,53,53),(0x157ac954ea05d,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1760abb1cf1dc,![0,0,2,0,-2,-4,2,1,3,1,-1,0,1]),(0xba29ed1d84,![2,2,1,0,1,0,1,-2,0,-2,-4,0,0])]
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
theorem conclusion : AffineWireTree.Solves t8402 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8402

namespace W113Vega13.C00.N8403
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8403
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8403.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x2dbaa2ea99,0x110101010002,[.raw 2 0x35dddff 21 0x13402053505320531052c041a041602110a031411]⟩,⟨2,0xe8b888ea36,0x111021000011,[.raw 2 0x357dff5 8 0x12c020135020404]⟩,⟨2,0x1e6246e8302,0x200100111100,[.raw 2 0x3fdf55f 23 0x12b020535053305320530052e052c040e060d0a031413]⟩,⟨2,0x108b2fb70a,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,0x6ad67f71a0,0x1001010101112,[.raw 2 0x1f77757 21 0x53505320531052c041a041602110a031411013402]⟩,⟨2,0x3630c4a35e,0x110201010011,[.raw 2 0x35fddf5 10 0x1330204040135020904]⟩,⟨2,0xa0d78c62fc,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0x105f579a5d,0x110101010102,[.raw 2 0x35ddddf 10 0x1340202040132020304]⟩,⟨2,0x1e6f91ee60,0x1001010110002,[.raw 2 0x1f775ff 23 0x12d02053305310530052e0421021f0216020e0a031413]⟩,⟨2,0x45480df376,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d0203040133020204]⟩,⟨2,0xbf92c01a0a,0x1001210101100,[.raw 2 0x1f7775f 10 0x1350209040133020404]⟩,⟨2,0x4e25d5c64,0x110101001112,[.raw 2 0x35ddf57 23 0x53305310530052e0421021f0216020e0a031413012d02]⟩,⟨2,0x6cf935afe1,0x110101011002,[.raw 2 0x35ddd7f 10 0x1340203040132020204]⟩,⟨2,0x3a8ae21e17,0x110101011102,[.raw 2 0x35ddd5f 10 0x1340203020206013202]⟩,⟨2,0x5f60e00af0,0x1000120101100,[.raw 2 0x1fdf75f 8 0x13502012c020404]⟩,⟨2,0xd37fd6105c,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13202012a012901280127012614214620141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8403.length) := [(0x9ffbb5ef78,1,26),(0x989619602,2,39),(0xf5e993ae86c,3,13),(0x1d14e181930,3,16),(0x60343a43d4,3,22),(0x1ef0ed3837c,3,26),(0x183895ea840,3,31),(0x4b32334d598,3,33),(0x3b8183aba,3,39),(0x423f79a1fe,3,40),(0x22ba5ea3170,4,43),(0xb19010904,6,14),(0x2d707646208,9,25),(0x183895ea840,12,26),(0x183895ea840,12,33),(0x25b017978,13,13),(0x60343a43d4,13,43),(0x15ef1b22892,13,47),(0x2497ac7fae,13,48),(0x11fbc40fb50,13,53),(0x13432e30d48,14,14),(0x133da540c4,14,21),(0x113cc8347e,14,39),(0x172785c0cb0,14,44),(0xb0b3acb890,14,48),(0xe5ab107ca0,14,51),(0x100b72257fa,14,53),(0x1fff246318,16,33),(0xebca06a70,22,33),(0x48b9aac930e,22,53),(0x29e387f430,24,24),(0x170732524a,24,39),(0x13d415152e,24,40),(0x301a1d21ea,24,43),(0x1abf87551f2,24,44),(0xb80d712c92,24,46),(0x26dbd24a612,24,48),(0x7785674902,24,50),(0x3b8e52ec11e,24,53),(0x1400930f404,25,29),(0x1b5afb37980,25,35),(0x6fef2415d28,26,35),(0x301a1d21ea,26,43),(0x14b280a1b0c,26,53),(0xf87a75493c,32,32),(0xb811d1ec0,32,39),(0x84dffe1a4,32,40),(0x301a1d21ea,32,43),(0x2188503ac4c,32,44),(0x2da49b3006c,32,46),(0x2da49b3006c,32,48),(0x2459881e676,32,50),(0x42571bd1b78,32,53),(0x14a838912b8,33,46),(0x54f1ae2c02,33,49),(0x2d8a3b37760,33,51),(0xfb2a2f2350,33,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t8403 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8403

namespace W113Vega13.C00.N8408
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8408
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8408.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x29f9c86450,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020132020a020606]⟩,⟨2,0x3741d411646,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020134012f012c06]⟩,⟨2,0x1026e2b1530,0x1200100111100,[.raw 2 0x1fdf55f 10 0x134012f012b06012c02]⟩,⟨2,0x154f741dde8,0x110101001112,[.raw 2 0x35ddf57 25 0x5350534053305310530052e0421021f0216020e1415012d02]⟩,⟨2,0x96d08106de,0x110101000112,[.raw 2 0x35ddfd7 27 0x5380a3714331431052e0421021b02160215281301350134012d06]⟩,⟨2,0x88837b03fc,0x110101210001,[.raw 2 0x35dddfd 21 0x5a335a2d012a012901280a212e200a1a7311013402]⟩,⟨2,0xc4740f1962,0x110101010021,[.raw 2 0x35dddfd 8 0x133020404013402]⟩,⟨2,0xb0274f863e,0x110101012001,[.raw 2 0x35dddfd 6 0x13502013402]⟩,⟨2,0x1d6f16e2a66,0x1001010110002,[.raw 2 0x1f775ff 25 0x12d0205350534053305310530052e0421021f0216020e1415]⟩,⟨2,0x1f15250ccc,0x1001010100112,[.raw 2 0x1f777d7 21 0x1e371e341e323c311e2d012a0a1a0c167311013502]⟩,⟨2,0x8ff394f70e,0x1001210100110,[.raw 2 0x1f777d7 29 0x37373c345f3319323231052b0127081d0a192c180810020d6919013502]⟩,⟨2,0xc351ab76fa,0x1001010101120,[.raw 2 0x1f7775f 8 0x134020133020404]⟩,⟨2,0x310b5f5ece,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,0xad6678b680,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0xcf0bad1bca,0x1211011000011,[.raw 2 0x1d75ff5 10 0x134012f012c06012b02]⟩,⟨2,0x7915ae9a6e,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x23cbf8084c,0x110101201110,[.raw 2 0x35ddf57 21 0x3734373301270a2120200a1e0a160a136911012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8408.length) := [(0xa14bc4f6700,3,56),(0x341933aebb6,4,45),(0x1939d0f18358,4,48),(0x1b609edba3c,7,22),(0x1c510b55c8a,12,56),(0x136340db734,13,13),(0x804563223c,13,29),(0xdfa91a91b6,13,48),(0x1286ff5ba7a,13,49),(0x6918cdd0562,13,51),(0xd97e3aa4e6,13,56),(0xbba0546d78,14,24),(0x1e4c6777728,14,31),(0x3064cbf587e,14,52),(0x7618a872416,14,56),(0xe2ff9cfe86,15,53),(0x1ee21cefa52,16,52),(0x1a97ddc5ed8,16,56),(0xc9dbfa2134,20,49),(0xa843f7d94c,22,31),(0x18b671ecce4,22,56),(0x224419451e4,24,32),(0x8b7e37e89a,24,38),(0x6a7d4bf3b4,24,39),(0x504521afe0e,24,44),(0x3a93afb29ee,24,46),(0x340e14d718,24,49),(0x1155994c11d4,24,51),(0x4c3d98087ba,25,43),(0x210830cb274,25,45),(0x51b487abef4,25,48),(0x3e17fd011c8,26,43),(0x29b99984298,29,44),(0x580084b63a,29,49),(0x4451774a170,29,56),(0x18b8b7f0e96,31,46),(0x10b2231fbcc,31,53),(0x224419451e4,32,32),(0xa9a54b4b24,32,36),(0x3f978933ad0,32,45),(0x583749106b6,32,46),(0x1a230f575b6,32,48),(0x11644fcd05ea,32,51),(0x29abc9fa048,33,36),(0x1964a17cd8,33,38),(0x2400d1518a,33,39),(0x49511a1dba,33,49),(0x2745084f37a,35,43),(0xd13d81df864,35,55),(0x9f302c65fd0,36,55),(0x299c9dd4a9,39,55),(0x7b71cd40253,43,43),(0x9058dda20a5,43,45),(0x9b70f61c1d,43,48),(0x6932bdf0e39,43,52),(0x9b2047bf7b3,43,56),(0xbbbd8bfda93,44,44),(0xe1e7102f920,44,51),(0x56e46be6018,45,45),(0x52de0a917c2,45,53),(0x48a077383eb,45,54),(0x34730406cd3,46,52),(0x163db463887,46,54),(0x22be1d780ed,46,56),(0x29416e76f1f,48,55),(0x18caa82d6834,49,51),(0x3b1c499c969,49,55),(0xe62b49ae938,50,55),(0x75ab6298b38,50,56),(0x40b95f02b3a,51,55),(0xd7ac6fb290,52,52),(0x7c408e99b83,53,53),(0x6c39023e29a,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t8408 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8408

namespace W113Vega13.C00.N8409
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8409
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8409.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x34903fb21424c,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020134012f012c06]⟩,⟨2,0x5ef7d24db34e,0x110101010021,[.raw 2 0x35dddfd 8 0x133020404013402]⟩,⟨2,0x56b58ad89d6,0x110101010201,[.raw 2 0x35dddfd 10 0x1370135013106013402]⟩,⟨2,0x6dd66fcc8460,0x1001210110100,[.raw 2 0x1f775df 35 0x193801af373233019631192f192b042901270a19018c180a0d02c51701350134013306]⟩,⟨2,0x7f45cab23216,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,0x1b1099242a76,0x110101000112,[.raw 2 0x35ddfd7 25 0x5370f330a31052e042102180215020e191101350134012d06]⟩,⟨2,0xf2cdf0783fc0,0x110101001112,[.raw 2 0x35ddf57 25 0x5350534053305310530052e0421021f0216020e1415012d02]⟩,⟨2,0x11225c10b4c4e,0x1001010110002,[.raw 2 0x1f775ff 25 0x12d0205350534053305310530052e0421021f0216020e1415]⟩,⟨2,0x271f6d368b28,0x1001010111002,[.raw 2 0x1f7757f 25 0x1350134012d0605370f330a31052e042102180215020e1911]⟩,⟨2,0xbc9c087bf490,0x1211011000011,[.raw 2 0x1d75ff5 10 0x134012f012c06012b02]⟩,⟨2,0xc22ba40eb53c,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0x2e82d4b3a50,0x1001010101120,[.raw 2 0x1f7775f 8 0x134020133020404]⟩,⟨2,0x37ad1864de84,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x315d15c85ec2,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13202012a012901280127012614214620141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8409.length) := [(0x31fd6d30af4c0,3,33),(0xbbd8a79a50a24,4,48),(0x246d424673608,12,33),(0xb7d6956c2f450,12,43),(0xed628ffc318,13,13),(0x84b0ce0423b8,13,14),(0xb66174d5ad84,13,22),(0xc7b5d4fb700c,13,29),(0x72339b3c7940,13,47),(0x217d5cda7a41a,13,48),(0x26bf6f076dc66,13,51),(0x357cad55de94a,13,53),(0x91cd4ec78208,14,31),(0x16bbb5bc5b358,14,36),(0x427bcff64735e,14,52),(0x42a5d3665fa6,14,53),(0x1b18bb63b12e,15,52),(0x631b381c037a,15,54),(0xc6ce1a6eb59a,16,55),(0x8071a990506a,20,49),(0x9788dc26c8a8,22,31),(0xd5a9eb1e404,22,49),(0xa97a4825a750,23,24),(0xaf9427b6f6334,24,35),(0x21abdc161a7b0,24,36),(0x314a9f54f710,24,39),(0x1c7e0a2fe160,24,40),(0x599365388c0e8,24,46),(0x379bb86f9d152,24,48),(0x158095fe11510,24,50),(0x532b37287e0a8,24,51),(0x2a176579998c,24,53),(0x1d8942c06190a,24,56),(0xfd422655e488,25,29),(0x10ff13fde326c,25,46),(0x1bd068dd4a498,25,48),(0xb537416f9888,25,51),(0x59f580f31a9a,26,43),(0x1adf014817622,26,47),(0x2356bbd73ec08,26,52),(0x112e0edbb1f7a,31,46),(0x1a530b00799a,31,48),(0x107020b4f3818,31,51),(0x1a36825719efe,31,52),(0x1be80e0d5502c,31,53),(0x1341470b4fe88,32,36),(0x233a12c460e1c,32,43),(0x48041e5e2ad50,32,46),(0x4339ad75f15d2,32,48),(0xab40cbef8f14,32,50),(0x439f483ddbf2a,32,51),(0x1b6a2ce72cb2,32,55),(0x3b187c83d2886,32,56),(0xbb51ce0907b4,33,36),(0x1e498f1015ae,33,39),(0x4f00b2020e516,33,46),(0x23ac3d694c1dc,33,48),(0xa45ad77646f8,33,49),(0x2465f45b404d2,33,51),(0x21c691d74948e,33,53),(0xe5b20c762a74,35,55),(0x5abdaba0d56ec,36,54),(0xd8c5db1d897,38,52),(0x13d2d3eb8d1c,39,55),(0x177232ee01c3,40,55),(0x69219cf9e094,43,55),(0x43bdd4793af3,47,53),(0x1436c0f4b2f3e,48,55),(0xc461e39aa3a3,49,49),(0x5a2eb42506745,49,51),(0x5556d2ee98a9,49,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x28e2e4cc984ec,![1,1,-2,0,2,4,-1,-2,-2,-2,-1,-1,-2]),(0x1073e6e04c004,![0,0,3,-1,-4,1,1,-1,1,-2,1,-1,-2])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 73
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t8409 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8409

namespace W113Vega13.C00.N8411
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8411
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8411.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x705f89f1a30e8,0x110101010021,[.raw 2 0x35dddfd 8 0x133020404013402]⟩,⟨2,0x1d3df593180ae,0x110101012001,[.raw 2 0x35dddfd 6 0x13502013402]⟩,⟨2,0x11b87af3299e0,0x110101210001,[.raw 2 0x35dddfd 26 0x193701823301cd2d022a032901281e215c200a1601e613013402]⟩,⟨2,0xacc458c4ca2ae,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020134012f012c06]⟩,⟨2,0x34a30a96b1e4a,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,0x37cf3096697a8,0x110101001112,[.raw 2 0x35ddf57 27 0xa370535053105300a2e0821021f021602150214040e2317012d02]⟩,⟨2,0x1318180fea1bc,0x110101011102,[.raw 2 0x35ddd5f 10 0x1360135013106013202]⟩,⟨2,0x195d556915286,0x1001010110002,[.raw 2 0x1f775ff 27 0x12d020a370535053105300a2e0821021f021602150214040e2317]⟩,⟨2,0x25c1ee50ee2c,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013202]⟩,⟨2,0x1d6c03f83ffea,0x1001010101120,[.raw 2 0x1f7775f 8 0x134020133020404]⟩,⟨2,0x33e5769b0b132,0x1211011000011,[.raw 2 0x1d75ff5 10 0x134012f012c06012b02]⟩,⟨2,0x2e82559aed224,0x1001010102110,[.raw 2 0x1f777d7 6 0x13402013502]⟩,⟨2,0x1b8238443cb58,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x3577e3ad2d2c4,0x1201011010011,[.raw 2 0x1f75df5 17 0x537052b02190218020e040d0a0d012e02]⟩,⟨2,0x10c0736d50472,0x1001012100110,[.raw 2 0x1f777d7 10 0x1380134013306013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8411.length) := [(0x4e4500ba99af36,4,45),(0x42bdf52fd5dc82,4,48),(0x9be2a2a6170bc,12,26),(0x49e309ef691ce,12,43),(0x23026ad79c90c,13,13),(0x96e6f3be0d98c,13,14),(0x10d9d02758bba0,13,24),(0xa7fd660f316f8,13,29),(0xe5eb0618a970,13,45),(0xfb23afc5d42bc,13,47),(0x1feef925d89f32,13,55),(0x1fb7a2c8506f8,14,14),(0x66b8b8c4fc688,14,31),(0xbd185124b0cac,14,36),(0x1e759402dcb714,14,52),(0x23890e9d895a,15,53),(0xae6b04eecafdc,15,54),(0x25a6249fdea3c,16,54),(0xd7346bfebb8c,21,56),(0x1058d9d94de24,22,32),(0x15a0211f9a812,22,54),(0xcbda101b763d2,22,56),(0x1341d9ac6f1974,24,36),(0xf02b1ebe63fa,24,38),(0x1229c4a7ef91c,24,39),(0x9290d9fa37b20,24,48),(0x1f7afd2367be2e,24,51),(0x107d28060b9710,24,55),(0x19e9e5e35ecbe,25,43),(0x57163c57f9be,25,45),(0x449f88a72c2c2,25,48),(0x65d31d48f0c1e,26,52),(0x2fea0686a8d94,26,55),(0x255ee3253f8cc,29,32),(0x983af820da8b8,29,36),(0x4c1d7c106d45c,29,48),(0xd073727128aa0,29,51),(0x2138132b88a08,29,55),(0x154c45b6d43d72,29,56),(0x4c054c36a8b0,31,46),(0x53ee0c533e5f2,31,51),(0x9290d9fa37b20,31,53),(0xe41977cb3be0c,31,54),(0xa84c1e9dc9328,32,32),(0x317ff6431e7fe,32,46),(0x77ef5581a6be2,32,48),(0x14dec5de6bb40c,32,49),(0xa10f99947bc26,32,51),(0xac7a343e9d6ae,32,55),(0x3163c2afeca8,33,38),(0x6a01b75daa6,33,39),(0x1135040d7b13ba,33,46),(0xf94fda8335eba,33,47),(0x1968ae9a1158ee,33,55),(0x1c7e258fb9f29a,35,45),(0x30ef5a4016adfe,36,46),(0x4808b25b3922d2,36,49),(0xc1f37f6644a7,38,51),(0x3960d4f322d,40,53),(0xc8d4aae31faa,40,54),(0x9fa9e5f55b2b4,43,43),(0x32891b49a4b396,43,45),(0x29831a1e402ec,43,48),(0x1b1ef1f4f9fa04,43,52),(0xbe49b629112e6,44,48),(0x2d2451876f960c,44,51),(0x3daaacd0a90762,45,53),(0x9f3282d6498ce,45,54),(0x43cdcfed2d40,45,55),(0x2dc1b03d436917,45,56),(0xa8e074d85fcf4,46,54),(0xbe49b629112e6,47,47),(0xe294b60971fc,47,52),(0x554eabb48d21c,48,56),(0x393def7b762dc,49,56),(0x3f99c0fc98760,50,56),(0xd5ba38c45d6e1,54,55)]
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
theorem conclusion : AffineWireTree.Solves t8411 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8411

namespace W113Vega13.C00.N8412
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8412
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8412.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1d77074bbb8,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,0xfa02af185e,0x1001010110002,[.raw 2 0x1f775ff 27 0x12d020a370535053105300a2e0821021f021602150214040e2317]⟩,⟨2,0x31d2c02f930,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020134012f012c06]⟩,⟨2,0x14280dea5bc,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0xe404a97fd4,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x43af8b1e90,0x1201011010011,[.raw 2 0x1f75df5 17 0x537052b02190218020e040d0a0d012e02]⟩,⟨2,0x2710b1d0776,0x110101011102,[.raw 2 0x35ddd5f 10 0x1360135013106013202]⟩,⟨2,0x9dfce80c7a,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013202]⟩,⟨2,0x1eb45d4e90a,0x1211011000011,[.raw 2 0x1d75ff5 10 0x134012f012c06012b02]⟩,⟨2,0xebb4b838a,0x110101001112,[.raw 2 0x35ddf57 27 0xa370535053105300a2e0821021f021602150214040e2317012d02]⟩,⟨2,0x51ce729172,0x1001010100112,[.raw 2 0x1f777d7 10 0x1360132013106013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8412.length) := [(0x2a30a899db5a,4,48),(0x217b94bc09c2,4,55),(0x11b503ec600c,4,56),(0x338cc20cd64,6,14),(0xf755524b13c,6,29),(0xa03cd19c3fc,6,44),(0x4a7bdcaa968,7,48),(0x883c84cf154,10,31),(0x6953cb0c4a8,12,26),(0x2405b2b0190,12,33),(0x79776e0c1a2,12,49),(0x18c52a44af4,13,13),(0x2e1bc1ff4,13,22),(0xd58f204eb8,13,29),(0x9d51842cd8,13,44),(0xbc0f2593bca,13,45),(0x5e9ff0c6a68,13,48),(0x5a0f497181a,13,52),(0x6e08b0f0ba,13,55),(0x7b6cd7bf31e,13,56),(0x9c893a7ac0,14,14),(0x2927307c058,14,31),(0x6594b7ac100,14,36),(0x2e0e4f61252,14,54),(0x92f102fdbc,15,45),(0x2cbae5b7918,15,52),(0xd0e1e6baec,15,53),(0x49e0bd4de26,15,54),(0x4914835e70,20,31),(0x95dfc87c18,21,24),(0x152245320b0,22,24),(0x68098bebe4,24,30),(0xc0d56562b0,24,32),(0xf2dcd0ddb8,24,36),(0x27dc8811d6,24,39),(0x5b4853d208,24,40),(0x3d141edf6d2,24,46),(0x23e658c0ae6,24,48),(0x169cc377fbc,24,55),(0x5cc28ba258,24,56),(0x15d780736c8,25,29),(0x17aa595a33c,25,32),(0x2003d284738,25,48),(0xc96758e66c,25,52),(0xb163e2f80,26,36),(0x8f6a3e4d20,26,52),(0xb3576807f8,29,32),(0x3acc9b5418,31,31),(0xc591363dd0,31,54),(0x2fab948b410,31,56),(0xda7a5925f4,32,32),(0x82a2ae5504,32,45),(0x4e16057612e,32,46),(0x1d19a461f28,32,48),(0x4edce0e8c04,32,51),(0x1c89f7f42d4,32,56),(0x393bcd763a8,33,35),(0x4e85dcbd64,33,38),(0x245c65de428,33,46),(0x225fac26e98,33,47),(0x614f527bbb2,33,55),(0x5b25091288e,33,56),(0x252e61c80dc,35,43),(0x47727b82f5c,36,43),(0x7074938c230,36,53),(0x45dd7a90734,36,55),(0x24d43cc8d9,38,54),(0x53d414784b0,43,43),(0x354e2732f46,43,47),(0xe4601a871e,45,52),(0xb0ebaa6b84,45,55),(0xb8252fec3d,48,49),(0x23d0de88c8e,49,52),(0x621a1620bce,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x391806a1c78,![1,0,-1,0,1,4,-1,-1,-1,-2,-1,-2,-2])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t8412 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8412

namespace W113Vega13.C00.N8414
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8414
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8414.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x64e79f5a014,0x110101010021,[.raw 2 0x35dddfd 8 0x133020404013402]⟩,⟨2,0xc0242d70a28,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020134012f012c06]⟩,⟨2,0x6b138505ab0,0x1211011000011,[.raw 2 0x1d75ff5 10 0x134012f012c06012b02]⟩,⟨2,0x3d7df9f38b8,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,0x3f876dfd208,0x110101001112,[.raw 2 0x35ddf57 19 0x5360530052e0421021f0216020e0f0f012d02]⟩,⟨2,0x172bd8b1420,0x110101011002,[.raw 2 0x35ddd7f 8 0x135020132020204]⟩,⟨2,0xb9fbc383a8,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013202]⟩,⟨2,0x2705f0c94d8,0x1001010101120,[.raw 2 0x1f7775f 8 0x134020133020404]⟩,⟨2,0x2133ad4fea0,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0x9e05fa9544,0x110101012001,[.raw 2 0x35dddfd 6 0x13502013402]⟩,⟨2,0x7318ff7bf8,0x1001010111002,[.raw 2 0x1f7757f 12 0x1350134012d060131020a04]⟩,⟨2,0x16b1e68b638,0x1201011010011,[.raw 2 0x1f75df5 21 0x53605350534052b02190218020e040d0a11012e02]⟩,⟨2,0x160f7557b30,0x110101210001,[.raw 2 0x35dddfd 24 0x19364633782d012a0229012814213a200a16019113013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8414.length) := [(0x162caa570610,3,13),(0x177ec22d3158,3,14),(0xd462dba538,12,26),(0x12944b875888,12,33),(0x74b3f0f3f20,13,13),(0x1fc8196c740,13,20),(0x87edb564520,13,24),(0x35ce348ad30,13,29),(0x38ce87901d0,13,46),(0x3c2b9ee37f0,13,47),(0x5f19d4346f0,13,48),(0x163611cdc53c,13,53),(0x7dc54b890d8,13,54),(0x83e82a60360,14,14),(0x584cfb62b10,14,20),(0x10aac3e2170,14,31),(0x918f121f8,14,39),(0x23f7cfd6bd8,14,44),(0x1b82d2f00f8,14,52),(0x13afdeb8cdc8,14,54),(0x184d00d6780,15,33),(0x23de22751ec,16,52),(0x7d0e573b0,21,32),(0xd28ca93fd50,22,32),(0x159dc460280,22,53),(0x2c1fe1b8ec0,24,29),(0x76973ddbe70,24,32),(0x186ea7ac028,24,39),(0xf2c1b31c00,24,40),(0x4da2b98bf70,24,48),(0x89c86d88b70,24,51),(0x65371628688,24,54),(0x3d205f0d090,25,29),(0x9cdf9ec8a30,25,32),(0x23efb789d8f0,26,35),(0x5fcc077e7ec,26,52),(0x91ea8808944,26,53),(0x8fb84f7ab10,26,54),(0x13762936ed38,27,55),(0xf28a59ce000,29,32),(0x1f00a2c34b20,29,54),(0x21761991c570,31,46),(0x6a316dd29c,31,52),(0x4da2b98bf70,31,53),(0xdcc567de260,32,32),(0x57de9a19ca0,32,45),(0x2420f4995898,32,46),(0x4da2b98bf70,32,48),(0x3aafcf1f6a8,32,51),(0x32d76f9e7ef0,32,54),(0x1a86b7811250,33,36),(0x401405aca8,33,38),(0x53c3e0e8e8,33,40),(0x12a1b5649074,33,52),(0x115df8f0566a,33,53),(0xa142514d488,33,54),(0xe0bde5ef5e,38,53),(0x42f53249c4,38,55),(0xfee1206f3,40,53),(0x177cad499e4,40,55),(0x625a90431c8,43,43),(0x15d1b6050d14,43,45),(0x1cda2fdeeac4,43,47),(0x625a90431c8,43,48),(0xa987071ea54,43,52),(0xc2d37b5424c,45,45),(0x59ab5624cce,45,47),(0x57d3c090344,45,48),(0x128179dc8dc4,51,55),(0x27c2c4407,53,53),(0x625a90431c8,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t8414 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8414

namespace W113Vega13.C00.N8416
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8416
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8416.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x70580a28,0x110101011002,[.raw 2 0x35ddd7f 8 0x135020132020204]⟩,⟨2,0x7099a4ba,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013202]⟩,⟨2,0x8d58a574,0x110101011102,[.raw 2 0x35ddd5f 8 0x135020204013202]⟩,⟨2,0x5151643a,0x110101012001,[.raw 2 0x35dddfd 6 0x13502013402]⟩,⟨2,0xb6b8a3ec,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0x141cb63de,0x110101010021,[.raw 2 0x35dddfd 8 0x133020404013402]⟩,⟨2,0x569fe158c,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020134012f012c06]⟩,⟨2,0x2bcc14864,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,0x1b57e2622,0x110101001112,[.raw 2 0x35ddf57 19 0x537053305300421021f0216020e0f0f012d02]⟩,⟨2,0x1bccb1a98,0x1001010110002,[.raw 2 0x1f775ff 19 0x12d020537053305300421021f0216020e0f0f]⟩,⟨2,0x3427a90fa,0x1211011000011,[.raw 2 0x1d75ff5 10 0x134012f012c06012b02]⟩,⟨2,0x79d64100,0x1001010101120,[.raw 2 0x1f7775f 8 0x134020133020404]⟩,⟨2,0xba9b112,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13202012a012901280127012614214620141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8416.length) := [(0xf47a6e90,2,22),(0x11f72688e8,3,33),(0x449cf5bc8,4,22),(0xd44a9382c,4,47),(0x4e19bc9852,4,48),(0xcd0098c6a,4,53),(0x78b422056,4,55),(0x102e2f254,7,22),(0x4f11e337c,7,53),(0x1f95e6b770,10,31),(0x9e24bdc,10,38),(0x62d6f698,10,54),(0x46976f670,13,13),(0x192c9340,13,22),(0x3039282a8,13,24),(0x10f897794,13,29),(0x24a9f1194,13,47),(0x5bcfa94ae,13,52),(0x88861de84,13,53),(0x4512d71c,14,14),(0x21d84c28,14,21),(0x65359db8,14,31),(0xb3cd0e836,14,51),(0x9ff185746,14,52),(0x583e675c,14,54),(0x12fcdc8fc,15,22),(0x1b69ea324,15,26),(0x2f7121ee4,15,52),(0xfd060a4c,15,53),(0x3643bb8ea,15,55),(0x2157ad138,16,33),(0x543ef70c,22,32),(0x5c42cc80,22,33),(0x2dfe0f790,22,36),(0x27892f70,22,45),(0x6f08cd63c,22,56),(0xb93db120,24,25),(0xab753f950,24,35),(0x4c50fa62,24,38),(0x8cfd1c66,24,39),(0x4e4ce8d4,24,40),(0x224a6bc8,24,47),(0x12b4e9b80,24,48),(0xcb898f9bc,24,51),(0x1933cf188,25,29),(0x11418db38,25,32),(0xd2047626,26,47),(0xfd060a4c,29,36),(0xb1a165bbe,29,51),(0x45301304,29,54),(0x66cac2520,29,56),(0x5092fcfc,31,46),(0x46b644e10,32,32),(0x19e2c0444,32,48),(0xf4f2eda2,32,50),(0xecb55d320,32,51),(0x5c01db4e,32,55),(0x1fa0c1498,33,47),(0x142d83e0,33,53),(0x73286e96a,33,54),(0x9a69ca0fe,33,55),(0x22ae0aafc,35,45),(0x47a6b1bc8,36,46),(0x66a047db8,36,55),(0x362d2d088,44,56),(0x123742ec,45,45),(0x35b89f72a,45,46),(0x2788f19be,45,47),(0x299635812,48,56),(0xd017dd80f,50,56),(0xdb57de6b,52,56),(0x48d93301e,54,56),(0xd15ee206a,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x4f11e337c,![0,1,-2,-1,2,4,-2,-2,-1,-1,-1,-1,-2]),(0x316b7b4c,![1,3,-4,2,2,-2,-4,1,1,1,2,0,1])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 58
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t8416 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8416

namespace W113Vega13.C00.N8417
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8417
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8417.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xf9fb5,0x110101011102,[.raw 2 0x35ddd5f 8 0x135020204013202]⟩,⟨2,0x540ab,0x110101011002,[.raw 2 0x35ddd7f 25 0x135020538053405320531052d052b021a02180415020e1415]⟩,⟨2,0x179c2e,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020134012f012c06]⟩,⟨2,0x540ab,0x110101001112,[.raw 2 0x35ddf57 19 0x537053305300421021f0216020e0f0f012d02]⟩,⟨2,0x10af3b,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,0x2fabc,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0x88527,0x1211011000011,[.raw 2 0x1d75ff5 10 0x134012f012c06012b02]⟩,⟨2,0xaea56,0x1201011010011,[.raw 2 0x1f75df5 17 0x5370536021a0218060d0a060a0d012e02]⟩,⟨2,0x45547,0x1001010100112,[.raw 2 0x1f777d7 25 0x538053405320531052d052b021a02180415020e1415013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8417.length) := [(0x2bf6650,2,36),(0x569f96,3,24),(0xc2a808,4,35),(0x946d12,4,45),(0x1b76366,4,48),(0x134e891,4,55),(0x3a6e7f,4,56),(0x7cdbde,6,29),(0x4d3316,10,31),(0x176416,12,26),(0x26651a,12,45),(0x1a72c8,13,13),(0x1435de,13,24),(0x659aa,13,33),(0x1ebf4a,13,48),(0x25e76b,13,52),(0x56c68d,13,53),(0x25f3b9,13,56),(0x132be4,14,14),(0x112f2e,14,24),(0x62642,14,31),(0x43332,14,33),(0x2fedba,14,52),(0x7346f,15,45),(0x31c4d2,15,52),(0x1a4357,15,53),(0x62642,21,32),(0x199b0,22,31),(0x25ac1a,22,32),(0xa60d6,24,35),(0x246b1,24,38),(0x32ae7,24,39),(0xf5fa5,24,48),(0x5021f7,24,53),(0x169414,24,56),(0xde634,25,29),(0x104d0c,25,52),(0x15f54a,26,52),(0x7b1d3,31,52),(0xf5fa5,31,53),(0x214cce,32,32),(0xcc13c,32,35),(0xf5fa5,32,48),(0x6200de,32,54),(0xb8d08,32,55),(0x1a66b1,32,56),(0x20283,33,38),(0x170d77,33,47),(0x7acf42,33,52),(0x6a5b71,33,53),(0x80b92,33,54),(0x228e31,33,55),(0x4d081e,33,56),(0x2b1c22,35,45),(0x28d80e,36,45),(0x6dca72,36,52),(0x700e86,36,53),(0x36e539,45,45),(0x36e539,45,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t8417 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8417

namespace W113Vega13.C00.N8420
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8420
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8420.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x128dad0dc8,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,0x374ca37c0c,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020134012f012c06]⟩,⟨2,0x104f3cde6c,0x110101010021,[.raw 2 0x35dddfd 8 0x133020404013402]⟩,⟨2,0x2b76ed5624,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0x938aea574,0x1001010110002,[.raw 2 0x1f775ff 23 0x12d02053305310530052e0421021f0216020e0a031413]⟩,⟨2,0x1d97a2a864,0x1001010100120,[.raw 2 0x1f777df 10 0x1350201330204020306]⟩,⟨2,0x48a2dfcb0,0x1001010101120,[.raw 2 0x1f7775f 8 0x134020133020404]⟩,⟨2,0x9970e9818,0x110101001112,[.raw 2 0x35ddf57 23 0x53305310530052e0421021f0216020e0a031413012d02]⟩,⟨2,0x24f8cd8364,0x1211011000011,[.raw 2 0x1d75ff5 10 0x134012f012c06012b02]⟩,⟨2,0xa3cf67ad4,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013202]⟩,⟨2,0xa6c9a2a24,0x110101211001,[.raw 2 0x35ddd7d 21 0x53705331932052e052d01280c210a201e11013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8420.length) := [(0x1077c910800,3,13),(0xfb428b3d80,3,14),(0x7e2ca28190,3,15),(0x15de146e98,3,31),(0xa0bc2523f0,3,33),(0x15335259cf0,10,31),(0x1504f4bc80,13,13),(0x26687bda70,13,24),(0x2b70d1a790,13,29),(0x5269912920,13,47),(0x1487776190,14,14),(0x323f043a0,14,24),(0x256f190340,14,31),(0x2047f6d98,14,39),(0x1b72ca94,14,40),(0x3460f5f390,14,47),(0x9fb63d9fe0,14,51),(0x1b5be72ea0,14,55),(0x1a307af9c8,15,46),(0xbbd88b396,17,45),(0x1e45be5d44,17,53),(0x1b422c6d4,18,45),(0x10d412e2da,19,45),(0x31dfe8660e,21,45),(0x12a09d52a8,21,46),(0x2198e75fa4,21,53),(0x61a2d1a98,22,31),(0x52ebf6de0,22,32),(0x7dd37660,22,46),(0xfcb47c6a8,22,53),(0x131e70c908,22,55),(0x601b8a450,24,29),(0xa2a8b9730,24,38),(0x2562e338c,24,39),(0x712344d9c0,24,46),(0x2934c89490,24,47),(0x1159d6b04dc,24,51),(0x8c7f2c0860,24,55),(0xd286d74c0,26,35),(0x131e70c908,26,43),(0x1a307af9c8,26,47),(0x24482c01fc,28,55),(0xb8dc0390f4,29,51),(0x7a635c9530,29,55),(0x21be7d7690,32,32),(0x969b51aab8,32,35),(0x6a32862f12,32,45),(0x3f07bd1794,32,46),(0x2934c89490,32,48),(0x20134f5bb8,32,49),(0x12d5ec848a8,32,51),(0x2a5bd4f3ac,32,53),(0x5e0263fd70,33,43),(0x687151f034,33,46),(0x3460f5f390,33,47),(0x131990fe44,33,48),(0x349cbe0174,33,49),(0xa77d1c0104,33,51),(0x2628024cb8,33,52),(0x84d3f27bfc,33,55),(0x44476253a,38,55),(0x3227ae2910,45,45),(0x39fc00e6bf,45,46),(0x1354f1f65,45,49),(0x33286158f4,46,54),(0x4969efae40,52,55),(0x4be381f4a0,53,53),(0x15f91d4b06,54,55),(0xa4799ec1e,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 61
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t8420 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8420

namespace W113Vega13.C00.N8421
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8421
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8421.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xaa8dd07d7598d13a3fc,0x1211011000011,[.raw 2 0x1d75ff5 10 0x134012f012c06012b02]⟩,⟨2,0x22ae1659cac66e705e96,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020134012f012c06]⟩,⟨2,0xc82ec0502bc26fc21ea,0x110101010021,[.raw 2 0x35dddfd 8 0x133020404013402]⟩,⟨2,0x2dc297d6b6631aa5ea0,0x110101000112,[.raw 2 0x35ddfd7 23 0x5370a3305310221022002180215020e1411012d020304]⟩,⟨2,0x6a94d18e6a8de328bfa,0x110101001112,[.raw 2 0x35ddf57 23 0x53305310530052e0421021f0216020e0a031413012d02]⟩,⟨2,0x2ced98e24cf6666d58,0x1001210110100,[.raw 2 0x1f775df 29 0x53714350a2f0a2d0a240620021d041b02190e18020d23170133020304]⟩,⟨2,0x7c21e22fcb7bd3a001c,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,0xfacc8f38e1bab1de0d4,0x1001010110002,[.raw 2 0x1f775ff 23 0x12d02053305310530052e0421021f0216020e0a031413]⟩,⟨2,0x22b54dbdd3437bb6588,0x1001010100120,[.raw 2 0x1f777df 10 0x1350201330204020306]⟩,⟨2,0x279c7640b6db6a42604,0x1001010101120,[.raw 2 0x1f7775f 8 0x134020133020404]⟩,⟨2,0x17ebab758568b8f9ba8,0x1001010200110,[.raw 2 0x1f77fd7 19 0x1350205331932052d01280a210c200a031e0f]⟩,⟨2,0x17ebab758568b8f9ba8,0x110101201110,[.raw 2 0x35ddf57 21 0x3734373301270a2120200a1e0a160a136911012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8421.length) := [(0x7b28d82c1d4237252d8c,3,13),(0x16409afdd1e6c20d6b7c,3,14),(0xd447c045c6ab58e283c,3,26),(0xe4b98678f366d19ef24,3,31),(0x1e9a8de72ab87d796038,3,33),(0x45ea02ded5624b0528a2,3,54),(0x5cc292a4e341111b829e,4,46),(0x19b86d4132a00ecd177c6,4,48),(0x31adeaa846ec947a424,10,25),(0x5c4d09e6da4915aa78b4,10,31),(0xc6023453fe1a8f51416,10,43),(0x17a218b18f44d99d0ac2,10,49),(0x76e1ca6f5a4b7d7b934,13,13),(0x703f55b01d430642ac4,13,14),(0x970da76b3ac7f2ed90c,13,29),(0x1ee3065e8a0ec922bbd6,13,45),(0x1571649b56d1a3a6e6b6,13,47),(0x5b7d68fd2e2920a5fa8,14,31),(0xedd48cc93cb7218f13c,14,36),(0x320599584d9bc9acac3e,14,51),(0x3bb97dafc1f9517e728a,14,52),(0x15de26d1826974c43dc,16,24),(0x1c52284150d32b61f68,20,54),(0x8042421fd247689e7b8,22,36),(0x918314c6e3e6662a5aa,22,43),(0xfcd312b3f5e71e4b8b0,22,53),(0x5f8936fb00f98235cb8,22,54),(0x9238a3c4a832c293a654,24,35),(0x4932bdc7fc12e9fa62f8,24,36),(0x2f6c4ac89d47f1f9cc6,24,39),(0x2af8cee6c422a2eb6d6,24,40),(0xd181196f37b010fcd5e,24,46),(0x725cc33c79b368cf792,24,47),(0x119ce03260a1fd06d3e2,24,49),(0x202eb561ec58696e91fa,24,50),(0x17521031f1757e36fc5a,24,51),(0x34f14525f0e072bd360,25,46),(0x354c512734bfc16233ec,29,36),(0x7793cd42ce02020f26,29,45),(0x5b507435bb7e2b9c7d8,29,53),(0xc86d3c2a11aa07f7814,32,32),(0x16eb94d7189435562e6c,32,36),(0xc7eb81bbb745c9ec088,32,43),(0x18e46f0ac0b4dfad6d46,32,45),(0x1e7b2934f75449cfdafa,32,46),(0x38f7e45a4780049918ae,32,50),(0x3cf9bf1f5185048f0166,32,51),(0x12209776ce033149643c,32,53),(0x5df2340492bb662c8f2,33,36),(0x437915b281545d9ee4,33,38),(0x69fb210c481282240b,33,39),(0x13a51c214bdfcb9ddb6,33,40),(0x231cc1b59d7cb6c766d1,33,43),(0x9b3df3060fa057b82de,33,46),(0x1153825d528841d4c7df,33,47),(0x41de23e044961d21ed7,33,48),(0x72c825ed331ae3d234b,33,49),(0xbfc9a3eb92f932b1387,33,51),(0x2c70db23bb6eee01d81c,35,45),(0x30010da8cb1ead723b74,36,55),(0x83d3c3e1bb7071e4b70,43,47),(0x9a14243574d01421f7d,43,48),(0x383aa54395c0d79687ad,45,45),(0x11de7e81730408606aed,45,48),(0x32c0a138c9cf6a4e7174,45,53),(0xb16e2ce15bad4647a13,46,53),(0x45e067530e1b042be018,46,54),(0x11de7e81730408606aed,47,53),(0x11de7e81730408606aed,48,54),(0x33d9ea2c8420c0987d60,51,54),(0x1b1c6b61a660eda98b54,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x796582cb34ed14d3af0,![0,3,-1,-4,1,-4,1,0,1,2,0,2,0]),(0x89077c1b3fd4597cd7c,![1,1,4,1,-2,-2,-1,2,-1,-1,-2,1,2]),(0x19d889fae3a9e43938,![15,1,1,23,-13,-3,-40,15,-2,-15,19,4,15]),(0x2f6f1527bd469e7a80,![1,17,-12,-1,19,40,-18,-21,-17,-26,-17,-4,-21]),(0x181282b0d8e5d3e688,![8,-18,-40,-20,26,-3,11,-6,7,20,-1,3,-6])]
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
theorem conclusion : AffineWireTree.Solves t8421 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8421

namespace W113Vega13.C00.N8423
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8423
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8423.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x8eb1362,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020134012f012c06]⟩,⟨2,0x45ae147,0x1001010110002,[.raw 2 0x1f775ff 23 0x12d02053305310530052e0421021f0216020e0a031413]⟩,⟨2,0x22d7b0a,0x110101001112,[.raw 2 0x35ddf57 23 0x53305310530052e0421021f0216020e0a031413012d02]⟩,⟨2,0x40ea52a,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,0x1e3fdc2,0x110101011021,[.raw 2 0x35ddd7d 23 0xf36053004210420021f04190218040d1e031413013502]⟩,⟨2,0x1ef0519,0x1001010100120,[.raw 2 0x1f777df 23 0x135020f36053004210420021f04190218040d1e031413]⟩,⟨2,0x248a330,0x1211011000011,[.raw 2 0x1d75ff5 10 0x134012f012c06012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8423.length) := [(0xe99efed2,2,36),(0x24b93ec0,3,13),(0x20181468,3,15),(0xf3c4e20,3,24),(0xece6ca2,3,31),(0x2814a118,3,33),(0x9c9265c,3,36),(0x15991456,3,47),(0x944fd5a,4,43),(0x4efc1ca2,4,45),(0x9d19923e,4,48),(0x78a24842,4,54),(0x18508170,6,24),(0x9f121b6,6,31),(0x347b8912,6,44),(0x216481f8,7,54),(0x8c4ee26,7,55),(0x5887b24,12,14),(0x584e144,12,49),(0x462fc60,13,13),(0x116a94e,13,14),(0xbcdd38,13,29),(0x32262a5,13,48),(0x196772d,13,54),(0x3310440,14,14),(0xfed5ee,14,24),(0x5f3958,14,31),(0x1e98d0,14,38),(0x3f29240,14,52),(0x1796a2a,14,53),(0xec1486,15,52),(0xa53b6a,22,31),(0x282f5760,24,35),(0x67818f,24,38),(0x1376d3e,24,39),(0xac0ee8,24,40),(0x63b4c95,24,46),(0xec1486,24,47),(0x40c7c55,24,48),(0x8e3b0a9,24,51),(0x4c804e8,25,32),(0x9081df4,25,35),(0xd40652,25,43),(0x695a564,25,48),(0x698156a,25,54),(0x30dc1b0,26,43),(0x46bae8c,26,52),(0x38de8b8,26,53),(0x32067cf,31,46),(0x525d0d7,31,55),(0x19d4db4,32,32),(0x38ecf972,32,35),(0x72ce424,32,48),(0x5d10c4a,32,49),(0x1702b86a,32,54),(0x704c70,33,38),(0x2785238,33,43),(0x2c43d92,33,47),(0x77ac82e,33,52),(0x446a213,35,45),(0x23fef6c3,35,53),(0xe8486aa,35,55),(0x49c669e,36,45),(0xe8486aa,36,55),(0x6a0329,38,55),(0x24e334f,43,47),(0x21827dc,43,54),(0x1d7f6d0a,45,45),(0x270edfea,45,52),(0x58a3c5c,45,55),(0x6180f,46,55),(0x2319f64,47,49),(0x98f72e0,52,53),(0x10a69a9,52,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t8423 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8423

namespace W113Vega13.C00.N8425
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8425
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8425.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x17289be38,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020134012f012c06]⟩,⟨2,0x1a7fbe96,0x110101010021,[.raw 2 0x35dddfd 21 0x5380536053302210220021d0219020d0f11013402]⟩,⟨2,0x74fd619a,0x110101011021,[.raw 2 0x35ddd7d 25 0x5380f36053004210420021f021d0419040d28031915013502]⟩,⟨2,0x11272d84,0x110101211001,[.raw 2 0x35ddd7d 28 0x4b3701c8363231012a13283c2101be203c1a5019321603db15013502]⟩,⟨2,0xb39a7ffc,0x1001010110002,[.raw 2 0x1f775ff 23 0x12d020537053305310a300a2e0821041f0416040e2313]⟩,⟨2,0x4410ff18,0x110101001112,[.raw 2 0x35ddf57 23 0x537053305310a300a2e0821041f0416040e2313012d02]⟩,⟨2,0x521bfd30,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,0x8d29f014,0x111021000011,[.raw 2 0x357dff5 6 0x12c02013802]⟩,⟨2,0x6548025c,0x1211011000011,[.raw 2 0x1d75ff5 10 0x134012f012c06012b02]⟩,⟨2,0x291ee26c,0x1000120111100,[.raw 2 0x1fdf55f 6 0x13802012c02]⟩,⟨2,0xf2dbe08,0x1001010210011,[.raw 2 0x1f77df5 21 0x536052d052b021a04190214020d0f0f012e020604]⟩,⟨2,0x77fa3a14,0x1001010101120,[.raw 2 0x1f7775f 21 0x1340205380536053302210220021d0219020d0f11]⟩,⟨2,0x46518b88,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0x18d0c9d8,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13202012a012901280127012614214620141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8425.length) := [(0x86cb61b28,3,13),(0x25ee959d4,3,26),(0x369c5d214,3,31),(0x191928230,3,33),(0x2ec4bc14,3,38),(0x5cc035b98,4,43),(0x3c4a805d0,6,14),(0x523016c38,6,29),(0x3f4d01798,10,31),(0x1d769e7d0,12,26),(0x8534d958,13,13),(0x6fcb3660,13,24),(0x1c7b60e40,13,47),(0x25c545480,13,48),(0x2b9179998,13,54),(0x9457e178,14,14),(0xd40213c0,14,31),(0x102d80,14,38),(0x14c2d660,16,24),(0x29ce7e98,17,53),(0x5fbdbd80,20,24),(0xea6c6a8,21,32),(0x890efef0,21,53),(0x6ed95328,22,32),(0x2c1d1b064,22,56),(0x3587ca30,23,32),(0x2d5cc1118,24,36),(0x5477048,24,39),(0x1e85496c,24,40),(0x28e8edc4,24,47),(0x1e91c439c,24,48),(0x206d2c834,24,51),(0x2fa46ddc,24,54),(0xef5a59c0,24,55),(0xdde39c08,25,29),(0x127a70ae0,25,32),(0x13e1362dc,25,45),(0x3445b50f8,26,35),(0xc92df522,26,48),(0xabf85ec,26,52),(0x44e87008,26,56),(0x117e8e7a8,32,32),(0xb790acb0,32,45),(0x1f3bc9e78,32,46),(0x212053160,32,48),(0x2264dda64,32,54),(0x139c04088,32,55),(0x1c7b60e40,32,56),(0xd5215bc,33,38),(0x1667017fc,33,47),(0x108b761ba,33,48),(0x382fd976c,33,54),(0x1fa680bcc,33,55),(0x6145f644,33,56),(0x2b3998878,35,45),(0x83a4fbf4,45,45),(0xe8d5b4d7,45,48),(0x22d0f364a,45,54),(0x8051785b,48,53),(0xee2140dc,49,53),(0x52c4bcfe,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t8425 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8425

namespace W113Vega13.C00.N8426
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8426
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8426.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x7e1382bc,0x1001010210001,[.raw 2 0x1f77dfd 26 0x12d02373737363735062726215220101e16192616101301f515]⟩,⟨2,0x221309ce34,0x1001010110002,[.raw 2 0x1f775ff 29 0x12d0205380f370a310f30052f142e1021081f061602150214060e4619]⟩,⟨2,0x85e981ad0,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013202]⟩,⟨2,0x359e4a1f6c,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020134012f012c06]⟩,⟨2,0xb2ef5e1c2,0x110101001112,[.raw 2 0x35ddf57 29 0x5380f370a310f30052f142e1021081f061602150214060e4619012d02]⟩,⟨2,0x5b54aa56,0x110100211100,[.raw 2 0x35dfd5f 19 0x536052b042002180216020d0a0d0132020604]⟩,⟨2,0x717a33552,0x110101011021,[.raw 2 0x35ddd7d 23 0xf36053004210420021f04190218040d1e031413013502]⟩,⟨2,0x716f90e4,0x110101211001,[.raw 2 0x35ddd7d 28 0x4b3701c8363231012a13283c2101be203c1a5019321603db15013502]⟩,⟨2,0x36d1ad2ab2,0x112001000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0x17a5b6c16,0x1201011010011,[.raw 2 0x1f75df5 17 0x537052b02190218020e040d0a0d012e02]⟩,⟨2,0x1fcf13882,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,0xdbf4a28b2,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x9aa81ee40,0x1002110111100,[.raw 2 0x1fd755f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0x140d1e56b2,0x1001010100120,[.raw 2 0x1f777df 23 0x135020f36053004210420021f04190218040d1e031413]⟩,⟨2,0x16a7a0c01a,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0x5600a8414,0x110100001112,[.raw 2 0x35dff57 12 0x1360203020206012d020604]⟩,⟨2,0xa9096c0ee,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13202012a012901280127012614214620141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8426.length) := [(0x119334712cc,3,13),(0xadb4536bc,3,15),(0x58a9aa57ec,3,31),(0x26e6eee190,6,20),(0x8316e4b79c,6,27),(0x1529931834,6,29),(0x48107ab84,13,13),(0x235b19c058,13,33),(0x8c7ff6412a,13,47),(0x2a78ed1f28,13,48),(0x2c945fefcc,13,52),(0x2fb8d6aaf0,13,55),(0xc157936796,13,56),(0x5a7797208,14,20),(0x29ea360eac,14,31),(0x7738d754d8,14,36),(0x2e12cea26c,14,47),(0x3ca7f508be,14,52),(0x21157879e6,14,53),(0x11058ff4ec,15,35),(0xe61e3564c,17,53),(0x16d80340b4,20,33),(0x3f33b938,21,53),(0x1d42555834,22,24),(0x20c2b5e3f4,22,33),(0x907069044,23,24),(0x1e9198285c,24,31),(0x48257ac444,24,36),(0x1947a7bec0,24,47),(0xaf667f8436,24,48),(0x1cb56be762,24,52),(0x6abbfc6a5e,24,55),(0x1bebd834ec,25,25),(0x82d3d0914,25,32),(0x13737770c8,25,43),(0x315a6a39da,25,45),(0x418b725bce,25,48),(0x2000878a78,25,53),(0x2d607d502c,25,54),(0x51b4285e28,26,35),(0x576da9dc,26,45),(0x2c54d52bf6,26,47),(0x37ac0fce2,26,52),(0x2d0745441a,26,53),(0x199490bdac,32,32),(0x30e24fda2c,32,35),(0x2196270ddc,32,43),(0x2c54d52bf6,32,47),(0x4fed55b21a,32,48),(0x1c8bcd2c68,32,53),(0x234009921a,32,54),(0x30dd2e50,33,39),(0x518d8eadd0,33,47),(0x39167f868c,33,48),(0xbabba58694,33,55),(0x1433298cee,33,56),(0x132cd117d2,35,45),(0x1e16c32533,43,45),(0x65e1cda9a,45,45),(0x23f4b857be,45,48),(0x53ff3e37f,45,55),(0x553c99ab6,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 61
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t8426 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8426

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve8426 : AffineWireTree.Solves t8426 goal := N8426.conclusion
theorem solve8425 : AffineWireTree.Solves t8425 goal := N8425.conclusion
theorem solve8424 : AffineWireTree.Solves t8424 goal := AffineWireTree.combine t8424 l8424 goal solve8425 solve8426
theorem solve8423 : AffineWireTree.Solves t8423 goal := N8423.conclusion
theorem solve8422 : AffineWireTree.Solves t8422 goal := AffineWireTree.combine t8422 l8422 goal solve8423 solve8424
theorem solve8421 : AffineWireTree.Solves t8421 goal := N8421.conclusion
theorem solve8420 : AffineWireTree.Solves t8420 goal := N8420.conclusion
theorem solve8419 : AffineWireTree.Solves t8419 goal := AffineWireTree.combine t8419 l8419 goal solve8420 solve8421
theorem solve8418 : AffineWireTree.Solves t8418 goal := AffineWireTree.combine t8418 l8418 goal solve8419 solve8422
theorem solve8417 : AffineWireTree.Solves t8417 goal := N8417.conclusion
theorem solve8416 : AffineWireTree.Solves t8416 goal := N8416.conclusion
theorem solve8415 : AffineWireTree.Solves t8415 goal := AffineWireTree.combine t8415 l8415 goal solve8416 solve8417
theorem solve8414 : AffineWireTree.Solves t8414 goal := N8414.conclusion
theorem solve8413 : AffineWireTree.Solves t8413 goal := AffineWireTree.combine t8413 l8413 goal solve8414 solve8415
theorem solve8412 : AffineWireTree.Solves t8412 goal := N8412.conclusion
theorem solve8411 : AffineWireTree.Solves t8411 goal := N8411.conclusion
theorem solve8410 : AffineWireTree.Solves t8410 goal := AffineWireTree.combine t8410 l8410 goal solve8411 solve8412
theorem solve8409 : AffineWireTree.Solves t8409 goal := N8409.conclusion
theorem solve8408 : AffineWireTree.Solves t8408 goal := N8408.conclusion
theorem solve8407 : AffineWireTree.Solves t8407 goal := AffineWireTree.combine t8407 l8407 goal solve8408 solve8409
theorem solve8406 : AffineWireTree.Solves t8406 goal := AffineWireTree.combine t8406 l8406 goal solve8407 solve8410
theorem solve8405 : AffineWireTree.Solves t8405 goal := AffineWireTree.combine t8405 l8405 goal solve8406 solve8413
theorem solve8404 : AffineWireTree.Solves t8404 goal := AffineWireTree.combine t8404 l8404 goal solve8405 solve8418
theorem solve8403 : AffineWireTree.Solves t8403 goal := N8403.conclusion
theorem solve8402 : AffineWireTree.Solves t8402 goal := N8402.conclusion
theorem solve8401 : AffineWireTree.Solves t8401 goal := N8401.conclusion
theorem solve8400 : AffineWireTree.Solves t8400 goal := AffineWireTree.combine t8400 l8400 goal solve8401 solve8402
theorem solve8399 : AffineWireTree.Solves t8399 goal := N8399.conclusion
theorem solve8398 : AffineWireTree.Solves t8398 goal := AffineWireTree.combine t8398 l8398 goal solve8399 solve8400
theorem solve8397 : AffineWireTree.Solves t8397 goal := AffineWireTree.combine t8397 l8397 goal solve8398 solve8403
theorem solve8396 : AffineWireTree.Solves t8396 goal := AffineWireTree.combine t8396 l8396 goal solve8397 solve8404
theorem solve8395 : AffineWireTree.Solves t8395 goal := N8395.conclusion
theorem solve8394 : AffineWireTree.Solves t8394 goal := AffineWireTree.combine t8394 l8394 goal solve8395 solve8396
theorem solve8393 : AffineWireTree.Solves t8393 goal := N8393.conclusion
theorem solve8392 : AffineWireTree.Solves t8392 goal := N8392.conclusion
theorem solve8391 : AffineWireTree.Solves t8391 goal := N8391.conclusion
theorem solve8390 : AffineWireTree.Solves t8390 goal := AffineWireTree.combine t8390 l8390 goal solve8391 solve8392
theorem solve8389 : AffineWireTree.Solves t8389 goal := AffineWireTree.combine t8389 l8389 goal solve8390 solve8393
theorem solve8388 : AffineWireTree.Solves t8388 goal := N8388.conclusion
theorem solve8387 : AffineWireTree.Solves t8387 goal := N8387.conclusion
theorem solve8386 : AffineWireTree.Solves t8386 goal := AffineWireTree.combine t8386 l8386 goal solve8387 solve8388
theorem solve8385 : AffineWireTree.Solves t8385 goal := N8385.conclusion
theorem solve8384 : AffineWireTree.Solves t8384 goal := N8384.conclusion
theorem solve8383 : AffineWireTree.Solves t8383 goal := N8383.conclusion
theorem solve8382 : AffineWireTree.Solves t8382 goal := N8382.conclusion
theorem solve8381 : AffineWireTree.Solves t8381 goal := N8381.conclusion
theorem solve8380 : AffineWireTree.Solves t8380 goal := AffineWireTree.combine t8380 l8380 goal solve8381 solve8382
theorem solve8379 : AffineWireTree.Solves t8379 goal := AffineWireTree.combine t8379 l8379 goal solve8380 solve8383
theorem solve8378 : AffineWireTree.Solves t8378 goal := AffineWireTree.combine t8378 l8378 goal solve8379 solve8384
theorem solve8377 : AffineWireTree.Solves t8377 goal := AffineWireTree.combine t8377 l8377 goal solve8378 solve8385
theorem solve8376 : AffineWireTree.Solves t8376 goal := AffineWireTree.combine t8376 l8376 goal solve8377 solve8386
theorem solve8375 : AffineWireTree.Solves t8375 goal := AffineWireTree.combine t8375 l8375 goal solve8376 solve8389
theorem solve8374 : AffineWireTree.Solves t8374 goal := AffineWireTree.combine t8374 l8374 goal solve8375 solve8394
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
    have v7442 : Valid t7442 x := by
      refine push_valid 38 t7441 ⟨l7441, false⟩ x v7441 ?_
      change 0 ≤ evalLinear l7441 x
      rw [e7441]
      exact hpos 7505 (by decide)
    have e7442 : evalLinear l7442 x = signedMass w 3207 := eval_mask w 3207 l7442 (by decide +kernel)
    have v8118 : Valid t8118 x := by
      refine push_valid 38 t7442 ⟨negLinear l7442, true⟩ x v7442 ?_
      change 0 < evalLinear (negLinear l7442) x
      rw [evalLinear_neg, e7442]
      exact neg_pos.mpr (hneg 3207 (by decide))
    have e8118 : evalLinear l8118 x = signedMass w 5816 := eval_mask w 5816 l8118 (by decide +kernel)
    have v8374 : Valid t8374 x := by
      refine push_valid 38 t8118 ⟨negLinear l8118, true⟩ x v8118 ?_
      change 0 < evalLinear (negLinear l8118) x
      rw [evalLinear_neg, e8118]
      exact neg_pos.mpr (hneg 5816 (by decide))
    exact solve8374 x (fun j => hw.nonneg _) (weights_mass w hw) v8374
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1.H3 := W113Vega13.PhysicalCase.solution
