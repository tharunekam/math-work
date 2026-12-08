import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
def t1793 := AffineClosure.positive t1792 l1792
def l1793 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t2281 := AffineClosure.negative t1793 l1793
def l2281 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,1]
def t2282 := AffineClosure.positive t2281 l2281
def l2282 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t2476 := AffineClosure.negative t2282 l2282
def l2476 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t2477 := AffineClosure.positive t2476 l2476
def l2477 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t2478 := AffineClosure.positive t2477 l2477
def l2478 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,-1]
def t2479 := AffineClosure.positive t2478 l2478
def l2479 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2480 := AffineClosure.positive t2479 l2479
def l2480 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2481 := AffineClosure.positive t2480 l2480
def t2482 := AffineClosure.negative t2480 l2480
def t2483 := AffineClosure.negative t2479 l2479
def t2484 := AffineClosure.negative t2478 l2478
def t2485 := AffineClosure.negative t2477 l2477
def l2485 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t2486 := AffineClosure.positive t2485 l2485
def l2486 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t2487 := AffineClosure.positive t2486 l2486
def l2487 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t2488 := AffineClosure.positive t2487 l2487
def l2488 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2489 := AffineClosure.positive t2488 l2488
def l2489 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t2490 := AffineClosure.positive t2489 l2489
def t2491 := AffineClosure.negative t2489 l2489
def l2491 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t2492 := AffineClosure.positive t2491 l2491
def l2492 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t2493 := AffineClosure.positive t2492 l2492
def l2493 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,1,1]
def t2494 := AffineClosure.positive t2493 l2493
def t2495 := AffineClosure.negative t2493 l2493
def t2496 := AffineClosure.negative t2492 l2492
def t2497 := AffineClosure.negative t2491 l2491
def t2498 := AffineClosure.negative t2488 l2488
def t2499 := AffineClosure.negative t2487 l2487
def t2500 := AffineClosure.negative t2486 l2486
def l2500 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t2501 := AffineClosure.positive t2500 l2500
def t2502 := AffineClosure.negative t2500 l2500
def t2503 := AffineClosure.negative t2485 l2485
def l2503 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t2504 := AffineClosure.positive t2503 l2503
def l2504 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,1,1,-1]
def t2505 := AffineClosure.positive t2504 l2504
def t2506 := AffineClosure.negative t2504 l2504
def t2507 := AffineClosure.negative t2503 l2503
def l2507 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t2508 := AffineClosure.positive t2507 l2507
def t2509 := AffineClosure.negative t2507 l2507
end W113Vega13.C04

namespace W113Vega13.C04.N2481
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2481
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2481.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x4c0ae,0x110101021001,[.raw 2 0x35ddf7d 23 0x131020d2b0129072602ac220a1a3c193c183c0d02c511]⟩,⟨2,54490,0x110010000112,[.raw 2 0x35f7fd7 8 0x135020128020c04]⟩,⟨2,87207,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13202012802]⟩,⟨2,21723,0x210010000111,[.raw 2 0x3df7fd5 10 0x13502012e020c020906]⟩,⟨2,0x1ddc2,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13202012e020904]⟩,⟨2,0x3ac05,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,95034,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02012f02]⟩,⟨2,67126,0x100101211000,[.raw 2 0x37ddd7f 17 0x12e0205320a22021d0218021604150f0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2481.length) := [(2104,0,0),(1404,0,1),(2557,0,2),(1655,0,3),(3064,0,4),(2923,0,5),(2639,0,6),(3133,0,7),(2762,0,8),(1348,0,9),(3774,0,10),(2709,0,11),(2530,0,12),(2047,1,1),(1945,1,2),(4821,1,3),(4395,1,4),(1302,1,5),(2948,1,6),(2463,1,7),(3662,1,8),(3333,1,9),(2466,1,10),(2486,1,11),(2779,1,12),(1811,2,2),(2431,2,3),(1389,2,4),(3960,2,5),(2796,2,6),(2754,2,7),(1829,2,8),(2867,2,9),(2943,2,10),(3186,2,11),(2733,2,12),(2602,3,3),(3607,3,4),(1130,3,5),(2713,3,6),(1936,3,7),(3480,3,8),(4441,3,9),(1959,3,10),(3492,3,11),(1573,3,12),(0x4040a,3,13),(0x612170,3,34),(0x1684d2,3,47),(3002,4,4),(640,4,5),(2229,4,6),(2777,4,7),(3671,4,8),(3288,4,9),(1365,4,10),(1622,4,11),(1955,4,12),(2081,5,5),(2994,5,6),(3682,5,7),(2496,5,8),(996,5,9),(4126,5,10),(3126,5,11),(3745,5,12),(1777,6,6),(2019,6,7),(2668,6,8),(3459,6,9),(3004,6,10),(2942,6,11),(3447,6,12),(1975,7,7),(2550,7,8),(2404,7,9),(1801,7,10),(2050,7,11),(3264,7,12),(1562,8,8),(3935,8,9),(2064,8,10),(2507,8,11),(2506,8,12),(1638,9,9),(3099,9,10),(3413,9,11),(2906,9,12),(1962,10,10),(3272,10,11),(2409,10,12),(2081,11,11),(2270,11,12),(2110,12,12),(0x1bee1b,12,22),(0x2c5874,12,24),(0x879e4e,12,35),(0x2ea768,12,46),(0x2711b,13,18),(0x1c8b6a,13,36),(0x18a55,13,40),(0x96a8c,13,45),(82066,13,49),(43433,16,43),(20189,17,43),(0x5df5b,17,48),(3185,18,20),(6621,18,43),(0x3d2b4,18,47),(0x42348,18,48),(0x5e225,20,23),(0x6bb59,20,24),(5934,20,39),(81663,20,40),(0x1aa11,20,44),(22057,20,48),(0x3db43,20,49),(0xbaaee,20,51),(0x2185d,20,52),(0x69592,20,53),(0x259cd,22,24),(0x707e9,22,34),(0x2d2b7,23,34),(4518,23,43),(0x4c94a,23,48),(27498,24,25),(0x55d76,24,34),(0x4af0a,24,35),(26766,24,43),(0x95fdd,24,46),(16091,24,47),(21481,25,43),(1321,26,43),(0x7b6d6,29,35),(25823,29,39),(0x590cb,31,48),(28257,33,48),(0xfd35b,34,36),(25913,34,39),(0x206ca,34,40),(0x3acb59,34,46),(0x117af7,34,47),(0x14253a,35,36),(34470,35,43),(0x4e823,35,49),(0x4370c8,36,47),(0x55a67,36,48),(1230,39,39),(1691,39,43),(58251,39,49),(58690,40,47),(0x1124eb,40,48),(0x40625,40,53),(1088,42,43),(1628,42,48),(22945,43,45),(45517,43,48),(34749,43,50),(87021,45,47),(0x4bec6,45,48),(0x113569,46,47),(0x1cf5a,49,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(236,![9,-24,17,-40,-26,16,10,6,-7,-1,19,-11,-3]),(73,![9,-12,2,1,10,4,-39,29,4,-7,-4,-1,-40]),(2910,![7,8,-3,13,-9,-6,4,-24,7,-1,40,14,-28]),(79441,![1,-3,2,-1,-4,3,-1,2,-1,-3,2,1,-1]),(126,![9,-30,23,-14,-40,25,-6,15,-11,-28,15,14,-7]),(389,![15,8,-17,-33,13,12,-10,28,5,-15,-6,-40,0]),(2202,![3,-4,6,-10,5,-7,13,-6,-8,-15,-9,3,40]),(41146,![4,-2,1,1,4,0,-2,-3,-3,-2,0,0,-2]),(641,![0,5,4,30,11,-1,0,-40,-15,5,-11,25,27]),(562,![18,-18,15,-40,-31,40,3,-8,-28,-29,17,9,38]),(942,![29,17,-24,-23,16,28,-12,-6,-24,36,-40,-25,-5]),(106,![1,-26,19,12,33,4,-40,18,2,-30,-24,-16,14])]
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
theorem conclusion : AffineWireTree.Solves t2481 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2481

namespace W113Vega13.C04.N2482
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2482
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2482.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x4aa4f,0x110101021001,[.raw 2 0x35ddf7d 23 0x131020d2b0129072602ac220a1a3c193c183c0d02c511]⟩,⟨2,0x220b8,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13202012e020904]⟩,⟨2,0x1ffb1,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13202013502]⟩,⟨2,0x1b05c,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02012f02]⟩,⟨2,9749,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,0x3791f,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,75768,0x100101211000,[.raw 2 0x37ddd7f 17 0x12e0205320a22021d0218021604150f0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2482.length) := [(3752,0,0),(7567,0,1),(7443,0,2),(8857,0,3),(7527,0,4),(8407,0,5),(8601,0,6),(8421,0,7),(8911,0,8),(8742,0,9),(9091,0,10),(8640,0,11),(8058,0,12),(4473,1,1),(8873,1,2),(8218,1,3),(7336,1,4),(8184,1,5),(8296,1,6),(7510,1,7),(8094,1,8),(8144,1,9),(8378,1,10),(8253,1,11),(8180,1,12),(4401,2,2),(8130,2,3),(7723,2,4),(8084,2,5),(7965,2,6),(8292,2,7),(8147,2,8),(8112,2,9),(7738,2,10),(8090,2,11),(8169,2,12),(4089,3,3),(8159,3,4),(8097,3,5),(8426,3,6),(6793,3,7),(7765,3,8),(7945,3,9),(8687,3,10),(8384,3,11),(8268,3,12),(0x39dbff,3,34),(0x1d4e53,3,47),(0x131923,3,50),(3350,4,4),(9078,4,5),(9192,4,6),(8086,4,7),(8695,4,8),(8815,4,9),(9597,4,10),(8272,4,11),(8335,4,12),(3832,5,5),(7482,5,6),(8712,5,7),(8071,5,8),(7890,5,9),(7354,5,10),(7891,5,11),(7813,5,12),(3788,6,6),(8152,6,7),(8015,6,8),(7847,6,9),(7533,6,10),(8258,6,11),(7853,6,12),(4558,7,7),(7827,7,8),(8000,7,9),(7657,7,10),(7034,7,11),(8182,7,12),(3744,8,8),(7697,8,9),(7517,8,10),(8084,8,11),(8662,8,12),(0x93cbd,8,48),(3859,9,9),(7593,9,10),(8099,9,11),(8360,9,12),(3561,10,10),(8809,10,11),(8733,10,12),(4163,11,11),(7723,11,12),(89937,11,43),(3409,12,12),(18555,12,43),(0x18df75,12,47),(0x133a4b,12,51),(0x24b6d,13,18),(0x28bf0d,13,36),(0x4b283,13,45),(67564,13,49),(0x37b45,13,53),(0x328b0,16,24),(5964,16,43),(17368,17,43),(0x29b4b,17,53),(44807,18,20),(3832,18,43),(0x21796,18,47),(75609,18,53),(9558,19,43),(0x37fac,20,24),(0x14ada0,20,36),(0x58719,20,40),(0x27230,20,45),(5910,20,48),(0x4b4ae,20,51),(0x60a74,20,52),(22068,22,24),(0x22937,22,50),(0x7e5a6,23,34),(79217,24,25),(0x72d22,24,34),(0x1dd50,24,35),(33558,24,43),(0x3f4f5,24,44),(0x5c696,24,48),(0x927a2,24,50),(0x15f3a3,24,53),(0x4af35,25,34),(32002,25,43),(0x62ebd,25,53),(0x1d2fe,26,53),(0x9dd0e,29,35),(11439,29,39),(0x4dadf,29,44),(6344,29,46),(59148,29,48),(0x3196e,29,52),(0x205822,34,35),(0x2c2052,34,46),(0x1239d3,34,50),(0x873da,34,51),(0x3d6d8,34,52),(0x16f7ca,35,36),(0x4450b8,35,50),(0x365322,35,53),(82075,36,43),(0x27d5ff,36,47),(1147,39,39),(1835,39,43),(82773,39,48),(31091,39,49),(10055,39,50),(31511,39,51),(0x10dc7b,40,48),(39,43,43),(27199,43,46),(25779,43,48),(0xd70da,45,47),(0x233f0c,45,48),(0xa1cb7,46,47),(0x344f2,47,51),(0x1017aa,47,52),(0x83cff,48,48),(0x1f3bbd,48,49),(0xceb86,48,51),(0x5d4ca,50,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(81306,![1,-1,0,-3,-1,1,1,1,1,-1,1,-4,-1]),(2328,![15,-3,0,-14,12,5,-2,6,-25,-15,-36,3,40]),(39864,![3,2,-2,0,3,1,-1,-3,-2,4,-2,-2,-2]),(563,![2,-11,10,-27,-40,29,28,-21,-6,5,32,-15,7]),(1543,![3,13,-4,29,0,-13,4,-40,6,3,26,23,-9])]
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
theorem conclusion : AffineWireTree.Solves t2482 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2482

namespace W113Vega13.C04.N2483
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2483
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2483.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x49c118d6a5b95b22c2b1a,0x110101021001,[.raw 2 0x35ddf7d 23 0x131020d2b0129072602ac220a1a3c193c183c0d02c511]⟩,⟨2,0x766dc42c899d6c657440,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13202012802]⟩,⟨2,0xd0617bc1d1aa307d728a,0x2110010000111,[.raw 2 0x35f7fd5 8 0x132020134020304]⟩,⟨2,0x308784e3ac693cafc8a88,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02012f02]⟩,⟨2,0x955c458dad12a1eb2bae,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13202012e020904]⟩,⟨2,0xdee64a9e70565153419a,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,0x1ff9937262de04f6910e,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0x11e5dc276171749db8a8,0x1001010120110,[.raw 2 0x1f777d7 23 0xd2b0129072602ac220a1a3c193c183c0d02c511013102]⟩,⟨2,0xfc7c1ab064aab6e6bcc,0x1110001000211,[.raw 2 0x15fdff5 27 0x133020c0414310f30192c012b05280a220220141806160a071e15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2483.length) := [(0x79df532ce04bbb0bc8a48,3,16),(0x151ed32f77d65cc967d6bc,3,24),(0xd6a4a1b8c92f065ba49cc,3,29),(0x6fcad59cd13cc2a842420,12,18),(0x253456e353047d8446e78,13,18),(0xa091ce9cbc4154d15b0d8,13,36),(0x2795fdd0f860ace5ce82,13,43),(0x49a97fc1d3acece6182c6,13,45),(0x2afe1be80a0305fd865aa,13,49),(0x164820b028b756e06dee8,14,52),(0x7cd265bb144bb41e4a04,15,36),(0x15da278db2782fe8e2e4a,16,46),(0xb9dad4b1b35ec4d28fb0,17,34),(0x2d3d468b4029de75a5e34,17,52),(0xe537eef4bda26032a4508,18,35),(0x14e09c5903a75e9e9dfc,18,38),(0x37278e9943212268940,18,39),(0x5d73884bf37ae86aecd4,18,43),(0x1d61148650c49ad941ddc,18,46),(0x10f10b3b7ac791a156b86,18,47),(0x131168055cc362773dfa,18,50),(0xb7caee53b6b57f2b4ee4,18,52),(0x5ad84969ee7faf7fb4c2,19,43),(0x4297ba185debf74bfd3c,20,24),(0x4755cc713bdea0ab2224,20,31),(0x28bfba37f6d48d764250,20,36),(0x1c525a32836f299148dd4,20,49),(0x541bdd826ab9b1d9be346,21,44),(0x1cb6b4bae402e1b9419be,21,50),(0x8c0e8a750919267b2db0,22,24),(0x488fc90706f9843ee9e24,22,47),(0x22cedbe35037d74679558,23,24),(0xccc7b5e5397fea7adf25c,23,34),(0x4c88845e119e1f0d472e6,23,44),(0xa0d6b3774bebfd01e4ff6,23,52),(0xdd0a3d6b94186c2ce274,24,25),(0xcd5da9ee122ace2bab0,24,36),(0x4dcace4573ba57e626,24,39),(0xed64497c3935342372dc,24,43),(0xe27545ab5be6a0b33310,25,25),(0x57fe7747f0f8bf30c6cc,25,43),(0x14346739fdcddaf022b70,26,34),(0x111b85157cbf442d3cc2,26,43),(0x688e774082f7980e6636c,26,50),(0xb4f45580bbf93ffe68c4,27,44),(0x40e09e4b901e5b2dff2fc,27,52),(0x818e18b1fa8bc30e45fba,29,44),(0x619c1666a4134bd74ddf0,29,46),(0x8ed8a615bb5a77b078c6,29,51),(0xc6761087a3820c9cac0a,30,50),(0x414a9aa2a5520ba754d44,31,34),(0x3820a48510a8efd5c08e,31,43),(0x12a8f34fe85a9f346c524,31,44),(0x486aaf703687ded1ccc18,31,47),(0x77644cc776ab442e71be,31,48),(0x1929fd6a328dac12265c4,31,52),(0x4fb4299ed2a6ef12e76c,32,34),(0x188b6551939b4a4b9f03c,33,34),(0xb6fe76e09fc5e7002f62,33,50),(0x18578dc0b9913497a9d6,34,38),(0x83623c02ea75ad0645dc,34,39),(0x11af0eb56f09bab9575da2,34,46),(0x5e72da8bb2299e0a5d6ae,35,45),(0x16bd04e25febd027a890,35,49),(0xf54d939dd22ecfc6a88c,36,38),(0x2c4292dbf9b76d33f72a7c,36,47),(0x3db9c6bb50ac337da5a1,38,52),(0x2142bf22f88659e1875,39,39),(0xc85f5a78d7f65795ced,39,43),(0x790b7b84c08cdee889ff,39,49),(0x1874ef7be6c75d4dff4a,39,50),(0x30fcbd6824c8e9664b2e,42,48),(0x40beeb3f23a8467bd3e2,42,50),(0x12ec604c625f56996d03,42,52),(0x219a0d639a3c971319d,43,43),(0x2591ec75b277999398b0,43,44),(0x42d8b12a32f69754d690,43,46),(0x74553a427df34e299130,43,48),(0x204a9cba7c89cba0213d4,45,47),(0xe04b26bd8ed28ffbd2882,45,48),(0xd47f8dcca86861a914931,46,47),(0x10eb1b5ad9da6d3fc34f74,47,51),(0xfa8b0d572da3fd1df35b7,51,51)]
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
theorem conclusion : AffineWireTree.Solves t2483 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2483

namespace W113Vega13.C04.N2484
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2484
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2484.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x9c1f6510c45f4263d2,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13202012802]⟩,⟨2,0x3c1927c549342b4714,0x110101021001,[.raw 2 0x35ddf7d 21 0x131020d2b0729012602ac230a1a78183c0d02c50f]⟩,⟨2,0x41952155d5c98ce69a,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13202012e020904]⟩,⟨2,0x270f6329fd32c00e8e,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,0x49e9bd83c87ea9b2ec,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0xbca6d099ccf716f5c0,0x110201011001,[.raw 2 0x35fdd7d 11 0x131021933012b012a1907]⟩,⟨2,0x1ef883a86d4f2d409c,0x200101110000,[.raw 2 0x3fdd5ff 10 0x1300201320209020306]⟩,⟨2,0x6e80d4b1cee04d7e78,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02012f02]⟩,⟨2,0x204e0541a47d9811c,0x110201000111,[.raw 2 0x35fdfd5 11 0x1931012b012a1907013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2484.length) := [(0x2595adf66077b43fe1c,3,29),(0x927d307ea39a133d710,3,34),(0x26cf26cbbeaf48df55e,11,49),(0x324a80878dc059d4568,12,14),(0x5017a7d7f4668b1b8,12,17),(0x325fc92c6520699c060,12,18),(0x5a9b567045ee97fd164,12,24),(0x10ecca3aeb0562059b0,12,25),(0x279ab2aa28f8c5e6a4,13,23),(0xae8ba241183074a34,13,43),(0x1801d6700847b3842c0,13,45),(0xb25a192481c12c80c,14,43),(0xe5e756cdf7bd95bd28,14,48),(0x68483054f88be065a,15,43),(0x248ef2e61d7f1672da,16,43),(0xdd00e471b12286d226,16,49),(0x2048bd39956fa29220,17,43),(0xa8f17cf81bc987d08,17,48),(0x2cf7440aeb2e029c20,18,29),(0x279003927c49590d11c,18,35),(0x129c54ef6e6248490,18,38),(0xd66a3152b54a4b162a,18,46),(0xd0211b48c349c53408,18,47),(0x4814e187b493c6a990,18,49),(0xa84d2a2f08e5f2c528,20,24),(0xe4e5ee541651c7c142,20,44),(0x6cb7a9e308509c6d00,21,36),(0x3844ff1def6a2dfa3e,21,44),(0x48bc5ce746046bd666,21,50),(0x18b30754dfa530cbfc,22,22),(0x9cd9368bdc876bcdc,22,24),(0x5d3916774d5f10358,22,38),(0x26d67d5e360513691c8,22,47),(0x116b4cdca375c116992,22,50),(0x82d5bd962876782ef4,23,47),(0xdddff5fdf7f3379860,23,48),(0xd81d9c89bbef192e,23,51),(0xd1e8f6b007bdc4320,24,29),(0x1c347342c0cde346dc,24,48),(0x365ea3c5999aa192e4,25,25),(0x1dddbbabda941500230,25,36),(0x6e38574aa939283ae,25,43),(0x4d923f350daa206776,25,50),(0x5a95dcb02fc2a5da88,25,51),(0x97550a18b840e6f3d6,26,51),(0x4304e58541967f3af2,27,44),(0xd77f7c91e0fcb9fab2,29,40),(0x1897b3f4034a33dd7ce,29,44),(0x1c2df4bf30f8a675e22,29,46),(0x513b83dfd5fd6ffbc6,29,49),(0xc27f8f20212a5c6db2,30,51),(0x189e3388cc6164295b8,31,47),(0x9285da3ec752cb1984,32,50),(0xe6560eaabf9f0b888,32,51),(0x13e744b357e957e8e,33,43),(0xb639553186b69810d0,33,51),(0x8fd41acf44b7b31254,34,34),(0x8a468ef7e80522f4ef4,34,46),(0x2154364cd5cba4ebee,36,38),(0x5e4c86686eb4c5fb4,36,43),(0x57e1c98ec4fa3cc0f48,36,47),(0x3ae4e7579d8bf96c,38,39),(0x7e7d5278b1d82db8,38,43),(0x1827bc1764563a0da9,38,48),(0x697a20b5131076db,39,39),(0xb4bebb29033526b66,39,46),(0xf70dc4c3d7a536ae1,39,47),(0x3efbf3cf2d364c0cf,39,49),(0x22860e5ada487f483,41,43),(0x5332c5a7ec833c97b4,42,44),(0x2786d2c6e2c88f7080,42,47),(0x17e49623154344001c,42,48),(0x11d815b39c22db30f,43,43),(0x106c601ec399f9f73d,43,45),(0xa2297fd36eae6e3a2,43,48),(0xcf053bb76796018ec3,45,47),(0x37954a78f24a7a3ab6e,45,48),(0x20ce9a8c6eb0a61f3e3,45,50),(0x1da2c36653c75478e5c,46,47),(0x1d5d28384020a625d5,46,51),(0x4fbd2c0c54b76fdc6e8,47,48),(0x369cf1abd5e07207546,49,50),(0x1f610be7c8695007a62,51,51)]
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
theorem conclusion : AffineWireTree.Solves t2484 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2484

namespace W113Vega13.C04.N2490
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2490
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2490.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xe4ac8cbd44a27c3ac5638,0x1110010002110,[.raw 2 0x15f7fd7 6 0x13702012802]⟩,⟨2,0x947bd03b2c0c76d1f9ef6,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13502013202]⟩,⟨2,0x3214f8b6a372dd168a80a4,0x1112010000111,[.raw 2 0x15f7fd5 6 0x13302013202]⟩,⟨2,0x733062fdd6780d98164204,0x1200100111100,[.raw 2 0x1fdf55f 12 0x1370130012d020908012c02]⟩,⟨2,0x6a55927fd5f60b4577be12,0x110101021001,[.raw 2 0x35ddf7d 21 0x131020d2b0729012602ac230a1a78183c0d02c50f]⟩,⟨2,0x2e53977c1b986efd8f9b9c,0x1210010001110,[.raw 2 0x1df7f57 10 0x1370201330130012806]⟩,⟨2,0x203fc82d5ac4ef15c2846c,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13302012e02]⟩,⟨2,0x17babc3eb8b0a3eabcc9a0,0x1110010001120,[.raw 2 0x15f7f5f 11 0x13702012b012919281907]⟩,⟨2,0x10bf4a3ec07b5b65a8d18,0x100101210000,[.raw 2 0x37dddff 25 0x13002012a0329012703261e210a1f1e1a0192160a1202d413]⟩,⟨2,0x156f701cda5f9def32ea46,0x100101210001,[.raw 2 0x37dddfd 25 0x130012d012c0619371932012b01263223141614140a0d6411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2490.length) := [(0x409c8c906e0749b2470d68,12,17),(0x132ceaab321c303bec148e4,12,18),(0xeac57182d038f11483e704,12,25),(0x11bba58a10c2d1ffc6e69c,13,29),(0x544d228114d9351f96c8,13,43),(0xdf23067775f3af4f9460e,13,55),(0x28fabef6e0400ec92ed188,14,14),(0x7c3a7083f082f2ae6cd08,14,22),(0x24c9cd79d5d6318b227d58,15,22),(0x295b2404765a6894adc6c,15,43),(0x3379c24db671b55823468a,15,54),(0xff614087443766a3873da,16,47),(0x23ff3eddcb05a8644203c,18,24),(0xc47593727a10f1d455f0f0,18,35),(0x69c6e348c5667ce102a5ee,18,47),(0xfc087aeb7a69a1506d16d6,18,48),(0xf7b59c85059e796cd35b2c,18,51),(0x32e873467f8eefcf2134d0,19,24),(0xce05dc6f084c2ffa60e84,19,43),(0x314afc198379ad9c6f698,19,48),(0x3256ec2f153c6995ec4f9c,20,24),(0xe26a8024bee468129b22,20,38),(0x457011fce85b61fbd22c0,20,44),(0x19108a97e6e5ce4c7d1224,20,48),(0x87c5b8e7c41dc0456c304c,21,36),(0xfd8a0526cd8acabc1d54,21,42),(0xbdcc50886504ec0f10086,22,48),(0x2240a6fb716ea8c3d4d13a,22,51),(0x23cba040b17f8aa06ce5cc,23,24),(0x765ad1e7e0cf9b91f1b9a,23,43),(0xb6ab970934e41663b4484,24,24),(0x5af01a4647900a64729ab0,24,25),(0xb69e3a276305dc430d39c,24,29),(0xd08d0468a0327947ea386,24,39),(0x679254c6ed3201d11d490,24,43),(0x353ee8b99adeafa2822f30,25,25),(0x1a3d474fb7ff047ae2bfc,25,29),(0xcef03631d84ab8bf221970,25,36),(0x560e2e7e887cffdf373f2,25,41),(0x44b1ee67f568d652fee452,25,45),(0x17e8448c04a8cb2dc39c2e,26,51),(0x9fc3fa47bec6c97dc59546,26,55),(0x1bed229d6fcc745f15d6860,27,44),(0x10a2383da9bd943e8c61924,28,34),(0x176800b3eaff4d2fca133c,28,47),(0x8f6a0e9159e6d4804941b4,28,48),(0xe5bbcc26b827dc5abbd2c,29,29),(0x1837fbbff38539b8a79f6,29,41),(0x218e490f4e0e3d8a7297c4,29,44),(0x12ac00640d97287c7d19a70,29,50),(0xddd0b92fc7401cd6115048,29,54),(0x303756879dfd672e2b374,30,36),(0x38ab430c92da9de12e6d30,30,47),(0xce73af79455463c3c4cbfc,31,44),(0x1107099dbfa7f7214673822,31,47),(0x1a836864f02a24b90466b4,32,49),(0x76bfccf0893d82a2880588,33,34),(0x8162ea0f8f25fcacd0e03a,33,48),(0x690b2642e6643ff0089cee,33,55),(0xad48298af514eb6b9ec04,34,41),(0x1364f1c628b7d563b04ebc,35,42),(0x46d30f1eec8fd4f7235d30,36,38),(0x1d97b31801e112fe207992,36,41),(0xb01356d05b886e976fac0,36,43),(0x4f4d660bd207946be83,38,42),(0xea20d52b71fc17861f0f,39,47),(0x88a1c71dd0547345f18a,39,50),(0x1eccda80c32b06468b2a,39,55),(0x72a15ee4c9640b4383fe,41,43),(0x173740249bb13f79e44b67,41,49),(0x6d9f499d00dfbe34e547c,41,54),(0x26da642eee0fe68b02edc,42,43),(0xe7da6decb7eec28af5878,42,47),(0xd538bf4bf8c7281ee7dc7,42,48),(0xe422d10a72c06491de628,42,49),(0x5d89a75bf3210e2227d1,43,43),(0x17ce8f3e0d9fb9710a786,43,45),(0x1fd69aed032b61456b7a8f,43,48),(0xfa090f1957a13efe7bdb5,43,53),(0x1601fc766bd785a443a3ee,43,55),(0x107cfef8957542bf757a7d6,47,54),(0xa48c90a0ab0fbc85bd70bd,52,52)]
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
theorem conclusion : AffineWireTree.Solves t2490 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2490

namespace W113Vega13.C04.N2494
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2494
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2494.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xf951b3aa6748ac94fa10,0x110101021001,[.raw 2 0x35ddf7d 21 0x131020d2b0729012602ac230a1a78183c0d02c50f]⟩,⟨2,0x58e410ab0886422f034,0x1110012000111,[.raw 2 0x15f7fd5 8 0x139020c04013202]⟩,⟨2,0x15192f52f795a2d2170f4,0x200100111100,[.raw 2 0x3fdf55f 30 0x233a4b3846365f30232f032b322332221c18020f040d018717012c020c04]⟩,⟨2,0x609f1b45d318cb461960,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13502013202]⟩,⟨2,0x86f57ddd1f5a18e7db50,0x1112010000111,[.raw 2 0x15f7fd5 6 0x13302013202]⟩,⟨2,0x2f94c0e8a3e1bb10c1fc,0x110010001112,[.raw 2 0x35f7f57 8 0x136020137020c04]⟩,⟨2,0x3ee72c85741e38e7a354,0x1110010001112,[.raw 2 0x15f7f57 6 0x13502013702]⟩,⟨2,0xaea8b573748cd7f87bf0,0x1210100101100,[.raw 2 0x1ddf75f 27 0x13a02323832363230052e322c022b021b021a14191418160d6917]⟩,⟨2,0x6519c281e04bba425410,0x1110100201100,[.raw 2 0x15dff5f 23 0x13a02193732361932192c012b01290a201e190a184b13]⟩,⟨2,0x3f9b218fbcdd155fd3c8,0x110210001110,[.raw 2 0x35f7f57 8 0x134020137020c04]⟩,⟨2,0x2c4672f07969b3a8039c,0x211011000011,[.raw 2 0x3d75ff5 29 0x12c02193a2d3832354130192f022b1e231e2214180212040d460c5a19]⟩,⟨2,0x3b3136da7baa7aa3b484,0x1110010201110,[.raw 2 0x15f7f57 10 0x1340223020c06013702]⟩,⟨2,0x29fa289a7670191a59a0,0x101011020011,[.raw 2 0x3775ff5 27 0x323832363230052e322c022b021b021a14191418160d6917012f02]⟩,⟨2,0x707d4655ac110db5f00,0x1001010120110,[.raw 2 0x1f777d7 21 0xd2b0729012602ac230a1a78183c0d02c50f013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2494.length) := [(0x2a939ccf5b7b3ce43e9c8,12,13),(0x3aa244d2f59828349798,13,13),(0x112d3b74cd4cb5f68fc,13,39),(0x1a26c8e4aeebe57d8a02,13,43),(0x3065c073e4963de44bda4,13,56),(0xc20e260d7d9920b853b8,14,14),(0x12f466ff9423f356ef0a,14,43),(0x45b9333f44bd0b1a8e4c,14,58),(0x3df0a78e709509d598c8,15,22),(0x4675c29f5a12d865087c8,15,54),(0x2148dad41c38adc90fd4,16,43),(0x122fcb8097d496d6b7a4,16,47),(0x10cba858ddaa9f3bf074,16,54),(0x2b7e3e31dbb381b2e6898,17,58),(0x4d62f0adaa5a88c27cf8,18,24),(0x1883097304f124977a660,18,34),(0x74da6583b125b89e31e0,18,35),(0x16660ea6ed32e7b6407a,18,43),(0x1182d2f67afb9cf711b58,18,58),(0xc1afa1bbd17259fff7a,19,43),(0xee861357729e329e89a0,20,24),(0x36ec23a11d40649d838,20,38),(0x1bcb48af62afd34f2a29c,20,49),(0x2b2e28a2a46b3526675b8,20,54),(0xef98a5dcb68842b65bac,20,57),(0x26271d649f4886a11e2b0,21,36),(0x23b776b91f3930385908,22,31),(0xd04150d7203e7604524,22,42),(0x4fd2bf63631dec4cfd30,23,24),(0x9603311c5ff50821a388,23,25),(0x46e9dd4fa069fa43ceb8,24,24),(0x129db61e48a33a47d3468,24,25),(0x21933f0116e514e1689c,24,39),(0x1c7051bafb04ad15cbce,24,43),(0x1285cf451bcf8018ffe6c,24,50),(0x10f672063fadadfb7dbc0,25,36),(0xa5c3f6e41d092ac05ae,25,43),(0x1bc51f489ae9e0ecf1f0,26,43),(0x2bfc017d76de45799dea8,27,44),(0x6d4ffd7ccd23f094915c,27,50),(0x1bef32925189fb753a630,28,34),(0x10b06ab277ba43899dda0,28,48),(0xf1bf0235c98630900ccc,28,54),(0x743ef8a24ca30ed2769c,28,58),(0x27660099a6b4925fbbe8,29,29),(0x2ae1e82064bb7d57474,29,38),(0x6bf3e673a3257a135a68,29,44),(0x7da4531cebf109f26da4,29,48),(0xc8ff3f02ce57f69bcd88,29,50),(0x19fc3919c8cc447d8b488,29,52),(0x18d671904ee827d45e8ac,29,54),(0xfd7401f92c815186a4e,31,43),(0x92e286cbd9a0a19b2308,31,44),(0xa4a47d9957824010a070,31,47),(0xc1ed9012795aa5c5ce54,32,52),(0x11de14e783c3be7483bc4,32,58),(0x9f53fe9c1bac3f735dd0,33,44),(0xfa5c69c890e3bbb59474,33,54),(0xb1c0d912ee5bcd2aa0f0,36,38),(0x98fef5e855dc0d086f8c,36,41),(0x310e387164545ece84fc,38,44),(0x21e96e04e48d4a556e34,38,49),(0x54110bd716f348b07684,38,50),(0x339156a0dadb1415533,39,43),(0x5243c160f8b44fe3d14,39,47),(0x40e9b72b39953ac81110,41,50),(0x46754cefbe4648ed504,41,54),(0x1cac060776738120192,42,43),(0x2dc310f2b052acddb622,42,47),(0x7bb9c44959df0f181b0,42,48),(0x7329010c7594d3f2b3ea,43,48),(0x21e27071da05f096a373,43,54),(0x37de553186f0c2c4f55b4,45,48),(0x8a91d38c802346448bce,47,52),(0x27807aa5802191b8fe1ba,48,55),(0x933518fdcbfa474c0ac6,50,52),(0x27e36a96bc8e432840c0,52,52)]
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
theorem conclusion : AffineWireTree.Solves t2494 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2494

namespace W113Vega13.C04.N2495
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2495
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2495.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x10544c10,0x110101021001,[.raw 2 0x35ddf7d 21 0x131020d2b0729012602ac230a1a78183c0d02c50f]⟩,⟨2,0x6327c5b,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0xc7525e1,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02012f02]⟩,⟨2,0x1dae625,0x110010002111,[.raw 2 0x35f7fd5 8 0x136020132020c04]⟩,⟨2,0x344472a,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13502013202]⟩,⟨2,0x3a4b8db,0x1110012000111,[.raw 2 0x15f7fd5 8 0x139020c04013202]⟩,⟨2,0x2d39bc9,0x1112010000111,[.raw 2 0x15f7fd5 6 0x13302013202]⟩,⟨2,0x8611d4a,0x110100121100,[.raw 2 0x35df75f 15 0x1931012b012632221909013a020c04]⟩,⟨2,0x34a0325,0x110210001110,[.raw 2 0x35f7f57 8 0x134020137020c04]⟩,⟨2,0x15c3952,0x1110010201110,[.raw 2 0x15f7f57 10 0x1340223020c06013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2495.length) := [(60297,0,0),(0x1dcd5,0,1),(0x1db71,0,2),(0x1df45,0,3),(0x1d885,0,4),(0x1d864,0,5),(0x1ddee,0,6),(0x1daf2,0,7),(0x1ddd8,0,8),(0x1dd63,0,9),(0x1dbf2,0,10),(0x1dfe0,0,11),(0x1daae,0,12),(0x24ed410,0,43),(60907,1,1),(0x1dab0,1,2),(0x1db72,1,3),(0x1dbd3,1,4),(0x1db5c,1,5),(0x1daf9,1,6),(0x1db9b,1,7),(0x1db80,1,8),(0x1da74,1,9),(0x1db91,1,10),(0x1dbc4,1,11),(0x1dc0d,1,12),(60791,2,2),(0x1dbda,2,3),(0x1dba6,2,4),(0x1dc60,2,5),(0x1dbd5,2,6),(0x1dab1,2,7),(0x1db8d,2,8),(0x1dbfd,2,9),(0x1db7f,2,10),(0x1db5d,2,11),(0x1dc04,2,12),(60354,3,3),(0x1db34,3,4),(0x1ddbb,3,5),(0x1da0e,3,6),(0x1de11,3,7),(0x1db93,3,8),(0x1d5cb,3,9),(0x1df39,3,10),(0x1d7d5,3,11),(0x1dcaa,3,12),(60550,4,4),(0x1db4e,4,5),(0x1dde3,4,6),(0x1dcad,4,7),(0x1dd96,4,8),(0x1dc4e,4,9),(0x1dc04,4,10),(0x1dadc,4,11),(0x1daf0,4,12),(60778,5,5),(0x1dc3b,5,6),(0x1d9b2,5,7),(0x1dbf6,5,8),(0x1ddc2,5,9),(0x1da55,5,10),(0x1dca1,5,11),(0x1da32,5,12),(60644,6,6),(0x1da95,6,7),(0x1d8ae,6,8),(0x1dc6d,6,9),(0x1d98c,6,10),(0x1daa3,6,11),(0x1db9e,6,12),(60937,7,7),(0x1dbb1,7,8),(0x1dcc9,7,9),(0x1d9c4,7,10),(0x1dc6e,7,11),(0x1db69,7,12),(60761,8,8),(0x1d8d0,8,9),(0x1dbd1,8,10),(0x1da66,8,11),(0x1dbb2,8,12),(61298,9,9),(0x1d895,9,10),(0x1d6b9,9,11),(0x1dbc6,9,12),(61195,10,10),(0x1df59,10,11),(0x1dba4,10,12),(0x1d0ede754,10,36),(0x5713c977,10,56),(60845,11,11),(0x1dc72,11,12),(0x2aca41378,12,12),(0x6e4acff1,12,24),(0xf2e8c1b,12,34),(0x1256bc5b8,12,35),(0xd8097f4d,12,45),(0x17f786a1,12,46),(0x110412ada,12,48),(0x287731cc,12,53),(0x3d54ce2,12,56),(0xe2b1e499,12,58),(0x394ea1ef,13,36),(0x21c06835,13,56),(0x10a85b7c,14,34),(0x915d0e,14,43),(0xdf797d,15,43),(0x10d3094,16,43),(0x15279e,18,43),(0x1d46eb3,19,43),(0x19b73d5,20,22),(0x5c0aa9a,20,24),(0xf9c5868,20,35),(0x4575e2,20,39),(0xd6bac13,20,45),(0xaa08dd,20,48),(0x4bb4e95,20,50),(0xc83fb13,20,54),(0x29a23bb,22,24),(0x53c542,22,29),(0x18867758,22,47),(0x117316b2,22,48),(0x37c41946,22,51),(0x37c3e751,23,34),(0x2a35e08,24,24),(0x15292dcf,24,34),(0x1bf1f79,24,43),(0xb10e7fe,24,50),(0x9a7c0a,25,43),(0x5af3cb,26,43),(0xeeb36a,27,43),(0x33b79b,29,35),(0x135a56c,29,39),(0x4c25b3c,29,54),(0x1d8027,31,43),(0xa51624d,34,36),(0x597c4eb1,34,46),(0x9ddca38b,34,48),(0x5e6e1f24,34,49),(0xab20b31b,34,53),(0x252ed39,34,56),(0x801cdae5,34,58),(0x84a3635,36,38),(0x4fcc20,36,39),(0x37b43dd2,36,44),(0x233a378,39,47),(0x64dac8,39,48),(0x2383b10,39,51),(0x5e7618,42,48),(0x706e0ab,43,48),(0x6287723,43,53),(0x20f7d6b3,44,56),(0x1f7f6db0,45,47),(0x4d35a5d8,45,48),(0x75250c22,47,48),(0x50183c40,47,49),(0x835b7f66,47,54),(0x6363a924,48,56),(0x513a2cfa,49,51),(0x18d9f367,51,54),(0x47b923f,52,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1389e9,![2,-8,1,-16,13,5,5,1,-18,40,-35,-21,1]),(0x2b14d44,![0,2,-2,3,2,-2,-3,4,1,0,-4,-3,0]),(0x654b5,![3,18,-21,25,25,-23,-27,40,12,-1,-40,-26,2]),(95000,![40,-4,-1,-39,12,17,-13,10,-20,-16,3,-23,8]),(0xc3270,![31,12,3,18,-4,-40,-8,5,-13,-20,25,34,25]),(0x168e6c,![10,12,-19,-6,12,12,-9,18,-1,-3,-23,-40,1]),(0xbffc0,![3,-4,-2,-8,1,7,-11,40,15,-4,-29,-37,0]),(0x69d28,![11,-1,-2,28,39,-11,-31,-15,-23,22,-40,7,0]),(0x20dcb0,![40,8,-12,-39,1,-5,1,7,-22,-3,-3,11,0])]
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
theorem conclusion : AffineWireTree.Solves t2495 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2495

namespace W113Vega13.C04.N2496
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2496
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2496.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x1d9452cfa9c4fafb0946cc,0x200100111000,[.raw 2 0x3fdf57f 30 0x1390136013006042a012703261e210a1f1e1a0a160a126a0e1e0d02d415]⟩,⟨2,0x979a2830457183994384c,0x100100211000,[.raw 2 0x37dfd7f 31 0x1390136013006012a0329012703261e210a1f1e1a0a160188150a1202d415]⟩,⟨2,0x1fcbceafa6b4183e97bbb4,0x200100111100,[.raw 2 0x3fdf55f 23 0x1939193832363230192d022b022632224b11012c020c04]⟩,⟨2,0x14e355550b97d5ae5efc94,0x1002100111100,[.raw 2 0x1fdf55f 28 0x2933901962d0b2b06260a1d321c3c180a160a11320e03c215012c02]⟩,⟨2,0x5e78e85ced81fe16db466,0x1200100111100,[.raw 2 0x1fdf55f 30 0x2ac39643602ac35643303903001c82d082b03265a11320f04f115012c02]⟩,⟨2,0x3513687c4a543a23b038c,0x1001200111000,[.raw 2 0x1f7f57f 32 0x13902193614311e30052d012b64240e1f201b08190c150a0f080e040d01871b]⟩,⟨2,0x43d75a950ef717b673756,0x1001100112000,[.raw 2 0x1f5f5ff 8 0x139020136020604]⟩,⟨2,0x1eb11159ea384721dcacc4,0x110201000111,[.raw 2 0x35fdfd5 13 0x1931012b012a19070139020704]⟩,⟨2,0x6d93834c31f3123168a54,0x1001100211000,[.raw 2 0x1f5fd7f 17 0x139021e360530012a0a200a1902151e0d]⟩,⟨2,0x9d04e23a19e66081fdb10,0x112011000011,[.raw 2 0x35f5ff5 28 0x12c0202933901962d0b2b06260a1d321c3c180a160a11320e03c215]⟩,⟨2,0x236beafd4565ee648ef97a,0x210101011001,[.raw 2 0x3dddd7d 25 0x131023239323619334b30012b01270a190a180a16140e3215]⟩,⟨2,0x16ed4a9c60f50b830e9136,0x110101021001,[.raw 2 0x35ddf7d 23 0x131020d2b0129072602ac220a1a3c193c183c0d02c511]⟩,⟨2,0x1138356cf39cf0a45abdf4,0x110001020111,[.raw 2 0x35fdfd5 36 0x1963701963601fa317d307d2f192d112b022601fa230a18460e5a0d02de190139020704]⟩,⟨2,0xb8f47eaed65ff6dc785c,0x2101111000,[.raw 2 0x3fdd57f 6 0x13202013302]⟩,⟨2,0x8790d3a799848c01bc34c,0x110010001211,[.raw 2 0x35f7f75 38 0x1360205a33905bc3705a33005d52f192d3a2b022a1f26141d141902a217141104a60e0bc31b]⟩,⟨2,0xbca574a34f5d8a0dedc4c,0x1110010001211,[.raw 2 0x15f7f75 11 0x135021937012b01261907]⟩,⟨2,0x5ab16bc9e1ac963c7146,0x1112010000111,[.raw 2 0x15f7fd5 6 0x13302013202]⟩,⟨2,0x8844e918d3fce3b9f298,0x1010100121100,[.raw 2 0x1ddf75f 27 0x12f02323832363230052e322c022b021b021a14191418160d6917]⟩,⟨2,0x3c2f33f18df2ad02dd8e,0x1110010201110,[.raw 2 0x15f7f57 10 0x1340223020c06013702]⟩,⟨2,0xd364c7b79c850b8543c32,0x1201110001,[.raw 2 0x3f7d5fd 8 0x137020134020c04]⟩,⟨2,0x2f653579f300d4b5d6d140,0x100200111000,[.raw 2 0x37ff57f 31 0x139013601300614391931142c012b3224021d0a1802170a1502140c0e1e17]⟩,⟨2,0x85e9dd6ab40a093d0fdc2,0x1001201110001,[.raw 2 0x1f7d5fd 8 0x137020c04013402]⟩,⟨2,0xcec5e23a874e58ee1182c,0x1110110001120,[.raw 2 0x15d7f5f 23 0x134020c040a390a370a310a2c012b1423021c06191911]⟩,⟨2,0xf6b0a53d2678f1bc640b4,0x101011200011,[.raw 2 0x3775ff5 38 0x48d3904d83604bf30058a2c182b0d2a012704d8231419141801dc171e125a0e058a1b012f02]⟩,⟨2,0x11a57d4f3dad583ef842c4,0x1001011200111,[.raw 2 0x1f75fd5 33 0x19360b2b062a01fa230a196e170a150a11320e02ac13013901360130012f012c0a]⟩,⟨2,0x64cc6d77ab023387e2224,0x1001010120110,[.raw 2 0x1f777d7 23 0xd2b0129072602ac220a1a3c193c183c0d02c511013102]⟩,⟨2,0x4d21d3230c9f202321800,0x1001101010021,[.raw 2 0x1f5ddfd 25 0x1e39053714310a2c012b1e24061902180a0e14130134022304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2496.length) := [(0x145a3680fb7ddfd8c1ffdc,13,13),(0x469bb9f7ac95a38265b0ac,13,14),(0x4d9c34ed676fbd764954f0,13,18),(0x2c6fe62e1d7e02333e8934,13,31),(0x26550d4f15d3a8860ad58,13,43),(0xd8b4fc18d47f4c1fe3e88,14,14),(0x2c9565f2796c2f48321e6,14,39),(0x1f45fd707fb937bf27e0b8,15,16),(0x154ecf8db5dd0b01a6724,15,43),(0x20ec3d24d5c6f62ce1949c,16,24),(0x1bdd50d868828237dc19c,16,33),(0x11664d6d2bd327a2e6012c,16,45),(0x187f9f06095edf195ef6d0,17,48),(0x31e9eaec3e4177dad36048,17,57),(0xf379b0397c83ea4387818,18,18),(0xb5dd069f985302a252b06,19,43),(0x1afadc08e8b7decc5716b0,20,30),(0x182603737b2ee7b86fb310,21,21),(0x1af9f0662082f3e8de2e8,22,22),(0x1541c3c1d46aec67da20e,23,41),(0x19fdb8233c83945a644c58,23,48),(0x420ec09d8f4ef205fde77c,24,25),(0x33a3856bda2620d4a5420,24,38),(0x16e1beac13063cb14eff6,24,39),(0x9a75431d546982b28ca60,25,26),(0x7ef45fda03297498dc06e,25,41),(0x257143210776ef0e7ad84,25,43),(0x14ff5c2b3fe4e4f25c6c4,26,43),(0x3f2337879ae7bc9e697900,26,57),(0x6bbc0e78fd5c630602e,27,39),(0x123f02c46b96ae561c15f0,28,32),(0x82d963287f9f31a8c6274,29,30),(0xebd2d50e70a5ce0dc03c,30,43),(0xc7e3e363f759f3388b2c,31,38),(0x84969efe129a83f76b5a4,31,43),(0x3b88de6bf7b6688743a6,33,43),(0x25e23df421b703d838aede,33,46),(0x3c8063bad01284ec5c7df6,33,54),(0x18805a2652f71a31870722,36,38),(0x21ec145c5452d351fd27e,36,39),(0x465b1d28f61612c4db8ec,36,42),(0x88b235475664f7b31ee4,38,43),(0x64ec4f285e8d21658ed01,38,44),(0x100947dd416e6a8556fa8,38,48),(0xaa2c38482796484e9d011,38,50),(0xb542c0fd8c2d07048d5d3,38,52),(0x460b7023254c302221aef,38,54),(0x1cfa1bb1094fd2c666934e,38,57),(0x9e216a9f86de07a5f2de,39,43),(0xd66c3d7d455b5966a161d,39,49),(0x2a9bd0dea00fd4e199d64,39,55),(0x611d83b880710c5842c8,41,43),(0x83f7defbbb2581f7b4b76,41,44),(0x1940a57934dd71ab18eb90,41,49),(0xea75a8991c695ed1f8905,41,50),(0x95ec51a1fcf5bf206aa8e,41,54),(0x1f7c38cfdbfccab507b82,41,55),(0x1ce0289618f062acdfe5,42,43),(0xdac5880ae0e01565c1911,42,44),(0xa7c487f25cf6037088998,42,47),(0x7314f7b5a41cbe204e5dc,42,48),(0x177e2882e6fb3e0783d7a,42,50),(0x5d95adce183c8910d29ee,42,57),(0x24898f072897878497dc,43,43)]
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
theorem conclusion : AffineWireTree.Solves t2496 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2496

namespace W113Vega13.C04.N2497
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2497
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2497.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xdaaa2cc22f8c06caf310,0x1110012000111,[.raw 2 0x15f7fd5 35 0x1af3801af3501af3101af30192d062b0126141f1419321701960e320c039019013202]⟩,⟨2,0x1678bd185b9108dc9dc20,0x1112010000111,[.raw 2 0x15f7fd5 6 0x13302013202]⟩,⟨2,0x4de54ab04a3c0014d2a0,0x110010001112,[.raw 2 0x35f7f57 8 0x136020137020c04]⟩,⟨2,0x4949304612e496634430,0x210010001111,[.raw 2 0x3df7f55 12 0x13602013301320130020c08]⟩,⟨2,0x105d4c0ed2b86468be620,0x110010001211,[.raw 2 0x35f7f75 13 0x136021937012b0126320c1909]⟩,⟨2,0x2c04229e56d6b63fb9aa0,0x120101011001,[.raw 2 0x37ddd7d 10 0x1310201380133013206]⟩,⟨2,0x33bb5dfd92b9a39a20f60,0x111021000011,[.raw 2 0x357dff5 21 0x12c021438143514311430012b10180a17020f2d11]⟩,⟨2,0x1621f648ab5b7daad7820,0x1102111000,[.raw 2 0x3f5f57f 35 0x1320201af3801af3501af3101af30192d062b0126141f1419321701960e320c039019]⟩,⟨2,0x2c1b0453efe00fef33090,0x1000120111100,[.raw 2 0x1fdf55f 21 0x1438143514311430012b10180a17020f2d11012c02]⟩,⟨2,0x8e7cb9fb25f1f0d41160,0x101101211001,[.raw 2 0x375dd7d 26 0x19371936372e192c012b161c0c1b0c1a0a182012018715013802]⟩,⟨2,0x93923d5edf2eae4b35b0,0x121101011001,[.raw 2 0x375dd7d 10 0x1330132013106013802]⟩,⟨2,0x92336bcff527b8950930,0x1110210001110,[.raw 2 0x15f7f57 8 0x134020c04013702]⟩,⟨2,0x24d2acb3c1232bdd1320,0x100101211000,[.raw 2 0x37ddd7f 21 0x12e02193832373233012b01291e160a150a0f7d11]⟩,⟨2,0xed146b22a9a8e8d86150,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13302012e02]⟩,⟨2,0x150b02fada5e951b6a660,0x110210001110,[.raw 2 0x35f7f57 8 0x134020137020c04]⟩,⟨2,0x1c7159386c2707092e0,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,0x19ec9538a62882f3370a0,0x1001010120110,[.raw 2 0x1f777d7 21 0xd2b0729012602ac230a1a78183c0d02c50f013102]⟩,⟨2,0x1423344aa23a70704b640,0x1010010201110,[.raw 2 0x1df7f57 33 0x1380135013206693719365033018730192c012b161c0c1b0c1a0a18201201d717]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2497.length) := [(0x136aef0a637fce1ecd770,12,38),(0x3298e3d4cf4a00457fc0,12,41),(0x1698fa74af856bdcb2d04,12,43),(0x275ac15b12c53a3e2f000,13,23),(0x1970cf37beea53159d60,13,25),(0x915b6fe8fba874bfd70,13,41),(0x745e8baa488e2fbb5e12,13,43),(0x5accc001632debbdc0da0,13,53),(0x2a696b6fbf6251c5b6100,14,14),(0x8c5e0176f09d918b8580,14,18),(0x23a306adbe8bc00908f0,14,42),(0xacb0b8fe9d52de48b9ec,14,43),(0x25079cbd6808eb8bf5ff0,14,44),(0x46ddf436b206e51580f4,15,43),(0x9f014453b8366d62b3550,15,49),(0x245a6d44ef5be47d3d6c0,15,52),(0x416fb9f5ef47b00b4ba20,15,53),(0x1fe0626ceff58c63aca90,15,54),(0x3a41811c39be229d9e40,16,24),(0xc02d4cea37c62b9ab6aa,16,43),(0x5eb338e561ef123a33f90,16,47),(0x12a598b1b003b73b40c60,16,54),(0x13fdfa92fd089dcea26e,17,43),(0x1828bbd5e6511691d63b0,17,48),(0x2d438ad8c5667428cef80,18,18),(0xf36e834e9ed0bfd3e10,18,43),(0x598e07413c0e97fb86e80,18,48),(0x804178dbdab3383858600,18,51),(0x62015b5cc2ce76aae9de0,20,24),(0x1098d8b0353f4c83f2f0,21,48),(0x36fb9dc02f7f38c97dfa0,22,44),(0x451d3b1e393111024f040,22,48),(0x4af0aad72ce7d778b870,22,51),(0x8982bab6b3cf10ff9f400,22,54),(0x266cc27ccaf77f6a7f160,23,24),(0x6dad12f8b12d5d41458f0,23,56),(0x2b6d2cd069bfd8fd04c0,24,24),(0x493034e3e906078cd4200,24,25),(0xcb8c17095f8f911eb3120,24,36),(0x632b264ad02408ed3b58,24,43),(0x6fe68b7d3763557f5810,24,47),(0x3bae75d94ce602e3ecd40,25,29),(0x131fe26e83c969fcb7c0,25,41),(0x36e983bdf107e1fa75940,25,51),(0x701819d744831b75be600,26,56),(0x20a67006f1c080691c870,27,49),(0x65f123fb17a2b0bbcac50,28,48),(0x24f6da524d39bd81240a0,29,31),(0x53986d49bf2a9d164a48,29,43),(0x750016d3938da7d6240a0,29,46),(0x2aca59b5faae0a915980,29,54),(0x66e897eaf3552489f8cf0,31,56),(0x8afdfd826f97b9cfcc30,33,54),(0x918465056d74ea03b8b0,34,38),(0x3c9570c96d0f705e4180,35,42),(0xddd5f72504fbb068a890,36,38),(0x169dc1f5637c0c3bb8e2e,36,43),(0x4e9bc3170ccb687ee2a8,38,49),(0x9e704408b1e1d4a6108,38,52),(0x17885fb808f07de88bd0,38,56),(0x1069a7fc9366f4bcb1250,39,44),(0x4280ac59da46415ed5c8,39,50),(0x8b118f9c6e92efdf05c0,39,56),(0x2c039f2b0c9d0a51a948,41,45),(0x171317f5cf0ab9a770b30,41,49),(0x8e726b684d5953ceca10,41,53),(0xea8fef8278833bc9f5a8,41,56),(0xa4100061d7a2b1a631e0,42,44),(0x6a8805f6977a0d1b2980,42,48),(0x1008deba10132611541a8,42,56),(0x20fd079c3e3504183d2,43,43),(0xe6e8990b2f7f6d1c37fd,43,48),(0x12a83124dd162485a7f5,43,52),(0x2564af2b96a0875531b28,52,52)]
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
theorem conclusion : AffineWireTree.Solves t2497 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2497

namespace W113Vega13.C04.N2498
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2498
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2498.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x4eaa6,0x110101021001,[.raw 2 0x35ddf7d 23 0x131020d2b0129072602ac220a1a3c193c183c0d02c511]⟩,⟨2,0x201d3,0x1112010000111,[.raw 2 0x15f7fd5 6 0x13302013202]⟩,⟨2,23969,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13502013202]⟩,⟨2,0x4118f,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02012f02]⟩,⟨2,44434,0x201101110000,[.raw 2 0x3f5d5ff 8 0x130020904013502]⟩,⟨2,0x1ced0,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,40949,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,51777,0x110210001110,[.raw 2 0x35f7f57 10 0x134020136012d012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2498.length) := [(7218,0,0),(15308,0,1),(15022,0,2),(15510,0,3),(14993,0,4),(14463,0,5),(16308,0,6),(14736,0,7),(16043,0,8),(15451,0,9),(16198,0,10),(16065,0,11),(15360,0,12),(7002,1,1),(15776,1,2),(15812,1,3),(15217,1,4),(15656,1,5),(15243,1,6),(14830,1,7),(14799,1,8),(15505,1,9),(15444,1,10),(15533,1,11),(15196,1,12),(7244,2,2),(16102,2,3),(16608,2,4),(14596,2,5),(14808,2,6),(15742,2,7),(15213,2,8),(14832,2,9),(14928,2,10),(14766,2,11),(15144,2,12),(7398,3,3),(14928,3,4),(15579,3,5),(14753,3,6),(15432,3,7),(14895,3,8),(15202,3,9),(14644,3,10),(14848,3,11),(15162,3,12),(0xa1560,3,47),(7113,4,4),(15339,4,5),(15558,4,6),(14622,4,7),(15193,4,8),(15470,4,9),(15419,4,10),(15621,4,11),(15110,4,12),(7182,5,5),(16162,5,6),(15058,5,7),(16126,5,8),(15237,5,9),(16030,5,10),(15824,5,11),(15430,5,12),(7294,6,6),(15864,6,7),(14869,6,8),(15169,6,9),(14775,6,10),(14688,6,11),(15379,6,12),(64438,6,34),(7481,7,7),(15615,7,8),(15688,7,9),(15612,7,10),(15868,7,11),(15376,7,12),(0x218b49,7,34),(7488,8,8),(15398,8,9),(14896,8,10),(15023,8,11),(15412,8,12),(7633,9,9),(15068,9,10),(15125,9,11),(15378,9,12),(7545,10,10),(14855,10,11),(15354,10,12),(0x344d5f,10,36),(0x1cad79,10,49),(7374,11,11),(15354,11,12),(7663,12,12),(0x6950c,12,14),(0x4621d,12,35),(26786,12,43),(0x2684b7,12,48),(0x3ec56c,12,49),(0x5620c,12,53),(0x1d036,13,18),(0x203cc,13,22),(0xa24c2,13,36),(0x88268,13,45),(19016,13,53),(3837,14,43),(0x4a455,14,54),(23215,15,43),(0x70b3c,15,53),(23679,16,43),(20683,17,43),(0x71a88,17,53),(0x597e7,18,47),(0x1f731,18,48),(10748,18,51),(0x71c48,18,54),(30689,19,43),(94561,20,48),(0x359c1,22,24),(0x9e3b1,22,51),(0x278ec,22,52),(0x6169b,22,53),(0x11c2af,23,34),(8241,23,43),(0x860ec,23,54),(0x2f0f5,24,36),(10194,24,43),(77629,24,53),(0x145f22,24,54),(20131,25,43),(10973,25,52),(87693,25,54),(0x1d145,26,53),(4345,29,39),(0x5bd7a,29,44),(0x1d3f6,31,34),(0x1e69f2,34,35),(0xa6c9b,34,36),(5968,34,39),(0x497e5a,34,46),(0x49c9a,34,50),(0x1e8542,34,53),(0xddff9,35,36),(0x1d3448,35,49),(0x391f1d,35,54),(0x187c9,36,38),(0x3ca72c,36,47),(0x26954,36,51),(6346,39,49),(1950,42,43),(7255,43,45),(49688,43,48),(6718,43,53),(0x13f99e,44,49),(0x145845,44,51),(0x1e5be4,44,54),(0x619ed,45,47),(0xf6b9e,45,48),(0x3dd17,46,51),(0x24bcf6,46,54),(0x55f86,47,53),(0x1d76ce,48,49),(0x1beb2e,48,51),(0x980c9,48,52),(0xb876b,49,52),(0xd0de1,50,52),(70457,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(131,![5,36,-38,7,40,-17,-20,34,4,-13,-23,-25,0]),(874,![23,6,-4,-32,6,-10,20,-12,-21,1,-15,8,40]),(1715,![12,-12,12,-25,-25,25,16,-40,-8,-7,39,14,0]),(71429,![0,1,-1,-3,-3,0,1,4,3,0,2,-3,0]),(644,![39,-12,5,-18,1,40,-30,15,-26,-1,-23,-21,0])]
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
theorem conclusion : AffineWireTree.Solves t2498 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2498

namespace W113Vega13.C04.N2499
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2499
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2499.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x4695b,0x110101021001,[.raw 2 0x35ddf7d 23 0x131020d2b0129072602ac220a1a3c193c183c0d02c511]⟩,⟨2,0x1bb57,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,58693,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,0x391de,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02012f02]⟩,⟨2,96884,0x2101110000,[.raw 2 0x3fdd5ff 8 0x135020133020304]⟩,⟨2,62804,0x1110210001111,[.raw 2 0x15f7f55 10 0x1330224020306013502]⟩,⟨2,61305,0x110210001110,[.raw 2 0x35f7f57 12 0x134020135012d012c020c08]⟩,⟨2,21048,0x110210001111,[.raw 2 0x35f7f55 12 0x134012d012c060135020c04]⟩,⟨2,62707,0x1112010000111,[.raw 2 0x15f7fd5 6 0x13302013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2499.length) := [(1711,0,0),(3052,0,1),(2328,0,2),(1443,0,3),(2958,0,4),(2760,0,5),(2119,0,6),(2118,0,7),(1845,0,8),(2468,0,9),(2202,0,10),(3498,0,11),(2441,0,12),(1501,1,1),(2910,1,2),(1965,1,3),(1984,1,4),(2836,1,5),(2294,1,6),(2748,1,7),(2598,1,8),(2522,1,9),(2900,1,10),(2918,1,11),(2960,1,12),(1408,2,2),(1297,2,3),(1912,2,4),(2555,2,5),(3589,2,6),(2228,2,7),(2752,2,8),(3284,2,9),(2048,2,10),(2850,2,11),(2087,2,12),(1247,3,3),(3461,3,4),(2004,3,5),(4623,3,6),(1841,3,7),(2886,3,8),(3837,3,9),(1545,3,10),(2487,3,11),(1403,3,12),(29694,3,13),(0x38d552,3,34),(0x3117c3,3,47),(0xf48cf,3,52),(0x8cf81,3,53),(1570,4,4),(2764,4,5),(2117,4,6),(2832,4,7),(2596,4,8),(2335,4,9),(2994,4,10),(2822,4,11),(3164,4,12),(1285,5,5),(2580,5,6),(2270,5,7),(2301,5,8),(2592,5,9),(2207,5,10),(2848,5,11),(2278,5,12),(764,6,6),(3556,6,7),(3028,6,8),(1735,6,9),(3495,6,10),(1403,6,11),(3513,6,12),(999,7,7),(2625,7,8),(3047,7,9),(2182,7,10),(2324,7,11),(1551,7,12),(0x5bd195,7,34),(1462,8,8),(2696,8,9),(2422,8,10),(1773,8,11),(2087,8,12),(941,9,9),(3264,9,10),(1970,9,11),(3201,9,12),(722,10,10),(2676,10,11),(1571,10,12),(0x92989,10,49),(1744,11,11),(0x25adc8,11,12),(790,12,12),(0x1720d6,12,14),(0xdb5f7,12,18),(0x197ce7,12,24),(0xb8f75,12,26),(0x909aca,12,35),(0x29c3e2,12,44),(0x1249a5,12,46),(0x2f1c87,12,48),(0x3256b0,12,49),(59964,13,22),(0xa040f,13,36),(0xae860,13,45),(0x38d9a,14,34),(23238,14,43),(42164,15,36),(25808,15,43),(38496,16,43),(6157,17,43),(32503,18,35),(8854,18,43),(0x95aa8,18,47),(0x30ebb,18,48),(10219,19,43),(0x59d60,20,48),(0x3ce50,22,24),(16939,22,44),(0xa881a,22,51),(36377,23,34),(67282,24,24),(23931,24,36),(4621,24,43),(0x1a1c0,24,50),(0x3dafd,24,53),(14831,25,34),(4367,25,43),(33001,25,52),(25173,26,43),(0x6242b,29,44),(26328,29,48),(0x28c52,31,34),(0x46801,31,53),(0x153bbf,34,35),(0x97cd5,34,44),(0x30bb47,34,46),(5274,35,43),(0x3ba426,35,49),(0xffd35,35,52),(52672,36,38),(0x551146,36,47),(0x132ab2,36,51),(0x7ba7b,36,52),(2109,39,44),(1769,42,43),(26662,43,45),(33688,43,48),(0xa0a6b,44,49),(0x125ad4,44,51),(0x5fefe,44,53),(0x17850b,45,48),(0x171d99,46,51),(0x72737,46,52),(0x18e89d,46,53),(0x136c29,48,49),(0x31926,48,51),(0xb0e2f,49,51),(0x13ff77,49,52),(49410,50,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(119,![1,32,-31,12,40,-18,-21,21,-4,-3,-24,-3,1]),(8,![40,7,-3,-30,2,16,-27,-9,-21,-12,6,35,12]),(56080,![1,-2,2,-2,-2,1,1,-4,0,-1,4,1,-1]),(1072,![13,-16,16,-17,-19,15,13,-39,-5,-7,40,12,-6]),(716,![5,0,-6,-33,-21,9,3,33,28,-2,17,-40,-20]),(3630,![11,-8,0,-14,7,40,-20,-9,-15,5,-23,-13,4]),(2441,![12,-5,21,36,-12,10,-40,22,3,-27,30,-9,33])]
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
theorem conclusion : AffineWireTree.Solves t2499 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2499

namespace W113Vega13.C04.N2501
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2501
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2501.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x62970c588583a0ca,0x110101021001,[.raw 2 0x35ddf7d 23 0x131020d2b0129072602ac220a1a3c193c183c0d02c511]⟩,⟨2,0x5ac61cd8063f0860,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02012f02]⟩,⟨2,0x31a2234a74c934c4,0x111012000011,[.raw 2 0x3577ff5 15 0x12c021934012b012632243203190b]⟩,⟨2,0x34444a9cc0fdc954,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,0x1f99836d40fdbc88,0x100101211000,[.raw 2 0x37ddd7f 38 0x12e0201963401963301962f01fa2c062b012901fa2402ac220a1b321846163c15320703db1b]⟩,⟨2,0x2882ffb9ecb3f118,0x1101211000,[.raw 2 0x3f5dd7f 10 0x1320201330224022306]⟩,⟨2,0xa924bfad6710f20,0x100101210000,[.raw 2 0x37dddff 25 0x13002012a0329012703261e210a1f1e1a0192160a1202d413]⟩,⟨2,0x35354317227f3f1e,0x110110201110,[.raw 2 0x35d7f57 31 0x46324b2c032b0196221e1f041e021d021c021a021820101e0f01a019013402]⟩,⟨2,0x29e18047f1324a82,0x110112001110,[.raw 2 0x35d7f57 13 0x1931012b012732071909013402]⟩,⟨2,0x26655f5d1cd602a4,0x1112010000111,[.raw 2 0x15f7fd5 6 0x13302013202]⟩,⟨2,0x77665c5517f91c34,0x101001020011,[.raw 2 0x377dff5 8 0x13502012f020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2501.length) := [(0x19b277d6500eb1eb8,3,34),(0xe2715f6b5ffffbee,3,53),(0x8489bcab207ca8bc,12,15),(0x6278b026b2b6648,12,16),(0x78e59a5741bfd218,12,17),(0x20621e0efece1517c,12,18),(0x570b3c6d83bca34fc,12,46),(0x3771b3a36b6fbd2ce,12,48),(0x1ee038b47b40213ca,12,53),(0x2a434a03de8966b2,13,51),(0x2360ec0df915b4a,13,53),(0x5c9a8974bacc43e,14,43),(0xe5cce45c328b8640,14,47),(0x469241168d804c2,15,43),(0x9b8b7ceb043ca6b6,15,45),(0x180ea513ebec3f93c,16,34),(0x143fd6ca09004620,16,43),(0x7d539da6e2a7dbc,16,48),(0x20d5f4e41fea554cc,16,49),(0x17628b668c0766856,16,51),(0xf04df0cdc2cc366,18,43),(0x52d6f0fa63536592,18,49),(0x5dc9fb7043b2a04e,18,52),(0x42dbd90026280c8,19,43),(0x1161e83d4a36d4a8,20,24),(0x184376ffcd4ed6a4,21,24),(0x39180026cfe57fbc,22,24),(0x5d846b55762d4e5c,22,51),(0xa2aa296e773ef254,23,44),(0x63c124ec86ef085a,23,52),(0x40eff6532541d300,24,24),(0xfc7e1782d756ecc,24,31),(0x17395e085447b7bcc,24,36),(0xac887d9cfeff5f2,24,43),(0xe1b4a1183fe3109a,24,44),(0xed7afac22c59b79c,24,50),(0x8c17f9b2cb45c1dc,24,52),(0x9c756b0aff807b40,25,34),(0x22eca445474fafc,25,43),(0x3ed370ef59fabe20,25,53),(0x38a54edc32490da,26,43),(0x105cadc6bc518b148,28,36),(0x3630134725090476,28,49),(0x52429ac97522e64c,29,31),(0xbaff91648e296cd0,29,44),(0x1390894fa9b652562,29,52),(0xdf9e1495976d03c,31,34),(0xaf34c2a1adba91e,31,43),(0x176af506e030a06ca,31,47),(0x97ee20462832fb26,31,51),(0x1146b42a399648ffc,32,49),(0x2a2d92d6869a41190,34,35),(0x2bf912081426144c8,34,36),(0x66b80722179be2bda,34,46),(0x3328348b3eca937aa,35,51),(0x3686d50d9c5fcf3a,36,38),(0x5cea12d6c13b80b38,36,44),(0xbb37fe89e73afcec,36,51),(0xe61759c2ab251212,36,52),(0xdf3a607935f09a,39,39),(0x14055e898c0abf7,39,43),(0x22747043bffdef26,39,48),(0x15d42ad1ca05b23d,39,49),(0x19d3bd4d2aa3b5d,42,43),(0x24ba2867c1d28847,42,52),(0x29b11d388a9845bc,43,48),(0x3bbba5f364685c73,43,53),(0x221eb8bc83faced3b,44,44),(0x1c997cc1c54fc63a5,45,47),(0xede899ae4f74bdf5,45,48),(0x13bd0df6471667a02,46,48),(0xb219bb400581f7e6,46,49),(0x467379ef48e13efb,47,48),(0x38290d462792b1823,48,49),(0xd800ae6e1ea6a04a,48,52),(0x261dbecc2f7028d6b,49,51),(0x179005baf164e3d24,49,53),(0x893988087ab18aaa,50,50),(0x2bde1f22ca2f79c8,52,52),(0x119c63b1ffc63b6ad,53,53)]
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
theorem conclusion : AffineWireTree.Solves t2501 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2501

namespace W113Vega13.C04.N2502
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2502
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2502.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x5c10dc8e3907caef0,0x110101021001,[.raw 2 0x35ddf7d 23 0x131020d2b0129072602ac220a1a3c193c183c0d02c511]⟩,⟨2,0x6386eea1242247700,0x111012000011,[.raw 2 0x3577ff5 29 0x12c024b354b3464314b2e192d0a2b012704260a191e1701960c01af17]⟩,⟨2,0x19dd88a22ba706c80,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02012f02]⟩,⟨2,0x3d12a0b5d1e5dc980,0x1101211000,[.raw 2 0x3f5dd7f 10 0x1320201330224022306]⟩,⟨2,0x250c69baec025c6e0,0x1110210000111,[.raw 2 0x15f7fd5 8 0x133022404013202]⟩,⟨2,0xcc0ca73468932098,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,0x4acdd399a14c14bb8,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0x2297e133b1f80e690,0x110112001110,[.raw 2 0x35d7f57 30 0x7d3519327d317d2e7d2c0b2b05270126461f32180a103c0d02ac19013402]⟩,⟨2,0x192480c1192444950,0x110110201110,[.raw 2 0x35d7f57 31 0x46324b2c032b0196221e1f041e021d021c021a021820101e0f01a019013402]⟩,⟨2,0x230b1cfadae6c5600,0x1112010000111,[.raw 2 0x15f7fd5 6 0x13302013202]⟩,⟨2,0x19368e02397584b0,0x100101210000,[.raw 2 0x37dddff 25 0x13002012a0329012703261e210a1f1e1a0192160a1202d413]⟩,⟨2,0x1f59275e3bcded740,0x101001210011,[.raw 2 0x377ddf5 25 0x2d302d2c022b50230e1d041c121a02131012020d5a15013502]⟩,⟨2,0x19f2e6b8e30210040,0x1010110201100,[.raw 2 0x1dd7f5f 25 0x135022d302d2c022b50230e1d041c121a02131012020d5a15]⟩,⟨2,0x1fe674eab614ceb50,0x101001010211,[.raw 2 0x377ddf5 25 0xa3405330f3105300f2c012b021a041802110a0b0f15013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2502.length) := [(0x113cc4d91648ae7960,3,16),(0x3bfce0882240907a0,3,18),(0xc53ff905f412e7580,3,24),(0x4ba27449af4e2450,3,46),(0x1b01614ea0e68b7bf0,11,12),(0xe378a2bb8308ca490,12,15),(0x18de8136732eecc110,12,18),(0x6a6ac4219727582ef0,12,46),(0x2118c4e4a6769bfa0,12,52),(0x55eb20d43a8039a80,13,26),(0xf4794e90380f9a1c0,13,36),(0x114d1a9547ac376de0,13,45),(0x2cfbacc51c256ed30,13,51),(0x495ddbbaa2772d08,14,43),(0x3f255191877023232,14,49),(0xb1a5d5bc6e9ea7ca0,14,52),(0xcd5bc6a3a0c8957c0,16,34),(0x16e7d9c284bc529dc,16,43),(0x1ceed44448f56c040,16,46),(0x1f45f654eeaa1ddbea,16,49),(0x1c556db55f7d86dbe0,16,51),(0x17b70b43663986e86,17,43),(0xa7dc7acceeb16cf36,17,49),(0xa154e23818a91e00,18,38),(0x11ab48a76a29b94ca,18,43),(0x7ef5470b82d385120,18,46),(0x33082ba232258e476,18,49),(0x1ef5ec334265137640,18,52),(0x325bc36ac0efb9f70,22,48),(0x7d868267a9290c330,22,51),(0x8396d33ff85d539c,23,43),(0x14c592ea5958b085c0,24,36),(0x10e6e8553f1cf29988,24,44),(0x137d9fb0c168aa31a0,24,50),(0x7868ef1370e24ec50,24,52),(0x565243dbd3e519b0,24,53),(0x5a670cc148fb4410,25,43),(0x7c8c11f15343388e0,26,34),(0xa0e955aa29d313920,29,31),(0x8f7eae71084b23880,29,44),(0xc4f57ab9323b31ae0,29,48),(0xd7a9f84572a61242,29,49),(0x11bf087a41ef701730,29,52),(0xf68b16796abfb34c0,31,34),(0x27ea80ab0ec774f4,31,43),(0x3465577ff0a9a5d24,31,49),(0x88a8cac1cda864db4,32,49),(0x7ee042f7f77562aa,33,43),(0x1510a0406975032520,34,36),(0x638b35f57296be2b20,34,45),(0xa1563940deb3f0cc20,34,46),(0x5ba0129106cf2ad260,35,36),(0x1accbbe6264a0968d0,35,51),(0x1895973be8bc96f70,36,38),(0x214829bccbd728a620,36,52),(0x774600916b55b8b,38,43),(0x2c44a8cf1c169d8,39,39),(0x130b2b010e0e080,39,43),(0x1f8ccaf1ecdb2c390,39,48),(0xc9310a70bb943c1c,39,49),(0x4294fcfa756f8cb0,39,52),(0x5291392d93c0e170,39,53),(0xe9543ab4221e7c8,42,43),(0x1135035e35709e41,42,49),(0xd628a42061dedd0,42,52),(0x50742cde2526ecf2,43,45),(0x14471994c4cbd33d0,43,48),(0x35b32982f21cf5cb40,44,44),(0x17671263bfc5adc720,45,51),(0x79cdb2c26e75b7cc8,47,48),(0x23525c5e310de60bea,48,49),(0x1953f683aca6150740,48,52),(0x15c163b89540ad2f0,48,53),(0x3077a3b426cd279ad1,49,49),(0x26990a4ead6c7c33f,49,51),(0x7db02feab5ab74ac8,50,50),(0xc3b50418c109cd2c0,50,53),(0x2aff89c7bdd08993d8,53,53)]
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
theorem conclusion : AffineWireTree.Solves t2502 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2502

namespace W113Vega13.C04.N2505
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2505
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2505.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x511db,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0x42ccf,0x110101021001,[.raw 2 0x35ddf7d 23 0x131020d2b0129072602ac220a1a3c193c183c0d02c511]⟩,⟨2,0x30b14,0x111012000011,[.raw 2 0x3577ff5 24 0x12c0202ac3302932d062b052706263c0e320d320c02ac11]⟩,⟨2,15290,0x1111012000011,[.raw 2 0x1577ff5 25 0x12c020c043c33192d142c012b0c20021b021a0a180c0e3c13]⟩,⟨2,0x1feb4,0x100101210000,[.raw 2 0x37dddff 25 0x13002012a0329012703261e210a1f1e1a0192160a1202d413]⟩,⟨2,48661,0x110102011001,[.raw 2 0x35dfd7d 21 0x1310219331930012b01270a190a180a16140e3211]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2505.length) := [(4453,0,0),(8986,0,1),(8896,0,2),(9172,0,3),(9311,0,4),(8923,0,5),(8884,0,6),(8959,0,7),(8813,0,8),(8712,0,9),(8935,0,10),(8981,0,11),(9129,0,12),(0x477e84,0,34),(5166,1,1),(9471,1,2),(8069,1,3),(8709,1,4),(8682,1,5),(8683,1,6),(9414,1,7),(8930,1,8),(9042,1,9),(8595,1,10),(8776,1,11),(8898,1,12),(5136,2,2),(7967,2,3),(7721,2,4),(9382,2,5),(9385,2,6),(8464,2,7),(8910,2,8),(9188,2,9),(9184,2,10),(9061,2,11),(9124,2,12),(4832,3,3),(9222,3,4),(9005,3,5),(8939,3,6),(9397,3,7),(9665,3,8),(9607,3,9),(9158,3,10),(9005,3,11),(8529,3,12),(0x3a6fa4,3,34),(0x3725c4,3,36),(0x1a84b7,3,53),(5023,4,4),(8839,4,5),(8993,4,6),(9415,4,7),(8754,4,8),(8573,4,9),(8714,4,10),(9109,4,11),(9406,4,12),(0x14822f,4,36),(0x2ea85,4,51),(4612,5,5),(9266,5,6),(8400,5,7),(8651,5,8),(8693,5,9),(9161,5,10),(9102,5,11),(9270,5,12),(4651,6,6),(8354,6,7),(8565,6,8),(8566,6,9),(9044,6,10),(9123,6,11),(9406,6,12),(4872,7,7),(9346,7,8),(9228,7,9),(8843,7,10),(8736,7,11),(8404,7,12),(4845,8,8),(9659,8,9),(9165,8,10),(8785,8,11),(8039,8,12),(4789,9,9),(9225,9,10),(8752,9,11),(8069,9,12),(4583,10,10),(8975,10,11),(8828,10,12),(0x28d5e1,10,36),(4527,11,11),(9188,11,12),(5008,12,12),(0x47181,12,13),(0xb3f6c,12,14),(0x904bb,12,17),(0x100d09,12,26),(0x2fc420,12,35),(22978,12,38),(0x6fd75b,12,45),(0x25decd,12,48),(0x2315be,12,49),(0x10e785,12,53),(24807,13,42),(0x95d2f,13,45),(0xfb2c9,13,52),(0x413e5,14,47),(0x27af4,14,48),(47071,14,53),(61453,15,36),(5730,15,42),(0x18f57,15,45),(0xb2ffb,15,51),(36805,15,52),(33310,16,43),(0x22257,16,45),(13520,17,43),(50643,17,51),(33165,18,43),(23148,19,43),(0xa7991,19,51),(99437,20,22),(0x8a17f,20,36),(0x1ef4e,20,52),(0x4c23c,22,24),(12978,22,29),(17838,22,47),(42079,22,49),(0x41e75,23,24),(71784,23,51),(29837,24,24),(0xb8d9f,24,36),(59265,24,43),(0xf6c34,24,44),(0x75451,24,51),(0xe3e97,24,52),(8992,25,43),(19541,25,44),(0x337b9,29,44),(0x90fd0,29,51),(56770,29,52),(50461,30,52),(0xabcee,31,34),(17040,31,43),(0xb7b65,31,53),(23427,32,51),(0x6dfa8,32,52),(0x1d0d0,33,51),(0x2d53f7,34,36),(0x3309e6,34,45),(0x77323,34,49),(0x16feb2,34,52),(0x39d9d,36,38),(0x1b532,36,43),(0x673d3d,36,44),(38749,38,52),(276,42,43),(3885,42,44),(43097,42,48),(456,43,43),(31750,43,45),(0x18dfbe,45,47),(0x1cd216,45,48),(0x7b9de,45,51),(0xe8ce2,47,51),(0xa399f,48,51),(0x70cb9,48,52),(0x76aba,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1509,![6,26,-30,-2,40,-20,-16,25,-12,-18,-20,-5,7]),(2275,![22,-13,7,-40,12,11,6,0,-4,35,-37,-16,-13]),(32,![5,-9,7,-19,9,17,21,-25,-32,-30,-3,10,40])]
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
theorem conclusion : AffineWireTree.Solves t2505 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2505

namespace W113Vega13.C04.N2506
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2506
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2506.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3c57d0dc261fef1ce546,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,0x9a63e57265e46adda2100,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0x4711e3c6c60de95ddb290,0x102111100,[.raw 2 0x3fdf55f 25 0x3c33192d142c012b0c20021b021a0a180c0e3c13012c020c04]⟩,⟨2,0xa63198a0186228f5e8a4,0x210101011001,[.raw 2 0x3dddd7d 37 0x1310203a93503c23403a93003c22c122b022a012606a022141a01a0180a0f02ca0e06eb19]⟩,⟨2,0x8fbc88f02bfdde97de246,0x110101012001,[.raw 2 0x35dddfd 30 0x1310202ac3501963401963201962c062b01270a1a3c183c163c0e03db15]⟩,⟨2,0x63b4117afab1f10fc481e,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02012f02]⟩,⟨2,0x3c38cf0160279b467f50e,0x111101010021,[.raw 2 0x355ddfd 24 0x329012702261e21661d0a1b141a0a160a12029813013502]⟩,⟨2,0x301f9b0591670b661c124,0x1111012000111,[.raw 2 0x1577fd5 27 0x12a0329012703261e210a1f1e1a0a160a1201880e02d415013302]⟩,⟨2,0x56600d942c51e6524b672,0x101101210001,[.raw 2 0x375ddfd 16 0x130012d012c0209080135012f012c06]⟩,⟨2,0x3feb0d66d5ae5515c6902,0x1111010200111,[.raw 2 0x1577fd5 25 0x12b012a012901d222141c141a0a100a0f3e0e019b13013302]⟩,⟨2,0x6eaa13c0842ae4ddd4c2,0x1111010020111,[.raw 2 0x1577fd5 23 0x1931012b3222021d021a0a18020f0c0e0a0d1e13013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2506.length) := [(0x4a12d236abcec3e7a461a,10,42),(0x4b2cd4d1541864e058564,12,13),(0x435d5deaabb8416caae88,12,25),(0x1f93011dda15affc47758,13,13),(0x471aca28064b22cf1385c,13,25),(0x1fbb75d2b2f72654bb4e8,13,29),(0x1d8c16bcf450a544a4323c,13,36),(0x2865df79167889437d6e36,13,45),(0x20222a83fdc07f0e1f020c,13,52),(0xaeb81079ad03523934cec,14,14),(0x148745f26998f848b178,14,42),(0x69729e9a00c2b9666ccd0,15,34),(0x251dd02594475d17e060e0,15,36),(0x87d495fae44a59733cc6,15,43),(0xc0263ae84b44bd6d5d312,15,49),(0x1ffcdc9ba0671ef492a93c,16,34),(0x1622c190fd33957a7b16c,16,43),(0x2996f4d8772cbf3de5280,16,49),(0xd7905c8edab5cffbe06a,17,43),(0x4e84733a8ee1995073a16,17,48),(0x44e920c25e96a4378beca,17,51),(0x4402a98b8b255d688ee44,17,52),(0x14f63424975b0028afd786,18,45),(0x143e52dc073dee142c7b80,18,48),(0xb546292cc4baa46e8046,19,43),(0x434df3a2975968502533e,19,49),(0xb9cde2dcc6ab3483a9738,20,24),(0x4dd57ac5a7037a9fbc5c,20,51),(0x214b833e53b3bc56c52f4,20,53),(0x268c06a1b04c5860513a0,21,48),(0x4b22b60bc9cab4a7b7f8c,22,36),(0xa9d2355e205528282dd68,22,53),(0x28225acf13d4955a07034,23,24),(0xa1b4866e40efd83a07240,23,29),(0x7ba6e091a901ffd37bbfc,24,25),(0xec56f9a47f51a2c2498,24,39),(0x7f90a17d0118f2db97f6,24,43),(0x614a69b19c5956b861cd0,24,44),(0xae71dd5ed368200bad886,24,51),(0x40276afc4d84e96d35776,24,53),(0xaf70ed828cd551515204,25,51),(0x28a38c8e1cd9c9ae83c48,26,36),(0x8c4cdaa2eb3d805cece1c,26,45),(0x2d100cb3664bf98144e6,26,48),(0x80c1ffe0aa9f3c3a01fca,26,52),(0xb9352a918ecc8f58a1ab6,27,44),(0x7d890fff995c361a6b178,28,36),(0x165b34a4c77980b9c572c,28,48),(0x180b6adbab0c02056b0d0,28,49),(0xec84d36ab7e9f9f7ad32,29,43),(0x225cfbca4de8ea804ecc3a,29,44),(0x1afd784942b785d2c1f29c,29,51),(0xee08d053039ecaeeae29c,29,53),(0x2a46732e692b1516ed22,31,43),(0x165cf329e17d7b6321cbea,32,45),(0x144a2ef572048f242bdfc,32,48),(0x4965cc9153bd874394a28,32,49),(0x4e290762753cb9c8d704a,32,52),(0x1ab35c748b761ea521ac64,33,49),(0x4d4f6ea16fadd703fbb04,33,52),(0x26fc066f534b8d27b9d746,35,45),(0x6dcaa1b5719e6deca853a,36,38),(0x243e9a6af7cc60749580c,36,41),(0x40d6f337c0f15716a4b3e,36,43),(0x17e34b66f78f91bb55d,38,42),(0x1f7428afba7714462e0cf,38,51),(0x11e11f44483a17776220c,38,52),(0xd10b21350ab27962b1cd,39,47),(0x96157d8e616f72c0b3c7,39,51),(0xb505517ee8830ca131a,41,43),(0x12597cd5f85788a1d806c,41,49),(0xbbc323a3d605a39b115,42,43),(0xd9f9729df259e5604030,42,47),(0x18e160661be0e0c386c1b,42,48),(0x2e604630eb91d45eb5cf6,42,49),(0x402f8631bee784039b5,43,43),(0xb05aa8fbc4c88f89b4ef,43,48),(0x1ca5cfc1592926193f6b40,45,45),(0x224b76b55c8a8f2489efb1,45,48),(0x379ef6a59068e0a31d90a3,47,53),(0xa0598dfd68b0706d33866,52,53)]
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
theorem conclusion : AffineWireTree.Solves t2506 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2506

namespace W113Vega13.C04.N2508
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2508
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2508.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x2d12eaf9a29de13de0,0x1101102111000,[.raw 2 0x175f57f 30 0x4b3519331931192f192e04270126322214181e120a0d640c019619013402]⟩,⟨2,0x16d9ed8c7c6f4ffc9680,0x1102111000,[.raw 2 0x3f5f57f 10 0x132020134020c020b06]⟩,⟨2,0x4a7b3a07f655fc79d10,0x1001102111000,[.raw 2 0x1f5f57f 10 0x132020c040134020b04]⟩,⟨2,0xfd973b6516c1e9fd5fa,0x111012000011,[.raw 2 0x3577ff5 24 0x12c0202ac3302932d062b052706263c0e320d320c02ac11]⟩,⟨2,0x38dd470f229410811f4,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,0xe507fc81e5af957b746,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0xb92940f10587cf97164,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02012f02]⟩,⟨2,0x3b4bb1251a6c51f69fc,0x110101021001,[.raw 2 0x35ddf7d 23 0x131020d2b0129072602ac220a1a3c193c183c0d02c511]⟩,⟨2,0x1c44f8175e97bd369506,0x110012000111,[.raw 2 0x35f7fd5 10 0x134020b040132020c04]⟩,⟨2,0x3cd4a0ef27fd949574e,0x1110012000111,[.raw 2 0x15f7fd5 10 0x134020c020b06013202]⟩,⟨2,0x16ca8b5788320322bb0,0x1101001020011,[.raw 2 0x177dff5 31 0x135020c043c343c333231282f5f2c022b64220220061d2c1806161c0f7319]⟩,⟨2,0x55d83f1c498ab850d82,0x101101211000,[.raw 2 0x375dd7f 12 0x132020b0401340222020c06]⟩,⟨2,0x11ab317e8bd3f7e50aba,0x1101001010021,[.raw 2 0x177ddfd 35 0x135020c044b34553341314b2c032b01a022061f021d021a1a1824141a10060f01a51b]⟩,⟨2,0x4d6c343b300b8dc4cc4,0x101001020011,[.raw 2 0x377dff5 34 0x135020196343733323101962f02290a24121a2c18121704162614640f160d03951b]⟩,⟨2,0x14eadae9c2cb689139b6,0x110102011001,[.raw 2 0x35dfd7d 21 0x1310219331930012b01270a190a180a16140e3211]⟩,⟨2,0xe81a93208c96cd0486a,0x101001010021,[.raw 2 0x377ddfd 29 0x13502193414330531192f012b282402190a17081614141e10080d7819]⟩,⟨2,0x15cc7e4c1aa6260de862,0x1010110101120,[.raw 2 0x1dd775f 29 0x193414330531192f012b282402190a17081614141e10080d7819013502]⟩,⟨2,0x3c60ac75973f87b8c,0x1010110121100,[.raw 2 0x1dd775f 34 0x196343733323101962f02290a24121a2c18121704162614640f160d03951b013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2508.length) := [(0x24248a29a11bec8d4154,12,18),(0x6a65d40f96d19559176,12,43),(0x1fa77527043639128e38,13,14),(0xeff0cd38aeeccd9deb8,13,24),(0x596e8ca6de5205e79de4,13,45),(0x6d3f36576472cd490a96,13,53),(0x1ce355d915ca04b9824c,14,14),(0x1eed3dfdd1fe2d61415e,14,48),(0x253609c12ad02bcf2f14,15,34),(0x659d1f5e56c45685e930,15,36),(0x10d1232a2f10c694c7a,15,43),(0x2eca3dcc55c61503edf8,15,45),(0x52289cf7e43c0804ba4,16,16),(0x634be7aac48f36313dc,16,34),(0x289b95852c57d858e9a,16,43),(0x64825dbb0f62cabbc696,16,49),(0x6535dfb7a2574c8b24b4,17,34),(0x647fa29181fa0601abe,17,43),(0x1ae00aae489dac11e8a6,17,48),(0x13e2e81fc9e4d9453874,18,18),(0x15c4e908116ddce36ecc,18,29),(0x10a19a8bac7eb282656c,18,34),(0x8b357d710e018639dcfe,18,47),(0x7f41cf6fc24696670274,18,51),(0x2e710a8822aab14de80,20,20),(0x1223d6a38e3c992cc1bc,20,22),(0x1ebee122d94d1a19c2c,20,39),(0x4456124e1adb96e03d64,20,51),(0x15704fdfe6de5f03454c,21,24),(0xa735a18dadf5690512c,22,22),(0xfa9c78f9f2611fab52c,22,24),(0x85c7eb18b97e0699b594,22,36),(0x451779494e6be1b3bd24,23,34),(0x1ce29aeb0728eb82adc,24,26),(0x707068579bab4b9fcf8,24,27),(0x473b68ca226bf726634,24,30),(0x1949e0a9687b7443194,24,38),(0xdd68c9758bc0e7db10,24,41),(0x1328c39e14e97d72ad8,24,43),(0x23db09fc293b117ae32c,24,44),(0x11fda94c633d5a74ed70,24,52),(0x45b1dc1e3b5d11ea20f4,26,34),(0x658b7aa6f6cfd4c8d054,27,52),(0xc753c835b592fb19f2,29,43),(0x4a6f7af97baec5d7df02,29,44),(0x4308f87118cb60590408,29,51),(0x23ab2b92561c3890ee30,29,52),(0xa3a4de8d04ab60f8d26,29,53),(0x19acb10d7752c2817a34,30,34),(0x95e28d9119ef3ed0b57c,31,34),(0xe9b2d3f70f51b20b740,31,36),(0x498e5667f05f33c6fe80,31,49),(0xe043f26df2374d0a6c6,32,49),(0x1177c0117f16cedd176,34,38),(0xd0aba20a3668f1d7c30,34,42),(0xbca350e2f083cbb9d6,36,38),(0x7de324d93eb77308886,36,43),(0x1654fb01b5557be523,38,43),(0xc71ae833bacdb02ce2,38,48),(0x9e52c94b1b6003decef,38,49),(0x30e0a395c2a3edaab0,39,42),(0x58111613b6695f6949e,39,49),(0x29681ee134abeb6f1,39,51),(0x1b4f2c6a5cadfdb159,42,42),(0x51590ff2afb1be53df,42,43),(0x168d37e3c4e4683afe5,42,48),(0xc19a811e38d23de3c3,42,50),(0x204a6142d9d9c856ed4,42,51),(0x1e20491e8c70e00cd6,43,43),(0x1d6903c25ea48f4c7e6,43,48),(0x5844f93723d25f068ce,43,49),(0x1373eee93940b2577958,44,52),(0x8f9837bd0d76fbfeac5d,45,53),(0x1af6783e567c95744e6c,53,53)]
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
theorem conclusion : AffineWireTree.Solves t2508 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2508

namespace W113Vega13.C04.N2509
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2509
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2509.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x31c50c1e08f1b0d8de4,0x102111100,[.raw 2 0x3fdf55f 21 0x14341433012b0a200818021708122d0f012c020c04]⟩,⟨2,0x76beab3107a03df064e,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0x2a10b30194ebd56677a,0x101101210000,[.raw 2 0x375ddff 14 0x13002090401340222020c020308]⟩,⟨2,0x161de66bd46ce0f93c4,0x1102111000,[.raw 2 0x3f5f57f 10 0x132020134020c020b06]⟩,⟨2,0x82882a212d89816a034,0x111012000011,[.raw 2 0x3577ff5 24 0x12c0202ac3302932d062b052706263c0e320d320c02ac11]⟩,⟨2,0x59a908087b53707829c,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02012f02]⟩,⟨2,0x91a0f61c5c1df234182,0x110101021001,[.raw 2 0x35ddf7d 23 0x131020d2b0129072602ac220a1a3c193c183c0d02c511]⟩,⟨2,0x483f55b5d4e955c5b6a,0x101101211000,[.raw 2 0x375dd7f 12 0x132020b0401340222020c06]⟩,⟨2,0x346abd4655b9e26c22a,0x110012000111,[.raw 2 0x35f7fd5 10 0x134020b040132020c04]⟩,⟨2,0x5da0e5371cc531b9fcc,0x1110012000111,[.raw 2 0x15f7fd5 10 0x134020c020b06013202]⟩,⟨2,0x2cd15e71db9fb031a8e,0x110102011001,[.raw 2 0x35dfd7d 21 0x1310219331930012b01270a190a180a16140e3211]⟩,⟨2,0x40a38996e70d5b2e8fc,0x1111010200111,[.raw 2 0x1577fd5 25 0x12b012a012901d222141c141a0a100a0f3e0e019b13013302]⟩,⟨2,0x78ca1fb70c65b4a41ce,0x1010110201100,[.raw 2 0x1dd7f5f 25 0x135022d302d2c022b50230e1d041c121a02131012020d5a15]⟩,⟨2,0xed3412ba9841602872,0x101001210011,[.raw 2 0x377ddf5 25 0x2d302d2c022b50230e1d041c121a02131012020d5a15013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2509.length) := [(0xa30c3916f260268f6e98,3,3),(0x1010485d7e95e8c4756c,3,13),(0x4d28f9dddbc1384d8fb4,12,13),(0x920f313388c3c07deac,12,17),(0x377710ddaea075018fa4,12,18),(0x3dad7ec95123c7937bcc,12,26),(0x10812376d47c66b92a48,13,24),(0x183604f05fd31090e44,13,26),(0x4c8415fe28ac28a9554c,13,36),(0x219227a6e6b573cb454e,13,44),(0x1f87eabff25c6ee3d3de,13,45),(0x594b1429c6da4b63514,14,14),(0x81d9d9019a970643288,14,36),(0xd3c6fbcdbf3571bc7bc,14,48),(0x2c821c1b5baebc1c6040,15,34),(0x15686b249a27f9c0de6,15,43),(0x267f8ee9b08f8d5c2f6a,15,49),(0x223d3cff02586f27c2b0,16,34),(0x28418c214aa3c5a637c,16,43),(0x2ba38900ffbdd09bf776,16,49),(0x7b1491e8bf67436f76,17,43),(0x279ae0fcf7b6af44108,17,48),(0x6d9afc9d993dae92f54,18,18),(0x23156ae6fef119ce5368,18,47),(0x2e07d3004f09e1f561ce,18,48),(0xbf12d951544706727d8,18,50),(0x24f2f31ff840ef1f704,19,43),(0x42145f524a33f281b28,20,24),(0xc4136662c801cb3b66,20,43),(0xb845c7ce373c1ba0e10,22,24),(0xc6d8ae044f5ba969c5c,22,34),(0x147003cd7be3d0e0d974,22,36),(0x1e7e32a5335a2f4c2b66,22,44),(0x74ce8fcfe638e1aaa3e,22,51),(0x164e9df40db102d0a04,23,24),(0x3b0d3bcba3fec5009990,23,34),(0x7997ed6ee231031322,23,43),(0x4319f1c8dfa8f4c4718,24,24),(0x5e0ce5093e05c7213e0,24,25),(0x12d6b4da62ecf3f3140,24,29),(0x23add0b9c201079c5434,24,36),(0x9e34fe67d0449b769a,24,43),(0x240353d83acd8796abbc,24,44),(0x2dc7679d89089c4b74ae,24,51),(0x27d4d395f97a54844580,26,34),(0xd12744cd7f6ce5aaa14,29,31),(0x1952d83d92cc0912f4,29,42),(0x485cb123b5b95288e682,29,44),(0xef6b163fef1a7857f2a,29,45),(0x7e37b6c7b543af3d7c,29,48),(0x3cfc440ac5d19d44b576,29,51),(0xf29576f5efc583fa8ec,29,53),(0x15805b26812d8bf81f78,31,34),(0x2807fe0dc42c13274e,32,43),(0x9756b742f97f265b11c,33,34),(0x1a6a38027ad0240de2,33,43),(0x122ae457b24bf4b2438,34,41),(0x2575ef5f213c7030640e,34,45),(0xa58e1fe3b7fdf313d98c,35,36),(0x2b8c61d3b470a0af160,36,38),(0x597118ccbc7c62331f8,36,47),(0x27c5eb66d91d208507a4,36,52),(0x3aab1b88e61b4b52da,38,43),(0xee41b59cceec3880ae,38,53),(0x1784691052794c41433,39,48),(0xd60d86d35b08286d6e,39,49),(0x2a15c86e487574c46,42,43),(0x65578b34121abdc19,43,43),(0x426027bd36e91212179,43,45),(0x18e83cb4a161f9cb950a,44,52),(0xe0b6993eac188e73993,45,52),(0x1d1e6aa4a02d34fe1c89,47,48),(0x3177bd4e0daa8e046f82,47,49),(0x12c2396010a83eccf046,48,48),(0xbe66c6269975e55946e,48,53),(0xc4f525134453fea35dc,50,51),(0xd91cc8a47b2af7dbeba,52,52),(0x7f938988bb683d2007d9,53,53)]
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
theorem conclusion : AffineWireTree.Solves t2509 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2509

namespace W113Vega13.C04
open QuadraticCertificate FlatCases
theorem solve2509 : AffineWireTree.Solves t2509 goal := N2509.conclusion
theorem solve2508 : AffineWireTree.Solves t2508 goal := N2508.conclusion
theorem solve2507 : AffineWireTree.Solves t2507 goal := AffineWireTree.combine t2507 l2507 goal solve2508 solve2509
theorem solve2506 : AffineWireTree.Solves t2506 goal := N2506.conclusion
theorem solve2505 : AffineWireTree.Solves t2505 goal := N2505.conclusion
theorem solve2504 : AffineWireTree.Solves t2504 goal := AffineWireTree.combine t2504 l2504 goal solve2505 solve2506
theorem solve2503 : AffineWireTree.Solves t2503 goal := AffineWireTree.combine t2503 l2503 goal solve2504 solve2507
theorem solve2502 : AffineWireTree.Solves t2502 goal := N2502.conclusion
theorem solve2501 : AffineWireTree.Solves t2501 goal := N2501.conclusion
theorem solve2500 : AffineWireTree.Solves t2500 goal := AffineWireTree.combine t2500 l2500 goal solve2501 solve2502
theorem solve2499 : AffineWireTree.Solves t2499 goal := N2499.conclusion
theorem solve2498 : AffineWireTree.Solves t2498 goal := N2498.conclusion
theorem solve2497 : AffineWireTree.Solves t2497 goal := N2497.conclusion
theorem solve2496 : AffineWireTree.Solves t2496 goal := N2496.conclusion
theorem solve2495 : AffineWireTree.Solves t2495 goal := N2495.conclusion
theorem solve2494 : AffineWireTree.Solves t2494 goal := N2494.conclusion
theorem solve2493 : AffineWireTree.Solves t2493 goal := AffineWireTree.combine t2493 l2493 goal solve2494 solve2495
theorem solve2492 : AffineWireTree.Solves t2492 goal := AffineWireTree.combine t2492 l2492 goal solve2493 solve2496
theorem solve2491 : AffineWireTree.Solves t2491 goal := AffineWireTree.combine t2491 l2491 goal solve2492 solve2497
theorem solve2490 : AffineWireTree.Solves t2490 goal := N2490.conclusion
theorem solve2489 : AffineWireTree.Solves t2489 goal := AffineWireTree.combine t2489 l2489 goal solve2490 solve2491
theorem solve2488 : AffineWireTree.Solves t2488 goal := AffineWireTree.combine t2488 l2488 goal solve2489 solve2498
theorem solve2487 : AffineWireTree.Solves t2487 goal := AffineWireTree.combine t2487 l2487 goal solve2488 solve2499
theorem solve2486 : AffineWireTree.Solves t2486 goal := AffineWireTree.combine t2486 l2486 goal solve2487 solve2500
theorem solve2485 : AffineWireTree.Solves t2485 goal := AffineWireTree.combine t2485 l2485 goal solve2486 solve2503
theorem solve2484 : AffineWireTree.Solves t2484 goal := N2484.conclusion
theorem solve2483 : AffineWireTree.Solves t2483 goal := N2483.conclusion
theorem solve2482 : AffineWireTree.Solves t2482 goal := N2482.conclusion
theorem solve2481 : AffineWireTree.Solves t2481 goal := N2481.conclusion
theorem solve2480 : AffineWireTree.Solves t2480 goal := AffineWireTree.combine t2480 l2480 goal solve2481 solve2482
theorem solve2479 : AffineWireTree.Solves t2479 goal := AffineWireTree.combine t2479 l2479 goal solve2480 solve2483
theorem solve2478 : AffineWireTree.Solves t2478 goal := AffineWireTree.combine t2478 l2478 goal solve2479 solve2484
theorem solve2477 : AffineWireTree.Solves t2477 goal := AffineWireTree.combine t2477 l2477 goal solve2478 solve2485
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
    have v1793 : Valid t1793 x := by
      refine push_valid 38 t1792 ⟨l1792, false⟩ x v1792 ?_
      change 0 ≤ evalLinear l1792 x
      rw [e1792]
      exact hpos 4413 (by decide)
    have e1793 : evalLinear l1793 x = signedMass w 5767 := eval_mask w 5767 l1793 (by decide +kernel)
    have v2281 : Valid t2281 x := by
      refine push_valid 38 t1793 ⟨negLinear l1793, true⟩ x v1793 ?_
      change 0 < evalLinear (negLinear l1793) x
      rw [evalLinear_neg, e1793]
      exact neg_pos.mpr (hneg 5767 (by decide))
    have e2281 : evalLinear l2281 x = signedMass w 5436 := eval_mask w 5436 l2281 (by decide +kernel)
    have v2282 : Valid t2282 x := by
      refine push_valid 38 t2281 ⟨l2281, false⟩ x v2281 ?_
      change 0 ≤ evalLinear l2281 x
      rw [e2281]
      exact hpos 5436 (by decide)
    have e2282 : evalLinear l2282 x = signedMass w 5775 := eval_mask w 5775 l2282 (by decide +kernel)
    have v2476 : Valid t2476 x := by
      refine push_valid 38 t2282 ⟨negLinear l2282, true⟩ x v2282 ?_
      change 0 < evalLinear (negLinear l2282) x
      rw [evalLinear_neg, e2282]
      exact neg_pos.mpr (hneg 5775 (by decide))
    have e2476 : evalLinear l2476 x = signedMass w 3417 := eval_mask w 3417 l2476 (by decide +kernel)
    have v2477 : Valid t2477 x := by
      refine push_valid 38 t2476 ⟨l2476, false⟩ x v2476 ?_
      change 0 ≤ evalLinear l2476 x
      rw [e2476]
      exact hpos 3417 (by decide)
    exact solve2477 x (fun j => hw.nonneg _) (weights_mass w hw) v2477
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1.H3 := W113Vega13.PhysicalCase.solution
