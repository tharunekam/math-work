import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
def t1212 := AffineClosure.negative t0 l0
def l1212 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t1213 := AffineClosure.positive t1212 l1212
def l1213 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t1214 := AffineClosure.positive t1213 l1213
def l1214 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t1784 := AffineClosure.negative t1214 l1214
def l1784 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t1785 := AffineClosure.positive t1784 l1784
def l1785 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t1883 := AffineClosure.negative t1785 l1785
def l1883 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t1884 := AffineClosure.positive t1883 l1883
def l1884 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t1885 := AffineClosure.positive t1884 l1884
def t1886 := AffineClosure.negative t1884 l1884
def l1886 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t1887 := AffineClosure.positive t1886 l1886
def l1887 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t1888 := AffineClosure.positive t1887 l1887
def l1888 : Linear 13 := ![1,1,-1,1,1,-1,-1,-1,-1,-1,1,1,-1]
def t1889 := AffineClosure.positive t1888 l1888
def t1890 := AffineClosure.negative t1888 l1888
def l1890 : Linear 13 := ![-1,1,-1,1,-1,1,-1,-1,1,1,1,1,-1]
def t1891 := AffineClosure.positive t1890 l1890
def l1891 : Linear 13 := ![-1,-1,-1,-1,1,1,-1,1,-1,-1,-1,1,1]
def t1892 := AffineClosure.positive t1891 l1891
def l1892 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,1]
def t1893 := AffineClosure.positive t1892 l1892
def l1893 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t1894 := AffineClosure.positive t1893 l1893
def t1895 := AffineClosure.negative t1893 l1893
def l1895 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t1896 := AffineClosure.positive t1895 l1895
def t1897 := AffineClosure.negative t1895 l1895
def t1898 := AffineClosure.negative t1892 l1892
def t1899 := AffineClosure.negative t1891 l1891
def l1899 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,-1]
def t1900 := AffineClosure.positive t1899 l1899
def l1900 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t1901 := AffineClosure.positive t1900 l1900
def t1902 := AffineClosure.negative t1900 l1900
def t1903 := AffineClosure.negative t1899 l1899
def t1904 := AffineClosure.negative t1890 l1890
def l1904 : Linear 13 := ![-1,-1,1,-1,1,-1,-1,-1,1,1,1,1,-1]
def t1905 := AffineClosure.positive t1904 l1904
def l1905 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t1906 := AffineClosure.positive t1905 l1905
def t1907 := AffineClosure.negative t1905 l1905
def t1908 := AffineClosure.negative t1904 l1904
def t1909 := AffineClosure.negative t1887 l1887
def l1909 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,1,1,1,-1]
def t1910 := AffineClosure.positive t1909 l1909
def t1911 := AffineClosure.negative t1909 l1909
def l1911 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1912 := AffineClosure.positive t1911 l1911
def l1912 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t1913 := AffineClosure.positive t1912 l1912
def t1914 := AffineClosure.negative t1912 l1912
def t1915 := AffineClosure.negative t1911 l1911
def t1916 := AffineClosure.negative t1886 l1886
def t1917 := AffineClosure.negative t1883 l1883
def l1917 : Linear 13 := ![-1,1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t1918 := AffineClosure.positive t1917 l1917
def l1918 : Linear 13 := ![-1,-1,-1,-1,1,1,1,1,-1,1,-1,-1,1]
def t1919 := AffineClosure.positive t1918 l1918
def l1919 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,-1,-1]
def t1920 := AffineClosure.positive t1919 l1919
def l1920 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,1,-1,-1,1]
def t1921 := AffineClosure.positive t1920 l1920
def l1921 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1922 := AffineClosure.positive t1921 l1921
def t1923 := AffineClosure.negative t1921 l1921
def l1923 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,1,-1,-1,-1]
def t1924 := AffineClosure.positive t1923 l1923
def l1924 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,1,-1,-1,1]
def t1925 := AffineClosure.positive t1924 l1924
def t1926 := AffineClosure.negative t1924 l1924
def l1926 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t1927 := AffineClosure.positive t1926 l1926
def t1928 := AffineClosure.negative t1926 l1926
def t1929 := AffineClosure.negative t1923 l1923
def l1929 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t1930 := AffineClosure.positive t1929 l1929
def t1931 := AffineClosure.negative t1929 l1929
def t1932 := AffineClosure.negative t1920 l1920
def t1933 := AffineClosure.negative t1919 l1919
def l1933 : Linear 13 := ![-1,1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t1934 := AffineClosure.positive t1933 l1933
def l1934 : Linear 13 := ![-1,-1,-1,1,1,-1,-1,1,1,1,1,-1,1]
def t1935 := AffineClosure.positive t1934 l1934
def l1935 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t1936 := AffineClosure.positive t1935 l1935
def t1937 := AffineClosure.negative t1935 l1935
def t1938 := AffineClosure.negative t1934 l1934
def l1938 : Linear 13 := ![-1,-1,-1,-1,1,1,-1,-1,1,1,-1,1,1]
def t1939 := AffineClosure.positive t1938 l1938
def l1939 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t1940 := AffineClosure.positive t1939 l1939
def t1941 := AffineClosure.negative t1939 l1939
def l1941 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,1,-1,1,-1]
def t1942 := AffineClosure.positive t1941 l1941
def t1943 := AffineClosure.negative t1941 l1941
def t1944 := AffineClosure.negative t1938 l1938
def l1944 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t1945 := AffineClosure.positive t1944 l1944
def l1945 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,1,1,-1]
def t1946 := AffineClosure.positive t1945 l1945
def t1947 := AffineClosure.negative t1945 l1945
def t1948 := AffineClosure.negative t1944 l1944
def l1948 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,1,-1,-1,-1]
def t1949 := AffineClosure.positive t1948 l1948
def t1950 := AffineClosure.negative t1948 l1948
def l1950 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1951 := AffineClosure.positive t1950 l1950
def t1952 := AffineClosure.negative t1950 l1950
def l1952 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,-1,-1,1,1]
def t1953 := AffineClosure.positive t1952 l1952
def l1953 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,1,-1]
def t1954 := AffineClosure.positive t1953 l1953
def t1955 := AffineClosure.negative t1953 l1953
def l1955 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t1956 := AffineClosure.positive t1955 l1955
def t1957 := AffineClosure.negative t1955 l1955
def t1958 := AffineClosure.negative t1952 l1952
def t1959 := AffineClosure.negative t1933 l1933
def l1959 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t1960 := AffineClosure.positive t1959 l1959
def t1961 := AffineClosure.negative t1959 l1959
def l1961 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t1962 := AffineClosure.positive t1961 l1961
def t1963 := AffineClosure.negative t1961 l1961
def t1964 := AffineClosure.negative t1918 l1918
def l1964 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t1965 := AffineClosure.positive t1964 l1964
def l1965 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t1966 := AffineClosure.positive t1965 l1965
def t1967 := AffineClosure.negative t1965 l1965
def t1968 := AffineClosure.negative t1964 l1964
def l1968 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t1969 := AffineClosure.positive t1968 l1968
def t1970 := AffineClosure.negative t1968 l1968
def l1970 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,1,-1,-1,1]
def t1971 := AffineClosure.positive t1970 l1970
def t1972 := AffineClosure.negative t1970 l1970
def t1973 := AffineClosure.negative t1917 l1917
def l1973 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t1974 := AffineClosure.positive t1973 l1973
def l1974 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,-1]
def t1975 := AffineClosure.positive t1974 l1974
def l1975 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,1]
def t1976 := AffineClosure.positive t1975 l1975
def l1976 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t1977 := AffineClosure.positive t1976 l1976
def l1977 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t1978 := AffineClosure.positive t1977 l1977
def t1979 := AffineClosure.negative t1977 l1977
def t1980 := AffineClosure.negative t1976 l1976
def t1981 := AffineClosure.negative t1975 l1975
def l1981 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,1,-1,-1,-1]
def t1982 := AffineClosure.positive t1981 l1981
def t1983 := AffineClosure.negative t1981 l1981
def l1983 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t1984 := AffineClosure.positive t1983 l1983
def t1985 := AffineClosure.negative t1983 l1983
def t1986 := AffineClosure.negative t1974 l1974
def l1986 : Linear 13 := ![1,-1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t1987 := AffineClosure.positive t1986 l1986
def l1987 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t1988 := AffineClosure.positive t1987 l1987
def t1989 := AffineClosure.negative t1987 l1987
def l1989 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,-1,1]
def t1990 := AffineClosure.positive t1989 l1989
def l1990 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1991 := AffineClosure.positive t1990 l1990
def t1992 := AffineClosure.negative t1990 l1990
def l1992 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t1993 := AffineClosure.positive t1992 l1992
def l1993 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,1]
def t1994 := AffineClosure.positive t1993 l1993
def l1994 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t1995 := AffineClosure.positive t1994 l1994
def t1996 := AffineClosure.negative t1994 l1994
def t1997 := AffineClosure.negative t1993 l1993
def t1998 := AffineClosure.negative t1992 l1992
def l1998 : Linear 13 := ![1,-1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t1999 := AffineClosure.positive t1998 l1998
def l1999 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,1,1,1,-1]
def t2000 := AffineClosure.positive t1999 l1999
def t2001 := AffineClosure.negative t1999 l1999
def l2001 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t2002 := AffineClosure.positive t2001 l2001
def t2003 := AffineClosure.negative t2001 l2001
def t2004 := AffineClosure.negative t1998 l1998
def t2005 := AffineClosure.negative t1989 l1989
def t2006 := AffineClosure.negative t1986 l1986
def t2007 := AffineClosure.negative t1973 l1973
def l2007 : Linear 13 := ![-1,1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t2008 := AffineClosure.positive t2007 l2007
def t2009 := AffineClosure.negative t2007 l2007
def l2009 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,1,-1,-1,-1,1]
def t2010 := AffineClosure.positive t2009 l2009
def t2011 := AffineClosure.negative t2009 l2009
end W113Vega13.C08

namespace W113Vega13.C08.N1885
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1885
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1885.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x32004cfccf1c89258,0x2001100111000,[.raw 2 0x3f5f57f 25 0x133020a310530192f142d012b2824041f02121e0e020d3715]⟩,⟨2,0x15511640ebd56198,0x1001100211000,[.raw 2 0x1f5fd7f 29 0x13302492b262a0dd623142005e41e141a0a160a1202e80e140d0ea115]⟩,⟨2,0x2d5e2cc2702cc23c8,0x200101111000,[.raw 2 0x3fdd57f 34 0x12f0203f43303f432192e152b012807e822141d0a1a0a180a16141005800e08b319]⟩,⟨2,0x33cfd098c2817822,0x100101211000,[.raw 2 0x37ddd7f 29 0x12f0202c5310d2b182a0926642301821d5a1a2818028416140e07cf15]⟩,⟨2,0xde3f496995607c62,0x110211000111,[.raw 2 0x35f5fd5 29 0x1932082b022a012602de240a210a1f461e461b0a19460e039017013302]⟩,⟨2,0x6e0990c6b1d94ac4,0x2110011000111,[.raw 2 0x35f5fd5 25 0xa310530192f142d012b2824041f02121e0e020d3715013302]⟩,⟨2,0x73c8327c162d62d8,0x1011010200111,[.raw 2 0x1d77fd5 29 0x2c5310d2b182a0926642301821d5a1a2818028416140e07cf15012f02]⟩,⟨2,0x58c3b70ca69d702,0x110010200111,[.raw 2 0x35f7fd5 15 0x1932012b012a322319090133020604]⟩,⟨2,0x6c43fd11a64fe880,0x1201001110001,[.raw 2 0x1f7d5fd 28 0x3f43303f42f152b0b2a04a6230a120a1102ac0e0a0d04a613013202]⟩,⟨2,0x58c3b70ca69d702,0x1101001210001,[.raw 2 0x177ddfd 28 0x3f43303f42f152b0b2a04a6230a120a1102ac0e0a0d04a613012702]⟩,⟨2,0x54822cdcb075219c,0x1010010020111,[.raw 2 0x1df7fd5 25 0x19330f322331022b0421041f04180a0e040d1e062315012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1885.length) := [(0x556ad09c2a841dc82,3,13),(0xe6a7fdaacb659d6a8,3,16),(0x14913a7e90708ed6e,3,19),(0x5e3ba3fe726dd3c4,3,41),(0x3b3e08af3f32e1c24,6,17),(0x1f74d9208badfe490,6,19),(0x1320e561ed9841180,13,14),(0x3a260b5d9f4d4988,13,32),(0x5b6704b7bb0ea5e4,13,33),(0x591f71ef31c6dbcf,13,43),(0x194b1a8e543474965,13,45),(0x44b6330f496cb0944,14,14),(0x9e3c58953dabeec8,14,26),(0x7560cafb54575fd0,14,32),(0x1c0302096c610bcc,14,38),(0x1b4813327f56d1f,14,43),(0x6d70b4aeb08550ec,15,51),(0x5b6704b7bb0ea5e4,17,17),(0xb3fe74a26e99b5f0,17,29),(0x4027ef39ec384ea6,17,43),(0x50ee0df7a3fd3b930,17,44),(0x2baf18510f1d9d13c,17,45),(0x854584f110ff8466,17,50),(0x3eab1169d117a46bc,17,51),(0x484a3ed30d068fde,18,43),(0x5ef45653d46d3c,19,43),(0x1135ef05ac41886fc,19,44),(0x43eeeb0a34343034b,19,45),(0x428de7be04953180,20,43),(0x75b8e611720acde9,20,49),(0x118a71231aff6e38,21,25),(0x28498c813ae44c9c,21,29),(0x25b02c9fd36f3b256,21,49),(0x101cf1a3cf6d6082,21,50),(0x18c3d44e1ef9a498,23,43),(0x266e69a3e4fd696c,23,47),(0xd701404377ae2558,24,24),(0x41f79c6f70431600,24,25),(0x8e546e93df9a3a0c,24,29),(0x2155b2296cfb8bbae,24,49),(0x1033df3859ce6544,25,26),(0xbab4c14ab5a1ea9c,25,27),(0xf1d67404a081f588,25,29),(0x759dbc55c848045c,25,33),(0x19ec985a294a3ba,25,38),(0x119393f8572887ca,25,41),(0x10529f68281bfb20,25,42),(0x5e18f7f8e45c348c,26,29),(0x2a7ce6281e9c431f,26,43),(0x1e0442bdb352dcfa,26,45),(0x5465a98a77526b7d5,26,49),(0x40b0d1adaaa5e0676,26,50),(0xe7bc3c6697013b30,27,29),(0x3565f8e8279137336,27,49),(0x2b5ddc533fcc560f,28,43),(0x6e039633ffd3594c,29,29),(0xb863b72e22e93a30,29,32),(0x44d8d99c8443464,29,33),(0x12b2fef2f00458e6,29,38),(0x2af088731f6ac0a4,29,42),(0x218f73beb75146d,29,43),(0x2d2f6b61d1a204a1,30,43),(0x1696dfc53feee73d,30,49),(0x102ea254c0681505,31,43),(0x34b1413135a9f73a0,32,49),(0x266e69a3e4fd696c,32,50),(0x22a85915f709d72d,33,43),(0x10fbbc6349a927122,33,47),(0x24ad136eb2e9cd6e1,33,49),(0x70a2c8bc88a0c6ba8,33,50),(0x1345d6493a136b1a,35,40),(0x35f8ca50b7f2c3fc,38,47),(0x36d0f0ad1b37d9c4,38,49),(0x461c94891071cf1f,38,50),(0x7370a4050dfe8c7,38,51),(0x56a98275a17ce7a61,39,39),(0x8a6d1d2f04c808b9,39,40),(0x168fd4625392e30e,41,51),(0xbcabd279271ccfdd,42,47),(0x7a4066098cd26868,42,50),(0xc180c38c68756ff2,42,51)]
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
theorem conclusion : AffineWireTree.Solves t1885 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1885

namespace W113Vega13.C08.N1889
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1889
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1889.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x30b7c58,0x1001100111200,[.raw 2 0x1f5f57f 8 0x130020904013302]⟩,⟨2,0x14e4b8e4,0x110011000211,[.raw 2 0x35f5ff5 8 0x133020130020904]⟩,⟨2,0x540cd12,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020133020904]⟩,⟨2,0xd49b821,0x101101211001,[.raw 2 0x375dd7d 23 0x3a92c0b2b062a3c1f0a1c0a1a32163c1203c211013102]⟩,⟨2,0x595dcac,0x100101211000,[.raw 2 0x37ddd7f 29 0x12f0202c5310d2b182a0926642301821d5a1a2818028416140e07cf15]⟩,⟨2,0x20b9a32,0x1001110120100,[.raw 2 0x1f577df 21 0x1931192f012b012a0a1d1e180a0e320f0136020604]⟩,⟨2,0x26d9a49,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x4e6161a,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0xb93cd1,0x1011010200111,[.raw 2 0x1d77fd5 29 0x2c5310d2b182a0926642301821d5a1a2818028416140e07cf15012f02]⟩,⟨2,0x171ab80,0x110001021011,[.raw 2 0x35fdf75 21 0x1360206041931192f012b012a0a1d1e180a0e320f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1889.length) := [(0xb3721,0,0),(0x1675a0,0,1),(0x167287,0,2),(0x167577,0,3),(0x167a27,0,4),(0x16789a,0,5),(0x167032,0,6),(0x167026,0,7),(0x1678d1,0,8),(0x1679bd,0,9),(0x167605,0,10),(0x16754b,0,11),(0x1677fb,0,12),(0xb37e9,1,1),(0x167649,1,2),(0x1677f1,1,3),(0x167525,1,4),(0x16745e,1,5),(0x1676d8,1,6),(0x167412,1,7),(0x1677fd,1,8),(0x167312,1,9),(0x167269,1,10),(0x167bd3,1,11),(0x16721f,1,12),(0xb39ff,2,2),(0x167742,2,3),(0x16776a,2,4),(0x167669,2,5),(0x1673c1,2,6),(0x167446,2,7),(0x167608,2,8),(0x167757,2,9),(0x16761d,2,10),(0x167373,2,11),(0x16761e,2,12),(0xb39e2,3,3),(0x1671f0,3,4),(0x167516,3,5),(0x167647,3,6),(0x167807,3,7),(0x16745d,3,8),(0x1673a4,3,9),(0x1676e0,3,10),(0x1673bc,3,11),(0x491250b9,3,12),(0x17086be0,3,25),(0x9d93bb2f,3,37),(0x274de92,3,40),(0x3ce92e5,3,43),(0x16272a3c,3,47),(0xcfd6a2b0,3,49),(0x285798fe,3,53),(0x4ad7223e,3,54),(0xb377c,4,4),(0x1673dc,4,5),(0x167aa7,4,6),(0x167a90,4,7),(0x167539,4,8),(0x167232,4,9),(0x1675c9,4,10),(0x16779f,4,11),(0x167315,4,12),(0xb3a09,5,5),(0x16777c,5,6),(0x16776a,5,7),(0x16748b,5,8),(0x167307,5,9),(0x167491,5,10),(0x1675f9,5,11),(0x1673b7,5,12),(0xb37ed,6,6),(0x167084,6,7),(0x167586,6,8),(0x16791a,6,9),(0x1675d3,6,10),(0x1672db,6,11),(0xcae5fc7,6,12),(0x626a62f8,6,18),(0xd4c21ea9,6,36),(0x47e408b3,6,52),(0xb3714,7,7),(0x16753c,7,8),(0x167a7b,7,9),(0x1673e0,7,10),(0x1676cc,7,11),(0x167a1f,7,12),(0xb3808,8,8),(0x1677be,8,9),(0x1675eb,8,10),(0x167277,8,11),(0x16794a,8,12),(0xb369e,9,9),(0x167467,9,10),(0x16776d,9,11),(0x166e58,9,12),(0x39dcdeed,9,23),(0xed2cf,9,40),(0x44a57ac,9,54),(0xb39a8,10,10),(0x1678f8,10,11),(0x167422,10,12),(0xb365f,11,11),(0x1677da,11,12),(0xb36ef,12,12),(0x220c3743,12,25),(0x427a602c,12,47),(0x3df8aec5,12,52),(0x3185602,13,22),(0x261a7b1,13,48),(0x27cd446,13,52),(0xf5fbbb,14,25),(0x13fdd725,14,29),(0x3558ede6,14,36),(0x11e43563,14,48),(0x11433c35,14,52),(0xc34d4d3,14,54),(0x2c15ed8,17,54),(0x10b67ba,18,43),(0x1d034545,18,47),(0x1cd069dd,18,54),(0x6f092e,20,25),(0xa11adb,20,43),(0xb914fb9,20,47),(0x1fdcd8d4,20,49),(0x1a60c283,20,53),(0x8ef68d,22,43),(0xcd93401,22,53),(0x26631e2b,23,53),(0x3fd73006,24,48),(0x61897b9,24,54),(0x448f19,25,29),(0x32492a,25,40),(0x1bf1cb7,25,43),(0x10698f1d,25,48),(0x37b2915,25,50),(0x9e795,29,29),(0xc1ce379,29,35),(0xefd5ed,29,43),(0x3a0aaea6,29,47),(0x8c7f0c9,29,49),(0x247dfc8d,29,51),(0x1ae33d9f,29,53),(0x2e5489f,29,54),(0x2ae756b8,31,54),(0x9711818,36,44),(0x68440908,36,47),(0x2e9683f,36,51),(0x5d415b,37,43),(0x1a2a39b,38,48),(0x875d0e,38,54),(0x21b7e6,40,43),(0x10f596,40,44),(0x2b2e3f,40,52),(0x1af82d,42,43),(0x9eec83,43,45),(0x80b254,43,47),(0x2a551f5,43,54),(0x46450617,47,48),(0x3e5ac13e,47,52),(0x4daf9a2,48,49),(0xb515f3a9,48,53),(0x9da19a24,48,54),(0x34c53443,50,54),(0x1aad23b,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1d0eb0,![24,-27,17,2,-16,-11,18,-7,-10,-5,-20,40,1]),(0xee5b8,![29,-14,0,4,-22,-13,35,38,12,-29,-3,9,-40]),(0xab4f8,![36,30,2,-16,-13,-8,11,19,-40,12,15,-34,22]),(0x6c6008f,![1,-1,0,1,-1,0,3,-1,0,-1,-3,4,1]),(0x26e36c,![18,4,15,-25,-19,-9,9,24,5,-40,4,-1,-23])]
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
theorem conclusion : AffineWireTree.Solves t1889 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1889

namespace W113Vega13.C08.N1894
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1894
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1894.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1b4a7,0x1001100111200,[.raw 2 0x1f5f57f 8 0x130020904013302]⟩,⟨2,76771,0x110011000211,[.raw 2 0x35f5ff5 8 0x133020130020904]⟩,⟨2,0x4e66e,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020133020904]⟩,⟨2,0x4385a,0x1210010000111,[.raw 2 0x1df7fd5 10 0x13a0138013406012c02]⟩,⟨2,10589,0x201101111000,[.raw 2 0x3f5d57f 10 0x12c02013a0138013406]⟩,⟨2,6936,0x100101211000,[.raw 2 0x37ddd7f 28 0x12f0219376431052b072a03261e1d1e1a0a1846160a150a0e02ac17]⟩,⟨2,65982,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,71276,0x101101211001,[.raw 2 0x375dd7d 23 0x3a92c0b2b062a3c1f0a1c0a1a32163c1203c211013102]⟩,⟨2,50163,0x1010010200110,[.raw 2 0x1df7fd7 23 0x1310203a92c0b2b062a3c1f0a1c0a1a32163c1203c211]⟩,⟨2,8796,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1894.length) := [(4207,0,0),(9168,0,1),(9226,0,2),(9254,0,3),(8355,0,4),(9342,0,5),(9212,0,6),(9293,0,7),(9279,0,8),(9209,0,9),(9214,0,10),(9151,0,11),(9213,0,12),(4458,1,1),(9000,1,2),(9014,1,3),(9301,1,4),(8868,1,5),(8970,1,6),(8853,1,7),(9025,1,8),(8909,1,9),(8960,1,10),(9081,1,11),(9067,1,12),(4545,2,2),(9036,2,3),(9245,2,4),(8837,2,5),(8898,2,6),(8834,2,7),(9000,2,8),(8871,2,9),(8977,2,10),(9044,2,11),(8934,2,12),(4484,3,3),(9249,3,4),(8935,3,5),(8924,3,6),(8960,3,7),(8924,3,8),(8929,3,9),(8959,3,10),(8976,3,11),(8936,3,12),(51073,3,40),(5609,3,41),(13110,3,43),(0x8d8a1e,3,48),(4218,4,4),(9252,4,5),(9215,4,6),(9161,4,7),(9285,4,8),(9230,4,9),(9140,4,10),(9219,4,11),(9425,4,12),(4540,5,5),(8991,5,6),(9111,5,7),(8942,5,8),(9052,5,9),(9025,5,10),(8891,5,11),(8841,5,12),(4513,6,6),(9038,6,7),(8980,6,8),(9019,6,9),(8979,6,10),(9000,6,11),(8980,6,12),(0x62554,6,49),(4558,7,7),(8948,7,8),(9056,7,9),(9048,7,10),(8928,7,11),(8808,7,12),(4458,8,8),(8957,8,9),(8954,8,10),(8946,8,11),(8920,8,12),(4526,9,9),(9009,9,10),(8960,9,11),(8970,9,12),(4507,10,10),(8926,10,11),(8856,10,12),(4509,11,11),(9040,11,12),(4624,12,12),(29282,13,25),(29759,13,43),(0x5e7d1,13,58),(2725,15,43),(8006,16,58),(716,18,43),(11024,18,58),(71584,19,25),(65736,19,47),(28728,20,43),(0x2f061,22,25),(21653,22,29),(77272,22,47),(0x4974a,23,35),(6772,23,43),(0xbb13f,23,50),(0x67a5d,23,51),(4365,24,43),(0x1a9c7,24,45),(0x53ba3,24,47),(0x39cdc,24,48),(0xc07c9,24,49),(0x501a4,24,57),(0x1b8ec,25,25),(21465,25,29),(28808,25,40),(1633,25,41),(46154,25,45),(0x73bfd,25,48),(8300,25,49),(0x522c5,25,57),(0x774b0,28,47),(0x506cb,29,39),(0x45a86,29,45),(0x12a99e,29,47),(0xc1448,29,48),(0x6233a,29,55),(0xd7ceb,35,36),(0x14e9ef,35,55),(0x553b3,35,57),(0x1c8ff,36,43),(0x2bf60,36,45),(0x1cd9bb,36,50),(0x1b1da4,36,51),(49880,36,56),(12856,38,48),(31052,38,55),(862,40,43),(25721,40,51),(18948,40,58),(24418,42,47),(421,43,43),(27645,43,48),(10575,43,55),(23360,43,56),(0x17b95c,44,48),(0x9ba1c,44,55),(0x830c0,45,45),(0x139222,45,48),(0x10c3b4,45,50),(0xcb457,47,48),(0x1a86a7,48,56),(0xbe9e5,49,49),(0xd0613,49,50),(0x6c5f9,49,57),(0x97037,50,55),(0x44272,50,57),(0x10d08a,51,55),(0x16ad40,51,57),(0x2256f,55,56),(0x129570,55,58),(0x3fa5c,56,58),(55224,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1435,![14,-19,-11,0,-16,21,2,26,0,6,18,-12,-40]),(0x48f9c,![2,1,-1,0,-2,-1,2,1,-3,-3,0,4,0]),(20442,![1,-3,2,0,-1,2,3,-4,-2,2,1,-1,1])]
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
theorem conclusion : AffineWireTree.Solves t1894 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1894

namespace W113Vega13.C08.N1896
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1896
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1896.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xb1bde9880e695ddafaa6fe,0x1001100111200,[.raw 2 0x1f5f57f 8 0x130020904013302]⟩,⟨2,0x470807d01f673678445486c,0x120101011001,[.raw 2 0x37ddd7d 13 0x193b012b012819070131020904]⟩,⟨2,0xe47a5210f210810241513e,0x110011000211,[.raw 2 0x35f5ff5 8 0x133020130020904]⟩,⟨2,0x269a2f0b940215a5651159c,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020133020904]⟩,⟨2,0x3c056a1ea106bfcff69c480,0x110101001210,[.raw 2 0x35ddf77 21 0x13b020d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,0x3562dcec14023ffe530e2d2,0x210101001110,[.raw 2 0x3dddf57 39 0x13b02079d38029337323601e12c222b012a032801aa1b1e19781801c81601aa1201c80e08b31b]⟩,⟨2,0x2055c2f98246cc547c62294,0x100101210001,[.raw 2 0x37dddfd 13 0x192f012b012a1907012d020904]⟩,⟨2,0xee2a67cde411093ab9f096,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x1ab2d72ee3ca3f24b577a5c,0x200101110000,[.raw 2 0x3fdd5ff 27 0x13a0205380f370f320530012b041804160212120e0a0c32032317]⟩,⟨2,0xbe013f492d972e592e2cac,0x1211010000111,[.raw 2 0x1d77fd5 27 0x5380f370a3505320530012b041804160212120e0a0c2317012f02]⟩,⟨2,0x16a52be20a0debf172febba,0x101101210000,[.raw 2 0x375ddff 25 0x13a02090402932d082b032a281f28160a1528120a1002ac11]⟩,⟨2,0x184733379d64fc91841b8ee,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,0x8cb501791fd0deab8470f6,0x111011000211,[.raw 2 0x3575ff5 8 0x133020904013002]⟩,⟨2,0x219eb55516764cf33ccf426,0x1011010201111,[.raw 2 0x1d77f55 29 0x22a0129022801261e210a1e1e1a0184160a140a110a0d02ca17013a02]⟩,⟨2,0x2400899aa0fecfb1c38eee,0x1001010110021,[.raw 2 0x1f775fd 27 0x5380f370f35012b021a0e19041804160212020e140c2817013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1896.length) := [(0x142b8873d92091721ca8a70,13,14),(0x1eb86720b927b3c5457640,13,43),(0xa741ad6b2ee38e399c94de,13,57),(0x21e7bc80110d9c4197beb48,14,14),(0x2625c48adf98ecbfddeafa4,14,18),(0x138b07bbdcce759f323c9c,14,19),(0x858e9b1827bc423549c94c,14,20),(0x131a77fde9176f1a22ea5fc,14,22),(0x18da239333847e5cc7cf4aa,15,50),(0x2bf89075d9f1459599634ce,15,56),(0x2728f24680ac71c1b34d02,16,43),(0x154ed3d96c262e6f26cf6cc,17,17),(0x38a6a6ad8a90e00e03c886c,17,29),(0x614ef2ee1db028edaf62e6,17,43),(0x32414977568ae301c06eca2,17,56),(0x183dc31f7ad176200dec25c,18,29),(0x93dc888993341ca22bbde,18,38),(0x3ffa083991222bdd4717bcc,18,56),(0x195637239de216c3e3ee810,19,56),(0xc21b40fa7c954c2a6df5550,20,22),(0x4a0999e15cb366886e0ff0,20,26),(0x73635624ca3959f8e22988,20,43),(0x2d73e4da7589b88e144d638,20,56),(0x12af47fa514b8ff39f6e4ec,21,29),(0x3edd994e11522938eeb4c3c,21,53),(0x277722be757b1b4669a7b8,22,22),(0xa654b09cae0451a5751bb4,22,43),(0x21df7329c084f61ac010068,22,53),(0x116ea01ed8423ce7ad24f92,22,55),(0x18002fbd7d68bcdc1ad4730,23,29),(0x12aee7bcb6f290298f0d536,23,38),(0x1587ba8c76f9c1bec781442,23,49),(0x6bee5afb8dda60346064c5e,23,56),(0x69b06ac8fb90b8a812628c,23,58),(0xfa024acccdc06bd687c7d0,24,24),(0x96696724ecb86ea08095fe0,25,29),(0x1ce886570185572da97e3a,25,40),(0x54acf31d86dc506b257070,25,42),(0x45171f4266bc539105687ca,25,49),(0x65f9404091b6c57aede6f22,25,54),(0xdc0e3ef642262b3f1e85fa,26,43),(0xfc5d543e16cf9c4eedbd8c,26,55),(0xd25686847c8375934a0855c,26,56),(0x4d34d9052a5dc3933489602,26,57),(0x4c91a6b8f2008c71f080934,29,31),(0x2a02de18707ca5846b1e078,29,32),(0x158cb4046fc250e0176476,30,43),(0x737b4613cc25d6aea59460a,30,48),(0x3e3634743dc66298c48dd0c,31,53),(0x69b06ac8fb90b8a812628c,32,53),(0x2f3a5078d4d0cf0e8cf87fe,32,58),(0xf5d902d0ebf5c4771f2f3c,33,43),(0x68082f02c98058fb541a524,33,53),(0x8a22509c6aa8dafae349938,33,56),(0x5920c1668a23162993c2624,33,57),(0xdae8e07403124f9ce202ba,33,59),(0xbcce19f41df0c3279a2710,36,38),(0x307e8928112401e41b358,38,43),(0xe05716f3a3c415ff47ab48,38,48),(0x9628e4cae65fd8b6560c7c,38,50),(0x1542986c31df8ef006224af,38,53),(0x19fea1bba988752f1e88d91,38,55),(0x155895ea704d33644a88a3a,38,57),(0x8ecc3f4cd192b5d4861331,38,59),(0x2e40d6f19c088b7c42639,40,40),(0x21103319b275160e02045d,40,43),(0x3c3698c8d4bdf4fd0d5684,40,44),(0x120c1f7a78b2a923c439f7f,40,51),(0x1fd5f1305e4ee135286371,40,55),(0x12ca875af686e0511d6d84,40,58),(0xf8cf77e3beae0e60258aaf,41,59),(0xb2dbb7a38e54a7d870debd,42,47),(0xf61c1c24b567695402a33b,42,51),(0x804db7c56dd70386190f9,42,54),(0x244fadb072feec54041ebd,42,58),(0x215761f4c3eb02fa199157,42,59),(0xe8fd54d4a7ad4f2cf2fb3,43,55)]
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
theorem conclusion : AffineWireTree.Solves t1896 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1896

namespace W113Vega13.C08.N1897
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1897
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1897.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,3277,0x1001100111200,[.raw 2 0x1f5f57f 8 0x130020904013302]⟩,⟨2,48915,0x110011000211,[.raw 2 0x35f5ff5 8 0x133020130020904]⟩,⟨2,0x5a66a,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020133020904]⟩,⟨2,0x1f55c,0x110101000112,[.raw 2 0x35ddfd7 8 0x13402013b020304]⟩,⟨2,0x21657,0x110101001112,[.raw 2 0x35ddf57 8 0x134020304013b02]⟩,⟨2,0x1e6aa,0x1211010000111,[.raw 2 0x1d77fd5 27 0x5380f370a3505320530012b041804160212120e0a0c2317012f02]⟩,⟨2,0x1af0b,0x100101210000,[.raw 2 0x37dddff 29 0x13a02022a0129022801261e210a1e1e1a0184160a140a110a0d02ca17]⟩,⟨2,36113,0x100101211000,[.raw 2 0x37ddd7f 28 0x12f0219376431052b072a03261e1d1e1a0a1846160a150a0e02ac17]⟩,⟨2,7899,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,33443,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1897.length) := [(6700,0,0),(13387,0,1),(12776,0,2),(11756,0,3),(11887,0,4),(11455,0,5),(11364,0,6),(12067,0,7),(11370,0,8),(11904,0,9),(11597,0,10),(12020,0,11),(11801,0,12),(5794,1,1),(11691,1,2),(11914,1,3),(13628,1,4),(12021,1,5),(12067,1,6),(11952,1,7),(11852,1,8),(11933,1,9),(11926,1,10),(11887,1,11),(12006,1,12),(0x78d1f,1,45),(6025,2,2),(12124,2,3),(12798,2,4),(12087,2,5),(12209,2,6),(12185,2,7),(12202,2,8),(12124,2,9),(12106,2,10),(12188,2,11),(12081,2,12),(6213,3,3),(11985,3,4),(12405,3,5),(12443,3,6),(12451,3,7),(12415,3,8),(12452,3,9),(12475,3,10),(12446,3,11),(12448,3,12),(0x81715,3,15),(0x28961,3,16),(49821,3,19),(0x90f9b,3,29),(0x357b62,3,36),(74188,3,40),(0x1d475,3,43),(5857,4,4),(12261,4,5),(12025,4,6),(11549,4,7),(12345,4,8),(11667,4,9),(11954,4,10),(11677,4,11),(11823,4,12),(6383,5,5),(12794,5,6),(11956,5,7),(12717,5,8),(12063,5,9),(12452,5,10),(12116,5,11),(12260,5,12),(6473,6,6),(11898,6,7),(12802,6,8),(11972,6,9),(12481,6,10),(12194,6,11),(12190,6,12),(0x1f8055,6,55),(6598,7,7),(11818,7,8),(13069,7,9),(12460,7,10),(12830,7,11),(12802,7,12),(6554,8,8),(11936,8,9),(12495,8,10),(12080,8,11),(12058,8,12),(6511,9,9),(12471,9,10),(12760,9,11),(12791,9,12),(0x5a63b2,9,36),(0x4ba7b4,9,55),(0x1384f2,9,56),(6270,10,10),(12423,10,11),(12466,10,12),(0xe2482,10,50),(0x114f29,10,53),(6373,11,11),(12602,11,12),(6351,12,12),(0x11a5ff,12,45),(12411,13,25),(699,13,43),(0x8fd7b,14,57),(11055,20,45),(81239,22,29),(67117,22,49),(42764,22,53),(0x271c5,23,35),(0x3337e,24,48),(11260,25,40),(15385,25,43),(0x22ca6,25,49),(0x21cdd,25,56),(60404,26,45),(0x53389,26,49),(0x7ac8a,29,36),(62021,29,43),(0x3eefc,29,45),(0x71155,29,47),(0x1e11f,29,48),(0x9c473,29,54),(75409,29,56),(0x3121d,29,57),(0x3fca7,31,53),(0x150268,32,36),(0x214c3,32,48),(0x32c09,32,55),(2605,32,57),(27772,35,40),(8823,35,43),(0x1275c1,35,55),(0x3fb9c,35,56),(0x60b5a,35,57),(0x28d257,36,51),(343,38,43),(34275,38,48),(913,40,43),(23725,40,51),(43104,43,45),(96180,43,48),(71367,43,55),(52338,43,56),(60140,43,57),(0x2ef02,44,48),(0x1df14e,44,57),(0x12faee,45,48),(0x23a35,45,55),(0xfcb2a,47,48),(0x6c6f6,47,57),(0x4205f,48,49),(0x150dac,48,50),(0x5865e,49,49),(0x112522,49,57),(0xd70a2,50,55),(0x7b3e3,50,57),(0x5ec9c,51,55),(0x6d674,52,53),(0x953c6,53,54),(0x62492,53,55),(0x46f7a,56,56),(13671,57,57),(0xc7204,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(65923,![2,-3,-3,0,-2,2,1,4,1,0,3,-2,-4]),(1165,![21,-2,40,0,-27,-20,1,-7,11,-20,-12,14,-27]),(446,![21,17,-15,0,-21,23,38,-10,-40,-15,-10,10,5]),(193,![25,-2,-1,0,-19,-26,-29,40,-35,33,-2,23,19])]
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
theorem conclusion : AffineWireTree.Solves t1897 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1897

namespace W113Vega13.C08.N1898
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1898
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1898.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x4c98192,0x110011000211,[.raw 2 0x35f5ff5 8 0x133020130020904]⟩,⟨2,0x75ae911,0x1001100111200,[.raw 2 0x1f5f57f 8 0x130020904013302]⟩,⟨2,0xc4f62d7,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020133020904]⟩,⟨2,0x3d318cc,0x1000100121100,[.raw 2 0x1fdf75f 25 0x130020a3905330532052d052c0221021d060d0a090a061415]⟩,⟨2,0x83d5b6,0x1001010111002,[.raw 2 0x1f7757f 10 0x139020c020306013402]⟩,⟨2,0x1f4da9b,0x200101111000,[.raw 2 0x3fdd57f 27 0x12f0205380f370a3505320530012b041804160212120e0a0c2317]⟩,⟨2,0x6e22995,0x110101000112,[.raw 2 0x35ddfd7 10 0x134020139020c020306]⟩,⟨2,0x49c8133,0x110101001112,[.raw 2 0x35ddf57 10 0x1340203040139020c04]⟩,⟨2,0x28c722b,0x100101211000,[.raw 2 0x37ddd7f 30 0x12f02193901fa31092b112a07265a1d461a0a1801be160a110a0e05bc17]⟩,⟨2,0x4b78ce6,0x1211010000111,[.raw 2 0x1d77fd5 27 0x5380f370a3505320530012b041804160212120e0a0c2317012f02]⟩,⟨2,0x8a31a0b,0x1010010200110,[.raw 2 0x1df7fd7 23 0x1310203a92c0b2b062a3c1f0a1c0a1a32163c1203c211]⟩,⟨2,0x2d55e,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x1729a26,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1898.length) := [(0x6d2e5,0,0),(0xda43d,0,1),(0xda614,0,2),(0xda3e8,0,3),(0xd9e0e,0,4),(0xda2d0,0,5),(0xda77e,0,6),(0xda5aa,0,7),(0xda21f,0,8),(0xda33f,0,9),(0xda4b3,0,10),(0xda38a,0,11),(0xda166,0,12),(0x6d46c,1,1),(0xd9fef,1,2),(0xda2fe,1,3),(0xda47d,1,4),(0xd9f57,1,5),(0xda4cd,1,6),(0xda763,1,7),(0xd9fe8,1,8),(0xda654,1,9),(0xda56c,1,10),(0xda41f,1,11),(0xda6ff,1,12),(0x172aad8f,1,49),(0x6d38c,2,2),(0xda2eb,2,3),(0xda17e,2,4),(0xda2b0,2,5),(0xda3b2,2,6),(0xda24a,2,7),(0xda63b,2,8),(0xda17d,2,9),(0xda330,2,10),(0xda444,2,11),(0xd9f38,2,12),(0x6d1b8,3,3),(0xda3ac,3,4),(0xda36d,3,5),(0xda39e,3,6),(0xda365,3,7),(0xda372,3,8),(0xda37d,3,9),(0xda37d,3,10),(0xda38b,3,11),(0xda35e,3,12),(0x5f838153,3,16),(0x6456bf8,3,33),(0x126df09,3,40),(0xf04f8e,3,43),(0x5a40738c,3,56),(0x6d4a6,4,4),(0xda632,4,5),(0xd9e06,4,6),(0xda0ce,4,7),(0xda45b,4,8),(0xda3a1,4,9),(0xda1e7,4,10),(0xda112,4,11),(0xda703,4,12),(0x6d4b1,5,5),(0xda2a0,5,6),(0xd9f24,5,7),(0xda4c9,5,8),(0xda149,5,9),(0xda0e8,5,10),(0xda0f8,5,11),(0xda164,5,12),(0x6d512,6,6),(0xda726,6,7),(0xda0f3,6,8),(0xda445,6,9),(0xda5c9,6,10),(0xda2ec,6,11),(0x15b062e82,6,12),(0x419998cc,6,52),(0xce2d324b,6,55),(0x6d481,7,7),(0xda1b7,7,8),(0xda607,7,9),(0xda71c,7,10),(0xda2dc,7,11),(0xda392,7,12),(0x6d403,8,8),(0xda1e8,8,9),(0xda332,8,10),(0xda113,8,11),(0xda061,8,12),(0x6d2aa,9,9),(0xda4e2,9,10),(0xda3b9,9,11),(0x1e5a4a723,9,12),(0x3b9fe550,9,48),(0xaeaac3db,9,55),(0x6d30b,10,10),(0xda22b,10,11),(0xda288,10,12),(0x280d665,10,29),(0x47eb7cbb,10,50),(0x6d535,11,11),(0xda6f8,11,12),(0x6d50f,12,12),(0xe2f958b,12,14),(0xf555be2f,12,35),(0x46a1d3f,12,43),(0x52b3b308,12,45),(0x18928dd9,12,51),(0x1255094d,12,57),(0x16d7549a,14,36),(0x4cd73e,14,45),(0x12f4708b,14,49),(0x3e7467,14,52),(0xe559b9,18,47),(0x8bfeae,20,43),(0x3f42a14,21,53),(0x7d94f7,22,53),(0x5d9c2a,23,43),(0x12a0e1e8,24,49),(0x3d2eba,25,40),(0xdee8da9,25,56),(97581,29,38),(0x35fc05,29,40),(0xb9024d,29,43),(0xe2cf900,29,45),(0x12fd6368,29,47),(0x22739c35,29,48),(0x66bcab9,29,49),(0x6f055a2,29,56),(0x2bcb7642,32,36),(0x8da5a4,32,48),(0x5d1126b,32,55),(0x2285b39d,35,55),(0x2961ca8,36,43),(0xe4271193,36,51),(69239,40,43),(0x262b44d,40,47),(0x135513b,40,50),(0x23ac8ed,40,57),(0x2852d12,43,45),(0x222787e,43,48),(0x1fa9de6,43,55),(0x1369fe0,43,56),(0x913dc3ce,44,48),(0x24aece34,45,45),(0x24698408,45,48),(0xeb328e2,45,50),(0x179d0c27,45,55),(0xdd36bed,45,56),(0x18ce3feb,47,52),(0x191988f6,47,54),(0x51330ef5,48,48),(0x3638f416,48,49),(0x6e52001e,48,50),(0x2848356b,48,56),(0x22890491,49,49),(0x200a253e,50,52),(0x17a0ce2,50,55),(0x19a12914,51,55),(0x16275eb7,52,53),(0x2eec6087,53,54),(0x607cefd6,53,55),(0x2448bcf3,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1007e4,![20,-23,27,0,-29,8,21,0,15,-13,4,-11,-40]),(0x204d36,![4,-8,15,0,-15,-10,-7,-13,-6,-7,-13,40,10]),(0xb57cb,![18,-4,-27,0,-1,40,33,-18,-39,-6,-19,4,4]),(0x31464,![23,32,-7,0,-31,-35,35,40,-25,18,23,11,6])]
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
theorem conclusion : AffineWireTree.Solves t1898 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1898

namespace W113Vega13.C08.N1901
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1901
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1901.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2a139,0x1001100111200,[.raw 2 0x1f5f57f 8 0x139020c04013302]⟩,⟨2,0x18be3,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020133020904]⟩,⟨2,0x37e1d,0x110011000211,[.raw 2 0x35f5ff5 8 0x133020139020c04]⟩,⟨2,0x1b65b,0x101101211001,[.raw 2 0x375dd7d 23 0x3a92c0b2b062a3c1f0a1c0a1a32163c1203c211013102]⟩,⟨2,0x1b6d7,0x100101211000,[.raw 2 0x37ddd7f 26 0x12f0219394b31032b052a01290226141d141a3c160a0e01e115]⟩,⟨2,32773,0x1101001021011,[.raw 2 0x177df75 17 0x13a02193919351931012b01283206190d]⟩,⟨2,2211,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,70449,0x10110120100,[.raw 2 0x3dd77df 17 0x193919351931012b01283206190d013a02]⟩,⟨2,0x28dfc,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1901.length) := [(2288,0,0),(7728,0,1),(5962,0,2),(7397,0,3),(9683,0,4),(6242,0,5),(5902,0,6),(6820,0,7),(7732,0,8),(7892,0,9),(7756,0,10),(6123,0,11),(8254,0,12),(2958,1,1),(7148,1,2),(6895,1,3),(5581,1,4),(7556,1,5),(8224,1,6),(8094,1,7),(6662,1,8),(6544,1,9),(7534,1,10),(7869,1,11),(6876,1,12),(3271,2,2),(7025,2,3),(7446,2,4),(7154,2,5),(7097,2,6),(7508,2,7),(6914,2,8),(6959,2,9),(7526,2,10),(7194,2,11),(8049,2,12),(2889,3,3),(6663,3,4),(7543,3,5),(7810,3,6),(6693,3,7),(7113,3,8),(7370,3,9),(6051,3,10),(7525,3,11),(0x493292,3,12),(0x89a8c,3,36),(14322,3,40),(0x224808,3,49),(0x1025fc,3,52),(0x67c6c,3,53),(0xcd943,3,55),(2324,4,4),(7938,4,5),(8583,4,6),(7056,4,7),(6909,4,8),(6531,4,9),(6359,4,10),(8282,4,11),(5616,4,12),(3323,5,5),(6363,5,6),(7040,5,7),(7191,5,8),(7144,5,9),(7474,5,10),(6396,5,11),(7300,5,12),(2595,6,6),(6623,6,7),(7450,6,8),(7520,6,9),(7142,6,10),(6233,6,11),(7851,6,12),(0x110b7f,6,55),(3123,7,7),(7293,7,8),(7726,7,9),(6124,7,10),(6886,7,11),(6972,7,12),(3260,8,8),(6231,8,9),(7299,8,10),(7384,8,11),(7176,8,12),(3032,9,9),(7643,9,10),(7504,9,11),(7438,9,12),(2748,10,10),(7431,10,11),(6461,10,12),(3031,11,11),(7053,11,12),(2800,12,12),(0x3537b,12,25),(2477,13,40),(528,13,43),(0x9f511,13,48),(70374,13,55),(0x1a8e1,13,56),(3400,14,40),(0x2a12d,14,47),(1748,14,56),(17810,16,43),(0x65b82,18,47),(28715,18,58),(4025,19,43),(18431,20,43),(0xdb996,20,49),(16595,22,29),(2282,22,43),(96026,22,53),(57712,22,58),(10607,23,43),(90844,23,53),(85287,23,58),(0x2068b,24,24),(6350,24,43),(0x76699,24,48),(0x84649,24,49),(0x7aa88,24,55),(62035,25,36),(9947,25,40),(43524,25,48),(9818,26,43),(27,27,43),(3460,29,43),(48980,29,48),(0x34e1d,29,49),(45081,29,54),(67282,29,56),(34893,29,57),(0x173482,36,47),(0x69f0b,36,50),(0x4d1fd8,36,51),(7576,38,55),(1426,38,56),(1263,40,43),(44496,40,47),(34528,40,50),(45727,40,57),(1119,43,55),(12028,43,58),(0x3303e,45,49),(0x6e388,45,53),(15351,47,47),(0x1781e0,47,48),(0x233ff,47,52),(0xea568,47,53),(0x9b306,47,56),(0xd1bd2,47,58),(19056,48,49),(0xec05d,48,50),(0x51024,48,53),(0x15f36c,48,57),(0x5892c,49,56),(0xc2488,50,55),(0xba250,53,56),(0x3b311,54,58),(0x2bed9,55,57),(0x3f1fb,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(357,![37,-11,11,-8,-40,17,2,-7,1,-2,-27,24,-10]),(1172,![2,-40,12,1,-2,-6,2,25,22,19,16,-14,-36]),(154,![2,-40,-27,-5,1,11,20,30,-19,-35,24,26,26]),(982,![38,-18,11,-11,-39,11,40,6,-11,-11,-3,12,-29]),(889,![1,0,19,9,-2,-17,-2,-35,-18,-9,-10,40,19]),(2070,![14,-5,7,40,-6,-9,-14,16,-10,-21,29,-7,5]),(1135,![22,19,0,0,-10,-22,3,12,-15,40,-3,-6,16])]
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
theorem conclusion : AffineWireTree.Solves t1901 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1901

namespace W113Vega13.C08.N1902
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1902
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1902.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,77423,0x1001100111200,[.raw 2 0x1f5f57f 8 0x139020c04013302]⟩,⟨2,0x377d7,0x110011000211,[.raw 2 0x35f5ff5 8 0x133020139020c04]⟩,⟨2,0x2bf39,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020133020904]⟩,⟨2,57628,0x1100111200,[.raw 2 0x3f5f57f 23 0x139021e310530192f012b0c1f0212160e020d280c3713]⟩,⟨2,0x1d130,0x10110200100,[.raw 2 0x3dd7fdf 27 0x13a0214370f30142f052d012b081902120211100e28030a011917]⟩,⟨2,0x20fbc,0x10110201100,[.raw 2 0x3dd7f5f 25 0x13a02030414370f30142f052d012b081902130211100e1913]⟩,⟨2,94229,0x100101211000,[.raw 2 0x37ddd7f 26 0x12f0219394b31032b052a01290226141d141a3c160a0e01e115]⟩,⟨2,17738,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,91480,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1902.length) := [(6212,0,0),(11117,0,1),(12441,0,2),(12320,0,3),(11991,0,4),(12091,0,5),(12495,0,6),(12911,0,7),(12714,0,8),(12225,0,9),(14914,0,10),(11151,0,11),(11640,0,12),(6008,1,1),(12013,1,2),(12449,1,3),(13607,1,4),(12405,1,5),(11660,1,6),(13177,1,7),(12839,1,8),(12934,1,9),(12479,1,10),(11408,1,11),(12526,1,12),(6154,2,2),(12459,2,3),(12364,2,4),(12137,2,5),(12675,2,6),(12460,2,7),(12486,2,8),(12357,2,9),(13328,2,10),(12007,2,11),(12128,2,12),(6238,3,3),(12283,3,4),(12408,3,5),(12478,3,6),(12428,3,7),(12437,3,8),(12488,3,9),(12409,3,10),(12412,3,11),(12431,3,12),(46799,3,15),(0x89e43,3,24),(69124,3,41),(26436,3,45),(0xb55c5,3,49),(0x1ecfd,3,53),(6520,4,4),(12986,4,5),(11994,4,6),(12364,4,7),(12247,4,8),(12553,4,9),(10319,4,10),(13556,4,11),(13338,4,12),(0x4d66d,4,55),(6166,5,5),(12256,5,6),(12589,5,7),(12420,5,8),(12515,5,9),(12360,5,10),(12186,5,11),(12564,5,12),(6133,6,6),(12680,6,7),(12632,6,8),(12470,6,9),(13532,6,10),(11551,6,11),(11845,6,12),(5957,7,7),(12097,7,8),(12354,7,9),(11168,7,10),(13418,7,11),(12778,7,12),(0x7539e,7,55),(6106,8,8),(12335,8,9),(11949,8,10),(12925,8,11),(12619,8,12),(6248,9,9),(11734,9,10),(12873,9,11),(12781,9,12),(0x46f51,9,25),(6255,10,10),(13532,10,11),(11645,10,12),(5338,11,11),(12183,11,12),(6381,12,12),(0xbe473,12,45),(0x107098,12,47),(0x290df9,12,50),(0x26e75,12,53),(0xad4a0,12,57),(0xe7fb0,13,48),(0x53e44,13,55),(0x27401,13,56),(0x2cee7,14,23),(26375,14,31),(0x115e74,14,36),(1396,15,43),(8882,16,43),(0x18817,18,29),(0xbaee7,18,47),(46611,18,53),(6582,19,43),(7469,22,25),(0x657cf,23,35),(47150,23,43),(0x854bd,23,45),(2130,24,25),(0x53f62,24,48),(0x6df19,24,55),(31659,24,57),(85205,25,25),(43905,25,55),(95286,25,56),(0x257b7,25,57),(0x20b43,26,55),(2035,29,43),(0x5882d,29,48),(92407,29,58),(5933,30,43),(4835,31,43),(0x718c2,31,56),(0x7246a,35,50),(52155,36,43),(0x49b8d9,36,47),(0x2d313c,36,49),(63991,36,51),(0xedc41,36,56),(8209,40,47),(5615,40,50),(11806,40,53),(16878,40,56),(668,41,43),(651,43,43),(5475,43,46),(1086,43,47),(86628,43,50),(0x102929,45,48),(0x132e2e,45,50),(0x67469,45,55),(0x156888,47,50),(0x3e3e6,47,53),(0x90191,47,56),(0x2d8f0,48,48),(0x268dbc,48,57),(0x1be6f,49,56),(0x77cea,49,58),(0x6aa09,50,58),(0x20369,51,55),(0x91856,53,55),(0xf2bd9,53,56),(0x2f767,53,58),(0xc1c19,55,56),(0xa6961,55,57),(0x42d9f,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(414,![29,14,21,0,-27,12,0,-17,-4,-3,-40,27,-3]),(0x27a60,![1,1,3,0,-1,-1,-4,2,-3,-1,2,-2,3]),(2141,![23,28,0,0,-13,1,23,-22,-15,-10,-23,40,12]),(1046,![33,-19,12,0,-35,-8,17,-10,-2,-12,40,-6,-23])]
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
theorem conclusion : AffineWireTree.Solves t1902 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1902

namespace W113Vega13.C08.N1903
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1903
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1903.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x2870deb3b6018e57c558,0x110011000211,[.raw 2 0x35f5ff5 8 0x133020130020904]⟩,⟨2,0x1f25597a09035ec3708,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020139020904]⟩,⟨2,0x2d89066afd704fd1b070,0x2000100111100,[.raw 2 0x3fdf55f 8 0x130020139020904]⟩,⟨2,0xb7bf581dde3ec7cee4c,0x1011010200111,[.raw 2 0x1d77fd5 28 0x19376431052b072a03261e1d1e1a0a1846160a150a0e02ac17012f02]⟩,⟨2,0xd2b57f23572839d14f0,0x100101211000,[.raw 2 0x37ddd7f 28 0x12f0219376431052b072a03261e1d1e1a0a1846160a150a0e02ac17]⟩,⟨2,0x5e12348bc117c6a9ab8,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x14dc4b9acd6f510d9c0,0x110200010011,[.raw 2 0x35ffdf5 21 0xa390a370a350a30012b061d0210190f0136020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1903.length) := [(0x68b3b90014a34f483d98,3,13),(0x989449102a0896f2248,13,25),(0xd9587cefac525be2858,13,29),(0xda52c0fb8e6e0207f7e,13,57),(0x1de580e4a8f533f90198,14,22),(0xd844e882d7b259fb268,14,25),(0x32e2165e29c801d61b82,14,57),(0xb0762594a932140250,15,43),(0x2c0500d9ad965a3ddb60,17,47),(0x2ebdeb3baa2c0f42f768,17,48),(0xff62283fb50c0ee06e8,18,50),(0x6ca6c7d8b472610be0,19,47),(0x314a2e452a4c3f149e8,19,48),(0x5c50b1f65ecefc0f210,20,20),(0x1774a9a3aa8b91de5f8,20,24),(0xe1bb7a8fbac6403e058,20,25),(0x79bcd48a233334c2694,20,43),(0xc6b10f2747018c0acd4,20,45),(0x31758f7d1af4f966aa64,20,49),(0x1b34169ae831e4e5c370,20,50),(0x1cc64de0acd6fc84fc10,20,55),(0x3993e861a60a0b35c50,21,25),(0x11f18aeae0a6118d778,21,43),(0xba13f91cb48cf2b26fc,21,53),(0x1d725edaa24c6179c598,21,57),(0xb4aa249237245a2f0,22,43),(0x2b7b68712a2976959a8,23,25),(0x1f3f3cbb0cd4a32911b8,23,45),(0xc68dc75aef0ce6c174c,23,47),(0x2d417c9d029ba5cf4d30,24,24),(0x13a4de0d4cd905aa9168,24,29),(0x483004e88e7801723a04,24,45),(0x68be1128ff7fb532718,24,55),(0xc4f25683d7bd2d8e4,25,41),(0x47877587fca59af8cc4,25,43),(0xcdc612e4e94cac23f0,26,43),(0x1e058fbede1c6690ed68,26,48),(0x6914a886b1d580d34f50,26,55),(0x154609c6fd64627ed048,26,56),(0x5e2cb5c332eb0fdafabc,26,57),(0x209c29978cd6878b5c,27,55),(0xb2bfa98d60d2ed00ee0,27,56),(0x18e28b0b1fc7517d090,29,45),(0x9be6e11bb9d903fc9ac,29,48),(0x114b8f217d972a15288,30,43),(0x1b7aa7397b251bc9e21c,30,54),(0x3804db36311662a5407c,30,56),(0x1c59a474c2eb9081f8f8,30,57),(0x40d48d4189176d51418,31,31),(0x5b898349574fd605774,31,43),(0x187ef2935d681f9ce08,32,53),(0x3a5d41d37579ac460904,32,57),(0x458fe4eb55d3ab3a0,33,43),(0xee1f39e63e107a02494,33,47),(0x863351b4bac4329e2d4,33,48),(0x3e13bea74a34d3c21118,33,55),(0x28f2105cb6129289a6ec,33,57),(0x4a87a48491ded4b7bc,35,42),(0x1efda54d55f21f1078,38,43),(0x7903988ac8f9ea99a14,38,55),(0x2a75b26b8eda46f9778,38,56),(0x3fb188ad12c8476d27e,38,57),(0x4fcc47892d528514315a,39,39),(0x2475dc617e2cb65436a,39,40),(0x123e52d65aea81666e5e,39,53),(0x4f46ed8cdf6c363a02,40,43),(0x86ba69a62243d0ffa,40,45),(0x18bd611ddfbdeb877f2,40,49),(0x11646c02a8e000c4186,40,55),(0x22396fd9fe1530af1a,41,43),(0x1221cd655da903fdd84,41,45),(0x57862bf609f7e48a3b4,41,47),(0x711a63911f9e662671,41,49),(0x1a0b04bc13a5582b47f,41,55),(0x2150dc30a2c9583497,41,56),(0x25546e794411ae8fce0,42,47),(0x3fcea8691ecb9fcd51,42,49),(0x16f31871056582c9b0a,42,53),(0x14850592ed77152608d,42,55),(0x2bd43b61d3acb89555d,42,56),(0x60a4b053ea92f40154,43,43),(0x2a39a68676b349b40722,48,50),(0xa5cb080caed71129e830,48,53),(0xa66dca5dd1e18c78fd8,53,56)]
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
theorem conclusion : AffineWireTree.Solves t1903 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1903

namespace W113Vega13.C08.N1906
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1906
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1906.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x5a7fea3ef9a78068a590,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,0x41f02a2fca37b9e1b9e0,0x120101011001,[.raw 2 0x37ddd7d 13 0x1939012b012819070131020904]⟩,⟨2,0x365ea2f044160cc12e90,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020133020904]⟩,⟨2,0x39c31d4314833d351c40,0x110101001210,[.raw 2 0x35ddf77 21 0x139020d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,0xbe45a2830bb17cdb840,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x6e30917dd753b1fc0f0,0x1020010100110,[.raw 2 0x1ff77d7 13 0x131021939012b012832091909]⟩,⟨2,0x27558f6cec1bcb250bb0,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x15bd2b4f3bb58a55cd50,0x110011000211,[.raw 2 0x35f5ff5 8 0x133020130020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1906.length) := [(0x12e11159d797c29ff9a80,3,16),(0xf7667be18c080fb71060,3,24),(0xd4f2282ace31d3f3960,3,40),(0x2b5d2630400d66573cc,3,43),(0x17599c8902b3552d59e60,3,56),(0x24a82dbf94e2c95dbba0,11,18),(0x12de951ffa66bc5ab8b0,11,43),(0x13adec6606b0619c6eaa0,12,13),(0x11909dbd3ef41a2ab5e40,12,26),(0x5bc76079f375b694634,12,43),(0x163b251dd090420b0900,13,18),(0x6fee18061781cfd29a08,13,47),(0x667fe10f4e0e95105d60,13,48),(0xa83fb6e2ab9545279c70,13,50),(0x2eb42010fedfc7c06430,13,57),(0xb705bf349d3a9c832a0,14,14),(0x131fd26f4082d17fe000,14,18),(0xc9c23f71d1afcf731c0,14,53),(0x4471cba79223f319b7c,16,43),(0x166f20a4b0ccfa973a20,17,53),(0x12166ab3dd3d4dbc4ea0,18,24),(0xe8772a1d06506e8340c0,18,35),(0x12c48e75c0b5501d8bcd6,18,47),(0x94cc21fcc31f154b97f0,18,55),(0x5f8a3dbce9b7e1524600,18,56),(0x4a6be384ed442058a5a0,19,47),(0x23665c72bc0d3ed4fe80,19,55),(0x2d1e7a9ad8549f967440,20,35),(0xf0e2c218f7f741281420,20,49),(0x34e2bb170ba7380554e0,20,56),(0x12602c43655da65e77c0,21,29),(0x2fdd8565d78f4f68ac0,22,22),(0xccb72b4ba4eacc797b4,22,43),(0x20096043dd4ab3dbde60,23,35),(0x47681a2973b4599e0b0,23,40),(0x6f8bcc5f5e2544ff872,23,47),(0x9a7c4483ed9cda93bef0,23,49),(0x5632c9ae191915d17fc0,23,56),(0xf8c6584b5e24535ee0,24,24),(0xbb903d85dc6f1542c50,24,43),(0x432fd34fcd87b6e755a8,24,47),(0x8441c755e644c5121a0,25,25),(0xe03f4c700efe969c880,25,29),(0xd39c72230a07a1b690,25,40),(0x378624a6cecb0ba01d50,25,53),(0xac434c71015c41159e0,25,54),(0x725d7ff16fc65f3ce660,26,53),(0x4f9e898225f1a7234200,29,29),(0x9d915d10e4434053d220,29,35),(0x61a9fe9af7a918d670,29,40),(0xf1d719e26057a5c68950,29,47),(0x90840e8b3bbcb3aaa0,29,49),(0x1564e509081ffbfc6ecc0,29,55),(0x36127c410f0e66a91080,29,57),(0x4029df25b8c498f7b0,31,40),(0xb3e116043795825a1960,31,53),(0x8ba45b4a71d4b5bbca20,32,53),(0x3cb57d4a937d6f578bba,33,47),(0x11c66b09a8d292887e8,38,53),(0x3766960799286919c38,38,57),(0x4e45c24dae92f9fb688,39,40),(0x9b964c100500d832d0,40,43),(0x8119907f607eeba7bc8,40,44),(0xf01fcdbf0e638f85180,40,50),(0x81e5de93ef279c01f80,40,57),(0xce53bcf64eac34ee30,43,43),(0x12f6252bb0ac6662fbc0,43,45),(0x224bede86029b19fb62,43,50),(0x229898802dd0560ccb0,43,55),(0xa8e422132ee357f34018,45,48),(0x9a5ecbaa84318dea11d8,46,48),(0xa813361efd736adcf091,47,47),(0xf2e8e89fe09d5ee3d613,47,48),(0x18779d6cd71ccc7119eb2,47,50),(0x1fc4f3f7b7e75d9d92d7d,47,55),(0x5bafdb06c2a776a0a75d,47,57),(0x79c578f4acaffc80ed40,48,48),(0x203625e637da54fe81b60,48,50),(0xb1584cdc5d20899eb490,49,57),(0x209b65ad3007bd03dc98,53,55),(0x995af4ef9504584a9618,54,54),(0x9afa8ec2a894712edc50,55,55),(0x6592c47709d472aba110,56,57),(0x1f7f13c7e22c4d3a9758,57,57)]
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
theorem conclusion : AffineWireTree.Solves t1906 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1906

namespace W113Vega13.C08.N1907
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1907
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1907.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,76490,0x1001100111200,[.raw 2 0x1f5f57f 8 0x130020904013302]⟩,⟨2,0x2ffa1,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020133020904]⟩,⟨2,54787,0x110120000110,[.raw 2 0x35dffd7 10 0x1350201390206020306]⟩,⟨2,0x2fbff,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,94956,0x110101000112,[.raw 2 0x35ddfd7 8 0x134020139020304]⟩,⟨2,37517,0x110101001112,[.raw 2 0x35ddf57 8 0x134020304013902]⟩,⟨2,46433,0x111011000211,[.raw 2 0x3575ff5 8 0x133020904013002]⟩,⟨2,0x1ee8b,0x100101211000,[.raw 2 0x37ddd7f 29 0x12f0201e13801c831082b122a0a290a21641a028e1664150a0f08e515]⟩,⟨2,51806,0x1011010200111,[.raw 2 0x1d77fd5 29 0x1e13801c831082b122a0a290a21641a028e1664150a0f08e515012f02]⟩,⟨2,0x19d3e,0x1010010200110,[.raw 2 0x1df7fd7 23 0x1310203a92c0b2b062a3c1f0a1c0a1a32163c1203c211]⟩,⟨2,13522,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1907.length) := [(4570,0,0),(11853,0,1),(9966,0,2),(10779,0,3),(12721,0,4),(10576,0,5),(9963,0,6),(10392,0,7),(10170,0,8),(10570,0,9),(11000,0,10),(10987,0,11),(12637,0,12),(4985,1,1),(11182,1,2),(10802,1,3),(9354,1,4),(10942,1,5),(11444,1,6),(11222,1,7),(11169,1,8),(10947,1,9),(10729,1,10),(10784,1,11),(0x13f45d,1,12),(36742,1,40),(4831,2,2),(10811,2,3),(11373,2,4),(10652,2,5),(10807,2,6),(11491,2,7),(10320,2,8),(10770,2,9),(11478,2,10),(11123,2,11),(11360,2,12),(5393,3,3),(10764,3,4),(10771,3,5),(10776,3,6),(10784,3,7),(10778,3,8),(10767,3,9),(10778,3,10),(10775,3,11),(10775,3,12),(0x4aa1c,3,15),(0x829cb,3,16),(0x22586,3,19),(0x60e32,3,34),(65528,3,43),(4423,4,4),(11031,4,5),(11694,4,6),(11271,4,7),(11389,4,8),(10987,4,9),(10561,4,10),(10696,4,11),(8798,4,12),(5465,5,5),(10625,5,6),(10863,5,7),(10846,5,8),(10740,5,9),(10898,5,10),(10263,5,11),(10618,5,12),(5178,6,6),(10295,6,7),(10621,6,8),(10709,6,9),(10683,6,10),(10682,6,11),(11744,6,12),(0xfe5f6,6,53),(4980,7,7),(11048,7,8),(10758,7,9),(10324,7,10),(10115,7,11),(11125,7,12),(5410,8,8),(10762,8,9),(11122,8,10),(10167,8,11),(10879,8,12),(5377,9,9),(10806,9,10),(10649,9,11),(10919,9,12),(5201,10,10),(10355,10,11),(10473,10,12),(0x1028f7,10,50),(6245,11,11),(11900,11,12),(4813,12,12),(0x6fb58,12,25),(0x2a2942,12,35),(75835,12,43),(0x344ec,12,47),(0x1d01cf,12,50),(0x11d474,12,55),(12228,12,56),(3346,14,29),(85889,17,29),(0x26a1f,18,29),(0x1351fd,18,47),(0x7c1bd,18,55),(36247,18,56),(3838,20,43),(0x229df,20,45),(0x4768e,20,49),(40871,20,55),(30701,20,56),(75038,22,29),(1803,22,43),(58031,23,56),(0x187c7,24,45),(45046,24,56),(0x458b1,25,48),(0x187d7,25,49),(95099,29,32),(25025,29,33),(0x298ba,29,35),(76324,29,45),(56019,29,46),(0x21cb3,29,51),(0x204b9,29,52),(0x37d12,29,55),(25189,34,43),(6176,35,40),(0x5d4fc,35,48),(0x1546eb,36,47),(0x2084ae,36,51),(0xcf91f,36,55),(0x23c90b,36,56),(58,40,43),(20935,43,45),(6782,43,48),(20715,43,57),(0x214696,45,48),(17466,45,50),(0x2cb06,45,53),(0x4e9b0,47,47),(0xb1e60,47,48),(0x9e03d,47,50),(0x143418,47,53),(0x88e3d,47,54),(0xe3e1d,47,55),(0x4fdfa,47,56),(0xe93aa,48,50),(0x1221d2,48,56),(0x42067,49,53),(0x5d729,50,50),(0x2b668,50,56),(0x13f7dd,52,53),(69556,52,55),(0x1b727,53,53),(59891,53,55),(0x4ae3b,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(275,![40,-24,37,0,-40,-2,14,-15,13,4,-22,11,-22]),(33413,![4,0,-3,0,0,1,-2,2,-3,-3,0,2,-2]),(697,![9,-4,4,0,-6,-6,-6,-12,-18,-4,-8,40,19]),(34838,![2,-4,3,0,-4,0,2,-1,2,1,1,0,-2]),(19818,![2,-1,3,0,-2,-2,2,-2,0,0,-2,4,2]),(911,![24,-13,29,0,-23,-18,16,-20,1,3,-22,40,16]),(488,![27,-25,-19,0,-34,4,24,37,2,4,17,4,-40])]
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
theorem conclusion : AffineWireTree.Solves t1907 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1907

namespace W113Vega13.C08.N1908
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1908
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1908.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x1652e575,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020133020904]⟩,⟨2,0x2d8cf64,0x1001100111200,[.raw 2 0x1f5f57f 8 0x130020904013302]⟩,⟨2,0xd5029d1,0x1011010200111,[.raw 2 0x1d77fd5 29 0x2c5310d2b182a0926642301821d5a1a2818028416140e07cf15012f02]⟩,⟨2,0x3b0a2e4,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,0x58a0ef,0x111011000211,[.raw 2 0x3575ff5 8 0x133020904013002]⟩,⟨2,0xb979b3f,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x57e0c44,0x110120000110,[.raw 2 0x35dffd7 13 0x135021938012b012632091909]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1908.length) := [(0xd9dd2,0,0),(0x1b3bb6,0,1),(0x1b389d,0,2),(0x1b3d66,0,3),(0x1b36e7,0,4),(0x1b3c94,0,5),(0x1b3d67,0,6),(0x1b3fe4,0,7),(0x1b3a74,0,8),(0x1b3bab,0,9),(0x1b3d8d,0,10),(0x1b3e53,0,11),(0x1b3c9b,0,12),(0xd9f9a,1,1),(0x1b3dd2,1,2),(0x1b3b41,1,3),(0x1b3a67,1,4),(0x1b3a73,1,5),(0x1b3aef,1,6),(0x1b3997,1,7),(0x1b3a1e,1,8),(0x1b3b4c,1,9),(0x1b3e17,1,10),(0x1b39d5,1,11),(0x7da60698,1,12),(0x1f5e7a7,1,40),(0xd9e99,2,2),(0x1b3bb4,2,3),(0x1b3c29,2,4),(0x1b3be0,2,5),(0x1b3a91,2,6),(0x1b39ff,2,7),(0x1b3ce2,2,8),(0x1b3bde,2,9),(0x1b3dc7,2,10),(0x1b3826,2,11),(0x1b3d25,2,12),(0xd9d9f,3,3),(0x1b3db8,3,4),(0x1b3ae0,3,5),(0x1b3ac2,3,6),(0x1b3add,3,7),(0x1b3aeb,3,8),(0x1b3a2f,3,9),(0x1b3ac4,3,10),(0x1b3af7,3,11),(0x1b3aab,3,12),(0x4605f40,3,13),(0xf1e8dc2,3,24),(0x768ad79,3,37),(0x3c952b,3,41),(0x1c8f7156,3,48),(0xd9d4a,4,4),(0x1b3d24,4,5),(0x1b3c4c,4,6),(0x1b3a18,4,7),(0x1b3ead,4,8),(0x1b3b40,4,9),(0x1b3da6,4,10),(0x1b3c02,4,11),(0x1b3d6f,4,12),(0xd9db0,5,5),(0x1b3b52,5,6),(0x1b3b25,5,7),(0x1b3b9f,5,8),(0x1b3b8f,5,9),(0x1b3a6a,5,10),(0x1b3b0d,5,11),(0x1b3a88,5,12),(0xd9dbf,6,6),(0x1b3cb6,6,7),(0x1b3ac3,6,8),(0x1b3c0c,6,9),(0x1b3a14,6,10),(0x1b3baa,6,11),(0x1b3a67,6,12),(0xd9f89,7,7),(0x1b38dd,7,8),(0x1b3b97,7,9),(0x1b3808,7,10),(0x1b3fa9,7,11),(0x1b3922,7,12),(0x10b25656,7,29),(0xd9ef7,8,8),(0x1b3b94,8,9),(0x1b3acd,8,10),(0x1b39a5,8,11),(0x1b3a53,8,12),(0xd9f14,9,9),(0x1b3a43,9,10),(0x1b3bc8,9,11),(0x1b3b90,9,12),(0xd715b49,9,20),(0x4eaf083,9,29),(0x1b4340bf,9,45),(0x92855e,9,49),(0x1436c2b06,9,56),(0xd9f6d,10,10),(0x1b35de,10,11),(0x1b3c85,10,12),(0xda0a1,11,11),(0x1b38f0,11,12),(0xd9ebe,12,12),(0x130acf071,12,35),(0x895ed49,12,43),(0x9d9ac1,12,44),(0x471028a,12,47),(0x685b39ad,12,50),(0x5d24503c,12,55),(0x2020dec5,13,48),(0x17245a2,14,29),(0x5e645b,14,40),(0x3f845ea,14,56),(0x40713de,18,29),(0x8af567d,18,47),(0x57418b6,18,50),(0xa9ec99f,18,55),(0x39f9577,20,43),(0x3f038d26,20,45),(0xa6c1f65,20,49),(0xb09a36,20,53),(0x24c2f9e,20,55),(0x2ff5b7,21,29),(0x576c74,21,53),(0x8a0ab64,22,53),(0x188cdfa,23,29),(0x222c08fa,24,45),(0xe3b9efb,25,48),(0xbdcdb6a,26,29),(0x723926c,28,29),(0x549458d,29,30),(0x9df2e6d,29,35),(0x6115a9,29,38),(0xcd1c8,29,42),(0x47b19c6,29,55),(0xbfaf475,30,53),(0x7f1bea3,31,53),(0x1406c254,32,53),(0x1896f1d,32,56),(0x2e18d90,35,40),(0x415d962f,35,48),(0x318cc583,35,56),(0x33bb4d90,36,50),(0xd49bc2c,37,50),(0xa7458a,38,56),(0x1d81f7,40,43),(0x36335c6,40,44),(0x209b76,40,47),(0x105f268,40,50),(0x17829c2,40,51),(0xc7af92,40,55),(0x230eee,43,43),(0x23c6068,43,48),(0x20b7a7f,43,49),(0x8e9fef5f,44,48),(0x2367c5f4,44,56),(0x60aa3210,45,48),(0xdcf171,45,56),(0x36fc4e8,47,47),(0x57e10d9a,47,48),(0x1518607b,47,50),(0x2acf6053,47,55),(0x37c48892,48,50),(0x425f82c1,48,55),(0xe1140d,49,56),(0x6eea6b6,50,56),(0x430e95f9,51,56),(0x3a6dc047,52,53),(0x15bc7dd0,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xa351a,![18,-30,-2,0,-22,15,20,19,16,0,29,-40,-38]),(0xe62db,![18,-19,40,-2,-20,-6,14,-33,-6,-6,-4,19,-3]),(0x93487,![14,-15,-21,0,-16,2,10,34,-11,5,-28,40,-16]),(0x3c5464,![40,29,-5,1,-15,-12,-2,10,-38,-17,20,-9,12]),(0x2216cf,![11,-11,-5,12,26,-3,-13,-6,3,-40,-7,2,-17])]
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
theorem conclusion : AffineWireTree.Solves t1908 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1908

namespace W113Vega13.C08.N1910
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1910
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1910.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x6130b6c,0x100101211000,[.raw 2 0x37ddd7f 29 0x12f0202c5310d2b182a0926642301821d5a1a2818028416140e07cf15]⟩,⟨2,0x146662b9,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020133020904]⟩,⟨2,0x3fc5747,0x101101211001,[.raw 2 0x375dd7d 23 0x3a92c0b2b062a3c1f0a1c0a1a32163c1203c211013102]⟩,⟨2,0x6e01aac,0x121101011001,[.raw 2 0x375dd7d 11 0x1936012b01281907013102]⟩,⟨2,0x146c55c,0x1001100111200,[.raw 2 0x1f5f57f 8 0x130020904013302]⟩,⟨2,0xba02d3b,0x110110002110,[.raw 2 0x35d7fd7 6 0x13202013502]⟩,⟨2,0x62a2ea0,0x1011010200111,[.raw 2 0x1d77fd5 29 0x2c5310d2b182a0926642301821d5a1a2818028416140e07cf15012f02]⟩,⟨2,0x333c8b0,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1910.length) := [(0x56aa7,0,0),(0xad275,0,1),(0xad2c5,0,2),(0xad538,0,3),(0xacf76,0,4),(0xad3fe,0,5),(0xad3fb,0,6),(0xad411,0,7),(0xad031,0,8),(0xad880,0,9),(0xad5c3,0,10),(0xad125,0,11),(0xad432,0,12),(0x56a58,1,1),(0xad2ec,1,2),(0xad3d9,1,3),(0xad5dd,1,4),(0xad209,1,5),(0xad01e,1,6),(0xad22a,1,7),(0xad2b4,1,8),(0xad07b,1,9),(0xad0d4,1,10),(0xad560,1,11),(0xad3a3,1,12),(0x34f6037d,1,49),(0x43ea708c,1,50),(0x56961,2,2),(0xad403,2,3),(0xad363,2,4),(0xad2db,2,5),(0xad1d2,2,6),(0xad2d8,2,7),(0xad374,2,8),(0xad205,2,9),(0xad376,2,10),(0xad3aa,2,11),(0xad22d,2,12),(0x56b59,3,3),(0xad04c,3,4),(0xad302,3,5),(0xad165,3,6),(0xad52b,3,7),(0xad05e,3,8),(0xad4bf,3,9),(0xad381,3,10),(0xad273,3,11),(0xad329,3,12),(0x1ed95a96,3,13),(0x53c13b9,3,38),(0x6bafd8af,3,49),(0x568ca,4,4),(0xad25c,4,5),(0xad5ad,4,6),(0xad1d9,4,7),(0xad2d0,4,8),(0xad5c3,4,9),(0xad235,4,10),(0xad51d,4,11),(0xad507,4,12),(0x569cb,5,5),(0xad39d,5,6),(0xad315,5,7),(0xad29d,5,8),(0xad3c2,5,9),(0xad32b,5,10),(0xad14f,5,11),(0xad335,5,12),(0x569a5,6,6),(0xad16c,6,7),(0xad404,6,8),(0xad12b,6,9),(0xad306,6,10),(0xad134,6,11),(0xad291,6,12),(0x56a6f,7,7),(0xad38a,7,8),(0xad2d9,7,9),(0xad536,7,10),(0xad1ce,7,11),(0xad05d,7,12),(0x56b5d,8,8),(0xad017,8,9),(0xad35e,8,10),(0xad310,8,11),(0xad034,8,12),(0x56a17,9,9),(0xad1db,9,10),(0xace51,9,11),(0xad3d4,9,12),(0x1890a3c,9,53),(0x569e7,10,10),(0xad0b6,10,11),(0xad075,10,12),(0x56bfc,11,11),(0xad37b,11,12),(0xdfbdcb20,11,53),(0x56b9d,12,12),(0x272e2fe1,12,14),(0xe9974b92,12,35),(0x10e2481c,12,43),(0x5fcfa965,12,47),(0x49771e9e,12,49),(0x2dafb3b4,12,50),(0x17b36991,12,54),(0x1a73f522,13,48),(0x42d13fe,13,50),(0x20007a4f,14,36),(0x1ae701c8,14,47),(0x17fd2616,16,50),(0x1adf7c6,18,47),(0x4ad7532,18,49),(0x13efc337,18,54),(0x8cba43,20,38),(0x2726a5e,20,43),(0x20922e11,20,49),(0x6dc2733,20,50),(0x7a8e76a,20,54),(0x11ac3a5b,22,49),(0x4991dbe,24,29),(0xa355136,24,36),(0x1619a8,24,40),(0x12652379,24,47),(0x1c8c13d4,24,48),(0x2bd61232,24,53),(0x922db7,25,40),(0x46f361d,25,49),(0x1df3bd,29,38),(0x15d11b3,29,43),(0x143cea8a,29,47),(0x11c9863f,29,50),(0xf43852e,29,51),(0x65e10b0,29,53),(0x54300f8,29,54),(0x41ed6e1,34,43),(0x616e916,34,49),(0x36dd51cd,34,54),(0xd9a56615,35,36),(0x16e8222,35,48),(0x5863e98,36,38),(0x84b2558,36,43),(0x11624d7f,36,47),(0x733e2ed0,36,49),(0x93bc19cc,36,54),(0x1a041a8b,37,47),(0x1757e57b,37,53),(0x71bea7,38,53),(0x10ca69,40,43),(0x1ab1749,40,47),(0x8dbc8b,40,54),(0x23b92,43,43),(0x46c0be,43,45),(0x26211a9,43,47),(0x1c6b146,43,48),(0x674f702,43,53),(0x978957,44,48),(0x16da844,45,50),(0x4a9ea8f,46,48),(0x3a7fb3a8,47,47),(0x90532546,47,48),(0x15f79d60,48,49),(0x4974cea7,48,50),(0x11f6869a,48,54),(0x14702758,49,53),(0x3e3d1c36,50,53),(0x48be9e4,50,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x5362e,![12,-36,0,-11,-17,11,21,18,24,2,26,-40,-34]),(0xae2dd7,![4,-2,2,0,-4,2,0,-4,-2,-1,1,4,-1]),(0x289f9,![3,-3,-23,40,5,6,-35,-7,-4,25,35,-2,-5]),(0x26c98d,![7,-10,-8,-9,0,14,23,-17,-18,40,-7,-22,37]),(0x30b708e,![2,-2,1,-3,-3,2,1,1,2,0,0,-2,-4]),(0x68acd,![37,-12,21,9,-35,-3,29,-10,-35,-38,-4,40,21]),(0xc95e1,![28,-5,-4,40,-12,5,-22,14,-22,27,19,-16,-2]),(0xfd3fb,![30,-15,-4,3,38,-7,-27,-2,-1,-40,-12,-9,-19])]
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
theorem conclusion : AffineWireTree.Solves t1910 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1910

namespace W113Vega13.C08.N1913
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1913
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1913.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,59841,0x100101211000,[.raw 2 0x37ddd7f 29 0x12f0202c5310d2b182a0926642301821d5a1a2818028416140e07cf15]⟩,⟨2,0x2942d,0x100101112000,[.raw 2 0x37dd5ff 8 0x12f020138020904]⟩,⟨2,0x38a8f,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020133020904]⟩,⟨2,7482,0x1010010001112,[.raw 2 0x1df7f57 11 0x13802192c012b012a1907]⟩,⟨2,96581,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13802012c02]⟩,⟨2,0x186b5,0x1011010200111,[.raw 2 0x1d77fd5 29 0x2c5310d2b182a0926642301821d5a1a2818028416140e07cf15012f02]⟩,⟨2,1171,0x1011010020111,[.raw 2 0x1d77fd5 21 0x19381931012b0126141d0a1a0a180a0e3211012f02]⟩,⟨2,43935,0x110011000211,[.raw 2 0x35f5ff5 8 0x133020130020904]⟩,⟨2,77506,0x111011000211,[.raw 2 0x3575ff5 8 0x133020904013002]⟩,⟨2,79768,0x101101211001,[.raw 2 0x375dd7d 23 0x3a92c0b2b062a3c1f0a1c0a1a32163c1203c211013102]⟩,⟨2,23528,0x110120001110,[.raw 2 0x35dff57 10 0x1320201360209020606]⟩,⟨2,68539,0x110110002110,[.raw 2 0x35d7fd7 6 0x13202013502]⟩,⟨2,34124,0x110101000112,[.raw 2 0x35ddfd7 12 0x1340201380136012c020908]⟩,⟨2,6420,0x110101001112,[.raw 2 0x35ddf57 12 0x1380134012c060136020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1913.length) := [(19301,0,0),(37230,0,1),(38318,0,2),(38438,0,3),(37786,0,4),(38116,0,5),(38854,0,6),(38434,0,7),(38265,0,8),(38041,0,9),(38361,0,10),(38103,0,11),(38057,0,12),(19926,1,1),(38059,1,2),(37839,1,3),(39140,1,4),(38573,1,5),(36864,1,6),(37897,1,7),(38031,1,8),(38476,1,9),(37613,1,10),(38209,1,11),(38794,1,12),(35178,1,38),(19279,2,2),(38530,2,3),(38211,2,4),(37826,2,5),(38439,2,6),(37680,2,7),(37907,2,8),(38070,2,9),(37996,2,10),(38941,2,11),(38461,2,12),(19277,3,3),(38045,3,4),(37780,3,5),(38729,3,6),(37846,3,7),(37979,3,8),(38028,3,9),(38128,3,10),(38851,3,11),(38367,3,12),(19384,4,4),(38319,4,5),(37498,4,6),(37909,4,7),(37871,4,8),(38357,4,9),(37751,4,10),(38415,4,11),(38752,4,12),(19209,5,5),(37989,5,6),(38748,5,7),(38555,5,8),(38324,5,9),(38324,5,10),(37499,5,11),(37963,5,12),(0x25f595,5,56),(19562,6,6),(38069,6,7),(38265,6,8),(37985,6,9),(38687,6,10),(38557,6,11),(0x2d1328,6,12),(9928,6,25),(0x1041eb,6,54),(19474,7,7),(38715,7,8),(38292,7,9),(38784,7,10),(37091,7,11),(37381,7,12),(19305,8,8),(38281,8,9),(38652,8,10),(37540,8,11),(37660,8,12),(19165,9,9),(38215,9,10),(38028,9,11),(38195,9,12),(0x1db89b,9,20),(0xc33b4,9,37),(4513,9,40),(0x37cb18,9,54),(19294,10,10),(37642,10,11),(37761,10,12),(19903,11,11),(39024,11,12),(0x4236a,11,56),(19360,12,12),(90439,12,43),(32124,13,29),(35416,13,47),(0x47b01,13,48),(0x8c061,13,56),(23839,14,14),(0x33902,15,47),(82501,15,56),(37128,16,29),(0x68a0b,17,47),(29851,19,29),(45790,20,43),(0x36761,20,44),(0x8a3b2,20,49),(0x76569,20,55),(99042,21,29),(0x318cb,23,50),(2248,24,24),(0x8bc55,24,44),(0x71b28,24,45),(0x4d36a,24,48),(0x3b300,24,49),(42707,25,29),(0x34ecf,25,37),(39326,25,49),(0x38d8f,26,29),(0x59c30,26,56),(0x1ab2a,28,29),(24766,28,50),(23824,28,56),(0x19937,29,30),(0x19e48,29,31),(0x210b5,29,32),(12648,29,38),(4333,29,42),(23251,29,43),(0x3cf91,32,47),(0x1299e7,34,56),(0xa4119,35,54),(0x181c4a,36,49),(0x808f6,36,50),(0x2bc57,37,53),(0x6874b,37,55),(32496,38,47),(35149,38,48),(0xca5b8,39,49),(29505,40,50),(40691,43,47),(20332,43,48),(29815,43,50),(0x19cdc,43,54),(0x7feb9,44,54),(0x49f7f,45,54),(0xc018a,46,56),(0x1fb47,47,49),(0x1e82a,48,48),(0xd23a5,48,49),(0xfacb2,48,50),(0x60d21,49,49),(0x73eed,50,52),(0xdeb33,53,54),(52064,54,55),(0xe2052,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(699,![20,-40,-14,-5,-29,11,24,35,24,-2,29,-39,-35]),(180,![16,-11,-1,13,-5,32,-40,-34,-18,1,23,6,-28]),(5219,![2,-4,2,3,-2,-2,4,-2,-1,-1,0,4,1]),(191,![19,-40,21,26,-16,-23,36,-21,-12,-12,0,37,5])]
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
theorem conclusion : AffineWireTree.Solves t1913 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1913

namespace W113Vega13.C08.N1914
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1914
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1914.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x61d0c6a,0x210010001111,[.raw 2 0x3df7f55 8 0x137020138020c04]⟩,⟨2,0x4bf9ef9,0x1210010001111,[.raw 2 0x1df7f55 8 0x137020c04013802]⟩,⟨2,0x316b63d,0x201101110000,[.raw 2 0x3f5d5ff 8 0x138020137020c04]⟩,⟨2,0x3bf9d67,0x1201101110000,[.raw 2 0x1f5d5ff 8 0x138020c04013702]⟩,⟨2,0x4ecb4b,0x1001100111200,[.raw 2 0x1f5f57f 8 0x130020904013302]⟩,⟨2,0x8b75bf1,0x110011000211,[.raw 2 0x35f5ff5 8 0x133020130020904]⟩,⟨2,0x38e79c1,0x100101211000,[.raw 2 0x37ddd7f 28 0x12f02193801af31072b0c2a05263c1d321a0a18018c160a0e03f415]⟩,⟨2,0xd649eba,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020133020904]⟩,⟨2,0x74f8afb,0x101101211001,[.raw 2 0x375dd7d 23 0x3a92c0b2b062a3c1f0a1c0a1a32163c1203c211013102]⟩,⟨2,0x113987c,0x110120001110,[.raw 2 0x35dff57 10 0x1320201360209020606]⟩,⟨2,0x300e794,0x110101001112,[.raw 2 0x35ddf57 12 0x13501340132060136020904]⟩,⟨2,0x48a8038,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1914.length) := [(44409,0,0),(90311,0,1),(89918,0,2),(89239,0,3),(89097,0,4),(88224,0,5),(88450,0,6),(88629,0,7),(88642,0,8),(88914,0,9),(88740,0,10),(89330,0,11),(89330,0,12),(44024,1,1),(88352,1,2),(89319,1,3),(88802,1,4),(88656,1,5),(89083,1,6),(90319,1,7),(89601,1,8),(89277,1,9),(89965,1,10),(88107,1,11),(87970,1,12),(0x184d0507,1,49),(44398,2,2),(89228,2,3),(88913,2,4),(88497,2,5),(88881,2,6),(89832,2,7),(89498,2,8),(89321,2,9),(89637,2,10),(88617,2,11),(88393,2,12),(44984,3,3),(88466,3,4),(88213,3,5),(88640,3,6),(89906,3,7),(89455,3,8),(89472,3,9),(89676,3,10),(88978,3,11),(88855,3,12),(44156,4,4),(89987,4,5),(89829,4,6),(89520,4,7),(89027,4,8),(88623,4,9),(89159,4,10),(87967,4,11),(87879,4,12),(45135,5,5),(89393,5,6),(87837,5,7),(88576,5,8),(88559,5,9),(88231,5,10),(89511,5,11),(89966,5,12),(44455,6,6),(88028,6,7),(88678,6,8),(88814,6,9),(88492,6,10),(89748,6,11),(90065,6,12),(0x17a87e89,6,29),(0x9294401b,6,50),(0x2f7fcbfe,6,52),(0x1d4375e3,6,54),(44236,7,7),(88775,7,8),(89270,7,9),(88756,7,10),(90092,7,11),(90163,7,12),(44508,8,8),(89290,8,9),(88914,8,10),(89668,8,11),(89642,8,12),(44705,9,9),(89280,9,10),(89348,9,11),(89257,9,12),(0x5e786b6,9,20),(44444,10,10),(89770,10,11),(89687,10,12),(44187,11,11),(88085,11,12),(43915,12,12),(0x98f58f6,12,43),(0x70dd10ae,12,49),(0xafd7d516,12,53),(0x4ca52ba6,12,55),(0x57df3e4,13,20),(0x15f42aa3,13,48),(0x64f8613,13,52),(0x2420fd1c,14,47),(0xdce0577,14,49),(0x2aeaccd,17,29),(0x965a3e1,18,29),(0x232408f,20,43),(0x3a945642,20,49),(0x29b23fe1,20,56),(0x29babee,23,29),(0x6b018de,24,45),(0x1107e381,24,48),(0x1b115125,24,49),(0x4f42453,24,53),(0xc81dc9f,25,29),(0x689672,25,40),(0x7a6940c,25,49),(0xab6646c,25,54),(0xd22693d,29,32),(0x1d928349,29,35),(0x296f0,29,42),(0x3c1add,29,43),(0xa5dfeee,29,47),(0x24d9c3ba,29,51),(0xcef79e9,29,54),(0x64833ef,29,56),(0x4ec10a3f,34,47),(0xa183c89f,36,50),(0x405799bc,36,51),(0x604ec9a,36,55),(0x1d03b55f,36,56),(0x58c6424,37,55),(0x5c5b9a,38,39),(0x8490d5,38,48),(0x6118e78,38,50),(0x83fb3e4,38,53),(0x4add8,40,43),(0xe28f88,40,47),(0x36502a2,40,50),(0x1672dbe,43,47),(0x107487d,43,48),(0x13e5e4f,43,49),(0x46b2c84,43,50),(0x3d45938,43,54),(0x1b341f39,44,48),(0x7051b067,45,50),(0x229c1cc2,46,47),(0x7a46c4df,47,48),(0x1d930f45,47,52),(0x3a8e6cc8,47,53),(0x26c2eea9,47,54),(0x17a990e7,47,56),(0x40c92895,48,49),(0x42fd9a45,48,50),(0x35c9fa7f,48,56),(0x17de3f98,49,49),(0x2f95eabe,49,53),(0x209cc1aa,50,50),(0x2f16c3a7,51,54),(0x579f668c,53,54),(0x14f1e9a1,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(16660,![17,-37,-28,-1,-18,13,12,40,20,0,31,-32,-30]),(0xbc982,![14,-10,-4,-2,-30,18,28,24,6,4,7,-26,-40]),(0x8d7d2d2,![1,1,0,0,-2,-1,4,1,-2,-2,-1,2,2]),(0x69e98,![11,19,19,29,-18,-40,-20,22,11,16,17,3,-5]),(0x3ac5d49,![2,-3,0,-2,-4,1,2,2,-2,-1,0,3,-3]),(0x17f7ab1,![3,0,-4,2,1,1,-1,4,0,-2,2,-4,-3]),(0x2f4be,![28,-5,-38,22,14,5,-5,36,0,-18,24,-40,-27])]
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
theorem conclusion : AffineWireTree.Solves t1914 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1914

namespace W113Vega13.C08.N1915
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1915
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1915.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,93386,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1370135013206013302]⟩,⟨2,64580,0x100101211000,[.raw 2 0x37ddd7f 29 0x12f0202c5310d2b182a0926642301821d5a1a2818028416140e07cf15]⟩,⟨2,28811,0x1001100111200,[.raw 2 0x1f5f57f 8 0x130020904013302]⟩,⟨2,0x3793d,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020133020904]⟩,⟨2,0x3032b,0x110012001111,[.raw 2 0x35f7f55 10 0x1350133013206013702]⟩,⟨2,83029,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,42278,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,68394,0x1011010200111,[.raw 2 0x1d77fd5 29 0x2c5310d2b182a0926642301821d5a1a2818028416140e07cf15012f02]⟩,⟨2,54677,0x101101211001,[.raw 2 0x375dd7d 23 0x3a92c0b2b062a3c1f0a1c0a1a32163c1203c211013102]⟩,⟨2,82168,0x110101001112,[.raw 2 0x35ddf57 12 0x13501340132060136020904]⟩,⟨2,57612,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1915.length) := [(36731,0,0),(70952,0,1),(71488,0,2),(71654,0,3),(72439,0,4),(71877,0,5),(72162,0,6),(72328,0,7),(72126,0,8),(71567,0,9),(71818,0,10),(70954,0,11),(70894,0,12),(35591,1,1),(72052,1,2),(72120,1,3),(71951,1,4),(72771,1,5),(71158,1,6),(71148,1,7),(71342,1,8),(72119,1,9),(71688,1,10),(74242,1,11),(71768,1,12),(10100,1,13),(41753,1,38),(57546,1,51),(36628,2,2),(71961,2,3),(71634,2,4),(71388,2,5),(72823,2,6),(71076,2,7),(71897,2,8),(71915,2,9),(71372,2,10),(72573,2,11),(72440,2,12),(35982,3,3),(71592,3,4),(72031,3,5),(72093,3,6),(72027,3,7),(72041,3,8),(72141,3,9),(72068,3,10),(72043,3,11),(72033,3,12),(88049,3,45),(0x13ff8d,3,48),(36942,4,4),(71623,4,5),(70787,4,6),(70862,4,7),(71061,4,8),(71514,4,9),(71215,4,10),(72673,4,11),(72216,4,12),(35720,5,5),(72526,5,6),(73010,5,7),(72238,5,8),(71740,5,9),(72219,5,10),(71130,5,11),(72660,5,12),(36218,6,6),(71917,6,7),(72608,6,8),(72445,6,9),(72374,6,10),(71162,6,11),(70761,6,12),(36583,7,7),(72711,7,8),(72343,7,9),(72882,7,10),(70955,7,11),(70640,7,12),(0x101d3f,7,50),(36255,8,8),(72125,8,9),(72316,8,10),(71370,8,11),(71237,8,12),(35931,9,9),(71939,9,10),(72097,9,11),(72329,9,12),(0x415cb2,9,53),(0x1ab814,9,54),(36138,10,10),(71772,10,11),(71766,10,12),(41581,10,43),(35875,11,11),(73933,11,12),(36011,12,12),(70948,12,43),(19853,12,47),(0xa92cb,12,53),(0x2d96d,13,45),(0x4e7fe,13,48),(0x1949d,13,49),(0x80f59,13,53),(0x692f9,14,47),(0x523ad,14,49),(0xbbc1c,15,50),(7085,20,43),(0x10b302,20,49),(0x2b737,21,29),(0x216c3,21,49),(11268,22,43),(77793,22,49),(0x22fc1,23,49),(0x6c851,24,49),(0x1fd56,25,29),(0x22394,25,52),(0x74c96,25,54),(0xc92b3,26,50),(80992,27,29),(0x304d6,27,50),(0xce0c6,28,50),(40571,29,34),(4263,29,38),(12665,29,41),(15084,29,43),(10465,29,44),(0x1eb1f,29,46),(0x61454,29,49),(0x22849,29,54),(0x625fe,29,55),(0x2a70a,31,50),(36720,32,47),(0x61cc3,32,50),(0x371990,34,53),(0x16229d,35,48),(0xd6efc,35,52),(0x1d45f0,35,54),(73029,36,43),(5174,38,45),(3417,38,48),(15685,38,50),(86379,38,53),(0x4b2eb,39,54),(1693,40,43),(35584,40,47),(15345,40,53),(290,43,43),(30989,43,45),(72070,43,48),(27749,43,50),(20487,43,54),(0x1220cb,45,48),(0x2ff04,46,50),(0x1a855d,46,55),(0x3c5ef,47,47),(0x1dc803,47,48),(0x3eed2,47,52),(0xcdc90,47,55),(0x4d76e,50,51),(8411,53,53),(0x92f3c,53,54),(0x6bfb6,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(33497,![2,-3,-2,0,-3,1,2,4,2,0,2,-4,-3]),(454,![25,-25,-16,0,-27,10,24,39,25,1,17,-40,-34]),(280,![4,40,-2,0,6,-29,14,13,4,-7,0,-37,33]),(383,![4,19,21,0,1,20,-40,-28,4,27,20,-40,-16]),(105,![4,-8,40,0,-12,-12,27,-20,6,2,-11,-4,-5])]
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
theorem conclusion : AffineWireTree.Solves t1915 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1915

namespace W113Vega13.C08.N1916
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1916
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1916.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x26a1292a40c75c3,0x100101211000,[.raw 2 0x37ddd7f 33 0x12f02323402c531322e0d2b182a092601821d5a1a14180284161415140e07cf19]⟩,⟨2,0x5901446b0b8ef3e,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x255dcb3e5a7add2,0x1001100111200,[.raw 2 0x1f5f57f 8 0x130020904013302]⟩,⟨2,0x199c188db4d8166,0x1011010200111,[.raw 2 0x1d77fd5 33 0x323402c531322e0d2b182a092601821d5a1a14180284161415140e07cf19012f02]⟩,⟨2,0x3be540845eaf70,0x1001021110001,[.raw 2 0x1f7d5fd 13 0x1934012b012a32061909013202]⟩,⟨2,0x2a73b835d3fcc88,0x1001010121100,[.raw 2 0x1f7775f 27 0x1340202041e31192f012b0a2402210a1f161d0212020d280c3c15]⟩,⟨2,0x7c0afba284ae52,0x1001020110001,[.raw 2 0x1f7f5fd 13 0x1934012b012a19070132020604]⟩,⟨2,0x14ba2a7fcf99582,0x1000100121100,[.raw 2 0x1fdf75f 26 0x130027d347d33012b0126141e3c1d0a1c0a1b141a1e0d01c815]⟩,⟨2,0x32ad49167a8d9dc,0x110021000111,[.raw 2 0x35fdfd5 19 0x133020a340a24011d011b0118011401120a0f]⟩,⟨2,0x7a2124f6637b97,0x100101121000,[.raw 2 0x37dd77f 28 0x12f0264347d310b2b01263221321d0a1a32183c14640e0a0d029317]⟩,⟨2,0x315e360d8e6cf0,0x110101020111,[.raw 2 0x35ddfd5 23 0x193319311930012b012614210a1d0a1b0a134b13013402]⟩,⟨2,0xb8f70e4dfaa472,0x110120001110,[.raw 2 0x35dff57 13 0x132021934012b012a32061909]⟩,⟨2,0xc28228609a3846,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x1416923e5984176,0x1001010121000,[.raw 2 0x1f7777f 23 0x13402193319311930012b012614210a1d0a1b0a134b13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1916.length) := [(0x5845a1cde632958,1,12),(0xf44128e27d4a6c8,3,16),(0x9123f2530bcb56,3,40),(0x3f9623cf63d62,3,43),(0x1217fcf4548cad6,6,42),(0x97cc4e2d4fbd234,11,14),(0x3c0ec159a7a3734,12,26),(0x1288d2a806b30af8,12,33),(0x26154f351f52fa1,13,47),(0x27c59e4cd659b56,13,48),(0xf3bb94872edfda,14,14),(0x21108fc381a01e4,14,16),(0x3b69f9035bd8f84,14,18),(0x3106d6a69da1f98,14,19),(0x4310b04e86cb59,14,43),(0xdbe15fbe473340,14,45),(0x4feeeac8352fe0,16,43),(0x4c84d8a1bbea36a,16,50),(0x7b231b41cf04dfb,17,47),(0x3a58f55e20375c6,17,48),(0x25f7cbd84a88e8,17,49),(0x7dc99e9a013a850,17,52),(0x13bc2e1b2c7fcd4,18,25),(0xc49886b6c01530,18,29),(0xa3d01d26241d5e,18,43),(0xd209f0aa0456353,18,47),(0x11248cf6ad88110,18,50),(0x1f234400dad355c,19,29),(0x465d50aa1251b66,20,20),(0x49f2c60398c4b0,20,22),(0x4d13a8009f21d9,20,43),(0xd84cca9194f5120,20,49),(0x140684c29f55e348,20,52),(0x1c24a7069579134,21,29),(0x51b34a1acd4c2fc,21,52),(0x131634253f27a8,22,22),(0xab4120e1b9122e,22,43),(0x597440cdc2e8c80,22,49),(0x3630dde6d47206a,22,52),(0x5294c64781ffc0,23,52),(0x3434bc8461ff68,24,48),(0x17df4539c8e2f0c,24,49),(0x23e5658878c8b6c,25,29),(0x1df921e7e2f2c8,25,48),(0x8309bd5ebc8bb0e,25,52),(0x72572088c68fa6e,26,48),(0x15ed888ff88e008,26,49),(0x28f20747fc09388,28,29),(0x2b6fa9b3d85df40,29,29),(0x65a74262b1306c,29,32),(0x15eecb5c0aa6028,29,33),(0x95f44e37a3e5e,29,41),(0x746a460f766074,29,43),(0x1024083f3d54ce42,29,45),(0x734354952fc38b4,29,48),(0x20d53126ce4232,31,40),(0x1ec9a972cc52de,31,43),(0x42e03f63557f524,32,48),(0x98595950e56082,33,48),(0xf93c0dd22782108,36,46),(0x15596bb57628ccc8,36,47),(0x2bdb111ff11c01,38,47),(0x3824f1f6b21593,38,52),(0x1c1152a3cd829,40,43),(0x4a93849a966453,40,52),(0x3539340e6a3451,41,47),(0x9f56e88ac9aad1,42,47),(0x9fde5b072dd2c9,43,47),(0x53cfd2e657116a,43,50),(0x27cdc55e989746c,43,52),(0xab6921507dba17c,45,50),(0xad74c59f16d3d3b,46,48),(0x18c66e43e8dd5292,47,50),(0x196670b309d24405,48,49),(0x670305029eb63c7,48,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t1916 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1916

namespace W113Vega13.C08.N1922
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1922
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1922.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x218921cf41bedbca48ac,0x1102111000,[.raw 2 0x3f5f57f 25 0x13502053219310530192f012b0c1f0210160e020d280c3715]⟩,⟨2,0x1ff2bdfa198a90358aa0,0x100101211000,[.raw 2 0x37ddd7f 31 0x12f02323402c531322e0d2b182a092601821d5a1a1418029816140e07cf17]⟩,⟨2,0x324d5a1a00a953e1b7ac,0x1000100121100,[.raw 2 0x1fdf75f 26 0x130027d37052b0220341e321d021c041b041a300e080d018c15]⟩,⟨2,0xda862b5cfea90b84796,0x1101001210001,[.raw 2 0x177ddfd 8 0x132020b04012702]⟩,⟨2,0x844ccb703ed8ff2cd8e,0x1001001210001,[.raw 2 0x1f7ddfd 25 0x132020a3705310a2e0a22041f041e041d021b021604101915]⟩,⟨2,0x8bb5689cd36b2d4af1c,0x1110010200111,[.raw 2 0x15f7fd5 33 0x492b252a01280dd62314200a1e141a0a160a1305da1002f20e0a0d0ea119013502]⟩,⟨2,0x2116331b074a47ebd1c4,0x1110012000111,[.raw 2 0x15f7fd5 25 0x53219310530192f012b0c1f0210160e020d280c3715013502]⟩,⟨2,0x2c6364d791dd05ff59de,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x172d261f290f94dd3c80,0x1001010121100,[.raw 2 0x1f7775f 44 0x1e371935192e192d012b0220021a0c18160e3c1305321931192f012b0a2402210a1f161d0210020d280c3c17]⟩,⟨2,0x9c3ecb9f030d6ebf76,0x1011010200111,[.raw 2 0x1d77fd5 31 0x323402c531322e0d2b182a092601821d5a1a1418029816140e07cf17012f02]⟩,⟨2,0x38ff355b4d5752c3702,0x100101211001,[.raw 2 0x37ddd7d 23 0x2ac2f092b042a281f0a1e2816321202c50f0131020904]⟩,⟨2,0xd3fa5f0143b497fe0c4,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020132020b04]⟩,⟨2,0x9d5dab03183b84fa6be,0x111011020011,[.raw 2 0x3575ff5 26 0x7d37052b0220341e321d021c041b041a300e080d018c15013002]⟩,⟨2,0x37bc7c4d374c36d7b00,0x110101020111,[.raw 2 0x35ddfd5 35 0x7d340390317d2e102b052a062601fa2402c021641d6e1b3c133211320e079d1b013702]⟩,⟨2,0x8abb08a7579aae5998e,0x1001010121000,[.raw 2 0x1f7777f 35 0x137027d340390317d2e102b052a062601fa2402c021641d6e1b3c133211320e079d1b]⟩,⟨2,0x231a91d7b75b12a1c216,0x1001020111000,[.raw 2 0x1f7f57f 31 0x13702193419310b2b012a03f4240a211e1f641e781b0a130a0f640e04d819]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1922.length) := [(0x907081651f93ef2f41a,3,38),(0xbc65f15f70a4d17de38,3,41),(0x1005d0be413d10565a44,9,42),(0x1a7455d40b6dd82d0a82,12,43),(0xa15c79e508653c7ea98,13,29),(0x230ddc87a2cec3d8bca,13,43),(0xfa89054862cff752796,13,51),(0x55893204fa46a31cde06,13,55),(0x727fb690ed746d77ea80,14,14),(0xdf850365a963143dc18,14,16),(0x2e6b4433d2cba4b5f730,14,18),(0x1e7822ad322baf09dd3c,14,19),(0x12ec56242e50da9257f20,14,36),(0x4c6e17214d6efb4e62e,14,43),(0x3fcbe2e5b0975d862c92,14,48),(0xd3dcc375a8b00b517d6,14,51),(0x26c6e98eec502e3f679c,16,16),(0x224175fa120969142168,16,31),(0x1b12831b6353b8f5c950,16,33),(0x41aea319bdb48854978,16,43),(0x6741132bc62514e33096,17,48),(0x14837e0f7dfe58e0c898,18,25),(0x6ce7f07e210e4876cb0,18,43),(0x1e49490df7636d254fdc,18,46),(0xddb25b0f04839142357e,18,47),(0x7d349b2076b5eaea2a2,18,49),(0x29fbbe9b40c6d545450,19,29),(0x1535d8e0ffca610b6eec,20,22),(0x505972e8919c2836bfae,20,45),(0xa4d5c2704b565800ee00,20,49),(0x45c84666c3d9725832c8,20,53),(0x39730880ac6837976f2c,21,55),(0x15fc398d88c734a7b8d8,22,29),(0x3f1bc565ce87105ac8a0,22,34),(0x170e17d6ab5822ab2a,22,40),(0x6fef31d3a767b49943a,22,43),(0x5fc751f007106aec3b7e,22,55),(0x27686035d7ba70450b1e,24,45),(0x4a29077c51d9154e960c,24,49),(0x22c04ca3e601b8e42b40,25,29),(0x233708d82e323a8a2d4,25,55),(0x4af2aa2f096c6eb4ca44,26,48),(0x4a3c4fe89acf43ac4722,26,55),(0x17cc9197da74b436e28,27,40),(0x4d4ed3dc156ee0d2e384,27,50),(0x2312d600dfd7c3f41d20,28,29),(0x27c399b711783861ec40,29,29),(0x2c7bd3672ee3b039f1c0,29,30),(0x31b6585c4186e8aa00e4,29,35),(0x9d1a1aee6697136776,29,41),(0x22aec0665a2cc57d3fe,29,43),(0x769a5faa059d02da81a2,29,45),(0x4c2fc9c4d86d05e72aa2,29,47),(0x39ad759469199bc6412,30,48),(0x4c41bd8b219fc004ec16,30,55),(0xabbf231055f32e4237c,31,31),(0x1f2f488edc0dc41e8f6,31,40),(0x10f3e8df901e69bd558,31,43),(0x2edd60291b8aa0e2b9f0,32,46),(0x7da1fd35b490cd34552,33,48),(0x1b9ecc1e6c8b4daf20b4,33,51),(0x68ed93c1374bb2d765,38,55),(0x5b8b48e44c9f70eaa1,40,43),(0xaac5ee8f047c11cb77,40,46),(0x55a82bf782bf28ede0f,40,53),(0x3e577d1d5256b1970ec,40,55),(0x69b5abbee318ec59bc4,41,55),(0x20ced6fd350397cbc5,42,42),(0x1672e610ed72e9ded04,42,46),(0x5053186eb31d2f86eb9,42,53),(0x3bfdb97ae776bafd503,43,45),(0x3cfba9a6bfbfbceb793,43,51),(0xd39e0f0afc9d07cb4da,45,46),(0x2b7931df9572daff84ce,46,48),(0x1dd97b130eafde4eb142,46,50)]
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
theorem conclusion : AffineWireTree.Solves t1922 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1922

namespace W113Vega13.C08.N1925
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1925
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1925.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x51d23,0x1102111000,[.raw 2 0x3f5f57f 25 0x13502053219310530192f012b0c1f0210160e020d280c3715]⟩,⟨2,85986,0x1101210000,[.raw 2 0x3f5ddff 25 0x138026e2f052b0220041e021a301604123210300e020d7d15]⟩,⟨2,0x4fce4,0x1001210101100,[.raw 2 0x1f7775f 30 0x13902030401963701962f01962d062b012902ac240a21781d3c0d03db13]⟩,⟨2,0x1b164,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,44297,0x110201010011,[.raw 2 0x35fddf5 30 0x1963701962f01962d062b012902ac240a21781d3c0d03db130139020304]⟩,⟨2,18380,0x1110010201111,[.raw 2 0x15f7f55 25 0x6e2f052b0220041e021a301604123210300e020d7d15013802]⟩,⟨2,78365,0x1001210111000,[.raw 2 0x1f7757f 6 0x13602013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1925.length) := [(17320,0,0),(34793,0,1),(35212,0,2),(34573,0,3),(34876,0,4),(34263,0,5),(35252,0,6),(35026,0,7),(34936,0,8),(34445,0,9),(34759,0,10),(34849,0,11),(34988,0,12),(17096,1,1),(35009,1,2),(34990,1,3),(35287,1,4),(34694,1,5),(34365,1,6),(35369,1,7),(34121,1,8),(35868,1,9),(34120,1,10),(34950,1,11),(36251,1,12),(9984,1,38),(72038,1,43),(17025,2,2),(34882,2,3),(34257,2,4),(35721,2,5),(34160,2,6),(34548,2,7),(34790,2,8),(35001,2,9),(35173,2,10),(34983,2,11),(33818,2,12),(17436,3,3),(34788,3,4),(34769,3,5),(34995,3,6),(34578,3,7),(34953,3,8),(34714,3,9),(34932,3,10),(34712,3,11),(34882,3,12),(0x22c45,3,40),(0x233f52,3,47),(0x82e5f3,3,49),(0x245be7,3,51),(0x14130a,3,52),(0x5f6838,3,54),(0x130085,3,56),(17355,4,4),(35199,4,5),(34370,4,6),(34211,4,7),(34965,4,8),(34867,4,9),(35087,4,10),(34935,4,11),(34361,4,12),(16905,5,5),(35771,5,6),(35029,5,7),(34978,5,8),(34317,5,9),(34532,5,10),(34494,5,11),(35603,5,12),(16836,6,6),(35258,6,7),(34274,6,8),(35671,6,9),(34733,6,10),(35193,6,11),(34498,6,12),(17170,7,7),(35410,7,8),(33745,7,9),(35539,7,10),(34629,7,11),(33244,7,12),(17159,8,8),(35544,8,9),(34407,8,10),(35003,8,11),(35294,8,12),(16902,9,9),(35236,9,10),(34246,9,11),(34555,9,12),(0x3d3446,9,35),(0x5d9f6,9,52),(17173,10,10),(34938,10,11),(35585,10,12),(17272,11,11),(34545,11,12),(7125,11,43),(0x1a8b5,11,56),(16936,12,12),(0x93ec4,13,35),(1371,13,43),(0x746ab,13,57),(0x3aced,14,29),(115,14,38),(0x426ad,14,47),(49151,14,49),(0x20f9c,15,49),(4546,16,43),(0xadbd3,16,46),(18977,16,49),(8508,17,43),(0x6902a,20,49),(2419,22,43),(0x764a7,22,46),(32184,22,52),(0x748bb,24,35),(0x38abd,24,47),(0x192e5,24,49),(17500,28,43),(58571,28,56),(1691,29,43),(0x18948,29,46),(0x15ee92,29,47),(0x1ceb2,29,48),(0xf7c9f,29,49),(69401,29,50),(0x3389f,29,56),(83809,31,31),(95306,31,46),(0xb3830,31,47),(0x659f1,31,48),(56889,31,49),(28983,33,43),(32258,34,43),(0xa346b,34,56),(16593,35,38),(9312,35,43),(0xba1b8,35,51),(0x17ae73,35,52),(0x13a5c8,35,54),(0x13210f,35,56),(0x39c6d,36,46),(0x117b93,36,48),(4383,38,50),(9863,38,57),(1386,40,46),(13144,40,53),(3353,43,46),(12479,43,51),(0x7e5d3,45,46),(0x15d4c6,46,47),(60040,46,49),(0x116d53,46,50),(0x733d1,46,55),(0x180b7a,47,48),(0xdabbe,47,53),(0x82cc9,48,49),(0x6388f,48,57),(0xe643c,49,57),(79458,50,54),(0x2b199,50,56),(0x49d5d,51,52),(0x19d789,52,57),(0x106922,54,57),(0x41fe4,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(55,![1,8,13,-3,-6,-5,25,-40,9,-16,31,-22,-18]),(34029,![2,0,-3,1,-2,4,-4,0,-1,3,0,1,-2]),(619,![15,-4,-30,6,-18,39,-40,3,-13,30,4,15,-17]),(2082,![3,33,-15,-5,-13,10,9,-35,21,-27,25,-9,-40]),(257,![10,-31,11,-10,-18,-1,11,39,1,-21,3,9,-40])]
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
theorem conclusion : AffineWireTree.Solves t1925 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1925

namespace W113Vega13.C08.N1927
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1927
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1927.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x39bc3b23f6a7c05989f078,0x2001100111000,[.raw 2 0x3f5f57f 34 0x13a021939019631323001962f062b012832243c1f0a190a1001a00e01c80c02de19]⟩,⟨2,0x79f55f8aaa663fa4a0bf6,0x1001200111000,[.raw 2 0x1f7f57f 23 0x13a02193719340531012b0e1f0c1b02130810020f3c13]⟩,⟨2,0x16af53d4765b2e01e91242,0x1001100211000,[.raw 2 0x1f5fd7f 29 0x13a021939442b242a012901280cf223142005b21e1e1a02de0e0dbd15]⟩,⟨2,0x190a71d3fefb2fdfdfd94c,0x100100111200,[.raw 2 0x37df57f 23 0x12e022d3a3238322d022b0221121f021702142a0e3713]⟩,⟨2,0x86dbe410fee51a98edef6,0x1102110000,[.raw 2 0x3f5f5ff 25 0x138020539192f1e2d012b0c1f02180212160e320c28033715]⟩,⟨2,0xdc42a6372f636f38c1688,0x100100121100,[.raw 2 0x37df75f 25 0x12e022d3a3238322d022b0221121f02170214140e160d3715]⟩,⟨2,0x4e5c435be301c85e66008,0x1101210000,[.raw 2 0x3f5ddff 31 0x138021939192e192d062b012801c8231e1f0a1a1e161e125a10320e01fa19]⟩,⟨2,0x3386de50e6354a37cf59c8,0x100102111000,[.raw 2 0x37df57f 23 0x12f022d3a3238322d022b0221121f021702142a0e3713]⟩,⟨2,0x15d6d77a3f88c17f31e862,0x1101001210001,[.raw 2 0x177ddfd 8 0x132020b04012702]⟩,⟨2,0x115d449df52966bc2043fa,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x132020127020b04]⟩,⟨2,0xadd4a71c848c38237508c,0x1001100120100,[.raw 2 0x1f5f7df 36 0x1fa3a0196387d3101963001962e062b012a0a1d281b0a180a14780e02ac190139020704]⟩,⟨2,0x3c296677accb1f510a83a,0x101101011201,[.raw 2 0x375dd7d 23 0x143a1435142e012b081f021b0211100e0a031913013102]⟩,⟨2,0x15df848a6b530ba11ecd4a,0x1101120000,[.raw 2 0x3f5d7ff 30 0x13802048d39152b01281421141a01d21801dc100a0f01dc0e0a0d04bf15]⟩,⟨2,0xfb97129ca39aac43dc1a2,0x110001021011,[.raw 2 0x35fdf75 34 0x13902019638019631643001962e062b012a0a2932240a1d281b01f018780e04bf19]⟩,⟨2,0x425657c65c35e2a5bf24,0x110011021011,[.raw 2 0x35f5f75 36 0x13902070401fa3a0196387d3101963001962e062b012a0a1d281b0a180a14780e02ac19]⟩,⟨2,0x283006c607b5e7f56c358,0x1110010021111,[.raw 2 0x15f7f55 30 0x48d39152b01281421141a01d21801dc100a0f01dc0e0a0d04bf15013802]⟩,⟨2,0xa73148137e28d1dfb755c,0x1011210000111,[.raw 2 0x1d77fd5 21 0x233a0f31012b0a24061f081b04140a0e1911012f02]⟩,⟨2,0x43dc96cf8d9858bbee6c2,0x10011020111,[.raw 2 0x3df5fd5 29 0x1439143805341431052d012b0221081f021b0818080e1917013a020b04]⟩,⟨2,0x7eca28d24fd80d5dc8ace,0x110011200111,[.raw 2 0x35f5fd5 29 0x1939442b242a012901280cf223142005b21e1e1a02de0e0dbd15013a02]⟩,⟨2,0x3ac601f5ea12ab9b2cf10,0x1011011000211,[.raw 2 0x1d75ff5 23 0x2d3a3238322d022b0221121f021702142a0e3713012e02]⟩,⟨2,0x3d00d9761aaa25af364da,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020132020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1927.length) := [(0x8f1a12884dfbabec574d8,3,41),(0x10605b37ec8f9fd9fb6c80,13,13),(0xaa50ca0e2c97fbfc97a64,13,14),(0x14a0f031c521e52af4667c,13,26),(0x15edabef95142ddd440be4,13,28),(0x27ea09a3762e3d497febf,13,43),(0x87b7a63d21c76042328134,14,14),(0x10a3d6418dd2bc185b07d8,15,26),(0x16a668bdffc87bf9a0f8cc,15,31),(0x24407e8ef3f2aa3213b340,16,16),(0x11d69282ce5d9f1897f78,16,20),(0x33d90fb5ba32eef815c38,16,26),(0xfe3f8717a58cf23d24858,16,33),(0x9962017d9fc2c8bd8448c,17,26),(0x60fd560bc41829725d4c,17,43),(0x2d3e041c06aa61b833107,19,43),(0x310cd3b7484d66c7b88db4,20,30),(0x14da694cb8ef39a25f176,20,39),(0x6a976a81dc2c5838933af,20,43),(0x9429c1e436b19b634f1280,20,49),(0x505380e2bdd3694ff0f72,20,56),(0x729e18433cb7a1a5763c0,21,29),(0x270bd059f806bc6d6dff3a,21,56),(0xd41c65157890e0bdd4ea,22,41),(0xece95dd526f3ee3b863a,23,43),(0x2110a3e946a8331161dcc0,23,47),(0x9bacfff9576a7d4c42ba8,24,24),(0x2feb801f987d6bfc6c23a,24,41),(0x10caac76fcb4c389156fd8,24,46),(0x48d70aa894e57f43e7977,26,43),(0x24e8e9c0fb660a027f7eae,26,46),(0x29578be77cdc09a8a80d00,26,49),(0x299997a3e28ed63ce3939c,26,51),(0x173582891da4d04c698a2,27,41),(0x37860a922d82661c4d26,27,43),(0x3eef3fc7ec0cfd69a3fc60,27,49),(0x1fdeea4faee71eafa4cbf2,27,52),(0xc32196d6e253ec3bbd154,27,56),(0x1fd92b4d0c3f97b5078758,28,49),(0x44d9bb638e9a90fa0b15c,29,29),(0x25ec10d63dfb3e70838354,29,30),(0x160c4e95f5760e0308ac4,29,32),(0x1b946c517b75bfef2ad97,30,43),(0x183eeb7ad3b83ed15d63b8,31,31),(0x557d42001e0bea79b70b4,31,32),(0x1561fb57406bc5d19d64,31,40),(0x22e341960d8f64b5c7148,31,41),(0x1c132d856727cf404fb34,31,42),(0x15503f2cfefb4356e59d8,31,43),(0x4f706a08330e15632bf25,33,43),(0x3692115f3c63aba901f0d0,33,46),(0x489d97846b56adb0fc465e,33,47),(0x28183c4300d51969bf44b6,33,57),(0x2781aa29b3f637b29db3,38,43),(0xa3f61c33fe454c2e65fc4,38,46),(0x6378ad1e5f5f280a313c9,38,47),(0x7e3878d4128829b1790d,38,52),(0x117eb4e4b83b73d644108,38,53),(0x263be24d21328f012d3d2,38,54),(0x37d956697a244a176b5eb,38,57),(0x974a1ed8089ccc0759d5,40,43),(0x619ffcab8bc3329b28ed5,40,45),(0xf3d00349526bbfbe8bbd,40,54),(0x572473bb8ff8b14657311,40,58),(0x2abe6d564642c975154f9,41,53),(0x1f0fd08831a19b1dd60f7,41,54),(0xc19bf46b083bec71367f9,41,57),(0x10d37cb76fcc2e9e8b47b,42,43),(0x3ed566fa162378e232ff0,42,52),(0xcb8ddc689278874e544a0,42,56),(0xd6d4d5a148a2e22674524,42,58)]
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
theorem conclusion : AffineWireTree.Solves t1927 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1927

namespace W113Vega13.C08.N1928
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1928
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1928.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x70b423019627cac633c,0x1001102111000,[.raw 2 0x1f5f57f 8 0x135020c04013a02]⟩,⟨2,0x6cb0e405eceae5f6a80,0x1102111000,[.raw 2 0x3f5f57f 34 0x135021939019631323001962f062b012832243c1f0a190a1001a00e01c80c02de19]⟩,⟨2,0x14e6dec0cd3b0ade4ba,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x138020c04013a020304]⟩,⟨2,0x204578463b0785eb668,0x1001120111000,[.raw 2 0x1f5f57f 6 0x13602013a02]⟩,⟨2,0x198fa787c238ff538e00,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13002013a020904]⟩,⟨2,0x10854f8db060857acfc0,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x1168eb80f696498cda4,0x101101211001,[.raw 2 0x375dd7d 23 0x3a92c0b2b062a3c1f0a1c0a1a32163c1203c211013102]⟩,⟨2,0x6565ae7c9e6fbe256c6,0x1001210111000,[.raw 2 0x1f7757f 6 0x13602013702]⟩,⟨2,0x20972046acea5f52160,0x1001110120100,[.raw 2 0x1f577df 34 0x19638019631643001962e062b012a0a2932240a1d281b01f018780e04bf19013902]⟩,⟨2,0x6cf94471fa7cc017d14,0x1110012000111,[.raw 2 0x15f7fd5 34 0x1939019631323001962f062b012832243c1f0a190a1001a00e01c80c02de19013502]⟩,⟨2,0x41385569ddaad13bd0c,0x1110010200111,[.raw 2 0x15f7fd5 29 0x1939442b242a012901280cf22314201e1a05b21002de0e0dbd15013502]⟩,⟨2,0x2095b65d7b1c7707714,0x1010010201111,[.raw 2 0x1df7f55 25 0x2932d082b032a281f28160a1528120a1002ac110138020b04]⟩,⟨2,0x4d0f5594fce3a28d346,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1928.length) := [(0x452527f487570e2e3c4,3,13),(0x5f38479a6759e1161ea,3,40),(0x2e308ba9bc463d834428,9,22),(0x4740010ddc97261c518,9,40),(0x28922d2e19c140e510ec,11,14),(0x26111cd200f1014df15c,11,18),(0x33f87f9d3b2c62aa33dc,12,13),(0x663dc283605462149c8,13,16),(0x180a8ae4d3a411ae338,13,43),(0x8b337131edf8fb0869e,13,51),(0x103839bf2f5dd4585c08,14,14),(0x12c2893e347a8bfd1b6,14,43),(0x517780a20737a53aa,15,43),(0x3e001f861df54d7d5d4,16,16),(0x233fff772b1073907a8,16,31),(0x18530cf88bf8e673344,16,43),(0x22c66082af9e30133b08,16,46),(0x15da6b2c9920cf481f8c,16,57),(0x1c9131211efe88700904,17,51),(0x6e81af6dae88bfb2c24,18,35),(0x1fc3d317b1101c952bc,18,43),(0xeecda48a2de3bb84590,18,44),(0xf682e08c4452c516880,18,47),(0x1e0cb511da4b744ca604,18,52),(0x462ef1594e247932612,18,56),(0xfa0c7e689eec168ac84,20,46),(0x407d518617bd504c6c1e,20,49),(0x253f4b657fba28888624,20,57),(0x77d05bb6df466e37638,22,34),(0x64a72f1d4b0e77f7e6c,22,51),(0xb39fbe99c40c3f50cba,24,47),(0x2ca5eaa1f2375ce6a872,24,48),(0x19bd4dc78827e03965bc,24,49),(0x4b1f6e2daa0d2a77834,24,51),(0x126c6f011fb3ba5164a,24,54),(0xa54b95d9058235389d8,24,56),(0x4c14a3fe1de532464,27,31),(0xd789dc88db7bdc71e8,27,34),(0x88039e20d869588612,27,40),(0x170c9d421c3f90c6f90,27,47),(0x21d3dc148817bd711a7c,27,56),(0xda930c3836eaf4559d8,29,35),(0x2323e5f17b4965c94d46,29,39),(0x5693759617f3ecb660,29,43),(0x34870eb9a1064cef174,29,45),(0x7f583c7ae9a1606cbfe,29,46),(0x39e85a004ae0387ed620,29,47),(0x13e1decd9ccd1bb972f2,29,49),(0x17b6d2c72c5000ff7c1c,29,57),(0xac6fa3201fe5924e896,29,58),(0x29cdbd819a7615bc974,31,31),(0x35d9736ecfd13629d2f4,31,36),(0xcee1874f0ff2ef4f352,31,46),(0x17c5c78e44f9fb285e2,32,46),(0x26572796add919077c,33,43),(0x11865a8794a56b24dd98,36,46),(0x35b8ec391a20f24033,38,51),(0x783249e2a9aeaa58d2,38,54),(0x3a85135b3e9dd8a4cd,39,40),(0x24c749fecaf4940381cf,39,54),(0x2d01d4cf423f1c0e30,40,43),(0x24ec20bff0b37920bac,40,46),(0x2e8316e09985fb4a6e1,40,53),(0x1633b9da085b44b7c1b,40,58),(0x113b185547a0bd9f358,42,46),(0x1b76a8c533fbfb056a,43,43),(0x828e09d5dc6ec83fb7,43,48),(0x3f9b62a741f9bc4db07,43,51),(0xa512db60077a95faa1a8,45,54),(0x70d4e53bfdab14fdcfa9,46,48),(0x4e534840720807359b97,46,55),(0x2242d2445cec0b87dbd6,48,49),(0x647a326bddbcc10b495a,48,52),(0xb4aff0ec764cc0f0e815,48,57),(0xb44f964cd01dc22d978,50,51),(0x53f0f11938d37a844fb,51,51),(0x1c710bb4651a437b8508,52,54),(0xb791b3e8765a5648339,53,54),(0xe12758a12080bee6ad4,54,54)]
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
theorem conclusion : AffineWireTree.Solves t1928 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1928

namespace W113Vega13.C08.N1930
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1930
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1930.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xd3d909463c94b7e028f94a,0x2001100111000,[.raw 2 0x3f5f57f 27 0x13902143819322d3119302d2f012b2824141f02102e0e0a0d7317]⟩,⟨2,0x31ecf69f24236fd19fdafc,0x1001200111000,[.raw 2 0x1f7f57f 23 0x13902193719340531012b0e1f0c1b02130810020f3c13]⟩,⟨2,0x3e30147f921ca90f18452a,0x1102111000,[.raw 2 0x3f5f57f 27 0x13502143819322d3119302d2f012b2824141f02102e0e0a0d7317]⟩,⟨2,0x9e1f6a5a814883aad21c3c,0x1001210111000,[.raw 2 0x1f7757f 6 0x13602013702]⟩,⟨2,0xbb6bf5b8f02e3e67f3b660,0x100100111200,[.raw 2 0x37df57f 25 0x12e022d392d35053405322d31022b0221141f0414280e3715]⟩,⟨2,0x88e34fb5bb70e0eca02dc6,0x100100121100,[.raw 2 0x37df75f 27 0x12e022d392d35053405322d31022b0221141f0414120e160d3717]⟩,⟨2,0x370e2ff96e38e694a07f7c,0x2001101110000,[.raw 2 0x3f5d5ff 10 0x1390137013406013802]⟩,⟨2,0xf058905ad6b62e0bb204e4,0x100102111000,[.raw 2 0x37df57f 25 0x12f022d392d35053405322d31022b0221141f0414280e3715]⟩,⟨2,0xec2e049f25725cd6b5c79e,0x1001100211000,[.raw 2 0x1f5fd7f 29 0x13902492b262a0dd623142005e41e141a0a160a1202e80e140d0ea115]⟩,⟨2,0x643666342e3d19b3acb72e,0x1101110002,[.raw 2 0x3f5d5ff 11 0x1935012b012a1907013802]⟩,⟨2,0x65172bda2ed3b4b7fe4f2a,0x100101211000,[.raw 2 0x37ddd7f 31 0x12f02323402c531322e0d2b182a092601821d5a1a1418029816140e07cf17]⟩,⟨2,0xe1ae14ff1cb15cb0bfab7e,0x1101001210001,[.raw 2 0x177ddfd 8 0x132020b04012702]⟩,⟨2,0xa4850c9b5afe4564d3af2,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x16a252563d79c53a6c39ba,0x1110010001112,[.raw 2 0x15f7f57 11 0x138021935012b012a1907]⟩,⟨2,0x1b191852849d10aabf4a3e,0x1101121000,[.raw 2 0x3f5d77f 29 0x135020a3823310a30232e032b0621041f041d0a181010140e180d5519]⟩,⟨2,0x3121b6e705f7fb22d87e9c,0x1100010121100,[.raw 2 0x17f775f 31 0x1380134012e062d392d35053405322d31022b0221141f161d0414120e3717]⟩,⟨2,0x2aba42f61c0dcd9f00aabe,0x101101011201,[.raw 2 0x375dd7d 21 0x14391435142e012b0a1f0211100e0a091911013102]⟩,⟨2,0x24fb02357ff471a07b3ce2,0x1011210000111,[.raw 2 0x1d77fd5 21 0x23390f31012b0a24061f081b04140a0e1911012f02]⟩,⟨2,0x26c1fc33f51b2b1c429fbc,0x1011012000111,[.raw 2 0x1d77fd5 25 0x2d392d35053405322d31022b0221141f0414280e3715012f02]⟩,⟨2,0x355dc00a0edab7c46bc25a,0x1110010020111,[.raw 2 0x15f7fd5 29 0xa3823310a30232e032b0621041f041d0a181010140e180d5519013502]⟩,⟨2,0x16a7d253bbe6b6b38e8726,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020132020b04]⟩,⟨2,0x22dea914772f96cff0b470,0x110011200111,[.raw 2 0x35f5fd5 29 0x492b262a0dd623142005e41e141a0a160a1202e80e140d0ea115013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1930.length) := [(0x434c618d6b43bf1e910afe,3,40),(0x11b1b3a46219fbb34f68ee4,13,13),(0x454c599749192f5de7c0f4,13,14),(0x4f016b28e23adb7a2a9b10,13,26),(0x32a10a641c72d1ee86f7e0,13,28),(0xedcb65969a4c8c5cab87b,13,43),(0x6c56a237f51f2c05a8ccd4,13,46),(0xf1f8e493529d907905a96c,13,56),(0x259bd6eebd7c673dd86d84c,14,14),(0x1f57769795171ce065b1f06,15,56),(0x1111855c7fce372203e68f8,16,31),(0x4862e17c180f4d55a8eaa8,16,33),(0x15b1db025a6f90f66db85c,16,43),(0xaa3f83be901b1ecc46c19e,16,51),(0xfc8c7485f3ca423d18cec,17,26),(0xde01ee28b9847a7980baf,19,43),(0x22b21a8c3a79cc02b6efd8a,20,39),(0xc6f6a12eb86dcc378b55d,20,43),(0x6484ce1b3220b6a728a086,20,47),(0x6221e92c36663a1d7f2f456,20,49),(0x6582506d3eddf09e1a0238,21,29),(0xe230799a2a554d1f38a19a,21,46),(0x24f1a9a43fc851b949d0b4,22,43),(0x1c171bcc81e000b2acde44,23,47),(0x9408fa7ede893c3cc0b13c,24,25),(0x83ec1a3078de8fb20279e4,24,32),(0x58468151ffbcc4df6177cc,24,35),(0x16e07ab171251825d22bb0,26,38),(0x1a045a611d24c74272137d,26,43),(0x5f7dafcc15da330249a9ac,26,46),(0x12c026bd056e5210d26b44,26,48),(0x2fe3cb69395b3a2e65a5c94,26,51),(0x1dbb6e9ccee29e39ddf0b4,27,27),(0xb0cc8a1da493d15a777fc,27,43),(0xf58781b300ef5c61bfeed2,27,49),(0x8e36d5ec92a4d323e094c,28,43),(0x16c8a084616a415d94f9c7e,28,49),(0x6329f11c1ee00b7f9ec34c,29,29),(0x26bf56a795cdb54cf74aec,29,30),(0x106a3526fb8fda81d31a054,29,32),(0x16b0d8217a361687989e14,29,42),(0x23e378b4c5aea637d7e570,30,31),(0xe29ffba2949ed9cede989,30,43),(0x223b05ecb3b59b3189dfd4,31,31),(0x22f4d8f535514cc47ebbfc,31,32),(0xe8026fe272a0fd2e7ac2a,31,40),(0xf8994ec978e2e23ff15e0,31,41),(0xc250bb3f89144734d41864,32,51),(0x24981ea8d0f89d73c69ab8,33,33),(0x2833b590be53044a8877a3,33,43),(0xb2362ecb482e2599ba95e2,33,46),(0x58ee7e60de0d37911309252,33,47),(0xdbb60d75366b0ba5cb4aa,33,51),(0x105800c8121ca11afe6d69,38,39),(0x616534e47e76e9d7390e7c,38,46),(0x7b8bd75f2b780516a9d5b,38,52),(0x1bfccb604d5cff1fa14638,38,53),(0x1e79106fe4c180a9f551c1,39,41),(0x2bf852d36ef225b84373f,40,43),(0xc9cbb9429b77933794b96,40,45),(0x3c97c58a7301e992bb467f,40,52),(0x18aa85820fb9c0729fc330,40,53),(0x307a788947122fcd2d39a5,40,57),(0xc160171a097e064813d1,41,43),(0x603c3557c30aa731fc60c3,41,53),(0x4527ba434333e4933afc51,41,57),(0x5447d93df8e8259ab4936,42,43),(0x15222ade8ec070a9746cfc,42,49),(0x3d6d5c90c0d2e3fe41a385,42,52),(0x4f5fd5d9194548b9c3505a,42,53)]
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
theorem conclusion : AffineWireTree.Solves t1930 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1930

namespace W113Vega13.C08.N1931
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1931
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1931.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x97e04a44a1450e4a,0x1001102111000,[.raw 2 0x1f5f57f 8 0x135020c04013902]⟩,⟨2,0x5525319b855617fc,0x1102111000,[.raw 2 0x3f5f57f 27 0x13502143819322d3119302d2f012b2824141f02102e0e0a0d7317]⟩,⟨2,0x22c30e1e02e770bce,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020139020904]⟩,⟨2,0xb66048ccb4c1ef36,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x4317adb13cf42270,0x1001120111000,[.raw 2 0x1f5f57f 6 0x13602013902]⟩,⟨2,0x155168abef11b2b8,0x100101211000,[.raw 2 0x37ddd7f 31 0x12f02323402c531322e0d2b182a092601821d5a1a1418029816140e07cf17]⟩,⟨2,0x5de55901611a579e,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13802013502]⟩,⟨2,0x7b96650d6d815aaa,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,0x744c32ccc5a1c6f8,0x1110012000111,[.raw 2 0x15f7fd5 27 0x143819322d3119302d2f012b2824141f02102e0e0a0d7317013502]⟩,⟨2,0x75799dff14d0163c,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04013202]⟩,⟨2,0x361b47d969385988,0x1001210111000,[.raw 2 0x1f7757f 6 0x13602013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1931.length) := [(0x4cce0cb976c2fbb20,3,16),(0x9236203256e4086a,3,40),(0xbdb30c09947a1f384,3,48),(0x3d8c8b22dd70c876,7,40),(0xfbde828617138f80,9,18),(0x1440fd5c35e69b8c8,9,22),(0x3add6a918f22f0d0,9,40),(0x39df82eaa7889ac70,12,13),(0x4cbd80d31abb2326,12,43),(0x10d6af38c44055cfc,12,52),(0x50c63d354284af0,13,40),(0x444999b4da831f5b0,13,48),(0x2628fe5a47d624c00,13,51),(0xf17486d97ada2aa0,15,56),(0xd337759ab1943d7a,16,46),(0x3781f9d361b29e404,16,47),(0xf98d1e9dc6d80284,16,53),(0x16fedffc242eb270c,17,51),(0xa8a992078d3ce0,18,43),(0xeb105e2b81d2432e,18,44),(0x251c29daa69b56cc,18,46),(0x137c7468247825810,18,52),(0x414ab4d25ef9d5e6,18,53),(0x48dec9905e0df14fe,20,49),(0x2bc39df0ab98c3a34,22,34),(0x190319ac6d9d23a4,22,56),(0x180dbab83f46977f2,24,47),(0x197402c6ca86df802,24,49),(0xf065818d1766db3c,24,53),(0x75f2e121667ca264,29,29),(0x8552fd83f8a35ce4,29,30),(0x226b434a3d40cc54,29,32),(0x11f50692e1c1e8574,29,35),(0x2f72b13be5c9f2b1e,29,39),(0xd488a5ed4b159a0,29,40),(0x1db98e0e25d8b60,29,43),(0x20a25a70accfbbb70,29,45),(0x18e87cfc7e0c884fa,29,46),(0x2c51e201d46db485e,29,47),(0xb9a301a550a98f4a,29,49),(0x12389f7d5986f220,29,57),(0x26f8e8d048f04b020,31,36),(0xc12424029611e066,31,39),(0x9a34eccbf4a831e,31,46),(0x7109e99d1f9af364,31,47),(0x6e62f3ce0b3fd524,32,54),(0x14b1a649882fc2796,35,51),(0x7df6c433b65a8b92,36,43),(0x33a670c8d1d853968,36,46),(0x966b2f756efc606,38,47),(0x1efc646edc166a000,39,39),(0x2a67a18ef4ac2bffd,39,54),(0x4bdb380ef3cb507,40,43),(0x3af4691a6d9036c3,40,46),(0x5d8076959bef5143,40,53),(0x2587805bd127c0c2,40,57),(0xebd287640d94d5,42,43),(0x6362a4d206c1c85,42,53),(0x79656a9fc36846,43,43),(0x3b28ec10599d320d,43,48),(0x7a34acefe2e3e6a2,43,51),(0x328b0364fde5026d,43,54),(0x1a0a368da8426383,43,56),(0xb051bd9330b4fca25,45,48),(0x5c01a5a5150b8fbb,45,51),(0x847cd7b754b1a058c,45,54),(0xcf6c7a8facfd9e79b,46,48),(0x2cf98767b4d478b38,46,51),(0x6cd97ba83fb0d459e,46,55),(0x2924ce18c1807d7f,47,48),(0xa17bed8050f7d286,47,51),(0x3db97e2530fcd0f53,48,52),(0x85c4e2e52749576c4,48,53),(0x499b5a8f416baca5a,49,54),(0x3c0a30c5c863117f7,49,56),(0x5fd62687b5296c99,50,52),(0x3a6547cbe923f418b,51,53),(0x46864deecae98d19a,51,56),(0x2a3d41a1a296e5055,53,54),(0x360cce5d4d107ab5e,56,56)]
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
theorem conclusion : AffineWireTree.Solves t1931 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1931

namespace W113Vega13.C08.N1932
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1932
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1932.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x6faa272,0x1001102111000,[.raw 2 0x1f5f57f 10 0x135020c040136020704]⟩,⟨2,0x15b9938,0x1001110111200,[.raw 2 0x1f5757f 26 0x12a01290128032614210a1f1e1a66180a140a13029815013602]⟩,⟨2,0x848bca6,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1300209040136020704]⟩,⟨2,0xd149489,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1300201360209020706]⟩,⟨2,0x9dd9b16,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x1d0f660,0x101101211001,[.raw 2 0x375dd7d 23 0x3a92c0b2b062a3c1f0a1c0a1a32163c1203c211013102]⟩,⟨2,0x7e32d38,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04013202]⟩,⟨2,0x46a3f5,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020132020b04]⟩,⟨2,0xf45eee,0x111011000211,[.raw 2 0x3575ff5 10 0x1360209020706013002]⟩,⟨2,0x91a7b94,0x1110012000111,[.raw 2 0x15f7fd5 35 0x19361931323001962f7d2d062b012801fa24141f0a190a1001be0e0a0d02de1b013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1932.length) := [(0x85df4,0,0),(0x10c244,0,1),(0x10c342,0,2),(0x10bee7,0,3),(0x10bd71,0,4),(0x10bfcb,0,5),(0x10be5b,0,6),(0x10bd78,0,7),(0x10be82,0,8),(0x10bff8,0,9),(0x10bdba,0,10),(0x10be6f,0,11),(0x10bf57,0,12),(0x85f73,1,1),(0x10bd86,1,2),(0x10be47,1,3),(0x10c183,1,4),(0x10bd45,1,5),(0x10be6b,1,6),(0x10c0b6,1,7),(0x10c0aa,1,8),(0x10bc00,1,9),(0x10c09a,1,10),(0x10bd61,1,11),(0x10bd35,1,12),(0xa57e1e,1,40),(0x85e54,2,2),(0x10be35,2,3),(0x10c2ee,2,4),(0x10be84,2,5),(0x10bed6,2,6),(0x10be1a,2,7),(0x10be1f,2,8),(0x10bf26,2,9),(0x10bf18,2,10),(0x10bed7,2,11),(0x10be82,2,12),(0x85ff5,3,3),(0x10bea8,3,4),(0x10bfc4,3,5),(0x10bfca,3,6),(0x10bfe7,3,7),(0x10bfd3,3,8),(0x10bfb5,3,9),(0x10bfc6,3,10),(0x10bfd7,3,11),(0x10bfc7,3,12),(0x3aac36cd,3,15),(0xa01f3b2,3,20),(0x84dae27,3,29),(0x3723262,3,32),(0x3b827ec3,3,34),(0x73d1fe3a,3,36),(0x38a1329,3,40),(0x204d8ec,3,43),(0x19a266a7,3,47),(0x724387fb,3,48),(0x98475d1a,3,51),(0x85ed2,4,4),(0x10be82,4,5),(0x10befc,4,6),(0x10bf29,4,7),(0x10bf4b,4,8),(0x10bdd5,4,9),(0x10be27,4,10),(0x10be5a,4,11),(0x10be1e,4,12),(0x85f7e,5,5),(0x10c0e9,5,6),(0x10c0f4,5,7),(0x10bfa9,5,8),(0x10bf44,5,9),(0x10bee7,5,10),(0x10c0c2,5,11),(0x10bf74,5,12),(0x85fee,6,6),(0x10bd86,6,7),(0x10bd67,6,8),(0x10c2bd,6,9),(0x10be43,6,10),(0x10c108,6,11),(0x10c137,6,12),(0x85ed9,7,7),(0x10bfd7,7,8),(0x10c036,7,9),(0x10c104,7,10),(0x10be27,7,11),(0x10c032,7,12),(0x3db0ecb9,7,29),(0x39b1fb0,7,40),(0x2172660f,7,48),(0x86026,8,8),(0x10be4d,8,9),(0x10c162,8,10),(0x10bdf5,8,11),(0x10c048,8,12),(0x8603e,9,9),(0x10bd7c,9,10),(0x10c29d,9,11),(0x10bf53,9,12),(0x7584b89,9,40),(0x1313ab1,9,43),(0x667807d6,9,51),(0x860af,10,10),(0x10be03,10,11),(0x10bf29,10,12),(0x860a1,11,11),(0x10c044,11,12),(0x12920f70,11,51),(0x1981bdee2,11,54),(0x85f34,12,12),(0x80d6aa,12,13),(0x5c2e5c1,12,43),(0x1e53396c,12,47),(0x2f7f3b9e,12,52),(0xaa50f64,13,20),(0x2a2fa05,13,24),(0x3c64659f,13,36),(0xa1d563,13,40),(0x8eb88c,13,43),(0xe15b681,13,48),(0x1311d745,16,39),(0x145908d3,16,45),(0x107cc328,16,46),(0x721562a,16,53),(0x249452,17,43),(0xc675a8,18,43),(0xce72648,18,47),(0xe793c15,18,52),(0x40ced2c,18,53),(0x77a9746,20,45),(0x112c53a1,20,46),(0x12c0a30d,20,52),(0x1b28d9,22,43),(0xc96220d,24,35),(0xfc9763,24,43),(0x8ad9b4b,24,45),(0x296d5d19,24,46),(0x1d78c15,24,47),(0x229abd75,24,49),(0x10757c51,24,52),(0x2940e617,24,54),(0x1dced769,29,34),(0x48cf2f3,29,35),(0x12820fe9,29,39),(0x4d348,29,40),(0x161cdac6,29,46),(0x2ce33075,29,47),(0x4418e9b,29,53),(0x24f70038,29,54),(0x5649530,31,54),(0x1825263,35,43),(0xe3ae4f09,36,46),(0x497ba26e,36,54),(0x11c2e5,40,43),(0x3d505c8,40,46),(0xdf279d,40,51),(0xeb97a3,40,53),(0x603cb5,43,50),(0x2433a22,43,51),(0xb04dd0,43,52),(0xf6f7121,46,46),(0xd0187dd,46,48),(0x38d766c4,46,51),(0x2afc74f9,47,48),(0x3f69fa96,51,52),(0x17398eef,51,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x48bcf,![24,-15,1,-2,-26,24,29,-8,-24,19,-40,15,-5]),(0x3ce44,![10,-17,11,-2,-9,-26,22,40,19,-26,-8,8,-18]),(0x1d27b8,![8,15,7,1,4,-16,-11,20,-29,-7,-5,29,40]),(0x114645,![7,-31,1,0,0,8,29,-17,-30,40,-30,36,11]),(0x1b5cf8,![28,-27,-9,0,-17,-4,32,19,4,-40,-3,11,-31])]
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
theorem conclusion : AffineWireTree.Solves t1932 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1932

namespace W113Vega13.C08.N1936
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1936
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1936.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x29ea7c098306355210e5b68,0x2001100111000,[.raw 2 0x3f5f57f 21 0x138020535053205310530052f041f040e020d0f11]⟩,⟨2,0x834d29b39432558f94f15c,0x1001200111000,[.raw 2 0x1f7f57f 23 0x1380219351934012b012a32240a210a1f0a1e141b6413]⟩,⟨2,0x265f857b00dc740f822d794,0x200101111000,[.raw 2 0x3fdd57f 8 0x12f020135020904]⟩,⟨2,0x9cdce47f52557a97b4aff4,0x100100121100,[.raw 2 0x37df75f 29 0x12e02373719341932322d012b0c210a1f141d16190215140e020d6e19]⟩,⟨2,0x26c49d18f2e78ce3da2d48,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13502012c02]⟩,⟨2,0x4f52142218caa326e9c314,0x1001100211000,[.raw 2 0x1f5fd7f 29 0x13802492b242a02290dd623142005e41e141a0a160a1202fc0e0ea115]⟩,⟨2,0x100bbcf51929453c54e8b8,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x132020127020b04]⟩,⟨2,0x9f6148c56ffe5d560ea23c,0x1011210000111,[.raw 2 0x1d77fd5 21 0x23380f31012b0a24061f081b04140a0e1911012f02]⟩,⟨2,0x2ca4458c740b7eee589258,0x1011010200111,[.raw 2 0x1d77fd5 32 0x1936019631192e072b0c2a05263c1d281a0a18018c160a150a0e03f419012f02]⟩,⟨2,0x844328ec62bc4145f3804,0x110011020111,[.raw 2 0x35f5fd5 21 0x6436062b01260a211e201e1f141e320e7d11013802]⟩,⟨2,0xd0276fc18126bf0a780d44,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x3abc72a4e1205109164954,0x110011200111,[.raw 2 0x35f5fd5 29 0x492b242a02290dd623142005e41e141a0a160a1202fc0e0ea115013802]⟩,⟨2,0x13a978e81139ffe33b7364,0x1011010020111,[.raw 2 0x1d77fd5 25 0x5370f360a2d022b04210420041d06180a14120e2815012f02]⟩,⟨2,0x43bca2d31a9d8b1913b64,0x1001011120000,[.raw 2 0x1f757ff 30 0x1340205381937323514334b2e012b20210a1f161d021a14160210018219]⟩,⟨2,0x3b57aab2811471807528f4,0x100101210001,[.raw 2 0x37dddfd 13 0x192f012b012a1907012d020904]⟩,⟨2,0xe6a211361118ad3ba429e0,0x1001010120010,[.raw 2 0x1f777f7 25 0x13602233805370a30022b02211220141f041c0211140e3c15]⟩,⟨2,0x289b4adc74aac304cb1b38,0x110100021111,[.raw 2 0x35dff55 30 0x5381937323514334b2e012b20210a1f161d021a14160210018219013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1936.length) := [(0x35713dee2c0e73995dade40,3,15),(0xb94b2a7b760942f4d1eb18,3,41),(0x2d316648540a50b5894a88,13,13),(0x1737f77426e5318481d900,13,14),(0xc825b52a7eab0858814180,13,33),(0x11f9d9263cc0136f17589c,13,53),(0x3bb20853a152d614c0b4d0,13,54),(0x4dc52e618e2dafb9be50768,14,14),(0x1f8fa8fea867c381a0ff68,14,43),(0xf6da6f2970ca6e4a533b40,16,31),(0xaca30877727758897c4160,16,33),(0x10383944589a3a78fff5a58,16,55),(0x204dedc542f6c1a72b59a8,17,17),(0xdbe013265f3b51437178a,17,43),(0x1b71fd945eedc79389d908,17,47),(0x11bcf09d4e8682e8e078988,17,48),(0x1880e25292921597eb05ba,18,43),(0x15b247d75b057f0ccc773b8,20,39),(0x6b13e092d595157819a9c,20,43),(0x33b6f55a2fbff4098b45b70,20,49),(0xd55f5a02f5fa8683b49d8,21,27),(0x784e162ede43bd8fc29f28,21,29),(0xf189bb1f4ce39420e801bc,21,39),(0x22c3d572dedc1c0c10b258,21,43),(0x503ab0c97dce5a2da88b98,21,52),(0x35df25ba0f2d97d444da48,22,22),(0x81f129f76878b9627c844,23,43),(0x109494df1886415d688bb14,23,47),(0x43901ce250c2e3916514d0,24,32),(0x51fcd392f386ac622af704,24,45),(0xbc577fc8906444e82b0a10,24,54),(0x15b890f8572cbaf5191208,25,29),(0x1d32116c9c6e54743535838,25,54),(0x4886d380a03168c052c60,26,43),(0x4b7e40a4d707a1551a02f0,26,45),(0x109c1a13ab75e397a7d7a78,26,48),(0x28b699921f011f3bfd0ede8,26,53),(0x3635c6b7ce03f47f27d0adc,26,54),(0x25ef36e38081820f5f849a0,26,55),(0xdd133f6534667bb10215b8,27,29),(0x6e30b58db6a7c5e76f11dc,27,39),(0x166d90d00447a74c74253e4,27,49),(0x16b6c6799cef8960c2a02bc,27,52),(0xbb7b5367e8e8c53a2a288,28,31),(0x2eb1f60550b0c575308320,28,43),(0x68b57f55f49c78bc091c8,29,41),(0x18656e2e6b0e0687cf38090,29,52),(0xdf143b7bfd5da79c61d358,30,39),(0x28116bc2f2d0e686f54770,30,43),(0x153216a5985527f0aa22fc,31,43),(0xd7142f069f83f42329de78,32,32),(0xda1c26498a7524d49bf0,32,38),(0x68c6a8d4db1ab4070e2988,33,33),(0xf83418920c5dc7433351c,33,43),(0x26ce6377b0b0359d82eaa48,33,46),(0x34b5733f871c32b51aa5cc,33,51),(0x14b8dc8ec003b9700561d0c,33,54),(0xc67cddbc62cc6529c1061,38,39),(0x1677501563b826b8402322,38,46),(0x31e2b4f4da2d498e9ef6db,38,47),(0x1dfd3846ba2a7307005066,38,52),(0xd564b87cd7cd64d6e5178,38,54),(0x1a004e873fd077a571bc5f,38,56),(0x2e7f88eaf355e59afd972,39,41),(0x598b645cc5ed113c4b9e47,39,42),(0x3607f874cbce43122e3c9,40,43),(0x196834c727221f54d2b682,40,45),(0x1717ef81154dbc2f1e09a4,40,49),(0x86f1d4810f93504033d54,41,54),(0x306f54dadfa0985570e30a,41,55),(0x39c15152f1d41b6afe959,42,43),(0x678728cc497297a1f2e2ec,42,44),(0x9c3d550fb173889329d5c7,42,47),(0x54df89243272f05868e366,42,52),(0x5000c9bac38af87d944a91,42,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t1936 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1936

namespace W113Vega13.C08.N1937
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1937
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1937.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x114497b7233e34c0c73da,0x1001100111200,[.raw 2 0x1f5f57f 8 0x130020904013802]⟩,⟨2,0x1fbfc82c03922f1c251c,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020138020904]⟩,⟨2,0x7d37bbe1ef5f60d86eb6,0x200101111000,[.raw 2 0x3fdd57f 8 0x12f020135020904]⟩,⟨2,0x2f039e468338598379ea,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13502012c02]⟩,⟨2,0x35c01575e54f1bd96720,0x1211010000111,[.raw 2 0x1d77fd5 8 0x135020904012f02]⟩,⟨2,0x96043a1e72d75a32ee6,0x1000100121100,[.raw 2 0x1fdf75f 37 0x130020b913803db3703db3607cf2c152b0126141e01c81d0a1b0a1a01c81601dc0d0bdc19]⟩,⟨2,0x37c657b7dd33f990c00a,0x100100121100,[.raw 2 0x37df75f 29 0x12e02373719341932322d012b0c210a1f141d16190215140e020d6e19]⟩,⟨2,0x43b585c2cb7acf7c2e1c,0x1011010200111,[.raw 2 0x1d77fd5 32 0x1936019631192e072b0c2a05263c1d281a0a18018c160a150a0e03f419012f02]⟩,⟨2,0xbfc666f920bf093c5594,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x41637eb020a21c9a9220,0x110011000211,[.raw 2 0x35f5ff5 8 0x138020130020904]⟩,⟨2,0x85ef87f7daf46983008,0x1011010020111,[.raw 2 0x1d77fd5 25 0x5370f360a2d022b04210420041d06180a14120e2815012f02]⟩,⟨2,0xbab3a962c90a3bf98ce,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x132020127020b04]⟩,⟨2,0x536961db34d42c866a8,0x110110021110,[.raw 2 0x35d7f57 23 0x5380a370a360f2e052d0221041f021d020e0f13013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1937.length) := [(0xf6e6441342eeb044c6b0,3,18),(0xa24aeed17bfbec58f7ac,3,19),(0x354ac971b2573cfe2e04,3,40),(0x400897ed16d16ce1c450,3,42),(0x18985ec5f820205f6cee,13,43),(0xa347c772f328b016cf3c,13,48),(0x1c4bdf86fed0ec476b158,13,51),(0xf49d506cc2aaa69be3e0,14,14),(0xb06f66733f14ad3b8288,14,53),(0xb3298c381a1bcfb30a,15,55),(0x3606027e91f230644a8,16,54),(0x16e27d75cfbbfd2d92b9c,17,47),(0xacab4ffdb08085126c2,18,43),(0x16b1b0ade39afdd7a61ec,18,54),(0x7366d338dab20b7a139e,18,56),(0x2900cb0048c911984b4,19,43),(0x62faf1d6c0e6a241bc0,20,29),(0x2ecf6611a9cb5057c84,20,43),(0x1c17b8ad4b31e5a2d325e,20,49),(0xf46b9d4bbcd555ca14ae,20,54),(0x1d79bc8e1df79692f6a2,20,55),(0x3f778d07df6175433da,21,43),(0x1802a9f2ac4a16a9b80c,22,22),(0x72783497c97dd340eee,22,43),(0x45f5dcd7bacfd1e62c32,22,49),(0x281b2f8de4c9117f8d1a,22,50),(0x1221f6d06ca269ec1c24,23,29),(0x18eabecd76ee95713fba,23,52),(0xc21adbb58d0d922df758,24,49),(0x2ad369bb1050736919e,26,50),(0x139eb2511c50e2aa8983c,26,51),(0xda8f4719b2f0979e7e64,26,55),(0x4333e88f9638509546ca,27,47),(0x132497104c96bb8443dd0,27,50),(0x113255ee566a2f0dec2,28,43),(0x6521008919b44dda2386,28,47),(0x143a530e186acb1d0440,29,29),(0x12b11805e100e38ad6da4,29,39),(0x3b9fc2e37b08eaccb10,29,40),(0xba0f5619c5527c404e8,29,42),(0xa65e2ebc7c3cda317f4e,29,44),(0x33506abc4a5471f842a,29,54),(0xccf029de56fbde77a8c,30,43),(0xf86a66e7ab6c7f70fbcc,30,55),(0x2ada6d598e76ebed2bfc,31,31),(0x1b94e97847c673a7b22d8,31,36),(0x18d49067f3d3bf40c74a0,31,47),(0x20fe9519a63e5fe9a97a8,31,53),(0x8278aa800c3265716e6a,32,47),(0x1fcaa0b7a20a8447c21e,32,51),(0x9902210b397d51d25f44,33,47),(0xc764185b5386e2ab7cc6,33,48),(0x8ab5e45d07939a4833b8,33,51),(0x6f8366e494293f01690,33,53),(0x1af29ebbdfbe414bffd6,33,54),(0x1d1afda1f034fe96dba6,33,55),(0xaf0e5812765e8920b2952,36,56),(0x3a81479b3c7cae7b362,37,43),(0x4b0b8d1f145097c8db,38,43),(0x427ac143e7a639a8c26,38,47),(0x517811f4dcd9513f9fd,38,48),(0x4506fb26e0c7b464602,38,49),(0x220ac47b9f2aba032811,38,51),(0x1d4ff590dece184eaf03,38,55),(0x3538dd39da128e99a7be0,39,39),(0x2df1566fcf453169649,40,43),(0xbeb1cfdfc6e1a4a25db,40,56),(0x539613bfad2c45b0d21e,42,47),(0x1fb9abf3bdc41f962d36,42,52),(0x169bbb202312dc271ccc,42,56),(0x2a87c642403c30903dc,43,44),(0x194471bd9e18f7e36832,43,51),(0xa3ae637770fb2900a45c,44,50),(0x581a7a1e104cad6a97ed0,46,48),(0x28a21786ddbcddcc54918,48,54),(0x3ae242a182cc1a72ca4e,49,55),(0x263c40d16aaec1457ba4,50,52),(0x2d553e82190cc7fa5b1a,53,53),(0x2a6ccc12db651fcd488c,54,55)]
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
theorem conclusion : AffineWireTree.Solves t1937 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1937

namespace W113Vega13.C08.N1940
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1940
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1940.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,61257,0x1001010101120,[.raw 2 0x1f7775f 37 0x1390219377d357d3201963102932f01962d062b0128058a244621321f02ac1d460d079d1b]⟩,⟨2,0x3dd2b,0x1001010121100,[.raw 2 0x1f7775f 42 0x1939012b0126190719377d357d3201963102932f01962d062b0128058a244621321f02ac1d460d079d1b]⟩,⟨2,0x406e5,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13502012c02]⟩,⟨2,59670,0x1001010201110,[.raw 2 0x1f77f57 30 0x139027d3701af31322f0c2b072a03290c2801fa246420461d321c04a617]⟩,⟨2,0x228f2,0x110101010021,[.raw 2 0x35dddfd 37 0x19377d357d3201963102932f01962d062b0128058a244621321f02ac1d460d079d1b013902]⟩,⟨2,0x1ea25,0x201101111000,[.raw 2 0x3f5d57f 6 0x12c02013502]⟩,⟨2,80380,0x101101211001,[.raw 2 0x375dd7d 23 0x3a92c0b2b062a3c1f0a1c0a1a32163c1203c211013102]⟩,⟨2,4969,0x110101210001,[.raw 2 0x35dddfd 30 0x7d3701af31322f0c2b072a03290c2801fa246420461d321c04a617013902]⟩,⟨2,9557,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1940.length) := [(28717,0,0),(57754,0,1),(58219,0,2),(56695,0,3),(57281,0,4),(56630,0,5),(57190,0,6),(57101,0,7),(57178,0,8),(56767,0,9),(57139,0,10),(57046,0,11),(56874,0,12),(27747,1,1),(56633,1,2),(57257,1,3),(57797,1,4),(57530,1,5),(57596,1,6),(57609,1,7),(57568,1,8),(57369,1,9),(57655,1,10),(57536,1,11),(57340,1,12),(27341,2,2),(57836,2,3),(57870,2,4),(57691,2,5),(57507,2,6),(57470,2,7),(57467,2,8),(57902,2,9),(57802,2,10),(57593,2,11),(57507,2,12),(28553,3,3),(56972,3,4),(57181,3,5),(57423,3,6),(57400,3,7),(57454,3,8),(57259,3,9),(57340,3,10),(57235,3,11),(57287,3,12),(0x92592,3,31),(0x638f14,3,36),(0x4406d,3,43),(58459,3,49),(0x43f6bb,3,53),(0x281bd2,3,55),(28570,4,4),(56985,4,5),(57089,4,6),(57152,4,7),(57066,4,8),(57081,4,9),(57228,4,10),(57039,4,11),(56877,4,12),(28473,5,5),(57536,5,6),(57363,5,7),(57609,5,8),(57224,5,9),(57173,5,10),(57372,5,11),(57624,5,12),(28466,6,6),(57111,6,7),(56922,6,8),(57215,6,9),(57075,6,10),(57104,6,11),(57190,6,12),(28585,7,7),(57111,7,8),(57236,7,9),(57084,7,10),(57201,7,11),(57327,7,12),(28436,8,8),(57360,8,9),(57077,8,10),(57116,8,11),(57197,8,12),(28554,9,9),(57012,9,10),(57279,9,11),(57460,9,12),(0x38742f,9,47),(28352,10,10),(57169,10,11),(57559,10,12),(28578,11,11),(57242,11,12),(28472,12,12),(0xf99cd,12,36),(2762,13,43),(0x4c245,14,36),(10207,14,43),(0x2f1c3,14,47),(0xb127d,14,52),(0xb6c99,14,53),(47790,14,56),(47385,18,52),(0x2217e,20,47),(45892,20,49),(650,22,40),(0x444cd,22,52),(10260,24,38),(0x48d5d,24,45),(0x6fd09,24,49),(0x3cb46,24,52),(0x1f524,24,53),(0x28940,27,47),(0x2288b,27,52),(0x1bea3,28,47),(0x29250,29,29),(0x65848,29,36),(21856,29,39),(4497,29,40),(10626,29,42),(0x4bd98,29,47),(0x49c38,29,49),(0x42d7a,29,50),(87690,29,56),(431,31,38),(12666,31,40),(3123,31,43),(55682,31,45),(0x752c7,31,48),(0x11f0e9,31,52),(0x7af7e,31,53),(0x48b4b,32,47),(31291,35,40),(17935,36,38),(43269,36,43),(0x1aa4f4,36,48),(0x3999e9,36,53),(63330,36,56),(31530,38,57),(6059,39,40),(1090,40,40),(701,40,43),(7402,40,54),(40103,40,57),(194,43,43),(76669,43,52),(23664,43,53),(62197,43,56),(0x19710c,47,48),(0x1562be,48,52),(0xc9ee3,48,53),(0xef8f5,49,57),(0xa1002,50,52),(0x5e8aa,50,54),(0x71811,50,56),(0x53d53,52,55),(0xddc92,52,56),(0x4b43f,52,57),(0x4cf6a,53,53),(17375,53,56),(0x914ad,53,57),(0x1d947,55,56),(52608,56,56),(0xbebc6,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1116,![1,-26,8,-3,-11,34,-12,4,-16,12,28,-6,-40]),(1080,![14,23,-40,12,-2,9,-5,-4,-8,12,6,1,-3]),(719,![20,1,21,22,16,20,-32,-19,-39,-16,-40,-12,7]),(20479,![4,-3,-2,0,4,-2,-1,1,2,-3,2,-4,-1]),(84861,![1,1,1,-4,-1,-1,-1,4,-4,4,1,-4,4])]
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
theorem conclusion : AffineWireTree.Solves t1940 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1940

namespace W113Vega13.C08.N1942
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1942
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1942.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x29f7d,0x201101111000,[.raw 2 0x3f5d57f 6 0x12c02013502]⟩,⟨2,0x3134a,0x120101010001,[.raw 2 0x37dddfd 8 0x13902012d020904]⟩,⟨2,95328,0x120101011001,[.raw 2 0x37ddd7d 10 0x1390203040131020904]⟩,⟨2,0x47b7e,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13502012c02]⟩,⟨2,1441,0x1211010000111,[.raw 2 0x1d77fd5 8 0x135020904012f02]⟩,⟨2,11139,0x1001010120110,[.raw 2 0x1f777d7 10 0x1360202040139020304]⟩,⟨2,0x36e77,0x1001010121110,[.raw 2 0x1f77757 10 0x1360203020206013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1942.length) := [(13351,0,0),(27805,0,1),(29293,0,2),(28587,0,3),(28222,0,4),(28413,0,5),(30960,0,6),(27669,0,7),(29463,0,8),(29571,0,9),(28909,0,10),(28498,0,11),(27270,0,12),(14081,1,1),(28588,1,2),(28422,1,3),(27905,1,4),(28408,1,5),(27919,1,6),(29226,1,7),(28922,1,8),(28104,1,9),(29198,1,10),(27715,1,11),(29131,1,12),(13968,2,2),(28328,2,3),(28595,2,4),(28552,2,5),(26935,2,6),(28720,2,7),(27630,2,8),(27930,2,9),(28028,2,10),(28451,2,11),(28981,2,12),(14151,3,3),(28518,3,4),(28318,3,5),(28349,3,6),(28379,3,7),(28366,3,8),(28376,3,9),(28384,3,10),(28360,3,11),(28328,3,12),(0x290c9,3,22),(0x11514b,3,33),(0xc0431,3,34),(0x805c4,3,39),(82032,3,42),(20871,3,43),(0x777f8,3,48),(0x7515b,3,53),(0x1a94cd,3,58),(14209,4,4),(28087,4,5),(28986,4,6),(28311,4,7),(28700,4,8),(28826,4,9),(28331,4,10),(28878,4,11),(28700,4,12),(14231,5,5),(26849,5,6),(29172,5,7),(28547,5,8),(27943,5,9),(28534,5,10),(27933,5,11),(29481,5,12),(13742,6,6),(29727,6,7),(27611,6,8),(27245,6,9),(28921,6,10),(28498,6,11),(30012,6,12),(13381,7,7),(28258,7,8),(29298,7,9),(27252,7,10),(29335,7,11),(26773,7,12),(13680,8,8),(27973,8,9),(27636,8,10),(28967,8,11),(28577,8,12),(13820,9,9),(29060,9,10),(27561,9,11),(28821,9,12),(0x123731,9,47),(0x1f4155,9,58),(13432,10,10),(30101,10,11),(28123,10,12),(13304,11,11),(27928,11,12),(12785,12,12),(35120,14,25),(0x70b8a,14,31),(0x72e4d,14,36),(37040,14,43),(0x87e10,14,49),(0x45120,14,52),(0x42b95,14,53),(0x12f6f2,14,54),(673,17,43),(11731,20,43),(0x70cd4,22,52),(82463,22,54),(0x30b80,24,31),(18604,24,43),(0x49c95,24,45),(46804,24,46),(0x7eb69,24,47),(0x79460,24,49),(0x29d30,24,53),(0xace3f,24,54),(0x2790e,29,29),(75801,29,39),(20972,29,43),(0x599ec,29,47),(0x60a8a,29,52),(30628,29,55),(0x4914f,29,58),(5865,31,38),(0xba4de,31,45),(0x68b99,31,48),(0x3d468,31,52),(0xa773f,31,53),(0xd349f,31,54),(0x5432a,32,47),(0x18bb4,32,58),(47,38,43),(31257,38,50),(6949,38,55),(0xf829f,39,47),(0x4a13b,39,58),(11193,43,45),(0x1e245,43,47),(23492,43,48),(14952,43,51),(25050,43,52),(0x2b79e,44,58),(0x6c386,45,51),(0xeb5f4,45,58),(0x53ee8,47,57),(0xc8196,48,52),(0xc7ee9,48,53),(0x773c4,48,54),(0x4fea7,49,51),(0x73e0b,50,52),(0x3538c,50,53),(0xc04bc,50,54),(0x241eb,50,58),(0x71adb,51,52),(0x263cf,51,53),(0xd308a,51,54),(56021,51,58),(0x2e3e8,52,53),(38297,52,55),(0xcdb20,52,58),(0x6f6c0,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(31540,![2,-3,-3,0,-3,4,-2,-1,-2,1,3,0,-1]),(96,![22,5,-11,0,-8,-6,-29,3,-17,7,-28,35,40]),(307,![7,-21,-2,0,-3,-22,-20,40,17,-21,35,-26,36]),(1254,![40,-13,-18,0,19,-31,30,-1,-12,7,9,7,-11]),(0x311a7,![1,-1,-2,0,-1,2,0,-1,-1,2,3,-1,-4]),(3234,![40,0,-25,0,19,-4,-29,14,-29,-25,3,-10,5]),(94111,![2,-4,-1,0,1,0,2,-4,-1,0,-1,4,0]),(269,![3,-4,-14,0,2,-24,40,13,21,-30,30,-13,-1])]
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
theorem conclusion : AffineWireTree.Solves t1942 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1942

namespace W113Vega13.C08.N1943
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1943
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1943.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x5523f,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13502012c02]⟩,⟨2,0x2ce55,0x120101010001,[.raw 2 0x37dddfd 8 0x13902012d020904]⟩,⟨2,90686,0x120101011001,[.raw 2 0x37ddd7d 10 0x1390203040131020904]⟩,⟨2,0x2d65c,0x201101111000,[.raw 2 0x3f5d57f 6 0x12c02013502]⟩,⟨2,16782,0x110101020001,[.raw 2 0x35ddffd 10 0x1390201360203020206]⟩,⟨2,41859,0x100100121100,[.raw 2 0x37df75f 23 0x12e0201963a7d34062b01263c1b0a193c143c0d02ac11]⟩,⟨2,0x20401,0x1001010121110,[.raw 2 0x1f77757 10 0x1360203020206013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1943.length) := [(4483,0,0),(10485,0,1),(12058,0,2),(12651,0,3),(9433,0,4),(12241,0,5),(9422,0,6),(11539,0,7),(11911,0,8),(11967,0,9),(10085,0,10),(10420,0,11),(10045,0,12),(4903,1,1),(11101,1,2),(10748,1,3),(11672,1,4),(10332,1,5),(10771,1,6),(10558,1,7),(11704,1,8),(10314,1,9),(10156,1,10),(10463,1,11),(10784,1,12),(4640,2,2),(7989,2,3),(12938,2,4),(8862,2,5),(12764,2,6),(8785,2,7),(10081,2,8),(9194,2,9),(10709,2,10),(11568,2,11),(10622,2,12),(4581,3,3),(12023,3,4),(9826,3,5),(12206,3,6),(9467,3,7),(10004,3,8),(10344,3,9),(12017,3,10),(10474,3,11),(9551,3,12),(0xefb21,3,27),(0x131ba3,3,39),(0x55fe4,3,43),(0x1ac12c,3,47),(0xda815,3,55),(4330,4,4),(11573,4,5),(8786,4,6),(12215,4,7),(10394,4,8),(11110,4,9),(9808,4,10),(10933,4,11),(12224,4,12),(5101,5,5),(11646,5,6),(9991,5,7),(10220,5,8),(10558,5,9),(11774,5,10),(10169,5,11),(9771,5,12),(4837,6,6),(11887,6,7),(10119,6,8),(11129,6,9),(10113,6,10),(11218,6,11),(12112,6,12),(4829,7,7),(11248,7,8),(10480,7,9),(11442,7,10),(10449,7,11),(9363,7,12),(4596,8,8),(10369,8,9),(11366,8,10),(10575,8,11),(11729,8,12),(5372,9,9),(11831,9,10),(9874,9,11),(9881,9,12),(0x40f004,9,47),(5633,10,10),(10001,10,11),(9782,10,12),(5701,11,11),(11777,11,12),(5277,12,12),(4152,13,43),(0x3afea,14,24),(0x3f216,14,31),(0x38ea5,14,36),(93924,14,52),(0xa9c9c,14,54),(0x220b4,14,55),(53584,20,31),(0x5af84,20,54),(79387,22,54),(750,24,29),(0x66dce,24,31),(0x35dfb,24,46),(0x26729,24,47),(0x3acf0,24,48),(0xab3de,24,49),(70306,24,51),(0x62058,24,54),(72347,24,56),(37359,25,31),(0x3df69,27,29),(37927,27,32),(12136,27,38),(0x21a4c,27,45),(0x7778e,27,52),(36752,27,58),(0x1c870,29,46),(0x795b4,29,47),(15372,29,52),(7619,31,31),(0x9f2c7,31,36),(4784,31,43),(0x1a939,31,48),(0x7d2e6,31,49),(0x113c8e,31,53),(0xbdfc3,31,54),(0xc3a7e,31,58),(62411,32,47),(0xf3a90,36,52),(2840,37,43),(631,38,43),(518,38,55),(0x452a5,39,44),(0x13a032,39,47),(13129,39,56),(21573,43,47),(25660,43,52),(6416,43,53),(72409,43,54),(30650,43,56),(71027,43,57),(0x12e6fe,46,47),(0x27aba,46,51),(0x4ad12,47,48),(0x70378,48,52),(0x22d46,48,54),(0x45dbc,49,51),(0x2435b3,50,54),(0x5836d,51,52),(0x1fa27,51,53),(0x47c46,51,54),(0x4e743,52,53),(0x32848,52,55),(0x3d993,52,58),(0x9a8eb,53,54),(0x21be3,53,55),(0x8668a,55,57),(0xe00d1,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(55865,![2,-3,-3,0,-2,3,-2,2,-1,1,4,-1,-3]),(955,![2,2,4,0,6,-17,0,2,1,-24,-15,13,40]),(621,![17,-36,-25,-9,35,-15,40,-29,19,-22,3,-8,-17]),(2102,![5,10,-3,-4,7,-18,-22,25,-6,-32,-2,-4,40]),(576,![40,-17,-35,-32,36,-29,30,-23,-16,-12,14,3,-5]),(5885,![2,-1,-4,2,-1,2,-1,2,0,2,4,-3,-3]),(455,![20,-12,-40,25,-13,19,-14,16,5,24,35,-33,-29]),(1528,![24,-4,6,9,-16,-5,-16,20,-30,-16,5,-9,40]),(121,![32,30,-39,-40,19,-18,13,-18,-24,-14,15,2,-7]),(1363,![10,-40,-5,13,3,1,33,-17,-10,-10,2,7,1])]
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
theorem conclusion : AffineWireTree.Solves t1943 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1943

namespace W113Vega13.C08.N1946
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1946
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1946.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x3739b516a451909dc45abc,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13502012c02]⟩,⟨2,0x2a5552c061fb195c86ab36,0x121101010001,[.raw 2 0x375ddfd 6 0x13a02012d02]⟩,⟨2,0xb9b4ef2d2ccf065c1cb4e,0x111001020011,[.raw 2 0x357dff5 25 0x13a013901310619341e30012b0c1f02190c180a10020f3c11]⟩,⟨2,0x13e509512e87919e763a2,0x111011020011,[.raw 2 0x3575ff5 38 0x1963a01af3902c53803903601fa354b2f4b2e022b0828092601c823641d501b048d1b013002]⟩,⟨2,0x2ffe29f2c15ca4886288d4,0x1000100121100,[.raw 2 0x1fdf75f 38 0x1300201963a01af3902c53803903601fa354b2f4b2e022b0828092601c823641d501b048d1b]⟩,⟨2,0x3698cb2dbea9ad5b16b6e,0x1211010000111,[.raw 2 0x1d77fd5 8 0x135020904012f02]⟩,⟨2,0xc3a6e93db5a8da7fac59a,0x1101001210001,[.raw 2 0x177ddfd 10 0x1350132012c06012702]⟩,⟨2,0x9ee482c7c5e5e34696b38,0x101101011021,[.raw 2 0x375dd7d 21 0xf3905330a24021f021d021b021802121411013102]⟩,⟨2,0x194a12109eaef321552cfa,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x55835c0604b7847cba2d2,0x200101111000,[.raw 2 0x3fdd57f 8 0x12f020135020904]⟩,⟨2,0x304de3066e5491c8644496,0x1000110121100,[.raw 2 0x1fd775f 25 0x19341e30012b0c1f02190c180a10020f3c11013a0139013106]⟩,⟨2,0x5e7717fcb9c11d0bbfb98,0x101001021011,[.raw 2 0x377df75 30 0x1390201e13132300c2b032a02290c2601c824141f1e1d1e181e1402ac17]⟩,⟨2,0x19f12248d0ba92656efa7a,0x1011010200111,[.raw 2 0x1d77fd5 30 0x1937193601e1310a2b112a08265a1d3c1a141801c8160a0e05bc17012f02]⟩,⟨2,0x19be49dd31ba7ae0507bfc,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x132020135012c012706]⟩,⟨2,0x1086e610e70d8b8e8186b0,0x110110201110,[.raw 2 0x35d7f57 10 0x135012c012706013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1946.length) := [(0x2bb1dd8b5764573056a84,9,40),(0x122aee0ba37098eeb876c2,12,43),(0x2b5c0173fe7e1cdc7fdee8,13,53),(0x4ab79b8d757e77f335b512,13,57),(0x12e9000c99768b59bf6718,14,14),(0x3ad264feb10d5554de7ba4,14,23),(0x12291cad585b6c54c1bb4,14,24),(0xcff0f5ca59fbfa58d3f8ea,14,48),(0x3933ad647fc465838ae3e,14,52),(0x4ad4e3ae453a84923aef1a,16,47),(0x77c3be7e021431ff6a3a50,16,53),(0xe22b64920691803088f3e,17,47),(0xc3e1f156acb1f6b5bc5e,17,48),(0x46903cebdf3cee58bd3be,18,55),(0x32351fd5e5b27f850adb02,18,57),(0x1aae4e063112631847797c,19,57),(0x7290e8491631f81a285f84,20,39),(0x4ff579dbb19c0e0eee0002,20,49),(0x28c693a63992b60182edf6,20,54),(0x528212af22cd49c0b0096,20,56),(0x2ed80488ced312662978e6,21,57),(0x6b3d1298f05537534dd4,23,43),(0x4607a9366e091badeab7b8,23,52),(0x662b8837fe1f14ccf87960,23,57),(0x32f811d9cc367271055a0,24,38),(0x10c116b921c3c689040355e,24,48),(0x2bdbc643c9f3811d2f62b0,24,52),(0x47391795a30237e351d5a4,24,56),(0x7bc44196bc9d5d2f643eb8,25,53),(0x3b5df1fecc761a4a65a14,27,29),(0x33c8b4b123f2ea7d55eb24,27,47),(0x19e7ea41ff42478c287ba0,27,48),(0x47e0a462b86cbe16ddeb4e,27,56),(0xfa9d2f3523b2c7b51c476,27,58),(0x1768d2121c56a434fa6e8c,28,29),(0x32db65491c54216fada6ac,29,29),(0x3541f3473a3b4a5bc8f326,29,39),(0x474fc62755cc4d4a9822,29,43),(0x4849b0d320643157d9e0d6,29,44),(0x16dd498294e85adf7def02,29,46),(0x36691fb6e78eadca24c3ea,29,55),(0x77e99d2e8cc35ba970d78,31,31),(0x1c78f3ebf8c910735533c,31,38),(0x4d03c0f9f2fc82b30e3856,31,48),(0x5e13c0ddbc5ea2415f30b6,31,49),(0x45d417136fb3e8d8f896b0,31,53),(0x20afb9ef823ded1b11ac6e,32,47),(0xf1cd8098d2364bcc90e9e,33,47),(0x13c4f0221494474914bce2,33,57),(0x15bbdf8aa037227f6a2a3e,34,40),(0x17c52c995f12f52029f5c,35,40),(0x15dbbd4cbb6447f0f1bdac,36,38),(0xd9b4b111a0a0e7d6acad4,36,43),(0x1590ac5a14d57c2ec209052,36,46),(0xba8252f72bf79d9b9e23,37,43),(0x7d8d44f8f773b304e76bf,38,47),(0x108430970a21348b70dc3,40,43),(0xaffdc3ff5ff7248f44d5,40,52),(0xdcea6c49c7c88759579ba,40,56),(0x2e478f6fc16f5ca69f026,41,56),(0x6a90f102d1b9a48902ff,41,57),(0x27691758e3399afeb62fe,42,47),(0x3c6002acecbcb75c8e6d5,42,50),(0x12c7f6ab90758891f0ad97,42,52),(0x20b2a734dd765aa8ce369,42,56),(0xd38f93018617e01478502,43,51),(0xb960de4ee442dea8a4777,43,52),(0x518bc885200a617ba3bfb,43,56),(0x17e97123c1b5b3f8b233d3,45,54),(0xac9053c2f5db030c260677,46,47),(0x53abb303b4a7e1c8aa7c5d,46,48),(0x1519ba496cc926bf662b462,48,55),(0x294ef43900afd93e45606a,48,57),(0x2c658a24f53afb71b3e7f4,50,50),(0x71947adf670e6f47b1936,51,55),(0x13ee96db0ffc97bbcb3792a,53,53),(0x1b936b293d034dcb8d4b0d,54,56)]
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
theorem conclusion : AffineWireTree.Solves t1946 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1946

namespace W113Vega13.C08.N1947
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1947
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1947.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x119ef3b72d915ee7f4d71e,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13502012c02]⟩,⟨2,0x1e29eef404dc03f91d12e,0x1001010101120,[.raw 2 0x1f7775f 33 0x13a02090419383235193219314b2f192d012b01290196241421461d0a0d01e119]⟩,⟨2,0x7eebe371259303ac842f6,0x1000010101120,[.raw 2 0x1ff775f 23 0x13a0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x1dbcf7f4e26c3ad94a1e4,0x111101210001,[.raw 2 0x355ddfd 26 0x1c836132b1e2a03290b266e206e1d02ac1c1e1a088113013a02]⟩,⟨2,0x11a6f182d6105182834820,0x111101010021,[.raw 2 0x355ddfd 23 0x1290a21201d051c051b051a05140511050d6913013a02]⟩,⟨2,0xa599e07cbfd103ff76e18,0x1110010000121,[.raw 2 0x15f7fdd 21 0x135020a3a05380532052f052c061d021802140a11]⟩,⟨2,0x444907ac7c6aed85586ce,0x200101111000,[.raw 2 0x3fdd57f 8 0x12f020135020904]⟩,⟨2,0x8f574b6b5217b12345bce,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x20bd0639195e5d38e93fc,0x100100211100,[.raw 2 0x37dfd5f 29 0x12e0201e13a3238193432321931022a08281925641d1416321501fa17]⟩,⟨2,0x729c13aa6ab452ad1991a,0x1000010121100,[.raw 2 0x1ff775f 28 0x193a012b0126190701290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x170fcea202cad47788b8d6,0x1001010121100,[.raw 2 0x1f7775f 38 0x193a012b01263209190919383235193219314b2f192d012b01290196241421461d0a0d01e119]⟩,⟨2,0x4fceebd235507fa59f89e,0x1011010200111,[.raw 2 0x1d77fd5 30 0x1937193601e1310a2b112a08265a1d3c1a141801c8160a0e05bc17012f02]⟩,⟨2,0x4789dd09a525cc882fd8c,0x1010110100120,[.raw 2 0x1dd77df 26 0x1e1313230032a022901c824141f1e1d1e181e1402ac13013902]⟩,⟨2,0x261868e42a989ac610b1c,0x110110201110,[.raw 2 0x35d7f57 10 0x135012c012706013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1947.length) := [(0xdf9d299c4d40d7082e76,3,43),(0x6749d4884caf3a65e6330,9,43),(0x4c53dca7e8b29a66085910,12,18),(0x4f19119518a0d67be75864,12,31),(0x758c2d4c20943e4548b94,13,14),(0x65e8c86041ed39833ece08,13,36),(0x197c8839d6272e92063072,13,48),(0x1368a07fe7fcfbabe45ca0,14,14),(0x6e532fdc5394d0aefe314,14,23),(0x124f01a25f8aa8a23d9520,14,24),(0x16a1d9f3d3b691d4835574,14,36),(0x2944b31f5cdf456bcf9d6,14,43),(0x1f3a1cc5fe3f1866aa80fa,14,52),(0x2b27c2736dc512f5ef0d58,14,57),(0x2d35141ecfb0370547ddb6,14,58),(0x9c1992b32d5bbf1971bf8,17,36),(0x2d6447f2a5cbb1a8fdde5e,17,47),(0x5906e8d31f2cf1efff836,17,52),(0xb739dd673ce18f43e9fda,17,58),(0x991367669e193f8dbbbda,18,47),(0x17dd6f6976458b4a5a096a,18,52),(0x4f3cacce4ff5cd43a1b46,18,53),(0x9321648e2b9850f6b817a,22,39),(0x10392202e7fbcff11c652,22,43),(0x270ed2bcc7dd07bc05f0e,22,47),(0x2cf451afe4ae25c98053aa,22,52),(0x542e2d689fcebdc24d3cf6,22,58),(0x3c137677f51f7a2d9eef4,23,29),(0x118ec108adfc5702f0d44,24,38),(0xf19d3eb6ff1bc9c48f1a,24,43),(0x1eba2de25e704a6b7aafe0,24,48),(0x46eb1f0011d89d3b6b8492,24,52),(0x1f2fad355cc6c0580d97c0,26,58),(0x2162b13889c8ea69bd042,27,38),(0xd4ae02855c9840d758bc,27,40),(0x2b820fcee97c62ea8c8b94,27,45),(0xea107f96bc9829bf3a012,27,49),(0xa6253ec4c911b0a682aea,27,50),(0x5a44007310ade46bbac,27,56),(0xadc560055d71fa52877e,28,40),(0x256dace19f3130ade4618,28,56),(0x2003374792c90e3735d00c,29,29),(0x4c66dd06eba158c88c09c,29,36),(0xf4de793d4cfd296c0cb6,29,40),(0x6a6221517847591e912,29,42),(0x2c158b05f157a04f22227e,29,50),(0x46ed73476eec861ec353e,30,56),(0x7be03341cc7664e9a02,31,40),(0x43baccca92420fa5e5a8c,31,48),(0x276d1519fc831e4ebf1dbe,32,46),(0xc54ef19c938c376b40bea,33,58),(0xa191d19de60fa220ae834,34,40),(0x290b70d5d2bbb70848058,34,56),(0xcb355796363206e47b5d9e,36,48),(0xa39c4658788083a9de5,38,42),(0x7a0a707a7b65a06e9bc,38,43),(0x3c592c5db5b214de12c3f,38,56),(0x47d86b1c88f91190fb303,38,58),(0x1cde4f53a6df5106c7b287,39,56),(0x35aa8e8956913e2eaea,40,40),(0x580fed955c857f203c8e,40,43),(0x120922fe5571288f0775,40,49),(0x13428694db77bcd1a71be,40,53),(0x64d734a6ec4151df7aeb,40,55),(0x6571eea277943dfb02c3a,40,56),(0xc56cb8c1b584e2425b3e,41,48),(0x30b974ee5003295f51ad,42,56),(0xba430d3ee5d1c6ba15ae,43,48),(0x8fa72a2065ee27d03f2,43,53),(0x5be8e59d865766d9d0de6,43,57),(0x3f3b48a5b34c807627619,43,58),(0x1ba03663144ae6288a1007,47,50),(0x2d4ebd20a3dbaf89dbec66,48,53),(0x30cc87772ed0fc9e156472,50,52),(0x117cd7a229e99136bf4e,50,54),(0x7d292de5cddd2d9602066,53,53),(0x3b26d8efb848e072b574c,54,56),(0x10c295e1a7f55c64d5cef3,57,57)]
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
theorem conclusion : AffineWireTree.Solves t1947 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1947

namespace W113Vega13.C08.N1949
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1949
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1949.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x17dc716fa3cd6f5281fe2c,0x1110010000211,[.raw 2 0x15f7ff5 25 0x135021e3a2838053405320a30192c041d021704140a113715]⟩,⟨2,0xd300eb9f0807a57be0b52,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13502012c02]⟩,⟨2,0x290ad2c598a346abffc4,0x1101100110200,[.raw 2 0x175f5ff 12 0x13a0135012c020c08013802]⟩,⟨2,0x1d05131067ad3fea4cc032,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x13a020c0401380135012c06]⟩,⟨2,0xa7142a14cbfb5866d2b74,0x1100100110200,[.raw 2 0x17df5ff 14 0x13a0135012f020c080138020904]⟩,⟨2,0x65cadbe96cb949c829986,0x100100111200,[.raw 2 0x37df57f 19 0x12e0205390a3805330532021d0218060e0f0f]⟩,⟨2,0x1601f5197d88981bb1855c,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x7b052d98bd66f1ba41a70,0x101101211001,[.raw 2 0x375dd7d 23 0x3a92c0b2b062a3c1f0a1c0a1a32163c1203c211013102]⟩,⟨2,0x1370bc74f849947c4416e8,0x1001010121100,[.raw 2 0x1f7775f 37 0x13a0135013404030819383235193219314b2f192d012b01290196241421461d0a0d01e119]⟩,⟨2,0x814b149e96676acdacac,0x1010110201100,[.raw 2 0x1dd7f5f 25 0x1390203043c371e36372c012b0c1d021c021a0a160c0d5a13]⟩,⟨2,0x121d8ab773df59cd0faf0,0x110101020011,[.raw 2 0x35ddff5 37 0x19383235193219314b2f192d012b01290196241421461d0a0d01e119013a01350134040308]⟩,⟨2,0x345fa98659f137570f184,0x110110201110,[.raw 2 0x35d7f57 10 0x135012c012706013202]⟩,⟨2,0x186048479e4409dc1d0ee,0x1101001210001,[.raw 2 0x177ddfd 10 0x1350132012c06012702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1949.length) := [(0xa8f026f4042c6ebf0786,3,42),(0x203c59c10babbb72d94de,3,57),(0x20f65d1dd53c261cfa07f4,13,36),(0x1174d3fa8dbd8ce57de0ee,13,51),(0xa2e41ea5d3b5f032bb7cc,13,57),(0x1533cb13a536e2c982d37c,14,14),(0x2427bf5c9b3f4e193f7d8,14,18),(0x51a075116fb20ed9c20b28,14,36),(0x530e59c0047114e57ba30a,14,50),(0x47078b53c9830a8815434,15,47),(0x100d9e8035ed5b650af0da,17,47),(0x16e72adcf52ea0ee834ba,17,53),(0x1b434b025d9a05c9c7aa0,18,43),(0xfd06f84806b14e5d947c,18,47),(0xb1477a214929d4f466db6,18,50),(0x15dbf579cdf86f87b5c5d4,18,52),(0x4278c0323d2fb0977ed26,20,39),(0x11e1ee741316c85cc5d8e4,20,45),(0x560f69dbfaeb084ee7527e,20,49),(0x3d94c1b60a81e5cce9dfe4,20,54),(0xa5f88990759b7429c52f8,21,54),(0x1b6a7460ea997cd0f8350,22,34),(0x105de4f9fc1b614b34b794,23,52),(0x36f9bd8c28385b9bd09554,24,48),(0x3b392c9bb24978ff1602f0,24,49),(0x355f4e32720b0b0ac2a2d4,24,52),(0x3148ea4f24a88c3bafb48,24,53),(0x2a6cc2b4be4f47eda6e18,25,51),(0x20a2640407c449d766db0,26,53),(0x13712bf9e3a223ddae634e,27,50),(0x10fa25890e17154efa3830,29,29),(0x307c678717fd455954e6ac,29,34),(0x167d31ee3c2e2adab86320,29,35),(0x2a1fc97e0931858e1e0f4,29,40),(0x5ae557580fcfaa0afc6e2,29,44),(0x1e676975c2c9a10d4bf92a,29,47),(0x36a42ebae7457123014714,29,49),(0x951a760e3ba6f1dff8da8,29,54),(0x415a9a056d8f9114fa43d4,29,58),(0x500c9860c900086794ed6c,31,36),(0x2c78a45154776f0d26a2f4,31,53),(0x85cb457cf0f868e67f598,31,56),(0xc00bdc112ca1edb041d04,32,51),(0xceecdf095792cbeef27e4,32,58),(0x65a1b89c261ae0079962c0,33,47),(0x2f0c4407929f2be92ea036,33,51),(0x63eb03136247b310b0cb6,34,40),(0x38fbbdc1cb2ae47ee018e,34,43),(0x3451b3ca4f05010d196de,37,43),(0x1861a558cb8c6a1953da6,38,54),(0x6eb65f735fb3d4770d997,38,58),(0x1cd246c9112646c99d7d,40,40),(0x8ab0d773de64fee7dd3,40,43),(0x20ae8aa8068c16a14728d,40,47),(0x6f106ef0d77068e7b698c,40,56),(0x2510f91a5bc27e961ba77,40,58),(0x3005458ac6147a3a7efe7,41,47),(0x406fa8d99be22f47900c,41,54),(0x7013a7524ed3cda215850,42,47),(0x1301352625825e03ceab8,42,54),(0x13e08add2fa492e4f3276,42,56),(0x1cad0dab4cdd047d71e43,43,47),(0x4a64d77cde6b5ab9ff3c8,43,50),(0x6861626bcbbcea2309479,43,51),(0xd75cfe88bda5a48229be4,43,53),(0x33b745941857dfea3c9e8,43,54),(0x9d385580d7e83cfd6fee,43,57),(0x64f2c99681aa142ade09,43,58),(0xde6f874c4c7168a0bd626,45,57),(0x25699f6e847ef94ecfc357,45,58),(0x4ff04a44dd90e09ee2ceaf,46,57),(0x7e75977f371e6a0eea9ff1,47,48),(0x2944129553bbd47149b271,48,53),(0x4e6b87b2234e0b4c248599,48,54),(0x5b17b3caf10074893ce8bd,50,54),(0x2ebc0041b6d504b1078546,51,52),(0x293c5fdf53e166d335543,54,57),(0xd91f8ad3c5cfb72e082cd,54,58),(0x95c05faa8874bbae24dd59,56,57)]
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
theorem conclusion : AffineWireTree.Solves t1949 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1949

namespace W113Vega13.C08.N1951
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1951
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1951.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x22bb10afb19f167ce444eb5a,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13502012c02]⟩,⟨2,0x25d2bcf91d3051f119c6adc4,0x110020001111,[.raw 2 0x35fff55 25 0x13b0205392d340a3305252824041d061b0418041702113715]⟩,⟨2,0x51b10035f304c8e87b95d5a,0x110010001112,[.raw 2 0x35f7f57 23 0x13b0205390533143205300a24021d041b021702121913]⟩,⟨2,0x3fb641b7244bbd9cdcc022,0x201101111000,[.raw 2 0x3f5d57f 6 0x12c02013502]⟩,⟨2,0x1c2d8f5f926151d7dfcd1920,0x1000100111200,[.raw 2 0x1fdf57f 34 0x1300201af3b32384b3719367d34012b01261e201e1d461b0a163c0e02ac0903901b]⟩,⟨2,0x2298583b26094c8a3486,0x100101211000,[.raw 2 0x37ddd7f 30 0x12f021937193601e1310a2b112a08265a1d3c1a141801c8160a0e05bc17]⟩,⟨2,0x6bd64eccb38da22b83ef7be,0x1001121110000,[.raw 2 0x1f5d5ff 25 0x5392d340a3305252824041d061b0418041702113715013b02]⟩,⟨2,0x1a8fb972aa867ee56aa09378,0x1000100121100,[.raw 2 0x1fdf75f 15 0x130021e3b053401260c1d0a191e0b]⟩,⟨2,0x19054bcea6ef54fa146697e8,0x100100111200,[.raw 2 0x37df57f 19 0x12e0205390a3805330532021d0218060e0f0f]⟩,⟨2,0x342435feb01078ee7480128,0x1011010200111,[.raw 2 0x1d77fd5 30 0x1937193601e1310a2b112a08265a1d3c1a141801c8160a0e05bc17012f02]⟩,⟨2,0x1dcea0f01e5df9b364b36518,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xba6bee9f9321961727f7006,0x111011020011,[.raw 2 0x3575ff5 15 0x1e3b053401260c1d0a191e0b013002]⟩,⟨2,0x18a9bbb1d7c1d06f0f444a54,0x1001010121100,[.raw 2 0x1f7775f 39 0x13b0134013002090801963a4b3701e13101962f092b042905ee2464211e2002ac1d3c0d08b317]⟩,⟨2,0xcadaf8bdfa6aa0bcb73472a,0x110101020011,[.raw 2 0x35ddff5 39 0x1963a4b3701e13101962f092b042905ee2464211e2002ac1d3c0d08b317013b01340130020908]⟩,⟨2,0x869771d849d0fce643208b0,0x100101210001,[.raw 2 0x37dddfd 13 0x192f012b012a1907012d020904]⟩,⟨2,0x1ffbdb6434d528c6a116c06,0x1010110201100,[.raw 2 0x1dd7f5f 25 0x1390203043c371e36372c012b0c1d021c021a0a160c0d5a13]⟩,⟨2,0x745cf96fbe9bbb8a0d54d8e,0x100101121000,[.raw 2 0x37dd77f 23 0x12f0219364b2d062b01260a211e1d1e181414320e7d13]⟩,⟨2,0xb67299eff104d7e16e20ef6,0x1001001211001,[.raw 2 0x1f7dd7d 29 0x1320203041e3b193919360a310f2f192e012a061e0a1d041b02143717]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1951.length) := [(0x6256cba3f68d5abd39d0e00,9,40),(0x160c4b36fb43c1bc8ce4ac9e,13,51),(0xe6c28b8df1e896d1f625826,13,58),(0x10876fe59b0ca914e644f028,14,14),(0x611a466a6f933f557387000,14,18),(0x311087784440fecf8509c544,14,58),(0x274319810064f206a51a8e40,15,51),(0x2bbe9c9d8cc52aee6d2a6d5c,15,59),(0x2f3f7f2f8e960168d9767110,16,53),(0x2a888f8e3ce03f00c17efde4,16,59),(0x27c71c4c87dc7e894a65517c,17,48),(0x16fb3be6dcdba27efa5a2914,17,53),(0x86c810ec685906942b0662,17,58),(0x38eea4586540c74cf0d1cf8,18,18),(0x2272714686d7ef6be6b296b0,18,55),(0x176ebd9585a679d42accd242,19,58),(0x2527f7fd7e4049fd88aba74,20,30),(0x65202ed884471b71fca32f1e,20,39),(0x2cfd86cf211cd11131cdef70,20,49),(0x7171e1bc287b46e77fedae2c,20,52),(0x1bedba10d388b52ce728cfc2,20,56),(0xfb623841a7909ea76acd90e,21,54),(0x73017496f0556373b996fe,22,40),(0x2255d8ad7533ba978377f99e,22,54),(0x6b6050505318a0c4be2166cc,23,52),(0x2356c1ccc1a131bc1092b8,24,38),(0x18c2d929b911fb221f70bdd2,25,57),(0x1fd5b25315213c3c466a7dc8,26,48),(0x640e51dee7c8a0eb6cd934,27,40),(0x13fd691ea105397c24ae383c,27,50),(0x1d92bdb627511ab611254e72,27,56),(0x1b814acc7ed4ff4ebe3fbdc6,27,57),(0x2e7dacf60d9b6eebdb44f45c,28,29),(0x1f291cdb0ac66876db4aa062,28,47),(0x12a7ec3a929544d5eae74164,29,30),(0xcd1a6b5e2e71fa1d81628f0,29,31),(0x284b81720687c92c5b4093e,29,40),(0x4057c7b2f95804072fef094,29,41),(0x1f519867f8bdb550009d742,29,42),(0x2d233110ce6f044d6ce4e2,29,43),(0x19354b56c5d6886e54f60e8c,29,55),(0xfd1c33652c732f5cb6f6f10,29,56),(0x3a07ccf7af810d1f9ecb9768,30,57),(0x31b6b67e64c5498fb9912fa6,32,51),(0x80123fb18f202e974b01fc36,33,47),(0x24e56882e012d1ac1cb7f23c,33,54),(0x99df718ca7222a2724257cc,38,47),(0xedf1c08ab0c236bdbc360d9,38,48),(0x35124e6087d01434503d5e5,38,56),(0x32117306239d0eb76928ed6,38,57),(0xf23cfb9f58ee3ee768809d,38,59),(0x26a72647ba53ab1f5eb654,40,40),(0x24bc66efd7872efc680663,40,43),(0xe1c68554d3153ab44b775b,40,44),(0x6962107691c1299c0aeea5a,40,50),(0x2ea92911f4e13d2ec02cac3,40,52),(0x69c8f73d1b9e982fa51070a,40,56),(0x5781f71dada4bb721393225,40,57),(0x12f1166adeb4356267e34533,40,59),(0xad5fed2e01d7c3e78d081ed,41,51),(0x1800eaa15cb36618a8f754f,41,56),(0x1d945c80ebcef43d95690c,42,43),(0x31f818a488f8e2d204a4908,42,47),(0x327dc83a52235e464385416,42,50),(0x6466d691335350683451332,42,52),(0x364624fe455d40354208b89,42,56),(0x354713353110a320441eb1,43,43),(0xa77ff583bc7aefa697628c6,43,47),(0x64c0410e92e2b383aeac9e8,43,50),(0x7a79be582d46d4926ef58ee,43,51),(0x9107ea2d25df362d6c74fd3,43,54),(0xbac0327658bc9c21f2a8162,43,57),(0xd5c5d385bdcc89c4f124265,43,58),(0x6151bad0211c5157efad2816,53,53)]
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
theorem conclusion : AffineWireTree.Solves t1951 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1951

namespace W113Vega13.C08.N1954
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1954
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1954.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x31c97c29747d6ab64bd7f560,0x1000100111200,[.raw 2 0x1fdf57f 33 0x1300201823d1e382d370a365a340531012b1620041e121d2e1b04152c0e029d1b]⟩,⟨2,0x18b573bb80059c8a0d17588e,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13502012c02]⟩,⟨2,0xbfc1267414e47fd48c51b62,0x2110010000111,[.raw 2 0x35f7fd5 8 0x13502013b020304]⟩,⟨2,0x2370174f2994d2f3c620b134,0x2110010001111,[.raw 2 0x35f7f55 13 0x13d013a013501300209013b02]⟩,⟨2,0x26f79f7af0f0ee6c7002aedc,0x1000100121100,[.raw 2 0x1fdf75f 23 0x1300201963d7d34062b01263c1e3c1d0a193c0d02ac11]⟩,⟨2,0x11cb4405ea84c66d25c464ec,0x1110010000211,[.raw 2 0x15f7ff5 12 0x13502013d023b0138012e08]⟩,⟨2,0x33cf5956df16243b7fd0d8ba,0x1001010121100,[.raw 2 0x1f7775f 37 0x13d013401300601963a4b3701e13101962f092b042905ee2464211e2002ac1d3c0d08b317]⟩,⟨2,0x1a0badd1dd0a96e18c72989a,0x1001102110000,[.raw 2 0x1f5f5ff 30 0x13b02323d323a64381937192f322e012b01260a1f0a1e140e0a0d01c819]⟩,⟨2,0x66ad04b6e4cb040edfd606c,0x111011020011,[.raw 2 0x3575ff5 23 0x1963d7d34062b01263c1e3c1d0a193c0d02ac11013002]⟩,⟨2,0x1e27142d6f88800eb3f40bd0,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xbe66d4018c76a2bb77577e6,0x100100111200,[.raw 2 0x37df57f 26 0x12e027d3b7d38052b04210218021704153414680e020d028915]⟩,⟨2,0xab7a631c5a031134382731e,0x101100111200,[.raw 2 0x375f57f 14 0x13d013b012e06013b0138013506]⟩,⟨2,0x996ed15e440663873a52768,0x100102111000,[.raw 2 0x37df57f 26 0x12f027d3b7d38052b04210218021704153414680e020d028915]⟩,⟨2,0xac3d3511bb12bf5f02fbb0c,0x100101211000,[.raw 2 0x37ddd7f 30 0x12f021937193601e1310a2b112a08265a1d3c1a141801c8160a0e05bc17]⟩,⟨2,0x605dac6cbc19a360363b51a,0x10011001211,[.raw 2 0x3df5f75 12 0x13802013d023b0135012e08]⟩,⟨2,0x9d4286bfa23fde39d54e9c6,0x110210001111,[.raw 2 0x35f7f55 8 0x13d022404013b02]⟩,⟨2,0x27f0669957621bc1fb419a06,0x1101001210001,[.raw 2 0x177ddfd 36 0x4bf3c7d377d364b3403f43202f72c0a2b0d2a02290a26501d321101c80e09b01b012702]⟩,⟨2,0x2192f2f9d42809867404bdb0,0x110101020011,[.raw 2 0x35ddff5 37 0x1963a4b3701e13101962f092b042905ee2464211e2002ac1d3c0d08b317013d0134013006]⟩,⟨2,0x3685ba0fa70146f33918190,0x100101210001,[.raw 2 0x37dddfd 15 0x192f012b012a1907013d013b012d06]⟩,⟨2,0x2278b49c3da069d80f8ef2e,0x1100000111002,[.raw 2 0x17ff57f 30 0x13c0204f13b04f1381a2b0126142104921b0a190a170a15028e140aad15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1954.length) := [(0x227c0104e6914e3a898c11b6,13,51),(0x4d493cc9f21951d5ff758b16,13,56),(0x18c690bca81e8ede6e21c63a,13,58),(0x5fdc408cf17ede2cb9579444,13,60),(0x218819a6c6e25c8d01c5b4b4,14,14),(0x1d63f6fa10e905b45d573540,14,60),(0x5d2867c3656027ebfe63b4,15,56),(0x9e3a3bb02ec4574ac146c38,16,16),(0x853e6d61f40c712398b80a,16,43),(0x576f825e3ab401e3090e7480,16,45),(0x2b2b9a1779c234f9720ba330,16,46),(0x70377a27c468b8799e1dc58,16,61),(0xec7530da51057f9ecc80152,17,55),(0x4315517c12f9b5bd4e55c05a,18,52),(0x6e34ce57b5f0aee42521b1a,18,54),(0x91a895775537eb331bb17ca,18,55),(0xaaea6b79507da74b1b354b7e,19,60),(0x4f8a50e16f2eecafa22d457c,20,39),(0x81a38567349f3692fc90920,20,43),(0x7e74f399a3444582d0301abe,20,49),(0xbf399ae0906ad4dede881074,20,54),(0x5ac7e6fd98e4d10362e95262,23,52),(0x304e3d977f6202935f796ed4,24,24),(0x179caffa3c78e5613cf62a34,24,32),(0x7a6b5091096304a83d142c1a,24,52),(0x537647f0eb96d99b5f49bd4,24,55),(0x38fb344cd285fb18a9b19962,24,56),(0x1c704344151e5f482efda2a6,25,51),(0x65e72ccebe60aac32a640bae,25,59),(0x140410f2370414f0e8e67b18,27,56),(0x3305722d2b95f6be503c02c8,28,29),(0x9c5e90450ad588201b9b2d4,29,29),(0x1a6c4b7bd18a48c7dfcdd0cc,29,30),(0x65cf1fe3b9b7f6b0d2a5220,29,39),(0x543baeb099ab83f8d59d42,29,40),(0xc11a7970d798dd3eec84bce,29,41),(0x25150142d10a08787a899b9a,29,47),(0xcd57c661f8b3272a4ce2044,31,32),(0x17e01be1a66726952cddd08,31,43),(0xda90e19f66f3c317f73932c,31,45),(0x2a5c4ef68822faab1e61ce6c,32,46),(0x5877a799f943efc7c5a32066,32,51),(0x1bdae0bd7278a3484b7f289c,33,46),(0x5d0878c5baa5e3eca46dfdca,33,47),(0x15efb9b7bf5e48661c5a16f8,33,51),(0xbf1787f94fd69ecf6b6effc,34,40),(0x776dc091cee16cc93828351,38,47),(0xd33e042e2184ab3bd4fdbf1,38,48),(0x2e1ebbffd7a8c8347b1d6db,38,51),(0x651e95d19c5ba37ce58ab31,38,56),(0xbc5006a35225060fa906a30,38,60),(0x3350eaa711c088361ed7a27f,39,39),(0x368957f07ae9335a3bc6072,39,40),(0x10f059a47d8f5cb90c8f2a9,39,43),(0x17d505c9eba9f111725b22,40,40),(0x591b6dbd404fcccb698d636,40,47),(0xbab8a4c4d0a5e60a548edb7,40,56),(0x68edb6b0f7ab59eef6449e9,40,57),(0xffe9fc8ebbe41e9258b6584,40,61),(0xbb382417273d16c4c1544f4,41,56),(0x1d7d782666d5b225efc9201,41,60),(0xd6f461021d5e8321116a4b3,42,52),(0x1154aef243ca653cd29d0ba,42,61),(0x2702ef46187e6e72dd8f066,43,47),(0x1192d8e9bb188154487ba743,43,54),(0x6741783341b4e6c68c28efe,43,57),(0xdec64d89edfa28bd55c4531,43,58),(0x19b7ef1eb573f57e8505e441,43,60),(0x38041844752320698577e3,43,61),(0x7beefd7fc7203659b8e169b,46,48),(0x48b8e88fdbfbe3938e4d7f8b,57,61),(0x7f472775b4669b8dcbdede60,58,61)]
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
theorem conclusion : AffineWireTree.Solves t1954 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1954

namespace W113Vega13.C08.N1956
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1956
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1956.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2d095c0e4832343e89c76fde,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13b0201380135012c06]⟩,⟨2,0xb1c58e2199fe4aeddffe7f40,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x13e0201380135012c020908]⟩,⟨2,0x65a66ca71d751698ba5c6f36,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x13e02090401380135012c06]⟩,⟨2,0x79330235893baba62cb4e5b6,0x2110010000111,[.raw 2 0x35f7fd5 8 0x13502013b020304]⟩,⟨2,0x99ef44bea0b0603b531de3e6,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13502012c02]⟩,⟨2,0x17530231335734bd1d338e52,0x1110010000211,[.raw 2 0x15f7ff5 12 0x13502013b0138012e020908]⟩,⟨2,0x3de32ae945b33e9917373f4e,0x100100111200,[.raw 2 0x37df57f 26 0x12e027d3b7d38052b04210218021704153414680e020d028915]⟩,⟨2,0x13b40d694f1d62aa35aab666,0x100100121100,[.raw 2 0x37df75f 30 0x12e0204f13b04f1381a2b012614210a190a170a15028e1404920d0aad15]⟩,⟨2,0x2382580afb7afe567a2c6b38,0x101101211001,[.raw 2 0x375dd7d 23 0x3a92c0b2b062a3c1f0a1c0a1a32163c1203c211013102]⟩,⟨2,0x8cd06260d70129d93854f7ac,0x1101001210001,[.raw 2 0x177ddfd 32 0x733c193719360f3464324b2c022b032a0226101d0a11240e040d01f01b012702]⟩,⟨2,0x2094d2e167fa9800b897d818,0x100101211001,[.raw 2 0x37ddd7d 25 0x643701c82f092b04286427281f0a1e5a1203a9110131020904]⟩,⟨2,0x55b8bbca92256f584a3d6892,0x2000100110100,[.raw 2 0x3fdf5df 8 0x13e02013a020904]⟩,⟨2,0x4ba48306eeb8d9777000d2c2,0x110012001111,[.raw 2 0x35f7f55 10 0x1380135012c06013b02]⟩,⟨2,0x171a0fffac3a973b33361a46,0x1100000121001,[.raw 2 0x17ff77d 29 0x13c020a3e0a3d283819360f2e0126021f121d041b08180414060e2319]⟩,⟨2,0x8a6908cdd56d2b69d56285a,0x1100000111002,[.raw 2 0x17ff57f 28 0x13c02053d463b5038032b0221041d421b041802170415201401aa17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1956.length) := [(0x129b1d8c85734d74742b20bc8,9,22),(0x11b5b217427cea679ed562d2,9,40),(0x245c62d20881b375886f6576,9,42),(0x9597cf1145094effa122a0b4,13,54),(0x16dc17a953c272cbca5328fc,14,14),(0x4a14a5186f1cc67cd897860,14,55),(0x17c734d02855c8a94312cb704,14,60),(0xef7545f6d703fdf4a06a5800,16,39),(0x4944674543e10c2b9195d45e,16,46),(0x7424fb69c6e7a2910adaaada,16,47),(0x97e936e2392bf85ad420d0f6,16,49),(0x6a18b582ab13115f59969bc6,16,56),(0x2814cb28588ce0982d692f9c,17,54),(0x22e9ed84d6a5e577e4a1d2c6,17,61),(0x88b856dce23e0c08d0b05c78,18,54),(0x5624d461f52a206fef394c66,18,55),(0x91019f15d65f624f96b4ade6,18,60),(0x82f4f78631291f77524b2a42,19,61),(0xe2815f39be4d8192bef80940,20,39),(0x409925cb1298fc0951058b822,20,54),(0x605a7e24249e5180b920d9d2,21,54),(0x59c3574e5c42ba295973ea,22,40),(0x28bdd816b58f4991ace1778c,24,29),(0x336e676aa533d5630f0bbd2a,24,39),(0xd4bcb31062be8a6fe20f272,24,43),(0xcf0d7291b15e07d5ba2cda16,24,49),(0x15b90449473f93eee3ede226,24,56),(0xd4eebf8337b5becfbdb9e610,24,61),(0x537276cabda363babea809ae,25,60),(0xb03432f6833ca26f362c8448,25,61),(0xc2040c9b7b86029855bf0634,27,56),(0x97cd7aa44b2d4ab00f5307da,27,61),(0x78fcf01a4f46324cbd0e18f0,28,29),(0x759a5e90ea4d727096c424c,29,29),(0x8b642dc8b58d37f1bbdc6780,29,30),(0x4a7eaafca155c94bd09c10d8,29,32),(0x598654cd2439ed078400e10,29,41),(0x1cd5a246716ad2685f8ed358,29,42),(0x216db5c191498da99bda730e,29,43),(0x1af91991d75f7c390859b8850,29,46),(0x641f4eed9b39a88f8524a7f0,31,31),(0x2e8e9c92a9c3ee16a0c4708,31,47),(0x511a9f8387dc3997d59fff6c,31,57),(0xdf05a8910347870bce6f02b4,32,46),(0x4ba53a1c2bccc1ebe1cc0dde,32,51),(0x42079ae40f1c04f0333ad4d4,33,47),(0x1953a8647383bd6f2c9846354,33,54),(0x1e1dde08785860f8cc018efc,34,40),(0x63f0c72c27c4730e0df90fca,36,43),(0x1ad9f101aac7b605dd76805c,37,43),(0x132ac3d5e1aca28db4d4b693,38,51),(0x2424a7939db864dd2c4d03d,38,54),(0x1e09047b134ed1efe4d8f7f8,38,57),(0x2d0f66a971de8f7ff38527c3e,39,57),(0x1a62a9310544338bddc0b9c,40,43),(0x10b705c59cbc8e32d116fc5,40,55),(0x2ed8a54863efdeeec2f31587,40,56),(0x10ace6869b85a4aef0ad0bd5,40,60),(0x2530f2aa0fdc13fbfa6bef16,42,52),(0x15da0228773546905ff56f39,43,47),(0x228c589e6d242f545f971d0e,43,51),(0x6a4eb5fea32680b93495be33,43,54),(0x2a3fdbd6a2eef7fc04b5d22b,43,57),(0x2c005110cc8eb9b6aac230fe,43,58),(0x156e9fe0c88dffd94d9277e7,43,60),(0x1189bb0abd90a2afb1f2b68,43,61),(0x1c3bae8c3da3bcfa55454262e,46,46),(0xcaa68180caf1df75c34400ae,46,48),(0x89f6befab06bb69d42f2115a,46,62),(0x9a6cbc80894034a1e0ee0943,47,48),(0x24e41d7fc0b6b74ccc19ebd0,51,52),(0x3917120056d2c023623b7d138,53,53),(0xd05b3b198d770370e6be9e86,53,58),(0x271a4b3263287648dead3bea8,54,61),(0x15232e814fe97c27a829a8f2a,55,58),(0xa70576a6afa440f64111f68e,55,59),(0x12679842e8a0e0feb01d5b604,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 119
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t1956 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1956

namespace W113Vega13.C08.N1957
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1957
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1957.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xe724fde003c726707876d8,0x1000100121100,[.raw 2 0x1fdf75f 32 0x1300201873e0537018236062b01263020081e081d341b041a02163a0d029d19]⟩,⟨2,0x58b4384ac2aecdbc9848c0,0x2000100111100,[.raw 2 0x3fdf55f 10 0x13002013e013b013506]⟩,⟨2,0x62b28367ee0c23fc321bd8,0x2110010000111,[.raw 2 0x35f7fd5 8 0x13502013b020304]⟩,⟨2,0x53a614d205e0fc85fb5790,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13502012c02]⟩,⟨2,0x32e0ccda5d6935483a4888,0x211011001011,[.raw 2 0x3d75f75 10 0x13e02013b0135012e06]⟩,⟨2,0x3eef639bf30a043591efb0,0x110012001111,[.raw 2 0x35f7f55 36 0x3903e193c02f73a06873805ee2e102b01260a210a1f01aa1e0a1a02c00e0cc019013b02]⟩,⟨2,0xb324fb13f7f45ac4468c8,0x1211010000111,[.raw 2 0x1d77fd5 8 0x135020904012f02]⟩,⟨2,0x11d0498c9a568f96936178,0x1110010000211,[.raw 2 0x15f7ff5 12 0x13502013b0138012e020908]⟩,⟨2,0x35c3adf190440025f7520,0x1001102110000,[.raw 2 0x1f5f5ff 36 0x13b0203903e193c02f73a06873805ee2e102b01260a210a1f01aa1e0a1a02c00e0cc019]⟩,⟨2,0x11d5428585f7ce31488df8,0x101100111200,[.raw 2 0x375f57f 23 0x12e020904283d23380f35052d012b021f0814120e3c11]⟩,⟨2,0x27ec4a4824ab4430acf428,0x200100111100,[.raw 2 0x3fdf55f 10 0x12e02013e013b013506]⟩,⟨2,0x1093b00267e206bb42c478,0x10011001211,[.raw 2 0x3df5f75 12 0x13802013b0135012e020908]⟩,⟨2,0x146b99dc6d014e819fc980,0x100102111000,[.raw 2 0x37df57f 26 0x12f027d3b7d38052b04210218021704153414680e020d028915]⟩,⟨2,0x1e41c19c554cc04f58790,0x1100010121100,[.raw 2 0x17f775f 36 0x1350134012e02030804f13b04f1381a2b0126142104921d0a190a170a15028e140aad15]⟩,⟨2,0x75dd1419a2c37f99e90548,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x4826a959502f83f5aaa540,0x1101001210001,[.raw 2 0x177ddfd 32 0x733c193719360f3464324b2c022b032a0226101d0a11240e040d01f01b012702]⟩,⟨2,0x283c7c3d890e9810919f70,0x1100000111002,[.raw 2 0x17ff57f 28 0x13c02053d463b5038032b0221041d421b041802170415201401aa17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1957.length) := [(0xdeb3826827c78688bc0c20,13,56),(0x1945d8cfe83a931c478c70,13,58),(0x879d7d89af8f3f0b58f920,13,60),(0x9d8471b540b98a69d176a8,13,62),(0x7a50af742de66c3d0d6ae0,14,14),(0x1140b9c8a2edc74992520,14,22),(0x57e31a837cdde763b5d898,14,58),(0x80d741885d655346d33410,14,60),(0x74e62db29722e7d4db1f30,16,16),(0x15030de1ad4b4972363948,16,43),(0x4da8549a0c1393130b38a8,16,46),(0x167ac0a112d0e066d0e2278,16,49),(0x1dccc060ab07bd60132848,16,53),(0x9df2cd129361d0b084f530,17,60),(0x6890ce3b91fa6722322198,17,61),(0xf342772d3fc29dbccab638,18,46),(0xa9a42523e963370ff48ee8,18,55),(0x4b2b26b7f3a3862c42fe70,19,29),(0x40d1a0ddcbfa24f325f110,20,24),(0x84c783ca9cf8a039748c18,20,39),(0x1b1f3d6e1cb4ed5f06f6e0,20,52),(0x184468a1c8aaf57c0849648,20,54),(0x29227210ca85a0582c3f78,20,56),(0x1151849589089a4ea809c0,22,22),(0xe1eb3b39373e32e1a1010,22,54),(0x53e7e4513d74860c2500e8,22,62),(0x153e205cd0bef15427d49f0,24,56),(0x14a9cf5de4c66ba28bb1a28,25,51),(0xb0aa79da7cb4418e0632a8,25,61),(0x39400f86b78da9e46c1028,26,61),(0x96e19ae92718c82c248c0,28,29),(0x9171ac2e5c97f1f2b08e0,29,29),(0xb09d26599b4f2cf3b6bf60,29,30),(0xc21341bc7d8e59afbfc78,29,41),(0x3454c92889b5849f05568,29,42),(0x14b8ca3309c07f9f53f09e,29,43),(0x21c7752d8fc95b87608188,29,44),(0x35576de358e513fa74f340,29,47),(0x161bad552da69423c06b0,30,31),(0x3f2773e5891495d27b3520,31,31),(0x2f9db79b92ed6bebcc158,31,38),(0xc2fb38c79743f563c64f60,32,46),(0xe06059cc714b1e09d24b50,33,46),(0x24d8769ad1eba0fc05a640,33,54),(0x40e7d7fa73bc7dd531aa0,36,38),(0x10e0651b5b7c7b2464f63e,36,43),(0x3df5f17d9ebd90145500ac,38,51),(0x31addd51038b7b55c6b46c,38,57),(0x1cb68bc9d470e64a3388f0,38,61),(0x314cc040f686dd95f4df48,38,62),(0x19508d5586a5928f1df0804,39,39),(0x4d0d0fb500ee901d2cd1b,40,43),(0x1666827e1fa7080d6fe9ac,40,46),(0x30aeda9ac063357e4cd48,40,49),(0xcf12fde00bfd0e6e52af8,40,54),(0x7d66e25387ec691d271cc,40,55),(0x144a2dcdd69485ab6ee40c,40,56),(0x2de7bfa0b364abde7f5090,40,62),(0xf4671d58d479e0d83f1,41,43),(0x1a9479428850aacf2d4c0,41,54),(0xb5d3dbf3527682c6ab50c,41,56),(0x2f9e00c399f0181bb9716c,41,62),(0x17485ba818ccf06e80f6c,42,43),(0x1748ca0cd708e15de90480,42,52),(0x35c88494dd8e4d7b3716c,42,57),(0x68f31eca7a6be337349b8,42,59),(0x2215deed754d12b941fd10,42,61),(0x79ab194ba463461e3736b,43,51),(0x48669527687f0492fe427,43,53),(0x54300f5c7efee582cc5a17,43,54),(0xf3349263b33d506cf3e9b,43,57),(0x29aaa6b2080d0f80507671,43,58),(0x16c42487d6d985c4181ab,43,60),(0x13053f20e497fef9589016,43,61),(0xa4d4f1dfd6922b47647180,54,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t1957 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1957

namespace W113Vega13.C08.N1958
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1958
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1958.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x55231,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13502012c02]⟩,⟨2,70457,0x2110010000111,[.raw 2 0x35f7fd5 8 0x13502013b020304]⟩,⟨2,32589,0x2110010001111,[.raw 2 0x35f7f55 8 0x135020304013b02]⟩,⟨2,7431,0x1110010000211,[.raw 2 0x15f7ff5 19 0x13502013c013801320130012e012c0209020f]⟩,⟨2,0x2acb1,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13b020138020b04]⟩,⟨2,86029,0x1100100110200,[.raw 2 0x17df5ff 12 0x13b0135012e060138020904]⟩,⟨2,71666,0x100100121100,[.raw 2 0x37df75f 30 0x12e0204f13b04f1381a2b012614210a190a170a15028e1404920d0aad15]⟩,⟨2,5685,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x25c40,0x101101211001,[.raw 2 0x375dd7d 23 0x3a92c0b2b062a3c1f0a1c0a1a32163c1203c211013102]⟩,⟨2,47453,0x101001211011,[.raw 2 0x377dd75 28 0x53a373719363c2c012b0a230e1d041a0a160a0d01a0035a17013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1958.length) := [(750,0,0),(2303,0,1),(2544,0,2),(1708,0,3),(2420,0,4),(1407,0,5),(993,0,6),(1199,0,7),(1687,0,8),(1149,0,9),(1256,0,10),(2375,0,11),(2223,0,12),(491,1,1),(1481,1,2),(1961,1,3),(1469,1,4),(2266,1,5),(2354,1,6),(1840,1,7),(1154,1,8),(3052,1,9),(2221,1,10),(1216,1,11),(1006,1,12),(287,2,2),(1552,2,3),(1146,2,4),(2271,2,5),(2761,2,6),(2433,2,7),(2133,2,8),(1913,2,9),(1974,2,10),(723,2,11),(1745,2,12),(928,3,3),(2000,3,4),(1839,3,5),(1415,3,6),(2039,3,7),(1939,3,8),(1301,3,9),(1978,3,10),(2087,3,11),(1793,3,12),(0xbe055,3,46),(0x198ce,3,47),(31117,3,55),(0x8f71e,3,60),(890,4,4),(2763,4,5),(1445,4,6),(1409,4,7),(1163,4,8),(1861,4,9),(1778,4,10),(1357,4,11),(1485,4,12),(274,5,5),(1706,5,6),(1986,5,7),(1912,5,8),(1184,5,9),(797,5,10),(2846,5,11),(2736,5,12),(571,6,6),(1504,6,7),(2744,6,8),(1220,6,9),(2563,6,10),(1950,6,11),(1642,6,12),(991,7,7),(1592,7,8),(2376,7,9),(2703,7,10),(1986,7,11),(732,7,12),(764,8,8),(3088,8,9),(1927,8,10),(1430,8,11),(1712,8,12),(48,9,9),(1945,9,10),(2194,9,11),(2292,9,12),(0x12ac94,9,29),(0x27930f,9,47),(682,10,10),(2213,10,11),(2263,10,12),(725,11,11),(1306,11,12),(779,12,12),(0xdc473,14,54),(0x63940,14,60),(13048,18,43),(0x3975d,18,47),(0x246e4,20,47),(0xf5670,20,54),(27947,24,43),(0xe3a44,24,49),(0x28de1,24,55),(0x48349,24,56),(0x31b50,27,29),(8966,27,43),(0x4da14,27,48),(0x4c506,27,58),(64710,29,29),(0x1aeae,29,32),(0x2f2c2,29,39),(23002,29,43),(0x830fa,29,44),(0x81bae,29,46),(0x955f6,29,54),(0x9e7bb,29,55),(0xc7d39,29,56),(86954,29,57),(0x1e49f,29,59),(0x333d6,31,47),(0x1bee1,31,52),(0x35250,31,54),(0x6f41d,31,58),(81408,31,60),(35018,32,60),(20764,36,43),(0x1697c0,36,54),(32831,37,43),(16452,38,46),(3269,40,43),(63799,40,60),(44374,43,47),(8335,43,52),(55106,43,53),(73290,43,54),(65884,43,58),(10696,43,59),(0x53a52,45,46),(0xbe319,46,47),(0x11d0b1,46,48),(0x8f52e,46,56),(93829,46,57),(44949,46,58),(0x1a8971,46,60),(0xb7f55,47,48),(0x297d8,47,51),(0x782a4,47,55),(0xf2a35,48,54),(0x11019b,50,54),(0x8f0e2,51,52),(0x5ce7a,52,55),(0xc9a36,53,58),(0x26e7e,53,60),(0xb6201,54,56),(49659,54,57),(0x59f6b,54,58),(0xf9ab9,54,59),(0x10f059,56,60),(0x10e362,57,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(56,![13,-17,-25,3,-17,40,-15,2,-1,10,36,-20,-28]),(935,![5,-9,17,-11,-5,-12,32,-18,-2,20,-40,-1,25]),(644,![16,-3,-35,3,-18,13,22,-6,16,-12,13,-40,21]),(88616,![1,-1,-1,-1,-1,-1,3,-1,2,0,-2,-2,4]),(264,![7,-5,-6,-11,-6,-10,28,-11,20,-4,-19,-18,40]),(1013,![15,-27,-11,9,-16,21,25,-8,-24,40,1,-18,-13]),(629,![10,15,-33,-8,-19,34,-18,5,21,-40,31,-24,-14]),(147,![15,0,-34,-6,-7,-11,40,20,14,-6,-27,-17,38]),(36630,![1,3,1,-1,1,-4,-3,2,1,-3,1,2,3]),(593,![34,-22,-29,9,40,18,-28,-30,-23,-16,-24,15,15])]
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
theorem conclusion : AffineWireTree.Solves t1958 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1958

namespace W113Vega13.C08.N1960
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1960
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1960.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x19fe2,0x201101111000,[.raw 2 0x3f5d57f 6 0x12c02013502]⟩,⟨2,0x58552,0x1000100121100,[.raw 2 0x1fdf75f 10 0x1300201370209020706]⟩,⟨2,74017,0x110001020011,[.raw 2 0x35fdff5 26 0x13702012a01290128032614210a1f1e1a66180a140a13029815]⟩,⟨2,0x25f7b,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,10414,0x111001020011,[.raw 2 0x357dff5 23 0x13702090419341e30012b0c1f02190c180a10020f3c11]⟩,⟨2,0x20521,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,13341,0x1001110121100,[.raw 2 0x1f5775f 26 0x12a01290128032614210a1f1e1a66180a140a13029815013702]⟩,⟨2,37078,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13502012c02]⟩,⟨2,57161,0x2110010000111,[.raw 2 0x35f7fd5 10 0x1350201360134013306]⟩,⟨2,51813,0x110110201110,[.raw 2 0x35d7f57 10 0x135012c012706013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1960.length) := [(1696,0,0),(3008,0,1),(2024,0,2),(3921,0,3),(3799,0,4),(2905,0,5),(3216,0,6),(2962,0,7),(2578,0,8),(3517,0,9),(2911,0,10),(3129,0,11),(2904,0,12),(1130,1,1),(3484,1,2),(3133,1,3),(3027,1,4),(4683,1,5),(1638,1,6),(4252,1,7),(2892,1,8),(2953,1,9),(2777,1,10),(1561,1,11),(2966,1,12),(2214,2,2),(2511,2,3),(2073,2,4),(2056,2,5),(4336,2,6),(2013,2,7),(3717,2,8),(2683,2,9),(2970,2,10),(4200,2,11),(4082,2,12),(1408,3,3),(3614,3,4),(2683,3,5),(3080,3,6),(3223,3,7),(2622,3,8),(2955,3,9),(3022,3,10),(3402,3,11),(3002,3,12),(0x42150,3,24),(0x10397b,3,34),(0x410486,3,36),(5208,3,40),(0x17cae3,3,51),(0x35befb,3,53),(2261,4,4),(2170,4,5),(2795,4,6),(3107,4,7),(2456,4,8),(2699,4,9),(2738,4,10),(3738,4,11),(2822,4,12),(1675,5,5),(3673,5,6),(1696,5,7),(3547,5,8),(3445,5,9),(5020,5,10),(2938,5,11),(1722,5,12),(1630,6,6),(2988,6,7),(3248,6,8),(3848,6,9),(1855,6,10),(1669,6,11),(3872,6,12),(1895,7,7),(3010,7,8),(2548,7,9),(4094,7,10),(5808,7,11),(2600,7,12),(0x85738,7,54),(1831,8,8),(3238,8,9),(3108,8,10),(2242,8,11),(3029,8,12),(2119,9,9),(3205,9,10),(2145,9,11),(2718,9,12),(0x3b225,9,34),(17767,9,42),(0x461f8,9,47),(0xe032c,9,51),(0x209cca,9,54),(1715,10,10),(1128,10,11),(2349,10,12),(1928,11,11),(4677,11,12),(2160,12,12),(5631,14,43),(0xbf56e,14,47),(8834,18,43),(0x4357d,18,52),(16000,20,39),(9398,22,24),(31095,24,25),(13394,24,26),(37913,24,31),(0xb60e3,24,35),(0x5045e,24,39),(95137,24,45),(0x7a306,24,52),(35793,25,27),(72638,25,29),(19741,25,54),(93382,26,51),(0x24e7a,26,54),(94157,27,29),(89299,27,36),(0x6bafa,27,47),(92790,27,49),(0x3f09f,27,50),(0x1c13e,27,51),(0x4152b,27,52),(0x39dec,29,31),(0x4de72,29,35),(0x1a1d2,29,55),(0xe80b6,31,36),(14225,31,40),(55200,31,47),(0x20e30,31,53),(0x2f3c0,34,39),(0x5aee6,34,52),(0x28ad3,34,55),(0x13e8dc,35,51),(13518,36,43),(0x249c46,36,46),(0xacdbc,36,52),(4867,37,43),(0xa585a,39,51),(0x93371,39,54),(10220,40,52),(77795,40,55),(809,42,43),(16375,42,46),(80987,43,47),(34233,43,51),(18640,43,52),(19400,43,53),(0x24d4cd,44,47),(0x2dc62,46,47),(0x4fc36,46,48),(0x2e46d,46,49),(0x1af7e5,46,51),(0x755de,46,53),(0x221bf7,46,54),(0x36d05,47,52),(0x11d710,51,52),(0x132a84,51,55),(0x55935,52,54),(0xbc3af,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(540,![1,10,-5,-3,-14,27,6,-37,6,15,21,-40,-17]),(1715,![11,-40,23,12,11,20,-28,6,-1,7,-25,-29,8]),(1707,![7,18,-40,4,8,17,-24,27,-8,-2,27,-2,-32]),(352,![13,5,-3,16,15,-14,-20,8,-34,-27,-11,40,27]),(91260,![4,-2,-3,1,2,-1,2,-1,-2,4,-1,0,0]),(1062,![37,-17,-25,11,15,-7,20,-6,-16,40,-15,-5,1]),(10,![1,25,-11,2,-7,-25,17,-40,9,5,27,32,-13])]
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
theorem conclusion : AffineWireTree.Solves t1960 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1960

namespace W113Vega13.C08.N1962
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1962
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1962.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x4298f4b4a491bcf8849c,0x2001100111000,[.raw 2 0x3f5f57f 23 0x138020536053505310530052f021f0219040e020d0f13]⟩,⟨2,0xe0dc054c1fcfb8a34d8,0x1001200111000,[.raw 2 0x1f7f57f 23 0x1380219351934012b012a32240a210a1f0a1e141b6413]⟩,⟨2,0x3cdfeeb977e55c7f9990,0x200101111000,[.raw 2 0x3fdd57f 8 0x12f020135020904]⟩,⟨2,0x8e38b21cbdc16286098,0x1001100211000,[.raw 2 0x1f5fd7f 29 0x13802492b242a02290dd623142005e41e141a0a160a1202fc0e0ea115]⟩,⟨2,0x39e263fff8c1d12cab8,0x1001210101100,[.raw 2 0x1f7775f 31 0x1370214360f351931282f142d012b50240821021f281d061902130a0d7d1b]⟩,⟨2,0x2cea6453fd0f3ae3efc,0x1101001210001,[.raw 2 0x177ddfd 8 0x132020b04012702]⟩,⟨2,0x33186d0fa56263421c,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13502012c02]⟩,⟨2,0x10c6aaea65b1df41aac4,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xf51f240bc57610ff2f4,0x100100121100,[.raw 2 0x37df75f 27 0x12e022d383234322d022b0221121f141d02170214140e020d3717]⟩,⟨2,0x5134409df87584c7348,0x1011010020111,[.raw 2 0x1d77fd5 29 0x193101c82d0b2b01260a215a1d0a1a5a181414640e0a0d029317012f02]⟩,⟨2,0xafd366398dc5c23ebf0,0x1011210000111,[.raw 2 0x1d77fd5 21 0x23380f31012b0a24061f081b04140a0e1911012f02]⟩,⟨2,0x500c1b982b7fc136c78,0x1001012110010,[.raw 2 0x1f775f7 8 0x134020104013602]⟩,⟨2,0x2115942f9b4d5d51b5cc,0x110201010011,[.raw 2 0x35fddf5 31 0x14360f351931282f142d012b50240821021f281d061902130a0d7d1b013702]⟩,⟨2,0x664863290f69abcd00,0x2001100111010,[.raw 2 0x3f5f577 10 0x1330201360135013406]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1962.length) := [(0x36196c422284c78c34b4,3,41),(0x14ca6082ef6a4f844c,7,38),(0xa632f42028fa21a1e28,13,13),(0x1ba80f1b525753ba0960,13,14),(0x158b7b8c80bde3571aa0,13,26),(0xffb75da25550c96a960,13,31),(0xcaa604360210655230,13,33),(0x2becc6c7eace1fde2f9,13,43),(0x56366fb416623d357058,14,14),(0x5ac4eb861c8f5c7571c,14,46),(0x19ed017a181c56a95d0,15,31),(0x2072ae90239073bf6398,16,31),(0xc93400fa4b0ba2925a8,16,45),(0x6088ccaa3b5531f7f18,16,53),(0x36e0676ec742043f16f0,17,46),(0x9542e9ad5f7f3138e58,17,51),(0x3242024bc47a333358e,18,43),(0x1fd354a7b89df7b0df28,18,45),(0x15637b247ee27981d2d,19,43),(0x165c2a9ff20e7aae862c,19,45),(0x2f28ecee4aba5570e58,19,46),(0x4644b9cbff35026bebfc,20,49),(0x1db4029a0ad852e35a0,21,29),(0xfc0d77ea8d0cf70557,21,43),(0x5b760b98aa4fb42f90,22,43),(0xb017bb7e1b91a864df0,22,49),(0x11977e676685e43ee0d,23,43),(0x13a52992a0f9acfbe8f0,23,45),(0x3310a97f1f63d90e8094,23,46),(0x306b4b1755a6ccb8e88,24,38),(0x46fcaf957c515ac098,24,40),(0x275bcdfc19e59027aa60,24,52),(0x15c79e42714f2b069b78,25,29),(0x67b736802b4cd6c80e0,25,44),(0x758c2d9861df5ede71c,25,46),(0x3460df8e01cc7bdce898,25,52),(0xa514ef055f6cb284760,26,33),(0x1bdd5a266fdf29e1814,26,43),(0x1e1777165bea6086fd80,26,45),(0x27233c89ebf4ff95d3dc,26,48),(0x2dd1b8207340362305e8,26,53),(0x3fd8b68b535a5bb00bf,27,43),(0x1b58c665c0bfe552ca3c,27,52),(0x30667bb80267c7c7481,28,43),(0x2305d5e3c94097c87430,28,49),(0x6f7014452d562933d98,29,29),(0xc64e557e733a503d0e0,29,30),(0x9d06981a8774d2d9e54,29,42),(0x10f81199c091f94c6a30,30,39),(0x4c5e8b435c8c5baf734,30,43),(0x23c818564f496ec1690,31,31),(0xcca2b229c27cc406d70,31,32),(0x2a0b2c5aea17eae9a18,31,33),(0x71aee4f1741af9e6e4,31,40),(0x6d9faab0b197308548,31,43),(0x5addcdd6de4c1197270,33,33),(0x1bea76aa1eeee32e3c0,33,43),(0x6ec3bf76d0cdac45e29c,33,47),(0x1334c36f283b35c1fcc4,33,53),(0x2b2bf3ac0397d3f0b08,38,46),(0x5460989379f49496fee,38,47),(0x25321681099c17def8e,38,52),(0xa14f0b3a49ba3da54c,38,55),(0x5ff31a1e4988ca0c1a34,39,39),(0x10c35180edfed82cfe,39,40),(0xa07d101c3ce257337eb,39,42),(0x18b4caafdcffd958c48,40,49),(0x18891097cd24f1c2a56,40,56),(0x533b6bcfb7f8c6311b,41,43),(0x62d468c5264aa805f18,41,47),(0x1755dcc4d5d0827c420,41,52),(0x93bbea0a9d7d6fcb8ee,41,56),(0x235c3dd73db7519f6b6,42,46),(0xefff64433e0ed9df4a9,42,47),(0x141062528aa35948796,42,49),(0x12f70b9a6f3d9536cb3e,42,52),(0x1c1b8c3f5806d76ae35,42,56)]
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
theorem conclusion : AffineWireTree.Solves t1962 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1962

namespace W113Vega13.C08.N1963
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1963
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1963.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xd44f97cd0e617ee7bdb0,0x1001100111200,[.raw 2 0x1f5f57f 8 0x130020904013802]⟩,⟨2,0x6d1cfcf302d4e92a4438,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1360134013306013802]⟩,⟨2,0xedb41e8786acc9834ee8,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020138020904]⟩,⟨2,0x10bcdc4b778b5bcae6be0,0x1001210101100,[.raw 2 0x1f7775f 31 0x1370214360f351931282f142d012b50240821021f281d061902130a0d7d1b]⟩,⟨2,0x127580f6b5ce58eeb5ea8,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x10679633b27e09b3165b0,0x110201010011,[.raw 2 0x35fddf5 31 0x14360f351931282f142d012b50240821021f281d061902130a0d7d1b013702]⟩,⟨2,0x2f50c764f82764816b10,0x2110010000111,[.raw 2 0x35f7fd5 10 0x1350201360134013306]⟩,⟨2,0x5fbb76b47cec2c03bcf0,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13502012c02]⟩,⟨2,0x115d0e90458af27227b90,0x200101111000,[.raw 2 0x3fdd57f 8 0x12f020135020904]⟩,⟨2,0x2eb0be9a4d2b3b91d5e8,0x110012000111,[.raw 2 0x35f7fd5 10 0x1380201360134013306]⟩,⟨2,0x25d9afb52a05af3036d8,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1963.length) := [(0x1459550c39b813c3cf890,3,13),(0x2a086cff28e6a0c18240,3,15),(0x50347f3919f8bbf727c60,3,16),(0x6188a118bcb071765d4a0,3,18),(0x262dbcd7a180cfbd5518,3,40),(0x898fcee713832863b210,3,41),(0x578b608ae79f849c8d538,3,53),(0xef1e4d31e68e45ecc60,13,43),(0x1f9e12b912da67e49c7d0,13,48),(0x14a44b5cf47fda4ea2c8,13,51),(0x2f3008430ddaae00def8,13,53),(0x273947fd381e78339a360,14,14),(0x1ece26d24b79571d86f0,14,53),(0xbb648c019ee3bc07e800,16,46),(0x16d32aa9462de25dd8ce,17,43),(0x1e1823aa36fa7a1d2bb98,17,47),(0x18cd9b1d028445c72dc80,17,51),(0x275545f31eb3ca2b34f8,17,52),(0x24d568b81f6051b5e140,18,43),(0x1681fdc0959449f8ef598,18,46),(0x29576c81bb26379fc50e0,18,52),(0x98dbc18e79cd0bf6b668,19,47),(0x7d0ed6a50d6099978880,22,29),(0xb47053ea2ed4952d1a8,22,49),(0x6b219b36b8d1e4ab338,23,43),(0x2c0f5ce85fce3110d2d8,23,49),(0x162ae5129dba31ef5e180,24,45),(0x769969240c087e993600,24,48),(0x126245487ee8516dbc688,24,49),(0x2ecd177640538b5ed69c8,24,52),(0x112883709b63f64273d88,24,54),(0x32ce09aa3d62e7b40668,25,52),(0x126c91993f6065d07af6,26,43),(0x419466510ccde18f35b0,26,52),(0xbfc7c05b3ba95cc656f8,26,53),(0x22a64d410c89441e5eea8,27,47),(0x544d666f57b0d7da8098,28,49),(0x5ea742a5c4edc5f71190,29,29),(0x25eee3a3a921625ef150,29,31),(0x1542399bd3f9dcb698930,29,39),(0x290150ea789cd44ad9f0,29,42),(0x10661a4f8fce6ff6e426,29,43),(0x29f17fec1df2972d43ab0,29,47),(0x229d6a2d45ea131fadc50,29,50),(0x1b60bdf20401696ee7f0,29,54),(0xc63e44d443dc982749e,30,43),(0xfa0a15a403ed1b14878,31,43),(0x52c3f9f99b33dc0a4ac8,31,54),(0x1e61a9ad878b99ab2380,32,51),(0x8f4c738a54aaab45c98,33,43),(0x4bbd983889e0df613b710,33,47),(0x157c2cc0b59abcffa1078,33,48),(0x768561c0bbb8298a5528,33,53),(0x410523d91d75d44a1e60,35,40),(0x3442fbada35393425428,35,42),(0x222ffd09d5bce928f8a78,35,50),(0x33d222bbbcd20e2dbc8c8,35,51),(0x47b61ce89e01f3e2438e0,36,46),(0x1761152d6f67f9bf171cb8,36,56),(0x731f39562f2dd2e24658,38,55),(0x3390bceabd1ae59291be8,39,39),(0x16054c8617966a8a8f42c,39,49),(0x1d15546273706343757,40,43),(0x1b11b1c1df47249be4a8,40,45),(0x1d054336f1b6550e0350,40,46),(0x35ee639bd110c99790,41,43),(0x23618d813dd83efbb2dc,41,47),(0x5dafb1be7bb111805744,42,47),(0xa83077b92ee23f9dc74,42,52),(0x7bf7b5e9d5680a96ba8,42,56),(0x16ba0fa6d74fb4c426d5,43,44),(0x1a31b23972ab5bc47484,43,51),(0x32fd36b5a65f42c88cd70,45,48),(0x6003dec142389e5853258,45,51),(0x44e2195e2600b384f9194,46,48),(0x1110cb6c4aed1cabf9584,46,53),(0x366b75005ecb8abb2aa8,50,51),(0xc407a3d455b11216fe4c,50,52),(0x4bf42831d2dd002bd8c0,51,51),(0x4bad7a6b64d24d60f4df8,52,55),(0x1caaf3d939d1f76608e64,54,56)]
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
theorem conclusion : AffineWireTree.Solves t1963 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1963

namespace W113Vega13.C08.N1966
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1966
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1966.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1678ea757e0220e029fc0,0x2001100111000,[.raw 2 0x3f5f57f 25 0x136020a310530192f142d012b2824041f02121e0e020d3715]⟩,⟨2,0x3ed9881a374945a13a58,0x1001200111000,[.raw 2 0x1f7f57f 27 0x136021935072b022a02de240a210a1f461e501b3c0e0a0d039015]⟩,⟨2,0xb57a527a79253f190a7a,0x1001100211000,[.raw 2 0x1f5fd7f 31 0x13602492b242a012901280dd623142005e41e141a0a160a1302fc0e0ea117]⟩,⟨2,0x8f47f3884fb01a0bee2,0x110101020011,[.raw 2 0x35ddff5 36 0x1963401963202ac3102ac2f062b012904d82446213c1f01f01d780d079d170135020904]⟩,⟨2,0x95f0a2e736a8e68591a8,0x100101211000,[.raw 2 0x37ddd7f 29 0x12f0202c5310d2b182a0926642301821d5a1a2818028416140e07cf15]⟩,⟨2,0x419750f9c01a46fc645a,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x132020127020b04]⟩,⟨2,0x8695c79e3a14e047aa98,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x10bffd2e2503576053c4c,0x1000010121100,[.raw 2 0x1ff775f 26 0x13502012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x4a813d74e3c55b9ac784,0x1001010121100,[.raw 2 0x1f7775f 36 0x13502090401963401963202ac3102ac2f062b012904d82446213c1f01f01d780d079d17]⟩,⟨2,0x1a07e829b99c32957fb6,0x100201111000,[.raw 2 0x37fd57f 21 0x12f0223360f31012b0a24061f081b04140a0e1911]⟩,⟨2,0x8dcf50e52dbeb9a68b76,0x1011210000111,[.raw 2 0x1d77fd5 21 0x23360f31012b0a24061f081b04140a0e1911012f02]⟩,⟨2,0x4f8cdd567077eb4fe6b8,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020132020b04]⟩,⟨2,0x13a8af1715781e3805d0,0x110011020111,[.raw 2 0x35f5fd5 31 0x5a350531052e042b04210420261e201d061b021a0219240e080d6e1b013602]⟩,⟨2,0x2f6bf9c9d1d0f6985d8a,0x110011200111,[.raw 2 0x35f5fd5 31 0x492b242a012901280dd623142005e41e141a0a160a1302fc0e0ea117013602]⟩,⟨2,0x1578bd325242fd71cb3a,0x110211000111,[.raw 2 0x35f5fd5 27 0x1935072b022a02de240a210a1f461e501b3c0e0a0d039015013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1966.length) := [(0x86621486d372fd253da8,3,16),(0x43e1f5cc75402a96769e,3,41),(0x8b56cfcf3b9445ff80c0,3,42),(0x54daa2a68e4f2214738c,13,13),(0x93d30d46de687fa2798,13,14),(0x50cd6f66946840ca5ef0,13,16),(0xdfd4b5d5ba5ca7a0dbc,13,19),(0x112b6c8a314e0bafd8f8c,13,22),(0x19656dd30882461805c0,13,26),(0x1517b547e65d1d28d5b8,13,32),(0xbe7c86f82f3ddc419138,13,33),(0x1ca639f4a0bab8f3a7c08,13,35),(0x17fdf2cdc23dd777800a0,14,14),(0x50b0a3c221ab7626200,14,17),(0x4b2bc58ede13932a1264,14,25),(0xf708bb58f20a94131320,14,26),(0xb5bbb4a97d3a3444dd4,14,28),(0x42c67fd008f9c5b4a4f8,14,32),(0x8226ddbf764f5f945dc,14,43),(0x89a43c493b61c9e18ce,14,44),(0x221c88d5f79bd85b3dd6,15,45),(0x1c2851368fa764217ebc,15,47),(0x11e027b10592322321c66,15,53),(0x27c75225d286ec4d5b50,16,45),(0x11a390b1b86080266db58,16,52),(0x9916a9db2725b68ed04,18,43),(0x1535651b9e4197ef52e4,19,29),(0x8815aa7beb50d26cda4,19,43),(0x2cc5435980ff98edce14,19,51),(0x73277373cd18dfa99fd8,19,54),(0x75bd428a9b36714e4754,20,22),(0x26fe7b75932116610a20c,20,39),(0x200edc4f9514e9850384,20,43),(0x3861f8997aff2f93d5a7a,20,49),(0x124b03e87dcaf3693dc4,21,25),(0x8b139e382ace7b81152,21,43),(0x1b549321a2b6c5748f04,22,24),(0x13d9f2995a84660dafc0,22,43),(0x1c2851368fa764217ebc,23,35),(0x34cb4567f476a2726a4,23,43),(0x1d44d30d961185752fa,25,38),(0x452c6a1ed8ae09a8fae,25,42),(0x978dc9dbb3db1757eb0,26,43),(0xc2603d2f3c8bd31f05ec,26,45),(0x1e696de5f8f2050c6112,26,49),(0x37d80fed9622291fbfe24,26,53),(0x36006e2d721fc4c8b30e2,27,49),(0x11f05d6a209bdf962a8e,28,43),(0x88d9ad4ad416090f933c,28,49),(0x4030a4ff29cd2aa5f38a,28,54),(0x10064173bedeb5f8005d4,29,29),(0x3762cb00e2b8b0eba58,29,41),(0x166c219d0399ddb12b9d6,29,50),(0x8457c96767f0e741fff8,30,31),(0xb4353af6ca95b409918,31,31),(0x125ed70f53e2e37a799a,31,40),(0x2831b6abbde3a7d4a558,31,43),(0x4600d78de214f8a422c,33,43),(0x34130573840d39579e2e6,33,45),(0x50774a71ebbbad735a626,33,47),(0x13ccfffffd23d9a56e07a,33,52),(0x5dff6b206a5f7acf1fb6,33,53),(0x1ac6b5ed6fdc239dd34,35,38),(0x29d732223c3dd8793838,35,41),(0x419fb9b7180022180ba0,35,42),(0x4890f3dc7bce954e1a77,38,47),(0x9f4b312906d88ba5e6f,38,49),(0x31a311af98ffbf414b94,38,53),(0x13cae09e0e375e326d5,40,53),(0x10fa9741a935a8b9812,41,43),(0x1fb16835d1ac475ac6f5,41,54),(0xa49ffdfc6212f96f49,42,43),(0x5b1d1f684850c362ee07,42,44),(0xe36074685135444f10,42,47),(0x1d7faf4793cd213c8ad7,42,53),(0x267b00d4fb572ff3ed7,51,51)]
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
theorem conclusion : AffineWireTree.Solves t1966 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1966

namespace W113Vega13.C08.N1967
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1967
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1967.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x33db2,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020136020904]⟩,⟨2,0x5a525,0x1001100111200,[.raw 2 0x1f5f57f 8 0x130020904013602]⟩,⟨2,0x399df,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,56514,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,39103,0x1011010200111,[.raw 2 0x1d77fd5 29 0x2c5310d2b182a0926642301821d5a1a2818028416140e07cf15012f02]⟩,⟨2,65349,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04013202]⟩,⟨2,20676,0x111011000211,[.raw 2 0x3575ff5 8 0x136020904013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1967.length) := [(2035,0,0),(4675,0,1),(4821,0,2),(4971,0,3),(5364,0,4),(4421,0,5),(4641,0,6),(4538,0,7),(4897,0,8),(4507,0,9),(5436,0,10),(3931,0,11),(4393,0,12),(2718,1,1),(5034,1,2),(4544,1,3),(4383,1,4),(4494,1,5),(4506,1,6),(4639,1,7),(4512,1,8),(4612,1,9),(4753,1,10),(4650,1,11),(4812,1,12),(2352,2,2),(4619,2,3),(4310,2,4),(4717,2,5),(4694,2,6),(4837,2,7),(4718,2,8),(4709,2,9),(4781,2,10),(4600,2,11),(4776,2,12),(2310,3,3),(5051,3,4),(4679,3,5),(4629,3,6),(4658,3,7),(4652,3,8),(4641,3,9),(4665,3,10),(4798,3,11),(0x3a7fed,3,12),(7095,3,24),(0x1e9b09,3,34),(0x1db823,3,36),(71859,3,40),(38101,3,43),(0x1ea37a,3,51),(0x4abef,3,53),(2625,4,4),(4807,4,5),(4661,4,6),(4521,4,7),(4388,4,8),(4793,4,9),(3768,4,10),(5225,4,11),(4904,4,12),(2369,5,5),(4806,5,6),(4826,5,7),(4974,5,8),(4727,5,9),(5249,5,10),(4446,5,11),(4604,5,12),(2429,6,6),(4849,6,7),(4926,6,8),(4754,6,9),(4981,6,10),(4558,6,11),(4590,6,12),(2413,7,7),(4941,7,8),(4760,7,9),(4932,7,10),(4637,7,11),(4639,7,12),(2468,8,8),(4816,8,9),(4597,8,10),(4688,8,11),(4565,8,12),(2372,9,9),(5027,9,10),(4700,9,11),(4745,9,12),(3256,9,40),(0x264b99,9,48),(0x502832,9,50),(0x57e1b,9,51),(1763,10,10),(5569,10,11),(4945,10,12),(2386,11,11),(5052,11,12),(0x9b001,11,50),(2516,12,12),(0x32fdd,12,35),(7362,12,43),(0x1408de,12,53),(0x58628,12,54),(0x1f61b,13,50),(0x4b83a,13,52),(0x255c4,14,14),(0x98a6d,14,47),(0x7a013,14,50),(2435,14,52),(0x6aa4b,17,47),(13338,18,43),(0x4754e,18,47),(74868,20,29),(0xa18c7,20,49),(1192,23,43),(0x5127d,24,29),(58015,24,35),(0x5cbcc,24,39),(0x34b1b,24,45),(96901,24,53),(0x9d3a9,27,47),(0x8c3d6,29,36),(47362,29,40),(0x4b37b,29,47),(0x76639,29,48),(0x44a38,29,49),(0x29424,29,50),(0x17d78c,29,51),(0x5466e,29,52),(0x3b439,31,52),(813,32,40),(0x1964f,32,47),(18663,32,51),(0x14d013,35,36),(36340,35,40),(0x3afa9,35,48),(0x1c48d1,35,51),(0x31a01,36,39),(65331,36,43),(0xcd146,36,45),(0x51bb8b,36,47),(22570,36,52),(0x2da65c,36,54),(13353,37,43),(567,38,40),(23989,38,51),(17244,38,52),(8737,39,40),(0x2fbc6,39,51),(21249,40,44),(0x2009c,40,53),(35504,40,54),(784,42,43),(3649,42,47),(8458,43,48),(40568,43,50),(16438,43,52),(37173,44,48),(0x4ada2,44,50),(0x3ef8d,46,48),(0x63d96,47,52),(0x298cce,48,53),(0xbb5d4,49,52),(0x3484f2,51,53),(0x8718d,52,52),(5580,52,53),(0x977b9,52,54),(0x2ecb0,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(435,![26,4,2,-1,-22,12,4,3,-7,6,-40,22,4]),(627,![18,-14,5,-9,-22,15,19,14,25,0,0,-40,-35])]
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
theorem conclusion : AffineWireTree.Solves t1967 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1967

namespace W113Vega13.C08.N1969
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1969
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1969.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x170d575461b8eb68f62,0x2001100111000,[.raw 2 0x3f5f57f 25 0x136020a310530192f142d012b2824041f02121e0e020d3715]⟩,⟨2,0x93e1b8b6974f5cc88c,0x1001200111000,[.raw 2 0x1f7f57f 27 0x136020b2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815]⟩,⟨2,0x535f41408da74781a,0x1001100211000,[.raw 2 0x1f5fd7f 31 0x13602492b242a012901280dd623142005e41e141a0a160a1302fc0e0ea117]⟩,⟨2,0x754bb42cd9082c64a,0x1001011210001,[.raw 2 0x1f75dfd 12 0x1320207040135012e012d06]⟩,⟨2,0xdaced7c2fa8a7292e,0x100101211000,[.raw 2 0x37ddd7f 29 0x12f0202c5310d2b182a0926642301821d5a1a2818028416140e07cf15]⟩,⟨2,0xd67d253ea88b2e306,0x100100211100,[.raw 2 0x37dfd5f 12 0x12e0201350132012d020708]⟩,⟨2,0x56c776715071857e84,0x1000200111100,[.raw 2 0x1fff55f 8 0x130020135020704]⟩,⟨2,0x6f01b08ecdbcaf73d4,0x1000210111100,[.raw 2 0x1ff755f 29 0xa310a30192f0f2d012b1e24041f141802170210080e020d3719013502]⟩,⟨2,0x11de8cb166c13beaec,0x1101001210001,[.raw 2 0x177ddfd 8 0x132020b04012702]⟩,⟨2,0x21d887f132fc1851bc,0x110211000111,[.raw 2 0x35f5fd5 27 0xb2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815013602]⟩,⟨2,0x656430d824189fe1a6,0x1011210000111,[.raw 2 0x1d77fd5 23 0xf3614350f31012b0a24061f081804140a0e1913012f02]⟩,⟨2,0x6625273b60adacc4d8,0x100201111000,[.raw 2 0x37fd57f 23 0x12f020f3614350f31012b0a24061f081804140a0e1913]⟩,⟨2,0x262c1bba5f9062562a,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x23f7deee4d13404608,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020132020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1969.length) := [(0x623ab679552245b2,1,38),(0xe20f2ac3533ba1be7c,3,15),(0x3ad7011a5898a543e40,3,16),(0x10b9361f430f268379c,3,33),(0x23da4e51b2937d2e34,3,40),(0x3619c7aea4ffb7588,3,41),(0x1f56790778866fe7cc,3,42),(0x1d196a491e553c7406,9,41),(0x1b9562dac68987635e,9,42),(0x1ba36c47dd59c0a414,13,13),(0x2d86ca790b7ad94ea0,13,14),(0x6f44a383c38762f2e8,13,26),(0x50ab05a4a830ebbaf8,13,32),(0x7027222670b0951cc,13,43),(0xdf0e793c24a347c9d8,13,45),(0x182660c974b3c9cdcd0,14,14),(0xdd14061f586ba67798,14,26),(0x280b2448be3631e6b84,14,35),(0x11a3ce7af39bd4ef8,14,43),(0xb96eb87a0aa5d5df62,14,45),(0x4cd05eec7de27d44de,14,46),(0x110100a1920fa5f7c7e,14,47),(0x1466d665dbceb01c1e4,15,45),(0x3442c70c823b379f1c,16,24),(0x3c18006bf54c31950,16,43),(0x160418c0c01fe861b1e,16,45),(0x4964d98d5a45a1d916,16,46),(0x5b13f8b969d9baa4a,17,43),(0x4c800aadc4582a0bd8,17,51),(0x20e9fed3ecccbeb0568,17,54),(0x2069dd31411c3571fe,18,43),(0xe716a9d97582eab392,19,45),(0x1e8d97f4a819fcb468,20,43),(0x191d79e15f40e504602,20,49),(0x3c6becd4033e02c998,22,25),(0x227c812b5b57930c6c,22,29),(0xc3c20a52fe0ae5a22c,22,49),(0x248defab26243007e64,23,45),(0x4fd6bf17b68d5ce388,24,25),(0x9d765ec9d808b8019c,24,34),(0x73a5c7a4dc7a73abe,24,40),(0x357708d2ebef2712e,24,41),(0x3facafeac501215848,24,53),(0x63efa218562666c97c,24,54),(0xabf5b9ba43e393714,25,25),(0x1312f35943a9525a94,25,29),(0x2264585873fa50b04,25,38),(0x610f7f681dbd53ac0e,25,54),(0xf2fd154469c5aaa72,26,43),(0xff79df3615ae6658de,26,45),(0x1cc98a9579453a662c,26,51),(0x16a25a8e977e4bce01a,27,39),(0x2b45f47bc78cdbe72,27,43),(0x113aad6a12be62f488,27,49),(0xa9ca8613cd99fb5fc,28,43),(0x7073c252a51f01681a,28,49),(0xa28cd62ecc93341374,29,29),(0x199018e6fbaf6b0dde4,29,35),(0x4e9415ce599da5eac,29,50),(0x218d28de906ae30ab6,29,53),(0x1dea874d54e87604c,30,43),(0x52cef0517a488aba8,31,31),(0x26892a891fa1d119fa,31,43),(0x1c254f7bf5deb62d748,31,47),(0x204f993fe4094f1329c,33,45),(0x539959b9f242d97b2,33,46),(0x1fca3520068a88fba7e,33,47),(0x2678c7d887281875c4,38,47),(0x23c5b7d28825e072dfb,39,39),(0xa92261bf3522934fb,39,42),(0x2e5bd971af66f7fb9b8,39,53),(0x28c5dd88e5a33845,40,43),(0x31fe67bc67addca81,41,43),(0x1f504a15218cd1e729,41,44),(0x4baaa379e6eb5f6dc0,42,44),(0xf2a6be844a59512e23,46,48),(0x88ccd6dd908248d74,46,52),(0x152730b9a6181d23bc0,51,54)]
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
theorem conclusion : AffineWireTree.Solves t1969 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1969

namespace W113Vega13.C08.N1971
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1971
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1971.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x402a8,0x1001100111200,[.raw 2 0x1f5f57f 8 0x130020904013602]⟩,⟨2,49575,0x1001210111000,[.raw 2 0x1f7757f 10 0x1370201360135013006]⟩,⟨2,29826,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020136020904]⟩,⟨2,38925,0x1001100111002,[.raw 2 0x1f5f57f 10 0x1370134013206013602]⟩,⟨2,35245,0x111211000011,[.raw 2 0x3575ff5 10 0x1370136013506013002]⟩,⟨2,60557,0x100101211000,[.raw 2 0x37ddd7f 29 0x12f0202c5310d2b182a0926642301821d5a1a2818028416140e07cf15]⟩,⟨2,0x32533,0x1000200111100,[.raw 2 0x1fff55f 10 0x1300201370136013506]⟩,⟨2,14574,0x110011000211,[.raw 2 0x35f5ff5 8 0x136020130020904]⟩,⟨2,31589,0x111011000211,[.raw 2 0x3575ff5 8 0x136020904013002]⟩,⟨2,30831,0x110021000111,[.raw 2 0x35fdfd5 6 0x13602013702]⟩,⟨2,40772,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,22091,0x121101010001,[.raw 2 0x375ddfd 11 0x1935012b01261907012d02]⟩,⟨2,30929,0x121101011001,[.raw 2 0x375dd7d 13 0x1935012b012632031909013102]⟩,⟨2,17336,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x1f71a,0x100101121000,[.raw 2 0x37dd77f 29 0x12f02193101c82d0b2b01260a215a1d0a1a5a181414640e0a0d029317]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1971.length) := [(6203,0,0),(13237,0,1),(13851,0,2),(13112,0,3),(12510,0,4),(12582,0,5),(12997,0,6),(12875,0,7),(12400,0,8),(12561,0,9),(12524,0,10),(12895,0,11),(12760,0,12),(6104,1,1),(12220,1,2),(12810,1,3),(13811,1,4),(12971,1,5),(13020,1,6),(13156,1,7),(12891,1,8),(13062,1,9),(12553,1,10),(12418,1,11),(13185,1,12),(0x67d98,1,55),(5508,2,2),(12617,2,3),(14295,2,4),(13583,2,5),(13078,2,6),(13138,2,7),(11905,2,8),(13700,2,9),(12943,2,10),(12146,2,11),(12907,2,12),(6389,3,3),(13068,3,4),(12901,3,5),(12907,3,6),(12927,3,7),(12893,3,8),(12925,3,9),(12938,3,10),(12918,3,11),(12923,3,12),(0x186e37,3,16),(4897,3,19),(0x5650c,3,26),(15121,3,40),(42310,3,41),(6007,4,4),(12622,4,5),(12371,4,6),(12281,4,7),(12982,4,8),(12527,4,9),(12802,4,10),(12603,4,11),(12220,4,12),(6257,5,5),(12811,5,6),(12829,5,7),(13614,5,8),(12597,5,9),(12668,5,10),(13045,5,11),(13212,5,12),(6253,6,6),(12544,6,7),(13507,6,8),(12552,6,9),(13395,6,10),(13514,6,11),(12421,6,12),(6254,7,7),(13051,7,8),(12490,7,9),(13561,7,10),(14048,7,11),(12527,7,12),(6222,8,8),(13913,8,9),(12928,8,10),(12541,8,11),(13784,8,12),(6275,9,9),(12821,9,10),(12926,9,11),(13033,9,12),(0x268d8d,9,50),(0x531620,9,55),(6366,10,10),(13353,10,11),(13484,10,12),(6748,11,11),(12767,11,12),(6159,12,12),(7838,12,43),(0x167f71,12,44),(0x2615b0,12,45),(14545,13,43),(0x50473,13,50),(0x2378d,13,51),(0x441d7,14,47),(0x359a8,15,47),(23386,16,43),(0x764b7,16,45),(671,16,47),(7115,18,43),(0x3dfca,18,45),(21151,20,43),(0x1e92b,20,45),(0x647c6,20,49),(6246,22,43),(15460,23,43),(0x325df,23,49),(6046,24,40),(0x4675e,24,47),(92064,24,49),(0x21d7c,24,52),(0xac7c8,24,53),(0x6388e,24,55),(75508,27,47),(0x8c31b,27,49),(0x5a160,29,45),(0x72372,29,47),(0x46d0c,29,50),(87449,29,51),(0x65299,29,52),(0xa3846,29,53),(0x11872c,29,55),(4250,31,43),(0x1f3f9,31,45),(0x1a2bb,31,47),(48271,32,49),(37777,32,52),(11523,33,43),(0x2cbbf,33,47),(0x9e8d9,35,48),(0x803e9,35,50),(0x71a36,36,45),(0x34012f,36,47),(11516,38,47),(22418,38,51),(73992,39,52),(1781,40,43),(12546,40,54),(760,41,43),(32631,41,45),(41394,43,51),(0x7385b,44,51),(0x1c3ad9,44,53),(0xbcc4e,44,55),(0x20533,45,51),(0x124cda,45,55),(0x70ba1,46,50),(0xbb98c,46,55),(0xd2da3,52,54),(0x45095b,53,54),(0xe3596,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1083,![14,14,-10,0,-20,14,-5,30,17,-1,-19,-18,-40]),(1006,![6,-15,11,0,-2,-22,16,40,-16,-28,-3,32,-3]),(758,![9,-17,-11,0,-13,4,1,38,23,-5,17,-25,-40]),(272,![1,-11,40,0,-1,-37,6,25,10,-38,-19,23,4]),(666,![7,18,21,0,-14,-3,-32,-40,29,-10,12,3,-24])]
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
theorem conclusion : AffineWireTree.Solves t1971 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1971

namespace W113Vega13.C08.N1972
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1972
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1972.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x4e04a,0x1001100111200,[.raw 2 0x1f5f57f 8 0x130020904013602]⟩,⟨2,56992,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020136020904]⟩,⟨2,0x198dd,0x121101010001,[.raw 2 0x375ddfd 11 0x1935012b01261907012d02]⟩,⟨2,4041,0x1001110111200,[.raw 2 0x1f5757f 26 0x12a01290128032614210a1f1e1a66180a140a13029815013702]⟩,⟨2,0x28ef0,0x1000200111100,[.raw 2 0x1fff55f 8 0x130020135020704]⟩,⟨2,0x2b12d,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,37489,0x100100211100,[.raw 2 0x37dfd5f 12 0x12e0201350132012d020708]⟩,⟨2,85799,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04013202]⟩,⟨2,22098,0x100101211000,[.raw 2 0x37ddd7f 29 0x12f0202c5310d2b182a0926642301821d5a1a2818028416140e07cf15]⟩,⟨2,22436,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,2822,0x100101121000,[.raw 2 0x37dd77f 29 0x12f02193101c82d0b2b01260a215a1d0a1a5a181414640e0a0d029317]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1972.length) := [(10958,0,0),(24238,0,1),(23387,0,2),(22535,0,3),(22562,0,4),(22608,0,5),(22256,0,6),(21912,0,7),(22915,0,8),(22786,0,9),(22864,0,10),(22085,0,11),(22613,0,12),(11309,1,1),(24338,1,2),(22755,1,3),(22568,1,4),(21459,1,5),(22534,1,6),(23120,1,7),(22814,1,8),(21540,1,9),(21990,1,10),(23731,1,11),(21511,1,12),(11060,2,2),(22676,2,3),(23354,2,4),(22164,2,5),(21839,2,6),(20945,2,7),(23819,2,8),(22732,2,9),(22926,2,10),(21742,2,11),(21909,2,12),(11449,3,3),(22664,3,4),(22806,3,5),(22789,3,6),(22734,3,7),(23130,3,8),(22897,3,9),(22945,3,10),(22833,3,11),(0x1be8da,3,12),(69463,3,16),(0x1e3f3e,3,34),(0x55e8d,3,36),(0x2c7c9,3,40),(0x70cf8,3,48),(0xf089a,3,49),(0xe68c3,3,51),(11223,4,4),(22887,4,5),(23074,4,6),(23374,4,7),(22248,4,8),(22668,4,9),(22484,4,10),(22857,4,11),(22803,4,12),(11629,5,5),(22906,5,6),(23844,5,7),(22419,5,8),(22855,5,9),(23257,5,10),(23321,5,11),(23482,5,12),(11010,6,6),(22820,6,7),(23651,6,8),(22816,6,9),(23970,6,10),(22801,6,11),(22925,6,12),(10874,7,7),(22517,7,8),(23914,7,9),(23208,7,10),(21657,7,11),(24067,7,12),(0x3c6ce,7,31),(0x63875,7,49),(0xa4b57,7,53),(11282,8,8),(22864,8,9),(21710,8,10),(23292,8,11),(22593,8,12),(0x2edf87,8,47),(11282,9,9),(23118,9,10),(23573,9,11),(22885,9,12),(0x2da0c1,9,50),(10917,10,10),(23025,10,11),(23435,10,12),(10792,11,11),(22920,11,12),(64706,11,43),(0x141cb3,11,47),(0x10a1d0,11,55),(11579,12,12),(26605,12,43),(0x39d5e7,12,55),(60619,13,18),(6007,13,24),(29068,13,40),(0x4df6e,13,47),(75992,13,50),(0xa0b32,13,51),(0x1c654,13,52),(0x735a7,15,47),(0x566b1,16,45),(15757,18,43),(0x8911f,18,47),(0x2d1e4,18,55),(2854,23,35),(12014,23,38),(19181,23,43),(35970,24,35),(18505,24,38),(80627,24,40),(9727,24,43),(0x3f08d,24,46),(40477,24,47),(12415,24,48),(0x4e9de,24,49),(0x2d64a,24,50),(0x11564e,24,51),(0xb5429,24,55),(3561,25,40),(724,27,47),(2509,29,40),(0x20812,29,47),(0x2febb,29,53),(0x6cd3b,31,47),(0xd8976,35,36),(0xfcd78,35,50),(10394,36,43),(0x196894,36,45),(0x1fd90b,36,47),(0x195e2b,36,54),(19,38,40),(3679,38,50),(51933,38,51),(0x91cd4,39,53),(1166,40,43),(12344,40,45),(0x27589,40,55),(85832,43,51),(4280,43,52),(51940,43,53),(0x5c529,44,51),(0x1d408f,44,53),(0x12ccf9,45,51),(0x5c967,45,52),(0xa440a,46,51),(55951,47,47),(0x9eb5c,47,53),(0x1286df,49,53),(0xb076a,52,54),(0xb9e2f,52,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(833,![12,1,-9,-5,-17,19,19,27,11,1,-3,-38,-40]),(1454,![3,11,9,3,-5,9,34,-20,-32,17,-40,-12,15]),(698,![19,-35,35,3,-13,-12,15,40,-16,-20,-17,36,-8]),(745,![8,36,40,7,-12,-33,-5,-31,29,-11,-16,5,-36])]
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
theorem conclusion : AffineWireTree.Solves t1972 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1972

namespace W113Vega13.C08.N1978
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1978
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1978.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,34615,0x1001100110200,[.raw 2 0x1f5f5ff 14 0x136013501310601330203020106]⟩,⟨2,0x21ead,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x13702013302090203020108]⟩,⟨2,0x3d254,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1300201330209020106]⟩,⟨2,0x26a99,0x1201100111000,[.raw 2 0x1f5f57f 8 0x138020133020104]⟩,⟨2,0x42c21,0x2101101010001,[.raw 2 0x375ddfd 6 0x13602012d02]⟩,⟨2,54452,0x2101101011001,[.raw 2 0x375dd7d 8 0x136020304013102]⟩,⟨2,83996,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04013202]⟩,⟨2,5757,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1978.length) := [(6675,0,0),(13138,0,1),(13481,0,2),(12898,0,3),(12076,0,4),(13226,0,5),(12539,0,6),(12075,0,7),(12699,0,8),(12757,0,9),(12226,0,10),(13725,0,11),(12763,0,12),(6481,1,1),(13167,1,2),(12866,1,3),(12440,1,4),(13037,1,5),(12731,1,6),(12408,1,7),(12772,1,8),(12857,1,9),(12467,1,10),(13142,1,11),(12712,1,12),(0x64f00,1,29),(0x2a9a54,1,36),(0xd15b0,1,48),(21782,1,54),(6738,2,2),(12818,2,3),(12125,2,4),(13133,2,5),(12608,2,6),(12009,2,7),(12651,2,8),(12840,2,9),(12175,2,10),(13487,2,11),(12580,2,12),(6395,3,3),(12849,3,4),(12783,3,5),(12855,3,6),(12802,3,7),(12791,3,8),(12866,3,9),(12808,3,10),(12781,3,11),(12780,3,12),(0xa8f0a,3,15),(40553,3,17),(0x3e221,3,21),(0x766b7,3,22),(0x2a4cc,3,26),(0xc1634,3,35),(0x3929b,3,46),(0x8ab7e,3,50),(0x24a8b,3,51),(6863,4,4),(12470,4,5),(12999,4,6),(13751,4,7),(13045,4,8),(12775,4,9),(13552,4,10),(12111,4,11),(13135,4,12),(6473,5,5),(12731,5,6),(12394,5,7),(12701,5,8),(12810,5,9),(12511,5,10),(13176,5,11),(12669,5,12),(6478,6,6),(13164,6,7),(12888,6,8),(12854,6,9),(13091,6,10),(12538,6,11),(12916,6,12),(6911,7,7),(13091,7,8),(12896,7,9),(13620,7,10),(11899,7,11),(13045,7,12),(0xaa327,7,29),(6420,8,8),(12848,8,9),(12999,8,10),(12507,8,11),(12871,8,12),(0x806f48,8,47),(6407,9,9),(12880,9,10),(12777,9,11),(12818,9,12),(0x1a0177,9,50),(6727,10,10),(12062,10,11),(13022,10,12),(10167,10,43),(6788,11,11),(12579,11,12),(6412,12,12),(95328,12,43),(0x1b674,13,20),(6460,13,29),(0x156c05,13,36),(11785,13,43),(0x57911,13,48),(0xdceb0,13,50),(0xada15,13,56),(0x75cf0,14,36),(0x6ef68,14,54),(0x2cc7d,14,56),(3194,15,43),(0x1ee1f,15,47),(0x216f3,16,29),(7910,16,43),(0x2d549,16,47),(0x1ec85,19,47),(0x20706,19,51),(93049,20,25),(0xa93d6,20,49),(0x4dabc,20,53),(0x35fe7,22,51),(81857,23,53),(35386,24,25),(0x37c73,24,47),(0x35f7b,24,49),(7589,25,29),(13478,25,43),(62132,29,29),(0x30160,29,36),(0x28396,29,47),(86612,29,52),(8497,29,54),(73826,29,56),(0x2ae22,31,51),(61851,33,47),(9733,35,43),(0x1e41d,36,43),(0x1e14fb,36,47),(0x2b9d8b,36,51),(0x4b345b,36,53),(20918,40,53),(92148,43,45),(19626,43,47),(36512,43,55),(32036,43,56),(0xd8f07,45,45),(0xa62f0,45,48),(0x1ea8f4,45,56),(0x90686,46,47),(0x2a463,47,47),(0x1b184e,47,54),(0x1fde3,47,56),(0x59fef,48,49),(0x13993e,48,56),(0x89b34,50,50),(40365,50,51),(0x2910b0,50,53),(0x23ae1,50,54),(0x6214b,51,54),(0x62a74,53,53),(0x9b6b7,53,54),(0xc0148,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(315,![33,16,31,0,-35,16,-12,-40,-10,-2,-32,36,-10]),(11033,![1,3,2,0,-1,-2,4,3,3,-3,-3,-2,-1]),(0x320d3,![1,0,-3,0,-1,2,3,1,-4,-1,-1,1,3])]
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
theorem conclusion : AffineWireTree.Solves t1978 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1978

namespace W113Vega13.C08.N1979
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1979
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1979.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x364e7,0x2101101010001,[.raw 2 0x375ddfd 6 0x13602012d02]⟩,⟨2,0x1a93b,0x2101101011001,[.raw 2 0x375dd7d 8 0x136020304013102]⟩,⟨2,0x1bf07,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,0x63a8d,0x1000100111200,[.raw 2 0x1fdf57f 10 0x130020138020b020906]⟩,⟨2,18515,0x1101100111002,[.raw 2 0x175f57f 10 0x1360222020306013802]⟩,⟨2,16014,0x100102111000,[.raw 2 0x37df57f 25 0x12f02143805360a320530021d02180614080e020d14031e15]⟩,⟨2,85092,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04013202]⟩,⟨2,824,0x10210101110,[.raw 2 0x3df7757 6 0x12702013602]⟩,⟨2,25613,0x1011012000111,[.raw 2 0x1d77fd5 25 0x143805360a320530021d02180614080e020d14031e15012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1979.length) := [(9530,0,0),(19565,0,1),(19596,0,2),(19154,0,3),(18744,0,4),(19168,0,5),(18708,0,6),(18832,0,7),(19129,0,8),(18891,0,9),(19006,0,10),(20065,0,11),(19585,0,12),(9254,1,1),(19132,1,2),(19150,1,3),(18879,1,4),(19270,1,5),(19797,1,6),(19339,1,7),(18963,1,8),(19558,1,9),(18803,1,10),(18472,1,11),(18398,1,12),(10067,2,2),(19151,2,3),(18720,2,4),(19302,2,5),(18332,2,6),(18030,2,7),(18806,2,8),(18669,2,9),(18892,2,10),(20362,2,11),(19238,2,12),(9549,3,3),(19146,3,4),(19068,3,5),(19072,3,6),(19076,3,7),(19130,3,8),(19060,3,9),(19143,3,10),(0x38788d,3,11),(19076,3,12),(0x11a335,3,13),(0x75e1f,3,15),(0xbc757,3,24),(0x1ae60f,3,35),(7630,3,38),(0x27dc97,3,45),(0x37ee11,3,46),(0x8d97f,3,48),(9358,4,4),(19186,4,5),(20004,4,6),(19812,4,7),(19233,4,8),(19785,4,9),(19466,4,10),(18229,4,11),(18765,4,12),(9276,5,5),(18964,5,6),(19474,5,7),(19874,5,8),(18823,5,9),(19160,5,10),(19074,5,11),(18720,5,12),(9547,6,6),(19876,6,7),(19369,6,8),(18939,6,9),(18736,6,10),(18793,6,11),(19785,6,12),(9982,7,7),(18606,7,8),(19595,7,9),(18561,7,10),(18066,7,11),(19562,7,12),(8947,8,8),(19484,8,9),(19020,8,10),(19070,8,11),(19637,8,12),(9423,9,9),(19025,9,10),(18908,9,11),(19450,9,12),(0x54d88,9,50),(9963,10,10),(19103,10,11),(19264,10,12),(10115,11,11),(18385,11,12),(8940,12,12),(0x3e190,12,43),(0x1458b0,12,53),(0x3562f,13,20),(0x215c6,13,34),(0x19279b,13,36),(2300,13,40),(6280,13,43),(0x8e0c1,13,50),(0x39205,13,54),(0x106571,14,54),(0x3b15f,15,47),(0x2249c,19,47),(14478,20,43),(0x1b526,20,49),(37650,20,51),(0x5039b,20,53),(0x73197,20,56),(0x7bb21,23,47),(76135,24,29),(2906,24,43),(0x2c9d5,24,47),(0x705bb,24,48),(0x1aa28,24,50),(12441,25,29),(1377,25,43),(19885,25,50),(0x1979e,25,51),(0x4af14,25,53),(0x31e93,27,47),(0x32fbf,29,31),(95044,29,36),(0xed4e0,29,47),(0x24261,29,52),(0x8f685,29,53),(0x247c5,29,54),(0x2a692,31,47),(94876,31,51),(0x1eef0,33,47),(50538,34,43),(0xbe018,34,45),(0x3b157,34,48),(0x53348,34,49),(0x108986,34,56),(0x25f978,36,46),(0x16ec90,36,47),(0xc4643,36,51),(0x12803a,36,53),(958,40,49),(39138,40,53),(1696,43,43),(30494,43,45),(9406,43,47),(13610,43,50),(0xcd7f0,44,54),(0x62ee5,44,55),(0x127651,46,47),(0x60f20,47,52),(0x2b9841,47,54),(0x7799f,49,53),(0x79554,50,53),(0x3f880,51,52),(0x3011f,51,54),(75676,52,56),(0x2b908,53,54),(0xbb19f,53,55),(0x2835f,53,56),(0x1805c0,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(231,![23,3,24,-1,-22,2,15,4,-7,5,-40,14,-16]),(145,![5,-36,-8,0,-16,1,28,19,9,17,17,-40,-33]),(1248,![2,4,15,-1,-3,-27,-14,8,40,-16,8,9,-18]),(1670,![24,-21,19,0,-29,0,30,3,-4,19,-16,-9,-40]),(574,![14,-5,34,1,-16,-7,-28,-34,7,-17,11,40,-7])]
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
theorem conclusion : AffineWireTree.Solves t1979 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1979

namespace W113Vega13.C08.N1980
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1980
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1980.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,74168,0x1000100111200,[.raw 2 0x1fdf57f 27 0x130020a370a350a330531052e021e041d021b021a0219080e1e17]⟩,⟨2,0x3a5e9,0x1000100121100,[.raw 2 0x1fdf75f 39 0x1300203db3702ac3501e13301e13101e12e0b2b01296e1e01aa1d0a1b5a19501802c00d07e81b]⟩,⟨2,0x1b483,0x2000100111100,[.raw 2 0x3fdf55f 10 0x1300201370136013106]⟩,⟨2,15447,0x1000100110102,[.raw 2 0x1fdf5df 11 0x1930012b012a1907013702]⟩,⟨2,77000,0x100101211000,[.raw 2 0x37ddd7f 26 0x12f0219354b31032b052a01290226141d141a3c160a0e01e115]⟩,⟨2,0x2590c,0x1101201010001,[.raw 2 0x177ddfd 6 0x13602012702]⟩,⟨2,0x19e4a,0x2101101010001,[.raw 2 0x375ddfd 6 0x13602012d02]⟩,⟨2,12368,0x1102101010001,[.raw 2 0x17dddfd 10 0x1360201370135013106]⟩,⟨2,15081,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020136022304]⟩,⟨2,30835,0x110110201110,[.raw 2 0x35d7f57 29 0x2d371431462e01292d27041e021d0a1b021a02161410020f7d19013202]⟩,⟨2,22319,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,22516,0x1011010200111,[.raw 2 0x1d77fd5 26 0x19354b31032b052a01290226141d141a3c160a0e01e115012f02]⟩,⟨2,17017,0x2010010100110,[.raw 2 0x3df77d7 10 0x1310201370136013006]⟩,⟨2,20332,0x1010010200110,[.raw 2 0x1df7fd7 23 0x1310203a92c0b2b062a3c1f0a1c0a1a32163c1203c211]⟩,⟨2,9180,0x1011010020111,[.raw 2 0x1d77fd5 25 0x53505310a2d012b0221041d06180414080e040d1915012f02]⟩,⟨2,72982,0x110110001112,[.raw 2 0x35d7f57 6 0x13402013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1980.length) := [(2006,0,0),(4710,0,1),(4789,0,2),(3981,0,3),(3723,0,4),(3866,0,5),(4096,0,6),(3754,0,7),(3621,0,8),(3497,0,9),(3882,0,10),(4223,0,11),(4291,0,12),(2625,1,1),(3866,1,2),(3972,1,3),(4659,1,4),(3480,1,5),(3223,1,6),(4303,1,7),(4980,1,8),(2332,1,9),(4261,1,10),(4179,1,11),(3294,1,12),(66345,1,20),(0xd19bd,1,34),(34111,1,40),(0x650e9,1,50),(2359,2,2),(3927,2,3),(4191,2,4),(3294,2,5),(3724,2,6),(3779,2,7),(4870,2,8),(3438,2,9),(4451,2,10),(4180,2,11),(3098,2,12),(2075,3,3),(3940,3,4),(4161,3,5),(4162,3,6),(4186,3,7),(4152,3,8),(4190,3,9),(4199,3,10),(4180,3,11),(4189,3,12),(0x121aed,3,24),(0xa2664,3,46),(0xf887c,3,51),(0x11898f,3,52),(2027,4,4),(4192,4,5),(3987,4,6),(4058,4,7),(3601,4,8),(4129,4,9),(3821,4,10),(3874,4,11),(4325,4,12),(2469,5,5),(4705,5,6),(4113,5,7),(3149,5,8),(5247,5,9),(3536,5,10),(3907,5,11),(5066,5,12),(2444,6,6),(3813,6,7),(3060,6,8),(5038,6,9),(3600,6,10),(4143,6,11),(5058,6,12),(0x2094f,6,34),(2236,7,7),(4570,7,8),(3976,7,9),(4264,7,10),(3981,7,11),(3823,7,12),(3267,8,8),(2856,8,9),(5219,8,10),(4176,8,11),(2171,8,12),(0xb25c1,8,47),(3515,9,9),(3355,9,10),(3368,9,11),(4817,9,12),(2381,10,10),(4307,10,11),(3265,10,12),(0x127b74,10,55),(2281,11,11),(4258,11,12),(3001,12,12),(0x33e08,12,43),(32538,13,20),(0x29359,13,34),(0xc834d,13,36),(0x3e285,13,50),(0x46d2c,13,55),(0x371d0,14,20),(0x4d32e,14,34),(0x130955,14,36),(0x6a771,14,54),(0x5c8ed,15,55),(0xdb1f8,16,48),(0x1ca94,19,47),(20600,20,43),(0x519db,20,49),(0xb1293,20,53),(0x30ca8,23,47),(40275,24,29),(0x1f6fb,24,47),(0x47e44,24,48),(0x75fb1,24,50),(0x18c7d,25,55),(0x72388,27,47),(13939,27,48),(0x50a1e,29,36),(0x4fa6e,29,47),(0x44dda,29,48),(15783,29,52),(0x206b8,29,53),(0x18f8c,29,54),(0x1f383,33,34),(0x1b71c,33,48),(0x3f3f7,33,55),(69714,34,43),(0xf2772,34,51),(27645,36,43),(0x3046a4,36,47),(0x1df5d4,36,49),(0x35efbe,36,51),(0x5f3fb5,36,53),(16839,38,48),(206,40,43),(14595,40,47),(20548,41,47),(9121,41,55),(42868,43,50),(33034,43,54),(3289,43,55),(0x1d6b4,44,47),(0x358d7,45,49),(0xd37f4,46,47),(0xa491a,46,48),(0x1f870,48,54),(0x47c1c,49,49),(0x87677,50,53),(0x953a2,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1699,![3,-36,-12,0,4,18,23,-9,-40,39,-15,-4,31]),(669,![11,-6,40,0,-26,-4,25,-29,-4,0,-10,16,1]),(1049,![15,5,-16,0,19,6,2,-15,-40,-13,-8,15,33]),(9641,![1,-4,0,0,1,1,0,1,-2,4,-2,-1,-2]),(201,![11,-36,1,0,7,14,-2,6,-25,40,-24,-15,-17]),(63821,![3,-3,4,0,-3,-1,3,-3,-1,2,-4,3,1]),(254,![4,22,-29,0,8,25,13,5,-34,-3,-28,-1,40]),(308,![15,6,6,0,-2,-13,-2,-4,-2,-40,8,17,9])]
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
theorem conclusion : AffineWireTree.Solves t1980 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1980

namespace W113Vega13.C08.N1982
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1982
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1982.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x79cac2187b825222e920,0x1001102111000,[.raw 2 0x1f5f57f 12 0x137020c0203060133020104]⟩,⟨2,0x375c02ad6ea4f5473c80,0x1001102110000,[.raw 2 0x1f5f5ff 29 0x137020c04373605333c2f022b0221181f021a02162c0e020d6e037817]⟩,⟨2,0xba2dbf56b45395a6f180,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1300209040133020104]⟩,⟨2,0x18d532ffe1a2f7ac5520,0x1100111200,[.raw 2 0x3f5f57f 25 0x13502053219310530192f012b0c1f0210160e020d280c3715]⟩,⟨2,0xaeb936c00be617b6b800,0x1110012000111,[.raw 2 0x15f7fd5 27 0x53219310530192f012b0c1f0210160e020d280c37150137020304]⟩,⟨2,0xc3a1914948f646fbf20,0x1110010201111,[.raw 2 0x15f7f55 29 0x533282f022b14230221021f021a141604121a10120e020d4119013702]⟩,⟨2,0xe7064dbf4ce9877c9a80,0x1101101210001,[.raw 2 0x175ddfd 19 0x32b022a01261925141314120a117d0f013602]⟩,⟨2,0xc6a4b32b7b7d7c69b6c0,0x1000100111200,[.raw 2 0x1fdf57f 26 0x130027d367d2c052b0220021e021c361b041a680e020d028915]⟩,⟨2,0x19a535b59192e257ff20,0x1000100121100,[.raw 2 0x1fdf75f 30 0x1300204f13604f12c1a2b0126141e0a1d0a1c02841b141a04920d0aad15]⟩,⟨2,0x8b056409dfe9c7d40,0x110012000111,[.raw 2 0x35f7fd5 12 0x1330201040137020c020306]⟩,⟨2,0x11ef9bc28c9d6890afc80,0x110110201110,[.raw 2 0x35d7f57 36 0x4d83602c53402c52e02932c0d290226281e141d141c01821b281a0298100ac619013202]⟩,⟨2,0x77f0494de820f7ab20c0,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xf812f2230bdc2b33480,0x1110210001111,[.raw 2 0x15f7f55 8 0x134020c04013702]⟩,⟨2,0x1116e28f3fc5adbe7ca0,0x110210001111,[.raw 2 0x35f7f55 8 0x134020137020c04]⟩,⟨2,0x1d8d306fb11f8c9bd280,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x87ad758341301b5572a0,0x111011020011,[.raw 2 0x3575ff5 30 0x4f13604f12c1a2b0126141e0a1d0a1c02841b141a04920d0aad15013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1982.length) := [(0x2ce491aba302175bebf80,1,13),(0x246622e73aa893870c20,1,40),(0x17d6e447c0e766bad3480,3,3),(0x4ca6efc1f6cb7f79c200,3,13),(0x72906a88c596c172fb640,3,15),(0x75817f62f6dde3a7d8c0,3,16),(0x4d5876be91c678353940,3,24),(0x4b09de4af711d841fdc0,3,40),(0x53c2ac4fbfd12b96d60,3,43),(0x678151f7df062bd66f120,3,48),(0x52115749be719adf41100,11,14),(0x15de402747985396373640,11,48),(0x46608f6aa5bbdaed71780,12,14),(0xf211c07c68caa8279760,12,43),(0x79a2ec40beb628a8834c0,12,46),(0x364bcb5c7e3371546740,13,13),(0x1924248004486046b9580,13,20),(0x4262ef9d9c63e791d880,13,22),(0x73cd3535df1d4d13e6ba,13,29),(0x1ad80a182e5b64125c20,13,43),(0x583c54c7eaa6c2ec2200,13,52),(0x9046416321b766cf3a40,14,14),(0x7aac3fbb4f20fb0a43c0,14,36),(0xe87745780e14766d9a0,14,37),(0x5b607d2992a68e8ce40,14,40),(0x2ef9dff6a2f628ed70e0,14,52),(0x51c3ce91c003c443b4a0,16,46),(0xfba935d8df904eeb84e0,16,48),(0xc3e52bc78a78112b1320,16,53),(0x3d1b931c41439fba150e0,16,54),(0x227fdbafd7666c53a980,18,18),(0x1df3b54fd79b0feef280,18,43),(0xa1acbca569ab8d4c2f40,18,46),(0x2b28289e3ed1a74afb1a0,18,47),(0xf64cb62b95e2f487ea0,20,43),(0x14c72dbee241192ec2960,20,47),(0xfe9c9111950cfea92fc0,20,54),(0x9751b8594614c79d40,22,24),(0x6ae67640a11bd77bc86,24,29),(0x1c93472edd01b7d1ba80,24,43),(0x19b18d5cdf334682ff100,24,45),(0x44d05ebbb10809a756600,24,48),(0x32cbcb86d62b9dbdc0b40,24,50),(0xd9fe9a1c6e0698e562c0,24,51),(0x50228a5d8aa7cffd37e60,24,54),(0x5c2b36c5261f34f8280,25,43),(0x4fb930114d3723d159ba,26,29),(0x1453a32daf1922a7e4e2e,29,30),(0xd860dcd197a71a77ce28,29,31),(0x14fd0afec5e56e747aab,29,40),(0x13b199b7313cc7153599,29,43),(0x5eb32141b3f1ca9222084,29,46),(0x261fb034a5afea94e038b,29,47),(0x62d284aa4478f03f979e,29,51),(0x7ecbce54b56c45684dfc,29,52),(0x1e3befd901a459317d16f,29,54),(0x8dd2f9f034f3982817a0,31,47),(0x3b0e8ccf975105e7bf240,36,46),(0xb5097652a847e2a4e3180,36,51),(0x17b06626a29c6f6591b50,37,46),(0x9b2cae6bd8830b5a430,40,47),(0xf554aa4b410a51241d0,40,55),(0x3675ced403cc58232e0,42,55),(0x6018af739aac6c3a96b20,47,48),(0x340e2a0f8f9c866159a80,47,51),(0x2307757166d9543c0c350,47,52),(0xe0535967741dcd2065d0,50,52),(0x73d5233270ede4df9ab20,51,52),(0x1e3a9893e7183636c1bb0,51,55),(0x4130e8fff789edac45710,52,54),(0x25c0e356b90d6f6c7fb30,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x12d411086564783bc80,![10,12,5,0,2,4,-16,-11,3,-27,-8,40,12]),(0x73dcb26a5628a2670dc0,![1,0,-4,0,1,0,-1,4,-1,-1,3,-3,-1]),(0x1327ae19a86af5cea5a80,![3,-4,-2,0,1,1,3,-1,-3,4,-3,-2,1]),(0xc9ef9203170bd99c4500,![3,-1,0,0,0,-1,1,1,-2,-4,-1,3,0])]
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
theorem conclusion : AffineWireTree.Solves t1982 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1982

namespace W113Vega13.C08.N1984
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1984
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1984.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,92457,0x1001100111200,[.raw 2 0x1f5f57f 25 0x135020c041438143614331431142f012b081f021e120e4113]⟩,⟨2,0x2d1a8,0x1000100111200,[.raw 2 0x1fdf57f 26 0x130027d367d2c052b0220021e021c361b041a680e020d028915]⟩,⟨2,40494,0x110011000211,[.raw 2 0x35f5ff5 25 0x1438143614331431142f012b081f021e120e41130135020c04]⟩,⟨2,0x2b382,0x101101010021,[.raw 2 0x375ddfd 6 0x13802012d02]⟩,⟨2,43031,0x1101101210001,[.raw 2 0x175ddfd 19 0x32b022a012919250a13141214117d0f013602]⟩,⟨2,0x1c1d9,0x1000100121100,[.raw 2 0x1fdf75f 30 0x1300204f13604f12c1a2b0126141e0a1d0a1c02841b141a04920d0aad15]⟩,⟨2,26430,0x101101211001,[.raw 2 0x375dd7d 23 0x3a92c0b2b062a3c1f0a1c0a1a32163c1203c211013102]⟩,⟨2,7075,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,51863,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020132020b04]⟩,⟨2,32463,0x110110001112,[.raw 2 0x35d7f57 6 0x13402013202]⟩,⟨2,94642,0x110110201110,[.raw 2 0x35d7f57 36 0x4d83602c53402c52e02932c0d290226281e141d141c01821b281a0298100ac619013202]⟩,⟨2,55047,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,18047,0x1010010101120,[.raw 2 0x1df775f 6 0x12d02013802]⟩,⟨2,12355,0x1010010200110,[.raw 2 0x1df7fd7 23 0x1310203a92c0b2b062a3c1f0a1c0a1a32163c1203c211]⟩,⟨2,32,0x1010010100120,[.raw 2 0x1df77df 8 0x131020138020304]⟩,⟨2,49132,0x1011010200111,[.raw 2 0x1d77fd5 24 0x19354b31032b062a0226141d141a3c160a0d01e113012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1984.length) := [(4054,0,0),(9144,0,1),(9395,0,2),(9911,0,3),(8772,0,4),(10405,0,5),(10651,0,6),(10290,0,7),(10304,0,8),(10588,0,9),(10824,0,10),(10178,0,11),(10478,0,12),(4584,1,1),(10862,1,2),(9816,1,3),(9154,1,4),(8932,1,5),(9761,1,6),(9321,1,7),(10866,1,8),(10218,1,9),(10692,1,10),(9680,1,11),(9281,1,12),(5105,2,2),(9813,2,3),(8646,2,4),(10352,2,5),(10248,2,6),(9485,2,7),(9093,2,8),(9517,2,9),(9212,2,10),(10419,2,11),(10247,2,12),(4842,3,3),(9929,3,4),(9667,3,5),(9630,3,6),(9614,3,7),(9654,3,8),(9643,3,9),(9599,3,10),(9596,3,11),(9634,3,12),(0x33f1c,3,14),(0x595bb,3,15),(0x47862,3,18),(0x38a24,3,26),(75701,3,38),(60913,3,40),(19178,3,41),(12870,3,43),(0x13f7ce,3,51),(0x90a09,3,53),(4846,4,4),(10220,4,5),(10067,4,6),(10717,4,7),(10166,4,8),(10296,4,9),(10430,4,10),(9800,4,11),(10263,4,12),(4472,5,5),(9418,5,6),(9127,5,7),(10261,5,8),(9783,5,9),(10010,5,10),(9353,5,11),(9007,5,12),(4704,6,6),(9117,6,7),(9435,6,8),(9375,6,9),(9287,6,10),(9571,6,11),(9351,6,12),(5006,7,7),(10020,7,8),(9702,7,9),(9815,7,10),(9118,7,11),(9188,7,12),(4307,8,8),(9040,8,9),(8648,8,10),(9750,8,11),(10104,8,12),(4596,9,9),(8914,9,10),(9586,9,11),(9604,9,12),(4288,10,10),(9680,10,11),(9841,10,12),(4826,11,11),(9416,11,12),(0x12bbad,11,48),(4543,12,12),(52550,12,43),(0x112e36,12,54),(0x20054,13,18),(0x1adda,13,20),(0x20799,13,50),(76536,13,56),(0x5b260,14,18),(0x11b238,14,36),(8370,14,40),(47262,14,55),(0x4a089,16,51),(17049,18,43),(0xc9d3f,18,47),(0x1bb52,18,54),(7839,20,29),(1643,20,43),(31481,20,47),(89423,20,51),(0x47f87,20,53),(0x861f6,20,54),(0x4214d,24,29),(0x6733f,24,47),(0xd7c18,24,48),(0x6a544,24,50),(0x1f321,29,29),(30618,29,31),(0xde30e,29,36),(0x980c9,29,47),(87806,29,51),(0x2ac67,29,52),(0x24f86,29,53),(38150,29,54),(57972,31,51),(45700,31,55),(0x844a7,34,48),(0x46c895,36,47),(0x28b5c6,36,51),(0x2a2997,36,53),(0x1102ba,36,54),(0x6098d,37,47),(2203,40,43),(9431,40,48),(24994,40,54),(3764,40,56),(7829,42,51),(15294,43,50),(26351,43,56),(0x7fd50,45,56),(0x33b2e,46,47),(0xaec78,47,48),(0x83d55,47,52),(0x57266,47,53),(0xcfdca,48,55),(0x438f6,48,56),(87517,50,56),(55209,51,55),(0x7b4df,51,56),(0xdbdde,54,55),(38310,54,56),(0x3896d,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1053,![11,6,36,0,-27,4,17,-40,-10,-6,-6,20,2]),(275,![23,36,-24,0,9,23,-5,8,-40,-23,-40,7,15]),(1761,![9,-40,2,0,-9,22,22,10,-30,33,-21,-24,-13]),(463,![40,-15,6,0,24,-20,-18,-16,4,-9,-8,-10,-19])]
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
theorem conclusion : AffineWireTree.Solves t1984 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1984

namespace W113Vega13.C08.N1985
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1985
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1985.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x377d7812494a,0x1001100111200,[.raw 2 0x1f5f57f 10 0x135020c040133020104]⟩,⟨2,0x7362d464f474,0x1000100111200,[.raw 2 0x1fdf57f 26 0x130027d367d2c052b0220021e021c361b041a680e020d028915]⟩,⟨2,0x278fe6046bf2,0x110110201110,[.raw 2 0x35d7f57 36 0x4d83602c53402c52e02932c0d290226281e141d141c01821b281a0298100ac619013202]⟩,⟨2,0x28ff2cec7972,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020132020b04]⟩,⟨2,0xa663d38437c,0x100101211000,[.raw 2 0x37ddd7f 24 0x12f0219354b31032b062a0226141d141a3c160a0d01e113]⟩,⟨2,0x77e122410fca,0x121101010001,[.raw 2 0x375ddfd 15 0x5380533061d021802120a0b012d02]⟩,⟨2,0x1d6acb3948b2,0x110011000211,[.raw 2 0x35f5ff5 10 0x1330201040135020c04]⟩,⟨2,0x211652df774c,0x110110001112,[.raw 2 0x35d7f57 6 0x13402013202]⟩,⟨2,0xbbfe38cd13e,0x1101101210001,[.raw 2 0x175ddfd 19 0x32b022a012919250a13141214117d0f013602]⟩,⟨2,0x10b9c92cab1c,0x1020010101100,[.raw 2 0x1ff775f 23 0x1380201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x988c79cd2be,0x1020010101110,[.raw 2 0x1ff7757 15 0x12d0205380533061d021802120a0b]⟩,⟨2,0x432ea6cd59c,0x1021010101100,[.raw 2 0x1f7775f 36 0x13802090401963701963202ac3102ac2f062b012904d82446213c1f02ac1d3c0d079d17]⟩,⟨2,0x114fec732772,0x1011010200111,[.raw 2 0x1d77fd5 24 0x19354b31032b062a0226141d141a3c160a0d01e113012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1985.length) := [(0x19bed200bf680,1,55),(0x4389fb2021668,3,14),(0x1b7c798a1426c,3,24),(0x5b53fface12c,3,29),(0x1e87c524062e,3,38),(0x3963bba4e2f2,3,40),(0x27b8ba2b3be,3,41),(0xb8d0f3aae06,3,42),(0x2071b794b4d6,3,43),(0x1695754b0a782,3,44),(0x337ee46e5fc8,12,13),(0x459252ef133c,12,24),(0x9d55d9bd1ec,13,18),(0xe299a6763fcc,13,36),(0x3190cd1b550,13,43),(0xecf20dcc7ee,13,47),(0x15d85d7d49c,13,48),(0x8742490e6d44,14,18),(0x1fc2322f6686c,14,36),(0xd6f1491086c,14,42),(0x89506e5536d6,14,47),(0x3978136c074,14,48),(0x10a74960a9a0e,16,47),(0xefec48403baa,16,48),(0x11a696c5b680,18,43),(0x17ffacf167e20,18,47),(0x3381c3756ba6,18,51),(0xd96412cd43bc,18,54),(0x16322be6bb8,20,29),(0x64a1fe5410d2,20,51),(0xebb3666e51b2,20,54),(0x66f278aec64,23,24),(0x20b28e540e0,23,43),(0x4d74e2e963d6,23,47),(0x7523d5a2358c,23,56),(0x4592dbcfd420,24,24),(0x133e07d450424,24,29),(0x1f363d387fa,24,40),(0x3e154548dde,24,43),(0x92267df066fe,24,47),(0x1b5fce761ba2a,24,48),(0x9559bb820582,24,50),(0x2bd03cd243c,24,56),(0x17b378b20208,25,25),(0x17b28498154,25,43),(0x3b40adbd0514,25,56),(0xd347299d0f0,27,56),(0xd02b01384198,29,29),(0x49bcbe399ff8,29,31),(0x1e0d9841d53b8,29,36),(0x178203197cc9e,29,47),(0xfea0e964199e,29,48),(0x59cfa67ca1e4,29,52),(0xbb4dfa358b68,29,55),(0x6d64eb5a9c1e,29,56),(0x2a0108147084,31,31),(0x56d6bff981e2,31,46),(0xa27f89a38b34,31,47),(0x57f407dce6ca,31,54),(0x45c9136eed18,31,55),(0x3b29899329fa,31,56),(0x2def0059daf5e,36,47),(0x38212265345d6,36,48),(0x30b6788624aa0,36,51),(0x8d4532e38b874,36,54),(0xdfc8c565fa4,36,56),(0x90b7e3bcf92c,37,48),(0x4d77acf6d5ee,37,54),(0x21605abf4ba,40,47),(0x53b8534a0dd,42,47),(0x44da7de4ff051,47,48),(0x31959a60449e1,48,55),(0x156814293bbfe,49,55),(0xbdd6117eb643,52,54),(0x15eae73c2f46c,52,56),(0x1e74c06bb36f,54,55),(0x15a6508deb89f,55,55)]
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
theorem conclusion : AffineWireTree.Solves t1985 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1985

namespace W113Vega13.C08.N1988
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1988
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1988.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1854f2467b714d2e628,0x120101010001,[.raw 2 0x37dddfd 13 0x1937012b01281907012d020904]⟩,⟨2,0x1664084f2874d4f56de,0x121101010001,[.raw 2 0x375ddfd 13 0x1937012b012832091909012d02]⟩,⟨2,0x53ea611ee1fb2c79a0,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xbd6c81f429ddd42dec,0x2000100111100,[.raw 2 0x3fdf55f 8 0x130020135020904]⟩,⟨2,0x555e466e0478a2f8ca,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1300201330209020106]⟩,⟨2,0x15182cbefa27b55afc4,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1300209040133020104]⟩,⟨2,0x518867ab45f42ca00c,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x8e2c3d8dd47529e0bc,0x110011000211,[.raw 2 0x35f5ff5 10 0x1330201040130020904]⟩,⟨2,0x68b59d5ee0d0598cc6,0x110101001210,[.raw 2 0x35ddf77 23 0x1370203040d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,0xdd9d63aa792ae4f174,0x110102000110,[.raw 2 0x35dffd7 25 0x137024b334b3203280226141a3c190a18141703c203029313]⟩,⟨2,0x656c258bcbb338142a,0x110110201110,[.raw 2 0x35d7f57 10 0x1340131012c06013202]⟩,⟨2,0x5d6c45359de42c0d00,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x306f4a182619736d1a,0x110112000110,[.raw 2 0x35d7fd7 10 0x1370207040132020304]⟩,⟨2,0x5ca8ce63bc67ffd4c,0x110112001110,[.raw 2 0x35d7f57 10 0x1370207020306013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1988.length) := [(0x126130461ddd12a962c,3,16),(0x9e54bb7d0497f4799fc,3,18),(0x875fba92a6f29abd34,3,40),(0x7827872dcacf71813c,3,42),(0xd38fa8b5b209d6eef8,3,52),(0x3248efbc92da063ae2c,13,18),(0x75c5c7fda28ec0f364,13,19),(0xd4d49d1fb1542f544c,13,29),(0x3e6207ec1c4b19890ac,13,36),(0x1a38bd0f2e1717f29e2,13,52),(0x8170abaf1e7cffb148,13,53),(0xc2ea9d70ecb6147742,14,46),(0x58c074bd763c4fe5978,16,55),(0xca7913b1a7d255da88,17,55),(0x7306a13da6f2a5a2098,18,35),(0xbc1a6c02e8536c5d0,18,43),(0x28bf7243f505379aa04,18,46),(0x1c48d1dd9522597ed04,18,51),(0x31ce20b9222a91f30,19,43),(0x16b8f71d9241adcda4a,19,46),(0x23f24dacd95e97130b2,19,55),(0x9a1042eb79ff2d2e70,20,35),(0xdfe09216f089fb0fd4,20,44),(0x26d43dd07fe9db6e16,20,45),(0x15af554fb68316b577a,20,49),(0x586f515c58280ce932,20,51),(0x9246739ac93555d3b4,23,47),(0xa16a2ca97c1a406f6e,23,49),(0x1eb33f382c5c549169c,24,24),(0x36402180b14d53f0428,24,29),(0x1e7272a8525a42874a,24,40),(0x1dd80c4dee9a71f40c,24,43),(0x23d748ea9bcb737ba26,24,46),(0x25b8db68715e1032cec,24,47),(0x1ee4904109c5408c170,24,48),(0x2d0c6cf7ac8b3f408c,25,34),(0x2b42d0e154ed100c,25,40),(0x88260da8c19fb3fcb6,25,49),(0x88b477122bbad988b4,25,53),(0x3aca54244317ca17a0,26,29),(0x29abe442c7fb36bea8c,26,34),(0x33bbf47cdf8cd6321ec,26,53),(0x1bb6f753acb9d306cc,29,38),(0x1d4ddd4d9c54367b22,29,39),(0x6ac4fb5b7ae92ba7ba,29,43),(0x4c17ffdff2c62e97d4e,29,44),(0x145c3cea3d8c6ee4384,29,45),(0x1840a373ae56f4efd6c,29,51),(0x440fd2daf6d63600cee,29,55),(0x3371bd6fa2e8e2c158,30,53),(0x42a22c7ee57b073b81a,31,47),(0x3cc8638a7a2b324f220,31,55),(0x55bfa38a8f2a3e9304,35,42),(0x2693579154a88121ea,36,38),(0x5393ae2c82e5a8c0fe4,36,45),(0xaa98ccec531a1562eec,36,47),(0x4b06aa6ca620b54706a,36,51),(0xe8db9e45003192237,38,47),(0x48ade4944d820bdacb,38,53),(0x8e57bcc04ec4f03e0,38,55),(0x3bf143e70da7e1f935,39,40),(0x1fb7e5fb14e48bd32b,40,47),(0x1f57aab8eec3bdaeca,40,55),(0x438fbab3882e45f5f4,41,47),(0x24962514124f6b97b6,42,51),(0xa8e8f8bd927da8194,42,55),(0x268910f72719ba59c6,43,44),(0x34c06da0d08f2da2f9,43,47),(0x6b5fac725224282516,43,52),(0x9133f7b1d5bf7ce968,43,53),(0x11b56d7b8c6b229ba6e4,45,52),(0x62c32960f331325a56c,45,53),(0x1244d35fb9ad4ead24d,46,46),(0x81f567bc8408b72eb5f,46,48),(0x407ca278d6f19613a6f,46,52),(0x5558d732f2602f6cd83,47,48),(0x71133ca0b14cd5e8285,51,52),(0xa8fcfff033be06aee,51,54)]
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
theorem conclusion : AffineWireTree.Solves t1988 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1988

namespace W113Vega13.C08.N1991
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1991
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1991.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x29520,0x110010001112,[.raw 2 0x35f7f57 11 0x139021938012b012a1907]⟩,⟨2,61092,0x110010002111,[.raw 2 0x35f7fd5 6 0x13902013802]⟩,⟨2,53097,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1300209040133020104]⟩,⟨2,0x24dd4,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1300201330209020106]⟩,⟨2,70623,0x1000100121100,[.raw 2 0x1fdf75f 21 0x1300205390533052d052c041d02190218020d0a11]⟩,⟨2,0x1bfaa,0x2000100111100,[.raw 2 0x3fdf55f 8 0x130020135020904]⟩,⟨2,13854,0x111011020011,[.raw 2 0x3575ff5 21 0x5390533052d052c041d02190218020d0a11013002]⟩,⟨2,0x21417,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,39746,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x21ea8,0x101101211001,[.raw 2 0x375dd7d 23 0x3a92c0b2b062a3c1f0a1c0a1a32163c1203c211013102]⟩,⟨2,38572,0x110110201110,[.raw 2 0x35d7f57 25 0x1e390531192e0a2c01290a27081e021b081404104115013202]⟩,⟨2,13037,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1991.length) := [(20619,0,0),(42459,0,1),(41569,0,2),(42261,0,3),(42731,0,4),(41688,0,5),(41365,0,6),(42384,0,7),(42190,0,8),(41584,0,9),(42550,0,10),(41578,0,11),(42250,0,12),(20847,1,1),(42043,1,2),(42099,1,3),(41453,1,4),(42185,1,5),(42290,1,6),(41799,1,7),(41530,1,8),(42330,1,9),(42017,1,10),(42123,1,11),(41791,1,12),(0x6d5e9,1,16),(0x5b2b9,1,24),(0x305f5,1,37),(11544,1,38),(4996,1,40),(0xaf779,1,46),(0xb8b52,1,49),(0x13b810,1,53),(20487,2,2),(42574,2,3),(42914,2,4),(41761,2,5),(41590,2,6),(42366,2,7),(41577,2,8),(41864,2,9),(43076,2,10),(41410,2,11),(42027,2,12),(20692,3,3),(41664,3,4),(41931,3,5),(42106,3,6),(41906,3,7),(42357,3,8),(41816,3,9),(41290,3,10),(42184,3,11),(41877,3,12),(0x18498e,3,24),(70359,3,40),(0x41a160,3,49),(0x2b22ab,3,53),(0x3af019,3,57),(20341,4,4),(42479,4,5),(42618,4,6),(41489,4,7),(41997,4,8),(42581,4,9),(40971,4,10),(42491,4,11),(41789,4,12),(20894,5,5),(41735,5,6),(42147,5,7),(42147,5,8),(41708,5,9),(42152,5,10),(41833,5,11),(42086,5,12),(20796,6,6),(42273,6,7),(42179,6,8),(41629,6,9),(42419,6,10),(41757,6,11),(42217,6,12),(0x23983f,6,53),(20739,7,7),(41753,7,8),(42246,7,9),(41588,7,10),(42415,7,11),(42009,7,12),(20730,8,8),(42351,8,9),(42354,8,10),(42083,8,11),(41933,8,12),(20752,9,9),(41989,9,10),(41725,9,11),(42048,9,12),(0x413f3,9,50),(20405,10,10),(42547,10,11),(41792,10,12),(20771,11,11),(41925,11,12),(20855,12,12),(0x249aa,12,47),(0x50d25,12,57),(0x1edea,13,20),(0x1f340,14,53),(75996,14,54),(0x362c9,15,47),(36526,16,29),(81882,16,57),(0x1d50c,17,47),(0x1d9d4,18,29),(0x1a614,18,47),(3931,19,29),(69961,20,25),(2670,20,43),(0x30366,20,47),(0x1578e4,20,49),(0x95e19,20,51),(0x90f7f,20,57),(47442,23,29),(53464,23,47),(0x7a74f,24,39),(31714,24,43),(0x79c1b,24,45),(0x28eb9,24,48),(0x3bdd4,24,54),(0x10c1c8,24,56),(0x512e6,25,34),(0x22065,25,53),(64958,29,33),(0xfe457,29,39),(33777,29,43),(0x232ec,29,45),(50127,29,47),(0x31179,29,48),(78924,29,52),(0x46062,29,53),(0x8442b,29,56),(0x6c593,31,47),(0x4e2b6,33,57),(59777,34,43),(0x61f9a,34,51),(0x1925dc,35,53),(0x1b50a7,36,49),(0x9c76a,36,51),(12958,38,56),(99,40,43),(23550,40,47),(3200,40,57),(2275,42,47),(55404,43,49),(0x1fcdf,43,53),(43744,43,55),(0x55779,44,50),(6251,45,53),(0x1b680f,47,48),(0x6f730,47,54),(0x7dfa1,48,49),(0x115912,48,57),(0x3ab77,50,53),(0x4fa36,51,53),(0xf32f6,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(965,![16,-12,-11,-10,-11,7,15,38,15,-6,-2,-38,-40]),(181,![26,-11,32,-16,-40,12,21,-18,1,13,-35,21,-7]),(275,![16,-33,-26,32,-10,16,16,-11,-40,32,28,1,-5])]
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
theorem conclusion : AffineWireTree.Solves t1991 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1991

namespace W113Vega13.C08.N1995
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1995
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1995.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x6e97e4e3e302c1822bcc,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1300209040133020104]⟩,⟨2,0x3b6233f7f542bc3b459e,0x2101101010001,[.raw 2 0x375ddfd 6 0x13b02012d02]⟩,⟨2,0x5278cba8cbb54c71b1c,0x1101201010001,[.raw 2 0x177ddfd 6 0x13b02012702]⟩,⟨2,0x3099702fcc05818ccfd2,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1300201330209020106]⟩,⟨2,0x5deb6bb2210e3dc54436,0x1000100121100,[.raw 2 0x1fdf75f 10 0x13002013c0209020706]⟩,⟨2,0x166dd1d1ffb9f86755be,0x1001102111000,[.raw 2 0x1f5f57f 8 0x138020133020104]⟩,⟨2,0x24545ab0d3f028827344,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13902013a0133012d06]⟩,⟨2,0x22b1c2f10096c81bdf86,0x2000100111100,[.raw 2 0x3fdf55f 8 0x130020135020904]⟩,⟨2,0x22872cace65103be9566,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020135020904]⟩,⟨2,0xe886fe4b24f4ee4edb96,0x110001020011,[.raw 2 0x35fdff5 26 0x13c02012a02290128022614210a1f1e1a66180a140a11029815]⟩,⟨2,0x85e467c84be3684cb5e4,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x1e7b60cc6305cc76fc86,0x101101011021,[.raw 2 0x375dd7d 6 0x13a02013102]⟩,⟨2,0x1e2fafcf69236361cd3c,0x100101211000,[.raw 2 0x37ddd7f 29 0x12f0202c5310d2b182a0926642301821d5a1a2818028416140e07cf15]⟩,⟨2,0x19e1ec55f45588d48b62,0x1001110121100,[.raw 2 0x1f5775f 26 0x12a02290128022614210a1f1e1a66180a140a11029815013c02]⟩,⟨2,0x39b5c0ca22e27cc74498,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702013b022304]⟩,⟨2,0x59c39ca50f15e46a008c,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x8bd1f1f4e4371d8397da,0x110012000111,[.raw 2 0x35f7fd5 8 0x133020104013802]⟩,⟨2,0x5f79449250f89db2788e,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04013202]⟩,⟨2,0x10180d933dcaaeb2d6c4,0x100101121000,[.raw 2 0x37dd77f 29 0x12f0201c83c19310b2b01260a210a1d0a1a5a186414640e0a0d029317]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1995.length) := [(0x380baeff4e45701ea8b6,3,38),(0x5d3d089254a095a0796c,3,40),(0x77870f2903ce7ad75a7c,13,22),(0x92041cc66d36cd332a58,13,53),(0x3624bf87e6830729cbc,13,54),(0x35288640d525c9323528,13,58),(0x94af0675476db0586b26,14,53),(0x852360f5ad5ec186c550,14,58),(0xb95156efb1288e6a590,15,58),(0x155e22dcbb6014c32dfe4,16,46),(0x5bb92fd4ab83404acb0c,16,52),(0x2626f1e3f58bbb9d83d40,16,60),(0x181eb4319dcc67117361e,17,46),(0x7ec83c49154cbabce4ca,17,58),(0x74b7400872e7569d3274,17,59),(0x69ef56fef3ab14f55048,18,46),(0xf1abab2e562a6bbfc72e,20,49),(0x15e535c443bd812dead4,20,51),(0x3b3e69a45f42a583dc80,22,22),(0x4121a26fa16ce85928e0,22,45),(0x4c091b2007a8f912112,23,43),(0xeabf21d84f8de2c7e692,23,47),(0x32ef229b84621b3e1462,23,51),(0x3da32a4e70b5824e2314,24,24),(0x2b9fa6e74d845ef328,24,43),(0x1e52b6cc48fd321d5af12,24,51),(0x1181307e14890332acbc,25,25),(0x5dfc41514e63dde488c,25,27),(0x43cc60a32b4ec5bbb88,25,42),(0x6c3de7a6ddb9452bb3e,25,43),(0x76a96a9c5cbe53048c16,25,59),(0x4cfb7197380fe7140c0,26,43),(0x286b3225dc442d3e0114,26,55),(0xf3360c8eaa032dee2f60,27,47),(0x4a20892cad436c2a8a0,28,29),(0x113cd91db58f8c854470,29,30),(0x1b59484c0b7e88a5dd958,29,39),(0x43735735bb80dab7fa66,29,47),(0x50e620fd578f76a6d3fa,29,51),(0x13bae34577ea2004ae92a,29,54),(0x2d6833639db5f4f7f6b82,29,60),(0x26ed9d4284c89f391f8,30,43),(0x2403d93e2eb245514694,31,31),(0x1d617a4f14ea200725e72,31,46),(0x38d4bff1736c0263e2fa,31,47),(0x1193bf9fc40ca0de9b66e,31,51),(0x5e52ba1c770e7e9ffe62,31,52),(0x1b83d0cfb432b0d13ad2e,33,53),(0x1d4e3f70d73c4cff7c,38,43),(0x1a8f654c17f66e3c1b8,38,47),(0x337c9fad26d331c0107,38,58),(0x2c629b3c8bfdf11a2a8e5,39,39),(0x1f6e833f695f745c5d9,39,43),(0x2001708a5ba9c26f8f7,40,43),(0x10e1958250c0d6b23b52,40,47),(0x25ca84bb7185177ee2b,40,56),(0x79a3c4d672a5566988f,41,47),(0x31c1c19fff57689adf1c,42,51),(0x4536a50bca565c7277d,42,59),(0xc18d8fac07cbae1e624,43,44),(0xeb5e7fb0b579480db,43,47),(0xdcb69cc8d4c805538a9,43,55),(0xebde7682f987a198aa3,43,58),(0x36474be69244d062c94c8,44,57),(0x243c9299c5a7ae6600096,44,59),(0x395cf5c23471281da2f1,45,52),(0x34bcf41cf47d0ae3ae4ae,46,48),(0xafa5954ead3facd5b5fb,46,59),(0xc372bf65dda565c2c9b6,47,59),(0x1df9b2b5069905beb7d3f,50,59),(0x377e2a8e0ad18e75c1e,51,57),(0x5f6a10937dd70db3f7b1,51,59),(0x281f3088389c16dd7bd90,52,60)]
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
theorem conclusion : AffineWireTree.Solves t1995 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1995

namespace W113Vega13.C08.N1996
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1996
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1996.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x296ea31e2f529d0,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1300209040133020104]⟩,⟨2,0x5608fe94d6a4a10,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13902013a0133012d06]⟩,⟨2,0x265d01835eb6c3c4,0x1001102111000,[.raw 2 0x1f5f57f 8 0x138020133020104]⟩,⟨2,0x3f7ad163a2eea5d4,0x2000100111100,[.raw 2 0x3fdf55f 8 0x130020135020904]⟩,⟨2,0x4aeab4caeee00378,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1300201330209020106]⟩,⟨2,0x3a5dd71486909fd4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020135020904]⟩,⟨2,0x103d2d49c5817fac,0x1001210101100,[.raw 2 0x1f7775f 21 0x13c0219351931192f012b0129322414211e1d7d11]⟩,⟨2,0x710c1eb5ca223294,0x110201010011,[.raw 2 0x35fddf5 21 0x19351931192f012b0129322414211e1d7d11013c02]⟩,⟨2,0x2c246aaebbc9cb90,0x100101211000,[.raw 2 0x37ddd7f 29 0x12f0202c5310d2b182a0926642301821d5a1a2818028416140e07cf15]⟩,⟨2,0x79a3062bd132eb8,0x10210101110,[.raw 2 0x3df7757 6 0x12702013b02]⟩,⟨2,0x18ba6a2cfb856cbc,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,0x3aa88064ec3e123c,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0xc94fd3a82f1b6ec,0x1011010020111,[.raw 2 0x1d77fd5 29 0x193101c82d0b2b01260a215a1d0a1a5a181414640e0a0d029317012f02]⟩,⟨2,0x15743201b78a90c0,0x110012000111,[.raw 2 0x35f7fd5 8 0x133020104013802]⟩,⟨2,0x111797e626fcf144,0x110012001111,[.raw 2 0x35f7f55 10 0x13a0133012d06013902]⟩,⟨2,0x32cadf1c1bf6b328,0x2101101010001,[.raw 2 0x375ddfd 6 0x13b02012d02]⟩,⟨2,0x1eec22bdfa3477f0,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702013b022304]⟩,⟨2,0xd12002bb4c58808,0x110210001111,[.raw 2 0x35f7f55 6 0x13402013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1996.length) := [(0xb03b2b9c5fcb9338,3,16),(0x38673151ab5dd11c,3,40),(0x66c383d77dba0e20,13,53),(0xacdc1a9951f5ff8,14,53),(0x86fbb9837b2f39e8,14,55),(0x50f257e679a2e1d0,14,58),(0xb52497002c348e4,15,47),(0x65caa72b1b68a6a,16,43),(0xdb770298f8e223f4,16,45),(0x75686e6acf3ad1e0,16,58),(0x8222203cd5c5f18,19,46),(0xcb32bda4d884b208,19,47),(0x132247aa736e18fc,20,43),(0x27e7ba9d8b654454,20,45),(0x10f0415179050548,20,49),(0x1e1e636a265cc7b0,21,29),(0x175c38f9d1c5360,22,29),(0xa8c267a8e093556,22,43),(0x11a5ad27262904238,22,45),(0x114ada5745c10304,24,47),(0x45a046e8ab8ef1dc,24,53),(0x310a4ba5b2bab344,24,55),(0x23d704a795a4e340,25,29),(0x25ddf1a56c2c202,25,43),(0x6bada5559b84e248,25,60),(0xa8a64f9f70515d48,26,53),(0x2512a47c473d17ac,27,51),(0x9945ff811a0486,28,43),(0x3914ad4a3e0badc8,29,31),(0x6856a17de1a4b2e8,29,39),(0x8213c9b900c5648,29,42),(0x660e942e29a75214,29,49),(0xfcd6e2822c192124,29,54),(0x12f43c5aa1cbd614,30,58),(0x9657a21fc2d42b60,31,46),(0x198a663d28aacd7c,31,49),(0xcee2abd84aa0bbb4,31,51),(0xeec36569a8b50034,32,60),(0x35a58159a262fb8,33,43),(0x61922b1862b73970,33,47),(0x1277e755ed65f9834,33,53),(0x7557ca677e74f540,33,58),(0x135901e3583843008,35,59),(0x3fc6ac19efe87a40,35,60),(0x20b28204b5117ab0,38,47),(0x2cc5d4dfa9554f1a,38,60),(0x25f827a5e6111f526,39,39),(0x894f05b5e96ae0,39,43),(0xaa7d52e9b6a42d,40,43),(0x1513fe77db3294e,41,43),(0xb7dfab6d04467bc,41,47),(0x80fbd0147df7b6e,42,45),(0xe2f681d4673ba00,42,49),(0x1d81675750c07f8,43,43),(0x14e2e8b839fe03b3,43,45),(0x2ef1717e33209e7b,43,47),(0xa4f3f04ebc1e4c1,43,58),(0x3a05eb57d9f712c6,46,47),(0x152c7aeb98b5fa28a,46,48),(0x8f0bad18d23e36a8,46,54),(0x3e27d78a24fccd76,46,58),(0x5653a2efe0df4900,46,59),(0x12ddbd4f92fe6cce4,47,47),(0x54daedd85a56a9dc,47,48),(0x1189eb5e6e55e392e,47,59),(0x12f44b3a488bc27d0,49,54),(0x4595916386936cd6,51,52),(0xb36dd6ec462b6bde,51,53),(0x964f6a4c25613ac,51,55),(0x47683e5d3cdc41a0,51,60)]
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
theorem conclusion : AffineWireTree.Solves t1996 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1996

namespace W113Vega13.C08.N1997
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1997
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1997.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xafe57f31821faed7dfc,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1300209040133020104]⟩,⟨2,0x14689f9f2caeafb37072,0x1000100121100,[.raw 2 0x1fdf75f 30 0x1300204f13b04f12c1a2b0126141e0a1d0a1c02841b141a04920d0aad15]⟩,⟨2,0x1e825e8eb2cce4c3741c,0x1000100111200,[.raw 2 0x1fdf57f 26 0x130027d3b7d2c052b0220021e021c361b041a680e020d028915]⟩,⟨2,0x7b239136c37da0e2462,0x110011000211,[.raw 2 0x35f5ff5 10 0x1330201040130020904]⟩,⟨2,0xafb9b89a177beb8d7e4,0x111011020011,[.raw 2 0x3575ff5 30 0x4f13b04f12c1a2b0126141e0a1d0a1c02841b141a04920d0aad15013002]⟩,⟨2,0x1e575529b59a8a538e18,0x110012000111,[.raw 2 0x35f7fd5 8 0x133020104013802]⟩,⟨2,0x6ca734ea1c25f993918,0x2111011000011,[.raw 2 0x3575ff5 8 0x135020904013002]⟩,⟨2,0x19a7d661aeb8adc4a212,0x2000100111100,[.raw 2 0x3fdf55f 8 0x130020135020904]⟩,⟨2,0x138d749f18b0071d16d4,0x101101011021,[.raw 2 0x375dd7d 6 0x13a02013102]⟩,⟨2,0x22e432696aea9d458d88,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x1edb8df62285fc2f4e8c,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x11cba94a68b09396875a,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020132020b04]⟩,⟨2,0x5326a8c31c7a8a7d350,0x110110201110,[.raw 2 0x35d7f57 36 0x4d83b02c53402c52e02932c0d290226281e141d141c01821b281a0298100ac619013202]⟩,⟨2,0x4e3b51a491093f5aa9c,0x110210001111,[.raw 2 0x35f7f55 6 0x13402013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1997.length) := [(0x22b43435f33c432578a4,3,15),(0x7b6353daf83d8c32f8,3,38),(0xeeb72bbda9212f8889a,3,40),(0x641893e29e14a5d87a2,9,43),(0x353689ee95f553f122ec,13,20),(0x3b0539cab31bf21abaac,13,53),(0x89789beec0eacd0728c,13,58),(0xd1806bd337cec72b8e0,14,22),(0x6f52a76be5f35ecd1204,14,34),(0x2a6961ee57243ea20ec,14,58),(0xe1779c9136796746ab6,15,52),(0x182b8186016d6dbe64ba,15,53),(0x3ef0253a867779ceb48,16,29),(0x3638bb164fe9fa568942,16,46),(0x2477cfa9f73aec514e4a,16,48),(0x4385109dbc0c997ed00,16,52),(0x11ede593487f036882d6,16,53),(0x417c1b559aa48a381fba,16,59),(0x558449cf593b7e3030c6,17,58),(0x3b8eafa13e2dbecebc2,19,58),(0x355ebcc537544b866554,20,24),(0xf48cd82ff03a6d97b4,20,29),(0x18d27f101b7931663fa,20,43),(0x120fb1748ba5234813b26,20,59),(0x4213d64ea92d0fb5fe90,22,53),(0x1038707557bd56896540,23,29),(0x50a0b492d6a6db833ce,23,51),(0x56499f8b7562dfa3ac0,24,24),(0x1229fd505b653d11862c,24,31),(0x92934ccb7592a8a508e,24,43),(0x2920c13b3afa894b041a,24,54),(0x5e6041e9aef0e08c0810,24,56),(0x53014641c4483e8a5260,24,59),(0x634a15f92709adac8614,25,34),(0x5006bc714d6818067172,26,53),(0x75ef7aaf9871ca3f06,27,42),(0x40de8781a1e223e2160a,27,47),(0x40658dca71717718e22a,27,59),(0x1f29d0888f99b8d8f828,29,31),(0x1b4756fab7fe92ad2c24,29,33),(0x7fd222a9af5b7b8f3b04,29,39),(0x1d91ec78f9546729f8e,29,40),(0x1267ef73fdebfd85564,29,41),(0x742d4d2753b7acdacc6,29,43),(0x3f9bb619ab6bab995ec2,29,48),(0x2ffca52cd8109c255606,30,53),(0x18ade85715001e5494a6,31,46),(0xe0ddfaef5bb12025842,31,51),(0x2b441e4b6be12c4a8ca4,31,52),(0x1604414a55f3cdfecd94,31,53),(0x4cac1b24014d088d1092,31,59),(0x1be4794edffa264ab03c,33,34),(0x5924ca8414f3915a6f2a,33,53),(0xebb2761e4a9e3c7f,38,55),(0x5f4ab29b96af97b12d,38,58),(0xd0c54639b04a6f5d2d9,39,59),(0x16b78ee5b7d60557f5,40,43),(0xb701bc111670af3879f,40,47),(0xc7f2b69fb33cb32f85,40,53),(0x306c928f829b5d2df75,40,59),(0xab86b149d7805bdd0a,41,47),(0xafcfb820c780a4114,41,59),(0x19237b616bd135e23c,42,42),(0x837d3727d0b4521aedc,42,51),(0xa15edd1812a71dae80e,43,44),(0x9ed52abd3dee6b1fd62,43,52),(0x17594b90b0c841257ca2,43,53),(0x100b03060af6f03335b8,43,55),(0x36434e16526d5f3a3c,43,58),(0x1598f34f44227be5fd53,43,59),(0x30b3e386fcbcc364495e,46,47),(0x1c02d1977ecfa84e92771,46,48),(0x31d1a5d1a4127540beaf,47,47),(0xccff31d19ce91185b3a,49,58),(0x7bd8088c15df3524695,50,50),(0x3c05b71007d16185d444,50,55),(0x285caf6f2083f9c249b7,51,52),(0x148b72e8c1ea5bb05132,52,59)]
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
theorem conclusion : AffineWireTree.Solves t1997 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1997

namespace W113Vega13.C08.N2000
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2000.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1431248cd9309b3c4ca4,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04013202]⟩,⟨2,0x1384f585c6f947483e04,0x110101000112,[.raw 2 0x35ddfd7 8 0x13b020104013702]⟩,⟨2,0x1881daec02fc2e900496,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1300209040133020104]⟩,⟨2,0x2caf88e31cc87cc4a,0x120101011001,[.raw 2 0x37ddd7d 33 0x323c7d3a64367d3519307d2f072b02280a1f5a1d281803c2030293190131020904]⟩,⟨2,0x3858ff3f413f1912c0a,0x110110201100,[.raw 2 0x35d7f5f 12 0x13a0134012c060132020104]⟩,⟨2,0x64aae6fea079c99dd18,0x2000100111100,[.raw 2 0x3fdf55f 8 0x130020135020904]⟩,⟨2,0x2f757ec653e90b5265f2,0x120101010001,[.raw 2 0x37dddfd 37 0x193b02933a02933602933502932f0e2b01280326642401f01d5a1805a317013c0137013106]⟩,⟨2,0x24ed2f16f31b9007f52,0x1001102111000,[.raw 2 0x1f5f57f 8 0x138020133020104]⟩,⟨2,0xdab68bc95fc322a68e8,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020132020b04]⟩,⟨2,0xd76457b7c0271978090,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020135020904]⟩,⟨2,0xbfb27303a84a36cf4f6,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,0x9ea3b14b4b91b7cc4ec,0x110012000111,[.raw 2 0x35f7fd5 8 0x133020104013802]⟩,⟨2,0x72d4525568aef01eb08,0x110012001111,[.raw 2 0x35f7f55 10 0x1330203020106013902]⟩,⟨2,0xb1580baf347f2446932,0x2111011000011,[.raw 2 0x3575ff5 8 0x135020904013002]⟩,⟨2,0x61a957c9dd16e7bfde4,0x1001010111002,[.raw 2 0x1f7757f 8 0x13702013b020104]⟩,⟨2,0x591756c0c7c884c296a,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2000.length) := [(0x148f06372858aed4e602,3,40),(0xe8f3242f6e377611f0c,13,18),(0x9f1b575e9807e88b738,13,20),(0x1ba2a1bb42ef1eebbe6c,13,36),(0x2693bca20411fe8e639a,13,52),(0x2801d54c614e1a44d8fa,13,53),(0x1ebde4ee81c930f4418,14,22),(0x1287711084ddc0a67c6c,15,53),(0x284208b24b56ac7ce98,15,60),(0x16599342d9e22289c0,16,43),(0x64f5b6c03df3082d7f34,16,46),(0xcf1dfd36be297c13940,16,53),(0x9418573bd5fa4ab696c6,16,60),(0x13b7d2210271ca9aebcc,17,46),(0x1fe7a0442f8ad3f3ab8,18,43),(0x4d4bd0b646ae910614c6,18,60),(0x44c698098eca50b556,19,43),(0x1ccca6dd0b129e725654,19,46),(0x1224ec8771dba5328,20,24),(0xf5f4e27af8de229f5fa,20,49),(0x40e6cd7989226c89c278,20,58),(0x769a0851bef3428fc64,22,25),(0xcd29f776527d0caeae2,22,53),(0x8b5e05194f018cb8698,22,55),(0x305dd4302d9b8f4e29c0,23,47),(0x5119dbddc5b98ec53f5a,23,58),(0x12a3a9a483219bda64e,24,28),(0x4d0766a2d8c477b650ae,24,29),(0x47493caf93080c2d208,24,43),(0x20705a4890a97727d2fd,24,45),(0x31c21407d0684a956f31,24,47),(0x3a3c512c5a9093dbb600,24,48),(0x15ba46b50c78660afd87,24,54),(0x2a4221f2789021a9df35,24,60),(0x70b1fe7e827e3225814,25,25),(0x56a7fb3824a2310ffdaa,27,60),(0x2b6aa6f6917fc568ca2c,29,29),(0x39d0c67c438f85acdf0,29,30),(0x1474666276ed77167d1c,29,31),(0x22a0fe3632ed3e924590,29,33),(0x748d8bca9c197ade66,29,38),(0x237cb24f47173b6c934,29,43),(0x1c16cd552ae268412c4,29,46),(0x28bcc1bda4e781104e7a,29,47),(0x1cb1b1d071882dc92a9e,29,49),(0x4344691eab679ffb0100,29,58),(0x58fe9092c12c72cf4ec,31,39),(0x8efa5a39a0aeaf01e70,31,47),(0x134742ddb14351f3a7d0,31,58),(0x277e9a3605e6c29936e2,31,60),(0x11752af5e47ade16c3d2,32,52),(0x3c936dc8b37f3bf3e34,33,46),(0x40aadce7bb0638dca9d4,33,47),(0x4dc57921c9cdb1c40d1e,33,53),(0x45f4d96e1b38162768c,36,38),(0x31f3d93895f31fbdf1c,36,43),(0x638139f7f073bd587518,36,58),(0x4441cf489adb4a39a897,39,39),(0x4af9f98ce5a909b82f5,40,47),(0xb25a800417fef4ff4a,40,60),(0x34fb3014ff0c0f766f3,41,47),(0x10dde9629257d2a8dda,41,53),(0xea87306b739cb4bc7,42,43),(0x28e69132d0a64e55f35,42,58),(0x249a86066c93704dcd1,43,46),(0x5272ddfed3c231aa861,43,47),(0xd4a097bb1785bc5a16e,43,52),(0x460e5dbc5eacd1ed6a2,43,53),(0x32960f1a993d4083735,43,60),(0x1b119717abcbf8bb9e451,45,52),(0x270a4b44cfeac8ea9cb6,46,48),(0x46c5e1ac5d1576464aa0,46,59),(0x329f97756b5edb243225,47,48),(0x44c24452eacd1402de73,49,52),(0xa05579bff1b5cf8bc206,51,52),(0x74dee59fa3f7bbe126a9,55,55)]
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
theorem conclusion : AffineWireTree.Solves t2000 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2000

namespace W113Vega13.C08.N2002
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2002
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2002.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0xbdfdc4418e0d6ae55566,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1300201330209020106]⟩,⟨2,0x43e4bd67f76cfc7e7206,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020135020904]⟩,⟨2,0xcf5bd06d626943936ce6,0x2000100111100,[.raw 2 0x3fdf55f 8 0x130020135020904]⟩,⟨2,0x2bf58114e61c7d883e34,0x100100211100,[.raw 2 0x37dfd5f 21 0x12e02053a05390535052c021f021d021904160a11]⟩,⟨2,0x7ed7e0d6b2bb3071d8fe,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x1390201330203020106]⟩,⟨2,0x3ac38a3c7af0dcb041c4,0x1001102111000,[.raw 2 0x1f5f57f 8 0x138020133020104]⟩,⟨2,0xd32500e0603a890153d0,0x100101211000,[.raw 2 0x37ddd7f 22 0x12f02193a3231022b052a02261e1d1e1a321601c811]⟩,⟨2,0x6917fc23d97c7dbd640,0x121101010011,[.raw 2 0x375ddf5 25 0x1290a21201d051c051b051a05140511050d6913013a020304]⟩,⟨2,0x5338d38dc3c23a28e92c,0x110101000102,[.raw 2 0x35ddfdf 8 0x13b020137020104]⟩,⟨2,0x1f15007254ab4bd27386,0x110101001102,[.raw 2 0x35ddf5f 10 0x13602013c0209020106]⟩,⟨2,0xde928ae7130f20ab3c74,0x1000210101100,[.raw 2 0x1ff775f 23 0x13d0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x325758615faf089493c8,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x28eea5a2deb9a4336354,0x101101210011,[.raw 2 0x375ddf5 21 0x52f052e021d021b0219021602130a0f013a020304]⟩,⟨2,0x6479613e7e32d60515a4,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020132020b04]⟩,⟨2,0x2d82d7de9631c21bcd76,0x1011010200111,[.raw 2 0x1d77fd5 22 0x193a3231022b052a02261e1d1e1a321601c811012f02]⟩,⟨2,0x11c4f08c2e78c9bffa9a,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,0x137032f77300087ac992,0x100101210001,[.raw 2 0x37dddfd 13 0x192f012b012a1907012d020904]⟩,⟨2,0xa08c2c56b60af86e636,0x110011000211,[.raw 2 0x35f5ff5 10 0x1330201040130020904]⟩,⟨2,0x7d9c7c6c64de07c6352,0x111011000211,[.raw 2 0x3575ff5 10 0x1330209020106013002]⟩,⟨2,0xe27c786354e38b43b224,0x110201010001,[.raw 2 0x35fddfd 38 0x2933d193b01e13a01e13602933501e12f152b01280a26142002b61d06a017013d0209020106]⟩,⟨2,0x70575fd26169f85d105c,0x110201010011,[.raw 2 0x35fddf5 23 0x19351931192f012b0129322414211e1d7d11013d020904]⟩,⟨2,0x1fcab234e5b6ba8fd572,0x1010210000101,[.raw 2 0x1df7fdd 25 0x2d3d143a0536012b101d0214080e020d1e031913012c020104]⟩,⟨2,0x16154c60d474e3aa02c6,0x1011210000101,[.raw 2 0x1d77fdd 29 0x323d193a05370536012b161d021802140c0e280928031e17012f020104]⟩,⟨2,0x87f40d06fd38231aeb52,0x1011210000111,[.raw 2 0x1d77fd5 32 0x3c23d1930152b012a0a1f01c81d0a180a1701d2140a1001d20e048d17012f02]⟩,⟨2,0x4dc9827965907140a1c6,0x110012000111,[.raw 2 0x35f7fd5 8 0x133020104013802]⟩,⟨2,0x207a6e0b1ab8ea3c7f22,0x2111011000011,[.raw 2 0x3575ff5 8 0x135020904013002]⟩,⟨2,0x1cbc943e51f76376b51c,0x110210001111,[.raw 2 0x35f7f55 6 0x13402013902]⟩,⟨2,0x5d54e21b60c3728bd58,0x110101200110,[.raw 2 0x35ddfd7 12 0x13b0131012c020108013702]⟩,⟨2,0x1d6597f98c011c4e5328,0x1001010111002,[.raw 2 0x1f7757f 8 0x13702013b020104]⟩,⟨2,0x11e28a8c31ae90034988,0x110010200111,[.raw 2 0x35f7fd5 10 0x1330222020106013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2002.length) := [(0xa4f319b9e94f1c31ef14,3,13),(0x145e6890856900e5e930,3,38),(0xbe6c628726e21c521784,3,40),(0x7080c34e8bc843ca0a86,3,41),(0x2ad3e657f0077539f39c,13,14),(0xcbeb415be23487cb5e9c,13,26),(0x8dbef997cfb0e5a649e4,14,14),(0x41bbeabc5d30654dff34,14,26),(0xc8e455588a93eeb1b5f8,14,53),(0x1996fa413cf05705b1b32,14,55),(0x33b169cc39c915c2ec90,16,26),(0xb3fcb1a6e6808d525744,16,45),(0x7df2f16c8335bbe3c4,17,19),(0xdc48fc6acb8841b3f64c,17,46),(0x355ebe0ec9105b2b161dc,17,47),(0xb25bf277a3d7d2162008,19,46),(0x27f38dc1ddcc2d74cb28,19,48),(0x30c66700795fe82d1e80,20,22),(0x41eae48c506ea2e3ca70,20,26),(0x157f5afcfa91a8e3571c0,21,29),(0x635ca51dbfe535bcbc88,22,22),(0xd8f30503efe9a6f60928,22,24),(0x2d55649ca0a8049ba978,22,43),(0x18d6d99a58604198a60b8,22,45),(0xdceecd95743d60daaef8,23,58),(0xb4d0f8b0bccd1f90eace,24,60),(0x135383a2576f743b9a6ac,25,57),(0xc77821a0e333878c0438,26,53),(0x4c0c651a7267f8c564f8,27,29),(0x1048c92baedeade9ac8d8,28,29),(0x1290a59d320c38b1fb938,29,30),(0xcd2df2fe805274e06558,29,32),(0x4b56a04a9d44eb03a6cc,29,43),(0xb84516d3eed47fa6c8b0,29,54),(0x121a7b6fb45f4f576adca,29,59),(0x2f08d579e0b9c70d96c8,31,31),(0x5626cd209d75319203c,31,49),(0x2a39a9e40daebe094fe96,31,51),(0x2a508d7a397a72e3e73c4,32,61),(0x2be7045d2b4af88d41c74,33,46),(0x9c52a9877c63ed8007f8,33,52),(0x15f341e3d06142c9f4346,33,53),(0x23ff56bafae682aa1174,34,43),(0x7244e2bdba4eda204bf4,35,40),(0x78fea84a8c65ed47e38,38,46),(0x187ce6eef900d13ed92f,38,47),(0x9d22d4b16d7103f77b69,38,61),(0x61db503c2c07f381a563c,39,39),(0x13420a4ef93de6d2a75,40,43),(0x10f0a47d44df95e57621,40,51),(0x386ae542a7d3c343b89,40,58),(0x2afca2ba7dec7dd965f9,41,47),(0x4d70910aa075580d512f,42,58),(0x6c43fb2e6b9747099b0f,43,47),(0x4712d7b69ed2daf9933e,43,53),(0x3c45fd704b40eb111f1d,43,55),(0x15301f208c7995d6ebea,43,58),(0x284b0441d7f5122f3a58,43,60),(0x8b60e1022531f6889a51,43,61),(0x32616b0f77c18c94a36de,49,61)]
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
theorem conclusion : AffineWireTree.Solves t2002 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2002

namespace W113Vega13.C08.N2003
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2003
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2003.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x4acafc2d43ecbe7a,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1300201330209020106]⟩,⟨2,0x75a529af22830f546,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1300209040133020104]⟩,⟨2,0x24dfdf3afc9e4e0a8,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13002013d020704]⟩,⟨2,0x80f297b7eacdae0cc,0x120101010001,[.raw 2 0x37dddfd 35 0x193b02933a02933602933502932f0e2b01280326642401f01d5a1805a317012d020904]⟩,⟨2,0x12a2b633704b0e4b6,0x111001020011,[.raw 2 0x357dff5 21 0x13d0219351e30012b021f0a1e02191618020f3c11]⟩,⟨2,0x131e8598fd1c13d6,0x120101010011,[.raw 2 0x37dddf5 25 0x19351931192f012b0129322414211e1d7d11013a0209020306]⟩,⟨2,0xbb3c19e881f3d13c,0x110011000211,[.raw 2 0x35f5ff5 10 0x1330201040130020904]⟩,⟨2,0x33198ea07f6fa7fbc,0x110012000111,[.raw 2 0x35f7fd5 8 0x133020104013802]⟩,⟨2,0x26bafef1c1a987530,0x110012001111,[.raw 2 0x35f7f55 10 0x1330203020106013902]⟩,⟨2,0x35392bb31cc8d94fa,0x110101000112,[.raw 2 0x35ddfd7 8 0x13b020104013702]⟩,⟨2,0x1f56be46e2f7b4c30,0x110101001112,[.raw 2 0x35ddf57 10 0x136020104013c020904]⟩,⟨2,0x46a0fcad3e0f14468,0x121001010011,[.raw 2 0x377ddf5 23 0x13d02233a0536143001281424081f02180c1414034113]⟩,⟨2,0x2a1bdd11efcd6a14c,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x1368381d2fd751106,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020132020b04]⟩,⟨2,0x35a8ddbae8980fe8,0x2111011000011,[.raw 2 0x3575ff5 8 0x135020904013002]⟩,⟨2,0x5b22791d889aac06,0x2000100111100,[.raw 2 0x3fdf55f 8 0x130020135020904]⟩,⟨2,0x4b07c2a95389c2e72,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020135020904]⟩,⟨2,0x370c68e1feac85aac,0x1020110100100,[.raw 2 0x1fd77df 28 0x4b3b02933a022a0229012802ac24141d3218281402f713013d020304]⟩,⟨2,0x1b02868639c607156,0x1020110101100,[.raw 2 0x1fd775f 23 0x233a0536143001281424081f02180c1414034113013d02]⟩,⟨2,0x3b0ae3fd6420d13bc,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x3b10c97b0dc0d7c00,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x1320201340131012c06]⟩,⟨2,0x4c620517e0d3ac74,0x110110001112,[.raw 2 0x35d7f57 6 0x13402013202]⟩,⟨2,0x198e91ac6a87612c8,0x110210001111,[.raw 2 0x35f7f55 6 0x13402013902]⟩,⟨2,0x13c0053bb35da12de,0x110110201100,[.raw 2 0x35d7f5f 12 0x13a0134012c060132020104]⟩,⟨2,0x9db6bf44c168c712,0x1001010111002,[.raw 2 0x1f7757f 8 0x13702013b020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2003.length) := [(0xdc7d5c5f29ae135a,1,42),(0x15649b38bb4524397c,3,13),(0x421ab217a1631d980,3,40),(0x1305a080f7986faa,3,41),(0x2a8d2e17c3593a95c,11,43),(0x3a3fdfd7d21459052,13,53),(0xa0222301e30a646c,13,54),(0x124abd309265c7adc,14,14),(0x7f4c4b66f57facf48,14,18),(0x2feea2497f950a864,14,19),(0x1075b6497b21a73722,14,53),(0x16bc6734beda9c8594,16,46),(0x13b179f66111e0e398,17,46),(0x387d51d6cf230f624,17,53),(0x8e265221697a45cc,18,45),(0x7e4878366d6717580,18,61),(0xdf422c58fca3a868,20,22),(0x112da1e2ce6316f18,20,45),(0xe54702d4d59317530,20,58),(0x236cd5578aad22750,22,24),(0x2f6f8ee94293b2fcc,22,25),(0x996aafa689f10476,22,60),(0xb2f51fe30d35fef18,23,47),(0x96bfd277cdf436a5c,23,58),(0x3ed24c808b7f44acc,24,29),(0x2ac84e6d3e68a1edc,24,47),(0x161f37977da66cf67e,24,61),(0x52e7ce43edeaaf6ca,25,55),(0x72e1c88e77f9011a0,27,29),(0x5b1e18b3fc0be702c,29,29),(0x27c3970b6dbe91070,29,30),(0x23e1570fd48572848,29,32),(0x51835a6b93b5ae20c,29,33),(0x11ceb977d7b328e46,29,43),(0x39ac81a94d6d548a0,29,46),(0x5af862f414e4b5f18,31,31),(0x11ff1dfe18023c176,31,39),(0x10ad474f4f4edc1c06,31,46),(0x46b8204ab29bb3eae,31,51),(0xafd5d2faa45b4e220,32,36),(0x180c374cdc15db9ea,32,53),(0x4cdeb3d11d7cc1b66,33,53),(0x8163d5165d55ba332,36,47),(0x261ca3e4a03df09f3,39,39),(0x1148c47adf9c6bb03,40,47),(0xd2e1f7f6ce7221e,40,48),(0x148fee0d88020981f,41,47),(0xd2277069d857870b,42,47),(0x261a86ed3f52ad9c3,42,49),(0x26d4d69899c94f26a,43,44),(0x33b521defed5f439,43,52),(0x37f2bc5d4bb13f2e1,43,53),(0x1adf76fef34d9c001,43,55),(0x41527e6acf1bb837,43,58),(0x1f106177295379a4f,43,60),(0x5b513d9dc8dc8cad9d,45,52),(0x20ce7d371f749dee37,45,53),(0x306ed724b668061fb7,46,48),(0xd0c0f442b46a5f0e,46,52),(0x1db175fca5c681d744,47,57),(0x5b7d5b4ca1a0762c9,47,59),(0x3eb5e86a708dcccd7,50,57),(0x22729f414d36b076d0,51,52),(0xc9fa4efe176e124cf,52,61),(0x298b9e19bcc1998e6,53,53),(0xf6e0416a42125ebd7,58,59),(0x36a455a1402a39ad5,58,60)]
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
theorem conclusion : AffineWireTree.Solves t2003 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2003

namespace W113Vega13.C08.N2004
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2004
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2004.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x540a625c6451443a97cd8,0x110012000111,[.raw 2 0x35f7fd5 8 0x133020104013802]⟩,⟨2,0x21caf987da055f00aa878,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x1390201330203020106]⟩,⟨2,0x88131f778d9a2d342970,0x1001102111000,[.raw 2 0x1f5f57f 8 0x138020133020104]⟩,⟨2,0x309a08b7a62129f8ce5f8,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1300209040133020104]⟩,⟨2,0x1b4188d9d3ddc1bde3f90,0x1000100121100,[.raw 2 0x1fdf75f 26 0x130027d3b7d33012b0126141e3c1d0a1c0a1b141a1e0d01c815]⟩,⟨2,0x1bef1cb1fde1405707f30,0x100101211000,[.raw 2 0x37ddd7f 22 0x12f02193a3231022b052a02261e1d1e1a321601c811]⟩,⟨2,0xe2c5f2cef3c3bbcf6088,0x121101010011,[.raw 2 0x375ddf5 25 0x1290a21201d051c051b051a05140511050d6913013a020304]⟩,⟨2,0xda1223485cfa2f2990f8,0x110011000211,[.raw 2 0x35f5ff5 10 0x1330201040130020904]⟩,⟨2,0x6d3d10a706cecfc382350,0x120101010001,[.raw 2 0x37dddfd 41 0x4a63a193904bf3604a6351933048d2f192e1b2b0228052601c82403e01d01b4180aad1b012d020904]⟩,⟨2,0x1e15262a86a99f8d0d1c0,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x4a8971732a576b98fe388,0x1001010121100,[.raw 2 0x1f7775f 27 0x13b0133013002090819351931192f012b0129322414211e1d7d11]⟩,⟨2,0xab326eff304490264cc8,0x2000100111100,[.raw 2 0x3fdf55f 8 0x130020135020904]⟩,⟨2,0x978e2d5605f88ea2ea78,0x110102001111,[.raw 2 0x35dff55 12 0x136020104013b0139013306]⟩,⟨2,0x23700ec15a15500397470,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020135020904]⟩,⟨2,0x15ededc0c243163bb1018,0x110120001111,[.raw 2 0x35dff55 10 0x13402013b0139013306]⟩,⟨2,0x3a353008e4dce647e4560,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x9f6ff2d351df98bfc0a8,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020132020b04]⟩,⟨2,0x104becd441fa96a819da0,0x2111011000011,[.raw 2 0x3575ff5 8 0x135020904013002]⟩,⟨2,0x116afb216a4ebe81f6ae0,0x1101001210001,[.raw 2 0x177ddfd 8 0x132020b04012702]⟩,⟨2,0x1617e29aa14c3a5a9470,0x110110001112,[.raw 2 0x35d7f57 6 0x13402013202]⟩,⟨2,0x33fab2a7378c01c3de7b8,0x1020010101100,[.raw 2 0x1ff775f 25 0x13a02030401290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x69abed54a4467dbf10e8,0x1001012110000,[.raw 2 0x1f775ff 12 0x13b01390133060136020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2004.length) := [(0x1e6fdd557a48f2d5c5ac0,14,14),(0x70b9cd87d00ddb7aac860,14,18),(0x2b41004da07002955390,14,26),(0x6518a07110b430fb86350,14,53),(0x60a76162a67fb850aca80,14,59),(0xe9dc88d53c6293a8be00,16,16),(0x41a2ddecb9957725a74,16,43),(0x284e3a05d98ab367b5470,16,46),(0x20ccf55ca05554b062108,16,52),(0x459f56c876c972de0de40,16,59),(0xb5cc8a06343818c7d4148,17,46),(0xa5017bcef18e91a6fdb48,18,47),(0x87a9575784c8b2548fdc0,18,50),(0x4421692a427a117e24f78,18,53),(0xe58f308a37099aa89480,19,46),(0x6c1ba8aa4416b176f14c0,20,39),(0x2907759607bf06094adc8,20,51),(0x283a64227b141d554c758,20,58),(0x4781971e48f95119205a0,20,59),(0x2407ebeb6c4b7856ae400,22,22),(0x60e69aca457c238e6a818,22,53),(0x76784e8d1507b76350210,22,58),(0x5e30012c6192d69e66650,23,29),(0x19fa09749d8a32b5f78b8,23,47),(0xa0fbe5470fbd57c8ab4d0,23,58),(0xf4f42f1829f7645142790,23,59),(0x19ff462183f34f44163b0,24,24),(0x250dccd419e2d7598b960,24,30),(0x1baf305ab28aab6d6b700,24,46),(0x573061b2ac1e6acb87bf8,24,51),(0x731876ad8369907841668,24,59),(0x32d8ae7bac5b2dde6c3d8,26,53),(0x1354cd946fead158660f0,26,59),(0x48e72fed7786642624c68,27,39),(0xea0568987e716e1d877c8,27,51),(0x193a732d8f41d57c383a8,27,58),(0x7fc7bc60664b0d9266d90,29,29),(0x21298b3cd9a68c3e15ec0,29,39),(0x1f7f758a63c6e80b26540,29,47),(0x9fd92fdd5c21cfc56f10,29,57),(0x1e55405a2845dea40ee80,31,31),(0x7145b48bb4822d1637390,31,51),(0x12df94b475e6400eea3680,32,36),(0xa85b399be59830e25e078,33,46),(0x2e01cff0012d0006f32b8,33,52),(0xf0fab86c0626133ec8490,33,53),(0x7aa60545abed746576410,33,59),(0x10a5562f35c217b1e4560,34,43),(0xe9ea6824861f79f8ee8,40,43),(0xf1cddeddd95450c5b4d0,40,47),(0x12649a5d65e145687f658,40,54),(0xdb1d82abc0418406768,40,58),(0x152e993bb66c35755cdd8,40,59),(0x2a84197b0e7b94e29d4,41,43),(0x901ed7625f3a32e5ddb4,41,54),(0x9059597cca468678015c,42,46),(0x7a78ba0f6322f7d7bb00,42,51),(0x1672e20f4cbcb53ae1f8c,42,58),(0x2be28d54c86a1fb5f1c64,42,59),(0x4acfbc0845916e53dd1,43,43),(0x30c1a2b7f6fc1076538b,43,46),(0xc5ea991b1b7950dee181,43,51),(0x9d2a382d66ffd7202a77,43,52),(0xe1ea340e7fce1571855f,43,53),(0x72dc1c3369651b07898c,43,55),(0x110fc25497d58d6be563,43,58),(0x1f149f40bf3b9f8f84a0c,43,59),(0x1178dff927a42c5d6096f0,45,52),(0x766adbb6984c55ddb0a14,46,48),(0x23d2796b160141bc5a54c,47,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2004 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2004

namespace W113Vega13.C08.N2005
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2005
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2005.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x9c19e5a4b45ce0,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1300209040138020604]⟩,⟨2,0x172b7716a66a2a4,0x210010000111,[.raw 2 0x3df7fd5 8 0x13802012c020c04]⟩,⟨2,0xc5f56a6ebbf71c,0x110010000112,[.raw 2 0x35f7fd7 23 0x13802053605320530021d02190217021402120a030f13]⟩,⟨2,0x1fc9866406d578,0x110010001112,[.raw 2 0x35f7f57 21 0x1380203040a320a24011d011b0118011401120a0f]⟩,⟨2,0x699e21276afe78,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1300201330209020106]⟩,⟨2,0x1219b502b7e0318,0x1000100121100,[.raw 2 0x1fdf75f 23 0x1300205380533052d052c041d02190218020d0a030a13]⟩,⟨2,0x34e64eb4acbc50,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,0xaaba26666f76a0,0x1210010000111,[.raw 2 0x1df7fd5 8 0x138020c04012c02]⟩,⟨2,0x80cdc571c48080,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020135020904]⟩,⟨2,0x12b2ea2189cbde0,0x2000100111100,[.raw 2 0x3fdf55f 8 0x130020135020904]⟩,⟨2,0xbc95bcd40b05c0,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020132020b04]⟩,⟨2,0x6ab352d1d8edd8,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x1705bb304bcda70,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x3d0ead38f402c8,0x101101211001,[.raw 2 0x375dd7d 23 0x3a92c0b2b062a3c1f0a1c0a1a32163c1203c211013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2005.length) := [(0x155c2354e903de0,1,13),(0x33d72cf6ae07a30,1,16),(0x190bcc1ce1576e0,1,17),(0x803d695e5c73b90,3,13),(0x6a4183ca574f0a0,3,16),(0x667eba8700a150,3,26),(0xba2db691417550,3,33),(0xac8cd870a953a8,3,40),(0x827290223b78c20,6,20),(0x18f28808d1c8060,6,24),(0x2ff62e7f42234b8,9,18),(0x8b538e13803150,13,20),(0x16c76f659f94a0,13,29),(0x6e4862fca5a300,14,18),(0xaf666844ca270,14,19),(0x2b05ec3979ec9f8,14,53),(0x28daa567cf49aa4,16,47),(0x2292d7536b16238,17,48),(0x1865e9b275e6bec,18,44),(0x41d8c4ab8170b0,19,50),(0x8d06122a88c230,20,25),(0x35895d0fcf2797a,20,29),(0x56f80bdcfd3a90,20,43),(0xbc8b814e00e3d60,20,45),(0x37c9b9c56b29798,20,51),(0x38bf778397c474,22,56),(0x409b363fb4a40,23,25),(0x22da12779d9b1a8,23,51),(0x52b426e475c0440,24,39),(0x18fee0f4fef208,24,43),(0x3772c2bf2a9e5b0,24,45),(0x3a4d46faa42e320,24,49),(0x41d8c4ab8170b0,24,50),(0x690855fbc6ae40,24,51),(0x457a2d1ebe4398,25,29),(0x91c6a49abeec8,25,43),(0x342e7220349abe0,25,53),(0x8096b9ebad40c8,25,55),(0x7164c1ecf04e78,26,29),(0x16ea0061b535daa,29,30),(0x7f65be163ac780,29,32),(0x1a81a8dbbebc28,29,38),(0x23bc609ddc62c3b,29,39),(0x8cd55e4a8b634,29,41),(0x7c2d690d86b2e5,29,43),(0xb3daa7b1182058,29,45),(0xb10082a8b3f6c8,29,47),(0x237e906d7cad0cc,31,47),(0xe082ae7d0985c8,31,51),(0xa58bdd6f2bae0c,32,47),(0x18277aeaf4ed820,32,53),(0x43b4495b7adec08,33,47),(0x2519a58b76c53b0,33,53),(0x760e65e483c1f14,39,39),(0x3c2597f417d228,39,43),(0x2ae9d47eb986242,39,47),(0x397cb1d6d2c65a,40,47),(0x74f001f6331a,40,56),(0xb1666946c9ca8,41,47),(0x6bee5efe0858f6,42,47),(0xd27de3a2bc8a0,42,56),(0xa3259aa6457c84,43,47),(0x12f4edbc193445c,43,53),(0xdcb7afb7a7f958,43,55),(0xaf21c2d368572cc,44,50),(0x15663320e4bf35c,45,53),(0x36d6f8da9fe6250,45,55),(0x798a0cfda6e1e4c,46,48),(0x134b8c0b705a0a8,48,48),(0x78c9d9075dc07a8,49,53),(0x7dfea48c29b37c8,49,56),(0x189ab9acc8fdd7c,50,55),(0x193ca130e29010,50,56),(0x160bc46f58ce39e,51,56),(0x3974f800a163d7e,53,56),(0x754e021f1fac9f0,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t2005 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2005

namespace W113Vega13.C08.N2006
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2006.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1aaefc002fa4de,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1300209040133020104]⟩,⟨2,0x74f5d21e78bc6,0x1000100121100,[.raw 2 0x1fdf75f 21 0x1300205360a33052c0527041d021a040d0a030f11]⟩,⟨2,0xe24b96f0a2e8a,0x110011000211,[.raw 2 0x35f5ff5 10 0x1330201040130020904]⟩,⟨2,0x1e255f0cf50b8c,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xa95fe2c632ed0,0x101101211001,[.raw 2 0x375dd7d 23 0x3a92c0b2b062a3c1f0a1c0a1a32163c1203c211013102]⟩,⟨2,0xd108a941e528,0x1001010120100,[.raw 2 0x1f777df 31 0x136013301300209081935192f052d012b0c210e1d0217081402103c033c15]⟩,⟨2,0x16c4be5f07ccf6,0x1001010121100,[.raw 2 0x1f7775f 29 0x13601330130020902030a19351931192f012b0129322414211e1d7d11]⟩,⟨2,0xc897680c063f4,0x1011010200111,[.raw 2 0x1d77fd5 32 0x1936019631192e072b0c2a05263c1d281a0a18018c160a150a0e03f419012f02]⟩,⟨2,0x4c16049153d02,0x2000100111100,[.raw 2 0x3fdf55f 8 0x130020135020904]⟩,⟨2,0x298ceb6a6b42a,0x110101020011,[.raw 2 0x35ddff5 29 0x19351931192f012b0129322414211e1d7d11013601330130020902030a]⟩,⟨2,0x3148c2255d42e,0x110101021011,[.raw 2 0x35ddf75 31 0x1935192f052d012b0c210e1d0217081402103c033c15013601330130020908]⟩,⟨2,0x10e11627d8255a,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x762c840205248,0x110110001112,[.raw 2 0x35d7f57 6 0x13402013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2006.length) := [(0x2a1bf52a2abefc,1,46),(0x116087082e0b818,1,53),(0xed889a95c4544,3,14),(0x82a9767ee9ac0c,3,16),(0x1b02486ec72e18,3,23),(0x7a8f76bc26c090,3,24),(0x5d54428131a22,3,40),(0x13f17e44ff1dc,3,42),(0x11ee62e2825254,3,43),(0x976382fe33fabe,3,48),(0x1aec46643b752,9,43),(0x1ab8ce73f5d2b9e,9,50),(0x1c5f053f43750,11,43),(0x239f285875d9e,12,43),(0x15426246be5d2,13,48),(0x348b237f1491ac,14,18),(0x10811c818bcffc,14,46),(0x988e7c7d10fec,14,54),(0xef891bae50b3e,17,54),(0x1bf7025c73586,18,43),(0x8293a2c96ede8a,18,47),(0x5ab4f45bf9d12,18,51),(0x2e7fe76de13cc0,18,54),(0x1ef3c63cca0908,19,53),(0x48e33be2c6d0,20,20),(0x126c6d0a234178,20,24),(0x3d3f95f2da76f4,20,29),(0x1bf95437399518,20,39),(0x150f9d3e29aca,20,43),(0xaef945d1c89dac,20,45),(0x221ab607d98a92,20,51),(0x204a13404775e4,20,54),(0x176dddbafe3ba8,22,29),(0x593e4a835472a,22,43),(0x2b3433e6bc5bc8,22,53),(0x3234839935c748,22,54),(0x336067a7309aec,23,51),(0xe8b6fc4adfb4c,24,24),(0x13db7aea272442,24,45),(0x51ad76fb00cbfe,24,47),(0x1863f79ef93b7c,24,48),(0x5b0a456675f1e6,24,54),(0x1966d3642f8d04,26,53),(0x5f53d823152d0,27,47),(0x176dddbafe3ba8,29,29),(0xc76eeeb1f7298,29,36),(0x59ecb38b64050,29,43),(0x8ae172ab47d2e2,29,47),(0x206b1117e05ba6,29,48),(0x4500cdf4599e,29,49),(0x1a1114a9430d8a,29,53),(0x2de55534d51046,29,54),(0x10811c818bcffc,31,46),(0x3b7ee030542246,33,48),(0x4212a23304964a,33,53),(0x187155f8e257c,34,43),(0x5adf5791209914,34,51),(0x957b7474383070,36,47),(0x9c9ee3e64294aa,36,51),(0x35bc3377efa1,40,43),(0x19553e3dcac03,40,47),(0x99a3f217b3c8,40,50),(0x9f8bf227f8ee,40,54),(0xa6d22866613c,42,51),(0x11427ccbb82d6,43,45),(0x5d90760107c82,43,53),(0x30725517da205,43,54),(0x2942c743dd87f6,45,52),(0xe182a9eb78e2b9,46,48),(0x2942c743dd87f6,47,47),(0x2942c743dd87f6,47,52),(0x1008e13aedc167,48,48),(0x1c9a287dc9d900,48,52),(0x7c23a3956372bf,48,54),(0x5c52c721940484,50,54),(0x1abd8d713b2046,51,52),(0xf94aaa5e74f3e,54,54)]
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
theorem conclusion : AffineWireTree.Solves t2006 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2006

namespace W113Vega13.C08.N2008
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2008
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2008.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x61183,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1300209040133020104]⟩,⟨2,40876,0x1001102110000,[.raw 2 0x1f5f5ff 23 0xa340a24011d011b0118011401120a0f01330203020106]⟩,⟨2,0x3e262,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,16460,0x10110201110,[.raw 2 0x3dd7f57 27 0x12702029334192e0b2b052a012902ac237812460e03f40b04bf13]⟩,⟨2,0x28976,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04013202]⟩,⟨2,36507,0x110012000111,[.raw 2 0x35f7fd5 23 0x1330201040f340a24021f021d02180214021214030f11]⟩,⟨2,46671,0x110012001111,[.raw 2 0x35f7f55 23 0x13302030201060a340a24011d011b0118011401120a0f]⟩,⟨2,40962,0x111011000211,[.raw 2 0x3575ff5 10 0x1330209020106013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2008.length) := [(2106,0,0),(4531,0,1),(3989,0,2),(6126,0,3),(3238,0,4),(4220,0,5),(5630,0,6),(5262,0,7),(4316,0,8),(4139,0,9),(5431,0,10),(5330,0,11),(5137,0,12),(2135,1,1),(5181,1,2),(5096,1,3),(3849,1,4),(3778,1,5),(5129,1,6),(4913,1,7),(4417,1,8),(3828,1,9),(4996,1,10),(4755,1,11),(3915,1,12),(74758,1,40),(2152,2,2),(4519,2,3),(4367,2,4),(4804,2,5),(4107,2,6),(4241,2,7),(4389,2,8),(4763,2,9),(4699,2,10),(4301,2,11),(5148,2,12),(2934,3,3),(4268,3,4),(3101,3,5),(5220,3,6),(4694,3,7),(3594,3,8),(2965,3,9),(5109,3,10),(4579,3,11),(0xc0721,3,12),(0xc180b,3,15),(0x8dbd6,3,16),(0x840f6,3,18),(0x55d8e,3,19),(0x2d4641,3,24),(0xe0af0,3,34),(0x6d79f,3,37),(42528,3,40),(0x307f68,3,53),(1935,4,4),(5462,4,5),(4524,4,6),(4856,4,7),(5460,4,8),(5440,4,9),(4557,4,10),(4540,4,11),(4725,4,12),(2502,5,5),(3834,5,6),(4155,5,7),(4798,5,8),(5154,5,9),(3566,5,10),(4282,5,11),(4110,5,12),(2494,6,6),(4436,6,7),(3576,6,8),(3727,6,9),(4317,6,10),(4874,6,11),(4677,6,12),(2119,7,7),(4029,7,8),(4075,7,9),(4403,7,10),(4388,7,11),(4567,7,12),(0x67351,7,20),(0x39f1cc,7,36),(7528,7,40),(0x16fd58,7,48),(2260,8,8),(4944,8,9),(4321,8,10),(4070,8,11),(4633,8,12),(0x29aac7,9,9),(3488,9,10),(4181,9,11),(4107,9,12),(0x22487,9,24),(9582,9,40),(0x231b5,9,43),(0x1092fe,9,52),(0x2c617f,9,53),(2745,10,10),(3795,10,11),(4015,10,12),(2414,11,11),(4363,11,12),(35740,11,43),(0xe5385,11,48),(0x1bb4b6,11,53),(1742,12,12),(0x15ac97,12,46),(0x23a5c,13,20),(94694,13,36),(0x24bf6,14,53),(13397,15,29),(41927,16,16),(0x1c581,16,29),(0x658c3,16,46),(0x1b864,17,29),(14406,18,43),(49431,18,46),(0x530c7,18,47),(0x11e3b0,18,51),(0xfc417,18,52),(59879,19,29),(0x23f00,20,24),(0x1af90,20,39),(10243,20,46),(0xaedd9,20,47),(0x58d3c,20,49),(0x48979,20,53),(34630,22,24),(0x32948,23,29),(16304,23,43),(0xaa7b4,24,34),(30492,24,43),(0xa7cd3,24,45),(0x23132,24,46),(0x2e799,24,51),(0x1854bb,24,52),(6553,26,29),(1496,27,43),(33581,29,32),(41394,29,39),(0x33367,29,45),(0x4a487,29,46),(0x775ca,29,47),(0x2db9e,29,48),(0x58738,29,53),(7453,31,40),(0x8960d,31,46),(52988,31,52),(0x1f84a3,36,46),(0x1ce1ee,36,47),(764,40,43),(2397,40,51),(556,43,43),(21338,43,44),(63334,43,53),(0x71ed0,46,48),(0x87660,46,53),(0xdaed0,48,53),(0xd6a8b,51,53),(0x14f291,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(399,![23,8,-1,-1,-23,15,18,0,12,2,-40,-1,-14]),(1543,![27,15,0,40,-18,-30,23,10,-18,-33,21,7,-3]),(1910,![13,0,-8,0,-11,10,23,2,-6,5,-40,22,1]),(0x1c3ff,![0,2,1,0,0,-1,-1,0,1,-4,0,3,1]),(1576,![4,-37,31,0,-9,-18,20,17,14,-14,3,5,-40])]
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
theorem conclusion : AffineWireTree.Solves t2008 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2008

namespace W113Vega13.C08.N2010
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2010
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2010.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x52651,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1300209040133020104]⟩,⟨2,12483,0x1101100111200,[.raw 2 0x175f57f 12 0x130020b0209060135020104]⟩,⟨2,17615,0x101101211001,[.raw 2 0x375dd7d 23 0x3a92c0b2b062a3c1f0a1c0a1a32163c1203c211013102]⟩,⟨2,0x216a8,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,35896,0x1001102111000,[.raw 2 0x1f5f57f 27 0x53619340530052f041f041d0218061404121e031e150133020104]⟩,⟨2,33577,0x1001102110000,[.raw 2 0x1f5f5ff 23 0xa340a24011d011b0118011401120a0f01330203020106]⟩,⟨2,74250,0x10110201110,[.raw 2 0x3dd7f57 29 0x12702029334192e0b2b052a012802ac230a136e12460e03f40b04bf15]⟩,⟨2,0x35c15,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04013202]⟩,⟨2,21137,0x1011010200111,[.raw 2 0x1d77fd5 34 0x323403db31132b222a0f26642201aa1d141b01961a141802fc16140e0b9119012f02]⟩,⟨2,0x1afa6,0x111011000211,[.raw 2 0x3575ff5 10 0x1330209020106013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2010.length) := [(4528,0,0),(8656,0,1),(6476,0,2),(7579,0,3),(8830,0,4),(7242,0,5),(6889,0,6),(8168,0,7),(6362,0,8),(8198,0,9),(8156,0,10),(6391,0,11),(8912,0,12),(3665,1,1),(7757,1,2),(7735,1,3),(7339,1,4),(7832,1,5),(8196,1,6),(7804,1,7),(7206,1,8),(8321,1,9),(7274,1,10),(7641,1,11),(7700,1,12),(0x7eec5,1,34),(2957,1,40),(0x2e868,1,54),(4096,2,2),(7825,2,3),(7569,2,4),(7851,2,5),(7681,2,6),(7553,2,7),(8591,2,8),(7099,2,9),(7998,2,10),(8358,2,11),(7270,2,12),(3914,3,3),(7699,3,4),(7782,3,5),(7693,3,6),(7745,3,7),(7722,3,8),(7720,3,9),(7720,3,10),(7697,3,11),(7785,3,12),(0x1f64a7,3,15),(66221,3,17),(0x15a768,3,24),(0x19101,3,26),(0x6793b,3,28),(15061,3,32),(0x251a1,3,33),(0x12f115,3,51),(0x1b4cdb,3,54),(3795,4,4),(7793,4,5),(8159,4,6),(7819,4,7),(7149,4,8),(8277,4,9),(7189,4,10),(7455,4,11),(7883,4,12),(3868,5,5),(7608,5,6),(7664,5,7),(8070,5,8),(7517,5,9),(7858,5,10),(7814,5,11),(7700,5,12),(3558,6,6),(7723,6,7),(8170,6,8),(7147,6,9),(8299,6,10),(7764,6,11),(7780,6,12),(3890,7,7),(7312,7,8),(8006,7,9),(7681,7,10),(7486,7,11),(7901,7,12),(4489,8,8),(7117,8,9),(7706,8,10),(8915,8,11),(6694,8,12),(3996,9,9),(8065,9,10),(6969,9,11),(8514,9,12),(0x50bfa,9,52),(0x191aba,9,54),(3679,10,10),(7997,10,11),(7419,10,12),(4256,11,11),(7094,11,12),(25014,11,43),(0x53a4d2,11,48),(0xd7004,11,54),(4131,12,12),(0x2cd01,13,20),(0x33c08,13,34),(1007,14,40),(8180,14,54),(0x2213c,15,29),(0x23082,16,16),(1922,16,43),(0xed0b0,16,46),(26155,18,29),(16111,18,43),(0x48843,18,47),(0x5ec19,18,52),(96063,18,53),(253,19,43),(0x54d35,20,24),(0x362c5,20,29),(0x3678a,20,39),(9330,20,43),(0x7764b,20,45),(0x2e5ff,20,46),(0x72760,20,47),(0x221ec,20,49),(0x3fb3f,20,53),(0x1b7c2,22,24),(25305,22,29),(8637,23,43),(23825,24,29),(0x108db7,24,34),(38821,24,43),(0x2bdfa,24,45),(0x6544c,24,46),(0x2a162,24,48),(0x1ba36b,24,52),(0x42aa8,24,53),(86796,25,29),(26517,28,29),(45440,29,32),(3232,29,40),(5974,29,42),(0x3bf11,29,44),(0x10ea62,29,46),(29669,29,52),(70895,31,34),(6363,31,40),(1188,31,43),(0x31645,31,46),(24990,34,43),(0x3401d,34,49),(0x976c4,34,53),(0x3cb40,36,46),(0x1a230c,36,47),(0x6ff0f,36,51),(0x46e44e,36,53),(12756,43,44),(14881,43,54),(0x707c4,46,48),(0xa3646,46,54),(0x7e0a2,47,48),(0x437cf,51,54),(0x6ac88,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(269,![28,-35,22,0,-34,7,40,-6,7,13,-32,14,-22]),(1450,![22,-38,2,0,-20,23,31,-8,-32,40,-30,26,-19]),(51968,![0,1,1,0,0,-1,-1,0,-2,0,1,4,2]),(311,![40,14,-26,0,17,-7,-13,11,-40,22,1,-33,29])]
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
theorem conclusion : AffineWireTree.Solves t2010 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2010

namespace W113Vega13.C08.N2011
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2011
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2011.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xde689ed8d78836,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1300209040133020104]⟩,⟨2,0x44638690ae9cc8,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x21e740a0595116,0x101101211001,[.raw 2 0x375dd7d 25 0x7d3602ac2c0b2b062a3c1f0a1c0a1a32173c1203c213013102]⟩,⟨2,0x3f35067ec31ec,0x1101100111200,[.raw 2 0x175f57f 21 0x5360a30021d04180212020e140b0f0f0135020104]⟩,⟨2,0x5c9372366fe2ec,0x1001102110000,[.raw 2 0x1f5f5ff 23 0xa340a24011d011b0118011401120a0f01330203020106]⟩,⟨2,0x280ac869ff9be6,0x1001102111000,[.raw 2 0x1f5f57f 23 0xf340a24021f021d02180214021214030f110133020104]⟩,⟨2,0x89e5d33720538,0x1001001210001,[.raw 2 0x1f7ddfd 23 0x1320214360f2f052c012b1427021e081b121028074113]⟩,⟨2,0x6c28d4d15fac18,0x10110201110,[.raw 2 0x3dd7f57 34 0x127024b3601c8344b33192e082b022a01281e190a1350121e10280e01c80b02de1b]⟩,⟨2,0x533cf8756330c8,0x110110201110,[.raw 2 0x35d7f57 23 0x14360f2f052c012b1427021e081b121028074113013202]⟩,⟨2,0x17ca50bf566868,0x1000110121100,[.raw 2 0x1fd775f 50 0x19353730192f012b0c1f0c1920181410020f0a0d6e1501873605357834052c052b06212e1f361d021c0419020e380d029819]⟩,⟨2,0x28d61724644ed6,0x110112000111,[.raw 2 0x35d7fd5 29 0xb2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d8150134020304]⟩,⟨2,0x30c900530f1fa2,0x110012000111,[.raw 2 0x35f7fd5 23 0x1330201040f340a24021f021d02180214021214030f11]⟩,⟨2,0x227974cdc814e,0x1010012000111,[.raw 2 0x1df7fd5 10 0x135020c020106012c02]⟩,⟨2,0xded9f3d4261d4a,0x111001020011,[.raw 2 0x357dff5 50 0x1873605357834052c052b06212e1f361d021c0419020e380d02981919353730192f012b0c1f0c1920181410020f0a0d6e15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2011.length) := [(0x25fd720a1f36254,3,14),(0x1c4626499d527f0,3,15),(0x1ba5db03ef5e33c,3,20),(0x20bab40def07328,3,33),(0x893991eab9d400,3,40),(0x11f44cb44702,7,42),(0x3ca907b31717644,9,25),(0x6c0ae055d380ef,9,43),(0x1e34d7e0e897c04,11,14),(0xdfb514cf91138c,11,17),(0x3ba86e0caa144c,11,43),(0x5c3afd07be1ebcc,11,48),(0x158be9009d0d0c,12,13),(0x358edb3e041590,13,16),(0x684f61dc11eb,13,43),(0x44f2e99b9029c,14,25),(0x1bf47eb006f63,14,43),(0x14354e9f399cc0,16,16),(0x17b4e72c4db324,16,29),(0xd19bd90fdd4e3,16,43),(0x134d63f6ae82992,16,45),(0x414175b941b6f6,16,47),(0xb67057e2f85fe6,16,48),(0x1411061e95bc37a,16,54),(0x32d9cfdf5a05f8,18,18),(0xa51d675b4b2f6,18,43),(0xa95dd0777b1110,18,44),(0x19d2a7f265500dc,18,46),(0x8d85fca2ac8548,18,51),(0x3044083a807d7f8,18,52),(0xed1f2d55cf2a8a,20,39),(0x1c401228c4992,20,40),(0x67c26340bc2960,20,47),(0x1896e63889769ec,20,52),(0x6161e042f95606,20,53),(0x26c339b110c028,22,24),(0x2b17d2013a1a18,23,34),(0x1574aad8270c39,23,43),(0x6d3eeed55b4fb2,23,52),(0x5dbdb4a0543b50,24,24),(0x17e6dd4aaa88b0,24,26),(0x5beab9f9acbaf,24,43),(0x169672c1a05cc3e,24,46),(0xe08618dcb813a0,24,48),(0x21736b5653d9a4a,24,52),(0xc94725dd56db00,24,53),(0x10838f585045fc6,24,54),(0xbb7568d27395e,27,42),(0x1169cbf4cd660c2,27,47),(0x6b9ffaa3b87366,27,53),(0x143536d7ab9ae90,29,29),(0xb84d2e30ab1e4,29,31),(0xc0aa7ef75ec734,29,36),(0x11d1374f86a1b4,29,39),(0x3228af70f2e5458,29,45),(0xf51e79e849400a,29,47),(0x1c723ec939c61cc,29,48),(0x8d85fca2ac8548,29,53),(0x18b024de825ddd8,29,54),(0x506b0aa6afaed0,31,31),(0x7e1f93e10550d8,31,36),(0x125259bd0ab2aa4,31,46),(0x2cabf67f429868,31,53),(0xda4c28203d224,32,36),(0x607299192cea04,36,40),(0x9673ed7aa9fe0da,36,46),(0x39d71b208ea3c3e,36,47),(0x76372cfe021079a,36,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t2011 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2011

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve2011 : AffineWireTree.Solves t2011 goal := N2011.conclusion
theorem solve2010 : AffineWireTree.Solves t2010 goal := N2010.conclusion
theorem solve2009 : AffineWireTree.Solves t2009 goal := AffineWireTree.combine t2009 l2009 goal solve2010 solve2011
theorem solve2008 : AffineWireTree.Solves t2008 goal := N2008.conclusion
theorem solve2007 : AffineWireTree.Solves t2007 goal := AffineWireTree.combine t2007 l2007 goal solve2008 solve2009
theorem solve2006 : AffineWireTree.Solves t2006 goal := N2006.conclusion
theorem solve2005 : AffineWireTree.Solves t2005 goal := N2005.conclusion
theorem solve2004 : AffineWireTree.Solves t2004 goal := N2004.conclusion
theorem solve2003 : AffineWireTree.Solves t2003 goal := N2003.conclusion
theorem solve2002 : AffineWireTree.Solves t2002 goal := N2002.conclusion
theorem solve2001 : AffineWireTree.Solves t2001 goal := AffineWireTree.combine t2001 l2001 goal solve2002 solve2003
theorem solve2000 : AffineWireTree.Solves t2000 goal := N2000.conclusion
theorem solve1999 : AffineWireTree.Solves t1999 goal := AffineWireTree.combine t1999 l1999 goal solve2000 solve2001
theorem solve1998 : AffineWireTree.Solves t1998 goal := AffineWireTree.combine t1998 l1998 goal solve1999 solve2004
theorem solve1997 : AffineWireTree.Solves t1997 goal := N1997.conclusion
theorem solve1996 : AffineWireTree.Solves t1996 goal := N1996.conclusion
theorem solve1995 : AffineWireTree.Solves t1995 goal := N1995.conclusion
theorem solve1994 : AffineWireTree.Solves t1994 goal := AffineWireTree.combine t1994 l1994 goal solve1995 solve1996
theorem solve1993 : AffineWireTree.Solves t1993 goal := AffineWireTree.combine t1993 l1993 goal solve1994 solve1997
theorem solve1992 : AffineWireTree.Solves t1992 goal := AffineWireTree.combine t1992 l1992 goal solve1993 solve1998
theorem solve1991 : AffineWireTree.Solves t1991 goal := N1991.conclusion
theorem solve1990 : AffineWireTree.Solves t1990 goal := AffineWireTree.combine t1990 l1990 goal solve1991 solve1992
theorem solve1989 : AffineWireTree.Solves t1989 goal := AffineWireTree.combine t1989 l1989 goal solve1990 solve2005
theorem solve1988 : AffineWireTree.Solves t1988 goal := N1988.conclusion
theorem solve1987 : AffineWireTree.Solves t1987 goal := AffineWireTree.combine t1987 l1987 goal solve1988 solve1989
theorem solve1986 : AffineWireTree.Solves t1986 goal := AffineWireTree.combine t1986 l1986 goal solve1987 solve2006
theorem solve1985 : AffineWireTree.Solves t1985 goal := N1985.conclusion
theorem solve1984 : AffineWireTree.Solves t1984 goal := N1984.conclusion
theorem solve1983 : AffineWireTree.Solves t1983 goal := AffineWireTree.combine t1983 l1983 goal solve1984 solve1985
theorem solve1982 : AffineWireTree.Solves t1982 goal := N1982.conclusion
theorem solve1981 : AffineWireTree.Solves t1981 goal := AffineWireTree.combine t1981 l1981 goal solve1982 solve1983
theorem solve1980 : AffineWireTree.Solves t1980 goal := N1980.conclusion
theorem solve1979 : AffineWireTree.Solves t1979 goal := N1979.conclusion
theorem solve1978 : AffineWireTree.Solves t1978 goal := N1978.conclusion
theorem solve1977 : AffineWireTree.Solves t1977 goal := AffineWireTree.combine t1977 l1977 goal solve1978 solve1979
theorem solve1976 : AffineWireTree.Solves t1976 goal := AffineWireTree.combine t1976 l1976 goal solve1977 solve1980
theorem solve1975 : AffineWireTree.Solves t1975 goal := AffineWireTree.combine t1975 l1975 goal solve1976 solve1981
theorem solve1974 : AffineWireTree.Solves t1974 goal := AffineWireTree.combine t1974 l1974 goal solve1975 solve1986
theorem solve1973 : AffineWireTree.Solves t1973 goal := AffineWireTree.combine t1973 l1973 goal solve1974 solve2007
theorem solve1972 : AffineWireTree.Solves t1972 goal := N1972.conclusion
theorem solve1971 : AffineWireTree.Solves t1971 goal := N1971.conclusion
theorem solve1970 : AffineWireTree.Solves t1970 goal := AffineWireTree.combine t1970 l1970 goal solve1971 solve1972
theorem solve1969 : AffineWireTree.Solves t1969 goal := N1969.conclusion
theorem solve1968 : AffineWireTree.Solves t1968 goal := AffineWireTree.combine t1968 l1968 goal solve1969 solve1970
theorem solve1967 : AffineWireTree.Solves t1967 goal := N1967.conclusion
theorem solve1966 : AffineWireTree.Solves t1966 goal := N1966.conclusion
theorem solve1965 : AffineWireTree.Solves t1965 goal := AffineWireTree.combine t1965 l1965 goal solve1966 solve1967
theorem solve1964 : AffineWireTree.Solves t1964 goal := AffineWireTree.combine t1964 l1964 goal solve1965 solve1968
theorem solve1963 : AffineWireTree.Solves t1963 goal := N1963.conclusion
theorem solve1962 : AffineWireTree.Solves t1962 goal := N1962.conclusion
theorem solve1961 : AffineWireTree.Solves t1961 goal := AffineWireTree.combine t1961 l1961 goal solve1962 solve1963
theorem solve1960 : AffineWireTree.Solves t1960 goal := N1960.conclusion
theorem solve1959 : AffineWireTree.Solves t1959 goal := AffineWireTree.combine t1959 l1959 goal solve1960 solve1961
theorem solve1958 : AffineWireTree.Solves t1958 goal := N1958.conclusion
theorem solve1957 : AffineWireTree.Solves t1957 goal := N1957.conclusion
theorem solve1956 : AffineWireTree.Solves t1956 goal := N1956.conclusion
theorem solve1955 : AffineWireTree.Solves t1955 goal := AffineWireTree.combine t1955 l1955 goal solve1956 solve1957
theorem solve1954 : AffineWireTree.Solves t1954 goal := N1954.conclusion
theorem solve1953 : AffineWireTree.Solves t1953 goal := AffineWireTree.combine t1953 l1953 goal solve1954 solve1955
theorem solve1952 : AffineWireTree.Solves t1952 goal := AffineWireTree.combine t1952 l1952 goal solve1953 solve1958
theorem solve1951 : AffineWireTree.Solves t1951 goal := N1951.conclusion
theorem solve1950 : AffineWireTree.Solves t1950 goal := AffineWireTree.combine t1950 l1950 goal solve1951 solve1952
theorem solve1949 : AffineWireTree.Solves t1949 goal := N1949.conclusion
theorem solve1948 : AffineWireTree.Solves t1948 goal := AffineWireTree.combine t1948 l1948 goal solve1949 solve1950
theorem solve1947 : AffineWireTree.Solves t1947 goal := N1947.conclusion
theorem solve1946 : AffineWireTree.Solves t1946 goal := N1946.conclusion
theorem solve1945 : AffineWireTree.Solves t1945 goal := AffineWireTree.combine t1945 l1945 goal solve1946 solve1947
theorem solve1944 : AffineWireTree.Solves t1944 goal := AffineWireTree.combine t1944 l1944 goal solve1945 solve1948
theorem solve1943 : AffineWireTree.Solves t1943 goal := N1943.conclusion
theorem solve1942 : AffineWireTree.Solves t1942 goal := N1942.conclusion
theorem solve1941 : AffineWireTree.Solves t1941 goal := AffineWireTree.combine t1941 l1941 goal solve1942 solve1943
theorem solve1940 : AffineWireTree.Solves t1940 goal := N1940.conclusion
theorem solve1939 : AffineWireTree.Solves t1939 goal := AffineWireTree.combine t1939 l1939 goal solve1940 solve1941
theorem solve1938 : AffineWireTree.Solves t1938 goal := AffineWireTree.combine t1938 l1938 goal solve1939 solve1944
theorem solve1937 : AffineWireTree.Solves t1937 goal := N1937.conclusion
theorem solve1936 : AffineWireTree.Solves t1936 goal := N1936.conclusion
theorem solve1935 : AffineWireTree.Solves t1935 goal := AffineWireTree.combine t1935 l1935 goal solve1936 solve1937
theorem solve1934 : AffineWireTree.Solves t1934 goal := AffineWireTree.combine t1934 l1934 goal solve1935 solve1938
theorem solve1933 : AffineWireTree.Solves t1933 goal := AffineWireTree.combine t1933 l1933 goal solve1934 solve1959
theorem solve1932 : AffineWireTree.Solves t1932 goal := N1932.conclusion
theorem solve1931 : AffineWireTree.Solves t1931 goal := N1931.conclusion
theorem solve1930 : AffineWireTree.Solves t1930 goal := N1930.conclusion
theorem solve1929 : AffineWireTree.Solves t1929 goal := AffineWireTree.combine t1929 l1929 goal solve1930 solve1931
theorem solve1928 : AffineWireTree.Solves t1928 goal := N1928.conclusion
theorem solve1927 : AffineWireTree.Solves t1927 goal := N1927.conclusion
theorem solve1926 : AffineWireTree.Solves t1926 goal := AffineWireTree.combine t1926 l1926 goal solve1927 solve1928
theorem solve1925 : AffineWireTree.Solves t1925 goal := N1925.conclusion
theorem solve1924 : AffineWireTree.Solves t1924 goal := AffineWireTree.combine t1924 l1924 goal solve1925 solve1926
theorem solve1923 : AffineWireTree.Solves t1923 goal := AffineWireTree.combine t1923 l1923 goal solve1924 solve1929
theorem solve1922 : AffineWireTree.Solves t1922 goal := N1922.conclusion
theorem solve1921 : AffineWireTree.Solves t1921 goal := AffineWireTree.combine t1921 l1921 goal solve1922 solve1923
theorem solve1920 : AffineWireTree.Solves t1920 goal := AffineWireTree.combine t1920 l1920 goal solve1921 solve1932
theorem solve1919 : AffineWireTree.Solves t1919 goal := AffineWireTree.combine t1919 l1919 goal solve1920 solve1933
theorem solve1918 : AffineWireTree.Solves t1918 goal := AffineWireTree.combine t1918 l1918 goal solve1919 solve1964
theorem solve1917 : AffineWireTree.Solves t1917 goal := AffineWireTree.combine t1917 l1917 goal solve1918 solve1973
theorem solve1916 : AffineWireTree.Solves t1916 goal := N1916.conclusion
theorem solve1915 : AffineWireTree.Solves t1915 goal := N1915.conclusion
theorem solve1914 : AffineWireTree.Solves t1914 goal := N1914.conclusion
theorem solve1913 : AffineWireTree.Solves t1913 goal := N1913.conclusion
theorem solve1912 : AffineWireTree.Solves t1912 goal := AffineWireTree.combine t1912 l1912 goal solve1913 solve1914
theorem solve1911 : AffineWireTree.Solves t1911 goal := AffineWireTree.combine t1911 l1911 goal solve1912 solve1915
theorem solve1910 : AffineWireTree.Solves t1910 goal := N1910.conclusion
theorem solve1909 : AffineWireTree.Solves t1909 goal := AffineWireTree.combine t1909 l1909 goal solve1910 solve1911
theorem solve1908 : AffineWireTree.Solves t1908 goal := N1908.conclusion
theorem solve1907 : AffineWireTree.Solves t1907 goal := N1907.conclusion
theorem solve1906 : AffineWireTree.Solves t1906 goal := N1906.conclusion
theorem solve1905 : AffineWireTree.Solves t1905 goal := AffineWireTree.combine t1905 l1905 goal solve1906 solve1907
theorem solve1904 : AffineWireTree.Solves t1904 goal := AffineWireTree.combine t1904 l1904 goal solve1905 solve1908
theorem solve1903 : AffineWireTree.Solves t1903 goal := N1903.conclusion
theorem solve1902 : AffineWireTree.Solves t1902 goal := N1902.conclusion
theorem solve1901 : AffineWireTree.Solves t1901 goal := N1901.conclusion
theorem solve1900 : AffineWireTree.Solves t1900 goal := AffineWireTree.combine t1900 l1900 goal solve1901 solve1902
theorem solve1899 : AffineWireTree.Solves t1899 goal := AffineWireTree.combine t1899 l1899 goal solve1900 solve1903
theorem solve1898 : AffineWireTree.Solves t1898 goal := N1898.conclusion
theorem solve1897 : AffineWireTree.Solves t1897 goal := N1897.conclusion
theorem solve1896 : AffineWireTree.Solves t1896 goal := N1896.conclusion
theorem solve1895 : AffineWireTree.Solves t1895 goal := AffineWireTree.combine t1895 l1895 goal solve1896 solve1897
theorem solve1894 : AffineWireTree.Solves t1894 goal := N1894.conclusion
theorem solve1893 : AffineWireTree.Solves t1893 goal := AffineWireTree.combine t1893 l1893 goal solve1894 solve1895
theorem solve1892 : AffineWireTree.Solves t1892 goal := AffineWireTree.combine t1892 l1892 goal solve1893 solve1898
theorem solve1891 : AffineWireTree.Solves t1891 goal := AffineWireTree.combine t1891 l1891 goal solve1892 solve1899
theorem solve1890 : AffineWireTree.Solves t1890 goal := AffineWireTree.combine t1890 l1890 goal solve1891 solve1904
theorem solve1889 : AffineWireTree.Solves t1889 goal := N1889.conclusion
theorem solve1888 : AffineWireTree.Solves t1888 goal := AffineWireTree.combine t1888 l1888 goal solve1889 solve1890
theorem solve1887 : AffineWireTree.Solves t1887 goal := AffineWireTree.combine t1887 l1887 goal solve1888 solve1909
theorem solve1886 : AffineWireTree.Solves t1886 goal := AffineWireTree.combine t1886 l1886 goal solve1887 solve1916
theorem solve1885 : AffineWireTree.Solves t1885 goal := N1885.conclusion
theorem solve1884 : AffineWireTree.Solves t1884 goal := AffineWireTree.combine t1884 l1884 goal solve1885 solve1886
theorem solve1883 : AffineWireTree.Solves t1883 goal := AffineWireTree.combine t1883 l1883 goal solve1884 solve1917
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
    have v1212 : Valid t1212 x := by
      refine push_valid 38 t0 ⟨negLinear l0, true⟩ x v0 ?_
      change 0 < evalLinear (negLinear l0) x
      rw [evalLinear_neg, e0]
      exact neg_pos.mpr (hneg 5255 (by decide))
    have e1212 : evalLinear l1212 x = signedMass w 5294 := eval_mask w 5294 l1212 (by decide +kernel)
    have v1213 : Valid t1213 x := by
      refine push_valid 38 t1212 ⟨l1212, false⟩ x v1212 ?_
      change 0 ≤ evalLinear l1212 x
      rw [e1212]
      exact hpos 5294 (by decide)
    have e1213 : evalLinear l1213 x = signedMass w 2364 := eval_mask w 2364 l1213 (by decide +kernel)
    have v1214 : Valid t1214 x := by
      refine push_valid 38 t1213 ⟨l1213, false⟩ x v1213 ?_
      change 0 ≤ evalLinear l1213 x
      rw [e1213]
      exact hpos 2364 (by decide)
    have e1214 : evalLinear l1214 x = signedMass w 5767 := eval_mask w 5767 l1214 (by decide +kernel)
    have v1784 : Valid t1784 x := by
      refine push_valid 38 t1214 ⟨negLinear l1214, true⟩ x v1214 ?_
      change 0 < evalLinear (negLinear l1214) x
      rw [evalLinear_neg, e1214]
      exact neg_pos.mpr (hneg 5767 (by decide))
    have e1784 : evalLinear l1784 x = signedMass w 4412 := eval_mask w 4412 l1784 (by decide +kernel)
    have v1785 : Valid t1785 x := by
      refine push_valid 38 t1784 ⟨l1784, false⟩ x v1784 ?_
      change 0 ≤ evalLinear l1784 x
      rw [e1784]
      exact hpos 4412 (by decide)
    have e1785 : evalLinear l1785 x = signedMass w 2905 := eval_mask w 2905 l1785 (by decide +kernel)
    have v1883 : Valid t1883 x := by
      refine push_valid 38 t1785 ⟨negLinear l1785, true⟩ x v1785 ?_
      change 0 < evalLinear (negLinear l1785) x
      rw [evalLinear_neg, e1785]
      exact neg_pos.mpr (hneg 2905 (by decide))
    exact solve1883 x (fun j => hw.nonneg _) (weights_mass w hw) v1883
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1.H2 := W113Vega13.PhysicalCase.solution
