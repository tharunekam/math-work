import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1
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
def t2643 := AffineClosure.negative t2281 l2281
def l2643 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t2644 := AffineClosure.positive t2643 l2643
def l2644 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t2645 := AffineClosure.positive t2644 l2644
def l2645 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t2646 := AffineClosure.positive t2645 l2645
def l2646 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t2647 := AffineClosure.positive t2646 l2646
def l2647 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2648 := AffineClosure.positive t2647 l2647
def l2648 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t2649 := AffineClosure.positive t2648 l2648
def l2649 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t2650 := AffineClosure.positive t2649 l2649
def t2651 := AffineClosure.negative t2649 l2649
def t2652 := AffineClosure.negative t2648 l2648
def t2653 := AffineClosure.negative t2647 l2647
def l2653 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2654 := AffineClosure.positive t2653 l2653
def l2654 : Linear 13 := ![1,1,-1,1,-1,-1,1,-1,-1,1,1,1,1]
def t2655 := AffineClosure.positive t2654 l2654
def l2655 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t2656 := AffineClosure.positive t2655 l2655
def l2656 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t2657 := AffineClosure.positive t2656 l2656
def t2658 := AffineClosure.negative t2656 l2656
def t2659 := AffineClosure.negative t2655 l2655
def t2660 := AffineClosure.negative t2654 l2654
def l2660 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t2661 := AffineClosure.positive t2660 l2660
def l2661 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,1,1,-1]
def t2662 := AffineClosure.positive t2661 l2661
def l2662 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,1,1,-1]
def t2663 := AffineClosure.positive t2662 l2662
def t2664 := AffineClosure.negative t2662 l2662
def l2664 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t2665 := AffineClosure.positive t2664 l2664
def l2665 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,-1,1,-1]
def t2666 := AffineClosure.positive t2665 l2665
def t2667 := AffineClosure.negative t2665 l2665
def l2667 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t2668 := AffineClosure.positive t2667 l2667
def t2669 := AffineClosure.negative t2667 l2667
def t2670 := AffineClosure.negative t2664 l2664
def t2671 := AffineClosure.negative t2661 l2661
def t2672 := AffineClosure.negative t2660 l2660
def l2672 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,1,-1,1]
def t2673 := AffineClosure.positive t2672 l2672
def l2673 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,1,-1,-1,1]
def t2674 := AffineClosure.positive t2673 l2673
def l2674 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,-1,-1,1]
def t2675 := AffineClosure.positive t2674 l2674
def t2676 := AffineClosure.negative t2674 l2674
def l2676 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t2677 := AffineClosure.positive t2676 l2676
def l2677 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,-1,1,1]
def t2678 := AffineClosure.positive t2677 l2677
def l2678 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t2679 := AffineClosure.positive t2678 l2678
def l2679 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t2680 := AffineClosure.positive t2679 l2679
def t2681 := AffineClosure.negative t2679 l2679
def l2681 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,-1]
def t2682 := AffineClosure.positive t2681 l2681
def t2683 := AffineClosure.negative t2681 l2681
def l2683 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t2684 := AffineClosure.positive t2683 l2683
def t2685 := AffineClosure.negative t2683 l2683
def t2686 := AffineClosure.negative t2678 l2678
def t2687 := AffineClosure.negative t2677 l2677
def t2688 := AffineClosure.negative t2676 l2676
def t2689 := AffineClosure.negative t2673 l2673
def t2690 := AffineClosure.negative t2672 l2672
def t2691 := AffineClosure.negative t2653 l2653
def l2691 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t2692 := AffineClosure.positive t2691 l2691
def l2692 : Linear 13 := ![1,1,-1,1,-1,-1,1,-1,-1,1,1,1,1]
def t2693 := AffineClosure.positive t2692 l2692
def l2693 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,-1,1,-1]
def t2694 := AffineClosure.positive t2693 l2693
def t2695 := AffineClosure.negative t2693 l2693
def t2696 := AffineClosure.negative t2692 l2692
def l2696 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,-1,1,1]
def t2697 := AffineClosure.positive t2696 l2696
def l2697 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t2698 := AffineClosure.positive t2697 l2697
def l2698 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,-1,-1,1]
def t2699 := AffineClosure.positive t2698 l2698
def l2699 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,-1,1,1,-1]
def t2700 := AffineClosure.positive t2699 l2699
def l2700 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t2701 := AffineClosure.positive t2700 l2700
def t2702 := AffineClosure.negative t2700 l2700
def t2703 := AffineClosure.negative t2699 l2699
def t2704 := AffineClosure.negative t2698 l2698
def l2704 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t2705 := AffineClosure.positive t2704 l2704
def t2706 := AffineClosure.negative t2704 l2704
def l2706 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t2707 := AffineClosure.positive t2706 l2706
def l2707 : Linear 13 := ![-1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t2708 := AffineClosure.positive t2707 l2707
def t2709 := AffineClosure.negative t2707 l2707
def l2709 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,-1,-1,1,-1]
def t2710 := AffineClosure.positive t2709 l2709
def l2710 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t2711 := AffineClosure.positive t2710 l2710
def t2712 := AffineClosure.negative t2710 l2710
def t2713 := AffineClosure.negative t2709 l2709
def t2714 := AffineClosure.negative t2706 l2706
def t2715 := AffineClosure.negative t2697 l2697
def l2715 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t2716 := AffineClosure.positive t2715 l2715
def t2717 := AffineClosure.negative t2715 l2715
def l2717 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t2718 := AffineClosure.positive t2717 l2717
def l2718 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t2719 := AffineClosure.positive t2718 l2718
def t2720 := AffineClosure.negative t2718 l2718
def l2720 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t2721 := AffineClosure.positive t2720 l2720
def t2722 := AffineClosure.negative t2720 l2720
def t2723 := AffineClosure.negative t2717 l2717
def t2724 := AffineClosure.negative t2696 l2696
def l2724 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,-1]
def t2725 := AffineClosure.positive t2724 l2724
def t2726 := AffineClosure.negative t2724 l2724
def l2726 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t2727 := AffineClosure.positive t2726 l2726
def t2728 := AffineClosure.negative t2726 l2726
def t2729 := AffineClosure.negative t2691 l2691
def t2730 := AffineClosure.negative t2646 l2646
def l2730 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t2731 := AffineClosure.positive t2730 l2730
def l2731 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,1]
def t2732 := AffineClosure.positive t2731 l2731
def t2733 := AffineClosure.negative t2731 l2731
def l2733 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2734 := AffineClosure.positive t2733 l2733
def t2735 := AffineClosure.negative t2733 l2733
def t2736 := AffineClosure.negative t2730 l2730
def l2736 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t2737 := AffineClosure.positive t2736 l2736
def l2737 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,-1,-1,1]
def t2738 := AffineClosure.positive t2737 l2737
def t2739 := AffineClosure.negative t2737 l2737
def l2739 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t2740 := AffineClosure.positive t2739 l2739
def t2741 := AffineClosure.negative t2739 l2739
def l2741 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,-1,1,1,1,1]
def t2742 := AffineClosure.positive t2741 l2741
def t2743 := AffineClosure.negative t2741 l2741
def t2744 := AffineClosure.negative t2736 l2736
def l2744 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t2745 := AffineClosure.positive t2744 l2744
def t2746 := AffineClosure.negative t2744 l2744
def l2746 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2747 := AffineClosure.positive t2746 l2746
def t2748 := AffineClosure.negative t2746 l2746
def l2748 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t2749 := AffineClosure.positive t2748 l2748
def t2750 := AffineClosure.negative t2748 l2748
def t2751 := AffineClosure.negative t2645 l2645
def l2751 : Linear 13 := ![-1,-1,1,-1,-1,1,1,1,1,-1,1,-1,-1]
def t2752 := AffineClosure.positive t2751 l2751
def l2752 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2753 := AffineClosure.positive t2752 l2752
def l2753 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t2754 := AffineClosure.positive t2753 l2753
def t2755 := AffineClosure.negative t2753 l2753
def t2756 := AffineClosure.negative t2752 l2752
def l2756 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t2757 := AffineClosure.positive t2756 l2756
def t2758 := AffineClosure.negative t2756 l2756
def t2759 := AffineClosure.negative t2751 l2751
def l2759 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2760 := AffineClosure.positive t2759 l2759
def l2760 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t2761 := AffineClosure.positive t2760 l2760
def t2762 := AffineClosure.negative t2760 l2760
def t2763 := AffineClosure.negative t2759 l2759
end W113Vega13.C04

namespace W113Vega13.C04.N2650
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2650
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2650.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x52616b5e03a60169d1150,0x110010000112,[.raw 2 0x35f7fd7 8 0x134020128020c04]⟩,⟨2,0x475c802043958f713ea30,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x8dd22cba7e035a5b4a50,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13302012e020904]⟩,⟨2,0x2bde929698c01288f1190,0x1110010000211,[.raw 2 0x15f7ff5 11 0x13302012b192801261907]⟩,⟨2,0x1e031c27b1be9da8eac70,0x1110001020011,[.raw 2 0x15fdff5 29 0x136020c0419362d34142e2d2c012b2d280820021e021c3a1808145f17]⟩,⟨2,0x33786a4006b473aa5db40,0x110001020011,[.raw 2 0x35fdff5 24 0x13602012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x7a9d5957be5b098d23db0,0x210101011001,[.raw 2 0x3dddd7d 15 0x13502192f012b01263222320c190b]⟩,⟨2,0x7c336b1760e4f19162d90,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x1dbdd213810fd941e6cf0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x8ed2cc8059e0f5ab30a40,0x110001010021,[.raw 2 0x35fddfd 31 0x1360202932f162b0227141f141a0182186e1701f01414136e126e10079d17]⟩,⟨2,0x3488468a9745199ce3ce0,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c020130020c04]⟩,⟨2,0x41f6e18246b1ab7698240,0x100101211000,[.raw 2 0x37ddd7f 17 0x12e0205330a22021d0218021604150f0d]⟩,⟨2,0x1dcef48aa848a6ee05ae0,0x1001010120110,[.raw 2 0x1f777d7 23 0xd2b0129072602ac220a1a3c193c183c0d02c511013502]⟩,⟨2,0x4a47e670859dfabf2d20,0x1201010100110,[.raw 2 0x1f777d7 15 0x192f012b01263222320c190b013502]⟩,⟨2,0xacedd50b5954fe0ee110,0x1101111200,[.raw 2 0x3f5d57f 11 0x12b192801261907013302]⟩,⟨2,0x7e69cffcb26d6cb56cb0,0x1001110101120,[.raw 2 0x1f5775f 31 0x2932f162b0227141f141a0182186e1701f01414136e126e10079d17013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2650.length) := [(0x1ddfab704e143b0fce980,10,42),(0x62c7654c01a109ebdca0,12,17),(0x1e3a87210d300f8b15c10,12,38),(0xc6fe36725a61c7b35f00,13,14),(0x4b9d685f61397852c06a0,13,18),(0xc5ec0bb8ec276821216b0,13,47),(0x10f1f61696a12186b6be50,13,53),(0x1689a04d98b6b849587b2,14,43),(0x6f28eecfe3395abe2918,15,43),(0x82a99831d50c5ecc6cef0,15,46),(0x46e7993eac49a1ee01e00,16,18),(0x4f89aa96df808b3886ae0,16,22),(0xc358f68edf12ca7edb6a,16,43),(0x9425a2ecf926ed96cbdc0,16,45),(0x2263015f5c108e754d7a0,17,46),(0x5fdf31cde11370d2a1e20,18,18),(0x7cb23d309baa4fc7a178,18,43),(0x4054959260a1ca7d5ef90,18,54),(0x5c0e43c073d8d8c495f8,19,43),(0x4dd8a4f70089d7d6e4fc0,19,46),(0x3c472a180c96cbaebb7f0,19,54),(0x39dc5e78e44e1124a1040,20,22),(0x109f9e7b51554847330e0,20,23),(0x10a8d5025f0e569228780,20,39),(0x11cbf52178fc49db04f860,20,47),(0x191fb876e6dec54be0860,21,24),(0x52f068acc5526265a4e60,21,36),(0xba890e8242c0dfca950b0,21,37),(0x265dbf0c71cc6bd33c10,21,42),(0xf0776beaaf57345bf6590,21,52),(0xc61b9ee86265ce9bcbc0,22,22),(0x2d7bf467210a1e05a9440,22,29),(0x7b8bc3d5bd6f635978c0,22,34),(0x27b6ae13e3ba2076b7c80,22,52),(0x2175efa9f8fbcd89ad300,23,24),(0x29d4b050a047de8ce8c40,23,25),(0xfa59fc6faad2fc908f40,23,41),(0x2b6f4e4eb5a1accb5f4e0,24,25),(0x9053b9cb9b939ddf9b30,24,39),(0x1df944817c8a963657610,24,47),(0x396e59c35a49c94a3b3e0,25,25),(0xb99261ec22962c304470,25,43),(0x5ef511f5bda253d2d87c0,26,47),(0x4b63ea5f529ffcbf28e40,26,51),(0xea14e4b21f2ec474ffb0,27,47),(0x1841da8acc4ac5c3c28e40,28,34),(0x272442953fb382af97020,28,35),(0x101a25cd1d9b07f55632e0,28,46),(0x7607f1f675a5194f13f30,28,52),(0xced020a9384a0bbab480,29,39),(0x15af38a6c31da801d06c80,29,47),(0xc3aee6538419d55307f80,29,54),(0x99f8f51e44f82fb4b17c0,31,52),(0x1e5df37ad737aaa0a1ec0,32,32),(0x7f4cc2c79214679660e0,33,47),(0x61a663ba391ffedc6bda0,33,54),(0xbae6be3e4bc2b3959150,35,41),(0x1770d94ed88578d41d230,36,38),(0x118dc81be9967b831ca50,36,39),(0x1c3b8920322e0bc74f590,36,41),(0xa9425bb59825db9c1698,37,39),(0x12f554939ca7dad65748,38,42),(0x17b84ba0933aa37349958,38,46),(0x2c4023d65754654156ac8,38,47),(0x8ad24055599f4d2af8a8,39,40),(0x15610986fdc1623630e3,39,43),(0x31c8904efe1216aa13e20,39,53),(0x1370b58f54a265a2ba78,41,43),(0x7d1ffd46ae9c5c820720,41,45),(0x2a868149706b9f53523b0,41,53),(0x1045dda72d064b39448c,42,43),(0x3fc6470e3629a4d8180a0,43,46),(0x1b2ee077687bd9000de8,43,47),(0x194b1a903fb844db7e0c3,43,51),(0x65bec333a56f2865920f0,46,48),(0x73e15d3eb6161060e6a68,48,48)]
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
theorem conclusion : AffineWireTree.Solves t2650 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2650

namespace W113Vega13.C04.N2651
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2651
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2651.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1f23187d21f1daedd45036,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x4bf161989ac08e053a61c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0xd9f54c92f9f492c2892e0,0x110201011001,[.raw 2 0x35fdd7d 11 0x135021936012b01291907]⟩,⟨2,0xa5ddbda31dfb9435f6dd4,0x110010000112,[.raw 2 0x35f7fd7 8 0x134020128020c04]⟩,⟨2,0x1218d27d3ea866a568fbc4,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0xab94c4a1276060493e418,0x201001010011,[.raw 2 0x3f7ddf5 12 0x1320201360133012e020a08]⟩,⟨2,0x170a1071b332d36f405f26,0x102001010011,[.raw 2 0x37fddf5 8 0x132020136020a04]⟩,⟨2,0x3d4fcf253b5b3e40f8ef8,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c020130020c04]⟩,⟨2,0x26dd342e2411493b07038,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04013002]⟩,⟨2,0xd3b3e22d629b0dea785ae,0x210101011001,[.raw 2 0x3dddd7d 15 0x13502192f012b01263222320c190b]⟩,⟨2,0x3833e6aaed1ab4aae27a2,0x110101021001,[.raw 2 0x35ddf7d 23 0x135020d2b0129072602ac220a1a3c193c183c0d02c511]⟩,⟨2,0x8fa943a719b49edcd5b66,0x112001010011,[.raw 2 0x35fddf5 6 0x13102013602]⟩,⟨2,0xbfb75a6eb7ca172629040,0x1001210100110,[.raw 2 0x1f777d7 11 0x1936012b01291907013502]⟩,⟨2,0x3db2487f8e822f86d699c,0x100101211000,[.raw 2 0x37ddd7f 17 0x12e0205330a22021d0218021604150f0d]⟩,⟨2,0x2222b604a62501ba67634,0x1001101111002,[.raw 2 0x1f5d57f 8 0x128020c04013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2651.length) := [(0x5a2d4d7e1d89eae54d5a6,10,42),(0x21483d04545b8dcdc1f470,12,19),(0x383ee4b72c27cc62d16ec,12,38),(0x54d55510c73488ef1c17a,12,39),(0x29c74314a123aa065c0e0,12,41),(0xcb7940737ba621240f220,13,14),(0x7522c2c89a8cf9c831634,13,18),(0x42a169ff4f4c9fe7b6efde,13,47),(0x739a873ca454edfce31c4,13,54),(0x21a7ed8ebcca355d9613ba,14,51),(0x22a8b13d39cd3ec78c45c6,15,45),(0x1885d0397de0bf29076a7c,15,46),(0x3b2f2117c1f9630ef28bc,16,18),(0x8086ae5ef8dab668c76bc,16,22),(0x82e7632fc333fbbcc7dd8,16,25),(0xc4511d124cee45b9db798,16,45),(0xf79b6278a211ca4180cf4,16,46),(0x1f106b217a6eb0ff8da04,18,43),(0x1df91db4d6cdabbc25b1a6,18,46),(0x337d3a10c64a7f63a327b4,18,50),(0x209344a38119fd2caca020,18,51),(0x85219463be3c89875f8c,19,43),(0x212bf99fa758f44bf4937e,19,46),(0x13659a311a3ad3a8871ad0,20,20),(0xfe76292c6094a7ad8a8f8,20,23),(0x17b86d80f34aab9c238ae,20,39),(0x2a5908d7d1dba3900ba4d8,20,47),(0x42c43a82ad7f8591776c,21,24),(0x2927ed492021c2a77075f0,21,36),(0x39aa09fa15ac5ea15e8c2,21,37),(0x1386204f78a059efc4d7c,21,38),(0x15b0b481530cc45d8d1da,21,42),(0x2156274c2f42980d4c32c,22,26),(0x5a6185a7782b40ec9dd0,22,41),(0x23e65d58fa4bb5e6fcd6c,23,25),(0x2c03882ff02a1dab487ff4,24,25),(0x31b9574a5be322aa4a7a2,24,39),(0x8043f26b913de19d4b62,24,43),(0x5f0105d6c8e845d5cb06c,25,25),(0x347bbb78996ff227eb6e8,25,42),(0x42a1aad83266108f9cc44,26,51),(0x6deeb8d048fcb1ac943d4,28,28),(0x194b3fd6693157a376664,28,34),(0x2a18e146dc3c2d7eaff274,28,35),(0x10c79e6e624dad54de5404,28,46),(0x35bca2d6ea7910183d98,29,29),(0x1c1a7b3ee771f86ba7e2e,29,39),(0x1fe17527abe9005e75bcf0,29,47),(0x1a4040b928bae8ef0f0f2c,31,52),(0x26c7f48618bf24ff4bfb8,32,32),(0x15b80f5dc53a0b45f32c0,32,42),(0x136e4d16d9247f66c6570a,32,46),(0x3396d6dd5619e44abb9424,32,52),(0x7db50214ed8dae26f38d8,33,51),(0x54ed34e9a0285d3d357a0,34,43),(0x23e156fa7b5b369f59422,35,42),(0x24fca73369f9790434d00a,35,48),(0xd003d6c7bd4282812b6e4,36,38),(0x2dc6d80201f3a661e28d0,36,42),(0x1e8787859331eb3a5351,38,39),(0x4152579b61c27ecbafc9f,38,47),(0x1ce272b52ae430a76dc00,38,54),(0x65721daa95090d94913,39,39),(0xbfcbdf55777695aa33a4,39,43),(0x5d6b72950cecee58e99d8,39,53),(0x1017980f36954ca02dc6c,40,41),(0x1b7ad5c1f82dedc9357f,41,43),(0x338b891cee3f7423aa7ec,41,47),(0x966e73326c9ca56872b4d,41,53),(0x4ad9c14d68c8882afe607,41,54),(0x4899fc6e0436427cfaa8,42,43),(0x5275c5e3ee473f8749e71,42,53),(0x36f4a3fe2e6c91793b187,43,46),(0x6b8ccc2d53d26816a3cb4,43,47),(0xbc2b95dfa2c8dd9aae330,43,51),(0x1e7c068f4d95df2461dcf,43,54),(0x223edd1c64eba78d7371e5,46,48)]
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
theorem conclusion : AffineWireTree.Solves t2651 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2651

namespace W113Vega13.C04.N2652
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2652
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2652.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,89088,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x27c85,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x1d695,0x1001010100120,[.raw 2 0x1f777df 10 0x1350201310224020306]⟩,⟨2,19768,0x1001010101120,[.raw 2 0x1f7775f 10 0x1350203040131022404]⟩,⟨2,0x26d89,0x210010000111,[.raw 2 0x3df7fd5 10 0x13402012e020c020906]⟩,⟨2,70764,0x110010000112,[.raw 2 0x35f7fd7 8 0x134020128020c04]⟩,⟨2,63252,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13302012e020904]⟩,⟨2,53511,0x101001010021,[.raw 2 0x377ddfd 12 0x1320201350224020a020308]⟩,⟨2,68263,0x110101010021,[.raw 2 0x35dddfd 10 0x1310224040135020304]⟩,⟨2,66135,0x110101011021,[.raw 2 0x35ddd7d 10 0x1310224020306013502]⟩,⟨2,16059,0x1001101111200,[.raw 2 0x1f5d57f 13 0x12b19280126320c1909013402]⟩,⟨2,45878,0x1010110101120,[.raw 2 0x1dd775f 12 0x1350224020a020308013202]⟩,⟨2,64752,0x100101211001,[.raw 2 0x37ddd7d 12 0x12e012d012c060135020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2652.length) := [(2740,0,0),(7416,0,1),(8946,0,2),(8588,0,3),(8364,0,4),(10556,0,5),(6770,0,6),(5062,0,7),(9975,0,8),(10125,0,9),(8716,0,10),(6678,0,11),(8345,0,12),(3702,1,1),(8238,1,2),(8450,1,3),(8514,1,4),(9012,1,5),(8000,1,6),(7218,1,7),(8711,1,8),(8727,1,9),(8560,1,10),(8108,1,11),(8367,1,12),(4155,2,2),(8230,2,3),(8190,2,4),(7481,2,5),(8491,2,6),(9457,2,7),(7403,2,8),(7355,2,9),(7990,2,10),(8738,2,11),(8439,2,12),(4123,3,3),(8200,3,4),(7990,3,5),(8074,3,6),(8209,3,7),(7824,3,8),(8016,3,9),(0x6efb0a,3,10),(8304,3,11),(8559,3,12),(0x181e91,3,34),(98708,3,39),(14340,3,43),(0x2318eb,3,46),(0x7f16f,3,48),(0x128ee0,3,52),(4053,4,4),(8511,4,5),(7744,4,6),(7588,4,7),(8232,4,8),(8265,4,9),(8044,4,10),(7968,4,11),(8121,4,12),(2988,5,5),(9147,5,6),(10580,5,7),(6749,5,8),(6653,5,9),(7514,5,10),(9236,5,11),(8216,5,12),(3980,6,6),(7332,6,7),(9194,6,8),(9091,6,9),(8574,6,10),(7388,6,11),(7773,6,12),(0x2faa7,6,13),(0x212171,6,36),(0x5735f,6,52),(0xd44a9,6,53),(3112,7,7),(9518,7,8),(9586,7,9),(8848,7,10),(6974,7,11),(8033,7,12),(3615,8,8),(7096,8,9),(7886,8,10),(9304,8,11),(7802,8,12),(3633,9,9),(7890,9,10),(9292,9,11),(8432,9,12),(4035,10,10),(8514,10,11),(7970,10,12),(0xb36ac,10,23),(0x921ea,10,24),(0x128d48,10,29),(0xe52c0,10,31),(0x26ad72,10,36),(0x1ad61,10,38),(0x207f85,10,45),(0x4387d,10,47),(0x1e29c1,10,51),(0xfd283,10,52),(3501,11,11),(8039,11,12),(4941,12,12),(0x2e79d,12,22),(0x9e481,12,32),(11378,12,39),(0x22f351,12,45),(0x24810,12,51),(0xb529a,12,52),(13029,13,29),(0x3210b,13,40),(0x1b73a,13,50),(73029,20,45),(68780,21,36),(0x1fee6,22,24),(64,22,43),(27324,23,36),(2203,23,43),(0x9aefd,24,35),(0x17fc5c,24,36),(0x306e7,24,44),(0x298d4,25,36),(0x58233,27,36),(1799,29,36),(0xcc8df,29,46),(5684,31,43),(0x913e5,32,36),(11223,32,39),(80599,32,46),(0x67155,32,47),(0x245c9,36,36),(10217,36,43),(0x11e5bf,36,44),(0x16e921,36,52),(18841,37,43),(488,38,43),(10531,38,44),(56861,38,46),(1433,39,43),(601,39,45),(7283,43,45),(23059,43,46),(27482,43,51),(11653,43,52),(0x2b3e1,44,45),(0x36a5de,45,46),(0x52c98,45,53),(16667,46,48)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1235,![23,15,-17,3,19,-40,12,17,5,2,-3,-1,2]),(9179,![1,0,0,0,-1,2,0,4,-1,-1,0,-3,0]),(849,![7,3,6,12,1,0,-13,-3,-11,8,-1,-5,40]),(297,![40,-2,-21,-6,18,-38,32,22,-27,-27,-3,40,0]),(378,![33,9,8,9,14,13,-40,-14,-20,-20,-11,-9,-2]),(644,![25,18,-37,3,40,-34,18,-31,20,20,1,1,0]),(991,![36,18,-9,-5,-12,-28,12,40,-24,-24,-13,19,0]),(139,![28,1,-7,15,-1,14,-21,13,8,8,-18,-40,0]),(3358,![21,9,-18,2,9,-40,13,-1,6,6,2,20,0]),(868,![40,2,-1,5,1,5,-18,20,-22,-22,-3,-6,1]),(47544,![0,1,1,-4,1,0,0,-2,-2,-2,0,2,0]),(2755,![1,1,0,-5,-1,0,0,3,1,1,13,-3,-40])]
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
theorem conclusion : AffineWireTree.Solves t2652 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2652

namespace W113Vega13.C04.N2657
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2657
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2657.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x4bf48,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201340133012c06]⟩,⟨2,0x23cb2,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1340133013006012c02]⟩,⟨2,0x2ef3b,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c0201340133013006]⟩,⟨2,51192,0x100101211000,[.raw 2 0x37ddd7f 17 0x12e0205330a22021d0218021604150f0d]⟩,⟨2,0x41582,0x210101011001,[.raw 2 0x3dddd7d 17 0x1380219341933192f012b01263222190d]⟩,⟨2,31121,0x110101021001,[.raw 2 0x35ddf7d 21 0x138020d2b0729012602ac230a1a78183c0d02c50f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2657.length) := [(32795,0,0),(66021,0,1),(65876,0,2),(65358,0,3),(65834,0,4),(65785,0,5),(65112,0,6),(66022,0,7),(65404,0,8),(65299,0,9),(65563,0,10),(65574,0,11),(66711,0,12),(32015,1,1),(64960,1,2),(65894,1,3),(65349,1,4),(66225,1,5),(66421,1,6),(65412,1,7),(65919,1,8),(65922,1,9),(65929,1,10),(66075,1,11),(66001,1,12),(31961,2,2),(66574,2,3),(66820,2,4),(65454,2,5),(65569,2,6),(65964,2,7),(65744,2,8),(65877,2,9),(65771,2,10),(66194,2,11),(65795,2,12),(33133,3,3),(64602,3,4),(65444,3,5),(65599,3,6),(64324,3,7),(65182,3,8),(65901,3,9),(65869,3,10),(66694,3,11),(65379,3,12),(32831,4,4),(65986,4,5),(66117,4,6),(64868,4,7),(65874,4,8),(64999,4,9),(65055,4,10),(64932,4,11),(66015,4,12),(32731,5,5),(65293,5,6),(66080,5,7),(65582,5,8),(65512,5,9),(65548,5,10),(65319,5,11),(65637,5,12),(32889,6,6),(65857,6,7),(66043,6,8),(65563,6,9),(65361,6,10),(65078,6,11),(64888,6,12),(33613,7,7),(65871,7,8),(65928,7,9),(65895,7,10),(64412,7,11),(64911,7,12),(33063,8,8),(65557,8,9),(65361,8,10),(64837,8,11),(64988,8,12),(33039,9,9),(66000,9,10),(65810,9,11),(64911,9,12),(33008,10,10),(65965,10,11),(65344,10,12),(0xe748f,10,20),(0x5cc50,10,22),(0x8c3d48,10,36),(43761,10,39),(0x483841,10,47),(0x11c2c4,10,52),(0x81535,10,55),(33529,11,11),(65901,11,12),(33524,12,12),(0x181de4,12,52),(26440,13,20),(0xb21b0,13,36),(0x54fe9,13,47),(0x770e9,13,52),(0x27260,13,54),(0x58d2a,15,36),(77308,15,52),(7347,16,43),(23868,18,43),(0x2aa8f,20,20),(16295,20,29),(894,20,43),(0x2d906,22,37),(8624,22,41),(38470,22,43),(0x9fcca,23,34),(0x2b9557,24,34),(0xdb166,24,36),(0x1cbbd5,24,47),(0x10d2a6,24,52),(0x61d57,24,54),(0x7c90c,25,34),(0x9a085,25,36),(0x35b8e,25,47),(60011,25,52),(0x7f6bb,29,47),(0x934bb7,34,35),(0x3d03d7,34,36),(15731,34,38),(0x2dba7,34,43),(0x24d7dc,34,46),(0xd815e,34,51),(0x18d073,34,52),(0x111c1b,34,53),(0x6a5e5d,34,56),(0x7a775,35,35),(0x102a4d,35,36),(0x3d5f8a,35,52),(0x2125f2,35,55),(0x1de1c,36,38),(0x25542,36,43),(0x42b591,36,46),(0x322fbf,36,55),(10341,37,39),(0x460c0,37,40),(0xf1c6d,37,45),(0x9f7be,37,46),(599,38,39),(5895,38,54),(15915,39,46),(27546,39,55),(7776,41,55),(8556,41,56),(3455,42,43),(707,43,43),(35520,43,45),(0x1a77e,43,46),(85573,43,47),(0x1998b,43,52),(6668,43,54),(0x17e418,44,47),(0x154613,44,55),(11303,46,46),(0x249cb,46,47),(0x17a24c,46,54),(0x2cd4a,46,55),(0xe0684,47,56),(0x12a500,51,54),(0x86ae6,52,52),(0x15f27a,52,55),(0x22d5f8,52,56),(0x194ce,54,55),(0x48007,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(896,![18,-39,33,-25,-40,22,26,-25,2,1,3,-3,1]),(1050,![29,1,-2,-17,24,4,-11,-15,-7,-26,-16,-8,40]),(398,![2,-1,-4,-31,9,6,11,34,17,-3,-7,-40,-15]),(852,![22,2,4,-9,-26,5,-32,40,-28,10,20,6,14])]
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
theorem conclusion : AffineWireTree.Solves t2657 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2657

namespace W113Vega13.C04.N2658
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2658
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2658.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x400e35c9b0b6f1b0bc0,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1340133013006012c02]⟩,⟨2,0xd81f56c2efa8a2e83e0,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201340133012c06]⟩,⟨2,0x4a80600686dd23ff24,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013402]⟩,⟨2,0x1f68543a9431c29bfe8,0x110210000111,[.raw 2 0x35f7fd5 14 0x138013701350224020a0a013402]⟩,⟨2,0xaa20307833d3f2a892c,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13302013402]⟩,⟨2,0x1fff0795c4e1e7a7180,0x1210010000111,[.raw 2 0x1df7fd5 23 0x1330219381936192f4b2e012b01260a1d141c14186413]⟩,⟨2,0x2bc01e86168957cf9e0,0x110101011021,[.raw 2 0x35ddd7d 12 0x13501340131022408013802]⟩,⟨2,0x37ce1c5387f11755d9c,0x101001010021,[.raw 2 0x377ddfd 14 0x132020138013501340224020a0a]⟩,⟨2,0x2faded2d9fb7c2e60fc,0x1201011000011,[.raw 2 0x1f75ff5 12 0x1340133012f060130020a04]⟩,⟨2,0x1164abe7a0272779c8c,0x210010001111,[.raw 2 0x3df7f55 16 0x135020138013701340133012e020a0c]⟩,⟨2,0x1f37d9c0f5fcc8d09b0,0x110101010021,[.raw 2 0x35dddfd 12 0x13102240401380135013406]⟩,⟨2,0x4e2afed4d4b9f80165c,0x1001010200110,[.raw 2 0x1f77fd7 29 0x138020a3705360a350a2e052d1e2414230220041c02190217280a1e19]⟩,⟨2,0x3caf50f96a323b96498,0x1011010200110,[.raw 2 0x1d77fd7 12 0x138020a040133012e012806]⟩,⟨2,0x80adfb7a6bfe4b1a9a0,0x100101010021,[.raw 2 0x37dddfd 14 0x132022404013801350134020a08]⟩,⟨2,0x1208a7e3236254c7ae0,0x100101211001,[.raw 2 0x37ddd7d 12 0x133012e0128060138020a04]⟩,⟨2,0x12b07062bed4c952a4c,0x110101211001,[.raw 2 0x35ddd7d 29 0xa3705360a350a2e052d1e2414230220041c02190217280a1e19013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2658.length) := [(0x1186451e24a3eece8630,3,13),(0x946db7f87439d49f0f8,10,23),(0x12d605797d2d355cfc0,10,24),(0x1400ae881e6d5c543110,10,27),(0x67967b7dba079cf2256,12,43),(0x84464f976344b12a278,13,13),(0x38c8cc6cefdf7652910,13,23),(0x43ff780082112ce81838,13,36),(0x9be0c1b05a3748ee84,13,50),(0x8a1d92cb94e5e07cd60,13,53),(0x1a9ef35596bf1f40c118,13,55),(0x95e383dc5c43a0c5c00,14,36),(0x355189b7bae5582d9e,16,43),(0x1c285504184d0f0d90,21,38),(0xa60f688ca9e377d0fc,22,22),(0x2231dd3d2809b64a384,23,23),(0x3247e0bc67bdb7231b0,23,25),(0xbf6316b7c7973b894,23,43),(0x43ef5a28b210c576000,23,44),(0x1c065fcce424b5e68158,23,52),(0x2abc2c72de82042fc408,24,36),(0x483ea7959259a42ee24,24,52),(0x12efc7e9243357ed8200,24,54),(0x6bc2e500932a4bd35a,25,43),(0x515c2818aa28ca8d320,25,53),(0x24bbee415143bc723290,27,36),(0x245057392e9b58196cd0,29,36),(0x11f45248c7014a8f4090,29,46),(0xfac94199d579119c4c8,29,50),(0x567af7c1156386f50d0,29,53),(0x70007ee08e1e69f0e98,29,55),(0x75b1254bf6555663c74,30,53),(0x158347cd703f56e7064,31,31),(0x8221f68dfad8c2ef678,32,32),(0xd6691e6c38229fbfb48,32,34),(0x2b0b017850f301b5190,32,35),(0x1c6d2fe03772ebcbd0c,32,37),(0x9b49dd02539c5f8610,32,39),(0x59baf22e4fba878778c,32,44),(0x1c747cfdfe9da7921bd0,33,36),(0x1ee87b4bfcad6fe1ae0,33,47),(0x486ee5785b079b01b90,34,35),(0xb5c669e4431c24572d0,34,45),(0x25d763433cbd0d47ab30,35,45),(0x50f2083f82194c8772c,35,48),(0xd1e4c8c2e4d77596bd0,35,51),(0x6264b5b101e71878120,36,38),(0xb982404ad0438fc80e,36,43),(0xebc27ffb8bb80e781f,37,43),(0x59e2fc3c71d28c44a,38,39),(0x5a2a4da701e33404dc,38,44),(0x2ace58791e321fbe566,38,47),(0x26b816ea71e11ac3eb8,38,54),(0x22f0a58191a90a9f48,39,43),(0x163ef573ba4fc7ae832,41,53),(0x2c8936dd2f0408ed53,43,46),(0x2385bcecf76d811add1,43,47),(0x17df3f94697a31e95a4,43,52),(0x11378c037bfa6258af6,43,54),(0x122ef45469363efb48e,43,56),(0x35cd83f019883a760e0a,44,53),(0xa446221e7b2afa371308,45,46),(0x4b9d57746b0e82d7b008,45,51),(0x1b317d80869b97218366,46,48),(0x739bb88aea247bb6670,46,51),(0x1e2c42a767542a91536a,46,55),(0x2e03cb689e526379570c,47,52),(0x1500e751b22d8807aea2,49,50),(0xfb2ba266638cc0b04b0,49,53),(0x1419f6f1868169b865,50,50),(0xcf7cffb85640be3fd59,51,51),(0x2d2e1d2be2185562278c,51,54),(0x1d983e70872a3bd6cd3c,53,53),(0x943a3234e507f4f106a,53,54),(0x2141f86b788ebcbccd27,54,54),(0xbca0027903a8324f856,54,55)]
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
theorem conclusion : AffineWireTree.Solves t2658 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2658

namespace W113Vega13.C04.N2659
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2659
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2659.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x280a1,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1340133013006012c02]⟩,⟨2,0x1e9cd,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201340133012c06]⟩,⟨2,34321,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,56415,0x1210010000111,[.raw 2 0x1df7fd5 25 0x1330219361934322f4b2e022b022632220a1d141c14187d15]⟩,⟨2,0x30f8e,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13302013402]⟩,⟨2,0x22ea1,0x101001010021,[.raw 2 0x377ddfd 28 0x13202019637012b012901fa24142114170a15461414100a0f02de15]⟩,⟨2,92466,0x1011010101120,[.raw 2 0x1d7775f 27 0x323719361931192c012b0126322314180a1614147d150132022404]⟩,⟨2,82377,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013402]⟩,⟨2,39086,0x1011010200111,[.raw 2 0x1d77fd5 17 0x5330a22021d0218021604150f0d012e02]⟩,⟨2,38271,0x100101010021,[.raw 2 0x37dddfd 27 0x132022404323719361931192c012b0126322314180a1614147d15]⟩,⟨2,24076,0x100101211000,[.raw 2 0x37ddd7f 17 0x12e0205330a22021d0218021604150f0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2659.length) := [(29166,0,0),(57260,0,1),(57081,0,2),(57936,0,3),(58283,0,4),(57951,0,5),(57881,0,6),(58057,0,7),(57933,0,8),(57997,0,9),(57941,0,10),(57859,0,11),(57942,0,12),(29093,1,1),(58099,1,2),(57982,1,3),(57301,1,4),(57965,1,5),(58029,1,6),(58025,1,7),(57957,1,8),(57963,1,9),(57985,1,10),(57925,1,11),(57916,1,12),(29083,2,2),(58002,2,3),(57039,2,4),(58001,2,5),(58069,2,6),(57973,2,7),(57993,2,8),(58056,2,9),(57999,2,10),(58118,2,11),(58066,2,12),(28874,3,3),(57939,3,4),(57735,3,5),(57772,3,6),(57691,3,7),(57772,3,8),(57743,3,9),(57728,3,10),(57797,3,11),(57754,3,12),(29266,4,4),(57795,4,5),(58019,4,6),(58179,4,7),(57852,4,8),(57924,4,9),(58004,4,10),(57781,4,11),(58066,4,12),(28918,5,5),(57694,5,6),(57661,5,7),(57846,5,8),(57798,5,9),(57776,5,10),(57819,5,11),(57642,5,12),(28907,6,6),(57724,6,7),(57702,6,8),(57669,6,9),(57739,6,10),(57763,6,11),(57821,6,12),(28900,7,7),(57720,7,8),(57675,7,9),(57777,7,10),(57574,7,11),(57649,7,12),(28922,8,8),(57796,8,9),(57791,8,10),(57774,8,11),(57633,8,12),(28885,9,9),(57767,9,10),(57714,9,11),(57604,9,12),(28897,10,10),(57728,10,11),(57650,10,12),(0x354cc,10,32),(0x5ca340,10,36),(0x40a80a,10,44),(0x813f2,10,47),(0x1be1de,10,53),(28969,11,11),(57805,11,12),(28973,12,12),(0x1eff9,14,36),(0x1c3eb,21,24),(4852,21,36),(24459,21,52),(0x21726,21,55),(0x19318,22,24),(0x75c20,22,55),(0x354ac,23,36),(0x64139,23,47),(0x5bc92,23,52),(0x19cab,23,54),(0x4355d,24,35),(0x1410b3,24,36),(0x3e1f8,24,40),(0x2cca9,24,54),(63141,25,29),(9339,25,54),(0x8b2d4,27,36),(0x4b7c5,29,40),(1429,29,43),(0x2facb,29,45),(0x23366,29,47),(0x50ab8,29,50),(0x31bf5,29,53),(0x2b85e,31,55),(6220,32,32),(0x53659,32,34),(0x45553,32,36),(14574,32,39),(0x51ef0,32,46),(0x2ad09,32,54),(4608,34,43),(0x181745,34,45),(0xbb12d,34,53),(5007,36,43),(0x2f51d7,36,44),(0x19cd44,36,45),(0x1e32a7,36,51),(0x52e54,36,53),(20086,37,43),(0x24f2b,37,53),(33139,38,55),(3881,39,43),(861,39,55),(0x3c8b7,40,44),(98236,40,47),(14973,40,52),(0x348de,40,55),(8408,43,44),(39223,43,46),(12912,43,47),(42504,43,51),(7108,43,54),(0x1ed8b9,44,53),(0x183516,45,46),(0x53b83,45,47),(0xe2ff4,45,51),(0xa8cbc,45,52),(0x566bd,45,54),(0x2296d6,45,55),(0x1903f,46,53),(33541,46,54),(0xe9d63,47,52),(0x2abf1,47,54),(0xf7097,47,55),(0x114388,50,51),(0x5404c,51,53),(0xb1654,51,54),(0x3e231,52,55),(0x4b188,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1159,![6,12,-8,-3,40,-18,7,17,-10,-12,5,-22,1]),(42206,![1,0,-1,-1,3,2,-4,-3,-2,-2,0,3,0]),(76481,![1,1,-1,-1,0,1,-2,1,2,2,1,-2,-4]),(103,![13,8,-10,-6,-4,14,-18,11,16,15,12,-20,-40]),(13074,![4,2,-2,2,-1,1,-1,-1,-1,1,-4,-2,3])]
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
theorem conclusion : AffineWireTree.Solves t2659 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2659

namespace W113Vega13.C04.N2663
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2663
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2663.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1a4f7a24e1b60140b4b162,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013402]⟩,⟨2,0x792403b15d53b7cef202e,0x1210010000111,[.raw 2 0x1df7fd5 30 0x13302323932340196324b2f01af2e022b06270126501c46180a1103a917]⟩,⟨2,0x2997d7d88a35812c66d0d0,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x3c328eb3c46aa6ecf3674,0x110210000111,[.raw 2 0x35f7fd5 23 0x19391938193719361933192f012b012a32243213013402]⟩,⟨2,0x2fa440bd9d31624d163eec,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201340133012c06]⟩,⟨2,0x204713ad8aa0180a15822,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1340133013006012c02]⟩,⟨2,0x2879f41750d77ee9d3156,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13402013302]⟩,⟨2,0x11d39b76bf66acecf94b7c,0x1120111000,[.raw 2 0x3f5f57f 16 0x139013701360134012f0a0133020604]⟩,⟨2,0x24b7fedd3bc68f02dc34e8,0x1000120111100,[.raw 2 0x1fdf55f 14 0x137013601340133012e0a012c02]⟩,⟨2,0x1ee2aab04118bdfbeb54e6,0x110020001111,[.raw 2 0x35fff55 12 0x13502013602340133012c08]⟩,⟨2,0x13c67554b99c9107cf089a,0x200101111000,[.raw 2 0x3fdd57f 8 0x12e020133020904]⟩,⟨2,0x1aa49f0f5ce4f42fd2a46,0x100101211000,[.raw 2 0x37ddd7f 17 0x12e0205330a22021d0218021604150f0d]⟩,⟨2,0x139ce4f4c9d4e74e53e400,0x101001010021,[.raw 2 0x377ddfd 35 0x1320201963901e137323632341933042b0727022603f424642328190a160a1502931b]⟩,⟨2,0x584c67eefde112baad28a,0x1111001020011,[.raw 2 0x157dff5 14 0x134013301310601370136012e06]⟩,⟨2,0x5a47e59beb988887bee44,0x1011010101120,[.raw 2 0x1d7775f 25 0x19393237193632341933192c012b0127322332130132022404]⟩,⟨2,0x19729b21627f2aac0f68,0x1111001021011,[.raw 2 0x157df75 12 0x13502340133013108013602]⟩,⟨2,0x7a6324366cad00e4d648e,0x100121110000,[.raw 2 0x37dd5ff 14 0x13601340133012e012c0a013702]⟩,⟨2,0x77aeee1d8e0ae36816be,0x1001011020111,[.raw 2 0x1f75fd5 16 0x137013601340133013202060c013902]⟩,⟨2,0x1bf671cde14f9a877ff248,0x110100121000,[.raw 2 0x35df77f 16 0x139020137013601340133013202060c]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2663.length) := [(0x682231ec267c47df770534,13,50),(0x228e5179c7150bf95661e,13,52),(0x486f6860f926fea4659d86,13,55),(0x2221fb913453cae5b7545e,14,47),(0xadbb3ea2849590240cb5c,14,52),(0x4e40bfbe10fe10b99b178,15,43),(0x3fe680fc24138d710f62e6,16,45),(0x1091678a83752c276b3b10,16,53),(0x19a0f68adc724267a4da6,17,43),(0x1eeb44cf58da888962ed4c,18,45),(0x1c4936f183f98bd54374fe,18,46),(0x3ae5f2e358feeaea7608b2,18,50),(0x2a0a5265428067a875f26,19,43),(0x745b570682c0e7cd163fc,19,52),(0x4c50d1f7593a127c6ab34,20,21),(0x48b7ac79336f6e5b566ebc,20,40),(0x2eccf5c2a5a988588cdba4,20,54),(0x3ec17b6b9246c17bdcc9ac,21,47),(0x37a34cf5b47f5db7912f2e,21,54),(0x416725258f121c60fc40c,22,22),(0xe7fea587d4a00bf06d7c4,22,45),(0x6b34ca71e1229cf2a5284,23,23),(0x35599e372b3c6d7b07ce20,23,25),(0xcfa2dab757b58201f96ba,23,45),(0x461fecb8c3639095b15640,23,54),(0x17bca546c29f16e021ea8,24,43),(0x2f7b96a948f75c4b6831a2,24,52),(0x169433362376aa716c88,25,29),(0x4c454e6048c1a5bb00298,25,43),(0x26e5fdf951b0955d685e36,25,52),(0x25baa5fa020f01f2bc20a2,25,54),(0x26843ef6fdab2e29a64bb4,25,57),(0x7fc91e2286fb75ae98d91c,26,36),(0xe676a2c6a8d1eabecca8e,26,52),(0x51168206b424ab6ba50516,26,55),(0x7653adafead40ee4b38d94,26,57),(0x42d21073eb5fa423c0b114,27,36),(0x176e5d55b061240025b016,27,57),(0x218e153aa382d935f2dc74,28,36),(0x15f7ad60b62e4ef77047e8,28,47),(0xaddc6573a9e2492abf7e18,28,57),(0x33662090e733040c1aa8cc,29,46),(0xc435bc815ab93382c7586,29,47),(0xc1265a70f0edc7612566,30,43),(0x9c3ebe13cfda8923d0120,31,31),(0xdfe88c149a1cb3eddb698,31,54),(0x1d89f707b06f9017d71910,31,55),(0x84af173f349ea8e3d802e,32,39),(0x32cc3cb7eb2eb01f507fb2,32,47),(0x17d54afcf0edbfee188334,32,57),(0x30910b2e2fe2847a66bb7c,33,36),(0x3d788e986b29514ec2da7e,33,57),(0x11e28e1e72dc66d0b3008e,36,38),(0x1bcab4ff88f215f5e2b19a,36,41),(0xe5c67988915dc0de30bfa,38,52),(0x2669bfe658f4d720433c,38,55),(0xfbf50521f101feec732,39,43),(0xe0dfb8378df23b93732bc,39,55),(0xd6b2d413cfe757ebe7808,40,41),(0x6626097681a6e5f178f7,41,43),(0x188430857f90857a7de85,41,52),(0x68fc2162636d9364f1192,41,55),(0x74d4734ee915b53f1acf8,41,57),(0x9393e0e3e483a165e184,42,43),(0x2228e298686aef5658cf8,42,47),(0x6c55c345f2b6161c7408a,42,55),(0x2abb4bdaa3fa9a94cb14,43,43),(0x6f976a12bd1f27068a06f,43,47),(0xc0dfa644e54bb85475a0c,43,48),(0xaf3761d75ecbd8d266cb,43,54),(0xe2bfaf9765d20b1ea3f476,45,46),(0x774042e65215ee0dab6465,52,54),(0x1060748bbdc0e35e5c5033d,54,57)]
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
theorem conclusion : AffineWireTree.Solves t2663 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2663

namespace W113Vega13.C04.N2666
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2666
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2666.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x8614cc8fde69c69f19ac62,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013402]⟩,⟨2,0xcd02d2647fc1a572495cf4,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13302013402]⟩,⟨2,0x14ea9f9ebd5a01cc1f0c17e,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13302012e020904]⟩,⟨2,0x1c7ab8b4ba674213745f844,0x1110020000111,[.raw 2 0x15fffd5 12 0x1330201360134012c020308]⟩,⟨2,0x91ace20683673be66506b14,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x1a184bbedfbe20c81dd0648,0x100100111200,[.raw 2 0x37df57f 8 0x130020139020a04]⟩,⟨2,0x11a38fef63c0ba46ae0f408,0x111021000011,[.raw 2 0x357dff5 10 0x12c020136020c020306]⟩,⟨2,0x1269c1bf1fea076b5931ee8,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13402013302]⟩,⟨2,0x250473176f156b340bdfc4a,0x1000120111100,[.raw 2 0x1fdf55f 10 0x136020c020306012c02]⟩,⟨2,0x3d5ca25cf2d28670cd96186,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x204c0358b6be2b7aea512de,0x110101000120,[.raw 2 0x35ddfdf 21 0x13a020a3b053714220219021802170214020d0f11]⟩,⟨2,0x4b284b240db825db93c3b4e,0x100101211000,[.raw 2 0x37ddd7f 17 0x12e0205330a22021d0218021604150f0d]⟩,⟨2,0x4c4d6988bd1b0df1f2a3b1e,0x101001020011,[.raw 2 0x377dff5 12 0x132020136020c020a020308]⟩,⟨2,0x6911f48d299116c4329d084,0x111001020011,[.raw 2 0x357dff5 10 0x131020136020c020306]⟩,⟨2,0x27c6466fe2c9f2b66f5afe6,0x1101001020011,[.raw 2 0x177dff5 12 0x132020c040136020a020306]⟩,⟨2,0xa737cb6e9cf781a7ab2120,0x1011101211000,[.raw 2 0x1d5dd7f 27 0x134020a04193619351933322f192e192d012b012a322332224b15]⟩,⟨2,0x361e9ae163b6f2e27e6a772,0x110100111200,[.raw 2 0x35df57f 8 0x130020a04013902]⟩,⟨2,0xb3758643fa450fe5100cde,0x1000110121100,[.raw 2 0x1fd775f 10 0x136020c020306013102]⟩,⟨2,0x479f82a7b41ff5f81337aa,0x1100001011021,[.raw 2 0x17fdd7d 25 0x13b020c040a3a0f3605340a2c0a22021d041604140a091413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2666.length) := [(0x1de1eab681e15cf5043e91e4,10,28),(0x30a2ea8f0843348f4d9fbe2,10,42),(0x3c39117afff9070a79ee27a,12,43),(0x682654047be3faba0e13cf4,13,36),(0x44c0a8f8a6ceed5baf7415c,13,47),(0x21c1c758e4fcd1e21ab1c98,14,36),(0x9a74b5b917ac5ffd4c4934,14,55),(0x7e5db68d199268fad632dce,15,53),(0x37b2a3816efa564b632191c,15,54),(0xba3a211b45fbeb9cc99a956,16,45),(0x41f29efcc1f2ef746c9ec96,16,56),(0x404ce5058e2be9a73a1e508,16,59),(0xd07d9fbfde5b83ed6bb57c4,18,36),(0x88e27ab8b7d7fb1aa8078a,18,43),(0x2a69937e5ff37a2f82cb154,18,45),(0x9d1906226fe05345f570af4,18,59),(0xa1e28b1ce140d274d41574c,19,59),(0x3bed70acbcde2437f8df5f8,20,21),(0x1357d5bf30cb334372b1a7a8,20,40),(0x4aa3f8226c7e55a569c9f1a,20,44),(0xd2afe72cc95ed244f1ce32,20,47),(0x8155b74ef7f908a776eaf5c,20,49),(0xb5e0051254f705ba83a95aa,21,47),(0x6899760cef5054f1630e9f2,21,55),(0x75bf54f35615bbd27a1328,22,22),(0x734bd6a551963d1f9c65ee8,22,29),(0x1c02aef26a2e70c5e7e5544,23,24),(0xf9a87238dc24ae3d9115e84,24,45),(0x104252a8a1ef61c4616982c6,24,52),(0x1442b5918c31b6dae44ee72,25,52),(0x8693c1b78009fa8a35ace4,25,55),(0x754c6330715d59e215f47c,26,36),(0x9314a6b21ecbbd458f71c78,27,36),(0x15e8a8911864906aca94654,28,29),(0x34f6ecb06054d84009073b0,28,34),(0x422c935a9a5036e425480bc,28,36),(0xb3e34c364d1f2d1384925cc,28,46),(0x5084697be1c321b6f197c38,28,59),(0xe76a16f85b7d8bf3f443cc,29,29),(0x39acc58058abc8aa446642,29,41),(0x1454b403c7e147b2ae24de3a,29,58),(0xf7adc678d1d17b2bf04f766,29,59),(0x249b5cb2ddc00885c3c6d86,30,56),(0x25de1f57a62544886b570f2,31,47),(0x332bf808dfebb516d470c8a,31,53),(0x3b053e4b16bc466fb386b40,31,55),(0x8ae6b72f773bcb435e38b8,32,34),(0xbf070646e6606ba3265e9e0,32,46),(0x6396060efaf7eae6c82684,33,47),(0x1b4e338053076439065a260,33,53),(0xca19febb95a32dca9b4c19c,33,59),(0x5f0910a03caebffac233da2,34,43),(0x37a4315024606b460b8c368,36,38),(0x4cd481a7f30e221d34ed994,36,42),(0xaaaaff5e25c1ad42d2843c,38,54),(0x63f51370edbb58e98ec8d5,38,55),(0x297c46d80f254408050332d,38,58),(0x1a0bd3adcaabbfc416c79f,39,43),(0x979409ac15fb013daa490d,39,55),(0x4189c7b1764a5e551a5a41,39,57),(0x24a1a2aaad2c4a169755e3,39,58),(0x7dceb7bb50a6ee33762239,39,59),(0x2dfba0b9ff4ff07fdc98b96,40,41),(0x39b9a1fbcfddd80c97f3ab,41,45),(0xeffcf51e3490e61174fa5f,41,59),(0x1c17b38e474918879e2d42b,43,47),(0x1e5ffef9af260e805f591ac,43,51),(0x21fccb95cd78e1eea0a2436,43,58),(0x2079720ac5e2d8daf6d54882,47,52),(0xd57f811defae9e2cb75c87c,47,58),(0x13f6ec22959dc017c7772f86,52,57),(0xbef5f57f1f226c2a86e537a,53,53),(0x4e377b589ed703464918580,59,59)]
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
theorem conclusion : AffineWireTree.Solves t2666 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2666

namespace W113Vega13.C04.N2668
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2668
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2668.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x48eea9a4b5d47fa3ef110454,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x26f65324cc3f45bbefbe2350,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13302013402]⟩,⟨2,0x6deaae32a349e08f79247344,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x4355a58f664dea580a7ab326,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1370136012e020c08012c02]⟩,⟨2,0x2107e7c984ae13b82d11bc0e,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013402]⟩,⟨2,0x2a60f0bade29a116204da290,0x210010001111,[.raw 2 0x3df7f55 12 0x13502013b0132012e020c08]⟩,⟨2,0x22dc53b2d55c7a44fe258b96,0x1011010200110,[.raw 2 0x1d77fd7 14 0x13c013b0132060133012e012806]⟩,⟨2,0x1310b7a3fba4ef450e08ca84,0x110020001111,[.raw 2 0x35fff55 12 0x1350201360134012c020c08]⟩,⟨2,0x30b17690750628a58d26abc8,0x100100111200,[.raw 2 0x37df57f 8 0x130020139020a04]⟩,⟨2,0x828a3cb398e8aeca833ae5a,0x1000110121100,[.raw 2 0x1fd775f 12 0x1370136012e020c08013102]⟩,⟨2,0x19c85231300ebd906fd400c4,0x1210110101100,[.raw 2 0x1dd775f 12 0x13b01370133022e08013202]⟩,⟨2,0x1e24c6e8e36eb0f4db4ab9e,0x1010110101120,[.raw 2 0x1dd775f 28 0x1963c012b012901fa24142114170a15461414100a0f02de15013202]⟩,⟨2,0x3430197baf67f4fd1acdcc98,0x1001010200111,[.raw 2 0x1f77fd5 29 0x143b0a33192f0f2d012b0a230a2206190218061604122d17012e020a04]⟩,⟨2,0x64fb7745f0d3fffd832ac02,0x1001011000211,[.raw 2 0x1f75ff5 8 0x139020130020a04]⟩,⟨2,0x4f88dbb1a8691be521841e1e,0x101001010021,[.raw 2 0x377ddfd 28 0x1320201963c012b012901fa24142114170a15461414100a0f02de15]⟩,⟨2,0x7480f104feac43f848dd64c,0x1101001020011,[.raw 2 0x177dff5 12 0x132020c04013c0138013606]⟩,⟨2,0x225857af581ac77917dfbe38,0x1111001020011,[.raw 2 0x157dff5 12 0x131020c0401370136012e06]⟩,⟨2,0x86b6ba61880809622e681ae,0x100101011021,[.raw 2 0x37ddd7d 16 0x1370132012e022408013c013b013206]⟩,⟨2,0x135e5f1bdeae9e93322461a6,0x1010010101120,[.raw 2 0x1df775f 24 0x13c023732192f012b32240c1f201d16180c130a12018713]⟩,⟨2,0x1c17a1242cc7de2c32f6da4,0x1010010201110,[.raw 2 0x1df7f57 29 0x13c020f3b0f3a233605330f32192f0a2d1e23081d0a1c021514124619]⟩,⟨2,0x3a34302441d35f6f7d15d82,0x1002101111000,[.raw 2 0x1fdd57f 10 0x13402013b0135013206]⟩,⟨2,0x264842e8c4f49f517b7addce,0x201001010011,[.raw 2 0x3f7ddf5 12 0x13202013b01370133022e08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2668.length) := [(0x7b1a4925c3ebe489727cf3dc,12,43),(0x1f85e818b6cfcb3204188fc,13,23),(0xcdfd6772f84175939e3e5df0,13,55),(0x20efca9f7648539cefc6da86,14,55),(0x12d30587088d14f81cb66170a,16,45),(0x571e9fcb37d2e2e8d785d3cc,17,52),(0x49aea488aa1fbc44e7c72702,18,45),(0xc92a1cc793a3eacc6478f2aa,18,50),(0x3feaeb75271de6df7f08fb40,20,35),(0xc23c92634a70a4250549b00a,20,40),(0x10cf1670df83799dedcce420,20,44),(0x490d4cc8005af02fb341800e,20,54),(0xcc43634d120c5c8714691758,21,47),(0x201fff595156b06f899d57a8,21,54),(0x197836fdb41c808898608faa,21,59),(0x100ec5f5b9622e877d029dbae,22,60),(0x5010c4cac66823b99cfc79b4,23,23),(0x88364be151918189e4cdbc2,24,40),(0x84df5092ab314c4071f89ad6,24,52),(0x1489811d86e9f24bceaf779c,25,29),(0x2aefba658346177ca7aa913e,25,45),(0x7987df36d2b2efb42568d0ec,25,52),(0x102c5ca3e0d076bd38b04dfc,25,55),(0x17fffbd14c60864c216402168,26,36),(0x4163a8d23aa906bb694de82c,26,60),(0x24ac1868a3bc3ae38295b95e,27,58),(0xbbf8c9e1c6982454e09890ae,27,60),(0x11c682566598de185e4f1240,28,36),(0x107b688c88347483099ca520,28,54),(0x46398f476982cd509cfba9f8,29,29),(0x3d22fd6b28914019dc91c662,29,44),(0x1ed9f4e286de4e97a20a0a92,29,47),(0x66a5abb4727001f30c63d044,31,53),(0x497cdeb0ebe74ea9437f330c,31,55),(0xaebc47d81a4a701307b10a,32,39),(0xffdd211391d489504e5c646c,32,46),(0x8438b5d6d7fd74ea69dcedf2,32,53),(0x264fab4aa7de9bc977b7fe52,32,54),(0x1a15be0f156aad27d4e03794,32,59),(0x476ab46da50349c3aa462dd0,33,36),(0x1a381d45174281fb2875e14a,33,47),(0x2240ea9a2c209bac667dbdaa,33,53),(0x3979a69869549d9528edd7b6,34,43),(0x1cb87ce4ca719c5ec1c9bbdc,36,38),(0x35c8d93146e04dae1617877e,36,42),(0x1a7fbfd45f2bfec2bd33b0c,38,40),(0x11d79c8a4c52bfa21ed6e5a5,38,46),(0x133f2faa69d1292834ad8521,38,58),(0x25b9a29ace4f40b1aeaa9431,38,60),(0x78210d93f50506d39e2f541,39,40),(0x8626425fa726685971f5f97,39,53),(0x1db1c276dbf4168c8c12ad33,39,55),(0xce602bd2c582aa2ed6c392c,39,57),(0x168c467033979503dd03567f,39,58),(0xc2c506af6b98c08e51e0e01,40,41),(0x17913203253d1c8ebe560cd14,40,59),(0x3fcaf50961ac50677f03c7f,41,45),(0x14f89ed86ba8d05bb1b7c831,41,53),(0x9ff6703b2f75f1d705b931f,42,58),(0x1280d71c3e6002115531d520,42,60),(0x20f1f32c98cb44faf61de5,43,43),(0x1c3e8647088d624a23514ec8,43,47),(0x857f27bef221618af5eb1af,43,52),(0x14938139a4e3546382f0d41f,43,58),(0x455d8f51927571f848fa175,43,59),(0x1a1fec1041a9f92356880ab,43,60),(0x2b499006f6cdbc24c6626688,45,46),(0x80e396f4f9ee353d696f8ba5,45,47),(0xf087bb71cf994c3d5cdb8554,47,55),(0x4fb7ec6b8477ddb44b79660f,54,60)]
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
theorem conclusion : AffineWireTree.Solves t2668 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2668

namespace W113Vega13.C04.N2669
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2669
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2669.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xa42e65f,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x13e095c,0x100100111200,[.raw 2 0x37df57f 8 0x130020139020a04]⟩,⟨2,0x3fec006,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13302012e020904]⟩,⟨2,0xc0aba2d,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13302013402]⟩,⟨2,0x7bc0f44,0x110101000210,[.raw 2 0x35ddff7 16 0x13a02013c02370136012e0223020c0c]⟩,⟨2,0x56d8861,0x1210110101100,[.raw 2 0x1dd775f 12 0x13b01370133022e08013202]⟩,⟨2,0x3308831,0x101001020011,[.raw 2 0x377dff5 14 0x1320201370136012e020c020a0a]⟩,⟨2,0x4800c07,0x111001020011,[.raw 2 0x357dff5 12 0x1310201370136012e020c08]⟩,⟨2,0x3f37e2,0x1201101110000,[.raw 2 0x1f5d5ff 12 0x13b0132012e020c08013502]⟩,⟨2,0x5a3a3ff,0x1001201111000,[.raw 2 0x1f7d57f 36 0x1340202de3c643b02c53605ee3502de33322f022b0c2a06d224322201961d781408e519]⟩,⟨2,0x452664,0x1011011000211,[.raw 2 0x1d75ff5 8 0x139020a04013002]⟩,⟨2,0xb7ac6f,0x100101211000,[.raw 2 0x37ddd7f 36 0x12e02193c01af3b32367d33019631322d032b032a0529019622281a018c16501505bc1b]⟩,⟨2,0x446c340,0x102001010011,[.raw 2 0x37fddf5 10 0x13202013b0137012e06]⟩,⟨2,0xfc242,0x1010010101112,[.raw 2 0x1df7757 10 0x1370224022306013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2669.length) := [(0x3c127,0,0),(0x77e5f,0,1),(0x77774,0,2),(0x77c3c,0,3),(0x77df2,0,4),(0x77b86,0,5),(0x77b6e,0,6),(0x77ca0,0,7),(0x779bc,0,8),(0x77e93,0,9),(0x77ba9,0,10),(0x77bec,0,11),(0x778f3,0,12),(0x3bf81,1,1),(0x77aba,1,2),(0x77b4e,1,3),(0x77cba,1,4),(0x778e3,1,5),(0x77f52,1,6),(0x77943,1,7),(0x77d96,1,8),(0x779e5,1,9),(0x77b9d,1,10),(0x77c20,1,11),(0x77d9e,1,12),(0x3c075,2,2),(0x77b0c,2,3),(0x77b2e,2,4),(0x77b8d,2,5),(0x77c2f,2,6),(0x77bcf,2,7),(0x77d5e,2,8),(0x77879,2,9),(0x77bb7,2,10),(0x77b18,2,11),(0x77e18,2,12),(0x3be55,3,3),(0x77bf8,3,4),(0x77ca1,3,5),(0x77bf9,3,6),(0x77c9d,3,7),(0x77c3f,3,8),(0x77c72,3,9),(0x77c6d,3,10),(0x77c64,3,11),(0x77c42,3,12),(0x3be2d,4,4),(0x77c69,4,5),(0x77b17,4,6),(0x77e0d,4,7),(0x779ea,4,8),(0x77d58,4,9),(0x77ba6,4,10),(0x77ba4,4,11),(0x77a32,4,12),(0x3bf10,5,5),(0x77a6e,5,6),(0x77e6b,5,7),(0x77b58,5,8),(0x77d3a,5,9),(0x77c57,5,10),(0x77be7,5,11),(0x77b64,5,12),(0x3bf11,6,6),(0x7782d,6,7),(0x77d19,6,8),(0x77b1c,6,9),(0x22250fed,6,10),(0x77d8f,6,11),(0x77ef6,6,12),(0x3bdfb,7,7),(0x77aef,7,8),(0x77dc9,7,9),(0x77c66,7,10),(0x77c0b,7,11),(0x77a87,7,12),(0x3bfa7,8,8),(0x77ad6,8,9),(0x77c5f,8,10),(0x77b6d,8,11),(0x77d00,8,12),(0x3c066,9,9),(0x77c42,9,10),(0x77b81,9,11),(0x77776,9,12),(0x3be3b,10,10),(0x77c72,10,11),(0x77c1d,10,12),(0x2c1545ae,10,13),(0xc1d20b4,10,31),(0x15f51d26,10,46),(0x99d75603,10,47),(0xcbb00512,10,53),(0xac324687,10,54),(0x88099d11,10,56),(0xff6191d,10,57),(0xb1d51fe6,10,58),(0x3bee4,11,11),(0x77e78,11,12),(0x3c1c4,12,12),(0x29a8a13,12,43),(0x1e626e19,12,53),(0x192aa75,13,22),(0xf049a8d,13,58),(0xf0c3034,16,40),(0x73a2a9b,20,32),(0x515bab61,20,35),(0x29702f,20,40),(0x208743c2,20,45),(0x128dc2f7,20,55),(0x2352f14,20,57),(0x15122752,22,54),(0x845cd47,23,36),(0x2ca46d0,24,35),(0x221c685f,29,35),(0x1529373d,29,40),(0xce99a0e,29,47),(0x17af477f,29,53),(0x9e24566,29,58),(0x1d73e521,32,34),(0x15006490,32,36),(0xa07cb17,32,46),(0x17d3ea92,34,45),(0x1f95dae0,34,53),(0xde926d3,35,36),(0x228c283b,35,46),(0x63ae46df,35,53),(0x1dbde62,36,38),(0x5e038037,36,44),(0x4461938e,36,47),(0x83f6e099,36,52),(0x7e13ea18,36,53),(0x16944d12,36,54),(0x36f6361,36,55),(0x6872ff96,36,59),(0xd108c,39,43),(0x2d70ff2f,40,46),(0x352a204,43,46),(0x380df2f,43,47),(0x18fdbef,43,52),(0x2f40181,43,53),(0xa9b9c7,43,58),(0x286e296,43,59),(0x11c14d9,43,60),(0x1d9e12a9,44,52),(0x57e27d45,44,55),(0x1ea250af,45,46),(0x928eac5,46,49),(0x93a182dd,46,53),(0xb0bbee,46,54),(0x37ccd740,46,57),(0x24636ab0,46,60),(0x1a093814,47,55),(0x8a08201e,51,53),(0x1164506e,52,54),(0x41736a94,52,55),(0x18c4cbf7,53,58),(0x169877c1,54,55),(0x5f8902c,54,58),(0x51fce0b1,55,55),(0x189f273a,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x170400,![19,17,-4,0,19,-1,-16,-40,-10,-1,0,12,13]),(0x4fdba,![26,16,-23,1,1,-6,-1,-4,23,19,0,-22,-40]),(0xa7779,![37,-23,-23,15,20,12,-29,31,27,-40,0,-9,26]),(0x8660e,![40,36,-31,2,14,-17,18,-36,-9,-7,0,22,29]),(0x891f1,![1,-22,10,0,19,25,-23,5,-26,-28,0,12,40]),(0x803f1,![40,-24,-36,4,27,14,-21,18,-27,34,0,0,-34])]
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
theorem conclusion : AffineWireTree.Solves t2669 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2669

namespace W113Vega13.C04.N2670
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2670
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2670.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x14b6652f2c5fe3b4f504,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x70357da60005f2d4bc0c,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x8bb22d58c7df21fc81f4,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x760e70b708dddcdb988,0x1000120111100,[.raw 2 0x1fdf55f 13 0x193a012b012632241909012c02]⟩,⟨2,0x186d0db3db67c27e90a4,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13302012e020904]⟩,⟨2,0x25ef8e3c99c59c799164,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13402013302]⟩,⟨2,0x94a1867690d58b4132bc,0x100100111200,[.raw 2 0x37df57f 8 0x130020139020a04]⟩,⟨2,0x13a152a1687e330abe60,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13402013502]⟩,⟨2,0x9a40d7575344a190f810,0x1001010101120,[.raw 2 0x1f7775f 13 0x193a012b012719070131022404]⟩,⟨2,0x4b39294cef5afd0c95f8,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013402]⟩,⟨2,0x1387537a7a02cee62608,0x1000110121100,[.raw 2 0x1fd775f 13 0x193a012b012632241909013102]⟩,⟨2,0x73b240591de3570919c,0x1001020111001,[.raw 2 0x1f7f57d 13 0x13a02192c012b012632241909]⟩,⟨2,0x2bdecfa6ad4e57da2a54,0x110101020110,[.raw 2 0x35ddfd7 23 0xd2b0129072602ac240a213c203c1d3c0d02c511013a02]⟩,⟨2,0x36e25b9c0125f24aec94,0x110121000110,[.raw 2 0x35ddfd7 13 0x192c012b012632241909013a02]⟩,⟨2,0x23b05793d07537119e78,0x101001020011,[.raw 2 0x377dff5 15 0x13202193a012b01263224320a190b]⟩,⟨2,0x710a3650a4d003676e50,0x111001020011,[.raw 2 0x357dff5 13 0x13102193a012b012632241909]⟩,⟨2,0x3e64e0d04f085a6d9fb0,0x101001010021,[.raw 2 0x377ddfd 15 0x13202193a012b01273224320a190b]⟩,⟨2,0x53c00fbb418e11deb4c,0x1010110121100,[.raw 2 0x1dd775f 15 0x193a012b01263224320a190b013202]⟩,⟨2,0x48563e728b22998c30c,0x200101111000,[.raw 2 0x3fdd57f 8 0x12e020133020904]⟩,⟨2,0xd1a0f937e7065cd977c,0x100101211000,[.raw 2 0x37ddd7f 17 0x12e0205330a22021d0218021604150f0d]⟩,⟨2,0x119bdd8ddf591b973b34,0x100101112000,[.raw 2 0x37dd5ff 6 0x12e02013702]⟩,⟨2,0xa2313ff922428bd57e4,0x110101010021,[.raw 2 0x35dddfd 13 0x131022404193a012b01271907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2670.length) := [(0x48dd0cd922bfbad751c40,10,28),(0x59eee24d4c537b99e1b40,10,47),(0xb28076dcb9357abd8338,13,36),(0x17fc3af8405eace548184,13,46),(0x11042967d5f9524d0fedc,13,56),(0x16bf7418b8e5e45fc96b8,14,36),(0x24df32f08167d42bf8d8,15,46),(0x33531951f50b9dd815a0,16,32),(0x1d54949d90bca15bb160,16,45),(0x1501a38278ebfe8e4758,16,52),(0x69443f46c759dc063b88,18,36),(0x1b338b2e5b9bf1bad3c,18,43),(0x9d93aaac4bffd7ec620,20,32),(0xf203f51b0a9466c31368,20,35),(0x125ad67c51c4ccdc779dc,20,40),(0x37184c9173c2afaf5b78,20,57),(0x873d038e8ecb34a865d0,22,22),(0xa18a44eec9a3ed4d2d98,22,36),(0x19b8bacb3f6292b5652,22,43),(0x93d3fee4e5eac656a7d8,22,53),(0x109390b2828457596c8b0,22,54),(0x9965ed48c7820f58391c,22,55),(0x127746b7c57f57be46220,24,35),(0x4dc62526f8b669cf20ec,25,47),(0x5960f3b8f41ea95b18dc,25,52),(0x87179338ea2d20fb80e0,25,55),(0x79853b16434277ba28e8,26,36),(0x6f1d79ab446a978d98,26,52),(0x4fe289a88cf9f0e0aeb48,27,36),(0x195fefa1db5135cbfd290,28,36),(0xa8770ea48e10458bf5a,28,43),(0x2bf523c7678faafa0b38,29,36),(0x1342a12e3180a1dd5bf8,29,43),(0x1328d942ae0adc94d94b4,29,49),(0x311b6349785033b31678,31,55),(0xa4eb937b871973964ca0,32,34),(0x1c188898536a660ebd7c,32,39),(0x79863dcf21f0e234c810,32,46),(0xa08941c4b8c1c6f6e610,33,36),(0xad2a9272f06e7a7c9af0,33,46),(0x143a9627e0e844eb49948,33,51),(0x1385620232da9b6bc556,34,43),(0xd09a305d053111794e34,34,54),(0x24130be64af5a11a38b6,35,43),(0x53358c94099c3158e2e4,36,38),(0x21cb7def3627a3530e5,39,43),(0x1ab14eb4646d5505a10e,39,52),(0x27e60335990923665998,39,55),(0x222c6041c9b45f0afc6c,39,57),(0x46bbab929696efe1f2a,42,52),(0xa535849e70e2259ac8d,43,44),(0x3070d8f7e1902836e05a,43,46),(0x97ea4d4c2a0ffbcf395,43,47),(0x5b042f3424139c7e029d,43,51),(0x2fa1d795900d1ff2a0c74,44,44),(0x5f0a20769aafbd6154ec,44,47),(0x52448a89ddd7af94103de,45,46),(0x193e7db9c6a91b161cffe,45,58),(0x4ce5189afbe5638dcd534,46,53),(0x2ec19f65697a7f42481bc,46,58),(0x2793c0276b0fd5e8d380c,47,52),(0x11811460894eb5c2a1ab6,47,55),(0xf00344a8a52f6e506e04,49,50),(0x3137ebe31ec5703370372,51,51),(0xde186d8e67047aa62c4a,51,52),(0x61307b0c8bdbad95f50e6,51,55),(0x10c19e549d01919afde0,52,53),(0x3aeb67debce3f68597ac,52,54),(0x6ea95fa81a0fc87862ea,54,54),(0x18c33c08d69b58aad50bc,58,58)]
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
theorem conclusion : AffineWireTree.Solves t2670 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2670

namespace W113Vega13.C04.N2671
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2671
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2671.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x8185739662319e2f8738,0x1001010100120,[.raw 2 0x1f777df 14 0x13802090401370131012e022408]⟩,⟨2,0x1de8a6596b7aabd498f78,0x1001010200110,[.raw 2 0x1f77fd7 14 0x1380209040133012e0128020a08]⟩,⟨2,0x213975888a298997fd7dc,0x1001010101120,[.raw 2 0x1f7775f 23 0x193832371934192f192e012b0126322232110131022404]⟩,⟨2,0x39bea32bddf1af4edcef8,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x2551fdae3c3e053bf2944,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013402]⟩,⟨2,0xc5a138a56e60889341a2,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13302013402]⟩,⟨2,0x5c233542547cef7f4d44,0x1210010000111,[.raw 2 0x1df7fd5 10 0x1330201340130012c06]⟩,⟨2,0x13fe6834a52569182cb46,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1340133013006012c02]⟩,⟨2,0x6a77580b167b83bfd380,0x1000110121100,[.raw 2 0x1fd775f 12 0x13601350234013308013102]⟩,⟨2,0x7e074b0d15ee0abdbd3e,0x100100211100,[.raw 2 0x37dfd5f 16 0x13002013801340133012c0128020a0c]⟩,⟨2,0x1c39151d46735cd435346,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201340133012c06]⟩,⟨2,0x1f484f61a1a3ac9869562,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13601350234013308012c02]⟩,⟨2,0x62090e64767c41139522,0x1001011200011,[.raw 2 0x1f75ff5 14 0x1380134012d022c080130020a04]⟩,⟨2,0x60340124977beb366c04,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13702012e02]⟩,⟨2,0x11120c2e5abba91cab0c,0x1011010200111,[.raw 2 0x1d77fd5 17 0x5330a22021d0218021604150f0d012e02]⟩,⟨2,0x88ba2c1daa4f980f2994,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802013302]⟩,⟨2,0x124b8d1dbf9a365537fb2,0x201011000011,[.raw 2 0x3f75ff5 12 0x12f02013401330130020a08]⟩,⟨2,0x4f66a07419dce6fd9d94,0x101001010021,[.raw 2 0x377ddfd 23 0x132020a38053505340a240221021704140210140a1413]⟩,⟨2,0xa025d394d0bbc628e78c,0x111001010021,[.raw 2 0x357ddfd 27 0x131021e381e351e340a2f012b3c24041806170814041206104117]⟩,⟨2,0x1ceee2ece0fe89321af1a,0x111001020011,[.raw 2 0x357dff5 12 0x13102013601350234013308]⟩,⟨2,0x2651b6869b4eda6377254,0x1111001020011,[.raw 2 0x157dff5 14 0x134013301310601360135013406]⟩,⟨2,0x4dd3279a04c0b0598ed8,0x110121100,[.raw 2 0x3fd775f 14 0x136013501340601340133013106]⟩,⟨2,0x65ab654850c5c4c62890,0x120111100,[.raw 2 0x3fdf55f 14 0x136013501340601340133012c06]⟩,⟨2,0x3548978ddda5885f7f1f8,0x1000010200110,[.raw 2 0x1ff7fd7 27 0x13802012a0329012703261e210a1f01881c1e1a0a160a1202d415]⟩,⟨2,0x15c07c30a235859e16b2e,0x1101211001,[.raw 2 0x3f5dd7d 35 0x1280203903802c533029331322e022708264b2501962301fa221e205a10640a05a319]⟩,⟨2,0x5400b1aef5994af764c4,0x1011020001111,[.raw 2 0x1d7ff55 27 0x137020538193605330a2f1e2e052c0a250a2402200217060d2817]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2671.length) := [(0x279bbd50e9a1160a6cda,3,43),(0x8684e01407aaa9f5004,10,38),(0x1ca6c58a0581439089ce8,10,42),(0x5960640c71cd0387be64c,12,43),(0xe4da39643555a7cbcde0,13,13),(0x17eed60004b3869493d50,13,33),(0x175f0d0ed7737150563d0,13,52),(0x4f9fe233587aa487b8bce,13,55),(0x1257e16ce06262e867db8,14,31),(0x433f7c355bd71babff4be,15,45),(0xc75fe19a19595b4c8896,15,53),(0x774b56b4a87ce58b752a6,16,45),(0x5ef9c90d6a09c07d82ea2,17,46),(0x3e49efefb82e845b7feee,17,56),(0x56fef3658d6133060775c,18,45),(0x3241ddcad6d4b84942530,20,47),(0x27519281d610c202392b4,20,54),(0x5020ca2b76312aa06c9c,21,31),(0x450fb9209934087283a1a,22,53),(0x5b3b2b66afeef6b3a2e24,23,23),(0x8eeb202bcdefaebc0cc8,23,29),(0x37afae75b6a23fa35663e,24,52),(0x2b31c46927b8cb7238272,24,56),(0x34c6104246d6ad5771c04,25,29),(0x93d44808c6e8cf2919e86,25,55),(0x312a1b254a56605df4dcc,26,55),(0xf3c1d45a930ee1a46efde,26,56),(0x1c1992afb779b17aeb030,28,32),(0xd7a6355df2075e7b7a50,29,29),(0xa803a39200fcc1583c70,29,31),(0x5ac16739d32eb37a3cf4,29,43),(0xcf171e0fda31c7589a0c,31,31),(0x5feeba173f9b4a93fc70,31,33),(0xbe2d04d5b6968986732,31,38),(0x58f3e66e972fc66d3e0ca,31,54),(0x52cd0c3377be992732ba8,31,55),(0x68a830e337c5c98833e4,32,32),(0x406c64158792a606ea70,32,38),(0x38b3de1d36c8dc4cd008,32,39),(0x1728ec9d40c383d14726,32,42),(0x7585dac3b75c2c10e0882,32,53),(0x33116051917fceb9421a,32,54),(0x7bbe6b1b9387c383afa0a,33,51),(0x1e245278c3ac3d2246b4a,36,38),(0x1593c84ee2d4f594512a,36,42),(0x2dba767ee850563bb4706,36,43),(0xba77f9643dd5e56c5b54,38,40),(0x2264ad3813d21a703f11,38,46),(0xce9184a0c0564ee869d1,38,52),(0x19e0980d12b2a9cefebd2,38,56),(0xe0b3c1d8f562cf2a987,39,43),(0x342af4b3e9f238455c79,39,44),(0x30eb8eebcf6991733848,39,47),(0x16fd3f38e134c42b17944,39,55),(0x55b9c535505436acd06b,40,42),(0x2d1a2b2bb2cdd4e43fac,41,47),(0xfeb7761ce416fa7f8f2,41,52),(0x7ea40dedc965479d2751,42,44),(0x39db97eaca133cbc7643,42,46),(0xf3792c635b0c1686d0ba,42,56),(0x5453d02b43b7ee13a8,43,43),(0x127b258efcab52f4a16e,43,46),(0x1038be1be77cdb54ba7e1,43,47),(0x5359e04e8865c02fbe5a,43,52),(0xa6f9809f26e3b772ba50,43,56),(0x12a54925b26bf11e9837e,54,54)]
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
theorem conclusion : AffineWireTree.Solves t2671 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2671

namespace W113Vega13.C04.N2675
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2675
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2675.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0x2bed9a020286d6df223554,0x1001010101120,[.raw 2 0x1f7775f 14 0x13a013501340209080131022404]⟩,⟨2,0x536ec73876edfd4d12086,0x1001010100120,[.raw 2 0x1f777df 14 0x13a020904013501340131022408]⟩,⟨2,0x2b2b37895874240177233e,0x210010001111,[.raw 2 0x3df7f55 33 0x1350264397d3719343232192f03270226192532220a1d1e12140d01c80c02931b]⟩,⟨2,0x41b414ef8099240cc2224,0x110020001111,[.raw 2 0x35fff55 12 0x1350201360134012c020c08]⟩,⟨2,0xeb2b84e6e1aa3dcfea62,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13302012e020904]⟩,⟨2,0xe3094e0eeca1d77778006,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013402]⟩,⟨2,0xa2eee25a034edc46a20f6,0x112010000111,[.raw 2 0x35f7fd5 10 0x1390135012c06013402]⟩,⟨2,0x51fa609904f294d713a34,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13302013402]⟩,⟨2,0x3742310593f4dd5ce3d290,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x3d637d5e429901a63f58a4,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x4636604f0951484b8c040,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0xc1223114296a98fd33b0a,0x1200100110100,[.raw 2 0x1fdf5df 14 0x1390133012e0601350134012c06]⟩,⟨2,0xdedbc875437815c33b488,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1390135013406012c02]⟩,⟨2,0x1d22db548d4bd0208a33c2,0x1001010200110,[.raw 2 0x1f77fd7 14 0x13a020904012e012d012c020a08]⟩,⟨2,0x2c10dd29406e203e79b404,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13601350134020c08012c02]⟩,⟨2,0xe44ac6c38f471620d24bc,0x1201010000111,[.raw 2 0x1f77fd5 14 0x1390135012f020c08012e020a04]⟩,⟨2,0x92e4e4ecf87da27403b2,0x1000110101120,[.raw 2 0x1fd775f 27 0x1e3a1e351e340a2f012b3c24041806170814041206104117013102]⟩,⟨2,0x1053293641e035d0005bb4,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13402013302]⟩,⟨2,0x1b59357973b6fbb1afce4,0x1201101110000,[.raw 2 0x1f5d5ff 33 0x64397d3719343232192f03270226192532220a1d1e12140d01c80c02931b013502]⟩,⟨2,0x9e6d52d357034a3e25aa2,0x101001010021,[.raw 2 0x377ddfd 29 0x132020f3a05380a350f3428240221021f02190216081404101e0a2d19]⟩,⟨2,0x1b7a8bb0660406e86bd552,0x111001020011,[.raw 2 0x357dff5 12 0x13102013601350134020c08]⟩,⟨2,0x246856575203bd1d4317d6,0x111001010021,[.raw 2 0x357ddfd 27 0x131021e3a1e351e340a2f012b3c24041806170814041206104117]⟩,⟨2,0x29e582f4514a7f99e60c18,0x1111001020011,[.raw 2 0x157dff5 12 0x131020c0401360135013406]⟩,⟨2,0x42f0d439b0fb3b7e3c508,0x1101111200,[.raw 2 0x3f5d57f 11 0x12b192801261907013302]⟩,⟨2,0xb0da9df2993d68c2f5ad2,0x1001100110200,[.raw 2 0x1f5f5ff 8 0x139020135020604]⟩,⟨2,0xac6d1d6e0082b3dd2dabe,0x110101011021,[.raw 2 0x35ddd7d 14 0x13501340131022408013a020904]⟩,⟨2,0x133c5e231ecab0c8640194,0x1101211001,[.raw 2 0x3f5dd7d 32 0x1280201af3a19370196337d31012704261925642364220a203210320a02c519]⟩,⟨2,0x2153639f24002ff327405c,0x1000010200110,[.raw 2 0x1ff7fd7 27 0x13a02012a0329012703261e210a1f01881c1e1a0a160a1202d415]⟩,⟨2,0x794c40d4da8f0555a2c2a,0x100101211001,[.raw 2 0x37ddd7d 14 0x12e012d012c06013a020a020906]⟩,⟨2,0x4eec27692bfcb02e99f48,0x101101210001,[.raw 2 0x375ddfd 38 0x193919377d3605337832282f142d052a021d421c02193012020e02b11b013a01350134020a08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2675.length) := [(0x11594443cae3037d2948ae,3,38),(0xea3af677e6fc7e54e3de2,10,38),(0x2f8653bf59b626712583e6,10,42),(0x5dd3cfbb3505d09ef578e4,12,43),(0x2725ed47fce1a2e124a5b0,13,13),(0x713ce21a995bd97a026216,13,52),(0x2825090c90543d1c693106,14,52),(0x73200bbefaa50da33d71fc,15,45),(0x990de46fd799d2a984bf96,15,53),(0xb3a990e7c61f98761c686,16,45),(0x54b4fc5afab493778e4912,17,58),(0x36c3edf68a55715590c4a,18,43),(0x811b62772e0da357ad230a,18,45),(0x31cf0c8fc3dc48c0ac1836,18,46),(0x59264974f10b591828f130,20,40),(0xb9cdba52d7726ccd2b37c,21,31),(0x449e02ea18db7dd42c467c,21,47),(0x208d092be2d12585214300,22,22),(0x12fb57adbdd4e211d2610,22,24),(0xc03f284b0213d4aeafea,22,39),(0x522b9719f92fdf6b75fa7e,22,58),(0x4f661225890376f3013338,23,23),(0x381d8302d0513e44fa350,23,24),(0x3793ba9fbe2c43bfee6a48,23,29),(0x36f00154271d61f19136a6,24,40),(0xafb177c56e79e11e7a0efa,24,52),(0x128377c7a4e5fcb9d84c646,24,58),(0x31827511531257ad9d6094,25,29),(0x37c2ff45f8b929da59a18c,25,51),(0x52069056ebba9434c870ea,26,58),(0x1b1dd98f23e7d3f1b9f330,27,36),(0x403b28e606694546ede0a6,27,58),(0xb5acc0fc02447bf94d2d4a,28,55),(0x4b45b2b8c4ef4fbd45cb04,28,58),(0x35ce5ec75fef9b357980e8,29,29),(0x7e4286fed390c2f849076,29,43),(0x3131d4d4b195ab1c1c4934,31,31),(0x3894c9f8d253cbc4e6e98,31,38),(0x3697ad48c444c9f7a2af10,31,54),(0xe7938ac1354c521162140,32,32),(0x2ae4b561866c551f181a6,32,39),(0x163329dbb065170a803e8,32,42),(0x43260aaec15f125fade828,32,48),(0x4329e67d61797ecadb6754,33,51),(0x2223cbb9b9a2302b47d114,36,38),(0x260a8eb74dfa006a80946c,36,43),(0x5530164cb5a53c8d973bc,37,43),(0xcf9b33df7817db64bb767,38,40),(0x8af5ee42f0ca5da71dcf5,38,52),(0x77007cf67e443ac18f77e,38,58),(0xcc633b70939ef2785bf6,39,43),(0xfcf4e4e8aa515fd8f8e8c,41,45),(0x24f71daa83449bf0298be,41,53),(0x8ea58a4aae993b47ebe5,42,54),(0xbee320b314294a54c41bf,42,58),(0xbdf2120dff002525d8602,43,47),(0x11639b097e465559105bd,43,51),(0x3bdf4853ded626f5170dd,43,55),(0x1481feb830d32c4bf3e76f,43,58),(0xc5ea6b0e0d292a80cfa16a,45,46),(0xb2329353688713baaf0418,46,57),(0x134d5f4ef38d3d45f6c365,55,57)]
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
theorem conclusion : AffineWireTree.Solves t2675 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2675

namespace W113Vega13.C04.N2680
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2680
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2680.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x115bf5fc618005f16136440,0x1100020000111,[.raw 2 0x17fffd5 14 0x13c02013601350234012c020a0a]⟩,⟨2,0x10de8353ae740937dc0e2a8,0x1110020000111,[.raw 2 0x15fffd5 12 0x13302013601350234012c08]⟩,⟨2,0x8d6e7edbdfd6ea58eebb230,0x1100010000112,[.raw 2 0x17f7fd7 8 0x13c020128020a04]⟩,⟨2,0x530e5e460bceab7dfb8f142,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x383e8927e9032d1e146bd96,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13302012e020904]⟩,⟨2,0x47456509b0ec31ef6a3f268,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013402]⟩,⟨2,0x29c9093e29c4880b0c94698,0x110012000111,[.raw 2 0x35f7fd5 10 0x13d0137013506013402]⟩,⟨2,0x2c6e8f5a1fd4d250aa200bc,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x22bc1e37ece3441659a2ea0,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1390135013406012c02]⟩,⟨2,0x472c5144b1d0b59d73db75c,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x4d8bfdcc326a03a062658ba,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13402013302]⟩,⟨2,0x460f592ed0ccafe1d96938a,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13402013d0137013506]⟩,⟨2,0x3c006cc0afa073967a4748a,0x1000120111100,[.raw 2 0x1fdf55f 17 0x13c01380136013502340224020d012c02]⟩,⟨2,0x13a9766f4d5b93521649eac0,0x101001020011,[.raw 2 0x377dff5 8 0x132020138022404]⟩,⟨2,0x3c1a46119c909f3a4d07362,0x100101211000,[.raw 2 0x37ddd7f 38 0x12e020293394b3802933602de3301c831032b0e2a0e291e1d1e1c1e1a03d616018c150cc01b]⟩,⟨2,0xcf7569c0a3e5cc614ab22c0,0x100100111200,[.raw 2 0x37df57f 6 0x13002013d02]⟩,⟨2,0xaa6fb9eee6cc3701f074082,0x111001020011,[.raw 2 0x357dff5 17 0x13102013c01380136013502340224020d]⟩,⟨2,0x11832432cc10f33dacaf6ea,0x1001110100120,[.raw 2 0x1f577df 25 0x193c19391937192f022b012a01290a180a171e146415013e02]⟩,⟨2,0x19fdd7339a42a7f5e976364,0x1011010200111,[.raw 2 0x1d77fd5 38 0x293394b3802933602de3301c831032b0e2a0e291e1d1e1c1e1a03d616018c150cc01b012e02]⟩,⟨2,0x16d0798ed7e125515b57ace,0x110001021011,[.raw 2 0x35fdf75 31 0x13e0201e13901e136322d022b092a04290426141b141a01c8185a0d068717]⟩,⟨2,0xc86d0cca92e61612063106,0x110001011021,[.raw 2 0x35fdd7d 25 0x13e02193c19391937192f022b012a01290a180a171e146415]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2680.length) := [(0x1e174ecb91825c24c93f3b0,10,39),(0x748c8c84e7e3049a98ce850,13,36),(0x200beb435dfd6f11dc6fe18c,14,36),(0x95ef08fbc1ea03dc486fa32,15,53),(0x20ea3e578ea3e63b310cd5ca,16,45),(0x8234df545cead77614a69c0,16,62),(0x1003bf6137678c2c0debc1a,18,43),(0x219ee70b12086bde730c4ce0,18,52),(0x3db7e811a64041b43425ad0,18,55),(0x261f9a18753dbab67dce1c80,18,62),(0xf894ca65554d19ce132c14,19,60),(0x17a342dc7928ee0c8223f228,19,62),(0x1745ff02ea7bceab0ce7e14,20,21),(0x1e7089b1131dc205ecce88b8,20,40),(0x1494f809034aa6bd0dfa148c,20,47),(0x16435a329963f19ebd68b9ac,20,55),(0x13aaca31b078cb337ff0d154,22,22),(0xbeac47649c106e2c2693c4,22,25),(0x2413dffc411739c916dedac0,22,29),(0x1866377adc4e2bf54309bb8,22,47),(0x20c8bffcd8513e041472954,23,23),(0x5b7caf3d4fd9b9ae18dddd8,23,47),(0x15a94b243489f3f131596d4,24,32),(0x123080a0a2e7d9c4920e14a0,24,40),(0x1f9ded5d67bba1edf62028c4,24,45),(0xa37481d1757fb1c8543212,24,54),(0x4bdc1606728305d8955de8c,24,59),(0x2cd612faae1e593f231bee8,25,36),(0x68bef717453762868d7e8dc,25,40),(0x775f4e95af1cd2e5a03890c,25,45),(0xe67ce8f5d23bde98241f658,25,47),(0xf26aee1f2114cd06bc43c20,26,36),(0x3c49ade4205652800a434638,27,36),(0x6319939e1c06d7e9d7922c04,28,36),(0x95cbbca6473101b1f92546,28,43),(0x9833825b7fc4ac77f9c9052,28,55),(0x3fc015e22fc74e1fe5eb720,28,62),(0x732e38c44ee8aeeaeb80038,29,29),(0x19dfff6dbb1900dda878f16,29,43),(0x22aad2fe0ff924453f86372e,29,47),(0x27dd61b82ff50b615df5f3ee,29,55),(0x29d569aa20c1c3c351b54d5c,29,62),(0x3cadf8ad5ca7d7644e5d04c,31,47),(0x95b44e0794ce1284bb8bbaa,31,53),(0x2112017d72018b6395e6d80,31,54),(0x596c80d38fc56a06f4e0cc,32,38),(0x2a56bc9b915dcb26940f8f4,32,53),(0x794232ae9898c43a48ee4f2,33,55),(0x13bb8a34c89b24aa53911fe,34,43),(0x2df1730d116b8a0532ee88a,36,38),(0x6d9b220fe76ef85e2a10ec,36,41),(0x665d7898ada7375877be23,39,43),(0x7dd8235fc5e44d2d61d336,39,58),(0x3524d3ce69df361f493620c,39,61),(0x3686a6458aed8c9ab02201c,40,41),(0x76c263ccf6057cb6ab3059,41,45),(0x84855c075fa4d6cdac9d3b,42,60),(0x2e6bc8505c2ba1387cfeb,43,43),(0x833222c6e5b78f29b13e89,43,47),(0x2587f3897a7d7b8fb1b65fb,43,50),(0x6ece638b30b4aa60a40657,43,53),(0x13c0c7a15a49619563d8d7a,43,55),(0x4ddf81beae0620d0484fa0a,43,60),(0x466fb1cad5b7103a9a3071,43,62),(0x128d072261674d2e8a8f5fe7,45,55),(0x2a14e242c33cd517aaf3b880,45,60),(0x2909fc3a36c243bb481d7b8b,46,48),(0x1c18f08b85b7a3eb11fce3e5,47,61),(0x5348ea8474e7b6c74313c990,53,62),(0x15dbb142e3c4e0e656c6bf82,60,60),(0xcddc0c97277a98e248c11f7,61,61)]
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
theorem conclusion : AffineWireTree.Solves t2680 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2680

namespace W113Vega13.C04.N2682
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2682
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2682.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0xb8a1be1c0ac7c632c22928,0x111001020011,[.raw 2 0x357dff5 17 0x13102013c01380136013502340224020d]⟩,⟨2,0x10f7767d4dc2de2d0e2000,0x1101001020011,[.raw 2 0x177dff5 14 0x132020c04013601350134020a08]⟩,⟨2,0x5262fbaf319e5c927cfb68,0x1111001020011,[.raw 2 0x157dff5 12 0x131020c0401360135013406]⟩,⟨2,0x5797918979183c3d8df9b8,0x1200110100100,[.raw 2 0x1fd77df 14 0x13e0133012e0601350134013106]⟩,⟨2,0x4c2b9e398218b831d45cb4,0x1200110101100,[.raw 2 0x1fd775f 12 0x13e0135012e020c08013102]⟩,⟨2,0x1251f5894d9b9376e45b116,0x201001010011,[.raw 2 0x3f7ddf5 14 0x13202013e0135012e020c020a0a]⟩,⟨2,0x2c8c84734960b34bdd7c2e,0x100201010011,[.raw 2 0x37fddf5 14 0x132022404013e01350134020a08]⟩,⟨2,0x30c83bb3896ec6f111b640,0x102001010011,[.raw 2 0x37fddf5 12 0x13202013e01350134020a08]⟩,⟨2,0xaf4b8af58ccaaf6369155a,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x971ee36ea43ed1582b2da6,0x1100010000112,[.raw 2 0x17f7fd7 8 0x13c020128020a04]⟩,⟨2,0xafcd10ce2371c419114346,0x112010000111,[.raw 2 0x35f7fd5 10 0x1390135012c06013402]⟩,⟨2,0x6b7b88f68557a149dc0590,0x210010001111,[.raw 2 0x3df7f55 33 0x13502193c64397d3732344b3203270226322532220a1d1e12140d01960c02ac1b]⟩,⟨2,0x20660d8e82f3b1cb751104,0x1000120111100,[.raw 2 0x1fdf55f 17 0x13c01380136013502340224020d012c02]⟩,⟨2,0x139804d5437bc0e612d914,0x100201011011,[.raw 2 0x37fdd75 14 0x13501340132022408013e020a04]⟩,⟨2,0x18246f88c6885643d6f7a0,0x110201011011,[.raw 2 0x35fdd75 12 0x13501340131022408013e02]⟩,⟨2,0x2473c551c0f01a389250ec,0x111001021011,[.raw 2 0x357df75 12 0x13501340131060136020c04]⟩,⟨2,0x58e1fe7906285a1842e110,0x110020001111,[.raw 2 0x35fff55 12 0x1350201360134012c020c08]⟩,⟨2,0x16b499a55fcbf1bbf099e2,0x1200010000111,[.raw 2 0x1ff7fd5 25 0x13c02323a193819371934192e192c012b01273222320a4b15]⟩,⟨2,0xc59e1fd0865c58921424a,0x1001102111000,[.raw 2 0x1f5f57f 25 0x13402233f053d053c0a3614350f2c01261424041f08193715]⟩,⟨2,0x3b4d660e30e4cc9046c16a,0x100100111200,[.raw 2 0x37df57f 6 0x13002013d02]⟩,⟨2,0x2130772346d4968637b8a0,0x110001000211,[.raw 2 0x35fdff5 24 0x13f02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x291fe06e02fe3906dfa5d4,0x110001001211,[.raw 2 0x35fdf75 33 0x13f013501340601e13901e136322d022b0d290426141b141a01c8185a0e068715]⟩,⟨2,0xccdeba7d1e4918d2b366a,0x1100001000211,[.raw 2 0x17fdff5 29 0x13f013c013406053a0a380a360535052c05280220021d021804141415]⟩,⟨2,0x57965b0c9b36140b0385d6,0x100101210000,[.raw 2 0x37dddff 25 0x13702012a0329012703261e210a1f1e1a0192160a1202d413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2682.length) := [(0x45a9c3565fca2c0bd902aa,3,42),(0x4d0cbf007832bcd3987f70,10,39),(0xb3f7ac00d2006bf24f360a,13,47),(0x2d72ee44218a4577e2916e,13,58),(0x4430df09fbb282255990756,13,63),(0x134965b2e9a37f6e1f90894,15,36),(0x1d06ae021ac4a06819d567c,15,60),(0xfcb6c949ede12ae505af86,16,45),(0xc4ce7b65a7b556223b8d2e,16,53),(0x2709abad41d377fd18c5dc4,16,63),(0x1e2f6d8722f49a5c650e0a,18,43),(0xb7dde05012b96282112548,19,46),(0x7cee9e64cbba82a181df6c,19,63),(0x5a298fce6719705d83de4,20,20),(0x1ac3ebc044c575830cd928,20,22),(0x9857e97df9062d2760ae7c,22,22),(0x31d65316f7c852a42070a0,22,23),(0x1ba74602be34c6a682727ac,22,29),(0x2ec08bb7f597afc8082d4c,22,41),(0x59caa74c12bdada277e0ec,23,23),(0xaf161f7285439ce50cd97c,23,25),(0x8d726a3340352f0e648282,24,52),(0xd425202d27dbe0ca24e0,25,47),(0x2d966c0c17bf63c01992018,25,62),(0x1a711a8020491e6b560ee9c,28,36),(0x3afbd17ff029a7673ee9464,28,55),(0xa2749dc8bfa9614d049224,28,63),(0x1221c76adea463d40c67930,29,29),(0x1406bc98b7e7fe0024f7fee,29,47),(0x2b45cb4b1da60e15ecc6510,29,50),(0x21656de93557bc28e8edc50,29,52),(0xbaddc19df4111fe5a26edc,30,53),(0xdbc43114bacce9771b857c,31,44),(0x723f90eb4439ef1802e5d2,31,53),(0x4424f1f8ff2a2eb30a4ea2,32,51),(0x2b8663bd74961d360942cea,32,53),(0x12e1d95d1a8c5d7790ca7d8,32,63),(0x6d8d6df70f446208a36fd8,33,63),(0x399ef50013e5f895f80ffc,34,43),(0x15377c33bd71121e166038,34,45),(0x479ab61a7e9138c15c1752,36,38),(0xabd5f8ef06ef61325468e0,36,41),(0x8f100d41d8c5407d65b446,36,42),(0x28745cd32486b6851e68,38,38),(0x700bbd27f12b3012d7333,38,52),(0x49a2df800b2472fd73afd7,38,54),(0x5b28702dab90f8ee9b9ac,38,61),(0x3133abb28de021f001c6c,39,43),(0x1e99d1b466b28971e3fe25,39,44),(0x8b0932d250815c88e38839,39,52),(0x35739439aa9850dd941b6d,39,54),(0x406b5031261677c7551c22,39,63),(0x7783977898a673169be0,40,41),(0x38ebf33a55f723518ccd0,41,46),(0x12749cbccacd34f25e9f71,41,52),(0x235fe7c29e2c89f825cb4e,41,55),(0x58f54f77b8093c5fda2ca4,41,63),(0x30f0d43459e94180a0756a,42,53),(0x172b1ada62c27bd4389b39,43,46),(0x4a138fe12e77f4d088e467,43,47),(0x8e2f2714696c40271e308,43,60),(0x8581fa9eaa84df21bf3396,43,62),(0x92ac96d50db30841c9d7b7,43,63),(0x1b8486f004e08c76d83495e,44,61),(0x1526267aaacaa97cd5830b1,45,46),(0x384bd65c91c6a2415a8b86f,45,55),(0x5a4d7aa7f8be927c2a7f4d,48,55),(0xc3b7efd98c0398297be0bc,54,54)]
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
theorem conclusion : AffineWireTree.Solves t2682 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2682

namespace W113Vega13.C04.N2684
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2684
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2684.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,76876,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,9585,0x110020001111,[.raw 2 0x35fff55 10 0x13502013f013d013706]⟩,⟨2,14493,0x1110020000111,[.raw 2 0x15fffd5 12 0x1330201360134012c020308]⟩,⟨2,41637,0x210010001111,[.raw 2 0x3df7f55 31 0x13502193f4b3c7d390196374b3464310427012632252812140d320c02c519]⟩,⟨2,0x21d5d,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13302013402]⟩,⟨2,42389,0x1210010000111,[.raw 2 0x1df7fd5 10 0x1330201340130012c06]⟩,⟨2,21492,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013402]⟩,⟨2,0x21f84,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13402013d0137013506]⟩,⟨2,86170,0x1002110101100,[.raw 2 0x1fd775f 8 0x13e020304013102]⟩,⟨2,54143,0x1200010100110,[.raw 2 0x1ff77d7 19 0x193f193c19371933012b01273223320f013a02]⟩,⟨2,0x18c43,0x110101011200,[.raw 2 0x35ddd7f 23 0x14002193e193c19361932012b012a0a191e160a126413]⟩,⟨2,49534,0x101001020011,[.raw 2 0x377dff5 8 0x132020138022404]⟩,⟨2,78739,0x100100111200,[.raw 2 0x37df57f 6 0x13002013d02]⟩,⟨2,0x23000,0x102001010011,[.raw 2 0x37fddf5 10 0x13202013e020a020306]⟩,⟨2,2410,0x100201010011,[.raw 2 0x37fddf5 12 0x132022404013e020a020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2684.length) := [(6740,0,0),(12699,0,1),(12365,0,2),(13089,0,3),(12641,0,4),(12795,0,5),(13289,0,6),(13177,0,7),(13537,0,8),(13476,0,9),(13062,0,10),(12549,0,11),(13153,0,12),(7103,1,1),(13006,1,2),(13186,1,3),(11168,1,4),(12454,1,5),(13908,1,6),(13248,1,7),(14008,1,8),(14015,1,9),(13133,1,10),(12150,1,11),(13318,1,12),(6448,2,2),(13196,2,3),(12774,2,4),(13380,2,5),(13020,2,6),(12808,2,7),(12988,2,8),(12993,2,9),(13129,2,10),(13418,2,11),(12984,2,12),(6390,3,3),(13060,3,4),(12776,3,5),(12798,3,6),(12888,3,7),(12797,3,8),(12826,3,9),(12811,3,10),(12800,3,11),(12844,3,12),(0x29b077,3,36),(7066,4,4),(13990,4,5),(12190,4,6),(13096,4,7),(12451,4,8),(12368,4,9),(13035,4,10),(13620,4,11),(12274,4,12),(6449,5,5),(12510,5,6),(12554,5,7),(12112,5,8),(12149,5,9),(12839,5,10),(13748,5,11),(13214,5,12),(6638,6,6),(13216,6,7),(13377,6,8),(13388,6,9),(12835,6,10),(12066,6,11),(12802,6,12),(6530,7,7),(12840,7,8),(12871,7,9),(12909,7,10),(12956,7,11),(13296,7,12),(6624,8,8),(13266,8,9),(12811,8,10),(12377,8,11),(13366,8,12),(6640,9,9),(12838,9,10),(12416,9,11),(13377,9,12),(6425,10,10),(12861,10,11),(12867,10,12),(0x373f0,10,31),(0x37f99a,10,36),(39651,10,44),(0xb05a2,10,47),(0xb2b43,10,54),(0x22e976,10,58),(0x16d7bb,10,61),(0x25ae9e,10,62),(0x165a2d,10,64),(6601,11,11),(12104,11,12),(6099,12,12),(0x28ca7,12,64),(0x33b49,13,53),(46105,15,53),(0xcdfe6,20,35),(58629,20,40),(29367,20,45),(96910,20,53),(0x2be4b,20,59),(0x777ef,22,36),(78712,22,63),(81852,24,53),(2399,25,39),(8414,28,43),(0x27c47,29,44),(0x74412,29,53),(0x49d5c,31,36),(314,31,43),(56547,33,53),(0x8abf1,35,63),(0x82cf6,35,64),(0xd42fd,36,36),(0x6eef5,36,40),(28594,36,43),(0x1353e3,36,44),(0x20a17b,36,46),(0x17b09e,36,54),(0x1cde19,36,62),(3284,37,43),(5074,39,40),(2869,39,43),(11805,39,45),(40836,40,52),(0x3bd2d,40,63),(1374,43,46),(9655,43,53),(1869,43,55),(28469,43,58),(33528,43,60),(52440,43,62),(34863,43,64),(0x127c56,45,46),(5995,45,55),(0x9eeaf,45,63),(12810,46,58),(0x15f370,46,64),(0x173a13,49,55),(0xa5678,50,55),(0xd6d64,51,53),(92143,51,64),(0x3bbab,52,54),(0x4039a,52,62),(0xae4cc,52,63),(0x33c4a,53,53),(17520,53,56),(0xae58f,53,63),(74250,55,55),(0x395f4,55,58),(0x7f1cb,55,60),(0x42781,55,61),(0x7641a,59,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(908,![24,14,-8,0,0,12,-20,-40,1,1,0,10,7]),(1177,![0,0,6,0,16,-32,17,-8,-11,-11,0,20,40]),(309,![19,40,-8,0,-36,-26,24,4,25,25,0,-28,14]),(881,![36,35,-30,0,14,-5,-1,-40,-6,-6,0,21,27]),(90070,![0,1,-1,0,0,-4,3,0,2,2,0,0,-2]),(26596,![1,2,2,-2,-2,-2,-1,2,1,1,0,-4,4])]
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
theorem conclusion : AffineWireTree.Solves t2684 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2684

namespace W113Vega13.C04.N2685
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2685
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2685.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 32 → CachedRows.Data := ![⟨2,0x5eec90a72350a0c9d215c,0x1100010000112,[.raw 2 0x17f7fd7 8 0x13c020128020a04]⟩,⟨2,0xad61d5e7fc50f8b4eb88,0x210010001111,[.raw 2 0x3df7f55 30 0x135021940193c4b39643719341931032702260a1d1e12140d320c01c819]⟩,⟨2,0x3c87a8a1e0183643154e8,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013402]⟩,⟨2,0x32c2d2b8ebcecd1febd84,0x110012000111,[.raw 2 0x35f7fd5 10 0x13d0137013506013402]⟩,⟨2,0x2dc25dd06f8b10f50d768,0x1210010000111,[.raw 2 0x1df7fd5 10 0x1330201340130012c06]⟩,⟨2,0xa72f9dfcaac5cf376084,0x110210000111,[.raw 2 0x35f7fd5 34 0x58a3e02f73609b03502f733642d0b2a0429078424501f039a1d28100d8b17013402]⟩,⟨2,0x1026faab2432122fa3987c,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x2c3e49a7272bbe945680,0x100100210100,[.raw 2 0x37dfddf 25 0x13901370135060140013d0134012c02240223020a04030211]⟩,⟨2,0x343a7ceb19368dd8d93dc,0x1000120111100,[.raw 2 0x1fdf55f 15 0x23f023b013601350133030b012c02]⟩,⟨2,0x7eb02acae864fb3c79406,0x1001010200110,[.raw 2 0x1f77fd7 15 0x1940012b01261907013a0224022306]⟩,⟨2,0x4d44f93d689279f07c28,0x1011010200110,[.raw 2 0x1d77fd7 17 0x1940012b0126320a1909012e012d012c06]⟩,⟨2,0x1cbcc2f4e25a9b34e72be,0x1001010100120,[.raw 2 0x1f777df 15 0x1940012b0126190701310224020306]⟩,⟨2,0x151ca7064431258d7282e,0x1001010101120,[.raw 2 0x1f7775f 15 0x1940012b0126320319090131022404]⟩,⟨2,0x16a03894228980aff5082,0x1001010201110,[.raw 2 0x1f77f57 19 0x1940012b0126320319090137012d012c020a08]⟩,⟨2,0x449b546e75c74bb27131c,0x1011010201110,[.raw 2 0x1d77f57 21 0x19401938012b0127320a3203320d0137012d012c06]⟩,⟨2,0x439e23fc972649590f19c,0x101001010021,[.raw 2 0x377ddfd 19 0x1320219401938012b01276424320a3203320f]⟩,⟨2,0x1569f2d3e84fe96273d10,0x1002110101100,[.raw 2 0x1fd775f 8 0x13e020304013102]⟩,⟨2,0x2211e3584170c00676ac4,0x1000210100110,[.raw 2 0x1ff77d7 17 0x19401936012b01273224320c320d013a02]⟩,⟨2,0xc3ccf0d7df612f191850,0x1111001020011,[.raw 2 0x157dff5 10 0x131020c040136020304]⟩,⟨2,0x3e048839c9edabdeef0b0,0x111001020011,[.raw 2 0x357dff5 15 0x13102023f023b013601350133030b]⟩,⟨2,0x352916bd42cb2f4a8ec88,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13402013d0137013506]⟩,⟨2,0x19cdae18855d33ef5bd98,0x1001101211000,[.raw 2 0x1f5dd7f 33 0x1340201e13701af3602c53501c833192c072b062a062902ac23461c5a16048d17]⟩,⟨2,0x349a5b8ab670a6c343a08,0x100101010021,[.raw 2 0x37dddfd 19 0x13202240419401938012b0127320a3203320d]⟩,⟨2,0x3baffba8772fe430237d0,0x110021000111,[.raw 2 0x35fdfd5 10 0x13d0137013506013f02]⟩,⟨2,0x37ce8146302b4e427b9f8,0x100100110200,[.raw 2 0x37df5ff 12 0x1390137013506013d020304]⟩,⟨2,0x18f21d7d13e90f73571b4,0x100100111200,[.raw 2 0x37df57f 6 0x13002013d02]⟩,⟨2,0x3b505d0f0f89c0fbe8b78,0x100101010120,[.raw 2 0x37ddddf 29 0x193c323a4b371934062b012632240a1f0a18140d64150140020a020306]⟩,⟨2,0xe9e7281dbe1f9bcfbfbc,0x100101011120,[.raw 2 0x37ddd5f 29 0x193c323a19344b2e062b012632240a1f0a18140d320364170140020a04]⟩,⟨2,0x64a69af2fe4afd7a4a9c,0x100101210001,[.raw 2 0x37dddfd 21 0x137012d012c0619401938012b0127320a3203320d]⟩,⟨2,0x197adc766299ea5ac9e00,0x201001010011,[.raw 2 0x3f7ddf5 14 0x13202013e0133012e020a02030a]⟩,⟨2,0x29b967b97146c65341548,0x102001010011,[.raw 2 0x37fddf5 10 0x13202013e020a020306]⟩,⟨2,0x30ae5db11f8ff57c5904c,0x112001010011,[.raw 2 0x35fddf5 8 0x13102013e020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2685.length) := [(0x12799ee579206ff8ae5a8,10,42),(0xe3260c206f57429826fc,12,43),(0x610267914a6a516607eb8,13,13),(0xb28d93c106a22c7120fcc,13,47),(0xa4dd6fe923e3589dec3c8,13,58),(0x11e0296d9cb7087a88e528,13,60),(0x71d61e249648b97817f5c,15,45),(0x7d369e8b0f0c434028f9c,16,45),(0x62c674908bbe61298a630,16,59),(0x7b342801ed3ad11b7f95c,17,46),(0x20286f237707ae9751ac8,21,36),(0x728e4f0bd72e804a56348,21,62),(0x97e5731ba466529a7cbb0,22,22),(0x3164897e37bfc868e0ec8,23,23),(0x1af7ba7db7959b6bec3b48,23,36),(0x4d35b600b92319732c1bc,23,64),(0x40baf8525259f84ae259c,24,52),(0x1a01479a44d723c5677cec,24,64),(0x2184c0a457e5f1d4d36df0,26,36),(0x3a7ddd200b061e3b786138,27,36),(0x10345790f99f5aa899a70,27,64),(0xf2e0aaf76505e3698011e,28,46),(0x1d2cd110000aae46d80be2,28,55),(0x44f863b604b0133feea30,29,29),(0xd12ad330e05d5b9b7418,29,43),(0x336314eccb847308d93c4,29,50),(0x11ad58a19270b6a199e580,30,53),(0xc2bb71a2c167a5b1d9ae0,31,36),(0x6f86ff9e777c728a48dac,31,44),(0x1364ebadbaf6fa3afe9780,32,53),(0x81c885b2fd7d50f9575b0,33,36),(0x11eee5be563689dfcd9944,33,60),(0x1d894e3a69030137200494,35,62),(0x8c2f6b3af4d90d8c4c5bc,36,38),(0x2af1862ebd1f6874f0f61,38,46),(0xf83ce930cd8a7e440554,38,52),(0x22b10334d943588495a1,38,55),(0x998ee771e3e331d68420,38,64),(0x50f3af9910ad3627e1e2,39,43),(0xf6320dfd853a246fddcc,39,59),(0x32a162e9a297f847bbe0a,39,61),(0x186a059e04ba82b283e14e,40,64),(0x97663077313068ccbd9c,41,52),(0x194581489d3652c3cc53a,42,53),(0x109098f797db5204dc708,43,51),(0x3a4afd6304c94365b0b24,43,55),(0x37057a63b73c7f76f77de,43,60),(0xc51e9d4859678a439864,43,62),(0x226d552befa96203a083e,43,63),(0x22744b3377a6421670356,43,64),(0x2495b97250d2218a90cb8,44,44),(0x830754d9790094f921488,45,45),(0x44db6388e52651d75dfcd7,45,46),(0x67ba9064409ec0615e304,45,51),(0xa8f0c7d234ce220edaa95,45,55),(0x2036b09a1977c0470bbb2c,45,60),(0x2949bd25a7df4613c5a239,46,57),(0x19b92223912e84146242fe,54,54),(0xef7d62b9af4ecf358fc23,55,57),(0x1275771d19a94846c3be42,60,60)]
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
theorem conclusion : AffineWireTree.Solves t2685 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2685

namespace W113Vega13.C04.N2686
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2686
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2686.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0xaefcb4d15d1ce4bdad7fc,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013402]⟩,⟨2,0x74e24e762109de46ffd96,0x1200010000111,[.raw 2 0x1ff7fd5 23 0x13c02053d19380534142e052c012702200a1d0a1c3713]⟩,⟨2,0x6a82f64c6938314f856d6,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x11e6dcd8420b2d07d9b898,0x112010000111,[.raw 2 0x35f7fd5 10 0x1390135012c06013402]⟩,⟨2,0x1046711ef58fa91ac38488,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201340133012c06]⟩,⟨2,0x12b2fc297eb3bf26777df8,0x210100111100,[.raw 2 0x3ddf55f 23 0x53d053905350420021d0216020f0f0f013c0134012c06]⟩,⟨2,0x8028f53d94c8bc3c0375a,0x102010000111,[.raw 2 0x37f7fd5 12 0x1390135012f060134020a04]⟩,⟨2,0xc6c59e0370f7334376c70,0x1002100111100,[.raw 2 0x1fdf55f 8 0x139020304012c02]⟩,⟨2,0x6d2480b8e533a2cbc0a4c,0x1000120111100,[.raw 2 0x1fdf55f 17 0x13c01380136013402240203020d012c02]⟩,⟨2,0x78e39f16f8f8c00b6d6bc,0x1002101111000,[.raw 2 0x1fdd57f 10 0x1340201390135012c06]⟩,⟨2,0xd085bb9cd869d9121c62e,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13402013302]⟩,⟨2,0xbb888eb26ff2677613d92,0x100210000111,[.raw 2 0x37f7fd5 14 0x1390135012f0224080134020a04]⟩,⟨2,0x70b78a06320f39ae9fe34,0x110020001111,[.raw 2 0x35fff55 12 0x13502013602340133012c08]⟩,⟨2,0x277f8f163b2574c047d60,0x1100020001111,[.raw 2 0x17fff55 14 0x13c02030401360134012c020a08]⟩,⟨2,0x4480728b6a7c94db0d4d4,0x210010001111,[.raw 2 0x3df7f55 24 0x13502323d7d397d3732340129042728121e0e280d029313]⟩,⟨2,0x12503c5ac9cb4c966e3590,0x1001100110200,[.raw 2 0x1f5f5ff 10 0x13902013b0135012c06]⟩,⟨2,0x102a23cbd224fa8c98f218,0x1011010121100,[.raw 2 0x1d7775f 8 0x138020132022404]⟩,⟨2,0x1e0950177ea7435974a8a,0x101001020011,[.raw 2 0x377dff5 8 0x132020138022404]⟩,⟨2,0xe237b2956ac4f9f6d4c24,0x111001020011,[.raw 2 0x357dff5 17 0x13102013c01380136013402240203020d]⟩,⟨2,0x136d6c98aee841e2a6f54,0x100100211000,[.raw 2 0x37dfd7f 27 0x13d02012a0329012703261e210a1f1e1a0a160188150a1202d415]⟩,⟨2,0x7bc87f5c2993c2ae98a96,0x200100111000,[.raw 2 0x3fdf57f 27 0x13d02012a0329012703261e210a1f1e1a0a160a1201880e02d415]⟩,⟨2,0x19395a99cd7d4888b84068,0x100101211000,[.raw 2 0x37ddd7f 38 0x12e020293394b3802933602de3301c831032b0e2a0e291e1d1e1c1e1a03d616018c150cc01b]⟩,⟨2,0x261822ce717ac4b255afe,0x110101211000,[.raw 2 0x35ddd7f 25 0x12e020a04193c19391936192f012b012a0a191e160a126413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2686.length) := [(0x375178400978aac9d7e20e,12,45),(0x3e106d02ed160977da088,13,13),(0x2a0ced2a1ce7ca14dae400,13,22),(0x28c04bb7d0cf0c9d29841c,13,45),(0x512cce583b3a5614f439f2,13,52),(0xce260dec8a446ee9b3996,13,53),(0x580789a0e8a4ee6240d842,13,60),(0xda8e88026eee41fdc0e0a,13,61),(0x193db37b4b2281f622372c,14,61),(0x4575fb4ed21d7aac6ac5e,16,43),(0x52959881272fa453096a00,16,53),(0x27310c9c9356f36c95952,17,43),(0xa98e8a6d6aafde96d3a8,18,43),(0x67651ec72a35a033fb474,18,61),(0x10e9404e8fde33a2163ba,19,43),(0x59b0fa4a1d6168968b8720,19,61),(0xdd85ba856f6d81a2ca48c,20,40),(0x31a0da6f6d009f4f8c26b6,20,54),(0x395eaecf77b097fe7776a6,21,58),(0x37d32890d7a3daa520ed14,22,22),(0x23541a5bcc2c0913ca27c,22,23),(0x59ad49e9cbe1434fde04c,22,25),(0x1baa6c96256f13099836e4,22,29),(0x515451b9eb2f1947107e18,22,45),(0x8190a8be2bcd5e63bea0c6,22,54),(0x2bba552997399f7fc6ed9c,23,25),(0xcdb9e654b4e231824c0a14,23,36),(0xc04a3ecc4df2e152d5d6,23,43),(0x93c218f9e618c49a62694,24,25),(0x65ff7cb60675956ea0921e,24,52),(0x25c3f15aefb00680aae144,25,29),(0x2bc738848d89b88c1bf7a4,25,36),(0x2d727c1e3c0e25a75a270,25,43),(0xcbcd3b7b7b1a57b7b36d8,26,36),(0x56363648e1e2f17a9c3420,26,61),(0xc263cc6cc6aff8b3a2ecc,27,36),(0xc43353dc6e62c10cb64c18,28,36),(0x858c90c3ef70f3d1c71578,28,61),(0x64d61e35a8069f5ff802e6,29,49),(0xa70e2a9f0a288348fb608,29,52),(0xf4b8fd9da4e27ac7975a,30,43),(0x18f8ad648eb97b86e8dd08,31,36),(0xdaef355e55d8a7ecb5c2c,32,36),(0x20a40e88b93aff73bb018,32,39),(0xdd777259abc47f1accfda,32,61),(0x9a246377fd29e8631885dc,33,36),(0x14bf683cae180ff5f2212,33,52),(0x2fcd77df0ce9abc72ccfa0,33,61),(0x3e94f80f66b865c82cd76a,35,57),(0x4f385474d8c2405d99f82,35,60),(0x879f1d64ea9d8b4b33303a,36,54),(0x3b4a2e61563b454c3ca72,38,59),(0xa11bb6866f9b92b65f3,39,43),(0x838b02c6ea02099960308,39,45),(0x1d7f3bf35dcfeaae4844e,39,58),(0x6064c365a86e1170b73f,42,43),(0x7bfb23d54e7550396d8,43,43),(0x2a6b433ccf215638cddbd,43,55),(0x7bcb5882bb629659322f,43,59),(0x29a3722bf739d4bc482d8,43,60),(0x3c3c13d9560d16a261b80a,45,52),(0x8f722274b28963a358062f,45,60),(0xff292b552a6263a3f134ba,45,61),(0xef27a68ed4a58095561cb,46,58),(0xee36a949b949d1edd75cf,49,60),(0x4a3ad41d62b7d3401a5b40,50,60),(0x9ed11057fff9a2e4db54df,51,53),(0x702238fef7dd4918143cea,54,54),(0x11acd6af76470f4c2c4e0a,59,60)]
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
theorem conclusion : AffineWireTree.Solves t2686 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2686

namespace W113Vega13.C04.N2687
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2687
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2687.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x6e1d8ea,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x5daf684,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x1a293ab,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x2ff68b0,0x210010001111,[.raw 2 0x3df7f55 33 0x1350264397d3719343232192f03270226192532220a1d1e12140d01c80c02931b]⟩,⟨2,0x2bc4ec0,0x110020001111,[.raw 2 0x35fff55 12 0x1350201360134012c020c08]⟩,⟨2,0x1a1b558,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013402]⟩,⟨2,0x1c9e873,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13302013402]⟩,⟨2,0x2f651f1,0x1210010000111,[.raw 2 0x1df7fd5 30 0x133024b3c193a64323230322f642e0427012632220a1c1e181412029319]⟩,⟨2,0x36d9330,0x1000120111100,[.raw 2 0x1fdf55f 10 0x136020c020306012c02]⟩,⟨2,0x39d6dc1,0x1010110121100,[.raw 2 0x1dd775f 8 0x138022404013202]⟩,⟨2,0xc306ba1,0x101001020011,[.raw 2 0x377dff5 8 0x132020138022404]⟩,⟨2,0x39b7160,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13402013302]⟩,⟨2,0x377a589,0x1002101111000,[.raw 2 0x1fdd57f 10 0x1340201390135012c06]⟩,⟨2,0x4ad8697,0x1201101110000,[.raw 2 0x1f5d5ff 33 0x64397d3719343232192f03270226192532220a1d1e12140d01c80c02931b013502]⟩,⟨2,0x221b5aa,0x110101211000,[.raw 2 0x35ddd7f 29 0x13c0133012e06193919371933322f192d012b012a0a190a181e166415]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2687.length) := [(0x366e3,0,0),(0x6c8ef,0,1),(0x6c724,0,2),(0x6cb66,0,3),(0x6cf38,0,4),(0x6cb46,0,5),(0x6c820,0,6),(0x6c8ce,0,7),(0x6c9aa,0,8),(0x6c9b3,0,9),(0x6cc70,0,10),(0x6cb81,0,11),(0x6cd58,0,12),(0x36226,1,1),(0x6cb45,1,2),(0x6d055,1,3),(0x6d0d1,1,4),(0x6ccd7,1,5),(0x6c77d,1,6),(0x6c555,1,7),(0x6c60f,1,8),(0x6c60a,1,9),(0x6cb1f,1,10),(0x6d3ec,1,11),(0x6d033,1,12),(0x365a8,2,2),(0x6cbe4,2,3),(0x6c5f5,2,4),(0x6ca6f,2,5),(0x6cd6d,2,6),(0x6cb5e,2,7),(0x6cb71,2,8),(0x6cb88,2,9),(0x6c8ac,2,10),(0x6cb82,2,11),(0x6c966,2,12),(0x36207,3,3),(0x6c725,3,4),(0x6c9c9,3,5),(0x6c971,3,6),(0x6cbda,3,7),(0x6ccf7,3,8),(0x6ccf4,3,9),(0x6cbda,3,10),(0x6c304,3,11),(0x6c6a2,3,12),(0x42eb7187,3,51),(0x36462,4,4),(0x6ca31,4,5),(0x6cae3,4,6),(0x6caa1,4,7),(0x6cd5f,4,8),(0x6cd51,4,9),(0x6ca52,4,10),(0x6c4f4,4,11),(0x6c805,4,12),(0x364f6,5,5),(0x6ca5d,5,6),(0x6c9e1,5,7),(0x6ca9f,5,8),(0x6ca6c,5,9),(0x6c97c,5,10),(0x6c8d8,5,11),(0x6c9b1,5,12),(0x364c6,6,6),(0x6cad1,6,7),(0x6c98a,6,8),(0x6c96b,6,9),(0x6cb7a,6,10),(0x6cb65,6,11),(0x6ca45,6,12),(0x3670e,7,7),(0x6ca38,7,8),(0x6ca4f,7,9),(0x6cbac,7,10),(0x6cb32,7,11),(0x6cb88,7,12),(0x36428,8,8),(0x6c835,8,9),(0x6ca81,8,10),(0x6cdc7,8,11),(0x6cca0,8,12),(0x36421,9,9),(0x6ca82,9,10),(0x6cdca,9,11),(0x6cc9b,9,12),(0x36474,10,10),(0x6c9ef,10,11),(0x6ca36,10,12),(0x6a1bed21,10,53),(0x360da,11,11),(0x6c474,11,12),(0x363a4,12,12),(0x37ed576,13,47),(0xf696257,16,45),(0x71df5a5,16,53),(0x166cde98,20,35),(0x1c6c6835,20,45),(0x39f9b7b,20,59),(0xb1f491f,20,60),(0x7c78b5,21,53),(0xceac231,22,24),(0x1a2479c,22,29),(0x137a438e,22,53),(0x6c0a32f,22,54),(0x130dcdaf,22,55),(0x191fa52a,24,35),(0xa31cf52,24,60),(0x507564a,25,52),(0x20ca81c,25,58),(0xc5ab6e6,27,36),(0x3ba2b9,28,43),(0x1afa068b,29,35),(0xb410e2,29,43),(0xff7096e,29,47),(0x128b1700,29,55),(0x971f2,30,36),(0x83f0d4,30,53),(0x19d737e,31,60),(0x242187a3,32,36),(0x4426ae,34,43),(0x1f4fb192,34,47),(0x5afdac82,34,55),(0x46c69d51,34,59),(0x65e321bd,35,57),(0x56713a7,36,38),(0x1c7b3d2a,36,40),(0x125d1e1,36,43),(0x48a0f770,36,47),(0x3f316709,36,48),(0x43035ad4,36,50),(0x8338a2c3,36,54),(0x63689323,36,58),(0x7d1febd,36,60),(0xc2e0f6,37,53),(0x28861176,37,60),(0xaaffb7,38,60),(0x364cf0,39,43),(0x19a0505,39,60),(0x3686ff0,43,47),(0xd3d316,43,55),(0x1f3b1f6,43,58),(0x57db6ae1,44,53),(0x160cd770,45,46),(0x17e7fb6f,45,55),(0x3b2df891,46,53),(0x17e8bca5,46,55),(0xafd933c,47,50),(0x230991b,47,54),(0x10dac1e4,47,55),(0x28d86320,47,60),(0x4be4af8f,50,52),(0x9a6d393,51,53),(0xe13772c,52,54),(0x3db1852f,52,55),(0x234115ba,52,59),(0x3eaacac8,53,55),(0x19a7314f,54,60),(0x7171f21c,58,60),(0x16f765,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x58fc1,![1,-40,7,13,28,7,-14,-2,-17,-17,4,24,14]),(0x1e2884,![40,29,-27,1,21,6,-16,-24,-2,-2,-3,-3,5]),(0xe6896,![20,-13,-21,11,2,-8,6,40,9,9,7,-21,5]),(0xe8ae9,![0,27,13,-40,-17,0,-8,4,13,13,12,-37,-22]),(0x10f669e,![3,1,-2,0,1,2,-2,-4,0,0,0,3,-1]),(0x31b28,![26,14,-18,-1,5,22,-19,-40,0,0,-5,26,-6]),(0x6705c,![40,31,-34,0,-14,-8,15,22,16,16,-19,-34,-19])]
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
theorem conclusion : AffineWireTree.Solves t2687 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2687

namespace W113Vega13.C04.N2688
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2688
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2688.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x19d63983cb965dea724960,0x1210010000111,[.raw 2 0x1df7fd5 30 0x13302323b3234019632192f01e12e022b06270126501c46180a1103a917]⟩,⟨2,0x2595fd24244a0951f0d160,0x112010000111,[.raw 2 0x35f7fd5 30 0x1fa3b64394b3601af35062b01263c1c0a1b0a1a14185a0e03a917013402]⟩,⟨2,0x155aa8d3e535bedb244f40,0x110021001111,[.raw 2 0x35fdf55 14 0x135020604013b01360134020c08]⟩,⟨2,0x4363503d5b71354d939620,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0xbf71cc9bc8591fea06e80,0x102010000111,[.raw 2 0x37f7fd5 12 0x1390135012f060134020a04]⟩,⟨2,0xa58f59f4ecf426adfeb80,0x110010001211,[.raw 2 0x35f7f75 8 0x135020139020604]⟩,⟨2,0xe65fff16b6a3a4e3e8dc0,0x1002100111100,[.raw 2 0x1fdf55f 8 0x139020304012c02]⟩,⟨2,0x17f55d5a691d13ec360240,0x1002101111000,[.raw 2 0x1fdd57f 30 0x1340201fa3b64394b3601af35062b01263c1c0a1b0a1a14185a0e03a917]⟩,⟨2,0x73b8646d52ea149ba420,0x1110210000110,[.raw 2 0x15f7fd7 15 0x193b012b01263224320c190b012802]⟩,⟨2,0x12dce5f214e14c583b9a40,0x100210000111,[.raw 2 0x37f7fd5 14 0x1390135012f0224080134020a04]⟩,⟨2,0xcfe11d2d960e6784c3320,0x210100111100,[.raw 2 0x3ddf55f 25 0x323b19340530192d012b1620021d02160c0f3c13012f020c04]⟩,⟨2,0x2ebb54acef03a7b42a500,0x1210100110100,[.raw 2 0x1ddf5df 32 0x323b3c3937372333192d012b0a221820021d0c0f01aa0c6e0a7819012f020304]⟩,⟨2,0x9338e41156283fdb4b40,0x1210100111100,[.raw 2 0x1ddf55f 34 0x1be3b053a05395f340a31642d042b50200216021204102c0f03900c01d71b012f02]⟩,⟨2,0x954cb50ac50ef79e6e260,0x1000120111100,[.raw 2 0x1fdf55f 10 0x136020c020306012c02]⟩,⟨2,0x4dd2a9103a92b3a039800,0x111001020011,[.raw 2 0x357dff5 10 0x131020136020c020306]⟩,⟨2,0x902a7b8b059d120d25a20,0x1111001020011,[.raw 2 0x157dff5 10 0x131020c040136020304]⟩,⟨2,0xb53003f46e87581969b00,0x101001021011,[.raw 2 0x377df75 12 0x1320203040136020c020a06]⟩,⟨2,0x595b840d91e9e87f4dba0,0x100101211000,[.raw 2 0x37ddd7f 40 0x12e0201c83b04f13901e13803a93606d233112b122a22295a1d01aa1c5a1a06d21603a4151ac81b]⟩,⟨2,0xda50ad1c1d7332483aa20,0x110101210000,[.raw 2 0x35dddff 30 0x137020a0419334b2f192e322d022b0227141a0a180a1732160a1201af17]⟩,⟨2,0x173f76ab7fbc2579d16c0,0x110101211000,[.raw 2 0x35ddd7f 27 0x12e020a04193919371933322f192d012b012a0a190a181e166415]⟩,⟨2,0x11d9e55fd4fa3764e266c0,0x1001010200111,[.raw 2 0x1f77fd5 27 0x193919371933322f192d012b012a0a190a181e166415012e020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2688.length) := [(0xaec7b938b70cc99b04880,10,42),(0xf24de841ef9c8e3ed70a0,13,45),(0x44f5aab984c46fbab29280,13,50),(0x42c40227b1009f948dfc00,13,53),(0x35dfe5567cd5b7f0da768,15,43),(0x2843ea5c1ab5ec76657580,15,53),(0x19750c583e166602eecd2,16,43),(0x6fceec0805c5ec94c4aca0,16,45),(0x1dfca45cd83b177254c500,16,53),(0x1fdde70290b41c8a72d08,17,43),(0x16a4eab179b47289c63d20,18,59),(0x3adba007bd5ef3a9fb316,19,43),(0x307dd5d2c0cea5b1cc19a0,19,59),(0x7e8e8b6776646ea9af5260,22,45),(0xa476b4041b929ccdb889e0,22,54),(0x224864e8cd76185a943b80,22,56),(0x186e6a2a17e8dc7eec54980,23,36),(0x7faa7d6e46c98bbf45bfc0,24,35),(0x11bc5cd2ebcb60bca5ca40,24,52),(0x152d363273e9e755302b00,25,25),(0x8208d11995eab501049500,25,36),(0x19e4509b6607ecb6d82c0,25,40),(0x15a3dbb2652cf7a2f461e0,25,54),(0x57bad564bf6c308222da0,25,59),(0x11b2ff3a58f3d994b14bb80,26,36),(0x2b94949661c74540312e2,26,43),(0x12cdd789651598020628300,26,52),(0x104e19d1ab4dac77f6906c0,26,59),(0x6705fd689e320198794180,27,36),(0x896e4e3e674755b55c9c,27,43),(0x419b857240d415c71aad80,28,55),(0xaa41c369a53608d889e9c0,28,59),(0x8a96eb16ca42e4bf3c2c40,29,35),(0x220615f3d2f422767e53100,29,36),(0x8b9a2d9a163cfe4013e3c0,29,52),(0x22812db8a77938e86fc5e0,29,55),(0xfd389be39dd1cf172dbc,30,43),(0x111d16d163ea71f523a020,30,53),(0x1e883d0309d9ea7b64ec6,31,43),(0x1da1c6f26189f042953300,32,32),(0x8d0766268e340e3bcc420,32,39),(0x50764d670c49a7441d4180,32,46),(0x41794cfd3c137d671611e0,32,55),(0x79ef40fb8adc7fde0ae5e0,32,59),(0x41b9cd437921e34a730bc0,33,35),(0x1dc123be5c1dbb6570d360,33,51),(0x3fdffa4be38b1200063380,33,59),(0x173361458830a50d34a97a0,34,45),(0xbbdd6baf0bfeca6687dee0,35,48),(0x28b4d9a8127553294ef120,36,38),(0x31e3a6a15dd181e2631820,36,54),(0xae240300cccfba95a56a0,41,53),(0xecd28de7fde240357d05,42,43),(0xa715f70c79d79378813d0,42,59),(0x1c5b9ee68621f3639775,43,43),(0x88228b5eb789c8bcac01b,43,47),(0xd031055a29c1d326348fa,43,48),(0x92f42119593955af414c5,43,53),(0x36ac95c2d2f322b4c2f2d0,45,45),(0x38739556f308fbc41e5a510,45,46),(0x436f1bd8319fffec1fae0,45,49),(0x990afd28ee79283192eec0,45,51),(0x9df5165dbfcd4fe7a4c60,45,59),(0x4da72ef3e432d26d9cd1f0,46,50),(0x52febba10852e2b95c97c0,49,49),(0x794aee68d6c38548bcf1a0,50,51),(0x1411151533c4a506c9caaa0,51,51),(0xe27333a4135c266307b7b0,52,57),(0x8f498bda069b3808a3adb0,54,54),(0x500dfcef17df274f4ebd0,54,55),(0x38043bca68aa4f423ab7e0,55,55)]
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
theorem conclusion : AffineWireTree.Solves t2688 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2688

namespace W113Vega13.C04.N2689
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2689
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2689.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x29c75bf4f04dea6b32d4,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1340133013006012c02]⟩,⟨2,0x9cde6cdfee6ddd278e66,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201340133012c06]⟩,⟨2,0x37a4092f1f56dbbed826,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013402]⟩,⟨2,0x41449a35b430e109076a,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13302013402]⟩,⟨2,0x7b0e124f8142b911658,0x1210010000111,[.raw 2 0x1df7fd5 10 0x1330201340130012c06]⟩,⟨2,0x7cda219d15edc187fdd6,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x6f8ffd06c2cfcf8ef084,0x1000120111100,[.raw 2 0x1fdf55f 33 0x2933901fa3602f73401fa3301962d062b012632240a1978183c0f04bf17012c02]⟩,⟨2,0x4ac43fcc4aef630d7dc6,0x1111001020011,[.raw 2 0x157dff5 14 0x134013301310601360135013406]⟩,⟨2,0x3a00357af4168204b22c,0x111001020011,[.raw 2 0x357dff5 33 0x1310202933901fa3602f73401fa3301962d062b012632240a1978183c0f04bf17]⟩,⟨2,0x230f463685b5b90d6170,0x210010001111,[.raw 2 0x3df7f55 12 0x13502013701340133020908]⟩,⟨2,0x441c6510ca0a9fb824c4,0x101001020011,[.raw 2 0x377dff5 8 0x132020138022404]⟩,⟨2,0x79fb78aa478e009d6eee,0x101001010021,[.raw 2 0x377ddfd 33 0x132022d3932382d342333022b0298244623021904160215321408100a0a01c31b]⟩,⟨2,0x334ead06c50437563b38,0x1010110101120,[.raw 2 0x1dd775f 33 0x2d3932382d342333022b0298244623021904160215321408100a0a01c31b013202]⟩,⟨2,0xf796a2384a51e46d3a,0x201101111000,[.raw 2 0x3f5d57f 10 0x1340130012c06013302]⟩,⟨2,0x469e74070f4066b2ce4a,0x1011010200111,[.raw 2 0x1d77fd5 17 0x5330a22021d0218021604150f0d012e02]⟩,⟨2,0x5ee53e901a426db03506,0x100101211000,[.raw 2 0x37ddd7f 17 0x12e0205330a22021d0218021604150f0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2689.length) := [(0x7ba2744209708d008f1c,10,28),(0x5430e2f808419ef9aaea,10,42),(0x59b2864292d293d4ebbc,13,45),(0x13afa84a0907e7025a78,13,47),(0xab62fac5c403c2ea071e,13,50),(0xbe3d103a4294303666a2,13,57),(0x2d12a8f144159bf073cc,14,14),(0x3344cb6660da92f3e36,14,43),(0x1451457d468fcd8f488ae,14,52),(0x2765e6efd8b0a40de0062,14,57),(0x21426b7674d81d117a38,15,57),(0x26e71604bdfa90e890e3e,16,45),(0x263b2cf3ea05831464ba,16,53),(0x97fdaa645d461921979a,16,57),(0x3fd671089fca843f9caa,17,52),(0xccd19a5fc41138b25b0,18,43),(0xfa801ba75269d3b19612,18,45),(0x9dbc8f0155d6f5466448,18,52),(0xb67deab01f1ca9d8acc0,18,55),(0x4b37a02420589c0b1ccc,20,22),(0x59f4a91c2ab61d6ed234,20,27),(0x1eafd9660c128d939c41c,20,40),(0x1f6dc7c59d3e41dab484,20,47),(0x675e086189aa45b54e12,20,53),(0x52ae7034fbf8efcb3254,21,24),(0x1dcaf82c02b1dd5184fe,21,47),(0xb02070ed7f67984ed618,21,54),(0x8099a91e561c8b443394,22,22),(0xc233ab3f7f0ae776beb4,22,29),(0x902df13134734a00f1e,22,43),(0x8bec391471215bae1f60,22,51),(0x67c2e1d7ed5b147b5732,22,54),(0x14e523c6b945d670272c,23,23),(0x1654a36eec9311f2f928,23,24),(0x1b5443ae3f4d42dbc3954,24,52),(0x370b71a7a414e07ecf1c,25,29),(0xebdefca7cbc04a005e6a,25,52),(0x96af2985e66e2738f006,26,45),(0xc47416556bc7cb20fcb2,26,57),(0x256245c6f779392772eec,27,36),(0x106e1383c70ba48fad5e,27,57),(0x298ba9b45a639b30e6bbc,28,36),(0xe2688d9fa42ee6dae06c,28,55),(0x2096381802c8514affa38,28,57),(0x11aeeb1f34ee3a2aa058,29,29),(0x5353b11f7f2a85d58d78,29,34),(0xdde94e7248e4b024570,29,43),(0x1f961fb51787b6e587df0,29,49),(0x51fc580a49b1069a36,31,39),(0x20ca614d1544d9585288,32,32),(0xb66c8f9cb422224b850,32,39),(0xc6b9bcb01860f2aa9200,32,48),(0x5ae861b41940e8b4ff6e,32,53),(0x4f6924bf11c2edeeee8c,33,57),(0x4cdbc4eaa8274bfb2f3c,34,45),(0x381b25feba4231e8a7e2,36,38),(0x27b6a58052d5c26629ffe,36,47),(0xa702561d011a97f245,39,39),(0x3deda58c6753febb324,39,43),(0x27964e5ee0be47ce47c,39,53),(0x464762c9411b96f0b25,39,57),(0x1bb5acb61685a160180c,40,54),(0x1f9b7d103f9a84edac4b,41,45),(0x198dc22adb510d6c93aa,41,57),(0x82561a1ee4db124ba7,42,43),(0xb96f7f28ef0032fb863,43,44),(0x13ad146505a1ac12c365,43,47),(0x77c49123a054f12ca6c8,43,51),(0x31be188db885b0f3af05,43,52),(0x2f5bba1dbb53bb828700,43,55),(0xe61737451df981619,43,57),(0x19353ea37d2d2672d0f4d,45,50),(0x49c546eac3b482dffb66,46,48),(0x104c80ae5628be10eeda3,47,52),(0x1a21ffcbb20e34b96d78f,48,55),(0xddf2a08485249fe4ef23,50,52)]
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
theorem conclusion : AffineWireTree.Solves t2689 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2689

namespace W113Vega13.C04.N2690
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2690
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2690.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x13211ad7e8114e34bf07a0,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1340133013006012c02]⟩,⟨2,0x3ebedeb56f3af069161fd0,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13601350234013308012c02]⟩,⟨2,0x194c09b2fecd20b030221c,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201340133012c06]⟩,⟨2,0xe2c5b563ac99b9b7d29118,0x210100111100,[.raw 2 0x3ddf55f 12 0x130020a0401340133012f06]⟩,⟨2,0x762a67b66b94f28be310ec,0x111001020011,[.raw 2 0x357dff5 12 0x13102013601350234013308]⟩,⟨2,0x6bb2b7182bcf3e3f84894,0x1101001020011,[.raw 2 0x177dff5 16 0x1340133013206013601350134020a08]⟩,⟨2,0x84b0dd0f2f2f2b01d16418,0x111021000011,[.raw 2 0x357dff5 12 0x12c02013601350234013308]⟩,⟨2,0x463f5595436cf24d997f4,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013402]⟩,⟨2,0x36303aafe79ee6944e5f28,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13302013402]⟩,⟨2,0x29826995ba2258759a4f48,0x1110010000211,[.raw 2 0x15f7ff5 11 0x13302012b192801261907]⟩,⟨2,0x3aebd1f359b2bbda79354,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x52e893c3bd6a1304d9eca8,0x100010200111,[.raw 2 0x37f7fd5 29 0x1e3819371e3619351e331e301e2f012a3c230a1a0c1655170134020a04]⟩,⟨2,0x27778768bb362d8166a8a8,0x101001021011,[.raw 2 0x377df75 16 0x1350134013206013601340133020a08]⟩,⟨2,0x1c9783478063cfcdfc4c34,0x1101001021011,[.raw 2 0x177df75 14 0x135023401330132080136020a04]⟩,⟨2,0x6fc9eaa1d7e0e4c0ebc50c,0x210010001111,[.raw 2 0x3df7f55 12 0x13502013701340133020908]⟩,⟨2,0x6338302bb0fe2aefbfdc48,0x100101210000,[.raw 2 0x37dddff 25 0x13702012a0329012703261e210a1f1e1a0192160a1202d413]⟩,⟨2,0x4f4414a0fd378f3966008,0x100010020111,[.raw 2 0x37f7fd5 16 0x13601350134013301320a0134020a04]⟩,⟨2,0x1a84ac642edc4108041574,0x100101001021,[.raw 2 0x37ddf7d 36 0x13801350134061936193419310c2b0629012601fa23641814160a0f3c0d03f40a02ac19]⟩,⟨2,0xe040829cd9d538c69b0c,0x1001010201111,[.raw 2 0x1f77f55 30 0x19334b2f192e322d022b0227141a0a180a1732160a1201af170137020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2690.length) := [(0x401f842494d625f04d128,6,39),(0x13c9e91948ffe0307d5076,9,43),(0x215f9f26296d2c27a7f370,10,38),(0xa70c585fb51b9ec5a82d34,10,39),(0x4b2c501c0e96f1ad10020c,10,42),(0x16d5f84cc69efbcd68b1f8,13,13),(0x27facda92ea27b1c493584,13,56),(0x9630dc6126e263ccad4d8,14,43),(0x112de0e764620edcb263310,14,56),(0x13836d471404a74a1fe84bc,15,53),(0xefc83cce861aa977734850,16,45),(0x1258f554b99a64e8c0c170c,16,50),(0xc934e5eb773e43390e6008,16,53),(0x12508d7f392cdb18d9e892,17,43),(0x1294c11a0a01b115afbbc34,17,56),(0x6fb44be50f4b60b39f3d0,18,43),(0x155af9c3fbf85ccfdfe5b90,20,40),(0x53f75b91266542a1022b08,20,45),(0xd8fc17187f03b8f37064ec,20,54),(0x22d183ef9ee2ab927a8ee8,21,22),(0x7dd308be33d581c13f6c4,21,38),(0x4bfa2888c6e7405ba7120,21,54),(0xbec44e2c88450ebf9dbb8,22,23),(0x2bb12de0442d01a4e89bb0,22,32),(0x3f8b462387da85177c118,22,43),(0x173d556ca969bf09396a434,22,54),(0x32438aa6c2233df9b7f70,23,23),(0xd9d516803b6b170fbe4e08,23,24),(0x4de0d74d60d5d0faf1810,23,47),(0x3df7febbb15f3047476738,23,54),(0xd47e4a5d2091cb00c0918,24,25),(0x90e07480f4729e3a09082,24,43),(0xeb2454cf5cde8c342042f4,24,52),(0x41af19b16152a8fb165648,25,25),(0xc73afc088ce8fd4baec5e8,25,29),(0xde1ca0772552ba63ebeb20,25,50),(0x766ea46dfb4e7242b54028,26,56),(0x8d26d7e524b5aab9f5783c,27,56),(0x102e482c148e42d1cf6a728,28,35),(0xaaa0d466aa908a7b3d6a90,28,46),(0xd0946f35e69d73c718ef74,28,56),(0x956c9eb49be22c1c53f4dc,29,49),(0x71e3100a78dabfdf03c034,30,54),(0x1c5a4e0d228c512e26a6984,31,44),(0x4daeeb265e1021f3de29c,31,53),(0x103cbb43fe2643a2fd5e70,32,32),(0xf5cabfe6bb38a8d9c223b4,32,55),(0x2ff290de1146b2fa645230,33,53),(0x164b11680a0a7328c1ee4fc,33,56),(0x50e2124bc7591bde60a238,34,43),(0x43fde5b874bf05684c5242c,34,45),(0xfca19dc2716a51ac3db34,35,41),(0x1494b934cb9a19b5e3588,38,38),(0x3d89aa5440ff6911caf9,38,43),(0x384afc412199c6ff82343e,38,52),(0x32623da87e770ea5721054,38,56),(0x35416e6f503ac06a80810,39,43),(0x1c3826ebbf5717e99dbdf8,40,54),(0x27b5c5246bb8c7f5ed6b26,41,45),(0x58ffd7fb6b2c14ed1125e,41,52),(0x2345f250c243dff28d0548,41,53),(0x3b9e2aa14011788eb2e7da,41,56),(0xa21844550233a1fda2214,42,52),(0x2309108d42b10c93773dd9,43,47),(0x17f578665836d36ec67a2,43,48),(0x1499d5d219d357091a29d2,43,56),(0x1be197cdc74e507f15a5962,45,46),(0x8e7e57d425894574f4b374,45,55),(0x1621f25163b88ce26c6059a,46,50),(0x79b53794a8191453a78e0,46,55),(0x2f7e99dec0e9a272ad9eb72,48,55),(0x10b6fc5aa1264d0b2008ff8,54,54),(0xc219d60a1e262423b49220,55,55)]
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
theorem conclusion : AffineWireTree.Solves t2690 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2690

namespace W113Vega13.C04.N2694
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2694
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2694.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x53a72,0x1200100111100,[.raw 2 0x1fdf55f 25 0x283728353c333c30282e142d012b101802120a0f6915012c02]⟩,⟨2,88920,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1340133012c06013002]⟩,⟨2,44670,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,65330,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13302013402]⟩,⟨2,0x19e5e,0x1210010000111,[.raw 2 0x1df7fd5 31 0x133023237193519314b2f01962e032b0127022632220a1d281c321801e119]⟩,⟨2,79666,0x100101211000,[.raw 2 0x37ddd7f 17 0x12e0205330a22021d0218021604150f0d]⟩,⟨2,20178,0x110101211000,[.raw 2 0x35ddd7f 42 0x12e020a0403c23503f433323207cf2f048d2d152b062a322307b6221e1901e61801e61601b4150cd91b]⟩,⟨2,0x3232f,0x110001011021,[.raw 2 0x35fdd7d 32 0x138020a044b351933642f192d052b032a022932243222321828140a1001e119]⟩,⟨2,46901,0x1011010200111,[.raw 2 0x1d77fd5 17 0x5330a22021d0218021604150f0d012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2694.length) := [(1170,0,0),(2163,0,1),(3511,0,2),(1969,0,3),(2583,0,4),(4209,0,5),(3796,0,6),(3205,0,7),(3708,0,8),(3757,0,9),(2649,0,10),(3951,0,11),(3211,0,12),(0x4aad27,0,36),(1487,1,1),(3618,1,2),(3695,1,3),(3262,1,4),(3605,1,5),(3309,1,6),(2608,1,7),(3075,1,8),(2946,1,9),(3175,1,10),(4368,1,11),(3302,1,12),(1247,2,2),(4911,2,3),(3812,2,4),(3082,2,5),(2850,2,6),(3542,2,7),(3297,2,8),(3128,2,9),(4026,2,10),(2830,2,11),(3524,2,12),(773,3,3),(1986,3,4),(3538,3,5),(3617,3,6),(3119,3,7),(3484,3,8),(3513,3,9),(2253,3,10),(3186,3,11),(2757,3,12),(0x2deaa5,3,34),(1060,4,4),(3447,4,5),(3856,4,6),(4000,4,7),(3951,4,8),(3994,4,9),(2683,4,10),(2530,4,11),(3024,4,12),(827,5,5),(3998,5,6),(3558,5,7),(2854,5,8),(3035,5,9),(3529,5,10),(3310,5,11),(3338,5,12),(1181,6,6),(3116,6,7),(3266,6,8),(3207,6,9),(3535,6,10),(2875,6,11),(3332,6,12),(958,7,7),(2446,7,8),(2481,7,9),(3026,7,10),(5110,7,11),(3310,7,12),(1291,8,8),(2634,8,9),(3308,8,10),(4327,8,11),(3320,8,12),(1343,9,9),(3355,9,10),(4352,9,11),(3357,9,12),(1355,10,10),(3584,10,11),(3058,10,12),(0x3035b,10,24),(0x13503a,10,28),(0x2507c,10,36),(48149,10,40),(0x8db4b,10,46),(0x41248,10,47),(0x50a58,10,53),(0x1a744,10,54),(0x32f109,10,56),(140,11,11),(3232,11,12),(1587,12,12),(45936,12,53),(21522,15,56),(16151,16,45),(4667,20,28),(0x3614e,20,40),(0x3d4ac,20,45),(0x218bd,21,53),(0x1d116,22,34),(2599,22,43),(0x16d6eb,22,51),(0x36bf0,22,53),(55234,23,56),(0x3c771,24,34),(0x7ed9a,24,35),(0x1889b4,24,36),(0x3907a,24,44),(0x750a3,24,55),(0x8e15a,24,56),(92157,25,53),(0x60ccb,28,56),(0x29c22,29,35),(0x134577,29,36),(0x4810e,29,44),(0xe293e,29,47),(0x1a742,32,34),(0x1a13bf,32,36),(13915,32,43),(0x19954,32,46),(0x29a89,34,36),(0x83111,34,40),(77064,34,43),(0x22de74,34,45),(0x198f7c,34,52),(0x4cdd2,34,54),(0x329282,35,36),(20174,35,43),(0x93131,35,53),(55841,35,54),(0xb108b,35,55),(96040,36,43),(0x135aab,36,44),(0x4b4f2e,36,51),(0xfe4ca,36,53),(10923,37,43),(1080,39,43),(0x306ef,40,55),(230,42,43),(12674,43,53),(54160,43,55),(0x3e870,44,45),(0xd9d03,45,46),(0x95dc1,45,47),(0x21a43c,45,53),(0x22e98,45,55),(93791,45,56),(0x3f284,46,46),(0x1df9b,46,55),(0x39ff1,48,55),(71085,51,53),(0xfc047,51,56),(0x4e937,53,55),(0x7c9fa,53,56),(0xb1928,54,55),(72785,55,55),(0x21458,55,56),(0x14cc89,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(239,![24,7,-35,16,39,-7,-7,40,-11,-13,0,-37,17]),(1076,![7,6,5,-1,-6,-40,27,6,-8,-4,0,8,0]),(0x68d70,![0,0,0,1,-1,0,0,0,1,1,3,1,-4]),(1238,![35,15,-30,30,14,-12,-12,26,6,6,22,-40,7]),(1596,![19,-14,-15,27,36,-6,-8,-29,-24,-24,11,40,7])]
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
theorem conclusion : AffineWireTree.Solves t2694 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2694

namespace W113Vega13.C04.N2695
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2695
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2695.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2cb3b,0x1200100111100,[.raw 2 0x1fdf55f 25 0x283728353c333c30282e142d012b101802120a0f6915012c02]⟩,⟨2,0x25f89,0x200100111100,[.raw 2 0x3fdf55f 15 0x13002013701350133012c0207020b]⟩,⟨2,0x37208,0x102001010011,[.raw 2 0x37fddf5 8 0x132020138020304]⟩,⟨2,0x26a7e,0x1210010000111,[.raw 2 0x1df7fd5 31 0x133023237193519314b2f01962e032b0127022632220a1d281c321801e119]⟩,⟨2,19757,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x2481e,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13302013402]⟩,⟨2,7694,0x100201010011,[.raw 2 0x37fddf5 10 0x1320224040138020304]⟩,⟨2,3611,0x1211011000011,[.raw 2 0x1d75ff5 15 0x13701350133012c0207020b013002]⟩,⟨2,16408,0x100101211000,[.raw 2 0x37ddd7f 19 0x12e02053805330a22021d021a02160415140f]⟩,⟨2,56622,0x110101011200,[.raw 2 0x35ddd7f 27 0x1360214380a33192f0f2d012b0a230a2206190218061604122d17]⟩,⟨2,23614,0x1011010200111,[.raw 2 0x1d77fd5 19 0x53805330a22021d021a02160415140f012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2695.length) := [(8294,0,0),(16723,0,1),(16919,0,2),(17081,0,3),(16892,0,4),(17230,0,5),(17759,0,6),(16681,0,7),(17450,0,8),(17490,0,9),(17845,0,10),(17357,0,11),(16085,0,12),(35896,0,55),(8687,1,1),(17632,1,2),(16547,1,3),(17347,1,4),(16776,1,5),(17133,1,6),(16588,1,7),(17036,1,8),(17028,1,9),(17006,1,10),(17155,1,11),(16813,1,12),(8868,2,2),(16813,2,3),(17328,2,4),(16754,2,5),(16809,2,6),(16924,2,7),(16869,2,8),(16805,2,9),(16582,2,10),(16942,2,11),(17287,2,12),(7871,3,3),(17252,3,4),(17102,3,5),(17337,3,6),(16708,3,7),(17190,3,8),(17174,3,9),(0x6ee51,3,10),(17483,3,11),(17415,3,12),(0xf8622,3,21),(0x4b0df,3,23),(0x2e885,3,43),(0x1c40c3,3,44),(0x1d9603,3,51),(0xedc3d,3,55),(7522,4,4),(18227,4,5),(17052,4,6),(17767,4,7),(17421,4,8),(17439,4,9),(18589,4,10),(16591,4,11),(16257,4,12),(8276,5,5),(17241,5,6),(16687,5,7),(17004,5,8),(17007,5,9),(16437,5,10),(17474,5,11),(17428,5,12),(8308,6,6),(17791,6,7),(16882,6,8),(16882,6,9),(16678,6,10),(16855,6,11),(18135,6,12),(8209,7,7),(17254,7,8),(17265,7,9),(17216,7,10),(17537,7,11),(16765,7,12),(8488,8,8),(16958,8,9),(16756,8,10),(17144,8,11),(17603,8,12),(8491,9,9),(16742,9,10),(17129,9,11),(17622,9,12),(7804,10,10),(17309,10,11),(18065,10,12),(92804,10,28),(0x93ff6,10,31),(72616,10,47),(0x1de533,10,54),(0x15b705,10,56),(8468,11,11),(17119,11,12),(7775,12,12),(75519,13,22),(0x84612,15,36),(0x2196b,16,36),(0x25a99,16,45),(75049,20,22),(18619,20,31),(0x9bbfb,20,40),(73053,20,45),(0x2156b,20,54),(0x2d2a4,22,24),(0xfc641,22,36),(70456,22,53),(5618,22,55),(0x4062f,24,35),(2536,24,43),(0xdb81b,26,36),(0x27145,26,55),(0x4f5e0,27,36),(0x1c109,28,36),(0x1bb89,28,44),(0x1bc22,29,32),(79497,29,36),(17132,29,46),(0xbe18d,29,47),(79188,31,36),(0x2f686,31,44),(600,31,55),(0x3ffc3,32,34),(78592,32,47),(63362,33,55),(0x3fe4fc,34,35),(0xd3476,34,40),(0xd04c8,34,47),(0x16152d,34,54),(0x3a01f,34,55),(0x21056,35,55),(0x4ccbd,36,40),(69152,36,41),(0x2372a,36,44),(0x1c411,36,49),(2800,43,43),(0x274cd,43,46),(49235,43,47),(81995,43,51),(10299,43,54),(58679,43,55),(0x2f288,43,56),(15315,44,48),(0xe52e4,44,54),(0x21b39a,45,46),(0xe3ce7,45,53),(0x63fd1,45,55),(45407,46,46),(0xffe79,46,47),(0x8bc84,46,48),(0x6dbfa,46,53),(0x219b92,46,54),(0xba589,48,55),(12083,50,51),(0xd90e1,50,55),(0xd388a,51,51),(0x722a3,51,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1710,![24,10,-15,2,15,10,-40,-16,2,2,13,16,-31]),(425,![20,0,-9,4,40,-19,-14,0,-12,-12,-39,5,35]),(42614,![2,-3,-2,1,2,-3,0,4,3,3,3,-2,0]),(86,![24,23,5,21,-37,22,-33,40,-8,-8,-3,-24,22]),(484,![8,-5,-2,-40,-4,4,-7,-1,-3,-3,18,3,21])]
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
theorem conclusion : AffineWireTree.Solves t2695 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2695

namespace W113Vega13.C04.N2701
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2701
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2701.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0xcd4032296cfe6cac47482382,0x200101011001,[.raw 2 0x3fddd7d 29 0x13c02193532331932192c042b0427052602de220a16140e1e0d01c817]⟩,⟨2,0x7d1f50f7847f6bc0103c394c,0x100201011001,[.raw 2 0x37fdd7d 32 0x13c02323732353233032b032a032902261e1d0a1814160a1550140a0f02931b]⟩,⟨2,0xb57ca74d11878b56c51a5dbc,0x110102011001,[.raw 2 0x35dfd7d 38 0x13c020a0401963a643701af354b33322f192c072b0927032601fa232819141502ac0603901b]⟩,⟨2,0x11c1d938e37be97fff27652aa,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x23f0d02cc73e23be5c6883028,0x101001020011,[.raw 2 0x377dff5 14 0x1320201390137012e020c020a0a]⟩,⟨2,0x7c9e807218fdd3b5c251bace,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1390135013006012c02]⟩,⟨2,0x2499199429c8581350aa2968,0x1010102111100,[.raw 2 0x1ddf55f 14 0x13901360135022402230a012f02]⟩,⟨2,0x39b4ea15f57f6245e09b07da,0x1012100111100,[.raw 2 0x1ddf55f 15 0x193b19391935012b0126190b012f02]⟩,⟨2,0x9662b12fa99ce677be5c5fa2,0x100100211100,[.raw 2 0x37dfd5f 14 0x1300201390135012c022402230a]⟩,⟨2,0x1c8447542d156246edbd9ad44,0x1100101010002,[.raw 2 0x17dddff 33 0x13c0135013306193b19371936142e4b2c022b1928021e021c021a0a1832166919]⟩,⟨2,0x104a4b17febc41c5604668f58,0x1000110121100,[.raw 2 0x1fd775f 12 0x1390137012e020c08013102]⟩,⟨2,0x1c3f5d4fefc3c2596f2a2104,0x1100100110200,[.raw 2 0x17df5ff 27 0x1350133013006323c323919371935192c012b01273223320a1913]⟩,⟨2,0x45012b9659e5210015d5e382,0x111011000012,[.raw 2 0x3575ff7 6 0x12c02012d02]⟩,⟨2,0xb76eb4340b3b98dcba57a154,0x102011000011,[.raw 2 0x37f5ff5 15 0x12f02193b19391935012b0126190b]⟩,⟨2,0x17049530053a40a6f748b67a,0x201011000011,[.raw 2 0x3f75ff5 13 0x12f02193b012b0126320c1909]⟩,⟨2,0xcb39618452d72a81af82498c,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0xe435aeb3770e7dd921cb348a,0x1200010001111,[.raw 2 0x1ff7f55 15 0x13802193b1935192c012b0126190b]⟩,⟨2,0x12f3b69ee61d66abf631ae9ae,0x100101112000,[.raw 2 0x37dd5ff 6 0x12e02013902]⟩,⟨2,0x2633cd7b7a6a49b4d0facd22,0x1001011200011,[.raw 2 0x1f75ff5 19 0x1390135012f022402230a193b012b01261907]⟩,⟨2,0x6fb280e82b1516d43fe329e8,0x1011011200011,[.raw 2 0x1d75ff5 14 0x1390135012c022402230a013002]⟩,⟨2,0x55d1f009e5531e8e875b67a4,0x1001010100112,[.raw 2 0x1f777d7 36 0x3a93702f73503a933193203902f122b032a1419141802de1601b412079d17013c020a04]⟩,⟨2,0x191a582c9dda08d6ba99725c,0x110201001110,[.raw 2 0x35fdf57 34 0x193c012b0127320a19091e3b193a143728351433052f0f2c021804170214020d2317]⟩,⟨2,0x1939cc2b20cc5234eabab0c8,0x1001010110201,[.raw 2 0x1f775fd 25 0x13c0139013701350133022302090e193c012b0127320a1909]⟩,⟨2,0x11d5d0b545aa4425051a6f8c,0x11010101112,[.raw 2 0x3d77757 33 0x193b19371936142e4b2c022b1928021e021c021a0a1832166919013c0135013306]⟩,⟨2,0x56aec278fc6fee8ae3f6aea,0x1110201000110,[.raw 2 0x15fdfd7 25 0x193c19351933012b0127320a190d013b013a01370134012c0a]⟩,⟨2,0x49fb9c3bbae3e02962d55e30,0x110102001110,[.raw 2 0x35dff57 28 0x193c012b0127320a1909023c0239013703350133012c042302070211]⟩,⟨2,0x3de3c45852ccd688d276474e,0x110110200110,[.raw 2 0x35d7fd7 35 0x1c83b01c837193301af2c0b2b032a042909271e101e0f02f715013c01390135022308]⟩,⟨2,0x3fb84ff31daf8dd0ef8f449e,0x1101010000211,[.raw 2 0x1777ff5 32 0x13a013502330130012f0209020d323c193919371935012b01273223640a1911]⟩,⟨2,0x5809b79fa5af31ba59b00862,0x111010001211,[.raw 2 0x3577f75 27 0x1390130012c06323c1939193732351933012b01273223320a1913]⟩,⟨2,0x1c15f2ab5447c01c420a4b7a,0x110211000110,[.raw 2 0x35f5fd7 17 0x192c012b012632241909013b013a013506]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2701.length) := [(0xa8bcb4a2d4ef6ce10b0b379c,10,42),(0x66a3d07a842050a8f374fbd0,13,13),(0x972ddef01f0264a118e8875c,13,22),(0xc31849551a28fce1ce9f9e5c,15,15),(0x2d5ff03779fda924429103c50,16,48),(0x9ed598db5b282888b2c3fa26,17,46),(0x1e2a8dc03ae15c9663d16eac,18,43),(0x3a17dff30c46c9f7604ccc48,19,43),(0xfec41d3fc705a5d8a5f786b6,19,60),(0x8cff5da0e31e9c487e05c1a8,20,24),(0x28815ac7fdc349b12953d624,21,21),(0x2b7661e4d917efe48bae32cc,21,43),(0x26b02dd9527bc1e8ab2ec2760,22,22),(0x4a5933a6adf0b0f8457d01e4,22,25),(0x7a9e5e77f949bb726ef5a4be,22,38),(0x785bf0ca16003fda4326c8d6,22,41),(0x2a28e6f4a2afc9ca94e2b360,23,53),(0xaad032044d5de49e3a992130,24,24),(0x113ff93c8714dbf348011f7e4,24,25),(0x128c973836f2fad5610a210f6,24,52),(0x52b277a133fa9be3a4a53b0e,25,41),(0x5ae6e1ffc6fa74fca95bbe25c,28,46),(0x181fb00002536f510aee20980,29,29),(0x86c0a7712b6df414e19090c8,29,30),(0x2cf521388a18cc9c1603be96,29,39),(0x8619336ef973c117ee4dfb4a,29,46),(0x12894e4346f94e1a6104f704,30,43),(0x1b71e60392e913bfc8a7c21ba,30,55),(0x1a7a63ba30c57abf8eb2cda4,31,47),(0x2400cda8107e105a07a35ee6e,31,51),(0x1d9c0e1e33ca598dc29ec4b4,32,32),(0xd6ccb03d08329bfa3a685f82,33,50),(0xee2a7caded584c3f095e45e8,33,59),(0x7cf1d57550f3dceae447cb7e,35,42),(0x1ed39dae9a4fb9c31e8db600c,36,38),(0x62d9b9632fb006cb5547fe5e,36,42),(0x9bfefd4dc1c19f88720795,38,39),(0x159afd09952552d3aa0038e9,38,46),(0x5e5219e585019a312b852bcc,38,52),(0x4e6c0f2dc3f16509287913df,38,55),(0x5b9b6fa8693e57a485f6a080,38,60),(0x6e11a8a74e659cd1944916c,39,43),(0x879cb250cd42614b521881f3,39,44),(0x38cd44e4d35f77fa609d6a4a,39,53),(0x87483657dba8af4b288b21e9,39,54),(0xd0d5d23ad1279c0b25daf56,39,55),(0x62aa1b3df2999319bfdcaba,41,43),(0x5ac15645e3100cb45d0d08da,41,44),(0x4a4dc15500eafb8e8b077c86,41,49),(0x56727296ba25411201a12a33,41,53),(0x17ef7e36289c9d178c40bc81b,41,60),(0x1089bd7f247007803bc30b7,42,43),(0x88a145bf817c06654521060,42,44),(0x15987e3fb85b6cb3af51d1ec,42,51),(0x4e2d68d5f770936bad622590,42,53),(0x59c089e230647e783eedb52f,42,55),(0x4639a0d6019e1df68452100,43,44),(0x533f29e1ea72e4b66fa90fdc,43,46),(0xe0bb99ceba18dd3db469f17,43,47),(0x4aa72f8b762af0777242721e,43,56),(0x77c6c8fcbb9f2a4b48adb57,43,60),(0x46e4b853cec0351fcfc8ec75d,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2701 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2701

namespace W113Vega13.C04.N2702
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2702
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2702.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x3679e45301bda1f7995652a,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x52cdfef48d3ce69d490810,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x14dc3adf82187104b8b1b10,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1390137012e020c08012c02]⟩,⟨2,0x22d69b590ecb692509f4420,0x100100211100,[.raw 2 0x37dfd5f 14 0x1300201390135012c022402230a]⟩,⟨2,0x77b26630bcbf2fcacea0c2,0x1010210100110,[.raw 2 0x1df77d7 16 0x13c022404013b013a01360135012f0a]⟩,⟨2,0x1a9e8910314009b0fb10058,0x100101211001,[.raw 2 0x37ddd7d 10 0x133012e012806013c02]⟩,⟨2,0x23fbf2ef59144d2d60e19e8,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13302013402]⟩,⟨2,0x1eab009ce8c31ed286fc640,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13302012e020904]⟩,⟨2,0x10b8e2f63170d723b5b36f6,0x1011010200110,[.raw 2 0x1d77fd7 10 0x13c020133012e012806]⟩,⟨2,0x30fda820397526403ba389e,0x1001010101120,[.raw 2 0x1f7775f 12 0x13c013a012e060131022404]⟩,⟨2,0x4a451197ca9881c8051910,0x1100020001111,[.raw 2 0x17fff55 12 0x1380201370134012c020a08]⟩,⟨2,0xf312edb47d7c71961174fc,0x1200010001111,[.raw 2 0x1ff7f55 15 0x13802193b1935192c012b0126190b]⟩,⟨2,0xb26ac49b2314b5672e4b78,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13402013302]⟩,⟨2,0x40eb03b0cf44cdb77dd0b0,0x1001102110000,[.raw 2 0x1f5f5ff 14 0x13502013a0136012c022402230a]⟩,⟨2,0xcb1249fbb52a20951629da,0x110101010021,[.raw 2 0x35dddfd 12 0x131022404013c013a012e06]⟩,⟨2,0x2fb3248222e1c4392bcede,0x1201011000011,[.raw 2 0x1f75ff5 13 0x12f020c04193b012b01261907]⟩,⟨2,0x12c0ab3ae6cdc9af298eebc,0x101001020011,[.raw 2 0x377dff5 14 0x1320201390137012e020c020a0a]⟩,⟨2,0xc5baf992afaf4c4ed71002,0x101001010021,[.raw 2 0x377ddfd 12 0x13202013c0139012e022408]⟩,⟨2,0x19f57f5855d4d396a82dc7a,0x111001020011,[.raw 2 0x357dff5 12 0x1310201390137012e020c08]⟩,⟨2,0x11ecfaaebdec715958d7f76,0x111001010021,[.raw 2 0x357ddfd 12 0x13102013c013a012e022408]⟩,⟨2,0x10257e111d1968a1794244,0x1101001020011,[.raw 2 0x177dff5 14 0x132020c0401390137012e020a08]⟩,⟨2,0x159536972c8920bf1d76a5e,0x100101112000,[.raw 2 0x37dd5ff 6 0x12e02013902]⟩,⟨2,0x5377b51e94fa99a7314128,0x102101011001,[.raw 2 0x37ddd7d 14 0x13b013a01360135012f0a013c02]⟩,⟨2,0x351fe707f0ec1a01e93ba8,0x110101011200,[.raw 2 0x35ddd7f 34 0x1360203a93702f73503a933193203902f122b032a1419141802de1601b412079d17]⟩,⟨2,0xb4eff66eb3b1e637978a1e,0x110102011100,[.raw 2 0x35dfd5f 14 0x1360201390135012f022402230a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2702.length) := [(0x93cef90638d28322369c38,10,27),(0x1096bca1553181d8c74cec0,10,42),(0x2e2488777d30f4e6540690c,13,13),(0xe546bac9e755f4d33cd7120,13,36),(0x5e5af3c165c705ca5cca658,13,50),(0x41029124800836f1816089e,13,58),(0x1db4da8560814ec71814cc,13,59),(0x17a09abf15d7e6d9f0b6c6e,14,54),(0x19f731b4f28f69045482286,15,46),(0x6c178dd4099b19182a48f9a,17,46),(0x463926a44b8ac2b2a9b31c,18,46),(0x3224fcfbb0f4feb3fb21b58,20,22),(0x1b7534fbf85c053ecfdf0c4,20,58),(0x13c883da1db3aee292d30ac,22,22),(0x9ce041134f6a2c1f7ff1a9e,22,55),(0x216302b79252c29a953bf7c,23,23),(0xa4299be0a308c90abfd8c0,23,25),(0x8f25071c67c89b381c16b00,23,53),(0x13ca4ce63dfb6aeb6430598,24,35),(0x463eb7c0be626f99e626cec,24,46),(0xd4a14d7ff9b644f614d3fc,24,52),(0x726a0081afe6f7da609074,24,53),(0x3cde9c866cb4ee6a4481400,25,58),(0x7f27f3652e66b2f14af54a,25,59),(0x5d3eea2ece4c2c3edec83c,26,36),(0x17ee00e4f04202408865d4a,26,59),(0xea894edff74b264dea88560,27,36),(0x2d16459a0e072d5bb5c02f8,27,46),(0x7ea86001382df3116f80b30,28,46),(0x10e0667432c8d8278882fec,29,29),(0x19bdeb8677b01d498c1f8a6,29,46),(0x4ccf78e18a57f3948e0e578,29,50),(0x4a04bd6473861c3370fb2aa,31,44),(0xfb923af3d27808f1002ae2,31,51),(0x39ea7de63a0f8d7a15f9cc4,31,54),(0x1f94b50415b97270359412,32,39),(0x2b9138a807a2df00a441444,32,47),(0x2bc83fc84008f11f96df5a2,32,51),(0x8d27e1219bf651374fc8a9c,33,36),(0x1b3d31d6229f79274cda52,35,38),(0x10c9517a7b9b7a0f9197266,35,39),(0x3aaf1aab2d75031158fdc14,36,38),(0x2608528bd8dea571158675a,36,41),(0x52f4307a7a7597fee87146,36,42),(0x18eef7be155c1e140dd08b8,36,43),(0xfdcdfe5ca3cc0ba48f56c,39,43),(0xb1a619b53e749699b8f66e,39,54),(0x241e09b99a963a3a9b90d8,39,55),(0x196fc3f6496c9df320a2cba,39,58),(0x404e2468317fc8235e5ff49,40,53),(0xdc946051efa00654defa40,41,58),(0x678a42b961f5e9696764,42,46),(0x656eb925270af07b162f79,42,53),(0x1ac31f31bb8d5cc243bef,43,43),(0xd8f2bf8671291d960ff8f1,43,47),(0x1e42a285cf6c1e113284b9,43,51),(0x21353590aa7b5d67d56a11c,43,53),(0xd3a27f9b22e0170d49d8e8,43,59),(0x12d5ccb2ce09d43a1cd6063b,45,46),(0x187d63ffb5d4e1bf6ed84cb5,45,56),(0x580f68b74cae733121da9d8,46,48),(0x8e57ed304be3f113b8939fe,46,55),(0x291d9b99d8cb6aac13a10a0,51,56),(0x45a34f69f089f19e5f1a949,52,55),(0x9caa81d2d19c7c401219225,54,56),(0x1262b38dc291e6cda13202e3,56,56),(0x4850f3646247f394a84cf7e,59,59)]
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
theorem conclusion : AffineWireTree.Solves t2702 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2702

namespace W113Vega13.C04.N2703
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2703
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2703.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x3278b1411716b895287b84,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x54368e2413c3060b684e6,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0xc1bbdf26b4217b1e77b58,0x100100211100,[.raw 2 0x37dfd5f 14 0x1300201390135012c022402230a]⟩,⟨2,0x1bdc0319b6060a9d921fbc,0x100100111200,[.raw 2 0x37df57f 12 0x13002013b01330128020a08]⟩,⟨2,0x4d83bc8741213d1482898,0x1000120111100,[.raw 2 0x1fdf55f 10 0x137020c020306012c02]⟩,⟨2,0x22d66a970045ad686b1696,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13302012e020904]⟩,⟨2,0x30321fe302ff35b52021bc,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13302013402]⟩,⟨2,0x59f3058c33bfbe164eace,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x47557ee2ce89498749576,0x1200010001111,[.raw 2 0x1ff7f55 12 0x1380201360135012c022208]⟩,⟨2,0xc301640f2695df02945b8,0x1001010101120,[.raw 2 0x1f7775f 12 0x13b02220203060131022404]⟩,⟨2,0x437c87375622f450803716,0x1001010200110,[.raw 2 0x1f77fd7 14 0x13b0222040133012e0128020a08]⟩,⟨2,0x57cc0ebcb17e60b01f25e,0x1000110120100,[.raw 2 0x1fd77df 10 0x137020c040131020304]⟩,⟨2,0x1bc66fc5c8b5370b0ed12,0x1000110121100,[.raw 2 0x1fd775f 10 0x137020c020306013102]⟩,⟨2,0x233a48a677cf35d1545250,0x110101010021,[.raw 2 0x35dddfd 12 0x131022404013b0222020306]⟩,⟨2,0x1b32f59cbe262eb674d2a,0x110101011021,[.raw 2 0x35ddd7d 12 0x1310224020306013b022204]⟩,⟨2,0x115fce49cc97db2edce7da,0x101001010021,[.raw 2 0x377ddfd 14 0x13202013b02240222020a02030a]⟩,⟨2,0xaf6c097bfc4f760b8f7be,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13402013302]⟩,⟨2,0x19b48e99c817a3db2e3ae2,0x1000110101120,[.raw 2 0x1fd775f 12 0x13b02240222020308013102]⟩,⟨2,0x54e0aa02dbc66cdad5ea0,0x1201011000011,[.raw 2 0x1f75ff5 10 0x12f020c040136022204]⟩,⟨2,0x24e94e05c519a5227ae5c4,0x111001020011,[.raw 2 0x357dff5 10 0x131020137020c020306]⟩,⟨2,0x2280d63df4dea4eb6521e,0x1111001020011,[.raw 2 0x157dff5 10 0x131020c040137020304]⟩,⟨2,0x1626b68f126abe9cd6e318,0x100101211001,[.raw 2 0x37ddd7d 14 0x133012e012806013b0222020a06]⟩,⟨2,0x13d478916915b0e4d1870,0x100102111000,[.raw 2 0x37df57f 12 0x12e02013b01330128020a08]⟩,⟨2,0x460570b8109ec44f8bbdc,0x100101112000,[.raw 2 0x37dd5ff 6 0x12e02013902]⟩,⟨2,0x3ba4abbf1daf17902b984,0x1001012100011,[.raw 2 0x1f777f5 14 0x13a0135012c022402230a013602]⟩,⟨2,0x4fe78e2f65a0583df7f72,0x110102011100,[.raw 2 0x35dfd5f 14 0x13602013a0135012c022402230a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2703.length) := [(0xeaf6e011bcc6b8a3cf200c,10,27),(0x31495ebeea6c8fa7ad1ae4,10,42),(0x2628ac76da372759f055ec,13,13),(0x5f5caaa5f791fbdd174e6c,13,50),(0xc596318e43f680352e32c,13,54),(0x26effffd760a87ab1bb986,13,56),(0x893ef34878f147593cb040,13,58),(0x37436294b71f6ce939dc14,14,36),(0x1460833d00cb4fcbfc9bd2,14,59),(0x10d5d4b8651c28fb101f76,16,55),(0x1441b4afb575deb82dec5a,17,46),(0x92400966934f11691bfc6,20,43),(0x3a119e0e0fe8beb7ac5c54,22,22),(0x40795bfb50233c581eb6,22,39),(0x3933b9f0751a9d1e44ff4,22,47),(0x64c0b61bcabd4fce6523b6,22,55),(0x3777792d721469e73895b4,23,23),(0x3b16e2afe5b2550e2f9ea2,23,53),(0x8bf351b8df34e59cf28d0a,24,46),(0xf9917d5c48c710ad93296,24,52),(0x3bbcb80e1ab783f1ebfc98,25,36),(0x11b8b087e94748391a02ca,25,55),(0x3e7a15dbfd7fa808ae1eba,25,58),(0xbec1abd6464bd699f361c8,26,36),(0x8b6b33e5998c172f412770,27,36),(0x331b8f80d9f46c3c65194c,28,36),(0x976e03cba71a3621bc6e8c,28,46),(0x251d8d76260127f28f98f0,29,29),(0x11d540bb081c880ae11042,31,44),(0x51cae826a4c069c23f4fdc,31,54),(0x1ae562c827faefeb11940,32,39),(0x3fc22270eadd8a0e834a82,32,51),(0x8d00785f171be0c58c2204,33,46),(0x558f844ce0d283bc3b39a,33,47),(0x673a6d56fd627e3c8ff964,33,51),(0x10d72dff38b045828c5ee0,33,56),(0x179677dfb076d28001b8d0,35,38),(0x6731b8ab9a71c06752b94,35,42),(0x3d31c203dcc523aaca9da2,36,38),(0xfe04291ace1d5cf04b2ce,36,41),(0x167c1e77f6dcf55a2ce5f6,36,42),(0x65eb9f264c2bb008f827c,36,43),(0xb3cf4bbb794f25e7cd171,38,46),(0x4b7a1e9cefff0863f86c,38,54),(0x2045e1b3bf332201d75c6,38,59),(0x16ac9ccbda11aa3b5498,39,43),(0xaf7f00bb88226e85bed82,39,57),(0x1c08274d7847f446bd7df4,39,58),(0x1b53216cd77157001e883,39,59),(0x7db639c40ee469be6e0526,40,52),(0x6334aaae1fbb41ccb089f,41,58),(0x11d789f231ac01958c5d46,42,46),(0xad2c027e04a976521dda5,42,59),(0x17fd0978ced8e2fc94dec3,43,46),(0xe9f99268fdf5a31802cd6,43,47),(0x1c5295c6ee004175e0fd97,43,53),(0x916e64184d439ef8ac0ef,43,56),(0x61c73f246789ba330f7b,43,58),(0x42db1b91afa9534a3dce0,43,59),(0xa7b679c06d7470f8a0e158,45,46),(0x152c877dee6bb03f98c2df2,45,56),(0x1e6db1d588f7060147b2ca,46,55),(0xc8c880fa9429b1c8393682,51,56),(0x19253278adb28277522b5d,52,55),(0x2e5aafb148db8b1508fff3,53,53),(0x179c65d10c274a9c9e546c,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2703 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2703

namespace W113Vega13.C04.N2705
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2705
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2705.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0xd4ecb74be5ac6bce70603c2,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0xe2bc1a55b22c887f614b9ae,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13302013402]⟩,⟨2,0xc2b2adf4c137d58ee85556a,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13302012e020904]⟩,⟨2,0xa4fa65b5f8ab232013bdb4,0x1110010000211,[.raw 2 0x15f7ff5 11 0x13302012b192801261907]⟩,⟨2,0x1273960c2f309358b1b14016,0x1001010201110,[.raw 2 0x1f77f57 18 0x13b013901350130012f0a013a0133012806]⟩,⟨2,0xe1dbfcf23caad92ae530e16,0x1001010101120,[.raw 2 0x1f7775f 16 0x13b013901350130012f0a0131022404]⟩,⟨2,0x353801cff83f9a1af357c8c,0x110012001111,[.raw 2 0x35f7f55 14 0x13b01360133012f01280a013502]⟩,⟨2,0x84aa8d59a6cb07335cb6b56,0x1010010201110,[.raw 2 0x1df7f57 25 0x13b0219370a350533193205300a2f052d012a0e1c08123c15]⟩,⟨2,0x4b4a45eaf99d033c4d63d46,0x1000120111100,[.raw 2 0x1fdf55f 27 0xa3b0a380f3705360a34052d0a2404180217020f020d2317012c02]⟩,⟨2,0x13a03a7d7cad3b4837b007ca,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1390135013006012c02]⟩,⟨2,0xec3942d4188a64ba34ea528,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x2c84c7a24c2083af3fb7cba,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x58857a9c33fc76243220c1e,0x110210001111,[.raw 2 0x35f7f55 12 0x1390130012c022408013502]⟩,⟨2,0x8e5127e4cd2bb97379d0bfc,0x1001010200111,[.raw 2 0x1f77fd5 36 0x3a93702f73503a933193203902f122b032a1419141802de1601b412079d17013a020304]⟩,⟨2,0x1e13d07d2e2d601651b381a,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13402013302]⟩,⟨2,0xc4d22ebba065412ce39bdb0,0x101001010021,[.raw 2 0x377ddfd 28 0x1320201963b012b012901fa24142114170a15461414100a0f02de15]⟩,⟨2,0xc15cd69794250e2fb72f662,0x100100211100,[.raw 2 0x37dfd5f 14 0x13002013b01350133012c01280a]⟩,⟨2,0x16d8f3619abdd7e19cdf460a,0x101001020011,[.raw 2 0x377dff5 27 0x132020a3b0f3a0f3905370536052d0a2404180217020f020d1917]⟩,⟨2,0x1bf2cd0bae44a030f0d3162,0x111001020011,[.raw 2 0x357dff5 27 0x131020a3b0a380f3705360a34052d0a2404180217020f020d2317]⟩,⟨2,0x568021845e60d46daab7dae,0x1111001020011,[.raw 2 0x157dff5 10 0x131020c040137020304]⟩,⟨2,0x25caae5193981dc3e069cfc,0x1001102110000,[.raw 2 0x1f5f5ff 14 0x13502013b01360133012f01280a]⟩,⟨2,0x2d1615f2fb9a830ff66a020,0x1101211001,[.raw 2 0x3f5dd7d 39 0x1280202c53b01c83a01c83504f13301c82f7d2e0c2b07270a26019623058a22140f280d06a01b]⟩,⟨2,0x3ecd69dae03af53031e93b4,0x100101211000,[.raw 2 0x37ddd7f 35 0x12e0202c53701e13502c53303a931642d042b112a08290426281803d616281509fb19]⟩,⟨2,0x8e77ec7baf2ca03b7c8e70e,0x100101112000,[.raw 2 0x37dd5ff 6 0x12e02013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2705.length) := [(0x76b1a871f157fa61b3210d4,13,13),(0xd63fa9fc9da185be45f3dd8,13,25),(0x174b123bfd75d48edc0bb234,13,56),(0x13a633a102b2971a08a17f00,14,36),(0x685c0f1f3c0fb82c9db27e4,14,54),(0x8ce234b7280c2dbc8eb0218,14,59),(0x328adc99a9e3f64d5e8990a,15,45),(0x27d50623d7bd397f84a61be,16,43),(0x588baf72267a042dc28b316c,16,45),(0x8980654d91a27e928e37bb4,18,45),(0x1874a0ddd7c6ed5974994390,18,46),(0x27b9a443f1aba41a2dd36d9e,18,53),(0x716402f45639eccf5780f8c,18,56),(0x1701adb75c2ac41f451a1a44,20,22),(0x1976911ff521c097969edc02,20,47),(0x8e0615b0f3fbf924d8f240e,20,55),(0x6710172edbbda4d2651a710,20,57),(0x1d83916cbf2aa189a1b9c3c8,21,36),(0x63a17af8ceceb7f93529174,22,22),(0x59bcc8c9e81b39551831954,22,55),(0x3afc2a6dbb27d60d609fb1e,22,59),(0x170556daeace961b257ed99c,23,23),(0x49bd2ed9406927865ee3e1ac,23,53),(0x13195a7b9cc4972b757da384,24,45),(0x1b49c09fbb5b6701bf04d5b8,24,53),(0x1c13dc2bf441d661cd742bd8,24,59),(0xaaa07fbd5f54e14ba4080f8,25,29),(0x354596348a3bcbcbe96ace58,25,57),(0x51f551f90716586715ad6f90,26,36),(0x20e47df09397aed8246297ac,26,59),(0x7f3c4124aef7f730da9210c4,27,36),(0x448b76d526e4c1f0e192d540,27,59),(0x2626c7124ea70e62684d3e34,28,55),(0x1ed3325cd8e6bbb9e10739f0,29,29),(0xc8e649a5b6662b1582f220,29,43),(0xb964a22123e9737eee7c4a0,29,55),(0x1cb221408e889c196bf0e020,31,54),(0x15b2612538f6ab845f09428e,31,55),(0x198c5d144c9319b0b5d0dcc2,31,57),(0xd69939f8fde58fa27d2914,32,32),(0x1125bafced2ad76a4f81997a,32,46),(0x335e6c93e4961d0d22045ac,32,58),(0x11b88e11e7645d0f6ae64e2a,33,51),(0x333c087f41e5265530c5546c,33,56),(0x2a17f927e6e6e35920c2cf8,35,39),(0x10e1ca488c31de3b7ab33358,36,38),(0x1281378256227c993539a10,36,43),(0x254c2670fbdf079aa6726ab,38,54),(0x2c217bca02356227691189c,38,58),(0x533be3391da389cbdf7dee6,38,59),(0x4b63e655e366fea49f9185,39,43),(0x24bf4ac24c216ff179505a3,39,47),(0x55833426b58bd916eea2dbb,39,54),(0x6a69ef4441d0ca102f242c4,41,47),(0x10519c2c9431674e6cad072,41,55),(0x4d4957a6af64a0f9c09977e,41,57),(0x7b8746d29a06f5b3f48fe7,42,53),(0xc5f2772820a4619ebe7fe5,42,58),(0x788534e59edcf22b60afa,43,43),(0x8bd93271fbdad227cc4a5a0,43,47),(0x1885d4ca32e54b7c5216bba,43,51),(0x186c9dee107dd244c1067b57,43,53),(0x7a7306ab2eff422ebc86fba,43,56),(0x2b2e3efa601c09d555944c9,43,59),(0x4f02906112a0934a6af7bd2a,45,46),(0x24ae863d6cfe47227cfca534,45,56),(0x15da18a945b9e455227ae7f4,46,48),(0x3ab1e449a301da351be4a360,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2705 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2705

namespace W113Vega13.C04.N2708
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2708
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2708.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x888ca20654009cb7c,0x1210010001111,[.raw 2 0x1df7f55 39 0x13a013901380601963d193b193a4b3701af35019630642f032a01270126322532223c1c03a91b]⟩,⟨2,0x33bdc758bc305c738,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13302013402]⟩,⟨2,0x58377646f6d89cfa6,0x1210010000111,[.raw 2 0x1df7fd5 24 0x13302463d192f4b2e012b0227081e301c2618121201d713]⟩,⟨2,0x538abf35a900f494,0x1110020000111,[.raw 2 0x15fffd5 14 0x13302013901370134012e012c0a]⟩,⟨2,0xccf65eae1b8ab1870,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x3f8863169cbde2eb6,0x1200010001111,[.raw 2 0x1ff7f55 32 0x1380201af3d643b02c53a32373235042a0b2664223c1d3c1c50161e1404bf19]⟩,⟨2,0x2ceb7d9c342d462d8,0x1001102110000,[.raw 2 0x1f5f5ff 14 0x13502013c0139012c022402230a]⟩,⟨2,0x1b2fa145fe601fb64,0x1001201110000,[.raw 2 0x1f7d5ff 12 0x1350201390130012c022408]⟩,⟨2,0x1689ee35ab3072ebd6,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201340133012c06]⟩,⟨2,0xdb0e18356ed5abe16,0x100101211000,[.raw 2 0x37ddd7f 35 0x12e0202c53701e13502c53303a931642d042b112a08290426281803d616281509fb19]⟩,⟨2,0x1ac53cab0f58d0a4e,0x110101211000,[.raw 2 0x35ddd7f 36 0x13a0139012e064b3b4b3832374b351933192f032b032a3223322214190a18461601e11b]⟩,⟨2,0x518a664043c00b88a,0x1001010200111,[.raw 2 0x1f77fd5 36 0x4b3b4b3832374b351933192f032b032a3223322214190a18461601e11b013a0139012e06]⟩,⟨2,0x612ab8aee46c18bfc,0x101001020011,[.raw 2 0x377dff5 14 0x13202023a02390138013701340a]⟩,⟨2,0xd575988983ecba9d2,0x111001020011,[.raw 2 0x357dff5 14 0x13102013a01390138013701340a]⟩,⟨2,0x47473cc5fdd14cb5a,0x110101011200,[.raw 2 0x35ddd7f 32 0x136024b3b4b3832374b351933192f032b032a3223322214190a18461601e11b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2708.length) := [(0x5ed5d26886490b3e7c,10,31),(0x7442c6c1fefb446e18,13,36),(0x2193acfb57a70998d4,13,57),(0x6d4aa3cf04217692b0,14,36),(0x275f5f6ae374a670d6,14,57),(0x36bcec1af8a2e81df0,14,61),(0x23ceed742517ab2eae,15,46),(0x4f95428316e6a9656c,18,36),(0xf49ce14f63be6a4ca,18,61),(0x3364349614e981d34,20,35),(0xe2edbe416de66f62e,20,40),(0xc005292a889f97da,20,43),(0xf548bccc007feac40,22,22),(0x1ee309056d1c34407c,22,29),(0x78f4639a180c33cbf8,22,34),(0x173924294ce439f8f4,22,59),(0xc6ec8178f9f3a14c8,23,23),(0x30829eccf9b603c824,23,57),(0x1b3d779f8e0ff5d0cc,24,35),(0xe7b39066398319088,25,36),(0x50f9e50a553b8b9a,25,44),(0xb12b7ba8b744fb02a,25,47),(0x29095443cf2cc330f0,25,61),(0x93b2c1fba4a95d0438,26,36),(0x1c2c7e84d8f48a0b4c,26,57),(0xe31fbc1473bae36b4,26,61),(0x6ab896777e809238a0,27,36),(0x26084735a968d9384,27,57),(0x34844c5388c734ac4,28,29),(0x36924865d8aee61f4c,28,36),(0x2ae1e255a14afb53d0,28,46),(0x3744de5507e662bf5e,28,57),(0x3f750687e658a6e24a,28,58),(0x464d0629fb02d8da54,28,61),(0x62afdc42dc77e8aec,29,29),(0xb7092c94028c02b42,29,47),(0x7fb49b691559a48ec,31,36),(0x1c0d009084cc2cf30c,31,58),(0x3f83cdacb3b67f98e,32,58),(0x13e97cd2f6a73567b4,33,36),(0xdc3096ca863c5bb4,33,44),(0x244ede1d7816dddf7c,33,61),(0xce93636f97f401c158,34,40),(0x6848e3f65e24a3b70,34,43),(0x3cd32eb18b167aee0,34,45),(0x68364e979fdfb521c,35,38),(0x1f3fac708a44adda,36,42),(0x268ea830731e8d927f,37,40),(0x1dbf47269b800c69b,37,43),(0x85a21aa7b220c966,38,55),(0x83c46e05907deeaec,38,57),(0xd399a83ca189d69c,38,60),(0x37609d6e9e641aa8,39,43),(0x1376c7430dc9c0f0,39,55),(0x616939c1a379334f9,39,60),(0x16d4e5f26a197c2940,40,44),(0xe83b013c734b353cf,40,53),(0x6a633f1c530c7afc,43,58),(0x1eefd28312dd6686d2,44,54),(0x172ecab7b3b5ee28f3,45,46),(0x1f398366eeab179cbf,45,52),(0x400e4b460abe772321,45,56),(0xc90a7002dc7b58c7,45,61),(0x18b4006dd67a2686d1,46,48),(0x37a24a29f384c53a3,46,55),(0x5af3a248953c4925cc,46,59),(0x1a9c7379d7f5f64615,47,54),(0x76c67f3eb36f25adff,47,57),(0x45150a1ef81d1845e1,50,61),(0x154e79ceb021f84e4f,52,55),(0xe32a6a69253395602,52,59),(0x2e6a268878f5584b7e,53,53),(0x3479b3e03e01a74af,54,56),(0x2e5eb7291bf93e080a,55,58),(0x928029bbbf31e6af3,56,56),(0xa797d76dd271b0bbc,56,61),(0x99142b39d8b2b2abe,59,61)]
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
theorem conclusion : AffineWireTree.Solves t2708 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2708

namespace W113Vega13.C04.N2711
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2711
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2711.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,73290,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,16554,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,59243,0x1000110121100,[.raw 2 0x1fd775f 12 0x1390137012e020c08013102]⟩,⟨2,45568,0x1110020000111,[.raw 2 0x15fffd5 14 0x13302013901370134012e012c0a]⟩,⟨2,51326,0x1110020001111,[.raw 2 0x15fff55 12 0x138020a0401370134012c06]⟩,⟨2,12568,0x1000110120100,[.raw 2 0x1fd77df 12 0x137020c0401390131012e06]⟩,⟨2,15008,0x1210010000111,[.raw 2 0x1df7fd5 10 0x1330201340130012c06]⟩,⟨2,63,0x1010110120100,[.raw 2 0x1dd77df 14 0x137020c020a0601390132012e06]⟩,⟨2,91438,0x100100211100,[.raw 2 0x37dfd5f 14 0x1300201390135012c022402230a]⟩,⟨2,0x1ff44,0x110101000210,[.raw 2 0x35ddff7 38 0x13f024b3c02843b03d13901823801c33701c32d042607b6231a1c0e1a5a183417380d058a1b]⟩,⟨2,0x37460,0x101001020011,[.raw 2 0x377dff5 14 0x1320201390137012e020c020a0a]⟩,⟨2,39241,0x101001021011,[.raw 2 0x377df75 14 0x1390132012e060137020c020a06]⟩,⟨2,29579,0x1001102110000,[.raw 2 0x1f5f5ff 14 0x1350201390136012f022402230a]⟩,⟨2,99729,0x1001102111000,[.raw 2 0x1f5f57f 14 0x13402013e0139012c022402230a]⟩,⟨2,14076,0x1001201111000,[.raw 2 0x1f7d57f 23 0x13402013f013b0239013701330130022c042402220313]⟩,⟨2,33952,0x110101011200,[.raw 2 0x35ddd7f 32 0x136024b3b4b3832374b351933192f032b032a3223322214190a18461601e11b]⟩,⟨2,61080,0x1010010101112,[.raw 2 0x1df7757 10 0x1390224022306013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2711.length) := [(1090,0,0),(2565,0,1),(1981,0,2),(1867,0,3),(2234,0,4),(2028,0,5),(1474,0,6),(1060,0,7),(1863,0,8),(1529,0,9),(1926,0,10),(2038,0,11),(2244,0,12),(1417,1,1),(1404,1,2),(1846,1,3),(2353,1,4),(1902,1,5),(1627,1,6),(963,1,7),(1825,1,8),(2008,1,9),(1891,1,10),(1959,1,11),(2127,1,12),(665,2,2),(1910,2,3),(1721,2,4),(1676,2,5),(2567,2,6),(2709,2,7),(1955,2,8),(2756,2,9),(1891,2,10),(1731,2,11),(1453,2,12),(963,3,3),(1909,3,4),(1942,3,5),(1929,3,6),(1923,3,7),(1953,3,8),(1884,3,9),(1917,3,10),(1931,3,11),(1917,3,12),(1122,4,4),(1976,4,5),(1668,4,6),(1282,4,7),(1891,4,8),(1779,4,9),(1902,4,10),(2000,4,11),(2074,4,12),(926,5,5),(1999,5,6),(1917,5,7),(1921,5,8),(2120,5,9),(1915,5,10),(1855,5,11),(1857,5,12),(880,6,6),(2190,6,7),(1877,6,8),(1482,6,9),(1910,6,10),(1940,6,11),(1968,6,12),(1480,7,7),(1968,7,8),(1699,7,9),(1910,7,10),(1894,7,11),(1716,7,12),(954,8,8),(1820,8,9),(1909,8,10),(1924,8,11),(1947,8,12),(559,9,9),(1942,9,10),(2023,9,11),(2250,9,12),(956,10,10),(1918,10,11),(1958,10,12),(0x229008,10,40),(0x1e0968,10,54),(0xd2eda,10,59),(0xe7d59,10,61),(932,11,11),(1878,11,12),(928,12,12),(31987,15,46),(0xddd79,16,35),(0x274ec,16,45),(0x628fb,16,60),(11558,16,62),(0x5c68d,18,36),(0xa3d38,20,35),(27042,20,40),(0x36a6c,20,57),(0x3377c,20,61),(0x2db2f,20,62),(3671,21,46),(25491,25,46),(0x22a78,25,53),(0x1b65b,28,36),(44526,28,57),(0xa4d6a,29,35),(0x1d5d3,29,57),(0x35320,33,46),(0x21daaf,34,35),(0x997d1,34,36),(0x28d13,34,40),(0x80acd,34,45),(0x399f2,34,62),(35392,35,39),(0x336e5,35,47),(0x31279,35,52),(0x83d6b,35,53),(0x685a4,35,59),(76412,36,39),(0x468975,36,44),(0x3a694,36,58),(0x2b71db,36,59),(0x6ea90,36,63),(1230,37,43),(11636,39,57),(0xc2888,40,53),(31449,42,57),(33071,43,44),(52898,43,47),(30248,43,53),(19128,43,59),(2146,43,61),(29009,43,63),(0x380e2,44,44),(0x8bab5,44,49),(0x47df5,44,58),(0x6d995,45,46),(0x9b102,45,56),(96458,46,55),(0x3216e,46,56),(54747,46,61),(0xe7ae5,47,49),(49485,47,63),(0x1bf7b,49,51),(87407,51,54),(0x4662c,53,53),(67336,54,56),(0x135b32,55,61),(0x2e9ad,55,63),(0x3fd9f,56,56),(50230,56,58),(988,57,63),(0x57cc7,58,59),(0x9ff3f,58,60),(0x5154f,63,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(58232,![1,-1,0,0,1,1,-4,1,0,0,0,1,-3]),(1290,![25,34,-18,0,20,1,-14,-40,-2,-1,0,3,10]),(22684,![3,-4,-2,0,4,-2,-1,3,-2,-2,0,3,4]),(896,![19,-3,-39,0,4,-11,22,14,3,40,0,-7,-18])]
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
theorem conclusion : AffineWireTree.Solves t2711 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2711

namespace W113Vega13.C04.N2712
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2712
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2712.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0x5e1e409758e62e9bffec60,0x110101010201,[.raw 2 0x35dddfd 15 0x13e013d013106193f012b01271907]⟩,⟨2,0x6a586dfc35a6b9800eb8b0e,0x100100111200,[.raw 2 0x37df57f 16 0x13002013e02390135012c022402230c]⟩,⟨2,0x1039d1db2f5c811bb80a70a8,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x4361c0ac85f074c4356df6e,0x1000120111100,[.raw 2 0x1fdf55f 13 0x193f012b012632241909012c02]⟩,⟨2,0x1772b0bfee5af4728dbdfc8,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x42e8005fda55770eb282792,0x2001101110000,[.raw 2 0x3f5d5ff 8 0x135020138020a04]⟩,⟨2,0xa1c8dd7910d9115938dcfa2,0x1210010000111,[.raw 2 0x1df7fd5 10 0x1330201340130012c06]⟩,⟨2,0x20d28e132a5d552ca1d2746,0x1001102110000,[.raw 2 0x1f5f5ff 14 0x1350201390136012f022402230a]⟩,⟨2,0x1357deefc0b53ed66700470,0x1001010121001,[.raw 2 0x1f7777d 11 0x13f021936012b01291907]⟩,⟨2,0x5bdccc90f9058edbc735c0c,0x100100211100,[.raw 2 0x37dfd5f 14 0x1300201390135012c022402230a]⟩,⟨2,0x1241d26f1554fb5587ed3046,0x1002010101110,[.raw 2 0x1ff7757 13 0x193f012b01271907013b020a04]⟩,⟨2,0x5dcb4a364fb6d44eba23766,0x1001010201110,[.raw 2 0x1f77f57 15 0x193f012b01271907013d013a013206]⟩,⟨2,0x1c691db82ca2e03aec0501e,0x1000210101110,[.raw 2 0x1ff7757 15 0x193f012b012732241909013b020a04]⟩,⟨2,0x3022913adfe779a64f9f740,0x1100010001121,[.raw 2 0x17f7f5d 32 0x13802413f553a0f370a355534502c062b0f283224121d02191214018c0a731b]⟩,⟨2,0x57696800934f95e8053ae,0x1110010000121,[.raw 2 0x15f7fdd 31 0x13302413f14390f375f34692e502c062b0f283224121d02191214500a731b]⟩,⟨2,0x9e59fa0d4ff6a013fc9096a,0x102101010001,[.raw 2 0x37dddfd 13 0x13b02193f012b0127320a1909]⟩,⟨2,0xdfb1208b2cd0857b89b7664,0x101001010021,[.raw 2 0x377ddfd 15 0x13202193f012b01273224320a190b]⟩,⟨2,0x1212b119b75a147da79f788,0x110101010021,[.raw 2 0x35dddfd 13 0x131022404193f012b01271907]⟩,⟨2,0x87f441988508fd4dcef336,0x111001010021,[.raw 2 0x357ddfd 13 0x13102193f012b012732241909]⟩,⟨2,0x1cb32a4b2ea47b883d1416e,0x1101001020011,[.raw 2 0x177dff5 14 0x132020c0401390137012e020a08]⟩,⟨2,0x138e1cc5a9b259f916615aa,0x101201010001,[.raw 2 0x377ddfd 15 0x13b02193f012b01273224320a190b]⟩,⟨2,0x8b5e40d3d5ca90687c6d948,0x110101020110,[.raw 2 0x35ddfd7 11 0x1936012b01291907013f02]⟩,⟨2,0x14d2064477773533996ab4a,0x110121000110,[.raw 2 0x35ddfd7 35 0x4b3e19390196377d36193301fa2c062b0b2703c2240a1f0a15280d320a03a91b013f02]⟩,⟨2,0x9bda58267545534fe2fc6e,0x1002101110000,[.raw 2 0x1fdd5ff 10 0x1350201390130012c06]⟩,⟨2,0x2ea2f42c8ead163d96b82aa,0x100101211000,[.raw 2 0x37ddd7f 35 0x12e0202c53701e13502c53303a931642d042b112a08290426281803d616281509fb19]⟩,⟨2,0x941c911eab6ddb60f4bd56,0x200101111000,[.raw 2 0x3fdd57f 33 0x12e024b3b4b39193501c8333232192f012b022704266422141d0a181e1601e11b]⟩,⟨2,0x2586754684a3b05e03ca0d4,0x110210000111,[.raw 2 0x35f7fd5 14 0x13e0139012c022402220a013402]⟩,⟨2,0x3784783c418b2ccf7868874,0x112101000110,[.raw 2 0x35ddfd7 13 0x193b012b0127320a1909013f02]⟩,⟨2,0xee55154b1d55939c10ff12,0x110101011200,[.raw 2 0x35ddd7f 11 0x13602193f012b012a1907]⟩,⟨2,0x202e1dc4231af98bd726bb8,0x100101021100,[.raw 2 0x37ddf5f 13 0x13c02193f012b0129320a1909]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2712.length) := [(0x6ed3f1f593f8a7c34af20aa,10,39),(0xb6e63dd8ff985220459070,10,42),(0xeec0d7a5f0e80790291b810,13,13),(0x769fc6c36e605de060513d4,13,29),(0x127063ed2c66fc287798528,13,47),(0xb768105772081571d3ae0e,15,45),(0x12c7642a2631a02eb554b75a,15,56),(0x2139546920daf4ca159ff50,15,61),(0x82dd3465724796b34b77f6c,16,32),(0x3f03cf674a44276351a882a,16,60),(0xfcf8bea2fdb9b8469a7af28,16,62),(0x195e0fe66cbd12e14a748eb8,17,46),(0x805868418de220cd9aec01a,19,53),(0x348f8b6d112b34ce11fe1c,19,56),(0x41bf4503527f82ef8e1fd80,19,62),(0x9b0404548e49f853bfc0950,20,21),(0x568a4084607368b6b3f7c,20,32),(0x14b9fdf85277fba94e149ee8,20,35),(0x79b1dee569b46b89e48b26,21,39),(0x1779c9dc7bf5061ed83e03a,21,44),(0x15c44658dd8921031c25a1b4,21,57),(0x1aa057bea1b792146fce898,22,24),(0x6178b4152d4da15da57a6c,22,38),(0xa63f4753767e757b493503e,22,55),(0x3b99321a2c88828d1ef0b50,23,25),(0x5cd0fe72f0fca5af696c0c,24,35),(0x1ea89015d4efb970f53a970,25,47),(0x46d9c75c43b7dbb9b1bf924,25,52),(0x1c2afb474d8adb4118ac6f20,27,58),(0x955d4ca38b9f753b2ac1834,28,55),(0x46d7e73ff46348343ce54a74,28,58),(0xac06f5b898e0d00fa195a04,29,29),(0x1ca49fca8a91f0f8652e4e2e,29,62),(0x595b76992541312973a7690,31,31),(0x1301f89a37a56bca50c25fa0,33,36),(0x28e3087dc7046c1219f08ee0,33,56),(0xbb179f65024f721f3c080ce,36,38),(0xb51f85a900e9c61f97a6016,36,41),(0x628d2f154f7de40cf852b76,36,42),(0x5f1da53e48c69e97454821b,38,46),(0x48d09172b7dfe0b99744de,38,58),(0x6cd74ac45b27a495aea5c8,38,61),(0x5b2eb5b99c57f00f496084,39,43),(0x2286282659462edbc809164,39,44),(0x1f469e02672fffe1b6baa60,39,53),(0xa8dee20832ee5ca384c4c6c,39,57),(0x278a91a5588ede62b0f353b,39,61),(0x7cf3d9abd4708296b86cda6,39,62),(0x3c2461d10935bc0dfe9bf6,41,52),(0x270fe2fc9e0ae999042963,41,53),(0x2d0ce05ca7b332530b100d8,41,57),(0x53971f3397262e4914325ab,41,62),(0x9b4135a23123040ecdb5c5,42,57),(0x19f7a04f6475bd92bf3812,43,43),(0xcf4ad59302d5a598d532cc,43,48),(0x2f6accbd19727ce39e92014,43,51),(0xc5553e442331a09df12121,43,53),(0x13c0e61e12c6d3bec3b3175,43,54),(0x4a18536ba7f1b434085a801,43,58),(0x241cb88c03fdd5dbdc36fbe,43,62),(0x1bf8b7ab418e33de72b71be8,45,48),(0x2abd66fa21a8fed645e82d48,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2712 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2712

namespace W113Vega13.C04.N2713
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2713
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2713.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x10bedd3a2692dbba9ecd4a4,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x744e8c50555232115588b14,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x7451f16484e54617400dbe6,0x100100211100,[.raw 2 0x37dfd5f 14 0x1300201390135012c022402230a]⟩,⟨2,0xd51da58e44e37d6eaa592,0x110100211100,[.raw 2 0x35dfd5f 18 0x13a013901300601390135012f022402230a]⟩,⟨2,0x582b4f42e08549eafdb8a30,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x2e8c79e8d06987ee6bd1842,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13302013402]⟩,⟨2,0x5df2b6a79bcf3e24543f946,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13302012e020904]⟩,⟨2,0x326e4ca70031dbdf7c6d4d6,0x1000120111100,[.raw 2 0x1fdf55f 17 0x13e0138023701360134020c020d012c02]⟩,⟨2,0x3cf0e427ba236ac7f75c76a,0x100101210001,[.raw 2 0x37dddfd 15 0x13a012f012d06193e012b01261907]⟩,⟨2,0x47d59049f342d17550e78a,0x1001011200011,[.raw 2 0x1f75ff5 18 0x1390135012f022402230a013a0139013006]⟩,⟨2,0x279f19a3d50b1104d07bdbe,0x1011010101120,[.raw 2 0x1d7775f 13 0x193e012b012619070132022404]⟩,⟨2,0x230053c91dd2c2b7b385cba,0x1011010201110,[.raw 2 0x1d77f57 15 0x193e012b01261907013a012f012d06]⟩,⟨2,0x2d76d15a054b3980ce60a24,0x1000210101110,[.raw 2 0x1ff7757 23 0x193e193819371934012b01273224320f013b013a013906]⟩,⟨2,0x76d3b6788c79f5e9cbeba02,0x101001020011,[.raw 2 0x377dff5 12 0x13202013e01370136020c08]⟩,⟨2,0x7b06d1caa9f3ff8c08ad494,0x101001010021,[.raw 2 0x377ddfd 13 0x13202193e012b012632241909]⟩,⟨2,0x9bd3c1e6f6a8dc0ee4483a,0x110012001111,[.raw 2 0x35f7f55 14 0x13c0139012c022402230a013502]⟩,⟨2,0x16a89c357cb4ca3ed84ccea,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13402013302]⟩,⟨2,0x11abe9f1ac71cebfe86757e,0x100101021100,[.raw 2 0x37ddf5f 31 0x13c02693e053a413728350f333731192d012b0a22021d0416080f180d731b]⟩,⟨2,0x2367a2ae4b61800d773804e,0x110101011200,[.raw 2 0x35ddd7f 32 0x136024b3b4b3832374b351933192f032b032a3223322214190a18461601e11b]⟩,⟨2,0x14efc2a81745a1ee2a04c8c,0x100101112000,[.raw 2 0x37dd5ff 6 0x12e02013902]⟩,⟨2,0x2e0166db424d5e654be8fe8,0x1001010200111,[.raw 2 0x1f77fd5 39 0x4b3b4b3832374b351933192f032b032a3223322214190a18461601e11b013e013a0136012e0209]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2713.length) := [(0x6975cd8d087492b1e61de5c,13,25),(0xf807ededcb3cd289ed70c50,13,36),(0x6c2f148c1b32dc30164ef78,13,47),(0xe90ac4508012de9ed4009ae,13,56),(0xd352c6212890a13c1f55456,13,57),(0x13419e0e6428594a85e8f466,13,60),(0x148d4712c506fc8a6b8a2b90,14,36),(0x11b5a96b7234654690e1a370,15,46),(0x212a3787b8e5a3e13ef14246,18,46),(0x2066aa668d5a369f5cb5e12,20,57),(0x192b0647e6d1bb3b3649f404,22,62),(0x222d24f686c0cf17a6f430,23,23),(0x2405795fde8271b8e1eaad20,23,36),(0x11dde82c5a9ee04f3da813f2,23,53),(0x945035022d22ffe787a476a,23,57),(0xd3129adf0c7e8f0ec7ee8ea,23,62),(0x62f7d7100d89d756099c530,24,53),(0x723379f9f785835e6b704d4,24,62),(0x9d4fc981daac468a9d6501c,25,36),(0xe4d84f3c99edc06de30efa0,25,47),(0x1d1ed513c5edb0f28c27db4,25,52),(0x134c9438116d8da3aac71cae,25,53),(0x18431bde5e428e65fb5c4c12,25,57),(0x30884ba87a7993514d025120,26,36),(0x35fe1db69bf2ce1068725d2,26,46),(0x71fb66a6387b583e32b3db6,26,62),(0x10f2ed039e72112899a15cd4,27,36),(0x647007c1a82e9953e99ac7c,27,62),(0x586a80f2dae2e954ab797e2,28,46),(0x99597dfc7c0ba69f9529ec,28,58),(0x3bf68250c9a14fe9b1d7734,29,29),(0xe8c1f60dea7e8d52598f2e0,29,50),(0x11f8c63f0b2f7bc3c78d7164,29,62),(0xa487a1f71fa4389e22df1a6,31,44),(0xfad6b4deb4458b798aa990e,31,54),(0xdc0a45a421806c5ae14540,31,58),(0xbde0821209f4b23840cf236,32,55),(0x64cca1b2dedfd03e334c0c8,33,46),(0x37536a288dcf96bef31be18,34,43),(0x3b4ec6bdeca6139bd91e60c,36,42),(0xdd283ba7ecf5e6bfb417d0,38,61),(0x4d77ed0753046d15236293,39,43),(0xb01dc3d1955cb9ecba7939,39,47),(0xb2d4a3df621df3dda9cdae,39,53),(0x24ee696911d73cd2a609f22,39,57),(0x2097afb292cabc17095af97,39,60),(0x32e813e1ce06da53a506ba9,39,61),(0x79f8fe7c6ddc47f3b2bf24,40,55),(0x1b4dd81d40484ff822833c3,41,60),(0x523ae6e376aa1b0bb922d,42,53),(0x45b15ce77bab4eae2cb55a,42,58),(0x1b8af8463a1e4b51cd1b8,43,43),(0xe9cd443af6a8ef0c5cdfc4,43,46),(0x1172f019a14cdb6c2eba30f,43,47),(0x6c801dfef8592e967bc265,43,51),(0x38d2b92f83fee3a51917773,43,53),(0x2d643edd38518d792ca3cb8,43,56),(0x12056ef59c491668153d37a,43,59),(0x40d443791a58babf5ac50ffd,45,56),(0x17d065721e958354a6b7f25e,45,59),(0x47dc7db5e95ae7ac6d7a600,46,48),(0x33c03ef3c0d33c36d85d8df,46,59),(0xbedf1d9fffbd671f99d90f1,47,52),(0x1b389bbb9530d01b3d247fe,47,53),(0x232b38a1825bf41f0c060c2c,51,56),(0x89d3e14518b35037e32e5a7,53,53),(0x2b17b90afd5782ba50c2293,55,58),(0x637aacef97fcc51579867e6,55,61),(0x2574bcf87c7ab926fd2bd418,55,62),(0x704d17029dbcf33b722356e,56,56),(0x30b5e8d6ac3a8bf07b594a,61,61)]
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
theorem conclusion : AffineWireTree.Solves t2713 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2713

namespace W113Vega13.C04.N2714
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2714
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2714.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x10228507f2f2e5690e30,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x5a2897b68e1f41ccdad20,0x100100211100,[.raw 2 0x37dfd5f 8 0x13002013c020604]⟩,⟨2,0x4fe01ebcbeea44dae5638,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x160929846e4585adeadd0,0x100101011201,[.raw 2 0x37ddd7d 15 0x136012f012d06193c012b01261907]⟩,⟨2,0x63f5e4fc1ed1f99b71064,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13302013402]⟩,⟨2,0x5a3f7a432495550d32b24,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13302012e020904]⟩,⟨2,0x51966d0a9e4eb1d896ec,0x1001011200011,[.raw 2 0x1f75ff5 16 0x1390135012f022402230a0136022204]⟩,⟨2,0x101ea7f975cfd6cf40900,0x1000120110100,[.raw 2 0x1fdf5df 12 0x137020c040139012e012c06]⟩,⟨2,0x368651c13e9c4651f84c0,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1390137012e020c08012c02]⟩,⟨2,0x6eaf0b9e3887b55bef5dc,0x1011010200110,[.raw 2 0x1d77fd7 15 0x193c012b012619070133012e012806]⟩,⟨2,0x364774373b99452f46280,0x1011010201110,[.raw 2 0x1d77f57 19 0x193c1939192e012b0126190b013a012f012d06]⟩,⟨2,0x2b6d23dc3f3aa66eb3070,0x100101211001,[.raw 2 0x37ddd7d 15 0x133012e012806193c012b01261907]⟩,⟨2,0x390c9623ffe29c9797cc0,0x101001010021,[.raw 2 0x377ddfd 17 0x13202193c1939192e012b01263224190d]⟩,⟨2,0xa0072e53f3d1e9e79bc7c,0x101001020011,[.raw 2 0x377dff5 16 0x13202013c013901370136012e020c0c]⟩,⟨2,0x182f4403118c386277960,0x111001020011,[.raw 2 0x357dff5 12 0x1310201390137012e020c08]⟩,⟨2,0x361a02b365d9102661c14,0x110012001111,[.raw 2 0x35f7f55 14 0x1390136012f022402230a013502]⟩,⟨2,0x2670ee197611dc20101d0,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13402013302]⟩,⟨2,0x10ad58d97a3983a7244a4,0x110101011200,[.raw 2 0x35ddd7f 39 0x1360204f13c03903b02f738193702932f02ac2d1c2b122a05bc232819028e183c166e150baa1b]⟩,⟨2,0x65fa8a3f4a815e477f54,0x110102011100,[.raw 2 0x35dfd5f 14 0x1360201390135012f022402230a]⟩,⟨2,0x16cecb92a6a7fa72361fc,0x100101010120,[.raw 2 0x37ddddf 34 0x4bf3b323804bf2e492b06291b26089a242821141701d20d09b015013c0139012e06]⟩,⟨2,0x53a8a2d9ea08f87ff48,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13902012e02]⟩,⟨2,0xd00410068232bbbcd9c0,0x1000210101110,[.raw 2 0x1ff7757 27 0x193c1939193819371934192e012b012732243213013c013b013606]⟩,⟨2,0x1e5241c9c20d52adf6504,0x100101112000,[.raw 2 0x37dd5ff 6 0x12e02013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2714.length) := [(0x20a17ae1cdbc64b589728,13,13),(0x3d27715b9ac500f6eb9b8,13,25),(0x2fb27e750c61f7411f78,13,36),(0x73a6808f081aa27f51f04,13,50),(0x90d827c0ed88142385ecc,13,56),(0x63ac36c0b9c169aa44728,13,57),(0x22e4f71979b0a653c8140,15,46),(0xdaf0f8768376d6e2e7560,15,54),(0x146c51e373ad838cb7750,16,54),(0xe967e97b502211feabd54,17,46),(0xc47b85a7647105c0e5200,18,36),(0x50104219f54bd5ff33720,18,46),(0x1135ad3ea0662c62b8fb38,18,56),(0x1beebb0be3a67819981bc8,20,57),(0x6a24357a470f7ca0b62b8,21,47),(0x11f34c72b51c42999bd57c,22,55),(0x31d40c4e0101c391a4ad0,23,23),(0x43ae7da1a86026d57d328,23,36),(0x6cbfbd6260444646b8420,23,52),(0x10c969895c09974059c900,23,53),(0x6ff5869f42f873a82a48,24,35),(0x4a21df6662143cd88c14,24,43),(0x26b50e4fec4ffc4b55786,24,46),(0x79c3efddad53111340e2c,24,60),(0x11e6b92ce74f2692de3960,25,36),(0x46a9e7a5e01b93d8dad00,25,47),(0x188171c4a0a1acb2022580,25,57),(0x1dc6ab72f114d0d1999ad0,26,36),(0x5c8833d0a28b58846c31a,26,46),(0x1fd2f4ee607adc6ee51a18,27,36),(0x71a46e88fd170c9d318fa,27,46),(0x2722a0623bff44e59c91c,27,60),(0x113a9aa64e8e9f2ebe1068,28,60),(0x1762fa5ea835a1c613ac4,29,43),(0x147a896c1a4551540b4314,29,50),(0x54b2b892c5ac80f5a51f0,29,60),(0x10b2767d5fdcc97a7aa92c,31,44),(0x162cf9375c7df91eab0fe4,31,54),(0x13c679d074b9dfb06a440,33,36),(0x34f53f4c3a3e1745b680c,33,47),(0x2e18afd916b968bbd660,35,38),(0x229df0de5df3e3c4900a4,35,39),(0x73b5736b7d141536ce910,36,38),(0x2cbbbde5d98d6a4ea40f8,36,41),(0x2f4e9446efe60e80fcae8,36,42),(0x4cfd9064098dccb1bdd0,38,54),(0x568729a0e8316ba4dec0,38,57),(0x41c92658b296e25f045c,39,43),(0x8ad3bda845b54b5778c,39,47),(0x1db1babfcd39479f36372,39,57),(0x1037d137e7e03a1450ae,42,46),(0x15c0b9263a10d5341bc1d,43,46),(0xb3e571f56ec82293242,43,47),(0x2cad7daaf757ff9b1d10,43,51),(0x46c875b8e4aae52ac526a,43,53),(0x2fe77f6774d390939077a,43,56),(0x21c8c867e19a83afd48b2,43,60),(0x2fac37289b493dae4e1bb7,45,46),(0x23df1b95f59760fe9acc5c,45,56),(0xa1a47ad973a514ef7d44e,45,59),(0x181585ad5cf91cfa879d26,46,48),(0x2b7a6e28432986ed729b0c,46,59),(0x2cf0510d9105f32da4d41c,47,52),(0x39fd2ccc54b31f3b022be,50,56),(0x330d5647d97fc5e7f5d522,51,56),(0x2797717a22840bac30621e,52,59),(0x2e402a6f2c4c6c4d0fbd80,53,53),(0x6d210ce3cc1ba5bc40f1a,56,56),(0x9fb93ca4f1a14f6811226,56,59)]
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
theorem conclusion : AffineWireTree.Solves t2714 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2714

namespace W113Vega13.C04.N2716
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2716
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2716.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x5b75ce6b9b0ff1441d88,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13302013402]⟩,⟨2,0x275e4b4f5df799de1818,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13302012e020904]⟩,⟨2,0x321e66d6848b31fa38f8,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x3149e7c06d76eba9f4c8,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0xe0e99009e86927927d8,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802013302]⟩,⟨2,0x3915bd32aede47cb3398,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13402013302]⟩,⟨2,0xa230aad0a9c7d4103a30,0x101001020011,[.raw 2 0x377dff5 12 0x132020137020c020a020308]⟩,⟨2,0x80c7563b50f98de21948,0x1000120111100,[.raw 2 0x1fdf55f 10 0x137020c020306012c02]⟩,⟨2,0x942b24986702277127f0,0x100101211000,[.raw 2 0x37ddd7f 35 0x12e0202c53701e13502c53303a931642d042b112a08290426281803d616281509fb19]⟩,⟨2,0x496ead7cd7ad030f3628,0x111001020011,[.raw 2 0x357dff5 10 0x131020137020c020306]⟩,⟨2,0x3e51b5155a61997d898,0x1110001020011,[.raw 2 0x15fdff5 33 0x13a0135013306143a23370a361e2f0a2c012b0220021f101c2418061606145019]⟩,⟨2,0x21857ab664660ba10880,0x110001021011,[.raw 2 0x35fdf75 28 0x13a024b37323532334b31192d012b032a0229012664180a0e01fa17]⟩,⟨2,0x1389827cf1ac0e9cd90,0x1001010200111,[.raw 2 0x1f77fd5 36 0x3a93702f73503a933193203902f122b032a1419141802de1601b412079d17012e020a04]⟩,⟨2,0x1029f37bd8436d6944c0,0x1011010200111,[.raw 2 0x1d77fd5 35 0x2c53701e13502c53303a931642d042b112a08290426281803d616281509fb19012e02]⟩,⟨2,0xa21999e07e036cc7320,0x1011010201111,[.raw 2 0x1d77f55 25 0x12a0329012703261e210a1f1e1a0192160a1202d413013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2716.length) := [(0xd8a68b7f3c629539846,13,58),(0x8f4203e657a8d8aec4c0,14,53),(0x3d1d31336e6045e0763a,14,58),(0x153e2a69a2280ef19c70,15,36),(0x93e9e466f9bf02933f8,15,58),(0x19c2bcfcadabacb5937f0,16,45),(0x18470be5a9b5729156a0,16,58),(0x17244336cdf6c73aaf70,17,36),(0x481d2f250a399430720,18,43),(0x2a5c496a8650b7444008,18,53),(0x828b934c1382ec109bc0,18,56),(0x170e0b460b2659e93e090,18,57),(0x68dea30ae1c7f20de3e6,18,58),(0x30309de1c86fee581d10,19,36),(0xc4ccf542d1aa53ceec5a,19,58),(0x39e8b19d77c9969202e0,20,22),(0x4c31fb8975fda434c1d0,20,28),(0x9a00c195ee7bf12a3c0,20,32),(0x7eec44c698f70c15de30,20,40),(0x126e567789a78c3e3a260,20,47),(0x791f9d5c62074f5747c0,22,22),(0x27d18862aa788c0dd1b0,22,24),(0x117eb0cd98298dda06120,22,29),(0xf0f6e38cca59bc029c00,22,34),(0x2eeaa2b956b3e8f9f520,22,56),(0x44538d4ef399414663f0,23,23),(0x14620770dfa317b288c8,23,47),(0x245278fe5eb3277ef1e50,23,53),(0xf9d9f8f3c9d4f2cc9f0,24,31),(0x91b5c205c119a4ef45a0,24,40),(0x1af84f0f403a922663930,24,45),(0xcd17d5e78a380fea3fc0,24,52),(0x15611ff511f052be82e8,25,54),(0x5dc34e409f839afbb798,25,56),(0xa57e9295de4bef0f8a50,26,36),(0x146077b525b550191c8a0,27,36),(0x2bff0d2003a2b661230d0,28,36),(0xf9bd3df95620fc554738,28,58),(0xaf6d2e00e1b6878b9fa0,29,36),(0x15508376fa09f48276e00,29,40),(0x167c33ad18e0354bb630,29,43),(0xb11195b7f7e9353e8d08,29,47),(0x47870cfbe77b3c860b48,29,53),(0x148a4ce9d4268f1577f50,29,57),(0x166b67124564437a579b0,29,58),(0x2bb3ad4bf10462322e88,31,44),(0x7db8e1a60866071ddb28,31,47),(0x4a80a9899bc633f5a968,31,55),(0x103ce73119d9f16da0ac0,33,36),(0x592de7b3f8495a0404e8,33,58),(0x75d69d435fad984deb8,34,43),(0x3eb7bd885e31339f5200,36,38),(0xf50c7a1252f33f03b10,36,43),(0xd8b994a71339a60dd3a8,36,48),(0x51e5558899231dd6d5,37,43),(0x17bdce285569c0d8aae0,38,54),(0x2af8f1c786c2fe5b0d8,39,43),(0xfa630c50782c528fc94,39,47),(0x1796d9282186991ccbb8,39,54),(0x123e4e47d24c51865398,39,57),(0x387e610d9b0afb0ccd0,41,45),(0x6f3fb51a7422000567b,42,58),(0xd219579bbfb2ace8f87,43,47),(0x768311ab336cc9f208d,43,51),(0x4ac3c53c16e5088dd3b7,43,53),(0x1d7675d6de9777cfc8ee,43,56),(0xa0050c00b753c9d5a3,43,57),(0xa7f9898bda5ae9840820,45,53),(0x336e211baca11ead18a4,45,56),(0x1c885abf7e7ba615b9a90,46,48),(0x10b957d65c6cfbb10742c,47,52),(0x10b2a802676f96476d2b4,50,52),(0xb244fd74cea345b02504,50,53),(0x583bad2faee95640f920,51,58),(0x282cfdf75c66ad9ea844,54,55),(0xd34b79efec6ec8e704a8,56,56),(0x2e9df6c4425f0c9731200,56,58)]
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
theorem conclusion : AffineWireTree.Solves t2716 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2716

namespace W113Vega13.C04.N2719
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2719
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2719.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x1cf371ed635db5759cfed17f8,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13302013402]⟩,⟨2,0xa70ff85fb8fae93b1a51cc62,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x29aed82a37d59655acb8e2476,0x1210010000111,[.raw 2 0x1df7fd5 22 0x13302193c64324b2e1928042701261e1c1e1801c811]⟩,⟨2,0x5f2f5abd2f94284cb684eb220,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x12de877033c2161d5384333d0,0x1200100111100,[.raw 2 0x1fdf55f 21 0x283c1433142d012b021210110a0f280c5511012c02]⟩,⟨2,0x1b854259979cac550bb5e456,0x1002100111100,[.raw 2 0x1fdf55f 29 0x4b3c463b4b364b35052d032b041d22183e16041101960c01a517012c02]⟩,⟨2,0xb40b44a1db7f1b0d39cf31ba,0x1100010001211,[.raw 2 0x17f7f75 31 0x13802193b053a23372836413505311e2c012b0e20041d1c160215280a461b]⟩,⟨2,0x2757531fa5f2169fa7329d648,0x1000120110100,[.raw 2 0x1fdf5df 10 0x137020c04012c020304]⟩,⟨2,0x2444168aa21b68c1bf36e4b10,0x110101021100,[.raw 2 0x35ddf5f 17 0x13602053c0533021d0419021802160a0d]⟩,⟨2,0x1e37dca3f991ed559905885a2,0x110101011200,[.raw 2 0x35ddd7f 43 0x1360202ac3c04d83b07843a01963803c23302ac2f02ac2d242b1f2a04d82301be1a02e819049c1615a51b]⟩,⟨2,0x64c6351c43fdfc1004d8ee64,0x1100010001121,[.raw 2 0x17f7f5d 33 0x13802413c37376e3541345f2e782c092b37280a24281d2a19281405940a028e1b]⟩,⟨2,0x1380c08d3f0e2225c18b7887a,0x100010021111,[.raw 2 0x37f7f55 14 0x138013701310203080135020a04]⟩,⟨2,0x12e43fa6326e0f9d1a9115560,0x1002101110000,[.raw 2 0x1fdd5ff 31 0x13502553c323b3c386e3619330a3101a02c022b0a1d041b22184e1601aa19]⟩,⟨2,0x51eee8a650690644f173c0cfe,0x100101210000,[.raw 2 0x37dddff 25 0x13902012a0329012703261e210a1f1e1a0192160a1202d413]⟩,⟨2,0x192d491957ce2a459c11cab0c,0x100101211000,[.raw 2 0x37ddd7f 35 0x12e0201af3a4b37643301e1314b2d032b022a062932220a1d01be1650151e0f05a31b]⟩,⟨2,0xffe962618097ba290d9da4c,0x210101011100,[.raw 2 0x3dddd5f 33 0x1360201b93c323a23356e336e2f012a01271419401614130a120a0e140d01d21b]⟩,⟨2,0x77bd0b4eff6cb3f3d492003c,0x1002110100100,[.raw 2 0x1fd77df 8 0x13a020131020304]⟩,⟨2,0x416a37427163f2133d01518e,0x1002110101100,[.raw 2 0x1fd775f 8 0x13a020304013102]⟩,⟨2,0x10da9903e198555300e073e5c,0x1001210100100,[.raw 2 0x1f777df 10 0x13a0201310224020306]⟩,⟨2,0x99a2cfdb7ab735c960b89218,0x1001101120000,[.raw 2 0x1f5d7ff 14 0x13502013801370131020a02030a]⟩,⟨2,0x4b83f6b45db9d4a9d3084b0,0x1111001020011,[.raw 2 0x157dff5 10 0x131020c040137020304]⟩,⟨2,0x589620be93d439df27a10394,0x100100211000,[.raw 2 0x37dfd7f 27 0x13c02012a0329012703261e210a1f1e1a0a160188150a1202d415]⟩,⟨2,0x721f73e98da680c60ec086b8,0x110100211000,[.raw 2 0x35dfd7f 38 0x13c020a0402ac387d3702ac2f7d2e182b0e2a1420461a461901be1703cc15321278110bdc1b]⟩,⟨2,0x115861ae41026dd13673e92a,0x201101010001,[.raw 2 0x3f5ddfd 33 0x13b027d3c01af381933042b06270326322401962328190a160a0f04a60a01fa19]⟩,⟨2,0x2caeae8ef077bb1e42bad6a36,0x102001010011,[.raw 2 0x37fddf5 10 0x13202013a020a020306]⟩,⟨2,0x1608cf1ce47c39eec3a0b3ea0,0x110201010011,[.raw 2 0x35fddf5 10 0x131022404013a020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2719.length) := [(0x1f71b07e9415d0bec18e5ec60,13,13),(0x3c9b91d985cf120a834b5241c,13,47),(0xcb7c6a9dcd5007d2b7ad29cb8,13,56),(0x61ea0d6686951af8368535fc,14,14),(0x2f5cb4106a3e61b132dd03a4,15,60),(0x1735d22a54bf3e870c1a92c18,16,45),(0x28a18095e6ba3b139e15097da,17,60),(0x1e16c8b821bf775645586c3c,18,43),(0x17f10693e999fbf1c304bca76,18,51),(0x1ba10ab5195c5c1ade05bc600,18,56),(0xcc4d243b7c2d59cc1279aa4e,19,45),(0x96988fca167d6c0c96a882148,19,60),(0xa78fa0117e58dc205cb84c64,20,21),(0xa7fff012e0d9f803dd83ce7d0,20,22),(0x8808c8232b0afb4c15a6b105c,20,55),(0x3a89d50397eebba783cb1ade4,21,29),(0x4df212e7926ec346b37110cba,21,58),(0x2f46965466082378713f6a8e0,22,22),(0xc08115044b860fa2d86e9d0,22,24),(0x94391a479828074300b4ec24,22,31),(0x412e8003db083bd3e0f0f192,22,43),(0xd153aab42d22d6d360310c7a,22,55),(0x17b9644f92b948d911d97f28c,22,58),(0x1bc340887d8d5f0365e241da4,23,23),(0x8f475d3060495e5f6004bde4,23,24),(0x4d53578ea3a2ecfe367c5bac,23,43),(0xd852fcea9d2e8f25d8fe5d82,23,45),(0x1baf1a71d6918e0b797ed7a8c,23,53),(0x164bf7059c150a1027556b570,23,55),(0x167796ba73bbd0b83d8c6b574,24,52),(0x68a18164de1e41e5bf1a2cdba,25,53),(0xf905458536e7e0008d1216b80,26,36),(0x11af4db0dc652920d49a01b3e6,26,60),(0x1fab57b3cf19cf30416cca550,28,29),(0x9c6f0398809122aad0c81237a,28,60),(0xdc942618acbdac7577b6d1b4,29,32),(0x1456007e11b513242c714039c,29,33),(0x97ce951eb2a3618b60a0518de,29,50),(0xde66f8777dae9416e07f115c,30,55),(0x157a61f5720143762049e1e38,31,31),(0x2c9d8461d7303bb7e4c93bafc,31,32),(0x3cece6ecf661f94f7ef76d69a,31,55),(0x7643678fd7c78161dc01d7062,32,54),(0xd530e5c842010d4e65d2ff42a,32,60),(0x8e956ae5fd65aa2d5a5d67824,33,36),(0x18f961cfcb7fa4ad8e9eec58c,36,38),(0x45f1809022426346a6a0e2818,36,41),(0xa0358493318b0460e487d73e,36,42),(0xf5e8e6645ddc96107cb4fe92,36,43),(0x14d3292aa519ea88123f6be90,38,53),(0x15707a1fc7c8b2ea0cb9861d,39,43),(0x369698f3582d2378d03f7b09,39,51),(0x1bd54597f42973cf8a243e7d2,39,54),(0x1bbe8ab4e71f59851ffe65fc8,39,59),(0x14829a621c89af75d7624c74b,40,41),(0x5519cd361bb53d75430c9fe3,41,54),(0xe949cec5ac21362373c3b36,42,43),(0x96899b54bdebb567cd617fca,42,54),(0xd65268e530261c82b262ad08,42,60),(0xfcb0a8dabe6876d679b1304,43,51),(0xba6224f589d9d58f2a2ff94d,43,53),(0x134851a566d23f88aa176795c,43,56),(0xef858d2ebde5ccf10b03f3e2,43,57),(0xbe9a35ee55cd1595a209d452,43,60),(0x7e6db9d5b3a38d320a14b0715,45,45),(0x88c972a4f36651b42b63f548,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2719 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2719

namespace W113Vega13.C04.N2721
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2721
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2721.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x8a60010379cfb87ad3b38,0x102001010011,[.raw 2 0x37fddf5 10 0x13202013a020a020306]⟩,⟨2,0x3314ceb9f44c5a394faac,0x101001020011,[.raw 2 0x377dff5 14 0x13202013701340133020a02030a]⟩,⟨2,0x134ee4c274621e8b1c244,0x111001020011,[.raw 2 0x357dff5 12 0x13102013701340133020308]⟩,⟨2,0x13e0152f1f0642f088104,0x111001021011,[.raw 2 0x357df75 12 0x13102030401370134013306]⟩,⟨2,0xd72fa140954a322c8b84,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1340133013006012c02]⟩,⟨2,0x886a6fb9b5e2c4c8210c4,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201340133012c06]⟩,⟨2,0x654f5fb73b5b47c24e40,0x1000120110100,[.raw 2 0x1fdf5df 12 0x1370134013306012c020304]⟩,⟨2,0x1f02438281abee442465c,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13701340133020308012c02]⟩,⟨2,0x20ce067be537156184aae,0x1110201011001,[.raw 2 0x15fdd7d 38 0x13d0204a63a01af3906b937643008cc2f302b082902932802de22461d01961c04a6140f8519]⟩,⟨2,0x15716da7baa44d7864f94,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13302013402]⟩,⟨2,0x74fbf6a472cf715b5ad28,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13302012e020904]⟩,⟨2,0xba1c254c1e0332ed47b6,0x1110101011002,[.raw 2 0x15ddd7f 31 0x13d0201e13b01e13902ac37193202932f0b2b012a0a1c02b6160a1204a615]⟩,⟨2,0x2b300cf16c652e6698b10,0x100101210000,[.raw 2 0x37dddff 25 0x13902012a0329012703261e210a1f1e1a0192160a1202d413]⟩,⟨2,0x24219610b7a8fa5b1070,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1340133012c06013002]⟩,⟨2,0x6177478fbc3bef71e0c28,0x110101011200,[.raw 2 0x35ddd7f 30 0x136027d3a323332324b2f4b2d032b032a32233222141a1e19321602c519]⟩,⟨2,0xb1a4f3e0eeea0c944d08,0x1001010200111,[.raw 2 0x1f77fd5 32 0x7d3a323332324b2f4b2d032b032a32233222141a1e19321602c519012e020a04]⟩,⟨2,0x284a59e74fbb664baea68,0x1011010200111,[.raw 2 0x1d77fd5 35 0x1af3a4b37643301e1314b2d032b022a062932220a1d01be1650151e0f05a31b012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2721.length) := [(0x100b2bee54e53a780360c0,3,15),(0x15a3879cb01244d64d480,3,42),(0x259be93fdd18f9b38257c,3,55),(0x3ad2028d2a9805e64dd0f0,10,31),(0x840d90da31decfe3b5f70,10,32),(0x9c4a19a22522504e3be74,13,47),(0x2f4cab2e22557bfa134c8,13,61),(0x19f5692146c238d012f1c8,15,36),(0x416eb821b917b8f09a4d0,16,47),(0x139e6c4671a4ec6780f06,19,61),(0x493de4d27fde1bdd98ea0,20,22),(0x1f2f1a04ef07c7ae00362c,20,40),(0x30d2fe80f9487fa964f30,20,55),(0x5620c0482882d711f84e0,22,29),(0x258668dbeb6515654066c0,22,34),(0xc1dda2e8f84f287c3da0,22,36),(0x3bf04c1c316c9795ef7b8,23,36),(0x3662a0c71d82508016730,24,36),(0x485661be5f31fecdaad2c,24,61),(0x61819689a9b635c20c2c8,25,56),(0xf0a84a2428ee0b245d7c0,25,58),(0x414f5a6a636ff54b3f304,25,59),(0x9f75c5ca57b2f5984519e,25,61),(0xf995fc2bd9c1861640430,26,36),(0x382efa88f3ee94290163c,26,47),(0x44be00f9a7353566fcfb0,26,61),(0x7f92e434f16fd0516d20,28,36),(0xee13c8478e238f546032c,28,46),(0x5b42fbd8ec8910658aecc,28,57),(0x1776f81bebce57d8fc3000,29,34),(0xa0d186c2828a4406d7628,29,40),(0xd5a66c6b42e2c2e34b08,29,43),(0x18f1021490394dd962396c,29,47),(0x1743d95655b2e4d13fe9d8,29,61),(0x57d1a424eb1555617d1f0,31,36),(0x8cca725842d79f6f2e824,31,44),(0x48167b94512236f6c210,31,55),(0xc9e5a164ecbf2ce28e6f4,32,44),(0x2363cce7642dbbb073580,32,46),(0x10e93d7a7283044bf29544,32,57),(0x1472998a89d769cb303810,34,34),(0x588a6921213c20d2d70b0,34,43),(0x3b3c43f6fb41a63d521c0,36,38),(0x404ee46e5340d3e626360,36,42),(0xa3417d24c85a14ed58ee8,36,45),(0x5cc04a521e599de708be,38,55),(0x3641bafc452b4ceae5ec,39,43),(0x9750ad396e8b56c7e45c,39,47),(0x122b33efdcc3e09fc27f0,39,54),(0x1821ee0f993aeb5d0902,39,55),(0x1fd07c489bf2a3564c8fa,41,47),(0x1a2b5c314adb1aef8d664,41,61),(0x12b6b98ad0ca629abe86,43,43),(0x3218a9a8cdbef70f376e2,43,47),(0x5a2e4d676658f70b7874,43,51),(0xd2c13b21eed5f4b54f32,43,57),(0x1749a32906bae4894406e,43,58),(0x35cb753b45e499d65aee1,43,61),(0x14111b9ec4da16d81dd2a2,44,54),(0xe024a6c2200203905fcc,44,55),(0x2ba2e479cfbd37f5a7850a,45,46),(0x1d7f274b246cd9153bc714,46,48),(0x512948bc5e05b3851d554e,46,50),(0x1d739dec8ed3122dc3c28,46,51),(0x159ba39a458b6e438f0716,46,55),(0x72dccec63df7254bf8d24,46,56),(0x18ec472ec40306627a6296,52,54),(0x3fcddfc462e54db644518,52,58),(0xad8368c65b21990637ba0,53,54),(0xbd5b8936b13819de0dbdc,54,54),(0x33c069d52505bd62a5316,54,55),(0x1ae036cde9defa7994bbaa,56,56),(0x2323b3ace29fab4562e813,56,61),(0x115d41e57152119f10df6,58,60),(0x97e08cbf13edac0d7c694,61,61)]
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
theorem conclusion : AffineWireTree.Solves t2721 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2721

namespace W113Vega13.C04.N2722
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2722
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2722.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x176f477ffc79d92e35e,0x100101011201,[.raw 2 0x37ddd7d 16 0x136012f012d06013d01340133020a08]⟩,⟨2,0x22916ea2e1c91cdf5a,0x1000120110100,[.raw 2 0x1fdf5df 12 0x1370134013306012c020304]⟩,⟨2,0x16089f01febb698792,0x1200100110100,[.raw 2 0x1fdf5df 12 0x1350133013006012c020304]⟩,⟨2,0xed04afa0f74e336e66,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1340133013006012c02]⟩,⟨2,0x2e94f8873d54d24de54,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201340133012c06]⟩,⟨2,0x96144c70cf852db6e6,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x7be6bb59e7f83f0d94,0x1200010001111,[.raw 2 0x1ff7f55 35 0x138024b3d323a01af394b357d310227082619250196220a203c1d321c02de0a03db1b]⟩,⟨2,0x15d4b87a0dfbfc93808,0x1210010000111,[.raw 2 0x1df7fd5 33 0x13302323d4b3b323401af3201e12e0727032664220a1d3c1c321801c80303db19]⟩,⟨2,0x21c4d795f068603bc48,0x1100020001111,[.raw 2 0x17fff55 12 0x1380201370134012c020a08]⟩,⟨2,0x6b938c698c46133ea4,0x1110020000111,[.raw 2 0x15fffd5 12 0x1330201370134012c020308]⟩,⟨2,0xf9129a7bbbcd585a2c,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13302013402]⟩,⟨2,0xea9c8abfe2b641554c,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13402013302]⟩,⟨2,0x8dd74e14cabd0ca2fa,0x100101210001,[.raw 2 0x37dddfd 18 0x1390133012806013d01340133020a02030a]⟩,⟨2,0x2c0403ceb29b3cb57e,0x1000110101120,[.raw 2 0x1fd775f 14 0x13d01340133022402030a013102]⟩,⟨2,0x1cea90e9c83ac2821bc,0x110101010021,[.raw 2 0x35dddfd 14 0x131022404013d01340133020308]⟩,⟨2,0xcbd757b65fd3c0b3d0,0x1002010100110,[.raw 2 0x1ff77d7 14 0x13d0134013306013b020a020306]⟩,⟨2,0xb14db40db5403b6350,0x1002010101110,[.raw 2 0x1ff7757 14 0x13d01340133020308013b020a04]⟩,⟨2,0x8c00f55a4b967c5b12,0x1001010200110,[.raw 2 0x1f77fd7 16 0x13d01340133060133012e0128020a08]⟩,⟨2,0x11477151f2294851f6e,0x1001010201110,[.raw 2 0x1f77f57 18 0x13d01340133020308013901330128020a08]⟩,⟨2,0x7476ca8e921b8d8030,0x1011010201110,[.raw 2 0x1d77f57 18 0x13d01340133020a02030a01390133012806]⟩,⟨2,0x6e1876efa9d96fb6c6,0x1001010101120,[.raw 2 0x1f7775f 14 0x13d013401330203080131022404]⟩,⟨2,0xeb911155a442aa4974,0x111001020011,[.raw 2 0x357dff5 12 0x13102013701340133020308]⟩,⟨2,0x1a75160b675ac6bbd4,0x111001021011,[.raw 2 0x357df75 12 0x13102030401370134013306]⟩,⟨2,0xf157778ca96d073670,0x110101011200,[.raw 2 0x35ddd7f 38 0x1360204d83d02ac3b02ac3a01963803c23302ac2d0c2b112a321a01f01902ac1678120def19]⟩,⟨2,0x1f5c1db3d5896515394,0x100100111200,[.raw 2 0x37df57f 6 0x13002013c02]⟩,⟨2,0x1c1e9e02872869e9eb0,0x201001010011,[.raw 2 0x3f7ddf5 14 0x13202013a0133012e020a02030a]⟩,⟨2,0x12f4be61e1a0dda1d5a,0x112001010011,[.raw 2 0x35fddf5 8 0x13102013a020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2722.length) := [(0x20c238933e1ba1fea56,3,38),(0xf2ba6148690c5bf95d8,10,31),(0x1e2b791f355b567e7c,13,13),(0xe2d18f8b618e424d74,13,23),(0x121bab66f1c0babc8e8,13,36),(0x390e1631c318062f81c,13,47),(0x5aa735a8c14910538d6,13,54),(0x81f0c2723201b3769a6,13,56),(0x7351cc88d719178d776,13,59),(0xacfc1929d94357c96c,14,54),(0x24dd77978649862ba18,15,35),(0x24df6b959fbda8bdd2a,18,56),(0x26e1157673692ee425c,21,36),(0x10b3c1c41fb1f61a7a8,22,22),(0x24e811dbc156b6e73a6,22,57),(0x223e87842f311c2688e,22,61),(0x27a3c5552575adf7ea4,23,23),(0xfa2316c2b8a49f5ebfc,23,36),(0x33adb5bb10b586cfa,23,52),(0x1ab307c3163193bdf1a,23,53),(0x2fb61bb5259585ac9f8,24,46),(0x47a8e5cbe5b8bab1134,24,52),(0x11b1e1a8167ae250aa8,25,54),(0x464be9bbd8eb803f36e,25,59),(0x50915e0ad6b2b3b93ac,26,36),(0x1b13ac5ce4d3e76f09a,26,46),(0x7b9744dabc12a9baf04,28,57),(0x2e56edb3cfbb1e319e0,29,29),(0x23ef6cc595bdbe2c874,29,50),(0x74c1f5f93767e95fb14,31,36),(0x473d39b39c3838db744,31,44),(0x4288a3f9d10af0b4f70,31,54),(0x17ccc49906284b0bed0,32,56),(0x13e14373e05abe11490,33,36),(0x56f05c0766609049b40,33,51),(0x147e005852ed47fb208,33,57),(0xa98da24b5166ffd9e8,35,38),(0x389cadd53f40ab47626,36,38),(0x18921eab8e53262eda8,36,41),(0x1c343bdd9bcfd73c8e4,36,43),(0x2ed7bb19557f66950e,37,43),(0x34dc123ca2d58c256a,38,47),(0xf8bcdf98c82182fbf,39,43),(0x1eb5943efdc91df164,39,47),(0x5504d0794490a635d5,39,54),(0x6bed695fa461caad17,39,60),(0xcab3005a4a516f6f0b,43,46),(0x5de50100f831d6c2da,43,47),(0x275970f24b6ca12e2b,43,52),(0x804be0422c91fbf415,43,53),(0xe4e45114b96e7bc526,43,56),(0xef1a299503b5e88b23,43,58),(0x1658e525053a7d48cc,43,59),(0x237ff5a926dfac4005f2,45,46),(0x1186fa11f0fca34f8bfe,45,51),(0xfebaec9f0c213faa48,45,57),(0x4de40d7c2f18d3bcc24,46,48),(0xeb6827d1badd8e7861c,46,54),(0x1692ed8d5284bb3fdca5,46,59),(0x8908f84a9b5ff4595a,51,51),(0xae918a473f68a3c0b7c,51,56),(0x1315d686713fea3a76b5,53,60),(0x9e79464a51e33eee955,54,57),(0x1849552e49aaf47b872,55,55),(0x5088c8661423c4de0a4,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2722 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2722

namespace W113Vega13.C04.N2723
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2723
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2723.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x37a767fdb53b5de5fe5cac20,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13302013402]⟩,⟨2,0xfc25f859137ef586b639a9c,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13302012e020904]⟩,⟨2,0x17a98c680c653ec9068920c6,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x27fc7aa18bff309220aec438,0x1000120111100,[.raw 2 0x1fdf55f 27 0xa3b0a380f3705360a34052d0a2404180217020f020d2317012c02]⟩,⟨2,0x39bf6d10b47e7de9739c02c8,0x1001010200110,[.raw 2 0x1f77fd7 16 0x13b013a0132060133012e0128020a08]⟩,⟨2,0x3bfc47b26175c0a57ecb1572,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0xad15484e17ad61f84071850,0x100012001111,[.raw 2 0x37f7f55 14 0x13b0136022f012d080135020a04]⟩,⟨2,0x92f8975ad6712955cef5dd0,0x110012001111,[.raw 2 0x35f7f55 14 0x13b01360133012f01280a013502]⟩,⟨2,0x220820c50f864ebd6df9d520,0x1001010100120,[.raw 2 0x1f777df 14 0x13b013a01320601310224020306]⟩,⟨2,0xc2981f71f992ed45415b634,0x1002110101100,[.raw 2 0x1fd775f 8 0x13a020304013102]⟩,⟨2,0x2512bb64a602b0e6f28ca976,0x1001210101100,[.raw 2 0x1f7775f 10 0x13a0203040131022404]⟩,⟨2,0x1947f44e75a21dcba698e78e,0x101001010021,[.raw 2 0x377ddfd 28 0x1320201963b012b012901fa24142114170a15461414100a0f02de15]⟩,⟨2,0x1978feabb0e369f0e2da7b00,0x110101010021,[.raw 2 0x35dddfd 14 0x131022404013b013a0132020308]⟩,⟨2,0x44c70ed0f0cfaffef2f3e7e,0x110101011021,[.raw 2 0x35ddd7d 14 0x1310224020306013b013a013206]⟩,⟨2,0x1319cf6169736923ee1ed790,0x1101001020011,[.raw 2 0x177dff5 12 0x132020c040137020a020306]⟩,⟨2,0x6977632bbbc955714e6674c,0x1111001020011,[.raw 2 0x157dff5 10 0x131020c040137020304]⟩,⟨2,0x4739042918d5b835c03fc74,0x100101211001,[.raw 2 0x37ddd7d 14 0x133012e012806013b013a013106]⟩,⟨2,0x13b9c0c0f31147e1247662ea,0x1001102110000,[.raw 2 0x1f5f5ff 14 0x13502013b01360133012f01280a]⟩,⟨2,0x13dd6a4e9cbecefa093cd002,0x1010010201110,[.raw 2 0x1df7f57 33 0x13b02193a19397d3705330191320f2f142d052a021d421c02193012020e02b11b]⟩,⟨2,0xf5c201785d527989e99ee70,0x1101211001,[.raw 2 0x3f5dd7d 35 0x1280203903b4b3a039039058a334b310a2b02290d270a2601fa23058a22500d07cf19]⟩,⟨2,0x14c45e21c9862d82e3607a2a,0x100101211000,[.raw 2 0x37ddd7f 35 0x12e0201af3a4b37643301e1314b2d032b022a062932220a1d01be1650151e0f05a31b]⟩,⟨2,0x8bccc54404766e5ffc572f4,0x1001100110201,[.raw 2 0x1f5f5fd 14 0x13a0131012d06013b0136012f06]⟩,⟨2,0x161a0aa8d4cdd7b4184ca2a,0x110102011100,[.raw 2 0x35dfd5f 14 0x13602013b01350133012f01280a]⟩,⟨2,0xe7bdb81b961a66ab347056a,0x102001010011,[.raw 2 0x37fddf5 10 0x13202013a020a020306]⟩,⟨2,0xa931b04abd2ea4c5e1bad98,0x112001010011,[.raw 2 0x35fddf5 8 0x13102013a020304]⟩,⟨2,0x74d4881778b155f996f94e,0x201001010011,[.raw 2 0x3f7ddf5 14 0x13202013a0133012e020a02030a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2723.length) := [(0x1a2af83cf4c1a3e0c2bd63bc,13,13),(0xa3fc8c93bae5733887b1bf4,13,23),(0x45d8036def0b6a03835ed768,13,56),(0xa76bf901757349b5a62c7db4,15,45),(0x6dabdccdc3615ba6ba2e770,15,56),(0x5dd1a3e727f837f31c79dfc,16,22),(0x4ed3c569b9e603458cb4132,16,43),(0x23a49117d182419a51aecc4c,17,46),(0xb682cf2b2be158861de166c,17,53),(0x2f9eac90dda50318eef77ea0,17,57),(0x1474badef1a57ee468304c8,18,45),(0x1550b6ab0f95c6f5d06391ac,18,56),(0x17be45fe56e5514188ee311e,20,47),(0x207a7af43a33ffe138e92e88,20,55),(0xff1c23cbf56478df96f4688,21,58),(0x2413bab3584977016535cee0,22,22),(0x2ecf6439438574f13ae469c,22,30),(0x32bce9e9aa1ffb70fecaeae,22,39),(0x5ba6a221ef67f356151069dc,22,59),(0x4d3fba0cd047836d7a8ef6bc,23,23),(0xf968d7cb40d4245af20ab40,23,24),(0x898a8d909db17629f743666a,23,53),(0x1db804acf2c74a41ad56ce56,24,52),(0x4c4edafd431bcbb4ef26d5ee,24,53),(0xc7d07fafde32a3df2670b688,24,59),(0x23cf0db7d75326b8f7c26d02,25,51),(0x1233b7d4b9fecce621f0d976,25,53),(0x43caab9ba7218e4890e53708,26,56),(0xc7cd2b06c27b7ba034fc508a,27,59),(0x4f92c0f1f3af9d8a9659d80e,28,55),(0xc36ba3487bab6b09bbdf52ec,28,57),(0x19e1db65dc6804eb15b0733c,29,29),(0x6bd722e533492769481cd36,29,47),(0x15963d547a9ab812fb7db914,30,51),(0x2a375dbf5f1b2e88c0bf28d4,31,31),(0xa6b9f91c6ee5608c4ae0246c,31,54),(0x2d4f20021d797e9a8c9c85bc,31,55),(0x330bdb493e989575f321a7ee,32,48),(0x8342a695e79aad13f6c79228,32,51),(0x174222a5458aeade4a282d5a,33,56),(0x16c2b0e3f2ade75487ee6d86,36,38),(0x28a8f2e3d7df85fedc55e6ee,36,43),(0x1ced75048a6dcd0e249235d,37,43),(0x5b189853f2de2996543f175,38,46),(0xf504dc1a1d1105a14d376e1,38,47),(0x23f13033a2c490315324a41,38,52),(0x4e8e198823cf26f7e8b19f4,38,54),(0x81736a639527fd7b01d4248,38,57),(0x168bd5a538fb7038566a9a14,38,59),(0x31cdfa939c6aa7d6e2a88,39,43),(0x21ac79cf196132a0690226,39,53),(0x1a025a3b5a671b59c782bbd,39,58),(0x905b78e68dc541a655216e8,41,45),(0x1dd5302e232e3aa007fd091,42,47),(0x3c76bbbcc4d2ced23712a34,42,55),(0x7a73f2baef0ae17f154036,42,57),(0x160008b1b4ad1bb687cacf0c,43,47),(0xa7c3f5f45ccdf3c8e3ad798,43,51),(0x10be83bf3c7ae2fb3962f9ea,43,52),(0x2d41b6b0fe54abd979b24026,43,53),(0x1306d10a813ad001a294ccb0,43,56),(0xf19eee4e515a7ba28a8b3ea,43,57),(0x1505180efcc85aa3382ef649,43,59),(0x116eb38deb8ca9c76df5e5b97,45,46),(0x57c638a4e7a92e518aabc778,55,55),(0x57e4f487651f92168b59342e,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2723 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2723

namespace W113Vega13.C04.N2725
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2725
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2725.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x154720f3c30e967ac,0x101001020011,[.raw 2 0x377dff5 14 0x13202013701340133020a02030a]⟩,⟨2,0xbfacaa1434886ca5,0x111001020011,[.raw 2 0x357dff5 12 0x13102013701340133020308]⟩,⟨2,0x2c5c2e97625a0689,0x111001021011,[.raw 2 0x357df75 12 0x13102030401370134013306]⟩,⟨2,0x8a2a2552b0e32332,0x1110020000111,[.raw 2 0x15fffd5 12 0x1330201370134012c020308]⟩,⟨2,0x671a1d36d16c9045,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x38d1363db25c33f9,0x1110010001112,[.raw 2 0x15f7f57 12 0x1330203040138012f012d06]⟩,⟨2,0x5cb088e01ac9789a,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201340133012c06]⟩,⟨2,0x8ceedf0cb8a7b15,0x1200100110100,[.raw 2 0x1fdf5df 12 0x1350133013006012c020304]⟩,⟨2,0x7afb1b6d8e2558f,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1340133013006012c02]⟩,⟨2,0x229eadc191aecaf3,0x1000120110100,[.raw 2 0x1fdf5df 12 0x1370134013306012c020304]⟩,⟨2,0x46490627b7d6d857,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13701340133020308012c02]⟩,⟨2,0x2cb445ad24e5b6fe,0x110001001211,[.raw 2 0x35fdf75 30 0x1390203044b37323532334b31192d012b042a0129012664180a0d01fa17]⟩,⟨2,0x7dbc3bc0004d83c,0x1101110200,[.raw 2 0x3f5d5ff 39 0x2f73901c83801af3701af35019632192f0d2b062a02c5280c260196180a1105bc190133020304]⟩,⟨2,0x8006909f0e3929c,0x21101110000,[.raw 2 0x3f5d5ff 8 0x138020133020304]⟩,⟨2,0x18466fac4d835fd4,0x1121111000,[.raw 2 0x3f5d57f 12 0x1370134012c020308013302]⟩,⟨2,0x75144ca374da753c,0x100101211000,[.raw 2 0x37ddd7f 21 0x12e0232380537053537330532022a121a1a166e11]⟩,⟨2,0x47aeb5006c2ab6be,0x110101011200,[.raw 2 0x35ddd7f 34 0x1360203a93702f73503a933193203902f122b032a1419141802de1601b412079d17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2725.length) := [(0x24aae221ac8ec239a,3,17),(0x15a6facd775f679e8,3,18),(0x263105fb3e600eca8,3,26),(0x350e3468d7eda36ce,3,28),(0x8d9282088d9f5daf,3,38),(0x3c3fe6856feb6706,3,39),(0x3be2217cd0eaefd6,3,41),(0x183410b6565c9e5f0,10,28),(0x6482507babda9098,13,29),(0xf500399a74c97d20,13,36),(0x1dee4decd0104886,13,44),(0x32ec9d8a398ddfaee,13,47),(0xc30df1f5761db7e2,13,52),(0x2bba65c2cb0829b58,13,57),(0x5a8ddfae52fd69fc,14,53),(0xce81ea4002db1ee2,15,57),(0x2e79d56aaf645de2a,16,57),(0xfff40816b84b6f40,18,25),(0x688a1a5c468c19f0,18,35),(0x5f862357ec1e992bc,18,36),(0xea11220140e6854,18,43),(0x399757703f81de20,20,22),(0x188c1af533b215fc,20,43),(0x54e9da8ffb6d61d8,22,22),(0x19bd543835c02577c,22,29),(0x321e1161c63ce8768,22,47),(0x6bc847ceb698edb4,22,56),(0x966cfe3bbead220,23,39),(0x7d2972b92ad9cad6,23,51),(0x2a8a74e4075c3ac52,23,56),(0x52948b94dd15bd28c,24,36),(0x1e004a139db30b10e,24,52),(0xc7957515adfb990c,24,53),(0x5b1f07d8fdbb0c34,25,29),(0x2217895eebf853ce,25,37),(0x36bd92b0a07eba3a,25,47),(0xbab472fb6cebc824,25,51),(0x125a4619b95c097a4,26,36),(0x336ecbe6fe98adad4,27,36),(0x3610798c5ebeb2db8,28,36),(0xc710be55520379f4,29,29),(0x194b55df5bd6de78,29,43),(0xcc4929bb5e10f172,29,44),(0x4bbc7be694917ea6e,29,46),(0x1471173f6be6d90a2,29,52),(0x135584966d06c7f0,29,56),(0x23ba52f2c0a4ad196,29,57),(0x190a6311b2cbbc6f4,32,57),(0xb0bf89d7a9085f554,34,34),(0x3ebfa9c5cb50e4d2,34,43),(0x2b61f02ff377dc0a6,35,45),(0x15f096ab5ba5b11a,36,38),(0x30c51219926fb242,36,41),(0x94708a8a56217fe4a,36,47),(0x21c3ea93611a84c22,36,50),(0x3c53171cd64234bf,38,52),(0x50310ac9c10ca96d,38,55),(0x14a8e5b794e24d4,39,45),(0x3190ff0941227b3,39,55),(0x4790975752c9448b,39,57),(0x79fcde5d0cf71a61,43,47),(0x5738b2a1f597186e,43,53),(0x3a885c02019a7445,43,57),(0x366da882437802cfd,44,56),(0x3eca86e9e4bfda7b9,45,51),(0x665e4a76cd8a1ccef,46,46),(0x5638ac0047a5e7734,46,51),(0x2bbd19b07adeb8e64,46,57),(0x4a1b8f0642cef3,47,52),(0x352350abfdb1d7e84,50,52),(0x5a5aa4c13545f2f8b,51,54),(0x178e3e0a88d2963e0,51,56),(0xce78e73e8d92fef5,53,53),(0x29e2fa1cf1cb79cf3,56,56),(0xcf3d08876e60e17b,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t2725 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2725

namespace W113Vega13.C04.N2727
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2727
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2727.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xa208f5c,0x2001101110000,[.raw 2 0x3f5d5ff 8 0x135020133020304]⟩,⟨2,0x534e03,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13402013302]⟩,⟨2,0x62a214e,0x1210010000111,[.raw 2 0x1df7fd5 32 0x13302193a19391938193464323230192f642e042701261e1c14180a1601fa1b]⟩,⟨2,0x3c024cc,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13302013402]⟩,⟨2,0x695811,0x2110010001111,[.raw 2 0x35f7f55 8 0x133020304013502]⟩,⟨2,0x38f371,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0xcc2afc,0x1110010001112,[.raw 2 0x15f7f57 12 0x1330203040138012f012d06]⟩,⟨2,0x76c734f,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x63c3acc,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x1416457,0x1000110121100,[.raw 2 0x1fd775f 10 0x137020c020306013102]⟩,⟨2,0x607d4dc,0x110101011200,[.raw 2 0x35ddd7f 34 0x1360203a93702f73503a933193203902f122b032a1419141802de1601b412079d17]⟩,⟨2,0xc269123,0x101001020011,[.raw 2 0x377dff5 12 0x132020137020c020a020308]⟩,⟨2,0xf0999,0x1001010200111,[.raw 2 0x1f77fd5 36 0x3a93702f73503a933193203902f122b032a1419141802de1601b412079d17012e020a04]⟩,⟨2,0x4a6ae01,0x1210010100110,[.raw 2 0x1df77d7 19 0x193919384b33192e012b01273223320f013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2727.length) := [(0x786dc,0,0),(0xf1288,0,1),(0xf0fbb,0,2),(0xf0f52,0,3),(0xf0fce,0,4),(0xf0e42,0,5),(0xf0f12,0,6),(0xf1043,0,7),(0xf0eca,0,8),(0xf0ea6,0,9),(0xf0f13,0,10),(0xf0ece,0,11),(0xf0ff3,0,12),(0x788cc,1,1),(0xf09a7,1,2),(0xf0f00,1,3),(0xf11b4,1,4),(0xf0e92,1,5),(0xf0f00,1,6),(0xf1063,1,7),(0xf0f03,1,8),(0xf0eef,1,9),(0xf11eb,1,10),(0xf1096,1,11),(0xf09ed,1,12),(0x7893a,2,2),(0xf0ec1,2,3),(0xf10d1,2,4),(0xf1084,2,5),(0xf0e37,2,6),(0xf0f76,2,7),(0xf0f41,2,8),(0xf0f10,2,9),(0xf0dca,2,10),(0xf0d3f,2,11),(0xf1290,2,12),(0x787d9,3,3),(0xf0f1e,3,4),(0xf0fcf,3,5),(0xf0faa,3,6),(0xf0fdb,3,7),(0xf0fd5,3,8),(0xf0fa4,3,9),(0xf0fa7,3,10),(0xf0fa4,3,11),(0xf0fcd,3,12),(0x2677700,3,22),(0x89ae4a,3,43),(0xd3d2f2,3,45),(0x4b2ad529,3,47),(0x1d6f7dd95,3,51),(0x82e0c3d,3,55),(0x9d6f3c1,3,56),(0xabfc04d3,3,57),(0x18557d76a,3,58),(0x787e9,4,4),(0xf12ec,4,5),(0xf0b56,4,6),(0xf0d07,4,7),(0xf0dc1,4,8),(0xf0d9b,4,9),(0xf10e7,4,10),(0xf0f62,4,11),(0xf0dbf,4,12),(0x78604,5,5),(0xf12a5,5,6),(0xf0cca,5,7),(0xf0f8a,5,8),(0xf0f7e,5,9),(0xf0a25,5,10),(0xf0ea2,5,11),(0xf18e4,5,12),(0x786b5,6,6),(0xf12b3,6,7),(0xf1021,6,8),(0xf1028,6,9),(0xf1417,6,10),(0xf104c,6,11),(0xf084d,6,12),(0x78716,7,7),(0xf1095,7,8),(0xf10c2,7,9),(0xf0da4,7,10),(0xf10c5,7,11),(0xf0e78,7,12),(0x7880d,8,8),(0xf1018,8,9),(0xf1023,8,10),(0xf0fb6,8,11),(0xf0e11,8,12),(0x78821,9,9),(0xf1049,9,10),(0xf0fde,9,11),(0xf0e50,9,12),(0x78785,10,10),(0xf1097,10,11),(0xf11a0,10,12),(0x11bcae58,10,47),(0x44f79d78,10,55),(0x6596bc5e,10,58),(0x787f1,11,11),(0xf0efd,11,12),(0x7874e,12,12),(0x65b0e2bd,12,55),(0x14960a8a,19,36),(0x473ce1c,20,22),(0x3f364008,20,35),(0x8a276e1,20,45),(0x9238c1,22,43),(0x18ac0c3a,22,54),(0x1f3f1fd,22,57),(0x3eec2c,23,56),(0x2bbecfb1,24,36),(0xecbb605,24,56),(0xcb73960,27,36),(0x1bcc5b9f,28,36),(0xe273a93,29,35),(0x27c61b55,29,36),(0x22281f54,29,47),(0x168067b7,31,56),(0x23657bd,31,57),(0x2a9ed0ef,34,35),(0x1be480a,34,43),(0x487c40e0,35,46),(0xe320faf,35,53),(0x5a729ef6,35,57),(0x292fabc6,35,58),(0x17cb154,36,38),(0x78f6f0,36,39),(0x10858fe2,36,40),(0xb53476,36,41),(0x386e66d2,36,46),(0xb85b41b,36,47),(0x4e82c43d,36,55),(0x3b98c7,39,43),(0x21b9ab7,39,45),(0xc0288c,39,54),(0x24c56eea,40,57),(0x1fd59e2,43,46),(0x1e06263,43,47),(0xde964,43,52),(0x1a512a3,43,56),(0x45b5913,43,58),(0x339b8762,45,46),(0x7f262c,45,52),(0x164d2700,46,47),(0x624e84eb,46,54),(0x1673ce22,47,54),(0x13a8f9a2,47,56),(0xce965e6,47,57),(0x2b7ff344,51,51),(0x1a32441c,51,54),(0x18d0c205,51,55),(0x3700900c,52,56),(0x390e541,53,54),(0x2c6ed26a,54,56),(0xd53169a,56,56),(0x6ea4445,56,57),(0x6077e6c8,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(17864,![9,-8,-1,0,2,23,-40,-1,-4,-4,3,17,-39]),(0x5286f,![27,40,-36,0,35,-14,4,-36,-10,-10,-5,18,0]),(0x8da42,![2,-21,22,0,22,23,-21,-29,-11,-11,-9,-6,40]),(0x68598,![29,10,1,0,-5,17,-10,-40,-4,-4,0,14,-23]),(0xd9aef,![10,24,-10,0,30,-40,30,-33,-2,-2,-29,7,37]),(0x33eae9,![8,-11,2,0,-3,21,-15,5,-3,-3,-40,-7,16]),(0x101f8e,![33,11,-10,1,20,24,-30,-40,-15,-15,7,21,-25]),(0x9d9ef,![22,27,-26,-4,12,-34,26,-19,16,16,-40,-1,-3]),(0x4893b11,![1,2,1,-1,-1,1,-2,0,1,1,0,-4,1])]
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
theorem conclusion : AffineWireTree.Solves t2727 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2727

namespace W113Vega13.C04.N2728
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2728
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2728.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x665d6ca16ae37b19d5ac,0x1210010000111,[.raw 2 0x1df7fd5 30 0x1330219391938323464324b30322f4b2e04270126281c14183203029319]⟩,⟨2,0x5c277e5232ad9829b0c2,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13302013402]⟩,⟨2,0x22c8b9cd44c5989aa028,0x2110010001111,[.raw 2 0x35f7f55 8 0x133020304013502]⟩,⟨2,0x396c3d08ab793f78dfc6,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x881b2020e4636532222e,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x314e9fdc986dd5a4fe3e,0x110012000111,[.raw 2 0x35f7fd5 14 0x13a0136012f012d012c0a013402]⟩,⟨2,0x2ded671f9fc1e984d1bc,0x110012001111,[.raw 2 0x35f7f55 16 0x13a0136012f012d012c02030c013502]⟩,⟨2,0x45768098c0b7e4a9cfe,0x110021000111,[.raw 2 0x35fdfd5 14 0x13a0136012f012d012c0a013902]⟩,⟨2,0x8b35f7a6bc710716c5d0,0x1001102111000,[.raw 2 0x1f5f57f 14 0x13402013a0136012f012d012c0a]⟩,⟨2,0x3da82fff4edbe2953a36,0x1000120110100,[.raw 2 0x1fdf5df 10 0x137020c04012c020304]⟩,⟨2,0x58ca5f8712aa8c672624,0x1000120111100,[.raw 2 0x1fdf55f 14 0x13a01390136012f012d0a012c02]⟩,⟨2,0x383d7e7b7c5fedd7f5a8,0x100101211001,[.raw 2 0x37ddd7d 12 0x12e012d012c06013a020904]⟩,⟨2,0x83510f1fa2f98727d536,0x101001010021,[.raw 2 0x377ddfd 19 0x13202053a0524012101170214011005030a0f]⟩,⟨2,0x2fea6187012c8912660,0x101001011021,[.raw 2 0x377dd7d 26 0x13202030405d53a0b2a04290784242821461d6e186e1407e811]⟩,⟨2,0xb7f1e88920d555e67bae,0x101001020011,[.raw 2 0x377dff5 27 0x132020f3a0f3905370f360533052d022104170216020f140a1e17]⟩,⟨2,0x29f84c62513494593a36,0x100101010021,[.raw 2 0x37dddfd 12 0x132022404013a0209020306]⟩,⟨2,0x1123903fb18d5a8e88be,0x100101011021,[.raw 2 0x37ddd7d 12 0x1320224020306013a020904]⟩,⟨2,0x5102eac84dc250ce6cf8,0x1001120111000,[.raw 2 0x1f5f57f 14 0x13902013a0136012f012d012c0a]⟩,⟨2,0x2c6d6044d677b8f85a3a,0x1010010101120,[.raw 2 0x1df775f 26 0x13a0203041932372f012b32240c21201d16180c130a12018713]⟩,⟨2,0x8ba8713420f6d519dc8e,0x1001010201111,[.raw 2 0x1f77f55 32 0x19334b2f192e322d022b0227141a0a180a1732160a1201af1701380133012e06]⟩,⟨2,0x94a1447d6680e128dece,0x1010010200110,[.raw 2 0x1df7fd7 24 0x13a021930192f1e2e012b201c0c1b0c1a0a171612018713]⟩,⟨2,0xd3712cefbb936191b7e,0x110101011200,[.raw 2 0x35ddd7f 34 0x1360203a93702f73503a933193203902f122b032a1419141802de1601b412079d17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2728.length) := [(0x17743256144ea22f830ac,3,13),(0x7a0b6c99dfac8acff2e,3,39),(0x372465d3b0484b57d770,3,41),(0x6902d8543bd737abd866,12,43),(0x89a902b060d4cd020740,13,13),(0x112c932c50b2b935908,13,23),(0x2b581cf059e16e1d620,13,43),(0x1022747ba63a7aaac029c,13,45),(0x7dcd5e94ec34a13ed554,13,50),(0x418e419b5a56c47356e6,14,58),(0xc487bc4a5cb901687468,15,45),(0xfd772794f3a15cbf746,16,43),(0x26ec9c0de6a85ae029c70,16,45),(0x57b2fdc50963fd833942,17,45),(0xe20dea6abc00f303ad0,18,43),(0x1c000752e7cc80b3da0c6,18,46),(0x9ac32b4f36753c55314a,19,45),(0x1d688009b1ff629ab9fba,20,47),(0xd9a46aa1eb960b450958,20,56),(0x235e2edcde1d7818aec4,22,22),(0x136c0c6b8349356b07a8,22,34),(0xb4633a91a7f656fab0bc,22,36),(0x73754f38984198edc78,22,43),(0x895cb93bc134007e4020,22,56),(0xbb572d2ef027a867172a,22,58),(0xbc7c1aafa41df79fe644,23,23),(0x940422c7877c79b7218,23,43),(0x10bd2b8158ca6c933579e,23,47),(0x10a584f6aee0624c532c2,23,57),(0x4e6104afc7bf3707b5bc,24,36),(0x36b0163f76c8da426ff7a,24,58),(0x31e546f2be1858a705a,25,43),(0x215d6063661857a47a4ba,25,51),(0x19335499501e9d9b204f4,27,36),(0x1bbae78693ede7f30c73c,27,58),(0x742fb4956dbbaa0d5ec8,28,36),(0x235d365d41d218ecf2da,28,58),(0x442b3d5bb16d938126ac,29,29),(0xb200f302b929af39108,29,43),(0x7eee57361a637cf593e0,29,47),(0x189ca053db3500f976580,29,55),(0x1903c82e6dfa3ab386132,31,54),(0x23147db77aa83a639236,31,55),(0xb6702befb46a4a2e85d2,32,48),(0x12346255ee2aabf19ad6c,33,47),(0x1541bf525775806015ef8,33,51),(0xf37c501a298bcb8434a,36,43),(0x285447fcb8e54feaa72b2,36,55),(0x1776a60d3a85c386ecd1,38,54),(0x3842009b29907bfe06cd,39,54),(0x59d282b06f4be0109b9a,39,58),(0x1286ba7bd113fe8085a79,40,57),(0x38bce81b15c754e8331e,42,47),(0x2018cbba866a9fb1936,43,43),(0x3c7263b4d91daf6c2745,43,47),(0x26e8395b241e4abd9fb8,43,52),(0xe488e6c496db0a1c3f0,43,57),(0x178a2fd4c56907ec1878b,45,46),(0x3e003622f8ab18b62065c,45,53),(0x4656e463a8ffbcbd27d7d,45,57),(0x21db2b7b3450b2f26c94e,46,48),(0x8b6e85ff5b5b9bd92e6c,46,51),(0xa3d9cc62b5ec2c8eaeb0,50,51),(0x7f3d67d02272b2a15756b,50,53),(0x22d8dfada332c9bf869c9,52,52),(0x2af24f0ede1b7e436e853,52,53),(0x2848dba54dffda499025a,54,55),(0xf721895e4b04f4fb6e5,54,58),(0x2fb8eb4a3e2bcde34a56d,55,56),(0x1f2973a7f724dc7725df9,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2728 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2728

namespace W113Vega13.C04.N2729
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2729
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2729.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,94638,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1340133013006012c02]⟩,⟨2,0x28f4d,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13302013402]⟩,⟨2,52696,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13302012e020904]⟩,⟨2,24174,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x2fa51,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201340133012c06]⟩,⟨2,51310,0x1001010101120,[.raw 2 0x1f7775f 15 0x1936012b0126320319090131022404]⟩,⟨2,0x229dc,0x1001010200110,[.raw 2 0x1f77fd7 17 0x1936012b012619070133012e0128020a08]⟩,⟨2,5599,0x1011010200110,[.raw 2 0x1d77fd7 17 0x1936012b0126320a19090133012e012806]⟩,⟨2,41455,0x2110010001111,[.raw 2 0x35f7f55 8 0x133020304013502]⟩,⟨2,43376,0x110101010021,[.raw 2 0x35dddfd 15 0x1310224041936012b012632031909]⟩,⟨2,28254,0x110101011021,[.raw 2 0x35ddd7d 15 0x13102240203061936012b01261907]⟩,⟨2,5952,0x1201011000011,[.raw 2 0x1f75ff5 12 0x1340133012f060130020a04]⟩,⟨2,17869,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1340133012c06013002]⟩,⟨2,81936,0x101001010021,[.raw 2 0x377ddfd 17 0x132021936012b01263224320a3203190d]⟩,⟨2,8264,0x1011011200011,[.raw 2 0x1d75ff5 10 0x136020a020606013002]⟩,⟨2,17172,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13402013302]⟩,⟨2,22608,0x110101211001,[.raw 2 0x35ddd7d 17 0x133012e0128020a081936012b01261907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2729.length) := [(1166,0,0),(2372,0,1),(2159,0,2),(2360,0,3),(2748,0,4),(2050,0,5),(2512,0,6),(2646,0,7),(2497,0,8),(2529,0,9),(2439,0,10),(2484,0,11),(2093,0,12),(1566,1,1),(2767,1,2),(2198,1,3),(2543,1,4),(1953,1,5),(2282,1,6),(2328,1,7),(2275,1,8),(2212,1,9),(2209,1,10),(2172,1,11),(2312,1,12),(1488,2,2),(2297,2,3),(1794,2,4),(2301,2,5),(2742,2,6),(2263,2,7),(2250,2,8),(2264,2,9),(2072,2,10),(2289,2,11),(2799,2,12),(0x76b95,3,3),(2457,3,4),(2434,3,5),(2422,3,6),(2435,3,7),(2470,3,8),(2430,3,9),(2435,3,10),(2427,3,11),(0x3bad0d,3,12),(48043,3,13),(0x6c504,3,14),(84984,3,18),(0x71b0d,3,22),(0x12e77b,3,24),(0x26e2ae,3,47),(0x109e05,3,50),(0x145958,3,51),(1845,4,4),(1484,4,5),(2389,4,6),(2877,4,7),(2503,4,8),(2560,4,9),(2276,4,10),(2298,4,11),(2036,4,12),(1364,5,5),(2517,5,6),(2320,5,7),(2530,5,8),(2504,5,9),(2680,5,10),(3392,5,11),(1552,5,12),(1584,6,6),(2573,6,7),(2344,6,8),(2366,6,9),(2148,6,10),(1046,6,11),(4090,6,12),(0xbc3c7,6,24),(1426,7,7),(2486,7,8),(2510,7,9),(2796,7,10),(1450,7,11),(3018,7,12),(1235,8,8),(2419,8,9),(2558,8,10),(2121,8,11),(2528,8,12),(1217,9,9),(2604,9,10),(2145,9,11),(2548,9,12),(1616,10,10),(2294,10,11),(1986,10,12),(0x60c32,10,22),(0x15c45d,10,24),(0x2c5abc,10,31),(0x55df7,10,32),(0x10bde0,10,40),(0xba7b0,10,45),(0x1c89a8,10,48),(0x257395,10,54),(1507,11,11),(2113,11,12),(1471,12,12),(12430,12,24),(18739,12,43),(0x34dfd,12,45),(0x1256e1,12,51),(24799,13,13),(0x26dce,13,29),(0x23cbd,13,50),(0xec9a6,14,36),(14343,20,31),(11786,22,38),(0x31f4d,22,51),(0x21b5c,23,52),(0x8c631,23,54),(97759,24,35),(0x19d0e2,24,36),(11868,24,43),(0x4118a,24,46),(0x31e23,24,52),(0x9204e,24,54),(0x58f0b,29,36),(92399,29,47),(78905,29,50),(0x4c3ea,31,36),(70,31,39),(0x5d779,31,46),(0x19db4,31,54),(46102,32,32),(6643,32,39),(0x511fe,32,46),(0x2e848,32,51),(0x29f75,32,54),(0x2fb4b,33,36),(0xe229a,36,40),(3037,36,43),(0xee965,36,44),(0xac78f,36,50),(0x6340a,36,51),(248,38,43),(4276,39,43),(13541,39,45),(862,43,43),(33643,43,45),(28036,43,46),(23942,43,47),(16320,43,51),(9478,43,53),(75144,43,54),(0x287e11,45,46),(0x50197,45,51),(0x4c176,45,54),(0xf4744,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(527,![12,13,-14,0,40,-21,-17,12,2,2,6,-8,-16]),(1083,![1,5,10,0,8,-23,40,21,3,3,-8,-36,37]),(947,![15,-4,0,0,17,35,-37,-21,-9,-9,2,-33,40]),(108,![3,-8,-12,0,-13,14,1,21,10,10,40,-16,-7])]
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
theorem conclusion : AffineWireTree.Solves t2729 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2729

namespace W113Vega13.C04.N2732
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2732
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2732.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,97804,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x238f9,0x1201011000011,[.raw 2 0x1f75ff5 10 0x12f020c040130020a04]⟩,⟨2,0x5e042,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,78529,0x112011000011,[.raw 2 0x35f5ff5 28 0x12c0202933401962d0b2b06260a1d321c3c180a160a11320e03c215]⟩,⟨2,22315,0x1011011200011,[.raw 2 0x1d75ff5 19 0x5350f340f2c1e2414230815020d190f013002]⟩,⟨2,0x1e319,0x1011010101120,[.raw 2 0x1d7775f 32 0x7d350196347d2c0b2b062601fa230a1e46163214320f0a0d03a9170132022404]⟩,⟨2,84634,0x1002100111000,[.raw 2 0x1fdf57f 21 0x13402192d502c012b0c20021b021a0a180c0e3c11]⟩,⟨2,44074,0x110211000111,[.raw 2 0x35f5fd5 27 0x192d322c012b64240a20021f0c1b0219020f0a0e28075017013402]⟩,⟨2,18225,0x112011000111,[.raw 2 0x35f5fd5 21 0x192d502c012b0c20021b021a0a180c0e3c11013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2732.length) := [(8693,0,0),(18034,0,1),(17982,0,2),(17769,0,3),(17605,0,4),(17361,0,5),(17411,0,6),(17423,0,7),(17384,0,8),(17432,0,9),(17423,0,10),(17544,0,11),(17442,0,12),(8848,1,1),(17696,1,2),(16685,1,3),(17113,1,4),(17857,1,5),(17795,1,6),(17829,1,7),(17790,1,8),(17916,1,9),(17779,1,10),(17662,1,11),(17816,1,12),(8875,2,2),(16891,2,3),(17136,2,4),(17820,2,5),(17713,2,6),(17735,2,7),(17745,2,8),(17786,2,9),(17751,2,10),(17825,2,11),(17848,2,12),(8674,3,3),(18115,3,4),(18141,3,5),(18154,3,6),(17932,3,7),(18054,3,8),(17877,3,9),(17834,3,10),(16748,3,11),(17469,3,12),(8955,4,4),(17648,4,5),(17620,4,6),(17606,4,7),(17687,4,8),(17608,4,9),(17623,4,10),(17771,4,11),(17711,4,12),(0x412b4f,4,36),(8677,5,5),(17325,5,6),(17388,5,7),(17387,5,8),(17358,5,9),(17452,5,10),(17891,5,11),(17573,5,12),(8658,6,6),(17422,6,7),(17365,6,8),(17433,6,9),(17501,6,10),(18025,6,11),(17635,6,12),(8735,7,7),(17432,7,8),(17478,7,9),(0x7daca4,7,10),(17767,7,11),(17599,7,12),(0x378cd8,7,34),(0x147bfc,7,35),(0x17b7ad,7,44),(8715,8,8),(17411,8,9),(17462,8,10),(17805,8,11),(17555,8,12),(8723,9,9),(17457,9,10),(17714,9,11),(17543,9,12),(8777,10,10),(17650,10,11),(17483,10,12),(8154,11,11),(17112,11,12),(8701,12,12),(0x120db1,12,45),(0xd546f,12,53),(0x20a9f,13,34),(0x4268a,13,52),(0x864fe,13,53),(67158,14,47),(0x8f484,14,48),(0x2d92f,14,53),(7732,15,43),(0x28076,16,45),(0x43d2c,16,53),(0x1cd5b,17,47),(33398,18,53),(13884,19,53),(0x28528,20,53),(0x1e0c9,21,45),(0x573b6,21,47),(0x3c9f0,22,24),(38702,22,31),(0x2b3ed,22,32),(2201,22,35),(12747,22,43),(0x8163f,22,45),(0x29ae1,22,46),(0x1f8ce,22,48),(0x829f6,22,51),(0x228b2,23,36),(0x2d61a,23,45),(0xd3c14,24,35),(0x29caac,24,36),(6744,24,43),(46585,24,45),(0x176b02,24,47),(0x1bac1a,24,52),(132,24,53),(2012,25,43),(17987,25,45),(0x49101,25,52),(0x1e683,25,53),(0x2b229,26,53),(0x1e7c2,27,47),(0x3b394,28,36),(1993,28,43),(0x98b1e,29,36),(0x4e1ef,29,47),(7999,30,43),(0x28a67,32,32),(0x86a80,32,51),(0x100472,32,52),(0xb8c75,33,36),(0x430ac,33,47),(6970,34,43),(61280,35,43),(0x13e78c,35,45),(0x40e9cd,35,48),(0x8c053,35,51),(47071,36,40),(0x4f8696,36,48),(0x177997,36,50),(0xf89fa,36,51),(0x2a2ce,36,52),(23547,37,43),(0x2a35a,37,45),(47862,38,47),(820,39,43),(39088,39,45),(1545,42,43),(9581,42,45),(9990,42,51),(14163,45,47),(0x4ccef,46,52),(0x4cba4,47,53),(0x12306c,50,50),(0x182b01,50,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(97645,![1,1,-2,0,4,0,-2,2,-1,-1,1,0,-1]),(684,![3,-3,3,-32,4,13,16,8,10,7,3,-40,-12]),(0x1bd09,![2,1,-2,2,0,2,1,-2,1,-1,2,0,-4])]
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
theorem conclusion : AffineWireTree.Solves t2732 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2732

namespace W113Vega13.C04.N2734
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2734
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2734.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x4ccad,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x24d35,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404012c02]⟩,⟨2,49571,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04013002]⟩,⟨2,0x1c005,0x1001010121100,[.raw 2 0x1f7775f 8 0x136020131022404]⟩,⟨2,0x1cc54,0x1002100111000,[.raw 2 0x1fdf57f 29 0x134021e3605350531142d462c012b0820041f021c0a1b02150c0e5519]⟩,⟨2,75639,0x1001200111000,[.raw 2 0x1f7f57f 17 0x1340205350a24041f021b0215020d0f0d]⟩,⟨2,99665,0x101001020011,[.raw 2 0x377dff5 10 0x1320201360224020a06]⟩,⟨2,18116,0x112011000111,[.raw 2 0x35f5fd5 29 0x1e3605350531142d462c012b0820041f021c0a1b02150c0e5519013402]⟩,⟨2,59094,0x110211000111,[.raw 2 0x35f5fd5 17 0x5350a24041f021b0215020d0f0d013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2734.length) := [(9460,0,0),(19035,0,1),(18482,0,2),(18801,0,3),(18814,0,4),(18664,0,5),(19038,0,6),(18435,0,7),(18608,0,8),(18677,0,9),(18885,0,10),(18729,0,11),(19276,0,12),(0x7c871,0,35),(10314,1,1),(18473,1,2),(18510,1,3),(19203,1,4),(18040,1,5),(19119,1,6),(17664,1,7),(18076,1,8),(18172,1,9),(18910,1,10),(18402,1,11),(19765,1,12),(9897,2,2),(18555,2,3),(18361,2,4),(18907,2,5),(18137,2,6),(19525,2,7),(19012,2,8),(18945,2,9),(18365,2,10),(18818,2,11),(17592,2,12),(9433,3,3),(18853,3,4),(18864,3,5),(18830,3,6),(18811,3,7),(18846,3,8),(18849,3,9),(18872,3,10),(0x58e63,3,11),(0x274c8,3,12),(0x14614a,3,13),(0xb2fcf,3,14),(0x499b2,3,18),(0x5ed35,3,33),(0x458c8,3,44),(0x21304f,3,46),(0x109cde,3,47),(48581,3,50),(9307,4,4),(18526,4,5),(19704,4,6),(17597,4,7),(18527,4,8),(18605,4,9),(18865,4,10),(18729,4,11),(20076,4,12),(0x135e78,4,47),(0x42d57b,4,52),(9515,5,5),(18732,5,6),(19119,5,7),(19027,5,8),(19010,5,9),(18718,5,10),(18945,5,11),(18470,5,12),(9123,6,6),(19141,6,7),(18710,6,8),(18586,6,9),(19081,6,10),(18617,6,11),(18452,6,12),(0x19d01,6,46),(9471,7,7),(19113,7,8),(19248,7,9),(18390,7,10),(19052,7,11),(18631,7,12),(0x15df34,7,35),(0x2f77df,7,36),(9513,8,8),(18973,8,9),(18694,8,10),(18933,8,11),(18451,8,12),(9507,9,9),(18714,9,10),(18879,9,11),(18378,9,12),(9431,10,10),(18710,10,11),(19281,10,12),(68199,10,22),(0x22a08,10,34),(0xbe6b8d,10,36),(18649,10,40),(0x30d22c,10,50),(9402,11,11),(18483,11,12),(9526,12,12),(0xb5551,12,45),(1361,12,46),(0x1ac01,13,52),(25519,14,43),(58533,14,45),(0x3fa33,18,45),(0x439b9,22,22),(0x36805,22,32),(0xdbf1c,22,36),(6983,22,43),(7378,22,45),(0x73108,22,51),(0x2127c,22,53),(0xd3df8,22,54),(57763,23,51),(96002,25,44),(0x277a2,25,47),(0xb7384,26,35),(0x189da7,26,36),(0x34d38,27,35),(56158,28,51),(85059,32,32),(0x2bec0,32,35),(35252,32,43),(0x701ba,32,52),(0x1332c1,33,35),(0xed21d,33,36),(0x6457b,34,51),(0x1a28b,35,38),(0x60aef,35,40),(486,35,41),(0x2b82e,35,46),(0x1975c2,35,50),(0x1e81a6,35,53),(0x20e136,36,40),(67546,36,43),(0x5e1d5a,36,48),(0x2c2cf2,36,51),(0x4ee79,36,54),(0x1cae9,37,51),(18348,38,51),(90,43,43),(50469,43,45),(0x20500,43,47),(87493,43,52),(0x1873e9,44,45),(0xfcbb7,44,49),(0x8192b,44,50),(0x9fd26,44,51),(0xa881a,45,46),(0xe832e,45,52),(0x20505,47,49),(0x156d3d,50,52),(0x774ec,51,51),(0xcc489,51,52),(0x8530a,51,53),(0x46b23,52,52),(0x96c49,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(91,![10,9,-18,0,40,1,-36,32,1,-6,11,-5,-33]),(1065,![12,40,-30,0,26,-15,10,-28,-15,-15,12,-9,31]),(86220,![0,4,2,0,-2,1,-1,-4,1,-1,-1,-1,-4])]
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
theorem conclusion : AffineWireTree.Solves t2734 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2734

namespace W113Vega13.C04.N2735
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2735
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2735.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xf401326f7818b45b93cc76,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x5a916ec60657d1f49b6b4,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x4b084b18ae3384eb501b18,0x1002100111100,[.raw 2 0x1fdf55f 28 0x2933401962d0b2b06260a1d321c3c180a160a11320e03c215012c02]⟩,⟨2,0x731237b333e853dce6ac46,0x1201011000011,[.raw 2 0x1f75ff5 10 0x12f020c040130020a04]⟩,⟨2,0x8324541c18c9f10d94086,0x1012100111100,[.raw 2 0x1ddf55f 25 0x3234192d012b01260a200a1d0a180a160a0e640a4b15012f02]⟩,⟨2,0x3ce515a84067d036d5339a,0x112011000011,[.raw 2 0x35f5ff5 28 0x12c0202933401962d0b2b06260a1d321c3c180a160a11320e03c215]⟩,⟨2,0x9cb6cbc1fa2a6b025d256e,0x110201000110,[.raw 2 0x35fdfd7 17 0x1936012b012619070134012d012c020708]⟩,⟨2,0x4e34e8c9c2c4da02100c72,0x110201000111,[.raw 2 0x35fdfd5 26 0x2ac3601962d062b012a0a213c203c1b3c0e03db110134020704]⟩,⟨2,0x28b31a17b568febf82f1b0,0x1001210111001,[.raw 2 0x1f7757d 17 0x134012d012c0207081936012b01261907]⟩,⟨2,0x8787c01d17e9ca838cae6,0x1001210110100,[.raw 2 0x1f775df 17 0x536053506180215020d0a0b0136020304]⟩,⟨2,0xd5f6df146add5cdc09a28,0x1011200111000,[.raw 2 0x1d7f57f 34 0x134020a0404f13504d82f1a2b012908fe24028e1f0284170a130a0f01fa0e09e215]⟩,⟨2,0x1b0dfc6900e3fd767190b2,0x110101001021,[.raw 2 0x35ddf7d 25 0x1360203040d2b0129072602ac220a1a3c193c183c0d02c511]⟩,⟨2,0x8c49fa3a88bc0c479760a,0x1011010200111,[.raw 2 0x1d77fd5 17 0x5360535021804160215020d0a0d012e02]⟩,⟨2,0x15f8fc4fbff480ba709bfe,0x201011001011,[.raw 2 0x3f75f75 12 0x12f0203040135020c020a06]⟩,⟨2,0xcdf79a598c15e3b3b8a9a,0x1001010110120,[.raw 2 0x1f775df 25 0xd2b0129072602ac220a1a3c193c183c0d02c5110136020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2735.length) := [(0x4b4424edb6730ce18f57a,0,42),(0x4ccc14f5cd9c0778027ba20,3,13),(0x1a35d01293cfbfe6f0949e4,3,17),(0x36e53c868505fef3d7425c,3,38),(0x1f75bd1605cce56a4eacc,3,39),(0xd484a910dd476a8939ca2,10,41),(0x86d3316033d8f525223bd0,13,13),(0x19c29f06dcca5decafdae8,13,14),(0x45f94f7714df780b75422,13,39),(0x4cc9caca1933b24e52f64,13,43),(0x2d3f63b9d43013dec1e960,13,54),(0x4e96d9198886d69053ad4c,14,14),(0x68607b5e7fe23c2133588,14,43),(0x412d963bf9656ed1626b16,14,47),(0x1ac586bc76cf1b379e66f44,14,52),(0x5ec03ac2512e4b14b86a0,15,22),(0x1532453b0fdc470d969724,15,31),(0x371c72fb3ec4db89ba069c,16,32),(0x30028d19ea96b0855a74f0,16,33),(0xcd9fe9bb31268a76a972a,16,43),(0x968dc81a0f6005811e76d2,16,45),(0x5e6c5f3887a802b62c704,18,43),(0xcd0785e30327224566a042,18,45),(0x1090a62eaa446d923daf4,18,50),(0x22990ea82daa5721b56f04,21,22),(0x30cbe0cfe50f5482dcc382,21,44),(0x3865244dac9d0a8519a666,21,53),(0x4e70ef2784d79c7d6c286a,21,54),(0x16676a29aa59db25777264,22,23),(0x2725558d6170d90f1cc688,22,24),(0x17b7a7a618a90f28bcf938,22,26),(0x84935e9c8ab737caceb718,22,31),(0x782846bda80577ac56cc84,22,32),(0x8afa7b2703cdfe9643268,22,38),(0x65413b19ec52877f41a14,22,43),(0x139180925fc0a8b58b945ea,22,45),(0x12d4991c9ac56f992b76026,23,52),(0x7a48b7c5aab2bef11ba398,23,53),(0x2eb658801335cf74d3125c,24,24),(0x38d87cb286ebd355c8da1c,24,31),(0x8d1ee7350a9bcbbd51246,24,42),(0xaa9bd1309c5a7b2432864,25,28),(0x4588579e13cb4c9aba0df4,25,29),(0x117f86462bbab13c2abe04,25,49),(0x3935f1846bf9df18902b16,25,51),(0xe0a78c5a3da057064bf000,25,52),(0x314235b6ba83a579473a8a,25,54),(0x30eaf22cf232994951902c,27,54),(0x6de31d1b73e5d9a361546c,28,36),(0x1939d62d3cb844ca218752,28,45),(0x79daec5677e548915424d6,29,54),(0x267cc9ad54309e6e8a5150,32,32),(0x2ef41f77fc4bce2b3b9edcc,32,34),(0x1445c7e50bd6d3a6d04d6a,32,43),(0x17d74b59766e3bf857c861e,32,46),(0xdeabd6d4560a19b3ad8a6e,32,51),(0xc3f823a37a473bb4c8ec6a,32,52),(0x1846566543164b3a3a39ed0,33,35),(0x552a394c7960f541e77668,33,46),(0x52f62f63c6a80b6cd11308,33,52),(0x388717ac6e358a97bcabd46,33,54),(0x38c02fe0cece435a28c88e,35,41),(0x4b7c3f9250b76fab56b8ca,35,43),(0x1cabb9f6160438b427be68,36,38),(0x2d02092d9d7eb2a94c1d1d,38,52),(0x430a5a993243023f316044,38,54),(0x105822dcba4b9f92d5fc2,39,43),(0x480b381cc4d4cbf3a96ea,39,47),(0x7da795bb915d730fd9fca,42,44),(0xfc6d6f5a9abe3c7051817,42,47),(0x1e9b687511c58706a6239,43,43),(0x1bb7b3544bb58105124a5,43,49),(0x3059d5cada4dff436ad0b1,43,52),(0x2d38dddcaf5ad1bf3fa67c,43,54),(0xbbc5470ae3e2f9dc186229,45,53),(0xa973f801d6a0d3645a5c78,51,51),(0x8637d26375b5f685c270cc,53,53)]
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
theorem conclusion : AffineWireTree.Solves t2735 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2735

namespace W113Vega13.C04.N2738
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2738
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2738.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3d6ba,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,72328,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,54555,0x110012000111,[.raw 2 0x35f7fd5 8 0x134020133020c04]⟩,⟨2,0x19477,0x1110012000111,[.raw 2 0x15f7fd5 8 0x134020c04013302]⟩,⟨2,2410,0x1010110101120,[.raw 2 0x1dd775f 17 0x5361424022002160414020d0f0d013202]⟩,⟨2,0x2b272,0x101001010021,[.raw 2 0x377ddfd 17 0x1320205361424022002160414020d0f0d]⟩,⟨2,9880,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1340222020c06013302]⟩,⟨2,7830,0x1011010101120,[.raw 2 0x1d7775f 12 0x136020a0209060132022404]⟩,⟨2,0x1e449,0x1001010101120,[.raw 2 0x1f7775f 10 0x1360209040131022404]⟩,⟨2,18075,0x111101012001,[.raw 2 0x355ddfd 8 0x135020a04013602]⟩,⟨2,29388,0x1010010102110,[.raw 2 0x1df77d7 8 0x136020a04013502]⟩,⟨2,0x248b2,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2738.length) := [(2147,0,0),(4807,0,1),(4073,0,2),(3605,0,3),(4631,0,4),(4499,0,5),(2888,0,6),(4799,0,7),(3672,0,8),(3725,0,9),(0x19795f,0,10),(4614,0,11),(4038,0,12),(2211,1,1),(5322,1,2),(3872,1,3),(3344,1,4),(3506,1,5),(4269,1,6),(4640,1,7),(4101,1,8),(3880,1,9),(4172,1,10),(4599,1,11),(3983,1,12),(2528,2,2),(3364,2,3),(3546,2,4),(4067,2,5),(4579,2,6),(3674,2,7),(3665,2,8),(3411,2,9),(4178,2,10),(4008,2,11),(4035,2,12),(2180,3,3),(5082,3,4),(4727,3,5),(4223,3,6),(3576,3,7),(4256,3,8),(4490,3,9),(4216,3,10),(4282,3,11),(4471,3,12),(0x14fae4,3,45),(2412,4,4),(3701,4,5),(4414,4,6),(4719,4,7),(4395,4,8),(4716,4,9),(4185,4,10),(4463,4,11),(0x6e43c,4,12),(2245,5,5),(4399,5,6),(4343,5,7),(5260,5,8),(4967,5,9),(4256,5,10),(3427,5,11),(3298,5,12),(2467,6,6),(2954,6,7),(3630,6,8),(3936,6,9),(4208,6,10),(4693,6,11),(4951,6,12),(2538,7,7),(3921,7,8),(4036,7,9),(4260,7,10),(4441,7,11),(4047,7,12),(2330,8,8),(4573,8,9),(4205,8,10),(3599,8,11),(3246,8,12),(2306,9,9),(4233,9,10),(3840,9,11),(3941,9,12),(2141,10,10),(0x18f4e,10,11),(4237,10,12),(0x60aba,10,16),(67650,10,26),(0x2d5979,10,34),(9122,10,41),(73104,10,42),(0x169a70,10,47),(0x1ac611,10,52),(2245,11,11),(5358,11,12),(3133,12,12),(0xa16ca,12,24),(12682,12,43),(0x3b05cf,12,45),(0xb6ae7,12,51),(0x21d486,12,54),(6902,13,29),(0x46c3b,13,44),(0x43a24,13,53),(0x2b177,14,54),(41872,15,22),(98019,15,34),(45547,22,32),(0x4b332,22,36),(3178,22,38),(172,22,43),(0x6d401,22,54),(52524,23,29),(21419,24,29),(0x1448f0,24,35),(0xd2ebb,24,36),(0xa0b9d,24,44),(65122,24,47),(24313,25,53),(88271,27,36),(0xa5cb5,31,36),(42978,32,34),(55271,32,36),(8250,34,38),(0x2b8451,34,45),(0x5506b,34,46),(0x2d5ea5,34,51),(0xa69d2,34,54),(0x11dd11,35,48),(0x23cd36,35,53),(67474,36,38),(66751,36,43),(0xb00a5,36,47),(0x2361ab,36,48),(0x13c21d,36,52),(0x1fbbf8,36,53),(22378,37,43),(0x4c9d4,37,45),(0x1dcf0,37,51),(14066,39,45),(32939,42,54),(31562,43,44),(22256,43,47),(0x28ab6,44,45),(0x9313b,44,52),(0x203ed,45,46),(0x468a9,45,47),(0xd9fbc,45,51),(0x4f045,45,54),(0x22e22,46,46),(41040,46,51),(0xbb047,48,54),(0x376d8,49,53),(0x62a0a,51,51),(0x7c2a8,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(339,![8,1,-19,-36,4,14,0,13,20,20,0,-40,3]),(50231,![3,-1,1,1,0,-4,0,4,0,0,0,0,4]),(1881,![10,12,-40,2,24,2,3,5,-2,-1,0,-18,17]),(2701,![25,16,7,-40,10,-15,-10,-4,-11,-13,0,20,5]),(443,![40,-11,2,10,-15,-25,8,29,17,10,0,-9,-2]),(461,![39,-1,-31,1,20,-14,-22,40,2,5,0,0,9]),(71149,![2,1,3,-2,-3,0,-2,2,1,0,0,-1,-4]),(456,![20,13,28,-20,-31,1,-20,16,9,-5,0,-9,-40]),(87,![16,27,33,-28,-6,-40,11,3,-40,-32,0,36,40])]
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
theorem conclusion : AffineWireTree.Solves t2738 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2738

namespace W113Vega13.C04.N2740
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2740
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2740.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x7bf76,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,16438,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x54fed,0x110101021001,[.raw 2 0x35ddf7d 21 0x137020d2b0729012602ac230a1a78183c0d02c50f]⟩,⟨2,28503,0x1110012000111,[.raw 2 0x15f7fd5 8 0x134020c04013302]⟩,⟨2,99151,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c020130020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2740.length) := [(7448,0,0),(16040,0,1),(16770,0,2),(16415,0,3),(15501,0,4),(16528,0,5),(16387,0,6),(16529,0,7),(16437,0,8),(16485,0,9),(16514,0,10),(16328,0,11),(16573,0,12),(8127,1,1),(16088,1,2),(16497,1,3),(15913,1,4),(16249,1,5),(16092,1,6),(16139,1,7),(16155,1,8),(16183,1,9),(16284,1,10),(16240,1,11),(16227,1,12),(7926,2,2),(16193,2,3),(16656,2,4),(15968,2,5),(15996,2,6),(15857,2,7),(15964,2,8),(16003,2,9),(15988,2,10),(16085,2,11),(15884,2,12),(8021,3,3),(16207,3,4),(15998,3,5),(16088,3,6),(16008,3,7),(16041,3,8),(16024,3,9),(15965,3,10),(16030,3,11),(15961,3,12),(8151,4,4),(16193,4,5),(16216,4,6),(16279,4,7),(16205,4,8),(16208,4,9),(16183,4,10),(16176,4,11),(16231,4,12),(8035,5,5),(16161,5,6),(16119,5,7),(16116,5,8),(16109,5,9),(16107,5,10),(16124,5,11),(16069,5,12),(8079,6,6),(16189,6,7),(16180,6,8),(16150,6,9),(16136,6,10),(16140,6,11),(16182,6,12),(8062,7,7),(16178,7,8),(16137,7,9),(16121,7,10),(16166,7,11),(16114,7,12),(0x98c01,7,34),(8076,8,8),(16136,8,9),(16116,8,10),(16153,8,11),(16157,8,12),(8053,9,9),(16108,9,10),(16125,9,11),(16127,9,12),(8041,10,10),(16106,10,11),(16119,10,12),(0x51ec6,10,48),(0x1c4f38,10,53),(8067,11,11),(16160,11,12),(8033,12,12),(0x2600ff,12,13),(0x293350,12,24),(0xcbd3b,12,46),(0x29ca9d,12,48),(0x20ccad,12,50),(0x2d85e,13,36),(0x10442c,13,47),(0x447e7,13,51),(0x4633d,13,55),(79924,15,36),(4621,15,39),(0x3be88,16,20),(0x6bc5c,16,55),(16496,18,43),(1853,20,20),(0x29da4,20,29),(0x18da1,22,24),(0x4f677,22,37),(4190,22,38),(1707,22,43),(0x3efe3,23,34),(1044,23,43),(0x310975,24,34),(0xa951f,24,36),(96679,24,44),(0x115655,24,47),(0xbf003,24,51),(0xa9abc,25,34),(0x1158e9,25,36),(15138,25,43),(0x2bb4d,25,47),(0x5489f,25,51),(0x1a69e,26,34),(5277,29,29),(0x79ff9,29,55),(0x8603ee,34,35),(0x4312f,34,43),(0x3e6404,34,46),(0x3551e3,34,47),(0x36fb7,34,48),(0x661c2a,34,55),(0x2439f2,35,36),(34108,35,43),(0x18fd50,35,45),(0x191d8,35,47),(0x2dd25,35,48),(0xa1e4e,35,51),(0x1a863c,35,54),(0x29400,36,38),(38011,36,41),(0x1e370,36,43),(0x17e784,36,46),(0x767c9,36,50),(0x1b3976,36,54),(27748,37,42),(0x155264,37,45),(0x2722a,37,47),(0xf040c,37,55),(2523,38,39),(90998,38,47),(68862,38,51),(5508,39,43),(18754,39,48),(20691,39,54),(746,39,55),(8510,41,51),(1416,42,43),(1582,42,46),(0x1bf7a,43,45),(30554,43,46),(0x29442,43,47),(35846,43,51),(0x993d6,44,47),(0x1051d1,46,51),(0x75092,46,55),(0x77827,47,47),(0x34084,47,50),(0x1f98b,47,51),(0xdc365,47,54),(0xd524a,50,51),(0x587bc,51,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(680,![20,-40,32,-33,-37,25,29,-28,-1,-2,-1,0,0]),(31105,![0,0,0,0,1,0,0,-1,-1,-2,-4,3,4])]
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
theorem conclusion : AffineWireTree.Solves t2740 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2740

namespace W113Vega13.C04.N2742
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2742
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2742.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x24802,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x3883a,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020138020704]⟩,⟨2,0x36213,0x110101010021,[.raw 2 0x35dddfd 10 0x1310224040137020304]⟩,⟨2,19211,0x110101011021,[.raw 2 0x35ddd7d 10 0x1310224020306013702]⟩,⟨2,81708,0x1211011000011,[.raw 2 0x1d75ff5 8 0x138020704013002]⟩,⟨2,18850,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c020130020c04]⟩,⟨2,20844,0x1211001000011,[.raw 2 0x1d7dff5 8 0x138020130020704]⟩,⟨2,21322,0x110011000211,[.raw 2 0x35f5ff5 27 0x13402323819331430192d012b0220021d1e180216020f1e0a4b17]⟩,⟨2,10319,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13702012e012d012c020a08]⟩,⟨2,57852,0x1011010200110,[.raw 2 0x1d77fd7 12 0x137020a04012e012d012c06]⟩,⟨2,69331,0x1110012000111,[.raw 2 0x15f7fd5 8 0x134020c04013302]⟩,⟨2,2490,0x1001010101120,[.raw 2 0x1f7775f 10 0x1370203040131022404]⟩,⟨2,42643,0x1110010200111,[.raw 2 0x15f7fd5 27 0xf380a371434052f0a2d14240a231e220216060f020d1e17013302]⟩,⟨2,48597,0x1001010200111,[.raw 2 0x1f77fd5 27 0x1e370a3605340f2f142d0a240a2202190616020e2815012e020a04]⟩,⟨2,4130,0x1011010200111,[.raw 2 0x1d77fd5 25 0xf370a360534052d0a240a2206160215020d0a0a1915012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2742.length) := [(12207,0,0),(24619,0,1),(25015,0,2),(0x75d00,0,3),(25415,0,4),(24860,0,5),(24817,0,6),(24984,0,7),(25095,0,8),(24985,0,9),(25243,0,10),(24968,0,11),(24084,0,12),(13136,1,1),(25282,1,2),(24628,1,3),(24362,1,4),(24407,1,5),(24900,1,6),(24389,1,7),(24948,1,8),(24914,1,9),(24551,1,10),(24871,1,11),(24175,1,12),(12213,2,2),(24909,2,3),(24089,2,4),(24560,2,5),(25715,2,6),(24041,2,7),(25213,2,8),(25311,2,9),(24263,2,10),(25270,2,11),(24915,2,12),(12477,3,3),(25121,3,4),(24951,3,5),(24924,3,6),(24906,3,7),(24920,3,8),(24902,3,9),(24947,3,10),(24927,3,11),(24942,3,12),(0x87bd8,3,14),(0x3afc9,3,15),(0x23acd,3,16),(0xf9fe2,3,22),(0x19efa,3,23),(0x9bef7,3,37),(0xc4a73,3,53),(0x43101,3,56),(12922,4,4),(25223,4,5),(24419,4,6),(25628,4,7),(24886,4,8),(24862,4,9),(25450,4,10),(24772,4,11),(25114,4,12),(0x5ad124,4,36),(0x86798,4,56),(12373,5,5),(25388,5,6),(24427,5,7),(25148,5,8),(25144,5,9),(24595,5,10),(25157,5,11),(24861,5,12),(12164,6,6),(25622,6,7),(24498,6,8),(24512,6,9),(25402,6,10),(24561,6,11),(25304,6,12),(12046,7,7),(25314,7,8),(25418,7,9),(24267,7,10),(25297,7,11),(24698,7,12),(0x5c393c,7,36),(12302,8,8),(24594,8,9),(25106,8,10),(24638,8,11),(25329,8,12),(12320,9,9),(25098,9,10),(24630,9,11),(25329,9,12),(12058,10,10),(25066,10,11),(25377,10,12),(0x41311,10,23),(0x6bc83e,10,36),(0x111661,10,44),(0x1575e4,10,46),(0x1fb52e,10,47),(2479,10,52),(0x62ff5,10,54),(0x36548d,10,56),(12325,11,11),(25293,11,12),(11801,12,12),(82130,13,13),(21926,13,23),(0x25c65,13,36),(0x500a1,13,47),(0x6ee2b,13,53),(0x2cfa7,15,36),(133,15,45),(0x3429e,15,56),(13978,16,45),(39695,22,24),(11760,22,38),(24649,22,43),(17497,22,45),(0x5f2b2,22,52),(0x2dd3f,24,35),(0x632bc,24,36),(41108,24,45),(0x1c53e,24,47),(0x7cffc,24,56),(0x4afe7,31,36),(0x1d984,31,52),(0x267ca,32,35),(0x5da29,32,36),(0x27f09,32,48),(0x1abd6b,34,45),(0x2be1e,34,51),(29950,35,43),(0x81674,35,45),(73849,36,38),(0x3e4d4,36,43),(47591,36,52),(0xcbe97,36,53),(0x320f18,36,54),(1753,38,43),(902,39,43),(16202,43,46),(61892,43,47),(21819,43,48),(0x18727,43,56),(0x1222e6,44,53),(89077,44,54),(0x14fb99,45,46),(0x2c211,45,56),(0x122c7d,46,48),(0xa1f67,46,51),(0x505fb,46,54),(0x353f8,47,53),(0x72b1a,48,52),(0x60344,48,56),(0x67fd5,51,51),(0xb3cea,52,56),(0x547bf,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1728,![13,13,-20,-1,40,-6,-20,9,-1,-1,5,-8,-10]),(691,![4,-3,3,0,1,1,-1,-2,-2,-2,0,4,-2]),(4187,![23,8,-8,0,0,-3,2,-7,-7,-7,-24,-5,40]),(1237,![1,17,34,0,-18,21,-37,40,-22,-22,25,-21,18])]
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
theorem conclusion : AffineWireTree.Solves t2742 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2742

namespace W113Vega13.C04.N2743
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2743
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2743.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xe99c29f,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x823a3e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x73914de,0x1102111000,[.raw 2 0x3f5f57f 8 0x133020134020c04]⟩,⟨2,0x75d1ac,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04013402]⟩,⟨2,0x29fc3f9,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138020c04012c02]⟩,⟨2,0x2f75bb3,0x110012000111,[.raw 2 0x35f7fd5 8 0x134020133020c04]⟩,⟨2,0x2078192,0x1110012000111,[.raw 2 0x15f7fd5 8 0x134020c04013302]⟩,⟨2,0x5ba466,0x101001010021,[.raw 2 0x377ddfd 12 0x1320201370224020a020308]⟩,⟨2,0x180847f,0x100101211001,[.raw 2 0x37ddd7d 12 0x12e012d012c060137020a04]⟩,⟨2,0x3e6a21b,0x110101010021,[.raw 2 0x35dddfd 10 0x1310224040137020304]⟩,⟨2,0x29c05b,0x1000110121100,[.raw 2 0x1fd775f 8 0x138020c04013102]⟩,⟨2,0x2e08146,0x100101211000,[.raw 2 0x37ddd7f 25 0x12e020f370a360534052d0a240a2206160215020d0a0a1915]⟩,⟨2,0x2220a10,0x1001010100120,[.raw 2 0x1f777df 10 0x1370201310224020306]⟩,⟨2,0x4cfc5a6,0x101001020011,[.raw 2 0x377dff5 10 0x132020138020c020a06]⟩,⟨2,0x4a6fb57,0x111001020011,[.raw 2 0x357dff5 8 0x131020138020c04]⟩,⟨2,0x51c839f,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13702012e012d012c020a08]⟩,⟨2,0x237bf,0x112101010001,[.raw 2 0x35dddfd 8 0x136020137020304]⟩,⟨2,0x3acb24e,0x1001010101120,[.raw 2 0x1f7775f 10 0x1370203040131022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2743.length) := [(0x76c06,0,0),(0xed57d,0,1),(0xed418,0,2),(0xed744,0,3),(0xed689,0,4),(0xed2b4,0,5),(0xed3d1,0,6),(0xed747,0,7),(0xed44d,0,8),(0xed498,0,9),(0xed4cb,0,10),(0xed55e,0,11),(0xed588,0,12),(0x76cb3,1,1),(0xed75d,1,2),(0xed24d,1,3),(0xecfb0,1,4),(0xed46d,1,5),(0xed716,1,6),(0xed416,1,7),(0xed5ea,1,8),(0xed57f,1,9),(0xed514,1,10),(0xed5c3,1,11),(0xed70b,1,12),(0x76c25,2,2),(0xed23c,2,3),(0xed067,2,4),(0xed597,2,5),(0xed6fb,2,6),(0xed36b,2,7),(0xed5ba,2,8),(0xed54c,2,9),(0xed52f,2,10),(0xed6aa,2,11),(0xed639,2,12),(0x76c10,3,3),(0xed79b,3,4),(0xed446,3,5),(0xed4de,3,6),(0xed549,3,7),(0xed46e,3,8),(0xed4ac,3,9),(0xed512,3,10),(0xed7f2,3,11),(0x1d4e53f93,3,12),(0x654900c,3,16),(0x10aeb3ab,3,34),(0x4481e304,3,46),(0x76fe6ab4,3,47),(0x3a9dec8,3,53),(0x4c370af0,3,54),(0x76cfe,4,4),(0xed62e,4,5),(0xed3ce,4,6),(0xed72e,4,7),(0xed511,4,8),(0xed543,4,9),(0xed65c,4,10),(0xed709,4,11),(0xed45d,4,12),(0x76b3f,5,5),(0xed4d1,5,6),(0xed3a8,5,7),(0xed4bd,5,8),(0xed507,5,9),(0xed497,5,10),(0xed402,5,11),(0xed401,5,12),(0x76aaa,6,6),(0xed3b2,6,7),(0xed4cf,6,8),(0xed4d6,6,9),(0xed526,6,10),(0xed383,6,11),(0xed433,6,12),(0x76cd1,7,7),(0xed586,7,8),(0xed5a6,7,9),(0xed3f0,7,10),(0xed27d,7,11),(0xed593,7,12),(0x76a9e,8,8),(0xed55d,8,9),(0xed4c4,8,10),(0xed2c9,8,11),(0xed465,8,12),(0x76ab3,9,9),(0xed4c3,9,10),(0xed2ae,9,11),(0xed482,9,12),(0x76863,10,10),(0xed4e1,10,11),(0xed7fb,10,12),(0x2a02871,10,14),(0x16d107d3,10,31),(0xdb8b480,10,47),(0x3c143f99,10,53),(0x76c55,11,11),(0xed3ef,11,12),(0x768e2,12,12),(0x409bb7dc,12,13),(0x100578d3,12,25),(0x1774c5fd6,12,36),(0x45a7add,12,43),(0x2b27de44,12,45),(0x1b6c050d,12,51),(0x5a68c16a,12,56),(0x13bc19f9,13,47),(0x9aadf05,13,53),(0xea2de2c,13,54),(0x30fb709c,14,36),(0x1047ef69,15,36),(0x1451c603,17,36),(0x19cfbe,22,43),(0x2139873a,22,56),(0x1672f0a,23,51),(0x2afac68b,24,35),(0x4451e3e,25,47),(0x414d09e,25,51),(0xaa93b02,25,54),(0xffbd74,29,50),(0x5c675e3,31,46),(0x6616c5,32,48),(0xc60aea,34,43),(0x31ef69e8,34,45),(0x91e42824,34,51),(0x1005c26,35,39),(0x52ce2,35,43),(0x52eb9ed7,35,48),(0x30157580,35,54),(0x2b54e77,36,38),(0x6187358,36,43),(0xf1f3735,36,47),(0x45fa6502,36,48),(0x10964e15,36,50),(0x1c5c8742,36,52),(0x1c0932a3,36,53),(0xeacdddf3,36,54),(0xe29d5143,36,56),(0x491453e,37,45),(0xaa0bb,39,43),(0x25082,42,43),(0xd8de34,43,44),(0x3d550a1,43,47),(0x51061c1,44,45),(0x20bed1e6,45,46),(0x104317f5,45,47),(0x31e1f09,45,51),(0x9ef9c06,46,48),(0x271cfd84,46,53),(0x3d788950,46,56),(0x9aef66,47,49),(0x27c6af0b,47,56),(0x36c1d3b,50,54),(0x2cd043b1,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x395b6fa,![0,4,-3,0,2,1,-1,-2,0,0,0,-1,0]),(0x8800c,![4,-40,35,0,-22,-6,14,18,1,1,0,13,0]),(0x105c37,![21,-17,-21,3,23,-7,-14,40,4,4,0,-7,0]),(0x3cdeb,![13,-2,3,25,17,-10,-12,-13,-17,-17,0,40,-2]),(0x80197,![36,40,7,10,-31,-40,8,14,-1,-1,-1,-6,15]),(0x8a18c,![1,7,4,5,-7,1,-6,6,-2,-2,40,-3,-35]),(0x7e7332d,![1,0,3,3,-1,4,-4,0,-1,-1,0,-3,2])]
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
theorem conclusion : AffineWireTree.Solves t2743 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2743

namespace W113Vega13.C04.N2745
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2745
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2745.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x300d4,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,68991,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,81185,0x1001010101120,[.raw 2 0x1f7775f 18 0x136013501330130012f020c0c0131022404]⟩,⟨2,3952,0x1110010200111,[.raw 2 0x15f7fd5 12 0x135012d012c020b08013302]⟩,⟨2,87919,0x1011010200110,[.raw 2 0x1d77fd7 12 0x135020904012e012d012c06]⟩,⟨2,0x1f7af,0x110012000111,[.raw 2 0x35f7fd5 8 0x134020133020c04]⟩,⟨2,23955,0x1110012000111,[.raw 2 0x15f7fd5 8 0x134020c04013302]⟩,⟨2,0x347c5,0x101001010021,[.raw 2 0x377ddfd 19 0x1320205350524012101170214011005030a0f]⟩,⟨2,90214,0x1001010200111,[.raw 2 0x1f77fd5 14 0x135012f012d020908012e020a04]⟩,⟨2,0x19280,0x1102111000,[.raw 2 0x3f5f57f 8 0x133020134020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2745.length) := [(8195,0,0),(16657,0,1),(16880,0,2),(16631,0,3),(15864,0,4),(16576,0,5),(16694,0,6),(16329,0,7),(16468,0,8),(16470,0,9),(16534,0,10),(16796,0,11),(16633,0,12),(7693,1,1),(15660,1,2),(16657,1,3),(17260,1,4),(16782,1,5),(16681,1,6),(16853,1,7),(16730,1,8),(16874,1,9),(16647,1,10),(16439,1,11),(16891,1,12),(8185,2,2),(16170,2,3),(17929,2,4),(16227,2,5),(16299,2,6),(16913,2,7),(16351,2,8),(16416,2,9),(16988,2,10),(16619,2,11),(16249,2,12),(8160,3,3),(16789,3,4),(16545,3,5),(16346,3,6),(16725,3,7),(16579,3,8),(16504,3,9),(16585,3,10),(16360,3,11),(16419,3,12),(0xbc2b9,3,37),(0x1a8680,3,45),(0x2c766,3,46),(0x162dcc,3,48),(7467,4,4),(16516,4,5),(16913,4,6),(15726,4,7),(16340,4,8),(16307,4,9),(16132,4,10),(16899,4,11),(16618,4,12),(0x18228b,4,47),(8276,5,5),(16425,5,6),(16532,5,7),(16606,5,8),(16573,5,9),(16362,5,10),(16269,5,11),(16486,5,12),(8099,6,6),(16836,6,7),(16511,6,8),(16485,6,9),(16670,6,10),(16308,6,11),(16360,6,12),(8023,7,7),(16512,7,8),(16501,7,9),(16247,7,10),(16760,7,11),(16594,7,12),(8318,8,8),(16592,8,9),(16374,8,10),(16367,8,11),(16563,8,12),(8294,9,9),(16352,9,10),(16347,9,11),(16554,9,12),(8290,10,10),(16916,10,11),(16409,10,12),(20440,10,13),(8364,11,11),(16240,11,12),(8215,12,12),(0x90c56,12,24),(0x1f00b4,12,45),(0x1e0e56,12,50),(0x127421,12,54),(54686,13,13),(0x21e3c,13,29),(0x1bd14,13,45),(0x7cc53,14,36),(3111,14,43),(0x3454f,16,54),(15634,18,24),(2313,19,53),(46839,22,24),(0x2eb9b,22,53),(29590,23,29),(29642,23,51),(0x43a8b,23,54),(45449,24,28),(22189,24,29),(0x107b47,24,44),(0xb0429,24,45),(0x3b7e4,24,46),(0x4fec6,24,53),(67787,25,54),(0x2d314,26,47),(0x26917,27,36),(79935,29,52),(41487,30,54),(74091,31,47),(0x685dc,31,54),(50819,32,47),(80839,32,53),(54943,33,47),(0x2530f1,34,45),(0x82716,34,47),(0x23a9bb,34,51),(50511,34,52),(0xc79ae,36,36),(40008,36,38),(96116,36,42),(19768,36,43),(0x70c80,36,45),(0x1689f5,36,48),(0x1e1d4b,36,52),(16355,37,43),(244,38,43),(60305,38,46),(57863,38,53),(403,39,43),(14222,39,46),(628,39,48),(4513,39,53),(7787,40,47),(1803,41,54),(33844,42,53),(10816,42,54),(7086,43,48),(20740,43,53),(18503,43,54),(0x1a279b,45,46),(0x5811a,45,47),(0x4cb83,45,53),(0x4ef03,46,48),(0x61642,47,48),(0xc374b,47,52),(0x391ac,47,53),(0x16f6ed,48,53),(0x85d20,51,51),(0x1a4e9,52,53),(0x14343a,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(864,![15,-2,-22,-14,40,-5,-20,22,-1,-1,11,-15,-9]),(6654,![1,-2,3,0,1,-2,0,0,-2,-2,3,4,-2]),(1098,![13,-23,33,-5,11,-20,3,1,-17,-17,31,40,-16]),(0x1d930,![0,1,1,0,-1,2,-2,-1,0,0,1,0,-4]),(29685,![1,4,3,-4,2,-1,-3,-4,-2,-2,-4,0,2])]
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
theorem conclusion : AffineWireTree.Solves t2745 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2745

namespace W113Vega13.C04.N2747
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2747
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2747.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x6db844695b62ee390,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04013402]⟩,⟨2,0x5528ee87ce357d740c,0x1011010200111,[.raw 2 0x1d77fd5 23 0x535052d052c0a22021d021802160215020e0f13012e02]⟩,⟨2,0x16f8323022362e7bfe,0x1001010200110,[.raw 2 0x1f77fd7 17 0x1937012b012a1907012e012d012c020a08]⟩,⟨2,0x3fd274cb91588a7804,0x1011010200110,[.raw 2 0x1d77fd7 12 0x135020904012e012d012c06]⟩,⟨2,0x3406843446ccc358c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0xf9a257044abcc429ee,0x1102111000,[.raw 2 0x3f5f57f 8 0x133020134020c04]⟩,⟨2,0x1631b43f2046889cd2,0x100100211100,[.raw 2 0x37dfd5f 12 0x130020135012c0128020c08]⟩,⟨2,0x3ba9ed1fb156bf5d96,0x1001010121000,[.raw 2 0x1f7777f 32 0x137021936193504d83404d82d172b14291726322401dc2102841d0a0d09b017]⟩,⟨2,0x2a3f8afc75274fbb82,0x1000110121100,[.raw 2 0x1fd775f 26 0x1c8376434642d092b042603902428183217320f03a913013102]⟩,⟨2,0x458b6aa6180b1a7e46,0x1001010121100,[.raw 2 0x1f7775f 25 0x6e371934192d022b0e200a1c041a1818180e78130131022404]⟩,⟨2,0x14b5699e171653b9190,0x1000120111100,[.raw 2 0x1fdf55f 26 0x1c8376434642d092b042603902428183217320f03a913012c02]⟩,⟨2,0x2e96144119a5bfab40,0x1010010101120,[.raw 2 0x1df775f 26 0x1350203041932372f012b32240c21201d16180c130a12018713]⟩,⟨2,0x54cf13b2752a580cd4,0x101001010021,[.raw 2 0x377ddfd 19 0x1320205350524012101170214011005030a0f]⟩,⟨2,0x4f487b8a7894bee0fe,0x1010010200110,[.raw 2 0x1df7fd7 26 0x135022830282f012b061f261c061a101706130a120611018715]⟩,⟨2,0x11550c6333f194e78a,0x1010010201110,[.raw 2 0x1df7f57 32 0x13502030419377d36642f642d012b012a32221e1d321c1e180a151e0e01c819]⟩,⟨2,0x18b06630433ea58a6a,0x1010010100120,[.raw 2 0x1df77df 32 0x1350206a037192e202b02270a2102d41f02de1d1e1a0a1802d4120a0d06eb17]⟩,⟨2,0xa0260eb8b2ce54dc0,0x1010110101120,[.raw 2 0x1dd775f 19 0x5350524012101170214011005030a0f013202]⟩,⟨2,0x2d1eeaf01cc145e6f6,0x100101211001,[.raw 2 0x37ddd7d 12 0x12e012d012c060135020904]⟩,⟨2,0x45f671fdd91b41ffe,0x1011011200011,[.raw 2 0x1d75ff5 12 0x135012c0128020c08013002]⟩,⟨2,0x4d27f07ad406c98786,0x100101210001,[.raw 2 0x37dddfd 23 0x136012d012c061937012b01270a2014160a140a0d4b0f]⟩,⟨2,0x2ef31ae9996ac0341c,0x111021000011,[.raw 2 0x357dff5 26 0x12c0201c8376434642d092b042603902428183217320f03a913]⟩,⟨2,0x97430255de3930d174,0x110012000111,[.raw 2 0x35f7fd5 8 0x134020133020c04]⟩,⟨2,0x36ea50e05089a57306,0x1110012000111,[.raw 2 0x15f7fd5 8 0x134020c04013302]⟩,⟨2,0x37bc509aad26c75834,0x1001010211000,[.raw 2 0x1f77d7f 29 0x1370232364b351934192d032b032a0a21141f0a1d1e1c0a1614127d19]⟩,⟨2,0xe53fa09baa36acbac,0x110101200111,[.raw 2 0x35ddfd5 29 0x32364b351934192d032b032a0a21141f0a1d1e1c0a1614127d19013702]⟩,⟨2,0x7eba544a70b2b8fb2a,0x110101010021,[.raw 2 0x35dddfd 25 0x13102240402ac3701962f01962d0c2b1127321a3c1604bf0f]⟩,⟨2,0x47ec49de2a5e95de0a,0x101101010021,[.raw 2 0x375ddfd 26 0x1932372f012b32240c21201d16180c130a120187130135020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2747.length) := [(0x806286b9507b83a6500,12,13),(0x26314401f16cca5cc7c,12,33),(0x156fd2297983a45d878,12,43),(0x3c9ad622ba55cb1ab0,13,29),(0x22c1b8928e46bf9853a,13,45),(0xd753c412f286ab22a2,13,55),(0x1123a49c999fab0e1a4,14,14),(0xc1a41383a13b3ea64,14,15),(0x1bb41c57781c006944,14,16),(0x25d87c6494ad48fece0,14,47),(0x110a4e478fc7a23fa5c,14,54),(0x2e6cbea6e31eea3494,15,15),(0x82fe714d0a456c2d8c,15,31),(0x15322d7f1acdbd6af38,15,45),(0x1dacc1649b00a66ac2,15,48),(0x21887619ee209a2884,18,18),(0x112655ff2fa9291fc,18,38),(0x1ff306670c9ab633f44,18,45),(0x26653430be578a02f90,18,46),(0x1e704d93e90c7e6b524,18,54),(0x137f5cbcc95af3d5d18,18,55),(0xeab8b5206ad5757470,19,45),(0x3b346ccf9879f6457c,20,32),(0xb4a293be67c10d146,20,43),(0x1cea0da355663f6caae,20,51),(0x28b279f1a753703c2ba,20,53),(0x13d76bae2bed9d335ac,20,55),(0x700966ef459eb7dc80,21,47),(0x801174dbb01c46c730,22,22),(0x1d6f582517d507f7f0,22,53),(0x56aabf9d1e510ecd60,22,55),(0x2fb204dc2077c189550,24,36),(0x16fac659d273d61cf2c,24,45),(0x55eefbafaca501f26,24,47),(0x1e11ae9b165998759aa,24,54),(0x48a53ce4cb802cd074,25,29),(0xce7152add94c03e24,25,48),(0x5fd407b75fe3b690a,26,45),(0x1015186a1aec7e719b2,26,55),(0x8f8d2964ec726fe0a0,27,36),(0x3974627c9140fca4e6,27,47),(0x269a7f9f3fca0d573cc,27,53),(0xa9730921bab0e48be4,29,29),(0x468f2765f915733fd8,29,32),(0x63216369930bb480dc,29,33),(0x6d8c462b9524cca9e,29,43),(0x2bfd7e749305ed79ac,29,51),(0x17839360886a96771b0,29,54),(0x62da743a439c17ebf8,31,31),(0xf7604740b19a0033b4,31,34),(0x1477a1d81a84cb6f700,31,45),(0x63a3c40658c686e93a,32,37),(0x52be3dad800b5ca486,32,48),(0x499474f51565e516410,33,36),(0x66375a9c82bbd0d88a,36,38),(0x2bc0525a5d5ef4c732,36,43),(0x2f9c75d5eee56995b,37,43),(0x71c1601b8055a3384,38,47),(0x173417607deea1c15c,38,48),(0x26f91a653596a72e9,39,48),(0x1caa32637bebc67492,41,45),(0x1ef594c9e157528040,41,55),(0x439231fc96337cb9d0,43,48),(0xfe3d2278b95cee52ae,48,53)]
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
theorem conclusion : AffineWireTree.Solves t2747 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2747

namespace W113Vega13.C04.N2749
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2749
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2749.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1d0b5d9d0297452d149f2f14e0,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138020c04012c02]⟩,⟨2,0x1f515c0a41d3277ad6f4bbdac0,0x1102111000,[.raw 2 0x3f5f57f 8 0x133020134020c04]⟩,⟨2,0x1066f6c8555395d7440b695750,0x1011010200110,[.raw 2 0x1d77fd7 12 0x135020904012e012d012c06]⟩,⟨2,0x4cd43e5829aa7f003829c0150,0x1011010100120,[.raw 2 0x1d777df 12 0x13502090401320224020306]⟩,⟨2,0x66058062886a0201b4280e0e0,0x1011010101120,[.raw 2 0x1d7775f 12 0x13502090203060132022404]⟩,⟨2,0x1b84bfaad3bdc3e25d46825450,0x101001020011,[.raw 2 0x377dff5 10 0x132020138020c020a06]⟩,⟨2,0x784e7c52f6280377ac11f4050,0x101001010021,[.raw 2 0x377ddfd 19 0x1320205350524012101170214011005030a0f]⟩,⟨2,0xad9c696cf7356e07093955c60,0x111001020011,[.raw 2 0x357dff5 8 0x131020138020c04]⟩,⟨2,0x209f397caa4e112f76ed669d0,0x1011010201110,[.raw 2 0x1d77f57 14 0x13502090203060136012d012c06]⟩,⟨2,0x541a57ea5e477d57bb7ef5c50,0x1000110121100,[.raw 2 0x1fd775f 8 0x138020c04013102]⟩,⟨2,0xd62a712121db4b8092ebfbb90,0x1010110101120,[.raw 2 0x1dd775f 19 0x5350524012101170214011005030a0f013202]⟩,⟨2,0x6b0f8e2d0cd2b320b730c7520,0x1110010200111,[.raw 2 0x15f7fd5 12 0x135012d012c020b08013302]⟩,⟨2,0x4913e051164a6b35f69f25f00,0x100101211001,[.raw 2 0x37ddd7d 12 0x12e012d012c060135020904]⟩,⟨2,0xc44e5590ae5d5e4818d8a2360,0x110012000111,[.raw 2 0x35f7fd5 8 0x134020133020c04]⟩,⟨2,0x14d05540da025539c72727d400,0x1110012000111,[.raw 2 0x15f7fd5 8 0x134020c04013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2749.length) := [(0x962d21ba87bc93e07d1e1f420,3,18),(0x6cd36ac5120270f84b51769780,3,20),(0x18ad84424a586d80602aee3980,3,22),(0x252281943a60d28ee461ac43c0,3,24),(0x5285769bf3bd6b666b6e2cda20,3,28),(0x1569f5bb458761df09a225e5560,3,34),(0x1a856477c43cd25d3be2a82800,3,37),(0x242f04f660f8dc815bfe9ab19e0,9,53),(0x4c4c4aae141af97e4571e57100,10,36),(0x22c016ce529e9ad4544ddcd4ca0,12,35),(0x1b41d0da7025ee5e2f6100d7c0,12,43),(0x2f57cef7978f023b518da00ab50,12,45),(0x2b759fd108b24010a7eb6b0cbea,12,47),(0xcf1f70afc337c10c1ed9182750,12,50),(0x67769117e686727d9497bea540,12,51),(0x49d4fb3d6536ae39b655297930,12,52),(0x209c437e5c6630d68ba1945c80,12,54),(0x315fbb865e189dd8136700b150,12,56),(0xd0dfe4d9ff55de2f2face38e0,13,22),(0x2306b2960a13bb443d3078d500,13,45),(0x33bdd1d76b4ba5c677bc7317f6,13,47),(0x33263277f044a05b5efd0c0e0,14,36),(0x43f030e5e6014d8e0b62f515d8,14,47),(0x79442b2121a39b84c29a8e4ad0,14,53),(0x2f54621e75849fffcdbd2223f0,15,45),(0x2a83df4b69a6565c901c080730,16,45),(0x34427be9dee6cccd19e46cb620,16,52),(0x1bd4e484f060ed6c92774bf348,17,47),(0x36e19877664dab55df8b8037f0,18,45),(0x27970b92f7ce9dc8046c9b7fe,18,47),(0x200f3d4c64cb434fa84b00a720,18,51),(0x4a6db302583348fc92b63b650,18,53),(0x2a7679c0f53bd05144762f8440,20,53),(0x4728da20ddf4db3293bf3bbf20,22,36),(0x3946e98f8ff3820cb4b156dfd0,22,47),(0x90808e43b9890177cec4d6d80,22,51),(0x470af196c16541abc0629ffcc0,22,56),(0x5ffb1bd007086c62573e77e420,24,45),(0x39bec03d42cb1033a17b6b7060,24,46),(0x182ec67e8d5f7ff0371b3fbcf0,24,47),(0x3036ed78ba015f36c428df0f10,24,51),(0x4cb17a23604aab1da74f306000,24,53),(0x3f093b042a3a5b47102198b60,28,36),(0xddf4655c5a3c3e2fb414da870,29,45),(0x49479152fd1e29aaede56f3c30,29,50),(0x1d261d362b23bd1c98eb9ae0a0,29,51),(0x3044b621efa80bddd47aba41a0,29,53),(0x17f4be5ffff04a437c57d0d460,31,36),(0x27cffba91d5a92933a83cd24c0,31,55),(0x17933e2e022a7eb4009cd54ae0,32,36),(0x1c9ac1841804896f607e4ccc00,32,48),(0x2a739cd7a2e8ae71c4760d90,34,43),(0x2dc63c03830764e0f16f328a20,34,45),(0x567d5c02cb71f2c692a3ae3d0,34,50),(0x29097c3e2cb59ac164cad2ca80,34,53),(0x7a5667d50ce969a3832e75d10,36,38),(0x752426e3359a0d6dbe4f04a500,36,48),(0x362cf87631580874c948343250,36,55),(0x1c1d4faa9f9499270f612ef48,37,43),(0xc2c56775d2d47210b17ec3220,37,45),(0x1d0b4b2745819714bf36ee9c8,41,45),(0x5a54c44838c462fa9a829aee7,43,47),(0x5af1f47225b720e4804745fd0,43,48),(0x3ff3f560a22e0057bdcf2190,43,55),(0x940ce7ac6b0de2b5573ecdb67c,45,47),(0x4347422b7218e4458686388961,47,50),(0x2f13af472eaf257defa2830b98,48,53),(0x19bcf4fb4d224100723922e840,48,54),(0x5148a1000af4ccb13a4fb39808,48,55),(0x93daeda368600c4669f78f9e0,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xcf7f34336fae1e3d53bd6a040,![2,-1,1,-1,-1,1,0,1,2,0,1,-3,-4]),(0x1bd7cd4f1c87c92110cc1380,![12,40,28,-35,-13,-30,-11,0,11,-25,-3,-11,12]),(0x7df59c7b562996934de92dc00,![2,-2,1,0,2,-1,-1,3,-2,-3,2,4,1]),(0x1c796e443ec1a74bd7a06820,![15,-6,18,-6,-12,12,-17,28,2,-21,20,-5,-40]),(0x15429aebbb6c73d7381a728a00,![1,4,3,0,-1,-3,-1,-1,-2,0,4,-1,2]),(0x504fc68bf529562ea5751300,![5,-11,29,-11,13,-40,8,31,-2,-25,18,12,35])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 125
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t2749 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2749

namespace W113Vega13.C04.N2750
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2750
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2750.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x4c33278f4898912fe,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x38d7fae61efc88c66,0x200100111100,[.raw 2 0x3fdf55f 23 0x130020f380535052f052c021f02180217020f020d1413]⟩,⟨2,0x1782ddf5517989c9d0,0x101001010021,[.raw 2 0x377ddfd 19 0x1320205350524012101170214011005030a0f]⟩,⟨2,0x124cde90aa06be2232,0x1002100111100,[.raw 2 0x1fdf55f 27 0x323819331430192d012b0220021d1e180216020f1e0a4b17012c02]⟩,⟨2,0x18d34fd7a0eac5e86,0x1001010100120,[.raw 2 0x1f777df 39 0x2933801e13602933502932f0c2b012a0127322332220a1901e6185a1604d81901310224020306]⟩,⟨2,0x1d83fb40b5fad251c,0x1001010101120,[.raw 2 0x1f7775f 33 0x1963801963501962f01962e062b01270a1a78183c1602ac0302c5150131022404]⟩,⟨2,0x2473fc84de18e8034,0x1201011000011,[.raw 2 0x1f75ff5 10 0x12f020c040130020a04]⟩,⟨2,0x794bd04bc4da5ebe8,0x1211001000011,[.raw 2 0x1d7dff5 8 0x138020130020704]⟩,⟨2,0x59a4b41ef8158d17a,0x110011000211,[.raw 2 0x35f5ff5 27 0x13402323819331430192d012b0220021d1e180216020f1e0a4b17]⟩,⟨2,0x29baddf5631a9ff2a,0x110012000111,[.raw 2 0x35f7fd5 8 0x134020133020c04]⟩,⟨2,0xbad896da2e678e49e,0x1001010200110,[.raw 2 0x1f77fd7 41 0x2933801e13602933502932f0c2b012a0127322332220a1901e6185a1604d819012e012d012c020a08]⟩,⟨2,0xeb25cef8a2d483a04,0x1110012000111,[.raw 2 0x15f7fd5 8 0x134020c04013302]⟩,⟨2,0x22d9288ba068dc904,0x1011011200011,[.raw 2 0x1d75ff5 30 0x3738553519331e2c012905280a1f0a1c0a1916170a160a15018719013002]⟩,⟨2,0xc52b80c659ff863e,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04013402]⟩,⟨2,0x10d64ba8cda980bac,0x1011010201110,[.raw 2 0x1d77f57 39 0x323801e13519330196311930322f012b032703263c1846161e1403c20303901b0136012d012c06]⟩,⟨2,0x5375e9b7571e483b2,0x1001010201111,[.raw 2 0x1f77f55 30 0x193501c82f01af2d012b06273c1a0a1850160a12320302f7150136020a04]⟩,⟨2,0x3b71bf9b21ff31f4c,0x110101010021,[.raw 2 0x35dddfd 33 0x13102240401963801963501962f01962e062b01270a1a78183c1602ac0302c515]⟩,⟨2,0x33e384e007e1a4014,0x110101011021,[.raw 2 0x35ddd7d 39 0x131022402030602933801e13602933502932f0c2b012a0127322332220a1901e6185a1604d819]⟩,⟨2,0x2510afb2307c2bcce,0x1001010201110,[.raw 2 0x1f77f57 37 0x1963801963501962f01962e062b01270a1a78183c1602ac0302c5150136012d012c020a08]⟩,⟨2,0x1b66ba473a89ef9c,0x1110010200111,[.raw 2 0x15f7fd5 36 0x1dc38019135028e3401912f01c32d022a022932230386221e1a1410580f03d119013302]⟩,⟨2,0x34f64b5103d5c428a,0x1102111000,[.raw 2 0x3f5f57f 8 0x133020134020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2750.length) := [(0x1586198e790c3379f8,3,15),(0x22877dd80fef91612c,3,24),(0x24137ac3c0edf55f0,3,38),(0xaf9e9c5c3c85ccf06,3,39),(0x16ab069172075a756,3,42),(0x981214094d9fc211c,3,43),(0x9a9a1d2a3b1208fba,12,43),(0x1a4cffc7eb9182b34c,13,13),(0x586d5b670f238f0fce,13,45),(0x20ad9d36eb389d5150,13,47),(0x4710a9573ade43da2,13,50),(0x1da0b04c9e38a256c,14,56),(0x247e4a43dcd18cfe0,15,31),(0xa7f64d1ae55a0afb4,15,52),(0x34e1be02f6dc41d19c,16,45),(0x163bbbf6762749fbaa,17,45),(0xc7c06f8cf1cb807ae,17,53),(0x26f9b3707022965ee8,18,45),(0xce67264b9fbae12d8,20,47),(0x5b3bb9a9a80be07b0,20,51),(0x2d58b5c1f5f389abc,21,56),(0x1d482f5c3a7e657e4,22,22),(0x12e6ba38aa3422da98,22,23),(0x2ef17d2048ecece58,22,36),(0xb38fa86a8d1ae9dce,22,47),(0x27a095196cddd9fba,22,51),(0x37718b045ce7287374,22,53),(0x1ce9581956f0785cda,23,56),(0x20117b142edcbb848,24,29),(0x703f7ac159e44b3708,24,36),(0x39a2167f52d1a852a,24,43),(0x29b60d93a85dd81504,24,51),(0xe0eeb3e439e09e3ea,24,53),(0xa53701e4c2e8a76b6,25,45),(0x21672e46c1ff146b76,25,47),(0x13cdf364926de7dc34,26,36),(0x533c8237db416b932c,27,36),(0x36335ef01e25d7b6d4,27,53),(0x19276cfcd0908a9fe8,28,36),(0x178053341863d0342e,28,51),(0x61704718a87b778,29,29),(0x45a6ee40132b310b56,29,44),(0x372ee79e06409e459e,29,51),(0x64234efe0f1b4d648,31,31),(0x19b8b492a08504bf20,31,45),(0x18e2c3f0204301d1ce,31,52),(0x3b466e14ae94bc18c,32,32),(0xe9b2c5cae9f0c72d8,32,48),(0xd07c6889825cd3202,32,52),(0x1c1b63db96c72cad10,32,54),(0x6353b02ece8348890,33,45),(0x47866a7c974ac601c,36,38),(0xab63e64508903aa8e,36,43),(0x484e1f92e6446b385,38,47),(0x3935df26e2ffc9d37,38,53),(0x2a141f2767f2ff570,38,56),(0x344aae5a1d3b4463,39,45),(0x25d5c72a3e8e38d0a,39,53),(0x38187b03592b52476,39,56),(0x24bfb89d9a2b71b53,41,47),(0x18a819e509a30ed66,42,53),(0x2038e29c4b4ab9ab,43,43),(0x913cf8545d332444,43,45),(0x6b615676f6635a93f,43,47),(0x2736724bc05d4ddd0,43,48),(0x42c9ab317ae39b588,43,53),(0xb9d9f638a78b3dbae,43,56),(0x11872461e8eae4cbd5,47,53),(0x9f35259368d34ab4,48,53),(0x1c902bc58fada883d0,51,51),(0x679470e4a593ea96d,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2750 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2750

namespace W113Vega13.C04.N2754
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2754
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2754.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,93583,0x1010210101100,[.raw 2 0x1df775f 28 0x132021930412f032b322406212e1d10180a17061314120a0d019b17]⟩,⟨2,0x47df7,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,52192,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,51827,0x1010120101100,[.raw 2 0x1ddf75f 8 0x13202012f020404]⟩,⟨2,0x23c3e,0x1010110201100,[.raw 2 0x1dd7f5f 23 0x132020f311430142f012b28230a1c08190813020d3c13]⟩,⟨2,30048,0x1000120111100,[.raw 2 0x1fdf55f 8 0x134022404012c02]⟩,⟨2,54912,0x1001010121100,[.raw 2 0x1f7775f 8 0x134020131022404]⟩,⟨2,10541,0x101001010211,[.raw 2 0x377ddf5 15 0x1931192f192d012b0126190b013202]⟩,⟨2,0x18847,0x121001010011,[.raw 2 0x377ddf5 6 0x13102013202]⟩,⟨2,0x27abc,0x1011010200111,[.raw 2 0x1d77fd5 28 0x193519331932192d012b01296422141d0a1928161e0e019617012e02]⟩,⟨2,3098,0x100101211000,[.raw 2 0x37ddd7f 28 0x12e02193519331932192d012b01296422141d0a1928161e0e019617]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2754.length) := [(9077,0,0),(18304,0,1),(18275,0,2),(18216,0,3),(18161,0,4),(18271,0,5),(18211,0,6),(18211,0,7),(18270,0,8),(18009,0,9),(18045,0,10),(18428,0,11),(18164,0,12),(9219,1,1),(18468,1,2),(18047,1,3),(18407,1,4),(18036,1,5),(18097,1,6),(18040,1,7),(18206,1,8),(17781,1,9),(17921,1,10),(18256,1,11),(17875,1,12),(9250,2,2),(18032,2,3),(18445,2,4),(17997,2,5),(18081,2,6),(18034,2,7),(18167,2,8),(17829,2,9),(17974,2,10),(18166,2,11),(17935,2,12),(0x255db6,3,3),(18212,3,4),(18297,3,5),(18288,3,6),(18316,3,7),(18291,3,8),(18326,3,9),(0x3157e9,3,10),(18318,3,11),(0x6c5a5b,3,12),(0xb6084,3,13),(0x2355d,3,14),(0x76d4d,3,21),(0x12a683,3,35),(0x2a3e5a,3,36),(0x75969a,3,44),(0x396f3,3,49),(9026,4,4),(18187,4,5),(18225,4,6),(18123,4,7),(18392,4,8),(18150,4,9),(18146,4,10),(18216,4,11),(18114,4,12),(9143,5,5),(18307,5,6),(18313,5,7),(18331,5,8),(18427,5,9),(18360,5,10),(18236,5,11),(18360,5,12),(9161,6,6),(18313,6,7),(18163,6,8),(18386,6,9),(18316,6,10),(18279,6,11),(18358,6,12),(9144,7,7),(18478,7,8),(18268,7,9),(18286,7,10),(18324,7,11),(18255,7,12),(8740,8,8),(18925,8,9),(18724,8,10),(17840,8,11),(18773,8,12),(8659,9,9),(17563,9,10),(19207,9,11),(17903,9,12),(8891,10,10),(18937,10,11),(17989,10,12),(8775,11,11),(18635,11,12),(0x17eecd,12,12),(14282,12,18),(0x85ae2,12,24),(0x5cdaba,12,45),(0x32a83b,12,47),(0x631e3,12,48),(0x2ffa49,12,52),(0x33e01,15,47),(0x5f9b5,17,46),(0x6028d,17,47),(0x316e9,17,50),(29694,18,43),(0x67a2e,18,46),(40118,18,47),(4782,19,43),(0x1bf41,20,47),(0x8215c,21,47),(0x66ab9,22,24),(46500,22,29),(0x2ef30,22,31),(0x97c48,22,36),(22362,22,43),(0x224ac,22,44),(0xd4ea0,22,45),(0x42c18,22,53),(5308,24,35),(0x28960,24,40),(0x5da2a,24,46),(79242,24,47),(10168,24,50),(0x198e4,25,53),(60515,28,29),(0x4b684,28,36),(0x4c790,29,40),(0x3d957,29,45),(0x1d175,31,50),(0xb0d5d,32,36),(19706,32,43),(0x306d6,32,47),(0xd57be,32,50),(0x1568bc,34,40),(49337,34,43),(21514,35,43),(0xfb91c,35,45),(0xc8c80,35,47),(0x15309f,35,50),(0xa2068,35,52),(73660,36,43),(0x37f62,36,47),(2957,39,43),(18122,39,45),(0x69539,40,40),(16105,40,43),(0xa2950,40,46),(0x78365,40,48),(797,43,43),(4721,43,45),(1515,43,46),(0x13a5ae,45,46),(0x7b1ee,45,47),(0x83a0b,45,50),(0xa573b,46,48),(0x1f0f3e,46,52),(0x33c92,46,53),(36164,47,50),(0xec028,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(95784,![1,1,-1,0,1,1,-4,1,0,0,1,0,-3]),(9407,![4,0,1,0,0,0,2,0,-2,-4,4,1,-1]),(691,![12,3,-1,0,-16,-10,9,-16,40,14,11,-17,-18]),(1157,![9,8,4,0,4,-2,-3,4,-28,40,29,-33,19])]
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
theorem conclusion : AffineWireTree.Solves t2754 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2754

namespace W113Vega13.C04.N2755
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2755
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2755.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x3207e49be91da82a8,0x1000120111100,[.raw 2 0x1fdf55f 8 0x134022404012c02]⟩,⟨2,0x36fccba29a74590a0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0xc3b7b955320b822cc,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x142331ae3cdd5bdf2,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04013002]⟩,⟨2,0x9cec2cb5d0664561c,0x111001020011,[.raw 2 0x357dff5 8 0x131020134022404]⟩,⟨2,0x3831b1700952d47d8,0x1020110101100,[.raw 2 0x1fd775f 6 0x13202013102]⟩,⟨2,0x25997f332e591f9c0,0x121001010011,[.raw 2 0x377ddf5 6 0x13102013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2755.length) := [(0xe6243da3d520a7404,3,13),(0x3cfb5b6beb94fec228,4,35),(0xe396e017cbe3091c4,6,18),(0x1ffe3fdd2e144f31c,9,43),(0x8584d817692a5f0f4,12,12),(0x20219cbcc3e5f74d8,12,38),(0xb8774a880fe315edc,13,53),(0x1dd9eb3c6f300cd50,14,14),(0x25a169998a0bb116,14,43),(0x39379e25ff701834,14,45),(0x8aaed02e702b98570,14,50),(0x19c0ffa87192945a26,14,53),(0x744b478324d48f1dc,15,45),(0x35132049ea594574a,15,53),(0xc68acb7260aa09476,16,53),(0x3541a9ccb5e36082,17,53),(0x33e3e2d64a3b55d74,18,23),(0x2260a79daa7250484,18,43),(0x2304f135637eca81ce,18,45),(0x13f99d7562f6437aa0,18,51),(0x3180e4a69481c6036a,18,52),(0x19a1cb8af1c16716ea,18,53),(0x96d998635c2ffa062,20,40),(0xa837096e1c21c771a,22,40),(0x611ed4f2c284a288,22,43),(0xa08768ad136f0e540,22,47),(0x9378d4b8a5c163d98,22,50),(0x6477a40bdb87aa070,22,51),(0xf1cdadaa339c1ab5c,22,52),(0x4dbdcfbf7327ce72c,22,53),(0xa2398ab8b488c4994,23,52),(0x45e1a6d7a8283a3b0,24,35),(0x6c11cdf0927a32b1a,24,40),(0xc62719741f410390e,24,47),(0x6e9d390f6bce55de6,25,48),(0xe7ac8b4a2b3683740,26,53),(0x1fc0b7a1fd35e4bee,27,47),(0xf9934b2e8b565bc50,28,36),(0x15ee4e129fa5a0dfe,28,43),(0xa9e4aa690fb756f7c,28,46),(0x4854d6b2e51f5b6e6,28,51),(0x77b68cc46e78a242,28,52),(0x126e85990495dbd402,28,53),(0x1b0602c0ce0b08aa26,29,40),(0x416f42439a67e0884,29,46),(0xcd328ff2eab854fe4,29,53),(0xf098dbbcb10a2e292,31,47),(0x14042cb489a9343ba,32,47),(0x2affdcf0540c092a06,32,50),(0x112fca86e25d4e2d80,33,35),(0x60a9092c1ccbf2946,33,53),(0x19854ee6d9d30f46c4,34,34),(0x31f87d0f28b040373a,34,45),(0x20ba69b834bf356d44,34,46),(0x10a9077f509e0cae20,34,48),(0x75c7ce213a5de64,35,36),(0x772ff4714852cf60,35,43),(0x7075451ef7858545a,35,48),(0xca243683408b9457e,36,48),(0x9a35c40de5b7e220e,37,45),(0x6f8c5f8953abbfd72,37,52),(0x6ead98e8ba0b6348,38,45),(0x31b6f84680c2690fe,38,47),(0xb596703e5a6aa36,38,53),(0x5783158a4a646521,40,43),(0xe8d5ebed5fac13aca,40,44),(0x12e7d4f1f374ec855,40,50),(0x15263c8c8847622888,40,51),(0x9aac561e149f34bb,41,52),(0x3b160ffa0daa4203,43,43),(0x24ecb1dc0b6eb9d57,43,47),(0x55fb5cdfb5b1491ca,43,50),(0x1483f5c6eefad6063,43,51),(0x35e34b58a278d6deea,45,47),(0xd1c5736953c498f85,45,48),(0x4211b1f4f484ae073b,45,50),(0x1524a46c4266842e82,46,46),(0x1595bd979d908cd2bd,46,48),(0x189f940d64daa4946f,47,50),(0xe9866a880efbe6c4a,47,51),(0x1293831b7e32eee68a,48,51),(0xd89b07b5c6c3075f1,49,49),(0x1c7d605c009944b2c3,50,50),(0x16db5a9351aa94f7dd,50,51),(0x9c6d02ee57e952611,50,52)]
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
theorem conclusion : AffineWireTree.Solves t2755 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2755

namespace W113Vega13.C04.N2757
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2757
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2757.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x4e26b3aaa861341b9d395c,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x195e8d7fffaf4a18ef7fa4,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x25035965e5488536ced3b4,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13502012e020904]⟩,⟨2,0x3ce6a5eb5f8104db851f7c,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13502012802]⟩,⟨2,0x103a79271985c559bd5a8a,0x101021010011,[.raw 2 0x377ddf5 8 0x12f020404013202]⟩,⟨2,0x15727ee1c282bcb4a18fda,0x121001010011,[.raw 2 0x377ddf5 6 0x13102013202]⟩,⟨2,0x1336c8cecc0027bff8c8cc,0x1000110101120,[.raw 2 0x1fd775f 29 0x535143414320a2f0a2e012b0a2206190a180210140c28031e19013102]⟩,⟨2,0xc76d9f75e2add79d8c776,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04013002]⟩,⟨2,0x160a022463eb6e67b39e56,0x101201010011,[.raw 2 0x377ddf5 28 0x1930412f032b322406212e1d10180a17061314120a0d019b17013202]⟩,⟨2,0x83a758e923617cca9cfa2,0x1201011000011,[.raw 2 0x1f75ff5 12 0x12f020c0401320131013006]⟩,⟨2,0x30c308d08383c64e83d90,0x1011010200111,[.raw 2 0x1d77fd5 17 0x5350a22021d0218021604150f0d012e02]⟩,⟨2,0x211a6fee598ec3c0146602,0x211001010011,[.raw 2 0x3d7ddf5 12 0x1310201320130012f020c08]⟩,⟨2,0xbda442570b02c1c9bdb34,0x1001010111120,[.raw 2 0x1f7755f 23 0x1962e062b0126141a321832160a143c0d01af11013402]⟩,⟨2,0x8ee4cb4dd4985fe1b05f0,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a0229032614210a1f1e1a66180a140a12029813013402]⟩,⟨2,0x1056865cd004257611cdbc,0x110101001021,[.raw 2 0x35ddf7d 25 0x1340203040d2b0129072602ac220a1a3c193c183c0d02c511]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2757.length) := [(0x4d31d1f2d30559e098fe44,3,26),(0x8f497297d62db5bd054c7c,3,31),(0x7620b5f0bf8b2de6192fe8,3,33),(0x923787eb7070af2053f50,3,38),(0x15d7518ebd186fb9f439ce,3,39),(0x1954ea3608e92987fb43d0,3,41),(0x4325f6b00fe742a646d08,3,42),(0x55a901bf061d96b5530640,6,14),(0x9023313d599257a59c7678,12,14),(0x180ed70e97034f073f64b7c,12,23),(0x31f4ef61c66af1d0618ad0,13,14),(0x2b954894befab54c153494,13,45),(0x6f026fa8cf0d55495d7460,13,47),(0x5e379b9eb672e0c37d7b28,15,35),(0x82857cd132be262e1283ba,15,50),(0x6a0ef8063859748e374608,15,52),(0x68cbaf84034555bacf261c,16,45),(0x3c3e43757964208e105d0,16,51),(0x4e65864c5f279c8937e46,17,43),(0x21ac66590b3cd9ed4c7c4,18,23),(0x71bab104a7be577ed8e1e,18,43),(0x5e8da2b7e36ef05e9c3d8e,18,45),(0x44f8748cdfb1bf64013148,18,46),(0x71f324bd98956c23212488,20,40),(0xec62b236d14226ad90f5e,20,47),(0x201f2150411da961db12de,21,47),(0x1267f6a70d37536f6ee410,22,24),(0x388298bdae3b079512f10,22,29),(0x2728a3af3b6432f76a66cc,22,31),(0x4f79e55392f94991b9154,22,33),(0x47ba835f4242b91d18929c,22,40),(0x43751be32a22fe98ded0e6,23,47),(0x22277cd4224cd75bcbfca0,24,25),(0x3e6b6198b75ab2b403bf84,24,49),(0x17f1e47208309998b4cb0,25,35),(0x2eb4bdf462a2e5d0d80b0c,25,45),(0xa0f579e52034f76acc9758,26,35),(0x4ccc4eb8b15fac42c9799c,27,52),(0x11387c399a7564c7e05a2a,28,40),(0x994e54054cd1722ba514e4,28,46),(0x4078cf9948a84f0fb2f496,28,49),(0x3f4d933a421c1a79f14dec,29,40),(0x86286b29fe8a8597f15984,29,47),(0x7272a30aa0e29d22bb2abc,29,49),(0x6c6ed19bd618ef1fb5da56,31,50),(0x14d81a8f181896aedcd104,31,52),(0x5cceb351e2024335179c,31,53),(0x14a3639ad74c9f78c090e4,32,32),(0x266523c231bac6aee8d44c,32,48),(0x395eeaae1536430fe9d47c,32,52),(0x9e5b1236b58089acc8e19c,33,47),(0xab04404e1b78c5fedf818,33,53),(0x8655d6995f9560227aeae,34,43),(0x109bfef70c489d3475a82a8,34,51),(0x27c94efbf8ed5c2782a3c,35,41),(0xb9f59a7969aa664e6b472,35,43),(0x15ca5c416b280b5c486c640,35,48),(0x45c4abe7c828c6acc371f,37,43),(0x4b880f621701aec696c76,38,47),(0x146ec5ee256cf0e71fa5b,39,43),(0x47603708912c63927865f,39,45),(0x56a5f9cdedee79f754deb,39,47),(0x5c0daafb9ae9b9db94596,39,51),(0xc9737ec69987ce16221cc,40,41),(0x156ea690879a2f93159ba5,40,49),(0x4eaa96a6c85e6b636714,42,43),(0x4735cfde8d62fccf05f22,42,50),(0x4e007d4c8f9b7cfad74,43,43),(0x1d0fca63551238139023d,43,50),(0xa4eaa26a4832a8d943703,43,52),(0x14298ed2b2456435208c87,43,53),(0xd67bd2ac6efbad6f444c66,45,46),(0x51de435179ec3fc1798976,45,53),(0x69079318668d6f89aa2608,46,48),(0x85bc9280b8d3517672f70a,48,52),(0x50bbd1f44379c54b2b219f,51,51),(0x3d8de04e79c2c96eb4ae3d,53,53)]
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
theorem conclusion : AffineWireTree.Solves t2757 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2757

namespace W113Vega13.C04.N2758
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2758
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2758.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x3f0bc747cbb024f0e45f30,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x118ae11fd7a7ae4d926953c,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x18f82010385c3453b7b4d6,0x1010120111100,[.raw 2 0x1ddf55f 8 0x132020404012f02]⟩,⟨2,0x2d36487fa8c88d21b56d50,0x1010210101100,[.raw 2 0x1df775f 28 0x132021930412f032b322406212e1d10180a17061314120a0d019b17]⟩,⟨2,0xf5970b54e0cf9908b07e,0x1010100111102,[.raw 2 0x1ddf55f 10 0x1320131012d06012f02]⟩,⟨2,0x1c9459128efc3b834257e6,0x1010110101200,[.raw 2 0x1dd777f 15 0x132021931192f192d012b0126190b]⟩,⟨2,0x5d54e8db05c8fc67d74a44,0x1000110101120,[.raw 2 0x1fd775f 31 0x19342832192f0f2e022b14241e2208190e180210020d320c4603371b013102]⟩,⟨2,0x2d7f279afa90155972b04c,0x100100211100,[.raw 2 0x37dfd5f 25 0x130020a350f340a3205250a23061906160215020e040d1e15]⟩,⟨2,0x24ceba2c8da51ffca129f2,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04013002]⟩,⟨2,0x1eb05d5c7d90dd65b4e112,0x1201011000011,[.raw 2 0x1f75ff5 12 0x12f020c0401320131013006]⟩,⟨2,0x889cc39df0545fb9c5a618,0x121001010011,[.raw 2 0x377ddf5 6 0x13102013202]⟩,⟨2,0x230f4526ad82c5ba8798fa,0x101021010011,[.raw 2 0x377ddf5 8 0x12f020404013202]⟩,⟨2,0x40bec3624942b1ba82fd8,0x101011000012,[.raw 2 0x3775ff7 10 0x12f0201320131012d06]⟩,⟨2,0x3f2698b6a9ea3858e3d9ae,0x110201000011,[.raw 2 0x35fdff5 24 0x13402012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0xc2953dd5b0e7a67482cf2,0x110101001021,[.raw 2 0x35ddf7d 25 0x1340203040d2b0129072602ac220a1a3c193c183c0d02c511]⟩,⟨2,0xe0cd8455a29ec68ad8c32,0x1001010111120,[.raw 2 0x1f7755f 24 0x19357d2e062b0126141a321832160a103c0d01af13013402]⟩,⟨2,0x6507c60cce0707194989d4,0x1110010200111,[.raw 2 0x15f7fd5 29 0x1e341432192f192d012b32233222021902160e0f0c0e080d3719013502]⟩,⟨2,0x20588b03e6b2ed80a82f00,0x1001010110120,[.raw 2 0x1f775df 25 0xd2b0129072602ac220a1a3c193c183c0d02c5110134020304]⟩,⟨2,0x4d5197abc99e844a945c00,0x1011011200011,[.raw 2 0x1d75ff5 25 0xa350f340a3205250a23061906160215020e040d1e15013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2758.length) := [(0x61f8a54a6bc9fea684d43b0,3,13),(0x1ed779ad9e04f5850f561cc,3,18),(0xe2b4d61ce6be06a858b518,3,31),(0x943a641a93c91bd5cb3b1c,3,38),(0x29ab93f0891381950ef4ae,3,39),(0x51c0da2b20076bb59bd10,3,41),(0x2ddb95a764229fbab887fc,9,43),(0x298f19ece3215fb8135a34,12,38),(0x26d574e8f7b8e35db3737e,12,43),(0xc620d2ed981471a3b3e520,13,13),(0x2dd784e38654f15e438be8,13,18),(0x73808d7d704b9a3fe81db0,13,47),(0x4db8b671822dbb15cc8d4c,14,14),(0xe4657d98120c3525944b6,14,38),(0x9881b2f61aafa7eb4191c,14,43),(0x207615286eb3b8b29478f64,15,35),(0xecb07d407fdba2abc98a6a,15,48),(0x12f55d926330fa6298ed338,15,50),(0x153710eacc90e9d5151d8ac,16,45),(0x2b4b49c81dd5e6b9d1d69a,16,47),(0x21d956874fcc524752dc42,17,47),(0x12679941109d279ff42b6c,18,43),(0x25ce01e496fa71c62bb2e70,18,45),(0x26f7027286eb9114cb72da,18,47),(0x100ab1662ee7658462ebc00,19,47),(0x64c59429ae9edbce1a2220,21,53),(0x9b2362c231142fbfeb81c0,22,23),(0x15c0e33a3f0724e7e8c790,22,25),(0x249228a2037a1040046c54,22,26),(0x14afea8dde94a3770124a38,22,31),(0x10459fb71714dd42c73128,22,33),(0x64e5d4fe41c561a5601cc0,22,36),(0xd6f52df877008623a34c6,22,43),(0x864501c6ee526ed48227ac,22,45),(0x27d6357a4ff7d7f407b89c,24,35),(0xe8f11d72535cfdf3235c56,24,52),(0x7640690ff3d1c48a2d6b28,24,53),(0x585ab83892bccaef5de28,25,28),(0x48e70fde5335e47ba2f268,25,34),(0x177d22fd94b28667f8f734a,25,45),(0xec270112d61803bc3e3dfe,25,53),(0x2923176e0df5ee57c88f64,27,52),(0x7cada9428f7e9496f40426,28,51),(0x97174e0571968cb0f06f94,29,44),(0x8c52c5d0ad122855ac5f50,29,49),(0xd8d9a24b61e54736e6e140,30,50),(0x13f01073424117924a14736,31,52),(0xd040462b375b13a7efa7e8,32,45),(0x853b390fdcf77e560c3700,32,48),(0x199219843ba77033772ec38,33,47),(0x29cffef7cab83ab86d8f9fc,33,52),(0xbb04ad25df7e8bbaf6356,35,41),(0x5f2f38d5495c77b5bed844,35,43),(0xbc1164efb35c8d889be2,38,43),(0x25373d9bfba6e3e627b99,38,45),(0x30f4e697db0ff1f0a12dd8,38,47),(0x5f5e37273297017a53f5f,38,50),(0x32071801ce48a5608ac73e,38,52),(0x4ea30bb43345345237c46c,38,53),(0x35f9e7486a8adaddf675b,39,43),(0x40de9567c0cc1f9fdf9a4f,39,45),(0x374d5432c9a05184c976a1,39,47),(0x28f507ac7fc3eb728f9729,39,50),(0x6612e2d0eb452d66b3466,42,50),(0xd23683dffb4cd4a303a75,42,53),(0x9b58d588096f24201e884,43,50),(0x2598f2af7471dea0c974ba,43,52),(0x117c7f1f30da2fbf75a104,43,53),(0x210340e7f13aad3be0c3ae0,46,48),(0x209f00cbf449f236816edbf,48,48),(0x639785b1c7eb9be2134d86,51,51),(0x50b96d1e8056192d7f384f,51,52),(0x341a315c0f3a8b2077bfdf9,53,53)]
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
theorem conclusion : AffineWireTree.Solves t2758 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2758

namespace W113Vega13.C04.N2761
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2761
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2761.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x17fa24fee1fd1b160e1de8,0x1000120111100,[.raw 2 0x1fdf55f 8 0x134022404012c02]⟩,⟨2,0x1c3c872477793c9a7c55f8,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x8edbbf596d7fea20a0548,0x1010120101100,[.raw 2 0x1ddf75f 8 0x13202012f020404]⟩,⟨2,0x54504f2f6814aa74e4110,0x1020110101100,[.raw 2 0x1fd775f 6 0x13202013102]⟩,⟨2,0x214174ac95fd1fa0698e4,0x1000110121100,[.raw 2 0x1fd775f 8 0x134022404013102]⟩,⟨2,0x10b4a6943365f67035136c,0x1001010121100,[.raw 2 0x1f7775f 8 0x134020131022404]⟩,⟨2,0x28986f09fcba4ac7bedb8,0x211011000111,[.raw 2 0x3d75fd5 23 0x1934192d502c012b0c200c1b021a0c0e55110135020c04]⟩,⟨2,0x67d5c13cbb2a0d764b4a2,0x1201011000111,[.raw 2 0x1f75fd5 23 0xf35052f012b08170212020f100e190f01350132013106]⟩,⟨2,0x40ef35db04747313f6cf8,0x1211011000111,[.raw 2 0x1d75fd5 27 0x12a0329012703261e210a1f1e1a0a160a1201880e02d415013502]⟩,⟨2,0x3e9d5b7664129d76c61d2,0x1001011200111,[.raw 2 0x1f75fd5 34 0x19344b2f4b2d022b012a01270a1e14190a1728150a110a0e01af1901350132013106]⟩,⟨2,0xeb4e4ca1f2a76b634faf6,0x101001010211,[.raw 2 0x377ddf5 15 0x1931192f192d012b0126190b013202]⟩,⟨2,0xd63f51821f448699de86,0x1211001010011,[.raw 2 0x1d7ddf5 12 0x131020c0401320130012f06]⟩,⟨2,0x142f616305a9db1d33474e,0x1110010200110,[.raw 2 0x15f7fd7 28 0x3f43503f432152b0b2904a6230a100a0f01d20e640d04a613012802]⟩,⟨2,0x1405ac58563979e9be918,0x200110101100,[.raw 2 0x3fd775f 12 0x1320130012f060131020c04]⟩,⟨2,0x14f398b27ae6722955eed4,0x100200111000,[.raw 2 0x37ff57f 32 0x1350207b632262b012a0229282102fc1d14180390170a151414039a0e088117]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2761.length) := [(0x23a966c9071a57393f0288,3,31),(0x5ccfc236fcb3b0c652b64,3,33),(0x49dc93b004d426cd84bc,3,38),(0x5541e45a340d78390bad6,3,42),(0x1ba9a84d1cccfd2c875d2,6,38),(0x19b4d805bdfabc1ab9ae2,6,39),(0x1c0856dddc2cf09ee8620,12,38),(0x123ef4ca17f94ee3abcbf8,13,13),(0x31c804d275b1c2e771424,13,22),(0x14658625753fb4bf3f360,13,39),(0x88173cf30f3d48761aa6,13,43),(0x41baca8032398f39cd2366,13,51),(0x9870b9404dc443398807c,14,14),(0xca6d3eae9a19731cd954,14,23),(0xbcb22d03357803b4d17b8,14,31),(0x35530c4d96e0be19722,14,39),(0x8ac7380d137351d64b78,14,43),(0x1e21d5ce469ebb1c1be9b4,14,47),(0x26adde6ebf3af53c57e0b6,14,51),(0x21242618323f45754a420,15,43),(0x8a118c76417a248343cf18,15,50),(0x402b67324f7d09b862e998,15,51),(0x2347c68dd670da489f1ae0,15,53),(0x44686ca81c64f740ff1b6,16,43),(0x1fbd13c5a5e803fcc1a644,18,23),(0x473082b5902a39a98f4d8,18,43),(0x1b89ee382110995edf51ca,18,45),(0x27a56dffba8aec4ac7612,18,52),(0x142fd7576754239cd17f2,20,43),(0x285270879e1b62140e34c,21,31),(0x2adc9bbf487b7cf6e742,21,47),(0x11b4b16f2614989275a4e4,22,23),(0x1f7eb3237003c4779fbc34,22,31),(0x1aa35d406a9f5fa90f92e,22,43),(0x578afa0808331dcb651cc,23,23),(0x2339705a00998198adc20,23,25),(0x1b15888e500c061826f18,23,40),(0x128264e0ffed69d68d420,23,43),(0xb5cc89e9145bd3156c6a8,24,25),(0x2feaf0f3c7419ff79463fe,24,40),(0xbe9155274303d7b4179e,24,43),(0x11839913676db1ae0a99f4,25,26),(0x4fde5c5d3b945571d3b0c,25,33),(0x139136f2e7d22a883ddf7a,25,52),(0x3851462ce5b696a8bf4a0,26,45),(0x32bf5b4a45c7a3c6f48792,26,50),(0x32616bbb50f1d8f804a956,27,50),(0x803b133803adef311319a,28,50),(0x168167fc65e068a2b6e20a,28,53),(0xa9717802d317da1f1e5f8,29,29),(0x66b091caa0bd784f11da2,29,40),(0x49425ad9bd090c35dae5e,31,51),(0x13b40ff61ac5bfd2ea41c,32,41),(0x1c35e303aea2369854a76,32,46),(0x615e6be4d3088302c64f0,32,53),(0x3135fc9cc4519364f013c,33,33),(0x7c61f12e736485f3c644,33,39),(0x55f3cf699809b3d3fe1270,33,46),(0xc419427dd0f15d3d2c25e,33,51),(0x2fef51f57f05b7b2073dc,35,38),(0x6e8cfac299954d163bcf4,38,47),(0x8895d352989273bd28334,38,50),(0x902c2cabcd426de2a9b,39,43),(0x18aa08163ef2530ca2c85,39,45),(0x858287a852d4aa78ef7e,39,47),(0x1fcbd69e4fe5a3217dbe0,39,52),(0x45444a1b4fd58ba4ddd2b,40,41),(0x58c38c4138231f72b924f,41,50),(0x3e67a6529ae39a390a65,42,43),(0x2a559bed18cf334143fc,42,46),(0x80be2b2eb03b68c82309,42,47),(0xa8e3dca00a57887affaf,42,53),(0x14c8efcef8d9c895a3f30,43,45),(0x201055f43300f3519ad65,43,50),(0x10c86d92edf47bc680d7a9,45,46),(0x2061ed4277589a0e1be80e,45,53),(0x6b27855e3534b8694225,51,51)]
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
theorem conclusion : AffineWireTree.Solves t2761 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2761

namespace W113Vega13.C04.N2762
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2762
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2762.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x16104f041894780a9cf0060,0x1020110101100,[.raw 2 0x1fd775f 6 0x13202013102]⟩,⟨2,0x6008cfbdd8c96ca302ada2,0x1010120101100,[.raw 2 0x1ddf75f 8 0x13202012f020404]⟩,⟨2,0x28efda521f2ac930813b24,0x1010110101200,[.raw 2 0x1dd777f 15 0x132021931192f192d012b0126190b]⟩,⟨2,0x12c2fc923b6a1bfd84696de,0x1000120111100,[.raw 2 0x1fdf55f 8 0x134022404012c02]⟩,⟨2,0xbbc33bb343b16b3b3f9468,0x1000110121100,[.raw 2 0x1fd775f 8 0x134022404013102]⟩,⟨2,0x270f677b2bc58bd5ad6b508,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0xd7225c5cb993ed4a82f5f4,0x1001010121100,[.raw 2 0x1f7775f 8 0x134020131022404]⟩,⟨2,0x1161147f45e213f926ce98,0x1000110101120,[.raw 2 0x1fd775f 30 0x28337832322f282e052b3c240c1904181217081404130e10018719013102]⟩,⟨2,0x21a3dd557108ed8ca981d4,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13502013002]⟩,⟨2,0xb4c45f4d35d8d49b578aec,0x1011010200111,[.raw 2 0x1d77fd5 8 0x135022204012e02]⟩,⟨2,0xb9891b4cd587743fab7424,0x1011012000111,[.raw 2 0x1d77fd5 6 0x13502012e02]⟩,⟨2,0x18536230a8a7099656c8dfe,0x101001010211,[.raw 2 0x377ddf5 15 0x1931192f192d012b0126190b013202]⟩,⟨2,0x8a409ced8773f64df6d954,0x100100111200,[.raw 2 0x37df57f 6 0x13002013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2762.length) := [(0x26a8dd995c06326a80f46bc,3,21),(0x74b8cc2f82c3c3e4d2087d8,3,31),(0x3e8e3960ff3cdf6fa002c,3,39),(0x745dae8b386b4e611946be,3,42),(0x6bf761a2706209f59334a40,13,51),(0x3984b11371c15b4c3d2487a,14,47),(0x6f916aa954a0b346d1a5b6,14,51),(0x44c55135cbe5f11fb84207a,14,53),(0x39b831d3dfb974aa5b400,15,43),(0x60d16fde6704d82efe23694,15,50),(0x29294e17f2413964835890,16,43),(0x1c413c9b2dcd7f6a008c720,16,45),(0x2e99770f3b6caf8d38cec0a,17,46),(0x6fce278a2c8c503769a82c,18,23),(0x2fe6a26143fb31fad0f144,18,43),(0x56bd0fd89e063d78c823590,18,45),(0x333272b32740b0642a0b0c2,18,52),(0x2ad3577eeae1f964635ca8c,19,47),(0x400756baf885455a0b98efa,20,40),(0x20e9818c448f4d35beccba,20,43),(0x1b3f0dcbce2b3ccd8677b10,21,46),(0x2d0db1f318e6582310cebd4,21,47),(0xcf070ef720e0b6d9079c84,22,31),(0x3d59e898b89b3f47ead7108,22,36),(0x599df279e31bc630be646,22,43),(0x3f223a7da39bbe580445060,23,35),(0x122cc879c4ebc768cd9a4,23,43),(0x3ab5d62c91a5e68510deb6,23,46),(0x27b39aaaa0582490aef1546,23,47),(0x1292c9bee02866a87748c08,23,51),(0x4f6b965adf335142093fba0,24,35),(0x1650d2e8949d815a46f5f5c,24,40),(0x1f57ed6ea845a76b27e84e,24,43),(0xe58a53fd3aaed60dfdde30,25,32),(0x220356bab4ce790424b135e,25,45),(0x55782de24fbc4a320457b6,25,48),(0x4b89f3a05576a45dda710e0,25,52),(0x455f95d1a65344456c079bc,26,35),(0x1787492c7cdc9e7f5c33a12,26,40),(0x149329bb1162bcee15f6dc2,26,46),(0x1da2ccc813fa834fa91d7c4,26,47),(0x8f5d6e63947fc1eb82ccb98,26,50),(0x2c8a97b3254c2d4b0f61468,26,51),(0xe3f8999cd31b526e598612,27,51),(0x5cf327a4c0663667a246fb8,28,36),(0xfeac17b85f6eddd7f6a05a,28,46),(0xd2f3ef14446bf15f01f9c,29,29),(0x166b6156a40ead9c6b22fa0,29,34),(0x7b89c0b969edb7ec914a8be,29,40),(0x1bc03ad174f185f79640a3a,29,49),(0x2208ba90f31a1639d943d8,31,31),(0x4043c4cec5424b2fe2e91e8,31,35),(0x754aed07c50398ed7e87a,31,43),(0x646e2ee9e0127a4f2e903a,31,45),(0x1cb4a8f7eded7ac19637e54,31,51),(0x1277dfb5016205c48eff7c8,33,35),(0x39c4d1186fcd5920a950fd0,33,46),(0xcea9b15a114e2f539cf7e6,33,47),(0x2ec311e568b18407d17aca0,34,34),(0x30108ae881f75e8bca6b878,34,40),(0x664eced5e0840308092265,38,46),(0xa51a32a0cef181e8869be3,38,47),(0xf1f43f4e26d3d9c7440f1a,38,50),(0x530190dfcdb68e2fecaf48,38,51),(0xff12feb48b239b1c384c,39,43),(0x1f303798f6c8c8227283e0,39,45),(0x9aa1a3dc268d3d737db4c,39,47),(0x121e0a94fc4dd2465b8ea7,39,51),(0xca30443bd339cbf4457b1,39,52),(0x297720b2d079410711a6ba,40,41),(0x4f1be23cbb4e92634a7ed,41,47),(0x7326e9a438c398b9c0379,42,43),(0x13832e5974c5199505369f,42,45),(0x3bee0972829c77102b3c2e,42,46),(0x14c91ea789175c09115130,42,47),(0xcab4f63b7131ec55efd88c,42,50),(0x4b646634b42d36cbc4444b,43,45),(0x282be7c044d44d8e71c0f5,43,50),(0x6269456e33f8b416d028149,53,53)]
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
theorem conclusion : AffineWireTree.Solves t2762 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2762

namespace W113Vega13.C04.N2763
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2763
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2763.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xef2b0e6e56e30115ae,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x4f4324f443ca01d4b6,0x1010120111100,[.raw 2 0x1ddf55f 8 0x132020404012f02]⟩,⟨2,0x2e4d1b508a6e5822d7a,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x37801f7a833b2e1c0a,0x1010110201100,[.raw 2 0x1dd7f5f 23 0x132020f311430142f012b28230a1c08190813020d3c13]⟩,⟨2,0x8306d5e8b30646d76c,0x1001010111120,[.raw 2 0x1f7755f 23 0x1962e062b0126141a321832160a143c0d01af11013402]⟩,⟨2,0x7c993bd7f79a50b200,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a0229032614210a1f1e1a66180a140a12029813013402]⟩,⟨2,0x14d070a69097da35f26,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04013002]⟩,⟨2,0x66ce0fd05ffa5a7e1c,0x101001010211,[.raw 2 0x377ddf5 15 0x1931192f192d012b0126190b013202]⟩,⟨2,0x4e1fb376fdf214a6da,0x101021010011,[.raw 2 0x377ddf5 8 0x12f020404013202]⟩,⟨2,0x14574d5af004761e84c,0x121001010011,[.raw 2 0x377ddf5 6 0x13102013202]⟩,⟨2,0x5d4bf8cccbae9f372c,0x101001210011,[.raw 2 0x377ddf5 23 0xf311430142f012b28230a1c08190813020d3c13013202]⟩,⟨2,0x6fb49e4365e3d563fe,0x110201000011,[.raw 2 0x35fdff5 24 0x13402012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x51cc3fc4a68262f570,0x1001010110120,[.raw 2 0x1f775df 25 0xd2b0129072602ac220a1a3c193c183c0d02c5110134020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2763.length) := [(0x394d39b18e9c9475978,3,22),(0x3072ab0ccd1dd3eb668,3,28),(0x143c235e4702bc4b834,3,31),(0x185c301080011c1ec88,3,38),(0x8681c1354c6fcabbeb0,6,14),(0x6035dddfef627135e,6,38),(0x43baeec8bea7fa1bd2,9,43),(0x80964bc1aac95b6d666,13,51),(0x3ec4af4304a12a02f7e,14,47),(0x5f24a3fb55c62fbf658,15,35),(0x1e2f8b284cb63967556,15,50),(0x45d181f51fe28db310,17,43),(0x31a0b4752a7fd810c8,18,43),(0x6177fbb671137640110,18,45),(0xc7079448b28eb74c8c,22,23),(0x7e0bfedbde62018fec,22,31),(0x30224596f7ab80f2de,22,43),(0x2a87d59f768dbb8bed4,22,45),(0x2ad3a44667832651b4a,22,47),(0x1fb6d952e883f6e604a,22,50),(0x50545a71416ada45f2,23,38),(0x1e8c87c98255db430e,23,39),(0x16f4eef0a3dccdaf076,23,44),(0x1c0fa89ddfcdcc6cf84,23,47),(0x540db1b5edb83778fc2,23,51),(0x151d83ce77bdbd3af08,23,52),(0x1014d358e062ef81e74,24,25),(0x396981e64f3e6c55820,24,35),(0x285c0a60f6361ed4cee,24,40),(0x1f77301d6829780d8c,24,46),(0x144233277bf3feebf68,24,50),(0x6a30c34e23981e95958,24,52),(0x8c6353ecea1fe067b4,25,29),(0x540db1b5edb83778fc2,25,40),(0xe87bd26f3471fd022c,25,46),(0x6ec07dcc8087e24e48,25,49),(0x18970bffe14757d10c0,26,35),(0x3789ddd4d26e53981ae,26,40),(0x1353c82d9510b5b3c56,26,46),(0x99ffb40b56818ffcb0,26,47),(0x2bf1b4ecac989993f88,26,50),(0x13b0fc3d061bd2b5de,28,43),(0x501163ccf4d7078a358,29,40),(0xd8bd4f7637347902a8,30,40),(0x3068bf524ae678859e,31,40),(0xfa41e669805310b4e4,31,45),(0x79ade5f22a8a7a19ee,31,47),(0x39a67134fb0d7acd31c,31,50),(0x189f5564621f8e7fb62,31,51),(0x50be48325de50176570,31,52),(0x99b5bd0adedc6b7a4c,32,32),(0x3c18b52b0da9488cbc0,32,40),(0x5d265379b8b7425f1ec,32,52),(0x464e3768fe143d42368,33,35),(0x5030334112555231890,33,47),(0x19f9888e6d71f0e8568,33,51),(0x491c3eec4a36e459894,33,52),(0x39e6e3860f06a6c91c6,34,46),(0x10894f2b911aec86158,35,43),(0xcb7078255752f24206a,35,45),(0x1083e24696574f40ffa2,35,46),(0x1d31f41f5030fb66ec,40,43),(0x4f669dea7fa1c4d4c19,40,44),(0x1d3da7b2c53515a086,42,47),(0x566e6965e253afcf5,43,43),(0x98f349294ae321d7de,43,47),(0x152594df942340d68a7,43,50),(0x8e29aad3557528831c,43,51),(0x70a57adef42757ede3,43,52),(0xee829e4c0ad3775d55,45,45),(0x3dce51686de7095333a,45,46),(0xd658cfcb7413d8b443,45,48),(0x85aeaeb11d90f592c33,45,50),(0x9eaf9a6f339b58a6de,45,51),(0xb71f2f6d906e99d5aa,45,52),(0xa911de313336487b981,46,48),(0x38d1212aa0738767cc3,46,51),(0x14d2ccce6a2010cacfc,48,50),(0x11ce1aac35539fcfbbf,49,49)]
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
theorem conclusion : AffineWireTree.Solves t2763 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2763

namespace W113Vega13.C04
open QuadraticCertificate FlatCases
theorem solve2763 : AffineWireTree.Solves t2763 goal := N2763.conclusion
theorem solve2762 : AffineWireTree.Solves t2762 goal := N2762.conclusion
theorem solve2761 : AffineWireTree.Solves t2761 goal := N2761.conclusion
theorem solve2760 : AffineWireTree.Solves t2760 goal := AffineWireTree.combine t2760 l2760 goal solve2761 solve2762
theorem solve2759 : AffineWireTree.Solves t2759 goal := AffineWireTree.combine t2759 l2759 goal solve2760 solve2763
theorem solve2758 : AffineWireTree.Solves t2758 goal := N2758.conclusion
theorem solve2757 : AffineWireTree.Solves t2757 goal := N2757.conclusion
theorem solve2756 : AffineWireTree.Solves t2756 goal := AffineWireTree.combine t2756 l2756 goal solve2757 solve2758
theorem solve2755 : AffineWireTree.Solves t2755 goal := N2755.conclusion
theorem solve2754 : AffineWireTree.Solves t2754 goal := N2754.conclusion
theorem solve2753 : AffineWireTree.Solves t2753 goal := AffineWireTree.combine t2753 l2753 goal solve2754 solve2755
theorem solve2752 : AffineWireTree.Solves t2752 goal := AffineWireTree.combine t2752 l2752 goal solve2753 solve2756
theorem solve2751 : AffineWireTree.Solves t2751 goal := AffineWireTree.combine t2751 l2751 goal solve2752 solve2759
theorem solve2750 : AffineWireTree.Solves t2750 goal := N2750.conclusion
theorem solve2749 : AffineWireTree.Solves t2749 goal := N2749.conclusion
theorem solve2748 : AffineWireTree.Solves t2748 goal := AffineWireTree.combine t2748 l2748 goal solve2749 solve2750
theorem solve2747 : AffineWireTree.Solves t2747 goal := N2747.conclusion
theorem solve2746 : AffineWireTree.Solves t2746 goal := AffineWireTree.combine t2746 l2746 goal solve2747 solve2748
theorem solve2745 : AffineWireTree.Solves t2745 goal := N2745.conclusion
theorem solve2744 : AffineWireTree.Solves t2744 goal := AffineWireTree.combine t2744 l2744 goal solve2745 solve2746
theorem solve2743 : AffineWireTree.Solves t2743 goal := N2743.conclusion
theorem solve2742 : AffineWireTree.Solves t2742 goal := N2742.conclusion
theorem solve2741 : AffineWireTree.Solves t2741 goal := AffineWireTree.combine t2741 l2741 goal solve2742 solve2743
theorem solve2740 : AffineWireTree.Solves t2740 goal := N2740.conclusion
theorem solve2739 : AffineWireTree.Solves t2739 goal := AffineWireTree.combine t2739 l2739 goal solve2740 solve2741
theorem solve2738 : AffineWireTree.Solves t2738 goal := N2738.conclusion
theorem solve2737 : AffineWireTree.Solves t2737 goal := AffineWireTree.combine t2737 l2737 goal solve2738 solve2739
theorem solve2736 : AffineWireTree.Solves t2736 goal := AffineWireTree.combine t2736 l2736 goal solve2737 solve2744
theorem solve2735 : AffineWireTree.Solves t2735 goal := N2735.conclusion
theorem solve2734 : AffineWireTree.Solves t2734 goal := N2734.conclusion
theorem solve2733 : AffineWireTree.Solves t2733 goal := AffineWireTree.combine t2733 l2733 goal solve2734 solve2735
theorem solve2732 : AffineWireTree.Solves t2732 goal := N2732.conclusion
theorem solve2731 : AffineWireTree.Solves t2731 goal := AffineWireTree.combine t2731 l2731 goal solve2732 solve2733
theorem solve2730 : AffineWireTree.Solves t2730 goal := AffineWireTree.combine t2730 l2730 goal solve2731 solve2736
theorem solve2729 : AffineWireTree.Solves t2729 goal := N2729.conclusion
theorem solve2728 : AffineWireTree.Solves t2728 goal := N2728.conclusion
theorem solve2727 : AffineWireTree.Solves t2727 goal := N2727.conclusion
theorem solve2726 : AffineWireTree.Solves t2726 goal := AffineWireTree.combine t2726 l2726 goal solve2727 solve2728
theorem solve2725 : AffineWireTree.Solves t2725 goal := N2725.conclusion
theorem solve2724 : AffineWireTree.Solves t2724 goal := AffineWireTree.combine t2724 l2724 goal solve2725 solve2726
theorem solve2723 : AffineWireTree.Solves t2723 goal := N2723.conclusion
theorem solve2722 : AffineWireTree.Solves t2722 goal := N2722.conclusion
theorem solve2721 : AffineWireTree.Solves t2721 goal := N2721.conclusion
theorem solve2720 : AffineWireTree.Solves t2720 goal := AffineWireTree.combine t2720 l2720 goal solve2721 solve2722
theorem solve2719 : AffineWireTree.Solves t2719 goal := N2719.conclusion
theorem solve2718 : AffineWireTree.Solves t2718 goal := AffineWireTree.combine t2718 l2718 goal solve2719 solve2720
theorem solve2717 : AffineWireTree.Solves t2717 goal := AffineWireTree.combine t2717 l2717 goal solve2718 solve2723
theorem solve2716 : AffineWireTree.Solves t2716 goal := N2716.conclusion
theorem solve2715 : AffineWireTree.Solves t2715 goal := AffineWireTree.combine t2715 l2715 goal solve2716 solve2717
theorem solve2714 : AffineWireTree.Solves t2714 goal := N2714.conclusion
theorem solve2713 : AffineWireTree.Solves t2713 goal := N2713.conclusion
theorem solve2712 : AffineWireTree.Solves t2712 goal := N2712.conclusion
theorem solve2711 : AffineWireTree.Solves t2711 goal := N2711.conclusion
theorem solve2710 : AffineWireTree.Solves t2710 goal := AffineWireTree.combine t2710 l2710 goal solve2711 solve2712
theorem solve2709 : AffineWireTree.Solves t2709 goal := AffineWireTree.combine t2709 l2709 goal solve2710 solve2713
theorem solve2708 : AffineWireTree.Solves t2708 goal := N2708.conclusion
theorem solve2707 : AffineWireTree.Solves t2707 goal := AffineWireTree.combine t2707 l2707 goal solve2708 solve2709
theorem solve2706 : AffineWireTree.Solves t2706 goal := AffineWireTree.combine t2706 l2706 goal solve2707 solve2714
theorem solve2705 : AffineWireTree.Solves t2705 goal := N2705.conclusion
theorem solve2704 : AffineWireTree.Solves t2704 goal := AffineWireTree.combine t2704 l2704 goal solve2705 solve2706
theorem solve2703 : AffineWireTree.Solves t2703 goal := N2703.conclusion
theorem solve2702 : AffineWireTree.Solves t2702 goal := N2702.conclusion
theorem solve2701 : AffineWireTree.Solves t2701 goal := N2701.conclusion
theorem solve2700 : AffineWireTree.Solves t2700 goal := AffineWireTree.combine t2700 l2700 goal solve2701 solve2702
theorem solve2699 : AffineWireTree.Solves t2699 goal := AffineWireTree.combine t2699 l2699 goal solve2700 solve2703
theorem solve2698 : AffineWireTree.Solves t2698 goal := AffineWireTree.combine t2698 l2698 goal solve2699 solve2704
theorem solve2697 : AffineWireTree.Solves t2697 goal := AffineWireTree.combine t2697 l2697 goal solve2698 solve2715
theorem solve2696 : AffineWireTree.Solves t2696 goal := AffineWireTree.combine t2696 l2696 goal solve2697 solve2724
theorem solve2695 : AffineWireTree.Solves t2695 goal := N2695.conclusion
theorem solve2694 : AffineWireTree.Solves t2694 goal := N2694.conclusion
theorem solve2693 : AffineWireTree.Solves t2693 goal := AffineWireTree.combine t2693 l2693 goal solve2694 solve2695
theorem solve2692 : AffineWireTree.Solves t2692 goal := AffineWireTree.combine t2692 l2692 goal solve2693 solve2696
theorem solve2691 : AffineWireTree.Solves t2691 goal := AffineWireTree.combine t2691 l2691 goal solve2692 solve2729
theorem solve2690 : AffineWireTree.Solves t2690 goal := N2690.conclusion
theorem solve2689 : AffineWireTree.Solves t2689 goal := N2689.conclusion
theorem solve2688 : AffineWireTree.Solves t2688 goal := N2688.conclusion
theorem solve2687 : AffineWireTree.Solves t2687 goal := N2687.conclusion
theorem solve2686 : AffineWireTree.Solves t2686 goal := N2686.conclusion
theorem solve2685 : AffineWireTree.Solves t2685 goal := N2685.conclusion
theorem solve2684 : AffineWireTree.Solves t2684 goal := N2684.conclusion
theorem solve2683 : AffineWireTree.Solves t2683 goal := AffineWireTree.combine t2683 l2683 goal solve2684 solve2685
theorem solve2682 : AffineWireTree.Solves t2682 goal := N2682.conclusion
theorem solve2681 : AffineWireTree.Solves t2681 goal := AffineWireTree.combine t2681 l2681 goal solve2682 solve2683
theorem solve2680 : AffineWireTree.Solves t2680 goal := N2680.conclusion
theorem solve2679 : AffineWireTree.Solves t2679 goal := AffineWireTree.combine t2679 l2679 goal solve2680 solve2681
theorem solve2678 : AffineWireTree.Solves t2678 goal := AffineWireTree.combine t2678 l2678 goal solve2679 solve2686
theorem solve2677 : AffineWireTree.Solves t2677 goal := AffineWireTree.combine t2677 l2677 goal solve2678 solve2687
theorem solve2676 : AffineWireTree.Solves t2676 goal := AffineWireTree.combine t2676 l2676 goal solve2677 solve2688
theorem solve2675 : AffineWireTree.Solves t2675 goal := N2675.conclusion
theorem solve2674 : AffineWireTree.Solves t2674 goal := AffineWireTree.combine t2674 l2674 goal solve2675 solve2676
theorem solve2673 : AffineWireTree.Solves t2673 goal := AffineWireTree.combine t2673 l2673 goal solve2674 solve2689
theorem solve2672 : AffineWireTree.Solves t2672 goal := AffineWireTree.combine t2672 l2672 goal solve2673 solve2690
theorem solve2671 : AffineWireTree.Solves t2671 goal := N2671.conclusion
theorem solve2670 : AffineWireTree.Solves t2670 goal := N2670.conclusion
theorem solve2669 : AffineWireTree.Solves t2669 goal := N2669.conclusion
theorem solve2668 : AffineWireTree.Solves t2668 goal := N2668.conclusion
theorem solve2667 : AffineWireTree.Solves t2667 goal := AffineWireTree.combine t2667 l2667 goal solve2668 solve2669
theorem solve2666 : AffineWireTree.Solves t2666 goal := N2666.conclusion
theorem solve2665 : AffineWireTree.Solves t2665 goal := AffineWireTree.combine t2665 l2665 goal solve2666 solve2667
theorem solve2664 : AffineWireTree.Solves t2664 goal := AffineWireTree.combine t2664 l2664 goal solve2665 solve2670
theorem solve2663 : AffineWireTree.Solves t2663 goal := N2663.conclusion
theorem solve2662 : AffineWireTree.Solves t2662 goal := AffineWireTree.combine t2662 l2662 goal solve2663 solve2664
theorem solve2661 : AffineWireTree.Solves t2661 goal := AffineWireTree.combine t2661 l2661 goal solve2662 solve2671
theorem solve2660 : AffineWireTree.Solves t2660 goal := AffineWireTree.combine t2660 l2660 goal solve2661 solve2672
theorem solve2659 : AffineWireTree.Solves t2659 goal := N2659.conclusion
theorem solve2658 : AffineWireTree.Solves t2658 goal := N2658.conclusion
theorem solve2657 : AffineWireTree.Solves t2657 goal := N2657.conclusion
theorem solve2656 : AffineWireTree.Solves t2656 goal := AffineWireTree.combine t2656 l2656 goal solve2657 solve2658
theorem solve2655 : AffineWireTree.Solves t2655 goal := AffineWireTree.combine t2655 l2655 goal solve2656 solve2659
theorem solve2654 : AffineWireTree.Solves t2654 goal := AffineWireTree.combine t2654 l2654 goal solve2655 solve2660
theorem solve2653 : AffineWireTree.Solves t2653 goal := AffineWireTree.combine t2653 l2653 goal solve2654 solve2691
theorem solve2652 : AffineWireTree.Solves t2652 goal := N2652.conclusion
theorem solve2651 : AffineWireTree.Solves t2651 goal := N2651.conclusion
theorem solve2650 : AffineWireTree.Solves t2650 goal := N2650.conclusion
theorem solve2649 : AffineWireTree.Solves t2649 goal := AffineWireTree.combine t2649 l2649 goal solve2650 solve2651
theorem solve2648 : AffineWireTree.Solves t2648 goal := AffineWireTree.combine t2648 l2648 goal solve2649 solve2652
theorem solve2647 : AffineWireTree.Solves t2647 goal := AffineWireTree.combine t2647 l2647 goal solve2648 solve2653
theorem solve2646 : AffineWireTree.Solves t2646 goal := AffineWireTree.combine t2646 l2646 goal solve2647 solve2730
theorem solve2645 : AffineWireTree.Solves t2645 goal := AffineWireTree.combine t2645 l2645 goal solve2646 solve2751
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1.H1 := by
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
    have v2643 : Valid t2643 x := by
      refine push_valid 38 t2281 ⟨negLinear l2281, true⟩ x v2281 ?_
      change 0 < evalLinear (negLinear l2281) x
      rw [evalLinear_neg, e2281]
      exact neg_pos.mpr (hneg 5436 (by decide))
    have e2643 : evalLinear l2643 x = signedMass w 2364 := eval_mask w 2364 l2643 (by decide +kernel)
    have v2644 : Valid t2644 x := by
      refine push_valid 38 t2643 ⟨l2643, false⟩ x v2643 ?_
      change 0 ≤ evalLinear l2643 x
      rw [e2643]
      exact hpos 2364 (by decide)
    have e2644 : evalLinear l2644 x = signedMass w 3667 := eval_mask w 3667 l2644 (by decide +kernel)
    have v2645 : Valid t2645 x := by
      refine push_valid 38 t2644 ⟨l2644, false⟩ x v2644 ?_
      change 0 ≤ evalLinear l2644 x
      rw [e2644]
      exact hpos 3667 (by decide)
    exact solve2645 x (fun j => hw.nonneg _) (weights_mass w hw) v2645
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1.H1 := W113Vega13.PhysicalCase.solution
