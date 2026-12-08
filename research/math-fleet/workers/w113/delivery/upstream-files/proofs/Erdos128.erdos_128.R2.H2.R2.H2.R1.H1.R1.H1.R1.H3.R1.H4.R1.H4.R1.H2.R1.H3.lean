import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1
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
def t3354 := AffineClosure.negative t1212 l1212
def l3354 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t3355 := AffineClosure.positive t3354 l3354
def l3355 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,1]
def t4607 := AffineClosure.negative t3355 l3355
def l4607 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t5515 := AffineClosure.negative t4607 l4607
def l5515 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,1,-1,-1,-1]
def t5516 := AffineClosure.positive t5515 l5515
def l5516 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t5517 := AffineClosure.positive t5516 l5516
def l5517 : Linear 13 := ![1,-1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t5518 := AffineClosure.positive t5517 l5517
def l5518 : Linear 13 := ![-1,1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t5519 := AffineClosure.positive t5518 l5518
def l5519 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,1,-1,1,1]
def t5520 := AffineClosure.positive t5519 l5519
def l5520 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t5521 := AffineClosure.positive t5520 l5520
def l5521 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t5522 := AffineClosure.positive t5521 l5521
def t5523 := AffineClosure.negative t5521 l5521
def l5523 : Linear 13 := ![1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,-1]
def t5524 := AffineClosure.positive t5523 l5523
def l5524 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t5525 := AffineClosure.positive t5524 l5524
def l5525 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,-1]
def t5526 := AffineClosure.positive t5525 l5525
def t5527 := AffineClosure.negative t5525 l5525
def t5528 := AffineClosure.negative t5524 l5524
def t5529 := AffineClosure.negative t5523 l5523
def t5530 := AffineClosure.negative t5520 l5520
def t5531 := AffineClosure.negative t5519 l5519
def l5531 : Linear 13 := ![1,1,-1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t5532 := AffineClosure.positive t5531 l5531
def l5532 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t5533 := AffineClosure.positive t5532 l5532
def l5533 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,1]
def t5534 := AffineClosure.positive t5533 l5533
def t5535 := AffineClosure.negative t5533 l5533
def t5536 := AffineClosure.negative t5532 l5532
def l5536 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t5537 := AffineClosure.positive t5536 l5536
def l5537 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t5538 := AffineClosure.positive t5537 l5537
def t5539 := AffineClosure.negative t5537 l5537
def t5540 := AffineClosure.negative t5536 l5536
def t5541 := AffineClosure.negative t5531 l5531
def l5541 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,1]
def t5542 := AffineClosure.positive t5541 l5541
def l5542 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t5543 := AffineClosure.positive t5542 l5542
def t5544 := AffineClosure.negative t5542 l5542
def t5545 := AffineClosure.negative t5541 l5541
def t5546 := AffineClosure.negative t5518 l5518
def l5546 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t5547 := AffineClosure.positive t5546 l5546
def l5547 : Linear 13 := ![-1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,-1]
def t5548 := AffineClosure.positive t5547 l5547
def t5549 := AffineClosure.negative t5547 l5547
def l5549 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t5550 := AffineClosure.positive t5549 l5549
def l5550 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t5551 := AffineClosure.positive t5550 l5550
def t5552 := AffineClosure.negative t5550 l5550
def t5553 := AffineClosure.negative t5549 l5549
def t5554 := AffineClosure.negative t5546 l5546
def t5555 := AffineClosure.negative t5517 l5517
def l5555 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,-1]
def t5556 := AffineClosure.positive t5555 l5555
def l5556 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,-1,-1]
def t5557 := AffineClosure.positive t5556 l5556
def l5557 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t5558 := AffineClosure.positive t5557 l5557
def t5559 := AffineClosure.negative t5557 l5557
def l5559 : Linear 13 := ![-1,-1,1,-1,-1,1,1,-1,1,-1,1,-1,1]
def t5560 := AffineClosure.positive t5559 l5559
def l5560 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t5561 := AffineClosure.positive t5560 l5560
def l5561 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t5562 := AffineClosure.positive t5561 l5561
def t5563 := AffineClosure.negative t5561 l5561
def t5564 := AffineClosure.negative t5560 l5560
def t5565 := AffineClosure.negative t5559 l5559
def t5566 := AffineClosure.negative t5556 l5556
def t5567 := AffineClosure.negative t5555 l5555
def l5567 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t5568 := AffineClosure.positive t5567 l5567
def t5569 := AffineClosure.negative t5567 l5567
def t5570 := AffineClosure.negative t5516 l5516
def l5570 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t5571 := AffineClosure.positive t5570 l5570
def l5571 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t5572 := AffineClosure.positive t5571 l5571
def t5573 := AffineClosure.negative t5571 l5571
def t5574 := AffineClosure.negative t5570 l5570
def l5574 : Linear 13 := ![1,-1,1,-1,-1,-1,-1,-1,1,-1,1,1,1]
def t5575 := AffineClosure.positive t5574 l5574
def l5575 : Linear 13 := ![1,-1,-1,1,1,-1,1,1,-1,-1,1,1,-1]
def t5576 := AffineClosure.positive t5575 l5575
def l5576 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t5577 := AffineClosure.positive t5576 l5576
def t5578 := AffineClosure.negative t5576 l5576
def t5579 := AffineClosure.negative t5575 l5575
def l5579 : Linear 13 := ![1,-1,-1,1,1,-1,1,1,-1,1,-1,1,1]
def t5580 := AffineClosure.positive t5579 l5579
def t5581 := AffineClosure.negative t5579 l5579
def t5582 := AffineClosure.negative t5574 l5574
end W113Vega13.C08

namespace W113Vega13.C08.N5522
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5522
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5522.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x34501,0x11021000011,[.raw 2 0x3d7dff5 25 0x1320241370535052c032b021f02191c181c111e10040f5015]⟩,⟨2,31968,0x1102110000,[.raw 2 0x3f5f5ff 12 0x131020137020c0203020208]⟩,⟨2,96451,0x1102111000,[.raw 2 0x3f5f57f 12 0x1310203040137020c020206]⟩,⟨2,59277,0x1112010000111,[.raw 2 0x15f7fd5 12 0x12f020c020b060131020304]⟩,⟨2,35856,0x1112010001111,[.raw 2 0x15f7f55 12 0x12f020c020b020308013102]⟩,⟨2,23295,0x110012001111,[.raw 2 0x35f7f55 12 0x13702030202060131020c04]⟩,⟨2,35779,0x1110012000111,[.raw 2 0x15f7fd5 12 0x137020c0202060131020304]⟩,⟨2,24671,0x1110010201111,[.raw 2 0x15f7f55 23 0x1937012b0220021a0a16021208110c10020e1e13013102]⟩,⟨2,0x1ec90,0x101201010001,[.raw 2 0x377ddfd 32 0x12d02048d3403db331930152b012819270a1f0a1501dc14039a100a0f08cc17]⟩,⟨2,0x23839,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x22ca6,0x11012000001,[.raw 2 0x3d77ffd 23 0x13302143705351e34052e052c012b10110c101e013213]⟩,⟨2,52730,0x1100120111100,[.raw 2 0x17df55f 25 0x41370535052c032b021f02191c181c111e10040f5015013202]⟩,⟨2,11638,0x110012000011,[.raw 2 0x35f7ff5 30 0x1370203f43403db331932152b01260a210a170a1501d21403a411089a15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5522.length) := [(8738,0,0),(18982,0,1),(18524,0,2),(18566,0,3),(17928,0,4),(19104,0,5),(18763,0,6),(18233,0,7),(18802,0,8),(18198,0,9),(18344,0,10),(18687,0,11),(18365,0,12),(8748,1,1),(18717,1,2),(18309,1,3),(18119,1,4),(17867,1,5),(18077,1,6),(18900,1,7),(17521,1,8),(19355,1,9),(18748,1,10),(17615,1,11),(0xa3174,1,12),(8837,2,2),(18338,2,3),(18933,2,4),(19226,2,5),(19259,2,6),(17897,2,7),(18103,2,8),(17672,2,9),(17835,2,10),(18004,2,11),(18571,2,12),(9190,3,3),(18598,3,4),(18322,3,5),(18350,3,6),(18365,3,7),(18329,3,8),(18303,3,9),(18317,3,10),(18343,3,11),(0xaa8f6,3,12),(0x53117,3,13),(0xfd2cb,3,17),(8032,3,38),(29090,3,40),(49183,3,43),(0x1f9b32,3,44),(57620,3,51),(0x97a89,3,52),(0x12ff83,3,54),(0x2d6378,3,55),(8638,4,4),(18179,4,5),(18209,4,6),(19136,4,7),(18146,4,8),(19237,4,9),(19085,4,10),(18214,4,11),(18642,4,12),(8687,5,5),(18016,5,6),(18462,5,7),(17905,5,8),(19048,5,9),(18981,5,10),(18309,5,11),(18535,5,12),(9147,6,6),(18205,6,7),(17893,6,8),(18971,6,9),(18795,6,10),(18033,6,11),(18032,6,12),(9048,7,7),(19290,7,8),(17507,7,9),(17918,7,10),(19149,7,11),(18290,7,12),(8923,8,8),(19183,8,9),(18595,8,10),(17848,8,11),(18426,8,12),(8560,9,9),(17665,9,10),(19116,9,11),(18583,9,12),(8953,10,10),(18349,10,11),(18246,10,12),(35418,10,43),(8868,11,11),(18149,11,12),(85094,11,43),(8777,12,12),(46966,12,43),(0x3dfa9,12,45),(0x22b2e5,12,49),(0x4b3ebd,12,53),(0xa88d0,12,55),(12719,13,43),(1037,14,43),(28003,15,43),(0x61baa,16,16),(17819,16,24),(0x50a2a,16,32),(46017,16,43),(0x258e0,16,52),(0x8116e,16,55),(0x814bf,17,34),(0xc8027,17,47),(22869,18,43),(43956,18,46),(0x39d71,18,49),(0x390a9,20,55),(22388,22,43),(0x1fc23,22,46),(0x9a0e3,24,34),(0x3c68b,24,36),(0xc146d,24,47),(0x7c60a,29,35),(19803,29,43),(0x309f2,29,52),(0x5bffa,29,55),(9536,32,32),(59616,32,33),(0x2a3c1,32,47),(71318,32,52),(0xa7b6b,32,55),(0xbe5ca,34,54),(0x17930c,34,55),(0x18a714,35,45),(0x1fb204,35,46),(0x850c7,35,47),(0x1e84f3,36,46),(0x4aeeb,36,49),(0x1a7098,36,54),(0xb244c,36,55),(351,43,43),(19345,43,51),(0x13c857,45,45),(0x6399b,45,46),(0xfa9de,45,55),(0xcba64,46,52),(0x143e1c,46,53),(90171,47,47),(0x15a6b4,47,54),(0x415a7d,47,55),(0x5d711,49,49),(39337,49,51),(0x89b6a,49,52),(0x69528,51,52),(72462,51,54),(0x143e38,51,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(817,![23,2,2,0,-22,12,-5,-9,-9,22,-40,29,0]),(167,![10,11,37,0,-5,15,39,-40,-31,-2,10,-23,0]),(1828,![7,12,40,0,5,-34,-17,-20,21,-7,16,34,-1]),(362,![15,-31,20,0,-21,-26,-18,24,-26,40,21,-20,-3]),(2614,![13,1,-11,0,-4,-14,14,4,-7,-6,5,7,40])]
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
theorem conclusion : AffineWireTree.Solves t5522 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5522

namespace W113Vega13.C08.N5526
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5526
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5526.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x4c964,0x12011000011,[.raw 2 0x3df5ff5 8 0x132020137020b04]⟩,⟨2,0x1a246,0x2101110000,[.raw 2 0x3fdd5ff 12 0x13102012f020c020b020308]⟩,⟨2,0x1c956,0x2101111000,[.raw 2 0x3fdd57f 12 0x131020304012f020c020b06]⟩,⟨2,573,0x1101210000,[.raw 2 0x3f5ddff 27 0x13102032b642302200c1f021a0c160c122a10140e020d28036917]⟩,⟨2,19679,0x1112010000111,[.raw 2 0x15f7fd5 12 0x12f020c020b060131020304]⟩,⟨2,8081,0x1112010001111,[.raw 2 0x15f7f55 12 0x12f020c020b020308013102]⟩,⟨2,40557,0x1100120111100,[.raw 2 0x17df55f 12 0x1390224020b020308013202]⟩,⟨2,11309,0x1012010001111,[.raw 2 0x1df7f55 12 0x12f020c0203060131020b04]⟩,⟨2,6194,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,89111,0x1021010011,[.raw 2 0x3f7ddf5 27 0x13a0203a933102b012a0a1f0a160a1201aa1102d4101e0f03f413]⟩,⟨2,0x21269,0x101201010001,[.raw 2 0x377ddfd 32 0x12d02048d3403db331930152b012819270a1f0a1501dc14039a100a0f08cc17]⟩,⟨2,38167,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,7071,0x1001010120100,[.raw 2 0x1f777df 10 0x13902012e0224020306]⟩,⟨2,23342,0x1001010121100,[.raw 2 0x1f7775f 10 0x139020304012e022404]⟩,⟨2,18003,0x1010010201111,[.raw 2 0x1df7f55 16 0x12f02240223020c02030a0131020b04]⟩,⟨2,20198,0x1010210101110,[.raw 2 0x1df7757 32 0x48d3403db331930152b012819270a1f0a1501dc14039a100a0f08cc17012d02]⟩,⟨2,37503,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,6571,0x1100120110100,[.raw 2 0x17df5df 12 0x1390224020b060132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5526.length) := [(2324,0,0),(5695,0,1),(4789,0,2),(5085,0,3),(5443,0,4),(6354,0,5),(4641,0,6),(5216,0,7),(4516,0,8),(5276,0,9),(4826,0,10),(4936,0,11),(5059,0,12),(2424,1,1),(6434,1,2),(5120,1,3),(5290,1,4),(3981,1,5),(5662,1,6),(4383,1,7),(5521,1,8),(5873,1,9),(4079,1,10),(0x29c78f,1,11),(0x10672e,1,12),(0xa7e00,1,13),(0x144b12,1,32),(0x6fbb9,1,51),(1491,2,2),(5162,2,3),(5758,2,4),(6337,2,5),(6174,2,6),(4341,2,7),(4830,2,8),(4998,2,9),(5865,2,10),(5457,2,11),(3676,2,12),(2603,3,3),(5135,3,4),(5145,3,5),(5143,3,6),(5214,3,7),(5162,3,8),(5127,3,9),(5224,3,10),(5184,3,11),(5165,3,12),(59391,3,17),(0x1f953,3,19),(0x2f3ec,3,25),(41678,3,32),(26259,3,35),(10071,3,43),(0x2d154d,3,44),(40401,3,52),(0x97441,3,57),(2415,4,4),(3893,4,5),(6084,4,6),(4557,4,7),(5683,4,8),(5463,4,9),(5105,4,10),(5259,4,11),(5392,4,12),(1252,5,5),(5195,5,6),(5842,5,7),(5559,5,8),(4209,5,9),(6888,5,10),(4836,5,11),(5629,5,12),(2680,6,6),(4713,6,7),(5403,6,8),(6679,6,9),(2739,6,10),(4709,6,11),(6440,6,12),(14961,6,43),(2774,7,7),(4859,7,8),(4347,7,9),(6312,7,10),(5796,7,11),(4551,7,12),(3099,8,8),(5096,8,9),(4442,8,10),(4514,8,11),(4614,8,12),(2861,9,9),(5300,9,10),(4118,9,11),(6186,9,12),(1926,10,10),(6636,10,11),(4985,10,12),(1758,11,11),(5107,11,12),(76016,11,29),(84934,11,43),(0x410d5,11,47),(2662,12,12),(0x2c800a,12,35),(0xe203d,12,45),(0x83aa3,12,53),(0x13bf91,12,56),(0xf50d2,12,58),(26349,13,43),(0x3a028,16,16),(29880,16,32),(0xec7e0,16,35),(0x52db2,16,36),(726,16,52),(58643,16,57),(0xa60c1,16,58),(3499,17,43),(26831,17,45),(15219,18,43),(12761,26,43),(5530,28,43),(0x90058,29,35),(0xab795,29,36),(0x2b819,29,58),(15542,30,43),(96179,32,47),(8441,33,43),(0x11e9bb,34,58),(22410,35,43),(0x10d098,35,45),(0x27d665,35,47),(36864,35,51),(0xe4ac1,35,55),(0xec033,36,46),(0xc9ec2,36,47),(0x1ebb01,36,55),(797,40,43),(10423,43,44),(0x124762,45,49),(0x5fecb,45,52),(0x29e13,46,50),(0x192e04,46,51),(0x125ce1,46,53),(0x2a236,47,51),(0x152475,47,58),(0x307b6,53,55),(0x168cbe,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(12802,![2,3,-1,0,0,-1,4,-4,-1,1,0,4,2]),(914,![1,7,12,0,-3,-9,-12,-3,20,-30,16,32,-40]),(475,![27,-19,31,0,-25,-40,-8,20,-18,3,18,4,18]),(45735,![0,2,-1,0,0,-2,3,-1,0,-2,4,-2,0]),(1702,![3,17,-13,0,-3,-15,25,-11,-1,-18,40,-25,2]),(970,![15,-22,3,0,-24,4,-40,39,-33,-21,37,4,-3]),(1757,![5,22,-18,0,-11,-22,6,21,-7,-14,40,-28,-21]),(90056,![1,3,2,0,0,-2,2,-1,-4,2,1,2,2]),(298,![14,33,16,0,3,-20,20,-13,-40,23,5,17,21]),(916,![16,-20,-1,0,-14,-29,22,-17,23,-8,14,40,-18]),(358,![5,-10,40,0,-5,-30,-16,11,11,-12,1,-15,22])]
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
theorem conclusion : AffineWireTree.Solves t5526 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5526

namespace W113Vega13.C08.N5527
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5527
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5527.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,77777,0x11012000001,[.raw 2 0x3d77ffd 8 0x133020134020b04]⟩,⟨2,74946,0x21011000011,[.raw 2 0x3f75ff5 21 0x13202143a0f37012b0820021402110810080d2811]⟩,⟨2,0x1ca90,0x12011000011,[.raw 2 0x3df5ff5 8 0x132020137020b04]⟩,⟨2,27932,0x12011001011,[.raw 2 0x3df5f75 14 0x132020304013a0139012d020108]⟩,⟨2,92631,0x1102100111100,[.raw 2 0x17df55f 8 0x137020b04013202]⟩,⟨2,26717,0x1201110000,[.raw 2 0x3f7d5ff 23 0x131020f2f142d012b081f02141010020e460c28032813]⟩,⟨2,89435,0x2101110000,[.raw 2 0x3fdd5ff 12 0x13102012f020c020b020308]⟩,⟨2,46296,0x2101111000,[.raw 2 0x3fdd57f 12 0x131020304012f020c020b06]⟩,⟨2,6237,0x1112010000111,[.raw 2 0x15f7fd5 12 0x12f020c020b060131020304]⟩,⟨2,7642,0x1112010001111,[.raw 2 0x15f7f55 12 0x12f020c020b020308013102]⟩,⟨2,14310,0x1100120110100,[.raw 2 0x17df5df 12 0x1390224020b060132020304]⟩,⟨2,3560,0x1100120111100,[.raw 2 0x17df55f 12 0x1390224020b020308013202]⟩,⟨2,31036,0x1002100111100,[.raw 2 0x1fdf55f 8 0x137020132020b04]⟩,⟨2,44092,0x2001011010011,[.raw 2 0x3f75df5 6 0x13602013a02]⟩,⟨2,68963,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,79507,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,55086,0x121001010011,[.raw 2 0x377ddf5 32 0x12e0201ff3a01fa3403ef330a2b041f621804170415061401c410080f048817]⟩,⟨2,73650,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,58329,0x1110210001111,[.raw 2 0x15f7f55 23 0xf2f142d012b081f02141010020e460c28032813013102]⟩,⟨2,4462,0x1001010121100,[.raw 2 0x1f7775f 10 0x139020304012e022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5527.length) := [(13638,0,0),(26223,0,1),(26118,0,2),(26981,0,3),(27367,0,4),(26962,0,5),(26935,0,6),(26951,0,7),(26905,0,8),(26861,0,9),(27148,0,10),(26959,0,11),(26669,0,12),(0x67532,1,1),(27237,1,2),(26983,1,3),(26194,1,4),(26983,1,5),(26984,1,6),(26982,1,7),(26996,1,8),(26998,1,9),(26949,1,10),(26984,1,11),(27016,1,12),(15008,1,16),(0xb9988,1,32),(0x64620,1,33),(0x197470,1,35),(0x37fd81,1,50),(0x1ba338,1,52),(0x9dd42,1,54),(0x12f779,1,57),(13570,2,2),(26940,2,3),(26097,2,4),(27015,2,5),(26951,2,6),(27053,2,7),(27104,2,8),(26987,2,9),(27014,2,10),(27131,2,11),(26839,2,12),(13381,3,3),(26938,3,4),(26739,3,5),(26778,3,6),(26769,3,7),(26764,3,8),(26774,3,9),(26790,3,10),(26776,3,11),(26762,3,12),(0x6ef8c,3,17),(0x442eb,3,18),(0x39f78,3,19),(40096,3,28),(0x1ae97f,3,35),(83513,3,38),(0x58d4a,3,55),(0xa1c88,3,57),(13728,4,4),(27035,4,5),(26866,4,6),(26916,4,7),(26944,4,8),(27052,4,9),(26821,4,10),(26818,4,11),(26882,4,12),(13321,5,5),(26901,5,6),(26672,5,7),(26773,5,8),(26654,5,9),(26892,5,10),(26753,5,11),(26811,5,12),(13288,6,6),(26896,6,7),(26937,6,8),(26883,6,9),(26563,6,10),(26848,6,11),(26694,6,12),(13368,7,7),(26683,7,8),(26700,7,9),(26939,7,10),(26814,7,11),(26848,7,12),(13442,8,8),(26962,8,9),(26499,8,10),(26536,8,11),(27182,8,12),(13259,9,9),(26945,9,10),(26862,9,11),(26478,9,12),(13314,10,10),(26829,10,11),(26999,10,12),(13400,11,11),(27112,11,12),(17996,11,43),(13059,12,12),(0x3e5ccd,12,35),(0xaffe0,12,53),(0x36894,12,54),(18948,13,43),(5717,14,43),(17640,15,43),(0x2c62f,16,16),(20013,16,43),(5805,16,56),(6762,17,43),(28346,18,43),(11689,19,43),(1017,26,43),(1976,28,43),(0x58a3d,29,35),(61071,30,58),(16675,31,43),(0x6427d,31,58),(4119,32,43),(0x3fd45,34,36),(0x65bd9,35,45),(0x20660a,35,47),(0x19761f,35,58),(65654,36,45),(0x19d121,36,46),(0x18d2d6,36,47),(0x10b759,36,55),(0x20af06,36,58),(813,40,43),(0xe25e9,45,49),(0xebe20,45,52),(0x11a9b1,45,53),(0x82b25,46,50),(0xa709e,46,51),(0x79ecd,46,53),(82912,47,53),(87432,47,54),(0xa3211,48,54),(0xb0b46,49,49),(0x13fbcf,49,58),(0x49468,51,51),(0x22a84,52,55),(0xabb98,52,58),(10915,53,55),(0xf2229,53,58),(0x98bde,54,56),(0x7662a,54,58),(0xa1434,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(687,![7,-2,-14,0,-11,27,-40,22,7,21,-32,11,-14]),(0x5cb31,![0,0,1,0,1,0,1,-2,0,1,-2,4,0]),(0x1b262,![1,0,1,0,0,0,0,0,-2,2,-2,-2,4]),(1873,![10,-1,9,0,-4,3,3,-1,-20,21,-16,-16,40]),(672,![13,0,-1,0,-12,0,-11,14,-40,-5,27,23,0])]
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
theorem conclusion : AffineWireTree.Solves t5527 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5527

namespace W113Vega13.C08.N5528
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5528
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5528.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x6b67c,0x12011000011,[.raw 2 0x3df5ff5 8 0x132020137020b04]⟩,⟨2,54024,0x11012000001,[.raw 2 0x3d77ffd 8 0x133020134020b04]⟩,⟨2,0x28d52,0x112011000011,[.raw 2 0x35f5ff5 8 0x132020b04013702]⟩,⟨2,78985,0x1112010001111,[.raw 2 0x15f7f55 12 0x12f020c020b020308013102]⟩,⟨2,0x2dbe0,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,1722,0x1110210001111,[.raw 2 0x15f7f55 25 0x6e39052b0221041f2e18041404123210300e020d7d15013102]⟩,⟨2,51491,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,19236,0x1120100111110,[.raw 2 0x17df557 27 0x2d371934412e022b0a20021d021602113010020d280c5f17013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5528.length) := [(19709,0,0),(39551,0,1),(39315,0,2),(38616,0,3),(38504,0,4),(38158,0,5),(39246,0,6),(39477,0,7),(38006,0,8),(39560,0,9),(39173,0,10),(39263,0,11),(39455,0,12),(19446,1,1),(38858,1,2),(38913,1,3),(39125,1,4),(38627,1,5),(39104,1,6),(39032,1,7),(38613,1,8),(39177,1,9),(38976,1,10),(38960,1,11),(39203,1,12),(0xf231a,1,32),(19425,2,2),(38941,2,3),(39247,2,4),(38814,2,5),(39004,2,6),(38962,2,7),(38824,2,8),(38991,2,9),(39004,2,10),(38904,2,11),(39019,2,12),(0xcb66e,2,57),(19567,3,3),(39068,3,4),(39342,3,5),(38877,3,6),(38873,3,7),(39414,3,8),(38822,3,9),(38957,3,10),(39007,3,11),(38752,3,12),(80296,3,16),(981,3,35),(0x11cc33,3,55),(0x6debf,3,56),(19396,4,4),(39447,4,5),(38820,4,6),(38799,4,7),(39433,4,8),(38624,4,9),(38911,4,10),(38771,4,11),(38799,4,12),(19996,5,5),(38634,5,6),(38511,5,7),(40128,5,8),(38224,5,9),(38900,5,10),(38633,5,11),(38348,5,12),(19589,6,6),(39208,6,7),(38616,6,8),(39376,6,9),(39032,6,10),(39288,6,11),(39174,6,12),(19607,7,7),(38447,7,8),(39431,7,9),(39016,7,10),(39166,7,11),(39371,7,12),(54617,7,43),(20146,8,8),(38140,8,9),(38898,8,10),(38603,8,11),(38326,8,12),(19825,9,9),(39185,9,10),(39259,9,11),(39561,9,12),(19439,10,10),(39174,10,11),(39075,10,12),(0x139c41,11,11),(39411,11,12),(0x22efa,11,16),(0x330df3,11,35),(33081,11,43),(0x1879fe,11,53),(19619,12,12),(0xd9638,12,32),(0x8aad6c,12,35),(0x73bf30,12,36),(0x67f0e,12,49),(0xf1571,12,51),(0x10a65a,12,53),(0x71c08f,12,54),(0xfdc97,13,57),(29521,14,43),(0x244a6,14,51),(0x1f84f,14,57),(12981,15,43),(0x82c01,16,16),(0x20533,16,30),(0x409ea,16,35),(28023,16,43),(0x122e17,16,47),(0x156ea6,16,51),(0x6cb21,16,56),(6445,17,17),(0x4489d,17,57),(99042,21,57),(0x1d83d,22,57),(4486,28,43),(66303,28,57),(26789,29,57),(1639,30,43),(1815,30,46),(7235,31,43),(0x13642b,32,35),(0xe3789,32,47),(45838,32,52),(0xb292e,32,57),(79409,33,57),(24621,34,43),(0x5348af,34,54),(0x3e1a3,35,35),(10861,35,43),(0x46b87b,35,46),(0xff998,35,47),(0x14cfec,35,51),(0xb17ea,35,55),(0x5bad50,36,46),(3486,40,43),(32134,43,44),(78745,43,47),(0x1746fe,46,50),(0x986a6,46,51),(80817,46,52),(0x240857,46,53),(0x7846d,46,54),(94556,46,57),(0x34dcd,47,50),(0x19e910,47,51),(0x343bc3,47,54),(0x725d0,48,51),(0xbc171,48,57),(0x3e3f9,49,49),(0xe9ef8,49,51),(0x46e4d,49,52),(40934,49,53),(0x4d4c4,49,55),(0x4a254,49,56),(0xa8cae,51,51),(92443,52,55),(0x256204,53,55),(0x1d9739,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(60707,![0,0,4,-3,0,0,2,-2,-1,-2,1,0,0]),(2045,![27,-12,10,3,-27,16,-1,-22,13,10,-40,10,14]),(738,![6,-19,-12,16,-9,0,17,-7,-2,-11,16,-40,32]),(2363,![27,12,4,-11,-17,-36,14,19,-40,29,6,14,23])]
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
theorem conclusion : AffineWireTree.Solves t5528 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5528

namespace W113Vega13.C08.N5529
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5529
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5529.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x8767617a0b67147151a0,0x12011000011,[.raw 2 0x3df5ff5 8 0x132020137020b04]⟩,⟨2,0xba97ec50998096725c0,0x2101111000,[.raw 2 0x3fdd57f 12 0x131020304012f020c020b06]⟩,⟨2,0x79ab0c0053df02758940,0x1102110000,[.raw 2 0x3f5f5ff 16 0x1310201380135012f0224022302030c]⟩,⟨2,0x2a2b2a1c51aad8cd1570,0x1102111000,[.raw 2 0x3f5f57f 16 0x13102030401380135012f022402230a]⟩,⟨2,0x3c370495e68ebc7e1a64,0x1201110000,[.raw 2 0x3f7d5ff 29 0x1310223380a3723350a30412f052d022b3224061f0e1224103c035019]⟩,⟨2,0x1fe349447cf4fc737b6c,0x1101210000,[.raw 2 0x3f5ddff 25 0x131020538012b2823061f021a061604120e10060e0a0b2815]⟩,⟨2,0x1af687990fabaa7b70f4,0x1002100111100,[.raw 2 0x1fdf55f 8 0x137020132020b04]⟩,⟨2,0x13c336e5c79bff56416c,0x1110012000111,[.raw 2 0x15f7fd5 16 0x1380135012f022402230a0131020304]⟩,⟨2,0x6de58c97e2be2b74a4c,0x1112010000111,[.raw 2 0x15f7fd5 12 0x12f020c020b060131020304]⟩,⟨2,0x1459b9a8117f73caa2a0,0x11012000001,[.raw 2 0x3d77ffd 8 0x133020134020b04]⟩,⟨2,0x2a4c71ad7fcda93c6220,0x1121001010001,[.raw 2 0x177ddfd 14 0x138012f012d0223020c0a012702]⟩,⟨2,0x37fa31a5ad24e7f90dcc,0x1110010201111,[.raw 2 0x15f7f55 25 0x538012b2823061f021a061604120e10060e0a0b2815013102]⟩,⟨2,0x3d1b6f24f85aa1db7924,0x121001010001,[.raw 2 0x377ddfd 36 0x138012f012d0223080a38733469330530052b0f27021f02180217061532146210028919]⟩,⟨2,0x1e07ddce210e8ecd4044,0x101201010001,[.raw 2 0x377ddfd 30 0x12d020a38733469330530052b0f27021f02180217061532146210028919]⟩,⟨2,0x6b8687aa5a3e20a79324,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x826865e017f1c310ed4,0x110210001111,[.raw 2 0x35f7f55 30 0x2ac2f02ac2d0b2b01280a21781f0a1a01f01004a60304d8130131020c04]⟩,⟨2,0x3262cc1ac0fdb8873eec,0x1120100111100,[.raw 2 0x17df55f 33 0x1fa3801fa37192e0b2b012a03c22264200a160a116e100a0f5a0e048d19013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5529.length) := [(0x226640915aff17198a39c,1,30),(0x169f1ebfa9a68ff844b08,1,31),(0x1ab80d92231f99b91cae,1,42),(0x32ee5a45be548fd404f0,3,25),(0x18bccad1955990b0ad74,3,38),(0x16f057f5be73b5350afc0,11,30),(0x1cb493500526f1ed1150,13,43),(0x407dfc646ced93c26714,13,47),(0x5b36f1a76cf30dac1c8,14,43),(0x114ecd92b967b76ce50,15,43),(0x6bd8e3aa13ef5abd8eb0,16,16),(0x7add8149cf53550fc7d8,16,30),(0x1d1dad2476b8d8f17f6b0,16,36),(0x3de9c95e684b774f0234,16,39),(0x290a5528af462f871200,16,43),(0x290c98a0f32f8b414e8,16,50),(0x9fc408ffc425903f64,17,43),(0x27d0d75958fe8d9f41d4,17,53),(0x1568ce7d44007d964fc4,18,43),(0x359645d51a97d1bd3f98,18,49),(0x199076630250c4030080,18,53),(0x1e3dda2a2c3177c0dfc,19,53),(0x178e4188d218d79145b64,20,54),(0xb94a4af95ca838fa9d0,24,24),(0x13943e7b612b3881ff9b8,24,35),(0x151388d0e9b5f95d7b390,25,34),(0x27f3bf8060b15dd548f8,25,47),(0x12b25c1e28be1b44a96f2,25,56),(0x8185ff2fdb92f487264,26,26),(0x1b1f7566638726b065428,26,35),(0x13c3595c5af17bebb9a8,26,43),(0x1a10cb7ed256cb6353c4,27,43),(0x2b82085e25784678a580,27,56),(0x2f6da9fe4bab41139b10,28,35),(0x462724802ed1df9adb6a0,29,35),(0x8988c5ea57f2d340384,29,43),(0x96f59cfbe5d8a38dbd0,29,49),(0x7d2bb8e86686d2b7f7fa,29,50),(0x1b17d654b9a6ff60df3e,29,51),(0x1367af9b15214c9742fec,30,45),(0x2635b3dbf29a1a2b445bc,30,47),(0xb6ea70e3ee704ee1e8a,30,56),(0x49a27574304ba7ba8b0,31,43),(0x150e9c7f9174c0464898,31,45),(0x521550514fa137ba84f8,31,49),(0x2022207cb99348467dc52,31,56),(0x2b816eb8a37525401e8,32,32),(0x1309e668593ef8542d0,32,56),(0x2cc0dd114109fde45484,33,49),(0x8d47d5b35f78cf47f56c,33,56),(0x7a236861c390fefd218,35,38),(0x1cfde05e03072c04ccbd0,35,44),(0x31401cb55d98989d69234,36,36),(0x332114f2f64e6795b25,38,56),(0xfb4f1180f6d370def6,43,43),(0x136ecc9a173486f67056,43,44),(0x250990fa6c9eee2714b6,43,45),(0x27c38de93f49022cb0c39,44,44),(0x132fe5c2d92a4bf1f79f0,45,52),(0x1d9e6905d8f48a6553e02,45,53),(0x2c5bad86903871c094d2,46,46),(0x4170e05550c02fcdbdcb8,46,53),(0x3631b8ccf8f1d890a2b5c,46,56),(0x2a3d407c256cdf3b41714,47,50),(0x24d6a82f85dc4cec8a610,49,49),(0x53021693c68c6d31a9bf,50,50),(0x21c55bdec795007fadea,50,56),(0xcd6075b8b2707dd4a4c5,51,51),(0x1deab1c112103e05eb222,52,55),(0x31a1af2d927bf6910b2f7,53,53),(0xdaf2296248ae6f08b636,53,55),(0xfbdfd17a5bd25c7069dc,53,56),(0x3c43e0454c45715ff84a,54,54),(0xfce4e834e78504e61020,54,55),(0xd72ee067c441f6897443,54,56)]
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
theorem conclusion : AffineWireTree.Solves t5529 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5529

namespace W113Vega13.C08.N5530
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5530
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5530.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x333c8,0x21011000011,[.raw 2 0x3f75ff5 23 0x132023c361434282e012b061802140211120f780c5513]⟩,⟨2,49545,0x11012000001,[.raw 2 0x3d77ffd 8 0x133020134020b04]⟩,⟨2,21216,0x1021011000011,[.raw 2 0x1f75ff5 23 0x130021e36192e012b0c20021d021a0a180a10020f3c13]⟩,⟨2,71316,0x1120100111100,[.raw 2 0x17df55f 23 0x3c361434282e012b061802140211120f780c5513013202]⟩,⟨2,11092,0x1112010000111,[.raw 2 0x15f7fd5 12 0x12f020c020b060131020304]⟩,⟨2,82025,0x2101111000,[.raw 2 0x3fdd57f 12 0x131020304012f020c020b06]⟩,⟨2,0x191e5,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,55313,0x1100102111110,[.raw 2 0x17df557 8 0x134020b04013302]⟩,⟨2,22556,0x1001201110000,[.raw 2 0x1f7d5ff 33 0x131020c040536462f4b2d032b221f021d021a021802163c10020d018c03019b19]⟩,⟨2,0x1e300,0x121001010011,[.raw 2 0x377ddf5 25 0x12e021e361e343c33012b0a240c1802161610020f3c0c4115]⟩,⟨2,29304,0x110210000111,[.raw 2 0x35f7fd5 14 0x12f0224020b060131020c020306]⟩,⟨2,52418,0x110210001111,[.raw 2 0x35f7f55 33 0x536462f4b2d032b221f021d021a021802163c10020d018c03019b190131020c04]⟩,⟨2,18416,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,29014,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013602]⟩,⟨2,52311,0x1021011010011,[.raw 2 0x1f75df5 25 0x7d347d320196300b2b06260a210a193c146e0d03a913013602]⟩,⟨2,69076,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5530.length) := [(887,0,0),(1483,0,1),(1573,0,2),(1592,0,3),(1173,0,4),(1234,0,5),(1132,0,6),(1913,0,7),(1533,0,8),(1140,0,9),(2078,0,10),(1753,0,11),(1281,0,12),(0x1ecc5c,1,1),(1044,1,2),(1510,1,3),(1693,1,4),(1418,1,5),(1790,1,6),(1495,1,7),(1390,1,8),(1861,1,9),(1618,1,10),(887,1,11),(1527,1,12),(0x10149b,1,24),(0x97249,1,30),(0xbf94c,1,32),(0x70b9f,1,33),(0x35994,1,49),(0x576ac2,1,50),(0x2968ee,1,53),(906,2,2),(1539,2,3),(1638,2,4),(1663,2,5),(1427,2,6),(1288,2,7),(1652,2,8),(1241,2,9),(1235,2,10),(2228,2,11),(1587,2,12),(759,3,3),(1620,3,4),(1501,3,5),(1542,3,6),(1443,3,7),(1482,3,8),(1505,3,9),(1471,3,10),(1531,3,11),(1519,3,12),(0x2851c,3,14),(0x2a031,3,18),(0x9d98a,3,23),(0x70e5d,3,24),(45532,3,38),(3258,3,41),(40726,3,42),(0x1c9b4b,3,45),(0xe9925,3,46),(0x283e3,3,51),(733,4,4),(1913,4,5),(1813,4,6),(1496,4,7),(1558,4,8),(1925,4,9),(1195,4,10),(1202,4,11),(1768,4,12),(901,5,5),(2202,5,6),(909,5,7),(1601,5,8),(1810,5,9),(970,5,10),(1517,5,11),(1708,5,12),(795,6,6),(1477,6,7),(1445,6,8),(2228,6,9),(678,6,10),(691,6,11),(2062,6,12),(793,7,7),(1490,7,8),(1031,7,9),(2209,7,10),(1958,7,11),(1087,7,12),(763,8,8),(1479,8,9),(1415,8,10),(1607,8,11),(1549,8,12),(1087,9,9),(1072,9,10),(886,9,11),(1811,9,12),(26932,9,53),(1152,10,10),(1575,10,11),(1134,10,12),(918,11,11),(1307,11,12),(0x23b8a5,11,36),(0x2002a,11,43),(0x29f4c8,11,53),(786,12,12),(0x644be,12,25),(0x2cfa9,12,30),(0x2c8dea,12,35),(0x5fc0b0,12,36),(0x1700a0,12,49),(0x30619c,12,52),(0x2002a2,12,53),(13095,13,43),(0x25e66,13,54),(25586,15,43),(2974,16,43),(9346,17,43),(0x32ef7,17,53),(21967,18,43),(18497,19,43),(6857,19,53),(6433,22,43),(0x201ab,22,53),(0x56d80,24,35),(0x39ae0,24,36),(0x2b89c,24,50),(0x5eec0,25,47),(78246,25,54),(1509,26,43),(185,27,43),(14575,30,43),(98910,30,45),(0xcef02,30,54),(1648,31,43),(18462,33,43),(56519,34,53),(0x8ebc4,35,36),(0x57006,35,45),(0x29bdd,36,46),(0x18b03a,36,47),(0x1cbc11,36,54),(0x1b5079,45,49),(0x18ce6f,45,51),(0xc3014,45,52),(0xb374f,45,53),(0xc9676,46,53),(0x2948e,47,50),(0xce6ea,47,51),(19360,47,52),(0xac790,47,53),(83402,49,54),(0x12fb81,52,54),(0x311bf,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(194,![3,-33,29,0,-4,8,-19,-2,7,-23,-12,40,1]),(525,![7,14,-6,0,-6,-8,7,-3,6,19,-11,27,-40]),(2075,![3,-1,10,0,-8,20,-40,27,-5,5,-19,-25,11]),(874,![0,6,15,0,-7,-10,16,2,-2,1,10,-40,-21]),(1977,![17,-1,-3,0,-22,-25,-28,26,-1,-25,40,17,-18])]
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
theorem conclusion : AffineWireTree.Solves t5530 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5530

namespace W113Vega13.C08.N5534
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5534
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5534.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,61310,0x21011000011,[.raw 2 0x3f75ff5 23 0x132025035032b02210216021320111e10040f200e5513]⟩,⟨2,0x1ec09,0x11021000011,[.raw 2 0x3d7dff5 10 0x1320201370224020b06]⟩,⟨2,0x1ed8d,0x2101110000,[.raw 2 0x3fdd5ff 14 0x1310201370136012f020c020b0a]⟩,⟨2,9921,0x2101111000,[.raw 2 0x3fdd57f 14 0x1370136013106012f020c020b06]⟩,⟨2,76440,0x11012000001,[.raw 2 0x3d77ffd 8 0x133020134020b04]⟩,⟨2,81210,0x1001201110000,[.raw 2 0x1f7d5ff 25 0x131020c0419371e361e2f1e2d012b0c1f021a1610020f3c13]⟩,⟨2,18722,0x1021011000011,[.raw 2 0x1f75ff5 29 0x1300255355f2f052e052c042b2620021c26112a10020f01a00b01be17]⟩,⟨2,98445,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x23739,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1370224040132020b04]⟩,⟨2,50557,0x1110210001111,[.raw 2 0x15f7f55 25 0x6e36052b0221041f2e18041404123210300e020d7d15013102]⟩,⟨2,4450,0x1100102111110,[.raw 2 0x17df557 8 0x134020b04013302]⟩,⟨2,0x1dffc,0x110101020011,[.raw 2 0x35ddff5 8 0x12e022404013702]⟩,⟨2,26969,0x110210001111,[.raw 2 0x35f7f55 25 0x19371e361e2f1e2d012b0c1f021a1610020f3c130131020c04]⟩,⟨2,51581,0x1101011020011,[.raw 2 0x1775ff5 8 0x138020135020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5534.length) := [(4187,0,0),(8680,0,1),(8185,0,2),(7325,0,3),(7654,0,4),(6592,0,5),(8379,0,6),(7749,0,7),(6841,0,8),(7535,0,9),(7972,0,10),(8788,0,11),(8528,0,12),(4584,1,1),(7889,1,2),(7231,1,3),(7460,1,4),(6991,1,5),(8419,1,6),(7859,1,7),(7046,1,8),(7705,1,9),(7052,1,10),(9020,1,11),(8936,1,12),(0x26e61d,1,35),(0x20e95a,1,36),(0xc42c2,1,51),(0x664e0,1,52),(72528,1,53),(0x1f677e,1,54),(3832,2,2),(7454,2,3),(7423,2,4),(7838,2,5),(7056,2,6),(8680,2,7),(7967,2,8),(7913,2,9),(6146,2,10),(8453,2,11),(8008,2,12),(3996,3,3),(7563,3,4),(7618,3,5),(7872,3,6),(7146,3,7),(7483,3,8),(7619,3,9),(8646,3,10),(7023,3,11),(6958,3,12),(0x177117,3,55),(3884,4,4),(8133,4,5),(7143,4,6),(8037,4,7),(7674,4,8),(7822,4,9),(7099,4,10),(7388,4,11),(7167,4,12),(4363,5,5),(7952,5,6),(6743,5,7),(6963,5,8),(7913,5,9),(8203,5,10),(6808,5,11),(7101,5,12),(4181,6,6),(7506,6,7),(6833,6,8),(8183,6,9),(7256,6,10),(8121,6,11),(7246,6,12),(4034,7,7),(7576,7,8),(7228,7,9),(7765,7,10),(8371,7,11),(9271,7,12),(4535,8,8),(6982,8,9),(8808,8,10),(6699,8,11),(6101,8,12),(3916,9,9),(7606,9,10),(8028,9,11),(8126,9,12),(3497,10,10),(6895,10,11),(7509,10,12),(0x78536,11,11),(8319,11,12),(0x4f29e,11,16),(0x20448,11,17),(0x9ba0ed,11,35),(0x3e0e34,11,36),(0x99b4d,11,49),(0x16480b,11,52),(4277,12,12),(0x957087,12,35),(0x246c4d,12,36),(36776,12,43),(0x23bf93,12,52),(0x178d49,12,56),(10110,13,43),(0x1ebc6,13,54),(0x49795,14,54),(19288,15,43),(0x393eb,16,16),(696,16,32),(28810,16,43),(31945,16,53),(12515,17,32),(0x19d35,17,35),(0xb102e,17,36),(0x55d4e,17,49),(0x6004a,17,52),(19157,18,43),(7405,19,43),(97901,24,55),(28127,26,53),(0x30dbc,26,56),(52916,30,47),(7198,30,53),(9442,31,43),(1148,32,43),(0xa8470,32,54),(6353,33,43),(0x1b7f2b,34,55),(63916,35,43),(0x66e88,35,45),(0x52f09,35,46),(0x48ce4f,35,47),(0x1b35b8,35,53),(0x19c3fb,35,54),(13349,36,43),(0x3e8b31,36,47),(0x578ae9,36,53),(2060,43,52),(7052,43,56),(65979,45,55),(0x8b905,47,51),(0x127b6d,47,52),(6651,47,55),(0x9e96d,47,56),(0x22859,49,49),(0x94cd3,49,53),(73597,49,55),(0x3f22e,50,54),(0x47528,51,55),(0x7221b,52,53),(8798,52,54),(0x447b1,53,55),(0xc0ea4,54,56),(0x277f9,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(390,![17,0,-31,15,-18,19,-13,20,17,10,-40,1,-3]),(560,![11,0,-29,17,-11,-11,-8,14,-17,-4,31,-34,40]),(953,![8,-40,8,23,-7,-9,-2,8,-13,7,6,22,-5]),(536,![2,5,-17,12,0,32,34,-29,-40,20,-2,-2,-7]),(429,![4,15,1,-12,-14,-3,-16,25,-23,13,15,-10,-40]),(167,![27,34,14,-14,-4,-18,11,19,-27,7,-17,40,33]),(296,![28,23,-24,22,-25,-40,32,-23,30,-14,20,15,-30])]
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
theorem conclusion : AffineWireTree.Solves t5534 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5534

namespace W113Vega13.C08.N5535
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5535
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5535.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 32 → CachedRows.Data := ![⟨2,0x12c228fe8517aacc1fbd54a,0x1002100111100,[.raw 2 0x1fdf55f 16 0x1380137012d020c02010a0132020b04]⟩,⟨2,0x2cf6ae795b89fe83762c00,0x112011000011,[.raw 2 0x35f5ff5 16 0x132020b0401380137012d020c02010a]⟩,⟨2,0x984a3a78ee70af6fbdad8a,0x12011000011,[.raw 2 0x3df5ff5 16 0x1320201380137012d020c020b02010c]⟩,⟨2,0x571fb51e98acaa3813f93a,0x121011000011,[.raw 2 0x3775ff5 27 0x132020b045a381934022b061804140a110610040f1a0d320c4b15]⟩,⟨2,0x1e05b88650c006c892a774,0x2101110000,[.raw 2 0x3fdd5ff 14 0x1310201370136012f020c020b0a]⟩,⟨2,0x8288a605a373648e888018,0x1201110000,[.raw 2 0x3f7d5ff 25 0x131026e36052b0221041f2e18041404123210300e020d7d15]⟩,⟨2,0x4d332294d5af7a720d8406,0x1001201110000,[.raw 2 0x1f7d5ff 25 0x131020c0419371e361e2f1e2d012b0c1f021a1610020f3c13]⟩,⟨2,0x7cfbc7e6d89cf58628c03a,0x1121001010011,[.raw 2 0x177ddf5 37 0x12e020c0405bc3805a3331b2b012a012832270a1f02981e0298180a1601fa10140f0baa19]⟩,⟨2,0x74e54ee00d042f7acb12b0,0x1020100111100,[.raw 2 0x1fdf55f 27 0x5a381934022b061804140a110610040f1a0d320c4b150132020b04]⟩,⟨2,0x5f2f569d70bfd588d9d652,0x1120100111100,[.raw 2 0x17df55f 23 0x5038032b02210216021320111e10040f200d5513013202]⟩,⟨2,0x5a5d8a2bf0435d9f2bf694,0x1012011000011,[.raw 2 0x1df5ff5 14 0x1300201380137012d020b02010a]⟩,⟨2,0x15cf5e5f438c3fc536d3be6,0x2100111100,[.raw 2 0x3fdf55f 14 0x1380137012d0201080130020b04]⟩,⟨2,0x4d849ca58998d1573c6c66,0x1000120111110,[.raw 2 0x1fdf557 12 0x13702240201060133020b04]⟩,⟨2,0x4ddfb8658e45c0efaa93ce,0x11021000001,[.raw 2 0x3d7dffd 12 0x1330201370224020b020108]⟩,⟨2,0x6faa3e02dadf67e45cbb9a,0x10110201100,[.raw 2 0x3dd7f5f 41 0x5bc3805a3331b2b012a012832270a1f02981e0298180a1601fa10140f0baa19012d0223020c020108]⟩,⟨2,0x51ec89d7b8a1fef97b2d32,0x110101020011,[.raw 2 0x35ddff5 8 0x12e022404013702]⟩,⟨2,0x7391daa731aa59a17d8314,0x121001010011,[.raw 2 0x377ddf5 30 0x12e024638143719344633012b28240a180a1726100a0f0a0e5a0c018c19]⟩,⟨2,0x2df3511eb33c6c61da2566,0x110121000001,[.raw 2 0x35ddffd 12 0x1330224020b060137020104]⟩,⟨2,0x143ba2cba34a85c80b703b4,0x1001011210001,[.raw 2 0x1f75dfd 32 0x293330b2b012a322301821914176e115a10140f0a0e02f7150138020b020106]⟩,⟨2,0x8f034eeab053b109d6e9aa,0x1001011210011,[.raw 2 0x1f75df5 25 0x1290521051e0a1a2019051705150511050d69130138020b04]⟩,⟨2,0x9f2399684072b2ef19eee2,0x1110210000111,[.raw 2 0x15f7fd5 25 0xf2f142d012b2824021410100a0e1e0c281101370136013106]⟩,⟨2,0x55e2557d43f4d444bbd364,0x110210001111,[.raw 2 0x35f7f55 25 0x19371e361e2f1e2d012b0c1f021a1610020f3c130131020c04]⟩,⟨2,0x72c5e721dcc601a1ea28ba,0x20100111100,[.raw 2 0x3fdf55f 27 0x2838143714351434142f012b0a20081d0214080f55150130020b04]⟩,⟨2,0x2d9111d4ff8e61f9ce502a,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0xb5152f2e8ac8ce7bd25ac6,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0xc1e9d1c50cf0d429797438,0x110101001012,[.raw 2 0x35ddf77 11 0x136021937012b012a1907]⟩,⟨2,0x83253e4eb44f7ee2eaeb3e,0x110201001011,[.raw 2 0x35fdf75 26 0x1360201fa310b2b012a0a200a1d0a190182186e106e0e02ac13]⟩,⟨2,0xb0724969f00ec99d94c5a0,0x110210000111,[.raw 2 0x35f7fd5 16 0x12f0224020b06013701360131020c08]⟩,⟨2,0x88638c807ae8058751d6d0,0x20100101100,[.raw 2 0x3fdf75f 26 0x138020329012802261e210a1e1e1a0a140a12140e7a0d02ca15]⟩,⟨2,0x71ffe9b9f2beb97b4baa9a,0x110100201100,[.raw 2 0x35dff5f 25 0x138020b0401290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x2f47aef4e2dd27f1bc3218,0x1112010001111,[.raw 2 0x15f7f55 14 0x1370136012f020c020b0a013102]⟩,⟨2,0x780095942d86f5c1174ea,0x1121010000111,[.raw 2 0x1777fd5 12 0x12f020c020b060135020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5535.length) := [(0x1bc3fd13b221bf51701fbfe,13,46),(0xda53860a63d509e2eaf75c,13,53),(0x17d03d2a46fb4bc9a18ca08,13,54),(0x470f21c92d13f8910663f8,14,14),(0xdd870eb75fde441ddd8c98,14,16),(0x48abb4d68ef49938f790c,14,22),(0x23c78b1b88b2ea586ee93bc,14,25),(0x234e957c0ee040ff7b2ad4,14,43),(0x1870b757d09750e4d401054,14,51),(0x10546fc0ba00b1af53bed8,15,43),(0x3959565a0d300311b2182d0,16,16),(0x10499216b9869a0881f272c,16,26),(0x1064c594c6cf8e3da3cc090,16,30),(0x6d2f9f8c678b16b6f5fe46,16,43),(0x170ce300eb6cc5f3e04285c,16,55),(0x280b8bf34771f85a506a040,17,17),(0x2c8bc2abf4ca40477bbd1c6,17,52),(0x5524b2f4e372270c8a4666,18,43),(0x1b9c67d54b4979847d03a2,19,52),(0x2d86c1adce6bf7c79e26654,20,52),(0x1d1ed28b5a08a10d825802,23,43),(0xe420fa585f75809aea8fec,24,24),(0x162fee29d1d75872f61246c,24,55),(0x6aba589d365754dc6397eae,24,56),(0xa5851e165ad93111c5a870,25,26),(0x117fe2aa98c89302da1e24a,25,47),(0xd18c183cab763e1ff835e,26,43),(0xa264573df6bf898a4a64ea,29,49),(0x1046f3d85b0536865f12152,29,54),(0x13a3e7966805b2765e08514,30,34),(0x52c040f7cf508916939003a,30,45),(0x291224d38eb61cac9321b04,30,47),(0x22d0b83c9c0302d4540c44c,30,54),(0x45041b7bb383525971dec36,30,56),(0xfdef71c995ee5de730690,31,43),(0x114b368ade96eaa39f5d3ac,31,47),(0x3e59ecf3702d5b30d8d8822,31,56),(0x1a1912cca82d2156a5dc14,33,43),(0x20d15a5b52d6fdfa642b9ac,33,54),(0x317c827db9d5a8225becb4,35,42),(0xf2aa3ddd7ae4e24b2300f,38,53),(0x9cc42766b427d5c07608c5,38,54),(0x6485eb04ea22b4d4341708,38,56),(0x3afe643cdf47af2e10a7f,40,43),(0x5189a656b6debaa0c8e236,40,55),(0x20edf358a5a43fd1eee04,41,43),(0x1ac90cacd46d19d8d4d4b2,41,54),(0x740307bfc9fbcb6d0f30,42,43),(0x4e8d0ddfaa7baa0e3bcb6,42,51),(0xfe85555a1b41825d07cc2,42,56),(0x1597a8981e936bf74b59e,43,43),(0x6ac05bb69a99052d125897,43,52),(0x23d3a35186ca122e502d48d,44,44),(0x46c176018181ed003cbb42,44,45),(0x45819821af90d760c9f051,47,51),(0x4718d69bbef57c17ad1b423,48,51),(0x6d942888c6faff0b3c38552,49,49),(0xc5f65196890a31b27dea4e,52,52),(0x3dfd4f00c1f8e3feb92c268,52,56),(0x57e91f5dd5b646797036761,53,53)]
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
theorem conclusion : AffineWireTree.Solves t5535 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5535

namespace W113Vega13.C08.N5538
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5538
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5538.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1636a106972f8deb4a,0x21011000011,[.raw 2 0x3f75ff5 23 0x132025035032b02210216021320111e10040f200e5513]⟩,⟨2,0x401601b06fdf4a893c,0x120100111100,[.raw 2 0x37df55f 29 0x55355f2f052e052c042b2620021c26112a10020f01a00b01be17013002]⟩,⟨2,0x2962dde4a132371162,0x121011000011,[.raw 2 0x3775ff5 12 0x132020b040135020c020206]⟩,⟨2,0x6c933bd8c62478d29c,0x1121011000011,[.raw 2 0x1775ff5 10 0x130020b040135020204]⟩,⟨2,0x58ed838e4431d7d618,0x11012000001,[.raw 2 0x3d77ffd 8 0x133020134020b04]⟩,⟨2,0xcd6338f3baa1e2329a,0x2101111000,[.raw 2 0x3fdd57f 12 0x131020304012f020c020b06]⟩,⟨2,0x51901ef08d31936ee,0x102101110000,[.raw 2 0x37dd5ff 12 0x131020b04012f020c020306]⟩,⟨2,0xa59519fcbe7bc615e4,0x1001011020011,[.raw 2 0x1f75ff5 29 0x1390255355f2f052e052c042b2620021c26112a10020f01a00b01be17]⟩,⟨2,0xc184e4423ebe2144a,0x1010210001111,[.raw 2 0x1df7f55 14 0x12f0224020c0203080131020b04]⟩,⟨2,0x67749ec005ec9b200,0x10210001111,[.raw 2 0x3df7f55 14 0x12f02240203060131020c020b06]⟩,⟨2,0x1fc78d87f682549982,0x110210001111,[.raw 2 0x35f7f55 27 0x1e361e2f052d012b0c1f021a0a180c10020f320b3c150131020c04]⟩,⟨2,0xcd422cdbef6a42bdc6,0x110101000012,[.raw 2 0x35ddff7 29 0x137021433012b0a23021f0a1a04180216021208110610020f020e2319]⟩,⟨2,0x61d624a34ec8efdfc8,0x110201000011,[.raw 2 0x35fdff5 26 0x13702012a01290128032614210a1f1e1a66180a140a13029815]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5538.length) := [(0x1edf034dabe6a8ad9b0,1,14),(0xa883421d2c7f1e1248,1,17),(0x1378ac4427a705cf58,1,52),(0xdde8167a693b34e7b0,1,56),(0x1f4949414652074a848,1,57),(0x2b4dc5987bc022ca2,3,40),(0x43f41b32a88ea086bc,3,43),(0xbbbee1ebf2f77705b4,11,20),(0x1fde9a106ce395e76ec,11,22),(0x28f302fa96c2a0de40,11,42),(0x8c7177dcd108503a94,11,43),(0x162f8c3e3f39465c818,12,13),(0x1d9b449375f2702e1d0,12,25),(0x7c45cec7d2a83e910c,12,30),(0x46beb88dd42c41a8c4,12,43),(0xdf387d60fb0d2ce,13,43),(0x856f89877264fc8120,14,14),(0xab4794a36207aac610,14,16),(0x145ef2ea3d5f6043b4,14,43),(0xc67b93b35602cb77a8,14,55),(0x1d37ea410ff6c650f8,15,53),(0x4a61eaa86fd89c46a8,16,16),(0xa69651e60a84366e0,16,32),(0x2f551fbcfcc1c648310,16,35),(0x1e756f24435b2e773c,16,43),(0x1190788d63158f760fc,16,51),(0x20c60a969ac28a55a0,17,30),(0x1c481800537fceb874c,17,32),(0x20185a9539192b4fe84,17,35),(0x2e369578e7b0581956,17,52),(0x1014966d34b6256d3f2,17,55),(0x4b60ce63d9c5b7f0c0,22,35),(0xd37787c4098d945f88,24,51),(0xd5d186c6eeb55f820c,25,54),(0xc438725e6a577319ac,25,55),(0x245e2fd0a0eb88a3d58,26,35),(0x726e4a10820188c7c8,26,56),(0x57f6313da49b12532a,26,57),(0xff013f087e32f3ba94,30,53),(0xa3bc092949fa3ef9b4,30,54),(0x130c092be950fb73aa8,31,47),(0xc85a4a2f168b0c8814,31,53),(0x1d797deb6a94581f02,31,55),(0x1e8f948eab55fbec92,32,43),(0x282d13a2be622507340,32,47),(0x4ec3d929f52b8c471e,32,53),(0xa72e76ffb385814824,32,54),(0xdcd18d9dd848eb76fc,32,55),(0x1f62b0beb10cb9919c0,33,55),(0x6ba99c7c2d2e9181fe,35,43),(0x6fc383d84d5474e0b78,35,46),(0xf12e9f004254fb874fe,35,47),(0x2be59ebb558cce6aea2,35,53),(0x61939a2cd9afa20bec2,36,47),(0xbee107cfb5509f91b3c,36,53),(0x6265b6e67fbc767f8,38,53),(0x13551672a5146c51d4,40,53),(0x19779540a73bc8d8b1,42,55),(0x198b548671b9fabb1,43,43),(0xc3553cd77cf146221,43,51),(0x17b1899217b09aa130,43,53),(0x7f8858b7e04262973,43,54),(0x1bd815f97206c2f1a2a,44,54),(0xcbd3414cce38f446d6,45,45),(0xa55fddc10cffa0442e,45,49),(0x270c32191e2612ae626,45,51),(0x451bfd15fc2fb048170,45,57),(0x65e9a0a6671c7a236b,46,52),(0x594ff53af7fa158cdd,46,56),(0x4306d91b8391f0d1e81,47,51),(0x851ebfd97a7a1bb4215,47,57),(0x11c4d8a683ad4ef8b36,51,53),(0x246883a4624c98f09,51,54),(0x1a5bcd84ef28bf34ae,52,55),(0xec2e083e5d12144698,53,56),(0x88804585407252a8f1,54,54),(0xa05caff153fe826351,54,56),(0x1163bc39d86f989588f,55,55),(0xedaedb7ac05499b8dc,56,56)]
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
theorem conclusion : AffineWireTree.Solves t5538 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5538

namespace W113Vega13.C08.N5539
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5539
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5539.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x611818acae0b71356cf0e,0x21011000011,[.raw 2 0x3f75ff5 23 0x132025035032b02210216021320111e10040f200e5513]⟩,⟨2,0x5c728cb725d4879264740,0x121001010011,[.raw 2 0x377ddf5 25 0x12e021e391e343c33012b0a240c1802161610020f3c0c4115]⟩,⟨2,0x397aaed895e0a5ab2894e,0x1021011000011,[.raw 2 0x1f75ff5 23 0x130021e39192e012b0c20021d021a0a180a10020f3c13]⟩,⟨2,0x13e2fc7ce72e336fe773e,0x2101111000,[.raw 2 0x3fdd57f 14 0x1390138013106012f020c020b06]⟩,⟨2,0x6a2742bd260b0164e44d0,0x1120100111100,[.raw 2 0x17df55f 23 0x5035032b02210216021320111e10040f200e5513013202]⟩,⟨2,0x3df4dc5cec69535cccf62,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x2f4c048388486772a610a,0x1112010000111,[.raw 2 0x15f7fd5 14 0x12f020c020b0601390138013106]⟩,⟨2,0x12a7b63faab9ea3ff82f8,0x1002101111000,[.raw 2 0x1fdd57f 14 0x13901380131020c08012f020b04]⟩,⟨2,0x68a3d42cdd87312485d96,0x120100111100,[.raw 2 0x37df55f 23 0x1e39192e012b0c20021d021a0a180a10020f3c13013002]⟩,⟨2,0x647bf6f31e504d26710f0,0x20100111100,[.raw 2 0x3fdf55f 25 0x143928351434142f012b0a2008180214080e41130130020b04]⟩,⟨2,0x204d9c64f8a0fee91456e,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0x377b5b0a3cf4c0baf241c,0x110201000011,[.raw 2 0x35fdff5 26 0x13702012a01290128032614210a1f1e1a66180a140a13029815]⟩,⟨2,0x14c9d67ad7bf50b8a076a,0x110201001011,[.raw 2 0x35fdf75 26 0x1360201fa310b2b012a0a200a1d0a190182186e106e0e02ac13]⟩,⟨2,0xdc25f05fb025b1e9e27f2,0x110101000012,[.raw 2 0x35ddff7 23 0x1370205391933012b0e1a02170a110810020f020e2313]⟩,⟨2,0x6430040635829385efa0,0x111012000001,[.raw 2 0x3577ffd 8 0x133020b04013402]⟩,⟨2,0x4ab8727f8293b51775eb8,0x110210000111,[.raw 2 0x35f7fd5 16 0x12f0224020b06013901380131020c08]⟩,⟨2,0xa5d1700b26ee893fdff2c,0x1021011010011,[.raw 2 0x1f75df5 25 0x7d347d320196300b2b06260a210a193c146e0d03a913013902]⟩,⟨2,0x53c1868c11f457db1765e,0x1001011210001,[.raw 2 0x1f75dfd 30 0x293330b2b012a322301821914176e115a10140f0a0e02f7150139020104]⟩,⟨2,0x9ad2857364ec231ca0a4,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013902]⟩,⟨2,0x13fc16ba6e60a1e5f303e,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x3ff7be3b8ac5d36844db4,0x1001201111000,[.raw 2 0x1f7d57f 16 0x13901380131020c08012f0224020b06]⟩,⟨2,0x1cb6076b9522ce034faa,0x1010110201110,[.raw 2 0x1dd7f57 34 0x5350196340187330a30062b0527041f0217041540147810040f02c519012d022304]⟩,⟨2,0x5f566b8a544badf39c58,0x10110001112,[.raw 2 0x3dd7f57 16 0x1390138012f022408012d0223020c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5539.length) := [(0x10cd1c95f0c2e07b5a63fc,1,13),(0xb176009194309753c9414,1,25),(0x21857191d613af18782df4,1,30),(0x215c42bcd895110d752e58,1,32),(0x832817d1e4cfa13be12,3,38),(0x62183f7f50e927a376b4,11,26),(0x631a79407dc34fdb24a88,12,16),(0xa51e08b9fdb7eb9da8c04,13,17),(0x1e6870984bd905f141fcc,13,26),(0xbf6ebc727d0ec3633ad0,13,43),(0xfe03bf906286e54d8a372,13,45),(0xcfeff27e24c5dc166834,13,47),(0x43c3634a3424669a469ac,13,54),(0x14fcf72b7b51c8e9eb821a,13,56),(0x5f5ab9eb3fe768be8ef50,14,14),(0x27b18cebe6af8fe1e0318,14,26),(0x37b944502c900d08b4a,14,43),(0x1f393c0c737ed9addeefee,14,47),(0x374d89bf45c6e6953e5c,14,56),(0x1fc368c5c9337c2c49612,15,43),(0x13db443c71c871af18052c,16,16),(0x360109bfdb16a30bfc65c,16,24),(0x13fdd3cf76d3d0971ae9c,16,43),(0x3a0f5ba6c723c27685bb4,17,17),(0x2e4444cd4e628c2f10194,17,25),(0x2ccfe7cc59679384c8dc,17,43),(0x219b1753f0f46295aeb294,17,52),(0x4b68932dd1f18ccc95ee8,18,36),(0x6840995c88768295951a,18,43),(0xccf85c06f9870f645904,19,43),(0x47e20bddf80438aeb67c8,21,55),(0x241bcb074dcba0e9d2978,22,36),(0x408844a58b648c224867e,22,56),(0xb091a3ff7205373778e6c,24,35),(0x1f68c3d4f15e6e98fa91ce,24,51),(0x9c6e844e17225054a0d0,25,26),(0xe67129dfd987757ce6532,25,47),(0x26befcaec94ffacfd1118,25,54),(0x19edfdfe0f9fc7c7ae1248,25,57),(0x33eee9d07d322513ff00e0,26,35),(0x17e5a43fcb144f081d9b34,26,56),(0x1746dcb9a04d1c34264814,27,55),(0x9e8fb749a0236c37dbcf4,27,56),(0x688d266ec5fa301c5048,28,43),(0x90b85ac78f291863a9c8c,28,56),(0xe2ab585f65c9a6f962866,29,56),(0x6b08a6059ad3467e4612,30,43),(0x121a71e27b5d8629d25240,30,45),(0x1e1a2d20efab8c851808f2,30,47),(0x5179b084ce41af2dbe298,30,54),(0x5a73c490777b73afda607c,30,57),(0x6df26b3108197be589cc,32,43),(0x182cd12d1cba036c73b304,33,35),(0x1a237070dd35ce998abb16,33,55),(0x266897b23f92b94ea44fe,35,43),(0x1c97e57003b292fa24e17a,35,52),(0x1de4f2aa7e0d44d6bf707a,36,53),(0x3c4466c635c1cd64fe692,38,57),(0x1d4c08f94aa62ccc7e2c,40,56),(0xbb0c759a811f368d654,42,55),(0x1472cdec6f0ed5c1803e,43,43),(0x61dcd4cc2a2e8c7ab3d64,43,57),(0x2c036cbc1f633703a11fe3,44,45),(0x17f656ec9cc692d779e5f4,47,51),(0x28ed9533f47ab5766e6ccd,49,49),(0x9bcd775be5cf4a2107d2a,51,52),(0x2724f6bccdbaa1e76cccdd,51,54),(0x1e824d99b291749e7b22d8,51,55),(0x164c3d8ada190d7e2d57f9,52,53)]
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
theorem conclusion : AffineWireTree.Solves t5539 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5539

namespace W113Vega13.C08.N5540
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5540
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5540.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,50104,0x21011000011,[.raw 2 0x3f75ff5 23 0x132025035032b02210216021320111e10040f200e5513]⟩,⟨2,0x2db92,0x1120100111100,[.raw 2 0x17df55f 23 0x5035032b02210216021320111e10040f200e5513013202]⟩,⟨2,51140,0x2101111000,[.raw 2 0x3fdd57f 12 0x131020304012f020c020b06]⟩,⟨2,0x1c7c4,0x2101110000,[.raw 2 0x3fdd5ff 12 0x13102012f020c020b020308]⟩,⟨2,69563,0x121001010011,[.raw 2 0x377ddf5 29 0x12e02283805362d345f33022b022014180216021128105a0c46035f19]⟩,⟨2,2913,0x1112010000111,[.raw 2 0x15f7fd5 12 0x12f020c020b060131020304]⟩,⟨2,26271,0x1112010001111,[.raw 2 0x15f7f55 12 0x12f020c020b020308013102]⟩,⟨2,29459,0x1001201111000,[.raw 2 0x1f7d57f 14 0x131020c020306012f0224020b06]⟩,⟨2,73329,0x110201000011,[.raw 2 0x35fdff5 24 0x13702012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,72317,0x110201001011,[.raw 2 0x35fdf75 28 0x13602323819347d31062b01290a1b0a19641832103c0e0a0d01e117]⟩,⟨2,15984,0x110101001012,[.raw 2 0x35ddf77 21 0x136020d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,87064,0x1021011000011,[.raw 2 0x1f75ff5 29 0x1300205380f35142f052e052c012b082008110a10020f140b0a032d19]⟩,⟨2,10903,0x1021011001011,[.raw 2 0x1f75f75 27 0x1300203042d3805340a2e012b0620021e0a180210080d14012d15]⟩,⟨2,8569,0x110210000111,[.raw 2 0x35f7fd5 14 0x12f0224020b060131020c020306]⟩,⟨2,47312,0x1021011010011,[.raw 2 0x1f75df5 27 0x7d347d320196300b2b06260a210a193c146e0d03a9130138020304]⟩,⟨2,0x1b855,0x1001011210011,[.raw 2 0x1f75df5 25 0x1290521051e0a1a2019051705150511050d69130138020304]⟩,⟨2,38388,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5540.length) := [(2404,0,0),(4308,0,1),(4066,0,2),(4075,0,3),(4475,0,4),(3821,0,5),(4303,0,6),(4372,0,7),(4022,0,8),(4480,0,9),(3901,0,10),(4493,0,11),(4461,0,12),(2197,1,1),(4233,1,2),(4290,1,3),(4525,1,4),(3963,1,5),(0x71dc4d,1,6),(4368,1,7),(4115,1,8),(4400,1,9),(3982,1,10),(0x7bc2a0,1,11),(4533,1,12),(0x17b237,1,25),(0x975a4,1,31),(0x137c25,1,51),(0x1f3853,1,54),(0x6e78f,1,55),(2182,2,2),(4254,2,3),(3932,2,4),(4344,2,5),(4161,2,6),(4189,2,7),(4138,2,8),(4084,2,9),(4341,2,10),(4012,2,11),(4156,2,12),(2129,3,3),(4023,3,4),(4262,3,5),(4197,3,6),(4284,3,7),(4237,3,8),(4197,3,9),(4261,3,10),(4206,3,11),(4234,3,12),(0xc7cc9,3,13),(0x2f950,3,24),(0x47d5b,3,26),(0xb50a2,3,30),(0x1e878,3,31),(84583,3,38),(2261,4,4),(3934,4,5),(4471,4,6),(3890,4,7),(4204,4,8),(4390,4,9),(4146,4,10),(4652,4,11),(4182,4,12),(2396,5,5),(4181,5,6),(3940,5,7),(4274,5,8),(3832,5,9),(4342,5,10),(3420,5,11),(4058,5,12),(2163,6,6),(4084,6,7),(4185,6,8),(4162,6,9),(4085,6,10),(3997,6,11),(4053,6,12),(2359,7,7),(4125,7,8),(4384,7,9),(4090,7,10),(4660,7,11),(4579,7,12),(57817,7,56),(2179,8,8),(4182,8,9),(4227,8,10),(4094,8,11),(4039,8,12),(2201,9,9),(4041,9,10),(4669,9,11),(4303,9,12),(2213,10,10),(4073,10,11),(3991,10,12),(2814,11,11),(4717,11,12),(0x116818,11,17),(0x22309,11,43),(0x25580,11,47),(0x7efa6,11,53),(0x5b7b4,11,56),(2415,12,12),(64811,12,14),(0x1a009,12,25),(0x521880,12,35),(53621,12,43),(0x32d604,12,52),(82590,13,17),(8381,13,43),(0x22323,13,45),(0x2f04e,13,56),(90019,14,14),(716,14,43),(26860,14,55),(8382,15,43),(0x590d6,16,35),(16285,16,43),(28448,17,24),(63961,17,25),(38255,17,44),(68463,17,49),(0x195f0,17,52),(26923,18,43),(3646,19,43),(18189,24,32),(0x10c54e,24,35),(0x10be94,24,36),(2262,24,38),(48683,24,44),(0x18dea,24,49),(82905,24,53),(0x9a80e,25,47),(69088,30,45),(0x65eed,30,54),(0xeeea2,30,56),(0x26d7c,31,45),(19550,32,43),(9080,33,43),(0x1c8d1,35,43),(0x49ae8,35,54),(21243,36,43),(0x24c51,36,53),(64103,43,55),(0xfbff0,45,49),(0x16c529,45,51),(0x11c7d3,45,52),(0x24a3e,49,49),(66259,49,52),(0x90796,50,54),(0xaf26a,52,53),(0x87c00,52,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1379,![18,31,27,0,-12,-20,40,-11,-23,14,0,-16,-24]),(49,![36,-8,9,0,-37,13,-11,40,-26,-9,-15,-35,40]),(7,![5,-36,-28,0,-14,-24,21,26,36,40,-28,-15,-24]),(82351,![1,2,0,0,1,-2,0,2,-1,2,-1,4,2]),(42,![14,18,-5,0,6,-23,-3,17,-5,16,-7,40,20]),(920,![8,-21,16,0,-21,-25,-32,22,-10,-9,40,14,-38])]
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
theorem conclusion : AffineWireTree.Solves t5540 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5540

namespace W113Vega13.C08.N5543
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5543
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5543.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x5dd52a2,0x2101110000,[.raw 2 0x3fdd5ff 12 0x13102012f020c020b020308]⟩,⟨2,0x7514258,0x2101111000,[.raw 2 0x3fdd57f 12 0x131020304012f020c020b06]⟩,⟨2,0x1bd7852,0x1012010001111,[.raw 2 0x1df7f55 12 0x12f020c0203060131020b04]⟩,⟨2,0x46f2443,0x1101210000,[.raw 2 0x3f5ddff 27 0x13102032b642302200c1f021a0c160c122a10140e020d28036917]⟩,⟨2,0x82c0746,0x21011000011,[.raw 2 0x3f75ff5 23 0x132025035032b02210216021320111e10040f200e5513]⟩,⟨2,0x46cc764,0x11021000011,[.raw 2 0x3d7dff5 12 0x1320201360224020b020308]⟩,⟨2,0x352ded7,0x1100120111100,[.raw 2 0x17df55f 12 0x1360224020b020308013202]⟩,⟨2,0x8434b63,0x11012000001,[.raw 2 0x3d77ffd 8 0x133020134020b04]⟩,⟨2,0x25e30ba,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x5fd363e,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x2e67517,0x110101020011,[.raw 2 0x35ddff5 10 0x12e0224040136020304]⟩,⟨2,0x13f58b3,0x110210001111,[.raw 2 0x35f7f55 30 0x2ac2f02ac2d0b2b01280a21781f0a1a01f01004a60304d8130131020c04]⟩,⟨2,0x154cf0e,0x1001010121100,[.raw 2 0x1f7775f 10 0x136020304012e022404]⟩,⟨2,0x23a9bbd,0x1001011020011,[.raw 2 0x1f75ff5 29 0x1380255355f2f052e052c042b2620021c26112a10020f01a00b01be17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5543.length) := [(0x3e261,0,0),(0x7c773,0,1),(0x7c76b,0,2),(0x7c4d8,0,3),(0x7c74b,0,4),(0x7c674,0,5),(0x7c71c,0,6),(0x7bf39,0,7),(0x7c6c7,0,8),(0x7c4e6,0,9),(0x7c19c,0,10),(0x7ca0e,0,11),(0x7c581,0,12),(0x3de7d,1,1),(0x7c2af,1,2),(0x7c532,1,3),(0x7c935,1,4),(0x7c7f4,1,5),(0x7c6c4,1,6),(0x7c142,1,7),(0x7c213,1,8),(0x7c8e3,1,9),(0x7c3d2,1,10),(0x7cdd1,1,11),(0x7c2cc,1,12),(0x19b66ed2,1,31),(0xf0d4ecb,1,32),(0x1773c9a8,1,33),(0x2842e0499,1,35),(0x1fca9844,1,51),(0x2e9e5eeb,1,53),(0x3deac,2,2),(0x7c4f8,2,3),(0x7c944,2,4),(0x7c55e,2,5),(0x7cc17,2,6),(0x7be88,2,7),(0x7c6a9,2,8),(0x7c7d5,2,9),(0x7c453,2,10),(0x7cd04,2,11),(0x7c5ce,2,12),(0x3e2e1,3,3),(0x7c53c,3,4),(0x7c598,3,5),(0x7c5e7,3,6),(0x7c5b0,3,7),(0x7c622,3,8),(0x7c5a4,3,9),(0x7c5a6,3,10),(0x7c61d,3,11),(0x5f93eb26,3,12),(0x2f88c14,3,13),(0x29267d,3,15),(0xa9e0e44,3,17),(0xf13d176,3,25),(0x2ebe2a79,3,26),(0x201269fe,3,35),(0x15bfc10,3,52),(0x8be57825,3,53),(0x34ad6522,3,54),(0xfc935ed,3,55),(0x3e019,4,4),(0x7c2f3,4,5),(0x7c081,4,6),(0x7ca3a,4,7),(0x7c008,4,8),(0x7c379,4,9),(0x7c9f3,4,10),(0x7c153,4,11),(0x7c0ba,4,12),(0x3e035,5,5),(0x7c6ec,5,6),(0x7c94e,5,7),(0x7c6a7,5,8),(0x7c3bc,5,9),(0x7c8c1,5,10),(0x7c03c,5,11),(0x7c699,5,12),(0x3df32,6,6),(0x7c9dd,6,7),(0x7be65,6,8),(0x7c1ca,6,9),(0x7cc88,6,10),(0x7c518,6,11),(0x7c035,6,12),(0x3e0cb,7,7),(0x7ccdd,7,8),(0x7ca81,7,9),(0x7bdf7,7,10),(0x7c7be,7,11),(0x7cbba,7,12),(0x3ddf7,8,8),(0x7c5d5,8,9),(0x7cdac,8,10),(0x7c3e8,8,11),(0x7c029,8,12),(0x3e10a,9,9),(0x7c8a8,9,10),(0x7bea9,9,11),(0x7c6a8,9,12),(0x3ddca,10,10),(0x7ca95,10,11),(0x7ca97,10,12),(0x3e3a0,11,11),(0x7c684,11,12),(0x100d6f63,11,16),(0x1c5cdd80,11,31),(0x1788ce291,11,36),(0x7089f88,11,43),(0x232c6bee,11,50),(0x4bd2772,11,51),(0x3df6b,12,12),(0x22828e70,12,31),(0x34268be5f,12,35),(0x1fc112e2b,12,36),(0x2bcd3cd,12,43),(0x23a42649,12,52),(0x1923ceb3,12,54),(0xb12186c8,12,55),(0x351f0377,12,56),(0x1c1718,13,43),(0x947730,14,43),(0x14f91c4,15,43),(0x477968f,16,16),(0x75f4ee,16,17),(0x14480851,16,35),(0x738eb8,16,43),(0x118c772d,16,54),(0x160d2306,17,36),(0x110c806,18,43),(0x433cf1,22,43),(0x1af713,24,24),(0x23aab6,28,43),(0x11d9642e,31,45),(0xa947f55,31,53),(0xc67a21,32,45),(0x5ede4eee,34,54),(0x3976554,35,43),(0x117b53aa0,35,45),(0xd8fb9762,35,47),(0x79489bd1,35,53),(0x3cb37010,36,45),(0x12cec6784,36,47),(0x19ad147e2,36,53),(0x6972a5,37,43),(0x791ed,38,43),(26859,40,43),(0x308dbbe8,45,45),(0x858ae42,45,49),(0x3acf1704,45,52),(0x600681cf,45,56),(0x9bb5ea3b,47,56),(0x1287d28b,52,53),(0xc9d78e8,53,55),(0x1b0ae712,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xd6fc6,![3,-4,8,0,-2,-19,20,-22,-15,-18,40,0,15]),(0x81e46,![3,9,-40,1,-2,8,6,3,-12,10,7,-3,10]),(0x211269,![6,-33,5,3,-18,6,-17,20,-40,15,22,7,-34]),(0xa83f87,![2,0,2,0,-1,-1,-1,2,-2,1,-1,-2,4]),(0x35f71,![19,4,21,2,-12,-5,-7,23,-23,6,-13,-22,40]),(0x1be39e,![17,21,1,3,-4,-7,-9,9,-4,-9,1,40,2]),(0x28ae887,![1,1,3,0,0,-1,3,-4,-1,-2,2,3,0]),(0x9a478,![14,10,30,0,-4,-11,26,-40,-10,-22,22,34,-4]),(0x66fd7,![10,-1,-40,0,-12,-11,6,10,-8,10,20,22,-14]),(0xa25d7,![20,33,27,0,-25,-19,-35,40,-24,-30,38,-31,-17]),(0x84874,![10,14,-4,0,-5,-40,38,7,26,1,-8,-24,11])]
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
theorem conclusion : AffineWireTree.Solves t5543 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5543

namespace W113Vega13.C08.N5544
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5544
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5544.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x1f0da6cc77f3ad079a,0x1102100111100,[.raw 2 0x17df55f 16 0x1380136012d020c020302010c013202]⟩,⟨2,0x1d4d65a0f865422998,0x1100120111100,[.raw 2 0x17df55f 12 0x1360224020b020308013202]⟩,⟨2,0x200eab9d6bda3e488e,0x2101110000,[.raw 2 0x3fdd5ff 12 0x13102012f020c020b020308]⟩,⟨2,0x359267ce59be5df3f2,0x2101111000,[.raw 2 0x3fdd57f 12 0x131020304012f020c020b06]⟩,⟨2,0x313ffb51bea4e56c50,0x21011000011,[.raw 2 0x3f75ff5 23 0x132025035032b02210216021320111e10040f200e5513]⟩,⟨2,0x236708f0d6a8defff0,0x12011000011,[.raw 2 0x3df5ff5 16 0x1320201380136012d020c020302010c]⟩,⟨2,0x2ba130620c9466eb8,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13602240203060132020b04]⟩,⟨2,0x6fe16024b27111d42,0x1102100111110,[.raw 2 0x17df557 16 0x1380136012d020c020304010c013302]⟩,⟨2,0x275b656e761e3a81a4,0x10110201100,[.raw 2 0x3dd7f5f 23 0x13801360133012702240203020d012d0223020c020108]⟩,⟨2,0xac4a4df72d7f811ee,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x48da3dad8d2bd6da,0x1101201010011,[.raw 2 0x177ddf5 21 0x12d020c020106013801360133012702240203020d]⟩,⟨2,0x19acccc4ef3a20da38,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x2139a0ff960cb27288,0x1110210000111,[.raw 2 0x15f7fd5 23 0xf2f142d012b2824021410100a0e1e0c28110131020304]⟩,⟨2,0x402a5d7fbc3e4b234,0x1110210001111,[.raw 2 0x15f7f55 23 0xf2f142d012b081f02141010020e460c28032813013102]⟩,⟨2,0x1011d4b2ff6d960a94,0x110210001111,[.raw 2 0x35f7f55 33 0x5384b2f462d032b221f021d021a021802123c10020d018c03019b190131020c04]⟩,⟨2,0xeaa23f6265fbaf128,0x110101020011,[.raw 2 0x35ddff5 10 0x12e0224040136020304]⟩,⟨2,0x29c034a257dbad6c4c,0x1121001010011,[.raw 2 0x177ddf5 19 0x12e020c04013801360133012702240203020d]⟩,⟨2,0x1e3c2fa0cb82dec7a4,0x1001011210001,[.raw 2 0x1f75dfd 30 0x293330b2b012a322301821914176e115a10140f0a0e02f7150138020104]⟩,⟨2,0x50fdfef1ac42f84d4,0x1201011010011,[.raw 2 0x1f75df5 6 0x13702013802]⟩,⟨2,0x465d6dc01272407bc,0x1001010121100,[.raw 2 0x1f7775f 10 0x136020304012e022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5544.length) := [(0x8b86b07371117a02e8,1,13),(0xaf80167a17dbd7de68,1,16),(0x1f2c771b59e3e74254c,1,25),(0x9b50ae4b9c43664a20,1,30),(0x10bdc72e5249569ec54,1,32),(0x2f3caf0fd2b93c4ae,1,40),(0x494a1bf5cd746e0d70,3,13),(0xa428ccf877223019a8,3,15),(0x10d1191aa63a14671d8,3,16),(0x12b275fb6e69cab5800,3,17),(0x37af4c588268c042e0,3,18),(0xa84c45b152e49cc1d8,3,25),(0x2a0507475d4cf69c18,3,26),(0x172f24ea8ffba1988a,3,44),(0x149810a2d38672e5a5c,3,55),(0x249409170e13f1bea78,11,55),(0x38440e9d781c659cc8,12,14),(0x1ec5afda866ae278b58,12,25),(0x17896c1683b75f92118,12,35),(0xbe6a1e0ec53ecfae,12,43),(0x53dd86cbfaf6676a298,12,52),(0x12e55d1e74b8188ecac,12,54),(0x5adfda539d79ed218,13,43),(0x482d4f29ea89b75d88,14,14),(0xa5a61d6087a6bcc80,14,43),(0x27ce29cc12070fd534,14,55),(0x771f5944290bbcca88,16,16),(0x31584f69aad90ffc0,16,31),(0x1d50bb545b9111d1b2,16,43),(0xc9ec0d5cf35d40468,17,45),(0x30a630ea8e54890560,17,52),(0xd8322389868172b0e,18,43),(0x2492d66dc518cac050,24,25),(0x9802cce3eae37e490,24,26),(0xc9995cfb5b354be78,24,35),(0x66d1ecf74cbf4d929c,24,56),(0x954d3c02a5960ff5e8,25,47),(0x17144eb2d1e8a33888,26,26),(0xd3799ebccfd94a1530,30,56),(0x2ac38da872b4628338,31,53),(0x26098fd0d65c2b594,32,43),(0x2c82c76f030fd8fe6c,32,56),(0x21a8dabd10941f59f8,33,33),(0x2153a67c5d9c9174e0,33,36),(0x3a2a62b1369f6a9b6,35,43),(0xaf7cc240aeac8fb350,35,45),(0x27d517d42c35cf619e4,35,47),(0x70e418c4c4cd5e244,36,43),(0x1da09af4c8106519808,36,47),(0xb108bfaf709670f35c,36,53),(0x1b99421ac1bc5cc64d0,36,54),(0x2346f448716e4e9895c,36,56),(0xcf072706ac3b2a9a,40,43),(0xe000202a50b51e98,43,43),(0xb0b37287400d20db8,43,51),(0x173b4608759d41c333,43,55),(0x408e43d283c96fd97,43,56),(0xef53c2be6276933b75,44,45),(0x123b08d5946f0220027,45,49),(0x2b8bcdaa36fe108ea98,45,52),(0x14eeacb4527c62f884b,45,55),(0xe5e8be16e83ab1a875,45,56),(0x71de93751140bb1b7e,48,48),(0x18c6a31ec115502073e,48,50),(0x6760aa6927f8aecd5a,49,56),(0x42377b901267be88c8,51,51),(0x1e504670c6300e39fba,51,53),(0x226fd5c8a15bbc430,52,52),(0x171e0ed56ba6156e07e,52,53),(0x895830e97cee1b40e2,53,53),(0x967a9f2e9594825d62,53,56),(0x1e313db05fcc955a268,55,56)]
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
theorem conclusion : AffineWireTree.Solves t5544 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5544

namespace W113Vega13.C08.N5545
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5545
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5545.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 31 → CachedRows.Data := ![⟨2,0x2fd0148d224ff5a0cf149a,0x1002100111100,[.raw 2 0x1fdf55f 18 0x1370136012d020c020302010c0132020b04]⟩,⟨2,0x332a91c9c7d069bffd9ad8,0x2101111000,[.raw 2 0x3fdd57f 12 0x131020304012f020c020b06]⟩,⟨2,0x14813dee9fbb5c274c1e72,0x1002101110000,[.raw 2 0x1fdd5ff 12 0x131020c04012f020b020306]⟩,⟨2,0x88e7c97d2e3632362de04,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13602240203060132020b04]⟩,⟨2,0x741f326975fe4ee1168a4,0x1100120111100,[.raw 2 0x17df55f 12 0x1360224020b020308013202]⟩,⟨2,0x17417c81332ff191e43fd6,0x121011000011,[.raw 2 0x3775ff5 29 0x132020b04193741351934022b061804140a110610040f1a0e320c4b17]⟩,⟨2,0x323dd639aa90752ca78986,0x2100111100,[.raw 2 0x3fdf55f 16 0x1370136012d020302010a0130020b04]⟩,⟨2,0x191dfcc00c54b6d304d1aa,0x102100111100,[.raw 2 0x37df55f 16 0x1370136012d020b020302010c013002]⟩,⟨2,0x430952400db053c3ea598,0x1112011000011,[.raw 2 0x15f5ff5 16 0x130020b0401370136012d020302010a]⟩,⟨2,0x1d80fe41c9e14e5cadc5b2,0x1012011000011,[.raw 2 0x1df5ff5 16 0x1300201370136012d020b020302010c]⟩,⟨2,0x3d2bc08defe3ef09683214,0x10110201100,[.raw 2 0x3dd7f5f 41 0x5bc3705a3331b2b012a012832270a1f02981e0298180a1601fa10140f0baa19012d0223020c020108]⟩,⟨2,0x48ab7905c8fa93d317276,0x1101210000,[.raw 2 0x3f5ddff 27 0x13102032b642302200c1f021a0c160c122a10140e020d28036917]⟩,⟨2,0x26d1886ad3f25f58581006,0x120100111100,[.raw 2 0x37df55f 27 0x5370f35142f052e052c012b082008110a10020f1e0b2d17013002]⟩,⟨2,0x17de38d0e7585ecb23a2b2,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0xac008f19dfd64323be3c6,0x120100111110,[.raw 2 0x37df557 29 0x19371936192e192c012b0a210220021d021a1610320137170133020c04]⟩,⟨2,0x11f366759a3da12a7146d2,0x1000120111110,[.raw 2 0x1fdf557 14 0x136022402030201080133020b04]⟩,⟨2,0x732a7201f763341603d20,0x1120100111110,[.raw 2 0x17df557 29 0xa370a360f351934462e032b04210a1414113010020e280c5f19013302]⟩,⟨2,0x5d597e850ab254254bbae,0x20110101100,[.raw 2 0x3fd775f 37 0x5bc3705a3331b2b012a012832270a1f02981e0298180a1601fa10140f0baa19012e020c04]⟩,⟨2,0x17950512c433ca972d74c2,0x110121000001,[.raw 2 0x35ddffd 14 0x1330224020b0601360203020106]⟩,⟨2,0x1b963403c2cce842571b44,0x1121011010011,[.raw 2 0x1775df5 22 0x12902260a210a1f0a1a0a160a13420d01a511013702]⟩,⟨2,0x6ede14a0ac98c0a926230,0x110210001111,[.raw 2 0x35f7f55 30 0x2ac2f02ac2d0b2b01280a21781f0a1a01f01004a60304d8130131020c04]⟩,⟨2,0x32987dc2e5f4865c015770,0x1110210000111,[.raw 2 0x15f7fd5 23 0xf2f142d012b2824021410100a0e1e0c28110131020304]⟩,⟨2,0x891f1a6927207d50e9642,0x1000110121100,[.raw 2 0x1fd775f 10 0x1360224020306012e02]⟩,⟨2,0x2bb5d23619a17c04072c20,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0xc93ad46919ef6ab7f8bfc,0x110101021011,[.raw 2 0x35ddf75 10 0x12e0224020306013602]⟩,⟨2,0x4cb231506f3a39bca1c302,0x1001011210001,[.raw 2 0x1f75dfd 32 0x293330b2b012a322301821914176e115a10140f0a0e02f7150137020b020106]⟩,⟨2,0x62a7c3b1fcde6118660ec,0x1001011210011,[.raw 2 0x1f75df5 28 0x12901260a210a1e141a40190a170a150a130a0d01d2150137020b04]⟩,⟨2,0x359e64e5e62cabf45b4d1c,0x110210000111,[.raw 2 0x35f7fd5 14 0x12f0224020b060131020c020306]⟩,⟨2,0x14ea6849a7c4f4b1a924aa,0x121001010011,[.raw 2 0x377ddf5 31 0x12e024637143619344633012b081f0a180a1726100a0f020e01820c018c19]⟩,⟨2,0x17b509ccbbb1ca84f2fb5c,0x1121001010011,[.raw 2 0x177ddf5 37 0x12e020c0405bc3705a3331b2b012a012832270a1f02981e0298180a1601fa10140f0baa19]⟩,⟨2,0x3c3d8e6d6052a5d2c076a,0x10110001112,[.raw 2 0x3dd7f57 14 0x12f0224020306012d0223020c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5545.length) := [(0x1e44dbeff61f655e1e7e614,1,33),(0x30e87d209377e24501f146,1,38),(0xec721117a29c77a89b52d0,3,17),(0x3c6ea521d0b29c82d3af7c,3,26),(0x598817d4a2542ea50a5dc8,3,38),(0xb8ef2936f890092994c28,3,40),(0x238af9f8037dd0e75ba4b5c,11,30),(0xb223302825418387b4790,11,43),(0xbf97710f1930b8a339e1a8,12,24),(0x10483ab0a0a73bcb480868,12,52),(0x3f0143edc3a2a469ce7b2,13,43),(0x43c4e5993a897adb7b1a3c,14,16),(0xade19529a5875b30c03a8,14,25),(0xc14ca86085b92a067fe1e,14,43),(0xcc151cf0a996403d455da6,14,51),(0x89015002626a3ca84ff48c,16,16),(0x5024f5a2b983ef026e5d34,16,26),(0x1680a3c3a72bd832c8c252,16,43),(0x843d72f9722764ca5cd982,16,47),(0xfe0cfbc2597eeb71d2bfa,16,54),(0x19cd17c117fa7f675d78d0,17,17),(0xe187e367ec5a9c1881e4ac,17,45),(0x70557dd03e40346fdfd6ae,17,52),(0x1130ec2df45734c2662ab2,18,43),(0x49babc8bf077231b78936a,18,54),(0xee45b1ffa06941983626c,19,54),(0x1a76a650743ef3df2576d8,24,24),(0x3bb416b541c12f43408838,24,25),(0x2d1064d821b22fc1ac870,24,43),(0x2125eda1d96171b8aa013c,24,52),(0x252a83aad456928655bd1c0,24,55),(0x4f1f4d2a6ba25dcc65c70,25,26),(0xf5ea1c65435a966efd3e,25,43),(0x952c86d656be7182c81c34,25,47),(0x31bfc7208db7c40bec9be8,26,26),(0x6d89bc7cd4d60032b6d1a,26,43),(0x135844f4fc02537a02c080,30,45),(0x2268eaacee7896e9317054,30,47),(0x1603a14360e8ffceb93233c,30,55),(0xe332541dc3c01634cf85e,31,43),(0x1760383f5922670d6b8b4e4,31,55),(0x1123e7642b2e65d081e5254,32,45),(0x5088b756d73a0522849516,33,53),(0x19509fa5883b070da84b9e,36,47),(0x1835f9200ba00760159896,38,55),(0x1c57af9c73f664f55b4b1,40,43),(0x6850643e0a4d2f728426,43,43),(0x49d59c4dc32f89d4e9ca0,43,45),(0x56ae2694d7b25ea2c63f54,44,44),(0x10de85a3fec3dc092a16f2c,44,45),(0x9ac8272624617812025fa6,45,49),(0x176b5de77ad3c6b30cc2aff,45,52),(0x1836a53bb47867fb502930,48,48),(0x9d5337582301f4cdde69f,49,49),(0x126ce35ec976a93c6c06db2,49,55),(0x17de44385ebc4c0f16581c0,50,50),(0xe1035659f5b5a8a5ee66b7,51,51),(0x1851e3216c698190311446a,52,55),(0x250bdf6f050f41bd94d08cd,53,53),(0xcbadfb8101c2533822ec,54,55),(0x4d50cde3cd0f1a6299d385,55,55)]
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
theorem conclusion : AffineWireTree.Solves t5545 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5545

namespace W113Vega13.C08.N5548
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5548
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5548.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0xf6980c43e174e5bfc0,0x101001210001,[.raw 2 0x377ddfd 10 0x12d0223040127020c04]⟩,⟨2,0x7808849de77b6690544,0x1201110000,[.raw 2 0x3f7d5ff 27 0x131020534142f192d012b02210c1f021a021414106e0c28033717]⟩,⟨2,0x22d17dd35ab04e9a76a,0x1201111000,[.raw 2 0x3f7d57f 23 0x1310203040f2f142d012b2824021410100a0e1e0c2811]⟩,⟨2,0x1ec2732871d18e2ef38,0x1002101110000,[.raw 2 0x1fdd5ff 12 0x131020c04012f020b020306]⟩,⟨2,0x2953f2294983ba2880,0x1002101111000,[.raw 2 0x1fdd57f 12 0x131020c020306012f020b04]⟩,⟨2,0xfc532e987266b5ed58,0x1001201110000,[.raw 2 0x1f7d5ff 27 0x131020c040534142f192d012b02210c1f021a0214141028033715]⟩,⟨2,0x2825c4d77207162d3ec,0x1001101210000,[.raw 2 0x1f5ddff 21 0x131020c04053414230a220221041f021a02100f0f]⟩,⟨2,0x364e1edf8a100626c,0x12010000111,[.raw 2 0x3df7fd5 8 0x12f02012c020c04]⟩,⟨2,0x1bc58971feaa41d2a2a,0x12010001111,[.raw 2 0x3df7f55 12 0x12f0203040131020c020b06]⟩,⟨2,0x337b9166e7bae9d3fe4,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x46d5e009ba3c509fe32,0x1001020110000,[.raw 2 0x1f7f5ff 31 0x136020c04012a0129022802261e2101841f0a1e1e1a0a140a130a0e02ca17]⟩,⟨2,0x6c92b47e286691adfdc,0x1001010120000,[.raw 2 0x1f777ff 22 0x136020c04012902264c210a1f0a1a0a160a1301a50f]⟩,⟨2,0x5359b50d1e22ceff86,0x112010000011,[.raw 2 0x35f7ff5 14 0x1340201040131020c0203020208]⟩,⟨2,0x9b968e82d7b6ace01e,0x112010000101,[.raw 2 0x35f7fdd 14 0x1340202040131020c0203020108]⟩,⟨2,0x1984f26178ea30012e,0x112010001101,[.raw 2 0x35f7f5d 14 0x13402030202060131020c020106]⟩,⟨2,0x62f5fbc573be93f610,0x11021000001,[.raw 2 0x3d7dffd 25 0x1330214361435012b0421061f021a02130c1116100a012315]⟩,⟨2,0x38a9ba7eb04f2777e24,0x11021000011,[.raw 2 0x3d7dff5 25 0x1320241360535032b1a1f02171e112010020f020e6e0c4b15]⟩,⟨2,0x3ec65b1a65ee644f6d6,0x110210001111,[.raw 2 0x35f7f55 27 0x534142f192d012b02210c1f021a02141410280337150131020c04]⟩,⟨2,0x1aaf41761d184f9758,0x1002101111010,[.raw 2 0x1fdd577 14 0x131020c02030201080134020204]⟩,⟨2,0x6fbd50850d5bde80de6,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x32da6d9079e6175cc1a,0x1020110000,[.raw 2 0x3f7f5ff 17 0x136020121011f01170110010e050c050d]⟩,⟨2,0x14698ee354237340d0a,0x1020111000,[.raw 2 0x3f7f57f 25 0x1360203041935022a01aa2414210a170a100a0f2c0e018711]⟩,⟨2,0x29f9b7479c230fdc6e,0x1011021000011,[.raw 2 0x1d7dff5 29 0x1300201af36052c072b481f021e021b041a021346114410060f01b917]⟩,⟨2,0x32b0ea8d086d8280b80,0x110101020011,[.raw 2 0x35ddff5 14 0x12e0224040136020c0203020208]⟩,⟨2,0x1c1430a6ab644087eb8,0x110101021011,[.raw 2 0x35ddf75 14 0x12e02240203060136020c020206]⟩,⟨2,0x6158ff522d7be3f238,0x1110101021011,[.raw 2 0x15ddf75 14 0x12e0224020c0203080136020204]⟩,⟨2,0x11b07dea8205b10bd16,0x101001110002,[.raw 2 0x377d5ff 14 0x12d022304012f0224020c020308]⟩,⟨2,0x1429ee697874e19d0d0,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x76c214453300a861c6,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x33b6fd433968e5b8350,0x100120111100,[.raw 2 0x37df55f 29 0x1af36052c072b481f021e021b041a021346114410060f01b917013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5548.length) := [(0x116dd4cbb831eeac312,1,41),(0x6d45f3e31b563f9de0,1,42),(0x137a9541b00a09ed742,3,38),(0x12276f4a97d57bbc3b4,3,40),(0x1de4b7b2389f1b574f68,11,19),(0x6fc9763fd6f321b510,12,40),(0x17fac33fc7cae533d64,14,14),(0x1673855dbc21779ebd0,14,22),(0x769adf6f88f623cb11c,14,47),(0x27f2313601774f31418,15,35),(0x362572391bcf97d030,15,43),(0x1435c41b1949f5336d88,16,16),(0x1337552439269f580f8,16,30),(0x2559a0c0b64088f0230,16,31),(0x5a4ddd6ccdf1ccae898,16,32),(0x175ea0238c1a77991720,16,35),(0x3482b97bb4b58884fae,16,43),(0x8036a51c53c54c90924,17,17),(0x1556f2b8a3ecd8082e8,17,18),(0x14a26b8c663a21e09dc,17,35),(0xfa57c82b96941a2db2,17,43),(0x179c2f4e41af2c578e8,18,18),(0x7654995de016629e0a,18,43),(0x8564f563a9d0ab4a970,18,52),(0xec03188752657457236,18,54),(0x6aec4ac4ee5aa9d562,19,43),(0x4d50a11a1a774caec7c,20,32),(0x6c02686eab67710b3dc,20,35),(0x353cea23549ed8ade6c,22,32),(0x446530db1ad79b6d2c,22,33),(0x5fceacc150cefb6472,22,43),(0xebdeed3d3c54fcc20c8,22,53),(0x9469fee69a2095c5c7c,24,35),(0x22cb6efd486a45f39380,24,54),(0x724529b65bfaab90f26,25,47),(0x32e5ecc95d2c549ba2c4,26,35),(0x389898475932450667c,26,54),(0x518f47101f86d4b290,27,35),(0x20db8cfb6f1b44657c,28,43),(0x2b6b0e747fb12b8247c,29,33),(0x40cb365763cbe7801e60,29,35),(0x19c03c670b536f05f546,29,49),(0x41ba393260b046352dc,30,47),(0x35c90e173a4c3a921aa,30,52),(0xfdef2aa4f44485f3d38,31,52),(0x501bf62103533a6c60,32,43),(0x4037008f187f1f1eae2,32,47),(0x40916f3f0a5439512bc,33,33),(0xefcabdf27e02080e1c,33,46),(0x686ba40a3e2d25f74794,35,52),(0x6e2798f5b5d2115d44,36,40),(0x774bcbbb646c16e20,36,42),(0x7e5ea730b59eb990ac,38,49),(0x4f7ba6d54a1fdd98a6,42,54),(0x1e3263bd520254d7e9,43,43),(0x1e6e8ff62ee7eab0b53,43,46),(0x20ac33433fabbad5d7a,43,52),(0x58d25acf4a2069985c,43,54),(0xac2e9811c25e4af545c,46,46),(0xac9d43b8de4ebabfd0,48,48),(0x3c750d692aae20e3c12,49,54),(0x8d7d7cb25efdac90036,51,51)]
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
theorem conclusion : AffineWireTree.Solves t5548 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5548

namespace W113Vega13.C08.N5551
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5551
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5551.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x16b77179b8375cf613f00,0x1112010000111,[.raw 2 0x15f7fd5 27 0x1934192f012b021d021a0a110c100c0e320c280137150131020304]⟩,⟨2,0x7b722a6abe4333106a3e8,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x3d9b3b610f7f23211b3a8,0x110210001111,[.raw 2 0x35f7f55 27 0x534142f192d012b02210c1f021a02141410280337150131020c04]⟩,⟨2,0x1f23a93c8da363cd23ac0,0x1002101111000,[.raw 2 0x1fdd57f 12 0x131020c020306012f020b04]⟩,⟨2,0xb509a1b95fec8af7e7c50,0x21011000001,[.raw 2 0x3f75ffd 27 0x133020f380f310f2f052e012b0220021408111010280c0a011917]⟩,⟨2,0xc013c113b8b3a2f751590,0x1102110000,[.raw 2 0x3f5f5ff 10 0x131020137020c020206]⟩,⟨2,0x2a9fd5b701986035d6390,0x2101110000,[.raw 2 0x3fdd5ff 25 0x131020538053605350a340a2f021a041104100a0c0a030f15]⟩,⟨2,0x38d50e8efd7207d9ec2d8,0x112010000011,[.raw 2 0x35f7ff5 14 0x1340201040131020c0203020208]⟩,⟨2,0xbcee908c7c03fef5fd718,0x110021001011,[.raw 2 0x35fdf75 26 0x1370201fa310b2b012a0a200a1d0a190182186e106e0e02ac13]⟩,⟨2,0x1878c07391e652a311958,0x1110010201111,[.raw 2 0x15f7f55 27 0x3237042b012a32230620061a141606120e112e10100e7317013102]⟩,⟨2,0x48a8ba554effc98cbcd90,0x21010000111,[.raw 2 0x3f77fd5 33 0x12f0201e13819371934193301fa31012b06285a200a180a12641007b60c03a919]⟩,⟨2,0x70151dbad6937390417a0,0x120101111000,[.raw 2 0x37dd57f 34 0x1e13819371934193301fa31012b06285a200a180a126410640c03a919012f020c04]⟩,⟨2,0x23fde56b4f3c643df36c0,0x1120101111000,[.raw 2 0x17dd57f 33 0x1e13819371934193301fa31012b06285a200a180a12641007b60c03a919012f02]⟩,⟨2,0x1cbf7011ff1435e3d8d8,0x1002101110000,[.raw 2 0x1fdd5ff 25 0x131020c040538053705340f2f052d021a041104100a030f13]⟩,⟨2,0x36d8702fa146c917d19f8,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x52f3b537c1410ea434448,0x110210001101,[.raw 2 0x35f7f5d 16 0x134022402030202080131020c020106]⟩,⟨2,0x65cf2fc260d3e251468b8,0x1001021010011,[.raw 2 0x1f7ddf5 23 0x135020a3405270a240a230220021f0218021102100f13]⟩,⟨2,0xf0da3a19ee6b7296159c8,0x121001010001,[.raw 2 0x377ddfd 29 0x28382d3405332831142f0a2e012b0a200a11080e5a0c4b170127020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5551.length) := [(0xb928c5266a40e991bf3d0,1,14),(0xc381055372613f0447b80,1,30),(0x80ccfe32dc272f364f5f0,1,32),(0x17970e4a31e0afd0e02650,3,24),(0x1f3995390f4742392db0b0,12,18),(0x30957ab5c42f5d64a748a0,12,54),(0x340d9f2c78f325a006fd8,13,43),(0x63b332e98377384850e20,14,14),(0x45a08e26ee67b1db701880,14,45),(0x2c5e4fe274e1cc8d5d28d0,14,47),(0x1d1d44439ab906df5b76c8,14,54),(0x4eaf3464a0d08b7a7d38f0,14,56),(0x11cb1753d2dfec2e85ede0,16,16),(0x3523f27b5b658e11baae60,16,35),(0x36288c73fd929a4970bc00,16,36),(0x487aa96c5a212450fe600,16,43),(0x3d6f38c1e5f0e0f8a30230,16,54),(0x257593d48bc73c2f6ec7f8,16,55),(0x2a04215b3a43ea869af80,17,17),(0x1a8b2a09246654987ae180,17,45),(0x12b55f7b4151317bdff5c0,17,53),(0x545f71f2b0b6be8490e008,17,56),(0x2885f0abaddab24bb5a10,18,43),(0x13991ba232fe7b337626c8,18,49),(0x153d102d70eea3f0d6ab90,18,52),(0x22424bb991ad17efe7f1d0,19,35),(0x328fd5fb8cbd0c8e0960,19,36),(0x12d058a58ed47e68144698,19,49),(0x416a02843c3c7a5723240,20,35),(0x140797dbceaaefb45fa80,20,36),(0x1c635ef9a223de191641e,21,49),(0x1a5fe9a7d727329adf1d90,22,49),(0x24d9dac9f892450d6d83e8,22,52),(0x42e126cc1fbbe75a11588,22,53),(0x53e37b21dfa274982f7c0,24,24),(0x1280dc7055ea6a3ce9c70,24,26),(0xc53cfe9a3e885506518e8,24,47),(0x187b768bf286ed268f7eb0,24,51),(0xd2f39db695c92b0ed5760,24,55),(0x8bc3b9fc83c87bab5e78,26,43),(0x50ee92c684a64017a4658,26,52),(0x915511dff2b9d7b2cc150,26,53),(0xda2e05cd1df42b400420,28,43),(0x310bcd25f3ac501182af60,29,35),(0x30730d7b201f2114ceb940,29,36),(0x130041af8e9232fcdf7d8,29,43),(0x2d61948b5c7ee55a4f736e,29,49),(0x39dc42ccf5872ba1f2c640,29,55),(0x1a519a34c98a78776f328,30,43),(0x43981997d81cceea0e58,31,43),(0x83c95c4612b4569dc1b06,31,49),(0x12c20c4e848e833349f108,31,52),(0xbfad3df08512d84735c20,31,56),(0xf99fe07a428f6da19af8,32,56),(0x15b0cb506b010a9b70acd0,33,36),(0x10f2c7510c36b15101bf0,33,43),(0x16f827b2968950f7075f7a,33,49),(0x18736787da780ef2ffdd8,36,42),(0x3b7ebbdacd103f7795d528,36,54),(0xa450155f12e7a9eac6c8,38,56),(0x98b3a88d022db7544f4d,42,49),(0x4f5654215187c15fcdb8,43,43),(0x1ed99db438e7ba41ccaf4,43,44),(0xbd139ec1a57d58576618,43,55),(0x53153f30cbe71d3ac8c48,45,45),(0x87a5711da23b2f75eb7ec,47,51),(0x2f5f18c4746224e2c3fae8,47,53),(0x24757978f730406bb10a6c,48,53),(0x8b3a595151070df035d65,49,50),(0x8a8f757a33ab2cf6b901c,51,56),(0x47655759e9ea094377a00,52,54),(0x3f813a5a74754b92e391f4,52,55),(0x41248cb14c7e775141c4e0,53,54),(0x58eb68409d0d31ed1401e8,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t5551 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5551

namespace W113Vega13.C08.N5552
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5552
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5552.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,59625,0x112010000011,[.raw 2 0x35f7ff5 14 0x1340201040131020c0203020208]⟩,⟨2,61367,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,82515,0x2101111000,[.raw 2 0x3fdd57f 27 0x1310203041934192f012b021d021a0a110c100c0e320c28013715]⟩,⟨2,24987,0x1002101111000,[.raw 2 0x1fdd57f 12 0x131020c020306012f020b04]⟩,⟨2,33242,0x1102110000,[.raw 2 0x3f5f5ff 10 0x131020137020c020206]⟩,⟨2,85961,0x110012001111,[.raw 2 0x35f7f55 10 0x1370202040131020c04]⟩,⟨2,45596,0x1110012001111,[.raw 2 0x15f7f55 10 0x137020c020206013102]⟩,⟨2,461,0x1201110000,[.raw 2 0x3f7d5ff 29 0x13102053728360f351434052f052d012b041f021d021a0a1814103719]⟩,⟨2,0x1a3b6,0x2101110000,[.raw 2 0x3fdd5ff 25 0x131020a34052f0221021a02110210020e140c14030a010f15]⟩,⟨2,43563,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,23867,0x1110010201111,[.raw 2 0x15f7f55 27 0x3237042b012a32230620061a141606120e112e10100e7317013102]⟩,⟨2,28237,0x1110210001111,[.raw 2 0x15f7f55 29 0x53728360f351434052f052d012b041f021d021a0a1814103719013102]⟩,⟨2,14350,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,29578,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x1dc63,0x112001010011,[.raw 2 0x35fddf5 8 0x12e020138020304]⟩,⟨2,0x28ace,0x1001021010011,[.raw 2 0x1f7ddf5 21 0x135020538053705340a220420021f021802100f11]⟩,⟨2,50074,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,20570,0x1120101111000,[.raw 2 0x17dd57f 33 0x2ac377d3404d83101af2e0c2b022801be2001be1010e60c04d803058a15012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5552.length) := [(971,0,0),(3244,0,1),(3372,0,2),(2215,0,3),(1923,0,4),(2494,0,5),(2107,0,6),(2162,0,7),(2371,0,8),(2107,0,9),(2569,0,10),(2352,0,11),(1876,0,12),(1134,1,1),(0x214dfc,1,2),(1751,1,3),(3183,1,4),(2304,1,5),(2487,1,6),(1672,1,7),(2352,1,8),(2460,1,9),(2549,1,10),(2928,1,11),(2438,1,12),(0x10c570,1,14),(0x8d528,1,17),(0xd12ccc,1,35),(0x986c55,1,36),(0x125ba5,1,49),(0x1685cd,1,51),(0xdc011,1,53),(0x14b7f9,1,54),(0x121847,1,56),(1647,2,2),(845,2,3),(3171,2,4),(1305,2,5),(3237,2,6),(2228,2,7),(1822,2,8),(2907,2,9),(2713,2,10),(2018,2,11),(2037,2,12),(2530,3,3),(3016,3,4),(2494,3,5),(2852,3,6),(3339,3,7),(2387,3,8),(2898,3,9),(984,3,10),(2345,3,11),(4013,3,12),(0x155c6a,3,53),(1227,4,4),(2138,4,5),(2920,4,6),(2177,4,7),(2007,4,8),(2470,4,9),(2044,4,10),(2747,4,11),(2855,4,12),(1430,5,5),(2195,5,6),(2597,5,7),(2962,5,8),(2329,5,9),(2535,5,10),(2692,5,11),(3209,5,12),(1861,6,6),(2211,6,7),(2036,6,8),(2660,6,9),(2380,6,10),(2789,6,11),(2854,6,12),(17627,6,43),(1979,7,7),(2678,7,8),(2157,7,9),(1989,7,10),(844,7,11),(2340,7,12),(1493,8,8),(2156,8,9),(2696,8,10),(2401,8,11),(2562,8,12),(1723,9,9),(2400,9,10),(3237,9,11),(2084,9,12),(1653,10,10),(2695,10,11),(2009,10,12),(2390,11,11),(2805,11,12),(0xa53ba,11,47),(1490,12,12),(0x11f9ef,12,14),(0xfcc2d,12,17),(0x3301e0,12,35),(21268,12,43),(0x1cbbed,12,45),(0x29e100,12,49),(0x15484e,12,53),(22157,13,43),(0x414f7,13,55),(28919,14,43),(20443,14,46),(3038,14,48),(0x241a5,14,49),(0x64b1f,14,55),(10981,15,43),(34002,16,35),(0x55b5e,16,47),(0x4e2b3,16,54),(0x719c6,16,55),(32559,16,56),(9457,17,43),(0x586c0,17,55),(27628,18,43),(5989,19,43),(0x8c1a5,24,35),(1380,25,43),(37292,29,55),(7669,32,43),(0x81715,32,47),(0x380f2,32,54),(91401,32,55),(46299,32,56),(76714,33,53),(0x9d42f,33,55),(0x4f135,35,36),(31863,35,43),(0x4331ca,35,52),(60411,36,43),(0x33853,36,47),(1109,40,43),(0x235b4,45,46),(0x1c8524,45,49),(85115,46,55),(0xf000f,47,52),(0x27ec08,47,53),(0x734c5,48,53),(0x14bb46,49,49),(0x3bd65,49,54),(0x1b9064,49,55),(63913,52,52),(0x158bd5,52,54),(0x108433,52,55),(0xbdc84,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1015,![6,1,-40,3,-13,20,-36,-3,18,-4,1,13,0]),(109,![4,3,6,-40,-15,10,1,8,12,-34,22,-27,0]),(90255,![0,2,0,-3,0,0,1,-4,0,1,2,4,0]),(1482,![4,16,5,-30,3,0,8,-38,-1,7,17,40,0]),(864,![1,0,-35,-5,-16,22,-33,18,34,-40,12,-26,2]),(1503,![4,-1,24,-40,-19,-12,-15,5,1,12,20,-11,-34]),(336,![13,-8,-32,-36,-14,-24,13,7,4,19,6,9,40])]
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
theorem conclusion : AffineWireTree.Solves t5552 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5552

namespace W113Vega13.C08.N5553
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5553
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5553.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xa087c2e1d7a5c5aa18,0x12011000011,[.raw 2 0x3df5ff5 23 0x1320219371934012b021d021a16110c10320328013713]⟩,⟨2,0x77988866d3385886d54,0x21011000011,[.raw 2 0x3f75ff5 25 0x132020f370a340a2e012b0c20021402110c103c0c1e032815]⟩,⟨2,0x8d87f710f99dec25fc0,0x1201110000,[.raw 2 0x3f7d5ff 25 0x1310228360f351934012b061f021d021a0a1812100a013715]⟩,⟨2,0x2b60b6e402dfae63cd8,0x1101210000,[.raw 2 0x3f5ddff 27 0x13102032b642302200c1f021a0c160c122a10140e020d28036917]⟩,⟨2,0x16d0ce1d9b5fab2174,0x1001201110000,[.raw 2 0x1f7d5ff 27 0x131020c040534142f192d012b02210c1f021a0214141028033715]⟩,⟨2,0x111597e07860efed104,0x1001201111000,[.raw 2 0x1f7d57f 14 0x131020c020306012f0224020b06]⟩,⟨2,0x1e2b51690002e566c74,0x1112010001111,[.raw 2 0x15f7f55 25 0xa34052f0221021a02110210020e140c14030a010f15013102]⟩,⟨2,0x18919e1644f8f52ecac,0x1021011000011,[.raw 2 0x1f75ff5 25 0x1300214370f34052f052e052c012b10200c10280314012d15]⟩,⟨2,0x5d47e5828067d30b68,0x1102100111100,[.raw 2 0x17df55f 23 0x19371934012b021d021a16110c10320328013713013202]⟩,⟨2,0xc41eb0b00b30dd6768,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1370203040132020b04]⟩,⟨2,0x9c755969a1203a2564,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x14bdc0da46d3747714,0x1002101110000,[.raw 2 0x1fdd5ff 12 0x131020c04012f020b020306]⟩,⟨2,0xba01e21df01b6bf5b8,0x1002101111000,[.raw 2 0x1fdd57f 12 0x131020c020306012f020b04]⟩,⟨2,0x78a60926c7604cfa24,0x1001200111110,[.raw 2 0x1f7f557 14 0x137020302010601340224020606]⟩,⟨2,0xbfd73786db70516dcc,0x110210000111,[.raw 2 0x35f7fd5 14 0x12f0224020b060131020c020306]⟩,⟨2,0x32989758aa98409cc64,0x1001021010011,[.raw 2 0x1f7ddf5 23 0x135020a3405270a240a230220021f0218021102100f13]⟩,⟨2,0x1e5616cdf68acd51160,0x1001011020011,[.raw 2 0x1f75ff5 25 0x1350214370f34052f052e052c012b10200c10280314012d15]⟩,⟨2,0x103e41797a430c468c,0x110211000001,[.raw 2 0x35f5ffd 14 0x134022402060601370203020106]⟩,⟨2,0x196a503b46b3f081a5c,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x5eaf192ba49a781bbc,0x120100111100,[.raw 2 0x37df55f 25 0x14370f34052f052e052c012b10200c10280314012d15013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5553.length) := [(0x1cf8fd777325cd681618,1,14),(0xeca42c2e144a064ab78,1,17),(0xe92132f010b48be2ff8,1,18),(0x8d33035f83f9a1c17040,1,25),(0x374dc86770c446e6c028,1,31),(0x2a4cc489d315a1206c60,1,32),(0x7eeed23d6db9d8af78,1,38),(0x22a9ed7f125f7c6fd5c,1,51),(0xef6da42d74e489c7260,3,15),(0x52ffb35881658caf0600,3,25),(0x654549da9492847948,3,38),(0x6cc1e78633b8f58c04,3,40),(0xbf000a839333acecb38,11,54),(0xa6ee019bbbf36713418,12,14),(0x766b199cecfcf4524d8,12,17),(0x4498f74c553e2608338,12,18),(0x9a7ff52f78c4ecd368,14,14),(0x11627431e5814ffa4ea,14,43),(0x693a071590af81545c,15,43),(0xf42bedf7ab00aa19378,16,16),(0x4b7d224c4123456d840,16,22),(0xae5e37f388b6ea7cc60,16,35),(0x245816cffe421889a470,16,36),(0x3021a469138df06c084,16,43),(0x5b0fd5950ab32d76a28,16,52),(0x8ef951af6536627d28,17,17),(0xc7560a46e52b6b3cc18,17,35),(0xe285c64f9d813a21e8,17,54),(0x63819753af18430cfa,18,43),(0x6afe59312c6c8f2ddb8,20,35),(0x70743bd7d867228908,23,43),(0xbc6b87955026d60bf8,24,24),(0x1be9b07e0e6b4ea47d0,24,35),(0x2703a8c2bdabd0444d8,24,47),(0x99e3dada2e3c5c29aa,25,43),(0x203d3429e6769b234034,25,52),(0x28e2500b985e15dbd770,25,55),(0x75ca9d650d881974a80,26,35),(0x5e6690c4d0977dbbc38,26,52),(0xff84372bd70874b7d78,29,35),(0xb88e3273d223889e8c,29,49),(0x3ff0745844a878ba808,29,51),(0x19fa81a8e3a9f15a27c,30,47),(0xf049a1879fa404ff6a8,30,52),(0x99af91c7fb5b6cfbbb0,30,55),(0xb22735a084f10d3d3a,32,43),(0x11c5cdd0e660be8fcac,32,47),(0x6d82111bf7adb6b4d20,32,54),(0x1b8b8527c1e678a7098,33,33),(0x32ba94011a3edb61ba0,34,52),(0x2f2c08921ef1989c8440,35,52),(0xcb3a551adea3ad60234,35,54),(0xa9eef9c1b0d0ffaac64,35,55),(0x2b269c56c1a337175210,36,36),(0x61d4d3a64638aabf02,36,43),(0xa48d74ea917453249,40,43),(0x4230071abbc6867fd,42,43),(0x74cd34faafbc2e667e,42,52),(0x23c441e854eeb17597,43,43),(0x7f573f3edbe19e88f3,43,51),(0x3f313c27689a838688,43,54),(0xcac7e3f853f74316d66,45,45),(0x62c86f45cab4862bc10,46,50),(0x1e8e6326ff486d27bd20,48,53),(0xf638a82ee868ab9e3c4,49,49),(0x824907b8d55ac548cc0,49,50),(0x464d23557e99870c8f4,49,53),(0x3de4a188132b4b2b482,50,50),(0x898906fa96a61d5d232,52,52),(0x8c530ee6309adfff224,53,54),(0x7963011f0e6fa6ad4f0,53,55)]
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
theorem conclusion : AffineWireTree.Solves t5553 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5553

namespace W113Vega13.C08.N5554
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5554
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5554.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x24e28,0x1102100111100,[.raw 2 0x17df55f 23 0xf351434012b06180214121102101e0c46012813013202]⟩,⟨2,81260,0x12011000011,[.raw 2 0x3df5ff5 23 0x132020f351434012b06180214121102101e0c46012813]⟩,⟨2,41450,0x21011000011,[.raw 2 0x3f75ff5 25 0x132021435142e012b08200618021402110810020f500c2d15]⟩,⟨2,0x23a08,0x1021011000011,[.raw 2 0x1f75ff5 23 0x130021e35192e012b0c20021d021a0a180a10020f3c13]⟩,⟨2,32665,0x120100111100,[.raw 2 0x37df55f 23 0x1e35192e012b0c20021d021a0a180a10020f3c13013002]⟩,⟨2,42330,0x1120100111100,[.raw 2 0x17df55f 25 0x1435142e012b08200618021402110810020f500c2d15013202]⟩,⟨2,87832,0x2101111000,[.raw 2 0x3fdd57f 27 0x1310203041934192f012b021d021a0a110c100c0e320c28013715]⟩,⟨2,33192,0x110210001101,[.raw 2 0x35f7f5d 39 0x5ee3505d534202b02280a2104d81f02b6180a140a1214101e0e0ac60c0bf5190131020c020106]⟩,⟨2,0x27805,0x110210001111,[.raw 2 0x35f7f55 27 0x534142f192d012b02210c1f021a02141410280337150131020c04]⟩,⟨2,70613,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,2485,0x1001201111000,[.raw 2 0x1f7d57f 14 0x131020c020306012f0224020b06]⟩,⟨2,48357,0x1001201111010,[.raw 2 0x1f7d577 16 0x131020c020302010801340224020206]⟩,⟨2,21856,0x1001011210001,[.raw 2 0x1f75dfd 30 0x293330b2b012a322301821914176e115a10140f0a0e02f7150135020104]⟩,⟨2,79155,0x1021011010011,[.raw 2 0x1f75df5 23 0x3230012b02210a2002190a1802140c0d28013713013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5554.length) := [(364,0,0),(3319,0,1),(3309,0,2),(2514,0,3),(251,0,4),(2310,0,5),(2685,0,6),(2599,0,7),(2371,0,8),(2373,0,9),(2836,0,10),(2520,0,11),(2339,0,12),(869,1,1),(1800,1,2),(2046,1,3),(3370,1,4),(2023,1,5),(1998,1,6),(1991,1,7),(2032,1,8),(2008,1,9),(2004,1,10),(2040,1,11),(0x144b66,1,12),(0x82cde,1,13),(0x88c82,1,15),(0x126c5a,1,16),(0x10dfad,1,25),(0x22ac4d,1,31),(0x246532,1,35),(13237,1,40),(0xae08f,1,48),(0x904ba,1,51),(1333,2,2),(1970,2,3),(3475,2,4),(1842,2,5),(2145,2,6),(1734,2,7),(2432,2,8),(1761,2,9),(1745,2,10),(2151,2,11),(1727,2,12),(1106,3,3),(2521,3,4),(2218,3,5),(2291,3,6),(2208,3,7),(2201,3,8),(2273,3,9),(2269,3,10),(0x219928,3,11),(2241,3,12),(0xc3403,3,13),(80203,3,14),(0xd7314,3,16),(0x120a27,3,17),(0x213d5c,3,24),(0x58489,3,25),(0xe5551,3,30),(3549,3,32),(0x42b836,3,36),(98887,3,43),(296,4,4),(2787,4,5),(2427,4,6),(2527,4,7),(2841,4,8),(2594,4,9),(2007,4,10),(2827,4,11),(2541,4,12),(1265,5,5),(2236,5,6),(2126,5,7),(2305,5,8),(2472,5,9),(1870,5,10),(2148,5,11),(2382,5,12),(1320,6,6),(1815,6,7),(2074,6,8),(2304,6,9),(1989,6,10),(2925,6,11),(2281,6,12),(0xa1400,6,52),(1364,7,7),(2035,7,8),(2128,7,9),(2815,7,10),(1293,7,11),(2296,7,12),(0x14a4a0,7,47),(0x153eb4,7,53),(1381,8,8),(2139,8,9),(1670,8,10),(2776,8,11),(2150,8,12),(1311,9,9),(1868,9,10),(2536,9,11),(2496,9,12),(1778,10,10),(1086,10,11),(2240,10,12),(2372,11,11),(1932,11,12),(25990,11,24),(1176,12,12),(0x16df55,12,25),(16732,13,43),(55443,13,49),(51480,13,52),(71669,16,24),(7558,16,31),(30604,16,43),(27460,17,24),(7181,18,43),(88728,24,25),(10533,24,26),(0x92cd9,24,35),(0x14768b,24,36),(0x534ea,24,52),(91316,25,29),(1989,25,43),(34583,25,45),(0xb2ebf,25,47),(17575,25,49),(0x1a75b,25,52),(0x3afed,25,53),(0x46c62,30,36),(24029,30,45),(16799,30,47),(0x30e31,30,52),(0xe1142,30,53),(21468,31,43),(0x821a6,31,52),(0xa3733,32,36),(12760,33,43),(0xca50b,35,36),(0x236e0,35,43),(0x2a573,36,39),(0x1f6f8,36,43),(66891,36,44),(10611,36,47),(5364,36,49),(0xa3a32,36,52),(0x3afe2,36,53),(2148,40,43),(280,43,43),(59867,43,44),(41834,43,52),(0x24df1,50,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(740,![3,0,-21,0,-13,-7,-31,36,-11,-11,40,-38,5]),(1143,![15,0,40,0,-6,-5,-38,9,-3,-23,-4,29,30]),(0x2a916,![2,0,-1,0,-3,0,-4,4,-3,-1,3,-2,1]),(862,![8,0,40,0,-3,-17,-22,8,19,-23,-2,24,-8]),(1008,![3,0,12,0,-8,-3,1,6,-9,-8,20,-40,0]),(932,![13,0,23,2,-11,-11,-40,25,5,-22,4,18,4]),(1360,![8,0,-14,1,-2,-6,-13,22,-37,40,-5,-2,32]),(1129,![31,0,-13,1,-31,-30,33,-11,-31,-10,40,35,-14])]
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
theorem conclusion : AffineWireTree.Solves t5554 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5554

namespace W113Vega13.C08.N5558
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5558
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5558.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1b36d86fd2e307dbed2,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x1815112ea975ea20802,0x1201110000,[.raw 2 0x3f7d5ff 23 0x131020f2f142d012b081f02141010020e460c28032813]⟩,⟨2,0x8a6586707491aa17268,0x1101001010021,[.raw 2 0x177ddfd 6 0x13602012702]⟩,⟨2,0x5c427c19dc50d522a10,0x11011000021,[.raw 2 0x3d75ffd 6 0x13202013302]⟩,⟨2,0x21c1f19f28a5dc8901b,0x1112010000111,[.raw 2 0x15f7fd5 12 0x12f020c020b060131020304]⟩,⟨2,0x1c771e1a7e46b005613,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x1534fc94a920bbad8da,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x2aca047cf46a0758dfa,0x1101210000,[.raw 2 0x3f5ddff 36 0x131024b36212b032808cc231e20018c1f1e1a018c166e1203d61001dc0e039003099719]⟩,⟨2,0xa4cc8ccee39845f0d5,0x1112010001111,[.raw 2 0x15f7f55 12 0x12f020c020b020308013102]⟩,⟨2,0x2b4cc58b25b91efa99a,0x1101001020011,[.raw 2 0x177dff5 11 0x13602012b192701261907]⟩,⟨2,0x15cb8694ed5ec40aafc,0x1201111000,[.raw 2 0x3f7d57f 23 0x1310203040f2f142d012b2824021410100a0e1e0c2811]⟩,⟨2,0x158a07dec6d20cf8644,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x2f2e8609d069f9023a2,0x1100100111120,[.raw 2 0x17df55f 6 0x13302013202]⟩,⟨2,0xb3f0c41ed24e7c7df3,0x1012010001111,[.raw 2 0x1df7f55 12 0x12f020c0203060131020b04]⟩,⟨2,0x3505ab0c9f417be6d18,0x110210000111,[.raw 2 0x35f7fd5 14 0x12f0224020b060131020c020306]⟩,⟨2,0x129f20bdff0b84fb0ee,0x1110210000111,[.raw 2 0x15f7fd5 23 0xf2f142d012b2824021410100a0e1e0c28110131020304]⟩,⟨2,0xbb7a5d0e4ac9344eb8,0x1101211000,[.raw 2 0x3f5dd7f 35 0x131020304492b242a012901280dd62314200a1e141a0a160a1305da1002fc0e0ea119]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5558.length) := [(0x3460760e7d416831c78,2,38),(0xbcb2e0d760e6f496dc,3,40),(0x449f00e7ad4cc1080c,3,42),(0x20134d5867f237521ab0,11,30),(0x360aed753462aba1b4,11,43),(0x3b69e764b05501d324b0,12,20),(0x10f399be88dffb914f7c,12,24),(0xf40a90e4d68cecf0e0,13,14),(0xf217009191e2fa4938,13,17),(0x8faff1419bdc902c26,13,43),(0x4b12846cc7ed1177726,13,54),(0x588d593f5e2c1b7b9c,14,14),(0x5cc286e872bafb69c50,14,16),(0x169f7567573e0bc27f8,14,32),(0x25cc251801189773ffc,14,33),(0x16061d651e78862c874,14,43),(0x276a5772723e85eded6,14,46),(0xc19f92cfcb9f85cf2b0,14,47),(0x3d7bcaaa0dec363c308,14,52),(0x89db1faa9e82d6ed9fa,14,53),(0x26e1bd76595821ced2e,14,54),(0xdcebf766b657a72ea4,15,43),(0xf3d2f628c32be21c43c,16,16),(0x286d98d8c27537e4a4,16,17),(0x38f1045f10b0c9bfaf0,16,21),(0x3ffa59a7bd39cb408f0,16,26),(0xe92eddf1ea5281cf764,16,31),(0x222ab6bf1e48a5ee7d10,16,35),(0x2f6a3141bcf28c376a2,16,43),(0x23a686cc79a90837120,17,25),(0xc7bcee0f86b259cfa8e,17,51),(0x4f7966b38e12a799176,17,52),(0xcebe3428ae5331941c,17,53),(0xe4ecd028bf8e83df9c,18,43),(0x6b5737f6211374a5ad4,18,49),(0x6abd05990a30dae025a,18,52),(0x7eefce3b8fd877aa9f8,19,54),(0x23f7d1ebde2b484e11c,20,24),(0x14e034f4abe37fecdce,21,47),(0x5525ce3744a986f7bf8,22,35),(0x2acf3e3fc20f0929e8,24,32),(0x94fd72b63d01af9af66,24,48),(0x237ce069380507d5cb8,24,49),(0x1776cc95ab9f0433d486,25,47),(0x4066a8ceaccbb694794,25,54),(0x24fe883cf281ebbd978,26,35),(0xd55bd043e8065f397e,26,43),(0x173678898538e8e7360,27,35),(0x80543cfacfb82ec88bc,28,35),(0x8fb55243e2e9c2d934,29,31),(0x1749b2fd64ee7f1bd6d4,29,35),(0x199f7815b141942c6924,29,36),(0x126f31912da56155fa5a,30,45),(0x127ee4f4962e800a6e0,31,31),(0x13623b91e98fc00a10,31,32),(0x1097de9883855465a,31,43),(0xb5877cbebefba1971e2,31,46),(0xb871b9c4742f86cabd4,31,47),(0x14c73065cadac88a964,32,33),(0x2ee75449526362a9f8,32,38),(0x2d41974484d09bebeb6,32,52),(0x79c1f4867b0909741a,33,43),(0x5c6e853cb8b664d2216,33,54),(0x3c282d9ee29b3b76d6,35,40),(0xb76e6cdf46388daa68,35,41),(0x1465df139639b56af80,36,40),(0x3385ae566c621e3426,36,41),(0xf53e072746166c1baa,36,42),(0x4972600dfe868f2ce,38,51),(0x1b8537948837cc4a4b,40,43),(0x22eb28ea73ec9a5fa7,41,54),(0xcb3dbc9ff7e1e94cf,43,43),(0x177032f6ccd933366f7,43,45),(0x1b90edaa85b58fb93ca,43,54),(0x4008c3e79c016fc684e,49,49)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t5558 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5558

namespace W113Vega13.C08.N5562
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5562
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5562.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,2290,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x131020c040139020304]⟩,⟨2,70620,0x1001102111000,[.raw 2 0x1f5f57f 10 0x131020c020306013902]⟩,⟨2,50397,0x1101001210011,[.raw 2 0x177ddf5 12 0x1330130012d022308013602]⟩,⟨2,5949,0x10110201100,[.raw 2 0x3dd7f5f 12 0x1360201330130012d022308]⟩,⟨2,16823,0x110012000111,[.raw 2 0x35f7fd5 10 0x139020131020c020306]⟩,⟨2,0x218b9,0x1102110000,[.raw 2 0x3f5f5ff 10 0x131020139020c020306]⟩,⟨2,0x1c4a2,0x2101110000,[.raw 2 0x3fdd5ff 12 0x13102012f020c020b020308]⟩,⟨2,45738,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013602]⟩,⟨2,0x1d1d9,0x11011000021,[.raw 2 0x3d75ffd 6 0x13202013302]⟩,⟨2,67373,0x20110101100,[.raw 2 0x3fd775f 8 0x13602012e020c04]⟩,⟨2,82693,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020136020c04]⟩,⟨2,21268,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x138020136020b04]⟩,⟨2,24766,0x1101021010011,[.raw 2 0x177ddf5 8 0x138020b04013602]⟩,⟨2,38607,0x1020110101100,[.raw 2 0x1fd775f 8 0x136020c04012e02]⟩,⟨2,16834,0x101201010011,[.raw 2 0x377ddf5 12 0x1330132012d060136020c04]⟩,⟨2,31484,0x101201010001,[.raw 2 0x377ddfd 31 0x12d0201b43701af34072b0621021f0619021702164e14019210040f02fc17]⟩,⟨2,74859,0x1110210001111,[.raw 2 0x15f7f55 23 0xf2f142d012b081f02141010020e460c28032813013102]⟩,⟨2,28840,0x1110010201111,[.raw 2 0x15f7f55 27 0x32b642302200c1f021a0c160c122a10140e020d28036917013102]⟩,⟨2,29482,0x11011020001,[.raw 2 0x3d75ffd 11 0x1932012b01261907013302]⟩,⟨2,19445,0x11211000001,[.raw 2 0x3d75ffd 10 0x1360130012d06013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5562.length) := [(6149,0,0),(11746,0,1),(11653,0,2),(12224,0,3),(12098,0,4),(12022,0,5),(12308,0,6),(12260,0,7),(12328,0,8),(12197,0,9),(12145,0,10),(12700,0,11),(12496,0,12),(6251,1,1),(12275,1,2),(12082,1,3),(11500,1,4),(11906,1,5),(12286,1,6),(12136,1,7),(12172,1,8),(12285,1,9),(12117,1,10),(12446,1,11),(12388,1,12),(6130,2,2),(12126,2,3),(11691,2,4),(12183,2,5),(12117,2,6),(12095,2,7),(12085,2,8),(12148,2,9),(12154,2,10),(11989,2,11),(12081,2,12),(5974,3,3),(12279,3,4),(12020,3,5),(11927,3,6),(11954,3,7),(11912,3,8),(11965,3,9),(11994,3,10),(11806,3,11),(11884,3,12),(0x9a1a8,3,13),(90052,3,15),(0x82922,3,16),(0xbd5b1,3,32),(0x8e047,3,35),(0x112ef1,3,49),(0xe7b30,3,52),(0x1f8251,3,56),(6133,4,4),(12333,4,5),(12112,4,6),(12226,4,7),(12279,4,8),(12001,4,9),(12187,4,10),(12263,4,11),(12144,4,12),(6139,5,5),(11760,5,6),(11974,5,7),(11867,5,8),(11814,5,9),(12077,5,10),(11447,5,11),(11590,5,12),(6038,6,6),(11964,6,7),(12024,6,8),(12085,6,9),(11925,6,10),(12218,6,11),(12152,6,12),(5978,7,7),(11918,7,8),(12039,7,9),(11983,7,10),(11884,7,11),(11956,7,12),(5981,8,8),(12046,8,9),(11919,8,10),(11987,8,11),(12030,8,12),(0x4d0cd,8,51),(6052,9,9),(11954,9,10),(12187,9,11),(12159,9,12),(26474,9,43),(6016,10,10),(11803,10,11),(11889,10,12),(6269,11,11),(12336,11,12),(0x22233,11,14),(0xd782d,11,52),(0x10d71d,11,57),(6104,12,12),(0x168b4a,12,52),(0x299517,12,56),(12558,13,43),(0x1e390,13,57),(3433,14,43),(0x33309,14,51),(17389,15,43),(6385,15,51),(0xc9c3c,16,35),(0x95ec4,16,36),(2561,16,43),(0x36083,16,55),(0x1b80d,17,45),(0x24ef2,17,51),(36087,17,52),(0x20821,17,53),(10541,18,43),(12655,19,43),(0x39ae4,19,51),(4510,22,43),(943,23,43),(0x122cdd,24,35),(22580,24,57),(46949,25,51),(457,26,43),(785,27,43),(29094,27,51),(0x74acd,29,35),(0x4278a,29,57),(6479,30,43),(5983,31,51),(94565,32,45),(82935,33,51),(0x49616,34,55),(0xf1d4f,35,45),(0x1939f4,35,47),(0x393c5,36,47),(1563,40,43),(0xdefa5,45,49),(0x92df1,45,51),(0x6fab1,45,52),(0xed910,45,53),(0x5975f,45,56),(0x715a2,45,57),(0x4502a,46,52),(0xe1425,46,57),(0x70964,47,52),(0x174515,47,56),(0x825c0,47,57),(0xaf7ac,49,49),(0x602b2,49,55),(0x28c8f,52,55),(0x38940,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(16419,![3,2,-4,0,-3,4,-2,0,2,1,-2,-1,0]),(0x1dc54,![1,0,0,0,-2,-2,0,0,4,-4,2,0,-1]),(483,![24,20,-6,-7,-5,-31,16,-2,6,15,-10,40,27]),(0x24243,![0,1,-3,0,-1,4,-2,0,0,1,-1,0,-1]),(0x220fa,![1,2,-2,1,1,0,3,-2,-3,3,-1,1,4])]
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
theorem conclusion : AffineWireTree.Solves t5562 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5562

namespace W113Vega13.C08.N5563
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5563
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5563.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x9dbc39d0f1cf83b4db6fed3ba,0x1102100111100,[.raw 2 0x17df55f 27 0x4b39502f032b021d021a021240112010020f01960b01a015013202]⟩,⟨2,0x1c5d47a639b84dbe6d85b784c,0x1002100111100,[.raw 2 0x1fdf55f 27 0x373919371933322f012b02210c180216161128036e150132020b04]⟩,⟨2,0xe560af36d5431135a79ec190e,0x1002100111000,[.raw 2 0x1fdf57f 30 0x1390204f12f192e04f12c1a2b0126028e1e0a1c141b141a04920e0ac615]⟩,⟨2,0x5b858f0013fdba2c42420b210,0x1001200111000,[.raw 2 0x1f7f57f 34 0x13902193819371933112b022a05bc241e1f01a01e01aa1b0a0f018c0e0a0d06d219]⟩,⟨2,0x96ad65cb6c41de748f6de330,0x2101111000,[.raw 2 0x3fdd57f 29 0x1310203044b39502f032b021d021a02122010020f400e01960b01a015]⟩,⟨2,0x3794688f6cc867fbf39fc5d4c,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x932c719812ac131477e0e9ea,0x1101210000,[.raw 2 0x3f5ddff 27 0x13102032b642302200c1f021a0c160c122a10140e020d28036917]⟩,⟨2,0x8f713fcb30883e3ea65fb2d12,0x21011000011,[.raw 2 0x3f75ff5 36 0x1320202c5390a370e2b0421018620081d0c1602120e11018e100c0f01800e060d02f71b]⟩,⟨2,0x3b9316c372827186b19caba66,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x4ad0faf382e5e6145b1f324aa,0x1112010000111,[.raw 2 0x15f7fd5 29 0x4b39502f032b021d021a02122010020f400e01960b01a0150131020304]⟩,⟨2,0xd5b76fbefc3deb98d43f6ca6e,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x138020136020b04]⟩,⟨2,0x84222d57e3c4348fd0932940e,0x120100111100,[.raw 2 0x37df55f 29 0x55395f2f052e052c042b4820021c04112a10020f01a00b01be17013002]⟩,⟨2,0x4764990a964c6e461578937be,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x3c11754caad0c6f087169c34e,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020136020c04]⟩,⟨2,0x14aac6b223b11bb10ecb8436a,0x20110101100,[.raw 2 0x3fd775f 8 0x13602012e020c04]⟩,⟨2,0x1535baf00c8cd93a3fa720254,0x101201010011,[.raw 2 0x377ddf5 12 0x1330132012d060136020c04]⟩,⟨2,0x8ef33715e388f7a7187027e44,0x1201111000,[.raw 2 0x3f7d57f 23 0x13102030419390f2f0f2d022b5024041b1a101a0e4111]⟩,⟨2,0x1573ed972bf947f349329cf60,0x101201011001,[.raw 2 0x377dd7d 35 0x12d02030405ee3806a037323305a33106872f1d2b042932270a1e141806e6100ca717]⟩,⟨2,0x22befee29bbc7ca96e2c74744,0x112010001111,[.raw 2 0x35f7f55 12 0x12f020b0203060131020c04]⟩,⟨2,0x67376de80f6b3434cb538bdfc,0x1101001110002,[.raw 2 0x177d5ff 14 0x12d0223020c06012f0224020306]⟩,⟨2,0xd98a03e5923afcec05b9f268,0x1110210000111,[.raw 2 0x15f7fd5 23 0x19390f2f0f2d022b5024041b1a101a0e41110131020304]⟩,⟨2,0x6c3d34b7c8752c88cbf5cf126,0x1001011020011,[.raw 2 0x1f75ff5 29 0x1380255395f2f052e052c042b4820021c04112a10020f01a00b01be17]⟩,⟨2,0x41fd76943863e7735565d0b6e,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0x3072c2cfd1df03a7e3e8a7c8e,0x110210001111,[.raw 2 0x35f7f55 33 0x2933902ac2f192d0b2b01280a2101e61f0a1a01821004a60b04d8150131020c04]⟩,⟨2,0x119cd793e31c00f1ccf5a17c,0x1100200111110,[.raw 2 0x17ff557 10 0x1330201360130012d06]⟩,⟨2,0x241def3b920c9068a9811ba9c,0x11011200001,[.raw 2 0x3d75ffd 12 0x1360130012d022308013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5563.length) := [(0x3e53f90d6068f683d9b8561f8,3,38),(0x13841988a51e6eb1c9d79a0d8,3,40),(0x158a9f5bfbe38adcab37787c0,13,14),(0x88a9b32568483427cd4a9bbc,13,43),(0x249e27935d1aaf41ae22bef76,13,52),(0x19c0b0c72974d2398e9a3dfc28,14,14),(0x2bc3b2d05d6f9e41aff23c660,14,43),(0x1ed909d9614d83db0177c3210,15,43),(0xd5886a465411aa57072a23882,15,47),(0x280886ae3620ec6a7c721fdd74,16,16),(0x6e012ddfbc45681ef06e2a2d8,16,22),(0x1074bbfc72bedae647e7284024,16,31),(0x47e342548d3edb60b6e1a3630,16,43),(0x537912b45d0a13e6ada98e732,16,54),(0x26e2f3b3b36e971a32519800,17,25),(0x2a9e6c427c7ce722536047621e,17,51),(0x2dcd66f156b02b47ac91f68be,18,43),(0x14636176e0811a61ab40cf266e,18,51),(0xe352eff2fbaa7389b8a4346b0,19,52),(0x1237f54b315920142afdb6a6ae,20,55),(0xf2f1e1f027b1b9d211d62b4b2,22,57),(0x2a90fb6caadc63cfa4d4808610,23,57),(0xa0b124a625bdc2fefd36b824,25,33),(0x21a7c1fa17efebd96b20e786d6,25,47),(0x956b4184f438108f77e592e0a,25,51),(0x12bb14e60d44558cb3571fb466,25,52),(0x173c4311d60dac2e00a62fc71a,25,53),(0x93388a9ac39ff248c4a8153e0,25,57),(0x50730bc27bcd274c8b5087260,26,26),(0x1f1ef000bcfe8426194f792dc,26,35),(0x6929d754dfa720a7a5228f90,26,43),(0x59378796c1e33d463c0918b6,28,43),(0x150d4833ed5b912c80611cbe8,29,31),(0x89bc46d00d9479b281bbd6ea8,29,49),(0x2f2dc6959fef4d1095f8cf1f0,30,33),(0x5fbd7b088047595bc97f4338,30,43),(0x242ff4c292e47310e46f52422a,30,45),(0xe833cb036c892e1abc5d30032,30,47),(0x31e9bc2372d8df9a1624a0ed8,31,32),(0x15dd7974159e51c163b9f4a,31,43),(0x7002bef16e18ea637a9e74854,32,33),(0x539248b69ec6ad5c88b5381a2,32,45),(0xd091368d7c4c7f1c606f4204,32,51),(0x183fda26d8736bf29712092ac,33,43),(0xe7bc73646aa7c85e88d997c8,33,55),(0x646f6bddffefaa660f9bf4efc,35,38),(0x297e0e74c1bc01d792cb341e,35,40),(0x808a7e639cfeda539bde5eca,35,41),(0x8a9393f11fa604dade82a606e,35,42),(0x322a04b01870b49a7d29981bd,38,57),(0x2ed38b1990761f4e39edb04b,40,43),(0xbd4ad6fe1b1d3e21e411a5d,40,47),(0x42ac39ec127a247e1fbd249c,40,51),(0x753e8b793821cb26cf445097,41,47),(0x166abcfef9012fac31f050a3e,41,52),(0x16e4c9bc4dfcfe62486b3723,42,43),(0x6751aba350fc0a85fe40ab26,42,47),(0x414da14e100ae98329ebc7c70,42,49),(0x11cbc5d6f1af027e84094ebb,43,43),(0x280caab5fbdbf616bc020c5147,45,45),(0x611e4b075dca5413240b353aa,47,54),(0x16819aafc45d6ff05861d4c452,48,52),(0x13d765022bbf31d1440549fc5d,48,53),(0xec4458525c7a7be91b8d6328e,49,49),(0x164dbd73569643032ba4cda9a5,53,53),(0x1a336c6f99c924e75b13a693f,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 123
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5563 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5563

namespace W113Vega13.C08.N5564
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5564
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5564.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1545ea6f0297f04d9a06,0x120100111100,[.raw 2 0x37df55f 23 0x1e38192e012b0c20021d021a0a180a10020f3c13013002]⟩,⟨2,0x1246cec01c3137dfcae8,0x21011000011,[.raw 2 0x3f75ff5 36 0x1320202bb381e3701be357d33052b0c210c160c140c123211018a0f180d03fe0c04b51b]⟩,⟨2,0x17db2a10fed7708f74,0x1021011000011,[.raw 2 0x1f75ff5 23 0x130021e38192e012b0c20021d021a0a180a10020f3c13]⟩,⟨2,0x20c3ee13b83ff645d24,0x2101111000,[.raw 2 0x3fdd57f 12 0x131020304012f020c020b06]⟩,⟨2,0x5c27360f7d5bcbd5bde,0x1002101111000,[.raw 2 0x1fdd57f 12 0x131020c020306012f020b04]⟩,⟨2,0x106ad575cc3aabcf71a,0x1112010001111,[.raw 2 0x15f7f55 12 0x12f020c020b020308013102]⟩,⟨2,0x3d58f178488a8bee742,0x1002101110000,[.raw 2 0x1fdd5ff 12 0x131020c04012f020b020306]⟩,⟨2,0x318c9978b1705576ba0,0x1201111000,[.raw 2 0x3f7d57f 23 0x1310203040f2f142d012b2824021410100a0e1e0c2811]⟩,⟨2,0x5f8f11a9e32b8f2d9cc,0x101201010001,[.raw 2 0x377ddfd 31 0x12d0201b43701af34072b0621021f0619021702164e14019210040f02fc17]⟩,⟨2,0x747a3b5e9cb7519c74c,0x1110210001111,[.raw 2 0x15f7f55 23 0xf2f142d012b081f02141010020e460c28032813013102]⟩,⟨2,0x514c0666e229e76437c,0x110210001111,[.raw 2 0x35f7f55 31 0x53805342d2f282d022b141f021d021802122610020e50035f190131020c04]⟩,⟨2,0x1eb0424ae692c03f30a,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0x243cc79995bebbb759e,0x1010110201110,[.raw 2 0x1dd7f57 33 0x1b43701af34072b0621021f0619021702164e14019210040f02fc17012d022304]⟩,⟨2,0x597a672a550976d67d8,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x5e0ec86a75e802f53e8,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013602]⟩,⟨2,0x448f7648ab2e62d9e30,0x1021011010011,[.raw 2 0x1f75df5 24 0x7d377d341930062b01260a210a193c146e0d02ac13013802]⟩,⟨2,0x3c4a257b6befdde98c6,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013802]⟩,⟨2,0xbc6f30e0f25ee0c534,0x101101010002,[.raw 2 0x375ddff 14 0x12d02012f02240223020c02030a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5564.length) := [(0x1d2bfca897e9f33de24,3,17),(0x2708d4224c3a9d0261e8,3,24),(0x2b8be5c6456e2680e994,3,25),(0x8ac468b9abbca481e10,11,14),(0x643fa46157be010d014,11,43),(0x10d77f730def1f07ce60,12,18),(0xb32371ab4d92e3a459e,12,55),(0x4298866cd26b2480b44,13,32),(0x61b6ad668fd9242bfc0,13,51),(0x948ac9a4ca046eb4044,14,14),(0x32f49eb22e576a07325e,14,45),(0x40cec96a58a958458ee8,14,50),(0x3b269250a114830e7040,14,51),(0x13540e1783cfdf0e742c,14,56),(0x1ae0a7acdea34650880,15,43),(0x2d5436671131953e0e8,15,51),(0x207abaa9e477e836a990,16,16),(0x5fcd5f7244547226570,16,24),(0x3df177f76a2a54fc030,16,26),(0x5c50756cbd573719b6a,16,43),(0xe6d62e79bb42e4322ec,17,45),(0x42755eae5f7851ee776,17,51),(0x1f414eb83060d23d84a,17,53),(0x236a3e94ac32c1c5d4a,18,43),(0xaacb02adfb11a9d91de,18,45),(0x117a422207ba183880e6,18,51),(0xfe7f37993fc8fc0fbdc,20,36),(0xa5ba15dceadf42bc908,24,25),(0x1054a8eb1d955903dbd0,24,36),(0x8f632f484c78a4811c2,24,56),(0x16553f0a02b2602cdda4,25,45),(0x4363b16e7794cc51970e,25,47),(0x32344df4188b018ee926,25,51),(0x49c4e7b0548d516ac96,25,56),(0x19010bc68d1a41cad08,26,26),(0xbb035ee5c5ec3f2a1b2,26,52),(0xbe02d8c5bd5139b0fd4,27,52),(0x673653c761bc4e7036c,27,56),(0xf87dd63919d3dd4deda,28,52),(0x394267a08876cc66b030,29,36),(0x12fd289c2b5cc2356a32,29,52),(0x143cfda49cefba3ce8a,30,43),(0x1e70d328c2c77a8950b4,30,51),(0x640e39138d50ee88f942,30,56),(0x113896a4e1355042e96,31,47),(0x1f98ca1a789b81dd9c9e,31,50),(0x8a5ff378108b988c70,32,43),(0x2ae415c876d32701e376,32,51),(0x69a143f5fec9ec13e8a,32,53),(0x9c722172884117aec94,33,36),(0xd26ee18166d68d6c65a,33,45),(0x38cfd7261572b088e80,33,51),(0x5b706018e8be0880838,35,43),(0x3d691c7f61d5cabc6224,35,45),(0x27013329ca77cf629bd4,35,47),(0x13924aee00cc92d22ec,36,38),(0x125f679806ce92115c,38,51),(0x49095abd5d2524fa30f,38,52),(0x686f561499ade90360b,38,56),(0x370cf09527060f2d3,40,43),(0xc7026eee6731103c9,41,43),(0x212beb67a8e6e584f39,41,52),(0xa4bf0025ad3bfe78ac,42,56),(0x3ca6767a60793c9df0,43,43),(0x1391988c43e60c110df,43,44),(0x32f1fb65bc71e290402,43,45),(0x543b99b0e29564c89ae,43,56),(0x96efe0bfd202ae3107e,44,52),(0xc7437c334b300a6cb0c,45,46),(0xac16eff4afe70f61ec9,45,53),(0x14ff47d11f635ff3a0e3,47,47),(0x1737de614418966ff3d4,47,56),(0x7716f5cdd6404cfaf14f,49,49),(0x843441d1866aa36bca91,49,56)]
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
theorem conclusion : AffineWireTree.Solves t5564 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5564

namespace W113Vega13.C08.N5565
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5565
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5565.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x12d1dea4,0x2101111000,[.raw 2 0x3fdd57f 12 0x131020304012f020c020b06]⟩,⟨2,0x4b14d3a,0x1101001210011,[.raw 2 0x177ddf5 12 0x1330130012d022308013602]⟩,⟨2,0x202d4fd,0x1112010001111,[.raw 2 0x15f7f55 12 0x12f020c020b020308013102]⟩,⟨2,0x2ae094f,0x2101110000,[.raw 2 0x3fdd5ff 12 0x13102012f020c020b020308]⟩,⟨2,0x9c26b08,0x11011000021,[.raw 2 0x3d75ffd 6 0x13202013302]⟩,⟨2,0x1cf99ea,0x112010001111,[.raw 2 0x35f7f55 12 0x12f020b0203060131020c04]⟩,⟨2,0x59cbacf,0x20110101100,[.raw 2 0x3fd775f 8 0x13602012e020c04]⟩,⟨2,0x110a39b,0x10110201100,[.raw 2 0x3dd7f5f 12 0x1360201330130012d022308]⟩,⟨2,0xd19b80,0x1100100111120,[.raw 2 0x17df55f 6 0x13302013202]⟩,⟨2,0x9996475,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013602]⟩,⟨2,0x2bc5c85,0x110210001111,[.raw 2 0x35f7f55 35 0x193703c22f02f72d102b0128142101b41f0a18141202d41005bc0306eb170131020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5565.length) := [(0x206c5,0,0),(0x41056,0,1),(0x41110,0,2),(0x40d34,0,3),(0x409a7,0,4),(0x40927,0,5),(0x40bd8,0,6),(0x40d3e,0,7),(0x40b0d,0,8),(0x4087c,0,9),(0x4103b,0,10),(0x40f88,0,11),(0x40c89,0,12),(0x20937,1,1),(0x410ee,1,2),(0x404d7,1,3),(0x4112a,1,4),(0x4056a,1,5),(0x40dbe,1,6),(0x40aa8,1,7),(0x40888,1,8),(0x4116e,1,9),(0x40c2d,1,10),(0x40ffe,1,11),(0x4118d,1,12),(0x20719,2,2),(0x40515,2,3),(0x40e8f,2,4),(0x407bc,2,5),(0x4101b,2,6),(0x407a8,2,7),(0x40c33,2,8),(0x40a66,2,9),(0x40f85,2,10),(0x414c1,2,11),(0x409fe,2,12),(0x11b20b22,2,55),(0x20f33,3,3),(0x40a19,3,4),(0x41137,3,5),(0x40969,3,6),(0x41235,3,7),(0x40cb4,3,8),(0x40588,3,9),(0x40f08,3,10),(0x4093c,3,11),(0x30ca0bb7,3,12),(0x16b1fdf17,3,49),(0xac33f27d,3,51),(0x300f42bd,3,55),(0x2063b,4,4),(0x40c55,4,5),(0x40d5f,4,6),(0x40afc,4,7),(0x40ad1,4,8),(0x410e1,4,9),(0x40a63,4,10),(0x40b96,4,11),(0x40e03,4,12),(0x20a6d,5,5),(0x40a5c,5,6),(0x40e9a,5,7),(0x40e29,5,8),(0x40d87,5,9),(0x40909,5,10),(0x40645,5,11),(0x40a2f,5,12),(0x20779,6,6),(0x40b1c,6,7),(0x40ad1,6,8),(0x40ea5,6,9),(0x40dc5,6,10),(0x40fc0,6,11),(0x40e5f,6,12),(0x6b35a1d,6,55),(0x2074d,7,7),(0x40ebd,7,8),(0x40a07,7,9),(0x40cd1,7,10),(0x40ac8,7,11),(0x40b79,7,12),(0x20942,8,8),(0x40a2f,8,9),(0x40bfd,8,10),(0x407f7,8,11),(0x40b86,8,12),(0x20e13,9,9),(0x403b9,9,10),(0x408fa,9,11),(0x413c2,9,12),(0x33606ea,9,43),(0x20a26,10,10),(0x41407,10,11),(0x409b0,10,12),(0x20c1e,11,11),(0x40c6d,11,12),(0x45d46ac0,11,51),(0xbe456cb5,12,12),(0x1162ba0,12,16),(0x9feac26,12,32),(0x2eae986,12,33),(0x62f276ef,12,35),(0x11bed69,12,43),(0x3545314c,12,47),(0x7767a960,12,51),(0xc043cb0f,12,52),(0xdd23eed,12,54),(0x4182d22,13,14),(0x248684f,13,17),(0x26f0d19,13,43),(0x576500b,14,16),(0x1e74b54,14,32),(0x27a5f01,14,49),(0x3a52c17,14,51),(0x1b1c192f,14,53),(0x121d496b,14,55),(0x7ecea888,16,35),(0x22def59,16,51),(0xf4d4b74,16,52),(0xf8188,17,32),(0xf66f06,17,43),(0xfd445de,17,49),(0x19d98fe1,17,53),(0xa712cd,18,43),(0x1648420e,18,51),(0x928751,20,43),(0x2ee7c1,22,43),(0xc02ce79,23,51),(0x146677c3,24,35),(0x4ac2a,24,43),(0x3a2b192,25,53),(0xc96671d,29,35),(0x1615f053,29,36),(0x66971ed,29,52),(0x42e4dd84,32,36),(0x9856604,33,55),(0x73cbdd47,34,36),(0x14484cf,34,43),(0xeaf72b3,34,52),(0x60e35e8,35,43),(0xb7e777f8,35,45),(0x130b09864,35,47),(0x34022bed,35,51),(0x5ca8c910,35,55),(0xbb9589ae,36,45),(0xc836e13e,36,47),(0x89650b00,36,51),(0x43d92c08,36,53),(0xa0000,40,43),(0xabbb4,40,51),(0x42f87d,43,53),(0xedef4,43,55),(0x205d9ddd,45,49),(0x552a6860,45,52),(0x376fc5a2,47,52),(0x3ef509a2,51,54),(0x17bf6a97,51,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x4ac55ea,![1,2,-4,-1,-1,2,0,-1,1,-1,0,-1,0]),(0x36e58f,![3,8,11,-40,-4,-6,2,-8,10,7,-6,8,11]),(0x7b953,![8,-5,16,-4,-14,-11,-6,5,25,-40,20,7,-27]),(0xe09b384,![0,1,1,-4,0,1,1,-1,-3,3,-1,2,3]),(0x1f57d,![23,35,2,25,-6,-39,-24,31,-15,5,5,-2,40]),(0x28cf46,![12,18,19,5,3,-29,17,-9,-20,0,15,40,-3]),(0xf83b2,![4,-37,11,38,-11,25,-17,16,-19,-40,21,15,-39]),(0xde7d4,![13,-6,0,8,-6,-9,-3,9,-2,-18,15,-8,40]),(0x4724d,![3,-21,-25,40,-10,23,-19,20,2,-9,-10,-24,0]),(0xa9c53,![2,20,-40,-10,-4,3,22,-25,22,0,-3,13,-8]),(0x85c73,![12,-16,-13,32,-11,-5,1,6,11,-40,24,5,-1]),(0x7a769,![15,21,24,-21,-2,-20,10,-9,-22,-13,26,40,8])]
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
theorem conclusion : AffineWireTree.Solves t5565 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5565

namespace W113Vega13.C08.N5566
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5566
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5566.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x257c2,0x1100120111100,[.raw 2 0x17df55f 28 0x4f13502c533192b01290e260a1f781e0a1a7818780d07b615013202]⟩,⟨2,0x41988,0x11021000011,[.raw 2 0x3d7dff5 28 0x1320204f13502c533192b01290e260a1f781e0a1a7818780d07b615]⟩,⟨2,70126,0x2101110000,[.raw 2 0x3fdd5ff 12 0x13102012f020c020b020308]⟩,⟨2,0x28486,0x2101111000,[.raw 2 0x3fdd57f 12 0x131020304012f020c020b06]⟩,⟨2,57918,0x1201110000,[.raw 2 0x3f7d5ff 27 0x13102283514300f2f012b0821081d02140810020e1e0c28032817]⟩,⟨2,18483,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,40671,0x1110010201111,[.raw 2 0x15f7f55 27 0x535012b28230221041f061604120e10060e020d0a032817013102]⟩,⟨2,28260,0x1110210001111,[.raw 2 0x15f7f55 27 0x283514300f2f012b0821081d02140810020e1e0c28032817013102]⟩,⟨2,14878,0x1101210000,[.raw 2 0x3f5ddff 27 0x131020535012b28230221041f061604120e10060e020d0a032817]⟩,⟨2,2455,0x1001210101100,[.raw 2 0x1f7775f 16 0x1350131012f020c02030a012e022404]⟩,⟨2,31043,0x1002110101100,[.raw 2 0x1fd775f 14 0x1350131012f020c02030a012e02]⟩,⟨2,83876,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,10097,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,2101,0x110201010011,[.raw 2 0x35fddf5 16 0x12e02240401350131012f020c02030a]⟩,⟨2,52876,0x112001010011,[.raw 2 0x35fddf5 14 0x12e0201350131012f020c02030a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5566.length) := [(2554,0,0),(5337,0,1),(5173,0,2),(5875,0,3),(6096,0,4),(5499,0,5),(5072,0,6),(6204,0,7),(5512,0,8),(5849,0,9),(5409,0,10),(5961,0,11),(5217,0,12),(2896,1,1),(5465,1,2),(5725,1,3),(5624,1,4),(5540,1,5),(5430,1,6),(5859,1,7),(5561,1,8),(5652,1,9),(5691,1,10),(5287,1,11),(0x49b428,1,12),(2642,2,2),(5786,2,3),(5826,2,4),(5412,2,5),(5102,2,6),(6200,2,7),(5612,2,8),(5743,2,9),(5500,2,10),(5746,2,11),(5167,2,12),(2488,3,3),(5194,3,4),(5500,3,5),(5870,3,6),(5190,3,7),(5684,3,8),(5593,3,9),(5368,3,10),(6122,3,11),(71485,3,12),(0xa4f0a,3,32),(0x490718,3,35),(0x3e00d4,3,36),(0x3a23d0,3,49),(0x48155,3,51),(0x2e65c7,3,52),(0x3bb7f4,3,53),(2772,4,4),(5692,4,5),(6040,4,6),(4959,4,7),(5547,4,8),(5457,4,9),(5436,4,10),(5340,4,11),(5944,4,12),(2731,5,5),(5366,5,6),(5780,5,7),(5512,5,8),(5668,5,9),(5457,5,10),(6019,5,11),(5286,5,12),(2387,6,6),(6463,6,7),(5495,6,8),(5841,6,9),(5456,6,10),(6100,6,11),(4912,6,12),(2270,7,7),(5689,7,8),(5199,7,9),(5754,7,10),(4950,7,11),(6283,7,12),(2835,8,8),(5507,8,9),(5634,8,10),(5291,8,11),(5595,8,12),(2706,9,9),(5746,9,10),(5173,9,11),(5832,9,12),(2707,10,10),(6144,10,11),(5375,10,12),(2376,11,11),(6173,11,12),(35416,11,43),(0x8dd4d,11,51),(2507,12,12),(0x70cc57,12,35),(0x1f17f4,12,47),(0xfb0e4,12,48),(0x45706,12,51),(0x1628fd,12,52),(0x1fe44,14,46),(39017,15,43),(0x24414,15,51),(0x1f3f9,16,16),(0x3b28f,16,32),(0x16b04b,16,35),(65211,16,36),(28500,16,43),(0x62eb6,16,51),(0xa098a,16,53),(8191,17,43),(26510,18,43),(13410,18,49),(82747,18,51),(12297,19,43),(0x9772d,20,36),(0x2c98d,22,49),(0x7fd92,24,51),(0x8bee3,24,53),(3830,25,43),(0x4bd81,25,47),(0x31e86,29,32),(0xdbb57,29,35),(0x93b09,29,36),(0x4c353,29,51),(0x6808f,29,52),(88754,29,53),(2247,32,43),(0x1ea88,32,50),(0x402df,33,36),(0x189f5,33,50),(45320,34,43),(0x739e8,34,51),(0x1022a4,34,52),(0xcb226,34,53),(46399,35,43),(0x3a928a,35,47),(46372,35,48),(0xf2891,36,36),(0xf6b79,36,48),(0x46454,36,50),(2476,37,43),(12650,40,51),(2994,43,49),(4423,43,53),(0x4ffc5,44,51),(0x9625e,45,51),(0xdc3fc,46,53),(0x534ed,47,49),(0xcc45c,47,52),(0xd3cb7,47,53),(0x1b2c62,49,49),(0x4767b,49,50),(0x1a0065,49,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(50,![21,8,21,-4,-16,10,30,-34,3,-16,11,-40,28]),(841,![16,10,7,-37,-15,-6,13,-18,3,7,-16,40,0]),(1346,![1,13,11,0,-1,-1,6,-3,10,-8,4,-40,9]),(63218,![1,1,4,-2,-1,-3,2,-2,0,2,-1,2,1]),(2563,![2,14,18,-12,-9,-11,-18,7,15,-26,20,8,-40]),(979,![4,-40,4,10,-8,-11,0,6,23,-19,2,1,13])]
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
theorem conclusion : AffineWireTree.Solves t5566 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5566

namespace W113Vega13.C08.N5568
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5568
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5568.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x201b9,0x1120100111100,[.raw 2 0x17df55f 31 0x4d83402c533182b01280d260a2178200a167814780d08fe03079d17013202]⟩,⟨2,79458,0x1120100110100,[.raw 2 0x17df5df 31 0x37340f330531052f012b052702210a200219081802140e0d3c190132020304]⟩,⟨2,0x42c58,0x21011000011,[.raw 2 0x3f75ff5 31 0x1320204d83402c533182b01280d260a2178200a167814780d08fe03079d17]⟩,⟨2,25959,0x21011001011,[.raw 2 0x3f75f75 31 0x13202030437340f330531052f012b052702210a200219081802140e0d3c19]⟩,⟨2,86461,0x1102110000,[.raw 2 0x3f5f5ff 10 0x131020135020c020306]⟩,⟨2,21284,0x1102111000,[.raw 2 0x3f5f57f 10 0x1310203040135020c04]⟩,⟨2,27131,0x2101110000,[.raw 2 0x3fdd5ff 12 0x13102012f020c020b020308]⟩,⟨2,0x18cce,0x110012000111,[.raw 2 0x35f7fd5 10 0x135020131020c020306]⟩,⟨2,7575,0x1110210001111,[.raw 2 0x15f7f55 23 0xf2f142d012b081f02141010020e460c28032813013102]⟩,⟨2,31010,0x1110210000111,[.raw 2 0x15f7fd5 31 0x53405330a300f2f142d012b1e24021f02181010080e140c28190131020304]⟩,⟨2,19381,0x1101210000,[.raw 2 0x3f5ddff 27 0x13102032b642302200c1f021a0c160c122a10140e020d28036917]⟩,⟨2,10425,0x1201111000,[.raw 2 0x3f7d57f 31 0x131020304053405330a300f2f142d012b1e24021f02181010080e140c2819]⟩,⟨2,60097,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,80159,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,44468,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5568.length) := [(1705,0,0),(4353,0,1),(3496,0,2),(3769,0,3),(3710,0,4),(3872,0,5),(3532,0,6),(4019,0,7),(4008,0,8),(4066,0,9),(3563,0,10),(3210,0,11),(3573,0,12),(1222,1,1),(5048,1,2),(3763,1,3),(3450,1,4),(3486,1,5),(2705,1,6),(4579,1,7),(2162,1,8),(3214,1,9),(4056,1,10),(4245,1,11),(5465,1,12),(1159,2,2),(3739,2,3),(4284,2,4),(3924,2,5),(4308,2,6),(3384,2,7),(4800,2,8),(4629,2,9),(2983,2,10),(2798,2,11),(2958,2,12),(1851,3,3),(3737,3,4),(3711,3,5),(3783,3,6),(3701,3,7),(3712,3,8),(3757,3,9),(3706,3,10),(3737,3,11),(3723,3,12),(0x588b4,3,27),(21554,3,32),(0x9f541,3,36),(39688,3,40),(36390,3,43),(0x2b26fe,3,49),(0x14197f,3,50),(0x10924c,3,52),(0xf1afd,3,53),(1752,4,4),(3680,4,5),(3388,4,6),(4092,4,7),(3307,4,8),(3642,4,9),(3833,4,10),(4032,4,11),(4242,4,12),(1538,5,5),(4752,5,6),(2786,5,7),(4096,5,8),(3323,5,9),(4037,5,10),(4922,5,11),(3197,5,12),(1193,6,6),(4809,6,7),(2744,6,8),(3358,6,9),(3983,6,10),(2934,6,11),(4657,6,12),(1435,7,7),(4326,7,8),(4393,7,9),(3236,7,10),(4579,7,11),(3010,7,12),(1282,8,8),(2689,8,9),(4467,8,10),(3842,8,11),(4817,8,12),(2030,9,9),(3505,9,10),(4454,9,11),(4899,9,12),(1917,10,10),(3097,10,11),(3004,10,12),(939,11,11),(3891,11,12),(83144,11,43),(0x12f62e,11,50),(0xa1829,12,12),(0x2431cd,12,35),(32476,12,43),(0x32c596,12,51),(15641,13,43),(88437,13,50),(19042,15,43),(0x4706a,15,51),(0x1980d,16,16),(0x43887,16,24),(0x1965e,16,32),(0x8286c,16,36),(22191,16,43),(0x2e088,16,51),(11906,17,43),(30334,18,43),(0x47a0b,18,49),(29157,24,25),(0x5bd11,24,35),(0x704c4,24,36),(18126,24,43),(0x92711,24,50),(0x3a7ba,24,51),(0x44e7e,24,52),(19042,25,43),(3197,25,46),(0x64fc8,25,47),(0x225bf,25,49),(0x2baa1,25,51),(0x58a71,25,52),(0x289e7,26,49),(0x751e0,29,35),(0x69c41,29,36),(0x45b65,29,53),(16702,31,45),(0x7b447,32,51),(0x767b2,35,45),(0x1f97fd,35,51),(0x1b1e9,36,43),(0x2c60c,36,44),(0x1ddfe5,36,46),(0x1367f2,36,47),(0x157b8e,36,51),(0x15f142,36,52),(11658,43,44),(13265,43,51),(0x1c04e,45,50),(0x7e024,45,53),(0x2b402,46,50),(0xd9784,47,50),(0xadb14,47,53),(0xa22cc,48,51),(0xfb110,49,49),(0x14c654,49,52),(0x40a8f,51,53),(0x158497,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(21711,![1,1,1,0,0,0,-3,3,0,4,-4,3,-4]),(1274,![2,-24,26,0,-9,16,-40,24,-27,-15,12,-15,16]),(2439,![12,-11,-5,0,-6,-1,19,-16,-5,16,-17,2,40]),(988,![3,26,7,0,2,5,-12,8,-13,40,-27,-3,-13]),(853,![6,8,10,0,0,-27,28,-26,9,6,-1,40,-26]),(27040,![0,1,1,0,0,-2,-2,3,2,-1,0,3,-4]),(1508,![8,21,9,0,7,-16,0,12,-16,40,-28,15,13]),(311,![14,-40,36,0,-11,-12,-8,7,-34,-21,15,34,35]),(341,![11,33,5,0,-8,-6,-40,33,-3,-14,17,-38,24])]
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
theorem conclusion : AffineWireTree.Solves t5568 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5568

namespace W113Vega13.C08.N5569
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5569
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5569.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x26495,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1350202040132020b04]⟩,⟨2,35187,0x1100100111120,[.raw 2 0x17df55f 6 0x13302013202]⟩,⟨2,28297,0x1102100111100,[.raw 2 0x17df55f 27 0x4b35502f032b021d021a021240112010020f01960b01a015013202]⟩,⟨2,0x1ac42,0x1120100111100,[.raw 2 0x17df55f 27 0x19350534012b02210a20021602110a10020f080e020d2317013202]⟩,⟨2,0x19ccc,0x1001200111000,[.raw 2 0x1f7f57f 27 0x135020b2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815]⟩,⟨2,31121,0x12011000011,[.raw 2 0x3df5ff5 27 0x132024b35502f032b021d021a021240112010020f01960b01a015]⟩,⟨2,0x1bc80,0x110211000111,[.raw 2 0x35f5fd5 27 0xb2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815013502]⟩,⟨2,78535,0x1112010000111,[.raw 2 0x15f7fd5 29 0x4b35502f032b021d021a02122010020f400e01960b01a0150131020304]⟩,⟨2,0x27529,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,30550,0x1021011000011,[.raw 2 0x1f75ff5 29 0x1300255355f2f052e052c042b4820021c04112a10020f01a00b01be17]⟩,⟨2,6547,0x1110210001111,[.raw 2 0x15f7f55 25 0x6e35052b0221301f0218041404123210300e020d7d15013102]⟩,⟨2,0x1f321,0x21011010011,[.raw 2 0x3f75df5 27 0x14334b32052e012b052702210a2002190c180c0d3c150134020304]⟩,⟨2,14998,0x110210001111,[.raw 2 0x35f7f55 30 0x2ac2f02ac2d0b2b01280a21781f0a1a01f01004a60304d8130131020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5569.length) := [(1214,0,0),(2405,0,1),(2485,0,2),(3003,0,3),(2610,0,4),(2822,0,5),(2543,0,6),(2799,0,7),(2839,0,8),(2970,0,9),(2708,0,10),(2325,0,11),(3141,0,12),(1441,1,1),(2700,1,2),(2761,1,3),(2429,1,4),(2719,1,5),(2936,1,6),(2626,1,7),(2686,1,8),(2781,1,9),(2813,1,10),(2832,1,11),(2812,1,12),(91143,1,43),(1500,2,2),(0x163e27,2,3),(2571,2,4),(2442,2,5),(1434,2,6),(3500,2,7),(2427,2,8),(3943,2,9),(2139,2,10),(1064,2,11),(4222,2,12),(1053,3,3),(2465,3,4),(2749,3,5),(0x15a029,3,6),(2735,3,7),(2739,3,8),(1718,3,9),(2988,3,10),(3107,3,11),(0x48640a,3,12),(0xed990,3,25),(0x49c39,3,30),(0xd9c48,3,32),(0x303a9f,3,36),(0xb8d28,3,39),(1268,4,4),(2930,4,5),(3185,4,6),(2445,4,7),(2975,4,8),(2084,4,9),(3022,4,10),(3525,4,11),(2159,4,12),(1249,5,5),(2577,5,6),(2684,5,7),(2493,5,8),(3026,5,9),(2452,5,10),(2721,5,11),(2939,5,12),(2160,6,6),(1458,6,7),(2582,6,8),(2675,6,9),(3055,6,10),(4314,6,11),(2328,6,12),(0x31650f,6,35),(0x36240b,6,45),(0x2e4e35,6,53),(1842,7,7),(2681,7,8),(2963,7,9),(2165,7,10),(1470,7,11),(2768,7,12),(1244,8,8),(3013,8,9),(2449,8,10),(2756,8,11),(2908,8,12),(509,9,9),(3138,9,10),(3385,9,11),(849,9,12),(1383,10,10),(2381,10,11),(3597,10,12),(2130,11,11),(1712,11,12),(0x2c041,11,43),(0x147f42,11,50),(1029,12,12),(0x6482a1,12,35),(0x2b553,12,51),(5990,13,43),(0x40dc0,13,50),(0x42967,15,51),(42102,16,24),(0x294f2,16,30),(10300,16,43),(12110,16,50),(0x5e168,17,35),(0x375ac,17,51),(56317,18,51),(9166,19,43),(0x379ae,19,51),(6986,21,35),(0x20e02,21,51),(0x1ca3e,23,35),(0x1f3ed,23,51),(43841,24,35),(0xa8d54,24,36),(79087,24,39),(0x52aa7,24,47),(0xc30d7,24,53),(0x19b61,25,35),(8217,25,43),(0x5be67,25,47),(0x2e045,25,50),(0x226d1,25,51),(0x1bc8a,25,52),(0x331df,25,53),(7262,26,43),(969,28,43),(7202,29,43),(0x318ea,30,36),(7217,30,43),(0x6e4a7,30,47),(0x7a490,30,50),(0x48bf8,30,51),(0x2d1ba,30,52),(7505,31,43),(37569,31,51),(0x55109,32,35),(0xdb22e,32,36),(92742,32,45),(0x1c602,32,51),(0x4bffe,32,53),(0x89157,35,36),(42272,35,38),(0x13793f,35,48),(0x43d6e,36,49),(0x19f38,39,39),(3975,40,43),(33046,41,50),(0x6b7e9,49,49),(0x951f6,49,50),(8477,50,50),(0x1b438,51,51),(31831,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(388,![3,-5,27,-3,-10,2,-40,35,2,4,-17,-20,-9]),(150,![3,-1,-8,5,4,-14,-9,5,-14,25,-7,4,40]),(2351,![1,0,11,1,-7,4,-18,8,4,-14,10,-40,14]),(1347,![11,0,30,-26,-16,3,-5,10,3,-40,13,23,-28]),(1127,![16,0,4,0,-7,-2,40,-15,-2,-1,-20,6,22]),(1834,![7,0,18,1,-5,-9,-19,8,-9,5,5,-30,40])]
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
theorem conclusion : AffineWireTree.Solves t5569 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5569

namespace W113Vega13.C08.N5572
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5572
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5572.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2f45e,0x1100100111200,[.raw 2 0x17df57f 8 0x13202012f020604]⟩,⟨2,0x2118c,0x1101201010001,[.raw 2 0x177ddfd 10 0x1320130012d06012702]⟩,⟨2,0x23ee9,0x1101001210001,[.raw 2 0x177ddfd 12 0x1320130012d022308012702]⟩,⟨2,4854,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,0x3167b,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013202]⟩,⟨2,0x18746,0x1101210000,[.raw 2 0x3f5ddff 37 0x1310201e1337d32312b09280e88232820028e1f281a028e1601821205c61002b60e0eec19]⟩,⟨2,95148,0x1201110000,[.raw 2 0x3f7d5ff 32 0x13102193302ac3202933001962f7d2d062b0128461f0a146e1001c80302ac17]⟩,⟨2,53335,0x1201111000,[.raw 2 0x3f7d57f 25 0x1310203040f320f300f2f142d012b2824021410100a0e2813]⟩,⟨2,5249,0x1110210001111,[.raw 2 0x15f7f55 32 0x193302ac3202933001962f7d2d062b0128461f0a146e1001c80302ac17013102]⟩,⟨2,47394,0x1112010001111,[.raw 2 0x15f7f55 14 0x1320130012f020b02030a013102]⟩,⟨2,15120,0x11211000011,[.raw 2 0x3d75ff5 10 0x130012d012706013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5572.length) := [(6910,0,0),(13328,0,1),(14286,0,2),(13714,0,3),(13073,0,4),(13566,0,5),(13918,0,6),(13282,0,7),(13372,0,8),(14503,0,9),(12889,0,10),(13967,0,11),(13988,0,12),(7155,1,1),(13296,1,2),(13695,1,3),(14335,1,4),(13844,1,5),(13486,1,6),(13950,1,7),(14077,1,8),(12612,1,9),(14427,1,10),(13243,1,11),(13406,1,12),(6900,2,2),(13648,2,3),(13669,2,4),(13413,2,5),(13676,2,6),(13588,2,7),(13416,2,8),(14048,2,9),(13375,2,10),(13935,2,11),(13598,2,12),(6832,3,3),(13698,3,4),(13692,3,5),(13627,3,6),(13731,3,7),(13595,3,8),(13707,3,9),(13733,3,10),(13654,3,11),(13731,3,12),(0x4b52c,3,13),(0xb072c,3,15),(0x5c53f,3,20),(0x45191,3,32),(0xa7a83,3,35),(21498,3,38),(8702,3,40),(4025,3,43),(0xbbdb1,3,48),(0xaa25a,3,51),(0x378819,3,52),(7138,4,4),(14095,4,5),(13247,4,6),(13723,4,7),(13985,4,8),(12732,4,9),(13932,4,10),(13098,4,11),(13499,4,12),(7010,5,5),(13366,5,6),(13817,5,7),(13646,5,8),(13356,5,9),(13887,5,10),(13383,5,11),(13763,5,12),(7077,6,6),(13622,6,7),(13596,6,8),(14177,6,9),(13623,6,10),(13953,6,11),(13814,6,12),(0x1b072b,6,47),(0xd6d05,6,51),(6949,7,7),(13914,7,8),(13374,7,9),(14071,7,10),(13625,7,11),(13632,7,12),(7041,8,8),(13036,8,9),(14236,8,10),(13555,8,11),(13330,8,12),(7677,9,9),(12771,9,10),(14388,9,11),(14182,9,12),(7271,10,10),(13398,10,11),(13493,10,12),(7133,11,11),(13669,11,12),(0x3ea85,11,36),(0x2e977,11,43),(7033,12,12),(0x4b0e0,12,43),(0x5644f,12,47),(0x1e97d3,12,52),(0x6cc52,13,36),(332,13,43),(0xae810,14,48),(0x6ccb8,14,51),(5714,15,43),(0x20ad8,16,24),(0x1a7a0,16,32),(0x3524b,16,36),(0x5a3a1,17,49),(0x3761a,17,51),(14768,18,43),(10888,22,43),(6549,23,43),(0x31723,24,47),(0x4e04a,24,49),(0x22809,24,51),(7618,27,43),(0x25aec,29,31),(0xd2225,29,35),(10509,29,43),(0x37e98,29,52),(393,31,40),(1316,31,43),(0x3a39a,31,46),(63092,31,49),(0x5717d,32,45),(0x1f8c8,32,47),(27922,32,48),(0x360ca,33,49),(0x133aa0,34,52),(82311,35,38),(0x24569a,35,45),(0x2b5026,35,47),(71795,35,48),(0xbc2c8,35,51),(29023,36,38),(26300,36,46),(0x1b7056,36,47),(16924,38,47),(11892,38,48),(620,40,43),(21181,40,52),(15257,43,45),(0xa83ef,45,49),(0xa60da,45,51),(0xba881,45,52),(0xaf096,47,48),(0x2b53f,47,49),(0x145cde,47,52),(0x794a0,48,48),(0x26920a,48,49),(76450,48,51),(0xe17c5,49,49),(0x3d9ab,49,51),(0x7be3f,49,52),(0x15a347,50,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(45707,![2,-4,3,0,-3,-1,1,-2,-1,3,-2,-2,4]),(0x24edd,![1,-1,0,-1,-1,-4,3,0,2,0,1,3,-3]),(1862,![11,-9,1,-9,-11,-40,26,-1,25,1,6,29,-29]),(664,![15,0,-30,7,-14,5,40,-4,-30,0,37,-22,-2]),(1163,![22,-25,12,0,-22,-9,10,-10,-18,40,-26,16,11]),(1100,![14,18,-27,0,-9,-8,40,-7,-15,2,17,-28,23])]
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
theorem conclusion : AffineWireTree.Solves t5572 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5572

namespace W113Vega13.C08.N5573
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5573
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5573.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x1a56724fb59f97681ac34,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,0x442b8861b909c7989778,0x1100100111200,[.raw 2 0x17df57f 8 0x13202012f020604]⟩,⟨2,0x1483ec033a55473be0f8,0x2101110000,[.raw 2 0x3fdd5ff 23 0x1310219343233322f012b01280a181410140e32034b13]⟩,⟨2,0x2b7177da26c3eecf7cc58,0x1201110000,[.raw 2 0x3f7d5ff 29 0x131020a340a330f321930052f0a2d012b081f041802140c10020e1e19]⟩,⟨2,0xc509e01723450b7293c4,0x2100111100,[.raw 2 0x3fdf55f 14 0x1320131012f0203080130020b04]⟩,⟨2,0xb5bf3c4cfcb29579e2d8,0x1001001210011,[.raw 2 0x1f7ddf5 20 0x133013201310130012f022402230e0134020704]⟩,⟨2,0x32eb6b47f7936a21aa18,0x11211000011,[.raw 2 0x3d75ff5 10 0x130012d012706013202]⟩,⟨2,0x2112ca6c3a5eca7bf15c4,0x1101001210001,[.raw 2 0x177ddfd 12 0x1320130012d022308012702]⟩,⟨2,0x5f93cd838e84c8ccb670,0x1110210001111,[.raw 2 0x15f7f55 29 0xa340a330f321930052f0a2d012b081f041802140c10020e1e19013102]⟩,⟨2,0x1e2b3502156a511be0288,0x1112010001111,[.raw 2 0x15f7f55 23 0x19343233322f012b01280a181410140e32034b13013102]⟩,⟨2,0x3b1e9fd4c20cb82bed9c4,0x120100111100,[.raw 2 0x37df55f 23 0x1e34192e012b0c20021d021a0a180a10020f3c13013002]⟩,⟨2,0x25aff5d35161073fbaf8,0x1102001011011,[.raw 2 0x17fdd75 27 0x1330214340f310530142f05250a2402190418020f020e0a071917]⟩,⟨2,0x3fcc6d57ff2ad4d1e0dc,0x1101201010001,[.raw 2 0x177ddfd 10 0x1320130012d06012702]⟩,⟨2,0x56970e10fea0257323994,0x1021011010011,[.raw 2 0x1f75df5 23 0x3230012b02210a2002190a1802140c0d28013713013402]⟩,⟨2,0x2b98290908a32d762608,0x11011000211,[.raw 2 0x3d75ff5 8 0x12f020604013202]⟩,⟨2,0x572c6793e2d736558380,0x1110201001011,[.raw 2 0x15fdf75 18 0x1340133013002240801320131012f020708]⟩,⟨2,0x13d7c358d72ad88e6b1f0,0x110210000111,[.raw 2 0x35f7fd5 16 0x12f0224020b06013201310130020308]⟩,⟨2,0xd1f1b76e528f29309bd0,0x110210001111,[.raw 2 0x35f7f55 38 0x1934323301fa2f01c82d192c0b2b0128781f0a180a1401be1002ac0303f41901320131013006]⟩,⟨2,0x3017915db2c4f665670c,0x10210101110,[.raw 2 0x3df7757 10 0x1270201320130012d06]⟩,⟨2,0x2aaf97453486ad765fd8,0x120100101110,[.raw 2 0x37df757 13 0x1340201041930012b01261907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5573.length) := [(0x15ad278715fc9ae624298,1,23),(0x1ed7d34366345ee016e7c,1,42),(0x19f2f9d19ae93e85316bc,3,38),(0x181601a475461c258b490,13,31),(0x16caa0241b583d5895ac,13,40),(0x3a6648d846ca47e18fd44,13,48),(0x1d17f9106ce96917c79ce,13,51),(0x67b47984e366a64966130,14,45),(0x29004b4b8b1ded77853cc,14,47),(0x3adf9f54147b75c939c6a,14,51),(0xa564c566c54c9dc44c40,15,16),(0x34fbc0695a6c284e17bb4,15,24),(0x2745b0cbef09cd548ea40,16,16),(0x23a4d69730c4738154360,16,24),(0x5e4b2176eedfe38cc604,16,43),(0x5a8a141758103e5baa714,17,49),(0x64a20ad6b64b64b318770,17,51),(0x850c591a2f53c0c46ce,18,43),(0x2e19cf9eac8703ba0c1dc,20,24),(0x38a69ce23da6e1f5295f8,20,25),(0x8a9197e11aeeb13bdb2,20,43),(0x74efc817ab5451d25abdc,20,48),(0x224bfae24911de6f1de4,21,24),(0x5074f837b0f172b0b5684,21,47),(0x163e005e0b3c637d73188,22,36),(0xd9530cf616e56c1b275c,23,49),(0xb78f533e442ba91cc8e2,23,51),(0x6e8f0415b21bd167b4b4,24,25),(0xba5bd87bacafd2c7e694,24,32),(0x175c2b792dbb88441ba8,24,40),(0x1ce4ca6f25ab48d6f3e,24,41),(0x6e28ea8bba42adf3d83a,24,50),(0xb58e5145ce9747b78dc8,25,26),(0x93bd2fd1e9e28ec73924,25,45),(0xa2df22e90904ed27d21bc,25,47),(0x340818c40b3d0a934a46c,25,49),(0x65de8e63b01d8a2bfd2e6,25,51),(0x10863b82f92082fda65c4,25,52),(0x2f1bcfc3d0a947f2e5c08,26,36),(0x3e03715480bd0edb82792,26,51),(0x197e8fdd1610f600c04,27,51),(0x5d1ba52fa49f7145c6a0,28,43),(0x17c748b9b139acad2b6a8,29,30),(0x2e41ac0a57ef991e51c,29,43),(0x9cff8cfca19604dd2ab8,30,31),(0x27981be8295fbb43f0adc,30,45),(0x11864f5e4e0de4e9ddf08,30,47),(0x1e1ec6793470b541a8a3c8,30,52),(0x63765be0e83be2cc7230,31,31),(0x4a01622cbdde21f2586a8,31,47),(0xd4f611e375f92c0849c,32,43),(0x8ed6c7793bf8db62a03fc,33,51),(0x89bb1e6ce33a879ddf6c,36,41),(0x8ef4df333612efc62130,36,42),(0x2a160ad44f12f137a37,38,43),(0x8e335180f9dcf8986cec,38,47),(0x69664fe5cb48c14f5eb8,38,48),(0xe69e45fc14c0ceafbfca,38,49),(0x148b80066cd66aef759e0,38,51),(0x8a6e03804bbd37b6a5c8,38,52),(0x1b03f35b2114ae44fc130,39,39),(0x93a144fad56cb93057e,40,43),(0x63a7be1b0ac87441c61c,40,47),(0x10a366befa8ecd3015bc,41,43),(0xc936f2bc72d47dc023ed,41,51),(0x2ac14c68ab3e505c1e,42,47),(0x68f8e12590a631572efe,42,50),(0x5271b6db6fabeb759443,43,44),(0x1635223e86894b851ccb9,43,50),(0x155a27a50b9f37c965fd,43,51),(0x77371dbad891eff2e63b,43,52),(0x1c1986169c23c7df1c6374,49,49)]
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
theorem conclusion : AffineWireTree.Solves t5573 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5573

namespace W113Vega13.C08.N5577
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5577
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5577.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xe4c4ce95ed146b9cd8,0x1100100121100,[.raw 2 0x17df75f 25 0x132020a360f3514310a300f2f052e0527021f021a060d1e15]⟩,⟨2,0x896073447ba841e68,0x1100100111200,[.raw 2 0x17df57f 8 0x13202012f020604]⟩,⟨2,0x62f4fdaf297f7ad20,0x2101110000,[.raw 2 0x3fdd5ff 14 0x1310201320130012f020b02030a]⟩,⟨2,0xa248078aa44c421b08,0x1201110000,[.raw 2 0x3f7d5ff 31 0x131020f3637342330052f282d012b1a1f021d101a08182a100e0d78037d1b]⟩,⟨2,0xe10cea0474a7bace28,0x1101210000,[.raw 2 0x3f5ddff 29 0x131020f35062b01dc230621161f061a1c161c125e102c0e320301eb17]⟩,⟨2,0x18943d20ac948d4ff28,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,0x75e6b0128cee109790,0x11011020011,[.raw 2 0x3d75ff5 25 0xa360f3514310a300f2f052e0527021f021a060d1e15013202]⟩,⟨2,0xf076a5258b4c80f4f8,0x1201111000,[.raw 2 0x3f7d57f 34 0x13102030419364b342d2f2d2d012b2824141f021b14190a183010080e140d01911b]⟩,⟨2,0x857bea85627481fa90,0x20110101100,[.raw 2 0x3fd775f 12 0x13302030401320130012e06]⟩,⟨2,0x56489b45a5607dc28,0x1101201011011,[.raw 2 0x177dd75 14 0x1360130012d020b02030a013302]⟩,⟨2,0x53ac7ab8b0e23cd900,0x121001010011,[.raw 2 0x377ddf5 12 0x12e02013301320130020308]⟩,⟨2,0x7b1d79ac7a9466c010,0x1121001010011,[.raw 2 0x177ddf5 12 0x1320130012e060133020304]⟩,⟨2,0xae9c08d4a7c702f368,0x1110210000111,[.raw 2 0x15f7fd5 34 0x19364b342d2f2d2d012b2824141f021b14190a183010080e140d01911b0131020304]⟩,⟨2,0x46fda14365d57e3308,0x120100110100,[.raw 2 0x37df5df 12 0x1330132012e060130020304]⟩,⟨2,0x218c646abe485a8ad8,0x120100111100,[.raw 2 0x37df55f 12 0x1330132012e020308013002]⟩,⟨2,0xc7f6f11bb1f502a8,0x11211000011,[.raw 2 0x3d75ff5 10 0x130012d012706013202]⟩,⟨2,0x121fe7455ee0e0b6e8,0x1101001211011,[.raw 2 0x177dd75 16 0x1360130012d0223020b02030c013302]⟩,⟨2,0x4196fc78d4bf347088,0x110110201100,[.raw 2 0x35d7f5f 16 0x133020b02030601360130012d022308]⟩,⟨2,0x63004f5cc9def1bc80,0x1101001211001,[.raw 2 0x177dd7d 16 0x1320130012d022302030a0133020104]⟩,⟨2,0xd2998fa347575a1cc8,0x1001001210011,[.raw 2 0x1f7ddf5 16 0x1360130012d0223080133020b020306]⟩,⟨2,0x17d06c2fb868291d88,0x1110010021111,[.raw 2 0x15f7f55 29 0x2336283505342332232f012b0221041a0e100c0e100d3c034b19013102]⟩,⟨2,0x310433e526d77a4a58,0x111211000001,[.raw 2 0x3575ffd 14 0x1330130012d020b02030a013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5577.length) := [(0xb196ed95691af52fe0,1,29),(0x3060fb337c254705a20,1,30),(0x120cf7053f7b48fe880,1,31),(0x25c0339d71f75a5abe8,1,46),(0xc202719c9b411ef640,3,20),(0xafdb6b2cb8628013b0,3,24),(0x701b7ddd0c1b5aa9020,3,30),(0xa75749d99d03d4f9c8,3,38),(0x17fae51f6dba3d82b0,3,40),(0xcc1a0cfb80d423a2a0,3,41),(0x11dfda956a598dedb22,3,43),(0x4236a5304c59e2cc48,11,43),(0x110bab431499d8552f8,13,53),(0x2389cc421e0a6e3730,14,25),(0x4591f4897103743a820,14,45),(0x33f7c8d324d0fc0bf68,14,48),(0x285091c7cafbda770b0,16,16),(0x6aeb33e06b3f8862b0,16,43),(0x1fab5b815a4c39a10b8,16,47),(0x25b00fc8cbdca2da9f0,16,51),(0x36d5ccb8772c7a852a0,16,53),(0x314cc99370ad6595c0,17,25),(0x5a6d16616f8e0f806,18,43),(0x140720ebdae8d3a66a8,18,47),(0x10695b5e5398c20f4b0,18,54),(0x23d3eb89b1c11674108,19,47),(0x4f5beed1db563167a60,19,54),(0x6c526e30e1259228c70,20,35),(0x8e916e5372e01b3480,20,49),(0x12f91bdeec160008918,22,54),(0x2f89abfc8bf5f24300,24,24),(0x42f8c8272fc4294f360,24,35),(0x4b160e1d8abee64726,25,43),(0x76d82df75de6dda780,25,46),(0x17bc4352f83cdc800b8,25,47),(0x38663fdb38f5a0aa608,25,48),(0x83c48a0e38e106fbd0,25,54),(0x15d1eced4541f752bd0,28,47),(0x2561546720898a5fb60,29,49),(0x3497bfcbd284be86c00,29,53),(0x51defcdd7b303f716b0,30,45),(0x76d82df75de6dda780,30,47),(0xd82017320805ed428,30,49),(0x2372ace1106e3085db8,31,52),(0x1b07eb2298df7f3b0b0,31,54),(0x3225fcf193ce005b38,34,43),(0x14d5770cc6454bdf56,35,43),(0x6afb0c7454edccd77f8,35,45),(0x443dd03ad979c7827b0,35,47),(0x2d100db543110857c18,35,52),(0xc4b4b4870e3f96c,38,49),(0x7000451da65fcb19f,40,43),(0x5002a2c7be01676534,40,49),(0xe465f52e530097074,42,54),(0x4eaeeee2706860c1d6,43,45),(0x238d704728fc1ebc15,43,47),(0x380ca90b8d1d765798,43,48),(0x431bf6b4624cf0f547,43,52),(0x38150dcc34a6c96fb5,43,53),(0x3f6c69f6eeeb5be09c4,45,45),(0x76a2b93c7f80076c974,45,46),(0x103eafad25b885b0b440,45,50),(0x2c6e09f9b3edf926be0,47,48),(0x6259dda1aec27066338,48,48),(0x73be4145cd197e6eeb0,48,54),(0x8107e082e1830b0e220,49,49),(0x4e7c13788b03ed30818,50,50),(0x55e29f9e42b17b60c94,51,51),(0x57cdbccf5b7421031a4,52,54),(0x1113f84b4a2c8619248,54,54)]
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
theorem conclusion : AffineWireTree.Solves t5577 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5577

namespace W113Vega13.C08.N5578
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5578
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5578.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,3145,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,38417,0x1200100111100,[.raw 2 0x1fdf55f 8 0x132020136020104]⟩,⟨2,7212,0x1100100121100,[.raw 2 0x17df75f 30 0x1320237353c313730372f012b052702210a20021a0a180e0d0196017319]⟩,⟨2,69126,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013202]⟩,⟨2,0x1c3ef,0x1002100111100,[.raw 2 0x1fdf55f 16 0x23201310130012f02030a0136020104]⟩,⟨2,0x250b2,0x2101110000,[.raw 2 0x3fdd5ff 14 0x1310201320130012f020b02030a]⟩,⟨2,22021,0x2101111000,[.raw 2 0x3fdd57f 14 0x13102030401320130012f020b08]⟩,⟨2,9218,0x1201110000,[.raw 2 0x3f7d5ff 29 0x1310232341e301e2d012b0221141f0c1a0a1822100a0d640328016919]⟩,⟨2,90205,0x120100111100,[.raw 2 0x37df55f 12 0x1330132012e020308013002]⟩,⟨2,85624,0x1110210001111,[.raw 2 0x15f7f55 29 0x32341e301e2d012b0221141f0c1a0a1822100a0d640328016919013102]⟩,⟨2,39822,0x1112010001111,[.raw 2 0x15f7f55 14 0x1320130012f020b02030a013102]⟩,⟨2,12902,0x1200100111110,[.raw 2 0x1fdf557 8 0x132020104013602]⟩,⟨2,0x2a77c,0x1121001010011,[.raw 2 0x177ddf5 12 0x1320130012e060133020304]⟩,⟨2,17167,0x211011000001,[.raw 2 0x3d75ffd 8 0x136020132020104]⟩,⟨2,71372,0x110210001111,[.raw 2 0x35f7f55 35 0x536462f4b2d032b0221201f021d021a021802163e10018c03019b1901320131013006]⟩,⟨2,5774,0x1021011000011,[.raw 2 0x1f75ff5 12 0x1300201330132012e020308]⟩,⟨2,7526,0x10110201110,[.raw 2 0x3dd7f57 12 0x1270201320130012d022308]⟩,⟨2,74407,0x1101001210001,[.raw 2 0x177ddfd 12 0x1320130012d022308012702]⟩,⟨2,4691,0x1110210001101,[.raw 2 0x15f7f5d 31 0x143605351e340f321430012b0a1f0c1802120c10020e320337190131020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5578.length) := [(3693,0,0),(5604,0,1),(5787,0,2),(6672,0,3),(5982,0,4),(5699,0,5),(6437,0,6),(7659,0,7),(6070,0,8),(6547,0,9),(7623,0,10),(6509,0,11),(6615,0,12),(3465,1,1),(6869,1,2),(0x4299b0,1,3),(5585,1,4),(6626,1,5),(6675,1,6),(6651,1,7),(6572,1,8),(6675,1,9),(6633,1,10),(6580,1,11),(6592,1,12),(0x176918,1,13),(0x4a0be,1,14),(0x195b6,1,16),(0xbcead,1,22),(0x95a24,1,26),(0x861ae,1,44),(0x21d3f1,1,45),(0x23d380,1,52),(0x1f2e9e,1,53),(0x7bfc9,1,54),(3213,2,2),(6590,2,3),(5739,2,4),(6553,2,5),(6699,2,6),(7208,2,7),(6282,2,8),(6498,2,9),(6854,2,10),(6330,2,11),(6601,2,12),(3176,3,3),(6675,3,4),(6349,3,5),(6349,3,6),(6369,3,7),(6322,3,8),(6377,3,9),(6298,3,10),(6300,3,11),(0x5f7dec,3,12),(47218,3,13),(0x4f75e,3,16),(0x125d50,3,24),(0xc9fe8,3,25),(0x14923d,3,32),(0x1cdc72,3,35),(0xd7bda,3,50),(0x19d6a0,3,51),(0x2229ff,3,53),(3724,4,4),(7697,4,5),(6341,4,6),(5687,4,7),(7654,4,8),(6229,4,9),(5973,4,10),(6935,4,11),(6297,4,12),(3819,5,5),(6649,5,6),(5005,5,7),(6579,5,8),(6498,5,9),(5337,5,10),(6875,5,11),(6760,5,12),(4329,5,43),(2630,6,6),(7639,6,7),(6308,6,8),(6438,6,9),(6395,6,10),(4655,6,11),(6719,6,12),(0x29d9a,6,16),(0x28a3e,6,52),(2366,7,7),(6658,7,8),(6126,7,9),(6672,7,10),(8800,7,11),(5303,7,12),(2944,8,8),(7573,8,9),(5706,8,10),(5232,8,11),(7543,8,12),(2513,9,9),(6594,9,10),(6862,9,11),(4896,9,12),(3355,10,10),(6358,10,11),(6711,10,12),(1354,11,11),(8437,11,12),(0x372b0,11,43),(1458,12,12),(0x2596e,12,43),(0x9843a,12,49),(8044,15,43),(68499,16,30),(0x18575f,16,35),(0xdd072,16,36),(4221,16,43),(0x2b75b,16,50),(3072,18,43),(2242,23,43),(0x3159e,24,35),(68967,24,48),(13140,25,43),(0x3e2e8,25,46),(48889,25,47),(0x1a083,25,52),(0x21400,29,35),(41171,31,52),(0x36570,32,45),(81617,32,54),(46286,35,43),(0xc0947,35,45),(0x24a768,35,47),(0x40da2,35,49),(0xb4643,35,50),(0x31e371,36,47),(0x15b047,36,50),(3173,40,43),(12370,43,52),(1974,43,53),(0xb6b02,45,53),(0x11889d,49,49),(0x19c8b,49,50),(0x62e5c,49,52),(0x93d27,49,53),(0x44cce,50,50),(0x4bcd9,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1177,![6,0,12,0,0,-11,17,-28,-11,18,0,40,-17]),(122,![5,0,5,0,2,-15,11,-8,-1,14,-6,-17,40]),(469,![2,0,13,0,-12,10,-33,11,7,8,-3,-40,-6]),(0x5db3c,![2,0,0,0,-2,-2,0,3,-4,0,3,1,0]),(295,![24,0,2,0,-23,-20,-2,27,-40,3,27,5,2]),(5075,![5,0,6,0,1,-3,-7,2,-16,25,-17,-9,40]),(686,![14,0,-34,0,-10,-29,40,26,-30,20,24,6,-6]),(788,![2,0,-5,0,12,-14,26,-29,-34,31,-1,37,40]),(142,![6,0,5,0,-8,-5,18,-40,36,-21,-8,40,-29]),(982,![21,0,0,0,-20,-40,12,13,6,6,14,-5,-2])]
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
theorem conclusion : AffineWireTree.Solves t5578 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5578

namespace W113Vega13.C08.N5580
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5580
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5580.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,43413,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,0x1b86e,0x120100111100,[.raw 2 0x37df55f 12 0x1330132012e020308013002]⟩,⟨2,96497,0x1101021011011,[.raw 2 0x177dd75 8 0x136020104013302]⟩,⟨2,67682,0x1100100111200,[.raw 2 0x17df57f 8 0x13202012f020604]⟩,⟨2,76142,0x2100111100,[.raw 2 0x3fdf55f 14 0x1320131012f0203080130020b04]⟩,⟨2,0x193e6,0x2101111000,[.raw 2 0x3fdd57f 27 0x13102030405360535053405320f2f02160210020e040d140b1915]⟩,⟨2,14202,0x1201110000,[.raw 2 0x3f7d5ff 31 0x1310246361e3523341430052f032b0a21181f061d021a021610142c107d1b]⟩,⟨2,97608,0x1110210001111,[.raw 2 0x15f7f55 31 0x46361e3523341430052f032b0a21181f061d021a021610142c107d1b013102]⟩,⟨2,67055,0x1112010001111,[.raw 2 0x15f7f55 25 0xf360535053405320f2f0a2e02160610020e1e031915013102]⟩,⟨2,27734,0x20110101100,[.raw 2 0x3fd775f 12 0x13302030401320130012e06]⟩,⟨2,15450,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013202]⟩,⟨2,2152,0x1021011000011,[.raw 2 0x1f75ff5 12 0x1300201330132012e020308]⟩,⟨2,5320,0x1112011000011,[.raw 2 0x15f5ff5 14 0x130020b0401320131012f020308]⟩,⟨2,11102,0x112011010001,[.raw 2 0x35f5dfd 12 0x1360133012e060135020304]⟩,⟨2,0x27330,0x1121001010011,[.raw 2 0x177ddf5 12 0x1320130012e060133020304]⟩,⟨2,89826,0x1101001210001,[.raw 2 0x177ddfd 12 0x1320130012d022308012702]⟩,⟨2,9109,0x110210001111,[.raw 2 0x35f7f55 35 0x5365f2f5f2d052c042b02212a1f021d02180416501001aa0301c81901320131013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5580.length) := [(1566,0,0),(1944,0,1),(3509,0,2),(3755,0,3),(992,0,4),(898,0,5),(1425,0,6),(2899,0,7),(1005,0,8),(985,0,9),(3127,0,10),(3026,0,11),(2850,0,12),(1185,1,1),(2125,1,2),(0x1f3ce6,1,3),(1912,1,4),(2303,1,5),(2277,1,6),(2339,1,7),(2257,1,8),(2305,1,9),(2286,1,10),(0x30a143,1,11),(2338,1,12),(0x2c6c9,1,14),(0xac36e,1,18),(0x59b5a,1,19),(0x1c119,1,26),(0xa277b,1,31),(0x19b65b,1,35),(0x2771ce,1,46),(0x2dae60,1,50),(0x2143aa,1,52),(0x1b768c,1,53),(0x1ad219,1,54),(1268,2,2),(2394,2,3),(2173,2,4),(1343,2,5),(1835,2,6),(2739,2,7),(1558,2,8),(936,2,9),(2992,2,10),(3240,2,11),(1521,2,12),(2077,3,3),(2950,3,4),(1433,3,5),(668,3,6),(3205,3,7),(592,3,8),(1440,3,9),(2083,3,10),(2789,3,11),(0x259719,3,12),(0x495b5,3,13),(0xff210,3,24),(0xd0621,3,32),(0x2e80e2,3,36),(0x12d743,3,49),(0x1a6e7d,3,50),(0x5c8d3b,3,51),(1264,4,4),(2783,4,5),(2297,4,6),(1585,4,7),(2428,4,8),(2885,4,9),(1255,4,10),(1575,4,11),(2210,4,12),(1687,5,5),(2742,5,6),(1886,5,7),(3392,5,8),(2643,5,9),(1601,5,10),(1537,5,11),(880,5,12),(1352,6,6),(1013,6,7),(2666,6,8),(3622,6,9),(1341,6,10),(0x3972b7,6,11),(2502,6,12),(0x11cc17,6,34),(0x123d6c,6,45),(0x64cf0,6,47),(0x92fe2,6,53),(1855,7,7),(1799,7,8),(569,7,9),(3017,7,10),(2784,7,11),(2768,7,12),(1908,8,8),(2243,8,9),(1850,8,10),(1288,8,11),(201,8,12),(2530,9,9),(992,9,10),(1171,9,11),(3508,9,12),(1498,10,10),(2830,10,11),(2481,10,12),(2058,11,11),(2202,11,12),(0x46a49,11,32),(0x361be,11,43),(3103,12,12),(0x1ff97,12,43),(28287,13,43),(23347,13,53),(8087,16,30),(24095,16,36),(11213,16,50),(29646,18,43),(0x3b002,24,35),(0x7b05c,24,36),(27499,24,43),(0x7fbdd,24,53),(31891,25,33),(0x76ddc,25,48),(5699,32,35),(0x779fd,32,45),(78574,32,53),(0x2a6a3,32,54),(0x19597,33,35),(0x2288c0,35,47),(0x7a58c,35,49),(0x1986f6,35,50),(0x2e197,35,51),(0x11d408,36,47),(0x4cd63,36,49),(2709,37,43),(1105,40,43),(171,41,43),(19528,43,44),(7139,43,45),(12534,43,52),(12072,43,53),(81424,45,49),(0x1377a1,47,48),(0x8eb30,48,53),(0xfcf56,49,49),(79502,49,50),(0x3c1dd,49,52),(0x5446a,49,53),(0xa557d,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1230,![11,0,-2,3,-3,-23,18,-19,-25,36,-3,5,40]),(1154,![7,0,27,-39,-18,10,-40,-4,9,-6,-17,-17,34]),(706,![3,0,-3,25,-8,21,-14,8,6,-26,13,-40,-8]),(2285,![13,0,21,-40,-28,-9,-2,-2,12,-25,21,9,-39]),(784,![4,0,-10,-6,-7,-3,-8,8,6,3,4,-40,34]),(2645,![10,0,-9,3,2,-29,27,0,-14,40,-17,18,23]),(259,![33,0,22,40,-16,-26,-27,33,-30,-36,24,29,29])]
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
theorem conclusion : AffineWireTree.Solves t5580 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5580

namespace W113Vega13.C08.N5581
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5581
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5581.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1bdba,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,10593,0x1100100111200,[.raw 2 0x17df57f 8 0x13202012f020604]⟩,⟨2,0x1c721,0x2100111100,[.raw 2 0x3fdf55f 14 0x1320131012f0203080130020b04]⟩,⟨2,47813,0x120100111100,[.raw 2 0x37df55f 12 0x1330132012e020308013002]⟩,⟨2,93013,0x2101110000,[.raw 2 0x3fdd5ff 14 0x1310201320130012f020b02030a]⟩,⟨2,42393,0x2101111000,[.raw 2 0x3fdd57f 14 0x13102030401320130012f020b08]⟩,⟨2,7281,0x1112011000011,[.raw 2 0x15f5ff5 14 0x130020b0401320131012f020308]⟩,⟨2,26219,0x1112011001011,[.raw 2 0x15f5f75 14 0x130020b02030601320131012f06]⟩,⟨2,0x24c42,0x1101011210001,[.raw 2 0x1775dfd 16 0x1320130012d022302070a0136020304]⟩,⟨2,57815,0x1110210000111,[.raw 2 0x15f7fd5 34 0x413564340f330f2f1e2d042b341f021b141914184210060e2e0d01d71b0131020304]⟩,⟨2,52866,0x1121011010001,[.raw 2 0x1775dfd 15 0x1930012b0126320b19090136020304]⟩,⟨2,24644,0x10110201100,[.raw 2 0x3dd7f5f 16 0x13302030401320130012d022302010a]⟩,⟨2,27308,0x20110101100,[.raw 2 0x3fd775f 12 0x13302030401320130012e06]⟩,⟨2,27969,0x10110201110,[.raw 2 0x3dd7f57 12 0x1270201320130012d022308]⟩,⟨2,0x20d18,0x1121001010011,[.raw 2 0x177ddf5 12 0x1320130012e060133020304]⟩,⟨2,44234,0x1112010001111,[.raw 2 0x15f7f55 14 0x1320130012f020b02030a013102]⟩,⟨2,22213,0x110210001111,[.raw 2 0x35f7f55 32 0x2ac2f02ac2d0b2b01280a21781f0a1a01f01004a60304d81301320131013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5581.length) := [(6830,0,0),(14319,0,1),(14113,0,2),(14514,0,3),(14971,0,4),(15021,0,5),(14015,0,6),(14151,0,7),(15298,0,8),(13838,0,9),(13744,0,10),(14381,0,11),(14324,0,12),(7377,1,1),(14624,1,2),(14375,1,3),(14486,1,4),(13595,1,5),(14555,1,6),(13562,1,7),(13615,1,8),(15905,1,9),(14107,1,10),(14362,1,11),(16377,1,12),(0x130976,1,45),(0x23d660,1,52),(0x7d42b,1,53),(6874,2,2),(14302,2,3),(14646,2,4),(15000,2,5),(13887,2,6),(14828,2,7),(14743,2,8),(13185,2,9),(14782,2,10),(13949,2,11),(13939,2,12),(7128,3,3),(0x368456,3,4),(14303,3,5),(14320,3,6),(14309,3,7),(14316,3,8),(14317,3,9),(14337,3,10),(14304,3,11),(14306,3,12),(0x1481ed,3,24),(0x18550a,3,25),(0x75e4a,3,30),(0x929fe,3,32),(0x2a2df,3,33),(19597,3,36),(0x1dc5a,3,38),(0x38f258,3,39),(0xa0ebc,3,54),(7022,4,4),(13448,4,5),(14850,4,6),(13972,4,7),(13133,4,8),(15341,4,9),(14903,4,10),(14356,4,11),(14875,4,12),(7318,5,5),(13839,5,6),(15778,5,7),(13904,5,8),(13755,5,9),(14458,5,10),(13361,5,11),(14419,5,12),(7291,6,6),(13843,6,7),(14547,6,8),(15159,6,9),(14396,6,10),(0xdbc8f,6,11),(15079,6,12),(0x9e6f5,6,35),(0x3d9b0f,6,45),(0xd5787,6,47),(7682,7,7),(15644,7,8),(12675,7,9),(13465,7,10),(14592,7,11),(12589,7,12),(0x20e7dd,7,35),(6788,8,8),(14194,8,9),(15288,8,10),(13625,8,11),(13464,8,12),(7489,9,9),(15220,9,10),(15637,9,11),(14286,9,12),(26973,9,43),(6396,10,10),(15013,10,11),(15024,10,12),(6466,11,11),(16541,11,12),(0x841f8,11,31),(40003,11,43),(0x8f658,11,50),(6892,12,12),(0x21a1b,13,25),(0x6e563,13,35),(16921,13,43),(0x1b86b,13,45),(55628,13,53),(31330,14,45),(9551,15,43),(16718,16,30),(13827,16,43),(20325,16,49),(36535,18,43),(678,19,43),(0xcc0f6,24,35),(0xf77d2,24,36),(18078,24,43),(0x601ba,24,48),(0x2a2c7,24,49),(0x2fab4,24,52),(0xba54e,24,53),(53983,25,35),(0x1dc2a,25,46),(0x186e5,25,47),(0x5a40c,25,48),(52054,25,52),(0x6f749,25,53),(0x187df,25,54),(4333,27,43),(35627,30,34),(49516,30,35),(0x2a466,30,45),(0x625a8,30,54),(0x5c0be,31,35),(0x3479d,32,45),(0x2dc79,32,53),(0x5181e,35,47),(0xbb6c0,36,54),(2410,37,43),(1507,41,43),(20264,43,45),(3364,43,52),(0x53e07,44,49),(0x880fc,44,50),(0xab21e,45,50),(0x79fab,47,48),(0x9d34a,49,49),(0x9e9f9,51,54),(0x2e240,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(481,![22,-15,40,0,-19,-4,12,-10,-15,18,-29,30,-15]),(1272,![5,-29,13,0,-18,24,-16,40,18,-35,-10,-19,-30]),(764,![17,-21,10,0,-19,-23,-3,25,-23,24,11,-40,35]),(665,![9,32,22,0,-1,37,-29,-1,-35,-32,-11,7,40]),(319,![17,17,-6,0,-17,-6,12,6,-31,-13,40,8,-29])]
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
theorem conclusion : AffineWireTree.Solves t5581 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5581

namespace W113Vega13.C08.N5582
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5582
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5582.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,90014,0x1100100121100,[.raw 2 0x17df75f 32 0x132020191344633018c30462f062b03261c21021f1e1d021502141e0d02a219]⟩,⟨2,43618,0x1100100111200,[.raw 2 0x17df57f 8 0x13202012f020604]⟩,⟨2,0x19efd,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,96253,0x11011000211,[.raw 2 0x3d75ff5 8 0x12f020604013202]⟩,⟨2,19106,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013202]⟩,⟨2,69426,0x1101210000,[.raw 2 0x3f5ddff 25 0x131020532012b2823061f061604120e10060e020d0a032815]⟩,⟨2,0x1d203,0x1201110000,[.raw 2 0x3f7d5ff 25 0x13102233223300f2f142d012b081f02141010020e28032815]⟩,⟨2,47112,0x1201111000,[.raw 2 0x3f7d57f 25 0x1310203040f320f300f2f142d012b2824021410100a0e2813]⟩,⟨2,96878,0x2101111000,[.raw 2 0x3fdd57f 14 0x13102030401320130012f020b08]⟩,⟨2,1805,0x101201010011,[.raw 2 0x377ddf5 14 0x12d020104013301320130020308]⟩,⟨2,50262,0x20110101100,[.raw 2 0x3fd775f 12 0x13302030401320130012e06]⟩,⟨2,19516,0x1101001211011,[.raw 2 0x177dd75 16 0x1320130012d0223020302010c013302]⟩,⟨2,9992,0x11211000011,[.raw 2 0x3d75ff5 10 0x130012d012706013202]⟩,⟨2,28304,0x1110210001111,[.raw 2 0x15f7f55 25 0x233223300f2f142d012b081f02141010020e28032815013102]⟩,⟨2,44870,0x1101001210001,[.raw 2 0x177ddfd 12 0x1320130012d022308012702]⟩,⟨2,23800,0x1101001211001,[.raw 2 0x177dd7d 16 0x1320130012d022302030a0133020104]⟩,⟨2,66935,0x121001010011,[.raw 2 0x377ddf5 12 0x12e02013301320130020308]⟩,⟨2,33999,0x1121001010011,[.raw 2 0x177ddf5 12 0x1320130012e060133020304]⟩,⟨2,17297,0x101201011001,[.raw 2 0x377dd7d 14 0x12d020304013301320130020108]⟩,⟨2,15278,0x1101201010001,[.raw 2 0x177ddfd 10 0x1320130012d06012702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5582.length) := [(4050,0,0),(8638,0,1),(8705,0,2),(9678,0,3),(8899,0,4),(10069,0,5),(9647,0,6),(9791,0,7),(9134,0,8),(9815,0,9),(9441,0,10),(9578,0,11),(10340,0,12),(4689,1,1),(0x1157c5,1,2),(0x190131,1,3),(9056,1,4),(9551,1,5),(9063,1,6),(9247,1,7),(9013,1,8),(9306,1,9),(9125,1,10),(9214,1,11),(0x7be3b6,1,12),(0x4a057,1,14),(0x2da26,1,24),(0x220cfd,1,35),(0xa72e4,1,47),(0x6a83d,1,50),(0x2d2b5,1,51),(4750,2,2),(9244,2,3),(8974,2,4),(9344,2,5),(9220,2,6),(9293,2,7),(9078,2,8),(9359,2,9),(9114,2,10),(9435,2,11),(9372,2,12),(4509,3,3),(16716,3,4),(9028,3,5),(8996,3,6),(8978,3,7),(9024,3,8),(9014,3,9),(9002,3,10),(9019,3,11),(0x493efb,3,12),(0xd82ac,3,25),(0x44531,3,32),(0x1f376d,3,39),(24405,3,43),(0x18801a,3,48),(0x199e1a,3,51),(0x2e5955,3,52),(3888,4,4),(9427,4,5),(9506,4,6),(9878,4,7),(10233,4,8),(9607,4,9),(9726,4,10),(9977,4,11),(8651,4,12),(3851,5,5),(10122,5,6),(8675,5,7),(9730,5,8),(8559,5,9),(9906,5,10),(8257,5,11),(9356,5,12),(3937,6,6),(9190,6,7),(8858,6,8),(9267,6,9),(8396,6,10),(9623,6,11),(8093,6,12),(4515,7,7),(8909,7,8),(9054,7,9),(8918,7,10),(9283,7,11),(9013,7,12),(93119,7,43),(4224,8,8),(9109,8,9),(8871,8,10),(8646,8,11),(9886,8,12),(4526,9,9),(9018,9,10),(9343,9,11),(8875,9,12),(4469,10,10),(8645,10,11),(9031,10,12),(5026,11,11),(9284,11,12),(3597,12,12),(0x12d3b0,12,35),(0x72048,12,52),(15539,13,43),(1423,14,43),(0xc4eb1,14,48),(51482,16,16),(0x1e067f,16,36),(46989,16,43),(0x2664a,16,51),(0x6b456,16,52),(22136,17,48),(32204,18,43),(101,23,43),(0xa766d,24,35),(0x4e311,24,49),(3490,25,43),(0x46d14,25,47),(0x5e7f8,25,49),(41888,29,31),(71227,29,33),(0xb3d6e,29,35),(0x724b4,29,52),(6091,31,43),(0x471ed,32,36),(0xbecfd,33,45),(0x4d18d,34,47),(0xe2e82,34,52),(0x50737,35,36),(0x34c965,35,47),(0x32f80,35,50),(0x74636,36,46),(0x27dcb6,36,47),(0xc550b,36,49),(801,40,43),(1453,43,43),(0x18dd8,43,48),(49867,43,50),(94687,45,46),(0x60631,45,47),(0x10c923,45,49),(0xae648,45,52),(0x670e9,47,47),(0x81347,47,49),(12420,47,52),(0x80686,48,48),(0x15446f,48,49),(0x8c119,48,52),(0x76ae4,49,49)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(42039,![2,0,3,0,-2,0,0,-1,1,3,-4,-2,2]),(456,![9,1,1,0,-18,21,-30,3,11,1,-8,11,-40]),(2409,![0,1,-6,0,-7,18,-8,-12,11,-12,18,-40,6]),(618,![22,11,6,0,-19,-40,21,-4,28,-10,18,-2,-20])]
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
theorem conclusion : AffineWireTree.Solves t5582 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5582

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve5582 : AffineWireTree.Solves t5582 goal := N5582.conclusion
theorem solve5581 : AffineWireTree.Solves t5581 goal := N5581.conclusion
theorem solve5580 : AffineWireTree.Solves t5580 goal := N5580.conclusion
theorem solve5579 : AffineWireTree.Solves t5579 goal := AffineWireTree.combine t5579 l5579 goal solve5580 solve5581
theorem solve5578 : AffineWireTree.Solves t5578 goal := N5578.conclusion
theorem solve5577 : AffineWireTree.Solves t5577 goal := N5577.conclusion
theorem solve5576 : AffineWireTree.Solves t5576 goal := AffineWireTree.combine t5576 l5576 goal solve5577 solve5578
theorem solve5575 : AffineWireTree.Solves t5575 goal := AffineWireTree.combine t5575 l5575 goal solve5576 solve5579
theorem solve5574 : AffineWireTree.Solves t5574 goal := AffineWireTree.combine t5574 l5574 goal solve5575 solve5582
theorem solve5573 : AffineWireTree.Solves t5573 goal := N5573.conclusion
theorem solve5572 : AffineWireTree.Solves t5572 goal := N5572.conclusion
theorem solve5571 : AffineWireTree.Solves t5571 goal := AffineWireTree.combine t5571 l5571 goal solve5572 solve5573
theorem solve5570 : AffineWireTree.Solves t5570 goal := AffineWireTree.combine t5570 l5570 goal solve5571 solve5574
theorem solve5569 : AffineWireTree.Solves t5569 goal := N5569.conclusion
theorem solve5568 : AffineWireTree.Solves t5568 goal := N5568.conclusion
theorem solve5567 : AffineWireTree.Solves t5567 goal := AffineWireTree.combine t5567 l5567 goal solve5568 solve5569
theorem solve5566 : AffineWireTree.Solves t5566 goal := N5566.conclusion
theorem solve5565 : AffineWireTree.Solves t5565 goal := N5565.conclusion
theorem solve5564 : AffineWireTree.Solves t5564 goal := N5564.conclusion
theorem solve5563 : AffineWireTree.Solves t5563 goal := N5563.conclusion
theorem solve5562 : AffineWireTree.Solves t5562 goal := N5562.conclusion
theorem solve5561 : AffineWireTree.Solves t5561 goal := AffineWireTree.combine t5561 l5561 goal solve5562 solve5563
theorem solve5560 : AffineWireTree.Solves t5560 goal := AffineWireTree.combine t5560 l5560 goal solve5561 solve5564
theorem solve5559 : AffineWireTree.Solves t5559 goal := AffineWireTree.combine t5559 l5559 goal solve5560 solve5565
theorem solve5558 : AffineWireTree.Solves t5558 goal := N5558.conclusion
theorem solve5557 : AffineWireTree.Solves t5557 goal := AffineWireTree.combine t5557 l5557 goal solve5558 solve5559
theorem solve5556 : AffineWireTree.Solves t5556 goal := AffineWireTree.combine t5556 l5556 goal solve5557 solve5566
theorem solve5555 : AffineWireTree.Solves t5555 goal := AffineWireTree.combine t5555 l5555 goal solve5556 solve5567
theorem solve5554 : AffineWireTree.Solves t5554 goal := N5554.conclusion
theorem solve5553 : AffineWireTree.Solves t5553 goal := N5553.conclusion
theorem solve5552 : AffineWireTree.Solves t5552 goal := N5552.conclusion
theorem solve5551 : AffineWireTree.Solves t5551 goal := N5551.conclusion
theorem solve5550 : AffineWireTree.Solves t5550 goal := AffineWireTree.combine t5550 l5550 goal solve5551 solve5552
theorem solve5549 : AffineWireTree.Solves t5549 goal := AffineWireTree.combine t5549 l5549 goal solve5550 solve5553
theorem solve5548 : AffineWireTree.Solves t5548 goal := N5548.conclusion
theorem solve5547 : AffineWireTree.Solves t5547 goal := AffineWireTree.combine t5547 l5547 goal solve5548 solve5549
theorem solve5546 : AffineWireTree.Solves t5546 goal := AffineWireTree.combine t5546 l5546 goal solve5547 solve5554
theorem solve5545 : AffineWireTree.Solves t5545 goal := N5545.conclusion
theorem solve5544 : AffineWireTree.Solves t5544 goal := N5544.conclusion
theorem solve5543 : AffineWireTree.Solves t5543 goal := N5543.conclusion
theorem solve5542 : AffineWireTree.Solves t5542 goal := AffineWireTree.combine t5542 l5542 goal solve5543 solve5544
theorem solve5541 : AffineWireTree.Solves t5541 goal := AffineWireTree.combine t5541 l5541 goal solve5542 solve5545
theorem solve5540 : AffineWireTree.Solves t5540 goal := N5540.conclusion
theorem solve5539 : AffineWireTree.Solves t5539 goal := N5539.conclusion
theorem solve5538 : AffineWireTree.Solves t5538 goal := N5538.conclusion
theorem solve5537 : AffineWireTree.Solves t5537 goal := AffineWireTree.combine t5537 l5537 goal solve5538 solve5539
theorem solve5536 : AffineWireTree.Solves t5536 goal := AffineWireTree.combine t5536 l5536 goal solve5537 solve5540
theorem solve5535 : AffineWireTree.Solves t5535 goal := N5535.conclusion
theorem solve5534 : AffineWireTree.Solves t5534 goal := N5534.conclusion
theorem solve5533 : AffineWireTree.Solves t5533 goal := AffineWireTree.combine t5533 l5533 goal solve5534 solve5535
theorem solve5532 : AffineWireTree.Solves t5532 goal := AffineWireTree.combine t5532 l5532 goal solve5533 solve5536
theorem solve5531 : AffineWireTree.Solves t5531 goal := AffineWireTree.combine t5531 l5531 goal solve5532 solve5541
theorem solve5530 : AffineWireTree.Solves t5530 goal := N5530.conclusion
theorem solve5529 : AffineWireTree.Solves t5529 goal := N5529.conclusion
theorem solve5528 : AffineWireTree.Solves t5528 goal := N5528.conclusion
theorem solve5527 : AffineWireTree.Solves t5527 goal := N5527.conclusion
theorem solve5526 : AffineWireTree.Solves t5526 goal := N5526.conclusion
theorem solve5525 : AffineWireTree.Solves t5525 goal := AffineWireTree.combine t5525 l5525 goal solve5526 solve5527
theorem solve5524 : AffineWireTree.Solves t5524 goal := AffineWireTree.combine t5524 l5524 goal solve5525 solve5528
theorem solve5523 : AffineWireTree.Solves t5523 goal := AffineWireTree.combine t5523 l5523 goal solve5524 solve5529
theorem solve5522 : AffineWireTree.Solves t5522 goal := N5522.conclusion
theorem solve5521 : AffineWireTree.Solves t5521 goal := AffineWireTree.combine t5521 l5521 goal solve5522 solve5523
theorem solve5520 : AffineWireTree.Solves t5520 goal := AffineWireTree.combine t5520 l5520 goal solve5521 solve5530
theorem solve5519 : AffineWireTree.Solves t5519 goal := AffineWireTree.combine t5519 l5519 goal solve5520 solve5531
theorem solve5518 : AffineWireTree.Solves t5518 goal := AffineWireTree.combine t5518 l5518 goal solve5519 solve5546
theorem solve5517 : AffineWireTree.Solves t5517 goal := AffineWireTree.combine t5517 l5517 goal solve5518 solve5555
theorem solve5516 : AffineWireTree.Solves t5516 goal := AffineWireTree.combine t5516 l5516 goal solve5517 solve5570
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1.H3 := by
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
    have v3354 : Valid t3354 x := by
      refine push_valid 38 t1212 ⟨negLinear l1212, true⟩ x v1212 ?_
      change 0 < evalLinear (negLinear l1212) x
      rw [evalLinear_neg, e1212]
      exact neg_pos.mpr (hneg 5294 (by decide))
    have e3354 : evalLinear l3354 x = signedMass w 3667 := eval_mask w 3667 l3354 (by decide +kernel)
    have v3355 : Valid t3355 x := by
      refine push_valid 38 t3354 ⟨l3354, false⟩ x v3354 ?_
      change 0 ≤ evalLinear l3354 x
      rw [e3354]
      exact hpos 3667 (by decide)
    have e3355 : evalLinear l3355 x = signedMass w 6520 := eval_mask w 6520 l3355 (by decide +kernel)
    have v4607 : Valid t4607 x := by
      refine push_valid 38 t3355 ⟨negLinear l3355, true⟩ x v3355 ?_
      change 0 < evalLinear (negLinear l3355) x
      rw [evalLinear_neg, e3355]
      exact neg_pos.mpr (hneg 6520 (by decide))
    have e4607 : evalLinear l4607 x = signedMass w 2364 := eval_mask w 2364 l4607 (by decide +kernel)
    have v5515 : Valid t5515 x := by
      refine push_valid 38 t4607 ⟨negLinear l4607, true⟩ x v4607 ?_
      change 0 < evalLinear (negLinear l4607) x
      rw [evalLinear_neg, e4607]
      exact neg_pos.mpr (hneg 2364 (by decide))
    have e5515 : evalLinear l5515 x = signedMass w 880 := eval_mask w 880 l5515 (by decide +kernel)
    have v5516 : Valid t5516 x := by
      refine push_valid 38 t5515 ⟨l5515, false⟩ x v5515 ?_
      change 0 ≤ evalLinear l5515 x
      rw [e5515]
      exact hpos 880 (by decide)
    exact solve5516 x (fun j => hw.nonneg _) (weights_mass w hw) v5516
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1.H3 := W113Vega13.PhysicalCase.solution
