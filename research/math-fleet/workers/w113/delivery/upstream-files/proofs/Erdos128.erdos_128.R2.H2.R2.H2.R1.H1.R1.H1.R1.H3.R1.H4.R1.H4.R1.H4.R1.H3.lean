import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1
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
def t5776 := AffineClosure.negative t3354 l3354
def l5776 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t5954 := AffineClosure.negative t5776 l5776
def l5954 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t6116 := AffineClosure.negative t5954 l5954
def l6116 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t6117 := AffineClosure.positive t6116 l6116
def l6117 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,1]
def t6118 := AffineClosure.positive t6117 l6117
def l6118 : Linear 13 := ![-1,1,1,1,-1,1,1,1,-1,1,-1,-1,1]
def t6119 := AffineClosure.positive t6118 l6118
def l6119 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t6120 := AffineClosure.positive t6119 l6119
def l6120 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6121 := AffineClosure.positive t6120 l6120
def t6122 := AffineClosure.negative t6120 l6120
def t6123 := AffineClosure.negative t6119 l6119
def t6124 := AffineClosure.negative t6118 l6118
def t6125 := AffineClosure.negative t6117 l6117
def l6125 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t6126 := AffineClosure.positive t6125 l6125
def t6127 := AffineClosure.negative t6125 l6125
def l6127 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t6128 := AffineClosure.positive t6127 l6127
def l6128 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,-1,1,-1,1,-1]
def t6129 := AffineClosure.positive t6128 l6128
def l6129 : Linear 13 := ![-1,1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t6130 := AffineClosure.positive t6129 l6129
def t6131 := AffineClosure.negative t6129 l6129
def t6132 := AffineClosure.negative t6128 l6128
def l6132 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,-1,1,1,1,-1]
def t6133 := AffineClosure.positive t6132 l6132
def l6133 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t6134 := AffineClosure.positive t6133 l6133
def t6135 := AffineClosure.negative t6133 l6133
def l6135 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,-1,1,-1]
def t6136 := AffineClosure.positive t6135 l6135
def t6137 := AffineClosure.negative t6135 l6135
def t6138 := AffineClosure.negative t6132 l6132
def t6139 := AffineClosure.negative t6127 l6127
def l6139 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t6140 := AffineClosure.positive t6139 l6139
def l6140 : Linear 13 := ![-1,1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t6141 := AffineClosure.positive t6140 l6140
def l6141 : Linear 13 := ![1,-1,-1,1,1,-1,-1,-1,1,-1,1,1,-1]
def t6142 := AffineClosure.positive t6141 l6141
def l6142 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t6143 := AffineClosure.positive t6142 l6142
def l6143 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,1]
def t6144 := AffineClosure.positive t6143 l6143
def l6144 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,1,-1]
def t6145 := AffineClosure.positive t6144 l6144
def t6146 := AffineClosure.negative t6144 l6144
def t6147 := AffineClosure.negative t6143 l6143
def t6148 := AffineClosure.negative t6142 l6142
def l6148 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t6149 := AffineClosure.positive t6148 l6148
def t6150 := AffineClosure.negative t6148 l6148
def t6151 := AffineClosure.negative t6141 l6141
def t6152 := AffineClosure.negative t6140 l6140
def l6152 : Linear 13 := ![1,1,-1,-1,1,-1,-1,-1,-1,1,1,1,1]
def t6153 := AffineClosure.positive t6152 l6152
def l6153 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t6154 := AffineClosure.positive t6153 l6153
def l6154 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,1]
def t6155 := AffineClosure.positive t6154 l6154
def t6156 := AffineClosure.negative t6154 l6154
def l6156 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,1,-1,-1,-1,1]
def t6157 := AffineClosure.positive t6156 l6156
def l6157 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,-1,-1,1]
def t6158 := AffineClosure.positive t6157 l6157
def l6158 : Linear 13 := ![-1,1,-1,-1,1,1,1,-1,1,-1,-1,1,-1]
def t6159 := AffineClosure.positive t6158 l6158
def t6160 := AffineClosure.negative t6158 l6158
def l6160 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t6161 := AffineClosure.positive t6160 l6160
def t6162 := AffineClosure.negative t6160 l6160
def t6163 := AffineClosure.negative t6157 l6157
def t6164 := AffineClosure.negative t6156 l6156
def t6165 := AffineClosure.negative t6153 l6153
def t6166 := AffineClosure.negative t6152 l6152
def l6166 : Linear 13 := ![-1,1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6167 := AffineClosure.positive t6166 l6166
def t6168 := AffineClosure.negative t6166 l6166
def t6169 := AffineClosure.negative t6139 l6139
end W113Vega13.C08

namespace W113Vega13.C08.N6121
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6121
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6121.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x56bab,0x200100111100,[.raw 2 0x3fdf55f 8 0x13102012f020c04]⟩,⟨2,0x1e3c3,0x1200100111100,[.raw 2 0x1fdf55f 8 0x132020204012f02]⟩,⟨2,99790,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,20550,0x1010210101100,[.raw 2 0x1df775f 10 0x12e020a04012d020104]⟩,⟨2,0x323ca,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,84094,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,37774,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,56536,0x101201010011,[.raw 2 0x377ddf5 10 0x12d020104012e020a04]⟩,⟨2,16400,0x111021010011,[.raw 2 0x357ddf5 23 0x7d3401962f062b01263c1e3c1d0a1a3c0d02ac11012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6121.length) := [(2867,0,0),(6746,0,1),(5224,0,2),(6799,0,3),(7517,0,4),(7370,0,5),(7293,0,6),(8291,0,7),(6477,0,8),(7244,0,9),(7372,0,10),(5524,0,11),(6698,0,12),(3049,1,1),(5300,1,2),(6743,1,3),(7463,1,4),(8346,1,5),(7819,1,6),(6311,1,7),(6495,1,8),(9116,1,9),(5248,1,10),(5866,1,11),(7508,1,12),(0x27e070,1,35),(85860,1,46),(1977,2,2),(6826,2,3),(8445,2,4),(8339,2,5),(7145,2,6),(7879,2,7),(6942,2,8),(7224,2,9),(7784,2,10),(5696,2,11),(5650,2,12),(3449,3,3),(6816,3,4),(6848,3,5),(6842,3,6),(6859,3,7),(6893,3,8),(6824,3,9),(6832,3,10),(6851,3,11),(6861,3,12),(0x80e70,3,13),(0xab9ac,3,14),(0x8619a,3,15),(0x828b7,3,19),(0x62e6e,3,25),(0x3692d,3,27),(0x432c9,3,31),(0x5bdc2,3,44),(0x173d4a,3,45),(0xc7463,3,49),(0x39b72e,3,52),(0x238b59,3,53),(2955,4,4),(6795,4,5),(6386,4,6),(5713,4,7),(6953,4,8),(6684,4,9),(6317,4,10),(7629,4,11),(6842,4,12),(2396,5,5),(6544,5,6),(7334,5,7),(6256,5,8),(5449,5,9),(6992,5,10),(7321,5,11),(8325,5,12),(3076,6,6),(7057,6,7),(6754,6,8),(6230,6,9),(7073,6,10),(7197,6,11),(6890,6,12),(0x43b86a,6,49),(0x2392a7,6,51),(0x49ae9,6,52),(1977,7,7),(7260,7,8),(8891,7,9),(4105,7,10),(8188,7,11),(8385,7,12),(3469,8,8),(6049,8,9),(7719,8,10),(7139,8,11),(6627,8,12),(2664,9,9),(7872,9,10),(6143,9,11),(7172,9,12),(2692,10,10),(8658,10,11),(7550,10,12),(0xe5c48,10,50),(0x4f588b,10,51),(3024,11,11),(4905,11,12),(0x1d225,11,46),(2361,12,12),(38433,12,43),(0x6480b,15,46),(0x1f33a,17,46),(1793,18,43),(0x35562,20,29),(75224,20,50),(36305,21,43),(63351,22,33),(8076,22,43),(0x2a10d,22,48),(0x3b5cd,22,50),(0x615e3,22,51),(0x832ff,22,53),(0x23691,24,35),(0x6e17c,26,46),(29411,28,43),(94631,29,29),(88662,29,32),(41926,29,43),(0x447b1,29,44),(0x28b31,29,45),(0x6284d,29,48),(0x1633cf,29,49),(0x39871,29,51),(0x148b0b,29,53),(0xeb78f,32,46),(40778,33,48),(0x264b0c,34,46),(0x307d92,35,45),(0x57a78b,35,49),(0x7d016,35,51),(0x16a98b,35,52),(0x278c13,35,53),(0x1161cc,36,49),(0x2a0db4,36,51),(0x271696,36,53),(9039,37,43),(0x850cb,39,53),(871,40,43),(8796,41,46),(25196,43,47),(11882,43,48),(0x230b5,43,50),(0x883d3,44,46),(0x1a9fa7,46,49),(0x930c5,46,50),(0x3b90f,46,52),(75205,48,49),(0x4774f,48,51),(0x237f72,48,53),(0xa800a,50,51),(0x1c3c67,50,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(104,![35,-6,36,0,-32,9,-4,-40,5,16,-25,21,-4]),(311,![7,16,8,0,-4,-32,-6,13,-23,-37,-8,39,40]),(279,![5,-7,5,0,-12,-13,-26,-4,28,-29,40,14,-30]),(1244,![11,-24,25,0,-8,8,32,-36,20,40,-34,-9,-9]),(891,![23,10,40,0,-24,-19,-3,8,-2,-17,4,5,-29]),(945,![2,8,-17,0,-8,37,-26,-14,19,2,7,0,-40]),(531,![22,29,40,0,-14,-36,-18,-22,1,-21,-13,33,37]),(1145,![3,30,11,0,-3,-18,-10,40,-5,-36,38,-20,-26]),(689,![38,-38,14,0,-40,-32,27,25,2,21,-7,-6,-13]),(612,![15,40,-14,0,-6,5,3,21,-19,25,-23,-33,29])]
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
theorem conclusion : AffineWireTree.Solves t6121 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6121

namespace W113Vega13.C08.N6122
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6122
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6122.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xf3878a9465716dad2f8,0x200100111100,[.raw 2 0x3fdf55f 8 0x13102012f020c04]⟩,⟨2,0x3739571099c6d4ee658,0x1200100111100,[.raw 2 0x1fdf55f 8 0x132020204012f02]⟩,⟨2,0xfdc649d877b8a86bf98,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x4d520820ea81b79b7f8,0x1010210101100,[.raw 2 0x1df775f 10 0x12e020a04012d020104]⟩,⟨2,0x22502a078818c8b34e0,0x1011011200011,[.raw 2 0x1d75ff5 10 0x135020a020606013102]⟩,⟨2,0xaf7b9cafb974518cd60,0x1000120111100,[.raw 2 0x1fdf55f 23 0x322e012b02210a2002190c1802100a0d28013713012f02]⟩,⟨2,0x78229d84c9d9ee67fd0,0x110101011102,[.raw 2 0x35ddd5f 28 0x7d304b2e062b01265a211e201e140a1214110a0e640c01e117013502]⟩,⟨2,0xf08d536968be88c18,0x1001010100012,[.raw 2 0x1f777f7 28 0x135027d304b2e062b01265a211e201e140a1214110a0e640c01e117]⟩,⟨2,0xd4e7e8f331cc43f1060,0x1001010101012,[.raw 2 0x1f77777 25 0x13502030401962e072b012a01260a213c203c1d3c0e01af11]⟩,⟨2,0x298403e084dc2e2f910,0x100101211100,[.raw 2 0x37ddd5f 10 0x1310206040135020a04]⟩,⟨2,0xe5df3e5fc9bcaab1050,0x1001010200011,[.raw 2 0x1f77ff5 24 0x13502012a022903261e2166200a1e141a0a160a12029813]⟩,⟨2,0x40469bf5d69a9bb1f38,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13402012f022404]⟩,⟨2,0x2c8aaa42cf022cf3790,0x111021010011,[.raw 2 0x357ddf5 23 0x7d3401962f062b01263c1e3c1d0a1a3c0d02ac11012e02]⟩,⟨2,0x10e99144c49a9302c7a0,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,0x19841629dbbf3e428e0,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0xc5a59442d74c8faa50,0x11011200111,[.raw 2 0x3d75fd5 29 0x2d332d312d30052f052c022b32270220121d021b021a2a156919013202]⟩,⟨2,0x50ae512ed32db175e0,0x211011000111,[.raw 2 0x3d75fd5 29 0x5342d332d312330142f022b28270420101d061b0216260e6e19013202]⟩,⟨2,0x378884545124d506d90,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x42d4f43aaf8c7716158,0x1001011200011,[.raw 2 0x1f75ff5 10 0x1350206040131020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6122.length) := [(0x589b2cfbc9dc07e546a0,3,13),(0x320bb7c3bd540207e870,3,15),(0x23f95b8d38bf3f93aca0,3,16),(0x1660c2a83f8775e37510,3,22),(0x1fa060d2e415ac933750,3,26),(0x31b9785acd000f38bc70,3,31),(0x861c70dffb6f41f60f0,3,33),(0x9ba9dad44554d6d510,3,40),(0x3854f0a04a8a2d4c750,3,43),(0x33e63645c3d232e9b70,6,20),(0x57acc0729a4beb40354,12,43),(0x4c4e57a13d1713faa0,13,13),(0x1347b539f1144af9e40,13,43),(0x249bd83f8d657ad93a88,13,48),(0x3bb6bab5013611c74200,13,50),(0x10263fc1cfec80e45bf0,13,51),(0x1564253fef1e51939e90,14,14),(0x9764c56d977f7982cc0,14,31),(0x360140d5e6a7f8d8340,14,33),(0xbb7c309b45fe2b4614,14,43),(0x765021c4246de5be680,14,46),(0x38e19b3e04ab8743b338,15,46),(0x1e853313696c743b9bb8,15,50),(0x49a293394bf072f8cc0,17,17),(0x34319ae93383f7cb140,17,29),(0x1fdfca10abdd02cddb0,18,22),(0x752462cc399a2ef800,18,43),(0x214d97fd9a607552d770,18,51),(0x5b9bb6dadf342221cc8,18,52),(0x8a9e7d2c59873420430,20,32),(0x11768c8ed6b7c8bcfd0,20,43),(0xbb3b5b9e535f7618af0,20,45),(0x2d8424dc958cd125ef8,20,46),(0x76b13ca5e4bd8a41f1e,20,48),(0x77fb4adfa08fefd1bb0,21,29),(0x474990f7cd35c33b300,21,48),(0xc7e30c8b806fa8eba10,22,29),(0x79bbf23fa4351d4b380,22,45),(0x1fbd48e2b99271ed6a0,22,48),(0xeb8b9b631702589ee20,24,32),(0xda61b540a47c51b668,24,43),(0x102687a82216c0fd3270,24,51),(0x4f2a246962bae81a6f0,25,51),(0x16dbfa28ab330d998c60,25,52),(0x28ee6809763999feae8,25,53),(0x519b93e9567273a25c0,26,50),(0x8435257e19631643f18,26,51),(0x2efed8b5a7e1d444f6c8,26,53),(0x142f81b83e27d817a050,29,29),(0xb0c8cac74db3404978,29,43),(0x6a2c5af55eaf7bcc158,29,44),(0x45b34967d570b614efa0,29,45),(0x320e3fe41e547b7abf28,29,51),(0x6de3766b2708495b6b6,30,48),(0x1ac34254bdf5b1c7748,30,50),(0x7ef7c57693a1f998670,32,32),(0xb9d4bc7aa117dad2010,32,45),(0xc2320bbf9b5346658e8,32,46),(0x2b167e547fa0d83eb658,32,48),(0x29e446cde56a35c66ec8,32,50),(0x27d62df6db57de61a60,33,33),(0x690109c624cbbb657f8,38,46),(0xe2185012d6b0f84708,38,48),(0x1943f6a6930ba5903169,39,48),(0x2fa99ac37dcef4bb06,40,43),(0x42e27a205388d37c938,40,51),(0x509f30df5ca7496ac0,41,48),(0x4d4917dc58d2dea28,43,43),(0x624e99632954baed98c,43,45),(0x3f78f9627ec7b281391,43,48),(0x46f08d3d9780d6ab9f0,43,50),(0x190979ff0b0772bc4664,44,44),(0x4bd16d3252c2ca5f9eb0,45,49)]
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
theorem conclusion : AffineWireTree.Solves t6122 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6122

namespace W113Vega13.C08.N6123
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6123
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6123.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x24b3fc78b20b0fd8296ba0,0x111021010011,[.raw 2 0x357ddf5 27 0xa330a31282f012b0a270620021e061d021a0618100d3717012e02]⟩,⟨2,0xb788e41c36525c5aaea3d2,0x110201010001,[.raw 2 0x35fddfd 15 0x1934012b01261907012e0209020106]⟩,⟨2,0xa7cb8e6d72875945c9160e,0x200100111100,[.raw 2 0x3fdf55f 25 0x131020f340a330a320a30052e052d04160214040e0a0d2315]⟩,⟨2,0x8399633562f3c9bddf2814,0x1000120111100,[.raw 2 0x1fdf55f 23 0x322e012b02210a2002190c1802100a0d28013713012f02]⟩,⟨2,0x39fa23b683c370d7480394,0x100100211100,[.raw 2 0x37dfd5f 29 0x131024b34323332323230012b012828190a161e15141401960a01af17]⟩,⟨2,0xad1d4f5aad3e3296426b6,0x111021010001,[.raw 2 0x357ddfd 13 0x192f012b01261907012e020104]⟩,⟨2,0x25c69cefa204e1c7620b1a,0x1001210101110,[.raw 2 0x1f77757 15 0x12e02090201061934012b01261907]⟩,⟨2,0x46381210e3de701d9f7e3c,0x1001010111002,[.raw 2 0x1f7757f 29 0x19632019630062b01280a1a3c193c183c1602ac0302c5130134020204]⟩,⟨2,0x3ca491224f2f91db618f52,0x1211011000011,[.raw 2 0x1d75ff5 25 0xf340a330a320a30052e052d04160214040e0a0d2315013102]⟩,⟨2,0xd47e7774c2ae940391d32,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x3af9480262cd116017b50e,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x329f33fce65c97b5c5aa7a,0x110101001012,[.raw 2 0x35ddf77 23 0x1340203040d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,0xafe0559f9b7fc6ac35e30,0x110101000112,[.raw 2 0x35ddfd7 29 0x134020204019632019630062b01280a1a3c193c183c1602ac0302c513]⟩,⟨2,0x134247a8189985cf35291e,0x101201010011,[.raw 2 0x377ddf5 10 0x12d020104012e020a04]⟩,⟨2,0x141a4a6e8c87ed81ee6244,0x211011000111,[.raw 2 0x3d75fd5 27 0x193319311930052f012b192702200a1d021b021a160e3c17013202]⟩,⟨2,0x1b0194e8e464db2df3cb36,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0xb2b22ef3e144d736edd8,0x1200100111000,[.raw 2 0x1fdf57f 27 0x13202193319311930052f012b192702200a1d021b021a160e3c17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6123.length) := [(0x3d3c1086b8d4848771cfb8c,3,13),(0x736874333148937d604cf4,3,31),(0x2cdfd06b0849353a4ecb50,3,40),(0x7aa1a296e48de878b9a18,13,14),(0x801c47d4253000c62f024a,13,48),(0x15f549fa18fa27ae63ece5a,13,50),(0xd644b9af8a6b93e848d0e0,13,51),(0xadeaf5f977539e07b3772c,14,14),(0xf2d6b2d52986f5db5cc14,14,43),(0x7e39c06ff62badca7677bc,14,48),(0xa6f49ffdb7d9c41aaaf628,14,52),(0x40ababaa4be03e0cd28e86,15,46),(0xc0e0ac121c0c434bc5655e,15,50),(0x1c777310bafdc87958bb70,17,17),(0x2fd51c4c2c2a4b0f81e64c,17,29),(0x46aded1957b24f1e588b4,17,35),(0xafc5049d6cf132f427672,17,49),(0x9a29405988e440fcea5648,18,32),(0xc11498200b724fcc9c14e,18,43),(0x13e33e2169a45fbe989e6e,19,49),(0x8d71fda1152fefbef8205a,19,51),(0x134c3601b37b0627fc1bcc,20,20),(0x70fe6a4aa711d3f02da4,20,21),(0x1108475385949fa63e7510,20,23),(0x36881790e3dc0d08cbde8c,20,25),(0x621efede7cbbcb854a514,20,38),(0x7c717945ccc97038df94c2,20,46),(0x109748e93aed8dd24e476c,21,22),(0x9439c0712f3ff57a18a36,21,43),(0x20c897e4d7b166e9783144,22,25),(0x7368e04494983eb36ce7a4,22,31),(0x77bfaf5e5a10233fa753c,22,38),(0x5aae844ac0e85e2b3a7f22,22,48),(0x6928c36a41bd85d567ea34,23,35),(0x9d8b39d7a471a1d74f488,24,24),(0x24062d16e33f2d8f68eec4,24,25),(0x330a6286505d63da6b9f4c,24,29),(0x1d263b5a344d12ec66fea,24,41),(0x316a2878d3e8ad2e406b98,25,26),(0x82cc952f51c76583c0784c,25,29),(0x8a0d4527cea5994d9e656,25,43),(0x13a70d59d7d8eb05a5597b4,26,50),(0x131f5800e3fbdc3cb85d7d2,26,51),(0x237b68bd248697b1f43f4a,27,48),(0x4f265378fd7dd104587b94,28,32),(0x5f3e370c3b7cde5e61d340,28,51),(0x1801f26427632a5c20e6a4,29,29),(0x115260780721c349f1f6bae,29,45),(0x6be96b79062219aa81850,30,32),(0x524e3cdc474fc67aa859e4,30,49),(0x13cbf6dce13a9b9034d64,31,32),(0x3d39b8372bd8196334a2d8,31,33),(0x3fbf27590d6c40728bfce4,31,48),(0x11d9bef214396ada8d2f2ee,32,39),(0xd4acbb1dcc83725cff16c,32,42),(0x1807cac9b712ef9da9e9b6,32,43),(0x89034da2cb8dffb1e12e4,32,49),(0x10efcbb863d2922276a2b8,33,33),(0x1113ba27a9b0403ee1fd99c,33,50),(0xbd2ed81757de8bd88725a0,33,52),(0x8233be8daec51399756ca,35,43),(0x64c65883adcbfe2aa3599,38,44),(0x299cae31f44076517fc3a6,38,46),(0x1e4c8cdb9ee42c3006d6b6,38,48),(0x22db9ae977329dee05a1af,38,50),(0x45238d6952137a0f6446e3,38,51),(0x3a1e1dcbd31914979e2823,38,52),(0x82ba3efaa17ab712c60,39,39),(0x1e2ad98cac9d9adbb5725,40,43),(0x98ffeae911e9530ce822a,41,51),(0x7cf932028677a108714d,42,43),(0x10175fdd34310b8f3b676,43,43),(0x254eb69a0e8750edc2a455,43,48),(0x2c7c0056ae20cbf75d63f8,43,50),(0xf285103c28ec5a4596af4f,49,49)]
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
theorem conclusion : AffineWireTree.Solves t6123 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6123

namespace W113Vega13.C08.N6124
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6124
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6124.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x55fed,0x200100111100,[.raw 2 0x3fdf55f 8 0x13102012f020c04]⟩,⟨2,76550,0x110201010001,[.raw 2 0x35fddfd 12 0x133020604012e0209020106]⟩,⟨2,0x3782c,0x110201010011,[.raw 2 0x35fddf5 12 0x1330206020106012e020904]⟩,⟨2,0x1919c,0x1000120111100,[.raw 2 0x1fdf55f 23 0x322e012b02210a2002190c1802100a0d28013713012f02]⟩,⟨2,0x1d311,0x1001210101110,[.raw 2 0x1f77757 12 0x12e02090201060133020604]⟩,⟨2,23827,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,19317,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,77651,0x211011000111,[.raw 2 0x3d75fd5 8 0x12f020204013202]⟩,⟨2,665,0x1200100111000,[.raw 2 0x1fdf57f 8 0x13202012f020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6124.length) := [(8329,0,0),(16473,0,1),(18122,0,2),(16448,0,3),(15763,0,4),(16093,0,5),(17454,0,6),(15367,0,7),(16225,0,8),(14497,0,9),(16817,0,10),(18340,0,11),(17162,0,12),(8226,1,1),(16455,1,2),(16436,1,3),(16449,1,4),(16463,1,5),(16467,1,6),(16438,1,7),(16462,1,8),(16417,1,9),(16474,1,10),(16461,1,11),(16430,1,12),(0x2f2dc,1,16),(0x39db2,1,19),(0x79144,1,25),(0x8a1c9,1,31),(0x5cd51,1,39),(545,1,41),(0x1bd68c,1,46),(0xf5ddc,1,49),(8379,2,2),(16444,2,3),(16514,2,4),(16386,2,5),(16286,2,6),(16550,2,7),(16251,2,8),(15376,2,9),(16878,2,10),(15035,2,11),(15957,2,12),(0x6f361,2,35),(0x2de2ee,2,47),(44397,2,48),(0x21b45b,2,50),(8245,3,3),(16466,3,4),(16466,3,5),(0x2fc4b8,3,6),(16452,3,7),(16441,3,8),(16470,3,9),(16446,3,10),(16433,3,11),(16456,3,12),(0x16ca92,3,13),(0x1eafd,3,14),(0x8960b,3,15),(0x1a5f4,3,18),(45881,3,30),(0x19df6c,3,32),(0x6bb08,3,33),(53689,3,40),(23144,3,42),(20509,3,43),(4946,3,50),(0x7be26,3,51),(8223,4,4),(15469,4,5),(16692,4,6),(15970,4,7),(17640,4,8),(16576,4,9),(15633,4,10),(18084,4,11),(17229,4,12),(8353,5,5),(16812,5,6),(17241,5,7),(16845,5,8),(17633,5,9),(17339,5,10),(15362,5,11),(15422,5,12),(8247,6,6),(16833,6,7),(15432,6,8),(16041,6,9),(16447,6,10),(15606,6,11),(16664,6,12),(0x7971d,6,14),(0x8ddae,6,22),(0x8b750,6,29),(0x3c6ee,6,33),(0x28daf,6,43),(0x34ed4,6,45),(50818,6,46),(0x3731d,6,50),(8359,7,7),(15380,7,8),(16718,7,9),(17049,7,10),(17102,7,11),(16417,7,12),(8419,8,8),(17070,8,9),(15413,8,10),(16572,8,11),(16701,8,12),(9722,9,9),(16773,9,10),(15246,9,11),(15395,9,12),(0x1ddfea,9,46),(8715,10,10),(15531,10,11),(15460,10,12),(7564,11,11),(16925,11,12),(8956,12,12),(0x4a028,12,49),(0x3d3c2,13,45),(0x3835e,13,46),(0x1946d,14,46),(0x1a71b,14,48),(22228,17,46),(44169,17,50),(0x30260,20,45),(0x21d52,20,46),(0x1af62,22,49),(76133,24,25),(0xcad73,24,35),(0x1e0be,24,45),(0x116fad,24,46),(0x19b82,24,47),(60512,24,48),(43208,24,50),(0x2bf23,25,44),(89608,25,49),(0xd7e60,29,32),(67183,29,43),(0x314a0,29,49),(0x31214a,32,35),(0xcd01c,32,45),(0x356eec,32,46),(0x5e152,33,35),(46007,33,50),(0x6f6ff,35,39),(0x26c3f,35,43),(0x3541b,35,46),(33355,43,45),(0x20226,43,46),(10935,43,47),(33657,43,48),(90198,43,50),(0x31ac3,49,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(747,![12,0,2,0,1,-11,8,1,-14,-40,1,20,30]),(907,![28,0,12,0,-27,-19,-17,31,-6,-18,14,-3,-40]),(56,![3,0,-6,0,15,-27,-15,-12,40,-11,-10,4,-5]),(1406,![40,0,-24,0,36,6,-25,9,-27,2,-29,-33,6]),(454,![33,0,26,0,-5,-7,13,-14,-7,-40,2,3,8]),(46,![17,0,-3,0,-27,-24,1,40,-6,6,-7,9,-9]),(1615,![3,0,-3,0,3,-3,-2,0,4,-1,-1,-4,0]),(26,![29,0,-30,0,33,-31,-18,4,40,-13,-13,-40,-3]),(424,![17,0,-11,0,12,22,-14,12,-40,-1,-8,-16,6]),(3052,![24,0,23,0,2,-4,-6,-13,-4,-40,17,-2,-11]),(40,![14,0,-10,0,-12,-19,5,40,-35,-16,-13,27,11]),(17,![19,0,-22,0,40,-27,-13,-11,25,-15,-35,-4,25])]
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
theorem conclusion : AffineWireTree.Solves t6124 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6124

namespace W113Vega13.C08.N6126
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6126
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6126.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x23d5185fecc101580,0x200100111100,[.raw 2 0x3fdf55f 8 0x13102012f020c04]⟩,⟨2,0x1d04acfd79f66900,0x111201010001,[.raw 2 0x357ddfd 28 0x7d304b2e062b01281e205a1d1e141e110a0e640c01e115012e020104]⟩,⟨2,0x16f7653e04fb33c0,0x111001012011,[.raw 2 0x357ddf5 8 0x133020a04012e02]⟩,⟨2,0x186275c276c36383e,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩,⟨2,0xb40a7b8cc0ba2e80,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x12e023233022a032902ac232820461d141a14160a0d01e113]⟩,⟨2,0xc4d5436567b1dd02,0x111021010011,[.raw 2 0x357ddf5 30 0x193319323231642f032b322703260a1e141d0a1a0a19320d01c819012e02]⟩,⟨2,0x1231987e73ef8fd00,0x1000210101100,[.raw 2 0x1ff775f 23 0x12e0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0xcf31bda2ec8f70c0,0x1000210101110,[.raw 2 0x1ff7757 28 0x12e0201047d304b2e062b01281e205a1d1e141e110a0e640c01e115]⟩,⟨2,0x16314975381de00,0x111001210001,[.raw 2 0x357ddfd 35 0x5a300f2e042b0a2501fa23142216202e1d0415121404121211460c019b1b012e020104]⟩,⟨2,0xb56645d2a4bc8bc0,0x100100111200,[.raw 2 0x37df57f 8 0x131020132020c04]⟩,⟨2,0x893050016bd62380,0x1100100111200,[.raw 2 0x17df57f 8 0x131020c04013202]⟩,⟨2,0x3b4e01b41bc28f80,0x1011011000211,[.raw 2 0x1d75ff5 8 0x132020c04013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6126.length) := [(0x2b77ce3d2e26a200,1,31),(0x98da0f2adf94c0,1,42),(0xaaf13b3bd55484d40,1,48),(0x8ba7cd649c1fa1880,3,13),(0x1580c22313d523f00,3,14),(0x932e572ee0b00180,6,17),(0x1eb965d0960237400,6,24),(0x2ed5c274576520d80,12,14),(0xd75ebd57bf4753780,12,22),(0x3095362f47b7a080,12,40),(0xf56685c1038ac680,13,13),(0xf128dfc7f469d000,13,48),(0xf24c7dc98e470580,14,33),(0x395746a92fe3a5a80,15,35),(0x13d51791702034400,16,33),(0x60f6aea07e5a71000,16,36),(0xd6644b5cb3182b80,17,25),(0x29b5232f620faa580,17,29),(0x7529f9df5b6e2034,17,51),(0x2f8756bb9f4a1100,18,20),(0x53f524c113f09780,18,32),(0x14602f50c33d8f80,18,43),(0x230327f28e0294f40,18,50),(0x74fb7b922344bae6,18,51),(0x27ea4aa577e1d880,20,21),(0x948a341bff501dd80,20,29),(0x15b680da1c15c14780,20,35),(0x1ad792d0c63d638be4,20,46),(0xf7386c7a2aaa2300,20,48),(0x741981dbe7fbb175a,20,51),(0xc2e3622f6a244f80,21,21),(0x2bedc08144c03c900,21,29),(0x870034533029595c0,21,46),(0x44cf3a09d9107300,22,22),(0x8ed97fae8e45fe00,22,32),(0x6121591b2e65480,22,33),(0x6076f3f1e1bb23280,22,50),(0x3c0ad080a4083d9c0,23,51),(0xbf889897224f700,24,25),(0x65c093f5063835280,24,35),(0x72764e62eb8f8880,25,32),(0x6f1bec2fad6ae3300,25,35),(0xbeb26cf1fe8df940,25,49),(0x102668e498ddc5b80,26,35),(0x2c49407ae517621f6,26,46),(0x477bd25570a764872,26,51),(0xc3de5d06cd3ff1a,27,51),(0x2ef5d4b2eb01e9500,28,32),(0x17ba44a602191040,28,43),(0x22cbd7f606786c580,29,29),(0xe225c6a68e550880,29,32),(0x8d3e74da9bf35140,29,43),(0x33991db9a4bee9c30,29,46),(0x57e6237e76f426e80,29,50),(0x5b1b936edf695fb4c,29,51),(0x238c16fa1885b00,32,40),(0x27742e3fa40e38c0,32,42),(0xb26da10514efc380,33,33),(0xac8fc5eb2466d8180,33,35),(0x582137adfae12ff86,33,46),(0xe85b6f7f601a0ac0,33,48),(0x39d2d651f89a200cc,33,51),(0x818ab707ec8afcc0,34,43),(0x852ef753bcc8fe40,35,43),(0x12069937b789ef40,36,43),(0x1bfc2388e61975927,38,46),(0x78295888da09bd45,38,51),(0xbeef2413cbc1aa00,39,48),(0x12cf51766611260,40,43),(0x318236f0b0a7080,41,43),(0x2d6d9ea1f4f68667,41,46),(0x1153ef845e357929,42,46),(0x36a4a93a3498c2c0,42,50),(0x88af4fed818ba74e,42,51),(0x180850969a9f960,43,43),(0x5b2bb2c8729a42e0,43,44),(0x1b8a097eccb4fff6a,43,46),(0x288b204dae229820,43,48),(0x38c73c1309c8a7d2,43,51),(0x4b98f19d264a59c20,48,50)]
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
theorem conclusion : AffineWireTree.Solves t6126 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6126

namespace W113Vega13.C08.N6130
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6130
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6130.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x30fee,0x200100111100,[.raw 2 0x3fdf55f 8 0x13102012f020c04]⟩,⟨2,36270,0x1200100111100,[.raw 2 0x1fdf55f 8 0x131020c04012f02]⟩,⟨2,0x35d71,0x1010210101100,[.raw 2 0x1df775f 10 0x12e020a04012d020104]⟩,⟨2,0x1d568,0x100100111200,[.raw 2 0x37df57f 8 0x131020132020c04]⟩,⟨2,48615,0x1010210100110,[.raw 2 0x1df77d7 10 0x133020104012d020304]⟩,⟨2,18203,0x100100121100,[.raw 2 0x37df75f 8 0x131020134020a04]⟩,⟨2,17160,0x1010210100100,[.raw 2 0x1df77df 10 0x13302012d0203020106]⟩,⟨2,46972,0x101201010011,[.raw 2 0x377ddf5 10 0x12d020104012e020a04]⟩,⟨2,0x196d7,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,7848,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,38729,0x1011011020011,[.raw 2 0x1d75ff5 8 0x134020a04013102]⟩,⟨2,0x18ccd,0x1011011000211,[.raw 2 0x1d75ff5 8 0x132020c04013102]⟩,⟨2,12942,0x1001021011011,[.raw 2 0x1f7dd75 32 0x13402030401af3501af333230322e062b01281e200a1f1e1e3c1d3c1002c517]⟩,⟨2,26145,0x1001011020011,[.raw 2 0x1f75ff5 8 0x134020131020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6130.length) := [(2965,0,0),(5549,0,1),(6974,0,2),(5061,0,3),(3590,0,4),(5023,0,5),(5363,0,6),(4701,0,7),(5148,0,8),(4666,0,9),(5351,0,10),(4607,0,11),(4318,0,12),(2004,1,1),(4045,1,2),(4979,1,3),(5986,1,4),(7019,1,5),(6594,1,6),(4510,1,7),(5519,1,8),(5386,1,9),(4850,1,10),(3784,1,11),(0xa9bdc,1,12),(28258,1,17),(0x23acc,1,22),(0x8def0,1,32),(20430,1,54),(3265,2,2),(4994,2,3),(4849,2,4),(4998,2,5),(5981,2,6),(5129,2,7),(4342,2,8),(3685,2,9),(6313,2,10),(4749,2,11),(3525,2,12),(2632,3,3),(5035,3,4),(5223,3,5),(5257,3,6),(5262,3,7),(5224,3,8),(5278,3,9),(5256,3,10),(5259,3,11),(5280,3,12),(0xcd3c5,3,15),(0x154e5d,3,21),(0xe4721,3,28),(0x914c4,3,30),(15875,3,32),(0x7e4e8,3,39),(57426,3,41),(4236,3,43),(0x12531c,3,49),(0xb340a,3,53),(0x9e3ce,3,54),(2958,4,4),(5372,4,5),(4723,4,6),(5046,4,7),(5115,4,8),(5123,4,9),(4588,4,10),(5165,4,11),(5387,4,12),(2695,5,5),(3782,5,6),(4391,5,7),(5900,5,8),(5419,5,9),(5095,5,10),(5130,5,11),(5823,5,12),(1751,6,6),(5356,6,7),(5037,6,8),(4647,6,9),(5758,6,10),(6066,6,11),(6521,6,12),(3191,7,7),(4529,7,8),(5124,7,9),(5518,7,10),(5652,7,11),(5510,7,12),(3058,8,8),(6171,8,9),(4675,8,10),(4625,8,11),(5125,8,12),(2984,9,9),(4970,9,10),(5133,9,11),(5708,9,12),(2804,10,10),(5062,10,11),(4584,10,12),(3061,11,11),(5909,11,12),(2955,12,12),(91448,12,43),(0x225fde,12,52),(0x1bfc1b,12,53),(10549,13,43),(0x29523,13,46),(0x378e7,15,46),(11203,16,43),(0x3628c,16,46),(21408,16,50),(3261,20,31),(0x26bd2,20,46),(0x6f01b,20,47),(0x2178c,20,48),(0xd3272,22,52),(0x2e760,22,54),(0x3ea04,24,46),(70658,25,46),(0x533a7,26,46),(98192,29,32),(0x5aa84,29,35),(59500,29,43),(0x52ab4,29,46),(0x65e6d,29,50),(0x4c582,29,52),(0x65704,29,53),(0x1798f7,29,54),(8518,33,50),(26235,34,43),(0x3184c,35,43),(0x9c5e4,35,45),(0x588d2f,35,46),(0x1bef1f,35,50),(0x606f7,35,52),(0x253b01,35,53),(0x3c54dc,35,54),(0x1703fd,36,50),(0x6d2b3,36,53),(7285,39,50),(1989,40,43),(45907,43,44),(85586,43,46),(1877,43,48),(0x1debb0,46,51),(50418,46,53),(0x383314,46,54),(0x1c43e,47,50),(0xc6a11,47,54),(0x107b5b,48,50),(0x4d2de,48,52),(0x1ed90,50,54),(0x5f7c2,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(35824,![3,0,3,0,-2,1,2,-4,1,2,-1,-2,0]),(590,![19,-1,40,0,-14,-26,-3,-1,-26,-30,10,35,29]),(136,![40,-24,-6,0,36,-3,-24,-10,-3,-22,-18,-17,-7]),(1635,![12,-2,4,0,-6,26,25,-25,9,40,-40,-16,0]),(10076,![4,-1,1,0,-4,-4,0,1,0,2,0,0,2]),(1335,![38,-14,14,0,-37,-40,-3,15,-3,17,-4,5,16]),(1184,![10,40,10,0,-2,8,-5,7,-22,-5,-5,-14,15]),(333,![17,39,28,0,-8,-35,-40,-4,-6,-3,-3,19,38]),(322,![35,22,40,0,-30,21,6,-31,15,2,5,-30,-34]),(853,![4,10,-25,0,3,22,2,-32,22,37,-40,0,28])]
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
theorem conclusion : AffineWireTree.Solves t6130 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6130

namespace W113Vega13.C08.N6131
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6131
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6131.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2dfab,0x200100111100,[.raw 2 0x3fdf55f 8 0x13102012f020c04]⟩,⟨2,94675,0x1200100111100,[.raw 2 0x1fdf55f 8 0x131020c04012f02]⟩,⟨2,24666,0x1010210101100,[.raw 2 0x1df775f 10 0x12e020a04012d020104]⟩,⟨2,5113,0x1011011020011,[.raw 2 0x1d75ff5 8 0x134020a04013102]⟩,⟨2,96282,0x1001010101002,[.raw 2 0x1f7777f 17 0x13602053305310421021d0219020e0a0d]⟩,⟨2,0x25aec,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,7134,0x1001010201011,[.raw 2 0x1f77f75 19 0x136020104053305310420021d0219020e0a0d]⟩,⟨2,0x25f99,0x1001010201001,[.raw 2 0x1f77f7d 19 0x13602053305310420021d0219020e14010a0f]⟩,⟨2,57261,0x1011011000211,[.raw 2 0x1d75ff5 8 0x132020c04013102]⟩,⟨2,67229,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12f020c04013102]⟩,⟨2,75533,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,60277,0x111021010011,[.raw 2 0x357ddf5 34 0x7d357d3201af2f01fa2c0c2b01fa2702263221141e141d141a028e0d05d519012e02]⟩,⟨2,13427,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,177,0x110101010102,[.raw 2 0x35ddddf 26 0x1963301962d072b012a012646213c203c0e02c5110136020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6131.length) := [(24711,0,0),(50154,0,1),(49230,0,2),(50544,0,3),(51088,0,4),(50973,0,5),(50758,0,6),(50987,0,7),(50551,0,8),(49841,0,9),(50310,0,10),(50121,0,11),(49549,0,12),(25127,1,1),(50185,1,2),(50395,1,3),(50532,1,4),(50530,1,5),(50446,1,6),(50434,1,7),(50444,1,8),(0x236a60,1,9),(50324,1,10),(50271,1,11),(0x1c1e40,1,12),(0x798aa,1,20),(0x5a478,1,24),(24366,2,2),(50568,2,3),(51410,2,4),(51087,2,5),(50975,2,6),(51226,2,7),(50499,2,8),(49755,2,9),(50339,2,10),(50138,2,11),(49327,2,12),(0xa87b9,2,54),(0x77d56,3,3),(50226,3,4),(50488,3,5),(0x2dc2d,3,6),(50040,3,7),(50440,3,8),(50589,3,9),(0xb632b,3,10),(50154,3,11),(0x2ad5f7,3,12),(0x33998b,3,35),(0x6f4988,3,36),(0x1e7cba,3,47),(0xe4a7a,3,48),(0x169ff0,3,52),(0x104bd1,3,54),(24845,4,4),(49919,4,5),(49994,4,6),(49787,4,7),(50255,4,8),(50739,4,9),(50398,4,10),(50447,4,11),(50997,4,12),(24533,5,5),(49368,5,6),(50741,5,7),(49826,5,8),(50184,5,9),(50694,5,10),(51465,5,11),(51370,5,12),(24761,6,6),(50682,6,7),(49947,6,8),(50167,6,9),(50594,6,10),(51221,6,11),(51180,6,12),(0x9edda,6,20),(0x2845e,6,24),(24594,7,7),(50674,7,8),(51158,7,9),(50116,7,10),(49669,7,11),(50485,7,12),(25045,8,8),(50228,8,9),(50508,8,10),(50842,8,11),(50736,8,12),(24901,9,9),(50556,9,10),(50818,9,11),(50230,9,12),(0x233481,9,52),(25121,10,10),(50019,10,11),(50206,10,12),(0x20fef9,10,46),(24644,11,11),(49695,11,12),(24701,12,12),(77825,12,43),(0x1643c6,12,46),(0xedd36,12,52),(0xa8440,12,53),(0x2184e5,12,54),(16088,13,43),(0x23880,14,14),(0x75545,14,46),(9431,14,50),(0x461f8,14,52),(24353,14,53),(0x26cb9,17,29),(0x194cc,17,44),(0x2916d,17,52),(21558,17,54),(0x1a6d7,20,29),(0x41883,20,36),(65591,20,45),(0x6090b,20,46),(0x39224,20,47),(0x2e6c8,20,54),(28041,22,52),(89115,24,29),(0x132b40,24,35),(1259,24,44),(0xe010a,24,46),(0x1b1d3,24,54),(7734,25,43),(0x28960,29,29),(48986,29,43),(24788,29,46),(97120,29,49),(0x7961a,29,50),(0x43494,29,52),(0xa8a92,29,53),(0x14d724,35,35),(0x186460,35,49),(0x614a8,35,52),(291,43,44),(0x1d8d3,43,46),(26813,43,47),(21435,43,48),(4985,43,52),(59096,43,54),(0x39511,46,48),(38364,46,51),(0x12afc0,46,53),(0x7ca8f,47,50),(0x5aef7,48,50),(62211,50,50),(0x3607a,50,53),(0x5df26,50,54),(54202,52,52),(15769,52,53),(0x70f75,52,54),(0x6e5e3,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(972,![16,1,23,-11,-15,22,17,-40,13,26,-11,-31,-3]),(426,![30,6,40,-1,-25,-35,-28,-8,-12,7,6,23,35])]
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
theorem conclusion : AffineWireTree.Solves t6131 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6131

namespace W113Vega13.C08.N6134
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6134
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6134.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0xa4f7438cf3f1e92f482374,0x1101001010012,[.raw 2 0x177ddf7 29 0x137024b3001af2e072b022a4b271e20141f141d141c28160a1401c817]⟩,⟨2,0xae0832959b6331ed8ef3e,0x200100111100,[.raw 2 0x3fdf55f 19 0x131020a3705350f30021902140410020e140f]⟩,⟨2,0x769c45be928ceaaf16425e,0x100100111200,[.raw 2 0x37df57f 27 0x131020f370536053505340a3314320a2e022002160214040e1e17]⟩,⟨2,0x2cc397b3fe0465cfce7e12,0x1101001012001,[.raw 2 0x177ddfd 10 0x1370136012e06012702]⟩,⟨2,0x1f7c92b69006b69b418e26,0x1200100111100,[.raw 2 0x1fdf55f 8 0x131020c04012f02]⟩,⟨2,0x70a0f9bc205b52613c13aa,0x1001021010011,[.raw 2 0x1f7ddf5 35 0x134024b3302de3102ac30192e032801af2702260a201e1f1e160a1446100a0f04a61b]⟩,⟨2,0xc60d34efdc23fcf8ba6d8,0x1101001210001,[.raw 2 0x177ddfd 23 0x3c37283319300f2d012b7823021310120a116913012702]⟩,⟨2,0x7d1c9aa9b114ad636d31ac,0x1000120111100,[.raw 2 0x1fdf55f 23 0x19341e2e012b02210a2002190c180a10020f3c13012f02]⟩,⟨2,0x88d9139b59105bed32e5f6,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x1222789f8885ea39d7de34,0x10110101102,[.raw 2 0x3dd775f 29 0x4b3001af2e072b022a4b271e20141f141d141c28160a1401c817013702]⟩,⟨2,0xd86f7d889820143f9c6fe4,0x110101011002,[.raw 2 0x35ddd7f 16 0x135013101300601370132012e022208]⟩,⟨2,0x18e2ab3785c1c0f0341af8,0x2111001010001,[.raw 2 0x357ddfd 12 0x1370136013306012e020104]⟩,⟨2,0x2827670f82196ca3bb2418,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,0x4e3bba399d56ce16f68d16,0x1010210100100,[.raw 2 0x1df77df 10 0x13302012d0203020106]⟩,⟨2,0x2e642799e17eb522716a7a,0x101201010001,[.raw 2 0x377ddfd 29 0x12d020f3505340a3305320a2e0a270a230220021a06140a100a013719]⟩,⟨2,0x25ae4c2700c74d89cd28ba,0x101201011001,[.raw 2 0x377dd7d 10 0x12d0203040133020104]⟩,⟨2,0xd1c9480e376ab14208106,0x1211011000011,[.raw 2 0x1d75ff5 19 0xa3705350f30021902140410020e140f013102]⟩,⟨2,0x775bfc11c2e1b81cca3fc8,0x1011011200011,[.raw 2 0x1d75ff5 29 0xa372835053328300a2f192e012a6423081d0e19041510145519013102]⟩,⟨2,0x560be485b0d5213218a92,0x1010210100110,[.raw 2 0x1df77d7 10 0x133020104012d020304]⟩,⟨2,0x204c2e4eedc488bb07aa8c,0x1011011000211,[.raw 2 0x1d75ff5 27 0xf370536053505340a3314320a2e022002160214040e1e17013102]⟩,⟨2,0x7a198d67b4295de15a9600,0x1001010100112,[.raw 2 0x1f777d7 16 0x1370132012e02220801350131013006]⟩,⟨2,0x7d81c304603e59856c766,0x1011211000011,[.raw 2 0x1d75ff5 29 0xa3723351934053305322330052f2d2e012a101d02190e144619013102]⟩,⟨2,0x2e05079988b28377e10e6,0x211011000011,[.raw 2 0x3d75ff5 8 0x12f020131020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6134.length) := [(0x41165cfc435f3cf0739a44,1,38),(0x2cfe30671630b05f637748,1,40),(0x1fc33093c035cd8920f59ec,13,48),(0x1795e396df3b2396c2e952,15,43),(0x2e328225456d3f1f416e5aa,15,46),(0x100b4517c252b2f147f6504,16,16),(0x515768221d6fce51a6100,16,31),(0x758b11efe1adc42b0a114,16,43),(0x9acd195231fc46cc78a806,16,48),(0xa661ec66ff63b44d4f068,17,20),(0x39a29b8e5a0fa86e2e20d0,17,24),(0x932da9a34461ee86f9cc4c,17,25),(0x2f745e90b78b610e7c7ad2,17,44),(0x7453320a4abc136b70da94,17,55),(0x377d3de6801d46b24d40a8,18,53),(0xd1ecd5f34ddaae9bbfdb0,19,32),(0x1fb4eb3dec15aed48fbed4,20,21),(0x323e7ec4bcf85eac1ded08,20,23),(0xc7faa957dfda862181a24c,20,46),(0xd1f126537f904e105d9eee,20,53),(0x56e59fe89229dde7a74e00,20,54),(0x11f2f94b10b2abade5cc966,21,50),(0xd5e5856994351db1b444,22,24),(0x19110c285267e8908084186,22,52),(0xcb209cfa0f9acf52e6f09c,23,29),(0x1df9daba13491fb36ab0e,24,43),(0x169f1862ac1512b69fa109a,24,44),(0x5b377fe13d550e29174888,25,25),(0x271c542d5d551654fe4c3c,25,32),(0x85c8f5f50c99a28141560,25,43),(0xa4709475939c8c24f07ab2,25,50),(0x11e493e184805755649762c,26,35),(0x954a22972f2f2e3b9da88,26,43),(0xf7a7ad9e976ee32ad4d30c,26,46),(0x766e5090d8a71cc5c930ce,26,54),(0x170f0399c1a1f46d60e7ff2,26,55),(0x10f7493c37d55e087eb16e6,28,50),(0x1170a1540f92a4f06e973fc,29,32),(0x5b212e6fba6dcf85791c,29,38),(0x29961aa1e787cfb417577c0,29,45),(0x5baf231883d295978afe34,29,48),(0x1311d2641abfa5d60389df0,29,53),(0x532429cf2fd8b6e8da24e8,31,33),(0x547ff81463356a055d6086,31,49),(0x1138ad7e0ffe4398c1a22ee,31,54),(0xf9d65e623a916619c86d56,32,44),(0xd655bb05be065bd7fc6ca2,32,45),(0x975bc88fbe4b535f129352,32,47),(0x68c29eae8e245a93395fe4,35,38),(0xb9641ebf176e2a23ad7a54,35,42),(0x5e9ba3168fe023b28d56f4,35,43),(0x21f4a50e4870082742418,38,43),(0xabcd7cc357af2a10dd92b2,38,46),(0x190e39f34a2bd59f168edf,38,49),(0x20bb585fc6874de5f260c4,38,55),(0x1ed6f33e29c6dcda024e59,39,40),(0x1fa4292f9521f8585ec03,40,43),(0x416adf63b80ec0c9c02f75,40,54),(0x378126c86782fafef4e8a5,41,46),(0x164c55b69da955b0164822,41,55),(0x822e2f7f58ee2f6dde2d,42,43),(0x51b650de04983c6c339713,42,46),(0x5b4cc34fa0bf2e66826dd8,42,50),(0x37c02ce549e2c00b976132,42,55),(0x974d841e4f2dd3dcbd6ece,43,46),(0x2b23945a85f6d371489af,43,48),(0xe8e629399caa711ea2a77,43,49),(0x70ac1be0524aeef6b60c38,43,55),(0x87b58825ea9c644fb10d39,53,54)]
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
theorem conclusion : AffineWireTree.Solves t6134 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6134

namespace W113Vega13.C08.N6136
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6136
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6136.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x1a68861bf8857a95c6,0x100100111200,[.raw 2 0x37df57f 8 0x131020132020c04]⟩,⟨2,0x6a3eb1107e819e9dc4,0x100100121100,[.raw 2 0x37df75f 8 0x131020134020a04]⟩,⟨2,0x2c1eb0a8ade6951a8c,0x200100111100,[.raw 2 0x3fdf55f 8 0x13102012f020c04]⟩,⟨2,0x52bbca88a55e4f861a,0x111021010001,[.raw 2 0x357ddfd 13 0x192f012b01261907012e020104]⟩,⟨2,0x155c6b961147984fc6,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩,⟨2,0xa60e7f4160885b158,0x1200100111100,[.raw 2 0x1fdf55f 8 0x131020c04012f02]⟩,⟨2,0xd162e27e461b2b17a,0x100100211100,[.raw 2 0x37dfd5f 23 0x131020a3805350530052f14230219021506140a0c0f13]⟩,⟨2,0xd201de1d5c2c572ac0,0x110201010001,[.raw 2 0x35fddfd 12 0x138020a04012e0209020106]⟩,⟨2,0x2208d30480ad959b56,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12f020c04013102]⟩,⟨2,0x4e6ee68ee1e75e2e80,0x200100111110,[.raw 2 0x3fdf557 10 0x1310201040130020c04]⟩,⟨2,0x25334d5db8828cc366,0x111001210011,[.raw 2 0x357ddf5 25 0x322f012902842328203e1d141a141614130a0d01cd13012e02]⟩,⟨2,0x5bd4a82197dbf54580,0x1000120111100,[.raw 2 0x1fdf55f 23 0x19341e2e012b02210a2002190c180a10020f3c13012f02]⟩,⟨2,0x170de5435dc7d0a26,0x211011000011,[.raw 2 0x3d75ff5 8 0x12f020131020c04]⟩,⟨2,0x49c8e0e1f27e338782,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x46ef45c97e8f812118,0x100101010002,[.raw 2 0x37dddff 29 0x13802022a0129012802261e210a1e1e1a0184160a140a120a0d02ca17]⟩,⟨2,0x3289a44425ce3da95a,0x100201010001,[.raw 2 0x37fddfd 27 0x13802012a0229012802261e210a1e1e1a018e140a120a0e02ca15]⟩,⟨2,0x5b7e1b66fb740f5f6,0x1010210100110,[.raw 2 0x1df77d7 10 0x133020104012d020304]⟩,⟨2,0xaed3db20237b428da,0x1011011020011,[.raw 2 0x1d75ff5 8 0x134020a04013102]⟩,⟨2,0x463f1c5c6446ab46c,0x100200111100,[.raw 2 0x37ff55f 17 0x131020a380535053002190614020e0a0d]⟩,⟨2,0x79c6a6d3bf7392153e,0x100101011002,[.raw 2 0x37ddd7f 29 0x1380203040b2b012a04a6220a1d0a1a0a1678156e140a0f6e0e04d815]⟩,⟨2,0x398843f84569024232,0x1011010101102,[.raw 2 0x1d7775f 29 0x1af361933193001af2e072b062a06260196160a1102f7130138020104]⟩,⟨2,0x15497476ff3536bd14,0x1010210100100,[.raw 2 0x1df77df 10 0x13302012d0203020106]⟩,⟨2,0x1a7fb460fd4b4bcb8a,0x1011211000011,[.raw 2 0x1d75ff5 17 0xa380535053002190614020e0a0d013102]⟩,⟨2,0x101a77ad91edab93ae,0x1011010100112,[.raw 2 0x1d777d7 29 0xb2b012a04a6220a1d0a1a0a1678156e140a0f6e0e04d8150138020304]⟩,⟨2,0x23078ee4ffaee0fbca,0x1101021010001,[.raw 2 0x177ddfd 12 0x13401310130020c08012702]⟩,⟨2,0x6227fce4a62b7ae956,0x1001021010011,[.raw 2 0x1f7ddf5 24 0x1340250376931503001280a1e0a1b0a1620100a0f01d213]⟩,⟨2,0x33797eac41661907d6,0x1100100111002,[.raw 2 0x17df57f 12 0x1380222020c020308013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6136.length) := [(0x3d345b0b1d96a9962c,1,38),(0x6e3d5ea13eae711d6c,3,38),(0x2b09953d27a57faaec,3,43),(0x5b7973c1165d85229e,11,43),(0x861fba1269b6aaad9c,12,43),(0x2fb3901badb1af5cbd2,13,54),(0xb4237d2e4504ad2e7c,14,14),(0x5559bf62a983bc93ac,14,16),(0x18f7cc92456cc2946c,14,22),(0xc44919ee4ad43a44c,14,31),(0x96385847bdd010bc2,14,43),(0xa70baa0803ff6c04cc,14,47),(0x1d606a71b7f6bbe4782,15,46),(0xd00bc108f449640f3a,15,56),(0x97584874af6726ab00,16,16),(0x35f1c236c39503a3b4,16,33),(0xe4e13d3f1b5eb1fc6c,16,54),(0xab354e547cc66c8600,17,17),(0x18165c75d4744dc254,17,25),(0x7512b715df48669690,17,35),(0x11c11b6cd59eb8da2,17,43),(0x2e1bca86bb8fa144c,18,33),(0x64ea5899cdc6e6a72,18,43),(0x74e59229b2fd62cdcc,18,54),(0x2e1bca86bb8fa144c,19,32),(0x1405f7fd7a705394faa,19,52),(0x21a3452c29d90877768,21,35),(0xb1da221afe40035a90,21,50),(0x15a255d3c4dcc352f08,22,32),(0xc0af535f1105bc4d0,22,33),(0x25763c8404610ac28,22,52),(0x136a88033b6c6ab7afa,22,56),(0x92a4da15c08b960ee2,23,54),(0x64a164e931009f9514,24,25),(0xeb70ecf075c2743566,24,44),(0x67e3616f568090c66a,26,52),(0xa6108d001bd60d3cd0,26,54),(0x72a6bc31746c63677c,29,32),(0x13e9476c51e118f3f10,29,46),(0x9d2b33c720748b46a8,29,52),(0x3ac0abf02c1620f61ae,29,56),(0xeb1750fca9ef7e20b8,31,54),(0x115d98510d99a91354,32,42),(0x1d115e01d9856767b66,32,44),(0x2372db17dfc15cc7f0c,32,56),(0x25d5e69ea2556ee80,33,33),(0x1bcb3800eba9a8a1290,33,35),(0x14674743bf8060c1056,33,54),(0x2790a30ca8e7af0094a,33,56),(0x231a091884c0d4ddc8,35,38),(0x2dd2fb2509a7d61dce,35,42),(0xbb3948c70317d3dd9c,35,43),(0x36ca67cb089f0ea9f1,38,46),(0xa19edd7fadda6c2b,38,49),(0x469c3a2591e020d926,38,56),(0xb0be6207c6b0b8782,40,49),(0x580c7755ff4cd3a6f,40,54),(0x352e13a420da5a43a,41,46),(0x3f3f7c4c721486b6c9,41,52),(0xf64b0faff04afa66a,41,54),(0x16fe78a67b9651169c,42,56),(0x60353e9e7c1a66102c,43,46),(0x4ad13bf83806d7b5e,43,52),(0x2208f9b54e6dc89460,43,54),(0x496a5fdd06e38a0eb0,43,56)]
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
theorem conclusion : AffineWireTree.Solves t6136 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6136

namespace W113Vega13.C08.N6137
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6137
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6137.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xd67170e,0x100100111200,[.raw 2 0x37df57f 8 0x131020132020c04]⟩,⟨2,0xa207089,0x100100121100,[.raw 2 0x37df75f 40 0x1310203c23801963702933602c53506d23403a93301af32072b02263220781d461901fa0d0bf51b]⟩,⟨2,0x1084a006,0x1012010101110,[.raw 2 0x1df7757 6 0x13802012d02]⟩,⟨2,0x6fb960d,0x1000120111100,[.raw 2 0x1fdf55f 23 0x19341e2e012b02210a2002190c180a10020f3c13012f02]⟩,⟨2,0x51e1e5,0x1211011000001,[.raw 2 0x1d75ffd 10 0x130020c040131020104]⟩,⟨2,0x2508d52,0x1011011020011,[.raw 2 0x1d75ff5 40 0x3c23801963702933602c53506d23403a93301af32072b02263220781d461901fa0d0bf51b013102]⟩,⟨2,0x24652cf,0x1101201010011,[.raw 2 0x177ddf5 10 0x12d020c020106013702]⟩,⟨2,0x4c9ce3,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x1336c3c,0x1011011020001,[.raw 2 0x1d75ffd 12 0x13601340133060131020104]⟩,⟨2,0x3d79b6f,0x111021010011,[.raw 2 0x357ddf5 29 0xa38053405320a31192f052c012b0220061e041d04180c0d2d19012e02]⟩,⟨2,0x252a5c1,0x1001021010011,[.raw 2 0x1f7ddf5 24 0x1340250376931503001280a1e0a1b0a1620100a0f01d213]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6137.length) := [(0xcf18d,0,0),(0x19e397,0,1),(0x19e4c7,0,2),(0x19e46a,0,3),(0x19e342,0,4),(0x19e2f1,0,5),(0x19e211,0,6),(0x19e44e,0,7),(0x19e2db,0,8),(0x19e2e0,0,9),(0x19e33f,0,10),(0x19e458,0,11),(0x19e479,0,12),(0xcf1e1,1,1),(0x19e354,1,2),(0x19e36a,1,3),(0x19e36a,1,4),(0x19e39f,1,5),(0x19e3b4,1,6),(0x19e3a5,1,7),(0x19e36f,1,8),(0x19e3c1,1,9),(0x19e388,1,10),(0x19e3ab,1,11),(0x19e390,1,12),(0xd0ee32c7,1,14),(0x23f18a0,1,38),(0x4d67b603,1,51),(0x156fd54df,1,53),(0x2d7e2645,1,56),(0xcf4ea,2,2),(0x19e314,2,3),(0x19e009,2,4),(0x19e249,2,5),(0x19e57e,2,6),(0x19e235,2,7),(0x19e15f,2,8),(0x19e5bb,2,9),(0x19e290,2,10),(0x19e667,2,11),(0x19e36c,2,12),(0x105feb98c,2,46),(0xcf189,3,3),(0x19e43f,3,4),(0x19e339,3,5),(0x19e38d,3,6),(0x19e359,3,7),(0x19e347,3,8),(0x19e395,3,9),(0x19e343,3,10),(0x19e36a,3,11),(0x19e33c,3,12),(0x1b112cc2,3,14),(0x17d0c2c0,3,15),(0x76c1cdd3,3,24),(0x2b8d1d8c,3,33),(0xb8074a02,3,51),(0x7479375a,3,56),(0xcf729,4,4),(0x19e728,4,5),(0x19db73,4,6),(0x19e0d6,4,7),(0x19e53e,4,8),(0x19db4c,4,9),(0x19e2c5,4,10),(0x19e282,4,11),(0x19dfe5,4,12),(0xcf56f,5,5),(0x19e602,5,6),(0x19dda4,5,7),(0x19e4fa,5,8),(0x19e478,5,9),(0x19e038,5,10),(0x19e177,5,11),(0x19e1d1,5,12),(0xcf653,6,6),(0x19e195,6,7),(0x19e576,6,8),(0x19ea69,6,9),(0x19e3b4,6,10),(0x19e241,6,11),(0x19e4b2,6,12),(0xde1ad2b,6,56),(0xcf56d,7,7),(0x19df2a,7,8),(0x19e3a8,7,9),(0x19e659,7,10),(0x19e43c,7,11),(0x19e6f9,7,12),(0xcf58d,8,8),(0x19e370,8,9),(0x19e2e6,8,10),(0x19e23d,8,11),(0x19e03b,8,12),(0xcf494,9,9),(0x19e4f7,9,10),(0x19e25a,9,11),(0x19e4e5,9,12),(0xcf1d8,10,10),(0x19e44f,10,11),(0x19e5c0,10,12),(0xcf2fa,11,11),(0x19e2e9,11,12),(0xcf29f,12,12),(0xccf243e,12,43),(0x605d5c,13,43),(0xd4faa91,13,54),(0x133a231c,15,46),(0x5245a44,15,54),(0x1b8b809e,16,50),(0x7a02f60,16,54),(0x4aefb9,20,43),(0x44c6ee6,20,45),(0x2c8322c,20,47),(0x6afcd65,20,49),(0x1040a08e,21,46),(0x27fe956,23,54),(0x6bf8e23,24,35),(0x1774b3,25,43),(0x656be590,25,46),(0x4dc5d2e,25,54),(0x19e99a5a,26,46),(0x268c6327,27,46),(0x140e569a,28,46),(0x623c0fbe,29,35),(0x7b7e27,29,43),(0x399f11cd,29,45),(0x1cdcca27,29,46),(0x13c0073a,29,47),(0x60e5fa17,29,49),(0x3a9421f2,29,50),(0x64e93e8e,29,52),(0x946e45,30,54),(0x2353d189,31,54),(0xed5aa69,32,46),(0x2164b819,33,46),(0x4274cd5,33,54),(0xd7386c5,34,49),(0x562b051f,34,52),(0x509b485a,35,46),(0x157737124,35,49),(0x1075fba48,35,50),(0x185ed82f9,35,52),(0xb6e54b8,35,53),(0x13d6744c6,35,54),(0x2330134,43,44),(0x332e71f,43,46),(0x1f95169,43,47),(0x293d7,43,48),(0x2cbda58,43,52),(0xfff44a,43,53),(0x4a5e159a,44,52),(0x1468fed6,44,53),(0x318cae56,45,52),(0x3811b84,45,53),(0x1d04d695,47,50),(0x603a18d,47,52),(0x2449e6d2,47,53),(0x499a5577,49,49),(0x2bb4e5aa,49,53),(0xae23f58,50,53),(0x34e19e25,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1d0d8c,![2,0,-9,0,0,40,15,-24,1,18,-4,-27,-5]),(0x2c706a,![7,0,3,0,-2,1,9,-3,-9,17,-40,21,20]),(0x95b9b21,![3,0,4,0,-3,0,0,1,-4,0,1,-1,-1]),(0x6349b,![1,0,-40,0,39,-9,-32,22,-7,-20,-6,-4,11]),(0xbb5f4,![3,0,1,0,1,-26,10,7,12,19,-40,21,20]),(3864,![11,0,22,0,-19,-40,-24,22,-7,-11,23,14,-4]),(0x9a9f3,![7,0,25,0,-25,2,-2,-6,2,-14,40,-11,-28]),(0x421fa,![6,0,17,0,8,4,-17,8,-40,-9,-1,8,6]),(0x1ed8e0,![1,0,3,0,40,17,-24,-30,19,-28,-11,5,-26])]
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
theorem conclusion : AffineWireTree.Solves t6137 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6137

namespace W113Vega13.C08.N6138
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6138
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6138.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x3e026,0x100100111200,[.raw 2 0x37df57f 8 0x131020132020c04]⟩,⟨2,29044,0x200100111100,[.raw 2 0x3fdf55f 8 0x13102012f020c04]⟩,⟨2,0x201e0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x131020c04012f02]⟩,⟨2,0x28b44,0x1010210101100,[.raw 2 0x1df775f 10 0x12e020a04012d020104]⟩,⟨2,10616,0x1011011000211,[.raw 2 0x1d75ff5 8 0x132020c04013102]⟩,⟨2,23293,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12f020c04013102]⟩,⟨2,86577,0x1011011020011,[.raw 2 0x1d75ff5 8 0x134020a04013102]⟩,⟨2,0x19f6e,0x1001210100110,[.raw 2 0x1f777d7 12 0x13602090401350131013006]⟩,⟨2,0x23f53,0x110201011001,[.raw 2 0x35fdd7d 12 0x13501310130060136020904]⟩,⟨2,44570,0x101201010011,[.raw 2 0x377ddf5 10 0x12d020104012e020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6138.length) := [(9840,0,0),(21627,0,1),(21198,0,2),(21094,0,3),(20047,0,4),(21327,0,5),(20790,0,6),(21836,0,7),(21467,0,8),(21949,0,9),(21398,0,10),(20991,0,11),(21149,0,12),(10302,1,1),(20646,1,2),(21062,1,3),(21677,1,4),(20667,1,5),(21097,1,6),(20586,1,7),(21123,1,8),(20919,1,9),(21035,1,10),(21298,1,11),(20685,1,12),(0xce1d6,1,17),(0x48f01,1,24),(0x1a6d3e,1,53),(9311,2,2),(20993,2,3),(22891,2,4),(21366,2,5),(19894,2,6),(20984,2,7),(21558,2,8),(21965,2,9),(20510,2,10),(20103,2,11),(20581,2,12),(0x47f7eb,2,35),(10520,3,3),(0x68676,3,4),(21058,3,5),(21068,3,6),(21029,3,7),(21088,3,8),(21101,3,9),(21001,3,10),(0xb9994,3,11),(21040,3,12),(0x98be5,3,15),(0xe0bbc,3,20),(34898,3,26),(0x5b72e,3,27),(25574,3,28),(73394,3,33),(0x189ad,3,38),(0x2600e,3,43),(77796,3,49),(0xc879f,3,50),(9441,4,4),(20432,4,5),(21375,4,6),(22069,4,7),(21160,4,8),(21136,4,9),(21701,4,10),(22150,4,11),(21414,4,12),(9668,5,5),(21168,5,6),(21310,5,7),(21770,5,8),(20528,5,9),(22363,5,10),(22191,5,11),(19938,5,12),(9649,6,6),(22410,6,7),(21220,6,8),(20335,6,9),(21478,6,10),(20503,6,11),(20833,6,12),(9635,7,7),(20894,7,8),(21575,7,9),(20370,7,10),(20955,7,11),(20987,7,12),(10067,8,8),(20024,8,9),(21025,8,10),(20783,8,11),(21564,8,12),(10043,9,9),(20267,9,10),(22068,9,11),(21890,9,12),(10382,10,10),(19375,10,11),(21157,10,12),(10056,11,11),(21962,11,12),(10227,12,12),(85220,12,43),(0x4e377,12,46),(0xb471d,12,50),(0xa5522,12,52),(74776,12,54),(0x1236ef,14,46),(641,16,43),(81061,17,35),(90536,17,45),(94772,19,50),(0x10890e,20,46),(0x80dd7,20,47),(13772,20,52),(73384,20,54),(59420,22,49),(3481,22,53),(0xe3cf1,24,35),(0x364a7,24,44),(0x25496,24,45),(0x5fec4,24,46),(1016,24,47),(0x74f99,24,54),(0x652c8,29,32),(37704,29,43),(0xe9881,29,49),(0xd4257,29,50),(17503,29,52),(0xd1476,32,35),(11484,32,43),(0x1e2cd,32,45),(0x20b89d,32,46),(0x69884,32,48),(7260,33,43),(0x2de02a,34,52),(0xdbd96,35,35),(0x1d62a,35,43),(0x1e1e6d,35,46),(0x1f52ff,35,49),(0x95b2c,35,50),(0xb06f9,35,52),(0x149267,35,53),(0x2d023,43,46),(96961,43,48),(41891,43,49),(25361,43,53),(0x3f52b,45,53),(0x37014,46,46),(76340,46,50),(0x543de,46,51),(0x7d754,46,52),(0x1fa5c5,47,50),(0x246e4,47,53),(0xd7039,49,49),(0xfa776,49,53),(0x43bc9,50,53),(0x559e9,50,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(62663,![3,0,3,0,-3,1,3,-4,1,0,0,-1,-1]),(1110,![16,-6,-36,-4,36,15,0,-18,15,15,-40,-37,4]),(31204,![1,0,4,0,-2,0,4,-2,-1,-1,-1,1,1]),(390,![9,2,40,0,-18,-1,40,-23,-8,-6,-6,11,10]),(69221,![0,0,0,0,1,-2,-1,1,-1,4,-4,3,2]),(317,![3,1,5,0,9,-15,-14,6,-10,36,-40,30,23]),(970,![20,-4,14,0,-8,-20,-21,24,-9,-40,0,13,6]),(90,![14,2,-4,0,24,40,-5,-9,-33,-19,-23,-26,25]),(149,![39,-29,-22,0,40,-24,12,-35,-3,-5,5,16,-21])]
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
theorem conclusion : AffineWireTree.Solves t6138 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6138

namespace W113Vega13.C08.N6145
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6145
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6145.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xeefb0bd,0x100100111200,[.raw 2 0x37df57f 8 0x131020132020c04]⟩,⟨2,0x2cebda4,0x200100111100,[.raw 2 0x3fdf55f 8 0x13102012f020c04]⟩,⟨2,0x404b8d6,0x100100120100,[.raw 2 0x37df7df 10 0x13a0201390138012f06]⟩,⟨2,0x80c04dc,0x1010210101100,[.raw 2 0x1df775f 12 0x1380134013306012d020104]⟩,⟨2,0x57c0ea8,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x83f87ee,0x1000120111100,[.raw 2 0x1fdf55f 29 0x4b3a4b38643602932e082b4b2703260a1e3218280f280d03db17012f02]⟩,⟨2,0x48a6b9b,0x1011011000211,[.raw 2 0x1d75ff5 8 0x132020c04013102]⟩,⟨2,0x3d813fe,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x49deda4,0x111021010011,[.raw 2 0x357ddf5 23 0x7d3501962f062b01263c1e3c1d0a1a3c0d02ac11012e02]⟩,⟨2,0x709077,0x1011011021011,[.raw 2 0x1d75f75 10 0x1390138012f06013a02]⟩,⟨2,0x29f09a3,0x1201011010011,[.raw 2 0x1f75df5 12 0x13a0138012f020c08013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6145.length) := [(24738,0,0),(47910,0,1),(49099,0,2),(48001,0,3),(46430,0,4),(47887,0,5),(48463,0,6),(47177,0,7),(48329,0,8),(49200,0,9),(47590,0,10),(47262,0,11),(47895,0,12),(23657,1,1),(47601,1,2),(47975,1,3),(48190,1,4),(48467,1,5),(48442,1,6),(47705,1,7),(48095,1,8),(48536,1,9),(47662,1,10),(47796,1,11),(47749,1,12),(0x10b44a0e,1,32),(0x326191c6,1,46),(0x32d58157,1,50),(0x6b53c3c7,1,53),(0xee4bd33d,1,54),(0x96aae354,1,57),(24732,2,2),(47972,2,3),(46831,2,4),(47647,2,5),(48239,2,6),(47186,2,7),(47741,2,8),(48955,2,9),(47283,2,10),(48383,2,11),(48400,2,12),(23989,3,3),(48026,3,4),(48017,3,5),(48020,3,6),(47943,3,7),(47994,3,8),(48015,3,9),(0x1eb603f0,3,10),(47988,3,11),(47955,3,12),(0x3541cac5,3,29),(0x1cec0dfb,3,32),(0x3b0cc57,3,38),(0xae92c536,3,48),(0x349e17a0,3,56),(24762,4,4),(48119,4,5),(47443,4,6),(48629,4,7),(47891,4,8),(46992,4,9),(48038,4,10),(48728,4,11),(48287,4,12),(24187,5,5),(47855,5,6),(47889,5,7),(48519,5,8),(47937,5,9),(48205,5,10),(47365,5,11),(47571,5,12),(24067,6,6),(47739,6,7),(48621,6,8),(48176,6,9),(48120,6,10),(47353,6,11),(47713,6,12),(0x3d22993,6,20),(0x4f3d6dde,6,50),(24650,7,7),(46845,7,8),(46821,7,9),(49071,7,10),(48241,7,11),(47976,7,12),(24923,8,8),(49021,8,9),(47291,8,10),(46907,8,11),(47263,8,12),(24523,9,9),(47218,9,10),(47412,9,11),(47823,9,12),(24739,10,10),(47218,10,11),(47537,10,12),(0x34edbf79,10,56),(25120,11,11),(49189,11,12),(24338,12,12),(0xb174ec7,12,43),(0x1f4be2a8,12,56),(0x8acba,13,43),(0x1adde7ab,13,52),(0x3e69526,14,56),(0x7c37ea8,15,46),(0x4094bbf,16,46),(0x227cabcb,16,56),(0x46861a0,19,50),(0x11a29e7a,20,35),(0x1dd60b17,20,45),(0xecf5e78,20,52),(0x27d5f9e,20,54),(0x1ab3c766,21,46),(0x23b7f9a1,22,56),(0x134a6e80,24,35),(0x790c90,24,46),(0x1b3a52f,25,43),(0x308fd297,25,50),(0x136d839b,26,46),(0xab7ed27,29,35),(0x66a3e7,29,43),(0xcdcb249,29,50),(0x22ea4e81,29,52),(0x1fd7b8a0,30,52),(0x11effc3,32,43),(0x11b610f6,32,52),(0x3eef305d,34,46),(0x94fd1bf,35,54),(0x41042dac,37,56),(0x8abb30,38,52),(0x22aec1cb,39,46),(0x7ee82b4,43,44),(0x770910,43,54),(0x2639c72,43,55),(0x20bad5a,43,57),(0x64bf2edf,44,54),(0x2435dcea,45,50),(0x4800d4c,45,53),(0xb5a47c2,45,57),(0x35892ac8,46,53),(0xe04f21d,46,54),(0x6b9efc10,46,57),(0x4674819,46,58),(0x1f619dce,47,50),(0x22070580,48,54),(0x417acf0e,49,55),(0x5d9ad70e,50,52),(0x20ab4173,50,55),(0x5abac199,51,52),(0x1269a5a,52,54),(0xcacfbce,52,56),(0x40daba3a,55,56),(0x3402ea49,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(27917,![27,0,40,0,-19,-17,-5,-28,-3,17,-23,23,29]),(75900,![33,0,24,0,-28,-16,22,6,1,-19,34,-40,-12]),(0x4125513,![4,-1,4,0,-3,0,2,-3,-2,1,-2,1,2]),(0x20eee,![4,21,6,0,-4,-25,-27,23,-23,-36,2,40,19]),(0x3d00bd6,![3,2,2,0,-3,-2,0,2,1,-1,3,-4,-2]),(0x55694,![40,11,32,0,-34,5,2,-35,18,36,-30,-9,-5]),(0x133547,![2,4,2,0,-2,-2,-3,2,-1,-3,2,0,1]),(0x1b48b2,![24,40,20,0,-21,-22,-29,16,-14,-30,21,2,7]),(0x55de5,![17,-23,40,0,-32,-29,29,-14,8,28,-23,20,11]),(0x432bd,![16,5,-9,0,-16,7,15,-10,34,12,9,-40,-22]),(0xdfafa,![28,13,23,0,-38,-14,-11,25,-34,-18,40,-15,0])]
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
theorem conclusion : AffineWireTree.Solves t6145 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6145

namespace W113Vega13.C08.N6146
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6146
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6146.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,6912,0x1200100111100,[.raw 2 0x1fdf55f 8 0x131020c04012f02]⟩,⟨2,16597,0x200100111100,[.raw 2 0x3fdf55f 8 0x13102012f020c04]⟩,⟨2,0x57f84,0x100100111200,[.raw 2 0x37df57f 8 0x131020132020c04]⟩,⟨2,0x1d3ad,0x1010210101100,[.raw 2 0x1df775f 40 0x5ee3a02de3903db370a94330a942e0328029327162601be201e1f01dc166e10199919012d020104]⟩,⟨2,14326,0x200100111110,[.raw 2 0x3fdf557 10 0x1310201040130020c04]⟩,⟨2,0x1dddb,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12f020c04013102]⟩,⟨2,0x25d1b,0x1000120111100,[.raw 2 0x1fdf55f 25 0x19360f31502e022b0f270620041e1418040f160d7315012f02]⟩,⟨2,277,0x1000120111110,[.raw 2 0x1fdf557 25 0x14360f31232e012b0f27021e0a1802100e0d50013c15013002]⟩,⟨2,20091,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,22434,0x1010010101102,[.raw 2 0x1df775f 40 0xb913a08b33403db330cf22e632b09280eec2301e62001e6165a10320f03d60e13ab19012d020104]⟩,⟨2,2730,0x111201010001,[.raw 2 0x357ddfd 33 0x193a6439323719324b3001962d032b032a0526501d141c0a0e039019012e020104]⟩,⟨2,81859,0x111021010011,[.raw 2 0x357ddf5 23 0x7d3501962f062b01263c1e3c1d0a1a3c0d02ac11012e02]⟩,⟨2,21027,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩,⟨2,56459,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6146.length) := [(4493,0,0),(9306,0,1),(9095,0,2),(9347,0,3),(9313,0,4),(9456,0,5),(9333,0,6),(9429,0,7),(9302,0,8),(9171,0,9),(9405,0,10),(9122,0,11),(9042,0,12),(4605,1,1),(0x739285,1,2),(9280,1,3),(9382,1,4),(9279,1,5),(9207,1,6),(9233,1,7),(9309,1,8),(9251,1,9),(9249,1,10),(9248,1,11),(9244,1,12),(0x6f3cf,1,14),(0xe5e7a,1,20),(0x4c05c,1,21),(0x1da3e,1,33),(0x309534,1,50),(0x2c57e4,1,54),(0x11cc3f,1,57),(4496,2,2),(9260,2,3),(9488,2,4),(9462,2,5),(9258,2,6),(9456,2,7),(9290,2,8),(9262,2,9),(9434,2,10),(9019,2,11),(9065,2,12),(4628,3,3),(9326,3,4),(9272,3,5),(9244,3,6),(9278,3,7),(9240,3,8),(9280,3,9),(9276,3,10),(9237,3,11),(9291,3,12),(4542,4,4),(9171,4,5),(9344,4,6),(9248,4,7),(9201,4,8),(9244,4,9),(9252,4,10),(9439,4,11),(9365,4,12),(4584,5,5),(9251,5,6),(9176,5,7),(9229,5,8),(9315,5,9),(9147,5,10),(9400,5,11),(9477,5,12),(4604,6,6),(9246,6,7),(9289,6,8),(9246,6,9),(9232,6,10),(9253,6,11),(9283,6,12),(4578,7,7),(9260,7,8),(9274,7,9),(9174,7,10),(9411,7,11),(9413,7,12),(4637,8,8),(9331,8,9),(9277,8,10),(9326,8,11),(9321,8,12),(4640,9,9),(9314,9,10),(9281,9,11),(9291,9,12),(0x178f3d,9,45),(77510,9,54),(4586,10,10),(9379,10,11),(9383,10,12),(4531,11,11),(9080,11,12),(4567,12,12),(0x36b540,12,56),(0x99242,13,46),(73278,14,46),(0x1a3e6,14,50),(0x38ba5,14,52),(0x8e905,14,58),(0x3f8f0,16,52),(7725,17,43),(0x1db48,17,45),(11680,19,43),(0xa5a5b,20,44),(0x106ed4,20,46),(0xb4100,21,46),(19046,24,43),(0x7ca11,24,46),(0x29888,24,47),(34726,25,43),(0x3f5fd,25,56),(74456,26,46),(0x4faa8,27,58),(0x80e09,29,35),(27896,29,43),(83184,29,44),(0x81bfc,29,47),(0x6cc84,29,55),(12387,30,43),(0x4168c,30,52),(2234,32,43),(0xab0ef,32,52),(0x4186d,33,46),(2562,34,56),(0xf73ff,34,58),(0x32190c,35,50),(0xcd7cf,35,53),(0x4f0982,35,56),(0xfcb6c,35,58),(15431,43,44),(14533,43,46),(45936,43,49),(0x1c29e,43,51),(0x2f2bf,43,52),(56512,43,54),(0x32368,44,44),(0x2a56bd,44,54),(0x2e495a,45,50),(0x7bfac,45,53),(0x5b4dc,45,54),(0x3f7ec,45,58),(0x109d85,46,50),(0xa9e0d,46,54),(0xa06d3,46,56),(79846,46,57),(0x1b0305,48,49),(0x439b4,48,58),(0x1b1b37,49,55),(74345,49,58),(0x384b9,50,50),(0x7a485,50,52),(0x9d682,50,54),(0x297704,50,58),(0x2306e4,51,52),(0xf8f13,51,58),(59129,52,52),(0x43284,52,58),(0x4c97a4,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(758,![31,0,40,1,-22,-25,-2,-24,-5,3,-22,32,33]),(34018,![2,0,0,0,-1,4,1,-4,1,3,-1,-3,0])]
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
theorem conclusion : AffineWireTree.Solves t6146 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6146

namespace W113Vega13.C08.N6147
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6147
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6147.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x83df9169858d56f2d46a,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x696b1ebfd8a5827557898,0x100100111200,[.raw 2 0x37df57f 8 0x131020132020c04]⟩,⟨2,0x200bf1e98a9e3fb5efd0,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x3afd81787c60f40ed0666,0x111021010011,[.raw 2 0x357ddf5 23 0x7d3501962f062b01263c1e3c1d0a1a3c0d02ac11012e02]⟩,⟨2,0x528cfcf00001777e9da32,0x1000120101100,[.raw 2 0x1fdf75f 23 0x12e027d3501962f062b01263c1e3c1d0a1a3c0d02ac11]⟩,⟨2,0x9bfc45a93094f56945a32,0x200100111100,[.raw 2 0x3fdf55f 8 0x13102012f020c04]⟩,⟨2,0x1d3791dab111c7d80e6ce,0x1200100111100,[.raw 2 0x1fdf55f 8 0x131020c04012f02]⟩,⟨2,0x3bbe73a722b2185a24b3e,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,0x3e2d1cf84bdc27c3dd70a,0x1011210100100,[.raw 2 0x1d777df 12 0x13302090401390137013606]⟩,⟨2,0x10fca11860be2047fba76,0x1000120101110,[.raw 2 0x1fdf757 13 0x12e020104192f012b01261907]⟩,⟨2,0x6935ad199c6bc99627c9a,0x110200011001,[.raw 2 0x35ffd7d 25 0x137021e39143619330a32021d021902180614021306112315]⟩,⟨2,0x39aa30ffcb4223854814,0x110100011002,[.raw 2 0x35dfd7f 21 0x1370232391936192e012b012a0a1a1e150a116411]⟩,⟨2,0x21123953edb39282b3e1e,0x100201011011,[.raw 2 0x37fdd75 12 0x13901370136060133020904]⟩,⟨2,0x46115e736fb426660e30e,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12f020c04013102]⟩,⟨2,0x13495803defc60f4356cc,0x110100201100,[.raw 2 0x35dff5f 26 0x13402012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x6c3f99c7962cc9058fea,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013402]⟩,⟨2,0x84b5b0a3ddf922705662,0x1001021011011,[.raw 2 0x1f7dd75 10 0x1380201330131012f06]⟩,⟨2,0x18f37a1f6e9bdf453b96c,0x1001011210001,[.raw 2 0x1f75dfd 23 0x1930192e022b012801261e190a150a1164110134020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6147.length) := [(0x213704976e9233102e731c,12,14),(0xe4c9b29ba00ea21307330,13,55),(0xfe7f3fbe455e27e876392,13,56),(0x148900c809c3bcd9bea400,13,57),(0x6ac168d0ec888a036e9f4,14,14),(0xcff4b294c8907f9442698,14,55),(0x3585b14ce8a848a4e3468,14,56),(0xa40251e8294f2a02a947c,15,55),(0xdd71eefacd4d66d30a4,16,43),(0x5530cc5bd0bda15222c56,16,56),(0x9c2cc156c5b48a0fb9c0,18,29),(0x1015be44818d38beeb8d8,18,43),(0x9dac7f5d47fdbf783c24,18,50),(0x134c9d0c4368df73c95c0e,18,53),(0x1896770e3cca415400cf0,18,54),(0x27ce43ed0d2f3b930644,19,43),(0xe9819930e6717ffcb598c,19,54),(0x155a4fe6e646160f73c08,20,22),(0x2299fe20258bc47e4d3a72,20,46),(0xb73dca43bba9cbebc554c,20,57),(0x8babf8116bf47f0d2c58c,21,50),(0x5863fb111935028b4b006,21,57),(0xf5fd126e2809e6fb2510,22,33),(0x2b34634c79b6b416a366,22,39),(0x6cf79b4634e50ab290d2c,22,55),(0x1ecd2e2ed0e2391b60928,22,56),(0x40d1163175473b68d2804,23,29),(0x9cef94c2dcaf654888900,23,50),(0x4d2a0be6494b605a028b0,23,52),(0x356ea2cbc9b6268267d4,24,25),(0x15a64198a6e01cee4f9584,24,35),(0x253ea76c96660d5d8d3c2,24,44),(0xfb4e9e66a8f956e8a24a,25,43),(0x121edd793ffc8019f483fc,25,53),(0x11f8041ac93f289854654,26,54),(0x80802caea40f81466a5f2,26,57),(0x2e0115749f7cac7c44856,28,50),(0xbb737698f68ba16ad5206,28,54),(0xc42ddc4bd52c904bbe198,29,44),(0x60be304cc6b2a9b827822,29,45),(0x351cb6c3be5adfb841f32,29,46),(0x6b2a39aa591e8f51b5398,29,50),(0x7f8b5e7b9794e2d38814a,29,56),(0x734aa36f2733595dbb3c8,29,57),(0x8ea7a780c816195330f30,30,35),(0x6c6d92e5aff8372da848a,30,52),(0x6d360fa7c0e4d0d3030e4,30,54),(0x11b649a9921e02292100c,31,35),(0xa7dfef0f9becd3144745e,31,52),(0x9a91121f5588b41db6e8,32,32),(0x27c6e90a0f6ad9b666e94,33,33),(0x1ccd379c9248a26f221488,33,35),(0x10442b5b1cf6225cd7e4d6,33,52),(0x511956fe6e50f71c9b180,33,54),(0x9dd8ca70244d9f5f4663c,33,55),(0x146e0cf85b914510c0143e,33,57),(0x237611f448f8d2073a0fe,35,38),(0x425bf2b1b8107993fd2fe,35,43),(0x42071b5c845e406790e0c,36,43),(0x39cf9be4ac7af83db24b5,38,46),(0x13d6c043120d0563790f6,38,55),(0xbd7c33da232d52b08200,38,56),(0x1080bf8e579a84dd9ab1a,38,57),(0xcbfafcfece05f33e6f9,40,53),(0x20093731ed27d8479ecfe,41,52),(0x27ed4791a8f3d22eb882,41,57),(0x24a90c2b9555f802e1d06,43,46),(0x2618ad2cf2cd9151d258c,43,52),(0x797acc9ac43438a68236,43,54),(0x3106e11b9eebd1b7d5121,43,55),(0x21650f85f13d770ddcd56,43,57),(0xd654d228074ed66f66618,44,44),(0x78ab3b34331afaaaf349a,48,50),(0x46fab549f1c5cec6d993,49,54)]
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
theorem conclusion : AffineWireTree.Solves t6147 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6147

namespace W113Vega13.C08.N6149
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6149
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6149.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x25f89,0x200100111100,[.raw 2 0x3fdf55f 8 0x13102012f020c04]⟩,⟨2,66502,0x1200100111100,[.raw 2 0x1fdf55f 8 0x131020c04012f02]⟩,⟨2,0x33020,0x100100111200,[.raw 2 0x37df57f 8 0x131020132020c04]⟩,⟨2,54933,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,31995,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,1113,0x1000120101100,[.raw 2 0x1fdf75f 23 0x12e027d3501962f062b01263c1e3c1d0a1a3c0d02ac11]⟩,⟨2,99590,0x1010210101100,[.raw 2 0x1df775f 10 0x12e020a04012d020104]⟩,⟨2,14724,0x1010210100100,[.raw 2 0x1df77df 10 0x13302012d0203020106]⟩,⟨2,46536,0x110101021001,[.raw 2 0x35ddf7d 10 0x1370206040139020104]⟩,⟨2,0x1b7d9,0x1001010120100,[.raw 2 0x1f777df 10 0x1390201370136012f06]⟩,⟨2,52322,0x1001010120110,[.raw 2 0x1f777d7 10 0x1390201040137020604]⟩,⟨2,28011,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12f020c04013102]⟩,⟨2,0x1cc39,0x111021010011,[.raw 2 0x357ddf5 23 0x7d3501962f062b01263c1e3c1d0a1a3c0d02ac11012e02]⟩,⟨2,9399,0x1010010101112,[.raw 2 0x1df7757 16 0x1370132012e0223020c02010c012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6149.length) := [(18482,0,0),(36318,0,1),(37070,0,2),(36404,0,3),(35395,0,4),(36639,0,5),(37400,0,6),(35538,0,7),(36696,0,8),(36741,0,9),(36289,0,10),(35666,0,11),(36328,0,12),(18173,1,1),(36366,1,2),(36277,1,3),(36313,1,4),(36311,1,5),(36368,1,6),(36392,1,7),(36314,1,8),(36325,1,9),(36343,1,10),(36324,1,11),(36346,1,12),(31636,1,43),(0x23c513,1,50),(0x179588,1,52),(0x252457,1,53),(18458,2,2),(36296,2,3),(35766,2,4),(36460,2,5),(36713,2,6),(35722,2,7),(36432,2,8),(36528,2,9),(36110,2,10),(35856,2,11),(36313,2,12),(18158,3,3),(36381,3,4),(36310,3,5),(36325,3,6),(36295,3,7),(36301,3,8),(36297,3,9),(36301,3,10),(36303,3,11),(0x50092a,3,12),(0xc2185,3,13),(0x285fc,3,16),(0xe43b9,3,20),(0x2495b,3,21),(0x961c1,3,37),(844,3,40),(0x1b6f25,3,47),(0x1b9767,3,54),(18409,4,4),(36270,4,5),(36157,4,6),(36979,4,7),(36278,4,8),(36166,4,9),(36637,4,10),(36760,4,11),(36341,4,12),(18148,5,5),(36237,5,6),(36184,5,7),(36283,5,8),(36351,5,9),(36231,5,10),(36256,5,11),(36332,5,12),(17875,6,6),(35816,6,7),(36239,6,8),(36447,6,9),(35878,6,10),(36199,6,11),(36416,6,12),(0x10b971,6,52),(18522,7,7),(36157,7,8),(36105,7,9),(36521,7,10),(36822,7,11),(36310,7,12),(18143,8,8),(36353,8,9),(36202,8,10),(36238,8,11),(36362,8,12),(18210,9,9),(36169,9,10),(36132,9,11),(36381,9,12),(18147,10,10),(36556,10,11),(36340,10,12),(18339,11,11),(36317,11,12),(18150,12,12),(72524,12,43),(35015,12,44),(0x96203,12,45),(0x6ee76,12,49),(0xefb9b,12,50),(0x2b79e,13,35),(0x218f0,14,46),(12999,17,25),(79991,17,45),(31073,18,54),(75680,19,50),(5698,20,43),(0x2cf0c,20,45),(0x37953,20,46),(99076,21,46),(0x931f3,22,46),(0x498f2,22,48),(83890,22,50),(0x2d99e,22,54),(0xb4b68,24,35),(91966,24,46),(868,25,43),(13549,25,53),(0xcf6b0,25,54),(0x348c3,25,57),(0x8fd6d,26,46),(0x3694f,29,54),(0x1ffef,30,52),(0x3a27e,32,35),(0x68f58,32,46),(0x60839,33,35),(0x21aa2,33,46),(0x1f9b4,35,43),(0xaf455,35,45),(0x151386,35,50),(0x134346,35,53),(0x5453a,35,57),(59526,43,44),(3518,43,47),(65312,43,55),(15058,43,56),(0xba04c,44,44),(0x219a3,44,54),(0x14a890,44,55),(0x48665,44,57),(0x108191,45,50),(0x89870,45,54),(0x7ef33,45,57),(0x67a51,46,50),(0xf053d,46,51),(0x1cc64,46,54),(0x1c5c79,46,57),(0x1188cd,47,50),(0xfc09f,47,57),(0x52d2f,48,54),(0x5ffcc,50,52),(0x1deaed,52,54),(73712,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(603,![40,0,29,0,-29,6,20,-33,7,12,-11,-23,0]),(0x1f529,![0,1,-2,0,1,2,-1,0,2,2,-1,-3,-4]),(493,![25,2,1,0,9,-8,-40,-3,-8,-3,-14,6,3]),(36367,![0,4,2,0,-4,1,-2,1,-1,-2,4,0,-3]),(0x346d9,![1,-4,-1,0,-1,-1,0,1,0,0,2,0,-2])]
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
theorem conclusion : AffineWireTree.Solves t6149 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6149

namespace W113Vega13.C08.N6150
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6150
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6150.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x6b6d8cb1acd07eb7b12ab8,0x200100111100,[.raw 2 0x3fdf55f 8 0x13102012f020c04]⟩,⟨2,0x2b9fbcefce3299d2db7376,0x1200100111100,[.raw 2 0x1fdf55f 8 0x131020c04012f02]⟩,⟨2,0x8d979b8b376263574cba8,0x100100211100,[.raw 2 0x37dfd5f 27 0x1310219390538053314301423021c141908150a14280c1e0a4117]⟩,⟨2,0x33977bf3200a8985a8712c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12f020c04013102]⟩,⟨2,0xa4f6015831ce263f8b4d4,0x111001210011,[.raw 2 0x357ddf5 25 0x322f012902842328203e1d141a141614130a0d01cd13012e02]⟩,⟨2,0x3281920b7f8985187082b0,0x111021010011,[.raw 2 0x357ddf5 23 0x7d3501962f062b01263c1e3c1d0a1a3c0d02ac11012e02]⟩,⟨2,0x1b44dbe5ed6d25770650a4,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,0x22cd9cca39c48de7adff32,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x1213866ae41870c033a1f0,0x1000120111100,[.raw 2 0x1fdf55f 25 0x19360f31502e022b0f270620041e1418040f160d7315012f02]⟩,⟨2,0x153497247fad5155ea733c,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x1317608108b8c79cc4fce4,0x100100111200,[.raw 2 0x37df57f 8 0x131020132020c04]⟩,⟨2,0x2441996bfb7f47e4c1d61e,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13502012f022404]⟩,⟨2,0x3179bb4d3e54b38b429c,0x111201010001,[.raw 2 0x357ddfd 23 0x1937193319321930012b01281e1d14116411012e020104]⟩,⟨2,0x1ee3d73ffb5b693ff5d7aa,0x110100011002,[.raw 2 0x35dfd7f 21 0x13702053905380532052e021a04190211020e0a11]⟩,⟨2,0x3499eaa814e6b05ff65bdc,0x110100200100,[.raw 2 0x35dffdf 15 0x138021e39053501260a1a0c191e0b]⟩,⟨2,0x2ad04039d8a1ec77b4e26,0x110100201100,[.raw 2 0x35dff5f 26 0x13402012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x1c3a692eff799b48691658,0x1001210110100,[.raw 2 0x1f775df 31 0x1913832360533282e022b101d161b261978180213120e280d01fa19013902]⟩,⟨2,0x96c621ebb0f6a29370614,0x1011011200011,[.raw 2 0x1d75ff5 27 0x19390538053314301423021c141908150a14280c1e0a4117013102]⟩,⟨2,0x1f5e1c0d5095515de0a228,0x110101001012,[.raw 2 0x35ddf77 11 0x139021935012b012a1907]⟩,⟨2,0x2b60dc7dbc53ee4dd3cf20,0x110121000011,[.raw 2 0x35ddff5 8 0x12f022404013502]⟩,⟨2,0x2486b971da9b6e39c7f9e,0x1010010101112,[.raw 2 0x1df7757 16 0x1370132012e0223020c02010c012d02]⟩,⟨2,0x13ada6221b5319197bd2,0x1001011210001,[.raw 2 0x1f75dfd 23 0x1930192e022b012801261e190a150a1164110134020104]⟩,⟨2,0x7f31b62a45599b3f79eb8,0x1001011211001,[.raw 2 0x1f75d7d 29 0x4b397d351930192e022b02281e190a160a120196060196150138020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6150.length) := [(0x1856cb8860548f8e753a38,3,41),(0x12b4e30455ce56128176a4,12,43),(0x140674b8218afee2cf7950,13,13),(0x5e658477b4f69a69b6beb6,13,55),(0xf4db05148da9e5ba0782,13,57),(0x74737498f307a25263038c,14,14),(0x45392a551c04bfaa4dad4,14,57),(0x14171dcb4e5e7e04cae426,15,46),(0x31d49dae7d5176ab6d278,16,43),(0xddf3098f3156eac528c6a,16,57),(0x2d82af6b06b55e5311e88c,17,17),(0x223cb6c08271ad9e8c80a0,17,25),(0xd3187f51482578aec8fa4,17,29),(0x1e0db484bb06655e2bf84,17,43),(0x8042880d1f418ea32573e,18,43),(0x8367a9a49ffadfa809c750,18,54),(0x5cfa764d1c068fd584574,20,25),(0x55fc9c291ccb9a97fcb12e,20,44),(0xa31a441d9d6dbae2087c36,20,46),(0x183c9195909b0a97522a08,20,48),(0x8251a083630fc9131af8a,21,50),(0x967bed060dc5096e70008,21,56),(0xef72977e9cf021152386f6,22,46),(0xb10844e3ffc132b0c7200,22,49),(0x6e67950663b29050714c02,22,50),(0x72483da44129367593d4da,22,54),(0x2cbd9e4c780313ebceacda,22,57),(0x1592f8f7d0d8caf0135238,23,50),(0x300c386d3ff640f18d488,24,25),(0x55981f173e870a20a44b10,24,48),(0x1b882602094c69185c0dbc,25,29),(0x1271941a062b81c4cdb30,25,43),(0x9845fef990f8b12ccc13e6,25,44),(0x10455de91cb4e65c4cad0a0,25,50),(0xa1f49550163b71154f58cc,25,54),(0xde68efe01ee44e30a0cf8c,26,35),(0xed38382b94f4e450cdb4d0,27,57),(0x5af211709e865f99e7a4e,28,44),(0x16cfe12bad275e0544a6d0,28,50),(0x7501b5e172b23475cd208,29,29),(0x960bc3478bc3dd66df5292,29,44),(0x4c7ddeca6290dec62531d4,29,45),(0x2232e3e4d0fa4159331822,29,48),(0x532ecd4214556ef696ced0,30,52),(0x6389cf6fc240f0a6c4bc08,31,56),(0x88ec36fe71500a14ed6068,32,44),(0x3b0a9d792c2ab76aeadf06,32,46),(0xe41e3e95bd4ab7289f29c8,32,56),(0x1a24b5d55679bea15780650,33,35),(0x237987fcb169ea0ffec0,33,48),(0x2050e3850642ffa5092fd0c,33,57),(0x1eaf954558b2e8f2ec132,35,42),(0x1ffd48a3a973c202dbdff4,35,43),(0x194460c6a757190e2a7894,38,46),(0x27df602363e526f304aa09,38,57),(0x8b8bc56b537494d770bf,40,43),(0x43dfd8554e994e047bb84,40,53),(0x5335fb16cb9b509b4c539,41,53),(0x13ee02bf2a845c5d2667f,42,50),(0x148fd6a67043b6e2c259a2,42,56),(0xd5726f6135b3444a45b0b,43,44),(0xf19ca52699258e34cca52,43,46),(0x40db461d7a685234c34a9,43,53),(0x4650660a3afc75d0dcb57,43,55),(0xd29740b64c02868961520,43,56),(0x237490facce965c9299da3,44,50),(0x10fbc0a5ca3d287bd849303,45,50),(0xc56a2a85538e3ed26163fe,50,50),(0x11c386a5c5a4d472dc77959,54,56)]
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
theorem conclusion : AffineWireTree.Solves t6150 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6150

namespace W113Vega13.C08.N6151
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6151
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6151.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x38bc037e2d13d05b608,0x1000120101100,[.raw 2 0x1fdf75f 23 0x12e027d3501962f062b01263c1e3c1d0a1a3c0d02ac11]⟩,⟨2,0x19b6ca963348bc5c6a48,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x936a2440faaac6dcc48,0x200100111100,[.raw 2 0x3fdf55f 8 0x13102012f020c04]⟩,⟨2,0x1e017befc5cb8dfc7fc,0x1200100111100,[.raw 2 0x1fdf55f 8 0x131020c04012f02]⟩,⟨2,0xb118735de746e79bcc,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x57413e7b7c3c287f6b0,0x100100111200,[.raw 2 0x37df57f 8 0x131020132020c04]⟩,⟨2,0x66682ae30b7a70c33c,0x1000120101110,[.raw 2 0x1fdf757 13 0x12e020104192f012b01261907]⟩,⟨2,0x2404e5e398661280590,0x1000120111100,[.raw 2 0x1fdf55f 25 0x19360f31502e022b0f270620041e1418040f160d7315012f02]⟩,⟨2,0x224e7681554274fe398,0x1010210101100,[.raw 2 0x1df775f 10 0x12e020a04012d020104]⟩,⟨2,0x70ba5c4f3ef3b4ea20,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x1fce6c4366ccf81620,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x409c3acfb52a0af14c,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x80cff8c90d887ba018,0x101201011011,[.raw 2 0x377dd75 10 0x12d0203020106013302]⟩,⟨2,0x2abfe0b4b7c78f41ee0,0x111021010011,[.raw 2 0x357ddf5 23 0x7d3501962f062b01263c1e3c1d0a1a3c0d02ac11012e02]⟩,⟨2,0x92dec51f7e12269f80,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12f020c04013102]⟩,⟨2,0x2dc4274dcefdbde79b4,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6151.length) := [(0xbea06858f40ef3a7410,1,22),(0x21f46f5eb32ecf27f250,3,20),(0x51ac0038660e2fe8bc08,3,26),(0x2c1973d442b7e4fcf078,3,27),(0x3225bd5154d5f4afc1e0,3,28),(0x874d2d72a8b738e28c60,3,29),(0x75d6a4506eff2ad909e8,3,33),(0x8dfdac90074ca89f974,3,38),(0x1cf889e3e2ecbf7f2e4,3,41),(0x112a37990dffa30743a8,3,42),(0xa744b70319bc4ef12a0,14,14),(0xc64edd71d4598513c,16,43),(0xb761c20fd6ea4faf0cc,18,53),(0x15db925e5da1d9437b4,18,54),(0x14aa89a311987cff1c4,19,43),(0x9cc35b63ced8c746b34,19,54),(0x310d7877474ac81eacc,19,55),(0x1206064c3d8503ca4ec,20,43),(0x2732afbdb458d9843a48,20,46),(0xb58447705824f8fd25c,20,52),(0x140b0f36ce0c1415e3f4,20,55),(0x1033a3a4e643b097cb4,22,54),(0x9631bdbc8484111516,23,43),(0xb8c0267100b40d4cd38,23,55),(0x255976502fb53dd07c28,24,35),(0x82adc9e4e954675ef4,24,43),(0x2fe01423f151e2b9b64,24,44),(0x21f1433b1e974eebd468,24,52),(0x2a0bf7b6d79bc0a54d4,24,55),(0x9551ce871d16ffef748,25,39),(0x7b0280e3b5fd43601c,25,50),(0x17dbd6d8400b8f47647c,25,53),(0x2c4e71175804469d260,26,46),(0x4425db315e1ee4f22ec,26,52),(0xf8ad459d7a1b08e48b4,27,46),(0x97d4490df2c675c36a8,27,52),(0x8fe3830ab995ac21424,27,55),(0xa2522015971f8ae2f2,28,43),(0x417e81b01459f6777da,28,52),(0xeb207ccc44f0b5ee288,28,55),(0x2d4301e64c1ed251d200,29,29),(0x2cc83ab4cd43b49e878,29,43),(0x460c68c5147b0341fd8,29,44),(0x1e8e64b2fb8084ae053c,29,45),(0x2a83dd128af12f6289e8,29,50),(0x82627ae70f35b8faf48a,29,52),(0xf28b10e7e2f1eb3da90,29,54),(0x5af8b9d1bbb6f16e2a4c,29,55),(0x26ee57e33152618c0c,30,43),(0x5a857cc6ee6514a1050,30,55),(0xbdda531d0dd9bb5a04,31,43),(0xfdf53e6d18c21ff200,31,50),(0x18c36c99d9a25a06aeb0,32,35),(0xd4a95b6ff219296f58,32,43),(0xf727f1a8a87fa81a10,32,48),(0x39e8edfe22776dff8d2,32,52),(0x354b5eac0ad0626480e8,33,35),(0x2100001b48c0b466831c,33,46),(0x1bc22117acf980c444be,33,52),(0xe5fbfee934e9226f530,33,55),(0x164994eaf9bac23586c,35,38),(0xa52ef586a011784ce58,35,39),(0x28c8cd1cf74d705a88,35,53),(0x3917d37fc20afb7fc26,38,46),(0x15262b98e07308cea80,38,52),(0x2fb588e1098043f85b8,41,52),(0x4f77b436e94f8422b6,42,43),(0x332027d592c7af9318e,42,46),(0x528dc610e88f7d6f471,42,52),(0x76433ddbdc44470af10,42,55),(0xb5c29630fa035d6c0,43,43),(0x153d3bcf37da4692297,43,46),(0x138bacbdddbfd2c3ec62,44,54),(0xb8a2ea872b5d5c47ce,48,50),(0x327a0df24588d88c836,49,49),(0x2881191c3fa9397b7c2,54,54)]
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
theorem conclusion : AffineWireTree.Solves t6151 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6151

namespace W113Vega13.C08.N6155
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6155
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6155.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x25f0afe074bd52d6c2464a0,0x200100111100,[.raw 2 0x3fdf55f 8 0x13102012f020c04]⟩,⟨2,0x27545c4c5745d6dfa93716,0x100100111200,[.raw 2 0x37df57f 8 0x131020132020c04]⟩,⟨2,0x30b196054fe1bff2a96cd8,0x100100211110,[.raw 2 0x37dfd57 14 0x13102010401390133012d022308]⟩,⟨2,0xe23b074eaeb4e1a22674a,0x1012011001011,[.raw 2 0x1df5f75 12 0x1390201380134012d020108]⟩,⟨2,0x30e462952c8552d4544e9a,0x1011011200001,[.raw 2 0x1d75ffd 14 0x1390133012d0223080131020104]⟩,⟨2,0xcb08d1504c8ecb0ec4e3ca,0x1211011000001,[.raw 2 0x1d75ffd 10 0x130020c040131020104]⟩,⟨2,0x35c1a4d43222043319ea64,0x1011010000211,[.raw 2 0x1d77ff5 12 0x1370132012e060131020604]⟩,⟨2,0x1b3773f44fbe2df4a3d37a,0x200100111110,[.raw 2 0x3fdf557 10 0x1310201040130020c04]⟩,⟨2,0x599a02558b0c830d349798,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x86a165b5fcf704e1855926,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x12e024b374b2f0129039a233220141e5c1d141c281a0a191415141302e319]⟩,⟨2,0x1e7fb6b7ab5ccf3132e488,0x1000120111100,[.raw 2 0x1fdf55f 23 0x322e012b02210a2002190c1802100a0d28013713012f02]⟩,⟨2,0xda79b0b74e0be97261980c,0x1000120111110,[.raw 2 0x1fdf557 24 0x322e012b02210a2002190c1802100a0d0196013713013002]⟩,⟨2,0x78bae62e8f86b366b84944,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x11214973a02b43f288b317c,0x1001010210001,[.raw 2 0x1f77dfd 41 0x1e13801af3702c5367d344b3301fa2e102b06286422028e1946181e163c1208811b01340206020106]⟩,⟨2,0x699a4e905762b3dd73967c,0x1001010210011,[.raw 2 0x1f77df5 32 0x28372d362831232e022b101d121a4619021812140213141001b4190134020604]⟩,⟨2,0x161c260087fe0737d8d9e18,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1370132012e06012c02]⟩,⟨2,0x2450d118cea3cb8bac8596,0x1012010101100,[.raw 2 0x1df775f 12 0x1390138013406012d020104]⟩,⟨2,0x2e69377973bbad104e24f8,0x1010210100100,[.raw 2 0x1df77df 12 0x1330201390131012d020108]⟩,⟨2,0x58150e12d7be46218f2646,0x111001010211,[.raw 2 0x357ddf5 12 0x13701320131020608012e02]⟩,⟨2,0x265bbe22d2785c0d2a1504,0x111001210011,[.raw 2 0x357ddf5 31 0x4b374b2f0129039a233220141e5c1d141c281a0a191415141302e319012e02]⟩,⟨2,0xcc1a9ee626444dcbabb86,0x1010010200111,[.raw 2 0x1df7fd5 14 0x1370132012e022402230a012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6155.length) := [(0x1e2e78214ebeeccf72f498,1,22),(0x7365695ae1701b5b798618,1,38),(0x4709bed72eb757ab35337c,1,42),(0xaac56aea7f3e9d08c836,3,41),(0x101419f65af15f5f6b2e702,13,57),(0x9a9acb75656b1b76a02d04,14,14),(0x6913c24ae6f5682cca6d4,14,46),(0xff78041d90a87f919697c0,14,54),(0x2e5ac3263f6ad9fd0d78cd4,14,55),(0x2f6c7525fec93dcc5245334,17,45),(0x87e137a405cfef8fe3f44c,17,46),(0x162fb00ea4bef997e137f70,17,55),(0x28958b169f9777ebb96e92a,18,45),(0xdf63dd55a73f5be8e863da,19,49),(0x34d99405e5526d405fe6d06,19,53),(0x2c5294d090fbc01511cb8c,20,25),(0x22d064708e7d95ce40da20,20,43),(0x37fa99dd320512c9373dc4,21,50),(0x1c7746eeee3b4acccc3666,22,43),(0x191a0f03037bbf2d3b71458,24,25),(0x53d6645a128864ce45d2ae,24,45),(0x9bd02b508f4f2cd730b285e,24,52),(0x1d9ec1ab036ab3cb627d96,24,54),(0x1a743e81f11f6310f7de22c,25,29),(0x603c382e573a108ae57ac0,25,32),(0x2503130890d1870f43d47e,25,43),(0x2e04fb9ba7a0a3e6b2bd368,25,44),(0x51183de85090cd44d07712,25,57),(0x6078f03e47abefce89faecc,26,46),(0x4660da8af283a84a2319ed6,26,57),(0x43b01c9c34bb371f4b75dd0,27,57),(0x53a54ca11fa5e85446cf56,28,46),(0x1a743e81f11f6310f7de22c,29,29),(0x1f547e0a2684e13f7fc0d4,29,32),(0x1659a81d4314cff5e99fd9e,29,39),(0x17b5b68006375ffa6d38a96,29,46),(0x25c823daea3b822a44c4b8c,29,52),(0x4919521da754074d3dc328,30,50),(0x66412fa095750170fc65518,30,52),(0x2ee23903cc92dfb458d8d8,30,57),(0x10703b9ac96bc7f0f7956b4,31,54),(0x214d4e25bfa2252cc0d31c0,31,55),(0x9b208b477ba58cd8a86492,31,57),(0x17a5304cd264d0ef04b496c,32,32),(0x153dfa8adc4219cc874b29e,33,46),(0x3ed665c418c0b9d662851a,35,38),(0xe1ed85565a8bc1d98f3504,38,46),(0xe674d912cb405f5195ce1,38,52),(0x539acc3c9d6cb63ea7ed88,38,54),(0xae863b84b34f4059c3e966,38,57),(0x24511a242768a5f9b403d8,39,43),(0x49a5fa2c95c56f77437d28,39,50),(0x8be0abd8eab130886e63c,40,43),(0x577b41a3eac80469577226,40,57),(0x2277f4c476bf7eb753684,41,43),(0x2b437d51adc072be9924f6,41,46),(0x633dc951d5df66938c87a8,41,49),(0x87112b4e4ea6c8862e6499,42,46),(0x4aefbeb1e21dfda54555ee,42,50),(0x275a6121142ad92f86a0e,43,43),(0x7d0e16870aa960f15e39c0,43,52),(0xfa5d32db159b520c7e0fc,43,54),(0x3a795cf9dac308a83d1fae,43,55),(0x44d1e7ad0dc219e67447f,43,57),(0x31e1adf8273c4abd1787cad,44,44),(0xb65432ec1d8dadef2cc979,45,55),(0x8508daf3809ad539c01c7e,49,55),(0x330d408f7dfb9f01e9b11a2,50,50),(0x20ca45d65e754a6d20c61cb,50,51),(0x127b7ac1238aced0d524d50,50,52),(0xdefe504424e9e24947822a,54,54)]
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
theorem conclusion : AffineWireTree.Solves t6155 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6155

namespace W113Vega13.C08.N6159
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6159
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6159.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x26805,0x200100110100,[.raw 2 0x3fdf5df 10 0x13902012f020c020306]⟩,⟨2,0x1f207,0x200100111100,[.raw 2 0x3fdf55f 8 0x13102012f020c04]⟩,⟨2,0x29cf7,0x2000110100100,[.raw 2 0x3fd77df 10 0x13b0201370206020306]⟩,⟨2,2499,0x1000210100100,[.raw 2 0x1ff77df 29 0x13b02322c01281e210a1f3e1d0a1a0a1614140a12140d01d20301cd17]⟩,⟨2,0x1dd16,0x1010210100100,[.raw 2 0x1df77df 10 0x13302012d0203020106]⟩,⟨2,54737,0x1110200011011,[.raw 2 0x15ffd75 14 0x1370224020306013b0132012c06]⟩,⟨2,61769,0x1011010000211,[.raw 2 0x1d77ff5 12 0x1370132012e060131020604]⟩,⟨2,26356,0x1011011000211,[.raw 2 0x1d75ff5 8 0x132020c04013102]⟩,⟨2,58709,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1370132012e06012c02]⟩,⟨2,45491,0x111001210011,[.raw 2 0x357ddf5 23 0x53c0537052f0a230220021d021c021a02150f13012e02]⟩,⟨2,8371,0x111001211011,[.raw 2 0x357dd75 23 0x53c0a2c1e230421041d021c0616040d14031913013b02]⟩,⟨2,66533,0x111201010001,[.raw 2 0x357ddfd 27 0x193419321930192e022b01280126281d0a11320c6415012e020104]⟩,⟨2,92777,0x100100110200,[.raw 2 0x37df5ff 10 0x139020132020c020306]⟩,⟨2,4172,0x1001010211001,[.raw 2 0x1f77d7d 40 0x1963701963601963502ac2e01962c0c2b07280a1a78193c1604d80304f117013c01340132020c08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6159.length) := [(5980,0,0),(11327,0,1),(10925,0,2),(10775,0,3),(12129,0,4),(10666,0,5),(10333,0,6),(11089,0,7),(10966,0,8),(11076,0,9),(10567,0,10),(11015,0,11),(10224,0,12),(5497,1,1),(11052,1,2),(11253,1,3),(11378,1,4),(11287,1,5),(11162,1,6),(11306,1,7),(11225,1,8),(11231,1,9),(11146,1,10),(11142,1,11),(11301,1,12),(0x99db1,1,55),(5091,2,2),(11261,2,3),(11042,2,4),(10961,2,5),(10428,2,6),(12258,2,7),(11373,2,8),(12111,2,9),(10654,2,10),(11612,2,11),(10483,2,12),(5692,3,3),(0xdecaa,3,4),(11420,3,5),(11398,3,6),(11465,3,7),(11348,3,8),(11440,3,9),(11395,3,10),(11332,3,11),(11432,3,12),(0x29a49,3,20),(51033,3,38),(6148,4,4),(10657,4,5),(10458,4,6),(10876,4,7),(10873,4,8),(10847,4,9),(10760,4,10),(10956,4,11),(10295,4,12),(5739,5,5),(10991,5,6),(11636,5,7),(11503,5,8),(11875,5,9),(11285,5,10),(11283,5,11),(11005,5,12),(5337,6,6),(12524,6,7),(11445,6,8),(12031,6,9),(10764,6,10),(11822,6,11),(10811,6,12),(0x1f428,6,35),(0x19cd87,6,49),(0x2fcb8,6,50),(5288,7,7),(11130,7,8),(10143,7,9),(12178,7,10),(11200,7,11),(12529,7,12),(5704,8,8),(11589,8,9),(11321,8,10),(11159,8,11),(11489,8,12),(5855,9,9),(11485,9,10),(10807,9,11),(12120,9,12),(5623,10,10),(11506,10,11),(10877,10,12),(5671,11,11),(11945,11,12),(5402,12,12),(10187,12,55),(0x19650,14,33),(0x74335,14,55),(0x5d9cc,15,46),(797,18,43),(81179,18,50),(18791,18,59),(74342,19,59),(23865,20,43),(0x89cf3,20,50),(0xad0c2,20,52),(0x6a565,20,60),(0x71f55,21,46),(0x5f10c,21,50),(0x2f644,21,60),(39914,24,35),(72365,24,60),(27383,25,43),(0x4fcc0,25,56),(0x3a49c,25,60),(1535,28,46),(0x2ca0f,28,60),(21968,29,43),(0x32188,29,46),(0x3e27b,29,49),(0x358f6,29,60),(0x1cec4,30,59),(62484,32,46),(13183,32,52),(0xa692c,32,54),(0xaf065,32,60),(0x1ccea,33,33),(0x169849,33,35),(5795,33,54),(30353,34,43),(0xea2bc,34,60),(0x2078a6,35,53),(0x209a3,35,58),(0xb3810,36,49),(0x2a1774,36,50),(0x44766,36,57),(70207,37,50),(2238,40,43),(4627,40,50),(688,43,43),(2252,43,44),(0x18df7,43,52),(3395,43,54),(50884,43,55),(9576,43,60),(0xc2f6d,46,51),(0xf09e4,46,55),(0xc2ebe,46,56),(0x325ee,46,57),(0x191e2a,47,55),(0x1d18f6,48,50),(0xbed5f,49,59),(0x398a6,50,52),(37,52,56),(51612,52,58),(0x22387,52,60),(0x45db3,53,54),(0x47e37,54,56),(0x470ba,55,58),(0x2a928,56,60),(0x2c750,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x22080,![0,0,1,0,0,1,0,-2,1,4,-1,-2,0]),(1037,![2,0,6,0,-1,14,-4,-25,14,40,-13,-17,-4]),(283,![16,0,34,0,10,12,32,-40,-4,-27,19,-15,32]),(4,![16,0,-12,0,22,31,-40,-5,-4,-25,36,-39,-40])]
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
theorem conclusion : AffineWireTree.Solves t6159 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6159

namespace W113Vega13.C08.N6161
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6161
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6161.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x27c4f,0x200100110100,[.raw 2 0x3fdf5df 10 0x13902012f020c020306]⟩,⟨2,0x1eff9,0x200100111100,[.raw 2 0x3fdf55f 8 0x13102012f020c04]⟩,⟨2,48283,0x2000110100100,[.raw 2 0x3fd77df 10 0x13b0201370206020306]⟩,⟨2,6810,0x1000210100100,[.raw 2 0x1ff77df 29 0x13b02322c01281e210a1f3e1d0a1a0a1614140a12140d01d20301cd17]⟩,⟨2,0x299ea,0x1000210101100,[.raw 2 0x1ff775f 23 0x12e0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,39201,0x1000110200100,[.raw 2 0x1fd7fdf 29 0x13b020a37052f0a2c142304210220021e021d021c0419041614031919]⟩,⟨2,39012,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,38063,0x1010210100100,[.raw 2 0x1df77df 10 0x13302012d0203020106]⟩,⟨2,10713,0x1110200011011,[.raw 2 0x15ffd75 14 0x1370224020306013b0132012c06]⟩,⟨2,19583,0x1011010001211,[.raw 2 0x1d77f75 10 0x13c0201040139020604]⟩,⟨2,26145,0x1011011001211,[.raw 2 0x1d75f75 10 0x132020c020306013902]⟩,⟨2,13378,0x111001010211,[.raw 2 0x357ddf5 12 0x13701320131020608012e02]⟩,⟨2,0x1e30a,0x100100110200,[.raw 2 0x37df5ff 10 0x139020132020c020306]⟩,⟨2,85028,0x1001010210011,[.raw 2 0x1f77df5 34 0x233a2d3737360a31232c042b041d161a46190418161404131a1001dc1b0134020604]⟩,⟨2,89788,0x1012010000111,[.raw 2 0x1df7fd5 13 0x13c013a013701320209012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6161.length) := [(2329,0,0),(3633,0,1),(3631,0,2),(4437,0,3),(4697,0,4),(4383,0,5),(4076,0,6),(4553,0,7),(4303,0,8),(4207,0,9),(4573,0,10),(4622,0,11),(4556,0,12),(2358,1,1),(4668,1,2),(4474,1,3),(3598,1,4),(4478,1,5),(4475,1,6),(4442,1,7),(4454,1,8),(4440,1,9),(4472,1,10),(4499,1,11),(4467,1,12),(0x65c64,1,14),(0x37dde,1,20),(20236,1,22),(0x2c7844,1,50),(0xf5b34,1,55),(0x321fd,1,56),(0x76b1d,1,60),(2260,2,2),(4453,2,3),(3664,2,4),(4503,2,5),(4341,2,6),(4484,2,7),(4525,2,8),(4462,2,9),(4540,2,10),(4465,2,11),(4195,2,12),(2114,3,3),(4440,3,4),(4231,3,5),(4270,3,6),(4199,3,7),(4221,3,8),(4234,3,9),(4260,3,10),(4259,3,11),(4187,3,12),(0xc9e33,3,15),(0xa1da0,3,17),(0x8fd52,3,22),(0x320d7,3,26),(19175,3,27),(0xb1673,3,55),(2363,4,4),(4495,4,5),(4521,4,6),(4452,4,7),(4499,4,8),(4520,4,9),(4316,4,10),(4299,4,11),(4503,4,12),(2198,5,5),(4661,5,6),(4146,5,7),(4319,5,8),(4134,5,9),(4162,5,10),(4159,5,11),(4041,5,12),(2195,6,6),(4331,6,7),(4283,6,8),(3493,6,9),(4473,6,10),(4498,6,11),(3542,6,12),(0x119926,6,50),(0x9464d,6,52),(0x165562,6,61),(2074,7,7),(4234,7,8),(4404,7,9),(4144,7,10),(4163,7,11),(4333,7,12),(2073,8,8),(3756,8,9),(4358,8,10),(4527,8,11),(4101,8,12),(1534,9,9),(4860,9,10),(5227,9,11),(4085,9,12),(1973,10,10),(3893,10,11),(4555,10,12),(21493,10,43),(1806,11,11),(4454,11,12),(2046,12,12),(0x338e6a,12,50),(0x2bd1d,14,46),(36914,14,55),(0x39ec4,15,46),(0x435b7,17,46),(11922,20,43),(513,20,58),(2399,21,43),(22988,21,46),(52349,21,50),(12307,22,43),(0x5a517,22,58),(0xd22fb,24,35),(0x2734a,24,46),(0x4a6b2,24,52),(9231,25,43),(0x1c213,25,56),(0x43fbc,25,57),(0x8c124,25,61),(0xd2de5,26,46),(1933,28,43),(40778,29,43),(17052,29,46),(0xbca0a,29,49),(0x52c42,29,50),(0x436bb,29,52),(0xb1441,29,61),(593,30,43),(0x5d94c,32,35),(0x727c6,32,52),(0x27a45,32,54),(0x43c9f,32,59),(0x7e9e3,33,35),(0x62f4a,33,46),(37714,33,55),(0x1c948,35,43),(0xd5681,35,56),(44904,36,43),(8490,36,56),(587,40,43),(0x7da4b,46,57),(0x167d55,47,50),(0x45cb6,47,61),(0x21581,48,61),(0xc0dce,49,55),(0x1a6f20,50,52),(0xbf7fc,50,60),(0x787cb,51,59),(0xf5d81,52,58),(0x16cf12,52,61),(74317,53,54),(0x7a5aa,53,58),(62725,54,55),(0x65f12,54,60),(0x5917b,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(3746,![2,0,4,0,-1,-3,1,-3,0,3,-4,2,4]),(1102,![8,0,20,0,-2,-19,2,-7,-16,0,-5,15,40]),(1508,![10,0,9,0,-8,-28,-30,1,-15,15,5,14,40]),(1307,![10,0,2,0,-3,-2,18,-6,12,40,-19,-29,11])]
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
theorem conclusion : AffineWireTree.Solves t6161 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6161

namespace W113Vega13.C08.N6162
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6162
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6162.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x2f16d2698b36e82086236ea0,0x200100110100,[.raw 2 0x3fdf5df 10 0x13902012f020c020306]⟩,⟨2,0x3056525fff35b0481855a414,0x200100111100,[.raw 2 0x3fdf55f 8 0x13102012f020c04]⟩,⟨2,0x6bede69bcfbb40b8f192553e,0x110201010001,[.raw 2 0x35fddfd 32 0x1963d193b7d2e062b01280a213c20781d02ac0c02c513013c013a012c020108]⟩,⟨2,0x11e77f93bf50fc64349a0c8e,0x110201011011,[.raw 2 0x35fdd75 25 0x53d0537142402210220041d021928030a011413013b020904]⟩,⟨2,0xca66bfc5a3ec78d8f17e7b8,0x1200100110100,[.raw 2 0x1fdf5df 27 0x143d053b283a143928370f2e012b0820121102104115012f020304]⟩,⟨2,0x76046ab4f3c4a61c5cae79c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x131020c04012f02]⟩,⟨2,0x199a780ff3bbb3e87c3ecc32,0x100100210100,[.raw 2 0x37dfddf 21 0x13902053d0534021d0419021502140a0c1e030a11]⟩,⟨2,0xfc624db2bde321811bae22c,0x1001210100100,[.raw 2 0x1f777df 25 0x13b020904053d0537142402210220041d021928030a011413]⟩,⟨2,0x2e9976fe5662d3a5e87a131a,0x100101210100,[.raw 2 0x37ddddf 25 0x139020604053d05370534052e021d04190216021414030a13]⟩,⟨2,0x5042ba89ba10858b00d8250e,0x1000210100100,[.raw 2 0x1ff77df 29 0x13b02322c01281e210a1f3e1d0a1a0a1614140a12140d01d20301cd17]⟩,⟨2,0x13e653e5265582b30fd62222,0x1000120100100,[.raw 2 0x1fdf7df 33 0x13b0202ac3504d82f02ac2c0b2b012802ac270182210a1a01f00d08fe03078415]⟩,⟨2,0xcfc01b3f533c6895315e714,0x1011010000211,[.raw 2 0x1d77ff5 15 0x13c013a0137013202090131020604]⟩,⟨2,0x2f15b1b528b622a2a5063e58,0x1211011000001,[.raw 2 0x1d75ffd 10 0x130020c040131020104]⟩,⟨2,0x7413b56594e91b5a19014cd0,0x1001010101102,[.raw 2 0x1f7775f 29 0x13c013a012d022302030a053d0537142402210220041d02190a011411]⟩,⟨2,0x6de479629611907a01076ec6,0x1011010200011,[.raw 2 0x1d77ff5 23 0x53d05370534052e021d0419021602140a110131020604]⟩,⟨2,0x2f3348e47ee098823261008,0x1011010201011,[.raw 2 0x1d77f75 25 0x53d05370534052e021d04190216021414030a130139020604]⟩,⟨2,0xeb5ee3d3c610809a24e43dc,0x210010000101,[.raw 2 0x3df7fdd 21 0x23d013c013a013701320231020d012c020c020106]⟩,⟨2,0xf909554bd5e8e88269f2d64,0x210010000111,[.raw 2 0x3df7fd5 21 0x23d013c013a0137013202310401020f012c020c04]⟩,⟨2,0x2aa76cac5d5a7177ba9e4634,0x1012010000111,[.raw 2 0x1df7fd5 13 0x13c013a013701320209012c02]⟩,⟨2,0x2c3b187ed8f4033645bf74fe,0x110100201100,[.raw 2 0x35dff5f 23 0x1340201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x237647c301459a7c723793c0,0x111001210011,[.raw 2 0x357ddf5 31 0x4b374b2f0129039a233220141e5c1d141c281a0a191415141302e319012e02]⟩,⟨2,0x2e9ff02c3f0940454ee38350,0x101201010011,[.raw 2 0x377ddf5 34 0x12d02010402933d193302c52e0b2b01280a2178200a1601e6140a0d04a60c04f117]⟩,⟨2,0x1d32933e3d3218fd18dbc3e2,0x101201011011,[.raw 2 0x377dd75 10 0x12d0203020106013302]⟩,⟨2,0xfb616f5a2dea7260c67a34,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x19f44d57f73ae853af905cf6,0x210011000011,[.raw 2 0x3df5ff5 37 0x13d020104323c01be37193601f0313c2d022a061b1e1a2e1828141a12018811281004ab1b]⟩,⟨2,0x3e1a725982e5493eaead2948,0x110021000001,[.raw 2 0x35fdffd 21 0x13d020121011e011a041801140113010d0a010a11]⟩,⟨2,0x42d71386faef071e3a1a380,0x1110100200100,[.raw 2 0x15dffdf 33 0x13b013701340206080f3d1432052f282c012b1427021e081a12195a031e014117]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6162.length) := [(0x2db60a0bbe736013f61a0cda,1,42),(0x3518eff7f8092e16281fcdec,3,38),(0x1551abe61a77ac16c37a76a8,13,14),(0x66a63a88ee6fde7ae97ff7e4,14,14),(0xc8e9d259ea1dce0aeaac44,14,33),(0x36fc794356616f1a611d46a,14,43),(0x20dc1aed1d2a0d045799f796,14,55),(0x108d94f1a8291c15db4395fb0,15,46),(0x94f1f1b6f9c5af9dfeea48a,15,58),(0xdef7cfe49d8251f602192bc,16,43),(0xbb3f3034b12d629e0460ac8c,16,55),(0xaace792ec41142227685f940,17,17),(0x3ec9ed9b39232fad737734c0,17,25),(0xd03ca57eda150bb4c7b6cbc,17,58),(0x62d8246eb026fbf8001ef66,18,43),(0x7ef8aa4de3caa5656977f4c4,18,55),(0x61d15e02406ed6af5e3db98c,20,20),(0x29de9b7521dbb2e2a8951f10,20,50),(0x21cb45878fd82712e07e0d38,21,25),(0x1c56c11c0c3f29eb8f87169a,21,61),(0x214d6ab0da4fcd1309df869c,22,22),(0x6b4f2af6af5af59bfdd7d550,22,39),(0x6e837d50d8956b638f8b402,22,43),(0x9fae0f0da6ea444f37d5c8f4,22,50),(0x28c67be436b73aed651cf442,22,61),(0x1afad72bc211baba8a9cce1c,23,25),(0x15bd6680366c67bba1bf67e4,23,29),(0x89407cad89293c4c66af84b8,24,25),(0xb945865c580b5bb44fbe664,24,44),(0xc59d392dff47914ab3175d4,25,25),(0x1fe717bc1dd846b4043d8c98,25,28),(0x507f657037fa53a2a9538564,25,29),(0xae4897177c67ec9d783f67e,25,43),(0xd4a06c43fc3427e389cc4b98,29,29),(0x11c9695c8b9ad865b1b246dc,30,52),(0x1493e02c1b7bf538bbfac9c4,31,33),(0xa7cc603e06c46257ab036d2e,31,55),(0x1065c3cb1b09af4ea7a78c76e,32,52),(0x13b76069dcbe53143a697554,32,57),(0x82005ec5420ed42d0e4806,32,59),(0x204a2857719ab8a6f21bc64cc,33,61),(0x55fbe6959e1a31c32590be6,35,38),(0x1b29fda55c1068b5300042c,35,40),(0x6aed1f927ea60b60932550c,35,42),(0xe06aebc8e763a89054e86b,37,43),(0xa01df660daaa4bf8054ee9,38,43),(0xe0b28a02d6363b4f83a512d,38,44),(0x3558784423ff376d8b829ac7,38,46),(0x8fae4741d985211ade4863a,38,52),(0x1270888e593a2b9fc27b4561,38,54),(0x2ecb98f475ac350c6797d71b,38,58),(0x3b54ae2ae2349c83c8f5298c,38,61),(0x147098763f223b38c457fb9,40,43),(0x1cbd79954c6cbed8d9753920,40,50),(0xbe48b9279186462c29b9da7,40,55),(0x1be38d3480d5882a4084733,40,61),(0x7133d935e1f12421ad13324,41,60),(0x156529f4b11cbba5e954c859,41,61),(0x7339186c718d95ca7370649,42,46),(0x10ec35781a1294660eeb2096,42,58),(0x1075a536d4357585e8e87d22,42,61),(0xbcba68daa07dd169bce0305,43,46),(0xfb71843673c504e2b1a5169,43,54),(0xfa14299e8cc8ea43bde9cce,43,55),(0xbb0d876ca77d810e30d705b3,44,44)]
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
theorem conclusion : AffineWireTree.Solves t6162 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6162

namespace W113Vega13.C08.N6163
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6163
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6163.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x151889b7ffcff5d07083a,0x200100111100,[.raw 2 0x3fdf55f 8 0x13102012f020c04]⟩,⟨2,0x56ac719a3434338e3fcc,0x1200100111100,[.raw 2 0x1fdf55f 8 0x131020c04012f02]⟩,⟨2,0x2a1a4e4ff8a97d21af5c,0x1200101110100,[.raw 2 0x1fdd5df 14 0x139020c02060601360203020106]⟩,⟨2,0xbba7bdec983c251f1a2,0x1000110201100,[.raw 2 0x1fd7f5f 23 0x12e02323b1939012a012946230a200e1d0a190a165513]⟩,⟨2,0x8844cedf02748d0549e4,0x1000210101100,[.raw 2 0x1ff775f 23 0x12e0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0xa158ffb08ad86435a5fa,0x1001010100102,[.raw 2 0x1f777df 16 0x1370132022e012d02230a013b022404]⟩,⟨2,0x206a1bdaeaabf610313a,0x1011010001211,[.raw 2 0x1d77f75 14 0x1370132012e0203080139020604]⟩,⟨2,0x118253e0ec74eb25e9ac,0x1011011001211,[.raw 2 0x1d75f75 10 0x132020c020306013902]⟩,⟨2,0x87f43ba9e212eab5fcc0,0x110101011012,[.raw 2 0x35ddd77 16 0x13b02240401370132022e012d02230a]⟩,⟨2,0x3ce9156984cf736e70bc,0x1110200010011,[.raw 2 0x15ffdf5 12 0x1370224040132012e012c06]⟩,⟨2,0xf9b18c471e3225d48808,0x1001010120100,[.raw 2 0x1f777df 8 0x13802013b022404]⟩,⟨2,0x33ebe87eab34f7921152,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x6d5a897481a8076122b2,0x110100201100,[.raw 2 0x35dff5f 23 0x1340201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x65b39673f1792141504,0x110101201100,[.raw 2 0x35ddf5f 34 0x134020604233a2d3737360a31232c042b041d161a46190418161404131a1001dc1b]⟩,⟨2,0x167ce7cb274896594094,0x121001011011,[.raw 2 0x377dd75 6 0x13b02013302]⟩,⟨2,0x4b48881e0164c32b9ff6,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩,⟨2,0x633271941b92d5c5a6e0,0x1010210100100,[.raw 2 0x1df77df 10 0x13302012d0203020106]⟩,⟨2,0x200f47f1d2e8850f39d8,0x1010210101100,[.raw 2 0x1df775f 10 0x133020304012d020104]⟩,⟨2,0xfde96af529c9fcc7afe,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x5aa610e5a27823b4c92c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12f020c04013102]⟩,⟨2,0x8a2d74661a49776d223c,0x100100111200,[.raw 2 0x37df57f 8 0x131020132020c04]⟩,⟨2,0x224238c11660df23cd42,0x111021001011,[.raw 2 0x357df75 13 0x12f020304193a012b01261907]⟩,⟨2,0xfe3bb76821a8ff54aea,0x1001010210001,[.raw 2 0x1f77dfd 41 0x1e13801af3702c5367d344b3301fa2e102b06286422028e1946181e163c1208811b01340206020106]⟩,⟨2,0x2d63f316e42f5fc68e74,0x1001010210011,[.raw 2 0x1f77df5 34 0x233a2d3737360a31232c042b041d161a46190418161404131a1001dc1b0134020604]⟩,⟨2,0x314b867f9da410c09de6,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013402]⟩,⟨2,0xaa112642eb2a6f786f4c,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1370132012e06012c02]⟩,⟨2,0x4532dcde8c478f5b34e,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x167677af8b1300fd0c86,0x101201010011,[.raw 2 0x377ddf5 10 0x12d0201040133020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6163.length) := [(0x3b6dca32288daf762f4,1,22),(0x5308120f49c5df767234,3,43),(0xbfe92386557b791d31be,12,43),(0x2322b4c7918f2ca3e9964,13,54),(0xd526c8f8f1dcb2982ea8,14,14),(0x31a74f1bb29abe05f7a0e,14,55),(0x2837725e8c0aa9addc258,15,46),(0x5eacf3c9f16864b81ccc,17,17),(0x1b098f22986d06acd9c38,17,25),(0x89809f9996e898db8c64,17,35),(0xc6283cbc8e698e445c64,17,55),(0x58cea8f5600a622b2a68,19,53),(0xc6b67946eb0fe266f314,20,25),(0x11429b9136d055e06b64c,20,29),(0x1135b0d32986bcb111fba,20,58),(0x269a849277ade71deb5da,20,59),(0x265a55dd5bc4f318de47e,21,50),(0x38c8a3a229e9dfeaa1728,21,58),(0x4e6ee0896ac2fb6f113e,22,58),(0x4038d1a047fe155032b18,24,35),(0x2b84cd47162b1ec0cbae,24,52),(0x238c5873f032e1e681206,24,54),(0x694eea345cd2fca9a0a4,25,25),(0x5433e5c768018c21a66a,25,43),(0x1cfb3a9f66ff3ce22034c,25,44),(0x472ce281c39a0995b71e,25,50),(0x5a94cde9690be4f49250,25,56),(0x303abeb9ec016bbc75140,26,35),(0x5d389777665a1878a1cf2,26,46),(0x27d820e0020a42bf46c8,26,55),(0x6a09b584c40166d1dfa6,28,46),(0x1c6f194658fdec7911b8,29,29),(0x401555df104fc4117be2,29,43),(0x63361c9cc66421b4f129a,29,44),(0xb1950025f26c4e310d52,30,50),(0x14b5d06b5f2f50b289188,31,55),(0x2525fbf0cf72d068c3b4,32,32),(0x1a5a14ef1821a855c70,32,43),(0x1b32fec5f378af5a6a83c,32,48),(0x2db49372818ff634504be,32,52),(0x53a379cc38c70932bba8,32,57),(0x27565b7fdb1600fd6ade0,33,35),(0xb044ecf84810b64f5152,33,55),(0x76361c7a82bfdb188b00,35,50),(0x8fa3e4c5135bd3f2b911e,35,56),(0x5a866d982429c0d587e5e,35,57),(0x144a97c6f1769fc529184,38,46),(0xdeb2b3059ba9b773112,38,58),(0x2dd67f5a198898a38b441,39,54),(0x99064f1b28c840a3db66,40,59),(0x3b8c8368fe5237b9d1e3,41,46),(0x758b6346b20dfa3fc124,42,46),(0x6b6ad944726bc66514,43,43),(0x3b42175691ee5d6adc9,43,44),(0x7e2521f9e6da3dd7c403,43,46),(0x23503e26c3b5ded4d0c0,43,48),(0x2426dd2db18878545c6f,43,51),(0x69522a4e5985a19ebcf4,43,52),(0x3cafe5c6fdf8d1b094ef,43,55),(0x5a0062d7a9652b4faac8,47,56),(0x6f667af95f1a81ca203db,48,50),(0x2da8ce5826d77e65b3a5e,48,56),(0xa841f8baf10115fd60b5,50,52),(0x223d7f3db5039682e5982,52,58)]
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
theorem conclusion : AffineWireTree.Solves t6163 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6163

namespace W113Vega13.C08.N6164
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6164
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6164.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x13982eedd6e12df12671a,0x200100111100,[.raw 2 0x3fdf55f 8 0x13102012f020c04]⟩,⟨2,0x24df361d27d60558a250,0x1200100111100,[.raw 2 0x1fdf55f 8 0x131020c04012f02]⟩,⟨2,0x38ac7e59f2e0815f77d0,0x1001010100102,[.raw 2 0x1f777df 18 0x1370132022e012d02230a013a0224020106]⟩,⟨2,0xb3973348d55b0d29dc7c,0x1001010100112,[.raw 2 0x1f777d7 18 0x1370132022e012d022302010c013a022404]⟩,⟨2,0x8a86ce8a730594ff917e,0x1000120101110,[.raw 2 0x1fdf757 13 0x12e020104192f012b01261907]⟩,⟨2,0xaf45a8cb7a5ab74d441e,0x1000210101100,[.raw 2 0x1ff775f 23 0x12e0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x6db52fcbab814599ce84,0x1000120111110,[.raw 2 0x1fdf557 24 0x322e012b02210a2002190c1802100a0d0196013713013002]⟩,⟨2,0x5f287c41013d465adbdc,0x110100201100,[.raw 2 0x35dff5f 23 0x1340201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x1a3da57d47333a9f08ce,0x110101201100,[.raw 2 0x35ddf5f 32 0x13402060428372d362831232e022b101d121a4619021812140213141001b419]⟩,⟨2,0x2c2bb1011b8c533a9bd4,0x1011010001211,[.raw 2 0x1d77f75 14 0x1370132012e0203080139020604]⟩,⟨2,0x2d922335120b6b5870aa,0x1011011001211,[.raw 2 0x1d75f75 10 0x132020c020306013902]⟩,⟨2,0x9dda92c660bc9cd3d8b8,0x1001010120100,[.raw 2 0x1f777df 10 0x13802013a0224020106]⟩,⟨2,0x4bc4c611e01692218952,0x1001010120110,[.raw 2 0x1f777d7 10 0x138020104013a022404]⟩,⟨2,0x389c03932b7b3d089d9c,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0xe0ad2547d809d972ced0,0x110101011002,[.raw 2 0x35ddd7f 18 0x13a02240401370132022e012d022302010c]⟩,⟨2,0x130a2d5fe140a6d19fee,0x1110200010011,[.raw 2 0x15ffdf5 12 0x1370224040132012e012c06]⟩,⟨2,0x65f0b26dbfd3ca65c2f8,0x1010210100100,[.raw 2 0x1df77df 10 0x13302012d0203020106]⟩,⟨2,0xdaddde7880994677356,0x1010210101100,[.raw 2 0x1df775f 17 0x13a0133012e0127020c020b012d020104]⟩,⟨2,0x30f6a22c1aa66f3ff78e,0x111001010211,[.raw 2 0x357ddf5 27 0x53a0539053805370a320a230421021d0211020e0a011417012e02]⟩,⟨2,0x2f5ccfec45ff9b080650,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x29f55a571c75f357861c,0x100100110200,[.raw 2 0x37df5ff 10 0x139020132020c020306]⟩,⟨2,0x808d07de83dc5e98c3d2,0x100100111200,[.raw 2 0x37df57f 8 0x131020132020c04]⟩,⟨2,0x269866f1df94bdb75676,0x1211011000001,[.raw 2 0x1d75ffd 10 0x130020c040131020104]⟩,⟨2,0x417417f95b727db29078,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12f020c04013102]⟩,⟨2,0x9d4388333a98535f28ba,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1370132012e06012c02]⟩,⟨2,0xb1cda92086457e0d722e,0x1001010210001,[.raw 2 0x1f77dfd 41 0x1e13801af3702c5367d344b3301fa2e102b06286422028e1946181e163c1208811b01340206020106]⟩,⟨2,0x2b9fb582141c9a4b1bb2,0x101201010011,[.raw 2 0x377ddf5 17 0x12d020104013a0133012e0127020c020b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6164.length) := [(0x130fbffd38f015756b484,1,38),(0x347eca7bb6d47f7cc8c0,1,40),(0x170a9f024664b6ac0b6a,12,43),(0x10ea05bcf00c278e0faf4,13,54),(0x281b20c679272bd27b3e,13,55),(0x1600ed441b0cea847324c,14,14),(0x2387bced61264787f7430,14,55),(0x6305bed56b3011f69ba0,17,17),(0x1052b88f302093180d74,17,18),(0x20a2d6e827c3e3888bedc,17,25),(0x16b3d8c12fe0df6176e98,17,55),(0x521c088898d6a78927c,18,24),(0x19552543b17657750d4,18,29),(0x1f871c91c166b8f912,18,43),(0xf4e108de20b40f44bd16,19,56),(0x61e0f58797637076acac,20,25),(0x877fcbd03f3cba06cc6c,20,29),(0x296cf750244069527406,20,45),(0xfd4f8c177b9d4e1e1c36,20,54),(0x28907eaff8eb41c70d7bc,21,50),(0xd2206afdc4a724918bec,21,57),(0x120dcdc655b802a31ed40,22,25),(0x1078e52d79b91ab7b10b2,23,58),(0x132a1e6641e9a45eff678,24,52),(0x15287721681834cdb2e,24,58),(0xdac49a120ff7fab3b6ec,25,25),(0x1059b7f7f6e3caff1f4dc,25,29),(0x490aeea409fc518e9088,25,43),(0x8b1d649f5361822d43d8,25,45),(0xd6cc6a569764bbaf2e74,25,50),(0x1ab89a4b458e6ea8343ca,25,57),(0x74f8b1f5b75b412ccf806,26,46),(0x20a52f34bcde759727f84,26,55),(0x41cd8ec9b40eb61253438,27,35),(0x118784cde414b0005210e,27,46),(0x1d65f7e03ea386ab59e88,28,46),(0x1c4735d14e8e3bd4a7f60,29,29),(0xaf6857f4c7517fb5846,29,43),(0x360095dd7526b9e549de2,29,44),(0x173f102e8665a29e958,29,46),(0x24eeff039dc0719d51350,29,58),(0x159bbd85bb5fae3302c24,30,50),(0x1bed34e9790718ad8ad50,31,55),(0x22890681e933e43de8b3a,32,52),(0x1c980e04eaafd31e7e95c,32,57),(0xb20e3113c3c4929965ae,33,52),(0x43b0bd2ac8ded143b21e,35,38),(0x111833fc36a7e0d2193f3a,35,56),(0x16af00b5ec6b081dc2792,38,46),(0xbd2fe9492e8556403b05,40,58),(0x88da5271724170ecb8fa,41,46),(0xa01f0cbec2140277b196,42,46),(0x1a64942a422437d25598,42,50),(0x19488b341cdc09a5dea8,43,44),(0xbfabd9dbcc0b2aa56734,43,46),(0x11441cf67f14cfb96f0b,43,48),(0x5311631bbc1fde5a9a72,43,52),(0x6c32f57cf9532f373cea,43,55),(0xfb30e68f7338a629c0df,44,44),(0x226a056ff857650e6a8a,45,58),(0x33c46b7221fb9f2536f85,47,53),(0x43aab8148c399eb43404d,47,56),(0x1c0a9e6be504c80f147d9,49,55),(0x26e438e855868a92f4ac2,50,54),(0x3a1ebf2e83aaa554b5e0,53,54)]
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
theorem conclusion : AffineWireTree.Solves t6164 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6164

namespace W113Vega13.C08.N6165
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6165
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6165.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x1cd16e01f7f68ddda250a,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12f020c04013102]⟩,⟨2,0x10a7b49c99e11e78b33f42,0x1211010000011,[.raw 2 0x1d77ff5 12 0x137012f012e060131020604]⟩,⟨2,0xd3d46de3713c4943fc52e,0x100100211100,[.raw 2 0x37dfd5f 40 0x1310203a9387d3701963302de30022b022802ac23462002a219018c1501be140a1203900c07b61b]⟩,⟨2,0x379a446f2e7ec071d954b8,0x200100111100,[.raw 2 0x3fdf55f 8 0x13102012f020c04]⟩,⟨2,0x1e010c93708d76baa7f06,0x211011000011,[.raw 2 0x3d75ff5 8 0x12f020131020c04]⟩,⟨2,0x281ded05b0c6e480e06a4,0x1000210101100,[.raw 2 0x1ff775f 23 0x12e0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x4ca33ea6ffb07f2b12964,0x1200100111100,[.raw 2 0x1fdf55f 8 0x131020c04012f02]⟩,⟨2,0x1ee12160db04211461a396,0x110101011002,[.raw 2 0x35ddd7f 21 0x1938012b0126190701370132022e012d022302010c]⟩,⟨2,0x1429b6f28141d7fa11bb2,0x111020000011,[.raw 2 0x357fff5 21 0x136020104052e0121012001190118010d0506050f]⟩,⟨2,0x55d7d2e38c1cf40e94b9e,0x111021000011,[.raw 2 0x357dff5 23 0x12f02322e012b02210a2002190c1802100a0d28013713]⟩,⟨2,0x28c0413ba0a521a566d06,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩,⟨2,0x29f748615d64aaa4b8b10,0x1000120101110,[.raw 2 0x1fdf757 13 0x12e020104192f012b01261907]⟩,⟨2,0x70603d4130124c4bbf62a,0x110101001112,[.raw 2 0x35ddf57 50 0x46381e3423320531232e012b1221021602130c110e0e32016e190a3719360a350f330a2e012b0a230a221019061806124117]⟩,⟨2,0x1fc3e4d17ada19c449436,0x1001010210011,[.raw 2 0x1f77df5 32 0x28372d362831232e022b101d121a4619021812140213141001b4190134020604]⟩,⟨2,0x1f81d3fdeebb2018441f6,0x1011011200011,[.raw 2 0x1d75ff5 40 0x3a9387d3701963302de30022b022802ac23462002a219018c1501be140a1203900c07b61b013102]⟩,⟨2,0x2113cc53d48f1edaf762c6,0x1001010210001,[.raw 2 0x1f77dfd 31 0xa3719360a350f330a2e012b0a230a22101906180612411701340206020106]⟩,⟨2,0x4324140392053d1ab32f0,0x110100201100,[.raw 2 0x35dff5f 23 0x1340201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x8eb153ac2488c52b8e3e,0x1001011210001,[.raw 2 0x1f75dfd 21 0x1930192e022b02261e190a150a12640f0134020104]⟩,⟨2,0x2bb7b53c6775cce057bde,0x1001210110100,[.raw 2 0x1f775df 17 0x5330531021d02190418020e0a0d013802]⟩,⟨2,0xf81391dcdeb20b7990278,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1370132012e06012c02]⟩,⟨2,0x5d6f1223478a8511a4c26,0x110121000011,[.raw 2 0x35ddff5 8 0x12f022404013502]⟩,⟨2,0xb4c40fa31b38b48369c50,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x21cc2150ae2525a0fd37e,0x111001210001,[.raw 2 0x357ddfd 34 0x193741360530012b5a232420101d0c1c12191215021306120a11018c1b012e020104]⟩,⟨2,0x1cb91930cbeff975245b22,0x111001210011,[.raw 2 0x357ddf5 31 0x4b374b2f0129039a233220141e5c1d141c281a0a191415141302e319012e02]⟩,⟨2,0x5b36eaab7da600d2c779e,0x100100111200,[.raw 2 0x37df57f 8 0x131020132020c04]⟩,⟨2,0x565ba0c30a5237f45e8a,0x111021000001,[.raw 2 0x357dffd 24 0x13002322e012b02210a2002190c1802100a0d0196013713]⟩,⟨2,0x53d04a0779983cd734134,0x1010210100110,[.raw 2 0x1df77d7 12 0x13302010401380135012d06]⟩,⟨2,0x13ba99f74b2757a7f99284,0x1000120111110,[.raw 2 0x1fdf557 24 0x322e012b02210a2002190c1802100a0d0196013713013002]⟩,⟨2,0x47aeec80963daf0bc2794,0x1001020111110,[.raw 2 0x1f7f557 10 0x1350201040130022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6165.length) := [(0x148c3d3da15046ad67b762,3,40),(0xe4b03406647816298e756,6,41),(0x2dffb97ac6547fb499ec0,13,14),(0x62a15d34813ce2ae647352,13,55),(0x34b2f5435f56de7cd0f7ce,13,56),(0x2a9c434ba6b26f17d9a834,14,14),(0x49184f6130cce177765f8,14,53),(0x18f3fedc3af3812c5acbd4,17,17),(0x12715f74bb06604a2acbdc,17,24),(0x16512309336d1237d994a0,17,25),(0x2076342ba8a22181a34740,17,55),(0x691db974025debba37576,18,43),(0x8481f2e7ec5210a94ea14,19,32),(0xb20c3ca1243dafe444b0,20,43),(0x5867db99f978b5239bb592,20,46),(0x48c03b5689f5801b1f2e34,21,50),(0x234b9ba0c68f0df8f6994,22,31),(0x5367e934e051ad39a48e,22,43),(0x1a40066bf8392bd3e4b7fc,22,46),(0xa69445c41aa1c611e6c2,22,50),(0x235cbe3d96fd1541717bd4,23,29),(0x75bf17b36d18eafefdb0,24,25),(0x63b4a5c3b73749fb94358,25,25),(0xbe31c16ffd31fd6bdce38,25,29),(0x556b17c77da884b6c622c,25,32),(0x3853301f8b07e1381c0c0,25,38),(0x4d84ae381db84e1fc9714,25,43),(0x127565dda5e0ff04394630,26,53),(0x29353c1d259e43bacd615c,27,56),(0xadb6a81f18c4b56eeb2a8,28,29),(0x44bb98559ca843a1daf6c,29,29),(0x1d1fbd9e34079b29a4bfb2,29,44),(0x1af378f0d7408810d5f99e,31,53),(0x1f16243361de9a4a1a591c,31,54),(0x35e5fe88f470792c8263d0,31,55),(0x28702f709780e18ffba25e,31,56),(0x1dca8f09d9e9f48ddff57c,32,32),(0xa964d16d1499edf48c68,32,41),(0x14e130be01a2791982436,32,42),(0x5378ef96159b57291512aa,32,49),(0x1189d6aef2a89d1773171e,32,51),(0xd74bff7fa1b04e2233fbc,33,54),(0x1ece4da379955da35c0574,33,55),(0x9a79240fca31463c12d9c6,33,56),(0xb6eb31cbe47d2345a446a,35,43),(0x530b36a92b94efc3efcc,38,45),(0x16b852e08f1b2a4b8815ae,38,46),(0x597e249086aac361f7e8a,38,54),(0x1e59a36ddba5662fec393f,38,56),(0x3c27029afe5137c996a9,40,43),(0x2b97f1516b08af4cd27ec,40,50),(0xae03fc71fcd48f6592d83,40,53),(0x3306d4ce70f65aabe006b,41,46),(0x218fb896e6c0b02fa9060,41,56),(0x1507754943495f4131e04,42,46),(0xec2d27e93e5229eb75f,42,50),(0x13b28d488f27f417f56f87,43,46),(0x2b5b2e8bc770ad0b19899,43,51),(0x268c369a932e838b6ddef,43,52),(0x594ed07ea178377e0a093,43,54),(0x649d8889be662b40194de,43,55),(0x5cf5f0cb9984011829653,43,56),(0x2c74ad856d5a273ed8c9ca,50,50)]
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
theorem conclusion : AffineWireTree.Solves t6165 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6165

namespace W113Vega13.C08.N6167
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6167
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6167.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x19b053faed67eac,0x100100111200,[.raw 2 0x37df57f 8 0x131020132020c04]⟩,⟨2,0xc419ba70d452110,0x200100111100,[.raw 2 0x3fdf55f 8 0x13102012f020c04]⟩,⟨2,0x2725b759d279176,0x1010210101100,[.raw 2 0x1df775f 10 0x12e020a04012d020104]⟩,⟨2,0x211f438d702f0d6,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x61ed2dfc779b564,0x110101021110,[.raw 2 0x35ddf57 25 0x1380219360a340533012b0a230a2210190a180212280c3715]⟩,⟨2,0x8c368ed6b386958,0x1000120101100,[.raw 2 0x1fdf75f 23 0x12e027d3501962f062b01263c1e3c1d0a1a3c0d02ac11]⟩,⟨2,0x2e6a8ee1f5c4d4a,0x1010210100100,[.raw 2 0x1df77df 10 0x13302012d0203020106]⟩,⟨2,0x89684daefda50b4,0x1001010120001,[.raw 2 0x1f777fd 25 0x19360a340533012b0a230a2210190a180212280c3715013802]⟩,⟨2,0x42302bd1c082e26,0x1011011000211,[.raw 2 0x1d75ff5 8 0x132020c04013102]⟩,⟨2,0x1db01235fd7e81e,0x111021010011,[.raw 2 0x357ddf5 23 0x7d3501962f062b01263c1e3c1d0a1a3c0d02ac11012e02]⟩,⟨2,0x1f8b11b320d27a2,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩,⟨2,0x2de0095f524a6,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12f020c04013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6167.length) := [(0x8eb589ad98c2a9fc,1,1),(0x1a6f445a9a0d9220,1,14),(0x18e191c131489abc,1,22),(0x209a34c9529da44e,1,50),(0x663437f71dd5fbba,1,52),(0x94ca53c7bee7b7c2,1,53),(0x138aedcee7b23a94,1,56),(0x21d9570df5d2960,3,13),(0x51372da132255f4c,3,14),(0x370507ccba7d13b8,3,20),(0x1ed988abeafd26ec,3,22),(0xd208c9fcf08128,3,23),(0x27bd26c416b200f8,3,33),(0x88f8875e2630722,3,38),(0x14a7e52bd97945e,3,40),(0xa2fea2644954280,3,43),(0x4b441ebb096fda3e,3,50),(0x38e84588608f1cf0,12,14),(0x149430e4d05369a,12,43),(0x42e8089bddcf7248,12,49),(0x3cb0fa61b2c0a930,12,53),(0xb4c592d6a152654,12,54),(0x7d2b8f96d0f8dfe6,12,56),(0x20cd65aa88dbfc,13,43),(0x1aa6ad13bb303c42,13,54),(0x2652392bf884c94,14,14),(0x1962f174feb37118,14,50),(0x657df0ea46fbb30,17,29),(0xf2754392cf38dde,17,45),(0x66d9a2c3be08786,17,46),(0x30d669457a5a296,17,52),(0x509c18ac61fb96a,20,45),(0x93e86347828e306,20,52),(0xd6a67f55bac222e,20,55),(0x194b990bb1c127fc,22,45),(0x17808a2ede10d3c4,22,46),(0x4b19fded0788ad4,25,32),(0x1e0ad4bb241f4bcc,25,35),(0x2f9c0066999b3e,25,43),(0x1b4b7092b06de394,25,53),(0xbbcf9db4f43c384,25,55),(0x88c965fd43d054,29,43),(0x1d7415372ac51a0e,29,50),(0xea29e7fdb9eb7ea,29,55),(0x9be05eaf9344de0,29,56),(0x17bf8770814f7e0,32,35),(0xab0d71eda3715dc,32,54),(0x860d40428f930c6,35,44),(0x3ebaaff45947620a,35,46),(0x426cfa3493be72d0,35,53),(0x446b97a60287e3c2,35,54),(0xae73f4be130b3fea,35,56),(0x302afb80beeb718,36,43),(0x1112d2a7e6718c32,36,53),(0x18354cd959097c12,36,56),(0x2025da245900808,38,46),(0xccad0ba96bf200,40,46),(0x23d6ac81a55f6f1,42,46),(0x26073491724a7d5,43,44),(0x2e06bb700ed2a97,43,46),(0x5f2d4acc55d35b,43,47),(0x6f23b089200775,43,48),(0x1a028f63148ad3b,43,54),(0x1e5316faa0a5393a,44,44),(0x59ac87d602d7a08,45,50),(0x15c387d090ccb13d,46,46),(0x2fc36023fc4a89a4,46,52),(0x3b212ecc003a188d,46,53),(0x41739b68ba6854b6,46,54),(0x154d9ae8943fbae5,46,55),(0x31d93064675cd85,48,54),(0x400ff72ea68992b3,49,52),(0xd3ac16bfad991a2,50,50),(0x461bcbedfc8642ba,50,52),(0x12d787cb8af7134b,51,55),(0xa8e908b8e2197d1,52,53),(0x53b3f15c8acb7066,52,56),(0x29849baeda0c1db3,53,54),(0xeeb33ed57ac32e0,54,54),(0x4310fd9bb3c396,55,55)]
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
theorem conclusion : AffineWireTree.Solves t6167 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6167

namespace W113Vega13.C08.N6168
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6168
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6168.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x727e56e1bdc2f1cc82,0x200100111100,[.raw 2 0x3fdf55f 8 0x13102012f020c04]⟩,⟨2,0x13ff36b0d7c65cf74,0x1011011200011,[.raw 2 0x1d75ff5 12 0x138020a0206020108013102]⟩,⟨2,0x10beaaf857a1ecbf1e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x131020c04012f02]⟩,⟨2,0x4e7280b7f45c99ebc,0x100101211110,[.raw 2 0x37ddd57 12 0x13102060201060138020a04]⟩,⟨2,0x6cffb4dd814da6f6c,0x110101011102,[.raw 2 0x35ddd5f 25 0x193419321930192e022b022628210a12320c64130138020104]⟩,⟨2,0x268b5c26425f2f2d6a,0x110101011112,[.raw 2 0x35ddd57 27 0x12a02290128022601a2210a1e1e1a0a140a120a0e02ca15013802]⟩,⟨2,0x1dd613e817d11cfe0,0x1001010200001,[.raw 2 0x1f77ffd 21 0x1380201210420011e011a01140113010d0a010a11]⟩,⟨2,0x2d656b2f2ec0bc3ef4,0x1001010200011,[.raw 2 0x1f77ff5 26 0x138020104012a022903261e2166200a1e141a0a160a12029813]⟩,⟨2,0x3d22780f7d1797ff64,0x1001010101002,[.raw 2 0x1f7777f 19 0x138020304053305310421021d0219020e0a0d]⟩,⟨2,0x38c8491c3e7c542a5e,0x1000210101100,[.raw 2 0x1ff775f 23 0x12e0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x4c9671aea85a2d2fd2,0x1000120101100,[.raw 2 0x1fdf75f 23 0x12e027d3501962f062b01263c1e3c1d0a1a3c0d02ac11]⟩,⟨2,0x96ee22f3575c0fa88,0x1001010100002,[.raw 2 0x1f777ff 27 0x13802012a02290128022601a2210a1e1e1a0a140a120a0e02ca15]⟩,⟨2,0x2e9baebe7101929d4,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x31995af5b201ecfdda,0x1001010201001,[.raw 2 0x1f77f7d 21 0x138020304053305310420021d0219020e14010a0f]⟩,⟨2,0x310d5f95cdfae512f6,0x111201010001,[.raw 2 0x357ddfd 25 0x193419321930192e022b0226281d0a12320c6413012e020104]⟩,⟨2,0xf2ac2aa416e6c919c,0x111001210011,[.raw 2 0x357ddf5 25 0x322f012902842328203e1d141a141614130a0d01cd13012e02]⟩,⟨2,0x97d50a041f50f6f6e,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩,⟨2,0xb17246310b51a1b62,0x1011011000211,[.raw 2 0x1d75ff5 8 0x132020c04013102]⟩,⟨2,0x1308b22ac84c98f182,0x1001010210001,[.raw 2 0x1f77dfd 17 0x19381935012b0129320901340206020106]⟩,⟨2,0x59a47a04d6a7dc944,0x211010000011,[.raw 2 0x3d77ff5 12 0x1360201040131020c020606]⟩,⟨2,0x1dda19ae63fa587424,0x211011000011,[.raw 2 0x3d75ff5 8 0x12f020131020c04]⟩,⟨2,0x189a3c9af70eae3bd4,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12f020c04013102]⟩,⟨2,0x9f5e982cf3dc1b832,0x1010210100100,[.raw 2 0x1df77df 10 0x13302012d0203020106]⟩,⟨2,0xbfb5fd14d46c1e78,0x110101201110,[.raw 2 0x35ddf57 17 0x134020602010619381935012b01293209]⟩,⟨2,0x15e0578b716535e80,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013402]⟩,⟨2,0x492942ded642259f4,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13502012f022404]⟩,⟨2,0x67423ad1743a9bcc4,0x110121000011,[.raw 2 0x35ddff5 8 0x12f022404013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6168.length) := [(0x3f4f5bd60164de6e3c,1,20),(0x10c19d0f961d14a4f4c,1,24),(0x75c76a87409aed3870,1,26),(0x113d7bee6efd8054998,3,13),(0x1e13573c0d4871a85d0,3,14),(0xdabf1080df6ff7f2cc,3,22),(0xd50664990da9288274,3,26),(0xcc43df4da05d055164,3,31),(0x39bb067c9273bfdece,3,38),(0x1bacbce05170f447ee,3,40),(0xd4132c5f7f770b110,3,41),(0x46276ca80b6d39b98a,3,43),(0x653252a1f8895cedc,12,14),(0x4d9447e222eccc42aa,12,43),(0x382099cdab45d87760,13,13),(0x1dba974bb576022934,13,54),(0x85ef8283ac39d79d0c,14,14),(0x381748829df54a3a60,14,20),(0x1697beca7f2a31d138,14,33),(0xa23b5d8588270d5f50,14,46),(0x1a122a2bf2080e6b64,14,50),(0x31473acbfc1bb027aa,15,46),(0x31012a10df5b32306c,17,17),(0x7e302c2cbfe7901970,17,29),(0xc2be8afc288521604,17,45),(0x26d0e63ebcff79a7e2,17,46),(0x3cf45ad3ed576a406,17,56),(0x13cf3b7a987d89f594,20,33),(0xe215deee5ea35b5a46,20,55),(0xee172e679737a5c174,21,56),(0x38b2efc57a656649c,22,46),(0xc6a845f644ca44d832,24,52),(0xd7cd99c4ab676f92,24,55),(0x168c770eb4b6b3d0e2a,24,56),(0x86d2977893cda8d778,25,44),(0x1027582efc83ad08bce,25,53),(0x2a200b943a5614832,25,54),(0xba4ff07ebcc2f62b8,29,29),(0x9f37d06bf9927570ac,29,45),(0x19d0d438a4235e24384,29,50),(0x3a6b3d1d257af62ddc,29,52),(0x7f4ce11bf39a86c02,29,55),(0x39c42f68486598ac68,30,54),(0x48fcd477b12a24931c,31,53),(0x39c2f6c7987e3d347c,32,32),(0x231737dc00ecc11994,32,44),(0x40d9f6602a72ccdd6,32,52),(0x11df6a7a4df6dd9f6d0,33,46),(0x498d4156f69326dec,35,38),(0x22b9a4abf3aa862e8e,38,46),(0x64a7a5c9f904be3e6,38,55),(0x179f44308fe24905e,40,54),(0x1b1a8765d23f18ff72,43,45),(0x88bedb6a37509c353,43,46),(0x128773f48f08180b7a,43,47),(0x2d20f97d032911377,43,48),(0x2d57ee8963a3d3f8c,43,52),(0xb7e2ec4b844e89f12,43,54),(0x13e3c12f0c06670260,43,56),(0x1794850b0d4a1adfed7,45,50),(0x6122c1fe27bbe57a7d,48,54),(0x5407f3a147ecb75b6d,49,52),(0x757c1b59d9ce37fa82,50,50),(0x30f6aa62b5046cb658,50,56),(0x17971f368e9bab0cbf,54,55)]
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
theorem conclusion : AffineWireTree.Solves t6168 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6168

namespace W113Vega13.C08.N6169
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6169
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6169.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xa021af51f66b31b37bc0,0x200100111100,[.raw 2 0x3fdf55f 8 0x13102012f020c04]⟩,⟨2,0x25fd0bebc82fbe7bec30,0x211011000011,[.raw 2 0x3d75ff5 8 0x12f020131020c04]⟩,⟨2,0x1b177087b78832d6a140,0x100100211100,[.raw 2 0x37dfd5f 19 0x131020535053002200419021602140a0c0a0f]⟩,⟨2,0x308530eefdd252bd539c,0x1001210101110,[.raw 2 0x1f77757 15 0x12e02090201061935012b01261907]⟩,⟨2,0xe7b48c901fa31332160,0x111021000011,[.raw 2 0x357dff5 23 0x12f02322e012b02210a2002190c1802100a0d28013713]⟩,⟨2,0x508d20a1947921054d70,0x110201010001,[.raw 2 0x35fddfd 15 0x1935012b01261907012e0209020106]⟩,⟨2,0x2295bdbea47576519dd8,0x110201010011,[.raw 2 0x35fddf5 27 0x1935012b322402210a200c1d021902100a0d28015015012e020904]⟩,⟨2,0x6baeaccae883de669b8,0x1011011200011,[.raw 2 0x1d75ff5 19 0x535053002200419021602140a0c0a0f013102]⟩,⟨2,0x2afcea7d084c07055b14,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12f020c04013102]⟩,⟨2,0xb26ae37a6a7ce380278,0x111021010001,[.raw 2 0x357ddfd 13 0x192f012b01261907012e020104]⟩,⟨2,0x2488587c81f41ea98830,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,0x9fc030ad048c3c69450,0x1000120111100,[.raw 2 0x1fdf55f 23 0x322e012b02210a2002190c1802100a0d28013713012f02]⟩,⟨2,0x1f7d0bb4e10ef51975e8,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x24d690c183c3b3b9ac60,0x110101001012,[.raw 2 0x35ddf77 23 0x1350203040d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,0x909f17c4f64863d4f04,0x111021000001,[.raw 2 0x357dffd 24 0x13002322e012b02210a2002190c1802100a0d0196013713]⟩,⟨2,0x372b89c9a56fdce0ce8,0x1010210100100,[.raw 2 0x1df77df 10 0x13302012d0203020106]⟩,⟨2,0x11ab6211c9b1526596ec,0x110100201100,[.raw 2 0x35dff5f 26 0x13402012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x97350ef4109a984a200,0x110100201110,[.raw 2 0x35dff57 21 0x1340201041930192e022b02261e190a150a12640f]⟩,⟨2,0x2c878d11d07009b3bec8,0x1000120111110,[.raw 2 0x1fdf557 24 0x322e012b02210a2002190c1802100a0d0196013713013002]⟩,⟨2,0x1d06ceeac34dc3b15c90,0x1001010110102,[.raw 2 0x1f775df 23 0xd2b072a012602ac230a1a78183c0e02c50f0135020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6169.length) := [(0x2db3c2e5662fee1fffb18,3,13),(0x1d01d29302e90e344e0b8,3,14),(0x6431cafbdfebba982028,3,26),(0xfb2b17d45cf4dff9cb0,3,27),(0x1a9704037d45df5752938,3,33),(0x402956635dcb1ec2dffc,3,38),(0x41187443917ab94b1744,3,40),(0xcc3f6692e343c91108,3,41),(0xe037f2d72a06c748a2f8,12,16),(0x1796ee9703b7d6c83eb0,13,13),(0xeb913f3721b3e368946,13,43),(0x785c24aae2fd4ac6b0a0,14,14),(0x8da180ac83fb2004c954,14,46),(0x34e31867705a55ca8da4,14,53),(0x6026eebf1dee8fde8458,15,46),(0x3d93213617094b6b3ef4,16,49),(0x2cc8c7bed1fde99a94f0,17,17),(0xc16b87c5cb29d476388,17,18),(0x531a415b64858b10980,17,21),(0x6dacf84f772ecc0f4630,17,25),(0x2f4b3a4d6e7644cc3cd0,17,32),(0x1765bf2efa284352cfa8,17,33),(0x401514b416d6b6d36528,18,32),(0x56e38ec9108422a2118,18,33),(0xc8319799b8ed339bd52,18,43),(0x561661b8a12abefa58a0,20,25),(0x4359376c6ee26be01698,20,44),(0x107174c551df5a8654038,20,46),(0x1d5fc56d28a3ae0fcb14,20,48),(0x58dfa41af49e72f01354,21,50),(0x7702e0b2e01a76c1c57c,21,53),(0x1a1165fb650bcbb1dbe0,22,32),(0x29f0aefb74be97b5e8e0,22,33),(0x10cfa7f31ee8d0d91bb84,22,46),(0x1861d306d225fff45038,23,29),(0xc10b6c06cbe1d1048a8,23,35),(0x4af5852aaeef56b6bd38,24,25),(0x61284c28de8f537bea70,24,44),(0xb7cbc1d6b58f03fb40,25,25),(0x41a4c5b24b00a9b2e78,25,29),(0xade65f54545f6a132a98,25,32),(0x597bb1f13a6f6b5d25e,25,43),(0x86144f5bc3f9c238285c,25,50),(0xa71278636d1fd48a3e18,26,35),(0xa4682efdb18797c5ba84,28,50),(0x6af51164545b93e356e8,29,44),(0xc0dcf4e8bbee2de6e94,29,45),(0x7d958bea2e7a6ffce58,29,48),(0x720896861bb8dd495a68,31,52),(0xee4d8872794cb30b76a,32,43),(0x23b9bae9d37a00d9a268,32,45),(0x144927e967254a63b01a0,32,46),(0x28fb950e638cf47b6dbdc,32,52),(0x1e19bac1e433d1850230,33,35),(0x6ca3a54d21e68056fe10,33,52),(0x19c9f2914159596360dec,33,53),(0x1ad7547a73ce4d1b7fb0,35,38),(0x1ac5123fbcfc234d4ba4,35,42),(0x51af3ae78a3e65683106,35,43),(0x31ba110172d76094fa54,38,46),(0x9a27d10c0b8f05d20a2,38,48),(0x12ee93d3cc504ff70e2,38,52),(0x2d9b3047cf437829db7a,38,53),(0x7174c822df5dc7d2f9,40,43),(0xed70ed7d26fcc8f673,43,43),(0x27490e38cb4cc53842a,43,44),(0x406af98cf37c31232175,43,46),(0x6a69cf7c83704a4642f,43,48),(0x88b8633931f1e09cfd1,43,49),(0x2ba487d33ead7e2d47d7,43,53),(0x496f6d90e59933277bb2,48,50),(0x2df6c6007cec4ee13bb8,50,50)]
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
theorem conclusion : AffineWireTree.Solves t6169 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6169

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve6169 : AffineWireTree.Solves t6169 goal := N6169.conclusion
theorem solve6168 : AffineWireTree.Solves t6168 goal := N6168.conclusion
theorem solve6167 : AffineWireTree.Solves t6167 goal := N6167.conclusion
theorem solve6166 : AffineWireTree.Solves t6166 goal := AffineWireTree.combine t6166 l6166 goal solve6167 solve6168
theorem solve6165 : AffineWireTree.Solves t6165 goal := N6165.conclusion
theorem solve6164 : AffineWireTree.Solves t6164 goal := N6164.conclusion
theorem solve6163 : AffineWireTree.Solves t6163 goal := N6163.conclusion
theorem solve6162 : AffineWireTree.Solves t6162 goal := N6162.conclusion
theorem solve6161 : AffineWireTree.Solves t6161 goal := N6161.conclusion
theorem solve6160 : AffineWireTree.Solves t6160 goal := AffineWireTree.combine t6160 l6160 goal solve6161 solve6162
theorem solve6159 : AffineWireTree.Solves t6159 goal := N6159.conclusion
theorem solve6158 : AffineWireTree.Solves t6158 goal := AffineWireTree.combine t6158 l6158 goal solve6159 solve6160
theorem solve6157 : AffineWireTree.Solves t6157 goal := AffineWireTree.combine t6157 l6157 goal solve6158 solve6163
theorem solve6156 : AffineWireTree.Solves t6156 goal := AffineWireTree.combine t6156 l6156 goal solve6157 solve6164
theorem solve6155 : AffineWireTree.Solves t6155 goal := N6155.conclusion
theorem solve6154 : AffineWireTree.Solves t6154 goal := AffineWireTree.combine t6154 l6154 goal solve6155 solve6156
theorem solve6153 : AffineWireTree.Solves t6153 goal := AffineWireTree.combine t6153 l6153 goal solve6154 solve6165
theorem solve6152 : AffineWireTree.Solves t6152 goal := AffineWireTree.combine t6152 l6152 goal solve6153 solve6166
theorem solve6151 : AffineWireTree.Solves t6151 goal := N6151.conclusion
theorem solve6150 : AffineWireTree.Solves t6150 goal := N6150.conclusion
theorem solve6149 : AffineWireTree.Solves t6149 goal := N6149.conclusion
theorem solve6148 : AffineWireTree.Solves t6148 goal := AffineWireTree.combine t6148 l6148 goal solve6149 solve6150
theorem solve6147 : AffineWireTree.Solves t6147 goal := N6147.conclusion
theorem solve6146 : AffineWireTree.Solves t6146 goal := N6146.conclusion
theorem solve6145 : AffineWireTree.Solves t6145 goal := N6145.conclusion
theorem solve6144 : AffineWireTree.Solves t6144 goal := AffineWireTree.combine t6144 l6144 goal solve6145 solve6146
theorem solve6143 : AffineWireTree.Solves t6143 goal := AffineWireTree.combine t6143 l6143 goal solve6144 solve6147
theorem solve6142 : AffineWireTree.Solves t6142 goal := AffineWireTree.combine t6142 l6142 goal solve6143 solve6148
theorem solve6141 : AffineWireTree.Solves t6141 goal := AffineWireTree.combine t6141 l6141 goal solve6142 solve6151
theorem solve6140 : AffineWireTree.Solves t6140 goal := AffineWireTree.combine t6140 l6140 goal solve6141 solve6152
theorem solve6139 : AffineWireTree.Solves t6139 goal := AffineWireTree.combine t6139 l6139 goal solve6140 solve6169
theorem solve6138 : AffineWireTree.Solves t6138 goal := N6138.conclusion
theorem solve6137 : AffineWireTree.Solves t6137 goal := N6137.conclusion
theorem solve6136 : AffineWireTree.Solves t6136 goal := N6136.conclusion
theorem solve6135 : AffineWireTree.Solves t6135 goal := AffineWireTree.combine t6135 l6135 goal solve6136 solve6137
theorem solve6134 : AffineWireTree.Solves t6134 goal := N6134.conclusion
theorem solve6133 : AffineWireTree.Solves t6133 goal := AffineWireTree.combine t6133 l6133 goal solve6134 solve6135
theorem solve6132 : AffineWireTree.Solves t6132 goal := AffineWireTree.combine t6132 l6132 goal solve6133 solve6138
theorem solve6131 : AffineWireTree.Solves t6131 goal := N6131.conclusion
theorem solve6130 : AffineWireTree.Solves t6130 goal := N6130.conclusion
theorem solve6129 : AffineWireTree.Solves t6129 goal := AffineWireTree.combine t6129 l6129 goal solve6130 solve6131
theorem solve6128 : AffineWireTree.Solves t6128 goal := AffineWireTree.combine t6128 l6128 goal solve6129 solve6132
theorem solve6127 : AffineWireTree.Solves t6127 goal := AffineWireTree.combine t6127 l6127 goal solve6128 solve6139
theorem solve6126 : AffineWireTree.Solves t6126 goal := N6126.conclusion
theorem solve6125 : AffineWireTree.Solves t6125 goal := AffineWireTree.combine t6125 l6125 goal solve6126 solve6127
theorem solve6124 : AffineWireTree.Solves t6124 goal := N6124.conclusion
theorem solve6123 : AffineWireTree.Solves t6123 goal := N6123.conclusion
theorem solve6122 : AffineWireTree.Solves t6122 goal := N6122.conclusion
theorem solve6121 : AffineWireTree.Solves t6121 goal := N6121.conclusion
theorem solve6120 : AffineWireTree.Solves t6120 goal := AffineWireTree.combine t6120 l6120 goal solve6121 solve6122
theorem solve6119 : AffineWireTree.Solves t6119 goal := AffineWireTree.combine t6119 l6119 goal solve6120 solve6123
theorem solve6118 : AffineWireTree.Solves t6118 goal := AffineWireTree.combine t6118 l6118 goal solve6119 solve6124
theorem solve6117 : AffineWireTree.Solves t6117 goal := AffineWireTree.combine t6117 l6117 goal solve6118 solve6125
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1.H3 := by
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
    have v5776 : Valid t5776 x := by
      refine push_valid 38 t3354 ⟨negLinear l3354, true⟩ x v3354 ?_
      change 0 < evalLinear (negLinear l3354) x
      rw [evalLinear_neg, e3354]
      exact neg_pos.mpr (hneg 3667 (by decide))
    have e5776 : evalLinear l5776 x = signedMass w 4412 := eval_mask w 4412 l5776 (by decide +kernel)
    have v5954 : Valid t5954 x := by
      refine push_valid 38 t5776 ⟨negLinear l5776, true⟩ x v5776 ?_
      change 0 < evalLinear (negLinear l5776) x
      rw [evalLinear_neg, e5776]
      exact neg_pos.mpr (hneg 4412 (by decide))
    have e5954 : evalLinear l5954 x = signedMass w 4414 := eval_mask w 4414 l5954 (by decide +kernel)
    have v6116 : Valid t6116 x := by
      refine push_valid 38 t5954 ⟨negLinear l5954, true⟩ x v5954 ?_
      change 0 < evalLinear (negLinear l5954) x
      rw [evalLinear_neg, e5954]
      exact neg_pos.mpr (hneg 4414 (by decide))
    have e6116 : evalLinear l6116 x = signedMass w 2364 := eval_mask w 2364 l6116 (by decide +kernel)
    have v6117 : Valid t6117 x := by
      refine push_valid 38 t6116 ⟨l6116, false⟩ x v6116 ?_
      change 0 ≤ evalLinear l6116 x
      rw [e6116]
      exact hpos 2364 (by decide)
    exact solve6117 x (fun j => hw.nonneg _) (weights_mass w hw) v6117
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1.H3 := W113Vega13.PhysicalCase.solution
