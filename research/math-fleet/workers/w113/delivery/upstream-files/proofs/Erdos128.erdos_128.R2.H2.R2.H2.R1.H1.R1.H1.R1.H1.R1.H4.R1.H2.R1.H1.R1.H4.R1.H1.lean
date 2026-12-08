import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
def t3090 := AffineClosure.positive t3089 l3089
def l3090 : Linear 13 := ![1,-1,1,1,1,-1,-1,-1,1,-1,1,1,-1]
def t3091 := AffineClosure.positive t3090 l3090
def l3091 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t3941 := AffineClosure.negative t3091 l3091
def l3941 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t4187 := AffineClosure.negative t3941 l3941
def l4187 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t4188 := AffineClosure.positive t4187 l4187
def l4188 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t4189 := AffineClosure.positive t4188 l4188
def l4189 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t4190 := AffineClosure.positive t4189 l4189
def l4190 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t4191 := AffineClosure.positive t4190 l4190
def l4191 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,-1]
def t4192 := AffineClosure.positive t4191 l4191
def l4192 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,1]
def t4193 := AffineClosure.positive t4192 l4192
def t4194 := AffineClosure.negative t4192 l4192
def t4195 := AffineClosure.negative t4191 l4191
def t4196 := AffineClosure.negative t4190 l4190
def l4196 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t4197 := AffineClosure.positive t4196 l4196
def l4197 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t4198 := AffineClosure.positive t4197 l4197
def t4199 := AffineClosure.negative t4197 l4197
def t4200 := AffineClosure.negative t4196 l4196
def t4201 := AffineClosure.negative t4189 l4189
def l4201 : Linear 13 := ![-1,1,1,1,1,-1,1,-1,1,-1,1,-1,-1]
def t4202 := AffineClosure.positive t4201 l4201
def l4202 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t4203 := AffineClosure.positive t4202 l4202
def l4203 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t4204 := AffineClosure.positive t4203 l4203
def l4204 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t4205 := AffineClosure.positive t4204 l4204
def l4205 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4206 := AffineClosure.positive t4205 l4205
def t4207 := AffineClosure.negative t4205 l4205
def l4207 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t4208 := AffineClosure.positive t4207 l4207
def t4209 := AffineClosure.negative t4207 l4207
def t4210 := AffineClosure.negative t4204 l4204
def l4210 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t4211 := AffineClosure.positive t4210 l4210
def l4211 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4212 := AffineClosure.positive t4211 l4211
def l4212 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t4213 := AffineClosure.positive t4212 l4212
def t4214 := AffineClosure.negative t4212 l4212
def l4214 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,1]
def t4215 := AffineClosure.positive t4214 l4214
def l4215 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t4216 := AffineClosure.positive t4215 l4215
def t4217 := AffineClosure.negative t4215 l4215
def t4218 := AffineClosure.negative t4214 l4214
def l4218 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t4219 := AffineClosure.positive t4218 l4218
def t4220 := AffineClosure.negative t4218 l4218
def t4221 := AffineClosure.negative t4211 l4211
def l4221 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t4222 := AffineClosure.positive t4221 l4221
def t4223 := AffineClosure.negative t4221 l4221
def l4223 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,1,1]
def t4224 := AffineClosure.positive t4223 l4223
def l4224 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t4225 := AffineClosure.positive t4224 l4224
def l4225 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t4226 := AffineClosure.positive t4225 l4225
def t4227 := AffineClosure.negative t4225 l4225
def t4228 := AffineClosure.negative t4224 l4224
def t4229 := AffineClosure.negative t4223 l4223
def t4230 := AffineClosure.negative t4210 l4210
def t4231 := AffineClosure.negative t4203 l4203
def l4231 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t4232 := AffineClosure.positive t4231 l4231
def t4233 := AffineClosure.negative t4231 l4231
def l4233 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4234 := AffineClosure.positive t4233 l4233
def l4234 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,1]
def t4235 := AffineClosure.positive t4234 l4234
def l4235 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,1]
def t4236 := AffineClosure.positive t4235 l4235
def t4237 := AffineClosure.negative t4235 l4235
def t4238 := AffineClosure.negative t4234 l4234
def t4239 := AffineClosure.negative t4233 l4233
def t4240 := AffineClosure.negative t4202 l4202
def l4240 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,1]
def t4241 := AffineClosure.positive t4240 l4240
def l4241 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t4242 := AffineClosure.positive t4241 l4241
def l4242 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t4243 := AffineClosure.positive t4242 l4242
def l4243 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t4244 := AffineClosure.positive t4243 l4243
def l4244 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t4245 := AffineClosure.positive t4244 l4244
def t4246 := AffineClosure.negative t4244 l4244
def t4247 := AffineClosure.negative t4243 l4243
def l4247 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t4248 := AffineClosure.positive t4247 l4247
def t4249 := AffineClosure.negative t4247 l4247
def t4250 := AffineClosure.negative t4242 l4242
def t4251 := AffineClosure.negative t4241 l4241
def t4252 := AffineClosure.negative t4240 l4240
def t4253 := AffineClosure.negative t4201 l4201
def l4253 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t4254 := AffineClosure.positive t4253 l4253
def l4254 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t4255 := AffineClosure.positive t4254 l4254
def l4255 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4256 := AffineClosure.positive t4255 l4255
def l4256 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,1,-1,-1,1]
def t4257 := AffineClosure.positive t4256 l4256
def t4258 := AffineClosure.negative t4256 l4256
def t4259 := AffineClosure.negative t4255 l4255
def t4260 := AffineClosure.negative t4254 l4254
def l4260 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t4261 := AffineClosure.positive t4260 l4260
def l4261 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4262 := AffineClosure.positive t4261 l4261
def t4263 := AffineClosure.negative t4261 l4261
def t4264 := AffineClosure.negative t4260 l4260
def t4265 := AffineClosure.negative t4253 l4253
def l4265 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t4266 := AffineClosure.positive t4265 l4265
def l4266 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,1]
def t4267 := AffineClosure.positive t4266 l4266
def t4268 := AffineClosure.negative t4266 l4266
def t4269 := AffineClosure.negative t4265 l4265
def t4270 := AffineClosure.negative t4188 l4188
def l4270 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t4271 := AffineClosure.positive t4270 l4270
def l4271 : Linear 13 := ![-1,-1,-1,1,-1,1,-1,1,1,1,-1,-1,1]
def t4272 := AffineClosure.positive t4271 l4271
def l4272 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4273 := AffineClosure.positive t4272 l4272
def t4274 := AffineClosure.negative t4272 l4272
def t4275 := AffineClosure.negative t4271 l4271
def l4275 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t4276 := AffineClosure.positive t4275 l4275
def l4276 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,-1,1,-1]
def t4277 := AffineClosure.positive t4276 l4276
def t4278 := AffineClosure.negative t4276 l4276
def t4279 := AffineClosure.negative t4275 l4275
def t4280 := AffineClosure.negative t4270 l4270
def l4280 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4281 := AffineClosure.positive t4280 l4280
def t4282 := AffineClosure.negative t4280 l4280
end W113Vega13.C00

namespace W113Vega13.C00.N4193
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4193
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4193.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x6662923888a8e,0x110101020001,[.raw 2 0x35ddffd 23 0x12f02053505340532052d0a23021d021a021904180a13]⟩,⟨2,0x2a95ebe393e56,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13202013502]⟩,⟨2,0x22522ec55d616,0x200101111000,[.raw 2 0x3fdd57f 10 0x1350201340209020006]⟩,⟨2,0x28cce8d42cd14,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x19f31d451810e,0x100101211000,[.raw 2 0x37ddd7f 19 0x1350205340a22021d0218021604150a000f0f]⟩,⟨2,0x2abf2e8094db6,0x10120101100,[.raw 2 0x3ddf75f 25 0x130020a360a33052c052b021d061904180213040e020d1415]⟩,⟨2,0x2cae7094184d6,0x1001010121110,[.raw 2 0x1f77757 23 0x53505340532052d0a23021d021a021904180a13012f02]⟩,⟨2,0x2b65db6115c20,0x110020001110,[.raw 2 0x35fff57 25 0x1330201e12f0b2a022902261421141a5a195a186e1703f413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4193.length) := [(0x291f7fc73567c4,0,12),(0x52d9c5d00fee6c,0,35),(0x12658b72570e52,0,52),(0x721211a480144,2,20),(0xb45b9320026ca,2,53),(0x7421c10332c94,3,27),(0x9b29c8db8be48,9,51),(0x7aa54bfcabece,10,48),(0x41675563ffff8,13,54),(0x3c617ae53dd44,14,25),(0x319f380899a,14,51),(0xbb9ebccfa6b8,17,25),(0xcf6f7053ca014,17,51),(0x6dcf2890a4146,17,54),(0x90a50c0f3f06,18,51),(0x4cccf185c1044,19,24),(0x884fd1db6ed2c,20,43),(0x2399de01bc538,21,25),(0x4f10e34568f3c,22,24),(0x430891f5cad82,22,47),(0x58e425b519164,24,24),(0x903d18605f730,24,25),(0x238dfc74ff074,24,27),(0x3ff959a024a44,24,31),(0x738fecb91880,24,39),(0x84e73dfdb236,24,42),(0x8dc06b7cb63e2,24,43),(0x11a6bac4a368f8,24,45),(0x68b731b49e5b0,24,51),(0x181edfc832404,25,25),(0x58ab15f7d7490,25,26),(0x1ca5b7b910db4,25,27),(0x35c25f2fe7780,25,30),(0xdf43596ca26,25,39),(0x54d22f0d024,25,42),(0xaab520a198b4e,25,43),(0xf2ff1637624cc,25,45),(0xa2a93856553e0,25,52),(0x25e8c0ef1d83a,26,43),(0x3bffa6f1e0d20,26,52),(0x89ab663d06a44,26,54),(0x332e289322264,27,29),(0xe38adc890ccf4,27,35),(0x1dea2d7e9f7d2,27,50),(0x7cffc1bc4ffa6,27,51),(0x1840ac335de5c,28,54),(0x16d069edb3374,29,29),(0x84e9e1fc5350,29,31),(0x2b44ca1628924,29,44),(0x1e0e6cafe9190,29,47),(0x2d6699c00f102,29,48),(0xfe346798185a,29,50),(0x16fc3647d1f34,30,45),(0x639f110d2625c,31,35),(0x7a965c501c9e,32,45),(0x82fe49aef3506,32,48),(0x1089e81b60c9b0,32,54),(0x60df2371ba340,33,45),(0x12e088905f9d6,35,42),(0x3ddc3a6577e480,35,43),(0xd40aff0dab8d8,35,54),(0x24718e4d4d06e0,36,50),(0x532b9fd583f1,38,54),(0x180b0e0484262,39,47),(0x32372ccc2be73,42,45),(0xf8a2d09160b0,42,50),(0x6fd0d4b05ff8,42,52),(0xa795d100b35dd,43,43),(0x1652e3bfc8b06b,43,45),(0x17df81dd179467,43,52),(0x117f580f882f5,43,53),(0x8cf07055b75f0,44,51),(0xaab2303642333,45,45),(0x1fb75e26c79a24,45,52),(0x3a49651b3264b,46,54),(0x1541f5846ee337,47,47),(0xd7f2a28168297,47,48),(0x6b4a8c49a948a,47,53),(0xbc860a1193d01,48,48),(0xa2008465bbb61,48,53),(0x1ebad7bc5d3e8d,49,50),(0x75b340603e115,50,50),(0x1c51483a923188,51,51),(0x13e5e86c0c558c,51,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 75
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4193 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4193

namespace W113Vega13.C00.N4194
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4194
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4194.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x195ed0c3e4b4,0x120101011001,[.raw 2 0x37ddd7d 12 0x1350132012f060136020c04]⟩,⟨2,0xd46188ae59c,0x110101020001,[.raw 2 0x35ddffd 23 0x12f02053505340532052d0a23021d021a021904180a13]⟩,⟨2,0x52a15bd57b8,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13202013502]⟩,⟨2,0xbab423a8b8c,0x100101211001,[.raw 2 0x37ddd7d 10 0x1350200040136020c04]⟩,⟨2,0x8822616423c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xaae870323d8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x3e5362de330,0x1021010101110,[.raw 2 0x1f77757 12 0x13601350132020c08012f02]⟩,⟨2,0xc4476c1aed4,0x1001010121110,[.raw 2 0x1f77757 23 0x53505340532052d0a23021d021a021904180a13012f02]⟩,⟨2,0x1014a4e0a01c,0x1210010000111,[.raw 2 0x1df7fd5 10 0x1340200040135020904]⟩,⟨2,0x28056eb1748,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x18c7cf611000,0x110020001110,[.raw 2 0x35fff57 25 0x1330201e12f0b2a022902261421141a5a195a186e1703f413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4194.length) := [(0xe0c1cbc20560,0,32),(0xaccdb325fafc,0,52),(0x12b7aceafd0dc,3,47),(0xdcaf4c04608,14,25),(0x6892ada5cf0,14,50),(0x27de6a113a08,14,52),(0x2707759eff0,16,24),(0x1ab29ac4f88,17,18),(0xa2da6998698,17,36),(0x24fa4787993c,17,43),(0x21a9e3c194dc,17,53),(0x1ac714b06260,18,26),(0x21cde3ea423c,18,46),(0x1c7cf34d6110,18,50),(0x2545876bc870,18,51),(0x16df7556dff4,18,52),(0x1d00d4516b9c,18,54),(0x8e382bced08,19,24),(0x4f6da331920,19,25),(0x497f911350,19,29),(0xaa5f831f8,19,45),(0x1fb359801b80,20,24),(0x15ef645c43a8,23,24),(0x6f0658c8ade8,23,47),(0x42ae1723b6,23,50),(0x208f6e7b2f70,24,25),(0x953029b43f8,24,26),(0xcf9d4fb67a0,24,31),(0x37c85d77c448,24,36),(0xbda55699d0,24,39),(0x6d701ef3a36c,24,45),(0x1dbb422fc45a,24,50),(0x40d405ae256c,24,51),(0xd5d1edbdb8,25,25),(0x26e31c009f70,25,26),(0x1d89eb9559d8,25,27),(0xa4443328bf8,25,31),(0x88d22ab82308,25,36),(0x4cc668ae48,25,42),(0x2f6a904a2944,25,45),(0x17e0d18f3ee0,25,50),(0x7358102958,26,26),(0xda45c35a21a,26,50),(0x44d6f11fee6c,26,52),(0x785bda3e970,27,29),(0x18d3b18349a4,27,45),(0x2dd27e4e24,27,51),(0x149242832838,29,29),(0x59617cdcdd8,29,31),(0xe432252709c,29,45),(0x39f7db8bc088,29,51),(0x441cac313cd0,31,35),(0x4e1a5e2be960,31,50),(0xc9b2cd9b0b0,31,51),(0x1f54b415efb4,31,52),(0x5e1d23cba310,32,36),(0x58d1be32a44,32,45),(0x15b261714bec,32,53),(0x1db0d71b4ab8,33,36),(0x718b3c13ec8,33,45),(0xfc303c18ba0,33,47),(0x32f10005e140,33,53),(0x146164d2903ec,36,52),(0x25624a00820,38,45),(0x20cd12cab66,39,43),(0x10e939d060a,39,45),(0x1d7d5b396e2,41,45),(0x971453d100e,42,45),(0x376c4ecec8d,42,50),(0x1336328b4f4,42,54),(0x1c1c8a78f8da,43,50),(0x923d5e5d614,43,51),(0x4299ebc1dece,45,45),(0x971f8a3b94b2,45,52),(0x4dd2516db07,46,50),(0xa52635e681d2,46,51),(0x2528760719d0,47,47),(0x82ab88b5e490,48,54),(0x3db7be79ee7a,50,52),(0x823f34630e5c,51,51),(0x26ac687d5132,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 69
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4194 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4194

namespace W113Vega13.C00.N4195
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4195
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4195.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x208c3,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13502012b020604]⟩,⟨2,0x6570a,0x110101021001,[.raw 2 0x35ddf7d 23 0x12f02030405350534052d052b0a23021d041904180a11]⟩,⟨2,11597,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1d134,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,78057,0x1001010121110,[.raw 2 0x1f77757 21 0x534052d0a23021d021a021904180a030a11012f02]⟩,⟨2,64168,0x210010001110,[.raw 2 0x3df7f57 32 0x1330232351934642f322b042a012632220a1d28190a180a134612141101fa1b]⟩,⟨2,0x2b860,0x110020001110,[.raw 2 0x35fff57 25 0x1330201e12f0b2a022902261421141a5a195a186e1703f413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4195.length) := [(2164,0,0),(4186,0,1),(5179,0,2),(4771,0,3),(4162,0,4),(4893,0,5),(4576,0,6),(4668,0,7),(4666,0,8),(4410,0,9),(4621,0,10),(3923,0,11),(4805,0,12),(0x25d4ff,0,35),(0x5c8da8,0,52),(2295,1,1),(4676,1,2),(5290,1,3),(4602,1,4),(4566,1,5),(3415,1,6),(4404,1,7),(5478,1,8),(5753,1,9),(4262,1,10),(4104,1,11),(3703,1,12),(1828,2,2),(4881,2,3),(3638,2,4),(3852,2,5),(4670,2,6),(5797,2,7),(5611,2,8),(5749,2,9),(6087,2,10),(2592,2,11),(3317,2,12),(1833,3,3),(4740,3,4),(4588,3,5),(4609,3,6),(3929,3,7),(3800,3,8),(4496,3,9),(4048,3,10),(5071,3,11),(4605,3,12),(0xeb4b7,3,43),(0x56309,3,47),(0x5afea,3,52),(2695,4,4),(4039,4,5),(4087,4,6),(4452,4,7),(4809,4,8),(4506,4,9),(3758,4,10),(5428,4,11),(4414,4,12),(1920,5,5),(5218,5,6),(5606,5,7),(4905,5,8),(4525,5,9),(5462,5,10),(3420,5,11),(4391,5,12),(2568,6,6),(4493,6,7),(3952,6,8),(3530,6,9),(5190,6,10),(4596,6,11),(4997,6,12),(0x7e59d,6,22),(0x1adef6,6,25),(0xfe441,6,48),(0x40a6d,6,52),(1609,7,7),(3196,7,8),(4050,7,9),(4221,7,10),(5389,7,11),(4915,7,12),(1921,8,8),(5057,8,9),(3623,8,10),(5352,8,11),(4389,8,12),(3018,9,9),(3798,9,10),(3805,9,11),(3939,9,12),(0x3c2aab,9,51),(2375,10,10),(4043,10,11),(5483,10,12),(0x13d5ee,10,18),(2698,11,11),(4805,11,12),(2080,12,12),(75562,14,25),(28444,17,45),(0x7633b,18,24),(0x40eb3,18,29),(0x1ef9d,18,32),(0x158b79,18,35),(0x72117,18,47),(0x24ee8,18,52),(0x6674b,18,53),(0x38ec9,20,51),(0x25af6,22,47),(8075,22,51),(0x37fd4,23,29),(0xa66be,23,53),(70613,24,24),(0xbbe13,24,25),(20781,24,31),(0x2464aa,24,36),(34241,24,42),(0x4d382,24,43),(0xb8e2b,24,45),(0x49df6,24,48),(0x118bb6,24,51),(0x3062f,25,36),(37281,25,42),(0xe9046,25,43),(0x5d5c4,25,48),(0x2578f,25,52),(0x56777,27,45),(0x38e0b,27,53),(0x291e1,28,51),(99085,29,31),(0x92341,29,36),(71292,29,44),(37704,29,45),(82856,29,48),(75990,29,51),(0x13b3cc,31,35),(6587,31,53),(0x387aa,32,36),(0x26001,32,45),(0x5dfef,32,51),(0x6989a,34,51),(0x8c7f57,35,36),(48485,35,43),(1877,36,38),(0x473e17,36,45),(0x138bb5,37,45),(41395,39,43),(7221,39,45),(46723,42,45),(18410,42,53),(0x856b4,43,45),(0x776eb,43,53),(37068,44,47),(0x31145,44,53),(0x1821ad,45,47),(0x19adf3,45,52),(0xd0ac3,47,47),(0x294c26,47,48),(0x64e79,48,50),(0x99bb5,48,51),(0x95874,48,53),(0xfbe59,49,52),(0xa96bd,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(398,![5,-29,-11,-3,-9,9,29,9,-20,-40,22,6,20]),(859,![6,-10,-40,18,-8,-22,5,34,28,13,29,-26,-19]),(792,![20,-20,8,-8,-20,35,-11,-25,-14,20,35,0,-40]),(6865,![26,39,-18,-40,3,-24,20,-1,-22,3,9,7,-11]),(941,![22,-17,-40,8,-3,8,17,8,-9,-33,35,6,-2]),(44721,![2,0,2,0,-3,2,0,0,0,2,3,-4,-1]),(340,![17,-2,25,-4,-31,18,5,2,-2,20,32,-40,-15]),(145,![23,2,13,-1,-3,12,0,-40,-40,10,4,31,6])]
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
theorem conclusion : AffineWireTree.Solves t4195 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4195

namespace W113Vega13.C00.N4198
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4198
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4198.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,88338,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x3a77c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,13037,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x25e59,0x1021010101110,[.raw 2 0x1f77757 10 0x135020c020906012f02]⟩,⟨2,71237,0x110101020001,[.raw 2 0x35ddffd 21 0x12f0205350533021d021a0219021802110a0c0a11]⟩,⟨2,0x31c6f,0x120101010001,[.raw 2 0x37dddfd 10 0x12f020135020c020906]⟩,⟨2,88226,0x110020001110,[.raw 2 0x35fff57 25 0x1330201e12f0b2a022902261421141a5a195a186e1703f413]⟩,⟨2,0x22515,0x110010000112,[.raw 2 0x35f7fd7 8 0x136020134020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4198.length) := [(1675,0,0),(1709,0,1),(2444,0,2),(1548,0,3),(1279,0,4),(1453,0,5),(1300,0,6),(2645,0,7),(699,0,8),(2593,0,9),(2868,0,10),(1611,0,11),(1100,0,12),(721,1,1),(1522,1,2),(2358,1,3),(1842,1,4),(1860,1,5),(2272,1,6),(2071,1,7),(2281,1,8),(2747,1,9),(2323,1,10),(1258,1,11),(1507,1,12),(639,2,2),(2054,2,3),(2244,2,4),(1163,2,5),(2167,2,6),(2401,2,7),(2467,2,8),(1683,2,9),(2506,2,10),(1133,2,11),(1891,2,12),(0xe7cd2,2,36),(14152,2,39),(0x62192,2,44),(0x172f7f,2,51),(0x251bd,2,54),(960,3,3),(2178,3,4),(2375,3,5),(2006,3,6),(1420,3,7),(2047,3,8),(1186,3,9),(1249,3,10),(2576,3,11),(2505,3,12),(740,4,4),(2824,4,5),(2297,4,6),(1456,4,7),(1814,4,8),(2643,4,9),(1746,4,10),(2069,4,11),(1787,4,12),(915,5,5),(2537,5,6),(1697,5,7),(3111,5,8),(575,5,9),(1517,5,10),(1657,5,11),(2869,5,12),(1005,6,6),(1416,6,7),(2121,6,8),(1047,6,9),(1181,6,10),(2473,6,11),(0x1e8828,6,12),(0x3e5cc,6,29),(0xaf704,6,50),(0xde439,6,53),(1162,7,7),(1168,7,8),(2339,7,9),(2293,7,10),(2096,7,11),(1490,7,12),(1022,8,8),(1879,8,9),(1063,8,10),(2652,8,11),(2383,8,12),(650,9,9),(1582,9,10),(2823,9,11),(2182,9,12),(1053,10,10),(2403,10,11),(1781,10,12),(499,11,11),(1537,11,12),(1012,12,12),(0x819cb,12,18),(25589,12,42),(0xd045b,12,52),(0x240ac3,12,54),(49975,14,25),(0x20e30,14,29),(82629,14,45),(75877,14,50),(73898,17,18),(0x745b9,17,36),(70623,17,44),(0x3eebd,18,24),(0x28e61,18,25),(49297,18,29),(0x29b0b,18,32),(0x3a526,18,45),(0x7eb9f,18,47),(0xba75c,18,50),(33768,22,24),(0x1bab0,23,25),(15529,23,29),(85889,23,50),(0x4e36f,23,53),(95828,24,25),(0x145197,24,36),(23479,24,42),(0x6ca9d,24,44),(0x41d77,24,45),(0x214ce,24,52),(0x6f01a,24,53),(0x24a40,25,27),(0x28bd9,25,29),(45052,25,31),(0x1c4df,25,36),(0x22eeb,25,45),(0x3aa56,25,47),(0x41b2a,25,50),(70011,25,52),(0x13589b,29,36),(0x1de29,29,44),(0x3682c,29,47),(24103,29,51),(0x13730b,32,36),(90945,33,51),(0x3cb621,35,36),(0x163bd8,35,52),(0x2477a4,35,54),(0x6d975,36,47),(0x1da31d,36,50),(84421,39,50),(89638,42,45),(32698,42,53),(0x69501,43,53),(0x24104,44,45),(80310,44,47),(0x152263,45,47),(0x145868,45,51),(0xa19e1,45,54),(0x3fa63,47,47),(0x2ac1a3,47,51),(0x1cd3de,47,52),(91266,47,54),(20214,48,53),(0xdadd3,50,51),(0x9be7d,50,54),(0xc8cca,51,52),(0x19c52,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(755,![23,-14,29,7,-18,40,7,-7,-28,-36,8,-13,9]),(18178,![1,1,-2,4,3,-1,-1,0,-1,-3,-2,1,1]),(1818,![28,3,1,-32,1,-40,-3,27,7,-31,29,-13,2]),(633,![7,29,23,-22,6,3,-23,-7,-20,-36,-24,40,18]),(62498,![3,-2,0,4,0,0,2,0,-3,-2,1,0,3]),(1118,![11,4,-27,-5,27,-40,-1,13,25,-27,3,-6,12]),(1864,![40,1,6,-16,-12,-27,-22,22,-28,18,22,-1,-22])]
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
theorem conclusion : AffineWireTree.Solves t4198 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4198

namespace W113Vega13.C00.N4199
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4199
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4199.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xbbf3484e1ed0ece,0x100100121100,[.raw 2 0x37df75f 25 0x12b0205360535053305320a2f021d04190218020e0a0c0a15]⟩,⟨2,0x14b50e89aec5e3d0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x63a2125fe4dd1d8,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2526b4f03e8cdfa,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13602013102]⟩,⟨2,0xb99337388df6f26,0x110101020001,[.raw 2 0x35ddffd 21 0x12f0205350533021d021a0219021802110a0c0a11]⟩,⟨2,0xb43305778e133c0,0x110020001110,[.raw 2 0x35fff57 25 0x1330201e12f0b2a022902261421141a5a195a186e1703f413]⟩,⟨2,0x19e1c774ec19b4f2,0x120101010001,[.raw 2 0x37dddfd 25 0x12f020536053505330a23021d021802160214020e0a0c0f15]⟩,⟨2,0x7604cd0eb12664a,0x1021010101110,[.raw 2 0x1f77757 25 0x536053505330a23021d021802160214020e0a0c0f15012f02]⟩,⟨2,0x17e3bb454f066096,0x110010002111,[.raw 2 0x35f7fd5 6 0x13102013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4199.length) := [(0x22cbc85e0ad9bf38,0,25),(0x12cd5bbf7fe9b969a,0,53),(0xc2299fe246a8109c,2,18),(0xd855449b170a9d6,2,42),(0x45f65cfcfd6c2ef4,12,18),(0x2125c5527008b398,12,19),(0xc0866f612bdd854,12,31),(0x50cd8b7adc0a608,12,42),(0x6caa0f7348f7be58,13,36),(0xea8d06e5e380d20,14,25),(0xf21f67db5be57b0,14,29),(0x179d03f1543fe5f0,14,50),(0x2fe2ef03769e1080,14,51),(0x10517d7d7b556bf8,14,53),(0xab0f0aa2fe94dc,17,45),(0x13dca32db05fac8c,17,54),(0x614fbad50535e3c,18,29),(0x30dd979ae8c9dd20,18,35),(0x7a6cd4f534643b2,18,46),(0x25f4ff299cebc6b8,18,47),(0x4cdc0b44a5e7b968,18,50),(0x2997c22c9d04a05e,18,51),(0x3a53def77f65fdc,19,29),(0x3e43e88f3349ecb0,19,43),(0x1f57f356b8bfa9b8,21,36),(0xeaeb11e27190204,21,43),(0x5a90af947ad9644,22,43),(0x11e1e4ab94bcd32c,23,25),(0x322d3d20895068ba,23,47),(0x281ed0ac2247a564,23,54),(0x266087f7a454cec,24,24),(0xb184a89414b75a0,24,25),(0x62d095887c4aacc,24,27),(0xa18c7fe106e0abc,24,29),(0x6ac09a2fd33aaf84,24,36),(0x2b77f588096720e,24,39),(0x3a96f27146bf0ba,24,45),(0x18c73c8c4d6fc4f8,24,48),(0x292a99f5fcecd2c4,24,51),(0x1d2c2919f6257c18,24,52),(0x3ed2cdf40c1cd24,25,25),(0x87aeaf73b91a85c,25,26),(0x4af94477ba0017c,25,27),(0x118510cf0c1ff0f0,25,29),(0x8cd437c146e8bf4,25,31),(0x200c99883f1a4c48,25,36),(0x8995fe05e8db126,25,46),(0x11ed9cf24bddacf0,25,50),(0x1df10bd6022c6f44,26,36),(0xb9a5f4320eab2fe,26,49),(0x14c7b0ffd958d30,27,29),(0xaa4a62b7626ee44,27,54),(0xaba25bf79909298,29,29),(0x6215b1b79f1895b8,29,36),(0x321cec931d3214a0,29,44),(0xfca1e4bf6ad0e0a,29,47),(0x3ef0e0571143f1d4,32,36),(0x47753c419f24d86,32,43),(0x20bd541638950102,32,52),(0x4407a9df249666c8,33,36),(0x256867e4c9e112f4,33,47),(0x8349d73b5f2a8c50,33,51),(0x63a3049abe1a086,35,43),(0x62800af82c0363e6,35,52),(0x8a59cf5130864a68,36,53),(0x3c7bd963624bbfc,38,45),(0x47d08ae87979d53,38,54),(0xc5f31f909bd924,39,54),(0x38eb6f42ecf6bea,40,47),(0x3a5a17d3051d718,40,50),(0x8cd929f58a518e1,42,45),(0x511fd64a58c5828,42,50),(0x5e6cc2e6259cf92,42,53),(0x13315b8565c3d405,43,43),(0x20619db11d8dd68f,44,50),(0x1738f0659d5180fe,44,54),(0x8be4fcfb1ccb603,46,49),(0xecace473ff8b2e9,46,51),(0x4426517acdb7287b,48,53),(0xc854bee118dbfcb,49,50),(0x4f5811ad369a962d,50,51),(0x33536cd0fd95eee1,51,52),(0x7e1f7547c9fabb2,52,53)]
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
theorem conclusion : AffineWireTree.Solves t4199 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4199

namespace W113Vega13.C00.N4200
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4200
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4200.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x4d95a02ff9867a872,0x110101020001,[.raw 2 0x35ddffd 21 0x12f020533052d0a23021d021a021904180a0c0a11]⟩,⟨2,0x468c74692c74f0d7e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1db07922a8cada66a,0x10210101100,[.raw 2 0x3df775f 8 0x130020135020104]⟩,⟨2,0x13bf1fdc6db5e7a58,0x10120101100,[.raw 2 0x3ddf75f 29 0x1300223352833052b061f021a12190418041302120211020e0a0d3c19]⟩,⟨2,0x1b053afee5def352,0x1101021010011,[.raw 2 0x177ddf5 29 0x23352833052b061f021a12190418041302120211020e0a0d3c19013002]⟩,⟨2,0x3569142bb3a4fa10,0x1001010121110,[.raw 2 0x1f77757 21 0x533052d0a23021d021a021904180a0c0a11012f02]⟩,⟨2,0x2f281724e9d71d2dc,0x210101001110,[.raw 2 0x3dddf57 23 0x12d021e3514330a30052f142314220619021802160f13]⟩,⟨2,0x1a267ebd8c11d7cc,0x110120001100,[.raw 2 0x35dff5f 26 0x1350133013006012a01290128012701261421141a461901af11]⟩,⟨2,0x27b87117cce64012,0x210010001110,[.raw 2 0x3df7f57 28 0x133027d35192f642b012a0329012632220a1928150a133212029317]⟩,⟨2,0x1d859ec624d37fbfc,0x110020001110,[.raw 2 0x35fff57 25 0x1330201e12f0b2a022902261421141a5a195a186e1703f413]⟩,⟨2,0x38b390a12e347488,0x110010002110,[.raw 2 0x35f7fd7 8 0x133020134020c04]⟩,⟨2,0x5508e7c2584a0834,0x1201010110001,[.raw 2 0x1f775fd 23 0x1e3514330a30052f142314220619021802160f13012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4200.length) := [(0x1215f38e42c491194,2,19),(0x223f70012177cfec0,2,20),(0xe89c05742ce347d4c,2,22),(0x35f0d39088c89e1cf0,2,34),(0x8009ec4379f615ca,2,39),(0x3d34f3e5cc72b9d4,6,29),(0x12de29e87b49958e0,12,31),(0x78cb6d037765e9340,13,53),(0x12be20a36040ac14,14,22),(0x317f78dab4531e224,14,50),(0x45f1641ca8bd3a944,17,34),(0x71f4daf2b25e841c6,17,53),(0x7db0aa5fb129d6944,18,24),(0x17f547117ee7c5611c,18,35),(0xd6e0589b3d9e87744,19,35),(0x4925a427efbac140,19,43),(0x2e69e4b0b5458700,20,43),(0x4a5297108ad889fe2,20,47),(0x575a6f5c9435bb444,20,53),(0x22fff2b4781d50e2e,21,48),(0xb817c9ff2b267676,21,53),(0xc3a1ffeec161ae0c,23,47),(0x500028dbdad45784c,23,50),(0x6f649b9385a7580f4,24,25),(0x5bf0ad1eb8a7b77f0,24,34),(0x4d2e71a9da6dea4a0,24,36),(0xa0f8742210cc9828,24,39),(0x376b8220e6b0b360,24,42),(0xae919c01b8b286f8a,24,48),(0x21e7cef7d3d552cb4,24,52),(0x390cfc1abf7c73f94,25,25),(0xe1f83e3224f1e248,25,26),(0x2e5d5bd090df1ce8,25,28),(0x14466bb24c2bd8,25,29),(0x10af536265bdc28c,25,40),(0x1202672557e96f22,25,41),(0x434ed43f1a62a32a,25,42),(0x9695dff5ea6c3076,25,43),(0x1106c9d0866494812,25,47),(0x680a4db422d40d7a8,26,43),(0xccc929b6ef6591a02,26,51),(0xb9c688f10cad230,28,51),(0xb47a5e79db53ea84,29,45),(0x8b54e6b4c981da40,29,48),(0xd20937dea6733fdc,30,51),(0x12fc6fba8704371c74,31,35),(0x2cbf96031e685399c,31,50),(0x2030d1b50fed9a716,31,51),(0x149c8ffc8d56c1b56c,32,36),(0x6487c29fe946c66,32,42),(0x44b758146ba97f7d8,32,44),(0x4b766cf423b284bea,32,52),(0x6cde40fa43ec704c,32,53),(0x703e93704f91af328,33,53),(0x5998c07fc9ee3060c,34,45),(0x107c961a4ad106c44,35,52),(0x9f9d018d8decf14a,36,38),(0x2b8a88187ef894340,36,50),(0x14311fe9b8a340867,38,51),(0x5b6ae955d7c14ad5,38,52),(0x3480ac8c65611a63,39,45),(0x8df554ec09569eba,39,47),(0x7d35a1dd4670a337,39,51),(0x1505d1f2184fe916,40,45),(0x1a999ec9d6a253d2d,40,47),(0xe8fbd3ea1dd27a0b,40,50),(0x205b3696954aaca3,40,51),(0xa2801b88efa92ceb,41,45),(0xf10581dcf45ee599,42,45),(0x287ea6e9716d9658,42,50),(0xa6546f5dd512690,42,51),(0x386a97082198c030e,43,43),(0x1e038f1964e4cd7c2,44,47),(0xd0d1c9c593fd0eab5,45,53),(0x1b8c1690405738a5a,48,48),(0x32310fc8597be82f0,49,50),(0xc0462196786d59a98,50,53)]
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
theorem conclusion : AffineWireTree.Solves t4200 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4200

namespace W113Vega13.C00.N4206
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4206
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4206.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0xb6e05930540edfb666,0x110020000111,[.raw 2 0x35fffd5 25 0x1370201e13802290b2702261421141a5a195a186e1703f413]⟩,⟨2,0x8c31f2ea06e925abc,0x110010000112,[.raw 2 0x35f7fd7 8 0x137020133020304]⟩,⟨2,0x29f36603b6a612c0c8,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x11202a5177e8a8b0d6,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x63702469ae78f76b94,0x110010001112,[.raw 2 0x35f7f57 6 0x13102013302]⟩,⟨2,0xaf904b1d0db4bd7328,0x120101011000,[.raw 2 0x37ddd7f 19 0x1380205370a22021d0218021604150a0c0f0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4206.length) := [(0x624d5fe797629b5e56,2,39),(0x1c72f18b83867c42b5c,3,24),(0x1cf30226ec844274694,12,18),(0xb66c8ec9b481c1feb0,13,45),(0x50a457c0954cd530f6,13,54),(0xc4b25cd49fa3bea8,14,19),(0x446587dded24b66bc,14,39),(0x17876d4fb02c8ebb82,14,55),(0x4bee2b02eb41377faa,16,50),(0x392633e374292cc7d4,16,54),(0x74ef3278b2b7e12a5c,17,43),(0x6b46f4eddc65acad7e,17,54),(0x56892291be1666325e,17,55),(0x54702a2f0565319dd0,17,56),(0x8d32503d5ba514ed34,18,22),(0x89c98397f2a1efb274,18,29),(0xe45e34764a8c953110,18,34),(0x63ec4e307f5d523626,18,47),(0x2a25a9d6c6db0367be,18,50),(0x4d62bccb9e88615922,18,54),(0x2b466a21ef817a1110,18,55),(0x9d2983deb19d15fc8,19,22),(0xd7677ef32fd6afc99c,19,35),(0x1474bddbe7a1c6970a,19,53),(0x51738a59dd76846c80,19,54),(0xa1cbf9ed4bed705f9c,19,55),(0xd921e8faed751689aa,20,48),(0xd7af37e3c8a70276,21,39),(0x2c17619a8750641876,21,44),(0x57d237ec465cee078c,21,56),(0x9d020aab6b8dbc2f5c,22,36),(0x3b3023f0df958cf420,22,44),(0x1349bb0a63eaa4c046c,22,49),(0x70d2cf5a7f0aebbd0,22,56),(0x2eb83dd1787b6f69e8,23,24),(0x6263d373c2433c530c,23,25),(0x40e817ca4aa65272b8,23,29),(0x9fcf670c5c94345c14,23,48),(0x38d404dea8e8bb072a,23,56),(0x6317c71a6d9e72494,24,24),(0x8f1d9e4cb29b025298,24,25),(0x131e45f75d40c2058a6,24,45),(0xbf8c6264df3f46a668,24,50),(0xc3d7cb642bca0b4e3a,24,52),(0xc055332db748350bb2,24,56),(0x1065250efbb2280124,25,25),(0xc8868c57a920bca7e4,25,36),(0x16baa23516c6b486ab2,25,47),(0x60a780e5c26acd7e40,25,50),(0xbcff3193867d167634,25,51),(0x1651d5fdaa81c36bad2,25,52),(0x1fc225ee814660cb68,26,29),(0x165a913ac834d0d0e8,26,49),(0x785150ed5721facf64,26,55),(0x333ff42b886cfd9ef8,27,29),(0xc14132f6d42ec5b0,28,29),(0x37b4ef4f574e2aba2c,28,54),(0x3424ef8c06596d47e4,28,56),(0x1f51e1a0e2802b7dd8,29,29),(0x1e7bcb6534904f8598,29,31),(0x8c4e01072c9fa0ba0,29,33),(0x66d9c8bd70030d9ec,29,39),(0xaadcf1ee82ac9726,30,54),(0x6b8e98a4311cf49910,31,34),(0x8d98572c6634058bee,33,54),(0x292f63bc32246640d14,33,55),(0x2725ec3242d045f50be,33,56),(0x3ad2c71781ee34c4a0,35,39),(0x1fe6d3f88330e53839e,36,48),(0x33038b5fb67ad0357b4,36,51),(0x22c98bda0b148e263,38,56),(0x153a4d4b07f254a401,39,45),(0x13be399225fc2d662f,39,50),(0x4051a0b47b380de232,39,51),(0x1c8d0c3ac92e37b29c,39,52),(0xc134ee3f8df3e6500,39,54),(0x3cdadda92f79bccc2a,39,55),(0x797b6b54e2389fe19,40,50),(0x64df874549a848252,40,56),(0xb63bd44f2826248d4,41,45),(0xab7ab4cac173aae7d,41,51),(0xcb44de1782fcf85f40,43,43),(0x18532f571be67f67930,46,56),(0xacd32e2d7df444333,48,48),(0x3ba8b6224db1984868,53,54),(0x33999cc3d59990a8b6,53,55)]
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
theorem conclusion : AffineWireTree.Solves t4206 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4206

namespace W113Vega13.C00.N4208
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4208
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4208.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x40d3c,0x110010000112,[.raw 2 0x35f7fd7 8 0x137020133020304]⟩,⟨2,0x21ceb,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1e624,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4af3c,0x110101010002,[.raw 2 0x35dddff 8 0x12f020138020304]⟩,⟨2,19536,0x110010201110,[.raw 2 0x35f7f57 8 0x139022304013302]⟩,⟨2,25406,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x1d32b,0x110210001110,[.raw 2 0x35f7f57 6 0x13902013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4208.length) := [(1414,0,0),(3890,0,1),(3415,0,2),(2657,0,3),(3409,0,4),(3575,0,5),(3466,0,6),(4006,0,7),(3291,0,8),(2870,0,9),(3121,0,10),(2814,0,11),(2664,0,12),(1149,1,1),(3112,1,2),(4226,1,3),(2993,1,4),(3325,1,5),(3096,1,6),(2660,1,7),(3620,1,8),(3710,1,9),(3794,1,10),(3829,1,11),(3872,1,12),(2319,2,2),(3402,2,3),(3204,2,4),(2680,2,5),(2754,2,6),(2472,2,7),(2996,2,8),(4854,2,9),(2616,2,10),(4500,2,11),(2732,2,12),(1128,3,3),(3798,3,4),(3300,3,5),(3602,3,6),(4002,3,7),(3368,3,8),(2944,3,9),(0x591744,3,10),(2764,3,11),(0x24b014,3,12),(0x2ad0a,3,13),(0x6d36c,3,24),(0x29c97e,3,35),(24156,3,38),(0x1bf690,3,53),(1138,4,4),(3287,4,5),(3392,4,6),(3561,4,7),(3552,4,8),(2983,4,9),(4396,4,10),(3343,4,11),(3863,4,12),(1495,5,5),(3480,5,6),(3444,5,7),(3785,5,8),(3173,5,9),(3783,5,10),(3072,5,11),(3752,5,12),(1733,6,6),(3307,6,7),(3506,6,8),(3075,6,9),(3627,6,10),(3170,6,11),(3819,6,12),(1415,7,7),(3592,7,8),(3056,7,9),(3768,7,10),(3197,7,11),(4152,7,12),(1440,8,8),(2553,8,9),(3284,8,10),(2848,8,11),(3710,8,12),(2092,9,9),(2572,9,10),(4181,9,11),(2350,9,12),(15104,9,39),(1392,10,10),(2478,10,11),(3172,10,12),(0x47cba,10,18),(0xa42b6,10,36),(1972,11,11),(2357,11,12),(1267,12,12),(31136,12,25),(0x37b2c,12,45),(0xf831f,12,54),(0x67224,13,45),(0x22dd5,13,56),(0x2ea78,17,34),(11331,17,39),(0x6e2b3,18,47),(0x5f5a3,18,53),(42755,20,25),(0x42407,20,43),(54244,20,55),(16797,22,39),(0x3bd2c,24,25),(0x4f8e9,24,34),(0x7cd48,24,36),(0x27130,24,44),(38594,24,45),(0x31066,24,49),(9118,24,57),(0x1fea3,25,48),(0x60328,25,53),(66115,25,55),(0x654f8,25,57),(0xac080,29,36),(7631,29,39),(1049,29,40),(68833,29,43),(0x6c066,29,44),(253,29,55),(1497,32,39),(6837,34,38),(0x18d9df,34,43),(0x20c99c,34,47),(0x235a67,35,36),(23661,35,39),(0x6e8d7,35,45),(0xb31ea,35,54),(0x3564f1,35,56),(33441,36,38),(0x7fbfb,36,47),(0xa155d,36,48),(0x2abf73,36,52),(29882,38,45),(31771,38,56),(9953,39,45),(28015,39,46),(36313,39,50),(16749,39,51),(28961,39,52),(2849,40,45),(5828,40,48),(5452,40,54),(0x1f40d0,43,45),(0x20390,43,53),(0x32c28,43,54),(0x194222,44,52),(0x189801,45,55),(0x22f3c,48,48),(70843,48,51),(48137,49,52),(0x104968,50,55),(0x26a9d,52,55),(0x60ed1,52,57),(0xe9486,53,56),(0xe61db,55,55),(0x871e2,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(219,![30,-37,-11,40,-19,-9,-9,-29,9,16,28,22,37]),(346,![4,-2,-40,3,9,13,12,16,14,-36,18,-30,20]),(888,![18,-10,-10,35,3,-15,-6,40,-28,21,8,-21,-33]),(874,![3,9,18,14,-10,20,-4,-1,-40,-22,-3,-1,17]),(272,![17,35,-1,-16,-2,-40,-4,15,-8,13,2,-6,37]),(0x21f2c,![1,0,-1,0,4,1,-1,-2,-1,1,-3,0,1]),(1258,![13,-3,-12,4,40,6,-6,-16,-9,9,-29,-4,8])]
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
theorem conclusion : AffineWireTree.Solves t4208 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4208

namespace W113Vega13.C00.N4209
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4209
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4209.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x3a09d2d37e824c501090,0x10110201100,[.raw 2 0x3dd7f5f 12 0x1300201390136012c020b08]⟩,⟨2,0xb18cb9faa452a99bc6,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x31f3e706da09b2e0e652,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1a27366a0e8eace9d632,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2023b04b8a98a6914f0c,0x110010000211,[.raw 2 0x35f7ff5 23 0x137020a390a3405330a2d061802170216021508112313]⟩,⟨2,0x26558b37c99189bb716e,0x110010000112,[.raw 2 0x35f7fd7 21 0x137020a39053605320530052d021d041704121411]⟩,⟨2,0x1e734d5c86f2292bbeec,0x110101001210,[.raw 2 0x35ddf77 21 0x12d023c393c37192e012a01260a1a0a1918185511]⟩,⟨2,0x2d01a52060c1d641b634,0x110001021011,[.raw 2 0x35fdf75 30 0x1350201c83902c5377d3601c82f022a0b270226321d321901e61802f715]⟩,⟨2,0xe88507b8086a12f1dd0,0x110010001211,[.raw 2 0x35f7f75 37 0x1310202f73901c8374b36193401962f01c82d192b012a09271e1d1e190196180a0e01fa1b]⟩,⟨2,0x1fd1230a1e5ef5b0e27c,0x110101010002,[.raw 2 0x35dddff 8 0x12f020138020304]⟩,⟨2,0x7005d6cc8fb6f9f066e,0x100100211100,[.raw 2 0x37dfd5f 31 0x12b024b391937193519321930322f192c0129042732241e1914160a147d1b]⟩,⟨2,0x6c655222a606515a048,0x110110001112,[.raw 2 0x35d7f57 21 0x5370a310a24021f021d0218021402120f11013902]⟩,⟨2,0xb245dc8f7438e97076,0x1001010101112,[.raw 2 0x1f77757 8 0x138020304012f02]⟩,⟨2,0xb6d221365e9cf1ff2b2,0x110110200110,[.raw 2 0x35d7fd7 38 0x7d3907843702ac3603c2307d2f03c22b012a132923270a20781d78193c18079d1b0139020304]⟩,⟨2,0x1eb86592effdff8e302,0x101001210001,[.raw 2 0x377ddfd 25 0x139012c012b06053405300a2402190216021404100a0c1411]⟩,⟨2,0x4d6c8ab080ad57fa22e,0x101001210011,[.raw 2 0x377ddf5 14 0x1390136022c012b080130020c04]⟩,⟨2,0x87f8202b94918f218b4,0x1101001210011,[.raw 2 0x177ddf5 12 0x1390136012c020b08013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4209.length) := [(0x3a48b8785334b1df2946,3,38),(0x3e586f131414aaf815d8,12,18),(0xc499d86cc18552beae0,12,40),(0x8680633c579a245fb10,12,42),(0x1419fe370f6bd13b3af8,13,18),(0x1254dd08395dfd4d219c,13,23),(0x56a6a53fc1d7c96069a,13,50),(0xc55f873f3582a801d0,13,56),(0x3bfa353b66e333eb090,16,18),(0xc101c0aeb38ea8141b4,16,22),(0x2dd428948f6af940d406,16,50),(0x30070d4458f2a607a236,16,53),(0x60d50d9525d509377c24,16,54),(0x4c2f4b6482e473e4137a,16,57),(0x37722bff4b5428d1ecc,17,39),(0x46be265bee5b000cd976,17,43),(0x58eb75469b5b177c34,17,55),(0x6527672c06ccb85610e8,18,34),(0x2aa7805570ecba4d7bae,18,43),(0x185f4c73bb02c1489098,18,54),(0xafd3dfc6ace36869d322,19,43),(0x11f659758cc87278d31a,19,54),(0x89824e2e8f2d77b8123c,19,57),(0x6b6de06ccfa25a88d0e,20,40),(0x1a255bb17a4af9c5e594,21,36),(0x10de673b2c0b37028adc,22,24),(0xd1725d241bf52fec83c,22,43),(0x108f8b303bd330e3d3ee,22,45),(0x34ebb4e41807efb2534a,22,49),(0x2ed26303dc1921daaca4,22,53),(0x1a663d767a8988c3295c,23,29),(0x76af16735379d780ed6,23,57),(0x7bb88deff6deadcce68,24,25),(0x32643b9fff36162ebab8,24,35),(0x1fb86b0c01011ca3bf2,24,38),(0xcff771167c534274b0a,24,39),(0x2e6998fffd5275f82cee,24,44),(0x31dd4e6669eed0f30dd0,24,48),(0x7741ae1280ab6e492794,24,57),(0x405cbc98e342d342c0e8,25,25),(0x1e59bb93672dbf20e34,25,39),(0x2d76545557df165a694,26,39),(0x185fea61be567acc8906,26,43),(0xa249256d6e6cab97fe78,26,55),(0x33f23e4f811ef433c0,27,29),(0x19623bfa11b1d24f1c0,27,39),(0x136405d9e2113febc77c,28,29),(0xf0d2cbc41a89bd33eb8,29,29),(0x59c10522b972a096f0,29,30),(0x47c23f026ba3dbb42874,29,31),(0x1f8a52c7c94a17f3df0,29,39),(0x45c9591be17d9fbcfd72,29,44),(0xf5976fc8b43acd18344,31,34),(0x3d446983f0b0b157e0f6,31,53),(0x3de6f49cf8df3397fa88,31,55),(0x90b097c3388ca1bc9d16,31,57),(0xbe5d338436cb6f3f8028,32,36),(0x2925b63c8547f00d24,33,39),(0x9dbaaf27b521b94a06ea,33,55),(0x11e932ecf0e7ef7e763c,36,38),(0x5862789a251dddd9164,38,44),(0x4d776772155452b117,39,43),(0x36a979f05a22fb8049d7,39,45),(0xad65e5c2f801a14d7f9,39,52),(0x2bf1fa0988413355aff0,39,55),(0x4620141c6ca7633ef18,39,56),(0x2978fa80ba71de6d8e13,39,57),(0x54412e2048ec6516926,40,48),(0x1ac86ccda1ccf882602f,41,45),(0x6f840a94a323db17130,41,57),(0x87ea2ad0ed823815de,42,54),(0x10b2c1b197601e03b8a7,42,55),(0xf7360eb3cc6499fe79e,44,52),(0x139601e5bbfadb9f3e4f0,48,48),(0x3db861e18f384b4a0190,53,53)]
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
theorem conclusion : AffineWireTree.Solves t4209 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4209

namespace W113Vega13.C00.N4213
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4213
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4213.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x769aa9bdc4889069b4,0x110010002111,[.raw 2 0x35f7fd5 6 0x13102013702]⟩,⟨2,0x38add8982cb587bcb4,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xa0b195b140b3442990,0x110101020001,[.raw 2 0x35ddffd 19 0x12f02053a052d0a23021d021a021904180a0f]⟩,⟨2,0x3efef394aea14b88c4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1476f3adcd5a6b970,0x100100121100,[.raw 2 0x37df75f 21 0x12b02053a05390532052f021d0419021802150a11]⟩,⟨2,0xb57f21761885d7148,0x110010001112,[.raw 2 0x35f7f57 6 0x13102013302]⟩,⟨2,0x4226a2d3b984f79f08,0x2110010001110,[.raw 2 0x35f7f57 6 0x13a02013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4213.length) := [(0x3394cefea53fff9b80,2,39),(0x16edaf7ff18f4a5c900,13,36),(0x1d767693e9877b6820,14,18),(0xb050d61ed83fee50,14,19),(0x2768d9e5f431ce6770,14,22),(0xd0845c51533532f04,14,29),(0x3ca56e1a2f1327d204,14,44),(0x26273680b3b7676320,14,45),(0x8589431510143a7d58,14,55),(0xbe7c44fec7940dd0,18,29),(0x2b85074d7b33562a288,18,35),(0x14ee508707fa665f80,18,50),(0x4d595104c899f719cc,18,52),(0xc924dca7d82df308b8,18,57),(0x34ddd860f60c58f1d0,18,58),(0xf82af7f64c038264,19,29),(0x116d7bfb4dabae837f0,21,36),(0xa655d6e2cba7d78d08,22,35),(0x425d5d4ebb9e154f8c,22,43),(0x204944e5b49431cbf1c,22,47),(0x5b9f35c9ef0f969a58,22,58),(0x36c598462ffb270568,23,24),(0x1ddb7281f8f8349390,23,48),(0x283e50b3622260c78,24,24),(0x35353990adc9164be8,24,25),(0x167ebce67158c99aa8,24,44),(0x1f2e8eaa8248a6a7a9c,24,55),(0x37a630016df91a435c,25,25),(0x19ab7fd37cff07b5fc,25,26),(0x2e5d173b0cb806da58,25,27),(0x2e0b8c157b87d24d7a,25,48),(0xd6595c0bd6338ddaa,25,50),(0x7dd7c9f801d5940cd4,25,52),(0x586cb45c5da1f12820,25,54),(0x4ec51bb8485c4907aa,26,43),(0x19e41ab1d6dbf543d24,26,49),(0x31c78012f037170b0,27,29),(0x36ef1a4756024b0a5c,27,44),(0xd5714a0f6b7f48f38,29,31),(0xb8c05d60d97f4ac960,29,36),(0x591ce51669a4c1652,29,42),(0xfa48ebe09a3407183e,29,43),(0xc85ae1d04a82cb3714,29,44),(0x6d22ff1b7fd9455c00,29,56),(0x4b96ffccf619c51c78,30,48),(0x77ed6cbbaefc98bd98,31,35),(0x15724835ebfe6345b2,31,48),(0x1bdbc17603a6c1b000,31,58),(0x1a98e5104e67eff570,33,34),(0x21245e6e3cb18ec178,33,49),(0x91feba30fef3afc6d4,34,45),(0x1420c4d6b7baddb71b8,34,47),(0xfb0551f8e8f338e0c8,35,36),(0xa232142c35c00ab94,35,42),(0x198c9b4283d531b67c,35,54),(0x6208c3c6d9cdb55b66,36,48),(0x3451c90c99f7a0dafb0,36,52),(0x547056784c72fe8d80,36,58),(0x1fe922f962005badaa,38,45),(0x137a9749ddb128e346,39,43),(0x12a643282fed15de70,39,50),(0x6ee210f0680e44a98,39,52),(0x1e8a2bed3fd5da562,40,47),(0xa4136b237a2aea08e,42,43),(0x1c2299dc7bfe99e66,42,45),(0x7e64db56e7b133d0c,42,49),(0xfb1e0998e68a37ca8,42,54),(0x4fb407644d5560b0a,42,58),(0x34970cd73c73e61013,43,43),(0x3c6d08619da0ff099b,43,45),(0x30053da87a7f2516c3f,43,54),(0x887c2778857f7bf85a,44,46),(0x1aaf669d91e3e48567e,44,50),(0x21d024a1e34c32da038,44,52),(0xab24cd18e8c700a8c8,45,58),(0xa5c31b821146c87e8c,46,58),(0x88b3bb86133fb0452a,47,53),(0x3cc9da56861d9de9390,47,57),(0x567a07e3bfedf534b2,47,58),(0x16705704b220a38e609,48,48),(0x1e7552967f6f38be8e,49,54),(0xbadce81fc121a4704a,50,58),(0x35e159f7b2a76d8fcc,51,58),(0xef8a78a8a1608247de,54,58),(0xf1f652d7f4e75ee58,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t4213 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4213

namespace W113Vega13.C00.N4216
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4216
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4216.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xcce9c519a05cc2089d4a7e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x18db1c379a502e3f20ab80,0x110102011000,[.raw 2 0x35dfd7f 19 0x13902053c053a052d052b04190216040e0a0f]⟩,⟨2,0x68381de3d7f97294224334,0x110201011000,[.raw 2 0x35fdd7f 17 0x139020a3c052b041d02190216020e050d]⟩,⟨2,0x4c5112f3f055066d594aa4,0x110201010001,[.raw 2 0x35fddfd 10 0x12f02013c0209020106]⟩,⟨2,0xbcd56eb3962d85dbec6902,0x100200111100,[.raw 2 0x37ff55f 25 0x12b020f3c053b053905330a32052f0a2c041d041902140f15]⟩,⟨2,0x9fab5be6e53ec38bb31cc0,0x1000210101100,[.raw 2 0x1ff775f 22 0x13c02012a01290128012701261421461d141a01af11]⟩,⟨2,0x2207b0e4789b8f29b47f36,0x1000120101100,[.raw 2 0x1fdf75f 19 0x13c020531052c0220021d02190218020d0a0f]⟩,⟨2,0x8b31f43ffc766ed59fc95c,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x13c021935022a0129012702a2231420441d0a1c1e1a0a0d01c315]⟩,⟨2,0x2471ca30230c936b99728a,0x111021000011,[.raw 2 0x357dff5 21 0x12c020f3c0534052e052b04190218020f020d1411]⟩,⟨2,0xc7a6fd5c59b04e0d172c2,0x110010001112,[.raw 2 0x35f7f57 6 0x13102013302]⟩,⟨2,0x2f665568baab8c44f04f12,0x1001210101110,[.raw 2 0x1f77757 10 0x13c0209020106012f02]⟩,⟨2,0xeaf7176995e9b76f82a302,0x110020001111,[.raw 2 0x35fff55 27 0x131020f3c193b0f3a19390a2f192c0a250a230a22121916183717]⟩,⟨2,0x231f932f82fdde8689c840,0x111021010011,[.raw 2 0x357ddf5 19 0x531052c0220021d02190218020d0a0f013c02]⟩,⟨2,0x2b851564d2fc0e700290c2,0x1001210100111,[.raw 2 0x1f777d5 17 0xa3c052b041d02190216020e050d013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4216.length) := [(0x320263dae11d54b1d032bc,13,18),(0x1190f6679aa09a1ba315ec,13,25),(0x4d0777dbaf682a2f58a3fe,13,53),(0x4f9c5a6501079a6dd8fe6c,14,14),(0x29b6e2e107e2edce7c22fc,14,18),(0x28fa48f80eeda593ce1d70,14,19),(0x17192d2bf03dbb2d5d83fc,14,39),(0x229236c57a9a5d7a9bb5e3a,14,44),(0x53273abd28806f7e16cc6e,14,53),(0x35503c1caf18811c3d1d8,15,26),(0x2e05b4b7eeade7ca70aec4,15,49),(0x4d96e89c4e0ac30036ed6a,15,53),(0xfc0ee32b1ecc7b2f7a3578,15,60),(0x1d7edd9644bb5005c7b4ca8,16,49),(0x9603bb78d0fac4aed28784,17,29),(0x19b09a026be5dd14432a48,17,35),(0x1c4fa0aa1a1f187fde3af0,18,24),(0x6a56ce8da493cdf76d296c,18,43),(0xeb17a32051012b56d6caf0,18,46),(0x91dc1c66ad76c814881c,18,52),(0x4b26872c6ff39ea90b070e,19,52),(0x4cdc3b8ee37c4009320c98,19,59),(0x1e9e6b44cdf2b8864d9a42,20,43),(0x11f5a80d1981b00ddb0be00,20,58),(0x5ac50e8af298bf70c35324,21,25),(0x2b1e11afd18db2aa32ee9b4,21,60),(0x270441abbc86636c66870,22,27),(0x13770213fcb4351f7bf12,22,38),(0x332f21e9aadcdfb4586e28,22,59),(0x95bf612e84ee50cb4995ac,24,25),(0x2e8f3fc067012fe7ffe460,24,26),(0x417bd4db4216e3f0eb91c4,24,39),(0x5195c0dc643648de81527c,25,25),(0x28f3ad4508dacbbf9ad32,25,38),(0x6ded31d7cce82a9d0dd6e,25,41),(0x19eff1c0a0e3b34b2928e2,25,51),(0x258154af670c0e7d0aa13c,25,52),(0x809e6f628a5eea88905018,26,26),(0x2b83d6a178e43630f5af6,26,41),(0x167e586c902b78eddbf30,26,54),(0x6c71ed998ca0d22ff5f390,27,29),(0x400147e85347d9018fc26c,28,29),(0x7085c675852a629137c690,29,30),(0x1287955cd9572722b93cf4,29,32),(0x299e95302f2437811a5d4,29,39),(0x4cdc3b8ee37c4009320c98,30,54),(0x171ce744c5b3b4d9034e830,32,58),(0x3a0c2ce1cab26fed92832b8,33,35),(0x702b6b8fbde1408991ecc2,33,49),(0x43d6021613b2a323ae4a20,33,53),(0x4711ea79a31b57811a58f2,35,38),(0x9735a633e5bb2e9b75b392,35,39),(0x30461dacb5098c2d273e14,35,40),(0x33f7499befec853e387466,35,41),(0x4a61799e836b0805f65e5e,35,42),(0x13d9908156fa0f94beed46,38,44),(0x2885a9c0b48aaafcc89368,38,50),(0x5a5b0b523afb9e07c71a52,38,53),(0x3ad5afe0aef2d1c8234dd,38,55),(0x82c23fbc0e6a9399e8cb50,38,60),(0x15fb0e56ee379224c1d101,39,43),(0x212c543234a1aff4033f97,39,46),(0x12112ff6e1be419401d334,39,50),(0x40768a95966dad3d1d9b4a,39,52),(0x15631fb4076cb3d3327318,39,59),(0xde75b0e86390bd22e226d,40,50),(0x1092709df7f41acbf31578,41,45),(0x36a80eb146929725261c43,41,50),(0x15a42aeb3577e32838b7af,41,54),(0x48d10520ad093947bb983f,41,58),(0x1b1fa2d389a703d934aad,41,60),(0x3211ece50a95e2d24ae159,42,45),(0x19f532834fa731a0cf31bc,42,50),(0xfaf83d014caa666595e53,42,54),(0xb44e94db9522a5121ccef,42,59),(0x3536c119b7ce087ee93f83f,48,58),(0x76744a94a069adc69acc4b,52,58),(0x11fe8b66ead232a6609b04d,58,58)]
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
theorem conclusion : AffineWireTree.Solves t4216 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4216

namespace W113Vega13.C00.N4217
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4217
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4217.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,37392,0x110210001110,[.raw 2 0x35f7f57 6 0x13802013302]⟩,⟨2,53629,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x24072,0x110010002111,[.raw 2 0x35f7fd5 6 0x13102013702]⟩,⟨2,0x4181d,0x110010001112,[.raw 2 0x35f7f57 6 0x13102013302]⟩,⟨2,0x29398,0x100100121100,[.raw 2 0x37df75f 23 0x12b02053c053b05390a320530052f06190218020d0f13]⟩,⟨2,0x1e787,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1b5ad,0x20110101100,[.raw 2 0x3fd775f 8 0x13002013c020c04]⟩,⟨2,87383,0x121001010011,[.raw 2 0x377ddf5 8 0x13c020130020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4217.length) := [(665,0,0),(1858,0,1),(1713,0,2),(2218,0,3),(2113,0,4),(1345,0,5),(2433,0,6),(2038,0,7),(1699,0,8),(1748,0,9),(1772,0,10),(1579,0,11),(1624,0,12),(943,1,1),(1973,1,2),(1366,1,3),(1283,1,4),(1965,1,5),(2081,1,6),(1418,1,7),(1805,1,8),(1996,1,9),(1866,1,10),(2185,1,11),(1598,1,12),(675,2,2),(2147,2,3),(2505,2,4),(1146,2,5),(1873,2,6),(2193,2,7),(1783,2,8),(1503,2,9),(1893,2,10),(1423,2,11),(2161,2,12),(0x2d85a0,2,34),(1011,3,3),(1814,3,4),(2696,3,5),(346,3,6),(2046,3,7),(1823,3,8),(1826,3,9),(1490,3,10),(1448,3,11),(2082,3,12),(0x5c7b3f,3,35),(0xa54de,3,52),(0x1f0262,3,59),(637,4,4),(3001,4,5),(759,4,6),(1724,4,7),(1766,4,8),(2098,4,9),(1455,4,10),(1751,4,11),(1614,4,12),(340,5,5),(2207,5,6),(2587,5,7),(1704,5,8),(1358,5,9),(1857,5,10),(1113,5,11),(2151,5,12),(938,6,6),(672,6,7),(2113,6,8),(1976,6,9),(2145,6,10),(2888,6,11),(1722,6,12),(0xabdc1,6,48),(1010,7,7),(1786,7,8),(1876,7,9),(1524,7,10),(1530,7,11),(1932,7,12),(864,8,8),(1867,8,9),(1789,8,10),(1827,8,11),(1654,8,12),(796,9,9),(1944,9,10),(1742,9,11),(2000,9,12),(918,10,10),(2093,10,11),(1600,10,12),(1089,11,11),(1658,11,12),(0x12af88,11,50),(793,12,12),(0x1cfb9,12,57),(0x2de8e,13,53),(24126,13,58),(0x5d130,14,45),(0xb501f,14,54),(25212,14,57),(9223,18,52),(57961,18,57),(0x4c127,22,24),(0xeb5b6,22,49),(34308,22,59),(0xdc417,24,45),(0x20dd2,24,50),(0x26c4d,24,53),(0x687ff,24,55),(82773,24,57),(0x1f0b0,25,25),(0x2e626,25,29),(0x7d8db,25,48),(0x1a29f,25,50),(68848,25,52),(32524,25,58),(97874,26,57),(0x1a9e6,29,47),(0x1983e,29,49),(0x76763,34,43),(0x9496c,34,52),(0x1b62ae,34,54),(0x4500bf,34,58),(0x2357bf,34,59),(32211,35,36),(0x5846e,35,45),(0x1afe7e,35,48),(0x7a017,35,54),(0x10665a,35,55),(0x102285,35,56),(0x76d06,36,47),(0x1ebb04,36,48),(0x107fbc,36,50),(0x1a9f24,36,52),(0x35971,36,59),(45770,39,50),(29061,39,52),(8804,40,50),(0x15c00b,43,45),(6647,43,48),(0x1311d1,43,49),(0x1a97c,43,50),(9746,43,54),(0x1403dd,43,57),(0x1a81b4,44,47),(0x28d47d,44,50),(0x105e69,44,52),(0x4e6b6,44,58),(0x6fc43,45,47),(14439,45,49),(0x9619d,45,59),(595,46,49),(0x69119,47,53),(0x2563a3,47,55),(0x4726d,48,48),(0x53994,48,55),(0x1bf513,49,49),(87298,49,50),(0x107d0c,49,58),(0x17a8b5,49,59),(0x1c4d04,50,57),(26928,52,55),(0x7254d,52,56),(0x404bb,53,57),(0x121847,56,58),(0x316ab,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(841,![33,15,-30,-28,21,-14,-40,-10,20,-25,17,7,40]),(58575,![1,-1,-1,0,-3,2,2,1,0,-4,2,-2,2]),(212,![17,-10,21,-20,-31,40,-29,-17,3,12,-5,14,-5]),(33688,![0,4,1,-2,0,1,0,2,-1,-2,-2,-1,-1]),(3140,![0,17,-8,-33,-20,-16,40,-27,5,3,14,29,-8])]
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
theorem conclusion : AffineWireTree.Solves t4217 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4217

namespace W113Vega13.C00.N4219
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4219
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4219.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x480504628adfa85968ba6,0x100100121100,[.raw 2 0x37df75f 23 0x12b02053c05390532052f021d04190218020e0a0c0a13]⟩,⟨2,0x95ddc64eb3e6f8ecc7af2,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x3f761976f4cb1d8ddb996,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x50743227c98486e3d5f44,0x110010002111,[.raw 2 0x35f7fd5 6 0x13102013702]⟩,⟨2,0x473ee2f93557532543b16,0x101101210001,[.raw 2 0x375ddfd 25 0x53b143a052f0a2c142b052504130212040e2313013c020c04]⟩,⟨2,0xcd5525a52dee16e9df08,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x7fb1a352106f113c60744,0x110010001112,[.raw 2 0x35f7f57 6 0x13102013302]⟩,⟨2,0x36acf2e79659f60ae91d2,0x110210001110,[.raw 2 0x35f7f57 6 0x13802013302]⟩,⟨2,0x71198c95d52528ced17e,0x1110010201110,[.raw 2 0x15f7f57 10 0x1380223020c06013a02]⟩,⟨2,0x6cc33df7ab110283238ae,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d02013b020c04]⟩,⟨2,0xbd378653f97e67d1d016,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b02013c0133012c020c08]⟩,⟨2,0xde2a9cb08982b8a9da400,0x120101010001,[.raw 2 0x37dddfd 10 0x12f02013c020c020906]⟩,⟨2,0x18a89775cf24bc8a924ce,0x1010010201110,[.raw 2 0x1df7f57 25 0x13c020c04053b143a052f0a2c142b052504130212040e2313]⟩,⟨2,0x1f79f4c190f49e4c6c4ba,0x121101010001,[.raw 2 0x375ddfd 10 0x12f020904013c020c04]⟩,⟨2,0x14d751d49fe264c86b456,0x1001010112001,[.raw 2 0x1f775fd 8 0x13b020c04012d02]⟩,⟨2,0x285ff6bcdac3dd130718c,0x1011011200011,[.raw 2 0x1d75ff5 12 0x13c0133012c020c08012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4219.length) := [(0x458dfae2664bfc1ce812ac,13,36),(0xa696fff13cf8a912aab34,13,50),(0x17be40c6cf82410c95fa5c,14,18),(0x371545e4ccd3095563720,14,19),(0xa91b7b915e663d6c79c08,14,29),(0x74c509bbf8bfce6d5f7e,14,39),(0x2b195055c73c85c935f59c,14,44),(0x9d3f3be239c4e2df0814a,14,45),(0x4a2bc290191ff0a1e791c,14,49),(0x140818e4b507c00dfe8316,14,50),(0x16ddeb64e8d47e651c8776,14,56),(0x78e4f4ba4814fd52098ee,16,52),(0x1206a1562bf5a4c107e526,16,54),(0x681ad6c0e91b4d975b8a4,18,24),(0x23e7179b00cba6cd08cd90,18,35),(0x110fdb9c43f07b54c2668a,18,43),(0x5151c9bfb71e9617fb586,18,57),(0x7746158e60e6e1cbed32c,19,43),(0x225b68987fecc84dd48c3e,19,47),(0x6042915ee9607d85f64de,20,48),(0x10cdaa3fe97bfe5d5763c,20,60),(0x13f05bb90572e2b71536c0,22,35),(0xb40814e0e3c2c88e6c2,22,57),(0xf02b5f65a9b258be2b0f8,23,47),(0x283713acdf1b08197f298,23,57),(0x14fe49e779e03be9fac62,24,39),(0x579381dac9ac0143f786c,24,44),(0xf30aa6ca97765425e97a4,24,59),(0x2de73d1ce3cd95760aadc,25,25),(0x122b5a4e8d597b0a5d208c,25,29),(0xed94b66aac37f82a36ed4,25,36),(0x2af9b593d319ee085f9be,25,52),(0x5558867bcd045c00fa2fc,26,47),(0x6ea8b41bc038191dec00c,26,49),(0xdf9297c06cd4a3ad5494,26,57),(0x46dd39a560c0fac3bd32a,28,57),(0xf8ae10c80cc1078d7c64,29,31),(0x1536f4039e8ad921ab8e40,29,43),(0x7d3112f5f0b6e6e2d41b6,29,44),(0x253e6c0a1eced78a707b4,29,56),(0x1972c25ee070dcf174021c,29,57),(0x13f05bb90572e2b71536c0,31,60),(0x48a3db5120039c918aa9c,32,45),(0x1a0995428dd1f07a7595fc,33,43),(0xd120e18698602a275fda8,33,57),(0x12e34061513a713a9bd146,35,50),(0x616343d3ea4c0780c68dc,36,38),(0x3bcea3487a35ef75d3ffee,36,52),(0xb4d341b09172b12fd0b9,38,45),(0xec4865a05636c2e310f4,38,55),(0x22861c465a1ab9ca4caf,38,58),(0x1be70e9a1791a697a0a65,39,45),(0x11b1c1317929abb6f1dc5,39,54),(0x1eed2af7af0ebd3c5e4bd,39,58),(0x1e7997ec5516cefd4dff9,40,50),(0x2858f78c5425d1d3a3da8,40,57),(0x5a963baff140b2ae466d,40,58),(0x16dc436629afbfed43d05,40,59),(0xed57f8c0af1330b13022,41,58),(0xb09f34ca5e9a4a623e3b,42,43),(0xb46d9c07ad41fa7ff7b8,42,54),(0x16ad050b366f96ad4ce5,42,58),(0x2ed60fd64fd4f1d87b8b6,42,60),(0xcbff151c30e85c48299a9,43,43),(0x8de6fe77e99c1da8baf54,44,50),(0x59685aedf43b2bc796e44d,44,52),(0x3242a29eac2140d634fb3,45,60),(0xf80395be24445ca7c8c00,46,49),(0xe980940e083c5bcf38ee2,47,59),(0x95d614f955329508a0853,48,48),(0x38daf14f1e47081c5ce49,48,58),(0x52e160987101606a1d7d0,48,60),(0x125bb833e5b76661f57bcf,49,49),(0x60f86b2dc3f44a8d8d04f,52,56),(0x9747c18c6b71cf705b537,52,60),(0x1391f524ddb93aeaeeada6,59,59)]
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
theorem conclusion : AffineWireTree.Solves t4219 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4219

namespace W113Vega13.C00.N4220
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4220
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4220.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x9293188cd5cb54deaed52,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1064d5615ba0eada51bce,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x42387acc0f6bad4bb236e,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d02013b020c04]⟩,⟨2,0x1f60ea9456571c896e52e,0x110010002111,[.raw 2 0x35f7fd5 6 0x13102013702]⟩,⟨2,0x3165814615aa668b36148,0x110010001112,[.raw 2 0x35f7f57 6 0x13102013302]⟩,⟨2,0x835c6072b7c0834a2ff6,0x1110010001112,[.raw 2 0x15f7f57 8 0x131020c04013a02]⟩,⟨2,0x17eca05aa368f9e7b1c14,0x1110010201110,[.raw 2 0x15f7f57 10 0x1380223020c06013a02]⟩,⟨2,0x3d160d70f6de1ce89b7e6,0x10110201100,[.raw 2 0x3dd7f5f 10 0x13002013c0223020106]⟩,⟨2,0xda4d54520dcffb9f9ac0,0x1001010112001,[.raw 2 0x1f775fd 8 0x13b020c04012d02]⟩,⟨2,0x26414daff5caa1c5879c4,0x10210101100,[.raw 2 0x3df775f 8 0x13002013c020104]⟩,⟨2,0x19dcce582c844bfc2dc06,0x1101201010011,[.raw 2 0x177ddf5 8 0x13c020104013002]⟩,⟨2,0x11d6577fe728c95dd56d8,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13702013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4220.length) := [(0x1c64863868a5c84a8fb550,2,34),(0x44017b4764c48e49bf136,2,39),(0xecfd172f6c1b2ee79b8c4,13,50),(0x1be4c3f3e920ae651cff4,14,20),(0x1ae36035a737383f47aec,14,22),(0x15d6c2ecb3d986a6bd40c,14,29),(0xf08a751c326ac508eec60,14,36),(0x1b0ba21cdf25b853765340,14,45),(0x1a7790d9abfd17a6b5db6,14,50),(0x34b1e24ac65671ad0e4a8,14,59),(0x3a7dddc18bbba5900f58,15,57),(0x26b3d036477c280099c42,16,50),(0x1a08f8aa5002d7671e7ba,16,52),(0x36531aeb5d48b58e3ad4e,16,54),(0x7d80bf8186bebfda4dac,17,34),(0x897cbc5f0cea58b44d046,18,43),(0x970e2a952f5a767da68dc,19,43),(0x525b9dca44db8ec3ffb08,20,47),(0x48f48ce39074b4c6d96e2,21,59),(0x91487fa25d532664d638c,22,24),(0xd7f6bc7f67c6885a3b10c,22,43),(0xbcb3fb58438c853753b0,22,49),(0x7616adaf659704a6cc574,22,60),(0x3a14ca8ad44d1c2d089e4,23,47),(0x323ee3aa6516072dd4c8e,23,57),(0x2012d33702ff0d8f0a4ca,24,48),(0x3907a51461d97e53c0d12,24,55),(0x70569a525ccf19c0aa4c4,24,57),(0x4fb42729b749cb3e54c8,25,25),(0x55aec3f61e5cfdeab4a8,25,29),(0x58034c5e6ee958090e82,25,52),(0x2537aa48f2ce4ef3918cc,25,58),(0x13602b2a3926e37549e18,29,45),(0x54f88a3a14ec7589de8d4,29,52),(0x26bded936ae2a84663a46,29,53),(0x5cb0aacf29d77a33a9f5c,29,60),(0x5ee04779dabc184647130,31,35),(0x6de25d32e530b7502c364,32,36),(0x2c1172d85c5ee06a0fcf6,32,45),(0x559f6463c8d7f836a2652,32,54),(0xb1b3a048555696af53a12,32,59),(0xcf41f636f8bab97492778,33,34),(0x1d42cf938e8edf5aa8e976,34,43),(0x15148199815a74290ba92e,34,52),(0xe84e4462c5fb4d92d1e6e,34,60),(0x1bf94d3879fa7e6e97993c,35,54),(0x3cd69da5133788251bfae6,35,56),(0x18933f67fe55c2dd9348,36,38),(0x1b8b46dd2419d4f822ed2e,36,46),(0x3ff8a3f0bc581070d629d4,36,52),(0x159c5da65a81c996d19e7,38,57),(0x8ae32bf0f9c048a06e9a,38,59),(0x636413c9d76bfe705954,39,43),(0x14c402695a151602aba8d,39,52),(0x18f2a7271e62c2d098d3,39,58),(0x9c5a5e1c3caba1e8f67,40,47),(0xc6248d564e5aee35607c,40,50),(0x3ddd1a886e5f4a4c4fb1,40,60),(0x3cf4e004bee3ff2f1edb,42,54),(0x4e07238c8204f917b3a0,42,58),(0xc409dc713e0f8d1ae87e5,43,45),(0x16df3de5fa05327718abe2,44,52),(0xcb72753ac028e612dc50d,45,45),(0xf5aee5e2a857181f0b262,46,49),(0xb904e93de45c3ef3cf05,46,53),(0x418a10b8748be635663f9,46,57),(0x1ca52174e09f07158c0de,47,56),(0x89532f86331def9fb2ffd,47,59),(0x1d6d746847ef434cffead2,48,48),(0x909228938852a24fd021d,48,59),(0x8a0c25310e39a3344192c,49,49),(0xc34679937a6c9adc26dc0,49,50),(0x521220bc4151bc1ce610c,49,53),(0xdeb01c28f912278c6cdcf,50,50),(0x565734f7b9e60ca1542f4,52,53),(0x7e0941ebbb1257688e4d5,52,57),(0x18a953eba7619e3c15f01,54,54),(0x900f88c0f380baa5daa2b,57,57),(0x2c735408e8c4138954b4b,59,59),(0xb7d28d69008fe784ddb85,60,60)]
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
theorem conclusion : AffineWireTree.Solves t4220 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4220

namespace W113Vega13.C00.N4222
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4222
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4222.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xb7ff59a5559f7c7be,0x110010002111,[.raw 2 0x35f7fd5 6 0x13102013702]⟩,⟨2,0x34c968960cc66066e,0x110010001112,[.raw 2 0x35f7f57 6 0x13102013302]⟩,⟨2,0x22552c65bac300ee6,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x9bd70d377d8d9b84a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x71fd39cf8b69619e,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13702013102]⟩,⟨2,0x8a8c4a787845dcb42,0x120101010001,[.raw 2 0x37dddfd 12 0x12f02013a01370132022308]⟩,⟨2,0x1bff0f2578290a994,0x110101011002,[.raw 2 0x35ddd7f 8 0x12f020304013902]⟩,⟨2,0x2b854e8677c00804a,0x110210001110,[.raw 2 0x35f7f57 6 0x13802013302]⟩,⟨2,0x19f070f85bb42198a,0x110101211000,[.raw 2 0x35ddd7f 29 0x4b3a7d37643532304b2f322b0129022802270196230a2001c817013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4222.length) := [(0x1749bd07851b1af958,11,29),(0x292dbb0a1ddd9bffc,12,22),(0x1b375be80f77ccf598,13,36),(0x797022eba44518650,13,49),(0x28c3817acd039c7a,14,39),(0x31be5a9243abc783c,14,45),(0xf2731d33ece9872c,14,55),(0x92805d14dc08972c,16,47),(0x7470d6e7821f18304,16,54),(0x83854da3d4e90bdca,16,57),(0xac0f60ad90ac2c7c,17,45),(0x2e610f3411a7ef630,18,29),(0x2ecc776971d3e82ecc,18,35),(0x68268303d64911c76,18,46),(0x13881cf4d67729a766,18,47),(0x7d86a2f5c60901308,18,50),(0x341f6672b5cd27542,18,52),(0x463d5f98ebe9920f8,18,58),(0xbcf03eca1f9bcc21a,20,47),(0xc093d9cb7df94558a,21,58),(0x52aa9a73517a189a8,22,35),(0xc76848b7d9ef445a8,22,49),(0x28231d753142717fe,22,58),(0x250fd3d957c7efbf0,23,24),(0x74a2b8d901bf83b52,23,53),(0x8b46a5077a3de3ec,24,25),(0x1c13c84bcbb7f9b0ac,24,36),(0x14ebe6e0e913d2e1d6,24,44),(0x46e1262e4bfee79d0,25,25),(0x3fddcbd3bd2caa244,25,29),(0x3dc1f973d1c80a6e8,25,47),(0x18194cb4e004fb702c,25,48),(0x9308a4b7ddb1f8494,25,49),(0x118861e2650d99ade,25,50),(0x8583718dd652127e2,25,52),(0x9c50a1f370183a2e,25,53),(0x97485dd414603295c,26,53),(0x72245e52461d52044,29,35),(0x8df6f72435467a46,29,43),(0x3739071523afec77a,29,44),(0x4856e47f5550a49e,29,53),(0xfbfd61edf661ec9e0,29,58),(0xe5eaae8dcc7a3cd94,31,35),(0x5472afb9024743b7e,31,53),(0x107c69fef750efda16,31,58),(0x889d4343145d3afc,32,43),(0x133c9df2140363109a,33,58),(0x37cf21faa1bcd99a46,34,43),(0x8056c0f987a49a2a,34,47),(0x2feb15192118d6c18,35,42),(0x3622f2a8765a9a5cb2,35,45),(0x1a3632c1935b5000e,35,48),(0xc636c998c3a5ba040,35,54),(0x1aed940576c47d488a,35,57),(0xfd3ed082344c9d98,36,38),(0x2d788b73a004904b1c,36,52),(0x13ba790d2a7711d2e,38,45),(0x4f681042a4ada9f9f,38,55),(0x19f56f21319e8695b,39,43),(0x1e55fdd85ead34c36,39,45),(0x180b4c4b54c4a554a,39,46),(0x2a93b6fa33ba9442d,39,50),(0x7d2c4481fd9c28d0,39,52),(0xa9f1d05250e5f7f4,40,47),(0xfdfa8d8a1ea0ee14,40,50),(0x7b00d3fe83e9be9b,40,52),(0x22d995b1f3876e73,42,58),(0xdd8bd49e33f8af114,43,43),(0x9a0bb0c9dfbbcace,43,45),(0x1ff7a28fc0c87d6522,43,48),(0x272f7e4c74b42b7268,43,53),(0x1828cd9004df6c8da6,43,54),(0xdf86fcd9058a06f3c,44,50),(0x246f9a9c9cec36c4b0,44,52),(0x610579c9cf0eca64df,47,53),(0xa91776bc77b8d3026,47,56),(0x2de0d6be30e268c8c7,48,48),(0x2ab07221b09a7d61e9,49,50),(0x105fe1151bcf139c04,49,52),(0x1d93d947581147fd1b,49,53),(0xf4b98c32ed9e299ba,51,58),(0x182e147e8c3e50a958,53,57),(0x7ad4884a40e0e620b,57,58)]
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
theorem conclusion : AffineWireTree.Solves t4222 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4222

namespace W113Vega13.C00.N4226
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4226
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4226.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x116a85ece1c8ed1a4d8,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x115bae5730f02c2176c,0x20110101100,[.raw 2 0x3fd775f 8 0x13002013d020c04]⟩,⟨2,0x207c4405022ccb54c0e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x150f32f6a9516a50eac,0x110210001110,[.raw 2 0x35f7f57 6 0x13802013302]⟩,⟨2,0x5f4a5f6e7ceb7a3c1a,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13702013c02]⟩,⟨2,0xd2de2e8773b36e9096,0x110010001112,[.raw 2 0x35f7f57 6 0x13102013302]⟩,⟨2,0x1293095c626f8e4119e,0x121001010011,[.raw 2 0x377ddf5 8 0x13d020130020c04]⟩,⟨2,0x4918fb1dfd1a8dc960,0x1121001010011,[.raw 2 0x177ddf5 8 0x13d020c04013002]⟩,⟨2,0xecb3bda0d11119c334,0x110010002111,[.raw 2 0x35f7fd5 6 0x13102013702]⟩,⟨2,0x9e31e6f9854027180,0x110101010002,[.raw 2 0x35dddff 10 0x12f02013a0139013806]⟩,⟨2,0x12199078760ec63959e,0x110201010001,[.raw 2 0x35fddfd 10 0x12f0201390138013706]⟩,⟨2,0x11ce6e510bd225d83d6,0x110012000111,[.raw 2 0x35f7fd5 6 0x13c02013702]⟩,⟨2,0x4c4477b80ffadf187a,0x110101211000,[.raw 2 0x35ddd7f 12 0x1380137012f022308013902]⟩,⟨2,0x29b798c1a5e78e9142,0x1001210101110,[.raw 2 0x1f77757 10 0x1390138013706012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4226.length) := [(0x31f2d1cbb7604da5e98,13,49),(0x3b1fe2a0e60c87eada0,13,50),(0x52f5db2d926bc823150,14,45),(0x134583597e781f767a,14,50),(0x32eaa0428b3d5b2bd9e,14,56),(0x150c91c10318706cfd4,15,36),(0xa641ddec3119f8925e,15,58),(0x2c5bf6c26d37231f82,16,48),(0x2dc94220422e1dd6c86,16,54),(0x1e2a93b57de3463c030,18,35),(0x364e6af23454ff3f966,18,47),(0x2b3745305081c3bf6ae,18,52),(0x806bb34e3b1881f25e,18,59),(0x42c2af00dc84b5ec894,18,61),(0x4f419cd511639c9858,19,47),(0xf6d8ac1362b26ec536,19,48),(0x543739cb282cb9e738,21,57),(0x2133defc37243973ff4,22,36),(0x2fed2cd6be047676e2c,22,43),(0x14403cf7f7101563e66,23,53),(0x10cdc3fb1cb2e26dca8,24,25),(0x27adca2c05299fffe2,24,39),(0xb0fb96d65de3bd9f24,24,44),(0x356d0715dad5773651a,24,53),(0x366e9000f3ed6c02b38,24,58),(0x270d292b452aeb768,25,26),(0x276b3bb947f4b26c504,25,35),(0x1f9168a9c7e91101d3a,25,43),(0x18fd476b39ad6b49ac8,25,48),(0x42bbe545d0a791341ec,25,52),(0x19874df394a3bccae1e,25,60),(0x2550406a2b6654d9322,26,49),(0x30282bcf4d3bd4ab8c,27,29),(0x11f14fe4eaa9ebe8500,28,43),(0x722aec01cb541c7f94,29,29),(0x36c3db0b8e05d34fc70,29,43),(0x2d2c4d219c09624d1b4,29,44),(0x87f721c72b20e43460,29,47),(0x1ac2b39123e9a935a38,29,57),(0xa934d5aafa2ff8371a,30,43),(0x4021fa5709b732217e,30,48),(0x3939d932495f8644388,31,34),(0x3784fcf50d8b136a464,31,35),(0x7859941f9bd0631590,31,47),(0x30e707c3434ff7ec168,31,48),(0x3603dac94fa62efe77a,31,49),(0x196aad7bfd6bce3dbb4,32,36),(0x2efee82c8ff76f50724,32,45),(0x5042eeac664c1ed57ce,34,43),(0x4cc8e5c1e008e6cad0a,35,43),(0x4d1fea6cbe6ba1ae5ee,35,57),(0x9098c23b1934a763968,36,47),(0x1225448177ab84c9898,36,52),(0xd4f5ed69023e7d0548,36,53),(0x66f5f119ba33ab36d16,36,59),(0x1b41031f30057b1bc9,38,45),(0x6ff3ccfc54f75169b7,39,43),(0x3c80f0dd6980959cf8,39,50),(0x433edc7444bdb65015,39,52),(0x267277f176374c37d4,39,57),(0x63ed6c9e0e77b9c3f5,40,58),(0x315881807f3dca1840,42,57),(0x61356856b3c2e972a87,43,43),(0x33884617a3cceca606a,43,48),(0x6ece2ada7571173e5db,43,54),(0x204309155a6ee783c57,44,50),(0xf30b7071adbaf97e3ef,44,52),(0x520366c4bf5f4ec6a3c,45,59),(0x52af5596f4474dca4c3,47,53),(0xdcbfd5b59bc57609f0b,48,48),(0x2f0367aec491d9a31f6,48,57),(0x28b08aa1728543a778e,49,49),(0x42298a7beca52453dcc,49,60),(0x76aec46250c867a9241,52,56),(0x192f5d2e03ee571fb18,54,59),(0x56b971cd8b8a1077a4,55,59),(0xabf6135db4d5b79fc27,58,59),(0x381917b556b85224a3e,59,59)]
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
theorem conclusion : AffineWireTree.Solves t4226 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4226

namespace W113Vega13.C00.N4227
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4227
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4227.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xefa07bc432d99bc878668,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xfffd4e3fb505934175e20,0x1000120101100,[.raw 2 0x1fdf75f 19 0x13d020531052c0220021d02190218020d0a0f]⟩,⟨2,0x3d8baf4bf6f7fb0a002fe,0x1000210101100,[.raw 2 0x1ff775f 22 0x13d02012a01290128012701261421461d141a01af11]⟩,⟨2,0x36b734357e147190ada0c,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x13d021935012a0229012702a2231420441d0a1c1e1a0a0e01c315]⟩,⟨2,0x31c6454b9d9be3a9fdc10,0x110101011002,[.raw 2 0x35ddd7f 10 0x13a0138012f06013902]⟩,⟨2,0x7a69728e0942fe702b210,0x110201010001,[.raw 2 0x35fddfd 10 0x12f0201390138013706]⟩,⟨2,0x40269439ab626458e7046,0x110101010002,[.raw 2 0x35dddff 10 0x12f02013a0139013806]⟩,⟨2,0x6e8053407533888cd864,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013d02]⟩,⟨2,0x5d1a73c5b2fb78cdd3dc4,0x110101211000,[.raw 2 0x35ddd7f 12 0x1380137012f022308013902]⟩,⟨2,0x7f876089867ee163a9750,0x111021000011,[.raw 2 0x357dff5 21 0x12c020a3d053c05360535052f02190618020f1411]⟩,⟨2,0x3c82bd84f6a105578c9ce,0x110010001112,[.raw 2 0x35f7f57 6 0x13102013302]⟩,⟨2,0x45861ac4fb895c61dab40,0x1001010200111,[.raw 2 0x1f77fd5 12 0x1390201380137012f022308]⟩,⟨2,0x553049ffe1d37a08b23d4,0x1001010101112,[.raw 2 0x1f77757 10 0x13a0139013806012f02]⟩,⟨2,0xb39d3b34f8807eb2ea68,0x110100201110,[.raw 2 0x35dff57 23 0x12d022204053d053a0a2f052c0a2304190418020e0f11]⟩,⟨2,0x45b7a0e7f07ccbb6ec534,0x110012000111,[.raw 2 0x35f7fd5 6 0x13c02013702]⟩,⟨2,0x523f7d28a7e6d691d0696,0x1001012110001,[.raw 2 0x1f775fd 21 0x53d053a0a2f052c0a2304190418020e0f11012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4227.length) := [(0x37ba1f404ba098c32cabc,13,13),(0xab89637845625ea3a2804,13,14),(0x6e1f8709f7d7ea9aa6644,14,14),(0x495a378320719114f150,14,18),(0x282782fe8d2fbbe68c8a4,14,39),(0x85be911a91bb88ea7d932,14,49),(0x1e02c912cb137543d3e80a,14,53),(0x34327e811a636724953a2,15,53),(0x1fcc60b0ae53099f4ff22,15,58),(0x7ec744da4d70e1cd47266,15,61),(0x92036ef3b209888cace4,18,52),(0x2566654a72bcd9a5e46da,18,53),(0x973628aa977375e96a058,18,59),(0x3a3e74d3879d758def040,19,32),(0x5a11cfe4d6fdf9247773c,20,43),(0x1309df5fb0defdd8908f5a,20,61),(0x117f02982ffc2961312b8,21,25),(0xbf125cbc9a35dd3aafaa,21,43),(0x1bb364933f3c65d84a418,21,61),(0x7452e96110d2f80c113f6,22,49),(0x15d92864bdd602045cdf80,22,53),(0x2537326c41489f240e7da4,22,61),(0x482edd84c1e07697d82b4,23,29),(0x2c738ca5a6ce680444846,23,48),(0x163380f6df968375a3e28,24,25),(0x20364e9c3cfb5e5357b8c,24,39),(0xa3bf51b1877c987c402c,24,41),(0x1673a7669f100fd65d4d0,25,25),(0x3700c98ff940ff0983da0,25,26),(0x7cc6d3b4e37871a286498,25,57),(0xd34340d0d682725383fbc,26,26),(0x19064a33fde6ceadeaf418,26,35),(0xf050861ea71a8b551c39e,26,43),(0x2901bb326d306c325252c,27,29),(0x563ccf3d3f3a9528465e2,27,48),(0x2943757dcc5fa72ef63a4,28,29),(0x9cb19b9b987cff9e1d54,28,52),(0x3ec1cc53da5f97236698,29,29),(0x3ead00ff9a4c1b6673524,29,32),(0x5f6aefb55100046684dc,29,38),(0x274cb4b3c044ea522ac14,29,39),(0x243010321faef9c4620c,29,48),(0x17606ad99b7f512cb14456,29,55),(0x2b99488910a5c7a977f3e,30,52),(0x3c84d962396760301f6c,31,47),(0xf387a5cecc5ae665c6db4,32,43),(0x11fe3bebf1edc6df18df86,33,43),(0x10514138c5d7dd2711c1aa,33,49),(0xef8d10ff0fc720cdad654,33,53),(0x361f7da611f06b1900bae,34,38),(0x3dce4fa868d35b0003bf6,35,38),(0x96026f2ee648518581308,35,39),(0x182a45b5182e2bfe55cf0,35,41),(0x736869762be382e4a47e,38,43),(0x416401b95ce7532ea88a6,38,44),(0x3ed232a7fe3566dc1d486,38,53),(0x3bebd0dbec044b7cee5f7,38,58),(0xad209836716097a430dfe,38,61),(0x39eac494d7cb54279c166,39,43),(0x6f1ca67bdb376a923341,39,46),(0x14d7cfb5e0920fefabbb0,39,50),(0x435acb03f8b9dd62eb109,39,52),(0x119501bbce18af455dc43,39,59),(0x1a91997d88aac487cca,40,47),(0xe526bc909e7894f7f9e5,40,50),(0x2c1d71feec88881d144d1,40,53),(0x3d644ee243d1b5eaf4c3,40,58),(0x239fe4bcffbf614d6b1cf,41,43),(0x230d6d0d3b9bc1875ed5b,41,58),(0x15671dda06571ed1c735a,42,47),(0x1d1661fa5b54271050e62,42,48),(0x1081618fc988a54bbc055,42,52),(0x1c296e921fad704b6c826,42,57),(0x186591991cae89611b63,42,60),(0x658c5dfb259b8a143094e,43,54),(0x115d7ef8fa564d6c251179,48,48)]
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
theorem conclusion : AffineWireTree.Solves t4227 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4227

namespace W113Vega13.C00.N4228
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4228
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4228.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0xe47bbc989bc11d92854fe,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x70aabbe62294c08f1fbb556,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x281b6a55208c8d05556c6e6,0x100100211100,[.raw 2 0x37dfd5f 23 0x12b020a3c053b053505300f2c0a24041906150a0c1413]⟩,⟨2,0xb27c191db3a51792c9d156,0x1002100111000,[.raw 2 0x1fdf57f 8 0x13c02012c020204]⟩,⟨2,0x53d17bea188870aeae53d5a,0x1001100112000,[.raw 2 0x1f5f5ff 8 0x13c020131020604]⟩,⟨2,0x86caac70cb1845df3f3618a,0x100100121100,[.raw 2 0x37df75f 21 0x12b02053c053405320530052f0419020e040d0f11]⟩,⟨2,0x30ee3b750222921e09d74da,0x1001100211000,[.raw 2 0x1f5fd7f 25 0x13c0219310530052f052d052b012a0a2308200c19020e1e15]⟩,⟨2,0x777fac87e330b423adf17ec,0x10110201100,[.raw 2 0x3dd7f5f 19 0x13002053c0535052b0a2302190413040e0f0f]⟩,⟨2,0x3f4afd53d7b521e2bd193dc,0x110201001110,[.raw 2 0x35fdf57 23 0x12d020f3c0f390a31142f052c05250a24041906181413]⟩,⟨2,0x180a096fc85c23ad196dda4,0x112011000011,[.raw 2 0x35f5ff5 8 0x12c02013c020204]⟩,⟨2,0x17b11e357ede21dbee5cb6a,0x110010001112,[.raw 2 0x35f7f57 6 0x13102013302]⟩,⟨2,0x13956ff1e7e2ef361dd5dfa,0x1001210110001,[.raw 2 0x1f775fd 23 0xf3c0f390a31142f052c05250a24041906181413012d02]⟩,⟨2,0x29a6cecb0993e4771ae55b0,0x110210001110,[.raw 2 0x35f7f57 6 0x13802013302]⟩,⟨2,0xcd87329c4ee29a4524d850,0x110201000111,[.raw 2 0x35fdfd5 12 0x139012f012d06013c020704]⟩,⟨2,0x4dd557612da43e99f1dd79e,0x110010002111,[.raw 2 0x35f7fd5 6 0x13102013702]⟩,⟨2,0x22e839c061e75344db6baa,0x110101020001,[.raw 2 0x35ddffd 23 0x12f020a3c053805340531052b0a2304190218040e0a13]⟩,⟨2,0x4b1bbc8a7ddfb686f83e652,0x120101010001,[.raw 2 0x37dddfd 23 0x12f020f3c0a380534053205301e2302190214060e1413]⟩,⟨2,0x1b0e90a9df757111cdc0856,0x1121001010011,[.raw 2 0x177ddf5 21 0xa3c05360535052f0a23021d060e020d0f11013002]⟩,⟨2,0x1021b10479a31f6bd3c2896,0x1101001210011,[.raw 2 0x177ddf5 19 0x53c0535052b0a2302190413040e0f0f013002]⟩,⟨2,0x20a7611a483fb8df069ab46,0x1001201110001,[.raw 2 0x1f7d5fd 6 0x13302013802]⟩,⟨2,0x85b2204ec9305f66bf926a,0x1001010100112,[.raw 2 0x1f777d7 10 0x1390201370131012f06]⟩,⟨2,0x1241acc4ca96c57e74d7f76,0x1011011200011,[.raw 2 0x1d75ff5 23 0xa3c053b053505300f2c0a24041906150a0c1413012b02]⟩,⟨2,0x24bfda887566aa83c69ecce,0x110011002111,[.raw 2 0x35f5fd5 8 0x131020604013c02]⟩,⟨2,0xc197438709b02ffc9729a8,0x112011000111,[.raw 2 0x35f5fd5 8 0x12c020204013c02]⟩,⟨2,0x18f8d8efee9367a8011d02a,0x110100211000,[.raw 2 0x35dfd7f 14 0x13c0138012f0223080139020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4228.length) := [(0x128633bf152a1bc47afa576,12,40),(0x405621c052ad6f5d9f31db4,13,14),(0x4a8500617c8f8f3c89623d0,13,31),(0xbf7e8e51829853eed0c228,13,44),(0x5fd5e599012cbf27b404826,13,49),(0x42bc6f6c43990f36afb5df4,14,18),(0x1c7c5f4762829c89b5c3076,14,39),(0x2543fdeaf1e2c49f13c6a,14,40),(0x1a0adb0314091a2daf8e709e,15,49),(0x1ecff7da657660a0256ef6a,15,53),(0xd1dfb8b39415355f25c54,16,22),(0x24451a2d4d1d6452bf64910,16,26),(0x1d3b539e6cfd4d6c575db68,16,33),(0x4766aaefb0ac593dc9a8f6,16,54),(0x1603513c55a2c8184cc57fc6,17,43),(0x324f2034e70352523b5cd96,18,46),(0x4cae5c5792f46b142630df0,18,54),(0x1dda453720cdaf39168760c,19,29),(0xb72b6256af239a544cd590e,19,43),(0x48b8e576a71e22d8861668,21,31),(0x988397c5dcc37ccfde27b92,22,57),(0x1e316ef39e494e7771cd091c,23,35),(0x91234878c9b2d16fc4231c,24,25),(0x1212196591e34278626226d8,24,35),(0x4dfbf8961f1aa44c873548,24,40),(0x258514c840eba235ffa556,24,58),(0x2f256b6778f7125298398e8,25,26),(0x13bdc78df33927237e1e048,25,27),(0x1764d220b95cfefd845fdc0,25,40),(0x70410b361f194a633c444e,25,41),(0x32b6701378a346ad1453b5c,26,49),(0x17efd1ca30530a7dda18450,27,35),(0x3e91fa5815350938dca8dfa,28,47),(0x25765c3b1591e9fbaf4aa6,29,42),(0x1147e74c677c14d510b5e338,30,52),(0x395702dbbc5143045ced330,31,32),(0x8ff251a851cf6b05d4830bc,31,35),(0x61d357fcf604edc3bca1ce6,31,53),(0x672f594bdcfdbf3332c2098,32,43),(0x16e3433d11aed3f5b48d984e,33,49),(0x1e92f447abc5549b4f71d02,33,53),(0x4dda90f12bc0390892d452,35,38),(0x209c2a965a5060bc1abcd54,35,39),(0xceada37ad9bdab0249ffb8,35,42),(0x8419d79e5077410cb633d8,36,38),(0xa049b2820665c8bd2c50e0,38,44),(0x1041b33862e5d9eabe13629,38,47),(0x5f2651ef95150c294a31227,38,60),(0x47b5d4858105193769036a,39,43),(0x129a1917457d10439f283a6,39,47),(0x1fdb1144c0bb3f56e3f35f2,39,48),(0xbc8a665ca5fba03b43e95,39,52),(0x9c7db22e4f2d68dcbebdbc,39,54),(0x3e1dfb25c50ed936af22d02,40,47),(0x2f42f5026e639d80489f2a8,40,50),(0x72822601b432aa5fb87542,40,52),(0xabbf542ae49f742daf8209,40,60),(0xa9dc4249cad1e90027d73b,41,47),(0x1652aa8a45e0d5e7b0f63b,41,49),(0x266a757fd77272e7b9ea6c6,41,52),(0x3135ddb253a52d45f09904,41,53),(0x1e95d5b673e11fc14848779,42,43),(0x442e6f2c99424d1e60023e,42,47),(0x94b10657a0a4a38083fc1d,42,49),(0x130a56c17934e2b0cf57026,42,52),(0x161e7c7aca2d30ae0fab331,42,57),(0x43e7b8ad86c49165276af7c5,48,48)]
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
theorem conclusion : AffineWireTree.Solves t4228 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4228

namespace W113Vega13.C00.N4229
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4229
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4229.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xcd5559f4a5fb29cdd98c,0x10120101100,[.raw 2 0x3ddf75f 10 0x13002013b020c020b06]⟩,⟨2,0x7e7bb184beccab9e436c,0x100100121100,[.raw 2 0x37df75f 10 0x12b02013b020c020a06]⟩,⟨2,0x7ccada8efa467da4cf32,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xa50f2b3b081b7016cd10,0x110010002111,[.raw 2 0x35f7fd5 6 0x13102013702]⟩,⟨2,0x5254c3df67204c2a1d26,0x110201010001,[.raw 2 0x35fddfd 10 0x12f0201390138013706]⟩,⟨2,0x371ab34d167a9b29f9fa,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d02013b0222020c06]⟩,⟨2,0x2028892ca85f969180d6,0x110101211000,[.raw 2 0x35ddd7f 12 0x1380137012f022308013902]⟩,⟨2,0xfaaad3ff46a3e2dd4d2,0x111021000011,[.raw 2 0x357dff5 12 0x12c02013b0130012b040c08]⟩,⟨2,0x4d70dbc57413bb44e26c,0x110010001112,[.raw 2 0x35f7f57 6 0x13102013302]⟩,⟨2,0x476df8180384374bff4,0x1001101210001,[.raw 2 0x1f5ddfd 8 0x133020138022304]⟩,⟨2,0xbd359302c78516008ee,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13702013102]⟩,⟨2,0x684515d52183235462c,0x110210001110,[.raw 2 0x35f7f57 6 0x13802013302]⟩,⟨2,0x1c0fc5327c21193723d4,0x1101021010011,[.raw 2 0x177ddf5 10 0x13b020c020b06013002]⟩,⟨2,0x2ad62b6d00cca1889cd0,0x1001210101110,[.raw 2 0x1f77757 10 0x1390138013706012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4229.length) := [(0x2a1334d1489cc03d455e4,12,13),(0x2cf64b3ac5dbd24d3dbfc,12,53),(0x4c6ec15e95a475c17e8a,13,49),(0x15796fba3b4ab362713dc,13,59),(0xc71d0ec3e147ed68178,14,18),(0xd59bc1a684bfc17313e4,14,34),(0x12ee9dbfd36d85441e52,14,39),(0x1a9b0a07b66398fcf35a4,14,49),(0x775298d378b5610f344c,14,53),(0xd9a7bb35a5abcc76aa76,14,54),(0x54887e8a16f88cf4465c,14,56),(0x23f21df1b3ac63405d4c,15,59),(0x8dd35f7dd2e31ec491a0,16,54),(0x3df148f5520942ddbaca0,18,35),(0x54529b057521816fe00,18,43),(0x2c689e46abfb1a5c692b6,18,47),(0xc32d412aca4f43489c3e,18,52),(0x294e1938b4e90f600a38,19,49),(0x1b59254fd63bcd0d3946,20,57),(0x1431d7b78b340e3389f0,20,59),(0x1b72962426af45cf2976,21,56),(0x4ca8258466efcd806f8e,21,57),(0x42feebc86fb5b71bd474,21,59),(0x11a9a748e45d89dd10c08,22,36),(0x3ff38d9d0137a9c21998,22,43),(0xe474f06c97339ac657e8,22,56),(0x1646f6a318d31f7a39e,22,59),(0x22a39ff2e8ebb58e75aa0,24,34),(0x22dcdb767fdab3daedba,24,39),(0xaeaa9527292dff5f6ce,24,55),(0xc325b07eb98a40a6c5b0,24,58),(0x93f0d8fcbafd08e222a8,25,54),(0x102cd1c15a92f030b7916,25,59),(0x151af99a84c96526e8efc,26,43),(0xc6afd9f8e2f667b3c33a,26,49),(0x37edc2e10dbe915194fc,27,34),(0xd3c283183e6d770868a8,29,36),(0x2da1183945fcbe79f34,29,42),(0x3f9bdc2123fe44b13552,29,47),(0x162b4c4a7a4762bcdde6,29,48),(0x27a65fcbca8015dfb52,29,56),(0x15366ed42c48ffe12294,29,57),(0x125663b406ce24c7bc2c8,31,34),(0x19cbe3704b344e02b72b0,32,36),(0x5e62033e59adfadfb58e,33,49),(0x16134375dabd9734ca94,34,42),(0x187d424628f1d2118a086,34,57),(0x99a2d7c5fd9dbddb3c82,35,54),(0x466d4d2d674d98841cc1e,35,59),(0x961fa0c66cddf0ba88b72,36,48),(0x11c75f1b23ff32b565c5,38,45),(0x2b71610d9f66b368f442,38,55),(0xf9a33aa8b2035998870,38,58),(0x6744eb7738f82b63528,38,59),(0x16c9af76797316bdb128,39,43),(0x12a1c13a6406959bd557,39,45),(0x3232864e47af8a8fcf9,39,46),(0xf8a7111781d1a12abf1,39,50),(0x8435fa008265b71d511,39,52),(0x35b7600d64667ce96ba1,40,50),(0x97499c0e0114c1114b3,41,45),(0x4ecfd02b68d753d9801,41,59),(0x22457e0aab63111d3fd4,42,45),(0x1e585b550fc8365037075,43,43),(0x2df9322f82e0d6eed9e75,43,45),(0x94876df1e1e9adcd6fcd,43,54),(0x36668fb7878fd3e7c6aa,43,58),(0x25d51bcfddc2ca936b393,44,45),(0xce262c876898756f5cb5,44,52),(0x354525d923b8a9527dadb,46,56),(0x1f3e48860b59e6a8f1afc,48,48),(0x14cbde4c092fc3ce7b12b,48,51),(0x2d6d9c9c8e3b03d96343c,48,59),(0x145d95a24adbc44bf287a,49,53),(0x4028cdaa69e583b678f36,52,56),(0xd651aef7501124c60b9d,54,57),(0x2c547354cbfdd5133975b,56,58),(0xb8717a0a306e09a19509,57,57)]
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
theorem conclusion : AffineWireTree.Solves t4229 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4229

namespace W113Vega13.C00.N4230
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4230
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4230.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x59fba,0x10110201100,[.raw 2 0x3dd7f5f 10 0x130020138020b020106]⟩,⟨2,0x4bd27,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,3785,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x32f51,0x110010002111,[.raw 2 0x35f7fd5 6 0x13102013702]⟩,⟨2,87577,0x110102001110,[.raw 2 0x35dff57 8 0x12d020138020704]⟩,⟨2,20781,0x110110201110,[.raw 2 0x35d7f57 25 0x1e310530052c232b01290c1e021d02190c1404104615013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4230.length) := [(8415,0,0),(18833,0,1),(17542,0,2),(16786,0,3),(17541,0,4),(17843,0,5),(18030,0,6),(18203,0,7),(16461,0,8),(17173,0,9),(15579,0,10),(17512,0,11),(16825,0,12),(8523,1,1),(17872,1,2),(17002,1,3),(16343,1,4),(17607,1,5),(16585,1,6),(15789,1,7),(18359,1,8),(17731,1,9),(17404,1,10),(17755,1,11),(17723,1,12),(0x2db1aa,1,49),(8941,2,2),(17124,2,3),(16838,2,4),(17756,2,5),(17180,2,6),(17249,2,7),(17423,2,8),(17752,2,9),(16534,2,10),(17560,2,11),(17081,2,12),(8933,3,3),(17807,3,4),(17119,3,5),(17432,3,6),(17907,3,7),(16976,3,8),(17332,3,9),(17780,3,10),(17144,3,11),(17345,3,12),(0xb8da3,3,14),(0x1c903a,3,35),(0x6dd6c,3,45),(0x1a3893,3,56),(8884,4,4),(16892,4,5),(17201,4,6),(17035,4,7),(17518,4,8),(17127,4,9),(18527,4,10),(17135,4,11),(17879,4,12),(8851,5,5),(17107,5,6),(16864,5,7),(17549,5,8),(17407,5,9),(16815,5,10),(17571,5,11),(17488,5,12),(8512,6,6),(16504,6,7),(17954,6,8),(17401,6,9),(18183,6,10),(17390,6,11),(17724,6,12),(8118,7,7),(18372,7,8),(17767,7,9),(19083,7,10),(17203,7,11),(17844,7,12),(8409,8,8),(17228,8,9),(16477,8,10),(17331,8,11),(16682,8,12),(9425,9,9),(16395,9,10),(17445,9,11),(15991,9,12),(9099,10,10),(16815,10,11),(17285,10,12),(8776,11,11),(17247,11,12),(0x60539,11,54),(9099,12,12),(0xc5dc7,12,43),(0x16115f,12,48),(0x1d28bd,12,54),(0x22dfb,13,34),(18151,13,54),(0x78036,13,55),(2267,14,39),(0x56a49,14,49),(99635,14,54),(0x7459e,16,45),(64010,16,56),(0x86519,18,43),(0x320af,18,56),(0x73b53,20,24),(0x1b218,20,48),(10053,20,52),(0xdf1c0,24,34),(0x982d5,24,35),(19632,24,39),(0x81865,24,45),(0x2a879,24,50),(0xfe7a1,24,53),(0x4df6d,24,56),(0x3c7d2,25,34),(0x32ae7,25,44),(0x2637e,25,54),(18627,29,29),(0x97b5d,29,34),(0x768f1,29,36),(0x23216,29,43),(0xf1b70,29,45),(0x117375,29,49),(0x439f4,29,56),(0xdd9c6,34,43),(0x7415b,34,45),(0x6580a,34,52),(0xa6450,34,54),(0x70da0d,35,36),(22309,35,39),(0x2e4b0b,35,49),(0x45eb9f,36,43),(0xe3066,36,45),(0x365240,36,50),(0x3f876,36,52),(0x12364a,36,53),(83585,39,43),(0x1aec5,39,45),(53868,39,49),(66075,39,50),(51607,39,52),(0x2cf2d,39,56),(102,40,45),(0x22ea2,43,45),(55937,43,50),(60646,43,54),(0x4f750,43,55),(0xa3013,44,50),(66613,45,48),(0x7f593,45,49),(0x18ffb4,47,48),(0x1c5cb3,47,50),(0x176323,47,55),(0xfd9bf,48,48),(0xb609f,48,50),(0xf0bd4,48,53),(80953,49,49),(0x139c3a,49,50),(0x150446,49,53),(0x101db4,49,54),(0x8930e,49,56),(0x19b15,50,53),(0x565f6,52,55),(0x20f8d5,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(71798,![2,2,2,-2,-2,2,-1,-1,1,2,-4,1,-2]),(283,![20,22,21,-16,-23,16,-6,-15,7,23,-40,12,-16]),(402,![34,-32,3,6,-16,-5,-23,-40,29,11,29,3,15]),(1715,![11,13,0,-12,-1,12,2,-13,-4,-40,-9,5,33]),(1430,![19,-16,-5,31,25,2,-3,-10,-40,18,-24,7,16]),(4027,![28,5,-40,-34,29,-23,36,-23,2,2,1,9,-25])]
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
theorem conclusion : AffineWireTree.Solves t4230 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4230

namespace W113Vega13.C00.N4232
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4232
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4232.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,98625,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x4efc9,0x120101010001,[.raw 2 0x37dddfd 8 0x12f020137020904]⟩,⟨2,17688,0x100100121100,[.raw 2 0x37df75f 25 0x12b020537053605340532052f021d04190218020d0a0c0f15]⟩,⟨2,97068,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,76460,0x100100211100,[.raw 2 0x37dfd5f 28 0x12b0264374b3619354b33322f012a04273224141d3219281601c817]⟩,⟨2,17195,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x3a389,0x110010001112,[.raw 2 0x35f7f57 6 0x13102013302]⟩,⟨2,19361,0x1010010201110,[.raw 2 0x1df7f57 27 0x1370214360f330530052d1e2b041d021b06190216041302122317]⟩,⟨2,0x1b3f1,0x110010201110,[.raw 2 0x35f7f57 10 0x137012c012b06013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4232.length) := [(9730,0,0),(19769,0,1),(20103,0,2),(19874,0,3),(19582,0,4),(20128,0,5),(20067,0,6),(19969,0,7),(20544,0,8),(20378,0,9),(20201,0,10),(19817,0,11),(20101,0,12),(0x104edb,0,55),(9635,1,1),(20026,1,2),(20505,1,3),(20067,1,4),(19495,1,5),(20168,1,6),(20296,1,7),(20235,1,8),(20351,1,9),(20154,1,10),(19776,1,11),(20158,1,12),(9754,2,2),(19568,2,3),(20377,2,4),(19989,2,5),(20065,2,6),(19954,2,7),(20589,2,8),(19593,2,9),(20111,2,10),(19753,2,11),(19958,2,12),(95769,2,25),(95237,2,39),(9463,3,3),(19995,3,4),(20403,3,5),(20024,3,6),(19427,3,7),(21018,3,8),(19534,3,9),(20199,3,10),(19875,3,11),(0x6af5f1,3,12),(0x9cf41,3,14),(0x11ff52,3,24),(0x7d758,3,35),(0x3a685a,3,52),(0x644965,3,54),(9674,4,4),(20377,4,5),(19978,4,6),(19935,4,7),(20009,4,8),(20481,4,9),(20043,4,10),(20091,4,11),(20045,4,12),(9733,5,5),(20108,5,6),(20120,5,7),(20065,5,8),(20058,5,9),(20020,5,10),(19946,5,11),(20258,5,12),(9988,6,6),(20051,6,7),(19852,6,8),(19998,6,9),(19984,6,10),(20062,6,11),(19887,6,12),(9621,7,7),(20575,7,8),(19691,7,9),(20092,7,10),(20294,7,11),(20864,7,12),(9150,8,8),(20289,8,9),(19572,8,10),(20450,8,11),(19413,8,12),(9684,9,9),(20023,9,10),(20043,9,11),(20161,9,12),(9945,10,10),(20150,10,11),(19906,10,12),(9829,11,11),(19692,11,12),(9319,12,12),(0x24372,12,18),(0x3c5fe,12,29),(0x28a1e,13,29),(0xb8e5a,13,36),(70899,13,51),(36606,14,34),(0x83019,14,45),(0x5327a,14,49),(1284,18,24),(0xae78c,18,43),(21078,18,52),(0x23bd2,18,53),(0x6ae90,18,55),(0x3df09,22,55),(0x322e0,24,25),(0x1271b5,24,34),(0x1335d7,24,36),(0x7fc5a,24,45),(0x303de,24,48),(0x2b3ed,24,53),(0x2dcdf,24,54),(31391,25,25),(0x2fec5,25,35),(0x7cf7f,25,47),(99125,25,48),(0x1ef7f,25,50),(0x66d3d,25,51),(0x2c370,25,52),(0x1eeca,28,43),(0x81667,29,36),(89975,29,43),(0x56409,29,45),(0x2f3da,29,53),(0x47b95,29,54),(0x1f3664,34,45),(0x26b0eb,35,36),(0x270064,35,49),(0xe9126,36,43),(0x40382b,36,52),(0x15423a,36,54),(0x147b86,36,55),(13891,39,45),(6583,39,48),(18898,39,50),(14352,39,51),(22209,39,52),(0x190b7d,43,45),(0x80fc4,43,46),(0xaebfa,43,47),(0x1c60f,43,48),(0xb3748,43,50),(0xb65a1,43,53),(0x61524,43,54),(0xbd1b6,44,52),(0x4fb84,45,54),(0x17f8b2,45,55),(0x5bd0b,47,53),(64098,48,54),(0x7e755,49,49),(0x654e9,49,50),(0x9a151,49,52),(0x2667d,49,55),(0x135c61,50,54),(0x331bc,50,55),(0xfc598,51,54),(0xb4330,52,54),(0x68308,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(849,![26,-20,-3,22,34,-37,6,-11,-11,-14,-6,15,40]),(68369,![1,-3,-2,1,-2,4,0,0,-2,-3,2,-2,2]),(292,![3,-27,-35,1,35,-19,4,34,25,-11,8,-36,-40]),(46733,![1,0,1,3,0,0,0,2,-4,1,-1,0,-2]),(114,![7,-4,14,31,-2,-2,-3,23,-40,14,-9,4,-24]),(415,![33,40,-16,-20,23,18,-8,-6,-22,-36,-11,9,-19])]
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
theorem conclusion : AffineWireTree.Solves t4232 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4232

namespace W113Vega13.C00.N4236
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4236
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4236.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x123c3af3,0x100100121100,[.raw 2 0x37df75f 25 0x12b02053a0538053605340a32052f0a2206190218020d0f15]⟩,⟨2,0x64f51ce,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x122bae93,0x110020001111,[.raw 2 0x35fff55 19 0x13102053a0538053705300525061904180f0f]⟩,⟨2,0x4a7f40d,0x110010001112,[.raw 2 0x35f7f57 6 0x13102013302]⟩,⟨2,0x5e628f,0x10210101100,[.raw 2 0x3df775f 10 0x130020137020c020106]⟩,⟨2,0x946196a,0x101201010001,[.raw 2 0x377ddfd 25 0x13702053a0539053805340530142404190616041406102315]⟩,⟨2,0x2971ea7,0x101201010011,[.raw 2 0x377ddf5 10 0x1370201040130020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4236.length) := [(0xdc648,0,0),(0x1b8b72,0,1),(0x1b8b18,0,2),(0x1b8c8f,0,3),(0x1b8c06,0,4),(0x1b894d,0,5),(0x1b8b99,0,6),(0x1b8b59,0,7),(0x1b8a4c,0,8),(0x1b8c36,0,9),(0x1b8b4d,0,10),(0x1b8cdc,0,11),(0x1b8b67,0,12),(0xdc719,1,1),(0x1b8c76,1,2),(0x1b8f49,1,3),(0x1b8c84,1,4),(0x1b8853,1,5),(0x1b8a0d,1,6),(0x1b8c5d,1,7),(0x1b893a,1,8),(0x1b87de,1,9),(0x1b8a3f,1,10),(0x1b8ffc,1,11),(0x1b8cab,1,12),(0xb5c43fb2,1,35),(0x5c8596d1,1,47),(0x53fe3fb5,1,50),(0xdc3d5,2,2),(0x1b8ceb,2,3),(0x1b8ebf,2,4),(0x1b8a53,2,5),(0x1b8d3e,2,6),(0x1b8c43,2,7),(0x1b8a9b,2,8),(0x1b86de,2,9),(0x1b8c8f,2,10),(0x1b8b63,2,11),(0x1b8d4f,2,12),(0xdc3b7,3,3),(0x1b88e8,3,4),(0x1b8c9c,3,5),(0x1b8ac3,3,6),(0x1b8d6c,3,7),(0x1b8c64,3,8),(0x1b88e5,3,9),(0x1b8a30,3,10),(0x1b8ada,3,11),(0x1b8c1e,3,12),(0x7428b8dc,3,24),(0x1a1fbdf8,3,25),(0x12c0168c4,3,35),(0xd330a223,3,47),(0x2313f88c,3,49),(0x8a56fb3a,3,54),(0x8f0074d3,3,58),(0xdc447,4,4),(0x1b8d07,4,5),(0x1b8997,4,6),(0x1b8b5f,4,7),(0x1b8be3,4,8),(0x1b8d7c,4,9),(0x1b8960,4,10),(0x1b8c09,4,11),(0x1b8b85,4,12),(0xdc6c5,5,5),(0x1b8bfc,5,6),(0x1b89f0,5,7),(0x1b8c1f,5,8),(0x1b8c6b,5,9),(0x1b8c4c,5,10),(0x1b8975,5,11),(0x1b8b4a,5,12),(0xdc550,6,6),(0x1b8a78,6,7),(0x1b8c30,6,8),(0x1b8eb9,6,9),(0x1b8b5d,6,10),(0x1b8b2a,6,11),(0x1b8a06,6,12),(0xdc625,7,7),(0x1b8aa3,7,8),(0x1b89d9,7,9),(0x1b8b44,7,10),(0x1b8d19,7,11),(0x1b8b12,7,12),(0xdc5e6,8,8),(0x1b8c96,8,9),(0x1b8c8e,8,10),(0x1b8a2c,8,11),(0x1b8a55,8,12),(0xdc752,9,9),(0x1b8d8b,9,10),(0x1b86f6,9,11),(0x1b8b11,9,12),(0xdc603,10,10),(0x1b89c2,10,11),(0x1b8962,10,12),(0xdc737,11,11),(0x1b8df9,11,12),(0xdc5dd,12,12),(0x1beaf515,12,48),(0xd980772,13,36),(0x2a6544,20,25),(0x2019cdc,22,24),(0x20483a1d,22,25),(0x5d1ca24c,24,36),(0x5a682c,24,48),(0xde186b3,24,50),(0x5e42364,24,51),(0x11eee6a1,24,52),(0x1b3ea3f7,24,53),(0x244611b,25,25),(0x15bb78fc,25,29),(0x698b7752,25,36),(0x832c6f3,25,50),(0x851de52,25,51),(0x29dbed81,25,52),(0x1f25c199,25,55),(0x29d06953,25,56),(0x2bdeb08,26,34),(0x10f0ec92,29,36),(0xa832a14,29,50),(0x7f87ba8,29,55),(0x453ca014,34,36),(0x1520fd75,34,46),(0x13cb3e49c,34,47),(0x8b523d41,34,50),(0x2cbdc496,34,51),(0xb40aefae,34,52),(0x1e8b61f4,34,55),(0x81e4dee,35,36),(0x18d5b3e3,35,55),(0x359e51de,35,56),(0x29fe5fda,36,52),(0xba7ae83f,36,54),(0x1aa9c5b0,36,56),(0x8d8198e6,36,58),(0x3b9b2c4,39,50),(0x65d2d34,39,52),(0x9617532f,43,45),(0x41fcdd10,43,48),(0x375f0ee8,43,50),(0x37a2c843,44,50),(0x7da4e604,45,47),(0x292233f6,45,49),(0x4723247b,45,58),(0x1407bd0a,46,56),(0x2e648be9,47,55),(0x3e52440f,47,56),(0x3499f3a8,48,50),(0x128f9f81,48,52),(0x389b3f46,49,53),(0xa2a751e,49,56),(0x1110f773,50,55),(0x9a54c86f,50,56),(0x51f0562f,50,58),(0x78498dd,51,54),(0x458c99dc,51,56),(0xc0c106d,52,54),(0x42d71c90,52,55),(0x3490c992,52,56),(0x8170f43,53,54),(0x23c8641,53,55),(0xd8b3061,53,56),(0x3abc073a,53,58),(0x15df55e5,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1ec65,![9,30,17,3,5,-10,-16,-1,-16,-17,-26,40,17]),(0x4d1739,![31,2,-17,-3,-3,-40,14,-2,-8,15,18,13,-10]),(0xf4abe,![1,3,-32,-25,2,5,20,17,20,-28,26,-40,23]),(49458,![2,20,-8,34,7,-35,-1,23,-12,-40,9,20,1]),(0x154ef9,![35,32,3,-11,10,-21,-28,-15,-2,-19,-7,40,15]),(0xd2b56,![12,21,-33,-40,11,13,26,9,2,-23,-1,-22,3]),(0x12121b,![5,9,33,-40,-31,27,-15,-4,12,23,-20,-6,-2]),(0x202c56,![21,-14,-15,-10,11,-16,10,-8,-7,40,-9,2,-4])]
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
theorem conclusion : AffineWireTree.Solves t4236 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4236

namespace W113Vega13.C00.N4237
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4237
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4237.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xb7f0fdf1e4ce6cbabc,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x25797c587fe624cee4,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2c1f01958f750e7820,0x101201010011,[.raw 2 0x377ddf5 10 0x1370201040130020c04]⟩,⟨2,0x1c5e675a633f52c39c,0x10210101100,[.raw 2 0x3df775f 10 0x130020137020c020106]⟩,⟨2,0x3551ab83640836b9f8,0x10110201100,[.raw 2 0x3dd7f5f 12 0x1300201370223020c020108]⟩,⟨2,0x9f7273ec2fbcbd64,0x1010210101100,[.raw 2 0x1df775f 10 0x130020c040137020104]⟩,⟨2,0x70b0fc7f960d126918,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d02013a020c04]⟩,⟨2,0x24448dafd13af1bc78,0x101201010001,[.raw 2 0x377ddfd 21 0x13702053405300a2402190216021404100a0c1411]⟩,⟨2,0x6c741ab50f6e8d5050,0x110010001112,[.raw 2 0x35f7f57 6 0x13102013302]⟩,⟨2,0x6755fe2c7a3781004,0x100101110002,[.raw 2 0x37dd5ff 10 0x1370224022306013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4237.length) := [(0x71d0b35f40692ef0f0,2,16),(0x1de1cebad90189b530,2,20),(0x6dcf73cf885bb45c0d0,2,34),(0x312e1173be304b2c94,2,39),(0x36a4dd7110a33b60b8,6,29),(0x1166d249d5e1c4bcb50,12,24),(0x4fddd17cad4c2cffd4,12,40),(0xd9138656a24488dde8,13,50),(0x39fa75ed0781e4fe10,13,56),(0xbebf2b5bf58bc6094,13,58),(0xc4784c38abd4cf478,14,18),(0x24091b08b648675fef4,14,45),(0x727824d918d171b9fc,14,50),(0x2c4a7e581e762146e8,14,53),(0x4993fa545fa21cc248,16,35),(0x6051405f682bdc29e2,16,52),(0x21d8f8d49db7252638,17,34),(0x2df10eebf35ca9e390,17,49),(0x101195d0736557b34e0,18,43),(0x1df423210221c2db10,19,35),(0x71b9a521aa84f5384c,19,43),(0x1f2bc3ccd8e9a49640,19,55),(0x457b7453cd7407af74,20,47),(0x1ec55e33230be5c79a,20,52),(0xf9d8c83b5b0a50fbb8,21,36),(0x82a8bcd8a1d8018d70,22,24),(0x1deb30c73eafd8426b8,22,43),(0x273472eea08e6d3b98,23,47),(0xa75867658c36d64004,24,54),(0x921d4a31f1c8f0e0ac,24,56),(0x626545b3cfef85b8dc,24,58),(0x2023d3a0069d359ad0,25,25),(0x1e8df4766ce500d0f0,25,29),(0x92b0ae97edbadce88,25,48),(0x3438a2a7eacc0350b6,25,52),(0xd13fc1189b817d0ac,25,54),(0x24d5854345c5acb1d8,26,34),(0xfc9539a24572a5fa98,29,35),(0xea8d3cc4f5c1f635fc,29,51),(0x9e9e7acda3c75fc94a,29,52),(0x5182f5dc6e90832bb0,29,53),(0x200487bc0dba857980,29,54),(0xe65d2f6f7eb1cebe50,29,55),(0xbbc739b64cd0d0490,31,55),(0x24007e4acb9ee068c80,32,36),(0x1340f57d438c1bd36d8,32,58),(0xa6a316c181c04ff3e4,33,49),(0x1ffbb93bc85e6fdaa60,34,52),(0x1dc476325e9d40a5ebc,34,57),(0x35dfecc0dd033d36ac,35,39),(0x2a6bf73badf76afb1c,36,38),(0x14b81273f35616433c,36,47),(0xf5289049f423ed5d36,36,52),(0x139de86ed792f136ca,38,56),(0xba133dc078fc59546,39,43),(0x3a5277ced8b9833045,39,52),(0x9295a6656b3c4c6c6,39,54),(0xf8f7807dd2fea7ebc,39,55),(0x6bee6e3cb93e3bd92,40,50),(0x43201c741e008a676,41,55),(0x9aa4a0d1b2786f576,42,55),(0xa53b6980d30c8dec8a,43,43),(0x7efe2ad12f04e926d4,43,45),(0x71cb36905623e360ca,43,53),(0x482df3e0b63ab9b1e0,44,52),(0x9e768a2cdd61b9c71e,44,55),(0xd0a06b2bab5509bda8,45,45),(0x3b8b5fffaf19fff3a4,46,53),(0xb5563ee22ca50e5fde,46,58),(0x9b32ce9cfb646871d2,47,53),(0xc966bd85366195d1d8,47,56),(0x10f3befc5348305c7de,48,48),(0x3051b7c3b5522a4ae5,48,52),(0xb122e9cef81439c99a,49,53),(0x12889139c48f6c57a8c,50,50),(0x2e69638db0427c0bc00,50,54),(0x13c618a7a6afca0dd53,52,53),(0x114aaede394ddf28763,52,58),(0x24cdfd4882b6d1b7442,54,58),(0x6dafba65d77a96052a,56,56),(0xa2d81e4b94aa1f1afc,56,57),(0x4dc97f3c97cbde2408,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t4237 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4237

namespace W113Vega13.C00.N4238
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4238
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4238.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x4ec95292a304f646abf1f76,0x200100111100,[.raw 2 0x3fdf55f 29 0x12b022839143728361432053101270a24061f10190e10100d780c7819]⟩,⟨2,0x50bb4a780e682a5df527f20,0x100200111100,[.raw 2 0x37ff55f 25 0x12b0214390a38053605330a323224061906180414040e1415]⟩,⟨2,0x9cc6ce3e84f3ccf299be86,0x100100211100,[.raw 2 0x37dfd5f 28 0x12b023c3919380a300228322422190a161e150a140a10140c018717]⟩,⟨2,0x66140e386570ec8d74562a4,0x110201000011,[.raw 2 0x35fdff5 24 0x139022404012a01290128012701261421141a461801af11]⟩,⟨2,0x1a9cd34fe70e5a66305a58a,0x120101010001,[.raw 2 0x37dddfd 23 0x12f020f390534053105300a23021906180210140c0a13]⟩,⟨2,0x70658160c986a12be3aa6e6,0x210101000011,[.raw 2 0x3dddff5 34 0x13902240437391e3819364b31692b0127642316193e1808110c0e120d01a00c7d1b]⟩,⟨2,0xf8e46043a31a99a506211e,0x1100100121100,[.raw 2 0x17df75f 23 0x12b020c040a39053405310530052f04190418020d0a11]⟩,⟨2,0xee5cc526dc67bca90c6a84,0x110201000111,[.raw 2 0x35fdfd5 27 0x13902240202060f39053805310530052b0a2404190618140c0513]⟩,⟨2,0x3bab50241d1ab5e186572,0x11011200011,[.raw 2 0x3d75ff5 25 0xf391430052c021e021d021c0a19021602151e13012b020c04]⟩,⟨2,0xb49bf29eaf3e909fe389ba,0x100101210001,[.raw 2 0x37dddfd 27 0x13702240223060f390534053105300a23021906180210140c0a13]⟩,⟨2,0x33928f110b5d5acd83236a2,0x110100201100,[.raw 2 0x35dff5f 28 0x1390130012b020c08012a01290128012701261421141a461901af11]⟩,⟨2,0x548031e82240632e39d82e,0x10210101100,[.raw 2 0x3df775f 10 0x130020137020c020106]⟩,⟨2,0x115f38d64b2a2e066645148,0x112001000111,[.raw 2 0x35fdfd5 25 0x1390202040f39053805310530052b0a2404190618140c0513]⟩,⟨2,0x13714c78cf0b6e0bc211070,0x111001000021,[.raw 2 0x357dffd 23 0x1390205340531052b0a240419041802100a0c0a010f13]⟩,⟨2,0xb72a11f9d1bc4506f4b1c4,0x102101110000,[.raw 2 0x37dd5ff 23 0xf39053805300a2b0a2404190418020e0a0c0513013202]⟩,⟨2,0x6009c39afd8f7f8d0d8ac4,0x1001210110001,[.raw 2 0x1f775fd 25 0x539053705360532052f14241422041906180a0c0f15012d02]⟩,⟨2,0xc53ea3039aa8396e47936c,0x1010210101100,[.raw 2 0x1df775f 10 0x130020c040137020104]⟩,⟨2,0x2f03d7da5fc1990e3abf8a,0x1010120101100,[.raw 2 0x1ddf75f 23 0x130020c040a3905380531052b0a2404190418020e0511]⟩,⟨2,0x15695e77c18aab137827fba,0x210010001111,[.raw 2 0x3df7f55 23 0x131020f39053805300a2b0a2404190418020e140c0513]⟩,⟨2,0x35bbfe8ae658c57a62b7e6,0x110020001111,[.raw 2 0x35fff55 23 0x131020a3905380530052b0a2404190418020e0a0c0513]⟩,⟨2,0xa7583b3bdaf790e235d290,0x1110020001111,[.raw 2 0x15fff55 23 0x131020c040a3905380530052b0a2404190418020e0511]⟩,⟨2,0x365ddb04b248cd99f8d9020,0x210101011000,[.raw 2 0x3dddd7f 23 0x138020f39053105300a2b0a2404190418020e140c0513]⟩,⟨2,0xec7ffca472a8ef63e8a93c,0x1011210011,[.raw 2 0x3f75df5 33 0x5390537053605340a30052c0a2b021e021d041a0c19191701390130012b040c08]⟩,⟨2,0x1ccb87c3a92c094ce88506a,0x1001210100111,[.raw 2 0x1f777d5 19 0xa39052b1424021904180216020e050f013802]⟩,⟨2,0x8bc202851cf6827bfe1546,0x101001110002,[.raw 2 0x377d5ff 10 0x1370223040132022404]⟩,⟨2,0x5600211331704a799084b4,0x1210100111,[.raw 2 0x3f777d5 21 0xf390531052b1424021906180215050f0138020c04]⟩,⟨2,0x5e9c9044d2e9df00017b76,0x1010110001112,[.raw 2 0x1dd7f57 10 0x1320224040137022304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4238.length) := [(0x4efc033578f4fcbee3cb530,2,39),(0xfe63a4cfbaa1046b8697e4,3,38),(0x1cd781ebc9f0b7f79917f9c,6,41),(0x3021e01be6676169865584c,13,18),(0x87611a558033757718e0f4,13,23),(0x1c76eca7247981f761a8a1c,13,31),(0x6a66a9a52da0b333b187600,13,49),(0x2d0bdcc876008cfc55a35c4,13,50),(0x59f657f92632925bdc250ac,14,14),(0x34e018d37d21e0cc7ac5acc,14,16),(0x4446b8aa4247011431d02b0,14,18),(0x107f21caaef20d0a7e47ba0,14,31),(0x2089cad29d6ff490b5b17c6,14,49),(0x22c3889b20e17aac7934998,15,49),(0x621ac5620a386ca24f5f77c,18,32),(0x1cf1a118befc33e08f5b64,20,25),(0xe51f8b2ad1d37ba7f94b384,20,35),(0x3e72f5c0ea57ab8e5120898,20,54),(0x39235e152a153fbc904419c,21,25),(0x455afae12d71e26573b36,21,42),(0x4f463d53e322d44f0c68c52,21,48),(0x13b79c8181eb62e80847104,22,22),(0x4835aa3708505c15491d00c,23,25),(0x225715f656fbb5172547030,23,35),(0x691d794825200fbd5c46a8,24,24),(0xfe8662fc68857b1ae56808,24,38),(0x1035374c6f61f5707116cec,24,39),(0xd8010e1adec6693aeff8a6,24,40),(0x2526fccd5685f3acbc6ed80,25,25),(0x213daefbba7836a257148a4,25,26),(0x295dd33096baaeac0c6091c,25,29),(0xb6b35714652d89ecdf5d2,26,54),(0x58839d471fc7a93873878a0,29,54),(0x2c7c99b2e26173568c304a,30,48),(0x6a517b4374a837467cb09a0,31,35),(0x7a4a12cde539a9a6251e850,31,49),(0x819aa5780603f9467c3a17e,32,48),(0x552586d3500bf5f5d2a51d8,33,35),(0xbf95d7e348b6311ae7fc4de,33,53),(0x547bebf0183cfae8e4018c8,33,57),(0x4fe4ea8162d3102a7c4eec,35,42),(0x54b3a22b190b3a2ef63e086,36,38),(0x514358e16ab451e18ec3f0,36,42),(0x6e9aa42de27ea313a094b4,38,43),(0xbb3a2c714043ce9986cf93,38,56),(0x15d0f863dc04f3149c6d0de,38,57),(0x6d612bd738e2ac57bbb543,39,46),(0x979ea10df69eb99c8807bd,39,50),(0x13c485ee248703b252f011d,39,52),(0xbc127b348f6d0d7d13abea,39,57),(0xd5ecb895e2478e5bdf0a,40,46),(0x49dd20d24c128d01317246,40,49),(0xbfd2c6aec91aa9f9f94fe5,40,50),(0x1e80de2774b6aa9e5e6037,40,54),(0x296512439a895fb4aec11e,40,56),(0x73dd5dcff86999ce7e407f,40,57),(0xbd84fb74109402a9a2ea38,41,45),(0xc075fc6dd3ff607d0021f,41,55),(0xfc9e89585eb44661892d89,41,56),(0x3b2de81a3722a871a41c65,41,57),(0x41fba72e9612d72011ab94,42,45),(0x3323c76f07903864396270,42,48),(0x97aab20d91c7a39c162eb6,42,52),(0x2bb1dd76fc145955c7e09d,42,57),(0x582cb6a69c37fff9915881d,48,48)]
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
theorem conclusion : AffineWireTree.Solves t4238 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4238

namespace W113Vega13.C00.N4239
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4239
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4239.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1958b82562eabbb512a,0x110101010002,[.raw 2 0x35dddff 8 0x12f020138020304]⟩,⟨2,0x2dbe2099bd1138caea,0x110101011002,[.raw 2 0x35ddd7f 8 0x12f020304013802]⟩,⟨2,0x8863ff6ec029711102,0x100100111200,[.raw 2 0x37df57f 12 0x12b02013801360134020c08]⟩,⟨2,0xbe659bec28a1ad8f2c,0x1100100111200,[.raw 2 0x17df57f 12 0x12b020c0401380136013406]⟩,⟨2,0xe987ea95a899c9768a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xb17a208d452ecbd2a8,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x8541ec8f60f64517ca,0x101201010011,[.raw 2 0x377ddf5 10 0x1370201040130020c04]⟩,⟨2,0x2c3b843a133b351ab4,0x10210101100,[.raw 2 0x3df775f 10 0x130020137020c020106]⟩,⟨2,0xcf52198f08e96751c2,0x10110201100,[.raw 2 0x3dd7f5f 12 0x1300201370223020c020108]⟩,⟨2,0x3e0c7ce513cd41369a,0x1011011000211,[.raw 2 0x1d75ff5 12 0x13801360134020c08012b02]⟩,⟨2,0x1887248eb7caf5ff1ec,0x110010001112,[.raw 2 0x35f7f57 6 0x13102013302]⟩,⟨2,0x67ebb9c978941c6082,0x110101011200,[.raw 2 0x35ddd7f 12 0x1360134012b020c08013802]⟩,⟨2,0x2c427866e96e09877c,0x101201010001,[.raw 2 0x377ddfd 21 0x13702053405300a2402190216021404100a0c1411]⟩,⟨2,0x7898ce3f8dce9a1cc4,0x101101010002,[.raw 2 0x375ddff 12 0x13702013801350130020c08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4239.length) := [(0xc0a1ec9821c48c5eefc,3,13),(0x57bc11dd10e48dd55b8,3,32),(0x975c08f6f025e66de8,3,38),(0x9d51b5f5aa2e270af6,3,46),(0x3ebf54fa26e38400e34,3,52),(0x1fad430026e882c2474,12,16),(0x31d135afa447f690e14,13,36),(0x223e2ef71ad05fec60,13,45),(0xb3d224275c3f39efb4,13,55),(0x34f7864801e196db78a,14,45),(0xb61699d76b148f1f20,14,49),(0x639312d0c39d00d12a,14,56),(0x11abe18c5efb20e914c,15,36),(0x7b896d05571d25e842,15,45),(0x13af9eaf06fd2cc3a50,17,34),(0xbaf19763c59127433c,17,49),(0x1d37fe0f396b7fabe88,18,35),(0x99116daecc505e7eb2,18,43),(0x11c1e82cfeac249369a,18,52),(0x1033b2ab7a2828a9bd4,19,35),(0x59f636b022b63b4d58,21,25),(0x22d03516934cd70308e,22,54),(0x6cfe19035d4ce3a7fc,23,52),(0xfceee5b76c5349ad06,23,53),(0xaac750410d125c6218,24,24),(0x1b43104129f31004c30,24,25),(0x2827ab12bb50c457c,24,48),(0x1baa714c2c4d3696e5a,24,53),(0x5b6baf937b1d841244,24,54),(0x2a06b5f77735acf794,25,25),(0x24e6b441a0c5747fd7c,25,29),(0x5084d60ac2f712fa5c,25,32),(0x1b676c818696e32323c,25,35),(0x15d8008ca6e997d6d60,25,47),(0x118238eb59c49d9e87c,25,51),(0x163c204cfb253916ba2,25,52),(0x7976607f37e36af69a,25,55),(0x1ef694ea576009c4464,25,56),(0xb3a1e404b688e415a6,26,43),(0x4a35dd861b89e98b80e,26,49),(0x17cb5b51c9fcf91534c,26,53),(0x1df23a7d244ab8e5d50,26,55),(0x580b72cc32e0439206,27,54),(0x8008d86420a08fd9ba0,29,36),(0x2c3cf8ecff14f5e6476,29,45),(0x1a8b78fb39586bc3ce6,29,48),(0x71e022504ea183f697c,29,55),(0x399f72048beb2d31e7c,31,35),(0x144d8b1cc837ed8fba,31,43),(0x10e220ca39df4d2b126,31,53),(0x1bb35cb1c058013b28,31,54),(0x2d787a21a68c8c849f8,32,36),(0x4bd639702cbd2805e0,34,51),(0x9481b5cbaa9a1f87658,34,52),(0x407bbc51eae4a4e040,35,39),(0x9a5ea00e66b7ee6b62,36,38),(0xefbbf9901aedd510428,36,47),(0x239f0c5c6f249a65460,36,52),(0x3b1e37b78e0051bf2e,38,55),(0x2a8339a4d3745e1c2,39,43),(0x64749107bc3281b31,39,47),(0xfc19e3be52f8fd59fe,39,52),(0x47bd784df3d364d123,39,54),(0x3112bd91778dc42982,39,55),(0x8e6d442c9ce8229ed4,39,56),(0x3c5df4368edcca2af80,43,43),(0x371f9fc2ded487b09c5,43,53),(0xefebc7a53fae6896ce,44,55),(0x874ee66c0722747447a,45,46),(0x7a143b0e5cdb5b39a3d,48,48),(0x10e9344257640281e92,49,50),(0x6737055913ae3946be3,49,52),(0x83c518928e386f50e36,50,54),(0x1a460d9660cedb23d4d,52,54),(0xdc1c9efe7f30a8ed0f,53,55),(0x5d5263ca98fd90e3418,53,56),(0x3e419ce9491558e23e4,54,54),(0x49fa9e6d6d35799e10d,56,56)]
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
theorem conclusion : AffineWireTree.Solves t4239 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4239

namespace W113Vega13.C00.N4245
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4245
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4245.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x966cfa636af62eb4,0x110010001112,[.raw 2 0x35f7f57 6 0x13102013302]⟩,⟨2,0x23a6ab670a609ed58,0x110020001111,[.raw 2 0x35fff55 27 0x131020f3a05380f3505300a2c052b0220021d0a19041802171917]⟩,⟨2,0x1220d135046dc3c58,0x110020000111,[.raw 2 0x35fffd5 19 0x13902053a0530052d052c0419041802120a0f]⟩,⟨2,0x1564a88fdc6240290,0x110010000112,[.raw 2 0x35f7fd7 8 0x139020133020304]⟩,⟨2,0x3c83e429329a4b524,0x110201010001,[.raw 2 0x35fddfd 10 0x12f0201350203020106]⟩,⟨2,0x1fafd05f09d8b15e,0x1001210101110,[.raw 2 0x1f77757 10 0x1350203020106012f02]⟩,⟨2,0x19102cee4fc5709d2,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xe4580d5c8e5df9dc,0x20110101100,[.raw 2 0x3fd775f 6 0x13002013602]⟩,⟨2,0x32824ce5ab88152a,0x1002110101100,[.raw 2 0x1fd775f 8 0x135020304013702]⟩,⟨2,0x8569da6353bee3be,0x112001010011,[.raw 2 0x35fddf5 8 0x137020135020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4245.length) := [(0xd2a3102e235a171a6,0,58),(0x403f4d9af5e9ca444,1,26),(0x1d5cc94c577e00c8e,3,38),(0x3870c2a6424b05c4,3,40),(0x667a6b8818dc3858,13,25),(0xf3db3ff788dbba70,14,57),(0xcd7d492bc571f054,16,35),(0x662b1de733248cee,16,56),(0x41ebceb627479378,17,25),(0x2d3433316e19e8ba0,18,29),(0x8910a6a9e6c53429c,18,34),(0xbce673405a0e3883c,18,35),(0x41a54c0138536af6c,18,47),(0x53b2fb330a83c504a,18,48),(0x37c614a40ee7120aa,18,57),(0x7dd11c23649e9e228,18,58),(0x11707f6a5a3459ebc,19,56),(0x34fc43ea749a21ed0,20,25),(0x21ce1dabe961ea7dc,20,53),(0xe818ddb8b8556dc4,21,25),(0x2755143c019eb7f18,22,34),(0x3693e92f266aafdfc,22,36),(0x6473ad313c3490c,22,40),(0x11d5eef914c8d5974,22,43),(0x3a4745a323377a76e,22,44),(0x33897843275f23434,22,53),(0x1b64694eab052fb1a,22,57),(0x189166c231d693046,22,58),(0x3808d4e7e25c86b64,23,25),(0x2e767aa1f9f0f504,24,24),(0x8b411e392ce6152c,24,25),(0x187cdcdf965a3c18,24,26),(0x1a7169587c24876fc,24,45),(0xe3890d1f8ddf61e2,24,50),(0x383fd7eda63ed891a,24,53),(0xbc0dedd8f7c925c4,25,26),(0xadb0a06883e54df0,25,33),(0x43571af7fbfb704e,25,38),(0x6618392bc8b322,25,41),(0x330e35567e30233cc,25,52),(0x8e120872d01ed994,26,29),(0x1b131dd7cb56ba52,26,39),(0xa5fb667568152f08a,26,43),(0x2febb2e2542c56bd6,26,58),(0xcd7d492bc571f054,28,36),(0x29190ea25ab06344,29,29),(0x1e6fc509360e3279e,29,45),(0x36405494a346a1df8,29,51),(0xd652db9d44a7b8b8,29,52),(0x1840949ec3cb7d724,31,35),(0x66bea495e2b8f82a,31,58),(0x6f60da8a9d04fd58,32,43),(0x269af45117b969e92,32,49),(0x591183bf72e63eee8,33,57),(0xd45efbf4280931c4,35,42),(0x1c876f42872d756d4,35,57),(0x6080d4631b6bca2a2,36,47),(0x62e75df9656fd5c3e,36,52),(0xf0fdbf6f4e508d1f,38,45),(0x345167cfbff4bdc1,38,53),(0x14cbe8b9c26d5e927,39,43),(0x17ed20fe79682fad4,39,50),(0x7bd89707653b7b00,39,52),(0x104de75d8a213b238,39,56),(0x2164e2faadf4ff9,41,45),(0x13b213fa02c779e8,41,51),(0xdba6d8e5e353dde5,41,56),(0x9e7f3862787cc4876,43,56),(0xbc55fd1066bb53376,44,50),(0xa1342f2b1e7c3a5aa,44,51),(0x6c611a1c74dbad409,45,58),(0x5184442033ca362cb,47,49),(0xfdd6496e4e3f8285b,48,48),(0x131917d645d5598a9b,49,54),(0x79765ed9c88923152,49,55),(0xdc71907f3d9520c48,50,58),(0x9f67e718ce25f5ef1,51,58),(0x222f7229d092f087a,52,53),(0x7d3e0c856844d3302,53,54),(0x3d81455adca9aff6b,53,55),(0x5d9cd8c9b3837d83d,53,58),(0x67b927010ed7cfa60,57,57)]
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
theorem conclusion : AffineWireTree.Solves t4245 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4245

namespace W113Vega13.C00.N4246
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4246
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4246.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,37087,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304013a020c04]⟩,⟨2,0x1a714,0x110201010001,[.raw 2 0x35fddfd 10 0x12f0201350203020106]⟩,⟨2,93232,0x110101010002,[.raw 2 0x35dddff 10 0x12f02013a020c020306]⟩,⟨2,0x31710,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,59022,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x292f8,0x20110101100,[.raw 2 0x3fd775f 6 0x13002013602]⟩,⟨2,27454,0x1020110101100,[.raw 2 0x1fd775f 8 0x130020c04013702]⟩,⟨2,33650,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x266aa,0x110010000112,[.raw 2 0x35f7fd7 8 0x139020133020304]⟩,⟨2,0x1b82e,0x110010001112,[.raw 2 0x35f7f57 6 0x13102013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4246.length) := [(6904,0,0),(13441,0,1),(12927,0,2),(13288,0,3),(13564,0,4),(13006,0,5),(13348,0,6),(13746,0,7),(12994,0,8),(13742,0,9),(13282,0,10),(13147,0,11),(13639,0,12),(6545,1,1),(13327,1,2),(13358,1,3),(12995,1,4),(14346,1,5),(13649,1,6),(13515,1,7),(12650,1,8),(12839,1,9),(13443,1,10),(13052,1,11),(12791,1,12),(6828,2,2),(13368,2,3),(13173,2,4),(13658,2,5),(13325,2,6),(13106,2,7),(13453,2,8),(13144,2,9),(13284,2,10),(13498,2,11),(13013,2,12),(6696,3,3),(13277,3,4),(13324,3,5),(13328,3,6),(13355,3,7),(13354,3,8),(13318,3,9),(13392,3,10),(13366,3,11),(13314,3,12),(0x5e62f,3,13),(0x1b0fd9,3,15),(61170,3,20),(60540,3,22),(0x33b18,3,28),(0x31b28,3,30),(0x7cd5f,3,33),(0x73d59b,3,35),(6482,4,4),(14068,4,5),(13666,4,6),(13484,4,7),(12805,4,8),(12953,4,9),(13526,4,10),(13131,4,11),(13031,4,12),(6266,5,5),(12844,5,6),(13145,5,7),(13548,5,8),(14276,5,9),(12541,5,10),(13631,5,11),(13064,5,12),(6541,6,6),(13270,6,7),(13651,6,8),(13601,6,9),(13132,6,10),(13399,6,11),(13547,6,12),(0x12d592,6,34),(6856,7,7),(13038,7,8),(13507,7,9),(13312,7,10),(13033,7,11),(13540,7,12),(6842,8,8),(12928,8,9),(13873,8,10),(13601,8,11),(13403,8,12),(6192,9,9),(13704,9,10),(12855,9,11),(13188,9,12),(0xbc279,9,45),(6686,10,10),(13519,10,11),(13936,10,12),(6706,11,11),(13247,11,12),(0x1f1a8e,11,45),(0x7af7c,12,12),(0x490e3,12,16),(4471,12,39),(35227,13,18),(20491,13,50),(43004,13,53),(0x50c3b,13,58),(63482,14,49),(0x657fe,14,57),(0x30e91,16,51),(0x6a6df,16,53),(0x1dc70,17,44),(67774,18,29),(0x351a2,18,47),(53335,18,52),(91518,18,56),(0x2755a,22,43),(0x1ae7a,24,25),(0x64a1f,24,36),(56690,25,25),(0x4cc5a,25,35),(0x4dea5,25,43),(0x34a60,25,52),(0x45fb0,25,55),(0x47958,29,36),(0x22415,29,47),(0x90a53,34,36),(0x28f143,34,43),(0xa0ae1,34,47),(0xbfe13,35,35),(0x72cf06,35,36),(0xaceed,35,43),(0xa5e70,35,45),(0x564f2,35,48),(0x17b61e,35,49),(0x34aa2d,35,53),(0xdaf15,35,58),(0x1fe8f1,36,47),(0x637cf,36,51),(0x2ddd8a,36,52),(14425,38,45),(6014,38,58),(9299,39,50),(39830,39,51),(85493,39,52),(3999,40,45),(0x188b1a,43,45),(35935,43,48),(0x5fc0f,43,51),(0x51b99,43,58),(22405,44,47),(0xd730c,44,50),(0x59ccc,44,51),(0xcfc8f,44,52),(0xce359,45,50),(0x716c9,45,57),(0x1a57b,47,58),(0x238eb,48,48),(0x2fa63,48,53),(0xeac84,48,58),(0x34dda,49,50),(0x48167,49,52),(0x574a0,52,57),(0x5564a,53,56),(0x9bc78,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(524,![7,-28,-4,0,-24,40,17,3,-16,-35,20,-11,-9]),(78322,![1,-1,-3,0,0,0,1,0,4,2,0,-2,-4]),(516,![15,12,-3,0,23,9,-25,-8,26,-40,-13,-20,13]),(377,![2,30,8,0,12,25,-5,4,-30,5,-28,-9,-40]),(928,![40,3,-28,0,8,-12,1,33,-28,12,5,-23,22])]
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
theorem conclusion : AffineWireTree.Solves t4246 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4246

namespace W113Vega13.C00.N4248
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4248
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4248.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x90dd178a2f4c6,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b02053a053905380535052f0a2c0a240a23041906160f15]⟩,⟨2,0x3c92bb70df705a,0x100100121100,[.raw 2 0x37df75f 23 0x12b02053a0537053505340a320530052f0619040d1413]⟩,⟨2,0x4d6b59ee341d44,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xc3d65048f4cd82,0x110020001111,[.raw 2 0x35fff55 27 0x131020a3a053905380a3505301e2f0a2c052b012712190e182d17]⟩,⟨2,0x6174ede847228,0x110010002111,[.raw 2 0x35f7fd5 6 0x13102013902]⟩,⟨2,0x4588cb1cc3e186,0x110010001112,[.raw 2 0x35f7f57 6 0x13102013302]⟩,⟨2,0xdf53dc2b48953c,0x110201010001,[.raw 2 0x35fddfd 10 0x12f0201350203020106]⟩,⟨2,0x83f56c3a8f0c94,0x20110101100,[.raw 2 0x3fd775f 6 0x13002013602]⟩,⟨2,0x1c3f186c739274,0x1002110101100,[.raw 2 0x1fd775f 8 0x135020304013702]⟩,⟨2,0x1faa7f0d2f0afc,0x112010000111,[.raw 2 0x35f7fd5 10 0x1370135013106013902]⟩,⟨2,0x1489b0980995c,0x1002101111000,[.raw 2 0x1fdd57f 10 0x1390201370135013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4248.length) := [(0x1f1790cffc800f0,1,26),(0x2b92ae89912134,3,38),(0x26087430cc4c1fe,13,49),(0x1597d2950476fc0,13,57),(0x331290c9533230,14,49),(0x443447e9cb42c0,15,49),(0x860a8833c2c210,16,50),(0x19d7e027376239c,18,35),(0x158cb78b12a438e,18,47),(0x156576df5454536,18,48),(0xa07ed2327bdb0c,18,55),(0xc232eeee2b926a,18,58),(0xf7b4afdc603270,19,56),(0x4956eeee125098,20,25),(0x4451561a273976,20,43),(0x7c66e2514a60e8,21,25),(0x1b5c450e50970c,21,36),(0x4883056a68106,21,49),(0x5aaa84249a98c4,22,25),(0x4520793ed86ea0,22,34),(0xa26350f7d1f58,22,36),(0x409b14c20f6bb4,22,43),(0x5131a87be8fac,22,44),(0x4e7131c7b8f05c,22,48),(0x2584da457a2e60,22,49),(0x1d6144dafa28846,22,53),(0x1414371cd0f540,23,25),(0x195d04b1da256,23,56),(0xc9cf32f3e409c0,24,25),(0x1b38afd9586f204,24,45),(0x4a3d4caf6ad51e,24,57),(0x842194b9301774,25,25),(0xbc65a3d2d6a0,25,38),(0x175c62392d9988,25,40),(0x3ff64e810fa018,25,48),(0x205e36be0aa6252,25,52),(0x2747adde998824,26,34),(0x301977c9364ed20,26,43),(0xa63bdbbebd684e,26,44),(0x197ff092ddbcd82,26,53),(0x162c6659db368fc,26,58),(0x59ef8bd172ac8,28,56),(0xd7b3eb1797c8c,29,29),(0x11aba08991a01a4,29,51),(0x347827b8e25716,30,56),(0x2a81ee0a4752ee0,31,35),(0x1c8493fb5a8b94,31,56),(0x2b4bf61a1bdf64,32,43),(0x2741ca180c0c0ba,32,49),(0xc7ced508685384,33,56),(0x649786d9a585c80,34,51),(0xc83bc60d4a3670,35,36),(0x1bef4fac9479b8,35,39),(0x14b17e18509c4bc,35,48),(0x3aeb4b15ace0366,36,47),(0xa8848faa6e94d6,36,55),(0x26208282893ccb,38,45),(0x1ea940a8286a8f,38,53),(0x229c776a12fa48,38,57),(0x4d9728c9300c06,39,43),(0x3aa67ca76507e8,39,50),(0xe60ca0f387c35,39,52),(0x32bf09cc1f0645,39,56),(0x4d4591d7b260,40,56),(0x2e109dc8662971,41,56),(0x22035f8c8b109e,43,55),(0x615433b87fffda9,44,50),(0x1803676444f07be,44,51),(0x16efc72e689fd67,45,48),(0xc3e3407af47515,45,52),(0x191257eb0e9a23c,45,58),(0x242f907cec3ece5,46,49),(0x4513b5bfc5c64b5,48,48),(0x114168a6f931cd5,48,57),(0x4e3db156d0ee971,49,54),(0x4d63478fd60957f,50,58),(0x39a82fc18a17702,51,58),(0x23b8d0f6ba51e56,52,53),(0x1169cf1f32df13d,53,54),(0x12ed5c902f86cdd,53,58),(0xfec4fb9db3714b,57,58)]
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
theorem conclusion : AffineWireTree.Solves t4248 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4248

namespace W113Vega13.C00.N4249
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4249
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4249.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x12fa76d46c6e5208,0x110101010002,[.raw 2 0x35dddff 10 0x12f02013a020c020306]⟩,⟨2,0x3dcc0f25f7d17898,0x110201010001,[.raw 2 0x35fddfd 10 0x12f0201350203020106]⟩,⟨2,0x5436a03f5f3faa74,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x666619208468d20,0x1110010001112,[.raw 2 0x15f7f57 12 0x131020c04013a0139012f06]⟩,⟨2,0x16cbc6fa93f27184,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x4c7c4a30c0edad94,0x20110101100,[.raw 2 0x3fd775f 6 0x13002013602]⟩,⟨2,0x132583c06ff56ac6,0x1002110101100,[.raw 2 0x1fd775f 8 0x135020304013702]⟩,⟨2,0xd858a2167a6cbca,0x1001101110002,[.raw 2 0x1f5d5ff 6 0x13302013102]⟩,⟨2,0x2246ba5a19899456,0x110010002111,[.raw 2 0x35f7fd5 6 0x13102013902]⟩,⟨2,0xc3efe1bb58a62da,0x110210000111,[.raw 2 0x35f7fd5 29 0x233a23384b356e31052f1e2e01290196240a22101d100d019117013902]⟩,⟨2,0x21676627ec652f64,0x112010000111,[.raw 2 0x35f7fd5 10 0x1370135013106013902]⟩,⟨2,0x46a10d0a7b57758,0x110010001112,[.raw 2 0x35f7f57 6 0x13102013302]⟩,⟨2,0x17050284f9f53926,0x1001201111000,[.raw 2 0x1f7d57f 29 0x13902233a23384b356e31052f1e2e01290196240a22101d100d019117]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4249.length) := [(0x3c5c4cf749d0cb24,3,32),(0x1b4b71fab57e380c,13,45),(0x119eb0e575ad6eb2c,13,49),(0x6e411afb7869526a,13,50),(0x2ea1d858d0cdaff6,13,53),(0x185f1184d63c03a0,13,56),(0x4d2cdea160a76746,13,58),(0x2806a745606b75a8,14,44),(0x3d04a76371c10a1c,15,49),(0xf080ae94796666c,16,25),(0x1155452e4b32ecc,16,36),(0xa6e3821ad749db04,16,43),(0x9c5ed47ef6cf928,16,58),(0x55296f0302083070,17,56),(0x19dc5241681db14,18,29),(0x66fcd056a99e9ad8,18,34),(0x358f8a555be0f6d2,18,47),(0x39f3626c6a327402,18,48),(0x3b7b59dcb24302c0,18,55),(0x621037d969ceeedc,19,43),(0x194055c6625f72b0,19,56),(0x65dca5c76b81e7c,20,25),(0xa2d53263c89eb822,21,49),(0x18d2eb0bab307ee10,22,36),(0x970be0c623170d28,22,43),(0x27b3b3038fb7d1f0,22,49),(0x8043bd1b5be346b0,23,35),(0x3d5e7c976fc67c30,24,25),(0x86b63cb7cb425782,24,57),(0x342d6cda9ccf28e0,25,25),(0x30b8ae1eb55cff0,25,26),(0x31bdecd24a8c9b94,25,29),(0x11a3b21bb3602564,25,30),(0xa88232cb026b3eda,25,43),(0x530c1a6462d8b8ba,25,52),(0x22e683ba3bacd5b4,26,49),(0x334732511bb924,29,29),(0x3f80a827edd8852e,29,47),(0x19a8254cc548fd34,29,56),(0x3de9b21772027494,31,35),(0x825dfe08b6463f78,32,36),(0x2b66f9ad4a17d6f2,32,49),(0x6e48efb77a83e130,33,49),(0x281695ca32c2a3ed8,34,36),(0x1d062eb3a6b79980,34,43),(0xd06594dad2fab18,35,39),(0xbacd6f680ec97462,35,43),(0x17e25a8d6115200f0,35,48),(0x268e77726c5cb56aa,35,53),(0x8068504e3b388142,35,58),(0x3369ade6b7176bd00,36,47),(0xc8466d91aa5280ba,36,48),(0x279920b9e46397922,36,52),(0x1005e13f6e917592,38,57),(0x1d9fac04bdd35218,39,50),(0x16abe7862fb9abc2,39,52),(0x8b1dc344f031d20,39,53),(0x8888f5b35dbd3ee,39,56),(0x3d7e83f861445db,39,58),(0x2ef2688069760e6,40,57),(0x4aede3893941c02,41,56),(0x6c5e3a67edab743,41,57),(0x1133ce1ad72dd30d6,43,43),(0x25b269b1cf9bd55f8,43,45),(0xf5288b9f88855526,43,48),(0xcacd09af2acd7b4a,43,58),(0xd9948da9ff04ecc3,44,47),(0x811f5db2941411e,44,50),(0x1015206304874f81a,44,52),(0x6aa654fdccc11f2b,44,58),(0x8d8fb87db7917dd1,45,47),(0xf7414650ee5a9213,48,48),(0x44a4467837850a,48,57),(0x2506552ab4141a527,48,58),(0x35654cfa420b0db4,49,52),(0x4b62948faf960664,49,54),(0x1f953d50e6449502,52,53),(0x15831b9aa662859ec,53,56),(0xc8208d102a589b0b,55,58)]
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
theorem conclusion : AffineWireTree.Solves t4249 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4249

namespace W113Vega13.C00.N4250
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4250
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4250.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x3975e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,4978,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x27bd3,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013802]⟩,⟨2,61135,0x1020110101100,[.raw 2 0x1fd775f 8 0x130020c04013702]⟩,⟨2,0x22733,0x20110101100,[.raw 2 0x3fd775f 6 0x13002013602]⟩,⟨2,0x282fb,0x110010001112,[.raw 2 0x35f7f57 6 0x13102013302]⟩,⟨2,28289,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x30c1a,0x110201010001,[.raw 2 0x35fddfd 12 0x12f0201380135012d020108]⟩,⟨2,2054,0x1001101110002,[.raw 2 0x1f5d5ff 6 0x13302013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4250.length) := [(7466,0,0),(17664,0,1),(16455,0,2),(16012,0,3),(16643,0,4),(17323,0,5),(17389,0,6),(16898,0,7),(15396,0,8),(15040,0,9),(15354,0,10),(15883,0,11),(16270,0,12),(7384,1,1),(16134,1,2),(16779,1,3),(15901,1,4),(15630,1,5),(15209,1,6),(15814,1,7),(17195,1,8),(17554,1,9),(17480,1,10),(16731,1,11),(16070,1,12),(7983,2,2),(16078,2,3),(16236,2,4),(16493,2,5),(16515,2,6),(16198,2,7),(16599,2,8),(16549,2,9),(16668,2,10),(15916,2,11),(16007,2,12),(0xa3953,2,34),(7867,3,3),(16395,3,4),(16347,3,5),(17021,3,6),(16329,3,7),(16494,3,8),(16272,3,9),(16269,3,10),(15845,3,11),(16326,3,12),(0x41aceb,3,35),(0x3a8b5,3,38),(0x20fdbe,3,43),(0x1c02fe,3,49),(0x31ca8,3,52),(7901,4,4),(16278,4,5),(16144,4,6),(16291,4,7),(16579,4,8),(16543,4,9),(16957,4,10),(16342,4,11),(15801,4,12),(7331,5,5),(15654,5,6),(15788,5,7),(17327,5,8),(17483,5,9),(16735,5,10),(17115,5,11),(17229,5,12),(7572,6,6),(15977,6,7),(16726,6,8),(17133,6,9),(16897,6,10),(17074,6,11),(16475,6,12),(0x625b53,6,34),(8020,7,7),(16793,7,8),(16954,7,9),(16688,7,10),(16513,7,11),(16496,7,12),(7684,8,8),(15296,8,9),(15508,8,10),(16124,8,11),(16260,8,12),(7538,9,9),(15382,9,10),(15895,9,11),(16160,9,12),(7557,10,10),(16349,10,11),(16922,10,12),(7724,11,11),(15669,11,12),(7607,12,12),(0x126d50,12,45),(57067,12,50),(0x214cc,12,53),(0x74b97,12,56),(21575,13,18),(0x7c056,13,45),(59576,14,29),(17030,14,36),(0x548a7,14,44),(0x1b4ff,14,45),(37667,14,49),(0x38748,16,50),(81405,16,51),(0x61a43,16,53),(42018,17,34),(0x208e5,17,49),(0xda304,18,47),(0x291b3,18,52),(4600,18,53),(0x23351,22,43),(43183,25,35),(13344,25,38),(2985,25,39),(0x52b8e,25,43),(0x39bd9,25,45),(3967,25,47),(63477,25,48),(0x41cc4,25,55),(3547,26,39),(41491,29,47),(15273,29,53),(78472,32,49),(0x74a2c,32,53),(0x5e679,34,35),(0x490efb,34,43),(0xa719b,34,52),(0x96cff,34,53),(0x71b8f6,35,36),(0x73ef7,35,43),(1939,35,44),(0x1c7335,35,45),(0x46f77,35,48),(0x2508ad,35,49),(0x120597,35,53),(0x8785a,36,45),(0x1acbe5,36,47),(91966,36,50),(0x26fe43,36,52),(0x37ed8,36,53),(22835,38,45),(39414,39,50),(34876,39,51),(15593,40,53),(0x94a57,43,44),(0x236f9b,43,45),(0x18a18,43,48),(0x48672,43,53),(0x178903,44,52),(0x21a741,45,45),(0x7ecc0,45,52),(0x8b5df,45,53),(0x1be5f5,47,49),(0x2cb4d,47,50),(75101,47,53),(17114,47,56),(0x2f03b,48,51),(0x1581c7,49,50),(75327,49,52),(0x72383,49,56),(67589,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1206,![4,-14,-16,-4,-17,27,5,2,3,0,26,-25,-40]),(47196,![1,-1,0,0,0,0,0,0,1,-4,1,-1,3]),(405,![40,-39,-3,8,-10,-34,-30,-17,29,38,29,17,4]),(199,![2,-14,19,40,-7,24,-35,9,-25,-14,-5,22,-9]),(1439,![9,-18,-26,4,40,22,-8,-15,-6,9,-16,-15,11])]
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
theorem conclusion : AffineWireTree.Solves t4250 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4250

namespace W113Vega13.C00.N4251
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4251
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4251.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x6972463e7dacd3a6,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201370136012c06]⟩,⟨2,0x9f66de4bceb92e,0x1001210101110,[.raw 2 0x1f77757 10 0x1370209020106012f02]⟩,⟨2,0x45c3a5458dd72b9e,0x110201010001,[.raw 2 0x35fddfd 10 0x12f0201370209020106]⟩,⟨2,0x8e6e6243086ee1a,0x110201011001,[.raw 2 0x35fdd7d 10 0x12f0203040135020104]⟩,⟨2,0x247059388d8981f0,0x1000210101100,[.raw 2 0x1ff775f 22 0x13702012a01290128012701261421461d141a01af11]⟩,⟨2,0x48698948d21a55f8,0x110010001112,[.raw 2 0x35f7f57 6 0x13102013302]⟩,⟨2,0x102f101f328a642,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013702]⟩,⟨2,0x62a2dc36e60e2dc,0x111021010011,[.raw 2 0x357ddf5 19 0x531052c0220021d02190218020d0a0f013702]⟩,⟨2,0x715c4d52e6270b6,0x2111001010011,[.raw 2 0x357ddf5 6 0x13602013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4251.length) := [(0x3f20a034988137b6,0,47),(0x3d66f00862824098,0,49),(0xaefb52834dd36cc4,3,24),(0x28c3075f6d4cfd8c,3,32),(0x30349afc163cc9f6,3,38),(0x98f465dd4233abfe,3,46),(0xaaff3faa38c02890,3,52),(0x23239259b454b7a94,6,49),(0x2d67fc3c88a63ac8,13,18),(0x6673c94354f03c88,13,50),(0x81b53727fb498d9c,14,45),(0x1ab0538e3aaf31f6,14,50),(0x4614aee403a8797e,15,45),(0x6c14e6ff3018b3e2,15,55),(0x91a7e215232659e,16,51),(0x6870da649dc98c8,17,45),(0x492cde94c8dfb8c4,18,47),(0x36f788f1aedcc254,18,52),(0x2f668a24fe8f807a,19,43),(0x2224a57c37907b0e,19,54),(0x37341f62a3e17f4,20,29),(0x6620a1e605094660,20,43),(0x3b2c6b1d59f10a88,21,55),(0x75dc8d010cb2fd58,22,35),(0x12a1f596382d6ad6,22,48),(0x4255d9eba5b66d10,22,55),(0x34d1ca1311487a48,24,25),(0x26cd5c8303ba65f4,25,25),(0x4982df7d517355a,25,38),(0x4b2b5c61ae22760,25,41),(0x91c402c6f01cb5a0,25,43),(0x1e6232b679b0558,25,48),(0x81a4882f56bee392,25,52),(0x2119152aec8875a0,26,35),(0x33ce72fa3c0852e,26,39),(0x79c693a1741f5a42,26,45),(0x3b63127d8bf43364,27,35),(0x3e2a0e52805ec6a,27,44),(0x787b3fb3ce527bb8,28,35),(0x63332bea77959556,28,43),(0x3e2a0e52805ec6a,28,49),(0x125490d14c4e44bc,29,29),(0x15c7d2c7768c5cb0,29,32),(0x608262bc9d150a0,29,39),(0xd9edad58037b14e,29,48),(0xc232fa48c90e4ea6,29,52),(0x3749ca3831eb1e1e,29,53),(0x27245a2d7bec4818,30,35),(0xbac5e512a22ed54,31,35),(0x482aa65a1755ae8,31,49),(0x9d445563eaef1ec6,32,45),(0x6593eb33d5aad32,32,55),(0x852221bd0da3e72c,33,35),(0x1a1c3a967b290dac4,34,43),(0x2bbeef892a8f6a154,34,51),(0x24a46198de434e9b4,34,52),(0x550d84691346920,35,42),(0x61d00c34da4c6a60,35,43),(0x7c83628fe98fd672,35,48),(0x374fa4fabc562f1,38,45),(0xf748449da1e8d0,38,50),(0xa452e2c93c72c1a,38,55),(0x4ce97a2d9bc0eda,39,43),(0x6c6b8defec2b0fb,39,45),(0x6bc7c7ff5518100,39,50),(0x161630e9bfd61676,39,53),(0x3ac1761230badc4,40,50),(0xaa7b9731536da81b,43,43),(0x49a5c3044f7d381c,44,44),(0x9a37727acc2bbec6,44,46),(0x7416a06dabbc33b7,44,47),(0xaba864f93ead4594,44,50),(0xe93e9b28593016a1,44,51),(0x22f3715388dc61bcb,44,52),(0xd4312e3b7cab144f,45,52),(0xcf8ed137337354de,45,54),(0x13c3d3bf9dcce987a,46,49),(0x22b2fada361b7e981,47,51),(0x392b9495e579215f,48,48),(0x351575fdb3b60b9a,48,51),(0x3129df9a555262d0,49,49),(0x313460cea4548ea61,52,55)]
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
theorem conclusion : AffineWireTree.Solves t4251 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4251

namespace W113Vega13.C00.N4252
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4252
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4252.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x3c3421b5a681642bc630,0x1000210101100,[.raw 2 0x1ff775f 24 0x136020c04012a01290128012701261421461d141a01af11]⟩,⟨2,0xe35844f3153564a2457c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xad171b53700141b13222,0x110201010001,[.raw 2 0x35fddfd 10 0x12f0201350203020106]⟩,⟨2,0x8034082b38d208ea830,0x1001210101110,[.raw 2 0x1f77757 10 0x1350203020106012f02]⟩,⟨2,0x6466071d74f3be40a40a,0x1000120101100,[.raw 2 0x1fdf75f 21 0x136020c040531052c0220021d02190218020d0a0f]⟩,⟨2,0x3bf2cf77c7cf6f0ff95c,0x110201100,[.raw 2 0x3fd7f5f 19 0x1360205230120011d01160113010d050c050f]⟩,⟨2,0x98af762c1c3cd3cbfe0,0x210101100,[.raw 2 0x3ff775f 25 0x13602053304210a1d041402130212020f020e040d280c2315]⟩,⟨2,0x659ac524f8074c0839b0,0x110201010011,[.raw 2 0x35fddf5 10 0x12f0201040135020304]⟩,⟨2,0xa2b25c7fbbd1be82e254,0x110010001112,[.raw 2 0x35f7f57 6 0x13102013302]⟩,⟨2,0x34ddb921959d1a8d91e2,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4252.length) := [(0x6fec67e28c6946e659aa,3,38),(0x683968c3eeea7053c2f4,12,16),(0xf13cb88d5820b358098,12,39),(0x5edb5775470175afe0a0,12,42),(0x10a08cf5bed3ed820538,13,14),(0x5b7464de7fda2648f09c,13,17),(0x79605bac985b7ef3c68c,13,18),(0x94c58aa99367452e52b0,13,25),(0xb4edf8b4f4e4424bbaa6,13,50),(0xe2ac9ec36a378b33f6c,14,14),(0xe2ac9ec36a378b33f6c,14,18),(0x88b2dbf40efa10592e94,14,44),(0x50a903b74206917c7afc,14,49),(0xbcf2292e51cdc9aa5308,14,50),(0x1120e0524d1943e37e62,15,54),(0x36037a92d4c32b2436a,16,52),(0x8a642cd8bb663a08a70,17,18),(0x176242234914ac768ac0,17,35),(0x9ab4e93ab9a83eb722e,17,39),(0x63a48e8ee67bfc900ac2,17,49),(0x5466116fb6fc1a77028c,18,32),(0xf0a4ad4f34f9d5312554,18,43),(0x6e99a43d04ae34b18796,18,46),(0x12f4903c4a7dae7f96e14,18,47),(0x26f52a39802a2a961708,18,52),(0x9c5c7a4b9b579d14948,19,19),(0x16099e936cab34fa50c88,19,43),(0x654d495f01c1552338d6,19,51),(0x1a3cdb8c2b25d536e4f5a,19,52),(0x798b3567515c6fce0d4c,20,35),(0x159afdd4551ade0e7c4,21,29),(0x77bb3c4749e8dc010976,21,45),(0x10eb8276bbd575f487e06,21,54),(0xc9f443b1457617564e16,22,43),(0xd347e137e6b4fc346da0,22,47),(0x156a7609cac2c6e7f150,22,52),(0x4f415957d9f8d300906e,22,54),(0x480c5c6f77de5c859274,24,25),(0x147ee1d0cc954cd9eea7a,24,54),(0x1927861fb18ae100b67c,25,25),(0x159afdd4551ade0e7c4,25,29),(0x943d876dbd19278f6d6,25,40),(0x218893a40156d786a20c0,26,35),(0xe599c3be483f007476,26,39),(0x394be01745b4975467f4,26,45),(0x1c2ff3674b5c971342b28,28,35),(0x638ffb441d3a4b79fefc,29,29),(0x159afdd4551ade0e7c4,29,32),(0x303f581c44d357119b8,29,39),(0xd5e4e25a563e1a7d672,29,42),(0x108549da7ec1184c3d96a,29,45),(0xd0d7b19cc75019e7b486,29,51),(0xaddbdd8d1cf425a1516e,29,54),(0x59ccbbf69cc7cd2bfa6,30,52),(0x23d424e6ea75ecd6edfe,31,47),(0xd72f22770c78a17167e2,31,50),(0xdb47c2f1377f9a576e20,31,52),(0x2d8b1e014cedb37d9e5fa,32,54),(0x4d3cf890d0658726320b8,33,35),(0x5604af3ca760cc3b680,33,45),(0x5ec57a144216805a4106,33,47),(0x2612313cf541d1eada842,33,49),(0x6cb460be9ce7442c444,35,38),(0x119344682be5a4cbfaa0,35,39),(0x3960f778c40c050b934a,35,41),(0x5d45742592dbe843d18e,35,42),(0x1bbaae86c29f2de32476,38,45),(0x582a68632b606f93a32,38,50),(0x23d78b72cee80708fc3e,39,43),(0x3061c9018732d16d61ad,39,50),(0x1b75283b68c16132813b,39,52),(0x22bbf80d0674ca74b476,39,53),(0x25af090bef87acc242e3,40,50),(0x11e28cab6d0f2ef4b88a,41,45),(0x189214455432365be459,41,51),(0x23df091f904a81da1024,41,54),(0xea106f71b08bddcbabb,42,45),(0x9eec3d634c6026ad7b0,42,47),(0x321dd8b9578a8449c094,46,54),(0x1ccedd95ad0bc21defb0e,47,47),(0x9ca071d2c82a184fdaf3,47,51),(0x94c67b1f24657f86cbfe,49,52)]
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
theorem conclusion : AffineWireTree.Solves t4252 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4252

namespace W113Vega13.C00.N4257
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4257
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4257.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1693c0256dbb83bc1da8,0x110101010002,[.raw 2 0x35dddff 8 0x12f020138022204]⟩,⟨2,0xfd81508100ec84930dc,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x5af7bce1f4e18f2a646,0x10110201100,[.raw 2 0x3dd7f5f 21 0x1300205380534052d0a2b1423061d04191e0c0f11]⟩,⟨2,0x374a455f110a7a03a4e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xa48253c1b795f5497d4,0x210101001110,[.raw 2 0x3dddf57 25 0x12d0219340a2f0a2b0a23021d041a02190418020f060d2315]⟩,⟨2,0x28600a72b13c6f624a2,0x110201001110,[.raw 2 0x35fdf57 19 0x12d020534052f0a24021d0219041802160a0f]⟩,⟨2,0x5892214394f35451876,0x110010000112,[.raw 2 0x35f7fd7 8 0x136020133020304]⟩,⟨2,0x33cd889b9150549e1f2,0x1201010110001,[.raw 2 0x1f775fd 25 0x19340a2f0a2b0a23021d041a02190418020f060d2315012d02]⟩,⟨2,0x2b9dd073e9ca7617ff0,0x1001010101112,[.raw 2 0x1f77757 8 0x138022204012f02]⟩,⟨2,0x1cdcc2e6de896037168,0x1010110201100,[.raw 2 0x1dd7f5f 21 0x130020c0405380534052d0a2b1423061d04190f0f]⟩,⟨2,0xaf5678b6650626cef2,0x101001210011,[.raw 2 0x377ddf5 21 0x5380534052d0a2b1423061d04190f0f0130020c04]⟩,⟨2,0x28e091048fa5cbd2a46,0x110011000211,[.raw 2 0x35f5ff5 8 0x136020604013502]⟩,⟨2,0xa8eec6ee61907389d6,0x110211000011,[.raw 2 0x35f5ff5 8 0x12c022404013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4257.length) := [(0x6636cc9aca99f24210c,1,13),(0x17f438361ccc534d70e0,3,13),(0x169124abb45cbb9e2d4,3,15),(0x86a1a2020430519c7f0,3,26),(0x4fae7c721bfd97c15c6,3,38),(0x429496dcc4d4393d2d2,3,40),(0x4004dac36790eb1920,10,39),(0x3c8bedf8706b863c7a8,13,24),(0x97c4e56bab1f4d71d44,13,25),(0x566454cf20fcef72664,13,29),(0x501837faedc18daab39c,13,36),(0xe1dc618668335fb7b96,13,45),(0x29e82d890b9b45657cbe,13,52),(0x30e20a893d8f02ee0744,13,56),(0x21748b634beaeae49d0,14,16),(0x36b889a8ccf6d526e00,14,20),(0x6df3b402109b8765c34,14,54),(0x3f8bba6ce8b1e7f24d8,16,25),(0x1c64789de52e826b094,16,35),(0x117129730042df5fa9f6,16,47),(0x1739c1a7bc3e511f25a6,16,53),(0x127b47300c69e2c294e6,16,55),(0x550bee2fbc2d1bf86a0,17,43),(0xef175de80279b5dbfa,18,46),(0x5c60b18955bcf629d0,18,47),(0x2cb8235e5e2f18eb94a,18,53),(0xb6397985d36b5cc051e,19,43),(0x91e8247f65cf4179fc,20,25),(0xf1e9fb444bdffc0464,20,38),(0xb53a5c7453a282efbd0,20,47),(0xa10ccbc2ad3e56b162e,21,45),(0x8ca88f7c272e9e38bc8,21,48),(0xafe0c197f2d83dca3c6,21,52),(0x108fefad4bbdbc90d14,22,49),(0x836957c2334cbd4b69c,22,56),(0x1b8bca729941b948f864,23,35),(0x23c28d38653a926f6c5a,23,47),(0x93863f7552c7670d908,23,53),(0x69187bb169e99713494,24,25),(0x1a44129cae7db21d6dc,24,29),(0x11b5514f59e16b574a6,24,40),(0xa1c73bb656e4d4c4ca,24,52),(0x668d95aab2de0427420,25,25),(0x7267a72b105e3ef78c8,25,29),(0x78b5f640bae7d25f58,25,39),(0xcb1111719a0176948a6,25,43),(0x5fd07c8270a410b12714,26,35),(0x275e588b26282eb4367a,26,43),(0x58add86bcd2254f7416,26,52),(0x6e948abe2214f40749c,29,29),(0x182f7c824fdd45c83cc,29,30),(0x1363a3ede47f08ed384,29,31),(0x114c3860e0e78b4f20c,29,38),(0x153894e75cbd7246f374,29,47),(0x485aca22639ced6c71e,29,54),(0x1add5c7a81a669f992ea,29,55),(0x4a0d2ac06178fcd9d3c,30,35),(0x47783babcc53b8c1a3c,31,35),(0x4555d86815ce29e64720,32,36),(0x19917dab518d728fc990,32,45),(0x21f8303709bf2b53f50a,32,52),(0x6ba6cf663b24b737b5e,33,43),(0x48996401573cb162412,35,39),(0x168e1f30f5ac7e13e5d,39,47),(0x3aa7f323068d3a48c21,39,53),(0x1e0f34d5c64c11c4be8,39,54),(0xb4dc5aeb132b68a057,40,47),(0x2ff76e52b757258432,41,45),(0x25ccb41371638fbd02a9,45,54),(0x1c688ce33abf1aec3994,46,52),(0x2c74e9622a5c61124489,48,48),(0x290886f09f5064395cfe,49,50),(0x1999fbd47cd96b6c8780,50,50),(0x42338dce0b8c683aa99,50,52),(0xf9bca76f29f60ca07db,52,53),(0xfdf4df1983dea547385,52,54),(0x19ba08bbf80be4bca617,52,55),(0x4ecb7f77f43c168d8d,54,56)]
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
theorem conclusion : AffineWireTree.Solves t4257 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4257

namespace W113Vega13.C00.N4258
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4258
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4258.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0xa4d4081a98e58844,0x210101001110,[.raw 2 0x3dddf57 32 0x12d0201af3808b33403c22f03c22b04290b2602a21a4619461801fa0d0bf515]⟩,⟨2,0xab987879ed2c4a4c,0x110201001110,[.raw 2 0x35fdf57 25 0x12d02053805360534053305320a24021d0219041802170f15]⟩,⟨2,0x4207915f1a550df8,0x110010000211,[.raw 2 0x35f7ff5 8 0x136020135020604]⟩,⟨2,0x17d7663411823eb8,0x110010001112,[.raw 2 0x35f7f57 6 0x13102013302]⟩,⟨2,0x7eecba7854e15602,0x110010000112,[.raw 2 0x35f7fd7 8 0x136020133020304]⟩,⟨2,0x32e336a7b5f9232,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xd444d492286e055c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x220f0e3b35902644,0x110211000011,[.raw 2 0x35f5ff5 8 0x12c022404013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4258.length) := [(0x344107c9dc7786278,1,21),(0x437041cb0d234ee30,1,32),(0xf4a934ff09a63778,3,18),(0x1315347ee43d6d2c,3,28),(0x340f838ad5409008,3,40),(0xdca2dd66879e1ad8,12,13),(0xa54ada41d07274a0,13,25),(0x247e7dae8ca0a680,13,29),(0x3103295db61a85b2,13,45),(0xe3e866a48725d992,13,50),(0x78d0fb524eb9290,14,20),(0x6b11a90932f43740,14,29),(0x230c9e881d9c1a5d0,14,36),(0x25d2d6118a1ed0a9c,14,45),(0x2b7f1fd22c70fe72,14,50),(0xc580ee80dd1a7eec,15,50),(0x32e336a7b5f9232,16,53),(0x7c97a903f4ea64aa,17,52),(0x21ada498b8d086c28,17,56),(0x3d9d777c81a817a4,18,53),(0x43c3735b8da0e17e,19,54),(0x3217f6bb7a2a22c4,20,21),(0xde1dae9792c88f14,20,35),(0x19cf7249524bdafd8,20,47),(0xa7b302cac28da500,20,55),(0x3d10a7fc73f7c3c,21,29),(0x11901f575f1390f4e,21,52),(0x3d94f736403d7170,21,56),(0x280ef4ace2ac258c,22,24),(0x12ac2afbea356770,22,26),(0xf5386b93cb86097c,22,43),(0xfe1b9c91ffa00756,22,49),(0x599f8910e963587c,22,54),(0x24236d812bbfcce7c,23,47),(0x1efb77cb339f3932,23,48),(0x61bf25f159c06c50,23,52),(0x5f1dde2a3db37d84,23,56),(0x80a4c73c9e077e4,24,39),(0x95a98d0c729b086,24,40),(0xc0d187c27c05603c,24,48),(0x3bfe5ff86bb9ff48,24,50),(0xa884b342d124c562,24,51),(0x19416232ef79de64,24,52),(0x71b953676a0ecb94,25,25),(0x145ae2a97bfd414,25,29),(0xa3d3de13b9a05c6,25,39),(0x3619ad4d62ea3b2,25,41),(0x3ff639d18f227466,25,45),(0xbb242e06386163c6,25,47),(0x1bac84687e1f41d96,25,48),(0x89b5180b2b198222,25,56),(0x3ad76a40d7418ef0,26,45),(0x3bbf54baa86f60e6,26,46),(0x2d43a074be6b1928,26,50),(0x147224ee8915f0310,26,53),(0xbbf654416afbc856,27,50),(0x44e0a64278ddd584,29,32),(0xa2d7154bdfea0a,29,38),(0xfe7011468dddafa,29,44),(0xcb8cda9ed7e48c8,29,54),(0x1c9fcebe565c23c2,29,55),(0x304e26e2a4f86b1a,31,56),(0x1ab14781ce40a04a8,32,36),(0x9539161b56454b14,32,52),(0x18b86ad954b21d760,32,56),(0xdf7a5b4032b02de0,33,49),(0x24bafd5b001283ca8,33,56),(0x1378d6193cb707e8,38,50),(0x24de3c43cc14a6,38,52),(0x80daaa0092e5054,39,47),(0x3e3b8081f0d5a162,39,53),(0x284ba48c191b90eb,40,47),(0x1e8d3e1b6c4346aa,40,50),(0x673e02c55472639,40,53),(0xc45d51b2394d9e55,45,54),(0x23c4f28b3e8e3e1fb,46,52),(0x2c63d4a44d30beaf6,48,48),(0x133c444a1aff81ef,48,52),(0x6135d508ec9812e4,49,51),(0x2e249f5b276ce7a96,49,53),(0x6d18319d431b949a,51,52),(0x4936b48294fbb28d,52,55),(0x25e1f2abb51fd1ce8,54,54)]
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
theorem conclusion : AffineWireTree.Solves t4258 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4258

namespace W113Vega13.C00.N4259
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4259
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4259.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x17d20eaf23db4c36e0,0x110201010001,[.raw 2 0x35fddfd 21 0x12f023737372d01270a1f0a1a20180a140a136911]⟩,⟨2,0x103aca6be120748830,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201370132012b020608]⟩,⟨2,0x9e57cb187cce57e84,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x362f33462a95afcdde,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x12381c48ef86675578,0x100100211100,[.raw 2 0x37dfd5f 30 0x12b024b3719334b321930642f322d01280427642332190a15640a01af19]⟩,⟨2,0x3700f1f4cbe4e8cd2,0x1001010101112,[.raw 2 0x1f77757 12 0x1370132012b020608012f02]⟩,⟨2,0xe193648883535c61e,0x1001210101110,[.raw 2 0x1f77757 21 0x3737372d01270a1f0a1a20180a140a136911012f02]⟩,⟨2,0x1cbdc4622189f7f0b6,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020137020404]⟩,⟨2,0x931acf5c5824bc92a,0x210101001110,[.raw 2 0x3dddf57 25 0x12d0219340a2f0a2b0a23021d041a02190418020f060d2315]⟩,⟨2,0x5b35194c54cd27f2a,0x1011010200011,[.raw 2 0x1d77ff5 10 0x137020a04012b020604]⟩,⟨2,0xf416ed34c958c0b44,0x1001210110001,[.raw 2 0x1f775fd 22 0x5a375a2f192e012a02290a1a2e180a17018c11012d02]⟩,⟨2,0x73206b59f8a225b40,0x110011000211,[.raw 2 0x35f5ff5 8 0x136020604013502]⟩,⟨2,0xbdde9e5e1cc96b31c,0x110211000011,[.raw 2 0x35f5ff5 8 0x12c022404013502]⟩,⟨2,0x40475dc8180ab8d10,0x112011000011,[.raw 2 0x35f5ff5 6 0x12c02013502]⟩,⟨2,0x8df8d8a663e1212b4,0x110010000112,[.raw 2 0x35f7fd7 8 0x136020133020304]⟩,⟨2,0x7a3c8b64d269ed46c,0x1001011200011,[.raw 2 0x1f75ff5 10 0x137020604012b020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4259.length) := [(0x2d8b254641652f07e,3,38),(0x851237849af6d65a8,3,40),(0x11ddcb1302d49a03a4,10,31),(0x21654bc8620870ba98,13,13),(0x118136935dd29859cc,13,18),(0xd6cc1a1f8180cff38,13,23),(0x1a014c3f9dbc8f65a0,13,24),(0xdf3507bdadd6c05e0,13,31),(0x22876aebe40c69aa6,13,39),(0x84e6af34360d58e7a,13,50),(0x294d15c51a475a58,14,39),(0x266d818fde6e9dbfce,14,50),(0x2011b71fc9b89834f8,14,52),(0x7587113e46ffa49c4,15,43),(0x20225d9481ba3e21f8,16,26),(0x7587113e46ffa49c4,16,50),(0x983fa39a6b48ac750,16,54),(0x1fb48fc083c6dc136,17,53),(0x8dfcfdd40b0adfc38,18,32),(0x7956cad6780d9c7ec,18,35),(0x11d8df47e0f393c052,18,53),(0x3fa2c823e289f8860,20,24),(0x6368ce4a32cada6c4,20,25),(0x87bc57f8b55cbf580,20,54),(0x17bcd2118f798f3bf6,21,48),(0x5a07f969a83f1e14f8,21,55),(0x120e7c541ada7c494,22,24),(0x1cfe656af2c15e0124,22,49),(0x4bb92f23a12b084ef8,23,35),(0xb0daa18e2f8080f46,23,47),(0x7197fa51f57b4f560,24,39),(0x5b6f4ff63aaea43f0,24,40),(0x9f7e738864e9cdc6,24,41),(0xc74b048a19bc3b520,25,25),(0x20225d9481ba3e21f8,25,29),(0x11056f3200474f850,25,39),(0x2e08c019aca0a7efce,25,48),(0x51735137dd8f0eeaba,25,55),(0x1fc5865f468401ed62,26,52),(0x27214d91c848a14bd0,26,55),(0x983fa39a6b48ac750,29,54),(0x51aa90af20a6309dac,31,47),(0x44c2ee2f172301a90a,31,50),(0x22fdbcd74f82fd1818,32,32),(0x1537a939e88e5112c,32,39),(0x17eb6237673a6dd00,32,40),(0x6d79a81259a52b5b6,32,48),(0x49611cc5cc810b362,33,52),(0x6f160fcc1d63f1a63,38,45),(0x2f0ecf77d231bfa1c,38,48),(0x9e40296d2d40ae5c8,38,53),(0x22d46b9f2dd9e38b05,38,55),(0x146a35fe527481022b,39,45),(0x6acec0b91c82c0fbf,39,47),(0x4d0f6f37fed4bf9b,39,50),(0x5f7d4eb30f7551dbb,39,53),(0x6f3d021c8f64af35c,39,54),(0x626283411ae1071cc,40,45),(0xf11b815671f0c3621,40,47),(0x3dba36684c089ac6e,40,50),(0x58a4932bb01f1c355,41,45),(0x446604a071a9188b1,42,45),(0x69b17dd8b157db32e,42,47),(0x4735090e47525686,42,54),(0x84acfbf9e4b73fccb7,43,43),(0x468f5874c3d2b96831,46,52),(0x62c3870fbf8557fb0a,48,48),(0x8364d1dc963d50441,50,50)]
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
theorem conclusion : AffineWireTree.Solves t4259 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4259

namespace W113Vega13.C00.N4262
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4262
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4262.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x4193b6c4ca244bc,0x110201001110,[.raw 2 0x35fdf57 19 0x12d020534052f0a24021d0219041802160a0f]⟩,⟨2,0x2065aa8880f35dc,0x210101011000,[.raw 2 0x3dddd7f 10 0x1380201340202020106]⟩,⟨2,0x38ad0e6336a22be,0x200100111100,[.raw 2 0x3fdf55f 29 0x12b02193714340a320a2d192c0a24041d0a190216021402100a0e3c19]⟩,⟨2,0x12a3e23d43873f2,0x100100211100,[.raw 2 0x37dfd5f 21 0x12b0205380534052f052d04190216021502140a11]⟩,⟨2,0xcdbce87d7e9b40,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1b79d57a0d3b78,0x210101001110,[.raw 2 0x3dddf57 25 0x12d0219340a2f0a2b0a23021d041a02190418020f060d2315]⟩,⟨2,0xc557e57ad0d68,0x110010001112,[.raw 2 0x35f7f57 6 0x13102013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4262.length) := [(0x14579f69c19f48,1,32),(0x43c1bc25d1ca04,1,38),(0xa47358266e74c98,2,20),(0x83daaa74ac167f4,2,29),(0x1d8079954643920,13,24),(0x2540cc8628eec9c,13,25),(0x33312a13036bc7a,13,45),(0x353515d49de4e84,13,52),(0xc9dc5d0972e90,13,54),(0x875444f71082eec,13,56),(0x15f6f370aa004e0,14,25),(0x2a723e2ed830408,14,29),(0x12fabac74c82a808,14,36),(0xadd64bb52a300b6,14,45),(0x641645382d5689a,14,50),(0xa2f31af75bb90d8,14,52),(0xe77e837f6ceb2,14,54),(0x44282116c2b71c2,15,45),(0x30e03ee345378c,16,25),(0x122132f1468f12c,16,26),(0x2981a174520592a,16,43),(0x478c64c73a4e2c,16,49),(0x1d79baf1ba28e8,16,56),(0x213c3a2c2c46844,18,24),(0x4bb90518681dd0,18,49),(0xb9891dcba0cc0c,21,48),(0xe944b107a5c88c,21,52),(0x418724985f1c950,22,53),(0x31c090e3ccdcb44,23,24),(0xa5bcdc67069f158,23,34),(0x9c467c8b2bab5c0,23,47),(0x192b92d95a9424,24,29),(0xd521db645afbf4,24,31),(0x9733d332b756a,24,39),(0xa2bc29cae39f4,24,40),(0x28e983e3a2b3b5c,24,44),(0x2a82b47ad3ff35c,24,50),(0x8c76d086f919772,24,52),(0xcd3ff7b3d53d7a,24,55),(0x275d39ce8e6582c,24,56),(0x4845cbe39ac328,25,29),(0x30b9f5e9d8aa94,25,42),(0x15ae94fc32026e8,25,47),(0x2baefcc8af1c274,26,34),(0x1acd9a0b08a3de6,26,52),(0x2dc3a71a7bab9e,26,56),(0x4d3d7898571264,27,29),(0x161162a628502a,28,43),(0xec9f7b99969dfc,29,31),(0x16ed5a9617171cc,29,32),(0xab9166c62ce40c,29,33),(0x115dca7e444376e,29,43),(0x18e7507831edcfc,29,44),(0x44282116c2b71c2,29,45),(0x1ee365202c3fcc4,29,49),(0x3e57ecd6af20ce8,29,56),(0x59d960eb6f5b6a,30,43),(0x70e5e5931b77214,32,34),(0x10686722e71964d4,32,36),(0x57552a658565b64,32,52),(0x3781f0b881c3184,32,53),(0xd3dc3cb8ad70168,33,34),(0x3f86a009360a9b0,33,36),(0x1ac4cd7ae0959e,33,43),(0x4c68fa42cba086c,34,45),(0x15053ad1dcc0a60e,34,54),(0x84151a229b068f8,36,55),(0x135435510a8753,38,50),(0x1829b71998fbef,39,43),(0x4b72267f8f80aa,39,53),(0x390614f8ea8273,40,49),(0x3aba9661f45efb,40,50),(0x42bb78c9f4abc4,42,48),(0x7ed75d437c132b3,43,43),(0xf505ac8af1d1fa,45,46),(0x3cc2f1974617308,46,49),(0xa403c7f0c1c9587,46,50),(0x130a533a157345f0,46,52),(0x8bb15c6749820d8,47,52),(0x10c65c79033e47f7,47,54),(0x719e7dbbb0cedde,48,48),(0x38af44696bcec8d,49,49),(0x2296ac1b5f4c13c,49,56),(0x38e6e1fd2c18bed,50,55),(0x242bc48be904bd,55,55)]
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
theorem conclusion : AffineWireTree.Solves t4262 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4262

namespace W113Vega13.C00.N4263
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4263
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4263.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x290c5af4010f5340,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1380137012b06012c02]⟩,⟨2,0x2a77b375495130128,0x200100111100,[.raw 2 0x3fdf55f 29 0x12b02193714340a320a2d192c0a24041d0a190216021402100a0e3c19]⟩,⟨2,0x1911add54d2fda8fc,0x100100211100,[.raw 2 0x37dfd5f 21 0x12b02053705340530052d021d0419021602150a11]⟩,⟨2,0x1f448adac8b634f6,0x110101011002,[.raw 2 0x35ddd7f 10 0x1360131012f06013802]⟩,⟨2,0x3f31767ca43d0b7c6,0x110101010002,[.raw 2 0x35dddff 10 0x12f0201380136013106]⟩,⟨2,0x3f4e19ef4dbee2ac,0x1001010101112,[.raw 2 0x1f77757 10 0x1380136013106012f02]⟩,⟨2,0x9cdd897cf224c19c,0x110101211000,[.raw 2 0x35ddd7f 25 0x1e37053419300f2d052c142b1e23061d041c0a192815013802]⟩,⟨2,0x1e933cd2974fd2512,0x110201001110,[.raw 2 0x35fdf57 19 0x12d020534052f0a24021d0219041802160a0f]⟩,⟨2,0x91fcb9246cfc6844,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c0201380137012b06]⟩,⟨2,0x137f3846e629f6826,0x1201010110001,[.raw 2 0x1f775fd 25 0x19340a2f0a2b0a23021d041a02190418020f060d2315012d02]⟩,⟨2,0x8f32d991c452a5b6,0x1001010200111,[.raw 2 0x1f77fd5 25 0x138021e37053419300f2d052c142b1e23061d041c0a192815]⟩,⟨2,0x5aba0dfde8e79376,0x110211000011,[.raw 2 0x35f5ff5 8 0x12c022404013502]⟩,⟨2,0x290dce4e4d89bf0c,0x112011000011,[.raw 2 0x35f5ff5 6 0x12c02013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4263.length) := [(0x34b34a912c0308834,1,32),(0x6da494c2c9df103d4,2,20),(0x7a334848958b4aef2,4,54),(0xce0755de4cb76e448,10,54),(0x5b0a59bb7644b13c,13,23),(0x1759e99452efabc58,13,25),(0x953d44d2fa749f318,13,36),(0x57dfe02ca923bd446,13,45),(0x9588e1f5588f0e35c,13,49),(0xb36ca5d2d4a1b4b18,13,52),(0x8c3f005944704ec80,13,54),(0x87cb293331afb80c,14,29),(0x710fa5f497e0e0acc,14,36),(0x12fca7b5d6cedcb4c,14,49),(0x250595cb0a5bb64c2,14,50),(0x92b98cad59f888a8,14,52),(0xd358c830f5bab1f0,15,25),(0x62c7bba0c42559b30,15,45),(0x17282ca6f0ceb9998,16,24),(0x887188e3ee7cf632,16,43),(0x10d067844a662bb4c,16,47),(0x1cc93ab2e91ab6d74,18,35),(0x2f5bef92ca51e014,20,32),(0x2567308c34e0a16d6,20,47),(0x4dd8fdedfc8f3a4a,21,48),(0x4c16795d4b85a1eb4,22,35),(0x29dfa6905be5d3b40,23,24),(0x5a0c1daa07c2b0c14,23,35),(0x5cf825d013a3e72e6,23,47),(0xc11fecbcb594116a,23,48),(0x17d5339b46427f820,23,50),(0x9c56b645eb8f08ce,23,55),(0x2f85fea75928cd474,24,25),(0x57b5e4724b880ee88,24,29),(0x11edc2219dcd5d70,24,39),(0x34a1fb18b3a8a232,24,40),(0xa4977e32e375fc882,24,52),(0x603b133d6c721c186,24,55),(0xf46a6f50d13bfb3c,25,25),(0x3abed78603d37636c,25,29),(0x14d5c1cb6f45038a,25,41),(0x22d9e37bc46296578,25,43),(0x1c27ee921c154d54e,25,56),(0x3a988d31efb5eb3d4,26,43),(0x33eb395fd7297a428,26,49),(0x1f2c2c8bdd07054a,29,38),(0x887188e3ee7cf632,29,43),(0x4da8111f4249735a8,29,44),(0xb409cd9266c9c5b36,29,45),(0xc11fc42723514c6da,29,47),(0x3a72d647a263aa994,29,49),(0x306ad73f1c443e9b0,29,55),(0xb572f838530304d80,32,36),(0x39a052884f11f40a0,32,45),(0x94f479564d6a5be9e,32,52),(0x1632d4f3d1da2ebea,32,54),(0x3407733809b940714,33,55),(0x1e513e80278e6494,35,52),(0x13289acb9d45d81038,35,54),(0x158c3608f6ce8a834c,36,47),(0x920c0e056dd84d40c,36,55),(0x744c4fec36c7771,38,48),(0xea261b517cfb352,38,50),(0x2bad7de9e4aa30f0,39,47),(0x1966a8b9f4f798e3,40,49),(0x79a655d3f6d3c80,40,50),(0xea75d0b6c058faab3,43,43),(0x3ff71e4e5cd831875,45,53),(0x378f25ad4b36f3299,46,49),(0x8d9347cd8fdfbff63,46,52),(0x83b8919150e546e98,46,54),(0xd3fae2d955e730584,47,52),(0x28d1fdf8646e1652b,47,55),(0xa4d0bf1cc7d5c0730,48,48),(0x7947368eef090504,48,52),(0xe31b2ceaa27e0a46,48,54),(0x42616653564035e4b,49,49),(0x2703bceaf262d60ac,50,50),(0x8182c418764135ef6,50,52)]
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
theorem conclusion : AffineWireTree.Solves t4263 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4263

namespace W113Vega13.C00.N4264
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4264
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4264.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x56ed9ba9472438a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2567d4d5eadde4c,0x110201010001,[.raw 2 0x35fddfd 25 0x12f02053705360a3405320f2d0a2402190618021414011415]⟩,⟨2,0x276af9c6554276e,0x110101010002,[.raw 2 0x35dddff 12 0x12f02013701360131020c08]⟩,⟨2,0x3678c48aaa14b6,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1549f6a172d6eb6,0x110201001110,[.raw 2 0x35fdf57 19 0x12d020534052f0a24021d0219041802160a0f]⟩,⟨2,0x1115235c98a28a8,0x210101001110,[.raw 2 0x3dddf57 25 0x12d0219340a2f0a2b0a23021d041a02190418020f060d2315]⟩,⟨2,0x9f2919ccc6457c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xa8eca875e8bde6,0x1001210101110,[.raw 2 0x1f77757 25 0x53705360a3405320f2d0a2402190618021414011415012f02]⟩,⟨2,0x53c04318ce91ee,0x110010002111,[.raw 2 0x35f7fd5 6 0x13102013602]⟩,⟨2,0x174fbf08ea78cf8,0x1201010110001,[.raw 2 0x1f775fd 25 0x19340a2f0a2b0a23021d041a02190418020f060d2315012d02]⟩,⟨2,0x5aa42a85cf13a0,0x110211000011,[.raw 2 0x35f5ff5 8 0x12c022404013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4264.length) := [(0x477c75289aad59c,3,26),(0x2ee729d728fb1e6,3,46),(0xf2fab1da5c6a74e,4,52),(0x6dce8983d97f6ca,4,54),(0xb78da84edd1800a,12,50),(0x266e42321c43178,13,24),(0x5be810c919f5708,13,25),(0x20f4fe963eb24c4,13,29),(0x90ee15cdea6ba10,13,36),(0xb00d2fa1dd9653e,13,45),(0x9b2a5a278383ed0,13,49),(0xb328532a15d7ed8,13,52),(0x99dc2fcd286c840,13,54),(0xb59f76fbbff3e8,14,20),(0x12a1bd37a686944,14,29),(0x717382f551693d0,14,36),(0x20a27a5bd63ae84,14,45),(0x3cf05267da5570a,14,50),(0x45d5cc0be697b74,14,52),(0x220b7ad6aa4cf1c,15,36),(0x2dddcf267947e44,15,45),(0xa25686f88642be,15,54),(0x28afd93e565c3b4,16,24),(0x436b6628bcbe10,16,25),(0xffdec9a8359e3a,16,43),(0xb8267cbb1569204,18,35),(0x4a47b0f1da84922,18,47),(0xb5a46a5899d3f2,19,43),(0xc7c5b48d42c050,20,24),(0x87176f97035138,20,25),(0x167b8bae29def68,20,43),(0x2ccb3fe2b7f010,21,45),(0x2ed42b15e4a1694,22,43),(0x193a236620c8184,23,24),(0x203e3cf312abba8,23,35),(0x71716748a7a429c,23,47),(0x3f7483f6a5e78f0,24,25),(0x40b4d2cf504d78c,24,29),(0x20b50955a0ee10,24,39),(0x2b59910aff65d8,24,40),(0xe571e3b5d970772,24,52),(0xa2a81bc1d7b6396,24,54),(0x5b2e554b883bf8,25,25),(0x103bc5fe34f3f40,25,29),(0x76334a5ed42f9c8,25,34),(0x30c7d1fecc329fc,25,43),(0x291fa02cdcdf844,26,49),(0x32e108b790aa96,28,43),(0x85db80bddee4ad8,29,45),(0x6b1ed45aece5c22,29,47),(0x1aa421933402f7e,31,47),(0x608619cd566ca6,31,53),(0xdd34e3431472eb4,32,34),(0x11adb1a5b9303ef8,32,36),(0x172afb05732eddc,32,48),(0x56e4246efdcd502,32,52),(0x78155f111602a62,32,54),(0x246a1e2b0ebeb5a,32,55),(0x16eab838baa91a8,34,43),(0x7ea9cbbcb019cd8,35,54),(0x11cfca0abee6b5b2,35,55),(0x9f6275f2feffc3,38,45),(0x830c995d2d27c5,38,50),(0x21b4ade83fff04,38,55),(0x1e9b6ad2720e5b,39,55),(0x60f8ee4456dd76,40,47),(0x263cea3e9ca7a3,40,49),(0x6faa3c7809d27d,40,50),(0xc4970cdf6af5368,43,43),(0x3a130cbcd3a2b72,43,54),(0x271fb67e0b43e7d,45,53),(0x5d7bfc37417ca7b,46,49),(0x258e1a846b2e4b,46,52),(0xf27ac06add55c28,47,52),(0x5a5d2b9a928ee71,48,48),(0x3bbf2e01d4c5eeb,48,55),(0x15a8cacf732c58a,49,53),(0x20c17c68eff8edd,50,50),(0xaed01c96a14539d,50,52),(0x196f2361af0c0e6,52,53)]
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
theorem conclusion : AffineWireTree.Solves t4264 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4264

namespace W113Vega13.C00.N4267
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4267
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4267.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x46c4e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x586fc,0x110201001110,[.raw 2 0x35fdf57 19 0x12d020534052f0a24021d0219041802160a0f]⟩,⟨2,40560,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,42209,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1fe0e,0x121001010011,[.raw 2 0x377ddf5 8 0x136020130020c04]⟩,⟨2,31807,0x20110101100,[.raw 2 0x3fd775f 8 0x130020136020c04]⟩,⟨2,15407,0x10110201100,[.raw 2 0x3dd7f5f 23 0x130020a370a360534052b0a23021a041904120a011413]⟩,⟨2,87338,0x110010001112,[.raw 2 0x35f7f57 6 0x13102013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4267.length) := [(825,0,0),(2519,0,1),(2411,0,2),(2168,0,3),(2037,0,4),(2032,0,5),(2016,0,6),(2119,0,7),(2043,0,8),(2090,0,9),(1872,0,10),(2259,0,11),(1820,0,12),(704,1,1),(1890,1,2),(2515,1,3),(2282,1,4),(2279,1,5),(1741,1,6),(2262,1,7),(1874,1,8),(1625,1,9),(2331,1,10),(2192,1,11),(2151,1,12),(0x25388,1,47),(885,2,2),(1663,2,3),(2178,2,4),(1967,2,5),(2417,2,6),(1855,2,7),(2333,2,8),(2538,2,9),(2285,2,10),(1680,2,11),(7754,2,12),(76526,2,20),(0x15c549,2,29),(0x7626a5,2,34),(0x4083b,2,36),(517,3,3),(2216,3,4),(1448,3,5),(2997,3,6),(2064,3,7),(2283,3,8),(2847,3,9),(2104,3,10),(1651,3,11),(2453,3,12),(0x281e9d,3,24),(0x550191,3,35),(0x1c0ec0,3,46),(0x475bdb,3,47),(0x54cd5,3,48),(0x77aa5,3,50),(0x14f9f9,3,52),(0x272973,3,54),(0xe0370,3,55),(1215,4,4),(1767,4,5),(2055,4,6),(1978,4,7),(1838,4,8),(2033,4,9),(1997,4,10),(2452,4,11),(2073,4,12),(988,5,5),(2525,5,6),(2065,5,7),(2442,5,8),(2453,5,9),(2006,5,10),(1707,5,11),(2394,5,12),(674,6,6),(2190,6,7),(1787,6,8),(1366,6,9),(2074,6,10),(2535,6,11),(1715,6,12),(0x13c8f1,6,29),(0x3a7a2c,6,34),(38101,6,52),(0x1463a0,6,53),(1243,7,7),(1702,7,8),(1831,7,9),(2045,7,10),(2248,7,11),(1933,7,12),(1213,8,8),(2172,8,9),(2095,8,10),(1916,8,11),(2125,8,12),(800,9,9),(2066,9,10),(2371,9,11),(2142,9,12),(960,10,10),(2245,10,11),(2082,10,12),(938,11,11),(1995,11,12),(793,12,12),(0x26866e,12,46),(8402,12,47),(0x565ae,12,52),(19874,14,50),(9595,23,55),(0x28e6a,24,45),(0x5f327,24,47),(0x34af8,24,48),(0xaf19d,24,50),(0xc3fa0,24,51),(0x79bb0,24,52),(0x96bcc,24,53),(0x2c3cd,24,55),(12962,25,29),(47949,25,45),(32337,25,47),(61436,25,48),(0x4c19d,25,52),(66726,25,53),(0x4ea76,25,54),(0x75579,25,55),(0x5444a,26,48),(0x37853,26,52),(0x25031,29,45),(0xbc4ce,29,47),(92455,29,50),(0x5721f,31,50),(0xf3d6c,32,36),(20189,32,52),(0x4584b,33,52),(76979,34,43),(0x16940f,34,45),(0x16a2c3,34,47),(0x29c36,34,51),(0x56669f,35,36),(0x1e7c59,36,45),(0x1c9998,36,47),(0x6c925,36,55),(0xd7b49,43,48),(0x10a4ac,45,50),(0xf48e9,45,53),(0x10fded,45,55),(0x21474,47,49),(0x3ed02,47,50),(0x1aafa8,47,52),(0x968d8,47,53),(0x7bfb7,49,50),(0x451b7,50,50),(0xbf406,50,52),(0x10cab3,50,53),(0xbed8d,50,55),(0x224af,51,53),(0x2fc31,53,54),(0x6d9d4,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1103,![3,-6,7,-15,-24,-4,6,-2,19,-11,-13,6,40]),(209,![31,-40,-17,24,1,18,-18,3,-11,-27,14,8,10]),(0x23b1f,![2,-2,-4,-2,3,-3,3,2,1,2,1,-3,2]),(1282,![4,-28,-1,-7,-40,29,-5,20,22,-19,2,-24,11]),(43912,![1,0,-1,1,2,4,-1,-2,-2,0,2,-3,-1]),(268,![16,-3,-35,-17,8,-12,22,40,-26,-15,9,-2,-6]),(594,![11,-1,-7,4,4,20,-7,-12,-5,26,10,-21,-40]),(62948,![1,-4,-1,0,-1,2,-1,4,1,-3,1,-2,0]),(155,![10,-40,-7,3,-12,19,-10,36,6,-32,14,-22,-3]),(251,![19,1,-36,-40,8,-20,37,17,-4,18,10,-20,12])]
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
theorem conclusion : AffineWireTree.Solves t4267 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4267

namespace W113Vega13.C00.N4268
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4268
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4268.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x39067,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,74951,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x44049,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d020137020c04]⟩,⟨2,13162,0x110201001110,[.raw 2 0x35fdf57 19 0x12d020534052f0a24021d0219041802160a0f]⟩,⟨2,46136,0x1020110101100,[.raw 2 0x1fd775f 8 0x130020c04013602]⟩,⟨2,64044,0x210101001110,[.raw 2 0x3dddf57 23 0x12d0205360f34052f052b021a02190218020f020d1413]⟩,⟨2,0x199bd,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,85157,0x121001010011,[.raw 2 0x377ddf5 8 0x136020130020c04]⟩,⟨2,49952,0x1121001010011,[.raw 2 0x177ddf5 8 0x136020c04013002]⟩,⟨2,49529,0x110010001112,[.raw 2 0x35f7f57 6 0x13102013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4268.length) := [(1645,0,0),(4409,0,1),(3493,0,2),(3696,0,3),(4685,0,4),(3225,0,5),(4690,0,6),(4805,0,7),(4152,0,8),(4279,0,9),(4411,0,10),(3439,0,11),(4029,0,12),(1335,1,1),(3922,1,2),(5033,1,3),(2926,1,4),(5050,1,5),(3557,1,6),(4416,1,7),(3657,1,8),(3068,1,9),(4454,1,10),(4620,1,11),(4029,1,12),(1846,2,2),(4206,2,3),(4280,2,4),(3705,2,5),(4104,2,6),(4803,2,7),(3936,2,8),(3778,2,9),(4294,2,10),(4049,2,11),(3991,2,12),(0x45d18,2,20),(0x1158ec,2,29),(0x7b5374,2,34),(0x10d107,2,36),(1728,3,3),(4457,3,4),(4110,3,5),(4701,3,6),(3637,3,7),(4110,3,8),(4541,3,9),(4003,3,10),(3048,3,11),(3982,3,12),(25401,3,14),(0xfc421,3,24),(4750,3,38),(0x48bdec,3,47),(0xd159d,3,48),(1498,4,4),(5314,4,5),(3967,4,6),(3842,4,7),(4262,4,8),(3087,4,9),(4732,4,10),(3466,4,11),(4078,4,12),(0xdac50,4,45),(1664,5,5),(4054,5,6),(4286,5,7),(3349,5,8),(4401,5,9),(3823,5,10),(4421,5,11),(3962,5,12),(1541,6,6),(3718,6,7),(3635,6,8),(3772,6,9),(3709,6,10),(5487,6,11),(4106,6,12),(0x7783e,6,20),(0x12c307,6,29),(0x441f4,6,34),(1443,7,7),(4338,7,8),(4568,7,9),(3371,7,10),(4143,7,11),(4093,7,12),(2158,8,8),(3932,8,9),(4013,8,10),(4610,8,11),(4097,8,12),(1743,9,9),(4161,9,10),(4629,9,11),(4067,9,12),(1959,10,10),(4271,10,11),(4102,10,12),(59949,10,25),(0x67883,10,55),(1060,11,11),(3968,11,12),(2026,12,12),(0x587c9,12,13),(0x32d79,12,23),(0x4376b,12,33),(0x90ec8,12,36),(0x170c7f,12,46),(37568,14,36),(0x4ffa0,14,45),(0x20e68,14,50),(0x43b63,14,53),(0x2670f,14,55),(90229,21,45),(0x388c0,22,43),(0x22530,22,45),(0xd7d72,24,47),(0xf796b,24,50),(0x77a91,24,51),(0xa860b,24,52),(0x58922,24,53),(0x21252,24,55),(69917,25,29),(0x67ef7,25,47),(0x6762e,25,50),(0x66551,25,52),(0x3f335,25,54),(70437,26,45),(0x5f452,26,52),(0x84de8,27,45),(0x117672,29,47),(0x34b0c,29,50),(0x10f18d,32,36),(0x622c8,33,45),(29516,33,50),(0x374ed,33,52),(0x5d55e,34,35),(0x57b87e,35,36),(0x16a6bf,35,45),(74073,36,46),(0x9dc93,36,47),(0x1771cf,36,48),(0x30e55,36,50),(2025,38,53),(7505,38,55),(0x38d78,43,48),(0x5e5d6,43,51),(0xd3ec6,43,55),(0x52371,45,49),(0x5fee6,45,54),(0xc2efa,47,50),(0x1cd3f2,47,52),(0x158416,47,53),(0x399f6,48,51),(0x1591c6,48,55),(0x1256f2,50,50),(0x1161ac,50,52),(0x11adc1,50,53),(0x1b6f67,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(62,![30,-2,25,-24,-40,24,-4,-19,31,-5,-16,-20,1]),(6286,![0,1,1,1,2,4,-1,-2,-2,-3,3,-3,0]),(638,![22,-35,1,26,-12,5,-36,6,-4,-30,1,40,2]),(40,![16,21,16,1,24,-4,-16,-40,-10,19,-18,22,1]),(5771,![2,-3,1,1,-4,4,0,-1,1,-2,1,-2,0]),(512,![17,-34,14,9,-39,40,-1,-10,8,-16,12,-16,0]),(66915,![1,-1,1,4,2,1,-2,-4,-2,2,0,3,0]),(369,![34,-34,-7,-3,23,-40,-14,0,36,-19,28,3,10]),(623,![16,-28,15,-11,-40,8,-15,15,32,-19,-8,-5,0]),(528,![8,-13,15,29,23,31,-27,-14,-15,-40,24,-5,0])]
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
theorem conclusion : AffineWireTree.Solves t4268 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4268

namespace W113Vega13.C00.N4269
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4269
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4269.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x60ae3fff6034851870,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x7be8bd234e2e493f42,0x110201010001,[.raw 2 0x35fddfd 21 0x12f02053605340a2d021d021a0219021802140a11]⟩,⟨2,0x184d69dca8cf1f335c,0x1000210101100,[.raw 2 0x1ff775f 22 0x13602012a01290128012701261421461d141a01af11]⟩,⟨2,0x13cb10f74df77b9aae,0x110201010011,[.raw 2 0x35fddf5 10 0x12f0201040136020904]⟩,⟨2,0x48439ca4449942d0ce,0x210101001110,[.raw 2 0x3dddf57 23 0x12d0219340a2f0a2b0a220220041a02190418080d2313]⟩,⟨2,0x7a0a13d2f0b9107d8,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1c94b0eeff023021d4,0x1000120101100,[.raw 2 0x1fdf75f 19 0x136020535052c0220021d021a0218020d0a0f]⟩,⟨2,0x20148efc21124f52f2,0x1201010110001,[.raw 2 0x1f775fd 23 0x19340a2f0a2b0a220220041a02190418080d2313012d02]⟩,⟨2,0x230af5a56f2c12fa66,0x110021000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x11e6b9c4f04d68c0a4,0x111021000011,[.raw 2 0x357dff5 8 0x12c020136020404]⟩,⟨2,0x3f461075d7087d024,0x210011000011,[.raw 2 0x3df5ff5 23 0x1350205340532052d0a2b0a23041d04180211140c0f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4269.length) := [(0x75d6e3a907cf9cd334,2,16),(0x1306d83a0980adefb10,3,13),(0xacd54bf29b2f116d8c,3,24),(0x4ef9dcf421fb19a50,3,38),(0x9e7079081594572864,4,18),(0xbf46ad280468a159a8,6,29),(0x8b7688eb02e70975bc,12,14),(0x5ad98bb541c49cdeb8,12,33),(0xc23ac22d8604bc3a0,13,18),(0x67dcfd8d2a51d120a4,13,25),(0x1921c33f8bff4272b4,13,26),(0xb9e6f224915b7e23c8,13,45),(0xe4fa5befa8d714216a,13,52),(0xe5d4aedf67451de98,13,53),(0x2cc36c52a2679e272c,14,29),(0xf840b48d221610f32,14,45),(0xcacd740a2326db3156,14,50),(0x21c584a7e4ee4beac4,14,52),(0x55b727dea7eff04556,14,53),(0xeed7974cc0a065d18,15,25),(0x3e2aed56103a9631e6,15,54),(0xc707f9e56c6b8180e,16,43),(0x1007434ea506776cc2,16,45),(0x17bcdb307e539bec5c,17,29),(0x1cfe844343e55f8348,18,24),(0xa77bdeb8fe8947fc28,18,35),(0x4e974ee9ae3951c5b0,18,46),(0x113041e52aea7eeb766,18,47),(0xa43f5926f9188f708,18,50),(0x74c4896c6c067b78c4,19,35),(0x4af1a98fa9bdc9bea4,20,24),(0x974e2bbf1b9bb4bcc,21,22),(0x3c477acd7bf45f794,21,34),(0x1a6401aee553674ce4,21,47),(0xffbe369267c6b8a78,21,51),(0x2a99fc7dcc78be0c5c,21,54),(0x39c9242af07c0bce08,22,32),(0x16791bcaff57b5316,22,47),(0x1aefeb71da982f503c,23,24),(0xed43186a8b2df0b4d4,23,35),(0x699c53ec0686c7d44,23,47),(0x2db57e59f32af66df4,24,25),(0x29bce312db840b89fc,24,29),(0x4669ccc4eece913f8,24,39),(0x7d9ffe6a1782d6cb88,24,52),(0xeed7974cc0a065d18,25,29),(0x20d1d172459142bc6,25,38),(0xf7df9886b711c784,25,41),(0x2d1080beb1a07fa0d4,25,43),(0xe0d01f79f0f50a088,25,52),(0x604af8dd6d7813468,26,35),(0x969d76c046340f11cc,26,43),(0x17bcdb307e539bec5c,27,29),(0x2d2c95cd469906300,28,47),(0x46738ae91627244cc4,29,32),(0x4b754f7cbe16c06e6,29,38),(0x12da0cab797007cfc2,29,45),(0xf785e60b3a816747e4,30,35),(0x1146cc26a69d367b196,31,47),(0xd1768ded20c53e7c,31,50),(0x550ff668278847787c,32,34),(0x37a73aa7edc616fc2c,32,43),(0x168a417bb2b78fa30,32,51),(0x8fb007aa2078bf542a,32,52),(0xe5785f8e5b63c7af78,33,35),(0x1018885a5a7f7e49b2,33,46),(0x140a6accd110cd447a,33,52),(0x138ec6c57ed174f940,35,42),(0x6c3acd7f0582eba66,38,45),(0x68e98332f1809fd8d,38,52),(0x206b5d3c1bcf2489ab,38,54),(0x5b2fde25a0dcb6182,39,43),(0x122d5294937709ccb2,39,45),(0x123d9e76f77f22a7b4,40,50),(0xaebc9be7197d6ec866,46,49),(0x92ca0dd671d25aa011,47,47),(0x43a6cc01d623d0de1c,48,48),(0x12380f25c6252f345a,48,51),(0x5b45098d1c3dba2b7a,49,50),(0x65176f2a6600cd0e43,50,52)]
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
theorem conclusion : AffineWireTree.Solves t4269 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4269

namespace W113Vega13.C00.N4273
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4273
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4273.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x4e553d79e6f6466,0x110201010001,[.raw 2 0x35fddfd 10 0x12f0201340202020106]⟩,⟨2,0x3bd39002f3850cc,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1ca67929cabdcde,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b021434142f0f2d1423021d0819061608150210040d2315]⟩,⟨2,0x88ec2d5211680,0x1001210101110,[.raw 2 0x1f77757 10 0x1340202020106012f02]⟩,⟨2,0xf3a9da27de366,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x3c890c03a54e84,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xad5633f09bfd90,0x10210101100,[.raw 2 0x3df775f 10 0x130020133020c020106]⟩,⟨2,0x15a450aec27c9f4,0x1001210101100,[.raw 2 0x1f7775f 10 0x134020204012f020104]⟩,⟨2,0x116379c8ac03be,0x210010001111,[.raw 2 0x3df7f55 21 0x1310205340a320a23041d02180211020e140c0f11]⟩,⟨2,0x15c4ab229688194,0x110020001111,[.raw 2 0x35fff55 21 0x13102053505340532052f041902180214020e0a11]⟩,⟨2,0x6c5a2ddcb3bd30,0x1011011200011,[.raw 2 0x1d75ff5 25 0x1434142f0f2d1423021d0819061608150210040d2315012b02]⟩,⟨2,0x41b81197fa9410,0x101201010011,[.raw 2 0x377ddf5 10 0x1330201040130020c04]⟩,⟨2,0x3b7a4f7465d46,0x11010201111,[.raw 2 0x3d77f55 23 0x5330a30052d052c0a23021d041a04160f110132020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4273.length) := [(0x2b89936c2f35896c,4,52),(0x7492ed7f507dac2,10,51),(0x5ce1634e1920e78,12,13),(0x2dcfd274c741a44,12,14),(0x28d1980b35f7f8,12,17),(0x107c2b8a69fcc00,12,19),(0xf76fcfec8fce,12,39),(0x43a1a6228b4b6fc,13,26),(0x208b8a8b6caca48,13,36),(0x10b415acfbf99b6,13,45),(0x631a8a8a14b1822,13,49),(0x5533e40318e80de,13,51),(0x88cf6fb63b7ab70,13,52),(0x10c8213e046cbb4,14,14),(0x8428c7fc1e749c,14,24),(0x4877f69308c018c,14,53),(0xd4f8481b3f148,15,36),(0x23281697fefe610,16,26),(0x413bd6e4c56970,16,43),(0x90f0d076788e6c,17,26),(0x37007518cb1a488,18,46),(0x80126d28d3bdc8,18,47),(0x5a3e9427516d196,18,53),(0xd48c60492a1484,19,45),(0x2ce8da55161890,20,25),(0x71b589317b16794,20,45),(0xe43bfef7f8a068,20,50),(0x460fc2870eae44,21,21),(0x1c86f13596f0e60,21,22),(0xff585787b8f3f8,21,35),(0x16e7e93a63a0d22,21,48),(0x2336c4659fa88c2,21,50),(0x34e6c980255b0ec,21,52),(0xb3374751e9f2b0,22,23),(0x2a4eec140b80f3c,22,47),(0x1a0b1d6094fa1d6,22,48),(0x69005cea137ecc,22,50),(0x2f419e817a5478a,22,51),(0x589c3646fd3580,23,25),(0xc030a1440596754,23,35),(0x371ad2402e67b28,23,47),(0x5a45c797873c078,24,25),(0x70bd758865ca5a,24,39),(0x1fccd647695fa50,24,49),(0xd6918025747bf0c,24,52),(0x1d0dbf3f26b8390,25,25),(0x1b875267b344b80,25,29),(0x19913ed15adf698,25,32),(0x497f0c51049d93c,25,33),(0xa262fe7c2c5530,25,52),(0x5910f8c5b9e340,26,29),(0x1a20feef3c137b8,26,32),(0x1f5b777a689488,26,39),(0x115303f3400bb6c,26,45),(0x3bcdfaee74b9ce6,26,50),(0x60047e2e7648da,26,52),(0x246c454ce51e8e,29,45),(0x3b4939bd609fba6,29,50),(0x18e15a9e3805caa,29,51),(0x4351e19df3b0b0,30,43),(0x15d67cbb8e26388,31,35),(0x81478045674ff6,31,46),(0x1a1fcbe41a575b8,31,47),(0x5dfc1c72f905e50,31,53),(0x6f3ff0e643d15b4,32,36),(0x1cdec180e51d754,32,43),(0x787982c4e35ff4,33,33),(0x494c83ee0b9c3a,36,40),(0x20f7bcff19c9a4,36,41),(0x991649fa48f82b,38,45),(0xb3bf112129f922,39,45),(0xaad05ac675fee9,41,45),(0x16813be6d55d0761,43,43),(0x260a1da16374ebc,46,49),(0x7d71937df2b7f4b,47,47),(0x4a19d9204853fed,48,48),(0x3f016b7185935e7,49,49),(0x428d4d581f993dd,49,53),(0x57d06dcda7b3235,52,53)]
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
theorem conclusion : AffineWireTree.Solves t4273 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4273

namespace W113Vega13.C00.N4274
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4274
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4274.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xae3b5251ed566,0x110101010002,[.raw 2 0x35dddff 10 0x12f0201350203020206]⟩,⟨2,0xcc2c754d7660e,0x110201010001,[.raw 2 0x35fddfd 21 0x12f023735372d01270a1f0a1a20180a140a136911]⟩,⟨2,0x33824c01a577a8,0x200100111100,[.raw 2 0x3fdf55f 23 0x12b0223350a340a2f232d01280a23100e100d0a034b13]⟩,⟨2,0x5a1f9d32b144c,0x1001010101112,[.raw 2 0x1f77757 10 0x1350203020206012f02]⟩,⟨2,0x143e7cada7d6a0,0x110201000011,[.raw 2 0x35fdff5 26 0x135012f012d06012a01290128012701261421141a461801af11]⟩,⟨2,0x667b82ddc3c7a,0x1001210110001,[.raw 2 0x1f775fd 22 0x5a355a2f192e012a02290a1a2e180a17018c11012d02]⟩,⟨2,0x7a64ba45f17a0,0x1211011000011,[.raw 2 0x1d75ff5 23 0x23350a340a2f232d01280a23100e100d0a034b13012b02]⟩,⟨2,0xcf48541bd9a26,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩,⟨2,0x829cb72f2b88a,0x1001210101100,[.raw 2 0x1f7775f 10 0x134020204012f020104]⟩,⟨2,0x594f4815fe410,0x110101211000,[.raw 2 0x35ddd7f 12 0x132020a0203060135020204]⟩,⟨2,0x4c0b3ee8ab288,0x210101001110,[.raw 2 0x3dddf57 27 0x12d020a350534053305310a2f0a2b14230418020e040d0a0c0f17]⟩,⟨2,0x20bd764a971a0,0x110020001111,[.raw 2 0x35fff55 21 0x1310205340532052f052d021904180215020d0a11]⟩,⟨2,0xc8819c25a489c,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020135020404]⟩,⟨2,0x3e3f69dc3f4d0,0x1011010200111,[.raw 2 0x1d77fd5 12 0x135020a0202060132020304]⟩,⟨2,0x13e937682db26,0x1001010210011,[.raw 2 0x1f77df5 16 0x1350204040134012f012d022302020a]⟩,⟨2,0x4337e52dcbace,0x1001011200011,[.raw 2 0x1f75ff5 10 0x135020604012b020a04]⟩,⟨2,0x64789a3cbcaa8,0x100101210000,[.raw 2 0x37dddff 22 0x13202012a01290128012701261421141a461601af11]⟩,⟨2,0x3140eb331ac44,0x100101211000,[.raw 2 0x37ddd7f 12 0x1320203040135020a020206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4274.length) := [(0x9e3211d1027c,3,38),(0x48a3fb99d8dc0,3,40),(0x26e7a229a79020,12,14),(0x4c7ef46bb6ec40,12,26),(0x26d0cb9659c2d0,12,33),(0x1e1f9b6bdb30a0,13,13),(0x339680e722b50,13,14),(0xd76ad69640bf0,13,18),(0x19ffed666c378,13,23),(0x12f0c925930e8,13,25),(0x28ae2f33188ec,13,26),(0x153e9aa4ebf590,13,31),(0x8782c2005e87c,13,45),(0x9b9e88a69e408,13,51),(0x47662db52b6d68,13,52),(0xdeec51e82a250,14,14),(0x5b94228d8c844,14,33),(0x4061f56f3adb60,14,52),(0x3e3f69dc3f4d0,15,24),(0x40e0a3957abe8,15,26),(0x3e3f69dc3f4d0,16,32),(0xae9c9589b5eea,16,46),(0x49150a92910,17,33),(0x118ee302f5d68,18,46),(0x1eb1bc6ca2ed58,20,35),(0x36a99653cbe98,21,21),(0x118ee302f5d68,21,47),(0x1373d114d3c810,21,48),(0x1b0b57a375ba4,21,52),(0x263f7a35db7620,22,48),(0x14dd542181d3e8,23,47),(0x29af6daa6622e,24,38),(0x4f025fa677e84,24,39),(0x3a19af6817ae4,24,40),(0x1e688df6369a4c,24,50),(0x2f38bdebffe4a0,24,52),(0x64535b6f5aedda,24,53),(0x2df1f87f8e14c,25,25),(0x135610316cb218,25,29),(0x14739f0f8e66c,25,38),(0x1b668947e3a650,25,50),(0xb76d383dfa402,25,52),(0x2d0c05ff1437d0,25,53),(0x4df26bf9a1f450,26,35),(0x1b82a6e222bf56,26,43),(0x3d2481e2f12e6,26,50),(0x9ae7d40c2fd60,27,45),(0x149846995e5c4a,29,47),(0x9c553d410cab0,31,45),(0xff22a5905b5f6,31,46),(0x10aec4d688ed98,32,32),(0x1e1ad54c6da768,32,43),(0x5653ee46770f54,32,50),(0x5fc7740736b774,32,52),(0x7cdab14bf09d4,33,52),(0x1d0b48e538fda,38,45),(0x738d62bd699cb,39,45),(0x23397aa1abbda,39,46),(0x210b2f811e43d,39,47),(0x148d0f8b292e3,40,45),(0x3d3ddfc4192b1,40,46),(0x2face4e6b75eb,40,47),(0x5953e63bb0b7f,41,45),(0x2afb8a358214b,42,47),(0xb82744df996c5,46,49)]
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
theorem conclusion : AffineWireTree.Solves t4274 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4274

namespace W113Vega13.C00.N4277
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4277
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4277.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x778ffaae4465d1f8d9bcda,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x10329b9944a145d6ff6756,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x63dfd7d280debe5e28ef0,0x100100211100,[.raw 2 0x37dfd5f 21 0x12b02053605350532052c02190416021502140a11]⟩,⟨2,0xe6359f04240a2c89080e0,0x10210101100,[.raw 2 0x3df775f 10 0x130020133020c020106]⟩,⟨2,0x2b1e8071bd94213b714596,0x100201010011,[.raw 2 0x37fddf5 23 0x1360201040535053305320530021804160214020e0a11]⟩,⟨2,0x2656b1d7b18e13d3a93d00,0x100101010002,[.raw 2 0x37dddff 22 0x13602012a01290128012701261421141a461601af11]⟩,⟨2,0x53ee1cd8115ec011a6fae,0x101201010011,[.raw 2 0x377ddf5 10 0x1330201040130020c04]⟩,⟨2,0x54610c0d0351a81f496124,0x100102010001,[.raw 2 0x37dfdfd 21 0x1360205350a2d052c0a2302190418021602150a11]⟩,⟨2,0xed11c55594aae28e959f0,0x100101010012,[.raw 2 0x37dddf7 23 0x13602010405360535053305300a2302180616020e0a11]⟩,⟨2,0x61ff0ad8478975d347e312,0x110102001110,[.raw 2 0x35dff57 23 0x12d0205360535053305300a23041902180216020e0a13]⟩,⟨2,0x55403a9de50c3af7b26b14,0x100101210000,[.raw 2 0x37dddff 22 0x13202012a01290128012701261421141a461601af11]⟩,⟨2,0x22f4411a38d17857b5c3c6,0x1011210101110,[.raw 2 0x1d77757 22 0x12a01290128012701261421141a461401af11013602]⟩,⟨2,0x6fa0a168eeda2f4309064,0x210010001111,[.raw 2 0x3df7f55 10 0x131020132020c020906]⟩,⟨2,0x293881e75ef39e0b68314,0x110201001110,[.raw 2 0x35fdf57 23 0x12d022336052f052514220419081808160614040d1913]⟩,⟨2,0x61efb2bc0d3630da841c,0x1011011200011,[.raw 2 0x1d75ff5 21 0x53605350532052c02190416021502140a11012b02]⟩,⟨2,0xcb366b3da44bbc7f9a0c,0x1001012110001,[.raw 2 0x1f775fd 23 0x5360535053305300a23041902180216020e0a13012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4277.length) := [(0x26e3811c37715d3f27bebe,3,38),(0x14543b5085ca6a734e2448,13,13),(0x29460e095b26097bdf40a8,13,14),(0x2091c6d14d2d7f616a9604,13,20),(0x2867cd9c14b190a487ff10,13,29),(0x1664c54512ccd75cb57a3c,13,31),(0x50a9e8a488bb3874398fa,13,53),(0x99a1c47d02ad1cd24ad1a,14,39),(0x5064c039d0065b5247d7c6,14,53),(0x11ada4307219d3f842c28c,15,26),(0x211fa1ef7487aa71b15f3c,15,49),(0x153be61570cd5d0cf2aaf0,16,26),(0x4f2efafa92d1f022d10106,16,52),(0x57ea77954e0aac6ff1a68,17,17),(0xd2aa68fdd5d3e701dbd938,17,43),(0xacbdb79d49baf26e48d4e,17,53),(0x767d0e1c6ff4187d234be2,18,52),(0x283e23adfb9911bb632678,18,54),(0x2e5b1018f2e290faadffbc,19,45),(0x127f6a468053a7aa086372,19,52),(0x2229d60315e1876e2d159c,20,35),(0x14d76f6c3470fb1b793148,20,38),(0x43a7b7022c9d1f4577d724,22,22),(0x6292ff42742b0579600f68,22,24),(0x7747bae7afa32aefe7fddc,23,35),(0x906b251eecc4921e791ac0,23,50),(0x1574cc046742699f2196a4,23,52),(0x27dcd69ca03982601b69a6,23,53),(0x1486aac307b21a7864ecea,24,39),(0xf51244964d0eab04334c4,24,40),(0xe387e46a4aa41aec83f6a,24,41),(0x6a05b2db2acd2b2a0ab78,24,42),(0x1245431013fee0d2d62444,25,29),(0x98e083ff3d32f180c80c6,25,38),(0x65bc81bcb86de80fc16c8,25,41),(0x28baa3e8aa63119fb84a9c,25,47),(0x2a4fc540b612ce974e132c,26,46),(0x38dda30b4bf63d729e69b4,27,44),(0xacbdb79d49baf26e48d4e,28,43),(0x1423ecc906a57e4f2783c0,29,29),(0x1e9b6501c38de3df4cca4,29,30),(0x1a50eb6e2cb26c79dc0350,29,31),(0xd56da602a9146e2736bc,29,33),(0x5848a80b8d59114d06e46,29,38),(0x3bfb13547b661ad24c3bc,29,40),(0x38dc61aa2165f74412896c,30,43),(0x50d18ec79facc2ebfc86ea,31,49),(0x28147dd37f37f0b1c54a5e,31,52),(0xc3013f0469c662c471318,32,32),(0x6089eed22e5afecb5a994e,32,43),(0x864edfab1048bb38675190,32,48),(0x3cd43a44d4829e393f6c4,32,50),(0x6b29fe558598efaec80b4,33,43),(0x5a464afa0a8aadd9da7904,33,49),(0x6f19af9c86590aabe23906,33,53),(0x320752916a5b3fcc0b8454,35,41),(0x5caee76d33085a9231028,38,48),(0x172e21bcb5b086d60db664,38,49),(0x11ea60e850a1dccb183b86,38,53),(0x2e49006af2550133e19b88,38,54),(0xa8322b5ff094ad08e7bad,39,45),(0xa5fc668348fdbfe8a59a3,39,52),(0xa5a3b2f50ec464b16713f,39,53),(0x708aac0b186065d53e948,39,54),(0x2640532f4c1208d25eafc,40,44),(0x8adea9c18b7bc2c7d6d79,40,49),(0x120c2d2c9a4d22b4a4ee77,40,53),(0xb4335e270b42c7ca4d9fc,40,54),(0x3c288029bfb3b5cdafdc5,41,50),(0x7a3b47d4fd44bff10cfe2,41,52),(0x338a4b55092f6b5281bc9,41,53),(0x7b1a8cad0f89e3f34cde8,41,54),(0x18e766c6f5826a6d843000,42,45),(0x94414064e20d6261e5889,42,50),(0x8ec6298b2b4a9bcf912b3,42,54),(0x3ffcc35add896e8d6cc3ad,48,48)]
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
theorem conclusion : AffineWireTree.Solves t4277 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4277

namespace W113Vega13.C00.N4278
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4278
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4278.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x4b870bbf8f6add472,0x120101010001,[.raw 2 0x37dddfd 6 0x12f02013602]⟩,⟨2,0x40c7785c30e1460d4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x540ecceacb92bb62,0x100101210001,[.raw 2 0x37dddfd 8 0x132020004013602]⟩,⟨2,0x16f2ca0d94f68523e,0x110020001111,[.raw 2 0x35fff55 21 0x131020535053305320530041902180214020e0a11]⟩,⟨2,0xbe1476c5be105af4,0x102101010001,[.raw 2 0x37dddfd 6 0x13302013602]⟩,⟨2,0x6b40d872f76437ac,0x10210101100,[.raw 2 0x3df775f 10 0x130020133020c020106]⟩,⟨2,0x4cb37efadaf50196,0x1010210101100,[.raw 2 0x1df775f 10 0x130020c040133020104]⟩,⟨2,0x2c464b689de31a66,0x1021010101110,[.raw 2 0x1f77757 6 0x13602012f02]⟩,⟨2,0x322dbb5ae8a538d2,0x100101210000,[.raw 2 0x37dddff 22 0x13202012a01290128012701261421141a461601af11]⟩,⟨2,0x4c6ab8b5c19e91d4,0x1011010201111,[.raw 2 0x1d77f55 22 0x12a01290128012701261421141a461601af11013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4278.length) := [(0x3a54ae5a31c4641d0,3,29),(0x54858a5302a79e564,3,33),(0x94465598a97552f2,3,38),(0x67247c2f86ae3d2f4,3,52),(0x4cbd40f644f3de84,13,25),(0xf4a705f0315efb0dc,13,36),(0x1d0c16c0fa35774cc,13,49),(0x754d0342a532c6766,13,51),(0x2bc68987207c5518c,13,53),(0x92c1ac1ce274ab08,14,14),(0x51249b85d3687288,14,22),(0x4461f8324881efc32,14,49),(0x11f6f819853c1b48c,18,24),(0x1375737c5a47baa80,18,26),(0x1286a5fbb014115cc,18,35),(0x9fb842f608d6501c,18,43),(0x351f4feb8f93a0e94,18,52),(0x17fdc3f3c5c3d2f4,19,26),(0x2dab0b4c282fc12,19,53),(0x607473fd28d17a3d8,20,45),(0x13819b6c7f32282f0,20,52),(0x3b2b26cb3b4df790,20,53),(0x2b3611ab78eab5ca8,21,45),(0x3907c10d95ed524f8,22,24),(0xb1273ececd383b18c,22,35),(0x284a019962d5dbcd2,22,49),(0xe797f642e58718b2,22,52),(0x29a5f978ca6229d10,23,24),(0xc621f4b45443df3e4,23,35),(0x43cda75440352e86a,23,45),(0x101cf9b4273b23c20,23,52),(0x26fb81044cccd24a4,23,53),(0x84b8c037e6873c0c,24,25),(0x11862b00c3003c3e4,24,29),(0x1e1a8ca2967536bde8,24,36),(0x59b2a548e3cea5dc,24,39),(0x4bea60695947fa8,24,42),(0x6522e41926a750a66,24,44),(0x1cc539272b7749680,25,25),(0x19a1c2fee3b59c624,25,27),(0x10fe1a9f2f8ffec7c,25,29),(0xb097af1c821bc9ac,25,31),(0xdc4055d4ab08d9d0,25,36),(0x6eb79e3998b717f7c,25,47),(0x2067b6af9f2f9c48e,25,48),(0xe092d07abcdd2ae,26,39),(0x32b0040803f3beaa6,26,50),(0x6c428eace61915ce,26,51),(0x4042aa5a9a19c3ce,26,53),(0xe2f535438d228b14,28,49),(0x1051957eaf20c4dd4,29,29),(0x3c2962d717ad1d24,29,33),(0x5d70ca11c2b377a54,29,36),(0xccbfebfd35de8bee,29,48),(0x2661ab436e50e7696,29,51),(0x24708fa2dfebe4bf0,29,53),(0x5d22173480c1d98d4,31,53),(0x1e94312f4b67c3314,32,51),(0x8217a3a1065782276,33,49),(0xb27a6e9b6f74097b6,33,50),(0xc8d5437ff596ff26,33,53),(0xcd66ee2e0f9a0b36,34,43),(0x2689fad54aa6ea8848,35,36),(0x51a4ad031d13013c,35,42),(0x8209341de261a0f34,36,50),(0x92653489b393505bc,36,52),(0x7a9f1d0a24ca8c598,36,54),(0x7d5682c0a62aae0a,38,51),(0x286174e3b8f05b5f,39,45),(0x17b1991897fabec5,39,52),(0x4cecd9c2be3429e,40,49),(0x11ab2c1d0af2c111c,42,45),(0x160b20015985e9dc68,43,50),(0x591bec8d7f615469e,44,49),(0x34a85ad199cd3cf53,46,49),(0x2bd370c2a3c16a918,46,50),(0x6d3a98606568cdb04,48,48),(0x68c1052ad728de8d3,48,50),(0x2ff6a631ec15e8279,49,49),(0x1b2b22fc8da790e3a,49,51),(0x450db632a773a9a91,51,54),(0x45e08c6103e669bb0,53,53)]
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
theorem conclusion : AffineWireTree.Solves t4278 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4278

namespace W113Vega13.C00.N4279
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4279
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4279.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x42025,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4a955,0x110101010002,[.raw 2 0x35dddff 10 0x12f020135020c020306]⟩,⟨2,80126,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f0203040135020c04]⟩,⟨2,49677,0x101201010011,[.raw 2 0x377ddf5 10 0x1330201040130020c04]⟩,⟨2,24562,0x1101201010011,[.raw 2 0x177ddf5 10 0x133020c020106013002]⟩,⟨2,83071,0x210010001111,[.raw 2 0x3df7f55 10 0x131020132020c020906]⟩,⟨2,77353,0x1210010001111,[.raw 2 0x1df7f55 10 0x131020c040132020904]⟩,⟨2,0x1ab22,0x10210101100,[.raw 2 0x3df775f 10 0x130020133020c020106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4279.length) := [(7282,0,0),(14958,0,1),(15104,0,2),(15236,0,3),(14896,0,4),(15245,0,5),(15482,0,6),(15095,0,7),(15666,0,8),(16105,0,9),(15139,0,10),(14836,0,11),(15250,0,12),(7100,1,1),(15588,1,2),(15160,1,3),(15080,1,4),(14753,1,5),(15842,1,6),(15809,1,7),(15108,1,8),(15019,1,9),(15105,1,10),(15264,1,11),(15180,1,12),(7309,2,2),(15148,2,3),(14901,2,4),(15142,2,5),(14561,2,6),(14974,2,7),(15688,2,8),(15911,2,9),(15759,2,10),(14814,2,11),(15117,2,12),(7565,3,3),(0xae03a,3,4),(15123,3,5),(15188,3,6),(15134,3,7),(15116,3,8),(15124,3,9),(15154,3,10),(15170,3,11),(15117,3,12),(0xcc458,3,13),(0x16c3c7,3,15),(0x602c1,3,22),(0x15ac79,3,24),(0x2586dc,3,34),(0x3ab263,3,35),(54495,3,38),(47763,3,46),(0x2f2923,3,48),(0x3e8b4,3,49),(0x1e3bbf,3,52),(7422,4,4),(14567,4,5),(15306,4,6),(15833,4,7),(15616,4,8),(16074,4,9),(15592,4,10),(14747,4,11),(15207,4,12),(0x1f9795,4,51),(6703,5,5),(15325,5,6),(17678,5,7),(15027,5,8),(15457,5,9),(16267,5,10),(14894,5,11),(15118,5,12),(7251,6,6),(14219,6,7),(15564,6,8),(15492,6,9),(15326,6,10),(15321,6,11),(15178,6,12),(5731,7,7),(15614,7,8),(14996,7,9),(14095,7,10),(15482,7,11),(15086,7,12),(7068,8,8),(13825,8,9),(14569,8,10),(15642,8,11),(15151,8,12),(6399,9,9),(14158,9,10),(16059,9,11),(15166,9,12),(7072,10,10),(15629,10,11),(0x237aa3,10,12),(0x2ca364,10,36),(0x4c8805,10,51),(0x10e7d4,10,53),(7359,11,11),(15192,11,12),(0x2a51cd,12,12),(0xcdad2,12,13),(5844,12,22),(0x18c8eb,12,24),(59559,12,25),(0x1e86a4,12,52),(0x1a69a,13,22),(0xe0db8,13,36),(0x45e4a,13,53),(0x3b14b,18,45),(0x75169,20,45),(0x1874b,21,45),(0x1e1e8,22,24),(0x1a9cc,22,25),(80889,22,45),(0x7205a,22,50),(0x22abc,23,35),(33621,24,25),(0x767ae,24,36),(11612,24,39),(0x3d1c4,24,44),(0x32f3b,24,48),(0x10a556,24,50),(0x81c73,24,53),(19127,25,26),(15488,25,29),(19306,25,32),(0xac7ac,25,35),(0x24f80,25,43),(0x2192d,25,46),(0x344ad,25,50),(0x229ee,29,36),(35980,29,45),(0x540be,29,50),(13062,29,51),(0x4d9ab,32,36),(0x77776,33,50),(0x3036b,35,48),(0x24c07e,35,51),(0x9afab,35,53),(0x1a983e,36,47),(0x287f55,36,50),(0xe5f22,36,52),(23928,39,45),(10202,39,47),(22212,39,48),(0x1b29c,39,52),(45247,40,45),(6753,42,45),(0x8f7b3,43,50),(0x425c0,45,47),(44803,45,48),(0x46cb4,45,51),(0x6b58c,47,53),(55615,49,49),(0xa894e,49,52),(0x4e712,50,50),(0x7857a,50,51),(0x1179d8,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(52,![1,-25,19,0,0,-22,26,40,-18,-18,-4,4,0]),(231,![1,-8,19,0,15,35,5,-29,-16,-40,-29,12,0]),(994,![1,3,-5,0,6,27,-3,-40,10,0,-5,-5,0]),(4348,![25,10,-27,0,27,-40,30,-18,9,25,-17,15,0]),(1149,![0,40,4,0,0,12,18,5,-31,-9,-19,-5,0]),(2847,![5,1,-5,0,-10,-19,0,40,-1,-9,24,-12,0]),(461,![30,15,2,0,17,-6,-16,-2,-23,-40,-6,21,0])]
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
theorem conclusion : AffineWireTree.Solves t4279 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4279

namespace W113Vega13.C00.N4281
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4281
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4281.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x56492,0x120101010001,[.raw 2 0x37dddfd 8 0x12f020133020904]⟩,⟨2,0x18cfd,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x4102b,0x210010001111,[.raw 2 0x3df7f55 10 0x131020132020c020906]⟩,⟨2,67141,0x1021010101110,[.raw 2 0x1f77757 8 0x133020904012f02]⟩,⟨2,0x30223,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,14366,0x1010010201110,[.raw 2 0x1df7f57 10 0x1330201320209020006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4281.length) := [(3623,0,0),(6550,0,1),(6571,0,2),(6481,0,3),(6473,0,4),(4733,0,5),(5221,0,6),(6652,0,7),(5752,0,8),(6254,0,9),(6012,0,10),(6310,0,11),(7085,0,12),(0xc9277,0,13),(0x1593b1,0,50),(0x3ba9a9,0,51),(3200,1,1),(6392,1,2),(6490,1,3),(5586,1,4),(5708,1,5),(5693,1,6),(6897,1,7),(5558,1,8),(6995,1,9),(6375,1,10),(5855,1,11),(5776,1,12),(0x1cdd6,1,47),(3253,2,2),(6535,2,3),(5430,2,4),(6051,2,5),(5707,2,6),(6339,2,7),(5395,2,8),(7118,2,9),(6389,2,10),(5987,2,11),(6258,2,12),(37729,2,39),(0x1ee45,2,44),(3136,3,3),(6102,3,4),(5617,3,5),(5795,3,6),(5862,3,7),(5789,3,8),(6559,3,9),(6069,3,10),(6409,3,11),(7105,3,12),(0xc19ee,3,14),(0x2240ad,3,47),(0x15d708,3,52),(3549,4,4),(5143,4,5),(5968,4,6),(7115,4,7),(6804,4,8),(4816,4,9),(5795,4,10),(5920,4,11),(5022,4,12),(3954,5,5),(7143,5,6),(4736,5,7),(6065,5,8),(6428,5,9),(6389,5,10),(6175,5,11),(6237,5,12),(3381,6,6),(5451,6,7),(6388,6,8),(5681,6,9),(6063,6,10),(6019,6,11),(5609,6,12),(3289,7,7),(6434,7,8),(5654,7,9),(5614,7,10),(6263,7,11),(6650,7,12),(3424,8,8),(4985,8,9),(5829,8,10),(5892,8,11),(4994,8,12),(3802,9,9),(6489,9,10),(6220,9,11),(7477,9,12),(3067,10,10),(6195,10,11),(6635,10,12),(2994,11,11),(5838,11,12),(2905,12,12),(0x72458,12,24),(0x3a4eb,12,26),(6037,12,29),(0x8cd55,12,43),(0x166f66,12,45),(0x36384,13,36),(48988,13,45),(5101,14,25),(5908,14,26),(66917,14,29),(51353,14,36),(0xa9147,14,45),(8672,14,49),(0x218f6,16,45),(0x3fcf8,18,24),(35941,18,25),(62060,18,26),(0x1bfd2,18,29),(0x73ebd,18,35),(69014,18,51),(0x6fe84,18,52),(46501,20,24),(0x68e60,20,45),(0x30419,21,49),(0xa4292,22,24),(30851,22,44),(0x1f2ba,22,49),(0x1fca5,22,50),(35321,23,50),(0x3a516,23,51),(83014,24,34),(0x11735f,24,36),(31450,24,43),(0x9b932,24,45),(0x1e885,24,48),(0x11f399,24,50),(12455,24,51),(55124,25,27),(29514,25,36),(10060,25,42),(0x32dbf,25,47),(2257,26,39),(0x72b34,26,44),(0x70342,26,50),(46013,29,29),(0xed613,29,36),(83260,29,44),(0x23ee5,29,47),(0x45fb6,29,50),(94355,31,51),(0x5c1a7,33,50),(0x659a0,34,45),(0x6472c3,35,36),(0x2d4b9,36,45),(96877,36,49),(0x97f27,36,51),(0x1d2468,36,52),(0x98bd3,44,45),(0xf9d49,44,46),(0xd58a2,45,48),(0x18daf1,45,50),(0x29ec9,45,51),(0xd32bc,46,50),(0x48098,47,49),(0xca95b,48,49)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(11316,![0,1,1,-2,-2,4,-1,-3,0,0,-1,0,1]),(917,![4,-14,-12,21,18,-40,15,34,-4,0,5,-3,-7]),(140,![1,13,10,-17,27,-26,-3,-12,13,-12,-11,16,40]),(538,![14,-28,-19,39,13,10,15,-40,-15,17,-11,24,15]),(1048,![20,22,27,18,-28,-15,-20,12,-29,40,13,1,29]),(1324,![5,16,0,0,18,-39,-9,40,10,-4,-5,-5,-22]),(498,![0,3,0,-1,2,-2,-1,-3,2,1,-2,2,4]),(1264,![7,-25,-27,-7,40,10,7,-19,15,-11,-19,3,-25]),(1366,![30,-2,-3,0,35,-40,-18,12,10,-21,-12,8,16]),(1251,![6,-11,-1,8,-9,-22,2,40,-5,25,14,-6,-27]),(62134,![2,-2,0,2,-1,3,-1,1,-4,-3,-1,0,-1])]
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
theorem conclusion : AffineWireTree.Solves t4281 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4281

namespace W113Vega13.C00.N4282
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4282
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4282.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x4a211239a8ee4472,0x110201010001,[.raw 2 0x35fddfd 21 0x12f023734372d01270a1f0a1a20180a140a136911]⟩,⟨2,0x2c03ec15481c85c6,0x110101010002,[.raw 2 0x35dddff 10 0x12f0201340203020206]⟩,⟨2,0xfb7a2e1d462e1c1c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x37376a47d225939a,0x120101010001,[.raw 2 0x37dddfd 8 0x12f020133020904]⟩,⟨2,0x2f2d756f49bb3dd6,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x16a7b81ea8a63f3c,0x1210010001111,[.raw 2 0x1df7f55 10 0x131020c040132020904]⟩,⟨2,0xd4a028c81137bb4,0x1001010101112,[.raw 2 0x1f77757 10 0x1340203020206012f02]⟩,⟨2,0x2512e6e5f87dc2b8,0x1001210101110,[.raw 2 0x1f77757 21 0x3734372d01270a1f0a1a20180a140a136911012f02]⟩,⟨2,0x62a0b3bd0636590,0x1011010200111,[.raw 2 0x1d77fd5 23 0x5340533052e0a22021d02180415020e0f110132020304]⟩,⟨2,0x28aad4d358968ec0,0x1011010201111,[.raw 2 0x1d77f55 22 0x12a01290128012701261421141a461601af11013202]⟩,⟨2,0x6ac900abda6c4aac,0x110201000011,[.raw 2 0x35fdff5 26 0x134012f012d06012a01290128012701261421141a461801af11]⟩,⟨2,0x14e2281d7248e14a,0x110101211000,[.raw 2 0x35ddd7f 12 0x132020a0203060134020204]⟩,⟨2,0x6fb5728187e7f34c,0x110101001120,[.raw 2 0x35ddf5f 21 0x12d020a3405330532052f021d041a0218020d0f11]⟩,⟨2,0x17a33175a4934f30,0x1001210110001,[.raw 2 0x1f775fd 22 0x5a345a2f192e012a02290a1a2e180a17018c11012d02]⟩,⟨2,0x207b589583e5849c,0x100101211000,[.raw 2 0x37ddd7f 23 0x13202030405340533052e0a22021d02180415020e0f11]⟩,⟨2,0x25ffa29c7bc03e6c,0x1001010200111,[.raw 2 0x1f77fd5 12 0x1340202040132020a020306]⟩,⟨2,0x6d677f0b68c0f0e,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13402012a012901280127012614214620141a01af11]⟩,⟨2,0x15d622bb8b352db6,0x1001011200011,[.raw 2 0x1f75ff5 10 0x134020604012b020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4282.length) := [(0x86064616fde7059a,3,38),(0x221df19102961e4,3,40),(0x2c3271f50e528810,12,13),(0xcc6a77656d88279c,12,14),(0x1b8ca65fddb493f7c,12,26),(0xabf75989f940a15c,12,33),(0x7843b4932196f1d4,13,13),(0x3969d88b19dabc48,13,14),(0x47388015f1ac2ea0,13,18),(0x1e517a67a513de08,13,23),(0x67767d987ead4fcc,13,24),(0xa9555bb30e0fff84,13,31),(0x39d3dfbef26e1c4,13,39),(0xee33cb51033488ec,13,52),(0xa2c4b7d9774d7e0,14,16),(0x1584a646dfb7f244,14,20),(0x6fe4aa3417dac614,14,36),(0x66fe32be1d973e0,14,39),(0x6d2c9e9cd51394,14,40),(0x19ad9d5e685049e32,14,52),(0x37965d7b9b04f46a,15,45),(0x2b03eb7346fac980,16,24),(0x357d27731b4d7138,16,46),(0xdff34a29e918d7c,18,33),(0xf1f360b7121864c8,18,35),(0x349ce58f8b2cfc5a,18,46),(0x66353bb2b6c413ce,21,48),(0x6225b9e1130bded0,22,35),(0x15af8c51434c64528,22,48),(0xd2a92ef1432ab90,22,49),(0xd3f7d037a450ec40,23,47),(0x16d6f126b000db02,24,38),(0x22040592bf13d5e8,24,39),(0x77ba46372c463ac,24,40),(0x1beef30627a449ca8,24,50),(0x24a8d77359d92ce16,24,52),(0x5674c88a04e2f03c,25,29),(0x77c90f711afdd46,25,38),(0x4f4bcb225c55bec,25,47),(0x4236b2492c9114aa,25,50),(0x1b790e155b4dec030,25,52),(0xb5ca964ac17499ba,26,43),(0x35515d638887e5e0,26,50),(0x8fbe0dbdb2d747a6,26,51),(0x12e88859117c87ea,26,52),(0x12c474a8d2481e96,27,47),(0x14ddaab151ffa1c8,27,51),(0x5443ac6081444a0,29,29),(0x78f9b05b890c3264,29,44),(0x497a9040dd2c9e22,29,50),(0x63209b0ba5349cd2,31,46),(0x4d480f2fc10c3d08,31,51),(0x760ef8b2c1479914,32,43),(0xf1f360b7121864c8,32,48),(0x2a60a1b7574e474ee,32,50),(0x2260a2cdf17a3e6ac,32,52),(0x14ce27dabc29285a8,33,45),(0x44a1f3e14276fa4,33,50),(0x12bfe16c86bcb320,38,45),(0x2a8624365dd12b45,38,47),(0x31573cb0fec3a6cb,39,45),(0x61a316d4d5b4e1d,39,47),(0x14e45a1263770920,40,45),(0x17f6ef77530982e2,40,46),(0xf3fadc65470a190,41,45),(0x1bd1014d962fcab1,42,45),(0x448cea1778fb19e,42,47),(0x1a2d7b357bc7ff6,42,51),(0x83883de6dbf076e1,43,51),(0x8b3bcf8887d72057,46,49),(0x3911e8322700d0f2,49,51)]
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
theorem conclusion : AffineWireTree.Solves t4282 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4282

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve4282 : AffineWireTree.Solves t4282 goal := N4282.conclusion
theorem solve4281 : AffineWireTree.Solves t4281 goal := N4281.conclusion
theorem solve4280 : AffineWireTree.Solves t4280 goal := AffineWireTree.combine t4280 l4280 goal solve4281 solve4282
theorem solve4279 : AffineWireTree.Solves t4279 goal := N4279.conclusion
theorem solve4278 : AffineWireTree.Solves t4278 goal := N4278.conclusion
theorem solve4277 : AffineWireTree.Solves t4277 goal := N4277.conclusion
theorem solve4276 : AffineWireTree.Solves t4276 goal := AffineWireTree.combine t4276 l4276 goal solve4277 solve4278
theorem solve4275 : AffineWireTree.Solves t4275 goal := AffineWireTree.combine t4275 l4275 goal solve4276 solve4279
theorem solve4274 : AffineWireTree.Solves t4274 goal := N4274.conclusion
theorem solve4273 : AffineWireTree.Solves t4273 goal := N4273.conclusion
theorem solve4272 : AffineWireTree.Solves t4272 goal := AffineWireTree.combine t4272 l4272 goal solve4273 solve4274
theorem solve4271 : AffineWireTree.Solves t4271 goal := AffineWireTree.combine t4271 l4271 goal solve4272 solve4275
theorem solve4270 : AffineWireTree.Solves t4270 goal := AffineWireTree.combine t4270 l4270 goal solve4271 solve4280
theorem solve4269 : AffineWireTree.Solves t4269 goal := N4269.conclusion
theorem solve4268 : AffineWireTree.Solves t4268 goal := N4268.conclusion
theorem solve4267 : AffineWireTree.Solves t4267 goal := N4267.conclusion
theorem solve4266 : AffineWireTree.Solves t4266 goal := AffineWireTree.combine t4266 l4266 goal solve4267 solve4268
theorem solve4265 : AffineWireTree.Solves t4265 goal := AffineWireTree.combine t4265 l4265 goal solve4266 solve4269
theorem solve4264 : AffineWireTree.Solves t4264 goal := N4264.conclusion
theorem solve4263 : AffineWireTree.Solves t4263 goal := N4263.conclusion
theorem solve4262 : AffineWireTree.Solves t4262 goal := N4262.conclusion
theorem solve4261 : AffineWireTree.Solves t4261 goal := AffineWireTree.combine t4261 l4261 goal solve4262 solve4263
theorem solve4260 : AffineWireTree.Solves t4260 goal := AffineWireTree.combine t4260 l4260 goal solve4261 solve4264
theorem solve4259 : AffineWireTree.Solves t4259 goal := N4259.conclusion
theorem solve4258 : AffineWireTree.Solves t4258 goal := N4258.conclusion
theorem solve4257 : AffineWireTree.Solves t4257 goal := N4257.conclusion
theorem solve4256 : AffineWireTree.Solves t4256 goal := AffineWireTree.combine t4256 l4256 goal solve4257 solve4258
theorem solve4255 : AffineWireTree.Solves t4255 goal := AffineWireTree.combine t4255 l4255 goal solve4256 solve4259
theorem solve4254 : AffineWireTree.Solves t4254 goal := AffineWireTree.combine t4254 l4254 goal solve4255 solve4260
theorem solve4253 : AffineWireTree.Solves t4253 goal := AffineWireTree.combine t4253 l4253 goal solve4254 solve4265
theorem solve4252 : AffineWireTree.Solves t4252 goal := N4252.conclusion
theorem solve4251 : AffineWireTree.Solves t4251 goal := N4251.conclusion
theorem solve4250 : AffineWireTree.Solves t4250 goal := N4250.conclusion
theorem solve4249 : AffineWireTree.Solves t4249 goal := N4249.conclusion
theorem solve4248 : AffineWireTree.Solves t4248 goal := N4248.conclusion
theorem solve4247 : AffineWireTree.Solves t4247 goal := AffineWireTree.combine t4247 l4247 goal solve4248 solve4249
theorem solve4246 : AffineWireTree.Solves t4246 goal := N4246.conclusion
theorem solve4245 : AffineWireTree.Solves t4245 goal := N4245.conclusion
theorem solve4244 : AffineWireTree.Solves t4244 goal := AffineWireTree.combine t4244 l4244 goal solve4245 solve4246
theorem solve4243 : AffineWireTree.Solves t4243 goal := AffineWireTree.combine t4243 l4243 goal solve4244 solve4247
theorem solve4242 : AffineWireTree.Solves t4242 goal := AffineWireTree.combine t4242 l4242 goal solve4243 solve4250
theorem solve4241 : AffineWireTree.Solves t4241 goal := AffineWireTree.combine t4241 l4241 goal solve4242 solve4251
theorem solve4240 : AffineWireTree.Solves t4240 goal := AffineWireTree.combine t4240 l4240 goal solve4241 solve4252
theorem solve4239 : AffineWireTree.Solves t4239 goal := N4239.conclusion
theorem solve4238 : AffineWireTree.Solves t4238 goal := N4238.conclusion
theorem solve4237 : AffineWireTree.Solves t4237 goal := N4237.conclusion
theorem solve4236 : AffineWireTree.Solves t4236 goal := N4236.conclusion
theorem solve4235 : AffineWireTree.Solves t4235 goal := AffineWireTree.combine t4235 l4235 goal solve4236 solve4237
theorem solve4234 : AffineWireTree.Solves t4234 goal := AffineWireTree.combine t4234 l4234 goal solve4235 solve4238
theorem solve4233 : AffineWireTree.Solves t4233 goal := AffineWireTree.combine t4233 l4233 goal solve4234 solve4239
theorem solve4232 : AffineWireTree.Solves t4232 goal := N4232.conclusion
theorem solve4231 : AffineWireTree.Solves t4231 goal := AffineWireTree.combine t4231 l4231 goal solve4232 solve4233
theorem solve4230 : AffineWireTree.Solves t4230 goal := N4230.conclusion
theorem solve4229 : AffineWireTree.Solves t4229 goal := N4229.conclusion
theorem solve4228 : AffineWireTree.Solves t4228 goal := N4228.conclusion
theorem solve4227 : AffineWireTree.Solves t4227 goal := N4227.conclusion
theorem solve4226 : AffineWireTree.Solves t4226 goal := N4226.conclusion
theorem solve4225 : AffineWireTree.Solves t4225 goal := AffineWireTree.combine t4225 l4225 goal solve4226 solve4227
theorem solve4224 : AffineWireTree.Solves t4224 goal := AffineWireTree.combine t4224 l4224 goal solve4225 solve4228
theorem solve4223 : AffineWireTree.Solves t4223 goal := AffineWireTree.combine t4223 l4223 goal solve4224 solve4229
theorem solve4222 : AffineWireTree.Solves t4222 goal := N4222.conclusion
theorem solve4221 : AffineWireTree.Solves t4221 goal := AffineWireTree.combine t4221 l4221 goal solve4222 solve4223
theorem solve4220 : AffineWireTree.Solves t4220 goal := N4220.conclusion
theorem solve4219 : AffineWireTree.Solves t4219 goal := N4219.conclusion
theorem solve4218 : AffineWireTree.Solves t4218 goal := AffineWireTree.combine t4218 l4218 goal solve4219 solve4220
theorem solve4217 : AffineWireTree.Solves t4217 goal := N4217.conclusion
theorem solve4216 : AffineWireTree.Solves t4216 goal := N4216.conclusion
theorem solve4215 : AffineWireTree.Solves t4215 goal := AffineWireTree.combine t4215 l4215 goal solve4216 solve4217
theorem solve4214 : AffineWireTree.Solves t4214 goal := AffineWireTree.combine t4214 l4214 goal solve4215 solve4218
theorem solve4213 : AffineWireTree.Solves t4213 goal := N4213.conclusion
theorem solve4212 : AffineWireTree.Solves t4212 goal := AffineWireTree.combine t4212 l4212 goal solve4213 solve4214
theorem solve4211 : AffineWireTree.Solves t4211 goal := AffineWireTree.combine t4211 l4211 goal solve4212 solve4221
theorem solve4210 : AffineWireTree.Solves t4210 goal := AffineWireTree.combine t4210 l4210 goal solve4211 solve4230
theorem solve4209 : AffineWireTree.Solves t4209 goal := N4209.conclusion
theorem solve4208 : AffineWireTree.Solves t4208 goal := N4208.conclusion
theorem solve4207 : AffineWireTree.Solves t4207 goal := AffineWireTree.combine t4207 l4207 goal solve4208 solve4209
theorem solve4206 : AffineWireTree.Solves t4206 goal := N4206.conclusion
theorem solve4205 : AffineWireTree.Solves t4205 goal := AffineWireTree.combine t4205 l4205 goal solve4206 solve4207
theorem solve4204 : AffineWireTree.Solves t4204 goal := AffineWireTree.combine t4204 l4204 goal solve4205 solve4210
theorem solve4203 : AffineWireTree.Solves t4203 goal := AffineWireTree.combine t4203 l4203 goal solve4204 solve4231
theorem solve4202 : AffineWireTree.Solves t4202 goal := AffineWireTree.combine t4202 l4202 goal solve4203 solve4240
theorem solve4201 : AffineWireTree.Solves t4201 goal := AffineWireTree.combine t4201 l4201 goal solve4202 solve4253
theorem solve4200 : AffineWireTree.Solves t4200 goal := N4200.conclusion
theorem solve4199 : AffineWireTree.Solves t4199 goal := N4199.conclusion
theorem solve4198 : AffineWireTree.Solves t4198 goal := N4198.conclusion
theorem solve4197 : AffineWireTree.Solves t4197 goal := AffineWireTree.combine t4197 l4197 goal solve4198 solve4199
theorem solve4196 : AffineWireTree.Solves t4196 goal := AffineWireTree.combine t4196 l4196 goal solve4197 solve4200
theorem solve4195 : AffineWireTree.Solves t4195 goal := N4195.conclusion
theorem solve4194 : AffineWireTree.Solves t4194 goal := N4194.conclusion
theorem solve4193 : AffineWireTree.Solves t4193 goal := N4193.conclusion
theorem solve4192 : AffineWireTree.Solves t4192 goal := AffineWireTree.combine t4192 l4192 goal solve4193 solve4194
theorem solve4191 : AffineWireTree.Solves t4191 goal := AffineWireTree.combine t4191 l4191 goal solve4192 solve4195
theorem solve4190 : AffineWireTree.Solves t4190 goal := AffineWireTree.combine t4190 l4190 goal solve4191 solve4196
theorem solve4189 : AffineWireTree.Solves t4189 goal := AffineWireTree.combine t4189 l4189 goal solve4190 solve4201
theorem solve4188 : AffineWireTree.Solves t4188 goal := AffineWireTree.combine t4188 l4188 goal solve4189 solve4270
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
    have v3090 : Valid t3090 x := by
      refine push_valid 38 t3089 ⟨l3089, false⟩ x v3089 ?_
      change 0 ≤ evalLinear l3089 x
      rw [e3089]
      exact hpos 3406 (by decide)
    have e3090 : evalLinear l3090 x = signedMass w 3357 := eval_mask w 3357 l3090 (by decide +kernel)
    have v3091 : Valid t3091 x := by
      refine push_valid 38 t3090 ⟨l3090, false⟩ x v3090 ?_
      change 0 ≤ evalLinear l3090 x
      rw [e3090]
      exact hpos 3357 (by decide)
    have e3091 : evalLinear l3091 x = signedMass w 4782 := eval_mask w 4782 l3091 (by decide +kernel)
    have v3941 : Valid t3941 x := by
      refine push_valid 38 t3091 ⟨negLinear l3091, true⟩ x v3091 ?_
      change 0 < evalLinear (negLinear l3091) x
      rw [evalLinear_neg, e3091]
      exact neg_pos.mpr (hneg 4782 (by decide))
    have e3941 : evalLinear l3941 x = signedMass w 6739 := eval_mask w 6739 l3941 (by decide +kernel)
    have v4187 : Valid t4187 x := by
      refine push_valid 38 t3941 ⟨negLinear l3941, true⟩ x v3941 ?_
      change 0 < evalLinear (negLinear l3941) x
      rw [evalLinear_neg, e3941]
      exact neg_pos.mpr (hneg 6739 (by decide))
    have e4187 : evalLinear l4187 x = signedMass w 3215 := eval_mask w 3215 l4187 (by decide +kernel)
    have v4188 : Valid t4188 x := by
      refine push_valid 38 t4187 ⟨l4187, false⟩ x v4187 ?_
      change 0 ≤ evalLinear l4187 x
      rw [e4187]
      exact hpos 3215 (by decide)
    exact solve4188 x (fun j => hw.nonneg _) (weights_mass w hw) v4188
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1.H1 := W113Vega13.PhysicalCase.solution
