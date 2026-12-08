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
def t4283 := AffineClosure.negative t4187 l4187
def l4283 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t4387 := AffineClosure.negative t4283 l4283
def l4387 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t4388 := AffineClosure.positive t4387 l4387
def l4388 : Linear 13 := ![1,1,-1,-1,1,-1,-1,-1,1,-1,1,1,-1]
def t4389 := AffineClosure.positive t4388 l4388
def l4389 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t4390 := AffineClosure.positive t4389 l4389
def l4390 : Linear 13 := ![-1,1,1,1,1,-1,1,-1,1,-1,1,-1,-1]
def t4391 := AffineClosure.positive t4390 l4390
def t4392 := AffineClosure.negative t4390 l4390
def t4393 := AffineClosure.negative t4389 l4389
def l4393 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,-1,-1]
def t4394 := AffineClosure.positive t4393 l4393
def l4394 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t4395 := AffineClosure.positive t4394 l4394
def t4396 := AffineClosure.negative t4394 l4394
def t4397 := AffineClosure.negative t4393 l4393
def l4397 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t4398 := AffineClosure.positive t4397 l4397
def t4399 := AffineClosure.negative t4397 l4397
def t4400 := AffineClosure.negative t4388 l4388
def l4400 : Linear 13 := ![-1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,1]
def t4401 := AffineClosure.positive t4400 l4400
def l4401 : Linear 13 := ![-1,-1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t4402 := AffineClosure.positive t4401 l4401
def l4402 : Linear 13 := ![-1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t4403 := AffineClosure.positive t4402 l4402
def l4403 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t4404 := AffineClosure.positive t4403 l4403
def t4405 := AffineClosure.negative t4403 l4403
def t4406 := AffineClosure.negative t4402 l4402
def t4407 := AffineClosure.negative t4401 l4401
def l4407 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t4408 := AffineClosure.positive t4407 l4407
def t4409 := AffineClosure.negative t4407 l4407
def t4410 := AffineClosure.negative t4400 l4400
def l4410 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4411 := AffineClosure.positive t4410 l4410
def l4411 : Linear 13 := ![-1,-1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t4412 := AffineClosure.positive t4411 l4411
def t4413 := AffineClosure.negative t4411 l4411
def t4414 := AffineClosure.negative t4410 l4410
def t4415 := AffineClosure.negative t4387 l4387
def l4415 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t4416 := AffineClosure.positive t4415 l4415
def t4417 := AffineClosure.negative t4415 l4415
def l4417 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,1]
def t4418 := AffineClosure.positive t4417 l4417
def l4418 : Linear 13 := ![-1,-1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t4419 := AffineClosure.positive t4418 l4418
def t4420 := AffineClosure.negative t4418 l4418
def l4420 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t4421 := AffineClosure.positive t4420 l4420
def l4421 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t4422 := AffineClosure.positive t4421 l4421
def t4423 := AffineClosure.negative t4421 l4421
def l4423 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t4424 := AffineClosure.positive t4423 l4423
def l4424 : Linear 13 := ![1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t4425 := AffineClosure.positive t4424 l4424
def t4426 := AffineClosure.negative t4424 l4424
def t4427 := AffineClosure.negative t4423 l4423
def t4428 := AffineClosure.negative t4420 l4420
def l4428 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,-1,1,-1,1,-1]
def t4429 := AffineClosure.positive t4428 l4428
def t4430 := AffineClosure.negative t4428 l4428
def t4431 := AffineClosure.negative t4417 l4417
def l4431 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t4432 := AffineClosure.positive t4431 l4431
def l4432 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t4433 := AffineClosure.positive t4432 l4432
def l4433 : Linear 13 := ![-1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t4434 := AffineClosure.positive t4433 l4433
def t4435 := AffineClosure.negative t4433 l4433
def t4436 := AffineClosure.negative t4432 l4432
def t4437 := AffineClosure.negative t4431 l4431
def l4437 : Linear 13 := ![-1,-1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t4438 := AffineClosure.positive t4437 l4437
def l4438 : Linear 13 := ![1,1,-1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t4439 := AffineClosure.positive t4438 l4438
def t4440 := AffineClosure.negative t4438 l4438
def t4441 := AffineClosure.negative t4437 l4437
def l4441 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,1,-1,-1,1,1]
def t4442 := AffineClosure.positive t4441 l4441
def l4442 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t4443 := AffineClosure.positive t4442 l4442
def t4444 := AffineClosure.negative t4442 l4442
def l4444 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t4445 := AffineClosure.positive t4444 l4444
def l4445 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4446 := AffineClosure.positive t4445 l4445
def t4447 := AffineClosure.negative t4445 l4445
def t4448 := AffineClosure.negative t4444 l4444
def t4449 := AffineClosure.negative t4441 l4441
end W113Vega13.C00

namespace W113Vega13.C00.N4391
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4391
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4391.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x37fdf05dd79c850da,0x110101020001,[.raw 2 0x35ddffd 23 0x12f020a360f35143214310a2b0a230e1a041802102313]⟩,⟨2,0x61cfbd339bb75f050,0x2110010001111,[.raw 2 0x35f7f55 6 0x13502013102]⟩,⟨2,0x3117b8910c3e07936,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1350131012b06012c02]⟩,⟨2,0x1c1ef4bfaab373348,0x201101110000,[.raw 2 0x3f5d5ff 10 0x131012c012b06013502]⟩,⟨2,0x48e01584120ce679c,0x120101010001,[.raw 2 0x37dddfd 23 0x12f0205360a350a320a31052b0a230218061602141413]⟩,⟨2,0x1a89219720f423e7a,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201350131012c06]⟩,⟨2,0x1c03a3a5d5b0ef45c,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13102013502]⟩,⟨2,0x4e9b9205d47f1c30,0x1001010121110,[.raw 2 0x1f77757 23 0xa360f35143214310a2b0a230e1a041802102313012f02]⟩,⟨2,0x6bc4d6516d89d3a,0x110010201110,[.raw 2 0x35f7f57 29 0xf35053414320f300a2d142b1e23021a04190216021023170131020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4391.length) := [(0xd0a34e6c6a6bb3344,0,13),(0x10263023da2a1fd054,0,15),(0x1109e70059e043a044,0,25),(0x657466a3b27a56ac,0,32),(0x1c87cb36e3df29b198,3,14),(0x1d16c45b142de41a8,3,40),(0x1b6c64524deeb0656a,3,47),(0x8949e21c88b6630f4,14,45),(0x2d524516ae096a634,16,36),(0x4dbdd02ee3b6385d2,16,43),(0x231855e7a284b276,16,51),(0x640916e91182f48c,17,43),(0x201b467f015dc2e94,18,25),(0xc41f91998b54f2f8,18,26),(0x1063fe1a79cef47d90,18,35),(0x611e68e35081a9a04,18,43),(0x2caafb9c664cbef24,18,46),(0x975513bce62e86ea8,18,54),(0x2a03fbcc428fe2cf8,19,43),(0x1a3db340eef62bee0,19,51),(0xd0d8af1ff8cfdacd2,20,43),(0x1eeec297098a7bb42,20,48),(0x496f935e0d538920,21,52),(0x337dacddc5871024,22,42),(0x1cd3debd2faa6f16a,22,43),(0x5dbbe4085b9142db8,22,44),(0x746de476a18b253e0,22,48),(0x2915a50420d6ca3f8,22,53),(0x48b7ce38701e7f738,23,24),(0x180c2de274cde0c6a,23,49),(0xc0d608d7c598a880,24,24),(0xa6361b5c13a37ead0,24,25),(0x1a96b48d9d7c85ee0,24,31),(0xc5e887d64be6ed03c,24,36),(0x144c6e6d988a01f1a8,24,45),(0x5f06bdc193670e3e6,24,50),(0x4165ed0b58fbbbed0,25,25),(0x11617999dc66f76e0,25,29),(0x29a774b5dc57b540,25,31),(0xaa4bdcd8a15298a0e,25,51),(0x7c800153ac6e762a2,25,52),(0x201c1f28cd234030,26,42),(0x490b27a42b5517f52,26,43),(0x583ab73623cda235c,26,50),(0x74e84906bcb67cbe4,26,51),(0x231855e7a284b276,27,50),(0x99e5e0fab5ce00ade,29,50),(0x191ebc6155a2450478,31,35),(0xe1d6409b98724d464,31,47),(0xf76988572b180a26,31,48),(0x8d68b4fab24d12a02,31,49),(0x14fe69c3b3027fa9a4,31,50),(0x424960d4f9cdef6c2,31,52),(0x8045ed1c8bc673178,31,54),(0x16100e7a60dcc1c50,32,52),(0x36d0e09f56fa14090,33,43),(0x51fb150eef921732,33,52),(0x4fcf1fd1a658a659a,35,46),(0x17d772f320fd8c69c8,35,52),(0xf5b1e27d910673eac,36,36),(0x35fe3cb2758fa220e2,36,54),(0xf00e25136489c3b7,39,51),(0xf8cd9f27ebda510,40,46),(0x1d6338002b3ebee2,42,45),(0x729e8089273e160f,42,51),(0x5efef4fde31ebc46,42,52),(0x9f68d96c37b2d5c45,43,43),(0x11c3af967c82ef3052,43,46),(0x1b145dfe64d9051c1,43,52),(0x49632f42c8aecdc9,45,48),(0xd323f9f36ffeb2121,46,47),(0x1d2bf8bfac34abe604,46,50),(0x7d4b331789c5ce6e1,46,53),(0x23e67cfcec26a616c,47,47),(0x123b1cfd7ab571729d,47,52),(0x513c31a766d4cc94c,48,48),(0xc4056da3e7f4ffc5,48,53),(0x20d4492a76ed0b3c,50,50),(0x7638166e1ee2a6949,50,54),(0x1be7a10103e09c1d3,51,51),(0x6329c1a9e6a152163,52,52),(0x579b3c2334623002d,52,53),(0x1c6d0630391a68e82d,53,53)]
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
theorem conclusion : AffineWireTree.Solves t4391 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4391

namespace W113Vega13.C00.N4392
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4392
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4392.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x1931fbd0251fbcb2a58,0x110101001120,[.raw 2 0x35ddf5f 27 0x12d020f36053528340a320a310a230a1a16190a18061602105017]⟩,⟨2,0x1d129a37015a59f806a,0x110201001110,[.raw 2 0x35fdf57 25 0x12d020a360a3405310a2f0a24021b04190818021704161915]⟩,⟨2,0x13b590098f8231df3e0,0x210101000110,[.raw 2 0x3dddfd7 29 0x13302553605340f2f412b02281423181a021908181e0d01c803019617]⟩,⟨2,0x2c808aed422e21349c0,0x210101010001,[.raw 2 0x3ddddfd 25 0x12f0219360f3514321431232d0a2b0a230e1a041802102315]⟩,⟨2,0x124e613db890cba7c6,0x210101011001,[.raw 2 0x3dddd7d 27 0x12f02030419360f352333143214310a2b0a230e1a041802102315]⟩,⟨2,0x754247dcfcf29f7a60,0x110210001111,[.raw 2 0x35f7f55 29 0xa36053514340532052e052d052b101f021a0618041602142d19013102]⟩,⟨2,0x11258bbc9bdae475510,0x2110010001111,[.raw 2 0x35f7f55 6 0x13502013102]⟩,⟨2,0x2ba114f63a040353e8,0x1001010111021,[.raw 2 0x1f7757d 30 0xf36053528340a320a310a230a1a16190a180616021001a0035019013302]⟩,⟨2,0xb3b978f6104d1484d2,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1350131012b06012c02]⟩,⟨2,0x2635ce5a66ce96f9ab0,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201350131012c06]⟩,⟨2,0x10e0de8152535910edc,0x1001010110021,[.raw 2 0x1f775fd 27 0xf36053528340a320a310a230a1a16190a18061602105017012d02]⟩,⟨2,0x2b5a5d9e4dc60130f2,0x210101001110,[.raw 2 0x3dddf57 23 0x12d0219360534052f052b0420041a02190418060d1e13]⟩,⟨2,0xa313940f73920de99e,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b0205360535193305320a3105300a2f0a2d0128101910162817]⟩,⟨2,0x1ce51a64ee910e3cd52,0x1001201110000,[.raw 2 0x1f7d5ff 29 0x131020a36053514340532052e052d052b101f021a0618041602142d19]⟩,⟨2,0x2a832c4a62c118c34,0x110101200100,[.raw 2 0x35ddfdf 45 0x136013301310130012f012d0223020202110f36053528340a320a310a230a1a16190a180616021001a0035019]⟩,⟨2,0x4a2a98c24be65631f8,0x110101201100,[.raw 2 0x35ddf5f 40 0x13601310130012e022d02230206020f0f36053528340a320a310a230a1a16190a18061602105017]⟩,⟨2,0x588974cec42ae085ee,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c0201350131012b06]⟩,⟨2,0x22636d4eb918743138,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1350131012c06012b02]⟩,⟨2,0xc64f3487ba94ce5204,0x1001010210011,[.raw 2 0x1f77df5 40 0xf36053528340a320a310a230a1a16190a18061602105017013601310130012e022d02230206020f]⟩,⟨2,0x52535b3cbb0526e4ba,0x1001010211011,[.raw 2 0x1f77d75 45 0xf36053528340a320a310a230a1a16190a180616021001a00350190136013301310130012f012d022302020211]⟩,⟨2,0x51ae5ac378255fe248,0x1201010101110,[.raw 2 0x1f77757 25 0x19360f3514321431232d0a2b0a230e1a041802102315012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4392.length) := [(0x4fd37ede36b244cb40,2,41),(0x3d255ff0a432053af46,3,38),(0x4c2d573bf29a27f33c,13,14),(0x1b4564154cb227a3c28,13,18),(0x15ef8fd59977eb6ce0,13,23),(0x14e59b8c6e3420ae094,13,54),(0x574229ec740806a7d0,14,14),(0xe4663820ab70d27318,14,20),(0x11b7c5fe3af520a0cac,14,22),(0xcdf56f3ba613912e7c,14,29),(0x1b6f22f0ed8a75f2cf2,14,50),(0x5b3e92666ec54768110,14,52),(0x23b2d7d17e077a7b74e,14,54),(0x34639ae25c6af84194,15,26),(0x16cfb67fb3d1d3aa7ec,16,26),(0xc9d1b92b4e003cf6d0,16,35),(0x502dbc1f09fb0604c4,16,46),(0x119ff754a57fb42fb94,16,53),(0x117024bde35d8f5c0e2,17,49),(0x11bf8b4dcc9d36550c4,18,24),(0x2f1ea2f34f72ed6ef3a,18,46),(0x1f28e465ae9d9318a8,19,51),(0x1c561f4298948ac4c58,20,32),(0x5226bc178623a0382ac,20,35),(0x8a7569d5deec6af350,21,25),(0x56f511ddcc7e5abafa,21,48),(0x2993e19bd7bf0353dc,21,50),(0xa7a153ece69f339cc,22,23),(0x1de0af8aa73cff5a908,22,26),(0xa7a153ece69f339cc,22,32),(0x38ef90b2e0871f597c,22,38),(0x2993e19bd7bf0353dc,22,53),(0xed4313ba578200d29a,23,47),(0x2e223f74e1c476719f0,23,48),(0x1d71ce02adcedb672de,23,50),(0xb46fcba1a8d86b126,24,38),(0x1cd5d1e1769e6b3648,24,39),(0x2a4497949a243bf7c,24,40),(0x690f0702b3e5d1f63e,24,42),(0x1e01ca8086350737a8c,24,54),(0xb2c8dbf735810b45b8,25,25),(0xf49374c46001a602d4,25,29),(0x28574191c3dcb26d9fc,25,49),(0x1812971495a25902ba4,25,50),(0x125c9c07319e33a4e4c,26,26),(0x4a319d320febd0caeb0,26,43),(0x19954fde080862cadec,26,50),(0x417108f30fc9afc1926,26,52),(0x3f8f68d25101d6766a0,26,54),(0x2a0ee99562aedf369ae,27,50),(0x40e952208f656ec3e38,31,46),(0x368b76eb91f9ee52f6e,31,47),(0x2c442989e52a70026fe,31,48),(0x73a91fb717b9f857590,31,50),(0x201d1e46d84cbd9dd6c,31,53),(0x6a0f50107f316dc2cf2,32,43),(0x8687235b192a4a55e,32,48),(0x934fae5caa446bc4b2e,32,52),(0x92b329bb786f743094e,32,54),(0x1c6d9821081753d538,33,50),(0x537b9128b70657468,35,39),(0xee457f2fcbc0702aa,35,41),(0x604fa8de550e0b9c22,35,42),(0xde72bbb41b2b8845ca,38,49),(0x7dd23b42d23f2aae47,39,46),(0xc920bef96652e2c56,39,49),(0x13a69fc50b917914d77,39,51),(0x38bf1e4ad53dc58811,42,53),(0x71d100e16a565cb14c6,48,48),(0x3c5f1778b18946f093b,53,53)]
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
theorem conclusion : AffineWireTree.Solves t4392 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4392

namespace W113Vega13.C00.N4395
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4395
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4395.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x5ce98abf0b49239a1866c,0x110012000111,[.raw 2 0x35f7fd5 8 0x137020131020304]⟩,⟨2,0x5ca24f8a6d423372de448,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1f637c77009625348e132,0x110012001111,[.raw 2 0x35f7f55 8 0x137020304013102]⟩,⟨2,0x11513860518365aa9c10c,0x1110012001111,[.raw 2 0x15f7f55 10 0x137020c020306013502]⟩,⟨2,0x2cfd2b542f6e924ec7344,0x1100100121100,[.raw 2 0x17df75f 21 0x12b020c0405360a320f2f041a0219021802160a0f]⟩,⟨2,0x6245fe4950d01409b258,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x3f2587103dd1fd00208c8,0x100100111200,[.raw 2 0x37df57f 17 0x12b020536052f021902180216040e0a0d]⟩,⟨2,0x53eed1cb56ef85d4f7a38,0x1102111000,[.raw 2 0x3f5f57f 10 0x1350203040137020c04]⟩,⟨2,0xa94da2ee3506bff0280,0x1001102111000,[.raw 2 0x1f5f57f 8 0x131020304013702]⟩,⟨2,0x2aefaecb06bfdb96ea5a,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b02323619341932022a032832231e1914160a15320c7d15]⟩,⟨2,0x521fbb74547c74da2d0,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x4b4e868f0cb1abedce904,0x110101020001,[.raw 2 0x35ddffd 19 0x12f0205360a320531052b081a020f0a0c0f0f]⟩,⟨2,0x6db7b1d3601481b280e92,0x120101010001,[.raw 2 0x37dddfd 21 0x12f0205360a320531052b021a0616020f0a0c0f11]⟩,⟨2,0x407b6ded0dd478a22cbb2,0x1101210000,[.raw 2 0x3f5ddff 12 0x1350201370222020c020308]⟩,⟨2,0x152720ea35ee4243e37e6,0x1110010201111,[.raw 2 0x15f7f55 12 0x1370222020c020308013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4395.length) := [(0x3aa2901fd61d2419007a,0,38),(0x6f2beeb9ce464d6e290ea,3,40),(0x3a03bea01ec8f3e1b9e80,12,42),(0x9dcc1317d3e79eee48f70,13,18),(0x5aaa57ed7f7f2b03b4006,13,44),(0x84ab76e7044ec581ae474,14,14),(0x583e526d639756832af5c,16,24),(0x7a133e9a864314132556c,16,26),(0x3bad7b3c63601b4654a72,16,46),(0x132e0259bb3449fff9625a,17,43),(0x30d5b6f2d8421c51a8a82,18,22),(0x3703ed4057ec31644a75e,18,24),(0x421c105e9dd838ddd5906,18,26),(0x242686cf2efdfb13cf28c,18,32),(0x1ee910c34aef03573d076e,18,35),(0x25f1a42e93995b8758d41,18,46),(0xf2e9cf0f92cceca8f239a,18,49),(0x12610056aa34663cd558e5,18,54),(0x56d918d2b6afb6810a014,19,43),(0x25382c98455905145bc0,19,52),(0x10d1c851255cbb8ae124e,19,54),(0x4df855cf09280d7b4793a,20,35),(0x327736222d65bc5fa5fae,20,43),(0x577266f1c79d2ea18ff0,21,50),(0x997c8b10d455d23760f4,22,22),(0x73891ceefaaaba861f560,22,34),(0xa5a1f8b8759345f4699ec,22,35),(0x3e26449d19f1a7a4ede,22,40),(0x29351191eb05eebd9e5d6,22,43),(0x40187b0aa6c19f1b34670,23,25),(0x91ae18175c8cce2c81774,23,50),(0x5c2f162fc1fbaafe8f34c,24,25),(0x64c77d0436d1d5ea39bf4,24,31),(0x7da27f096694b7bfa38b6,24,35),(0x11261432810ec4ea735c28,24,55),(0x49aeef9e45acf7ba9d370,25,25),(0x5a8134a1dcb5f550a6b64,25,48),(0x11be6a50d520a979451912,25,52),(0x1edcd206a9a36ce9cd4fc,25,53),(0xcd92a62d76cfc5f5e9fb2,25,54),(0x6e9ca64ef95bce890f97c,26,31),(0xe247452ee60798a2a0926,26,43),(0x95ac2870d2006f34bf314,26,44),(0x175b2366bb68deb1a0d42a,27,35),(0x1d26d6e74bb760066729b8,27,50),(0xc0c1b595e8988bd66ea8a,29,35),(0xe668ff1409a2ae73fd044,29,43),(0x8cac692a3bc30971c8c30,30,54),(0xc737952d955c9e6b1997a,31,46),(0x574cf3e7b0311a7d04620,31,47),(0xce2d97c0a8e2af7c01624,31,52),(0x103e405d09765c9b8a3ece,31,55),(0x742c7c16151b519601ea0,32,52),(0x1d27c68c6cf036c088a720,33,36),(0x766cf216cb63e19bc1b68,33,50),(0xaeed2dd23f2dc3065064a,33,52),(0xb7e5282a280206413d9c,34,42),(0x1a5548ece6131d3d226b0,35,40),(0x5725b0dd7aa7adcc2f20,35,42),(0x36b7316240e67af5ac1fc,36,38),(0x1fc26951bdfce0ddb6be0,36,41),(0x7bb47ab0d3d9b0b0133f,38,52),(0x8068658a2b90a764a477,39,43),(0x1e4763b0b508596888e2,39,53),(0x2793ee1e9f0fe845ce4ab,39,54),(0x103f6482cdbb2982c3965,40,46),(0xe74244194cb374db224e,40,52),(0x19727531f34148fa311b4,40,53),(0x941e1e53285696518d7a,40,54),(0xf0a30d61526c009b3566,41,52),(0x112f4d104702c862f1e14,42,48),(0x512d9c90b75d7954bde0,42,52),(0xbcccd1dbc8a2b739f340,42,54),(0xcd2dc99b0126f991c5ec8,46,50),(0x9d045c48be0d337372c7d,47,50),(0x12ce26b2d7bb3b052c68d3,48,48),(0xd4551b79aa1f0ca501d76,53,53)]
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
theorem conclusion : AffineWireTree.Solves t4395 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4395

namespace W113Vega13.C00.N4396
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4396
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4396.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x2ade6a3bb2c5b54652f774,0x110201000110,[.raw 2 0x35fdfd7 10 0x1330201370207020006]⟩,⟨2,0x33f7c5a63a9ee0f1ccb6d4,0x100200111100,[.raw 2 0x37ff55f 23 0x12b020a37053605340530052c0a2402190217060e0a13]⟩,⟨2,0x9e34abd3f1f06136358e6,0x110211000111,[.raw 2 0x35f5fd5 31 0xf3419330f30192f0f2b012a1a1f041b041a10190618040f0c0e5a1b013702]⟩,⟨2,0x1a0b1a57db8dada52f1b30,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1ead8e5ef7f3365c4f61e,0x1020100111100,[.raw 2 0x1fdf55f 25 0x5370f360a3405300a2f052e28230818020e280c1415012c02]⟩,⟨2,0x19f4d8fe9d41ee93d0e688,0x112011000111,[.raw 2 0x35f5fd5 25 0x53605350530052f142c0a2b0220021b061a0a0e1e15013702]⟩,⟨2,0x3014a4010d8d92e9815c6c,0x120101010001,[.raw 2 0x37dddfd 32 0x12f02323723361e33323201262823121a06190218261606100e0f080e01821b]⟩,⟨2,0x76713ab20f8cce9d7ca9c,0x110101020001,[.raw 2 0x35ddffd 31 0x12f020a370f360a3319320a2b0a23161a041904180211060f020d140c321b]⟩,⟨2,0x178372e3fe0af9204cec12,0x1002100111000,[.raw 2 0x1fdf57f 25 0x13702053605350530052f142c0a2b0220021b061a0a0e1e15]⟩,⟨2,0x244aa895acfc16bd1d851a,0x1001200111000,[.raw 2 0x1f7f57f 31 0x137020f3419330f30192f0f2b012a1a1f041b041a10190618040f0c0e5a1b]⟩,⟨2,0x1f45237ae95e9a09a43916,0x10110201100,[.raw 2 0x3dd7f5f 21 0x1300205370534052d052b0a2304190212040e0a11]⟩,⟨2,0x1a0922848159265778e1d8,0x20110101100,[.raw 2 0x3fd775f 25 0x130020a3705360534052f052b0a230219060e020d0a030a15]⟩,⟨2,0x2134903db5dd79ba8a9ea,0x1100100121100,[.raw 2 0x17df75f 21 0x12b020c0405360a320f2f041a0219021802160a0f]⟩,⟨2,0x769ca5a00b07d4218c81e,0x112011000011,[.raw 2 0x35f5ff5 23 0x12c020a3705360a31052e0a2b021a02180216040e1413]⟩,⟨2,0x93cd224c6f4d7a953d364,0x102100111000,[.raw 2 0x37df57f 21 0x137012c012b060536052f021902180216040e0a0d]⟩,⟨2,0xcb1294ccaa65728cf1902,0x1012011000111,[.raw 2 0x1df5fd5 21 0x536052f021902180216040e0a0d0137012c012b06]⟩,⟨2,0x2b13e8491f79acca88240,0x1011211000011,[.raw 2 0x1d75ff5 23 0xa37053605340530052c0a2402190217060e0a13012b02]⟩,⟨2,0x722ad497169678fe649b0,0x1001200111001,[.raw 2 0x1f7f57d 33 0x137020004053605341e3319320a30052f0f2b1e24081f0a190818040f0a0e371b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4396.length) := [(0x2cfb73de26cb8292d1b420,3,40),(0x15c62d9b64ae35db9a653c,12,39),(0x18e07a0650e26a30dc7aa2,12,40),(0x795c49d5465ae962b142c,13,18),(0x325261b3a622ec82f326f0,13,31),(0x40a5fa06e2ab654563b940,14,14),(0x107329bbc5beb2dff79f5c,14,16),(0x33e6fa981591a38bae553c,14,22),(0x29b9a3a5a45534f116628,14,40),(0x18c827886a85282399c0e,14,42),(0x1ca6be93759eea69612dbc,14,50),(0x154e57621be103efd47a08,14,52),(0x401d5ab3b077aa1053478,15,18),(0x2afd6299a94801163efd0,15,31),(0x38b6943c7f6297f1c718a4,16,26),(0xb4c8750010ad7fb42c530,16,31),(0x11a7ae2529dd7c93f9f490,16,33),(0x1565c93576644ae43d40f4,16,54),(0x8370ee2d4aeb26f778a00,17,18),(0x7953dc4153785643b5df7e,17,55),(0x15f088a12942f83dfba5dc,18,26),(0x5de39875a0472dca54cac,18,33),(0x5cd95214027cf9c8ad6032,19,54),(0x30ef11701c7579b37962aa,20,47),(0x1f69dc3eca0a8b3ed0ab0,21,22),(0x5ab7aabd36c7a20197d90e,21,48),(0x15196a948008712eea13fc,22,25),(0x30dd4072a0518f1cdd594,22,42),(0x367082d7cfeceb539894f8,22,48),(0x285365df3dbe407e9a6200,22,54),(0xe4391e69cfc6bc9634daac,23,35),(0x4dd83b1d170c4fef2d60dc,23,55),(0x5afa0b634ddd6a67b256e,24,40),(0x42f33d39944fff194d04,24,42),(0x118215fb112614d32742aa,24,50),(0xcc2e0db047afd6b791620,25,25),(0x22c6a54df4435e8bf46afc,25,28),(0x22846738f5def1a5d40cf8,25,33),(0x1f9751db890c46dfeaf28,25,39),(0x454d23d402675820bec1c,25,41),(0x5517ef3461f2ef19cd4f4,26,35),(0x160f663fa639d5c362af40,27,50),(0x18f25383f17ba98d13c154,28,36),(0x100c5f619fc624764ec36,28,54),(0x27aba104f3277a29eba956,29,47),(0x47c28ec84cfd4577933254,31,32),(0x24866bf827e531c0cedc14,31,33),(0x9dde994371c16a8544eedc,31,35),(0x484d67d68a53fff485117c,31,52),(0x1fe732238b33798caeb750,32,52),(0x777111f176abd21667e570,33,35),(0x1d2286d855e4ed7b917458,33,43),(0x4615849cfcadf1dccc722a,33,52),(0x1053766abe3f95999de9ca,35,38),(0x9e233cec5dfdbc1039dce,35,42),(0x43c0227396ba301d63109,38,50),(0xfc64f89e06a2cee26192e,38,52),(0x2451787b18e81f8b0e636,38,55),(0xf74ec5ebcb8d53cf58d7b,39,43),(0x12c33b0d1265b5f19231a9,39,54),(0x81576e4f11f029342927,40,46),(0xd1c7612b3477d85595c95,40,47),(0x81759f46a7254435e59b1,40,54),(0x155f854d1ede1c7e906fd,41,43),(0x53dd671c5b9e74857cdaf,41,47),(0x36d76682b674f8f24b4c0,41,50),(0x2fb8764aa8164939b287e,41,54),(0x11d4c8033e286df8d85ebd,42,43),(0x28e101e6f54de9ed9eb03,42,48),(0x7568916d5c004ceff7e07,42,50),(0x31a3247aa70766466c862,42,53),(0x8172c18407baeef70dfb5,42,55),(0x118972b90a12d2fe2bef134,48,48),(0x5934bc7882ee931f7c2a7c,54,54)]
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
theorem conclusion : AffineWireTree.Solves t4396 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4396

namespace W113Vega13.C00.N4398
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4398
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4398.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x7ce6b5adbf5b3fc,0x110201001110,[.raw 2 0x35fdf57 17 0x12d020a370536052f0219061802160a0d]⟩,⟨2,0xda8f0c2bf5f239a,0x200100111100,[.raw 2 0x3fdf55f 23 0x12b020a3705360a3202170216040e020d140c0a031913]⟩,⟨2,0xf5de11a4d74b34,0x100100211100,[.raw 2 0x37dfd5f 31 0x12b0201e13732324b314b30062804271e20781978163c15280d640c048d19]⟩,⟨2,0xbb5761e8448bb04,0x110201000011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x62e548e96f6ca4,0x110201001011,[.raw 2 0x35fdf75 21 0x1370203040a3605340f33052f02190e180415190f]⟩,⟨2,0x2b4ce54c982aae8,0x1211011000011,[.raw 2 0x1d75ff5 23 0xa3705360a3202170216040e020d140c0a031913012b02]⟩,⟨2,0x46db74dadb6a52,0x1201010110001,[.raw 2 0x1f775fd 6 0x13602012d02]⟩,⟨2,0x225f13fd32d6528,0x1201010111001,[.raw 2 0x1f7757d 8 0x136020304013302]⟩,⟨2,0x724c0b75c25cc4,0x1011011200011,[.raw 2 0x1d75ff5 31 0x1e13732324b314b30062804271e20781978163c15280d640c048d19012b02]⟩,⟨2,0xf102d5c7a66c6,0x11011200011,[.raw 2 0x3d75ff5 21 0x537053505300a2c0220041904160f0f012b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4398.length) := [(0x18b8c8ba9b53df14,3,13),(0x510e33538ea2368,3,26),(0x1de9116358e44840,3,33),(0x497f114356fe344,3,38),(0x8b98a546ae2b16,3,40),(0x4c3d2078165539c,3,41),(0x11b62cadfcf9b05c,6,22),(0x3434e2435e0f9f3c,12,13),(0xd88609e2a1de250,12,25),(0x1217a35fe261493c,12,26),(0x22490881eb379890,12,33),(0xf5937b9a4d2c,13,47),(0x150b7b1879d76ebe,13,50),(0x4f00f0fc942ce30,14,14),(0x388832e657e857c,14,18),(0x32852bd06521e80,14,22),(0x102eb24b0e8a44c8,14,24),(0x3fdfb7981cdcb0,14,40),(0x9659646a210acc8,14,46),(0x74e2d12f3054884,14,50),(0x2d8e7669015ad88,14,53),(0x290b9315183c4ffc,14,55),(0x53c7bb44b2aa0a,15,48),(0x363c91e5d64aa54,16,35),(0xdc20c69fe82b24,18,46),(0x222b5e98778e24,19,47),(0x4a51bc510aa4700,20,35),(0x6ee947b200a4c7a,20,48),(0x96a1c59cc803bc,21,50),(0x137fefa2c60c08,22,24),(0x33133881d2bf4b4,22,25),(0x18341cc22adb22c,22,32),(0x175acbc7ed939e8,22,33),(0x9859ac0f229e76c,22,47),(0xd0f34e46bdce4fc,23,35),(0x7df8e27835b152,24,38),(0x4702c656c43f62,24,39),(0x1d32a6423db4030,24,40),(0x7dbddcc1f35d516,24,49),(0x3a8625cd4e20d94,24,50),(0x61670e5c303e342,25,46),(0x186de7625cd094aa,25,47),(0x54b314d43748da0,25,48),(0x156beef555b46436,25,49),(0x1690dc976a224bd0,25,50),(0x140ea071e5f591ea,25,55),(0x3155b067805f24e4,26,35),(0x4bb4412d07228d8,26,46),(0x1227bc73c1eebd0,26,47),(0x2af47fcb133eb0c,26,55),(0x1526ec427d697e6c,30,35),(0x93121770b0bb142,31,46),(0xb956b4780ca746,31,49),(0x42287bb5a9cd92,31,50),(0x12efa07a58338b44,32,34),(0x109737f0193b8e16,32,43),(0x226d3502ca51aea,32,48),(0xc80363c48d0160e,32,49),(0xa6b5f97a9bb542a,32,52),(0x6b7b2314b2881be,32,53),(0xe41b82a8e3f2eae,32,55),(0x1ca8f0586d153ee0,33,35),(0x14d60f04e3380e28,33,50),(0x8ae78000aa03316,33,52),(0x24c620f45ee26aea,33,55),(0x2802047055bace,35,41),(0xbc2a8ca94df400,38,48),(0x4f857bd75a576c,39,47),(0xf827c1217bf07c,39,51),(0xc31a73cceccb88,40,46),(0x26575ad46eed77c,40,47),(0x10fb48ec380c868,41,47),(0x1330334b5c7302b2,43,49),(0xd32f38c1cb8769,43,53),(0x2cbc673d49ae732,45,52),(0xfde56f0060f916,48,48),(0x2c0e1ee596272c,48,50),(0x2592ec492d583a7,48,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t4398 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4398

namespace W113Vega13.C00.N4399
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4399
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4399.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x85b82527e25b3c104,0x110101000210,[.raw 2 0x35ddff7 8 0x133020137020004]⟩,⟨2,0x193fddd070ca58790,0x210101000110,[.raw 2 0x3dddfd7 8 0x133020136020304]⟩,⟨2,0x343ecacd558ecb4a0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x22ad88bf41cddcfd8,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x65c5db710cf27a694,0x120101010001,[.raw 2 0x37dddfd 27 0x12f02323714341e3219310a30282d0a2304191e1606101e0c5517]⟩,⟨2,0xcdc9a812fb9868a6,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b021e320a310530142f052d28240a230a19121606150612140c3219]⟩,⟨2,0x21f236729b5e41850,0x210101001110,[.raw 2 0x3dddf57 6 0x12d02013602]⟩,⟨2,0x537dd144ba45f4e2,0x1001010121110,[.raw 2 0x1f77757 21 0xf370534053205310a2d061a021902101411012f02]⟩,⟨2,0x5f70b031eca79268,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0xe3cfd44d1fc510f8,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x54da9ce912d5ef36,0x1021010101110,[.raw 2 0x1f77757 27 0x323714341e3219310a30282d0a2304191e1606101e0c5517012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4399.length) := [(0x719c6675daa0b39ec,3,16),(0x100000254570092000,3,22),(0x15117a660d37d0502,3,41),(0x579eaba4fb89292e,3,42),(0x134e50bf8e88b09a18,12,23),(0x44c4ec9a8bb9de28,12,25),(0x3609515f520510b5c,12,31),(0xfce3751fc46622a6,12,39),(0x14d29d9b209d2e828,13,18),(0x4879258e32f0d8084,13,36),(0xd0401e4caea3f708,14,14),(0x1dbe753e23d718a8,14,16),(0x5cf371f367408c930,14,22),(0x518c78938972ecb90,14,24),(0x89bc127eac056800,14,31),(0xded6ee44891c3bc6,14,39),(0x1da08c6a96ab59f0,14,46),(0xb7876f8fe0bdfac8,14,48),(0xaffaad542f85b553e,14,52),(0x13ae93f3c142768fc,14,54),(0x1cda05ce677e39bd8,15,36),(0x7b85aa16e2df43dd0,17,48),(0x299ba7ec3c044648,17,50),(0xe461791be4a95ac8,18,21),(0x6a67c5896ed182ef4,18,24),(0xc5dd60c888dc9948,18,26),(0x372e3731cd54e27e4,18,29),(0x47a1b90cd529cb338,18,32),(0x27a9d81f130ff1ed8,18,33),(0x3e902d695b9fa8ec,18,38),(0x11384d970798c1f66,18,46),(0x2984321c62347a804,18,49),(0x8d5221e9c2a1c03f6,18,55),(0x10b4ffa2496921c284,19,35),(0x25f28176a773f6ab0,19,47),(0xcbb67707f531eb9ec,22,35),(0x7153d160e9492f218,22,43),(0xdf63418f8f48988be,22,48),(0x44a76ce92aa80c8a4,23,50),(0x2fa60a5ee39a65ca4,23,52),(0x10804c6b43de8df706,24,48),(0x7af72a11b3e8fafba,24,54),(0xf44deabcb0b0cf0f8,25,36),(0x94813b3f12a0e9c62,25,50),(0x87aef8b88aa921e78,26,54),(0x41ecbd9a6d09d42b8,29,47),(0x36cdc60cee72bb8e0,30,35),(0x274f1e25f9a7246c,31,31),(0x2bc361568caa849e,31,40),(0xb9c7f8d4e328861d6,31,46),(0x2538b30b102a7ac1e,31,47),(0xcc0ccf95f4565d410,31,50),(0x60e5a1afe85b7f6d0,31,52),(0x6a2a6639bb58413a,31,54),(0x2933b7557eff83b4e4,32,36),(0x162c83bebabcd420,32,51),(0x9f6ecf447d828a5bc,33,35),(0xacf0553664a96d0b0,33,50),(0xbf09efa000a7103be,34,55),(0x12b674153317432dac,35,35),(0x171860d74b4df72a4c,35,45),(0x1b469b073859307bdc,35,52),(0x123c402ae27dc3050,36,38),(0x13155a6ad4274d484,38,50),(0x7f139cdb2d2ca3d9,39,43),(0x262ea45f688a3485,39,47),(0xc57ef69fae9ea01e,41,47),(0x27acdb0493228516,42,43),(0x7b8aa03bfde84b5a5,43,43),(0x9c5a05000fa8c4e10,46,54),(0x50b764f1c53d9ce17,47,50),(0x2163c940177b142721,47,52),(0xa0188f2654288ffc1,48,48),(0x15f612b342cb332905,48,53),(0x8c97951629106d40d,49,51),(0x65855cfffc7c68af9,50,50),(0x1727352bbb99603e59,50,53),(0x9cef4716608c36f9d,50,55),(0x4c50fd91d59d4322f,51,51),(0x43cc04cb9cd5076b36,52,55)]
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
theorem conclusion : AffineWireTree.Solves t4399 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4399

namespace W113Vega13.C00.N4404
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4404
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4404.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xa34e75147a3570e0754,0x110102001100,[.raw 2 0x35dff5f 22 0x13602012a01290128012701261421141a461901af11]⟩,⟨2,0x281db2c96bb2ffbbd3a4,0x110101001200,[.raw 2 0x35ddf7f 19 0x136020533052f0a22041a02190218020e0a0f]⟩,⟨2,0x74f8d7f42a031c0774d8,0x110210001110,[.raw 2 0x35f7f57 8 0x138020131020004]⟩,⟨2,0x41faed2181c7958c0d78,0x110101020000,[.raw 2 0x35ddfff 20 0x13702012a012901280127012614215a1a01af0f]⟩,⟨2,0x234f1e1317b90115fa98,0x120101001100,[.raw 2 0x37ddf5f 29 0x13602053823370535052f01291422021d0c1a061902181216020d2d19]⟩,⟨2,0x40ebe6b50f4b0d6169f0,0x120101010000,[.raw 2 0x37dddff 22 0x13702012a01290128012701261421141a461601af11]⟩,⟨2,0x1c5e8bc027bde04a6280,0x120101010001,[.raw 2 0x37dddfd 25 0x12f0205370a3505340a32052d052b0a23061a081606141e15]⟩,⟨2,0x75e2894abcea1475ea8,0x1020100111100,[.raw 2 0x1fdf55f 21 0xa37053605350531052b0a24041a06160a11012c02]⟩,⟨2,0x13b0f1a8937ed21c9100,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2f1b1a5fa03c1f130c44,0x100100211100,[.raw 2 0x37dfd5f 31 0x12b0201e13732364b2d322c052a032802276424018c1901a016141202de17]⟩,⟨2,0x98aa59866088f713d0e,0x110100201100,[.raw 2 0x35dff5f 24 0x136022204012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4404.length) := [(0x11b691534155c7095be,3,40),(0xa5464f978e4bcf0d0bc,13,14),(0x1f6f52de4dd28828150,13,18),(0xf00206d9c1ebf5d9fee2,13,56),(0xc1f5fc08810c221880,14,14),(0x39f4aaf053fb3f8f3024,14,19),(0xab1e8cbd5a39ef09708,14,29),(0x48a54137285eb1bba2b2,15,56),(0x1d023aee1ca46420c84,16,22),(0x10701cc7339810379868,16,46),(0xe04c49338be8eb1deb6,16,56),(0x33bd29bfba3f0c3e1518,17,18),(0x1b9e4f57a91a699a7a44,17,34),(0x559cbb53c190b14dc1a,17,43),(0x182176da4d123286b3cc,18,21),(0x39f1d3a6308f2e126aa4,18,22),(0x458e692a63dd5df8df80,18,26),(0x6c203b583811ecc42ec,18,29),(0x12072a98f8a0c8e101c,18,32),(0x2972cd30b10adf1f672,18,38),(0xe1c44cba8d7a5ae87622,18,46),(0x4ae4cc8d9742317e7f72,18,53),(0xe129ce496cb2bc0775c,19,19),(0xf779f566ca62b44a5664,19,43),(0x2d695a421bfe3d3d0358,19,53),(0x4395e3cdeb15e8d5d9e,20,50),(0x72f98ff1299cda78422,20,54),(0x567571fcbad6e576df70,21,36),(0xec3ad891dab88cc216c,22,31),(0x83e0a07f8ccd19f89ac,22,40),(0x1196ef10ed923373e832,22,42),(0x2b83d490cefd159f75ae,22,52),(0x1618c9e5ed69b474e08,23,40),(0x4ffa6d5dafd316b6e64,24,24),(0x3b5a32a81270d530f53e,24,50),(0x3d1df696e0722bc20f7c,25,25),(0x9c502e6e40fee805666,25,40),(0x16d78f0c307c47da1e6,25,42),(0x8bf5d35d8ef9b9bcfd6,26,42),(0x273b23932ff7f085cc54,26,43),(0x4c3847f8a7286df4ab8,26,50),(0x1c5ecb9b24a155c9a1f10,26,56),(0x2f60487c93d0e25d161e,28,43),(0x438ff686580d54bcb14,29,40),(0x33dc42c950d42ef561c,29,42),(0xc7f2116a378fb8c93fa,29,43),(0x24d6cae75b092664d948,29,50),(0xd464ff8ffde79cc8488,29,55),(0xc0a1be5d2e1b137ce8c4,30,56),(0x1417b327d1a8c5157f34,31,44),(0x18a8a61799c8b4912c34,31,46),(0x496fb886cbcb733231bc,31,56),(0x4245472b4261a1206108,32,36),(0xff065e04732efb713a,33,42),(0x6187ffd8ec71ff59bd0,33,43),(0x1865a02cf3833b2e323e,33,44),(0x272dbc772341617878d4,33,50),(0xc70b8418b29bd6343566,33,55),(0x76239d140d2d756d10,34,38),(0x38d7fa025698f781d28,34,39),(0x15fbaae9bad7a0c1db70,36,38),(0x6569577e3430bb941be,36,41),(0x365017cbbfa5737b128,36,42),(0xb08bd07ef09f380d13e,38,54),(0xfae4661d79f2b1089e,38,56),(0x2d6384871fad8fa1998,39,46),(0x7ac4afa817ccf8444b1,39,50),(0xc674e8f58a23c6ae58b,39,55),(0x31f97327a30883d0c38,40,46),(0x251b52505518c0b07f0,40,47),(0xf99f073ad6b776aed91,40,49),(0x1d1d9d5c09e348a89db4,40,54),(0x99ba89fcad5b9a85d8,41,54),(0x15cb41d97b9620273e49,41,55),(0x1b341c4fcf9495e110b3,42,45),(0xf80fa18b60b494e6d00,42,49),(0x1d64c210a01172e98e0,42,51),(0xf042808602359c695c9,42,54),(0x3a675f05596ae3c62b7e,48,48),(0x445b44015fcbaa5bf332,56,56)]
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
theorem conclusion : AffineWireTree.Solves t4404 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4404

namespace W113Vega13.C00.N4405
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4405
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4405.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x18ab02d5adf423baaad630,0x110102000110,[.raw 2 0x35dffd7 10 0x1330201380207020306]⟩,⟨2,0x1db4f19505f41d6ed0b180,0x110101001200,[.raw 2 0x35ddf7f 19 0x136020533052f0a22041a02190218020e0a0f]⟩,⟨2,0x15cd2a9123341b23459d34,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x3286d6d1dc98c3b0e7f84c,0x120101010001,[.raw 2 0x37dddfd 25 0x12f0205370a3505340a32052d052b0a23061a081606141e15]⟩,⟨2,0xbeb6d220e2b3240aa06e,0x120101011000,[.raw 2 0x37ddd7f 21 0x1370203040533052f0a22021902180416020e0a0f]⟩,⟨2,0x1095ef11c0a850b65f50fc,0x120101010000,[.raw 2 0x37dddff 22 0x13702012a01290128012701261421141a461601af11]⟩,⟨2,0x11a058f546bf63ecc9c4ca,0x110101020000,[.raw 2 0x35ddfff 20 0x13702012a012901280127012614215a1a01af0f]⟩,⟨2,0x3d90713d984ea7d7dce1e,0x110110201100,[.raw 2 0x35d7f5f 10 0x130020b040138020104]⟩,⟨2,0xe66b0b7e14dc006524e64,0x110112001110,[.raw 2 0x35d7f57 19 0x5350532052d041f021e021a02180f0f013802]⟩,⟨2,0x108ac927a941bdbf18b8e,0x1020110101100,[.raw 2 0x1fd775f 14 0x130020c0401380132012e020108]⟩,⟨2,0x2dfd1a4530d909fa6afb6,0x1001012111001,[.raw 2 0x1f7757d 10 0x1380207020306013302]⟩,⟨2,0x1497c00c7b234cce0ffbe0,0x110112000110,[.raw 2 0x35d7fd7 33 0x143719330f320a300a2b1424081f021b041a081906180410080e321b0138020304]⟩,⟨2,0x5c79154dc9d5a726ddb94,0x1000102111100,[.raw 2 0x1fdf55f 27 0xf3805360a35053405300f2d052b1424061a021902181417012c02]⟩,⟨2,0x3ad5d36b58f9cba22ae8a,0x1020100111100,[.raw 2 0x1fdf55f 23 0x5380a370535052d052b0a24021a021806160a13012c02]⟩,⟨2,0xbed1f65ec4edbe26e25b8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x125c14df2857c71ce7c2f8,0x10110201110,[.raw 2 0x3dd7f57 10 0x1300201040138020b04]⟩,⟨2,0x1b89de493d61eae82a640,0x1001012110001,[.raw 2 0x1f775fd 8 0x138020704012d02]⟩,⟨2,0x20f08fd2be80644d54812,0x121001010011,[.raw 2 0x377ddf5 14 0x1380132012e0201080130020c04]⟩,⟨2,0x1d60089d6ae63c53c2b24,0x1001001210001,[.raw 2 0x1f7ddfd 19 0x138020530052c052b021e021d021a04100f0f]⟩,⟨2,0x211416c80483ca945d8a4,0x111012000011,[.raw 2 0x3577ff5 27 0x12c020f3805360a35053405300f2d052b1424061a021902181417]⟩,⟨2,0x2aa0e04ad4e3a7c9ac0d8,0x1110101020000,[.raw 2 0x15ddfff 19 0x13502053805320530052b021f021d061a0a0f]⟩,⟨2,0x31d7f0ab78aff85cb1a9e,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x7885df01120ee2b143d8a,0x1011010201110,[.raw 2 0x1d77f57 31 0x5370a3505340a32052d052b0a23061a081606141e150138012c012b022408]⟩,⟨2,0x32e60ada96ce1db982624,0x1011010201111,[.raw 2 0x1d77f55 28 0x12a01290128012701261421141a461601af1101380132012b022408]⟩,⟨2,0xd608c4e08ff085f3f1526,0x11010201111,[.raw 2 0x3d77f55 29 0x5380a30052d0a2c052b021d041a04160f1101380132012b0224020c0a]⟩,⟨2,0x4fbbf126dbac885ebcf1a,0x1011010200111,[.raw 2 0x1d77fd5 27 0x533052f0a22021902180416020e0a0f01380132012b022402030a]⟩,⟨2,0xe1757f9671eeda2c54e,0x1021000111101,[.raw 2 0x1f7f55d 19 0x5380a37052e021a061602110a0d0132022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4405.length) := [(0x1a4cb644e824647fd81c68,3,40),(0xc0e153febe69b667ac6c6,12,39),(0x120c691e81f2eca98c54f0,14,14),(0x11f481671e554a55bce380,14,16),(0xb1d5057d67b61fa7490f4,14,19),(0x7c28eae73d11a8e3d666c,14,26),(0xcebfe354b387a4a85f4c,14,31),(0x3406c39612129ea6c471da,14,45),(0x5f390b32fd01bb1ce827c,15,18),(0x11fad5b125660351a31a60,15,46),(0x66195b0f112b50a8865564,16,26),(0x45ce1b791d8bc791a0780,16,56),(0x8857426044fb9a10431c60,17,43),(0x1a5dc4402356d52af5f8e8,18,24),(0x188b69e4eb129953431804,18,26),(0x994f0677342c827a7838,18,40),(0x2d91601c3652892aa4c01e,18,53),(0xccc7a0f71221fbd7e203ea,18,56),(0x2fec9479388c7c97fdb1c,19,24),(0xf79a9d5801149a962fc3c,19,53),(0x8e4d675b92aff8d3e35c8,20,22),(0x191ed5282b1b3597aa814,20,54),(0x17f510a11ab79ba0e90a80,20,56),(0x66c6b6f7ba0692b6554f98,21,36),(0x6f72b98fd6a2b07faf328,22,31),(0x1a2c3adda695084df456e,22,39),(0x38da9b5c3e15a73ed3888,22,42),(0x3fcb0db14ec2aec543c840,22,48),(0x419f2a74f925a76e922fd4,22,54),(0x4b962babb827afa66d25ec,23,50),(0xc2fa85961502665d28708,24,24),(0x11b17f97cff36cf5df2b40,24,34),(0x2d88839ed4b5e0a58266c,24,42),(0x2c264aa315e719ccd40756,24,56),(0x3cb5eb66f9bd3e0a6e3040,25,50),(0xdda79ffa9c5e1c1c6eb24,26,27),(0x3eeeb0ce9914907a241836,26,44),(0x18a58d52b6b284cea9e7b4,27,29),(0xf71698f38920233104dce,27,43),(0x4c0cc252f10196fbbb8d64,27,50),(0x1e91be9821dd71d84d43d8,28,34),(0x221665bc11922332ac9614,28,50),(0x997112a6af662a230ce00,29,32),(0x776dc22f8dd0a67a860c,29,42),(0x166974bdfaddf0f156d12e,29,43),(0x47a81a64358d8b6bca6e8a,31,46),(0x1382e23825a5bff5e192578,32,36),(0xaf41624ecbaed85121b7e,32,54),(0x36363df0ad38cee1216bf6,33,46),(0x287a890419dc1f53cd26b4,33,50),(0x4d30caf2e12719b896df0,33,54),(0x10853c33b21902f1e5fc8,34,38),(0x118478701988d9d86c00e8,34,39),(0x1c57486126bcce9c5f2ba,34,42),(0x34c4e3fcdf6fee862a118a,36,38),(0x330a283259d1920c6c7df,38,46),(0x11fd2f498f5000e4b0e9b4,38,50),(0x1d84fecca7bdf0aff2b8e,38,54),(0x1bcfc372ac78fefcfa56e9,39,54),(0x5b03dfd4e7b885cbc9716,40,46),(0x5e4d042038671e4ea9fe3,41,54),(0x390e2dc47f7c7a154f31b,42,43),(0x4e88f48ff8123e3af70e7,42,51),(0x2500fd4329a02124bdfc89,43,43)]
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
theorem conclusion : AffineWireTree.Solves t4405 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4405

namespace W113Vega13.C00.N4406
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4406
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4406.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xbb93f6b86b8faa04d72,0x110102001100,[.raw 2 0x35dff5f 22 0x13602012a01290128012701261421141a461901af11]⟩,⟨2,0x639d931851a40fbe65c,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201370135012c06]⟩,⟨2,0x76ee3f4c1406e451e38,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1370135012b06012c02]⟩,⟨2,0xd7b2d8acd0e2fdf8c3e,0x120101010001,[.raw 2 0x37dddfd 19 0x12f020536053505320a23041a021604140f0f]⟩,⟨2,0x405ca82212e1c128b82,0x110101020001,[.raw 2 0x35ddffd 23 0x12f020a350a320a2d052b0a230c1a0219041802141913]⟩,⟨2,0x5ab46364f8faf2a000b,0x110101010002,[.raw 2 0x35dddff 6 0x12f02013702]⟩,⟨2,0x5c13dc1b7a2a76ab9b9,0x110101210000,[.raw 2 0x35dddff 29 0xa350a320a310530142f052d052b0a231e220420021e04192319013702]⟩,⟨2,0x3bf27e3ce69a00f7ae8,0x100100211100,[.raw 2 0x37dfd5f 38 0x12b0201c836323501e132643104f12f032a0328132702de24642302de1903a4161e1307cf1b]⟩,⟨2,0xc63fa285980f49ed548,0x110210001111,[.raw 2 0x35f7f55 12 0x1370132012e022408013102]⟩,⟨2,0x1636101bb538c322334,0x1001010201111,[.raw 2 0x1f77f55 29 0x137020a350a320a310530142f052d052b0a231e220420021e04192319]⟩,⟨2,0x8c16880449c9f74918,0x110010201111,[.raw 2 0x35f7f55 14 0x1370132012e022402230a013102]⟩,⟨2,0x146350319e34b57ee4c,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c0201370135012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4406.length) := [(0x2dafbb48ce9ff9b7ac2,1,42),(0xdeef8fffc64b4cac500,3,24),(0x1716b6964d44d299aaa,3,40),(0xb84d9059d3b1d27f06,3,42),(0x4d1816ce8677923b260,13,18),(0xc4bf97e4963cda8222c,13,44),(0x79a2520ff13b9dbeb2,13,50),(0x2c0b3915f499fb6259c,14,29),(0x173a3820db3fd5129e6e,14,45),(0x1229a62959a796a0182c,14,53),(0x991430cc6785131dd80,15,36),(0x105163cabf86ca85d194,16,26),(0x156a7fc258a06713efbc,17,43),(0x1723bb2160136ae3748,18,21),(0x3e837bd9e73758b0ebc,18,22),(0xd501e8608f555d96d4,18,24),(0x1e0399b33db133643580,18,26),(0x16ffac530091a997d78,18,29),(0xa9c83352dcebd6500e0,18,32),(0xb3a6f2e1740f03214c0,18,35),(0xae26140ff1ce0f1ea10,18,46),(0xe659348b926de9649a8,18,49),(0x233a7d8eae1ad048492,18,50),(0x26dcc92c4e865aed2b3c,18,53),(0x929dba593aded84366c,19,43),(0xbbb3cb8989ff7472944,19,46),(0x88820f75a8952bfd05e,19,50),(0x8aa9fcde540485e951e,19,51),(0x3592aa998cd1a84336a,19,53),(0x649b3295d4c7c70e98,20,24),(0x4ea4a1d946142d1160c,20,50),(0xac814b200a51ab46e9c,21,34),(0x4994ebe04e3f0d1634,22,40),(0x19efc85b5e78c2c675e,22,42),(0x11024e2bc423a8b4e7a0,22,54),(0x7acc8637c91886d9ebe,23,48),(0x2b2a6fe1bc8fbfe36824,23,50),(0x7da3f3aeea8c3645328,24,26),(0xfbdc975c7e06f30fc2,24,39),(0x118f0c44c050f38c92a4,25,36),(0x5464035d04e2133ff8,25,42),(0xfd735e9d2e55a34cd8,25,46),(0x650ba45ba536823e070,25,47),(0x3293cb5e198296a1d84,26,31),(0x3c5dc6ab512639ee5054,26,36),(0x41f1b1e1073b98cb704a,26,44),(0x60d7cdaee64c8024a73,26,55),(0xa8492d1a9ce7fa9c14,27,29),(0x1e3a5edd9240a3844e0e,27,50),(0xec7502cc27b1c4a1652,28,54),(0xb71408785940714e36,29,40),(0x4ba411ddc663d12922,29,42),(0x20cc82363e32f5fe6616,29,43),(0xb33fea50f4d66d34fa,29,47),(0xb940308ed8eb4aa1aaa,29,50),(0x4b23d865de124a89f16,29,53),(0x1394f13122471c0ee188,30,36),(0x1a2c7909bede1c0ddd6,30,46),(0x1cafd5eabb10c1d8de60,31,46),(0x16dc1657c1ec680df06c,32,34),(0x21a42b09c29182c25f08,32,36),(0x540ab864d79765f52698,33,36),(0xa556e6bdf39c75c82b6,33,46),(0x2ec0545762eb5f3b62b0,33,50),(0x5bce9e4852b6a5b3fbe,34,39),(0x56116a401a2b808700,35,42),(0x64a430b82b4f03d67d0,36,38),(0x8cc4fd0bee37c40ea98,36,41),(0x2d0895b0fe78da8bdd0,38,54),(0x44b7ec4f698d679bd7,39,46),(0x9e724c9ab7b902a71a,39,50),(0x171b86b378e081c39c3,39,53),(0x7eacebea75c203d03cb,39,54),(0x6d81542f96f32e7cfd,40,46),(0x257964996b16580a598,40,47),(0x2f2c84607a5a15b05f7,41,50),(0x42b585c5111dcb919,41,54),(0xb54c8b8bfd29211d22,42,45),(0x3d7df95ed3db1ab1689,48,48),(0x45a0468ed384e4ce5c5f,49,49)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t4406 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4406

namespace W113Vega13.C00.N4408
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4408
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4408.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x6ed76f71ef6603095bf1ae7a,0x110101000210,[.raw 2 0x35ddff7 10 0x1330201360134012e06]⟩,⟨2,0x322e490dce6fc2d6d8e3596,0x110102000110,[.raw 2 0x35dffd7 12 0x1330201360134012f020308]⟩,⟨2,0x755ed3ffddf73cafc1b888c,0x110101000120,[.raw 2 0x35ddfdf 8 0x133020136020304]⟩,⟨2,0x15f15a2e40c6d99c50344862,0x110101001120,[.raw 2 0x35ddf5f 6 0x12d02013602]⟩,⟨2,0x7567e2cd574118dd83fa83aa,0x120101010001,[.raw 2 0x37dddfd 21 0x12f0205350532052d0a23021a0218041602140f11]⟩,⟨2,0x196fbfddeca8dc582a2f485e,0x110101020001,[.raw 2 0x35ddffd 23 0x12f020a350a320a2d052b0a230c1a0219041802141913]⟩,⟨2,0x2218e2d381d0fae32cc968ac,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1860563f31c344da2006a2a6,0x2110010001111,[.raw 2 0x35f7f55 6 0x13702013102]⟩,⟨2,0x9fcdbbfb1026f9f6d6b9550,0x110121001100,[.raw 2 0x35ddf5f 12 0x1340132012e022408013602]⟩,⟨2,0x14982a4e400db0d2bb474db4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1e8fe521e4c26fe9a5997ed2,0x1210010001111,[.raw 2 0x1df7f55 10 0x137020131012c012b06]⟩,⟨2,0x14bca637d64d8e41a6e963aa,0x1001010121110,[.raw 2 0x1f77757 23 0xa350a320a2d052b0a230c1a0219041802141913012f02]⟩,⟨2,0x16fce20b03834d256c42eb02,0x1021010101110,[.raw 2 0x1f77757 21 0x5350532052d0a23021a0218041602140f11012f02]⟩,⟨2,0x6fd65b9a307cc32cbd761ec,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x232d89eed5379b06ab3db40e,0x1001010111021,[.raw 2 0x1f7757d 8 0x136020304013302]⟩,⟨2,0xbfec3b4a2d13f32a4c05b7c,0x1001012110001,[.raw 2 0x1f775fd 10 0x1360134012f06012d02]⟩,⟨2,0x5dcca5c2952854321615bde,0x110101201100,[.raw 2 0x35ddf5f 35 0x5370a3541340196330f32019130282f3c2e3c2d012701fa2302163c1201ff1b013602]⟩,⟨2,0xb3c889d9514283d243dd42,0x1001101210001,[.raw 2 0x1f5ddfd 19 0x131020004013701320130012b02230201020d]⟩,⟨2,0x15de51becef7a41db7ec2fe,0x1001012100110,[.raw 2 0x1f777d7 12 0x1360134013306012f020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4408.length) := [(0x14c2d454e84bad096be453b2,3,40),(0xbde6c6c9cce65c1f743b71c,13,18),(0x9e975692ff4bb2d70dd1d10,13,55),(0x256f2b3b62d9d2f536b2c2b8,14,16),(0x4f5054398bb78aa31f72714,14,19),(0x3c8927e53b0a726f4027c1a0,14,29),(0x1893db30f41ab68414f5a0c6,14,55),(0x1075ef371fa1c2df931e930,15,18),(0x135dff2f154f9a2084ff3b86,16,46),(0x5b9019576ce135c3bf58ff80,16,52),(0x1ae3118472c7b16cae5952c8,17,43),(0x2f611014128eab8e86b3d754,18,25),(0x41c62454164b3a9cf5acecd0,18,26),(0x283121967982ef334337b270,18,32),(0xa5c73b522e08825cd5f1062,18,38),(0x8c7f1fe33371c66043fbfcca,18,53),(0x32eff7dfe1dcbd4f1d62f772,19,53),(0x2de8a3ab01dfdc0b7c1d2478,20,43),(0x70d60fd270d201e1ac62e5c,20,47),(0x1960698543278f8b4fd10e10,20,48),(0x931c89a141a1d7c2a77e24a8,20,52),(0x16a957d33f044c6dd7cb3080,21,36),(0x2d83371ce472ab148c274230,21,50),(0xbb7ca94da0dc38bebd0867c,22,34),(0xa89c37badf387f5f10addf2,22,40),(0x8ea445963fa405f3e7ba970,22,42),(0x65ad75eb40f64ec820d3c60,22,43),(0xcba4064c5576a3bea567930,22,50),(0x45daf0f8818d8c7614feecc,23,23),(0x4e8586029c4fd798ae3dd94,23,25),(0x34e8caa2ea69ba5b6bc35ae0,23,47),(0x8e306e8b95f6bcf34e64ccee,23,50),(0x2d431a65e7e0131ae5bdb4bc,24,24),(0x347cb1459927b5cbf03e014,24,42),(0x25b54897e777f43ae66b7940,25,25),(0x16c901c112ee653d34908dbc,25,29),(0x323d749701674421e88078e8,25,53),(0xf1b3c5eeaa3c7921d6ed4768,26,34),(0x6f7df10206604b9cf1c051e,26,42),(0x9d9bb128408e25ee12a10aec,26,43),(0x1315d96de08ebbfa4d152678,26,50),(0x575304e5edc8e7f225539b2a,26,54),(0x10b4acd19146ffb769fa14c9e,26,55),(0xa5599d0af0c5e7f1aca41f08,27,50),(0xbda198585eb5da9a35f140fa,28,43),(0x70c2db5dafa064c9033f3a98,28,50),(0x22a4e3338d3bf7fb65fbd88,29,35),(0x59897bcda74240612bba85e,29,38),(0x1a7e375dc27714c9f889ee8,29,42),(0x3348b8635dd1dea1a5029d5a,29,43),(0x53fb5a3258c28a5ce94f4148,29,47),(0x83570a5d9bf172153c65304,29,52),(0x307907c45a566ee13ea015a4,30,55),(0x7a0f004ccd0a2689b1f0898,31,31),(0x7b41b372abbaad9014e8080,31,48),(0xb21fbd4f789dc911b7fb3448,31,53),(0x113571224caf93e947ee4b29c,32,36),(0x5d650964d78245070d85faaa,33,47),(0x502d7ad14f57667b85e2b60c,33,50),(0x1abe9c8cff2b9535aa99fabe,34,38),(0x3d8ab8eeaaf97d968a03bee0,36,38),(0x39b2f2e1a879050cea375ad,38,44),(0x594f91c3506c388ee7777c7,38,50),(0xd26890403cfac493f37ac1c,38,55),(0x16e6479fd0a412bae02877bd,39,51),(0xd450a775a37cab1df50051b,39,52),(0x9931a55677fbc6c5e44627a,40,46),(0x866cfb27a1fda99ab05bee1,40,48),(0x126d5a7a3e434a2fe49bd5a,41,47),(0x543c062f03aaa1f42ae942e,42,43),(0x1b1fddb3991bcc0cf48ef2d,42,46),(0x85e53df795afc046bdf30c5,42,51),(0xc8560e0667146fa88220359d,55,55)]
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
theorem conclusion : AffineWireTree.Solves t4408 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4408

namespace W113Vega13.C00.N4409
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4409
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4409.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x9535f8728695e5bf1112,0x110102000110,[.raw 2 0x35dffd7 12 0x1330201360134012f020308]⟩,⟨2,0x29334b3611dff616c409c,0x110101000210,[.raw 2 0x35ddff7 10 0x1330201360134012e06]⟩,⟨2,0xf10912e40435daca20ce,0x110101000120,[.raw 2 0x35ddfdf 8 0x133020136020304]⟩,⟨2,0x8abdabcd159cafbc0b58,0x110101020001,[.raw 2 0x35ddffd 21 0x12f0205370a350a320a2d0a230e1a041802101911]⟩,⟨2,0x24d78165df91f9673e65a,0x120101010001,[.raw 2 0x37dddfd 21 0x12f0205350532052d0a23021a0218041602140f11]⟩,⟨2,0x170fbe71daed8562fc402,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x60cacdde7332b0b4cc26,0x110101001120,[.raw 2 0x35ddf5f 6 0x12d02013602]⟩,⟨2,0xb16ddb68d8674ca518ec,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1602d13d7dd10d328066,0x1120101010000,[.raw 2 0x17dddff 19 0x13502053705300a2c052b0221021a06160f0f]⟩,⟨2,0xc24ed9c23eecad006b7e,0x1021010101110,[.raw 2 0x1f77757 21 0x5350532052d0a23021a0218041602140f11012f02]⟩,⟨2,0x2eaaa46fe47f1e496bd4,0x1110101020000,[.raw 2 0x15ddfff 17 0x13502053705300a2c052b0221081a0f0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4409.length) := [(0x889f3088c74118a878f0,3,14),(0xb3722ee3c7feb47a673e,3,40),(0x806d4bb9fc10312e375c,3,42),(0x536657082e31c1932ed74,11,26),(0x58bb150ddc6afb7af87c,12,14),(0x12289f2cbc144d00e8f0c,12,21),(0x5d1a2b7caebdd75138fc,12,38),(0x779b6b59bbda8fdf8634,12,42),(0x10011d03641ed199dde72,13,44),(0x17799176308f47d5409f0,13,46),(0x77ec69a36a8bf68386e8,14,16),(0x516e7b8ce0a922642924,14,29),(0x5d43aedd751478537bac,14,45),(0x4ff05f81285a81622f7a6,14,54),(0x113b83ce6eccb4463a4f6,15,46),(0x69039e735d15a4c0bee0,16,43),(0x31f4cb84a1af7d48ef0dc,16,46),(0x3fae6dc91d40d077eabbc,16,52),(0x1469acaedf17e3d90d18c,17,34),(0x9c114ec161bcfa7494c0,17,50),(0x64a1a3bdde6808a76000,18,20),(0x5aabdf03f04d1702b30,18,21),(0x130553d3cfaaf0bde104c,18,22),(0x382e7dc204bb2d7d1b04,18,24),(0x95c3cf4ba6dc24dea944,18,25),(0x37a65c480918e3439a94c,18,26),(0x2bb9ae0844ef22a47b4c8,18,32),(0x15dc8ba8c7eddae2bb72,18,38),(0x791643ccfdf198129738,18,48),(0x29e49602d1da51d5ed272,18,53),(0x922b0ea71d92966c917a,19,46),(0x18db9b489724ae44817f0,21,34),(0xaeee3dffbb339aabf2ac,21,36),(0x139c79cb102d0262ebc6c,22,22),(0x1b6f2d2a7d2ceee6f1354,22,35),(0x5b44e29e3ce1dfca720d0,22,51),(0x1388a4caaff6b877df3ae,22,52),(0x4514688837241a7680a58,23,50),(0x2e443ed3aee04da455db0,24,34),(0xeccee5c2ef68c683e4aa,24,43),(0x290fd58a9b09aa161b28,24,46),(0xd3d5dc3c3f791a239a598,25,36),(0x39d0c6eaf07c5437ee930,25,50),(0x756db0ae21e77fb036288,26,34),(0x2e53e2ca8f307d6fc68,26,36),(0x1d27dfc3615756253a180,26,46),(0x1c3712fee047a07585262,26,50),(0x11e202cfabf574d912baa,27,43),(0x335839d6b4d5fde54cf36,27,50),(0x1701be9c4716deb20ef30,28,50),(0x4c17e6cc1965eda2916b0,29,43),(0x83aeb5699c87c6eda7df8,29,47),(0x187d264cfacaa968e13f4,29,50),(0x5190a34b1c3d1648dfd08,29,52),(0x1a4af61a6e27ce2cd50d8,29,53),(0x4a232ec6829cb3cc0da5a,31,46),(0x1b41bd722035bd9cbfe0,31,50),(0xacb085b1cef74498802e,31,53),(0x147d76005e368142bd17c,32,34),(0xea9fd243af496323b18d0,32,36),(0x279a20f3678f6f6a0557c,33,36),(0x1ce2c1554576efd3d1d2c,33,44),(0x47cab498345dfa30f8aea,33,50),(0xdf06f8a3ace21c273eee,34,38),(0x28708f2cdaec858057ec8,34,52),(0x190eec90b3c9bf2074ade,36,38),(0x52c90523d1d9d8698f9b,38,50),(0x4c5f973886fe16eb7395,39,50),(0x720d54db2a45b9dd2f1e,39,51),(0x4ae4a3c54f1239f4b220,42,43),(0x34b2a5181a5347e8c2ab,42,45),(0x23f8b44c6c2894d48bfe,43,46),(0x52cd0c00a24a8ab212e52,45,47),(0x1c3a61ace6a287c6fcb39,45,51),(0x6d367eff2ca84dad6c074,45,52),(0x23d773b7fcb6c8a8f1004,50,50),(0x1a9dfc7606554f6171764,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x20d082c165fb45054c0,![18,11,6,-20,-8,23,-40,12,-6,-6,16,-17,-39]),(0x576b91a22d2b7a16d2c,![8,40,-15,7,25,-1,-1,-15,-25,-25,-8,8,0])]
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
theorem conclusion : AffineWireTree.Solves t4409 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4409

namespace W113Vega13.C00.N4412
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4412
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4412.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x26d537bd3c9877a7c,0x110101010002,[.raw 2 0x35dddff 8 0x12f020135020c04]⟩,⟨2,0xaad8c3592b6da044,0x210101010001,[.raw 2 0x3ddddfd 12 0x12f0201350132012b040c08]⟩,⟨2,0x1e1cf8a52f85f165c,0x1110101010002,[.raw 2 0x15dddff 8 0x12f020c04013502]⟩,⟨2,0x2deb6fb4959195402,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2d7b4d908bad34f84,0x110102001100,[.raw 2 0x35dff5f 22 0x13702012a01290128012701261421141a461901af11]⟩,⟨2,0x182d2272e743ab5e,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b024b374b32323101c82f012a042732246e1978160a121410029317]⟩,⟨2,0x233971255b1f556a,0x110101210000,[.raw 2 0x35dddff 21 0x13601320131012f022402230222020f0135020c04]⟩,⟨2,0x2124d329096e5849e,0x110210001111,[.raw 2 0x35f7f55 14 0x1350132012e0224020c0a013102]⟩,⟨2,0x66c4dbb628fa99b2,0x1201010101110,[.raw 2 0x1f77757 12 0x1350132012b040c08012f02]⟩,⟨2,0x5b9ff995d2431d6,0x110010201111,[.raw 2 0x35f7f55 16 0x1350132012e02240223020c0c013102]⟩,⟨2,0x3247282db2db516,0x1011011200011,[.raw 2 0x1d75ff5 29 0x4b374b32323101c82f012a042732246e1978160a121410029317012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4412.length) := [(0xa694ff4badadb3ad8,1,14),(0x45b845e3d9e6b940,3,14),(0x3dc409f1d74cf2f28,3,24),(0xeacc4b0f4482b5530,4,18),(0x3163ccb7fc0f89330,12,33),(0x492531f82a0c7ed0,12,38),(0x2158daee71921f3b4,13,24),(0x13c987c9e7c03f8f0,13,36),(0x8075de6c0a9318810,13,53),(0x1c1c34703d004b4,14,22),(0x2f33fda25f4bbec,14,29),(0x3e6b8cfc31a9ebb28,14,45),(0x13c9593987dfcfa4,15,29),(0x2801c233dbf8ec6dc,15,36),(0xfd638ebebd1190a6,15,53),(0x1857b0b2f4dfa3c30,16,24),(0x6bfd2f22bebb4e04,16,26),(0x11c238a5e41265da8,16,29),(0x45b845e3d9e6b940,16,51),(0x2506f17fe980fc268,17,50),(0x6ae8e37fb458d494,18,22),(0x7f7514d167245d78,18,26),(0x5609d990cd090d214,18,35),(0x49d402f4b8ae421d6,18,46),(0x1ca153fd335a85c2c,18,49),(0x3e6b8cfc31a9ebb28,18,54),(0x2b88b8e1a9c8eb134,19,46),(0xe559d6a0fcdb19c,20,24),(0x2f10372e1e54b4d54,20,34),(0x18bcb544b0f24e2ba,20,50),(0x3d26720005164435e,20,55),(0x24a73815d925902a,22,42),(0x22cc2d5ded1a109b0,22,53),(0x4525bc9e2512ec3f4,22,55),(0x47b6c77fe917ebd2a,23,50),(0xe559d6a0fcdb19c,24,25),(0x110d6e8d0c85b7aec,24,33),(0x2fbdff49e0a322212,24,48),(0x170dca4aa16203006,24,50),(0x6633bdbf334ceb5b4,25,34),(0xf409019531fce5660,25,36),(0x6bffd2b04c02d368e,25,50),(0xec905b78c8e72830,25,53),(0x5b83061a7751ead4,26,34),(0x63d0aad9a3af856c2,26,43),(0xb7edae559b4086a8,26,53),(0x3df603a45b1015c6,27,50),(0x2afd160e32487da,29,40),(0xe579bdd87db36a2,29,42),(0x1c2d5ff28eeedc8d4,29,43),(0x4d0d5dff4e0e8c06e,29,47),(0x2772fb276f8c988b0,29,50),(0x60698513d77ee89dc,31,46),(0xc459f5a7819e7fc20,32,34),(0xc459f5a7819e7fc20,32,36),(0xa6a98321a08c2a3b0,32,53),(0x5d58525b84b9ffa36,32,55),(0x1c0d68a15d3de9930,33,34),(0x15df1caffc6cc52d88,33,36),(0xe68e0fd38cae4c926,33,50),(0x8f1729f0c439a550,34,39),(0xa2a7f7d00cef477de,35,53),(0xbecb15c10ed50b46,36,38),(0x2dceecc8522a6f9e,36,40),(0x115919bb32bbdf4ee,36,41),(0x94e43e98d3b6c553c,36,48),(0x7421dfba041d5289,38,50),(0xa2780ceb48e40f1a,38,55),(0x664d4cd990f4ecb3,39,46),(0x30e1c134fc37b02c,39,50),(0x57b7fa5fea4ecc0e,41,50),(0x3ebceba719ad6dec,42,50),(0x3f1ab53de25b46647,43,43),(0x76d15ba6d30d410c0,43,45),(0xf686306114c3269bc,43,49),(0x6619ea7f334549f09,43,51),(0x589eb4540bd4137ab,48,53),(0x150fd34620334e0b33,49,49),(0x79a679288421feb8e,49,55),(0x5726575cd0606790,51,51),(0x804ca572950878104,55,55)]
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
theorem conclusion : AffineWireTree.Solves t4412 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4412

namespace W113Vega13.C00.N4413
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4413
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4413.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x7d2e32c8d0d68cc,0x110101000210,[.raw 2 0x35ddff7 10 0x1330201370134012e06]⟩,⟨2,0x7456d9f234dc5a4,0x110101010002,[.raw 2 0x35dddff 8 0x12f020135020c04]⟩,⟨2,0x1fa0e805fccca74,0x110101000120,[.raw 2 0x35ddfdf 8 0x133020137020304]⟩,⟨2,0x4a2f860889783b0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2f47731f76d7bf8,0x110101001120,[.raw 2 0x35ddf5f 6 0x12d02013702]⟩,⟨2,0x5512db373213ec6,0x1110101010002,[.raw 2 0x15dddff 8 0x12f020c04013502]⟩,⟨2,0xa6b43eae017690,0x100100211100,[.raw 2 0x37dfd5f 40 0x12b026434643302de3201963106a02f012a132704a62401962302c01903d616321201960c089a1b]⟩,⟨2,0x4937a2418bafb78,0x110210001111,[.raw 2 0x35f7f55 14 0x1350132012e0224020c0a013102]⟩,⟨2,0xc61e1045941bc6,0x110101210000,[.raw 2 0x35dddff 21 0x13601320131012f022402230222020f0135020c04]⟩,⟨2,0x1700989f46c5350,0x1001101210000,[.raw 2 0x1f5ddff 16 0x1310201350132012e02240223020c0c]⟩,⟨2,0x414821313a8f9e,0x1010101112,[.raw 2 0x3f77757 8 0x13502012f020c04]⟩,⟨2,0x11852dc04286d26,0x1001010101112,[.raw 2 0x1f77757 8 0x135020c04012f02]⟩,⟨2,0x62d46bdcea2254,0x1201010101110,[.raw 2 0x1f77757 12 0x1350132012b040c08012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4413.length) := [(0x106e44090eae0338,3,14),(0x1009e2e1ae195258,3,18),(0x5a00e7f8803bb094,12,13),(0x23b607215e70af70,12,25),(0x11249771deecc878,12,28),(0x3eca5bf21426730,12,32),(0x10d7d19fb6778b88,13,36),(0x59d61d9f3fabe88,13,43),(0x37b036eb13e3ea64,13,53),(0x53d192334e514d8,14,29),(0xc7316939c71dcc8,14,34),(0x11b67e6b68481c68,14,36),(0x12268ffa4231fec,14,55),(0x1388907b05f2970,15,43),(0xd990795e5f3970,16,43),(0x175daf98a8deeabc,16,46),(0xced6f79b99cf030,18,35),(0xf53884f86a693b4,18,46),(0x1c3b90ab9656b574,18,48),(0x14dc2834becf167c,18,49),(0x117311bc3bf989f8,18,54),(0x10a149774d34b95c,19,43),(0x4c87f29993a1ed4,19,46),(0x426b7fa50bebe8c,19,50),(0x716cd9499b61160,20,47),(0x5e6d1e5e4e19e9c,20,51),(0x596d29d4e10a61c,20,52),(0x12a8ae635af96fd8,22,34),(0x46f9fe87b168204,22,51),(0x601a68a46a7fb88,22,53),(0xcd05581c57d3844,23,50),(0x9c027213ed2d40,24,24),(0xe221f0a2aa568c8,24,46),(0x1e833bfec4ad2b4,24,47),(0x9346f7cef40cd74,24,48),(0x337de4b728edc6f8,25,36),(0x4e51765dd9bc528,25,43),(0xd9205fd704207d0,25,50),(0x1cfd570074c3edf4,26,43),(0x1d4a1cca711c06,26,53),(0x26de85d684a72b6,27,50),(0x26d5e36e25c4496,28,50),(0x10119b980357b8b0,29,35),(0xb67f73598ce0dc8,29,43),(0x2dd4dc15f363f5b4,29,47),(0x3b70524a4cfacf0,29,50),(0x860165597493c3c,29,52),(0x521a3b673b11892,30,50),(0x15c7867c3ec67550,31,36),(0x1233a57adf777bf4,31,46),(0x2048bf89355f5f0,32,34),(0x3bd2dd49526ec378,32,36),(0x6d255b61a3e92d0,32,43),(0x9ec8e982191e90,32,50),(0x13d3afb457199b8,32,51),(0x23f74cd465e0d976,33,50),(0xc9a250ad51f6368,33,53),(0x23cd2888e4498f50,34,35),(0x3aff0e5a78d1b8b4,34,52),(0x1167db6e0855cc04,35,45),(0x76d78d66dd97622c,35,53),(0x418443702007a0,36,38),(0x9ff697995c99e20,36,46),(0x4329cfca88f9a3c8,36,47),(0x144d2510fb72a2e4,36,54),(0x2e78a885806979b,38,50),(0x1ea003d6f7de22a,39,51),(0x119db43f6596fcd,41,50),(0x70d5357d89484e,42,46),(0x702058741d39f38,43,49),(0xb660b7ebb228ec,43,51),(0x121e1467ed176d28,45,52),(0x25257f1235e74044,48,48),(0x1966d246d9fef610,48,51),(0x12b355db726012ce,48,53),(0xb4314becb9501e0,49,49),(0x106ae9a2108df0ce,49,51),(0x7d797138b9dd18,51,51),(0x2e65334a72ab4b8,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 84
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4413 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4413

namespace W113Vega13.C00.N4414
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4414
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4414.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0xf03db5b19d2550d14392,0x210101010001,[.raw 2 0x3ddddfd 33 0x12f024b3605344b320a2d018c2b0227181a021802161a0e01960c018203018719]⟩,⟨2,0x2a55faefc62ae7786df4,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020136020404]⟩,⟨2,0x3187d1356fbb5c78a2e8,0x110102000110,[.raw 2 0x35dffd7 25 0x133020a362834322f01280a230c1a0e190418020d64034b15]⟩,⟨2,0x4f0130d9e3612ecd6432,0x210101000110,[.raw 2 0x3dddfd7 29 0x13302553628340a32142f282e4b2b01280a2304181c0d140c64034b19]⟩,⟨2,0x3acb271b9f2888973482,0x110201001110,[.raw 2 0x35fdf57 22 0x12d025a365a2f192e012a02290a1a2e180a17018c11]⟩,⟨2,0x5a7cd2747f2ad9707f1e,0x110201000011,[.raw 2 0x35fdff5 26 0x136012f012d06012a01290128012701261421141a461801af11]⟩,⟨2,0x4ad7c297e08103a0362e,0x110201001011,[.raw 2 0x35fdf75 25 0x136012f012d02030805360533052f052b06180215020d0a0f]⟩,⟨2,0x168573919e26316c83f6,0x200100111100,[.raw 2 0x3fdf55f 23 0x12b021e360532052f192d01280c0e0a0d0a0c0a033c13]⟩,⟨2,0x741face812e05bca7d36,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2ea21b7a165016b8ae2e,0x1001010110021,[.raw 2 0x1f775fd 8 0x136020404012d02]⟩,⟨2,0x2450bd2bd53a088ae6fa,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13602012a012901280127012614214620141a01af11]⟩,⟨2,0x4042fc3568d2e4dbd1aa,0x110101200100,[.raw 2 0x35ddfdf 43 0x4d83603db3407b63302933102933005ee2f03db2e02932b062a0b27082608cc2308cc1901360204020306]⟩,⟨2,0x28b178c4eed72aa4d9a6,0x1001210101100,[.raw 2 0x1f7775f 33 0x5a362d3419330a32053105300f2f2d2e322d052b01282018140c501b012f020104]⟩,⟨2,0xa123c5c0ae85403fd4e,0x1110101010002,[.raw 2 0x15dddff 8 0x12f020c04013502]⟩,⟨2,0x172bbfeec34fd4bc2bf8,0x1100100211100,[.raw 2 0x17dfd5f 33 0x12b020c0419361e352d320f3128303c2f232d1423021d081c1a1910160815641b]⟩,⟨2,0x950b1f554b946271bb8,0x1001012111001,[.raw 2 0x1f7757d 25 0xa362834322f01280a230c1a0e190418020d64034b15013302]⟩,⟨2,0x4e519199ab915daae5d2,0x1002010100011,[.raw 2 0x1ff77f5 21 0x136021e3423322331412e1e2d01260a1d0c1a3c11]⟩,⟨2,0x4f46d3f22f1eb7f558,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x1740e747450f55100b1e,0x1001012110001,[.raw 2 0x1f775fd 26 0x233641347d2f01283c230c1a221918180a0e020d019615012d02]⟩,⟨2,0x1d8cfdfb64a9801a1e86,0x1010101112,[.raw 2 0x3f77757 8 0x13502012f020c04]⟩,⟨2,0x3718ae9ca1f1bea8a0ec,0x1001010101112,[.raw 2 0x1f77757 21 0xf360534052e052d021f041a021602111411012f02]⟩,⟨2,0x4686994a04c8e2aac61a,0x1211011000011,[.raw 2 0x1d75ff5 23 0x1e360532052f192d01280c0e0a0d0a0c0a033c13012b02]⟩,⟨2,0x13b812fd57c3c00fd2e8,0x100101200100,[.raw 2 0x37ddfdf 20 0x13601340133012f012b0a0136020a0204020308]⟩,⟨2,0xd2fd1c2677bbb9cf6de,0x1000121111100,[.raw 2 0x1fdd55f 14 0x134022402040601360132012e06]⟩,⟨2,0xff145254af49a635b9c,0x1002101111000,[.raw 2 0x1fdd57f 27 0x1310203040f3605350a330f32052f142e0a23021a0418040e1415]⟩,⟨2,0x15f424128b3ee39274d8,0x1001201110000,[.raw 2 0x1f7d5ff 19 0x131020a3605320a2e0221041f021802100f0f]⟩,⟨2,0x8237f1b2f5179e35d90,0x1010201111,[.raw 2 0x3f77f55 21 0x1350201320131012f012b02240223040c020a0211]⟩,⟨2,0x1b5f37593d1c01dcfbbc,0x11011200011,[.raw 2 0x3d75ff5 33 0x19361e352d320f3128303c2f232d1423021d081c1a1910160815641b012b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4414.length) := [(0x7f3d63bd021c4e30350,3,38),(0x1347637cb78319d76746,4,40),(0x245e0fa12e9fb8ff94ca,12,38),(0x5187a15504bec3c49a4,12,39),(0x154c59216566a2ce9ec,12,42),(0x3d686626e50e1cce6fd4,13,13),(0x28fc0f3963bd3dbe90d0,13,14),(0xe6941a58f558040fda58,13,18),(0x1d298bb833a959649c84,13,31),(0x396c6090ebd26462929c,14,14),(0x10fc31f0fad1b6345eec,14,16),(0x58e85a1d0768014a6374,14,22),(0x6457cb1e910b98af08f4,14,26),(0x62684a84e1dde3521718,15,16),(0xc623859fcded22d4f48,15,17),(0x6e641cc38328f55aa68c,16,22),(0x6b40fc7f0212806e2bcc,16,26),(0x48a132e7d2db22c15f1e,16,46),(0x15f4f335ab8edf14ce50c,17,43),(0x8bba41f94b761ef1aeda,20,50),(0x18f23307d1b01c8a00226,20,52),(0x15037603068966e1a3ca,21,54),(0xdddca8094c19eeeba6,22,40),(0x722a625b3be29063a4e4,23,50),(0x20f02aaa81e5cf54f260,24,38),(0x99e1757f11e1a139f4,24,39),(0x5f82b1c6b484d822172,24,41),(0x1808c9eaf9f7752c94e,24,42),(0xac97064aedc0eb45e0,25,29),(0x1e2e11f5552d6878c78,26,40),(0xcdb387e39a294785ab90,26,43),(0x2b14dc0a2728fb7e3496e,26,54),(0x15026085fe4a2ac3f030a,27,50),(0x694a790e844338ffab50,28,48),(0x2c128aed8d196abec608,30,46),(0x174a63deee91d20724010,31,46),(0x163c96ea8ece52a2981f4,31,50),(0x3b2af84f948e436d28e,32,39),(0x6c28a6499e2d4ea06f7e,32,43),(0x8272ff49067f4d55e478,33,50),(0x17cc1156e656aa714228,35,42),(0x2e20a40f34dd00e3dcee,38,43),(0x1337eb3a67c408d099f0,38,45),(0x2f6fbc8918aa95fa77a,38,49),(0x55fe4bed537b80c12ac8,38,54),(0x73e17746d231eb8b76f,39,46),(0x21978fbf52cc9c4e2280,39,47),(0x8ba7510efb447f6d743,39,49),(0x2a9ce29cc7d3aae1d732,39,51),(0x10c110bd6cbb4346139b,39,52),(0x24bb87f71c86d4559fb6,40,46),(0x1cdff3a443dde04cc345,40,48),(0x149a3d46ab0e5b1ac2cc,40,49),(0x38b0f400a2e1b7f16de0,40,52),(0x28e3ae49703b8e8aa19a,41,47),(0x1ae2284e3ece7e582704,41,49),(0x3389936d6524f06c170d,41,50),(0x1f23cfd1bd7ebfe5e4d2,41,52),(0x1fdfa35bd1c7f5946cd,41,54),(0x1c45f4df1179d94ed31b,42,46),(0x97bedc3e1009347859b,42,48),(0x43e835667fe6f49c10d,42,49),(0x1709cc03ccc00568e877,42,51)]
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
theorem conclusion : AffineWireTree.Solves t4414 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4414

namespace W113Vega13.C00.N4416
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4416
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4416.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x20fd16b654ba,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013302]⟩,⟨2,0x3afc18cecf6,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b020a341e320530142f052d28240a230a190e160a150612140c3219]⟩,⟨2,0x2149e8910a80,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2c28eee7332,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x9c178042896,0x1001010112001,[.raw 2 0x1f775fd 6 0x13302012d02]⟩,⟨2,0xbb523eba0aa,0x1002100111000,[.raw 2 0x1fdf57f 8 0x13402012c020204]⟩,⟨2,0x5eeb8317a8,0x110211000011,[.raw 2 0x35f5ff5 10 0x12c0224040134020204]⟩,⟨2,0x23e4e4b23e4,0x112011000011,[.raw 2 0x35f5ff5 8 0x12c020134020204]⟩,⟨2,0x1d93a481044,0x112011000111,[.raw 2 0x35f5fd5 8 0x12c020204013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4416.length) := [(0x18dad16b82d4,1,33),(0xb9f29ae5960,2,16),(0xf016fec58c98,2,34),(0x830fba48d6c,2,42),(0xf043a5c3134,6,16),(0x65b704247e3c,12,13),(0x5994c198894c,12,33),(0x46ace833b45a,12,51),(0x5f345730fc0,13,22),(0x2a1d4b2590c6,13,45),(0x5ea16c1428c,13,47),(0x1ff1305dc6b8,13,50),(0x1244437da90,14,22),(0x12494ca54d56,14,46),(0xa3b0e1870d8,14,50),(0xf4ec5b82f9a,14,51),(0xc1e8c0b11d2,14,52),(0x2218b1bd4d18,15,51),(0x2be090f42a62,16,45),(0xe1c5adb72,17,48),(0x11dc9412ebb8,18,24),(0xa35b73d2e16,18,46),(0xc8f9b39f08,21,45),(0x82406652ab6,21,48),(0x909746bf5e4,22,24),(0x539c0b6b9cc,22,26),(0x36bb65eaefbe,23,47),(0x3d36053fed0,23,48),(0x4581badb50ac,24,34),(0x397e8c93ba7c,24,36),(0xbd8c51f898,24,42),(0x50966f220384,24,44),(0x562b6dcc134,24,48),(0xa96e5e7e59c,24,51),(0x42e6c46fa944,24,52),(0xcf1fcd5ce18,25,25),(0xcd8264f93a8,25,34),(0x40b700a6e4f4,25,35),(0xb7d8d28ed10,25,36),(0x5a878c161caa,25,45),(0x8472cde4e2a,25,48),(0x1f11843212ca,25,50),(0x36bf5aed752e,25,52),(0x5da1d303a728,26,34),(0x297f6694760e,26,47),(0x5e2f3c46e00,27,50),(0x4d9f95d037c0,29,35),(0x39080ed1a002,29,47),(0x206e31f63fa,29,50),(0x11dba655c452,31,46),(0x928ab1ddbc,31,47),(0x856aad2e9544,32,34),(0x1f1bbc4cb96c,32,35),(0x8a6fb164a478,32,36),(0x330f4144f92,32,43),(0x44b20a7d4e06,32,45),(0x5f69481a9f8,32,48),(0x15b8ca2e2ece,32,50),(0x3eb788bc1df2,32,52),(0x1c1624ee5628,33,34),(0x1b67fd5ee0f4,33,35),(0x16ac08f50a8,33,36),(0x2e35f77a04da,33,45),(0x2a2df9179d90,33,50),(0x111e8d730c96,33,52),(0x451c249d0ece,35,43),(0xa226f9cf3e2,36,49),(0x1c37506d59,40,47),(0x2f09a52246e,41,47),(0x277859484f33,44,46),(0x52db0f608483,45,45),(0x7b3b7d7b802a,45,49),(0x64279f3e6e91,46,51),(0x3966dac7359c,47,51),(0x19de2a47cbd9,48,48),(0x10072baf8597,48,49),(0x11ec498803c3,48,51),(0xeb7616b1300,50,50),(0x45f73288080,51,51),(0x8341293cdee7,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t4416 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4416

namespace W113Vega13.C00.N4419
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4419
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4419.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x38b99667432e76a,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013302]⟩,⟨2,0x18b0aeba9dc741e,0x110101002100,[.raw 2 0x35ddfdf 8 0x136020133020104]⟩,⟨2,0x2636cc8165cd14e,0x110102001100,[.raw 2 0x35dff5f 22 0x13602012a01290128012701261421141a461901af11]⟩,⟨2,0xab8d0d1df041c4,0x110121000110,[.raw 2 0x35ddfd7 29 0x19352d3423320a300a2d0a2b3c24021e061d021b041910184b19013302]⟩,⟨2,0xe193548718483a,0x2110101000110,[.raw 2 0x35ddfd7 6 0x13502013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4419.length) := [(0x42f8020675fa894,12,21),(0x156dc08dde69514,12,38),(0x16e5caa93a59ec,14,14),(0x1ce9bad5463f5e8,14,16),(0x14fed13c894bbf4,14,24),(0x28be4d9bdfd2140,14,29),(0x6257cc36a2508c0,14,34),(0x11b0cabb727a340,14,53),(0xfa5c1ddc04e556,16,43),(0x124c207159bf3d0,16,46),(0x1b8ae858fa57b98,17,34),(0x11d63f257aaeef4,17,53),(0x174a3159d74be56,18,34),(0x1c8c9f50b999d8e,18,46),(0xfa5c1ddc04e556,20,54),(0x52209d6e524049a,21,34),(0x1f4b83bb809caac,21,36),(0xfa5c1ddc04e556,21,50),(0x23c5d4f3e0659e0,21,51),(0x6424d8be685bbc,22,26),(0x1c8c9f50b999d8e,22,46),(0x10d8fe94763b068,24,24),(0x37253144e4745c,24,26),(0x60bbc28d89a9a42,24,46),(0x6698ce5cc5a8fda,24,51),(0x14521c4e7720a38,25,29),(0x4331cad44b67c82,25,34),(0x11417ee7d7d815cc,25,36),(0xa2c46de1b5ddbc8,25,50),(0x4bfb9eb2fffef4a,25,53),(0x192a8e8ec75abbe4,26,34),(0xa58c93225281c24,26,46),(0x8d9601565446de6,26,50),(0x40d217e25823040,26,53),(0x13d0aa51be49a4,27,29),(0x9e34196844742a,27,53),(0x2cdba0f6f57ef1e,27,54),(0x3eeebc54d1ca430,29,32),(0x22a56993ec38c8,29,38),(0x391df6b9913ba,29,40),(0x4499c400557b2e,29,42),(0x3286d69edfd8f82,29,47),(0x1b2a9be6fa2f04,29,52),(0x690a87c99975662,30,34),(0x187b71b53105f50,30,50),(0x22211902971091e,30,53),(0x3354c1dabc475aa,30,54),(0x4664784e90e0cde,31,46),(0x1e7705a46fa9764,31,54),(0x24f58fb20f2af2e,32,34),(0xca9791af096a96c,32,36),(0x8f7bf05cfaf958,32,53),(0x94f4f6431da2270,33,34),(0xa28c9a3fed9f906,33,50),(0xae90cfb723064e8,33,53),(0x277dd6f96d3cd24,33,54),(0x1fc364afc3dab82,34,38),(0x865d1ab55ec488,34,42),(0x109915e79f829ec,36,38),(0x7b1c95d59094,36,40),(0x183be7d1af9eb12,36,42),(0xd221148b1f52dca,36,47),(0xb98e71b7ab1811,38,50),(0x1d6d6013d7fa57,38,53),(0x9c443bdb6c13a6,38,54),(0x2ef521f4cd6551,39,50),(0xbcd25ecf99a549,39,54),(0x34e072c4c3bd6e,41,50),(0x4c77214e2193b3,41,54),(0x800985edb4bb65,42,50),(0xb8f4f2d0de4a2e,42,51),(0x7c6d6e9b60de68,42,53),(0xcc290e45fcc44fa,45,47),(0x1cda919f8cee0d4,45,49),(0x65ca4c8d83f0284,46,46),(0x1cbc88bbc9a88252,47,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x10faa1705c5d628,![1,-4,1,-4,-1,0,0,1,2,2,0,0,0])]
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
theorem conclusion : AffineWireTree.Solves t4419 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4419

namespace W113Vega13.C00.N4422
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4422
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4422.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x10371d4ffbed3fe,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013302]⟩,⟨2,0x10f8bcd71e5492,0x110102001110,[.raw 2 0x35dff57 10 0x12d0201340133013106]⟩,⟨2,0x2035f703a1fc3a,0x110101001120,[.raw 2 0x35ddf5f 6 0x12d02013602]⟩,⟨2,0xb94f1092ebf710,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201370131012c06]⟩,⟨2,0x4a3be6d442cd4,0x100100211100,[.raw 2 0x37dfd5f 19 0x12b02053505320530052f0419041602120a0f]⟩,⟨2,0x6e8babd7965de,0x1001010112001,[.raw 2 0x1f775fd 6 0x13302012d02]⟩,⟨2,0x7028068d7735ea,0x2110010001111,[.raw 2 0x35f7f55 6 0x13702013102]⟩,⟨2,0x719cfddae0545a,0x1001010110021,[.raw 2 0x1f775fd 6 0x13602012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4422.length) := [(0x498cd3e4e422448,2,34),(0x4528ae69a7c66ce,6,56),(0x5c1077b2c79e64,14,24),(0x2c81d91da92a7c,14,27),(0x38afd872bdd9684,14,36),(0x19455cd92a9d954,14,50),(0x20b5d72316f488,14,53),(0xb36c097bf8d1d6,14,55),(0x31ef79fa370aca4,14,56),(0x237c758d0326e8,15,50),(0x2d8bc3174f7a20,15,51),(0x21ce082ef4a3c8,16,47),(0x1429b76d228579e,16,49),(0x5317b8de594e10,18,45),(0x358ea71ec412d6,18,50),(0xd0971c2540ddd8,20,35),(0x260938e81d0de4,21,36),(0x2f2bcbb13a4ac6,21,43),(0x1cd6d0647c03314,21,50),(0x129a74a413babb6,21,53),(0x5d7d681f196f4c,22,26),(0x67c65707ad5f16,22,43),(0x1a757459a808a56,22,46),(0x5b327873b1ed96,22,55),(0x160c2d4b51be5fa,23,48),(0x3de5f0e16cbdbc,23,50),(0xfd94c0f720e34,24,24),(0xdb55917fca18a8,24,34),(0x8f121cc26de7c,24,42),(0x263033168b8630,24,51),(0x3a3e49c6dacb5d0,24,56),(0x1c993f46f458126,25,47),(0xfc9e1e44245470,25,48),(0x23c696e075575e0,25,49),(0x4f041570c14926,25,50),(0xbebc32b073d77e,25,53),(0x25df45ad882bcc,25,54),(0x178646299babc2c,26,34),(0x7f1e450e94adb8,26,35),(0xe2e401f9750b44,26,46),(0x53983df267c34a,26,50),(0xd61e59d85acd74,26,53),(0xa6234fa6715344,26,54),(0x79d37019c3f89e,29,52),(0x12306d9ead0d448,31,53),(0xb2204e1aacdf88,32,34),(0x1a0ed13ad846cd2,32,43),(0xd304bcf78b3a58,32,48),(0x11aaf9028282962,32,53),(0x1a3ca53699287e6,32,56),(0x1a76ff70593f20,33,35),(0x11adec6bd120c54,33,47),(0x2bccc077f014f16,33,50),(0x1b76b869675d348,33,53),(0x1910844e93271ca,34,52),(0x2bda817383e50a,35,43),(0x367d33e04ee2d86,35,45),(0xce71a966e5c6e7c,35,54),(0xd994f3bf1918de,36,47),(0x76dea5f768b53,38,48),(0x31f9d896133828,38,50),(0x2118790a86cca4,38,55),(0xddd40927d57d6,40,45),(0x1b5cacc78c6ad2,40,46),(0x465b32dfaa994,40,50),(0x27dec1422aa670,41,46),(0x917d69dbaebf5,42,46),(0x1802e68695ade0e,43,46),(0xd7ae378dea9a4d,45,45),(0xea1b2c89854759,45,49),(0x4e44f40dc81538,45,53),(0xcdea6ba5e7f0f3,45,56),(0x1463f1223826089,46,55),(0x49569ba0881d1fa,47,51),(0x5feb0f0d9b78bec,47,56),(0x1b35c2324175900,48,48),(0xffb2575cc24c99,48,52),(0xb1168fe58b2003,49,56),(0x9a391106e221b6,50,55),(0x181c71ba898a17b,51,51),(0x1f4e04b2d60b02c,51,56),(0x6af47ce7083d1,52,53),(0xf2f036e76a02fa,55,55)]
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
theorem conclusion : AffineWireTree.Solves t4422 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4422

namespace W113Vega13.C00.N4425
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4425
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4425.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xcb446620bb2c51f45b170,0x110101000112,[.raw 2 0x35ddfd7 6 0x13902013302]⟩,⟨2,0x288c261ad3715fc1132386,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013302]⟩,⟨2,0x7d23e0ec61ed7d8476f7e,0x110101020110,[.raw 2 0x35ddfd7 12 0x1380131012e020108013302]⟩,⟨2,0x8f3bbf787b01f3ea71cb6,0x110101001120,[.raw 2 0x35ddf5f 6 0x12d02013602]⟩,⟨2,0x5c96882bc5cc7a809ec9e,0x110102001110,[.raw 2 0x35dff57 10 0x12d0201340133013106]⟩,⟨2,0x3acb2252338b4b68f9b11a,0x210101010001,[.raw 2 0x3ddddfd 16 0x12f02013a013502330132012d012b0c]⟩,⟨2,0x11ce599a39b71108d5a514,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201350133012c06]⟩,⟨2,0x245ab399212cdde85686fc,0x110101011200,[.raw 2 0x35ddd7f 14 0x13801330131012e012d0a013a02]⟩,⟨2,0x1b700b6e2e8a9859456402,0x1001010101112,[.raw 2 0x1f77757 10 0x13a0133012d06012f02]⟩,⟨2,0x9afa1e697235da2710ea6,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1350133012c06012b02]⟩,⟨2,0x426e06602decad2648062,0x1001010100211,[.raw 2 0x1f777f5 14 0x13a02013801330131012e012d0a]⟩,⟨2,0x15baf6cd4120bc4f620fb2,0x1001010110021,[.raw 2 0x1f775fd 6 0x13602012d02]⟩,⟨2,0x3755db8184994255a81c0,0x1001012110001,[.raw 2 0x1f775fd 10 0x1340133013106012d02]⟩,⟨2,0xb93dcb32ec67a4135553e,0x1210010001111,[.raw 2 0x1df7f55 10 0x137020131012c012b06]⟩,⟨2,0xf15f1dc6bdadb98d083a6,0x110012000111,[.raw 2 0x35f7fd5 10 0x1340201330131012d06]⟩,⟨2,0x18b6317b450b663ab9e4a0,0x110210001111,[.raw 2 0x35f7f55 16 0x13a01330132012e012d02240c013102]⟩,⟨2,0x6fc0030cbe3d6054cc3c0,0x112010000111,[.raw 2 0x35f7fd5 14 0x13a0132012e0601330131012d06]⟩,⟨2,0x32834a573562d07b049ba,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x1310201340133012d06]⟩,⟨2,0x18d5360ba2b6ad40c6f5e,0x1001201110000,[.raw 2 0x1f7d5ff 16 0x13102013a01330132012e012d02240c]⟩,⟨2,0x42475c4f3c948e63e38d4,0x1201010101110,[.raw 2 0x1f77757 16 0x13a013502330132012d012b0c012f02]⟩,⟨2,0x18be4366e3b4d12d666d6,0x1001101210001,[.raw 2 0x1f5ddfd 19 0x131020004013701320130012b02230201020d]⟩,⟨2,0x5670938d784fcf7059446,0x1011011200011,[.raw 2 0x1d75ff5 19 0x53505320530052f0419041602120a0f012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4425.length) := [(0x1767ed9f9ef4fb22574794,3,38),(0x47405d79d7dd23684cd4e,3,40),(0x5eeefa11623fcc6f2da9b0,10,18),(0x2a32cb0111b370b8d7b6cc,14,20),(0x7a7564c88ecfba250bf382,14,54),(0x36a510e3fc2192491b28f2,14,55),(0xce7b7ebdf50a1ef6c39ba,15,43),(0xec93649bd9522710bb7e0,15,45),(0x7fb1c2f48352ba9e0af8bc,15,58),(0x1c769c870d50ff34aa0350,16,46),(0xacc124fa580726bd5d3e5c,17,34),(0x2e378842ba831f279beccc,17,43),(0x6f6d43d316cc4a74dff756,17,50),(0x5eaad2608676d3355e26a2,17,53),(0x1204e1b27e1db7c9b25498,18,22),(0x1a22ef780bb02d7b723860,18,35),(0x93d0386207eb5a9ee3e03c,18,46),(0x94fb5363657b917a300582,18,49),(0x7edbe2ff3da9c07f28c26,18,53),(0x147ce58c1b040c167236c2,19,49),(0x3c5106254b442f794ec28,19,53),(0x4ff0a53517acbc620c415a,19,56),(0x61ff886ea61b705138d2,20,48),(0x3e2bb1e7b4f392d310b91a,20,56),(0x7d9644f9ba463e0f36a22c,21,36),(0x541b82f8ebabd329030c58,21,50),(0x8f410ad9432f5a69c343c,22,22),(0x584779065d04baaa05996,22,39),(0x28a9005e3bfe720ce7025a,22,43),(0x1d287587a612bdd0d99c96,22,55),(0x9642804e5082aadeffb3fc,22,58),(0xc59d8caa6affee3eec086,23,50),(0x1029fd1df774b05c6eb900,24,24),(0xeef9b97ba46a8d6e8a4d8,24,29),(0x8641dacbcdbe10e143a5c,25,29),(0xe34c0a425eed1dc65a6750,26,43),(0x2ae522646e42a30697d132,26,50),(0x247d94b040f9c6c6a710e4,26,54),(0x5578501a0b8d56dc535f12,26,55),(0x474f4da418337561c8520,27,29),(0x5136a5886b4aa4adfed18,27,46),(0x2ebeeb5e461858eec35d66,28,50),(0x49600a86ef18bf7dfd98d0,29,52),(0x4cea438551ed09d9a41f6,29,58),(0x10bed24dc8e0eb2ae7fbfe,31,46),(0x62f860382aebe7503584d6,31,50),(0x5068762ea1dce2d186e59e,31,53),(0x80fa99f4d992addc4b1936,31,55),(0x317ff9dbbfaa067ded1c0e,32,43),(0x1b4a5aa970d77d43a307ce,32,50),(0xbdba6be99d0d083d9c9a60,33,36),(0x80b59f056a2ebc04cbd156,33,50),(0x3f55bda36e50321fb762ee,33,53),(0x955916d222cfe602caba4,34,42),(0x7f5e4c60e7df3d500ed0,35,39),(0x2119ecaa05d6296f537528,36,38),(0x36d97b775fa7ad0ff819,38,43),(0x89c16958bf8240bc27c7d,38,45),(0x60755a7328b221ba2c5eb,38,50),(0x458197d1bc9451b7b159f,38,55),(0x16636e4925416d882f27c,39,43),(0x65b21e5c59da47dbcc2ff,39,46),(0x117f2dba586c7121f2736,39,48),(0x111eee40a3fd0ff4167228,39,49),(0x13dd31be680580fd2b0eba,40,51),(0x14fb1ee3d1fcee966a314,40,55),(0x29368707330dd6bdd447e,42,46),(0xaf9beb7030f907ff60b62,42,50),(0xe40273aaa5de619a79c39c,48,48),(0x46bec7318cef7de345b925,49,49)]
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
theorem conclusion : AffineWireTree.Solves t4425 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4425

namespace W113Vega13.C00.N4426
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4426
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4426.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1eac1cf5ece45570d5b046,0x110101000112,[.raw 2 0x35ddfd7 6 0x13902013302]⟩,⟨2,0x3f9c42042c7b8e2a85df22,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013302]⟩,⟨2,0xcdeb268d86dbe8127f5d8,0x120101011000,[.raw 2 0x37ddd7f 23 0x13a020539053805360531052f0a2202180616020e0f13]⟩,⟨2,0x7a20a9105df5cff67e018,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1350133012b06012c02]⟩,⟨2,0x25d0bc3b13c816c9ee0f8a,0x1001020111001,[.raw 2 0x1f7f57d 28 0x1330202f738323502290327039024141f141e321d321b461804a615]⟩,⟨2,0xc266d5e35d9797ff33f6c,0x1001010111002,[.raw 2 0x1f7757f 6 0x13302013902]⟩,⟨2,0x835d4965e122b5917834d2,0x120101010001,[.raw 2 0x37dddfd 21 0x12f02053a053505320a23021a0218041602140f11]⟩,⟨2,0x2bb1c810a0d3f9ec7113ce,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x1310201340133012d06]⟩,⟨2,0x1841df8739bff96637c12e,0x1210010001111,[.raw 2 0x1df7f55 10 0x137020131012c012b06]⟩,⟨2,0x1cf395fee0799c6e44f14c,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201350133012c06]⟩,⟨2,0x2360836c2cceb6f6842562,0x1001010121110,[.raw 2 0x1f77757 27 0xf3a05380a350f320a31052b0a23161a0418021402102817012f02]⟩,⟨2,0x18ca82cfcd41e2e62ac1ba,0x110010201110,[.raw 2 0x35f7f57 19 0x13701320130012b02230201020d0131020004]⟩,⟨2,0xc3e238f0529543519708,0x1021010101110,[.raw 2 0x1f77757 21 0x53a053505320a23021a0218041602140f11012f02]⟩,⟨2,0x17b95f445220877638b74e,0x110012000111,[.raw 2 0x35f7fd5 10 0x1340201330131012d06]⟩,⟨2,0x3666832c83b81fe8fdce2,0x1201010111000,[.raw 2 0x1f7757f 12 0x13502330132012b08013902]⟩,⟨2,0x7a3d584d5d604ffda3120,0x1001012110001,[.raw 2 0x1f775fd 10 0x1340133013106012d02]⟩,⟨2,0x7fc88761ad4e6820363de,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c0201350133012b06]⟩,⟨2,0x3c7f79d0f6b4658f5bc7e,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1350133012c06012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4426.length) := [(0x469343e47573042aa191b8,13,18),(0x7914c89bc6e2bd4af451c,13,55),(0x234dbc68ec626e626b7960,14,29),(0x906fc4aa009b5f88f28da0,14,55),(0x4d1d2a635a023f284c7a0,15,18),(0x140a695f076a15d35f6d38,15,55),(0x444228d69dd82f917ff4e2,16,43),(0x23a7fbd95d072919f66688,16,46),(0x21dfe0bb091ba7822a4a2c,17,29),(0xf516da03f70a129c842afc,17,34),(0x45faec05d5c4ef2090d6fc,17,43),(0x125f46b4c03b2f21daeffe,17,53),(0x1cca487aba2f0fe5ea0988,18,22),(0x13af67dfdb691eddd7ee48,18,32),(0x20cc4f21bb48f26fabbdf0,18,46),(0xa28985d28c66324267d446,18,49),(0x31028d5601a9acff6e867e,18,56),(0x46983d8b9f85feec6856e2,18,58),(0xc632d4e6cd987e32723a0,19,26),(0x291b7832843e359c02994,19,29),(0x73ede43a3332aac401f1e4,19,49),(0x3db45c5432f8205e9c70b0,19,53),(0xc4b324a40ee6ccb99a8cf8,19,56),(0x393541e4a7536cc4e51724,20,56),(0x671693a382fae45d5d0920,21,36),(0x29183343acf598499f28b0,21,50),(0x3e61933953496a4068cac,22,39),(0x3a3f33c8c62d2fa1b5fae,22,40),(0xcd69bc35664e1a0e8803c,22,42),(0x1b29f592f0e29747e0cc32,22,43),(0x9b3dc3d1bcf234098f9868,22,50),(0x1a2a9dfede3c8d8fd79560,24,25),(0x22d5829356a1bc1331c2cc,24,31),(0x87d617e7adacac7a633f8,24,42),(0x392770818b1848010134a4,25,29),(0x2cc090d48e1c5d1db8724,26,42),(0x7918e34d9a563afac1f46a,26,43),(0x2e82ea4fc5caf3fc0f6b0a,26,50),(0xc9c0402c27b2f5c00abd56,26,55),(0x907cd33a4fe0fbb8118b9a,27,50),(0x70ddd3973204c73a3b000,28,34),(0x6442631f6d0b4b65af7312,28,43),(0xdf13345c530d93118d9f4,29,29),(0x13687a6a4b8a5e8f9ef920,29,32),(0x71cea807d70c0c8949f0b6,29,43),(0xbe69ff387d3d3981793238,29,47),(0x57409a7606ba0ff1dad42c,29,52),(0x46849e2f4306632f3d93c4,29,56),(0x49186d8c7c28b41dcea6e0,31,53),(0xc9ce2442ffc48e26354634,31,56),(0x64b9835669c9fec813d786,31,58),(0x4e22d676a14e14763f74dc,32,36),(0x416d47348688df96c8a244,33,36),(0x24e861d18953a0aa9ec3f8,33,43),(0x3f20fd9e6ce35b7bfab7ca,33,50),(0x23c3a288ff7543004a4d34,33,53),(0x2804ac5ab4555111628f3c,33,55),(0x1b8f9a8553084796e79556,36,38),(0x3a5e81653e1ca1ce24b4a,38,43),(0xbc40e6166d9e972d6eb2,38,50),(0x17bd54dd8ddb043c38c24,39,43),(0x7746b150f79d286d80cab,39,45),(0x8c7972c622b181100a79f,39,48),(0xb82558c9115fd94d4059b,39,49),(0xb5de7a20c775e884e49c4,39,50),(0xec6c95707395344fd3847,39,53),(0x620892282ceba07610a32,39,56),(0x118725792e598074fab37,40,46),(0x1488d89bf39c7cb7a82165,40,51),(0xa948a9150a30cb0f2ea11,40,58),(0x27d183cb17fa3e35ea3b2,41,57),(0x606548d28e3120a7926b3,42,43),(0x1ea2d117ffadf377884ab,42,50),(0x48e5dcdfcf7047bf3ea099,48,48)]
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
theorem conclusion : AffineWireTree.Solves t4426 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4426

namespace W113Vega13.C00.N4427
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4427
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4427.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x11ca7791f3657ceaf5c6c0,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013302]⟩,⟨2,0xd639a1ded4f84a60fa128,0x110102001110,[.raw 2 0x35dff57 10 0x12d0201340133013106]⟩,⟨2,0xbb243798828cb6be4dec,0x110101001120,[.raw 2 0x35ddf5f 6 0x12d02013602]⟩,⟨2,0x55ad371ae0a90f344f3ea,0x110101021000,[.raw 2 0x35ddf7f 12 0x139012f012d060136020204]⟩,⟨2,0xd53877ac1629f9d4c5fb8,0x1001010121000,[.raw 2 0x1f7777f 31 0x1390219380f361e3505300f2f282e192b012a1a210c1d121908180815641b]⟩,⟨2,0x23872fe2f266bc88ad5b1e,0x1001020111000,[.raw 2 0x1f7f57f 21 0x139023c34012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x74aa6ff76d1a33eff35ee,0x1001010121100,[.raw 2 0x1f7775f 10 0x139020204012f020104]⟩,⟨2,0x111ac966654f4d11cd4d76,0x1210010001111,[.raw 2 0x1df7f55 10 0x137020131012c012b06]⟩,⟨2,0x89e7ecb7fa648a1a783d8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x17ece03ab5f8c75fe49ea,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1330131012d06013402]⟩,⟨2,0x25864e8fc4d449c1d0f754,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x1310201340133012d06]⟩,⟨2,0x52941c542729c43ee972a8,0x120101010001,[.raw 2 0x37dddfd 19 0x12f020539053505320220021a041602140f0f]⟩,⟨2,0x23335c6f0ef53defa1204,0x110101021100,[.raw 2 0x35ddf5f 17 0x13901380131022e012d0206020d013602]⟩,⟨2,0x67dbf5149a2de6d2c2faa,0x1001010121110,[.raw 2 0x1f77757 34 0x1dc396e386e35372d232b03271e20341d01aa1a16191e180e14081003951b012f02]⟩,⟨2,0x580b5fa846bd210a492d8,0x1021010101110,[.raw 2 0x1f77757 19 0x539053505320220021a041602140f0f012f02]⟩,⟨2,0xfd0b00546da07cadf7040,0x110010201110,[.raw 2 0x35f7f57 29 0x14391438053705320f2d052b14233c220221061f021628170131020004]⟩,⟨2,0xc35462e32a5b3afe2e05a,0x110012000111,[.raw 2 0x35f7fd5 10 0x1340201330131012d06]⟩,⟨2,0x99d2373260fd775cb2ed2,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0xb923456f9e100b81cf18,0x1001012110001,[.raw 2 0x1f775fd 10 0x1340133013106012d02]⟩,⟨2,0x2f231a36cb4acf3e992c0,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201390224020206]⟩,⟨2,0x3b3d0e9e16d6bdc16f392,0x110021000110,[.raw 2 0x35fdfd7 19 0x138020a330a24011d011b0118011401120a0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4427.length) := [(0x47304f2110076239ed5f4,3,40),(0x212c521ccebc7b0c796584,13,18),(0x69b624c052c2de56c1364,13,55),(0x9284003df2da3e2a72ee0,14,14),(0x8bcaf7bdf45f58017c038,14,19),(0xb3cc5dd5e28db9914f3c,14,26),(0x1f4c61b2b1b2b3db6488c2,14,50),(0x27a7c4a4231492653038bc,14,55),(0x27c1caa547195223350b9a,15,43),(0x10269188579d2f29465be8,16,43),(0x1c1126db71da3085c334b8,17,34),(0x3745e9e3eb92cfa4654fea,17,43),(0x5361e8038d00a4427d928,18,21),(0x56322aa97abad3fd63f5c,18,22),(0x111fed05e665863283efa0,18,29),(0x281b2d464d030d0890f1e8,18,32),(0x13ab6ae5f374efcc4d0092,18,56),(0x10c52b32c2a1d029a68b78,19,25),(0x101240aedf694226363838,19,29),(0x10019c87574f88eb3ab79a,19,43),(0x1e5be1998732cebffda650,19,49),(0x27562c1eb1291a003cf656,19,53),(0xca019ee6c2a8a5b68a200,19,56),(0x166db869c78e0406fb603e,20,56),(0x945862d3f2ef409c18a6,22,39),(0x36f1bdedd509456b5b2a6,22,40),(0x9b20e978f72ebdc6cd06a,22,42),(0x37e85c2d9eb6814c7b6782,22,43),(0x494a5367074d2bbdd21550,22,50),(0x25990a3ee5a6cdd1921a52,23,47),(0x1a38a0913bab4db8f10128,24,25),(0x185502d0e67ccb59d3e410,25,29),(0x36af75c6649fe464bffd0,26,42),(0x3074a9e78e4e804cf83d12,26,43),(0xdf4a55708dab695fa4de8,26,50),(0x37db29a2b31dcae9adc46a,26,55),(0x6e6c8c52f55010fc18a3aa,27,50),(0x1698553f34179669edceb4,29,32),(0x28d2e71d44bb2489f95e40,29,35),(0x644661a0882f32f048ed4c,29,43),(0x5aa8c355d48c9d43a2cd54,29,47),(0x7d907c1696fae398f24a46,29,56),(0xb855d36969d91029309ea,30,53),(0x498e85b16d02ccdb218bfe,31,48),(0x533968a8e313b7df6fd4f8,31,56),(0x24b0f29c10a18a51e4781a,32,43),(0x10e24cb29cf1b3960f48ce,32,45),(0x22d14035f4966a905475fa,33,47),(0xff5056d7d9c10b1b20482,33,50),(0xaf65df17a8e43350b4466,33,53),(0x456b0986bcd6f32e2f6e6c,33,55),(0xe773e82b00753df5003d0,36,38),(0x4f52e62dd37398dbd5c84,36,40),(0xc0df6863a6febf0e491d,38,55),(0x186185e23c4dc87382fd0,39,45),(0x682f2bce0f20280962ec,39,46),(0x72422d01d6030383ecd45,39,48),(0xb3787e35a1ce0a2c54d13,39,53),(0x2a3889e2090c49913e8f,40,46),(0x18d94dd0ab588f172100b,40,47),(0xcf22deb6f0409fda8a60,40,51),(0x898be25038adb79f667b7,40,57),(0x1b7576afcecd9b170dd80,41,49),(0x9201457439ac3609c659e,42,43),(0xf85f4e44abf04f0b2215,42,45),(0x8f36eddd9dd1a990c4c9e,42,49),(0x4f63069c0c449e73721fc,42,50),(0x3cc571425379f1f14b6e8,42,57),(0x1bcfedb17c97a0d1188934,48,48),(0x39ebb1cfe8dd1e28b4785b,55,55)]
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
theorem conclusion : AffineWireTree.Solves t4427 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4427

namespace W113Vega13.C00.N4429
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4429
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4429.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x169ff37268ec2,0x110101001120,[.raw 2 0x35ddf5f 6 0x12d02013602]⟩,⟨2,0x364704c776330,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013302]⟩,⟨2,0x1c73320013258,0x112101000110,[.raw 2 0x35ddfd7 21 0x538053705350a2d041d02180216020e0f11013302]⟩,⟨2,0x9546f97df97e,0x1210101000110,[.raw 2 0x1dddfd7 10 0x135020133012c012b06]⟩,⟨2,0xbed66bd7075e,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13702013501340233012d08]⟩,⟨2,0x96b28ad42966,0x1102111000,[.raw 2 0x3f5f57f 14 0x1370133012d0601350134013306]⟩,⟨2,0x34a5f0378900,0x1110012000111,[.raw 2 0x15f7fd5 14 0x135013401330601370133012d06]⟩,⟨2,0x155c59777154,0x1110012001111,[.raw 2 0x15f7f55 12 0x13501340233012d08013702]⟩,⟨2,0x1d51e29350dec,0x1110010201111,[.raw 2 0x15f7f55 14 0x13501340233012d02220a013702]⟩,⟨2,0x3b5433c3d1938,0x210101010001,[.raw 2 0x3ddddfd 14 0x12f020138013601350233022d0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4429.length) := [(0x1342fb59d8ffcc,3,22),(0x2e1c48f4d1b64,3,47),(0x14c9105a333964,4,56),(0x1f1c4c337ad4a0,10,56),(0xb5db0f3f07f0,12,38),(0x163cd4683c4760,14,34),(0xe0fa528c6a850,14,36),(0x13c4b729c93fc,14,46),(0xa84baafa6f6aa,14,50),(0x4d66479d8c936,14,53),(0x5aa4d8da273e6,15,45),(0xbf02ef3f46be,15,53),(0x33b638ccd08ba,16,45),(0x212a8b7072924,16,53),(0x685580d7eea,18,46),(0x1ea9432b140e2,18,50),(0x6514304ce560,20,24),(0x23868c31cc3e6,20,46),(0x199633c23e5bc,20,48),(0x1a6238734b6fe,21,50),(0x68eaeb9b0d09a,21,51),(0xb1dd2fa641f0,22,32),(0x5147fbabed4f0,22,35),(0x331236ff4a314,22,45),(0x4fc48a1dd6a90,22,46),(0x1e16a1eafef04,22,47),(0x4fce6e27ab5dc,22,48),(0x2b8bc9a53db8c,22,50),(0xb427fb1b209c,22,52),(0x8e5ba4ce3944c,22,53),(0x44edbf8e7a104,23,50),(0x3f25e6b2b628,24,29),(0x164786e29c2838,24,36),(0x35fec889f718,24,46),(0x57c98dedaa464,24,56),(0xe68db4bc2bc6,25,50),(0x3f08c51e02240,26,26),(0xadb84acdb42c,26,43),(0xbc2400edcb920,26,46),(0xc3d67cc2732ec,26,50),(0x8d48e1fc28e1a,26,53),(0x1780435af6740,26,54),(0x260fc9b44b2fe,27,50),(0x677e22c08dfa4,27,53),(0x46a0f4e0e66ce,28,51),(0x5a13d6109f1e8,29,32),(0x9a3982d9d4488,29,35),(0x687978288c73a,29,46),(0x52b06d0197ec,29,48),(0x21ea5d561ffa8,29,52),(0x426cc85b806d8,29,53),(0xb698b6fe6e21c,31,46),(0xbdd72a979b51c,31,50),(0x2340b1a7e11128,32,36),(0x11c62ea4359c92,32,45),(0xf478ee27f3880,32,51),(0x21c19bf231aa8,33,50),(0x134f7cffec014c,33,53),(0x1850cce3c8a708,34,35),(0x167065327f05d0,34,52),(0x1d89c741004e98,35,36),(0x3210ba0917fd8a,35,45),(0x2fa49e33406604,35,54),(0x2d9acec504714c,35,56),(0x271b1005c657,38,53),(0x7e337149994,40,45),(0x514691888544,42,53),(0x129f44857e454d,45,47),(0x1041c33fb37df2,45,50),(0xeb30b61641ff3,45,56),(0x1fc28f422ca3ae,46,51),(0x1c40fc4e743cf2,46,56),(0x987d21696dba0,48,49),(0x723d08e870fd0,48,55),(0x628be5b8742ac,48,56),(0x2cad5fdccf691,49,49),(0xd3875aeec26b,49,55),(0xa118943513e88,49,56),(0xfb431a59df527,50,55),(0xd906b661b5fb6,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x953daf30e80,![40,6,-12,0,-9,-11,4,19,1,-31,17,-7,0])]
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
theorem conclusion : AffineWireTree.Solves t4429 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4429

namespace W113Vega13.C00.N4430
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4430
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4430.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x11684e3c7455e65a,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013302]⟩,⟨2,0x6d0f3aedcb0392c,0x110101001120,[.raw 2 0x35ddf5f 6 0x12d02013602]⟩,⟨2,0xeb4e4bad818ce62,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1350133012b06012c02]⟩,⟨2,0x9a3c9e2057850c0,0x110101020001,[.raw 2 0x35ddffd 19 0x12f02053805350a32052b0a23061a04180f0f]⟩,⟨2,0x131e0a0c110daae6,0x120101010001,[.raw 2 0x37dddfd 19 0x12f02053805350a32052b0a23041806160f0f]⟩,⟨2,0x70d8f060e31ffb,0x1110012001111,[.raw 2 0x15f7f55 12 0x13501340233012d08013702]⟩,⟨2,0x3c4204b6ca74444,0x1001020111001,[.raw 2 0x1f7f57d 31 0x133020f370536193532342d320530052d052b46240621041b10180410551b]⟩,⟨2,0x20f1c1674fec778,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13702013501340233012d08]⟩,⟨2,0x1707ad1a3f0ce78,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x1310201340133012d06]⟩,⟨2,0xd795775b745c844,0x1102111000,[.raw 2 0x3f5f57f 14 0x1370133012d0601350134013306]⟩,⟨2,0x527ef8dbb453c67,0x110012001111,[.raw 2 0x35f7f55 10 0x1340133012d06013102]⟩,⟨2,0x682e65fcefa25fc,0x1021010101110,[.raw 2 0x1f77757 19 0x53805350a32052b0a23041806160f0f012f02]⟩,⟨2,0x46b1742bf043f2e,0x1110010201111,[.raw 2 0x15f7f55 14 0x13501340233012d02220a013702]⟩,⟨2,0x2e1e40c3333a639,0x110012000111,[.raw 2 0x35f7fd5 10 0x1340201330131012d06]⟩,⟨2,0x3f9b08c4c36e18e,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c0201350133012b06]⟩,⟨2,0x1047b8d441580e1,0x1110012000111,[.raw 2 0x15f7fd5 14 0x135013401330601370133012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4430.length) := [(0x2fc45c1c3036ef4c,13,46),(0x1329a89a6e301c14,14,22),(0xbeed8a5e37f1af4,14,26),(0x4d2d08080c59178,14,46),(0x2aefcab710dc00d0,14,53),(0x2902d6fcaab66a62,14,54),(0x11b207d428e2ad5c,17,34),(0x16ed7c4011a72f0c,17,43),(0x1988f9875a15569e,17,50),(0x1fce9cb2d15c3de8,18,24),(0xad5a62534f96d6bc,18,35),(0x42e8b668a3e90f0,18,43),(0x2e2415d367f9910e,18,46),(0x29ff1b0e5bbb672,18,48),(0x816546a6e2bc546,18,50),(0x5d06361fc1c180c,18,53),(0xd4c80c13e941bb2,18,55),(0x29ed22f0aa64dc94,18,56),(0x22f93e0f7000ddc,19,43),(0x2c03bef04ff9c63e,19,53),(0x2a5d5231ae4072c0,20,35),(0x1d1d8f2702cb19dc,20,48),(0x586cedb8db8188,22,22),(0xc21141897914880,22,35),(0x3681520bc11b3a2e,22,43),(0x18e7fa567e493368,22,48),(0x47503681edd7dec,22,51),(0x2195855749b437a,22,53),(0x212da0c57f0243e0,23,50),(0x259c3fb6299ee7d4,24,34),(0x644bb328fda6681c,24,36),(0xd8f240a6371138,24,42),(0xd016cc09017def2,24,47),(0xd71de64b6e9232,24,48),(0xaed5d1a3b8abce,24,55),(0xb57a0f12f692358,25,29),(0x4d711c596a19177c,25,36),(0x17afa145863e05c4,25,50),(0x28c1db8ff0fa8020,26,43),(0x16b6de081b3f0574,26,53),(0x24ad8c3f0beae676,26,54),(0x416e54c7684ac9c6,27,50),(0x3e280ce81c77476,28,50),(0x59ec1a951d19fda8,29,35),(0x17280b83e49e9bb8,29,43),(0x1b735941769f5322,29,47),(0xee878262bcd164c,29,55),(0x3fcd6256032cf75e,31,46),(0x12f6229bbeee4db6,31,50),(0x638933a6e00f1c0,31,52),(0x80babed8a7604a8,31,53),(0x27cd4a35923a66d0,32,34),(0x815561215ecfe2e0,32,36),(0x912cbfdc2562492,32,45),(0x38fef3f727b4b6e,32,50),(0x55f0d6eaf5352ca0,33,36),(0x404c13f7b04bc06,33,46),(0x35e4aa13f07d6c3e,33,50),(0x6fddaa19322462e,33,53),(0x226e297f0d4b7d0,34,35),(0x2d394d9619f53b2,36,38),(0x4e66e618a8d5b4a0,36,52),(0x3ec06bae66f97dea,36,56),(0x33489c11421e4bd,39,45),(0xc576ffb9e31ffc,39,53),(0x10de8b857337cc1,40,51),(0x25307b56d5c853aa,43,43),(0xac3558028a7ef24,43,55),(0x36cfa9d599e797e3,45,53),(0x1ccd7ceba694b139,46,46),(0x1443c73e52ecdce0,46,51),(0x338186409717ae63,46,52),(0x302ce7d4df4738f,50,55),(0x3c78f41c7ecce950,52,54),(0x6cea3711be86c1e,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t4430 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4430

namespace W113Vega13.C00.N4434
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4434
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4434.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x2261bee0a5ab427ed2980,0x110101000112,[.raw 2 0x35ddfd7 6 0x13702013302]⟩,⟨2,0xd40a96c93e8a544a17de4,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013302]⟩,⟨2,0x561cbe826596e0f4e3ef6,0x110102001110,[.raw 2 0x35dff57 10 0x12d0201340133013106]⟩,⟨2,0x57061de5ef5eede6cbf6a,0x2110010001111,[.raw 2 0x35f7f55 6 0x13602013102]⟩,⟨2,0x6080c2145979250902504,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x1310201340133012d06]⟩,⟨2,0x4f628d6d1269f8910279e,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201360131012c06]⟩,⟨2,0x4b23c51a057aca73b0eda,0x1102111000,[.raw 2 0x3f5f57f 14 0x1350131012d0601360134013106]⟩,⟨2,0x5ac5ebacde6fbf3051a8a,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1360131012b06012c02]⟩,⟨2,0x2421fc34f5482d6165e31e,0x120101010001,[.raw 2 0x37dddfd 25 0x12f020538053605320531052d0a23021a0218041602140f15]⟩,⟨2,0xacb7031075ae2e1f54c70,0x120101011000,[.raw 2 0x37ddd7f 23 0x1380133012d06053805370a22021902180416020e0a0f]⟩,⟨2,0x1609dcc1a618ff445579c,0x1110020001111,[.raw 2 0x15fff55 25 0x136020538053505320a310530052b021f021b041902180f15]⟩,⟨2,0xa0257bd3d9aebc46b997e,0x110012000111,[.raw 2 0x35f7fd5 10 0x1340201330131012d06]⟩,⟨2,0x584f53a1b29b2ce45e26c,0x1110010002111,[.raw 2 0x15f7fd5 10 0x1360201350131012d06]⟩,⟨2,0x1348674ad5fac8e99150a6,0x1001020111001,[.raw 2 0x1f7f57d 23 0x1330205380a370a340a32052d0a240219061802101413]⟩,⟨2,0xbdc64d26039e0bb64c26,0x1001010111002,[.raw 2 0x1f7757f 6 0x13302013702]⟩,⟨2,0x70a5c4814cbbca239dfd8,0x120101010000,[.raw 2 0x37dddff 22 0x13802012a01290128012701261421141a461601af11]⟩,⟨2,0x5a96cbeb7557bb10559d8,0x210101000111,[.raw 2 0x3dddfd5 14 0x137020136013301320131012b0a]⟩,⟨2,0x5f6b6bd9ae66b78a3a284,0x1120010001111,[.raw 2 0x17f7f55 29 0x1360214380a35053219310a30052d052b0220061d021a061604151e19]⟩,⟨2,0x1e2d9d7d7c7ae026e75f4,0x110101020010,[.raw 2 0x35ddff7 10 0x1380201040133020204]⟩,⟨2,0xc6d1979766c00cebf6ba8,0x1001010121110,[.raw 2 0x1f77757 23 0xa3805360a320a310a2d0a230e1a041802101913012f02]⟩,⟨2,0x5d8119ec4e731d7b2cecc,0x1001012110001,[.raw 2 0x1f775fd 10 0x1340133013106012d02]⟩,⟨2,0x5ce473b64ea4b4aa83df2,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c0201360131012b06]⟩,⟨2,0x795ac6bd3a2f6b85e3f0,0x1021010111000,[.raw 2 0x1f7757f 27 0x143805360f3305320531052d0a23021a0218041602140f17013702]⟩,⟨2,0x276b1e6f3be5b3db0e86e,0x11011200011,[.raw 2 0x3d75ff5 33 0xf381e37143519320a310f30052d0a240a230c190e160412281901360131012b06]⟩,⟨2,0xc20de87fc4ca861791ae,0x1011011200011,[.raw 2 0x1d75ff5 19 0x53805320a2402190416021502120a0f012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4434.length) := [(0x2222116dfa3c4f689ade70,13,18),(0xe53dc23e1d68722ab3560,14,19),(0x628118851b107110a8a74,14,20),(0x3c9b238c3511037e7fe00,14,27),(0x1e37a6a75cc89b3e412b00,14,54),(0x2a88d2fa536f9bd953288,16,43),(0x1587914fe1d96256e41604,17,19),(0x269637b4ea616dd427ac86,17,43),(0x237abcff8ff895280d27f8,18,22),(0x80137bd69a69e3f81b0c12,18,56),(0x8b8a873608039dd893d64,19,25),(0xba4c77bda955b942343f0,19,26),(0xb9696e54dd904fb39223c,19,43),(0xb2412ab8b9cfa847ed65c,19,56),(0x1ac62fd0b8833d12b3ac60,20,52),(0x255dac9a972e8228d2528c,21,36),(0x404c27af4adbe265aafaf6,21,50),(0x1a7bcb9c2ccb12f5e9f34,22,39),(0x21851e2f9b696cb513da6,22,40),(0x3c39c02f56cd59210d8ac,22,42),(0x6752119218fdb6b3011fc,22,43),(0x1a7c0fe89e44d88844a34a,22,50),(0x3a4426a6d12ed46020334,23,25),(0x7f4253b1300405036e354,23,36),(0x1f298b648c2bc78a2a4878,23,49),(0x1e497acbffc795db0bcd72,23,56),(0x45b3bb9c6cc4f2a80a1cc,24,24),(0x14d5709c85b0bac5c95c4,24,25),(0x48119fe1c7a8b316385e,24,39),(0x20572e9599f8a13391674,24,42),(0x1f54c012c460169dff9aa0,24,53),(0x1267f52fd2ab4b8c950930,25,29),(0x9ccfcb470f8b9673217cc,25,36),(0x13d3469fad9b41d20dffa,26,42),(0xb245b682fff8ac5d0ffe4,26,43),(0x1dca6bbc68b84a8d3a3d66,26,54),(0x53c645dfd97364c4133bec,27,50),(0x289fe61382fbd694c8bf44,28,43),(0x165bfa34c80308f20cad52,28,56),(0x160370e11413d1e33de08,29,29),(0x1b3ef36a3bdccd3cf83232,29,43),(0x2d90050fdb673d42a38c7c,29,52),(0x3ddb2e18aab1c5ff27d018,29,56),(0x5aec8cebed215983a9708,30,36),(0x7a15cbea230b60418463c,31,36),(0x1fb034107f29e3a5d83b32,31,54),(0xbae6b29d3209ec90df75a,31,56),(0x10f392a2a70e04ffdc6fac,33,54),(0x22d8f17d9530836400006a,33,56),(0x157a89c46f4ebc879dffa,34,38),(0xed39dca4bd6a065fa0a06,36,38),(0x1cd23ca3010d1d33c12be,36,41),(0x12067771c1212c468c298,38,45),(0xa7a801927ed23e24ec80,38,50),(0x17b98ced99cfcb40e5216,38,53),(0x286fcbb27f11a84ac47a9,38,54),(0x6d3098dc6fb6ad4637,39,39),(0x5579600e50c5e296e4de6,39,43),(0x82bfb6d326d011ca04b92,39,45),(0x361323a90b9bc806a4115,39,48),(0x7e1398eb40119bfd895a7,39,49),(0x21c705b2c942cce1174bb,40,49),(0x591a932d11a40175b88cf,40,53),(0x1796bb479916d90a4ceed,41,55),(0x1959d3eefacd9c7076c27,42,49),(0x24825640539f12a4f86b0,42,55),(0x1229fce86b7fdb3010cea4,43,43)]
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
theorem conclusion : AffineWireTree.Solves t4434 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4434

namespace W113Vega13.C00.N4435
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4435
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4435.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x4c32ffbf8d770,0x110101000112,[.raw 2 0x35ddfd7 6 0x13702013302]⟩,⟨2,0x31756ee2115396,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013302]⟩,⟨2,0x24244f2894c0a8,0x110102001110,[.raw 2 0x35dff57 10 0x12d0201340133013106]⟩,⟨2,0x3774790086a2dc,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201360131012c06]⟩,⟨2,0x2383182d712ce,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1360131012b06012c02]⟩,⟨2,0x2306d95caf45b8,0x110101010002,[.raw 2 0x35dddff 6 0x12f02013802]⟩,⟨2,0x27f04066aeca42,0x110210001111,[.raw 2 0x35f7f55 12 0x1380132012e022408013102]⟩,⟨2,0x10dfc82049d920,0x210101010001,[.raw 2 0x3ddddfd 14 0x12f020138013601320131012b0a]⟩,⟨2,0x9849f3f0b9f0,0x1201010101110,[.raw 2 0x1f77757 14 0x138013601320131012b0a012f02]⟩,⟨2,0x332e040e75cbe,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c0201360131012b06]⟩,⟨2,0xbe414c6a0809c,0x1110012000111,[.raw 2 0x15f7fd5 14 0x136013401310601350131012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4435.length) := [(0x762ccef0a58b44,2,29),(0x1713342a3fb4aec,2,34),(0x1034c1871af8b4,4,19),(0x6f196a091d64dc,4,34),(0x2e258f0bbec0a6,4,55),(0x3e77d3c742f36e,4,56),(0x7cfbcaf6b386f4,13,36),(0x30778e9147c828,14,20),(0x33bfb8b70d314a,14,50),(0x608e3166e661e0,14,54),(0x5f49edaeffba,16,45),(0x27b6d3447acd58,17,45),(0x2002c0f33fa12,17,49),(0x31047a0d9673c0,17,50),(0x28045c6d5ce6f8,17,54),(0x1486ba36991df22,18,46),(0x1397679acd9e64,18,47),(0x50d2a8e24a9102,18,48),(0xe4290323590e78,18,49),(0x140f29823fff92,18,50),(0xdafb2459e01ce,18,54),(0x5433fe97d91110,19,35),(0x2ad2245654fae8,19,49),(0x1fa2eeca921dc8,20,24),(0x6d245e93aac476,20,46),(0x310d281bef9cb0,20,47),(0x172b4ae8169f66,20,48),(0xb913b81083f28,20,52),(0x86edab7071173c,21,36),(0x460debc070f49a,21,45),(0x749ce1373c03a,21,50),(0x17a32577af3366,22,50),(0x5038b0805bf0fe,23,50),(0x4080b18402f74,24,24),(0x17ad546bb01164,24,36),(0x22c16b5437b1a,24,46),(0x30c9093d457e38,24,47),(0x2c61e1dc925eea,24,48),(0xa4b7d2bc4d28a8,26,34),(0x9b06bf1cbe23c8,26,43),(0x5f0b81cb9afb48,26,50),(0x9b5829ebf13b42,26,54),(0x471bcc62e0158c,26,55),(0x20a601b668bc98,27,50),(0x1db36d96661e60,27,54),(0x56d491b56b1878,28,50),(0x29b1d80829bfec,29,35),(0x62e90c2c108e0,29,46),(0x996763398b0a72,29,52),(0x28845754f7e542,30,49),(0x2011457cb366c,31,50),(0x9de390a17a05ea,31,54),(0xdca3d838072ed4,32,34),(0xdfa096a5a5bd80,32,36),(0xa9f02a4ed4eadc,32,45),(0x22cac53806f898,32,56),(0x2ef159ac4427a0,33,36),(0xb00cc69fadd54a,33,50),(0x1f9430ff70773e,33,54),(0xeb342aeecca220,34,35),(0xe7bc15aefbf3b6,34,52),(0xf94229fce0d0a,35,45),(0x20340c8d532c1b4,35,56),(0xaf508b72473454,36,46),(0x1a71cdbbfbdbf04,36,47),(0x1ef594168d87842,36,52),(0x46645b0a435cf,39,45),(0x768cb5762ed45,39,49),(0xbb5dfd0b204f,39,50),(0x3fd59984ebe2d,40,54),(0x1523e0141605d,42,45),(0x314f5a9eb46fd,42,46),(0xb51abb73b6b779,43,45),(0x112151c392bafa2,47,53),(0x90226af181dc06,48,48),(0x81c7a998dad659,48,53),(0x39277de5706e8a,48,56),(0xd02adb807ccc96,51,51),(0x8147cd3ef8ec4,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 79
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4435 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4435

namespace W113Vega13.C00.N4436
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4436
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4436.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xadffeadfb4f25f139f62,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201360131012c06]⟩,⟨2,0x25fda9fbbe41277434834,0x110101002111,[.raw 2 0x35ddfd5 8 0x12d020004013702]⟩,⟨2,0x9230b7a18f7536077e92,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013302]⟩,⟨2,0x3305ff8e93186c5bf5e30,0x110102001110,[.raw 2 0x35dff57 10 0x12d0201340133013106]⟩,⟨2,0x2b4b9c1d14757f97d499e,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1360131012b06012c02]⟩,⟨2,0x3478a21868f7feb588456,0x110101020001,[.raw 2 0x35ddffd 10 0x12f0201370202020106]⟩,⟨2,0x116a5273babe6ced27d4,0x1001020111000,[.raw 2 0x1f7f57f 21 0x137023c34012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x4d27e954ab2bb5e1f80a,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1330131012d06013402]⟩,⟨2,0x712c7ede6405f7cdb548,0x110012001111,[.raw 2 0x35f7f55 15 0x13601350134012d0206020b013102]⟩,⟨2,0x12d45399e94467cd59dec,0x1210010001111,[.raw 2 0x1df7f55 10 0x136020131012c012b06]⟩,⟨2,0xb03d561dc896909ac66a,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c34012a012946240a210a1f0e1b0a187811013702]⟩,⟨2,0x2e84a20cde1a3d2840a52,0x1001010121100,[.raw 2 0x1f7775f 10 0x137020204012f020104]⟩,⟨2,0x1e970b1a114463d66a16e,0x1102111000,[.raw 2 0x3f5f57f 14 0x1350131012d0601360134013106]⟩,⟨2,0x6d6b7a6f13ebc4e7b02,0x1110010002111,[.raw 2 0x15f7fd5 10 0x1360201350131012d06]⟩,⟨2,0xbbf24e164df23f33ff26,0x1001102110000,[.raw 2 0x1f5f5ff 15 0x13102013601350134012d0206020b]⟩,⟨2,0x108ba9010ff99d8ffb788,0x110010201110,[.raw 2 0x35f7f57 19 0x13601320130012b02230201020d0131020004]⟩,⟨2,0xff2e446a2f95c7812d8,0x1001101210001,[.raw 2 0x1f5ddfd 19 0x131020004013601320130012b02230201020d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4436.length) := [(0x187214677af6f6529ade0,2,39),(0xba254285f2dfae302fd8,2,42),(0x4c5a95efba0cfd3b6a0f0,10,18),(0x3d83b7a7b623203df63b8,13,54),(0x3741da61b15c1a654a2a0,14,20),(0xa32eb2e243200d94476,14,39),(0x46c5cd5273ec77ef5e5a8,14,54),(0x834e544960ba9ce5ef2c,15,22),(0x26f620cd30127b7c8dd02,15,54),(0x36784da6ca82fd60bb802,17,43),(0xf28cf75e54456b59aaf8,17,45),(0x3360221503c1d73220500,17,54),(0xe0aaef536d87f0a57430,18,32),(0x4f29cef1c4d980bf90c78,18,35),(0x15742a9dc7bd3b662a774,18,46),(0x9d73762f88fd9627e7e00,18,47),(0x2757020f898de408c2cc,18,55),(0x8a543d5866884549e6a0,19,25),(0x97e97492054e98bfa2d30,19,35),(0x2e6ddb01bec44907c2924,19,49),(0x68eafec90137299ab3854,20,35),(0x6124a24a13c59ed63fb90,20,43),(0x4f642f32e2494cfb551c,20,47),(0x2b9b150d11ac89aab092a,20,49),(0xa5443daa2e265bcd46df8,21,36),(0x78eab2c9e7888fa87426,21,50),(0x1e1f78ddbdfd818c60a,22,42),(0x5efb29c182b3eedf3680e,22,47),(0x1b37278d0b1de2bba9524,22,50),(0x91d9b64d7b390ccbe4f6,23,49),(0x6a180e0829beba1b374c,24,24),(0x43b173dc3d4c46e738e8a,24,43),(0x1e874f4ee6ab3f3a62486,25,49),(0x1292b6ce7e29e001fce5b4,26,34),(0x1e437b96745aa077945a,26,42),(0x52204ffc04c9b4c153ea0,26,43),(0x6d11ed658f210aadd5d56,26,50),(0x28ff714770481f348e9da,26,54),(0xc7836c9401ddf092d2006,27,50),(0x1fd800576c89e67af30ba,28,45),(0x21abc05ba96b9e7bfe974,29,32),(0x1350a02d6cbfc109c7bce4,29,35),(0x117c054f0c08263b8ec130,29,47),(0x48262131c2b118ea888aa,29,50),(0x5f8fbf9c017dac143214c,30,45),(0x17c1392c70968c3f6183a,30,54),(0x339fe6aae27a782d3c9bc,31,47),(0xdf17978ac21787735231c,32,34),(0x5afade4320fcc5ce8c9a0,32,36),(0x5298dc5bc83c07d6d057e,32,45),(0x10754b76546e4b541fbae,32,54),(0x155843666bba60ebcca04,33,34),(0x90e14bf4ac071e2514678,33,36),(0x120152cb1b8eca040a5e2,33,50),(0x5d08f012910067b32dea0,33,54),(0x1fbddde1d9a3bf19620,34,38),(0x16b4968bbcca09e8d308e,36,38),(0x8f13e651a2f89e2dfcb,38,45),(0xb539b408a4447e6765f6,38,55),(0x62ceeab5fa183c4a8050,39,43),(0xfef3cd061692bb20249,39,45),(0xd2c28c2153108f27f077,39,46),(0xc1d20b2378ff47232e16,39,49),(0x76d7b9b0de00109d3d6,40,45),(0x236e18b772e1fce66ccc,40,47),(0xe580fc3713c894bb0688,40,48),(0xba4a92698bbaf224ee22,40,55),(0x8e59168a176dc0398c5b,41,49),(0xa9828ae6b970a1ab40d,42,46),(0xff84761f3e9d723a129,42,49),(0x16c3e62222e7c4fc62175,43,43),(0x88948a428d5260c580fd,46,48),(0xb35c28e1bccf0b33ad09a,48,48),(0x2a8101fcb21c30c59fc90,48,53)]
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
theorem conclusion : AffineWireTree.Solves t4436 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4436

namespace W113Vega13.C00.N4439
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4439
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4439.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x10a50b93443ddf4,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013302]⟩,⟨2,0xf4f72dee093cfc,0x200100111100,[.raw 2 0x3fdf55f 35 0x12b0201af3801c83301e132192f012a0429322432220a1d0a19018c0e03c20c04a619]⟩,⟨2,0x76bd98383a110,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x163a9791d626c,0x100100211100,[.raw 2 0x37dfd5f 41 0x12b02058a3805a33204f1316430058a2f032a1628642304881904881603c21501d21002ac0c13dd1b]⟩,⟨2,0x10748fdbc97256,0x1110102001100,[.raw 2 0x15dff5f 21 0x137020c04053605350534021e021d021a04190f0f]⟩,⟨2,0xebee7795c36bb6,0x110101002100,[.raw 2 0x35ddfdf 8 0x137020133020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4439.length) := [(0x3b9793b63a7efc,12,13),(0xde49ebb25d838,12,21),(0x2ae7b108a71b42c,12,25),(0x5506ab1ebe92868,12,26),(0x9ea37131c991e2,12,38),(0x92c73ed8502c8,13,29),(0x5507c2e3b71d8c,13,56),(0x81acf029742f00,14,14),(0xf2e129024aa308,14,24),(0xfbb86d59558590,14,29),(0x15131d433c44b50,14,56),(0x619b1569b47668,15,54),(0xacc4354c1bf09c,16,46),(0x5a13be913f30c8,17,34),(0x14671d81ed3efa0,17,36),(0x680bde610eae8,17,50),(0x3cffb59be27b0,18,24),(0x2c752f23ac4d8,19,29),(0x58ea5e47589b0,20,26),(0x6f24f5d92ec1c,20,46),(0x67f85d4c650900,21,34),(0x1545676d9f9c7d8,21,36),(0xd730d43a3d704,21,50),(0x108a8678362d8,22,24),(0x6f24f5d92ec1c,22,55),(0x1f12c062cf978,23,29),(0x1617635582af4c0,23,34),(0x14402c9de6abe0,23,50),(0x7f21964f134288,23,55),(0x242a74e2b65558,24,27),(0x1019d80ceea904,24,40),(0xd6e0cadbccda4,24,42),(0x121521a5b6b4e70,24,46),(0x1aad767c488b62a,24,51),(0xecea181fefd832,24,53),(0x71e0194b67410,24,56),(0x2d5c5707ca1ab0,25,29),(0x10f9fe521f0e220,25,34),(0x4e865b09e2010d8,25,36),(0x30bbec76aff15b4,25,50),(0x17ef1e96aa685fe,25,55),(0xbb5c25f92a8140,25,56),(0xf69a577ec0b630,26,29),(0xa1a16fad7126b20,26,34),(0x36f6c585f00320,26,36),(0x152c376b6f1d0bc,26,46),(0xac5acf4d96b3c8,26,50),(0x21465b352afe732,26,55),(0x11a58b71b943af4,27,34),(0x1ac0ea83f796c8,27,50),(0x8a31e10dca490,29,31),(0xf55414314670,29,39),(0x7ef5448c82c08,29,40),(0x64761698fd650,29,41),(0x16d810f45077698,30,34),(0x339bf7edb409074,32,34),(0x813b7741eb5e68,32,36),(0x11147b45c4ccd30,32,46),(0x1a948154df16d00,32,49),(0x10b424765de8c44,32,50),(0x926b23c342af24,32,54),(0x27839061d862c94,33,34),(0x250839d3cd25c30,33,36),(0x151a54f6dd9e0cc,33,50),(0x27055b3768d6de,34,38),(0x3af9c3dc837686,34,42),(0x709a495b53d57c,36,38),(0x26240fc3ad31e0,36,42),(0x1055ad60ac0436,38,46),(0x520b4da452edb6,38,50),(0x33dfc29ed4c1fe,38,56),(0x346d7c59506be,39,46),(0x3862fa46dc8490,40,46),(0x195c7b74770280,40,55),(0x49dbed82055d12,42,55),(0x115dc669ef4e46,43,43),(0x9c51a67a04ae264,45,45),(0x72ce168bb2ee904,47,56),(0x22bb8cd3de9c8c,48,54),(0xf7d4b59c82c4cb,49,49),(0x948fba5ff27e96,53,55),(0x2083b57e549688,53,56),(0x1db9690659ba18b,54,54),(0xa3006ae4718264,54,56)]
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
theorem conclusion : AffineWireTree.Solves t4439 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4439

namespace W113Vega13.C00.N4440
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4440
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4440.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x2050aab63bc1654ed50,0x110102001100,[.raw 2 0x35dff5f 22 0x13702012a01290128012701261421141a461901af11]⟩,⟨2,0x1028b56c6826036094de,0x110102001110,[.raw 2 0x35dff57 32 0x12d0201af3801c837323401c8337d2f032a022801961914171415141203db17]⟩,⟨2,0x35114d5cd18c8617682e,0x110101001200,[.raw 2 0x35ddf7f 19 0x137020a3805340a24021d041a021602130f0f]⟩,⟨2,0x1b3a04c046bc62f8694a,0x110101001210,[.raw 2 0x35ddf77 8 0x12d020138020004]⟩,⟨2,0x2604ef1aa1de0fd1cc48,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013302]⟩,⟨2,0x306c0539b78f461acfae,0x110101020110,[.raw 2 0x35ddfd7 12 0x138012f012d020108013302]⟩,⟨2,0x613aa24d2dfd0f081344,0x110101020001,[.raw 2 0x35ddffd 12 0x12f0201380133012d020108]⟩,⟨2,0x207336e8a79c6feeca54,0x110101001211,[.raw 2 0x35ddf75 8 0x12d020004013802]⟩,⟨2,0xa7fc6712f4f18426050,0x1010112001,[.raw 2 0x3f775fd 8 0x13502012d020c04]⟩,⟨2,0x217e65b2ce94fcfe7c06,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x273d35188d3bf360954,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x180de07c0baad0d15b82,0x1110101020001,[.raw 2 0x15ddffd 14 0x12f020c0401380135012d020108]⟩,⟨2,0x34e0277079c1f910ab60,0x120111100,[.raw 2 0x3fdf55f 14 0x1380135012d022408012c020c04]⟩,⟨2,0x1f1ebe83e9b95229029c,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x1310201340133012d06]⟩,⟨2,0xa1fae00a6518b1bd046,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1330131012d06013402]⟩,⟨2,0x7d69487535c90a4aa0,0x1010121100,[.raw 2 0x3f7775f 14 0x1380135012d06012f020c020106]⟩,⟨2,0x1d2608cb532cc8240a76,0x1001010121100,[.raw 2 0x1f7775f 12 0x1380133012d06012f020104]⟩,⟨2,0x9f87954acc487249dea,0x1001010121110,[.raw 2 0x1f77757 12 0x1380133012d020108012f02]⟩,⟨2,0x8ffb9a533864e1649d8,0x1101210000,[.raw 2 0x3f5ddff 14 0x1360201340133012d0222020c0a]⟩,⟨2,0xced2fb0516db3722742,0x110012001111,[.raw 2 0x35f7f55 10 0x1340133012d06013102]⟩,⟨2,0x12372a3f507cfb768702,0x1110012001111,[.raw 2 0x15f7f55 12 0x1340133012d020c08013602]⟩,⟨2,0x8f9c0581b6be429af9c,0x110010201101,[.raw 2 0x35f7f5d 14 0x137013401330222080131020104]⟩,⟨2,0x816fe0265eef5a0d0aa,0x110010201111,[.raw 2 0x35f7f55 12 0x1340133012d022208013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4440.length) := [(0x3ea7dc8fe6b241bfeac8,13,18),(0x1f5af83df53461130c68,13,19),(0x96095be9e99bb3ee50,14,14),(0x29e9dc71b91e912eb7d4,14,16),(0x65bcb4617f48b080f50c,14,22),(0x53d19c1329f34c7feb18,14,26),(0x928d6f9859e5ef5cdda0,14,46),(0x9d162ab094d52b3b4b00,14,50),(0x9d456d26c6f360a9838,16,22),(0xad74bc191430df8ed280,16,26),(0x5ddf127e1bde8e723a48,16,45),(0x224b4585ab227c02e536,16,46),(0x6e77e0b4ccf42b659ba,16,52),(0x14d773d0a4f266bcc604,18,33),(0x34ed9594519f32a884a4,18,35),(0x15b3c91e1f0c1db88334,18,47),(0x927f015d03138867c7b2,18,56),(0xb37450b5c4d06919294,19,29),(0x2209eabcc2b94375e9f4,19,32),(0xd9af736e2602a97da4dc,19,35),(0x78c41706760597691f28,19,49),(0x31f1779c51c8bc177d26,19,56),(0x2465e69810b511af632c,20,25),(0x2c989d68a4809c0e3c6a,20,43),(0x3095e92147f8e3f90f5c,20,54),(0x73390a256c4d003541a8,20,56),(0xe87c8bc618f0c112dbd0,21,36),(0xe6eaa04aba8db9d67798,22,35),(0x2c264148290e061d3b8,22,42),(0x26d656f191228dba2800,22,46),(0x125bb1c53e2cc9b15392e,22,47),(0x3906ed7fb3fd9d8711a4,24,24),(0x15f98f2e426e0c298428,24,53),(0xfdd1d714c00ae95a47c0,25,50),(0x479238c1c4dc337af3e8,26,34),(0x1d7a46f1adbf829058cb4,26,43),(0x5898570d257c6acdfd64,26,50),(0x697e95015cbf07e6e4a6,27,50),(0xfdc06cfaba2afcc89bac,28,34),(0x6977b783900ae3092dec,29,32),(0x155c3392c0c8886e63198,29,35),(0x41e61eaa45c283442b8,29,41),(0x83488fd8c01487abed12,29,47),(0x46894acc053747a1c510,30,34),(0x8f650f9bc65c6c0b412,30,50),(0x5ae19c9cfa9a6b69ec56,31,46),(0x3003bc5489a49c3060740,32,36),(0xb95e7c569dfa1890b168,32,55),(0x113f87d026c7af7cb8ade,33,50),(0xc7ef551a2e22837e962c,33,55),(0x4c232dd6b25128df9732,34,38),(0x16262592cc46732d4510,34,42),(0x302a55e27afba8a146b6,36,38),(0x64c639d10a4c1f10fac,36,40),(0x31dbce58d00f316abcbc,36,41),(0x1f918fcdf242dde1f71a,38,50),(0x14a2ded10f5e0d9b75cb,38,55),(0x3578087900489ab0c90,39,43),(0x269db5b2fbcd58d4aee3,39,55),(0x25f18d3c59bec91da449,40,51),(0xcc5d78acc92a544906,40,53),(0x224ee1f53ff654d8bc35,40,55),(0x1615e5cab2c75377b837,41,55),(0xaf2d23c5a6d92faca9c,42,45),(0xe9ef8d9a75006a5b6d9,42,50),(0x6f7d89859b4186239709,43,43),(0x809424a88de6b64f0a67,46,46),(0x7dda1d9603f038e9847c,53,53)]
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
theorem conclusion : AffineWireTree.Solves t4440 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4440

namespace W113Vega13.C00.N4443
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4443
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4443.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x28ea727637a5c3d758,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x9da455867ae50931e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x17e88155f41fb545d2,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013302]⟩,⟨2,0x119b44787007bb3102,0x110101001120,[.raw 2 0x35ddf5f 6 0x12d02013702]⟩,⟨2,0x2237b943b0ce289b0,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b02053819320a3105300f2f1e240a2306190e16061504120a0c2819]⟩,⟨2,0x19219fc30175a47a0,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x2db30da3e459d5936,0x1102111000,[.raw 2 0x3f5f57f 12 0x1360133012d060134020c04]⟩,⟨2,0x683c427f6be8a7a58,0x1110010201111,[.raw 2 0x15f7f55 27 0x5380a340533052e0f230522031601120510010e050c1417013602]⟩,⟨2,0x314e02546d49f8a48,0x1020111001,[.raw 2 0x3f7f57d 12 0x1350201320224020c020208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4443.length) := [(0x2a183ba4a77c6f1b84,2,16),(0x144e9191c1cf8b4f784,2,34),(0x17d130337dd9080e708,2,36),(0x2495ea5c850cfe8be2,2,43),(0x2b157cd9e8c0c2a9288,6,36),(0x3cd1b5e28afb500d20,6,57),(0x31e5f8e1ee4d5e3494,12,13),(0x1e726b09253af59268,12,23),(0x11fcc2d71f5bffa988,12,24),(0x57f1aee4d8c81f808c,12,26),(0x68f0bb36fcf41f16e2,12,51),(0x38269d5d3746088b4,13,50),(0xbf61cd2cd910fc64,14,14),(0xfc08179868f000cac,14,22),(0x1755dec2ac9f98cbb8,14,24),(0x56b66c0eb999c8223a,14,50),(0x86345b54eae2427a6,15,48),(0x3d34d06337446d06c,16,24),(0x5dd19636623680b4e,16,46),(0x5140c7b7f1ec434c8,16,48),(0x5edece0c345611944,18,24),(0x27ea024a0762e0f066,18,46),(0x5bc4c9931349fd710c,20,35),(0x11fb3518e7ccdbc3ec,20,45),(0x4aa1b2d78d321b723c,20,47),(0x13405aef748242afec,22,45),(0x4c40b412cd7e986f58,24,34),(0x949ffa7c6ccae6a04,24,35),(0xe751708f3ef4578,24,42),(0x1a4e59138b497a0fea,24,45),(0x5e48095380b4819060,24,48),(0x9a966c3abbdc6582fc,24,50),(0xc2e81f2b79026b0122,24,57),(0xf7930e13f840e34b4,25,50),(0x9ccfbc6845bd53c750,26,34),(0x2cd76397715101cfea,26,45),(0xaaa38e6a1f46cd652,28,45),(0x2323c85f3d81cdcb8e,29,45),(0x2a947b805555e2a1c,29,47),(0xa86600ac64b06772,29,48),(0x22bc3406de795622c0,31,46),(0x2738e46cebef263d10,32,34),(0x6c6a1963508bbc5e60,32,36),(0x334961662f5f7229a,32,45),(0x2dfba311a0a236b1f6,32,57),(0x3b49533d991ab2642,33,46),(0x9193fba681e1e65048,33,50),(0xdc8f939a5cb4fba1b6,35,43),(0xd11ad8cdf186ab60e8,35,46),(0x17454844f5fd7989ca0,35,54),(0xe02a3e408ae2f72046,36,52),(0x41ef46bf08a6f25c2,36,53),(0x509ea3f9d117ff6f,38,45),(0xc26a26d41f89a80f0,39,45),(0x5522b4e8b809f3b9d,40,46),(0x10487bc7c40b6d7c,40,48),(0x34d2c4d4b3d72b25c,42,45),(0x21d57139bfab27ac6f,43,45),(0x8c1126ca16a68b78b,43,48),(0x6e1cadd5543f41423,46,46),(0x47c85c4b5bd3376879,46,52),(0x98c4b6aab5fa199f2d,46,56),(0xcdacb3f2ec854877ac,47,50),(0x443103a9e6663d9315,47,54),(0x25e2e863b6709186c1,47,55),(0x80276fbe9205ec980d,47,57),(0x19a8e0b7496a1b7dae,48,50),(0xe207a76a02ae89641,48,53),(0x5599185c6997f96294,48,54),(0xfaad36889a3f3c5cd,48,56),(0x1d30bd2fd94fb12570,49,53),(0x95473a4b9c04985a0a,49,56),(0x8c74297e59ffe923f,49,57),(0x9bd133fe9667f92de5,50,51),(0x3e80df84941e936784,50,52),(0x414a5e12037e9d216e,50,53),(0x966dc0f3184dd2af0a,52,57),(0x168c642377a6a92be2,54,54),(0xfec0b4fc6cfcd1fd0,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x4d6c98f3649a3684,![40,-12,27,31,10,-1,-38,-10,11,-18,12,-10,0]),(0xe50dbde07d809f7b0,![1,-2,4,-3,-2,-2,0,0,2,3,-2,-1,0]),(0x1385225472f9d1b20,![2,3,2,-2,-2,4,0,-4,-3,1,4,-2,0])]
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
theorem conclusion : AffineWireTree.Solves t4443 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4443

namespace W113Vega13.C00.N4446
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4446
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4446.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xb09188d001d6dcb6eeb4,0x110101020110,[.raw 2 0x35ddfd7 12 0x1390131012e020108013302]⟩,⟨2,0x7b0c5ba7a802a1de8524,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013302]⟩,⟨2,0x1909b002906703b81b35e,0x110101000112,[.raw 2 0x35ddfd7 6 0x13a02013302]⟩,⟨2,0x1847707404a4ab4c21c52,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x9a028ae107332f8954a0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x79694019934ffe722a0e,0x110102000111,[.raw 2 0x35dffd5 12 0x13a02013901330131020308]⟩,⟨2,0x632efffdebb2afe6771e,0x110101020001,[.raw 2 0x35ddffd 21 0x12f02053b053905320531052b081a02140a0c0f11]⟩,⟨2,0x2dff6e76f318672cc7d2e,0x120101010001,[.raw 2 0x37dddfd 23 0x12f02053b053905320531052b021a061602140a0c0f13]⟩,⟨2,0x1388c07e34db389981af8,0x120101011000,[.raw 2 0x37ddd7f 23 0x13b02053a05390a370a310530052e0a220616040e1413]⟩,⟨2,0x118f27448a20405a1a332,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x131020134020304]⟩,⟨2,0x99be76548bff138b08e6,0x110012001111,[.raw 2 0x35f7f55 8 0x134020304013102]⟩,⟨2,0x53144482047a3bdcfb44,0x1001010111002,[.raw 2 0x1f7757f 6 0x13302013a02]⟩,⟨2,0xf1a273d966ab85327dea,0x1102111000,[.raw 2 0x3f5f57f 10 0x1360203040134020c04]⟩,⟨2,0x5eb3797c23f8c49a6472,0x210101000111,[.raw 2 0x3dddfd5 12 0x13a0201330132012b020c08]⟩,⟨2,0xfbde2ea94357d35ed118,0x1110010201110,[.raw 2 0x15f7f57 31 0x53b0f390538053305320a2b0a230a22061604101e0c1917013a0136013306]⟩,⟨2,0xe1b7190ad7406f89be1e,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x1cfb53b6eb8578a3e3bc,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1243e1b4d59a55688a2e0,0x1021010101110,[.raw 2 0x1f77757 23 0x53b053905320531052b021a061602140a0c0f13012f02]⟩,⟨2,0xc29dc124344afd28d7f6,0x1001010121110,[.raw 2 0x1f77757 21 0x53b053905320531052b081a02140a0c0f11012f02]⟩,⟨2,0x36a95545bc56e623b706,0x11011200011,[.raw 2 0x3d75ff5 25 0xa360530052f052d0f2c0a240a23041906161413012b020c04]⟩,⟨2,0x3908c9dc4b806318ef36,0x1011011200011,[.raw 2 0x1d75ff5 27 0x53b1e320a310f2f32240a2308191216081506120a0c3217012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4446.length) := [(0x54367316f9a47dc79072,12,39),(0xddcb27bc2f2fedc5129e,12,42),(0x16ec713a1d1c68ae9dd10,13,53),(0x86108186be7c8711b869c,13,56),(0x6541354ebd69623ac36c,14,14),(0x18caf23d96dd9fa3f1bec,14,22),(0x5b52d760f88d85f6ea432,14,46),(0x38589b9fc55c583f3f248,14,50),(0x1c29ff2d18be3a2ea4630,16,22),(0xd12a4b1a522aa54152d4,16,24),(0x3569e09db33598d76dc06,16,43),(0x4291064c6d99db20ad9c,16,46),(0x830409f5777dbded53ff8,17,34),(0x4aac449e232fe389df72a,17,43),(0x29b15ec5e4931c920848c,18,22),(0x4867fbbb6858221d19110,18,49),(0x138dd739818a1e06f3106,18,57),(0x141769cbaeb948da2937e,19,43),(0x1b62ff1fda4d6ef3d2a0,20,42),(0x5f9286d38b59d54e8d0f4,20,57),(0x128a641f47e3d1a6c4e78,21,36),(0x1a444f62ae97e1708faae,21,50),(0x3f0edeb30360884a23c2,22,39),(0x13ddb41576ec21a9c662,22,40),(0x2f7ab9cb6d580ca87d6c,22,42),(0x2c93c2e8e7545d5d3e302,22,51),(0x36733cf880e26e148164,24,36),(0x2b8a857fdd6f4491e98e,24,42),(0x81fd92f2f8905d7e7c78,24,56),(0x762e07bbc4df78b0267c,25,36),(0xce17873de679a908901c,26,34),(0x1e06c7580d17f5faff18,26,42),(0x632ab2fb8b30cd7a2476c,26,50),(0x4f29aad5a430e589fa73e,27,50),(0x2f03d50c55a0ada3bda0,27,57),(0x4513f9c0bc0db8f73cae,28,50),(0x4625e6485cfac21fd48,29,42),(0x270492bf583b0a4f47562,29,47),(0x9292888e269efd6c3d5c0,29,57),(0x24ee8d42c075d8e297bce,29,58),(0x2dac861141cbb1f001cd6,30,46),(0x295a597a12274b1e6d750,31,57),(0x23db3e518c4f273f8c9ee,32,46),(0x8e41074f9e3075295ee,32,56),(0xba9430bc5974ccfa877f4,33,36),(0x3042b64fd99135e8b327a,33,43),(0x53d1ac9f7ae85d9fb0b4,34,38),(0x188cffc62884ba836182c,36,38),(0xbb2413b8d0a91fcabc1f,38,50),(0xad52b76f71f329639a88,38,56),(0x269f273ad3c72f91074d,39,45),(0x153405cbe8343ce75a77,39,46),(0x806745d4f91fb1771632,39,49),(0x5e754ae843bf03b21832,39,57),(0x2041f338c228129c06c8,40,46),(0xc1d1aa0686d2249d460,40,50),(0x95bfbb19761e2c8f9527,40,53),(0x617048d7c46790e1c2b6,40,54),(0xa07ce8b818522c2b694d,40,59),(0x293f06c1c94389cd46f7,41,54),(0x9e0bc9481802a073255,42,43),(0xa3896f9ad9bc0a5879b,42,45),(0x171e70c1f1d6b072e06c,42,46),(0x7978a8ce7a83749a1d30,42,49),(0xa86ed840be49a34e0d1e,42,57),(0x6eee849eddf0b4cdfffb5,48,48),(0x1c662effb54700b74fb90,49,49),(0x6fb33340ec4fc54a77ff5,49,54),(0x2a63132166877224b379,49,56),(0x57f5bdf40dedf18753079,53,53),(0x227162bf9c11fd3b19450,56,57)]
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
theorem conclusion : AffineWireTree.Solves t4446 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4446

namespace W113Vega13.C00.N4447
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4447
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4447.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x6c1f7d698c72f9314e5e,0x1110101002110,[.raw 2 0x15ddfd7 8 0x12d020c04013502]⟩,⟨2,0x443b64814a01f0e202938,0x110101001120,[.raw 2 0x35ddf5f 6 0x12d02013702]⟩,⟨2,0x351b410ebd7acdf21ab50,0x110101020110,[.raw 2 0x35ddfd7 12 0x1390131012e020108013302]⟩,⟨2,0x1dbecf3aa8c376944ab34,0x1110101020110,[.raw 2 0x15ddfd7 14 0x1390131012e020c02010a013502]⟩,⟨2,0x6140ab78f6d516c595bba,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x45d7c7f9bdfa4ad8e920e,0x110102001110,[.raw 2 0x35dff57 10 0x12d0201340133013106]⟩,⟨2,0x18c7c9e27d7baffead0d6,0x110101001210,[.raw 2 0x35ddf77 14 0x12d02013b013901330131012e0a]⟩,⟨2,0xc256d3b7f8184dc81047e,0x210101010001,[.raw 2 0x3ddddfd 14 0x12f02013b0132012b020c02030a]⟩,⟨2,0x46d7027d6c86a4dbfffe,0x1001010111002,[.raw 2 0x1f7757f 6 0x13302013a02]⟩,⟨2,0x385c4410f0ccf7bac2104,0x1001010101112,[.raw 2 0x1f77757 8 0x13b020304012f02]⟩,⟨2,0x18b565de111a2ca4f7b80,0x1201010101110,[.raw 2 0x1f77757 14 0x13b0132012b020c02030a012f02]⟩,⟨2,0x1cbc1a43bfe3243fcd81c,0x1100100211100,[.raw 2 0x17dfd5f 25 0x12b020c040a360530052f052d0f2c0a240a23041906161413]⟩,⟨2,0x67247f83df0a8a23ac334,0x110101011200,[.raw 2 0x35ddd7f 12 0x1390131012e020308013b02]⟩,⟨2,0xb1b6116904474accd1ec,0x1001010100211,[.raw 2 0x1f777f5 12 0x13b0201390131012e020308]⟩,⟨2,0x1bc7a639ed67160cd03b8,0x1102111000,[.raw 2 0x3f5f57f 10 0x1360203040134020c04]⟩,⟨2,0x22d5c787f505a443710c0,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x131020134020304]⟩,⟨2,0x230f99fbf32f6660d34ca,0x1001102111000,[.raw 2 0x1f5f57f 8 0x131020304013402]⟩,⟨2,0x413173786ca73b0f4780c,0x10120101100,[.raw 2 0x3ddf75f 18 0x13002013b01390138013301320131012e0e]⟩,⟨2,0x31bced055004c8c574958,0x110210001111,[.raw 2 0x35f7f55 14 0x13b013801320130012e0a013102]⟩,⟨2,0x47528484af9f2e943ac4,0x1010110201100,[.raw 2 0x1dd7f5f 18 0x130020c04013b013801360132012e02230c]⟩,⟨2,0x67c3188efed9f21442b54,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x160c04c08069e3345bcc8,0x1001010110021,[.raw 2 0x1f775fd 6 0x13702012d02]⟩,⟨2,0x1e8248de443648880700e,0x101201010011,[.raw 2 0x377ddf5 16 0x13b013801360132012e0a0130020c04]⟩,⟨2,0x374e4206e7c3327be0594,0x1101201010011,[.raw 2 0x177ddf5 14 0x13b013801320131012e0a013002]⟩,⟨2,0x3b34d59e590ee308e9580,0x110120000111,[.raw 2 0x35dffd5 18 0x13b0132012e022408013901330131020308]⟩,⟨2,0x1a577ef150f6e00af14e2,0x1110010201110,[.raw 2 0x15f7f57 16 0x1390222020c020308013a0136013306]⟩,⟨2,0x27857ca8805aa9168aad2,0x1011011200011,[.raw 2 0x1d75ff5 29 0x53819320a3105300f2f1e240a2306190e16061504120a0c2819012b02]⟩,⟨2,0x1354e9f4225c9d0a91980,0x1001101210001,[.raw 2 0x1f5ddfd 14 0x13a013301310601390222020306]⟩,⟨2,0x18826803d1b092cbd08,0x1101021010011,[.raw 2 0x177ddf5 18 0x13b01390138013301320131012e0e013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4447.length) := [(0x1675df080424850eb54fe,12,39),(0x90195ee87ef1e5f6a08f0,13,53),(0xee61d089adaa8196d5f6e,13,56),(0xc1da59109d208c2f82e4,14,16),(0x392736a7f8387b948a624,14,20),(0x2a08124e7988a2b9341cc,14,22),(0x74708f5a3bdbfe314b928,14,29),(0x1b34b51eabd35cfd910d0,14,34),(0x11cc13112e43072dece5a8,14,55),(0xc96900a7637665ee3d316,16,43),(0xf0472802d6fb34df7050,16,57),(0x7b8f2c3744d6c4058abbc,16,59),(0x1b3ed4a9e3ec2e086aaef8,17,34),(0x5da662591166c7dd5af46,17,43),(0x79f607eea356bf2844164,18,22),(0x140a58a3d2d22ba84af38,18,26),(0x73cdccab9467646720f1c,18,29),(0x38223c03c8924ffeb2280,18,46),(0x9cd583fea95696a1b4726,18,49),(0xb1279732843570ef25136,20,57),(0x71631578d9833b53d4eec,21,50),(0x181700b361ec5998cd3b6,21,56),(0x10a0ef3d9ff39a6b7acb4,22,24),(0x15bfbaed0e6fa257e15d8,22,39),(0x95eca1e533dc1d8ce808a,22,56),(0xc41e0edd3162596517b76,22,59),(0x5a111a173af84f4c566c4,24,35),(0x5c04e3f5c03863e64fc8,24,40),(0xb3f3ce5d76ae39795deca,25,50),(0x1819bd709a247b7cd0b02c,26,43),(0x1e8ae5fd9a7928ab532e28,26,50),(0x1b8cfe502887458e893774,26,59),(0x8ec0cf76936445b1fdc08,27,50),(0x18a4e13c3d1d01c8c65a8,28,50),(0x25ed29392333f39ec7381a,29,57),(0xe6e1af833e9e1759f1538,29,58),(0x800660d116a24ad4a1c58,29,59),(0x1f2ef07810cbd4743853a2,31,46),(0x1f8eb521cd268da0b7b56e,31,50),(0xbaec60f244addeace25f4,32,36),(0x12964d244295313e03fe60,32,56),(0x7411fa47efc1fda40e31e,33,56),(0x5dde4ef5bb5ef9511640,33,59),(0x18bdcd1af098491a3b380,34,42),(0x24c8e8d554fe813255624,36,38),(0x239bdd176fd71e4fe639d,38,45),(0x131a76521c25e23fe75be,38,50),(0xe9e809d595243bb8235a,38,56),(0x2ce9fb5fe3374dd1a888,39,43),(0x1f6ef27b78ae5b70ca29f,39,45),(0x3e731824bf6d04fdea417,39,46),(0x5d30c1e88fbeed31fbf9,39,48),(0x41a9e1c316305d4bc5f87,39,49),(0x2e532be8e086c55b04190,39,57),(0x6b057ed34b697d55e703,40,49),(0x2b7413e39be760e6a714b,40,53),(0x153e5e1608b274996ab3e,40,54),(0xa4e538dfd21e2b93dc8f,42,45),(0x2203ffb5164ba41651e96,42,57),(0x2e1f3661d29b014671b124,43,43),(0x46f56203a1a184ecf80213,48,48),(0x1512b83ddc18d84f5cbdc4,50,53),(0x39ab98438fb7a24f8e344d,54,54)]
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
theorem conclusion : AffineWireTree.Solves t4447 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4447

namespace W113Vega13.C00.N4448
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4448.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0xe3f838c9252b16c2feeb26,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013302]⟩,⟨2,0x51bdc66877e83b33ac1450,0x110101002111,[.raw 2 0x35ddfd5 8 0x12d020004013a02]⟩,⟨2,0xa1383a84afc55c8fc32d9c,0x110102001110,[.raw 2 0x35dff57 10 0x12d0201340133013106]⟩,⟨2,0x3e2bdcc53293d60dc9c72f2,0x120101010001,[.raw 2 0x37dddfd 21 0x12f02053a05390531052d052b06160214020d0f11]⟩,⟨2,0x2baa4b683ecfc7de6bc130,0x110101020111,[.raw 2 0x35ddfd5 25 0xa39053705310a2e0a240421021d021502130a021415013a02]⟩,⟨2,0xcc45f185f45690010e6e5e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x11729c82e30500e59eec6c0,0x120101011000,[.raw 2 0x37ddd7f 27 0x13a012f012d060539053705360531052e0a240a220616040e0f13]⟩,⟨2,0x658df487664500fa85286e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1781e825a4cb9fe35aef20,0x110101020001,[.raw 2 0x35ddffd 21 0x12f02053a05390531052d052b061a0214020d0f11]⟩,⟨2,0x11ed8c225e03eda6ce7e0a,0x1102110000,[.raw 2 0x3f5f5ff 12 0x1360201340133012d020c08]⟩,⟨2,0x8a39a8204459b66d524eca,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x1310201340133012d06]⟩,⟨2,0xb3a0f767399a0d9d707a2e,0x110012001111,[.raw 2 0x35f7f55 10 0x1340133012d06013102]⟩,⟨2,0x4e96e9ec06a830aa2b4fe,0x1110012001111,[.raw 2 0x15f7f55 12 0x1340133012d020c08013602]⟩,⟨2,0x216df099e2d63e51cbab058,0x1001020111000,[.raw 2 0x1f7f57f 21 0x13a023c34012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x562e66b7553efe0624105e,0x1001010121000,[.raw 2 0x1f7777f 25 0x13a020a39053705310a2e0a240421021d021502130a021415]⟩,⟨2,0xaae08acffad60bbb934e72,0x1102111000,[.raw 2 0x3f5f57f 12 0x1350131012d060134020c04]⟩,⟨2,0xb9c2b89605088cf7721322,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1330131012d06013402]⟩,⟨2,0x30104f094e5334772e869c,0x1001101210001,[.raw 2 0x1f5ddfd 31 0x131020004053a193905380f350532052e0f2d052b14231e22041606102819]⟩,⟨2,0x1069cbf4f28bcd4e9a59c4e,0x10120101100,[.raw 2 0x3ddf75f 27 0x13002053a05390f380a37053605350532052f052b0218080e1417]⟩,⟨2,0x1e511c956e8397721c0dd2,0x1001010211000,[.raw 2 0x1f77d7f 29 0x13a020a360534052f142d052b14240a231e2204150213040e1e001919]⟩,⟨2,0x875fdba1eedf6b1fcd2c0c,0x110010201110,[.raw 2 0x35f7f57 31 0x53a193905380f350532052e0f2d052b14231e220416061028190131020004]⟩,⟨2,0x63d1a6fbb45354c45a8004,0x1110010201110,[.raw 2 0x15f7f57 27 0x53a0a3905380532052e052b142304160610140c19150136020004]⟩,⟨2,0x8e334c69b8c948947e564a,0x1001010121110,[.raw 2 0x1f77757 21 0x53a05390531052d052b061a0214020d0f11012f02]⟩,⟨2,0x24162800407f7a0a4d5034,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x3e1a43c1dc887e6cf801c6,0x110012000111,[.raw 2 0x35f7fd5 10 0x1340201330131012d06]⟩,⟨2,0xe6272f679e38d0a9bcda90,0x111021000011,[.raw 2 0x357dff5 10 0x12c02013a0224020206]⟩,⟨2,0x33f369a846ef115b2797b0,0x1011011200011,[.raw 2 0x1d75ff5 29 0x53819320a3105300f2f1e240a2306190e16061504120a0c2819012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4448.length) := [(0x22269e645ec504b35c7d36,1,42),(0x1126c3d3c39453bd47c3846,12,39),(0x1f3db9da1eac30531201a30,13,18),(0x1d64117ebbf93d3644ab620,13,56),(0x1c7f1247cebba9452d135d8,14,14),(0x2f287ee4db5f87cd5e4944,14,16),(0xe886a4f70ac7824923c5e0,14,18),(0x3cdca4ffc20d309d8611a8,14,22),(0xe65c6c2c247498e7722f14,16,22),(0x7d4cc9fdd6252ffb51eeda4,17,34),(0xe7afadeb6ec8486c96b2f8,17,43),(0x1287973a5a98651efaf08e8,18,21),(0x760634f41e060ef81ed824,18,22),(0x103b9877ad8b0bbbbf30848,18,29),(0x10355183a28ca5a9b685c38,18,32),(0x79810973ce277cf0c95b8c,19,29),(0x37bde1c6f571e35615a1064,19,43),(0x43a12c5973d34be9ffe2b30,21,50),(0x1bf19ead8cfbb697dbce872,21,56),(0x8bacfdb334721d3630d430,22,31),(0x81d0d567604faea3fd24c,22,39),(0x8d6324340b6fcf1701fa4c,22,42),(0xfdbdd106973c23aaa66816,23,47),(0x9dbea0aea0f5647e9ba71a,23,48),(0x2e9b3beb2ad9d2bc823f00,24,54),(0x895bdafc3683f84fca3370,26,34),(0x114de80ff93cdc71b2f796,26,42),(0x2bc361e5c43f8f512d6d6b2,26,43),(0x13b38690f76ba6e27932b24,26,50),(0x15e004aac269129b378455c,27,35),(0x1f3d3c6579ae2546ee9a062,27,50),(0x58eb21853fd10d5fa527714,27,57),(0x100c34f0188555c807d184a,29,43),(0x2d86102df82e26e47a70b46,29,47),(0x9fa3fa81eed8ec4411c9d0a,29,57),(0x11677684287dd8b4f5ae906,30,46),(0x21ace0fdd838b30aef3d642,31,48),(0x3eb224f91cc8c1d310ccfa8,32,46),(0x5c7d4c9529df674e7c8dac6,32,56),(0x15d3bbf675b4571c9231b48,33,56),(0x9343c1a2a3a50dcd746fa8,34,38),(0xa6fb5bd3565a10707a6220,36,38),(0xcaa36cc2eacf59313b0960,36,39),(0x1fe9bdf0da8ec36d1a7375,38,45),(0x20548ee6211cc1106f097f,38,50),(0xdd66496a16b2b8e5a8499,38,56),(0x8ab57584adf8ecc3a514d7,39,43),(0x6e8824959e37fc714929a7,39,45),(0x3c45deb774131285185538,39,48),(0x76936968abd7aad0d835da,39,57),(0x9c6f2ccc6134787937127,40,45),(0x5268026a6869f016a4ad67,40,46),(0x1b730356f9cd64657c5e65,40,53),(0x5dd673467ecf596183dc71,40,54),(0x68d4160c575130e8485ac8,40,58),(0x4826ad429c5f722b0782b5,41,56),(0xbcd408b55fb2a15276f,42,42),(0x5c8151d1517f4b6ecaa68,42,43),(0x4664105a88b34632be73b8,42,45),(0x244015e6baa1fdae19563b,42,49),(0xc64753e66489def067d74c,42,54),(0x127a49df8eb398359d3da0,42,57),(0x60cded7b3ae6e03d3b4035a,48,48),(0x945c5af6b4b45b6eb7fcdeb,49,49),(0x71853b5f2f671107da49393,54,54)]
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
theorem conclusion : AffineWireTree.Solves t4448 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4448

namespace W113Vega13.C00.N4449
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4449
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4449.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xd166ad32cceda,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013302]⟩,⟨2,0x15970434d86e34,0x1110101002110,[.raw 2 0x15ddfd7 8 0x12d020c04013502]⟩,⟨2,0x8130f7f996722,0x110102001110,[.raw 2 0x35dff57 10 0x12d0201340133013106]⟩,⟨2,0x18f21c3900b4d4,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x877d1ca6dc524,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x296abff26bf950,0x120101010001,[.raw 2 0x37dddfd 14 0x12f02013801370133022d020c0a]⟩,⟨2,0x1d477437125de,0x110101001120,[.raw 2 0x35ddf5f 6 0x12d02013702]⟩,⟨2,0x760788bab7928,0x1102110000,[.raw 2 0x3f5f5ff 12 0x1360201340133012d020c08]⟩,⟨2,0xa5d0b4f67a02c,0x1102111000,[.raw 2 0x3f5f57f 12 0x1360133012d060134020c04]⟩,⟨2,0x5c09f483681d4,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x1310201340133012d06]⟩,⟨2,0x3241d527da464,0x1110121000110,[.raw 2 0x15ddfd7 25 0x53805320a2d052b1e2402190218040e020d140c0f15013502]⟩,⟨2,0x101e5e30fe7416,0x120101001110,[.raw 2 0x37ddf57 17 0x12d02013801370133012f020c020a020d]⟩,⟨2,0x726e352cae38,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x143aa6aa8f574c,0x1021010101110,[.raw 2 0x1f77757 14 0x13801370133022d020c0a012f02]⟩,⟨2,0xc0c87be00bd54,0x110010201111,[.raw 2 0x35f7f55 12 0x1340133012d022208013102]⟩,⟨2,0xd83faeb4e7220,0x110012001111,[.raw 2 0x35f7f55 10 0x1340133012d06013102]⟩,⟨2,0x5299056a359f0,0x1020111001,[.raw 2 0x3f7f57d 25 0x13502053805320a2d052b1e2402190218040e020d140c0f15]⟩,⟨2,0x211d0925bd29c,0x11011200011,[.raw 2 0x3d75ff5 25 0xa360530052f052d0f2c0a240a23041906161413012b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4449.length) := [(0x2dd8d6ac2e8a4,3,40),(0x42312369215c00,4,18),(0x15ae483dc7e14b8,12,18),(0x797305ac77e40,12,20),(0x270dd5b5f92580,12,22),(0x9612fa0ddd5e18,12,26),(0x331ca4e4c7fc08,13,46),(0x1e5b6b0fe717f8,14,22),(0x257fcca55c0de0,14,26),(0x6121d2d6a8f134,14,45),(0xa02c33a3f1fc4,14,46),(0x7d5f21fd4eb7f8,14,50),(0x8b4514a98ddd38,14,55),(0xadc309493ba06,15,43),(0xb564cf94a509a,16,43),(0x3e3e5a7388bffe,16,45),(0x1a4bd3d94d24d0,16,56),(0xdc891fe555378,17,34),(0x12a83592087928,18,24),(0x1a1b7b9e1177a0,18,35),(0x1d3f814a432c7c,18,45),(0x215058002fe490,18,49),(0x79d4ac5780c38c,18,56),(0x1ed64f7e2b0648,19,35),(0x2d64e877a9cf94,19,43),(0x22d3cd06551274,19,45),(0x2f8a7fb1927c60,20,35),(0x62341666c6986,20,43),(0x6d151acc9520cc,20,56),(0x7a951f4c4f9f04,21,36),(0x23c196345c508,21,50),(0x15b51792b1e648,22,35),(0x102902aa86a642,22,43),(0x259843fd78437c,23,36),(0x4705e602a963e0,23,50),(0x73ec439d669950,24,34),(0x63a26ef913c464,24,36),(0x97eaedd26f69c,24,47),(0x11fa319de32580,24,50),(0x2efc4646933650,25,29),(0x11aeea57a87c77c,25,36),(0x24bba04db37108,25,50),(0xac0f86c177e148,26,34),(0x42dc2f22cb1d7e,26,43),(0x144655669cf5c0,26,47),(0x29128734ec260,26,50),(0x4c496ba4ddba80,27,50),(0x150a17d956c7b8,27,56),(0x3c866edda1c0fc,28,43),(0x5a3285657a8128,29,35),(0x399cde44a4d622,29,43),(0x6ff08f303c6ae8,29,47),(0x44871d30b0ac20,31,36),(0xc6b6d685996c48,31,46),(0x3fddac8a410628,32,34),(0x2074193a7dbef4,32,36),(0x72922170076a0c,33,36),(0x8a9c3034c4f654,33,50),(0xa45ce5902e1f90,34,52),(0x1a0d86f6fa2a18,36,38),(0x319ce0c6381f6,38,50),(0x6bc8c623278ff,39,45),(0x71492b773fd65,40,45),(0xcf328699203a6,40,53),(0x1aef3e8fb319e,42,45),(0x464d4089518648,43,46),(0x32afd580886660,46,46),(0x41a844c8368d4a,46,51),(0xf365d227dc534,48,53),(0x6292d72795ad0,50,53),(0x346d3937142442,50,54),(0x67344b3198fe00,51,51),(0x513f249b676d80,53,56)]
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
theorem conclusion : AffineWireTree.Solves t4449 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4449

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve4449 : AffineWireTree.Solves t4449 goal := N4449.conclusion
theorem solve4448 : AffineWireTree.Solves t4448 goal := N4448.conclusion
theorem solve4447 : AffineWireTree.Solves t4447 goal := N4447.conclusion
theorem solve4446 : AffineWireTree.Solves t4446 goal := N4446.conclusion
theorem solve4445 : AffineWireTree.Solves t4445 goal := AffineWireTree.combine t4445 l4445 goal solve4446 solve4447
theorem solve4444 : AffineWireTree.Solves t4444 goal := AffineWireTree.combine t4444 l4444 goal solve4445 solve4448
theorem solve4443 : AffineWireTree.Solves t4443 goal := N4443.conclusion
theorem solve4442 : AffineWireTree.Solves t4442 goal := AffineWireTree.combine t4442 l4442 goal solve4443 solve4444
theorem solve4441 : AffineWireTree.Solves t4441 goal := AffineWireTree.combine t4441 l4441 goal solve4442 solve4449
theorem solve4440 : AffineWireTree.Solves t4440 goal := N4440.conclusion
theorem solve4439 : AffineWireTree.Solves t4439 goal := N4439.conclusion
theorem solve4438 : AffineWireTree.Solves t4438 goal := AffineWireTree.combine t4438 l4438 goal solve4439 solve4440
theorem solve4437 : AffineWireTree.Solves t4437 goal := AffineWireTree.combine t4437 l4437 goal solve4438 solve4441
theorem solve4436 : AffineWireTree.Solves t4436 goal := N4436.conclusion
theorem solve4435 : AffineWireTree.Solves t4435 goal := N4435.conclusion
theorem solve4434 : AffineWireTree.Solves t4434 goal := N4434.conclusion
theorem solve4433 : AffineWireTree.Solves t4433 goal := AffineWireTree.combine t4433 l4433 goal solve4434 solve4435
theorem solve4432 : AffineWireTree.Solves t4432 goal := AffineWireTree.combine t4432 l4432 goal solve4433 solve4436
theorem solve4431 : AffineWireTree.Solves t4431 goal := AffineWireTree.combine t4431 l4431 goal solve4432 solve4437
theorem solve4430 : AffineWireTree.Solves t4430 goal := N4430.conclusion
theorem solve4429 : AffineWireTree.Solves t4429 goal := N4429.conclusion
theorem solve4428 : AffineWireTree.Solves t4428 goal := AffineWireTree.combine t4428 l4428 goal solve4429 solve4430
theorem solve4427 : AffineWireTree.Solves t4427 goal := N4427.conclusion
theorem solve4426 : AffineWireTree.Solves t4426 goal := N4426.conclusion
theorem solve4425 : AffineWireTree.Solves t4425 goal := N4425.conclusion
theorem solve4424 : AffineWireTree.Solves t4424 goal := AffineWireTree.combine t4424 l4424 goal solve4425 solve4426
theorem solve4423 : AffineWireTree.Solves t4423 goal := AffineWireTree.combine t4423 l4423 goal solve4424 solve4427
theorem solve4422 : AffineWireTree.Solves t4422 goal := N4422.conclusion
theorem solve4421 : AffineWireTree.Solves t4421 goal := AffineWireTree.combine t4421 l4421 goal solve4422 solve4423
theorem solve4420 : AffineWireTree.Solves t4420 goal := AffineWireTree.combine t4420 l4420 goal solve4421 solve4428
theorem solve4419 : AffineWireTree.Solves t4419 goal := N4419.conclusion
theorem solve4418 : AffineWireTree.Solves t4418 goal := AffineWireTree.combine t4418 l4418 goal solve4419 solve4420
theorem solve4417 : AffineWireTree.Solves t4417 goal := AffineWireTree.combine t4417 l4417 goal solve4418 solve4431
theorem solve4416 : AffineWireTree.Solves t4416 goal := N4416.conclusion
theorem solve4415 : AffineWireTree.Solves t4415 goal := AffineWireTree.combine t4415 l4415 goal solve4416 solve4417
theorem solve4414 : AffineWireTree.Solves t4414 goal := N4414.conclusion
theorem solve4413 : AffineWireTree.Solves t4413 goal := N4413.conclusion
theorem solve4412 : AffineWireTree.Solves t4412 goal := N4412.conclusion
theorem solve4411 : AffineWireTree.Solves t4411 goal := AffineWireTree.combine t4411 l4411 goal solve4412 solve4413
theorem solve4410 : AffineWireTree.Solves t4410 goal := AffineWireTree.combine t4410 l4410 goal solve4411 solve4414
theorem solve4409 : AffineWireTree.Solves t4409 goal := N4409.conclusion
theorem solve4408 : AffineWireTree.Solves t4408 goal := N4408.conclusion
theorem solve4407 : AffineWireTree.Solves t4407 goal := AffineWireTree.combine t4407 l4407 goal solve4408 solve4409
theorem solve4406 : AffineWireTree.Solves t4406 goal := N4406.conclusion
theorem solve4405 : AffineWireTree.Solves t4405 goal := N4405.conclusion
theorem solve4404 : AffineWireTree.Solves t4404 goal := N4404.conclusion
theorem solve4403 : AffineWireTree.Solves t4403 goal := AffineWireTree.combine t4403 l4403 goal solve4404 solve4405
theorem solve4402 : AffineWireTree.Solves t4402 goal := AffineWireTree.combine t4402 l4402 goal solve4403 solve4406
theorem solve4401 : AffineWireTree.Solves t4401 goal := AffineWireTree.combine t4401 l4401 goal solve4402 solve4407
theorem solve4400 : AffineWireTree.Solves t4400 goal := AffineWireTree.combine t4400 l4400 goal solve4401 solve4410
theorem solve4399 : AffineWireTree.Solves t4399 goal := N4399.conclusion
theorem solve4398 : AffineWireTree.Solves t4398 goal := N4398.conclusion
theorem solve4397 : AffineWireTree.Solves t4397 goal := AffineWireTree.combine t4397 l4397 goal solve4398 solve4399
theorem solve4396 : AffineWireTree.Solves t4396 goal := N4396.conclusion
theorem solve4395 : AffineWireTree.Solves t4395 goal := N4395.conclusion
theorem solve4394 : AffineWireTree.Solves t4394 goal := AffineWireTree.combine t4394 l4394 goal solve4395 solve4396
theorem solve4393 : AffineWireTree.Solves t4393 goal := AffineWireTree.combine t4393 l4393 goal solve4394 solve4397
theorem solve4392 : AffineWireTree.Solves t4392 goal := N4392.conclusion
theorem solve4391 : AffineWireTree.Solves t4391 goal := N4391.conclusion
theorem solve4390 : AffineWireTree.Solves t4390 goal := AffineWireTree.combine t4390 l4390 goal solve4391 solve4392
theorem solve4389 : AffineWireTree.Solves t4389 goal := AffineWireTree.combine t4389 l4389 goal solve4390 solve4393
theorem solve4388 : AffineWireTree.Solves t4388 goal := AffineWireTree.combine t4388 l4388 goal solve4389 solve4400
theorem solve4387 : AffineWireTree.Solves t4387 goal := AffineWireTree.combine t4387 l4387 goal solve4388 solve4415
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
    have v4283 : Valid t4283 x := by
      refine push_valid 38 t4187 ⟨negLinear l4187, true⟩ x v4187 ?_
      change 0 < evalLinear (negLinear l4187) x
      rw [evalLinear_neg, e4187]
      exact neg_pos.mpr (hneg 3215 (by decide))
    have e4283 : evalLinear l4283 x = signedMass w 4413 := eval_mask w 4413 l4283 (by decide +kernel)
    have v4387 : Valid t4387 x := by
      refine push_valid 38 t4283 ⟨negLinear l4283, true⟩ x v4283 ?_
      change 0 < evalLinear (negLinear l4283) x
      rw [evalLinear_neg, e4283]
      exact neg_pos.mpr (hneg 4413 (by decide))
    exact solve4387 x (fun j => hw.nonneg _) (weights_mass w hw) v4387
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1.H3 := W113Vega13.PhysicalCase.solution
