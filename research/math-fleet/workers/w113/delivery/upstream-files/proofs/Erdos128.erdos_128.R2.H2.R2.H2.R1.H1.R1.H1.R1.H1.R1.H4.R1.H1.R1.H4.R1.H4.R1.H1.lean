import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H4_R1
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
def t2 := AffineClosure.positive t1 l1
def l2 : Linear 13 := ![1,-1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t1746 := AffineClosure.negative t2 l2
def l1746 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t2172 := AffineClosure.negative t1746 l1746
def l2172 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t2770 := AffineClosure.negative t2172 l2172
def l2770 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t2902 := AffineClosure.negative t2770 l2770
def l2902 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t2903 := AffineClosure.positive t2902 l2902
def l2903 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t2904 := AffineClosure.positive t2903 l2903
def l2904 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t2905 := AffineClosure.positive t2904 l2904
def l2905 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t2906 := AffineClosure.positive t2905 l2905
def t2907 := AffineClosure.negative t2905 l2905
def l2907 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t2908 := AffineClosure.positive t2907 l2907
def l2908 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t2909 := AffineClosure.positive t2908 l2908
def t2910 := AffineClosure.negative t2908 l2908
def t2911 := AffineClosure.negative t2907 l2907
def t2912 := AffineClosure.negative t2904 l2904
def l2912 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t2913 := AffineClosure.positive t2912 l2912
def l2913 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t2914 := AffineClosure.positive t2913 l2913
def l2914 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,-1,1]
def t2915 := AffineClosure.positive t2914 l2914
def t2916 := AffineClosure.negative t2914 l2914
def t2917 := AffineClosure.negative t2913 l2913
def l2917 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,1,-1,-1,1]
def t2918 := AffineClosure.positive t2917 l2917
def t2919 := AffineClosure.negative t2917 l2917
def t2920 := AffineClosure.negative t2912 l2912
def l2920 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,-1,1]
def t2921 := AffineClosure.positive t2920 l2920
def l2921 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,-1,-1]
def t2922 := AffineClosure.positive t2921 l2921
def t2923 := AffineClosure.negative t2921 l2921
def t2924 := AffineClosure.negative t2920 l2920
def l2924 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t2925 := AffineClosure.positive t2924 l2924
def t2926 := AffineClosure.negative t2924 l2924
def t2927 := AffineClosure.negative t2903 l2903
def l2927 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t2928 := AffineClosure.positive t2927 l2927
def l2928 : Linear 13 := ![-1,-1,-1,-1,1,1,-1,1,-1,1,-1,1,1]
def t2929 := AffineClosure.positive t2928 l2928
def l2929 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,1,-1,-1,-1,-1]
def t2930 := AffineClosure.positive t2929 l2929
def l2930 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t2931 := AffineClosure.positive t2930 l2930
def l2931 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t2932 := AffineClosure.positive t2931 l2931
def t2933 := AffineClosure.negative t2931 l2931
def l2933 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2934 := AffineClosure.positive t2933 l2933
def t2935 := AffineClosure.negative t2933 l2933
def l2935 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t2936 := AffineClosure.positive t2935 l2935
def l2936 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2937 := AffineClosure.positive t2936 l2936
def l2937 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,-1,-1,1]
def t2938 := AffineClosure.positive t2937 l2937
def t2939 := AffineClosure.negative t2937 l2937
def t2940 := AffineClosure.negative t2936 l2936
def t2941 := AffineClosure.negative t2935 l2935
def l2941 : Linear 13 := ![1,1,-1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t2942 := AffineClosure.positive t2941 l2941
def t2943 := AffineClosure.negative t2941 l2941
def t2944 := AffineClosure.negative t2930 l2930
def l2944 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t2945 := AffineClosure.positive t2944 l2944
def l2945 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,-1,-1]
def t2946 := AffineClosure.positive t2945 l2945
def l2946 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t2947 := AffineClosure.positive t2946 l2946
def l2947 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t2948 := AffineClosure.positive t2947 l2947
def l2948 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2949 := AffineClosure.positive t2948 l2948
def t2950 := AffineClosure.negative t2948 l2948
def t2951 := AffineClosure.negative t2947 l2947
def t2952 := AffineClosure.negative t2946 l2946
def l2952 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t2953 := AffineClosure.positive t2952 l2952
def l2953 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,1]
def t2954 := AffineClosure.positive t2953 l2953
def l2954 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,1,1,-1]
def t2955 := AffineClosure.positive t2954 l2954
def t2956 := AffineClosure.negative t2954 l2954
def t2957 := AffineClosure.negative t2953 l2953
def t2958 := AffineClosure.negative t2952 l2952
def t2959 := AffineClosure.negative t2945 l2945
def l2959 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,-1]
def t2960 := AffineClosure.positive t2959 l2959
def l2960 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,-1,1]
def t2961 := AffineClosure.positive t2960 l2960
def l2961 : Linear 13 := ![1,-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1]
def t2962 := AffineClosure.positive t2961 l2961
def l2962 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,-1,-1,1]
def t2963 := AffineClosure.positive t2962 l2962
def t2964 := AffineClosure.negative t2962 l2962
def l2964 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t2965 := AffineClosure.positive t2964 l2964
def t2966 := AffineClosure.negative t2964 l2964
def t2967 := AffineClosure.negative t2961 l2961
def t2968 := AffineClosure.negative t2960 l2960
def t2969 := AffineClosure.negative t2959 l2959
def l2969 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t2970 := AffineClosure.positive t2969 l2969
def t2971 := AffineClosure.negative t2969 l2969
def l2971 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t2972 := AffineClosure.positive t2971 l2971
def l2972 : Linear 13 := ![-1,-1,-1,-1,1,1,1,1,-1,1,-1,-1,1]
def t2973 := AffineClosure.positive t2972 l2972
def l2973 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t2974 := AffineClosure.positive t2973 l2973
def t2975 := AffineClosure.negative t2973 l2973
def t2976 := AffineClosure.negative t2972 l2972
def t2977 := AffineClosure.negative t2971 l2971
def l2977 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2978 := AffineClosure.positive t2977 l2977
def t2979 := AffineClosure.negative t2977 l2977
def l2979 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,-1,-1,1]
def t2980 := AffineClosure.positive t2979 l2979
def t2981 := AffineClosure.negative t2979 l2979
def t2982 := AffineClosure.negative t2944 l2944
def l2982 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t2983 := AffineClosure.positive t2982 l2982
def l2983 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t2984 := AffineClosure.positive t2983 l2983
def l2984 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2985 := AffineClosure.positive t2984 l2984
def t2986 := AffineClosure.negative t2984 l2984
def t2987 := AffineClosure.negative t2983 l2983
def t2988 := AffineClosure.negative t2982 l2982
def l2988 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t2989 := AffineClosure.positive t2988 l2988
def t2990 := AffineClosure.negative t2988 l2988
def t2991 := AffineClosure.negative t2929 l2929
def l2991 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t2992 := AffineClosure.positive t2991 l2991
def t2993 := AffineClosure.negative t2991 l2991
def l2993 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2994 := AffineClosure.positive t2993 l2993
def t2995 := AffineClosure.negative t2993 l2993
def t2996 := AffineClosure.negative t2928 l2928
def l2996 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t2997 := AffineClosure.positive t2996 l2996
def l2997 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t2998 := AffineClosure.positive t2997 l2997
def l2998 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t2999 := AffineClosure.positive t2998 l2998
def t3000 := AffineClosure.negative t2998 l2998
def t3001 := AffineClosure.negative t2997 l2997
def l3001 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t3002 := AffineClosure.positive t3001 l3001
def l3002 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t3003 := AffineClosure.positive t3002 l3002
def t3004 := AffineClosure.negative t3002 l3002
def t3005 := AffineClosure.negative t3001 l3001
def l3005 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,-1,-1,-1,1]
def t3006 := AffineClosure.positive t3005 l3005
def l3006 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t3007 := AffineClosure.positive t3006 l3006
def t3008 := AffineClosure.negative t3006 l3006
def t3009 := AffineClosure.negative t3005 l3005
def t3010 := AffineClosure.negative t2996 l2996
def l3010 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t3011 := AffineClosure.positive t3010 l3010
def t3012 := AffineClosure.negative t3010 l3010
def t3013 := AffineClosure.negative t2927 l2927
def l3013 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t3014 := AffineClosure.positive t3013 l3013
def l3014 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,-1,-1,-1,1]
def t3015 := AffineClosure.positive t3014 l3014
def l3015 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,1,-1,-1,-1]
def t3016 := AffineClosure.positive t3015 l3015
def l3016 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,1,1]
def t3017 := AffineClosure.positive t3016 l3016
def l3017 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t3018 := AffineClosure.positive t3017 l3017
def t3019 := AffineClosure.negative t3017 l3017
def t3020 := AffineClosure.negative t3016 l3016
def t3021 := AffineClosure.negative t3015 l3015
def t3022 := AffineClosure.negative t3014 l3014
def t3023 := AffineClosure.negative t3013 l3013
def l3023 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t3024 := AffineClosure.positive t3023 l3023
def t3025 := AffineClosure.negative t3023 l3023
end W113Vega13.C00

namespace W113Vega13.C00.N2906
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2906
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2906.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x4244cbd,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x8babbc9,0x111011020011,[.raw 2 0x3575ff5 10 0x134020a020706012c02]⟩,⟨2,0xa5bdbf0,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x16b2099,0x110101011021,[.raw 2 0x35ddd7d 10 0x1320224020a06013002]⟩,⟨2,0x7a8528d,0x1001010100120,[.raw 2 0x1f777df 10 0x1300201320224020a06]⟩,⟨2,0xa45f696,0x1001010101120,[.raw 2 0x1f7775f 12 0x13002030401340224020a06]⟩,⟨2,0x1010ca3,0x101001010021,[.raw 2 0x377ddfd 12 0x1340201300224020a020308]⟩,⟨2,0xf09b02,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,0x90fb606,0x1001001020011,[.raw 2 0x1f7dff5 10 0x13302012b020a020706]⟩,⟨2,0x210a3b6,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012b020604]⟩,⟨2,0x3f47a6d,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2906.length) := [(0x3a896,0,0),(0x75602,0,1),(0x75465,0,2),(0x758d3,0,3),(0x759a8,0,4),(0x75918,0,5),(0x759bd,0,6),(0x754ed,0,7),(0x75d1b,0,8),(0x75940,0,9),(0x752ae,0,10),(0x7552b,0,11),(0x7540f,0,12),(0x3aac1,1,1),(0x75887,1,2),(0x755b7,1,3),(0x757e6,1,4),(0x7589a,1,5),(0x757af,1,6),(0x75523,1,7),(0x756eb,1,8),(0x754f4,1,9),(0x7566e,1,10),(0x756dd,1,11),(0x75703,1,12),(0x1d33656,1,40),(0x3a8ce,2,2),(0x755b3,2,3),(0x756a3,2,4),(0x75761,2,5),(0x7564e,2,6),(0x75b5e,2,7),(0x758d8,2,8),(0x76009,2,9),(0x7557d,2,10),(0x75534,2,11),(0x754a8,2,12),(0x5b38b173,3,3),(0x7575a,3,4),(0x756e8,3,5),(0x75dd4,3,6),(0x753a9,3,7),(0x758d6,3,8),(0x751a5,3,9),(0x759f7,3,10),(0x784a66a6,3,11),(0x920a3549,3,12),(0x213375cd,3,24),(0x25bc4ba,3,40),(0x4d774acc,3,44),(0x490673c0,3,48),(0x447ccee5,3,49),(0x3907fa1d,3,50),(0x3aae1,4,4),(0x75420,4,5),(0x758cb,4,6),(0x75711,4,7),(0x757ce,4,8),(0x75499,4,9),(0x759f8,4,10),(0x75881,4,11),(0x7554b,4,12),(0x6999490,4,40),(0x3ab11,5,5),(0x75167,5,6),(0x75cf3,5,7),(0x75204,5,8),(0x75c9b,5,9),(0x7581e,5,10),(0x7557b,5,11),(0x75a3d,5,12),(0x3abf7,6,6),(0x75436,6,7),(0x75a94,6,8),(0x752a3,6,9),(0x75747,6,10),(0x758ec,6,11),(0x757e8,6,12),(0x3aaa4,7,7),(0x7518c,7,8),(0x75529,7,9),(0x754ef,7,10),(0x75600,7,11),(0x75aa2,7,12),(0xfa8c0e0,7,18),(0x648e13ba,7,51),(0x3ab9b,8,8),(0x74bf9,8,9),(0x75ae9,8,10),(0x75c1a,8,11),(0x756e1,8,12),(0x3a7f7,9,9),(0x758c8,9,10),(0x75799,9,11),(0x75d2e,9,12),(0x1063229a,9,47),(0x5a307fb,9,51),(0x3a929,10,10),(0x75553,10,11),(0x756f7,10,12),(0x38190bd,10,40),(0x2a59cc56,10,47),(0x995151cc,10,51),(0x3aaef,11,11),(0x75508,11,12),(0x3a9d7,12,12),(0xdc81e5c,14,35),(0x228248fa,14,36),(0x6ac8219,16,52),(0x17d2a89a,18,35),(0x816da23,18,45),(0x105dd608,20,47),(0x16daf045,22,47),(0xd05f833,22,48),(0x1583758a,24,35),(0x4c4b2e7c,24,36),(0x1c317e0b,27,36),(0x1337e2d6,28,47),(0x12244b5b,28,48),(0x7ff314b6,31,35),(0x48f3a412,31,36),(0x21d9b7,33,40),(0x21910e1,34,38),(0x4667b04,34,39),(0x233341,34,40),(0x550e0cc8,34,46),(0x15efb29b,34,47),(0x7a351e9b,34,51),(0x6899c1a,35,39),(0xac1a9ac2,35,44),(0x119d8836,35,47),(0x28edaff7,35,49),(0x1133a29,36,38),(0x2539b32,36,39),(0xa6a0b3,36,40),(0x563114d7,36,43),(0x1a5340187,36,49),(0x388898b9,36,50),(0x6d25105d,36,52),(0xd09a92,38,51),(0x182542,39,44),(0x1ae0e8a,39,46),(0x13af41e,39,49),(0x29816de,39,51),(0x20f5c01,40,43),(0x398699,40,46),(0x88511,40,50),(0x2509fb5,43,51),(0x1cc04dd1,44,50),(0x72310b9,46,51),(0x2320bf3a,47,47),(0x12b93aaa,47,50),(0x1036a1c8,48,49),(0x6345a32,48,50),(0x2fcc5285,48,51),(0x3cf90fb2,49,50),(0x1ba590ab,49,51),(0x9d896b00,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x4f6fe,![21,6,12,0,-3,7,-17,-19,-40,-37,10,28,28]),(0xbce37de,![2,3,0,0,-4,-3,1,3,-2,2,4,1,-1]),(0x1e181b,![21,32,-3,-2,-40,-26,14,28,-20,15,37,12,-12]),(0xf3225,![27,-8,35,8,4,-12,-16,-15,-30,-40,6,9,33]),(0x39948,![9,13,-7,40,-4,-26,-22,19,7,19,0,-6,14]),(0x33ce3c,![12,0,-14,25,14,-31,33,-25,40,-33,7,16,-20]),(0xa8e4b,![40,8,-16,-32,-19,-25,7,26,-15,6,39,18,-17]),(0x49c35,![1,12,-2,4,7,-25,-40,-11,-12,3,14,38,25]),(0x8f03fe,![1,0,3,-1,-1,0,0,-1,-1,-4,2,0,0]),(0x59bee,![14,-4,31,-6,-15,4,4,-7,-13,-40,22,1,1])]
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
theorem conclusion : AffineWireTree.Solves t2906 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2906

namespace W113Vega13.C00.N2909
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2909
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2909.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xad019c963684d2540,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x897048fbac7293f00,0x1001010100120,[.raw 2 0x1f777df 29 0x130024b3641320a2d0f2c0a2b0228642410200a1e241d061906107319]⟩,⟨2,0x25fba44ec1dba3a00,0x1001010200110,[.raw 2 0x1f77fd7 29 0x130020a3605330532052e052b0228782464230e210420021d181c6e19]⟩,⟨2,0x24b6c1934597adcc0,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x20a145f161607c00,0x110101211001,[.raw 2 0x35ddd7d 29 0xa3605330532052e052b0228782464230e210420021d181c6e19013002]⟩,⟨2,0x2e429578743988500,0x1011011020011,[.raw 2 0x1d75ff5 10 0x133020a020706012b02]⟩,⟨2,0x7b0619f0ea4f82800,0x2010010001111,[.raw 2 0x3df7f55 10 0x136020133012b012506]⟩,⟨2,0x7db5ce0be94646540,0x2001001010011,[.raw 2 0x3f7ddf5 31 0x1330203a93503a93403a92b032a11280b2709261e1f1e161e125a1008b317]⟩,⟨2,0x14506fe2aa550ae40,0x2101001010011,[.raw 2 0x377ddf5 15 0x13502330132012b0125020b013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2909.length) := [(0x3d01f57d1d7f7dc00,3,38),(0x73405241da3f73d00,7,18),(0xaae6462097605614,7,40),(0x66f212d1512bd0980,13,43),(0x4d72d0f6cd2664ac0,13,44),(0xe6f60771d90f25500,13,51),(0x723b7439b967ee6c0,13,54),(0x47d34bda22c18f000,14,35),(0x1d259a19f81c156700,14,36),(0x3462ebf1793f89d0,14,39),(0x2c6e4a86eb85d96c,15,40),(0x1698e0131160a949c6,15,47),(0xe2fe1d99366fce980,15,54),(0x108b738d0a492383a,16,47),(0x170feb206194a61800,17,36),(0x266ac59c79d1953ba,17,47),(0xee07db4a8978bcfc0,18,45),(0xf07d34d8afbdd8ac0,18,46),(0x3a8a04aa14dbac086,18,47),(0x6a5fba4ccd013dc80,19,47),(0x2a49efd0b21e9d26,20,40),(0x19e6bad856934b0500,20,47),(0x1866230d3131558500,20,52),(0x1368e6754e643fb300,24,36),(0x6c7a0acbf8cf5fc0,24,43),(0x19063a56f6dd2c1f80,24,45),(0x1aa3953a39a9164840,24,50),(0x241624ddb30c0400,27,29),(0x7fde131b0dfd3fd80,27,30),(0x67d5967c7634fb900,27,34),(0x288a3d9c14adb54980,27,36),(0x6515d5db1c0ea57c,27,40),(0xaeaacbef97429a80,28,31),(0x3ae2d37adabe10b80,29,29),(0x9f94f9772700acb80,29,31),(0x16a94eb4549b07eb0,29,39),(0x104ee80133df658a,29,40),(0x47a45eb888bedc100,29,47),(0xca4d6584867e86b80,29,54),(0xe8929632adbd3f480,30,51),(0x224bd967c5e7d049c0,30,52),(0xf6cf7b5ed311bd6c0,32,51),(0x854727b0d35722a40,32,52),(0x41604c1f2bae26fc0,33,47),(0xb3bde8cd43102780,34,40),(0x32c49c4b04eacdfa0,35,39),(0xb866ea02f6cbec80,35,42),(0x58a02c4d938e919e40,35,46),(0x2bf97ca9ed6915da40,35,51),(0x9cfbda268bd19c80,36,38),(0xdfb9ba41ccfb68700,36,43),(0xad632bada5eb1d8,38,40),(0xe499dad5ee5c58a0,38,43),(0x18fe65b7382f22b00,38,52),(0x31276726fc9e6500,38,54),(0x153c89d1bbd1a419,39,39),(0x3305db8462e89ac70,39,43),(0x20b799b2dd0dab360,39,46),(0x1138faa7d7e693fdf,39,48),(0x1f70928c461c42d68,39,49),(0x4d0672684ebb300d8,39,50),(0x1bc9f49ed6df09810,39,53),(0x9c9a51e64afef81,40,40),(0x341e519687bc90fd2,40,43),(0x15f7782f2dec10e68,40,47),(0x1de0d22a27863ab12,40,49),(0x371b00a6fe9a6689f,40,50),(0x2ae07ad9581a13070,42,47),(0x25b46494bbf0fa7b0,42,48),(0x21912b81f6d9e7380,42,50),(0x422cf4a684d1337420,43,43),(0x1d3db7a1ddb498fb20,43,44),(0xba4d41e65602f2160,43,51),(0x2961a4970f8ad21120,43,53),(0xca19790f65833a3e0,44,45),(0x104cb2b1c298c8e440,44,50),(0x10da132441a1cd5140,46,51),(0x27253ec7c46309040,49,54),(0x22db4c46533eaa97a0,50,51),(0x9d21cd1dd48eda180,50,53),(0x24c43da1f43108dc0,53,53),(0x1c4096a78d0e049440,53,54),(0x1281003f6adac723c0,54,54)]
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
theorem conclusion : AffineWireTree.Solves t2909 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2909

namespace W113Vega13.C00.N2910
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2910
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2910.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x33d2f335317312e,0x1001010100120,[.raw 2 0x1f777df 10 0x1300201320224020a06]⟩,⟨2,0x2667d2afafb507a,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0xa671618155004c,0x110101011021,[.raw 2 0x35ddd7d 10 0x1320224020a06013002]⟩,⟨2,0xbce104fafb5dc4,0x1011011020011,[.raw 2 0x1d75ff5 10 0x133020a020706012b02]⟩,⟨2,0xd76d7728ace940,0x100100121100,[.raw 2 0x37df75f 10 0x12b020133020a020706]⟩,⟨2,0xf38c0bf90c97d0,0x2110010000111,[.raw 2 0x35f7fd5 12 0x13502013602340133013208]⟩,⟨2,0x384bac4410c550,0x1210010000111,[.raw 2 0x1df7fd5 10 0x1350201360134013206]⟩,⟨2,0x19b056fa05eeefa,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13602340133013208012e02]⟩,⟨2,0x728d30b79e538,0x110012000111,[.raw 2 0x35f7fd5 12 0x12e02013602340133013208]⟩,⟨2,0x5d5909b7289fde,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1310201360134013206]⟩,⟨2,0x52658c14ca375e,0x101001010211,[.raw 2 0x377ddf5 25 0xf330a3205310530052f052e0f2b0420041b020e1415013402]⟩,⟨2,0x2be928ebb38162,0x101201010011,[.raw 2 0x377ddf5 12 0x13601320131022408013402]⟩,⟨2,0x740c65a036883a,0x2101001010011,[.raw 2 0x377ddf5 26 0x643601c83502ac336432642b012804271e121e0d02f713013402]⟩,⟨2,0x110b884abf301c2,0x1001002010011,[.raw 2 0x1f7fdf5 12 0x13302013602340132012e08]⟩,⟨2,0x84931d23debdbe,0x2001001010011,[.raw 2 0x3f7ddf5 31 0x1330203a93503a93403a92b032a11280b2709261e1f1e161e125a1008b317]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2910.length) := [(0x6b671e3898dd0ec,3,15),(0x258e482ba44f5bc,3,40),(0xd32a1ab13c2e3a,7,40),(0xe51644ca278fc0,10,40),(0xf483ae730265e4,13,52),(0xe3383b40db43bc,14,35),(0x8ceed19a00f08e2,15,51),(0x90e7651828b0414,15,52),(0x228477902eca2ce,16,49),(0x6ed5ae06da4e02e,16,50),(0xe1f05e3a702e0,17,35),(0x2b55fa8746f8cac,17,36),(0x619b054e1fc168c,18,35),(0x2b6a6c2886c2578,18,36),(0x434f5fbab25abcc,18,45),(0x3d8a4d2bc56397e,18,50),(0x1fcf8d4897ee88e,20,52),(0x1cd88b119a69394,21,47),(0xc99612403b6bc4,22,47),(0x5b54dedd0b8cc54,22,48),(0x79d10a158d1c50,22,50),(0x1a755efd306d3aa,22,52),(0xf3d9603d4c794c,23,35),(0xa96ea52bedd00bc,24,35),(0x1c5704fc4996545c,24,36),(0x393568583bd0f88,24,47),(0x918f4b1f881a978,24,50),(0x29319cea1b19652,25,51),(0x2c5cfa5d17b2532,25,52),(0x211f56e82624130,26,52),(0x16eab8bbb26b3ac,27,30),(0x7f9f940d04f680,27,36),(0x4dfb4ae0d7ecc74,28,36),(0x40702dea8ddcedc,28,48),(0x5a6814a995dad0,29,29),(0x39594586b5f3c60,29,31),(0x6d830aceb3c64a,29,40),(0x6e57da82d5e3b4,29,47),(0x8c8427dd50cae8,30,31),(0xaa6f815dcd5ab6,30,49),(0xd424bb86fdd550,30,51),(0xf23a4494ef384a,30,52),(0x1e8e6ed372653c4,31,31),(0x3ccc8bb2d7be9c,31,32),(0x49ef631f3293a10,31,35),(0x38d946b2ee56dc,31,51),(0x258f0249292ad7c,32,43),(0x1a552668b223aae,33,50),(0xe67f457a55be16,33,51),(0x24ad1455034b4e,34,39),(0x72ec32fc7ce438,35,42),(0x354763b2fd1a71c,35,48),(0xafa7aa204d2fde,36,44),(0xbb892f797d44776,36,49),(0x5b8b5a2d3d4590,38,43),(0x52c46c3a0d5ae1,38,47),(0x6b6104e61ff32b,39,48),(0xf569a4c7c72bf1,40,43),(0x676b10ef139919,40,47),(0x844993bfbc59b9,40,49),(0xa05f9cce6cb2de,40,50),(0x26babd936424db,41,47),(0x6c8fedecc79c20,42,47),(0xa976a81ef643c6e,43,43),(0x1875872606c34ba,43,44),(0x9742069674c5c39,43,53),(0x186cb5f1cc9d0b4,44,44),(0x58237b2d53ad30a,44,50),(0x54181ac33d2266e,45,49),(0x818f381f342a570,46,54),(0xebb87fc0ff55e3,47,49),(0xa94c9b8c04500ce,48,54),(0xa443c1e5c4764ef,49,50),(0x1976be9ea099240,50,50),(0x142592d90f4b4b28,50,51),(0x3c17a46ae83f0e3,50,53),(0xde78ad20eb6b330,53,53)]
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
theorem conclusion : AffineWireTree.Solves t2910 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2910

namespace W113Vega13.C00.N2911
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2911
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2911.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1f4be8db72bd553fe64c6,0x1000100111200,[.raw 2 0x1fdf57f 33 0x12c0232354b327d311930322f01c82e322b032702260a1d141c141b0a0e01fa1b]⟩,⟨2,0x1433f49dca27664266ac,0x100100121100,[.raw 2 0x37df75f 10 0x12b020133020a020706]⟩,⟨2,0x10b7724020a9042110950,0x100100111200,[.raw 2 0x37df57f 23 0x12b02053505341e331e31052e01260a1f0a15020e3c13]⟩,⟨2,0x8336bfe1226db2733adc,0x1011011020011,[.raw 2 0x1d75ff5 10 0x133020a020706012b02]⟩,⟨2,0x50a804da1f038eb34286,0x2010110101100,[.raw 2 0x3dd775f 8 0x134020133020b04]⟩,⟨2,0x2279f80eafe190f5cc384,0x1001010100120,[.raw 2 0x1f777df 10 0x1300201320224020a06]⟩,⟨2,0xc653bea3e41c1e2b827a,0x1001102111000,[.raw 2 0x1f5f57f 31 0x390350390334b2d03902c1028102703261e211e171e141e1207b617012e02]⟩,⟨2,0x5401b5983f264dcea15c,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013502]⟩,⟨2,0x3611b289316c788de41c,0x2101111000,[.raw 2 0x3fdd57f 8 0x135020131020b04]⟩,⟨2,0x93423963be33e560530c,0x1102111000,[.raw 2 0x3f5f57f 8 0x13502012e020c04]⟩,⟨2,0x9fbcf3441891e8814922,0x1001001020011,[.raw 2 0x1f7dff5 10 0x13302012b020a020706]⟩,⟨2,0x487066184cd0b36e8fb8,0x101001010211,[.raw 2 0x377ddf5 25 0xf330a3205310530052f052e0f2b0420041b020e1415013402]⟩,⟨2,0x3ee7d6ec3fcc5d83f470,0x2101001010011,[.raw 2 0x377ddf5 8 0x133020b04013402]⟩,⟨2,0x11a32a62c09069321dfb4,0x2001001010011,[.raw 2 0x3f7ddf5 8 0x133020134020b04]⟩,⟨2,0xc85df7c64a687edede54,0x1110010200111,[.raw 2 0x15f7fd5 10 0x12e0222020c06013502]⟩,⟨2,0x502a54c1b00ac4e84170,0x1110210000111,[.raw 2 0x15f7fd5 10 0x1310224020b06013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2911.length) := [(0x12aba43536aa178581cbc,3,15),(0x221c7315dc19d694a102c,3,26),(0x100b3e119301f6af7bf2,4,40),(0xff02614f20f305a71ca2,7,40),(0x7dca34f948ae61209814,10,40),(0x1ac720e9c4740c22dab08,13,49),(0x10ab03665e0ac325c2bf2,13,50),(0x1e9d0e0820b4f70afc654,14,50),(0x2a899c5b75ed41fb3548e,14,51),(0x8ec64910270f2eb1ee0,15,40),(0x37054d1cf8311f3c22198,15,43),(0x2576b0759cee8eb35ea62,15,44),(0x182121e65ac8c11a10028,15,50),(0x66a499efbba6607c7da4,16,16),(0x16b0b6f9da36279d28f8,16,22),(0x5d3caf478e1b480d0cf0,16,31),(0xac35d6fb08bdfc33a12,16,40),(0x4c5818fd0680847a3493c,16,44),(0x7ba105454305cb5238bd0,16,49),(0x7177521a8c3095fb61988,16,50),(0x81b986b1492a64900f10,16,52),(0xdea8dd8b28ca8e87590c,17,36),(0xfa18358e0fdfab667ef4,17,47),(0x16d8d9e6dfa3ce00a1520,18,45),(0x396c6e2bb777efae1f4c0,18,50),(0x1102db31fab93d8eff758,19,50),(0x9851febf423852133ec,20,22),(0x90f91743c81e8cba82c4,20,31),(0x1f458a844845d7c5cf6fe,20,47),(0x1105bd89af69fb036ca64,20,52),(0xca285517e0266c503a2a,21,50),(0x2391a6d6f752e1e9e464,22,22),(0x14198c0ed8c825e808396,22,48),(0x2bbd0ac4025fd0023c7bc,23,36),(0x7d7f7a8928c301a77608,23,50),(0xb069fa028b053c4697840,24,35),(0x6a92ddc4cfff8304c8fe0,24,36),(0x138df22c8795f58ace38,24,52),(0x45bcc193579e60bc630a,25,49),(0x3179cd32365339e1e2b18,26,36),(0x5ee775e26d8895edf394,26,44),(0x34bc6a849719aa9461b3c,26,47),(0x42f30eb210a9b431070c6,26,51),(0x25f5c824b9c2754f1a9f2,26,52),(0xc51ddefc052d5b3101f4,27,36),(0x1d25a3d862dd30c66ff36,28,47),(0x159cc0b92dd2a4b6e2234,29,31),(0x800df25d3945797b99e,29,40),(0x4503047ec3d6ab3db650a,30,49),(0x11a812e1f76c5ea4b9bda,30,52),(0xfa6ed78230ecaf862fb4,31,31),(0xf08bac5048e9f1e1ffe4,31,33),(0x114690338315535641836,32,43),(0xad1af14050b2fcfcb7c4,33,36),(0x1796c6ac343c79cdf1c06,33,47),(0x5cce7f238bb20e6b07f0,34,39),(0x9f271c3efbb7727d7840,34,40),(0xdc799c4f7bcaa08830e6,34,42),(0x241a7b30084d1e5e8712,35,39),(0x2c00b9e2b3c782270288,35,42),(0x6a3053f1d715f9893624,36,38),(0x4d221d217d570abee6a0,36,41),(0x86480a36cef1466aa7a,36,42),(0x9ca51abea72d07aad92,38,47),(0x55396802eaa62900b3a7,39,46),(0x2933aa6c85bb38e28ca8,39,48),(0x6f079c6857f62dfe39c1,39,53),(0x27ef000411b4f23165db,40,43),(0x9968e3f912ddbee9dd22,40,49),(0x2d995cee159d981439,41,49),(0x3c858e67f63d4a28c234,41,52),(0x7fd276a541cb66984239,42,46),(0x6a00ffe743f464997719,42,48),(0x16779f8760469627591,42,53),(0x2453418fa01e2c43c3688,43,44),(0xc75b6e7b3f66fa499e227,53,53)]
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
theorem conclusion : AffineWireTree.Solves t2911 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2911

namespace W113Vega13.C00.N2915
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2915
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2915.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x3f6b16969ca40cdf710,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13602012e02]⟩,⟨2,0x158717b596c44ae1424,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1360131012b06012e02]⟩,⟨2,0x435b3f2288bbd1babd8,0x1000100121100,[.raw 2 0x1fdf75f 29 0x12c021e3514321e2f052e0a2b01260220081f0e1d061b0419120d4619]⟩,⟨2,0x651e39d9d3e4c77c6c,0x1000100111200,[.raw 2 0x1fdf57f 17 0x12c0205350532052f0220041b040e0f0d]⟩,⟨2,0xbef5179d6b0fc6a3fc,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013602]⟩,⟨2,0x27a3fba361358f76a08,0x1001010100120,[.raw 2 0x1f777df 10 0x1300201320224020a06]⟩,⟨2,0x10cb4fa45a17a4e1ba0,0x111011000211,[.raw 2 0x3575ff5 17 0x5350532052f0220041b040e0f0d012c02]⟩,⟨2,0x237ba650f972d990908,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012b020604]⟩,⟨2,0xe7889ec9edcb46f5f4,0x110101011021,[.raw 2 0x35ddd7d 10 0x1320224020a06013002]⟩,⟨2,0x1a73dee5c505e72b5c,0x111011200011,[.raw 2 0x3575ff5 25 0x14350f320530052f0a2e052d052b012a0128041d1915012c02]⟩,⟨2,0x12f98258abbbca385f4,0x10010201110,[.raw 2 0x3df7f57 27 0x135022d2f052d052b012a322408200a1d0613141208110a0e5a17]⟩,⟨2,0xddaa94d29fc7ec7370,0x101001011021,[.raw 2 0x377dd7d 27 0x1320219352d3119300a2f0f2d0a2c142578240820061d06104617]⟩,⟨2,0xd956de6ec1b53c0b28,0x110110201100,[.raw 2 0x35d7f5f 8 0x13302012d020004]⟩,⟨2,0x355920b45c975e248,0x1101101210001,[.raw 2 0x175ddfd 27 0x2d2f052d052b012a322408200a1d0613141208110a0e5a17013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2915.length) := [(0x67058da79fea3f3848,12,15),(0xcf53aa60f3906d32d78,12,52),(0x5df6f3da0b99d10ac0,13,16),(0xcef9574cae899b3a7c4,13,50),(0x1600b8117f805e20ec0,13,52),(0x1f160e282004ab5d454,14,49),(0x56fb1e2dd98a934fe8,15,16),(0x5ac6e845b85f52154,15,40),(0x7c753bcbef72987753a,15,44),(0x6f8d1ff378022305c,16,38),(0x199ebee7bc30a400efc,16,44),(0x4434b726cc64ea5ce14,16,50),(0x11e6c2874ecf5aa3704,16,53),(0x837ff2fbbf4e66cb532,18,44),(0x2f596d58cabb4bdc3c8,18,54),(0x27b01aeebc518952544,19,47),(0x610e3537bf54fdc63fc,20,47),(0x80dfe760997a1614988,20,50),(0x42bd5217106ed64ffb0,20,53),(0x132ae63e825ff79b14,22,40),(0x3b59404943cce8424c0,22,47),(0x11d11cfe40afb84e088,23,29),(0x5ddd0b380d87615417c,23,47),(0xb45ade60e4c22e93868,24,36),(0x56840848cd4130f5f68,24,45),(0xb5ad29a5a20c86a34b4,24,53),(0x23a886fbe60625d22c0,25,36),(0x1761c49ae7ba0b7f7d0,26,36),(0x1eea392a47ae12ace80,27,36),(0xf477359e10cd7f954f0,28,36),(0x9364f85b38de8da5c8,28,47),(0x5e0016b338df056161c,28,48),(0x2466f6828a4e8a0aea8,29,29),(0x141698ef834827f8f20,29,30),(0x201179b5348b7521e68,29,31),(0x1384603e92554dc88758,29,36),(0xc1e0472e17d167eac,29,39),(0x62668d86f9fbaccbc8,29,40),(0x2871d7b9d9f54e7be78,29,50),(0xd5e166ebbf7783725c8,29,53),(0xb20312209fa6878b28,30,36),(0x21bfc0da9a7eb8a4d3c0,31,36),(0x8f96bf3244148009e3e,31,53),(0x27ed9e1bd80f04add8,32,39),(0x1065d3134f1d6436ec,32,40),(0x251d44c9d9277f708e8,33,47),(0x1c8a61d373af9b0ccd4,35,39),(0x2f3fed38d457b6ca644,36,38),(0x69c9e0c130ba7ab4164,36,50),(0x150e5425bdb352fb8b86,36,53),(0x9befba02a17f1dbde8,37,51),(0x9a269efd65d5114b2,38,40),(0x17c9479d2509662d8,39,39),(0x230133f7b160753daa,39,49),(0xe497acea927260b8,39,53),(0xd1abefc7dcaadd322,40,40),(0xaf3836ee7f38a021e2,40,43),(0x8da12cf3ab5678b67,40,44),(0x1291a431d783d3c00fa,40,49),(0x1de40bc543d32fe7e1e,40,50),(0xa7d74f549e4eb9316e,40,52),(0xb6e8918c6f9c19aacc,40,53),(0xb22de0b04eaad37b46,41,47),(0x2c54af6263b89ea3eb,41,53),(0x21440c75dcc80e1ab4,42,47),(0xdcba1d207124c4157a,42,48),(0x10573055d9d22b3e2b81,43,44),(0x1fb9c47747a50795f0c0,44,50),(0x200f480511a68b002f39,44,52),(0x87d1c5fc9e5b755d80a,45,54),(0x13ceb53bbd04dfccd48,46,49),(0x45c43c4a6bcadf6350,49,52),(0x4db72364500bac692d2,49,53),(0xa7dde262012275e4d8c,50,50),(0x4fa371dc1b11032b9ba,50,52),(0x7635230bf21a9a9034,50,54),(0xe0d254f62af3162c596,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2915 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2915

namespace W113Vega13.C00.N2916
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2916
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2916.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xef0b6b4ec368b5d032a07a,0x210010000111,[.raw 2 0x3df7fd5 10 0x136020132012c012506]⟩,⟨2,0x22720fe5e8c503b865f1d2,0x110010000211,[.raw 2 0x35f7ff5 10 0x13602012c0209020606]⟩,⟨2,0x232cc53e7ad806a7ddd78c,0x110010000121,[.raw 2 0x35f7fdd 32 0x1360201fa3202de2d01af2c0328072702ac242821281d501764140a10048d17]⟩,⟨2,0x128e845921b0d0b749ed0e,0x1001101111020,[.raw 2 0x1f5d57f 32 0x1fa3202de2d01af2c0328072702ac242821281d501764140a10048d17013602]⟩,⟨2,0xb373dc2969832b0b538fae,0x1001010100120,[.raw 2 0x1f777df 10 0x1300201320224020a06]⟩,⟨2,0xcaf860aa277a8197fa80a,0x1011011000211,[.raw 2 0x1d75ff5 8 0x131020604012b02]⟩,⟨2,0x72dcac033dde13c18b238e,0x1000100211100,[.raw 2 0x1fdfd5f 27 0x12c02053614350f32052f052e0a2d052b012a0128021d021b1917]⟩,⟨2,0x70bf8413914cda4017eefc,0x1000100121100,[.raw 2 0x1fdf75f 32 0x12c0201fa3601af3501af32642f03281126461f01aa1d1e1a6419460d04d817]⟩,⟨2,0x47ff53f8bd2e623e6ae1de,0x100100111200,[.raw 2 0x37df57f 8 0x12b020131020604]⟩,⟨2,0x3450d1263d05ee933187ba,0x10010201110,[.raw 2 0x3df7f57 27 0x135022d2f052d052b012a322408200a1d0613141208110a0e5a17]⟩,⟨2,0x2fdab358c391296c7e6c50,0x101001011021,[.raw 2 0x377dd7d 33 0x1320219364b354b311930192d4b2c012a022901270126192501c8240a1d01961b]⟩,⟨2,0x2c915db51289a09d6b170,0x110110201100,[.raw 2 0x35d7f5f 8 0x13302012d020004]⟩,⟨2,0x1346744d31d4ba0336b706,0x1001001210011,[.raw 2 0x1f7ddf5 8 0x12d020004013302]⟩,⟨2,0x171918d280c83c1004c468,0x201001011011,[.raw 2 0x3f7dd75 10 0x132020136012c012506]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2916.length) := [(0x12ed217e08b1e4e1c529f0,6,42),(0x1d5b8aa98e4cbc220e568,13,22),(0x58f961d3982bee2f03db6c,13,33),(0x11f895cec7ceab0cfaae8,13,40),(0x14a9fcef6b845972944556,13,44),(0x7613a588b69f645209da66,13,49),(0x1a486e606e8f921cf8db0f2,13,50),(0xe4ae85f1ef27dd02682d68,13,52),(0x205b3820a289743c71354e,14,39),(0x1612273204b954508f438a,14,40),(0x10aed5b81e79cfc0528d50,16,33),(0x104bb8d9f8fbf395dc72620,16,44),(0xee7cf62d7ca41a66e0d0fe,16,49),(0x437943e01fe466c481631a,16,50),(0x24e57403ad0ec1eabf7fb62,17,44),(0x1685177f3db265489984030,17,45),(0xf7d20c3c717a113a735c4,18,18),(0x7b3bfe81047e97c415ab6,18,40),(0x5264b2b5677a6703b16dfc,18,44),(0xac1de0f79932de056aa94e,18,50),(0xd0e5cb67e4f3b9228b36ea,20,50),(0x84683d97221db048a3f4b8,20,53),(0x63fff9fac8d9f2e3f67882,20,54),(0x9f8e040722d9750f21190c,21,36),(0x3b2941e03a3b585a3092ca,21,53),(0x3a9594b210e5ae64389530,23,24),(0x457e20664ae9f84d1a2100,23,25),(0x2611245fb7392fb1d8ca48,23,27),(0xb9cf8801f62350bb5df744,23,29),(0x4454747d4f7fbffec197e8,23,47),(0x17fe0a136a5b4f84256ad0,23,48),(0x182248cf861a2130ac71dae,23,53),(0x7e22b75eb6aac3ed2a05e8,24,29),(0x895656ca26d69999aa34e,24,40),(0x1ef8beb02a943e89f1a2bbc,24,53),(0xf974f3989138d82a74be50,25,49),(0xd1fd812d57e1d634fdae90,26,36),(0xa1d2c511d4232a4c69d66,26,44),(0x3bef1f3deaf952728e8ed2c,27,36),(0xcab66d8d4861dccd81440,27,39),(0x11d095d74506063ba76e68,27,48),(0x41897f9bf5d640778dd85c,28,36),(0x23978fbce148ef5b716dfe,28,39),(0x126f682bd313512b244776,28,45),(0x92f0be0e6d0d348fa5ac4c,29,29),(0x11072d2b51882ae2fdd30e,29,40),(0x14d54a5992e1683bd2a974,29,43),(0x8fb1e3dbf8c9de33613098,29,50),(0xed99779165477f17b33084,30,36),(0x8c5efda039c75628804c66,30,49),(0x164b58178327f1d6767200,30,53),(0x282759e1ef36efe02d4944,31,31),(0xc522eff292569fb1c940,31,53),(0x86a944aea076bbbbed060,32,39),(0x345d4372ba16540d68a884,33,36),(0x177a6633c49980a5e00d1c,33,40),(0x92b42d4f71ff7e282e9f38,33,54),(0x3801e8bb97d5fd02f7116,34,38),(0x3603a67ac659e1f62015c2,36,38),(0x1e3c5cac3524a4985e67,38,40),(0x11081c2d64669dee796c,38,42),(0x11f076286687c7bca71b84,38,53),(0x92102fb8793ca1c6f2e0b,38,54),(0x22ad5dccf7498e0233ad9e,39,44),(0x31b8b4bcfed25e323dde8,39,47),(0xbd373104a2d1e9b34e3ea,39,49),(0x1135f64bda48530df7d8a,40,40),(0x3788abc460926d1cee1b6c,40,44),(0x51f91ca4ce7572b513465b,40,47),(0xae0f3cef535538e0c8798,40,49),(0x10f87ffde60dca1aaa258f,40,50),(0x2ab16fdec343bd85a2d09f,41,53),(0xe4248e091b307c77df955,41,54),(0x197830d32e5fd55dad1a4b,42,45),(0x34f389619c174de5b8f809,42,47),(0x1931b713d0454b0077995a,42,48),(0x1699b4442cb9b17d770e7b5,44,50),(0xaa2c3504b4fa05a6d41fcd,52,52)]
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
theorem conclusion : AffineWireTree.Solves t2916 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2916

namespace W113Vega13.C00.N2918
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2918
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2918.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x48115,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x2de98,0x1001102111000,[.raw 2 0x1f5f57f 8 0x136020304012e02]⟩,⟨2,48084,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020136020304]⟩,⟨2,0x255a8,0x1001010100120,[.raw 2 0x1f777df 10 0x1300201320224020a06]⟩,⟨2,28946,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1310201360133013206]⟩,⟨2,80237,0x1001001210011,[.raw 2 0x1f7ddf5 8 0x12d020004013302]⟩,⟨2,72709,0x101001011021,[.raw 2 0x377dd7d 25 0x132020536143405330f311430052f05253c240420061d2315]⟩,⟨2,37653,0x110210001111,[.raw 2 0x35f7f55 12 0x13301320131022408013602]⟩,⟨2,96126,0x1010010101120,[.raw 2 0x1df775f 23 0x134020536053514320a30052f052b1e24061d041b1e13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2918.length) := [(17474,0,0),(35275,0,1),(35047,0,2),(35588,0,3),(35194,0,4),(35217,0,5),(35100,0,6),(35295,0,7),(35425,0,8),(35378,0,9),(35240,0,10),(35251,0,11),(35070,0,12),(17413,1,1),(35442,1,2),(35065,1,3),(35255,1,4),(35550,1,5),(35461,1,6),(35242,1,7),(35250,1,8),(34973,1,9),(35347,1,10),(34904,1,11),(34991,1,12),(17350,2,2),(35666,2,3),(35089,2,4),(35197,2,5),(34815,2,6),(35382,2,7),(35248,2,8),(35830,2,9),(35171,2,10),(35470,2,11),(35441,2,12),(17294,3,3),(35188,3,4),(35299,3,5),(35564,3,6),(35143,3,7),(35066,3,8),(34787,3,9),(35234,3,10),(34931,3,11),(35104,3,12),(0x89f01,3,13),(0x8e018,3,29),(91432,3,40),(0x2a0a3,3,43),(0x139a27,3,45),(0xb84b5,3,52),(17340,4,4),(35274,4,5),(35134,4,6),(35293,4,7),(35332,4,8),(35602,4,9),(35276,4,10),(35435,4,11),(35260,4,12),(17566,5,5),(35231,5,6),(35331,5,7),(35288,5,8),(35230,5,9),(35071,5,10),(34956,5,11),(34980,5,12),(17576,6,6),(35465,6,7),(35473,6,8),(35566,6,9),(35166,6,10),(35101,6,11),(34996,6,12),(17633,7,7),(35332,7,8),(34994,7,9),(35187,7,10),(34792,7,11),(34821,7,12),(17658,8,8),(35039,8,9),(35181,8,10),(34796,8,11),(34852,8,12),(17192,9,9),(35210,9,10),(34865,9,11),(35084,9,12),(17598,10,10),(35301,10,11),(35280,10,12),(6579,10,40),(17928,11,11),(35933,11,12),(17965,12,12),(0x4dd3a,12,47),(0xe1d64,12,50),(0x42709,13,44),(0x1af04,13,50),(25244,15,47),(0x23c4d,18,47),(8750,20,47),(0x1afa9,20,51),(7679,21,47),(1539,22,40),(0x18a92,22,47),(0x4078a,22,48),(34949,23,47),(9594,24,34),(0x233e7,24,35),(0xca08d,24,36),(0x19c81,24,51),(0x80680,29,36),(1902,29,48),(0xda96f,31,36),(0x3930f,31,48),(0xdb794,32,36),(9230,32,40),(24158,32,44),(0x359a7,33,47),(0x5dd60,34,54),(0x1a174,35,39),(0x2eceab,35,48),(0x42c78,35,49),(0xeb916,35,53),(9410,35,54),(0x9ec04,36,46),(0x18cb4a,36,48),(0xc79c0,36,49),(0x185f6c,36,50),(0x48b1d,36,54),(4511,38,52),(2812,39,51),(23552,40,43),(69835,40,44),(62364,40,47),(18118,40,49),(86518,40,50),(94691,40,52),(40787,41,47),(7877,42,47),(0x13c027,43,44),(0x2865e,43,52),(0x116561,44,44),(0x704c6,44,45),(0x13760c,44,47),(0x29d92e,44,50),(0x33a925,44,52),(0xc289c,45,49),(0x88bcf,45,50),(0x82923,45,53),(0xa4346,45,54),(0xa7628,46,49),(0x74dae,46,50),(8071,47,49),(0x4b675,48,48),(0x46141,49,50),(0xafe85,49,52),(0xb1a12,50,50),(0x149bdf,50,52),(52630,51,51),(0x565e0,51,54),(0x63211,52,52),(0x5309f,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(57643,![1,1,-1,0,0,1,1,2,2,0,0,-4,-4]),(61,![5,11,-6,5,-2,13,15,19,19,3,-4,-40,-40]),(233,![15,-19,32,-30,14,4,20,-11,-11,-40,3,-15,-3]),(181,![11,-8,6,-21,-40,12,7,1,1,16,7,7,-1]),(14863,![2,4,1,-2,-1,-2,-1,0,-1,0,-2,0,0]),(883,![19,40,6,-16,-6,-23,-7,2,-10,0,-15,-4,2])]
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
theorem conclusion : AffineWireTree.Solves t2918 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2918

namespace W113Vega13.C00.N2919
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2919
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2919.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x46b11,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,52776,0x1201101110000,[.raw 2 0x1f5d5ff 13 0x135012d012b01250209013602]⟩,⟨2,0x24fd0,0x210010001111,[.raw 2 0x3df7f55 13 0x136020135012d012b01250209]⟩,⟨2,0x468c5,0x1001010100120,[.raw 2 0x1f777df 10 0x1300201320224020a06]⟩,⟨2,0x1e02f,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x1360135012d06013302]⟩,⟨2,9625,0x110101011021,[.raw 2 0x35ddd7d 10 0x1320224020a06013002]⟩,⟨2,4769,0x100100111200,[.raw 2 0x37df57f 8 0x12b020131020604]⟩,⟨2,57099,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013102]⟩,⟨2,18129,0x2101101010001,[.raw 2 0x375ddfd 6 0x13502013402]⟩,⟨2,4653,0x110110201100,[.raw 2 0x35d7f5f 8 0x13302012d020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2919.length) := [(10866,0,0),(22089,0,1),(22251,0,2),(22352,0,3),(22171,0,4),(22559,0,5),(22360,0,6),(21903,0,7),(21830,0,8),(21733,0,9),(21746,0,10),(22372,0,11),(21991,0,12),(10887,1,1),(22507,1,2),(22122,1,3),(22054,1,4),(22449,1,5),(21961,1,6),(21763,1,7),(22223,1,8),(21460,1,9),(21829,1,10),(22521,1,11),(22039,1,12),(10977,2,2),(22183,2,3),(22084,2,4),(21963,2,5),(22181,2,6),(22197,2,7),(21961,2,8),(22250,2,9),(22038,2,10),(21968,2,11),(21983,2,12),(10756,3,3),(22103,3,4),(21742,3,5),(22132,3,6),(21897,3,7),(22083,3,8),(22401,3,9),(22501,3,10),(22123,3,11),(22369,3,12),(0x62ee9,3,13),(0x31254,3,38),(11173,4,4),(21698,4,5),(21735,4,6),(22128,4,7),(22353,4,8),(22620,4,9),(22433,4,10),(21577,4,11),(22260,4,12),(11001,5,5),(22291,5,6),(22896,5,7),(21739,5,8),(22012,5,9),(22070,5,10),(22210,5,11),(22070,5,12),(11250,6,6),(22713,6,7),(21971,6,8),(21414,6,9),(21918,6,10),(22750,6,11),(21667,6,12),(11066,7,7),(21426,7,8),(21397,7,9),(21668,7,10),(22798,7,11),(21926,7,12),(0xc59c4,7,36),(11338,8,8),(23002,8,9),(22571,8,10),(21551,8,11),(22442,8,12),(11263,9,9),(22498,9,10),(21672,9,11),(22393,9,12),(11176,10,10),(21854,10,11),(22200,10,12),(11316,11,11),(21792,11,12),(11227,12,12),(0x5bf6d,13,44),(42064,15,44),(11831,21,39),(0x314e4,21,48),(0x53d23,22,47),(86089,22,53),(15073,23,29),(0x1952b,23,45),(0x33009,23,51),(0x1da0ff,24,36),(60800,24,45),(17340,24,52),(15146,27,36),(0xb0350,28,36),(33195,28,45),(0x32c66,28,47),(89174,28,48),(0x42312,29,36),(22898,29,39),(20977,29,40),(0x4e984,29,44),(0x61167,29,45),(15916,29,49),(0x2365a,29,53),(0x1b903,31,45),(0x10e4ff,32,36),(18125,32,40),(250,34,38),(0x26e3d,34,47),(62852,34,49),(77927,35,38),(35479,35,39),(0x313fea,35,48),(0x33f4c1,36,46),(0x13334c,36,47),(0x1ebbd5,36,49),(0xd1073,36,50),(0x156f4c,36,54),(1124,38,40),(20717,38,44),(8639,38,52),(9923,39,47),(11788,39,48),(7059,40,43),(24867,40,44),(21203,40,45),(27731,40,46),(73911,40,47),(93574,40,49),(62793,40,50),(4364,40,53),(8893,40,54),(9157,42,47),(16941,42,48),(0xe3060,43,44),(0x4a122,44,44),(0x1f331e,44,45),(0xf57f6,44,47),(0xc94e4,44,52),(0x123fb1,45,47),(0x18b239,45,49),(0x124e00,45,53),(0x81454,45,54),(0x38346,47,49),(0x2f6a4,49,50),(0x1af38a,49,54),(0x448b3,50,53),(0x1ac98,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(348,![9,-2,1,-8,-8,-6,-12,-24,-16,-16,2,31,40]),(16646,![2,-3,3,-4,-3,3,4,-1,-1,-1,1,-1,0]),(347,![28,37,-24,-25,-40,-24,6,20,28,28,12,-10,22]),(89,![10,-10,4,-11,2,21,-40,29,-6,-6,-15,-24,19]),(71211,![1,1,0,3,2,-3,-1,0,-2,-2,-1,1,4]),(985,![11,-13,12,-40,-2,-8,2,-22,-5,-6,14,21,20]),(6979,![2,1,0,-1,-2,2,3,4,-4,-4,-2,3,-2]),(88,![15,10,0,-10,-24,19,32,35,-36,-40,-24,35,-19]),(81,![30,40,-19,-23,-30,-32,6,32,7,29,14,-15,11]),(1022,![25,-27,11,1,-8,-1,-40,31,26,-23,1,-1,0])]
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
theorem conclusion : AffineWireTree.Solves t2919 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2919

namespace W113Vega13.C00.N2922
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2922
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2922.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x1291b12e85e07002e8b70c,0x100100121100,[.raw 2 0x37df75f 8 0x12b020135020704]⟩,⟨2,0x35b20372027f4ec3175c4e,0x100100111200,[.raw 2 0x37df57f 8 0x12b020131020604]⟩,⟨2,0x669269cf96acae917d8706,0x1000100111200,[.raw 2 0x1fdf57f 30 0x12c020a3605340a3337323c313730732e0226021d141c121b040e01aa19]⟩,⟨2,0x14f899e9eb46d3b11f86b0,0x102101010001,[.raw 2 0x37dddfd 12 0x1340201330131012d020308]⟩,⟨2,0xfa9b85bb0384f99cc2e02,0x101201010001,[.raw 2 0x377ddfd 14 0x1340201330131012d022402030a]⟩,⟨2,0x7433691cbb0a2e4f090c2,0x1010110100120,[.raw 2 0x1dd77df 12 0x13501330130022408013202]⟩,⟨2,0x115e3654cda2518752cb4a,0x101001011021,[.raw 2 0x377dd7d 12 0x13202013501330130022408]⟩,⟨2,0x1c1481ab4448232a2e4070,0x1002010100110,[.raw 2 0x1ff77d7 12 0x13002013501340133020308]⟩,⟨2,0x13e128a9b76ee2395de724,0x1001010200110,[.raw 2 0x1f77fd7 16 0x130020135013401330224022302030c]⟩,⟨2,0x293b65e76adc0f9dfdd42a,0x1001010100120,[.raw 2 0x1f777df 12 0x13002013501330132022408]⟩,⟨2,0xb60d43e7d55f9675e0e22,0x110101211001,[.raw 2 0x35ddd7d 16 0x135013401330224022302030c013002]⟩,⟨2,0x19e33105983842e6f8e270,0x1001001210011,[.raw 2 0x1f7ddf5 8 0x12d020004013302]⟩,⟨2,0xe0a77ea87e9095598e3c8,0x110101011201,[.raw 2 0x35ddd7d 16 0x13501340133012e012c02030c013002]⟩,⟨2,0x861dd7c94c2e4a4566796,0x1102111000,[.raw 2 0x3f5f57f 8 0x13602012e020c04]⟩,⟨2,0x29ccff6844a6dc284ed23e,0x1001102111000,[.raw 2 0x1f5f57f 8 0x136020c04012e02]⟩,⟨2,0x1bd930867801c18caff834,0x2101111000,[.raw 2 0x3fdd57f 8 0x136020131020b04]⟩,⟨2,0xc602f19fc495ab028201e,0x1201111000,[.raw 2 0x3f7d57f 10 0x1360201310224020b06]⟩,⟨2,0x1017568f728b6a5b034880,0x120110101100,[.raw 2 0x37d775f 6 0x13302013502]⟩,⟨2,0x1510bdf0ff4b41c3014f4a,0x1110210000111,[.raw 2 0x15f7fd5 10 0x1310224020b06013602]⟩,⟨2,0x946c140c0c0aa9ddfd34,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020136020c04]⟩,⟨2,0xfe658fe5bf0ba235b307a,0x1110010200111,[.raw 2 0x15f7fd5 10 0x12e0222020c06013602]⟩,⟨2,0x1b42ce47b3eafe8f7057c0,0x1021001010011,[.raw 2 0x1f7ddf5 6 0x13502013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2922.length) := [(0x1383968a9bd5eae7107eac0,3,13),(0xb31d3409df5777270f7b50,3,15),(0x3a2bd10fe32ac686270848,3,16),(0x81fd582e82f1062c9cb40,4,40),(0x19ff095cd634d660b1c88c,13,13),(0x10d77d7b4e8aff510bfb71e,13,50),(0x51c79f29b1853859e5605a,14,45),(0x6dd333e10a4f36f293ec,15,40),(0x1462516a200c10311b0d164,15,44),(0x284cb11bd17006bb41bd20,16,50),(0xfc2bd1c93720d42cf139e,16,53),(0x26f0de81b084dae044da78,17,47),(0xa5ae4227ef029b00201fc,18,44),(0x12f448d883a7da77b5630,18,47),(0x3a79aa438980b62f09317a,18,50),(0x91ead930433fbbc0c75e54,18,53),(0x29afdc6517b52d67afc680,19,47),(0x4e513fbb6bd151296a24ec,20,47),(0xb4255ac040bddd38b6090,22,22),(0xffb4b289b6eaebc8a32d6,22,49),(0x4d3e43961068e1f24ee460,23,47),(0x164badaabbee939af794e00,24,35),(0x1bb2f2c20bec283398dad6c,24,36),(0x44e311b22d72518586cfec,24,45),(0x560cfdc2cd72ea6f218aa0,25,36),(0x629027497500a3df161ab4,25,44),(0x354a0e78fbe54c95f2c852,25,49),(0x311d1bf4897a8002d16840,25,53),(0xaa030b8110182630e0cfc8,26,36),(0x3a6c2b29f1fabb4f156074,26,44),(0x1cc2fd96ebbf7d1558ca8a,26,47),(0x24fdc512b6d48cab28ec46,26,50),(0x1e944ae5a9c2afb1843af4,27,36),(0x60f0be5daa641765be6060,29,36),(0x165859c57989949d4291a,29,52),(0x119b6aee7215c1e5a51470,30,54),(0x197cc3c1b8eb371c44c948,31,31),(0x3af33b6fbc60d46603e1da,32,52),(0x1b588a1216c7e622668da88,33,36),(0x110b998cbf909211072672,35,42),(0x19c453f422bdaab7bc19f44,35,44),(0x1d46ca6bdb76ee28f8b568e,35,49),(0x202c59334ca6ef4955d168,36,38),(0x167aac905536868bf5faf8,36,41),(0x46a0d839fc18582c1ff16,39,48),(0x9c55fc3a140d916713e69,39,49),(0xabc775a43bc18a3257265,39,54),(0x150697fbc0e6421c05ad5a,40,43),(0xc68d56f4802cb39bc9209,40,46),(0x169b1d75e8796a5fdd9f74,40,47),(0x7a8daa1afc142254b8c0d,40,50),(0x16d947a39d080ae64638a5,40,51),(0x1e777d7ae22c8972a06e9d,40,53),(0x750bef1367bb25980d716,41,54),(0x17328e5b4695c11d782d24,42,46),(0x65cbd9af3a44f25cb195a,42,48),(0x29033f427254838603b71,42,52),(0x2da12094e99d8f523a14e7,43,43),(0x8727e8433c764656533b38,43,44),(0x124e46e4c03d2fd0e67736f,44,45),(0x374c0cef7262f82b9522183,44,50),(0x126561e8642ec864fdb31d,45,48),(0x132043851d486582b74a221,45,49),(0x57b2a2a6eb173a72f56db7,45,52),(0xd46ebbc4795de35a7ef323,46,52),(0xa93ff72e2b7f03a19cf2e9,50,50),(0x1ba642fc8cace02b1f9bb8,51,51),(0xf960f0660d224a05553d7e,51,54),(0x9b8a8e201a5771dd0de14e,52,52),(0x2670edcea1bc316a910a5b7,54,54)]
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
theorem conclusion : AffineWireTree.Solves t2922 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2922

namespace W113Vega13.C00.N2923
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2923
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2923.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,69563,0x100100111200,[.raw 2 0x37df57f 8 0x12b020131020604]⟩,⟨2,0x1fd7c,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,20748,0x101001011021,[.raw 2 0x377dd7d 12 0x13202013501330130022408]⟩,⟨2,43835,0x112101010001,[.raw 2 0x35dddfd 12 0x13501340133060130020304]⟩,⟨2,54013,0x110101011201,[.raw 2 0x35ddd7d 23 0x53605350a340531052f052c0620041f14030f13013002]⟩,⟨2,22388,0x110101211001,[.raw 2 0x35ddd7d 16 0x135013401330224022302030c013002]⟩,⟨2,70799,0x1001010100120,[.raw 2 0x1f777df 12 0x13002013501330132022408]⟩,⟨2,0x1a43a,0x1002010100110,[.raw 2 0x1ff77d7 12 0x13002013501340133020308]⟩,⟨2,30387,0x1002010101110,[.raw 2 0x1ff7757 12 0x13002030401350134013306]⟩,⟨2,54222,0x1001100110200,[.raw 2 0x1f5f5ff 16 0x135013401330130012c0a012e020304]⟩,⟨2,7403,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x1d2fe,0x1210010000111,[.raw 2 0x1df7fd5 12 0x1360201340133012d020308]⟩,⟨2,61695,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0x27ab1,0x1201001010011,[.raw 2 0x1f7ddf5 15 0x13601340132012d020c020b013302]⟩,⟨2,11644,0x210110101100,[.raw 2 0x3dd775f 15 0x13302013601340132012d020c020b]⟩,⟨2,33267,0x110110201100,[.raw 2 0x35d7f5f 8 0x13302012d020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2923.length) := [(3539,0,0),(8222,0,1),(8813,0,2),(7483,0,3),(7116,0,4),(8039,0,5),(7872,0,6),(7825,0,7),(7554,0,8),(7985,0,9),(8030,0,10),(8453,0,11),(7171,0,12),(3617,1,1),(7125,1,2),(8041,1,3),(8644,1,4),(7927,1,5),(7920,1,6),(7669,1,7),(8278,1,8),(7961,1,9),(7782,1,10),(7713,1,11),(7873,1,12),(3447,2,2),(7588,2,3),(8763,2,4),(7845,2,5),(8253,2,6),(7852,2,7),(8146,2,8),(7672,2,9),(7955,2,10),(7736,2,11),(7694,2,12),(4471,3,3),(8055,3,4),(7953,3,5),(7391,3,6),(0x98260,3,7),(8322,3,8),(8292,3,9),(7653,3,10),(7078,3,11),(8688,3,12),(0x9c592,3,13),(0x32cb2e,3,43),(0x86c78,3,46),(0xbf0dc,3,47),(3410,4,4),(8051,4,5),(7672,4,6),(8247,4,7),(7578,4,8),(8081,4,9),(8026,4,10),(7779,4,11),(8017,4,12),(3836,5,5),(7777,5,6),(7706,5,7),(7839,5,8),(7754,5,9),(7676,5,10),(7969,5,11),(8161,5,12),(4027,6,6),(7721,6,7),(7624,6,8),(7680,6,9),(7924,6,10),(8469,6,11),(7489,6,12),(0x775e9,6,34),(0x21f764,6,35),(0x6bcfa,6,50),(3732,7,7),(7970,7,8),(7851,7,9),(7597,7,10),(8138,7,11),(7862,7,12),(0xc3e0a,7,44),(0xb0008,7,52),(0x5edc4,7,54),(3913,8,8),(7974,8,9),(7776,8,10),(7695,8,11),(8344,8,12),(3982,9,9),(7714,9,10),(7521,9,11),(8472,9,12),(3869,10,10),(8277,10,11),(7787,10,12),(0xa8cd1,10,44),(0x21063a,10,52),(4067,11,11),(7254,11,12),(4003,12,12),(0x130409,12,50),(0x5926f,13,44),(40624,13,54),(0x32286,14,47),(49200,14,50),(0x3dbef,15,44),(0x2294a,22,45),(0x353c0,22,46),(0x9e4e7,29,36),(20679,29,40),(0x2deef,29,52),(0x3ebdb,31,35),(0x818ef,31,36),(0x1b346,31,54),(0x5bb2d,32,35),(0x72f5b,32,36),(8800,34,39),(25818,34,40),(23875,35,38),(19946,35,39),(0x1913b,36,38),(12929,36,39),(0x10ab12,36,43),(0x17864e,36,44),(0x254e75,36,46),(0x1905a8,36,49),(0xf6c8f,36,50),(0x103102,36,52),(0x20142,36,54),(12018,39,45),(45881,39,46),(37945,39,49),(7986,39,50),(36462,39,53),(41516,40,46),(22331,40,47),(2097,40,49),(33543,40,50),(45569,40,51),(60175,40,53),(0x197b9f,44,45),(0x1434e4,44,47),(0x8fe52,44,51),(0x573b2,45,48),(0x1238f2,45,49),(0x1de2ff,45,52),(0x59e61,46,52),(0x4abc0,46,54),(0x9340f,47,47),(75233,47,52),(0x8d923,47,54),(33795,48,48),(0x21b1c,49,50),(0xba066,49,54),(0x87ecf,50,52),(0xe6147,50,53),(0x4a32b,51,52),(0x81157,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1296,![21,14,11,0,2,-27,-9,-12,-19,-18,-18,16,40]),(1714,![27,17,-10,-4,-23,7,15,40,-10,-10,22,-28,16]),(1678,![17,-5,9,-40,-5,-3,19,-1,-16,-17,8,27,-30]),(707,![35,-29,-40,-4,40,-5,8,-7,15,-6,-1,-8,4])]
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
theorem conclusion : AffineWireTree.Solves t2923 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2923

namespace W113Vega13.C00.N2925
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2925
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2925.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,68447,0x1210110101100,[.raw 2 0x1dd775f 8 0x133020c04013602]⟩,⟨2,0x1e38a,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020136020a020706]⟩,⟨2,78617,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x18ca3,0x1002010100110,[.raw 2 0x1ff77d7 10 0x130020134020a020306]⟩,⟨2,53399,0x1002010101110,[.raw 2 0x1ff7757 10 0x1300203040134020a04]⟩,⟨2,46835,0x1001010100120,[.raw 2 0x1f777df 10 0x1300201320224020a06]⟩,⟨2,32504,0x1001010101120,[.raw 2 0x1f7775f 12 0x13002030401360224020a06]⟩,⟨2,77403,0x110101010021,[.raw 2 0x35dddfd 12 0x1360224020a060130020304]⟩,⟨2,16355,0x101001010021,[.raw 2 0x377ddfd 14 0x1360201330131012d022402030a]⟩,⟨2,0x1ae2a,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x136020c04013302]⟩,⟨2,11957,0x1000110121100,[.raw 2 0x1fd775f 10 0x12c0207040136020a04]⟩,⟨2,0x1b792,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,13434,0x100100111200,[.raw 2 0x37df57f 8 0x12b020131020604]⟩,⟨2,26769,0x110101010201,[.raw 2 0x35dddfd 14 0x134012e012c020a080130020304]⟩,⟨2,3892,0x100101110200,[.raw 2 0x37dd5ff 29 0x13505340330012f052e032d032c022b01250424022008170131020304]⟩,⟨2,27932,0x102101110000,[.raw 2 0x37dd5ff 12 0x1340133012d060131020304]⟩,⟨2,38171,0x100101111200,[.raw 2 0x37dd57f 19 0x5360535052c0420021f021902110f0f013102]⟩,⟨2,56307,0x102101111000,[.raw 2 0x37dd57f 12 0x1340133012d020308013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2925.length) := [(5184,0,0),(11291,0,1),(11889,0,2),(11334,0,3),(10864,0,4),(12188,0,5),(11462,0,6),(11183,0,7),(11308,0,8),(11413,0,9),(11833,0,10),(10724,0,11),(11063,0,12),(5880,1,1),(11058,1,2),(11331,1,3),(11391,1,4),(10975,1,5),(11415,1,6),(11114,1,7),(11507,1,8),(11632,1,9),(11304,1,10),(11365,1,11),(11118,1,12),(5697,2,2),(11255,2,3),(11007,2,4),(11769,2,5),(11223,2,6),(12066,2,7),(10803,2,8),(11154,2,9),(11610,2,10),(10955,2,11),(11342,2,12),(5644,3,3),(11328,3,4),(11305,3,5),(11330,3,6),(11302,3,7),(11382,3,8),(11350,3,9),(11333,3,10),(11352,3,11),(0xe15b4,3,12),(0x8c460,3,15),(0x2c4b8,3,16),(0x4b74c,3,22),(0x3fa45,3,33),(0x234924,3,36),(0x10e9cd,3,44),(0xc7597,3,47),(5848,4,4),(10862,4,5),(11108,4,6),(10805,4,7),(11948,4,8),(11899,4,9),(11025,4,10),(11606,4,11),(11107,4,12),(5941,5,5),(11174,5,6),(12261,5,7),(10378,5,8),(10497,5,9),(11507,5,10),(11118,5,11),(11893,5,12),(5407,6,6),(11761,6,7),(11193,6,8),(11794,6,9),(11395,6,10),(11188,6,11),(11643,6,12),(0x4e6894,6,35),(5799,7,7),(10744,7,8),(10507,7,9),(11796,7,10),(10843,7,11),(11382,7,12),(0x623934,7,36),(38392,7,40),(0x81c5e,7,52),(5980,8,8),(11526,8,9),(10743,8,10),(12023,8,11),(11662,8,12),(5528,9,9),(10756,9,10),(12140,9,11),(11321,9,12),(5737,10,10),(11281,10,11),(11840,10,12),(0x25438d,10,36),(0x34c91,10,40),(0x1faade,10,52),(5606,11,11),(10707,11,12),(5159,12,12),(0x76477,12,44),(0x42e05,12,46),(0x65686,12,49),(0x21084,13,44),(14518,13,52),(0x49f27,15,44),(0x19541,16,44),(0x18fe7,18,46),(87283,20,53),(2016,22,38),(0x19558,22,46),(0x52387,22,53),(87837,23,53),(13115,24,36),(8083,24,40),(67879,24,45),(38204,26,44),(32968,28,53),(0x2203e,29,36),(88146,29,45),(0x6fe96,31,36),(0x1fad47,32,36),(0x5ae1c,32,53),(11618,35,38),(5943,35,39),(0x165aec,35,44),(0x31437d,35,49),(0x135d25,36,47),(0x1fcd88,36,49),(0x3c6020,36,52),(6615,39,46),(8748,39,47),(3816,39,49),(46161,40,45),(22537,40,47),(71239,40,50),(20755,40,51),(42945,40,54),(0x1f57b,44,44),(0x100f45,44,45),(0xce242,44,48),(0x37489,44,49),(0x676db,44,50),(0xafb01,45,49),(0x950b7,45,51),(0xbf35d,45,52),(65446,45,53),(0x18af6,47,53),(0x4d6d5,49,49),(0x4a2ab,50,54),(0x39430,52,54),(0x50c36,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(224,![10,-12,24,0,-15,30,15,14,-40,-23,7,-4,5]),(324,![40,-3,-14,0,11,-16,8,8,-4,-14,-5,10,-15]),(216,![19,0,-8,0,-15,-5,-40,40,-1,15,7,-15,25]),(3848,![1,40,1,0,-20,-19,20,3,-11,8,15,0,2]),(842,![21,4,10,0,5,-14,6,-1,-28,-28,-19,29,40]),(2291,![14,-5,10,0,-24,19,-21,40,-10,-10,20,-26,18])]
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
theorem conclusion : AffineWireTree.Solves t2925 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2925

namespace W113Vega13.C00.N2926
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2926
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2926.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x186be63d05dcd7efbbc,0x1002010100110,[.raw 2 0x1ff77d7 12 0x13002013601340132020a08]⟩,⟨2,0x116cf800e9fcd93de46,0x1001010100120,[.raw 2 0x1f777df 10 0x1300201320224020a06]⟩,⟨2,0xaf987d5134c2039702,0x1002010101110,[.raw 2 0x1ff7757 12 0x13601320130060134020a04]⟩,⟨2,0x21d57881f9a186fd4e,0x1001001210011,[.raw 2 0x1f7ddf5 8 0x12d020004013302]⟩,⟨2,0x26c23ecafdab15ff32e,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x1e17743926602a7d35a,0x101201010011,[.raw 2 0x377ddf5 29 0x5352834283228303c240421061f161d021906180813020d6919013602]⟩,⟨2,0x5a5c6f2f7304c06cd8,0x1001102110000,[.raw 2 0x1f5f5ff 14 0x1360134012d0601360132012e06]⟩,⟨2,0x10c78b5a4b4c7844dc2,0x1001102111000,[.raw 2 0x1f5f57f 12 0x23601340132012d08012e02]⟩,⟨2,0x42ec8b8e254670a3c8,0x1001201110000,[.raw 2 0x1f7d5ff 16 0x1360134012d06013301320131022408]⟩,⟨2,0xdd2e3dd6fbda2add6,0x110012000111,[.raw 2 0x35f7fd5 12 0x12e02023601340132012d08]⟩,⟨2,0x6b4127b9d5e4e163fe,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0x5396583ef96b82b58c,0x110101011201,[.raw 2 0x35ddd7d 16 0x13601340132012e012c020a0c013002]⟩,⟨2,0x683441641d427e2d30,0x100100111200,[.raw 2 0x37df57f 8 0x12b020131020604]⟩,⟨2,0x4a2660286e134e49f2,0x110101010201,[.raw 2 0x35dddfd 16 0x134012e012c020a0801360132013006]⟩,⟨2,0x33cbba49a1b122c468,0x110101211001,[.raw 2 0x35ddd7d 16 0x1360134013202240223020a0c013002]⟩,⟨2,0xc4646af1b3a2050e2,0x110210001111,[.raw 2 0x35f7f55 16 0x1330132013102240801360134012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2926.length) := [(0x16426eade7c3282f01a,10,40),(0x8f063d786916d153128,12,13),(0xadbe1189642ed8850,13,40),(0xa1f87704694c1ed1df0,13,44),(0x5e58882b166ded70860,13,50),(0x83e06a2c62246dbc888,14,35),(0x2eaed149cc08e0d6936,14,46),(0x949d9bbbd5cfc76ec,15,40),(0x452b2c1cc53730c694,15,53),(0x36afa56ba63c6a912,16,50),(0x5df81beb163b51250bc,17,35),(0xdc7d16654b56913ae4,18,35),(0x1260607e7bbf3f452a6,18,50),(0xc53007e491e0af39cc,19,47),(0x262af8a1add8a9e97da,20,45),(0x1d87e4f35d793c19d8,20,50),(0x139d70aac18c3560802,21,45),(0xd5d6dc3efdd2e3dc10,21,53),(0x237e091ce87b62e07a8,22,45),(0x5c2168ca6585dd3c18,22,53),(0x297a221504de08df5a,22,54),(0x16b097e63880ad8d2ba,23,47),(0x38fa8e40224104ec7c,23,50),(0xdc7d16654b56913ae4,24,35),(0x44cff783ce96bcddd04,24,36),(0x165bb7fed64180722c0,24,45),(0x13d466aa1353c0be288,24,50),(0x388bd80e93a2944b274,24,53),(0x571705fc2223563e60,25,29),(0x3f9ef554e69e334584,25,31),(0x2c9d82d9e5b5299efc6,25,52),(0x1856c8702ffa2ace652,26,47),(0x44d189842c8d97d140,26,53),(0x25d91edd07c46396972,28,45),(0x13fa3e8a89663fe2ea4,28,47),(0x18c8863700cc34962b8,29,31),(0x60852832948727f1184,29,52),(0x1fecb7f76aa69c55532,30,52),(0x1a77a46964e88d76974,31,31),(0x357045e1852a77e5562,31,47),(0x76449f542000ea1b0bc,32,36),(0x255dd2e3c97cdf5ffa,32,40),(0x11308465e2c810f42e,32,45),(0x9686c5226d22967c6c,32,53),(0x28f78df6ed319c64694,32,54),(0x83c57aeb147ce49d1c8,33,36),(0x28de963920988df2b94,33,47),(0x622df284bc6201c11e8,33,50),(0xecba69ee5209486272,33,53),(0x172ac644daed3b0791f8,35,44),(0x4ae8add8d378c7ff3ac,35,49),(0xd03b852e0434a219862,35,52),(0x12d3d82a9cf0cb81aaa,36,38),(0x4d2be1ae27f3cbe3f4,36,44),(0x1fabbb30059598778c8,36,46),(0x556668f27f92bfc655,38,45),(0xb4f7ca9c8d782c5b81,38,54),(0x1f3c332624387736d7,39,49),(0x9316eaeee5e3ff1fd4,39,50),(0xb312756256ea106b,40,40),(0xeb73d822bd9408514,40,43),(0x80ea887ffb796e9b3f,40,47),(0x863b4c513dff505798,40,50),(0x6bd420f150ca3e383,40,51),(0x1a2cedcd1585e3fc78,41,47),(0x493789eb2ef66bd283,42,46),(0xcd3dac342456b4daf,42,53),(0x238580dd503b195090f,43,47),(0x1455c4448571c7dc5e20,44,44),(0x34657776e4f68e5d7b3,44,46),(0xc064a3ec4edc55d8352,44,50),(0x555f9559900b3584dbd,44,53),(0x434420814ce83d83324,45,49),(0x6e2269fca1bb36fe3dc,45,52),(0x2cc3b72015f0b7bce0,46,49),(0x116ba0aaad445ee93c3,47,47)]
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
theorem conclusion : AffineWireTree.Solves t2926 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2926

namespace W113Vega13.C00.N2932
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2932
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2932.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x29519,0x1001010121001,[.raw 2 0x1f7777d 23 0x12f0203040a360533052d052c02210420021d020e0f11]⟩,⟨2,10864,0x1001020111001,[.raw 2 0x1f7f57d 10 0x12f0203040136020604]⟩,⟨2,61810,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x12f0201360206020306]⟩,⟨2,0x24e34,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x5aac4,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012b020604]⟩,⟨2,0x3984d,0x110120001110,[.raw 2 0x35dff57 10 0x136020304012f020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2932.length) := [(3446,0,0),(8087,0,1),(7516,0,2),(7137,0,3),(7138,0,4),(7488,0,5),(7891,0,6),(7174,0,7),(6918,0,8),(7128,0,9),(7554,0,10),(7642,0,11),(7330,0,12),(0x2636a2,0,52),(2937,1,1),(8073,1,2),(7578,1,3),(6941,1,4),(6793,1,5),(6256,1,6),(8145,1,7),(8897,1,8),(6987,1,9),(7595,1,10),(8209,1,11),(6273,1,12),(3463,2,2),(7426,2,3),(8016,2,4),(7434,2,5),(7720,2,6),(6780,2,7),(6547,2,8),(8092,2,9),(6688,2,10),(6535,2,11),(8477,2,12),(0x24f2fa,2,45),(3495,3,3),(7107,3,4),(7475,3,5),(7388,3,6),(7570,3,7),(7320,3,8),(7563,3,9),(7401,3,10),(7288,3,11),(7389,3,12),(0x56336,3,18),(0x3b563,3,29),(43356,3,32),(0x4c8492,3,35),(0x2b29e,3,40),(0x226435,3,44),(0x1a864a,3,45),(0x39a37e,3,50),(0x5af964,3,52),(3267,4,4),(7217,4,5),(7098,4,6),(7972,4,7),(8209,4,8),(6741,4,9),(8016,4,10),(8390,4,11),(6252,4,12),(3689,5,5),(7045,5,6),(7774,5,7),(7912,5,8),(7192,5,9),(7670,5,10),(7529,5,11),(6939,5,12),(3254,6,6),(8064,6,7),(8505,6,8),(7182,6,9),(7577,6,10),(7751,6,11),(6562,6,12),(0xe3b81,6,45),(3380,7,7),(6346,7,8),(7497,7,9),(7236,7,10),(6723,7,11),(8153,7,12),(2812,8,8),(7961,8,9),(6807,8,10),(6307,8,11),(8868,8,12),(3386,9,9),(7677,9,10),(8513,9,11),(6755,9,12),(0x15633e,9,55),(3621,10,10),(6432,10,11),(7868,10,12),(2948,11,11),(8855,11,12),(3060,12,12),(46440,14,29),(0x23553,14,34),(0x5c391,17,45),(0x31ad6,18,29),(94382,18,45),(40193,18,46),(17898,18,51),(0x1e9fe,18,52),(0xa8b92,18,54),(0x307db,18,55),(0x2b07a,19,55),(72621,22,29),(4179,26,55),(18115,27,55),(71698,28,45),(44001,28,51),(0x245c4,28,54),(0x3f3a4,28,55),(0x4c5c8,29,29),(74883,29,31),(0xffeb7,29,35),(8846,29,39),(0x7040b,29,43),(0xc7d7b,29,48),(0xcbbd9,29,54),(0x6dd64,29,55),(32933,31,39),(0x59e41,31,44),(21238,31,52),(0x1075b5,31,55),(10180,32,35),(0x13de25,32,36),(0x7f9cf,32,43),(0x1fa9c,32,45),(0x8ac85,33,55),(33847,34,38),(0x73af8,34,46),(0xf8850,34,49),(0x55494,34,51),(19187,35,38),(0x16c629,35,45),(0x143710,35,53),(0x1af36b,35,54),(0xe3d50,36,49),(0x159db0,36,52),(75705,39,43),(29561,39,46),(12379,39,47),(56525,39,48),(20277,39,51),(26694,40,43),(44493,40,46),(22166,40,48),(0xf5c46,43,44),(0xdf93b,43,45),(0xd1806,43,52),(0x194783,43,54),(0x18e621,43,55),(0x8adba,44,45),(0x2d6b9,44,46),(0xe87ac,44,54),(0x18e8b8,45,47),(0x17c3da,46,55),(0x236fc0,47,49),(87598,47,52),(0x27bb6,48,50),(0x1761a8,48,52),(0x31efca,48,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(3102,![29,-21,-17,40,34,-5,-2,-19,1,-3,-9,-8,14]),(961,![0,14,36,0,-16,-29,-8,-22,10,27,-40,30,26]),(1399,![34,-26,-15,-7,17,-11,-31,20,23,37,-19,-40,9]),(802,![7,-35,23,2,-22,-12,-24,22,40,-19,15,33,-37])]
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
theorem conclusion : AffineWireTree.Solves t2932 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2932

namespace W113Vega13.C00.N2934
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2934
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2934.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x134e9d263dbd9f6892892,0x210010000111,[.raw 2 0x3df7fd5 10 0x138020137020c020306]⟩,⟨2,0x7dc4ede62c0443991030,0x210010001111,[.raw 2 0x3df7f55 10 0x1380203040137020c04]⟩,⟨2,0x19fde7c4d0e239ee9f3f4,0x1210010001111,[.raw 2 0x1df7f55 10 0x138020c020306013702]⟩,⟨2,0xbd70679c276c147b0ea6,0x1012010000111,[.raw 2 0x1df7fd5 8 0x131020137020304]⟩,⟨2,0x105637fc102f9bec104b6,0x110010000211,[.raw 2 0x35f7ff5 10 0x13802012c0209020606]⟩,⟨2,0x1de9b774019ae074c28f2,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012b020604]⟩,⟨2,0x252aefaf0f03eb69a00ae,0x1010010200110,[.raw 2 0x1df7fd7 16 0x1380132012d02030801370203020006]⟩,⟨2,0xa4e1728d20c98b0e8106,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x1370131012c06012e020304]⟩,⟨2,0x5d7597ade6f5fc2cf1ea,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x1bdab17df78bad955eef2,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x12f0201360206020306]⟩,⟨2,0x1be100a9f8bc4ff3a27ac,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x1e16cef511d093a922ce6,0x1000100121100,[.raw 2 0x1fdf75f 39 0x12c0207cf3801af35193404f13302f72d072806271126141e01aa1d01a01c0a1608fe0306b91b]⟩,⟨2,0x1b9b4ca63b2d2496a812a,0x1001121110000,[.raw 2 0x1f5d5ff 14 0x137013301320203080138020304]⟩,⟨2,0x172459b4f1abde1c66896,0x1201101110000,[.raw 2 0x1f5d5ff 10 0x137020c040138020304]⟩,⟨2,0xc837a8584f6385d8aaca,0x1201101111000,[.raw 2 0x1f5d57f 10 0x137020c020306013802]⟩,⟨2,0xdd5352881fc260c1211a,0x110120001110,[.raw 2 0x35dff57 10 0x136020304012f020604]⟩,⟨2,0x279a4d01cc457af898018,0x110101020110,[.raw 2 0x35ddfd7 23 0xa360533052d052c02210420021d020e0f11012f020304]⟩,⟨2,0x990695ed2e477c9fa028,0x1010120101100,[.raw 2 0x1ddf75f 14 0x132020304013801370133020308]⟩,⟨2,0x9b1c5adf8447bba874b4,0x101021010011,[.raw 2 0x377ddf5 14 0x138013701330203080132020304]⟩,⟨2,0x721352f78a8929c17b6a,0x101021011011,[.raw 2 0x377dd75 12 0x13801370133040308013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2934.length) := [(0x4ff91c9ca06a457eb9ca0,3,21),(0x6ea897892acede462be34,3,32),(0x25f82f5a5aa5bbc9763ae,3,38),(0x2cb02179f69af16225fb4,3,40),(0x28c8b6f1990137c0bb194,3,41),(0x8b4ea2a6ae522e061a9c,3,42),(0x4849c6dd274e2d5965e3c,13,44),(0x28152a66609383ac4488a,13,45),(0x5a95e4abb4d086370aac8,13,49),(0xa1bc49d86f34d2b888284,13,56),(0x1ca5a7da475ce6fbb91c,14,18),(0x6f5a86f72c34c90a09e8,15,45),(0x56b06f732dca380792a24,16,44),(0x127bc54656da98eb6273f8,16,56),(0xd8019b432c945a2c3d4,17,39),(0x82d3316f2a71fa215cbe4,17,44),(0x13318d03778612dcc9b8c,18,18),(0xad588fb64220f6bf87702,18,52),(0x177b2a615b46149e0c87e,18,56),(0x22ba42217d9a8314d4dc4,19,45),(0x2b1b4c926228aec88abc,20,22),(0x19a8a6d2c7a7b82002a2,20,45),(0x3555c5d9572ab23c81200,20,53),(0x1b6220fa8bec16813d59c,21,29),(0x6402d408f45c9e2a8d7ae,21,54),(0x848c48fadfaa7d09f88,22,40),(0x157094499d289dff68b8e,22,45),(0x3681e208beb7c60ee3e84,22,49),(0x56bcbdbe0b475a89ba886,22,50),(0x11a7f58ba169cd969b4e8,22,51),(0x9bc2cc0fb44fd3bfceb4,22,54),(0x2d8d7b73d4ce7acc4058,23,23),(0x249f2d9db92668feb634,23,40),(0x30cfbe7753d74a7322e74,24,56),(0x10431d3938f3e4e9e5796,25,49),(0xb5095d292048e02bf816,25,51),(0x88fd47d53b08838471f36,26,44),(0x60675f3963b3cf44e593a,26,45),(0x599a9f2046b9ceaeff4,27,39),(0x2a945ec635b4be4a34cac,28,29),(0x3aa42138eb47ad0b8efa,28,40),(0x3f2dd58a9fa2f217fa60e,28,50),(0x4126eb94e2b232b312102,28,54),(0x3f64b18ffeef547b303c4,29,32),(0xb689bded5f346aeef44,29,40),(0x56f0824310d584b6b3dc,29,42),(0x9b91ec8c57403ffc42cf0,29,53),(0xd5e9ccdaf9365e527182,30,44),(0x27390741eb346ee626610,31,31),(0x13aaedcf31b2a2acccfa,31,39),(0x412fe117bc3e09c858be,31,40),(0x41a62e69995b7dff68384,31,50),(0x8723c5cabdf8ad1f93fc,32,39),(0x9ab73c73d15d0a2ad5e52,32,44),(0x45131faeab35a414509d2,32,54),(0x990cbf5f5c15890be6526,33,45),(0x99ac2549a0708d29330be,33,54),(0x17fe13ae17124d2179080,38,45),(0x6833b00bc9a5ff58cb,39,39),(0x149fe1a70922a555be1d7,39,48),(0x7ad1e1e1906018e3ce75,39,49),(0x44f7f6e60f239e189fd,40,49),(0x5096856ddb5f34bea7aa,40,51),(0xe7a84f6a829f9ccf1e04,40,53),(0x7583401eebd62d4a6e41,40,56),(0x16255cca1034d6e9fab15,41,45),(0x49f1088b98820d30a204,42,45),(0x3626951818b256316e328,44,52),(0x4d1d1ba3ef551c2c87df5,47,47),(0x64608d29399d72a36a14f,49,52),(0x179ee8495e1ed5ea9e58f2,50,53),(0x626f156eef02849d2be76,53,53)]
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
theorem conclusion : AffineWireTree.Solves t2934 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2934

namespace W113Vega13.C00.N2938
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2938
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2938.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x9cc61dd9642e2981ddbfc,0x1012010000111,[.raw 2 0x1df7fd5 8 0x131020137020304]⟩,⟨2,0x84bcd8b1633ef339add46,0x1011010001211,[.raw 2 0x1d77f75 17 0x13102030401390137012e012b0206020b]⟩,⟨2,0x4ae0dc80d8cf59cdcbeb4,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x13902012e0209020306]⟩,⟨2,0x2eec615f5d453a3e44006,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x637f61dad4b4ae697ac36,0x1000010100120,[.raw 2 0x1ff77df 17 0x13b02012801270a21181d0a1a46033c0d]⟩,⟨2,0x4c98fd961d1afd211dac2,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x12f0201360206020306]⟩,⟨2,0x7d4e9f9ec53304e4b4d70,0x1001120110000,[.raw 2 0x1f5f5ff 12 0x1380136012f06012e020304]⟩,⟨2,0x1215c4b410e1cb99676356,0x1000010200110,[.raw 2 0x1ff7fd7 22 0x13b02012a01290128012701261421461c141a01af11]⟩,⟨2,0x4ce394872c5be1ca5be84,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13802012e02]⟩,⟨2,0x1dad117ee0c953afa7adc,0x1001201111000,[.raw 2 0x1f7d57f 8 0x138020136020004]⟩,⟨2,0x7ec17bcaeb95dfbcf35da,0x100100121100,[.raw 2 0x37df75f 8 0x12b020133020a04]⟩,⟨2,0xafe7581658477d577da8,0x111101011021,[.raw 2 0x355dd7d 17 0x12801270a21181d0a1a46033c0d013b02]⟩,⟨2,0x802daa394ce3a068149e,0x110021000111,[.raw 2 0x35fdfd5 12 0x12e0201380136012f020308]⟩,⟨2,0x1c8be0dee65a8ddf81e96,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013802]⟩,⟨2,0x385e5300b55853cb7442,0x110101020110,[.raw 2 0x35ddfd7 23 0xa360533052d052c02210420021d020e0f11012f020304]⟩,⟨2,0x4886dfb12c56d7ba53c94,0x110101021110,[.raw 2 0x35ddf57 23 0xa360533052d052c02210420021d020e1e030f13012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2938.length) := [(0xafb8bb54f7523b560390e,3,38),(0x2604c3267fce02852c90e,3,39),(0x7bfe7ff334fe805f9c60c,3,40),(0x5f4a77407204a28cc8fda,3,42),(0x66ee102d02280a93297c,13,13),(0x36fe314c7c68f7ee17ca4,13,15),(0x72bafbe48d1821c39ea96,13,43),(0xa60ce6144c7880c7455aa,13,44),(0x95b2917f484969264d2cc,13,49),(0x28cf1ba40c0c9869ce9b0,13,52),(0x8fc7def601b89f3836f9c,14,14),(0x69ddf95255f1218f0cf18,14,22),(0x2a1cdf0a4351d45d5e3fc,14,28),(0x40bf714d26edd74f4247e,14,52),(0x8dc400d172ddd45a09be8,15,33),(0x82f63d8d1980f826af2e2,15,44),(0xd489e3a910733c03db93a,16,44),(0x2ce9f2e4bc4d6eafb296a,16,51),(0x11060bc4542763f4d0e84,17,17),(0x144c8e8489fb43f59295a,17,44),(0xadf940e4f5f6dd309c6d6,17,52),(0x297f7d052bb5f298d4f84,17,56),(0x76e015d68d6902a30bcc,18,38),(0xc5d5fa0e469b917781c10,18,52),(0x11fbaf67a992f35fee0aa8,18,56),(0x56b267605add1068c04f0,19,44),(0x764d5b0d984c80b776cb6,19,51),(0x403f9942646c01d843070,20,47),(0x85d429fc7b9b8f4d84ea8,20,53),(0x35a13e22d1e31711f536,22,40),(0x171803ce0e5f1e6fd2c4bc,22,49),(0x4bb8939a209f3aa70e3fc,22,51),(0x1533605c0aa50cc86b5d8,24,24),(0xa60d0730163dabb02606c,24,52),(0x16e559e8f972a9770f8d6,25,57),(0x2618411247df01a41127e6,26,44),(0x994dae589e0ac9dc08aa6,26,49),(0xd65db27eb7702e7a4287a,26,54),(0x1da687102483e8ff11a4fe,26,59),(0xa7dd049bc2a50ca1d5b4,27,40),(0x1a2b838147a1399951922,27,54),(0x1cb08b3046dc4b62e8b54,28,40),(0x7c142fbaaefc1efc8468e,28,49),(0x1b09d15d75c664cc58dd86,28,50),(0x52b71c8282985042dcd2e,28,51),(0x2bf800d684b2667e35d24,29,29),(0x19d5f9959e4961f9666c6,29,38),(0x12e21ad40542770e78f75c,29,53),(0x14cf0d77194be7a083770,29,57),(0x626cfbb1edf414ed69940,30,49),(0x861ce766215bd905c9d32,30,50),(0x258bedf592e24a230c2d4,30,57),(0xdbd83869b781aab24334,31,31),(0x5222a970b07b087c08de,31,40),(0x2e61988b84d2521cbadc,32,39),(0x234a2785d724a89ea0d40a,32,50),(0x26494907d7b949d42fc28,33,52),(0x73587e0295afbc67afd92,33,54),(0xd62f34e4a24a7eefeff4,38,43),(0x52426e68dafd46a624767,38,59),(0x33a7e51bfff0953721932,39,46),(0x3c96cd34339f745e9ff4,39,56),(0xae6a06c1ee3e1b33d794,39,58),(0x294c29870ddc3af751819,39,59),(0x479df99ac17e3c2904992,40,47),(0xe85807a2671e1b59764,40,49),(0x6b3221ac93557ac1ecd7,40,53),(0x1750a3bc89fa0573e4fec,40,58),(0x794fea3183713891872f,41,49),(0x46404a7917affbd62fe66,41,51),(0xd8c292292803bbf981f,41,57),(0x31b1018e133d5a04d8cc7,41,59),(0x33e899cd6339605c795e0,42,54),(0x7048df3bd6c194b73e789,45,45),(0x14236fa04c71f8eb147852,45,57),(0x33aed3603c53eecf0c7b73,50,53)]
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
theorem conclusion : AffineWireTree.Solves t2938 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2938

namespace W113Vega13.C00.N2939
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2939
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2939.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x100feecf18e6d6749286,0x1000100121100,[.raw 2 0x1fdf75f 12 0x12c02013b01360133022308]⟩,⟨2,0x7a11cdc082420981ea6,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02013b0130012e06]⟩,⟨2,0x165a72e5d452ae2da142,0x1001010200110,[.raw 2 0x1f77fd7 10 0x13002013b0224022306]⟩,⟨2,0xba17be83289e6cd7702,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x12f0201360206020306]⟩,⟨2,0x23f0be0160cb16a7d5bc,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13802012e02]⟩,⟨2,0xc307e3b25725a78b968,0x1001201111000,[.raw 2 0x1f7d57f 8 0x138020136020004]⟩,⟨2,0x297d2d78218e02ab452,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x13902013b0130012e020308]⟩,⟨2,0x686bb9821576f9b2512,0x100100121100,[.raw 2 0x37df75f 8 0x12b020133020a04]⟩,⟨2,0x17afc08b143b63d0759e,0x1002010100110,[.raw 2 0x1ff77d7 6 0x13002013b02]⟩,⟨2,0xde1f53f3efe9fc7a96,0x1001010101210,[.raw 2 0x1f77777 12 0x130020304013b0139012e06]⟩,⟨2,0x2949e9858c0ec9b3e20,0x102101110000,[.raw 2 0x37dd5ff 8 0x137020131020304]⟩,⟨2,0x9e5e1f18b239b512284,0x1011010001211,[.raw 2 0x1d77f75 17 0x13102030401390137012e012b0206020b]⟩,⟨2,0x1d19343a712c7f571b8,0x1012010000111,[.raw 2 0x1df7fd5 8 0x131020137020304]⟩,⟨2,0x116efc7ab462fe220bc,0x1012010001111,[.raw 2 0x1df7f55 8 0x131020304013702]⟩,⟨2,0xff0fe4d5c9787272640,0x110101020110,[.raw 2 0x35ddfd7 23 0xa360533052d052c02210420021d020e0f11012f020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2939.length) := [(0xcf833f3bc12dfa52afdc,3,13),(0xa581d281a14be0b24d48,3,16),(0x8ff8d2282856beabd040,3,18),(0x4fc36d9e09fbc1ef4f80,3,20),(0xb8bbd0a635bfa0f518c,3,40),(0x2f6f72f67af02bbcd6a,3,41),(0x75e786d284f0ab10cac,10,29),(0x32f1cb1f01ca388747c8,12,13),(0x6398fd61e3cfcec75c8,13,29),(0x272fbd755d93d08b6230,13,45),(0x1852c6bcb3346317f852,13,49),(0x315f9532e60b550754a,13,52),(0x1b7a0e0a8e8d16bb84ee,14,52),(0x4b4763f19532c9c50368,16,44),(0x8a4200e1e510301c082,16,45),(0xf7e36700fbf305f7c46,16,49),(0x54727120b111bda8f74,16,52),(0xbdc3578628b29e61818,16,58),(0x2d11b903eb3e02859ba8,17,45),(0x6606b4be468d60ed60c,18,45),(0x3832213b814b876dcd4,18,46),(0x8612b51e725e60d0ffa,18,51),(0x925af2235fd2760e3e8,18,52),(0x145e995f45f63663d3f4,21,54),(0x16318cf8c741adc99b80,22,44),(0x10b939d1b5f14e7adfe4,22,49),(0x1594550d47c34a942008,22,52),(0x47c4947f314bafa7101a,22,57),(0x41e915f16fe8f9bab088,23,47),(0x8141d8606907b50edaa4,24,35),(0x144ccf48d057bf7c2166,24,45),(0x21519e3e72ea4a4e4750,25,54),(0x4183afea3089fa4a306c,27,54),(0x29770651b131930bd2e,28,40),(0x96d301c3bdc3464764d0,29,35),(0x20a15cfa1370d8dbf6a,29,40),(0x3f7745958feb6d00efa4,29,45),(0x38c970477eed3c6ef908,29,47),(0x618a0a8c525ce4295f7a,29,54),(0x39b50ca361c5fbc797ca,31,54),(0x2d82b58985f6ccef2dc8,32,36),(0x5e08d6756bd5dc835ce,32,54),(0x76cf7948f39d4fc0718,33,54),(0x30e53ca3221a85fe46a8,33,57),(0x3ff2dfa7865e555ae44,34,38),(0x254874f9a696cae11e62,34,58),(0x5161ef5ba32bc92650c,35,38),(0x78552bada9d261abcb4,35,39),(0x82b2bdd81218df3658a,35,40),(0x12c5a607b2f2186520c08,35,49),(0x319cffd12e1ec700f2fe,35,57),(0x67bfcd919bf77dc9e4a,35,59),(0x30dd5f8fdbec5d0a820,36,38),(0x145501c44f71654082768,36,53),(0x135f9522e040ac2dfdc3a,36,58),(0x1deba6d6c943480b12584,36,59),(0x2ef23fce87d70827a47,39,45),(0x2148a688f3f3da5d795,39,50),(0x2e2e76868175c1728a5,39,53),(0xd57c883686d1224b7,40,40),(0x1dc0c24097acda73767,40,53),(0x2c25afbe8c7fa4d351b,40,59),(0x8f0ba742b7de342086,42,46),(0x4a43d751f6c12a4f2a9c,43,57),(0x6f8e408296398bfd0617,44,44),(0x3d43bd1f040630ec0d55,44,45),(0xb3e98d3758f1328dba5b,44,52),(0x36269bc29aff7f19f409,45,49),(0x1543e641876009dd259,45,52),(0x1ca29b45a2fea40838b6,45,59),(0x67835237434e0ceed8f8,46,54),(0x66993bdc7842fb3757d9,46,57),(0x473ec035fb32f4f1b96,47,51),(0x12d6122dc213bf4296cd,48,51),(0x3c6383a8411e4410fbd9,50,55),(0x19b0017f155104c3ff7d,51,51),(0x764536658175ff7911a9,52,52)]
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
theorem conclusion : AffineWireTree.Solves t2939 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2939

namespace W113Vega13.C00.N2940
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2940
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2940.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 34 → CachedRows.Data := ![⟨2,0x3a09522027cb64f4317688,0x200100111100,[.raw 2 0x3fdf55f 27 0x12b02323a1934193314310128012714230216100e060d46035a17]⟩,⟨2,0x41bc43734702274fbe432,0x100100121100,[.raw 2 0x37df75f 8 0x12b020133020a04]⟩,⟨2,0x12236cfe55252e9737f4de,0x1012010000111,[.raw 2 0x1df7fd5 8 0x131020137020304]⟩,⟨2,0x134674a4299b9ea38e80a4,0x1011010001211,[.raw 2 0x1d77f75 17 0x131020304013901380137022e012b020b]⟩,⟨2,0x4de3527768d8672176add0,0x2000100111100,[.raw 2 0x3fdf55f 27 0x12c02323a1934193314310128012714230216100e060d46035a17]⟩,⟨2,0x192cfd3d34634f986aafe0,0x1000200110100,[.raw 2 0x1fff5df 29 0x139024b3a193619351933642f192e012804271e1d1e1b04a603019617]⟩,⟨2,0x97f1e37d3bcace5807bf8,0x1210010000111,[.raw 2 0x1df7fd5 18 0x13a01340131012e012c02030c0137020304]⟩,⟨2,0x2608dab8f8b516aab7d78,0x2111010000011,[.raw 2 0x3577ff5 16 0x13a013401310203080138012e012c06]⟩,⟨2,0x19f9a3cfe7b394aab1117c,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x12f0201380136012e020308]⟩,⟨2,0xb7ecea063f10b0280aec0,0x1001010201110,[.raw 2 0x1f77f57 30 0x130020304019b3a01b42f192b022a022902281e2152200a190a1601e615]⟩,⟨2,0x632b6fac0a6d4d9d351b2,0x1001010100120,[.raw 2 0x1f777df 23 0x130020f3a0535052f052d0421021d020f020d32031413]⟩,⟨2,0x134412d6c9862e79a6d79e,0x1001010101120,[.raw 2 0x1f7775f 25 0x1300203040f3a0535052f052d0421021d020f020d0a031413]⟩,⟨2,0x13e483589068d04f68726,0x110021000111,[.raw 2 0x35fdfd5 12 0x12e0201380136012f020308]⟩,⟨2,0xf5ed2474dccfa00a9dbd8,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013802]⟩,⟨2,0x14d2d2441d7442dd25530,0x110011001211,[.raw 2 0x35f5f75 17 0x12e0203040139013801370231012b020b]⟩,⟨2,0x215c54ee6ade581e8bc31c,0x1001010210001,[.raw 2 0x1f77dfd 25 0x12f022d3a192d192b012708210a20021f101e121608115a15]⟩,⟨2,0xb400fda9496f53ae3ca34,0x1001010211001,[.raw 2 0x1f77d7d 28 0x12f020304413a19362830322d192b032a0a2124200a1e0a16018c15]⟩,⟨2,0x19c4f21e58ac8bf647f74,0x102101110000,[.raw 2 0x37dd5ff 8 0x137020131020304]⟩,⟨2,0x1abf237fe8eb76f671fac,0x100200111100,[.raw 2 0x37ff55f 30 0x12b027d3a4b381935643319327d3103280227141f0a1d0a17141401c819]⟩,⟨2,0x42a0da1ab4e4c883bf780,0x1001010100021,[.raw 2 0x1f777fd 29 0x13a0130012f0203080a360533052d052c02210420021d020e1e030f13]⟩,⟨2,0x14b2d2a69bd4ab7c3acaa4,0x1001010101021,[.raw 2 0x1f7777d 27 0x13a0130012f0403080a360533052d052c02210420021d020e0f11]⟩,⟨2,0x949bb2653a0334c854b8c,0x1000100210100,[.raw 2 0x1fdfddf 25 0x139020a3a0535192f0a2e01272823021f081d021b5a031915]⟩,⟨2,0xd3b643b01d3f2e12f693a,0x110101020110,[.raw 2 0x35ddfd7 23 0xa360533052d052c02210420021d020e0f11012f020304]⟩,⟨2,0x11531a9ff5af698a9f350a,0x110101010021,[.raw 2 0x35dddfd 25 0xf3a0535052f052d0421021d020f020d0a0314130130020304]⟩,⟨2,0x31f0ac13ed3401b820388,0x110101011021,[.raw 2 0x35ddd7d 23 0xf3a0535052f052d0421021d020f020d32031413013002]⟩,⟨2,0x6bf1e2e1ea3e5517ecd62,0x1001210110000,[.raw 2 0x1f775ff 14 0x1380136012f06013a0203020206]⟩,⟨2,0x14c048f446ddaeec14c504,0x110101001012,[.raw 2 0x35ddf77 10 0x13a020304012f020204]⟩,⟨2,0x8d28815ea9616f17a55ce,0x210101000011,[.raw 2 0x3dddff5 25 0x13a021e3405330531232b01260a23081a02180c0e46033c15]⟩,⟨2,0x248af0a09a04763323892,0x210101001011,[.raw 2 0x3dddf75 23 0x13a02030405350f340531052b0220021a0211040e1411]⟩,⟨2,0x14d19c9342cbd6b8a071b2,0x110101210001,[.raw 2 0x35dddfd 30 0x19b3a01b42f192b022a022902281e2152200a190a1601e6150130020304]⟩,⟨2,0xe629915bb6374c76d2f66,0x1001011020011,[.raw 2 0x1f75ff5 8 0x13302012b020a04]⟩,⟨2,0x36b5e41677ae734b8c7be,0x101201010011,[.raw 2 0x377ddf5 14 0x13a0133012b0209080132020304]⟩,⟨2,0xbd7f13e2eccb85846f8d8,0x110101200110,[.raw 2 0x35ddfd7 28 0x413a19362830322d192b032a0a2124200a1e0a16018c15012f020304]⟩,⟨2,0x723cad6adb3b74d98b0c0,0x1010210100100,[.raw 2 0x1df77df 14 0x13202013a0133012b020902030a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2940.length) := [(0x43fe2ec584afdb028e0ea2,3,39),(0x1894888fecf40ee9fba704,3,40),(0x12cfbe20551af1803118dc,3,41),(0x157af45408bd653e05804c,9,39),(0x1dc75747bdf38e1193a268,13,13),(0x149710399326614b839040,13,14),(0xfcb647dd66ee19b4b6610,13,18),(0x17816e76d1fcfe1a6b75a,13,40),(0x4906df47b9348b0c4b66c0,14,14),(0x251c00c611af0bd8d767a0,14,16),(0x1395adec71276fdf688a00,14,22),(0xe46dc258459af4a656d4,14,31),(0x2b3e526f74634b73ee914,15,15),(0x4b825af0d9f8c458834650,15,44),(0x1ec176e8621154b76c3edc,16,33),(0x8e4888a4f5f5beb0844e00,17,44),(0x90903a2202b84c8a11a26,17,52),(0x36ad0cec0477a68f17c242,18,52),(0x4ca000cec0e71b2200d74,19,44),(0x37a884e4a8ed3f9ac25f24,19,45),(0x11755049a7b6f3bc0434a,20,38),(0x630d98c3ed4f29ce04fca2,20,53),(0xe0371a13385108a222a14,22,22),(0x221d0e986cb5ae7a942b0,24,32),(0x4327a4af23b077e91ae98,24,39),(0xa2e8da9d3a322cd4de9ec,24,40),(0x52107786389134b3c2ca6,25,45),(0x3a3f2809bd4338eb17e31c,26,52),(0x2fd1fd0676f8103af880ea,27,58),(0x1a9def36e926cef05ee0,28,38),(0x44bca7734f2add9344cdc,28,40),(0x1d2d00c14fe42739033cfc,28,53),(0x2547322db1c2a978adecf8,29,29),(0x32b2417d11fa1730dbd840,29,55),(0x3b1cfc3b2ba4b1d3e17c,30,38),(0xc871e8a83f34e75ca7a76,32,39),(0x95a9ef766464d0aac45c,32,41),(0xc7a74d0ae4c11c4ac60b0,32,57),(0x724051958d45f23efd056,33,40),(0xda31b41eaa79f61a6dc2e8,33,58),(0xc31bda29ff79c80e51972,35,38),(0xcd39596517a1c101f7d,38,39),(0x4acd40fcde1f55798c27,38,40),(0x6434938cb27ddd002ffc3,38,43),(0x37f57c1870a2c1fc14e2c,38,53),(0x32d5d6a426da20b03c1de2,38,58),(0x1364a80d34b41677affcf,39,45),(0x6b0030873cbfdee8f1153,39,46),(0x16cec6b1f29ed5a7cb335d,39,48),(0x327e7c6b7a0f7ba265578,39,53),(0xab438c9de4d1d0ac381a1,40,46),(0x103d875e2120a378ba9498,40,47),(0x2ec629bb6a4e02cd1af38,40,49),(0x36189fd206edb0dda23fd,41,43),(0xa46391dd703c912e7ebc9,41,45),(0x4bb990e131af2dce4ba3d,42,49),(0xa2b8a7864b749316a3523,42,53),(0x602cd03525029a3248d97,42,54)]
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
theorem conclusion : AffineWireTree.Solves t2940 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2940

namespace W113Vega13.C00.N2942
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2942
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2942.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x5f4e3ef21784b2547d6,0x1000120110100,[.raw 2 0x1fdf5df 24 0x55351e3437331e32552c012a3c240a0f0c0e01aa13013902]⟩,⟨2,0x50a12e903df0112842,0x1000100121100,[.raw 2 0x1fdf75f 29 0x12c0246392d350a340531052f0f2e052d0e20161d0c1a02151e0d7d19]⟩,⟨2,0x22340e321e65e37ac44,0x1000200111100,[.raw 2 0x1fff55f 26 0x12c02323a1939323603280227141f281d1e1b0a190a1701c815]⟩,⟨2,0xa06b0f94ad971c0ff8a,0x1000100211100,[.raw 2 0x1fdfd5f 30 0x12c02503a41391937193623343c2e01295a23161e0e1d201c181501cd19]⟩,⟨2,0x3ada4a720f737c35946,0x100100121100,[.raw 2 0x37df75f 8 0x12b020133020a04]⟩,⟨2,0x3dacb07e5ea18d9b888,0x1001010121001,[.raw 2 0x1f7777d 25 0x139012f012c060a360533052d052c02210420021d020e0f11]⟩,⟨2,0x361077e010eee8307b0,0x1001020110001,[.raw 2 0x1f7f5fd 14 0x12f02013901380136012e012c0a]⟩,⟨2,0x7b01ccaaf49e10eec0e,0x1001010120001,[.raw 2 0x1f777fd 23 0x12f020f390a360533052d142c02210420021d020e0f13]⟩,⟨2,0x41ba18e1e26023f38d4,0x1012010000111,[.raw 2 0x1df7fd5 13 0x13102013901380137012b0209]⟩,⟨2,0x11b4d26de296e06e450,0x1011010000211,[.raw 2 0x1d77ff5 10 0x131020138012e012b06]⟩,⟨2,0x4347862d39b8fce77ca,0x1011010001211,[.raw 2 0x1d77f75 14 0x1390131012c060137012e012c06]⟩,⟨2,0x29c898bdf9d2fecbe76,0x1001100110200,[.raw 2 0x1f5f5ff 14 0x1370131012c060139012e012c06]⟩,⟨2,0x21cf7c261397565732a,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13802012e02]⟩,⟨2,0xd10a10ba453eb9b1e2,0x1001120110000,[.raw 2 0x1f5f5ff 14 0x1380136012f060139012e012c06]⟩,⟨2,0xf233f5da3507f7214,0x1011010000121,[.raw 2 0x1d77fdd 12 0x131020139012d012b022408]⟩,⟨2,0x4c6fae8c86ad50a611e,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013802]⟩,⟨2,0x4d4f223a7ba0d8ff94a,0x1001010100021,[.raw 2 0x1f777fd 23 0x13a020f390a360533052d142c02210420021d020e0f13]⟩,⟨2,0x73f2f874d35c593bf8,0x1001011020011,[.raw 2 0x1f75ff5 8 0x13302012b020a04]⟩,⟨2,0x49d8988242fec37c938,0x1010120100100,[.raw 2 0x1ddf7df 10 0x1320201390133012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2942.length) := [(0x7ec61d869c9489d3312,3,41),(0x2a7c79d9ee7d9f8785ec,13,35),(0xaa36384616c92bf4be,13,43),(0x21e65d8b55dbd3e279f8,13,44),(0x73723dad8c4220c5c78,13,52),(0x896d00b251a84732fec,14,14),(0x6e34aa966aa8365b0,14,39),(0x8296eea549770144ca4,16,35),(0x5520078b64b6837da68,16,44),(0x378f6dc8c504ec14a38,18,52),(0x5e6b903f53f3dfa4e96,19,44),(0x5cd835f16e1ecdad00a,19,45),(0x62c2c426368d3fbb32e,21,54),(0x1a8cf23ce8832fa80662,21,57),(0x83745f54b24f268d94,22,29),(0xb577de7c98915e25cd6,22,49),(0xec24f0f24a6dae7232,22,54),(0x2d2be0b8ea32761648b2,24,58),(0x15f88cadfcf39085d30,25,29),(0x21087ec81e3f8a71672e,25,58),(0xeaf93bf87f2d1899e98,26,44),(0x33db5594311aed0ee0c,26,45),(0x44e196bb486d09d1de4,26,54),(0x1c317269f9873cb680,27,29),(0x81ffff0b65f958ffc78,27,54),(0x5cd47ece8644100257c,27,58),(0x1a2e42dfb268cc11c36,28,44),(0x8e9a14ab5025c9c2858,28,50),(0x35c9667eb5a16fa8fab6,28,54),(0x1ad8d44a4448bf151a4a,28,56),(0x641b8ba3dc568db32e4,29,29),(0xc279b97ce75d1cd67e,29,41),(0xb0041bd8615e31dc9bc,29,47),(0x6fc9bdf47460222db58,29,49),(0x10dda96166d74526d834,29,53),(0x29d2417d1626a2f1790,30,58),(0x2a0f6b53f4f00fb1a2a,31,49),(0x62127f0c4100ee20c8a,31,50),(0x5397fa582c8270cd296,32,44),(0x50b1976e0477b8aac1c,32,50),(0x31c19066785928a7d60c,32,56),(0x253bf6f19a8b6b5b4,33,40),(0x5bee8f18a7d69181324,33,52),(0x7f8698b3127363cf392,33,54),(0xba282788286798450f0,33,58),(0xc0f40dde600ef37cfc,35,39),(0x193f0dafb88b81a717c,35,40),(0x2ae350d7a69dd687dfb,38,44),(0x31da2ac58dc9451962f,38,58),(0x229b55810709896e135,39,43),(0x920f4ebdc731aab35a,39,44),(0x2293aba39da540de14c,39,46),(0x338b7f03704232f5d6d,39,48),(0xf27fd6c55e50d3ae01,40,43),(0x11444b7895748628e9d,40,46),(0x21cc62fa47ec9d79bd6,40,47),(0x1067d9a90068b0cb9f8,40,49),(0x24e48313e537512849d,40,51),(0xc338a03b57da0e2225,40,53),(0x50b1b430bccdea88f02,40,57),(0x1017484de720e187c2f,41,44),(0x1ea7be10bc3587f8076,41,45),(0x10f8742c50f02a748fa,41,49),(0x954a308d3040549f94,41,58),(0x64f7e12d7ae24b5a5,42,49),(0x11e2f20564a71781b3c,45,45),(0x291c3367c9faa4e062eb,46,54),(0x56e06eaa1224da75f718,50,53),(0xe503f85a23ba07d24b7,52,52),(0x1168b97717042875fbf,53,53),(0x13f67f81b84e02512534,53,54),(0x15a0a1c8ba2ac22c922e,53,58),(0x51054c493cb11911d71,55,56)]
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
theorem conclusion : AffineWireTree.Solves t2942 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2942

namespace W113Vega13.C00.N2943
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2943
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2943.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x5ef50895b52deda1e,0x1011010001211,[.raw 2 0x1d77f75 14 0x1390131012c060137012e012c06]⟩,⟨2,0x1b13518baac10d4b6,0x1012010000111,[.raw 2 0x1df7fd5 13 0x13102013901380137012b0209]⟩,⟨2,0x1a1d7545ab1681ca2,0x1010010201111,[.raw 2 0x1df7f55 14 0x1390131012c022402230a013702]⟩,⟨2,0xa2e6d9ba9f7bbc91a,0x1001020110001,[.raw 2 0x1f7f5fd 29 0x12f02193a23391936053505340f3305320f2d1e2c0127121f041e4b19]⟩,⟨2,0xba38bfe08dc468652,0x1000100121100,[.raw 2 0x1fdf75f 29 0x12c0246392d350a340531052f0f2e052d0e20161d0c1a02151e0d7d19]⟩,⟨2,0x13434e236a0d73cc8a,0x1001010100210,[.raw 2 0x1f777f7 8 0x13002013a020004]⟩,⟨2,0x2ab0ec20ea78777b6,0x100100121100,[.raw 2 0x37df75f 8 0x12b020133020a04]⟩,⟨2,0x12a788fcb96671318e,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13802012e02]⟩,⟨2,0x2bc4f2fcfb2db115a,0x110210000110,[.raw 2 0x35f7fd7 8 0x136020138020004]⟩,⟨2,0x29025c6cf01016fd0,0x110120001110,[.raw 2 0x35dff57 14 0x1390136012c060138012f012e06]⟩,⟨2,0xfe56f3d607f5ebaa,0x110101020110,[.raw 2 0x35ddfd7 33 0x143a1e360a3505321e2d052c0c210420041d0213060e020d3c190139012f012c06]⟩,⟨2,0x221ed1d1827c73dc0,0x110101021110,[.raw 2 0x35ddf57 19 0xa3a053905360a2d062102180210140f012f02]⟩,⟨2,0x2ecec00d5674a5edc,0x1010110200100,[.raw 2 0x1dd7fdf 12 0x132020139012d012b020008]⟩,⟨2,0x170c53e36ed6bb046,0x1010120100100,[.raw 2 0x1ddf7df 10 0x1320201390133012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2943.length) := [(0x8a6b32d986da71f08,3,13),(0x869f7b97c61535bf0,3,26),(0xbbc105312bf1c7ffa,3,40),(0xfeb4c3fa9110dab4c,12,13),(0x22768f382ba138804,13,13),(0x3cce21993efe586b0,13,33),(0x28da7597fd4690c820,13,44),(0x1069ed6b52d1492ca2,13,49),(0x12686d97dbec78a6ac,14,52),(0x37464e78d4cefa9208,16,44),(0x5c8b678c4f435260c,16,49),(0x4d0eeb71114a4a420,16,57),(0x2942000dc770bd6cc,16,58),(0xebbee2049bd034654,17,45),(0x33e5c18cbd1f0c3296,18,44),(0x10e015b75e2a03390,18,45),(0x718734abf9df0beca,18,52),(0x2def383994bc0cece,20,47),(0x2e253e9b955925b4e6,22,44),(0x10e7e7c1d726a512d0,22,49),(0xeed7a86418043b8ea,22,52),(0x15176d5214ef32e4da,22,54),(0x4af403fd5cce5bac,23,47),(0x19b8092e55bf1c0a5c,24,34),(0x9ca5bac5d31e0feec,24,35),(0x7a043ec5d8e3f94ae,24,45),(0x23e5770d4d1867320,24,57),(0x16bf4bdfbc4f821600,25,44),(0xea3d11c06567eccea,25,47),(0xe58f13698641049ca,26,44),(0x97cdeae91cb6f6da8,27,54),(0xeda04abac647bf3a0,28,36),(0x7b057dac896684cc,28,45),(0xd9852e3e3f0d28ce0,28,50),(0xcef0664d0cd4a5d76,28,54),(0x1a17018a726ab6fe6,28,56),(0x2cbc318c62bb04ee4,29,29),(0x2f2f3d8f18da38fd88,29,35),(0x2fffb048b09b8531fc,29,36),(0x1d33ea6846c59ff0a6,29,45),(0x51356361281ce6110,29,46),(0x210f3ccce80a658606,29,47),(0x1d87569e1d6fa733d6,29,54),(0x1e07a183ccd9234542,32,44),(0x242f5d069164b519c,34,40),(0x2b1ab6bbbecaac5882,34,56),(0x664c76f482cbe21c8,35,40),(0x94ca819ba6d7042f9a,35,49),(0xa182ed14978967e908,35,56),(0x96e7af45456e1c9e32,35,58),(0xa1b85fd5e773f2838,36,47),(0x4d22708ada658960b6,36,53),(0x1544ee8aa2cd93ef368,36,58),(0xfef08529739145a3,38,45),(0x1ac6660ba8f033654,38,57),(0x24cec95b9419cb0b4,39,48),(0xa8e027752ff52e0e,39,55),(0x1210706344bbc0067,39,57),(0x8988ca40cf87dcc1,40,44),(0x197f23ce450e555ac,40,47),(0x1f0ce0c2bbe55cf85,41,47),(0x896350ebd3a60f316,41,57),(0x4307cde5ac4a8e19ea,43,52),(0xd3037a51d8035382b,43,54),(0xf7b044dad026964ba,45,49),(0x393d4fe27533cea5ee,45,52),(0x70e054c3b1fe9eac9,46,49),(0x38a0ccb9975f958552,46,54),(0x1ce6c93ab688036916,47,51),(0x12898df1c826651594,48,48),(0xa24339a252b5e44e3,50,50),(0x3e40b313d7e76f6931,50,53),(0x293634ee36f4333585,50,55),(0xdd4cba5a4480c0112,50,56),(0x137aa37c86ef03038a,52,52),(0x3db40d030544fdaac,52,57),(0x6adffbb5697658b75,53,54),(0xb21da6e1f6bf07238,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2943 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2943

namespace W113Vega13.C00.N2949
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2949
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2949.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x9abc26f61ca1d1af4e501de,0x1102111000,[.raw 2 0x3f5f57f 8 0x13802012e020c04]⟩,⟨2,0x1ad5e9460c9be44f2b09d7c,0x1001120110000,[.raw 2 0x1f5f5ff 14 0x13801340131022408012e020304]⟩,⟨2,0xff8559e596ec2069843191a,0x1001102111000,[.raw 2 0x1f5f57f 8 0x138020c04012e02]⟩,⟨2,0xab5f2251e68624ecc4c370,0x1101110200,[.raw 2 0x3f5d5ff 29 0x14380a370536053505310530052e052b0220021d021b040e1419013902]⟩,⟨2,0x347ef8583ed8ddcb0c489510,0x1001010200110,[.raw 2 0x1f77fd7 23 0x13002053b05390536052e1e240a230220021d061c1413]⟩,⟨2,0x28740b758ea3642e0ccd85b4,0x1001020111000,[.raw 2 0x1f7f57f 21 0x13b0205371935052e022a0821181f021d0a0d5511]⟩,⟨2,0xd936b5cb412e20b020554fa,0x1001010121000,[.raw 2 0x1f7777f 24 0x13b022d371935142e032a3a210a20121d0a1a140d01a513]⟩,⟨2,0xb5e9f1202e7040421fe5a82,0x1101110020,[.raw 2 0x3f5d5ff 21 0xf3805350a300f2d0a240a22041f061d1911013902]⟩,⟨2,0x68f5b357cc7ec76fe4fe102,0x1001001211001,[.raw 2 0x1f7dd7d 31 0x13602143b053a05350f320f30232e142b01271e243222041f101d0210321b]⟩,⟨2,0x103ef7eef043132f0144e394,0x1000100121100,[.raw 2 0x1fdf75f 27 0x12c02413b05353c2e0420021f061e1c1d061c061b0a1a120d6417]⟩,⟨2,0x6fabe4e88016cb5a47ce526,0x100100121100,[.raw 2 0x37df75f 29 0x12b020a3b0a3a0a380a360f330f320a31052e0421021f061d080d2319]⟩,⟨2,0x37054aab2fc74147a12514,0x1011010000211,[.raw 2 0x1d77ff5 25 0x13102053b053805370a2e052d0a2b0220041f021202111415]⟩,⟨2,0xe638639acee68ec4c3a174,0x1012010000111,[.raw 2 0x1df7fd5 8 0x131020138020b04]⟩,⟨2,0x93766dcf41eaa9f7c8b0b2,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013802]⟩,⟨2,0x608d987904b7bc5ca8185a6,0x1100100110200,[.raw 2 0x17df5ff 14 0x137020b0401380131012e020308]⟩,⟨2,0x2e652f275d76652711b3ef6,0x1110020001111,[.raw 2 0x15fff55 25 0x13902233805350f340a330f320530052f0a2e061f041d1e15]⟩,⟨2,0x18d7324e019d99ed061c656e,0x1110010001211,[.raw 2 0x15f7f75 29 0x1390214380a370536053505310530052e052b0220021d021b040e1419]⟩,⟨2,0x104db3b1c076096a8c0ba640,0x1110010001121,[.raw 2 0x15f7f5d 21 0x139020f3805350a300f2d0a240a22041f061d1911]⟩,⟨2,0x5be9d29c7cbccfec6be261a,0x1001001121001,[.raw 2 0x1f7d77d 29 0x136022d3b053a14391e370f350531192e0a2b01270221081f161d1e19]⟩,⟨2,0x12e4d48c8a8783a418e89fe,0x110101020111,[.raw 2 0x35ddfd5 24 0x2d371935142e032a3a210a20121d0a1a140d01a513013b02]⟩,⟨2,0x7dbe14bed8cc379bc860126,0x110110200110,[.raw 2 0x35d7fd7 31 0x143b053a05350f320f30232e142b01271e243222041f101d0210321b013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2949.length) := [(0x31484369c63c8edf4b199078,13,54),(0x2fb601a137506a5ec6edd722,13,57),(0x1611bb45515fd4ff674268f4,15,43),(0x16a1242ba14b58c085e3d68a,15,44),(0x2fd427fb2d3df699064c72a0,16,43),(0x3ea12ee7d6a30a0818d5be8,16,44),(0x24f441f7bf3cbc1fa6e46904,17,45),(0x35f294ad1f2d76be4a9a2992,17,55),(0xa07af6669417581542d2e5a,18,55),(0x68838147fad5b7989112c16,18,57),(0x7e87aa09286b6609a5bd67a,19,48),(0x2bc0373eb8793e8eae80131c,20,35),(0x1ad407b2bfccb61513b9e420,20,46),(0x1d795492f7e3ec1ff2058b1c,20,58),(0xd98b2f7854a15312404a90,22,40),(0x18fa3aa0f1d96b561a3363d8,22,52),(0x97e01c6cded2896f24e9aac8,23,36),(0x4108e60fd51e99f4c0aad50c,24,45),(0x7426b41b6bf564f4de662d0e,24,58),(0x11ff1e82f14d08da5633d0e,25,51),(0xad7791f9a4ee14bed70fe80,25,56),(0x1d0352314220f12caf2e466c,26,45),(0x47489aec2cd5c94e667130e4,26,55),(0x19918ce84303be1dcbec8e4e,26,59),(0x72e1aaf8f5f89888be9556c,28,29),(0x2b16f8c692757adf19c820c,28,40),(0x44721897ffabc5385adcc21e,28,43),(0x497d206b1f0502368a1acb54,28,50),(0x2b0db500b6bad9f8a35f57d2,28,52),(0xe16ba911977886aa4a89ccc,29,29),(0x1409a0b3ab53608f71890f7c,29,30),(0x23e7691a622eb793f66f15ec,29,32),(0x5300a634b9cfa8312454b2,29,39),(0x4eeb5dfbb05486e80636d72,29,41),(0x39587a7ceb2e056c197f57a,29,42),(0x5785e41c23ca1131881a2dea,29,52),(0x354ffbcc587a9aa981b46528,30,49),(0x1514d9f38881de3e4c5c436e,30,55),(0x5b7592433be8ca8d0313878,30,56),(0x410c339012d9c7615167058,30,59),(0x2f531c90827e6362fddd3e8,31,39),(0x5666e0d3f9c84028c3ffdba,31,40),(0x38b83e92f42d981a0430289e,31,50),(0xde4d70e7e9c43361104338c,32,32),(0x6c2ce67b0280afee43a21c0,32,50),(0x1b42080912dede79a8d992a6,33,45),(0x70aa9b820b8f1bbbe4a83d8,33,57),(0x27de5baa7310ae4c4e3cbe4,34,41),(0x3a237985d23f15441c1f44e,35,38),(0x29f8f1cff2a9fd17fdf5a30,35,40),(0xb35ff11f485bea7982059ca,36,38),(0x22ebef42d358fbb3d824eec,36,42),(0xab6096612d3fb17f54cdfdc,38,56),(0xaad05853c275a95be5feeb7,38,59),(0x491f4dc7ac4e8947113085e,39,43),(0x2a4b7b0c40888124fe154d6,39,45),(0x9e4985e95dc4744f53e8577,39,46),(0x61f83137169d3490abb1409,39,48),(0x43bd8574d7fa1e3afabe282,40,43),(0x356e098258a1571915adeef,40,46),(0x24e400ecdb084356d397cf1,40,47),(0x367951deb8f4d81436ab4a9,40,50),(0xcb48045b1c78e170de4b5f8,40,54),(0xe3694e89c3f659cbc029ba6,41,48),(0x132ca0aee0bb6914076b8bef,41,49),(0x10e4a71edb0a50db36b85deb,41,56),(0xbf03fb4393af2d48142d577,41,59),(0x5014f7041b6f4f2fd8f468b,42,46),(0x547bea2ad6b16b427673bae,42,55),(0x143062a0bde4e97833e9ef1a,45,51),(0xbf82028c46d1b473459d1ce,53,56)]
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
theorem conclusion : AffineWireTree.Solves t2949 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2949

namespace W113Vega13.C00.N2950
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2950
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2950.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x59e5d0b15ea03104da,0x1000100120100,[.raw 2 0x1fdf7df 21 0x137020538053505340a2e041d0216040d32030f11]⟩,⟨2,0x15ae9fdb23811aa3942,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c020538053505340a2e041d0216040d14030f11]⟩,⟨2,0x1020d05349dc4121490,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0xcf66693f82c5723562,0x1101110020,[.raw 2 0x3f5d5ff 21 0xf3805350a300f2d0a240a22041f061d1911013902]⟩,⟨2,0xc2e92f8efa7b3c6cd6,0x1101110200,[.raw 2 0x3f5d5ff 29 0x14380a370536053505310530052e052b0220021d021b040e1419013902]⟩,⟨2,0x1f290d69154871efc96,0x1001102111000,[.raw 2 0x1f5f57f 8 0x138020c04012e02]⟩,⟨2,0x285ce61b952ef21e832,0x1001010110002,[.raw 2 0x1f775ff 8 0x12f02013b020304]⟩,⟨2,0x16add0d7305efb37b5a,0x1001010110200,[.raw 2 0x1f775ff 16 0x13801340131012e012c0a013b020304]⟩,⟨2,0x2892210713e39f6566,0x1001010111200,[.raw 2 0x1f7757f 16 0x13801340131012e012c02030c013b02]⟩,⟨2,0x48ea08c8e4e460d3fc,0x1001210111000,[.raw 2 0x1f7757f 14 0x13801340131022402030a013b02]⟩,⟨2,0x65d3314ebec4f16ed8,0x100100111200,[.raw 2 0x37df57f 23 0x12b0205380536053305320f31052d0220041f040e1413]⟩,⟨2,0x14f069d7765146883a8,0x1210010001111,[.raw 2 0x1df7f55 10 0x13902013b0138013406]⟩,⟨2,0x53a4b72c3ca9f48edc,0x1110020001111,[.raw 2 0x15fff55 25 0x13902233805350f340a330f320530052f0a2e061f041d1e15]⟩,⟨2,0x14442d6e709ed662324,0x1110010020111,[.raw 2 0x15f7fd5 23 0x14390f370a35052e0a2b0221021d04160c0d1e13013802]⟩,⟨2,0x3f3f2648f080306a42,0x1112010000111,[.raw 2 0x15f7fd5 8 0x131020b04013802]⟩,⟨2,0x2977f58f75c6b401702,0x1010010201110,[.raw 2 0x1df7f57 25 0x13a02143b14380a340f2f0a2e052b0a22021d021b06121e15]⟩,⟨2,0x1290e728004db6a07c,0x1011010000211,[.raw 2 0x1d77ff5 25 0x131020538053705360534052e052d0a2b0220061f02111415]⟩,⟨2,0x30ec7726e30086c248,0x110101000112,[.raw 2 0x35ddfd7 8 0x13b02012f020304]⟩,⟨2,0x8cf79684bc41678252,0x110101001112,[.raw 2 0x35ddf57 8 0x13b020304012f02]⟩,⟨2,0x1205e9ae6e02da67100,0x101101210001,[.raw 2 0x375ddfd 25 0x143b14380a340f2f0a2e052b0a22021d021b06121e15013a02]⟩,⟨2,0x2db4419ca99fa6184,0x110101200110,[.raw 2 0x35ddfd7 31 0x323b0a3a0a38053514320f2e142d1e2b02271e2446230e1d5019012f020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2950.length) := [(0x102fe64b82da23d1f00,3,22),(0x1f84843a84cdc53e9b6,3,40),(0x29e8bdac601f6fc2162,13,48),(0xed509ae450944159e0,13,49),(0x5a1e80b919d4efa0902,14,48),(0x27786d9a825a8aa0852,15,57),(0x88a7b39989fe6087c6,18,45),(0x397a7c1e80988a75534,18,51),(0x19e15a8934172eac316,18,54),(0x12ba43874800398427e,19,52),(0x2f3ee6b2e22e733ff58,20,56),(0x5d1972a1ddb25177ab2,20,58),(0x2b5aa6d24830beecef6,21,56),(0x1544e544a0e14e0031c,22,47),(0x4d75fab053592032682,22,49),(0xd15e353fa725c8bb5d2,22,52),(0x4337727415c17bdcb96,22,56),(0x591249e9d70471860d8,24,45),(0x216766a63b241a7e02c,24,58),(0x61f823d5ef9df4de898,25,36),(0x827da20af361a49965a,26,55),(0x2e3c183d70e39fa3a58,28,52),(0x283186c8196ccedfabe,28,56),(0x3adaf4940e6be4af02c,29,29),(0x2272e52eeec33137cd0,29,32),(0x7a5b060ba627962f3a0,29,35),(0x5664b89ecc261c61b22,29,45),(0x784e36925e3b66fa3c2,29,46),(0x702d5a62dc71b353758,29,53),(0xd0c2a59a76a71f7886e,29,58),(0xb1321ad26b18aed48c,30,49),(0x44292d84b69db2a3c20,31,36),(0x8f7adec03c46b8329bc,31,50),(0x6056df0c95d5fbc81ea,32,44),(0x5c754d7719d95a90450,32,49),(0x4e73214cff53bd3bfd4,32,52),(0x854df2ab825ca3cf762,32,56),(0xd02400a9e1685d41fa,33,44),(0x5c930779a9d73591ec,33,49),(0x7a16745297dc3d08cce,33,57),(0xbdda6dcca71230e4360,34,53),(0x5be8ba021e5d5dafb70,35,52),(0x12a06e441769c76830c,39,43),(0xe4b57e48a3d75a0fd2,39,46),(0x275989f50683e6a4f4,39,49),(0xa9b73230ef4b5869d0,39,51),(0x600e41cebdb71586bb,39,55),(0xba3559e4c2b19f6f1f,40,43),(0x1205823e41b19b7577,40,47),(0x331d04d3cb5ad1bb15,40,48),(0x5c86d91c0ffe0d3f8f,40,56),(0xb25743fa7bbfd6495e,41,47),(0xe63bf2f3bf050d153,41,56),(0xd044dfaeca45526b7,42,52),(0x213dcd415edc809b9e,42,56),(0x74d9c45e80e58f3c773,43,43),(0x11e5df74d079d3bce8dc,43,55),(0x150ac132c7c0654732ad,44,45),(0x4fdd578aedbde7b450d,45,51),(0x9fa617775512e5df201,45,52),(0x41571b8b335601a126f,46,49),(0x213881f1f1c67801880,46,55),(0x4d483beda3a8a83cde4,47,47),(0xe8ca862c778bb3bcb66,49,58),(0x5899188f1953530a88a,50,53),(0x4b4bcc5ed672287f011,50,56),(0x306d18068fc03c1e071,51,54),(0x19859d5d64b3d0f9aba,52,54),(0x11f3f97f192ea4636ef,52,55),(0x915370df94d915de81,52,59),(0x1bc3466fa1a277b01e90,58,58)]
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
theorem conclusion : AffineWireTree.Solves t2950 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2950

namespace W113Vega13.C00.N2951
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2951
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2951.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x66ffc9a8de17de638b14,0x1101110200,[.raw 2 0x3f5d5ff 25 0xa3a0f380537053505310a30022104200215020e1415013902]⟩,⟨2,0x57cd2a49433011ca73c8,0x1102111000,[.raw 2 0x3f5f57f 8 0x13802012e020c04]⟩,⟨2,0x11e0cf171cbacd0d85fa,0x201101110000,[.raw 2 0x3f5d5ff 29 0x463a283805351e3414320f2e142d1e2b02271e2446230e1d6e19013902]⟩,⟨2,0x19d65104bcbd293bd45e,0x1001102110000,[.raw 2 0x1f5f5ff 19 0x13a01380132012d020c020b01390138012e06]⟩,⟨2,0x2b9b68ff8ddbe6aa00e2,0x1001120110000,[.raw 2 0x1f5f5ff 16 0x1380134013102240801390138012e06]⟩,⟨2,0x4242a782f71e6a883bde,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c020a390f38053505340a2e041d0216040d0f11]⟩,⟨2,0xa50fa228b171ebcfcb00,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12c0205390f38053405310f2e052b021d021b0216040e1415]⟩,⟨2,0x4977a964099f65385e0,0x1201111000,[.raw 2 0x3f7d57f 30 0x138027d3a0196397d371934019631012a04296424321f0a1d321002ac17]⟩,⟨2,0x3a2a3af9024ae5075cee,0x1001010200110,[.raw 2 0x1f77fd7 16 0x13002013a0139013802240223020a0c]⟩,⟨2,0xf25bb9f610b4fc245310,0x1002010100110,[.raw 2 0x1ff77d7 12 0x13002013a01390138020a08]⟩,⟨2,0x33eaf58b0747752d7d46,0x1001010100210,[.raw 2 0x1f777f7 16 0x13002013a01390138012e012c020a0c]⟩,⟨2,0x3901a98f9fac644b1f5a,0x1001010101210,[.raw 2 0x1f77777 16 0x1390138013006013a012e012c020a08]⟩,⟨2,0x43b51be3cd71b141e014,0x1101110020,[.raw 2 0x3f5d5ff 21 0xf3805350a300f2d0a240a22041f061d1911013902]⟩,⟨2,0x6e6f104a817f6a244724,0x100100111200,[.raw 2 0x37df57f 23 0x12b0205380536053305320f31052d0220041f040e1413]⟩,⟨2,0x2b942b6a02f18555a4e4,0x2010110101100,[.raw 2 0x3dd775f 14 0x1390138013206013a0139012d06]⟩,⟨2,0x8becc79288a1deb9db2e,0x1010210100100,[.raw 2 0x1df77df 12 0x13202013a01390138020108]⟩,⟨2,0x153c8551de5328212258,0x101201010001,[.raw 2 0x377ddfd 25 0x13a0214390a38053505320a2d1e24021e021606140a0a1e15]⟩,⟨2,0x6791f381a922507837c4,0x2101001010011,[.raw 2 0x377ddf5 14 0x13a0139012d0601390138013206]⟩,⟨2,0x48c66d9c204558250fe,0x1101002010011,[.raw 2 0x177fdf5 16 0x13a0139012d06013902380132012e08]⟩,⟨2,0x2c6fac0bd7bd3c1fcd3c,0x1101001020011,[.raw 2 0x177dff5 16 0x13a0139012d06013901380135020a08]⟩,⟨2,0x2921d2a35b7d473c70b6,0x110101010201,[.raw 2 0x35dddfd 16 0x13a012e012c020a0801390138013006]⟩,⟨2,0x3e7ace0528d05427f742,0x110101011201,[.raw 2 0x35ddd7d 16 0x13a01390138012e012c020a0c013002]⟩,⟨2,0x6881b3e11c6926de4f80,0x1110010020111,[.raw 2 0x15f7fd5 23 0x14390f370a350a34052e0621021d0416080d1e13013802]⟩,⟨2,0x7fc3ca5ce8b6e9b6c110,0x1001011020011,[.raw 2 0x1f75ff5 8 0x13302012b020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2951.length) := [(0x7a05f70bfee6b1715838,3,40),(0x44af063716af5db3f192,10,40),(0xaad0020678475bdfcb38,14,45),(0x12295768ebf4f9df90154,14,57),(0x610c61a0dd24137bb5cc,15,44),(0x45764ef85a11655f342,16,53),(0x71b30f6c401619cd5108,16,57),(0x1b838229916fee9b02618,17,35),(0x16f41fac1452b0a435ec,17,55),(0x17e61a46d3b70042447c4,18,35),(0x1484bd42cfdf976126b38,18,43),(0x1df8599a7dc713fc17fc,19,58),(0x20b9805fbe86d43c4460,22,22),(0x32db4744fede81c57466c,22,47),(0x429a60ed3d3ad1d94468,22,50),(0x75566733afadeb4f916,23,55),(0x6be9fb84c7a459f66a08,24,35),(0x26b28326e936c1d1b4d30,24,45),(0x1b7c1a518743979640ec4,24,53),(0x8f33fc7313a2be68f39c,25,44),(0x75dc43fd832d66335ca2,25,49),(0xc6e10c59605418315cec,25,51),(0x258d614be1e599ff76dca,25,58),(0x2df4ae81c8433cd11239c,26,36),(0x137dff85cfa77d12db84a,26,55),(0x16d8f6490cc83801e0dc,26,57),(0xbf15591eecf61000a7e0,27,35),(0x2ac9aea5bb3771fe0f162,28,56),(0x10f4219bb2c68070d7aa,29,40),(0xaa2b0612280675baea50,29,46),(0xfc24018ba51cfba28972,29,56),(0x104927563bce82a018ca,29,58),(0x1506f6cc1ec7c92015870,30,49),(0x54e810417414168e30bc,31,31),(0x8381c0e538d90ac41db0,31,53),(0x1b69c2e1a42c3ebdcbe8,32,44),(0x1355b74a855c5795b26c2,32,55),(0xfaec786d269a50343bde,32,56),(0x23d20f732a4d67b803c86,32,58),(0xffa0de390467ae548af8,33,35),(0x52594febcc6dab51a78c8,33,36),(0x18bc1c2b2568900d67c04,33,47),(0x6feca63731ade2b22360,35,38),(0x7a0d689f51e6db1c57b2,36,38),(0x2bbf2928cd631274c6a8,36,41),(0x2543f1030dd994458ee6,38,57),(0x1c55532509bd70e6b5b,39,48),(0x476d79676749a4bf2b93,39,49),(0x1027891438d62ac8f646,39,51),(0xaaadd782519ecbd2ea3,39,53),(0x5262054038d258d452fb,39,56),(0x579bb867cbfe787b1ef,39,57),(0x56ed350ddefb49e6bd42,40,47),(0x49d5de45fc18585e600b,40,53),(0x99c4d0715d5cf215bd0,40,56),(0x83e0576373cb4d8c3de,41,56),(0x2a7602bd64ad8923fef5,41,58),(0x34d3a2639ab7df97231e,42,46),(0x9eaff8a68344b8f18c5,42,53),(0x789a99702fbfcb2f8078,43,55),(0x64c5acba8003e2ea15b7,44,44),(0x9eba220f539e0a3743c7,44,53),(0x1fa0b1350c720dedf9798,45,51),(0x397a2510cda237c9ec2e8,45,58),(0x3dddd0caaa1e2ff8f161a,48,48),(0x23ca8bb67b1b8dc5127d6,50,50),(0xd24d033be9cc917eadeb,50,53),(0x1df0aa752525e09e7808f,53,55)]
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
theorem conclusion : AffineWireTree.Solves t2951 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2951

namespace W113Vega13.C00.N2955
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2955
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2955.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x1fc17fc733ac3999c314c,0x1001010100120,[.raw 2 0x1f777df 8 0x13002013c022404]⟩,⟨2,0xec969da679656b45b728,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c02053c053805350534052e021f021d0216040d0f13]⟩,⟨2,0xe312fb55638ddf677678,0x1000100110200,[.raw 2 0x1fdf5ff 25 0x13702053c0a3805340531052e052b041f0216040e0a030f15]⟩,⟨2,0xebcb0507db134ebfa9f8,0x1020110100100,[.raw 2 0x1fd77df 6 0x13202013c02]⟩,⟨2,0xca9b0e227d0fdad82530,0x1102111000,[.raw 2 0x3f5f57f 8 0x13802012e020c04]⟩,⟨2,0x9f04e5d3f0cdf281b0ac,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x139020c04012e020304]⟩,⟨2,0x28828d1b6e0a69aab908,0x1001120110000,[.raw 2 0x1f5f5ff 14 0x13801340131022408012e020304]⟩,⟨2,0x965a180ce8d1dbca8768,0x1001102111000,[.raw 2 0x1f5f57f 8 0x138020c04012e02]⟩,⟨2,0x3ddf4fb452c340ffa378,0x2101110000,[.raw 2 0x3fdd5ff 10 0x139020131020b020306]⟩,⟨2,0x2fe8d6524691a1c6bf5c,0x100100111200,[.raw 2 0x37df57f 23 0x12b0205380536053305320f31052d0220041f040e1413]⟩,⟨2,0x88315b460c2abf15a138,0x100100121100,[.raw 2 0x37df75f 10 0x12b02013c0133013206]⟩,⟨2,0xaa1d01f4d722c63f414,0x1101210000,[.raw 2 0x3f5ddff 12 0x13902012e0222020c020308]⟩,⟨2,0x4ab8eb593dc998251ab0,0x1101211000,[.raw 2 0x3f5dd7f 10 0x13802012e0222020c06]⟩,⟨2,0x3a94a9ebe00e11e44d48,0x1001010120100,[.raw 2 0x1f777df 16 0x13801340131012e012c0a013c022404]⟩,⟨2,0xd19c2a758c9b1abf9e0,0x1112010001111,[.raw 2 0x15f7f55 10 0x131020b020306013902]⟩,⟨2,0x3a3cf8f957dc9dc7274c,0x110101021011,[.raw 2 0x35ddf75 16 0x13c022404013801340131012e012c0a]⟩,⟨2,0x250657efa4b308875f58,0x1110010201111,[.raw 2 0x15f7f55 12 0x12e0222020c020308013902]⟩,⟨2,0x92673333bdb07c8ba290,0x1110210000111,[.raw 2 0x15f7fd5 10 0x1310224020b06013802]⟩,⟨2,0xb65e0d34c8abe4e81b94,0x121001011011,[.raw 2 0x377dd75 6 0x13c02013202]⟩,⟨2,0x24bd5a557b596998dc30,0x1001011020011,[.raw 2 0x1f75ff5 10 0x13302013c0132012b06]⟩,⟨2,0xcf8664551b43374e2b0,0x1011011020011,[.raw 2 0x1d75ff5 10 0x13c0133013206012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2955.length) := [(0x33d5da4bda66fe0f2fa70,3,13),(0x7615c8d3f54c696b079c,3,38),(0x7be7032015988b50e3ac,13,51),(0x1940b4aa32c6b5f776890,13,52),(0x21ceae49b25263b43bb3c,14,46),(0x22b9bbf6487aca3649938,15,36),(0xe6e42515bc731d97754,16,43),(0x12d78b048568bb5028168,16,47),(0x33d3ae59a1c314a37e8c,16,53),(0x2d425aa6f3bd0c10efa4,16,58),(0x44469277871a6924184c,17,52),(0x9d83f7878a5a15a8ba20,17,55),(0x1646f196976cb4f4f98c0,18,55),(0x1c56b4207fdd986f98858,20,34),(0x25f636acde32d06d39208,20,36),(0x740b9da58ef609f226e0,22,50),(0xcb08ff2545c546edc124,22,58),(0x100eb7230551cb51145db8,24,35),(0x33677b30bd11487063e84,25,49),(0x1c1c4d881e885bdd8eec0,25,55),(0x48db3f600434baeb6d090,26,36),(0x1ed6fb0a7cffc976c5f8c,26,52),(0x7b0d8b2c7c3555acf3ea0,27,36),(0x1eb1a60a31063c206dec,28,47),(0x907c7cd80c5f54f787c8,29,29),(0xfc638e26d00de03cf850,29,31),(0xb0797982b62b1f340694,29,47),(0x1e8e98ec40ba0ef20516c,29,60),(0x19e856eadfe6cdbe90858,30,57),(0x6a8b7e65d4cb549d9f70,31,31),(0x10c3cb82cad95de91abcc,31,50),(0x1dad6d40366d7a8d75d18,31,53),(0xbb577e0055bc26b7ad58,32,52),(0x4d01d657da2d1e76c0e4,32,55),(0x3bdb9363e0b0338eca308,33,36),(0x1881eb2d18c947e60cab8,33,52),(0x108b851febf91f18f5804,34,58),(0x6f6d868aaa6f93911818,35,39),(0x106d5b7d829e098862dac,35,42),(0x51214ae5ae2e2c6f448d4,35,49),(0xc29bbf0b00af8990313b0,35,58),(0x52820a803c131bb683d8,36,38),(0x2673ecf91aed5a0fec8,38,52),(0x80d8ae921474933cf20,39,48),(0x119b74c320ab0afd9348,39,53),(0x178cff2dc7a5c417b130,40,47),(0x42aecb7c6fffe30caf0,40,56),(0x28361f29b984be4179ea,40,57),(0x4ba845d07ef7a5ff9aca,41,47),(0x12a5a8f6ee90b576b4d4,42,46),(0x5549ba8db13bec56c88a,42,48),(0x65590967364d00dd800,42,53),(0x32e0ebf0895d32c49448,42,55),(0x28ba326e76fec51b65912,43,53),(0x3c649eeee2d4fc463006,43,55),(0xb0354cf6b45575f17fc39,44,44),(0x1beb28738ef57ceb852d4,45,52),(0x7a7c36765fa2f51efdfca,46,55),(0x19794b229b3d83ab9da46,48,50),(0x27e5a99c5ad57e5b7b108,49,59),(0x153ae1fdf737b493524b2,50,50),(0xd6914b6f3a07f7715f32,50,53),(0x20f257b76c63a997b75ec,51,51),(0x1566cc4540b47d53e9d2e,51,59),(0x2e8e8f71a4cab45259752,52,54),(0xa4ecf82eaa488ca0ea8c,53,57),(0x543af77d48cbf6e78c52c,53,58),(0xe7a8a8db616c1c73e0b1,55,55),(0x3d9b83a0f0a896435289e,55,59),(0x170a34c33850de4f4bac1,56,56),(0x7a13e849fb84ac90122f5,57,57)]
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
theorem conclusion : AffineWireTree.Solves t2955 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2955

namespace W113Vega13.C00.N2956
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2956
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2956.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x187fa54c81ca,0x1000210100100,[.raw 2 0x1ff77df 17 0x13c02012801270a21181d0a1a46033c0d]⟩,⟨2,0x5b23ac7c8ae,0x1000210101100,[.raw 2 0x1ff775f 24 0x13c020304012a01290128012701261421461d141a01af11]⟩,⟨2,0xe523147ebd6,0x1000120100100,[.raw 2 0x1fdf7df 21 0x13c020538053505340a2e041d0216040d32030f11]⟩,⟨2,0xb4f6c1f5a6c,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x13702012e0209020306]⟩,⟨2,0x164d2292cb54,0x1000100120100,[.raw 2 0x1fdf7df 21 0x137020538053505340a2e041d0216040d32030f11]⟩,⟨2,0x1045309bf48,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c020538053505340a2e041d0216040d14030f11]⟩,⟨2,0x137bee1ec2bc,0x100100111200,[.raw 2 0x37df57f 23 0x12b0205380536053305320f31052d0220041f040e1413]⟩,⟨2,0x153c3bbac1d8,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13902012e020c020306]⟩,⟨2,0x233a302c6d0,0x1201110000,[.raw 2 0x3f7d5ff 12 0x1390201310224020b020308]⟩,⟨2,0xd3747ae3cb0,0x1101210000,[.raw 2 0x3f5ddff 12 0x13902012e0222020c020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2956.length) := [(0x17ce3287036c,3,41),(0x1b684cf9c2dc,13,35),(0x1a78b78fc59c,14,43),(0x5c76bd95700,14,46),(0x12d3e4018950,17,43),(0x2306f0dd5684,19,35),(0x19ce1e25efd0,19,44),(0x8b4506ee5404,20,35),(0x13534bd65626,20,44),(0x1f595609eaf6,21,55),(0x1c57977ebcfa,21,60),(0x180cce284a90,22,22),(0x2455c6c2ff18,22,29),(0x18f74478e530,22,31),(0x4580cef0e88,22,33),(0x4ef3e76643b8,22,43),(0x8908f9da008,22,56),(0x498bbba71fe4,23,35),(0x54470ead31e,23,44),(0x5ee81885e8c8,24,35),(0x26e4fb45fb9e,24,60),(0x1eb25a69dd9c,26,35),(0xa12f48abf4a,26,44),(0x1992fefe6d3e,27,60),(0x16dea1c4c976,28,44),(0x2dd3e2eeb2ec,29,29),(0x26faa95a32c4,29,31),(0x13abb747c988,29,33),(0x452505516d68,29,34),(0xd387a715d5bc,29,35),(0x29c807bf7b9e,29,53),(0x896eef3b3fc,29,57),(0x8cfc6d9466e,30,44),(0x17478c93d890,31,31),(0xe790031dcce,31,49),(0x5eff63eb2be,31,56),(0x1689c9abde98,31,57),(0x210add72f4da,31,60),(0xd0270ebe5a4,32,44),(0x4d06c37326b8,33,43),(0x145d4ce4aab2,33,44),(0x260cbcf90792,33,56),(0x3d7b7c3f28ea,33,60),(0x11e06a92aaf16,34,53),(0x69287871ed0,35,40),(0x5fcea5da83a,35,41),(0x1c087ac8391cc,36,53),(0x76755f010e,38,60),(0x1ee514ca1a8,39,43),(0x6cb12f16c6d,39,46),(0x7465bee33ad,39,49),(0xbcaa6df8d2,41,44),(0x7465bee33ad,42,57),(0x3045f07bc968,43,54),(0x4b26855808d,43,56),(0x4c70f9d18047,46,49),(0xa9d4d99396a5,46,54),(0xb5defa430be5,49,54),(0x6ec7d4e8a62e,49,60),(0xb9176471a5e,51,60),(0x65cf1de46fef,52,53),(0x12262f481a54,53,59),(0xf9daecb3503,53,60),(0xda2b58d3408d,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2956 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2956

namespace W113Vega13.C00.N2957
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2957
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2957.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x4e77c15f95a6781a056c,0x1000100121100,[.raw 2 0x1fdf75f 32 0x12c02553b3c3805350534502b012846231a1f0a1e0e1d0a19520d0a0301b41b]⟩,⟨2,0x26f3cae0e47baca0b0c,0x1000100110200,[.raw 2 0x1fdf5ff 32 0x13702283b28380f34372e192b01270a1f061d0a1c0a1a200e040d01dc03781b]⟩,⟨2,0xb68a7b8b49c515da56e,0x1101210000,[.raw 2 0x3f5ddff 12 0x13902012e0222020c020308]⟩,⟨2,0x15ff912a0207def79f9a,0x2101110000,[.raw 2 0x3fdd5ff 10 0x139020131020b020306]⟩,⟨2,0x217aaa05dd87ba7c4f8,0x1201110000,[.raw 2 0x3f7d5ff 12 0x1390201310224020b020308]⟩,⟨2,0x1ac92356edbe3b88b228,0x1201111000,[.raw 2 0x3f7d57f 10 0x1380201310224020b06]⟩,⟨2,0x3cfc3b93a609bea75508,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13902012e020c020306]⟩,⟨2,0x16ecb157717f42cf07e0,0x100100121100,[.raw 2 0x37df75f 8 0x12b020133020a04]⟩,⟨2,0xbda8d973766d43149b0,0x100100111200,[.raw 2 0x37df57f 23 0x12b0205380536053305320f31052d0220041f040e1413]⟩,⟨2,0x19cb15724749f59ad8cc,0x1001001211001,[.raw 2 0x1f7dd7d 30 0x136023c3b643937351e347d2e1e2b012a7822021f081e221d6210028919]⟩,⟨2,0x1c2a61ae1f86b8f122e2,0x1110010201111,[.raw 2 0x15f7f55 12 0x12e0222020c020308013902]⟩,⟨2,0x1b152cd88317322301a,0x1110210000111,[.raw 2 0x15f7fd5 10 0x1310224020b06013802]⟩,⟨2,0x10a243de272ab47417c0,0x1001011020011,[.raw 2 0x1f75ff5 8 0x13302012b020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2957.length) := [(0x17c71f17b787b61cf0150,3,15),(0x80c278b7b0a1514330c0,3,30),(0x1820caf4f48c573ab74c,3,33),(0x8b485d5c1b491e8c0ca2,3,41),(0x376c786bfb849a17c8e,13,29),(0x5ef29104fe64a13958,13,52),(0x1056c4d03a4336999e90,15,44),(0x23ff4fa42fa93d54fc72,16,29),(0x41455c79839e37a9d084,16,35),(0x62ac5b0cee8511caa548,16,36),(0x3db91cd5ec03d18f3770,16,43),(0x684414f681c642e57a8a,16,45),(0xf9b8813bafd65779444,16,52),(0xe57498f1f7e73bea7c20,16,59),(0x1462505165c4bd9f6a2,19,29),(0x29c43d4c5b6f034cc26,19,59),(0x13f8f9d90e66fb17c050,20,35),(0x3a8047b9143b1d17f00c,22,44),(0xa6d0e5fe1339353e8cc,22,52),(0x2280084ca2d4188e978,22,55),(0x77b72e997f8fdba8084,23,45),(0xff32ec7f799a4891be,24,45),(0x6c87562d7a31d07e37b0,25,59),(0x2777c653e7b966e29cb0,26,44),(0xe4cf354d1321453e9bc,26,45),(0x199bdb3130f9765518ee,28,52),(0x20a5bc529d2607533d48,28,55),(0x27aac2638267acdcefaa,29,29),(0x11430a278606936ad574,29,33),(0x5b6d5871a4626a98c48,29,34),(0x1fd234b49ad126cd42226,29,35),(0x32f72ba51e99c8c977d,29,40),(0x25b1d4c50b31e94ffa3,29,41),(0x7e7044e6f4c6aa6b4a6f,29,46),(0x21c984d0820e516c71f5,29,52),(0x1aa10435149b9fd6da46,30,44),(0x4c5f6d8978bda80b6cca,30,59),(0x4a750de375b1a24aef78,32,34),(0x12d6828abedfc36871a,32,39),(0x34da7df75ab718e01c36,32,44),(0x12f7147ff706dbf8ab3e,32,50),(0xccb1e37c520d636201a,32,52),(0x7e048444e1e6944da384,33,58),(0x82f71c04c21d7c809b56,34,43),(0x2af1a9853790bb5e5812e,34,59),(0x134b513de7efee5f52f4,35,39),(0x11eb8b3d5ecc3ed49ced8,35,50),(0x2e35647a019ba4a7d408c,35,52),(0x3700313710b57557ee408,35,58),(0x550b457f4d40d6b41c96,35,59),(0x11fae54c9f1633c61e558,36,36),(0x89e5473f828d8837880,36,40),(0x5d8be9d698c8609d2b14,36,41),(0x19dba25da84fbcf60d4a8,36,53),(0xc5a5fc8c5f67e9976da,39,43),(0x1a16c93297335dca2ed,39,54),(0x175b356b2c27701b68,39,57),(0x26126ce6a7acc4601c,40,40),(0x46fdf1b1faef39e58a8,40,45),(0x12c8ea194988284703c,40,52),(0x1542c6efd999e86b8f1f,40,59),(0x5efb446c1af056a6d16,41,45),(0x1b1d34cb73c1e1a255cf,41,52),(0x9f1116777db84afdac6,41,59),(0x1ef66b3067cf77d0588,42,45),(0xfd4aa3c0bba86805009,42,55),(0x55b8bc2afb5acf99723,42,59),(0x21d81bd76aefef1c289a8,43,44),(0x66fc262b6c9cf4a5c50f,45,47),(0xafbac2589fac7864181b,45,49),(0x8ebc0a8bedc075f3b87b,45,51),(0x55475ea98ed0b14cf715,46,58),(0xf22e8545a431875dd727,47,58),(0x20974d83a14a48d5c45d,52,52),(0xdc4c9ebf92431c32126,53,58),(0x12c935298416d8ef57b0,55,59),(0x46be75e75f72fc9b9c1e,56,56),(0x22a2d1e78ae44289d6b0a,57,57),(0xac368f5a44f985f245eb,57,59)]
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
theorem conclusion : AffineWireTree.Solves t2957 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2957

namespace W113Vega13.C00.N2958
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2958
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2958.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xc87c4e4cf154b4,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13902012e020c020306]⟩,⟨2,0x181df77542b51a,0x2101110000,[.raw 2 0x3fdd5ff 10 0x139020131020b020306]⟩,⟨2,0xa395c96b165fae,0x2101111000,[.raw 2 0x3fdd57f 8 0x138020131020b04]⟩,⟨2,0xf6d3b62366d64,0x1201111000,[.raw 2 0x3f7d57f 10 0x1380201310224020b06]⟩,⟨2,0x4f3cbec31eb580,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x139020c04012e020304]⟩,⟨2,0xf2b3574b42602c,0x1001020110001,[.raw 2 0x1f7f5fd 27 0x12f02323a1438142c01270a241a1f0a1d0a180810080d3c035f17]⟩,⟨2,0xb175a1a5c7416,0x1001020111001,[.raw 2 0x1f7f57d 31 0x12f020304283a1937143505340533053202270a24161f0e1d0218060d5a19]⟩,⟨2,0x706abc65a87f24,0x1000100120100,[.raw 2 0x1fdf7df 17 0x137021e3a052f01280c1d0a1a46031e0d]⟩,⟨2,0x369da8b9b5efbe,0x1000100121100,[.raw 2 0x1fdf75f 17 0x12c021e3a052f01280c1d0a1a0a031e0d]⟩,⟨2,0x285ea5634b8ca,0x1000100110200,[.raw 2 0x1fdf5ff 25 0x137020a38053405310f2e052b021d021b0216040e32031415]⟩,⟨2,0x38ef2cae80310,0x100100121100,[.raw 2 0x37df75f 8 0x12b020133020a04]⟩,⟨2,0x1d337880a40196,0x1110010200111,[.raw 2 0x15f7fd5 10 0x12e0222020c06013802]⟩,⟨2,0x513638d07625ea,0x1110010201111,[.raw 2 0x15f7f55 12 0x12e0222020c020308013902]⟩,⟨2,0x134ab55bd328a8,0x1101001211001,[.raw 2 0x177dd7d 16 0x136020b04013a01380131022402220a]⟩,⟨2,0xf125b7e1f5830,0x1112010001111,[.raw 2 0x15f7f55 10 0x131020b020306013902]⟩,⟨2,0x1d52c6ac9d8956,0x10110200110,[.raw 2 0x3dd7fd7 16 0x13a01380131022402220a0136020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2958.length) := [(0xa1a7c6bd3f24ec,3,26),(0x3be1c4ddddc5c40,3,28),(0x1601ecacdc6bcf0,3,30),(0x61bbad99cf90c,3,40),(0x11d387537d9c30a,3,41),(0x303cffeba0d86d2,13,49),(0xca8568a7c40e7c,13,55),(0x1bdd23277c91900,14,49),(0x67fa747fbd0d70,14,52),(0xa7b429e660040,15,29),(0x46fb83529808dc,16,29),(0x130c3c1bbb60da6,17,55),(0xf9426745b57640,18,52),(0x1419cfb2fbdd008,18,58),(0x2af64d63cef17c,19,29),(0x12001bf864822f0,19,44),(0x3346fa3ab09e20,19,52),(0xe20b4c9938513e,19,55),(0x4a810bec4f22e44,20,34),(0x13374ac2b4a16c4,20,47),(0x2f2bfb803d105f4,22,44),(0xcba2ab9337dac2,22,52),(0x19bcf6be82c6ad0,22,56),(0xfa99a9f48ff84e,24,45),(0x26919199d37362,24,47),(0xf83b6a90dde918,25,36),(0xce6733ba906e6e,25,44),(0xa3d7a41c6458de,26,44),(0x3288c601b2d95a,26,49),(0xf463aafc32240e,28,44),(0x8c8fd624b7b9c2,28,52),(0x3f11342bbdf558,29,33),(0x1a83e51adbdc40,29,34),(0x7b3a4284f215238,29,35),(0x2912b4273138c6,29,41),(0xc3913274928596,29,43),(0x20807f4c5c467c6,29,46),(0x20305f75f914d24,29,47),(0x4f577e822bb4,29,52),(0x73f46bf6d3fcdc,31,45),(0x19d1ea2e5b96258,32,44),(0xc5f12729573426,32,49),(0x4465d46d1192a2,33,44),(0x129ef2654ad8d76,33,52),(0x85030e86cb9d9ac,34,34),(0x1d7714f17020db8,34,36),(0x2f7751397d24bcc,34,50),(0x8335a1134d3e8d6,34,58),(0xdd1dce817ef3ec0,35,49),(0x1405afec4bf5117a,35,52),(0x19a78b2ca1a298,36,41),(0xa9062f4fabdf4ba,36,47),(0x2d4ce7f2a38663a,36,50),(0xbdd6ed580ae85a,36,53),(0x59b2a01091dab26,36,58),(0x10f05913437998,39,57),(0x432540af43ede5,39,58),(0x15c7d6486879a9,40,51),(0x19b307e94f71e1,40,56),(0x24fdf2a3df996d,40,58),(0x16d6fc7988d20dc,43,52),(0x16c052d1be113c3,45,48),(0x145cd8d105beba7,45,51),(0x2558cfc3641868,45,55),(0x2c673830a043566,46,49),(0x1f5b95faf723688,47,51),(0x50c2da0c0000894,47,52),(0x641449d947c331,47,53),(0x914ecd1a091de9,48,50),(0x42680e494671e6a,48,58),(0x1d8712a70a1011d,49,54),(0x2be025f77f87a7f,50,53),(0xf32bcc4e16073a,50,57),(0x3507462431c0567,52,54),(0x272682d365dc10,52,55),(0x4a9b9739d533e91,57,57)]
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
theorem conclusion : AffineWireTree.Solves t2958 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2958

namespace W113Vega13.C00.N2963
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2963
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2963.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x152045bce03cab39a2b154,0x1001100110200,[.raw 2 0x1f5f5ff 10 0x137020904012e020304]⟩,⟨2,0xadf140cbd0ccd464a9f92,0x1000010101120,[.raw 2 0x1ff775f 24 0x13c020304012a01290128012701261421461d141a01af11]⟩,⟨2,0x12b52c5f521bcbe2f8c0e0,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012b020604]⟩,⟨2,0x16937657f3e301063403c2,0x1000200110100,[.raw 2 0x1fff5df 31 0x13702323c6439193419334b31032807273224461f501d141201fa0301e119]⟩,⟨2,0x44a5095183da75c6cdc42,0x100100111200,[.raw 2 0x37df57f 8 0x12b020131020604]⟩,⟨2,0x92147e206568e07861eba,0x1000100210100,[.raw 2 0x1fdfddf 34 0x13702193c019639143846360128082702b623481f461d0c160c121410160d01e61b]⟩,⟨2,0x797f24cf5711630d2c1bc,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0x68e60ad4e7342457d0b7c,0x1001010210001,[.raw 2 0x1f77dfd 31 0x12f021e3c05380a36052c052b012702210620061f0a1d061c021614031e1b]⟩,⟨2,0x32f9e896a564589ac8142,0x1111001020011,[.raw 2 0x157dff5 25 0xa3a0a380534052d0220041d0212020e140314130135020304]⟩,⟨2,0x19c8f66dff9727143a89e6,0x1000020100110,[.raw 2 0x1fff7d7 25 0x13c023239032802260a211e1f1e1d14180a0e0a0d32037d15]⟩,⟨2,0x130dbde1473184144e951e,0x1000020101110,[.raw 2 0x1fff757 30 0x13c0203044b39193819374b35193306280426281f501d0a18280e01e117]⟩,⟨2,0x4adc541b74cff035afc52,0x111011200011,[.raw 2 0x3575ff5 35 0x1c83c02f73902f72e052a02290d28142705ee23321f01e61d3216321305ee19012c02]⟩,⟨2,0x596ecd1bbb752becfc414,0x101101210001,[.raw 2 0x375ddfd 36 0x323c643b32391935192e642b012a022802270a1f321d141b1e1201af1b013c020a020306]⟩,⟨2,0x160731aa1c2880aa5a011e,0x110121100,[.raw 2 0x3fd775f 25 0x1350203040a3a0a380534052d0220041d0212020e14031413]⟩,⟨2,0x3f3d6d980160448a64232,0x110110200110,[.raw 2 0x35d7fd7 29 0x193c0f3905340a32052e052b0a220620021e0c1d081b0c102d19013602]⟩,⟨2,0x8b3d1e359ebe9ff8c49c,0x111101210001,[.raw 2 0x355ddfd 27 0x1e12f0b2a0229022614215a205a1d6e1c141a03f413013c020304]⟩,⟨2,0xf91a0861cf0284013aa,0x111121010001,[.raw 2 0x355ddfd 30 0x4b39193819374b35193306280426281f501d0a18280e01e117013c020304]⟩,⟨2,0x368cbb328c2ddd4954b50,0x101001210011,[.raw 2 0x377ddf5 25 0x53c0539052d052b0a23021f041d0212020e0a130132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2963.length) := [(0x15f695d96b0351ad542ee4,13,18),(0xd145ff9d2c7a5955e40d4,13,29),(0x15a0187699a39bbc67a9c,13,40),(0x3ce06c6c012397e2856e4,14,18),(0xea6fa8dc3b138bf31a128,14,22),(0x26d281c36b67e445f0c0a,14,39),(0x21dffe7b1f0f5407c7eaa,14,40),(0xbd35610a73aa8060bde0,14,42),(0x1503d09ac4fff5afb307b6,14,54),(0xd8dc553ea043eaeae16c4,15,44),(0x105d0cad643cdad582a0c8,16,56),(0xc27916eb1e1796e676fc0,17,18),(0xe2de810d84c168523b00,17,55),(0x2b393ceb5129649ae67d4,18,18),(0xba84accfb1ba9769668a4,18,59),(0x1be2a3c8b79cd48fb4c940,19,55),(0x102d21e9c01fb9afe08f44,20,24),(0x2c0605eca3fe9127969c8e,20,57),(0xe7fc6db3a2e238626b0,22,40),(0x7dabd7ef500cb94c2b202,22,49),(0x1b5c4e8236b0b32dba7e2,22,56),(0x85cd9a4b4446f3bfb49a2,23,49),(0x2778668bf87e1451c2c4be,23,57),(0xd65f252afe73b008f5478,24,57),(0x19b107e4e110ad7ba1cb2,25,49),(0x36625921c313a95bcaa32,25,58),(0xa6fe040a05d6a0ad08,26,40),(0x2d50c739393d939b528d6,26,56),(0x2c26514e20399d456cbdc,27,31),(0x264a5ae25fa4d40ce7ae,27,39),(0x332efc1c0ee18b76017a22,27,57),(0x22afe23ecbd107891b9ae,28,38),(0x1626426bb6452eb8d96922,28,50),(0x1f75f9cadc433a07b65dfe,28,55),(0x2227e586c9eeb6c2271018,29,29),(0x3582b410fd8ddb18d1862,29,38),(0x391c285fe50cf178eaace,29,39),(0xfb424555328718818a98,29,41),(0x197520f1e41aadfc4dd24,29,51),(0x1bbbeaa459763590f55edc,30,31),(0x736bdc5f79cd31b7a77d8,31,31),(0x1369412e054bf2ff1149f8,31,32),(0x485763650bb3437add5fe,31,42),(0x134bf833c5e3676d8f052,32,39),(0x429be20edf277819cddfa,32,40),(0xea97cf7bbbd2d6510a404,32,50),(0x2a4adf0b9cce882d9ab30,33,40),(0x47a5c75ba339a9e35d730,33,52),(0xa1f11db7fa88ae08405a4,35,40),(0x9775c5e1a5141ed63f7d8,36,38),(0x8c37e295a09aece6782d,38,39),(0xc83c49ece6c5ed76e9c4,38,43),(0x9488998a010c0212529a1,38,44),(0x5111121e86124305b7d77,38,57),(0x118690b8c1a066bb332a51,38,60),(0xdae1742a508dd887b3e4,39,43),(0x3fd75658f1f6072ba506,39,57),(0x47d8f9b7a601bafef169d,39,59),(0xd8f69e42f78814a32664,40,46),(0xbacd4c84ad3fa0b1197fb,40,57),(0xd6beccfa901c76aadd1a,40,58),(0x2a3755b8f4b0e5344851f,41,44),(0x42f37d8c350c7afc1ce0,41,51),(0x743e4169fa69968ddadf,41,52),(0x3675d3af726be9f007624,41,56),(0x4bfb852edc919ccac8ed,41,57),(0x270bc611c3ba215004fb6,41,58),(0x30c3535ef9b688788fc26,42,49),(0x34ae03603c88feecab6c,42,50),(0x1c525d45944b6e7878c71,42,55),(0x4e0354f67cfbcb5f6d557,42,57),(0x2836d4de29204ce9678d1,42,59),(0x2373e5a2c87cce0952210,42,60)]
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
theorem conclusion : AffineWireTree.Solves t2963 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2963

namespace W113Vega13.C00.N2965
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2965
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2965.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0xb9a827c99e16094fb75664,0x1001010101120,[.raw 2 0x1f7775f 27 0x1300203040f3d0a3b0539052e32240a23022102200e1d02192315]⟩,⟨2,0xeb3243e982b4083ebbeb44,0x1001010121100,[.raw 2 0x1f7775f 44 0x193d23390a370a3605300f2d0221082012180c0e3c150f3d0a3b0539052e32240a23022102200e1d02192315]⟩,⟨2,0x147fcc50c2ade19e1d9dae4,0x1001100111200,[.raw 2 0x1f5f57f 10 0x13c0130012c06012e02]⟩,⟨2,0x15b52bd8b84b5566a70ba50,0x1001001210001,[.raw 2 0x1f7ddfd 23 0x13b02053d0a3905350a2b081e061d021b04160a102813]⟩,⟨2,0x1709db3ccb46bac90d1df0c,0x1001010120100,[.raw 2 0x1f777df 27 0x13d013c013b013501300a0a3d05390a3614240221021e061d0f0f]⟩,⟨2,0x13f3515a5004fe4cf686b34,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012b020604]⟩,⟨2,0x41749f217e833b95416d454,0x1002010100110,[.raw 2 0x1ff77d7 6 0x13002013c02]⟩,⟨2,0x2fd4aae93dd9aa4b9ced98,0x1000210100110,[.raw 2 0x1ff77d7 8 0x130022404013c02]⟩,⟨2,0x3754d8a13d69a35c9fd36e8,0x1001001120001,[.raw 2 0x1f7d7fd 37 0x13b0210ff3d05d53906a0353233192d1629032804b02102981e04ec1d04a6182810119819]⟩,⟨2,0x2581b0e6d2bf2a542c34f78,0x1001010120001,[.raw 2 0x1f777fd 19 0x12f02053d052d02210220021f021d02180a0f]⟩,⟨2,0x1b8e123a285b9948b491b58,0x1020110101100,[.raw 2 0x1fd775f 23 0x1320203040a3d053b053905360530052e0220081d0f11]⟩,⟨2,0x69ac641e03f8322cb8fd74,0x2001010100110,[.raw 2 0x3f777d7 12 0x13002013d013c013b022408]⟩,⟨2,0x1455f9d9cbb65d7bf06f674,0x1000200110100,[.raw 2 0x1fff5df 34 0x13702643d01e139193632334b3102280d27019624641f781d0a170a16281202de1b]⟩,⟨2,0x2b41f02d19124c1709c52c,0x100100121100,[.raw 2 0x37df75f 35 0x12b024b3d04d83a7d3901af35019633323204280626781f3c190a163c14780d06b91b]⟩,⟨2,0x40890b2f50858ac7c0b9374,0x1000100210100,[.raw 2 0x1fdfddf 37 0x1370201e13d03c239012907281b270a9423028e1f01fa1d141c5a195a165a120a0d07841b]⟩,⟨2,0x1cbc766e0dc1dc5ce09cbc,0x1101110201,[.raw 2 0x3f5d5fd 21 0x5390a370a3605300220021f021d041b0a11013d02]⟩,⟨2,0xa4ed580e3a8aa570881e8,0x21101110001,[.raw 2 0x3f5d5fd 19 0xa3b053905320220021f041d02140a0f013d02]⟩,⟨2,0x509c1ac5887b2b89a4f1854,0x1110010001210,[.raw 2 0x15f7f77 21 0x13d0205390a370a3605300220021f021d041b0a11]⟩,⟨2,0x9ed5afe0d03c18dacd0c8,0x1011011020011,[.raw 2 0x1d75ff5 35 0x4b3d04d83a7d3901af35019633323204280626781f3c190a163c14780d06b91b012b02]⟩,⟨2,0x45f3f9a3bc782b5dc4dd50,0x110101011201,[.raw 2 0x35ddd7d 25 0x53d0f3c05390f370536052e02210220041f020e1415013002]⟩,⟨2,0x9da1cdbba18ffab2144bf8,0x110101021110,[.raw 2 0x35ddf57 19 0x53d052d02210220021f021d02180a0f012f02]⟩,⟨2,0x198bd34b734dfe9b6d03e1c,0x110101010021,[.raw 2 0x35dddfd 27 0xf3d0a3b0539052e32240a23022102200e1d021923150130020304]⟩,⟨2,0xa934493f47b20d0d945de8,0x121001010011,[.raw 2 0x377ddf5 23 0xa3d053b053905360530052e0220081d0f110132020304]⟩,⟨2,0x6a29feb9d9b2e84af30708,0x110101020011,[.raw 2 0x35ddff5 44 0xf3d0a3b0539052e32240a23022102200e1d02192315193d23390a370a3605300f2d0221082012180c0e3c15]⟩,⟨2,0x8a44d6a99e728de7b1f6b8,0x111001020011,[.raw 2 0x357dff5 36 0xa3d053b053905360530052e0220081d0f11053d05350a2c021f021902180217020f1411]⟩,⟨2,0x659df1e44e856a1a144718,0x110101020110,[.raw 2 0x35ddfd7 40 0xf3d0a37053505330a2d02210620021f061d041b19150f3d053a14390f2f052c0417021604122811]⟩,⟨2,0x640c0296eaf5cce385a2d8,0x10101020111,[.raw 2 0x3dddfd5 21 0xa3a05390a3705300220061f021d0a0f0134020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2965.length) := [(0x2c39debd86be9ba452a3a28,13,54),(0x93afdca1dd4afcf239d990,14,22),(0x422128577494b5d9f624118,14,25),(0x5e89db6516b999f02e65db8,15,43),(0x7fa28464721e40e26442a4,15,44),(0x1674a31fe6283f38d0a2db0,16,32),(0x1bdc4c56a158b94237c0fb8,17,18),(0x1a7edf07be97abeddd36b94,17,61),(0x2809d40a728328449575f14,19,61),(0x494f5afffe3ef4b3acdc250,20,57),(0x52196b4ba5f50ed11e7a3a8,21,31),(0x1c8575bd97e356a6f0ba340,22,24),(0x2348d19a05dfd2a22b9e52c,22,52),(0x5b6bcf9eb4769efd15b0114,22,61),(0x5a9a538d224057acf5c7948,24,25),(0x16fae4d8e70ba5ee1b05584,25,51),(0x6e44df63fe4466716e7290,26,61),(0x5c9323302b58d117b39b60,27,39),(0x7c99c341edc1f3abaacdd38,29,29),(0x6afb474f56f5b32e0b8abc0,29,30),(0x78a09ef0bafd49cf65ca28,29,32),(0x24abce66797d85ea59864,29,39),(0x71590c0b0e11b6f2314c50,29,40),(0x584cad0089fc70ee09c648,29,41),(0x5b25108fbec3f2200588f6c,30,50),(0xc2edcfe215ac8e75924874,30,55),(0x11af32f5d0385212332c6f8,31,31),(0x7706c39ab7ac5a64cc0944,31,40),(0xe02a5e3f3c2f521eab68a8,32,39),(0x1e295676724dfa11bf5e48,32,42),(0x338a2b84724b53b32a8988,32,43),(0x11dec2ca2060af239c5a09c,33,56),(0x40410ab67466c8d2d3e0ec,33,61),(0xeead1b1a128dd8d30f100e,34,38),(0x1ccd7c4d59843b366b6acc,35,38),(0x419bc86b918168115417146,36,38),(0xb81d9fd38f9b8531a8767,38,39),(0x19eabe1145d238170a653e8,38,57),(0x135faae20875b5e46068948,38,59),(0x3f536dfcc30db7c0d1867f,38,61),(0x53dc3457e582d4a39973a,39,39),(0x1b499075c3b0b594740a30,39,46),(0x1d61cbc30aef03abd46618,39,48),(0xcd53ee04a80ef582ce59e4,39,49),(0xcbb3a1fbdcc97b674512e8,39,52),(0x398014b90f75294549e10,39,53),(0x502f5fa96ed463e53317f0,39,57),(0xcda4be66c590123f65e8e,40,48),(0x411835d17dd126f129e24,40,49),(0x1aa775ee3820f800ed15346,40,57),(0x9858e00517ed05d65578fc,40,58),(0x37e8d1f588ae813f44414,41,44),(0x55d736be32542d81488cc4,41,48),(0xa3130c40e48a94aa6a9aa8,41,54),(0x4e5226b77518a87ee11634,41,55),(0x77b856bf6503d75a4efe5e,41,57),(0xd30ba4cf6c340ee3241fe0,42,44),(0x48d1866f434e40279dbf8,42,45),(0x10a398520103f546f9f46a4,42,48),(0xfe93031e82c22437b3ada4,42,49),(0x2916f8a4011d453bffe4ae,42,53),(0x2194f57129c3e4b154ba46,42,55),(0xc43b38c3d0aec09f2e9b28,42,57),(0xbd28cac8626690ac8bf964,42,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2965 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2965

namespace W113Vega13.C00.N2966
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2966
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2966.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1285d4612bbded8c8f6a2,0x1001010200110,[.raw 2 0x1f77fd7 29 0x1300205390a380a36012850243c2306210620021f061d0c1c14034619]⟩,⟨2,0x15dc35fd3bf201af75202,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x13c0137013006012e020304]⟩,⟨2,0x33c754abf856505810ac,0x1001100111200,[.raw 2 0x1f5f57f 10 0x13c0130012c06012e02]⟩,⟨2,0x20f2edc6130410cf66580,0x1002010100110,[.raw 2 0x1ff77d7 6 0x13002013c02]⟩,⟨2,0x191407223ba1256f92bfe,0x1000100110200,[.raw 2 0x1fdf5ff 19 0x13702053905300220021f021d040e14030a0f]⟩,⟨2,0x28b586c1dd98d1ae05a56,0x1000100121100,[.raw 2 0x1fdf75f 29 0x12c0201c83919354b30642e0327022628210a20141e461d780d02f717]⟩,⟨2,0x1e53af65fd01e8aebcb0c,0x1001001210001,[.raw 2 0x1f7ddfd 19 0x13b0205390538052b041e021d021402100f0f]⟩,⟨2,0x232f7bfc12f53d8a3c5d8,0x1101111002,[.raw 2 0x3f5d57f 8 0x13d020304013802]⟩,⟨2,0x23e5ced90f86f0f81696e,0x1110010000112,[.raw 2 0x15f7fd7 8 0x13802013d020304]⟩,⟨2,0x49889429ad1f734ba684,0x1011011020011,[.raw 2 0x1d75ff5 31 0x1f53a5539193578333c320226281f0e1e061914140a0f360d02e319012b02]⟩,⟨2,0x1c5d3ce2ddfb9423ff594,0x1001010101210,[.raw 2 0x1f77777 12 0x130020304013c0137012e06]⟩,⟨2,0x7ca4706863c9cbfd5906,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012b020604]⟩,⟨2,0x145d689dee0380dd0434,0x111011200011,[.raw 2 0x3575ff5 32 0x193b01af394b384b2e032a02280a27642402de23141f5a1d1419029319012c02]⟩,⟨2,0xe1e745b56e1a03c10d68,0x1111001020011,[.raw 2 0x157dff5 25 0xa3a0a380534052d0220041d0212020e140314130135020304]⟩,⟨2,0x683bc316a4c1cb0c5a6c,0x110121100,[.raw 2 0x3fd775f 25 0x1350203040a3a0a380534052d0220041d0212020e14031413]⟩,⟨2,0x4b0ecb0d4949c8967264,0x112101011001,[.raw 2 0x35ddd7d 6 0x13c02013002]⟩,⟨2,0x810f36da8407b259779a,0x111201011001,[.raw 2 0x357dd7d 8 0x13c020130022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2966.length) := [(0x76cdc135f16105028d96,3,39),(0x664e2d6fe9ba21344ae7a,14,45),(0x2350299ccf99e08045e44,14,48),(0x5b985aaee191f67762974,14,56),(0x216b002135b9a44ef40d0,14,59),(0x9ce733d90f0330194550,15,44),(0x92cb06eef413a3ca8f24,15,57),(0xa7ed071d8ca27a2a7f84,16,29),(0xa25ad0443d6f98eddc88,16,43),(0x1c2808cbb29f8790e0b3c,16,44),(0x4c28d90cd71fce37378e6,16,58),(0x9f5012eaafdab1baf9cc,18,45),(0x52e5816aaf26949b40f4a,20,57),(0x333a1db898368571c4046,22,52),(0x4532d4f604442684644c0,23,36),(0xc7199caba65f70daff364,24,36),(0xd9da8d909d0262108cd86,24,45),(0x6c24d3d0d95826f32bb70,24,48),(0x139fef8831c4501576ed6,24,56),(0x6d34a72d9a2977bac6e78,24,57),(0x159506c97727e452dd39c,25,51),(0x34fa1c8e635630466a90,25,55),(0x4050567d7eba329ddda3c,26,44),(0x2f90c1dc94ed9682fbd98,26,55),(0x5393e17de70c3302ad538,27,36),(0x9591c6de8478439eb544,27,45),(0x4289d090c716432a4617c,27,50),(0x2c7eb6451dd69bc891efc,29,29),(0xcea774a3c0df5a8eb1b8,29,30),(0x8f305f51dc08051b9add8,29,36),(0x61b1cebbc095fb6ac65c,29,39),(0x600c98adda0393fff02c,29,40),(0xc869bbf51f3ccf6b301c2,29,45),(0x304cd5625456fe98ab27e,29,52),(0x85fc39bc8a4f91553861a,29,57),(0x1a8a83e38899289260c50,30,55),(0x241d7963bf8eda98b5b0,31,40),(0x1f754009b4e7b389d5c02,31,50),(0x29ac907d5760e76900e96,31,61),(0x489551ba86581b036c8e,32,39),(0x57b3b7b48304977489b6,32,40),(0xe9a08e82c8843b5f662,32,50),(0x8ec1f0007d16e5671c260,32,55),(0x10572677477dd54b193148,33,36),(0x4d18107565efdd4602562,33,57),(0x21e34447aa7ae231da06,34,38),(0x2d441ca8b86af6bc2d016,36,38),(0x97643a495eff961d65c,38,39),(0x24443a94fd0a267acbe0,38,54),(0xacf1aad985c0a7c10546,38,56),(0x573574dab9ad170947e6,38,57),(0x3bccca788524968c4700,38,59),(0x7192e10a05179b5703f,39,39),(0x264a0772a75d758dd330,39,46),(0x2ef6cc3a27212822c1ca,39,48),(0x1f1ec1a79da15529cdbe,39,53),(0xfd3a37dc228cfa75254c,39,57),(0x275c795b6eef08f27b64,40,44),(0x7ede8ef8ceab3e1f0093,40,45),(0x310114f8e98bc6376d5d,40,54),(0x23cec2731660fc1b92d36,40,57),(0x40263ba0ecd9f4638d6b,40,58),(0x22ff8b9bf740bec54c76,41,57),(0x9e326bba980d052214f,41,58),(0x6bf23a182a2834abea32,42,57),(0x351e298ccca646cd2e3b6,43,44),(0xb983fe0e0bc8dfaf84221,43,52),(0x4db32b245f83143acca7a,44,52),(0x7da7994512a39eafe5f76,45,49),(0x1c0b83f51e065854c870,48,49),(0x793f264902bc3ef552a2e,49,56),(0x122118c3e1a0b4fb60f58,50,53),(0x599584d0b6505a202973c,51,51),(0x44ccac793f6210b3128e4,55,57),(0xd70feab9ded0fb8e4069e,59,59)]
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
theorem conclusion : AffineWireTree.Solves t2966 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2966

namespace W113Vega13.C00.N2967
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2967
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2967.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1489c06,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012b020604]⟩,⟨2,0x12a104da,0x1001010200110,[.raw 2 0x1f77fd7 29 0x1300205390a380a36012850243c2306210620021f061d0c1c14034619]⟩,⟨2,0x8fb5dc,0x1000100120100,[.raw 2 0x1fdf7df 27 0x13702053b2339052d01270a210220021f021d020e0e0d14032817]⟩,⟨2,0x1640acd,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c020a3b2339232e0a2d0126061e141d061a140d5513]⟩,⟨2,0x17f86a2,0x1000100110200,[.raw 2 0x1fdf5ff 19 0x13702053905300220021f021d040e14030a0f]⟩,⟨2,0x881e4eb,0x1000100111200,[.raw 2 0x1fdf57f 17 0x12c02053905300220021f021d040e0a0d]⟩,⟨2,0x3d5e258,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0xcb5b80,0x1001001121001,[.raw 2 0x1f7d77d 23 0x13602283b05380f37143505300620081d041a0c0d2d13]⟩,⟨2,0x3c7caaa,0x1001001112001,[.raw 2 0x1f7d5fd 6 0x13602013b02]⟩,⟨2,0x48209b8,0x1001021110001,[.raw 2 0x1f7d5fd 26 0x64364b3532331930192f322e192d012a04280a0e01af15013b02]⟩,⟨2,0x3c122b5,0x111011000211,[.raw 2 0x3575ff5 17 0x53905300220021f021d040e0a0d012c02]⟩,⟨2,0x3671eee,0x110120001110,[.raw 2 0x35dff57 26 0x13b0264364b3532331930192f322e192d012a04280a0e01af15]⟩,⟨2,0x26aac5f,0x1111001020011,[.raw 2 0x157dff5 10 0x13a020b040135020304]⟩,⟨2,0x25d0b0b,0x110110020110,[.raw 2 0x35d7fd7 23 0x283b05380f37143505300620081d041a0c0d2d13013602]⟩,⟨2,0x2e0f1a3,0x110101211001,[.raw 2 0x35ddd7d 29 0x5390a380a36012850243c2306210620021f061d0c1c14034619013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2967.length) := [(0x67df9,0,0),(0xcf5a3,0,1),(0xcfa31,0,2),(0xcf8e8,0,3),(0xcf9ee,0,4),(0xcf808,0,5),(0xcf5e0,0,6),(0xcf91c,0,7),(0xcf92c,0,8),(0xcf641,0,9),(0xcf9f9,0,10),(0xcf8d8,0,11),(0xcfab4,0,12),(0x67c98,1,1),(0xcfe38,1,2),(0xcf891,1,3),(0xcfa59,1,4),(0xcf9ff,1,5),(0xcf637,1,6),(0xcf58f,1,7),(0xcf7fb,1,8),(0xcf566,1,9),(0xcf7b4,1,10),(0xcf65d,1,11),(0xcfc91,1,12),(0x67dc6,2,2),(0xcf87d,2,3),(0xcfa4f,2,4),(0xcf549,2,5),(0xcf9a9,2,6),(0xcf431,2,7),(0xcf713,2,8),(0xcf606,2,9),(0xcf814,2,10),(0xcf939,2,11),(0xcfc53,2,12),(0x67c6b,3,3),(0xcf8fc,3,4),(0xcf8e0,3,5),(0xcf8a2,3,6),(0xcf8d4,3,7),(0xcf8d7,3,8),(0xcf8c0,3,9),(0xcf8dd,3,10),(0xcf8ca,3,11),(0xcf8ce,3,12),(0x52f5451,3,51),(0xc5277124,3,52),(0xfb7d06d,3,56),(0x67e9a,4,4),(0xcf590,4,5),(0xcf676,4,6),(0xcf4e0,4,7),(0xcf977,4,8),(0xcf608,4,9),(0xcf9d3,4,10),(0xcf846,4,11),(0xcfc90,4,12),(0x67cdb,5,5),(0xcfd4e,5,6),(0xcfaf2,5,7),(0xcf7db,5,8),(0xcfca0,5,9),(0xcf8d9,5,10),(0xcfaa8,5,11),(0xcf53c,5,12),(0x67a90,6,6),(0xcfc12,6,7),(0xcf7f2,6,8),(0xcfae7,6,9),(0xcf575,6,10),(0xcf9e8,6,11),(0xcf9de,6,12),(0x67f20,7,7),(0xcf946,7,8),(0xcfd3f,7,9),(0xcfa8d,7,10),(0xcf8fe,7,11),(0xcf27e,7,12),(0x67c30,8,8),(0xcfa4c,8,9),(0xcfa63,8,10),(0xcfaee,8,11),(0xcfa60,8,12),(0x67e20,9,9),(0xcf908,9,10),(0xcf6bf,9,11),(0xcf293,9,12),(0x67b7a,10,10),(0xcf7c7,10,11),(0xcf827,10,12),(0x67ba9,11,11),(0xcf682,11,12),(0x67d55,12,12),(0xf098eee6,12,57),(0x68a841,13,54),(0x4fd1ab59,14,36),(0x1a3a51,14,40),(0x2c6bd850,14,45),(0x85aba00,14,50),(0x1467aa80,14,56),(0x2b79ac4b,16,59),(0xce3e0b7,17,56),(0xab11dce,18,58),(0x384b119,24,54),(0x75516cf,26,54),(0xdb5e228,26,59),(0x67f07f,29,40),(0x3637a9b,29,51),(0x52d9631,29,52),(0xb094ac,32,40),(0x86da846,33,54),(0x1a949783,34,51),(0x429d9c05,34,52),(0x17922306,34,55),(0x2d26a0ee,35,44),(0x15815efa,35,55),(0xbc1d205,36,38),(0x4eda6d86,36,49),(0x1233328a,36,52),(0x7856c550,36,55),(0x9d9c7c9,36,57),(0x510d8cbe,36,58),(0x8a8d11,38,50),(0x2e426f0,38,54),(0x36eccc,38,56),(0x609e99,39,52),(0x16ffe75,39,57),(0x459a71c,39,58),(0x6273cdd,40,43),(0x2a19d11,40,49),(0x12707e6,40,57),(0x3503f40,40,58),(0x1f2d61ea,43,44),(0x1bd98880,43,50),(0x1dcbafc7,43,55),(0x561732fd,44,45),(0x242e60af,44,56),(0x126ee5e8,44,59),(0x6b57ba07,45,49),(0xcc9deff,45,51),(0x4315cfb9,45,52),(0x5f8ee360,45,55),(0x1305cb61,45,58),(0x332c0393,48,59),(0x4d275d1e,49,56),(0x22a2c508,50,57),(0x6cc228f,51,54),(0x3a0a7de1,51,57),(0x9af784b,51,58),(0x66ebd59,52,58),(0x8140004,53,54),(0x4adc4df,54,57),(0x307ff26d,55,57),(0x5a6cfedd,55,59),(0xabcef3a,56,59),(0x21dccd2e,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xa1814,![40,-34,-3,0,-5,-7,-1,10,20,-19,13,1,-1]),(0x129b3e,![9,21,19,0,34,-29,-10,-40,7,-31,3,-7,29]),(0x93ca9,![2,36,-10,0,6,-6,-20,8,8,17,-40,-13,-11]),(0x529b8,![22,-11,-5,0,-2,-6,0,12,16,3,20,-40,-24]),(0xc5c9e,![5,-4,-10,0,-20,1,-23,29,-21,40,19,8,18]),(0x29f87,![16,36,-20,0,-5,-32,40,-14,-9,14,21,14,-6]),(0x122731,![36,-40,10,0,2,-6,1,-3,-5,-37,29,23,17]),(0x51640,![23,-18,-29,0,-7,-11,-17,38,5,40,36,-21,-17]),(0xf45aa,![20,8,18,0,24,-9,-36,-1,2,-19,-12,-40,-5]),(0x6f222,![21,32,26,0,-36,-7,2,3,-40,13,11,-10,30])]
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
theorem conclusion : AffineWireTree.Solves t2967 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2967

namespace W113Vega13.C00.N2968
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2968
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2968.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x19c70a5355126660b2e,0x1001010200110,[.raw 2 0x1f77fd7 29 0x1300205390a380a36012850243c2306210620021f061d0c1c14034619]⟩,⟨2,0xd422ef2835797b59c2,0x1001100110200,[.raw 2 0x1f5f5ff 10 0x137020904012e020304]⟩,⟨2,0x4bc664d1f658bb5da4,0x1000100120100,[.raw 2 0x1fdf7df 25 0x137021e39053505300a2e012708210220061d100d46032d15]⟩,⟨2,0x924789da055951bffc,0x1000100121100,[.raw 2 0x1fdf75f 29 0x12c0201c83919354b30642e0327022628210a20141e461d780d02f717]⟩,⟨2,0x2d35b99787621bd918,0x1000100110200,[.raw 2 0x1fdf5ff 19 0x13702053905300220021f021d040e14030a0f]⟩,⟨2,0x3ee78e87ed936b8ef2,0x1001001111002,[.raw 2 0x1f7d57f 21 0x136020a3a0a38053505310a24021f061d02161411]⟩,⟨2,0x51f65afe7e5a39dcc4,0x1011010001211,[.raw 2 0x1d77f75 25 0x1310203040f3a0a3705360533052e052d0420041d020e0f13]⟩,⟨2,0x217a2f11363251932c,0x111011020011,[.raw 2 0x3575ff5 29 0x1c83919354b30642e0327022628210a20141e461d780d02f717012c02]⟩,⟨2,0xf22cccb227309d12,0x110101210001,[.raw 2 0x35dddfd 33 0xf3a05390a380f3719360f32142e01283c243c230620181d021c3c1b0130020304]⟩,⟨2,0x20aa9863597d8ed2b0,0x110101211001,[.raw 2 0x35ddd7d 29 0x5390a380a36012850243c2306210620021f061d0c1c14034619013002]⟩,⟨2,0x9db6a9a16288533ce,0x1010110200100,[.raw 2 0x1dd7fdf 31 0x13202143a0f390f380f36232d0f2b1423081f0e1d02160212040e3203231b]⟩,⟨2,0xe442d303e9d2fc4da0,0x1010110201100,[.raw 2 0x1dd7f5f 27 0x1320203040a3a0539053805360a2e0f2d052b061d021602120f15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2968.length) := [(0x3ce00d172a6343bf588,3,13),(0x1672fef2dcf7f3120,3,15),(0x1438f1f729a27d62500,3,26),(0x17bd0433ce8a58a696,3,38),(0x20430521e9845c76da,3,41),(0x52d57290d1bcd3a39b6,3,52),(0xf020f60af7b76ab5f28,14,36),(0x3d5b6fc1a10a1b1a0,14,40),(0x5f2304d5eb2153ac96,14,45),(0x18e31abe3697bc8406c,14,54),(0x5305aa7da5c89d3f9e4,14,56),(0x1818ba8b3b65cefa29a,16,49),(0x1b285e3bf42504bfa4a,17,45),(0x548e3b286d88a4f4d4,18,29),(0x52073b685d734feaa2,18,57),(0x15bdfd13fbb01a8a002,19,58),(0x16b41380ace6b7feac0,24,36),(0x35e026a15637d026b24,24,45),(0x54aa4d1e6ef61655c4,24,56),(0x401f12ac92e3411416,25,58),(0x15fa6601ed7d35d65b6,26,58),(0xae52d0a2639f49e504,29,29),(0x1079f4ada5e765f694,29,39),(0x1a769585af504c1d4,29,40),(0x2237cb08af24bbda284,29,45),(0x129ea388e23909c36f2,29,47),(0x764a4aaf0f620aa722,29,51),(0x15093279ca2cede238e,29,52),(0x2a56178f346efaa8326,29,55),(0x2cc02edcc86ad53ccca,29,57),(0x250f1ba48f298a7dca8,32,36),(0x2cd54722c6b6a5120a,32,40),(0x30085431c02fff969b2,32,50),(0x88fdba9c5888efb3f2,32,54),(0x34d0a0234eaaba1dfac,33,36),(0xec9e49479bf04e34d4,33,45),(0x128620ab638ac137a96,33,55),(0x91e2ad1fb7aa28647a,33,58),(0x4c6a3ddc0bc50a96f22,34,49),(0x7ee0a507ba51c3483ba,34,51),(0xeca21b55814dad2e0,35,39),(0x8740cb4eb5d8d6e5082,35,44),(0x27b19a865291dc5287c,35,51),(0x6f27ebc2d208724cab2,35,58),(0x3fbc598ce722b3f3abc,36,43),(0x7f10846de28f860f0bc,36,53),(0x11a4b3ecf0fa276681ae,36,57),(0x1f8173aa1f17d0d3,38,40),(0x1bba8b096d1d708bb9,38,56),(0x6da5b6e5af4386e7,39,39),(0xb6bf0d28389f9dbe2,39,45),(0xc4ce019f5f5d742fc,39,52),(0x456a2ed51ef1a96032,39,57),(0x6fee56d5e51e15aa07,40,57),(0x297f68380755705edab,43,44),(0x19e94e6a52d45bd2ee,43,45),(0x30b37c7c727941a5104,43,54),(0x4980a1232c23635ec4f,43,58),(0x573bb6cec3bf6465cf2,44,44),(0x51b340f6e079cbc1662,44,56),(0x2dac7f8b92938096880,44,57),(0x71c85a659260ca7106d,45,48),(0x78b51fcab00a61eff59,45,51),(0x7681f5d256d84c98800,45,56),(0x2917dc62e996fe15168,45,58),(0x49e59529431593eb3a0,46,54),(0xf7db9ec5fa078dace0,46,58),(0x160d3e49507b60944ef,49,50),(0xc1a6034fa2917cf5d32,49,57),(0x2123e1cfbe73eb8c39d,51,56),(0x2d65620d02c29112ef5,51,57),(0x241ec804fe2576e109c,52,52),(0x49b467acb7fc500d761,52,54),(0x27e57293089f62a8fe9,52,56),(0x2d3b5ec7a9a4ed6f403,52,57),(0x78debf6ec048a8f9ce0,54,54),(0x1cdb30195b1a6b2419a,54,56),(0x383e6c93eab44fad970,55,57),(0x1bfbcfa85a8194ca4f9,56,58),(0x12bed0ab9a18e6bb8cd,57,58)]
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
theorem conclusion : AffineWireTree.Solves t2968 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2968

namespace W113Vega13.C00.N2970
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2970
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2970.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1658b99bd0ffe7b2704395dc,0x1001010100120,[.raw 2 0x1f777df 21 0x130020a3a0a36053514240a23021f081d14030f11]⟩,⟨2,0x1a27b6974ab216b265be3e48,0x1001010101120,[.raw 2 0x1f7775f 21 0x130020304023a02360135012e06240223021d040f]⟩,⟨2,0x105b9dcbad15b4399520ce,0x1001001211001,[.raw 2 0x1f7dd7d 23 0x13602053a0a3814350a2e01270a243222041e081d2813]⟩,⟨2,0x8236700f3a00dfef3023664,0x1001010200110,[.raw 2 0x1f77fd7 23 0x13002053a0536052f14240a230220021f021d041c0f13]⟩,⟨2,0x1fe892c27bf4de2fcfbb6c4,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x1b636299ec85723b4682a056,0x1001010120001,[.raw 2 0x1f777fd 19 0x12f02053a052d02210220021f021d02180a0f]⟩,⟨2,0x124291564e6e855efa3618fc,0x1001010121100,[.raw 2 0x1f7775f 25 0x13a01360135020908023a02360135012e06240223021d040f]⟩,⟨2,0x1bad617679fed0b67330eeae,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0xc1bd0e722d1af241bd46bb6,0x110101010021,[.raw 2 0x35dddfd 21 0x23a02360135012e06240223021d040f0130020304]⟩,⟨2,0x1cac10983eab41b760a2b52,0x110101021110,[.raw 2 0x35ddf57 19 0x53a052d02210220021f021d02180a0f012f02]⟩,⟨2,0xc3a48cc9e5d358fe3d30824,0x1001001121001,[.raw 2 0x1f7d77d 26 0x1360201b93a01eb35022614215e1d0a1b141a1e10140d028413]⟩,⟨2,0x10276fbda946fb7363d8c904,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012b020604]⟩,⟨2,0x981f2396731a7ae149757e8,0x110110020110,[.raw 2 0x35d7fd7 26 0x1b93a01eb35022614215e1d0a1b141a1e10140d028413013602]⟩,⟨2,0x8f3c35da9e34701f145036e,0x110110200110,[.raw 2 0x35d7fd7 23 0x53a0a3814350a2e01270a243222041e081d2813013602]⟩,⟨2,0xcf2b9523026d2cdf0313362,0x2001010110001,[.raw 2 0x3f775fd 8 0x12f020139020304]⟩,⟨2,0x6dffdb7df2dbc74ee82c530,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,0x3e1399eb92833f6bfa3c388,0x2110101000110,[.raw 2 0x35ddfd7 8 0x13902012f020304]⟩,⟨2,0x3ec17edf8d8dfb91ce9148,0x2110101001110,[.raw 2 0x35ddf57 8 0x139020304012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2970.length) := [(0x184d3eb37b3b58395f01f5e6,9,40),(0xd40d57706f6499ed8750294,14,18),(0x124bfd853c5b05d1c385ea40,14,36),(0x711265963efd85e212fa9ac,14,56),(0x16d971219d01ea2fb1e45f6,15,58),(0x266e52cd0ae74bd34c2b4866,16,58),(0x2d5527cf03b196973ca847d6,17,45),(0x429a81d5d6c80bf754ca4a6,17,55),(0x34ba809049f79787be112578,17,58),(0x2ae054f70c8d7d364221bc4a,18,51),(0x647c8be7ba3a52450c68f96,18,58),(0x60d6b8c8b95444f88152758,19,29),(0xae67a9cc84106c7863ced7e,19,43),(0xe36004312ea1dd963fdfea6,19,58),(0x64e0d7e5bed0e018c859778,22,31),(0x2d82a363010064d9349007f2,22,48),(0x1e98921fe9042d93a46560b0,22,52),(0x26654e646079f55abcb24394,22,53),(0x63ce293e6ee80bd56a38563a,22,58),(0x64f7488ec25d66fee4e96ce8,24,34),(0x13336628b344c87815c96e18,24,35),(0x1501b5c1005800dd6f4d324,24,40),(0x1820ba6fe3217330e088d7cc,24,45),(0x12e65d3282bd7bf044e1d15a,24,47),(0x8038c058ce3180552b070b2,24,52),(0x325936fc440f82763b1103c8,25,48),(0x3e08f0497b8f199e803ec84e,25,49),(0x163610ae5b4ce18c1bd68170,26,55),(0x57d0cfa614fdd9b40da3f9c,26,58),(0x42ac38dad87b10f83d5a76ce,27,50),(0x1cd3a3b7debf23ed75954a28,28,55),(0x3375660b55861a3cc4cb2e4,28,58),(0x32d1e47b610a26af38263abc,29,29),(0x3853d919ea2a8fa34b25bce,29,39),(0x1c177ab6e31eeb84077f3c8,29,41),(0x20de79d2a132dfd15b1c044,29,45),(0x21d17d88ced9865a2bded368,29,57),(0x17830e22ca2d368265e35d4c,31,31),(0x7a15618b607ca977324154e,31,50),(0x2fdecb1e626a8d38cd98087a,31,54),(0xe64d2b184b715f3c78f45cc,31,56),(0xcdded05f42c4bfd7c2095b8,31,57),(0x1888b7a05b4fc4c9f933d28,32,39),(0x63cfd2a938a398e04e6c7de,32,43),(0x101db565511b0dcef73e4062,32,44),(0x156568e4510c293e5b78cbd8,33,36),(0x6cd88621405c96ced20f4b0c,33,55),(0x94789e97af9ef00de511d242,33,58),(0x5cab8f7cf8facfdb87ad2ec,34,38),(0x9a658352dae0a1601c2e702,35,38),(0x185c45febc97a1e6533986b6,35,39),(0x2789f52a2e00dbb84718be62,36,38),(0xa10b6bd89ee3b7de56db0,38,43),(0xf738658cfe52d926009862,38,45),(0x1599c888f0027d41c0ee3d2,38,52),(0x34599d2ad05151b21b8bb4b,38,54),(0x3d4498d6da283e2f671a67,39,39),(0x3afdb1746af5da1deaf84f2,39,48),(0x247ba1527c2ab2258635424,39,49),(0x3849d24234ce9e3c1860bad,39,52),(0x7b18c7df4874918674318bf,39,53),(0x168cbf205eef8d5b74dda85,40,49),(0x1a9d63d38c4c3d682fb6eee,40,54),(0x614b33da6153290931bc723,41,43),(0x283176886c322db26ff6509,41,48),(0x81c7df8a6c45d238916fb56,41,49),(0x4a1f9c120ac41682ef3c9ff,41,54),(0x941ac082b8fd2b38809769,41,58),(0x3525e3c6c55d44d10a2dc5b,42,46),(0x56bcb723599021291f20b0b,42,58),(0x242f802e7025e440e5f63ef5,43,45),(0x67e7d0dbf83bc85b3df67ba6,43,55),(0x193900d8255438b4e0785c9f,43,57),(0x313d3ac7d1e7e0fe4b651ffd,52,52)]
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
theorem conclusion : AffineWireTree.Solves t2970 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2970

namespace W113Vega13.C00.N2974
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2974
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2974.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x1fee1fb291906c5cf7583fa,0x1001010200110,[.raw 2 0x1f77fd7 31 0x13002053d053b05380f36052b01283224322306210220021f061d061c321b]⟩,⟨2,0x1d1cf45a2b6fedbd5d2ed2,0x1000100120100,[.raw 2 0x1fdf7df 23 0x13702053d053c193b193605340a2e061d021a020d0f13]⟩,⟨2,0xb446e26477d9e557a5421a,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c02053d053c0a3b0a3605340a2e061d021a020d0f13]⟩,⟨2,0xc5d9824873a8a7cdc11c80,0x1001010121001,[.raw 2 0x1f7777d 27 0x13b0136012f06143b0f370a33052e0a2d02210820061d040e1e13]⟩,⟨2,0x1d3656f94a317f32ac4f88a,0x1001020110001,[.raw 2 0x1f7f5fd 27 0x12f02053d0f3c233b05390a360a2d02200c1f021d0211020e2817]⟩,⟨2,0x433afb56032b42924b6586,0x1001020111001,[.raw 2 0x1f7f57d 19 0x13b0136012f06013c023b013a0139012e020b]⟩,⟨2,0x1038587b47d9102baaef3d0,0x1001100110200,[.raw 2 0x1f5f5ff 10 0x137020904012e020304]⟩,⟨2,0x75efdfb582f675c4f70f18,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0xb39b0ad33f7ca16405ca64,0x100100121100,[.raw 2 0x37df75f 27 0x12b02193d05390a3614330531052d052c0221041d02160c0d2317]⟩,⟨2,0xb1647777c9020ab1ae9c96,0x1121110000,[.raw 2 0x3f5d5ff 14 0x13c013b013a06013b0138013606]⟩,⟨2,0x362ee777725dedeab1cd0,0x1121111000,[.raw 2 0x3f5d57f 12 0x13c023b013a013608013802]⟩,⟨2,0x2c7d5d384af3c7a1aea696,0x1010010200110,[.raw 2 0x1df7fd7 29 0x13d0138012d06053b053a0a3605340530052b041f021d021c02120f15]⟩,⟨2,0x13539a21d3a7b72afd33c66,0x1011010000211,[.raw 2 0x1d77ff5 25 0x131020f3c053a05390a36052e0a2d282b04200c1f04113215]⟩,⟨2,0x1edf9c939eddf4e0fcbbb0c,0x20110101100,[.raw 2 0x3fd775f 25 0x13d020a3b05390a38143605340531052d0220061d020d1415]⟩,⟨2,0xe3a52f5e2b755b0afe3cfc,0x10110201100,[.raw 2 0x3dd7f5f 23 0x13d020538052e0a2d0a23021d021a021304120a0b1413]⟩,⟨2,0x14b62bbd4928f4a7b83c260,0x1110020000111,[.raw 2 0x15fffd5 12 0x13802013c023b013a013608]⟩,⟨2,0x1fc767aa032160d04697f6,0x1110020001111,[.raw 2 0x15fff55 14 0x13b0138013606013c013b013a06]⟩,⟨2,0xecb00abf9273d3260fe44,0x1121001010011,[.raw 2 0x177ddf5 25 0xa3b05390a38143605340531052d0220061d020d1415013d02]⟩,⟨2,0x52b78261a71a57c399dba6,0x1110010000112,[.raw 2 0x15f7fd7 10 0x13802013b013a013606]⟩,⟨2,0xc42427a66250472be1a7c2,0x1001010210001,[.raw 2 0x1f77dfd 31 0x12f02323d143b3c393c36322d412b022764232822281f1a1d061602107d1b]⟩,⟨2,0x72ffe1e3b2465f0f6f695a,0x110210001110,[.raw 2 0x35f7f57 35 0x13b0201af3a323901e13701c83619336431322d072a032864243c1d4617281204f11b]⟩,⟨2,0x4c86278c3c8b4b4545c73c,0x110120001111,[.raw 2 0x35dff55 8 0x13b020004013c02]⟩,⟨2,0xbae9b51d43cb7177dee1fc,0x1101021010011,[.raw 2 0x177ddf5 27 0xf3b053805360a3419330a2e052d052b021d0612020e1e17013d02]⟩,⟨2,0x64180dd674d76640809528,0x10120101100,[.raw 2 0x3ddf75f 27 0x13d020f3b053805360a3419330a2e052d052b021d0612020e1e17]⟩,⟨2,0x3be0517461691e577d5d80,0x1001021110000,[.raw 2 0x1f7d5ff 8 0x13c02013b020004]⟩,⟨2,0x164645bce7e37fd5e6fe90,0x110101210001,[.raw 2 0x35dddfd 33 0xa3d053a053905380a370a360f2e0a2b01281e2428230c1d2319013b0136013006]⟩,⟨2,0x88d8778bec0abea95675f2,0x110101211001,[.raw 2 0x35ddd7d 31 0x53d053b05380f36052b01283224322306210220021f061d061c321b013002]⟩,⟨2,0x102d0ec4f0145e0f9a5c914,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2974.length) := [(0x48d106da463adb97d085b0,3,38),(0x23897105c5c2fc0eaba6966,3,40),(0x500eab41d803cf37c8ae8c,14,18),(0x1c0d3dcf3e4ab109dd5f6de,14,56),(0xfb41e2bb5cef334beaf262,15,43),(0xb351b896515d1a67a2d38e8,16,43),(0x5d5282ca25920514b80c838,16,49),(0x16d8b08d48c66f26b6d08c6,19,51),(0x4af4c8c91fb54f1f12bf6a4,20,48),(0x1dcc92bdb57bdd298ac1f0,22,24),(0x1fcbd3a0712613ef8abfc,22,49),(0x8dad34610081d4e4261833a,22,51),(0x7a54ac80bbd1b7ef5003788,22,59),(0x1c2cc18e85f39a2c59ca30,23,29),(0x241523bcbbf5788a0720bc8,24,29),(0x3797a3e3e614e3a1bfcee28,24,34),(0x3b62b5096ad8c3310abd648,24,44),(0x84c19c73b04616d9196eb4e,24,45),(0x3d693a1fb509db4e9bf4ee6,24,47),(0x2a1e50ad9dd57c29c4880b2,24,54),(0x7bcf0232089874af54b6f6,25,48),(0x5e1263b9aa29f5f2eb2b26,25,51),(0x52013e620f253e8559cfae,26,49),(0x40afa16e46bb987a643696,27,45),(0x2682254650b11d07eda8a20,29,29),(0x13f16bfd2f3b8b2ca03ff6,29,38),(0x343f7c694011365f138770,29,40),(0xfdb2910b5ff787306f13a,29,41),(0x286018ac08324ed925c79f0,29,50),(0x18fc0554eedd5c935770e04,29,58),(0x376da3be27c292849f2c36,31,39),(0x3761e4d98fe0d161ca5844c,31,57),(0x2fdd0f9e16771e6e07bde8,32,43),(0x25bc495b39dad1e6b512e04,32,55),(0x2217feaf91417d82504a46a,33,44),(0x2bf75cfe4e3e431f73023ec,33,45),(0xba402739c6fba930ff931a,33,55),(0xc46dd23cd446412438f484,36,38),(0x4b44236471ebe08086aa1c,38,43),(0xde163542abe52eca7430f0,38,54),(0x58333728da9788c575ec6,38,61),(0x13d11aadaf3619a1e94d16b,39,45),(0x52a753800cda650f72270b,39,46),(0x6d96ce8605a2f6cb3d18,39,48),(0x906b4e1f0e1425d180615,39,58),(0x49dc3cae851afa34af76f4,39,59),(0x7589525e75ffa1ea486d02,39,61),(0xec2945bce58c3d97712a,40,43),(0x8af0e9a330f9fcd157bc7b,40,46),(0x85e42bf4c814a431285027,40,49),(0x1a7ef184bb847af1448fbb,40,59),(0xa3e18dba6444e1a92f49b7,40,61),(0xd18da33be3c1949405d680,41,54),(0x1c326df840fa2fc84a8f20,41,60),(0x13957719602bbbd894bceb,42,46),(0x4efd29bd958119c20ebd1d,42,59),(0x1a1ba06684411a303ca6e9,42,61),(0x61d943fcba0a074480de411,43,57),(0x5f7c8f9cee8339a548afa86,45,53),(0x1064719f2cc578cf22ccf3d,45,58),(0x4a4902a028f7459a4ff1993,47,47),(0xcded7cd092dfd8a6951a87,52,52),(0x48441ecb381995b60c24f98,58,61),(0x159733df64f3037004d05cf2,61,61)]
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
theorem conclusion : AffineWireTree.Solves t2974 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2974

namespace W113Vega13.C00.N2975
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2975
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2975.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x4e01b9f59e0f979cf70,0x1001020110001,[.raw 2 0x1f7f5fd 21 0x12f020a3c193b05390a36052d0220061f021b1911]⟩,⟨2,0x3627c695764937ba54,0x1001020111001,[.raw 2 0x1f7f57d 19 0x13b0136012f06013c023b013a0139012e020b]⟩,⟨2,0x199b1a574935d260ac0,0x1001010121001,[.raw 2 0x1f7777d 27 0x13b0136012f06143b0f370a33052e0a2d02210820061d040e1e13]⟩,⟨2,0xfb8a6293271ffd3bc0,0x100101111200,[.raw 2 0x37dd57f 25 0xf3c053a05390a36052e0a2d282b04200c1f04113215013102]⟩,⟨2,0x122ac674cc5b1138ffc,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0xf37477b090501db66,0x1000100121100,[.raw 2 0x1fdf75f 27 0x12c020f3c1e3b143605340a2f142e02200c1d021a0216020d1e17]⟩,⟨2,0xd947aa9093cc479cf6,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x27a2698d418bad81c8,0x100100121100,[.raw 2 0x37df75f 8 0x12b020133020a04]⟩,⟨2,0xf44b7edadc1601259a,0x1110020000111,[.raw 2 0x15fffd5 12 0x13802013c023b013a013608]⟩,⟨2,0xa40cd52b1ca1ccbd6e,0x1110010000112,[.raw 2 0x15f7fd7 10 0x13802013b013a013606]⟩,⟨2,0x3e355b90731ae8f1f2,0x1101110002,[.raw 2 0x3f5d5ff 10 0x13a02013b0138013606]⟩,⟨2,0x2fd7b5547cd152c3c62,0x1011010000211,[.raw 2 0x1d77ff5 25 0x131020f3c053a05390a36052e0a2d282b04200c1f04113215]⟩,⟨2,0xfea2729616b5ce1758,0x2010110101100,[.raw 2 0x3dd775f 10 0x13b0136013206013d02]⟩,⟨2,0x26b6d909adadf74dfa2,0x2101001010011,[.raw 2 0x377ddf5 10 0x13d02013b0136013206]⟩,⟨2,0x21e7298e2eb0fc8741a,0x1010210101100,[.raw 2 0x1df775f 14 0x13b0136013206013d013b013a06]⟩,⟨2,0x2c113a12ebf7ff0b18,0x1001010210001,[.raw 2 0x1f77dfd 14 0x12f02023b013a0139013602230a]⟩,⟨2,0xc4b86691cb4979e98,0x110101021110,[.raw 2 0x35ddf57 27 0x53d1e3b05390a360a3305310a2d06210a20021d02182317012f02]⟩,⟨2,0xb2c1d11aa470c7139a,0x110101020110,[.raw 2 0x35ddfd7 27 0x143b0f370a33052e0a2d02210820061d040e1e13013b0136012f06]⟩,⟨2,0x37d31c93bbc6838be6,0x110210001110,[.raw 2 0x35f7f57 35 0x13b0201af3a323901e13701c83619336431322d072a032864243c1d4617281204f11b]⟩,⟨2,0x99d26311f710c652c2,0x1101001020011,[.raw 2 0x177dff5 12 0x13d02013b01360135020a08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2975.length) := [(0x17e3e0ee36a9eb6bac8,3,40),(0xf1b7afcfc90c9faba9c,13,54),(0x1e5098cd26db50fc432,15,59),(0x177a627052f83ac204e,16,54),(0x654812ca0db3f9b6892,16,59),(0x2107768f653f3639248,18,51),(0x3c86eff91e29f9299bc,18,61),(0x1d371b2675397479348,19,48),(0x53ef5f6888cb2fa8cd0,19,54),(0x2c7a472ca5425972ab4,20,49),(0x52da7b4bcd572e16a3e,22,44),(0x247210ad7eafaa0936c,22,49),(0x89a8e54150ec1b9e50,22,55),(0xfc5c764bec8bbfcc468,22,59),(0x51ac2b0af06ef6c1cda,23,54),(0x7bf19cf6f4d1cab16d8,24,34),(0x76c33ef656a02ab6fa4,24,44),(0x10d6094497d17d9fd24,24,47),(0x5fe17573be2dc5523ce,24,54),(0x1f6f0ea60e1c6f0b734,25,48),(0xb0cd59e9b05281c44a,25,54),(0x8bcbd154c54854386a,26,55),(0x2ee37d13434ec573ede,28,59),(0x2c9502a25e507613fc4,29,29),(0x835886c54b79ce65cf0,29,34),(0x5a122cf0e4a0c460cd8,29,43),(0xe3850bbd9b475d3ddc,29,49),(0x59e1e44f5b345c5e46,29,55),(0x542f4a7c0b403c26634,29,58),(0x1d95d349dbf0db6f00,31,39),(0x3287d38df69df6d37c4,31,57),(0x3509e44766258da0694,32,45),(0x34d6c70e5adc443b66c,32,55),(0x16e0d090ba006255422,33,55),(0x22767d742544d59ec9a,34,51),(0x1bbcd00c429fa3963cc,34,53),(0x2f9ce5c43e5fffdcf4b0,34,60),(0xe4a530b2d250e6737e,39,45),(0x98ff4e81c4a5ffa6f9,39,46),(0xa8eacedfcc91b095b5,39,48),(0x3c8999e3f04e7639f0,39,51),(0x674067d6ea21809c05,39,54),(0xaebd64c859d0d43f23,39,58),(0x19539b02f357b6141c,40,49),(0x1a484554eec7f9696b1,40,53),(0x994b0ea4f597df904c,40,59),(0x1a11eca78500fbfe0a,41,48),(0xdcde5acf91913cfb09,41,54),(0x1dc457819d470667f29,42,59),(0xabb295cf98226c04264,43,43),(0x88cb00617614a557621,43,44),(0x24061fec12b86666a398,43,45),(0x116b381b75147504f03c,43,56),(0x50465bf5b3b66d9d52f,43,59),(0x1c4be33b428916380fa,45,48),(0x8498bab27f5de211072,45,58),(0x43c605d919f0924f756,46,52),(0x4a891f836c543cfa4c4,46,57),(0x285cd8fff813082f361,46,61),(0xe66b6b1b9e84eef3a8,47,47),(0x1cb945fc1b9814704a29,47,49),(0xc34f068eba657e9d33c,48,51),(0x8bb093dfde918781e78,48,57),(0x49ddfa6ab78dbd11bae,48,61),(0x9aee0434b2063d5dc8e,49,49),(0x1717bd0d0aeac10e3a67,49,58),(0x127f81f030ef25a689e,50,53),(0x49fcb8a13a5a5c1f39c,53,55),(0x4f04b02fcb34040915,55,59),(0x1a62e4165ef6f50d42e3,56,61),(0x3344b78f3bb2f553717,57,58),(0x29bb4e9cd4dfb5149d,61,61)]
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
theorem conclusion : AffineWireTree.Solves t2975 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2975

namespace W113Vega13.C00.N2976
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2976
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2976.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x3e853b8eda6f448e172b761a,0x1001010110002,[.raw 2 0x1f775ff 19 0x12f020f3c05390a36052d0220061f021b190f]⟩,⟨2,0x23377de9baa8fb8c7f6705d4,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x2bef48fbda1524db39d48be4,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x12f02013b020604]⟩,⟨2,0x469b8b51f57fb0bc3607b8d6,0x1001010200110,[.raw 2 0x1f77fd7 29 0x13002233c053b0f36053502281e24282302210e20021f061d0a193c19]⟩,⟨2,0x7234a3b6de665a4fe423562,0x100100111200,[.raw 2 0x37df57f 8 0x12b020131020604]⟩,⟨2,0x294ad68de919114cc5070992,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x7d05000bfc2a1b49ae9a868,0x100100121100,[.raw 2 0x37df75f 8 0x12b020133020a04]⟩,⟨2,0x39c77958940be71df3143b4,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012b020604]⟩,⟨2,0x1d17de839263355624bc0098,0x1110010000112,[.raw 2 0x15f7fd7 10 0x13802013b013a013606]⟩,⟨2,0xc7c3e4c649639d6d3799252,0x110101021110,[.raw 2 0x35ddf57 23 0xf3b05360533052d052c02210420021d020e0f13012f02]⟩,⟨2,0xd66da529a0283ddd989c98e,0x110101020110,[.raw 2 0x35ddfd7 27 0x143b0f370a33052e0a2d02210820061d040e1e13013b0136012f06]⟩,⟨2,0x1a31eb735e59be39c960e450,0x110101000112,[.raw 2 0x35ddfd7 17 0x13c013a0139012e0209013b0136012f06]⟩,⟨2,0x483a54414cfc1dbc93e4556,0x1001011020011,[.raw 2 0x1f75ff5 21 0x13302053c053b0534052f052c0620021d02160f11]⟩,⟨2,0x75da2949303503f293fde56,0x110121100,[.raw 2 0x3fd775f 27 0x13b01360135060a3c05390a3605340531052d0220021d060d1413]⟩,⟨2,0x92e1c06c273dd72c509f09c,0x1111001020011,[.raw 2 0x157dff5 27 0xa3c05390a3605340531052d0220021d060d1413013b0136013506]⟩,⟨2,0xaea6f5910cae9cf6c2b04ee,0x110101211001,[.raw 2 0x35ddd7d 29 0x233c053b0f36053502281e24282302210e20021f061d0a193c19013002]⟩,⟨2,0xf9f3f4bf824d07ea62f53d6,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2976.length) := [(0xea6964b7218331cf94626f38,3,15),(0xdc2e4f3f3a6ed4e5c26e5a4,3,39),(0x2a29064de476392874257362,3,40),(0x10f464a1c65a52dadebbf0bc4,13,54),(0xb304dcbcf296540b99c81c1a,13,60),(0x7ee4e4931006460dc7764,14,31),(0x1afc172d486291dc7a457b14,14,36),(0x601c0f9861de5ebf735c6d40,15,52),(0x32260f6559da9bfecadae74,15,54),(0xba65ffd9a9bd21cd9d8b7bc4,16,49),(0x7096ea407efe8bd721651876,16,54),(0x6d8fd6b4562a9f1e95171e64,17,45),(0x1f169c229032dd0d5915388,18,51),(0x50f05c2a373ddf0660d9c420,18,59),(0x24b9cfab466b232aaede376a,19,49),(0x1668d34494cad036e5daae84,19,52),(0x62020646c05262d2a02b4456,20,45),(0x3366b9f3baaa085990a7fe88,20,59),(0x515f4868944eb64b7a51282,22,59),(0x164d58f014e6d08f747aa9e6,24,45),(0x1bb1d5583b7995e85d68a2e6,24,52),(0x434e0d3bf13dc9afef363e78,25,49),(0x519b9624c714564f30d64f6c,26,45),(0x1fe6c4784b101289e37a1fde,26,52),(0x28a32b96bb7121707d2ac5b4,26,55),(0x1ad4c67a1abdc28ac17ee6ce,26,59),(0x224daa108ef567e7790541c4,29,29),(0x18249339cae7ee5d31f479e,29,40),(0x136a1b43ee89658eb3fa42d0,29,45),(0x1750c68874fc9d98611f56ca,29,50),(0x32c708fd2ea1d7fa5fa1138,31,31),(0x4e31c08f0cf2af09702d2150,31,46),(0x833220e27ee5c810db84edc,32,32),(0x2244c4ae414cd57ff514d16c,32,50),(0x4a3f09e3f19d01028c439f1e,32,52),(0x143064dbcfb11bf46f2c62be,32,55),(0x1e06f8c4de0054174a9cd184,32,57),(0x6df9bc6b05e8eea1d0173836,33,44),(0x63c6b70c60902c6c4ad28b8a,33,55),(0xb5447a32f26745a3f0c9f1be,33,60),(0x3bd21e36a14d1c0c7359c94,35,38),(0xcc5ffe8d7960b3517c25e22,36,38),(0x139f5801a3421426d60e1278,36,49),(0x1c8b270aea8a74d62efbe9,38,39),(0x1b0e72b53202b961f4b6a8b,38,40),(0x20f77f5260acc42565e0e5ed,38,45),(0xd5466b92eed1e085a95531c,38,50),(0xfa2ca5cfe75c0b64cb16fa,38,59),(0x31bec8a7932946384338970b,38,60),(0xc59327405edff33894392,39,39),(0x11dd43d641bbc5b9119ad1b6,39,46),(0x7733fca396b8823768c2dd2,39,51),(0x3b7f7572a77d4b93287c54b,39,53),(0x82b4392908c1e380876e407,39,58),(0x12cc41eaf821896a53f81b75,39,59),(0x115fd33b56dee1ced0a80dc3,40,46),(0x8c74f28caf8a36a792c7486,40,53),(0xdd1756350a37fe44473d9d6,40,54),(0x19b8b676fed472562bf4dbe0,40,58),(0x89403219a16075746babfce,41,45),(0xbc080ce53e2ff2b9d4faff,41,49),(0x49a17148a30bc3da7c883f6,41,52),(0xa757bbbcc83d0bfb1e6afd9,42,59),(0x9299f881f975fc1d2f92721e,43,44),(0x23ca7700bc10cf617688d63f,43,52),(0x40569554dc947d89ccb6253b,43,55),(0x272b20a344c5eec55bbd15e3,44,44),(0xa890dd74ae71a2b3fdbb20d8,45,45),(0x6188676016aafaccdb6d266a,45,52),(0x511a25e7252cd1127509f975,46,50),(0x1928a61189973f495be3efc18,46,57),(0x9c5894de4e074a07e6f6e028,50,53),(0x17d1d913b16f1013a4c81eeb,51,56),(0x21f7fef5838dce19f146d199,51,60),(0xb71dd453e753aa24b4d8b7e,52,55)]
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
theorem conclusion : AffineWireTree.Solves t2976 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2976

namespace W113Vega13.C00.N2978
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2978
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2978.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x6a6fd96a711095c962fed902,0x210010000111,[.raw 2 0x3df7fd5 12 0x13c02013a01390134040308]⟩,⟨2,0x843938066c44f891a92d4372,0x210010001111,[.raw 2 0x3df7f55 14 0x13c020304013a01390134020308]⟩,⟨2,0x205c492b3503877885904ad0,0x110010000121,[.raw 2 0x35f7fdd 21 0x13c020f2d0a24021f021d02180214021214030f11]⟩,⟨2,0x9095d96d6736d95a7aad36a8,0x110020000111,[.raw 2 0x35fffd5 29 0x13c02193a4b356433192d322c0428052701260a1d0a1701fa0301af17]⟩,⟨2,0xf651f9bc6b89da901e2b05b6,0x1001010110002,[.raw 2 0x1f775ff 12 0x12f02013c013a0139040308]⟩,⟨2,0x6857f5438bad29087bccb62a,0x110101001112,[.raw 2 0x35ddf57 12 0x13c013a0139040308012f02]⟩,⟨2,0xb6671c80d08bef2969fb24f0,0x1001010100120,[.raw 2 0x1f777df 21 0x130020a3c0536052d1e240220061d020d32031411]⟩,⟨2,0xafb286a3a25b8b1d85d43c36,0x1001010101120,[.raw 2 0x1f7775f 23 0x1300203040a3c0536052d1e240220061d020d0a031411]⟩,⟨2,0x57d70bad0b29bd592b2e33a4,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x13702012e0209020306]⟩,⟨2,0x365a6bd91dce0a792a589ca0,0x1000100120100,[.raw 2 0x1fdf7df 38 0x1370204d83c01af35193404f13307280627112605ee23141e02c01d0a1c0a1615f00306b91b]⟩,⟨2,0x157a8c23a17e44a666ccf78a,0x1001010120001,[.raw 2 0x1f777fd 23 0x12f020a3c0a3905350533052d0420041d021832030f13]⟩,⟨2,0x216dde15653d111bfe407b80,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012b020604]⟩,⟨2,0x278e8c2f12a6ec5d1f315ca2,0x1201101110000,[.raw 2 0x1f5d5ff 14 0x13a01390134020308013c020304]⟩,⟨2,0xc0684f4b5a450aefd3eb9a2a,0x1111001020011,[.raw 2 0x157dff5 27 0x5390a380a3605340531052d0220061d020d140314150135020304]⟩,⟨2,0xdd4d042c1f76f93b77d3bc2c,0x1000100210100,[.raw 2 0x1fdfddf 24 0x13702643c193a0128042732230a1d141c1e1901fa036413]⟩,⟨2,0xb44eb5eb795a107b7515b73c,0x1110010000112,[.raw 2 0x15f7fd7 8 0x13802013a020304]⟩,⟨2,0x9151f74555476501e8a45388,0x1010010200110,[.raw 2 0x1df7fd7 31 0x13c0132012d020308053a053605340530052b041f021d021c02120a030f15]⟩,⟨2,0x92f3f5ff59a002d2b6249e18,0x110101010021,[.raw 2 0x35dddfd 23 0xa3c0536052d1e240220061d020d0a0314110130020304]⟩,⟨2,0x58c0bd6d0a81013f7f863ece,0x110101011021,[.raw 2 0x35ddd7d 21 0xa3c0536052d1e240220061d020d32031411013002]⟩,⟨2,0x3fceda44ba240ea867165c36,0x110101020110,[.raw 2 0x35ddfd7 25 0xa3c0a3905350533052d0420041d021814030f13012f020304]⟩,⟨2,0x7469e0f6feb6baa78cc22586,0x1001001210001,[.raw 2 0x1f7ddfd 33 0x13b02553c1e351e34372b012878220c1f441e221d0a1a2214221001b40302bb1b]⟩,⟨2,0x145a69b1d98593bbb69239b8,0x1110110200,[.raw 2 0x3f575ff 14 0x135020904013c01390136020308]⟩,⟨2,0x4c66b10b8f8953baeffcfa5e,0x110101210001,[.raw 2 0x35dddfd 37 0x2de3c02c53b193a19370a290428012705ee24019623018220281d6e1c05bc190130020304]⟩,⟨2,0x349f81e7b898de578c8560a,0x1001011020011,[.raw 2 0x1f75ff5 8 0x13302012b020a04]⟩,⟨2,0xb3f08ed74997be84a8efe02,0x110100120100,[.raw 2 0x35df7df 23 0x53c053705340532052b0420041d02160f110133020304]⟩,⟨2,0x187f42ccea3d105add76e596,0x1010110200100,[.raw 2 0x1dd7fdf 29 0x13202283c0a3a193605340f2d192b0127021f0a1d081902125a032319]⟩,⟨2,0x568b8d02b9dcfd2d712a0b8a,0x110101200110,[.raw 2 0x35ddfd7 33 0x143c0f3a0a390a2d052c052b0127142414230420021f041d02161e1b012f020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2978.length) := [(0x7cb1b0e4d1bfcdcb82e1839c,3,38),(0x14146f967e66ceb893faa796c,3,40),(0x1f315162d112667c25d484c,13,22),(0x37f41d55a6008960c6f4e8b8,13,29),(0x161e56381844c100ec48c240,13,33),(0x106e156c2057e1a0d7f327068,13,54),(0x402da5c7783996143ca15d074,15,60),(0xca1f1257b6220e47a0c39660,16,60),(0xca9e58b735b70594e528e80e,17,43),(0x4671492a5830128fabf72924,18,43),(0x100e6cae7085887aa391f8518,18,44),(0x26e39d8fb50c5e4b93b2e9654,18,52),(0x165630324f82ba00925256cbc,19,44),(0xaf81cd2b448036aace982a12,20,50),(0x4ffa85c351dc343d9b89d2ac,20,60),(0x18403c7d55d4a15e6d28caae,22,39),(0x4c5532184902f4ce1a69d542,22,51),(0xddb525ace596e8b8bc5eb402,22,52),(0x11c7b01cba0d83259c33b8926,22,60),(0x85ddd8482f6ee8c7b198dd0,24,32),(0x2fcdb19957f37ec4e4611b40,24,45),(0x7376bd58439e5ed39c0dd652,24,50),(0x1193e12c66dae30df2502ae4a,25,49),(0x4c053526c3e8747eba536612,25,51),(0x19a10ecdcc0831d4f1fa7f7de,26,45),(0x10fbc2e919a394e3154704304,26,57),(0x648acb2352cde736409660f2,27,50),(0x138aab78c876095bb7d54f72,28,38),(0xd2bd88b9e2bfdbb2d455c2a,28,39),(0x1742d759914a082b2d900bf34,28,52),(0xb5f02483a4dbee0ed5e62a52,28,57),(0x176c421c9b46f0e7c9c6b7e08,29,29),(0x19fdde456ac3205d1988aeb68,29,31),(0xbfa55c26c4db1fc7667cfee0,29,32),(0xb8f7d84e7ccf899b27a49a,29,38),(0xd74a5606c170abd02f266ea,29,41),(0x228ab54580bcfec47dfb50f38,29,57),(0x15042a3580a3ab6d90a5bc6a6,30,49),(0x136b81c07dfc418c23105c4a4,31,31),(0x1ba657a9e067de487141d6c6,31,40),(0xf1246bef24f0010b7e9b274,32,38),(0xe25317ce563bfefbfe701f0,32,39),(0x6438d78e146c76449fc0d68,32,43),(0x1563620ff4ee6f5658d788220,32,52),(0x42042ce1f4e8ff4f156f7f656,33,57),(0x1776832637c370542b19f22c,34,38),(0x1e9680bc711e71badc1ef5a84,36,38),(0x6315f43ec8db63e90812c21,38,39),(0x4d6cb34cab35d5984b2aa757,38,45),(0x5fa8d735b9ec0ea84af818e1,38,60),(0x1dfe035a7f34018286af804,39,39),(0x36f272325c5fae4dd43ee720,39,48),(0x32c980b4111b4aae63846282,39,49),(0xbd380404da734afd29b375a,39,50),(0x3c9dc8dcc77e6a2d7137410e,39,58),(0x78647070ea09b95bb945c236,40,49),(0xfe2c245218d8e4dc9cb6135e,40,58),(0x8329c9fe3fb4a1b457ef3f,40,60),(0x2a4a2ecad853452ba0a647c1,41,45),(0x22e4cc31046ff20ef80fcc48,41,51),(0x3758b8b33f29a16133e62883,41,54),(0x510a2eafe6d6834c3550865a,41,60),(0x9f866eeaf402c1df9566880e,42,45),(0xa7a3badc18ae19174503cc20,42,60),(0x4ffd611f70287a9c8f7aeb8e8,53,58)]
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
theorem conclusion : AffineWireTree.Solves t2978 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2978

namespace W113Vega13.C00.N2980
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2980
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2980.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xb3c98623420eacafa4213e,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13802013c02]⟩,⟨2,0x3e15a9c47d21aab7a9226b6,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13c02012e02]⟩,⟨2,0x5f72086cbd1c39ad41a3780,0x1001100110200,[.raw 2 0x1f5f5ff 10 0x137020904012e020304]⟩,⟨2,0x120b8320b9a02e96801f65c,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x13702012e0209020306]⟩,⟨2,0x460e9ebf34b5fabb73ff46c,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x345d65c5006a22de535e01c,0x1011010000211,[.raw 2 0x1d77ff5 10 0x13102013c012e012b06]⟩,⟨2,0xa42c388723d42ab20cdde16,0x1000010101120,[.raw 2 0x1ff775f 22 0x13d02012a01290128012701261421461d141a01af11]⟩,⟨2,0x1f4b470df034199d5c78874,0x1001010210001,[.raw 2 0x1f77dfd 29 0x12f02463d0a390a360a2b012a012702211220081f161d0a1c04164619]⟩,⟨2,0x3f7fe930f00c7fc3301862,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013c02]⟩,⟨2,0xfceec206c3610ef7f5a0c,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b024b3d193b193a19321931322e322d042801270a1f1e1d14166419]⟩,⟨2,0x3de49d448cdcf7771beaf4,0x100100121100,[.raw 2 0x37df75f 8 0x12b020133020a04]⟩,⟨2,0x6c594819c70a8c921b57bba,0x100100111200,[.raw 2 0x37df57f 10 0x12b02013c0131012e06]⟩,⟨2,0x8cf1aad6c39b3964f08f9a6,0x1110010000112,[.raw 2 0x15f7fd7 8 0x13802013a020304]⟩,⟨2,0xf083b3db1d1467ad2c940a4,0x1000010201110,[.raw 2 0x1ff7f57 25 0x13d0201e12f0b2a0229022614215a205a1d6e1c141a03f413]⟩,⟨2,0x16545724abb24f80af75ee,0x1101111002,[.raw 2 0x3f5d57f 8 0x13a020304013802]⟩,⟨2,0x245dc4b00fa33816ac1533e,0x2001010110001,[.raw 2 0x3f775fd 8 0x12f020139020304]⟩,⟨2,0x6eca32d896c0de4b34657a8,0x1111001020011,[.raw 2 0x157dff5 27 0x5390a380a3605340531052d0220061d020d140314150135020304]⟩,⟨2,0x29a8143ac15724679b6099a,0x110121100,[.raw 2 0x3fd775f 27 0x13502030405390a380a3605340531052d0220061d020d14031415]⟩,⟨2,0x28a04c20091c4cac847d60e,0x110120100,[.raw 2 0x3fd77df 25 0x1350205390a380a3605340531052d0220061d020d3c031415]⟩,⟨2,0xf24ab95d9e6343f5fdbe7c,0x1001001210001,[.raw 2 0x1f7ddfd 23 0x13b02053d0534052b0a22041f021e021d02140a0a0f13]⟩,⟨2,0x187f8352c53749c40cc3c92,0x2110101000110,[.raw 2 0x35ddfd7 8 0x13902012f020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2980.length) := [(0xe31d3d13c042bf44a669c22,3,40),(0x66f633fd96a7bb5c4186300,3,42),(0x3948bcdb8016858776687f2,13,44),(0x644e2ef4ac6737efc0835a0,14,22),(0x4489c6547f923a465c576c0,15,43),(0xc3d3fe5ae650b695d7886c,16,32),(0x22af8a0643214e4291e75c0,17,29),(0x9b812dfd01c0e7bc8dce0e,17,44),(0x6d1335669de68d7a0d0393e,19,44),(0xdd2cec30d539178252af8a8,19,51),(0x64d93149b6604df0e0d4e74,20,51),(0x2bbf9391d9c0d6fb7c23d08,20,52),(0x30b03d5bfb91bc4653eff44,22,49),(0x6ea3f94fb0cdb2510f3df44,23,53),(0x10b0fa0a145b58fa1ffcbbe0,23,61),(0xc4112c063cc4b7dbe28208,24,24),(0x136653c93ab3e547c00234c,24,25),(0x696adbb8bca930dc413f4f4,25,49),(0x444d374de86246383e0aa1e,25,51),(0x2482a9422483b022e8144d3a,26,44),(0x8445d61fdb0a70fac24d232,26,49),(0xced97674eb5a420c4478e30,26,55),(0x18e2b9b9573ccb9ffd8bad24,26,61),(0x656cf3338c9038b123a5ec4,27,27),(0x32abd46c97e5b69097eef7c,27,49),(0x547ba71a1ecf7dda9f812c,28,40),(0x5c5b693d2458e92ade38540,29,29),(0xb2991984d0295881e21318,29,38),(0x512dc798a31b9c0c93694,29,40),(0x57a472a92d40c5281ab42e8,29,55),(0x18cd074708d060f7de9f7722,29,57),(0xceee96202f32de6927ba32,29,59),(0xd09f380607ab3c047eb9a76,30,50),(0x7b134e6f1e19bc341ae6350,31,31),(0x62145502a9b1adc6ad96e4c,31,32),(0x427c8a7ba07733adc81038,31,38),(0xdfca427c080f70edcc1e22,31,46),(0x1396c49af88417973b2ad58,32,32),(0xbc2c031cd0384aff6b076a,32,40),(0xdce214d8be999ccedc3bf90,32,50),(0x470fa800aa6534ffb56c612,32,57),(0x19e9bf566ee6b5a1859e692,33,43),(0xa64f8cbc519b98ae834ae06,33,44),(0x9b5cb9726031f0e226775f6,33,52),(0x24c33da0dc276162c6440e4,33,56),(0x4aa6cad1f85d7f7dc63a5b4,33,57),(0x22621b7f18e590f0c97bc6dc,33,61),(0x1ac2d4be58a26641e993eb,38,39),(0x3e25240055ebae76231d32e,38,43),(0x1c0f4d6ede909d40152ffa,38,53),(0x1a1d36ab6d4c779a4bc57bc,38,58),(0x12186bcfdcf035189deaed4,38,61),(0xb72ea72d0c271712a6b799,39,46),(0x11d5cb702767592d01d26ac,39,49),(0x4060c6a44fdabf1738158c,39,51),(0x30ae84dca0fe06cc79a466,39,54),(0x320aeb134298eee77e20466,39,59),(0x6b41ace3e0b95718a82af90,39,61),(0x4cde705cc1c8c175404336,40,46),(0x3aa59b3e754da0a2a4e4ecb,40,49),(0x31e3ab30da32d0bd73e0650,40,53),(0x3b921d3eaf102aba140eadd,40,54),(0x2b3d4da52f6b97c621d086b,40,58),(0x3fb832f88ae4564f3c41ae,41,54),(0x111d288cea25d50f3ea01d4,42,46),(0x20c101199ab21cc0d173693,42,49),(0x1d02b9ad66748d9d8eae37e,42,53),(0xa8108d264bc86897c95dcfb,43,55),(0x2e73481b5c7bb5f4abbefea,43,57),(0x3dd289f132c85e6eb37f295,52,55),(0x771e03691b62751f48965d0,53,53)]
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
theorem conclusion : AffineWireTree.Solves t2980 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2980

namespace W113Vega13.C00.N2981
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2981
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2981.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x4fc2c9b0e063e0eb7e2,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13002013d02240223020308]⟩,⟨2,0x5e9ae2173699d851040,0x1002010100110,[.raw 2 0x1ff77d7 8 0x13002013d020304]⟩,⟨2,0x35092fef8b14ede6ace,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x13702012e0209020306]⟩,⟨2,0x3a10cf26d29d12dcd8a,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x1176154f951a3221f7a,0x100100111200,[.raw 2 0x37df57f 10 0x12b02013c0131012e06]⟩,⟨2,0x86d9a54386d669c890,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13c02013802]⟩,⟨2,0x533888c289c519df5ae,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13c02012e02]⟩,⟨2,0x81ad942c5b9ca024bc,0x100100121100,[.raw 2 0x37df75f 8 0x12b020133020a04]⟩,⟨2,0x18cf8f046a0c29594d2,0x1000210100110,[.raw 2 0x1ff77d7 10 0x130022404013d020304]⟩,⟨2,0x48da2aaa0657b30108c,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13802013c02]⟩,⟨2,0xcc596cdd4fa9fc189a,0x1110010000112,[.raw 2 0x15f7fd7 8 0x13802013a020304]⟩,⟨2,0x230844cc9e87e0fb2,0x1110010001112,[.raw 2 0x15f7f57 8 0x138020304013a02]⟩,⟨2,0x4981559446227b22afe,0x2001010110001,[.raw 2 0x3f775fd 8 0x12f020139020304]⟩,⟨2,0x1965f8cabab2e465df8,0x112101011001,[.raw 2 0x35ddd7d 8 0x13d020304013002]⟩,⟨2,0x66a75acf614cd7a4e8,0x1001011020011,[.raw 2 0x1f75ff5 8 0x13302012b020a04]⟩,⟨2,0x18fbc3d90c10908d758,0x1011011020011,[.raw 2 0x1d75ff5 8 0x133020a04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2981.length) := [(0xc7f7ec195b7be458954,3,16),(0xb7aaf63a12bd5a6a730,3,19),(0x1b657b814b5470032ff4,3,20),(0x1a5ff8fafb4a252567b8,3,23),(0xa1dd2de95b6048d4fe0,3,24),(0x1237d47ebc471299cc0,3,40),(0x5270ecf86fef7fef9ac,3,41),(0xe5361c5b8ac381f4c636,3,44),(0x9afe8934d0f6b8ded0,13,29),(0x271f9d212fc7a4946a6,13,49),(0x88cc8df902d4355022e,13,56),(0x121504857b7021611a12,16,49),(0x68a335ad8e3ab8ab6ec,18,45),(0x428a7133365f967d954,18,53),(0xa750f2b4cec639dc,20,51),(0x3ca6612c80b98b09eb2,22,50),(0xe70c50d599074fec6a8,22,52),(0x21d01c4809b042d078dc,24,36),(0x12824d42fcc01c0d36fa,24,45),(0x60160f486e2128c91a0,25,49),(0x1f624ba9ebf87a5ed28,29,29),(0x1d446ea19a8b51ce89dc,29,36),(0x7d8765ad837e07465c,29,40),(0x4a69ea86aeb316fdb68,29,45),(0x4f07251be84d6896cdc,29,52),(0xe57b363a35df1b5d28,29,56),(0x4137df5f4c1c777c6d6,30,49),(0x162f046d51e168ba50c,30,59),(0x710d91e626013f5520,31,50),(0xe1fb65d469eeba84014,32,36),(0x38232fab00f92588e6e,32,55),(0x14afc30c7fd804cf9eec,33,36),(0x1a3587ebd10a4b4ce52,34,38),(0x1b20489d79269d6125c,35,38),(0xaea906d3d17df0a95c,35,40),(0x2627c75932da6c179bd8,35,44),(0xfdb13d97f502ceb0a0e,35,55),(0x200e521aebb395766c7a,35,57),(0x2023579d105b0c301c9a,35,60),(0x1e3616830d07b7326eb4,35,61),(0x28d6a6f3f12c65e7532,36,38),(0x336c0ae8e357dd942fae,36,51),(0x31ed02b2f1e5c17d243c,36,53),(0x6d614dc450bea86f7,38,48),(0xa2b1ccc939117ece2,39,39),(0x23a1c3a4e1c36dce6db,39,46),(0x42aafd5258b184beed,39,48),(0xd1aa7efec92f1bebf6,39,53),(0x10fcf7940873e8868d,40,40),(0x7c44f55ee78fb525e3,40,54),(0x25a34efb7d3ca5a39608,43,52),(0x178a8c9465070935989,43,55),(0x18c745a5ca7a410c961b,43,57),(0x1469d55d11be74563309,44,44),(0x1888ae2e6c1d5d0caba7,44,45),(0xb85e7612122f1285398,44,52),(0x2447a110c9e5f0366a56,44,56),(0x18d1f6b3d959224d63b0,45,49),(0x1800191cc653f5d25a2a,45,51),(0x508494e808cd336bfa2,45,52),(0x1090e5eea8fd587c7a67,45,57),(0xa122cb9dceda5fa0c4a,45,60),(0x14caccc565c074a85d66,46,49),(0x8ed3d8889f64c0a86aa,46,55),(0x20b3d5871d8c926d16,46,57),(0x29be6217780ac4613872,48,51),(0x98d946cb8d6cffdfda3,48,53),(0x8fb4280f66f57d14ab9,49,50),(0x79f3087672e5c2f90e,49,52),(0x1357863ff40720742745,50,53),(0x155a465400b5fe1ca67e,50,58),(0x9ea8e68890017e07717,52,55),(0x6f8403d3fcd088fc7f8,52,57),(0xdc90a01c95a504d7b59,52,59),(0xce6727941dd46502f00,53,58),(0xa9bd064ca72de17585d,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2981 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2981

namespace W113Vega13.C00.N2985
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2985
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2985.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xea3413ce456af84b1f7d5b4,0x110010001121,[.raw 2 0x35f7f5d 21 0x13a0205300a2d192c01270a240c1d081902172311]⟩,⟨2,0xe7c652147f478107b0439bc,0x1000100121100,[.raw 2 0x1fdf75f 29 0x12c0246372d350a340531052f0f2e052d0e20161d0c1a02151e0d7d19]⟩,⟨2,0x736b6d9f1d0883ba5351dd6,0x1001010100120,[.raw 2 0x1f777df 23 0x130020a3a0f370536052d0f2c1e240220061d020d1413]⟩,⟨2,0x7bed5263b0836163acf51d0,0x1001010200110,[.raw 2 0x1f77fd7 23 0x13002053a053601283c24322308210220021d0a1c3713]⟩,⟨2,0x42198d6aa31689884199ace,0x100100111200,[.raw 2 0x37df57f 8 0x12b020131020604]⟩,⟨2,0x1b6039bbd98dcc6437f8ae4,0x1011011000211,[.raw 2 0x1d75ff5 8 0x131020604012b02]⟩,⟨2,0x1492c55bd3b778c40b51e00,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012b020604]⟩,⟨2,0x1c186933a0ac4af071b9b98,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13902012e02]⟩,⟨2,0x252fc3673b3b41fdbb15ef0,0x110101011021,[.raw 2 0x35ddd7d 23 0xa3a0f370536052d0f2c1e240220061d020d1413013002]⟩,⟨2,0x13ec73dc9232e12354098a8,0x110110200110,[.raw 2 0x35d7fd7 35 0x1c33a5a354b340196325f30372d4b2b042a3c24018222521e681d201003b31b013602]⟩,⟨2,0x1356a11290c177e8011624e,0x1010010200110,[.raw 2 0x1df7fd7 27 0x13a0132012d060537053605350530052b021f021d021c04120f13]⟩,⟨2,0x7b57f1dfd60ba2577c021a,0x1010120100100,[.raw 2 0x1ddf7df 10 0x1320201370133012b06]⟩,⟨2,0xf14d4dac57ae1e6931176e,0x101001211011,[.raw 2 0x377dd75 29 0xa3a1937143605300f2d232b0a23041f061d0419021604132819013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2985.length) := [(0x351af333fcb8960ac519c8e,3,38),(0x11c43927d9548e150374bb24,13,45),(0x395291f85c9df7d5c82662d0,13,58),(0x175f5510fd03060c5d131a4,14,36),(0x1366ad02e515bbde2a7095c,14,39),(0x19bbe79ef986f5c2ef297320,14,45),(0x2d322a95ae746966ff6057e,14,54),(0x1d98513d978e4ff98ec9dcc6,15,44),(0x1050efd87633f2edbee2bbe4,16,49),(0xe2bcd956feeccd34d71834,18,18),(0x953f2befbc4827001b302c8,18,52),(0xbd80f8ee488b9d2cf0e3b2a,18,56),(0x4b2fe117dfb06cec7ee8248,20,48),(0x12c4ddce67846c7b9919e8e4,20,53),(0x1ad97b761c10eb8a58301714,20,55),(0xa354859bf70d5aaf1a14e0,20,58),(0xeb4d21b43cb5632451a6d54,21,36),(0xc936042a4ef66077805e9e,22,52),(0x573aae1b624d2f32771b54c,23,29),(0xaa2ab0ebc04c1644c543258,23,53),(0x2c1efc788b05cfbf2d043ca8,24,45),(0x1dcf60833c68a868254383ce,24,55),(0xe9b2d05ad9c373c16aad99e,24,58),(0x5ce906bff6c93e39d23f2d4,25,29),(0x1686c622859438cb8aaa0374,25,45),(0x95dfe91a3a4a23def30ddb0,25,50),(0x382b362492c01b5f5f16fc2,25,51),(0x2c781e78d6de1d697f5accc8,26,36),(0x5da3581a015e65e4cec176e,26,50),(0x2dc15370af26a53f9128ee94,27,36),(0xded914022aa2f3504299db4,27,50),(0x4dac5e503396b4ddf4510d2,28,50),(0x51d50225c533ebf41f53470,28,52),(0xd8124e03b2e9c65eae174ec,29,29),(0x2b6459215c17d3ab5bf4b688,29,36),(0xfd739137c31a7e605e1054,29,39),(0xdc44d672d6baa7756b34f6,29,40),(0x1ea88f35f26bb2f6e1d438,29,42),(0x16b929f845a2ddec3aa4ec62,29,52),(0x1cc1ff52d2ef6c9410ada94,30,51),(0x11b4712ad97d10285c01c78,31,54),(0x152685d37533b3303b7bda2,31,55),(0x14b7992eca9ad8eb5906d30,32,39),(0x702f86745c46c53cc2412c4,32,44),(0x373fadbfc3420c44989c1f8,32,52),(0x848a15da9c738f140073bec,36,38),(0x280ec6555572c93cdd38fa,38,40),(0x3123286fde94b95c5ea651c,38,44),(0x2178fe64f7df0cd9a03ac0e,38,45),(0x10978cf29056c4a665ca3bc,38,58),(0x3252a0a67e76137478a45,39,39),(0x1c94f0e241054952d023f87,39,43),(0x69bed2632b6e8bc62ba7e2,39,48),(0x1b230e8b22b50480908ba73,39,49),(0xef8d955b6d72fd9d3b5c6,39,52),(0x1d793ee05d0c30792700ce,39,54),(0x2727b9766add706cf8b9397,39,58),(0x2e5d06c29a9418400322397,40,49),(0x2fe083a6d78d335edb2ee11,40,53),(0x3b21c1e62e7acb16a32ccbc,40,54),(0x564c4d8260391a508127f0e,40,55),(0xc3881f649082c9bcba752,40,58),(0x2b3361de80d3dffb6c3c1af,42,45),(0x29f289942be9314a1c8098,42,48),(0x200e00d0c5399216583c349,42,50),(0xa47da86c232280542eb688,42,52),(0x236e2b774556de37aca4410,42,54),(0x1c8f7cb25e3fe2828a8907ed,43,44),(0xa913f6da9033a72e7c68ca0,44,58),(0xa9c231e70b4fbed566a067e,45,52),(0x13b6c654be89b33f2a06b365,47,50),(0x4ac576d39be788cfa988b4b,47,57),(0x185534954a63ba1ff7b6bf4b,48,48),(0x68a6fd742397c75cd6ce09,48,50),(0x1a5198c6c00cdea390d689a9,48,57),(0x15d9c91be5e9bc3c11feb205,50,53),(0xb411c6d579742c11e26d568,52,57),(0x47e4fe4f0f568f7229b2272,53,53),(0x1187a50e7ffd0ec485b8dd33,54,56)]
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
theorem conclusion : AffineWireTree.Solves t2985 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2985

namespace W113Vega13.C00.N2986
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2986
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2986.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x15efc05be881a544,0x2001101110000,[.raw 2 0x3f5d5ff 10 0x13a0201380137012c06]⟩,⟨2,0xcc428a1299c89dbc,0x100100121100,[.raw 2 0x37df75f 8 0x12b020133020a04]⟩,⟨2,0x348d17a679ee6aba,0x100100111200,[.raw 2 0x37df57f 8 0x12b020131020604]⟩,⟨2,0xf95cfded68d00aae,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12c02013a0138013706]⟩,⟨2,0x20fc5d6400024eda,0x1000100121100,[.raw 2 0x1fdf75f 29 0x12c0246372d350a340531052f0f2e052d0e20161d0c1a02151e0d7d19]⟩,⟨2,0x9993549f84a0685e,0x1000100111200,[.raw 2 0x1fdf57f 27 0x12c020a370536053505310530052e052b0220021d021b040e1417]⟩,⟨2,0x28dfb7ede075257fc,0x1001010200110,[.raw 2 0x1f77fd7 25 0x1300205380a370536052f052c1e240a230420021d041c1415]⟩,⟨2,0x40700c3b079fb6b0,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13a020137012e012c06]⟩,⟨2,0x3e8db40d41ca8b10,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13a0137012c06012e02]⟩,⟨2,0x17ca2b7d64ecd5cc,0x1001201110000,[.raw 2 0x1f7d5ff 12 0x13a0201370131012b022408]⟩,⟨2,0x449eb3c731a75e,0x1001001211001,[.raw 2 0x1f7dd7d 27 0x1360205380a3705350a320a300a2b0a240a23021e061d02101417]⟩,⟨2,0x375f73b9a8718b1e,0x1210010000111,[.raw 2 0x1df7fd5 10 0x13802013a0137012b06]⟩,⟨2,0xbb9415e0faf76cbe,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13802013a0137012c06]⟩,⟨2,0x600ae08e2468824c,0x2110010001111,[.raw 2 0x35f7f55 10 0x1380137012c06013a02]⟩,⟨2,0x42eba28ce9653b7a,0x1010010200111,[.raw 2 0x1df7fd5 14 0x1310224022306013a0137012b06]⟩,⟨2,0x9a4f4cc7d7507534,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x1330201370132012b06]⟩,⟨2,0x1786ad0e5c5d031e,0x1010120100100,[.raw 2 0x1ddf7df 10 0x1320201370133012b06]⟩,⟨2,0x1e96d0cd45e08de6,0x101021011011,[.raw 2 0x377dd75 10 0x1370133012b06013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2986.length) := [(0x67fd9203ce58004c,3,41),(0x8c62efdc4e6c312a6,3,52),(0x26885e43dca546dc,10,40),(0x478522bddca822b78,13,55),(0xfe7162945dee6208,13,56),(0x42598f0333f10caa0,14,35),(0x13cc6e13662e22524,14,36),(0x1c5982fe7110110e4,14,44),(0x304144a7c6f17e41c,15,44),(0x638d3cdd0a54b306,16,44),(0x589de1846be1344a0,16,49),(0x1b2043382705279a6,18,44),(0x657159dfd8af4874,19,44),(0x351238aacae7f52e4,21,36),(0x87ef1b987c6de014,22,49),(0xf23b44cf31e43982,22,50),(0x188d69891e6e28580,22,55),(0xc5c0d72bb9a1221c,22,57),(0x1fe58d7f2a3a63ee,23,53),(0x100fb53918c3b8c10,24,35),(0xf1e68dc84dda8143c,24,36),(0x3466639835c098cec,24,44),(0x2a3f12cd332b05314,24,45),(0x6ac7959a5b8d2ba2,24,47),(0x7a8b4495b0312230,24,53),(0xa4625c5836c673af6,24,55),(0x246154e0bd7ea5a40,25,44),(0xc7b99bb599fe43ec,26,36),(0x21286d33ab534ddf8,26,44),(0x80c81bccc485215a4,27,36),(0x2dfa7089b2532d6b8,27,55),(0x94ad28bf547bc766,28,50),(0x97d8a3399f14e64a,29,45),(0x312e224bae6e6d332,29,47),(0x120c9805e02bb74e,29,48),(0x15f747c1279adbbbe,29,50),(0x3245f493de083495e,29,52),(0x3a799141f992ffba,29,57),(0xc7cc3022ba5299b8,29,58),(0x27825e778c4f38080,31,35),(0x1bbecf495b9dd4ddc,31,45),(0x51151d54442c6c794,33,36),(0x4c392279569c7166,33,50),(0x14c7560307269e4a,33,52),(0x26986d614efcc96a,35,39),(0xadd83adfa9842db0,35,40),(0x489431dbf8ec785e4,36,49),(0x18e0a183de3bf4f0,36,54),(0x461108dc00728f17,39,43),(0x559ad9c44ce4c548,40,47),(0x2bcc92db63a52d1d,40,53),(0x61b22a7d9f2b22e3,40,54),(0x2f46e3512f6efae8,41,55),(0x1c616d47f84a3b7d,42,55),(0x11174b0e41b1b1539,43,52),(0x782a28b1d0523270e,44,52),(0x909085213875b9837,45,48),(0x434907a2eac8b0a47,45,49),(0xa6edd68a76ce94eea,45,51),(0xe40eb4a463031b5,45,56),(0x2a3a26732138cf7c7,45,57),(0x40f37c0619b3fa595,47,49),(0x6aa5e40c77fab469,47,51),(0x1fc349bcc44d6cc5f,47,53),(0x7a6361c4d1415ab42,48,48),(0x1d5c56c07a31ee3cc,48,53),(0x48d07275cac7d4506,49,55),(0x7dd2a13b874ea9f58,50,53),(0x1e29e7ee5f7f15980,50,54),(0x17b525aa0b9e3512e,51,51),(0x59e92e1d4007d9d57,52,56),(0x35ad6778e53268cd8,53,57),(0x1f7d07b0418dde6c0,55,56),(0x3ebba81bd23a901fd,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2986 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2986

namespace W113Vega13.C00.N2987
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2987
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2987.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x19117fdf0c5c89b5fb10e,0x1001010101120,[.raw 2 0x1f7775f 27 0x1370130012c060239013802370136012f032c06240223021d0413]⟩,⟨2,0x209433c11e9ee9d7afb18,0x1001010100120,[.raw 2 0x1f777df 23 0x130020239013806370136012f072c06240223021d0413]⟩,⟨2,0x2b4a3dca2ad92b28560c,0x1000100111200,[.raw 2 0x1fdf57f 29 0x12c02143905370a360531052f0a2b021d021c081b021a0216040e2319]⟩,⟨2,0x18cb85e27bf8ac298ecce,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c02053905370535021d021c021a040d0f0f]⟩,⟨2,0x2c58efc291a23527c4db6,0x1001020110001,[.raw 2 0x1f7f5fd 23 0x12f021e391e370a2c012732240821021f021d0a183713]⟩,⟨2,0xe432088cc3e5c28484d4,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x7edf442c8932d2bd86c2,0x110101011021,[.raw 2 0x35ddd7d 23 0x239013806370136012f072c06240223021d0413013002]⟩,⟨2,0x4cffb4763d295b417efc,0x100100121100,[.raw 2 0x37df75f 8 0x12b020133020a04]⟩,⟨2,0x2cc2908767eeb1aeac0e,0x1010110200100,[.raw 2 0x1dd7fdf 25 0x1320205380f370f3605300a2d142b0a22041f041d02191415]⟩,⟨2,0xf54127d59f19d35eaafe,0x1011010000211,[.raw 2 0x1d77ff5 23 0x13102053905360535052d0a2b0220041f021202111413]⟩,⟨2,0x2e8c4e46389564fb6ff4,0x110010200110,[.raw 2 0x35f7fd7 23 0x1390222040f36052c0a24021d021b0217021402121411]⟩,⟨2,0x3335e4fa593e79adb246,0x110101021110,[.raw 2 0x35ddf57 23 0x37393737192d552c01261e21161d0a180a106913012f02]⟩,⟨2,0x8c1182d5d12253113cf2,0x110110200110,[.raw 2 0x35d7fd7 29 0x1c83901c835042a012704d8220a1f1e1e501d1e1b6e1004bf15013602]⟩,⟨2,0x16b32c9ed8eb8f91a9928,0x110112000110,[.raw 2 0x35d7fd7 28 0x6439193832351933192c042701266424141f1e1d0a1b01c817013602]⟩,⟨2,0x12570a72080342c953604,0x110101211001,[.raw 2 0x35ddd7d 23 0x5380a370a36052f1e240a220620021d021c1413013002]⟩,⟨2,0x4d4b9a2209b7a06b32ec,0x1010120100100,[.raw 2 0x1ddf7df 10 0x1320201370133012b06]⟩,⟨2,0x92e630905eeb0cf77d4,0x1111001020011,[.raw 2 0x157dff5 40 0x4b3901fa387d3701e136323419314b2d01e12c03270226018c1d140d320a02c51b01370135012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2987.length) := [(0xc40f23225d696595e742,9,40),(0x3d544164f5d0e2334e502,13,54),(0x2c024a96ae97fe995e630,13,55),(0x193acc9732bea30832c68,14,36),(0x1a4b06675bf6f5775941a,14,45),(0xd6651389ae2cc86a974,14,56),(0x9617071858c45cb03952,15,54),(0x398e1434839a6dcbae26,15,55),(0x70d4030309f452a52bf98,16,49),(0x2ef9298a4b5214de9c394,16,55),(0x724807f6ff905d334db6e,16,57),(0xfa5eccfd0d7b29772326,17,45),(0x12efd46326a9897ac5838,17,56),(0x21bcc1feae916a1b355ac,18,29),(0x8fe53a621422d903ec6f6,18,44),(0x5d51fd0a9a12236c648,18,54),(0x53a4a15a127ce731a8a98,18,56),(0x271fe11e1f98101805714,18,57),(0x17af82a6b71fc6b17208,20,55),(0xadf530e935e59f8e77a4,22,48),(0x2fccb3be5ceba6b42c38c,22,52),(0xcc0fae39edd9e42636498,24,34),(0x3aed765fc0f5dde700dc8,24,45),(0x21819443b8bbda2c4c4a,24,50),(0x248220681b9d60d97c7d2,24,55),(0xb41b3fd7b5b6794de834,25,49),(0x258496ea9ee0d2d15f70e,25,54),(0x50775690f20bdc0bb1d98,26,44),(0x22fed2c8638abdb1a1ddc,26,52),(0x18c9aee58edb2f31ab572,26,56),(0x303b2eff5c4e38834c4fa,27,50),(0x1c99075fb821716aaa5c,28,39),(0x181e2eb882fe135008cee,28,44),(0x133b52b146a9980f280c,28,52),(0x87a04f2e6b540c82ecb0,28,57),(0x25809d06aa385443b0dd8,29,29),(0x2f6a63248f7f76fe7764,29,40),(0x2b62cf44a445d82c3594,29,51),(0x2aab09d05f3cf8665c0d0,29,52),(0x326b1d7966db720e738ec,32,44),(0x16e9413e75a85b6fbb392,32,52),(0xf8d6754b59bb20edb348,32,57),(0x283f3e24211dfb35ba480,33,44),(0x738c9f63dfdf09621a1e8,33,56),(0xa2544c1d48c086e6029a,34,39),(0x9959665d8e84fcd9c1b6a,35,44),(0x2f5fee0d2216ccc053408,36,38),(0xe5c842df9d88a55d740,38,54),(0x497980c36f8d496f30b,39,39),(0x120ec12c805fc84af595f,39,43),(0x4757945574487b6220f8,39,50),(0xf9c1ebba895b06f02ecf,39,54),(0x904b758d784c5dc4c56f,39,55),(0x48d54632a941177e401,40,40),(0x1005d15fa1acea1faeac6,40,43),(0xe508681527bbe2f8b5f7,40,49),(0xed9175566889c5d48962,40,54),(0x3d622a30b6a1f804722a,40,55),(0x52586e3794da8d7cd42f,40,57),(0x15a1c54adb0e20b63917,41,54),(0x9a2cb1057675183d35e3,42,57),(0x91bb3994dc1173c368eb7,43,44),(0x10cf02d1c1ae57d762b35,43,45),(0x815d4be22ab2d7399b14,43,52),(0x2777b4c92d0ea45c00213,43,56),(0x1235ce687076df84264d4,44,46),(0x843a2bb0be1748be0306c,45,48),(0x6783c95aa716256dcf1d9,45,52),(0x90a727ef852d7ed3c07c,47,47),(0x8657f2e01f5680dd6079,48,48),(0x59c14f90e44a2d58b2593,48,50),(0x2388f7cba260cfd6a781e,50,50),(0x1109d05ff75dd60d439df,50,53),(0x6ed8f5bbec739e48a3c5b,52,52),(0x255fb81854db3466f5a71,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2987 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2987

namespace W113Vega13.C00.N2989
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2989
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2989.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x391a579342,0x1000100121100,[.raw 2 0x1fdf75f 29 0x12c02053841372d350a3405310f2e0a230c20161d0c1a0215200d7d19]⟩,⟨2,0x38ac46ce82,0x1000210101100,[.raw 2 0x1ff775f 22 0x13902012a01290128012701261421461d141a01af11]⟩,⟨2,0xdc6f2e3e4,0x1000120101100,[.raw 2 0x1fdf75f 29 0x13902053841372d350a3405310f2e0a230c20161d0c1a0215200d7d19]⟩,⟨2,0x1796b5b46a,0x100100111200,[.raw 2 0x37df57f 23 0x12b0205380536053305320f31052d0220041f040e1413]⟩,⟨2,0x136cef8b70,0x1102111000,[.raw 2 0x3f5f57f 8 0x13802012e020c04]⟩,⟨2,0x85c9263d0,0x1201111000,[.raw 2 0x3f7d57f 10 0x1380201310224020b06]⟩,⟨2,0x16ccd849dc,0x1101211000,[.raw 2 0x3f5dd7f 10 0x13802012e0222020c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2989.length) := [(0xfd0aa80450,3,16),(0xbe881f47c,3,40),(0xc338efed1c,13,35),(0x386263af8e,13,55),(0x1eaa33a900,14,43),(0x47e3dd1cd0,14,57),(0x61e55d0f60,16,55),(0x88d73aa4c,18,43),(0x16108f3f38,18,56),(0x249e28bf28,19,35),(0xd32cda794c,20,35),(0x59c61a1470,21,57),(0x1d4f13aa3c,22,22),(0x7fe4c5e54c,22,29),(0x51d324d3e2,22,43),(0x3eb41062e0,22,44),(0x5a237d2724,23,35),(0x3b8a89c66c,25,55),(0x546b349300,26,35),(0xb590515edc,26,44),(0x896c6cd040,27,35),(0x467e48ecec,27,57),(0x6bc9219554,29,29),(0xb083c2440,29,33),(0x39db5cd98c,29,43),(0x13ccfe6a00c,29,46),(0x5ac4d2c4ee,29,49),(0x52b2ac526,29,53),(0x5392066234,29,56),(0x370afd5cb4,30,44),(0x1d284fe63c,31,33),(0x1a1ed2081a,31,44),(0x66c4aae80,31,46),(0x1cd8f34b44,31,56),(0x14e47ce31a,31,57),(0x7693f7b2b4,33,35),(0x87f9c18c76,33,43),(0x63730f844,33,44),(0x4385ef44f8,33,56),(0x7d2bf1a966,33,57),(0x95dd7640e4,34,34),(0x19686a48c88,34,53),(0xc1a895504,35,40),(0x75948418,35,41),(0x43a6deb54,35,42),(0x14b32dc47e4,36,36),(0x25a1e81735e,36,53),(0x2a328d3d90c,36,55),(0x3dd71ddaf,39,43),(0xc8b1ff0bc,39,46),(0xc8b1ff0bc,39,49),(0x234db1fec,39,56),(0xc33c728d8,40,44),(0xce0d68e46,41,44),(0x5690acc1c,42,43),(0x87f8e3636,42,56),(0x4b3e7d7c59,43,54),(0xc48e59201,44,53),(0x1f5bcfd9d60,46,49),(0x139961e825c,46,54),(0x7f47c560b3,46,57),(0x19c30623bc6,47,55),(0x139961e825c,49,54),(0x1bd42ab5d3c,49,57),(0x8004d4c9eb,52,53),(0xe567347801,53,55),(0xa3a1dd97ef,53,57),(0x11b519b641f,55,55),(0x142c7af875e,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t2989 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2989

namespace W113Vega13.C00.N2990
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2990
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2990.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x1196b6ee62472c3fd2df0,0x1001010100120,[.raw 2 0x1f777df 12 0x1300201390137012c022408]⟩,⟨2,0x750630a6fbb53540946,0x1001120110000,[.raw 2 0x1f5f5ff 16 0x138013401310224080137012e012c06]⟩,⟨2,0x15064216ad6348f218464,0x1020110101100,[.raw 2 0x1fd775f 10 0x1370132012c06013902]⟩,⟨2,0x4782ee6744e2c3a64f4c,0x1001010121100,[.raw 2 0x1f7775f 18 0x138013701340131012e022c0c0139022404]⟩,⟨2,0x17e3c8a533492fe77d34e,0x1102111000,[.raw 2 0x3f5f57f 8 0x13802012e020c04]⟩,⟨2,0x12ab7d58610d3f6ebc58,0x1101211000,[.raw 2 0x3f5dd7f 10 0x13802012e0222020c06]⟩,⟨2,0x4e84b8691def388bf444,0x1201111000,[.raw 2 0x3f7d57f 10 0x1380201310224020b06]⟩,⟨2,0xf2cf1fe0a46281637874,0x1001010200110,[.raw 2 0x1f77fd7 16 0x130020139013701360132012b02240c]⟩,⟨2,0x1edccc5d90b8a219e846e,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c021439193719350220021e021d021c021b041a100d3c15]⟩,⟨2,0x4ab74eebb60655667594,0x1000100211100,[.raw 2 0x1fdfd5f 25 0x12c02193864371935192e032a022901962332220a1d019613]⟩,⟨2,0x90f3fc1ab186b088b946,0x100100121100,[.raw 2 0x37df75f 8 0x12b020133020a04]⟩,⟨2,0x6c4a6576b1c8bc2ffba6,0x100100111200,[.raw 2 0x37df57f 23 0x12b0205380536053305320f31052d0220041f040e1413]⟩,⟨2,0x43cc6e095a04561e8b0e,0x1001010120100,[.raw 2 0x1f777df 20 0x13801340131012e012c0a01390137012c022408]⟩,⟨2,0xa4dc0b6399710c0c8ad6,0x1001001211001,[.raw 2 0x1f7dd7d 25 0x136020a3705350a320a30052e0a2b0a240a23061d04101415]⟩,⟨2,0x608c3eb8a3ec3f1b485e,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020138020c04]⟩,⟨2,0xe11b19dc6ea70c5afe5c,0x1110010200111,[.raw 2 0x15f7fd5 10 0x12e0222020c06013802]⟩,⟨2,0x20fff083f0c752642d56,0x1110210000111,[.raw 2 0x15f7fd5 10 0x1310224020b06013802]⟩,⟨2,0x789a7bbbc13dceca68fa,0x1001001110020,[.raw 2 0x1f7d5ff 12 0x12d0201370131012b022408]⟩,⟨2,0x3e1a7ed0e164ea1d5576,0x110101010021,[.raw 2 0x35dddfd 12 0x13902240401370130012c06]⟩,⟨2,0xce93f910b24ee712e30,0x110110200110,[.raw 2 0x35d7fd7 25 0xa3705350a320a30052e0a2b0a240a23061d04101415013602]⟩,⟨2,0x943ed0f4a19087da14d2,0x121001010011,[.raw 2 0x377ddf5 10 0x1390201370132012c06]⟩,⟨2,0x2d3e426d58386756ee92,0x1001001210011,[.raw 2 0x1f7ddf5 12 0x12d02000401370132012b06]⟩,⟨2,0x10cf10d74e2eb4aa8d02,0x1011011020011,[.raw 2 0x1d75ff5 8 0x133020a04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2990.length) := [(0xbd72a4930ade02bce54,3,40),(0x5f5e994ea0bff4d6c072,13,44),(0x771441d7760f2cd36c32,13,51),(0x132669dc1dff10903b8ac,13,52),(0x6b19d80ed559b376fd9d4,13,55),(0x689d505d1b409ad2464d4,14,44),(0x2d9e065d4e6746765d68c,14,46),(0x9411c2e4d7ed1cbc498e,15,44),(0x1db2b9206c3423fcd020,16,22),(0x1e97ba9034de8d61b90de,16,43),(0x376f00ae199abf9d998ca,16,44),(0x2c053dd623c74fadab996,16,49),(0x1471690d6f499e7c07b3c,18,35),(0x1104187da193070d1cfcc,18,44),(0xfa1973939e1d9412b6c6,18,46),(0x42e3035df37f4bfef818,18,49),(0x195f9e6158799a77fe040,20,34),(0x19ad16edf88960958e42,20,52),(0x3bc5899b4b16d39f47ba8,20,55),(0x36edb163a176707872f30,22,34),(0x1a2c948e5811406fa26ac,22,36),(0x6d62caf35639677643e8,22,47),(0x16ef5f832de69f64568,22,52),(0x215feb2808a7418aef38e,22,55),(0x10ac66e757c7ea89d2bdbc,24,35),(0x33a663baa79a3804414bc,24,36),(0x8b2d169d3b3694b30278,24,45),(0x4e833d052fc7eff0398,25,47),(0x44ed438e049dfbeb1b30e,25,49),(0x99ac5a2dce3b8fd49c3d8,26,36),(0x4e316fb396abc41fe1a1e,26,44),(0x22d1e63b88e3c168bd892,26,52),(0x14f3a9dc83e2e47006528,27,36),(0x2f88dfba1939a546e64c,28,36),(0x161c30609888a2d6db404,28,47),(0x129f6cc417e9a011c9bec,29,29),(0xf2b97f57a8a092aab7c0,29,52),(0x280ded42ddf0f3681be0,29,55),(0x557e7257dbc5525ac6ae8,33,36),(0xecc968982329b0792b10,33,52),(0x47a588370fa334a053d2,35,39),(0x2adbcf47ce949306f60c,35,40),(0x48f01e6b23ebb9e6f11a,35,42),(0x74301ae62afbd9657dcc,36,38),(0x28b80525f9a5377bebf5,38,44),(0x1333d1d9d6244d73e58,38,52),(0x4f475f9ec9e388c3c6,39,43),(0xedbc9e6026b4e131e2b,39,48),(0x2b1ec7c26a627fdc64c3,39,53),(0x3ed1da6b32621a19c933,40,47),(0x3af9bd05ea0e455df61f,40,53),(0x12ac00cdee6d569d82e,40,55),(0x159db45aa99c5ad37bb0,41,47),(0x2200b02300c6b6b45a5e,41,55),(0x1ecdf053c6dd0032ab63,42,48),(0x114a2d33766321b1e2be,42,50),(0x1f813966c769ec805f8d2,43,50),(0x2b946855254ee3f19e5ae,45,47),(0x24568f9ee991085089833,45,48),(0x4c75592dd6d1cdc0e5a40,46,49),(0x5734b4a74013d3ba413b0,48,48),(0x3b52d919a152852b4d8d0,50,50),(0xb16ad5ac8208e9d1eeb8,50,53),(0x161a73e59fb1fcf8dfad1,50,56),(0x2a2c576d2261a49b88318,51,51),(0x5e8d8e2469c8ba6a1e93d,52,57),(0x5990c9565bf818cade102,53,56),(0x47f74dd53cd59ecf74a08,54,54),(0xae0ef4eaec6272c47156b,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2990 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2990

namespace W113Vega13.C00.N2992
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2992
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2992.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x971b5b13836e6d618a8e,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0xd5df1bc59977fa9bcbaa,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x12f020136020604]⟩,⟨2,0x8adc1657fa2863a32e1e,0x1001010120001,[.raw 2 0x1f777fd 25 0x12f02143605350a330a2d052c06210820021d0218020e1e15]⟩,⟨2,0x5ea9e5b54e6ed5838674,0x110101021110,[.raw 2 0x35ddf57 25 0x143605350a330a2d052c06210820021d0218020e1e15012f02]⟩,⟨2,0x120bcd14b00ae2d1ad5ca,0x1001010200110,[.raw 2 0x1f77fd7 23 0x1300205350a2f14240a230420021f021d021c0a030f13]⟩,⟨2,0x8afaca0662cec6493f60,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x2a703677b44ecfc0c32e,0x110120001110,[.raw 2 0x35dff57 8 0x13602012f020604]⟩,⟨2,0x7bdce022303528697f4c,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012b020604]⟩,⟨2,0x304dfd68bb54e1384304,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0x25425a0edf4e18f4fc98,0x100100121100,[.raw 2 0x37df75f 8 0x12b020133020a04]⟩,⟨2,0x16cd1ac1a2a7b775d28c,0x110101211001,[.raw 2 0x35ddd7d 23 0x5350a2f14240a230420021f021d021c0a030f13013002]⟩,⟨2,0x2241a6bbb0a50a623b8c,0x2010110100100,[.raw 2 0x3dd77df 10 0x1320201350133012b06]⟩,⟨2,0x171c0802d151ef6f0cac,0x1011011020011,[.raw 2 0x1d75ff5 8 0x133020a04012b02]⟩,⟨2,0x19b63793be1ccced92a6,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2992.length) := [(0x2c5ccde727106b56dbba,3,38),(0x7537ab625cbc854e2312,3,40),(0x21c4c8530dd59311e7c0,3,42),(0x202132c4303054dfb0d70,3,50),(0x79c9fa7461936c97360,9,39),(0x947d0fb3dd4279e7b3dc,9,40),(0x1295a70f0a1811847fe5c,13,43),(0x80407d61f4f9be1e6fde,13,45),(0x1afc7a468dddd051d72c,13,47),(0xe1a381f4090e0b0cdcb2,13,53),(0xc974ff90d130f218a6b4,14,35),(0x1c03ff30c990708db6d62,14,53),(0x66777e3e0ceb20574c4a,16,49),(0x65005ad38a131538bef4,17,45),(0x7226e41427b7912a76c6,17,54),(0x5f58be94b98a7deea774,18,52),(0x1573ca7f29fc72e8a67bc,18,54),(0x433b2238269466af85bc,19,45),(0x24bca86e320ed3ae8718,20,29),(0x135b05ed18b253d2b4f44,22,51),(0x2408811dbe01da7aa057a,22,54),(0xac5e1efeb6d9dd8fb664,24,29),(0x9bd98c9a154b0865fae0,24,36),(0xa2d1e3375c5b12384bdc,24,47),(0xdd2bc23c418d108c4e3e,24,50),(0x15b4abbfc1e2d9ff60b2c,24,53),(0x1a21d8a69b20c8cf9bbfe,25,49),(0x2d0bd582df908257c92f4,26,44),(0x15c4545e347f1744d5548,26,45),(0x121d1f869150ebd84f4e,26,48),(0xca4fb1a56c8eb1b071f6,26,52),(0xbf20dc2760b1116ef56c,26,53),(0xe2a679bc2f8da14ae0ac,26,54),(0x1fcca64851859700c003c,27,54),(0x3efda1ac7ae987cd432,28,38),(0x937d2c66b493a99f140,28,40),(0x7b40dbb36e8b7730e082,28,50),(0x23e7fd3086a2b33b211a,28,52),(0x64b993d5a8716321e580,29,29),(0xc0147e7b6893462f338c,29,45),(0x3afad9d3e8ae6669808a,29,54),(0xf6489ae06b1a75d24b54,31,46),(0x80b627bcc98406abe752,31,50),(0x14e1e6de0388756e749c,32,36),(0x85a5fd74d6e4b6aa97c6,32,45),(0x21c443eec29706fef0722,32,50),(0x3ee010b829130783cbd28,33,44),(0xec284fcf9a5c4d2102,33,45),(0x251c3ffee36272ab5abe8,33,53),(0x1f53a26fd7c111448890,34,38),(0x5e610cfec7257c72fea46,34,49),(0x82bd961d3c3ead319068,35,38),(0xeb90c9257b433d9bc154,36,38),(0xc973d807d0a92f8b22108,36,46),(0x1651ec284966446e93146,36,49),(0xb6e60bc546bfbcab785,38,43),(0x1a0b83030c674d361205,38,47),(0x1da4e1ef2fc6a089a114,38,53),(0x3453f6b561f4deb3e3d6,39,45),(0x2b29ce527f521076ee1b,39,48),(0x24756cc62598e5f447b2,40,47),(0x299d14a74e417f8ceea7,42,46),(0x1c3f0e2f382f7a0fe888,42,51),(0x12e0ced5b088c148f7d16,43,44),(0x1d24ec37c233fa0069fd6,43,45),(0x1deb52bd988b4f7e3641a,43,52),(0x3f101f6c2d5fbb3c361,44,49),(0x4d4edda2c83bdbfb0aa03,44,52),(0x1a5ace2ac8ac088a2dd55,44,54),(0x20614407ae863cd0cc37b,45,45),(0x4ed32b6d86d2ad9962281,46,53),(0x125bbbd492893101a289a,47,49),(0x920ad5db74949e8bf5eac,47,51),(0x11f6a41d2d18ea968d203,48,48),(0x11e0ad77f8bfa411d253e,48,51),(0x4e7400cf9465df541cfaa,48,54),(0x41841d433d371d260838,51,53),(0xc78124652e2d1fe4d584,52,53)]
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
theorem conclusion : AffineWireTree.Solves t2992 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2992

namespace W113Vega13.C00.N2994
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2994
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2994.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1257c8678f8fd179e2853e,0x1001010101120,[.raw 2 0x1f7775f 21 0x1300203040a370536052d1e240220061d020d140f]⟩,⟨2,0x14e45b4fd63cf5ce251a2c,0x110010001121,[.raw 2 0x35f7f5d 21 0x1370205300a2d192c01270a240c1d081902172311]⟩,⟨2,0xa6d509b3a009fb0dc4a7c,0x1001010100120,[.raw 2 0x1f777df 29 0x130022d37053605350a331e2d052c01285a2406210620141d5a034b19]⟩,⟨2,0x1fe3d13f046ee1b347d3aa,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x16b418beeaaf759fb2baaa,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x3f4b9628310551a196132,0x1001010200110,[.raw 2 0x1f77fd7 23 0x130020a370536052d01283c242823082102200c1c3713]⟩,⟨2,0x1541b7b72c5378e56a9f16,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012b020604]⟩,⟨2,0x129e576164764584830cbc,0x110110201110,[.raw 2 0x35d7f57 23 0x233705341e2b01290a240a22101e021d0e144b13013602]⟩,⟨2,0xd3705193791bfd4070ebc,0x1001001110002,[.raw 2 0x1f7d5ff 19 0x136020a370a24011d011b0118011401120a0f]⟩,⟨2,0xf73e134a7c6d50f92cbec,0x110101010021,[.raw 2 0x35dddfd 21 0xa370536052d1e240220061d020d140f0130020304]⟩,⟨2,0x8f3f605db5a4d812f95ca,0x2101001011011,[.raw 2 0x377dd75 10 0x1350133012b06013202]⟩,⟨2,0x3cc319d82e6e05e0b98e2,0x110101011021,[.raw 2 0x35ddd7d 29 0x2d37053605350a331e2d052c01285a2406210620141d5a034b19013002]⟩,⟨2,0xa48ac450d160068e9ea56,0x1001011020011,[.raw 2 0x1f75ff5 25 0x133020f370a3405320f2c052b0820061d021c021602141e15]⟩,⟨2,0x71f5a95d32e9b6afc49be,0x2001011010011,[.raw 2 0x3f75df5 10 0x1330201350132012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2994.length) := [(0x17a2256f424b19b5e85346,3,38),(0x34e4071a88087c5309bba,9,40),(0x297999bf31fb99a0f8a76,13,43),(0x1cbc3559c053c0cd912a4e,13,53),(0x5f28c204b2c05c2d79bcf6,13,55),(0xb25de88efa791e932a050,14,29),(0x23b165586fee25fffcde7c,14,36),(0x13831066bce0286f7174aa,14,43),(0x2eb5525a0385086ab8084,14,45),(0x29506ce7693e2c6d2ebb16,14,53),(0x73beb929207e14f53ea18,14,55),(0x3c3c159f1fa679e66b5b7c,15,44),(0x675f358569ea0be6e17b8,15,52),(0xa5a5b26f7a0ba26f9330,15,55),(0xa6d2ee5c196438303aab6,16,49),(0x46f2c206911498e9573daa,16,55),(0x63e0e96af3c9037e3514a2,17,45),(0xd0730e35050e4ef3e031c,18,29),(0x1e5ce0b52b68f1488aee5c,18,54),(0x949d4e6d46cf585dd7431c,18,55),(0x2aafb1d806c2c95de3d93e,19,52),(0x47d8e61df40201515b5e60,20,47),(0xeb5a211e1a8953defc73c,20,50),(0x36e0c1777d7132da78162a,20,55),(0x99fcdce74c4fecaf18996,22,47),(0xca185cc9fa7db15e5b388,22,52),(0x1edfe80dbd572d613f22c,23,45),(0x142ef61ce88e3b833b4ad0,24,29),(0x554fef0687f72c8ab4110,24,40),(0x4eabff243c33e680f33dca,24,45),(0xbe47d0bcccd92c93df774,25,50),(0x323250a15652bb967989c4,25,51),(0x9c38276df494416a958f0,26,45),(0x32d9131378fa1a331aa25a,26,50),(0x1d3acdca4a5f0d14272c4c,26,53),(0xc1259126521d70743436c,27,36),(0x2359de881f3b0bd12e5a84,27,50),(0x573b376997f05484b1be,28,39),(0x216269cf23b32e45045fcc,28,50),(0x5cf2ffb24d2661126c0c8,28,52),(0x35cc78f9882d78e194d8e0,29,29),(0xb9c6ed6e8a4f62fd08f1d0,29,36),(0x4ee4ee08140e414ec4ad2,29,39),(0x23a62ec748e131d8a9738,29,40),(0x9c048a01f40dbaab1d008,29,44),(0x11520fd71a30755754d4b6,29,50),(0x324b5c72db2464e7ac360c,29,52),(0x1272dbb6faae1223855bec,30,50),(0x15b67360afd093d2947646,31,46),(0x242359e90e4dff8bf0d234,32,36),(0x3a2c0b7cf8e32ffedbd82,32,52),(0x17f18b19d747779cf4555c,32,53),(0xb31af1f0066cd99d8206c8,33,36),(0x3d75570d0ea6135de9378e,33,44),(0x7fb77966c91f5bdbfb04a,35,39),(0x15de21721a8e71d763f71c,36,38),(0x2bc327543399ce5e7f54,38,40),(0x6b98a1603d61d67b9ff37,38,43),(0x36d3b10c84674b1a40b5,38,45),(0x59ad390386ae3a9d83c1,39,39),(0x1dcd507a99294df846852,39,46),(0x2b8c0486cefa6cfb34e62,39,50),(0x15380c7ce2cb924dcfc6,39,54),(0x851347a42a227fd39bc57,39,55),(0x7ce50b230ec6178365577,40,54),(0x297aad23b7876eeb00515,40,55),(0xa372d408d4150fdd2ff2,41,48),(0x8ff7e03d45363916180e,41,50),(0x56d183226419d7e74bc3e,41,54),(0x3e0161e8e9df0edd4ca33,42,45),(0x5d564d36605ab45864614,42,48),(0x3ab564bf9685979f88051,42,54),(0x5bf61f542248cf15783f74,43,44),(0x3c0110db95ba70f2ba6a44,43,53),(0xe2faf7579470ffd809fda2,44,52),(0x2c796a7f73579ece92c2ec,52,53),(0x3b178ee9fc8a5972e4250,52,54),(0x85955b0d47ff894b90764,53,55)]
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
theorem conclusion : AffineWireTree.Solves t2994 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2994

namespace W113Vega13.C00.N2995
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2995
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2995.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x40443,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x50c21,0x1001010200110,[.raw 2 0x1f77fd7 23 0x1300205350a2f14240a230420021f021d021c0a030f13]⟩,⟨2,0x1e329,0x1001102111000,[.raw 2 0x1f5f57f 8 0x137020304012e02]⟩,⟨2,0x18fd7,0x100100121100,[.raw 2 0x37df75f 8 0x12b020133020a04]⟩,⟨2,0x1b905,0x2101001011011,[.raw 2 0x377dd75 10 0x1350133012b06013202]⟩,⟨2,17823,0x1001011020011,[.raw 2 0x1f75ff5 8 0x13302012b020a04]⟩,⟨2,44520,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020137020304]⟩,⟨2,4688,0x1011011020011,[.raw 2 0x1d75ff5 8 0x133020a04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2995.length) := [(3887,0,0),(5850,0,1),(6696,0,2),(7264,0,3),(8323,0,4),(7939,0,5),(6997,0,6),(7591,0,7),(6876,0,8),(8617,0,9),(7906,0,10),(6737,0,11),(8273,0,12),(3648,1,1),(6468,1,2),(7852,1,3),(8101,1,4),(7379,1,5),(7557,1,6),(7347,1,7),(8748,1,8),(7683,1,9),(7172,1,10),(7911,1,11),(8403,1,12),(3762,2,2),(7793,2,3),(7311,2,4),(7686,2,5),(7961,2,6),(6875,2,7),(8710,2,8),(6714,2,9),(8496,2,10),(7697,2,11),(7585,2,12),(3724,3,3),(7369,3,4),(7447,3,5),(7455,3,6),(7292,3,7),(7492,3,8),(7352,3,9),(7340,3,10),(7347,3,11),(7446,3,12),(0xd10c4,3,14),(0x177de1,3,29),(9879,3,38),(0x475df,3,40),(0x9d5594,3,44),(0x162136,3,49),(0x22876b,3,50),(0x1cf3b7,3,51),(0x216a63,3,52),(0x24232,3,53),(0xf457d,3,55),(3882,4,4),(7319,4,5),(7424,4,6),(7442,4,7),(6446,4,8),(7658,4,9),(6577,4,10),(7906,4,11),(7598,4,12),(3709,5,5),(7746,5,6),(7479,5,7),(7792,5,8),(7356,5,9),(7899,5,10),(6996,5,11),(6877,5,12),(3670,6,6),(7132,6,7),(7494,6,8),(7481,6,9),(7331,6,10),(7076,6,11),(7506,6,12),(4399,7,7),(7326,7,8),(8644,7,9),(7627,7,10),(6968,7,11),(7362,7,12),(3677,8,8),(6699,8,9),(7367,8,10),(7510,8,11),(6896,8,12),(4203,9,9),(7008,9,10),(7331,9,11),(7210,9,12),(4319,10,10),(6823,10,11),(6735,10,12),(4071,11,11),(7908,11,12),(3758,12,12),(16294,13,52),(7422,23,29),(0x2cb01d,24,35),(0x281743,24,36),(90922,24,45),(0x5441f,29,36),(13426,29,39),(9746,29,40),(0x47f69,29,47),(0x66304,29,50),(0x3dfa5,29,52),(0xbf531,29,54),(10122,29,55),(0x1ef52,31,34),(0x853aa,31,35),(0x15fc8f,32,36),(6340,32,40),(0x2f593,32,52),(93161,32,53),(0x89eb0,33,36),(0x27f0d,33,52),(0x58d50,34,51),(62957,35,43),(0xf2450,35,44),(0x1ed27a,35,50),(0x3fc87a,35,53),(0x23885b,35,54),(91737,35,55),(6270,36,38),(0x14464a,36,43),(0x1c82d,36,44),(0x2efb2d,36,46),(0xc2a86,36,47),(0x389c64,36,49),(0x35aa0,36,51),(0x31cb9a,36,54),(21664,38,47),(11936,39,46),(23,40,40),(0x23de1,43,45),(0x3af21,43,46),(46272,43,52),(0x6608a,44,47),(0x10c219,44,52),(0x6ebf7,45,47),(0xaaf73,45,48),(0x2f071,46,47),(0xc2454,46,48),(0x7a0db,46,53),(0x1b0ac5,47,50),(0x69b81,47,51),(0xce51d,47,52),(71082,47,53),(0x36dc1,47,55),(0x5576b,48,49),(0x3f063,48,51),(0x6e079,51,52),(0xbf3f9,51,53),(0x88216,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(295,![13,-39,10,0,-5,20,-5,-8,-5,-6,40,-26,2]),(700,![24,-3,-1,-8,-16,-6,-13,40,-30,9,10,22,-6]),(523,![14,-24,9,0,21,-8,6,-40,-22,-23,-7,24,22]),(917,![20,-40,8,0,-10,23,-10,3,4,-3,24,6,-32]),(533,![40,35,14,0,-19,-9,1,19,-29,-16,-18,27,-25]),(667,![20,0,-20,0,19,-33,28,-6,40,-7,1,3,-24]),(1005,![36,-19,-40,0,25,3,-4,23,-25,38,-16,-10,13]),(362,![10,40,-3,-2,-21,-1,-8,22,16,19,-22,-11,-24]),(1007,![25,-22,-17,-1,9,5,33,2,3,2,-9,22,-40]),(0x1e17a,![1,-4,1,0,3,1,2,-3,-2,-2,0,1,-1]),(405,![7,-40,10,1,33,7,15,-29,-16,-21,-5,11,-10]),(97,![5,-35,1,-1,-18,15,27,16,18,15,36,-40,-23]),(753,![27,14,-11,-8,-22,-6,40,18,-26,-12,5,33,-20])]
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
theorem conclusion : AffineWireTree.Solves t2995 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2995

namespace W113Vega13.C00.N2999
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2999
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2999.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x6ecae4eebfeb7930ac,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x2e42d58b25f95d4120,0x100100121100,[.raw 2 0x37df75f 27 0x12b026437193619341933322f192e322d01280426281d14197d17]⟩,⟨2,0x1c29d67056eff9824c,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0xe36b2c32047189e93c,0x1001010200110,[.raw 2 0x1f77fd7 21 0x130020534052b01281e2428230621021d041c2311]⟩,⟨2,0x81a2b4610f57dd5fcc,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012b020604]⟩,⟨2,0x1c5e2da33dc347b1c4,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,0x366b5b9033ffc33960,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x12f020136020604]⟩,⟨2,0x35241fc4152a42ccec,0x1001010120001,[.raw 2 0x1f777fd 21 0x12f0205370a360533052d02210420021d02110f11]⟩,⟨2,0x2186508e4f14490a7c,0x1001010110002,[.raw 2 0x1f775ff 8 0x12f020134020b04]⟩,⟨2,0x7a0e9861d006ca1800,0x110120001110,[.raw 2 0x35dff57 8 0x13602012f020604]⟩,⟨2,0x31da5aa553642317c,0x110110001120,[.raw 2 0x35d7f5f 25 0x1360205350f340f2f052e192d0a23021d021a021304122315]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2999.length) := [(0x137118950dd5295170,3,38),(0x4528bbe294c9e9950c,3,39),(0xa7a15701425479170,3,40),(0x3c873df6b47a10d6f4c,3,44),(0x783dfa94aa8f940640,3,53),(0xa63dbd442289f7b340,9,40),(0xeaaafc91953d83b7a0,12,29),(0x31c8a8f2944cc897ba,13,45),(0xd6ceafd1e1eb93ba08,13,55),(0xe510725bbb336b0c30,14,18),(0xddbc315311eb8f85ce,14,45),(0x1aad9561ffbdeceff38,14,55),(0xaa8b011638aa2944a8,15,55),(0x1a976caba86cb9e5626,17,45),(0xa96d67e4e84c439ee4,17,54),(0x1134a4b9a8c55064e94,18,49),(0x9d5369ee0c671bb3ec,18,51),(0x1b5dc9474c6aaad515c,18,54),(0x7fe9bd5887cedb9004,20,47),(0x436c8f7c076c4a8308,21,55),(0x7e2279514b524ddf9c,22,47),(0xa4f83d6c03b837fec,24,40),(0x44e64a19fc73b5163a,24,45),(0x620be1c7cee91a4828,24,55),(0x188f5719f83460da87c,25,55),(0x3379cfbaea188dd4fe,26,45),(0x7c771773cd41e67980,26,55),(0x30886006158e1b2318,29,29),(0x1ebd2a31b04246904,29,40),(0x27b10d91033806f3f8,29,44),(0x259b3d4b07b06a6052,29,45),(0xa900e57978724a8ce4,29,47),(0x1c0296e396639310c18,29,48),(0x3cf829c4029c01c8c4,29,53),(0x1db3a852ef99b5e3ee4,29,54),(0x492aa0fef6c1dc7b2c,31,48),(0x17955f5955ac508b3a0,32,36),(0x64a1d37c7525510432,32,45),(0x78ecca2bd842774540,33,55),(0x16a883b108b8b36dc,34,38),(0x34b51a8871de213e7d0,34,51),(0x7ffbe0294673d56fbc,35,38),(0x1ebd7db5a30ba72728,35,46),(0x34600feac2095c8d444,35,50),(0xaf7d89a15b310be444,36,38),(0x2d6b8dbba6d6d193a04,36,49),(0xf912db0beb2a36ec4c,36,51),(0xa4e1564efab23d14,38,40),(0x5ed44519f828256d6,39,43),(0x22ddf5b56e8a677d3a,39,46),(0x2ce4d150fb9f7dd7e,39,51),(0x18b0d2aa89f92153da,39,54),(0x373c78f5ae7d528808,40,43),(0x20229c263ee4e7b742,40,47),(0x5d6b25afefe557012,42,55),(0x50be65d03518adbafa,43,43),(0x79151264834620e8938,43,44),(0x2fa6694726be92c2710,43,45),(0x4ef39a06950a19a9632,43,53),(0x2b1575b88deb5b2a5ce,43,54),(0x49b641dfaccc3020dd,44,45),(0xe43b7bc82ad80265ae,44,51),(0x1349c4813e576152afa,44,54),(0x785ffd16e80abc7544,44,55),(0x2b17602421d16338b5e,45,45),(0x4e8e128bdf4dd5030ac,45,47),(0x19a30649d2d2d9a9007,45,49),(0x1169703f516cba07fc4,46,50),(0x131d2870aad76513f00,46,53),(0x214029841cf30259882,47,47),(0x3a02602c9a2d2135dc,47,50),(0x1f5c91df1c4b320641a,47,52),(0x10eb17a53da4fb64be0,47,55),(0x565c051a0d256fa2f1c,48,48),(0x1ebdf3a3b51b0cf0122,48,51),(0x52df9c7073b2cc4be6,48,53),(0x5d22ddf28144c2cded2,48,54),(0x5766057a46d119786d6,49,54),(0x18565c7ed86717a52b2,50,52),(0x3186288e90bbad6f32,50,55),(0xcff8a87de571a3b60,52,53)]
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
theorem conclusion : AffineWireTree.Solves t2999 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2999

namespace W113Vega13.C00.N3000
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3000.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x11ce8aa54022b1c2be644f6,0x1210010000111,[.raw 2 0x1df7fd5 8 0x135020137020304]⟩,⟨2,0x4efed36edef71dab5a84ba,0x1110010000112,[.raw 2 0x15f7fd7 12 0x1350201370134012f020308]⟩,⟨2,0x14907c9b81ce24c29e1cf74,0x1001010200110,[.raw 2 0x1f77fd7 21 0x130020534052b01281e2428230621021d041c2311]⟩,⟨2,0xa96c5bc7fa065b4320abb0,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x49d23620ea7dd849473b30,0x100100121100,[.raw 2 0x37df75f 8 0x12b020133020a04]⟩,⟨2,0x91e8fa8d9228491dc20898,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x12f020136020604]⟩,⟨2,0x356ba80a7d4b2cc15d6e66,0x1001010111002,[.raw 2 0x1f7757f 12 0x12f02030401370135013406]⟩,⟨2,0x2f50a93ca7324dd5c164f4,0x201101111000,[.raw 2 0x3f5d57f 8 0x137020304013502]⟩,⟨2,0xd59043bc320f8efc1fb84,0x110210001110,[.raw 2 0x35f7f57 25 0x136020a370f3405330a320f2f052d052c021d0612020e1915]⟩,⟨2,0xbeaed0eed21f0f9532366,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,0x593d1c45768b947cde3ea,0x102101110000,[.raw 2 0x37dd5ff 8 0x137020131020304]⟩,⟨2,0xc84583ef310cea5cdb1c2,0x110101000112,[.raw 2 0x35ddfd7 12 0x1370135013406012f020304]⟩,⟨2,0x7d055c0641b0e40726238,0x1001201110001,[.raw 2 0x1f7d5fd 25 0xa370f3405330a320f2f052d052c021d0612020e1915013602]⟩,⟨2,0x2a6ffba111448f1a37fd44,0x110101021110,[.raw 2 0x35ddf57 23 0xa360533052d052c02210420021d020e0a030f13012f02]⟩,⟨2,0x983646279f0b8ac157a0c,0x1011011020011,[.raw 2 0x1d75ff5 8 0x133020a04012b02]⟩,⟨2,0x2218d3899193c9ab3262c0,0x110101211001,[.raw 2 0x35ddd7d 21 0x534052b01281e2428230621021d041c2311013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3000.length) := [(0x2a9ed749e50f5394c123720,3,13),(0x56d4f615bf3002db628248,3,15),(0x9a872d22d5bb442019ca0,3,18),(0x12817ea2a0f9e72bd245990,3,19),(0x1c316719647bc49dead5d2c,3,26),(0x2ce512dc2a91f46aeddffc,3,38),(0x762a7135b167b0bfac1ad6,3,40),(0xa17df22a9b52b2db23a754,9,40),(0x108cc07b5e1458ca81c476,14,39),(0xc2eb99c2cc6349ebe958e8,14,53),(0x1266a8e51e6bb6f1eda925a,15,44),(0xb33718901497f47ba4588,16,47),(0x17f5fc1aeeb172d9172fd0,18,51),(0xa498d1922aafc65b0bfe6c,20,47),(0x402a76ca85e6aa5cd410c4,20,52),(0x2327d6b5be85b3b571de1c,21,54),(0x526e82a49efaab38a74b66,22,45),(0x1777da746aafcdd8dd1820a,22,47),(0x4ce5bab1244f523a8b42b88,22,54),(0x420ed219dd6b3ec162e19a0,24,36),(0x2d5eefe9f564a29c399b7d4,24,45),(0x20c12199a3d7c86f1a84a34,24,54),(0x1189650f38cd999b07c0476,25,45),(0x9cbac2d0ace399103b1fd0,25,47),(0x2c1480555ef5699ea871776,25,49),(0x12974fe3e41c532ae7bc4c4,25,52),(0x12ee67225fe8ce326c9fdc2,26,44),(0x24e11fa9bdfb1b672a76df6,26,45),(0x18060b14d66fed9e4134d04,27,45),(0x4aa66eb5d1d938bb94bf7e,27,52),(0x28a7b1825220958d760de70,27,54),(0x2576cb522b288c6619eaba,28,54),(0x4d4b9035802806166e1db0,29,29),(0x1f434b25b03595594fed84,29,32),(0x19f7ef19bc1c3179b943ce0,29,35),(0x79d77efa361ddb63dbf70,29,40),(0x1269666d6eb46186fcf66c4,29,55),(0x6d94eb288f836263e366a8,30,49),(0x15fbcc74dd45377628215c,31,49),(0x399c73af4264ce764c7f2c,31,50),(0x9c0c5639732e246858c954,31,52),(0x1cb211684cadf94b5dca6d6,31,53),(0x4f6ad3ee9206f41d181d6c,32,32),(0x46c3f8d9112fae51b0524,32,40),(0x214f78fa4db36da054b3fa,32,50),(0x5d0f28dbf2b433b5750264,34,38),(0x31b2edeb66eef8b85c4b8e,35,38),(0x50b14fcdf467263c3501e6,36,38),(0x6c6548050aec890c10f8294,36,51),(0x18c9c997aa22599d294f2,38,40),(0xdd2cc2c08bd107c38a718,38,44),(0x17162657525a49dd5514ea,38,52),(0x6be827e137752efa42a80,38,53),(0x2406fb734138b912538084,39,45),(0x2dc1765735136826b90aa3,39,46),(0x6cad6a5363c4aa7ba7c35,39,51),(0x9b92d4d6409e281c939a2,39,52),(0x6fcbe70a2679944b1921,39,55),(0x9ef977b63bec86735c033,40,43),(0x50fc136664141fac4c93c4,40,46),(0xb961aec7d27a870e0599f6,40,47),(0x6a5f31f754ff199620c7fd,40,52),(0x148daa59ea89a9ec9d32ac,40,55),(0x17401ee3ee7176045bc44c,42,54),(0x2420fe83da9ad95c31a8ec8,43,53),(0x190bd1c4b692be385b357e0,44,46),(0x609873368a882b5629a8f01,44,53),(0x14c03602eb45eb17743c3d3,45,48),(0x8bbb315108c4351d914743,45,55),(0x3bb5432081b69b6944ebbce,46,50),(0x67dda83ce629dc3cb63ed0,46,53),(0x1c37fbeaea1d668087ec99,50,52),(0xce155ed69d1d01d77f33b9,51,51),(0x486e343cb44d2d5866650d,51,52),(0xbc66f72b4e60dc5889a4269,51,53),(0x320a34a2dc2b742edcb4f10,53,53)]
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
theorem conclusion : AffineWireTree.Solves t3000 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3000

namespace W113Vega13.C00.N3003
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3003
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3003.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x558ed5ae6892bd690e8,0x1001010200110,[.raw 2 0x1f77fd7 21 0x130020534052b01281e2428230621021d041c2311]⟩,⟨2,0x55c9d69f725c655893e,0x1001010110002,[.raw 2 0x1f775ff 8 0x12f020134020b04]⟩,⟨2,0x25b8c23630e8a7cff8e,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x207be21d9c347342ae2,0x2010110101100,[.raw 2 0x3dd775f 8 0x132020304013802]⟩,⟨2,0x1eb82e14baf815be6ae,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x3de3ccc2b153325034c,0x2101001010011,[.raw 2 0x377ddf5 8 0x138020132020304]⟩,⟨2,0x1d23f8f809befa65622,0x110101001112,[.raw 2 0x35ddf57 8 0x134020b04012f02]⟩,⟨2,0x328fc9719da4cb0d42,0x1011011000211,[.raw 2 0x1d75ff5 24 0x1936643464337d31192e012704261e151e0e02ac13012b02]⟩,⟨2,0x512bc8c7249d5866b8,0x1011011020011,[.raw 2 0x1d75ff5 8 0x133020a04012b02]⟩,⟨2,0xd00b14216795160e82,0x100100121100,[.raw 2 0x37df75f 8 0x12b020133020a04]⟩,⟨2,0x719d3c1e4094609102,0x110101201110,[.raw 2 0x35ddf57 28 0xf384634232b03276e2302210e200e1e0e1d08130e10019117012f02]⟩,⟨2,0x8949512928f298db50,0x110101211001,[.raw 2 0x35ddd7d 21 0x534052b01281e2428230621021d041c2311013002]⟩,⟨2,0x3119b2e417a33bbf2b6,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012b020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3003.length) := [(0x9b35f90e97e88a6e760,3,14),(0x22cd43704e9ae92fa46,3,38),(0x2ffa116910724241fb4,3,39),(0x12f6c764a6195f8a844c,3,50),(0x232beabdf8e32353db8e,3,53),(0x2db4ba8c608cc8ddd306,3,56),(0x120c750c760463a4a95c,7,18),(0x2abbd092fadc8bfd92e,7,39),(0x21e3f41a2ec16aa9face,7,54),(0x2c28ad73f124e8d4f98,9,40),(0x1fce8974e4690d3ede,13,39),(0x932aba5c940527bb9dc,13,54),(0x1b9144d5dad75a474a4,13,55),(0x948b099e030861d31d8,14,36),(0x93003b51fc6d9416f2,15,55),(0x59a303cd055a87dad7c,18,51),(0x640121d27ed085117b4,18,55),(0x43e3d75245a4ac3e89a,20,55),(0x3b1fb33c9e61cf49b50,24,29),(0x1de53fa817cdd5c07a60,24,34),(0x33aef3bda2c699436,24,40),(0x678921353398c838e60,24,45),(0x798f25ac0e614428db4,24,52),(0xfe1d4841f79721a8c0e,24,55),(0x2fe1a9c2266eb7d7c2a,26,55),(0x263b3884fc81e05e8d0,27,36),(0x21219046de9db514e2,28,40),(0x85911e91d8d62f34e6,29,39),(0x364ee552098e6e76a8,29,40),(0x5b8d43401fe88d7abe6,29,48),(0x709f7ed3937b535ebc2,29,49),(0x5bf7928484c85c5c36e,29,52),(0x2dfa941d4fd72c94f2,29,55),(0x16979bbf7880e090b4,31,31),(0x3829988129d1e858bd8,31,53),(0x8460cef037034958ce,32,40),(0x46ad94112c4d9f6bf3c,32,44),(0x3607d8d4a7ad5239714,32,50),(0x1a76c9f0b05921c8f7a,33,55),(0xe7e77ad7197fc4672f8,34,47),(0x2597fa1efa5766230bc,34,51),(0x26276384ec0a5e6ea7a,35,50),(0x1d12117d2df7f9f7c2c2,35,53),(0x322b905251689a39d98,35,56),(0x23f869c8570d2d6e9e4,36,38),(0x21d25cecd2716d515574,36,43),(0x1a02f0c3cf239ef0843c,36,46),(0x25b08a6d88c446861eea,36,49),(0x7d450377f704422ccec,36,54),(0x1688aa171bc046d1c4f,38,43),(0x723e4f58e7551a29d1,38,45),(0x8b1ac72540b65f0af8,39,43),(0x75edf8884a38f33088,39,46),(0xf1caa363bdeb65d3a9,39,47),(0x18f6e8136600b072d6d,39,48),(0x140a79c7710f026593c,39,51),(0x661322a1871a2715da,40,43),(0xdbbe755d4f4609c619,40,47),(0x6eedcda1689c6fb6a9,40,49),(0x587dec6c69d5e8057b,40,52),(0x1be36225dc9b9255a5,41,48),(0x1c89a54a19a1c159e446,43,44),(0xbf71970bdbb48d9b086,43,45),(0x5ad9ade667eee00ef0b,43,51),(0x1ffcda9b044126652a95,43,56),(0x15863f85611831d8bb1,44,55),(0x3106317a6637d5e4605,45,47),(0x43a0421340ec1968f1d,45,48),(0x771465862a191ff37ee,45,49),(0x15497976283f7df5dda8,45,54),(0x141e04bcb1d749a8ee2a,46,53),(0xd483a3bfbc6433f5cb6,46,56),(0x20745244a59e9daf9bd4,47,47),(0x15d213253762e8ca204f,48,48),(0x43bcad1eaaa6702bdd5,48,56),(0x13081fe506336f31e47b,49,55),(0x16352bd8a0f05dd1d6,50,52),(0xa7ae5009f92a671253,55,55),(0x1ef3199511bbd1b0c7c3,56,56)]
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
theorem conclusion : AffineWireTree.Solves t3003 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3003

namespace W113Vega13.C00.N3004
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3004
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3004.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x19bdbb35eec36aa4cd5e4,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x1a656b62042fae53f3340,0x1001010200110,[.raw 2 0x1f77fd7 21 0x130020534052b01281e2428230621021d041c2311]⟩,⟨2,0x198c99c5c0dc1233697ac,0x10110201100,[.raw 2 0x3dd7f5f 23 0x138020535052e0a2d0a23021d021a021304120a0b1413]⟩,⟨2,0x11c3d6280d0292e1583c,0x1001010201110,[.raw 2 0x1f77f57 43 0x13002030402f73805bc3602c53502c52e02f72b022a072915280bdc2407b62301822002e81d461c0af81b]⟩,⟨2,0x14620e5f8e0812211ede0,0x1001010110002,[.raw 2 0x1f775ff 8 0x12f020134020b04]⟩,⟨2,0x26732b8458de4e71f5ec,0x100100121100,[.raw 2 0x37df75f 23 0x12b020a38373705360a33052d0226161d1219040d4113]⟩,⟨2,0x468eba68588ae622ee78,0x100100111200,[.raw 2 0x37df57f 24 0x12b020a380536373437333731052d022612151a0e01a513]⟩,⟨2,0x2949bf88af9216a02248,0x1101021010011,[.raw 2 0x177ddf5 8 0x133020b04013802]⟩,⟨2,0x37db6b42fe4e3f3eb17c,0x110101001112,[.raw 2 0x35ddf57 8 0x134020b04012f02]⟩,⟨2,0x413d6d79bdd17631df10,0x110110201100,[.raw 2 0x35d7f5f 25 0x138020b0405370a3605340a2d0a23021d021a021904131e13]⟩,⟨2,0x2e86bec8f5c503c17514,0x110120101100,[.raw 2 0x35df75f 8 0x138020b04013302]⟩,⟨2,0x21e26f3b2b5703ae2638,0x1011011020011,[.raw 2 0x1d75ff5 23 0xa38373705360a33052d0226161d1219040d4113012b02]⟩,⟨2,0x91f13389272c333ad3d0,0x110110201110,[.raw 2 0x35d7f57 25 0x5380530052b0a22021f021e021d0210020d0a030f15013602]⟩,⟨2,0x38ef3960e74219f6dec0,0x100100211100,[.raw 2 0x37dfd5f 38 0x12b0202933804bf3701e1361934322d0d2a0f28162704d82301e61d01f0190a16141507b61b]⟩,⟨2,0xa8ca3e9567c1869884c8,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,0xaab93104558ef551a158,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012b020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3004.length) := [(0x48f5c1cd793995ac19e98,3,24),(0x55049a18602ac822decc,3,38),(0xf7e13b7711d95f0c88d0,3,39),(0xe7d14dc81b24115082a8,3,41),(0x1449bcd8149e9f3b6e64c,9,40),(0xa0669e13d63254c308,13,39),(0xb98a8b5481236e39be6c,13,43),(0x31f26aca1b86e188b3fdc,13,55),(0x158ad00687626805c9b8,14,18),(0x62d221d981faf0806a68,14,31),(0x5fedc0b9e8a5023c810f8,14,36),(0x23b246540262cd380480,14,39),(0x1b75c330ab033e8674ac,14,40),(0x3509cbbe4cc143c1b2cb0,15,55),(0xbf4f71251de9abb604b0,16,29),(0x37b0ed4df0bcf8b98db98,16,43),(0xf69f23e8877fa2024ff8,17,43),(0xf66fdf28cda64374db0c,17,55),(0x7525375063d55a7300720,18,43),(0x56672b3eba836d94c668,18,46),(0x55973cbf730127693ec18,18,51),(0x10d53c16a2e35ff69c044,18,53),(0x108c7a0ef786e86ca85b8,19,48),(0x5f994ee64b7dcca7ddc0,20,29),(0x3c85f9a967f4c3ee6f80,22,36),(0x231a9510cec163c94c68,22,47),(0x438d02f8fb08b01f1438,22,48),(0x162f8178964b0deb09640,23,54),(0x2b169e3577741e2a90418,24,29),(0x6e041b5de6d5f05073468,24,34),(0x16df4f57d7c9c4bb03840,24,43),(0x6db639c02c4105ea8a61c,24,45),(0x5a63462380bcc7b042eb4,24,55),(0x3409e33e4600daa45724,24,56),(0x4b8bf8cf27960916782a4,25,48),(0x2d6d7d43dce0fb1f1d748,26,55),(0x548df825e7ad766b51f0,28,36),(0x289cda999301fc3156a1c,28,51),(0xce5b3b2f30875224d990,29,29),(0x120fd5361f666e516154,29,39),(0x15021643068b1ef8e24,29,40),(0x13852c54244fa6b697b00,30,53),(0x4b4557ccb2952fd443c,31,39),(0x9ccca0575a66483b0aa0,31,52),(0x2ea40a23fed74d2e3c1d4,31,54),(0x548e35a349dbd3c8fec18,31,55),(0x905c73cd274ca0ce06958,32,36),(0x1149e684e15e89aa67e0,35,40),(0x81dc25eb4d7f4566955a0,35,51),(0x12e8cfb347c0aa71bf0,38,39),(0x230f4c3763ffaa1f3ce,38,40),(0xca7236adcd2a6ce0ce0c,38,43),(0x63cf19682fffdfd21dce,38,45),(0x2e84c10b6a46d729db66,38,55),(0x3851b6775b576c3c5178,38,56),(0x91b9b5a7953562416d,39,39),(0x1a90d4a1cf4043a166c4,39,43),(0x3e47476b558feaeca6f0,39,46),(0x3fb210a08df17ac2f154,39,51),(0x239e42ec6e750668a2d8,39,55),(0x1be75f464070f393f51,40,40),(0x4b97ab46d4a74fa758a,40,47),(0xd936c5a8a05ccfcf0e4,40,49),(0x7cbc653f97e6b3fe17ac,40,54),(0x8afd5424a7a13852ad50,40,56),(0x556a3d8a791ed7a0504,41,55),(0x124f0ff09ad62f5428a4,42,48),(0x97bd8daae5c41631b5a2,43,44),(0xe5ac48bbd36f6dbfcb78,43,55),(0x2abd7a85ee76881b26e3a,45,51),(0xc0553b88ae95f01d63d4,46,54),(0x59d8cabb88406a40d995,47,47),(0x5fbe617e0faab992bf2e9,48,48),(0xa4bbf69d3693c18af86a,50,56),(0x8620834b78922de4c8f4,54,54),(0x85bd839f9d9f06365ef76,56,56)]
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
theorem conclusion : AffineWireTree.Solves t3004 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3004

namespace W113Vega13.C00.N3007
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3007
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3007.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x1c20e10d479a5b42170462,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x1370131012c06012e020304]⟩,⟨2,0x951b634303b606fe4afe,0x1101110200,[.raw 2 0x3f5d5ff 14 0x138013701340209080135020304]⟩,⟨2,0x22d5b451cf3308403cbf1a,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x354b3b87553ccdee6e4204,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c020539053805370530052f0a2e061d040d28030f13]⟩,⟨2,0x158f3026125dcdaf996302,0x1001010200110,[.raw 2 0x1f77fd7 21 0x130020534052b01281e2428230621021d041c2311]⟩,⟨2,0x2f15532e2eacca2692304c,0x1001010201110,[.raw 2 0x1f77f57 38 0x130020304643902de364b3501fa2e642b012a0e2805ee2402ac2302de22642001b41d05bc19]⟩,⟨2,0x3edabaf291f99b842e3d5e,0x10110201100,[.raw 2 0x3dd7f5f 23 0x139020535052e0a2d0a23021d021a021304120a0b1413]⟩,⟨2,0x1a60096ceaf4d9e38b2c92,0x10120101100,[.raw 2 0x3ddf75f 8 0x139020133020b04]⟩,⟨2,0xb98ba7379d200a1a38db4,0x1101111002,[.raw 2 0x3f5d57f 12 0x1370134012f020308013502]⟩,⟨2,0x1d820210d3f0be44a27a96,0x1121110000,[.raw 2 0x3f5d5ff 12 0x13901370133060135020304]⟩,⟨2,0x29f772bb44cc986639e84c,0x1001010110200,[.raw 2 0x1f775ff 10 0x1380209040134020b04]⟩,⟨2,0x44d65fec7a0093242bf540,0x100100111200,[.raw 2 0x37df57f 24 0x12b020a390536373437333731052d022612151a0e01a513]⟩,⟨2,0x59d172b5fedeea1449868c,0x100100121100,[.raw 2 0x37df75f 25 0x12b020f3905360a340a33052d052c021d021802160e0d1e15]⟩,⟨2,0x54783a7d6859244f84c5a6,0x1101021010011,[.raw 2 0x177ddf5 8 0x133020b04013902]⟩,⟨2,0x4ed7bfab429ffb13c01714,0x1110010001211,[.raw 2 0x15f7f75 14 0x135020304013801370134020908]⟩,⟨2,0x4f94aa331f1ade131beb34,0x1210010000111,[.raw 2 0x1df7fd5 8 0x135020137020304]⟩,⟨2,0x187bd5bcb41585ec992caa,0x1110010000112,[.raw 2 0x15f7fd7 12 0x1350201370134012f020308]⟩,⟨2,0x1cb14daf87d8a5eb3c0ee4,0x1012010000111,[.raw 2 0x1df7fd5 8 0x131020137020304]⟩,⟨2,0x469bda82df90701282118,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x133020139020b04]⟩,⟨2,0x54344a93c33afc29edcdd2,0x1001010110002,[.raw 2 0x1f775ff 8 0x12f020134020b04]⟩,⟨2,0x9d5172d98a6ed419dd848,0x1001010111002,[.raw 2 0x1f7757f 12 0x12f02030401370135013406]⟩,⟨2,0x453a572e9f48c74299d3c8,0x1010010200110,[.raw 2 0x1df7fd7 29 0x1390135012d06053705360530052f052b041f021d021c021214030f15]⟩,⟨2,0x383d143e736fc39183a694,0x110101210001,[.raw 2 0x35dddfd 38 0x643902de364b3501fa2e642b012a0e2805ee2402ac2302de22642001b41d05bc190130020304]⟩,⟨2,0x460f6d6a28d7d042db5de,0x110101000112,[.raw 2 0x35ddfd7 12 0x1370135013406012f020304]⟩,⟨2,0xcd0f33a8b313dc809f54c,0x110110200110,[.raw 2 0x35d7fd7 25 0x539053805370530052e0a22021f041d04100f130136020304]⟩,⟨2,0x1160af2d37324be71d089a,0x110101200110,[.raw 2 0x35ddfd7 38 0x19397d377d3501af346432642e7d2d01af2b012a092701962402ac23461d02de1b012f020304]⟩,⟨2,0xcef470556124c7ff39194,0x111011020011,[.raw 2 0x3575ff5 23 0x539053805370530052f0a2e061d040d28030f13012c02]⟩,⟨2,0x5d55ef181be1fb504d810,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,0xffca6c165ffedd02f9502,0x111101020011,[.raw 2 0x355dff5 24 0x12a01290128012701261421461d141a01af110138020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3007.length) := [(0x20a30b40086639d3e1e8,3,38),(0x3966dccd9997820045bac0,3,39),(0x5667c191307e6ffb077b2a,3,40),(0x4d116d34119135f5a2d348,14,36),(0x6b4d5e0551bb8c0afc20,14,39),(0x1117f72a3b38afd8f0fa50,16,48),(0x114a532248ad1ed188d1846,16,49),(0xdb20628c9b54d94dcddb4,17,18),(0x30827b30f4d779da8a4fb0,17,36),(0x12a7b52ae8f4da0ab8a22be,17,43),(0x2f5316dcbd0129ab19a9c,17,44),(0x1d9921cbd825bc74ab2e44,18,31),(0x128dd396a35bf555cc54d8c,18,43),(0x17702c8cafb707a28e63062,18,51),(0x26312275e1fba4beb5cb9e,18,56),(0x7872d18c7ecbdea51a366a,19,51),(0xab542aee016a45db9e052a,19,56),(0x157998c606ae1c66d3fc442,20,48),(0xc5fd9053386841ec60525e,20,57),(0x108b92aa9160fa4de7c50d0,21,36),(0xf6022d6c6fb8419932973c,22,47),(0x20cda63e6b31ec48db9436,22,48),(0xb0c2406340014fde3e0ec8,22,51),(0x3cb7f4ab72ab68d46afcb2,24,44),(0x19e29755c5b4df785e4f852,24,45),(0x398ab35b54e52458fc1dd4,24,52),(0x5361a8b47c991640e351c4,24,57),(0xd8988998dda479e6c50c8,25,29),(0xec9907b210999d681e4bd8,25,45),(0x10eb45fd82e87dc51ade1e0,26,36),(0x1a7da82e597f01fa037076,26,45),(0x270fa09cbaf96989e12682,26,53),(0xa96d8d4931af4f3f496ad0,27,45),(0x30ec1d542ada7c4c844868,28,29),(0x67f2b18b43c7bf80a2758c,29,29),(0x5772024564079b58bb9ea8,29,30),(0x3ee3d5d26271482017c0bc,29,32),(0x580cfbe1c2e00eee29b22,29,40),(0x1d9cd8f5fcae59f630fc6,29,41),(0x2fceb178deb9ed8aba6c68,29,55),(0x9782caa462e5be8b6733bc,29,57),(0xa5641eccb331835b02c20,31,40),(0x8bc19fd6130f39c4f9b94a,31,52),(0x1e43b26e303dcd90dd66e82,31,53),(0x7fbf53a6f93696caf71e06,31,54),(0x393d1f8c4b15f268e8cd02,32,55),(0x12a90aed64cf5e82486e224,33,36),(0x56f4ebd74693edce883b64,33,44),(0xdb2706efd24be7e47fa24,39,43),(0x175979a4ef60cbab777c0b,39,46),(0x204a125055fc4b83dfd20,39,48),(0x1be391916e2f849ebda47e,39,51),(0x344949dc37a4dcec222b32,39,52),(0x2ec79a08689eef368e74,39,54),(0x1f92d8cf2bf5b47b0c7000,39,55),(0x41f4619986345ea8cf7919,40,47),(0x2de63905bed91d3336e779,40,52),(0x84acd155db1f91a42a48e,40,54),(0x1e25c7e2f436f31cdc7ed5,40,55),(0xfa639f27a2ee48bb9e1cd,40,57),(0x1bcbcec3a10a41fd68e2,42,56),(0x214f1f8ecb3025be5c9219e,43,44),(0x3e49e9b43bbda01cd1366cf,57,57)]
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
theorem conclusion : AffineWireTree.Solves t3007 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3007

namespace W113Vega13.C00.N3008
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3008
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3008.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1ff772d52872cc85265f6,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0xc3555bf0d5480a8f2d9c,0x1001010210001,[.raw 2 0x1f77dfd 28 0x12f020f394634232b03276e2302210e200e1e0e1d08130e10019117]⟩,⟨2,0x2f1da88424e6f175012d4,0x1001010110002,[.raw 2 0x1f775ff 8 0x12f020134020b04]⟩,⟨2,0xf513f5333683529fd4a2,0x1001010111002,[.raw 2 0x1f7757f 12 0x12f02030401370135013406]⟩,⟨2,0x2d9f4dac1678a8c57c8f8,0x1001010200110,[.raw 2 0x1f77fd7 21 0x130020534052b01281e2428230621021d041c2311]⟩,⟨2,0x87038fc9939e96a874fe,0x1001010121001,[.raw 2 0x1f7777d 29 0x12f0203040539233805350a34052b012702210220021f101d1e031917]⟩,⟨2,0x32ca54426feaf369018b0,0x100100121100,[.raw 2 0x37df75f 8 0x12b020133020a04]⟩,⟨2,0x307076a505330ceea2cde,0x2101001010011,[.raw 2 0x377ddf5 8 0x139020132020304]⟩,⟨2,0x1324b51fa1a4f54aed0ca,0x2101001011011,[.raw 2 0x377dd75 8 0x139020304013202]⟩,⟨2,0x233c3ccc86b7ec659d834,0x1210010000111,[.raw 2 0x1df7fd5 8 0x135020137020304]⟩,⟨2,0x9fafa74eb2665b48a1c0,0x1110010000211,[.raw 2 0x15f7ff5 14 0x13502013801370134020902030a]⟩,⟨2,0x3ffa62043e8a3094408c,0x1110010001211,[.raw 2 0x15f7f75 14 0x135020304013801370134020908]⟩,⟨2,0x21e576d18f48056e6f960,0x1110010000112,[.raw 2 0x15f7fd7 12 0x1350201370134012f020308]⟩,⟨2,0x105fca145a256f12f1f96,0x2010110100100,[.raw 2 0x3dd77df 8 0x132020139020304]⟩,⟨2,0x135c27385c82ee2a7d66,0x2010110101100,[.raw 2 0x3dd775f 8 0x132020304013902]⟩,⟨2,0x6f8da4a6ceb93049d698,0x110101210001,[.raw 2 0x35dddfd 35 0x5383c36053514341e323c2e322b0428019624782332220c202e1d01a01b0130020304]⟩,⟨2,0xa3dacdb207f111d36bbc,0x110101211001,[.raw 2 0x35ddd7d 21 0x534052b01281e2428230621021d041c2311013002]⟩,⟨2,0x5a548a1fb056db181358,0x1011011000211,[.raw 2 0x1d75ff5 24 0x1936643464337d31192e012704261e151e0e02ac13012b02]⟩,⟨2,0x22edcea45417501f4e8,0x1101111200,[.raw 2 0x3f5d57f 14 0x13801370134020902030a013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3008.length) := [(0xc3272da5e429ec939d674,3,18),(0x337ccb11a9ce0950ee422,3,39),(0x48d823a4a0b817e1ee36e,3,40),(0x3bf71b34bc3b7e5f0f228,13,52),(0x84931ded30a906decf594,13,54),(0x6813e0ca07df8a7c8510,14,31),(0x49a005cb13ab02c1c4e04,14,36),(0x3c6243d33e3c998fa83c8,16,24),(0x70471688dc06d2f5ffb02,16,49),(0x64546137f05403c46320,16,52),(0x1b5816fff500b3c79c806,17,43),(0x591032f337b04189c390,18,31),(0x12a0609502f59b23bd3bc,18,45),(0x51b1b5fa1420c6ad62258,18,51),(0xacbdaf099cbbe38362d1c,18,56),(0xbb4772e05f15c373d58c,20,20),(0x78732e086f0cee3dc25c8,20,47),(0x7027b8b40c73b57e0ab0,20,48),(0x42e730437677ffeafdc70,22,36),(0x354367b886791efd5963c,22,51),(0x29d36b49f8f81298e7dd0,22,56),(0x70298a0a364ff0615a6e4,24,34),(0x21fbc7c29fb0cd5819de8,24,36),(0x494bc792e5cb41cd800fc,24,45),(0x50f1a50bb406030fa1206,24,50),(0xc0ad0bca14f71081d56e2,24,52),(0x4018f28dd8046ef14f1a,25,39),(0x72560005768f0d053972a,25,48),(0x11fdaf8e0d5e62a7a7e96,25,54),(0x2de7b0a27e369c9a8c24,27,29),(0x6191918e5853cf171518,27,36),(0x17c498bb31f1bd145eb30,28,29),(0x800a74a537547131ca30,29,32),(0x8a11952c52fed81eac32,29,39),(0xbb3fa1eec0803749c7d6,29,40),(0x3e656da502fad1710a96,29,42),(0x9d7ca42038c524a6e0b8,29,46),(0x8e7505f7529446008ede,29,50),(0x59c566f342f19e06b238e,29,52),(0x4b4a3b505eb3e294a32e6,29,55),(0x6c148b49bb48455e404a,30,49),(0x261c53ca29c1762fcbcaa,30,52),(0x10b5e0281b4a70817ac44,30,54),(0x63e76a51db045a4279a2,31,39),(0x468103dbf18a2151fa52,31,40),(0x2fa042792c1092d135e36,31,52),(0xbab52058913e1fcd3e1a2,31,53),(0xbebcf165a733e048e0f34,31,57),(0xef5b55f52de3f86cc488,32,32),(0xbde5c03c0c9be629490,32,40),(0x6d4899f30ba80a52c9402,32,43),(0x3db0c5e705709aa1760a,35,39),(0x113a3a94b2edf3fdc15dc,35,40),(0x3e6a7752543b8e30ab84,38,43),(0x34a7aad0e6026c79c073,39,45),(0x65779bfcbdc6258cb2dd,39,46),(0xbb5e19f61a3d76bbc653,39,48),(0x6ce77b8366fc08784a74,39,55),(0x55bc44a3adec2aa459,40,40),(0x4bed1a892695a8bc98eb,40,46),(0x1f90610d83924c7877dc8,40,47),(0xf8445693d86a0fa47422,40,52),(0xa835fd2285a4fc8ca5b7,40,55),(0x70c6577275e5636dd499,40,56),(0xc02420726819c7871958,41,47),(0xb1c0e5ed396688e65762,41,52),(0x2475f4e35b193dd41687,42,56),(0x40d2105f008d0136cbba0,43,44),(0x1a0396f082a6970c6e58ae,43,57),(0x3b9d8340bdfc4184c253e,45,48),(0x2af9a0cd64002887e2279,51,54),(0x75526d06ffadfc1e55a5b,53,56),(0x1fad86e54e0969fba5c99a,57,57)]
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
theorem conclusion : AffineWireTree.Solves t3008 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3008

namespace W113Vega13.C00.N3009
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3009
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3009.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xf85563479ef02b8ac,0x100100121100,[.raw 2 0x37df75f 8 0x12b020133020a04]⟩,⟨2,0x220356776db4ac1ede,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x127d4f2ccc9aa66f96,0x1001010200110,[.raw 2 0x1f77fd7 21 0x130020534052b01281e2428230621021d041c2311]⟩,⟨2,0x8b976483cc94c6994,0x1001010201110,[.raw 2 0x1f77f57 33 0x1300203042d3605350f341932052f2d2e282b0328782464231e220a20241d7d1b]⟩,⟨2,0x1b03daa6a32c0dcc18,0x1001010110002,[.raw 2 0x1f775ff 23 0x12f020a380a350f34052d0a2b0220041f0212020e1e13]⟩,⟨2,0xf1f963376b1a8ccd8,0x1001010111002,[.raw 2 0x1f7757f 12 0x12f02030401370135013406]⟩,⟨2,0x1fb8df61b3adaf232,0x1001010211001,[.raw 2 0x1f77d7d 44 0x12f02030403c237039035058a3403a932323002f72e02f72d04f12b012a222704d82409b023028e1d09fb1b]⟩,⟨2,0xa89a9131abd556ffc,0x1110010000112,[.raw 2 0x15f7fd7 12 0x1350201370134012f020308]⟩,⟨2,0x125f0687c604ca5ee0,0x1010210100100,[.raw 2 0x1df77df 10 0x1320201380133012b06]⟩,⟨2,0xb21abdaa3b4a2aa7c,0x1001011020011,[.raw 2 0x1f75ff5 8 0x13302012b020a04]⟩,⟨2,0x13669238f82d580902,0x1210010000111,[.raw 2 0x1df7fd5 8 0x135020137020304]⟩,⟨2,0x8e37f4abfca58ee0,0x1210010001111,[.raw 2 0x1df7f55 8 0x135020304013702]⟩,⟨2,0xfba3c381e2995b22,0x110101001112,[.raw 2 0x35ddf57 23 0xa380a350f34052d0a2b0220041f0212020e1e13012f02]⟩,⟨2,0x46aefeb75bf941230,0x110101201110,[.raw 2 0x35ddf57 29 0x23380a352334232d232b012a0127322306210e200e1e0a107819012f02]⟩,⟨2,0x63fea0edc5a0ae8,0x1012010000111,[.raw 2 0x1df7fd5 8 0x131020137020304]⟩,⟨2,0x1049cc9da14587b49e,0x1011011000211,[.raw 2 0x1d75ff5 24 0x1936643464337d31192e012704261e151e0e02ac13012b02]⟩,⟨2,0x89049ab57fee16094,0x101201011011,[.raw 2 0x377dd75 10 0x1380133012b06013202]⟩,⟨2,0x8fc01a26a1e967d36,0x110101211001,[.raw 2 0x35ddd7d 21 0x534052b01281e2428230621021d041c2311013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3009.length) := [(0xb3a769c67d98772cb0,3,13),(0x3a60de8fcb0512d2a0,3,16),(0xacfc2849d0e7ce7cf4,3,18),(0xafb1cd37a6d1debd0c,3,20),(0x46bc2da18c080a80,3,29),(0x146122dddb2470574,3,40),(0x857aac7efd2dd9048,3,44),(0xdd12be084607fae7c8,7,50),(0xd0e02a04e4b6cd6254,7,56),(0xaaa0e5122fb362c1a6,12,43),(0x1c495e09b95795cc42,13,43),(0x1774489d07537c68a4,13,44),(0xe65d2cf12ae93cea8,13,48),(0x56277a1650eaa4394c,13,54),(0x1804359b1101327be4,13,56),(0x2d8788ddafa0be5094,14,53),(0x1fbbe9a1892d76eae0,16,48),(0x1746e5c8ca60d70b4a,20,47),(0x70e4d4169ff9aee578,24,34),(0x3baf38bb8012fd298,24,35),(0x3f3a5c0e5285b5ca64,24,36),(0x11aa6939c50403784,24,40),(0x44d248a769f9231cc4,24,45),(0x2c87d11deb4c67c91c,24,56),(0x518dfbdefea17e95be,25,47),(0x29ddefb29da43624a,26,45),(0x11e150e2ef965ea4dc,29,35),(0x2c6aa4ad4ebe259fe,29,45),(0x27afc70745527f4210,29,55),(0x699c9228dd622ba38a,29,56),(0x1677d4613d032ba12,30,49),(0x59247672cd6f16fc8,32,55),(0x59d52b3ed51a8cfd42,34,51),(0xa1db34723d0263f52,35,40),(0xca4658d2ede156796,36,38),(0x17f4667833ec20f0052,36,49),(0xd9402a4e468fbc7d44,36,51),(0x13a8cf5f4fd35ed6d,38,50),(0x8b781c1c09b4ee4ae,39,46),(0x255959cd47d96f764,39,47),(0x276b8b99de3c70f13,39,48),(0x36af3df3ee5221086,39,49),(0xe87168e2cba63977,40,46),(0xbadf24912f51f8035,40,47),(0x36ee2160d41a63943,40,48),(0x65ffdf95941e2c519,40,52),(0x12e85a723795630a391,43,44),(0xbda2f0d3a3785b0626,43,45),(0x101a3416fa51d983500,43,53),(0x15cdb386830069c7b,43,56),(0x1300f5dfea5491e2a9,44,45),(0x3e0555cca681de3711,44,46),(0x45b1fc270e0e6c160a,45,45),(0x8f2d9c715c4233a9e6,45,51),(0x4c3ca99af6b0148bc3,45,52),(0xa260e4550f4eee800,45,54),(0x9307f214d5cccb97ad,46,50),(0x24d3aa7fa2d60ea9a2,46,54),(0xff7ee97b85cde99297,46,56),(0xe0058638681f26cba,47,50),(0xf26663dde47f8953bf,48,48),(0x11e04241cbba960f374,48,51),(0x81ce5f92555417e2f1,48,56),(0x5f2b7cb59b76c2d02,50,50),(0x1de19eb021e1a85baf,50,55),(0xa43a3f306cb11d90cc,51,52),(0x1b18f79d27068d2d7de,51,53),(0x4d0c800ddddeca4cb8,51,54),(0xb3dcfce3d8e76ee731,51,56),(0x347417f7d643c9f6e5,52,55),(0x498b2cd13cb0716825,53,53),(0x3468a3bd2edd8502cd,54,55),(0x4cb11dca58306bade6,55,55),(0x6097070a57c0789e54,55,56)]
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
theorem conclusion : AffineWireTree.Solves t3009 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3009

namespace W113Vega13.C00.N3011
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3011
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3011.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xdd51bbd2da988d09084,0x100100111200,[.raw 2 0x37df57f 33 0x12b021936193501fa3401c833029331192f322e322d012809264615640e05bc19]⟩,⟨2,0x77b3d2bf4951cba22c9e,0x100100121100,[.raw 2 0x37df75f 8 0x12b020133020a04]⟩,⟨2,0xaab2817e21345ce2b278,0x1001010200110,[.raw 2 0x1f77fd7 21 0x130020534052b01281e2428230621021d041c2311]⟩,⟨2,0xc5e350ca266d54492bae,0x1000210101100,[.raw 2 0x1ff775f 22 0x13602012a01290128012701261421461d141a01af11]⟩,⟨2,0xccb6768eb16f73b1edc2,0x1001010110002,[.raw 2 0x1f775ff 8 0x12f020134020b04]⟩,⟨2,0x14b1961fa2bd039c77806,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x13602012a02b62314200a1e481d0a1c141a0a160a13140d01cd15]⟩,⟨2,0x79a92d6c55094745ecfa,0x1102111000,[.raw 2 0x3f5f57f 8 0x13502012e020c04]⟩,⟨2,0x87f56e422ba0ba2a4b4,0x1101211000,[.raw 2 0x3f5dd7f 10 0x13502012e0222020c06]⟩,⟨2,0x15dc1fae6b2997dc5b2a,0x1001102111000,[.raw 2 0x1f5f57f 8 0x135020c04012e02]⟩,⟨2,0x491a8501d207a23a30ce,0x1110010200111,[.raw 2 0x15f7fd5 10 0x12e0222020c06013502]⟩,⟨2,0x1bce009259d3c7165f82,0x1100111200,[.raw 2 0x3f5f57f 12 0x1350131012b06012e020c04]⟩,⟨2,0x2c1902e191139439b64e,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013602]⟩,⟨2,0x142cf79e902d02509cfa,0x1012010000111,[.raw 2 0x1df7fd5 8 0x131020135020b04]⟩,⟨2,0x411833f73c74fd5bc302,0x1011011000211,[.raw 2 0x1d75ff5 33 0x1936193501fa3401c833029331192f322e322d012809264615640e05bc19012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3011.length) := [(0xf3f54c1be8ddc97f09a4,3,13),(0xde686bc746a11aaebe84,3,16),(0x33a23ef99dbe8d5e1c344,3,26),(0x214c82848f7c181143ea,3,38),(0x38f174ee3751618baee4,3,39),(0x5079f4b1ee4aa6db909a,3,40),(0x2c24af3e35336c8bbf4c,3,41),(0x13aa2ad623aa2455263d0,13,14),(0x27f099b073559ef4c5d8,13,16),(0x679ef9a39cd35c62b42c,13,18),(0x3498cc71295c29eaeac,14,14),(0x537b5a35759b6552c418,14,33),(0x89892065c3967ee66132,14,43),(0x6a05b09d9e3569733480,14,46),(0x9d3c7318f25050646ef2,15,43),(0x2c0163878a773327f72,16,46),(0x85805ca5da2aa47ec6cc,16,49),(0x241eca0ae62d55f753ac,16,51),(0x47b94177d3fe72014560,17,44),(0xe66215a6c740886781e,17,45),(0x172d3b95d75d7cc60a54,18,44),(0xf584d85f6d7e58b520ce,18,51),(0x1b58148d78a0e4e953cda,19,43),(0x114b2fbdb9862392f1ab0,19,49),(0xe9c06b3fd5e2df9fdc68,20,43),(0x8560685a06e0566d12a4,21,52),(0x102dd19aac1632f31698,22,22),(0xa7c7d4a738dacfd66330,22,26),(0x4c48a884f04396e692f4,22,29),(0x4a7a5a1715100d754dd8,22,33),(0x103cc2d78be1ceb6dcfbc,22,46),(0x611842dce1f873b837ba,22,47),(0x3a7c1ced6cd47d8ac594,23,52),(0x64d97243d5ebfa0fc44b8,24,35),(0x3a21426dbe7f0ebc3e3a,24,45),(0x969d29aacb6a899a96d4,25,45),(0x20aa1be1c1550ec67482,25,52),(0x10ddba968017f4e5a800,26,35),(0x18cc6dce2c40066c93b2,26,43),(0x5a7fe5e51938f1b33bb4,26,44),(0x11807267316e24f0dc3aa,26,45),(0x6dc163ac20afe49fca0,27,29),(0x723660b734b5cd9458d4,28,29),(0x2c7a2ded72b431c5ca0,28,47),(0x1020cb07121e5edd67ce,28,52),(0xc10994a610c04f00cbf4,29,29),(0x5ebd980550473bc61304,29,32),(0xe3b94602aa4c6e18241e,29,48),(0x15eadbc04c674aa0805da,29,53),(0x105f75a1951b7315f1a3a,30,49),(0xb860f65f1354ca4162a,32,40),(0x73fed0758fb80fada72c,33,33),(0x1c5abb3b6eb0e47405a4c,33,43),(0x4a4b24a75f587491a680,33,44),(0x7a7f5280937ece8bcb1e,35,38),(0x2edb0e161fc46d31a5b8,35,40),(0xc1f19c7beaef6ab8a322,35,41),(0x2492a52f62f06911a001,38,43),(0x1f529762de50d0127322,38,52),(0x35f78c6dd36294158f72,38,54),(0x886c737531f54ad9f39,39,45),(0x608479205257211ec93,39,46),(0xdb25c6f5a348d19e7b9,39,48),(0x14f09b0873ee80462e1d,39,51),(0x808c52e574b5b7f0048,39,53),(0x712ebfa7b7c942c2fc,40,40),(0x157613350d1cb76b0e2,40,44),(0x33cb627deccf51a1f19e,40,47),(0x1e1bb383f8b0db3cff0b,40,52),(0x5a5a36f003766a09e3c,40,53),(0x33228943b08afd4b2,40,54),(0x1697193d9a1ec11a032f,41,43),(0x43279698160daa4edd96,41,49),(0x2109c6985296e16ade26,41,53),(0x9126a3c95a702f4bda5,42,46),(0x10e2cc72f39608af91c2,42,53),(0x3c8ea6120e18d95f6224,45,51),(0x2147f7e85b99801f5133c,53,53)]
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
theorem conclusion : AffineWireTree.Solves t3011 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3011

namespace W113Vega13.C00.N3012
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3012
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3012.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xd56bedce08fb4e1914,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0xdc574fd23e1115554a,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020136020704]⟩,⟨2,0x2463f79baf82997602,0x100100111200,[.raw 2 0x37df57f 23 0x12b0205351e341e3305321e3101260a2308150e0e5513]⟩,⟨2,0x19605384b77439fafa8,0x1020110101100,[.raw 2 0x1fd775f 8 0x132020304013602]⟩,⟨2,0x12b14ba7b72a196190c,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013602]⟩,⟨2,0xc53d83902e74b8d04e,0x1001010200110,[.raw 2 0x1f77fd7 21 0x130020534052b01281e2428230621021d041c2311]⟩,⟨2,0x8bf272153118f608c,0x1001010100120,[.raw 2 0x1f777df 10 0x1300201360224020306]⟩,⟨2,0x1ef04f098c0eca2af36,0x1001010101120,[.raw 2 0x1f7775f 10 0x1300203040136022404]⟩,⟨2,0x13b8da088519d2298a4,0x1020110100100,[.raw 2 0x1fd77df 8 0x132020136020304]⟩,⟨2,0x139efeda3623ec93fa4,0x1001010110002,[.raw 2 0x1f775ff 8 0x12f020134020b04]⟩,⟨2,0xbd33c3ee6e233ef3de,0x121001010011,[.raw 2 0x377ddf5 8 0x136020132020304]⟩,⟨2,0x66880a5f1017c04958,0x1001010210001,[.raw 2 0x1f77dfd 31 0x12f0205361934052e052d0f2b01271e230420041e041d021302120610321b]⟩,⟨2,0x1c4907526744168d01a,0x1102111000,[.raw 2 0x3f5f57f 8 0x13502012e020c04]⟩,⟨2,0x12b82906ff96bb873ce,0x1101211000,[.raw 2 0x3f5dd7f 10 0x13502012e0222020c06]⟩,⟨2,0x164cc98b7de6e68e01e,0x1001102111000,[.raw 2 0x1f5f57f 8 0x135020c04012e02]⟩,⟨2,0x5d1ded7c07051522a0,0x1110010200111,[.raw 2 0x15f7fd5 10 0x12e0222020c06013502]⟩,⟨2,0x2f2e656922e89c0cc0,0x110101211001,[.raw 2 0x35ddd7d 21 0x534052b01281e2428230621021d041c2311013002]⟩,⟨2,0xea90073e4eeab41a0,0x110101010021,[.raw 2 0x35dddfd 10 0x1360224040130020304]⟩,⟨2,0x842f6f438e97311c3a,0x110101001112,[.raw 2 0x35ddf57 8 0x134020b04012f02]⟩,⟨2,0x8942c8c22774e6a5da,0x1011011020011,[.raw 2 0x1d75ff5 8 0x133020a04012b02]⟩,⟨2,0x99cedf000a845ca1f8,0x110101201110,[.raw 2 0x35ddf57 31 0x5361934052e052d0f2b01271e230420041e041d021302120610321b012f02]⟩,⟨2,0xf005fae40ede09a3cc,0x1011011000211,[.raw 2 0x1d75ff5 23 0x5351e341e3305321e3101260a2308150e0e5513012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3012.length) := [(0x11ace3e49854f8c4aec,3,15),(0xefa44144ec12b9911b8,3,16),(0x3a974cedfcb62269fdc,3,22),(0x4cb9487a7788a943608,3,26),(0x2e3c1ff2ead6d3d0c2,3,39),(0x310df43e56a18345d2,3,40),(0x8e290942c53fb9caf0,12,13),(0xebd56c7aa2364207a8,13,14),(0x3894c8fe4c75ff935c,14,43),(0xa983407a257d0a5534,14,44),(0x26ffeb296dcbb469f54,14,51),(0x1790534fd01682a4da4,15,43),(0x112f559055a91adb27e,15,44),(0x7dfc5a9f0221b0b188,16,22),(0x4b576bec9021a5c4cb4,16,43),(0x18d832838861aef2424,16,44),(0x27ef4a79a74428f320c,16,49),(0x2c7b7ef478faa15c866,17,44),(0x1e8410b95112a462768,18,44),(0x30e7cc9cc5f8127644c,18,46),(0x201d373219c4c04ccee,18,47),(0x35e3bc5158417a4ff2,18,50),(0x1d83cb7f11cd36f5694,18,51),(0xe91ff4d2195a051ee8,19,43),(0x69577c07ca5f89ebd0,19,47),(0x29992e9e02cfd1f7c00,20,35),(0x4579c632e06a8bd834,20,52),(0x48e1e6a87926d09acfc,22,36),(0x7bb83f4cfbfa392fb76,22,47),(0x3c7d18192f9d5e9432,22,48),(0x1cd8e5f04eb51be00688,24,35),(0xba1608d3bce8b26fe8c,24,36),(0x349bbc338a96aef659c,25,48),(0x4a1fb7cdd0c171816f8,26,44),(0x326ceed3d14c5b15614,28,36),(0x1954c84c84c58d5d430,29,29),(0x7d44ff1e70b06037486,29,46),(0x3798bee0d41972e707a,29,53),(0x2855eeb49b7ffc3eec0,29,54),(0xa2e1edb58eb3d13a70,30,49),(0xcf909f7ac547cb7b22,30,52),(0x15cea2ac5a94919d798,31,31),(0x1ff857278b9b62c7db0,31,49),(0x3fea25633bca0bbb242,31,50),(0x2d618e3122cd83232a,31,52),(0x96ab31b41bd1d5aca54,32,36),(0x180df0e7bb876c9b16,33,43),(0x462d3625a0bd702f7e,33,44),(0xb95c00f519a507fbe4c,34,47),(0x18f045a82284a542390,35,39),(0x1122515ff04c48de828,35,40),(0xdffd5f34edcd43cb5a,35,49),(0x42257ad3585facae8c,36,38),(0xfa0ae5730c179a78,39,39),(0x741ff20a493d35da1,39,46),(0x3bb4151f9facbb2932,39,48),(0x18580ce7cda86e239,40,40),(0x4cd6bd9065f61cac69,40,47),(0x36cdb56e0af85dcca0,40,53),(0x5b28dea080d531c9c4,41,48),(0x5c4d39ca092b6efe33,42,43),(0x5ab745125d92930cd4,42,48),(0x6791b1eddd5ddbdaed,42,50),(0x3de476d3fea1567bcb,42,53),(0x4d38f6efe570b3a113c,44,44),(0x65ce4691f09ada5a07e,45,49),(0xb29e81ab89ed1ba0b2f,46,49),(0x445fbd0b9d96d8a773c,50,52),(0x34ddbc40802c95d4061,52,53),(0xc220f40b1b3c9d49598,53,53)]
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
theorem conclusion : AffineWireTree.Solves t3012 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3012

namespace W113Vega13.C00.N3018
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3018
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3018.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xc678f19ee5c3abdef1fe,0x1000100120100,[.raw 2 0x1fdf7df 23 0x134020a360a35052f0a2e0a23021e0a1d080d6e031913]⟩,⟨2,0x37ec6030f28a1c1cbcde,0x1001120110000,[.raw 2 0x1f5f5ff 25 0xf38053605350533052f052d061d040d14030a13012e020304]⟩,⟨2,0x849056c840c9847de060,0x1001120111000,[.raw 2 0x1f5f57f 23 0xf38053605350533052f052d061d040d28030a13012e02]⟩,⟨2,0xb93182ca102c1851c9e8,0x100100111200,[.raw 2 0x37df57f 8 0x12b020131020604]⟩,⟨2,0x25dcde6c712d30379c642,0x1000210101100,[.raw 2 0x1ff775f 22 0x13802012a01290128012701261421461d141a01af11]⟩,⟨2,0x6c58180cb33b82e461a2,0x1001010210001,[.raw 2 0x1f77dfd 24 0x12f025533552d012a01271e210e1f1e1e0a160a1201a013]⟩,⟨2,0x91eb376e3e6079b9ab36,0x1001010211001,[.raw 2 0x1f77d7d 25 0x12f0203040f341e330f2e1e2d012a0421021f0a1e061d3713]⟩,⟨2,0x840d5895afa8b3cf6b0c,0x1001010120001,[.raw 2 0x1f777fd 21 0x12f0205380a350533052d021f061d020e1e030511]⟩,⟨2,0x17aebc95cbb3dc1400ba,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013102]⟩,⟨2,0x6613ecd532bfd57af30a,0x110101020110,[.raw 2 0x35ddfd7 23 0x5380a350533052d021f061d020e14030511012f020304]⟩,⟨2,0x20d07f2bc8513a513566,0x110101021110,[.raw 2 0x35ddf57 21 0x5380a350533052d021f061d020e1e030511012f02]⟩,⟨2,0x261ac923d57bea5a1e9e,0x1001010210011,[.raw 2 0x1f77df5 10 0x12f0201040133020604]⟩,⟨2,0xd239463bb2f27ad9150,0x110021001111,[.raw 2 0x35fdf55 25 0x12e0203040f38053605350533052f052d061d040d14030a13]⟩,⟨2,0x1bc422fe6bfa551730c2,0x110110020101,[.raw 2 0x35d7fdd 23 0x5380a350533052f021f061d020e14030511012d020304]⟩,⟨2,0x6cc12b6e07948a302faa,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012b020604]⟩,⟨2,0x3dc6df1270c63f166948,0x1001001121010,[.raw 2 0x1f7d777 23 0x12d02030405380a350533052f021f061d020e14030511]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3018.length) := [(0x6c79c04599c27c45c10,0,38),(0xf09f4e8c65134e4c394,3,38),(0x10781d502089545c52ea6,3,39),(0x15f479f288f32f3689500,3,40),(0x1ec7af5537690c882aeaa,3,41),(0xaa27dcd6bec4bd2de0bc,13,14),(0x13c2f313f518aeb0363d4,13,18),(0x1450c4aea3a71ed317920,13,35),(0x1ab5e65a42411e99e2b66,13,51),(0x73d9f19dac410da683e0,14,14),(0x26cfafa0dc0297012df8,14,15),(0x37faa313521b32684a0,14,16),(0x7f0d97d9d64f51740ea0,14,26),(0x95a8871e8db87918d2a8,14,43),(0x343b481c9877fbab1afa,14,46),(0x6356776294741f4b8c48,16,33),(0x1385386c3d13a766d9ee,16,53),(0x3239cb35048ab26b602c,17,43),(0x15ff3504d8876bbe95ea6,17,44),(0xb3335d0ed566e3c2af9c,18,24),(0x842d057d65bc853e200,18,26),(0x8f66c0cff43f934d3e,18,38),(0x1d97a985f967958fe3ca,18,53),(0x680b1d3e29ed5242ed0,19,33),(0x150f73cdc5d72209f4938,20,35),(0x3239cb35048ab26b602c,20,43),(0x1013e5de51666f5d7f76c,20,51),(0x903c864b9f93b9cda4ca,20,54),(0x55fa5875676c3a03a794,21,31),(0x3938cffe1cce14987b78,22,26),(0x177552435c1b373d6e4f2,24,51),(0x4c359247aaf7d4b43d3c,26,26),(0x3caa149ae09c7925e9582,26,44),(0x37110e26db69d1b67f54,27,51),(0x4ad2a0bb8721320bc422,27,56),(0x2b666656a41f2d9d861b0,28,29),(0xa50c58714b2edd13a2e,28,45),(0x11fe59070474a7aa0718,28,49),(0x1395c248d5299098c5680,29,29),(0x144d5237a3d62b8dcdff0,29,32),(0x14e1d6b8fbd8277ee79a0,29,45),(0x1ce51f2093e5b10f5e77e,29,54),(0xd8f17f6b5ad71b5775c6,30,44),(0x62c7c128882fc9b20a9e,30,45),(0x3c13b822ae8a4cad4f58,30,49),(0x15a95e6f2d94b0c225b86,30,56),(0x4249f2291fa848520bc2,31,56),(0x5304045ff890b2b50650,32,33),(0x135ae0d52ff0e02692b12,32,44),(0xfc7b68dfd1d7f25f73d4,32,45),(0x50ebdddf35c16842b298,33,35),(0x1e6ff2a7b4c1aede456d8,33,45),(0x5593fa59597b0bc785270,33,51),(0x39668f08c331dc919488,35,39),(0x3ad41da1a073618e75,38,44),(0x5be67b83d87083cf764f,38,45),(0x72dffeeb3050524f787,38,47),(0xa2f39ac9c4451784bb21,38,51),(0x6fa8711b6f1c5173570a,38,56),(0x449861fc517b1cc57717,39,45),(0x85170eff77b53625afb7,39,46),(0xfce6de708591bfd34ef,39,51),(0xa90da1fa5bc6b1cc45b0,40,46),(0x9406388784e53fcac359,40,47),(0x1ff41d4064d2a4653b1d,40,53),(0x94201be3f910fb0acecb,40,56),(0x8b3eb7439dbd4fd8f669,41,45),(0xfeeff62191e2fe79fbb,41,49),(0x65718298a128eeb05d7b,41,51),(0x213d3c98f7cfd582eace,41,53),(0x3bbf33f39bfbd02bf649,41,54),(0x4639084033c394effac6,42,49),(0x21598e440e042bc8bc1d,42,53),(0x2e43c692a64b9b7948c7,42,54),(0x100828e1c28218e7235d4,54,54)]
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
theorem conclusion : AffineWireTree.Solves t3018 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3018

namespace W113Vega13.C00.N3019
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3019
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3019.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x8e6f1bc38221baed263328,0x1001010100120,[.raw 2 0x1f777df 10 0x1300201380224020306]⟩,⟨2,0x5e94d9088dfc54d6d7dd74,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020138020704]⟩,⟨2,0x25ba899f0c0b2f461a03ca,0x1001100110200,[.raw 2 0x1f5f5ff 27 0x53805360f3405330a31052d021d0418021202111915012e020304]⟩,⟨2,0xfc60af18cc37fb468c9f4,0x100100111200,[.raw 2 0x37df57f 8 0x12b020131020604]⟩,⟨2,0x127138c347bbf96aaae4de,0x1001210100100,[.raw 2 0x1f777df 12 0x136020c0401380224020306]⟩,⟨2,0xbbb21a37c536a3195e7c2,0x1000100110200,[.raw 2 0x1fdf5ff 25 0x1340250383736052e012632231e1f0a1a200e029803018713]⟩,⟨2,0x2d5b72c54af1eaa8e8df6,0x1002110101100,[.raw 2 0x1fd775f 10 0x136020c020306013802]⟩,⟨2,0x8027274ba1124e471276f0,0x1020110101100,[.raw 2 0x1fd775f 8 0x132020304013802]⟩,⟨2,0x7571ee8e03d57ef89a6a,0x1001010201110,[.raw 2 0x1f77f57 16 0x13002030401380133012f022402060a]⟩,⟨2,0x3132750073b87784db6a9a,0x110120100,[.raw 2 0x3fd77df 25 0xa36143505330a24021f061d02191e030f110138020c020306]⟩,⟨2,0x73254cfb595cd81d5be938,0x1001010210001,[.raw 2 0x1f77dfd 24 0x12f025533552d012a01271e210e1f1e1e0a160a1201a013]⟩,⟨2,0x2f03c6163b5d64da4890f4,0x1001010211001,[.raw 2 0x1f77d7d 25 0x12f0203040f341e330f2e1e2d012a0421021f0a1e061d3713]⟩,⟨2,0x811ff37f5975dc3880096,0x1100110200,[.raw 2 0x3f5f5ff 14 0x1380136012c06012e020c020306]⟩,⟨2,0x17aaed4ac7d0a6342a2f34,0x2110100100,[.raw 2 0x3fd77df 10 0x136020138020c020306]⟩,⟨2,0x22722947f5fde5ab90b50c,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013102]⟩,⟨2,0x26cafd0ec7954327dc81c8,0x110101200110,[.raw 2 0x35ddfd7 25 0xf341e330f2e1e2d012a0421021f0a1e061d3713012f020304]⟩,⟨2,0x14d2f0c1925067dc77cd0e,0x110101201110,[.raw 2 0x35ddf57 24 0x5533552d012a01271e210e1f1e1e0a160a1201a013012f02]⟩,⟨2,0x1db969b686c00f7d6c771a,0x110101010021,[.raw 2 0x35dddfd 10 0x1380224040130020304]⟩,⟨2,0x35e4f2b2a50e6e1c41cac8,0x110011001211,[.raw 2 0x35f5f75 27 0x12e020304053805360f3405330a31052d021d0418021202111915]⟩,⟨2,0xe3859a4ce57c194a224,0x1011011000211,[.raw 2 0x1d75ff5 8 0x131020604012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3019.length) := [(0x2f9bd5006a68dea6d9ebe6,3,38),(0x58dd947fd36859675a04e6,3,40),(0x7a75e6d66ca035cd7b913a,3,41),(0x34513d635572b4754c4ec0,13,18),(0x7a1ff16cf93093a9e6f2e4,14,16),(0x457210d8235b048059e54,14,31),(0x6aeab44438ff74ae6a49d4,14,36),(0xf8a9c71cd36fc964ff5a2,14,40),(0x465d6289f06c3a7da00f56,14,50),(0x3a4c2c97e556f10c644982,14,51),(0x4ba18e9ea685b13f2cde4,15,18),(0x4b12932c15ee416b61454,15,44),(0x41833d59c96f769573d7dc,16,44),(0x2191403004559e3cc11ee6,17,55),(0x8e3b12a641605774fb04,18,38),(0x34d88cabfda41cd6973cc,18,40),(0x17195face5de0dc9286202,18,53),(0x223a511091aca1dbc4b52,18,55),(0x122d5867fcbce68d66887a,19,45),(0x656a490bda78487198c552,19,52),(0xe377d603889b1c9f739cee,20,51),(0x1b1f9e89d2b1c332ec20fc,21,31),(0x69c835fe58cd63121078e8,21,36),(0x76de9783335d39f62e2d1e,21,55),(0x2da204ff585a23c228a386,22,47),(0x10e6df99ce4f17603ec9574,22,48),(0x5329b24225ecd19bb0c2e6,22,49),(0x2fa8ad4e2af52d18d55654,23,25),(0x8011a2816f5e91e2292730,23,47),(0xf1fb502448ff402b8d1ce,23,48),(0x97658237b825fe25a7866e,23,54),(0xbe788e1b720f1bf0e2cac,24,43),(0x1ee3d317b09c97843ea93a,24,45),(0x2a5d421c5c39c57a8c6acc8,24,51),(0x8a00a4199ee2e9c68d37de,25,48),(0x107e885407eaf657aedb42a,25,49),(0x107308afe6f86d3518147e6,26,44),(0xd6ec90aa28013852dfe62c,26,52),(0x1444e87cce7af52c44bd3e,26,54),(0x8330ba0f83058e27c08e86,26,55),(0x314902c17320ffc2ccb3a4,27,51),(0xca63907f014badccd39d84,29,29),(0x2ea4442ffdedddfc651622,30,49),(0x894e2b5d00cefd3668fd4,31,31),(0x19792d60e881df6cf51d86,31,39),(0x6e3039288216d7567fa9a,31,40),(0x655adca12fc307e27be02,31,42),(0x4637df88130cfe22ea65aac,32,36),(0x567a9df5893af4b0e200d6,32,52),(0x15d1773f6888df9ca24d6e,35,39),(0x19bf2e162462d082353cd8,36,38),(0xd2e37cfdf2b9a1c6f690,36,42),(0x41ecf9024eee404c1b6f54,38,45),(0x2cf087a426531d5d51e09f,38,51),(0x73f33c5be200537fc48fb,39,43),(0x35f876f749be24311dae12,39,45),(0x150d2821e14a8186b9db4d,39,51),(0x162d4aef60c92a78cdddaa,39,56),(0x580eb6346aa811a87ce,40,40),(0x250ef0ecab905fa5b0e34b,40,47),(0x1a93feedcfcc4d25625779,40,49),(0x50f607efaf338a3e30590,40,51),(0x4310b47e65397f55eb2a4,40,54),(0x216aac3f2437e980bdd449,41,45),(0x129d531258b8af207c721b,41,51),(0x27cd0f62bd927c7bea928d,41,54),(0x520c1e92c2b7e6e317b84,42,46),(0x5aefb3bbf094af5133e51,42,49),(0xbf8660a4eec488d515ff6,42,51),(0x2b72c810bcc68fac17d6ef,42,53),(0x5a244356a239b856cc4fe,42,55),(0x1065919f3b82c0595f76f1a,54,54)]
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
theorem conclusion : AffineWireTree.Solves t3019 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3019

namespace W113Vega13.C00.N3020
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3020
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3020.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x3a2665e3eac986c6ec4f4,0x1020110100100,[.raw 2 0x1fd77df 10 0x132020137020b020306]⟩,⟨2,0x8e3ce580375f211795510,0x1020110101100,[.raw 2 0x1fd775f 10 0x1320203040137020b04]⟩,⟨2,0x7b5a7720942b35cb39a8e,0x1001100110200,[.raw 2 0x1f5f5ff 31 0x537053619340a330f310530052f052d061d0618021206112d19012e020304]⟩,⟨2,0x85019058e26f214cac664,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c020a370a36052f0a2b0a23041f021e021d0c0d14031915]⟩,⟨2,0x16caf9a75ea61f0f105bc,0x100100111200,[.raw 2 0x37df57f 8 0x12b020131020604]⟩,⟨2,0x13352e1b77d140072d588,0x100100121100,[.raw 2 0x37df75f 27 0x12b020f37053505320531052d052c041f041702140a0d0a031e17]⟩,⟨2,0xa10983487a8789674fd12,0x1001010100120,[.raw 2 0x1f777df 12 0x1300201370224020b020308]⟩,⟨2,0x9d0313a7f4a4df838a72,0x1001010101120,[.raw 2 0x1f7775f 12 0x13002030401370224020b06]⟩,⟨2,0x41a090e16f7ff8b8546d8,0x1001010200110,[.raw 2 0x1f77fd7 25 0x130020a372833052b0228142414231021021f0e1902123715]⟩,⟨2,0x888ac6e0c3f881a62bf8,0x110110200100,[.raw 2 0x35d7fdf 25 0xf3605351933052f052e1424021e080d1911012d0203020006]⟩,⟨2,0xf77b472c1b1cc83d1308c,0x1001010210001,[.raw 2 0x1f77dfd 24 0x12f025533552d012a01271e210e1f1e1e0a160a1201a013]⟩,⟨2,0x1cff80491963b96c76060,0x1001010211001,[.raw 2 0x1f77d7d 25 0x12f0203040f341e330f2e1e2d012a0421021f0a1e061d3713]⟩,⟨2,0x2fdf8bf2debb62eadd05c,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013102]⟩,⟨2,0x112ddb43e36f3216f4256,0x120110101100,[.raw 2 0x37d775f 10 0x1330207040137020c04]⟩,⟨2,0x1153d055b7aa8cb87e68a,0x1001210100100,[.raw 2 0x1f777df 14 0x136020c0401370224020b020308]⟩,⟨2,0xccfac96f6edd0208cb5a,0x1100110200,[.raw 2 0x3f5f5ff 33 0x32372d3619340a330a310a30052f282b061d0618021206115519012e020c020306]⟩,⟨2,0x298184e35de443304022c,0x1002110100100,[.raw 2 0x1fd77df 12 0x136020c040137020b020306]⟩,⟨2,0x2c9d206fd2bd45782fb8c,0x110120100,[.raw 2 0x3fd77df 23 0x13701360135012b02240207020d0137020c020b020308]⟩,⟨2,0x253663278eaab9eb88314,0x110121100,[.raw 2 0x3fd775f 23 0x13701360135012b022402070403020f0137020c020b06]⟩,⟨2,0x46535a14377d95eca4936,0x2110100100,[.raw 2 0x3fd77df 12 0x136020137020c020b020308]⟩,⟨2,0xa477f0b9668c188c37f2e,0x110101200110,[.raw 2 0x35ddfd7 25 0xf341e330f2e1e2d012a0421021f0a1e061d3713012f020304]⟩,⟨2,0x1ec566c25d00f27066f8a,0x110101010021,[.raw 2 0x35dddfd 12 0x1370224020b060130020304]⟩,⟨2,0x4deb604737470b0a98b6,0x110011000211,[.raw 2 0x35f5ff5 25 0x12e0205370533053105300a2c021d0418021202110a031415]⟩,⟨2,0x46c833f1737e1df4392dc,0x110011001211,[.raw 2 0x35f5f75 31 0x12e0203040537053619340a330f310530052f052d061d0618021206112d19]⟩,⟨2,0x18f42da59ebacdb392b3e,0x111011020011,[.raw 2 0x3575ff5 25 0xa370a36052f0a2b0a23041f021e021d0c0d14031915012c02]⟩,⟨2,0xec34470eb419ed179f80,0x1011011000211,[.raw 2 0x1d75ff5 8 0x131020604012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3020.length) := [(0x14f2a6e519b803ddf9614,3,38),(0xe715c08379ebf181da5ec,3,40),(0x7b6da723f13e2fd0e2b6a,3,41),(0x15ba66eedb793e092aac62,13,45),(0x12be1e0db8e794bc33f19c,14,16),(0x1fe5123aaf6d1fe72d440,14,22),(0x308a1864c7146d5c33770,14,31),(0x233510a7c797d6fa7d792,14,40),(0xd542a413f92bf2df18fe,14,42),(0x557bae4451994b1451ea6,16,44),(0x747bb45ad585c29b4f958,16,51),(0x121b3002c3fcf9feaebbe,17,45),(0x64e8bc3ba82d6bc1b516a,17,52),(0x385bdab6dede742af9c,18,39),(0x7938b57c0a6f3e5c0daa,18,40),(0x43e6d2e7179d0052fff32,18,53),(0xc31e3c3cae1b9d309a190,19,52),(0xd502aa46d73efc64a7cc,20,48),(0x161c95aebb5ba60ab63f4e,20,51),(0x3f00f5fe6e73fe90ce568,20,54),(0x40e453d3160d5bc73656e0,21,36),(0x94eeb3121da6e19924da,22,47),(0x1f06319efca5f6301a3e98,22,48),(0x6a5e2ad0fcf008db27ac0,22,53),(0x66acde5ea9a9f34652f16,22,54),(0x280df1cfb3bea1aeee3f9a,23,47),(0x172231914eb3eb5f685a94,23,54),(0x34548cb403c19cb78579a0,24,51),(0xce572564b856862b236c0,25,49),(0x1e0695a12b33437a20b152,26,44),(0x110c6dd0d43c8219c68c2c,26,48),(0xf73c21548378eb3a99676,26,52),(0x56fa404db530171a083e,26,54),(0x143b917514f48dde31440a,27,51),(0x2b55539beaf3d2c5f4934,28,54),(0x13eee32b27f783520bef04,29,29),(0x37e3522ba7dec7fc3f46,29,39),(0x37e2f5fdf1118ff0746da,29,43),(0xf8ac66bd5e47269597ae2,29,45),(0xdd60b8671002c4600484,29,54),(0x258000c7bbad6230ee3e0,31,31),(0x39785ad72b3c818cecb74,31,39),(0x9b4cc222dbfe7771dfd8,31,42),(0x80185e505674a76ee17e04,32,36),(0x384bb2d7eac4baffd40b2,35,39),(0x1a145b33736f7e6cda1044,35,49),(0x1dae86f264c7a0a3d67c6,36,38),(0xbf5f8b22ebfcc5e488c6,36,42),(0x63a8efdd09c92eec04dea,38,45),(0x6d767869da7b525f55fb4,38,51),(0x313e754a53491f8f5c92f,39,43),(0x8e0262ae8285453b76d75,39,45),(0x4b6e7e714d3b17f64fbb,39,51),(0x1c996478ddae24a52cce3,39,55),(0x1b782a5dbfc367271888a,40,47),(0x287037b493acd92a05537,40,49),(0xcead48e40332ecedcb8e,40,55),(0x196dc445d21de3e2bdcc6,41,45),(0x30199fd907ea6c8edafde,41,51),(0x363f213eb63b3f58f4354,41,54),(0x88c4b6e4e1962a219e8c,42,51),(0x4a68d32da00de30ed9dcf,42,53),(0xfc4befa25260ebb8f1f18,43,44),(0x26f9d71a32777968c5871f,43,52),(0x13b0abd666b085696d8e53,54,54)]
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
theorem conclusion : AffineWireTree.Solves t3020 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3020

namespace W113Vega13.C00.N3021
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3021
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3021.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x3c5b1,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x289b0,0x1001010101120,[.raw 2 0x1f7775f 21 0x1300203040536053505330a24021f061d02190f0f]⟩,⟨2,0x19cd3,0x1001010100120,[.raw 2 0x1f777df 21 0x130020536053505330a24021f061d02191e030f11]⟩,⟨2,0x31cfc,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,10292,0x1001010210001,[.raw 2 0x1f77dfd 24 0x12f025533552d012a01271e210e1f1e1e0a160a1201a013]⟩,⟨2,7061,0x1001010200110,[.raw 2 0x1f77fd7 19 0x130020536053505330a24021f061c02190f0f]⟩,⟨2,0x22db8,0x110101201110,[.raw 2 0x35ddf57 24 0x5533552d012a01271e210e1f1e1e0a160a1201a013012f02]⟩,⟨2,3618,0x110101211001,[.raw 2 0x35ddd7d 19 0x536053505330a24021f061c02190f0f013002]⟩,⟨2,40942,0x110101210001,[.raw 2 0x35dddfd 27 0x53605351433142f0a2e052d1e24061d041c1e0619150130020304]⟩,⟨2,72063,0x110110201100,[.raw 2 0x35d7f5f 10 0x133020704012d020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3021.length) := [(710,0,0),(3672,0,1),(2841,0,2),(2599,0,3),(2297,0,4),(2210,0,5),(2930,0,6),(2048,0,7),(3174,0,8),(2271,0,9),(2423,0,10),(2462,0,11),(1958,0,12),(1547,1,1),(3323,1,2),(2295,1,3),(1953,1,4),(1728,1,5),(1742,1,6),(3100,1,7),(2798,1,8),(1435,1,9),(2181,1,10),(1752,1,11),(1882,1,12),(1146,2,2),(2312,2,3),(2376,2,4),(2355,2,5),(2415,2,6),(2299,2,7),(2741,2,8),(2282,2,9),(2188,2,10),(1907,2,11),(1975,2,12),(1212,3,3),(2662,3,4),(2426,3,5),(2459,3,6),(2445,3,7),(2469,3,8),(2512,3,9),(2454,3,10),(2457,3,11),(0x5a934a,3,12),(0x18c0ee,3,15),(0x69d3a,3,16),(0x159a9c,3,17),(0x15bff9,3,18),(0x1717db,3,20),(0xb60ec,3,44),(50209,3,49),(0x484119,3,52),(1182,4,4),(2741,4,5),(2981,4,6),(2335,4,7),(2440,4,8),(2429,4,9),(2776,4,10),(2581,4,11),(2639,4,12),(1407,5,5),(1726,5,6),(2868,5,7),(2033,5,8),(3098,5,9),(2261,5,10),(2644,5,11),(2868,5,12),(1097,6,6),(2776,6,7),(2368,6,8),(2175,6,9),(2729,6,10),(3328,6,11),(2728,6,12),(0x65904b,6,36),(0x8c3c4,6,47),(0x2784f2,6,48),(0xbddd3,6,54),(1076,7,7),(2785,7,8),(2710,7,9),(2243,7,10),(1904,7,11),(2156,7,12),(1582,8,8),(1768,8,9),(2340,8,10),(1773,8,11),(1871,8,12),(1559,9,9),(2525,9,10),(2712,9,11),(3118,9,12),(0x778485,9,36),(6639,9,39),(0x2824c,9,40),(1385,10,10),(2879,10,11),(2677,10,12),(1746,11,11),(3108,11,12),(0x109b23,11,49),(1528,12,12),(0x372ec,12,29),(0x15063d,12,45),(0x442bcf,12,46),(0xb381b,12,53),(0x87976,13,44),(29149,13,52),(33545,14,36),(0x2f567,14,45),(0x78495,14,47),(0x755f3,14,48),(0x8b757,14,51),(28291,16,44),(0x5dd62,16,51),(0x22baa,17,36),(0x2044e,17,47),(0x6af6a,17,51),(0x2d9f6,18,29),(24814,18,45),(46325,18,48),(0x93fa8,18,53),(0x32b35,21,51),(9031,23,51),(0x162c97,24,36),(2309,24,40),(0x10bf1e,24,45),(0x98750,24,47),(0xac5bd,24,51),(0x19149,29,29),(43649,29,39),(0x14a8ff,29,52),(70782,31,49),(0x539a8,31,51),(0x8e0c7,32,36),(1681,32,39),(0x2c2639,36,46),(0x188ed2,36,51),(0x3260fd,36,53),(469,38,39),(484,38,40),(24447,39,45),(0x1c15f,39,46),(6969,39,49),(7760,39,51),(27752,39,53),(0x1b88d,44,47),(0x10a116,44,48),(0x1eb709,44,53),(0x20611,44,54),(0x91bdc,45,48),(99205,45,52),(0xf07f1,47,52),(0x49539,48,48),(0x5f448,48,51),(0x1fb12,48,53),(0xb8ea2,49,53),(0x65684,49,54),(0x143c63,51,52),(0x42ee6,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(472,![40,-20,4,0,-39,33,36,-6,-18,-15,-1,-17,6]),(377,![40,-22,23,0,3,-20,-40,39,9,-24,-8,-14,-7]),(397,![36,-6,7,0,-40,27,24,4,-13,-14,-30,15,3]),(633,![35,18,27,0,-3,-24,-30,31,36,-35,-15,-40,-32]),(33286,![2,-3,-2,0,-2,-1,0,4,0,2,4,0,-1]),(3098,![18,14,-9,0,10,-40,40,-23,14,-34,21,31,-7])]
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
theorem conclusion : AffineWireTree.Solves t3021 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3021

namespace W113Vega13.C00.N3022
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3022
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3022.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x496fa,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,43005,0x1001010111002,[.raw 2 0x1f7757f 12 0x12f02030401350134012e06]⟩,⟨2,0x1e758,0x1000200110100,[.raw 2 0x1fff5df 8 0x134020135020704]⟩,⟨2,20070,0x110101000112,[.raw 2 0x35ddfd7 12 0x1350134012e06012f020304]⟩,⟨2,0x33153,0x110101001112,[.raw 2 0x35ddf57 10 0x135012e012c06012f02]⟩,⟨2,21309,0x110101201110,[.raw 2 0x35ddf57 24 0x5533552d012a01271e210e1f1e1e0a160a1201a013012f02]⟩,⟨2,26905,0x110100201110,[.raw 2 0x35dff57 10 0x133020104012f020604]⟩,⟨2,69806,0x110100201100,[.raw 2 0x35dff5f 22 0x13302012a01290128012701261421141a461901af11]⟩,⟨2,0x18ea7,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013302]⟩,⟨2,61549,0x100100111200,[.raw 2 0x37df57f 8 0x12b020131020604]⟩,⟨2,20511,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3022.length) := [(11465,0,0),(22869,0,1),(23055,0,2),(22860,0,3),(22993,0,4),(22583,0,5),(22659,0,6),(22529,0,7),(22609,0,8),(22830,0,9),(22586,0,10),(23295,0,11),(23260,0,12),(11837,1,1),(23438,1,2),(22843,1,3),(22074,1,4),(22328,1,5),(22950,1,6),(23002,1,7),(22648,1,8),(22865,1,9),(23359,1,10),(22922,1,11),(22803,1,12),(11802,2,2),(22898,2,3),(22466,2,4),(22232,2,5),(22618,2,6),(22442,2,7),(22242,2,8),(22701,2,9),(22989,2,10),(23588,2,11),(23323,2,12),(0xa3d64,2,48),(11428,3,3),(22846,3,4),(22823,3,5),(22871,3,6),(22820,3,7),(22905,3,8),(22847,3,9),(22900,3,10),(22892,3,11),(22822,3,12),(0x1d2d86,3,13),(0x61055,3,16),(0x415e9,3,18),(0xded9b,3,24),(98334,3,40),(0x6f9693,3,44),(0x1afcc9,3,47),(0xb77ac,3,48),(0x4eb815,3,51),(0x2e80d6,3,53),(11880,4,4),(23168,4,5),(22534,4,6),(22410,4,7),(22663,4,8),(22772,4,9),(22131,4,10),(23244,4,11),(23337,4,12),(11717,5,5),(23186,5,6),(23262,5,7),(23548,5,8),(22947,5,9),(22833,5,10),(22192,5,11),(22281,5,12),(11539,6,6),(23374,6,7),(23257,6,8),(22962,6,9),(23181,6,10),(22214,6,11),(22361,6,12),(0x1626f2,6,48),(11904,7,7),(23611,7,8),(23082,7,9),(23427,7,10),(21668,7,11),(21909,7,12),(11742,8,8),(23051,8,9),(23210,8,10),(21853,8,11),(22132,8,12),(11455,9,9),(23003,9,10),(22552,9,11),(22587,9,12),(0x294a3f,9,36),(34518,9,39),(0x57b4f,9,45),(0x5f9e7,9,48),(0x34223d,9,53),(11710,10,10),(22341,10,11),(22396,10,12),(12178,11,11),(23983,11,12),(11822,12,12),(0x106efc,12,43),(0x2c742d,12,46),(0x155aa5,12,49),(0x5869f,13,44),(0x5f7f9,13,45),(0x62b3b,13,47),(0x5957f,13,51),(0x1ff2b,14,51),(0x23fc1,18,45),(0x18e7a,18,49),(23550,22,45),(10974,24,48),(0x5bffa,24,51),(0x6f668,24,53),(72163,28,45),(1133,29,36),(5064,29,39),(13356,29,40),(0x7ad7b,29,44),(0x1aee4,29,51),(20648,29,52),(0x72288,29,53),(0x1ecb31,32,36),(1219,32,39),(402,32,40),(0x63ee8,32,53),(0x7184b,34,45),(0x13aa12,36,43),(0x98daf,36,46),(0x47931,36,47),(0xb7e21,36,49),(5178,38,45),(88551,38,51),(10858,39,46),(34299,39,49),(17972,40,45),(18719,40,46),(12151,40,47),(0x53e7b,43,44),(0x5b46c,43,48),(0x60c07,43,49),(0x1ca65b,43,51),(64090,43,53),(0x129b1b,44,45),(0x2d028,44,49),(71603,44,51),(0x92c36,45,45),(0x462ae,45,47),(0x88693,45,51),(0x142b11,46,48),(33650,46,49),(0x3c1588,46,53),(0x4ce5a,47,47),(0x77a4a,47,50),(85079,48,48),(0x182bc3,49,51),(0x9310c,49,52),(0x3b653,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(132,![12,0,18,0,13,-19,-17,-32,-26,-8,-16,40,30]),(1597,![4,40,25,0,-40,-23,1,9,-12,2,24,1,-1]),(71100,![1,0,-2,0,-4,2,2,2,4,3,-2,-3,-4]),(6335,![1,-4,-4,0,-1,1,3,0,-2,2,4,2,1]),(912,![31,27,-3,0,-27,14,-17,12,-40,0,19,-18,3])]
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
theorem conclusion : AffineWireTree.Solves t3022 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3022

namespace W113Vega13.C00.N3024
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3024
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3024.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,3587,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x12f0201350206020306]⟩,⟨2,10328,0x110121001110,[.raw 2 0x35ddf57 10 0x1350206020306012f02]⟩,⟨2,87641,0x1001010210001,[.raw 2 0x1f77dfd 24 0x12f025533552d012a01271e210e1f1e1e0a160a1201a013]⟩,⟨2,0x66bef,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c0205350f340a2f0a2e052d0220041d0218020d14041915]⟩,⟨2,13289,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x1eda5,0x110101201110,[.raw 2 0x35ddf57 24 0x5533552d012a01271e210e1f1e1e0a160a1201a013012f02]⟩,⟨2,0x3124f,0x110120001110,[.raw 2 0x35dff57 10 0x135020304012f020604]⟩,⟨2,0x215c0,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012b020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3024.length) := [(12689,0,0),(25488,0,1),(25966,0,2),(25600,0,3),(25334,0,4),(25415,0,5),(26186,0,6),(25680,0,7),(26059,0,8),(26104,0,9),(25449,0,10),(25490,0,11),(25593,0,12),(0x23a61b,0,49),(12598,1,1),(26105,1,2),(25607,1,3),(25176,1,4),(25380,1,5),(26356,1,6),(25601,1,7),(26087,1,8),(26414,1,9),(25357,1,10),(25488,1,11),(25710,1,12),(0x10a9d7,1,51),(12590,2,2),(25671,2,3),(26106,2,4),(25764,2,5),(24676,2,6),(25357,2,7),(24768,2,8),(24606,2,9),(25730,2,10),(26342,2,11),(26015,2,12),(12815,3,3),(25630,3,4),(25671,3,5),(25616,3,6),(25623,3,7),(25649,3,8),(25604,3,9),(25620,3,10),(25608,3,11),(25645,3,12),(0x17f635,3,13),(0x1ec542,3,14),(0x75762,3,18),(33739,3,29),(0xe770a,3,32),(3858,3,33),(0x2a0333,3,43),(0x582ce,3,44),(0x3e751,3,47),(12590,4,4),(25451,4,5),(26436,4,6),(25740,4,7),(26311,4,8),(26520,4,9),(25429,4,10),(25218,4,11),(25505,4,12),(12888,5,5),(26003,5,6),(25943,5,7),(26143,5,8),(26061,5,9),(25745,5,10),(24917,5,11),(25193,5,12),(12153,6,6),(25522,6,7),(24589,6,8),(24282,6,9),(26037,6,10),(26112,6,11),(25699,6,12),(12944,7,7),(25724,7,8),(25574,7,9),(25916,7,10),(25052,7,11),(25200,7,12),(12462,8,8),(24641,8,9),(26124,8,10),(25567,8,11),(25365,8,12),(12115,9,9),(26107,9,10),(26010,9,11),(25593,9,12),(44,9,53),(12863,10,10),(24929,10,11),(25221,10,12),(13421,11,11),(26563,11,12),(13136,12,12),(0x252f0,12,32),(0x1f6644,12,43),(0x62e7a3,12,46),(1965,13,13),(73131,13,29),(0x47adf,13,44),(0x91afb,13,45),(76499,13,51),(0x94a82,14,45),(10417,14,49),(0x2c1c0,14,51),(0xb0579,14,53),(0xa13f2,15,52),(9508,16,45),(0x646b4,16,49),(0x12c431,17,44),(0x4bebc,17,45),(87416,17,51),(78691,18,29),(0x500dc,18,49),(0x9b26e,18,52),(0x4660a,18,53),(0x1b91d,19,45),(4024,21,49),(0x3c471,23,49),(16418,24,29),(0x1d17b,24,48),(58139,24,51),(6227,26,49),(0x23453,27,52),(0x34501,28,52),(41966,29,29),(0x1aa42,29,43),(0x1c5f7,29,47),(475,29,52),(0xa0f43,29,53),(0x5a918,31,48),(0x2582f,31,49),(0x36be9a,32,36),(0x89be0,32,45),(53068,32,49),(0x90927,32,52),(0x35716,33,45),(0x28945,33,49),(0x136420,33,51),(0x7c181,35,44),(0x2c45d5,35,45),(0x9ec38,35,49),(0x108294,35,53),(0x319613,36,43),(0xaa7f5,36,52),(0x19b53,38,51),(10475,39,43),(4418,40,43),(35340,41,52),(0x19cf79,43,51),(0x4b375,43,53),(0x5a8dd,44,44),(0x23faff,44,47),(0x1793fc,44,49),(70324,45,45),(0x5708b,45,53),(0x36418,46,53),(0x555af,47,47),(0x3a099,47,53),(0x18a76,48,48),(0x23cc58,48,51),(0x36fa2,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(973,![0,3,14,0,-5,-18,2,-18,-11,-2,-17,40,28]),(384,![15,21,-28,0,24,12,-39,-2,-30,-40,13,12,1]),(2104,![32,-40,-7,0,0,16,-1,-16,-17,18,6,0,5])]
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
theorem conclusion : AffineWireTree.Solves t3024 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3024

namespace W113Vega13.C00.N3025
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3025
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3025.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x123d14f093ba346460,0x1000100111200,[.raw 2 0x1fdf57f 21 0x12c0205350534053305300f2e041d0418020e0f11]⟩,⟨2,0xa564473aac1548f06,0x1001010200110,[.raw 2 0x1f77fd7 27 0x13002053505341933052f012814240a230a210220021d08192317]⟩,⟨2,0x4d79a3b84206cf56,0x1001100111200,[.raw 2 0x1f5f57f 23 0x5350533053105300a2c041d041802110a031413012e02]⟩,⟨2,0xaa1dc6ba8e4c1daa,0x110011000211,[.raw 2 0x35f5ff5 23 0x12e0205350533053105300a2c041d041802110a031413]⟩,⟨2,0x16863bc4d3fbaf7e6,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012b020604]⟩,⟨2,0x355f27f2913f3d48,0x110101211001,[.raw 2 0x35ddd7d 27 0x53505341933052f012814240a230a210220021d08192317013002]⟩,⟨2,0x7979fcdd0fa55e06,0x1010110200100,[.raw 2 0x1dd7fdf 12 0x132020134012d012b020008]⟩,⟨2,0x63632aa2db7decb84,0x110101201110,[.raw 2 0x35ddf57 26 0x193573335a2d012a02272821101f281e0a160a1301d715012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3025.length) := [(0x16eb6011f4f8266e00,3,16),(0x22c4f6280729819cb0,12,13),(0x524acdf5da35c7609e,12,43),(0x11aa02d880f018dba7c,12,46),(0x5f6163de6531c7e6c6,13,44),(0x19d5e6cbce51acde4e,13,45),(0x3dc78ed3f883ea75c0,13,52),(0xc421b241e6821ae6c,14,36),(0x5f2010f2b8c2ccd50,14,45),(0x6064327abef441a80,14,48),(0x4d97f80bd5a2d37c8,14,51),(0x4314fb48ca0b75064,14,52),(0x5308ff3171211216e,14,53),(0xb30fe22402d159db0,16,44),(0x8592820ce69996c86,16,49),(0x10a4b369d6989574fa,17,51),(0x91575f3f076207a44,17,52),(0x5f47ef1a122433e50,18,47),(0x4852b18e7a0690fa,18,48),(0xa54f9766d5a6fe9ce,22,51),(0x1a3e68d1e89e60b98,23,29),(0x6095ae8d9a57fdc2c,23,47),(0x3d7635ccfd32c3b28,23,51),(0x2d3f7689e076e2a90,24,24),(0x3e5404224f5916790,24,29),(0x7c74ea1214a2ca6904,24,36),(0x56a0bffef95f2c7e,24,40),(0x23b0cbc4f31026c9e8,24,44),(0xb4e1f0b47b08cec6a,24,45),(0x129f331b06101f7e4c,24,47),(0x5dd22e6252e4715d2,24,51),(0x2d7e111ea1c6f13bd0,24,52),(0x74a6e7750b1a5d334,26,51),(0x17e27b52c3dbf8e884,27,36),(0x130c5e56e8c7a4e6e,27,47),(0x1a9514fd4afdf118,29,29),(0x2d764a20036eada654,29,36),(0xb3bd2505f20e1292,29,39),(0x6a3adde30eeda0200,29,45),(0x216b47a153edc7f86,29,48),(0x14d205a431eecd39c,29,50),(0x7b40eca1c9437acfe,29,52),(0x1b1f0b61016b3657f0,31,48),(0x13eb9bbd99a87cc514,31,51),(0x182ef8d1e5d0198e4a,31,52),(0xf2f9e75a3b2ba8878,31,53),(0x5a4770c48afd883f10,32,36),(0x33012fdf69073a238,32,51),(0xe4e92c98f456efe96,33,51),(0x8fac3fd73375617aa,33,52),(0x4c29275dc78096b80,36,43),(0xcbe5abbee9012bd5e8,36,46),(0x2bc1ce2cc7fbccbafe,36,53),(0x176737c00d262d7,38,39),(0xcac7907e5f712cb,38,40),(0x8716095c5b76a404,38,45),(0x286830e0c166f15f3,38,51),(0xa95a9e283a25c56f,38,52),(0x774a91dd1e25c2a0,39,43),(0x31e96747d96fd5012,39,45),(0x253ba3606279e8bbc,39,46),(0xae07e1390ad03f92,39,48),(0x9bddc8c3060d4fa1,39,49),(0x1ded129874f5cbfd7,39,52),(0x3df9084282bc1a57,40,47),(0x138650cbbf6bc2499,40,51),(0x8fd7250bee580238,40,53),(0x5248ab40dfa81c11,42,51),(0x2288cf96849aff2eb,42,52),(0x127d9b1715cbfad98f,43,44),(0x10a6d88740aca93734,43,45),(0x825df7df2eb2a4bad,43,48),(0x9837d7ae69de2cb386,44,44),(0x49390730e92f66cf38,44,45),(0x29a7914dde84cb6a8e,44,48),(0x6e2ad40f5feb80cd7b,44,52),(0x23dc955c5d7aeff3c,47,47),(0xba26c7a6b08580ac2,47,49),(0x249d3f718e53f076ad,48,48),(0x1f4fe77f04aa157be,48,49),(0x1d6c28fd51f51a25b,49,49),(0x417b248f6244174f0,49,50),(0x15be6bf8bd994aea95,50,53),(0x1a4150ef483c97cb18,53,53)]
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
theorem conclusion : AffineWireTree.Solves t3025 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3025

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve3025 : AffineWireTree.Solves t3025 goal := N3025.conclusion
theorem solve3024 : AffineWireTree.Solves t3024 goal := N3024.conclusion
theorem solve3023 : AffineWireTree.Solves t3023 goal := AffineWireTree.combine t3023 l3023 goal solve3024 solve3025
theorem solve3022 : AffineWireTree.Solves t3022 goal := N3022.conclusion
theorem solve3021 : AffineWireTree.Solves t3021 goal := N3021.conclusion
theorem solve3020 : AffineWireTree.Solves t3020 goal := N3020.conclusion
theorem solve3019 : AffineWireTree.Solves t3019 goal := N3019.conclusion
theorem solve3018 : AffineWireTree.Solves t3018 goal := N3018.conclusion
theorem solve3017 : AffineWireTree.Solves t3017 goal := AffineWireTree.combine t3017 l3017 goal solve3018 solve3019
theorem solve3016 : AffineWireTree.Solves t3016 goal := AffineWireTree.combine t3016 l3016 goal solve3017 solve3020
theorem solve3015 : AffineWireTree.Solves t3015 goal := AffineWireTree.combine t3015 l3015 goal solve3016 solve3021
theorem solve3014 : AffineWireTree.Solves t3014 goal := AffineWireTree.combine t3014 l3014 goal solve3015 solve3022
theorem solve3013 : AffineWireTree.Solves t3013 goal := AffineWireTree.combine t3013 l3013 goal solve3014 solve3023
theorem solve3012 : AffineWireTree.Solves t3012 goal := N3012.conclusion
theorem solve3011 : AffineWireTree.Solves t3011 goal := N3011.conclusion
theorem solve3010 : AffineWireTree.Solves t3010 goal := AffineWireTree.combine t3010 l3010 goal solve3011 solve3012
theorem solve3009 : AffineWireTree.Solves t3009 goal := N3009.conclusion
theorem solve3008 : AffineWireTree.Solves t3008 goal := N3008.conclusion
theorem solve3007 : AffineWireTree.Solves t3007 goal := N3007.conclusion
theorem solve3006 : AffineWireTree.Solves t3006 goal := AffineWireTree.combine t3006 l3006 goal solve3007 solve3008
theorem solve3005 : AffineWireTree.Solves t3005 goal := AffineWireTree.combine t3005 l3005 goal solve3006 solve3009
theorem solve3004 : AffineWireTree.Solves t3004 goal := N3004.conclusion
theorem solve3003 : AffineWireTree.Solves t3003 goal := N3003.conclusion
theorem solve3002 : AffineWireTree.Solves t3002 goal := AffineWireTree.combine t3002 l3002 goal solve3003 solve3004
theorem solve3001 : AffineWireTree.Solves t3001 goal := AffineWireTree.combine t3001 l3001 goal solve3002 solve3005
theorem solve3000 : AffineWireTree.Solves t3000 goal := N3000.conclusion
theorem solve2999 : AffineWireTree.Solves t2999 goal := N2999.conclusion
theorem solve2998 : AffineWireTree.Solves t2998 goal := AffineWireTree.combine t2998 l2998 goal solve2999 solve3000
theorem solve2997 : AffineWireTree.Solves t2997 goal := AffineWireTree.combine t2997 l2997 goal solve2998 solve3001
theorem solve2996 : AffineWireTree.Solves t2996 goal := AffineWireTree.combine t2996 l2996 goal solve2997 solve3010
theorem solve2995 : AffineWireTree.Solves t2995 goal := N2995.conclusion
theorem solve2994 : AffineWireTree.Solves t2994 goal := N2994.conclusion
theorem solve2993 : AffineWireTree.Solves t2993 goal := AffineWireTree.combine t2993 l2993 goal solve2994 solve2995
theorem solve2992 : AffineWireTree.Solves t2992 goal := N2992.conclusion
theorem solve2991 : AffineWireTree.Solves t2991 goal := AffineWireTree.combine t2991 l2991 goal solve2992 solve2993
theorem solve2990 : AffineWireTree.Solves t2990 goal := N2990.conclusion
theorem solve2989 : AffineWireTree.Solves t2989 goal := N2989.conclusion
theorem solve2988 : AffineWireTree.Solves t2988 goal := AffineWireTree.combine t2988 l2988 goal solve2989 solve2990
theorem solve2987 : AffineWireTree.Solves t2987 goal := N2987.conclusion
theorem solve2986 : AffineWireTree.Solves t2986 goal := N2986.conclusion
theorem solve2985 : AffineWireTree.Solves t2985 goal := N2985.conclusion
theorem solve2984 : AffineWireTree.Solves t2984 goal := AffineWireTree.combine t2984 l2984 goal solve2985 solve2986
theorem solve2983 : AffineWireTree.Solves t2983 goal := AffineWireTree.combine t2983 l2983 goal solve2984 solve2987
theorem solve2982 : AffineWireTree.Solves t2982 goal := AffineWireTree.combine t2982 l2982 goal solve2983 solve2988
theorem solve2981 : AffineWireTree.Solves t2981 goal := N2981.conclusion
theorem solve2980 : AffineWireTree.Solves t2980 goal := N2980.conclusion
theorem solve2979 : AffineWireTree.Solves t2979 goal := AffineWireTree.combine t2979 l2979 goal solve2980 solve2981
theorem solve2978 : AffineWireTree.Solves t2978 goal := N2978.conclusion
theorem solve2977 : AffineWireTree.Solves t2977 goal := AffineWireTree.combine t2977 l2977 goal solve2978 solve2979
theorem solve2976 : AffineWireTree.Solves t2976 goal := N2976.conclusion
theorem solve2975 : AffineWireTree.Solves t2975 goal := N2975.conclusion
theorem solve2974 : AffineWireTree.Solves t2974 goal := N2974.conclusion
theorem solve2973 : AffineWireTree.Solves t2973 goal := AffineWireTree.combine t2973 l2973 goal solve2974 solve2975
theorem solve2972 : AffineWireTree.Solves t2972 goal := AffineWireTree.combine t2972 l2972 goal solve2973 solve2976
theorem solve2971 : AffineWireTree.Solves t2971 goal := AffineWireTree.combine t2971 l2971 goal solve2972 solve2977
theorem solve2970 : AffineWireTree.Solves t2970 goal := N2970.conclusion
theorem solve2969 : AffineWireTree.Solves t2969 goal := AffineWireTree.combine t2969 l2969 goal solve2970 solve2971
theorem solve2968 : AffineWireTree.Solves t2968 goal := N2968.conclusion
theorem solve2967 : AffineWireTree.Solves t2967 goal := N2967.conclusion
theorem solve2966 : AffineWireTree.Solves t2966 goal := N2966.conclusion
theorem solve2965 : AffineWireTree.Solves t2965 goal := N2965.conclusion
theorem solve2964 : AffineWireTree.Solves t2964 goal := AffineWireTree.combine t2964 l2964 goal solve2965 solve2966
theorem solve2963 : AffineWireTree.Solves t2963 goal := N2963.conclusion
theorem solve2962 : AffineWireTree.Solves t2962 goal := AffineWireTree.combine t2962 l2962 goal solve2963 solve2964
theorem solve2961 : AffineWireTree.Solves t2961 goal := AffineWireTree.combine t2961 l2961 goal solve2962 solve2967
theorem solve2960 : AffineWireTree.Solves t2960 goal := AffineWireTree.combine t2960 l2960 goal solve2961 solve2968
theorem solve2959 : AffineWireTree.Solves t2959 goal := AffineWireTree.combine t2959 l2959 goal solve2960 solve2969
theorem solve2958 : AffineWireTree.Solves t2958 goal := N2958.conclusion
theorem solve2957 : AffineWireTree.Solves t2957 goal := N2957.conclusion
theorem solve2956 : AffineWireTree.Solves t2956 goal := N2956.conclusion
theorem solve2955 : AffineWireTree.Solves t2955 goal := N2955.conclusion
theorem solve2954 : AffineWireTree.Solves t2954 goal := AffineWireTree.combine t2954 l2954 goal solve2955 solve2956
theorem solve2953 : AffineWireTree.Solves t2953 goal := AffineWireTree.combine t2953 l2953 goal solve2954 solve2957
theorem solve2952 : AffineWireTree.Solves t2952 goal := AffineWireTree.combine t2952 l2952 goal solve2953 solve2958
theorem solve2951 : AffineWireTree.Solves t2951 goal := N2951.conclusion
theorem solve2950 : AffineWireTree.Solves t2950 goal := N2950.conclusion
theorem solve2949 : AffineWireTree.Solves t2949 goal := N2949.conclusion
theorem solve2948 : AffineWireTree.Solves t2948 goal := AffineWireTree.combine t2948 l2948 goal solve2949 solve2950
theorem solve2947 : AffineWireTree.Solves t2947 goal := AffineWireTree.combine t2947 l2947 goal solve2948 solve2951
theorem solve2946 : AffineWireTree.Solves t2946 goal := AffineWireTree.combine t2946 l2946 goal solve2947 solve2952
theorem solve2945 : AffineWireTree.Solves t2945 goal := AffineWireTree.combine t2945 l2945 goal solve2946 solve2959
theorem solve2944 : AffineWireTree.Solves t2944 goal := AffineWireTree.combine t2944 l2944 goal solve2945 solve2982
theorem solve2943 : AffineWireTree.Solves t2943 goal := N2943.conclusion
theorem solve2942 : AffineWireTree.Solves t2942 goal := N2942.conclusion
theorem solve2941 : AffineWireTree.Solves t2941 goal := AffineWireTree.combine t2941 l2941 goal solve2942 solve2943
theorem solve2940 : AffineWireTree.Solves t2940 goal := N2940.conclusion
theorem solve2939 : AffineWireTree.Solves t2939 goal := N2939.conclusion
theorem solve2938 : AffineWireTree.Solves t2938 goal := N2938.conclusion
theorem solve2937 : AffineWireTree.Solves t2937 goal := AffineWireTree.combine t2937 l2937 goal solve2938 solve2939
theorem solve2936 : AffineWireTree.Solves t2936 goal := AffineWireTree.combine t2936 l2936 goal solve2937 solve2940
theorem solve2935 : AffineWireTree.Solves t2935 goal := AffineWireTree.combine t2935 l2935 goal solve2936 solve2941
theorem solve2934 : AffineWireTree.Solves t2934 goal := N2934.conclusion
theorem solve2933 : AffineWireTree.Solves t2933 goal := AffineWireTree.combine t2933 l2933 goal solve2934 solve2935
theorem solve2932 : AffineWireTree.Solves t2932 goal := N2932.conclusion
theorem solve2931 : AffineWireTree.Solves t2931 goal := AffineWireTree.combine t2931 l2931 goal solve2932 solve2933
theorem solve2930 : AffineWireTree.Solves t2930 goal := AffineWireTree.combine t2930 l2930 goal solve2931 solve2944
theorem solve2929 : AffineWireTree.Solves t2929 goal := AffineWireTree.combine t2929 l2929 goal solve2930 solve2991
theorem solve2928 : AffineWireTree.Solves t2928 goal := AffineWireTree.combine t2928 l2928 goal solve2929 solve2996
theorem solve2927 : AffineWireTree.Solves t2927 goal := AffineWireTree.combine t2927 l2927 goal solve2928 solve3013
theorem solve2926 : AffineWireTree.Solves t2926 goal := N2926.conclusion
theorem solve2925 : AffineWireTree.Solves t2925 goal := N2925.conclusion
theorem solve2924 : AffineWireTree.Solves t2924 goal := AffineWireTree.combine t2924 l2924 goal solve2925 solve2926
theorem solve2923 : AffineWireTree.Solves t2923 goal := N2923.conclusion
theorem solve2922 : AffineWireTree.Solves t2922 goal := N2922.conclusion
theorem solve2921 : AffineWireTree.Solves t2921 goal := AffineWireTree.combine t2921 l2921 goal solve2922 solve2923
theorem solve2920 : AffineWireTree.Solves t2920 goal := AffineWireTree.combine t2920 l2920 goal solve2921 solve2924
theorem solve2919 : AffineWireTree.Solves t2919 goal := N2919.conclusion
theorem solve2918 : AffineWireTree.Solves t2918 goal := N2918.conclusion
theorem solve2917 : AffineWireTree.Solves t2917 goal := AffineWireTree.combine t2917 l2917 goal solve2918 solve2919
theorem solve2916 : AffineWireTree.Solves t2916 goal := N2916.conclusion
theorem solve2915 : AffineWireTree.Solves t2915 goal := N2915.conclusion
theorem solve2914 : AffineWireTree.Solves t2914 goal := AffineWireTree.combine t2914 l2914 goal solve2915 solve2916
theorem solve2913 : AffineWireTree.Solves t2913 goal := AffineWireTree.combine t2913 l2913 goal solve2914 solve2917
theorem solve2912 : AffineWireTree.Solves t2912 goal := AffineWireTree.combine t2912 l2912 goal solve2913 solve2920
theorem solve2911 : AffineWireTree.Solves t2911 goal := N2911.conclusion
theorem solve2910 : AffineWireTree.Solves t2910 goal := N2910.conclusion
theorem solve2909 : AffineWireTree.Solves t2909 goal := N2909.conclusion
theorem solve2908 : AffineWireTree.Solves t2908 goal := AffineWireTree.combine t2908 l2908 goal solve2909 solve2910
theorem solve2907 : AffineWireTree.Solves t2907 goal := AffineWireTree.combine t2907 l2907 goal solve2908 solve2911
theorem solve2906 : AffineWireTree.Solves t2906 goal := N2906.conclusion
theorem solve2905 : AffineWireTree.Solves t2905 goal := AffineWireTree.combine t2905 l2905 goal solve2906 solve2907
theorem solve2904 : AffineWireTree.Solves t2904 goal := AffineWireTree.combine t2904 l2904 goal solve2905 solve2912
theorem solve2903 : AffineWireTree.Solves t2903 goal := AffineWireTree.combine t2903 l2903 goal solve2904 solve2927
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
    have v2 : Valid t2 x := by
      refine push_valid 38 t1 ⟨l1, false⟩ x v1 ?_
      change 0 ≤ evalLinear l1 x
      rw [e1]
      exact hpos 4412 (by decide)
    have e2 : evalLinear l2 x = signedMass w 3469 := eval_mask w 3469 l2 (by decide +kernel)
    have v1746 : Valid t1746 x := by
      refine push_valid 38 t2 ⟨negLinear l2, true⟩ x v2 ?_
      change 0 < evalLinear (negLinear l2) x
      rw [evalLinear_neg, e2]
      exact neg_pos.mpr (hneg 3469 (by decide))
    have e1746 : evalLinear l1746 x = signedMass w 4920 := eval_mask w 4920 l1746 (by decide +kernel)
    have v2172 : Valid t2172 x := by
      refine push_valid 38 t1746 ⟨negLinear l1746, true⟩ x v1746 ?_
      change 0 < evalLinear (negLinear l1746) x
      rw [evalLinear_neg, e1746]
      exact neg_pos.mpr (hneg 4920 (by decide))
    have e2172 : evalLinear l2172 x = signedMass w 3406 := eval_mask w 3406 l2172 (by decide +kernel)
    have v2770 : Valid t2770 x := by
      refine push_valid 38 t2172 ⟨negLinear l2172, true⟩ x v2172 ?_
      change 0 < evalLinear (negLinear l2172) x
      rw [evalLinear_neg, e2172]
      exact neg_pos.mpr (hneg 3406 (by decide))
    have e2770 : evalLinear l2770 x = signedMass w 3417 := eval_mask w 3417 l2770 (by decide +kernel)
    have v2902 : Valid t2902 x := by
      refine push_valid 38 t2770 ⟨negLinear l2770, true⟩ x v2770 ?_
      change 0 < evalLinear (negLinear l2770) x
      rw [evalLinear_neg, e2770]
      exact neg_pos.mpr (hneg 3417 (by decide))
    have e2902 : evalLinear l2902 x = signedMass w 5767 := eval_mask w 5767 l2902 (by decide +kernel)
    have v2903 : Valid t2903 x := by
      refine push_valid 38 t2902 ⟨l2902, false⟩ x v2902 ?_
      change 0 ≤ evalLinear l2902 x
      rw [e2902]
      exact hpos 5767 (by decide)
    exact solve2903 x (fun j => hw.nonneg _) (weights_mass w hw) v2903
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H4_R1.H1 := W113Vega13.PhysicalCase.solution
