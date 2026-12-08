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
def t3026 := AffineClosure.negative t2902 l2902
def l3026 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t3027 := AffineClosure.positive t3026 l3026
def l3027 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,-1,1]
def t3028 := AffineClosure.positive t3027 l3027
def l3028 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,1,-1,1]
def t3029 := AffineClosure.positive t3028 l3028
def l3029 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t3030 := AffineClosure.positive t3029 l3029
def t3031 := AffineClosure.negative t3029 l3029
def l3031 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t3032 := AffineClosure.positive t3031 l3031
def t3033 := AffineClosure.negative t3031 l3031
def t3034 := AffineClosure.negative t3028 l3028
def l3034 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,1]
def t3035 := AffineClosure.positive t3034 l3034
def l3035 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,1,-1,1]
def t3036 := AffineClosure.positive t3035 l3035
def l3036 : Linear 13 := ![-1,-1,1,-1,1,1,1,-1,-1,1,-1,-1,-1]
def t3037 := AffineClosure.positive t3036 l3036
def t3038 := AffineClosure.negative t3036 l3036
def t3039 := AffineClosure.negative t3035 l3035
def t3040 := AffineClosure.negative t3034 l3034
def l3040 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t3041 := AffineClosure.positive t3040 l3040
def t3042 := AffineClosure.negative t3040 l3040
def t3043 := AffineClosure.negative t3027 l3027
def l3043 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t3044 := AffineClosure.positive t3043 l3043
def t3045 := AffineClosure.negative t3043 l3043
def t3046 := AffineClosure.negative t3026 l3026
def l3046 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t3047 := AffineClosure.positive t3046 l3046
def l3047 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t3048 := AffineClosure.positive t3047 l3047
def l3048 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,1,-1,1]
def t3049 := AffineClosure.positive t3048 l3048
def t3050 := AffineClosure.negative t3048 l3048
def l3050 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,1]
def t3051 := AffineClosure.positive t3050 l3050
def t3052 := AffineClosure.negative t3050 l3050
def l3052 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t3053 := AffineClosure.positive t3052 l3052
def l3053 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t3054 := AffineClosure.positive t3053 l3053
def l3054 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t3055 := AffineClosure.positive t3054 l3054
def t3056 := AffineClosure.negative t3054 l3054
def l3056 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t3057 := AffineClosure.positive t3056 l3056
def t3058 := AffineClosure.negative t3056 l3056
def t3059 := AffineClosure.negative t3053 l3053
def l3059 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,1,-1,-1,-1]
def t3060 := AffineClosure.positive t3059 l3059
def l3060 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,1]
def t3061 := AffineClosure.positive t3060 l3060
def t3062 := AffineClosure.negative t3060 l3060
def t3063 := AffineClosure.negative t3059 l3059
def t3064 := AffineClosure.negative t3052 l3052
def l3064 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,1,-1,-1,1]
def t3065 := AffineClosure.positive t3064 l3064
def l3065 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,1,-1,-1,-1]
def t3066 := AffineClosure.positive t3065 l3065
def l3066 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t3067 := AffineClosure.positive t3066 l3066
def t3068 := AffineClosure.negative t3066 l3066
def t3069 := AffineClosure.negative t3065 l3065
def t3070 := AffineClosure.negative t3064 l3064
def t3071 := AffineClosure.negative t3047 l3047
def l3071 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,1,-1,-1]
def t3072 := AffineClosure.positive t3071 l3071
def t3073 := AffineClosure.negative t3071 l3071
def t3074 := AffineClosure.negative t3046 l3046
def l3074 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t3075 := AffineClosure.positive t3074 l3074
def l3075 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t3076 := AffineClosure.positive t3075 l3075
def l3076 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t3077 := AffineClosure.positive t3076 l3076
def t3078 := AffineClosure.negative t3076 l3076
def t3079 := AffineClosure.negative t3075 l3075
def t3080 := AffineClosure.negative t3074 l3074
def l3080 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t3081 := AffineClosure.positive t3080 l3080
def t3082 := AffineClosure.negative t3080 l3080
def l3082 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t3083 := AffineClosure.positive t3082 l3082
def t3084 := AffineClosure.negative t3082 l3082
def l3084 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3085 := AffineClosure.positive t3084 l3084
def t3086 := AffineClosure.negative t3084 l3084
def l3086 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t3087 := AffineClosure.positive t3086 l3086
def t3088 := AffineClosure.negative t3086 l3086
end W113Vega13.C00

namespace W113Vega13.C00.N3030
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3030
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3030.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x26bbc,0x1000100121100,[.raw 2 0x1fdf75f 12 0x12c0201340132012e020708]⟩,⟨2,53676,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,97997,0x101201010001,[.raw 2 0x377ddfd 14 0x1350201340130012e022402030a]⟩,⟨2,53545,0x102101010001,[.raw 2 0x37dddfd 12 0x1350201340130012e020308]⟩,⟨2,17052,0x112101010001,[.raw 2 0x35dddfd 12 0x1350134012e060130020304]⟩,⟨2,14911,0x1010110121100,[.raw 2 0x1dd775f 12 0x134012e012c020708013202]⟩,⟨2,3906,0x110101010021,[.raw 2 0x35dddfd 14 0x1340132012e0224080130020304]⟩,⟨2,39962,0x101001020011,[.raw 2 0x377dff5 12 0x132020134012e012c020708]⟩,⟨2,0x22886,0x1001010100120,[.raw 2 0x1f777df 14 0x1300201340132012e022402030a]⟩,⟨2,83488,0x1001100111200,[.raw 2 0x1f5f57f 27 0xa350534053205300f2c0220021802160214020e0a031417012e02]⟩,⟨2,0x1c01a,0x101001010021,[.raw 2 0x377ddfd 14 0x1320201340130012e022402030a]⟩,⟨2,11487,0x1002010100110,[.raw 2 0x1ff77d7 12 0x1300201350134012e020308]⟩,⟨2,58134,0x110101011201,[.raw 2 0x35ddd7d 14 0x1350134022e012c02030a013002]⟩,⟨2,74922,0x100101211000,[.raw 2 0x37ddd7f 25 0x1310205341930192f1e2e192c012a121d1c160815080f5f15]⟩,⟨2,76108,0x110011000211,[.raw 2 0x35f5ff5 27 0x12e020a350534053205300f2c0220021802160214020e0a031417]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3030.length) := [(17125,0,0),(34341,0,1),(36600,0,2),(33565,0,3),(34203,0,4),(33483,0,5),(34109,0,6),(33219,0,7),(36265,0,8),(33018,0,9),(34993,0,10),(34454,0,11),(34012,0,12),(0x1d767f,0,46),(17302,1,1),(33677,1,2),(34807,1,3),(34488,1,4),(35000,1,5),(34764,1,6),(35054,1,7),(33868,1,8),(35069,1,9),(34348,1,10),(34417,1,11),(34647,1,12),(16848,2,2),(35193,2,3),(35519,2,4),(34279,2,5),(34393,2,6),(35003,2,7),(33230,2,8),(35115,2,9),(33579,2,10),(34628,2,11),(34108,2,12),(16997,3,3),(34037,3,4),(34384,3,5),(34464,3,6),(34044,3,7),(35366,3,8),(33957,3,9),(34956,3,10),(34385,3,11),(34531,3,12),(0x109200,3,13),(0x388f1,3,15),(0x936e3,3,16),(0x1ceb39,3,36),(68789,3,40),(0x31d351,3,44),(0x1c7f1a,3,46),(0x2b2492,3,50),(17125,4,4),(34128,4,5),(34400,4,6),(33924,4,7),(35509,4,8),(33846,4,9),(34798,4,10),(34215,4,11),(34181,4,12),(17360,5,5),(34362,5,6),(34392,5,7),(34493,5,8),(34350,5,9),(34796,5,10),(34867,5,11),(35089,5,12),(17039,6,6),(34208,6,7),(34287,6,8),(34146,6,9),(34650,6,10),(35249,6,11),(35143,6,12),(16984,7,7),(35137,7,8),(33832,7,9),(35026,7,10),(34887,7,11),(35001,7,12),(0x1c1ce1,7,36),(0x3f103,7,47),(0x304fcf,7,49),(0x126674,7,53),(16452,8,8),(35284,8,9),(33621,8,10),(34860,8,11),(34547,8,12),(16855,9,9),(35124,9,10),(35035,9,11),(35082,9,12),(0x48d4e,9,49),(17072,10,10),(34567,10,11),(34607,10,12),(16669,11,11),(33702,11,12),(17073,12,12),(0x25c391,12,44),(0x50c606,12,46),(0x1af27,13,47),(0x1da5f,13,51),(0x2454e,14,47),(0x6491c,14,49),(0x26890,15,47),(81894,16,47),(0x95a50,16,49),(0x3323c,16,51),(0x65eb1,18,46),(0x325ed,18,47),(0x34187,18,49),(9726,19,47),(0x1bbca,22,24),(30932,23,50),(0x6d378,23,52),(0x8ffb2,24,36),(88242,24,49),(0x21e83,24,51),(22885,26,49),(94024,31,49),(0x24734,31,50),(0x85019,32,36),(0xbb970,35,48),(24530,36,38),(0x34777,36,43),(0x442ff7,36,46),(0x5186e,36,47),(0x1e1498,36,50),(0x73561,36,52),(15472,38,44),(19218,39,44),(20070,39,51),(28027,40,43),(21615,40,44),(44771,40,46),(88540,40,51),(24920,40,52),(0x52516,43,44),(0x34e82,43,47),(0xa1896,43,49),(0x5bf53,43,51),(0x10a33d,44,44),(0x1eaa65,44,50),(0xba7ff,44,52),(0xae146,46,53),(95953,47,47),(0xb7015,47,48),(0xdc05e,47,53),(0x1c88c,48,48),(0x2d128,48,49),(0x4cd56,49,50),(0x22d256,49,53),(0x23d66c,50,51),(0x103148,50,53),(10647,52,52),(0xbf616,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(714,![1,4,-6,4,8,-12,-26,-13,-16,-16,-2,40,29]),(0x1a1cb,![0,1,-3,0,1,-3,-2,1,4,2,-1,0,-1]),(677,![40,-21,26,-3,16,-23,-9,-13,11,-14,-9,-2,-19]),(880,![39,-14,-37,23,21,9,5,24,-40,29,-21,-1,-3])]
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
theorem conclusion : AffineWireTree.Solves t3030 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3030

namespace W113Vega13.C00.N3032
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3032
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3032.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2147efe5f0a4ff6468,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0xcecbc7954b68be5ea,0x1001010101120,[.raw 2 0x1f7775f 14 0x13002030401340132012e022408]⟩,⟨2,0xcdc62f8c8cd660a02,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x937f7e5e7552430a,0x1000100121100,[.raw 2 0x1fdf75f 12 0x12c0201340132012e020708]⟩,⟨2,0x4bc703207a15fdfea,0x1001010100120,[.raw 2 0x1f777df 14 0x1300201340132012e022402030a]⟩,⟨2,0x69aa3d51a42d15f96,0x110101010021,[.raw 2 0x35dddfd 14 0x1340132012e0224080130020304]⟩,⟨2,0x174d5991ba2d6db35c,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0x3a1162ddf7dc7683a,0x101101010021,[.raw 2 0x375ddfd 19 0xa3205300a24021f041d021802120f0f013502]⟩,⟨2,0x8a08c287c9ebd04be,0x100101211000,[.raw 2 0x37ddd7f 26 0x1310237363730372f372e032a341d081a60161e151e0f02bb15]⟩,⟨2,0xb9542ea527f475ac8,0x100101211001,[.raw 2 0x37ddd7d 12 0x13102000401340130012e06]⟩,⟨2,0x42ffb2d2b3f1af196,0x1011010200110,[.raw 2 0x1d77fd7 12 0x1340130012e060131020004]⟩,⟨2,0x2e8634d972a335880,0x1011010200111,[.raw 2 0x1d77fd5 26 0x37363730372f372e032a341d081a60161e151e0f02bb15013102]⟩,⟨2,0x14ef4e0718b643582a,0x101001010021,[.raw 2 0x377ddfd 17 0x132021e35192c01290a240a1f0c143c0d]⟩,⟨2,0xa8a9b4736db50cf48,0x1010110101120,[.raw 2 0x1dd775f 17 0x1e35192c01290a240a1f0c143c0d013202]⟩,⟨2,0x936b93c3d2d50b30,0x1010110121100,[.raw 2 0x1dd775f 25 0x53505340533052f052e0a240220021f0418020f0f15013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3032.length) := [(0x8c66ee3ca2b304d02,0,40),(0x657970529db84ff018,3,15),(0x61790bd15e63532a90,3,16),(0x1441cdd5e2df547598,3,18),(0x1071a8642fb4bb5374,12,33),(0xfc604f88752ab22e4,12,43),(0x1eb40b7fbae840ed58,12,47),(0x20af1cd7985193916f4,12,50),(0xedf699801887d54b8,13,47),(0x73770cf5ad5116068,14,22),(0x786a223203a6531c,14,36),(0x1df54adcf52bfbb7d6,14,47),(0x3dec480e70e0f66f5e,14,49),(0x14c41835d4ee9b3158,14,50),(0x3279a981b1088a094,14,51),(0x327b00e5f5fa4595e6,14,53),(0x62f090b4ab95974828,16,44),(0x65542d77e0804823e,16,47),(0x852ff38b385e9e715c,18,46),(0x1d07668342b04ed154,18,47),(0x5ae96321d926c89f06,18,49),(0x193cd4c0d8844504a,18,51),(0x5d3324bb490d96a6ce,18,53),(0x18ce93fb423c4036b4,20,47),(0xa8f82a8d975e7dab0,20,53),(0x9fe6bcf4fe0b1842c,22,24),(0x2e09339429e85f2c18,22,36),(0x247382dc1b7818eef0,22,47),(0xbe9fd8d67cfe52f7e,22,48),(0x2245ba5a86781a8b66,22,53),(0x65542d77e0804823e,23,47),(0x3055f7194e40d85028,24,47),(0x60ec5b8557824a7286,24,49),(0x571e7635222ecec37e,24,50),(0x193cd4c0d8844504a,24,51),(0x85769c6d1d3b2dc0ae,24,52),(0x49dfc99c5b5cbbe508,24,54),(0x39b73986ebc3d4b448,27,36),(0x193cd4c0d8844504a,27,51),(0x69002481ec8135746,27,53),(0x47a79244fadd78b7e,27,54),(0x5c24060efe6c19a14,29,47),(0x5358791800a13d2b2c,29,50),(0x266659e19493951254,29,54),(0x52b5f7a139ac937c04,31,36),(0x1deb85eb225806d78,31,40),(0x65868788ceb5c6446,31,47),(0xfb53f2c8d080b5624,31,53),(0x5c621756e3d3f59b8,31,54),(0xa45406e6b9324490e0,32,36),(0x46b989ba85530df90,36,38),(0x331dcabba3b8cb06e,36,40),(0xf332eda0f2a465f15c,36,46),(0x30600356845b9ca0c,38,52),(0x26d18b49f1e7a5339,39,52),(0xd976f3904c30d5e52,40,44),(0x48f96b031cad35cdc,40,47),(0x11115fbf3d82ad8bbb,40,50),(0x21bef300aab9426c,40,54),(0x2bed75d9ea41e10d9a,43,44),(0x55ddfd85bf23cafe5b,44,44),(0x53966487ce0c4c1a5c,44,47),(0x2237ce2eb1fd5343833,44,50),(0x7e3027c43a9559172,45,52),(0x3f1813e21d4aac8b9,48,51),(0x1d4d33319d65ec615d,48,53),(0xb1e4e5f49513848e5,49,52),(0xce97b13d3bbb70c933,50,50),(0x3f1813e21d4aac8b9,50,51),(0x423e2598b438c9c87e,50,52),(0x68960ae147658e11cd,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x31e1416632305830,![9,-20,13,6,6,-13,17,-17,-26,-15,4,17,40]),(0x7fd92e2731ecba21c,![3,1,0,3,4,-3,-2,1,1,-3,0,-2,0]),(0x2889119cff54323260,![2,-1,-4,-1,1,-1,2,-1,1,2,2,2,-1])]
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
theorem conclusion : AffineWireTree.Solves t3032 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3032

namespace W113Vega13.C00.N3033
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3033
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3033.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x572b003a48a398f3cf0,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x4160f53474183f8482c,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0xeb95972198c041c948,0x110101010021,[.raw 2 0x35dddfd 14 0x1340132012e0224080130020304]⟩,⟨2,0x23816af0f22a628aef6,0x1001010100120,[.raw 2 0x1f777df 12 0x1300201360133012b022408]⟩,⟨2,0x25e407786163f8950b4,0x1001010101120,[.raw 2 0x1f7775f 14 0x13002030401340132012e022408]⟩,⟨2,0x227dae78a72e2d97332,0x101101010021,[.raw 2 0x375ddfd 19 0xa3205300a24021f041d021802120f0f013502]⟩,⟨2,0x389d724fb47e8894e64,0x100101211000,[.raw 2 0x37ddd7f 25 0x1310205341930192f1e2e192c012a121d1c160815080f5f15]⟩,⟨2,0x5008c930f3b498ce228,0x101001010021,[.raw 2 0x377ddfd 17 0x132021e35192c01290a240a1f0c143c0d]⟩,⟨2,0x79401ea79c6759000a,0x100101211001,[.raw 2 0x37ddd7d 12 0x13102000401340130012e06]⟩,⟨2,0x524b72b641e0a040626,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0x1928fdf69949c8f9272,0x1011010200110,[.raw 2 0x1d77fd7 12 0x1340130012e060131020004]⟩,⟨2,0x1ff5179f4949284e65c,0x1010110101120,[.raw 2 0x1dd775f 17 0x1e35192c01290a240a1f0c143c0d013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3033.length) := [(0x216dcb9a99efdf1d7b54,3,16),(0x3f51fbef2c3e2c60adc,12,22),(0xced0917b37003bb8e38,12,32),(0x266df51ecb461b93e5a2,12,47),(0x89e48b451c3c6bdf6d32,12,50),(0x492e551dcc831fb190a,13,44),(0x1043a4c4f7e168469d4,13,47),(0x4325bcce20cf1fd7bec,14,35),(0xb72f9e9c82a01ef7e0,14,44),(0x11b82334a617be55008,14,47),(0xdad1e396486958ed068,14,49),(0x6b2c363465ba66ef708,14,50),(0xaa6f1ad5f6bebd3da4,16,31),(0x1411acf57c1435f548ca,16,44),(0x1c052dd7a2ae36fdacc,18,32),(0x162e194d10282aeaf4e0,18,46),(0xb9d1e4bbbff7896292c,18,47),(0x13cfd5e91996d9413f9e,18,49),(0x94728f97d79496ca7c,18,50),(0x1ae78c1ca94c303b062,18,51),(0x11831a43a4f2d8a1c43c,18,53),(0x1cf10e6d68bc0da2f7e,20,50),(0x2c765b619417d285d58,22,24),(0x81e5e4a17c296d5dd9e,22,47),(0xdcc2d960b137782cc0,22,54),(0x15b155a8b5b5fc44156,23,52),(0x18ee462f96c381f8554,24,34),(0x62f3e2f6b069a080512,24,44),(0xcfe1c773fea30c0e6fa,24,47),(0xde9e08a4fd25a0fe734,24,49),(0xee48109356fbde899e8,24,50),(0x275eaf3474adf13730c,24,51),(0x1ba07011b5e84d153744,24,52),(0x79113c2024b18f6b52,24,53),(0x30295685f6fdf2f4494,26,36),(0x70225d3bcb090e12cf6,26,47),(0x23f2efd0f5954f522b44,27,36),(0x32913bbbf7f22d0e718,27,49),(0x5070746ac1262e07ade,27,51),(0x20c73aa45eec1cac192,27,53),(0x7d1e72f0fcbf99d11dc,28,36),(0x10268053da669335b0e,28,52),(0x47969b1e20edad7ea,29,40),(0x453d07ca5a0c91bc588,29,47),(0x15ae2053a51bb6ae296,29,50),(0x1ae78c1ca94c303b062,29,51),(0x406009bf73d14808042,29,52),(0x43da548708ef9a40b50,31,31),(0x8c112b6cd5847c572,31,40),(0xc3e746306c4300147b8,31,47),(0x68076ee9120eb44474a,31,53),(0x8edf70af4020a0fc,31,54),(0x89f09b6b00f75a7dcfc,32,36),(0x2118cb6fbd98dae5f06,33,54),(0x19e6fe43516915770f8,36,38),(0x10d0b791e9cf9e24e3d4,36,43),(0x1b36ae385ca6e6a67da0,36,46),(0x764dd982d91769e9aa,38,44),(0x6a2593f96ec070a151,39,44),(0x6a138b7b581401ecb7,39,50),(0x3f07d5184d8e39c744,40,52),(0x6d74ea74e54b5facea,42,54),(0xe1ec138ad44f64d16e2,43,44),(0x58b4de194338dd0d828,44,48),(0x9c9157e33e35e1813b7,44,54),(0x27f41ff48fae2363e02,45,48),(0xd078821e0f781e959e,45,52),(0xaa625d73ee6e3b51ec,47,47),(0x1b4ebe531790552faf3,48,51),(0x1ce43fa8391ca5fb7eba,50,52),(0x637fba014882bab0148,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x5c1c14b98395917ad78,![2,0,0,2,1,-2,1,-1,-2,-2,1,1,4]),(0x2789fb7b26156b09c8,![2,3,-1,4,3,-2,-4,2,0,-1,2,-4,-3]),(0x41053e257af1246934,![9,-13,-22,-1,40,-13,15,-27,15,-1,-22,15,-20]),(0x2876d32c8f3df79c528,![0,1,-3,0,-1,-1,1,0,-1,4,4,1,0])]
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
theorem conclusion : AffineWireTree.Solves t3033 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3033

namespace W113Vega13.C00.N3037
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3037
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3037.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x8966e49759266383d2,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x7c0ef050eb456beb60,0x1001010100120,[.raw 2 0x1f777df 12 0x1300201320224020a020308]⟩,⟨2,0x487cbab61bb9493c60,0x1001010101120,[.raw 2 0x1f7775f 12 0x13002030401320224020a06]⟩,⟨2,0x1a3c2f4e3c5a03a2fe,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x942e9ebc19bb24d0ae,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020132020a020706]⟩,⟨2,0x1de2856d6ae3056c5c,0x1010110121100,[.raw 2 0x1dd775f 28 0x2f73601af2c032a042903286424461f3c1d3c181e1403c215013202]⟩,⟨2,0x2ddbd5e33502697536,0x1000110121100,[.raw 2 0x1fd775f 29 0xa36053505340531052f0f2c1424041f04190a18020f2d170132020a04]⟩,⟨2,0x188b4d993dad9e0f64,0x1001010120001,[.raw 2 0x1f777fd 25 0x12f020a3705360f35053305320a310421021f021d02141415]⟩,⟨2,0xa592881db8b2fa02c8,0x101001010021,[.raw 2 0x377ddfd 19 0x132020536052d1424021f021604140210140f]⟩,⟨2,0x4903ffa99232777a62,0x110101011021,[.raw 2 0x35ddd7d 12 0x1320224020a020308013002]⟩,⟨2,0x9cf817c41666af7c4,0x1010110101120,[.raw 2 0x1dd775f 19 0x536052d1424021f021604140210140f013202]⟩,⟨2,0x3fd6d03247b6b0a13c,0x100101211000,[.raw 2 0x37ddd7f 23 0x1310219361930192f0a2e0a2c022a06210e1d18165513]⟩,⟨2,0x6cb0840ae7c10778ee,0x100101211001,[.raw 2 0x37ddd7d 10 0x1310200040130020a04]⟩,⟨2,0x19d0e51bf026884a1c,0x1110110001210,[.raw 2 0x15d7f77 8 0x135020137020004]⟩,⟨2,0x474bec285089c6a56c,0x110101020110,[.raw 2 0x35ddfd7 27 0xa3705360f350534052e052d052c0a240220081d1415012f020304]⟩,⟨2,0x695cb913dc46e84b34,0x1011010200111,[.raw 2 0x1d77fd5 23 0x19361930192f0a2e0a2c022a06210e1d18165513013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3037.length) := [(0x2fc899a014839f44610,3,14),(0x7ba7d98d881b058bc8,3,15),(0x235089e3fdb3bb6fa74,3,16),(0x466d48a57f1b79f73e,3,40),(0x86d29a5b6c5e53bd2,3,42),(0xbe82d5ca2a373a774ca,3,53),(0x373890fa6b9e07e5b6c,12,14),(0x34b94a9b5defbe5e544,12,52),(0x90b78333053901b20,14,22),(0x3e0de72c6e50481d3c4,14,35),(0x5fd563e02ac41cc216c,14,36),(0xc640893b528d4af280,14,49),(0xbeffda2b8c6ffb109c,14,51),(0x201d95c8ba327c9fb32,16,52),(0x1bfa106509d679056a6,18,44),(0xf5203c9053eb425f0,18,47),(0x17a0c03bce48c96a3d0,18,49),(0x16261ebef9af26887d2,18,54),(0x31decbf4eb7a724a0c,20,20),(0x1732e3f142be2c4b8,20,39),(0x1b5415b83f023d1e8,22,22),(0x81cf4827b88d54da,22,40),(0x5f02908cab6b606b8,22,44),(0x1a43ffd5d634c53fb0c,22,47),(0xa44743d02b80d35648,22,48),(0x7f4d4b94c2e698a778,23,47),(0xa45f5218062cc9b30,23,55),(0x70ea94b18ed3ceb1e4,24,29),(0x86d513bd766a5bf9c,24,40),(0x14d83e886386b308b50,24,47),(0x38299a561d7b10072ce,24,49),(0xdf7a44f898afbf3882,24,51),(0x3617b7dad7aa91d74,25,40),(0x281c03e4a7b9f7144,26,40),(0x9b3376189299445582,26,44),(0x195a769f3c99f2b4c74,27,36),(0x311b3e6bcc1034634dc,28,36),(0xbf934b0f6b19c7240,29,29),(0x1c6aff6adb4b042b04,29,31),(0x14f1333640a2fe410b8,29,36),(0x94c3e51e55d825758,30,40),(0x11f140ed27fc7d32118,31,36),(0x2ad456493909d90b580,32,36),(0x308032046897db0010,34,39),(0x3533d631b92bdb001a,35,52),(0x10f1fb0f7d1326de2e2,35,53),(0x2f5b18ad20a91d6b4e,36,38),(0x44994f86cfc9fb8da6a,36,55),(0xf202571e4dc1bd979,39,47),(0x14abf6bbe5618934e2,39,48),(0x1650452626b4dda3e0,39,49),(0x392531984addb88eb3,39,55),(0x2e58c06b3a7f7f29d,40,40),(0x31a2b3c2a8130b382,40,49),(0xb0127c7d9abacb0b71,40,50),(0x419d16fb5c847d560f,40,52),(0x1e23a38e742afc0d11,40,54),(0x2ac5a54b266e9135ea6,43,44),(0x6c1a034504c79528278,44,50),(0x72380466526f645a1ff,44,52),(0x6380234ffc802b3c5ce,44,54),(0x33a4e2c4ae9e84852e,47,47),(0x2109cc89057eadc7117,47,48),(0xcabb85482ff4614031,48,48),(0x686bb65a7adbdfc91b,48,51),(0x2b7a61738605b1f8757,49,50),(0xc52aa812c2008c93bd,49,52),(0x211cd0e880df3564fff,49,53),(0x87f124f715b936bb847,50,50),(0x4f2d9d53d06de6df4e3,50,51),(0x2166a569ed68701ae6b,50,52),(0x34b27202920204463e,50,53),(0xb158f3f7029d792d0f,51,52),(0x1a6ec1eb3ae5cec6848,51,53),(0x51b90ff6d8f8ec8e911,52,52),(0x18d3d39dfed65ece450,53,53)]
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
theorem conclusion : AffineWireTree.Solves t3037 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3037

namespace W113Vega13.C00.N3038
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3038
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3038.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xaabbea7e184fd201bf58,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0xd710f47f145acf767bfa,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x150c60e619973fc8682c4,0x1001010200110,[.raw 2 0x1f77fd7 27 0x130020a3705340a3305310a2f052c142414230620041f0a1c2317]⟩,⟨2,0x718282bd6448c2186868,0x1001010100120,[.raw 2 0x1f777df 23 0x1300205370536053305320a31052c041f041d02160f13]⟩,⟨2,0x175cf82ccead2b0a2b710,0x1001010101120,[.raw 2 0x1f7775f 27 0x1300203040a370a360f340a330531052c282414230220121d2d15]⟩,⟨2,0x297df4e8466693fde9986,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020132020a020706]⟩,⟨2,0x32d58a6460e3842e0ada,0x1000110121100,[.raw 2 0x1fd775f 27 0x5370f360a340531142c1e24041f06191018040f41150132020a04]⟩,⟨2,0x16b74061ba86c28c67476,0x101001010021,[.raw 2 0x377ddfd 19 0x132020536052d1424021f021604140210140f]⟩,⟨2,0x3251ee2d257b6b6d4f6a,0x111001020011,[.raw 2 0x357dff5 27 0x132020a0405370f360a340531142c1e24041f06191018040f4115]⟩,⟨2,0x127b858055bc4151420da,0x110101010021,[.raw 2 0x35dddfd 27 0xa370a360f340a330531052c282414230220121d2d150130020304]⟩,⟨2,0x62512bd84469b2185c28,0x110101011021,[.raw 2 0x35ddd7d 23 0x5370536053305320a31052c041f041d02160f13013002]⟩,⟨2,0x5c018aa308aa5ae1fe36,0x1011010200111,[.raw 2 0x1d77fd5 23 0x19361930192f0a2e0a2c022a06210e1d18165513013102]⟩,⟨2,0x1a98cfa17ffb294527278,0x100101211000,[.raw 2 0x37ddd7f 23 0x1310219361930192f0a2e0a2c022a06210e1d18165513]⟩,⟨2,0xf95294b197564f5071dc,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3038.length) := [(0x1cbfd59b5da38f80910d8,3,18),(0xd1ffbf4d504f705e8c260,3,55),(0xee50ba714828d6af566,9,39),(0x5ea0f276f46a272b2cf0,13,51),(0x72d5889b35b3634911d08,14,35),(0x8489f05996a1de0a7c708,14,44),(0x17a50999164b5d2a5ed9c,14,45),(0x24e45da504f1987f62b00,14,49),(0x24809153640934ffdc584,14,51),(0x338461d0e205443df75c8,14,52),(0x2cceed29bdeb91bb93a90,14,55),(0x4e995b71a2479337f8638,15,44),(0x715944e0e8fe0f5c8c80,15,51),(0x1bd9b4eeef0901269638a,16,52),(0xbfbe1a04d23a0a41638e,17,44),(0x6e7f6f86ad8786ec31a92,17,49),(0x121506e1f7c9a1dc810d4,17,51),(0x6acb676aad846fbd8234,18,44),(0xba00fd44061c36966f68,18,49),(0xfd42be22c1d14bed4cc0,18,50),(0x29b473eae9941d7f1c208,18,52),(0x5bf304de0ba3d403a092a,18,54),(0x18e1144b0b76b8a117b8,19,51),(0x621027b837090d03800,19,52),(0x16188d38c4f9041646664,20,20),(0x6f7e4596a33ae09fdebc,20,27),(0x2108546ac3350266e9608,21,52),(0x1c6e2a9e80af8c4a1aa90,22,22),(0x2203246b27220127845e,22,39),(0x2f759a75581b049e98aa,22,40),(0xd5be7e26cc09cfc6512,22,42),(0x6fe12f83c5c739e3a2b80,22,44),(0x2892ad7814f1601a20dda,22,48),(0x20e23990e568f766b1b88,23,29),(0x5055ab8e4e5537f8b0190,23,47),(0x889f42b42f48d3998c88,23,48),(0x2597e36ecf63dac167cbc,23,54),(0xc20f5797d68560b92f44,24,29),(0x3b1b3d7ca04bd85e52d7c,24,47),(0xa346acf05d89a0cc034fe,24,49),(0x159536a455f635c4f73c0,24,55),(0x6af5762a2c890c1a1ca2,25,52),(0x15250388c303319145494,26,55),(0x6dcc93a9bd527bda51c4c,27,36),(0x645796fadf86c355c72,27,39),(0x3a370e182f66931ca816,27,49),(0x2e1ba028d4624aed2c2dc,28,36),(0x62ca7e95bc750302380,28,39),(0x34812577034cb380aa34,28,40),(0x29a68a87597195c53bf1c,29,29),(0x24ec152ffa8e13dca014,29,40),(0x5c176502c7711672dde,30,40),(0x3cad3d5014e31859ebba,30,52),(0x702ecca22f210aa6f7968,31,36),(0x5116e4155ed10502ccc,31,40),(0x36001cfc0a459217b4314,32,36),(0x1ff823cc3a4c40b955f6,32,40),(0x47f693669ef2282f6088a,32,44),(0x13ef7d47c1ddfbfd8a4d8,32,52),(0x29cb30dde4c443d7cb774,33,44),(0x5eb6c65c01133c43912d2,33,52),(0x111c9f313fb199acf2370,33,55),(0x600987417d9400a73bb0,36,38),(0x5fde4b6b7c8839b507d8,38,51),(0x296e36e2a7c7672cd314,38,55),(0x26f848c88996be49233,39,39),(0x7e34a22331a87ed5c85,39,40),(0x5b60fab18754a435c4e0,39,52),(0x8586461feab57aa2e54,40,43),(0xe31cc31aeb536b4f4849,40,46),(0xa72d602653783810ff77,40,50),(0x1234c3db871e71971c09,40,54),(0x75dce1862ad587dd9ea0,40,55),(0x4f16790f0ead15274191b,44,50),(0xc6109f9bf7bd5eda35696,45,50),(0x150894a1dbcb6eb93f9bd4,50,55),(0x11b5f2c32467b26675f40,53,55),(0x87fbcac6d8656eb17f2a6,54,55)]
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
theorem conclusion : AffineWireTree.Solves t3038 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3038

namespace W113Vega13.C00.N3039
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3039
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3039.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x12f22ecf53f8d1de338128,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x18494b9f9fb10ae692409e,0x1000200111100,[.raw 2 0x1fff55f 10 0x12c020136020a020706]⟩,⟨2,0x1c3393fffba7c15056567e,0x101001010021,[.raw 2 0x377ddfd 12 0x1320201300224020a020308]⟩,⟨2,0x2bda25324ee087ddfe8fac,0x111001020011,[.raw 2 0x357dff5 10 0x132020a04012c020704]⟩,⟨2,0x182806614067b51ac0de,0x1011011020011,[.raw 2 0x1d75ff5 8 0x133020704012b02]⟩,⟨2,0x491a17ba3d3ee202743bce,0x1001010200110,[.raw 2 0x1f77fd7 10 0x130020131020a020006]⟩,⟨2,0x21a351df884cf6ea24bc2c,0x1001010110002,[.raw 2 0x1f775ff 14 0x12f020136012e012c020a02030a]⟩,⟨2,0xe24f782051a65352fba28,0x1001010210001,[.raw 2 0x1f77dfd 17 0x12f020536052d0420021f021602100a0d]⟩,⟨2,0x316e6b434748d8d94eb048,0x100100121100,[.raw 2 0x37df75f 8 0x12b020133020704]⟩,⟨2,0x201b205b166c24b5b0d0d4,0x110101010021,[.raw 2 0x35dddfd 12 0x1320224020a060130020304]⟩,⟨2,0x467d65100e1f22d9b971e,0x110101011021,[.raw 2 0x35ddd7d 12 0x1320224020a020308013002]⟩,⟨2,0x1c4667d7532d78e6772366,0x1000100211100,[.raw 2 0x1fdfd5f 12 0x12c0201360223020a020708]⟩,⟨2,0x6ba48a6ae3bc714de6028,0x1011010200111,[.raw 2 0x1d77fd5 25 0x1930192f192e192c012a121d1c160815080f0a0a5f15013102]⟩,⟨2,0xcd82e0014fd572fca35e0,0x1001100111002,[.raw 2 0x1f5f57f 14 0x136012f012c020a02030a012e02]⟩,⟨2,0xca7ed492b83a74aa74d2,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0x10ba645ae03df438bc07b2,0x100101211000,[.raw 2 0x37ddd7f 25 0x131021930192f192e192c012a121d1c160815080f0a0a5f15]⟩,⟨2,0x6fcf82cf96eaac3cb53c8,0x110101001112,[.raw 2 0x35ddf57 14 0x136012e012c020a02030a012f02]⟩,⟨2,0xe96f05e5c2833dea91caa,0x110101200110,[.raw 2 0x35ddfd7 25 0xf3605330f30052e14240a2308200210140a1413012f020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3039.length) := [(0x1639d9574466aca41cce0c,3,13),(0xb4dc08f4c9f903fb623760,3,16),(0x129801c67967a1d784d73c4,3,18),(0xa77d4410ca22e11e9af4a,3,39),(0xb487d8e6c54c9f40fefea,3,40),(0x1ada58dea28276d77da74a,7,39),(0x1ed30bde2de73d56be545e,10,39),(0x162fb0bce74477253cdc20,10,40),(0x12a526ccd747399f57e714,10,42),(0x4c0cbfeb33524d2f1355b4,13,50),(0x49d63cc7b1a56f8ccf5900,13,51),(0x34797e47546b47f897cac,13,54),(0xc6a6b1bdb65a52d13354c,14,32),(0x6725bce076a180fa55ff4c,14,44),(0x4ee55da8514bb7c3a08898,14,46),(0x89f306d3a2f40d9e2dcf72,14,49),(0x778960caefefb2d22f7920,14,53),(0x2bbee0da80a52705a4ce8,15,40),(0xc26987060bf9e0e3a653fa,15,44),(0x90c0fb00ca729f0d1e59c4,15,52),(0x45d26d47557c98b511a89a,16,51),(0x2e6a5c95c314526b3abcca,16,52),(0x4a3e73ad3f4d8bba78286,16,53),(0x264cca32fd8fa69340b7d0,17,44),(0xdd69a0477c527c207d6f0,17,52),(0x965f89415daff45da70b32,18,51),(0xa66eff96d027e02c5d900c,18,52),(0x4f8355224627995d545c0,20,20),(0x410532ecf182d881310b8,20,22),(0x1a1b816af4adfd7a690974,22,22),(0x257429ce6afecedeaed6a4,22,24),(0x8ae83f828796dd09fdc3e,22,38),(0x1d52e6954faf40afcdaa2,22,40),(0x2bfda78493abdf55f8fde4,22,47),(0xe7a2a907aa723f7d92b3e,22,53),(0x5fa305b4691e4b25bab58a,23,47),(0x358979fd7721ef9f3e0b8,24,40),(0x9d47742261bbd970d7f144,24,49),(0xf904dccbd2bb2dfd9098b2,24,54),(0x3b0cd0e4323a0261a32bfa,25,47),(0xcdba6f93fdba22316544,25,48),(0x34fda7417c217497ed7d70,25,54),(0x100d82bc2f380641989d46,26,44),(0x1149d81016fc44bac90766,26,51),(0xb27919012dbd728d6fbe0,27,31),(0xdc8dc64146f070b64b5408,28,36),(0x3abed49f326829e612a1ca,28,51),(0x261abf4b382a4bf0f89834,29,29),(0x7afca598db56a43618a0c,29,31),(0x43ee1c7767e074e959300,29,40),(0x53fda1181b8284e5d85cd0,29,49),(0x7fceccdd65faf39e23402e,30,54),(0x15baa32f477dcb151c5fdc,31,31),(0xf35887122d11dc9f563b0,31,32),(0xf552f4c266d510778fb24,31,54),(0x19a0139d664449258fdee,32,38),(0x1b9fb22069ec9ed6890be4,32,44),(0x3c15a8e1e7a1a4e2db233c,32,54),(0x46d439507378764040a3c,33,40),(0x6d78db63dde2fbb7bfd3a,33,53),(0x2f341989c10ccbef650024,36,38),(0xd648a8c97c4eb085134c,38,40),(0x1dc9808db502ed6811fbfe,38,49),(0xf9fd29e96c44e37267333,39,48),(0x995e7877d50d50d22df6c,39,51),(0x3a84d2dec2f6ced81031,40,40),(0xe948b856332df62f1550a,40,43),(0xbca688fa8170658c3267a,40,47),(0x4f140a49c63763c3e8fdb,42,46),(0x3e5577a48792c5605a984,42,47),(0x16671a30c9051bf14b004a8,43,44),(0x4d0d9700a72662b8ad4451,45,45),(0xf26a0e3a06b892c12e19a5,50,53),(0x55e6b81e9cacfd36dc1ae1,53,53)]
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
theorem conclusion : AffineWireTree.Solves t3039 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3039

namespace W113Vega13.C00.N3041
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3041
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3041.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x104ca8295beb680c59e22,0x101001010021,[.raw 2 0x377ddfd 12 0x1320201300224020a020308]⟩,⟨2,0x4a95fb269b4def1889af6,0x101001020011,[.raw 2 0x377dff5 10 0x13202012c020a020706]⟩,⟨2,0xa9642be79fac4acb8056,0x101201010001,[.raw 2 0x377ddfd 12 0x1360201300224020a020308]⟩,⟨2,0x1f36b2da052ed0eed5ae,0x102101010001,[.raw 2 0x37dddfd 10 0x136020130020a020306]⟩,⟨2,0xc6429a91672113529c22,0x111001020011,[.raw 2 0x357dff5 10 0x132020a04012c020704]⟩,⟨2,0x44a78d76052c95cf2fa5e,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x2abf06c6dec808cacd3e4,0x100100121100,[.raw 2 0x37df75f 8 0x12b020133020704]⟩,⟨2,0x16757921e9494bdb8a1ee,0x1010110101120,[.raw 2 0x1dd775f 12 0x1300224020a020308013202]⟩,⟨2,0x2afdb0b5e02dc65a9915c,0x1001010100120,[.raw 2 0x1f777df 12 0x1300201320224020a020308]⟩,⟨2,0x8582dd32193769ce6ea0,0x1001010101120,[.raw 2 0x1f7775f 12 0x13002030401320224020a06]⟩,⟨2,0x45ff67206fb216bf25ac,0x1001100110200,[.raw 2 0x1f5f5ff 14 0x1360130012c020a08012e020304]⟩,⟨2,0x36bc346c4fab7f7c5184e,0x101201011001,[.raw 2 0x377dd7d 12 0x13602030401300224020a06]⟩,⟨2,0xb41879c717ba77df2454,0x110101011021,[.raw 2 0x35ddd7d 12 0x1320224020a020308013002]⟩,⟨2,0xbbcd19cae208b38b59d2,0x1011001020011,[.raw 2 0x1d7dff5 8 0x13302012b020704]⟩,⟨2,0x10c6efd47a1184025e634,0x1001210001,[.raw 2 0x3f7ddfd 22 0x13502012a01290128012701261421141a461001af11]⟩,⟨2,0x1e8f309e86c0626300468,0x1001211001,[.raw 2 0x3f7dd7d 21 0x135020304053505300a24021d0410020f020e0a0f]⟩,⟨2,0x107782088e05fc4a63b36,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0x2d1aea2f6762db2e70be,0x110011001211,[.raw 2 0x35f5f75 14 0x12e02030401360130012c020a08]⟩,⟨2,0xaf3a1e2fde6c2dfd138,0x110101010201,[.raw 2 0x35dddfd 14 0x136012e012c020a080130020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3041.length) := [(0x26ed4ec57e2a693d6767a,3,40),(0xfe7048fa6923078c1f04,3,42),(0x3d73fd32998bcf7be6360,10,39),(0x606b51396761c49fa412c,10,40),(0x8b97b05745bbec39fd28,13,13),(0x297394192182baea1ff70,13,16),(0x27a03e17565edaf34b564,13,18),(0x50f710a25c261b8601ae,13,40),(0xa7b9a34cc37512f9592e,13,51),(0x1830e0f4e42d9f1093c8,14,25),(0x10599d8e09c84f8b70d4,14,32),(0x4432c39f0ea9bdaf46358,14,35),(0x1e7037632da08bdd8bcbc,14,44),(0x74f9e6577107739c0e95e,14,46),(0x2df3be9323c266dff29b4,14,51),(0x19f5bb504b2a28835f3c,15,31),(0x1330b2ab34b771f45a5de0,15,44),(0xe332f342f8a884ff4c0f0,15,52),(0x13b5369be57c9997dc450,16,16),(0x3bc524dd8cd29c00eba24,16,52),(0x13e28f16481be7003d1d0,17,44),(0x5278e0344bdd2d2ea406,18,49),(0xc57b59babb98c5a44ffa6,18,52),(0x406e9c9ded8ac3724fe6,19,51),(0x11947122b0c9a2c3d90ac,20,20),(0x346ac1c245879ec52fc84,20,24),(0x25cab80e53b6030b0d6,20,39),(0x88cac6f433d5ecdd10d3c,21,53),(0x1c8f803be5ec66d0e828,22,38),(0x279db32bb0253c089c74,22,40),(0x9914b1244cce9a57bfa0,22,46),(0x1bf8896447fb6d8fa938e,22,52),(0x3be3428b4dcafa754450,23,29),(0xcd2565e446fdcc0c18e84,23,50),(0x329ed2c5128c132221d08,23,53),(0x103edaf9f19c613012c80,24,27),(0x45a574c3727953285fac,24,29),(0xeca6deb6a2b7d87e3df6,24,40),(0xb4e71b7acf1427119aaa8,24,53),(0xe3acfb53556c59f843be,25,47),(0x9131eb9165b7f4827eb2e,26,44),(0x1e0e4bd2b6b3ed00f7344,26,51),(0x14a3ae60a7b90ec560d1e,26,52),(0x4376960872e6f0eebe028,27,31),(0x3883e896e7ecc93180d80,27,36),(0x8f2047e4a1aace543f80e,27,53),(0x1cf49599a3849a269cb34,28,31),(0xf1c1b4d17f0e331718ba2,28,44),(0x2997a9e7da02e9b32b008,28,51),(0x25ca9055a836c3ac5bda4,29,29),(0x6522d2623b6723358964,29,31),(0xf74c7583766400d2c68,29,40),(0x2b518ff13e195b8972c6,29,54),(0x1f6f71bc88df009a1238,31,31),(0x1c82a6b5f1528ba0cdd6,31,40),(0x3e54db35f8abb4db2364,32,40),(0x2801eefc32c9b03951b08,32,54),(0x2b35092ef86a38f2ac38e,36,38),(0x1a57cd39136c9dc0ba35a,36,39),(0x11bec56ac65337156c32,36,41),(0x1b716f6b74a2be52f4f,38,39),(0xb6e68432b638875fe64e,38,44),(0x2e1df8a9b81eac4c5b82,38,53),(0x18bd669627f2718136cb,39,45),(0x185cac3aaf2a280adcd6d,39,48),(0x3c81be7b09e46276ee2,39,49),(0x285e513d4492ad6cf01d,40,46),(0xcde760196367d0038994,40,47),(0x324299c0a0dda65e3d66,40,53),(0x3c4fdd01178ae19a4d7,42,51),(0x42c811d88366eebfe1f9,42,52),(0x137b37ff7f75dae695db3,42,53),(0x16d5d6e9f9c0f1681a56ff,50,51)]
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
theorem conclusion : AffineWireTree.Solves t3041 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3041

namespace W113Vega13.C00.N3042
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3042.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x5802033da966b5004,0x101001010021,[.raw 2 0x377ddfd 17 0x132021e36192c01290a240a1f0c143c0d]⟩,⟨2,0x3e3115e2fdaa1498c,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x1e612c2bb683939ac,0x111001020011,[.raw 2 0x357dff5 29 0x132020a040a36053505340531052f0f2c1424041f0a18020f040d2317]⟩,⟨2,0x6b15e8b9c9ea120e8,0x1000110121100,[.raw 2 0x1fd775f 29 0xa36053505340531052f0f2c1424041f0a18020f040d23170132020a04]⟩,⟨2,0x54faa6ec9f1e3d388,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x5e8fcd9ee58534f4c,0x1001010101120,[.raw 2 0x1f7775f 12 0x13002030401320224020a06]⟩,⟨2,0x288c833bba656dd2e,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,0x10a5e4df78cd2476e,0x111011020011,[.raw 2 0x3575ff5 10 0x132020a020706012c02]⟩,⟨2,0xa2ee44935286532cc,0x101101210001,[.raw 2 0x375ddfd 26 0x7d351931192f7d2b012a04280a1d321b28130a12029315013602]⟩,⟨2,0x73b01ad8665cca10,0x1010110101120,[.raw 2 0x1dd775f 17 0x1e36192c01290a240a1f0c143c0d013202]⟩,⟨2,0x18c85306e79d7e8f0,0x1010110100120,[.raw 2 0x1dd77df 12 0x1300224020a060132020304]⟩,⟨2,0x1f69dd7c378b03124,0x100101211000,[.raw 2 0x37ddd7f 25 0x131021930192f192e192c012a121d1c160815080f0a0a5f15]⟩,⟨2,0x1b98d70f356ef5a8,0x1110010201110,[.raw 2 0x15f7f57 21 0x136020b040a350a24011d011b0118011401120a0f]⟩,⟨2,0x2f1160cbcc0b9bb24,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3042.length) := [(0x3e6a053a171a22a38,0,40),(0x13fdabbcfea077998,3,15),(0x238c658009dc895cf8,3,24),(0xfe8061abe46ab2ff8,3,26),(0x9f2369f2d3148ce4,3,41),(0x1c01cf4f47f48aac0,9,40),(0x35cf878e0929f1fe8,12,13),(0x29a8fc0918972ce48,12,15),(0xda9118f72ddce6588,12,26),(0x7cbaa8e5000b2a208,12,33),(0x2bf64ab55b70fa4e0,13,18),(0x244c10d36bb65b650,14,18),(0x733bc1a10ea2cb30,14,32),(0x846a3ba13e8d9f78,14,40),(0x1745bcb061fb42538e,14,44),(0x1dbaeb8a66971fb20,14,49),(0x14d47e048c4b96724,14,51),(0x13123afb0f82700e58,14,52),(0x86195be1e97646658,14,54),(0x3731ae1e6addeb50,16,16),(0x3e474d1aefa3ccee0,16,31),(0x8b9821cd97bdc8b0,16,36),(0xa63c37e3872910c58,16,44),(0x1390648f36682f0c2,17,44),(0xe095e80bb539b25a8,18,32),(0xfe8fdff9d1640e14,18,40),(0x2310d19821532af3c0,18,50),(0xaa7862bc48210de98,18,51),(0x230329f215a9eae420,18,52),(0xa697191ab5aef028c,18,53),(0xe7a56e8963d3b5998,18,54),(0x6fd9eb1761c23d548,20,20),(0x69d1137946aa7d64,20,39),(0xbfe32fd33a6e6078,20,48),(0x1510f7bd6fdcffe124,20,53),(0x17383df232c0094d0,20,54),(0x27e978558fb4227b8,22,22),(0x2cc6bee07d4814b4,22,39),(0x9609f3929fede3950,22,52),(0x483cf9de4efd43c98,24,24),(0x60941d0759fa4235c,24,44),(0x439c5b9a53cc5b414,24,49),(0x1510f7bd6fdcffe124,24,53),(0x111f8bdf3cf80c1f54,24,54),(0x6baa4ff6e427bdfd4,26,44),(0xd3c337abb58b35a3c,26,47),(0x29c4e3e27adec802e0,27,36),(0x2291f75f787a9cd4,27,39),(0xf736c12912cb908,27,40),(0x3b26bc9ada21a6874,27,49),(0x10bf849b8cddf2c5b0,27,52),(0x1cf4d7b6107eb3b2e8,27,53),(0x221b7ca3ae1598b90,29,29),(0xc9a0805c833d55c0,29,31),(0x3fecc005c7e45b2c,29,39),(0x24a3bfdd05ffc380,29,40),(0x6d2b15768473a5ef8,29,50),(0x13fcff56d7c6aa4894,29,51),(0x6e1cece2a880c5250,29,52),(0x1abdc8a91700e6e90,30,36),(0x4575134c299d8eba8,31,31),(0xbca563c022e16718,31,46),(0x32c5542976a25feb8,36,38),(0x4913c6a041657ca0,36,39),(0xc2b482aefc278359c4,36,43),(0xc098c623d07336a1,39,44),(0x24bdf9d5fba65a42,39,47),(0x1aa71946dbcf91a29,40,44),(0x4f91b4f9698a4672,40,47),(0x2bd2e7ea9205cfcfd9,43,44),(0x3223c1069cdd5d5ee3,44,50),(0x99debab80f22b952e,47,49)]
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
theorem conclusion : AffineWireTree.Solves t3042 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3042

namespace W113Vega13.C00.N3044
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3044
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3044.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x29c5a4061306e,0x1001010101120,[.raw 2 0x1f7775f 12 0x13002030401320224020a06]⟩,⟨2,0x16b008abe424f,0x110101010021,[.raw 2 0x35dddfd 12 0x1320224020a060130020304]⟩,⟨2,0x95ad0e81452c,0x1001010200110,[.raw 2 0x1f77fd7 10 0x130020131020a020006]⟩,⟨2,0x18ce5a49c2d6d,0x110101011021,[.raw 2 0x35ddd7d 12 0x1320224020a020308013002]⟩,⟨2,0x431a6ba893254,0x1001010100120,[.raw 2 0x1f777df 12 0x1300201320224020a020308]⟩,⟨2,0x31c59d2996492,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x57f372668b0e6,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020132020a020706]⟩,⟨2,0x439ded4d20e,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x12941e25a8466,0x201001010011,[.raw 2 0x3f7ddf5 35 0x13202058a3402c53302f72c022a1a280b2706266e20141f141c14166e143c1008e51b]⟩,⟨2,0xe7a8b0eeb80c,0x101001010021,[.raw 2 0x377ddfd 12 0x1320201300224020a020308]⟩,⟨2,0xacc55f636800,0x1000110121100,[.raw 2 0x1fd775f 10 0x12c0207040132020a04]⟩,⟨2,0x46da6d728f74,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x132020c040133020a04]⟩,⟨2,0x5f79f1ff6370c,0x1210010000111,[.raw 2 0x1df7fd5 8 0x134020131020904]⟩,⟨2,0x11eda82ee7b30,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0x17a4588b191ec,0x100101211001,[.raw 2 0x37ddd7d 10 0x1310200040130020a04]⟩,⟨2,0x14867db1ce84a,0x110101211001,[.raw 2 0x35ddd7d 10 0x131020a020006013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3044.length) := [(0x9ca977d2aaec,0,40),(0x73d6baeaf81656,3,3),(0x2f6b5895a8a880,3,13),(0x8537418b62a64,3,16),(0x514b4a1ecae40,3,18),(0x5cc5aca009a6e,3,23),(0x35c9bdfd165c,3,25),(0x58aba88369cf,3,40),(0x5ceff4fcd71f02,3,44),(0x30fea46b319400,3,47),(0x42d5a2e24ab0b2,3,50),(0x6ed9910e3845e0,3,52),(0x137f11b06c2a10,6,22),(0x397f556945f2,6,39),(0x504a76560019c,6,44),(0x11e27e84ec14c6,9,49),(0x52d92787e6f34,10,22),(0x16ada894e873d4,10,23),(0x164c39d63e270,10,28),(0xaf24c73060880,10,29),(0x860c6d823a818,10,31),(0x11626d255f3a6,10,40),(0x554026667b7a88,12,46),(0x20d0abad7ff388,13,36),(0x58edbf84007e6,13,50),(0x12d7eca5b7270e,14,45),(0xda8d9c91b0e6e,14,46),(0x3ab762f3c547a,14,47),(0x6f6a7ac51245c,14,49),(0xdc7dbbef6f65c,14,52),(0x372605ff15ab8,20,20),(0x7e454d759bc2c,21,35),(0xd91cc4628c,21,39),(0x1c64c07856afe,21,51),(0x286818c97986,22,38),(0x2c66b6ed8828e,22,46),(0x1ff4c43aacae,22,47),(0x7499e7d555bec,22,48),(0xa1f6bb02804de,22,51),(0x21bf638c1351c,23,45),(0x53e072a2f0ac,23,48),(0x393dd3e7030930,24,36),(0x4296532c976,25,47),(0xfe39b314854bc,27,49),(0xc323df03f4208,28,49),(0x36c85267269b4,29,29),(0x3cf90b43eea00,31,36),(0x19229009e692,32,39),(0x56ff3beb22088,32,51),(0x944ff8278482,33,40),(0x121011a577dca,35,39),(0x8fbe9bd0b904a,35,51),(0xade94a17c6b5da,36,46),(0x36615f86770e16,36,50),(0x7a1a6eb5338a,38,44),(0x2cbc9dbb3df0,40,44),(0xcb2bd20bb4d5,40,46),(0x1e9662b55a4ed,40,47),(0x62b32e793a26,40,50),(0x4047dff5c41,40,52),(0x2f255898a7bb5c,44,44),(0x289f97450aa01f,44,45),(0x21d6be15bb9187,44,46),(0x3d15b5ffb4ba3d,44,49),(0x2a48d75e330704,44,52),(0x1cf86c31bd2858,45,47),(0x11a8ab2820a552,45,50),(0x7d8743ca10b86,45,51),(0xe4f688c07bb40,47,47),(0xe6b1405b646d4,47,48),(0x4c9dd5bb83c45,47,50),(0x20a16d4d3fd5ff,47,52),(0xec6ada6086235,49,50),(0x56c3163925378,49,51),(0x18b0e8884bb24,50,52),(0x7024ac18b923b,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t3044 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3044

namespace W113Vega13.C00.N3045
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3045
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3045.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x438ca13714d456b908e,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x2d6c034ac5837c314a2,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020132020a020706]⟩,⟨2,0xffedc1ee55f5f939d0,0x1000110121100,[.raw 2 0x1fd775f 10 0x12c0207040132020a04]⟩,⟨2,0x19e50511a1999823128,0x201001010011,[.raw 2 0x3f7ddf5 10 0x132020133020c020a06]⟩,⟨2,0x2a7837681cf9dccccc2,0x101001010021,[.raw 2 0x377ddfd 12 0x1320201300224020a020308]⟩,⟨2,0xaacc6250f4671cdb1a,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x132020c040133020a04]⟩,⟨2,0x2a7643697d8266f3c6c,0x1001010100120,[.raw 2 0x1f777df 12 0x1300201320224020a020308]⟩,⟨2,0x18a62c3c38287e71666,0x1001010101120,[.raw 2 0x1f7775f 12 0x13002030401320224020a06]⟩,⟨2,0x11097db40ef26035352,0x100101211001,[.raw 2 0x37ddd7d 10 0x1310200040130020a04]⟩,⟨2,0xc891e56d75919fad96,0x110101211001,[.raw 2 0x35ddd7d 10 0x131020a020006013002]⟩,⟨2,0x3576d70ab803eab888,0x110101010021,[.raw 2 0x35dddfd 12 0x1320224020a060130020304]⟩,⟨2,0x1bd2e53124e588bedf2,0x1010110101120,[.raw 2 0x1dd775f 12 0x1300224020a020308013202]⟩,⟨2,0x34d1687e10cf9662ea0,0x1102111000,[.raw 2 0x3f5f57f 8 0x13402012e020c04]⟩,⟨2,0x53d25088f51926b5a4,0x1110010200111,[.raw 2 0x15f7fd5 10 0x12e0222020c06013402]⟩,⟨2,0x1bdadf695a50da00dcc,0x100101211000,[.raw 2 0x37ddd7f 25 0x131021930192f192e192c012a121d1c160815080f0a0a5f15]⟩,⟨2,0x189bdb2589c08e59ae8,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020134020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3045.length) := [(0x12cd4f30e0b4f2400c94,3,13),(0x843b01ac7ea7c4ded5c,3,15),(0x3015a1075c763428920,3,16),(0x2340f1f7b247a3ff934,3,18),(0x1fa464ecbec124faf64,3,26),(0x9a13242e3ad05131054,3,33),(0x34ae8ce50dd2918bbe8,3,40),(0x2fc59a7c70ce2bf1cd8,10,40),(0x84db9c9f6ae974d842,10,42),(0xa00c3adb7e28886d078,12,13),(0xcf9037ac6f6662acb4,13,14),(0x303b91769dc751f32,13,40),(0x19eb73f3da92ce9e02c,13,44),(0x6a102219b5865df1e7e,13,50),(0x3a56f82dd547edddd58,14,45),(0x463dc049f6b7ad5da18,14,46),(0xa2db4119328c84f4c60,15,36),(0x2c3d9b692a44229942c,15,44),(0x199a5541f6650381e8,16,31),(0x5a59b95da965db18cbc,17,44),(0x1114ea0b70b8ab9a2578,18,35),(0x4654e65cd0c5c66970e,18,44),(0x2cd7fc647f5315b1c68,18,46),(0x45b1c37258cfe7c05c0,18,49),(0x2f48d503b1c85a88e4e,18,50),(0x5a76c45e89f6bc449d0,20,22),(0x21c6f88da8380ad669c,20,47),(0x168bef669d7da739e62,20,51),(0xd11bfac702724dc9614,20,52),(0xdb40cd5d2314799220,21,47),(0x951394f85eefbbd71c,22,22),(0x4f319556ab3c56f200,22,29),(0x29e46b838d1ea5a01ec,22,34),(0x8d262463a9ec7655e,22,41),(0x34494cd6b0dd54205e8,22,47),(0x27a8f838470b768cfd6,22,48),(0x776cd1af8688c406264,22,51),(0x50c5de20118864b08d4,23,47),(0x169c92ac8365449f5af0,24,35),(0x3c25ef2e76a729b8c74,24,36),(0x48965a6b876ba922b0,24,40),(0x6ae10581d78dfa6940a,24,46),(0x540ffac83b4631fb44e,24,47),(0x805e6fcbed71c4dd462,24,49),(0x9ec05e669e216af2500,26,36),(0x72e96054027eca60a70,26,44),(0x11309b7210c8f75efb80,27,36),(0xd82bb82ba3ef246fa50,28,36),(0xa6c145c5c7ab12bdb2,28,47),(0x1b8a9e1087b0108c6d8,29,29),(0x480746e934bc61276b0,29,47),(0x895247f5f354def4de,29,51),(0x6c2b4cc585084b9a4ac,29,52),(0x61bd2dbcb70d639fcaa,30,51),(0x62df0abcb44929e1cc,31,31),(0x25ecdeb281bdddab5c4,31,33),(0x4c6bae306ee9ce63354,31,36),(0x65b7effa18410a6458,32,36),(0x2cfe5f08b7fc6a2a56,32,40),(0x4a0336f644d875f5c82,33,44),(0x1b2ee8ca4b6f8faeb68,36,38),(0x12c43a26d4518d1f4240,36,51),(0x456c31e7252a2d2d5e,38,44),(0xe8d3ce94d615227fe,38,47),(0x90b48838950a88ffe,39,45),(0xe69824f93111c46c41,40,46),(0x7593c1fe00b2545794,40,47),(0x19c7747e703805c1729,40,50),(0x10d590d8b22e2189f6,41,52),(0x11128cd9dd3f76030e7,42,46),(0x8cc5bb5f8640976de5,42,52),(0x67401d7311c4b868bf7,44,46),(0x1c44ad48e88f309fe49,45,48),(0x1c44ad48e88f309fe49,45,51),(0x5735dc8cd31836af493,51,52),(0xb4f6d8c0bb230d8d15e,52,52)]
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
theorem conclusion : AffineWireTree.Solves t3045 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3045

namespace W113Vega13.C00.N3049
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3049
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3049.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x252001b64,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x22593d8a,0x101101211001,[.raw 2 0x375dd7d 14 0x131020902000601350130012e06]⟩,⟨2,0xf64ee72a,0x1001010200110,[.raw 2 0x1f77fd7 29 0x130027d356431642f322e032a02280196233c21281f321c0a1202ac17]⟩,⟨2,0x322ce386,0x1011010200111,[.raw 2 0x1d77fd5 26 0x37333730372f372e032a341d081a60161e151e0f02bb15013102]⟩,⟨2,0x133a76f6,0x1000010121100,[.raw 2 0x1ff775f 22 0x13402012a01290128012701261421461d141a01af11]⟩,⟨2,0x22593d8a,0x110011001211,[.raw 2 0x35f5f75 10 0x12e0203040133020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3049.length) := [(0xe51d57e60,3,13),(0x1577c6764,3,16),(0x51c16668,3,19),(0xca900f4,3,24),(0x334bb9004,3,26),(0x1aa62dd8c,3,29),(0xe55498c80,3,44),(0x72a032b5a,3,51),(0x126dfc9a2,11,44),(0x5302971f8,12,43),(0x5302971f8,12,45),(0xc133d5c,13,18),(0x51066e70,13,29),(0x8f8d0a74,13,44),(0x16d701f48,13,48),(0x1287bcab0,14,14),(0x2110c08,14,22),(0x3b7272e40,14,35),(0x25e392d66,14,47),(0xd6ed6e0e,14,51),(0xe6448266,14,53),(0x4f0a4642,17,53),(0x216ab84e8,18,29),(0x57616436c,18,35),(0xc8d59a8,18,46),(0x787cb35c,18,47),(0x1baf52fc4,18,49),(0x59d6cb8d8,18,52),(0x84f7092a,20,48),(0x41d904d4,22,24),(0x1e6b3f8c,22,31),(0x2c509eb20,22,36),(0x5a36ea6,22,39),(0x187d63fd4,22,47),(0xd5f36ef4,22,48),(0x27398a3d0,22,50),(0x2e6735930,24,29),(0x1dac6ed6,24,43),(0x1117bbf26,24,44),(0x1dac6ed6,24,45),(0x2957b15fa,24,47),(0x2301197de,24,48),(0x3544605a8,24,49),(0x3a5303c9a,24,52),(0x1017b7e68,24,53),(0x34afe176,26,48),(0x120ed221a,26,53),(0xd529a330,27,47),(0x431d516b6,27,49),(0x20f3d567e,27,53),(0x5ee17644,28,47),(0x25864a64,28,50),(0x158707ba8,29,29),(0x11f482dba,29,44),(0x3e3a683e4,29,47),(0x95a208aba,29,48),(0x6a8da141c,29,53),(0x184a24644,31,31),(0xac0fa95e,31,47),(0x9e9c234c,31,48),(0x19625944,31,50),(0x30877295e,31,51),(0x1b5ff3492,32,53),(0x10c5e3726,33,48),(0x2993016,33,53),(0xb9ff45f6,35,50),(0x14c22796de,36,46),(0x5c85c50b2,36,52),(0x1210dd5f,38,53),(0x1855ca18,40,47),(0x119eb9c6c,43,44),(0x2136bbea2,44,47),(0x2b82f0b9c,47,50),(0x7ed000f79,48,48),(0xfe0a66d60,48,52),(0x58e3c4405,49,50),(0xdab518999,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t3049 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3049

namespace W113Vega13.C00.N3051
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3051
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3051.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x43fab930009f738a39d73c20206c4,0x1201100111000,[.raw 2 0x1f5f57f 8 0x136020904012e02]⟩,⟨2,0x7f9370cb93e57d0b25205c01df2b0,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x5a7949cca2b6879900e0d4dab70c6,0x1001100110200,[.raw 2 0x1f5f5ff 10 0x133020904012e020304]⟩,⟨2,0xd18ce5bf5eb1219044c426b282a76,0x1001010200110,[.raw 2 0x1f77fd7 10 0x130020131020a020006]⟩,⟨2,0x11ca8435fd8c99ec1f4c28a885608,0x100101211000,[.raw 2 0x37ddd7f 26 0x1310237333730372f372e032a341d081a60161e151e0f02bb15]⟩,⟨2,0x3be5dd92e11669ec88d5d76655a12,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x13302012e0209020306]⟩,⟨2,0x1ab3a7615b80efb13e77a3ef5daae,0x110101211001,[.raw 2 0x35ddd7d 10 0x131020a020006013002]⟩,⟨2,0xc8692decf9bb84a1e35847e7587c,0x1000010121100,[.raw 2 0x1ff775f 22 0x13402012a01290128012701261421461d141a01af11]⟩,⟨2,0x47017c92676339aa7addbf0841c36,0x1010110201100,[.raw 2 0x1dd7f5f 25 0x1320205360a350531052d052b1423061d021902160a001415]⟩,⟨2,0x196d48464e2e500e1a6c9860f62a8,0x100101211001,[.raw 2 0x37ddd7d 10 0x1310200040130020a04]⟩,⟨2,0x11ca8435fd8c99ec1f4c28a885608,0x210011000111,[.raw 2 0x3df5fd5 8 0x12e020136020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3051.length) := [(0x6a8948035c29c694bea6c72707daa,3,40),(0x78e90e0cba5a955d821eaa31b5ff2,3,42),(0x1c56baee2859d4e364b7a30933cd94,12,52),(0x2fc246c4fcc7a5cb56ecca3fd1410,14,25),(0x1fe7a4860f4eb4b5dcd5408c6425d4,14,35),(0x1127d36d932a30741aa41c0a221c,14,40),(0x2c9aa5028c1fe8e6a1598a3073330,14,45),(0x181da3906c651cbe19ca00fd6cd2a,14,46),(0xd45e76bbef8f1f9c0094e9ab5dce4,14,47),(0xfd1ca5d01b5bf989b83b14a1dc1e8,14,49),(0x380a9f59d6680cdd42851478cbb78,18,29),(0x24edad4f18c9d4f656d06cbe4c996,18,47),(0x78b574fb50a6f93f3c18de8fad278,18,49),(0x8eb98787b7762f7851c62e1e95ff6,18,52),(0xf1eb64d43507fd9bf688fc9b2cf0,20,22),(0x18660a6de95c98b4b52ab6e37a2c0,20,47),(0x5f9be9e0e37b831c43056ab7d5a0a,21,54),(0x464f87c5c1b71cded8c9eda98f78,22,23),(0xbe9d194a2cd36cad6fcfb72940d5c,22,24),(0x906d4af2216152dd3294025ed7b44,22,36),(0x1e7d9b5fbd37ccf8fe49556ef6e2a,22,47),(0x30720eff438a211e2ca33bea3a6a2,22,48),(0x282d304effe7cb0478dc61e7dccec,22,50),(0x269f84f46b74c8fe46101334565fc,22,51),(0x561edc9d8918826b76dd3239d37fa,22,54),(0x9ee657cc0ef5d1275f39878b350c0,23,29),(0x39307c4386f90c21400608258af79c,23,35),(0x3b17030c5b1fd248fa2c1e83e2bc,23,43),(0x35d31069265ee7af438a3ce8f58e8,23,46),(0x13779b471b4f16c268257297754052,23,52),(0x2aed346b64e94e73b36b2a5e7ff24,24,29),(0x1b512772c39f776d9eff385831a1dc,24,36),(0x14dbd8ab058d511ec257b4ec3cb432,24,45),(0x12caf8a44898ee9724782c736606ca,24,47),(0x1878a72beb1254367cb4504373978a,24,49),(0x4c019a9837703f49d98a6b41484f6,24,54),(0xe00ee8cec121d49f62f61185fa62,25,51),(0x1a01428563b03a05150d9b99581e6,25,54),(0x41b8e739a173f14aea514a285e072,27,49),(0x1e0fd9bdfd32906fd34a65db41a132,28,54),(0x6aad979e10004e9e5d82ce9a3888,29,40),(0x51d43b4d6d21b7bd8b9983b822506,29,43),(0x3d19b126923c25c334e12a86ec476,29,44),(0x194ac3a91a8ae962f4bc12cf3419c6,29,47),(0x195c8244f088b730ff1e9e3a48e06a,29,49),(0x2b76249ec6ce1a73d161c2c34ccc00,29,50),(0x2a68045578e10ba969c736dd36ccf8,29,51),(0x4e82919e4999366967ff1b0736de6,30,51),(0x1640230a89b1d4a36a520a7067b5c,31,31),(0x1bec3971968c4627d7cbc70b02b70,31,33),(0x3774067e3f6abb11fa0346b72a1fa,31,44),(0xd65916a7006545d530b5fe36aeeb4,32,36),(0x11796c95b71bf7cfe43d420e7c710a,32,50),(0x2f51f8b585f8848f6c42167b818b0,32,54),(0x1b8042cd17c3adda7892f38bf0e5bc,35,51),(0x1dac8bb9d6ff763bf8fe04fed25cf2,36,43),(0x2c8d1f40bf192e22d35013cf382806,36,52),(0x5e9912f30fb2f2c069b41a6fcd88e8,36,53),(0x1e45f15dd1b2ac82c211accd61e4,38,54),(0xc79eba1045d787d18444e3e0da1d,40,44),(0x113f5e42ff2534ae7743d336a444a4,44,46),(0x5badf65ef9a3112c781ef0782a8bd9,44,52),(0x987f970ac6c9f0c3f4396e7d965f0,45,48),(0x798b7ad19bcdbf548ec9d193fd13d,45,53),(0x93a4d8531f1dbbc167338521ef5dd,45,54),(0x25f1e94a749f011661e714af73473,47,48),(0x16514a26fbcc033f7f0ce0e5f3237c,47,51),(0xa70d9e463bf9ffdffc9b38ca7fe28,48,48),(0x21944b19c4cb1c093ee98b5cfc90b0,49,51),(0x3adad720634f3c60118762c8aee19a,50,52),(0x5cced96af22d1f35b4dc51333cb177,52,54),(0x24a5955575c1efd4ed499978c6286c,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x307976e345e4687165ff3b1dce304,![0,2,0,0,2,-3,0,0,-2,-1,0,0,4]),(0x712f56077a9e7226dd6dc8343dcf0,![3,-4,0,0,-1,0,3,2,1,-2,1,0,-2]),(0x15ab170a2c1b4a35d6cb7318b9704,![4,-4,2,0,0,1,3,-4,-1,-2,2,-1,2]),(0x908e42b36dbb6a52328088693a8,![4,-6,-13,0,-3,-7,7,14,-40,21,1,17,18]),(0x18bd3281a5c5a17f3b131502ec4c,![8,9,-38,0,31,-12,25,-40,12,23,-12,18,-20]),(0x68ace77da0feb1d2dbaa7ed81c8,![27,-25,-2,0,-2,4,11,-37,-40,-20,10,39,37]),(0x8ca7834f3b2bae136a35a1a6c738c,![1,-4,-1,0,-1,1,1,1,2,0,2,1,-2]),(0xb543bd5cc8f99eb886d47b02194,![8,14,31,0,-27,-9,11,17,-2,-40,-18,17,-19])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 140
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t3051 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3051

namespace W113Vega13.C00.N3055
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3055
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3055.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,26831,0x1000100111200,[.raw 2 0x1fdf57f 30 0x12c020f3914363c35052f322e052b02261423161d041c12160a0e019119]⟩,⟨2,0x45bf5,0x1000100121100,[.raw 2 0x1fdf75f 27 0x12c020f390a380a3605350531052f0a23021d041c02190c0d1e17]⟩,⟨2,43789,0x1000100110200,[.raw 2 0x1fdf5ff 23 0x13302053905360a350220021c0216020e020d1e031413]⟩,⟨2,0x2c5e7,0x100102111000,[.raw 2 0x37df57f 8 0x131020136020c04]⟩,⟨2,0x3b690,0x1001010200110,[.raw 2 0x1f77fd7 10 0x130020131020a020006]⟩,⟨2,6189,0x100101211000,[.raw 2 0x37ddd7f 26 0x1310237333730372f372e032a341d081a60161e151e0f02bb15]⟩,⟨2,10631,0x1011010200110,[.raw 2 0x1d77fd7 10 0x130020a040131020004]⟩,⟨2,83097,0x110101211001,[.raw 2 0x35ddd7d 10 0x131020a020006013002]⟩,⟨2,0x1a25c,0x110120001110,[.raw 2 0x35dff57 8 0x13902012f020604]⟩,⟨2,11599,0x100101211001,[.raw 2 0x37ddd7d 10 0x1310200040130020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3055.length) := [(1724,0,0),(3375,0,1),(3370,0,2),(3340,0,3),(3162,0,4),(3555,0,5),(3642,0,6),(3209,0,7),(3473,0,8),(3510,0,9),(3503,0,10),(3537,0,11),(3311,0,12),(0x1f28e,0,40),(1742,1,1),(3511,1,2),(3343,1,3),(3321,1,4),(3414,1,5),(3405,1,6),(3360,1,7),(3382,1,8),(3399,1,9),(3327,1,10),(3356,1,11),(3386,1,12),(1729,2,2),(3343,2,3),(3476,2,4),(3285,2,5),(3330,2,6),(3485,2,7),(3347,2,8),(3378,2,9),(3348,2,10),(3363,2,11),(3443,2,12),(1740,3,3),(3377,3,4),(3482,3,5),(3444,3,6),(3426,3,7),(3449,3,8),(3429,3,9),(3440,3,10),(0x6edeec,3,11),(3426,3,12),(0x73f3e,3,13),(0x137980,3,14),(0x6aa17,3,15),(9592,3,38),(67334,3,40),(0x74afb,3,47),(0xa867a,3,51),(0x12e669,3,52),(0xec35d,3,53),(0x1807b5,3,55),(1178,4,4),(4125,4,5),(4058,4,6),(2873,4,7),(3636,4,8),(3699,4,9),(3647,4,10),(3683,4,11),(3197,4,12),(1475,5,5),(2983,5,6),(3832,5,7),(3300,5,8),(3251,5,9),(3322,5,10),(3266,5,11),(3590,5,12),(1520,6,6),(3745,6,7),(3297,6,8),(3250,6,9),(3317,6,10),(3285,6,11),(3539,6,12),(1531,7,7),(3569,7,8),(3512,7,9),(3466,7,10),(3538,7,11),(3252,7,12),(1672,8,8),(3371,8,9),(3388,8,10),(3350,8,11),(3505,8,12),(1661,9,9),(3355,9,10),(3349,9,11),(3438,9,12),(1681,10,10),(3361,10,11),(3430,10,12),(0x4a0bd,10,23),(22116,10,39),(0x226b2,10,40),(1678,11,11),(3468,11,12),(1669,12,12),(0x728516,12,35),(7190,12,40),(0x15245e,12,44),(0x2eb0f3,12,45),(0xc689b,12,47),(0x2a698,12,55),(0x65cc0,13,36),(65093,13,55),(0x318fc7,14,36),(0x58623,14,50),(24775,14,55),(11231,14,56),(0x1dbbb,18,49),(45885,18,50),(0x5f711,18,56),(13903,18,57),(39508,22,29),(0x149458,22,56),(0x3e889,22,57),(17228,23,34),(0x1b25d,23,55),(9979,28,40),(51777,29,29),(1252,29,39),(28646,29,45),(0x56fe3,29,49),(0x283e7,29,50),(0x2c492,29,55),(16346,29,57),(0x204e2,31,50),(0x3f73a,31,56),(0xe4605,33,36),(21204,35,40),(43052,36,38),(99366,36,40),(0x23cd2c,36,43),(0x14b5af,36,47),(0xbef77,36,52),(0x79989,36,53),(0x210e63,36,54),(0x484379,36,56),(0x339ced,36,57),(5976,39,49),(3831,39,56),(76381,40,49),(11438,40,50),(0x8870e,44,45),(68228,44,49),(0x33097,45,45),(0xef4d6,45,47),(0x4bbc4,45,51),(0x99512,45,53),(0xe3243,45,57),(0x760ce,47,47),(0x3a423,47,55),(7414,47,57),(0x40e46,48,56),(0x9ee77,48,57),(0x35d3d1,49,56),(0x123da4,50,56),(0x141449,51,56),(0x30e72,53,55),(0x56567,54,55),(0x2091f1,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2289b,![2,-3,4,0,0,-2,0,-3,-1,-1,1,4,2]),(229,![12,4,-4,0,40,-29,-24,22,-9,-9,-6,-9,9])]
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
theorem conclusion : AffineWireTree.Solves t3055 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3055

namespace W113Vega13.C00.N3057
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3057
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3057.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x147f09ff90cef05c7dc1b8,0x1000210101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0x4044015a47932bb30fef8,0x1001010200110,[.raw 2 0x1f77fd7 10 0x130020131020a020006]⟩,⟨2,0x742e2b854606838f33380,0x100102111000,[.raw 2 0x37df57f 8 0x131020136020c04]⟩,⟨2,0x2705fe0102502926644b0,0x100101211000,[.raw 2 0x37ddd7f 26 0x1310237333730372f372e032a341d081a60161e151e0f02bb15]⟩,⟨2,0x67e7ca672fa382fe8ef5a,0x100121100,[.raw 2 0x3fdf75f 22 0x1380202290128012701261421141a0a0e3c0d01af11]⟩,⟨2,0x6d459cfc1382dc27ba1d6,0x1000110201100,[.raw 2 0x1fd7f5f 30 0x13a023235032906f0235020141e01ce1d141c281a3c162813320d04e717]⟩,⟨2,0x21a775f075561d1da9346,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13702012e02]⟩,⟨2,0xcc1b8261d3e181186ae8,0x100101211001,[.raw 2 0x37ddd7d 10 0x1310200040130020a04]⟩,⟨2,0x27fbbe9ef60180f86add2,0x111001210011,[.raw 2 0x357ddf5 30 0x3235032906f0235020141e01ce1d141c281a3c162813320d04e717013a02]⟩,⟨2,0xf33ef4a481fe9c1ab9d4,0x1100100110200,[.raw 2 0x17df5ff 10 0x133020b040136020304]⟩,⟨2,0xbf1e5385a96a261d14f7e,0x200111100,[.raw 2 0x3fff55f 17 0x138020a3a0531041d0216020e020d050d]⟩,⟨2,0x2a906436aee45a2ade25c,0x100201111000,[.raw 2 0x37fd57f 17 0x131020a3a0538041d0216020e020d050d]⟩,⟨2,0x17bd961a44279b77f4d36,0x1011210000111,[.raw 2 0x1d77fd5 17 0xa3a0538041d0216020e020d050d013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3057.length) := [(0x5679a3107308d18499200,3,38),(0x609c29b07b978ea871176,3,41),(0x106b028e2b58d109bbd4a,3,42),(0x5fbc2e338ede4d628d6e,10,42),(0x5e2ed42b59fbb30cefb7c,13,13),(0x3f37fcaa2bfb46cb4c84,13,39),(0x6e0a8be0d49d6afd4d214,14,14),(0x27211a60e4cd67c3aad34,14,31),(0x41bcb6f8decd262cc6c,14,39),(0x3fbfdab1b46a72799bae,14,40),(0x6259d020aeb60ffdee100,15,22),(0x43524aa585b074aeb020,15,31),(0x1d332da7c98da612313aa,15,49),(0xbae12431d6bdc0746e44,16,16),(0x326282081bfc44754e2dc,16,26),(0x189bb280e14dcd6c01004,16,31),(0x16a9c5138bb43a363cff2,16,52),(0x16553c3b23821dfc59d38,18,18),(0x521cd6ef6a944c77131d0,18,22),(0x252f83ebb6ba185176004,18,26),(0x203c8c191e393a0ad4380,18,31),(0x29c238282b2364c05a928,18,33),(0x7b0c5d12ad15ac7c503e2,18,55),(0x993ffc28bf59d3afb3908,20,22),(0x1a9a3ea22d4eb85acad798,20,35),(0x37c3dd52f899f58422154,20,48),(0x61d2c1f23c0183692b102,20,53),(0x1d332da7c98da612313aa,21,51),(0x3121aae60313caff6790c,22,23),(0x7570285871affcaa7d3dc,22,24),(0x3190ce7c85710a384e6b0,22,26),(0xc68f0b443577c02de85e0,22,33),(0x237d87c9b3dfd33b747c,22,40),(0x49ec7734936e6efb378e,22,41),(0x231b7ae9be8ed19d11c,22,42),(0x1d332da7c98da612313aa,23,43),(0x842e7ec88209f49fb9310,24,49),(0xdb435b5d8a82e149f090,25,26),(0x3ee8f53946ad66efa3804,26,26),(0x25be508ccf443afba68f0,26,31),(0x19b42a92f702d9d5f347f4,26,49),(0x1b23f53ae8feeefeaa07a,26,58),(0x1e825329df511970b35b3c,28,29),(0xbd0b57ff3e67d00a301a6,28,56),(0x762c6eaac909461704038,29,29),(0x12194cdadb2905a2597f4,29,39),(0x480a19ec102613c94e05a,29,54),(0x1037df6fae724f95347686,29,56),(0x1bfe168439c1114b464e0,31,31),(0x3cfb59d29253e9a388c5c,31,33),(0x61d2c1f23c0183692b102,31,43),(0x2a0ec213cb3dd55a9a7a8,32,33),(0xf290378684e63cbe14cc4,33,35),(0x1da1fb2af73befca3262,33,42),(0xd79acb750dba2c03721b4,33,43),(0x152d13894cf7bc4e97f3e6,33,49),(0x669500dc24105da0e3322,35,40),(0x15a803f130fcff356c984,35,41),(0x219d432dd9f175973980c,36,38),(0x2b2585a68c24d00eb1420,36,42),(0xa8b55f896e660a3fb17a,38,45),(0x21d84745f152751ded6fe,38,49),(0x8323c28f6edf2bf54b8d,38,57),(0x416afa3eb98c22e51e21b,38,58),(0x1442781b5873ccf084a94,39,43),(0xf634166a314ef38de040,39,46),(0x110931d8a9c32648c6d72,39,55),(0xf0e1c1ad8ddcd975379,40,40),(0x399bec627e9d40f29736f,40,46),(0xe86714c9a9933153b1e,40,47),(0x274f118f450294d2ca5c4,40,52),(0x1be925361ea958fb7b99a,40,55),(0x23cdeacd2b097658aef63,40,58),(0xf1c38298cf46ccd655bb,41,45),(0x192de9890e6b9f3a1ae0c,41,56),(0xa06de6a7444fe50d81d8,42,45),(0x221dcc9179ae386a43f3b,42,54),(0x2a13c83168a971a308382,42,56),(0xc24bbbe7ca6897d4fb5d,42,57)]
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
theorem conclusion : AffineWireTree.Solves t3057 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3057

namespace W113Vega13.C00.N3058
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3058
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3058.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0xd99b4de0fcdf87b498,0x1020110101100,[.raw 2 0x1fd775f 6 0x13202013a02]⟩,⟨2,0x6c5c9dc27f4fc3f6d4,0x1001100110200,[.raw 2 0x1f5f5ff 10 0x133020904012e020304]⟩,⟨2,0x4db6dd7725cd3d73a8,0x1000110121100,[.raw 2 0x1fd775f 17 0x1e34192c01290a240a1f0c183c0d013a02]⟩,⟨2,0x8cc4f47a73ff6eb386,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13702012e02]⟩,⟨2,0x943215ac76a20d5c2c,0x1001010100120,[.raw 2 0x1f777df 10 0x13002013a0224020306]⟩,⟨2,0x2d6ffad0e87f448b0,0x1001010200110,[.raw 2 0x1f77fd7 10 0x130020131020a020006]⟩,⟨2,0xb4886b87c88a4d5110,0x100102111000,[.raw 2 0x37df57f 8 0x131020136020c04]⟩,⟨2,0x533a1f5fd004a699c,0x100100111200,[.raw 2 0x37df57f 8 0x12b020136020c04]⟩,⟨2,0x2a08ebf8c04d8c9ec8,0x110101211001,[.raw 2 0x35ddd7d 10 0x131020a020006013002]⟩,⟨2,0x2c8f019f25f8689758,0x101001210011,[.raw 2 0x377ddf5 17 0x13a01350131012d02220200020d013202]⟩,⟨2,0x250e7a5f8503c18528,0x110101010021,[.raw 2 0x35dddfd 10 0x13a0224040130020304]⟩,⟨2,0x21cc8bdbf670ad1698,0x1100100110200,[.raw 2 0x17df5ff 10 0x133020b040136020304]⟩,⟨2,0x3c98dc301121e4528c,0x110101020011,[.raw 2 0x35ddff5 10 0x13a0224040134020904]⟩,⟨2,0x1042ed665a6e1c2e,0x1102100111000,[.raw 2 0x17df57f 6 0x13702013602]⟩,⟨2,0xd12838c184cf96e2c,0x100101211000,[.raw 2 0x37ddd7f 26 0x1310237333730372f372e032a341d081a60161e151e0f02bb15]⟩,⟨2,0x8276cc324fe9cfcb4c,0x100111200,[.raw 2 0x3fdf57f 22 0x13802012a01290128012701261421141a460e01af11]⟩,⟨2,0x10f5d664780dcef81c,0x1101200111000,[.raw 2 0x177f57f 8 0x137020136022404]⟩,⟨2,0x2d3953f6dda7550c4,0x1111001020011,[.raw 2 0x157dff5 10 0x13a020c040138020704]⟩,⟨2,0x750fbd7791b9faff0,0x100101211001,[.raw 2 0x37ddd7d 10 0x1310200040130020a04]⟩,⟨2,0x4610aad0d38e0f59b8,0x110011001211,[.raw 2 0x35f5f75 10 0x12e0203040133020904]⟩,⟨2,0x98fc9ba3ede212296,0x1111011000211,[.raw 2 0x1575ff5 22 0x12a01290128012701261421141a460e01af11013802]⟩,⟨2,0xe3763b47f37ba7ba6,0x1111011020011,[.raw 2 0x1575ff5 22 0x2290128012701261421141a0a0e3c0d01af11013802]⟩,⟨2,0x79f88856daadbf7c8,0x111011001211,[.raw 2 0x3575f75 10 0x136020b020306013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3058.length) := [(0x2ad79aad103e789c458,3,15),(0x461efd52b13025b7c58,3,16),(0x27d447976751d163a50,3,18),(0x183aaa4863d08e1308,3,40),(0x19a5b1dfd4bdb5b2280,12,14),(0x11afa250a3632f6ba,13,55),(0xd20c38f04b793206a0,14,52),(0xf2b820b16d34434364,18,49),(0x7c93b8be152ddfc810,18,52),(0xfa51dcbce8bfca85c,20,40),(0xc96636c1d596254bf0,20,47),(0x44d2b45fd00d6f094c,20,49),(0x242defc524f1f03af80,20,56),(0x16dcee47b4d2c5e8e60,21,36),(0xae7c5ef753fe181e8c,21,50),(0x22756a5b305aed32c,22,39),(0x1a657cca405480c0f18,22,48),(0xa2c47b614f269f4700,22,55),(0x374c2f84231f8f18d18,23,35),(0x10b64adc68ea82d1d8,23,47),(0x6922ed753395609bd8,23,57),(0x1feebb830333d436044,23,58),(0x631fb576578f769f68,24,45),(0x20918263699927b2f54,24,47),(0x1963a62e6d277ea80c0,24,49),(0x14989f1f262ee5df8d6,24,56),(0x3f6f532919ccc39b508,26,36),(0x773407eaf50ef1c628,26,47),(0xdb63eb0f70ac10e904,26,55),(0xb0874b0901da9af976,26,56),(0x4b7d5d1a8f014f49f0,27,36),(0x784024100f333fec68,28,56),(0x133e8f56c7ba868dbe0,29,29),(0x2163429bf01757a128,29,39),(0xf123543b737792a8,29,40),(0xc08c9dbeaaf1eabb22,29,56),(0x23831069284d38877d0,30,36),(0x6a0d25aec68b7a80f8,30,56),(0x289045fbee26cd81b0,31,31),(0x2666d3d450749de488,31,36),(0x15d3ecc4773e3082f48,31,46),(0x14496bc73e6f6212a5c,31,49),(0x3d779ee2f46f1d760e0,32,36),(0x17c7c0d251442d2819c,32,55),(0xcb7ff2c11700b5237e,32,56),(0x63da54e98e151b240,33,56),(0xc0422ef6de2aede78,36,42),(0x52ca1481f47b1aa9f0,39,48),(0x2fe6e6336d20391224,39,50),(0x19ee0204639579b8e4,39,57),(0x19730faf8252bcf514,40,50),(0x81ab85dd618b83c66,40,55),(0x19b48f7857c97c3fc,40,57),(0x17d6e05de0497c245e,41,47),(0x1316be2669e176dc8,41,50),(0x422519d278c2b6cf9f,41,56),(0xcf68a4745b5eaf6b2,42,47),(0xc29b3a471e25fbcb6,42,50),(0x29092dfd9c23db5aed,42,56),(0xc752c13021e2ffa68,42,57),(0x2243340634f25707422,44,52),(0x16f6ba1894f93617ce2,45,48),(0x72426c30ea66114552,45,53),(0x262a55683e0364635ac,45,55),(0x1b518ee1812818134c2,51,52),(0x9f8b68ebb4ff8f6fc2,52,55),(0x15c9949765eab35104f,55,55),(0x29d364364dc0ffd9ffd,56,56)]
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
theorem conclusion : AffineWireTree.Solves t3058 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3058

namespace W113Vega13.C00.N3061
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3061
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3061.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,69894,0x1000100121100,[.raw 2 0x1fdf75f 17 0x12c02053905340a23021f041d040d0a0d]⟩,⟨2,0x2a474,0x1001100110200,[.raw 2 0x1f5f5ff 10 0x133020904012e020304]⟩,⟨2,0x3e0cb,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,304,0x2000100110100,[.raw 2 0x3fdf5df 8 0x133020138020304]⟩,⟨2,0x343f7,0x1001010200110,[.raw 2 0x1f77fd7 10 0x130020131020a020006]⟩,⟨2,0x25f04,0x1010010200110,[.raw 2 0x1df7fd7 25 0x13a02053905350531052b021f021d061c021a021906121e15]⟩,⟨2,37517,0x110101211001,[.raw 2 0x35ddd7d 10 0x131020a020006013002]⟩,⟨2,5089,0x101101210001,[.raw 2 0x375ddfd 33 0x19390187356e337d316e2f032a041f281d441c0e130a121e0002c019013a020304]⟩,⟨2,90466,0x101101211001,[.raw 2 0x375dd7d 25 0x53905350531052b021f021d061c021a021906121e15013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3061.length) := [(2281,0,0),(4685,0,1),(4634,0,2),(4719,0,3),(4860,0,4),(4700,0,5),(4789,0,6),(4700,0,7),(4797,0,8),(4565,0,9),(5008,0,10),(4597,0,11),(4551,0,12),(34794,0,40),(3000,1,1),(4807,1,2),(4714,1,3),(4033,1,4),(4699,1,5),(4214,1,6),(5011,1,7),(4806,1,8),(5314,1,9),(3221,1,10),(5106,1,11),(5780,1,12),(2405,2,2),(4709,2,3),(4692,2,4),(4726,2,5),(4459,2,6),(4880,2,7),(4515,2,8),(4863,2,9),(4692,2,10),(4677,2,11),(4803,2,12),(2362,3,3),(4743,3,4),(4717,3,5),(4740,3,6),(4695,3,7),(4725,3,8),(4725,3,9),(4707,3,10),(4734,3,11),(4700,3,12),(0x56858,3,16),(25659,3,38),(0x2b23e6,3,47),(0x200f4,3,50),(0xd2fe9,3,57),(2471,4,4),(4762,4,5),(5025,4,6),(4582,4,7),(4698,4,8),(4446,4,9),(5306,4,10),(4585,4,11),(4297,4,12),(2343,5,5),(4849,5,6),(4648,5,7),(4790,5,8),(4572,5,9),(4866,5,10),(4681,5,11),(4590,5,12),(2246,6,6),(4793,6,7),(4478,6,8),(5048,6,9),(4949,6,10),(4728,6,11),(4632,6,12),(2315,7,7),(4797,7,8),(4605,7,9),(4582,7,10),(4735,7,11),(4743,7,12),(2341,8,8),(5107,8,9),(4329,8,10),(4922,8,11),(5097,8,12),(2150,9,9),(4529,9,10),(4716,9,11),(4822,9,12),(2951,10,10),(4469,10,11),(3895,10,12),(2370,11,11),(4842,11,12),(2516,12,12),(0xba674,12,29),(0x24956d,12,35),(0x142194,12,43),(0x60964a,12,52),(0x8abc6,12,58),(0x459c6,13,45),(0x28ba4,13,51),(0x541a1,14,36),(0x19bdd,14,45),(0xb01ba,14,47),(0x80073,14,49),(10337,14,56),(4777,18,40),(95831,18,49),(0x4b11e,18,52),(20570,22,45),(0x2e6d1,22,51),(0xc422f,22,52),(0x9be52,22,56),(0x50369,24,45),(0x52155,26,51),(15464,28,40),(0x622e0,28,51),(0x1372aa,29,36),(24443,29,40),(0x10b362,29,44),(0xd8d33,29,45),(0x1360c1,29,47),(0x95441,29,50),(78397,29,51),(0xca3fb,29,55),(0xb4ac3,29,57),(0xb4f3e,31,36),(0x4cd91,31,49),(0x34c50,35,51),(0x9f203,36,43),(0x473983,36,46),(0x520891,36,52),(39539,36,54),(0x7cf32,36,57),(0xaa2d8,36,58),(3206,40,43),(56164,40,47),(0x1dbd1,40,49),(51507,40,53),(0xc1978,44,47),(0x2a1640,44,49),(0x11a7ec,44,52),(53184,44,55),(0x158a79,44,57),(79310,44,58),(0x3418a,45,47),(0x9f901,45,48),(0x44f12,45,51),(0xf281c,45,52),(72048,45,55),(0x1fc26,45,58),(0x22e5c,47,49),(0x1629f8,47,52),(0x1cd712,47,57),(39880,49,51),(0xea3fe,49,53),(0x1383da,49,57),(0xbb8ce,50,50),(0x6b335,50,52),(0x1ddae,50,58),(0x1d47ff,52,55),(0x12a771,52,57),(0x43d28,54,55),(67195,55,57),(79430,57,57),(0x1e6ad8,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1588,![40,-27,27,0,-25,4,23,-14,-6,-6,-23,14,8]),(1252,![5,-40,0,0,17,3,8,-4,-10,-10,37,-9,-24]),(2154,![4,-2,4,0,-4,2,-7,2,19,16,-19,-9,-40]),(592,![11,-23,-15,0,12,10,-28,9,-23,40,-10,11,13])]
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
theorem conclusion : AffineWireTree.Solves t3061 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3061

namespace W113Vega13.C00.N3062
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3062
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3062.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x188fb6e729e6a460242ba,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13a0132012d06012e02]⟩,⟨2,0x18e321926e366a5ba8fc4,0x1002010100110,[.raw 2 0x1ff77d7 8 0x13002013a020a04]⟩,⟨2,0xb1bd021262e65851ef9e,0x1000100121100,[.raw 2 0x1fdf75f 17 0x12c02053905340a23021f041d040d0a0d]⟩,⟨2,0x25d35ebd2c3550c73c1ac,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013802]⟩,⟨2,0x1ee92089a89c454f897c,0x1001010100210,[.raw 2 0x1f777f7 12 0x13002013a012e012c020a08]⟩,⟨2,0x1cb203c6722d956d30d64,0x1001010101210,[.raw 2 0x1f77777 14 0x130020304013a0133012e020a08]⟩,⟨2,0x20e6058e9205bc0e07768,0x100102111000,[.raw 2 0x37df57f 10 0x1310201380136012c06]⟩,⟨2,0x49027b6e5ef737e08e0,0x100101211000,[.raw 2 0x37ddd7f 26 0x1310237333730372f372e032a341d081a60161e151e0f02bb15]⟩,⟨2,0x5067eb86d8ff7c34e804,0x1010210100110,[.raw 2 0x1df77d7 10 0x1300224020a06013a02]⟩,⟨2,0xab4ce8642d976c5425ba,0x1010110201100,[.raw 2 0x1dd7f5f 12 0x13202013a012e012d022208]⟩,⟨2,0x24a4b46137ee6abbb510,0x101201011001,[.raw 2 0x377dd7d 10 0x13a0201300224020a06]⟩,⟨2,0x4abe0517b4bfd27f5c12,0x112101011001,[.raw 2 0x35ddd7d 8 0x13a020a04013002]⟩,⟨2,0x84223d1c6772eb858fac,0x101001210011,[.raw 2 0x377ddf5 12 0x13a012e012d022208013202]⟩,⟨2,0xc3d84e9ccba97ba1589c,0x110101010201,[.raw 2 0x35dddfd 14 0x13a0133012e020a080130020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3062.length) := [(0x291d1063ad0420e1094bc,3,15),(0x6f64f24a7a965c86f706c,3,16),(0x67a9cb9b5e9b2a0f4992,3,40),(0x1189897bc718fc2f9021c,10,40),(0x1476f8407a575dd93a404,13,13),(0x134a744864f23c0de77d8,13,52),(0x34017b6b96bf30cd1d23e,13,56),(0x27c59a2b153187092bf46,14,45),(0x4116e291b7ca529c87306,14,46),(0x158d9990fc5189d0ca97a,14,56),(0x44b2c3913c1cdf9acee7c,15,36),(0x10c62ba3e04c409cc1d18,16,29),(0x69026f5ae08867ebb0fee,16,52),(0x1fd1358effa75447fe252,16,58),(0x17bc0c1c46ad627b5c33c,18,49),(0x216c5962abe28278682ae,18,52),(0x25078786eaea243490f34,19,52),(0x40f819ab551071a4e597e,19,58),(0x11986db5446536c19b974,20,29),(0x15990de557fa7dfd58baa,21,51),(0xb80b774dbf4746739ac,22,39),(0x38648c94dc51d6bbc922,22,40),(0x3560f0e852fdc8c24836e,22,51),(0x26741ecd976d3da94df2c,22,55),(0x3d5031b2bd6bc7f28f9da,23,47),(0x1b844b18c425f29ce7370,23,49),(0x385018ebfd07f5abc343c,23,52),(0x20dcb949cbf6f84e5ec5e,24,49),(0x29dc52909459069a2a6f8,25,29),(0x23e55421db8cecd3b1ec,25,46),(0x308f16b8c0cbfe5bb6790,25,51),(0xd3597fd04ed59995ec60,27,36),(0xbe24bb3d10a4fb261704,27,47),(0x2ad6a8d5391933540e3e,27,49),(0x9ab671ad9330b05b1d0c,29,29),(0x1cfb399598dbb3559671c,29,31),(0x39937bec8ca8d40da2714,29,36),(0x236bafbea9c2beb2c7e4,29,40),(0x1179304a120b20ad3e4a,29,41),(0x2a6ee71ff8babdf99060e,29,49),(0xb9fdeb87a61955cfeb86,29,57),(0x245cf5f279bae1f0f490,30,36),(0xe5bd17952a5ee925fbbc,30,51),(0x262187762dde81381b99e,30,57),(0x11c3a28fd56d5379da18,31,31),(0x2136838955d44319cac16,31,47),(0x8f4ec4e8140d2e38e6a38,32,36),(0xc8ee9eba81d0c31ecbc6,32,50),(0x1a412b4e75305d1105a8,32,57),(0xfcf41a5a15e980171bdbc,33,36),(0x1cb4668df3eca4680154c,33,47),(0x38d5dd8af851a1c056b30,33,49),(0x1fac8bd31264c5016bb30,33,56),(0x5c2dc9f22f3ff3c3da7c,33,58),(0x12204115fced132030ca4,35,40),(0x931f8a575ac560488e140,35,51),(0xe9814fb55473279fabf32,35,58),(0x89c3f5c484bcbe036d64,36,38),(0x10638c35468520f0ffa7,38,45),(0x132df6d116d211dea73,38,47),(0xfd931b763c2dcedff6a,39,45),(0x3051b927b5410d5f52ec,39,48),(0x9d20333665e250923ff,39,51),(0x13e83082819ed35fb4d,39,52),(0xba414d14110f2a5738d7,40,49),(0x4794d813735753b29e0,40,54),(0x2c4b4f70cdaf4ab5a69f,41,52),(0x6644b9d0292af3c15daa,41,57),(0x610959e4705d8f290e27,42,51),(0x175e8d97905aa47dfd22b,43,58),(0xf1e56327e1f3bd3cd890,44,55),(0x3e037542d573017d8c68e,45,55),(0x46dd356b44b4b19a43107,46,53),(0x46725501dad505becb9de,48,48),(0x1d9d6007e77c08b7a17cf,49,58),(0x6838f5448a548ca50a271,50,57),(0x1ea345adca9cf30eabd97,54,57),(0x3e037542d573017d8c68e,55,55)]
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
theorem conclusion : AffineWireTree.Solves t3062 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3062

namespace W113Vega13.C00.N3063
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3063
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3063.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xd9955f3eea594,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13702012e02]⟩,⟨2,0xe3f1020726f46,0x1001010101120,[.raw 2 0x1f7775f 21 0x130020304053905340531052e1424081d0216140f]⟩,⟨2,0x21b560a838a24,0x1001010100120,[.raw 2 0x1f777df 21 0x130020539053405310a24021f061d021614030f11]⟩,⟨2,0x28d75ca2ed1a8,0x1001010200110,[.raw 2 0x1f77fd7 21 0x1300205390531052f0a240220021f041c02160f11]⟩,⟨2,0x13de8b76a9128c,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x1453c4dd32be0a,0x110101010021,[.raw 2 0x35dddfd 21 0x53905340531052e1424081d0216140f0130020304]⟩,⟨2,0x2e3ecbd682b90,0x110101011021,[.raw 2 0x35ddd7d 21 0x539053405310a24021f061d021614030f11013002]⟩,⟨2,0x6cffecd345ccc,0x110101211001,[.raw 2 0x35ddd7d 21 0x5390531052f0a240220021f041c02160f11013002]⟩,⟨2,0x6f2e993c448c2,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x13302012e0209020306]⟩,⟨2,0x9d191a3bfcec0,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0xb944768cd39fe,0x1010110201100,[.raw 2 0x1dd7f5f 27 0x1320205390f350f31052f0a2d052b0a230a22061d04160a001917]⟩,⟨2,0x22137e4467442,0x100102111000,[.raw 2 0x37df57f 10 0x1310201380136012c06]⟩,⟨2,0x5d10d96e05ea0,0x1211011000011,[.raw 2 0x1d75ff5 6 0x13802012b02]⟩,⟨2,0x7fcfd3d0dde98,0x1011010200111,[.raw 2 0x1d77fd5 26 0x37333730372f372e032a341d081a60161e151e0f02bb15013102]⟩,⟨2,0x52f40a504a546,0x1011012000111,[.raw 2 0x1d77fd5 10 0x1380136012c06013102]⟩,⟨2,0x245f72568980e,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3063.length) := [(0x15007a89a3bb1e,0,56),(0x4518b5d698710c,3,13),(0x188d5bd1ad8fe0,3,14),(0x61a58da5b57f18,3,16),(0x468508595d4d78,3,19),(0x3a2b7b75989a08,3,26),(0x5ae6f1a9cf1732,3,51),(0xdc06eb440e2ef6,3,57),(0xe512430e87e4e,13,44),(0x359e8ef413bb20,13,47),(0x25209eb389f250,14,47),(0xe381e90abeba0,14,57),(0x112e6d4318ad4,18,34),(0x595fc28711bc48,18,35),(0xbaa57b6b5a9dc,18,47),(0x25b3374a4e90bc,18,48),(0x3ed723d7d3409e,18,49),(0x2d3954ada1a38e,18,52),(0x8b0ca2c565612,20,47),(0xf34b2e693e0,22,39),(0x4e08bbb84418,22,40),(0x27358327482e46,22,47),(0x22b53ff8c390f0,22,50),(0xa599d5f4b1e18,23,29),(0x630c91afb3f28,23,34),(0x15f208333e5f6,23,45),(0xf73d41b2119c6,23,47),(0x568c1c853ab4a,23,49),(0x8dbd88b9daa4c,23,57),(0x11de9e2d08f6cc,24,29),(0x125cf8e77fefbe,24,45),(0x3869580129f8ce,24,47),(0x4e268060c02556,24,49),(0x26c4dfbcec932,24,55),(0x2379482819b92,26,47),(0x1b86b2a0958018,27,49),(0x7995828f56e0c,28,36),(0x16c68ef70a8e04,29,29),(0x15a0c3d67267170,29,36),(0x2424e43783af4,29,40),(0xf31348781dc78,29,45),(0x10ea053eb177a2,29,47),(0x158f5c70f659f2,29,49),(0x571d892c7a4c46,29,51),(0x213b3d50df2b92,29,55),(0x951a617cc10b0,31,31),(0x5356a59a0e76,31,40),(0x3a055a828ff9a,31,47),(0x1a3ccc940ab9d4,31,50),(0xa7370c73cbcb0,31,57),(0x438507813cf644,32,36),(0x8b70446d47d3a,33,47),(0xf898aab0bd4a1a,36,43),(0x159568bb2dad9ca,36,46),(0x25746a3c7eb438e,36,52),(0xc2349a44cc4d38,36,54),(0x223d77f2db6db,39,54),(0x13e81531969f,40,51),(0x148543ca9a5888,43,50),(0x1f6fb26ab7d1e3,44,45),(0x2872be8adf4b14,44,47),(0xc32d5644601b94,44,52),(0x1987db9438ce2e,44,55),(0xaf22419bcc37ac,44,57),(0x18f7f1093be5b5,45,55),(0xa8ac98c85cdb7f,48,48),(0x104dbf69fce46,48,54),(0x64474e7c218547,49,50),(0x3680166eee8dbb,49,54),(0x359d58e86f9f28,49,55),(0x5d21153a003e12,50,50),(0x21745074bebef5,52,55),(0x9479dd80696e0c,53,57),(0x1d471b22f435c0,55,55),(0x8096c0287190e4,56,57)]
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
theorem conclusion : AffineWireTree.Solves t3063 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3063

namespace W113Vega13.C00.N3067
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3067
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3067.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x33e0cc64f8d9d7f4d0c4b52,0x100100121100,[.raw 2 0x37df75f 23 0x12b0205380a370532052f052d052c041d060d14030f13]⟩,⟨2,0x849a878cd849f867f2f9a80,0x1000210101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0x60355ab8f0c56d70332d990,0x1001010200110,[.raw 2 0x1f77fd7 10 0x130020131020a020006]⟩,⟨2,0x86cd2e6dc394fd4d48e4bca,0x100102111000,[.raw 2 0x37df57f 8 0x131020136020c04]⟩,⟨2,0x426efcdbecd5cddff711c96,0x1000100110200,[.raw 2 0x1fdf5ff 30 0x133020a3905361935232e052b01260a230e1d0a16060e020d01b4034b19]⟩,⟨2,0xa60504ec422a94c2edb47e6,0x1000120101100,[.raw 2 0x1fdf75f 19 0x13a02053905340a23021f041d040d0a030a0f]⟩,⟨2,0x99d821d9405c781e219648,0x1001100110200,[.raw 2 0x1f5f5ff 10 0x133020904012e020304]⟩,⟨2,0x722297c40c9999956d77e6,0x100101211001,[.raw 2 0x37ddd7d 10 0x1310200040130020a04]⟩,⟨2,0x8f05c089a201752f7b1390,0x1000110201100,[.raw 2 0x1fd7f5f 30 0x13a023235032906f0235020141e01ce1d141c281a3c162813320d04e717]⟩,⟨2,0x7767ff2f52a4697e117884,0x110101211001,[.raw 2 0x35ddd7d 10 0x131020a020006013002]⟩,⟨2,0x36decde79407fb11a6058c4,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013a02]⟩,⟨2,0x3f8a5a42562b3e02a5a49c,0x111001010211,[.raw 2 0x357ddf5 21 0x5360534052c052b0a23061d040e0a030a11013a02]⟩,⟨2,0x423df86c46d3b972d392bcc,0x1010010200111,[.raw 2 0x1df7fd5 12 0x1370222020c060131020904]⟩,⟨2,0x21a25e5c687727f8a1ae59a,0x1011210000111,[.raw 2 0x1d77fd5 15 0xa3a0534061d0216020e050b013102]⟩,⟨2,0x31d2031192df315e21b636,0x111101200011,[.raw 2 0x355dff5 17 0xa3a05310a23061d0216020e050d013402]⟩,⟨2,0x26f73ede71b8952c65d390,0x10011001211,[.raw 2 0x3df5f75 12 0x1370203040133020b020906]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3067.length) := [(0x3dfc349274a2b19923610d6,3,39),(0x400fe8b5ec3922417459d26,3,40),(0x8389c98bc6d5260bb5f88a,3,41),(0x39604c9659deb169e5edd5e,3,42),(0x12ae1bc3dd9b7d73defb9580,13,14),(0x142091f67648b1f4cf42210,13,17),(0x1f0593b5f61c9e72c8729c,13,18),(0x17d6e6d521deb3d6eb68cf6,13,52),(0x18e3cceb675843259619848,14,14),(0x147beadaa0ccfe854c12fa0,15,22),(0x85bae9126a3af714aea080c,15,52),(0x185b776d05cd9c59e773c40,15,55),(0xf9309049a2ab3c1cd6c68,16,22),(0x1a6cd16d02f501aebbcdf90,18,18),(0x65112a5e1e1c05da80e86ae,19,43),(0x48c60b6690118452001cc34,19,52),(0x301951db45c50145c5d3788,20,22),(0x61c79e831edb6f72e750cd0,20,35),(0x13f0dc974a94494e97c334e,20,55),(0x24cf27ebfe05e52a834f6f2,20,57),(0x79ab3d3f072ae064d4aa2c,22,22),(0x50305761cf7c7d64278ae4c,22,31),(0x3640aea01002ade5d529a18,22,33),(0x10f0a0e5a2f723f8efcf388,22,41),(0x1f94f75a3e32a4bf15b00d2,22,50),(0x8f79174703ff0e1a069482,22,55),(0x27cc18cc0581ccaf6b86a5a,23,43),(0x3548273935f067b1badfbba,23,47),(0x8b63dd03728407a50366154,24,49),(0x4bf3f4cc0563c5cdcc24666,25,45),(0x476cf5e3f08fdf1af6deae,25,48),(0x3b399ba325031b4112c85c4,26,26),(0x6762caa9af763136c837d22,26,44),(0x284fb855501a6a4931f22b8,26,45),(0x837be9827b221cb01885c76,26,52),(0x161fb059b1a8ebcd94887f6,27,58),(0xdcb579ee40d43c3abc2e2a0,28,29),(0x7e207681b64bcd9b0aee36,29,39),(0x8f58d1c2a59ebd13b5e7ac,29,42),(0xdc42ad3f737b52cc88fed2e,29,45),(0x1051914e2c44e2a8219e3c3a,29,57),(0xb4b4a7ee80b3aa330c24f72,30,44),(0x209b21b315b557e66a43d9c,31,31),(0x3a7c30f44142e17a9d5b4ce,32,51),(0xdb97e52cd6bf6b18a850e40,32,55),(0x1612f1b5a545ec99f0e2a68,33,33),(0x1975670b7b108b9f02f7d172,33,43),(0x5ca2954f15f2fcbd0928d02,33,46),(0x13a60e17c609bb79eb53280,35,38),(0x3cd2567664d449c0e40f998,35,40),(0x3d426f2eb23acaf18b8a8c,35,41),(0xddfbebb6cde27ad8e13bc1,38,44),(0x25396073a6254da243bccc9,38,49),(0x1e8763376b9a6461a75457,38,51),(0x3387a669b3b9b99aab54b04,38,58),(0x18bd1790a04905d005e1dfb,39,43),(0x1282e96c4bf76706bfd46b5,39,48),(0x172c8a720897ab34415035b,39,53),(0xff2ae616075645c647e79,40,40),(0x27e41284fde7dfbdb6babe4,40,43),(0x79db3b8b430bf35cfc9a3a,40,49),(0x192209c442ec53f6ef5bf32,40,55),(0x2ac83c6b1f53d36853b3cd,40,58),(0x41759a4209fa24f978039c,41,43),(0x36a3adba7c81fb00b3bc4e,41,44),(0xb83313bfec3a84df99571,41,48),(0x2703eb23af88bbb41044e2,41,52),(0x150cbccb56f8b6918e8aab4,41,55),(0x3aea848eba53291e3d4356,41,57),(0x71531a7b37e25d192bf9bd,42,43),(0x232e8a316a5e55e10daf108,42,44),(0x2718235cd8fa64fbb7db768,42,55),(0x1753facc751abf0bf9ee8a,42,57),(0x1d1a919cbb9911943e6db84,42,58),(0xf22dae57a54c9f80a450a,45,45),(0x51dfc69d4ff32cfbefc8b40,57,57)]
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
theorem conclusion : AffineWireTree.Solves t3067 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3067

namespace W113Vega13.C00.N3068
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3068
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3068.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x12382548aeef21396ce404e,0x1001010100120,[.raw 2 0x1f777df 10 0x13002013a0224020306]⟩,⟨2,0xaba0b26405989a828509f8,0x1020110101100,[.raw 2 0x1fd775f 6 0x13202013a02]⟩,⟨2,0xaa64362e5038207a12e8c8,0x1002110101100,[.raw 2 0x1fd775f 6 0x13802013a02]⟩,⟨2,0x21017a45a5b1f83c5b4be,0x1001210101100,[.raw 2 0x1f7775f 8 0x13802013a022404]⟩,⟨2,0x87f124f5952175a6c76238,0x1000100110200,[.raw 2 0x1fdf5ff 23 0x133021e3a05391935052e01260a1f0a16020e50033c13]⟩,⟨2,0x493e2f13c230c0ce1f012,0x1000100111200,[.raw 2 0x1fdf57f 23 0x12c021e3a05391935192e0126021f081b0a16020e5013]⟩,⟨2,0x119943d67e437a91efc44a,0x2110101100,[.raw 2 0x3fd775f 10 0x139020304013a020c04]⟩,⟨2,0x60de6e75c04f68d812b9c4,0x1001100111200,[.raw 2 0x1f5f57f 10 0x13a0138012c06012e02]⟩,⟨2,0x368871c1124bab59830690,0x1100100111200,[.raw 2 0x17df57f 8 0x12c020b04013602]⟩,⟨2,0x3c0ba09a0262eb8441f42c,0x100100121100,[.raw 2 0x37df75f 23 0x12b0205380a370532052f052d052c041d060d14030f13]⟩,⟨2,0x27b83e71350f5d38e9201e,0x1100111200,[.raw 2 0x3f5f57f 14 0x13a0139012c020308012e020c04]⟩,⟨2,0xc006b7631917316d39d39c,0x101101210000,[.raw 2 0x375ddff 18 0x13a01390131020c0801370222020c020308]⟩,⟨2,0x51a69ce365431bff0c7c36,0x110121100,[.raw 2 0x3fd775f 23 0xa39143405310a24021f061d02160a030f11013a020c04]⟩,⟨2,0x81169e99878623b69a6c0a,0x100102111000,[.raw 2 0x37df57f 8 0x131020136020c04]⟩,⟨2,0x8640d5c4aa3a9f616e721e,0x110101010021,[.raw 2 0x35dddfd 10 0x13a0224040130020304]⟩,⟨2,0x647367236b43e4e928bec,0x110101011021,[.raw 2 0x35ddd7d 10 0x13a0224020306013002]⟩,⟨2,0x262d16b1887afe28a34e0,0x1111001020011,[.raw 2 0x157dff5 23 0x13a020c040a39143405310a24021f061d02160a030f11]⟩,⟨2,0x65921e974d603359e29cd4,0x110101211001,[.raw 2 0x35ddd7d 10 0x131020a020006013002]⟩,⟨2,0x36e9bdd665bb80804e4298,0x1010010200111,[.raw 2 0x1df7fd5 14 0x1370222020c06013a0138013106]⟩,⟨2,0x2d78ff6b23025a8f5a7916,0x1110011001211,[.raw 2 0x15f5f75 14 0x12e020c020306013a0139012c06]⟩,⟨2,0x101650922f8c5dbcd52774,0x101001210011,[.raw 2 0x377ddf5 17 0x13a01350131012d02220200020d013202]⟩,⟨2,0x11adae7bd81ecf1657c266,0x111011020011,[.raw 2 0x3575ff5 8 0x13a020704012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3068.length) := [(0x4f76871d0dc7fc7b056060,3,40),(0x8479800453297b9d2c9d5a,3,41),(0x123823a3e876253548e6c4,13,14),(0xc6fc8ecf8665e4ea711960,14,14),(0x5f1a6a90167935cc3f7888,14,31),(0xe4a6b2dcfb9b75431d2a0,14,40),(0xc2cd202332a33dadd5c0de,14,49),(0x1c2ea3b33f10538417d2c,14,52),(0x1e0fd5a1e1344f452c8c20,15,31),(0x6a80c28f67ce558c3cfba4,15,36),(0x106667c2a35a1d227c4c4e6,15,44),(0x6c4f3fea5e8311b6313cee,15,52),(0xe9942d6defc362a740a20,16,18),(0xe9942d6defc362a740a20,16,22),(0x5971d70c6235194811761c,16,31),(0x20d88cce5a96823dffa6554,17,49),(0x3bc3dc23247d1efce9a04,18,39),(0x13f2a1578da9e19b2e4ac0e,18,52),(0x34e397474db3be01e0ae54,20,22),(0x11c4baecc1462a15e7e1a12,20,57),(0x4202c415bc260cd6275d6,21,57),(0x5457889f64d79ccb7af940,22,22),(0x5999b97a58056abd6e824,22,39),(0x1be8540540016c77272ac02,22,50),(0x146fcc7bab0656a3c01aa80,22,56),(0x14a9bdd9f97e80e2edad10a,22,57),(0x65221635f2556cef6faf64,23,34),(0x2457dd1c0feb7b06d633cc,23,35),(0x353c84db0679a00648bb4fa,24,49),(0x824eca38d70947cf7eb794,24,51),(0x98e6adc1dfdb4b4edf610c,24,55),(0x88ea8afffbbcf1507fe024,25,47),(0x4db50dd49070e47211a58e,25,48),(0x24977df7d80684a21da0a88,26,36),(0x2265656791bc79d50cd95fa,26,44),(0xc582dbee7d5b11af5d86b0,26,47),(0x204a00bc988b2a2664526ac,26,52),(0x23ea88ff0eb347d6af0ed32,27,49),(0xcb8fcb5aac7235ee675858,29,29),(0x9ed014cf67409319642dbc,29,45),(0x9b3fe13e231d59179ae2d6,29,49),(0x35f6130308dd2697861a38,29,55),(0x7c1ca50374e0267a647ddc,30,47),(0x80e221559e403fe7455e2c,31,31),(0xafc9c2607f7820ce4dbfe2,31,43),(0x7745771435460437db0fe80,32,36),(0x954c9061ba51a971c46b0,32,40),(0x1c1d380109edb22629291c4,32,56),(0xad5b609714fd95be78e6ca,32,57),(0x49ce96ed0e933ff531c511c,33,36),(0x111855ea6b31e6c830284,33,40),(0xd6a8264e72dd5339a9a508,35,56),(0x2e72ecaa772357f1f6723e,38,49),(0xf04e1c8585408511314d8,38,51),(0x4fc3c14621c5ebe43cb1d,39,45),(0x2b780f2f679b5056df3f64,39,48),(0x6ab709860a0c98a8742d,39,58),(0xe82d8255331626ae1f2c,40,40),(0xf3cbe6740f62f8cc3a8bb,40,44),(0x11e25067737a3b568ceee5,40,55),(0x3ff49e81d69ba314aa4d48,40,58),(0x2bbbaa4d5c1d2647441950,41,47),(0x1cbc53f59cd4c79f06d15f,41,57),(0x3b14d9a36805d1d1c712ac,42,44),(0x282f87fdd31aa4b2714383,42,47),(0x2f16bc8535a6f794238ddc,42,49),(0x1eefdf7487458c5c400156,42,51),(0x5970bbe48fcd9cc09f245d,42,55),(0x7e6a9bc36eeac82b4b9b3d,45,45),(0x135adc20bf34ba2faa7e6ce,57,57)]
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
theorem conclusion : AffineWireTree.Solves t3068 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3068

namespace W113Vega13.C00.N3069
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3069
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3069.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x3421478422f214a4095094,0x1001010100120,[.raw 2 0x1f777df 21 0x130020539053405310a24021f061d02160a030f11]⟩,⟨2,0x652fc3bc6057456b3aa16,0x1001010101120,[.raw 2 0x1f7775f 29 0x1300203042839283705330a310a2f052e1e2b01295024261d04107d17]⟩,⟨2,0x23825569dedda6cacedee2,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x1d9ed78952ee8a342df344,0x1001010200110,[.raw 2 0x1f77fd7 26 0x130021939323719334b31012a042864221e21141c0a16019615]⟩,⟨2,0x25a2e442e0d391cafc4464,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x1593d963cec1514fe2b0dc,0x100100111200,[.raw 2 0x37df57f 8 0x12b020136020c04]⟩,⟨2,0x363c5d50330cd4883018,0x100100121100,[.raw 2 0x37df75f 25 0x12b02053905380a370532052f052d041d0218040d0a030f15]⟩,⟨2,0x2dcca4705d730f75238034,0x1001210101100,[.raw 2 0x1f7775f 27 0x138022839283705330a310a2f052e1e2b01295024261d04107d17]⟩,⟨2,0x3c5839278256c915ed0a88,0x110101010021,[.raw 2 0x35dddfd 29 0x2839283705330a310a2f052e1e2b01295024261d04107d170130020304]⟩,⟨2,0xe54b10222cfe6dc97fc22,0x101101211000,[.raw 2 0x375dd7f 12 0x13102090401370222020c06]⟩,⟨2,0xcd9378ac0cc9aeb9412ac,0x101102111000,[.raw 2 0x375f57f 10 0x1310209040137020c04]⟩,⟨2,0x57cb398eb0275203bc76a,0x1101102111000,[.raw 2 0x175f57f 10 0x131020c020906013702]⟩,⟨2,0xc5a843f5e8df523bac4ec,0x110101210001,[.raw 2 0x35dddfd 40 0x2f73905d53708fe3305d53106a02e0e2a03292b2832240baa2202981d02d41c0f85190130020304]⟩,⟨2,0xcb7368eb4d1dcbcd1e2ac,0x100102111000,[.raw 2 0x37df57f 8 0x131020136020c04]⟩,⟨2,0x12e17262c6e92c4f56aa1e,0x1001010120001,[.raw 2 0x1f777fd 27 0x12f0205390a3719340a2c0a2b01270221021f101d020e14031917]⟩,⟨2,0x125715ab571b827307b6c8,0x1010110201100,[.raw 2 0x1dd7f5f 29 0x13202053905370f350a31052f0a2d052b0a231422061d021602121919]⟩,⟨2,0xc10280b3d49914fd36b1e,0x1100102111000,[.raw 2 0x17df57f 8 0x131020c04013602]⟩,⟨2,0x11ccbd71274110348c0af0,0x1001010210001,[.raw 2 0x1f77dfd 25 0x12f021939323719334b31322b012a04270a21141d1e166415]⟩,⟨2,0x8f79220816f4fda5410be,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,0x3972934139fadf93f53c,0x110101020110,[.raw 2 0x35ddfd7 29 0xa39143732341933052e142b02270221041f221d040e3217012f020304]⟩,⟨2,0x372a4230f2879319967ee,0x110101021110,[.raw 2 0x35ddf57 27 0x5390a3719340a2c0a2b01270221021f101d020e14031917012f02]⟩,⟨2,0xeac1062e83f33e031f240,0x1010010200111,[.raw 2 0x1df7fd5 12 0x1370222020c060131020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3069.length) := [(0x3a47264f80a75089c87140,3,16),(0x13a467f0029630536da21e,9,39),(0xafe3e306401cdc638e480,10,40),(0x39eb525c26cba269697414,13,18),(0x1adee098bc528ed191e5b0,13,44),(0x73fcabb10248d7df57761c,13,56),(0x2dd0e62e96bc5f48b4b6f4,14,14),(0x112f243a365d2fac8c1f0,14,40),(0x7bac4bf033319d6c1f3e2,14,47),(0x2634f26050b203e1bda052,14,57),(0x2219562a7821674f3ce98c,15,44),(0x77a62fb4eafe5985e067e2,16,52),(0x2752dc8850f1a962bfd790,16,55),(0x33e0312c82071cfcec5158,16,56),(0x1182dce727077fae347614,17,47),(0xcc381281f5303627ae20ce,17,49),(0x1404223896272d4195ee14,18,48),(0xde019060eca9471f53705a,18,52),(0x8b7c4e3f1d157628056c,21,47),(0x47e8729f1e3f8d629a4e0,22,39),(0x1f0f904cbc4c42f6c9bbb4,22,51),(0xcb9b163e9c34a4191d73c,23,43),(0x2422c76759b6eee771adc0,23,47),(0x2f4b3a1c78683a9c43a49e,24,47),(0x6d1318231e6c7dfabcf44e,24,49),(0xf5e4a36a1e0ef46b7fba0,25,47),(0x51aa3ea380922226380070,26,47),(0x4002751212bc7c4f04c77a,26,51),(0x2f0a8e015b8209841e82f8,26,52),(0x783c5e6e79768e7899ad4,26,57),(0x6bdb93234ecf13e01b5f52,27,49),(0x61dd23db6b14650faf8c0,28,40),(0x3308319dda02e7a2da3ac4,29,29),(0x7bf6620a745bbdc86747a8,29,36),(0x2db21548aae4f88e0c86,29,40),(0x8526cc4c7a024ae114428c,29,49),(0x5037e67c7550abdccfee30,29,51),(0xb690a50d15a0450cf87e0,31,31),(0x1f006198b84fc8c513c39c,31,46),(0x1477d99ece072cf6e9df8e,31,52),(0x2aef8141d7c72dcf797696,31,55),(0x1da8bb143ecaefca35ab48,32,50),(0x75658b4c3e9660b53f0bb8,32,51),(0x17b80c06574f55f3ff07e3c,33,36),(0x426807f06c83c79a768b2c,33,57),(0x44fd7ecb00591df57e0e2,35,39),(0x28ab893cdadcabb03d08b2a,35,56),(0x28a64f6168b335f854433a,36,38),(0x291451c9e71510e7456d78a,36,43),(0x395be0b41b2508aa17d5,38,47),(0x192f13aafff432b5f04dc,38,49),(0x3cc0198f8790ace18327,39,39),(0x215d93d7b7490800a49a5,39,47),(0x491b0dedf68a8d482c3b5,39,48),(0x25fe339e7c965c910e834,39,56),(0x214262eb08bc275f034,40,40),(0x8cd88b05d609ed4c9004b,40,54),(0x7672f22161803146978f,41,55),(0x54a9f7b1996c6df983c0b,41,56),(0x1a68622c295ca17cfe8e4,42,47),(0x9b7f2cd2c27cec65d24eb,42,55),(0xf08dd4743a865f234b61d4,43,57),(0x410fb1674962308d661a7f,45,45),(0x59f2f66a8bab21acd4d255,45,48),(0x102e20a09cb9f4e523240b,49,53),(0xdebe2517e600465018e5fa,51,54),(0x51f52e041c1be3b1599e7b,52,57),(0x7a65f3ecbaa6a75fe9ce73,53,57),(0x410fb1674962308d661a7f,55,55),(0xb23d381e80ecd9a182545e,57,57)]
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
theorem conclusion : AffineWireTree.Solves t3069 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3069

namespace W113Vega13.C00.N3070
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3070
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3070.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x59626f40ba7b1c4,0x1001010101120,[.raw 2 0x1f7775f 17 0x1300203041e3801293c240a210c1d550b]⟩,⟨2,0xe826a73c7e8db46,0x110101010021,[.raw 2 0x35dddfd 17 0x1e3801293c240a210c1d550b0130020304]⟩,⟨2,0x771f59026d90f74,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x2acaa50a93d1b08,0x1001010100120,[.raw 2 0x1f777df 19 0x13002053805240121021d011701100f030a0f]⟩,⟨2,0x194454b2027ac26,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x133020136020b020306]⟩,⟨2,0x11c0573062a6956,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020136020b04]⟩,⟨2,0x1c7f6461f75afcc,0x1001010200110,[.raw 2 0x1f77fd7 31 0x13002283828331e31052b022804210420121f141c06191016021204105f1b]⟩,⟨2,0xedf33e304241c84,0x1020110101100,[.raw 2 0x1fd775f 8 0x132020138020904]⟩,⟨2,0x90fa6e7bcdc0cb0,0x101101211001,[.raw 2 0x375dd7d 25 0x5350531052b021d021c0217021602120f1101380132013006]⟩,⟨2,0x2b0391caca65394,0x110101210001,[.raw 2 0x35dddfd 35 0x1e13801963701e1334b317d2b062a0529092832221e1f5a1c141603c2190130020304]⟩,⟨2,0x8d21d70d37f6ac,0x121001010011,[.raw 2 0x377ddf5 8 0x138020904013202]⟩,⟨2,0xef8c1155d0cbc8,0x1001010120001,[.raw 2 0x1f777fd 27 0x12f021e3805370a2c052b01270421021f041d0a18020e14031917]⟩,⟨2,0x939fb044c636e0a,0x1101102111000,[.raw 2 0x175f57f 10 0x131020c020906013702]⟩,⟨2,0xe00c17b28209e4e,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0x806ee343457f622,0x1001010121100,[.raw 2 0x1f7775f 17 0x1340209041e3801293c240a210c1d550b]⟩,⟨2,0x104f378d1c6e386,0x111001020011,[.raw 2 0x357dff5 19 0x1380209041e34192c01290a240a1f0c183c0d]⟩,⟨2,0x2cd4a70f21948d2,0x111011020011,[.raw 2 0x3575ff5 10 0x1380209020706012c02]⟩,⟨2,0x1b7fc46c9f065ee,0x110101021110,[.raw 2 0x35ddf57 27 0x1e3805370a2c052b01270421021f041d0a18020e14031917012f02]⟩,⟨2,0x353c2ad502ae2f8,0x1001010210001,[.raw 2 0x1f77dfd 25 0x12f021938193719334b31192b012a042714210a1d1e166415]⟩,⟨2,0x3a821ca131d6c92,0x1011010200111,[.raw 2 0x1d77fd5 28 0x3738373637333730372f062a261d101a68161015260f02e317013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3070.length) := [(0xe8752562cf4ebdc,0,14),(0x45f8ee8c5252128,0,40),(0x1681ea67a7019eb0,3,13),(0x6df34f0d4fe61010,3,16),(0x868abb6d7b7bc2c,3,26),(0x8f24a7b369d7c4e,9,39),(0x353574d928e5ba88,12,22),(0x1d5c599003e018,12,26),(0x4a4634675a1ec676,12,56),(0x18155f7a4188b4ca,13,44),(0xbcbe4b4b3819b0,13,47),(0x1a897284fd05f7a0,14,18),(0xc304e9e80e1110c,14,31),(0xeee1af6482f7db6,14,44),(0x244157ab6a9b622,14,53),(0x3691b6863e60b204,14,56),(0x2d7855031eb1f28,15,44),(0x1f95aa4bfbc1178,16,22),(0x4ce05b9f82bba70,16,31),(0x257d735449e9dd34,16,44),(0x32a341ce26ccd9c,16,52),(0x56db9450f45300a,16,53),(0x4710bf2af67274e,16,56),(0x58dc57bc934a604,18,18),(0x51aec7e866275d14,18,49),(0x38838127f2d8728a,18,52),(0x7e56a92fef045e,18,55),(0x2a72753a9fe2f860,18,56),(0xed019e44d2db17e,20,49),(0xbf3188993aa43b0,22,36),(0xffb00ae4250cc6,22,40),(0x129b9100db212076,22,47),(0x19378b21e4b63834,22,48),(0x690cda2e3d897b8,22,53),(0x146d7d5ccfa59b2,24,43),(0x1f1436febaa65202,24,47),(0x13cb20da132e4dba,24,49),(0x1a5bbf1285a6b3b0,24,51),(0x2c2e10a2f0f8e956,24,56),(0x104fe55415486d3c,26,47),(0x77a4dc8acf7204,27,40),(0x166ac2242721e7ae,27,47),(0x13b99d761ef2dff6,27,49),(0x428b5ee7a50d3b8,27,51),(0x24f4d8beb63961f8,27,55),(0xec2a8b511dd9768,28,50),(0x1b7e74ca18aa6854,29,29),(0xaec7a8218257e2,29,40),(0x2e20ee33ab008e14,29,49),(0x1d5b3388c7d12c6a,29,51),(0x594da2be22dc3c0,31,31),(0x9fb82cae0ad8f2,31,40),(0x1b9da7e17c49d91e,31,43),(0x94cdda6740e238,31,47),(0x3d657c9447048814,31,56),(0x4eeaffa1c09bd3e0,32,36),(0x14160df874c867,38,51),(0x7e56a92fef045e,39,43),(0x47a5e4ce15b0e81,39,48),(0x493a38d789494c5,39,50),(0x24e4c6483110f4f,39,51),(0x13c337f1b4ee3e5,40,47),(0xc23a05b111728c,40,50),(0x98f97e7e83b3d1,42,50),(0x5fb0d65d1c403e08,43,44),(0x2e78a25ecb5d5dd1,44,52),(0xd924f2ca62cf819,48,54),(0x19439de30ed7c8a0,49,50)]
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
theorem conclusion : AffineWireTree.Solves t3070 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3070

namespace W113Vega13.C00.N3072
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3072
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3072.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xbe01f9c,0x1000200110100,[.raw 2 0x1fff5df 10 0x1330201340207020306]⟩,⟨2,0x3697fe5,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x13302012e0209020306]⟩,⟨2,0xe5c3cde,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x1bde9f1,0x1001100110200,[.raw 2 0x1f5f5ff 10 0x133020904012e020304]⟩,⟨2,0x1b258e0,0x1001010201110,[.raw 2 0x1f77f57 41 0x13002030401fa3503db3402c53301fa3101e12f02c52e04291a2802ac2406a02301a0213200078419]⟩,⟨2,0x598f195,0x110101210001,[.raw 2 0x35dddfd 41 0x1fa3503db3402c53301fa3101e12f02c52e04291a2802ac2406a02301a02132000784190130020304]⟩,⟨2,0x33b474b,0x110101211001,[.raw 2 0x35ddd7d 25 0x53505340a31012814241e230821021c02160a002315013002]⟩,⟨2,0xfb9317,0x1001010110002,[.raw 2 0x1f775ff 12 0x12f020134012e012c020308]⟩,⟨2,0x4500255,0x1001010111002,[.raw 2 0x1f7757f 12 0x12f0203040134012e012c06]⟩,⟨2,0x5d17398,0x1001010211001,[.raw 2 0x1f77d7d 40 0x12f0203047d3507b63406b93303db2e01fa2d7d2b012a132707b6236421322001f01e32100baa1b]⟩,⟨2,0x6177dde,0x100101211000,[.raw 2 0x37ddd7f 28 0x131024b350a330a300a2f0a2e032a0329041d1a1a48161e0e01ff17]⟩,⟨2,0x7beb0f,0x110101000112,[.raw 2 0x35ddfd7 12 0x134012e012c06012f020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3072.length) := [(0x39e19,0,0),(0x73797,0,1),(0x73ad7,0,2),(0x73a2e,0,3),(0x7377b,0,4),(0x739d5,0,5),(0x73b99,0,6),(0x73b73,0,7),(0x73b2e,0,8),(0x73a5e,0,9),(0x73892,0,10),(0x73a4c,0,11),(0x73991,0,12),(0x39e44,1,1),(0x738c6,1,2),(0x73a5e,1,3),(0x73d82,1,4),(0x73ac6,1,5),(0x7386e,1,6),(0x738b2,1,7),(0x738ed,1,8),(0x739c3,1,9),(0x73be5,1,10),(0x739ff,1,11),(0x73ac4,1,12),(0x39da6,2,2),(0x73a5a,2,3),(0x738f2,2,4),(0x73a1c,2,5),(0x73a8c,2,6),(0x739d4,2,7),(0x73a6f,2,8),(0x739e5,2,9),(0x73979,2,10),(0x73a55,2,11),(0x73a27,2,12),(0x39d06,3,3),(0x73a0f,3,4),(0x73a10,3,5),(0x739f5,3,6),(0x73a32,3,7),(0x739ef,3,8),(0x739fd,3,9),(0x73a07,3,10),(0x739d8,3,11),(0x73a25,3,12),(0x5f2cf77a,3,16),(0xdd01f79,3,20),(0x9eda0770,3,29),(0x4ce3a86,3,40),(0x90adf77,3,41),(0x1042ca64a,3,44),(0x39f3e,4,4),(0x73a50,4,5),(0x7382a,4,6),(0x73794,4,7),(0x7378f,4,8),(0x739d9,4,9),(0x73c67,4,10),(0x73acb,4,11),(0x73c16,4,12),(0x39d08,5,5),(0x73a08,5,6),(0x73a14,5,7),(0x73a0f,5,8),(0x73a21,5,9),(0x73a39,5,10),(0x73a05,5,11),(0x739fb,5,12),(0x39d86,6,6),(0x73b44,6,7),(0x73b2b,6,8),(0x73a53,6,9),(0x73913,6,10),(0x739f5,6,11),(0x73988,6,12),(0x39e3c,7,7),(0x73c23,7,8),(0x73a71,7,9),(0x738e1,7,10),(0x7393d,7,11),(0x73868,7,12),(0x39df9,8,8),(0x73a5c,8,9),(0x738da,8,10),(0x7395c,8,11),(0x73886,8,12),(0x39d1d,9,9),(0x739e2,9,10),(0x73a0a,9,11),(0x739e5,9,12),(0xbc55d66c,9,36),(0xa3903b13,9,50),(0x39dcf,10,10),(0x73a80,10,11),(0x73b03,10,12),(0x39d5b,11,11),(0x73af5,11,12),(0x39db0,12,12),(0x4ef63221,12,13),(0x44f7d5a2,12,45),(0x4706746d,12,46),(0x10318c2a,12,47),(0x74011bba,12,53),(0x1b93ddee,13,35),(0x1c5915,13,40),(0x244fc1ab,13,44),(0x7630274,13,47),(0x11c806a5,13,49),(0x2e1a12ee,13,51),(0x1811201c,13,52),(0x7dc5aa5,15,47),(0xeb1c139,15,49),(0x1bd975e,16,29),(0xf78a9cb,17,49),(0x58d1384,20,47),(0x1cc4d949,22,47),(0x322ed6e,23,47),(0x8ada66b,23,49),(0xb104492,24,34),(0x77276df,24,47),(0x16e6a3d9,24,48),(0x26f3ad21,24,49),(0x2ac0699f,24,52),(0x2f3f09f,29,45),(0x49482fc0,29,47),(0xd6e3caa,29,48),(0x1ad37a60,29,49),(0x4f30b71d,29,52),(0xbe2f2ba,31,48),(0x6936f6,32,40),(0x6127155,32,49),(0xce5d1f5,33,49),(0x12427b76,34,45),(0x1aaa1f3,35,40),(0x46d5e50,35,51),(0x41d79f2d,36,43),(0x3e8bafa,36,45),(0x93db4f85,36,46),(0x639db1f8,36,53),(0xe983b2,38,50),(0x410b0f3,38,52),(0xa8a650,39,53),(0x56bca61,40,46),(0x30d9ac5,40,47),(0x2363127,41,49),(0xf62a9df,43,48),(0xcc7a32b,43,50),(0x159b3756,43,52),(0x491a5a69,44,44),(0x5a8c7376,44,47),(0x477c70e0,44,53),(0xfe8cfed,45,49),(0x1537b22f,45,51),(0xd1496ba,45,52),(0x1467af93,46,50),(0x8e014d4,46,51),(0xa43f58ce,46,52),(0xa680ceb,47,47),(0x45ec73d,47,53),(0x452204c8,48,48),(0x186d0b2f,48,52),(0x190fc6a6,48,53),(0x3392a60,49,49),(0x118b5eb4,49,51),(0x1e0e6e5c,50,53),(0xcb21ff0,51,53),(0x66fb1493,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x9d64a,![25,-37,35,0,0,-9,9,-40,-27,-4,-7,33,35]),(0x664ce,![24,-29,9,0,-40,-2,18,24,23,4,-22,-6,-16])]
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
theorem conclusion : AffineWireTree.Solves t3072 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3072

namespace W113Vega13.C00.N3073
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3073
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3073.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2b48d1e9860,0x2000100110100,[.raw 2 0x3fdf5df 8 0x133020135020a04]⟩,⟨2,0x25ebd7f7980,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0xe7b80e3690,0x1000200110100,[.raw 2 0x1fff5df 10 0x1330201340207020306]⟩,⟨2,0x3207bfe990,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020134020704]⟩,⟨2,0x17f34013e0,0x1001010200110,[.raw 2 0x1f77fd7 10 0x130020131020a020006]⟩,⟨2,0x1a2f788a520,0x1001010201110,[.raw 2 0x1f77f57 21 0x130020304013401330231012f012e040a0200020f]⟩,⟨2,0x20915d73080,0x1001010110002,[.raw 2 0x1f775ff 12 0x12f020134012e012c020308]⟩,⟨2,0x10cfec68210,0x1001010210001,[.raw 2 0x1f77dfd 23 0x12f020a340530052d052c0a230420041f02100a030f13]⟩,⟨2,0xc8a700e590,0x110101211001,[.raw 2 0x35ddd7d 10 0x131020a020006013002]⟩,⟨2,0x5187985b10,0x1011010200111,[.raw 2 0x1d77fd5 26 0x37333730372f372e032a341d081a60161e151e0f02bb15013102]⟩,⟨2,0x869638e520,0x100101211000,[.raw 2 0x37ddd7f 26 0x1310237333730372f372e032a341d081a60161e151e0f02bb15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3073.length) := [(0x181cf9ad380,3,13),(0xdc1cad98a20,3,16),(0x5b6f5361170,3,20),(0x1299b469e0,3,24),(0x262bc387158,3,45),(0x29a3d367e58,3,48),(0x2236b347408,3,53),(0xdebbb12dcc0,10,10),(0x6bcd55c47a0,10,13),(0x3878e578320,13,34),(0xe11e958fc60,13,35),(0xea3ada692d0,13,44),(0x178e27999e0,13,45),(0x10e49ec3620,13,52),(0x6d77cb549b0,13,53),(0x2a8836454a0,14,53),(0x25725913d8,15,45),(0xd750c5c010,16,29),(0x25725913d8,16,45),(0x1ba9f1ddb2e,16,47),(0x16a8fbabc60,18,47),(0x30758f548fa,20,47),(0x5df82049388,20,48),(0xc9428a4f30,22,24),(0x2f6e34f60,22,38),(0x2f7b9aa2388,22,44),(0x246c2043a70,22,47),(0x37ac5cbfa0,22,50),(0x33c25c59a18,23,47),(0x1a81a58fd90,24,34),(0xd7520561150,24,36),(0xae9ad36af0,24,45),(0xd142abcf8e,24,47),(0xd62516fefa8,24,49),(0x663107a6a60,24,50),(0x1002aa38be10,24,52),(0x594cd4a2a6,28,47),(0x34b74a8a9d0,29,29),(0x4029ebd7b90,29,34),(0x2782d0b140,29,40),(0x4410ba631c8,29,45),(0x6afe9991570,29,49),(0x95594b99360,29,50),(0x1e824337558,29,51),(0x2f47de89198,29,52),(0x6356a1070c0,32,35),(0x4957b3b8b10,32,49),(0xf42bf605d40,32,50),(0x7e120a8a530,32,51),(0x784cb2df6c0,32,52),(0xb4ae26ee820,32,53),(0x17e2429038,33,51),(0x176777ac670,34,43),(0x311459297e0,34,44),(0x61f616f350,35,38),(0xcfd0b51028,35,40),(0x186e430e6a68,36,48),(0x38194629bc,40,46),(0x5ee88876cd,40,47),(0x4c7295b08c,42,47),(0x158533ffd0c,43,44),(0x118d99c14d4,43,45),(0x30894e5fa11,43,47),(0x687570b0c18,43,49),(0x132310d18670,44,44),(0x283582a9760,44,45),(0x702b9c8af10,44,47),(0x118d99c14d4,45,45),(0x629b92c5a7c,45,49),(0x2cf8c3abd40,46,46),(0xb1082268db8,46,49),(0x159bbda70314,46,50),(0xbccf1425e54,46,51),(0x22ceac1f9ee0,46,52),(0x7bfb26f169c,46,53),(0x128a038b3220,48,48),(0x1fb231cbd4c,48,49),(0x13f3810b350,48,50)]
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
theorem conclusion : AffineWireTree.Solves t3073 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3073

namespace W113Vega13.C00.N3077
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3077
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3077.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,79164,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x2b39e,0x1000100121100,[.raw 2 0x1fdf75f 29 0x12c021e3619352d330a30232f232e01260a20241d061a0a190a0d6919]⟩,⟨2,0x437b3,0x1001010200110,[.raw 2 0x1f77fd7 10 0x130020131020a020006]⟩,⟨2,19484,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x2428c,0x201101111000,[.raw 2 0x3f5d57f 8 0x131020904013402]⟩,⟨2,66979,0x110101211001,[.raw 2 0x35ddd7d 10 0x131020a020006013002]⟩,⟨2,0x18c3f,0x1210010000111,[.raw 2 0x1df7fd5 8 0x134020131020904]⟩,⟨2,38159,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x12f020135020604]⟩,⟨2,36925,0x110101021110,[.raw 2 0x35ddf57 25 0x5360a350533052d0a2c02210220041d020e0a060f15012f02]⟩,⟨2,45114,0x110121001110,[.raw 2 0x35ddf57 8 0x135020604012f02]⟩,⟨2,11172,0x110120001110,[.raw 2 0x35dff57 8 0x13502012f020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3077.length) := [(12184,0,0),(24815,0,1),(24517,0,2),(24861,0,3),(24645,0,4),(23915,0,5),(24176,0,6),(24451,0,7),(24241,0,8),(23923,0,9),(24115,0,10),(24830,0,11),(24133,0,12),(0xb51d5,0,50),(11429,1,1),(24260,1,2),(23844,1,3),(24302,1,4),(25194,1,5),(24191,1,6),(24266,1,7),(24164,1,8),(24900,1,9),(24712,1,10),(24723,1,11),(24246,1,12),(11762,2,2),(24313,2,3),(25074,2,4),(24409,2,5),(24117,2,6),(24830,2,7),(24077,2,8),(24941,2,9),(24316,2,10),(23887,2,11),(24846,2,12),(11489,3,3),(24046,3,4),(24850,3,5),(24597,3,6),(24675,3,7),(24995,3,8),(24253,3,9),(24256,3,10),(23801,3,11),(24669,3,12),(0x24784,3,34),(0x10298c,3,43),(0x6091ae,3,47),(0x2ca19a,3,52),(11968,4,4),(24253,4,5),(24447,4,6),(24336,4,7),(24789,4,8),(23504,4,9),(24038,4,10),(25038,4,11),(23940,4,12),(0x44b30,4,29),(12097,5,5),(24703,5,6),(24219,5,7),(24506,5,8),(24620,5,9),(24578,5,10),(23937,5,11),(24607,5,12),(12264,6,6),(24167,6,7),(24275,6,8),(25049,6,9),(24889,6,10),(24108,6,11),(24541,6,12),(17692,6,29),(12105,7,7),(24225,7,8),(23943,7,9),(24278,7,10),(25205,7,11),(23914,7,12),(11976,8,8),(24907,8,9),(24726,8,10),(24538,8,11),(24371,8,12),(12233,9,9),(24744,9,10),(23832,9,11),(24517,9,12),(0x1b19ec,9,45),(0x70a61,9,50),(12377,10,10),(23609,10,11),(24768,10,12),(11986,11,11),(24731,11,12),(12043,12,12),(6905,12,29),(0x4643cf,12,54),(11029,13,29),(7708,14,22),(0x1fbb3c,14,36),(0x1dddc,14,45),(24288,14,50),(0x64112,14,52),(2127,15,29),(0x2109d,16,29),(0x1b217,18,54),(0x1dacd,19,29),(0x232df,22,24),(12124,22,40),(0x303aa,22,53),(28195,23,29),(35781,23,52),(59125,23,53),(0x5df63,24,34),(0x453bd,24,36),(0x439a1,24,45),(0x39011,24,49),(10665,24,52),(38778,25,53),(0x2e06d,27,44),(0x80b8c,27,49),(0x2c4dd,27,50),(0x65c32,28,49),(37346,28,50),(0x4573a,29,31),(44508,29,36),(20366,29,40),(76178,29,49),(46322,29,54),(5926,30,44),(56758,31,36),(63015,31,49),(0x8fabf,31,50),(82114,31,52),(0x2d7ea,31,53),(28264,32,40),(0xadb7d,32,44),(29703,32,51),(3828,33,39),(0xc0fad,34,44),(0x424264,36,54),(6779,37,44),(35772,38,51),(13179,39,46),(20667,39,51),(31578,40,51),(0x1c085,43,45),(0xf36cc,43,50),(0x20dd1,44,46),(0xcf7e0,44,49),(0xdff63,44,53),(0x38127,45,47),(0x12875a,45,48),(0x32141,45,52),(0x1e2b1,45,53),(81017,47,47),(0xfedcf,48,53),(0x5b95d,48,54),(0x675fd,51,52),(0x5083f,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(33554,![1,-4,1,0,-1,2,0,-2,-1,1,1,3,-2]),(282,![6,-40,13,1,-11,19,-3,-17,-7,5,14,31,-19]),(1183,![23,-5,5,2,3,-12,19,-18,-17,-11,5,7,40]),(336,![8,2,25,-40,-34,4,17,1,31,-28,-9,-6,-2]),(547,![24,-6,-1,-6,26,-23,-28,23,-8,-40,-37,35,-15]),(2321,![21,-37,-30,-40,17,21,-9,20,0,18,-4,-24,18])]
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
theorem conclusion : AffineWireTree.Solves t3077 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3077

namespace W113Vega13.C00.N3078
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3078
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3078.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1311eaadc4d782cf4,0x1000100211100,[.raw 2 0x1fdfd5f 28 0x12c0232367d33193001962f192e042a012802ac233c1e321d02ac15]⟩,⟨2,0xc8d03e65c972b7628,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c020a350f33142f0f2e0a2d02210420061d0418040d1e15]⟩,⟨2,0x255176e4cb3ba4758,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0xcd903ac6ae3a25ce,0x1000100110120,[.raw 2 0x1fdf5df 25 0x53505340f300a2e0a2d232c14240a22081d02191e15013302]⟩,⟨2,0x5a8be2b2e4befcc96,0x1001010200110,[.raw 2 0x1f77fd7 10 0x130020131020a020006]⟩,⟨2,0x34f341c8bef485fe4,0x1001010210001,[.raw 2 0x1f77dfd 29 0x12f021e3605350a310a2e052d1e2c0127282308210220081e04163719]⟩,⟨2,0x18efad028fa92deec,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x12f020135020604]⟩,⟨2,0x1e40d297f143d17d8,0x1001010110002,[.raw 2 0x1f775ff 12 0x12f0201360133012e022c08]⟩,⟨2,0x160541fb817dd2d64,0x1001010111002,[.raw 2 0x1f7757f 14 0x133012f012c060136012e012c06]⟩,⟨2,0x5ee2233746436d590,0x1210010000111,[.raw 2 0x1df7fd5 8 0x134020131020904]⟩,⟨2,0x7ff1f8819e6831ae,0x1001100111002,[.raw 2 0x1f5f57f 12 0x1360133012f022c08012e02]⟩,⟨2,0x2627a472d8e5032dc,0x110101001112,[.raw 2 0x35ddf57 12 0x1360133012e022c08012f02]⟩,⟨2,0x38b2ee3a80fe55ed6,0x110101210001,[.raw 2 0x35dddfd 20 0x1360131012f012e012c020a0c01330130012c06]⟩,⟨2,0x8732523357051b30,0x200101111000,[.raw 2 0x3fdd57f 8 0x131020134020904]⟩,⟨2,0x1d3ba1b52bef25efc,0x110101200110,[.raw 2 0x35ddfd7 29 0x143605340f30052e052d052c14240a230820021e19150133012f012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3078.length) := [(0x851bbd7b112cd9f0,10,39),(0x21e6ef9aba4f1e81a,10,40),(0xbc8919bfe45e8d344,12,14),(0x1260daa3882056b3c,13,22),(0x9bf69f1787a34f44c,13,35),(0x70fdcab712ce5d3aa,13,45),(0x6dea9be8bd73992c4,13,49),(0x5fb69da564cccdc00,13,51),(0x74e4df097ddc7832e,13,52),(0xbb6c3cc4176795a7c,14,36),(0x2b323943542db2254,14,45),(0x6c778fd58acbbacb2,14,49),(0x1fbc25fc299683776,14,50),(0x6a19a881d1b6e8130,14,52),(0xe3ad936bff90df0cc,15,35),(0x1ddc75da94757485c,16,45),(0x1938f91fed640cabe,16,51),(0xaaad67a683ec4990e,17,52),(0x98b4897e3912dc712,18,51),(0x7401af7a28a9f8c2,18,52),(0x757ee7108e92efb20,20,48),(0x3fbdc82f25d767e2a,20,51),(0x46cfa9fe1f101980a,20,53),(0x5b123af7ffd38c6b8,22,24),(0x3f5a833c9e1ff158,22,38),(0x6b5adf23afca76b2,22,40),(0x1dcae41de80a8a2,22,45),(0x6b3ba384254eda268,22,53),(0x2a59025872281f8a60,24,49),(0x1abbe59c9eafc725da,24,50),(0x1ccf861e87e1722a0,24,51),(0x870e9c68b6b3b397a,24,53),(0x2fcfdde42d09093e84,24,54),(0x4639c3bf613da1030,25,29),(0x26f0d3f19f0ca115f2,26,44),(0xc8fcdd8004e720552,26,45),(0x2b80b66b4e2ceb99a,26,53),(0x48a16e8f6dbb4471c,27,53),(0x388b68f44c08b8a40,28,47),(0x43a34e8bb5481a11c,29,29),(0x3f7437c15f9d41574,29,30),(0x404908f892e7459a,29,39),(0x7da15d971aa83a3c,29,40),(0x962394c64b6005684,29,49),(0x3d2cd377382490d9c,29,50),(0xc13c9031f3793b218,29,51),(0x2fd98bd483854ce42,29,53),(0xc67ba81c4c2c43f4c,29,54),(0x3236a51436e22379a,30,53),(0x45115e8d26641f46,32,39),(0x4872039513ea4e42,32,40),(0x185dbdfb49b970e0d6,32,44),(0x613eeb394e13421a0,32,45),(0x1efc4d0a334d10ff5c,32,49),(0xb1236adbc4022f1a2,32,50),(0x38da986c33ae87629e,32,54),(0x1c8825c17b577b238,33,50),(0x233b41a6f7210e52e,33,51),(0x124a1efcd3abdedc0c,33,52),(0x247cd11490cad8ecbc,36,46),(0x59a072857905603ae,38,44),(0xe6a4c35f3f5b5f43,39,45),(0x2b49130b13b400cee,39,46),(0x455a5ee64f7a5123,39,48),(0x194878a08e96f4633,39,51),(0x2ae5df58b42698382,40,46),(0x248613e9f652d7091,40,47),(0x1d51ddfb15d3e1484,40,51),(0x13408704ae463c063,41,47),(0x8ecb4750d98ce698,42,45),(0x4aa726a27325a34e6,45,45),(0x3c3a1d4ed3e3633744,46,50),(0x10da0d7f7748ff7f3,47,47),(0x164f2931262d98642c,48,48),(0xe1403c46f8c701e22,48,53)]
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
theorem conclusion : AffineWireTree.Solves t3078 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3078

namespace W113Vega13.C00.N3079
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3079
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3079.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x7fcac56ecbd514817ce15d3dd4,0x1001010200110,[.raw 2 0x1f77fd7 27 0x1300205350534053305320a31052f14240a230421061c0a0a1917]⟩,⟨2,0x871ccb6a745997a4c010e01954,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x376dbe1aa9508c98604e79f0d4,0x1210010000111,[.raw 2 0x1df7fd5 8 0x134020131020904]⟩,⟨2,0x75205fba8848323432f82db80,0x1011010200110,[.raw 2 0x1d77fd7 10 0x130020a040131020004]⟩,⟨2,0x162876447e17a3e3e2269e4980,0x110101210001,[.raw 2 0x35dddfd 29 0xa3505340a320a31052f0a2e0a240a220220061d021c14170130020304]⟩,⟨2,0x3fc8b467f947a502b1ef094bc,0x110101211001,[.raw 2 0x35ddd7d 27 0x5350534053305320a31052f14240a230421061c0a0a1917013002]⟩,⟨2,0xd87eb25c62d6b12d3cdb33308,0x201101111000,[.raw 2 0x3f5d57f 8 0x131020904013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3079.length) := [(0x28758db4343aeb53973f831cc4,3,38),(0x29e42eee9bb642ced1f7568adb4,9,49),(0x310497dac8348bae48d172c150,10,18),(0x537bf2c8efe8c3ca24c3c8b68,10,39),(0x120335087037db152628d88cb4,10,40),(0x1d4d928fba46cf5dd4f54ff04cc,10,53),(0x5c3fbc7184a37c09014c44ab0,13,22),(0x14f0e46ffb60220f041b5a3c1e4,13,44),(0x16d12f2e10ef6e871e17023bfc,13,47),(0x1e9df39e1651c40b6ed4f3c9d8,13,52),(0x99032c495aa597fd6a17b92840,14,35),(0x9ece04afd3f689244236023ed0,14,36),(0x5f78c196d3594cbbcf7f580db8,14,45),(0x3ba757672a2692b232d2b4abf4,14,49),(0x4ce281cad3dd6271f92952a78c,14,52),(0x537e6302de47badc2029c0d15c,15,44),(0x21f54f4fd564dc475490cb9b4a,16,51),(0x1c6df2bb0b713b05142a319420,18,47),(0x25774eb0ec9915330b261dd6f2,19,51),(0x1a46471caedcf609ea27c99680,22,24),(0xe1f8b97c7a4b5a11e26f928a30,22,36),(0x2c7afac59b20879027f717dd60,22,45),(0x24db8181bad821a7d94c898ca0,22,50),(0x20d377affc705e2345a7f25cb4,23,47),(0x13b2f25520f149276a52f094208,24,34),(0x1c378452e65939cb4c879f2ed0,24,35),(0x41bd50713441595774cce5eb4c0,24,36),(0x10e81aec6ada7926560c3ebd5e4,24,45),(0x77f4442bce2c3bfd21b6f6fef4,24,50),(0x49b0e44d19ed06c156fa58aa60,24,51),(0x5217bd4bd6217938c76799541c,25,52),(0xe5501141774519ce8656f8070,26,51),(0x19a36f86775a382496e4239c20,26,52),(0xac9701b3f2d124f58ee7c2062,27,51),(0x1441b79924be8004464647a,28,51),(0x4d819e98d3c9b15f7319a4c798,29,36),(0x44d6cb29d9f4978e7b53752e4,29,40),(0x7f86bda77335b7d90f77678fdc,29,47),(0x12392b4447ab326f4103ac4d98c,29,49),(0xc066b5df52210288b4c0cf50c8,29,50),(0x899743e6fc62455147466181b2,29,51),(0x1a6aa06601a2d50e230dda67fe8,32,36),(0x2657a8ef859a677ed445cc78c,32,40),(0x878a61a09b839c80f6a703d8a8,32,44),(0x226d69a546ec12610b93ca08bc,32,50),(0x111e79b5c8710098259ad03d4,33,40),(0x1506016c1b59874b8b44dcefc,33,47),(0x2790939f6cc1eb405cb00d7314,33,53),(0x4c179ee9df1542829fc4290a40,35,44),(0x71c6dd0243412d722fb677d900,36,43),(0x6c698ea5f1602742cc5297e7a3c,36,46),(0x167f959aefb064aeb4e2c65e808,36,53),(0x92a541b4879b7a13e598dec2e,38,51),(0x186a329901ace756eb6f9c4b5e,39,46),(0x637754648a7945b08c8abac94,39,47),(0x19ffc71881a90228a9f216124,39,51),(0xea3a78cf771c1b91b69a1028,40,43),(0x1a3d4c9d724566f9f7b79af17a,40,46),(0x1683144a22629b071de643ac9c,40,47),(0xa9ee71a062d43ebd3fb3045ac,40,51),(0x6c0cf6ab01db54fa22746d237,41,51),(0xb4e07620d42f299ba10dfdf66,42,51),(0xf5f86d1e861e4cade01749d2be,43,49),(0xe707073684b94bf482d92522ac,43,50),(0x67ee9a4abd0af5f089d5856265,43,51),(0x1fdfd06fd573eb7755e1d4300,44,46),(0x18ab17694113ac3f002901dbd86,44,47),(0x336a047af462591a68013a3f13a,44,49),(0x11b92582dc1aab4e9a42ba10a2c,44,52),(0x2511865dfb23743c63540f83c6,45,47),(0xe64307bde8b24df50f9506028a,45,48),(0x4c76933c7541c2a344fd9fcb2a,45,52),(0x765f06acd2fc8d21f426e9565c,46,50),(0xdf75f0da38cc3815e17e07cf78,46,52),(0x43e48f9dc295d57ad49f88fd02,46,53),(0x181eca3b294c156e248db6e964,49,52),(0x1e799f54963a78ae06ef14506bc,49,53),(0x76642e00498be465d907d45888,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x58a814c49508e374014ef248,![40,-27,-14,5,23,-6,16,-2,-20,-21,-2,-1,26]),(0x12cf29c9bdf927b27f3325ed88,![1,-4,-1,0,0,2,-1,-3,3,2,2,1,-4]),(0x5bfc94f4ea4106cba702a6d90,![0,1,0,0,-1,2,4,-3,-1,2,0,-4,0]),(0x16be7338c88d71b35bd7e9a78,![3,-40,-2,0,-7,16,13,-6,-1,-5,13,14,-14]),(0x88442596d17b31b18155b10,![37,-6,1,-40,-13,10,21,0,-39,10,9,-33,39]),(0x1478964095067e93b801f2d80,![3,-13,10,40,-7,13,-14,23,-15,-5,-8,-11,16])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 126
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t3079 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3079

namespace W113Vega13.C00.N3081
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3081
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3081.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x17cf206d5a713b18fab38b1c,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x100e4fd334e67b04ff3466dc,0x1001010200110,[.raw 2 0x1f77fd7 12 0x1300201350131012e020a08]⟩,⟨2,0x2949f861d6382b5bb88e308,0x1001102111000,[.raw 2 0x1f5f57f 8 0x134020c04012e02]⟩,⟨2,0x76682cf815ddc58e83bef70,0x1102111000,[.raw 2 0x3f5f57f 8 0x13402012e020c04]⟩,⟨2,0x30d1495d9c1d633a1532f6e,0x110101211001,[.raw 2 0x35ddd7d 12 0x1350131012e020a08013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3081.length) := [(0xbb093a193afc23ffb78fe10,3,16),(0x33a8a9c4c6ddd00b4a109270,3,47),(0xe625c4a32dc864aae6fe87a,4,50),(0x4716a79487661375f6906bc,4,53),(0x10cf4c55ffe5abda750e7a758,10,12),(0xc1978fe8c63aa7652db3724,10,36),(0x2d08abb3bc6838655e0f838,10,39),(0x23b7c186bd7cd89bab9c7444,10,53),(0x7e9fd95ad89f03a97aaa7ac,12,33),(0x3654777ac481761fb59b1780,12,46),(0x18693316ecb070592b34a92e,13,44),(0x9620433d13f608a16016ee0,13,47),(0x97ed18b07010ce0225b30aa,13,53),(0x18383faec44576d6982d7188,14,35),(0x18e50ba9551e47105865a68c,14,49),(0x52450596a44c5d8cc23e924,14,51),(0x39531801a749078156f14c6,15,51),(0x1d2ca05fbb0132c98dba164,16,24),(0x7a7939fe6c9e865fee82864,16,44),(0x452cf62f091d282f058dfd0,16,46),(0xa2d396e98dc8646768933d8,16,47),(0x73bbaa53e5ab69b015cfb46,16,52),(0xddf151a6624b17ddebc502,19,51),(0x1cf738abfc9a0a21aaf2e9e,20,48),(0x129ab37c8cd4141eab7011f8,22,36),(0x11c08821028fd95a715cd098,24,34),(0x23d31ee481993679a8337594,24,35),(0x9a73ef09053bf9f738ae7d08,24,36),(0x16f6f4fd80f31747a857960a,24,45),(0x6a388f03cbae89056aba196,24,47),(0xd446502d1b0d6cff3256360,24,49),(0x234a7e6eb6ef394f024a71d6,24,51),(0x12fee83f930bcabd3c967ec6,26,44),(0x89fd66ebe8a126011d4ef04,29,34),(0xc6b6a9bd67071a28796e00,29,35),(0x23a5e0bc15b36dadd30037c8,29,36),(0x111a516613fccb2a1094d4c,29,45),(0x1077c88b7e1be0455cdc8b5e,29,47),(0x1bcc44bc5f0707c975bc8fdc,29,49),(0x11dc70dd36f24684b25ce882,29,50),(0x58bcb7a800982cc0e87b1cc,29,53),(0x27eb79d319ae368ace2528,31,51),(0x23ae2cc189133d9583bad490,32,36),(0x120834f00f395e175a35a1ea,32,49),(0x18d154b5f48090f339b091a0,32,53),(0x6973030aee2da194dabf880,33,36),(0xf03534e6731197f73c81560,33,49),(0x9cb4b70a0b4c5fc9e5ae208,33,50),(0x402e015049d933269ea12270,34,52),(0x10051de3234da3cabaa3d10,35,39),(0x3b21310f7fc294365e16ef4,35,40),(0x15faa4ffe5268ea719d8dd98,35,53),(0x31977a4fed25b0ef2763520,36,43),(0xa01aa64ab6286b9e080cc0f0,36,46),(0x2342c6476f2bdfbc2430469c,36,47),(0x46df5de0ac7345b196d65490,36,51),(0x6d0d4f2650e83e566c1c1d74,36,52),(0x6b39b6853a69eca7840d81,39,46),(0x1782bb31c6c792710f149ed,39,47),(0x14acbeeefbd40e9999c3c0a,40,43),(0x2513cf6914c4e6e4f6158bd,40,46),(0x254fbd40621a46f7e16a184,40,47),(0x32aef1ff1379def9995fd76,42,51),(0x18bfbce8665b819ffc6c5b35,43,49),(0x5f60669fd8e3c812bce5a2b7,43,50),(0x105d668aa1d02a3cff44cec9,43,51),(0x11e32f1d2efb97fcdc253b86,43,53),(0x5a49b5127c600eda61dc00db,44,44),(0x6b2e6d1283df54a9fe07398c,44,47),(0x2c40b1448f3de98267fa8b21,44,49),(0x8954308153ec3632d49d974,44,51),(0xf2e3b14be80a09953c9987b,45,48),(0x163b2c340e8c1937bcd719e7,46,50),(0x3e54a35d73bb330dce1b4091,46,53),(0x353aadad4919b3961dcb5c43,47,53),(0x15741e21f4a09a57108f60aa,48,48),(0xa0d2cf7aa8ba17e3c42722d,48,50),(0x15c2a80771928d9737a6e6f8,48,52),(0x291bb41d7a06f2dc5fee0b4,49,52),(0x9043521d46428d30060b425,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x144890fc0b2eb79aad1d1b4,![0,4,-1,0,0,0,-2,0,1,1,-1,-2,-2]),(0x5423f11a39944bb9d51b34c,![1,-3,0,-1,-2,1,1,1,2,1,0,-2,-4]),(0x4b7473e0199262936a551c,![7,23,31,-40,-20,-13,-3,7,-8,-23,2,12,-4]),(0x234b7e08d38cb6e7e083d4,![11,-40,1,-5,-5,2,24,-6,4,-13,26,3,-4]),(0x9f05ab328e158a13b6148,![16,-4,12,-8,-21,15,-24,-14,17,16,-2,2,-40]),(0x45db632e726007b9cef0568,![2,-1,-4,-1,4,1,2,-3,-1,1,-4,2,-2])]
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
theorem conclusion : AffineWireTree.Solves t3081 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3081

namespace W113Vega13.C00.N3083
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3083
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3083.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x7445b677aede627e45b4,0x1102111000,[.raw 2 0x3f5f57f 8 0x13402012e020c04]⟩,⟨2,0x589b9ed879755ab0eb4,0x1000200111100,[.raw 2 0x1fff55f 25 0x12c02053605340a3305320530052f1424041d021b040e0f15]⟩,⟨2,0x6941208de230f4c43bea,0x1000100211100,[.raw 2 0x1fdfd5f 34 0x12c0202f73604a635029333642f162a0329281d01b41c1e1a01961901961606b917]⟩,⟨2,0x169b5e305f136ef233e0,0x1200100110100,[.raw 2 0x1fdf5df 23 0x1e360f350f2f372c0a2b012a061d0c0e040d2813013302]⟩,⟨2,0x879b3f5b918e1dffa6e,0x110101211001,[.raw 2 0x35ddd7d 10 0x131020a020006013002]⟩,⟨2,0x331a2cfcf956e86bccd6,0x1001010200110,[.raw 2 0x1f77fd7 10 0x130020131020a020006]⟩,⟨2,0x61c7422b4f94cbc44e6,0x1101211000,[.raw 2 0x3f5dd7f 25 0x134021e360535052f1e2e192c012a021d0c16080d140c1e15]⟩,⟨2,0x16c2415d75a5405f15e,0x1000120110100,[.raw 2 0x1fdf5df 28 0x2933502932f02f72c012a042902ac240a1d281b3c18039013013302]⟩,⟨2,0x2d0d0cc6c7d47c8cb68c,0x200100111000,[.raw 2 0x3fdf57f 22 0x13602012a01290128012701261421141a460e01af11]⟩,⟨2,0xa7ba6ead53c02c6db00,0x110121000110,[.raw 2 0x35ddfd7 30 0x1c835192c022a012902270196241e1f281d281801fa130133012f012c06]⟩,⟨2,0x1f356128d05d5c5291b8,0x110121001110,[.raw 2 0x35ddf57 30 0x19363c3519340a332d2c022706212c1f041d0a180a14140d018719012f02]⟩,⟨2,0x4f0130f269356d2626fc,0x110101020110,[.raw 2 0x35ddfd7 25 0x5035192d372c012a1421201d0a180a0f69110133012f012c06]⟩,⟨2,0x36fd1eaa41378e74cb5c,0x1001020110001,[.raw 2 0x1f7f5fd 30 0x12f0219363c3519340a332d2c022706212c1f041d0a180a14140d018719]⟩,⟨2,0x196dd37e120ee62554b0,0x1120111001,[.raw 2 0x3f5f57d 21 0x53605340a2f041f021d021802160a0f0135020c04]⟩,⟨2,0x91845671717e9e9e22a,0x1101211001,[.raw 2 0x3f5dd7d 30 0x13402000401963601af35192f7d2c012a04290a1d3c16280e640c019615]⟩,⟨2,0x953e796c53c2e7e8622,0x100100211000,[.raw 2 0x37dfd7f 22 0x13602012a01290128012701261421141a461501af11]⟩,⟨2,0x14738871d76ab036bb62,0x1010110201100,[.raw 2 0x1dd7f5f 27 0x132020a36053405300a2e052d0a23041d021a0212020e0a000f17]⟩,⟨2,0xf62733571c14845fbba,0x200100111001,[.raw 2 0x3fdf57d 21 0x136020004053605350534052c0214060e020d0a0f]⟩,⟨2,0xf7250f3611fa2f384f8,0x100101211001,[.raw 2 0x37ddd7d 10 0x1310200040130020a04]⟩,⟨2,0x1b675780a41d72a06638,0x110010200111,[.raw 2 0x35f7fd5 10 0x12e0222040134020c04]⟩,⟨2,0x117943020dc4b90f7214,0x101001210011,[.raw 2 0x377ddf5 27 0xa36053405300a2e052d0a23041d021a0212020e0a000f17013202]⟩,⟨2,0x355983ca9cec3056d02e,0x1000010121100,[.raw 2 0x1ff775f 28 0x1350133012f022c08012a01290128012701261421461d141a01af11]⟩,⟨2,0xa7fa89a5cbd50f7bef8,0x111011200011,[.raw 2 0x3575ff5 34 0x2f73604a635029333642f162a0329281d01b41c1e1a01961901961606b917012c02]⟩,⟨2,0x2567de24753f4c83e2a4,0x100100121000,[.raw 2 0x37df77f 23 0x1360205350534052f0a2c021f021d0216020e020d0513]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3083.length) := [(0x30363c5969957ba02f50,3,38),(0x3ff9132c0799d5528a2,3,41),(0x4e813bc7cfdf3ff9290c,13,13),(0x69c34d447f4d3b3cd810,13,14),(0x1424c9c57e347b53ecc4,13,18),(0xa925e3db81bbd36beed8,14,14),(0x50297f3b30fbc810940,14,18),(0x457bcdf5b7c3ccd7ed4,14,33),(0xa64e880e7ebacae1192,14,39),(0x4b4de2aadb136fd2a580,16,33),(0x1cdce308c6a3c4cf4b58,16,44),(0xa0adb6c83ca09eda324,18,33),(0x2537119ada03de3db8e0,19,29),(0x254f9e5b14f0b9fa1888,20,21),(0x581669a10225bb765898,20,22),(0x1716ba5db5b1916eb160,20,32),(0x805c346f7b5c875f0c14,20,35),(0x17b0651b2c38ac201f76,20,47),(0x123c4aac0395b430a62da,20,53),(0x23fe78333bda53cbe828,21,24),(0x742dc7ae113b82c86324,22,24),(0x2537119ada03de3db8e0,22,29),(0x3d3b1df1c0cfed9b7d6,22,38),(0x45033ed226d5549ba72,22,39),(0x61b9907dad1c90077e4,22,41),(0x747425d6bb0fabbc9c64,23,53),(0x44b1375f78751b01f064,24,25),(0x5d17af8576760863d4c,24,42),(0xbb0756b64a3c7e936d34,25,52),(0x699afdf06053628d5b9a,26,45),(0x1dece040ceb0ca0f4d47a,26,54),(0x2cbea2384aada0e79a38,28,29),(0x359dced31cbb2d162068,29,30),(0xa838f7cdbb5242d05894,29,32),(0x70a9e4b4924f7a0d8c6,29,39),(0x53f2f0e778e3c61002a,29,41),(0x68e69985e2789416dfe,29,42),(0x372a5ddf7b5f4d79c54a,30,44),(0x314aed9bb18af81c0c20,31,31),(0x7fd047b4276f8e50fe8,31,32),(0x6b62103af024791737a,31,40),(0x12a1cb0082746d1c4c0,32,40),(0x23df6454b27c3bac4b0,32,50),(0xa3b2cd2c32c0d86cebe,33,54),(0x21226b896ff839a4b74c,36,38),(0x170b1498a166645daed1,38,44),(0x1505e249e8cda7db4521,38,50),(0x250f6ed61e8a7b99e150,38,54),(0x1b0654de80c5dd04ed5e,39,44),(0xa0dc948c9d9302c3902,39,46),(0x20b1e49d1487c510ec0c,39,52),(0x1c8db649e3c17a56ae59,39,53),(0x2c51d1b151df6ca11d70,39,54),(0x4549fd36ef85cd0d18,40,40),(0x14d207a4f23bac1da0f2,40,44),(0x37ade65a2b9c0602c6c,40,46),(0x1e8e0e362d2ab534a18b,40,47),(0x2a74f0e2c31c3bce9b53,40,52),(0x6bdd420d979885be26e,40,53),(0x97b5f808472ae88bd9b,40,54),(0x64950f3bcb1fd83ed2a,41,51),(0x5cff3e97931eaeb143,41,54),(0x1913e34a978fa950ca73,42,44),(0x759ef1e5a53b14170f3,42,50),(0x5a61b3fde7145e4dec8,42,52),(0x20da0e95f3c8c1ae7776,42,53),(0x76ff3364636bb27371e,42,54),(0xb5a54b1762204caee1ab,45,45)]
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
theorem conclusion : AffineWireTree.Solves t3083 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3083

namespace W113Vega13.C00.N3085
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3085
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3085.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x4f60efb0193788,0x1102111000,[.raw 2 0x3f5f57f 8 0x13402012e020c04]⟩,⟨2,0xad3b0aff7a8528,0x1001102111000,[.raw 2 0x1f5f57f 8 0x134020c04012e02]⟩,⟨2,0x247871c19dc0c,0x100102111000,[.raw 2 0x37df57f 6 0x13102013602]⟩,⟨2,0x30e5c455bfeaec,0x1000100211100,[.raw 2 0x1fdfd5f 31 0x12c0219354b3401c833642f4b2e072a032902ac230196221e1e281d02f717]⟩,⟨2,0x52a10521b7e15c,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c020537553505330a2f03280221221d1e1a5a11]⟩,⟨2,0x108eedaaf9e644,0x100101211000,[.raw 2 0x37ddd7f 25 0x1310205351430192f142e192c012a121d1c160815080f5a15]⟩,⟨2,0x67183a0c2e140c,0x1001010200110,[.raw 2 0x1f77fd7 10 0x130020131020a020006]⟩,⟨2,0x625efa5a22fc54,0x100101211001,[.raw 2 0x37ddd7d 10 0x1310200040130020a04]⟩,⟨2,0x138cabedfea904,0x1001020110001,[.raw 2 0x1f7f5fd 28 0x12f0201e13701e13501290e2701c8246421018c1f281d321804bf13]⟩,⟨2,0x3f1efbf624f99a,0x1001010121000,[.raw 2 0x1f7777f 34 0x1370201a53501a52f01a52c092a01ac210820521d081a10190818100f080e039a19]⟩,⟨2,0x20243263889072,0x1001020111000,[.raw 2 0x1f7f57f 17 0x137021e2e192c01290a240a1f0c1b3c0d]⟩,⟨2,0x268c7be3ccaf30,0x110101020111,[.raw 2 0x35ddfd5 34 0x1a53501a52f01a52c092a01ac210820521d081a10190818100f080e039a19013702]⟩,⟨2,0x376737e4b3ea40,0x1011012000111,[.raw 2 0x1d77fd5 6 0x13602013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3085.length) := [(0x30be96b755f8650,3,16),(0x4037098998de808,12,14),(0xe18a8da32adc38,12,26),(0x11cd590bd966540,12,33),(0x7f24f88d4ffa6c,13,29),(0x1a2d92695828488,13,44),(0x2f100d77a6c9bc,13,51),(0x118dd1874d22188,13,55),(0x44a2720fe4cd40,14,14),(0x227ac8cf2a5014,14,29),(0x8dc3174e5d7c24,14,47),(0x3017a1ff03fc08,16,22),(0x11e54501025238,16,33),(0xf4d9ba66e8cf0c,16,44),(0xe7a8e635820e90,16,55),(0x8a49e4237fd40,18,32),(0x53eda9976b2fb8,18,33),(0x1a6fc3e667f3188,18,35),(0x7f270d44a70f6,18,45),(0xccc694fe163ec0,18,47),(0x23ea58819906cf8,18,49),(0xf428285bf8cf0,18,52),(0x78de2d2d0c5204,18,55),(0x72f2fee5442c7c,19,29),(0x99404ff7a66938,19,44),(0x2345128a7ea97f8,20,34),(0xb718400c134e1e,20,45),(0x52f3ace6372434,20,48),(0x92d1fb125165cc,20,53),(0x207fd671d7aea8,21,29),(0x2e0f180267075c,22,29),(0xde081c25de5940,22,36),(0x1a68dec743bcb94,22,44),(0xfc3ba76ae64c14,22,47),(0x944222592cb710,22,55),(0x12bbacf96b21fb8,24,34),(0x129424549d08ae0,24,35),(0x1fa4b7a1bc6e620,24,36),(0x4d5a1155e39a00,24,45),(0x619620b098b9e4,24,49),(0x2421a10d18193c,25,29),(0x147613005018252,25,55),(0x226878a30b9084,26,29),(0x9c6e1e49cb6390,26,36),(0x955f07d30229a0,26,55),(0x1916bc04dbf1a60,27,36),(0xdaf4b4be7b030c,27,47),(0x1ae2d291b3462fc,27,53),(0x724096fbec5ba0,28,29),(0x5744f716623514,28,50),(0xa87887c80f31fc,29,30),(0x1fcc584ae486984,29,35),(0xa22c42d23224,29,41),(0xc0476c72198f02,29,46),(0x5f6f7d10290070,31,34),(0x2b608531e28c170,31,36),(0x717ed2d76e6dfc,31,48),(0x64da4491750bb0,31,51),(0xeb54777b8cfec8,32,36),(0x6e376e7a9ba33c,32,44),(0xd313cd6e4e18e4,32,50),(0x8a5d939046cf74,33,44),(0xbf2decab2f8aac,33,55),(0x180bd0ff81fe04,34,38),(0x1cb90fe265c5f8,36,38),(0x4ebcb023f7bde,39,47),(0x1c93376b2bab97,39,55),(0x1dd2c79b6d526,40,43),(0x140d7b8f8b940c,40,47),(0x1ce5e6d76aec18,40,55),(0xfad34e4373860,41,51),(0x1b2d0954bf9ca53,44,45),(0x10313db31f324b4,45,48),(0x11bbd0f1a9412f6,48,48),(0x48f9c871fc99c4,48,53),(0x25e40e78ea6dc9c,50,52)]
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
theorem conclusion : AffineWireTree.Solves t3085 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3085

namespace W113Vega13.C00.N3087
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3087
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3087.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x23216,0x1001102111000,[.raw 2 0x1f5f57f 8 0x134020c04012e02]⟩,⟨2,0x1ec89,0x1000100111200,[.raw 2 0x1fdf57f 27 0x12c020a350a3405330a2f052e0a2b0221021d041b0416080e1e17]⟩,⟨2,0x2ad0f,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c02413505340a330f2f022802211a1d161a020f020d4b15]⟩,⟨2,0x2d2ee,0x1001010200110,[.raw 2 0x1f77fd7 10 0x130020131020a020006]⟩,⟨2,21726,0x1101210001,[.raw 2 0x3f5ddfd 18 0x1370134012f0601350133012c0222020c0a]⟩,⟨2,9308,0x1001020110001,[.raw 2 0x1f7f5fd 27 0x12f0232351e331431322c01270a241a1f0a1d0a180814080d5f17]⟩,⟨2,60268,0x1001010110002,[.raw 2 0x1f775ff 10 0x12f0201370133012c06]⟩,⟨2,7093,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1380224022306013402]⟩,⟨2,12455,0x1110010201110,[.raw 2 0x15f7f57 18 0x1350133012c0222020c0a01370134012f06]⟩,⟨2,63318,0x1110210000111,[.raw 2 0x15f7fd5 8 0x138022404013402]⟩,⟨2,73744,0x110101211001,[.raw 2 0x35ddd7d 10 0x131020a020006013002]⟩,⟨2,43099,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13802013102]⟩,⟨2,78562,0x1010110201100,[.raw 2 0x1dd7f5f 14 0x1320201370133012f012d012b0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3087.length) := [(6726,0,0),(13827,0,1),(13525,0,2),(13157,0,3),(13082,0,4),(13191,0,5),(12780,0,6),(12900,0,7),(13096,0,8),(13152,0,9),(13021,0,10),(13602,0,11),(13529,0,12),(51293,0,40),(6785,1,1),(13434,1,2),(13244,1,3),(13149,1,4),(13102,1,5),(13293,1,6),(12557,1,7),(13013,1,8),(12977,1,9),(12954,1,10),(14141,1,11),(13834,1,12),(6676,2,2),(13248,2,3),(13121,2,4),(13238,2,5),(12921,2,6),(12919,2,7),(13375,2,8),(13251,2,9),(13446,2,10),(13513,2,11),(13196,2,12),(0x2430ce,2,36),(6599,3,3),(13182,3,4),(13246,3,5),(13174,3,6),(13239,3,7),(13206,3,8),(13227,3,9),(13224,3,10),(13194,3,11),(0xfc0db8,3,12),(442,3,18),(50843,3,22),(0xce8b0,3,44),(0x11aecb,3,45),(6695,4,4),(13113,4,5),(13594,4,6),(13258,4,7),(13078,4,8),(13086,4,9),(12867,4,10),(13208,4,11),(13328,4,12),(6668,5,5),(12981,5,6),(13287,5,7),(13325,5,8),(13337,5,9),(13426,5,10),(13093,5,11),(13158,5,12),(7048,6,6),(13500,6,7),(12868,6,8),(12974,6,9),(12401,6,10),(13042,6,11),(13370,6,12),(6826,7,7),(13338,7,8),(13308,7,9),(13473,7,10),(12742,7,11),(12889,7,12),(6691,8,8),(13346,8,9),(13681,8,10),(12800,8,11),(12742,8,12),(6673,9,9),(13569,9,10),(13002,9,11),(12983,9,12),(0x256817,9,49),(0x10ba6a,9,51),(7096,10,10),(12491,10,11),(12362,10,12),(49532,10,40),(6959,11,11),(13996,11,12),(7105,12,12),(0x9fa91,12,22),(0x1267f8,12,29),(0x7a59ad,12,47),(0x2e732d,12,53),(0x7bf8f,13,44),(0x4d82f,13,51),(14494,14,29),(59864,15,44),(0x34688,15,51),(0x95449,16,44),(1759,16,47),(0x46905,16,51),(1788,18,29),(0xc60c6,18,44),(0x3b28d,18,53),(0x38fd0,22,24),(0xd4e94,22,36),(362,22,39),(0xbbb3e,24,34),(22218,24,35),(0x79b14,24,36),(51655,24,45),(17895,26,51),(0x604f6,27,36),(3345,28,40),(67702,29,35),(0x92166,29,36),(1774,29,40),(2841,29,42),(0x27e60,29,45),(0x3a659,29,47),(0x6ae5f,29,49),(55025,29,50),(0x2d394,29,51),(0x53430,32,44),(0x908b4,33,36),(7771,33,40),(0x680a9,34,43),(0xf998e,34,51),(0xcbd94,34,56),(80727,35,40),(0x19d00b,36,43),(0x202b21,36,47),(0x4694f,36,52),(0x393347,36,53),(37464,39,53),(28603,40,49),(11873,40,52),(15890,40,55),(22627,43,43),(59039,43,51),(0x18d7f2,44,44),(0xd0b8c,44,45),(0x18f6ac,44,53),(0x112ea5,45,48),(0xdd81a,45,56),(0x6551b,47,47),(0x4a8a9,47,48),(0xfce3c,47,49),(0x36708,47,51),(0x3049a,48,48),(0x56d57,49,50),(0xe7f41,49,52),(0x4ee16,51,56),(0xa4256,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(950,![15,30,4,0,5,-7,11,-19,-20,-13,-38,36,40]),(1264,![16,-40,7,0,-10,1,17,-11,-4,-6,15,15,11]),(883,![20,14,17,0,-15,7,-40,-16,7,7,21,13,2])]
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
theorem conclusion : AffineWireTree.Solves t3087 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3087

namespace W113Vega13.C00.N3088
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3088
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3088.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xcdb8bd070,0x1001102111000,[.raw 2 0x1f5f57f 8 0x134020c04012e02]⟩,⟨2,0x18af073520,0x1000100111200,[.raw 2 0x1fdf57f 27 0x12c020a350a3405330a2f052e0a2b0221021d041b0416080e1e17]⟩,⟨2,0x19770ab888,0x1102111000,[.raw 2 0x3f5f57f 8 0x13402012e020c04]⟩,⟨2,0x33ad8b4cc8,0x1000100121100,[.raw 2 0x1fdf75f 30 0x12c0205387d351433192f042802210220341d2c1a0218020f040d019119]⟩,⟨2,0x202ce86460,0x1001010200110,[.raw 2 0x1f77fd7 25 0x130024b384b37192b0129092801962364223c210a1601e113]⟩,⟨2,0xea13ce9d8,0x110101211001,[.raw 2 0x35ddd7d 25 0x4b384b37192b0129092801962364223c210a1601e113013002]⟩,⟨2,0xf9089bd70,0x1001010111200,[.raw 2 0x1f7757f 14 0x1350133012f022c02090a013702]⟩,⟨2,0x803bd1048,0x1101210001,[.raw 2 0x3f5ddfd 18 0x1370134012f0601350133012c0222020c0a]⟩,⟨2,0xa1038245c,0x1110010201110,[.raw 2 0x15f7f57 18 0x1350133012c0222020c0a01370134012f06]⟩,⟨2,0x4c18471a4,0x1011010200111,[.raw 2 0x1d77fd5 19 0x5370530052f021d04160215020f0f0f013102]⟩,⟨2,0x1fec7ce5a0,0x111101020011,[.raw 2 0x355dff5 28 0x12a01290128012701261421461d141a01af1101350133012f022c08]⟩,⟨2,0x11c0606d54,0x1110010200111,[.raw 2 0x15f7fd5 10 0x12e0222020c06013402]⟩,⟨2,0x15ca4dd6b0,0x1010110201100,[.raw 2 0x1dd7f5f 14 0x1320201370133012f012d012b0a]⟩,⟨2,0x8a5e79b44,0x1111012000111,[.raw 2 0x1577fd5 22 0x12a01290128012701261421141a460e01af11013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3088.length) := [(0x76e49d4738,3,13),(0x54d7e6402,3,47),(0x184a5140c78,3,48),(0x116f9f19f30,10,50),(0x2dc49b54ac8,11,11),(0x647c0d2970,11,22),(0xafa81511cc,11,43),(0x1b35dbebd80,11,44),(0xafc3d5c668,12,13),(0x17933d59118,12,14),(0xdf619e7f28,12,26),(0x21197822bd4,12,43),(0x26d87789a50,12,44),(0xdc6eebb1f8,12,47),(0x3921295be4,13,48),(0x29c509dbe0,13,51),(0x1c12653a50,14,36),(0x6cd2eb73e8,15,51),(0x4f3bbce548,16,29),(0x46c97c3868,16,43),(0x136d92a487c,16,44),(0x7f45bdb090,16,47),(0x95a68bb690,16,51),(0x700e3bc58,18,33),(0x6cc0825ce4,18,44),(0x7f609a8b18,18,46),(0x50a9a3f350,18,47),(0x21a807dec8,18,53),(0xfd19fd192c,18,56),(0x141117c396,20,51),(0x8f497b4e0,22,24),(0x12fbab0ebf0,22,36),(0x317e9e2d48,22,47),(0x5563f9eb8e,22,51),(0x574c6d5170,24,34),(0x990a89b784,24,44),(0x776329cb30,24,47),(0x1902cdabf2,24,51),(0x63b1b9cbb0,24,53),(0x137a0d71648,24,56),(0xbbd602248,25,29),(0x5e61b3ab68,26,44),(0x10c266c718,26,47),(0x31ba3529c4,26,51),(0x2502c2328,29,29),(0x59d99ddbf8,29,34),(0xf337a910c0,29,36),(0x24ef52d488,29,45),(0x78034bae30,29,47),(0x2d5690efec,29,51),(0x279014ac78,29,53),(0x19e908bf8,29,55),(0x6f9aba17d8,29,56),(0x55212702d8,31,47),(0x44bd6e8708,33,36),(0x1b0787a88,34,40),(0x32d3bca060,34,50),(0x414e79aa88,36,46),(0x5eeb3341e9c,36,53),(0x9b081a654,39,51),(0xbd2e1e32,40,43),(0xc6553635a,40,47),(0x4c9cc614,40,50),(0x164858670,40,55),(0x6b14f4f91,41,51),(0xb6af115182,43,50),(0xb4ce069aea,43,55),(0xb2e1cae623,44,47),(0x4d317eb6c4,44,48),(0x1357187f3a,45,51),(0x73b520802c,47,47),(0x1e0bee18390,48,48),(0x695b78b24c,48,53),(0xe5ba75a238,50,50),(0xac320a2ff6,50,53),(0x1523a5e6c5c,50,55),(0xf7b0529038,50,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 62
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t3088 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3088

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve3088 : AffineWireTree.Solves t3088 goal := N3088.conclusion
theorem solve3087 : AffineWireTree.Solves t3087 goal := N3087.conclusion
theorem solve3086 : AffineWireTree.Solves t3086 goal := AffineWireTree.combine t3086 l3086 goal solve3087 solve3088
theorem solve3085 : AffineWireTree.Solves t3085 goal := N3085.conclusion
theorem solve3084 : AffineWireTree.Solves t3084 goal := AffineWireTree.combine t3084 l3084 goal solve3085 solve3086
theorem solve3083 : AffineWireTree.Solves t3083 goal := N3083.conclusion
theorem solve3082 : AffineWireTree.Solves t3082 goal := AffineWireTree.combine t3082 l3082 goal solve3083 solve3084
theorem solve3081 : AffineWireTree.Solves t3081 goal := N3081.conclusion
theorem solve3080 : AffineWireTree.Solves t3080 goal := AffineWireTree.combine t3080 l3080 goal solve3081 solve3082
theorem solve3079 : AffineWireTree.Solves t3079 goal := N3079.conclusion
theorem solve3078 : AffineWireTree.Solves t3078 goal := N3078.conclusion
theorem solve3077 : AffineWireTree.Solves t3077 goal := N3077.conclusion
theorem solve3076 : AffineWireTree.Solves t3076 goal := AffineWireTree.combine t3076 l3076 goal solve3077 solve3078
theorem solve3075 : AffineWireTree.Solves t3075 goal := AffineWireTree.combine t3075 l3075 goal solve3076 solve3079
theorem solve3074 : AffineWireTree.Solves t3074 goal := AffineWireTree.combine t3074 l3074 goal solve3075 solve3080
theorem solve3073 : AffineWireTree.Solves t3073 goal := N3073.conclusion
theorem solve3072 : AffineWireTree.Solves t3072 goal := N3072.conclusion
theorem solve3071 : AffineWireTree.Solves t3071 goal := AffineWireTree.combine t3071 l3071 goal solve3072 solve3073
theorem solve3070 : AffineWireTree.Solves t3070 goal := N3070.conclusion
theorem solve3069 : AffineWireTree.Solves t3069 goal := N3069.conclusion
theorem solve3068 : AffineWireTree.Solves t3068 goal := N3068.conclusion
theorem solve3067 : AffineWireTree.Solves t3067 goal := N3067.conclusion
theorem solve3066 : AffineWireTree.Solves t3066 goal := AffineWireTree.combine t3066 l3066 goal solve3067 solve3068
theorem solve3065 : AffineWireTree.Solves t3065 goal := AffineWireTree.combine t3065 l3065 goal solve3066 solve3069
theorem solve3064 : AffineWireTree.Solves t3064 goal := AffineWireTree.combine t3064 l3064 goal solve3065 solve3070
theorem solve3063 : AffineWireTree.Solves t3063 goal := N3063.conclusion
theorem solve3062 : AffineWireTree.Solves t3062 goal := N3062.conclusion
theorem solve3061 : AffineWireTree.Solves t3061 goal := N3061.conclusion
theorem solve3060 : AffineWireTree.Solves t3060 goal := AffineWireTree.combine t3060 l3060 goal solve3061 solve3062
theorem solve3059 : AffineWireTree.Solves t3059 goal := AffineWireTree.combine t3059 l3059 goal solve3060 solve3063
theorem solve3058 : AffineWireTree.Solves t3058 goal := N3058.conclusion
theorem solve3057 : AffineWireTree.Solves t3057 goal := N3057.conclusion
theorem solve3056 : AffineWireTree.Solves t3056 goal := AffineWireTree.combine t3056 l3056 goal solve3057 solve3058
theorem solve3055 : AffineWireTree.Solves t3055 goal := N3055.conclusion
theorem solve3054 : AffineWireTree.Solves t3054 goal := AffineWireTree.combine t3054 l3054 goal solve3055 solve3056
theorem solve3053 : AffineWireTree.Solves t3053 goal := AffineWireTree.combine t3053 l3053 goal solve3054 solve3059
theorem solve3052 : AffineWireTree.Solves t3052 goal := AffineWireTree.combine t3052 l3052 goal solve3053 solve3064
theorem solve3051 : AffineWireTree.Solves t3051 goal := N3051.conclusion
theorem solve3050 : AffineWireTree.Solves t3050 goal := AffineWireTree.combine t3050 l3050 goal solve3051 solve3052
theorem solve3049 : AffineWireTree.Solves t3049 goal := N3049.conclusion
theorem solve3048 : AffineWireTree.Solves t3048 goal := AffineWireTree.combine t3048 l3048 goal solve3049 solve3050
theorem solve3047 : AffineWireTree.Solves t3047 goal := AffineWireTree.combine t3047 l3047 goal solve3048 solve3071
theorem solve3046 : AffineWireTree.Solves t3046 goal := AffineWireTree.combine t3046 l3046 goal solve3047 solve3074
theorem solve3045 : AffineWireTree.Solves t3045 goal := N3045.conclusion
theorem solve3044 : AffineWireTree.Solves t3044 goal := N3044.conclusion
theorem solve3043 : AffineWireTree.Solves t3043 goal := AffineWireTree.combine t3043 l3043 goal solve3044 solve3045
theorem solve3042 : AffineWireTree.Solves t3042 goal := N3042.conclusion
theorem solve3041 : AffineWireTree.Solves t3041 goal := N3041.conclusion
theorem solve3040 : AffineWireTree.Solves t3040 goal := AffineWireTree.combine t3040 l3040 goal solve3041 solve3042
theorem solve3039 : AffineWireTree.Solves t3039 goal := N3039.conclusion
theorem solve3038 : AffineWireTree.Solves t3038 goal := N3038.conclusion
theorem solve3037 : AffineWireTree.Solves t3037 goal := N3037.conclusion
theorem solve3036 : AffineWireTree.Solves t3036 goal := AffineWireTree.combine t3036 l3036 goal solve3037 solve3038
theorem solve3035 : AffineWireTree.Solves t3035 goal := AffineWireTree.combine t3035 l3035 goal solve3036 solve3039
theorem solve3034 : AffineWireTree.Solves t3034 goal := AffineWireTree.combine t3034 l3034 goal solve3035 solve3040
theorem solve3033 : AffineWireTree.Solves t3033 goal := N3033.conclusion
theorem solve3032 : AffineWireTree.Solves t3032 goal := N3032.conclusion
theorem solve3031 : AffineWireTree.Solves t3031 goal := AffineWireTree.combine t3031 l3031 goal solve3032 solve3033
theorem solve3030 : AffineWireTree.Solves t3030 goal := N3030.conclusion
theorem solve3029 : AffineWireTree.Solves t3029 goal := AffineWireTree.combine t3029 l3029 goal solve3030 solve3031
theorem solve3028 : AffineWireTree.Solves t3028 goal := AffineWireTree.combine t3028 l3028 goal solve3029 solve3034
theorem solve3027 : AffineWireTree.Solves t3027 goal := AffineWireTree.combine t3027 l3027 goal solve3028 solve3043
theorem solve3026 : AffineWireTree.Solves t3026 goal := AffineWireTree.combine t3026 l3026 goal solve3027 solve3046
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
    have v3026 : Valid t3026 x := by
      refine push_valid 38 t2902 ⟨negLinear l2902, true⟩ x v2902 ?_
      change 0 < evalLinear (negLinear l2902) x
      rw [evalLinear_neg, e2902]
      exact neg_pos.mpr (hneg 5767 (by decide))
    exact solve3026 x (fun j => hw.nonneg _) (weights_mass w hw) v3026
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H4_R1.H2 := W113Vega13.PhysicalCase.solution
