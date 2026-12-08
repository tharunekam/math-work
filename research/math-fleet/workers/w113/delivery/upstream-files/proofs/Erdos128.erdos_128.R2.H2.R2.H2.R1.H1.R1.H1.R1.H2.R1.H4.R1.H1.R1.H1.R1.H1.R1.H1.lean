import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
def t1 := AffineClosure.positive t0 l0
def l1 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t2 := AffineClosure.positive t1 l1
def l2 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,1,-1,-1,1]
def t3 := AffineClosure.positive t2 l2
def l3 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t4 := AffineClosure.positive t3 l3
def l4 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t5 := AffineClosure.positive t4 l4
def l5 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t6 := AffineClosure.positive t5 l5
def l6 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t7 := AffineClosure.positive t6 l6
def l7 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,1]
def t8 := AffineClosure.positive t7 l7
def l8 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t9 := AffineClosure.positive t8 l8
def l9 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,1,-1,1,-1]
def t10 := AffineClosure.positive t9 l9
def l10 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t11 := AffineClosure.positive t10 l10
def l11 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t12 := AffineClosure.positive t11 l11
def t13 := AffineClosure.negative t11 l11
def t14 := AffineClosure.negative t10 l10
def t15 := AffineClosure.negative t9 l9
def l15 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t16 := AffineClosure.positive t15 l15
def l16 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,-1,-1,-1,1,1]
def t17 := AffineClosure.positive t16 l16
def t18 := AffineClosure.negative t16 l16
def t19 := AffineClosure.negative t15 l15
def t20 := AffineClosure.negative t8 l8
def l20 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t21 := AffineClosure.positive t20 l20
def l21 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t22 := AffineClosure.positive t21 l21
def l22 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t23 := AffineClosure.positive t22 l22
def t24 := AffineClosure.negative t22 l22
def t25 := AffineClosure.negative t21 l21
def t26 := AffineClosure.negative t20 l20
def l26 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,-1,1,-1,1,1,-1]
def t27 := AffineClosure.positive t26 l26
def t28 := AffineClosure.negative t26 l26
def l28 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,-1,1,1]
def t29 := AffineClosure.positive t28 l28
def t30 := AffineClosure.negative t28 l28
def l30 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t31 := AffineClosure.positive t30 l30
def t32 := AffineClosure.negative t30 l30
def l32 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t33 := AffineClosure.positive t32 l32
def t34 := AffineClosure.negative t32 l32
def l34 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t35 := AffineClosure.positive t34 l34
def t36 := AffineClosure.negative t34 l34
def t37 := AffineClosure.negative t7 l7
def l37 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t38 := AffineClosure.positive t37 l37
def l38 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,1,-1,-1]
def t39 := AffineClosure.positive t38 l38
def t40 := AffineClosure.negative t38 l38
def t41 := AffineClosure.negative t37 l37
def l41 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,1,-1,-1]
def t42 := AffineClosure.positive t41 l41
def t43 := AffineClosure.negative t41 l41
def l43 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,1,1]
def t44 := AffineClosure.positive t43 l43
def l44 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,1,1]
def t45 := AffineClosure.positive t44 l44
def t46 := AffineClosure.negative t44 l44
def l46 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t47 := AffineClosure.positive t46 l46
def t48 := AffineClosure.negative t46 l46
def t49 := AffineClosure.negative t43 l43
def l49 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t50 := AffineClosure.positive t49 l49
def t51 := AffineClosure.negative t49 l49
end W113Vega13.C04

namespace W113Vega13.C04.N12
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2b935a1f417b8d294b57e080,0x1000210101100,[.raw 2 0x1ff775f 24 0x137020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x65d580f84e70b97a9a09d20,0x2000110101100,[.raw 2 0x3fd775f 25 0x13702143614341433052f05251423121d0219060e040d2815]⟩,⟨2,0x1de97e0cb9c2c49742454410,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x24291efd6e79eb6f1743dd20,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13702482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117]⟩,⟨2,0xde5e5e093ef296fef849390,0x1010010001121,[.raw 2 0x1df7f5d 21 0x134020a350a33012b05280a250a23061d02191411]⟩,⟨2,0x76f5123ff4205331c9c8610,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802012f02]⟩,⟨2,0x63f42b9d339219ef6cce250,0x1001000111200,[.raw 2 0x1f7f57f 17 0x13602052f0a240220021f041b02190f0d]⟩,⟨2,0x84fa77a89572e7cdfc52ee0,0x2100101111000,[.raw 2 0x37dd57f 6 0x13302013102]⟩,⟨2,0x1a1a687c2603e8491dc2e980,0x1001000211100,[.raw 2 0x1f7fd5f 15 0x136020f371423021f061d020d050b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12.length) := [(0xb0e58fbda1192ebf592680,13,14),(0x1024816cecf54886673724a0,13,25),(0x338e2b59fbe4f949a1303c0,13,32),(0x3b55a54dfc69e2854288ec0,13,38),(0x1719fb1f5aa08794a221426,13,43),(0xefdf307877f2cd6d108b320,14,14),(0xc46a929dbc9c604d0f11a60,14,30),(0x37fa2566a456b3b9616c980,14,47),(0x20740dde304b171171983b00,15,35),(0x6bfe8e5b569181505901010,15,54),(0x3b86396570a6c0dc9129c60,16,31),(0xed72f42f5733882414ef720,16,32),(0x1250fd6a9bdca07e32cdfb6,16,43),(0x67dcaf11f3388a17c15a7a0,17,51),(0xecdf51fd7664de9a2b8f0c0,18,18),(0x14cc21e25444de54af0c0a20,18,32),(0x1f2ffe1a7934876360c7208,18,43),(0x25fdf56e9a544d8b3abc848,19,43),(0xb37158644ff890d28c0ab80,19,53),(0x42123ade8fdc2aad1dcc7300,20,35),(0x19e0a19520c865015b9394b0,20,40),(0xf62113b3873692ab7f523a0,20,50),(0x127b8e13aea345bec03c1db0,20,53),(0x3a7e614df13ca874a547d80,21,31),(0x147d33cb8790d1c77d5a4320,21,55),(0xfa83251e8a2aad1b8583a80,22,31),(0x1908f1f1f1c89a2e6a18ff40,22,50),(0x2318f4fbcb97a9a0be9cc7d0,22,53),(0x1554e601a2ce8fd25b6a80d0,23,51),(0x21730a0b24dcea019378eb30,23,55),(0x12ee894c7f969eb933abfe0,24,32),(0x584253e1fb4f11cd4f10b0,24,43),(0xea0cc420ce1cd74839eef00,24,50),(0x3a44b317d3b5d47dd9c400,25,38),(0x5bc3542484e94a3b5abb90,25,39),(0x25d1b1f5b741912355ef2620,25,52),(0x98e4207cbb310e8002d880,26,32),(0x7efccc5d820803d5bdd64c20,26,35),(0x2fd155135284d5ee70eee60,26,47),(0x4600f6a6a9209cb83cd77410,26,51),(0x5b0673334f39c0e7aadc6d90,26,52),(0x33abe75edff842d7e424b1f0,27,50),(0x52eb57f5655502263f721c0,28,28),(0x4008e86fcf0ffddb0746d600,28,29),(0x17206360ba08bf4470f780,28,34),(0x12691a78a91a18064334bd80,28,45),(0xaba4d9943a1739bb6be7a20,29,29),(0xb933c9a7f8bc66a727af160,29,32),(0x22b4f35217f043a59092650,29,42),(0x591de1db9094cb05d412e40,29,43),(0x27f431993e41785650ea15c0,29,53),(0x14c3825c373f58e8bc2e920,30,52),(0x2a76cf2519273c029fbd7a0,30,54),(0x170f967e1de220a75cf1a4a0,31,32),(0x46cce6c17410c357ad6910,31,39),(0x4dc6f34daecb0ef3ba571de0,31,51),(0xb0b835330644b468c0ccf20,31,52),(0x89e0af33e9225a3ff4f4460,32,33),(0x158295c7d549de8e8b2e1910,32,53),(0x4ee35beec9a3d6d305f6fec0,33,50),(0x1167206a01f25e4142f809c0,35,38),(0xc98c75cd8d30c7fd712a10,35,39),(0x1365a18fbcbff60c4729dea0,35,41),(0x1af0d7bc8188d06a9189eb0,35,42),(0x42b2d6735160884cc815a4,38,43),(0x2b0283339bb6da3d6a60898,38,50),(0x1626f8144c0afd855bf7020,38,51),(0xdcb979ea245f6a822a4688,38,54),(0x8647c7dedab4cc33f1a4588,38,55),(0x23c73b02432246a24846618,39,40),(0x3124978ffcd86cce54735,39,43),(0x5e6ff7eb184549eb415fde0,39,45),(0x115030282c0952393f529b58,40,41),(0x1b12f34db3b4ec95431cf1,41,43),(0x233b442ea85dc687f500440,41,53),(0x36758f402104708445c25f8,41,54),(0x34b81990abc6aeb567ef43,42,43),(0x3ef1fdc980da4d2bebaa228,42,47),(0x28a94b51e8f7b507566510,42,53),(0x4931bfc7576b9c59dbc3910,43,45),(0x103ab2ef430f6203a523d99,43,47),(0x8d1d35f52c4464108e4ae18,45,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t12 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N12

namespace W113Vega13.C04.N13
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x542cb8318c50a02cc723f0d8,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x859356ce545815258048d3c,0x1000110121100,[.raw 2 0x1fd775f 25 0x53505340533053205300f2d041f02180217020d1415013702]⟩,⟨2,0x10ee1db694e2139efa917458,0x1010010001121,[.raw 2 0x1df7f5d 21 0x134020a350a33012b05280a250a23061d02191411]⟩,⟨2,0x3c356da8006be7ab8af58cbc,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020137020704]⟩,⟨2,0xd4333c3a00bbbd2daf5f09e,0x1001010121100,[.raw 2 0x1f7775f 8 0x130020137022404]⟩,⟨2,0x161f30ef5873d6ebb7f3d36,0x2100101111000,[.raw 2 0x37dd57f 6 0x13302013102]⟩,⟨2,0x4869471205e8e4036688968,0x1001000111200,[.raw 2 0x1f7f57f 17 0x13602052f0a240220021f041b02190f0d]⟩,⟨2,0xf7b6c40942841d73ccfbea,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13.length) := [(0x18d49361dde0ea4dfc7eabd2,7,39),(0x1c29aab1a3e4378ee620660c,13,25),(0x14e2654cb9b72efd050670,13,43),(0x52fca9dc39acabbe278d1ba,14,39),(0x559a54fa311c35167ddd7f20,14,45),(0x1bd3f413452a86337f8dad3e,14,51),(0xd3e22d8e6b33500fcc66750,15,47),(0xef9f0538dd27ba7ef1b46c,15,53),(0xa565ff351b24d7735825e89c,16,35),(0x2d13f15126d16874f3da6082,16,40),(0x951a8f1ce599c75de827748,16,45),(0x60b05e32592dc1758605c68,18,18),(0x3953fa065ace3a0992af7ee,18,43),(0x3c1e43fe70d9a30839af76fe,18,55),(0xa97c3d92c020697ad8cbb18,20,31),(0xb24d255fd634e4139b3f5e8,20,35),(0x316cd4be268384a5f27b0690,20,53),(0x2db2d1a71e564c4a002b500c,21,50),(0x1de84388f23c6998934cff18,22,53),(0xfd0e4d95b09d7f883ed63c0,23,50),(0x6685edbd0f2ba89d920913c,23,51),(0x1a185b64b132f19128929682,23,52),(0x60034ff95e1a70ca5db865a6,24,45),(0x46ecd53c9768d5f74b1b3f4c,24,50),(0xc5c12facfb39e4a300db51c,25,25),(0x5c8b94b55f059976150a558,25,29),(0xe1f5a69b2b06eca52cd7d84,25,36),(0x3b235fc5762607f422e008,25,38),(0x1798863a79a4765801ec4074,25,45),(0x610e91c74b448dbc88677f52,25,46),(0xa4e5d3f419a13fa14f203da,25,50),(0x51ad5da7f959068151524e3e,25,52),(0xbc2a6676eb9de8d6c03ea8a,26,45),(0x2fd58711de3ec4907090e3b0,27,50),(0x4e1edfcadd068b60333baf32,28,47),(0x1d7455c76b5e5a6fbc61f234,28,53),(0x35401b73b0cdbf2b712b7620,29,29),(0x1ae1847d1fa36429f675b468,29,31),(0x334dd9e133b5969d15fc0774,29,35),(0x202020ee29be74a06ee0930,29,43),(0xaeb0e343e06f75483effd106,29,50),(0x4e5ebab545c97428bbd3170e,29,53),(0x3c8da67bc40d7bbb8d3b6c08,31,36),(0x4072d8f9971ab834b3763e8,31,39),(0x45879eafb986175f6b54aa,31,41),(0x48226f91c7419411678654f8,31,45),(0x38cc4e8519ffc10d6aa7f5dc,31,46),(0x9826ec4d95f068714f4471a6,31,52),(0x570c714b6c1ffc6429fb640,32,34),(0x15e6aa9168e209ab64b9e76,32,39),(0x3a01aa8a20021273df6f1a06,32,47),(0x3fbf2480ba60d3a21b72efde,32,50),(0x2c8eb3e83b00d7ec038d0644,32,51),(0xb23510c27dac18726b45896,32,52),(0x1ebe182fe9f11715b1134f88,32,53),(0x305b90e6eadeb092264efff8,33,50),(0x16f55229ed7392955d8fde50,33,51),(0x3256f5759122cec0446b2da,35,41),(0x2832c4f4645887ea9ac3d33,37,43),(0x82c7bd523bdb32b0641f401,38,45),(0x454f12853e17235252e0896,38,53),(0x11b4cc11bd9f8e3548f8022,38,54),(0x93e6942f7f4fc0a51317e18,39,40),(0xcf3770284b0393dc954fdf,39,43),(0x2aa6dd4c2a599dc905d4cf2,39,45),(0x9c5e82a54e92661a98e4ca1,39,48),(0x4622883bd8ea5e12d63350e,39,55),(0x11e852dd195bf1ff39ac0d95,40,41),(0xecf8e3b4c3b9b622ff6dd0d3,40,51),(0x24994f5cc983a9581a578d7,42,45),(0x414adda9339b73dc19e8d5f,42,47),(0x10300c1b1114b7b094a79732,43,45),(0x19a4cb152c80f1cc98bf719,43,46),(0x1f41a52ec901a04590fb4cd8,43,47),(0xb86c4584f32c6aa35bd5d7c,43,51),(0x3df8b3aa9510e79f3df7351,43,52),(0x84acb2b3f02fa22aa3fd68d,43,54),(0x4513ce66d4996118d1a5f27a,44,53),(0x2a6507d6e0719ed2e3e3384c,45,53),(0x8252e25881751a8521b24ef,48,51),(0x1bd4c7d8230df451b297e6405,48,52),(0x1e67e4b0f84c24f2ea1ac77,48,54),(0x3f9929ff444cb5398d64019f,50,50),(0x46db0cb28c6f71e2a93082d1,51,54)]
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
theorem conclusion : AffineWireTree.Solves t13 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N13

namespace W113Vega13.C04.N14
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x4bc40,0x1110010000211,[.raw 2 0x15f7ff5 11 0x12f02012b192801261907]⟩,⟨2,0x633a4,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,4654,0x1101111200,[.raw 2 0x3f5d57f 11 0x12b192801261907012f02]⟩,⟨2,0x388af,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020136020904]⟩,⟨2,46974,0x10010201110,[.raw 2 0x3df7f57 32 0x132020a362335192f5f2d022a0a200e1d0e1c061b18194412160e060d01cd1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14.length) := [(3458,0,0),(7253,0,1),(5259,0,2),(7277,0,3),(7301,0,4),(6625,0,5),(7173,0,6),(5935,0,7),(6280,0,8),(5672,0,9),(5913,0,10),(5506,0,11),(6296,0,12),(0x1a39c4,0,50),(3348,1,1),(4734,1,2),(6800,1,3),(7632,1,4),(6512,1,5),(7184,1,6),(5538,1,7),(6471,1,8),(6457,1,9),(5992,1,10),(6499,1,11),(5809,1,12),(3328,2,2),(4563,2,3),(6263,2,4),(6035,2,5),(7112,2,6),(6547,2,7),(7913,2,8),(7614,2,9),(6353,2,10),(8146,2,11),(6323,2,12),(3380,3,3),(8015,3,4),(6552,3,5),(7100,3,6),(5464,3,7),(6681,3,8),(6068,3,9),(5775,3,10),(5966,3,11),(6028,3,12),(3251,4,4),(6803,4,5),(6274,4,6),(6147,4,7),(5309,4,8),(5257,4,9),(6058,4,10),(5329,4,11),(6606,4,12),(3220,5,5),(6407,5,6),(6345,5,7),(6468,5,8),(6172,5,9),(6320,5,10),(6013,5,11),(6511,5,12),(2364,6,6),(6741,6,7),(5184,6,8),(6047,6,9),(7217,6,10),(5282,6,11),(6436,6,12),(0xd28c4,6,47),(3020,7,7),(7129,7,8),(7360,7,9),(6415,7,10),(8058,7,11),(6000,7,12),(75579,7,39),(0x1bc433,7,52),(2859,8,8),(6236,8,9),(6935,8,10),(6142,8,11),(6944,8,12),(3399,9,9),(7111,9,10),(6300,9,11),(6575,9,12),(3172,10,10),(7363,10,11),(6162,10,12),(76560,10,43),(2543,11,11),(7211,11,12),(3233,12,12),(127,12,43),(92488,13,24),(0x1fc74,13,29),(65960,13,31),(47746,13,32),(0xc65f7,13,40),(20636,13,43),(0x4064c,13,45),(0x6623e,13,48),(96868,13,52),(57153,13,53),(16441,14,29),(34920,14,45),(0x449c6,14,47),(0xcc923,14,50),(0x2ee1d,18,50),(0x1a0ff,23,50),(0x1f57e,25,25),(0x36b7b,25,34),(0x2fea0,25,45),(65817,25,46),(0xd86a9,25,52),(0x24981,25,53),(0x61d03,28,54),(33850,29,29),(0x7441f,29,31),(73429,29,32),(0x1a5174,29,35),(0x42dbb,29,40),(29778,29,43),(0xfb7c6,29,53),(7009,29,54),(10102,31,39),(0x31fba,31,47),(38956,31,50),(8341,32,39),(0x30aca,32,46),(0x34d65,32,47),(0x1029cc,32,50),(28230,34,43),(0x8df37,34,54),(15823,35,43),(0x2f305,35,46),(0x6b12b,35,50),(0x6ab0f,35,54),(9074,37,43),(0xa8db3,37,54),(26446,38,50),(96286,39,40),(7659,39,43),(0x1e3c2,39,48),(7380,39,53),(0x2e4b52,40,46),(0x24921d,40,47),(0x10fd07,40,50),(0x1de4a5,40,51),(0xafd17,40,54),(74323,43,45),(74693,43,47),(55750,43,51),(71464,43,52),(0x56124,45,47),(0x3d5fb,45,48),(0x44057,45,49),(0x4e18b,45,50),(0x10ad98,45,52),(0x18cc45,45,53),(0x19ca7,47,52),(0x53c98,49,53),(0x14b701,49,54),(0x25cae3,50,53),(0x13c5f8,50,54),(0x12449a,52,52),(0x1d8aa5,52,53),(0xd55c4,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(4695,![3,3,-4,4,3,1,2,-2,-2,-3,-2,-2,0]),(177,![32,27,-39,40,26,12,16,-22,-16,-27,-22,-22,-1]),(2438,![9,24,-15,-7,3,-13,3,5,-17,32,33,-7,-40]),(3286,![5,23,36,23,-24,0,-37,26,-34,-19,17,-40,16]),(2460,![26,-3,8,15,-8,11,-24,-26,-22,9,2,40,-15]),(224,![6,16,-12,38,-13,16,40,-11,-8,-26,-36,5,14])]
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
theorem conclusion : AffineWireTree.Solves t14 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N14

namespace W113Vega13.C04.N17
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1eed9efefb20e7023584,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x9f401fc5f74c4800e60e,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12f020136020604]⟩,⟨2,0x9efddd899c4ffc6e7b24,0x1001200111000,[.raw 2 0x1f7f57f 17 0x13602052f0a240220021f041b02190f0d]⟩,⟨2,0x1475618e7909e8f1e304,0x2001100111000,[.raw 2 0x3f5f57f 21 0x13602053505330a2f0220021f0219040e0a071411]⟩,⟨2,0x355103f44f6dfb4d745c,0x2001110111000,[.raw 2 0x3f5757f 8 0x12e020135020b04]⟩,⟨2,0x33fb24f8229dd48d3f34,0x110211000111,[.raw 2 0x35f5fd5 17 0x52f0a240220021f041b02190f0d013602]⟩,⟨2,0x7701ba7687c2baaba1e,0x2110001000111,[.raw 2 0x35fdfd5 8 0x135020b04012e02]⟩,⟨2,0x19ba7e01bbef471b544,0x2010001000111,[.raw 2 0x3dfdfd5 8 0x13502012e020b04]⟩,⟨2,0x3e9252a93f8fbd70e50,0x1100010121100,[.raw 2 0x17f775f 17 0x13702070405350532061d021802170a0b]⟩,⟨2,0x54eef5c163b5386fcb8c,0x1100000121100,[.raw 2 0x17ff75f 17 0x1370205350532061d0218021714070a0d]⟩,⟨2,0x41fbb87ed4d0dd8ed27e,0x1110010200110,[.raw 2 0x15f7fd7 17 0x19371932192f012b01291925320d012802]⟩,⟨2,0x3324a77214084c7cd77c,0x1100000111200,[.raw 2 0x17ff57f 17 0x1370205350532021d041b021802170a0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17.length) := [(0x261249818e7eb5e936d8,11,29),(0xc3589516ae08ce99c08,11,32),(0xe87a8aa74a0344ccc3c,13,13),(0x180ff91e417672cfc524,13,16),(0x124e84cab4eaa83910b4,13,22),(0x5f6dc90ca1acd1899730,13,26),(0x27395fb6c515ed03fa90,13,33),(0x5f90d3299ec05168eaa,13,43),(0x3e615d0fdd1005b7c290,13,47),(0x26a727c9341c3abc6fda,13,52),(0x934454f9291484492dba,13,55),(0x140571343cca32e98917a,15,50),(0xbd632850dfb52d375abc,15,55),(0x2b9e6a3602a7e67f2c04,16,29),(0x33960a844a5a302ab962,16,45),(0x2a0449afd21e08883f54,16,55),(0x200ae647a1cf41f74a1c,19,29),(0x5f5abddecfdb7bbbc7cc,19,55),(0x1f29c1ddc2971d4f1e10,20,25),(0x73172d391aaf44f76d46,21,50),(0x18fd693bcc66d471a18e,22,50),(0x3d3aec4ba6f0a5350dee,22,55),(0xd107418d0779b07f0a5c,23,25),(0x14fe909817ae43430a0b8,23,36),(0x303bfaa55a7509ba1ed8,23,46),(0x4708f6e9897924ae43e8,23,50),(0x84dfc82476465709a82,23,51),(0x19c4d6a2683c5956d2770,23,54),(0x128a8821d26d2219e69c6,24,54),(0x648a57b92dcbe80e7c20,25,31),(0x2a665335689300bc56,25,38),(0x272b701de80661cb91e,25,39),(0x3e2e9df4906b399f5040,25,45),(0x1226d87aab108e8277c9c,25,53),(0x5b9f407071d0fa60140c,25,54),(0x12ab563c7558bd2378786,26,50),(0x3f7fc9d79509cad27e6c,27,29),(0x13b7b29e2504dcb0ef2b8,27,50),(0x11ffa9518e2641d3010e2,28,47),(0x109e5a6e76ee630f2130,29,29),(0x86bf29f85a5a5aaee314,29,31),(0x1d94f34dfc6dbc2876e2,29,41),(0x1340c8e5a5c482a057a,29,43),(0x3bf0db20957dfdd37820,29,47),(0xe0cf32dfa5c09e956326,29,55),(0x2ed0c3e532657cef8a00,31,31),(0x47a4b4a1046cc3511cdb4,31,36),(0x1a208de64647fd07ee1f6,31,50),(0xc3d2a107778dd16bb0,31,53),(0xb839696ef99daaca4138,33,50),(0x14d773904be1b100cfb7e,33,55),(0x540e019abba6502b9bc4,34,45),(0x10ebc1266c848e17ed65,37,43),(0x109880787330ec939c,38,43),(0xb029c2bc171d17aef4d,38,55),(0xd877e9c84e82da8de3,39,43),(0xb4e742334a1f1f26bd9,39,45),(0x1b1d9fac41a3b5236846,39,48),(0xe5188c0943c068f764d,39,53),(0x2b53a962d8681600cc8ee,40,51),(0x15e76391528e69dc3467,41,48),(0x35ddb45e601ba0df89ea,41,50),(0x851766cd3f37aa08b82,42,50),(0x948c3d7f3a37703e2d7,42,55),(0xc21b19b03626969138,43,43),(0x268f7ff6f9c55aa66da,43,45),(0x49ca8eb73ccfc27cc1c,43,51),(0x74221e237c66a0b4761,43,53),(0x1ba0ad120a4e700b40c0,43,54),(0x3b250d77b7100e16eeae,43,55),(0x226050a913dddebedd4c7,45,46),(0x282d9d1a44f0d70c38290,46,53),(0xe083f7ef6c606b36233b,47,47),(0x13dc65834d25ec46f16ac,47,49),(0x1f1a1438fb5e5f2dcd6b,47,50),(0x110ef41b12d9f54df0f8d,50,52),(0x2a896a0605b2015028cad,51,52),(0x920e432fbc0f8d83f191,51,53),(0x8a4c503c1c60e55d52c6,52,52),(0x803e3302629702410f42,54,54)]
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
theorem conclusion : AffineWireTree.Solves t17 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N17

namespace W113Vega13.C04.N18
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0xf5b66a3,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12f020136020604]⟩,⟨2,0x6c514cb,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x69e3895,0x110211000111,[.raw 2 0x35f5fd5 17 0x52f0a240220021f041b02190f0d013602]⟩,⟨2,0x6355f9,0x2110011000111,[.raw 2 0x35f5fd5 21 0x53505330a2f0220021f0219040e0a071411013602]⟩,⟨2,0x13124881,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020137020b04]⟩,⟨2,0xb667783,0x1001200111000,[.raw 2 0x1f7f57f 17 0x13602052f0a240220021f041b02190f0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18.length) := [(0x875c5,0,0),(0x10e0ba,0,1),(0x10d988,0,2),(0x10e6ed,0,3),(0x10e10e,0,4),(0x10e550,0,5),(0x10e4d6,0,6),(0x10df48,0,7),(0x10ddc8,0,8),(0x10e335,0,9),(0x10e2f7,0,10),(0x246f3763f,0,11),(0x10e200,0,12),(0x5994b0e,0,13),(0x14bbba55a,0,50),(0x87243,1,1),(0x10e194,1,2),(0x10e121,1,3),(0x10e0b4,1,4),(0x10e360,1,5),(0x10e328,1,6),(0x10e34c,1,7),(0x10e0a2,1,8),(0x10e221,1,9),(0x10e2eb,1,10),(0x10e025,1,11),(0x10e010,1,12),(0x876be,2,2),(0x10e106,2,3),(0x10dea1,2,4),(0x10e019,2,5),(0x10e13e,2,6),(0x10dfbe,2,7),(0x10dfff,2,8),(0x10e177,2,9),(0x10dec4,2,10),(0x10e1d4,2,11),(0x10e35a,2,12),(0x874a2,3,3),(0x10dfb4,3,4),(0x10e0e9,3,5),(0x10e015,3,6),(0x10d9c0,3,7),(0x10e0ba,3,8),(0x10e060,3,9),(0x10e279,3,10),(0x10e39c,3,11),(0x10e408,3,12),(0x3397501,3,29),(0x871cb,4,4),(0x10e142,4,5),(0x10e0c4,4,6),(0x10e408,4,7),(0x10e419,4,8),(0x10e165,4,9),(0x10e270,4,10),(0x10e1d1,4,11),(0x10e0e4,4,12),(0x1aff304c,4,13),(0x19899373,4,51),(0x9832e267,4,55),(0x87182,5,5),(0x10e382,5,6),(0x10e20d,5,7),(0x10de4a,5,8),(0x10e255,5,9),(0x10e088,5,10),(0x10dfb6,5,11),(0x10e064,5,12),(0x87252,6,6),(0x10e2c0,6,7),(0x10dce8,6,8),(0x10e2ff,6,9),(0x10df99,6,10),(0x10df3c,6,11),(0x10e062,6,12),(0x87486,7,7),(0x10e221,7,8),(0x10e279,7,9),(0x10e0b8,7,10),(0x10df27,7,11),(0x10de51,7,12),(0xbae2463,7,29),(0x8f7e2b4a,7,50),(0x87473,8,8),(0x10df59,8,9),(0x10e418,8,10),(0x10e435,8,11),(0x10e1b2,8,12),(0x8711d,9,9),(0x10e04c,9,10),(0x10e061,9,11),(0x10e0dd,9,12),(0x871b6,10,10),(0x10e263,10,11),(0x10e10f,10,12),(0x1047de71c,11,11),(0x10e300,11,12),(0x1981f198,11,14),(0x16a47703,11,27),(0xe7f2b8a7,11,29),(0x669fa20b,11,31),(0x2f69a8c5,11,32),(0x1f616cb7a,11,35),(0x5086621a,11,40),(0xa26cc2e2,11,45),(0x783ba30f,11,53),(0x871a7,12,12),(0x546c85b,13,26),(0x32c35c3,13,34),(0x746ceb2,13,35),(0x126cacef,13,40),(0x10f4f4,13,43),(0x6f643ca,13,45),(0x16207e0f,13,50),(0x11c4dd,14,43),(0x318fce9,25,31),(0x39a4acc,25,32),(0x50ef4f7,25,33),(0x60581f2,25,40),(0x9fa14ad,25,48),(0x14b9d42f,25,52),(0x6c04738,25,53),(0x3321bf7,26,47),(0x35c05fc,26,55),(0x31f75d5b,27,50),(0x141b88c4,29,50),(0x6dc2ba9,29,52),(0x27001fbc,31,36),(0x237ef66d,31,50),(0x15a9ee43,31,54),(0xa75fc9d,32,47),(0x37361b4a,32,50),(0xb3dcaa3,33,47),(0x2452d362,34,55),(0x21cb7ad,35,39),(0x1b3610b,35,43),(0xa51d40d8,35,47),(0x4f81eb84,35,50),(0x60e434ea,35,51),(0x16ea775d2,35,54),(0x222aa724,36,55),(0xd2fe3,38,43),(0x28fb5d,39,43),(49479,39,45),(0x2eb345e,39,48),(0x662b3ec1,40,51),(0x1ee41fed,40,54),(0x630f45bd,40,55),(0x921d3,43,43),(0x6171e0,43,45),(0xf369f0,43,47),(0x19ac6e3,43,50),(0x32b5572,43,51),(0x7089c6,43,53),(0x4478dee,43,54),(0xc1c4942,45,47),(0x290fda25,45,51),(0x30b30ba5,45,54),(0x23f78c49,45,55),(0x13d22949,47,47),(0x7bd69020,47,48),(0x3a7824c9,47,50),(0x40d64153,48,50),(0x4a27af23,48,51),(0xc152caf5,48,54),(0x3d99245d,51,51),(0x70f6a2bb,51,52),(0x1b5bbfea,51,54),(0x1db1c986,52,52),(0x760f943,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x10bf0e,![18,23,-40,5,10,-1,-13,2,22,-10,24,0,-14]),(0x27beb,![40,5,-2,40,-17,9,8,-38,-27,1,-1,0,9]),(0x16ea19,![24,25,-15,-31,-1,25,33,34,-40,16,-13,-31,-23])]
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
theorem conclusion : AffineWireTree.Solves t18 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N18

namespace W113Vega13.C04.N19
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t19
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t19.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 2 → CachedRows.Data := ![⟨2,0x84d82,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x6f4be,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020136020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t19.length) := [(2260,0,0),(5863,0,1),(6126,0,2),(5086,0,3),(4867,0,4),(5229,0,5),(4881,0,6),(4925,0,7),(5116,0,8),(5266,0,9),(5160,0,10),(5525,0,11),(5229,0,12),(2986,1,1),(5359,1,2),(6193,1,3),(6496,1,4),(4638,1,5),(4132,1,6),(3726,1,7),(4743,1,8),(5505,1,9),(4445,1,10),(5866,1,11),(5832,1,12),(2500,2,2),(5678,2,3),(6053,2,4),(4959,2,5),(4903,2,6),(4661,2,7),(5021,2,8),(5427,2,9),(4770,2,10),(5259,2,11),(5345,2,12),(2953,3,3),(5245,3,4),(4965,3,5),(4645,3,6),(4389,3,7),(4959,3,8),(5679,3,9),(4842,3,10),(5791,3,11),(5751,3,12),(0x850d6,3,18),(86524,3,25),(0x160810,3,34),(39547,3,39),(0xf1309,3,46),(0x15234e,3,50),(0x1908ba,3,51),(0x3bb94,3,52),(2084,4,4),(5298,4,5),(5276,4,6),(4964,4,7),(4958,4,8),(5672,4,9),(4793,4,10),(5196,4,11),(5156,4,12),(0x434f1,4,36),(0x88ede,4,52),(2730,5,5),(5710,5,6),(5943,5,7),(5565,5,8),(4912,5,9),(5735,5,10),(5017,5,11),(5129,5,12),(2890,6,6),(6137,6,7),(5716,6,8),(4881,6,9),(5951,6,10),(5143,6,11),(5021,6,12),(0x2e55d,6,46),(3269,7,7),(5879,7,8),(5037,7,9),(6097,7,10),(5028,7,11),(4802,7,12),(18281,7,43),(2763,8,8),(5253,8,9),(5636,8,10),(5125,8,11),(5099,8,12),(2521,9,9),(5370,9,10),(5445,9,11),(5595,9,12),(0x2c9df,9,51),(2861,10,10),(5083,10,11),(5029,10,12),(2652,11,11),(5584,11,12),(0x139692,11,18),(0x337f40,11,29),(0x1e344d,11,34),(52750,11,39),(0x508a3b,11,45),(0x156e48,11,53),(2807,12,12),(0x38f51,13,34),(67347,13,36),(28732,13,43),(10151,15,43),(0x4c1ac,16,50),(19100,17,50),(0x6abe6,18,50),(0x1fb35,19,50),(0x72d5b,20,46),(0x54027,23,46),(0x13f328,24,50),(0x82727,25,40),(34500,25,44),(0x87a3f,25,46),(0x21dcc,25,51),(0x24128,25,52),(0x50089,25,53),(16935,26,51),(41196,27,29),(13894,27,50),(0x90699,28,50),(24974,29,29),(0x1ece6,29,31),(0x2012f,29,34),(0x615b8,29,36),(8846,29,39),(0x191326,29,40),(0x2818c,29,45),(0xb6032,29,46),(0x11099e,29,50),(0x2a122,30,50),(0x2f3a8,31,35),(36604,33,50),(0x1b84c6,34,50),(0x45051,34,51),(0x3ecb8a,34,54),(23092,36,43),(0xe7e96,36,48),(0xb27f6,36,54),(5281,37,43),(192,38,43),(38379,39,40),(3405,39,43),(50506,39,48),(0x326bc,39,54),(0x195285,40,46),(0x35249b,40,47),(0x9d580,40,50),(0x247b73,40,51),(67312,43,45),(65659,43,47),(24735,43,51),(53526,43,52),(24847,43,53),(0x1aaad3,44,46),(0x59c76,46,46),(0xd0f7b,46,48),(0x13c368,46,53),(0x1d859c,47,48),(0x13c745,48,51),(0x5a33d,48,52),(0x2e586,49,51),(0x2d359d,52,54),(0x544c1,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1520,![0,8,-5,0,-40,14,14,1,-2,37,-12,3,-5]),(464,![4,-39,-19,-24,-6,15,29,40,15,-12,21,-19,-17]),(3003,![11,-1,7,8,-28,-5,-6,7,3,40,1,4,-7]),(82168,![1,1,-1,4,0,1,1,-2,-2,0,-1,0,1]),(776,![40,-8,-25,0,-6,-2,33,37,6,-12,9,-37,-11]),(0x2acab,![0,1,0,-2,0,1,0,0,-4,2,-1,-2,2])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t19 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N19

namespace W113Vega13.C04.N23
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t23
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t23.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x283ff02833b0158c4ff6e,0x1001200111000,[.raw 2 0x1f7f57f 17 0x13702052f0a240220021f041b02190f0d]⟩,⟨2,0x206fc4225cda60e50230c,0x1210010000111,[.raw 2 0x1df7fd5 8 0x12f020134020304]⟩,⟨2,0x17240dff73bb41f68f28c,0x2001100111000,[.raw 2 0x3f5f57f 8 0x13702012f020604]⟩,⟨2,0x286d45073ba2c83b3638,0x110211000111,[.raw 2 0x35f5fd5 17 0x52f0a240220021f041b02190f0d013702]⟩,⟨2,0x3cd30d8aed907c6ac6ea,0x1000100110200,[.raw 2 0x1fdf5ff 21 0x12d020536053505340532041f021d040e0a030a11]⟩,⟨2,0x2d66c8c5eaff8d3892946,0x1000100120100,[.raw 2 0x1fdf7df 21 0x12d020536053505340532041f021d040d0a030a11]⟩,⟨2,0x12dcaf1233350ef02011c,0x1001010121001,[.raw 2 0x1f7777d 23 0x135020d2b0129072602ac240a213c203c1d3c0d02c511]⟩,⟨2,0x757ecb06635da0ff0dbc,0x1110010000121,[.raw 2 0x15f7fdd 34 0x12f0201e137643419337d32062b4b280127321f1e1d1e191e0d019606640301e11b]⟩,⟨2,0x32d907a2530de502e94,0x1101111200,[.raw 2 0x3f5d57f 11 0x12b192801261907012f02]⟩,⟨2,0x45652558bb6f3e4ff484,0x1012010001111,[.raw 2 0x1df7f55 8 0x131020304013402]⟩,⟨2,0x8cd954617ae89ff91824,0x110101020110,[.raw 2 0x35ddfd7 23 0xd2b0129072602ac240a213c203c1d3c0d02c511013502]⟩,⟨2,0x3d09633b092ab6000a5e,0x101101210000,[.raw 2 0x375ddff 14 0x13402013301320131012f01280a]⟩,⟨2,0x32d907a2530de502e94,0x2100101111000,[.raw 2 0x37dd57f 6 0x13302013102]⟩,⟨2,0x15ec4595af21ba5388746,0x1010010201110,[.raw 2 0x1df7f57 14 0x13301320131060134012f012806]⟩,⟨2,0x2fbaf804c76dc1ae6cde,0x101101210001,[.raw 2 0x375ddfd 14 0x134012f01280601330132013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t23.length) := [(0x24a3278e0085772733cc4,13,13),(0x3b475be373c6b83f8d38,13,16),(0xd8c0e3d248755be89694,13,18),(0x1885b7b73534aea56778,13,19),(0x2bebdbd42e1e384fa94c,13,21),(0x3bc9983bc458764fb7334,13,22),(0xd137f71bd5446fc7e0fc,13,25),(0x18a96bba31b65948afd4,13,39),(0x1952178db7d9498963aa,13,43),(0x47b1f5c389d8b36864092,13,51),(0x2474029071f31bcc4e5c,14,14),(0x57f515d0ad75d84022,14,39),(0x293f760ba6c7ddd4e014,14,43),(0x67462ef8bc3746057ee0,14,47),(0x373e9769de3fcf30c258,15,32),(0x4be9da490c6d96072b0,16,25),(0x5159d708e415664e3988,16,32),(0x1fc7a4c573e8af21d1c8,17,47),(0xfd1bfd2c0799ef6616d2,17,51),(0x24a048a4ea98567a60648,18,51),(0x36e41f960d870d4506b0,18,53),(0x59a636c3b5206f0a8518,18,54),(0x28983b7a8cd3b193e961c,19,45),(0xbf5dfc423c92f368620c,20,45),(0x696047503dfb6563ee01c,20,50),(0x50f0480cdedbb9ddf298,21,24),(0x1a89a528728ab1bb3288,21,43),(0x876417a59fcf7258aacc,21,50),(0xa72bbc6b13b8217a7c94,22,47),(0x13e4ca01d80a8083ce504,22,53),(0xb19be98db289600cfd8,23,25),(0x540accffb7e3e258fe90,24,28),(0x33742e895f8b3b0ebf2,24,42),(0x12e9628a6648823f2770,25,39),(0xa72bbc6b13b8217a7c94,25,55),(0x73f159db609e4f57da3aa,26,45),(0x104dece8e803bce7c8dde,26,51),(0xcf2cf0a7ce886664d924,27,29),(0x51d03baa172294620bb84,27,45),(0x29240ca1f01172f7774ea,27,50),(0x98c4547b8e5da710836,28,38),(0x3a706e72b164c9dec548c,28,52),(0x29822d7ab0b54f8c17e18,29,29),(0x12616c1c52dd9718ce320,29,32),(0x20f50456c8dce2410890,29,38),(0x161f405cd4a3a76d4498,29,41),(0x4624eab2867f55229ca6,29,43),(0x4e959268935cc29ea1ba,29,45),(0x3751c0e2f8cc29c14c6bc,29,52),(0x2adfadb14e1ca1fff731c,31,31),(0x7f39f49b249e5e3d5e68,31,41),(0x30ba2bc9b5a528c567ac4,31,50),(0x28acb42d1dc6cd90e1296,33,45),(0xb5d07c98c1a307ca619fe,33,50),(0x5b77de9afac1589aaef1e,33,51),(0x1acf6a143d51e4f3e612,35,38),(0xf5910f77e7c50acc8330,35,39),(0x90dd65aa0a5dbbabbe08,35,43),(0xce0749b5361902c68b0,37,38),(0x328ec7a9193026132dcd,37,43),(0x20da678e84d588309eb,38,42),(0x9c07ffb26bc499be0a26,38,45),(0x177dcca086b70bc39fba,38,47),(0x5e875ed61f52803e90c9,38,50),(0x3fc104e1afa187150a26,38,55),(0x3d5a6700c682e5f8e9b,39,43),(0x36c2f6990989f411b177,39,45),(0x4830200079a77217ad,39,53),(0x7a5818dabe5cca7ab0ce,39,54),(0x43ab09df4cce723650a,41,45),(0xbcc54c8db15eabb6ae55,41,50),(0x12fc7a2361f6e88c1d5b3,41,53),(0xb12acfeac0bc4866174e,42,52),(0x84221ac4583e2031271b,43,45),(0x7d92cd5f683f849f7450,43,47),(0x49edb997d227effbc878,43,51),(0x8609de5ee53b0f70aeb1,43,55)]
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
theorem conclusion : AffineWireTree.Solves t23 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N23

namespace W113Vega13.C04.N24
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t24.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2d9c9107e550b8246782,0x1210010000111,[.raw 2 0x1df7fd5 8 0x12f020134020304]⟩,⟨2,0x147b83e00cdfd6d6a1bc,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x251c75d629bcfd208c0,0x1101111200,[.raw 2 0x3f5d57f 11 0x12b192801261907012f02]⟩,⟨2,0x78cac3f529f7dfc0,0x1210010001111,[.raw 2 0x1df7f55 8 0x12f020304013402]⟩,⟨2,0xa8fdccd1d9a238cc552,0x1001010121001,[.raw 2 0x1f7777d 23 0x135020d2b0129072602ac240a213c203c1d3c0d02c511]⟩,⟨2,0x3b6ef7906209131b014c,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c0205370535053405320530021f041d040d0f11]⟩,⟨2,0x60d316c82ba569adc8,0x110101020110,[.raw 2 0x35ddfd7 23 0xd2b0129072602ac240a213c203c1d3c0d02c511013502]⟩,⟨2,0x4e3d814f69b7929caee,0x1012010000111,[.raw 2 0x1df7fd5 8 0x131020134020304]⟩,⟨2,0x41d81c35ddaa3111b0a,0x1012010001111,[.raw 2 0x1df7f55 8 0x131020304013402]⟩,⟨2,0x18ea64c8eddae9d4778a,0x1010010201110,[.raw 2 0x1df7f57 14 0x13301320131060134012f012806]⟩,⟨2,0x9198b2ef80b88f31dcc,0x100101110200,[.raw 2 0x37dd5ff 29 0x41370f361435503414333c2d012b0a200e1f0218021269170131020304]⟩,⟨2,0xce4ace7bcd99e4decba,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802012f02]⟩,⟨2,0x9a5ee230f969cdaf63a,0x101101210001,[.raw 2 0x375ddfd 14 0x134012f01280601330132013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t24.length) := [(0x2c9bdc89fc471d167af8,3,15),(0x8eaf9acf19424b8b91ac,3,29),(0x51e5cfe8b274eb20f320,3,33),(0x6ea700cbdcda1f69826,3,38),(0x5eddc73bc353eef46b0,10,31),(0x251c75d629bcfd208c0,10,43),(0x202c56dedfe3ff2a3434,13,13),(0x5c6a8d9d11d5e712140,13,23),(0x28288a5deba222fd9b0,13,25),(0xf309e7daea745db54e70,13,36),(0x84e6ac4f6a64725c8912,13,49),(0x1b9e095c294d377712e0,13,51),(0x3f19099afffcdb8b168e,13,53),(0x3c64ed6d17888d7ac2bc,15,44),(0x154daa33f13be323f298,15,50),(0x18b9e06358474e5362fa,16,53),(0xd0bef02d1b152ca72a6,18,51),(0x238a77d33e697427e150,18,52),(0xca5181f897a5a75aa70,20,31),(0x3aeb8e3623c48c8f6862,20,50),(0x3f363e0e7a834b3ec762,21,46),(0x55b05a7ac00deff12fe6,22,46),(0xc0c121cff338948ff0,23,39),(0x5ea0deadcaca97885c8,23,46),(0xee535823f4ee0bb2dc0,23,49),(0x27174339264caa56d024,23,51),(0x6e87d609f353f3b80914,24,36),(0x2ec270896aa4d1e9798,24,39),(0x2fd779d9259d6589003a,24,45),(0x320cf706975fd870d5a8,24,50),(0x4a38ebac5379fa41180,25,25),(0x688f9a7e1327cdb3e944,25,36),(0x18e2fd49205a7db1e894,26,36),(0x10964c00f54ba552ccc,26,50),(0x284bd33acd8129aad68e,27,45),(0x1f5eb625664da68006ca,27,50),(0x162cb5991838c1d80c4,28,46),(0x1741f0b5b0ba84a86648,29,29),(0x3381e4f810c1fce7668c,29,31),(0x2eb486057a5bf917e60,29,32),(0xb34ad10c6d09094bcc,29,43),(0x1addc6a7d047ea35ace6,29,46),(0xcc6ad23effdf1dd6e6fc,29,50),(0x10722bdc138ddcf1904ee,29,52),(0xbc16c6da5a9129f40360,31,36),(0x46132e53707dc6fe3a,31,39),(0x1ff843f6710055551e1e,31,45),(0x30f7b38094a99b19d68e,31,49),(0x1ab2be3dc30712984bc6,31,51),(0x3f96c43fbe9b9a737c,32,54),(0x48477b11f1f0ca13fbf4,33,50),(0x194212ea2212d4072766,33,51),(0xfa4eda9f0f8eab9fe4,34,43),(0x3b4cd6af46252af1484,36,38),(0xa5816ecfcae03100b,38,39),(0x3f40321ed4ca692062e,38,44),(0x3d144c579503134cc9d,38,50),(0x3999856723ed524841,39,43),(0x4576642ec37a1ed0f8e,39,52),(0x84b193a5aed89120b56,39,54),(0x141e6cecdce33cca1bf0,39,55),(0x596a3541dd2a81455f29,40,46),(0x5046698ab83f3c31128,41,50),(0x300334c258e2c5e7fc9,41,53),(0x7c7e6e2a94ba6a0a508,43,45),(0x1d49ff01314087c38ce,43,47),(0x2814de765a3e40ddd816,43,49),(0x263986906933b42cde5,43,50),(0x2a49eef5f93ff010d68c,43,51),(0x6346257302ccfeac3a4,43,54),(0xb126ceeadcff5d9e2601,44,52),(0x3dfc80b591b454033edb,45,55),(0x25ec9e6dab96f471db3,47,53),(0x173a212462377ee69c00,49,55),(0xc5ff9e627b3dac806cdc,50,50),(0x5b5b040e4ea4454384,51,51),(0x4d7d1190f494d2e70f72,51,52),(0x4743bb2316c4b673be8c,51,53),(0x35b4b4ac7aa6a9585c0d,52,54)]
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
theorem conclusion : AffineWireTree.Solves t24 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N24

namespace W113Vega13.C04.N25
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t25
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t25.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x3144d630cd60d0,0x1210010000111,[.raw 2 0x1df7fd5 8 0x12f020134020304]⟩,⟨2,0x1a9fbe3457ac70,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x3a884a4970de0,0x1101111200,[.raw 2 0x3f5d57f 11 0x12b192801261907012f02]⟩,⟨2,0x1167085543553a,0x201101111000,[.raw 2 0x3f5d57f 8 0x134020304012f02]⟩,⟨2,0x1588843ee1c9c0,0x1010010201110,[.raw 2 0x1df7f57 14 0x13301320131060134012f012806]⟩,⟨2,0x34e0a7381fb770,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020136020904]⟩,⟨2,0x17673865e0a80,0x1001020111001,[.raw 2 0x1f7f57d 11 0x135021936012b01261907]⟩,⟨2,0x31d414894cd90,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802012f02]⟩,⟨2,0xbb1f1238026,0x201101110000,[.raw 2 0x3f5d5ff 8 0x13402012f020304]⟩,⟨2,0x34afe23b72430,0x101101210001,[.raw 2 0x375ddfd 14 0x134012f01280601330132013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t25.length) := [(0x4e67fa9ba53380,0,46),(0x157a82a98011c38,3,10),(0x1e900badfd7e94,3,15),(0x8b7872c078e4c,3,28),(0x1d653d3c1ee6d9c,3,29),(0x8a52bb2bd4ea4,3,38),(0x16a45058eafbc9a,3,45),(0x1b284d82b507cd8,3,47),(0x3490b58f7124a1a,3,53),(0x7c9a0d956135a0,6,13),(0xc75ce2889b890,6,39),(0x1ae4e5c598a87d0,6,46),(0x28228681657b75c,7,49),(0x561051ae92bc90,12,43),(0x160e1f9c1aafa4c,12,53),(0x181edd9a117a20,13,13),(0xbdf60166ab0,13,43),(0x690e7db2daca08,13,44),(0x2451cab8efc9e8,13,45),(0x3e1efe73737d7c,13,49),(0x14c1a67048b128,13,50),(0x9525de7ef5cb80,13,54),(0x24952e6de68ac0,15,50),(0x2298e33f052390,18,52),(0x2188f47794190,20,53),(0x14eed4370bcca0,22,53),(0x1bd1ec6abd88c0,23,49),(0x1452bd32da3260,23,51),(0x16ff8790bece80,23,54),(0x44925159636a9c,24,50),(0x2c85a85410140,25,25),(0x41beceecf890b0,26,50),(0x28ea5e9944392c,27,50),(0x2c3c357b877760,28,50),(0x1bd389348a0c80,28,52),(0x23e692d64200e0,29,29),(0x39e47b2ed96760,29,31),(0x8e78810d0040,29,43),(0xea93b07d0c0e84,29,50),(0xedf0f13ba13220,29,52),(0xa354661f7e1030,29,53),(0x1363dafb9947e0,30,50),(0x5ac99e3f54880,31,39),(0x37c175e0cf8308,31,50),(0x39239c2d453820,31,51),(0x63a6f304c5e2f0,31,54),(0x37686d71956d0,32,39),(0xcc0f438149b10,32,54),(0x1030726a0c81f0,33,54),(0x916dfc0e1005e0,34,52),(0x161e148d24ba0,35,39),(0x3b5ce0701570,35,43),(0xbd886ab5805140,35,46),(0xead960b138d570,36,54),(0xb216a1504050,37,43),(0x6f35e5ad2030,39,43),(0x64788e3be078,39,45),(0x53a7293f29730,39,52),(0xb4a2d13b5a848,39,53),(0x3559fe79897f68,40,46),(0x1d8331664c9888,40,53),(0x19f8a23109610,43,45),(0x1642d42a080a0,43,47),(0x1467ed26875e8,43,51),(0xa173f441367d0b,44,46),(0x54c4fa2804d490,44,47),(0x1bf282c8f2c9620,44,51),(0xbc90f5f67bddc1,44,54),(0xb20274954c5b35,45,46),(0x9bb26a84d32f1a,45,49),(0xbf80d32c1cb20f,45,54),(0xfc1591d60ce944,46,49),(0x618f73c0e3543e,46,50),(0x1c56444889e5a0,47,47),(0x413610a2d0c986,49,51),(0x29cef81d043cac,49,54),(0xc572371006396e,50,50),(0x51924d50f1a6e,50,53),(0x177d2473bc8a55a,51,53),(0x5b997f45b55568,52,52),(0xa68db3d2c85b30,53,53),(0x167f9d727c9ef58,53,54)]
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
theorem conclusion : AffineWireTree.Solves t25 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N25

namespace W113Vega13.C04.N27
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t27
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t27.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2cebc8ee8114c9d618,0x1210010000111,[.raw 2 0x1df7fd5 8 0x12f020134020304]⟩,⟨2,0x18ef2d4e36ae1111e8,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x2d1857c27bc11d8250,0x1210010001111,[.raw 2 0x1df7f55 8 0x12f020304013402]⟩,⟨2,0x570e445a0273453b24,0x110201000110,[.raw 2 0x35fdfd7 10 0x13502012f012e012806]⟩,⟨2,0xa0a385fcb9a16f794,0x1012010001111,[.raw 2 0x1df7f55 8 0x131020304013402]⟩,⟨2,0x16175da7d583cff504,0x1001010111200,[.raw 2 0x1f7757f 10 0x130020135012f012806]⟩,⟨2,0x3e542d563675c2f8,0x110101000210,[.raw 2 0x35ddff7 10 0x135020130012f012806]⟩,⟨2,0x13ea5b50b0ef002248,0x1001210111000,[.raw 2 0x1f7757f 10 0x12e020135012f012806]⟩,⟨2,0x6390a06de476a14214,0x110100201100,[.raw 2 0x35dff5f 26 0x13602030403290127022614210a1f1e1a66190a150a12029813]⟩,⟨2,0xc9fa34e1aea8d6150,0x1001010111201,[.raw 2 0x1f7757d 10 0x130012f012806013502]⟩,⟨2,0x1b480035c85e2c550,0x1010010201110,[.raw 2 0x1df7f57 14 0x13301320131060134012f012806]⟩,⟨2,0x28a7555d71a76c340,0x102101110000,[.raw 2 0x37dd5ff 8 0x134020131020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t27.length) := [(0xe8c1a2c5b87b52c488,3,13),(0x16e06c5c60dbf4df4d0,3,15),(0x129c0b2bc7972ffc198,3,27),(0x3a4f554915667b31c8,3,29),(0x205d355274e145b8bf0,3,33),(0x65fd645cd8defceba4,3,38),(0x8d0c4d9138b819a2bc,3,47),(0x28e97e56e67a5d61314,3,48),(0x20b43014aa6200c3ebc,3,52),(0x7563fc2ee063d8c29f4,7,49),(0x1b112ac085fe9d62028,11,54),(0x1da6ac7d963a0ee25a,12,43),(0x1955270f3df9b8fc28,13,14),(0x1bfc75e7218c5ee6d8,13,31),(0x355bf7b757ba85d9a8,13,32),(0x314af91aaabc56558,13,38),(0x7f6971312fa2eaea68,13,40),(0x91251897e2e841668,13,43),(0x847cb632ce75633ef8,13,48),(0x7ff755cea83052d68,13,49),(0x211b4b650b6af7b400,14,29),(0x14bb9fdcd0e5f306788,14,46),(0x221c2046c0b19b7aa0,14,51),(0xd85e14b49066b3c58,22,48),(0x5af0d216231f113ef8,23,25),(0x302e76d753333200f4,23,45),(0x12183aee76fbdc5a6c,23,51),(0x5010de62ab1980ccd8,24,49),(0x1c0f60dffa1a5deb40,25,45),(0x9e4517db12f30369fc,25,53),(0x49211f31c31105e94,27,50),(0xb212d71424bdb1ae30,28,54),(0x4671a7423cd4a75af0,29,29),(0xe50e683ab1bd3dd28,29,31),(0x2e037df137958b6b50,29,32),(0x92d50b321aad5a04c,29,43),(0x8feeec3cfe0fbebb84,29,48),(0x12fa3fae114647cc80,29,50),(0xc56099701b87ab3588,29,54),(0x9f886138c4691cea40,31,36),(0x3e7d5aff47a080a0f4,31,46),(0x366ca8ac854bebf00,31,47),(0xbc3d8307857d966b44,31,49),(0xa6154925875e585c04,31,50),(0x103a0ec15ddcc681eb4,31,51),(0x83c7b9d1dd38e10568,31,53),(0x75803794a1176983fc,31,54),(0xbbe41f7a81b98a60cc,32,46),(0x696994418fe62f534,32,50),(0xfa8c5c4e8e27e643c,32,54),(0x5d393976613269e2fc,33,54),(0x43ea2c12bf1bdbcb02,35,43),(0x11d23b6f0acf10bdf,38,43),(0x455faf1faa6c4fbf2,38,46),(0xa5d6f590bf2359b60,38,47),(0x85a1f57adcd1781f4,38,50),(0x222da0c8457d5d1ac6,38,54),(0xacc76450f293441d,39,43),(0x18dcff38f9c8c8c5662,40,46),(0xc994e0595d21b295be,40,50),(0x11b7ef440a88c9c5f,43,43),(0x664112d733191eb1c,43,44),(0xde4ce2d0cc12786cd,43,45),(0x4aba947562382d7b8,43,51),(0x8b5fbd92a7259a40e,43,53),(0xb7809364a3acb0db2,43,54),(0x49b14c4cdb1e978dc,44,45),(0x15083d393952440c248,44,47),(0xbb76059961c6d6b840,44,48),(0x21c05e47f4d31ddb1a6,45,46),(0x50ab3bec140a1b39b4,45,51),(0x168fab6cda452b8e126,46,48),(0x107231f01e5607063e0,47,47),(0x1551ee85862d62a3b24,47,49),(0xb84b92211772b72d20,47,53),(0x995e9220c1fc20210,48,49),(0x159d23348edf486b358,48,54),(0x296921c0467e047a0c,49,50),(0x892999c82fdc79c7b6,50,50),(0xc4823f4d36f3587c78,54,54)]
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
theorem conclusion : AffineWireTree.Solves t27 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N27

namespace W113Vega13.C04.N29
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t29
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t29.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x74bfb,0x1210010000111,[.raw 2 0x1df7fd5 8 0x12f020134020304]⟩,⟨2,0x276bd,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,41060,0x1100010000211,[.raw 2 0x17f7ff5 13 0x13702012b19280126320a1909]⟩,⟨2,0x18777,0x1100010000112,[.raw 2 0x17f7fd7 8 0x137020128020a04]⟩,⟨2,0x1df12,0x1010010201110,[.raw 2 0x1df7f57 23 0x13301320131060a370a34052d0528061c021b0219140f]⟩,⟨2,96411,0x1010010101120,[.raw 2 0x1df775f 32 0x13301320131065a372d3664342d2e042b2328161f501d041a0417161201f517]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t29.length) := [(32863,0,0),(63856,0,1),(64440,0,2),(65626,0,3),(64204,0,4),(64472,0,5),(63871,0,6),(65090,0,7),(65888,0,8),(64815,0,9),(65473,0,10),(65579,0,11),(64349,0,12),(32393,1,1),(64733,1,2),(64269,1,3),(65352,1,4),(65109,1,5),(65633,1,6),(64645,1,7),(64226,1,8),(64869,1,9),(64425,1,10),(64389,1,11),(65270,1,12),(32452,2,2),(64709,2,3),(64897,2,4),(64864,2,5),(64955,2,6),(64751,2,7),(64647,2,8),(64837,2,9),(64684,2,10),(64650,2,11),(64877,2,12),(0x2d9802,2,53),(32744,3,3),(64127,3,4),(64467,3,5),(63845,3,6),(0x1cdb4c,3,7),(65599,3,8),(64797,3,9),(65352,3,10),(65366,3,11),(64332,3,12),(0x44822,3,24),(0x3d25bd,3,52),(32605,4,4),(64997,4,5),(65361,4,6),(64484,4,7),(64057,4,8),(64667,4,9),(64229,4,10),(64237,4,11),(65053,4,12),(32454,5,5),(65069,5,6),(64668,5,7),(64314,5,8),(64711,5,9),(64456,5,10),(64428,5,11),(64952,5,12),(32871,6,6),(64457,6,7),(63671,6,8),(64692,6,9),(64068,6,10),(64000,6,11),(65256,6,12),(0x10aa52,6,46),(32423,7,7),(65067,7,8),(64768,7,9),(64946,7,10),(64978,7,11),(64561,7,12),(0x10645e,7,13),(0x95505,7,44),(0x552850,7,49),(0xbe06e,7,51),(32892,8,8),(64772,8,9),(65473,8,10),(65505,8,11),(64165,8,12),(32381,9,9),(64794,9,10),(64806,9,11),(64701,9,12),(32634,10,10),(65298,10,11),(64349,10,12),(32666,11,11),(64329,11,12),(32488,12,12),(0x6a5c4,12,50),(0x6ea487,12,54),(0x815dda,12,55),(61582,13,24),(0x66aea,13,29),(0x29079,13,31),(32984,13,38),(0x130c4e,13,40),(0xa294f,13,45),(0xdd900,13,50),(0xa6d80,13,55),(0x29452,14,53),(0xd731f,15,50),(0x76ac0,15,53),(0x2fd99,15,55),(0x24205,16,50),(0x2e74b,16,55),(0x42136,17,53),(0x425e1,20,50),(0x38403,20,53),(0x1ffa2,21,50),(0x24099,23,29),(0x39f49,23,49),(0xe9344,23,50),(0x21221,23,51),(0x7f8c2,23,55),(0x48951,24,49),(0x7b11a,24,51),(0x4b473,24,53),(26582,25,45),(93423,25,49),(0x39e93,25,53),(0x3f28a,26,50),(9656,26,53),(51247,29,29),(0x6d389,29,36),(0x40ec8,30,49),(0x5b44f,31,46),(94774,31,50),(0xb3aaf,32,46),(0x63adb,33,50),(0x43a8b,33,53),(38809,35,38),(78796,35,43),(0x7facd,35,52),(0x999c9,37,45),(1429,38,43),(28897,38,45),(13323,38,48),(6478,38,53),(14070,39,45),(16382,39,49),(0x320946,40,46),(0x2e2890,40,51),(6463,41,49),(17904,41,55),(63942,43,53),(0x6e83b,45,45),(0x281ee3,45,46),(0x628eb,45,49),(0x3b634,45,53),(0x73587,45,54),(0x2333b0,45,55),(0x2e9cfa,46,49),(0xb3a9c,46,54),(97364,46,55),(0x61dea,47,50),(0xb1a6b,47,54),(0x1614ec,49,54),(0xc4a68,50,54),(34704,51,55),(0x23059,53,54),(0xcf792,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1d282,![2,-1,-2,0,-2,0,4,4,2,-4,1,-3,2]),(52656,![2,1,-2,-4,-4,4,-1,-2,1,1,-2,-1,-2]),(405,![37,-27,-6,33,-25,-14,-38,12,40,2,27,29,-20])]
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
theorem conclusion : AffineWireTree.Solves t29 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N29

namespace W113Vega13.C04.N31
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t31
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t31.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x337f0,0x1210010000111,[.raw 2 0x1df7fd5 8 0x12f020134020304]⟩,⟨2,0x673d5,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x3350d,0x1010010201110,[.raw 2 0x1df7f57 14 0x13301320131060134012f012806]⟩,⟨2,1990,0x110201000110,[.raw 2 0x35fdfd7 10 0x13502012f012e012806]⟩,⟨2,79241,0x1001010111201,[.raw 2 0x1f7757d 10 0x130012f012806013502]⟩,⟨2,20984,0x102101111000,[.raw 2 0x37dd57f 8 0x134020304013102]⟩,⟨2,31407,0x1001210111000,[.raw 2 0x1f7757f 10 0x12e020135012f012806]⟩,⟨2,21887,0x1001010111200,[.raw 2 0x1f7757f 10 0x130020135012f012806]⟩,⟨2,505,0x2100101111000,[.raw 2 0x37dd57f 6 0x13302013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t31.length) := [(2960,0,0),(6590,0,1),(6810,0,2),(6445,0,3),(6906,0,4),(6258,0,5),(6134,0,6),(6122,0,7),(5915,0,8),(6551,0,9),(6664,0,10),(6668,0,11),(5927,0,12),(3190,1,1),(6304,1,2),(6423,1,3),(7282,1,4),(6030,1,5),(6032,1,6),(6202,1,7),(5969,1,8),(6483,1,9),(6680,1,10),(6744,1,11),(5897,1,12),(3149,2,2),(6072,2,3),(5699,2,4),(6458,2,5),(6468,2,6),(6376,2,7),(6709,2,8),(6111,2,9),(5865,2,10),(6081,2,11),(6817,2,12),(3248,3,3),(6307,3,4),(6384,3,5),(6419,3,6),(6503,3,7),(6621,3,8),(6245,3,9),(6327,3,10),(6261,3,11),(6485,3,12),(89737,3,25),(0x37b0b,3,31),(0x47ca7,3,40),(2705,4,4),(6289,4,5),(6654,4,6),(6774,4,7),(7296,4,8),(5573,4,9),(5814,4,10),(5218,4,11),(6813,4,12),(3293,5,5),(6348,5,6),(6296,5,7),(6269,5,8),(6689,5,9),(6385,5,10),(6583,5,11),(6443,5,12),(3313,6,6),(6538,6,7),(6199,6,8),(6493,6,9),(6684,6,10),(6486,6,11),(6279,6,12),(0x21ba3,6,13),(3306,7,7),(6123,7,8),(6541,7,9),(6784,7,10),(6436,7,11),(6217,7,12),(0xa30c37,7,49),(0x2cfcaf,7,50),(0x6788fe,7,51),(0xbe811,7,53),(3001,8,8),(6488,8,9),(6788,8,10),(7130,8,11),(5988,8,12),(3381,9,9),(6163,9,10),(5981,9,11),(6640,9,12),(3104,10,10),(5718,10,11),(6657,10,12),(47253,10,43),(0xc34ad,10,50),(0xba5b4,10,54),(2925,11,11),(6917,11,12),(3104,12,12),(0x36512,12,43),(0x124bec,12,48),(0xd8bbb,12,54),(66166,13,14),(0x40f66,13,31),(17667,13,32),(0xf518c,13,40),(16003,13,43),(0x28ffa,13,48),(0x5ae36,13,50),(0x1fe22,13,54),(22087,23,50),(5098,24,47),(0x55e10,24,50),(0x58348,25,46),(32707,25,47),(0x2bf82,25,49),(0x55f0f,27,50),(0x34ef7,28,50),(8012,29,29),(0x19277,29,50),(0x48286,29,52),(60546,29,56),(5377,31,39),(0x20835,31,46),(62712,31,50),(0x67081,31,51),(81821,31,53),(0x1c420,31,56),(34,32,39),(0xa55a4,32,56),(0x7d061,33,50),(6873,35,43),(77461,35,45),(0x5ccb0,35,49),(5556,38,48),(2616,39,43),(29272,39,45),(27897,39,48),(0x17bb12,40,46),(0xb408c,40,51),(0x833da,40,56),(24824,43,45),(51508,43,47),(59815,43,51),(31933,43,53),(0x81e86,44,54),(0xea9ce,45,46),(0x1e9a27,45,47),(0x9c724,45,48),(27328,45,51),(0x1c9b0,45,52),(0xbc019,45,54),(0x7883b,46,54),(0xd2429,47,49),(0x7e782,47,52),(0x138c5a,47,54),(0x1c5a0,48,49),(0xb9c4a,48,53),(0x6d15a,49,50),(0x18d88c,49,54),(0x2a118d,49,56),(0x131051,50,50),(0x54a7e,50,55),(0x67e70,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(600,![4,-8,-11,-5,-14,-7,40,32,20,-30,3,-34,18]),(67181,![3,-3,-1,3,-2,-1,-2,1,4,0,3,2,-2]),(519,![7,-3,-19,-4,1,5,11,19,-23,40,19,-13,-7]),(92938,![2,1,-2,-1,-4,0,2,1,3,-2,-2,-3,2]),(262,![17,14,-19,-6,-40,3,15,15,29,-20,-19,-33,22]),(316,![16,25,-36,17,40,-24,-5,14,8,-20,16,-12,-17])]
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
theorem conclusion : AffineWireTree.Solves t31 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N31

namespace W113Vega13.C04.N33
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t33
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t33.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,65035,0x1110010000211,[.raw 2 0x15f7ff5 11 0x12f02012b192801261907]⟩,⟨2,0x1ccbb,0x1120010000111,[.raw 2 0x17f7fd5 6 0x12f02013702]⟩,⟨2,0x32caa,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x3154f,0x2110010000111,[.raw 2 0x35f7fd5 10 0x12f0201380135012e06]⟩,⟨2,0x1de53,0x1210010000111,[.raw 2 0x1df7fd5 10 0x12f0201390138013406]⟩,⟨2,0x2962e,0x1010010201110,[.raw 2 0x1df7f57 14 0x13301320131060134012f012806]⟩,⟨2,81803,0x1001010111201,[.raw 2 0x1f7757d 10 0x130012f012806013502]⟩,⟨2,30978,0x110201000110,[.raw 2 0x35fdfd7 10 0x13502012f012e012806]⟩,⟨2,2164,0x1001210111000,[.raw 2 0x1f7757f 10 0x12e020135012f012806]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t33.length) := [(4795,0,0),(10313,0,1),(9907,0,2),(9297,0,3),(9478,0,4),(9189,0,5),(9943,0,6),(9410,0,7),(10255,0,8),(8949,0,9),(10144,0,10),(9516,0,11),(8759,0,12),(0x1db637,0,46),(0x13d9c3,0,50),(0x50db8,0,53),(0xa9718,0,57),(5798,1,1),(9732,1,2),(9476,1,3),(10685,1,4),(9028,1,5),(8778,1,6),(9153,1,7),(8384,1,8),(9502,1,9),(9811,1,10),(9305,1,11),(8896,1,12),(5169,2,2),(10032,2,3),(8972,2,4),(9979,2,5),(8870,2,6),(9470,2,7),(9088,2,8),(10131,2,9),(8395,2,10),(9543,2,11),(10777,2,12),(5193,3,3),(9702,3,4),(8829,3,5),(10118,3,6),(9466,3,7),(10210,3,8),(9477,3,9),(9767,3,10),(9719,3,11),(9773,3,12),(5747,4,4),(9006,4,5),(9029,4,6),(9156,4,7),(9196,4,8),(10063,4,9),(10008,4,10),(10042,4,11),(8755,4,12),(5255,5,5),(9206,5,6),(8868,5,7),(10255,5,8),(10101,5,9),(9965,5,10),(11313,5,11),(8379,5,12),(5999,6,6),(11195,6,7),(10392,6,8),(8506,6,9),(10197,6,10),(8127,6,11),(10848,6,12),(5567,7,7),(10522,7,8),(9621,7,9),(0x106ba6,7,10),(7956,7,11),(10521,7,12),(0x4fbc9,7,13),(7812,7,39),(0x7883c4,7,46),(0x4ead30,7,49),(0xa8ad3,7,50),(0x525235,7,51),(0x6ffbfd,7,53),(5151,8,8),(8581,8,9),(9531,8,10),(9015,8,11),(10803,8,12),(5901,9,9),(9085,9,10),(9865,9,11),(10258,9,12),(5012,10,10),(9536,10,11),(9639,10,12),(80954,10,43),(6450,11,11),(8229,11,12),(5341,12,12),(23300,12,43),(0x5dd23,13,31),(0x12883d,13,40),(8734,13,43),(0x2d094,13,45),(0xef02d,13,47),(61280,13,48),(0x903cc,13,50),(0x23c8d,13,56),(0x65153,14,45),(20578,20,47),(0xbf04e,24,50),(0x8f9d2,25,56),(0x6f326,27,50),(0x3abe9,28,57),(0x4b255,29,47),(0x9664b,29,50),(0xba780,29,52),(0xd4886,29,57),(1603,31,39),(0xb6dc3,31,46),(0x1a0aa,31,47),(0x9d83f,31,50),(0x3cedc,31,53),(0x5a7eb,32,50),(0x2835d,33,47),(426,38,43),(2786,39,43),(0x225f3,40,46),(2789,43,45),(0x1aa6e,43,46),(0x19b95,43,47),(5892,43,50),(0x22b02,43,51),(0x26028,43,53),(0x1933cf,45,46),(23927,45,48),(0x1b0b3,45,52),(0xb8931,45,54),(0x4aa4e,45,57),(0x4adfa,46,48),(0x102fc7,46,56),(0x28412d,47,49),(0x9f4c2,47,50),(16530,48,49),(0xee4dd,48,50),(0x19724e,48,53),(0x10dea8,49,50),(0x21f99b,49,52),(0x260f07,49,54),(0x5d328,49,57),(0x198a9c,50,50),(0x3dc9d,52,53),(0x204053,52,56),(0x1764fc,54,56),(0x2ce7b0,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(274,![8,-6,-14,-5,-18,-9,40,32,26,-32,2,-40,18]),(87,![19,28,-34,-10,-40,14,17,16,27,-29,-35,-40,24]),(500,![6,22,-40,-30,4,3,33,7,-18,7,38,2,-34]),(2899,![7,-11,0,17,-18,8,18,-22,15,-40,7,35,-16]),(6680,![4,0,-4,0,-3,1,1,1,4,-3,1,-4,0]),(633,![40,3,-36,-1,-31,7,8,11,38,-25,11,-36,3]),(235,![13,24,-23,4,40,-8,-12,-10,-8,-19,10,5,-22]),(1052,![17,9,6,-13,15,28,-28,-17,-26,-3,-40,-39,36]),(43267,![1,1,0,1,-2,-2,2,1,2,-1,-2,-4,3]),(719,![7,12,-1,11,-24,-18,15,11,20,-6,-17,-40,26]),(336,![5,-32,22,10,-40,23,-35,-1,34,9,-22,23,5]),(348,![24,-12,-19,20,24,34,-22,10,-36,-10,-22,-10,40])]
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
theorem conclusion : AffineWireTree.Solves t33 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N33

namespace W113Vega13.C04.N35
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t35
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t35.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x13898c7c,0x2110010000111,[.raw 2 0x35f7fd5 10 0x12f0201380135012e06]⟩,⟨2,0xb65c99c,0x1110010000211,[.raw 2 0x15f7ff5 11 0x12f02012b192801261907]⟩,⟨2,0x53ad370,0x1120010000111,[.raw 2 0x17f7fd5 6 0x12f02013702]⟩,⟨2,0x6f0a2fc,0x110112000110,[.raw 2 0x35d7fd7 8 0x135020704013802]⟩,⟨2,0x7b83d2e,0x1001010111201,[.raw 2 0x1f7757d 8 0x130020004013502]⟩,⟨2,0x140ec1b,0x1001210111000,[.raw 2 0x1f7757f 8 0x12e020135020004]⟩,⟨2,0x34c2e34,0x1010010201110,[.raw 2 0x1df7f57 12 0x13301320131060134020004]⟩,⟨2,0x43aa5ff,0x110100100120,[.raw 2 0x35df7df 8 0x135022204013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t35.length) := [(0x97c08,0,0),(0x12f95b,0,1),(0x1300cc,0,2),(0x12fa6b,0,3),(0x12fa39,0,4),(0x12fb2a,0,5),(0x12fb06,0,6),(0x12fa16,0,7),(0x12fa02,0,8),(0x12fbdb,0,9),(0x12fc11,0,10),(0x12fd37,0,11),(0x12faba,0,12),(0x138e78c5,0,46),(0x5aeb42c9,0,53),(0x978f6,1,1),(0x12ffab,1,2),(0x12f9bc,1,3),(0x12fe42,1,4),(0x12fb73,1,5),(0x12fa19,1,6),(0x12fbdd,1,7),(0x12f953,1,8),(0x12fe06,1,9),(0x12ff16,1,10),(0x130086,1,11),(0x12f881,1,12),(0x977dd,2,2),(0x12f745,2,3),(0x12f7fc,2,4),(0x130110,2,5),(0x12fd98,2,6),(0x130015,2,7),(0x12fdce,2,8),(0x12f7ec,2,9),(0x12f799,2,10),(0x12f9b9,2,11),(0x12fafb,2,12),(0x84a3a4da,2,47),(0x665b03c0,2,50),(0x97b1c,3,3),(0x12f44d,3,4),(0x13031d,3,5),(0x12fe71,3,6),(0x12fdc2,3,7),(0x12fd0b,3,8),(0x12f92f,3,9),(0x12f8d2,3,10),(0x12fed4,3,11),(0x12faa2,3,12),(0x43204046,3,36),(0x1c850cbc,3,45),(0x11dfad6f,3,51),(0x9786b,4,4),(0x1304ba,4,5),(0x12ff5d,4,6),(0x12fc8b,4,7),(0x12fcac,4,8),(0x12f62a,4,9),(0x12f55c,4,10),(0x12fdaa,4,11),(0x12fb9b,4,12),(0x9779e,5,5),(0x12f76c,5,6),(0x12f9ab,5,7),(0x12fa48,5,8),(0x130162,5,9),(0x130165,5,10),(0x12f635,5,11),(0x12fbbf,5,12),(0x97d39,6,6),(0x12fb7a,6,7),(0x12fa66,6,8),(0x12fcb1,6,9),(0x12fd93,6,10),(0x12fa5d,6,11),(0x12fb4c,6,12),(0x97b07,7,7),(0x12f999,7,8),(0x12f975,7,9),(0x12f907,7,10),(0x12fadd,7,11),(0x12fdf6,7,12),(0x5e7881f6,7,29),(0x2810ea43,7,37),(0x2946a71a,7,49),(0xfaee3427,7,50),(0xf8c6688d,7,53),(0x4435395c,7,55),(0x4aee873d,7,57),(0x97d71,8,8),(0x12fc78,8,9),(0x12fc9d,8,10),(0x12fc7f,8,11),(0x12fb9f,8,12),(0x97b91,9,9),(0x12f714,9,10),(0x12fd72,9,11),(0x12fc73,9,12),(0x97adc,10,10),(0x12fc2c,10,11),(0x12fdb5,10,12),(0x46e5b84,10,43),(0x97af0,11,11),(0x12fd3b,11,12),(0x97cd2,12,12),(0x48877e5,13,24),(0x1057d6,13,29),(0xbcbdebe,13,31),(0x3a0e3598,13,40),(0x43f7b9,13,43),(0x3a427604,13,47),(0x9c3d0b7,13,49),(0x90208ae,13,50),(0x10f6850a,13,54),(0x3b9fa26b,13,58),(0x68a5029,20,50),(0x6120d87,21,47),(0x6af1089e,24,46),(0x10d46405,24,47),(0xafe68af,24,50),(0x1725efbe,24,53),(0xa4be9f9,27,47),(0x4ac226,29,43),(0x2b9cc798,29,47),(0xaed923c,29,50),(0x49130f1,29,51),(0x12f4bd24,29,52),(0x18680f3f,29,53),(0xc691753,29,54),(0x69696f3a,31,46),(0x16f67f2,31,51),(0x394e55e9,31,53),(0x2ea0d238,31,58),(0x184891a9,33,50),(0x1d679df,36,39),(0x406324b,38,50),(0x33d2e6,39,43),(0xcc6849,41,47),(0x4b47ae5,43,46),(0xc662d5,43,47),(0x19247d9,43,50),(0x3dc49b9,43,51),(0x20918c4,43,53),(0x3bcfe18,43,57),(0x5e9a0b8,43,58),(0xc6ed9d,44,51),(0x16ca6b85,45,47),(0x2016c5c,45,50),(0x1b9ba897,45,53),(0x238b084e,46,48),(0x13654761,46,49),(0x88c3d46,46,54),(0x141b696c8,46,57),(0x328178ab,46,58),(0x1d226780,47,49),(0x45d0cc92,48,53),(0x473577fb,49,50),(0x39c7c2ae,49,52),(0x2371a0c5,50,50),(0x1a7c892a,50,54),(0x7053d77,51,58),(0x8c241009,52,53),(0x4c590242,52,55),(0x24b0cadf,52,57),(0x9344fd88,52,58),(0x19df8422,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(42846,![11,36,-32,-19,-38,28,27,4,7,-28,-40,-20,19]),(0xc324d,![23,15,-32,13,18,32,-38,-24,-1,-18,1,40,-18]),(0x23b7f,![17,40,0,34,28,-38,-10,-20,1,-7,-8,-36,16]),(0x1a634c,![0,12,0,-8,-15,-6,40,17,-5,-19,-29,-37,23]),(0x2093d21,![0,1,1,2,3,-4,-1,0,0,2,1,-3,1]),(0x4f4b1,![5,12,10,22,28,-40,-7,0,-5,20,14,-29,6]),(0x1c9b8a,![16,9,-40,-7,-1,2,-1,37,14,9,15,-7,-14])]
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
theorem conclusion : AffineWireTree.Solves t35 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N35

namespace W113Vega13.C04.N36
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t36
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t36.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x129e3e3caa1624f68,0x2110010000111,[.raw 2 0x35f7fd5 10 0x12f0201380135012e06]⟩,⟨2,0x1aed4f7f8578f79c,0x1110010000211,[.raw 2 0x15f7ff5 11 0x12f02012b192801261907]⟩,⟨2,0x12d4f1f7ab645f9b6,0x1210010000111,[.raw 2 0x1df7fd5 8 0x12f020134020304]⟩,⟨2,0x1a7f5349d167f8754,0x1210010001111,[.raw 2 0x1df7f55 8 0x12f020304013402]⟩,⟨2,0x2b741155c4ba2b220,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0xf1cfca35d523ae96,0x1110010000121,[.raw 2 0x15f7fdd 38 0x12f024b3a01c83864364b357d3401963302933202ac2e102b01c828062701821d320303f41b]⟩,⟨2,0x4ec1b1c3317a2327c,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c02013a020904]⟩,⟨2,0x102dce2549fc3ac24,0x110201000110,[.raw 2 0x35fdfd7 8 0x13502012e020004]⟩,⟨2,0x6e5fd4aacbc35f3c,0x1001010111201,[.raw 2 0x1f7757d 8 0x130020004013502]⟩,⟨2,0xb636e26eba0f415c,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802012f02]⟩,⟨2,0x456af51aa55165f2,0x201101111000,[.raw 2 0x3f5d57f 8 0x134020304012f02]⟩,⟨2,0x34e9d3e65137e66fc,0x1010010201110,[.raw 2 0x1df7f57 12 0x13301320131060134020004]⟩,⟨2,0xb1d183fb835faa60,0x110112000110,[.raw 2 0x35d7fd7 11 0x193a012b01261907013802]⟩,⟨2,0x1279eb1d334689392,0x1101111020,[.raw 2 0x3f5d57f 38 0x4b3a01c83864364b357d3401963302933202ac2e102b01c828062701821d320303f41b012f02]⟩,⟨2,0x24eae3fa496ca868,0x101101210000,[.raw 2 0x375ddff 21 0x13402053a1e381e321e2f1e2c01290a1f0c163c11]⟩,⟨2,0x60c3c33ce3ff0ac,0x110100100120,[.raw 2 0x35df7df 8 0x135022204013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t36.length) := [(0x5fb15646e543a6730,3,33),(0x8eb0b7510bc8b37b0,11,28),(0x27db7b32268de29514,12,54),(0xbbaff33abea12040,13,24),(0x1a0363118a3af39e8,13,29),(0x371f15a73246b4128,13,31),(0x42618c20eca7ec10,13,33),(0x11af1534c3c2f336,13,43),(0x17269eac9a9d4926c,13,45),(0x316af28ac9b02310c,13,49),(0xc5aed2fea0788d900,13,50),(0x6f5507afc29ba5a94,13,54),(0x3efe10b787511468,14,29),(0x2f28524d24ef0b878,15,47),(0x50ff09bd152834b12,15,50),(0x1a61f28a96a4bfeee,19,47),(0x6d6ac8406ba26b2f8,20,50),(0xdf103c92878a4e68,21,58),(0xeeef565e27c3c50c,23,50),(0x74ebfafe42b772b10,23,58),(0x26f97feeae6f610a6,24,47),(0x8f8942b40a0cd5ef0,24,50),(0x24eb39d07f29ea19c,25,57),(0x3ac776bc2ade85604,26,50),(0x72ce3283e9cbb7578,28,52),(0x2fdb3b639075f5708,29,29),(0x1ec8e93c30741b948,29,31),(0x26d16850649e98e,29,43),(0x86dd874504717e350,29,48),(0x11a732e2f1efb311ea,29,50),(0xccd9bf6eabd29b4d0,29,52),(0x471420ca2aefeb8c,31,39),(0xa6583950ed2069582,31,46),(0x8fb00e1543eaa1bc6,31,50),(0xa17f3fbadf15684b0,31,53),(0x2d14c2c6b8bec843c,31,55),(0x4972f72f0cfbbb8d8,31,58),(0x6909e7f54d5bd79da,33,46),(0x1a43322660fa6ec42,33,50),(0xb7a4196a8c9295d40,34,52),(0x20a6ca5aca2018b6,39,40),(0xe150cdd3ba82d69,39,43),(0x9ff56c383cb1bc66,39,45),(0x1e20b501b0390c060,39,48),(0x90f40e03072e415c,39,52),(0x16bd3277598b51500b,40,46),(0x31043fb09f1e0f95,41,50),(0xf9e4dca26fcabb9c,43,46),(0x2376d99bdbc3a5de9,43,47),(0x9a5edb6e2d8b7edf,43,51),(0x1d6018a85259cbbc6,43,53),(0x1ef7cf18dd707ce38,43,57),(0xf9ef7917ded5b65f6,44,51),(0x260a21100185f215b5,45,46),(0x89cb4b24b79b2fe50,45,47),(0x9f06e80ac147c1bdc,45,53),(0x115e98b8f99b35471e,45,54),(0x957e040bc5c81e774,46,48),(0xde30006c17fc5e6cf,46,54),(0x69c5a271e724f4ac,46,56),(0x1672b238f325f530f2,46,57),(0x17aba6c034626940a4,48,49),(0x4705a19458246454c,48,55),(0x165267bde252aaffce,49,58),(0xfe6bdf3db30cd1c3f,50,50),(0x173250d41fb5df109,50,54),(0xa0db09ce9c8fba173,50,55),(0x1ef88416297c23274,51,54),(0x2032edd2d18db8278,51,56),(0x7180a0ef8172fba74,51,57),(0x1707d2d23e50c344,52,52),(0x16892bac33d667f62,54,57),(0x95feb409e2386c67a,55,58),(0x4bc64af99282194a4,57,58),(0x640b3db4c7868ab6,58,58)]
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
theorem conclusion : AffineWireTree.Solves t36 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N36

namespace W113Vega13.C04.N39
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t39
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t39.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1405e1b45bb7a3283c4e,0x110020000111,[.raw 2 0x35fffd5 8 0x13402012e020604]⟩,⟨2,0x596d96d03c5840ea87c6,0x110010000112,[.raw 2 0x35f7fd7 8 0x134020128020c04]⟩,⟨2,0x21e867f4b17be137a80,0x110010001211,[.raw 2 0x35f7f75 12 0x134020304012d0209020606]⟩,⟨2,0xe999449d820f4bd3648,0x10110201100,[.raw 2 0x3dd7f5f 29 0x135020304072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x999f815c997dac58acc,0x1101111200,[.raw 2 0x3f5d57f 11 0x12b192801261907012f02]⟩,⟨2,0xfca110ce5b9bb82c9ca,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c020133020b020606]⟩,⟨2,0x218fef5ff73c17a2f350,0x10110200100,[.raw 2 0x3dd7fdf 35 0x1350206d232242b01270a210a200a1e0a1c141a0a190a1605d0120a1002f20d079d1b]⟩,⟨2,0x34be619158deea986c8e,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12d020133020b0206020308]⟩,⟨2,0x1de7114a0f44e4c655a0,0x1100100111200,[.raw 2 0x17df57f 10 0x12c020b040133020604]⟩,⟨2,0x1cfb861ecd53aac8a6b2,0x10010201110,[.raw 2 0x3df7f57 32 0x132027d3401c82d022a03290526141d1e1c1e1b32191e1301b4121e0e048d19]⟩,⟨2,0x1155110cc4ba2d4bc2ee,0x1101001210011,[.raw 2 0x177ddf5 29 0x72b02de230420021e041a02164c134812020e4a0d02ed150135020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t39.length) := [(0x1bed14ac28d5c8472a44,3,31),(0x208fd86521c7951539d6,3,39),(0x1c2d9b75d84b5e463ca0,3,41),(0x38257d8a843c9cb90e48,6,39),(0x1626e70ebd4fffe8c26f0,11,18),(0x3fdef7d4d7dc3484690c,11,43),(0x16448107382914ea1214,12,25),(0xa07e4f1c82066679418,13,13),(0x10154de7f4692438dbf0,13,15),(0x4055f60add20825de8c,13,16),(0x35420a34e5494a68504,13,21),(0xcb415dda5ac9e1f9c04,13,22),(0x282d633d5c01f818348,13,23),(0x208f977ad256a3369f0,13,43),(0xd87214f19dfd910ffa2c,13,44),(0x1446de3adb993da71162,13,47),(0x1de87a69882bc51021f2,13,49),(0x3035c1ba8086bb30b93a,14,50),(0x1a84199653a831ab5d6c,14,52),(0x190efb4a9fb4a5ef27cc,15,32),(0x5c91ca25c61bb42d644,15,50),(0x804cda4045dbae867b0,16,32),(0x3bf7af367dba4682e104,18,18),(0xb2c902025e49bbff814,18,25),(0x8793ae00137da3f6542,18,43),(0x5ac0d91f13a1b5a98318,20,50),(0x457da5c68e349b87d88,21,31),(0x47d8cc6b36d88d4107d6,21,46),(0x21e28af02577749bb532,21,52),(0xfac231a229ef7c89338,22,31),(0x158dfdf31886cb7e97ea,22,46),(0x7de1766255a3d4d146dc,22,52),(0xf9c888cd054a76548d8,23,23),(0xa00f1296c75429ae8ec,23,25),(0x8092d59385af059d9cfa,23,50),(0x31bb1563ecdad7b4d8e0,24,29),(0x53eb4e37afe61568424e,24,50),(0x2f300b0ae99e73b33e84,25,25),(0x1fd3fa052b5b68867388,25,36),(0x10098919cbf4a55967e0,25,44),(0x48f882d3005df3f289e,25,46),(0x37c271fc2a9dcf5b1bac,26,36),(0x9c0f93720ac2590d48,27,29),(0x447e8fa7d0a6f1b922c,28,29),(0x4afa39b81a3e97d1ddc4,28,36),(0x51b8e287e0473329584a,28,46),(0x382feffc31bc6104fe4,29,29),(0x264fda4e755126b5e600,29,30),(0x11fb2f6238710484f714,29,31),(0x407d8a66bf9c26f84e82,29,40),(0x525135a53bba38f6d2c,29,41),(0x1b5e21e67962a4bbace,29,43),(0x1a7034d8f3a19591edf4,29,53),(0x13038328a62bd959cce4,31,40),(0x5b032598a6ab0f48cbf0,32,36),(0x5ebf4222f5b957c43b08,32,45),(0x633a22c76e4c1e9b3ed4,32,52),(0x4f6486d7d244c1e07d70,33,50),(0x122e8bf816e7fc507200,35,39),(0x58cc7fdd6b508d2bafe,35,43),(0xfaf24d4dc66ad6e0228,36,43),(0x2977cab9f39e23676f,38,39),(0x37fc5256f85da4f4be6,38,45),(0x1bf3f3361f28eafe89c,38,53),(0x1977ec823b5cead543f,39,40),(0x72a8de15e1f3a8e8c4,39,43),(0x1cf8c7e618d5af768cf,39,48),(0x1ced876ff7b3526a8589,39,51),(0x1a40cceac3a517be5e0,42,50),(0x3978ffabbf89258846b,42,52),(0x70330cc2e7e00330f7,43,43),(0xf2a8c8c7c66312b0e1a,43,45),(0xc59eece980aa51d28b8,43,52),(0x200d46e053bddbfa848ff,44,46),(0x18af1c68a228c11d9fe84,44,50),(0xd58684311cdc97dc9955,45,46),(0x1d64cdb1a751408dcaa9,45,52),(0x1e784e1c1670bb9aeb04,47,50),(0x46295ad31408c49e24f,49,50),(0x5250f98dcb4604a88c58,49,53),(0x318a8d27381119b5cad4,53,53)]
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
theorem conclusion : AffineWireTree.Solves t39 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N39

namespace W113Vega13.C04.N40
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t40.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1a34f,0x110010000112,[.raw 2 0x35f7fd7 8 0x134020128020c04]⟩,⟨2,0x35b9e,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x461c0,0x1000100111200,[.raw 2 0x1fdf57f 31 0x12c02193578341933012b4b28022703260220021f0a1d0c19160e1e067d1b]⟩,⟨2,0x21bfa,0x1110010200110,[.raw 2 0x15f7fd7 14 0x13501340132012d01250a012802]⟩,⟨2,44575,0x1100100111200,[.raw 2 0x17df57f 10 0x12c020b040133020604]⟩,⟨2,80523,0x1001101111002,[.raw 2 0x1f5d57f 8 0x128020c04013402]⟩,⟨2,49960,0x1001101111200,[.raw 2 0x1f5d57f 34 0x7d353231322d02932c082b01fa2805270d261e1d1e171e151e0e640603c21b013402]⟩,⟨2,61235,0x10010201110,[.raw 2 0x3df7f57 32 0x132027d3401c82d022a03290526141d1e1c1e1b32191e1301b4121e0e048d19]⟩,⟨2,10901,0x1100101111200,[.raw 2 0x17dd57f 10 0x12c020b020606013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t40.length) := [(10659,0,0),(22111,0,1),(21665,0,2),(23691,0,3),(23653,0,4),(23651,0,5),(22927,0,6),(22914,0,7),(23349,0,8),(23277,0,9),(23033,0,10),(22288,0,11),(23037,0,12),(11648,1,1),(23217,1,2),(22489,1,3),(21570,1,4),(22769,1,5),(22810,1,6),(22898,1,7),(22750,1,8),(22950,1,9),(22732,1,10),(22839,1,11),(22959,1,12),(11107,2,2),(22944,2,3),(22513,2,4),(23190,2,5),(22758,2,6),(22956,2,7),(22798,2,8),(24110,2,9),(22654,2,10),(21969,2,11),(22989,2,12),(11506,3,3),(23109,3,4),(22324,3,5),(22526,3,6),(22540,3,7),(22502,3,8),(21588,3,9),(22774,3,10),(0x863357,3,11),(22271,3,12),(0x85310,3,13),(90138,3,36),(11459,3,38),(374,3,39),(11678,4,4),(23017,4,5),(22724,4,6),(22492,4,7),(23107,4,8),(21529,4,9),(22594,4,10),(23041,4,11),(22263,4,12),(11126,5,5),(22388,5,6),(22388,5,7),(22508,5,8),(21428,5,9),(22544,5,10),(22959,5,11),(22452,5,12),(11369,6,6),(22697,6,7),(22487,6,8),(22899,6,9),(22730,6,10),(22781,6,11),(22684,6,12),(0x4c34f2,6,36),(0x12e373,6,46),(11362,7,7),(22464,7,8),(22802,7,9),(22775,7,10),(22846,7,11),(22672,7,12),(11298,8,8),(21973,8,9),(22539,8,10),(22698,8,11),(22522,8,12),(11225,9,9),(22937,9,10),(23848,9,11),(22953,9,12),(11383,10,10),(22793,10,11),(22567,10,12),(0x257069,10,46),(0x381aa9,10,52),(11082,11,11),(22762,11,12),(0xfef42,11,29),(0x60a19,11,51),(11317,12,12),(0xf6a35,12,25),(0x9a810,12,32),(0x22dfb,12,38),(0x285ad,12,43),(0x19eaf2,12,46),(0x877ba,12,50),(92487,12,53),(9050,13,43),(0x5b409,13,50),(31033,13,51),(0x28335,15,50),(0x65702,16,50),(0x191a2,17,50),(69213,20,50),(56655,23,46),(0x465da,23,50),(0x26ec7,24,50),(17018,25,29),(0x3fa53,25,46),(0x50ec9,25,49),(13596,25,50),(66868,26,50),(0x19329,29,30),(0x4b335,29,32),(0x203e5,29,36),(6612,29,43),(0x9262d,29,46),(0x8aabb,29,52),(0x5587f,29,53),(0x39b27,32,36),(12244,32,39),(0xbc71b,32,45),(0x98576,33,50),(42585,35,39),(0x8cce3,36,36),(0x155a8a,36,40),(72084,36,43),(0x25a28b,36,46),(0x1156cd,36,51),(0x5e50d,37,40),(21109,37,43),(2292,38,39),(37964,38,44),(29576,39,40),(3148,39,43),(2636,39,48),(35470,39,51),(0x23ab2,39,52),(3776,39,53),(0xfb3f7,40,46),(11843,43,45),(11711,43,47),(0x1ddb18,44,46),(0xd6bdf,44,50),(0x2c0dea,44,52),(0x1cb092,44,53),(0xb0aae,45,45),(0x151bf9,45,46),(0x25aef1,45,52),(0x16c8bb,45,53),(0x111014,47,53),(0x84a14,48,50),(0x51f1b,49,52),(0xd3c68,51,52),(0x133625,52,52),(0x3b344,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(87781,![1,0,0,0,0,-3,2,3,2,-1,1,-4,0]),(47,![29,-7,-8,7,-40,22,5,0,15,16,-16,-4,-23]),(454,![4,-22,-6,40,1,-12,14,15,-9,10,25,26,-5]),(1022,![23,-11,-18,21,35,15,-11,-11,11,-40,-7,-11,-17]),(1191,![31,-4,34,-18,-19,-24,-1,-4,-10,-40,1,30,-5])]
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
theorem conclusion : AffineWireTree.Solves t40 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N40

namespace W113Vega13.C04.N42
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t42
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t42.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x338f4,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c020133020b020606]⟩,⟨2,0x548a0,0x2110010000111,[.raw 2 0x35f7fd5 6 0x12f02013402]⟩,⟨2,6517,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12d020133020b0206020308]⟩,⟨2,0x42e80,0x10110201100,[.raw 2 0x3dd7f5f 29 0x135020304072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,59643,0x1100100110200,[.raw 2 0x17df5ff 12 0x12d020b0401330206020306]⟩,⟨2,51435,0x1101001210011,[.raw 2 0x177ddf5 29 0x72b02de230420021e041a02164c134812020e4a0d02ed150135020304]⟩,⟨2,50897,0x1001201111000,[.raw 2 0x1f7d57f 10 0x1340201330224020b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t42.length) := [(12591,0,0),(25985,0,1),(27528,0,2),(26251,0,3),(25668,0,4),(25229,0,5),(27450,0,6),(27442,0,7),(25071,0,8),(26830,0,9),(27364,0,10),(26273,0,11),(27401,0,12),(13499,1,1),(27668,1,2),(25773,1,3),(26786,1,4),(25325,1,5),(26865,1,6),(25937,1,7),(25577,1,8),(26052,1,9),(25936,1,10),(25761,1,11),(26343,1,12),(13187,2,2),(25809,2,3),(26963,2,4),(26610,2,5),(25172,2,6),(25313,2,7),(26354,2,8),(25569,2,9),(25334,2,10),(26155,2,11),(25396,2,12),(13295,3,3),(26243,3,4),(26595,3,5),(26592,3,6),(26611,3,7),(26595,3,8),(26557,3,9),(26592,3,10),(26563,3,11),(26551,3,12),(0x1025bb,3,13),(0xb22af,3,15),(0x5be39,3,16),(0xe2cea,3,18),(0x8ee8f,3,23),(0x6eac1,3,32),(0x9520b,3,33),(0x662eb,3,36),(87717,3,41),(0x3756c,3,52),(13268,4,4),(26191,4,5),(26074,4,6),(25767,4,7),(26821,4,8),(26154,4,9),(25995,4,10),(25871,4,11),(25979,4,12),(0xe4714,4,36),(12908,5,5),(27731,5,6),(26852,5,7),(26282,5,8),(26863,5,9),(26776,5,10),(26215,5,11),(27080,5,12),(12541,6,6),(25946,6,7),(27005,6,8),(25904,6,9),(25826,6,10),(26995,6,11),(25721,6,12),(13709,7,7),(25522,7,8),(26351,7,9),(27261,7,10),(27423,7,11),(26858,7,12),(0xcfff3,7,47),(0x473aee,7,52),(14034,8,8),(26953,8,9),(25768,8,10),(25332,8,11),(25930,8,12),(13327,9,9),(26323,9,10),(26399,9,11),(26001,9,12),(13616,10,10),(27238,10,11),(26694,10,12),(13555,11,11),(27311,11,12),(0x1b144,11,18),(0x213e69,11,29),(0x76348,11,33),(0x712adc,11,35),(2231,11,43),(0xcc392,11,44),(0x494a4b,11,47),(13252,12,12),(11278,13,43),(0x1b409,13,44),(0x51293,13,47),(70470,13,50),(0x57603,13,51),(0x685d4,13,53),(31474,17,43),(24067,18,18),(0x2d0cd,18,25),(53535,18,31),(0x1e0b7,18,40),(19792,18,43),(3287,19,43),(0x20990,25,25),(1233,25,43),(0x29abe,29,31),(0x1173c6,29,36),(0x7ea26,29,40),(15302,29,43),(0x331eb,29,45),(0x1edd1,29,48),(0x1f8cb,29,51),(0x8b558,31,35),(15808,31,39),(46849,31,47),(0xa0200,31,50),(3904,32,39),(0x6439a,32,47),(0x93cc0,32,53),(0x53315,33,46),(0x171b38,35,36),(62572,35,43),(0x35c786,35,46),(0x2037b5,36,44),(0x3db89,36,50),(0x23ac10,36,51),(30793,39,40),(878,39,43),(5852,39,48),(63874,39,51),(59556,40,46),(96,43,43),(7502,43,46),(50931,43,52),(0x75a57,44,46),(0xd7f7d,44,50),(0xf53ac,45,46),(0x8da47,45,50),(0x7a1ec,46,51),(0x27d84,47,47),(0xb9f3d,47,50),(0x11cdd1,47,51),(0x59fb7,48,50),(0x12d6e0,48,52),(0x21963,50,50),(0x244f6d,50,51),(29584,50,53),(67715,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1096,![1,-7,3,0,40,-18,-19,-3,-3,-21,22,-2,-1]),(1057,![4,2,-3,0,0,3,-4,-1,1,-1,-1,1,-2]),(309,![37,21,-25,0,-1,29,-40,-12,10,-14,-13,13,-20]),(62581,![2,2,-2,0,1,-1,2,2,0,-2,-1,-4,1]),(1606,![18,-25,-16,0,-5,-10,-15,15,15,40,22,-23,-14]),(179,![22,0,-7,0,-16,0,-3,31,-40,-4,25,26,20])]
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
theorem conclusion : AffineWireTree.Solves t42 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N42

namespace W113Vega13.C04.N45
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t45.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x23bec27e1236b1fc699a0,0x2110010000111,[.raw 2 0x35f7fd5 6 0x12f02013402]⟩,⟨2,0x1fafc47909dc42d77c134,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x69cf65ff3e7acdaa9b30,0x110210000111,[.raw 2 0x35f7fd5 10 0x1330224020b06013402]⟩,⟨2,0xde04277a5553ca59d04c,0x1001201111000,[.raw 2 0x1f7d57f 10 0x1340201330224020b06]⟩,⟨2,0x26cf558be052f05f32078,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c02053705330220021f021d0219020d0a0f]⟩,⟨2,0x524b42e00ca2d9377924,0x1002101111000,[.raw 2 0x1fdd57f 8 0x134020133020b04]⟩,⟨2,0x1623d8ee73ff7f5bb14,0x1000100120100,[.raw 2 0x1fdf7df 25 0x12d020a370a350a330a32052e0a280420061f021d080d1915]⟩,⟨2,0x587829d2414beca89bc,0x111011000211,[.raw 2 0x3575ff5 10 0x133020b020606012c02]⟩,⟨2,0x97861607f58ac39d808,0x11011000211,[.raw 2 0x3d75ff5 10 0x133020604012c020b04]⟩,⟨2,0x4bacc516abb4c2b0fc88,0x1100100110200,[.raw 2 0x17df5ff 12 0x12d020b0401330206020306]⟩,⟨2,0x8920ab957a883ebded78,0x1100100111200,[.raw 2 0x17df57f 10 0x12c020b040133020604]⟩,⟨2,0x6e7dc8f0d9b66f01d448,0x10010201110,[.raw 2 0x3df7f57 28 0x1320232364b2d042a01260a210a20141d0a1b141950120a0d01fa17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t45.length) := [(0x56a1088c3a31e7a06380,6,39),(0x872d4ceba194a19a2878,10,31),(0x20e479f2b59137dd5a6cc,12,43),(0x10ff256059add7a000608,13,13),(0x73a6d57049f556509880,13,46),(0x1497d740e4275801e8e1c,15,50),(0x50b6c23fd590f3936dc8,16,35),(0x58531210e68be801d9da8,16,51),(0x1a90f5388858147020d30,18,18),(0x6abfe71caaac2445d3b0,18,35),(0x3f6019f7f306079f89c,18,43),(0x3f51de777579f169de7c0,18,55),(0x4e0b9039dd6a6fd6dc8a,21,55),(0x3cd8d222ed35c787dddde,22,55),(0x134bf6f14e1e05968fcb0,23,36),(0x178d0654e5c45aefa5c78,23,46),(0x3f88e23fb49a642ad245c,23,50),(0x280f15ca07c22ca2e694c,23,51),(0xc9061d75d3eeb1d8c52c4,23,52),(0x4e72f3b4178bf297de288,24,36),(0x3c3a09a4a7fd31e911bb8,25,36),(0x2d8a6d109f16b0138cc54,25,46),(0x26b3014a13465963a0790,25,49),(0xa4a5a85fcadef044d8,25,52),(0x3ae90512dbce32d86f4f0,26,36),(0xbc9fc7fec33d5fd68034,26,45),(0x45de6e811ec44d2471a30,26,47),(0x5cb2f4fb90882c9751cc0,26,50),(0xea33a16bf678f36bc450,28,29),(0x1325751fc305b67f3df88,28,34),(0x826789900440be89373f8,28,36),(0x55c4b0a6f06e3472490,28,43),(0x60ca56166a65b1267d804,28,47),(0x3e2cf03be91b41c11ace0,28,50),(0x1ec6bb0c8a100dda2f948,29,29),(0x2771be413a2fd769761b8,29,31),(0x21a751b5d46739e56c3b0,29,32),(0x8d783f565e79213403e80,29,40),(0x4b199d1a18cb535f9638,29,43),(0x4d0218b0df15435a1f5e0,29,50),(0x6151d37b640c3ec4f0e68,29,54),(0x6197288862be419554172,29,55),(0x951a2769e29a84a641788,31,36),(0x721630c63ebb92d9be4,31,39),(0xc09642f34e279886a8f8,31,44),(0x86035404d7ac31f29210,31,45),(0xb41c2bd8d3d879c1b8a8,31,46),(0x4d4af232366f052485d14,31,50),(0x2773f2892f17a0ac1baf8,32,36),(0x6b782772b195a6382fc8,32,39),(0x6941a4254c6e28131cd58,32,44),(0x19d367668de5ca09665c4,32,47),(0x15c0a2c5b1edeb4d69a98,32,51),(0x3b7c5f7607eddbbf2c6c8,32,55),(0x24d45695970e9f02d2808,33,36),(0x6f5430fcb6059f285504,33,44),(0x23c78a005db6e4eabad84,33,47),(0x2ba7b5ea6cc01cfa794e8,33,50),(0xc5d490a80cfc8519d55e,33,55),(0x270703f36f21509c6d2c,35,39),(0x171d3f50bce03d1cba94,36,38),(0x755425b023811d4bf0a8,36,41),(0x394405ee9333d4fac3fc,38,44),(0xf9dc81f7c345022f7be,38,45),(0x472d4ae6e54cef04e09e,38,51),(0x1483deedc9100adbf130,39,40),(0xa2e2ae407a5c7763308,39,43),(0xb0cf31c25f4564e0379c,39,51),(0x22fb319ee0a4e875a308,39,53),(0x40a7d260923ec89c7714,39,55),(0x5f7ef8d0ec113117261e,41,50),(0x9c751affeea67fabe12c,43,44),(0x575c43403b0291f6a1d4,43,45),(0x44668e2890351b285fb8,43,52),(0x1e4c7f64df4443a93066,43,55),(0xf55ba6ff79616b085b12b,44,55),(0x5ea50d1035d4a80cb536c,50,54),(0x49109921dc8c75ff9d524,51,52),(0x2440a9c48f0ad6998c6f9,52,55),(0x14f08520c1b2e7cde6d28,53,53)]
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
theorem conclusion : AffineWireTree.Solves t45 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N45

namespace W113Vega13.C04.N47
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t47.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x31c0101d2ec6e0ccfc7627f8,0x2110010000111,[.raw 2 0x35f7fd5 6 0x12f02013402]⟩,⟨2,0x126be03dba4cb99742aeec88,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x112df696c27b924fd8cef8,0x110210000111,[.raw 2 0x35f7fd5 10 0x1330224020b06013402]⟩,⟨2,0xac45c8bf9debae7445c04ce,0x10110201100,[.raw 2 0x3dd7f5f 23 0x138020535022b78230220021a1c131412020e160d7d13]⟩,⟨2,0x2299f2b72a38425a54f929c8,0x10110102100,[.raw 2 0x3dd77df 6 0x13802013502]⟩,⟨2,0x241e6949e9d36e8663393d7e,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c020133020b020606]⟩,⟨2,0xd4f25a28448771a92bc0c4a,0x1101001210011,[.raw 2 0x177ddf5 23 0x535022b78230220021a1c131412020e160d7d13013802]⟩,⟨2,0x49c3ad48d2609f0f2b6a9f4,0x10110100120,[.raw 2 0x3dd77df 11 0x1938012b01291907013502]⟩,⟨2,0xc902b60c76d8f0b0dad435a,0x1100100110200,[.raw 2 0x17df5ff 14 0x12d020b04013801350133020608]⟩,⟨2,0x7b9707ff1e84580406fd254,0x1100100111200,[.raw 2 0x17df57f 10 0x12c020b040133020604]⟩,⟨2,0x513442d32022212d7070d54,0x1001210111000,[.raw 2 0x1f7757f 8 0x12e020137020b04]⟩,⟨2,0x167937a4d477b9e3452f392,0x1001010111200,[.raw 2 0x1f7757f 8 0x130020137020b04]⟩,⟨2,0xe2a029831d0d316339ff712,0x1101001010211,[.raw 2 0x177ddf5 37 0x2933603f435193303902d162b029328072614213220321f281d01dc0e280d05ee1b013802]⟩,⟨2,0x27f5e9a0b8e55686ee3b364,0x10110100102,[.raw 2 0x3dd77df 10 0x1380137013606013502]⟩,⟨2,0x6d9a631dcf7d3cf769b3d9e,0x1101001011012,[.raw 2 0x177dd77 10 0x1350201380137013606]⟩,⟨2,0x2abb67d9dab3d0c87a068a0,0x10101201110,[.raw 2 0x3dddf57 35 0x4f137323503903405ee32022b0c271e215a20141e141d32135a12141007cf1b013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t47.length) := [(0x9e371283cbc12db171d63dc,6,39),(0x57aa1a4f62a140673091ce80,11,32),(0x1d5fd5e8794f5f426aa104e,13,38),(0x60739303c3c83b11eb483aee,13,44),(0x3b89ec139fc19d0d6fec5ee2,13,47),(0x276e08f227fee4f2f681882,13,48),(0x4b3eb5f6bc5ac23a25b96a76,13,51),(0x14ec4ce0fe90c21f21babc54,13,53),(0x2999cba39c6d91125d5d66a4,15,44),(0x10d3ba907d24ec110382b956,15,45),(0xec3ccaf36667e06d20dfefc,15,50),(0x1a4501aa3bca86d86be1ac54,16,35),(0x1e20a091adcd22ac2afbf10,16,50),(0x114462a6caac992e9fb89ae2,16,54),(0x2275860ab32e9e6d7478fc,18,18),(0x18f3d8d4fa72e4a072b9dbf0,18,25),(0x27359b2e728b79ad3b1059b0,18,29),(0xd667cc67565fc4978433190,18,31),(0x8c0d9899826f7a97101ff1a,18,43),(0x749f5dfabd3e8c39ead5afc,18,50),(0x44e6fc7374fe2dcc09b5ef52,18,54),(0x283e949c6db78e68a0dcda9e,20,51),(0x121d9cdaf94659111f8cd99c,22,36),(0x6549c92a9df75bc02189aec,22,54),(0x22478608a0ec00dc046bfd8,23,25),(0xa5e69ec44afa742ea8e3bf4a,23,52),(0x13bfde0c06b57cf79abff95e,24,44),(0x1dc95226a1ebe5d45b959df6,24,45),(0x7a48d1635e620ce676283c60,24,50),(0x231133e50505db49b518284c,25,25),(0xe164f12fd1ffc785998cb8e,25,47),(0x616a02ffe53bf8683d81cf62,26,53),(0x1664d4ca1d3d495959df3124,28,29),(0xf76bd5ac433b356582979ee8,28,36),(0x5388fe4149f64a854a27b57a,28,54),(0x3b820437f93f5acccb24840,29,29),(0x297628a3736c80d8d4b8c684,29,31),(0x132e22dacdd30572195f3938,29,32),(0x46bd17fdd7b9d38f762876a,29,43),(0xcf980925a5c5b248f6100ad8,31,35),(0x355dbe5b9c6d33433a9510c,31,39),(0x39dabee4c6500ef8c94af28c,31,47),(0x38bf5cb514d2d5a10d25f3c6,31,50),(0x81497a91fa33eee8beb630,31,53),(0x301e713d5127a040dc190f2c,31,55),(0x10ae208da2bd55c29fff2c4,32,36),(0x1e9d365c60b7dd016a87b0e,32,43),(0x33d37a98d7038f67375fea6,32,45),(0x4d8b56b3ba05753edeb06aa,32,46),(0xb6f2343d864270e7c973fb8,33,36),(0x23cb3a30a8638171ccf7a0d8,33,47),(0x383276b7c343f6f6eca45a68,33,53),(0xa020da5fdffeeb278f1a0e6,35,39),(0xd8fee886c2b0ca168b8896a,35,43),(0x1f88281cf9dedc044b89bb88,35,54),(0xe007e3faaedbe7f26462fb2,36,43),(0xc82250786688e9dd96d5ce0,37,43),(0x1f2d9e8e36d1b499c6f1c5,38,38),(0x11bfdd5a8068331cd7940e,39,39),(0x97a2ff979f617907fbdab89,39,40),(0x68329d9288dc8a253e3508,39,43),(0xcc60633ff5e5c9f3bba40a4,39,51),(0x642a1e9f6ab4caf31b60a6e,39,53),(0x4df397fd12e8807c4f71f02,41,51),(0x200afef7ae132098152b40c,41,54),(0x3e95fc0a2e2ad07b9fec3,42,50),(0x49d1e653115f06595c99da,42,54),(0x4fa2e1dbe1f1150559c652,43,43),(0xcf7de99e360a94323bf3738,43,45),(0x286c118f34680467e381bcf,43,55),(0xa4d799d7cbec53c96c664696,44,46),(0x1ea509de31dada807d382e2c,45,48),(0x26a25d86222f404264ae99c8,45,50),(0xc5dd4b98e6d3bd2b01d56e6c,46,55),(0x704e907d16ff46122818353b,47,50),(0x5ead6957b8609e90db69eb41,49,51)]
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
theorem conclusion : AffineWireTree.Solves t47 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N47

namespace W113Vega13.C04.N48
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t48.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2052655fcadb5001c79c30,0x2110010000111,[.raw 2 0x35f7fd5 6 0x12f02013402]⟩,⟨2,0x16dd2316f3244febac91e6,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x27cf2b03ba5840fc0b37a2,0x1101001010021,[.raw 2 0x177ddfd 25 0x13802053705330f320a2e052d0528021f021e021d04101915]⟩,⟨2,0xded03e10980a7b89f53e8,0x1000100110200,[.raw 2 0x1fdf5ff 24 0x12d02193664357d3319280227032664230a20321f019613]⟩,⟨2,0x13c910e800b00f892aff5c,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c020133020b020606]⟩,⟨2,0x1014e5ea35941adbb3e5c,0x1001201111000,[.raw 2 0x1f7d57f 10 0x1340201330224020b06]⟩,⟨2,0x8de9d0ea753facbb95fb0,0x10110101120,[.raw 2 0x3dd775f 25 0x53705330f320a2e052d0528021f021e021d04101915013802]⟩,⟨2,0xedd5cba67d15adc17827a,0x1110010200110,[.raw 2 0x15f7fd7 17 0x1380232012f012d0125020b020d012802]⟩,⟨2,0x9d0b30af1fb09d0055ac8,0x1100100111200,[.raw 2 0x17df57f 10 0x12c020b040133020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t48.length) := [(0x7eb86c9213214ec087b6c,11,28),(0xc5b8f42fec26a097a5aff8,11,32),(0x12feb106c124413be02cb8,13,13),(0x3541ac702ba10978deb71e,13,44),(0x160dd2bc6c2109a1d76ece,13,45),(0x1bbd8f966638e1add1b0c8,13,48),(0x673ef64825654d6a4954e,13,50),(0x340edf2912fb06e691b158,13,51),(0xc4e19b4a0b2552fd68030,13,56),(0x1d17df39b6a811231e619a,14,50),(0x2f0cd2d0d9b37121afbffa,15,50),(0x18c56913295e548855c2f6,16,50),(0x1b28cbbc54da50ebc5e3e2,16,54),(0xe70f940b42b4fb6c10018,18,29),(0x8fba14e43bf2ffa8d906,18,43),(0x47dcede138e8cd6bba5a2e,18,50),(0x32a4fcbc2fdfa3dc05ac2e,18,54),(0x151c9f7c3fe8c0d09f90c8,22,36),(0x154b9b76034e4a17a6f66a,22,46),(0x73f42c7439b73ea9fe074,22,50),(0x267be63e7b9c218ef3788c,22,51),(0x2076e5c429019208ae1428,23,23),(0x66f95f5495082b91dd1d0,23,25),(0xae8aa88732641ed6c38a8,23,49),(0x8655f987de3f15ba104be,23,50),(0x64836fb9f8775244ed0cc,23,51),(0x3d738bb70ea9dc6e9e368e,23,52),(0x1350db1d08d75d1f9170ae,24,44),(0x19c8cf81d4391bddaf68bc,24,52),(0x2553122e223d19c31ab8b0,25,52),(0x227b8d93ca423c45eb0c56,26,47),(0x1f4e9b89c27bff49bbd932,26,50),(0x189be5beae3d8f1afd3656,27,55),(0xbffe2d4321dec9f59dd48,28,29),(0x108114b75b667ba23bc288,28,31),(0x56d3be4d0ae61db26e2cc8,28,36),(0x2e6d80389a76dbbe7deb0,29,29),(0x1525d62685c5eeaa4ebb34,29,31),(0x7d676504d55eb7d74a0d0,29,32),(0x7c1aed217f33fbe197c08,29,36),(0x180b29151dc9b524787f4,29,43),(0x45de28f7c8dab132a209a6,29,54),(0x7b4601f8a2ff714f98f84,31,34),(0x15411bc53aadbb5e65c64,31,37),(0x4e5fbd65d21e3fb85e46e,31,39),(0x4b357bab5ccba21699a92,31,47),(0x32961da19dade716af2276,31,50),(0x281896ccf296c1c0f8db12,31,55),(0xe7031117636efbffbde8,32,32),(0x173ff87683adc74d5f208,32,43),(0x36723a48dfe421d9f47e24,33,47),(0x3111173d12560f42ba7c,35,38),(0x5bd85991ce79eea2f017e,35,39),(0xd3a6912f807d697200ae,36,41),(0x164db0ae27c39304f18fc,36,42),(0x758244f803266cdefc446,36,43),(0x13bc153aed95bfa4b9a53,37,43),(0x34ea57e8ad25fdeafbc703,37,51),(0x123edf5c68b269aedb7,38,38),(0x4bebf0578515bc61148ba,38,45),(0x2452f2839f9b57714e93,39,39),(0x535988f166bcf1a94c811,39,40),(0x39295d9eab323c8d7f71,39,43),(0xdc64e8a5d7a6ff527d97e,39,51),(0xa904cefb6db7ee9e53f9,39,55),(0x81293edde1a89ca9d3adf,42,50),(0x4e3c38b27fd3bbfe83170,43,45),(0xa945881115bbc98907be1,43,47),(0xea2a142d4c72872fc5de8,43,52),(0x3f0e798a4205db8e731a6,43,56),(0x913821a5bfd55b3a1965b6,44,46),(0x330cc18adb667cce7385a2,44,53),(0x77fc81dbef33d34db57ff,46,53),(0x8738170dbcc1982f202a22,46,55),(0x1de8af36fc7f638c57c954,47,47),(0x4cff6946681237a090d1e,47,51),(0x52f48be886bf59830d0ab4,47,54),(0x27d0b5028c20645de4337e,48,52),(0x1522f7011db25b684362,49,51),(0x32c8ea212f902b8400b06,51,55),(0xeb49ab322887801cd1128,53,53),(0x1c0f634e4a15de0d536c9,53,54),(0x50ff4e32e2b498bef741d9,54,55)]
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
theorem conclusion : AffineWireTree.Solves t48 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N48

namespace W113Vega13.C04.N50
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t50
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t50.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x3e6ac,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,73765,0x2110010000111,[.raw 2 0x35f7fd5 6 0x12f02013402]⟩,⟨2,3666,0x1110010000211,[.raw 2 0x15f7ff5 11 0x12f02012b192801261907]⟩,⟨2,23799,0x1100100111200,[.raw 2 0x17df57f 10 0x12c020b040133020604]⟩,⟨2,0x58c95,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c020133020b020606]⟩,⟨2,0x1db8a,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13402012f02]⟩,⟨2,0x1d4b7,0x10010201110,[.raw 2 0x3df7f57 27 0x13202052f142d05250a23021d021c061b04190e12020d0a0b2817]⟩,⟨2,37714,0x1001201111000,[.raw 2 0x1f7d57f 10 0x1340201330224020b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t50.length) := [(7546,0,0),(14786,0,1),(14320,0,2),(14157,0,3),(15325,0,4),(14098,0,5),(13241,0,6),(14972,0,7),(13975,0,8),(13884,0,9),(14536,0,10),(13580,0,11),(15113,0,12),(0x2667f8,0,50),(7175,1,1),(14393,1,2),(14290,1,3),(14797,1,4),(14365,1,5),(14083,1,6),(14568,1,7),(14198,1,8),(14396,1,9),(14354,1,10),(14269,1,11),(14699,1,12),(7259,2,2),(14256,2,3),(13781,2,4),(14326,2,5),(15677,2,6),(14709,2,7),(14288,2,8),(14675,2,9),(14149,2,10),(13731,2,11),(15025,2,12),(7354,3,3),(14616,3,4),(14634,3,5),(14712,3,6),(14078,3,7),(14796,3,8),(14390,3,9),(14742,3,10),(15047,3,11),(13754,3,12),(0x291d8,3,13),(7759,4,4),(14655,4,5),(13010,4,6),(14427,4,7),(14708,4,8),(13867,4,9),(14857,4,10),(14621,4,11),(13518,4,12),(7248,5,5),(14729,5,6),(14187,5,7),(14675,5,8),(14349,5,9),(14740,5,10),(14796,5,11),(14007,5,12),(7521,6,6),(13575,6,7),(14766,6,8),(15337,6,9),(13975,6,10),(16021,6,11),(14054,6,12),(7476,7,7),(13943,7,8),(14591,7,9),(14160,7,10),(14021,7,11),(15417,7,12),(4781,7,39),(7427,8,8),(14353,8,9),(14781,8,10),(15213,8,11),(13591,8,12),(7330,9,9),(14350,9,10),(14136,9,11),(15046,9,12),(7379,10,10),(15173,10,11),(13577,10,12),(0x368a5c,11,11),(13257,11,12),(0xa534d,11,18),(0x5dd9ec,11,34),(0x9e9e7d,11,35),(0x1b7d0f,11,47),(0x25ec89,11,51),(0x7da898,11,54),(8220,12,12),(0x5cebc,12,50),(0x5b10f,13,18),(7780,13,39),(30743,13,43),(0x9f828,13,46),(0x30af5,13,47),(0x89c32,13,50),(0x6eef5,13,51),(78022,16,55),(13414,18,25),(0x19f47,22,50),(0x5ab13,25,35),(0x1b610,25,37),(22017,25,53),(0x65ebd,25,54),(0x7a071,28,50),(28272,29,29),(40578,29,31),(0xcf7d3,29,36),(0x1c14d,29,40),(0x42b59,29,46),(17904,29,51),(0x1c5ac,31,54),(0x25fd4c,34,55),(0x6001c,35,35),(0x10c2ce,35,36),(34656,35,43),(0x2da49,35,45),(0x609c09,35,46),(0xd215b,35,47),(0xcc276,35,50),(66427,36,38),(0xe147d,36,40),(0x1006ee,36,51),(0x183681,36,53),(0x32a37,36,54),(0x30d52e,36,55),(20465,37,43),(0x39205,37,51),(0xb9ac6,37,55),(2966,38,47),(190,39,43),(70126,39,51),(4051,39,54),(17304,39,55),(0x8b0e4,40,46),(39757,43,45),(17555,43,54),(0x5e16b,44,50),(0xd9475,44,53),(0x2e2a6,45,45),(0x175402,45,50),(0xa3a32,45,53),(0x7c360,45,55),(0xb41b8,46,52),(0xac1e0,46,53),(0x14183f,46,54),(0x307fb5,46,55),(0x67c72,47,48),(0x192eb8,47,50),(0x75c10,47,53),(0x14c950,47,55),(0x1a489e,50,51),(0xcf4b6,50,53),(0x2a6618,50,54),(0x398ab,53,53),(14106,53,54),(0x7ad78,53,55),(0x133512,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1137,![40,13,-21,2,-36,19,3,12,16,17,-13,-4,-24]),(1552,![21,2,-26,4,40,3,-30,0,5,-18,17,4,-23]),(1289,![5,-3,25,-2,-9,3,-40,-12,-4,14,-14,33,-3]),(2025,![27,7,2,-17,3,-12,-27,24,-21,1,-12,-31,40])]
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
theorem conclusion : AffineWireTree.Solves t50 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N50

namespace W113Vega13.C04.N51
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t51
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t51.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x8ba3541e464e5787bf8a,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x7d330a5cf905eb12035c,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c020133020b020606]⟩,⟨2,0x7515cdb2e62f9d7d2ae4,0x2110010000111,[.raw 2 0x35f7fd5 6 0x12f02013402]⟩,⟨2,0x6f9de019161d1f8ca90c,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020137020704]⟩,⟨2,0x2c3a6951a4ec6f0121ca,0x1010010200110,[.raw 2 0x1df7fd7 14 0x1370132012d0207080128020b04]⟩,⟨2,0x2b9928af32fc2252e48,0x1001201111000,[.raw 2 0x1f7d57f 10 0x1340201330224020b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t51.length) := [(0x51b3b96c5f41618024d1c,4,36),(0x2e00a9779a4a74487f0bc,4,50),(0x12f10184eed4e20f46b24,7,13),(0x172ce6826ca1a1866f814,7,20),(0x17d93b5af62124d099f14,7,22),(0x1215d6416e9035d335c4,7,38),(0x683c861c91c071b2f1dac,7,44),(0x22e8e1ef33d3136971182,7,54),(0x109e7373cccb080852b50,11,22),(0x6153c422000fc449f2b58,11,28),(0x4cebdce4e1dceb7d82c4,11,43),(0x50ae4c7e36edc8f121c66,11,45),(0x3558efc3496c04073161c,11,47),(0x163d99d737d0e2cd37e6a,11,51),(0x16eca2d4f4bfc1fb7728,13,25),(0x71df4e1ddf86cbd65c88,13,47),(0xece1690ac776dd964886,15,50),(0x13453b87ac69e3a680a0,18,31),(0x63a0f0bd95da77b5b0e,18,43),(0x5e3e279d907fa70077a6,23,25),(0x1a1b296b9036ac22622,23,39),(0x123e73354c7175f9e74c,23,54),(0x32e6ddebeaf54a6dde,24,39),(0x3ea06e079d3af01ad02,24,43),(0x1443aca4b82cc1475cb2,25,25),(0x46012b45092c9dd8b76c,25,44),(0x4391c09a217bd747aa1e,25,46),(0xb729abcaaff6fb502ccf,25,50),(0x1cf32f1caefec677c39f,25,53),(0x3716151a60a2d948d704,25,54),(0xb3ecb3480ee7fc5ab128,26,36),(0xf0f551183ea2c903d766,26,50),(0x247762fd787995cadfd6,28,50),(0x349deb8e9254c1c9b02c,29,29),(0xc99b53331a4d8f0b5cb0,29,34),(0x13cb38b064d96f6a3f48c,29,36),(0x1c7a36437d61850aac20,29,40),(0xc93871bf9158782744f4,29,50),(0xa991ce5105d6864bd1e8,29,51),(0x5a5228644fc44dc123c6,29,53),(0x1366ca64b08149c16f050,31,35),(0x1313a967247fc65ad24a,31,39),(0x15201b69f93ccdc70444,31,40),(0xdc5ec1080900dcc98c,31,46),(0xed8cebfa2a857ead7dc2,31,51),(0x3966e01c13adf80555fe,31,55),(0x3640b7c8af97b7b8af38,32,36),(0x2c2a06a21a1c3f45cd50,32,46),(0x189dc4ab0d8e051c7d770,33,36),(0x8a3e7011c1ed3ece85fa,33,46),(0xdb83cf835405ee7d93ee,33,50),(0x34274eb8545cc5505cac,34,34),(0x9ebc295eac186c64ae88,34,50),(0x248be650b0cba63af138,35,39),(0xa3b3d19962b2d73cde8,35,42),(0x56d0a1cb37057b63e7d06,35,55),(0x451b227e9bf2960be02e6,36,40),(0x6bc746771551977d4d0a,36,48),(0x1c76056c2f61708c2213c,36,53),(0x653d437f36b82901e1,38,39),(0x1467b79ce2c04990104,38,43),(0x228e24ec54c89cca685,39,43),(0x132baef9f94df9a139c,39,45),(0x13ca8d7ebac186a1c8d,39,48),(0xeb5d1913336d8385644,39,51),(0x113364580f473d186bd3,40,40),(0x4ba8cee33009abbdbe417,40,46),(0xba3c647b8899acbcd41e,40,50),(0x20cccfdf231f914ee665e,40,55),(0x12b78bd3c2c1c77f739c,43,44),(0x208519b090a5a8629613,43,45),(0x6f251b0ac2bfce3741e,43,46),(0x16f47b74f766661b4710,43,47),(0x1d3c67614983e213296,43,48),(0x651995165c702315b70,43,53),(0x21e77c666142bf27cc5d,43,55),(0x24a6e6dccf6b3518b541b,45,46),(0x1266fc0e2f7cea489f7ab,45,50),(0x6d8adaac2c90298b99ca,45,53),(0x2f5a9d02542198407c6f6,46,48),(0x6b8d11b656ac500ebf28,47,47),(0x140b7f848c89c88e7f4a,47,48),(0x41c7d137d7933488337b8,48,55),(0x26f1369a2177bc80e3b48,50,51),(0x1543da2f9565d210b6bfd,51,55),(0x1b8148ea034735a90206e,53,53)]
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
theorem conclusion : AffineWireTree.Solves t51 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N51

namespace W113Vega13.C04
open QuadraticCertificate FlatCases
theorem solve51 : AffineWireTree.Solves t51 goal := N51.conclusion
theorem solve50 : AffineWireTree.Solves t50 goal := N50.conclusion
theorem solve49 : AffineWireTree.Solves t49 goal := AffineWireTree.combine t49 l49 goal solve50 solve51
theorem solve48 : AffineWireTree.Solves t48 goal := N48.conclusion
theorem solve47 : AffineWireTree.Solves t47 goal := N47.conclusion
theorem solve46 : AffineWireTree.Solves t46 goal := AffineWireTree.combine t46 l46 goal solve47 solve48
theorem solve45 : AffineWireTree.Solves t45 goal := N45.conclusion
theorem solve44 : AffineWireTree.Solves t44 goal := AffineWireTree.combine t44 l44 goal solve45 solve46
theorem solve43 : AffineWireTree.Solves t43 goal := AffineWireTree.combine t43 l43 goal solve44 solve49
theorem solve42 : AffineWireTree.Solves t42 goal := N42.conclusion
theorem solve41 : AffineWireTree.Solves t41 goal := AffineWireTree.combine t41 l41 goal solve42 solve43
theorem solve40 : AffineWireTree.Solves t40 goal := N40.conclusion
theorem solve39 : AffineWireTree.Solves t39 goal := N39.conclusion
theorem solve38 : AffineWireTree.Solves t38 goal := AffineWireTree.combine t38 l38 goal solve39 solve40
theorem solve37 : AffineWireTree.Solves t37 goal := AffineWireTree.combine t37 l37 goal solve38 solve41
theorem solve36 : AffineWireTree.Solves t36 goal := N36.conclusion
theorem solve35 : AffineWireTree.Solves t35 goal := N35.conclusion
theorem solve34 : AffineWireTree.Solves t34 goal := AffineWireTree.combine t34 l34 goal solve35 solve36
theorem solve33 : AffineWireTree.Solves t33 goal := N33.conclusion
theorem solve32 : AffineWireTree.Solves t32 goal := AffineWireTree.combine t32 l32 goal solve33 solve34
theorem solve31 : AffineWireTree.Solves t31 goal := N31.conclusion
theorem solve30 : AffineWireTree.Solves t30 goal := AffineWireTree.combine t30 l30 goal solve31 solve32
theorem solve29 : AffineWireTree.Solves t29 goal := N29.conclusion
theorem solve28 : AffineWireTree.Solves t28 goal := AffineWireTree.combine t28 l28 goal solve29 solve30
theorem solve27 : AffineWireTree.Solves t27 goal := N27.conclusion
theorem solve26 : AffineWireTree.Solves t26 goal := AffineWireTree.combine t26 l26 goal solve27 solve28
theorem solve25 : AffineWireTree.Solves t25 goal := N25.conclusion
theorem solve24 : AffineWireTree.Solves t24 goal := N24.conclusion
theorem solve23 : AffineWireTree.Solves t23 goal := N23.conclusion
theorem solve22 : AffineWireTree.Solves t22 goal := AffineWireTree.combine t22 l22 goal solve23 solve24
theorem solve21 : AffineWireTree.Solves t21 goal := AffineWireTree.combine t21 l21 goal solve22 solve25
theorem solve20 : AffineWireTree.Solves t20 goal := AffineWireTree.combine t20 l20 goal solve21 solve26
theorem solve19 : AffineWireTree.Solves t19 goal := N19.conclusion
theorem solve18 : AffineWireTree.Solves t18 goal := N18.conclusion
theorem solve17 : AffineWireTree.Solves t17 goal := N17.conclusion
theorem solve16 : AffineWireTree.Solves t16 goal := AffineWireTree.combine t16 l16 goal solve17 solve18
theorem solve15 : AffineWireTree.Solves t15 goal := AffineWireTree.combine t15 l15 goal solve16 solve19
theorem solve14 : AffineWireTree.Solves t14 goal := N14.conclusion
theorem solve13 : AffineWireTree.Solves t13 goal := N13.conclusion
theorem solve12 : AffineWireTree.Solves t12 goal := N12.conclusion
theorem solve11 : AffineWireTree.Solves t11 goal := AffineWireTree.combine t11 l11 goal solve12 solve13
theorem solve10 : AffineWireTree.Solves t10 goal := AffineWireTree.combine t10 l10 goal solve11 solve14
theorem solve9 : AffineWireTree.Solves t9 goal := AffineWireTree.combine t9 l9 goal solve10 solve15
theorem solve8 : AffineWireTree.Solves t8 goal := AffineWireTree.combine t8 l8 goal solve9 solve20
theorem solve7 : AffineWireTree.Solves t7 goal := AffineWireTree.combine t7 l7 goal solve8 solve37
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro w cut hpos h1 h2 low0 low3 low4 hn hmass hp h10 h30 h43 hP hD hI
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
    have v1 : Valid t1 x := by
      refine push_valid 38 t0 ⟨l0, false⟩ x v0 ?_
      change 0 ≤ evalLinear l0 x
      rw [e0]
      exact hpos 4412 (by decide)
    have e1 : evalLinear l1 x = signedMass w 4404 := eval_mask w 4404 l1 (by decide +kernel)
    have v2 : Valid t2 x := by
      refine push_valid 38 t1 ⟨l1, false⟩ x v1 ?_
      change 0 ≤ evalLinear l1 x
      rw [e1]
      exact hpos 4404 (by decide)
    have e2 : evalLinear l2 x = signedMass w 5048 := eval_mask w 5048 l2 (by decide +kernel)
    have v3 : Valid t3 x := by
      refine push_valid 38 t2 ⟨l2, false⟩ x v2 ?_
      change 0 ≤ evalLinear l2 x
      rw [e2]
      exact hpos 5048 (by decide)
    have e3 : evalLinear l3 x = signedMass w 7303 := eval_mask w 7303 l3 (by decide +kernel)
    have v4 : Valid t4 x := by
      refine push_valid 38 t3 ⟨l3, false⟩ x v3 ?_
      change 0 ≤ evalLinear l3 x
      rw [e3]
      exact hpos 7303 (by decide)
    have e4 : evalLinear l4 x = signedMass w 4796 := eval_mask w 4796 l4 (by decide +kernel)
    have v5 : Valid t5 x := by
      refine push_valid 38 t4 ⟨l4, false⟩ x v4 ?_
      change 0 ≤ evalLinear l4 x
      rw [e4]
      exact hpos 4796 (by decide)
    have e5 : evalLinear l5 x = signedMass w 5767 := eval_mask w 5767 l5 (by decide +kernel)
    have v6 : Valid t6 x := by
      refine push_valid 38 t5 ⟨l5, false⟩ x v5 ?_
      change 0 ≤ evalLinear l5 x
      rw [e5]
      exact hpos 5767 (by decide)
    have e6 : evalLinear l6 x = signedMass w 1198 := eval_mask w 1198 l6 (by decide +kernel)
    have v7 : Valid t7 x := by
      refine push_valid 38 t6 ⟨l6, false⟩ x v6 ?_
      change 0 ≤ evalLinear l6 x
      rw [e6]
      exact hpos 1198 (by decide)
    exact solve7 x (fun j => hw.nonneg _) (weights_mass w hw) v7
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := W113Vega13.PhysicalCase.solution
