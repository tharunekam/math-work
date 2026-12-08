import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1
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
def t5583 := AffineClosure.negative t5515 l5515
def l5583 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t5584 := AffineClosure.positive t5583 l5583
def l5584 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t5585 := AffineClosure.positive t5584 l5584
def l5585 : Linear 13 := ![1,1,-1,-1,1,-1,-1,1,-1,1,-1,-1,1]
def t5586 := AffineClosure.positive t5585 l5585
def l5586 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t5587 := AffineClosure.positive t5586 l5586
def t5588 := AffineClosure.negative t5586 l5586
def l5588 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t5589 := AffineClosure.positive t5588 l5588
def l5589 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,-1,1,-1]
def t5590 := AffineClosure.positive t5589 l5589
def t5591 := AffineClosure.negative t5589 l5589
def l5591 : Linear 13 := ![-1,1,-1,-1,1,1,-1,-1,1,1,-1,-1,-1]
def t5592 := AffineClosure.positive t5591 l5591
def l5592 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,-1]
def t5593 := AffineClosure.positive t5592 l5592
def t5594 := AffineClosure.negative t5592 l5592
def t5595 := AffineClosure.negative t5591 l5591
def t5596 := AffineClosure.negative t5588 l5588
def l5596 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t5597 := AffineClosure.positive t5596 l5596
def t5598 := AffineClosure.negative t5596 l5596
def t5599 := AffineClosure.negative t5585 l5585
def l5599 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t5600 := AffineClosure.positive t5599 l5599
def l5600 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t5601 := AffineClosure.positive t5600 l5600
def l5601 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t5602 := AffineClosure.positive t5601 l5601
def l5602 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t5603 := AffineClosure.positive t5602 l5602
def l5603 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t5604 := AffineClosure.positive t5603 l5603
def t5605 := AffineClosure.negative t5603 l5603
def t5606 := AffineClosure.negative t5602 l5602
def t5607 := AffineClosure.negative t5601 l5601
def t5608 := AffineClosure.negative t5600 l5600
def l5608 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t5609 := AffineClosure.positive t5608 l5608
def l5609 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t5610 := AffineClosure.positive t5609 l5609
def l5610 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t5611 := AffineClosure.positive t5610 l5610
def t5612 := AffineClosure.negative t5610 l5610
def t5613 := AffineClosure.negative t5609 l5609
def t5614 := AffineClosure.negative t5608 l5608
def t5615 := AffineClosure.negative t5599 l5599
def t5616 := AffineClosure.negative t5584 l5584
def l5616 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t5617 := AffineClosure.positive t5616 l5616
def l5617 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t5618 := AffineClosure.positive t5617 l5617
def l5618 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t5619 := AffineClosure.positive t5618 l5618
def t5620 := AffineClosure.negative t5618 l5618
def l5620 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t5621 := AffineClosure.positive t5620 l5620
def t5622 := AffineClosure.negative t5620 l5620
def t5623 := AffineClosure.negative t5617 l5617
def t5624 := AffineClosure.negative t5616 l5616
end W113Vega13.C08

namespace W113Vega13.C08.N5587
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5587
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5587.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x37167,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x226dd,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,0x499b1,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x21fc3,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,68736,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,59633,0x1001001020011,[.raw 2 0x1f7dff5 30 0x1350204f12f04f12c1a2b0126028e1e0a1d0a1c0a1b141a04920f0aad15]⟩,⟨2,30522,0x1001001010021,[.raw 2 0x1f7ddfd 26 0x135027d2f7d2c052b361e021d021c021b041a6810020f028915]⟩,⟨2,33757,0x1001010020011,[.raw 2 0x1f77ff5 24 0x13402012a022903261e2166200a1e141a0a160a12029813]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5587.length) := [(14420,0,0),(29503,0,1),(29897,0,2),(30441,0,3),(28766,0,4),(30116,0,5),(29494,0,6),(29412,0,7),(30162,0,8),(29896,0,9),(30347,0,10),(29782,0,11),(30087,0,12),(15548,1,1),(30314,1,2),(30158,1,3),(28391,1,4),(29373,1,5),(29659,1,6),(29489,1,7),(29394,1,8),(29202,1,9),(29940,1,10),(30101,1,11),(29570,1,12),(15153,2,2),(29391,2,3),(29681,2,4),(29150,2,5),(29589,2,6),(29652,2,7),(29085,2,8),(29112,2,9),(29647,2,10),(29742,2,11),(29447,2,12),(14935,3,3),(29476,3,4),(29577,3,5),(29205,3,6),(29133,3,7),(29566,3,8),(29415,3,9),(29631,3,10),(29422,3,11),(0xb32ac,3,12),(0xb6a9d,3,24),(0x9064a4,3,36),(0x4e720,3,37),(0x2f9ae,3,38),(0x231b69,3,47),(0x22a200,3,48),(0x1e4b35,3,52),(15252,4,4),(29670,4,5),(30352,4,6),(30405,4,7),(29665,4,8),(29869,4,9),(29516,4,10),(30174,4,11),(29718,4,12),(14989,5,5),(29058,5,6),(29119,5,7),(29981,5,8),(29911,5,9),(29686,5,10),(28900,5,11),(29777,5,12),(15331,6,6),(30648,6,7),(29072,6,8),(29350,6,9),(28887,6,10),(30524,6,11),(29095,6,12),(0x4f8507,6,52),(15290,7,7),(29106,7,8),(29414,7,9),(28936,7,10),(30457,7,11),(29155,7,12),(14991,8,8),(29919,8,9),(29689,8,10),(28906,8,11),(29778,8,12),(14985,9,9),(29513,9,10),(29085,9,11),(29741,9,12),(14927,10,10),(28979,10,11),(29695,10,12),(15316,11,11),(29009,11,12),(0x415b1,11,31),(0x294fb8,11,36),(14869,12,12),(0x21cbe,12,43),(0x4d7e9,13,35),(0x9a4a8,14,35),(0x8e9e8,14,36),(0x87d19,14,52),(0x4afac,16,24),(0x142e2b,16,36),(7170,16,43),(0xd41ea,16,48),(0x72c86,17,48),(64674,20,24),(0x2fe05,22,48),(18887,22,53),(0x6b619,23,53),(70587,24,32),(0xf5a0d,24,34),(48891,24,39),(0x29a2a,24,47),(47906,24,48),(0x6a92f,24,53),(0x1cf88,25,53),(0x8d00f,28,53),(0xa3529,29,35),(0x772a1,29,36),(0x533d8,31,32),(0x127081,31,35),(0x3444a,31,36),(33158,31,38),(3290,31,40),(0x1834e0,31,45),(0x32fce,31,52),(0x2df7e,32,35),(0xe9686,32,45),(0x50725,32,47),(0xd11ea,32,48),(0x4cf34,32,49),(0x41e54,33,35),(0x381f0,34,43),(0xcea68,34,48),(0x19ce9,35,38),(63671,35,40),(3861,35,41),(0xef70c,35,44),(0x9a35a,35,45),(0x136031,35,48),(10182,35,50),(0x86682,36,44),(0x1dc211,36,45),(0x125ffc,36,47),(0x5c424c,36,48),(2458,38,43),(82021,38,45),(40317,38,49),(53987,38,53),(1623,40,43),(49641,40,45),(12768,40,53),(49012,43,49),(15586,43,50),(8228,43,52),(0x2c377,45,45),(0x2e853c,45,52),(0x211750,45,53),(0x5ee5db,47,48),(0xf3870,48,49),(0xe4b33,48,53),(0x10fea2,49,52),(0x1207a6,52,53),(0x9753d,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(159,![18,0,-9,11,-19,20,-40,-38,20,10,20,-38,15]),(5177,![14,9,-40,31,-13,8,10,0,8,4,-13,20,-9]),(5655,![20,40,22,12,-13,-18,-9,-12,-18,-25,7,10,-8])]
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
theorem conclusion : AffineWireTree.Solves t5587 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5587

namespace W113Vega13.C08.N5590
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5590
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5590.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x10a006a2a377495de1b9a8,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x1f46a2e399c691ea9add3c,0x101001010021,[.raw 2 0x377ddfd 8 0x136020127020c04]⟩,⟨2,0x30657e8e5bac737d25eea0,0x1011021000011,[.raw 2 0x1d7dff5 23 0x1300205370f360f35053414240a2302200618020f1413]⟩,⟨2,0x1feaa158064303005dac28,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x25b4b789f6b423feed5db2,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x27b8d353a6dd04eead3292,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x10820ef2f3232688b37c8a,0x201001010011,[.raw 2 0x3f7ddf5 8 0x136020135020c04]⟩,⟨2,0x4bc843370c92fdcb5487a,0x12010000111,[.raw 2 0x3df7fd5 8 0x12f02012c020c04]⟩,⟨2,0x17a3abd0d65e3515b222a6,0x11010000211,[.raw 2 0x3d77ff5 21 0x12f020537053214240a23042002180411140c1411]⟩,⟨2,0xadeee13e4be20186eb9ca,0x101101010002,[.raw 2 0x375ddff 14 0x12d02012f02240223020c02030a]⟩,⟨2,0x1d8ea52f1f4d23b61800d0,0x1100101111200,[.raw 2 0x17dd57f 21 0x537053214240a23042002180411140c1411012f02]⟩,⟨2,0x5223af8efb2ea9867d60,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x1b0dabb122a38f7cbc1d60,0x100120111100,[.raw 2 0x37df55f 23 0x5370f360f35053414240a2302200618020f1413013002]⟩,⟨2,0x2c25d3ca4b6f458bf8a7c,0x1100101111002,[.raw 2 0x17dd57f 27 0x19371932012b012801c82464230a202812640c3203019615012f02]⟩,⟨2,0x1bf2843b524144f09e5aca,0x1010010200111,[.raw 2 0x1df7fd5 12 0x12f02240223020c08012c02]⟩,⟨2,0x962436832a6148785ac1a,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13302013502]⟩,⟨2,0x99d4bff06343811abd112,0x1001020010011,[.raw 2 0x1f7fdf5 30 0x1340232374b353c300a2c012a142514240a232620061e0c180617018c19]⟩,⟨2,0x2238cb3378f02ec205c50e,0x1001010020011,[.raw 2 0x1f77ff5 26 0x13402012a0129012803261e2166200a1e141a0a160a13029815]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5590.length) := [(0x7f6cf209275dc42de3108,3,42),(0x6fcb3d23ceaa8063e1f5c,13,52),(0x33b22ee633c1dd5c95a0b8,13,55),(0x58b641b95647277176db4,14,43),(0x2c3086ce409ffaf8fb417e,14,52),(0x25b428825167bbc2d8a246,14,55),(0x8ddfc8809b7a339b6ae28,15,43),(0x15addca18e84ae5ee1c6fa,15,52),(0x65a59f6a3442d37779e7f4,16,16),(0x9de0068941fd68fb52d9e,16,43),(0x70df19b4f8c963308f52e0,16,55),(0x1aa20cac0a0b71eb97e90,17,24),(0x8c2ef6907c0d0c97ac06c4,17,50),(0x3dd05ce6b8ca7393ff69ec,17,52),(0x36fd076044859422ee8ab0,18,24),(0xf10f7fd1f3e358ee33bb4,18,25),(0x1e47dc3e6d68f52e9ec80,18,43),(0x10c9b770e0945b486ba858,18,55),(0x278b5fc814187101c5ae8,19,48),(0xcc292f854cbabc81de5b8,19,52),(0x241474f9ab85527b501784,20,25),(0x5c2a10b17964def5b74f8,20,48),(0x1cf4589b6cc5e876345f8a,21,47),(0x9e2f6a4e9196cf6cf18458,21,48),(0x6b091911efc3d87250c38,22,24),(0x2124abb6a5c740bb0ec0c,22,25),(0x2ba641c8b753ef12b1a4d4,22,36),(0x8af5aef5781043bf07728,22,43),(0x6ea967110f3fd0e92890e4,22,48),(0x384c3961517d439e870c42,23,44),(0xa1505ea329b3208e4ece18,23,54),(0x1caed92c03c2d768f443a0,24,24),(0x101c28bd1af01f5c423e0,24,42),(0x2f84808d1379dec5e4348a,25,54),(0x1f1710ca8f68b48894769a,26,55),(0x1c795911211ddc0e0f7d22,27,47),(0x157b8df4e5d3873d9c9c3a,27,54),(0x5000d0999c06c604bb74c,27,55),(0x12fce58f4741f8a669c61e,28,39),(0x1388c540add5dbd64a1294,28,45),(0x67f0ab2872b6084e5151ac,28,48),(0x4fa631f46e199afbb1e06,29,43),(0x322f1897186b47d4947310,29,45),(0x198df30de1fe4b2022b5e8,29,54),(0x647f069618a4ccf251ab38,29,55),(0xa2b913452572cb4c2a490,30,45),(0x11fbaa4eb492ce95849c6e,30,47),(0x53738a9a49ee153185bd98,32,32),(0x3d93707e50ebfcceeeb2,32,40),(0x44b242d40f6ff915c43a6,32,42),(0x1ca1604b09cc46cb6bc96,32,45),(0x14d0f3dc310e2e11b3b22e,33,45),(0x37dd748d05a2793fb3d9a,33,48),(0x27d20ba2dc4d4d4e56f528,33,55),(0xb9348f70b57a0a8e3d426,34,43),(0x1995b03f1cbb9e20d203e,35,40),(0xdeb29edfe2214550af36c,36,38),(0x6ba71110e1d6018a8e08a,36,40),(0x1c0b5908253fd3a7dc6046,36,41),(0x92ce35c2514e59a31fb3f,38,52),(0x294dd78aad164c22973d2,38,53),(0x10322a1f7cb92f48091d3,40,43),(0x8a41f63a817b489f16166,40,44),(0x274bcc72df3aff77739f9,40,53),(0x88d4c527d77f772be85aa,40,55),(0x2ae66c8ed664529a008af,41,48),(0x40b6fb7d162a38a92d554,41,54),(0x3aca5427f14b2c885df62,42,47),(0x5cba59beaf5042874d9e,43,43),(0x42b08792eeb0de7553808,43,46),(0x4efe430ebf046043899d,43,49),(0x17d51994850469c6b8189e,43,50),(0x48702d1ff19d78c4bd449,50,50),(0x1daa2c93f16975967ac8b4,53,53)]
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
theorem conclusion : AffineWireTree.Solves t5590 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5590

namespace W113Vega13.C08.N5593
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5593
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5593.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x41a6a,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x27ca7,0x1102101111000,[.raw 2 0x17dd57f 8 0x12c020c04012f02]⟩,⟨2,0x537c2,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x27c5c,0x1110010001121,[.raw 2 0x15f7f5d 8 0x131020138020604]⟩,⟨2,63249,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13202013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5593.length) := [(7593,0,0),(14242,0,1),(12896,0,2),(14491,0,3),(14111,0,4),(12574,0,5),(12761,0,6),(12712,0,7),(12580,0,8),(12508,0,9),(13412,0,10),(14075,0,11),(13420,0,12),(6863,1,1),(13372,1,2),(14155,1,3),(13921,1,4),(12914,1,5),(13015,1,6),(13186,1,7),(12889,1,8),(12953,1,9),(13502,1,10),(13865,1,11),(13390,1,12),(6965,2,2),(13166,2,3),(13273,2,4),(13468,2,5),(13850,2,6),(14167,2,7),(13444,2,8),(13527,2,9),(13287,2,10),(13722,2,11),(12915,2,12),(70216,2,35),(7451,3,3),(13691,3,4),(12600,3,5),(13086,3,6),(12798,3,7),(12618,3,8),(12620,3,9),(13799,3,10),(14310,3,11),(13732,3,12),(0x23c683,3,45),(0x41acb,3,57),(6784,4,4),(13047,4,5),(13529,4,6),(13382,4,7),(13084,4,8),(13007,4,9),(13292,4,10),(13917,4,11),(13182,4,12),(7125,5,5),(13580,5,6),(13545,5,7),(14248,5,8),(14251,5,9),(13529,5,10),(12554,5,11),(13833,5,12),(7211,6,6),(13856,6,7),(13569,6,8),(13563,6,9),(13211,6,10),(13760,6,11),(13113,6,12),(0x1fbd55,6,48),(0x357814,6,53),(7243,7,7),(13536,7,8),(13553,7,9),(13121,7,10),(13664,7,11),(12627,7,12),(7125,8,8),(14244,8,9),(13533,8,10),(12547,8,11),(13828,8,12),(7119,9,9),(13533,9,10),(12543,9,11),(13814,9,12),(6876,10,10),(13313,10,11),(13930,10,12),(7366,11,11),(12811,11,12),(7234,12,12),(0xd6511,12,24),(90430,12,56),(0x1b3739,12,57),(0x421b3,14,32),(0x3e172,14,56),(70068,16,24),(5857,16,43),(0x92dbc,16,57),(34370,17,24),(18673,17,38),(0x22426,17,48),(0x144296,17,52),(0x655c5,17,56),(51198,18,24),(38416,18,56),(0x22627,18,57),(0x599e9,20,36),(0x166626,22,36),(0x9d281,22,52),(0x205bf,24,32),(8803,24,37),(6225,24,44),(0xf7d13,24,48),(31920,24,55),(0x33351,25,48),(0x41c12,26,35),(0xc6950,28,35),(0x36dbb,31,32),(93093,31,52),(0xd4b09,32,45),(0xf90c5,32,47),(1164,35,42),(16532,35,43),(0x11917a,35,45),(0x22901d,35,46),(0xb8bfe,35,47),(0x8365c,35,50),(65628,35,55),(0x1cb7bc,35,56),(73627,36,40),(0x31187,36,41),(0x4695f8,36,45),(0x3a90b,36,46),(0x203a6,36,48),(0x31b73,36,49),(0xc6dd6,36,50),(0x23878,36,52),(0x426270,36,54),(0x24794,36,56),(0x6dcc6,36,57),(0xd3b38,37,57),(4776,38,43),(71781,38,54),(1619,40,43),(17833,40,57),(22553,42,56),(75049,43,48),(26708,43,49),(7750,43,50),(68768,43,52),(45709,43,54),(33309,43,55),(0x91c12,44,45),(0x13401e,44,57),(0x141146,45,52),(0x1c266a,45,54),(0xf026e,45,56),(0x51dcf,45,57),(0xe6e5f,47,47),(0x5311ae,47,48),(0xbedfb,47,52),(0xb7273,48,48),(0x29ad1e,48,54),(0x4dc0a,49,54),(0xc1e3d,50,57),(0x9b161,52,54),(0xd4e27,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x25d3a,![1,-2,-4,2,-1,1,-1,1,1,1,-1,1,-2]),(677,![12,6,-25,17,-9,9,-25,-36,9,9,19,-24,40]),(900,![36,23,-4,40,13,-31,-9,-10,-31,-31,3,34,-6]),(2030,![7,16,7,-9,-11,-1,-40,20,-1,-1,0,-13,-13])]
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
theorem conclusion : AffineWireTree.Solves t5593 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5593

namespace W113Vega13.C08.N5594
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5594
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5594.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3bcf2,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,20285,0x120100111100,[.raw 2 0x37df55f 28 0x539323828370f3641354b310f2f022b2a200e112803019117013002]⟩,⟨2,30417,0x100100111102,[.raw 2 0x37df55f 16 0x139012f012d0224022304030c013002]⟩,⟨2,75343,0x2100100110100,[.raw 2 0x37df5df 8 0x139020130020304]⟩,⟨2,0x31731,0x2100100111100,[.raw 2 0x37df55f 8 0x139020304013002]⟩,⟨2,21349,0x211011001011,[.raw 2 0x3d75f75 12 0x13601350130020308013902]⟩,⟨2,0x20fff,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x2846c,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,13290,0x1110010001121,[.raw 2 0x15f7f5d 8 0x131020138020604]⟩,⟨2,50482,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13202013502]⟩,⟨2,41172,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13302013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5594.length) := [(24094,0,0),(48896,0,1),(49549,0,2),(48085,0,3),(47473,0,4),(48346,0,5),(47767,0,6),(47887,0,7),(47618,0,8),(47635,0,9),(48430,0,10),(47972,0,11),(47889,0,12),(24204,1,1),(49342,1,2),(0x13e490,1,3),(47970,1,4),(48321,1,5),(47645,1,6),(47822,1,7),(47452,1,8),(47419,1,9),(48458,1,10),(48264,1,11),(48100,1,12),(24852,2,2),(48071,2,3),(47808,2,4),(46741,2,5),(47810,2,6),(47324,2,7),(47748,2,8),(47748,2,9),(48484,2,10),(48451,2,11),(47818,2,12),(24094,3,3),(48049,3,4),(48174,3,5),(48233,3,6),(48203,3,7),(48173,3,8),(48221,3,9),(48226,3,10),(48237,3,11),(48210,3,12),(8892,3,13),(80559,3,16),(0x5c3d8,3,19),(0x51548,3,20),(0x11e732,3,25),(0x202ad,3,30),(0x1ab5e,3,40),(0x18401a,3,54),(0xc7e25,3,56),(24555,4,4),(47845,4,5),(48241,4,6),(47517,4,7),(48703,4,8),(48784,4,9),(46735,4,10),(48468,4,11),(48257,4,12),(23945,5,5),(49167,5,6),(48275,5,7),(48958,5,8),(48960,5,9),(48545,5,10),(46796,5,11),(49123,5,12),(24164,6,6),(48044,6,7),(48332,6,8),(48281,6,9),(48095,6,10),(47665,6,11),(48699,6,12),(0x427732,6,35),(0x6bb5a,6,45),(0x3eae44,6,48),(0x3aee5,6,53),(25271,7,7),(47339,7,8),(47299,7,9),(48972,7,10),(48555,7,11),(48473,7,12),(24374,8,8),(48711,8,9),(47667,8,10),(48059,8,11),(47989,8,12),(24364,9,9),(47634,9,10),(48000,9,11),(48008,9,12),(24957,10,10),(47648,10,11),(47315,10,12),(25012,11,11),(47304,11,12),(0x45f168,11,36),(25774,12,12),(0x2aa6a9,12,47),(0x7cb22,12,52),(16358,16,43),(0x6caf8,17,35),(0x68526,17,52),(0x3b083,18,24),(55699,19,36),(0x24424,24,34),(40369,24,35),(0x6e02f,24,45),(0x5ed39,24,47),(0x7dbdc,24,48),(0x2f38c,24,53),(0x3803e,24,56),(0xae794,26,36),(24565,27,36),(84927,28,36),(19155,31,31),(53265,31,32),(0x27b14,31,53),(0x5b501,32,35),(6819,32,43),(0x83f2a,32,45),(0x27bdd,32,47),(0x56ad6,32,52),(77348,35,43),(0x20307a,35,45),(0x4476f,35,47),(0x34e679,35,48),(0xa48b0,35,54),(0x302d4c,35,56),(6719,36,41),(50107,36,42),(0x20b28d,36,44),(0x3a6eee,36,45),(0x6009b,36,46),(0x1670aa,36,55),(0x1df43f,36,56),(0x16fd5d,36,57),(4256,40,43),(57927,40,54),(0x22acf,43,48),(63563,43,49),(20198,43,52),(8240,43,54),(8518,43,55),(24132,43,57),(0x327db8,45,54),(0x2b3c7,47,47),(0x28cbd0,47,48),(0xd80ff,47,56),(0x7ac84,47,57),(0xadc56,48,48),(77345,48,51),(0xc340b,48,56),(0xa09c7,50,52),(0x93e60,52,56),(0x83f2e,54,54),(0x35310,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(20985,![1,2,4,0,-1,0,0,-4,0,0,-1,-2,3]),(659,![14,21,36,0,-6,3,3,-40,2,2,-7,-16,26]),(772,![3,-6,-9,0,-12,21,8,-22,16,16,30,-35,-40]),(1504,![18,25,40,0,-31,-25,-18,14,-23,-23,33,22,-39]),(189,![6,6,-9,0,-28,21,9,36,-17,-17,28,-33,40]),(1184,![14,18,-18,0,-4,-40,14,4,14,14,4,-8,5])]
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
theorem conclusion : AffineWireTree.Solves t5594 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5594

namespace W113Vega13.C08.N5595
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5595
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5595.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x49c20,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x65d8f,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x22f77,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13202013502]⟩,⟨2,80662,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,377,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,56459,0x120011001111,[.raw 2 0x37f5f55 10 0x1380136012706013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5595.length) := [(27403,0,0),(52218,0,1),(52961,0,2),(53887,0,3),(54272,0,4),(52760,0,5),(52557,0,6),(52092,0,7),(52738,0,8),(52855,0,9),(54326,0,10),(54103,0,11),(54827,0,12),(26812,1,1),(51801,1,2),(53651,1,3),(53778,1,4),(55094,1,5),(54825,1,6),(52888,1,7),(55131,1,8),(55106,1,9),(52310,1,10),(52337,1,11),(53747,1,12),(25496,2,2),(54128,2,3),(53857,2,4),(54441,2,5),(54594,2,6),(54349,2,7),(54392,2,8),(54397,2,9),(52735,2,10),(53388,2,11),(52948,2,12),(26713,3,3),(53811,3,4),(53224,3,5),(52920,3,6),(51995,3,7),(53192,3,8),(53172,3,9),(54037,3,10),(53566,3,11),(0x352a86,3,12),(0xb8ad0,3,18),(0x444a03,3,45),(26457,4,4),(52807,4,5),(52723,4,6),(54538,4,7),(52781,4,8),(52889,4,9),(53902,4,10),(54027,4,11),(52559,4,12),(26946,5,5),(53752,5,6),(53960,5,7),(53919,5,8),(53866,5,9),(53090,5,10),(52943,5,11),(52840,5,12),(27081,6,6),(55119,6,7),(53792,6,8),(53738,6,9),(52929,6,10),(53166,6,11),(52020,6,12),(0x9759f,6,37),(0x201973,6,53),(26522,7,7),(53971,7,8),(53940,7,9),(52964,7,10),(52981,7,11),(54423,7,12),(26971,8,8),(53890,8,9),(53104,8,10),(52984,8,11),(52855,8,12),(26925,9,9),(53065,9,10),(52913,9,11),(52807,9,12),(27006,10,10),(54067,10,11),(54109,10,12),(27045,11,11),(54230,11,12),(0x365e85,11,35),(0x7503c9,11,36),(26187,12,12),(0x9ad00,13,36),(0x4fcc9,14,47),(19825,16,43),(0x69acd,16,47),(8346,16,56),(44666,17,48),(0xf8f44,17,52),(0x3a61b,18,35),(0x267ba,18,52),(0x4e298,21,52),(0x82504,22,48),(0x465d1,22,52),(77002,23,48),(30140,24,32),(10676,24,36),(9478,24,38),(0x4c6ed,24,55),(0x5a991,25,44),(0x5d96b,26,48),(0x82c64,27,36),(0x638de,27,48),(0x87a6a,28,35),(0x10d9f7,28,36),(0x24a22,28,48),(0x1dfc5,29,48),(75143,30,35),(0x59bdd,31,35),(0x4516c,32,35),(0x23766,32,45),(0x1994b1,32,47),(0xb1d4b,32,54),(0x159ac5,32,56),(0x1cb48,33,48),(372,35,40),(19058,35,41),(20258,35,43),(0x170015,35,46),(74310,35,54),(0x66cda,35,56),(45438,36,38),(13773,36,40),(44952,36,41),(24907,36,43),(0x79c58,36,45),(0x5dd19,36,47),(0xac3a4,36,55),(26210,37,43),(3841,38,47),(43113,38,54),(0x333ff,39,56),(24901,43,45),(0x1a4be,43,52),(21637,43,53),(69032,43,54),(64938,43,55),(37979,43,56),(0x15c431,44,54),(0xc53fa,45,48),(0x1d1071,45,54),(0x1cc3d,47,47),(0x1f8d6b,47,48),(0x25af10,47,52),(12372,47,53),(0x14574d,47,55),(0x103d11,47,56),(0x186d8e,48,54),(0x53877,49,56),(0x203176,50,52),(0x29b97,52,54),(0x29690d,52,56),(0xd65ae,53,54),(0x86510,54,55),(0x6ade0,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(35714,![1,-1,-4,3,-1,1,-1,3,1,1,-1,1,-3]),(1800,![9,-11,-40,26,-13,5,-5,30,5,5,-5,6,-30]),(198,![11,40,-18,27,-15,14,-25,-39,14,14,0,-16,13]),(91,![40,-33,-11,17,10,-26,-33,-20,-26,-26,27,25,21]),(2689,![12,40,37,2,-28,-17,-24,25,-17,-17,10,8,-28])]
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
theorem conclusion : AffineWireTree.Solves t5595 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5595

namespace W113Vega13.C08.N5597
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5597
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5597.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x111961e1,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1360132012f06012c02]⟩,⟨2,0x82de1ca,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x64ff87f,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13202013502]⟩,⟨2,0x36b2b4,0x1101001020011,[.raw 2 0x177dff5 11 0x13202012b192701261907]⟩,⟨2,0x5ad3286,0x1101201010001,[.raw 2 0x177ddfd 10 0x1360132012d06012702]⟩,⟨2,0x29ba545,0x1101001210001,[.raw 2 0x177ddfd 12 0x1360132012d022308012702]⟩,⟨2,0x3e10489,0x102101111000,[.raw 2 0x37dd57f 10 0x12c0201360132012f06]⟩,⟨2,0x3662017,0x1102101111000,[.raw 2 0x17dd57f 10 0x1360132012c06012f02]⟩,⟨2,0x2e7f1bc,0x110101001112,[.raw 2 0x35ddf57 14 0x13702030401360134012d022308]⟩,⟨2,0x954ecfc,0x1001010110002,[.raw 2 0x1f775ff 14 0x1360134012d0223080137020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5597.length) := [(0x69801,0,0),(0xd381a,0,1),(0xd3a1c,0,2),(0xd4298,0,3),(0xd366c,0,4),(0xd3972,0,5),(0xd410d,0,6),(0xd3d64,0,7),(0xd45a6,0,8),(0xd4164,0,9),(0xd3ba8,0,10),(0xd3d10,0,11),(0xd411f,0,12),(0x69cb8,1,1),(0xd3d0f,1,2),(0xd39b5,1,3),(0xd39c1,1,4),(0xd3c9f,1,5),(0xd3981,1,6),(0xd3e22,1,7),(0xd36b5,1,8),(0xd3fe8,1,9),(0xd3a2f,1,10),(0xd39a5,1,11),(0xd3643,1,12),(0x69dea,2,2),(0xd37ab,2,3),(0xd39a2,2,4),(0xd3e51,2,5),(0xd3808,2,6),(0xd3ce4,2,7),(0xd3795,2,8),(0xd3a59,2,9),(0xd3a7c,2,10),(0xd39ee,2,11),(0xd3922,2,12),(0x7cc86770,2,48),(0x69d96,3,3),(0xd3f4c,3,4),(0xd3c72,3,5),(0xd38f0,3,6),(0xd3929,3,7),(0xd3631,3,8),(0xd3921,3,9),(0xd3a0a,3,10),(0xd38b8,3,11),(0xd3829,3,12),(0x119e4a06,3,16),(0x337393d,3,29),(0x17597962,3,32),(0x1ac3d142,3,37),(0x3f81c6d,3,40),(0x3e1a0c5,3,44),(0x3bdebffc,3,45),(0xb661a277,3,50),(0x69cbe,4,4),(0xd3a1f,4,5),(0xd3e2c,4,6),(0xd3a20,4,7),(0xd4331,4,8),(0xd3a95,4,9),(0xd3d3c,4,10),(0xd3c8e,4,11),(0xd4302,4,12),(0x69a64,5,5),(0xd3c29,5,6),(0xd3968,5,7),(0xd3ede,5,8),(0xd3c37,5,9),(0xd3b47,5,10),(0xd3b4f,5,11),(0xd3cf5,5,12),(0x69d4a,6,6),(0xd3b0b,6,7),(0xd3632,6,8),(0xd38c2,6,9),(0xd39bd,6,10),(0xd3c09,6,11),(0xd366f,6,12),(0x2d815acb,6,16),(0x26473f25,6,29),(0x52325a8c,6,34),(0x69d8b,7,7),(0xd390a,7,8),(0xd38bc,7,9),(0xd3a96,7,10),(0xd3da2,7,11),(0xd3717,7,12),(0x6985f,8,8),(0xd3847,8,9),(0xd3a1d,8,10),(0xd3731,8,11),(0xd35bf,8,12),(0x698af,9,9),(0xd3d0b,9,10),(0xd3da7,9,11),(0xd3b39,9,12),(0x69c89,10,10),(0xd3792,10,11),(0xd3a9c,10,12),(0x69dd0,11,11),(0xd33ae,11,12),(0x21e58095,11,48),(0x69de7,12,12),(0x86425947,12,35),(0x45b59b25,12,47),(0x3318718,12,51),(0x149972f78,12,52),(0xd7fe3cb,14,32),(0x4a51eba,14,48),(0x10c194b,16,43),(0x46160c9,17,32),(0x1bab8979,17,52),(0x26a4bf5,18,32),(0x2bee6e10,22,52),(0x85b161,24,32),(0xdc78067,24,50),(0xebc4af,25,32),(0xaea19b,25,38),(0x77afa56,25,48),(0x5773836,27,48),(0x1a9bbb1a,29,35),(0x726c82,29,43),(0x3797115,30,48),(0x7bc92ef,31,32),(0x3012b71,32,35),(0xda31c19,32,45),(0x3680eba5,32,47),(0x43b9a19,32,50),(0x71c8ab7,35,35),(0x18f69d29,35,37),(0x45c0c18,35,38),(0x41a57ab8,35,47),(0x3162321d,35,50),(0x8d401d55,35,52),(0x5ca2123,36,38),(0xa3bfc59f,36,45),(0x51eb9b6f,36,46),(0x3333b1a6,36,47),(0x3990ab0f,36,49),(0x42043ff5,36,53),(0xc3f740,37,43),(0xe749a,38,43),(0x15ec80e,38,55),(0x9734363,39,54),(0x16897a,40,43),(0x1281b2e,43,44),(0x69cc95,43,46),(0xb4e707,43,48),(0x26222ef,43,50),(0x1a367e8e,44,45),(0x3d9f51f4,45,48),(0x6833a1ca,45,50),(0x5f307d7e,45,52),(0xc035fde8,47,48),(0x2bbfbf24,47,52),(0xfccb170,47,54),(0x1a09581c,48,50),(0xff6d403,48,52),(0xcff2836,48,55),(0x1a863707,50,51),(0xd635e00,52,54),(0x4a694521,52,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2b99d,![9,-4,-40,27,-7,-8,-1,33,-8,-10,-6,34,-24]),(0x262c24,![16,5,35,-2,2,-40,-12,-1,-13,-13,18,14,-17]),(0x81ad89a,![0,1,-4,0,-1,1,1,2,1,0,-2,2,-4]),(0x124174,![15,-4,-26,40,6,-2,-1,-6,10,-3,1,-10,14]),(0xb4c4f,![37,-6,-16,-21,19,40,-28,-2,-40,-34,6,-15,-6]),(0x17c6c9,![8,33,6,3,-21,-4,1,-10,9,-40,15,26,12]),(0xfd28d,![2,12,-3,10,-19,-15,14,25,-6,-1,-6,39,-40]),(0x1e458b,![6,-29,-40,10,10,9,33,-5,12,13,-14,9,6]),(0xafb67,![33,-18,-5,-22,28,8,-11,-6,-40,-1,-2,-3,-30])]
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
theorem conclusion : AffineWireTree.Solves t5597 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5597

namespace W113Vega13.C08.N5598
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5598
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5598.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x3e335,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1360132012f06012c02]⟩,⟨2,0x1a237,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x20275,0x1101201010001,[.raw 2 0x177ddfd 10 0x1360132012d06012702]⟩,⟨2,31881,0x1101001210001,[.raw 2 0x177ddfd 12 0x1360132012d022308012702]⟩,⟨2,35076,0x1102001010011,[.raw 2 0x17fddf5 10 0x132020136012f012c06]⟩,⟨2,16724,0x1101001020011,[.raw 2 0x177dff5 11 0x13202012b192701261907]⟩,⟨2,14789,0x1101001010012,[.raw 2 0x177ddf7 16 0x132020136012f012d0224022302030c]⟩,⟨2,0x1e63a,0x102101111000,[.raw 2 0x37dd57f 10 0x12c0201360132012f06]⟩,⟨2,10014,0x100101111002,[.raw 2 0x37dd57f 16 0x12d0224022302030801360132012f06]⟩,⟨2,25027,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13302013502]⟩,⟨2,39623,0x110101020011,[.raw 2 0x35ddff5 10 0x12e0224040137020204]⟩,⟨2,0x1b586,0x1001020111000,[.raw 2 0x1f7f57f 27 0x1370219330c2b022a04a6240a210a1f781e781b0a0f6e0e04f115]⟩,⟨2,70717,0x1001010121000,[.raw 2 0x1f7777f 19 0x1370219340532052f012a0a240a210c201e0f]⟩,⟨2,26132,0x110121000111,[.raw 2 0x35ddfd5 27 0x19330c2b022a04a6240a210a1f781e781b0a0f6e0e04f115013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5598.length) := [(15743,0,0),(31400,0,1),(31648,0,2),(31496,0,3),(31578,0,4),(31366,0,5),(31450,0,6),(31571,0,7),(31359,0,8),(31359,0,9),(31563,0,10),(31551,0,11),(31510,0,12),(15627,1,1),(31816,1,2),(31499,1,3),(31690,1,4),(31059,1,5),(31548,1,6),(31795,1,7),(31052,1,8),(31195,1,9),(31637,1,10),(31713,1,11),(31644,1,12),(15505,2,2),(31449,2,3),(31224,2,4),(32009,2,5),(31436,2,6),(31109,2,7),(32003,2,8),(31878,2,9),(31291,2,10),(31187,2,11),(31302,2,12),(15742,3,3),(31475,3,4),(31536,3,5),(31498,3,6),(31428,3,7),(31558,3,8),(31553,3,9),(31458,3,10),(31456,3,11),(31482,3,12),(89881,3,25),(0x4bccc,3,29),(25597,3,30),(0x126879,3,32),(0x1b7c05,3,35),(0x8e04ed,3,36),(0x9e181,3,44),(0x36a63,3,45),(0x18ea3b,3,55),(15645,4,4),(31845,4,5),(31404,4,6),(31241,4,7),(31871,4,8),(31720,4,9),(31387,4,10),(31347,4,11),(31338,4,12),(15411,5,5),(31585,5,6),(31952,5,7),(30841,5,8),(31035,5,9),(31688,5,10),(31820,5,11),(31715,5,12),(15737,6,6),(31477,6,7),(31559,6,8),(31568,6,9),(31473,6,10),(0xd2271,6,11),(31462,6,12),(0x2801c,6,14),(0x714ed,6,44),(0x2fff8,6,45),(0xe86c3,6,46),(0x65e7c,6,47),(0xef74f,6,48),(0x2966ad,6,53),(15562,7,7),(31979,7,8),(31842,7,9),(31320,7,10),(31248,7,11),(31345,7,12),(15414,8,8),(31022,8,9),(31696,8,10),(31806,8,11),(31704,8,12),(15572,9,9),(31633,9,10),(31717,9,11),(31631,9,12),(15716,10,10),(31360,10,11),(31421,10,12),(15660,11,11),(31355,11,12),(15711,12,12),(0x48920,12,43),(0x306559,12,47),(0xde35c,12,50),(0x1f041b,12,54),(0x5aa24,14,36),(0xe6404,16,36),(0x2d750,17,48),(0x85cd5,17,50),(0xa13f6,17,55),(0xfbeba,18,36),(0x20fb1,18,48),(0x5c124,18,50),(0x416bc,18,55),(0x2bb5c,19,35),(0x3974b,19,48),(0x34880,20,48),(83877,21,48),(75092,22,50),(0x4b1a3,22,55),(88116,25,45),(0x3fd64,25,48),(0x56b0e,25,55),(0x91d62,29,35),(59349,29,48),(0x2ffb1,30,35),(34297,31,35),(0x4940e,31,50),(0xf7921,32,36),(0xc00c3,32,47),(0x46e7a,33,35),(0x205c0,33,48),(0x617c7,33,50),(0xf691a,34,35),(15349,34,43),(0x36f53,35,39),(67162,35,43),(0x16ab53,35,44),(0xdd15e,35,49),(0x348167,36,44),(0x113038,36,45),(12752,37,43),(73558,43,45),(54452,43,46),(35790,43,47),(10960,43,48),(20638,43,49),(34170,43,54),(35378,43,55),(0x1bf1ee,44,45),(0xb00e4,45,48),(79280,45,55),(0x26291,47,47),(0x1b4df8,47,48),(0x29f45,47,49),(0x74d43,47,54),(63661,50,50),(0x32661,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1860,![15,3,-40,35,-12,-7,-3,18,-7,-10,0,30,-25]),(260,![8,26,-33,-3,-22,40,-5,-29,40,29,-13,-21,-13]),(18850,![4,-1,-1,1,2,0,-2,-3,0,-3,2,-2,2])]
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
theorem conclusion : AffineWireTree.Solves t5598 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5598

namespace W113Vega13.C08.N5604
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5604
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5604.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x2ef9af693b44942ae41bf8,0x110021000011,[.raw 2 0x35fdff5 26 0x13902012a01290128032614210a1f1e1a66180a140a13029815]⟩,⟨2,0x11189c888905af0712c1c0,0x1110021000011,[.raw 2 0x15fdff5 32 0x139020c0404f12f04f12c1a2b0126028e1e0a1d0a1c0a1b141a0492180aad15]⟩,⟨2,0xbd1096461b866f7832e04,0x11021000011,[.raw 2 0x3d7dff5 34 0x1370206eb393236242b012a1e1f0a1a141902f2180a1202f21102f210320f07e819]⟩,⟨2,0xaa9da23ca105a45f3b7c8,0x12010000111,[.raw 2 0x3df7fd5 8 0x12f02012c020c04]⟩,⟨2,0x88e55a55abf3fa7699bae,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x523ae00dc6d1d2c9d01b0,0x101001020011,[.raw 2 0x377dff5 28 0x136027d30052b04213220021932180217021504143010080f018c17]⟩,⟨2,0xd502e5c2d89a1775de60e,0x101001010021,[.raw 2 0x377ddfd 8 0x136020127020c04]⟩,⟨2,0x142acf43cd45a64037ce4a,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x1aeab3e658404775c32f22,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x2658454de8bd6370e917a,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x1355aa59af33717a2c336a,0x110001020011,[.raw 2 0x35fdff5 26 0x13802012a01290128032614210a1f1e1a66180a140a13029815]⟩,⟨2,0x2e8ce3a4201c40e5beeb0,0x11010001112,[.raw 2 0x3d77f57 14 0x12f020304012d02240223020c08]⟩,⟨2,0x37460d41ac23402a8aae2,0x1011010001112,[.raw 2 0x1d77f57 14 0x12f020c020306012d0224022306]⟩,⟨2,0xafa47fcb13c3f43adcafa,0x100101110002,[.raw 2 0x37dd5ff 14 0x12d0224022306012f020c020306]⟩,⟨2,0x14702c8de0a97af183ca4,0x1100101110002,[.raw 2 0x17dd5ff 14 0x12d02240223020c08012f020304]⟩,⟨2,0x8fafefa96a5f32c8e40a,0x1010010200111,[.raw 2 0x1df7fd5 12 0x12f02240223020c08012c02]⟩,⟨2,0x5063ddd58031f21016f64,0x10210000111,[.raw 2 0x3df7fd5 10 0x12f022404012c020c04]⟩,⟨2,0x302a6fd757338a4ed2c8,0x1010210000111,[.raw 2 0x1df7fd5 10 0x12f0224020c06012c02]⟩,⟨2,0xfa0b818d574592b42f60e,0x100120111100,[.raw 2 0x37df55f 29 0x3239283605352334052d022b0a220220041e2618041112103719013002]⟩,⟨2,0x4ab2e9e1cf2174ab5bca,0x1110121100,[.raw 2 0x3f5775f 32 0x4f12f04f12c1a2b0126028e1e0a1d0a1c0a1b141a0492180aad150138020c04]⟩,⟨2,0x9bed00d608a35545825c2,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0xa2c6579e6dcabda12a502,0x11020000111,[.raw 2 0x3d7ffd5 23 0x12f02143905320a2c14240a23022008181e0c0a030f13]⟩,⟨2,0x1063c7f38e36509873b7c,0x10010101112,[.raw 2 0x3df7757 14 0x12f02240223020308012d020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5604.length) := [(0x9b0a7cb47e960187767fe,3,40),(0x47a6e62d67409ec4aa1b0,3,41),(0x3d373e75a48cd0d1042bc,3,42),(0x2ccb919a343bc788b2e24,13,50),(0x3a2037957879d12c1f60,13,57),(0xf3e617bdab7f4b8edc19a,14,49),(0x70daeb3b42c25a73adbb9c,14,56),(0x5e037be95cecb79a0bf82,15,43),(0x2c1a79e3e4ff14c37b60a,15,57),(0x31d2c8168a61971888d064,16,16),(0x440294511d8bb7e1116e8,16,25),(0x4feeef8d7080a5cb2790c,16,32),(0x301a4065b9cac1a3c8f62,16,43),(0x1102bdcfbe1e8074c63aa,17,43),(0xa20fad81f9fafcf3c27d8,18,18),(0xe02aee29a96a2850805fc,18,44),(0x51361d0e0d16cf7e89444,19,25),(0x1cfe5a5dd2c1804f6e34c,19,43),(0xb212ab2292c9b36836f64,20,21),(0x518eaaaedb3ca43a6d7024,20,24),(0x1b71c97b2a45485eb07d6c,21,47),(0x174a3a6666899babb364a4,21,55),(0x172f88e8fb41beb037af50,22,25),(0x1588affb295dea3636ef5c,22,31),(0x1cd49c70d2474561546168,22,32),(0x102e19f8c8c70223c416b0,22,36),(0x2c5ae50b86c7b387e7d04,22,43),(0x47227c22a9be886e8bd906,22,48),(0x2aed4ce174fd9019ea16ec,22,51),(0x12b83675c9353007e6760,23,29),(0x2dd2f3d77ff76a0d6e0e1e,23,54),(0x114214fe14bcb6d40ebc68,24,24),(0x10588bf9a280ebd5f67d4,24,42),(0x8b7a5d7e69b141ed2674c,24,43),(0xa688a43c430ae17b07dfe,24,45),(0x110504acf88709b098f534,25,29),(0x3e171b1a6976e6d7d9256e,26,57),(0xe84e3375be19bab290cc0,28,36),(0x208b9d043329855360b1c,29,43),(0x1239d51241f23b189886f8,29,55),(0x2ae85005495686041a4e78,30,52),(0x2d82d2e5c13a884b1a3258,30,56),(0xeb26951944bb3b99b97b8,30,57),(0x149d2f48e481e0c0b54394,31,33),(0x2349e7b92073625266b95c,31,53),(0xe4c8f30f062d9fcd2c1fe,31,56),(0x2c10c0dc123dad12f92fc,32,53),(0x9e10cdc0febc34bd394,33,33),(0x190995ea899e08f9c827d4,33,52),(0x36026415ea656cacc8d960,33,54),(0x4b53a97ec63126f0c5a3ac,33,56),(0x851d589938f9359ef3aa8,34,43),(0x7005b18f8cbc261e8f13a,35,41),(0xc037b24c1f8446b40040c,36,38),(0x248800a3be7b6f84be27a,36,40),(0x1ac20f264d1b4f1c5d3744,36,41),(0x9cf1a5c156f64e965b086,36,42),(0x1818c131b438988bf256,38,43),(0x103a254678450b2ca3e94,38,55),(0x6a9033849d975016165e6,38,57),(0x7b77942e53f0e19bf6dd,40,43),(0x14cfe8c36023358545bc7,40,52),(0x54c8123aee4febf819bef,40,55),(0xb1905e4bc70f56d67923f,41,52),(0xee74be719897f6671ae2e,41,54),(0x49045a03ca188678222e0,41,57),(0x1bff0e64fe2b39dc298b0,42,55),(0x2852c6cf4a11b968b35ef,43,50),(0x6d9407618a7d05973d009,43,54)]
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
theorem conclusion : AffineWireTree.Solves t5604 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5604

namespace W113Vega13.C08.N5605
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5605
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5605.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x1f855f39388d63580ad62e,0x11011000012,[.raw 2 0x3d75ff7 14 0x1370201390131012d022402230a]⟩,⟨2,0x13a457b3b48aa0dbf200b6,0x12010000111,[.raw 2 0x3df7fd5 8 0x12f02012c020c04]⟩,⟨2,0x8e71b6e84a814a5f1e8ec,0x1102100111100,[.raw 2 0x17df55f 8 0x139020b04013702]⟩,⟨2,0x1b5f8d60719ca7d9c2bae4,0x110010001112,[.raw 2 0x35f7f57 14 0x1350201390130012d022402230a]⟩,⟨2,0x1356726fccad23a9fd0088,0x110211000011,[.raw 2 0x35f5ff5 15 0x1370136013501250424020b013902]⟩,⟨2,0xa325bf3417c0eb14aa016,0x101001210001,[.raw 2 0x377ddfd 10 0x12d0223040127020c04]⟩,⟨2,0x1aaee36e0e99df5748676a,0x101001010021,[.raw 2 0x377ddfd 8 0x136020127020c04]⟩,⟨2,0xf6f1ab7f535d73a403b7e,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x99c9f7f4bef05d14e149e,0x101001020011,[.raw 2 0x377dff5 28 0x136027d30052b04213220021932180217021504143010080f018c17]⟩,⟨2,0xc33b3693d470161b9aa3a,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0xd37c99550053db8faa340,0x1101110002,[.raw 2 0x3f5d5ff 14 0x1390137012d022402230a013102]⟩,⟨2,0x28cb66ec44d13ab3b2aac,0x1001101110002,[.raw 2 0x1f5d5ff 14 0x1390130012d022402230a013502]⟩,⟨2,0x3a54596496ab016a6caf8,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013202]⟩,⟨2,0x39d8e9167ab0cb4ff6d4e,0x1010110101120,[.raw 2 0x1dd775f 8 0x127020c04013602]⟩,⟨2,0x1d9cdd3109433e13d0438,0x10210000111,[.raw 2 0x3df7fd5 10 0x12f022404012c020c04]⟩,⟨2,0x63db911effacf47bfe25c,0x1001200111100,[.raw 2 0x1f7f55f 15 0x1390201370136013501250424020b]⟩,⟨2,0x9b624fd7dae25aade2aaa,0x1002100111100,[.raw 2 0x1fdf55f 13 0x1390201370136013501250209]⟩,⟨2,0x62662bdbffd477bbca508,0x1100100111102,[.raw 2 0x17df55f 14 0x1390131012d022402230a013702]⟩,⟨2,0x3b98243eb525afbe9ebe,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0x684271558ad6afb69befe,0x1001010210011,[.raw 2 0x1f77df5 27 0x7d3719367d32062b012901fa223c193c180a163c1002ac15013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5605.length) := [(0x10b17b7b451ec508d4ff64,3,38),(0x31f589de7ab8e86283258,3,40),(0x93afe5d4feeec028bf37c,3,43),(0xfe8fb9c2909d3f258276,13,43),(0x92dceb3f51a90123de98a6,14,56),(0x37ef3b47a49bf40502a06,15,43),(0x69e12f3eaf4ac3b220a98,16,16),(0x295fb0cd883b8210538308,16,32),(0x2ce22c95266739891b640,17,17),(0x14ee0c4115d06fba736d28,17,32),(0x34c1843bbb26cd5cf23fb6,17,50),(0x8c327556eb0bb0e9396b8,18,25),(0x7f58a0682420a1b761e08,18,32),(0x158ddc3141ace7d96c4c50,18,44),(0x1db55d121bdb93c356960,18,56),(0x284b8ca0c36434458b57a8,19,54),(0x1b8ec133bb27be19007414,20,36),(0x2ae3ce9af9e7267ed766a0,21,47),(0x1f09bc9e46d69b58b93874,22,25),(0x1770e5724c83fcfdec7f2,22,38),(0xc8dca08ae71064484dbdc,22,48),(0x282a0c1556147cb3bc3b04,23,34),(0x7acfbc95c1388d9b078e,24,40),(0x27fce72defcbf9e431672,24,42),(0xa54f4a632fa257a7e574,24,43),(0x2593cd97144505a60a3908,25,29),(0xbfafbc7e15eeb0fed64d0,25,34),(0x1319c08e7c710b824d408,25,40),(0x1c497cf7496caba91b384,25,50),(0x26258b3109f29e78a4e69a,25,54),(0x1cb88b50bf78b338584a92,26,49),(0x70d68c3a262234aa9dd1ec,28,36),(0x2670ea2818dcb9fe71474,29,43),(0xa5bac8a10e4943953cf0a,29,45),(0x20c36d4e8fb68d62b9855e,29,52),(0x12ace612192a17b31db404,29,55),(0x17d81fa4a09618ea791cea,30,53),(0x78e33d01b205007fb36ec,30,54),(0x33ebd310058875f13ae628,31,53),(0x103216b7957c1549206360,31,57),(0xc1c2c0ea306e3675f286c,32,32),(0x1cb65cf43762b8a53144be,32,45),(0x171cab6e6ba5e73df31fc8,32,53),(0x1ee7a6868b64c839f22428,33,52),(0x1420789f041ab70e37ed46,33,53),(0x212f91d2df38b5b9f0819c,33,54),(0x41f7c44811a3303c791d2,35,40),(0x9ef83c1dda7023d822078,35,41),(0x6ca01c7617e272fd5d9f8,35,42),(0x1e69ed4c8a25fa28132c86,36,41),(0xad3d48462ef0483c2aacc,36,42),(0x376010ffbb059030a8a7,38,43),(0x42d46a50d2ae3c4b18e45,38,48),(0x31c504cf508692d40ce32,38,55),(0x753a4b2583c2720ee227f,38,57),(0x26def257a954fc8113427,39,42),(0x62eeae373328501a9909,40,43),(0x1d0bb4346e0baeede2217,40,44),(0x2622c7f3c6d529170f678,40,48),(0x850331b296e7f938283d,40,55),(0x3bdd43cfa4808461c1e4e,40,56),(0x1465ce2df87b2df8d8dc3,40,57),(0x41a14b9fa50382ceea34,41,52),(0x4ff3b45167359404ea5af,41,54),(0x5a4922d29dd9f1237a6c8,41,55),(0x27c877ed3ab2c68f464a4,42,57),(0x24fb763d94b3559516637,43,44),(0x305f72f840ba0f2b565d8,43,53),(0x919dd72f70dd3a393b77f,43,54),(0x262a58e4d3d8dcd297434,43,56),(0x2c85e2abc4f8617cd6674a,47,55),(0x871b2a45830c0f5d4f2519,49,49)]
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
theorem conclusion : AffineWireTree.Solves t5605 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5605

namespace W113Vega13.C08.N5606
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5606
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5606.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x33f6b6bb1b8fe5005a1d6,0x102001010011,[.raw 2 0x37fddf5 8 0x136020138020a04]⟩,⟨2,0x44b949c0ac7b5f6bfbcde,0x101001010021,[.raw 2 0x377ddfd 8 0x136020127020c04]⟩,⟨2,0x4fcfc46bff6e735cc2118,0x101001010012,[.raw 2 0x377ddf7 25 0x136024b384b3419313230062b012832240a150a1414106415]⟩,⟨2,0x3f31c0d1746f5a764ff3a,0x1101001010012,[.raw 2 0x177ddf7 35 0x1320204bf3803a93704bf34322f302b022a0628019627281f1416141501be1005d519]⟩,⟨2,0x645e01a3af8c30d358a8c,0x11011000012,[.raw 2 0x3d75ff7 21 0x137020a380a3405320531012b0213021104100f11]⟩,⟨2,0x2cc5e5193aa6d736fcd52,0x1011011000012,[.raw 2 0x1d75ff7 32 0x1300202c538029336643502c534322c202b022a32271413281101821003a917]⟩,⟨2,0x6d278e19b591ad6d3978,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x3113de41c2ce4ca7fc230,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x275b8276722369d7f3af0,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0xaa2a7af21fa7cbc02860,0x1010210011,[.raw 2 0x3f77df5 27 0x28372836012b1e241e233222021e0219101808102d150134020c04]⟩,⟨2,0x2d4b9944e6bf732f87a56,0x1001010210011,[.raw 2 0x1f77df5 26 0x196367d30062b012901fa223c193c180a163c1002ac13013402]⟩,⟨2,0x271de6b49905ca82fa25a,0x100100111102,[.raw 2 0x37df55f 32 0x2c538029336643502c534322c202b022a32271413281101821003a917013002]⟩,⟨2,0x2322b7c486445a1afe4d8,0x1100100111102,[.raw 2 0x17df55f 21 0xa380a3405320531012b0213021104100f11013702]⟩,⟨2,0x5462d0e737667379de568,0x12010000111,[.raw 2 0x3df7fd5 8 0x12f02012c020c04]⟩,⟨2,0x177499db074e4b261e420,0x10210000111,[.raw 2 0x3df7fd5 10 0x12f022404012c020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5606.length) := [(0x18ac3a865e642a5eff7a00,3,18),(0x2927a82e55c161068c974,3,40),(0x13bcfb9eb1e9bb7f32c80,3,42),(0x7c988794b8a25ce8d50a,13,43),(0x35f4f4a1c84bf90969ff0,14,32),(0x64599f2b595d78be13f4,14,43),(0x25c00e43841fa55212aa34,15,36),(0x592fee91c5459c6ca102,15,43),(0x10273444ade5a382154000,15,53),(0x386828377f4480f2a5988,16,31),(0x9d205b964f9c0fca32bfc,16,49),(0x1c7fbd175e502a8eafba4,16,53),(0x216e30fb1fc26ec298944,17,17),(0x5890fa27eca31f9dbd224,17,25),(0x1e2b51f73f8a391f5122,17,43),(0x3316ed0da7089119a49b8,18,24),(0xa06c14b0a985fee28adc,18,43),(0xf673e5d401e08936e55e4,18,54),(0x12d7cba9107cbd584e6f0e,20,52),(0x484e16f1fcecd0de876ee,20,55),(0xf828145ddf3f0de5bc490,20,56),(0x7576e182eea8b2c49ad44,21,47),(0x3cdf2ddb2a9e6f95af09e,21,49),(0xace79131e828f07067c2,22,43),(0x562b4a785406aebd2f1a6,22,48),(0x1668c557b32751e87d6b2a,22,51),(0x1883976c16c3b4f23abe4,23,50),(0x89353778f26d916134f82,23,54),(0xdb7ecf17fc20b97fb80a,24,49),(0xdd3695883c41433993766,24,56),(0x28b11eec74bb2c6808c100,25,34),(0x48645f1486fdb8c15a8ce,25,45),(0x59829ed2c747955b26032,25,49),(0xb2af21080c9b6c987e72,26,43),(0x1b55a1c375fe409ee2a972,26,52),(0xd5c57f7cadd5c55e8b27e,26,56),(0x27cd082694d903a3f594b0,28,36),(0x1b00152926a3f565441c,28,43),(0xb28dbb038adcc098a1b5c,29,35),(0x1738c56e6350f4350a590,29,43),(0x18e918cc6c1dc63a0e9b9e,29,51),(0x126e4fe0cb4444e231b414,29,52),(0x1a9dd2857904e7ac2dd3a,29,55),(0x9f7400e9a1a4b488621fc,30,53),(0x4f5c1256082e0c72b34fc,31,34),(0xaa9df5be0f447a54a28e,31,47),(0x11adc5677df8027e7375c,31,50),(0x1e109a9548c5a0a32c83a4,31,54),(0xbdb4a527ab6ff74f3a0,32,42),(0x1ef6c0a52a112fea74989a,32,52),(0x24713d1cae48a7a54500a,32,53),(0x22e8d4208fe7e3acf01d8,33,35),(0x5bce23a6e67c7fa78ea34,33,53),(0x1856174661dade7d36f182,33,56),(0x16d5310b5e04355926f5c,35,38),(0x1c1d3c08bf01ba7309b7a,35,40),(0x8e1e3a3b13ccfdbd4c00,36,38),(0x1cfdceb0fccc39561d36a,36,40),(0x203f4086115618da9b5c,36,41),(0x39cdfdb1d614dfafd60ac,36,42),(0xd7e4abbb7925ab6d0fa,38,38),(0x3609946a21a0808eb338,38,43),(0xcc6399202ad6df0a2f4c,38,45),(0xa4ff425e9bd483152a28,38,52),(0x15212fa468ce23784da49,38,55),(0xc223e86c0b5dfd142b29,38,56),(0x90257ee8f722061557b5,40,51),(0x3a68522b478faa61b06,40,54),(0xad34824c43c7a4b61885,41,52),(0x14935e78f68da0612ed33,41,56),(0x6a878713667c6aa7f28b,42,51),(0xb1cfe80c87b9fa451999,42,53),(0x7b21e3d4af34fa1babff,42,54),(0xbbd74a5add64e6680e0,43,43),(0x1d9717a0c4c9089d91e56,43,53),(0xc3206caddbfbb1f19896c,47,55),(0x4f9a81be9cae66493b838,48,48)]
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
theorem conclusion : AffineWireTree.Solves t5606 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5606

namespace W113Vega13.C08.N5607
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5607
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5607.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,66321,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013702]⟩,⟨2,95387,0x100100111102,[.raw 2 0x37df55f 16 0x137012f012d0224022302030c013002]⟩,⟨2,0x2def4,0x2100100111100,[.raw 2 0x37df55f 6 0x13702013002]⟩,⟨2,0x3e8f6,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,69648,0x1101201010001,[.raw 2 0x177ddfd 10 0x1370130012d06012702]⟩,⟨2,0x1b4ab,0x1101001210001,[.raw 2 0x177ddfd 12 0x1370130012d022308012702]⟩,⟨2,0x320c4,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1370130012f06012c02]⟩,⟨2,7467,0x1001012010011,[.raw 2 0x1f77df5 6 0x13302013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5607.length) := [(14911,0,0),(30777,0,1),(30776,0,2),(29833,0,3),(29644,0,4),(30045,0,5),(29962,0,6),(29607,0,7),(29790,0,8),(29804,0,9),(29859,0,10),(29874,0,11),(29966,0,12),(14949,1,1),(29901,1,2),(29882,1,3),(30567,1,4),(29908,1,5),(29903,1,6),(29606,1,7),(29859,1,8),(29899,1,9),(29822,1,10),(29759,1,11),(30041,1,12),(14967,2,2),(29896,2,3),(30688,2,4),(30338,2,5),(29986,2,6),(29285,2,7),(29778,2,8),(29763,2,9),(29673,2,10),(29703,2,11),(30218,2,12),(0xd14da,3,3),(29872,3,4),(30146,3,5),(30073,3,6),(30097,3,7),(30136,3,8),(30091,3,9),(30070,3,10),(30078,3,11),(30112,3,12),(0x73ea4,3,16),(0x189399,3,24),(0x59b346,3,34),(0xdfe74,3,35),(54427,3,40),(0x1edfba,3,44),(0x4c21be,3,48),(0xa2a9e,3,50),(0x411b31,3,54),(14793,4,4),(29662,4,5),(29867,4,6),(29998,4,7),(29981,4,8),(29977,4,9),(30010,4,10),(29942,4,11),(29739,4,12),(14437,5,5),(29762,5,6),(30320,5,7),(30660,5,8),(30618,5,9),(30389,5,10),(29793,5,11),(29833,5,12),(15001,6,6),(30106,6,7),(30224,6,8),(30215,6,9),(30154,6,10),(29973,6,11),(30049,6,12),(0x2ac86,6,47),(15349,7,7),(29925,7,8),(29946,7,9),(30112,7,10),(30424,7,11),(29933,7,12),(14962,8,8),(29891,8,9),(29959,8,10),(30157,8,11),(30268,8,12),(14949,9,9),(29937,9,10),(30183,9,11),(30279,9,12),(15010,10,10),(30167,10,11),(30121,10,12),(15053,11,11),(29905,11,12),(15119,12,12),(62242,12,43),(0x29f691,12,48),(10176,13,43),(0x1efd3,13,54),(423,14,43),(0x1fb9a,16,24),(0x23fa2,16,36),(0xcbc09,16,54),(14862,19,24),(80274,20,24),(0x8c0f6,20,35),(89873,22,24),(10778,22,43),(56160,24,26),(0x71850,24,34),(0xb25d4,24,35),(0xb9406,24,44),(0x33441,24,50),(0x3b6cc,24,54),(0x99544,24,55),(93829,25,32),(55259,25,39),(12287,28,43),(42469,29,36),(0x1f054,32,35),(0x7925a,32,36),(21860,32,45),(0x634d3,32,48),(0x7993f,32,53),(0x4a0bb8,34,36),(0x23b88,34,51),(0x21981,35,35),(0xb7926,35,39),(35836,35,43),(0x572a4,35,44),(0x23130d,35,48),(0x108277,35,52),(0x2f0445,35,54),(0x192fa1,36,39),(0x73af86,36,44),(0x2977e,36,45),(0x22153a,36,47),(0x32bd97,36,53),(0x670070,36,55),(39525,37,43),(6131,38,53),(0x303496,39,48),(2357,40,43),(32783,40,54),(6357,43,44),(14854,43,48),(0x1a46f,43,50),(0x28ba7f,44,52),(0x23cf9d,44,54),(0x2d9353,45,51),(0xcb0bb,45,52),(0x4f758,47,47),(0xb1406,47,52),(0x1aac93,48,51),(0x557a9,48,55),(0xe16af,51,53),(0x2abbb,51,54),(0x1535a2,52,53),(0xe9a03,53,53),(0x9de99,53,54),(0x187050,53,55),(0xee386,54,54),(0x7744e,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(35564,![1,2,3,0,-1,0,0,-4,0,0,-1,-2,2]),(812,![14,20,32,0,-7,5,3,-40,4,4,-6,-19,20]),(13721,![0,1,1,0,1,-2,-2,1,-2,-2,-1,3,4]),(1196,![6,1,12,0,-7,-40,-10,9,16,16,10,-8,-10])]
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
theorem conclusion : AffineWireTree.Solves t5607 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5607

namespace W113Vega13.C08.N5611
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5611
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5611.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2e17255cad19947f7e328,0x110020000111,[.raw 2 0x35fffd5 10 0x1390201360133012c06]⟩,⟨2,0xec7be62e897f3e6f3028,0x210010000111,[.raw 2 0x3df7fd5 8 0x13902012c020c04]⟩,⟨2,0x994604ff3107d9d78a20,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0xe9a5fb095026cbcc9878,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x93c4a83996f8596710b0,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013602]⟩,⟨2,0xc61580161a4e44673b98,0x2101001010011,[.raw 2 0x377ddf5 6 0x13202013602]⟩,⟨2,0x127de8425b4362a8d24b0,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0xedd36f3217433c94ff80,0x1101001010012,[.raw 2 0x177ddf7 16 0x1320201370236012f012d022402230c]⟩,⟨2,0x2e65fad3d6af27ea00f0,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,0x64e08e41a02f8606a048,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x71a5ed47a8e2b53e2528,0x120101111000,[.raw 2 0x37dd57f 12 0x1380136012c06012f020c04]⟩,⟨2,0x12b477b9a20dada765660,0x110001020011,[.raw 2 0x35fdff5 26 0x13802012a01290128032614210a1f1e1a66180a140a13029815]⟩,⟨2,0x405fd43633c9e4ec4cd0,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0x2969bfcbfc3fd6e81c60,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x2456bfc7c9cc00b0a3e0,0x101101010002,[.raw 2 0x375ddff 16 0x12d0201370136012f02240223020c0c]⟩,⟨2,0x3c911e7408ab66e18b68,0x1010010101112,[.raw 2 0x1df7757 16 0x1370136012f02240223020c0c012d02]⟩,⟨2,0x2ef8a528243fe53517c0,0x110102101100,[.raw 2 0x35df75f 6 0x13402013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5611.length) := [(0x17e78867061930bc5190,13,43),(0x1cda966904418f3084430,14,51),(0xbc8aeab92ec9fa44dced8,14,56),(0x1a427f032243a7b6b0c78,14,57),(0xbce70ecedc72ee7df900,15,57),(0xe94ad6dbb5b1f29f2b80,16,16),(0x349a02e0d8564fe889c10,16,35),(0x48ccaf00c6b3a09261f4,16,43),(0x1d37fe567677a419e9c78,16,49),(0x2282b29392f059da34b78,16,52),(0x1507bdb8f6e76c2bb8d40,16,57),(0x3cabb34070a82072c58a0,17,24),(0x425d9660b9830e6f146f8,17,56),(0x22902634302222d81ef0,18,18),(0x3075d9ff63d8c8cda148,19,50),(0xcd1e3c30b97d8f510d7d0,20,48),(0x41a5787017dd8ffbfa8c0,20,52),(0xca1b5801d726c8bdee20,21,24),(0x259b890a8a60d9f7043b0,21,44),(0x1ee168717b781fad87dd0,22,36),(0x1f7fc2d08b1cab2c9658,23,45),(0xaff28e40a3f71da6c0f0,23,47),(0x32b9b67cc321aadf018b8,23,48),(0x106efb90af52db8aae420,23,55),(0xac8e9b231af0b9f31290,24,24),(0xbd868721976259e9670,24,38),(0x335fe923c9d841d844d2,24,43),(0x377b9f50a96bcc3d70190,24,48),(0x54c88f958878a2f51118,24,51),(0x3fe1928b772d3cf3e4de0,24,54),(0x129f1fc57cddd6e469990,25,25),(0x22f9685c95c9e25d5f98,25,45),(0x3e444829c1feb6fd5bbf8,25,47),(0x19f5b33ba884a1b6edb38,25,55),(0x167e8bb639c404b743630,26,36),(0x139467371c6a61c76d790,26,56),(0xba3e4d4da51660e35d00,27,48),(0x1143856fab7236c7b3bb8,27,51),(0x20ce1c23704bd99d40518,28,48),(0x2a84a094a358820e92ae8,28,55),(0xcef8b032280048122d0,29,43),(0xc9a369e9d95677ae2618,29,45),(0xb57d7d89b44533c70170,29,47),(0x7729f03402cdcdefd518,29,48),(0xc5298cce29e1e7c6e430,30,31),(0x13daf64aa25e151caa968,30,52),(0x1399429c8f30ff7d7ed88,30,55),(0x179175cd8e056ac02008,31,44),(0x6bfcd3e158f1ada7740,31,55),(0xdb73ee1171c68a1a1cd0,32,32),(0x20a5aa530875127cb2c58,32,55),(0x2a282a2e7c2d87795a668,33,55),(0x90dd1e0501eece867b30,35,40),(0x854ecab2ecc6df1ba258,36,38),(0x73ac1ae58eb2076988a0,36,40),(0x158218d278cbaf2676088,36,41),(0x281fde1250b7099a823,37,43),(0xa37b9b11013c688ad3,38,43),(0xd03e778e344fad20b7c8,38,47),(0xe709463124834c7a9598,38,51),(0xf6e547d1d645006ebac4,38,52),(0x12503e2ecf3aae6639ec,38,57),(0xd481b107fbe31391152,40,43),(0x19b2b3389ede60193dc8,40,48),(0x475385c153320e66bce4,40,55),(0x1366a241e38ce86811,41,43),(0xd7514f507797b4a0c58,41,50),(0xd4b8ff39ae76e362152c,41,52),(0x6e8dcd54827865ce47c,41,55),(0x11b265199a3ef89e7708,42,48),(0x5e2ac1e5001f944e7bc0,42,55),(0x8ff62b61890e347b71a2,43,44),(0x9326282581a76df5fd96,43,48),(0x717aebed126558d0b629,43,56),(0x56a9d7d788a7f5409f338,57,57)]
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
theorem conclusion : AffineWireTree.Solves t5611 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5611

namespace W113Vega13.C08.N5612
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5612
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5612.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x49e48380f078a690b419e6,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,0xaf1841c01f3dfa786e5b2e,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0xc9dad91f7366c42c1b1d0,0x1110010001112,[.raw 2 0x15f7f57 14 0x131020139012f012d022402230a]⟩,⟨2,0x45e51ae18765ea88ecc91c,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x343bdba2896c82a1ef1b2e,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013602]⟩,⟨2,0x2b5978f123ec91d48e69c,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x65e2101e1f00e848372488,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013902]⟩,⟨2,0x1278c5133f9dfd4c476c6c,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013202]⟩,⟨2,0x7d38098e14623c0ed2eb6,0x12110101100,[.raw 2 0x3dd775f 10 0x136012f012c06013202]⟩,⟨2,0x96f76eb6a308dbee795f2,0x1101110002,[.raw 2 0x3f5d5ff 14 0x139012f012d022402230a013102]⟩,⟨2,0xcc80304fb7951c0c8c158,0x10110101102,[.raw 2 0x3dd775f 16 0x1370236012f012d022402230c013202]⟩,⟨2,0x2245b1f37681e3ba5da270,0x112010000111,[.raw 2 0x35f7fd5 8 0x12f020b04013902]⟩,⟨2,0xe142eaa1900a08ab70fd6,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x1693f009237e40ad688188,0x120101111000,[.raw 2 0x37dd57f 12 0x1380136012c06012f020c04]⟩,⟨2,0x1bd53275f2f3fbb3b8667a,0x1001012010011,[.raw 2 0x1f77df5 6 0x13302013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5612.length) := [(0x7d6bdd313ed7afe12f608,13,43),(0xb93414705e14d1c8b38dd0,14,24),(0xfd6731e8ca7a5addb7708,14,50),(0x2fefd46f8bb3aabbedaa2c,14,51),(0x4b1fc9e716d67c5d259b8e,14,55),(0x24c25ed0212f8e266cbf7ac,14,56),(0x2118d8717374af00dc0698,16,22),(0x4fd6ba31e286333125d6b0,16,35),(0x373e7521259cc645b9ada,16,43),(0x3765355d52cf113f6ff530,16,49),(0xe559df5a614b0fbcd0eb74,16,52),(0x1664800a7217a34e3fb10c,16,53),(0xd16aa5da487a9819c7d7fc,16,54),(0x8fc4674cbf8b747e8940cc,17,24),(0x1f92d87092c4605b46c2a2,17,45),(0x238679fe2529fac18ded642,17,56),(0x12dd30573204d8744698bc,18,25),(0xd1d27999e0a0a677e836c,18,35),(0x497bf1354f9a40dc265348,18,55),(0x272e7b1a353a4f1b8b4c4,18,56),(0x2163e94819599aafe4c870,19,35),(0x5a714d54051297075e4ca,19,55),(0x6cc254cfe6e418e5697572,20,48),(0x518fba5c327723651ea30,21,24),(0x1a2e6e071b9c13f180d1722,21,47),(0x85a68289ec7bd4deb68d8,23,35),(0x5d92c4598ba2be162485f4,23,47),(0x4db8e5f7af518536f94b6,24,43),(0x19269a16a4ff2e9b88d7c8,24,54),(0x1a05d3e9e5cbb4fad2cdf58,24,57),(0x256de823d1744c08db68c8,25,25),(0x1a21a0140ab97ea56e690,25,42),(0x10f42644139a584c08263b2,25,45),(0x42526938a1408c1cc3328,25,55),(0x2b06e34944166ae2302ce8,28,56),(0x29618c818f1d58f16586b6,29,50),(0x60652a716bf839bbd77354,30,35),(0x205b0d3208938363fb81b8,30,52),(0xaee84ded4a5c79f6612332,30,53),(0x68107bd9b5211c20c06382,30,55),(0x86241706e0d9ba202c376c,31,35),(0xe5d4bdbf6b97940a0e2d54,31,45),(0x798d6bf120d65c5ea30078,31,53),(0x2cb091ec3048fa9458a72e,31,55),(0x108c7cf0f58b568df577be,31,56),(0x160b30a672f8124f1b01524,32,45),(0x1b6c0ab784d481c1255928,33,35),(0x6d6b03e6a8196e81a140fe,33,45),(0x3377decded299b7c3646fc,33,47),(0x459c8c28d2f912e070e7ec,33,53),(0x29054aaef0ac18a454d86,33,56),(0x406423f074ea5ae3ef541a,34,43),(0x9e5c6013d3773902a8e4a,35,41),(0xcb92c3bbea73569e4884c,36,40),(0x2e182c02b3011376adc7f0,36,41),(0x2f45e510980f055535e87a,36,42),(0x1c12d3d9c53254caf8830,38,43),(0x1be00258f339006d42e6b3,38,47),(0x386e840dd333aa7056b8e1,38,51),(0x397b85fc7861fc8a540220,38,52),(0x206560affec4f8a6db7aa,40,43),(0x7c1c08db14204a9699291,40,48),(0x209f6fb9574cf140d775da,40,57),(0x8d6d214d382718938c7c5,41,48),(0xc0973707fa78b5afd014b,41,52),(0x17d57b926372693a1e55f9,41,55),(0xa950229d1fcc1bc72d856,42,47),(0x17ccfcca1ea1fd903f7fb,42,55),(0x89f494f4c281471bfd5a3,43,49),(0x30f17abea792ad75e0c94c,43,50),(0x252a60a8c3f947656d8af4,43,53),(0x1365bbf8305918304442de,43,56),(0x22305da83761402ccfeafbf,44,52),(0x7ada257f47925068bcb781,45,55),(0x18d20fb2807219de70a8068,47,48),(0x1fe40b13b70c8399b0d8de3,47,57),(0x2c06b733a289bfe654e143,55,55)]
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
theorem conclusion : AffineWireTree.Solves t5612 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5612

namespace W113Vega13.C08.N5613
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5613
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5613.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x32adb223febd9f98,0x2101001010011,[.raw 2 0x377ddf5 6 0x13202013602]⟩,⟨2,0x11c2c0e44ad0f7f0,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x6240e095b04028,0x1101001020011,[.raw 2 0x177dff5 11 0x13202012b192701261907]⟩,⟨2,0x98ad37f3348a48,0x1001010210011,[.raw 2 0x1f77df5 8 0x133022204013402]⟩,⟨2,0x82a91a782ebe7e8,0x1001012010011,[.raw 2 0x1f77df5 6 0x13302013402]⟩,⟨2,0xf98f084dd6aeca8,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1360132012f06012c02]⟩,⟨2,0x1094d5397ce8a50,0x100101111002,[.raw 2 0x37dd57f 26 0x193832371934192d012b012801962464234b1101360132012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5613.length) := [(0x3e036634eef03078,12,47),(0x1c6dfbba6869f750,14,32),(0xa23c6f97c48fc0,14,43),(0x46176b28c9f6ef40,14,51),(0x4a98d5a8674f20e0,16,36),(0x5dd3af45dca02f0,18,35),(0x49f9dcb11b4eb5f0,18,36),(0x139ad5b571ccba0,18,43),(0x31326b8dd76da6d0,18,55),(0xc6b37ed90faf4b0,19,36),(0x6459fe1b2e1e9c8,20,43),(0xde82a7273e15ebea,20,48),(0xaa417f2cb4751f88,20,56),(0xb8f7e16b0a34f00,21,47),(0x502d5b31e8ed8df0,21,50),(0x1ce5b07b03c7ac0,22,43),(0xbce00d64c8a1ab8,22,50),(0x1626683506225c10,23,35),(0xf362caf91d8a600,24,48),(0x3201adf3162a5a40,24,50),(0x43850ae09917b608,24,52),(0x36bf123269a120e0,24,54),(0x44892b7189fd9e10,25,35),(0x12334e97473116f0,25,45),(0x1a8d666166ca3e8,25,48),(0x2c49c91c5a87130,25,52),(0x1965c70f66bd2f70,25,53),(0x2e23d5ba587a04d8,25,55),(0x12de284bf8199d78,25,56),(0xa0698eca7712bf8,26,48),(0x9f2b819440e1930,26,50),(0x150a6d1a1a19e860,27,35),(0xb66a8e37255ea90,28,35),(0x1945d047d866cc0,29,43),(0x119960ad1b6a72b8,29,48),(0x532c551b40d0d3a8,29,52),(0x3b493ba276780540,30,35),(0x315b039a14c158e8,30,45),(0x48aca8840c10c4f2,30,48),(0x4353f3d63ffcd00,30,50),(0x2b38db11fc9de458,30,53),(0xbf86b21ef911308,30,55),(0x274551a56b7a36d0,31,35),(0x13a1e6d39bbcbd20,31,50),(0xe3b4e71fc6af9e0,31,55),(0x20e21c4107b3f8,32,38),(0x1117e79c3e4afc00,32,52),(0x5a60bf6b7de9bf70,32,56),(0x95cf83cac664af8,33,47),(0x1221f3ddb6f2b69a0,34,36),(0x1aaa85b4b293948,35,38),(0x1568b46b054d560,35,40),(0x5abe0f808fb5620,35,42),(0xdd562231ce000b8,36,42),(0x36af79fceed04760,36,45),(0xe0dac9f20b558bc8,36,53),(0x699d6826fdd3e698,36,55),(0xcf4380fd069308,38,43),(0x34a38f88c632da0,38,51),(0x2496cbc2090f0d0f,39,48),(0xd7312b2184431f78,39,52),(0xb43f01553a9b5a6c,39,56),(0x1be259f77d2958,40,43),(0x1b8883096914c28,40,51),(0x483662d71a26fc,40,55),(0xc38a17e9632320,41,48),(0x5b6dec5132c9c,42,43),(0xf13201942b11f0,42,55),(0x7b204c2a88a550,43,43),(0x16e4b8eda5abd3c,43,47),(0x7df96ff0c6bb519,43,48),(0xa93cca6bbe4c0d8,43,54),(0x4620c7358b55b2e0,45,45),(0x190e4b88338a36d68,45,51),(0x13c119630a6e39c0,45,53),(0x27859567119323d4,45,55),(0xcde8214fe22802a8,46,52),(0x4887cf76dbcada68,47,47),(0x70d4fa7018dce9c,47,48),(0x27db6d2039182d50,47,49),(0x32389aa0765ce3bc,47,52),(0x7c69a5d952f43dac,47,54),(0x9552ba86254f808c,50,53),(0x277d0532fab2808c,52,55),(0x3b5859a748c95cd4,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t5613 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5613

namespace W113Vega13.C08.N5614
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5614
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5614.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x31f53,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x19f1b,0x2101001010011,[.raw 2 0x377ddf5 6 0x13202013602]⟩,⟨2,94128,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x1320201370135012c06]⟩,⟨2,63261,0x1101201010001,[.raw 2 0x177ddfd 10 0x1360132012d06012702]⟩,⟨2,0x2ee6b,0x1101001210001,[.raw 2 0x177ddfd 12 0x1360132012d022308012702]⟩,⟨2,0x441a7,0x1210010000111,[.raw 2 0x1df7fd5 10 0x1370135013206012c02]⟩,⟨2,24510,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x1330201370135012c06]⟩,⟨2,36150,0x210010001111,[.raw 2 0x3df7f55 10 0x1350201370132012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5614.length) := [(950,0,0),(1568,0,1),(1375,0,2),(1074,0,3),(1854,0,4),(1076,0,5),(1424,0,6),(880,0,7),(844,0,8),(945,0,9),(953,0,10),(1528,0,11),(508,0,12),(572,1,1),(1406,1,2),(521,1,3),(2037,1,4),(1840,1,5),(1228,1,6),(999,1,7),(1154,1,8),(656,1,9),(859,1,10),(1562,1,11),(1289,1,12),(0x5ed8e,1,24),(0x1d3531,1,45),(0xd1914,1,48),(625,2,2),(1552,2,3),(1206,2,4),(1273,2,5),(733,2,6),(1321,2,7),(1441,2,8),(1588,2,9),(1535,2,10),(815,2,11),(2323,2,12),(210,3,3),(1123,3,4),(901,3,5),(1524,3,6),(1673,3,7),(1754,3,8),(1945,3,9),(1706,3,10),(716,3,11),(1567,3,12),(0x1be482,3,25),(0xac043,3,29),(0xde6ef,3,44),(0x20e460,3,48),(0x1ed549,3,55),(363,4,4),(675,4,5),(920,4,6),(1309,4,7),(1297,4,8),(1450,4,9),(1704,4,10),(840,4,11),(1527,4,12),(883,5,5),(1093,5,6),(1649,5,7),(1509,5,8),(753,5,9),(1480,5,10),(1558,5,11),(1874,5,12),(782,6,6),(1594,6,7),(1657,6,8),(1797,6,9),(1555,6,10),(1082,6,11),(802,6,12),(0x28bb24,6,46),(561,7,7),(1493,7,8),(1721,7,9),(1240,7,10),(1364,7,11),(1058,7,12),(624,8,8),(1223,8,9),(1210,8,10),(1786,8,11),(1076,8,12),(809,9,9),(1475,9,10),(1475,9,11),(1069,9,12),(0x4eaecb,9,51),(551,10,10),(1511,10,11),(1192,10,12),(422,11,11),(1480,11,12),(0x44306,11,43),(1406,12,12),(0x24fd90,12,51),(0x3017c,13,36),(4783,13,43),(0x3fbd6,13,47),(0xd5b42,13,52),(366,15,43),(91897,20,24),(14469,23,43),(76344,24,39),(22432,24,43),(0x5dbbe,24,48),(95128,25,32),(19187,25,35),(2473,25,43),(0x4dfed,25,48),(0x56266,25,50),(41602,29,35),(0x44857,30,35),(39985,30,47),(0x95dfd,32,45),(0xcb701,32,47),(0x22dcf1,34,48),(0xf014e,35,36),(28588,35,43),(0x1486f8,35,45),(0x141df5,35,46),(0x70925,35,47),(0xb79a5,35,50),(0xbdfaa,35,51),(0x7dd63,35,53),(0x180c04,35,55),(79145,36,38),(0x29093d,36,45),(0xa419f,36,47),(0x118b41,36,48),(0x21d93b,36,53),(2285,38,43),(34817,38,47),(16773,38,51),(3864,40,43),(21870,40,50),(10456,43,44),(19966,43,45),(78004,43,50),(908,43,51),(0x118f5a,44,47),(0x13ae4e,44,50),(0x3dfdd3,44,52),(0x52383,45,47),(0x16b605,45,48),(0x1c593b,45,50),(0x90270,45,51),(43824,46,52),(0x179902,47,48),(0xa3463,47,51),(0x29176,47,55),(31612,48,50),(0xdd0ad,48,51),(0x182701,48,53),(0x22be96,50,51),(0x119e53,50,53),(0x50f65,51,52),(0x1b8ddb,51,55),(0x86ae4,53,53),(0x1c99b,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1214,![11,6,-9,17,-6,12,-22,-40,15,24,9,-27,18]),(931,![4,-30,-12,35,14,-29,23,3,0,39,1,-11,-40]),(3605,![1,1,-2,-1,-1,1,2,1,1,-1,0,1,-4]),(2417,![6,11,-23,-13,-13,9,17,8,7,-10,-4,13,-40]),(2054,![7,14,8,8,-3,-12,-5,16,-14,-40,6,25,12]),(334,![15,17,-26,40,-9,-10,-11,5,0,12,5,-10,-2]),(2157,![18,13,-13,-40,-24,-9,-17,13,16,-2,18,-24,22])]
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
theorem conclusion : AffineWireTree.Solves t5614 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5614

namespace W113Vega13.C08.N5615
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5615
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5615.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x67cf3,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x2293f,0x1101001210001,[.raw 2 0x177ddfd 12 0x1350131012d022308012702]⟩,⟨2,0x1983a,0x1101201010001,[.raw 2 0x177ddfd 10 0x1350131012d06012702]⟩,⟨2,11830,0x2110010001111,[.raw 2 0x35f7f55 6 0x13102013502]⟩,⟨2,52732,0x102101111000,[.raw 2 0x37dd57f 10 0x12c0201350131012f06]⟩,⟨2,0x1e5e4,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13502013102]⟩,⟨2,24304,0x1002101111000,[.raw 2 0x1fdd57f 10 0x135020304012f020b04]⟩,⟨2,66236,0x1110010001112,[.raw 2 0x15f7f57 16 0x131020135012f012d0224022302030c]⟩,⟨2,39077,0x110210001111,[.raw 2 0x35f7f55 23 0x531142f142d052c012b0a1f021410101e032d13013502]⟩,⟨2,10093,0x1001012010011,[.raw 2 0x1f77df5 6 0x13302013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5615.length) := [(4511,0,0),(8290,0,1),(7338,0,2),(7497,0,3),(8258,0,4),(7958,0,5),(7421,0,6),(7602,0,7),(8106,0,8),(7860,0,9),(7618,0,10),(7050,0,11),(7919,0,12),(3784,1,1),(7462,1,2),(7415,1,3),(8588,1,4),(8097,1,5),(8003,1,6),(7806,1,7),(8267,1,8),(8190,1,9),(7650,1,10),(7376,1,11),(7903,1,12),(0x17f53e,1,48),(4463,2,2),(7574,2,3),(8470,2,4),(7822,2,5),(8576,2,6),(7809,2,7),(7935,2,8),(8276,2,9),(7959,2,10),(8023,2,11),(7671,2,12),(3714,3,3),(8044,3,4),(8329,3,5),(8025,3,6),(7607,3,7),(8656,3,8),(8772,3,9),(8022,3,10),(7086,3,11),(8535,3,12),(0x4c660,3,13),(0x22731d,3,24),(0x1c5329,3,35),(61303,3,38),(0x1684a2,3,47),(0x397a02,3,48),(3748,3,50),(0x104305,3,53),(3847,4,4),(7745,4,5),(7844,4,6),(7907,4,7),(7649,4,8),(7643,4,9),(7981,4,10),(8081,4,11),(7709,4,12),(4015,5,5),(7987,5,6),(8237,5,7),(7892,5,8),(7804,5,9),(8069,5,10),(8423,5,11),(7983,5,12),(4279,6,6),(8244,6,7),(7857,6,8),(7876,6,9),(7961,6,10),(8605,6,11),(7507,6,12),(0xefe0d,6,44),(0x1c5ebd,6,46),(0x2cf365,6,47),(4026,7,7),(8351,7,8),(8288,7,9),(7835,7,10),(7765,7,11),(7934,7,12),(3812,8,8),(7570,8,9),(8171,8,10),(8737,8,11),(7997,8,12),(3847,9,9),(8319,9,10),(8747,9,11),(8170,9,12),(75791,9,43),(4067,10,10),(7798,10,11),(8374,10,12),(3649,11,11),(7934,11,12),(68067,11,43),(4411,12,12),(65501,12,24),(0x1630fb,12,47),(0x67b6f,13,35),(9795,13,36),(16784,13,43),(0x80587,13,52),(0x1d088,14,32),(0x38bf8,14,39),(25302,14,43),(0x2b267,14,47),(29332,15,43),(0x2aee7,16,35),(45846,18,43),(23206,18,53),(0x18d4a,20,50),(13696,22,43),(56103,22,50),(0x2d08d,22,53),(43033,23,47),(42941,24,32),(0x922fa,24,35),(0x231da,24,39),(1536,24,43),(0x48052,24,47),(0x43d30,24,48),(0x3225e,24,50),(0xb39b5,24,53),(0x3a666,25,50),(1183,26,43),(0x33d4d,29,35),(0x66945,32,35),(0x10f405,32,45),(0x545ff,34,48),(0x648da,34,51),(0x1912e1,34,53),(1766,35,43),(0x285e1f,35,47),(0xaeb53,35,49),(1163,36,38),(0xe68d9,36,44),(0xa631d,36,45),(15593,37,43),(493,38,43),(91765,38,51),(4924,40,51),(0x1a71d,43,50),(0x283b4,44,48),(0x1392ed,44,50),(0x2f8b67,44,52),(0xdad7d,45,47),(0x2f7d1a,45,51),(0x4abfe,46,50),(0x3fff6,46,51),(0x1bf979,47,48),(0x907e8,47,49),(16001,47,51),(0x5433f,48,50),(0x1b8042,48,53),(0xcbfe0,49,53),(37326,50,50),(0x11f811,50,51),(65299,50,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1279,![2,16,-15,-20,-9,15,22,21,10,-13,-22,10,-40]),(50401,![2,1,-4,1,-2,1,-2,0,1,0,0,-1,2]),(379,![16,8,-40,13,-16,9,-23,2,9,1,4,-11,24]),(0x1f936,![1,-1,-3,0,-1,0,3,1,1,0,0,1,-4]),(2668,![19,20,10,37,-8,-15,-11,15,-30,-29,8,40,-5])]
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
theorem conclusion : AffineWireTree.Solves t5615 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5615

namespace W113Vega13.C08.N5619
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5619
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5619.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x64041176b635f1d3c2aa,0x1102001010011,[.raw 2 0x17fddf5 29 0x132020196337d307d2f4b2c012b012819270a20141e3c180a1701c817]⟩,⟨2,0x8e04a267481551501720,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x23a5db16f21e77b51dab2,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013302]⟩,⟨2,0x33cf7d350201585676d6,0x1021011010011,[.raw 2 0x1f75df5 23 0x19343230012b01260a210a190a180a140a0d4b13013302]⟩,⟨2,0x10fdac3eca753114046a4,0x110001020011,[.raw 2 0x35fdff5 26 0x13402012a01290128032614210a1f1e1a66180a140a13029815]⟩,⟨2,0x51a827d97b9988f58096,0x102100111100,[.raw 2 0x37df55f 23 0x28332832192f192c012b081e1018021102102d13013002]⟩,⟨2,0x15de3f7e4f4bf288e6b82,0x1101001210001,[.raw 2 0x177ddfd 23 0x193664331932192d012b012628190a0e320c4b13012702]⟩,⟨2,0x1b0c64ec584b662c8c6a,0x1101001012001,[.raw 2 0x177ddfd 6 0x13602012702]⟩,⟨2,0x14fa0108d23ddd7230ffc,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x32173bcdd99bc241be2fa,0x120100111100,[.raw 2 0x37df55f 23 0x1e33192e012b0c20021d021a0a180a10020f3c13013002]⟩,⟨2,0x161f9d773bd382f9d908c,0x120001010011,[.raw 2 0x37fddf5 28 0x13402193673335a30032b022a04260a1f24180a170a16321401d717]⟩,⟨2,0xb9e2cb142f2d067e3ea,0x110100000112,[.raw 2 0x35dffd7 27 0x1330132012f0224080536053505300a2302200219021804170f11]⟩,⟨2,0x3e0dc37b86c5fdb3dad8,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x150dff2fc8f0e30b8986a,0x110100001102,[.raw 2 0x35dff5f 32 0x1360133012f022408012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x13e196972b15a869d6374,0x110200000111,[.raw 2 0x35fffd5 27 0x1330132012f022408053605340f300a2c14240a23021e08180f11]⟩,⟨2,0xb5527faee4c4e64bd2c0,0x10110101102,[.raw 2 0x3dd775f 35 0x193505ee3302de30112b012a0128322701961f0182190196181417141503c219013202]⟩,⟨2,0x64205d93734128f6ab6a,0x110100201100,[.raw 2 0x35dff5f 26 0x13302012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0xfcffd11ff494d3ecc700,0x1101001021001,[.raw 2 0x177df7d 23 0x136020a340a3305320530052f0a24021e021906180513]⟩,⟨2,0xe1f878847c2a727454a0,0x120100000111,[.raw 2 0x37dffd5 29 0x1330132012f0224080a3619340f331e30052c0a241423041e10180f13]⟩,⟨2,0x185fedba48ee8119575c,0x120100001101,[.raw 2 0x37dff5d 25 0x1360133012f0224080a340a3305320a30021e02190618050f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5619.length) := [(0x8675425daf8d5dd7818e,13,53),(0x47df395ac2f5889988294,13,54),(0xcf01dda91d628816ed8c,15,51),(0xa344f5e2bc1c78550c50,16,16),(0x7293c820a3d3909d6416,16,43),(0x71162dfdd398e257168a6,16,53),(0x2faa5b4ab36f4608c120,17,17),(0x88692978aadf73f0cfbc,17,24),(0x5a8c1e27873a15d0ba260,20,36),(0x603e9a23fb0a74c973a3c,20,48),(0x7cc34c4b66bdf17089fcc,20,51),(0x4bdcb29bf02121c04b0fe,21,47),(0x5c3ac58296cb0362e0bf4,22,36),(0x5055f242cfd47223d506,23,45),(0x2a17570404bd5f96fa77c,23,47),(0x72adbcc2a721996ec7f4,23,54),(0x25a0d1c7162711a3f9b40,24,24),(0x4ca247a80bff889aa04,24,38),(0x25b17a5eb1bfc25761a2,24,40),(0x464ffd01edd1cadd131a,24,42),(0x78d0a781727e7bc795fc,24,43),(0x754156d1e3c656d07494a,24,51),(0xf318266a190dbac00ce2,24,54),(0x119fadea91ce2bb563f94,25,25),(0x2eb9083669d0e61dcf170,25,35),(0x1972328f6961d499cc3a,25,42),(0x82e937e9e81ba2202604,25,43),(0x864d7354ad1512bcaba0e,25,44),(0x2c9432906ff8713adfde4,26,36),(0x29ebdaf6fc882ce3ef156,26,54),(0xc3cf2a9a68d270a2b120,27,36),(0x5494902d99b752f363496,27,52),(0x2cea9dc356dd4ea78f604,29,54),(0x13457176b5ab67117eb20,30,30),(0x2450dbfefa8355a289038,30,35),(0xf1d1cd1d4a7191be144,30,44),(0x20c86dba2acaff9ca8000,30,45),(0x2b13ee7de441cef32c8ec,30,51),(0x5068319a2b6723c0a899e,31,45),(0x2988f46aaea89fa6c0e46,31,47),(0x1294261accb822cc84e4e,31,50),(0x4e95083c5426617756e98,31,54),(0xd1cf1531658c58c65aac,32,32),(0x43aa19ff5f2d9f9fd2258,32,44),(0x12da558d347788910b8c,32,51),(0x13d183e23fc4b6c6ace3c,33,47),(0x18fdd91e598b77dd359a6,33,50),(0x3d6891653d0a293a27244,33,51),(0x7fac4cfc4413320ab442,36,38),(0x13912d43dd0577a5c4cec,36,41),(0x7e1b25e3c10a1a236a62,36,42),(0x10405284d124c36bf8ab,37,43),(0x68c5949a79a2da277c44,38,45),(0xbdb6856ba1c9250c5062,38,51),(0x4bed60cfad74325b314c,38,53),(0x32630cc6c1795c9ccc0,40,43),(0x32b928231b35c3ac04e5,40,45),(0x1bacc22a030c0cf37da,40,52),(0xb8493e7abc53d50a0eb,40,53),(0x13733f34e586f673b498,41,45),(0x530cf48cfd695976d986,41,51),(0x99ab9a25a6bc4be1376,41,52),(0x80c85051c8d77e03bfc9,41,54),(0x6c1ec5ff10788dc51834,42,47),(0x65511b531cc92aa45279,42,50),(0x5337601ab71ad5cb0bb8,42,52),(0x3ff18e6ecc9fb5857992,43,45),(0x19c6bc1c375a05bce8911,43,51),(0x1e108c5efc4ddd0351a6f,43,52),(0xe3978b12269a59b7f26d,43,54),(0x81f9b99e8161e7efdeb4b,47,48),(0x62a12e384ebe680c3e1e3,48,48)]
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
theorem conclusion : AffineWireTree.Solves t5619 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5619

namespace W113Vega13.C08.N5621
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5621
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5621.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x105b8717d84b4dcaf6d29b4,0x210010000111,[.raw 2 0x3df7fd5 8 0x13702012c020c04]⟩,⟨2,0xca524c3ad3f0861cd4d72,0x1012011000011,[.raw 2 0x1df5ff5 32 0x13002373719360182336432322f01822c012b0a21021d0c1a34180c1101b919]⟩,⟨2,0x2585af90cc604f93b11bc4,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x493ca1caddd40ce4423638,0x102100111100,[.raw 2 0x37df55f 32 0x373719360182336432322f01822c012b0a21021d0c1a34180c1101b919013002]⟩,⟨2,0x58234ded39ed6ddbb56b6c,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x3b26b9747d81cf9b4c5a0,0x1101001211001,[.raw 2 0x177dd7d 12 0x12d0223020c020308013602]⟩,⟨2,0x4aecab5d4e14253be78238,0x1101001010012,[.raw 2 0x177ddf7 29 0x1320205370a3655332830022b0a23121f0a1910180817021602153c19]⟩,⟨2,0x52ec8a40eef1f1a1c11fa0,0x120100111100,[.raw 2 0x37df55f 23 0x1e33192e012b0c20021d021a0a180a10020f3c13013002]⟩,⟨2,0x37e2e6b2b9f941cf01ae46,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x39df8fa6cdf02136a0fe0a,0x110001020011,[.raw 2 0x35fdff5 26 0x13402012a01290128032614210a1f1e1a66180a140a13029815]⟩,⟨2,0x113d95f4da5310f664b28,0x1010010200111,[.raw 2 0x1df7fd5 12 0x12f02240223020c08012c02]⟩,⟨2,0xf8b8f5c9eb23c9060349e,0x120100110100,[.raw 2 0x37df5df 17 0x193619331932012b0126190b0130020304]⟩,⟨2,0x61d8292f7022aa6d26b96,0x100100110102,[.raw 2 0x37df5df 36 0x7d37193601e1333232192f4b2d062b012a01c8240a1a3c191418321101c81b0130020304]⟩,⟨2,0x105b340ac4b0279cf1ffd0,0x1011011000012,[.raw 2 0x1d75ff7 29 0x130020a370a3528330f2d052c012b2824021f0a1a0619021208112d19]⟩,⟨2,0x16f3c65155f9dac17fa46e,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013302]⟩,⟨2,0x27058bdf2c14c9af064626,0x1021011010011,[.raw 2 0x1f75df5 23 0x19343230012b01260a210a190a180a140a0d4b13013302]⟩,⟨2,0x550a8344185d3fbbb14b70,0x120001011011,[.raw 2 0x37fdd75 29 0x1340203043236643319324b30192d012b01260a191e180a0e320c4b17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5621.length) := [(0x31a5dac3890b2c3438f742,3,40),(0x57c51a978029773be07b14,3,41),(0x1aad6a5e854b54c66282df0,6,29),(0x15f3390a93b2b049353630,6,38),(0x49369a813ead5bcfa3d114,14,52),(0xa4ab28a4e0540263421384,15,36),(0x26caf3ff6ffd4d681268b4,16,36),(0x13293304caa18f5af65a6c,16,43),(0x4ea170cfbb1e9aa0220480,16,50),(0x3ea4f1e89f1a96e331035c,17,17),(0x79234f374a8f56ced2bdc,17,24),(0xd61bed97edc315f1bef55c,18,44),(0x1633d58ad7e68f128e27fc2,18,50),(0xdcffe5cbaeddccf213eb58,20,36),(0xe1811c66d1ba8a1ea33aa2,20,51),(0x16e0ae2220119a25596c96e,21,44),(0x58275e18c1c5dc8b15cd8c,21,52),(0x25a645b1000b0d418a78a4,21,54),(0x21e44c3dc0664a94624130,22,24),(0x855ad5473611d2fb0ce3fc,22,36),(0xc0fa8d802a3dc41ee6f794,22,48),(0x493001b12a68e0d3681c9e,22,50),(0x7be10db476e58b1dc0af20,23,47),(0x5ef9e76a8b0fcffb5d7134,23,51),(0x927561d78ff1c39872c1c,24,24),(0x4bcb91a2e7ff4a3fbdf440,24,26),(0xcfe4fc9bd255e4b7b08a44,24,31),(0x10a8ff508b0b46ac95faa,24,42),(0x9f7d2d31ca5ce0612003c,24,43),(0x8da548eecffef93e2e6000,24,51),(0x253b412625512ddd8cdea0,25,25),(0x385b763ed2d444311e2fc0,25,29),(0x4af8752833f5e0d14cbab4,25,32),(0xb1bb618c7d20d1223626c,25,42),(0x10713ed303ab337fc1ab3e,25,43),(0x82e9659256ca348bdbd36,25,45),(0x15488d1e40538e4dcb75be0,25,47),(0x1561b93e3b03848e5c20528,26,36),(0x11a12066f0a8e431e06a58,29,31),(0x832d052fffad507e6311d4,29,48),(0x1c976e9c2694b9dbae40d4,29,51),(0x2b04ee2e9dfca7dd386d98,30,30),(0xe975eed7b36ff1c81dd72,30,45),(0x4cd04cd95dc741b86a098e,31,45),(0x1a1a10a4188065247aeef7c,31,52),(0x4d518bb52f97de7a8166cc,31,53),(0x16c2b294af35569e68bcf72,31,55),(0x12467fb960c6cca71e85d4,32,32),(0xa0c29ac59f5cc6635dbe86,32,44),(0xa8e84738840fd86d8ef50e,32,51),(0xfd154a3b1290190c143da8,33,44),(0x10ff81be47ab6b267d06f34,33,50),(0x131ab6fb8855c470ca58f9e,33,51),(0x14b782eb9b39694812a1d6,36,40),(0x35a8d068d9ed63a2291762,36,41),(0x28ec9351eab5a10ed40b30,36,42),(0xbf04597cc92c7c0bc153,38,43),(0xe92d3add2569b47e4f196,38,47),(0x1c339babf08b9e98f1fea1,38,55),(0x3cead044d2097fda89d43,40,43),(0x99d4a7890914a57062d4a,40,47),(0x8c76e469f395170c8a54,40,50),(0x12c9e1efa9f4cc7168fa3f,41,50),(0x201b13cb8fc7c425f43d4a,41,51),(0x17df60b0254ffa73fc5068,42,48),(0x5a763427235d979f56994,42,54),(0x18a29f24c81fde6b39ed37,43,44),(0x1ea692afa65e080d4c1fa0,43,50),(0x32f5df07a7d4c957a76e56,43,52),(0x34f447a6632ef2d08650d,43,55),(0x1b019fc8bef4dd0146586f3,45,45),(0x192cbd896f970fd4b4bc710,47,48),(0x23faa2d7e0f55c79540382e,48,48),(0xc26a360c0f842c905e032,49,49),(0x26b4aafdda9abee856a4055,55,55)]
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
theorem conclusion : AffineWireTree.Solves t5621 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5621

namespace W113Vega13.C08.N5622
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5622
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5622.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xfe9b992f545a62e7fc010,0x1101001010012,[.raw 2 0x177ddf7 25 0x13202053605352d331430012b081f06190818041702151e15]⟩,⟨2,0x100b7d7edd951e5a467adc,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x8b3f81f6d8ec53c047410,0x1002101111000,[.raw 2 0x1fdd57f 8 0x13702012f020b04]⟩,⟨2,0x24c883035d408dd51a4aa4,0x120100111100,[.raw 2 0x37df55f 23 0x1e33192e012b0c20021d021a0a180a10020f3c13013002]⟩,⟨2,0xfc80206fc4f05aed04f14,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x18456a6355ddb9302ef64c,0x1001001210011,[.raw 2 0x1f7ddf5 16 0x1370132012f022402230a0133020704]⟩,⟨2,0xce1b6020d30c7d45c585c,0x102100111100,[.raw 2 0x37df55f 25 0x1436143528332832192f2d2c012b10180a1102104115013002]⟩,⟨2,0xff9aedda55b76608f42fc,0x110001020011,[.raw 2 0x35fdff5 26 0x13402012a01290128032614210a1f1e1a66180a140a13029815]⟩,⟨2,0x1c5357c7afd4c0b475145c,0x110210000111,[.raw 2 0x35f7fd5 23 0x14360f35142f282d012b1e24021f1210080e3c13013702]⟩,⟨2,0x132e0d4ea5f6919e562034,0x110010001121,[.raw 2 0x35f7f5d 10 0x1350201370136013206]⟩,⟨2,0x9ba554b37e801ed5cf094,0x120010001111,[.raw 2 0x37f7f55 19 0x1350219371936193319321930012b0126190f]⟩,⟨2,0x4eb8fe6f806a87ae66a8,0x101201010001,[.raw 2 0x377ddfd 10 0x12d0201370136013106]⟩,⟨2,0xc12ae37bbcb1e7624f50c,0x112010000111,[.raw 2 0x35f7fd5 8 0x12f020b04013702]⟩,⟨2,0x4501cf0f419dc76e2265c,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013302]⟩,⟨2,0x3298ea91e6858284867f8,0x1021011010011,[.raw 2 0x1f75df5 23 0x19343230012b01260a210a190a180a140a0d4b13013302]⟩,⟨2,0x3c46bd75936805307d0c8,0x101101010002,[.raw 2 0x375ddff 14 0x12d0201370131012f022402230a]⟩,⟨2,0x44b8e4c22dcba3a7dd3a4,0x1210111100,[.raw 2 0x3f7755f 36 0x4f12f04f12c1a2b0126028e1e0a1d0a1c0a1b141a0492180aad15013301320130022408]⟩,⟨2,0x5eb6b58b5e5d75057984c,0x1010110001112,[.raw 2 0x1dd7f57 14 0x1370131012f022408012d022304]⟩,⟨2,0x632e9ba186e2ca6415074,0x21011010011,[.raw 2 0x3f75df5 27 0x64344b30322f322c012b192701260a1f0a191e1864150133020c04]⟩,⟨2,0x21f312715a303b33e9048,0x110110201100,[.raw 2 0x35d7f5f 16 0x13302070401370132012f022402230a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5622.length) := [(0x9a435a9d70941dbd6ca38,1,42),(0x6c9998576252d0a0d1d14,3,41),(0x4075eac2f30d54f1f04e34,13,53),(0x89bfe7bbe679c6795c7e24,14,52),(0x15571a06e2d8aab4e69f4,14,53),(0x313bb580f115fe3278598,15,24),(0x71508a2c613d6b1bcdefcc,15,51),(0xc77c4df465b3a537a757c,15,53),(0xa59281d76c778666e8dc0,16,43),(0x3601f51755f8970a23b5c0,16,49),(0x5afa77949f086665de7090,16,51),(0xa6bea0b3df899f6d82048,17,24),(0x33de540baf3cb7c37d340c,18,50),(0x260412e6bbcce196310b68,19,50),(0xbb3aa901504e661a05144,21,44),(0x12cfcd58c98d599c6ed05c,21,47),(0x18de09a21f9d837353beb0,21,54),(0x861349e41635e58583710,23,24),(0xcc11b1a863c106c3da58,24,24),(0x50735f791d2c383626864,24,38),(0x29bb1cce851e262d149a8,24,42),(0x7c272551983d7edb3f9c2,24,43),(0xe1a1154c65cb10dcacf64,24,49),(0x79b5cf000e568168411e8,25,30),(0x59b6342a0a29f18ea380,25,31),(0x128fdeb7114b9dc46119d4,25,39),(0x5aeb94d0af3a8e64e3dcc,25,43),(0x19695ca95d9485ba3f4c28,25,44),(0x4ab394f9dd6470b27e4810,25,47),(0x29bc77fd9dc1488749b58,26,36),(0x6db6297cc202dac362804,27,52),(0x16fd6182d11ddf501ccde0,29,48),(0x12fcd679261b014c9351f0,29,50),(0x379a92521a5cfa774fa70,30,30),(0x9bd697f56462c1b6b2e64,31,44),(0x302b5bd7668401771d4bf0,31,45),(0x2f7df59d86723395b623c4,31,47),(0x1109faf657dd1298b5b2b0,31,53),(0xe132224d311407062898,32,32),(0xb54e6059a6dc6965ef4d58,32,44),(0x2e59dcc66af1ed02030f1c,32,45),(0x3964506b679d4539481a34,32,52),(0x272035b3b1127d9dea7e0,33,45),(0x95d931088d3581b22b800,33,50),(0x12d1b447f80f2d4ea3c5ec,33,51),(0x28675a6492ce34b84faa64,33,53),(0x2d52318ef7bd532205c2a,34,43),(0x5cea6e67bea474c3101ea,35,43),(0xe6532bd8c89bea539956c,36,41),(0x8e9b6c75f67f541c7d6c,38,45),(0x250d16c05aed83e68a802,38,47),(0x170b9fe9b2f76b4ab5b38,38,53),(0xdb4e0b42a4c80db527b5,40,43),(0x66e4b435cf30837347488,40,47),(0x89247c4ec89c27d5e1804,40,48),(0x34bfd0126a62b143e2016,40,55),(0x2ff3fbe2839de530d7684,41,50),(0x4fc608249e1713f4945ca,41,51),(0x77e791cf8bc310f8eb0be,41,55),(0x29a78f169e5b7a7f2dca2,42,44),(0x520a8ca605facc70f1b5e,42,47),(0x84bd357886c8b578f4638,42,50),(0x4e5ef32f93db07aa977d4,42,52),(0x7ccd38a25af4131eb5db0,42,54),(0xf6c1fbe80e1b61f3eb4,43,43),(0x43910326c57098a9f10bf,43,44),(0xa1fa94ff9c35d11b87e61,43,45),(0x8eac84782c232b89a678e,43,50),(0x70aa0fcd47651d1d52bd7,43,51),(0x152196a80e85916753bd38,43,52),(0x22cbfa7a64ed7c762b1792,47,48),(0x12d6118d73d9245df9dc50,48,48)]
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
theorem conclusion : AffineWireTree.Solves t5622 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5622

namespace W113Vega13.C08.N5623
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5623
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5623.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x23c1c71d78a1c8577b88c,0x1101001210001,[.raw 2 0x177ddfd 12 0x1350131012d022308012702]⟩,⟨2,0x1dd8e0b363a0fe5e602d4,0x102101111000,[.raw 2 0x37dd57f 10 0x12c0201350131012f06]⟩,⟨2,0x8ec116fdff596b8c4712,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13502013102]⟩,⟨2,0x245e4660c8ddeb0d8f6ec,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x1cd0fb359dd3335cedf84,0x1101001010012,[.raw 2 0x177ddf7 35 0x1320208813303db30172b012a0228322701dc1f01be1901d2180a170a16141504d819]⟩,⟨2,0x3c5227fe8bef95fa277c,0x102100111100,[.raw 2 0x37df55f 23 0x28332832192f192c012b081e1018021102102d13013002]⟩,⟨2,0x41498ae9b4f681456513c,0x120100111100,[.raw 2 0x37df55f 23 0x1e33192e012b0c20021d021a0a180a10020f3c13013002]⟩,⟨2,0xa7e6d2510dd4646e7fb4,0x1001001210011,[.raw 2 0x1f7ddf5 18 0x1350132012f0224022302030c0133020704]⟩,⟨2,0xfe34c863b1a4df1f5438,0x110001020011,[.raw 2 0x35fdff5 24 0x13402012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x15fc7bbac1e5b6c1e034,0x110210001111,[.raw 2 0x35f7f55 23 0x531142f142d052c012b0a1f021410101e032d13013502]⟩,⟨2,0x2df670a0bb2bca3d8adda,0x110210000111,[.raw 2 0x35f7fd5 12 0x12f0224020b060135020304]⟩,⟨2,0x29b7904af5d83051c1424,0x2110010001111,[.raw 2 0x35f7f55 6 0x13102013502]⟩,⟨2,0x34cd875f46f91a12a1c2,0x1110010001112,[.raw 2 0x15f7f57 25 0x131022d352833192f0f2d052c012b0a1f101902121e032d15]⟩,⟨2,0x15a1c482bcef1e10f89e8,0x101201010001,[.raw 2 0x377ddfd 10 0x12d0201350131012706]⟩,⟨2,0x40281ddc53870ff8491c,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013302]⟩,⟨2,0x24cf1bcfc73dc3a4aa932,0x1021011010011,[.raw 2 0x1f75df5 23 0x19343230012b01260a210a190a180a140a0d4b13013302]⟩,⟨2,0x92dc826e28bb866a1754,0x1210111100,[.raw 2 0x3f7755f 36 0x4f12f04f12c1a2b0126028e1e0a1d0a1c0a1b141a0492180aad15013301320130022408]⟩,⟨2,0xcba382c7d43ae2ab904,0x21011010011,[.raw 2 0x3f75df5 29 0x64344b30322f322c012b192701260a1f0a191e18641501350133013106]⟩,⟨2,0x3969e3ac4afcfc4ed4a6,0x110110201100,[.raw 2 0x35d7f5f 18 0x13302070401350132012f0224022302030c]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5623.length) := [(0x2fe19c9a54ec8bc9cb33e,3,38),(0x18512cd3370a1e1c50ad4,3,40),(0x24f51b2aca7bf10bc6802,3,41),(0x7594e2dc84b3e161bbd6,11,43),(0x1442686707cc5105d9058,13,31),(0x1d5eb4abb7a719d91f4a4,14,24),(0x2381cc22ed914268739c,14,47),(0x145ed78aaae281ef9a6752,14,52),(0xace211f0833ba44f8ffe,15,43),(0x18e546857b2b65c7238dc,16,16),(0x9d5d10ccd8ab4c25c99a,16,43),(0x5d7fa94747e379dc16842,16,49),(0x210b6ea00c6be5ed22f5c,16,51),(0x5b07c5c085611dc153aee,17,44),(0x833932b2a2e12dc2cf88,17,52),(0x371f2b18c2432c3cee946,18,50),(0x15601e4c4b98a0a97db32,18,52),(0x1cdb3a1b68f19378ca34c,19,25),(0xeae35e4398b636e2195e,20,53),(0x3518b606f2131de3f16ec,21,24),(0x17881d582c18bd2f05802,21,45),(0xa6b92f6ec0b64013baa0e,21,47),(0x262d38c29671b3682c64c,22,36),(0x244037255fc363a80574,23,45),(0x1f67f2d4f9a5b07363f9e,23,47),(0xa67bd453d287708230ec,24,24),(0x44f4b32a8a7a9ac022c0,24,38),(0x1a4ffde657392fc3c298,24,42),(0x165f578101500b85a58ea,24,53),(0x16ecbf645b96ad36f69d0,25,25),(0x20bbb2cd52f76b8a04c8,25,26),(0x1c378960aebc75aa03e8a,25,39),(0x415be0eeabdae2a4b4da,25,43),(0x8098ec7157b894ddb0514,25,45),(0x72eb08d3ca597161a5a24,25,47),(0x21c617039027a1b1a6498,26,36),(0x7e5b62e33dfad689efb6,26,50),(0x55a8a39f6aaca4a1052e6,27,50),(0x340137a9ae4f54b4d0922,28,50),(0x23d11dad5737358b7da0a,28,52),(0x1b710d4a2fe24d6d339e0,28,53),(0x2f415ca661ff68d53c920,30,30),(0x11e6f9db2e3dfe3eeb81ee,30,51),(0x256c6c026fd3fe85dddac,31,44),(0xd6d4bbcca172777e222e8,31,45),(0x63a589977d9348f00569e,31,47),(0x12c9cf8121a677e134e88,31,50),(0x255d596fefb6ddd4a6f96,31,52),(0x9b9e5cad39bae4cde27b2,32,44),(0x16a50b8b2aad655e5420c,32,45),(0x59273c8b0443d4bb7c4dc,33,35),(0x2c0bd7fb574bc3bceb932,33,50),(0x113be1c2a3266c4230e8,33,51),(0x174f23dabb0c1573e9c1e,36,41),(0x9c885daf102fb3fc3bb6,36,42),(0x854a3a07bfcd24a54223,38,45),(0x1cb5c69a6ecb3caac4d2,38,47),(0xba2bff2b196aafa6999,40,43),(0xd08e1fb0fb0b989f8edf,40,47),(0x47753f18aee68d53b092,40,48),(0x4385d9327be4133b6d,41,43),(0x86b858d7e79a1b9f7c2c,41,51),(0x20bcc9526fe66171db11,42,47),(0x5113e6595e9c4dd4ed96,42,52),(0xa342d21ef84c55f3780,43,43),(0x2223b7e12f73057a06a1c,43,44),(0xe4d4dcadd1381457659,43,45),(0x13eba2dc536cfc3190e8b,43,50),(0x1b0ae91e3b6bba8d90fd5,43,51),(0x97469b27542024243130,43,52),(0x8fd15999f7f160d53ec1e,47,48),(0x5bbba3695d46c259001c,49,49),(0x11d4bdf71f5acaaec15e1a,53,53)]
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
theorem conclusion : AffineWireTree.Solves t5623 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5623

namespace W113Vega13.C08.N5624
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5624
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5624.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2d3c1dd15a4df0,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013302]⟩,⟨2,0x488a108d0bf098,0x1021011010011,[.raw 2 0x1f75df5 25 0x14323230012b142702210a2002190a1802140c0d3715013302]⟩,⟨2,0xb62341905b4798,0x1102001010011,[.raw 2 0x17fddf5 29 0x132020196337d307d2f4b2c012b012819270a20141e3c180a1701c817]⟩,⟨2,0xc2b09dcc77da20,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x5104e10696770,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x7cb0d8e0fb8d8,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013402]⟩,⟨2,0x68aac55468970,0x1021011000011,[.raw 2 0x1f75ff5 23 0x130021e33192e012b0c20021d021a0a180a10020f3c13]⟩,⟨2,0x255ca1d987c510,0x100100111102,[.raw 2 0x37df55f 34 0x2f734048d3302f732642d2a2b022a141f01be1e3c1a14122811281004f119013002]⟩,⟨2,0x159b42ff7b3070,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5624.length) := [(0x7f00fe148e18350,1,52),(0x176cf852e42e00,3,13),(0x5ff6ca269814c0,3,23),(0x91a58b4a7fece0,3,25),(0xc179438ea84a0,3,26),(0x32ceaa528f2d90,3,29),(0x247086984b1690,3,31),(0x7c1e6515347190,3,33),(0x78aeedec77e0,3,40),(0xb3e326e2fb360,3,41),(0x4b49d12998c49f0,6,20),(0x15724094b227510,6,25),(0x104c72a0a4ef0b0,6,29),(0x4064a7eda060ce0,6,32),(0x1475e74bca1b3690,6,44),(0x1554387c409a83b0,6,47),(0x259f6ed5523dd0,7,45),(0x16434c227b22e,13,43),(0x13f923432139c8,13,45),(0x17630aa0385f70,14,43),(0x27d3b4b9df020,15,43),(0x6ce1b6db666850,16,36),(0x26bff2de91ae08,16,50),(0x17bbfe6c3c6610,16,51),(0x44160877257ea0,16,52),(0x77dda15b4fd600,17,24),(0x292bb7ff34f880,17,32),(0x15b09e0f414556,17,43),(0xdd4f6188f340,19,36),(0x333700aa80bf8c,20,43),(0x4d10d1ef741d2e8,20,48),(0x1adeb17f0ac6dde,20,50),(0x2284ee31e3f9bf0,20,52),(0x62631e1e3477c,21,43),(0x3757fb471cf918,21,47),(0x159ba4d539de6c,23,43),(0xeb14f2d88c3e78,23,50),(0xb61db09292240,24,24),(0x245fe3e53a21610,24,48),(0x1e0cdcdc46de100,24,51),(0x1dfa5f45e691ef8,24,52),(0x904367e0c9bb40,25,25),(0x105cdbf5a44c850,25,31),(0x6a648b725d7a10,25,36),(0x87def6fb48b1e8,25,39),(0x44a4e1dc487ea0,25,44),(0x3282b5f839ecd0,25,48),(0x17fce61bc94d000,25,51),(0x224b3f850baa4,26,43),(0xf95e75b5658ff0,26,50),(0xc0294058e60,26,51),(0x2ac24913e42ed0,29,36),(0x6058339f71c240,30,31),(0x9babd3e1e8a100,30,35),(0x26681fc94dd100,30,45),(0x7023832e1a53de,30,50),(0x118453b2f546230,30,51),(0x87a42b6bea5980,31,31),(0x65b10480560d88,31,50),(0x152ffd89201ebe0,32,48),(0x14186cba760fd38,32,52),(0x9e69248245660,33,43),(0xac85a662cd87d8,33,50),(0x18b84dde606e700,33,51),(0x2721b80a9756e8,33,52),(0x99fef18c06a6f0,34,36),(0x3a99ee186f3328,35,47),(0x9a86e0abf96e8,36,41),(0x9d2455bc35420,36,45),(0x1a9911290861918,36,47),(0x2bf73356a95cf,38,43),(0x404dd1d5a574254,39,48),(0x39355fed2e6b9f1,39,50),(0xe21aca9b52854d4,39,51),(0x93378c1a80f6f80,39,52),(0xd4b8ba19261c,40,43),(0x77c7453211de,41,43),(0x1b38777b8d2ad4,42,50),(0x262780865182c,43,43),(0x5dfc9f9717a5c,44,44),(0x78664788f351fc,44,45),(0xe01b13070b294c,47,48),(0x8c4513a5d2264,49,49)]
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
theorem conclusion : AffineWireTree.Solves t5624 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5624

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve5624 : AffineWireTree.Solves t5624 goal := N5624.conclusion
theorem solve5623 : AffineWireTree.Solves t5623 goal := N5623.conclusion
theorem solve5622 : AffineWireTree.Solves t5622 goal := N5622.conclusion
theorem solve5621 : AffineWireTree.Solves t5621 goal := N5621.conclusion
theorem solve5620 : AffineWireTree.Solves t5620 goal := AffineWireTree.combine t5620 l5620 goal solve5621 solve5622
theorem solve5619 : AffineWireTree.Solves t5619 goal := N5619.conclusion
theorem solve5618 : AffineWireTree.Solves t5618 goal := AffineWireTree.combine t5618 l5618 goal solve5619 solve5620
theorem solve5617 : AffineWireTree.Solves t5617 goal := AffineWireTree.combine t5617 l5617 goal solve5618 solve5623
theorem solve5616 : AffineWireTree.Solves t5616 goal := AffineWireTree.combine t5616 l5616 goal solve5617 solve5624
theorem solve5615 : AffineWireTree.Solves t5615 goal := N5615.conclusion
theorem solve5614 : AffineWireTree.Solves t5614 goal := N5614.conclusion
theorem solve5613 : AffineWireTree.Solves t5613 goal := N5613.conclusion
theorem solve5612 : AffineWireTree.Solves t5612 goal := N5612.conclusion
theorem solve5611 : AffineWireTree.Solves t5611 goal := N5611.conclusion
theorem solve5610 : AffineWireTree.Solves t5610 goal := AffineWireTree.combine t5610 l5610 goal solve5611 solve5612
theorem solve5609 : AffineWireTree.Solves t5609 goal := AffineWireTree.combine t5609 l5609 goal solve5610 solve5613
theorem solve5608 : AffineWireTree.Solves t5608 goal := AffineWireTree.combine t5608 l5608 goal solve5609 solve5614
theorem solve5607 : AffineWireTree.Solves t5607 goal := N5607.conclusion
theorem solve5606 : AffineWireTree.Solves t5606 goal := N5606.conclusion
theorem solve5605 : AffineWireTree.Solves t5605 goal := N5605.conclusion
theorem solve5604 : AffineWireTree.Solves t5604 goal := N5604.conclusion
theorem solve5603 : AffineWireTree.Solves t5603 goal := AffineWireTree.combine t5603 l5603 goal solve5604 solve5605
theorem solve5602 : AffineWireTree.Solves t5602 goal := AffineWireTree.combine t5602 l5602 goal solve5603 solve5606
theorem solve5601 : AffineWireTree.Solves t5601 goal := AffineWireTree.combine t5601 l5601 goal solve5602 solve5607
theorem solve5600 : AffineWireTree.Solves t5600 goal := AffineWireTree.combine t5600 l5600 goal solve5601 solve5608
theorem solve5599 : AffineWireTree.Solves t5599 goal := AffineWireTree.combine t5599 l5599 goal solve5600 solve5615
theorem solve5598 : AffineWireTree.Solves t5598 goal := N5598.conclusion
theorem solve5597 : AffineWireTree.Solves t5597 goal := N5597.conclusion
theorem solve5596 : AffineWireTree.Solves t5596 goal := AffineWireTree.combine t5596 l5596 goal solve5597 solve5598
theorem solve5595 : AffineWireTree.Solves t5595 goal := N5595.conclusion
theorem solve5594 : AffineWireTree.Solves t5594 goal := N5594.conclusion
theorem solve5593 : AffineWireTree.Solves t5593 goal := N5593.conclusion
theorem solve5592 : AffineWireTree.Solves t5592 goal := AffineWireTree.combine t5592 l5592 goal solve5593 solve5594
theorem solve5591 : AffineWireTree.Solves t5591 goal := AffineWireTree.combine t5591 l5591 goal solve5592 solve5595
theorem solve5590 : AffineWireTree.Solves t5590 goal := N5590.conclusion
theorem solve5589 : AffineWireTree.Solves t5589 goal := AffineWireTree.combine t5589 l5589 goal solve5590 solve5591
theorem solve5588 : AffineWireTree.Solves t5588 goal := AffineWireTree.combine t5588 l5588 goal solve5589 solve5596
theorem solve5587 : AffineWireTree.Solves t5587 goal := N5587.conclusion
theorem solve5586 : AffineWireTree.Solves t5586 goal := AffineWireTree.combine t5586 l5586 goal solve5587 solve5588
theorem solve5585 : AffineWireTree.Solves t5585 goal := AffineWireTree.combine t5585 l5585 goal solve5586 solve5599
theorem solve5584 : AffineWireTree.Solves t5584 goal := AffineWireTree.combine t5584 l5584 goal solve5585 solve5616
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1.H1 := by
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
    have v5583 : Valid t5583 x := by
      refine push_valid 38 t5515 ⟨negLinear l5515, true⟩ x v5515 ?_
      change 0 < evalLinear (negLinear l5515) x
      rw [evalLinear_neg, e5515]
      exact neg_pos.mpr (hneg 880 (by decide))
    have e5583 : evalLinear l5583 x = signedMass w 6739 := eval_mask w 6739 l5583 (by decide +kernel)
    have v5584 : Valid t5584 x := by
      refine push_valid 38 t5583 ⟨l5583, false⟩ x v5583 ?_
      change 0 ≤ evalLinear l5583 x
      rw [e5583]
      exact hpos 6739 (by decide)
    exact solve5584 x (fun j => hw.nonneg _) (weights_mass w hw) v5584
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1.H1 := W113Vega13.PhysicalCase.solution
