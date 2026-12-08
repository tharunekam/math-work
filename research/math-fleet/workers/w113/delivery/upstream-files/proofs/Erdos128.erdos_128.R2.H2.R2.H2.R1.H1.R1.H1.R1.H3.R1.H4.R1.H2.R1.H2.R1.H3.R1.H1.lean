import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
def t1 := AffineClosure.positive t0 l0
def l1 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t565 := AffineClosure.negative t1 l1
def l565 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t643 := AffineClosure.negative t565 l565
def l643 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t644 := AffineClosure.positive t643 l643
def l644 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,1,-1]
def t692 := AffineClosure.negative t644 l644
def l692 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t730 := AffineClosure.negative t692 l692
def l730 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,1,1]
def t731 := AffineClosure.positive t730 l730
def l731 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t732 := AffineClosure.positive t731 l731
def l732 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,1]
def t733 := AffineClosure.positive t732 l732
def l733 : Linear 13 := ![1,1,-1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t734 := AffineClosure.positive t733 l733
def l734 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t735 := AffineClosure.positive t734 l734
def l735 : Linear 13 := ![1,1,-1,-1,1,-1,-1,1,-1,1,-1,-1,1]
def t736 := AffineClosure.positive t735 l735
def t737 := AffineClosure.negative t735 l735
def t738 := AffineClosure.negative t734 l734
def l738 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t739 := AffineClosure.positive t738 l738
def t740 := AffineClosure.negative t738 l738
def t741 := AffineClosure.negative t733 l733
def l741 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t742 := AffineClosure.positive t741 l741
def l742 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t743 := AffineClosure.positive t742 l742
def l743 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,-1,-1,1,1]
def t744 := AffineClosure.positive t743 l743
def l744 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t745 := AffineClosure.positive t744 l744
def t746 := AffineClosure.negative t744 l744
def t747 := AffineClosure.negative t743 l743
def l747 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t748 := AffineClosure.positive t747 l747
def t749 := AffineClosure.negative t747 l747
def l749 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t750 := AffineClosure.positive t749 l749
def t751 := AffineClosure.negative t749 l749
def l751 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t752 := AffineClosure.positive t751 l751
def t753 := AffineClosure.negative t751 l751
def l753 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t754 := AffineClosure.positive t753 l753
def t755 := AffineClosure.negative t753 l753
def l755 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t756 := AffineClosure.positive t755 l755
def t757 := AffineClosure.negative t755 l755
def t758 := AffineClosure.negative t742 l742
def l758 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t759 := AffineClosure.positive t758 l758
def l759 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t760 := AffineClosure.positive t759 l759
def t761 := AffineClosure.negative t759 l759
def l761 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t762 := AffineClosure.positive t761 l761
def l762 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t763 := AffineClosure.positive t762 l762
def t764 := AffineClosure.negative t762 l762
def t765 := AffineClosure.negative t761 l761
def l765 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t766 := AffineClosure.positive t765 l765
def t767 := AffineClosure.negative t765 l765
def l767 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t768 := AffineClosure.positive t767 l767
def t769 := AffineClosure.negative t767 l767
def t770 := AffineClosure.negative t758 l758
def l770 : Linear 13 := ![-1,1,-1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t771 := AffineClosure.positive t770 l770
def l771 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,1]
def t772 := AffineClosure.positive t771 l771
def l772 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t773 := AffineClosure.positive t772 l772
def t774 := AffineClosure.negative t772 l772
def t775 := AffineClosure.negative t771 l771
def t776 := AffineClosure.negative t770 l770
def l776 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,1,-1]
def t777 := AffineClosure.positive t776 l776
def t778 := AffineClosure.negative t776 l776
def t779 := AffineClosure.negative t741 l741
def l779 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t780 := AffineClosure.positive t779 l779
def l780 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t781 := AffineClosure.positive t780 l780
def l781 : Linear 13 := ![-1,1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t782 := AffineClosure.positive t781 l781
def l782 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,1,-1]
def t783 := AffineClosure.positive t782 l782
def t784 := AffineClosure.negative t782 l782
def l784 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t785 := AffineClosure.positive t784 l784
def t786 := AffineClosure.negative t784 l784
def t787 := AffineClosure.negative t781 l781
def l787 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t788 := AffineClosure.positive t787 l787
def t789 := AffineClosure.negative t787 l787
def l789 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t790 := AffineClosure.positive t789 l789
def t791 := AffineClosure.negative t789 l789
def l791 : Linear 13 := ![1,-1,-1,-1,-1,-1,1,1,1,-1,1,1,-1]
def t792 := AffineClosure.positive t791 l791
def l792 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t793 := AffineClosure.positive t792 l792
def l793 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,1,-1]
def t794 := AffineClosure.positive t793 l793
def t795 := AffineClosure.negative t793 l793
def t796 := AffineClosure.negative t792 l792
def t797 := AffineClosure.negative t791 l791
def t798 := AffineClosure.negative t780 l780
def t799 := AffineClosure.negative t779 l779
def l799 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,1,1,1,-1]
def t800 := AffineClosure.positive t799 l799
def t801 := AffineClosure.negative t799 l799
def l801 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t802 := AffineClosure.positive t801 l801
def t803 := AffineClosure.negative t801 l801
def l803 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t804 := AffineClosure.positive t803 l803
def t805 := AffineClosure.negative t803 l803
def l805 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,-1,1,1]
def t806 := AffineClosure.positive t805 l805
def t807 := AffineClosure.negative t805 l805
def t808 := AffineClosure.negative t732 l732
def l808 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t809 := AffineClosure.positive t808 l808
def t810 := AffineClosure.negative t808 l808
def l810 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t811 := AffineClosure.positive t810 l810
def l811 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,1]
def t812 := AffineClosure.positive t811 l811
def l812 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t813 := AffineClosure.positive t812 l812
def t814 := AffineClosure.negative t812 l812
def t815 := AffineClosure.negative t811 l811
def t816 := AffineClosure.negative t810 l810
end W113Vega13.C08

namespace W113Vega13.C08.N736
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t736
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t736.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xd06587b4d8a113fbf5cc,0x1101001010021,[.raw 2 0x177ddfd 6 0x13602012702]⟩,⟨2,0x19d1f2625989813660b5a,0x1000100121100,[.raw 2 0x1fdf75f 10 0x1300201330131012f06]⟩,⟨2,0x99d700082ac01cbf4e8,0x2001101111000,[.raw 2 0x3f5d57f 8 0x12d02012c020b04]⟩,⟨2,0x229df7c31a4f138dd9b4,0x1101201010001,[.raw 2 0x177ddfd 6 0x13402012702]⟩,⟨2,0x1ad50a92344dc37813b60,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x17b9e16301e001cdd9186,0x1020010000111,[.raw 2 0x1ff7fd5 10 0x12c0201330131012d06]⟩,⟨2,0x90caedb14a042ceefaa,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x12f02013102]⟩,⟨2,0x101da83454570912bd6f2,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13602013102]⟩,⟨2,0x1162719b8b0ec0cea0d08,0x1001010020011,[.raw 2 0x1f77ff5 26 0x13702012a0129012803261e2166200a1e141a0a160a13029815]⟩,⟨2,0x585e34dccdafbe5e8a86,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x12e020131020104]⟩,⟨2,0x4f14a10f15b7509e661a,0x1000110121100,[.raw 2 0x1fd775f 23 0x19323230192f192c012b01283224141e1e187d13013302]⟩,⟨2,0x3c87516f5165f74873b6,0x111011020011,[.raw 2 0x3575ff5 10 0x1330131012f06013002]⟩,⟨2,0x4d45caf35d4d6eaa9834,0x121101111000,[.raw 2 0x375d57f 10 0x1330131012d06012c02]⟩,⟨2,0x40794731cdd8c9732cd6,0x1001020010011,[.raw 2 0x1f7fdf5 8 0x137020131020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t736.length) := [(0xb4dd73536c8c7c1f02ec,3,17),(0x29c311a564ded4ff9c994,3,22),(0x25fb3e0a762feec1bd974,3,23),(0x1c49e445feb5a9e97788,3,26),(0xe67fde168a815ffa318,6,38),(0x464c5991164708020703c,9,20),(0x243148bf609d37721ed70,9,25),(0x2446e0376b716947b56d4,9,30),(0xc05e1d4b21b4841a4db56,9,45),(0x2feb80649a3ef49beb78,14,16),(0x382690dc8e33ee3847e0,14,20),(0x2389a7f9a41ceeed3fc50,14,48),(0x4d2651a6867d6689cdac8,14,55),(0x199a9b742a9aa1489aac,16,43),(0xae5b8dbd76a29636ab8c,16,44),(0x23a1a79ad1e2c532255fe,16,53),(0x474d9e7c540b5c5109904,17,48),(0x12e6feed7c3d4cff631be,18,55),(0x1e2026c319c139b52dc2,19,53),(0xcd51df194c012be9e4e6,20,44),(0x2689f74cd048c604a7896,21,51),(0x171379b2942e0c12ed134,22,44),(0xc6e7657434e8a5dee48c,23,53),(0x212a500b1f2f468e57944,24,45),(0x1be8c8555b65e5c288b5e,24,55),(0x21077ab67e309dddef352,25,53),(0x27526a5a03a7c7a6ec66,26,45),(0x12aba424ee372c8f11838,26,54),(0x564752bd6e518ee3f8a4,27,29),(0x1868cf444304e05fe7bc8,27,30),(0x1641e59e95d0bf76600f4,27,37),(0x878a2724ce7eb3b09f4,27,38),(0x6c58dc83cc2229bcf8fa8,27,45),(0xaaf1b36798df29de5b58,29,29),(0x2a48f35d12342f84394,29,30),(0x13f12b6498f53334ed528,29,31),(0x2a90adc79802f9176da98,29,35),(0x345c2f7d948fded67274,29,43),(0xb86a5f5b5fcfef07bce4,29,51),(0x3f2b90fdbc5b0ba0cd0fc,30,49),(0x19199c0b70e3f11b6e8a8,30,52),(0x2cf30bff9c1ed6e0b5340,30,53),(0x1842ea85219a6f3930b0,31,38),(0x200d664fb58e0f3c5c82,31,40),(0x7db79d714f76742fe42c,31,49),(0x21097f13f663f7880eb9a,31,54),(0x6e9c8d6debd600dd6ef4,32,46),(0x36b41fb3ffa54aae60a7a,33,53),(0x9296bb0ddeaec48f67b0,35,38),(0x68515dac0a9059d6ce84,35,40),(0x63677c755d70f2e160bd0,35,45),(0x590a694b5cbcb48e1a95e,35,52),(0x1ddd32cd069969eaf075,37,43),(0xce9618450913697286,39,40),(0x6a8a58c6bf986d691dd,40,43),(0x44be6a2a7cd45c4797d6,40,51),(0x5a123b834c5107c35d2d,40,55),(0x16f159ee1662c930bd1b,41,49),(0x54e113db219fc978578f,41,53),(0x191703afe9c0ccafe97,42,51),(0x729880102a410eaef37,42,55),(0x6c4066572c0918523ddb,43,45),(0x5438a9b16909716dc876,43,49),(0x880eae13f47c9ed546a71,44,44),(0x458b745f7d3069de7fbd,44,49),(0xdca96313f993a89e4228,44,50),(0x4a5941cad477c7ab6f5a8,45,46),(0x1600b52e5320fbbf182a8,48,48),(0x1c8edafdd8ccd2e674855,48,50),(0x9453f9d3a6d1aa76f704,49,49),(0x1fbb2131643c3a0b12ce7,50,52),(0xda67a6b6db96e95441dc,50,54),(0x3d89bf1c74f8a421d3a6f,52,55),(0x384143ce4dd8852627184,53,53),(0x132bfbd4a599ad01c4a11,53,55),(0x4dfbd589a09fb165607e3,54,54),(0x3d67e11897ee5cee8f28f,55,55)]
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
theorem conclusion : AffineWireTree.Solves t736 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N736

namespace W113Vega13.C08.N737
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t737
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t737.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xf25e742,0x1000100121100,[.raw 2 0x1fdf75f 10 0x1300201330131012f06]⟩,⟨2,0xb5411d5,0x1101001010021,[.raw 2 0x177ddfd 6 0x13602012702]⟩,⟨2,0x38890ce,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13602013102]⟩,⟨2,0xd719d,0x2101001010011,[.raw 2 0x377ddf5 10 0x136020131012d012c06]⟩,⟨2,0x1d61af8,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x12f02013102]⟩,⟨2,0xf25c30,0x1001011020011,[.raw 2 0x1f75ff5 10 0x12f0201330131013006]⟩,⟨2,0xd27e71,0x2001101111000,[.raw 2 0x3f5d57f 8 0x12d02012c020b04]⟩,⟨2,0x3ad17aa,0x2101101111000,[.raw 2 0x375d57f 8 0x12d020b04012c02]⟩,⟨2,0x8df8494,0x1001010210011,[.raw 2 0x1f77df5 19 0x5350532052c0a22041d041902180f0f013702]⟩,⟨2,0x15f1bf6,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x67791b5,0x1020010000111,[.raw 2 0x1ff7fd5 10 0x12c0201330131012d06]⟩,⟨2,0x33f87ec,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x17b5784,0x111011020011,[.raw 2 0x3575ff5 10 0x1330131012f06013002]⟩,⟨2,0xd1af8b,0x121101111000,[.raw 2 0x375d57f 10 0x1330131012d06012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t737.length) := [(0x604d5,0,0),(0xc07fe,0,1),(0xc0932,0,2),(0xc076d,0,3),(0xc0730,0,4),(0xc01e9,0,5),(0xc0388,0,6),(0xc06d6,0,7),(0xc069f,0,8),(0xc02a1,0,9),(0xc02ab,0,10),(0xc04e5,0,11),(0xc0281,0,12),(0x60294,1,1),(0xc03ac,1,2),(0xc065f,1,3),(0xc07b0,1,4),(0xc05f1,1,5),(0xc060e,1,6),(0xc07ca,1,7),(0xc079b,1,8),(0xc04ff,1,9),(0xc0511,1,10),(0xc07cf,1,11),(0xc0607,1,12),(0x6023d,2,2),(0xc0192,2,3),(0xc0b6d,2,4),(0xc0595,2,5),(0xc05aa,2,6),(0xc0510,2,7),(0xc02bd,2,8),(0xc08a2,2,9),(0xc0953,2,10),(0xc019d,2,11),(0xc069f,2,12),(0x601e0,3,3),(0xc052a,3,4),(0xc0810,3,5),(0xc0799,3,6),(0xc08fe,3,7),(0xc07cd,3,8),(0xc0927,3,9),(0xc0a52,3,10),(0xc05c4,3,11),(0xc0060,3,12),(0xafb83f9,3,24),(0x1954d41,3,31),(0x2e8a0f2,3,36),(0x1aa09df8,3,46),(0xe635c00,3,47),(0x1158ebbb,3,48),(0x44aab13a,3,50),(0x1e181980,3,52),(0x60370,4,4),(0xc0362,4,5),(0xc04f6,4,6),(0xc03b3,4,7),(0xc0339,4,8),(0xc060f,4,9),(0xc0635,4,10),(0xc0057,4,11),(0xc04a2,4,12),(0x605d0,5,5),(0xc07db,5,6),(0xc0471,5,7),(0xc0590,5,8),(0xc0787,5,9),(0xc07b6,5,10),(0xc0952,5,11),(0xc0710,5,12),(0x600f9,6,6),(0xc07c8,6,7),(0xc05d7,6,8),(0xc06bb,6,9),(0xc08bd,6,10),(0xc0c71,6,11),(0xc074f,6,12),(0x60431,7,7),(0xc0b99,7,8),(0xc03b0,7,9),(0xc026b,7,10),(0xc090f,7,11),(0xc06e9,7,12),(0x1efa2c84,7,53),(0x605a4,8,8),(0xc051b,8,9),(0xc05cc,8,10),(0xc0b28,8,11),(0xc0326,8,12),(0x60232,9,9),(0xc032a,9,10),(0xc0944,9,11),(0xc0dc5,9,12),(0x8892f6b,9,36),(0x7be183e8,9,39),(0x1b350d78,9,45),(0xf48863b0,9,47),(0xc41e31b8,9,48),(0x5fffd,10,10),(0xc0936,10,11),(0xc0f1c,10,12),(0x60290,11,11),(0xc007c,11,12),(0x603a8,12,12),(0x1a92177,12,43),(0x19ba9ce1,13,53),(0x33eec1f,14,29),(0xbe2f3fe,14,39),(0xb7c545,16,43),(0x1e801b,19,43),(0x9a20ee2,20,53),(0x54f2e9b,23,53),(0x407a85,24,43),(0x14140dde,24,44),(0x238ad8e0,24,46),(0x9fdb477,24,48),(0xa126862,24,52),(0x1f7525da,24,55),(0x12efbbb4,26,53),(0xa88db73,27,29),(0x1c121d86,27,45),(0x9cffff9,29,31),(0x20e81f61,29,35),(0x89dc25,29,43),(0x61fc929,29,51),(0x486f7b2,29,53),(0x2ea14,31,40),(0x59a0bea,31,45),(0x107edef5,31,49),(0x8867761,31,53),(0x60eca7,35,46),(0x317178b3,35,52),(0x3d01f23e,35,55),(0x2165f74,36,43),(0x13dd142c,36,53),(0x491c93b6,39,52),(0x49606e19,39,53),(0x37b86e9e,39,55),(0x2c754c,40,43),(0x57d5440,40,51),(27724,41,43),(0x1733814,41,53),(0x1f73a,43,43),(0x1c85b55,43,45),(0x13774ea,43,48),(0x3bdabf8,43,54),(0x4b550add,44,44),(0x32c6826a,44,50),(0x2d0ef669,44,51),(0x33dc0411,44,53),(0x1d673733,46,51),(0x163dfeb4,47,52),(0x1dfc3a1,47,53),(0xdb4b78,47,54),(0x1f05b120,47,55),(0x244df7c3,49,49),(0x25eadfd7,50,52),(0x188a48d8,50,55),(0xdcd284c,53,53),(0x25beae7c,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x39d431c,![0,1,3,1,0,0,-2,-4,-1,0,0,0,2]),(0x7d18e,![4,-10,-28,-7,-1,4,21,40,12,-5,-2,1,-23]),(0x1f26b,![1,-5,-6,-10,2,-11,-25,12,-8,10,40,-8,-3]),(0x5df36,![20,9,-28,14,-13,-5,7,33,39,-20,-20,25,-40]),(0x485a6,![3,2,1,6,-10,-1,40,-14,14,-6,-18,-30,8]),(0x3f9bb,![1,-8,13,27,15,-5,-12,-12,-3,-34,-40,29,35]),(0x4a053,![18,2,5,-14,12,-40,-11,18,7,-3,-1,-19,12])]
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
theorem conclusion : AffineWireTree.Solves t737 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N737

namespace W113Vega13.C08.N739
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t739
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t739.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x40344611217ceb9cf87e,0x2001100111000,[.raw 2 0x3f5f57f 10 0x13702012c020b020606]⟩,⟨2,0x1d83804df6d1c23119d4,0x1001200111000,[.raw 2 0x1f7f57f 36 0x1370202c5341932192f02de2c0f2b032a0129012632241421141f02981e01a01b06b91b]⟩,⟨2,0x62195f8125fe09df04e2,0x1000100121100,[.raw 2 0x1fdf75f 10 0x1300201330131012f06]⟩,⟨2,0x135b4d13ca542fd7cdce,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x12f02013102]⟩,⟨2,0x294115e8ed129e4cbccc,0x1101021010011,[.raw 2 0x177ddf5 8 0x12f020b04013602]⟩,⟨2,0x208fe9543c714e8d430e,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x12e020131020104]⟩,⟨2,0x17251b1a5cfefa585e5e,0x1101001210001,[.raw 2 0x177ddfd 8 0x134022304012702]⟩,⟨2,0x10bce55939b141651728,0x110211000111,[.raw 2 0x35f5fd5 36 0x2c5341932192f02de2c0f2b032a0129012632241421141f02981e01a01b06b91b013702]⟩,⟨2,0x2ed811e9319e4157a266,0x1001011020011,[.raw 2 0x1f75ff5 10 0x12f0201330131013006]⟩,⟨2,0x3cedcc223c842859f252,0x1020010000111,[.raw 2 0x1ff7fd5 10 0x12c0201330131012d06]⟩,⟨2,0x2a860ed71f84f22a8df2,0x110011020111,[.raw 2 0x35f5fd5 27 0xf330f320f2f0f2c012b06200a1e021d041b0218040e2317013702]⟩,⟨2,0xcaa8722ce1c546f8426,0x11011020011,[.raw 2 0x3d75ff5 12 0x1360133012f060130020b04]⟩,⟨2,0x102788cfd284ed362d68,0x1121001010011,[.raw 2 0x177ddf5 8 0x133020c04013602]⟩,⟨2,0x50b23a6193bbe870de2,0x121001010011,[.raw 2 0x377ddf5 27 0x133020a37143605320a2d142c05250220021f02120210020e1e17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t739.length) := [(0x13aaa2b910bf21a28c5d4,1,14),(0x63c190ca0ff1b3aab830,1,17),(0x79e1a85f755e232746d8,3,18),(0x11ca6947f3a993228e14,3,43),(0xb6b2e124348640c82534,9,25),(0x5e02acf9748271e5bb58,11,16),(0x1424b0af7b4f1dd98020,11,43),(0x407ebf8ff7a7ff3a7c6,13,43),(0x22b215ff2dad341ef782,13,50),(0x60afcb392634920f09e,13,51),(0x12d9667ae0dc984e2686,13,53),(0x277b73b9c5308f08570a,14,44),(0xa8bc5e31a020b6cba5c2,14,50),(0xab7cc9d14345e1df1942,14,51),(0x76036723feb82dddbbf0,16,50),(0x782fa3ca7cb7141b1238,16,53),(0x3042918ef3d4bfbb85f8,17,17),(0x14a93e373166309c1ce34,17,35),(0x895f8b854483cedae702,17,48),(0x38cadb48b3c27f5b6f4a,17,55),(0x7b1961f42e0cbc8aa34,18,30),(0x441980501ea98c281b58,18,35),(0xf9ee9507f783e00efd8,18,50),(0x4db5d0529156295f50,19,35),(0xd0d9ddd134052863449c,22,44),(0x1aeff22bb2ebff6d4b76,22,48),(0xc510be2d8bf876e128c,24,25),(0x25393de1b0ec31580f6,24,42),(0x7a788f7e2a7e719d5088,24,54),(0x183f7d2947d5b0424dc2,24,55),(0x3132f9433a4ec0083e34,25,27),(0x1aa7d0fac057073e4700,25,30),(0x18f3dcf88a4a6244e653e,25,51),(0x10d115fbff9fe7e8f3c9c,25,53),(0x4a4772ea6e967d55e5d0,26,44),(0x2b4171de624184c54e7a,26,55),(0x251bed946f7191192b18,27,29),(0x1d4d60c3dac5180c20b4,27,30),(0x8ca7a3d28851cf2b9df6,27,55),(0x2ca80ccff2ecf8a44f64,29,30),(0x44033643270a454fbbea,29,49),(0x181de4136c2b5e2e7124,29,50),(0x9f4352e3994d8775792,29,54),(0x16c2d8009adab78cda64,30,30),(0x569bb1535b915c0b7ae4,30,31),(0x79d97b2e7de6b50a3f0,30,43),(0x1cf676a286009684ef24,30,46),(0x3ba1fe78e9a7727129a8,30,53),(0xec6f23ece7fdc2bbed0,32,32),(0x70785d3634f56d86ec0,32,46),(0x5fac23b627a63847a586,32,51),(0x59103b57747f5ce21a2,32,53),(0x9dd34e0f8f265875878,33,33),(0x319fbe352f4d51ce19a8,33,35),(0x12d325ff036e8573dfdd4,33,51),(0xbdc32474d1bad70f5f36,33,53),(0x17dcd4e97bc0236b956,35,38),(0x24b644935ea410166a64,36,43),(0xb4d041949b56bc51540,38,51),(0x656a00b61f913ff0372,38,53),(0x81e8c78e70b507f8a5,39,42),(0xc620ea9c1e491d0f2c,40,43),(0x22db73ea6a30250d57ed,40,51),(0x154673026a66c1844ce9,40,53),(0x6d9b518c01d968c6118,41,53),(0xa97c4ea76cf3204e9b6,41,54),(0xf9ea80daff9f58c8702,42,51),(0x2c131909543496550f2,42,54),(0x35387e1b91f6a8da7e,42,55),(0x161540026d31073598ec,43,45),(0xe957995880627d71064,43,50),(0x1aac68586f3d6dcefb20,43,52),(0x6971685bec53780cda9e,44,44),(0x125458827fcb9fc99e3c7,44,50),(0x28bb8fc4e01480bdc42f,44,51),(0xec704e0286352ae5d2b8,47,47),(0x120571e1689f969c04821,54,54)]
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
theorem conclusion : AffineWireTree.Solves t739 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N739

namespace W113Vega13.C08.N740
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t740
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t740.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x248efabd31db6d3da8624,0x1000100121100,[.raw 2 0x1fdf75f 10 0x1300201330131012f06]⟩,⟨2,0x8167a396060d1a2ac6eb0,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020137020904]⟩,⟨2,0x56cae295cc360bb0188,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x12f02013102]⟩,⟨2,0x24964a39df7b477280acc,0x1101021010011,[.raw 2 0x177ddf5 8 0x12f020b04013602]⟩,⟨2,0x8500a6e1df21d67363c0,0x1001001210011,[.raw 2 0x1f7ddf5 8 0x12e020104013102]⟩,⟨2,0x1b07a084068470b67fe10,0x1020110101100,[.raw 2 0x1fd775f 15 0x1360130012c01250203020b013302]⟩,⟨2,0x5b8aee179e9e3a3e5838,0x11011020011,[.raw 2 0x3d75ff5 12 0x1360133012f060130020b04]⟩,⟨2,0x5260e6a3310921b4dd750,0x1020010000111,[.raw 2 0x1ff7fd5 10 0x12c0201330131012d06]⟩,⟨2,0xdc2a161471142b61b624,0x1101201010001,[.raw 2 0x177ddfd 6 0x13402012702]⟩,⟨2,0x3c6a587ff2cbe8115d994,0x110012000111,[.raw 2 0x35f7fd5 6 0x13702012d02]⟩,⟨2,0x242a5421484135b4b7da4,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x12e020131020104]⟩,⟨2,0x569f6c3d6fe25400f28,0x20110101100,[.raw 2 0x3fd775f 8 0x136020133020c04]⟩,⟨2,0x1f403223e3d0880248c94,0x1001011020011,[.raw 2 0x1f75ff5 10 0x12f0201330131013006]⟩,⟨2,0x25acb1d0cbc6359926844,0x121001010011,[.raw 2 0x377ddf5 15 0x1330201360130012c01250203020b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t740.length) := [(0xa21fc408e9bbc330fc418,1,17),(0x4b59c3681120b116f0b8,1,38),(0x7d8f87ed06ad989803a90,3,16),(0x1789ee1bd345d99c1560,3,21),(0x70fc76ebf61c1486cd0,3,22),(0x1789ee1bd345d99c1560,3,33),(0xdc6b776d950bbb6dc8a4,3,40),(0x1401a738e496b54ebb188,9,20),(0x17bae26124674372d666c,11,43),(0x30db941515898898df7c,13,43),(0x260f7d9df5bf47e317ecc,13,51),(0x51e585a2861cc42658a4c,13,53),(0x188d172e3148e13b3d190,14,14),(0x53195f99bb9f30a63450c,14,51),(0x22d41213c812af250348c,14,53),(0x7d1e8b761ab77c837cdc0,16,35),(0x1e15710244620d7485c,16,43),(0x8da3455b75ccaebfc1a34,16,48),(0x23fac880472c0af1d170,16,49),(0xb5b03c66a9669c2591e94,16,50),(0x7a809178143c215e37d78,16,51),(0x13929b4a55a35a9246fc0,17,17),(0x1cbe1a75cc48cc4870d70,18,30),(0x280414c8e729f1efbdf0,18,35),(0x897ac06366bd17b0c8474,18,51),(0x14b8836b3790021e39cf8,19,51),(0x1e6bf3c6229741c8b1f0,20,20),(0x751a416745fe1b9791d46,20,53),(0x38086c8a85a80c3c5beca,21,53),(0x615d351f0384e108b4bc,22,44),(0x7f3502d961a51fb7248ba,23,53),(0x193e1ae14edec6951f54,24,24),(0x1a36e2611cc77113eea50,24,29),(0x1a73312ced038905e4e34,24,45),(0x33e44c3a43d3e5064e4c,24,47),(0x19418d928965dab930270,24,54),(0x83d135689f20c29d448,25,47),(0x7b0d87437431cbf2f1088,26,45),(0x186c716c9e1fe28c574a6,26,53),(0x16c925d08d6de9592f1c,27,27),(0xc8ff2ffb6df6da63fd70,27,29),(0x51f6adb064236c9c64500,27,30),(0x388899cc5eee77ef58d64,29,29),(0x4d6e5be5f2a8e42813808,29,30),(0xdf06bb99b02c27834810,29,43),(0x149cd11f6754100b793858,29,54),(0x18bc55a223789d57fdc48,30,30),(0x1f351d89e7a043ff9d514,31,51),(0x6e999feb4a67dce92cf90,31,53),(0xde04b9f3ca1024c48fe4,32,32),(0xa161c3ca554a17f6b80bc,32,45),(0x296b9b14382a69bcb2b98,32,50),(0x7ce206b0e680ffb95f49c,33,51),(0x92280bf2a5fbfc4b734b8,33,53),(0xd7b647ce6aca8fe82ac4,35,40),(0x17c02935268e0fecb3b14,36,43),(0x1d6c69a2c81750031ab8,37,55),(0x2c7f0106166ff40d41d4,38,39),(0x384cac720c4efe148eb,38,53),(0xe13e4c2ae7fc87e9064,40,43),(0x391a1236bd5e406fd37e,40,55),(0x14182c8e49abe2b373f97,41,53),(0x387e3b75fb0e0a43668,41,54),(0x260b2afb2b3e80eb92b58,43,45),(0x1a996b0fbe91a6aa8e998,43,50),(0x3c95c516e5636c6454d4,43,52),(0x1915c18de55ce50afc4162,44,44),(0x17eb40cfe3394e8dd37db6,44,50),(0x137b18e94009a9baf3aaf,45,45),(0x1e8a204300e3346304858,45,47),(0x1a29b0eb336f7f95b1773a,45,51),(0x310ffb8a54e01a57026c1,47,47),(0xb03f271204d8a8981ee82,47,51),(0x6fa9c6c5854458cbde506,48,50),(0xc9f630275fb99e88bc216,51,52),(0x168c617dee5ea63d773ba4,54,54)]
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
theorem conclusion : AffineWireTree.Solves t740 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N740

namespace W113Vega13.C08.N745
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t745
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t745.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x18a5adb38c2513e0f60d32,0x1001000111002,[.raw 2 0x1f7f57f 19 0x139021935012b012a141f0a1b0a190a104b0f]⟩,⟨2,0xa92bbb324de9e2cf36e3c,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0x208b07dc620c8c5fdf3ff6,0x1000100121100,[.raw 2 0x1fdf75f 10 0x1300201330131012f06]⟩,⟨2,0x224f552350af8d6b324fb4,0x1101001010021,[.raw 2 0x177ddfd 6 0x13702012702]⟩,⟨2,0x35331f37d7f05905bc0238,0x1001000211001,[.raw 2 0x1f7fd7d 25 0x1390205382335012a05271e22141e061b0c1904100a014615]⟩,⟨2,0xa56da00792d87e2768cba,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13702013102]⟩,⟨2,0x1c9767a8cd7ac89d8c17da,0x2010010000111,[.raw 2 0x3df7fd5 21 0x12c02053805360a2d021e021d02120211020e1411]⟩,⟨2,0x7bb7d0e7f14272222a9ae,0x1101201010001,[.raw 2 0x177ddfd 6 0x13402012702]⟩,⟨2,0x2a2502b85bf9dd15ba9f8,0x1020010000111,[.raw 2 0x1ff7fd5 10 0x12c0201330131012d06]⟩,⟨2,0xc7224a549c2cb5ddf4a8,0x2010011000111,[.raw 2 0x3df5fd5 8 0x12c020604013602]⟩,⟨2,0x518bc196d5cd4028b9c4e,0x2001101111000,[.raw 2 0x3f5d57f 8 0x12d02012c020b04]⟩,⟨2,0x8741c58d9e87feb151e94,0x1020110101100,[.raw 2 0x1fd775f 10 0x131012d012c06013302]⟩,⟨2,0x84bae1289c431bb0f574,0x1001011021011,[.raw 2 0x1f75f75 10 0x12f0203040135022204]⟩,⟨2,0x15d3b6aad7e2f8b3619ffc,0x121001010011,[.raw 2 0x377ddf5 10 0x133020131012d012c06]⟩,⟨2,0x49e503b9b4bb77f0f61c,0x110101021100,[.raw 2 0x35ddf5f 10 0x135020304012f022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t745.length) := [(0x2a210861354311e8e7a96,1,38),(0x8e70a6c2ff91ed32673e4,3,38),(0x1df3ede360c8b2366e416,3,40),(0x1079abfa1efbd9d221ce0,3,41),(0x1678e713ec482e684c91c2,3,43),(0x8a2c07607cfbd4b00a3ec8,9,25),(0xacf3641aa6b706e4797e4,9,41),(0xae54ead815ceb70ad8e7a,9,42),(0x23109d1380b741725c358,13,31),(0x203037c16fa834aca93ba6,13,55),(0x12d13071be27c9f37e580,14,16),(0x446ce731323ed6270cee6,14,43),(0x2aa39505a48c5470054d18,14,44),(0x1d17d4986d89bfbdd31614,14,48),(0x5d9362651b1c7ccd963f4,14,55),(0x1a9d853d40e82d2d134af4,14,56),(0x2568ca12abd0290d9db27e,16,44),(0x119d8842e3b5b249fce1ee,16,56),(0x97116843a0bb52fde19dc,17,17),(0x14d24e01dbef0aa28b2938,17,26),(0x264086eb90c1a2c4b64ee0,17,48),(0xe7ec7a5d85cc56191a0b8,17,55),(0x143ea8320a2a0e6ffbd838,21,24),(0x140f12b0800cfe874bd694,21,29),(0x2419f5e1e98f401d238b4c,21,57),(0x8c517abcbd2850607eafbc,22,44),(0x4e805a4fc06f939b7a6ac,22,48),(0x5156012157e21d8144014,24,24),(0x2d3c64f41e174715092f0,24,30),(0x6ab82c3b3ab74eea89944,24,31),(0x2bfd577836145378f0eae,24,42),(0x19fc9ee966167c455f790,24,43),(0x19dea0dd4263bef132fe2,24,44),(0x4e9374a1fd00e11daca0e,24,48),(0xb7546cc491a5cdff5d72c,24,53),(0x300a79696da85e423f482c,25,27),(0x57a988b0c1ca239de685c,25,47),(0x4e43d0b0890d10707cec9e,25,51),(0x12e459d616dabf40766b74,25,56),(0x677385214a081ce2f93580,26,45),(0x34a743da1ed7f85a20243c,26,55),(0x2ab66983dfab9b04b9e10c,27,29),(0x16673b2e19e0dd0afa325a,27,44),(0x1a6b66f3bda39eca69cd5a,27,47),(0x7acb1e93aba7f06e76af66,27,53),(0x123e110d864c1ff8b07df0,29,31),(0x33b8c96056cc9f76f1af0,29,32),(0x856e35e6769fdf266c1a,29,42),(0x3f51cd0f6932e4df8101a,29,43),(0x9241a160673461b4cfbac,30,30),(0x8d894c83113714b359564,30,45),(0x479d8421c113f4de323e52,30,56),(0x2d0f0ada0b2b773573024a,31,56),(0x20f357f43df7b3a4439c0,33,33),(0x283a480a684cb7e4fca8b8,33,51),(0x19e8e331982b414e318ca,33,54),(0x15f2e9d3ab67231bd308d0,33,56),(0xb94e92f4856a88a2f438a,35,38),(0x105003f28b5560a39e55d,38,39),(0x25557654b161f01045df,38,43),(0x4547e6b81cdf143ab2d56,38,47),(0x42c7a33bf9bb1381951ea,38,51),(0x59698b67a778d6668674b,38,53),(0x559f1b93555e08ba4e1be,40,47),(0xa3ee0c1e72b766cad170,40,51),(0x27a6b5042d9f7e2aa1e76,41,51),(0x4618d9a72ef82500d82ee,41,56),(0x8d23e397483c4b72ea7b8,41,57),(0xbc9c35493d83561670f8,42,56),(0x867851b65364c418ea1be,43,44),(0xe6077a48d4e831f720570,43,52),(0x44cff1db6b0e04167ac59,43,53),(0x2772d48f608cd5e903e76,43,54),(0xecb2cd3dceef3ba566d06,43,56),(0x13172dd2af063a8423c8b6,43,57),(0x9b07685c3d5c2e46fd366,44,54),(0x3eecea735a3d93d8ab66ec,50,56)]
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
theorem conclusion : AffineWireTree.Solves t745 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N745

namespace W113Vega13.C08.N746
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t746
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t746.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x486b149,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0xa3b71e,0x2010010000111,[.raw 2 0x3df7fd5 21 0x12c02053805360a2d021e021d02120211020e1411]⟩,⟨2,0x1a5951a,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0x4f6818a,0x1101201010001,[.raw 2 0x177ddfd 6 0x13402012702]⟩,⟨2,0x6889645,0x1020010000111,[.raw 2 0x1ff7fd5 10 0x12c0201330131012d06]⟩,⟨2,0x86e9006,0x1101001010021,[.raw 2 0x177ddfd 6 0x13702012702]⟩,⟨2,0xf8c357,0x2101001010011,[.raw 2 0x377ddf5 10 0x137020131012d012c06]⟩,⟨2,0x19d7a04,0x2010010001111,[.raw 2 0x3df7f55 12 0x12c02030401390136012e06]⟩,⟨2,0x19e73aa,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x12e020139020304]⟩,⟨2,0x6c4fdda,0x1001002111001,[.raw 2 0x1f7f57d 8 0x12e020304013902]⟩,⟨2,0xb55cadb,0x1000100121100,[.raw 2 0x1fdf75f 10 0x1300201330131012f06]⟩,⟨2,0x305a024,0x2101101110000,[.raw 2 0x375d5ff 12 0x1390136012e06012c020304]⟩,⟨2,0x52e8955,0x110101021100,[.raw 2 0x35ddf5f 10 0x135020304012f022204]⟩,⟨2,0x1a273d6,0x110101020100,[.raw 2 0x35ddfdf 10 0x13502012f0222020306]⟩,⟨2,0x7096cf,0x1001010120011,[.raw 2 0x1f777f5 10 0x12f0222040135020304]⟩,⟨2,0x4676d1,0x110112000110,[.raw 2 0x35d7fd7 8 0x13902012e020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t746.length) := [(0x32cb8,0,0),(0x65d66,0,1),(0x66078,0,2),(0x65bfb,0,3),(0x659ae,0,4),(0x65b50,0,5),(0x6578c,0,6),(0x6597e,0,7),(0x657c4,0,8),(0x65a71,0,9),(0x65896,0,10),(0x65818,0,11),(0x65f75,0,12),(0x32bc8,1,1),(0x65d44,1,2),(0x65a71,1,3),(0x65d46,1,4),(0x65b3a,1,5),(0x65888,1,6),(0x65a18,1,7),(0x65982,1,8),(0x65b29,1,9),(0x65724,1,10),(0x6595e,1,11),(0x660a9,1,12),(0x229f12c3,1,46),(0x2594e986,1,54),(0x32e69,2,2),(0x65a66,2,3),(0x65a36,2,4),(0x65ba1,2,5),(0x65873,2,6),(0x65892,2,7),(0x65554,2,8),(0x6596a,2,9),(0x65bc8,2,10),(0x6561c,2,11),(0x660cf,2,12),(0x32d63,3,3),(0x65b6a,3,4),(0x65b28,3,5),(0x65b6b,3,6),(0x65b52,3,7),(0x65b5c,3,8),(0x65b55,3,9),(0x65b3a,3,10),(0x65b6e,3,11),(0x65b1b,3,12),(0x1cfe6bd,3,15),(0x89e71de,3,24),(0x6bdc45c,3,32),(0x567c8879,3,34),(0x3b20026e,3,39),(0x371519,3,41),(0x1273d0c,3,43),(0x3f82bcc4,3,53),(0x76ece4a0,3,54),(0x22c6561,3,56),(0x32e62,4,4),(0x65904,4,5),(0x65c7e,4,6),(0x65b40,4,7),(0x65c00,4,8),(0x65a24,4,9),(0x65aca,4,10),(0x65b32,4,11),(0x65629,4,12),(0x32ec6,5,5),(0x65c3d,5,6),(0x65ae1,5,7),(0x65ba6,5,8),(0x65b46,5,9),(0x65bde,5,10),(0x658ce,5,11),(0x65b60,5,12),(0x3300e,6,6),(0x65c9b,6,7),(0x661d2,6,8),(0x65c7d,6,9),(0x65798,6,10),(0x65cf4,6,11),(0x657c6,6,12),(0x32ee7,7,7),(0x65e6a,7,8),(0x65c15,7,9),(0x65bf8,7,10),(0x65e74,7,11),(0x657bd,7,12),(0x33091,8,8),(0x65c60,8,9),(0x6572c,8,10),(0x65cce,8,11),(0x658db,8,12),(0x32e2e,9,9),(0x65aec,9,10),(0x65bce,9,11),(0x65bd1,9,12),(0x2a2408b7,9,25),(0x2847b1a1,9,31),(0x757377,9,37),(0x6a4a06,9,40),(0x4ec37af,9,42),(0xd88ece4f,9,44),(0x1f1be0cb5,9,45),(0x10d784ba,9,46),(0x39be190,9,55),(0x32f86,10,10),(0x66182,10,11),(0x65bef,10,12),(0x331cb,11,11),(0x6542f,11,12),(0x33102,12,12),(0x9a6e278,18,56),(0x1777fbbc,22,56),(0x459b1c6,24,35),(0xce3159,25,55),(0x9232d00,25,56),(0x606cbf,26,56),(0x179f09fe,27,29),(0xab59cc3,27,56),(0x3912aec,29,31),(0xd82458f,29,34),(0x2bf49760,29,35),(0x7d32de,29,43),(0xd3e9120,29,55),(0x190076fe,29,56),(0xe21783,31,43),(0xd97b452,31,51),(0xc761f96,31,56),(0x4ebf548,34,44),(0x14194c38,34,46),(0x11d9b958,34,47),(0x1376883b,35,45),(0x19b12855,35,52),(0x49980379,35,54),(0x2d7e6f7d,35,56),(0x1e46bec,37,43),(0x64fa19e,39,54),(0x24cf80,40,43),(39435,42,43),(0x4044d52,43,44),(0x554abc2,43,45),(0x428450,43,47),(0x2cba2c4,43,54),(0x53a1440,43,55),(0xf208d4,43,56),(0x17b58ffc,44,54),(0x15d220f3,45,55),(0xa40e6e9,46,55),(0xb082bde,51,54),(0x890283b,54,56),(0x2e62da16,55,56),(0x742d27e,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(77665,![1,1,-4,0,-1,1,0,1,1,0,1,-2,0]),(0x12fe54,![15,20,-40,0,-15,0,17,23,-26,0,5,-20,22]),(74209,![2,0,-11,0,-2,-7,-18,3,-19,0,40,28,-16]),(0x1f2e924,![1,1,1,0,-1,1,-4,-3,0,0,1,-2,3]),(0x165f928,![2,2,-4,0,-2,3,2,3,2,0,-3,-2,-1]),(0x1615a5,![26,18,7,0,-25,-11,-28,32,-40,0,14,-22,34]),(0x6073a,![14,21,-5,0,-9,-13,4,-1,4,0,40,2,-38]),(0x2bf55,![1,-35,40,0,-4,-28,-17,7,-14,-1,19,11,7]),(0x2f8c5a5,![1,1,2,0,-1,2,-2,-2,-2,0,-1,-4,4]),(0x4db44,![13,12,19,0,-14,23,-16,-19,-24,-3,-9,-37,40]),(0x16771a,![5,-5,40,0,-7,-15,-25,-15,-21,-6,20,6,13]),(0x1cb862,![7,12,-2,0,0,-11,-5,-3,3,9,-28,-12,40]),(0xfdc4d,![40,30,-24,0,-4,-27,24,-13,-26,30,32,-9,-7])]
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
theorem conclusion : AffineWireTree.Solves t746 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N746

namespace W113Vega13.C08.N748
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t748
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t748.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x21902,0x1101001010021,[.raw 2 0x177ddfd 6 0x13702012702]⟩,⟨2,0x323f8,0x1000100121100,[.raw 2 0x1fdf75f 10 0x1300201330131012f06]⟩,⟨2,15388,0x1001001210011,[.raw 2 0x1f7ddf5 8 0x12e020104013102]⟩,⟨2,48969,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0x1c57b,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x12e020131020104]⟩,⟨2,32833,0x210110101100,[.raw 2 0x3dd775f 6 0x13102013702]⟩,⟨2,0x1bc9f,0x110110201110,[.raw 2 0x35d7f57 8 0x131020104012e02]⟩,⟨2,44280,0x1101201010001,[.raw 2 0x177ddfd 6 0x13402012702]⟩,⟨2,91159,0x1001010121100,[.raw 2 0x1f7775f 12 0x1390131012f060133022404]⟩,⟨2,9544,0x1000110121100,[.raw 2 0x1fd775f 23 0x19323230192f192c012b01283224141e1e187d13013302]⟩,⟨2,65293,0x2101100111000,[.raw 2 0x375f57f 8 0x13602012c020604]⟩,⟨2,28001,0x2101101111000,[.raw 2 0x375d57f 8 0x136020604012c02]⟩,⟨2,57772,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c020136020604]⟩,⟨2,10814,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,22744,0x110101020011,[.raw 2 0x35ddff5 12 0x13302240401390131012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t748.length) := [(4262,0,0),(9183,0,1),(7166,0,2),(8756,0,3),(7717,0,4),(7032,0,5),(8486,0,6),(8067,0,7),(8346,0,8),(6860,0,9),(9212,0,10),(9447,0,11),(6939,0,12),(3522,1,1),(8261,1,2),(8505,1,3),(7812,1,4),(7111,1,5),(8793,1,6),(9342,1,7),(8707,1,8),(6925,1,9),(7789,1,10),(8570,1,11),(6972,1,12),(0x145d6b,1,49),(4004,2,2),(7375,2,3),(8427,2,4),(8735,2,5),(7318,2,6),(7445,2,7),(6983,2,8),(9064,2,9),(7698,2,10),(7237,2,11),(9199,2,12),(4293,3,3),(7589,3,4),(7402,3,5),(8524,3,6),(8567,3,7),(8548,3,8),(7353,3,9),(8559,3,10),(8560,3,11),(7383,3,12),(69716,3,13),(0x99cd7,3,25),(0xd7b86,3,31),(0x3d8635,3,35),(0x2a3b3f,3,36),(30942,3,40),(0x28d825,3,44),(0x93d27,3,49),(0xe9ff1,3,50),(0x191d84,3,53),(0x1d104e,3,55),(3873,4,4),(8622,4,5),(7587,4,6),(7942,4,7),(8170,4,8),(8797,4,9),(7375,4,10),(6614,4,11),(8634,4,12),(4330,5,5),(7300,5,6),(7696,5,7),(7142,5,8),(8596,5,9),(7390,5,10),(7713,5,11),(8890,5,12),(3020,6,6),(8253,6,7),(9400,6,8),(6460,6,9),(9322,6,10),(8757,6,11),(8003,6,12),(3134,7,7),(8848,7,8),(7143,7,9),(9369,7,10),(9250,7,11),(6548,7,12),(3359,8,8),(7666,8,9),(8618,8,10),(9581,8,11),(7652,8,12),(4002,9,9),(7688,9,10),(8087,9,11),(8679,9,12),(0x35eead,9,35),(0x3117ca,9,44),(0x648194,9,45),(0x89f76,9,47),(3875,10,10),(7905,10,11),(7287,10,12),(3384,11,11),(7708,11,12),(3995,12,12),(11214,12,43),(623,14,43),(13916,18,43),(0x734d7,18,57),(0x21269,22,44),(0x62ae9,24,35),(1257,24,43),(0x7cce7,24,57),(3444,25,25),(2298,25,46),(37423,29,29),(0x29a2a,29,31),(4590,29,43),(0x38193,29,54),(66709,29,55),(5298,30,54),(13480,31,40),(8743,31,43),(0x37f8f,31,49),(93307,31,53),(0x4c7b9,31,54),(0xa4f43,31,57),(810,34,40),(0x68906,34,44),(0xaed65,34,49),(0x9ebeb,34,53),(0x2a1b5,35,39),(0x13aa59,35,47),(0x5a910,35,54),(0x12ef2b,36,57),(32541,37,43),(0x45415,39,44),(0x65fc3,39,49),(1740,40,43),(36877,43,44),(49088,43,45),(23971,43,46),(649,43,53),(72958,43,55),(0xac1cf,44,44),(17970,44,49),(0x14c86d,44,57),(0x31134,46,46),(0x3a7a6,46,57),(80190,47,47),(0x3b1c7,48,49),(0x6668d,48,57),(0x94118,49,54),(0x4f33d,49,57),(0x31eda,50,57),(0x215a9,52,57),(0x48f30,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(89080,![1,-2,3,0,-1,1,4,-2,2,-3,-4,-1,-1]),(76059,![1,-4,-1,0,-1,1,3,4,0,3,1,-4,-1]),(22702,![3,1,1,-1,1,-3,2,-1,-4,1,0,0,0]),(623,![22,-18,3,0,-17,2,24,40,8,17,-28,-37,7]),(502,![2,-4,16,0,-5,11,27,-40,27,6,-7,-11,-34]),(273,![6,6,0,0,-13,4,-40,-3,37,-9,7,-21,8]),(712,![2,-40,28,0,10,-9,-11,12,8,-26,-9,18,-12]),(382,![40,27,-32,29,-21,-33,27,28,28,-34,28,28,-34])]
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
theorem conclusion : AffineWireTree.Solves t748 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N748

namespace W113Vega13.C08.N750
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t750
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t750.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x114b19bb9f29d563c,0x1101001010021,[.raw 2 0x177ddfd 6 0x13702012702]⟩,⟨2,0x773fa3b706c15a4a,0x1001001210001,[.raw 2 0x1f7ddfd 17 0x12e02053a0a22041e021d021802100f0d]⟩,⟨2,0x704517f6209b3950,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0xba7189c5f349d42a,0x1000200111100,[.raw 2 0x1fff55f 8 0x130020139020904]⟩,⟨2,0xe3ae8b1a4dc4ae34,0x1000100121100,[.raw 2 0x1fdf75f 8 0x130020133020704]⟩,⟨2,0x27478c8eca397926,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13702013102]⟩,⟨2,0x3b46d7cdf0eacf48,0x110110201100,[.raw 2 0x35d7f5f 8 0x13102012e020104]⟩,⟨2,0x348e288c0a949dd6,0x110110201110,[.raw 2 0x35d7f57 17 0x53a0a22041e021d021802100f0d012e02]⟩,⟨2,0x380b93361f8d33b2,0x1101201010001,[.raw 2 0x177ddfd 6 0x13402012702]⟩,⟨2,0x20438cf16dcc211a,0x1001200111100,[.raw 2 0x1f7f55f 8 0x130020904013902]⟩,⟨2,0x6387bc56550447a6,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0xbba3002b119d551a,0x1020010000111,[.raw 2 0x1ff7fd5 10 0x12c0201330131012d06]⟩,⟨2,0x116c051087429f52c,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x40575ff0cca85634,0x111001020011,[.raw 2 0x357dff5 23 0x1330219323230192f192c012b01283224141e1e187d13]⟩,⟨2,0x54cf28377e6c9c34,0x1000110121100,[.raw 2 0x1fd775f 23 0x19323230192f192c012b01283224141e1e187d13013302]⟩,⟨2,0x370b5409675b76ae,0x121001010011,[.raw 2 0x377ddf5 10 0x133020131012d012c06]⟩,⟨2,0x6b495f52d479fa8,0x121101111000,[.raw 2 0x375d57f 10 0x1330131012d06012c02]⟩,⟨2,0x3311f8a746df0fb8,0x110010001112,[.raw 2 0x35f7f57 11 0x13a02192d012b012a1907]⟩,⟨2,0x8f02268880e65da,0x110101021100,[.raw 2 0x35ddf5f 23 0x13a0135012d06053a0536052c0a22021d061902180f0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t750.length) := [(0x7cd3e60aa134b0b0,9,20),(0xd2b386ae7cf728d4,9,25),(0x57a8551cb546b6e28,9,29),(0x6701c19244211780a,9,45),(0x915c7916ff4b13588,9,47),(0x10a6eccc092234e04,13,35),(0x2b3ddea4d13392004,13,58),(0x1aaf8def3f5efe1c,14,35),(0x5252e2f97d29d25a,15,58),(0x4559b9053c8de9aa8,16,35),(0x4422132a5ca87f14,16,54),(0xf92db76c784e63bc,16,58),(0x65a5b2a68a0e7b78,17,58),(0x10275499cec9966fa,18,58),(0x12ad66a98e32db87c,19,35),(0x65cdb5ac83b75dbc,20,20),(0x82855ba6875d1b8c,20,35),(0xa67f7600f52eb26e,20,44),(0x562772bcb5d25a2a,20,58),(0x12de9d7668ded0f88,22,45),(0x125ad5a0dfa8059e,22,47),(0x122675a9bf08aeafa,22,51),(0x244ac67fb6a0fe928,23,45),(0x83e4e300bce0d348,24,30),(0x2a95cd5adad628ec6,24,44),(0x3960f6fb74ef0dd9a,24,45),(0x155c8947f2ace310,25,40),(0x27cd86c991f76012a,25,45),(0x51a424390476aa3c,25,47),(0x51578b225bf34272,25,57),(0xaac24d01fe2ce1aa,26,58),(0x5d97ea4507124bd0,27,30),(0x1278d648f1b601e62,27,39),(0x37eb65f1eff136496,27,45),(0x536882ba7fc52a10,28,45),(0x18be215a78d9f6a78,29,35),(0x2ca33057ca44dcda,29,37),(0x67becb8c092fd2d0,29,46),(0x27d6469b30e84a8f0,29,54),(0x9b9bea4a6998d8f4,29,55),(0x5e8221bd04b5cc73a,29,57),(0x4514c70cbde44c98,30,30),(0x1d9b423ce6685d6ac,31,35),(0x5510cc89d16ee08c,33,35),(0x255e5fe1aabc6b0cc,33,58),(0x53ca3dd954b7d6d8,35,41),(0x5d248bb12ed0bf96a,35,52),(0x191eed329b3123298,36,54),(0x9d2681e8cb39f49b,37,39),(0x361074f85d495bd1,37,43),(0x517f1c80dc6175c,40,43),(0x4cab2c69ee53f738,40,58),(0x3f27355220a9821b,41,58),(0x996d05280dad878,42,54),(0x480052f82e123434,43,45),(0x63be8490af76ce7,43,54),(0x4951faf607814bdb,43,55),(0x1f94cbd61e9d16b9,43,57),(0xb3c3ed098952d93e7,44,44),(0x840230d41333d7623,44,54),(0x9857b352466448cb,45,56),(0x85a8eacc76f8cb7f,45,58),(0x4b9d12daa76b9329f,46,47),(0x28fe5e130a5222ade,47,47),(0x105abf746bd0b535d,47,51),(0x7f0a3339c2a2ea09b,48,54),(0xb0281b19a33e9fe27,48,55),(0x3327a325c408c3d6c,51,51),(0x22f4cdd3d9b6e10b6,53,53),(0x162c2f22d6c7ef68c,53,54),(0x3e66a12ee48343ee,54,55),(0xf1830072aca62225,54,58),(0x30079a2bcdba7a267,55,55)]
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
theorem conclusion : AffineWireTree.Solves t750 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N750

namespace W113Vega13.C08.N752
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t752
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t752.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1aa22,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c020136020604]⟩,⟨2,87436,0x1020010000111,[.raw 2 0x1ff7fd5 10 0x12c0201330131012d06]⟩,⟨2,4017,0x2110010001111,[.raw 2 0x35f7f55 10 0x12c020b020306013a02]⟩,⟨2,263,0x1020010001111,[.raw 2 0x1ff7f55 12 0x12c020304013a0133013106]⟩,⟨2,31506,0x2010010001111,[.raw 2 0x3df7f55 10 0x12c020304013a020b04]⟩,⟨2,60138,0x2101100111000,[.raw 2 0x375f57f 8 0x13602012c020604]⟩,⟨2,55077,0x2101101111000,[.raw 2 0x375d57f 8 0x136020604012c02]⟩,⟨2,85722,0x1000100121100,[.raw 2 0x1fdf75f 8 0x130020133020704]⟩,⟨2,0x2d813,0x1000200111100,[.raw 2 0x1fff55f 8 0x130020139020904]⟩,⟨2,0x21c00,0x1101001010021,[.raw 2 0x177ddfd 6 0x13702012702]⟩,⟨2,2933,0x2101101110000,[.raw 2 0x375d5ff 10 0x13a020b04012c020304]⟩,⟨2,51931,0x1101201010001,[.raw 2 0x177ddfd 6 0x13402012702]⟩,⟨2,45840,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13702013102]⟩,⟨2,97759,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x12e020127020b04]⟩,⟨2,25374,0x111211000011,[.raw 2 0x3575ff5 8 0x139020904013002]⟩,⟨2,18285,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t752.length) := [(6538,0,0),(13255,0,1),(12087,0,2),(12332,0,3),(12538,0,4),(12208,0,5),(12780,0,6),(12271,0,7),(12211,0,8),(11809,0,9),(12168,0,10),(11965,0,11),(12117,0,12),(5876,1,1),(12662,1,2),(12391,1,3),(12769,1,4),(12063,1,5),(12051,1,6),(11936,1,7),(12072,1,8),(11902,1,9),(12069,1,10),(11564,1,11),(13310,1,12),(5792,2,2),(12309,2,3),(12936,2,4),(12762,2,5),(12807,2,6),(12698,2,7),(12784,2,8),(12589,2,9),(12205,2,10),(13494,2,11),(11195,2,12),(6270,3,3),(12346,3,4),(12482,3,5),(12435,3,6),(12490,3,7),(12439,3,8),(12478,3,9),(12420,3,10),(12422,3,11),(12466,3,12),(0x211dd,3,21),(0x7cb53,3,23),(0x200af,3,30),(0x1214cf,3,39),(0x56c9d,3,44),(0x139e77,3,47),(0x27a2d0,3,50),(0x9aa32,3,57),(5975,4,4),(12309,4,5),(12312,4,6),(12180,4,7),(12253,4,8),(12423,4,9),(12478,4,10),(11611,4,11),(12730,4,12),(6063,5,5),(11910,5,6),(12557,5,7),(12142,5,8),(12777,5,9),(12924,5,10),(12587,5,11),(12588,5,12),(5876,6,6),(12405,6,7),(11907,6,8),(0x1a8979,6,9),(13032,6,10),(12003,6,11),(12897,6,12),(6101,7,7),(12593,7,8),(12219,7,9),(12077,7,10),(12200,7,11),(13093,7,12),(6072,8,8),(12789,8,9),(12917,8,10),(12564,8,11),(12607,8,12),(5961,9,9),(11655,9,10),(12876,9,11),(13003,9,12),(0x82fa9,9,51),(0x328f2,9,53),(0x238752,9,57),(0x14b87f,9,58),(5644,10,10),(12539,10,11),(13057,10,12),(5885,11,11),(13506,11,12),(5230,12,12),(71932,12,59),(0x45d7a,14,59),(0x2834e,15,59),(0x38ef8,20,59),(62437,22,59),(0x26ca0,23,35),(68272,24,35),(0x282a8,24,46),(0x33b1a,27,45),(47381,27,51),(0x22888,27,58),(22570,28,59),(0x499d5,29,31),(71238,29,49),(0x54531,29,59),(40408,30,54),(227,31,40),(0x3f43b,31,54),(0x27845,33,35),(0x37468,34,58),(0x47fe9,35,39),(55722,35,40),(3259,35,43),(0xd5a27,35,44),(39121,35,45),(0x3fe3c,35,53),(0x24013,35,56),(0x44371,35,57),(38355,37,43),(0x66568,39,44),(0x6bdf9,39,49),(3892,40,43),(7461,40,56),(9595,42,59),(40187,43,44),(52632,43,45),(26388,43,51),(17734,43,54),(68502,43,55),(41382,43,57),(0xbbc33,44,44),(33255,44,49),(0xdc847,44,59),(0x9488f,46,55),(0x10392a,46,56),(0x130132,46,59),(0xf1fab,48,54),(31031,48,59),(0x50b09,49,56),(0xbb069,49,57),(0x42054,52,59),(82774,54,55),(0xcba00,54,59),(4229,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(63148,![0,1,2,0,0,-1,-4,-4,-1,-2,1,1,3]),(19387,![1,1,0,0,0,-2,-2,2,-2,3,4,0,-2]),(151,![5,7,0,0,2,-18,-23,15,-18,27,40,5,-24]),(427,![2,3,18,0,-30,12,2,-7,12,19,11,-40,6]),(176,![40,15,-18,0,10,-13,7,-5,-13,-18,1,-28,0]),(66219,![1,1,-1,0,0,0,-4,-1,0,-1,2,2,0]),(2336,![9,-23,29,0,-7,-12,-20,-11,-12,-5,1,-24,40]),(947,![23,31,4,0,-23,-21,7,9,-21,40,39,-31,-16])]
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
theorem conclusion : AffineWireTree.Solves t752 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N752

namespace W113Vega13.C08.N754
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t754
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t754.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x3939e9b6a8658710706508,0x1101001010021,[.raw 2 0x177ddfd 6 0x13702012702]⟩,⟨2,0x2b1640208c5a446054272,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13702013102]⟩,⟨2,0xb329a7fcea3667502c768,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x12f02013102]⟩,⟨2,0x4c608218e1b2a5e7e0d76,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x12e020131020104]⟩,⟨2,0x1e8cc8aed676c79994545a,0x1101001210001,[.raw 2 0x177ddfd 25 0x193c193b323719361932322e012b012a192564237d15012702]⟩,⟨2,0xa73a698dc1ef340107b9c,0x1101201010001,[.raw 2 0x177ddfd 6 0x13402012702]⟩,⟨2,0x1ec1a3382d8cd6d1cd8e8a,0x1000100121100,[.raw 2 0x1fdf75f 8 0x130020133020704]⟩,⟨2,0x12ac215614d6804ca297dc,0x121001010011,[.raw 2 0x377ddf5 10 0x133020131012d012c06]⟩,⟨2,0x8013462d342b19f1b7e50,0x110110201100,[.raw 2 0x35d7f5f 8 0x13102012e020104]⟩,⟨2,0x2319518b261aba57486bd6,0x1000200111100,[.raw 2 0x1fff55f 8 0x130020139020904]⟩,⟨2,0x899083ac0c345a94bbd0e,0x2001101111000,[.raw 2 0x3f5d57f 10 0x12d0201370131012c06]⟩,⟨2,0x454845f28e438a3dfe66e,0x110101021100,[.raw 2 0x35ddf5f 10 0x135020304012f022204]⟩,⟨2,0x1259e694f7f5cad4325946,0x2010010000111,[.raw 2 0x3df7fd5 36 0x12c02323c323b02c53702f736323203a92d092801261925322301821e50110a0e07e81b]⟩,⟨2,0x21cae02d2cfa8351544c0,0x1010010000112,[.raw 2 0x1df7fd7 31 0x12c0201af3c322e012b012a32236422281e141c0a1a0a180a130a1201e119]⟩,⟨2,0x248acd99b60521d356ccc,0x2110010000111,[.raw 2 0x35f7fd5 10 0x1370131012c06012d02]⟩,⟨2,0x2721f1a7e6251fae3adca,0x121101111000,[.raw 2 0x375d57f 10 0x1330131012d06012c02]⟩,⟨2,0x2bcf9a7ece98b0560b9f0,0x100101111002,[.raw 2 0x37dd57f 12 0x13c0224022306012c020904]⟩,⟨2,0x7b12043d4b29e6e0a3362,0x110110001112,[.raw 2 0x35d7f57 12 0x13c0131012c020108012e02]⟩,⟨2,0x2279e5640d5cff1bb2880,0x2110010001111,[.raw 2 0x35f7f55 12 0x1370131012c020308013a02]⟩,⟨2,0xd2af606790d3ed7b9886,0x101101021001,[.raw 2 0x375df7d 14 0x13c02013a01330132012c01270a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t754.length) := [(0xb12a347b42c808091043dc,3,22),(0x9325e1d3bf453e78600e8,3,24),(0x19c235b856d74bc0a0d986,3,43),(0x1a6266305202be18ffe3920,3,54),(0x3caf4d216eea6f04d8a910,9,25),(0x3333e3aeab52bc2e85db38c,9,45),(0x7e6c819f3d06e305e95af6,9,47),(0x59f9029e95e7952ad0ef40,9,56),(0x16734a50bf1c66ebbb1bcc,13,51),(0x1def158f6a9ae72c163fa,14,43),(0x23a16058c0bf25356178,14,47),(0x292c9c1cacaed0b5ff5df8,14,51),(0x2d01bb9c660bf2d71e1dfc,16,54),(0xdc75f209bc67269d5e28d4,17,35),(0x122bbd2fd577fddd5c8b2e,17,60),(0x1dce4136c63f8db00170,19,35),(0x493cebfb27e89efbbe3c60,19,60),(0x199096ddbba148240cd8c4,21,35),(0x9412953ff70f5fb174ea76,22,44),(0x1fec0062f52568f0426ac,23,60),(0x5f1545c37e45177cddc50a,24,44),(0x8d66e5c179aa3c0a717df6,24,45),(0x4b6f1fb1047c1975d6dc84,24,46),(0x5a15b7e6f99143cdf85ac,25,25),(0x37e5e0b04d34efd6ef4a88,25,35),(0x367fa9206968f70f4728a6,25,47),(0x495cfd02dadf76a7c44b26,25,60),(0x1c9a9685b7d7156208f640,26,60),(0x38cfcc052f999af0a4263e,27,60),(0x2d59d845ae36cbe83ed652,30,49),(0x9384e10dc131903c95f940,30,60),(0x87d385611e08ae29020ea,31,54),(0x5c08cb526f514ef600b44,31,55),(0x6b308608056479069eb82c,33,35),(0x3091f678d127fe76814008,33,60),(0x186405217ee1ccc713092e,35,41),(0x2a73de9d551e5eaecb79c,35,42),(0x43b3b4633063b34b219f43,37,39),(0x6403ad2f280ae8e6cdea1,37,43),(0x9f601c88d3f3c0959aa98,38,44),(0x1332b7dd1d4768b0f0445e,38,60),(0x5e65f88509bf2b38bd0ce,39,42),(0x2db7378a17c99c5c2b08ce,39,54),(0x2c28abca5f283e1c1ebab1,39,57),(0xd078127a05869af8a1fb,40,43),(0x1904424fc31648feac272,40,47),(0x9c59f6224f7ae8e816fee,40,51),(0x43c43181674bc1d845585,43,44),(0xaad9d3ebc6fbacaaf76d,43,50),(0xbb0b71fc8cbfc9d1578fb,43,54),(0x18589e08a1a675bb3c913d,43,55),(0x1fbe5de70d1fcd180e602,43,57),(0x85fc58fbce387984f0a2e,43,59),(0x8b5260aede77ed93c5b47,43,60),(0x1545e90696e2c360ee04bb,44,44),(0xfb766a632ee189f07df6d9,44,48),(0x2edc50c12097bc1e024ba3,44,50),(0xa7f928f11b47fa6c974f2a,44,54),(0xc5f2aeddf8b3a176a61fd,47,47),(0xf0a076eab393803216481e,47,51),(0x1dc58d7681b3789eef0cfd,48,48),(0xa02dca2632b8f94e653343,48,54),(0xf95867a78a5a88d64fb0aa,48,55),(0x2ed369b5a88a05a73ceb22,48,59),(0x3076fa1e425bda4951db9c,50,50),(0x3c4d53228e5d94e7f76f4,50,55),(0x46d0365f01be69e35b3a92,50,59),(0xf6de68d31573e181778e1,53,53),(0x51bcf5fae284d7756be613,55,55),(0x57b37d07c3b1357461419a,55,59),(0x75dd75aea035337a65a383,56,56),(0x5cb2649fb5a1d1e50d968,57,57)]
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
theorem conclusion : AffineWireTree.Solves t754 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N754

namespace W113Vega13.C08.N756
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t756
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t756.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x3e77fc41360e62684a7ce,0x2101001010011,[.raw 2 0x377ddf5 10 0x137020131012d012c06]⟩,⟨2,0x4fcbc73219ae77c3049800,0x1000200111100,[.raw 2 0x1fff55f 8 0x130020139020904]⟩,⟨2,0x22794c468f86345e034982,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13702013102]⟩,⟨2,0x4617868f56d0e4b650e02,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x12f02013102]⟩,⟨2,0x5b1c6bd35c202133242b74,0x1101001010021,[.raw 2 0x177ddfd 6 0x13702012702]⟩,⟨2,0x3c87d355fa30e127db5db4,0x1000100121100,[.raw 2 0x1fdf75f 8 0x130020133020704]⟩,⟨2,0x3b40058119395ecb9340da,0x1001010111002,[.raw 2 0x1f7757f 10 0x13d020704013b020104]⟩,⟨2,0x62ec76b471ff0315496b4c,0x1001000111002,[.raw 2 0x1f7f57f 19 0x13d021935012b012a141f0a1b0a190a104b0f]⟩,⟨2,0x368a9acb2c1639f90a2ec6,0x1001000211001,[.raw 2 0x1f7fd7d 33 0x13d024b3c19397d353232012b062a6422018c1e1e1d141b281914180a1303901b]⟩,⟨2,0x13a6c5f51bb20769a1fdc0,0x1101201010001,[.raw 2 0x177ddfd 6 0x13402012702]⟩,⟨2,0x16b4a002801388ca5e73c,0x2001101110000,[.raw 2 0x3f5d5ff 12 0x13a0201370131012c020308]⟩,⟨2,0x571ea61028b65cb0945f3a,0x2010010000111,[.raw 2 0x3df7fd5 10 0x12c0201370131012d06]⟩,⟨2,0x10fb1e5bfb9b347fdcccb2,0x2110010000111,[.raw 2 0x35f7fd5 10 0x1370131012c06012d02]⟩,⟨2,0xf81faeefa8d735f89bea,0x2110010001111,[.raw 2 0x35f7f55 12 0x1370131012c020308013a02]⟩,⟨2,0x4edf7b968bc1a9fc2513c,0x1020010000111,[.raw 2 0x1ff7fd5 10 0x12c0201330131012d06]⟩,⟨2,0x68e09648645540b284132,0x2101100111000,[.raw 2 0x375f57f 8 0x13602012c020604]⟩,⟨2,0x24483a485828cb79fd1efc,0x1101001010012,[.raw 2 0x177ddf7 12 0x13702013d013b0127020708]⟩,⟨2,0x48a14bf8d590cec8f129e,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013702]⟩,⟨2,0xaa16c8b53d3721de856f2,0x1000110121100,[.raw 2 0x1fd775f 25 0x193c19323230192f012b012832240a1f0a1e1e187d15013302]⟩,⟨2,0x1571d5148b0a80191363da,0x120101010001,[.raw 2 0x37dddfd 14 0x13d0139013506013c0209020306]⟩,⟨2,0x1a3248af57e67d7894f886,0x110111200110,[.raw 2 0x35d5fd7 33 0x4b3c19397d353232012b062a6422018c1e1e1d141b281914180a1303901b013d02]⟩,⟨2,0x1b64baad6549773e473e60,0x110111020110,[.raw 2 0x35d5fd7 21 0x53c05350532052f021f021e041d02180a11013d02]⟩,⟨2,0x2cfb2976eb320f25ae607c,0x121001010011,[.raw 2 0x377ddf5 10 0x133020131012d012c06]⟩,⟨2,0x2e695a77c0ad86877ac246,0x1020110100100,[.raw 2 0x1fd77df 12 0x13a0131012c060133020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t756.length) := [(0x2e74989e5d77e69a639d2e,3,38),(0xe48a418f4eae8c7d984b2,3,40),(0x10f5f068a1f1be7ba63466,3,43),(0x2d5525ee972618b78c04d5c,9,25),(0x2e61e24b7f1c88cba13382,9,42),(0x30933f5a4e7060b699772,13,43),(0x942a231b8f09eea6c93300,13,51),(0x4e4317ea0c4cad739aa990,14,24),(0x78ed119416d52482d1850,14,29),(0x52231bd33de0be8899844,14,43),(0x4e56560d05606e8fe97bac,14,48),(0x28f7943a3c965cb759c2cc,14,53),(0xcf02374344cc497617d7d0,14,60),(0x3ee0030c49dc35375063cc,16,44),(0x77a05305fed23d392be31a,16,50),(0xcd21cbc41525bf07177b6,16,60),(0x1a94dc1a802a155ca6877e,16,61),(0x255ceb6c8c51316b124cc0,17,24),(0x10ea8542db8d10bd860848c,17,55),(0xaecc18740ab45ce7cd2e08,17,60),(0x18d7b79415e49a0b02ded4,20,20),(0x2032a2fbca38900e861ce8,20,56),(0x52f450f969edb89e4d7c,20,61),(0x5683d98feff1ab6fb13e2,21,54),(0x8f63b797816468e76d0cd6,22,44),(0x1f1bf83a27e04b2695c360,23,61),(0x1e80c68a60f6512e51d8,24,27),(0x3d84f7da72ea943321124,24,38),(0x59c8bdd35a6d4f78127ee,24,42),(0xd3186915d198b7e15bb878,24,46),(0xac970633580b2a970bee4,24,56),(0x63cc9ba754dd2348aa71f0,24,58),(0xb3cf48be02c431586ea85e,24,59),(0x2a5938aa92460003c9b6e2,25,61),(0xa118e261bbde7f0cdaba6e,26,45),(0xab612f6af6debd96294fe8,27,29),(0x6a2ab02cf74867aef533a0,27,53),(0xbc0654086be41f61583ce4,29,59),(0x346e961d3c135faed52c04,30,30),(0xc2789550381b31eb8638,30,38),(0x82395c6c25274a256ce5f4,31,50),(0x3ee0030c49dc35375063cc,32,54),(0x37520e9adbacc0ac6fdd26,32,55),(0x36b1343dece09a8db3ad0e,33,55),(0xa2dcad882e437a7d48930,33,61),(0x1f0d29ab1ab5805a90837c,35,40),(0x1e769a3444c8bc94e0d55a,35,41),(0x1cab605e353f71c3075d1b,38,39),(0xa9392226aa6e12fb3d44,38,43),(0x274a40dc37bbf81244174,38,51),(0x1adbe1188cc8a5ba899d0,40,43),(0xb3b5551103a1e9fcd7aea,40,47),(0x7b15ecafaec8f2b235409,40,51),(0x7f96021bdf264f94cf676,42,60),(0xacb19998722cb86e25b0b,43,44),(0x29568bb809685768ac770,43,53),(0x2161c45817560ad651e710,43,54),(0x14c575ccad3bdd9198f999,43,55),(0x709fbe8bb12c3a747eb58,43,61),(0x224c976c3e72503b6f247ed,44,44),(0x1adc9f8bf0678cf036ca7be,47,51),(0x1c844d5066b5682a9524f81,48,54),(0x264906cfe85590211ca6d28,48,61),(0x5d4345827b87cc3371be0a,50,50),(0xb330aeffc1557b4517b537,53,53),(0x128a5cdc8606085920d5d39,53,59),(0xb9f083c5f9f5740ce61608,54,60),(0x9964d00e196eb3ab68e8ae,59,60)]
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
theorem conclusion : AffineWireTree.Solves t756 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N756

namespace W113Vega13.C08.N757
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t757
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t757.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xaf9bc36,0x1000100121100,[.raw 2 0x1fdf75f 8 0x130020133020704]⟩,⟨2,0x14d9930,0x1101001210001,[.raw 2 0x177ddfd 10 0x1370131012e06012702]⟩,⟨2,0x4eaca1b,0x1001002111001,[.raw 2 0x1f7f57d 8 0x12e020304013d02]⟩,⟨2,0x7a2c443,0x1101001010021,[.raw 2 0x177ddfd 6 0x13702012702]⟩,⟨2,0x1f5d955,0x2101001010011,[.raw 2 0x377ddf5 10 0x137020131012d012c06]⟩,⟨2,0x66dd7c,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13702013102]⟩,⟨2,0x7ac2ca2,0x1000200111100,[.raw 2 0x1fff55f 8 0x130020139020904]⟩,⟨2,0xad35d8,0x110101020100,[.raw 2 0x35ddfdf 10 0x13502012f0222020306]⟩,⟨2,0x110b0d6,0x110101021100,[.raw 2 0x35ddf5f 10 0x135020304012f022204]⟩,⟨2,0x2ef59f7,0x1101201010001,[.raw 2 0x177ddfd 6 0x13402012702]⟩,⟨2,0x2d2375,0x2101101011001,[.raw 2 0x375dd7d 8 0x134020304013c02]⟩,⟨2,0x1f2299d,0x111001020011,[.raw 2 0x357dff5 25 0x13302193c19323230192f012b012832240a1f0a1e1e187d15]⟩,⟨2,0x34cb7c,0x110112000110,[.raw 2 0x35d7fd7 8 0x13d02012e020304]⟩,⟨2,0x52a12d4,0x110112001110,[.raw 2 0x35d7f57 8 0x13d020304012e02]⟩,⟨2,0x1084783,0x1020010001111,[.raw 2 0x1ff7f55 12 0x12c020304013a0133013106]⟩,⟨2,0x82e5b51,0x2010010000111,[.raw 2 0x3df7fd5 10 0x12c0201370131012d06]⟩,⟨2,0x300e8b,0x2110010000111,[.raw 2 0x35f7fd5 10 0x1370131012c06012d02]⟩,⟨2,0xc5469a,0x110101001102,[.raw 2 0x35ddf5f 10 0x13b020304012f022204]⟩,⟨2,0x2659ec8,0x121101110000,[.raw 2 0x375d5ff 12 0x13a0133013106012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t757.length) := [(0x31693,0,0),(0x62d4b,0,1),(0x62dea,0,2),(0x62afa,0,3),(0x62af0,0,4),(0x628f3,0,5),(0x62ebf,0,6),(0x62835,0,7),(0x628aa,0,8),(0x62b05,0,9),(0x62b51,0,10),(0x62cea,0,11),(0x6295e,0,12),(0x3162a,1,1),(0x62823,1,2),(0x62b22,1,3),(0x62e1d,1,4),(0x62948,1,5),(0x62d42,1,6),(0x62c2c,1,7),(0x62a81,1,8),(0x62a6a,1,9),(0x62b4c,1,10),(0x62ceb,1,11),(0x628bd,1,12),(0x31629,2,2),(0x62aff,2,3),(0x62c9e,2,4),(0x62afd,2,5),(0x62a14,2,6),(0x627ff,2,7),(0x62c7f,2,8),(0x62c2a,2,9),(0x6292f,2,10),(0x62c0c,2,11),(0x62b3e,2,12),(0x315bb,3,3),(0x62ad5,3,4),(0x62b79,3,5),(0x62b8f,3,6),(0x62b6a,3,7),(0x62b7a,3,8),(0x62b86,3,9),(0x62b89,3,10),(0x62b6b,3,11),(0x62b67,3,12),(0x1294b054,3,13),(0x2c530af5,3,22),(0x3a80906,3,26),(0x188172b9,3,28),(0xa8ece2c,3,30),(0x13495942,3,39),(0x271489c,3,41),(0xaad525d0,3,50),(0x39a8b85,3,51),(0x314a4,4,4),(0x62af4,4,5),(0x62952,4,6),(0x62e87,4,7),(0x629ba,4,8),(0x6297f,4,9),(0x62eff,4,10),(0x62a5a,4,11),(0x62896,4,12),(0x31722,5,5),(0x6296f,5,6),(0x62abd,5,7),(0x62b91,5,8),(0x62c92,5,9),(0x629b1,5,10),(0x62692,5,11),(0x630d6,5,12),(0x3146c,6,6),(0x62e29,6,7),(0x62874,6,8),(0x62ee1,6,9),(0x62f74,6,10),(0x6225d,6,11),(0x62e7e,6,12),(0x1976c4f3,6,54),(0x313ba,7,7),(0x62ba1,7,8),(0x6295b,7,9),(0x627f0,7,10),(0x62e93,7,11),(0x62f45,7,12),(0x315f9,8,8),(0x62cf7,8,9),(0x62b6e,8,10),(0x62825,8,11),(0x63094,8,12),(0x316ac,9,9),(0x6294e,9,10),(0x628e5,9,11),(0x62cf6,9,12),(0x2a74a463,9,29),(0xd9220a8a,9,45),(0xef73518,9,47),(0x2fd65cd0,9,51),(0x2daf9329,9,57),(0x27d900e8,9,58),(0x8541965a,9,60),(0x3137f,10,10),(0x632cf,10,11),(0x62a5f,10,12),(0x31414,11,11),(0x62e62,11,12),(0x31104,12,12),(0x754959b,17,54),(0xee354e7,24,34),(0x181cd42,24,57),(0x194332b,24,59),(0xed160af,25,35),(0x614da48,25,54),(0x2a81478c,29,35),(0x16f007b,30,54),(0x2102557,31,51),(0xc2ba9fb,31,54),(0xf18c5e,34,47),(0x4f726bc,34,53),(0x8163a535,35,44),(0x4eccd3d7,35,45),(0x230d3c24,35,46),(0x2b007bb2,35,51),(0xc1ed349f,35,54),(0x3d166402,35,55),(0x2c4aefdb,35,57),(0x73f4e719,35,60),(0x24c6e5f,37,43),(0xc847e81,39,49),(0x447eade8,39,59),(0x214d3e,40,43),(24000,40,55),(0x2c872c,43,44),(0x1f71686,43,45),(0xeb6cbb,43,51),(0x2297994,43,54),(0x49e86b7,43,55),(0xb8b26c,43,57),(0x1617d1d,43,59),(0x119875b,43,60),(0x2ef1727,44,44),(0x4961c97,46,54),(0x29e8e43e,48,54),(0x5085086,49,55),(0x63cc12d7,51,57),(0x606c0db,51,59),(0x1ff66ebe,54,55),(0x8261822,54,56),(0x90893a3,54,59),(0x11d8ce47,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(26541,![4,-2,12,0,-9,-4,-10,-40,-4,1,16,-30,29]),(0x880c0,![8,7,-16,0,1,-7,-9,20,-9,40,16,-34,1]),(0x16d2b2,![2,1,-19,0,-2,20,13,16,21,7,-7,10,-40]),(0x10eaec,![8,-22,40,0,-15,-2,-10,-34,1,2,1,-6,15]),(0x1644c3,![13,11,-16,0,3,-4,-40,12,-12,-1,5,-39,40]),(0x58c8e,![7,-1,-15,0,-3,18,39,-14,3,40,-25,-34,9]),(0xa2ddd,![31,-6,-17,0,31,-40,6,-24,6,-6,-9,7,1]),(0x61f3b,![6,8,34,0,-8,-16,-20,-22,-11,1,-10,-10,40]),(0x630af,![7,0,18,0,-21,-4,-35,32,-2,-12,40,-19,-16]),(0x2b9ba,![15,2,-18,0,10,14,2,0,-18,16,1,-40,5]),(0x494eb,![6,-9,-3,0,12,23,-11,-8,-25,-40,-2,9,1]),(0x5971d,![37,16,-2,0,11,-40,18,-12,-25,-3,19,13,-18])]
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
theorem conclusion : AffineWireTree.Solves t757 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N757

namespace W113Vega13.C08.N760
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t760
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t760.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x51bd4,0x1000100121100,[.raw 2 0x1fdf75f 10 0x1300201330131012f06]⟩,⟨2,0x25587,0x1101021010011,[.raw 2 0x177ddf5 8 0x12f020b04013702]⟩,⟨2,0x4bf1c,0x1001000111002,[.raw 2 0x1f7f57f 19 0x139021935012b012a141f0a1b0a190a104b0f]⟩,⟨2,65909,0x1121001010011,[.raw 2 0x177ddf5 27 0x53805360a33052e052d0a2c0220021d0210020e020d1417013702]⟩,⟨2,7360,0x2101100111000,[.raw 2 0x375f57f 8 0x13602012c020604]⟩,⟨2,13803,0x111011020011,[.raw 2 0x3575ff5 10 0x1330131012f06013002]⟩,⟨2,6199,0x10110201100,[.raw 2 0x3dd7f5f 23 0x137020a380a330532052c282302190e130211020e3213]⟩,⟨2,60088,0x121001010011,[.raw 2 0x377ddf5 29 0x1330205391e37053605340532142d192c05250220021f0410020e2819]⟩,⟨2,16814,0x110101021100,[.raw 2 0x35ddf5f 12 0x1380137013506012f022204]⟩,⟨2,16035,0x110110201100,[.raw 2 0x35d7f5f 8 0x13102012e020104]⟩,⟨2,14953,0x110110201110,[.raw 2 0x35d7f57 8 0x131020104012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t760.length) := [(26858,0,0),(53294,0,1),(53528,0,2),(53517,0,3),(53474,0,4),(53777,0,5),(53193,0,6),(53615,0,7),(53285,0,8),(53601,0,9),(53431,0,10),(53065,0,11),(53781,0,12),(26919,1,1),(53658,1,2),(53573,1,3),(53574,1,4),(53175,1,5),(53965,1,6),(53353,1,7),(53827,1,8),(53325,1,9),(53655,1,10),(54165,1,11),(53213,1,12),(0x98dd8,1,14),(35772,1,31),(0xa107d,1,55),(0x26bb83,1,57),(26602,2,2),(53227,2,3),(53356,2,4),(53667,2,5),(53675,2,6),(53827,2,7),(53865,2,8),(54280,2,9),(53323,2,10),(53219,2,11),(53359,2,12),(0x8b814,2,54),(26682,3,3),(53491,3,4),(53568,3,5),(53610,3,6),(53762,3,7),(53692,3,8),(53881,3,9),(53504,3,10),(53446,3,11),(53392,3,12),(0x151eeb,3,44),(0x75011,3,48),(0x13d632,3,54),(0x38aee8,3,57),(26774,4,4),(53481,4,5),(53635,4,6),(53611,4,7),(53667,4,8),(53625,4,9),(53527,4,10),(53571,4,11),(53373,4,12),(26921,5,5),(53002,5,6),(53580,5,7),(53106,5,8),(53445,5,9),(53438,5,10),(52948,5,11),(53978,5,12),(27113,6,6),(53188,6,7),(53966,6,8),(53234,6,9),(53730,6,10),(54498,6,11),(53022,6,12),(26688,7,7),(53076,7,8),(52999,7,9),(53652,7,10),(53464,7,11),(53836,7,12),(26862,8,8),(53071,8,9),(53718,8,10),(54364,8,11),(53254,8,12),(26325,9,9),(53658,9,10),(53726,9,11),(53899,9,12),(41909,9,29),(0x18435d,9,36),(0x2b2d3d,9,44),(0x243b11,9,45),(0xe61e8,9,54),(26810,10,10),(53752,10,11),(53316,10,12),(27307,11,11),(52674,11,12),(0x20816,11,44),(0xf863b,11,47),(26933,12,12),(46097,13,47),(0x38a74,14,44),(0x558df,14,47),(0x5b509,14,48),(0x2db48,17,48),(0x92164,24,36),(89556,24,45),(0xc2323,24,46),(5841,24,52),(0x68a75,25,51),(0x257b6,26,54),(0x2d9f4,27,53),(0x283bd,27,54),(0x275aa,29,51),(0x5f4d4,30,57),(0x3dabd,31,47),(17974,31,48),(0x1ef4c,31,53),(0x162590,35,35),(0x208aa,35,37),(22322,35,40),(0xef6a0,35,44),(0x1a21d1,35,45),(0x565a0,35,46),(8438,35,47),(0x16a7f3,35,54),(0x2af856,35,56),(0x8cbb4,35,57),(0x1bca9f,36,56),(5984,37,43),(2483,37,50),(0xceb38,37,51),(0x4e3c3,39,57),(4045,40,47),(29670,40,51),(1913,42,53),(57751,43,52),(12970,43,54),(13212,43,57),(0x28940,44,49),(52298,44,54),(0x7ac6c,44,57),(0x8ea78,45,56),(0xaebba,45,57),(0x27cc4,46,50),(0x1f059,46,51),(92921,46,53),(0x1db04,47,47),(0xca404,47,56),(0x1f6ce,47,57),(0x8e43f,48,55),(0x402dc,50,52),(0x7fbb7,50,54),(0x590bb,50,56),(0xf4711,51,52),(0xaaf5a,51,56),(0x73493,51,57),(0x59062,53,56),(0xa1ffd,53,57),(0x67eba,54,56),(0x38400,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1968,![5,8,40,-14,-15,3,7,-27,11,22,-17,-9,4]),(2317,![1,-6,29,16,7,-7,-9,-22,-18,-40,8,15,13]),(2918,![15,-21,1,0,-4,22,-32,9,-23,4,-7,-40,25])]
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
theorem conclusion : AffineWireTree.Solves t760 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N760

namespace W113Vega13.C08.N763
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t763
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t763.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2a0bd,0x1101201010001,[.raw 2 0x177ddfd 6 0x13402012702]⟩,⟨2,29437,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0x2b0fa,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x13b0222040139020304]⟩,⟨2,63422,0x1001002111001,[.raw 2 0x1f7f57d 8 0x12e020304013902]⟩,⟨2,43045,0x1121001010011,[.raw 2 0x177ddf5 27 0x53805360a33052e052d0a2c0220021d0210020e020d1417013702]⟩,⟨2,0x31d89,0x1000100121100,[.raw 2 0x1fdf75f 8 0x130020133020704]⟩,⟨2,17015,0x2010010000111,[.raw 2 0x3df7fd5 25 0x12c02053b0a3814360534052e0a2d05250220061e02112815]⟩,⟨2,0x1a77b,0x2010010001111,[.raw 2 0x3df7f55 12 0x12c02030401390136012e06]⟩,⟨2,41418,0x121001010011,[.raw 2 0x377ddf5 23 0x13302053b143705360a2d0f2c022002120410020e1913]⟩,⟨2,83426,0x110121001110,[.raw 2 0x35ddf57 10 0x139020304013b022204]⟩,⟨2,61058,0x110101021110,[.raw 2 0x35ddf57 12 0x1380135012706013b022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t763.length) := [(17068,0,0),(34526,0,1),(34020,0,2),(33993,0,3),(34195,0,4),(34301,0,5),(34081,0,6),(34120,0,7),(33966,0,8),(34543,0,9),(34600,0,10),(33851,0,11),(34265,0,12),(16962,1,1),(34078,1,2),(34317,1,3),(34339,1,4),(33988,1,5),(34397,1,6),(34464,1,7),(34517,1,8),(33705,1,9),(33812,1,10),(34533,1,11),(33929,1,12),(0x8401cb,1,35),(17655,2,2),(34078,2,3),(34208,2,4),(33960,2,5),(34225,2,6),(33524,2,7),(34286,2,8),(34368,2,9),(34116,2,10),(34501,2,11),(34404,2,12),(0x1c1120,2,54),(17456,3,3),(33909,3,4),(34186,3,5),(33742,3,6),(34294,3,7),(34029,3,8),(34511,3,9),(34955,3,10),(34370,3,11),(34302,3,12),(0xee4f2,3,44),(0x1724a0,3,48),(0xacf99,3,50),(45810,3,54),(0x3bca43,3,58),(17101,4,4),(34241,4,5),(34344,4,6),(34188,4,7),(34241,4,8),(34290,4,9),(34171,4,10),(34032,4,11),(34207,4,12),(17101,5,5),(34560,5,6),(34604,5,7),(34537,5,8),(33919,5,9),(33683,5,10),(34290,5,11),(34102,5,12),(17100,6,6),(33989,6,7),(33903,6,8),(34476,6,9),(34143,6,10),(33638,6,11),(34476,6,12),(17211,7,7),(33830,7,8),(34470,7,9),(34608,7,10),(33773,7,11),(34340,7,12),(16856,8,8),(34770,8,9),(34664,8,10),(33741,8,11),(34549,8,12),(16573,9,9),(33525,9,10),(35088,9,11),(33801,9,12),(0x111f2b,9,29),(0xd4787,9,36),(0x333b94,9,44),(0x1ecfcf,9,45),(0x20bfbd,9,48),(0x15755a,9,54),(0x12832a,9,59),(17046,10,10),(35051,10,11),(33731,10,12),(16936,11,11),(34586,11,12),(17054,12,12),(81785,13,56),(22700,18,56),(0x2353c,22,56),(7258,24,31),(0x8e7a7,24,46),(0x2ce50,24,56),(0x264ad,25,56),(0x4ab53,25,58),(12991,27,29),(22878,27,54),(0x1bd04,27,57),(7115,29,29),(15302,29,43),(63613,29,51),(0x86a41,29,57),(77463,29,58),(0x3b1ea,31,53),(21288,31,57),(0x58de1,31,58),(0x1d6e2,34,47),(0x22afa8,34,53),(0xb1858,34,54),(0x36f04,34,57),(0x2eae52,34,59),(0xef825,35,44),(0x7aad4,35,47),(0x10090b,35,51),(0x2b9437,35,54),(0x6ffbf,36,58),(10949,40,58),(30340,41,56),(80490,43,44),(17272,43,45),(24627,43,46),(5126,43,52),(0x1cdf0,43,54),(33046,43,57),(16774,43,58),(13242,43,59),(0x11af68,44,44),(0x7418e,44,46),(0x7ec91,44,48),(0x657df,44,54),(0xbc640,44,56),(0x93209,44,58),(0x4edbb,44,59),(0x19043,46,50),(27878,46,51),(0x1887d,46,56),(0x6ccca,46,57),(0x1e347c,46,58),(0x55fc2,48,48),(0x8682e,50,55),(0x68a5a,51,55),(0x1983de,52,56),(23708,53,55),(0x663fe,54,56),(0x5d066,56,58),(0x2c6f0,56,59),(0x3fdfe,58,59),(0x4bcee,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2ccc8,![1,0,-4,1,0,1,-1,3,0,0,1,-1,-1]),(174,![6,4,-40,13,-2,7,-5,25,-4,-4,10,-7,-7]),(523,![17,-21,1,10,3,-17,16,17,27,-40,-31,32,-20]),(748,![4,5,0,1,16,27,-15,-23,-28,-40,5,11,-1]),(1222,![4,2,-13,-40,14,18,24,4,-1,-5,-34,-29,4])]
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
theorem conclusion : AffineWireTree.Solves t763 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N763

namespace W113Vega13.C08.N764
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t764
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t764.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1a6a1,0x110112001110,[.raw 2 0x35d7f57 8 0x139020304012e02]⟩,⟨2,0x3d9f7,0x1000100121100,[.raw 2 0x1fdf75f 8 0x130020133020704]⟩,⟨2,0x2570b,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,653,0x1101201010011,[.raw 2 0x177ddf5 8 0x134020104013702]⟩,⟨2,67475,0x1121001010011,[.raw 2 0x177ddf5 27 0x53805360a33052e052d0a2c0220021d0210020e020d1417013702]⟩,⟨2,71095,0x1101021010011,[.raw 2 0x177ddf5 8 0x12f020b04013702]⟩,⟨2,98072,0x1001002111001,[.raw 2 0x1f7f57d 8 0x12e020304013902]⟩,⟨2,95626,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,12464,0x111001020011,[.raw 2 0x357dff5 30 0x133022d3928372d325f302d2f052c022b041e161814171210020f01c319]⟩,⟨2,1022,0x2101101111000,[.raw 2 0x375d57f 25 0x53a0a3814360a340532052e142d0525081e02113215012c02]⟩,⟨2,51634,0x121101111000,[.raw 2 0x375d57f 21 0x53a1e371e3637331e2d01260c1e0a1c5511012c02]⟩,⟨2,88004,0x110101021100,[.raw 2 0x35ddf5f 10 0x135020304012f022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t764.length) := [(9091,0,0),(18088,0,1),(18260,0,2),(18349,0,3),(18133,0,4),(17862,0,5),(18072,0,6),(18239,0,7),(18029,0,8),(18082,0,9),(18224,0,10),(18164,0,11),(18114,0,12),(8973,1,1),(18210,1,2),(17971,1,3),(18219,1,4),(18038,1,5),(18168,1,6),(18011,1,7),(18175,1,8),(17914,1,9),(17978,1,10),(18318,1,11),(18280,1,12),(0x38928,1,54),(9210,2,2),(18127,2,3),(18028,2,4),(18143,2,5),(18140,2,6),(17989,2,7),(18003,2,8),(18553,2,9),(18108,2,10),(17730,2,11),(17926,2,12),(0x1c40e7,2,54),(9313,3,3),(17989,3,4),(18172,3,5),(17735,3,6),(18158,3,7),(17416,3,8),(18124,3,9),(18703,3,10),(17797,3,11),(18313,3,12),(0x18d1d,3,43),(0x19461b,3,44),(0x300db,3,47),(0xa08f6,3,48),(0xa3450,3,50),(0x14e99b,3,54),(78892,3,57),(9050,4,4),(18342,4,5),(18061,4,6),(17937,4,7),(18086,4,8),(18182,4,9),(18109,4,10),(18063,4,11),(18248,4,12),(8770,5,5),(18470,5,6),(18631,5,7),(18811,5,8),(17758,5,9),(17749,5,10),(18653,5,11),(17786,5,12),(9095,6,6),(17707,6,7),(18131,6,8),(18304,6,9),(17942,6,10),(18060,6,11),(18270,6,12),(8867,7,7),(17395,7,8),(18138,7,9),(18571,7,10),(17817,7,11),(18615,7,12),(9081,8,8),(18259,8,9),(17808,8,10),(17976,8,11),(18438,8,12),(9004,9,9),(17970,9,10),(18318,9,11),(18150,9,12),(0xf502a,9,29),(0x38a11,9,31),(0x5a93a,9,36),(0x302904,9,44),(0x598e86,9,45),(0x81556,9,48),(0x79663,9,57),(9249,10,10),(18126,10,11),(18062,10,12),(8959,11,11),(18232,11,12),(0x28273e,11,58),(8876,12,12),(0x2b078,13,56),(0x2741a,17,59),(0x2bfd4,18,56),(11495,24,29),(13954,24,31),(0x1c382,24,45),(0x65ec4,24,55),(0x1e6e2,24,59),(94259,25,35),(29115,25,58),(49857,27,56),(0x40b1e,29,35),(0x71ed8,29,58),(0x1ac29,30,58),(0x5c522,31,58),(0xa2fa2,31,59),(0x24b25,34,44),(0x29600,35,45),(0x147db7,35,47),(0x26c62b,35,54),(7883,35,55),(0x240cf5,35,58),(46052,36,43),(0x269579,36,58),(43174,37,43),(99887,37,58),(0x33e98,39,54),(51,40,56),(31981,41,56),(2576,42,58),(16860,43,44),(27320,43,45),(5824,43,46),(22050,43,50),(65488,43,52),(11317,43,54),(15710,43,56),(0x96225,44,44),(0x3a1da,44,50),(0x3a092,44,54),(0x7c07b,44,59),(0x2dd4a,45,46),(0x660df,46,54),(0x2a151,47,56),(82200,48,54),(31096,48,55),(0xa3d83,48,59),(0xba125,50,56),(0x97bf5,50,59),(0x6fd81,52,56),(0x50e7a,54,59),(0x43aa1,55,57),(0x3f26a,57,58),(56416,58,59),(0x44801,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(89780,![0,1,-4,0,0,1,-1,2,0,-1,1,0,0]),(544,![1,-12,40,-4,-1,-11,7,-19,2,8,-13,-3,3]),(42964,![0,2,-1,-3,0,1,4,0,2,-1,-3,1,-2]),(1400,![3,28,-40,4,-2,12,-1,24,6,15,9,-12,-23]),(73576,![1,0,-1,-1,-1,4,-2,-3,-3,1,1,-2,2]),(534,![6,4,-8,-15,-10,40,-16,-33,-28,14,11,-23,23]),(1166,![12,-8,9,40,-7,-17,-16,17,-32,0,33,-10,1])]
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
theorem conclusion : AffineWireTree.Solves t764 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N764

namespace W113Vega13.C08.N766
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t766
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t766.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x376c1,0x1000100121100,[.raw 2 0x1fdf75f 8 0x130020133020704]⟩,⟨2,13003,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0x18a29,0x1101201010001,[.raw 2 0x177ddfd 6 0x13402012702]⟩,⟨2,88594,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x13b0222040139020304]⟩,⟨2,51340,0x1001002111001,[.raw 2 0x1f7f57d 8 0x12e020304013902]⟩,⟨2,0x195d4,0x1001020111001,[.raw 2 0x1f7f57d 10 0x13b0222020306013902]⟩,⟨2,68415,0x1101021010011,[.raw 2 0x177ddf5 8 0x12f020b04013702]⟩,⟨2,57450,0x1121001010011,[.raw 2 0x177ddf5 27 0x53805360a33052e052d0a2c0220021d0210020e020d1417013702]⟩,⟨2,0x1f686,0x2010010000111,[.raw 2 0x3df7fd5 25 0x12c02053b0a3814360534052e0a2d05250220061e02112815]⟩,⟨2,21584,0x2010010001111,[.raw 2 0x3df7f55 12 0x12c02030401390136012e06]⟩,⟨2,10929,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,2000,0x121101111000,[.raw 2 0x375d57f 27 0x53b14370f361e330a2d05250220041e021c02110a032317012c02]⟩,⟨2,35054,0x110101021110,[.raw 2 0x35ddf57 12 0x1380135012706013b022204]⟩,⟨2,38462,0x111201010001,[.raw 2 0x357ddfd 10 0x1370134013306013a02]⟩,⟨2,52717,0x110121001110,[.raw 2 0x35ddf57 10 0x139020304013b022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t766.length) := [(4431,0,0),(8178,0,1),(7989,0,2),(8978,0,3),(9043,0,4),(9082,0,5),(8467,0,6),(8355,0,7),(8860,0,8),(8896,0,9),(9186,0,10),(9148,0,11),(8899,0,12),(4371,1,1),(9263,1,2),(8778,1,3),(8189,1,4),(8795,1,5),(8993,1,6),(8867,1,7),(8585,1,8),(8244,1,9),(8552,1,10),(8814,1,11),(8835,1,12),(0x308a1,1,35),(4188,2,2),(8734,2,3),(7871,2,4),(8973,2,5),(8784,2,6),(9174,2,7),(8782,2,8),(8963,2,9),(9109,2,10),(8853,2,11),(8677,2,12),(3861,3,3),(8976,3,4),(8575,3,5),(8945,3,6),(8424,3,7),(8411,3,8),(8760,3,9),(8546,3,10),(8434,3,11),(8471,3,12),(0x1b25d,3,43),(4487,4,4),(8977,4,5),(8364,4,6),(8607,4,7),(8662,4,8),(9131,4,9),(9345,4,10),(8711,4,11),(9005,4,12),(4398,5,5),(8019,5,6),(8233,5,7),(7854,5,8),(8529,5,9),(8970,5,10),(8162,5,11),(8998,5,12),(4617,6,6),(9404,6,7),(9757,6,8),(9409,6,9),(8009,6,10),(8541,6,11),(8278,6,12),(4343,7,7),(9612,7,8),(8949,7,9),(7943,7,10),(9019,7,11),(8247,7,12),(4753,8,8),(8955,8,9),(7616,8,10),(8378,8,11),(8112,8,12),(3548,9,9),(7552,9,10),(9434,9,11),(8121,9,12),(88034,9,29),(0x217736,9,36),(0x3b167c,9,44),(0x4241a6,9,45),(0x1c73e5,9,54),(0xe6607,9,58),(63691,9,59),(4400,10,10),(8686,10,11),(8835,10,12),(3759,11,11),(8827,11,12),(0x5cb0f,11,56),(4328,12,12),(0x52a3b,13,56),(51011,19,56),(0x5fdc3,22,51),(0x2b0fa,22,59),(69977,24,35),(0x18c6a,24,44),(0x6352f,24,46),(0x71c3c,26,54),(31693,27,29),(0x28a94,27,54),(0x31815,27,57),(0x2cb7a,27,59),(3281,29,43),(0x41cfb,29,51),(0xa8d9f,29,59),(0xa3307,31,51),(15162,31,53),(0x20b1f,31,54),(0x30175,31,57),(0x29e9fb,34,51),(0x181b74,34,53),(0x169d0e,34,57),(0x13c50c,34,59),(0x2fecd,35,35),(0xba310,35,39),(0x185b67,35,44),(0x2dde2e,35,47),(0x5a8ff,35,48),(0x1d669b,35,54),(0x2600a,35,58),(0x714ae,36,56),(5763,37,43),(482,40,43),(58827,43,44),(21716,43,45),(34781,43,52),(5707,43,53),(80217,43,54),(3302,43,55),(12500,43,57),(23085,43,59),(0x159cbd,44,44),(0x2cd63,44,48),(0xba1e4,44,54),(0x1220c4,44,55),(0x13b529,44,56),(0x7bef8,44,59),(0xbc53f,46,50),(0x179a3e,46,51),(0xf8358,46,56),(41850,48,48),(0x67495,48,58),(0x716ab,50,54),(0xc19ee,50,55),(0xac99b,50,56),(0x85d65,53,56),(0xe322a,54,56),(0x49476,56,56),(0xfbde3,56,57),(0x4ca67,56,59),(0xad19a,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2250,![7,5,-40,7,-2,8,-4,25,-3,-8,10,6,-10]),(542,![3,-14,5,0,12,5,11,-4,-2,-40,-17,22,-8]),(575,![9,2,0,-1,11,21,-36,-28,-40,-16,28,-4,16]),(213,![29,-21,0,-22,11,-15,15,21,-26,-5,-9,-40,4]),(1359,![2,-5,12,40,-5,-6,-12,14,0,-8,-6,-10,11])]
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
theorem conclusion : AffineWireTree.Solves t766 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N766

namespace W113Vega13.C08.N768
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t768
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t768.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xe72f5f5,0x1000100121100,[.raw 2 0x1fdf75f 8 0x130020133020704]⟩,⟨2,0x402ad5c,0x2101100111000,[.raw 2 0x375f57f 8 0x13602012c020604]⟩,⟨2,0x49a15e,0x1121001010011,[.raw 2 0x177ddf5 31 0x283c19380f36192e192c01260e1d0416061404110410060e040d4b1b013702]⟩,⟨2,0x84f0da4,0x1101021010011,[.raw 2 0x177ddf5 8 0x12f020b04013702]⟩,⟨2,0x480c88,0x1101001210011,[.raw 2 0x177ddf5 23 0xa3c053805361e23021a02190a130211040e2813013702]⟩,⟨2,0x4d9246b,0x1001002111001,[.raw 2 0x1f7f57d 10 0x1380137012e06013902]⟩,⟨2,0x20209d6,0x2101101111000,[.raw 2 0x375d57f 8 0x136020604012c02]⟩,⟨2,0x97f30a,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c020136020604]⟩,⟨2,0x90641c9,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x1e10db1,0x110112000110,[.raw 2 0x35d7fd7 10 0x1390201380137012e06]⟩,⟨2,0x393eb4f,0x110112001110,[.raw 2 0x35d7f57 10 0x1390138013706012e02]⟩,⟨2,0x15fe54d,0x121101111000,[.raw 2 0x375d57f 10 0x1330131012d06012c02]⟩,⟨2,0x57ab07b,0x110101021100,[.raw 2 0x35ddf5f 12 0x1380137013506012f022204]⟩,⟨2,0x37b794a,0x110201010001,[.raw 2 0x35fddfd 12 0x13c0137013406013a020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t768.length) := [(0x32333,0,0),(0x6446f,0,1),(0x64467,0,2),(0x646cc,0,3),(0x646c0,0,4),(0x64780,0,5),(0x64751,0,6),(0x64541,0,7),(0x64770,0,8),(0x6485f,0,9),(0x646ae,0,10),(0x64543,0,11),(0x6456f,0,12),(0x3233f,1,1),(0x646fe,1,2),(0x6462b,1,3),(0x64531,1,4),(0x6470b,1,5),(0x6472e,1,6),(0x645ee,1,7),(0x6462f,1,8),(0x6472e,1,9),(0x64607,1,10),(0x64620,1,11),(0x64670,1,12),(0x32165,2,2),(0x6464b,2,3),(0x64544,2,4),(0x648d7,2,5),(0x648c6,2,6),(0x64a2c,2,7),(0x645ac,2,8),(0x646f5,2,9),(0x644f1,2,10),(0x645be,2,11),(0x64565,2,12),(0x322d9,3,3),(0x6471b,3,4),(0x64600,3,5),(0x645b5,3,6),(0x645ad,3,7),(0x6464d,3,8),(0x6460a,3,9),(0x645a6,3,10),(0x645f5,3,11),(0x645b8,3,12),(0x529553a5,3,44),(0x3c36ce32,3,48),(0x1998d0c8,3,52),(0x37357e46,3,54),(0x493fd16e,3,58),(0x32342,4,4),(0x64595,4,5),(0x64589,4,6),(0x645aa,4,7),(0x648cc,4,8),(0x64625,4,9),(0x64648,4,10),(0x6479d,4,11),(0x64619,4,12),(0x32127,5,5),(0x6441f,5,6),(0x644df,5,7),(0x6471d,5,8),(0x645da,5,9),(0x6483a,5,10),(0x647df,5,11),(0x645f4,5,12),(0x322b2,6,6),(0x648a2,6,7),(0x642c5,6,8),(0x644fc,6,9),(0x64663,6,10),(0x64636,6,11),(0x647dc,6,12),(0x323f8,7,7),(0x642ce,7,8),(0x646b9,7,9),(0x64561,7,10),(0x64578,7,11),(0x6477d,7,12),(0x3235c,8,8),(0x63fbd,8,9),(0x64474,8,10),(0x64707,8,11),(0x64783,8,12),(0x32072,9,9),(0x648a1,9,10),(0x644d0,9,11),(0x6481e,9,12),(0x2eed5dac,9,37),(0x2350072,9,40),(0xe3642d15,9,45),(0x3fe375d6,9,52),(0x15b13bcc,9,54),(0xb2be29bc,9,58),(0x32385,10,10),(0x64391,10,11),(0x64579,10,12),(0x3236a,11,11),(0x6461c,11,12),(0x7eab93c4,11,59),(0x75945b4e,11,60),(0x32261,12,12),(0x760b0d1,14,56),(0x42f76da,14,59),(0x2390515,14,60),(0x138ef05a,16,56),(0x167971cc,17,55),(0xa2c41db,17,59),(0x87d9809,18,56),(0xf7031f2,18,60),(0xe4b4bdc,20,35),(0x19ef60f,24,31),(0x5a1e981,24,35),(0xb95fc1,24,58),(0x9cb81ef,25,56),(0x2e334775,27,60),(0x3b120a22,29,35),(0x5e7d7,29,43),(0x892839,31,43),(0x175d272d,31,51),(0x19f24535,31,54),(0x33723972,31,55),(0x6f9e4ce,31,60),(0x392ab63a,35,44),(0x4eb03796,35,45),(0x98c2e70,35,47),(0x92282d5b,35,54),(0x3d6cf931,35,58),(0x182281b,35,60),(0x53fa7de5,36,56),(0x125956e,37,43),(0x6780ae6,37,56),(0x1d7b86,40,43),(0x32566,40,51),(0x3d8299,43,44),(0x2bfdbd4,43,45),(0x37154c4,43,54),(0x83db50,43,58),(0x17fd1b6,43,60),(0x5b009418,44,55),(0x2ad03e9,48,55),(0x228b516,49,54),(0x390673b,50,54),(0x24254722,50,56),(0x2b54161,50,59),(0x5dc41db,51,54),(0x18c2c31e,52,59),(0x18b33551,53,54),(0x20057d16,54,55),(0x8c33e6,54,59),(0x1062dc36,55,58),(0x4cb2eab2,55,59),(0x19e7c4a4,56,56),(0x3f3ee7f5,56,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x3224fe,![1,0,1,0,-1,-2,-4,0,-3,0,4,1,3]),(0x2ebe84,![2,3,-40,0,0,17,18,18,-4,1,5,-13,-13]),(0x9589f,![10,5,2,0,2,-40,6,37,18,-1,3,24,-25]),(0x3c2e79,![13,8,7,0,-11,-5,-10,9,-40,0,31,0,1]),(0x9e132,![33,17,-36,0,-11,0,-40,30,-13,11,22,-7,0]),(0x94ae49,![2,0,-1,0,0,2,2,-2,0,2,0,-4,-2]),(0xb9a7cf,![1,0,1,0,0,0,-2,-4,1,-1,1,2,-1]),(0x15def5,![4,-5,-3,0,15,27,-9,-5,-34,-40,-14,-11,18]),(0x2041f,![27,4,-40,-1,-2,8,-17,-15,-1,17,35,-27,-13]),(0x102c6f8,![1,3,2,0,-1,0,-1,-1,0,0,-2,-4,2]),(0x4d963,![19,11,15,3,-8,-26,-18,1,-30,-40,31,12,11]),(0x4ff19,![1,-3,-1,3,15,5,-29,-40,31,-19,-8,19,-2])]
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
theorem conclusion : AffineWireTree.Solves t768 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N768

namespace W113Vega13.C08.N769
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t769
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t769.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xfa022cc,0x1000100121100,[.raw 2 0x1fdf75f 8 0x130020133020704]⟩,⟨2,0x571d2e8,0x1101021010011,[.raw 2 0x177ddf5 8 0x12f020b04013702]⟩,⟨2,0x39e0b6e,0x1101001210011,[.raw 2 0x177ddf5 23 0xa380a330532052c282302190e130211020e3213013702]⟩,⟨2,0x206c15d,0x2101101111000,[.raw 2 0x375d57f 8 0x136020604012c02]⟩,⟨2,0x876a9a0,0x1001002111001,[.raw 2 0x1f7f57d 10 0x1380137012e06013902]⟩,⟨2,0x3fd06f,0x110112000110,[.raw 2 0x35d7fd7 10 0x1390201380137012e06]⟩,⟨2,0x5c63f87,0x110112001110,[.raw 2 0x35d7f57 10 0x1390138013706012e02]⟩,⟨2,0x50006d2,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c020136020604]⟩,⟨2,0x4668c2e,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0xe7d0ae,0x2101100111000,[.raw 2 0x375f57f 8 0x13602012c020604]⟩,⟨2,0x380876,0x121101111000,[.raw 2 0x375d57f 10 0x1330131012d06012c02]⟩,⟨2,0x6487f2d,0x111201010001,[.raw 2 0x357ddfd 10 0x1370134013306013a02]⟩,⟨2,0x198629b,0x110101021100,[.raw 2 0x35ddf5f 12 0x1380137013506012f022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t769.length) := [(0xc6dc9,0,0),(0x18dc86,0,1),(0x18dae5,0,2),(0x18d989,0,3),(0x18db4d,0,4),(0x18db72,0,5),(0x18d9dd,0,6),(0x18dc6f,0,7),(0x18d9aa,0,8),(0x18dbed,0,9),(0x18db8d,0,10),(0x18dbbf,0,11),(0x18dc57,0,12),(0xc6d19,1,1),(0x18dc2d,1,2),(0x18dc8b,1,3),(0x18db5b,1,4),(0x18d678,1,5),(0x18d7bd,1,6),(0x18e101,1,7),(0x18d6ee,1,8),(0x18d9a9,1,9),(0x18de31,1,10),(0x18db83,1,11),(0x18de47,1,12),(0x34e7aa29,1,60),(0xc6ba0,2,2),(0x18db06,2,3),(0x18da44,2,4),(0x18de65,2,5),(0x18df1e,2,6),(0x18db98,2,7),(0x18deef,2,8),(0x18dda0,2,9),(0x18d8ee,2,10),(0x18d946,2,11),(0x18d824,2,12),(0xc6822,3,3),(0x18da4e,3,4),(0x18dbec,3,5),(0x18dbec,3,6),(0x18d55e,3,7),(0x18e178,3,8),(0x18e2c6,3,9),(0x18d7a8,3,10),(0x18d8e8,3,11),(0x18de30,3,12),(0x46ea765d,3,35),(0x6c57a76,3,43),(0xe59bbb8a,3,44),(0x4bfb813e,3,50),(0x349b01bc,3,55),(0x14fae9c7,3,59),(0xc6dba,4,4),(0x18de51,4,5),(0x18dcdc,4,6),(0x18d864,4,7),(0x18dc43,4,8),(0x18db86,4,9),(0x18da36,4,10),(0x18db5a,4,11),(0x18d9c4,4,12),(0xc6c38,5,5),(0x18d8c5,5,6),(0x18d9c1,5,7),(0x18d362,5,8),(0x18d83b,5,9),(0x18e08b,5,10),(0x18db1d,5,11),(0x18de13,5,12),(0xc6d0a,6,6),(0x18d530,6,7),(0x18d9ef,6,8),(0x18db18,6,9),(0x18deaa,6,10),(0x18daf2,6,11),(0x18dd18,6,12),(0xc6de3,7,7),(0x18ddb3,7,8),(0x18df54,7,9),(0x18daf8,7,10),(0x18dd8c,7,11),(0x18dd94,7,12),(0xc6cf4,8,8),(0x18d8d5,8,9),(0x18deeb,8,10),(0x18dad3,8,11),(0x18de89,8,12),(0xc6aad,9,9),(0x18dc44,9,10),(0x18dcf6,9,11),(0x18da62,9,12),(0xc6aab,10,10),(0x18db18,10,11),(0x18d880,10,12),(0xc6cec,11,11),(0x18dc10,11,12),(0xc6b57,12,12),(0x33e60e2,13,56),(0xa8377d,14,59),(0x184aa566,16,56),(0xedbcc2a,18,51),(0x29c18016,25,51),(0xf6b7b04,29,35),(0x1666d84,29,51),(0x27b7a347,31,51),(0x17c22d6f,31,54),(0x136db643,32,56),(0x850d5f8,35,36),(0x1224f3d42,35,44),(0x76b89fc2,35,45),(0x43ea3b03,35,46),(0x11a32f779,35,54),(0x2530ea88,35,56),(0x617899c3,35,58),(0x1301bb6,36,43),(0x349ac849,36,56),(0x17705e1,37,43),(0x7b051,40,43),(0x160169b,40,51),(0xbd2eb3,40,56),(0x5c021e,42,51),(0x26c124d,43,44),(0x33a7875,43,45),(0x4612d0,43,50),(0x325bc71,43,52),(0x987f76,43,53),(0x3763f1e,43,54),(0x8c836c,43,55),(0xde7764,43,57),(0x2c79264b,44,44),(0x18986d2,44,50),(0xca9a922,44,54),(0x24ad84e4,44,55),(0x18d61ef7,44,60),(0x18a16577,45,56),(0xa20668b1,45,60),(0x36f1ad4b,46,51),(0x15e4e17d,46,54),(0xdfdf310,46,59),(0x1cd4d113,48,60),(0x37863980,49,55),(0xb0ba677,49,59),(0x284f943,52,59),(0x46e2075c,53,59),(0x1e883fe5,53,60),(0x1c7644c7,54,56),(0xb2dc5df,54,58),(0xf2f80f3,54,59),(0xfde626d,55,55),(0x1a9a857,55,59),(0x1c898a13,56,56),(0x12bedc0d,58,60),(0x2082eac,59,59),(0x9fc0d30,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2b2c765,![1,0,-4,1,-1,1,-2,2,1,0,1,1,0]),(0x1b60a,![7,11,-13,-9,-9,35,33,-15,36,-3,-40,5,-33]),(42772,![9,8,23,9,-8,-3,-18,-2,1,-20,-6,40,-8]),(0x65433,![8,14,-40,16,-5,8,1,31,5,15,10,-13,-23]),(0x3e497f1,![2,0,0,0,-2,-1,-4,-2,-1,3,4,-2,2]),(18325,![12,-20,11,40,5,-28,-9,27,-27,-35,21,11,-1]),(0x4bdbd,![11,-27,-8,-21,13,-8,8,24,-14,4,-17,-40,28]),(0xb6d42,![9,-1,-8,-11,11,38,1,-11,-40,-14,6,2,-12]),(0x19f4f,![3,-6,27,0,-7,10,23,-40,12,-3,-18,-4,-15]),(0x1004d7d,![2,0,-4,0,-2,2,1,-1,1,4,2,-3,-2]),(0x2ec83,![16,16,11,0,-14,-3,-40,-27,3,7,21,19,1]),(0x6a581,![16,22,-6,0,-11,-17,-35,40,-17,3,14,8,10]),(0x100513,![3,-8,-40,0,-2,13,15,15,0,17,12,-22,-4]),(0xe538b,![2,-7,1,-40,2,-18,-8,-14,8,24,5,-7,17])]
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
theorem conclusion : AffineWireTree.Solves t769 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N769

namespace W113Vega13.C08.N773
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t773
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t773.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x2b217ba46ace4c98acf341c,0x2001100111000,[.raw 2 0x3f5f57f 17 0x13b02053a052c0220021f0219040e0a0d]⟩,⟨2,0x32411e2ded8b34566857f00,0x1001200111000,[.raw 2 0x1f7f57f 19 0x13b021935012b012a141f0a1b0a190a104b0f]⟩,⟨2,0x143993cbde7f4636ea970c8,0x1001100211000,[.raw 2 0x1f5fd7f 33 0x13b0219333232512b292a0eba23142006b41e0a1c14191e160a13039a0e0fe919]⟩,⟨2,0xcbcd0fba66326eb50de07e,0x1000100121100,[.raw 2 0x1fdf75f 8 0x130020133020704]⟩,⟨2,0x1d97be273c28aa37a04552,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x12e020127020b04]⟩,⟨2,0x1470b33e9b0f3f7db2eb8ee,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0x8dc9ca5dd45b35251eb004,0x1001001210011,[.raw 2 0x1f7ddf5 8 0x12e020104013102]⟩,⟨2,0x10af604c40d250dec3f2ef0,0x1101021010011,[.raw 2 0x177ddf5 8 0x12f020b04013702]⟩,⟨2,0x36a0bad20318e02a9497f8,0x1121001010011,[.raw 2 0x177ddf5 32 0x463b2d3a463978332d2e192c012812211220081d08164a0e1a0d01e61b013702]⟩,⟨2,0x1751cae0ee641ad1d9a09ec,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x12f02013102]⟩,⟨2,0x25354ff6bdab39dc7a2658,0x120101111000,[.raw 2 0x37dd57f 14 0x13a01370133020608012c020904]⟩,⟨2,0xbd57f828c18e46c877f246,0x110011020111,[.raw 2 0x35f5fd5 27 0x23351e330f320f2f0f2c042b281e081a0618140e080d6417013b02]⟩,⟨2,0x97771ba27b90b3b112dffc,0x110211000111,[.raw 2 0x35f5fd5 19 0x1935012b012a141f0a1b0a190a104b0f013b02]⟩,⟨2,0x11b344c2a913133f8971534,0x2110011000111,[.raw 2 0x35f5fd5 17 0x53a052c0220021f0219040e0a0d013b02]⟩,⟨2,0xb2bce5b32f43af7974a780,0x110101021100,[.raw 2 0x35ddf5f 10 0x135020304012f022204]⟩,⟨2,0xed4528b5039049beb78d4,0x1020110100100,[.raw 2 0x1fd77df 28 0x7d3a4b390390384b307d2d03902c0b2a03280b2605a3130133020304]⟩,⟨2,0x56d5645a635cfe18574290,0x1001010120011,[.raw 2 0x1f777f5 10 0x12f0222040135020304]⟩,⟨2,0x2a7fd8254ce6765cb7e1fe,0x1100100121000,[.raw 2 0x17df77f 12 0x13a0201370133012f020208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t773.length) := [(0x5f3bc9500c11d2716c61a8,3,13),(0x12dc4ba547bd2a55f5213540,3,21),(0x56393a006ef8fe1366383c,3,38),(0x5d8fdca859d7b38f8e4f04,3,40),(0x19085d970034116ecf78336,3,41),(0x7c94537c2f74ad27bfe5f6,9,42),(0x2e1a2ef1d33e6977034278,13,43),(0x122ed75992812b5338f418c,13,44),(0x1c0dffb2e3a88b7242a2122,14,47),(0x8db475bd48abc636f9593a2,14,50),(0x7bd67cd1a978c6b8d2a982a,14,51),(0x1bf4098e5190fbe5d1262cc,16,58),(0xcd8ece011044410ae4bc9c,17,17),(0x16b101e7e8732f2938b8be4,17,35),(0x16564dd33c62d65f30e1770,17,50),(0x2ff541cede50f28e21f1d9a,17,51),(0x62b0484b914c96e0bce7e6,18,43),(0x4ec3924403518210ab4952c,21,51),(0x66c027d657c440804a39480,22,44),(0x3eaf69b443cecff8637da60,22,50),(0x19790784cf719d38cbc56b0,23,35),(0x382aa5f327dd2b82034de16,24,44),(0xdf349465d81d88c13c2262,24,48),(0x1c14f927826332f04c01e72,24,53),(0x5602d790fea8a910b57d96a,24,56),(0x79ed844c62e7a246145199e,24,59),(0x22908df1f717925535c4f50,25,25),(0x2390b27f939cdd5a5580f2c,25,27),(0x2098604aa38f9aa57bdae88,25,29),(0x153e924c51fdea605d3c116,25,59),(0xbb34d7a4c4b08ab362870,26,26),(0xdff3a77cc31dbf3522581c,26,35),(0x29696b543de5a2b6fd709a0,26,50),(0x3bfcdc3893876723a97a99e,26,57),(0xe6db8636d24cff678fdc4c,27,27),(0x41637e0a0cae80784653530,27,35),(0x945e2b525c89e4e2eb5880e,27,56),(0x3a19bd58a89c091aebf36ac,28,57),(0x14a3f62b0bf29425a176ba,28,58),(0x5656f045dd359f0c2651c94,30,31),(0x2fc62770347ebc472bf446,30,43),(0x19e9c376ce34397b5b7e0d6,30,58),(0xb4ccf81b7da130c5357eec,31,31),(0x8a112240915796e48d7ea0,31,43),(0x3d7e140915d23ec80b325a0,31,51),(0xa8195e6b34e980f61a6dc,31,57),(0x3deec118badb085015bf522,31,58),(0x750b3fb43835e68afa6c40,33,35),(0x74d63016df8aee2275c12,33,43),(0x1b8ce93655e92278f76cfd6,33,50),(0x5a75b7f06b79445dc477fec,33,51),(0x152f67ccfe5919577e5a5e0,35,38),(0xdf66328be04a01ee7ad3b0,35,41),(0x10f4b2566b65d2b9759a494,35,42),(0x7b3a7099ffb2c1b8c877f,38,43),(0x25dc83b69b632181450e1,38,50),(0x112427c6314d86034d3e620,38,51),(0x752f04eb432d88a1a3416e,38,59),(0x20776ecbe17c4ca3c6c93,40,43),(0x2d09c19bdbfa348bdca24c,40,47),(0xaf22582261be517e23d98,40,55),(0xf1d7c4d6f18d60730add,41,59),(0xf24c51cd3d870a47725d4d,42,51),(0x7cf5cb487c65aed9ad7e88,42,59),(0x3bb05574d47ad452db28b,43,43),(0x4bd2a13a4bfed96cfc55cd,43,47),(0x1cd238cf4c5eb3dd71cb85,43,50),(0xabd2d81c019ff538b18cd4,43,51),(0x695dc41505bd587846fdaf,43,54),(0x2933f0ce7e8ad1366a6477,43,58),(0xbe0c66728c022ccf04efb8c,44,55),(0x6c7c5dc8bde9132c06f1fad,49,56),(0x8b790b97848c8d6c7a99007,49,58),(0x25b727777d4a050acc8b014,56,56)]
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
theorem conclusion : AffineWireTree.Solves t773 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N773

namespace W113Vega13.C08.N774
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t774
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t774.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x175f008bad62c915d3b198,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13002013b020904]⟩,⟨2,0x491cb9fa66662f3b4fb18,0x1001100111200,[.raw 2 0x1f5f57f 8 0x130020904013b02]⟩,⟨2,0x12a615ab37b493e0f0ecc,0x2100100111000,[.raw 2 0x37df57f 10 0x13a02012c0209020606]⟩,⟨2,0x1458ed271db2c464fc5b0,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x12e020127020b04]⟩,⟨2,0x8c6851dd050fb10bada8,0x1101001211001,[.raw 2 0x177dd7d 12 0x12e020b0203060138020104]⟩,⟨2,0x11bbb91d1fc1675933bb8,0x1101001211011,[.raw 2 0x177dd75 12 0x12e020b0203020108013802]⟩,⟨2,0x2250ff03444a66fcd7c,0x1001001210011,[.raw 2 0x1f7ddf5 8 0x12e020104013102]⟩,⟨2,0x8ab13d98fe9ae5dc5b90,0x1100201010011,[.raw 2 0x17fddf5 12 0x13b01390134060137020904]⟩,⟨2,0x18ff4e93ae5235b42436c,0x110110200110,[.raw 2 0x35d7fd7 12 0x138020b020106012e020304]⟩,⟨2,0xcfdba29335707fcea944,0x1101021011011,[.raw 2 0x177dd75 10 0x12f020b020306013802]⟩,⟨2,0x4e2fef5ddd44a6c8ea07c,0x1121001010011,[.raw 2 0x177ddf5 30 0x373a19395533192e1e2d1e2c01260a210a1d0a16200e0a0d018719013702]⟩,⟨2,0xacd5806f261effa0d0b54,0x110012000111,[.raw 2 0x35f7fd5 6 0x13b02012d02]⟩,⟨2,0x2496bac0ea60472be46a8,0x110101020100,[.raw 2 0x35ddfdf 10 0x13502012f0222020306]⟩,⟨2,0x3582d91abe7bc64db2080,0x121001011011,[.raw 2 0x377dd75 28 0x1330203047d3a4b390390384b307d2d03902c0b2a03280b2605a313]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t774.length) := [(0x1626181360c1100928d3e8,3,21),(0x7b30ca8465685fbafb3b4,3,38),(0x760c240caa57710df09b4,3,41),(0x2d92716623ab3aabae5b4,3,43),(0x16768a843bd6ce2f95f4d8,14,35),(0x19d321dfe7ef9c847de09c,14,51),(0x25e0c25aec7de6b273650,17,58),(0xd262a12f726d2f1b366fc,18,51),(0x51dc16445bba7f78290f4,19,54),(0x576a56957dc7c01881940,19,58),(0x4c28b1d37ad822f231a8,21,58),(0x72ab485e24ed75d98ae8c,22,47),(0x10ff70d5b29b69b8d3efc,22,50),(0xc1da5daf8033eac9de000,22,51),(0x80e2dd829e757d49ee4a,23,43),(0x698a7f67b21fda3292d88,23,55),(0x8dd873e22e8e61d206e5c,23,56),(0xfd292cf96ebc48732ab00,24,35),(0x74a82b8584b9ae640824,24,43),(0x228a296bbe3e04a902a44,24,46),(0x11baf19eb698a8bc663814,24,48),(0x2f7000ded333be9d759cc,24,57),(0x118f3b8bc344934858728,25,25),(0x98ba8e6a1719d0b69e918,25,29),(0x9e22eb46b097d735cfbdc,25,54),(0x4c1d78b2f7ef59261ca38,26,54),(0x104a569d31ab18e72f6090,26,57),(0xb163449b7c50def26b04c,26,58),(0x857003827f8ae91ee0d48,27,27),(0xc28788e291ced885ad560,27,31),(0xac6adbf93eb4a83648e90,27,34),(0x106f0002c35ad1601b8f74,27,56),(0x1621972cc8052382d1ec0,28,56),(0xb411033a2ceb2fa3641e8,29,29),(0x31ae43ac6df464fdac58c,29,56),(0x22774df83b8c54ac60498,29,57),(0xb823bc112d8f5463189c,30,43),(0x17ed8b3d40322153eda134,30,57),(0x93c539941937a99729ff0,31,31),(0x2850c051abac9aafa9dd0,31,34),(0x307e041c2e43e7c3a2fcb0,31,35),(0x5690cf2773525a347120,31,43),(0x640058645be39ea9405a8,32,55),(0x202a538a27896a1ccaef4,32,56),(0x13e5b62160439b0b738474,32,58),(0x1fb0af5a0d7793bfc6d3e0,33,35),(0x8285f377564fcdf64d50c,33,54),(0xf7b3a8ee79b66f8b0feb0,33,58),(0x1b1c6d7b547c6f64455f0,35,38),(0x27d41652accaa8fe4cbe8,35,40),(0x1802e5ffa9d1bd19e108,35,41),(0x9f748c3ab9e4c3a1cd9a4,35,42),(0x48e9fdc0a1a298e1589,38,43),(0x5c21953e7bb6d0c7ea26,38,57),(0x1ea7cae4e8d8972a779a4,38,58),(0x11acf98167a2d13b821e,40,43),(0x6d59d34057457bb31634,40,47),(0x1ffadcd26892e1af96982,40,51),(0x1930db246108ce2fd76bc,40,57),(0x84c75e20148b8dbead2,43,43),(0x904d3561dc49be64c937,43,45),(0xd0d9df15d3e7d0f2fb49,43,47),(0x10a3a4acd95d93884543b,43,55),(0x11fc3e7cc516d11d62ad7,43,57),(0x39790071d05dab0df1a3f,43,58),(0x26ddc319595b60d778b5d6,44,44),(0x375d72329f740fcc7a65f6,44,50),(0x3daf03b99a898da466012,44,51),(0x1361b3768e8cc0919cae4e,45,51),(0x186ac539379417eac4f7e4,45,55),(0x44b1661bf17a5d7b569872,46,47),(0xe3b1aa743369218729b68,46,51),(0xa4a1fa58456f05152df5ce,48,51),(0x7591471c45fdfdd89446a,49,57),(0x5c1d3f3d9773c0082e56c,50,57),(0xb0c0902d64ea4fd8abb66,53,53),(0x238a5cec89e59890da8f6,54,57),(0x20f59a12faf37c7ed97a68,56,56)]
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
theorem conclusion : AffineWireTree.Solves t774 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N774

namespace W113Vega13.C08.N775
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t775
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t775.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x73072,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13002013a020b04]⟩,⟨2,40380,0x1101001210011,[.raw 2 0x177ddf5 10 0x12e020b020106013702]⟩,⟨2,67794,0x1101021010011,[.raw 2 0x177ddf5 8 0x12f020b04013702]⟩,⟨2,28303,0x1101021011011,[.raw 2 0x177dd75 10 0x12f020b020306013802]⟩,⟨2,63720,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x193f8,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x12e020131020104]⟩,⟨2,51219,0x110110200110,[.raw 2 0x35d7fd7 12 0x138020b020106012e020304]⟩,⟨2,34395,0x110110201110,[.raw 2 0x35d7f57 8 0x131020104012e02]⟩,⟨2,33276,0x111101020001,[.raw 2 0x355dffd 14 0x1370134013306013a0139013206]⟩,⟨2,56894,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013002]⟩,⟨2,18212,0x111011000211,[.raw 2 0x3575ff5 8 0x13a020b04013002]⟩,⟨2,31236,0x1000010121110,[.raw 2 0x1ff7757 14 0x13a013901320601370134013306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t775.length) := [(19064,0,0),(38356,0,1),(38068,0,2),(37525,0,3),(37055,0,4),(38122,0,5),(37603,0,6),(37390,0,7),(37915,0,8),(37783,0,9),(36802,0,10),(38031,0,11),(36893,0,12),(18858,1,1),(38050,1,2),(37563,1,3),(37317,1,4),(37820,1,5),(37453,1,6),(37534,1,7),(38491,1,8),(37561,1,9),(36570,1,10),(37793,1,11),(36877,1,12),(18861,2,2),(37533,2,3),(37309,2,4),(37999,2,5),(37509,2,6),(37398,2,7),(37778,2,8),(37863,2,9),(37054,2,10),(37793,2,11),(37203,2,12),(18788,3,3),(37583,3,4),(37595,3,5),(37599,3,6),(37549,3,7),(37592,3,8),(37591,3,9),(37619,3,10),(37613,3,11),(37595,3,12),(0xcd222,3,15),(0x55aa9,3,21),(0x9163b,3,23),(0x288c6,3,26),(0x1e29f,3,30),(0x347bb,3,33),(0x258c6,3,48),(0x109851,3,50),(18927,4,4),(37143,4,5),(37396,4,6),(37655,4,7),(36986,4,8),(37128,4,9),(38505,4,10),(37674,4,11),(38004,4,12),(18917,5,5),(37322,5,6),(37680,5,7),(38366,5,8),(37736,5,9),(36780,5,10),(37702,5,11),(37115,5,12),(18566,6,6),(38015,6,7),(37741,6,8),(37896,6,9),(37679,6,10),(37154,6,11),(37944,6,12),(18744,7,7),(37323,7,8),(37991,7,9),(37562,7,10),(37187,7,11),(37749,7,12),(18817,8,8),(38215,8,9),(36971,8,10),(37895,8,11),(37192,8,12),(19282,9,9),(36685,9,10),(36594,9,11),(37586,9,12),(19364,10,10),(37473,10,11),(38169,10,12),(19397,11,11),(36908,11,12),(19096,12,12),(0x13183e,14,35),(0x43889,17,35),(58623,17,54),(84195,18,51),(0x630ea,18,58),(76942,20,35),(0x235ef,24,54),(0x1d29f,24,57),(5981,25,25),(0x4254e,25,57),(0x1d831,26,57),(0x2553b,27,35),(0x21db0,29,31),(0xacf87,30,54),(0x7f31a,31,35),(0x766ce,31,51),(34809,31,55),(0x7526f,31,58),(79439,32,57),(0x11789a,35,37),(8902,35,42),(0x1100d1,35,45),(0xb7f89,35,47),(98222,35,52),(0x1e228e,35,54),(226,37,43),(0x7db12,37,51),(0x18be0,37,58),(23945,38,57),(0x29ca4,39,57),(2414,40,43),(1644,40,51),(1374,42,58),(81194,43,45),(72974,43,46),(28761,43,50),(22207,43,53),(76102,43,54),(1615,43,55),(11599,43,56),(40087,43,57),(67807,44,44),(0x3df6c,44,48),(0x15c379,44,50),(0x14f318,44,51),(0x39a86,44,55),(0x26188,44,58),(0x196418,45,54),(0x9db3a,46,50),(0x5c7ed,46,51),(0x1171da,46,58),(0x766c9,47,55),(0x2d813,48,50),(11624,50,53),(0x4bbbc,50,55),(0xd6084,50,57),(0xa3126,51,56),(0x17bc90,51,57),(45321,53,53),(0x13eab9,53,54),(80363,55,55),(0x1b0b55,55,56),(0x2d589,55,57),(0xb1aec,56,57),(0xbcd5a,56,58),(0x21442,57,57),(0x3329a,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(365,![27,27,19,0,-24,24,-3,-3,25,17,-40,10,-25]),(3324,![9,14,-6,0,-15,-4,-40,14,-4,11,15,3,15]),(3893,![6,5,2,0,7,1,-13,-14,-1,-35,10,40,-15]),(169,![13,-34,13,0,7,-28,-21,21,40,-21,-13,-13,-5])]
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
theorem conclusion : AffineWireTree.Solves t775 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N775

namespace W113Vega13.C08.N777
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t777
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t777.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,95176,0x1000100121100,[.raw 2 0x1fdf75f 8 0x130020133020704]⟩,⟨2,0x35b66,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020139020104]⟩,⟨2,46399,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,17657,0x1101001210011,[.raw 2 0x177ddf5 10 0x12e020b020106013702]⟩,⟨2,35620,0x1101021011011,[.raw 2 0x177dd75 10 0x12f020b020306013802]⟩,⟨2,54363,0x1001001210001,[.raw 2 0x1f7ddfd 23 0x12e02193a19381936012b161e021d021a0c1028015013]⟩,⟨2,26713,0x1101201010011,[.raw 2 0x177ddf5 8 0x134020104013702]⟩,⟨2,0x1f00a,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,49718,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,4395,0x1020010001111,[.raw 2 0x1ff7f55 39 0x12c0203044b3901e13801e1367d35643301af2d01280426322503c223281e01961d141904a61b]⟩,⟨2,16344,0x10110201100,[.raw 2 0x3dd7f5f 10 0x13702012e020b020106]⟩,⟨2,53402,0x110110001112,[.raw 2 0x35d7f57 25 0x143a0f382836142c012b0527181f021b02101e014115012e02]⟩,⟨2,19343,0x110110201110,[.raw 2 0x35d7f57 23 0x193a19381936012b161e021d021a0c1028015013012e02]⟩,⟨2,67936,0x1121001010011,[.raw 2 0x177ddf5 8 0x133020c04013702]⟩,⟨2,39150,0x110110201100,[.raw 2 0x35d7f5f 8 0x13102012e020104]⟩,⟨2,58539,0x1001010120011,[.raw 2 0x1f777f5 27 0x193a19383236192c012b021d021a20190210280150150135020304]⟩,⟨2,48946,0x121001010011,[.raw 2 0x377ddf5 27 0x133021e370a360532142d1e2c05250220021f02120210020e2817]⟩,⟨2,9340,0x110101020100,[.raw 2 0x35ddfdf 25 0x13502143a2836052f0f2c012b142718190216021050034115]⟩,⟨2,9966,0x110101021100,[.raw 2 0x35ddf5f 27 0x135020304193a19383236192c012b021d021a2019021028015015]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t777.length) := [(2760,0,0),(8426,0,1),(9841,0,2),(7935,0,3),(6649,0,4),(8946,0,5),(7111,0,6),(7403,0,7),(10126,0,8),(6994,0,9),(8221,0,10),(8789,0,11),(7247,0,12),(4120,1,1),(7317,1,2),(7958,1,3),(8405,1,4),(7191,1,5),(8235,1,6),(7977,1,7),(7717,1,8),(9528,1,9),(6871,1,10),(7545,1,11),(9123,1,12),(0x13b40b,1,44),(0x1ff94a,1,47),(0x28a061,1,54),(0x5dd29,1,57),(3410,2,2),(7912,2,3),(9563,2,4),(7089,2,5),(8134,2,6),(8036,2,7),(5752,2,8),(7794,2,9),(6768,2,10),(7760,2,11),(9537,2,12),(3962,3,3),(7865,3,4),(7917,3,5),(7938,3,6),(7927,3,7),(7935,3,8),(7944,3,9),(7909,3,10),(7937,3,11),(7903,3,12),(25267,3,23),(0x367fd,3,24),(0x9f802,3,27),(0x80e89,3,31),(37541,3,41),(29692,3,43),(0x3dac3,3,47),(0x36b3b3,3,50),(0xcdb27,3,52),(0x56e15,3,56),(0x13049f,3,58),(3270,4,4),(7621,4,5),(7022,4,6),(7393,4,7),(9482,4,8),(6009,4,9),(10436,4,10),(9432,4,11),(5649,4,12),(4710,5,5),(9167,5,6),(8417,5,7),(5993,5,8),(8430,5,9),(7470,5,10),(8150,5,11),(7229,5,12),(4714,6,6),(7518,6,7),(9529,6,8),(8157,6,9),(6158,6,10),(9754,6,11),(6942,6,12),(3889,7,7),(7970,7,8),(9280,7,9),(8260,7,10),(7758,7,11),(7929,7,12),(3796,8,8),(9653,8,9),(6370,8,10),(7238,8,11),(8759,8,12),(4576,9,9),(6775,9,10),(8553,9,11),(7838,9,12),(3911,10,10),(4674,10,11),(10802,10,12),(3434,11,11),(9686,11,12),(2862,12,12),(385,13,43),(0x446e5,16,35),(3579,16,43),(0x19883,17,54),(0x6c08d,18,51),(0x36e43,25,51),(0x21905,29,31),(7788,29,47),(0x40a2f,29,58),(0x19f8f,30,54),(66826,30,58),(0x7cbd7,31,35),(0x21242,31,51),(57458,31,54),(5290,31,58),(0x42e1e,35,37),(0x1428df,35,44),(0xa27c4,35,47),(0x1b84e,35,50),(0x1ce6a4,35,54),(0x2a3e3,35,56),(41253,36,43),(0xb1f89,36,58),(28845,37,43),(28305,37,58),(3584,43,44),(24077,43,53),(88322,43,54),(0x5c19e,44,44),(0x2e8e4,44,47),(0x37948,44,50),(0x30b7e,44,51),(0x1b8776,44,58),(0x17cd9b,45,48),(0x1cb8ec,45,58),(0x1e6890,46,47),(0x9d215,47,54),(0x3a40c,48,53),(0x1fd7d,48,56),(62965,50,54),(48950,51,54),(0x2ca0d,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(6922,![2,0,-3,0,-3,2,0,3,3,4,-1,-3,-3]),(495,![17,-35,-14,0,23,19,31,-18,3,-30,-6,-6,-40]),(51,![16,-12,-20,0,26,-1,19,4,-34,24,-31,-28,40]),(65,![14,2,-15,0,7,-12,-29,10,-16,-23,-15,40,30]),(788,![8,12,-7,0,-18,9,22,13,14,31,-40,21,-1]),(966,![20,8,-21,0,1,-6,7,40,-2,-19,-10,-38,1]),(27135,![0,1,0,0,1,-4,0,-1,4,0,0,0,0]),(242,![3,11,-4,0,11,-40,-1,-10,39,-1,1,1,-2]),(648,![40,-4,-16,0,-5,-22,18,0,-28,14,29,20,-33]),(1381,![9,-6,19,0,12,-11,-17,-16,-15,-30,-6,40,14]),(37889,![0,0,1,0,0,1,4,-2,0,2,-3,2,-1]),(627,![4,-4,-7,0,2,-9,-40,17,-5,-16,28,-23,6]),(13012,![2,3,-2,0,-1,-2,-1,2,-3,4,1,3,1]),(39376,![3,-2,-3,0,4,-1,1,-1,-2,0,-2,-2,2]),(1383,![30,-20,-27,0,40,-6,9,-8,-20,5,-25,-24,19])]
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
theorem conclusion : AffineWireTree.Solves t777 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N777

namespace W113Vega13.C08.N778
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t778
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t778.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x61c62,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020139020104]⟩,⟨2,4866,0x1000100121100,[.raw 2 0x1fdf75f 8 0x130020133020704]⟩,⟨2,27516,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,95966,0x1101001210011,[.raw 2 0x177ddf5 10 0x12e020b020106013702]⟩,⟨2,0x1a1b8,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x12e020131020104]⟩,⟨2,0x1fb24,0x2010010000111,[.raw 2 0x3df7fd5 27 0x12c020a3a053914360533052f052d041e02120211020e14031e17]⟩,⟨2,1108,0x2010010001111,[.raw 2 0x3df7f55 12 0x12c020304013a020b020906]⟩,⟨2,65166,0x1101021010011,[.raw 2 0x177ddf5 8 0x12f020b04013702]⟩,⟨2,3746,0x121101110000,[.raw 2 0x375d5ff 27 0x53a05390f380f36052e052d01262823041e121d2d15012c020304]⟩,⟨2,0x193c1,0x110101020100,[.raw 2 0x35ddfdf 10 0x13502012f0222020306]⟩,⟨2,22946,0x110101021100,[.raw 2 0x35ddf5f 10 0x135020304012f022204]⟩,⟨2,12134,0x121001010011,[.raw 2 0x377ddf5 25 0x13302053a3c370536192d372c01260a120a10020e0a035515]⟩,⟨2,14244,0x1001010120011,[.raw 2 0x1f777f5 10 0x12f0222040135020304]⟩,⟨2,11701,0x111012001111,[.raw 2 0x3577f55 10 0x1390203020106013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t778.length) := [(2759,0,0),(4340,0,1),(4363,0,2),(5108,0,3),(5409,0,4),(5465,0,5),(5413,0,6),(5236,0,7),(5014,0,8),(6020,0,9),(4232,0,10),(5298,0,11),(5905,0,12),(2643,1,1),(4935,1,2),(5215,1,3),(5065,1,4),(5360,1,5),(4775,1,6),(5107,1,7),(5645,1,8),(5602,1,9),(4485,1,10),(5229,1,11),(5902,1,12),(0x2b003,1,25),(0x53f55,1,29),(0x316589,1,54),(0x92993,1,56),(2723,2,2),(5251,2,3),(4856,2,4),(5344,2,5),(4307,2,6),(5071,2,7),(5252,2,8),(5467,2,9),(5246,2,10),(5160,2,11),(5610,2,12),(2550,3,3),(5120,3,4),(5066,3,5),(5064,3,6),(5074,3,7),(5070,3,8),(5068,3,9),(5069,3,10),(5078,3,11),(5052,3,12),(0x6420d,3,15),(63269,3,18),(0xfa942,3,24),(0xaabcc,3,26),(44726,3,41),(0x236da,3,43),(0x36c3c,3,46),(0x16b034,3,47),(0x8ffca,3,48),(0x1b966d,3,54),(2576,4,4),(4894,4,5),(5572,4,6),(5169,4,7),(5265,4,8),(4475,4,9),(5689,4,10),(5087,4,11),(4644,4,12),(2406,5,5),(5923,5,6),(5235,5,7),(4816,5,8),(5029,5,9),(5218,5,10),(4512,5,11),(4638,5,12),(3347,6,6),(4408,6,7),(5435,6,8),(5645,6,9),(3031,6,10),(7015,6,11),(5129,6,12),(2699,7,7),(4799,7,8),(5732,7,9),(4719,7,10),(4869,7,11),(5707,7,12),(34558,7,43),(2845,8,8),(4368,8,9),(5204,8,10),(5374,8,11),(4430,8,12),(2999,9,9),(5248,9,10),(4794,9,11),(4363,9,12),(0x1b84fc,9,34),(0xac7ec,9,44),(0x21697,9,56),(0x431e0,9,58),(3029,10,10),(4080,10,11),(5616,10,12),(2334,11,11),(5296,11,12),(98907,11,43),(2219,12,12),(0x6bade,18,51),(0x2d310,24,34),(62876,24,44),(0x64bfa,24,54),(49165,24,55),(0xad3b0,24,58),(12382,25,43),(64419,26,29),(12853,26,58),(16484,27,29),(28674,29,31),(0x2da82,29,35),(0x97570,30,54),(0xa0ffe,31,35),(11229,31,43),(0xa992f,31,51),(0x12c0f5,34,47),(0x19ba9,34,51),(0x3f240,34,57),(0x1e7f9e,35,44),(0x34985,35,48),(0x27e899,35,54),(0x1d32b4,35,58),(0x30b73,39,54),(0x66d65,39,56),(709,40,43),(58039,43,44),(12654,43,47),(542,43,50),(0x24c61,43,54),(11607,43,57),(0x18b8b,43,58),(0x36572,44,50),(0x22c3e,44,51),(0x6b774,46,47),(0x12cf6d,46,51),(0x4518c,47,54),(0x2b55e,48,50),(0x589d2,48,51),(0x238fc,50,54),(0x4462e,50,58),(0x10c3fe,51,58),(0x64b14,53,54),(0x69e59,54,57),(0x2c55b,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(111,![29,5,2,0,-15,15,18,21,21,21,-40,8,-20]),(87,![6,7,2,0,-2,8,-15,1,-3,-18,9,40,-18]),(77368,![0,3,-4,0,1,0,3,0,-2,-1,-2,2,3]),(38961,![1,0,-4,0,-1,3,4,3,2,1,-3,0,-3]),(217,![4,-5,-1,0,3,-1,11,-6,-4,-40,-10,33,3]),(1667,![6,31,-5,0,-22,14,1,13,-40,21,-9,23,33]),(654,![30,38,32,0,-38,-36,34,31,-24,-32,40,-26,-39]),(98423,![2,1,-2,0,-1,-1,2,2,2,4,-2,-2,0]),(721,![18,11,24,0,-20,-19,-40,33,-30,2,23,-22,13]),(1785,![20,4,-7,0,-7,3,40,7,-9,22,-36,15,5]),(265,![1,40,-40,0,0,6,-20,36,-7,-6,-11,-32,38]),(653,![5,-32,0,0,-11,20,-2,6,-40,33,19,-30,2])]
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
theorem conclusion : AffineWireTree.Solves t778 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N778

namespace W113Vega13.C08.N783
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t783
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t783.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x24896,0x1000100111200,[.raw 2 0x1fdf57f 10 0x130020136020b020906]⟩,⟨2,99633,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0x1d592,0x1000100121100,[.raw 2 0x1fdf75f 25 0x13002053a0a370532052f0527021e041d0219020d0a071415]⟩,⟨2,32403,0x1000100120100,[.raw 2 0x1fdf7df 31 0x13802323a193964371932642f012b012832271e1e0a1d0a0d01c803019619]⟩,⟨2,6221,0x1000100110200,[.raw 2 0x1fdf5ff 25 0x138020f3a05370536052d021f021e02190211020e0a031415]⟩,⟨2,46918,0x1101201010001,[.raw 2 0x177ddfd 6 0x13402012702]⟩,⟨2,56948,0x1001001210011,[.raw 2 0x1f7ddf5 8 0x12e020104013102]⟩,⟨2,6029,0x110110201100,[.raw 2 0x35d7f5f 8 0x13102012e020104]⟩,⟨2,84296,0x110110201110,[.raw 2 0x35d7f57 8 0x131020104012e02]⟩,⟨2,0x246ef,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,58442,0x1121001010001,[.raw 2 0x177ddfd 8 0x137020c04012702]⟩,⟨2,34508,0x110110001112,[.raw 2 0x35d7f57 8 0x13a022404012e02]⟩,⟨2,54242,0x110012000111,[.raw 2 0x35f7fd5 8 0x136020b04012d02]⟩,⟨2,72097,0x121001010011,[.raw 2 0x377ddf5 10 0x133020131012d012c06]⟩,⟨2,29168,0x1001010120011,[.raw 2 0x1f777f5 10 0x12f0222040135020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t783.length) := [(3424,0,0),(5952,0,1),(7690,0,2),(7464,0,3),(7635,0,4),(7950,0,5),(7249,0,6),(7383,0,7),(7454,0,8),(7407,0,9),(7697,0,10),(5790,0,11),(8287,0,12),(3093,1,1),(7838,1,2),(7472,1,3),(7487,1,4),(8446,1,5),(6263,1,6),(7393,1,7),(8526,1,8),(6351,1,9),(8397,1,10),(6532,1,11),(7261,1,12),(0x291cd,1,44),(4018,2,2),(7473,2,3),(7199,2,4),(7176,2,5),(8121,2,6),(6770,2,7),(7386,2,8),(7711,2,9),(6962,2,10),(9205,2,11),(7056,2,12),(3726,3,3),(7470,3,4),(7473,3,5),(7465,3,6),(7423,3,7),(7431,3,8),(7472,3,9),(7428,3,10),(7439,3,11),(7439,3,12),(0x5c506,3,23),(0x4fbab,3,24),(0x658f4,3,27),(0x7d686,3,30),(0x18866,3,31),(0x35894,3,37),(0x42e43,3,49),(0x146d3c,3,50),(0xbfd89,3,52),(0xf4bf0,3,57),(3887,4,4),(7627,4,5),(7142,4,6),(7744,4,7),(7067,4,8),(7470,4,9),(7516,4,10),(7047,4,11),(7686,4,12),(3409,5,5),(7439,5,6),(7903,5,7),(7075,5,8),(7571,5,9),(7268,5,10),(7637,5,11),(7631,5,12),(4101,6,6),(6674,6,7),(7723,6,8),(7710,6,9),(7076,6,10),(7203,6,11),(7894,6,12),(4188,7,7),(7204,7,8),(7362,7,9),(7913,7,10),(5528,7,11),(7784,7,12),(4173,8,8),(7219,8,9),(7685,8,10),(9542,8,11),(6230,8,12),(3439,9,9),(7120,9,10),(7593,9,11),(7976,9,12),(3775,10,10),(8017,10,11),(7113,10,12),(3781,11,11),(6710,11,12),(37544,11,43),(0x32010,11,55),(3856,12,12),(60065,13,35),(2551,13,43),(11416,13,58),(0x7bf7e,16,35),(10861,16,43),(0x264bf,16,58),(96429,17,57),(0x6b50e,18,55),(0x216b4,24,35),(49526,24,54),(11810,24,57),(15287,25,29),(0x22e12,25,55),(18748,26,57),(0x29460,29,58),(0x5e428,31,55),(22991,31,57),(65865,35,37),(11235,35,40),(74571,35,44),(26133,35,45),(0x1abc6,35,47),(0x5fcec,35,52),(14745,36,43),(0x70da6,36,58),(1201,40,43),(13426,40,54),(65012,43,45),(6281,43,50),(26899,43,52),(24607,43,55),(826,43,57),(0x1e317,44,50),(32208,44,51),(0x6c915,44,54),(0x143225,44,58),(0x472fd,45,46),(0x2aeca,45,57),(0x130e6b,45,58),(0x16c4e6,46,47),(0x278a6,46,57),(0x1e6f1,47,57),(0x39cda,48,50),(61433,48,56),(0x311a3,48,57),(0x308dc,51,58),(0x79a96,52,57),(0x551b2,54,57),(0x21815,55,58),(83881,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(33395,![1,-1,-1,0,2,0,-1,-1,4,-3,0,0,-4]),(242,![2,11,-10,0,-15,5,14,-4,13,40,8,-37,-9]),(601,![3,-25,27,0,-15,-7,40,-38,7,20,-21,28,3]),(0x235a1,![3,-1,-1,0,1,-1,-1,0,-4,2,-1,-1,4]),(1394,![31,40,-24,0,-4,-11,19,15,-19,13,-6,35,-18]),(21745,![2,-1,-2,0,-2,2,4,3,3,3,-4,-2,-3]),(37992,![2,1,0,0,0,1,2,-3,0,-2,-4,4,3]),(358,![12,40,-7,0,1,-34,4,9,1,17,-4,-8,13]),(42999,![2,-2,0,0,1,1,0,1,-4,0,-2,-3,3]),(19,![16,-21,-1,0,14,5,1,10,-40,2,-18,-30,31]),(63831,![2,3,-2,0,0,-2,-4,2,-2,-3,4,1,1]),(171,![30,8,-8,0,-1,-3,8,2,-8,3,-40,26,21]),(739,![15,13,-29,0,-14,-3,21,18,-2,32,4,-40,5])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t783 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N783

namespace W113Vega13.C08.N785
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t785
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t785.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x476b1,0x1000100111200,[.raw 2 0x1fdf57f 10 0x130020136020b020906]⟩,⟨2,38078,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1300209040136020b04]⟩,⟨2,2925,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0x2db6f,0x1101201010001,[.raw 2 0x177ddfd 6 0x13402012702]⟩,⟨2,17403,0x1000100121100,[.raw 2 0x1fdf75f 8 0x130020133020704]⟩,⟨2,13047,0x1101002011011,[.raw 2 0x177fd75 12 0x13b02013a01360131020908]⟩,⟨2,0x22450,0x2101001011011,[.raw 2 0x377dd75 12 0x13b02013a0131012c020908]⟩,⟨2,35767,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,38563,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04012e02]⟩,⟨2,10752,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,7804,0x110101021100,[.raw 2 0x35ddf5f 10 0x135020304012f022204]⟩,⟨2,0x2063e,0x110012000111,[.raw 2 0x35f7fd5 8 0x136020b04012d02]⟩,⟨2,45033,0x121001010011,[.raw 2 0x377ddf5 10 0x133020131012d012c06]⟩,⟨2,37815,0x1001010120011,[.raw 2 0x1f777f5 10 0x12f0222040135020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t785.length) := [(10846,0,0),(22339,0,1),(21857,0,2),(22532,0,3),(21732,0,4),(22903,0,5),(23090,0,6),(22955,0,7),(22658,0,8),(23166,0,9),(22580,0,10),(22061,0,11),(22059,0,12),(11524,1,1),(22120,1,2),(22371,1,3),(21333,1,4),(22769,1,5),(22906,1,6),(22648,1,7),(22445,1,8),(22837,1,9),(22249,1,10),(22204,1,11),(21914,1,12),(11254,2,2),(22261,2,3),(22892,2,4),(21615,2,5),(21337,2,6),(22156,2,7),(21703,2,8),(21442,2,9),(22757,2,10),(22646,2,11),(22931,2,12),(11123,3,3),(22267,3,4),(22286,3,5),(22262,3,6),(22181,3,7),(22284,3,8),(22223,3,9),(22124,3,10),(22285,3,11),(22212,3,12),(46121,3,43),(0x152f50,3,44),(0x2a509,3,47),(0x2b4be2,3,49),(0x561d43,3,50),(0x400eda,3,57),(0xb2445,3,58),(11445,4,4),(22103,4,5),(22197,4,6),(21982,4,7),(22262,4,8),(22014,4,9),(22250,4,10),(22787,4,11),(22598,4,12),(11288,5,5),(22605,5,6),(22585,5,7),(22459,5,8),(22733,5,9),(22200,5,10),(21862,5,11),(21706,5,12),(11367,6,6),(22665,6,7),(22494,6,8),(22969,6,9),(22217,6,10),(21689,6,11),(21485,6,12),(11141,7,7),(22417,7,8),(22514,7,9),(21889,7,10),(22042,7,11),(21875,7,12),(21940,7,54),(11493,8,8),(22768,8,9),(22148,8,10),(21877,8,11),(21651,8,12),(11805,9,9),(22110,9,10),(21223,9,11),(21358,9,12),(0x14f70e,9,46),(0xbbb24,9,58),(10970,10,10),(22323,10,11),(22409,10,12),(11618,11,11),(22586,11,12),(35478,11,29),(0x70e8e1,11,34),(0x2ca8c9,11,54),(0x674ed,11,56),(11641,12,12),(0x46cec,13,34),(7274,14,34),(3503,16,34),(11983,16,43),(0xcba92,18,55),(91913,18,59),(456,20,43),(0x391d6,22,55),(45484,24,24),(0x85fc9,24,34),(18067,24,43),(0x398a7,24,44),(0x36d55,24,46),(0x4a3a1,24,55),(68675,24,56),(0x58b67,24,58),(54670,26,55),(7451,29,31),(0x200a6,29,35),(7477,29,43),(0x35512,29,49),(24945,29,59),(2622,31,43),(0x45fa6,31,55),(5902,31,59),(0x6942c,34,44),(0xb79f4,34,47),(0x7f882,34,50),(0xb4fe7,34,53),(0x68fa1,34,56),(0xef114,34,57),(0x168ce7,34,58),(23019,35,40),(0x1722e5,35,44),(0x7fa1e,35,52),(0xf00a9,35,58),(98,38,43),(2408,40,43),(8274,40,54),(41429,43,44),(5905,43,49),(15445,43,52),(3797,43,53),(55245,43,58),(0x30686,44,55),(60801,46,47),(0x1dad9,48,49),(86298,48,55),(0x4411f,48,57),(0x4fac9,49,54),(0x29716,50,58),(0x10a8cd,52,59),(0x2114c,54,57),(0x87674,55,56),(0x157836,55,59),(0x4c3d4,57,58),(0x1235af,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(115,![19,-1,35,-7,-15,16,27,-24,12,-1,-40,21,-19]),(321,![28,9,-40,0,-17,19,25,22,27,21,-6,-37,-22]),(0x33ec9,![4,3,1,-1,-2,-2,-1,2,-4,3,-2,0,4]),(2579,![4,6,10,0,-1,9,11,-3,11,-25,-19,40,-22]),(841,![21,20,-18,0,-13,21,29,7,14,40,-10,-16,-36]),(1185,![17,23,-4,0,-18,8,9,13,-40,-12,2,4,13])]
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
theorem conclusion : AffineWireTree.Solves t785 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N785

namespace W113Vega13.C08.N786
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t786
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t786.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x3823f,0x1000100111200,[.raw 2 0x1fdf57f 10 0x130020136020b020906]⟩,⟨2,68444,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1300209040136020b04]⟩,⟨2,59279,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x138020136020b0209020308]⟩,⟨2,46039,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x12e020127020b04]⟩,⟨2,20374,0x1101001211001,[.raw 2 0x177dd7d 12 0x12e020b020306013b020104]⟩,⟨2,81875,0x1101201010001,[.raw 2 0x177ddfd 6 0x13402012702]⟩,⟨2,20586,0x1101001210011,[.raw 2 0x177ddf5 12 0x12e020b020106013b020304]⟩,⟨2,32002,0x1101001211011,[.raw 2 0x177dd75 12 0x12e020b0203020108013b02]⟩,⟨2,16331,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x13a0209040136020b020306]⟩,⟨2,74960,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,77709,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,4374,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013002]⟩,⟨2,42669,0x1101021010011,[.raw 2 0x177ddf5 10 0x12f020b04013b020304]⟩,⟨2,2668,0x10101020011,[.raw 2 0x3dddff5 34 0x1913a4636052d462c032b4b270221021f561d0216020d028e0301dc190132020904]⟩,⟨2,47060,0x110012000111,[.raw 2 0x35f7fd5 8 0x136020b04012d02]⟩,⟨2,47406,0x110012001111,[.raw 2 0x35f7f55 12 0x136020b020306013a020904]⟩,⟨2,61497,0x121001010011,[.raw 2 0x377ddf5 10 0x133020131012d012c06]⟩,⟨2,29094,0x1001010120011,[.raw 2 0x1f777f5 10 0x12f0222040135020304]⟩,⟨2,37681,0x110101021100,[.raw 2 0x35ddf5f 10 0x135020304012f022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t786.length) := [(1374,0,0),(2168,0,1),(2495,0,2),(3257,0,3),(3768,0,4),(3660,0,5),(3442,0,6),(3045,0,7),(3898,0,8),(3309,0,9),(3471,0,10),(2373,0,11),(2401,0,12),(1633,1,1),(3909,1,2),(3278,1,3),(3020,1,4),(3532,1,5),(2880,1,6),(2743,1,7),(3982,1,8),(1987,1,9),(3479,1,10),(3487,1,11),(2511,1,12),(1164,2,2),(3221,2,3),(2911,2,4),(3414,2,5),(2888,2,6),(3700,2,7),(3313,2,8),(2592,2,9),(3976,2,10),(2684,2,11),(3126,2,12),(1522,3,3),(3209,3,4),(3108,3,5),(3107,3,6),(3092,3,7),(3108,3,8),(3116,3,9),(3102,3,10),(3072,3,11),(3102,3,12),(0x12dc26,3,15),(35655,3,23),(46418,3,25),(0x56f2b,3,26),(0x11cb20,3,35),(4455,3,41),(0x2a03c,3,43),(0xb4b78,3,50),(1585,3,59),(1684,4,4),(2737,4,5),(3287,4,6),(3189,4,7),(2876,4,8),(3227,4,9),(3013,4,10),(3801,4,11),(3695,4,12),(1460,5,5),(2623,5,6),(3362,5,7),(2785,5,8),(4072,5,9),(3279,5,10),(3055,5,11),(3458,5,12),(1531,6,6),(3206,6,7),(2793,6,8),(4454,6,9),(3377,6,10),(2539,6,11),(3416,6,12),(1329,7,7),(3919,7,8),(3182,7,9),(3038,7,10),(3256,7,11),(2228,7,12),(53367,7,43),(573,8,8),(3651,8,9),(2527,8,10),(2897,8,11),(5263,8,12),(2022,9,9),(2140,9,10),(2590,9,11),(2148,9,12),(69464,9,44),(0x52ea3,9,46),(0x4fdda,9,58),(1078,10,10),(4058,10,11),(3814,10,12),(953,11,11),(3352,11,12),(0x1e8d52,11,35),(343,12,12),(2611,13,43),(875,16,43),(72112,17,57),(0x8c9c6,18,55),(0x4f3e7,18,57),(0x3e82a,19,55),(21416,19,57),(15468,22,55),(0x68d23,24,34),(2926,24,43),(84101,24,57),(0x57c7a,24,58),(2324,25,55),(0x26a97,25,57),(0x18a1b,26,55),(0x2ace2,26,57),(91437,30,57),(5143,31,55),(21426,32,57),(0x70d90,34,47),(0xdef45,34,50),(0x1a3670,34,54),(0x74e56,34,57),(18860,35,40),(0x1cea46,35,44),(0x1645d3,35,52),(0xee973,35,58),(13706,37,43),(490,40,43),(13223,40,54),(10503,43,47),(62415,43,52),(28235,43,57),(56126,43,58),(26998,43,59),(0x19718,44,47),(0x1aa5c,44,54),(0x39edc,44,55),(0x9362c,46,47),(85369,48,50),(0xe0c99,48,55),(0x1a829,48,59),(85825,50,58),(0x52e28,52,54),(0x7a5c6,56,57),(83147,57,57),(0x89e54,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(614,![24,6,-20,0,-15,8,13,16,-3,40,-12,-12,-4]),(883,![9,-2,1,0,-6,16,40,-7,9,-22,-33,30,-15]),(991,![4,9,-14,0,-2,-8,-4,-8,35,3,26,7,-40]),(774,![21,11,-5,0,18,-40,8,-10,-2,2,-6,8,11]),(11,![12,-6,40,0,-8,-17,-12,-15,-4,10,-9,31,10]),(716,![34,32,-24,0,-16,-11,-9,29,-40,22,-3,0,40]),(1153,![10,18,-16,0,-4,-9,40,-9,4,-11,-7,31,-11]),(987,![0,36,6,0,-6,0,-32,4,7,-40,23,11,-7]),(606,![16,-3,-5,0,-11,8,7,5,17,-21,-13,40,-21]),(945,![40,25,1,0,-17,-26,22,6,-23,40,-26,19,26]),(634,![18,-20,20,0,27,-26,-40,-7,-18,-36,-11,17,35])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t786 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N786

namespace W113Vega13.C08.N788
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t788
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t788.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x221fb,0x2101001010011,[.raw 2 0x377ddf5 10 0x13a020131012d012c06]⟩,⟨2,27582,0x1101001010021,[.raw 2 0x177ddfd 6 0x13a02012702]⟩,⟨2,32715,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x12e020131020104]⟩,⟨2,0x1c2de,0x1101201010001,[.raw 2 0x177ddfd 6 0x13402012702]⟩,⟨2,32273,0x1001001210011,[.raw 2 0x1f7ddf5 8 0x12e020104013102]⟩,⟨2,80719,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x138020136020b0209020308]⟩,⟨2,55186,0x1000100111200,[.raw 2 0x1fdf57f 10 0x130020136020b020906]⟩,⟨2,2028,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013002]⟩,⟨2,38243,0x111001020011,[.raw 2 0x357dff5 34 0x133026439643202ac3001c82f082b032801c824501e01a0180a1750100a0f05d519]⟩,⟨2,23138,0x1000100121100,[.raw 2 0x1fdf75f 8 0x130020133020704]⟩,⟨2,0x1940a,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1300209040136020b04]⟩,⟨2,71461,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,20909,0x110110201110,[.raw 2 0x35d7f57 8 0x131020104012e02]⟩,⟨2,77043,0x121001010011,[.raw 2 0x377ddf5 10 0x133020131012d012c06]⟩,⟨2,10726,0x110011001211,[.raw 2 0x35f5f75 12 0x136020b0203060138020904]⟩,⟨2,28949,0x1001010120011,[.raw 2 0x1f777f5 10 0x12f0222040135020304]⟩,⟨2,5281,0x11101020011,[.raw 2 0x3d5dff5 30 0x4f13604f12d1a2b0126142104921d0a190a170a15028e140aad15013202]⟩,⟨2,39933,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,95187,0x110012000111,[.raw 2 0x35f7fd5 8 0x136020b04012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t788.length) := [(12837,0,0),(25966,0,1),(26276,0,2),(25893,0,3),(25789,0,4),(26141,0,5),(26116,0,6),(25788,0,7),(25949,0,8),(25703,0,9),(25488,0,10),(25971,0,11),(25648,0,12),(12696,1,1),(25848,1,2),(25853,1,3),(26315,1,4),(25945,1,5),(26040,1,6),(25766,1,7),(25865,1,8),(25747,1,9),(25564,1,10),(25777,1,11),(26018,1,12),(13200,2,2),(25836,2,3),(26012,2,4),(26258,2,5),(26274,2,6),(25520,2,7),(26033,2,8),(25772,2,9),(25298,2,10),(26321,2,11),(25203,2,12),(12948,3,3),(25881,3,4),(25900,3,5),(25902,3,6),(25901,3,7),(25906,3,8),(25919,3,9),(25914,3,10),(25930,3,11),(25928,3,12),(0x84493,3,21),(1548,3,22),(0x509a4,3,31),(0x306d3,3,32),(99484,3,40),(0x1e56c5,3,44),(0xc7a97,3,46),(78026,3,54),(12890,4,4),(25629,4,5),(25429,4,6),(25968,4,7),(25776,4,8),(26074,4,9),(26177,4,10),(25562,4,11),(25986,4,12),(13313,5,5),(26719,5,6),(25670,5,7),(26176,5,8),(25285,5,9),(25163,5,10),(27038,5,11),(25031,5,12),(13462,6,6),(25654,6,7),(26229,6,8),(25147,6,9),(25126,6,10),(27253,6,11),(24896,6,12),(13055,7,7),(25819,7,8),(25990,7,9),(26248,7,10),(25563,7,11),(26297,7,12),(0x123493,7,57),(13006,8,8),(25720,8,9),(25607,8,10),(26332,8,11),(25603,8,12),(0x15ac0e,9,9),(26487,9,10),(25334,9,11),(26588,9,12),(73512,9,44),(0x1f9a92,9,45),(0xb82a5,9,46),(0xe6138,9,47),(0x2dbeb6,9,57),(13351,10,10),(24777,10,11),(27060,10,12),(13467,11,11),(24821,11,12),(70018,11,29),(13452,12,12),(0x43de4,13,34),(94692,14,58),(7449,16,43),(80909,18,55),(0x3a531,19,55),(0xe85f8,20,34),(12107,20,58),(0x68999,22,58),(0x55726,23,58),(11708,24,24),(0x33bbc,24,34),(7670,24,43),(0x552a0,24,45),(51214,24,58),(71068,25,44),(88276,27,58),(53362,29,29),(0x1f473,29,31),(32160,29,34),(0x194a7,29,55),(0x34551,29,57),(65012,30,49),(0x22a09,30,55),(0x24516,34,36),(29364,34,43),(0x18e624,34,44),(0x319a6,34,45),(0x2619e6,34,47),(0x808a6,34,53),(0x77961,34,56),(0x11452d,35,49),(0x12d1f7,35,52),(0x66fa7,35,55),(1490,40,43),(66162,43,45),(43536,43,49),(27776,43,50),(65077,43,52),(24298,43,55),(0x1433d4,44,57),(0x64634,45,55),(0x552aa,45,58),(0x2eb7f,46,55),(0xcae71,47,57),(0x7f056,47,58),(0x664e7,48,55),(0x28ccf,54,58),(0x4f002,55,56),(5720,57,58),(0x13ff1d,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(144,![7,2,40,0,-5,17,17,-20,9,-4,-29,28,-30]),(58905,![4,1,0,0,-2,0,-1,2,-4,-4,2,3,-1]),(969,![8,1,4,0,-10,34,40,-4,11,-29,-31,40,-35]),(1059,![5,17,-32,0,-9,22,27,10,7,29,3,-40,-18]),(5819,![1,4,0,0,-3,-1,-1,1,0,1,3,2,-1]),(419,![14,40,1,0,-26,-9,-14,7,2,5,27,24,-15])]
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
theorem conclusion : AffineWireTree.Solves t788 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N788

namespace W113Vega13.C08.N790
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t790
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t790.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x19bdd,0x1101201010001,[.raw 2 0x177ddfd 6 0x13402012702]⟩,⟨2,81975,0x1101001210011,[.raw 2 0x177ddf5 23 0x143b05380f330a323c23021902151613040e5013013a02]⟩,⟨2,0x1a8cf,0x1101021010011,[.raw 2 0x177ddf5 8 0x12f020b04013a02]⟩,⟨2,28584,0x1001001210011,[.raw 2 0x1f7ddf5 8 0x12e020104013102]⟩,⟨2,23057,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x12e020127020b04]⟩,⟨2,72811,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1300209040136020b04]⟩,⟨2,0x277f5,0x1000100111200,[.raw 2 0x1fdf57f 10 0x130020136020b020906]⟩,⟨2,0x1c56f,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,12904,0x1000100121100,[.raw 2 0x1fdf75f 8 0x130020133020704]⟩,⟨2,40603,0x111001020011,[.raw 2 0x357dff5 34 0x133026439643202ac3001c82f082b032801c824501e01a0180a1750100a0f05d519]⟩,⟨2,78381,0x121001010011,[.raw 2 0x377ddf5 21 0x133020a3a053905370a2d0a2c0218021206101411]⟩,⟨2,35797,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,6050,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013002]⟩,⟨2,89239,0x110012000111,[.raw 2 0x35f7fd5 8 0x136020b04012d02]⟩,⟨2,15385,0x110011000211,[.raw 2 0x35f5ff5 10 0x136020b040130020904]⟩,⟨2,23167,0x1001010120011,[.raw 2 0x1f777f5 10 0x12f0222040135020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t790.length) := [(10976,0,0),(22826,0,1),(22006,0,2),(21379,0,3),(20417,0,4),(21285,0,5),(20933,0,6),(22071,0,7),(20756,0,8),(20586,0,9),(21343,0,10),(21748,0,11),(21103,0,12),(11186,1,1),(20921,1,2),(21094,1,3),(20781,1,4),(21614,1,5),(21421,1,6),(22232,1,7),(20376,1,8),(21580,1,9),(21597,1,10),(21016,1,11),(21324,1,12),(0xa72cf,1,52),(11007,2,2),(21185,2,3),(21891,2,4),(20645,2,5),(20578,2,6),(21051,2,7),(20921,2,8),(20854,2,9),(21430,2,10),(22339,2,11),(21810,2,12),(10794,3,3),(21376,3,4),(21542,3,5),(21417,3,6),(21612,3,7),(21500,3,8),(21099,3,9),(21425,3,10),(21612,3,11),(21501,3,12),(0x107553,3,44),(40345,3,48),(11441,4,4),(21190,4,5),(21346,4,6),(20532,4,7),(21793,4,8),(20541,4,9),(20348,4,10),(20767,4,11),(21360,4,12),(0x67b6d,4,59),(11025,5,5),(22037,5,6),(21784,5,7),(21569,5,8),(21850,5,9),(21453,5,10),(20562,5,11),(21221,5,12),(11179,6,6),(21307,6,7),(21944,6,8),(22658,6,9),(21544,6,10),(20271,6,11),(21123,6,12),(11298,7,7),(20666,7,8),(20631,7,9),(21563,7,10),(21618,7,11),(21559,7,12),(11241,8,8),(22504,8,9),(21529,8,10),(21086,8,11),(21120,8,12),(0x438eb,9,9),(22281,9,10),(20258,9,11),(20793,9,12),(0x37221,9,44),(0x873ff,9,45),(0x2f1fab,9,46),(0x112d85,9,47),(10996,10,10),(21849,10,11),(21451,10,12),(11896,11,11),(21952,11,12),(0x1ee0e2,11,35),(50704,11,43),(0x1d0834,11,57),(10949,12,12),(0x232e6,13,34),(0x44045,13,59),(0x2702f,14,59),(0x2e748,15,59),(18003,16,43),(0x5fff6,18,55),(0x2c261,19,59),(0x3c131,21,59),(0x4bfc7,23,59),(55020,24,24),(4324,24,43),(87529,24,44),(71300,24,45),(0x18864,24,46),(37796,24,59),(10975,25,44),(63721,25,55),(23920,26,59),(0x18dfc,27,29),(93915,27,57),(4556,29,29),(1341,29,30),(4470,29,31),(0x2a9a0,29,54),(8786,29,56),(25896,29,57),(0x546b3,30,55),(17418,31,55),(41816,31,57),(0x35a72,31,59),(61674,33,59),(0x244117,34,36),(2611,34,43),(0x322b56,34,44),(0x48af4,34,45),(0x2c3ee0,34,47),(0x5157c,34,48),(0x97229,34,50),(0x4eada,34,55),(0xdf436,34,58),(31751,35,49),(0xadd19,35,52),(66504,36,55),(496,40,43),(83520,43,45),(22828,43,50),(72427,43,52),(67707,43,55),(14765,43,59),(0x16a203,44,57),(0x196dc5,47,57),(0x8815c,48,55),(0x6f160,49,56),(0x10531c,55,58),(0x206c2,56,59),(0x1ba87d,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(54927,![1,-2,-1,1,2,0,-1,1,0,-4,-1,1,0]),(295,![14,-19,-11,9,21,-1,-10,6,3,-40,-12,13,-4]),(133,![29,37,11,1,-40,-7,-18,29,-26,-19,17,32,1]),(0x21e3d,![1,0,1,0,-1,3,3,0,1,-2,-3,4,-3]),(567,![12,20,-35,0,-13,25,27,13,7,31,4,-40,-22]),(1805,![13,40,5,1,-23,-11,-9,13,-10,-9,24,18,-10]),(290,![1,15,-4,2,13,12,1,22,-26,-40,-19,-23,14])]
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
theorem conclusion : AffineWireTree.Solves t790 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N790

namespace W113Vega13.C08.N794
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t794
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t794.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x199b6,0x1000100110200,[.raw 2 0x1fdf5ff 25 0x138020f3e05370536052d021f021e02190211020e0a031415]⟩,⟨2,55103,0x1000100111200,[.raw 2 0x1fdf57f 10 0x130020136020b020906]⟩,⟨2,17606,0x10110201100,[.raw 2 0x3dd7f5f 10 0x13a02012e020b020106]⟩,⟨2,0x19114,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,1147,0x1000100120100,[.raw 2 0x1fdf7df 25 0x13802053e053a05370532052f021e041d0219020d1e030f15]⟩,⟨2,0x1c9c2,0x1000100121100,[.raw 2 0x1fdf75f 23 0x13002053e053a05370532052f021e041d0219020d0f13]⟩,⟨2,1818,0x110110201100,[.raw 2 0x35d7f5f 8 0x13102012e020104]⟩,⟨2,29376,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04012e02]⟩,⟨2,11489,0x20110101100,[.raw 2 0x3fd775f 8 0x13a020133020c04]⟩,⟨2,10446,0x20110100100,[.raw 2 0x3fd77df 10 0x13b020133020c020306]⟩,⟨2,18748,0x110110200100,[.raw 2 0x35d7fdf 12 0x13b020b04012e0203020106]⟩,⟨2,39209,0x1101021010011,[.raw 2 0x177ddf5 8 0x12f020b04013a02]⟩,⟨2,14039,0x1001001211011,[.raw 2 0x1f7dd75 12 0x12e0203020106013b020b04]⟩,⟨2,54324,0x1101001210011,[.raw 2 0x177ddf5 10 0x12e020b020106013a02]⟩,⟨2,77085,0x1101201010001,[.raw 2 0x177ddfd 6 0x13402012702]⟩,⟨2,7486,0x1101201010011,[.raw 2 0x177ddf5 8 0x134020104013a02]⟩,⟨2,7270,0x121001010001,[.raw 2 0x377ddfd 23 0x137020a2d0f2c0a270221022002190217041408102313]⟩,⟨2,54772,0x121001010011,[.raw 2 0x377ddf5 21 0x133020a3a053905370a2d0a2c0218021206101411]⟩,⟨2,7723,0x111001021001,[.raw 2 0x357df7d 36 0x1370203040f3c283b01823828325a2f022b141e0a1d0a1b0a191a181e10028e0101c31b]⟩,⟨2,14579,0x110101021100,[.raw 2 0x35ddf5f 10 0x135020304012f022204]⟩,⟨2,0x1e6b0,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,90231,0x110012000111,[.raw 2 0x35f7fd5 8 0x136020b04012d02]⟩,⟨2,25353,0x1001010120011,[.raw 2 0x1f777f5 10 0x12f0222040135020304]⟩,⟨2,12858,0x1001010121011,[.raw 2 0x1f77775 10 0x12f0222020306013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t794.length) := [(8063,0,0),(14778,0,1),(12987,0,2),(14485,0,3),(15211,0,4),(14330,0,5),(14700,0,6),(14984,0,7),(13016,0,8),(15818,0,9),(13317,0,10),(14131,0,11),(15804,0,12),(6907,1,1),(14359,1,2),(14480,1,3),(14593,1,4),(14292,1,5),(14625,1,6),(14424,1,7),(14388,1,8),(14570,1,9),(14446,1,10),(14542,1,11),(14684,1,12),(62239,1,16),(84853,1,34),(0xac295,1,60),(0x16bf98,1,62),(8076,2,2),(14543,2,3),(14105,2,4),(14796,2,5),(14597,2,6),(13792,2,7),(15972,2,8),(13948,2,9),(15056,2,10),(15219,2,11),(13052,2,12),(7265,3,3),(14454,3,4),(14515,3,5),(14505,3,6),(14497,3,7),(14542,3,8),(14519,3,9),(14511,3,10),(14506,3,11),(14529,3,12),(0x5df47,3,16),(0x2d512,3,17),(0x5f7f4,3,18),(0x241a4,3,19),(17511,3,24),(0x170a57,3,49),(33390,3,50),(0x748b2,3,52),(7703,4,4),(14371,4,5),(13889,4,6),(14352,4,7),(14206,4,8),(15699,4,9),(13682,4,10),(14428,4,11),(14928,4,12),(7248,5,5),(14856,5,6),(14328,5,7),(14459,5,8),(14736,5,9),(14282,5,10),(14597,5,11),(14692,5,12),(8028,6,6),(14452,6,7),(14170,6,8),(14660,6,9),(13613,6,10),(15137,6,11),(14626,6,12),(7506,7,7),(13893,7,8),(14205,7,9),(14979,7,10),(13764,7,11),(14980,7,12),(7811,8,8),(14211,8,9),(15372,8,10),(14426,8,11),(13711,8,12),(8721,9,9),(12131,9,10),(14495,9,11),(14617,9,12),(8484,10,10),(13710,10,11),(13565,10,12),(8075,11,11),(15118,11,12),(45009,11,43),(7573,12,12),(9748,13,43),(68447,16,35),(6147,16,43),(0x67256,16,54),(57337,16,62),(32841,18,29),(79230,18,55),(37016,19,29),(0xa8c4f,24,35),(57352,24,48),(70631,25,29),(11421,26,55),(6839,29,31),(0x6de79,31,55),(11058,34,50),(0x411b1,34,53),(0x59b21,35,44),(0xae42f,35,47),(0x83e85,35,50),(0x2efea,35,52),(0x1102bd,35,60),(0x5cbbf,35,62),(0x31b4b,39,62),(53279,43,45),(5993,43,47),(1815,43,50),(33794,43,52),(9182,43,60),(60756,44,44),(0x3f62c,44,50),(0x11865a,44,62),(0x30ed8,45,56),(0xceaf6,45,62),(0x7e400,46,47),(0x22cae,48,50),(0x2926f,48,56),(0x3e52a,51,62),(15042,53,62),(93308,54,60),(0x2059f,55,56),(3813,55,57),(0x19180,58,59),(0x90280,60,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2330,![3,-1,-11,0,-8,1,6,13,1,7,15,-40,-15]),(52,![10,-8,-1,0,27,-5,-27,-11,10,40,-17,-10,-3]),(87,![3,-3,-2,0,6,-9,26,7,-40,19,-11,-6,26]),(272,![17,-1,-40,0,5,-10,-35,19,-7,-37,33,-17,16]),(1721,![37,5,-33,0,11,0,18,11,-40,32,-36,0,34]),(78993,![0,3,1,0,-2,-4,1,2,0,3,2,-2,0]),(86,![3,16,-39,0,-9,25,36,10,11,-3,7,-9,-40]),(1320,![0,2,3,0,8,-16,-40,22,-19,-26,36,-27,6]),(797,![6,3,-12,0,5,11,-6,17,13,-33,-1,27,-40]),(127,![40,11,-40,0,-5,-24,28,37,-7,27,-2,-30,-23]),(2474,![6,-40,-4,0,13,-8,-9,-9,12,8,2,-4,-9])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t794 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N794

namespace W113Vega13.C08.N795
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t795
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t795.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,51290,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x1380209040136020b020306]⟩,⟨2,0x1a80b,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x138020136020b0209020308]⟩,⟨2,0x1e49b,0x1000100111200,[.raw 2 0x1fdf57f 10 0x130020136020b020906]⟩,⟨2,42663,0x1000100120100,[.raw 2 0x1fdf7df 12 0x1380201330131012f020308]⟩,⟨2,7871,0x1000100121100,[.raw 2 0x1fdf75f 10 0x1300201330131012f06]⟩,⟨2,7593,0x1000200110100,[.raw 2 0x1fff5df 12 0x13802013c02090203020108]⟩,⟨2,6630,0x1000200111100,[.raw 2 0x1fff55f 10 0x13002013c0209020106]⟩,⟨2,0x1cc55,0x1101201010001,[.raw 2 0x177ddfd 6 0x13402012702]⟩,⟨2,9351,0x1101201011001,[.raw 2 0x177dd7d 10 0x134020304013b020104]⟩,⟨2,8254,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x12e020131020104]⟩,⟨2,36325,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,23287,0x1101001210011,[.raw 2 0x177ddf5 10 0x12e020b020106013a02]⟩,⟨2,13399,0x10110200100,[.raw 2 0x3dd7fdf 12 0x13b02012e020b0203020108]⟩,⟨2,52950,0x10110201100,[.raw 2 0x3dd7f5f 10 0x13a02012e020b020106]⟩,⟨2,15866,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,37155,0x110110200110,[.raw 2 0x35d7fd7 12 0x13b020b020106012e020304]⟩,⟨2,10773,0x110110201110,[.raw 2 0x35d7f57 8 0x131020104012e02]⟩,⟨2,27966,0x10101020011,[.raw 2 0x3dddff5 34 0x1913e4636052d462c032b4b270221021f561d0216020d028e0301dc190132020904]⟩,⟨2,9564,0x110101021100,[.raw 2 0x35ddf5f 10 0x135020304012f022204]⟩,⟨2,59082,0x121001010011,[.raw 2 0x377ddf5 21 0x133020a3a053905370a2d0a2c0218021206101411]⟩,⟨2,16631,0x121001011001,[.raw 2 0x377dd7d 36 0x137020304323e4b3b03a93803903619354b2c012a0e291e1d281901be1401dc10088119]⟩,⟨2,61514,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,17213,0x2010010001111,[.raw 2 0x3df7f55 12 0x12c020304013e020b020906]⟩,⟨2,40835,0x110012000111,[.raw 2 0x35f7fd5 8 0x136020b04012d02]⟩,⟨2,42846,0x110012001111,[.raw 2 0x35f7f55 12 0x136020b020306013e020904]⟩,⟨2,50482,0x1001010120011,[.raw 2 0x1f777f5 10 0x12f0222040135020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t795.length) := [(1401,0,0),(4922,0,1),(5153,0,2),(3965,0,3),(2803,0,4),(3416,0,5),(3432,0,6),(4360,0,7),(5674,0,8),(2773,0,9),(5766,0,10),(4418,0,11),(2009,0,12),(1691,1,1),(3519,1,2),(3909,1,3),(4633,1,4),(2853,1,5),(3637,1,6),(3046,1,7),(5128,1,8),(5021,1,9),(4180,1,10),(5200,1,11),(2835,1,12),(0x1b7bb1,1,34),(0x759c0,1,60),(0x189ea,1,62),(745,2,2),(3910,2,3),(5176,2,4),(4866,2,5),(5411,2,6),(3547,2,7),(3192,2,8),(5273,2,9),(2169,2,10),(3117,2,11),(4560,2,12),(1960,3,3),(4006,3,4),(3938,3,5),(3967,3,6),(3927,3,7),(3960,3,8),(3965,3,9),(3943,3,10),(3945,3,11),(3952,3,12),(0x3e342,3,37),(0x25416,3,46),(0x18c3c3,3,49),(0x13bbca,3,50),(0x2a60b,3,62),(1047,4,4),(3798,4,5),(3281,4,6),(5397,4,7),(4314,4,8),(2676,4,9),(6311,4,10),(3071,4,11),(2554,4,12),(2230,5,5),(3950,5,6),(4201,5,7),(3208,5,8),(4549,5,9),(3490,5,10),(2700,5,11),(4614,5,12),(2118,6,6),(3658,6,7),(4352,6,8),(4231,6,9),(3802,6,10),(4496,6,11),(3659,6,12),(1428,7,7),(3557,7,8),(4484,7,9),(2056,7,10),(5016,7,11),(5573,7,12),(1940,8,8),(5474,8,9),(3384,8,10),(4586,8,11),(3568,8,12),(1459,9,9),(4361,9,10),(4581,9,11),(2237,9,12),(0x7b3c1,9,29),(0x2e00fa,9,62),(733,10,10),(6492,10,11),(6203,10,12),(861,11,11),(1601,11,12),(59811,11,43),(0x13e2f0,11,57),(1717,12,12),(4587,13,43),(15824,16,43),(0x54d07,18,55),(0x490b6,20,35),(0x705f7,24,35),(6560,24,43),(23234,24,48),(68149,26,55),(0x189d2,29,47),(0x31574,31,55),(7415,34,43),(0x1da2a,34,44),(1295,34,47),(0x1ede24,34,50),(0x1839ba,34,51),(30700,34,53),(0xbac95,34,54),(0x1576a8,35,47),(0xdba08,35,52),(0x104548,35,60),(0x7656d,35,62),(36066,43,45),(10620,43,47),(31866,43,52),(21026,43,60),(32503,43,62),(9811,44,44),(35865,44,50),(0x4d681,44,55),(0x1b74b,46,55),(0x30d25,48,50),(0x6a84b,48,55),(78754,50,61),(0x77154,50,62),(0x3d986,54,60),(91566,54,62),(10026,55,57),(0x54d1f,55,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(13898,![1,-2,-1,0,0,1,-1,0,3,-1,0,3,-4]),(700,![8,2,-6,0,14,-17,-40,17,-2,-4,18,-19,0]),(2819,![30,7,-1,0,-11,-14,8,19,-40,34,-14,1,29]),(3,![1,-19,30,0,12,-10,-30,-15,1,-8,-18,40,23]),(2681,![4,-17,-27,0,40,1,4,-18,12,18,-27,-17,9]),(121,![35,31,-21,0,6,-31,4,-16,23,14,11,40,-28]),(446,![2,-4,-6,0,6,-16,-17,2,-30,-40,25,0,28]),(1132,![19,22,-12,0,-6,-8,-2,25,-17,21,4,-40,3]),(54749,![4,1,-4,0,3,0,2,-2,-2,1,-4,3,2]),(344,![40,7,-39,0,28,1,15,-21,-21,13,-38,31,25]),(56914,![2,4,-1,0,-3,-2,3,2,1,-2,2,4,-4]),(922,![4,-2,1,0,6,9,14,-24,16,39,-40,31,12]),(967,![4,22,20,0,11,-14,-13,-8,-28,-10,-11,0,40]),(25119,![3,-3,-1,0,1,-3,-1,0,-2,4,2,-2,0]),(743,![29,-26,-7,0,11,-27,-11,-3,-18,40,15,-19,0])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t795 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N795

namespace W113Vega13.C08.N796
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t796
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t796.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0x2d70ed96a4194e233df08,0x1001102111000,[.raw 2 0x1f5f57f 8 0x12d020136020b04]⟩,⟨2,0xff6aa67571b62e4cb8a0,0x1101102111000,[.raw 2 0x175f57f 8 0x12d020b04013602]⟩,⟨2,0x6b68dd6f62f596b6d197c,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x12e020131020104]⟩,⟨2,0xa5c7a92592846bf769512,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x1e34088e4bba831c47c3c,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x19ecf3bfd70b9fdfd1cba,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x1380209040136020b020306]⟩,⟨2,0x3eab8aa98bf8bdf4c3a5a,0x110012000111,[.raw 2 0x35f7fd5 8 0x136020b04012d02]⟩,⟨2,0x5bd92bc51dea1250ca9f0,0x1020010000111,[.raw 2 0x1ff7fd5 25 0x12c020a3d0a37052d0220041e041d041c0214021102101915]⟩,⟨2,0x10bb1d1e745e9d03cd7c4,0x1001010121100,[.raw 2 0x1f7775f 10 0x13d0202040133022404]⟩,⟨2,0x1cde7ebac3a411fa19516,0x2101101111000,[.raw 2 0x375d57f 8 0x12d020b04012c02]⟩,⟨2,0x253d9d2ed5c79302a71a0,0x10012000111,[.raw 2 0x3df7fd5 8 0x13602012d020b04]⟩,⟨2,0x35d9e1a98ddcdf7956e10,0x1101100110012,[.raw 2 0x175f5f7 12 0x13402220201060139020304]⟩,⟨2,0x32bc211560e2ff66bc88,0x1101100111012,[.raw 2 0x175f577 12 0x13402220203020108013902]⟩,⟨2,0x5c91ecaae2eeb1b5ace68,0x1001010120001,[.raw 2 0x1f777fd 15 0x193d012b012a190701350203020106]⟩,⟨2,0x6171d52aade6ac7c38226,0x1000200110100,[.raw 2 0x1fff5df 12 0x13802013c02090203020108]⟩,⟨2,0x2712d617ee1f6d563c3f4,0x1000100121100,[.raw 2 0x1fdf75f 31 0x1300204f13d04f1331a2b0126028e1e0a1d0a1c02841b141a02980d0aad15]⟩,⟨2,0x87f5f5babb5cd9b1ecb4,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x138020136020b0209020308]⟩,⟨2,0x66b229d6508f9b9d25b70,0x1000100111200,[.raw 2 0x1fdf57f 10 0x130020136020b020906]⟩,⟨2,0xa7e7c64fc88b18ec4ac,0x1101201011001,[.raw 2 0x177dd7d 10 0x134020304013b020104]⟩,⟨2,0x2e6aee7734cecfc312f1c,0x1001010120011,[.raw 2 0x1f777f5 29 0x323d192c012b3222021d0a1b021a0c190a130210280150170135020304]⟩,⟨2,0xe1849c9139bddec858ce,0x1000100111210,[.raw 2 0x1fdf577 12 0x1300201040139020b020906]⟩,⟨2,0x548799aa03c082e2cc9ea,0x110101020001,[.raw 2 0x35ddffd 12 0x137022404013d0202020106]⟩,⟨2,0x44e887688dddfb3c004f4,0x110101020011,[.raw 2 0x35ddff5 10 0x133022404013d020204]⟩,⟨2,0xa1d39fd50dd9ea9d6496,0x20110101100,[.raw 2 0x3fd775f 8 0x13a020133020c04]⟩,⟨2,0x2f560fdce81061d453336,0x20110101110,[.raw 2 0x3fd7757 8 0x127020137020c04]⟩,⟨2,0x236cee811b40b1c988488,0x10110200110,[.raw 2 0x3dd7fd7 12 0x13b020104012e020b020306]⟩,⟨2,0x169a26a63b5670211b67a,0x10210101110,[.raw 2 0x3df7757 6 0x12702013402]⟩,⟨2,0x120991f17c1ddb5997d52,0x121101111000,[.raw 2 0x375d57f 25 0xa3d0a37052d0220041e041d041c0214021102101915012c02]⟩,⟨2,0x16e01e6678027c2274600,0x1101021010011,[.raw 2 0x177ddf5 8 0x12f020b04013a02]⟩,⟨2,0x2fea29015679684cdd824,0x10010101102,[.raw 2 0x3df775f 12 0x13902220203060134020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t796.length) := [(0x734f1b353ca5d0d4d5062,3,40),(0x2e49b0f3d56d4c39bca22,3,43),(0x1b9ab865364f0e53c4eae,12,43),(0x5147b45e8080b7a9f8fe4,14,14),(0xf0fac1b0c657f4b6830e,14,56),(0x738e2582ed7ddfe22c574,16,16),(0x2cf2df2cd534e6c806f3bc,16,34),(0x130c3198262521843b9fa,16,43),(0xa683f9fe5a87ea9b2db0,17,17),(0x1308f1ed9cb8cd2d3d476c,17,56),(0x8997681a83f0d34b256de,18,54),(0x5e25f5ed488138faf1388,19,19),(0x2b2c418233d659171fd34,19,25),(0x82fd106f25d0562742f5e,20,54),(0xbc0196b860ee66394b3c4,20,59),(0x801676f698e1342cc72de,20,61),(0xcacf4fd6463a077555ec,21,29),(0x2fbc6ed72c1ba0431d210,22,29),(0x19af6c0902ae7ecee8544,22,53),(0x7288fb70dfb85bddb2082,22,54),(0xe421db0d483d0876853fc,23,35),(0x1262293420233951b4ac0e,23,61),(0x14346850d46b253d4bfb9c,24,35),(0x19a487864996be740e306,26,56),(0x265d75b95224c8c0b46510,26,61),(0x1032619945123b1b582a9c,27,30),(0x690153c34cc115c30eac,27,42),(0xa80882363fdf6434baa10,28,29),(0xfd632b51955a2b79f8f8,28,60),(0x1e9d853115a8889970826,28,61),(0x4eb6b1d6409d4d1d3a734,29,29),(0x4ca4992eccd2b1d9e2f70,29,30),(0x1388b27ed7e1e59951ad0,29,31),(0x24aa3019fa0fad0f1172,29,41),(0xb423119b6f4502b50bf4,29,42),(0x151d99209aba1b9bfccde,29,43),(0x12998bc548842648d02310,29,59),(0xa8e8ef4563a9d159f6bfe,30,58),(0x132c4db9c1bdc90d017e48,30,61),(0x1bb2c23c6c33ee0b24a82c,31,35),(0x68c6d8b2c1a0dd38fc638,31,55),(0x12beae13df54ae4a88d686,32,48),(0x2252bc4763dfdf34ff4e0,32,61),(0x8fe815e073decb5e097a0,33,44),(0x55e0cf21a8759a63bd57c,33,51),(0x1ad41adba9d8d5585dc92,34,38),(0x8167683ebcdbaa06fe00,38,61),(0xd1083ce4706354e68994,40,57),(0x1ae88e179cba2a0f986a,42,54),(0x29779682f38b689fdef7b,42,57),(0x83721f0c62f8d805aea15,42,61),(0x112d57f13115d5c794bb3,43,44),(0x2b9bd079925e3d66e93e0,43,45),(0x4f8d032d180948b1c98b,43,51),(0x36a6f05158696cafc43e,43,55),(0x53b6817e4992a15045f0b,43,60),(0x72564c66738049357b8e3,43,61),(0x54c2d459904028f76b88b7,44,44),(0x404ef8959703a1419fd121,44,51),(0x62f760f0132483e89ccbc,46,47),(0x2b889635b2b6bb5a898ec,58,58),(0x170d8d7071834315ab0968,59,59)]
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
theorem conclusion : AffineWireTree.Solves t796 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N796

namespace W113Vega13.C08.N797
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t797
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t797.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x1aab6,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x12e020131020104]⟩,⟨2,10361,0x1001001210011,[.raw 2 0x1f7ddf5 8 0x12e020104013102]⟩,⟨2,15503,0x1101001210011,[.raw 2 0x177ddf5 10 0x1340223020106013a02]⟩,⟨2,4482,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x138020136020b0209020308]⟩,⟨2,0x1d141,0x1000100111200,[.raw 2 0x1fdf57f 10 0x130020136020b020906]⟩,⟨2,0x1f19a,0x20110101100,[.raw 2 0x3fd775f 8 0x13a020133020c04]⟩,⟨2,82632,0x1000100121100,[.raw 2 0x1fdf75f 8 0x130020133020704]⟩,⟨2,24094,0x1101201010001,[.raw 2 0x177ddfd 6 0x13402012702]⟩,⟨2,7391,0x110110201110,[.raw 2 0x35d7f57 8 0x131020104012e02]⟩,⟨2,11220,0x10110200100,[.raw 2 0x3dd7fdf 12 0x13b02013402230203020108]⟩,⟨2,27000,0x10110200110,[.raw 2 0x3dd7fd7 12 0x13b02010401340223020306]⟩,⟨2,4411,0x110110200110,[.raw 2 0x35d7fd7 12 0x13b020b020106012e020304]⟩,⟨2,15149,0x110011001211,[.raw 2 0x35f5f75 14 0x136020b020306013c013b013406]⟩,⟨2,37845,0x1001102111000,[.raw 2 0x1f5f57f 8 0x12d020136020b04]⟩,⟨2,68947,0x1001100110200,[.raw 2 0x1f5f5ff 14 0x13c013b0134060136020b020306]⟩,⟨2,47807,0x1020110100110,[.raw 2 0x1fd77d7 29 0xa3b2d382836052d0a2c01290525061d06191014181064170137020304]⟩,⟨2,2138,0x1020110101110,[.raw 2 0x1fd7757 23 0xa2d0f2c0a270221022002190217041408102313013702]⟩,⟨2,96152,0x110101020001,[.raw 2 0x35ddffd 10 0x137022404013c020704]⟩,⟨2,44438,0x1101021010011,[.raw 2 0x177ddf5 8 0x12f020b04013a02]⟩,⟨2,1407,0x1121001010011,[.raw 2 0x177ddf5 8 0x133020c04013a02]⟩,⟨2,28552,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x1c035,0x110012000111,[.raw 2 0x35f7fd5 8 0x136020b04012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t797.length) := [(15211,0,0),(29868,0,1),(30188,0,2),(30689,0,3),(31576,0,4),(29843,0,5),(30289,0,6),(30507,0,7),(31325,0,8),(29291,0,9),(30829,0,10),(31256,0,11),(30351,0,12),(15373,1,1),(30752,1,2),(30589,1,3),(30264,1,4),(30492,1,5),(30376,1,6),(30547,1,7),(30789,1,8),(30163,1,9),(30639,1,10),(30757,1,11),(30545,1,12),(15101,2,2),(30611,2,3),(29924,2,4),(30610,2,5),(29869,2,6),(31081,2,7),(30140,2,8),(30629,2,9),(31283,2,10),(30441,2,11),(30863,2,12),(15177,3,3),(30681,3,4),(30362,3,5),(30402,3,6),(30372,3,7),(30382,3,8),(30448,3,9),(30386,3,10),(30396,3,11),(30372,3,12),(0x281ca,3,32),(19626,3,40),(29368,3,41),(33338,3,43),(0x52125,3,44),(0xb6162,3,48),(0x6bc0e,3,53),(0x5e670,3,55),(15369,4,4),(30660,4,5),(30884,4,6),(31227,4,7),(29755,4,8),(30731,4,9),(29843,4,10),(31086,4,11),(31149,4,12),(15198,5,5),(29711,5,6),(30243,5,7),(30787,5,8),(30607,5,9),(31045,5,10),(30021,5,11),(30515,5,12),(14878,6,6),(30488,6,7),(30468,6,8),(30829,6,9),(31581,6,10),(30349,6,11),(30633,6,12),(14931,7,7),(31089,7,8),(29368,7,9),(30040,7,10),(30562,7,11),(29846,7,12),(14599,8,8),(31628,8,9),(30610,8,10),(30028,8,11),(30960,8,12),(15741,9,9),(30388,9,10),(30104,9,11),(30334,9,12),(0xef893,9,35),(14929,10,10),(30092,10,11),(29604,10,12),(15408,11,11),(30532,11,12),(0x32ed5,11,16),(0x47675,11,34),(0x11111f,11,35),(0x1b488d,11,36),(0x38e7d,11,44),(0x1d400,11,50),(0x29ceb,11,56),(0x690f9,11,57),(15203,12,12),(5680,16,43),(0x4568b,16,60),(0x1fa1b,24,34),(0x80297,24,35),(81599,24,56),(0x2c3bf,24,60),(48867,25,47),(0x1b2f1,27,35),(74013,29,29),(0x3e424,29,34),(0x2c319,29,58),(39903,29,59),(0x31c6b,30,34),(77362,31,55),(0x144d99,34,48),(0x4cc15,34,49),(0x897ac,34,50),(0x6aa8b,34,53),(0x9dfd7,35,47),(0x74834,35,52),(0x1158a8,36,55),(10134,37,43),(163,40,43),(8944,40,60),(6437,43,44),(50470,43,45),(28807,43,47),(7679,43,50),(11490,43,52),(0x797c4,44,44),(0x4991a,44,50),(0x71747,44,55),(0x27232,44,57),(0x1880b,44,60),(0x4de33,45,45),(42226,46,47),(23196,47,47),(2549,47,55),(76801,47,60),(5903,50,50),(0x1438b5,52,55),(0xd8e47,52,60),(0x20a39,55,57),(0x4161c,58,58),(0x79f3d,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(21989,![1,1,2,0,-2,2,4,-1,0,0,-4,0,-1]),(480,![14,7,23,0,-18,22,39,-6,-4,0,-40,0,-11]),(1863,![28,7,-16,0,-19,7,-4,27,-40,23,6,-6,16]),(817,![29,-32,-40,0,20,27,0,-13,7,-9,-7,-16,-14]),(629,![25,10,5,0,17,-16,-8,13,-13,-40,-12,20,-2]),(209,![4,-3,13,0,-39,11,-1,12,1,-34,40,-22,-39]),(417,![15,-7,-17,0,-3,-40,40,-4,5,15,18,20,-18])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t797 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N797

namespace W113Vega13.C08.N798
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t798
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t798.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x3129b,0x1000100121100,[.raw 2 0x1fdf75f 25 0x130020a380a3705360f320a27081d021b04190218040d1e15]⟩,⟨2,92495,0x1000100111200,[.raw 2 0x1fdf57f 10 0x130020136020b020906]⟩,⟨2,51774,0x1101201010001,[.raw 2 0x177ddfd 6 0x13402012702]⟩,⟨2,14104,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x12e020127020b04]⟩,⟨2,64042,0x1001001210011,[.raw 2 0x1f7ddf5 8 0x12e020104013102]⟩,⟨2,48733,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,92839,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,5765,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04012e02]⟩,⟨2,19348,0x110011000211,[.raw 2 0x35f5ff5 10 0x136020b040130020904]⟩,⟨2,0x21a6f,0x110012000111,[.raw 2 0x35f7fd5 8 0x136020b04012d02]⟩,⟨2,42941,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,72084,0x1020010000111,[.raw 2 0x1ff7fd5 10 0x12c0201330131012d06]⟩,⟨2,16564,0x10210101110,[.raw 2 0x3df7757 6 0x12702013402]⟩,⟨2,96316,0x121001010011,[.raw 2 0x377ddf5 10 0x133020131012d012c06]⟩,⟨2,5537,0x121001010001,[.raw 2 0x377ddfd 23 0x137020a2d0f2c0a270221022002190217041408102313]⟩,⟨2,38249,0x1001010120011,[.raw 2 0x1f777f5 12 0x12f02220401380135013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t798.length) := [(3669,0,0),(8077,0,1),(9295,0,2),(10263,0,3),(8254,0,4),(9625,0,5),(9197,0,6),(8093,0,7),(9620,0,8),(9518,0,9),(8415,0,10),(9580,0,11),(7889,0,12),(4103,1,1),(8755,1,2),(8929,1,3),(8005,1,4),(9859,1,5),(9800,1,6),(8999,1,7),(9416,1,8),(8272,1,9),(8551,1,10),(10157,1,11),(8105,1,12),(0x60973,1,20),(0x8e790,1,45),(0xba4fc,1,55),(3702,2,2),(8126,2,3),(9791,2,4),(9595,2,5),(9536,2,6),(8800,2,7),(8676,2,8),(9167,2,9),(8010,2,10),(8339,2,11),(8250,2,12),(3794,3,3),(9885,3,4),(8067,3,5),(8492,3,6),(8752,3,7),(8234,3,8),(8903,3,9),(8654,3,10),(7943,3,11),(9130,3,12),(0x26734,3,30),(0x2a638,3,45),(37209,3,49),(0x1775b0,3,55),(4167,4,4),(8662,4,5),(8881,4,6),(8499,4,7),(9165,4,8),(8110,4,9),(8735,4,10),(9458,4,11),(8115,4,12),(3545,5,5),(6670,5,6),(9077,5,7),(8065,5,8),(9478,5,9),(10242,5,10),(7498,5,11),(10393,5,12),(3979,6,6),(7976,6,7),(9687,6,8),(9369,6,9),(9704,6,10),(8821,6,11),(9830,6,12),(4491,7,7),(9070,7,8),(9733,7,9),(9756,7,10),(8499,7,11),(8510,7,12),(4307,8,8),(7117,8,9),(8435,8,10),(8847,8,11),(9178,8,12),(3715,9,9),(7983,9,10),(9392,9,11),(10043,9,12),(16404,9,29),(0xa4967,9,45),(4230,10,10),(8683,10,11),(7988,10,12),(3925,11,11),(10001,11,12),(0x3397f,11,35),(25091,11,43),(0x26a860,11,48),(97589,11,54),(4424,12,12),(71804,13,34),(96549,13,56),(60006,15,56),(32986,16,35),(19149,16,43),(0x3e257,18,55),(48073,22,56),(0x38271,24,35),(0x30b99,24,48),(0x2e719,25,56),(16228,26,29),(0x29498,26,56),(2193,29,43),(70806,29,46),(0x24868,29,54),(87224,30,48),(55496,31,55),(0x3ee35,31,56),(0x12ae92,34,36),(0x793a4,34,39),(0x41298,34,44),(0xc74e5,34,47),(0x84310,34,50),(0x8e545,34,55),(0x1bda64,35,36),(0x3432a,35,45),(0x45c94,35,47),(0x1056a0,35,50),(0xf6d50,35,52),(17321,36,43),(3903,37,43),(0x2eb0c,39,39),(0x4ab08,39,44),(14203,40,56),(146,41,43),(52923,41,56),(93015,43,45),(41191,43,47),(36894,43,52),(14217,43,56),(0x6a0d0,44,44),(0xb1478,44,50),(0x2edfb,45,46),(0x37be8,45,48),(2507,46,47),(0x8566e,48,49),(0x2bab0,48,55),(0x2028c,50,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(680,![4,13,-14,12,-3,6,-1,-1,-2,21,-1,-40,21]),(12538,![2,0,-4,-2,0,2,2,0,2,4,-3,-2,0]),(69929,![2,-1,0,0,0,0,-2,1,-4,1,0,-2,3]),(164,![17,-11,0,0,0,3,-19,15,-40,10,-2,-21,26]),(67183,![0,4,0,-2,0,0,-1,0,0,0,0,0,1]),(16565,![0,1,1,0,0,0,1,-2,0,4,-3,2,2]),(147,![3,4,14,-5,1,-40,-32,-15,24,22,31,-7,2]),(807,![31,16,-12,-17,12,-15,-5,12,-32,3,-11,-40,35]),(0x19ac5,![4,-3,-3,-1,4,-1,-1,-2,0,-1,-1,3,-2]),(2235,![11,8,-3,0,-5,2,21,-13,-11,17,-33,12,40]),(32,![6,-40,2,3,-18,20,24,15,-5,-34,-15,28,-12]),(366,![11,-11,1,6,18,-40,13,-25,30,-7,-1,16,-6]),(420,![31,3,35,-1,-4,-35,-28,12,-35,-40,13,1,31]),(1945,![18,-4,-12,-40,11,-3,3,3,-9,3,-4,-3,-10])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t798 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N798

namespace W113Vega13.C08.N800
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t800
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t800.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2f3fb,0x1000100111200,[.raw 2 0x1fdf57f 12 0x1300201380136012e020b08]⟩,⟨2,0x1fef1,0x1000100121100,[.raw 2 0x1fdf75f 10 0x1300201330131012f06]⟩,⟨2,57334,0x1101201010001,[.raw 2 0x177ddfd 6 0x13402012702]⟩,⟨2,8749,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,98304,0x110110201110,[.raw 2 0x35d7f57 21 0x19380531012b3222161e021d021a0c105511012e02]⟩,⟨2,58934,0x1001001210011,[.raw 2 0x1f7ddf5 10 0x1370133012e06013102]⟩,⟨2,61649,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0x2b01c,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,989,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x12f02013102]⟩,⟨2,65440,0x1000110101120,[.raw 2 0x1fd775f 6 0x13702013302]⟩,⟨2,14102,0x1020110101100,[.raw 2 0x1fd775f 10 0x131012d012c06013302]⟩,⟨2,64976,0x110012000111,[.raw 2 0x35f7fd5 8 0x136020b04012d02]⟩,⟨2,17434,0x111001020011,[.raw 2 0x357dff5 11 0x133021937012b01261907]⟩,⟨2,45894,0x121001010011,[.raw 2 0x377ddf5 10 0x133020131012d012c06]⟩,⟨2,5707,0x1001010121011,[.raw 2 0x1f77775 10 0x12f0222020306013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t800.length) := [(1950,0,0),(3366,0,1),(3596,0,2),(3809,0,3),(3979,0,4),(3536,0,5),(3669,0,6),(3672,0,7),(3634,0,8),(4036,0,9),(4001,0,10),(3739,0,11),(4539,0,12),(2037,1,1),(3430,1,2),(3848,1,3),(3521,1,4),(3892,1,5),(4295,1,6),(3744,1,7),(3448,1,8),(4776,1,9),(3321,1,10),(4211,1,11),(4571,1,12),(1978,2,2),(3844,2,3),(3055,2,4),(4204,2,5),(4143,2,6),(3798,2,7),(4178,2,8),(3516,2,9),(3935,2,10),(4181,2,11),(2997,2,12),(1840,3,3),(3843,3,4),(3717,3,5),(3751,3,6),(3712,3,7),(3697,3,8),(3697,3,9),(3690,3,10),(3707,3,11),(3694,3,12),(0xe97e0,3,17),(0x26fd0,3,21),(0x2bfc7,3,22),(0x40deb,3,26),(36644,3,28),(0x5f7c7,3,30),(0x282a4,3,34),(0x10c4df,3,35),(0x1fc129,3,37),(9724,3,38),(24748,3,41),(0x287ba,3,45),(0xeeb34,3,50),(2095,4,4),(3741,4,5),(3432,4,6),(4403,4,7),(3853,4,8),(3407,4,9),(4280,4,10),(3832,4,11),(3686,4,12),(1847,5,5),(3687,5,6),(3522,5,7),(3767,5,8),(3959,5,9),(3641,5,10),(3511,5,11),(3899,5,12),(1839,6,6),(3791,6,7),(3757,6,8),(3713,6,9),(3940,6,10),(3082,6,11),(3878,6,12),(1681,7,7),(3254,7,8),(4546,7,9),(2961,7,10),(4219,7,11),(4549,7,12),(1819,8,8),(4155,8,9),(3557,8,10),(3641,8,11),(4095,8,12),(1723,9,9),(4071,9,10),(2665,9,11),(2847,9,12),(8102,9,45),(1509,10,10),(4524,10,11),(4054,10,12),(1470,11,11),(3378,11,12),(29131,11,43),(97327,11,54),(1238,12,12),(66664,13,35),(18820,16,43),(9448,16,44),(0x1ee1d,16,56),(4691,29,43),(98768,29,47),(0x2978c,29,54),(3738,30,43),(62217,34,44),(0x3b38b,34,54),(46750,34,56),(0x1df581,35,36),(0x162789,35,37),(0x321df1,35,44),(0x1454db,35,45),(0x12c9f5,35,47),(0x107b5a,35,50),(0x3c78d,35,52),(0x50ac6,35,53),(0x23b827,35,55),(0xbabeb,35,56),(0x5e1a9,36,54),(0x135b3c,36,56),(0x33fea,39,55),(0x6ea03,39,56),(1288,40,43),(7029,40,54),(0x1c4e3,43,45),(21572,43,49),(0x8da33,44,44),(0x23a90,44,50),(12689,44,55),(0x139842,44,56),(0x48cf9,45,54),(0xeffbf,45,55),(0x11f106,45,56),(0x95500,46,46),(0x3e5f6,46,47),(0x331e3,48,50),(95776,48,55),(42197,48,56),(0x22002,51,55),(0x6c3db,53,55),(550,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(52506,![4,2,-3,0,3,-2,0,-1,-2,2,2,1,-4]),(431,![1,0,2,0,14,-15,-17,5,-16,-40,18,11,6]),(78,![27,29,-37,0,9,12,12,9,14,-21,-5,-1,-40]),(35498,![4,3,-1,0,-2,-4,2,3,-4,2,0,-3,3]),(627,![38,27,-11,0,-21,-37,19,35,-40,16,1,-26,31]),(0x257c4,![2,-3,-1,0,4,0,-1,-1,0,-1,-4,-4,3]),(23550,![0,0,1,0,-1,0,4,-3,0,1,-2,3,1]),(54383,![2,0,-4,0,-1,1,2,2,1,4,-2,-1,-1]),(272,![27,-16,-26,0,-18,20,23,8,20,-7,0,14,-40]),(1449,![5,-1,-9,0,10,2,20,-26,2,35,-40,30,19]),(23552,![4,1,-2,0,1,-2,-1,0,-2,-1,1,1,0]),(2697,![40,15,-17,0,13,-25,-6,2,-25,-6,6,7,2]),(156,![33,1,-10,0,-36,15,40,-30,23,-1,-9,7,-12]),(76206,![1,1,0,0,1,0,-1,-1,0,-3,-1,4,0]),(168,![5,40,-32,0,15,-2,10,7,-5,20,-22,2,16]),(113,![4,40,7,0,-13,-7,-8,21,18,-28,9,-20,-24])]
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
theorem conclusion : AffineWireTree.Solves t800 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N800

namespace W113Vega13.C08.N802
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t802
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t802.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,41373,0x1000100121100,[.raw 2 0x1fdf75f 10 0x1300201330131012f06]⟩,⟨2,0x54330,0x1000100111200,[.raw 2 0x1fdf57f 10 0x130020136020b020906]⟩,⟨2,22468,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1300209040136020b04]⟩,⟨2,85972,0x1101201010001,[.raw 2 0x177ddfd 6 0x13402012702]⟩,⟨2,0x241d8,0x1101001010021,[.raw 2 0x177ddfd 6 0x13902012702]⟩,⟨2,67484,0x2101001010011,[.raw 2 0x377ddf5 10 0x139020131012d012c06]⟩,⟨2,12465,0x111011020011,[.raw 2 0x3575ff5 10 0x1330131012f06013002]⟩,⟨2,26020,0x110110201110,[.raw 2 0x35d7f57 10 0x1370133013106012e02]⟩,⟨2,4091,0x110011000211,[.raw 2 0x35f5ff5 10 0x136020b040130020904]⟩,⟨2,18089,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,50152,0x1000110101120,[.raw 2 0x1fd775f 6 0x13702013302]⟩,⟨2,2134,0x1020110101100,[.raw 2 0x1fd775f 10 0x131012d012c06013302]⟩,⟨2,34093,0x121001010011,[.raw 2 0x377ddf5 10 0x133020131012d012c06]⟩,⟨2,15542,0x11101020011,[.raw 2 0x3d5dff5 30 0x4f13604f12d1a2b0126142104921d0a190a170a15028e140aad15013202]⟩,⟨2,38729,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,86349,0x110012000111,[.raw 2 0x35f7fd5 8 0x136020b04012d02]⟩,⟨2,2234,0x1020010000111,[.raw 2 0x1ff7fd5 10 0x12c0201330131012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t802.length) := [(4026,0,0),(6037,0,1),(4323,0,2),(6164,0,3),(6406,0,4),(4728,0,5),(7254,0,6),(6035,0,7),(5824,0,8),(5743,0,9),(6722,0,10),(6576,0,11),(5182,0,12),(3191,1,1),(6766,1,2),(6049,1,3),(4989,1,4),(5493,1,5),(6185,1,6),(6448,1,7),(5301,1,8),(6154,1,9),(6291,1,10),(5865,1,11),(6215,1,12),(3029,2,2),(6097,2,3),(4228,2,4),(7956,2,5),(6570,2,6),(6438,2,7),(5246,2,8),(7354,2,9),(6513,2,10),(5871,2,11),(6229,2,12),(2935,3,3),(0x49a4ed,3,4),(0x31d103,3,5),(5848,3,6),(5844,3,7),(5873,3,8),(5851,3,9),(5826,3,10),(5847,3,11),(5848,3,12),(0x5e9e6,3,15),(0x3bc5c,3,16),(0xb2dab,3,17),(35152,3,20),(4501,3,24),(0x3dd8c,3,26),(0x20700,3,34),(58343,3,41),(0xfcb77,3,45),(0x84fba,3,50),(51168,3,51),(4106,4,4),(4890,4,5),(5775,4,6),(4946,4,7),(8084,4,8),(5193,4,9),(5696,4,10),(6680,4,11),(5805,4,12),(4148,5,5),(4263,5,6),(6870,5,7),(4258,5,8),(4889,5,9),(5600,5,10),(5326,5,11),(7223,5,12),(3053,6,6),(6410,6,7),(5827,6,8),(6230,6,9),(6174,6,10),(5420,6,11),(5549,6,12),(3233,7,7),(4816,7,8),(6311,7,9),(6241,7,10),(5885,7,11),(5655,7,12),(4432,8,8),(6978,8,9),(5096,8,10),(5294,8,11),(5387,8,12),(0x2b44b7,9,9),(5520,9,10),(6174,9,11),(5748,9,12),(0xba37c,9,20),(0x349f7,9,25),(0x4970e,9,45),(0x76999,9,55),(3030,10,10),(6104,10,11),(5654,10,12),(2562,11,11),(6282,11,12),(30218,11,43),(3276,12,12),(0x998fa,16,35),(18555,16,43),(9829,18,51),(24839,24,29),(0x42a67,24,34),(0xdde4c,24,56),(54899,29,29),(0x9ab7f,29,49),(90543,29,55),(0x6755b,29,57),(37880,31,49),(0x1205ed,34,39),(27650,34,43),(0x6ec9e,34,45),(0x1d782,34,47),(0x2b3df,34,48),(0xe50ab,34,50),(0x42ef2,34,51),(0xac0e2,34,53),(0x192356,34,54),(0x6848c,34,57),(34072,35,40),(0x133e8e,35,44),(0x37ccb,35,45),(0x41b499,35,52),(0xb7038,35,55),(0x1a2ce,35,56),(4530,39,40),(0x7bd2e,39,49),(0x3cfbc,39,56),(2581,40,43),(1138,40,55),(48896,43,45),(912,43,48),(52817,43,52),(12969,43,55),(15909,43,57),(0x266b3,48,49),(0x656da,48,51),(82772,49,49),(0x4dd27,49,55),(0x217730,51,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(732,![7,12,-14,0,-22,25,37,-2,20,11,1,-8,-40]),(187,![8,24,0,0,-15,4,7,6,-19,-40,4,36,-2]),(310,![16,-20,11,0,9,-40,-9,15,35,-28,16,2,-36]),(54995,![4,3,1,0,-4,-3,-2,2,-4,1,3,-3,3]),(20665,![0,2,-1,0,-3,1,2,1,2,1,3,0,-4]),(696,![1,-21,15,0,35,-13,-25,-9,-23,-13,-28,-3,40]),(655,![40,12,7,0,-35,0,13,12,1,-2,1,18,-23]),(307,![28,5,-27,0,32,-40,7,-19,19,-9,-3,3,-9]),(676,![9,7,-15,0,11,23,-2,-9,-34,-40,0,14,5]),(990,![8,5,-27,0,16,-13,-26,10,-26,29,18,-40,31]),(2116,![30,22,7,0,-37,-8,20,23,-40,-4,22,9,-11]),(248,![6,-18,39,0,-5,-40,-30,22,13,-17,5,-6,5]),(1847,![17,3,-11,0,12,-40,23,-9,20,26,1,5,-16])]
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
theorem conclusion : AffineWireTree.Solves t802 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N802

namespace W113Vega13.C08.N804
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t804
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t804.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x3677d,0x1000100111200,[.raw 2 0x1fdf57f 10 0x130020136020b020906]⟩,⟨2,79352,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1300209040136020b04]⟩,⟨2,88849,0x1000100121100,[.raw 2 0x1fdf75f 8 0x130020133020704]⟩,⟨2,0x2506b,0x1101021010011,[.raw 2 0x177ddf5 8 0x12f020b04013902]⟩,⟨2,8838,0x1101201010011,[.raw 2 0x177ddf5 27 0x143a1e3705351e340532052f052c101d02180813040e4617013902]⟩,⟨2,0x18f6f,0x1121001010011,[.raw 2 0x177ddf5 8 0x133020c04013902]⟩,⟨2,24547,0x1101201010001,[.raw 2 0x177ddfd 6 0x13402012702]⟩,⟨2,23884,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x12e020131020104]⟩,⟨2,19009,0x10110201100,[.raw 2 0x3dd7f5f 23 0x139020a3a0a330532052c282302190e130211020e3213]⟩,⟨2,54051,0x110110201110,[.raw 2 0x35d7f57 8 0x131020104012e02]⟩,⟨2,381,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013002]⟩,⟨2,4623,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,2562,0x1000210101110,[.raw 2 0x1ff7757 10 0x1370201390134013306]⟩,⟨2,73003,0x111201010001,[.raw 2 0x357ddfd 10 0x1390134013306013702]⟩,⟨2,0x2320d,0x110012000111,[.raw 2 0x35f7fd5 8 0x136020b04012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t804.length) := [(3740,0,0),(5768,0,1),(6388,0,2),(6055,0,3),(6217,0,4),(6172,0,5),(6877,0,6),(6562,0,7),(5831,0,8),(5767,0,9),(6503,0,10),(6576,0,11),(5219,0,12),(3243,1,1),(6480,1,2),(6065,1,3),(5585,1,4),(6406,1,5),(6669,1,6),(6354,1,7),(6189,1,8),(6959,1,9),(6529,1,10),(6204,1,11),(6177,1,12),(3691,2,2),(6591,2,3),(5176,2,4),(5969,2,5),(6603,2,6),(6886,2,7),(6245,2,8),(6068,2,9),(5927,2,10),(7374,2,11),(5988,2,12),(2299,3,3),(6309,3,4),(6728,3,5),(6384,3,6),(6099,3,7),(5296,3,8),(7387,3,9),(5876,3,10),(6313,3,11),(6641,3,12),(3610,4,4),(6600,4,5),(5790,4,6),(6198,4,7),(6560,4,8),(5588,4,9),(6060,4,10),(5893,4,11),(6869,4,12),(3198,5,5),(6130,5,6),(6143,5,7),(6836,5,8),(6574,5,9),(5759,5,10),(5426,5,11),(6153,5,12),(3380,6,6),(6689,6,7),(6069,6,8),(6826,6,9),(6164,6,10),(5779,6,11),(5434,6,12),(2840,7,7),(6255,7,8),(5920,7,9),(6175,7,10),(7030,7,11),(5480,7,12),(2965,8,8),(7248,8,9),(5492,8,10),(5689,8,11),(6896,8,12),(0x278530,9,9),(6494,9,10),(6127,9,11),(5559,9,12),(0x1848ac,9,44),(0xdf1ee,9,46),(0x541bd,9,48),(0xcae77,9,55),(3715,10,10),(5949,10,11),(6270,10,12),(3511,11,11),(6667,11,12),(0x19fa32,11,29),(0x1f64e2,11,35),(76021,11,43),(0x2fda74,11,55),(0x27f47e,11,57),(3582,12,12),(0x32cb0,13,58),(0xa7191,15,58),(0x70d48,16,35),(18338,16,43),(0x8905d,16,57),(0x28306,17,58),(0xabbd0,18,51),(0x567d5,18,57),(0x4cd00,19,58),(0x27f9c,20,58),(0xb1c60,24,34),(51666,24,48),(0x5d227,24,56),(95670,24,58),(12986,25,29),(31984,26,58),(19122,29,29),(15287,29,31),(5631,29,43),(0x3f697,29,49),(0x44ab9,34,35),(7478,34,38),(0x1c9384,34,44),(0x1c6d89,34,45),(0x89e6c,34,50),(0xfb64a,34,51),(0xc4631,34,53),(0x53ed0,34,54),(0x96678,34,56),(0xdd2ca,34,57),(33646,35,40),(0x102bd0,35,44),(0x19e421,35,52),(8539,36,43),(89784,36,57),(2613,40,43),(8035,40,54),(12153,43,45),(28134,43,52),(24647,43,55),(10544,43,56),(0x3c9ee,44,44),(0x3fe0b,44,54),(50394,45,58),(0xf6696,46,58),(0x2dc0b,48,57),(57431,48,58),(0x418df,49,55),(0x4854b,49,57),(0x73e34,50,56),(90619,50,58),(0x7bba8,51,52),(0x5f0b3,51,55),(0x85142,51,56),(0x2ddcc,51,58),(11502,52,54),(0x85155,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(371,![18,-4,19,-1,-4,18,28,1,16,-2,-40,13,-35]),(404,![35,2,-29,0,-19,3,11,40,-12,15,2,-34,-6]),(2691,![3,40,9,1,-38,8,1,13,-20,-18,15,36,1]),(433,![11,6,-8,40,3,-16,-6,1,22,-31,7,-5,-12]),(747,![2,-5,0,0,-3,28,38,-32,31,-21,-20,35,-40]),(0x277a3,![1,1,-3,0,-1,2,2,0,1,3,1,-4,-2]),(121,![5,10,-29,0,-7,18,22,-1,5,34,11,-40,-20]),(1219,![40,9,17,0,-30,-22,18,21,-26,-6,24,12,-30]),(19,![28,-8,-22,0,31,-10,-8,-5,1,-40,0,-26,-12])]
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
theorem conclusion : AffineWireTree.Solves t804 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N804

namespace W113Vega13.C08.N806
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t806
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t806.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1649e3fd,0x1000100111200,[.raw 2 0x1fdf57f 10 0x130020136020b020906]⟩,⟨2,0xb8f43d,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1300209040136020b04]⟩,⟨2,0x28cc5b3,0x1000100121100,[.raw 2 0x1fdf75f 8 0x130020133020704]⟩,⟨2,0xecc0a9,0x1101001210011,[.raw 2 0x177ddf5 10 0x12e020b020106013902]⟩,⟨2,0x3f0b906,0x1101001211011,[.raw 2 0x177dd75 12 0x12e020b0203020108013a02]⟩,⟨2,0xd5e375,0x1101201010001,[.raw 2 0x177ddfd 6 0x13402012702]⟩,⟨2,0x25a5f21,0x1101201011001,[.raw 2 0x177dd7d 10 0x134020304013a020104]⟩,⟨2,0x4886185,0x10110200100,[.raw 2 0x3dd7fdf 12 0x13a02012e020b0203020108]⟩,⟨2,0x2a6eec8,0x10110200110,[.raw 2 0x3dd7fd7 12 0x13a020104012e020b020306]⟩,⟨2,0xe59a5d,0x1101021010011,[.raw 2 0x177ddf5 8 0x12f020b04013902]⟩,⟨2,0x940b63,0x10210101100,[.raw 2 0x3df775f 8 0x139020134020104]⟩,⟨2,0x2324cbe,0x1001010120011,[.raw 2 0x1f777f5 10 0x12f0222040135020304]⟩,⟨2,0x37e53f,0x111201010001,[.raw 2 0x357ddfd 10 0x1390134013306013702]⟩,⟨2,0x50a763b,0x121001010011,[.raw 2 0x377ddf5 8 0x133020139020c04]⟩,⟨2,0xd0c172,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013002]⟩,⟨2,0x284ae91,0x2010010001111,[.raw 2 0x3df7f55 12 0x12c020304013b0133012d06]⟩,⟨2,0x68a6188,0x110012000111,[.raw 2 0x35f7fd5 8 0x136020b04012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t806.length) := [(77391,0,0),(0x263d2,0,1),(0x2600a,0,2),(0x26289,0,3),(0x265db,0,4),(0x2673d,0,5),(0x261de,0,6),(0x2606a,0,7),(0x26532,0,8),(0x26404,0,9),(0x26327,0,10),(0x25d2f,0,11),(0x2616b,0,12),(78327,1,1),(0x2609b,1,2),(0x26290,1,3),(0x263f1,1,4),(0x261e5,1,5),(0x25f3a,1,6),(0x26377,1,7),(0x26227,1,8),(0x26420,1,9),(0x26633,1,10),(0x25c5b,1,11),(0x2628c,1,12),(78646,2,2),(0x26280,2,3),(0x2603f,2,4),(0x26306,2,5),(0x26248,2,6),(0x26328,2,7),(0x261ad,2,8),(0x25e31,2,9),(0x2668e,2,10),(0x2637e,2,11),(0x2616a,2,12),(78170,3,3),(0x26274,3,4),(0x262c4,3,5),(0x262b5,3,6),(0x262cd,3,7),(0x262c0,3,8),(0x262c0,3,9),(0x262c5,3,10),(0x262cb,3,11),(0x262db,3,12),(0x2afc774e,3,19),(0xded9e25,3,25),(0x31900c7,3,26),(0x4a47c518,3,32),(0x97f61301,3,34),(0x7137671,3,41),(0x7c2bf64,3,43),(0x46b27af5,3,48),(0x86756006,3,50),(0xf659d259,3,51),(0xf69f74b,3,53),(77963,4,4),(0x2674d,4,5),(0x26a40,4,6),(0x260ed,4,7),(0x26253,4,8),(0x269a3,4,9),(0x25a24,4,10),(0x264ce,4,11),(0x261fc,4,12),(76730,5,5),(0x25d65,5,6),(0x26364,5,7),(0x26096,5,8),(0x2617e,5,9),(0x26494,5,10),(0x263ff,5,11),(0x26788,5,12),(76390,6,6),(0x26482,6,7),(0x265a3,6,8),(0x25af3,6,9),(0x265e3,6,10),(0x25e29,6,11),(0x2668f,6,12),(78136,7,7),(0x263a1,7,8),(0x261b3,7,9),(0x263de,7,10),(0x264e4,7,11),(0x26196,7,12),(76722,8,8),(0x268af,8,9),(0x26756,8,10),(0x25c11,8,11),(0x265c2,8,12),(77886,9,9),(0x2604b,9,10),(0x2613d,9,11),(0x26394,9,12),(0x4ca2a4d9,9,29),(78376,10,10),(0x268c0,10,11),(0x25bd9,10,12),(76619,11,11),(0x26823,11,12),(0xc6465e2,11,29),(0xd3227c8,11,54),(0x2f0127b6,11,55),(78196,12,12),(0x2dca2c,13,43),(0x3046d9,16,43),(0x59cae40,17,34),(0x119141a9,20,35),(0x10f56e13,24,34),(0x10908507,24,56),(0x41fc488,27,29),(0x1216ba08,29,29),(0x2ea04e9,29,30),(0x6d15f2fb,29,35),(0x22037ae,29,43),(0x1371e5a,29,55),(0x31a79706,29,59),(0x1900d50c,34,35),(0x2d6f454,34,45),(0x3b93f452,34,47),(0x78a1c2f3,34,50),(0x557ab818,34,54),(0x1991b1f,35,40),(0x6aaa4b48,35,44),(0x6152e1a3,35,45),(0x11ddd51a,35,47),(0x3f01db84,35,52),(0x1002f2da5,35,59),(0xa802ef,37,43),(0x4e0a7,40,43),(0x78163a,43,44),(0x3c4c1f3,43,45),(0x1340c7e,43,56),(0x1e47f68,43,59),(0x13c7bb5f,44,51),(0x66aa0c9,47,51),(0x923d758,47,56),(0x1ebb1bb5,48,59),(0x1f1f0fb9,50,56),(0x1a5ad12,51,51),(0x36542302,51,55),(0x9cc3c5c7,51,56),(0x3e59cb24,54,59),(0x1367f39e,55,56),(0x1b3416d,57,58),(0x5842324,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1442e1,![4,-7,11,0,-1,0,-14,-6,1,-40,12,36,-12]),(0x2af7d5,![3,-16,-8,0,32,-3,-4,-10,-2,-2,-40,17,32]),(0x7de30,![38,5,-4,0,-36,16,40,11,3,23,-40,23,-9]),(0xaadf01e,![3,2,0,0,-2,-2,-1,4,-3,-1,2,-1,0]),(0x303853b,![0,2,1,0,0,-1,-2,0,-1,4,-1,0,3]),(0x491a5,![8,-5,10,0,0,-40,-7,2,25,-6,0,31,2]),(0x14df9ce,![4,0,4,0,-4,-3,-3,2,-3,0,3,2,0]),(0x1138ccb,![1,2,-2,0,-3,1,3,1,-1,4,-2,1,2]),(0x7c0ff,![16,-24,-3,0,11,-25,-11,9,-37,3,18,-40,28]),(0x1926f8,![30,40,4,0,-34,-14,26,14,-33,18,-4,22,13]),(0x4fdb2,![10,39,-30,0,25,4,-11,-15,11,40,-6,-26,-6]),(10578,![31,7,-2,0,29,-40,-29,-3,16,-24,-24,33,16]),(0x346ae,![28,-1,-31,0,7,7,11,9,7,29,-40,-14,11]),(0x3324d,![26,-1,6,0,1,-24,-40,26,-27,5,15,-24,15]),(0x4f9c6a,![1,-4,-1,0,-3,1,1,2,1,2,3,-1,-4]),(0x1071df,![12,17,7,0,-13,-18,38,-6,-40,25,10,22,2]),(0x41f6916,![1,0,0,0,0,-4,0,0,3,0,1,0,-1])]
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
theorem conclusion : AffineWireTree.Solves t806 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N806

namespace W113Vega13.C08.N807
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t807
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t807.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x4033e,0x1000100111200,[.raw 2 0x1fdf57f 10 0x130020136020b020906]⟩,⟨2,5297,0x1100100111200,[.raw 2 0x17df57f 10 0x130020b040136020904]⟩,⟨2,10665,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1300209040136020b04]⟩,⟨2,64578,0x1000100121100,[.raw 2 0x1fdf75f 8 0x130020133020704]⟩,⟨2,19903,0x1101201010001,[.raw 2 0x177ddfd 6 0x13402012702]⟩,⟨2,109,0x1001001211011,[.raw 2 0x1f7dd75 12 0x12e0203020106013a020b04]⟩,⟨2,3693,0x1001102111000,[.raw 2 0x1f5f57f 8 0x12d020136020b04]⟩,⟨2,19886,0x20110100100,[.raw 2 0x3fd77df 10 0x13a020133020c020306]⟩,⟨2,33724,0x20110101100,[.raw 2 0x3fd775f 8 0x139020133020c04]⟩,⟨2,6858,0x10210101100,[.raw 2 0x3df775f 8 0x139020134020104]⟩,⟨2,76836,0x10110201100,[.raw 2 0x3dd7f5f 10 0x13902012e020b020106]⟩,⟨2,1358,0x110110201100,[.raw 2 0x35d7f5f 8 0x13102012e020104]⟩,⟨2,19328,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04012e02]⟩,⟨2,94807,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x12e020127020b04]⟩,⟨2,86500,0x11101020001,[.raw 2 0x3d5dffd 12 0x13b013a0134060132020104]⟩,⟨2,26103,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013002]⟩,⟨2,60084,0x1101021010011,[.raw 2 0x177ddf5 8 0x12f020b04013902]⟩,⟨2,6714,0x1000210101110,[.raw 2 0x1ff7757 10 0x1370201390134013306]⟩,⟨2,40974,0x1121001010011,[.raw 2 0x177ddf5 8 0x133020c04013902]⟩,⟨2,80134,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,79474,0x110012000111,[.raw 2 0x35f7fd5 8 0x136020b04012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t807.length) := [(2788,0,0),(5172,0,1),(4827,0,2),(5149,0,3),(4812,0,4),(5311,0,5),(6111,0,6),(5391,0,7),(5169,0,8),(5705,0,9),(4862,0,10),(5589,0,11),(4862,0,12),(3104,1,1),(5475,1,2),(5164,1,3),(4634,1,4),(5027,1,5),(4269,1,6),(6127,1,7),(4341,1,8),(4023,1,9),(6164,1,10),(4877,1,11),(5792,1,12),(2775,2,2),(5187,2,3),(5521,2,4),(4428,2,5),(3772,2,6),(5494,2,7),(4924,2,8),(4670,2,9),(5895,2,10),(5408,2,11),(6149,2,12),(2616,3,3),(0x196219,3,4),(5226,3,5),(5223,3,6),(5221,3,7),(5223,3,8),(5220,3,9),(5195,3,10),(5226,3,11),(5216,3,12),(0x5688b,3,16),(84722,3,19),(0x90a3e,3,24),(0x43ac9,3,26),(72244,3,33),(38293,3,43),(93406,3,48),(0xc0f8e,3,50),(0x2e40c1,3,51),(0x173877,3,53),(0x2114d2,3,55),(2969,4,4),(5181,4,5),(5210,4,6),(4209,4,7),(5840,4,8),(5723,4,9),(4682,4,10),(4879,4,11),(5220,4,12),(2871,5,5),(5230,5,6),(5757,5,7),(4492,5,8),(5246,5,9),(5613,5,10),(3965,5,11),(5062,5,12),(2792,6,6),(6322,6,7),(4365,6,8),(4649,6,9),(5587,6,10),(5280,6,11),(4986,6,12),(2630,7,7),(5213,7,8),(5310,7,9),(4633,7,10),(5758,7,11),(4807,7,12),(3067,8,8),(4463,8,9),(5829,8,10),(5641,8,11),(4663,8,12),(2605,9,9),(5657,9,10),(4166,9,11),(5371,9,12),(0x1ed7d,9,35),(71693,9,47),(0x103b2c,9,55),(0x1a39eb,9,56),(2403,10,10),(5507,10,11),(4734,10,12),(0x252a16,11,11),(5159,11,12),(0x3c020,11,29),(0xf2a78,11,35),(0x5c2d0,11,55),(0x6629a,11,56),(3188,12,12),(113,14,35),(0x2cfcb,14,59),(12937,16,43),(24303,17,35),(1797,18,43),(0x54b6f,18,59),(8278,22,59),(91407,24,35),(61895,25,59),(22455,29,29),(15536,29,43),(49747,31,34),(0xc6a54,34,47),(0x16a87d,34,50),(17224,34,54),(0x13a0f1,34,57),(0x79837,35,47),(98595,35,50),(0x2b7461,35,52),(0x210076,35,55),(16927,37,43),(40636,40,59),(19176,43,44),(57829,43,45),(4306,43,52),(30400,43,56),(0x271fc,44,44),(0x287c0,44,50),(0x1bdd9,44,59),(0x69ad5,45,55),(0x1892d,48,50),(0x6ef94,49,55),(0x97237,50,56),(0xa31f2,51,55),(0x37ac3,51,56),(36143,52,59),(51868,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(205,![12,5,20,0,-19,17,40,-21,13,0,-28,5,-22]),(0x23fc8,![1,1,1,0,-3,-1,1,1,-2,4,0,1,2]),(0x647d7,![0,0,1,0,-3,0,0,1,-1,-1,4,-1,-2]),(523,![5,8,-13,0,-13,17,40,9,0,-6,-18,3,-13]),(0x21f8c,![3,2,0,0,-1,-2,-1,4,-4,0,0,-1,2]),(53820,![0,4,1,0,-4,2,-2,1,1,0,4,2,-4]),(177,![9,1,1,0,2,3,-4,-6,-8,4,-8,40,8]),(369,![26,-36,-12,0,13,-19,-39,19,-25,-40,35,-15,6]),(633,![40,0,-18,0,-37,16,31,26,-34,11,2,9,-17]),(627,![8,-15,4,0,15,-7,4,-8,-29,15,-24,13,40]),(757,![17,-36,-9,0,10,-19,14,-9,30,-4,-9,40,-22]),(484,![1,-29,-21,0,19,20,7,-13,1,24,-6,-40,-15])]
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
theorem conclusion : AffineWireTree.Solves t807 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N807

namespace W113Vega13.C08.N809
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t809
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t809.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x2746e5b1277468dc0b0,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0xf24d5a37499920698,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x35deac36d2af4aeb276,0x1000100121100,[.raw 2 0x1fdf75f 31 0x1300204f13504f1331a2b0126028e1e0a1d0a1c02841b141a02980d0aad15]⟩,⟨2,0xe2922283e884ac2a14,0x2101101111000,[.raw 2 0x375d57f 8 0x12d020b04012c02]⟩,⟨2,0x11fb5b32d619bcb9220,0x1020010000111,[.raw 2 0x1ff7fd5 21 0x12c020535053405250220041d021c02110a030f11]⟩,⟨2,0x5de6524f58219e39d2,0x1001001210001,[.raw 2 0x1f7ddfd 21 0x12e020a340531021f021d0218021302100a0b0f11]⟩,⟨2,0x14b2781d9ea0b1bb5f6,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0x3c2ff8d94984a4a7e8,0x1001010121100,[.raw 2 0x1f7775f 26 0x19635019634062b01260a1a3c183c113c0e02c5110133022404]⟩,⟨2,0x638b5747848d9c6586,0x1101101210001,[.raw 2 0x175ddfd 19 0x32b022a01261925141314120a117d0f013402]⟩,⟨2,0x4e5295a52e05da910c,0x121101111000,[.raw 2 0x375d57f 21 0x535053405250220041d021c02110a030f11012c02]⟩,⟨2,0x168950c5684988727a,0x1100010121100,[.raw 2 0x17f775f 23 0x132021934322d192c012b021f181d081b021802153713]⟩,⟨2,0x213a4b6cfc99648846,0x1001020111000,[.raw 2 0x1f7f57f 36 0x135021932192f192c0f2b032a0129012605bc241421141f01961e01a01b01820e06b91b]⟩,⟨2,0xeaeb19115e9df041e4,0x1001010121000,[.raw 2 0x1f7777f 23 0x13502053205300a2c04210420041d041b021902131413]⟩,⟨2,0x6dd0a40f4dca917a44,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,0xd0c74db48d684e76dc,0x110110201100,[.raw 2 0x35d7f5f 8 0x13102012e020104]⟩,⟨2,0x5b173847fc2cdfa14,0x110101020111,[.raw 2 0x35ddfd5 23 0x53205300a2c04210420041d041b021902131413013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t809.length) := [(0x4733b508263a661648c,1,17),(0xc2ab0d172ef7756f0bc,3,13),(0xd1884ec22cd45db5e4,3,41),(0x10cdc9db4424caad712,3,43),(0x832d821821085cacfa,9,42),(0xa25ac24865c3715dca8,11,16),(0x55d0890b57422d0eb60,11,31),(0x3fbe44d719096ba350,13,53),(0x41b756df41539a7cac,14,19),(0x3d5d5ffd941118a5130,14,44),(0x3628da83cc67e9411f6,14,53),(0xb65a292474c1754150,16,31),(0x3ae7ae52537b4ca7ea,16,43),(0x372ac7e271118ae74,16,44),(0x372ac7e271118ae74,16,52),(0xa5f24cf6f11ae15090,17,17),(0x968a26aa3cee5f540c,17,19),(0xba3cd6224f57886af8,17,24),(0x58705c8845e4e3e69a4,17,48),(0x11bdc74e6abe08b35cc,18,18),(0xcdb7323b11f285fec0,18,25),(0x2017a58c232d8438214,18,31),(0x2e197417a8e473760a,18,43),(0x6a7f1d216cc5cbe580,19,19),(0x405965df9631cc92f4,19,25),(0x268c73d043b9e8b252a,19,47),(0x14da37df7f3455a3048,20,29),(0x55d392bce3650afd89c,20,48),(0xc39c7d6d365b523baea,20,52),(0xd6817b2b2a0e568326,21,53),(0x369b0d99518494b7880,22,36),(0x4d05c94a56965be093a,22,44),(0x184cc4bfef3ee427bf4,22,53),(0x571ac5d75ce605828,23,29),(0x14deafbfd5214be8716,24,48),(0x603db9b6ff8d663f9ba,24,52),(0x122463a019495eea60a,25,46),(0x411b14729d25ae93482,25,53),(0x329ddc95d06a9d5bf52,26,45),(0x137b595d02858453efc,26,53),(0xe5759fc15fc053f390,27,29),(0x53c9f0446ef28908cb8,27,37),(0xa3760bb217025c44280,27,45),(0x9827e2868a5243c780,29,29),(0x10e8e7d1ff2387d72a0,29,31),(0xd0fcc94d915cee66aa,29,39),(0x80eaaeb1d09c9e800,29,40),(0x3b8158f64796c1da46,29,41),(0x23d2cf86fee983235c,29,42),(0x73ae7bfcbcef7d596c,29,43),(0x5ad25e2c3ee57a3043e,29,52),(0xe813531a774afc283c,30,31),(0x3bee7c01807ad0cbd4,31,31),(0x2de32acce45ae3d1a8,31,32),(0x1b731e4978ac128c,31,40),(0x2597859492eb1c27fee,31,51),(0x21b5e25cc858d754cae,31,52),(0x45465e5cab6739becfc,31,53),(0x1e97ab7875eb71b0e44,33,52),(0x39247e08ffbe6bf588,34,40),(0x54ab5badb12e7637f0,36,43),(0x3f69ee38427587f98d,37,43),(0x22b34987909791514,40,43),(0x252d3ec05aa38811d0,40,52),(0x76824193705d8299f7,40,53),(0x85e8b82db57870b3bd,41,52),(0x88c9bc924892d42ddb,41,53),(0x120b61d3804b6312df,42,46),(0x432ddffaaf4de02ecb,43,44),(0x3b0c794c333e96eb9a,43,45),(0x341c2ec5c8667a8a41,43,52),(0x18e96a4d40e01363e5,43,53),(0x848d08ea8e0b8c2ecae,44,44),(0x102c30560a8adc3e13c,47,51),(0x3cdfe2224a0ce7c5b2,48,48),(0x5a1fca92bf3e9cddf10,48,52)]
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
theorem conclusion : AffineWireTree.Solves t809 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N809

namespace W113Vega13.C08.N813
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t813
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t813.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x53f7b1c,0x2001101111000,[.raw 2 0x3f5d57f 8 0x12d02012c020b04]⟩,⟨2,0x6299a9e,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x67c52fd,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0xebf1409,0x1000100121100,[.raw 2 0x1fdf75f 10 0x1300201330131012f06]⟩,⟨2,0x50fb420,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0x6a57011,0x1000110121100,[.raw 2 0x1fd775f 38 0x1e137643402c53203c23001e12f092b042606d2245a1f321e02b6185a17320f0c8e1b013302]⟩,⟨2,0x2f0c889,0x110110201110,[.raw 2 0x35d7f57 21 0xa340531021f021d0218021302100a0b0f11012e02]⟩,⟨2,0xfcf549,0x1001001210011,[.raw 2 0x1f7ddf5 8 0x12e020104013102]⟩,⟨2,0x411c4e8,0x1101101210001,[.raw 2 0x175ddfd 19 0x32b022a012919250a13141214117d0f013402]⟩,⟨2,0xcb71ee,0x1020110101100,[.raw 2 0x1fd775f 10 0x1360131013006013302]⟩,⟨2,0x7a0f56,0x111011020011,[.raw 2 0x3575ff5 10 0x1330131012f06013002]⟩,⟨2,0x25218db,0x111011021011,[.raw 2 0x3575f75 12 0x1330131012f020308013802]⟩,⟨2,0x670de9,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,0x2b29c44,0x110110201100,[.raw 2 0x35d7f5f 8 0x13102012e020104]⟩,⟨2,0x90620a,0x11101020011,[.raw 2 0x3d5dff5 25 0x538143614340a30192d012b0221101d081b02142d15013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t813.length) := [(0xaeff1,0,0),(0x15dfbc,0,1),(0x15e7d3,0,2),(0x15e2ca,0,3),(0x15e2e4,0,4),(0x15ddcd,0,5),(0x15e1a0,0,6),(0x15e1fe,0,7),(0x15e42e,0,8),(0x15e0eb,0,9),(0x15dde0,0,10),(0x15db52,0,11),(0x15e914,0,12),(0xaf20e,1,1),(0x15e407,1,2),(0x15e0ec,1,3),(0x15e070,1,4),(0x15e011,1,5),(0x15e554,1,6),(0x15e064,1,7),(0x15e276,1,8),(0x15e303,1,9),(0x15e08e,1,10),(0x15e1de,1,11),(0x15e4c8,1,12),(0x2a5b4c,1,40),(0xaee21,2,2),(0x15e1a1,2,3),(0x15df92,2,4),(0x15e33e,2,5),(0x15d8c1,2,6),(0x15e162,2,7),(0x15dea3,2,8),(0x15e35b,2,9),(0x15eedb,2,10),(0x15e672,2,11),(0x15d848,2,12),(0xaf0f7,3,3),(0x15e212,3,4),(0x15e209,3,5),(0x15e06e,3,6),(0x15e1ad,3,7),(0x15e1b4,3,8),(0x15e0f5,3,9),(0x15e2eb,3,10),(0x259f5fdb,3,11),(0x15e0f2,3,12),(0x21e368ab,3,17),(0x3adad33,3,25),(0xe89f890,3,27),(0x271eafd2,3,29),(0x5ee963e,3,30),(0xf9a3815,3,34),(0x693bc240,3,35),(0x587e3c41,3,49),(0x6116dff2,3,50),(0x6c774a97,3,52),(0x56327e81,3,56),(0xaf1c0,4,4),(0x15e3c9,4,5),(0x15e1de,4,6),(0x15e270,4,7),(0x15e196,4,8),(0x15e26f,4,9),(0x15e0ae,4,10),(0x15de75,4,11),(0x15e06f,4,12),(0xaf23d,5,5),(0x15eac6,5,6),(0x15e4d9,5,7),(0x15df9a,5,8),(0x15e30c,5,9),(0x15d609,5,10),(0x15e4ab,5,11),(0x15e7fa,5,12),(0xaf59e,6,6),(0x15e10d,6,7),(0x15df08,6,8),(0x15e5fb,6,9),(0x15dcde,6,10),(0x15e555,6,11),(0x15de8c,6,12),(0xaef21,7,7),(0x15e52f,7,8),(0x15dd81,7,9),(0x15e1e2,7,10),(0x15e0cb,7,11),(0x15dede,7,12),(0xaf2e9,8,8),(0x15ded3,8,9),(0x15e8ec,8,10),(0x15e3ab,8,11),(0x15d78c,8,12),(0xaf01b,9,9),(0x15ddd1,9,10),(0x15e70e,9,11),(0x15e6e8,9,12),(0x18988990,9,16),(0x6637632,9,18),(0x1e062cc98,9,36),(0x3067644c,9,47),(0xaf206,10,10),(0x15dcac,10,11),(0x15e8c2,10,12),(0xaf0c8,11,11),(0x15e895,11,12),(0x26228058,11,29),(0xed63a7b2,11,36),(0xc96c2a43,11,44),(0x1dd699be,11,48),(0x4030879b,11,52),(0x17152a6f,11,53),(0xaef77,12,12),(0x1b7ca9d,16,43),(0x3000b2e4,16,52),(0x60828c3,17,24),(0x262a67a7,17,34),(0x14d904b,18,43),(0x455c0e1,18,47),(0x1070f34,24,31),(0x193836df,24,46),(0x6572036,24,48),(0x4bd16bc5,24,52),(0x121ad735,27,45),(0x10d1941,29,29),(0x2804577,29,31),(0x22495c,29,43),(0x22e86111,29,52),(0x3b68f3,31,38),(0x28e995,31,40),(0x25e66737,31,45),(0x2384e95,31,54),(0x1e5a758,34,46),(0x7186af1,34,50),(0x59bd5411,34,51),(0x43bd4d3,36,43),(0x86b803c7,36,52),(0x181d5a,40,52),(0x71209d,43,45),(0x4675393,43,54),(0x9beea53,44,44),(0x1b645707,44,49),(0x291902c,44,50),(0x6062ddf5,44,52),(0x12346824,44,54),(0x38b32826,45,47),(0xe76a1ff,46,47),(0x76fb722,47,54),(0x5264dad5,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(99550,![12,7,-30,0,7,40,-10,-31,-6,2,5,7,-20]),(0x112052,![2,-9,-7,0,-5,22,-7,19,-40,38,-13,-12,34]),(0xb56fd,![10,-12,-6,-9,5,6,-2,-15,14,-40,11,19,-28]),(0x11765e,![10,-29,9,6,33,5,-24,-8,1,-19,-26,-40,14]),(0x14d911,![4,-14,7,17,-5,9,-6,-3,-7,-7,-14,40,32]),(0x21c5cb,![0,1,3,0,-1,-3,-4,-2,0,1,3,1,3]),(63605,![0,6,31,0,-10,-27,-40,-24,-3,9,32,6,27]),(0x132135,![40,18,-40,0,0,-22,-12,40,-38,10,40,26,-23]),(0x2e44c53,![0,1,-2,0,0,1,1,-1,-1,4,0,-4,1]),(0x5f974,![3,14,-17,0,-2,6,9,-14,-13,40,2,-36,13]),(0x14ea02,![9,4,-38,0,23,8,15,-2,17,3,-5,-9,-40]),(0x337a0,![20,-11,3,0,2,-40,-26,27,16,-26,31,-14,-13]),(0x1e89bb,![31,26,-27,0,6,-25,11,5,-40,17,9,2,20]),(0x8502e,![7,-30,-2,0,37,-1,-11,17,-3,5,-40,-36,29]),(0x87abf,![4,2,27,8,-10,-37,-36,18,-1,-1,40,-9,-7]),(0x25139,![11,13,-36,-6,-17,23,-2,1,-13,27,34,8,-40]),(0xe54fa,![11,16,-3,2,8,-22,14,-18,7,-35,8,40,-17])]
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
theorem conclusion : AffineWireTree.Solves t813 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N813

namespace W113Vega13.C08.N814
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t814
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t814.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x290e7c151c5fee166a,0x2111011000011,[.raw 2 0x3575ff5 8 0x136020b04013002]⟩,⟨2,0x919c88dd3e8aa958d2,0x1000100121100,[.raw 2 0x1fdf75f 23 0x13002193819341932012b0126141d0a1b0a190a0d4b13]⟩,⟨2,0x1970e3b91919c9920a,0x2000100111100,[.raw 2 0x3fdf55f 8 0x130020136020b04]⟩,⟨2,0xa1fd6ca3a756d42486,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x1664496a5886511392,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x5457804f8768fcb0c,0x111011020011,[.raw 2 0x3575ff5 23 0x193819341932012b0126141d0a1b0a190a0d4b13013002]⟩,⟨2,0x2f1fee7496a7b6014,0x2001101111000,[.raw 2 0x3f5d57f 8 0x12d02012c020b04]⟩,⟨2,0x25e3d4a10e8d5b0f6e,0x1020010000111,[.raw 2 0x1ff7fd5 10 0x12c0201330131012d06]⟩,⟨2,0x5cbfc54b47d6b517b8,0x111011002011,[.raw 2 0x3575ff5 6 0x13802013002]⟩,⟨2,0x5ad459b134e9871ff6,0x1000110121100,[.raw 2 0x1fd775f 38 0x1e137643402c53203c23001e12f092b042606d2245a1f321e02b6185a17320f0c8e1b013302]⟩,⟨2,0x310c0a32d5c35b943e,0x1001001210001,[.raw 2 0x1f7ddfd 21 0x12e020a340531021f021d0218021302100a0b0f11]⟩,⟨2,0x10fc0378be3e870598,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0x521bb085889d1248d6,0x1101101210001,[.raw 2 0x175ddfd 19 0x32b022a012919250a13141214117d0f013402]⟩,⟨2,0x3102245f95f80c8f08,0x110110201100,[.raw 2 0x35d7f5f 8 0x13102012e020104]⟩,⟨2,0x1f1beb5780d71013ee,0x1001001210011,[.raw 2 0x1f7ddf5 8 0x12e020104013102]⟩,⟨2,0x38ccc002ba43e4f8c0,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,0x38b55d81023c0584e,0x1020110101100,[.raw 2 0x1fd775f 10 0x1360131013006013302]⟩,⟨2,0xd7e0f376c2d5a913a,0x121101111000,[.raw 2 0x375d57f 10 0x1330131012d06012c02]⟩,⟨2,0x8c711a2d9bea14a6e,0x1100010121100,[.raw 2 0x17f775f 27 0x1320232362d342d30322d022b052702212a1d121b021802156917]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t814.length) := [(0x7d22eeb3fc165b985c,9,25),(0x1949d8e4ae359617c4c,9,31),(0x35e0a0d57efded87f54,11,16),(0x9b5eab0f968390f078,13,44),(0x141d686e6014d5102,13,52),(0x22a06ce7cc1c5edf4d6,13,56),(0xa556b3e42ac38403dc,15,52),(0x15ef2d7ffff106ddd2,16,43),(0xe48074e749298bff4a,16,44),(0x14bb56d6c22df1364,16,50),(0x18144d068ef7f35fe5c,16,52),(0x2cd576294e410284cc,17,19),(0x28f5bdb2a0cd62a484,17,31),(0xaa38b0cf599c0a87b0,17,36),(0x5aa4f72ce1575ba70,18,18),(0x5d7491046f21981596,18,46),(0xfd73c57da01827df04,18,56),(0x1afaa4c651202d9134,19,19),(0x43685f5a20fd87113e,19,46),(0x4e216c3e11cf2e1bca,19,56),(0x10fc5aeee87cb2cc1a,20,44),(0xa355c8af96294341a4,20,52),(0x223eb6d032b153f3f6,21,56),(0x50b40a5bb03727fee8,24,24),(0x1b2efcdacf69bf324a,24,44),(0xc2f8122a006bc76a24,24,45),(0x266e107b6ec14bf933a,24,52),(0x5fd6efaf9f8b8f117c,24,54),(0x12880d6be47f1ad2e6,25,45),(0x5153354904e1f9fd7c,25,46),(0xb52de89fd4f4720c1a,25,56),(0x96084c473999de5b98,26,45),(0xabba520c5bf0a0b37c,26,47),(0x8016142fb2c98d9c4,27,27),(0x2b7dcfdcabb1543ff8,27,29),(0x3f9c7a7dd0e308ef0,27,42),(0x248b9e2677c7dccf54a,27,45),(0x592f712bcc561ccc68,29,29),(0x3c7350c176546dac1a8,29,36),(0x955c2b25028fbdaee,29,43),(0x4d475a90f2bdec7824,29,47),(0x30b770f94cb35d85e76,29,52),(0x1a2b1eb1d4b827291c,31,45),(0x892b417c8c51a7bf34,31,52),(0x138b2cbce456da9aa4,31,56),(0x1195a8072459981c4,32,36),(0xca6269a81b41d60dda,33,56),(0xf1b7ebdfd07db03a6,34,43),(0x3595df566f428353fa8,34,47),(0x6fce7a7a19feb93a20,34,54),(0x1ab4461ba02a91133c,36,38),(0x2309b9f38211241530,36,43),(0x1e6a84df5937eac5fcc,36,51),(0x8f1a148725b5a887,37,43),(0x18961b6175a0377733,38,44),(0x18876a21631b8cae,38,52),(0x344957368b6345b71e9,39,52),(0x2d5586cf175266794,40,43),(0x2775cbae3a9887a52,40,44),(0xc9d5b470bcaa9f6ad,40,52),(0x60c8e8b9d5ffbf416,40,56),(0x12d885665b695e11a5,42,56),(0x15645f831cbd54d8b5,43,54),(0xea774abc202b68384,43,56),(0x353b0393bfa25a88185,44,44),(0x192baa852cfa71a381,44,52),(0x2a9e5955afea1a9d329,46,47),(0x34d671289a3bb7592e,47,51),(0x373141d362e8d96fab1,48,50),(0x19387717a3c3a3768c8,49,49),(0x52d0baeecf3ae1d3244,52,54),(0x124feaaffc8495da14d,54,56),(0x6dc2b2c65438f8e92d,56,56)]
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
theorem conclusion : AffineWireTree.Solves t814 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N814

namespace W113Vega13.C08.N815
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t815
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t815.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x14ce78823e7272163c8f7bc4,0x2000100111100,[.raw 2 0x3fdf55f 8 0x130020136020b04]⟩,⟨2,0x1810b4a36c75ef4362c9f94e,0x1000100111200,[.raw 2 0x1fdf57f 19 0x1300205370a3405330532052e061b040e140f]⟩,⟨2,0xb631a21cd6243d5b1383b38,0x1100100121100,[.raw 2 0x17df75f 25 0x130020b04193732366434322f032b03261e1d0a1b0a197d13]⟩,⟨2,0xbc0a8eed04e3839b3f48f6,0x1020010000111,[.raw 2 0x1ff7fd5 10 0x12c0201330131012d06]⟩,⟨2,0xeed319df630c97b4489a9f6,0x1010010000112,[.raw 2 0x1df7fd7 25 0x12c024b3732341931012b012a0a1c0a190a130a120a116415]⟩,⟨2,0x1614c8184cd834c2df52d936,0x1110010000112,[.raw 2 0x15f7fd7 12 0x12c020b040137012e012706]⟩,⟨2,0x728cc5ddde38cc2f9b2331a,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x1f065c409266825fb3f6d38,0x1020110101100,[.raw 2 0x1fd775f 10 0x1360131013006013302]⟩,⟨2,0x3f40094f28d6267a27ccaf8,0x120100111100,[.raw 2 0x37df55f 10 0x1330131013006013602]⟩,⟨2,0x21ae2f871dab94b86b955062,0x121001010011,[.raw 2 0x377ddf5 10 0x1330201360131013006]⟩,⟨2,0x602e600bab35cf40dcd004e,0x110100121100,[.raw 2 0x35df75f 10 0x1330131013006012f02]⟩,⟨2,0xced5abdec245d4fdf0ff01e,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,0x1e6537cbe39c78490800750,0x110110201110,[.raw 2 0x35d7f57 30 0x32377d3419323731012b0c1e161d141b021a0a181413341001d219012e02]⟩,⟨2,0xf51e858563e0dd1dfdb642a,0x1000110121100,[.raw 2 0x1fd775f 37 0x643402c53203c23001e12f01e12c092b042606d224018c1e02b6185a17320f0c8e19013302]⟩,⟨2,0xe1f8596322e1acadd6ca68a,0x1001001210001,[.raw 2 0x1f7ddfd 30 0x12e0232377d3419323731012b0c1e161d141b021a0a181413341001d219]⟩,⟨2,0x11f8140faa130a71013458fc,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x12f02013102]⟩,⟨2,0x1e75da91127cf99774f9918,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0x5d81146a4ed0735bde37e72,0x10010001112,[.raw 2 0x3df7f57 23 0x1370134012c06032b022a01261925141314120a117d0f]⟩,⟨2,0x1117b7119fedeed9abebe2de,0x10010002111,[.raw 2 0x3df7fd5 12 0x1370134012c06012d020b04]⟩,⟨2,0x49618ae862fcf2770aa5ebe,0x121101111000,[.raw 2 0x375d57f 10 0x1330131012d06012c02]⟩,⟨2,0x17ee8604125e8152ce6f9de,0x1101101012001,[.raw 2 0x175ddfd 8 0x137020c04013402]⟩,⟨2,0xf4e14f2d030612b616756b2,0x20010101110,[.raw 2 0x3ff7757 14 0x13402013701330130012c01250a]⟩,⟨2,0xa957f070becc40ec14a21a0,0x20010001111,[.raw 2 0x3ff7f55 14 0x1370134012c0601330130012506]⟩,⟨2,0xb1ae161af615b515e0b60f6,0x1001011020011,[.raw 2 0x1f75ff5 10 0x12f0201330131013006]⟩,⟨2,0xe5c844f502bd8459d89718,0x1100010121100,[.raw 2 0x17f775f 27 0x1320232362d342d30322d022b052702212a1d121b021802156917]⟩,⟨2,0x8a0175860cf6193c78240ec,0x101101011002,[.raw 2 0x375dd7f 20 0x137026434642e642c092b042a32155a1002c50f]⟩,⟨2,0x1076498b43cef23ab2d258,0x1101101011002,[.raw 2 0x175dd7f 13 0x137020c041934012b012a1907]⟩,⟨2,0x359e587344a2c54575fc2ae,0x11011001012,[.raw 2 0x3d75f77 17 0x13701360134061930012b012a320b1909]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t815.length) := [(0x88d8303e61fcd1b82b17a0,13,13),(0x13aa6306e89414fb7d55c8,13,14),(0x5354ec280c9cbd26bf6da8,13,43),(0x107ffd3bd84598b8ec0160b0,13,47),(0x328b124e770f952d1e32408,13,50),(0x23ee39105250b6be82e2e320,14,14),(0xf0a49853a7283605aa744d2,14,47),(0xbd8de3e27468c9fd0fd822,16,38),(0xc9d04f0d232f220abbc8f0,16,42),(0x3d7f31d799cd416e1995c44,16,43),(0x464bbf92ccbc1b1358ad0978,16,44),(0x49e0968fa40bb7a2816fba5e,16,49),(0x1fbddeebcf3198ff70f821b6,16,50),(0x69a809de30671493ea90aa0,17,17),(0xc2e587fcd61d90adab07d4,17,50),(0x7bc11ce3fa9ab4c1973ba98,18,24),(0x152a5db9e7f2946ce5e7922c,19,24),(0x2ef4da234a1a7546c95e582,19,55),(0x122b8372537c418119f0362c,20,27),(0x70350d470ee0c223d3c2a478,20,52),(0x4f19148507cd0abdafb8b52,21,52),(0x1b677b6c0076d28e554d0a20,21,55),(0x15160e38a83842cd0b072f16,22,47),(0x1de36cecba1293e33730c7a,23,55),(0x1309a89aab8e1bfea91bfaf0,24,45),(0x165da2d07fc91a6b75ccda50,25,25),(0x324630a503d84e033629250,25,45),(0x100ab384e8953181063108ec,25,51),(0x548b21e017508335f5a9202,25,54),(0x1821f84dcd9647e2275be66a,26,47),(0x1b0fdc05fc8b1b8d58b49cb4,26,54),(0x292e782afcb3aa0b35aed40a,27,45),(0x2910cb44f5ae4a3e94d452f0,29,29),(0x1186efdd9a6596e138a15da4,29,30),(0x26ffdddcde078841d06706,29,43),(0x18ac36a045238ed41908397a,31,52),(0x255a4b328321c4ddfe9ce76,32,55),(0x20b73d82847cd144a534e73a,33,52),(0x293e77f88141bec91009c030,33,55),(0x90625f96d97c2421ad4682,34,38),(0xeb64f1d8fad73ad3246ed46,36,42),(0x36fafccd06b3d0605de60c,36,43),(0x4f36c60357abd686f81ff15,38,45),(0x3e2eb492b32de65a9c75bc6,38,48),(0x2948df694db9d1242fbd0d3,38,50),(0x342eae008e771b5219d3480,38,52),(0x32ee62d5ca327534a49df68,38,55),(0x5aad69cb183a54c15e125,40,40),(0x988ef529403b1ab883c237,40,43),(0x200fc1fd8a4f183cb9ba037,40,45),(0x9ad21aa75f57c5da0ec3e8,40,46),(0x1038e6cde24891df6f9e7326,40,52),(0x424d7c2905363e3174d7a38,40,54),(0xe8ab8e7e4b5a9491b3bf57e,40,55),(0x9c96c97600aeee631104d0f,41,46),(0x4c7ff47f3daf574ec86ed57,41,52),(0xc7650cfd37c00f6985bf8a6,41,55),(0x328afc59eccb6667f9806a,42,42),(0xd2df255eceb9a2c6e8d87d2,42,52),(0x320c31a2bc974ad6cc85f2b,43,44),(0xe6c2e93ea218e945280c38,43,45),(0x2cc02e71f41edb3dd059513,43,48),(0x475ae693d86335aa43a0ddb,45,55)]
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
theorem conclusion : AffineWireTree.Solves t815 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N815

namespace W113Vega13.C08.N816
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t816
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t816.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,55058,0x2001101111000,[.raw 2 0x3f5d57f 8 0x12d02012c020b04]⟩,⟨2,70667,0x2101101111000,[.raw 2 0x375d57f 8 0x12d020b04012c02]⟩,⟨2,0x1c8bc,0x1000100121100,[.raw 2 0x1fdf75f 10 0x1300201330131012f06]⟩,⟨2,0x1abe2,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,95738,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,18341,0x1010010000211,[.raw 2 0x1df7ff5 10 0x12c0201360209020606]⟩,⟨2,87235,0x1020110101100,[.raw 2 0x1fd775f 10 0x131012d012c06013302]⟩,⟨2,67251,0x110110201110,[.raw 2 0x35d7f57 27 0x5360f340531021f041d021b02190218021206100a0b1917012e02]⟩,⟨2,0x25269,0x1000110121100,[.raw 2 0x1fd775f 37 0x643402c53203c23001e12f01e12c092b042606d224018c1e02b6185a17320f0c8e19013302]⟩,⟨2,0x1b7b7,0x1101101210001,[.raw 2 0x175ddfd 19 0x32b022a01261925141314120a117d0f013402]⟩,⟨2,1284,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12c0209040136020604]⟩,⟨2,24300,0x111011020011,[.raw 2 0x3575ff5 10 0x1330131012f06013002]⟩,⟨2,66145,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,22781,0x1001001210001,[.raw 2 0x1f7ddfd 27 0x12e0205360f340531021f041d021b02190218021206100a0b1917]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t816.length) := [(8688,0,0),(19988,0,1),(20943,0,2),(19302,0,3),(20117,0,4),(18511,0,5),(19811,0,6),(20601,0,7),(19923,0,8),(19625,0,9),(18396,0,10),(20890,0,11),(18962,0,12),(9531,1,1),(18335,1,2),(19603,1,3),(18639,1,4),(20821,1,5),(20111,1,6),(19145,1,7),(18503,1,8),(19599,1,9),(19082,1,10),(18946,1,11),(21230,1,12),(9210,2,2),(19742,2,3),(18918,2,4),(20578,2,5),(18608,2,6),(18642,2,7),(18938,2,8),(19312,2,9),(19961,2,10),(18075,2,11),(20707,2,12),(9650,3,3),(19531,3,4),(19283,3,5),(19224,3,6),(19582,3,7),(19265,3,8),(19403,3,9),(19374,3,10),(19485,3,11),(19392,3,12),(0x6e12f,3,13),(0x2a053,3,18),(0x20258,3,22),(31703,3,25),(0x187e37,3,34),(17771,3,40),(0x1185f6,3,44),(0xec0d3,3,45),(0x6b884,3,46),(0x145f44,3,47),(0x5871f,3,48),(0x12fdf0,3,50),(0x5568a,3,52),(9684,4,4),(19856,4,5),(19660,4,6),(18586,4,7),(19934,4,8),(19598,4,9),(19221,4,10),(18673,4,11),(19969,4,12),(8976,5,5),(18880,5,6),(19680,5,7),(19594,5,8),(19378,5,9),(20015,5,10),(20939,5,11),(17887,5,12),(9444,6,6),(19832,6,7),(19180,6,8),(19228,6,9),(21307,6,10),(19889,6,11),(17061,6,12),(9831,7,7),(19750,7,8),(19200,7,9),(20361,7,10),(17251,7,11),(18763,7,12),(9923,8,8),(19145,8,9),(19601,8,10),(18779,8,11),(18481,8,12),(9668,9,9),(19421,9,10),(19783,9,11),(19517,9,12),(0x4594eb,9,36),(0x6daa0,9,44),(0xd8241,9,50),(8579,10,10),(19294,10,11),(20864,10,12),(0x6953e9,11,11),(21536,11,12),(94614,11,43),(0x19ae81,11,44),(0x139a13,11,54),(9474,12,12),(85406,12,52),(0x216c2,14,24),(19123,16,43),(0xd0e7b,16,52),(0x1e0d4,16,54),(85650,17,24),(1557,18,43),(32696,18,54),(0x25e52,20,52),(32582,24,24),(501,24,38),(0xab1df,24,46),(0x45d46,24,48),(0x153881,24,52),(0x1e1de,24,54),(0xa0fb8,27,45),(0x1c55a,29,29),(94406,29,31),(2645,29,43),(0x3f54f,29,47),(0xe2166,29,52),(11071,31,38),(6032,31,40),(5401,31,45),(79882,31,51),(0x20bd9,31,52),(0x424a1,31,54),(16343,34,38),(82436,34,45),(0x958fa,34,47),(0x98078,34,51),(0x22976,36,52),(0x2db875,36,54),(99126,37,52),(0x4ec5f,37,54),(565,40,43),(9084,40,44),(33073,40,47),(18308,43,47),(0xa58b3,44,44),(0x27be1,44,47),(0xc2232,44,50),(0xe1950,44,52),(0xf6189,45,47),(86277,45,52),(0x1db30f,45,54),(0x8a78e,46,47),(0x1e3cd,47,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(101,![25,-9,-12,5,-20,14,11,-40,13,5,4,-31,20]),(525,![28,-3,-20,28,24,-21,32,-21,16,-23,-21,40,-15]),(731,![1,14,9,2,-1,2,-19,-35,-20,8,-3,27,40]),(22869,![4,-1,-3,0,0,1,-3,-1,-2,0,4,-1,-1]),(862,![35,-8,-31,2,2,7,-30,-12,-15,-3,40,-11,-14]),(76322,![2,-3,-3,0,0,4,2,0,-1,0,-3,-3,4]),(37,![18,-32,-27,1,-4,36,22,4,-10,-2,-29,-27,40]),(1978,![5,-20,-7,-2,14,2,10,-40,32,1,-9,14,-15]),(281,![2,26,-32,-4,-10,7,40,-1,-17,4,6,29,-12])]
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
theorem conclusion : AffineWireTree.Solves t816 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N816

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve816 : AffineWireTree.Solves t816 goal := N816.conclusion
theorem solve815 : AffineWireTree.Solves t815 goal := N815.conclusion
theorem solve814 : AffineWireTree.Solves t814 goal := N814.conclusion
theorem solve813 : AffineWireTree.Solves t813 goal := N813.conclusion
theorem solve812 : AffineWireTree.Solves t812 goal := AffineWireTree.combine t812 l812 goal solve813 solve814
theorem solve811 : AffineWireTree.Solves t811 goal := AffineWireTree.combine t811 l811 goal solve812 solve815
theorem solve810 : AffineWireTree.Solves t810 goal := AffineWireTree.combine t810 l810 goal solve811 solve816
theorem solve809 : AffineWireTree.Solves t809 goal := N809.conclusion
theorem solve808 : AffineWireTree.Solves t808 goal := AffineWireTree.combine t808 l808 goal solve809 solve810
theorem solve807 : AffineWireTree.Solves t807 goal := N807.conclusion
theorem solve806 : AffineWireTree.Solves t806 goal := N806.conclusion
theorem solve805 : AffineWireTree.Solves t805 goal := AffineWireTree.combine t805 l805 goal solve806 solve807
theorem solve804 : AffineWireTree.Solves t804 goal := N804.conclusion
theorem solve803 : AffineWireTree.Solves t803 goal := AffineWireTree.combine t803 l803 goal solve804 solve805
theorem solve802 : AffineWireTree.Solves t802 goal := N802.conclusion
theorem solve801 : AffineWireTree.Solves t801 goal := AffineWireTree.combine t801 l801 goal solve802 solve803
theorem solve800 : AffineWireTree.Solves t800 goal := N800.conclusion
theorem solve799 : AffineWireTree.Solves t799 goal := AffineWireTree.combine t799 l799 goal solve800 solve801
theorem solve798 : AffineWireTree.Solves t798 goal := N798.conclusion
theorem solve797 : AffineWireTree.Solves t797 goal := N797.conclusion
theorem solve796 : AffineWireTree.Solves t796 goal := N796.conclusion
theorem solve795 : AffineWireTree.Solves t795 goal := N795.conclusion
theorem solve794 : AffineWireTree.Solves t794 goal := N794.conclusion
theorem solve793 : AffineWireTree.Solves t793 goal := AffineWireTree.combine t793 l793 goal solve794 solve795
theorem solve792 : AffineWireTree.Solves t792 goal := AffineWireTree.combine t792 l792 goal solve793 solve796
theorem solve791 : AffineWireTree.Solves t791 goal := AffineWireTree.combine t791 l791 goal solve792 solve797
theorem solve790 : AffineWireTree.Solves t790 goal := N790.conclusion
theorem solve789 : AffineWireTree.Solves t789 goal := AffineWireTree.combine t789 l789 goal solve790 solve791
theorem solve788 : AffineWireTree.Solves t788 goal := N788.conclusion
theorem solve787 : AffineWireTree.Solves t787 goal := AffineWireTree.combine t787 l787 goal solve788 solve789
theorem solve786 : AffineWireTree.Solves t786 goal := N786.conclusion
theorem solve785 : AffineWireTree.Solves t785 goal := N785.conclusion
theorem solve784 : AffineWireTree.Solves t784 goal := AffineWireTree.combine t784 l784 goal solve785 solve786
theorem solve783 : AffineWireTree.Solves t783 goal := N783.conclusion
theorem solve782 : AffineWireTree.Solves t782 goal := AffineWireTree.combine t782 l782 goal solve783 solve784
theorem solve781 : AffineWireTree.Solves t781 goal := AffineWireTree.combine t781 l781 goal solve782 solve787
theorem solve780 : AffineWireTree.Solves t780 goal := AffineWireTree.combine t780 l780 goal solve781 solve798
theorem solve779 : AffineWireTree.Solves t779 goal := AffineWireTree.combine t779 l779 goal solve780 solve799
theorem solve778 : AffineWireTree.Solves t778 goal := N778.conclusion
theorem solve777 : AffineWireTree.Solves t777 goal := N777.conclusion
theorem solve776 : AffineWireTree.Solves t776 goal := AffineWireTree.combine t776 l776 goal solve777 solve778
theorem solve775 : AffineWireTree.Solves t775 goal := N775.conclusion
theorem solve774 : AffineWireTree.Solves t774 goal := N774.conclusion
theorem solve773 : AffineWireTree.Solves t773 goal := N773.conclusion
theorem solve772 : AffineWireTree.Solves t772 goal := AffineWireTree.combine t772 l772 goal solve773 solve774
theorem solve771 : AffineWireTree.Solves t771 goal := AffineWireTree.combine t771 l771 goal solve772 solve775
theorem solve770 : AffineWireTree.Solves t770 goal := AffineWireTree.combine t770 l770 goal solve771 solve776
theorem solve769 : AffineWireTree.Solves t769 goal := N769.conclusion
theorem solve768 : AffineWireTree.Solves t768 goal := N768.conclusion
theorem solve767 : AffineWireTree.Solves t767 goal := AffineWireTree.combine t767 l767 goal solve768 solve769
theorem solve766 : AffineWireTree.Solves t766 goal := N766.conclusion
theorem solve765 : AffineWireTree.Solves t765 goal := AffineWireTree.combine t765 l765 goal solve766 solve767
theorem solve764 : AffineWireTree.Solves t764 goal := N764.conclusion
theorem solve763 : AffineWireTree.Solves t763 goal := N763.conclusion
theorem solve762 : AffineWireTree.Solves t762 goal := AffineWireTree.combine t762 l762 goal solve763 solve764
theorem solve761 : AffineWireTree.Solves t761 goal := AffineWireTree.combine t761 l761 goal solve762 solve765
theorem solve760 : AffineWireTree.Solves t760 goal := N760.conclusion
theorem solve759 : AffineWireTree.Solves t759 goal := AffineWireTree.combine t759 l759 goal solve760 solve761
theorem solve758 : AffineWireTree.Solves t758 goal := AffineWireTree.combine t758 l758 goal solve759 solve770
theorem solve757 : AffineWireTree.Solves t757 goal := N757.conclusion
theorem solve756 : AffineWireTree.Solves t756 goal := N756.conclusion
theorem solve755 : AffineWireTree.Solves t755 goal := AffineWireTree.combine t755 l755 goal solve756 solve757
theorem solve754 : AffineWireTree.Solves t754 goal := N754.conclusion
theorem solve753 : AffineWireTree.Solves t753 goal := AffineWireTree.combine t753 l753 goal solve754 solve755
theorem solve752 : AffineWireTree.Solves t752 goal := N752.conclusion
theorem solve751 : AffineWireTree.Solves t751 goal := AffineWireTree.combine t751 l751 goal solve752 solve753
theorem solve750 : AffineWireTree.Solves t750 goal := N750.conclusion
theorem solve749 : AffineWireTree.Solves t749 goal := AffineWireTree.combine t749 l749 goal solve750 solve751
theorem solve748 : AffineWireTree.Solves t748 goal := N748.conclusion
theorem solve747 : AffineWireTree.Solves t747 goal := AffineWireTree.combine t747 l747 goal solve748 solve749
theorem solve746 : AffineWireTree.Solves t746 goal := N746.conclusion
theorem solve745 : AffineWireTree.Solves t745 goal := N745.conclusion
theorem solve744 : AffineWireTree.Solves t744 goal := AffineWireTree.combine t744 l744 goal solve745 solve746
theorem solve743 : AffineWireTree.Solves t743 goal := AffineWireTree.combine t743 l743 goal solve744 solve747
theorem solve742 : AffineWireTree.Solves t742 goal := AffineWireTree.combine t742 l742 goal solve743 solve758
theorem solve741 : AffineWireTree.Solves t741 goal := AffineWireTree.combine t741 l741 goal solve742 solve779
theorem solve740 : AffineWireTree.Solves t740 goal := N740.conclusion
theorem solve739 : AffineWireTree.Solves t739 goal := N739.conclusion
theorem solve738 : AffineWireTree.Solves t738 goal := AffineWireTree.combine t738 l738 goal solve739 solve740
theorem solve737 : AffineWireTree.Solves t737 goal := N737.conclusion
theorem solve736 : AffineWireTree.Solves t736 goal := N736.conclusion
theorem solve735 : AffineWireTree.Solves t735 goal := AffineWireTree.combine t735 l735 goal solve736 solve737
theorem solve734 : AffineWireTree.Solves t734 goal := AffineWireTree.combine t734 l734 goal solve735 solve738
theorem solve733 : AffineWireTree.Solves t733 goal := AffineWireTree.combine t733 l733 goal solve734 solve741
theorem solve732 : AffineWireTree.Solves t732 goal := AffineWireTree.combine t732 l732 goal solve733 solve808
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
    have v1 : Valid t1 x := by
      refine push_valid 38 t0 ⟨l0, false⟩ x v0 ?_
      change 0 ≤ evalLinear l0 x
      rw [e0]
      exact hpos 5255 (by decide)
    have e1 : evalLinear l1 x = signedMass w 3207 := eval_mask w 3207 l1 (by decide +kernel)
    have v565 : Valid t565 x := by
      refine push_valid 38 t1 ⟨negLinear l1, true⟩ x v1 ?_
      change 0 < evalLinear (negLinear l1) x
      rw [evalLinear_neg, e1]
      exact neg_pos.mpr (hneg 3207 (by decide))
    have e565 : evalLinear l565 x = signedMass w 3470 := eval_mask w 3470 l565 (by decide +kernel)
    have v643 : Valid t643 x := by
      refine push_valid 38 t565 ⟨negLinear l565, true⟩ x v565 ?_
      change 0 < evalLinear (negLinear l565) x
      rw [evalLinear_neg, e565]
      exact neg_pos.mpr (hneg 3470 (by decide))
    have e643 : evalLinear l643 x = signedMass w 4819 := eval_mask w 4819 l643 (by decide +kernel)
    have v644 : Valid t644 x := by
      refine push_valid 38 t643 ⟨l643, false⟩ x v643 ?_
      change 0 ≤ evalLinear l643 x
      rw [e643]
      exact hpos 4819 (by decide)
    have e644 : evalLinear l644 x = signedMass w 3779 := eval_mask w 3779 l644 (by decide +kernel)
    have v692 : Valid t692 x := by
      refine push_valid 38 t644 ⟨negLinear l644, true⟩ x v644 ?_
      change 0 < evalLinear (negLinear l644) x
      rw [evalLinear_neg, e644]
      exact neg_pos.mpr (hneg 3779 (by decide))
    have e692 : evalLinear l692 x = signedMass w 4691 := eval_mask w 4691 l692 (by decide +kernel)
    have v730 : Valid t730 x := by
      refine push_valid 38 t692 ⟨negLinear l692, true⟩ x v692 ?_
      change 0 < evalLinear (negLinear l692) x
      rw [evalLinear_neg, e692]
      exact neg_pos.mpr (hneg 4691 (by decide))
    have e730 : evalLinear l730 x = signedMass w 6332 := eval_mask w 6332 l730 (by decide +kernel)
    have v731 : Valid t731 x := by
      refine push_valid 38 t730 ⟨l730, false⟩ x v730 ?_
      change 0 ≤ evalLinear l730 x
      rw [e730]
      exact hpos 6332 (by decide)
    have e731 : evalLinear l731 x = signedMass w 3667 := eval_mask w 3667 l731 (by decide +kernel)
    have v732 : Valid t732 x := by
      refine push_valid 38 t731 ⟨l731, false⟩ x v731 ?_
      change 0 ≤ evalLinear l731 x
      rw [e731]
      exact hpos 3667 (by decide)
    exact solve732 x (fun j => hw.nonneg _) (weights_mass w hw) v732
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1 := W113Vega13.PhysicalCase.solution
