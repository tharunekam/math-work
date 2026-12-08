import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1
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
def t2808 := AffineClosure.negative t1792 l1792
def l2808 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t2809 := AffineClosure.positive t2808 l2808
def l2809 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2887 := AffineClosure.negative t2809 l2809
def l2887 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t3261 := AffineClosure.negative t2887 l2887
def l3261 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t3262 := AffineClosure.positive t3261 l3261
def l3262 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t3263 := AffineClosure.positive t3262 l3262
def l3263 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t3264 := AffineClosure.positive t3263 l3263
def l3264 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3265 := AffineClosure.positive t3264 l3264
def t3266 := AffineClosure.negative t3264 l3264
def l3266 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t3267 := AffineClosure.positive t3266 l3266
def l3267 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t3268 := AffineClosure.positive t3267 l3267
def t3269 := AffineClosure.negative t3267 l3267
def l3269 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t3270 := AffineClosure.positive t3269 l3269
def l3270 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,-1]
def t3271 := AffineClosure.positive t3270 l3270
def t3272 := AffineClosure.negative t3270 l3270
def l3272 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,-1]
def t3273 := AffineClosure.positive t3272 l3272
def t3274 := AffineClosure.negative t3272 l3272
def l3274 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,1,-1,-1]
def t3275 := AffineClosure.positive t3274 l3274
def t3276 := AffineClosure.negative t3274 l3274
def l3276 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t3277 := AffineClosure.positive t3276 l3276
def t3278 := AffineClosure.negative t3276 l3276
def t3279 := AffineClosure.negative t3269 l3269
def t3280 := AffineClosure.negative t3266 l3266
def l3280 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,1,1]
def t3281 := AffineClosure.positive t3280 l3280
def l3281 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t3282 := AffineClosure.positive t3281 l3281
def t3283 := AffineClosure.negative t3281 l3281
def l3283 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,-1]
def t3284 := AffineClosure.positive t3283 l3283
def t3285 := AffineClosure.negative t3283 l3283
def l3285 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3286 := AffineClosure.positive t3285 l3285
def t3287 := AffineClosure.negative t3285 l3285
def l3287 : Linear 13 := ![1,1,1,-1,1,-1,-1,1,-1,1,-1,-1,1]
def t3288 := AffineClosure.positive t3287 l3287
def l3288 : Linear 13 := ![-1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t3289 := AffineClosure.positive t3288 l3288
def l3289 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,-1]
def t3290 := AffineClosure.positive t3289 l3289
def t3291 := AffineClosure.negative t3289 l3289
def t3292 := AffineClosure.negative t3288 l3288
def l3292 : Linear 13 := ![1,1,1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t3293 := AffineClosure.positive t3292 l3292
def t3294 := AffineClosure.negative t3292 l3292
def t3295 := AffineClosure.negative t3287 l3287
def t3296 := AffineClosure.negative t3280 l3280
def l3296 : Linear 13 := ![1,1,-1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t3297 := AffineClosure.positive t3296 l3296
def t3298 := AffineClosure.negative t3296 l3296
def l3298 : Linear 13 := ![-1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t3299 := AffineClosure.positive t3298 l3298
def l3299 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t3300 := AffineClosure.positive t3299 l3299
def t3301 := AffineClosure.negative t3299 l3299
def l3301 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t3302 := AffineClosure.positive t3301 l3301
def t3303 := AffineClosure.negative t3301 l3301
def t3304 := AffineClosure.negative t3298 l3298
def l3304 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t3305 := AffineClosure.positive t3304 l3304
def l3305 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t3306 := AffineClosure.positive t3305 l3305
def t3307 := AffineClosure.negative t3305 l3305
def t3308 := AffineClosure.negative t3304 l3304
end W113Vega13.C04

namespace W113Vega13.C04.N3265
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3265
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3265.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x8b5e52cf73f13d88,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x6c95e0d6fedd3432,0x110010002111,[.raw 2 0x35f7fd5 6 0x13402012f02]⟩,⟨2,0x79a512acfbbf7bcc,0x1012010000111,[.raw 2 0x1df7fd5 10 0x131020133012f012d06]⟩,⟨2,0x34eb18178e94c16a,0x110010001121,[.raw 2 0x35f7f5d 11 0x13402192f012b01291907]⟩,⟨2,0x81a98efabc844790,0x1012011000011,[.raw 2 0x1df5ff5 12 0x1300202330132012f012d08]⟩,⟨2,0x3860269bef11f7d4,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c0201330132012f06]⟩,⟨2,0x3dd5086a583194ac,0x1010010200110,[.raw 2 0x1df7fd7 38 0x132022402230601d73301d22d082b021f041e041d581c021b061a021954175812041103bd1b]⟩,⟨2,0xdfa172834128c40,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1330132012f06012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3265.length) := [(0x1447e42f483f48188,4,24),(0x1871ed9b046901f10,4,25),(0x1f7063522bbd822c,4,40),(0x10ffa6f3070f7efe8,4,46),(0x720659e5706ed33ec,4,49),(0x86fbf55f446a8580,10,25),(0xf1e816ed27f86500,11,43),(0x1b1f8a8152d5a94c0,12,13),(0x7026062b1dfaf5ac,12,43),(0xa0e986bd88b11848,12,45),(0x48bba50f0dd25008,13,13),(0x570f08e859afe0c8,13,18),(0x26317b4c0101e96a8,13,34),(0x1649886d72219c610,13,35),(0x7842d7e9dc2e00c8,13,51),(0x1c56079bbfdc30,14,35),(0xc563319ab002f8,15,29),(0x1e5c0ef7cb1a3d1d8,15,36),(0x121ed36e57a1ab0c,15,43),(0x15410aabdd1d4fe00,15,52),(0xd55f477c5fa3b990,18,18),(0x1493ded3ab08a60,18,45),(0x1e44329b6af08148,19,34),(0x113295ac810b07898,21,35),(0x16a45e5d6080c3710,21,36),(0x105835e0cc680fac4,21,50),(0xc5fb0d6f1f8f28d6,22,52),(0x3a8362e0c5607950,23,29),(0x39993780ed5cbea8,23,34),(0x3c28ac211a27db010,23,36),(0x4fa9811634cce4a34,23,50),(0xb0c27c29a16e764c,23,52),(0x3f82ac0eb012c5f0,24,34),(0xa0ffac5ca6c1c898,25,32),(0x1072a6aef1cde12e8,25,34),(0x22eaefca2fe49bb0,25,35),(0x47a4c899cddaa10f8,25,36),(0x34a1c26db0a7312c8,25,40),(0xae36ceaf9e24799c,25,49),(0x193e52e4097d744a4,25,50),(0x22571ff5b0fad4a5a,25,52),(0xc62ffa90e96c5aa0,27,34),(0x25a47666e669dec28,28,36),(0xa994f1ab48e25152,28,52),(0x124eb3d778b99fd8,29,29),(0x512ec14433fdb5e8,29,32),(0x1cee442d9e8321c48,29,46),(0x138337571dea16094,29,48),(0x3226f33560b53560,29,49),(0xc3243cc2d9b403a0,29,50),(0x215020fed3d854fa,29,52),(0x2ce81ded802b0b38,31,34),(0x9304cb34cd19d3a8,32,32),(0x3973427574faeb5e0,32,36),(0x16b1a2afcdf2b5ce0,32,40),(0x6dd279f5299e47b4,32,48),(0x40856003c82574b3c,32,50),(0x30fb3f34d6261b8fe,32,52),(0x308ce04a855a55330,33,36),(0x1ab72a80c03bba0b8,33,45),(0x25f90cdb922baa04,34,41),(0x17bb83a173479ee0,34,42),(0x1f70431a8b8debfb8,34,51),(0x22b32431bf73f7b8,35,38),(0x4ab1b1537c2f05490,35,46),(0x5e18b2979101fa5c0,35,48),(0x256df1a9ddb85950,36,41),(0xf52606b9179bd410,36,46),(0x122aa11b62b7a004d4,36,49),(0x703ffe6e91835f686,36,52),(0x7482a0003ad51890,40,40),(0x3c806b22172f17d5f,40,52),(0x14f8ec19c96564d6,41,52),(0x238c88680d627ca,43,43),(0x2f76a626ec76c35c,43,50),(0x28211a8d2a263f2,43,51),(0x255a0c4b13f59914e,45,47),(0x56ba26a44b9fe213c,45,49),(0x184ecfddc3b6c2ea,46,50),(0x4ccca82126d6bee30,47,51),(0xb52067e1ba9219e8,48,50),(0x6d1c17c16cd26f7ce,49,50),(0xa1437a2b9b8a7777b,49,52),(0x441d42f38e9f3b0c2,52,52)]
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
theorem conclusion : AffineWireTree.Solves t3265 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3265

namespace W113Vega13.C04.N3268
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3268
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3268.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,42115,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x59670,0x2110010001111,[.raw 2 0x35f7f55 6 0x13602013402]⟩,⟨2,0x2a733,0x1210010001111,[.raw 2 0x1df7f55 10 0x1360201340133012d06]⟩,⟨2,73445,0x110210001110,[.raw 2 0x35f7f57 18 0x1330132012d022402030a01340133013006]⟩,⟨2,46157,0x1012010000111,[.raw 2 0x1df7fd5 10 0x131020133012f012d06]⟩,⟨2,17417,0x1110012000110,[.raw 2 0x15f7fd7 10 0x1360135013406012802]⟩,⟨2,0x1f88c,0x100102111100,[.raw 2 0x37df55f 10 0x1350133012f06013002]⟩,⟨2,93594,0x1011012000011,[.raw 2 0x1d77ff5 10 0x1300201350133012f06]⟩,⟨2,32792,0x1010010201110,[.raw 2 0x1df7f57 16 0x1320224022302030801340133012c06]⟩,⟨2,25249,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1330132012f06012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3268.length) := [(20871,0,0),(42086,0,1),(41755,0,2),(41503,0,3),(41286,0,4),(41838,0,5),(41660,0,6),(41651,0,7),(41573,0,8),(41524,0,9),(41821,0,10),(42052,0,11),(41390,0,12),(21387,1,1),(41687,1,2),(41135,1,3),(40894,1,4),(41880,1,5),(41560,1,6),(41733,1,7),(41175,1,8),(41296,1,9),(42179,1,10),(42274,1,11),(40636,1,12),(20861,2,2),(41707,2,3),(41865,2,4),(41297,2,5),(41720,2,6),(41632,2,7),(41771,2,8),(41906,2,9),(41659,2,10),(41638,2,11),(41717,2,12),(21016,3,3),(42184,3,4),(41754,3,5),(41738,3,6),(41791,3,7),(41898,3,8),(41874,3,9),(41410,3,10),(41237,3,11),(42384,3,12),(0x23766f,3,15),(0x14fedc,3,32),(0x2c2a08,3,50),(0x729ad8,3,51),(0x3908c1,3,52),(0x7fed3a,3,53),(0x6a19a,4,4),(41248,4,5),(41798,4,6),(41396,4,7),(42263,4,8),(42230,4,9),(0xae358,4,10),(41357,4,11),(42935,4,12),(0x1d10ed,4,34),(0x5fae21,4,35),(0x7cecad,4,36),(0x188799,4,40),(0xf8601,4,45),(0x3fccb1,4,48),(21544,5,5),(41512,5,6),(42127,5,7),(41201,5,8),(41161,5,9),(41678,5,10),(41513,5,11),(41924,5,12),(20895,6,6),(41628,6,7),(41860,6,8),(41818,6,9),(41721,6,10),(41788,6,11),(41721,6,12),(20854,7,7),(41621,7,8),(41600,7,9),(41487,7,10),(41728,7,11),(42003,7,12),(0x6603c,7,35),(21037,8,8),(42045,8,9),(41619,8,10),(41526,8,11),(41992,8,12),(21016,9,9),(41578,9,10),(41469,9,11),(41975,9,12),(20963,10,10),(42553,10,11),(41136,10,12),(0x11ba8f,10,50),(21240,11,11),(40339,11,12),(21523,12,12),(37045,13,29),(5601,13,43),(0x30823,13,48),(0x47373,13,51),(0x3bdbf,13,54),(12886,15,43),(0xaae9e,15,50),(0xe2908,15,51),(42703,18,43),(30495,24,32),(0xcc1e2,24,36),(0xaecf2,24,40),(29178,25,29),(0x458ca,25,34),(0xeeb66,25,36),(0x1dece,25,48),(0x17805c,26,50),(52442,29,36),(0x1d46a,29,44),(0x3d66a,29,45),(0x48ceb,29,46),(0x16386e,29,51),(0x7b504,31,50),(0xb4be6,32,36),(0x8ec82,32,45),(0x348a2,32,50),(0x14c0c7,32,51),(0xdecc1,33,36),(0x1370ae,33,45),(0x87ef0,33,50),(79416,33,53),(46217,34,35),(0x704633,34,36),(0x4a06ee,34,49),(0x342058,35,40),(38524,35,44),(0x2692e1,35,45),(0xdeab1,35,50),(0x544291,35,51),(0x580d77,35,53),(0x324e76,36,36),(0x374262,36,40),(12754,36,43),(0x88db7e,36,46),(0x5e6c16,36,50),(24723,36,53),(16,38,43),(0xf4ab9,40,45),(19524,43,45),(0x19b17,43,50),(0x3bd66,43,51),(0x390eb,43,52),(85137,43,53),(0x15317c,45,49),(0x2a064c,45,50),(0x127b7f,45,51),(0xbba03,47,51),(0x6ccdc,50,51),(0x463e47,50,53),(0x18662c,51,54),(0xb3c1a,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(619,![10,-3,1,-3,40,1,2,24,-8,-8,28,-30,-30]),(69049,![4,3,-1,-4,3,-1,-1,-1,-1,-1,-3,1,2]),(2094,![12,28,-6,-18,-29,8,-1,0,-13,-13,21,30,-40]),(781,![2,4,-9,4,-9,40,-7,13,-15,-15,-6,-14,14])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 46
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t3268 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3268

namespace W113Vega13.C04.N3271
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3271
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3271.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x517a8bf6f7453352c4,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x661d52e3ecf1b173a2,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c040136020304]⟩,⟨2,0x1696e239af8b39ad788,0x110210000110,[.raw 2 0x35f7fd7 16 0x1330132012d02240801330130012f06]⟩,⟨2,0x2a72660478ca37c470,0x110002000110,[.raw 2 0x35fffd7 27 0x13802012a0329012703261e210a1f1e1a0188170a160a1202d415]⟩,⟨2,0x71d10dd86e882aff9d,0x100100111120,[.raw 2 0x37df55f 27 0xf380a360f330a2d012b2824282206180412080d3c031917013002]⟩,⟨2,0x6d341400f7788774f0,0x100102111100,[.raw 2 0x37df55f 10 0x1350133012f06013002]⟩,⟨2,0x9df17d2e28c13f8ae,0x102100111100,[.raw 2 0x37df55f 30 0x463873332832502d022b46220e1d121c3c182012020f4603019b19013002]⟩,⟨2,0x1aef438da399586e66f,0x110001000120,[.raw 2 0x35fdfdf 23 0x138020530052d14240a22021d041a021802120a030a13]⟩,⟨2,0x2fffbd360f846d3d5e,0x1011012000011,[.raw 2 0x1d77ff5 10 0x1300201350133012f06]⟩,⟨2,0x90d2c7334259ccfb2,0x1010110201100,[.raw 2 0x1dd7f5f 25 0x137022d332d2d022b50230e1d041c121902131012020d5a15]⟩,⟨2,0xe6286dea8ca470cf04,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1330132012f06012c02]⟩,⟨2,0x6bbe8b8cd689c8a01,0x110001001120,[.raw 2 0x35fdf5f 25 0x1380203040531052d14240a22021d021a0219021802120a13]⟩,⟨2,0x3234858e9032c9579a,0x110001001210,[.raw 2 0x35fdf77 29 0x1380203040f361933193105251424041906180217020f040e020d1e17]⟩,⟨2,0x6d36a7f474e37dd2c6,0x110001001211,[.raw 2 0x35fdf75 31 0x138013301300203080f36143314320525142404190818020f040e020d1e15]⟩,⟨2,0x452eb5cac53507cc06,0x100102110100,[.raw 2 0x37df5df 12 0x13501340133060130020304]⟩,⟨2,0x1cca2980b01b75b0e2,0x1002100110100,[.raw 2 0x1fdf5df 12 0x1340133013206012c020304]⟩,⟨2,0x8e1e5f3afcf11fa99b,0x1010010200110,[.raw 2 0x1df7fd7 38 0x132022402230601d73301d22d082b021f041e041d581c021b061a021954175812041103bd1b]⟩,⟨2,0x1d89b1e0b1db4dd1fd,0x1010010201110,[.raw 2 0x1df7f57 27 0x1320224022302030814360f330a2c0a240a220412040e020d1911]⟩,⟨2,0x4a9a68245210f0e110,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1350222020c06012802]⟩,⟨2,0x52cde531fbeafcf90a,0x1110010201110,[.raw 2 0x15f7f57 16 0x1350222020c02030801360133013006]⟩,⟨2,0x472584170411f9a0ea,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c0201330132012f06]⟩,⟨2,0x40363c4e6ff5104a46,0x101001210011,[.raw 2 0x377ddf5 25 0x2d332d2d022b50230e1d041c121902131012020d5a15013702]⟩,⟨2,0x559eaf084c128e34a5,0x100100110120,[.raw 2 0x37df5df 29 0xf380a360f330a2d012b2824282206180412080d0a0319170130020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3271.length) := [(0x1fae2a75d15c5164058,3,38),(0x18f6fdcdceedbf1be56,3,43),(0x64f6806eb52f54b5a8,4,15),(0x6665e08356c1e0a12b0,4,16),(0x62b9d13e1d85aec04e,11,43),(0x1593a06890ac0765a10,13,13),(0x9cd5ea9d3d21135028,13,22),(0x4d2a33df75b9145ef2,13,43),(0xd78127ce6cfd5cd834,13,45),(0x769abb8fe863542380,15,15),(0x1bec15f35fd2061070,15,28),(0x187429b548d2e06c3bc,15,29),(0x41384d69ef8a5b4c40,15,33),(0x11dfceb1435364dd2d6,15,45),(0x28c92eb517f4e953d6a,17,51),(0xf1208525cbb76274ca,17,56),(0x2b452861c37ee1dda98,18,18),(0x48fc440bb3975ac3bc,18,24),(0x36efa8348c3a712612,18,43),(0x437d7bf22c23dbd584,18,54),(0x25282c53dfd50c87ea4,18,56),(0x4556c6226ffe1f718b0,20,51),(0x1f09198760ed87af6d8,21,36),(0x1d10e2d8a76b3eb4502,22,45),(0xb14b5c9e7732273a64,24,24),(0x1113b1b10a982f2d92,24,43),(0x336caf297eb5b7de602,24,50),(0x1aa46ad30ec73fb30e4,25,34),(0x2b34b1b80a560e9feec,25,45),(0x26f0de1048630056796,25,50),(0x19965032ff864628b64,25,56),(0xc47ed7591253ed99260,26,34),(0x76d5c9f15ee60d35de0,26,36),(0x4feb2524279f6ab0ee,26,50),(0x5acb9df04117ae52ce,26,56),(0x3e39709ad52fe0ce154,27,34),(0x4d03a202434309533c,27,36),(0x1358002aeb9395dd180,27,56),(0x16c817080632ac51b0,29,29),(0x308898bc24fafb44e7a,29,45),(0x18546976b90b9f426e8,29,51),(0x2468109724903bd48b8,30,34),(0x6c894e49be179845b04,30,36),(0x2bacfa5c4632a42a2,30,50),(0x1f77ea4891d81b07324,31,34),(0x1ad738239d51e191dfc,31,50),(0x5be2361ef479ce63d38,32,34),(0x15a0acb2da41db9332,32,45),(0x87e3add5f9c5cffa40,33,36),(0x33322ae3891b60fd6e2,33,45),(0x27c20714117c3480798,33,51),(0xf192ff37a4a04a4a92,34,38),(0x12a7672e8f9c6d64fa,34,41),(0xb30e3ae2595a91fdbc,34,43),(0x5f6a33a1466a35a11ce,34,53),(0x9e3b21b619ce95cc14,36,38),(0x8d954ff336d1873508,36,41),(0x14ec57579551e5ad528,36,43),(0x17a51959669c68816c,38,51),(0xba1d07cb16c50a68ea,39,50),(0x7464e1f4f39a6ee2bf,39,56),(0x1be0db3a2b828437dc,41,50),(0x4e341f0dd2ab6b7cd2,42,50),(0x503815e81e8080abbc,42,51),(0xa708a25673846bca7f,43,50),(0x93893186557b4d8f69,43,51),(0x6d3f88c3d8330caf2a,43,56),(0x4b958cc6fda15d67a80,45,53),(0x75a8db4bc99c842ea01,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t3271 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3271

namespace W113Vega13.C04.N3273
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3273
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3273.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x3378a,0x1011012000011,[.raw 2 0x1d77ff5 10 0x1300201350133012f06]⟩,⟨2,31858,0x1012011000011,[.raw 2 0x1df5ff5 29 0x1300223365a334132322d012b0a220420021d06181412060f50034b19]⟩,⟨2,0x1de9d,0x1010110201100,[.raw 2 0x1dd7f5f 25 0x137022d332d2d022b50230e1d041c121902131012020d5a15]⟩,⟨2,76746,0x100102111100,[.raw 2 0x37df55f 10 0x1350133012f06013002]⟩,⟨2,98534,0x1112010001111,[.raw 2 0x15f7f55 10 0x131020b020306013602]⟩,⟨2,44054,0x1112010000111,[.raw 2 0x15f7fd5 10 0x131020b040136020304]⟩,⟨2,1925,0x1010010201110,[.raw 2 0x1df7f57 16 0x1320224022302030801340133012c06]⟩,⟨2,40756,0x1110010201111,[.raw 2 0x15f7f55 12 0x12e0222020c020308013602]⟩,⟨2,0x1f790,0x1100102110100,[.raw 2 0x17df5df 12 0x13501340133020c08013902]⟩,⟨2,36826,0x1102100110100,[.raw 2 0x17df5df 12 0x13401330132020b08013902]⟩,⟨2,0x283a3,0x110210001110,[.raw 2 0x35f7f57 18 0x1330132012d022402030a01340133013006]⟩,⟨2,18401,0x1101210000,[.raw 2 0x3f5ddff 12 0x13602012e0222020c020308]⟩,⟨2,23868,0x11012001011,[.raw 2 0x3d77f75 12 0x13902013501340133020c08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3273.length) := [(3129,0,0),(6104,0,1),(5649,0,2),(6594,0,3),(4974,0,4),(5108,0,5),(4972,0,6),(6498,0,7),(6213,0,8),(5609,0,9),(6702,0,10),(5680,0,11),(4549,0,12),(0x14661b,0,45),(3163,1,1),(6541,1,2),(5046,1,3),(4102,1,4),(5561,1,5),(5365,1,6),(5752,1,7),(6845,1,8),(6559,1,9),(5848,1,10),(4714,1,11),(4889,1,12),(3410,2,2),(4835,2,3),(5180,2,4),(6369,2,5),(6167,2,6),(5843,2,7),(4823,2,8),(4905,2,9),(5883,2,10),(6073,2,11),(6256,2,12),(0x2d8a85,3,3),(5795,3,4),(6077,3,5),(5677,3,6),(6694,3,7),(5688,3,8),(4998,3,9),(7078,3,10),(5020,3,11),(5229,3,12),(0x387ae2,3,51),(0x5922b5,3,53),(2444,4,4),(6089,4,5),(6172,4,6),(5581,4,7),(6608,4,8),(6680,4,9),(6064,4,10),(5920,4,11),(4538,4,12),(0x264e9a,4,35),(0x1436c6,4,36),(0x2889b,4,57),(2588,5,5),(6404,5,6),(5122,5,7),(5130,5,8),(5351,5,9),(5360,5,10),(6722,5,11),(6815,5,12),(3328,6,6),(5462,6,7),(4301,6,8),(4554,6,9),(5902,6,10),(6584,6,11),(6227,6,12),(2856,7,7),(6288,7,8),(5740,7,9),(5992,7,10),(4356,7,11),(5621,7,12),(3085,8,8),(6130,8,9),(5168,8,10),(5500,8,11),(5423,8,12),(3299,9,9),(4622,9,10),(5952,9,11),(5527,9,12),(3288,10,10),(5050,10,11),(6323,10,12),(0x53f635,10,51),(1961,11,11),(6029,11,12),(0x1f75d,11,43),(0x8d26b5,11,51),(2014,12,12),(3705,12,43),(0x15310d,12,45),(0x1bd9c4,12,50),(0x3057e5,12,51),(0x64552,13,34),(0x72ba6,13,50),(0x4b43c,13,57),(3279,14,43),(0x692cc,15,50),(0x30078,15,57),(0xe62c8,16,50),(38955,18,43),(0x325da,22,50),(0xd0759,23,34),(37721,24,29),(0x29eb2,24,34),(5727,24,43),(0x33ea5,25,34),(4858,25,43),(41453,26,50),(0x8ed7c,28,51),(0xbcbbf,29,36),(0x80905,29,45),(0x80318,29,51),(0x86320,29,53),(86852,29,57),(0x57358,32,35),(0x1054dd,32,36),(0xc49ad,33,36),(0x6f574,33,45),(60306,33,50),(0x21d15,34,43),(0x319d0,34,46),(0x186888,34,53),(0xcb991,34,54),(0x928dd,34,57),(0x8efbc8,35,36),(0x16ea13,35,50),(0x6110b,35,53),(0x51fcf2,36,36),(0x1dee98,36,46),(0x13dbf2,36,49),(0x3a335b,36,50),(0x11e0ab,36,54),(0x98850,36,57),(629,42,43),(208,43,43),(81071,43,50),(0x3a655,43,51),(80561,43,52),(0x1bdab,43,53),(0x6646d,45,51),(0x925bb,46,50),(0x7d5e8,48,51),(0x216bb1,50,53),(0x175726,50,57),(0x26f32c,51,55),(0x12afd4,53,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(276,![0,3,8,18,-5,3,9,10,-32,-32,40,36,-2]),(27237,![4,0,0,-4,0,2,0,0,-1,-1,0,-1,-1]),(334,![28,40,-19,13,38,-16,-26,27,-22,-25,4,26,29]),(56,![15,6,-14,-7,6,26,-12,12,-4,-9,6,-40,-21]),(11108,![2,0,0,-1,2,-1,0,-3,2,3,-4,-4,4]),(1466,![18,2,-5,-12,25,-14,-4,-27,18,27,-40,-36,37]),(1241,![4,-2,-6,40,-5,-15,5,6,12,4,6,-14,-3]),(2041,![34,10,6,-14,4,-8,0,1,-17,-12,-2,32,40]),(1340,![40,30,-18,31,3,-15,-34,37,8,-15,26,-21,-16]),(191,![11,13,-18,-20,19,-18,-25,-14,27,40,-34,-12,10])]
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
theorem conclusion : AffineWireTree.Solves t3273 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3273

namespace W113Vega13.C04.N3275
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3275
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3275.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x434b95d803e9ea454,0x100102110100,[.raw 2 0x37df5df 31 0x3c393c3637351e331e2e012b0c20021f02190a170a12021178190130020304]⟩,⟨2,0x508dbdace7d2c68d8,0x100102111100,[.raw 2 0x37df55f 10 0x1350133012f06013002]⟩,⟨2,0x5c2206ddf844472d0,0x2100100111100,[.raw 2 0x37df55f 8 0x139020304013002]⟩,⟨2,0x28b9f8d9337745f38,0x1200100110100,[.raw 2 0x1fdf5df 8 0x13902012c020304]⟩,⟨2,0x921db163388e1cfa8,0x1200100111100,[.raw 2 0x1fdf55f 8 0x139020304012c02]⟩,⟨2,0x5d985f6e47d6f6b58,0x2011011000011,[.raw 2 0x3d75ff5 8 0x130020139020304]⟩,⟨2,0xb15ebc0f507253554,0x10110200100,[.raw 2 0x3dd7fdf 23 0x13a02032b4623041d061c0a1922120a10140d78035513]⟩,⟨2,0x88f52fcc2dfd69910,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x120dff52f2e8ca04c,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c040136020304]⟩,⟨2,0x5e4f742aefb361194,0x1012010000111,[.raw 2 0x1df7fd5 10 0x131020133012f012d06]⟩,⟨2,0x1aef9b304e5ea0898,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1350222020c06012802]⟩,⟨2,0x29c2c6950a890df44,0x1110010200111,[.raw 2 0x15f7fd5 12 0x12e0222020c060136020304]⟩,⟨2,0x2fc4b3a842234b540,0x1110010201110,[.raw 2 0x15f7f57 14 0x1350222020c0203080136020004]⟩,⟨2,0x223225cdee4ea1408,0x110210001110,[.raw 2 0x35f7f57 16 0x1330132012d022402030a0134020004]⟩,⟨2,0x2a11a7e9cfc37587c,0x1110210000111,[.raw 2 0x15f7fd5 12 0x1310224020b060136020304]⟩,⟨2,0x197351448bddfd1c0,0x1011010000211,[.raw 2 0x1d77ff5 10 0x1310201350133012f06]⟩,⟨2,0x40f8ddab593fa6aa8,0x1102111000,[.raw 2 0x3f5f57f 10 0x136020304012e020c04]⟩,⟨2,0x456de60f5ca1a8d8,0x1101001210011,[.raw 2 0x177ddf5 29 0x72b02de230420021e041a02164c134812020e4a0d02ed15013a020304]⟩,⟨2,0x3c7b6fabeff7cfad4,0x1101001211011,[.raw 2 0x177dd75 23 0x32b4623041d061c0a1922120a10140d78035513013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3275.length) := [(0x656312077b4dfe83a0,3,13),(0x39954a94410a51acb8,3,15),(0x39f5a06eb7613bd10,3,33),(0x5accba59454c2b850,3,38),(0x2347c7fe01f287ae4,3,41),(0xdf7131bb303bb974,3,42),(0x63515d7c62192ecac,3,57),(0x19737a260cbb78faee8,4,34),(0x44a436527dc62c2bc0,10,58),(0xb86251a1595873900,13,13),(0xf8d95381c95e1ca0,13,26),(0x18fc3f01bb59272238,13,36),(0x1479d310dfbc557f4,13,43),(0xa320f47640a4092a4,13,44),(0x2ff82e6199414c132c,13,48),(0xc9a84bfc748ad6b50,13,49),(0x49b2921907d763ed0,13,51),(0x7d23c1250d278276,14,43),(0x15805b583489225e0,14,51),(0x1c2c1cb434bf18e298,15,36),(0x14ad8b23efe48ea18,16,43),(0x1512ee6062e2c26a94,16,50),(0x33106714930213fd7c,16,51),(0x1c3cbb0ad6104bc12,17,43),(0x120da17550c268ae40,18,18),(0x27d91019fc3ae5784,18,43),(0x15064cecef1725980,18,54),(0x31fbf8ea6a03613e,19,43),(0x2d1b650a568268fc,21,43),(0x4efb1be556e2820670,22,36),(0x1350420fdc7d84da0,22,43),(0x2e891275aaed735c8,22,51),(0x110c6621faa9c06ae0,23,35),(0x3e794057a2c109bdd0,24,34),(0x50765365ad3f96b88,25,35),(0x42adfa90381c610420,25,36),(0x2d3ec95d6a6e33c0,25,43),(0x938a3a8718c953b58,25,48),(0x16542526e42e00f4b0,26,35),(0x128f29345495da460,26,36),(0x36f13b2e531f28330,26,48),(0xf6dbf2c55bdbbd14c,28,58),(0x130c25a1ba7cf9bda8,29,45),(0x159d133eb7af78f328,31,50),(0x15da48aaa13fff22d8,32,58),(0x8a4436e08bdc277f10,33,36),(0x16d68457002f92b240,33,44),(0x1ee7c36bc63a4fb330,33,45),(0x20e01a900ea27f1208,33,51),(0x1670e799dc94fb06c0,34,36),(0x35b7e1ff9346e9fa40,34,50),(0x682eb2a097b1276608,35,36),(0xe3ed163a028b910a,35,43),(0x3df72885fcfc9dae4,35,46),(0x31774fc0e104860724,36,57),(0x18d1017fd43f1ca3,39,43),(0x38bfe5c6fa6d7d9,43,43),(0x136e436aee6a8254,43,57),(0x90309efaaa2826e80,44,50),(0x9cdb524066fb12c6dc,44,51),(0x34d806ff98a5258ab8,45,53),(0x98eca303677c93ccb2,46,50),(0x4b0be2bf5fcb19a2c0,46,51),(0x127c45fd6675467352,46,53),(0x67baa5e48fb7f04968,48,58),(0x24583717778dad8e12,49,50),(0x599e02e0a70cdb7c0,49,51),(0x2620de1bcbb41e1584,50,58),(0x373801869dfb70e,53,53),(0x13a54840899c4776c6,54,54),(0x41bac5901e34ecfffa,57,57),(0x1dc780b52c0756c77a,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3275 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3275

namespace W113Vega13.C04.N3277
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3277
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3277.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x493a0bfa072b23718c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x139020304012c02]⟩,⟨2,0x213bf4394f5eeb6b72,0x1100100110200,[.raw 2 0x17df5ff 32 0x13902373b053a1932052d142c012b1928021f0c1c0c1802160a0e018c03501b]⟩,⟨2,0x23a2e11a7620ff7a8c,0x1100100111200,[.raw 2 0x17df57f 19 0x139020304193b1931192c012b19280126320d]⟩,⟨2,0x38617cf7cfbb8390d4,0x2011011000011,[.raw 2 0x3d75ff5 8 0x130020139020304]⟩,⟨2,0x98baad18ebee2973ee,0x2100100111100,[.raw 2 0x37df55f 8 0x139020304013002]⟩,⟨2,0x52121538f290a7e43a,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c020139020304]⟩,⟨2,0x76425ba0553f3d5f32,0x101201010011,[.raw 2 0x377ddf5 16 0x13a013601330132012c02240c013702]⟩,⟨2,0x60eb28f5fa9aec093c,0x10110100120,[.raw 2 0x3dd77df 25 0x3c3b19371e36192d012b32246e220c1d0c180e105515013a02]⟩,⟨2,0x53dbc6a3cef179ddf4,0x1101001011021,[.raw 2 0x177dd7d 25 0x13a023c3b19371e36192d012b32246e220c1d0c180e105515]⟩,⟨2,0x2d4c4de759b7a99ba6,0x110210000110,[.raw 2 0x35f7fd7 14 0x1330132012d0224080128020c04]⟩,⟨2,0x66a12a1a4ff4b93eba,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c040136020304]⟩,⟨2,0x4238d5a3b33734e27e,0x1110210001111,[.raw 2 0x15f7f55 12 0x1310224020b020308013602]⟩,⟨2,0x3914efc6a681d0f52c,0x1010010200110,[.raw 2 0x1df7fd7 38 0x132022402230601d73301d22d082b021f041e041d581c021b061a021954175812041103bd1b]⟩,⟨2,0x4238d5a3b33734e27e,0x1010010201110,[.raw 2 0x1df7f57 36 0x13202240223020308193b323904bf3604a633193102de2c092a01290182125a0d06eb15]⟩,⟨2,0x31165413667720a64,0x1110010200111,[.raw 2 0x15f7fd5 12 0x12e0222020c060136020304]⟩,⟨2,0x77e3f33337ef1acb24,0x1112010000111,[.raw 2 0x15f7fd5 10 0x131020b040136020304]⟩,⟨2,0x8e9bac020408b41778,0x1101210000,[.raw 2 0x3f5ddff 12 0x13602013a0137012e022208]⟩,⟨2,0x67449b2e2adaad94,0x110110000120,[.raw 2 0x35d7fdf 18 0x1330132012d022408013b013a012f022208]⟩,⟨2,0x1fb58b9e3d012042c0,0x110110001120,[.raw 2 0x35d7f5f 20 0x1330132012d022402030a013b013a0134022208]⟩,⟨2,0xf13cc482b58a34cd2,0x101101010021,[.raw 2 0x375ddfd 22 0x13a013601330132012c02240c013202240223020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3277.length) := [(0x129e3f2e162677a3134,3,13),(0x353fa1deb14156afbac,3,15),(0x4446203e826bff6c6c,3,41),(0x86530407c8b711f9fc,13,13),(0x44c85f55825f628f10,13,34),(0x213526cbc4035f12bb4,13,36),(0xa3b856f83b81319bac,13,49),(0x3c2e23c5604f8b29d5e,13,50),(0x38801a1a16c8ff5bf06,13,51),(0x16768378d227a94b2a4,13,58),(0xfac9bf96bf636d6026,13,59),(0x1af4bcfb5a3a19cd292,14,51),(0x5acb0da57bb88963ec,15,34),(0x278e434d33c17faffb8,16,36),(0x1f509a3a05beb6610a8,16,50),(0x3c975ca6d791352d71a,16,51),(0x2a5472aa03cb3fcba0,18,18),(0x38c3c1b057052f0f38,18,43),(0x6a1a3d9b066b6136bc,18,51),(0x2de207d28077a0b75f2,18,54),(0x175dfb49278116302a,21,50),(0x258c06ae7b895c0a6aa,22,59),(0xfd4babd3c9b9ad8378,24,34),(0xf5a302e8776bb47190,24,35),(0x11f5eae11e74dddabb2,24,48),(0x1b98235be3b0b65f83e,25,48),(0xa9eb7e7b0a5030a23e,25,50),(0x1d640eadf88e7d66750,26,34),(0x348cfdf7fbb5e508c2,27,51),(0xda303884cd30ad4ace,27,59),(0x26a9d0efe39b8709f0a,28,45),(0x43091872ec8c9f9fac,28,51),(0x287b168069d89034a0,29,44),(0x206e2e3a31dabb36b00,29,45),(0x2d2ae82ae0681396656,29,51),(0x14a7b8f9a222c1753e2,29,59),(0x11743f088b48246f9f4,30,50),(0x2a586c085fb0f8cc1a,31,45),(0xe17e0172611472288,31,50),(0x171430b2e05148bb2a,31,51),(0x8a80555ec0aff832a,31,59),(0x4130786c12a12f951e4,32,36),(0xb26d6fa971df95f1f2,32,45),(0x1a53230584657fc2c,33,36),(0x21bd0ce034211cd858,33,45),(0x6a2646ee7911e79f00,34,41),(0x59ebcc3395944556a6,36,41),(0xd37c40352f2ecdbc4,36,43),(0x288993b745c481f2b2,38,59),(0x3455bfb07fd27b960c,39,50),(0x1cc1ff1705262e1573,39,51),(0x241e51eaf629acc76d,39,59),(0x9b6019b5dff6e5d46,41,50),(0x5526d9101d70537161,41,59),(0x451531f413efdb0da,43,43),(0x4af869337ac87860f8,43,44),(0x4580b4175c697b2a18,43,45),(0x68e22cc09739ecbeb,43,48),(0x19aa092d61bf584776,43,50),(0x50a825fbffde04267d,43,55),(0x331535f64d200db443,43,57),(0x1d2dad114d601083b4,43,59),(0x197845b39295da4a8f7,45,45),(0x386ab2f2c9f963c81bc,51,51),(0xf59d4a0dc6d12ac6a9,53,55),(0x3ff9968614aa1cdc5ec,54,54),(0x16aeb78a1a0b1deaa26,57,57),(0x31c1d3fa1db7b8a23ec,58,58),(0x35ae3ee17923b98e8,59,59)]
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
theorem conclusion : AffineWireTree.Solves t3277 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3277

namespace W113Vega13.C04.N3278
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3278
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3278.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x642e226,0x1200100110100,[.raw 2 0x1fdf5df 8 0x13902012c020304]⟩,⟨2,0x144299b7,0x2100100111100,[.raw 2 0x37df55f 8 0x139020304013002]⟩,⟨2,0x171f110,0x2011011000011,[.raw 2 0x3d75ff5 8 0x130020139020304]⟩,⟨2,0x45802e9,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x47604f8,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c040136020304]⟩,⟨2,0x295454b,0x1110210000111,[.raw 2 0x15f7fd5 12 0x1310224020b060136020304]⟩,⟨2,0x22f056,0x1002100110100,[.raw 2 0x1fdf5df 12 0x1390132012806012c020304]⟩,⟨2,0x383ea52,0x1012010000111,[.raw 2 0x1df7fd5 25 0x13102193b0f3614332d2d012b05280a200a1708121e034115]⟩,⟨2,0x1f8663,0x1110010200111,[.raw 2 0x15f7fd5 12 0x12e0222020c060136020304]⟩,⟨2,0x80bf656,0x1110010201111,[.raw 2 0x15f7f55 12 0x13a0137012e022208013602]⟩,⟨2,0x47bf41,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13402012e020304]⟩,⟨2,0x13870ff,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x6ed8845,0x101201010011,[.raw 2 0x377ddf5 16 0x13a013601330132012c02240c013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3278.length) := [(0x14de57,0,0),(0x29b80b,0,1),(0x29bb71,0,2),(0x29b863,0,3),(0x29b74d,0,4),(0x29ba04,0,5),(0x29b561,0,6),(0x29b9f3,0,7),(0x29b6a4,0,8),(0x29b6ba,0,9),(0x29b993,0,10),(0x29b62f,0,11),(0x29ba6a,0,12),(0xff23cf82,0,36),(0x14d94d,1,1),(0x29bc63,1,2),(0x29b7c7,1,3),(0x29b468,1,4),(0x29ba8c,1,5),(0x29b9f2,1,6),(0x29bde1,1,7),(0x29b493,1,8),(0x29b4af,1,9),(0x29bd26,1,10),(0x29bd68,1,11),(0x29ba8c,1,12),(0x14d887,2,2),(0x29b7aa,2,3),(0x29bb6a,2,4),(0x29b536,2,5),(0x29b648,2,6),(0x29b507,2,7),(0x29bd8f,2,8),(0x29bd91,2,9),(0x29b51d,2,10),(0x29b565,2,11),(0x29b8ec,2,12),(0x14dc6c,3,3),(0x29b8d8,3,4),(0x29b889,3,5),(0x29b876,3,6),(0x29b818,3,7),(0x29b87d,3,8),(0x29b856,3,9),(0x29b82c,3,10),(0x29b84b,3,11),(0x29b881,3,12),(0x3488adaf,3,15),(0x232ac8b2,3,17),(0x1658cf19,3,21),(0x8f76b8,3,26),(0x908730a,3,32),(0x41f15ba1,3,33),(0xba50cf8f,3,46),(0x569752e8,3,49),(0x2371f139,3,51),(0x1ab94849,3,57),(0x14dbea,4,4),(0x29b9fa,4,5),(0x29b73b,4,6),(0x29ba22,4,7),(0x29b63d,4,8),(0x29b64d,4,9),(0x29ba24,4,10),(0x29bb40,4,11),(0x29baf5,4,12),(0x1160897ed,4,34),(0x5d7f5e7,4,45),(0xf30e8bc5,4,48),(0x14df25,5,5),(0x29b6d8,5,6),(0x29b3c8,5,7),(0x29baf6,5,8),(0x29bb0d,5,9),(0x29b3ea,5,10),(0x29abb8,5,11),(0x29b717,5,12),(0x14de25,6,6),(0x29b8a5,6,7),(0x29b8a3,6,8),(0x29b8a8,6,9),(0x29b89e,6,10),(0x29b88a,6,11),(0x29b416,6,12),(0x14da7b,7,7),(0x29bb4f,7,8),(0x29bb3d,7,9),(0x29b509,7,10),(0x29b687,7,11),(0x29b4d9,7,12),(0x14da40,8,8),(0x29b47e,8,9),(0x29bb95,8,10),(0x29bafb,8,11),(0x29b848,8,12),(0x14da54,9,9),(0x29bb79,9,10),(0x29bafd,9,11),(0x29b842,9,12),(0x14da99,10,10),(0x29b69c,10,11),(0x29b4f2,10,12),(0x158cfe195,10,51),(0x14e1fb,11,11),(0x29b76a,11,12),(0x12ebab54c,11,51),(0x14e15d,12,12),(0x1648a42,14,43),(0x575f8fa,15,36),(0xe5afa3,16,43),(0x4feb87,17,43),(0x1ec3d5f,18,43),(0x2f0a9c8,18,50),(0xf723d4,21,36),(0x1715f0,22,43),(0x42049d,23,29),(0x21a00a,23,36),(0x650cd2b,23,50),(0x268003ec,24,34),(0x1a88d356,24,36),(0x3a9f9d54,26,36),(0x5a1b5a02,32,36),(0x2b6431b,32,55),(0x1e985087,33,34),(0x5776fd6,33,35),(0x2b67b9,33,43),(0x93a28d,33,44),(0x4e2cb4d9,33,45),(0x36a3564,33,48),(0x2178acf,33,55),(0x445491d6,34,53),(0x123341405,35,48),(0x7bed273f,35,50),(0x1201fd4e3,36,46),(0x52f2d9f9,36,51),(0x433c8176,36,55),(0x88503cff,36,57),(0xb3b26,42,43),(0x1176e7,43,43),(0x319a6f6,43,49),(0x50b1040,43,51),(0x454ad5,43,55),(0x27fdd05,43,57),(0xac12ea,43,59),(0x1e5c38b5,44,50),(0x2bd38466,44,51),(0xde4ad08,44,53),(0x78230fd9,45,50),(0x4440fd2a,45,51),(0x30c88cf1,46,49),(0x5d0c3cb1,46,50),(0x23d531a5,48,49),(0xbede231,48,51),(0x1f18f7c8,49,53),(0x705f6904,50,55),(0x1a989907,51,55),(0x700a8a4a,51,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2dc5c1,![3,3,-1,0,2,-2,-3,3,-2,-2,1,4,2]),(49774,![32,32,-32,0,23,-40,6,-37,30,30,-33,-13,4]),(0x861a0,![6,0,-8,0,-4,16,6,-1,9,9,1,-40,-30]),(0x5cba57,![40,15,-5,0,-1,-12,-3,9,-4,-4,10,4,-6]),(0x21e3d4,![8,-17,14,0,6,18,14,-12,-12,-12,-8,31,-40]),(0x78c68,![13,-7,16,0,5,-40,-1,-17,13,13,-14,24,33]),(0x62e6b,![40,3,13,0,4,14,-1,12,-33,-33,17,10,27]),(0x400c5,![8,34,-32,0,-3,-17,40,-4,-5,-5,-6,-13,10]),(0x6910eb,![3,2,0,0,2,-4,-2,0,-1,-1,0,4,4]),(0xedb8f,![32,20,-3,0,24,-40,-22,-3,-6,-6,3,40,37]),(0xd5c04,![8,36,-40,0,12,-5,-3,-7,12,12,-6,-24,-15]),(0x1101ba,![27,-3,7,0,5,34,-19,-7,-9,-9,-7,-39,40])]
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
theorem conclusion : AffineWireTree.Solves t3278 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3278

namespace W113Vega13.C04.N3279
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3279
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3279.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,3568,0x1011012000011,[.raw 2 0x1d77ff5 10 0x1300201350133012f06]⟩,⟨2,1779,0x211011000010,[.raw 2 0x3d75ff7 8 0x12d020133020c04]⟩,⟨2,6557,0x110012000110,[.raw 2 0x35f7fd7 10 0x1350201330130012f06]⟩,⟨2,0x22aa8,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,22251,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c040136020304]⟩,⟨2,27836,0x1110012001111,[.raw 2 0x15f7f55 10 0x12e020c020306013602]⟩,⟨2,91877,0x100102111100,[.raw 2 0x37df55f 10 0x1350133012f06013002]⟩,⟨2,7696,0x1012010000110,[.raw 2 0x1df7fd7 21 0x1320219371e33052d052801270a1c0a1702123c11]⟩,⟨2,77342,0x1012010000111,[.raw 2 0x1df7fd5 10 0x131020133012f012d06]⟩,⟨2,60508,0x1012010001111,[.raw 2 0x1df7f55 10 0x1310203040136020b04]⟩,⟨2,57515,0x1112010000111,[.raw 2 0x15f7fd5 10 0x131020b040136020304]⟩,⟨2,0x41486,0x101001010021,[.raw 2 0x377ddfd 21 0x1370205321424022002190216021402100a030f11]⟩,⟨2,93945,0x1101210000,[.raw 2 0x3f5ddff 12 0x13602012e0222020c020308]⟩,⟨2,0x1d8d7,0x100100111120,[.raw 2 0x37df55f 27 0x373728361433022b1e241e220221021a12100e0f64034b17013002]⟩,⟨2,18688,0x1101001010021,[.raw 2 0x177ddfd 18 0x137020c040135013201280224022202030c]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3279.length) := [(4257,0,0),(7581,0,1),(7556,0,2),(8292,0,3),(8494,0,4),(8292,0,5),(8284,0,6),(8361,0,7),(8278,0,8),(8293,0,9),(8326,0,10),(8288,0,11),(8298,0,12),(0xb1cc4,0,13),(0x2748b7,0,45),(4157,1,1),(8381,1,2),(8366,1,3),(7653,1,4),(8384,1,5),(8431,1,6),(8216,1,7),(8366,1,8),(8408,1,9),(8294,1,10),(8301,1,11),(8289,1,12),(4241,2,2),(8368,2,3),(7478,2,4),(8393,2,5),(8434,2,6),(8111,2,7),(8355,2,8),(8399,2,9),(8197,2,10),(8338,2,11),(8356,2,12),(4038,3,3),(8286,3,4),(8063,3,5),(8057,3,6),(8132,3,7),(8064,3,8),(8050,3,9),(8084,3,10),(8090,3,11),(8098,3,12),(0x65e33,3,16),(0x72576,3,18),(0x1563f3,3,31),(0x537a7,3,32),(0x42c8e,3,35),(0x1142ea,3,37),(41808,3,39),(0xe4e35,3,51),(0xa1401,3,53),(4640,4,4),(8108,4,5),(8070,4,6),(8739,4,7),(8160,4,8),(8165,4,9),(8694,4,10),(8078,4,11),(8038,4,12),(0x187d6e,4,45),(0x897d2,4,51),(0x1f5cb5,4,55),(4068,5,5),(8100,5,6),(8044,5,7),(8108,5,8),(8087,5,9),(8013,5,10),(8060,5,11),(8056,5,12),(4031,6,6),(8039,6,7),(8087,6,8),(8056,6,9),(8018,6,10),(8090,6,11),(8114,6,12),(4167,7,7),(8094,7,8),(8062,7,9),(8315,7,10),(7995,7,11),(7933,7,12),(4054,8,8),(8103,8,9),(8066,8,10),(8087,8,11),(8085,8,12),(4031,9,9),(8016,9,10),(8082,9,11),(8050,9,12),(4148,10,10),(7979,10,11),(7928,10,12),(8541,10,23),(0x41de1,10,51),(67422,10,55),(4144,11,11),(8374,11,12),(67332,11,36),(4226,12,12),(0x5d440,13,51),(13481,14,36),(0x8b787,15,48),(0xbd078,15,51),(0x2c24c,16,36),(4871,16,43),(93511,16,50),(0x27c04,16,51),(0x3a973,18,35),(42024,18,43),(0x4ab12,18,50),(93010,20,35),(0x1c512,22,35),(0x62050,22,36),(0x1736f4,22,50),(0xc5d7f,22,51),(22502,24,35),(86509,26,36),(0xd08fb,27,36),(0xeb30e,31,35),(0x95c81,31,50),(0x7649c,31,51),(902,32,43),(0x84fa6,32,45),(0x206c8,33,36),(1639,33,45),(0x7a801,33,51),(0x1f5360,34,35),(0x5e875,34,40),(5761,34,43),(0x1fee83,34,51),(0xc98da,34,54),(29326,35,39),(0xd64d3,35,40),(25385,35,43),(0x19e44,36,39),(70735,36,42),(4117,36,43),(0x249140,36,46),(36558,36,51),(18527,37,43),(503,39,43),(28193,43,50),(4640,43,53),(0x271fd9,44,48),(75484,45,49),(0x763b6,50,50),(0x3830d,50,51),(0x474b92,50,53),(0x2722a7,51,53),(0xf8180,53,53),(0xb30dd,53,55),(0x319ff,54,55),(0x3a509,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(5663,![0,0,1,0,-4,1,1,-2,0,0,-2,1,2]),(498,![1,0,-8,0,40,-7,-7,20,-4,-4,19,-13,-18]),(1561,![0,8,6,0,-20,17,7,0,9,9,-2,-30,-40]),(35963,![1,2,-2,0,2,-4,-1,-2,3,3,-3,-1,0])]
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
theorem conclusion : AffineWireTree.Solves t3279 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3279

namespace W113Vega13.C04.N3282
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3282
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3282.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,17839,0x112011000011,[.raw 2 0x35f5ff5 11 0x12c021935012b01261907]⟩,⟨2,0x2fa54,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1935012b01261907012c02]⟩,⟨2,0x32ab6,0x1012011000011,[.raw 2 0x1df5ff5 15 0x1300219351933192d012b0126190b]⟩,⟨2,0x4a919,0x10110201100,[.raw 2 0x3dd7f5f 27 0x13702072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,93148,0x1110010200110,[.raw 2 0x15f7fd7 12 0x13202240223020b08012802]⟩,⟨2,70350,0x1112010000110,[.raw 2 0x15f7fd7 8 0x132020b04012802]⟩,⟨2,0x1a69c,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,2344,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3282.length) := [(2030,0,0),(4111,0,1),(3977,0,2),(3984,0,3),(4106,0,4),(4086,0,5),(3912,0,6),(4185,0,7),(3917,0,8),(4005,0,9),(4029,0,10),(3943,0,11),(3983,0,12),(2070,1,1),(3665,1,2),(4096,1,3),(4460,1,4),(4124,1,5),(3742,1,6),(4462,1,7),(4044,1,8),(3771,1,9),(3973,1,10),(4047,1,11),(3748,1,12),(2033,2,2),(4086,2,3),(3702,2,4),(3876,2,5),(4364,2,6),(3493,2,7),(4375,2,8),(4068,2,9),(4022,2,10),(4311,2,11),(4132,2,12),(1988,3,3),(0x404cf0,3,4),(4015,3,5),(3999,3,6),(4062,3,7),(3956,3,8),(4047,3,9),(4012,3,10),(3945,3,11),(0x308f25,3,12),(0x107793,3,15),(0x8678c,3,26),(0x12905f,3,32),(0x3382b,3,33),(0xedcf8,3,35),(0x11ec6a,3,48),(0x3d9339,3,49),(0x25d0a5,3,53),(2285,4,4),(4232,4,5),(3482,4,6),(4930,4,7),(3706,4,8),(3806,4,9),(4006,4,10),(3741,4,11),(3779,4,12),(0x1ee2be,4,36),(2064,5,5),(3830,5,6),(4382,5,7),(3903,5,8),(3975,5,9),(4040,5,10),(3927,5,11),(3969,5,12),(2230,6,6),(3242,6,7),(4174,6,8),(4250,6,9),(4058,6,10),(4159,6,11),(4257,6,12),(2626,7,7),(3656,7,8),(3689,7,9),(3963,7,10),(3685,7,11),(3648,7,12),(0x85afb8,7,35),(2027,8,8),(4098,8,9),(3975,8,10),(4019,8,11),(4109,8,12),(2090,9,9),(4056,9,10),(4089,9,11),(4181,9,12),(2009,10,10),(3989,10,11),(4056,10,12),(74143,10,36),(2002,11,11),(4086,11,12),(2091,12,12),(0x2d65a,12,43),(0xf55fc,12,45),(0x1928d5,12,54),(0x31767,13,13),(0xaf978,13,36),(0x470b7,13,49),(0x6b788,13,50),(0x413ac,13,51),(0x32540,13,53),(0x3b9ae,13,54),(63164,14,51),(10121,15,43),(0x38c4e,15,46),(0x35b27,15,51),(0x2b700,16,51),(30386,17,43),(37472,18,18),(94663,18,32),(43371,18,43),(0x66c9b,18,53),(0x5cb95,18,54),(24234,19,43),(56627,19,51),(232,21,43),(0x89aa9,23,53),(0x1d85e,24,35),(0x9fd92,25,53),(31361,26,43),(0x2690d,28,36),(99628,29,36),(0x28018,29,51),(16904,31,43),(0x1d287,32,36),(0x338db,32,40),(0x53274,32,53),(0x2cf13,32,54),(20604,32,55),(0x17bfa4,33,36),(2525,33,43),(0x97723,33,45),(0x84820,33,55),(0x5ce2d,34,46),(0x4187ed,35,36),(0x26151d,35,45),(0x225473,35,46),(0x182f94,35,50),(0x86329,35,54),(84055,35,55),(0x101f91,36,49),(0x453d75,36,50),(0x8d77c,36,53),(0x310562,36,55),(11548,42,51),(12933,43,46),(18720,43,51),(4600,43,54),(0x70096,45,48),(67297,45,49),(0xc4f93,45,50),(45779,45,53),(0x42df3,46,50),(0x5556c,49,51),(0x22788c,50,50),(0x1b1e73,50,51),(0x28acb2,50,55),(0xb1e62,51,54),(0x11c788,53,54),(0x56987,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(363,![5,18,-15,0,28,10,-25,40,-12,-12,-2,-10,-13]),(0x208c2,![4,-1,2,0,0,0,0,0,-1,-1,3,-3,-1])]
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
theorem conclusion : AffineWireTree.Solves t3282 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3282

namespace W113Vega13.C04.N3284
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3284
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3284.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x28789,0x1012011000011,[.raw 2 0x1df5ff5 15 0x1300219351933192d012b0126190b]⟩,⟨2,0x31639,0x112011000011,[.raw 2 0x35f5ff5 11 0x12c021935012b01261907]⟩,⟨2,0x2038c,0x1012010000111,[.raw 2 0x1df7fd5 10 0x131020133012f012d06]⟩,⟨2,85173,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1935012b01261907012c02]⟩,⟨2,46243,0x1101001010021,[.raw 2 0x177ddfd 39 0x1370207cf3803a932152b01290ed3240ed32201be2001b91e051b01be1805150f14140f0baa1b]⟩,⟨2,0x23018,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x1c43a,0x10110101120,[.raw 2 0x3dd775f 39 0x7cf3803a932152b01290ed3240ed32201be2001b91e051b01be1805150f14140f0baa1b013702]⟩,⟨2,0x1ab48,0x1010010201110,[.raw 2 0x1df7f57 16 0x1320224022302030801340133012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3284.length) := [(1768,0,0),(3947,0,1),(3561,0,2),(3237,0,3),(3509,0,4),(2716,0,5),(3200,0,6),(2835,0,7),(2736,0,8),(2699,0,9),(3709,0,10),(3530,0,11),(4071,0,12),(0x18c2b9,0,45),(0x4146e,0,51),(1792,1,1),(3486,1,2),(3288,1,3),(4356,1,4),(2436,1,5),(2655,1,6),(2250,1,7),(2396,1,8),(2474,1,9),(3048,1,10),(2593,1,11),(2826,1,12),(1656,2,2),(3636,2,3),(4332,2,4),(2509,2,5),(2635,2,6),(2632,2,7),(2477,2,8),(2536,2,9),(2738,2,10),(2735,2,11),(2736,2,12),(1453,3,3),(2076,3,4),(3326,3,5),(3361,3,6),(2636,3,7),(3356,3,8),(3308,3,9),(3456,3,10),(3327,3,11),(3432,3,12),(0x47dce,3,25),(0x26319f,3,46),(1556,4,4),(2873,4,5),(2997,4,6),(2580,4,7),(2883,4,8),(2874,4,9),(3494,4,10),(2773,4,11),(3098,4,12),(1840,5,5),(3428,5,6),(3951,5,7),(3680,5,8),(3681,5,9),(3034,5,10),(3401,5,11),(3077,5,12),(1737,6,6),(3457,6,7),(3430,6,8),(3425,6,9),(3455,6,10),(3582,6,11),(3611,6,12),(1896,7,7),(3966,7,8),(3953,7,9),(3046,7,10),(2965,7,11),(2522,7,12),(0x480b13,7,50),(0x6672a,7,51),(1845,8,8),(3681,8,9),(3029,8,10),(3406,8,11),(3087,8,12),(1841,9,9),(3035,9,10),(3376,9,11),(3076,9,12),(1950,10,10),(3737,10,11),(4230,10,12),(0x67a957,10,56),(1792,11,11),(3871,11,12),(2257,12,12),(0x16aa45,13,35),(0x17b827,13,36),(0x10ce91,13,50),(0xad074,13,51),(46401,13,56),(0x3b74f,14,50),(0x67c79,14,51),(0xe8634,15,35),(0x137dc7,15,36),(0x5bd16,15,50),(0x9a454,15,51),(0x76a89,15,56),(0x2383e,16,50),(1745,17,43),(0x39112,19,56),(83483,20,36),(35831,20,56),(0x525ca,21,36),(46584,21,56),(0x1308db,22,36),(46326,22,43),(0x43825,22,56),(0x8a551,23,35),(18057,24,43),(0xe67e3,24,53),(17654,25,32),(0x282ad,25,45),(0xac7c4,25,51),(0x4360a,25,53),(0x3be58,25,56),(0x2b0ca,26,35),(0x4eff8,26,36),(0x6e246,26,50),(0x35364,26,56),(0xc7948,27,36),(0x1ba29,28,56),(0x3f425,30,36),(0xe7c46,31,51),(37532,32,43),(0x5755e,32,54),(0xb43c0,33,36),(0xb7fc7,34,46),(0x1134ce,34,54),(0xd6344,35,37),(61204,35,42),(0x7963f,35,44),(0x38846,35,46),(73160,35,48),(0x2203be,35,51),(65100,35,54),(22882,36,38),(63607,36,41),(0x879a2,36,50),(91,39,43),(0x68a45,40,53),(132,42,43),(1635,43,43),(4847,43,50),(77181,43,52),(19209,43,53),(58767,43,54),(0xd0d14,45,46),(33793,45,48),(0x4a512,45,55),(0x211a60,46,50),(41486,46,51),(0x1b2b6,50,50),(0x4dddf,50,54),(51308,51,54),(0x1e52e1,53,54),(0x12c24a,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(313,![34,15,2,6,18,-20,2,-29,-20,-20,30,18,40]),(971,![20,9,-6,-26,40,-7,-6,6,-7,-7,12,-7,-6]),(2124,![4,1,0,-1,-2,-1,0,-3,-1,-1,2,3,3]),(168,![2,22,-8,15,40,-19,-8,16,-19,-19,3,19,18]),(1001,![40,3,-1,-38,11,-4,-1,-24,-4,-4,29,1,2])]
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
theorem conclusion : AffineWireTree.Solves t3284 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3284

namespace W113Vega13.C04.N3286
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3286
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3286.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 33 → CachedRows.Data := ![⟨2,0xe49759afb29e0bd95c09b2e,0x1012010000111,[.raw 2 0x1df7fd5 28 0x131024b3941360533502d032b46281e20041e1e1d0418241201a017]⟩,⟨2,0x87c5adcae27844112e68872,0x1011010000210,[.raw 2 0x1d77ff7 23 0x132021e33142e012b0c20021f02190a170a12020e3713]⟩,⟨2,0x7e5d5205b0a812a6eb5bbe0,0x1112010000110,[.raw 2 0x15f7fd7 8 0x132020b04012802]⟩,⟨2,0x5fb1f47cd65f346b9629966,0x2011011000011,[.raw 2 0x3d75ff5 8 0x130020138020304]⟩,⟨2,0x22db70863fe95dffdeb54be,0x1001020111001,[.raw 2 0x1f7f57d 29 0x139013301300601962e02ac2d112b05291126078424321f3c1b05d511]⟩,⟨2,0x9dd19dd3a0571b76238fe2,0x1200100111100,[.raw 2 0x1fdf55f 8 0x138020304012c02]⟩,⟨2,0x2ca7819f2b7aec845ed6dc0,0x1001020111000,[.raw 2 0x1f7f57f 26 0x13902502e012b012a01296e240a210a1f201b0a170a0f01b915]⟩,⟨2,0x13daa1e228486b631956d572,0x1001010121000,[.raw 2 0x1f7777f 23 0x1390219381931192e012b012914210a200a1d0a174b13]⟩,⟨2,0x3f17d332f9e25530080ec6a,0x1011020000110,[.raw 2 0x1d7ffd7 27 0x132020a390a33052e052d052c14240220021f0219021702120f17]⟩,⟨2,0x1ff95e68d6988acc2c6ce3a,0x102100111100,[.raw 2 0x37df55f 15 0x19351933192d012b0126190b013002]⟩,⟨2,0x9641283d51fe454d4f07f2,0x1001200111001,[.raw 2 0x1f7f57d 25 0x1350201962e02ac2d112b05291126078424321f3c1b05d511]⟩,⟨2,0x522ed9bf3cbe1fa417566e,0x100120111100,[.raw 2 0x37df55f 34 0x19139323801fa332d2e01c82d022b01be2414202a1f16193c18160f02ac19013002]⟩,⟨2,0x25f52e9ef5f5c3477147842,0x112010001111,[.raw 2 0x35f7f55 12 0x1330132012c020308013402]⟩,⟨2,0x155dbb4d634a03a68819acc,0x2101111001,[.raw 2 0x3fdd57d 8 0x128020132020b04]⟩,⟨2,0x12495232d37550883da663f2,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13402012e020304]⟩,⟨2,0x9732beaca766c6e80c3df1e,0x1100100121100,[.raw 2 0x17df75f 29 0x13802030450391e311930322e012b192832240c20021f161d02193717]⟩,⟨2,0xbf1e840865f8a76e5efde3e,0x1201111001,[.raw 2 0x3f7d57d 10 0x1280201320224020b06]⟩,⟨2,0x75171e67605339fb2dcd8f2,0x100100111120,[.raw 2 0x37df55f 25 0x143905370f33012b0a240220041e061d021204101915013002]⟩,⟨2,0x61c1edff04f3c7eddf5f3fe,0x1010010201110,[.raw 2 0x1df7f57 16 0x1320224022302030801340133012c06]⟩,⟨2,0x547a3ef850eeaeae6ed492,0x100100211101,[.raw 2 0x37dfd5d 36 0x1330201963902ac3404d83001962d062b012902de2301fa223c203c1e0a143c1004f119]⟩,⟨2,0xaa20364e0426958db746f38,0x1101001020011,[.raw 2 0x177dff5 27 0x13702143905330f3205310a2e0a281e240a220620021f021d0f17]⟩,⟨2,0x56969aaf36866e8207f0cbc,0x1101001010021,[.raw 2 0x177ddfd 41 0x1370203a93903a93202de2d102b01290390280c8e2406a02201a02001aa1f141e0a1d01a01606b91b]⟩,⟨2,0x34c2ab06c8d75a95ad167b0,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x101eedfc05bd2eb42c06c6c,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013402]⟩,⟨2,0x375f0ff96855fbbe5d39ba,0x1110210000110,[.raw 2 0x15f7fd7 10 0x1320224020b06012802]⟩,⟨2,0xae1c5b23983f3074a4cb498,0x110210001110,[.raw 2 0x35f7f57 18 0x1330132012d022402030a01340133013006]⟩,⟨2,0x152b6a2c901c17b05826cc1e,0x1001010211000,[.raw 2 0x1f77d7f 35 0x1390232384b30642e102b102a04d82403902332210a2001961c0a1614120a10048d1b]⟩,⟨2,0x3d973e165b94d4b9f683560,0x210011000111,[.raw 2 0x3df5fd5 12 0x12e0201380135012d020308]⟩,⟨2,0xffee5e865ebaca9da8db8,0x110021000111,[.raw 2 0x35fdfd5 21 0x12e020a390535052d0a24021d0418021702101411]⟩,⟨2,0xd818f4b834f7dda8e0f0a0,0x110011000211,[.raw 2 0x35f5ff5 11 0x12e021935012b01261907]⟩,⟨2,0xfba2ef701c82ee8910c190,0x1011010100020,[.raw 2 0x1d777ff 37 0x1350132012d022402230a0f3905380f3705340a33012b062102200c1f021d041702122319]⟩,⟨2,0x3ae56ae25f59cee280655c4,0x1001001110021,[.raw 2 0x1f7d5fd 39 0x323755350f345530042b1e240182231c20061d22190813061201b91901330132012d022402030a]⟩,⟨2,0xf11a18b6b1083f610039ab4,0x1010010101120,[.raw 2 0x1df775f 22 0x13202240223020308013701330132012d012802240c]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3286.length) := [(0x961c634332223be511d1198,13,13),(0x40a082813f91aa53e4b643e,13,43),(0x1d5c24783470831e63a13d2,14,43),(0x24b43fb1dd1b7df24961d6b4,14,44),(0x733768708b348b4d2e61126,14,45),(0x129a32144c50f0bb1c1d46f8,15,15),(0x236cf8c8363a6b5ead8748d8,15,22),(0xe234443a55f9bf4e36ff4,15,33),(0xc59d41fcb94084c69e68bac,16,31),(0x25bf049d4b0598e3943df44,16,33),(0x1a8cca88c4aca9179b83320,16,43),(0x2fff22641118c4cfc017b05e,16,51),(0x88f78afec5ada2ad17de50a,17,56),(0x48c60ee906046bf78cf6ddc,18,18),(0x7faf936b57bac44e1ec10e,18,43),(0xee2fa9d4e24198608a1540c,18,52),(0x51097f07fa57aaee94da970e,18,56),(0x19bfb45cf317f7f36c99924,19,43),(0x1ab2dda561a7f3a5f6e669d4,19,56),(0x43428647d928490741e53a8,20,32),(0x2e797b9fcbb8d0a4f354ebf0,20,35),(0x14ced1dd5d58bde55596604,21,22),(0x8e252b83eed0db7243d4608,22,25),(0x358ad3d87e49f32d7b8903c,22,43),(0x18f06df61123e9d81948ea04,24,56),(0x5f27f5d81abf80a7bb2c3054,25,53),(0x2180d0337a4586b1ac69a6b4,25,57),(0x1c4ac4783c2f392eb589089c,26,48),(0x107d0d86d923d6b424c23864,29,32),(0x1c5bee6160b0ba6a1ce16d0,29,41),(0x1161ff74e23ebbf2bdea15d6,29,45),(0x534775a4819263740c50c06,29,55),(0x60fc03e7615adfdfab34584,31,31),(0x14b4d0569ed31d4637ddf57a,31,46),(0x289ac2b41abc99f909c704e,32,43),(0x9d17c8f468463cafc279638,33,33),(0x3f9ed305c644c9807fd4cc,33,43),(0x82a4421ce535b2b03e4cab2,35,38),(0x466e32e47308ee5c6297262,35,41),(0x2e1c3fa87b590dc2c5941a,36,38),(0x1c380652ebbbfc6b2e9a64ca,36,39),(0xa005d7769124a9e085d20a,38,48),(0xc7629768f0f2df02c7fb10,38,53),(0x6e41444d85e647e4cc3002,39,43),(0x12ebbe2a2223e68adec95f0,39,44),(0x13cc04b03c2695900a6e952,39,45),(0x6a774f8c4029e4689960edd,39,46),(0x1267d8f65443c0e4403a2c87,39,57),(0x98040624e0392abf3cd3cbe,40,42),(0x20d65062b5638979def40c,41,53),(0x13c4887d6b2cfd177fb4a1,42,42),(0x4db85682185b303b7f59618,42,45),(0xb096df85861dea413fa9ec8,42,50),(0x264d81db0a720621c2144bf,42,52),(0x3caa9617ea0a5c8d3914e04,43,50),(0x1af7a252ea7ad2bc1107f37,43,52),(0x190b87cd05075f062ec3ad7,43,55),(0x9c6e5faa385bcdd3f7e3db8,43,56),(0x238b1d423143d8b18c603b70,55,55)]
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
theorem conclusion : AffineWireTree.Solves t3286 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3286

namespace W113Vega13.C04.N3290
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3290
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3290.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 35 → CachedRows.Data := ![⟨2,0x6098939ee5e3934abb36b8a,0x112001000011,[.raw 2 0x35fdff5 28 0x13c0135012d06012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x27e0ad03b99b61cc198fe1c,0x211001000011,[.raw 2 0x3d7dff5 27 0x13c0135012d060a3b0a370f360a330a24021d04190618080f2313]⟩,⟨2,0x397c456ccb0a3d3ee035ebe,0x111002000011,[.raw 2 0x357fff5 25 0x13c0135012d06053c053b0a2402200219041802170a0c0a11]⟩,⟨2,0x1e6a8b8db31ed81c8bfe76a,0x110201000110,[.raw 2 0x35fdfd7 33 0x3c3c1936143505341932142f282d012b50240a20021f0a1d0618461b0135020704]⟩,⟨2,0x2954d83a2fa13a2a2b9a4d4,0x110210000110,[.raw 2 0x35f7fd7 25 0x1330132012d022408053c0a350a2f0221041702150212190f]⟩,⟨2,0x233f80e5faf3bdc559837f4,0x110210001110,[.raw 2 0x35f7f57 31 0x13b013501330132012d02240c0f3c053805350f3405310a22021d08171911]⟩,⟨2,0xd0b29de3de6f3a0e6ebd10,0x110001000211,[.raw 2 0x35fdff5 24 0x13c02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x61ac612ac23e7b91bafc668,0x210001000111,[.raw 2 0x3dfdfd5 29 0x13c020a3b14370f36323514333c2d142404190a18021702100c0f3719]⟩,⟨2,0xd6112f71172b2b7545cbb0,0x1110200000110,[.raw 2 0x15fffd7 20 0x13c013b013802350132012d02240e0128020704]⟩,⟨2,0x15a8a23b636f61f7781c1c,0x1001010100120,[.raw 2 0x1f777df 41 0x193c1e36143505341e32192d012b0a280a24142314220a190818321b013c013b0235012d022402040c]⟩,⟨2,0x93b5b09d3d8816f5faa24e,0x1000112111100,[.raw 2 0x1fd755f 25 0x53c053b0a2402200219041802170a0c0a11013c0135012d06]⟩,⟨2,0x2776fa106dc2174e37c2540,0x100102111100,[.raw 2 0x37df55f 10 0x13b0138012806013002]⟩,⟨2,0x813e966e931c450eb3e792,0x1112010000110,[.raw 2 0x15f7fd7 25 0x53c0a370a360a331e320f2d021d02160212040f1e15012802]⟩,⟨2,0x28fa063776073e5388fd73a,0x1001010101120,[.raw 2 0x1f7775f 41 0x4b3b0a3755360182352d32142f552d062b6e2308190c181217141601b41b013c0135012d022402040a]⟩,⟨2,0x14ba3b43a6aff6dcf4244ca,0x211001010011,[.raw 2 0x3d7ddf5 12 0x13c0135012d020408013602]⟩,⟨2,0x1969dc6d51d4c508e25ad72,0x1010010200110,[.raw 2 0x1df7fd7 38 0x132022402230601d73301d22d082b021f041e041d581c021b061a021954175812041103bd1b]⟩,⟨2,0x1df4805cc0c201b6968c1b6,0x1011010000211,[.raw 2 0x1d77ff5 10 0x13102013b0138012806]⟩,⟨2,0xd5c620c3cb62e19391ed3e,0x1012010000110,[.raw 2 0x1df7fd7 34 0x1320201d73301d22d082b021f041e041d581c021b061a021954175812041103bd1b]⟩,⟨2,0xecbbd9d4348dade227eaf8,0x110101001021,[.raw 2 0x35ddf7d 29 0x13c013b0235012d02240a0d2b0729012602ac230a1a78183c0d02c50f]⟩,⟨2,0x1a1e649258b3b7082e04adc,0x110101011021,[.raw 2 0x35ddd7d 41 0x13c013b0235012d022402040c193c1e36143505341e32192d012b0a280a24142314220a190818321b]⟩,⟨2,0xbcabf38c26b180654e4e9e,0x1001010110021,[.raw 2 0x1f775fd 39 0x13a0135012d022402230a3c3c413b193655351932192f282d012b50240a20021f0a1d0618461b]⟩,⟨2,0x6b8d67d0347beb40b34dc4,0x1001210110100,[.raw 2 0x1f775df 35 0xf381e340f31232e0a2c0a241e22061d02191e18020f4117013c013b0235012d02240a]⟩,⟨2,0xcfd08499a8116dc57859a,0x1001010111021,[.raw 2 0x1f7757d 41 0x13b013a0235012d022402230c3c3c1936143505341932142f282d012b50240a20021f0a1d0618461b]⟩,⟨2,0x20c8551dd30148dfbc8561e,0x2100100110100,[.raw 2 0x37df5df 10 0x13802013b0135013006]⟩,⟨2,0x24cfac18f45703de1f84980,0x110001001211,[.raw 2 0x35fdf75 31 0x13c013b0135060f381e340f31232e0a2c0a241e22061d02191e18020f4117]⟩,⟨2,0x3759bcc63aa662bd6f68e0,0x110201001011,[.raw 2 0x35fdf75 35 0x13c013b0235012d02240a0f381e340f31232e0a2c0a241e22061d02191e18020f4117]⟩,⟨2,0x3b0c1b099ea044efbc3aa02,0x1001010210011,[.raw 2 0x1f77df5 35 0x13a0135012d022402230a043c013b0436043503320130032d03280424022302200517]⟩,⟨2,0x64912d052ef5ca74d9e46a,0x110101201100,[.raw 2 0x35ddf5f 35 0x43c013b0436043503320130032d03280424022302200517013a0135012d022402230a]⟩,⟨2,0x535639b269b3e777702b476,0x110102000011,[.raw 2 0x35dfff5 27 0x13c0135012d022408053c053b053705320a230220041804170a11]⟩,⟨2,0x33faaee5e8645527a74cfc,0x1100200110100,[.raw 2 0x17ff5df 16 0x13802013b01350131012d012802240c]⟩,⟨2,0x74b0308362beb30a4d39da,0x1100110201100,[.raw 2 0x17d7f5f 20 0x13602013c01350132012d012802240223020410]⟩,⟨2,0x33faaee5e8645527a74cfc,0x1110100000120,[.raw 2 0x15dffdf 30 0x13c013b013802350132012d02240e013b013a0135012d0128022402230e]⟩,⟨2,0xd507fc0a9a90a8ca22a6,0x1010010100120,[.raw 2 0x1df77df 35 0x1320224022306283b1e3737351433232d012b0a281e24061f0a1d061804170212371b]⟩,⟨2,0xf71da1c82d634eec1e398a,0x11001010211,[.raw 2 0x3d7ddf5 12 0x13c01320128020408013602]⟩,⟨2,0xc8edc049b67ee6492c4360,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3290.length) := [(0x5a4df246e2770953af61ef8,13,13),(0x26bb5e34fbf6620516b6424,13,33),(0x3720f2f6129b795a4cc6ba6,13,60),(0x7f323752ea6a5aa01cf6228,15,16),(0x3b8ce54c0c4fbc91b573b0,15,22),(0x6b4dc54250cb9b960b2a188,15,31),(0xa062a35db5bba75dbe4ba8,15,33),(0x6d3292024dd4a20d8fdd4b0,15,60),(0x56128dfa60762fb568f63a0,16,26),(0xd3fabd34b3180f7850abacc,16,60),(0x835cc2bd47f1b2c272050e2,17,56),(0xdaf7c07267a07abab4ab48,18,18),(0xa6476af65fb9b062142f6b8,18,55),(0x13d690b29e9eae8b62daba4,18,56),(0x823c4b2827669ee9f61a7e,19,56),(0xdc4499485761546b160af0,22,22),(0x832d73182789e49cc2cea3c,22,25),(0x1f48d05488304a7e9d75c32,22,59),(0x62878b78c8adcdf03e97944,22,60),(0x5cacfe5b8856df1e435fbe4,23,45),(0x5b948ebff9435af73a2ba04,24,24),(0x6a3439f15bd42112ef01154,24,52),(0x8b9da018cb10157506ab1a,25,41),(0x2c5441d63871928d16aff78,26,26),(0xa8fe860864dbc909ccd6234,27,45),(0x9067ce9a18a2fe45a0e564,29,29),(0x103e56a7d89f5a9c64480ec,31,50),(0xf6227c81bf28ab768dc2e8,32,32),(0x41d39220e032bfef091caa,33,59),(0xc161929a79c3cc1b1114baa,33,60),(0x84fb051a128021b9dcb45c,34,43),(0x520df87c44343e4e2d53230,35,38),(0x808140cc5baf13294460aa,35,42),(0x7adcce539c7ee3db67a9a5e,36,38),(0x13bbe968dd86b28837d4574,36,39),(0x224bb87e2fca6b3f3bc9a3e,36,41),(0xa1c29f80bb387282718384,36,42),(0x2069c376cf7d43d08c8c580,38,45),(0x1084c5517931a39f2cec809,38,47),(0x24cbf6e3319391618690d77,38,53),(0x24ddf2f0adb4693ff0879b,38,54),(0x437c26f0062412fa1b44b0,39,50),(0x14447a0b99355ccf4734ab0,39,59),(0x30ffab2bd799b0a753fb6c,39,60),(0x5ef7a13cac73e675ddcd1,41,43),(0x243fc28ede3765bba6472ce,41,60),(0x344b04527fb0846bd4b86,42,43),(0x1335317e98e7d62d017bb51,42,45),(0xdb5aad2655f5a2ee35b68c,42,50),(0x154bf869acb19ace517292b,42,53),(0x54230192b498741af83d6,43,43),(0x264a5339a718ef77b3cb8e,43,44),(0x1be2dffad3926a6a6797e5c,43,45),(0x122703408a1ae624b37b900,43,50),(0x138077ce2fe9efcacdfac3c,43,54),(0x985915e100be623c2cb6b8,43,55),(0xc89151c9cd4a569fc9c9ca,43,56)]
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
theorem conclusion : AffineWireTree.Solves t3290 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3290

namespace W113Vega13.C04.N3291
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3291
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3291.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2d2a1,0x2100100111100,[.raw 2 0x37df55f 10 0x13b0138013506013002]⟩,⟨2,48951,0x2011011000011,[.raw 2 0x3d75ff5 10 0x13002013b0138013506]⟩,⟨2,70325,0x1011012000011,[.raw 2 0x1d77ff5 10 0x13002013b0138012806]⟩,⟨2,99186,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c02013b0138013506]⟩,⟨2,0x24486,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13b0138013506012c02]⟩,⟨2,86462,0x1012010000111,[.raw 2 0x1df7fd5 10 0x131020133012f012d06]⟩,⟨2,47222,0x100102111100,[.raw 2 0x37df55f 10 0x13b0138012806013002]⟩,⟨2,71415,0x1110010200110,[.raw 2 0x15f7fd7 12 0x13b01380130022208012802]⟩,⟨2,22634,0x1200100110100,[.raw 2 0x1fdf5df 10 0x13802013b0135012c06]⟩,⟨2,0x273a3,0x110201000111,[.raw 2 0x35fdfd5 6 0x13902013c02]⟩,⟨2,33174,0x1001001110021,[.raw 2 0x1f7d5fd 41 0x323755350f345530042b1e240182231c20061d22190813061201b919013b013501330132012d02240c]⟩,⟨2,2552,0x211011001011,[.raw 2 0x3d75f75 10 0x13b0135012c06013802]⟩,⟨2,23797,0x2011011001011,[.raw 2 0x3d75f75 10 0x13b0135013006013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3291.length) := [(5054,0,0),(8909,0,1),(8108,0,2),(8243,0,3),(8645,0,4),(8387,0,5),(8338,0,6),(8707,0,7),(8337,0,8),(8392,0,9),(9590,0,10),(8082,0,11),(8140,0,12),(4076,1,1),(7917,1,2),(9196,1,3),(9398,1,4),(8253,1,5),(8427,1,6),(8288,1,7),(8405,1,8),(8225,1,9),(8763,1,10),(8113,1,11),(7973,1,12),(3966,2,2),(9281,2,3),(9365,2,4),(8283,2,5),(8402,2,6),(8131,2,7),(8428,2,8),(8227,2,9),(8146,2,10),(8602,2,11),(8390,2,12),(4029,3,3),(8016,3,4),(8333,3,5),(8207,3,6),(8332,3,7),(8258,3,8),(8290,3,9),(8279,3,10),(8271,3,11),(8285,3,12),(64183,3,38),(0x25a691,3,51),(3998,4,4),(8261,4,5),(8211,4,6),(8366,4,7),(8247,4,8),(8271,4,9),(8545,4,10),(8003,4,11),(8017,4,12),(0x25bb45,4,35),(0x58009d,4,36),(4265,5,5),(8520,5,6),(8567,5,7),(8514,5,8),(8544,5,9),(8437,5,10),(8703,5,11),(8666,5,12),(0x326384,5,36),(4246,6,6),(8489,6,7),(8458,6,8),(8540,6,9),(8390,6,10),(8622,6,11),(8710,6,12),(4308,7,7),(8508,7,8),(8576,7,9),(8657,7,10),(8573,7,11),(8647,7,12),(4235,8,8),(8509,8,9),(8378,8,10),(8649,8,11),(8695,8,12),(4293,9,9),(8419,9,10),(8680,9,11),(8739,9,12),(4617,10,10),(8248,10,11),(8334,10,12),(0x66275f,10,36),(4180,11,11),(8418,11,12),(4196,12,12),(0x496b9,13,59),(90813,14,59),(0x31323,15,35),(2774,16,43),(0x21508,16,51),(0x1af45,17,45),(0x98b77,17,53),(29728,18,43),(9041,19,59),(0x3f978,20,59),(15968,21,43),(16918,22,43),(0x36552,22,48),(0x4385d,23,35),(0x9a818,23,53),(0x498c2,24,34),(0x6aa89,24,36),(0xaea6c,24,45),(0x1ee87,24,50),(0x4a769,24,53),(74205,24,54),(0x791e3,25,35),(0x9b68e,25,53),(89257,26,53),(0x2fc37,28,51),(89229,28,59),(0x946db,29,45),(0xbbaf7,29,51),(47820,29,59),(0x39fbf,31,44),(0x366b7,31,45),(12180,31,46),(0x14b29b,32,35),(43414,32,36),(16360,32,43),(0xa0e8f,32,45),(39052,32,51),(0xdc1a6,32,53),(0x3c9ef,32,54),(24755,33,43),(60437,35,47),(0xe54a0,35,48),(0x2bf639,35,50),(0x198ba,36,38),(0x892fa,36,40),(3365,36,41),(71151,36,43),(1289,38,45),(17333,39,59),(0xe6f64,40,45),(0x236ae,40,54),(1263,42,43),(1081,43,43),(7501,43,51),(32154,43,54),(35294,43,56),(0x5faf5,45,45),(0x57444,45,51),(0x21dc21,45,58),(0xd4172,46,53),(0xf5b84,49,50),(0x11674b,50,51),(0xefaab,50,54),(0xf2514,50,60),(0x3d385,51,51),(0x9cd48,51,53),(0x290086,51,54),(0x74c40,53,56),(0xa0429,53,58),(98999,57,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1209,![2,23,-16,0,21,-16,-16,-11,-16,-16,-5,40,40]),(3634,![40,16,-5,0,10,-5,-5,3,-5,-5,27,-11,-11])]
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
theorem conclusion : AffineWireTree.Solves t3291 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3291

namespace W113Vega13.C04.N3293
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3293
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3293.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x6bb41c7b143f7826,0x2100100111100,[.raw 2 0x37df55f 8 0x138020304013002]⟩,⟨2,0x5cff0440cfd53ab4,0x1200100111100,[.raw 2 0x1fdf55f 8 0x138020304012c02]⟩,⟨2,0xd51e803e42089a48,0x1001010100120,[.raw 2 0x1f777df 41 0x5f3b73360a344b32732d082b0196231019101812170c160815041201f01b013c0135012d022402030a]⟩,⟨2,0x905a40c43958ebc4,0x1001010101120,[.raw 2 0x1f7775f 39 0xa37553637352d32142f552d062b6e2308190c181217141601960301b41b013c0135012d022408]⟩,⟨2,0x1f6390f17aa6c116,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1935012b01261907012c02]⟩,⟨2,0x9af950923bb4390c,0x2011011000011,[.raw 2 0x3d75ff5 8 0x130020138020304]⟩,⟨2,0x2a76ca0f4aa2fe22,0x110011000211,[.raw 2 0x35f5ff5 11 0x12e021935012b01261907]⟩,⟨2,0x81e174423331c2f6,0x110011000112,[.raw 2 0x35f5fd7 6 0x12e02013502]⟩,⟨2,0x11f2416333575258,0x1001001110021,[.raw 2 0x1f7d5fd 41 0xf3b3237463555300f2f042b1e240182231c20061d22190813061201b91b01330132012d022402030a]⟩,⟨2,0xf22b38f9def858c,0x1001201110001,[.raw 2 0x1f7d5fd 35 0x53c3c3b053923341930192e012b0a200e1702150c12641701330132012d022402030a]⟩,⟨2,0x392cf7c9b4f1f9a0,0x110101010021,[.raw 2 0x35dddfd 39 0x13c0135012d0224080a37553637352d32142f552d062b6e2308190c181217141601960301b41b]⟩,⟨2,0x5a8d152ac9303d4,0x110101011021,[.raw 2 0x35ddd7d 41 0x13c0135012d022402030a5f3b73360a344b32732d082b0196231019101812170c160815041201f01b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3293.length) := [(0x41c8acbad7a3e14b4,3,13),(0x1127404b22274d078,3,17),(0x4d0abfe1046be3a18,3,26),(0x1c208fa3b288cce4,3,38),(0x250661a490fc3b560,7,7),(0x480c0d5a7bac7128,13,13),(0xb80996e75ee944d8,13,50),(0x114690294ee46722a,13,51),(0x7884f7727556d3a8,15,50),(0x197e1dc0dc589394,15,51),(0xa792100246de7384,18,45),(0x5389941d0b56e7230,21,35),(0x1fca36be4019e39d0,22,48),(0x9d55d5deab5b7ec8,22,54),(0x451b10bd45007940,23,35),(0x1020a647109daa4d0,23,36),(0x396117d0fa88b0b98,24,34),(0x54a32e415f4b90ae4,24,35),(0x498d2d100cd18cff4,24,36),(0x6f8436cb74ae38e,24,44),(0x4319092cea84b89f6,24,45),(0x4183706dbf82fd522,24,53),(0x2a3b0377e779ebaa,24,54),(0x28494a9b34955e80,24,59),(0x18a99e9fb6ff28d0a,25,50),(0x13a6c2555e6d9603a,25,59),(0xdb5a8babef85f86,26,50),(0x6a823789be95dcf8,27,36),(0x82ebeb89825bba06,27,45),(0x1d47de3838e65f434,28,36),(0x947a652e35ba7c,28,54),(0x1124bcee4793cacf4,29,36),(0x1bd18108692504fe2,29,45),(0x49d93f98d8894404,30,59),(0x12f5b6c36b3cc53bc,31,36),(0x1c05b903ca710d24,32,43),(0x12159362ad5245f98,32,48),(0x2588df0b8786a89fc,32,54),(0xc8a59777d2f9a948,32,59),(0x4012bfcce4bee9868,33,36),(0x28411664f20c0a5a4,34,54),(0x26cba3b1944ec0ce,34,58),(0x350bfa7c495199a,35,39),(0xf7b3316e8c3f76e,35,43),(0x4dc8a1139a909c8f6,35,54),(0x83496f26f492e15c,36,38),(0x7aabcfbf0bdd2d1ec,36,49),(0xe6f618dfc4aef3874,36,58),(0xeed495d709128d8,38,53),(0xb4402def36aaa2,38,54),(0xb5ffe1c445dbea6,40,43),(0x3996a4fbe168e6833,40,48),(0x14171c0d70d168e5,41,59),(0x198ec41bb93d766,43,43),(0x135fe02863928a0e,43,45),(0x230d0d9c91ab0912,43,48),(0x1a0a436e55ba30bd,43,53),(0x708b879687f0a440,43,54),(0x10f55b79e1ffba49,43,59),(0x850cc8fa9e2d4c88,44,51),(0x2192998ffe629006d,45,51),(0xea92481eeae63bc3,45,56),(0x1e41ec68147f9cd3b,45,58),(0x536338945e67e738,45,59),(0x419cbd95811982732,46,50),(0xa1425e648b5cfa35,50,50),(0x252f618b21eebfea4,50,54),(0x251637aa4615eaa0b,50,58),(0x2d40ab20f9e7e1aee,51,51),(0x219440ef6f4a81e3,51,53),(0xe830b642f2ad6f65,51,54),(0x312eb074c2cdeaec9,51,58),(0x1730a30bb212fd731,51,59),(0x5146702b899bb70a4,53,54),(0x214db4be4560f1fc2,53,55),(0x19244918e0a5315f4,53,56),(0x3fc0e1d8c086e70a7,54,54),(0x20bf1fff1e7285540,55,55),(0x152ae1096228c0792,55,56),(0xe51adf0011808004,58,58)]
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
theorem conclusion : AffineWireTree.Solves t3293 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3293

namespace W113Vega13.C04.N3294
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3294
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3294.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x5067b9cf821f2f4dbe,0x2100100111100,[.raw 2 0x37df55f 8 0x138020304013002]⟩,⟨2,0x37c4295723f6c304b0,0x1012010000111,[.raw 2 0x1df7fd5 10 0x131020133012f012d06]⟩,⟨2,0x255cdaf2b4885db48e,0x1002100110100,[.raw 2 0x1fdf5df 13 0x193b012b01261907012c020304]⟩,⟨2,0x1afbb171d28715b394,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1935012b01261907012c02]⟩,⟨2,0x2997f8de4ca782d0f2,0x1200100111100,[.raw 2 0x1fdf55f 8 0x138020304012c02]⟩,⟨2,0x868ceeec21ea83d254,0x2011011000011,[.raw 2 0x3d75ff5 8 0x130020138020304]⟩,⟨2,0x8f8ae54769eb996d2,0x2011011001011,[.raw 2 0x3d75f75 8 0x130020304013802]⟩,⟨2,0x1c81c53fcc7986a680,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c020138020304]⟩,⟨2,0x157b24aee2310243ac,0x211011001011,[.raw 2 0x3d75f75 8 0x12c020304013802]⟩,⟨2,0x1550f436ea17b8e484,0x1110010200110,[.raw 2 0x15f7fd7 23 0x1380132012e012d022402230222020c02030213012802]⟩,⟨2,0x82d841defada2b0254,0x110201000111,[.raw 2 0x35fdfd5 8 0x13902013c020404]⟩,⟨2,0x109c3b8b32d9bfa61a,0x1010010100120,[.raw 2 0x1df77df 31 0x13202240223065a3c41372d33462d012b14282e210a1d0a1a0a1702127317]⟩,⟨2,0x22a8b7fbe42d0d05a8,0x1010010101120,[.raw 2 0x1df775f 37 0x132022402230203080f3c05381e3714330a2e142d012b0a281424021f101d04180617371b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3294.length) := [(0x2add516c56e969108f0,3,13),(0xe5f92d77f4bbb85ae4,3,14),(0x9194d05d51870d71cc,3,22),(0x23a5e8fa5d35d577064,3,26),(0xce44ecb1d709f51b2,3,38),(0xce17ddbbd8b5ff6064,4,29),(0xd233910d9bce8b3c38,13,35),(0x1266e55a87f40821b00,13,36),(0x15ac14cc7b7aa494c,14,43),(0x37f90ae8b091be85a0,14,60),(0x2239b1d24a1f8c7ad84,15,36),(0x9d59e2c70fa1b860ee,15,50),(0x14aeb70b9b381a6a928,15,51),(0xb8507bd77d959998e,17,43),(0xdce771e2fb6b9165e2,17,60),(0x128419dd4915a91b43c,21,35),(0x640050f7ebdac93d94,21,36),(0x5231bd9b025550d06,21,43),(0x1d4a6167eb1a63302e8,22,35),(0x2e37c55e0bcf23dc104,22,36),(0x18a780a1298665c3cfc,22,46),(0x1535eac4d0590098e,23,43),(0xa0db25408c2f5f4c98,23,59),(0x1bbf1ca45fe15532758,24,45),(0x99a666e5b51c727cee,24,53),(0x1ff2e0575817daa778,25,32),(0x544d1080bfc042c914,25,35),(0xe8e512646ee4319258,25,36),(0x1c93f568d751bd8d32,25,50),(0x146a8be2043d1a5079c,26,36),(0xc6b9d0ff262a697f84,26,45),(0x78b8286c14b0b5824c,26,50),(0x259c35ad1214f7629a4,29,36),(0x87a445b005260536fe,29,40),(0x135a6588535ec74d740,29,45),(0x2c5687a906c9b017690,29,46),(0xbbbd871b52df7762e6,29,51),(0x9ed3f54e56b9467dc,30,35),(0x4bc1fed6ec3ea8187c,32,34),(0x13c59102faffd5be838,32,35),(0x349ec3209e3068a56c0,32,36),(0xa640d4d3622bda094,32,43),(0x5f150fe186593cbfbe,32,45),(0x4f844db20caef85a5a,32,48),(0x105e4e12e612d27412c,32,53),(0x14b8fbb69e8434ba14,33,33),(0x9014b686dcbd0ec708,33,34),(0xadfc8eef907150dba8,33,35),(0x5fc765f4abfb7f61c08,34,58),(0x1e000417f3b045b62ba,35,48),(0x15ebd55aaef5e53e984,36,49),(0x10ebdfc6e1214c65b7,38,60),(0xff6036e23478da98c,40,45),(0x1d0402f90f46642226e,40,48),(0x2fe2b0bb1e0d03bf11a,40,53),(0x8a00da3b49f799d5cc,40,59),(0x54fecfdbbe1c60dc,43,43),(0x6fb7884eee3a1d949,43,49),(0x9a2178f03c61fd89b,43,52),(0x2f00c50e9105fae2f1,43,53),(0x2410de24750b79fb3c,43,54),(0x3202d5de87bbe0b31c,43,57),(0x24527c353919e8664,43,59),(0x414db4f69397ce9b8,43,60),(0x5346d126adb82df0f8,45,45),(0x2f68c52ce701c890ac,46,48),(0x2ba834a8abe41ede85,46,53),(0x320c51b44fb5ad755d9,48,48),(0x25c24853858c373efa9,50,58),(0x32adb8f4df188f5b503,51,54),(0x269066aefc4e0ddcaf4,51,55),(0xa25d39039953a64266,51,56),(0x2dc8d84b7c0a8dc3a7c,51,60),(0x9f08937e9c35fb21fc,53,58),(0x28199200422ed19d1b4,55,55),(0x1cf8d568020c069bed0,55,56),(0xd5d91dae4e314cf8ec,56,58),(0x21a39ea7b20169589fd,56,60),(0x4629d4ec87dacd0bb1,60,60)]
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
theorem conclusion : AffineWireTree.Solves t3294 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3294

namespace W113Vega13.C04.N3295
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3295
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3295.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x2943e03442cdf60f4e03422,0x120100111100,[.raw 2 0x37df55f 12 0x13a01330132020408013002]⟩,⟨2,0x149e809287aedd548dae770,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1935012b01261907012c02]⟩,⟨2,0x1e6f92113fd45fb5f6747ba,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x1d133febe044afd17ef976,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013402]⟩,⟨2,0xdd3cc585f0026127f7eab4,0x110210001110,[.raw 2 0x35f7f57 18 0x1330132012d022402030a01350134012e06]⟩,⟨2,0xaa86d019ad9c382b8badee,0x110211000110,[.raw 2 0x35f5fd7 25 0x1962e02ac2d112b05291126078424321f3c1b05d511013502]⟩,⟨2,0xa18f215cbbecdae3c405f2,0x1201001010011,[.raw 2 0x1f7ddf5 12 0x13702013a01330132020708]⟩,⟨2,0x43361e1e7b629398a6e0d6,0x1110010200110,[.raw 2 0x15f7fd7 31 0x373a413832367332412e022b642401e6236e2202191e102c0d01f019012802]⟩,⟨2,0x961254e44c6527daacffea,0x1002100110100,[.raw 2 0x1fdf5df 12 0x1380132012806012c020304]⟩,⟨2,0x66a20cb0f065c5137e8ba6,0x2100100110100,[.raw 2 0x37df5df 8 0x138020130020304]⟩,⟨2,0x76d10d8f0b7c95376334d4,0x1200100110100,[.raw 2 0x1fdf5df 8 0x13802012c020304]⟩,⟨2,0x7e56bb576aea66b17f1b10,0x110011001211,[.raw 2 0x35f5f75 12 0x12e02030401380132012806]⟩,⟨2,0x7e87df0d8c88b77aa2959c,0x12110101100,[.raw 2 0x3dd775f 14 0x13a01330232012802070a013702]⟩,⟨2,0x184f538e10473ddbcf2ed4a,0x1001011210011,[.raw 2 0x1f75df5 28 0x3290127022614210a1f1e1a66190a150a12029813013a0133013206]⟩,⟨2,0x17b657136653e57fbf0b10a,0x1021011010011,[.raw 2 0x1f75df5 12 0x130020404013a0133013206]⟩,⟨2,0x704147969c6d6d114e882,0x110110000120,[.raw 2 0x35d7fdf 33 0x1330132012d0224080f3a1e3719350a301e2f012b32230c211219081650035517]⟩,⟨2,0xa451cf4f18202ef495bca6,0x110110001120,[.raw 2 0x35d7f5f 44 0x1330132012d022402030a7d3a193802c53703c23501fa30122b032901fa230182200a1d01be19281506a019]⟩,⟨2,0x28d412c1024f8247bff432,0x100100211101,[.raw 2 0x37dfd5d 26 0x13302733a7332193001290227142042190a160a140a0d01be15]⟩,⟨2,0x83f55101c4096194764f50,0x1011010001210,[.raw 2 0x1d77f77 12 0x1320203040138012e012806]⟩,⟨2,0x50a4eb487a74c31fe711c,0x1021010000111,[.raw 2 0x1f77fd5 8 0x13102013a020404]⟩,⟨2,0x15520e7c0a5cc51aa0be2a2,0x1012010000111,[.raw 2 0x1df7fd5 10 0x131020133012f012d06]⟩,⟨2,0x3743ab5bada881289fe7ba,0x1001000110121,[.raw 2 0x1f7f5dd 36 0x46382837503505337331062b5a231020021d1a1c0c1a1e19021801be1b012d0224020306]⟩,⟨2,0x12c06bc0142ee99e4b14e14,0x110100201100,[.raw 2 0x35dff5f 28 0x13a013301320603290127022614210a1f1e1a66190a150a12029813]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3295.length) := [(0x61e672000e1ad25214aeaee,13,50),(0x1f66ad39c428dccfe076732,14,50),(0x16cd304325c8520c37b3224,15,15),(0x585e01ab61970a0178efe4,15,24),(0x21822e19534d37bd8d7f54,15,26),(0x19acf8b994712b2da0b2210,15,49),(0x2455721310396906c3eae9a,15,51),(0x3410d81d87a7b67e2c42d5e,15,53),(0x1efbdb1f6da7d479720844,16,43),(0x3a5b086f2931d2392eab3a,16,49),(0x38e769de4bffbdb5d396c9e,16,50),(0x43e9e542fc07aa2f87608dc,16,51),(0x65c20eccf3b39d7d3c929bc,17,53),(0x1964e19a0d3635b2d0cf148,17,58),(0x147caf4a94ce36b32f724,18,43),(0x23c71725a60ac0ba7939ae0,18,55),(0x20e552aa577442afff6f84,22,23),(0x787733748819199229d828,22,25),(0x5e641d7e22752827c6daa0,22,26),(0x212bd55110d0a03a3b8a344,22,31),(0x29a673780b06c9bbcf9c410,22,36),(0x60d9cc7fdc46237c6ecdc,22,43),(0x189e740ec2e1d46e4fa3af0,22,49),(0x39252d39f073c93d8e719e4,23,34),(0x3a3f34f57148ed9cc23e4e,23,43),(0x4d9a99c48d49c017aa6e178,23,53),(0x7efc48ebcb396bcde67a38,24,29),(0x44453dc6491e8183523d12,24,43),(0x25ae5fd90d3127a45cf0e6,24,53),(0xb6061fd49a5388b11d3afc,25,25),(0x4857c6ee829707bd9298334,25,40),(0x34cb4a09a7ab27a80c1540,25,43),(0x2fae1a7b2b8628ff6c84db4,25,48),(0x292b3398a5abaac9b7d5050,25,58),(0x35ab739770bcfeb819bb5be,26,50),(0x2c0a9ed55989462d08af10a,27,50),(0x5c1039f6ee4cae6c764a718,28,36),(0xcc4c468c7575022b01cf58,28,58),(0xa7696a01e83637d32c25bc,29,29),(0x5013a1dbe4caf8ad6ccc8,29,32),(0x354e613a0f967083c146648,29,58),(0x20666378905aac95cea4b88,31,31),(0x1631d05bdf8626c471be2ea,31,45),(0x44cbd5ba28a4f764469b18,31,49),(0x135bd79328d719a2ba6c322,31,50),(0x5b3aef9ea697b39d8c70a4,32,43),(0x4c623271bbb960f76109534,32,51),(0x1bead497bacc91c6d6913d8,32,58),(0x228738edc315983e281ed0,33,33),(0x9bc5e65f9cf6f809622d7e,33,55),(0x8054ae246b57500d092df2,36,41),(0x603430095b011cb2bc1fd0,36,42),(0x13454b8df5d24f39009155,38,45),(0x245d000fa8916b51a811fa,38,50),(0x707b1b769b094648917d5e,38,53),(0xfa5d5d19d8353f0a89bc2a,38,58),(0x78d7567baccc341def5d0,39,43),(0x162ea7b6a23c9fc74db532,39,50),(0x4e2aa864a9d8570b1ebc24,40,41),(0x7437829e68cd339061d74b,41,51),(0x8755aed88629a08817c84,42,43),(0xc84dffb561f17f0448498,42,46),(0x523f35c481dd52060f7b32,42,50),(0x179706bc9321f2ecdf75ef,42,51),(0x260684f7a3321c9de795,43,43),(0x2bf5a1283ecf78568fcf6a,43,54),(0x956123d47ee102e55e445d,43,56),(0x56b7ec4aa0f46967d3d726,43,58),(0x1467247df16a099fdfaf868b,55,55)]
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
theorem conclusion : AffineWireTree.Solves t3295 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3295

namespace W113Vega13.C04.N3297
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3297
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3297.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x12a8cb042fe55954c44,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x1279fb72a59f221f4d0,0x110011000211,[.raw 2 0x35f5ff5 11 0x12e021935012b01261907]⟩,⟨2,0xd3df5c4c9e6c7d7520,0x1012010000111,[.raw 2 0x1df7fd5 10 0x131020133012f012d06]⟩,⟨2,0x77eb07f63b789419cc,0x1110210000110,[.raw 2 0x15f7fd7 13 0x1937012b012632241909012802]⟩,⟨2,0x536598fa54fe539dc6,0x112011000011,[.raw 2 0x35f5ff5 11 0x12c021935012b01261907]⟩,⟨2,0x9ee376f6e4bda30298,0x1012011000011,[.raw 2 0x1df5ff5 15 0x1300219351933192d012b0126190b]⟩,⟨2,0x4162958fcb07ab0ea2,0x112011001011,[.raw 2 0x35f5f75 12 0x12c02030401340133013206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3297.length) := [(0x3e5562c6d4e092d6754,3,22),(0x4af231cfafba57f3da4,3,24),(0x3e98586f532bd2bf2a8,3,26),(0x233ff7d1051a5be2f8,3,27),(0x4ce0459a3c5ed2fefa4,3,31),(0x107517178b35a362342,3,38),(0x1241ddb9d36ab3b5c2,3,42),(0xd32a39f7fa893a6d20c,7,50),(0x5ac77d0ab5b654f68a,12,43),(0x210c745b5f07f31410,13,32),(0x94b0131f9516fcc9c,13,43),(0xa0c14f8d5bb3d65260,13,55),(0xc08662d72b13883550,14,35),(0x2e64fba1717a9d2ec70,14,45),(0x4280df4174ead415528,15,35),(0x65623a6841b5c43cda4,15,36),(0x30b72a7a40ac463c28,15,43),(0x4137e5a540c627c2a6,15,51),(0x5303d7b4d24e63d9eb0,15,54),(0x3e92c4d11217a5d2f9c,16,55),(0x1e1256b591c11fac6,17,43),(0x3ec06fc3a4c0db61986,17,55),(0x17646f6d1898f003040,18,18),(0x1a7c17f13339e144578,18,32),(0x623185091630eccc1e,18,43),(0x24d0d53457c2e4ace6,18,45),(0x41486f704bbfaf6df0,18,55),(0x2046f298f9dad5a504,19,55),(0x5996dad2886b212aa8c,21,35),(0x32169d893245d217c14,21,36),(0x2056d8ca24717661e60,21,55),(0x3990fec69b22ffa08f0,22,36),(0x21a7da453a37ec7082c,22,45),(0xa5f8d5aba619b1f6ea,22,51),(0x3846631c2d0afee9514,22,54),(0xe01575a5b066d0cdde,22,55),(0x7382dc917127d33b64,24,24),(0x6c822fd2d387f4d6970,24,34),(0xb2944f7a9517c903f48,24,50),(0x40f85470b133744d268,24,51),(0xd5d8967e68f2ada010,25,51),(0x4ead9795b488bf430,25,53),(0x329701088e558e72b10,25,54),(0x3d24c7d164538703f18,26,35),(0xc6627fdb826e5b707a8,26,36),(0x2057fb216f67e69cc8c,26,51),(0x615f54179114b345e4,26,54),(0x2bef30dc5d02b9af686,26,55),(0x16b34081f45e5f351f4,27,35),(0x3b5e446484f282bff90,27,36),(0x228e4dd82276e6a78e0,27,54),(0x19c95125ce7f4ec29e8,28,45),(0xb75f4a8b82918cdec0,30,51),(0x7230585ec1c278eee48,31,35),(0xdafbc4405da90a53a4c,31,36),(0x3d7064c3201c2ea3ff8,31,46),(0x21e28dd5ddb32dae148,31,50),(0x25fff3423f74ce3ecc8,31,51),(0x3e306bc1051a9e31d2c,31,54),(0xadbd2735b8e1420b78,32,32),(0x339adfc9f8c13cb234,32,43),(0x12ec1c15ccb8be4b8ce,32,45),(0xd38cc916e4f9bfb296,33,45),(0x2b6c15d50545e196b5a,33,55),(0x264ece6dc62ec37db54,34,46),(0x60b72702337e76c430,35,38),(0x32f213c58d6ba07f10,35,43),(0x59d83106b99df392680,35,46),(0x107e47a31e8cac847aa,36,38),(0x3792f93ab912eaacba,36,41),(0x54bb059700775b8f5a,36,42),(0x4525d23d9fc9021d71e,40,45),(0xb8e1de369488496e8,41,54),(0x84b6eb6ecda9e5a48,43,43),(0x6a977f74a3d87ffefa,43,45),(0x99b05d62f2e47fcd51,43,47),(0x439e534c35e10fecc5,43,50),(0xaf98cbe143347c667,43,52),(0x1ef324783a5d375b9b9,45,51),(0x423192127c6295cae7c,45,53),(0x56368c556c9957ca91,46,46),(0x1fd51ccb45c0a4874510,46,50),(0xee4c8dda23dc520ddb8,46,51),(0x2c68d115be6866bb00e,46,54),(0x1cb3663f461593d1f83,54,54)]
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
theorem conclusion : AffineWireTree.Solves t3297 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3297

namespace W113Vega13.C04.N3300
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3300
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3300.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x4ea7933d16df07083c1d8,0x1112010000111,[.raw 2 0x15f7fd5 12 0x131020b0401370135012d06]⟩,⟨2,0x805dcc9b80ae0af2983b0,0x1110010002111,[.raw 2 0x15f7fd5 10 0x1390201370135012d06]⟩,⟨2,0x1483efe92b20c89f931078,0x1110012000111,[.raw 2 0x15f7fd5 12 0x12e020c0401370135012d06]⟩,⟨2,0x1f22e3070128995cc97660,0x2110010001111,[.raw 2 0x35f7f55 6 0x13902013402]⟩,⟨2,0x3440a1715597cdcc679a94,0x1110010001121,[.raw 2 0x15f7f5d 15 0x1390219371935192d012b0129190b]⟩,⟨2,0x266b47032a44242d4bb34c,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x240752cce4ef9459653990,0x112011000011,[.raw 2 0x35f5ff5 11 0x12c021935012b01261907]⟩,⟨2,0x40358b537e1260a4d0db78,0x1012011000011,[.raw 2 0x1df5ff5 15 0x1300219351933192d012b0126190b]⟩,⟨2,0x8819564311c7b6f69b1b0,0x1210010001111,[.raw 2 0x1df7f55 10 0x1390201340133012d06]⟩,⟨2,0x11418df471f01fb0c56834,0x110011000211,[.raw 2 0x35f5ff5 11 0x12e021935012b01261907]⟩,⟨2,0x96390c0bac432f2849f9c,0x110211000110,[.raw 2 0x35f5fd7 25 0x1962e02ac2d112b05291126078424321f3c1b05d511013502]⟩,⟨2,0x2dbaf6e45b1ac113c722d0,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1935012b01261907012c02]⟩,⟨2,0xb552a4ffd189da93cf460,0x111012000010,[.raw 2 0x3577ff7 12 0x12d02013701330130020c08]⟩,⟨2,0xcd9d0e19ab05c39d1a3e8,0x100102111100,[.raw 2 0x37df55f 10 0x1380134013306013002]⟩,⟨2,0x6f87ed4e12cb745934f9c,0x1001201110001,[.raw 2 0x1f7d5fd 20 0x13401330130060138013501330132012d02240c]⟩,⟨2,0x193a9a45a314766b49aee0,0x1001001110021,[.raw 2 0x1f7d5fd 41 0x413623350f342330042b1e24018223082022190e131a12640c01c8190138013501330132012d02240c]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3300.length) := [(0xe5c9b67d7801f8ab47138,11,43),(0x118e35a5862fa42a6ae088,15,22),(0x40091238a7e0a39eb64758,15,31),(0x6847a08ae065b3882ebf0,15,43),(0x3db810ccf73e3ab0d16d90,15,54),(0x64e61d49c0ad2132991ac4,15,57),(0x6cf9cd0d3a33d7c6e4,16,43),(0xde72a63667ce61a70f09c,17,43),(0x796e2f3f3d6c49026b1cf0,18,18),(0xe017a4dfe8d5ddbecbbd8,18,43),(0x1afb0e6db6f5a5c3172a1c,18,53),(0x117842835ccd2cb2088100,19,51),(0x20e3c0b40d088d5c870974,20,36),(0x4eebac0a0b8d479f9223c0,21,34),(0x56a928776c8c08d71dedcc,21,45),(0x6027bd390b29bf10b9ed8,22,24),(0x4e99e4952b7856aa9f3934,22,46),(0x42f4a63f9df86d8bcb91b4,22,56),(0xeaa97a2061b7a7e79f038,22,57),(0x1d2d47ea2480e253beca60,23,24),(0x9eb5a85db46c669a5871f0,23,34),(0x11a34104296b1822452fe3c,23,36),(0x2a255990a41edd8aa64ce4,23,54),(0x1c355eb9184675a31240b8,24,24),(0x154dcb6e5fb6be916742710,24,36),(0xff9d0c4f648d895b627440,24,50),(0x5c8a53cee0d08cd90be19c,24,55),(0x12458dcc67bf8fb933c1c0,25,25),(0x1122af798d0d4e6b71f6938,25,50),(0xaffc8079afadbaed2688e0,25,53),(0x92ff2986773265ad65b338,25,54),(0x10c729eb8ba465bc01797d0,26,34),(0x10c5247e2e7381e080fe9c8,26,36),(0x1875ff9eead6b69de55af0,26,50),(0x39169a120bdc43c3385618,26,57),(0x97e035ab4db1c01b2046d8,27,34),(0x2f8a38a606f62ab1514200,27,35),(0x146c9165ac82db53922414,27,36),(0x2901eb025e6d56ebd2b754,29,45),(0xee9eba4700fd681f46b6c,30,50),(0x2775d60505c6a3cfc911e0,30,54),(0x1346a546c288e866574e0fc,31,36),(0xf3a19e17bd135b662d0004,31,50),(0x110ba92f20c0774a8f96006,31,54),(0x1b638261f667574ce8ae68,31,57),(0x10132193c2fad5ed575cc,32,43),(0x3db2bd8918b476f1041df4,32,51),(0x8980d7bf153109e655f988,32,55),(0x70678e450c7d04c449fa18,32,56),(0x8747a5e7806df98b3e53d0,33,45),(0x2fb81aa096fa6feb365b84,33,51),(0x1e49970d007a7471dc7e88,35,38),(0x31f5fbadf499ff1da031ac,35,41),(0x5105921f3952934da3858,35,43),(0x8ec43ddf27de74110b904,36,38),(0x367492ed9a13c2653e9a4e,36,41),(0x2c8b75dca8ef74e1577710,36,42),(0x1cbf0e97fbe4f720eff144,38,45),(0x10946c29ecdae03127998,38,50),(0x2d01f79a97f086893c5a88,38,53),(0x1e7526b6f6307768a9962,38,54),(0xe27c507e8425b01461778,39,51),(0xcd7138eac419c910ce44,39,53),(0xde096b64399a11c6b7030,41,50),(0x22064b4d72ddf0586ac2d2,41,51),(0x25489365c6bb3dd08020b3,41,54),(0x686e3dee690ff5c8d7ae,42,43),(0x17a6f2d4d5d9f6ea4f65b6,42,45),(0x1a87c9f9c101244db3ddc,42,53),(0x91caacde1049a97147d6,43,43),(0xb1b3710525a54f55ef6f0,43,50),(0x1be2dcbeba77bbe5a0f4c,43,51),(0x9bd910421cf956befaf08,43,52),(0x7d25401680f6a199365f19,44,54),(0xd4395ff0dbc8db65060c4,46,54),(0x3eaf8d31b40429b895cda0,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3300 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3300

namespace W113Vega13.C04.N3302
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3302
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3302.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x145bbc5b3add9d8d741ce,0x11012000011,[.raw 2 0x3d77ff5 12 0x13a02013801340133020c08]⟩,⟨2,0x1ce320035aa3655ae7bd6,0x12011000011,[.raw 2 0x3df5ff5 25 0x13a020a350f3314320f2d012b021c02180c120411080f2315]⟩,⟨2,0x3cf397e988ee438cde78,0x1011012000011,[.raw 2 0x1d77ff5 10 0x1300201380134013306]⟩,⟨2,0x4425479e67721b476d70,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1935012b01261907012c02]⟩,⟨2,0xa242c26fe4644ff66c6,0x1100102111100,[.raw 2 0x17df55f 12 0x13801340133020c08013a02]⟩,⟨2,0x7024cf799c42aa386514,0x1100100111120,[.raw 2 0x17df55f 36 0x4b3801e135053301912d122b029824018223042004195a120610580f200d01e61b013a02]⟩,⟨2,0xce96bfae3d20c7c5cfee,0x100102111100,[.raw 2 0x37df55f 10 0x1380134013306013002]⟩,⟨2,0x48ee1d1712ddb60205e6,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x4583e01b74d80d8a65dc,0x1110012000111,[.raw 2 0x15f7fd5 12 0x12e020c0401370135012d06]⟩,⟨2,0x3197c873bc51d86affcc,0x1110010201110,[.raw 2 0x15f7f57 14 0x1380222020c0601390135012e06]⟩,⟨2,0x76f886ce2296df8f31dc,0x1110010200110,[.raw 2 0x15f7fd7 12 0x13202240223020b08012802]⟩,⟨2,0x66f535137cc9d0295692,0x1201110000,[.raw 2 0x3f7d5ff 14 0x139020138013501310224020b0a]⟩,⟨2,0xb33fdb0dd9b32d9d404,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x1e73d0923880a48e92aa,0x110110000120,[.raw 2 0x35d7fdf 41 0x1330132012d02240801aa385a3601cd352330232f052b142401a0230a212e1932120e105a0c01f01b]⟩,⟨2,0x97bc41de0988df6e568c,0x110110001120,[.raw 2 0x35d7f5f 41 0x138013501330132012d02240c413623350f342330042b1e24018223082022190e131a12640c01c819]⟩,⟨2,0x36a2b8f3ddd63900a15e,0x1112010000111,[.raw 2 0x15f7fd5 12 0x131020b0401370135012d06]⟩,⟨2,0x2120a2611e8f09c947fc,0x1001001110021,[.raw 2 0x1f7d5fd 41 0x413623350f342330042b1e24018223082022190e131a12640c01c8190138013501330132012d02240c]⟩,⟨2,0x91bed7be0f8d0deb876,0x1010010201110,[.raw 2 0x1df7f57 18 0x13801350132022402230a01340133012c06]⟩,⟨2,0x1c87856c3ec3cb3e01e4,0x12011001011,[.raw 2 0x3df5f75 16 0x13a0138013506013401330132020b08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3302.length) := [(0xf22dc7197561c61db3e,12,43),(0x199dee0b67e78a25b0e3c,13,13),(0x3103f0fd6c82ed8fdbd0,13,16),(0xac32d95edde804139390,13,22),(0xec4b4a736add0012dfe8,13,35),(0x23850f0ee302b33ff562,13,43),(0x184ff48e32a77bad8a8f2,13,44),(0x53789219a1f49ee361a4,13,48),(0x30e307a1c07a23cd6cb54,13,53),(0x38cc30561dd858c58710,13,56),(0x2a8b861d79d8fc02aa28,14,50),(0x47d4ef51cf40b766a2eb4,15,36),(0x26e07e8e338b410cc1a,15,43),(0x3cb786fc7a4472204c3ec,15,53),(0x530c924022ee256d693ea,15,56),(0x15164a493c125febf31a,16,43),(0x242830b4efe87235678a2,16,50),(0x2623075e0893c545d4b02,16,51),(0x85a202e62cfd0f427b34,16,56),(0x65bc4c6162309d8c7216,17,43),(0x3bd340ee964f604f01eb8,18,18),(0x1915cc589c4390ff03340,18,32),(0x54d4e343562766a269ce,18,43),(0xd139fe8ffbee40efd462,19,56),(0x108fe068c1d79d0b940f4,20,51),(0x71140d563e9f5921f3ca,20,56),(0x11bf46df028e29944d9b4,21,35),(0xa5c0fe2521cd61becb248,22,36),(0xbd90ec867a7bd5c0f64c,22,46),(0x32893daf2ebb8b15f8790,22,56),(0x81c0c35203252d6b6388,23,53),(0x562dce495445b01e9a4,24,43),(0x400de3f21168369156620,24,45),(0xb0fed0ea7cae080d8a2e,24,51),(0x5d05244fcba7654836c6c,24,53),(0x13d0513c731db10b62b60,25,35),(0x711fa641e6657666f0c02,25,50),(0x4edf91acc9f1cbe74a9c6,25,53),(0x86a7925293ace32fd104,25,54),(0x7bb6362ed985c93343470,26,34),(0x2e17bd95cf0dd2d825884,26,51),(0x131c9a8fe906f5ab80a6c,26,56),(0x3467acd454600a0cc34dc,27,51),(0x28395bd1ab01f45ae602,28,56),(0xcdac048e79be183462c,29,36),(0x278a0797c1a291bff18fa,29,45),(0x1128364085d4616d9b0f4,29,51),(0x1b866bd6216d0a1ca2f74,29,56),(0x7abe441950cdd6219c,31,43),(0x3d21de8e6527859496790,31,50),(0x2811737f6699beb9d030,31,51),(0x2711005921e7fb8244318,31,53),(0x51976e37507ed97224bb8,32,35),(0x38a36fc8e9f1ac695b684,32,36),(0x4bcb02b405d41a340adc,33,35),(0x6e29bd142b90011652f30,33,36),(0x86a7925293ace32fd104,33,54),(0x215cb001381f450438660,33,56),(0x652a0c402cb0e793a4e0,35,41),(0xb912644fa39874e612c2a,35,54),(0x15052a06f16ed7fe7827c,36,41),(0x15379527cc1f0a5d9e0a,36,43),(0x1031841840954d63d805d6,36,54),(0x3c25855646c8bfbcff0a,38,53),(0x1226c7de8f1fd9736ca4,39,51),(0x27ae1c06e8261cacd456,41,51),(0xdc82bb77b89d695cfc4,41,54),(0x29a0afe1af6e247ba23,41,56),(0x43e16924c759b65dd920,42,50),(0x3e33fdb05278681469,43,43),(0x1a96b78f3417e6a2e521e,45,45),(0xcae01f2b6806f4d52e48,46,54),(0x39fe1d21fef0bb95e87bc,58,58)]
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
theorem conclusion : AffineWireTree.Solves t3302 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3302

namespace W113Vega13.C04.N3303
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3303
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3303.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x47e62,0x2100100111100,[.raw 2 0x37df55f 6 0x13a02013002]⟩,⟨2,0x28b4f,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13a02012c02]⟩,⟨2,26996,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013a02]⟩,⟨2,61546,0x112011000011,[.raw 2 0x35f5ff5 11 0x12c021935012b01261907]⟩,⟨2,21503,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013a02]⟩,⟨2,61493,0x1110012001111,[.raw 2 0x15f7f55 12 0x1380135012e020c08013902]⟩,⟨2,13196,0x110011000211,[.raw 2 0x35f5ff5 11 0x12e021935012b01261907]⟩,⟨2,34698,0x1201110000,[.raw 2 0x3f7d5ff 14 0x139020138013501310224020b0a]⟩,⟨2,0x244db,0x1112010000111,[.raw 2 0x15f7fd5 12 0x131020b0401370135012d06]⟩,⟨2,15443,0x1112010001111,[.raw 2 0x15f7f55 12 0x13801350131020b08013902]⟩,⟨2,92725,0x1201111000,[.raw 2 0x3f7d57f 14 0x1370135012d0601310224020b06]⟩,⟨2,19233,0x1001001110021,[.raw 2 0x1f7d5fd 41 0x413623350f342330042b1e24018223082022190e131a12640c01c8190138013501330132012d02240c]⟩,⟨2,43236,0x110011001211,[.raw 2 0x35f5f75 14 0x1380135012e0601340133013206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3303.length) := [(9252,0,0),(19466,0,1),(19057,0,2),(18068,0,3),(17640,0,4),(17924,0,5),(17942,0,6),(18040,0,7),(17910,0,8),(17938,0,9),(18179,0,10),(18480,0,11),(18484,0,12),(9020,1,1),(18381,1,2),(18014,1,3),(18026,1,4),(18354,1,5),(18274,1,6),(18168,1,7),(18351,1,8),(18367,1,9),(17983,1,10),(17210,1,11),(17300,1,12),(8750,2,2),(18113,2,3),(19267,2,4),(17912,2,5),(17847,2,6),(17951,2,7),(17940,2,8),(17909,2,9),(17942,2,10),(18593,2,11),(18657,2,12),(9192,3,3),(18166,3,4),(18357,3,5),(18398,3,6),(0x2861a2,3,7),(18374,3,8),(18341,3,9),(18409,3,10),(18400,3,11),(18370,3,12),(8578,4,4),(18613,4,5),(18620,4,6),(17938,4,7),(18606,4,8),(18595,4,9),(18481,4,10),(17338,4,11),(17310,4,12),(0xac1190,4,36),(9068,5,5),(18157,5,6),(18251,5,7),(18127,5,8),(18135,5,9),(18331,5,10),(18897,5,11),(18887,5,12),(9087,6,6),(18284,6,7),(18150,6,8),(18175,6,9),(18354,6,10),(18896,6,11),(18894,6,12),(8688,7,7),(18241,7,8),(18264,7,9),(18897,7,10),(19232,7,11),(19220,7,12),(0x2d0b6,7,35),(0x6c2470,7,36),(0x2c0176,7,50),(9069,8,8),(18120,8,9),(18332,8,10),(18922,8,11),(18869,8,12),(9082,9,9),(18323,9,10),(18893,9,11),(18874,9,12),(9111,10,10),(18333,10,11),(18303,10,12),(0x3934f,10,34),(8456,11,11),(16866,11,12),(0x113023,11,50),(0x4a1b51,11,51),(8432,12,12),(0x3aa5a,13,54),(0xed6db,13,56),(33684,15,34),(0xc1ffc,15,35),(0x7f405,15,36),(0x6f359,15,45),(0x4eb39,15,50),(0x866a9,15,53),(0x257f4,15,56),(0x130660,16,51),(13636,18,43),(0x3585e,18,50),(0x4ceea,20,35),(0xa7305,20,36),(0x398a7,20,56),(0x59f9a,21,35),(0x3a837,21,36),(0x19e17,21,56),(0x162e4b,22,36),(0x99998,22,50),(0x6c8d0,22,56),(7316,23,53),(0x1288b1,24,35),(6028,24,43),(0x12407e,24,45),(0x14218d,24,53),(0x8b1e8,25,35),(0x12ae20,25,53),(0x55173,25,54),(4451,26,35),(0x63f9e,26,50),(0x18a5e,26,53),(0x214e6,28,45),(0x62d9f,28,51),(0x855a8,28,53),(0x3836a,28,56),(0x362b3,29,45),(42502,29,51),(0x23b76,30,53),(95267,31,56),(0x1aa83,32,45),(0x3a4ff6,34,54),(0x2fc3dd,35,48),(0x5f74b,35,55),(0x2e2f5,36,40),(35113,36,41),(95853,36,54),(0x239b03,36,57),(424,38,43),(52020,38,53),(2839,39,43),(35151,42,50),(51940,43,57),(41552,43,58),(0x182410,44,51),(0x1fdba8,44,54),(0x100e7b,45,45),(0x9d640,45,51),(18564,45,53),(0x86275,45,54),(0x12318d,45,57),(0xe59bc,46,50),(0x4ffeb,48,54),(0xc1cf1,48,56),(0x4f282,51,51),(0x11a1fa,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(234,![0,24,-16,0,40,-16,-16,16,-16,-16,-15,25,25]),(831,![12,0,1,0,8,1,1,40,1,1,-18,-22,-22]),(804,![7,-20,14,0,-21,14,14,19,14,14,-1,-40,-40]),(642,![40,13,-3,0,-13,-3,-3,13,-3,-3,-2,4,4])]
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
theorem conclusion : AffineWireTree.Solves t3303 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3303

namespace W113Vega13.C04.N3306
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3306
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3306.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x3911a490283ecb029e7be6,0x12011000011,[.raw 2 0x3df5ff5 25 0x13a020a350f3314320f2d012b021c02180c120411080f2315]⟩,⟨2,0x1193c07afdaace51ae0968,0x112011000011,[.raw 2 0x35f5ff5 11 0x12c021935012b01261907]⟩,⟨2,0x2649cdaeec6bbbd721d27a,0x11012000011,[.raw 2 0x3d77ff5 10 0x13a020137020c020b06]⟩,⟨2,0x12e4304743fe7713a08648,0x1011012000011,[.raw 2 0x1d77ff5 8 0x130020137020b04]⟩,⟨2,0x16477b32bac34673b2fdac,0x100102111100,[.raw 2 0x37df55f 8 0x137020b04013002]⟩,⟨2,0x10c8ed4ba36ff7c4f36c54,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1935012b01261907012c02]⟩,⟨2,0x89f4462ee4084297d1d76,0x1112010000111,[.raw 2 0x15f7fd5 12 0x131020b0401370135012d06]⟩,⟨2,0x1608f5f5b3b6e952e0669e,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x999ff131824a48509044,0x1012010000111,[.raw 2 0x1df7fd5 10 0x131020133012f012d06]⟩,⟨2,0x8074077a5643e32bacd90,0x1110010200110,[.raw 2 0x15f7fd7 12 0x13202240223020b08012802]⟩,⟨2,0x35f80a63d098c683b4a9c,0x1110210000110,[.raw 2 0x15f7fd7 10 0x1320224020b06012802]⟩,⟨2,0x76b7e123463318d3b575a,0x1201110000,[.raw 2 0x3f7d5ff 16 0x1380137012d0601310224020b020308]⟩,⟨2,0xab612cb99e9e603f39678,0x110110001120,[.raw 2 0x35d7f5f 38 0x1330132012d022402030a23385a360a342330052b14246e230a202e1932120e105a0c01d719]⟩,⟨2,0x4d806fad5c53269d4413e,0x1001001110021,[.raw 2 0x1f7d5fd 38 0x23385a360a342330052b14246e230a202e1932120e105a0c01d71901330132012d022402030a]⟩,⟨2,0x663889e7abed8de445a1c,0x1001201111001,[.raw 2 0x1f7d57d 27 0x5370a350530052f0221021702150412191101330132012d022408]⟩,⟨2,0x164b6b53a0fb70405cb576,0x1100100110120,[.raw 2 0x17df5df 25 0x2838282d052b50242823021318121a0f080d4113013a020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3306.length) := [(0x63b77b8f7634e8014efe70,3,15),(0x148901853e55a038f0d204c,3,26),(0x14ecffbadbbc51cd2ae180,3,33),(0xcef1b96a06250fbac1140,12,14),(0x322070554edb9d285d183c,13,13),(0x11fb31c102cd250d7f286,13,43),(0x2a6bf607c2d31e5645f1a2,13,44),(0x15f24f69d3f9426c3bfd20,13,46),(0xf3f4c0b4920ae9aaa1e70,13,58),(0x8bd7819db495c12059ac0,14,50),(0x78c5e90174fda0a71a8ea0,15,36),(0x22a6eccb0d7906b178284,15,43),(0x7bfa19007ae1d9e4aa107c,16,50),(0x6b66ed81dd80514faee5d0,16,51),(0x23469cffd9f3976eef0748,16,57),(0xffba7f2e447e7f974aece,17,43),(0x8dc524113bd8d5f4b13d18,18,18),(0x3234e4189422013ec27d34,18,32),(0x7ca731e83caca35a7efa2,18,43),(0xf8f14c9ba8bc01a6b55ba,18,50),(0x43cefc747fe5d7eea4d51c,18,54),(0x1010a0399fa602556d942,19,43),(0x777d161a11f3a71b84d2ac,20,36),(0x595c0fedbbf3b2babb9fc,21,35),(0x1b6502679c8d4f3e253874,22,35),(0x63268da73afe03f3895dc0,22,36),(0x22188a98b8de6df50c28c8,22,46),(0xc546ddedf017205583d6,23,43),(0x763703b65c715bd4cc316,23,45),(0x8a2d47f81a725808a7acbc,24,45),(0x4da4e718ab2eca0d0aaea8,24,51),(0x2f4583f9b052e29dccd2c2,24,53),(0xa6d970b57f0bc3561916a8,24,56),(0x1f07998ead1519a6ac1a7c,25,34),(0x13fc4e36d2fc4919320d4,25,43),(0x12198b879784b279509550c,25,50),(0x16e901be7b6870851e6240,25,53),(0x2d8e8b16a30458c3ae7862,25,54),(0x35a69296451ee12d0e942c,25,56),(0xa8e33fcff063cacb42e4e8,26,34),(0x8c7b6a384408e6a0482708,26,36),(0x441be8dc3397c52abceec4,26,45),(0x5624091195c065e5019a2e,26,51),(0x2a0ecbcdfd1c2a6a8571c4,27,45),(0x64e3f9dc2c4f2db92d5cea,27,51),(0xa8527828687aa3641ddf7c,28,36),(0x7a75973f84b29dd19895a0,29,45),(0xffff8e155fc3b00fb9d08,29,51),(0xb409ccc7ee925ab7fe17fe,31,50),(0x281f722d1f9f89fed83730,31,51),(0x5a913a2e571a839c2c818,32,32),(0xadeb06b7d516f3593ece58,32,35),(0x283dff77712f5629216f18,32,36),(0x11ac4943c24cdb0874d96,32,54),(0x7a5a51d4e6052d9b6af6d0,33,35),(0x176033d1e19d640cee4fb40,33,36),(0x15fab950a04b018dad536,33,43),(0x1cc362b3619d82dbc8adcc,33,45),(0x1e4d156b29436682c03690,33,54),(0xb50414bfa1063c20050762,34,57),(0x2199cd56dc966924b8dc6c,35,41),(0xc542dd6f32f463bf9b8904,35,54),(0x2c434ec7b07b68928be316,36,41),(0x1b1e3a95f14b2d55b7809c8,36,54),(0x10ba7257ba08d4f5b6eb,38,43),(0xd643314a627f56e07bce7,38,53),(0x11d1c4962b73b0943035,39,50),(0xaf2c1e9e05cce47ea5050,41,51),(0x16f32e6ae58a4fa84630,42,43),(0x43b70c3541fcb358c2ab6,43,51),(0x2129fcbcff5e8ba576b09,43,56),(0x9e10a85d74148cd6e713b9,46,49),(0x9d4e65a7decefbdc2f2a36,46,53),(0x83b00d090db5e9352a2cd7,46,54),(0x2b37e200bdfe4d0600c54e,51,51),(0x1c60597ff6f64329650fba8,53,57)]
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
theorem conclusion : AffineWireTree.Solves t3306 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3306

namespace W113Vega13.C04.N3307
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3307
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3307.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x498fe,0x2100100111100,[.raw 2 0x37df55f 6 0x13a02013002]⟩,⟨2,0x2e2a1,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13a02012c02]⟩,⟨2,3219,0x112011000011,[.raw 2 0x35f5ff5 11 0x12c021935012b01261907]⟩,⟨2,37534,0x112011001011,[.raw 2 0x35f5f75 13 0x12c0203041938012b01261907]⟩,⟨2,57172,0x1001201111001,[.raw 2 0x1f7d57d 27 0x5370a350530052f0221021702150412191101330132012d022408]⟩,⟨2,30532,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013a02]⟩,⟨2,0x23cca,0x1112010000111,[.raw 2 0x15f7fd5 12 0x131020b0401370135012d06]⟩,⟨2,0x2212e,0x1110012000111,[.raw 2 0x15f7fd5 12 0x12e020c0401370135012d06]⟩,⟨2,30619,0x110011001211,[.raw 2 0x35f5f75 13 0x12e0203041938012b01261907]⟩,⟨2,45977,0x1001001110021,[.raw 2 0x1f7d5fd 38 0x23385a360a342330052b14246e230a202e1932120e105a0c01d71901330132012d022402030a]⟩,⟨2,18350,0x1001001111021,[.raw 2 0x1f7d57d 40 0x5a3623352330232f052b142401a0230a212e1932120e105a0c02d40301f01b01330132012d022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3307.length) := [(10410,0,0),(20960,0,1),(20729,0,2),(20437,0,3),(20481,0,4),(20415,0,5),(20474,0,6),(20919,0,7),(20422,0,8),(20447,0,9),(20363,0,10),(20468,0,11),(20415,0,12),(9739,1,1),(19611,1,2),(20824,1,3),(21019,1,4),(20889,1,5),(20822,1,6),(20887,1,7),(20893,1,8),(20818,1,9),(20671,1,10),(20780,1,11),(20801,1,12),(9905,2,2),(20783,2,3),(20946,2,4),(20853,2,5),(20759,2,6),(20640,2,7),(20835,2,8),(20763,2,9),(20692,2,10),(20751,2,11),(20826,2,12),(10247,3,3),(20430,3,4),(20482,3,5),(20459,3,6),(20517,3,7),(20458,3,8),(20463,3,9),(20523,3,10),(20507,3,11),(20480,3,12),(17181,3,18),(0x7b8ee,3,23),(0x70174,3,26),(0x43434,3,28),(0xeca2a,3,33),(37423,3,38),(48205,3,39),(60923,3,41),(10189,4,4),(20417,4,5),(20425,4,6),(20536,4,7),(20423,4,8),(20437,4,9),(20426,4,10),(20407,4,11),(20414,4,12),(10232,5,5),(20453,5,6),(20441,5,7),(20457,5,8),(20461,5,9),(20498,5,10),(20477,5,11),(20492,5,12),(10252,6,6),(20415,6,7),(20471,6,8),(20496,6,9),(20573,6,10),(20540,6,11),(20487,6,12),(10536,7,7),(20445,7,8),(20455,7,9),(20338,7,10),(20399,7,11),(20432,7,12),(0xac343,7,50),(0x209a92,7,54),(10223,8,8),(20464,8,9),(20512,8,10),(20468,8,11),(20458,8,12),(10255,9,9),(20507,9,10),(20489,9,11),(20503,9,12),(10357,10,10),(20631,10,11),(20506,10,12),(10280,11,11),(20457,11,12),(0x2d1ef7,11,51),(10269,12,12),(0x2d1e35,12,35),(0xf2114,14,50),(0x5b55a,14,51),(0xf0725,15,35),(0xf972c,15,36),(0x55af2,15,50),(0x45584,16,50),(0xdc7b0,16,51),(5930,17,43),(0x29dab,20,36),(45309,21,35),(0x91f3b,22,35),(0xb0fd4,22,36),(53060,22,50),(0x119398,23,35),(0x1c9c7,23,36),(0x2d5381,24,36),(1190,24,43),(0x14aeb1,24,45),(9968,24,48),(0xab311,24,50),(0x1f1590,24,53),(74164,25,35),(0xd239d,25,36),(0x754cf,26,35),(0x291ac,26,50),(0xaadb3,28,36),(0x5f03f,28,51),(0x8649e,29,51),(0x132f6a,30,36),(0xe96a4,31,50),(0x5080e,31,51),(9499,32,43),(0x1136cf,32,45),(0x3579d,32,51),(0xcae39,34,36),(0x184c08,34,45),(0x1efcb5,34,54),(0x62d673,35,50),(0x3ce9e6,35,53),(0x1dc59f,35,54),(0x346aa3,35,55),(0x544564,36,54),(2168,39,43),(403,43,43),(56767,43,45),(34643,43,52),(6664,43,55),(40400,43,56),(36792,43,58),(0x5249e,44,54),(0x204d66,45,45),(0x12886a,45,51),(0x21fa4c,45,53),(0x2ca930,45,54),(0x366a2,45,55),(0x73eeb,46,50),(52148,46,57),(0x1b020c,48,54),(0x4d660,48,57),(0x2f1ba3,53,54),(0xe4cc3,53,58),(0x70e62,54,54),(86806,54,57),(0x10160c,55,56),(0x5ae3f,56,56),(0xf8875,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(69121,![0,3,-2,0,4,-2,-2,-1,-2,-2,0,4,4]),(776,![31,12,-4,0,5,-4,-4,40,-4,-4,-19,-7,-7])]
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
theorem conclusion : AffineWireTree.Solves t3307 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3307

namespace W113Vega13.C04.N3308
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3308
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3308.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x13dab1e8cc751cb161e6a74,0x120100111100,[.raw 2 0x37df55f 23 0x1439143614351433142d012b0820021c120f4113013002]⟩,⟨2,0xea1faebcf84ff196e3adc8,0x110210001110,[.raw 2 0x35f7f57 31 0x1330132012d022402030a143805370f3405300a2e02210217021504122313]⟩,⟨2,0x1b816022a52780dad86d5e,0x1110210000110,[.raw 2 0x15f7fd7 10 0x1320224020b06012802]⟩,⟨2,0x2597fc5d4c117501cdb3d4,0x110011001211,[.raw 2 0x35f5f75 13 0x12e0203041938012b01261907]⟩,⟨2,0x5e526dd05b0c0dee1469bc,0x110011000112,[.raw 2 0x35f5fd7 6 0x12e02013502]⟩,⟨2,0x16683f2b09a542cc73afa68,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x1940067e4912587350d836,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013402]⟩,⟨2,0xd3f92c30443a3dabfac2ce,0x1002100110100,[.raw 2 0x1fdf5df 13 0x1938012b01261907012c020304]⟩,⟨2,0x10f5d694813e332b64dd326,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1935012b01261907012c02]⟩,⟨2,0x22608cc59e61c073e6ec50,0x102100110100,[.raw 2 0x37df5df 17 0x19381933192d012b0126190b0130020304]⟩,⟨2,0x209c8ffa81385071608908,0x1110012000111,[.raw 2 0x15f7fd5 12 0x12e020c0401370135012d06]⟩,⟨2,0x37395cd1124bdd9cc449bc,0x1021011000011,[.raw 2 0x1f75ff5 23 0x130021439143614351433142d012b0820021c120f4113]⟩,⟨2,0x445f3722497bebcd944fb4,0x1012011000011,[.raw 2 0x1df5ff5 23 0x1300228390f362833282d022b041c1a1810120a0d4113]⟩,⟨2,0x5c08d897a74119cc8f4b2c,0x100102111100,[.raw 2 0x37df55f 8 0x137020b04013002]⟩,⟨2,0x35846c927db84c546efae8,0x1201110000,[.raw 2 0x3f7d5ff 16 0x1380137012d0601310224020b020308]⟩,⟨2,0xa1a1c5ee20d439d3c974cc,0x110110001120,[.raw 2 0x35d7f5f 38 0x1330132012d022402030a23385a360a342330052b14246e230a202e1932120e105a0c01d719]⟩,⟨2,0x73cbd9b83a9a8e8a09ea38,0x110100201100,[.raw 2 0x35dff5f 24 0x1390203290127022614210a1f1e1a66190a150a12029813]⟩,⟨2,0xe06f62003f2605e107734,0x1012010000111,[.raw 2 0x1df7fd5 10 0x131020133012f012d06]⟩,⟨2,0xa4e5cb9f6a3afcae8e9ec8,0x1021011010011,[.raw 2 0x1f75df5 24 0x64365f30042b02212a1702150214280f2c0d01cd13013902]⟩,⟨2,0xcf6394de62ee252c7d6f06,0x1001011210011,[.raw 2 0x1f75df5 24 0x3290127022614210a1f1e1a66190a150a12029813013902]⟩,⟨2,0x12da46d4d3dfd79f4815240,0x1001001210011,[.raw 2 0x1f7ddf5 32 0x23385a360a342330052b14246e230a202e1932120e105a0c01d7190139020704]⟩,⟨2,0x12a44ea5d22538f61e790a,0x21001010011,[.raw 2 0x3f7ddf5 10 0x136020139020c020706]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3308.length) := [(0x3c4ea5ccab1dcd367d20084,3,16),(0x77553224de8df3370dc2d4,3,39),(0x92cfabb22e9bc702a3cba00,12,13),(0x2257b4deb1c94b88ccb141c,12,18),(0xfd0c9ffdc75c80a289472c,13,13),(0x18b5d99b7810f8ea1b632c,13,14),(0xf9dcd0401f4d041520f978,13,18),(0x17e4412861dd2c55557d37c,13,50),(0x1982a6b55f6bf768d00a034,14,50),(0x2ac221bd91d312a30c6778,15,43),(0x2ca5ee68b684252e1104e16,15,51),(0x56bea46faed822495d996fa,15,53),(0x5acc3f39abcbe66a45ed0,16,43),(0x2504037c9035c1363f57472,16,50),(0x30fcddee5038c2bbda3d85c,16,51),(0xd253c3619534f9902964a,17,43),(0xdbd449cec826d72ac5f698,17,57),(0x4336f358b44f3502e29bb98,18,18),(0x8a20924edd2b51ab2923c2,18,43),(0x838b463b491500955add4e4,18,54),(0x1b2b136010d35d8b40070,19,43),(0x2c4011ae9c7917f39902abc,20,36),(0xba131f09ac6a38b9de24bc,21,45),(0x4a8e2a01431373890b7a50,22,23),(0x1a1dd3388edb88fd97b7a4,22,25),(0x9a2e9e6e486fed4df0170c,22,26),(0xcb93024fdb340724fb121a,22,46),(0xaa1c6abc3b7b9301740df4,23,25),(0x2e67b1bab93ca22a68262f0,23,34),(0x4d0d15dc4d652375093296,23,54),(0x1d4d1616d4338f79bb0e1ce,23,56),(0xa41554b4f6c88189899418,24,24),(0x13cb5accea47f58b4c2e8c8,24,36),(0x2adce80021a06051508f76,24,50),(0x46a7c4a4b9f2620f0a1f2,25,43),(0xa3b9680dd6646a8ee81442,25,48),(0x3502cdd76a435cf993f7a0c,25,54),(0x14fda0641bf77b874ecc9a4,26,48),(0xdc185df42d35eca6f2ac32,26,50),(0x112d1d78ccfa5ca4833e1dc,27,36),(0x18ad3480ce7e55a2997c958,28,36),(0x297227492fa43c47cc902f6,29,54),(0x113134a92c58d797a029e32,29,55),(0xf663eda54ca1eeef8bbe6e,30,54),(0x3272a4509ff5788bbfdac8,31,31),(0x291af441b73a67e60443568,31,49),(0x445ba94ee8b3f511db3e0,32,43),(0x1cb7aa0c0f792d3eaf0860a,32,51),(0xbbc475eb245fcdc9445ec4,33,36),(0x59660be1eb1c3e83727a6,33,57),(0x3e4aede31298955c845bba,35,43),(0x3830b998e73a7b960d4,36,38),(0x55e939e0bf9f5b094859a,36,41),(0x11f9110ac2e19518b6f2bf,38,45),(0x2f9fa3869c5da113e41e5,38,53),(0x23e3d79c1115f4c84f1244,38,56),(0x104dce4df01dafc83a9ece8,38,57),(0xb8486c89620a427773402,39,50),(0xc9bb847fb8bd3e6cc625f,39,54),(0x77df8e5badd7f8199bfcde,40,55),(0x41110f32f37b1794afb96,41,54),(0x6dff3624d700dd8d584f7a,41,57),(0xa304421df3feb41cf0f5e,42,43),(0x50d43d220cf5eb009d2fcf,42,56),(0x62759866ac40a4a6800ee,43,43),(0xe51c5542d7b92cf848f4e,43,52),(0xef69449aa16fcddfb2105f,44,48),(0x340aba1bcf9c33cb2f83fe6,45,54),(0x329e17bf9abcdabe13c0c69,54,55),(0x2c36607641da32a792c4268,55,55)]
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
theorem conclusion : AffineWireTree.Solves t3308 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3308

namespace W113Vega13.C04
open QuadraticCertificate FlatCases
theorem solve3308 : AffineWireTree.Solves t3308 goal := N3308.conclusion
theorem solve3307 : AffineWireTree.Solves t3307 goal := N3307.conclusion
theorem solve3306 : AffineWireTree.Solves t3306 goal := N3306.conclusion
theorem solve3305 : AffineWireTree.Solves t3305 goal := AffineWireTree.combine t3305 l3305 goal solve3306 solve3307
theorem solve3304 : AffineWireTree.Solves t3304 goal := AffineWireTree.combine t3304 l3304 goal solve3305 solve3308
theorem solve3303 : AffineWireTree.Solves t3303 goal := N3303.conclusion
theorem solve3302 : AffineWireTree.Solves t3302 goal := N3302.conclusion
theorem solve3301 : AffineWireTree.Solves t3301 goal := AffineWireTree.combine t3301 l3301 goal solve3302 solve3303
theorem solve3300 : AffineWireTree.Solves t3300 goal := N3300.conclusion
theorem solve3299 : AffineWireTree.Solves t3299 goal := AffineWireTree.combine t3299 l3299 goal solve3300 solve3301
theorem solve3298 : AffineWireTree.Solves t3298 goal := AffineWireTree.combine t3298 l3298 goal solve3299 solve3304
theorem solve3297 : AffineWireTree.Solves t3297 goal := N3297.conclusion
theorem solve3296 : AffineWireTree.Solves t3296 goal := AffineWireTree.combine t3296 l3296 goal solve3297 solve3298
theorem solve3295 : AffineWireTree.Solves t3295 goal := N3295.conclusion
theorem solve3294 : AffineWireTree.Solves t3294 goal := N3294.conclusion
theorem solve3293 : AffineWireTree.Solves t3293 goal := N3293.conclusion
theorem solve3292 : AffineWireTree.Solves t3292 goal := AffineWireTree.combine t3292 l3292 goal solve3293 solve3294
theorem solve3291 : AffineWireTree.Solves t3291 goal := N3291.conclusion
theorem solve3290 : AffineWireTree.Solves t3290 goal := N3290.conclusion
theorem solve3289 : AffineWireTree.Solves t3289 goal := AffineWireTree.combine t3289 l3289 goal solve3290 solve3291
theorem solve3288 : AffineWireTree.Solves t3288 goal := AffineWireTree.combine t3288 l3288 goal solve3289 solve3292
theorem solve3287 : AffineWireTree.Solves t3287 goal := AffineWireTree.combine t3287 l3287 goal solve3288 solve3295
theorem solve3286 : AffineWireTree.Solves t3286 goal := N3286.conclusion
theorem solve3285 : AffineWireTree.Solves t3285 goal := AffineWireTree.combine t3285 l3285 goal solve3286 solve3287
theorem solve3284 : AffineWireTree.Solves t3284 goal := N3284.conclusion
theorem solve3283 : AffineWireTree.Solves t3283 goal := AffineWireTree.combine t3283 l3283 goal solve3284 solve3285
theorem solve3282 : AffineWireTree.Solves t3282 goal := N3282.conclusion
theorem solve3281 : AffineWireTree.Solves t3281 goal := AffineWireTree.combine t3281 l3281 goal solve3282 solve3283
theorem solve3280 : AffineWireTree.Solves t3280 goal := AffineWireTree.combine t3280 l3280 goal solve3281 solve3296
theorem solve3279 : AffineWireTree.Solves t3279 goal := N3279.conclusion
theorem solve3278 : AffineWireTree.Solves t3278 goal := N3278.conclusion
theorem solve3277 : AffineWireTree.Solves t3277 goal := N3277.conclusion
theorem solve3276 : AffineWireTree.Solves t3276 goal := AffineWireTree.combine t3276 l3276 goal solve3277 solve3278
theorem solve3275 : AffineWireTree.Solves t3275 goal := N3275.conclusion
theorem solve3274 : AffineWireTree.Solves t3274 goal := AffineWireTree.combine t3274 l3274 goal solve3275 solve3276
theorem solve3273 : AffineWireTree.Solves t3273 goal := N3273.conclusion
theorem solve3272 : AffineWireTree.Solves t3272 goal := AffineWireTree.combine t3272 l3272 goal solve3273 solve3274
theorem solve3271 : AffineWireTree.Solves t3271 goal := N3271.conclusion
theorem solve3270 : AffineWireTree.Solves t3270 goal := AffineWireTree.combine t3270 l3270 goal solve3271 solve3272
theorem solve3269 : AffineWireTree.Solves t3269 goal := AffineWireTree.combine t3269 l3269 goal solve3270 solve3279
theorem solve3268 : AffineWireTree.Solves t3268 goal := N3268.conclusion
theorem solve3267 : AffineWireTree.Solves t3267 goal := AffineWireTree.combine t3267 l3267 goal solve3268 solve3269
theorem solve3266 : AffineWireTree.Solves t3266 goal := AffineWireTree.combine t3266 l3266 goal solve3267 solve3280
theorem solve3265 : AffineWireTree.Solves t3265 goal := N3265.conclusion
theorem solve3264 : AffineWireTree.Solves t3264 goal := AffineWireTree.combine t3264 l3264 goal solve3265 solve3266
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
    have v2808 : Valid t2808 x := by
      refine push_valid 38 t1792 ⟨negLinear l1792, true⟩ x v1792 ?_
      change 0 < evalLinear (negLinear l1792) x
      rw [evalLinear_neg, e1792]
      exact neg_pos.mpr (hneg 4413 (by decide))
    have e2808 : evalLinear l2808 x = signedMass w 3271 := eval_mask w 3271 l2808 (by decide +kernel)
    have v2809 : Valid t2809 x := by
      refine push_valid 38 t2808 ⟨l2808, false⟩ x v2808 ?_
      change 0 ≤ evalLinear l2808 x
      rw [e2808]
      exact hpos 3271 (by decide)
    have e2809 : evalLinear l2809 x = signedMass w 3207 := eval_mask w 3207 l2809 (by decide +kernel)
    have v2887 : Valid t2887 x := by
      refine push_valid 38 t2809 ⟨negLinear l2809, true⟩ x v2809 ?_
      change 0 < evalLinear (negLinear l2809) x
      rw [evalLinear_neg, e2809]
      exact neg_pos.mpr (hneg 3207 (by decide))
    have e2887 : evalLinear l2887 x = signedMass w 2364 := eval_mask w 2364 l2887 (by decide +kernel)
    have v3261 : Valid t3261 x := by
      refine push_valid 38 t2887 ⟨negLinear l2887, true⟩ x v2887 ?_
      change 0 < evalLinear (negLinear l2887) x
      rw [evalLinear_neg, e2887]
      exact neg_pos.mpr (hneg 2364 (by decide))
    have e3261 : evalLinear l3261 x = signedMass w 5767 := eval_mask w 5767 l3261 (by decide +kernel)
    have v3262 : Valid t3262 x := by
      refine push_valid 38 t3261 ⟨l3261, false⟩ x v3261 ?_
      change 0 ≤ evalLinear l3261 x
      rw [e3261]
      exact hpos 5767 (by decide)
    have e3262 : evalLinear l3262 x = signedMass w 5766 := eval_mask w 5766 l3262 (by decide +kernel)
    have v3263 : Valid t3263 x := by
      refine push_valid 38 t3262 ⟨l3262, false⟩ x v3262 ?_
      change 0 ≤ evalLinear l3262 x
      rw [e3262]
      exact hpos 5766 (by decide)
    have e3263 : evalLinear l3263 x = signedMass w 2365 := eval_mask w 2365 l3263 (by decide +kernel)
    have v3264 : Valid t3264 x := by
      refine push_valid 38 t3263 ⟨l3263, false⟩ x v3263 ?_
      change 0 ≤ evalLinear l3263 x
      rw [e3263]
      exact hpos 2365 (by decide)
    exact solve3264 x (fun j => hw.nonneg _) (weights_mass w hw) v3264
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1.H1 := W113Vega13.PhysicalCase.solution
