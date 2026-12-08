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
def t3396 := AffineClosure.negative t3262 l3262
def l3396 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t3397 := AffineClosure.positive t3396 l3396
def l3397 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t3398 := AffineClosure.positive t3397 l3397
def l3398 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t3399 := AffineClosure.positive t3398 l3398
def t3400 := AffineClosure.negative t3398 l3398
def l3400 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,-1]
def t3401 := AffineClosure.positive t3400 l3400
def l3401 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t3402 := AffineClosure.positive t3401 l3401
def l3402 : Linear 13 := ![-1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t3403 := AffineClosure.positive t3402 l3402
def l3403 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,-1]
def t3404 := AffineClosure.positive t3403 l3403
def l3404 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,1,-1]
def t3405 := AffineClosure.positive t3404 l3404
def t3406 := AffineClosure.negative t3404 l3404
def t3407 := AffineClosure.negative t3403 l3403
def l3407 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t3408 := AffineClosure.positive t3407 l3407
def l3408 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3409 := AffineClosure.positive t3408 l3408
def t3410 := AffineClosure.negative t3408 l3408
def t3411 := AffineClosure.negative t3407 l3407
def l3411 : Linear 13 := ![1,1,-1,1,-1,-1,1,-1,-1,1,1,1,-1]
def t3412 := AffineClosure.positive t3411 l3411
def t3413 := AffineClosure.negative t3411 l3411
def t3414 := AffineClosure.negative t3402 l3402
def t3415 := AffineClosure.negative t3401 l3401
def t3416 := AffineClosure.negative t3400 l3400
def l3416 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t3417 := AffineClosure.positive t3416 l3416
def l3417 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3418 := AffineClosure.positive t3417 l3417
def t3419 := AffineClosure.negative t3417 l3417
def t3420 := AffineClosure.negative t3416 l3416
def l3420 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t3421 := AffineClosure.positive t3420 l3420
def t3422 := AffineClosure.negative t3420 l3420
def l3422 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,1]
def t3423 := AffineClosure.positive t3422 l3422
def t3424 := AffineClosure.negative t3422 l3422
def l3424 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t3425 := AffineClosure.positive t3424 l3424
def l3425 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t3426 := AffineClosure.positive t3425 l3425
def t3427 := AffineClosure.negative t3425 l3425
def t3428 := AffineClosure.negative t3424 l3424
def l3428 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t3429 := AffineClosure.positive t3428 l3428
def t3430 := AffineClosure.negative t3428 l3428
def t3431 := AffineClosure.negative t3397 l3397
def l3431 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t3432 := AffineClosure.positive t3431 l3431
def l3432 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3433 := AffineClosure.positive t3432 l3432
def t3434 := AffineClosure.negative t3432 l3432
def l3434 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t3435 := AffineClosure.positive t3434 l3434
def l3435 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,1,-1,-1,-1,1]
def t3436 := AffineClosure.positive t3435 l3435
def l3436 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t3437 := AffineClosure.positive t3436 l3436
def t3438 := AffineClosure.negative t3436 l3436
def l3438 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t3439 := AffineClosure.positive t3438 l3438
def l3439 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,1,-1,1]
def t3440 := AffineClosure.positive t3439 l3439
def l3440 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t3441 := AffineClosure.positive t3440 l3440
def t3442 := AffineClosure.negative t3440 l3440
def t3443 := AffineClosure.negative t3439 l3439
def l3443 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,1,-1,1,-1,-1]
def t3444 := AffineClosure.positive t3443 l3443
def l3444 : Linear 13 := ![-1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t3445 := AffineClosure.positive t3444 l3444
def l3445 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t3446 := AffineClosure.positive t3445 l3445
def t3447 := AffineClosure.negative t3445 l3445
def t3448 := AffineClosure.negative t3444 l3444
def t3449 := AffineClosure.negative t3443 l3443
def t3450 := AffineClosure.negative t3438 l3438
def l3450 : Linear 13 := ![1,-1,1,1,1,-1,1,-1,1,-1,1,1,1]
def t3451 := AffineClosure.positive t3450 l3450
def l3451 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,-1,-1,1]
def t3452 := AffineClosure.positive t3451 l3451
def t3453 := AffineClosure.negative t3451 l3451
def l3453 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3454 := AffineClosure.positive t3453 l3453
def l3454 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t3455 := AffineClosure.positive t3454 l3454
def t3456 := AffineClosure.negative t3454 l3454
def t3457 := AffineClosure.negative t3453 l3453
def t3458 := AffineClosure.negative t3450 l3450
def t3459 := AffineClosure.negative t3435 l3435
def t3460 := AffineClosure.negative t3434 l3434
def l3460 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3461 := AffineClosure.positive t3460 l3460
def t3462 := AffineClosure.negative t3460 l3460
def l3462 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t3463 := AffineClosure.positive t3462 l3462
def t3464 := AffineClosure.negative t3462 l3462
def l3464 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t3465 := AffineClosure.positive t3464 l3464
def l3465 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t3466 := AffineClosure.positive t3465 l3465
def t3467 := AffineClosure.negative t3465 l3465
def t3468 := AffineClosure.negative t3464 l3464
def l3468 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t3469 := AffineClosure.positive t3468 l3468
def t3470 := AffineClosure.negative t3468 l3468
def l3470 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t3471 := AffineClosure.positive t3470 l3470
def t3472 := AffineClosure.negative t3470 l3470
def t3473 := AffineClosure.negative t3431 l3431
def t3474 := AffineClosure.negative t3396 l3396
def l3474 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t3475 := AffineClosure.positive t3474 l3474
def t3476 := AffineClosure.negative t3474 l3474
def l3476 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t3477 := AffineClosure.positive t3476 l3476
def t3478 := AffineClosure.negative t3476 l3476
def l3478 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t3479 := AffineClosure.positive t3478 l3478
def t3480 := AffineClosure.negative t3478 l3478
def l3480 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t3481 := AffineClosure.positive t3480 l3480
def l3481 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t3482 := AffineClosure.positive t3481 l3481
def t3483 := AffineClosure.negative t3481 l3481
def l3483 : Linear 13 := ![-1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t3484 := AffineClosure.positive t3483 l3483
def l3484 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3485 := AffineClosure.positive t3484 l3484
def l3485 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,-1]
def t3486 := AffineClosure.positive t3485 l3485
def t3487 := AffineClosure.negative t3485 l3485
def l3487 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t3488 := AffineClosure.positive t3487 l3487
def t3489 := AffineClosure.negative t3487 l3487
def l3489 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t3490 := AffineClosure.positive t3489 l3489
def t3491 := AffineClosure.negative t3489 l3489
def t3492 := AffineClosure.negative t3484 l3484
def t3493 := AffineClosure.negative t3483 l3483
def l3493 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t3494 := AffineClosure.positive t3493 l3493
def l3494 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3495 := AffineClosure.positive t3494 l3494
def t3496 := AffineClosure.negative t3494 l3494
def t3497 := AffineClosure.negative t3493 l3493
def t3498 := AffineClosure.negative t3480 l3480
def l3498 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t3499 := AffineClosure.positive t3498 l3498
def l3499 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,-1]
def t3500 := AffineClosure.positive t3499 l3499
def t3501 := AffineClosure.negative t3499 l3499
def l3501 : Linear 13 := ![-1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t3502 := AffineClosure.positive t3501 l3501
def l3502 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t3503 := AffineClosure.positive t3502 l3502
def t3504 := AffineClosure.negative t3502 l3502
def t3505 := AffineClosure.negative t3501 l3501
def l3505 : Linear 13 := ![-1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t3506 := AffineClosure.positive t3505 l3505
def l3506 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t3507 := AffineClosure.positive t3506 l3506
def t3508 := AffineClosure.negative t3506 l3506
def t3509 := AffineClosure.negative t3505 l3505
def l3509 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,-1]
def t3510 := AffineClosure.positive t3509 l3509
def t3511 := AffineClosure.negative t3509 l3509
def l3511 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t3512 := AffineClosure.positive t3511 l3511
def l3512 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,-1,1,1,-1,1]
def t3513 := AffineClosure.positive t3512 l3512
def t3514 := AffineClosure.negative t3512 l3512
def t3515 := AffineClosure.negative t3511 l3511
def t3516 := AffineClosure.negative t3498 l3498
end W113Vega13.C04

namespace W113Vega13.C04.N3399
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3399
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3399.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x230f259461ae294c4d00,0x11021000011,[.raw 2 0x3d7dff5 27 0x134022d3505333232142f142d012b1618021202100a0f020d3717]⟩,⟨2,0x1205b504377d6bd70dc0,0x11012000011,[.raw 2 0x3d77ff5 15 0x1340219351932192f012b0126190b]⟩,⟨2,0x4be3df4a5a62d857870,0x1110020000111,[.raw 2 0x15fffd5 27 0x135026e346e32372f3c2d022b05280221021e02193018160f7817]⟩,⟨2,0xfd335bbaef2f06b5f88,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0xe20837a60602c227ec8,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13502012802]⟩,⟨2,0x1533736abd8b68537ac8,0x1110010000121,[.raw 2 0x15f7fdd 31 0x1350228342832412f192d032b0a2432220c1d041908180210080f4603411b]⟩,⟨2,0xae78b0c92fe64966840,0x1110010200110,[.raw 2 0x15f7fd7 12 0x1350133012f022208012802]⟩,⟨2,0x6cc691c439ca8341b48,0x1100120111100,[.raw 2 0x17df55f 27 0x2d3505333232142f142d012b1618021202100a0f020d3717013402]⟩,⟨2,0x1691d47be31c5b6a55b0,0x1011010200110,[.raw 2 0x1d77fd7 13 0x1930012b012632221909013202]⟩,⟨2,0x7bfb25543103d0084d0,0x100102111100,[.raw 2 0x37df55f 11 0x1932012b01261907013002]⟩,⟨2,0x46f15e40bb059e5bc58,0x1100102111100,[.raw 2 0x17df55f 15 0x19351932192f012b0126190b013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3399.length) := [(0x13ec84528d030fdc126d0,3,26),(0x6b6f55e845669e52d150,3,33),(0x2485198948e8a9824fc0,3,38),(0x13a2898d6d9fa934b88,3,39),(0x7f39cf65aa64b1db430,3,42),(0xa1df0e5e1ff6c9f9b0,4,15),(0x1b42db9f6f7bfb7804a0,4,25),(0x55c1f91b0b9b5304ed10,10,25),(0x124681d3a66fa1537e0,10,32),(0x14d05f2773ef13171150,13,29),(0x6b5a0d2425ace950570,13,43),(0x1d33b18e486eda70bb98,13,47),(0x179b050b0f4248fd1888,13,49),(0x3acb22136ed769d85c8,14,43),(0x2bfda69525c6faff2264,15,15),(0x1cf92a8b451621b57550,15,29),(0x27666469676debfdef0,15,33),(0x269f46e11cefc4027790,15,36),(0x440564b49494a306958,15,43),(0xe9b6e86a3060ec56e5ac,15,52),(0x49ed91701021c9709db8,15,53),(0x112871f70a633733c6a0,16,29),(0x2540df2c51ad8498720,16,49),(0x608f40636296b13a64,17,43),(0x1f651ca1f60bdaa2bd1c,18,18),(0xe46f0d7669575abcc30,18,45),(0xdb573de78d2f117e0b0,19,24),(0xf3ad3df47adbf9763d0,21,36),(0x12c93407347fa28758440,22,36),(0x22b9592f4c819e28160,22,43),(0x28561983f41fccfb58c8,23,47),(0x2f1a65d30c889e909628,23,52),(0x13ec60ffd54c39d02440,24,24),(0x436c861299569e050b0,24,26),(0x15691f2a91e67d219630,24,29),(0x5e5d60afdf01e378cae0,24,36),(0x118227ab3c92d034250,24,41),(0x1de31dc715399a43f9d0,24,53),(0x163740fc37edd9361350,25,36),(0x1e6c6521f73404642a80,25,47),(0x3e566a4b867b442d3b98,25,48),(0x323401ba0525f5dcd128,25,49),(0x220a15d5893bb6050fb8,25,52),(0x1035c689c49a997a50a60,26,34),(0x50b9aa3378e2241f150,26,36),(0x620eb7ca8aac8a2b70,26,43),(0x249bc91aefd573854cb0,26,53),(0x2c48008fdcf7fc67a310,27,34),(0x2023d563765e6defd8,28,43),(0x8242d099a7aa6221e2b8,28,45),(0x306b230ada449376d718,28,53),(0xb9003e860bf035515e0,29,31),(0x113ab5c61aeee326b420,29,36),(0x4a5e3bfaaadcf8a9c68,29,43),(0xf6ed1238305faa4a4c0,29,45),(0x82fb2e9810204a8bb6a8,29,50),(0x14f8147592123c7ace8,29,53),(0x9a39256ab2c63b95200,31,34),(0x1641f130c6e4348d50a0,31,49),(0x1e937a26d619e1b15fc0,31,52),(0xe3245fc5675b80778b0,32,32),(0x7d0bf12800ad2a8516d0,32,35),(0x927946d0ddc0a3a063f0,32,36),(0x1247a1f20fbb4b707570,33,34),(0x50dcf2de4eb003a12b50,33,36),(0x156f0e452a9be5d5d8f0,33,48),(0x10034a9d7428f6b06038,34,38),(0x656d469fd437e9de2980,34,50),(0x2a252c324c59ade8368,36,38),(0x4e999c71cb0bc18dd40,36,41),(0x3df350c66ce6bb34fa,38,43),(0xb5918dce16f2b651b0,39,43),(0x1b0e2e315168bb3d24,41,43),(0x3a8e69ad1e3dd09509,43,43),(0x34cff7e2a09438f720,43,45),(0xea6cd7b87baec59df238,45,49),(0x6a1fd7ca6d28bb48e84c,48,52),(0x88db4601c583738d4b00,49,50),(0x45dd3287285a8b4f9a08,49,51),(0x27ef40957f6a71673098,51,52),(0xc99d7d30fa994f07c8e1,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3399 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3399

namespace W113Vega13.C04.N3405
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3405
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3405.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1c059,0x11012000011,[.raw 2 0x3d77ff5 13 0x134021932012b0126320c1909]⟩,⟨2,0x2e014,0x11021000011,[.raw 2 0x3d7dff5 23 0x13402143a0f32012b0618021702120a0f080d1e0c2813]⟩,⟨2,49582,0x100120111100,[.raw 2 0x37df55f 8 0x13a020404013002]⟩,⟨2,28847,0x1100120111100,[.raw 2 0x17df55f 23 0x143a0f32012b0618021702120a0f080d1e0c2813013402]⟩,⟨2,19164,0x1100120101100,[.raw 2 0x17df75f 10 0x13a020c040134020404]⟩,⟨2,21122,0x1112010000111,[.raw 2 0x15f7fd5 8 0x131020b04013502]⟩,⟨2,0x1f314,0x1012010000111,[.raw 2 0x1df7fd5 8 0x131020135020b04]⟩,⟨2,24241,0x1100102111100,[.raw 2 0x17df55f 13 0x1932012b0126320c1909013402]⟩,⟨2,21335,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1330222020c06012802]⟩,⟨2,12179,0x1110010200111,[.raw 2 0x15f7fd5 10 0x12e0222020c06013502]⟩,⟨2,0x27d44,0x10110201100,[.raw 2 0x3dd7f5f 27 0x13702072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x225fd,0x100102111100,[.raw 2 0x37df55f 11 0x1932012b01261907013002]⟩,⟨2,15549,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,44414,0x110210000111,[.raw 2 0x35f7fd5 8 0x139022404012f02]⟩,⟨2,28653,0x1110210000111,[.raw 2 0x15f7fd5 10 0x1310224020b06013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3405.length) := [(26663,0,0),(53262,0,1),(53179,0,2),(0x19abea,0,3),(53321,0,4),(53299,0,5),(53293,0,6),(53328,0,7),(53238,0,8),(53279,0,9),(53297,0,10),(53297,0,11),(53266,0,12),(26567,1,1),(53206,1,2),(53409,1,3),(53228,1,4),(53416,1,5),(53285,1,6),(53329,1,7),(53227,1,8),(53210,1,9),(53281,1,10),(53223,1,11),(53249,1,12),(26791,2,2),(53408,2,3),(53055,2,4),(53200,2,5),(53188,2,6),(53149,2,7),(53419,2,8),(53291,2,9),(53264,2,10),(53353,2,11),(53214,2,12),(26639,3,3),(0x4dff05,3,4),(53235,3,5),(53239,3,6),(53244,3,7),(53255,3,8),(53265,3,9),(53262,3,10),(53273,3,11),(53261,3,12),(0x11e903,3,15),(0x119c4a,3,18),(0x76fd7,3,24),(0x2b3d2,3,32),(0x106ab9,3,33),(0xe948a,3,49),(0x24c51f,3,57),(26745,4,4),(53435,4,5),(53263,4,6),(53382,4,7),(53199,4,8),(53202,4,9),(53341,4,10),(53446,4,11),(53349,4,12),(26704,5,5),(53255,5,6),(53366,5,7),(53120,5,8),(53164,5,9),(53289,5,10),(53268,5,11),(53313,5,12),(26674,6,6),(53260,6,7),(53331,6,8),(53342,6,9),(53251,6,10),(53177,6,11),(53310,6,12),(26703,7,7),(53098,7,8),(53178,7,9),(53291,7,10),(53318,7,11),(53241,7,12),(26791,8,8),(53435,8,9),(53217,8,10),(53251,8,11),(53259,8,12),(26699,9,9),(53284,9,10),(53220,9,11),(53287,9,12),(26619,10,10),(53360,10,11),(53311,10,12),(0xdd87b,10,36),(26774,11,11),(53290,11,12),(0x227d6,11,43),(26648,12,12),(0x4ec34,12,18),(0x79844,12,26),(0x1f6ae7,12,50),(23243,13,13),(0x18c1e,13,29),(0x2ef8e,13,34),(5329,13,43),(0xdb109,13,49),(0x736e5,13,50),(0xb3759,15,34),(0x19f1e,16,49),(40798,17,43),(0x3bf04,18,18),(64578,18,23),(94439,18,24),(18488,18,43),(0x9340b,18,50),(0x7be41,18,58),(11988,19,43),(4479,20,43),(74484,21,54),(25201,22,43),(0x1cf86c,24,34),(0x1c7b8,24,56),(14010,25,49),(42734,25,54),(67723,26,29),(4053,26,43),(10650,28,43),(0x6520b,29,50),(24883,30,54),(0xd661a,32,36),(37927,32,58),(0x473af,33,34),(0x1c81e4,33,36),(0x54175,33,58),(0x4d3ff3,34,36),(31712,34,43),(0x10b305,34,46),(0x1dc3d2,34,49),(0x4965ef,34,50),(0x2b06b,34,54),(0x8b885,34,58),(0x316e0a,35,36),(0xa10fc,35,50),(0x1b0f76,35,54),(0x4755ec,36,49),(0xb74b2,36,51),(0x1ba7b,36,55),(1706,41,54),(19832,43,57),(0x25ab3,44,54),(0x63f76,45,50),(0xa9203,46,54),(0xd5c30,48,49),(0x4da4f,49,50),(57565,49,56),(0xf1062,49,58),(0x16395e,50,56),(0x225f2,53,58),(0x678aa,54,55),(0x3a46d,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1cee6,![0,2,-2,0,1,-2,-2,2,1,2,-4,2,0]),(3108,![2,12,-21,0,-4,9,18,1,-3,1,-16,-40,0]),(881,![3,15,-12,0,22,26,-11,24,-40,-26,4,11,0])]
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
theorem conclusion : AffineWireTree.Solves t3405 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3405

namespace W113Vega13.C04.N3406
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3406
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3406.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x57c6e9174db07d469c,0x20110101100,[.raw 2 0x3fd775f 8 0x13702013a020b04]⟩,⟨2,0x3703b95bfaa3f52a38,0x11012000011,[.raw 2 0x3d77ff5 13 0x134021932012b0126320c1909]⟩,⟨2,0x2ac4501d6d67fb5e4c,0x11012000010,[.raw 2 0x3d77ff7 25 0x138020f32142e012b0820061802170a12020f460c28002815]⟩,⟨2,0x19ef3e2d53d1d53c4,0x1011012000010,[.raw 2 0x1d77ff7 31 0x138020c0402ac3202ac2e0b2b012a0a2178200a1a7818781204a60004d815]⟩,⟨2,0x9885accec3e03abb8,0x1121001010011,[.raw 2 0x177ddf5 8 0x13a020b04013702]⟩,⟨2,0x1a1e18a76250ed0f9e,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x130aa68670c39912a8,0x1012010000111,[.raw 2 0x1df7fd5 8 0x131020135020b04]⟩,⟨2,0xd319116d15280f520,0x100102111100,[.raw 2 0x37df55f 11 0x1932012b01261907013002]⟩,⟨2,0x3d1a36f285d9450e4,0x1100102111100,[.raw 2 0x17df55f 13 0x1932012b0126320c1909013402]⟩,⟨2,0x964540354654a61f8,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x21cadd97e7752240c0,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013502]⟩,⟨2,0xe6cade432ac982eac,0x1101001210011,[.raw 2 0x177ddf5 27 0x72b02de230420021e041a02164c134812020e4a0d02ed15013702]⟩,⟨2,0x100bfdb8f0725e959a,0x1102111000,[.raw 2 0x3f5f57f 8 0x13502012e020c04]⟩,⟨2,0x474cdf72487433cdc,0x1021001010011,[.raw 2 0x1f7ddf5 8 0x13a020137020b04]⟩,⟨2,0x114cdaa405108decc,0x101101211000,[.raw 2 0x375dd7f 12 0x135020b0401310224022306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3406.length) := [(0x94a9a9891a9747aa54,3,18),(0x8f580eb2a6e239a4f4,3,20),(0x7157d468ef66cc1d8c,3,26),(0x968bc6a4159f1f1c,3,29),(0x63aee97a492b4f9210,3,33),(0x4c91fdf0ebf2032e28,12,33),(0x1a620a68cb377d6c6e6,12,58),(0x2dfd2d78c22be159ec,13,13),(0x147c31cac0d124210,13,24),(0x8d58128f44d0385990,13,49),(0x5e89debe177e8f23a0,13,54),(0x4d1f0282d30f12fdf8,14,36),(0x1f5aa3c92f59b4548c,14,49),(0x83223d767c72110d8,15,32),(0x1018814840abbfea18,15,33),(0x1d4d297c6679ca8a10,15,49),(0xcb531438e9fc4a680,15,54),(0x62c5621746e601ac88,16,34),(0x4b9704bc7c9627e64,16,43),(0x743e64fd56e2fd0e78,16,50),(0x90e66c5308e325d50,16,54),(0x6f579457fa6e19a70,17,43),(0x70a80f2967956341e4,18,18),(0x33177d8fed6897b1e0,18,24),(0xc256877a87e623e40,18,29),(0x59a24c5835fac15f4,18,43),(0x29225eca0847e50bf0,18,56),(0x6c7eeec8ef89124d0c,18,58),(0x39e2fc02b177bb5f0,19,43),(0xdce8d65f57fd7d04,20,43),(0xcc74e615d4fcee45a8,22,36),(0x190066130d9d48bb5f0,23,34),(0xbfaff15be46a9b76a,23,56),(0x7a48c8ced2afeacf18,24,34),(0xedec4d0ea6c4ffb9e0,24,35),(0x2f6c3e5122cee0508,24,43),(0xb82b8038f9f421a3a,24,44),(0x4978af140659bf2626,24,45),(0x700714a6ebf6b18d6a,24,48),(0x56ffd3f83c7d495e1c,24,58),(0x6dd39516cccb3fd128,25,54),(0x3217cb71a5fc75f37c,25,56),(0x28db0c9615e873dd3c,25,57),(0x8f841ba31d88079e0,26,26),(0x27a35cbf8b573bd408,26,34),(0x20a396ad67858d7b2,26,43),(0x7cde1edaa788c5c4,27,43),(0x8b12e92c463c34fb8,28,43),(0xebaaa7eb8d1d800a28,28,50),(0xad32fca39eb775748,29,51),(0x92e1e9a2f54e04a98,31,34),(0x1c1d9a836df0d2fef0,31,49),(0x1a2988eae340378414,31,58),(0x19d47975e6599cdef8,33,33),(0x88ec658bdeb3be7a,33,43),(0xb1cb53ea84de8ee1c,34,39),(0x21d01c291081205871c,34,55),(0x3758c3844203a7cfd4,35,55),(0x4af6ee1a80b5316fc,36,42),(0x3198fc01d11d44808f4,36,58),(0x7f501147e62294f,39,43),(0xae544b10a164b0,41,43),(0xdb5d48f3f8b31bdd8,41,50),(0x8a81e3a284de4bac,42,43),(0x665cc578ecb6546907,44,56),(0x1b0e4774e380644e8b,45,50),(0x4557e2fbdd39f33477,45,52),(0x1d52bc74a6050cfef3,45,54),(0x672dc5bd54e54335e4,46,57),(0x175946a7387be4e8f89,50,56),(0x200043a385165484a2,51,54),(0x3a2d90640d80e137a2,51,57),(0x6e011dd5f5b429b230,51,58),(0x9d363de4451e9b8fd0,52,56),(0x106a9b4ab8a058706c7,55,55),(0x378505157bae408d27,56,56),(0x6ecaa10af2faa2eca2,57,57)]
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
theorem conclusion : AffineWireTree.Solves t3406 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3406

namespace W113Vega13.C04.N3409
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3409
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3409.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x22bea805d330880629ec,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13b022404012c02]⟩,⟨2,0x164cd1849b7afa30680c,0x11012000011,[.raw 2 0x3d77ff5 25 0x134022d39282e022b0220021f021914121211140f020e5f15]⟩,⟨2,0x1115e9a4b56bb9751a04,0x11021000011,[.raw 2 0x3d7dff5 10 0x13402013b0224020b06]⟩,⟨2,0x19e1e97aafb1d4f15e38,0x10110201100,[.raw 2 0x3dd7f5f 27 0x13702072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x6f85fbea982fd30d738,0x1100102111100,[.raw 2 0x17df55f 25 0x2d39282e022b0220021f021914121211140f020e5f15013402]⟩,⟨2,0x524b6a11cfec058a5b8,0x1012010000111,[.raw 2 0x1df7fd5 8 0x131020135020b04]⟩,⟨2,0x56b8eb09e99e820ab68,0x1011010000211,[.raw 2 0x1d77ff5 11 0x131021932012b01261907]⟩,⟨2,0x70b9e6c0846445f6194,0x1011010002110,[.raw 2 0x1d77fd7 10 0x13a0139013606013202]⟩,⟨2,0x7de8cc504c5a8ab8628,0x1010010200110,[.raw 2 0x1df7fd7 29 0x139013301310222081e32052d142c012b0c1c021b021a0a180c123c13]⟩,⟨2,0x1a1c7e97d4a940addd0,0x1010010200111,[.raw 2 0x1df7fd5 14 0x1390131012e0222080135020b04]⟩,⟨2,0x9bdcb90975565300744,0x1110210000110,[.raw 2 0x15f7fd7 8 0x13a022404012802]⟩,⟨2,0x13c0f6687f93c64dbcc,0x1101001210011,[.raw 2 0x177ddf5 27 0x72b02de230420021e041a02164c134812020e4a0d02ed15013702]⟩,⟨2,0x4b35d4495573bea186c,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x2ad6ea04bbdfb8d2ffc,0x1001001210011,[.raw 2 0x1f7ddf5 31 0x5f395f31042b01b4230420261d2a19041602132812020d01c8170137020b04]⟩,⟨2,0xfa0c7c1f806f92574c0,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0xb72d6d3c024397f5da0,0x1102111000,[.raw 2 0x3f5f57f 8 0x13502012e020c04]⟩,⟨2,0x70afb7943b3ef5e9b5c,0x1101211000,[.raw 2 0x3f5dd7f 10 0x13502012e0222020c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3409.length) := [(0x4281e35286d18babfd28,3,13),(0x158cc6fe4fb7b167dbd8,11,18),(0x8dc2b65c837d6e368d0,13,13),(0x20b76c832dd69d20c6a0,13,26),(0x15ed257bbb0789c8ccc,13,43),(0x30ae2ebbef70d0cd04e8,13,58),(0x2c428e5f28bd0286396,14,43),(0x29130767e0e555accd0,15,29),(0x1d0b63274475c2c5f998,15,33),(0xa56760b625bd746ddff0,15,34),(0x6abb7046fe356166ab58,15,36),(0x4c4bf604ff00323697f4,15,54),(0x5b30c5e2144bfc37d238,15,57),(0x38a4c5f4ca87a5250168,15,58),(0xc5adaf9974e6ae52e88,16,34),(0x10e85f5c844a26c5216,16,43),(0x2bc56842e552716acee,17,43),(0x1bc77efe640ee82f8ea4,17,58),(0x355d844ef06fe1bec0d8,18,18),(0x9a8abdfdca41b35898,18,24),(0x774b100921d7e3d2dee,18,43),(0x19bf74921f8b4e07997c,18,45),(0x248927c72d5022bf700c,18,50),(0x4ae649fc68ebed9fd8c8,18,59),(0x4f3327daa47e782434,19,43),(0x2f3fa2f75c35246b274,20,43),(0x17964042b53b40afc6a0,20,57),(0xddb4bbf182b58f572bc,22,50),(0x6cd09dc1726efb755e8,23,34),(0x46783bccb29187c6984,23,49),(0x9deebaccf2a4e1ba5c10,24,34),(0xb7e9ad3cab5685bf78,24,43),(0xcce9c75b035c4f857b8,24,49),(0x1f9370abc337bf68a518,24,54),(0x25bb5e7c6195cae85954,24,57),(0x187a829279864e107214,25,49),(0xa54153502f66b28275d0,26,34),(0x3fefd45d8d8dbdb40020,26,36),(0x1cad899107adc127ad2,26,43),(0x1b27d6b31a92693484dc,26,54),(0x5015c2e8e0de3b083ac0,26,57),(0x1be5874cc242808f7b4,28,57),(0x191e47ec787ea21e7e68,29,36),(0x3b2faed4e0fbb51d4d6,29,43),(0x760d327036d1a6db5644,29,50),(0x292cb4fdfcf0c4482c8,29,51),(0x2661b9ddb4325aae09b0,29,55),(0x2f14439bdbcb557e6fe8,29,57),(0xf8451cc88abd443ba88,30,54),(0x28fd1b56f5f3e33a05b0,31,34),(0x759db75542b48914cb20,31,35),(0x67fc2cf93efdd52531a8,31,49),(0x29b6fdb68a6e8e718bb4,31,54),(0x828cb93907b41b4cbd4,31,58),(0x4cb1eeeb34bbdc060e78,32,36),(0x29b5eccc6acaebd6f510,32,55),(0x74b52139185405fb9dc,32,57),(0x638ac151606e5464928,33,34),(0x9c016f37770c43bcf100,33,36),(0x1a42a0d23aad81fd11bc,33,54),(0x4045fe90e8ce544df564,33,57),(0x46fd6aa16dae3f4571c,34,41),(0x2a20ac8ffcd66213698,35,39),(0x217189314ad1535ef2,39,43),(0x58c7e163765eecbc652,39,50),(0x48473fa7c5ca6ef189a,41,49),(0xc64e72a80115f0fa00,41,54),(0x29c8dd55fb24b791fd0,41,57),(0x380823ba8f8fdc39f1,43,43),(0x335782bc3b71d6f77c7,43,58),(0x107a662abf821716d2de,49,55),(0x553ef0b03c90558097f4,52,56),(0x32143c808c66e37621c,56,56),(0x775e63dac088712f9c42,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3409 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3409

namespace W113Vega13.C04.N3410
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3410
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3410.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x12bebf2bc55682f92b1e80,0x11012000011,[.raw 2 0x3d77ff5 25 0x134022d39282e022b0220021f021914121211140f020e5f15]⟩,⟨2,0x8b560a55087907096e6b30,0x111012000011,[.raw 2 0x3577ff5 25 0x12c0250392831232e022b12200e1804171012020f020e5515]⟩,⟨2,0x27562750e770ac680610f0,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0xf1cebad67be4ecf213af0,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013502]⟩,⟨2,0x4b38e64cc942e54499e390,0x1011012000011,[.raw 2 0x1d77ff5 11 0x130021932012b01261907]⟩,⟨2,0x2b09143f80c3e6f1a1a0,0x1011012000010,[.raw 2 0x1d77ff7 36 0x13a013901380130020902ac3202ac2e0b2b012a0a2178200a1a7818781204a60004d815]⟩,⟨2,0xc634deb123f51275e0070,0x11011000020,[.raw 2 0x3d75fff 28 0x13802048d3b152b012a142101e61a0a1301dc120a1001dc0f04bf13]⟩,⟨2,0xfac0d8d20337a9ec8b00,0x1000102111100,[.raw 2 0x1fdf55f 25 0x50392831232e022b12200e1804171012020f020e5515012c02]⟩,⟨2,0x8378fa427b9a93e7719e20,0x110201000011,[.raw 2 0x35fdff5 24 0x13b02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x643cd3200eccf9064a35c0,0x110101000021,[.raw 2 0x35ddffd 22 0x13b0219357d2f7d2d062b0127781a3c0f0a0d02ac11]⟩,⟨2,0x20d8591d2bc6595751a380,0x100102111100,[.raw 2 0x37df55f 11 0x1932012b01261907013002]⟩,⟨2,0xfcf89a3533faadb99a000,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a0229032614210a1f1e1a66180a140a12029813013b02]⟩,⟨2,0x181dbec0490d6fabf7b720,0x1012010000111,[.raw 2 0x1df7fd5 8 0x131020135020b04]⟩,⟨2,0x37f97ae34157e429b79540,0x1011010200110,[.raw 2 0x1d77fd7 31 0x1963a0196390196380196310b2b05290b2604d82232163c1504bf15013202]⟩,⟨2,0xdd6c35b2395dcd923a0b0,0x1011010000211,[.raw 2 0x1d77ff5 11 0x131021932012b01261907]⟩,⟨2,0x1232cd6b6ba109bca78f50,0x1100100111120,[.raw 2 0x17df55f 31 0x143b23390f32062b4622061d0e181a120c10140f140d280b4603641b013402]⟩,⟨2,0x3fe911e5f5d8f9c185ceb0,0x10210101100,[.raw 2 0x3df775f 27 0x1370201af3b072b0421021f4a18021406134812020e4a0d01be15]⟩,⟨2,0x9a51784ffb6c3a0556d00,0x1000100111120,[.raw 2 0x1fdf55f 33 0x323b0f3a01b43923361431082b46221e1d241a0e1816121010240f01c81b012c02]⟩,⟨2,0x146df5f3c3e411c92e5970,0x1101001210011,[.raw 2 0x177ddf5 27 0x72b02de230420021e041a02164c134812020e4a0d02ed15013702]⟩,⟨2,0x89d980b2b49b82e3fabc0,0x1101201010011,[.raw 2 0x177ddf5 27 0x1af3b072b0421021f4a18021406134812020e4a0d01be15013702]⟩,⟨2,0x1e1adcd83f6712f73fca70,0x1102111000,[.raw 2 0x3f5f57f 8 0x13502012e020c04]⟩,⟨2,0x2a97f5f98af08c9a29690,0x1001010110120,[.raw 2 0x1f775df 25 0xd2b0129072602ac220a1a3c193c183c0d02c511013b020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3410.length) := [(0x16266dd1778194365f9da0,3,33),(0x240654bf882d90bf388260,3,43),(0x92b6b961eec1ea1d91d634,13,13),(0x2ccc05a260de7050bc7ca8,13,18),(0xd39d90f819dd75235bf420,13,22),(0x219bd8d4d93db80a26f5e0,13,31),(0x2484d3965d3d483a754f60,13,33),(0x11d1380c0fc365b428f3e4,13,43),(0x9c53e3deb5fe1f72e7d1c0,13,50),(0xfb3d3ceb1f1cca54040900,13,59),(0x42b8433352490d33f39380,14,15),(0x83da63106ea72c040c460,14,43),(0x5583d0113bdcb17f5f0420,15,15),(0x3a96b488e0399ab4d90680,15,22),(0x2617514bb9b216a052e480,15,32),(0x5cbc322810939a3238e580,15,33),(0x55940a61b6334456d4eb0,16,43),(0xfecc3da8461be5940153b4,18,18),(0x393cfd2c2510496559d7f4,18,43),(0x9a8037647154f3edb8eb70,18,57),(0xc591cf13c619175e25690,18,58),(0xa39b61573deba391554550,19,57),(0x1b0382dbbaadcd21835d0,20,57),(0x1d01745b916d8771b4bb90,21,59),(0x9e767a6e6c304058f3d20,22,43),(0xe13b2729a056dc60bc3530,22,50),(0x9a2ff500316923988d16f0,22,57),(0x1398ad3beebc8b3792bf050,23,58),(0x1a7b04a2fa20c49761e780,24,28),(0x17dfdcb81a5b6a56e0f0f70,24,56),(0x1cc60e95e357d9fdec43e0,25,35),(0x8f871ed8b8ddc8cd951240,25,49),(0x2131368c3187d44d9888d0,25,54),(0x4fdfda99e04c842e054960,25,56),(0x21bd868af1dd1007cc9b480,26,35),(0x8b3002b3afd517f869ae40,26,54),(0x1ae857602f9375d28b6210,26,58),(0x210ee57b5814b3d821c76f0,28,50),(0xf4d85200d0cbe67543abc0,28,51),(0xaa82f31a93502d431d4540,28,57),(0x114e5894a89b9e553b7c00,29,45),(0x5101531ec5f190d59af3d0,29,50),(0x42802f19efc869e5475370,29,51),(0x44ce6c4402462d154c08d0,30,54),(0x23ce727642927d614c55020,31,35),(0xebb9963cfbada4c7565cf0,31,49),(0xd762aa73c61e7195c775b0,31,54),(0x192888530ed484a56ef2e20,31,59),(0x2147656b2260acf9380ec0,32,43),(0x6d9b9856080bc8e4561950,32,57),(0xc94bc96912c8528a686780,33,57),(0x91413bc8119041c474e2c0,33,59),(0x2a124ca3914421db68b60,34,38),(0x1ee536f146a52cdecd3700,35,41),(0x21cfa514c22c4c20ad0f10,35,43),(0x11e85c24f04d371ee50688,38,50),(0x5dd7bccaf2b2ef370c6c8,38,59),(0x3aa7c992221424f104f30,39,57),(0x63caba0285302f9c72260,41,54),(0x1dbad310847e89a25b4330,41,59),(0x6c7f9f6279063cb0a0de8,42,49),(0x129a4e3fb7a96aae2ee50,42,59),(0x2638f2b0b6317c999a8b5,43,43),(0x240b76ac13964039c96d8,43,45),(0x5c28e01cdcf377ce8eb0,43,57),(0x223a921e566acfd4992c40,43,58),(0x2e72240945fc8067aad0f0,43,59),(0x3d360dadaa70eb98fefd08,46,46),(0xb16498fec6ad2176d20aeb,55,55),(0x31b39a70e69320dfcec790,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3410 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3410

namespace W113Vega13.C04.N3412
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3412
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3412.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xe3b6e507ebd085befd5b0,0x111012000011,[.raw 2 0x3577ff5 29 0x12c02643a019b392d31042b04211220161804151611160f280e01d217]⟩,⟨2,0xeeab6b5ad26b45df6ba8a,0x11012000010,[.raw 2 0x3d77ff7 23 0x13802413a052e032b02210217021520121e0f1a0e4b13]⟩,⟨2,0x124cd71c9f409b06c3179c,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x51742a9fd72aec386017e,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013502]⟩,⟨2,0x6ef3d56495d7d918a6d8c,0x1111012000011,[.raw 2 0x1577ff5 13 0x12c020c04193a012b01261907]⟩,⟨2,0x28e158789e406852bc01a,0x110012000110,[.raw 2 0x35f7fd7 25 0x133020f390a310a280221021d021802170216021508122315]⟩,⟨2,0xb8728e7a163c964cf59e2,0x11011000020,[.raw 2 0x3d75fff 27 0x13802053b022b28241e220421061a12120410080f060d1e002d17]⟩,⟨2,0x1d908ba5fecb4bfe65a9fc,0x10110201100,[.raw 2 0x3dd7f5f 27 0x13702072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x17c0661e11749bda97bc8,0x101102111000,[.raw 2 0x375f57f 12 0x135020b0401390131012e06]⟩,⟨2,0x1cec533eb130db25bcb9c,0x1001001210011,[.raw 2 0x1f7ddf5 31 0x5f395f31042b01b4230420261d2a19041602132812020d01c8170137020b04]⟩,⟨2,0x2c8d0e1134278fbc8ae8c,0x1100100111120,[.raw 2 0x17df55f 32 0x323b32391e32092b46246422061d1a1826121210200f200d280b01911b013402]⟩,⟨2,0x1e54abb347efc82f33f26,0x1101102111000,[.raw 2 0x175f57f 27 0x535192f192d012b1612021102100a0f020d3c13013a0133013106]⟩,⟨2,0x7e11063000f5526e7cebc,0x1001010110120,[.raw 2 0x1f775df 25 0xd2b0129072602ac220a1a3c193c183c0d02c511013b022404]⟩,⟨2,0x818de57b4bfb913d6dc,0x1012010000111,[.raw 2 0x1df7fd5 8 0x131020135020b04]⟩,⟨2,0x2f095baaf0a19569f4086,0x1011010000211,[.raw 2 0x1d77ff5 11 0x131021932012b01261907]⟩,⟨2,0x1b010fec9aa1582c0affe,0x1000110110120,[.raw 2 0x1fd75df 19 0x22b012928240819081802170a0f2d0f013b02]⟩,⟨2,0x16d5bc4a9e590cb345d30,0x110101001021,[.raw 2 0x35ddf7d 25 0x13b0224040d2b0129072602ac220a1a3c193c183c0d02c511]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3412.length) := [(0x21f2eab59db5e70c13d7a,11,41),(0x1dbfdc4aae359fe1062ac,13,14),(0x7ca38e4237bc4c04fc76c,13,18),(0x5ec8d04b569a6c29894e4,13,23),(0x3b2bc3eaa9dfd53c11f5c,13,25),(0x12d301fca3e7e467bcede4,13,26),(0xd81de79ced2fa0f05f6f8,13,31),(0x1ff53e53132f30e1b2f70,14,15),(0x53ac1e16c026d49b11f8,14,43),(0x10db7678b1db02cb4a23d4,15,15),(0x33ba5f27dd208df3c2d00,15,18),(0x19d2514a43ff74651309a8,15,32),(0x24ae7104fe5188a7e1760,15,43),(0x5ce6961c635a1ec14aefaa,15,49),(0x275bde760cbe0db0c7788c,15,50),(0x13f2ec0245a59cff549788,15,55),(0x87bbcbc5edb0f0b5e8fc0,15,59),(0xc194dbe432f503a23c912,16,49),(0x8a30e6a98f1eaca4d0648,16,57),(0x13e25b02bf36be1471f5b8,17,34),(0x3e7f3a898c6fff334a826,17,43),(0x3d2c9d85727747ddde0df0,18,18),(0x3e17918c25fae65ff4220,18,29),(0x5edce4547532c21bbb84a,18,43),(0x578254b5c10e4c433796b2,18,57),(0x128bf089efa000aa00f778,19,34),(0x13079ccfbdd533242bc62,19,43),(0x1c36ebb928888e7a6b937c,20,57),(0x1ba45f04a874866929d4e,20,58),(0x4083b4e04afae4c110c170,22,36),(0x5cd00237495a9bc3831a8,22,50),(0x7a47f099214eaca5d61dd0,23,34),(0x40bbe3072b28d17f61a450,23,49),(0x3bb7d173a56df3fed35e8,24,29),(0x224fcdce3bad468da673c0,24,34),(0x214a29452a32aafd691548,24,56),(0x3a25a6ea16a4f86813e68,24,58),(0x21b96d2d84da30bce048f6,24,59),(0x890ebedd5464247675cf6,25,49),(0x998f88dd436e437c04190,26,26),(0x51360333daf7e548a1bee0,26,34),(0x213f9d7865808725564fa,26,43),(0x18b2aa956c490b2b87eb2c,26,45),(0x1f92edc0e440c5b165dcc,28,36),(0x28dbe17d3766292454fb4,28,43),(0x378e7856ddfe7f91f93116,28,50),(0x2167840f068d46c5d6598c,29,36),(0x251c361adb909ead5f04,30,43),(0x69b70cbbacfd38f4fa8528,31,34),(0x810d55e86ef8ef74619c,31,43),(0x5c8eefc30ddc8fc3f0128a,31,49),(0x8a59a2b181a0775cd06a,31,57),(0xa3b17a6086c5380d92420,31,58),(0x4f7e47541c9f611c7c6698,31,59),(0x34f07b09225b860420928c,32,36),(0x7582d283e4e6dd07f6e56,32,55),(0x64b0992094f17805eb9d94,33,36),(0xd07fb89acafc6d031234,33,43),(0x256506755868a138c4ff4,33,55),(0x30b2f7625f6faf45f614c6,33,57),(0x130fb885042a245150abd2,33,59),(0x77a9ae444e1b9d827664,34,39),(0x1a9957e010ff17ed23bee,36,38),(0x128149706a7e6e00c8d85,38,49),(0x45a141c27268ad953211e,38,58),(0x4efd953630014df492f1e,38,59),(0x3146896fa9cc94ba6e93,42,43),(0x53e188f184b4cf68a5c,42,57),(0x27450e7ec9ab684db5c2,43,43),(0x23475b431afe7b6217980,43,46),(0x2edf0676b38586842df22f,46,51),(0x1472d91e8d08c02aad94a,49,57),(0x21db04cd14d39a14f6f94,54,56),(0xb5216e0bea187b054461e,54,58),(0x5bae8d608ad47c87f84629,56,58)]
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
theorem conclusion : AffineWireTree.Solves t3412 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3412

namespace W113Vega13.C04.N3413
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3413
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3413.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x7aeb2bc434742fe9c0c84,0x11021000011,[.raw 2 0x3d7dff5 10 0x13402013b020b020306]⟩,⟨2,0x8f0caccf1cf446fde8e,0x111021000011,[.raw 2 0x357dff5 8 0x12c02013b020304]⟩,⟨2,0x357772c7a629f776e8a42,0x111012000011,[.raw 2 0x3577ff5 29 0x12c02053b193a2d390a31012b02210620061802160611040f0c0e3c19]⟩,⟨2,0x9cf5c9f44a25e7e1beea8,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13b020304012c02]⟩,⟨2,0x9a6310c977aa5ca7c10ea,0x10110201100,[.raw 2 0x3dd7f5f 27 0x13702072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x65e761fa0dfcd7ac9ccd8,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x2ab52274d9f9794f9c64,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013502]⟩,⟨2,0x14ccd7551b8bef5a63b2e,0x1100102111100,[.raw 2 0x17df55f 25 0x2d39282e022b0220021f021914121211140f020e5f15013402]⟩,⟨2,0x3bff184bedca4ec6c73aa,0x1010010200110,[.raw 2 0x1df7fd7 29 0x139013301310222081e32052d142c012b0c1c021b021a0a180c123c13]⟩,⟨2,0x5942d33fcae2a4e163ece,0x1102111000,[.raw 2 0x3f5f57f 8 0x13502012e020c04]⟩,⟨2,0x1200afe2700c428cc6512,0x101102111000,[.raw 2 0x375f57f 12 0x135020b0401390131012e06]⟩,⟨2,0x28dbfd96e63d8b6381f8c,0x1000120110100,[.raw 2 0x1fdf5df 8 0x13b02012c020304]⟩,⟨2,0x5f5d6b41fd9185b3fffa,0x1110210000111,[.raw 2 0x15f7fd5 10 0x1310224020b06013502]⟩,⟨2,0x49b0da5a1ae7727766a4c,0x1011010000211,[.raw 2 0x1d77ff5 11 0x131021932012b01261907]⟩,⟨2,0xcda3f9e57e05ac0ff0e2,0x2011010000111,[.raw 2 0x3d77fd5 8 0x131020139020b04]⟩,⟨2,0x126d82a0a256be6e23dde,0x1101001210011,[.raw 2 0x177ddf5 27 0x72b02de230420021e041a02164c134812020e4a0d02ed15013702]⟩,⟨2,0x11076164f3d1875d0540a,0x1101211001,[.raw 2 0x3f5dd7d 10 0x1280201330222020c06]⟩,⟨2,0x35c29af1393bb89eaa46,0x1001001210011,[.raw 2 0x1f7ddf5 31 0x5f395f31042b01b4230420261d2a19041602132812020d01c8170137020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3413.length) := [(0x2c32156a37022575a60b38,3,15),(0x5ab6978b098469ad50b80,3,33),(0x174ed28d989d2d00a090f0,11,18),(0x67429b597b651de9ea4f8,12,13),(0x2b2027c9c3cfc5a3db414,13,13),(0x3ea2572dc9d9dc4e8974,13,16),(0xaf79175093c9ff6aab128,13,26),(0x113ea6127224d790851fa4,13,36),(0x3d3bdec717824fbd59ba,13,43),(0x75c78c8f2c5ba6ab6ae4,14,14),(0x17bad33debfe1c7a27d652,14,45),(0xc820546d7cadccb0a5328,14,49),(0x68cb0070731dabf56fa78,15,15),(0x8bd7d8de3d4d56df7acc,15,16),(0x59c08b4c21ac6cf36c690,15,29),(0x1dbde8790997cf186faf98,15,34),(0xcdd41f386e833baa42d34,15,36),(0x1541de7faf2d7b5cd6cc,15,43),(0xec25cff308235aeee29ce,15,57),(0x234f8fa26c1b7281f96a8,16,34),(0x10406dc247f4bd36dd3b4,16,43),(0x191c2347a1caff56da550,17,43),(0xf1f5a98f3e121a4db3f3c,18,18),(0x201dbbd2489b127dd0158,18,24),(0x842415b68111dcf4b6124,18,25),(0x1bd6bddfc7f8cfbe2ef48,18,26),(0x158447b70f3045e98362a,18,43),(0x26a437ce1ff0a08b7657c,18,45),(0xff19c4443ba267aa30f86,18,50),(0xa76b1872db7dd9e175c0,19,43),(0x32063cdcbccb77dd0fb02,20,54),(0x813add821a196fad3eea6,20,57),(0xf1e5b3040f2313e04be5a,20,58),(0x5b16a6d5e28ae736062a6,22,54),(0x438fd5eaa9ed5b2901fdb0,24,34),(0x756389cc13610c579982,24,43),(0x4e3a51636f8436fc5b892,24,57),(0x4263eb513df8173e4b2e4,25,49),(0x224c90c83e31775e163138,26,34),(0x8982150bf83351c81abb8,26,36),(0x78f95a838a0a9dc03420,26,43),(0xa9e616e7c3e404a860ac0,26,54),(0x17e8b22c5917dc02224a2e,26,57),(0x1a0398ab81ecfdc6eb958,29,36),(0x80b2fb1a5e485c833df8,29,43),(0x11de65174a88b656dfd8,29,46),(0x22abcb3144e95095d92f4,29,50),(0x19c35a8ab065a5b619076,29,51),(0xaeb652e2884dbca028e6a,29,55),(0x19c24747a5781ec04acb28,29,57),(0x4ad9b2d9b9a9a4565854,30,43),(0x8ccfe8e41245bbbd83a68,30,54),(0x126492179d7a78ba1d2304,31,34),(0x21defffa22be6ba3c0ce80,31,35),(0x1ddbb7adaec3cabba2ee3a,31,49),(0x27496d0548b048a7109494,32,36),(0xc97e286b472fd90dece26,32,55),(0x48b7012ac2fd76d264f20,32,57),(0x3acde909ac2a3de39b812c,33,36),(0x5196e97a547f0adfbc21e,33,54),(0x3a6bfafb6a85fc075ce46,34,41),(0xbce4dd803408656c2b4e,35,39),(0x29c7e9e74a9db4fbd1a0b4,35,45),(0xdf92c080af5127c37c3e,38,57),(0x1292f4266ae7ba791e4f,41,43),(0x18278f7e02674ad3bd9,41,54),(0x1819bc40f7bfd09e4d210,41,58),(0x32f382c01cc1ba003c49,42,49),(0x1e84a086bcbfd2e97c71,43,45),(0x374385e8db9e2c1b7cc748,49,59),(0x65db82e6583c80677b044,56,56),(0x256b27c521797f40a43625,56,58),(0x14c99c5c0aa37e45ba14bb,57,57)]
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
theorem conclusion : AffineWireTree.Solves t3413 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3413

namespace W113Vega13.C04.N3414
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3414
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3414.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x5aefa,0x11012000011,[.raw 2 0x3d77ff5 10 0x1340201380133012f06]⟩,⟨2,0x39656,0x10110201100,[.raw 2 0x3dd7f5f 27 0x13702072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,44243,0x100102111100,[.raw 2 0x37df55f 11 0x1932012b01261907013002]⟩,⟨2,0x281c7,0x1100102111100,[.raw 2 0x17df55f 10 0x1380133012f06013402]⟩,⟨2,30471,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1330222020c06012802]⟩,⟨2,22455,0x1110010200111,[.raw 2 0x15f7fd5 12 0x13801330130022208013502]⟩,⟨2,5638,0x1112010000111,[.raw 2 0x15f7fd5 8 0x131020b04013502]⟩,⟨2,54632,0x1012010000111,[.raw 2 0x1df7fd5 8 0x131020135020b04]⟩,⟨2,53232,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,2840,0x1010010200111,[.raw 2 0x1df7fd5 12 0x13102240223060135020b04]⟩,⟨2,14627,0x1102111000,[.raw 2 0x3f5f57f 10 0x1350201380133013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3414.length) := [(1831,0,0),(3042,0,1),(3582,0,2),(3255,0,3),(3066,0,4),(2785,0,5),(2750,0,6),(3778,0,7),(3141,0,8),(3283,0,9),(3805,0,10),(3708,0,11),(3254,0,12),(1742,1,1),(3262,1,2),(3155,1,3),(3278,1,4),(3367,1,5),(3372,1,6),(2996,1,7),(3082,1,8),(3256,1,9),(3009,1,10),(3070,1,11),(3114,1,12),(1731,2,2),(3141,2,3),(3181,2,4),(2975,2,5),(3033,2,6),(3556,2,7),(3168,2,8),(3001,2,9),(3617,2,10),(3078,2,11),(3136,2,12),(1616,3,3),(0x5b4106,3,4),(3206,3,5),(3237,3,6),(3252,3,7),(3253,3,8),(3243,3,9),(3215,3,10),(3240,3,11),(0x680066,3,12),(4782,3,23),(0x44197,3,24),(0x1b2d87,3,32),(0x68a0d,3,36),(0xdbd21,3,47),(0x16c393,3,49),(0x1b2aba,3,55),(0x4393ad,3,56),(1624,4,4),(3306,4,5),(3314,4,6),(3055,4,7),(3241,4,8),(3251,4,9),(3029,4,10),(3170,4,11),(3253,4,12),(0x21cec9,4,34),(1734,5,5),(3510,5,6),(2774,5,7),(3143,5,8),(3505,5,9),(2726,5,10),(3325,5,11),(3243,5,12),(1751,6,6),(2751,6,7),(3166,6,8),(3466,6,9),(2695,6,10),(3256,6,11),(3257,6,12),(1931,7,7),(3241,7,8),(3179,7,9),(3927,7,10),(3564,7,11),(3232,7,12),(1549,8,8),(3619,8,9),(3154,8,10),(3739,8,11),(3279,8,12),(1268,9,9),(3166,9,10),(2215,9,11),(3300,9,12),(1988,10,10),(3701,10,11),(3223,10,12),(0xb38e4f,10,36),(25168,10,55),(0x3ac577,10,56),(1047,11,11),(3334,11,12),(1643,12,12),(0x10721c,12,15),(0x1f876b,12,35),(65892,12,55),(0x6babf,12,56),(62952,13,18),(59210,13,34),(0x265a9,13,35),(0x49767,13,45),(5061,14,43),(0xc4952,15,35),(5608,15,43),(27647,16,43),(41470,17,43),(0x71087,18,18),(0x3a808,18,24),(0x1e4ca,18,26),(0xabfe1,18,36),(41805,18,43),(0xa3ba9,18,45),(0x645cb,18,50),(0x10ed80,18,56),(2201,19,43),(5310,21,43),(5,23,43),(0x1da83,24,29),(0x19ba99,24,34),(15484,24,45),(0x2fea2,24,48),(32903,24,52),(3983,25,43),(5263,26,43),(0x5b38a,26,49),(0x5fdb8,26,52),(0x4bacc,26,54),(0x12c746,29,36),(55225,29,45),(0x19317,29,50),(0x7689e,29,51),(3932,30,43),(58632,32,55),(0x23fa1,32,56),(85896,34,35),(0x7fee5,34,46),(0x2c35c8,34,50),(0x137b9d,34,51),(0xab923,34,52),(0xe546f,34,54),(0x39c625,35,36),(0x2e8c7,36,45),(0x7655b,36,49),(0x2c132d,36,54),(9774,37,43),(0x23832,43,56),(0xaacfe,45,50),(0x35c7fa,45,54),(0x6ca1f,45,56),(0x8986f,49,50),(0xb551f,49,56),(0x35e69,50,54),(0x1ad9f,54,54),(0x2cd3c,55,55),(0xd6510,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1d913,![4,4,-3,0,3,-1,-1,2,-1,0,-3,0,0]),(788,![9,0,-6,0,0,7,6,4,15,-30,6,-40,2]),(1514,![34,-11,24,0,-10,-28,-29,38,0,-10,40,12,-1]),(619,![1,-1,2,0,1,-3,2,-1,1,-1,-1,1,4])]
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
theorem conclusion : AffineWireTree.Solves t3414 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3414

namespace W113Vega13.C04.N3415
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3415
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3415.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x13007a1ddb572cef7358,0x11012000011,[.raw 2 0x3d77ff5 13 0x134021932012b0126320c1909]⟩,⟨2,0xe62cab46c0b0b5c32e8,0x11011000021,[.raw 2 0x3d75ffd 35 0x134020196375032502f0b2b4624018c22121d041a0e1812123210400f018c0302931b]⟩,⟨2,0x7873bb1d7a97db42600,0x100102111100,[.raw 2 0x37df55f 11 0x1932012b01261907013002]⟩,⟨2,0xb4d0cb174581fa42810,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013502]⟩,⟨2,0x1813f176d95a935f4584,0x1101001010021,[.raw 2 0x177ddfd 32 0x13702283632354134022b0182241e2332220620041e0618041616100e0f731b]⟩,⟨2,0x94f0574cbec813b7ce0,0x1012010000111,[.raw 2 0x1df7fd5 8 0x131020135020b04]⟩,⟨2,0x6c3d749fb12b23637b4,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1330222020c06012802]⟩,⟨2,0x14c7777b34ff077fae8,0x1110012000110,[.raw 2 0x15f7fd7 8 0x133020c04012802]⟩,⟨2,0xa1a80920b16a7da67cc,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x346df4482fe75f13dbc,0x1011010200110,[.raw 2 0x1d77fd7 13 0x1930012b012632221909013202]⟩,⟨2,0x1671657187e7828d78,0x1102111000,[.raw 2 0x3f5f57f 8 0x13502012e020c04]⟩,⟨2,0x214724cf8b4f9f5f968,0x1100100111120,[.raw 2 0x17df55f 35 0x196375032502f0b2b4624018c22121d041a0e1812123210400f018c0302931b013402]⟩,⟨2,0x48315e6e9a1012eb9cc,0x1101211001,[.raw 2 0x3f5dd7d 10 0x1280201330222020c06]⟩,⟨2,0x449822b59a203fd92c,0x10110100120,[.raw 2 0x3dd77df 17 0x1934012b012632243222190b0137020304]⟩,⟨2,0x340d77eb8b9306832a4,0x10110101120,[.raw 2 0x3dd775f 32 0x283632354134022b0182241e2332220620041e0618041616100e0f731b013702]⟩,⟨2,0x586d24d5c194ce773b0,0x100101111200,[.raw 2 0x37dd57f 11 0x1932012b01261907013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3415.length) := [(0x1b93c2c79dcfca0d7b10,3,32),(0x12f09f853d538ad0b324,4,55),(0x50339bb6a99d83f00a0,11,43),(0x679111839460ddbcdf8,12,43),(0x21f0b8d714db78abee0,13,13),(0x36295974399786d9d2c4,13,49),(0x2266df7ffb514d9542c8,13,50),(0x2693c688029ae792be58,13,55),(0x1164aebf7cdd0a3463e8,14,34),(0x180fa4dc9910cc7ece0,14,43),(0xf11873a6bf395fa0934,14,54),(0xc4ea9d0105b9d5e9714,15,15),(0x826dcc4814b0ab50bc0,15,33),(0x1ef312bda6ac969e8ed4,15,46),(0x14d00c43002acb59f798,15,49),(0x2afb46411f4ec98e564,15,54),(0xb32add7674836a75988,15,55),(0x75cf3dd81c0a2692d68,16,36),(0x1e28578cccf9ecb7ca2c,16,54),(0x1a2da3ccb4ac14e2076,17,43),(0x61202b9f358acf6e3dc,18,18),(0x123c0a16c82dee42688,18,24),(0xbd7a51aaad619d072a,18,43),(0x3001b16d738cdae0620,18,50),(0x46ad813c031fe92d2978,18,53),(0x207e0424725f2d895380,20,36),(0x9154794d18da5d999808,22,36),(0x54c812f5bb93959b1cc,22,54),(0x10d02b711477d9738830,23,36),(0x647bc274be1741d8d8c,24,45),(0xe503ae5278f49cc96c8,24,49),(0x2cd55692b862c7cf3f00,24,52),(0x32ed4d0d39a822a3ce50,24,55),(0xf0505f26f3339ca0c0,25,29),(0x1f4223a90e16a568a748,25,34),(0x26a846e7d6f5a4999828,25,49),(0x398ed87d766cc7095c4,25,54),(0x13d83ba0481e62af7ba8,25,55),(0x670860bbc15ea30d90b8,26,34),(0x1d0389f035f52082dad0,26,54),(0x332d786a9f95a62c94c,26,55),(0x1bbccf2e258388995f00,28,35),(0x116a2e8e257e3311092c,28,50),(0x1a0a9f31aa9b721d49a0,28,51),(0x3fe2d37db68c64f0fd0,29,35),(0x2e6a0639641eb21b1900,29,50),(0x289a49299791396d4d6c,29,51),(0x3418765127265e665098,31,34),(0x458904c68354a4c50d8,31,49),(0x3040aef91433854fbc7c,31,54),(0xf0505f26f3339ca0c0,32,32),(0x19026dac3f9fc114c938,32,35),(0x1a976097ed7aa638e2c,32,43),(0x9a2059db9cfbfb8b568,32,51),(0x4bd05784ea1d0236f400,33,36),(0x6d9aa19230ecc7f7ab4,33,50),(0x3725ca1fed4bd7c96038,33,55),(0x467b4007538b95101ec,34,38),(0x76f6a9bbf55c74dcc98,34,39),(0x7dc675c34e5de754688,36,38),(0x21da7bf6afd212b7b94,36,39),(0x78fc91e131c34713d14,36,41),(0x75afd5525089c7394cc,36,42),(0x37e4579083632540d,38,43),(0x2dba2ff864cf3e381fa,38,54),(0x4a521d68ae26185d54,39,43),(0x154e17c3cac744668ae,41,54),(0x1f5480eed5a2b3ce624,42,54),(0xea1b073a164a04a5fe,43,45),(0x151163b0b464faab92a,43,49),(0x325d9f913e768c755768,45,52),(0xd7b85f567ab90bb147e,46,46),(0x3e88047f5c8dc5f7bd0a,46,51),(0x13c3c63acfefccb01db4,49,49),(0x4eddcd17da41fa64a2fd,52,52),(0x183fcf0a3be3ff3cc8a0,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3415 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3415

namespace W113Vega13.C04.N3418
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3418
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3418.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x33e62,0x11021000011,[.raw 2 0x3d7dff5 10 0x1340201380224020b06]⟩,⟨2,0x360df,0x11012000011,[.raw 2 0x3d77ff5 25 0x134021e382336012b02210a200c1f02160a120211320c3c15]⟩,⟨2,0x23ac6,0x1100120111100,[.raw 2 0x17df55f 10 0x1380224020b06013402]⟩,⟨2,28014,0x1012010000111,[.raw 2 0x1df7fd5 8 0x131020135020b04]⟩,⟨2,96647,0x1010010200111,[.raw 2 0x1df7fd5 12 0x13102240223060135020b04]⟩,⟨2,13682,0x1011010200110,[.raw 2 0x1d77fd7 13 0x1930012b012632221909013202]⟩,⟨2,14251,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1370223020c06012802]⟩,⟨2,32802,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138022404012c02]⟩,⟨2,0x1d906,0x1110210000111,[.raw 2 0x15f7fd5 10 0x1310224020b06013502]⟩,⟨2,83735,0x1102111000,[.raw 2 0x3f5f57f 8 0x13502012e020c04]⟩,⟨2,29673,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3418.length) := [(3934,0,0),(8207,0,1),(6630,0,2),(6988,0,3),(6776,0,4),(7697,0,5),(7746,0,6),(6664,0,7),(6863,0,8),(6403,0,9),(6530,0,10),(5409,0,11),(7429,0,12),(0x9b4d25,0,34),(3708,1,1),(6477,1,2),(6911,1,3),(7245,1,4),(6755,1,5),(6874,1,6),(7185,1,7),(7528,1,8),(7230,1,9),(6267,1,10),(6860,1,11),(6764,1,12),(3663,2,2),(6941,2,3),(7752,2,4),(7031,2,5),(7169,2,6),(6784,2,7),(6603,2,8),(7026,2,9),(7404,2,10),(6901,2,11),(7571,2,12),(3587,3,3),(0x3ed6b1,3,4),(7182,3,5),(7136,3,6),(7149,3,7),(7149,3,8),(7134,3,9),(7120,3,10),(7123,3,11),(7148,3,12),(0x1b1989,3,15),(0xadca4,3,25),(0xdcc33,3,26),(0x3bd56,3,32),(0x19694,3,33),(0xeedf6,3,35),(0x111492,3,46),(0x6fbaf3,3,49),(0x72ca64,3,50),(0x14ea6e,3,52),(3303,4,4),(6640,4,5),(6639,4,6),(7036,4,7),(7639,4,8),(7739,4,9),(6116,4,10),(7197,4,11),(7141,4,12),(95499,4,45),(0x2d567b,4,54),(0x5e439,4,55),(3697,5,5),(7362,5,6),(6822,5,7),(7388,5,8),(7189,5,9),(6831,5,10),(6780,5,11),(6989,5,12),(3652,6,6),(6788,6,7),(7341,6,8),(7009,6,9),(6962,6,10),(6867,6,11),(6959,6,12),(3777,7,7),(7200,7,8),(7531,7,9),(7194,7,10),(7685,7,11),(6633,7,12),(3019,8,8),(6245,8,9),(8079,8,10),(7552,8,11),(7323,8,12),(2961,9,9),(8409,9,10),(7718,9,11),(7440,9,12),(3368,10,10),(6717,10,11),(6117,10,12),(0x231b1e,10,36),(0x1af5d,10,43),(3214,11,11),(7652,11,12),(80436,11,43),(0x11a373,11,49),(4212,12,12),(24754,12,13),(0x4c8d0,12,34),(71701,12,43),(0x26f830,12,50),(0x100ca5,13,36),(4827,13,43),(0x1268f4,13,49),(0xe5b71,15,34),(9302,16,43),(32679,17,43),(50768,18,18),(928,18,43),(13683,22,43),(0x69a65,24,34),(0xe4bb5,25,49),(22364,26,29),(0x69ab8,26,34),(0x1b503,26,49),(0x572d3,29,35),(8362,29,43),(0xe3df6,29,50),(0x6296c,29,51),(0x652c7,29,56),(0x4d1a1,33,34),(0x168db2,33,36),(51106,33,55),(0x47398b,34,36),(33728,34,43),(0x482bf,34,46),(0x5e62e,34,50),(0x2339d5,34,54),(0x15e7e8,34,55),(0x305b9d,34,56),(0x3ef8ee,35,36),(6704,35,43),(0x58e45,35,48),(0x44234b,35,52),(0x48581b,36,36),(0x1bd76,36,48),(0x7ba106,36,49),(0x223b4f,36,52),(728,39,43),(370,43,54),(0xcbf2c,44,49),(0x137794,45,50),(0x1828ce,46,49),(0x1a7f6,49,51),(0x1db432,50,54),(76436,52,52),(0x5af7b,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(31953,![1,-2,2,0,-1,2,2,-2,-2,-2,4,0,0]),(225,![6,-16,17,0,-12,16,20,-25,-19,-21,40,-1,0]),(1773,![6,11,0,0,19,-8,-18,2,-7,-8,15,40,0]),(13,![40,25,-19,0,0,9,11,-9,-6,-16,-13,-5,10]),(765,![2,-10,5,0,-14,-16,-16,6,37,39,-40,-2,-12]),(260,![31,2,8,0,-5,-5,-5,-10,-5,0,2,40,-10]),(278,![40,7,-9,0,-7,19,19,-21,-3,-2,-19,-31,-2]),(2624,![2,7,-14,0,-11,0,0,14,5,-3,17,-7,-40]),(293,![8,21,-18,0,40,-4,-5,27,-18,-27,-7,-9,8]),(625,![5,12,-4,0,7,-22,-23,6,11,18,-13,40,-3]),(572,![5,18,-20,0,8,11,19,-29,-22,40,-39,-13,14])]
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
theorem conclusion : AffineWireTree.Solves t3418 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3418

namespace W113Vega13.C04.N3419
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3419
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3419.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x40a4db26f471d2988,0x11012000011,[.raw 2 0x3d77ff5 13 0x134021932012b0126320c1909]⟩,⟨2,0x11619a168ad60edd6,0x1011012000011,[.raw 2 0x1d77ff5 11 0x130021932012b01261907]⟩,⟨2,0x11275d86f947025a0,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013502]⟩,⟨2,0x12bf28d914098d56c,0x110201000011,[.raw 2 0x35fdff5 24 0x13802012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x1a9f550c17b06a39,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x73f042f82745ac77,0x110101000021,[.raw 2 0x35ddffd 24 0x1380219357d2f7d2d062b0126781a0a10320f0a0d02ac13]⟩,⟨2,0x415c160fca5183b6,0x100102111100,[.raw 2 0x37df55f 11 0x1932012b01261907013002]⟩,⟨2,0x67e434f2dc03105b,0x110012001111,[.raw 2 0x35f7f55 12 0x12e02030401360135013106]⟩,⟨2,0xf54507bb90a60c2c,0x1100100111120,[.raw 2 0x17df55f 29 0x5380a36012b0a22021d021a021804120210040f020d1e031419013402]⟩,⟨2,0x151652b5804d54a6,0x1001010110120,[.raw 2 0x1f775df 23 0xd2b0729012602ac230a1a78183c0d02c50f0138020304]⟩,⟨2,0x9ded47f1ed6a89d8,0x1001010111120,[.raw 2 0x1f7755f 24 0x19357d2f7d2d062b0126781a0a10320f0a0d02ac13013802]⟩,⟨2,0x27fc191214a2d220,0x11012001011,[.raw 2 0x3d77f75 33 0x13402030404d83602933102932e0b2b012a0a2178200a1a78186e120a0e04d817]⟩,⟨2,0x12db5c0a983e176b5,0x110101001021,[.raw 2 0x35ddf7d 23 0x1380203040d2b0729012602ac230a1a78183c0d02c50f]⟩,⟨2,0xec2282d217919fde,0x110201001011,[.raw 2 0x35fdf75 37 0x13802030401c836323401963101962e012b012a192832230196220a20321d01be1802c519]⟩,⟨2,0x67a77adb5d86ead2,0x1012010000111,[.raw 2 0x1df7fd5 8 0x131020135020b04]⟩,⟨2,0xca5d4ba19804a9f6,0x1011010200110,[.raw 2 0x1d77fd7 13 0x1930012b012632221909013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3419.length) := [(0xe40e2771d66c769c0,3,33),(0xdaec2a19ebe690c,3,38),(0x1c8c42f0c8a5635e,3,39),(0x644b6a04b07bbf50,11,17),(0xa9229815ecf1d1828,11,18),(0x563be0da7ede90ce,11,43),(0x31801d18bce078da0,11,45),(0x15c0ada5f6ec57bf8,12,43),(0x1226c23c3087fc498,13,13),(0x8dd8d6e9e4680f4,13,22),(0xe71a67ec8bb444e8,13,25),(0xed17ba8d1eb26f40,13,26),(0x28f390756bf5f74,13,29),(0xf9aff71fdbdfcb08,13,34),(0x20058fd58a4a87e0,13,43),(0x22cc2164150b9e5cc,13,48),(0x12ee182ff6324abe8,13,52),(0x110f8a9cb07551aa,13,56),(0x1143caa38ec5688b0,15,15),(0x2d305e858c6230088,15,22),(0x1e290439d6fa3b18,15,32),(0x37761ebd7f06b9ba0,15,33),(0x5b66c166ed64dcf64,15,35),(0x18b7b51899f64e75e,15,49),(0x1f444625fb3918908,15,56),(0x645de7bfe70d9034,16,49),(0x416fe69aa60e51db0,18,18),(0xe08ead3801f9a1e8,18,43),(0x2bf78c192610499e,18,45),(0x6d2bf36c2c5e73e,18,54),(0x50ec60f53a1cd7278,21,35),(0x208363f98f9c4a312,21,56),(0x1c098cea2dc03c9b2,22,51),(0xf71b65051fddc72c,23,34),(0x410c8fcf7bc85852,23,56),(0x62b67d2d7e7b98888,24,45),(0x46e13ee177dd2e444,25,34),(0x75495463745a5caa4,25,35),(0x7574d7cfef478d4d2,25,49),(0x59f077bc3b9a66770,25,56),(0x52c5e7842baa6dc90,26,34),(0x1e25d795906dd7cb8,28,50),(0x2bc434f3fe313f9ec,28,51),(0x54493bfc8f919b2,29,43),(0x2dace1e0a1d644902,29,50),(0x1c9e899acbdfafeee,29,54),(0x246f1764fb54f0500,29,55),(0x49473b5d6d83555cc,31,34),(0xc3700602984ff7c0,31,35),(0x1b5dd05f949c387d2,31,45),(0xd3f1990756c3f7578,31,49),(0x6a648ce1bd08baa1a,31,56),(0x30b1cf7c61ae7d878,32,36),(0x9c270166573c9494,32,43),(0x5a943e2163dc60b60,32,50),(0x7d26a290f2849009e,32,54),(0x9a1ab24fe8ac8d6e8,33,35),(0xabaefa5e7f797f92,33,54),(0x5e0140b93356ebfc2,33,56),(0x28c2f1f413171774,34,38),(0x5dcdb5df189083fe,34,46),(0x5bddf125491685d4,35,43),(0xc8d1faced2ba680,43,43),(0xc913038d9c590e98,43,45),(0xd8d11b01032b464f,43,49),(0x192a1b446906aa3c,43,54),(0x6c95ec6d2e72d81ce,44,45),(0x113db78e678e565e7a,45,50),(0x8a9a8bc8bd1d7be4a,45,55),(0xb329c0a6b29ddd060,46,49),(0xf4fbbadf42900e2a,46,56),(0x98fcfe3571c343324,47,54),(0x4d2b123ba2edc25c3,49,51),(0x1cbb480a8014d800c2,49,54),(0x457aca2ebee22fb89,54,54),(0x5e3f74cc8b4583081,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t3419 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3419

namespace W113Vega13.C04.N3421
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3421
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3421.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x9d7bd342e4da6b615ea644,0x11012000011,[.raw 2 0x3d77ff5 30 0x1340201af3701af36072b0421481f0419021502124c1102104a0f02ed17]⟩,⟨2,0x163cad31bc7c96fc98a2d0,0x1011012000011,[.raw 2 0x1d77ff5 11 0x130021932012b01261907]⟩,⟨2,0x7349a26f72402530e7b5fe,0x11011000021,[.raw 2 0x3d75ffd 31 0x134021e3814371436032b1e2414220a1d041a06180a121210100f140c4b1b]⟩,⟨2,0x6bc3ac29295d214a1b46f2,0x1101001010021,[.raw 2 0x177ddfd 33 0x13801360131060a352834012b282428220620021f061802160810040f1e032d19]⟩,⟨2,0x561e7ba82b195513bae740,0x1011010200110,[.raw 2 0x1d77fd7 13 0x1930012b012632221909013202]⟩,⟨2,0xe6d09d972fd8144154322,0x2011010000111,[.raw 2 0x3d77fd5 8 0x131020136020304]⟩,⟨2,0x2e54ab273e32b44e88b738,0x1011010000211,[.raw 2 0x1d77ff5 11 0x131021932012b01261907]⟩,⟨2,0x1a2d0c249c747b34db20ee,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1330222020c06012802]⟩,⟨2,0x3a7ed14401b9649f12c144,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x59ba143476aa18f351f0d4,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013502]⟩,⟨2,0x3754e19334c4ad488c0bbe,0x1100100111120,[.raw 2 0x17df55f 31 0x1e3814371436032b1e2414220a1d041a06180a121210100f140c4b1b013402]⟩,⟨2,0x7bbac8b9eefa7978fb3d0,0x1102111000,[.raw 2 0x3f5f57f 8 0x13502012e020c04]⟩,⟨2,0x19155712ab289a1dfe755e,0x1110012000110,[.raw 2 0x15f7fd7 8 0x133020c04012802]⟩,⟨2,0x4f5b075a6e5058c9374ffa,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x1360135013106012e020304]⟩,⟨2,0x12890b4ec927bcec32764a,0x110110200110,[.raw 2 0x35d7fd7 36 0x3f43305ee2d1f2b0a2a0b290fd0241bde2264206e1e02b61b641801d20f11fc19013702]⟩,⟨2,0x317d693d403a0cb1309eda,0x101001011021,[.raw 2 0x377dd7d 33 0x1380201af3601af344b31062b012a01fa2464220a200a181e162814320f01fa19]⟩,⟨2,0x191d7ea05f339394e761a6,0x1010110100120,[.raw 2 0x1dd77df 33 0x1af3601af344b31062b012a01fa2464220a200a181e162814320f01fa19013802]⟩,⟨2,0x2d966f61872f190f69b22,0x10110101120,[.raw 2 0x3dd775f 33 0xa352834012b282428220620021f061802160810040f1e032d1901380136013106]⟩,⟨2,0xc50401033511fb30e55b6,0x1101211001,[.raw 2 0x3f5dd7d 10 0x1280201330222020c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3421.length) := [(0x6190a928a249286b8e21bc,13,13),(0x1b6d7f2fcc0050a0800fbca,13,49),(0x10fd846837afd801d0ba6,14,43),(0x9a38a87b6e31bc144dc260,15,15),(0x4ffb5e164b424149c37bac,15,33),(0x17dffc765c397b92e247be,15,43),(0x9fbbe08c145a98f42b7c5c,15,46),(0xf22061203f3d0ef0f8b28a,15,49),(0x9b26ab010ebbed2050e9a,16,43),(0xc524322cd482d9b6df80c4,16,50),(0x106a4c779fba9ba900b2fe,17,43),(0xd83c1983b3396f31d57368,17,54),(0x309eb9375737c35779f694,17,56),(0x92829f8a17b00465f50ae4,18,24),(0x3d13366102ab72f2cf470,18,43),(0x5bedca2b9b5280e8dc44d4,18,54),(0x54f4e845d36b5850d88e5c,18,55),(0x2c6eb457535db18d08460c,20,36),(0x2abcb9177dda1a5f6a11b04,22,36),(0xd4ccc1759b63dee1672e8,22,43),(0x20c330a34702660ffe114ac,23,34),(0x43b99d9351f09a1e2fa610,24,45),(0xb04c8ce243dd4847904e36,24,48),(0x12011ab657e454d65bf4186,24,49),(0x7c8953f2372a2a389117b0,24,52),(0xff5f1842ce1a810ef9e2fa,24,54),(0xcb4126d4a660bf863936f4,24,56),(0x28ce09279b42f4e717125a4,25,49),(0x1ae45039f29f7c15be198a,25,54),(0x19f9f1efb77858a790023a4,26,34),(0xba62bf09ce37ae7041d722,26,49),(0x167868e1199c0e87f88f1a2,26,56),(0x7ea68c58e7a89f10b566b2,27,52),(0x55597e0757adffa13d5948,28,36),(0x11f9a3afc97b4b0cf967ee,29,43),(0x2825947f93df9a0e8734d96,29,50),(0x13fc2bf3ff891276203961e,29,51),(0x11a43687cc0b9fd24b7fc84,29,54),(0x23adc090e635a15e248e3c,29,55),(0x5029e8569ff614b46422de,29,56),(0x6ec884052d7b01f690cf48,30,34),(0x1e805b3e765dd0a53715fe0,31,49),(0x2582f61dbf61b3581aee,32,43),(0x126bec561e1cee60a315ba6,32,51),(0x7c86b88ea0480747f39676,32,55),(0x136800cb03a49764132550,32,56),(0xe13c1cf0ddbe8f9b5ab534,33,36),(0x3147d58ca70a5232e9fc2,33,43),(0x3c897c92f62866a29ac12e,33,46),(0x6fcf8c81dd2a7483efa892,33,50),(0x851f331cfef19fee303428,33,56),(0x65c3e689c71671fcbbec30,34,38),(0x15dc6a3115f7e8176e9fde,34,39),(0x3d1e4506d46d9426f1353a,34,41),(0x203e9ab919198a1aea2dcc,34,42),(0x5c9c35c9de7aab2d6f6268,36,38),(0x4e1a3fc6bcdf5dc369a538,36,41),(0x1410207dd7080e6740cc9a,36,42),(0xad471a14d5f8a3236ee98,38,52),(0x1acfa77d4b2e05582f63b4,38,56),(0x27ebb7d1fd704d8cb9c85,39,43),(0xb76a1d6bf88548da06daf,39,52),(0xa0e45f9b7ec97089a95e3,41,49),(0x463b2c7618faca7d0fc33a,43,49),(0x41a6532c92d7861ffc36dc,43,54),(0x191b3626c58bc6725e2f0d4,45,52),(0x14b713cf712dba0fa381b9a,46,46),(0xfde425c306239ba835af7d,47,55),(0x76a038f62f14dade786d4,52,52),(0x4e6eff2af0e6c4765b24b94,54,55),(0x8edecc58a9fb024633364d,55,55),(0x16570790436c2e8fe5555ed,56,56)]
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
theorem conclusion : AffineWireTree.Solves t3421 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3421

namespace W113Vega13.C04.N3423
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3423
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3423.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x624bf4cf5e7f6f4,0x11012000011,[.raw 2 0x3d77ff5 30 0x1340205396e377336052b0220301f02190217021504123211320f01f519]⟩,⟨2,0x2ae3c5325f62f7e,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013502]⟩,⟨2,0x1212f67948bca16,0x1012010000111,[.raw 2 0x1df7fd5 8 0x131020135020b04]⟩,⟨2,0x835fdb511ef450,0x1100100111120,[.raw 2 0x17df55f 32 0x46391e3637320f2d092b5022121d021a2c1828122810120f0a0d01b91b013402]⟩,⟨2,0x124f8e867342d58,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3423.length) := [(0x2587d4806db9220,3,13),(0x1431f6d694761e0,3,25),(0x7c894515507d810,3,26),(0x1799de7bfe4948,3,31),(0x4f8edcaa0f9da20,3,51),(0xac4c0f9be443e08,7,29),(0x64acaa91ede2fd84,7,49),(0xce48757d3ff366c,11,15),(0x2037575bcce6a4c,11,33),(0x1b58913930128cfc,11,49),(0xc7f8c3e1e2715cc,11,52),(0x10bb588c6e3c090,13,24),(0x1bd53e21d0d6cc4,13,34),(0x221553d5e9aa74,13,43),(0x628c76a20e096da,13,49),(0x2ef1d862269cb54,13,52),(0x1a2ac364fa64b6,14,43),(0xb594e1da72bcf60,15,50),(0x6d88b8e8e80ac96,15,57),(0x1b74f659ee7958,16,43),(0x30b049d86938c7c,17,34),(0xc26058e6fc5906,17,43),(0x67ff49f29d93cec,18,18),(0x185342474f07730,18,24),(0x10c78b198d15c48,18,26),(0x4a17b08a0168f4,18,43),(0x2ef1d862269cb54,18,54),(0x12ee8ef8eaa62e8,18,55),(0x1348a3e6088871e,19,57),(0x2698964caa0ef0a,20,50),(0x38d900f075e2324,21,57),(0x7ab56b0195baedc,22,36),(0x15de2679a0d64a,22,43),(0x153e5e4ff6c2cc,22,50),(0x2b1d25b86805ab2,23,57),(0x1ff8624ff8b4948,24,24),(0x115bb1fd481d5df8,24,34),(0x82e05e91e86395c,24,36),(0x944996181406504,24,45),(0x59b22d73ef78810,24,52),(0x126bfcf24d3ee9e,24,57),(0x7e4b5a561892db4,25,34),(0xa3e6896d6000280,26,34),(0xf81ef6be3a9043c,26,36),(0x4b25f8b5f311ab8,26,49),(0x75d2b847fe0fbf8,26,52),(0x737d450cdfa0254,29,34),(0x518e851d97a5720,29,36),(0x386df795237c82,29,43),(0x93097fab47f230,29,45),(0x7f1998c2b6b4f46,29,50),(0x447a1e57c33053c,29,51),(0x1c2016b7a12555c,29,54),(0x830436c1082fecc,30,34),(0x40e7ecd60816938,31,34),(0x54a92ba1b080edc,31,36),(0x15a49547b38fe9a,32,50),(0x1604cd4d4ef2ad4,32,56),(0x24a348815b6c150,32,57),(0x49a4a0d23f49548,33,34),(0xa8749ff23691dbc,33,36),(0x1f1eec2f5e36fd0,33,57),(0x123ed29da5e040,34,38),(0x7bbc6ceb9cb48c,34,43),(0xbafd3a8811cee8c,34,50),(0x2b1ba645227b1598,36,52),(0x71455242f1d97,38,43),(0x64e72de506b98,38,57),(0x13d191eff3d5c,39,43),(0xd201428a8e719,41,57),(0x620b3156fd035f,43,49),(0x2bc7fc48e98cf6,43,54),(0x875128aa5d9023,43,57),(0xaae790c85fa7288,44,45),(0x2ea13d3f536bac2,44,52),(0x1d30979da02aac74,45,50),(0x10baafd5858a46a9,45,52),(0x7a5088e6a1de329,46,49),(0x4cef929088fa432,47,57),(0x6ffa8ca40f7bed5,49,51),(0x29e1d7a090d65dd,49,54),(0x12754a991f2c4c4d,50,52),(0x68c364659acd17d,50,53),(0x722bb60ba26d72,50,56),(0x209261710ff2b6d,55,57),(0xdd7e3c942b15295,56,56),(0x31bd60218e74b4a,56,57)]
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
theorem conclusion : AffineWireTree.Solves t3423 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3423

namespace W113Vega13.C04.N3426
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3426
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3426.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x10ae6527b1778bc0a0c5efb6a,0x1000120101100,[.raw 2 0x1fdf75f 8 0x13b02012c020404]⟩,⟨2,0x22bdfa3aafe906f494a2ffd3a,0x1000210101100,[.raw 2 0x1ff775f 24 0x13b020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x4eb660c1e00c167d5ac29514,0x11021000011,[.raw 2 0x3d7dff5 29 0x134022d3b053a053905332d32022b021a10180612160f140d460b5f19]⟩,⟨2,0x8328844028d0b3b209bcb276,0x11012000011,[.raw 2 0x3d77ff5 30 0x1340201af3701af36072b0421481f0419021502124c1102104a0f02ed17]⟩,⟨2,0x9795416288c7449540c11f8e,0x111021000011,[.raw 2 0x357dff5 8 0x12c02013b020404]⟩,⟨2,0x42e2027136132a5d1a07bf88,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13b020404012c02]⟩,⟨2,0xf9790f7469303efe88cd180,0x1011010200110,[.raw 2 0x1d77fd7 33 0x2ac3802ac3701963102ac2d192b07290d2604d82246163c143c0d068717013202]⟩,⟨2,0x14fa835643fa600bf33060ce6,0x1001010200110,[.raw 2 0x1f77fd7 34 0x553b3c393737019636733101af2d072b6e22241a0c181a160c120289190132020a04]⟩,⟨2,0x1070f14107efd2f32ddefb6f8,0x1011010000211,[.raw 2 0x1d77ff5 11 0x131021932012b01261907]⟩,⟨2,0xa9ff02ef33dcc93c970de2d0,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13b02482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117]⟩,⟨2,0x2d5eef575b8d06172ea301cc,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1330222020c06012802]⟩,⟨2,0x28d68d7f75c8f7e1a290a2c4,0x1010010200111,[.raw 2 0x1df7fd5 12 0x13102240223060135020b04]⟩,⟨2,0x3453d7bce544fb6c76e4c1e8,0x2011010001111,[.raw 2 0x3d77f55 8 0x131020304013602]⟩,⟨2,0x111c41c28d52f52e0711ac51a,0x111201010011,[.raw 2 0x357ddf5 24 0x329012702261e21661d0a1b141a0a160a12029813013b02]⟩,⟨2,0xfd09e15782f64a6c80b8acfe,0x100102111100,[.raw 2 0x37df55f 11 0x1932012b01261907013002]⟩,⟨2,0x4bebf5a64c4f6f5bfb6d5ee4,0x1011010200011,[.raw 2 0x1d77ff5 13 0x1300222041932012b01261907]⟩,⟨2,0x3929b379863acfa490670138,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x53a3b6d7282f9007732082c,0x110012001111,[.raw 2 0x35f7f55 12 0x12e02030401360135013106]⟩,⟨2,0x322dd65bc65f4da8903c58a0,0x1100100111120,[.raw 2 0x17df55f 27 0x53a0f36012b0a22041d041a04120210040f0a0c1e031917013402]⟩,⟨2,0x2dd072ed50fcd08f5fae644a,0x1102111000,[.raw 2 0x3f5f57f 8 0x13502012e020c04]⟩,⟨2,0x43970d1fc3ea2b40aab2f626,0x1000120111101,[.raw 2 0x1fdf55d 10 0x13b0204020006012d02]⟩,⟨2,0x3568c3c24eb1db81ed38c092,0x11011001021,[.raw 2 0x3d75f7d 25 0x134020304143b1436032b2822081d061308120e0f080d3713]⟩,⟨2,0x11c65ee7d3f0b22c98052d0a,0x1100100110120,[.raw 2 0x17df5df 25 0x143b1436032b2822081d061308120e0f080d37130134020304]⟩,⟨2,0x34f362352ce20668b4a04776,0x1001211011,[.raw 2 0x3f7dd75 33 0x2d37193519341932142d022b46220821041d041a0819020d4603501b0138020b04]⟩,⟨2,0x856c78f3995fd7f7a9e5b3ea,0x1101211001,[.raw 2 0x3f5dd7d 10 0x1280201330222020c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3426.length) := [(0x8ffc75d202cf27603e3d6186,3,41),(0x2660cebf05bab6c1f79322b7c,13,14),(0x8df6537b2b4cdf357c295e6c,13,18),(0x2b12416b3c717ae8c67936fe8,13,45),(0x156b91574eb2f29f2212c5e00,15,15),(0xbfbd9e14a4e7acbb5494a4e8,15,16),(0xbf1b9c56d0cc4201d7345e64,15,46),(0x1ed9d32f5e962c290ce803c2,15,50),(0x2be9e46ecb423b8046d2500,15,59),(0x8fcd0976b309b61e0b11e490,16,26),(0x155d7cba77c9e398359eba00,16,43),(0x126e0d88b720f1fcace0e168,17,55),(0x17bb9adb12d0fcb15dd84b724,18,18),(0x3163a9661adb605cd8750712,18,43),(0x36e38d82cb401e3d83a328a6,19,43),(0x1a0b779f2e1f9824b3bedb44e,20,50),(0xb514be2bff47f09737fc85e0,22,31),(0x12da4e0198ffa63270a9b5dd4,22,46),(0xd8211772210dce16e13753fc,23,55),(0x1fff5c007dbbc4c8364527a2,24,43),(0x17890965789ab8933a6946bd8,24,53),(0x1ce38f99a1855ae8aa28df64,25,28),(0x17d241e22b8c7364665c5c70a,25,49),(0x162df146be030eb61347b979c,26,26),(0x16edb313da542159f6f20f718,28,29),(0xaaa8b893ae3cfd1b924fa0a2,28,50),(0xb18b3216ce947eba6d681e44,29,29),(0x3692fb8caf995b307774b902,29,43),(0x564472beb08aa99dc51c4008,29,45),(0x21e817b6fad6fcc8313c5d69c,29,50),(0x16d1fee0540d3061653d64b38,29,52),(0x25e1a23f3a3d7643bb80d0af6,29,57),(0xd38561146faa047edf49b6f0,30,49),(0x16a4c3797c81c8d3c0c2d96c8,31,34),(0xd298531ff8554f73c91bbb84,31,56),(0x1e3ce3a5d8c28150b43efcadc,32,33),(0x9947a2c0def7a0e0f750728,32,42),(0x1cdc6df92c0db59686dc160,32,43),(0x18d680f662e33f3dc1175314,32,46),(0xa30a66d8e7bb35204d17bfdc,32,56),(0x2b92fb90cd2ab692d02ab2c9c,33,35),(0x12685b5e3c13a185979e5773e,33,46),(0x16fcb345cf412818413b15ade,33,50),(0x5f2e667e97c39bdd11d4daa2,33,54),(0xc5be15e59e2e377f54fd9380,34,38),(0x1314dbfaddf70651b2e97acc,34,39),(0xc24a6647279f19b10dee4b9e,34,41),(0x4ecf7469f2d575d07330592,34,42),(0x670532e8d1bce48f66789f7,38,43),(0x9c0e8ecb20907c99a9f4acc5,38,45),(0xe282bbb73b78077ddffa4cd1,38,50),(0x2e0ad4259e45892d72afff6b,38,54),(0xa8a1bce7006a1840a83e5887,38,55),(0x12bca24b364032e1dd69942e9,38,59),(0x7c1fde82c8fbe5ae0b59f1d,39,43),(0x1ca80c9b4c7f5d27a1ae3077,39,45),(0x148aede418833b3333fd829e,39,58),(0x174ff84e76338d9cbc4179,41,43),(0xb31ded7dca1f172e88f2a7d,41,50),(0xb1a85ea3d539f646608c785b,41,55),(0x371003136fa034cba8e0ed11,41,57),(0x2c12a5b8a4181ea2400a64b,42,43),(0x2c5d6203e0c89de60e9692ec,42,50),(0x47a2b2160fd14f2060e854a,42,51),(0x3a0ee0856ee3ea2207156f98,42,52),(0x1d27ef79eb0d4990600cfe5,43,54),(0x3d100376ff98a12f84d47916a,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 120
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t3426 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3426

namespace W113Vega13.C04.N3427
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3427
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3427.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x397659759ba5bac817f0,0x11012000011,[.raw 2 0x3d77ff5 30 0x1340201af3701af36072b0421481f0419021502124c1102104a0f02ed17]⟩,⟨2,0x1c5646f46a650924ded0,0x1020110101100,[.raw 2 0x1fd775f 8 0x138020304013b02]⟩,⟨2,0x7ff4713c5fd57a22340,0x121001010011,[.raw 2 0x377ddf5 8 0x13b020138020304]⟩,⟨2,0x7fb8c8fe53a98cba340,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013502]⟩,⟨2,0x8e23b3058b159adf7a0,0x1110012000110,[.raw 2 0x15f7fd7 8 0x133020c04012802]⟩,⟨2,0x94105bffeb62f652310,0x1002110100100,[.raw 2 0x1fd77df 10 0x139020c04013b020304]⟩,⟨2,0x954324b7d31806596e0,0x1102111000,[.raw 2 0x3f5f57f 8 0x13502012e020c04]⟩,⟨2,0x124968158241e933d570,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x1360135013106012e020304]⟩,⟨2,0x7fb547df3b60c960fb0,0x1012010000111,[.raw 2 0x1df7fd5 8 0x131020135020b04]⟩,⟨2,0x4be056267c89e94f810,0x1100100111120,[.raw 2 0x17df55f 27 0x53a0f36012b0a22041d041a04120210040f0a0c1e031917013402]⟩,⟨2,0x482cf42c0e0140ce010,0x112001010011,[.raw 2 0x35fddf5 10 0x13b020139020c020306]⟩,⟨2,0x3a09a34b61f62c58140,0x101101210000,[.raw 2 0x375ddff 21 0x13b013901360135020b020b013102240223020308]⟩,⟨2,0xf252ac3734b50acc70,0x101001210011,[.raw 2 0x377ddf5 35 0x1823b4139018232412d062b01a02346220c1a0e1912132212140d0284190138020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3427.length) := [(0x4d1f057cefe7a04c5c0,0,15),(0x2f9be071bc6264b104e0,3,16),(0x19038c62ae02c44400e0,11,14),(0xb3e81eea867a8e16d070,12,56),(0x881e9495aee81ad1c40,13,13),(0x22c8e15bcc060b9f2620,13,49),(0x111368ec24d4b13394a0,13,57),(0x1a3d36136e3a783942e0,13,59),(0x83ec1707baf8d5a7b6,14,43),(0x1571f2d2f81a5674e4f0,14,49),(0x16b2df2d7baf4ce90dc0,15,33),(0xa82fe549d39ecbd6930,15,49),(0x1d5e2c866f62c7b07120,15,55),(0x4cf2ffac2a530fb262e0,16,34),(0x555a562608244c95de0,16,36),(0x58282e3f5855f4a340e0,16,55),(0x45f8fea8e738e3113d8,17,43),(0x26695a478ad954dba990,17,55),(0x9b9734ab2de4229d20,18,18),(0x54d4a2a55bd521a46e0,18,43),(0x5de6e25069bb37c93f00,18,54),(0x8ca7f45ab2da5dbd7090,18,55),(0x3ce2de6f6c3d0997d0e0,18,57),(0x1085b9a019ed17b6896,20,43),(0x21d95560885f2e751720,20,50),(0xa6e6293c0a633475e060,22,36),(0x3e44b07eeeaab4af28f0,22,50),(0x53cf1992913fe7be5a0,22,54),(0x1ed0351d9ee9ced77880,23,34),(0xc43cbdfa816e281e0c40,24,34),(0x152484ec8a754226480,24,43),(0x3d885e1880195d01a9e0,24,44),(0x123476f37417196da3d0,24,45),(0x1e625e580f1eb8fee2b0,24,52),(0x2c70382176eb54153db0,24,55),(0x3120ec5b6ac1d33b0260,25,34),(0x20f049a3a839ffd3240,25,58),(0xc0abda0f6c4d0470580,26,26),(0x481d7fec6fca2cf1d820,26,49),(0x28aa7da4d74e6677d680,26,52),(0x33bd77411b55fcbf588,29,43),(0xd6a25f2d23bf1cec5900,29,50),(0xb38d1c183e96702e080,29,57),(0x3efbeb727e8d49f66240,30,34),(0x47137f906863dca0e20,31,34),(0x58c2fcf313e29ac6ce00,32,36),(0x19db749c383117411460,32,50),(0x1dd1d3ee7b13b462b08,33,43),(0x8f6ae54375fac5c01d0,33,50),(0x280464d47d6a4f536a0,34,42),(0x39bb76f786ad91169da0,34,56),(0x2fa947278694f46fcfa0,34,57),(0x7b91a05b8694c56ea160,36,56),(0x510837b02ba827cbe8,38,50),(0x3fac0c8d15d540bff9,39,43),(0x26728648b055c3646c8,41,58),(0x3adc999403027215c68,42,58),(0x16a0c868c4af93d6c0,43,43),(0x465fc3a702adcedf108,43,47),(0x2fb6f8271a48b26b619,43,49),(0x29ce61a12a2e74b9254,43,54),(0xa4553b042ec31dd6900,43,56),(0x84a387b1cce3487c510,44,57),(0x43f8db93b25c314e868,45,57),(0xb2fadfcf2f8480e5d58,46,46),(0x4e5e9becdc07d1539270,46,49),(0x15731c68f522a30dbe70,46,58),(0x59a2b07e21da66616c40,49,51),(0x1cbf669e1282346889f0,49,54),(0x3aef0df55e60a5f22a38,50,52),(0x4cf05cef87f449b30a70,50,58),(0x442ed528ecafa740efe8,51,59),(0xdc0c9c4c81191cbf1638,52,52),(0x37cd80b728b517130b00,54,55),(0x62aebde525c49c9ef788,54,56),(0x52a67c639bac81034268,55,55),(0x64837508e39810b79570,55,56),(0x8a188b296ca4f7fb0f58,56,56),(0x92e09f82e6a666c3fa8,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3427 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3427

namespace W113Vega13.C04.N3429
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3429
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3429.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x3b37cc5aa1735301a70,0x11012000011,[.raw 2 0x3d77ff5 30 0x1340201af3701af36072b0421481f0419021502124c1102104a0f02ed17]⟩,⟨2,0xb01dd2374a25999e80,0x1020110100100,[.raw 2 0x1fd77df 8 0x13802013b020304]⟩,⟨2,0xdc82cd4159b2956a30,0x1020110101100,[.raw 2 0x1fd775f 8 0x138020304013b02]⟩,⟨2,0x954e3c0fd93be22608,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013502]⟩,⟨2,0x1102ad2620265b03740,0x121001010011,[.raw 2 0x377ddf5 8 0x13b020138020304]⟩,⟨2,0xa154e97c572cffe9e0,0x1110012000110,[.raw 2 0x15f7fd7 8 0x133020c04012802]⟩,⟨2,0xe5c625f6ef5c946de8,0x1002110100100,[.raw 2 0x1fd77df 10 0x139020c04013b020304]⟩,⟨2,0x5a605bbb4a936e3c50,0x1102111000,[.raw 2 0x3f5f57f 8 0x13502012e020c04]⟩,⟨2,0xe32e9bee0ac17df678,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x1360135013106012e020304]⟩,⟨2,0x6f94bb754b835d2920,0x1012010000111,[.raw 2 0x1df7fd5 8 0x131020135020b04]⟩,⟨2,0x78e662774d553b138,0x1112010000111,[.raw 2 0x15f7fd5 8 0x131020b04013502]⟩,⟨2,0x77e3631e52c93cb4c0,0x1100100111120,[.raw 2 0x17df55f 30 0x2836052b1e243c220a1d041a061816120a10100f0c0d018c035f19013402]⟩,⟨2,0xe80af13130e2bbba60,0x1101210001,[.raw 2 0x3f5ddfd 33 0x3c3a23391e3819343732012b23280221181d02190a187d1701330222020c020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3429.length) := [(0x3306990b9f6c10bcf30,3,16),(0x95271b22b2adb68de08,3,54),(0x73ebb06203a52f37538,3,55),(0x7e544f5fbc2856ad6a8,3,56),(0x21b0f8744881bfa140,11,14),(0x5985a0968d2f8acb810,12,55),(0xb43f82b214bc1b49768,12,56),(0xd51d8a49c0820a5b90,13,13),(0x9a7def055f110ccda8,13,49),(0x182ae8a95706f1f2688,13,52),(0x91188bf06692e2da78,13,57),(0x2aec342a01f5b6015b8,13,59),(0xf2155dc16abfac6c4,14,43),(0x111affb80288751ea80,15,33),(0xa278be84c4b19abd28,15,49),(0x2064fb973dd582a893c,15,50),(0x28790968d8344010e40,15,55),(0x51edba7af2b293278,15,58),(0x122f7ae3b85490fa9c8,15,59),(0x7a8b001ee356bb25c00,16,34),(0x8e8bb86f69d512fe18,16,55),(0x396c506f9b70914846,17,43),(0x11aeffd963b1344230,18,18),(0x4054c12fa0bb4f5b1e,18,43),(0x643dedb896584119ed8,18,54),(0xa65e831f058a1a91c70,18,55),(0x39a2221f7b9f48b7f18,18,57),(0x1847a75aff69acfca4,19,43),(0x59cbb0d0d95782be,20,43),(0x22f54a6ee6dda5228cc,20,50),(0x7b9a3e25745f4274fb0,22,36),(0x1df547a81861b2b41c0,22,50),(0x1f22fa6db58316832e0,23,34),(0x9868f052ba893904e40,24,34),(0x3a5290714ecfeda7284,24,44),(0x15cf9ccd5134f41c04c,24,45),(0x1b50765752355aca59c,24,49),(0x2ca51ee400fef91de98,24,52),(0x11f692abbd711a234d0,24,55),(0x1e38e3d734006657a60,24,58),(0x1124a6d71013051b338,24,59),(0x41912e4338925c5be30,25,34),(0xab7d1b580142801a30,26,26),(0x444e6ea8d73b5b42cf8,26,49),(0x95eb524a69335af748,26,57),(0x3376eb2270e5091f74,27,50),(0x2da134941ae940971e,29,43),(0xd3897e7eb0386275cec,29,50),(0x13059a9356b29498588,29,57),(0xd25e27a3988db95e70,29,58),(0x1eee58f54a5ee216030,30,34),(0x15e715b397132792d50,31,50),(0x4203de841f5a1fcb480,32,36),(0x37db6f4adffc13b9890,32,50),(0x1362975c65b09ca1970,32,54),(0x21ac18242622139122,33,43),(0x6be314b8ed69399d0b0,34,51),(0x38c2a3c9e32f4faf5a8,34,57),(0x844879345eba013c2f0,36,56),(0x23415860b71dd9e8f,38,43),(0x2a5bab7932c1b8f92,39,43),(0x15e15c3a3b127eb48,42,43),(0x9fbd50b9251df0a0c4,43,47),(0xa4ee0eddba3653a087,43,56),(0xf3aafa5b08e65fe68,43,58),(0x17a127491b62a9401a0,44,57),(0xf8d6ce8e466fbd41b2c,46,49),(0x64583a5b97b2744d36c,49,51),(0x5d43b9d0cd6e3a0dfb0,49,54),(0xa3d402b036cbab2165a,50,52),(0xd14fbe3d8e29063798,50,56),(0x15e3842d038a285ec08,50,57),(0x21a244ceccfa26a93c0,51,59),(0xf0b7523f8d3890b99fc,52,52),(0x28d34e4fb5a48646940,54,55),(0xa088e400ad9ef7d814c,54,56),(0x266d2b5dfa184a8be4c,55,55),(0x538b5d1903fe4be9488,55,56),(0xb5f1bb94bbd1fde7698,56,56)]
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
theorem conclusion : AffineWireTree.Solves t3429 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3429

namespace W113Vega13.C04.N3430
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3430
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3430.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x162b15654f3721c25e8c8e290,0x1000210101100,[.raw 2 0x1ff775f 24 0x13b020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x7e4955c896ebcdc1a26b9c58,0x1000120101100,[.raw 2 0x1fdf75f 8 0x13b02012c020404]⟩,⟨2,0x4cabff35ab75eec1d718021e,0x11012000011,[.raw 2 0x3d77ff5 30 0x1340201af3701af36072b0421481f0419021502124c1102104a0f02ed17]⟩,⟨2,0x30712d67b7818bce9adf59b2,0x11021000011,[.raw 2 0x3d7dff5 25 0x13402193b05361932012b021f021a0c180c0f0a0d3c0b3c15]⟩,⟨2,0x6e7773c0caffdc6a66dbd782,0x111021000011,[.raw 2 0x357dff5 8 0x12c02013b020404]⟩,⟨2,0x28c03884700ed0a7dd40fe0a,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13b020404012c02]⟩,⟨2,0xc39c31472e05bcd9d47181f4,0x1001010200110,[.raw 2 0x1f77fd7 32 0x693b373a2d392d360531692d082b6e22141824161412260d01c8190132020a04]⟩,⟨2,0x90c7528f0aa3fe85e3e9f2aa,0x1011010000211,[.raw 2 0x1d77ff5 11 0x131021932012b01261907]⟩,⟨2,0x19ba24218d538ced2aebab6a,0x1110010201110,[.raw 2 0x15f7f57 33 0x1330222020c0203083c3a23391e3819343732012b23280221181d02190a187d17]⟩,⟨2,0x17eb26473f006c966922da82,0x1010010200111,[.raw 2 0x1df7fd5 12 0x13102240223060135020b04]⟩,⟨2,0x5c30477216c58233fe1387fc,0x100102111100,[.raw 2 0x37df55f 11 0x1932012b01261907013002]⟩,⟨2,0x3fd649301a752da6fdf791b2,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13b02482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117]⟩,⟨2,0x16567c9c95db37281d8c7db4,0x11011001021,[.raw 2 0x3d75f7d 25 0x134020304143b1436032b2822081d061308120e0f080d3713]⟩,⟨2,0x1a3b137df405e5730bfe98f6,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x954b2e71c0f642e592dd3810,0x111201010011,[.raw 2 0x357ddf5 24 0x329012702261e21661d0a1b141a0a160a12029813013b02]⟩,⟨2,0x1104f1144fd4185374e2bcd2,0x2011010001111,[.raw 2 0x3d77f55 8 0x131020304013602]⟩,⟨2,0x3c0d7e4cfb889cb792187250,0x1100100110120,[.raw 2 0x17df5df 25 0x143b1436032b2822081d061308120e0f080d37130134020304]⟩,⟨2,0x347a24855e5f7736ce75690c,0x1102111000,[.raw 2 0x3f5f57f 8 0x13502012e020c04]⟩,⟨2,0xc00476351343dbbce3f7fec,0x1000120111101,[.raw 2 0x1fdf55d 10 0x13b0204020006012d02]⟩,⟨2,0x4b12420e20a96d0b1dc72704,0x1101211001,[.raw 2 0x3f5dd7d 10 0x1280201330222020c06]⟩,⟨2,0xabe1d84c5dae906e18d78e0,0x110010100120,[.raw 2 0x35f77df 29 0x133022204643b2d370530052f022b0221281d021a0212140d64033717]⟩,⟨2,0x2073523408110b5d4e58e546,0x1011010200011,[.raw 2 0x1d77ff5 13 0x1300222041932012b01261907]⟩,⟨2,0xbd4d13043b2a2a3170f2,0x1102110001,[.raw 2 0x3f5f5fd 31 0x3c3a23391e3819343732012b23280221181d02190a187d170133020c020306]⟩,⟨2,0x49321899edb813b42c302a10,0x1001211011,[.raw 2 0x3f7dd75 33 0x2d37193519341932142d022b46220821041d041a0819020d4603501b0138020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3430.length) := [(0x22c8335020290b73dcdecd9a,3,39),(0x1b1e089a262181535c5404da,3,41),(0x1288777026b89d6e95b9aeb5c,13,14),(0x753bffa847ad9ac1e4817740,13,18),(0x1cb2abe5dcd9cad935aed9ee6,13,45),(0xf115f1cf34fc059f82dccd98,15,15),(0x936b0e2ef242d0bd1f205ad0,15,16),(0xba3401ce92ade757acdb4f8,15,31),(0x32f5e8f18ad1914dca0b69a,15,46),(0x556aa2b69b793b66b19b8b2,16,43),(0x83ca28f1e6eab169142d6374,18,18),(0xc364f8daa92a2ee09dff7e0,18,26),(0x161190df20ed4df1e634be0a,18,43),(0xb909f7255c206981bcff8ec2,18,55),(0x2551daea1f58f0200736991e,19,43),(0x8c28164869287d90e8eafefc,20,50),(0x7850c5a8138767f15f74d8,20,52),(0x22c7e26d61d393d841400048,22,25),(0x62c12be3a223cc595c7ee50c,22,31),(0xffa34c46c954e649e1cc270a,22,46),(0x8cebdcfb3df3e77fb9d2c9ec,23,55),(0x17284c9af6f5ce956c8f84d0,24,25),(0xfd3166fe7dcd9c03938a486,24,43),(0x81e4f041d6cc867350647842,24,53),(0x449f5cc3cf03821c2b3a2e10,24,59),(0xfd357ee5e23719354f43f40,25,28),(0x153d3d354d503ab862edcd9b0,25,49),(0xb2b02e0114e999711d50cec8,26,26),(0x30ff2628e429976f39688ea,27,43),(0x110e1921299eef1cb20f80f90,28,29),(0x7433dd186b35d288a770e446,28,50),(0x557a56f0ee685afd42f569c4,29,29),(0x1ebdef7a128a3b00fc768f8e,29,43),(0x3feb661c60657276e1a927c8,29,44),(0x6d08bcd879029d064e28af46,29,45),(0x18bec0160dfe57a7a3ad082e6,29,50),(0x12eaabf74836467d988af9938,29,57),(0x507824aff1f9d7c4d30cea6a,30,49),(0x3bfb6785a3e68852f5666aaa,31,56),(0x11118ec6c585bc30c72dd21f0,32,33),(0x1a1ec845a86a6355c94cd282,32,56),(0x72b4fb02d729b1cafa705e84,33,35),(0x43dba2ad198c1ccd958be68,33,42),(0x161c329a24c51691bc4070fa2,33,46),(0x242ed9f06e7a1d3933e6df0e,33,57),(0x14c0f861ab31416e3ca5e9690,33,58),(0x58135a8890b8c55b84f7cf46,34,38),(0x430be48c10336729766c067e,34,41),(0x2104e9ac7c11fb528360ea3a,34,42),(0x3355c43fde0522e870390b8,38,43),(0x539a3684bbde7c9280f2376c,38,45),(0x7c8c0febe7a6e7230c0aa385,38,50),(0x23638dc5e2e1e94361bf19e,38,54),(0xe9edf5cffa3f1b172f572d1,38,55),(0x6050f258923b469a4b8f6ab5,38,58),(0xa77a0e793b54e5a604fb4d5b,38,59),(0x43038bc3a8cd25ab9839c4b,39,43),(0x162c1b9343bc4b94da1a7b91,39,45),(0x130c02d351e0d2f825e7376,41,43),(0x1b44febda6f05bf1536f723d,41,50),(0x69910359892e1a4360cfe0f0,41,55),(0x2e4bf8d471f1a291572a9776,41,57),(0xf370e8500b9f9521afa0d0,42,43),(0x163710a99070dd6590a3288a,42,50),(0x1c7a7a79776f74803a5e8918,42,52),(0x53e0fa822628e512bc0e371,42,58),(0x199e30cf60370a288aab37c,43,57),(0x1bae29561ddaf1e0f575e414a,56,56)]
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
theorem conclusion : AffineWireTree.Solves t3430 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3430

namespace W113Vega13.C04.N3433
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3433
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3433.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1828826e5c3c95b112,0x110010002111,[.raw 2 0x35f7fd5 6 0x13602012f02]⟩,⟨2,0x8faf62ed78132a2d38,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x98499e0313f1492fe,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013402]⟩,⟨2,0x33ef63fe600f56de30,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013402]⟩,⟨2,0xf9ad285ca13f25a0,0x1011012000011,[.raw 2 0x1d77ff5 11 0x130021932012b01261907]⟩,⟨2,0x5744830d1d3574ed9c,0x110010001121,[.raw 2 0x35f7f5d 11 0x13602192f012b01291907]⟩,⟨2,0x853a7fb99073ef0414,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402012c02]⟩,⟨2,0x32d840520cd33fe878,0x1012010000111,[.raw 2 0x1df7fd5 10 0x131020134012d012806]⟩,⟨2,0x1380aba507d3741de,0x1110010200110,[.raw 2 0x15f7fd7 12 0x13401330130022208012802]⟩,⟨2,0x692e26ca6422f5618a,0x1011010200110,[.raw 2 0x1d77fd7 23 0x19353231192f192d022b01290126322332224b13013202]⟩,⟨2,0x1cb341e1cf693b4db4,0x1110210000110,[.raw 2 0x15f7fd7 12 0x1340131012d022408012802]⟩,⟨2,0x3ed92307503b44df90,0x100100111120,[.raw 2 0x37df55f 31 0x233619342832232f192d032b0a2432220c1d041908180210080f411b013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3433.length) := [(0xdfa0bfcef600e655338,4,4),(0x5c1e0431c68aa5ba80,4,25),(0x878a575eb294f2fb20,10,25),(0xcad8e2a041634f5bd4,10,32),(0x135e2df26b2f3e5ef0,13,43),(0xaee10d948c659e42,13,47),(0x1c8a669498bc8d2be9c,13,48),(0x9f9b44967abe33f28,14,43),(0x48453976fec44f762,14,47),(0x1490a908f9adb4bda94,15,34),(0xd96ae1421aa751782,15,43),(0x194b2581cde1a50fa72,15,48),(0x12efb2b0b8b0cce2a86,15,54),(0x7bd8942755347f4934,16,49),(0x207530988c5dff16f6,17,45),(0x85f273bf56f00e054a,17,47),(0x40e069ceb1f0ec01c,18,45),(0x58ad106ef78ad5e52e,18,47),(0x1f4aeb4aa62680a18a,18,52),(0x41fc55d38b467e584,20,29),(0x4d04c21112a5a8174,20,43),(0x7d387f12581ddd9e58,20,54),(0x9c15ffa529906f64c,21,43),(0x17ca9d8ec82de5976,23,29),(0x121e190eb901e4551e4,23,36),(0x1444d840c18295bea,23,43),(0x2a24c79080ff55da6c,24,24),(0x37900eb1633f863a10,24,29),(0x3724270d760a456ecf8,24,34),(0x3d2b5ea8da2e6f8cfa4,24,36),(0xb3293263908790669c,24,40),(0x20bf1715124a90fbfb0,24,45),(0xf7ce16d3f770787620,24,48),(0x9c943f1955ebda1bda,24,53),(0x1311901868622140160,24,54),(0x83c40140d1d9b53a8,25,29),(0x577fd7760f0e3ab528,25,34),(0xdbace444dcb6d62988,25,36),(0x23d28133c4e3a80d15a,25,53),(0xb0cd14d6f857a161c0,26,34),(0x20d55215692dbadc10,27,34),(0xd733dc984d6c3d108c,27,36),(0x1373fdcc27eafffb6e,27,54),(0x718c3ed3114b7e7eaa,28,45),(0x9ae1533f284312c9e,29,29),(0x290a68bf4ba93f688a,29,30),(0x1d3c4a1787b1903f33e,29,36),(0x3fe4e2bb6857b52e49,29,40),(0x3418dcaa83d7115e2,29,41),(0x7ce8efc3dcc06474f7,29,45),(0x9b9613ff48b9820a0e,29,50),(0xdee3d555c73fd20dbc,31,54),(0xbefe21bc327d3bfb0,32,34),(0x3e2343fb3402739c8ac,32,36),(0x1069318465243f0ca6a,32,45),(0x246a4403d56d2385f0c,32,53),(0x2e7d583212a0e255084,33,34),(0x29d9257e2506abfe9c,33,36),(0x176336435b1aead1642,33,45),(0x44b49523b0f3c084be,33,53),(0x11776aa3eb0cc7ff950,33,54),(0x346e2de6ee4c959556,34,41),(0x1bda671ceaea06898,36,41),(0x24be863dce244dee976,36,46),(0x7e048262021dcde9b20,36,49),(0xa58a15cf8ddd1354,38,43),(0xefcfc6aaa7d5335b9,38,45),(0x112da4f5b56b971a31,38,54),(0x179755cc00557c3af,39,43),(0xe3af7b6044c2fea60c,40,45),(0x105ab890c426954a3,41,43),(0x1b522dbd50ccf8979,43,43),(0xe04b8eece21c49e84,43,53),(0x42fea812a813f9a1e08,45,49),(0x38b1f036661d47a0853,47,52),(0x23889b4a9cd53a143e1,49,53),(0x961dfe2c8b10cec7e4,49,54),(0x5f3e874b66192dc3209,52,52),(0x1acd2f534667e98ecae,53,53),(0xb5c836be162ababb26,53,54)]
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
theorem conclusion : AffineWireTree.Solves t3433 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3433

namespace W113Vega13.C04.N3437
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3437
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3437.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x495bb,0x2110010001111,[.raw 2 0x35f7f55 6 0x13902013602]⟩,⟨2,35980,0x1012010000111,[.raw 2 0x1df7fd5 10 0x131020134012d012806]⟩,⟨2,49610,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,56855,0x2100100111100,[.raw 2 0x37df55f 6 0x13402013002]⟩,⟨2,35767,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402012c02]⟩,⟨2,91195,0x1011010200110,[.raw 2 0x1d77fd7 35 0x2ac3601963502ac3102ac2d132b0729072602ac2302ac220182163c0f068717013202]⟩,⟨2,95576,0x1011010000211,[.raw 2 0x1d77ff5 11 0x131021932012b01261907]⟩,⟨2,88604,0x100102111100,[.raw 2 0x37df55f 11 0x1932012b01261907013002]⟩,⟨2,88561,0x111021000011,[.raw 2 0x357dff5 8 0x12c020138020304]⟩,⟨2,0x1dea1,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138020304012c02]⟩,⟨2,34848,0x110210001111,[.raw 2 0x35f7f55 10 0x1390137012806013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3437.length) := [(5249,0,0),(10313,0,1),(9966,0,2),(10155,0,3),(10432,0,4),(10245,0,5),(10248,0,6),(9725,0,7),(10118,0,8),(9939,0,9),(10166,0,10),(10652,0,11),(9648,0,12),(0x2b40de,0,34),(0x876097,0,36),(0x50643e,0,45),(5349,1,1),(9513,1,2),(10113,1,3),(11001,1,4),(10180,1,5),(10295,1,6),(9356,1,7),(10362,1,8),(10111,1,9),(9395,1,10),(11107,1,11),(9435,1,12),(5453,2,2),(10204,2,3),(9292,2,4),(10024,2,5),(10087,2,6),(10909,2,7),(10004,2,8),(10273,2,9),(10900,2,10),(9366,2,11),(11082,2,12),(5083,3,3),(10079,3,4),(10173,3,5),(10125,3,6),(10220,3,7),(10147,3,8),(10149,3,9),(10230,3,10),(10056,3,11),(10195,3,12),(0x2414ef,3,24),(0x1c8b9,3,28),(0x26d577,3,32),(7790,3,38),(70105,3,42),(0x2e1122,3,49),(0x18685b,3,52),(0xfd250,3,53),(0x955a5,3,54),(0x1aad37,3,55),(59993,4,4),(10295,4,5),(10266,4,6),(9109,4,7),(10340,4,8),(10027,4,9),(9206,4,10),(11296,4,11),(9012,4,12),(74765,4,34),(0x4af20e,4,36),(5173,5,5),(10268,5,6),(10045,5,7),(9968,5,8),(10065,5,9),(10065,5,10),(10197,5,11),(10152,5,12),(5139,6,6),(10030,6,7),(9919,6,8),(10062,6,9),(10070,6,10),(10214,6,11),(10103,6,12),(5660,7,7),(9976,7,8),(10395,7,9),(10943,7,10),(8809,7,11),(11403,7,12),(5335,8,8),(10274,8,9),(9974,8,10),(10466,8,11),(9649,8,12),(5145,9,9),(10127,9,10),(9841,9,11),(10326,9,12),(5613,10,10),(9354,10,11),(10902,10,12),(0x5bccde,10,45),(0x6961e,10,51),(97089,10,55),(0xc6561,10,56),(5836,11,11),(8558,11,12),(5837,12,12),(18130,14,43),(8959,15,43),(21249,17,43),(11987,19,43),(10325,21,43),(0x4f5d7,24,34),(0x20512,25,48),(0x5f6c3,26,48),(0x2f6b5,26,54),(0x1e944,28,45),(3986,29,43),(0x30205,29,50),(0x3adea,29,56),(0xf5d96,29,57),(0x7354a,32,34),(0xcd047,32,36),(20975,32,43),(0x4f237,32,50),(0x4bbba,32,57),(0x12f86c,33,34),(0x3caa2,33,36),(0x3af3d7,34,34),(0x3527f0,34,40),(38987,34,43),(0x2af5ea,34,49),(13282,34,52),(0x328f7b,34,56),(0x13c8df,34,57),(0x2d98d9,35,57),(0x1cba96,36,40),(0x381984,36,49),(0x120b94,36,56),(2384,37,43),(0x1a22ea,40,48),(0x186c8,43,45),(51572,43,54),(60542,43,55),(43958,43,56),(0x49867,44,45),(0x25592,45,46),(0x10c5d3,45,50),(0x7782d,45,55),(22284,45,57),(0xc9904,47,56),(0xa2e9f,48,49),(0x79f78,48,56),(0x7b02f,49,56),(0xcd83a,50,52),(0x51505,50,53),(0x121173,50,54),(0x1adba2,51,53),(5865,52,57),(0x3eac3,53,55),(0x119519,53,56),(0x2e172,54,56),(0x1f0d41,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1da59,![0,1,0,0,4,0,0,2,-1,-1,2,-3,-2]),(1610,![29,-11,16,1,-13,-1,-1,-10,-4,-18,40,18,-20]),(269,![9,4,-3,-1,6,20,20,-7,-40,-14,-5,-2,15]),(151,![11,24,-27,-2,34,3,3,-35,9,-5,-27,40,-39])]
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
theorem conclusion : AffineWireTree.Solves t3437 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3437

namespace W113Vega13.C04.N3441
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3441
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3441.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2b4ba,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402012c02]⟩,⟨2,48379,0x2100100111100,[.raw 2 0x37df55f 6 0x13402013002]⟩,⟨2,60384,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013402]⟩,⟨2,25295,0x111021000011,[.raw 2 0x357dff5 8 0x12c020138020304]⟩,⟨2,47044,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138020304012c02]⟩,⟨2,29584,0x1102111000,[.raw 2 0x3f5f57f 10 0x139020304012e020c04]⟩,⟨2,83989,0x1101210000,[.raw 2 0x3f5ddff 12 0x13902012e0222020c020308]⟩,⟨2,0x1f914,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013402]⟩,⟨2,1079,0x1010010200111,[.raw 2 0x1df7fd5 29 0x13c0222020c060f3914341932052f2d2d012b0a1c0a1808121e034115]⟩,⟨2,0x19b4e,0x1010010201110,[.raw 2 0x1df7f57 16 0x13a0224022306013901320131020b08]⟩,⟨2,55271,0x1012010000111,[.raw 2 0x1df7fd5 25 0x131020f3914341932052f2d2d012b0a1c0a1808121e034115]⟩,⟨2,45144,0x1112010000111,[.raw 2 0x15f7fd5 10 0x131020b040139020304]⟩,⟨2,73201,0x110210001110,[.raw 2 0x35f7f57 12 0x13702030401360132013106]⟩,⟨2,0x1cfa9,0x1110210001110,[.raw 2 0x15f7f57 14 0x137020c02030601390132013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3441.length) := [(9166,0,0),(18412,0,1),(18576,0,2),(18428,0,3),(18293,0,4),(18412,0,5),(18489,0,6),(18373,0,7),(18542,0,8),(18431,0,9),(18317,0,10),(18248,0,11),(18438,0,12),(0x66af7,0,49),(0x1880df,0,50),(0x1c9d42,0,52),(0x110e2a,0,55),(0x8385b,0,56),(9051,1,1),(18700,1,2),(18420,1,3),(17703,1,4),(18516,1,5),(18801,1,6),(18243,1,7),(18826,1,8),(18843,1,9),(18035,1,10),(17760,1,11),(18336,1,12),(9148,2,2),(18388,2,3),(18623,2,4),(18430,2,5),(18231,2,6),(18485,2,7),(18088,2,8),(18397,2,9),(18597,2,10),(18682,2,11),(18324,2,12),(9199,3,3),(18446,3,4),(18435,3,5),(18439,3,6),(18435,3,7),(18443,3,8),(18433,3,9),(18451,3,10),(18470,3,11),(18435,3,12),(0x488a9,3,31),(0xa7fdb,3,36),(8569,4,4),(18951,4,5),(18740,4,6),(18310,4,7),(19247,4,8),(19324,4,9),(17992,4,10),(17467,4,11),(17735,4,12),(80934,4,34),(9025,5,5),(18597,5,6),(18395,5,7),(18330,5,8),(17921,5,9),(18471,5,10),(18684,5,11),(19126,5,12),(8951,6,6),(18610,6,7),(18029,6,8),(18390,6,9),(18762,6,10),(18901,6,11),(18001,6,12),(9176,7,7),(18613,7,8),(18452,7,9),(18290,7,10),(18267,7,11),(18531,7,12),(8955,8,8),(18029,8,9),(18851,8,10),(19184,8,11),(18526,8,12),(8845,9,9),(18628,9,10),(18973,9,11),(19185,9,12),(9057,10,10),(17911,10,11),(18499,10,12),(8742,11,11),(18250,11,12),(8583,12,12),(0x1d92c8,12,50),(5512,13,43),(75694,13,58),(7134,14,43),(379,15,43),(0x4136c,15,50),(0x12b2af,15,58),(32256,16,43),(9567,16,60),(0x1d2f2,18,50),(24541,20,60),(19858,21,58),(0x861e2,22,60),(0x48752,23,59),(11856,24,29),(0x58dfa,24,34),(0x82f5f,24,50),(0x21fe8,25,58),(32149,26,49),(0x6901e,26,58),(0x50448,27,58),(0x9cced,28,60),(0x37444,29,45),(0xe235a,29,50),(0x23b11,29,55),(0x7f91a,29,60),(3916,30,58),(9728,31,43),(0x25d1a,31,58),(0xd8c1e,33,34),(0x448c6,33,50),(0x35580,33,58),(0x5f9f73,34,52),(0xf6fd2,34,56),(0x4a1ac,34,57),(0x2acc05,34,59),(0x6c522,34,60),(0x986e8,35,60),(0x4068ab,36,36),(0x4c3cd3,36,51),(0xc2293,36,52),(0x1f3154,36,55),(0x12f07b,36,56),(0x14a580,36,57),(0x66a838,36,59),(38311,41,58),(28065,42,50),(9170,43,45),(0x27ea0,43,48),(86066,43,52),(40539,43,54),(50370,43,55),(31272,43,56),(0x16cfca,44,55),(0x168930,45,59),(0x86c89,45,60),(0x12293b,48,52),(0x1d3588,48,59),(0xf6061,50,52),(0x7b09d,50,53),(93076,53,60),(17401,55,55),(0x377bc,57,57),(96695,58,60),(0x433ea,59,60),(0x77efe,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1157,![4,20,-9,0,40,-14,-11,5,-24,-26,15,31,20]),(32008,![4,-2,3,0,-2,-1,-1,1,0,1,-1,4,1]),(2109,![5,10,-12,0,-3,20,-26,9,-13,16,14,14,-40])]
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
theorem conclusion : AffineWireTree.Solves t3441 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3441

namespace W113Vega13.C04.N3442
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3442
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3442.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x59b102a,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402012c02]⟩,⟨2,0xe975460,0x2100100111100,[.raw 2 0x37df55f 6 0x13402013002]⟩,⟨2,0x1d36589,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013402]⟩,⟨2,0x5814aa6,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x1ade14a,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c040139020304]⟩,⟨2,0x58da69f,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138020304012c02]⟩,⟨2,0x26412db,0x1110210001111,[.raw 2 0x15f7f55 14 0x13c0131012e022402030a013902]⟩,⟨2,0x114a8ac,0x1110210001110,[.raw 2 0x15f7f57 16 0x13c013a012e02240801390132013106]⟩,⟨2,0x2c09f77,0x1101210000,[.raw 2 0x3f5ddff 12 0x13902012e0222020c020308]⟩,⟨2,0x150914c,0x1102111000,[.raw 2 0x3f5f57f 10 0x139020304012e020c04]⟩,⟨2,0xbc769c,0x1110010201110,[.raw 2 0x15f7f57 18 0x13c013a012e022402230a01390132013106]⟩,⟨2,0x726f58e,0x1012010000111,[.raw 2 0x1df7fd5 25 0x13102283c28323c2d012b23280820021c0818021708116415]⟩,⟨2,0x2d37bc0,0x1112010000111,[.raw 2 0x15f7fd5 12 0x13c0131012e060139020304]⟩,⟨2,0x2266641,0x1000120110100,[.raw 2 0x1fdf5df 8 0x13802012c020304]⟩,⟨2,0x470f2e9,0x101001210011,[.raw 2 0x377ddf5 29 0xf3c0f390a381e320531232c022b4623081d041a0812060d3c19013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3442.length) := [(0x9321f,0,0),(0x12658d,0,1),(0x1263d6,0,2),(0x12654c,0,3),(0x1264cc,0,4),(0x1265b2,0,5),(0x126a0f,0,6),(0x12660b,0,7),(0x12656e,0,8),(0x12663b,0,9),(0x12658b,0,10),(0x126557,0,11),(0x126655,0,12),(0x41c2585,0,43),(0x93232,1,1),(0x1264f7,1,2),(0x126883,1,3),(0x12677d,1,4),(0x1265d1,1,5),(0x12671a,1,6),(0x126482,1,7),(0x12649d,1,8),(0x126574,1,9),(0x126424,1,10),(0x126352,1,11),(0x126622,1,12),(0x93226,2,2),(0x126882,2,3),(0x1268d4,2,4),(0x126466,2,5),(0x1264a9,2,6),(0x126599,2,7),(0x1265ab,2,8),(0x12648c,2,9),(0x126637,2,10),(0x1265f1,2,11),(0x1263e9,2,12),(0x9746dc17,2,36),(0x93239,3,3),(0x12645e,3,4),(0x12656b,3,5),(0x126549,3,6),(0x126524,3,7),(0x12653a,3,8),(0x12654a,3,9),(0x12652d,3,10),(0x12653f,3,11),(0x126540,3,12),(0x23a5ceff,3,33),(0x9315b,4,4),(0x1266fe,4,5),(0x126873,4,6),(0x12647b,4,7),(0x126533,4,8),(0x1265c4,4,9),(0x12634f,4,10),(0x12617d,4,11),(0x1266d7,4,12),(0x2b3cdb83,4,58),(0x93286,5,5),(0x126428,5,6),(0x126702,5,7),(0x126715,5,8),(0x1265fb,5,9),(0x1267fd,5,10),(0x1267ed,5,11),(0x12642c,5,12),(0x92e1f,6,6),(0x1266f7,6,7),(0x126823,6,8),(0x12681f,6,9),(0x1269c0,6,10),(0x126e36,6,11),(0x1262cf,6,12),(0x93354,7,7),(0x1265cd,7,8),(0x126612,7,9),(0x126650,7,10),(0x12660e,7,11),(0x126586,7,12),(0x932b9,8,8),(0x126582,8,9),(0x126511,8,10),(0x126463,8,11),(0x126810,8,12),(0x9330f,9,9),(0x1265b0,9,10),(0x1264f8,9,11),(0x126749,9,12),(0x93266,10,10),(0x126314,10,11),(0x1266f2,10,12),(0xc2f5119,10,56),(0x930d5,11,11),(0x1269f4,11,12),(0x33403735,11,58),(0x932ed,12,12),(0x4ed393,13,43),(0x1878bfb8,13,50),(0x1c39c5,14,43),(0x1e87a60c,14,58),(0x29a5babe,15,36),(0x2c1f5c,15,43),(0xeb42594,15,50),(0x2df5975,16,43),(0x2917482c,16,50),(0x1435026,18,43),(0x8bde0dd,19,50),(0x1e5b4c0c,23,50),(0x6bdf653c,24,34),(0x41c099a0,24,36),(0x55b4dbb,24,48),(0x2f96b86d,24,58),(0xdbc9495,25,50),(0x4aebc7d,26,58),(0xed5011b,28,58),(0x839920,29,43),(0x26260936,29,50),(0x8eb4c26,29,55),(0x1647647,29,56),(0x142399,31,36),(0x2134a5f6,32,34),(0x2b70584e,32,36),(0x4507d05,32,58),(0x412ff98f,33,34),(0xd4c331e,33,45),(0x3965042,33,50),(0x1a72d72,34,43),(0xd559d13,34,52),(0xa383d6e7,34,59),(0x5e2552cb,35,49),(0xdc2f32f,35,59),(0x1e0a3f1,36,43),(0x41fffb34,36,46),(0xbf1122da,36,49),(0x4db7a1c,36,53),(0x340cdf3f,36,55),(0x2feb688,36,56),(0xbb9df60b,36,59),(0x1c7001,42,43),(0xf1fe20,43,44),(0x89fc0cd,43,48),(0x4285b855,45,49),(0x116d10f7,45,59),(0x428af01e,46,58),(0xef9462d,48,56),(0x104dff385,48,59),(0x3b0967ed,49,51),(0x9e98a6,50,58),(0x5fa585f,50,59),(0x2e61cf15,50,60),(0x398f63da,52,58),(0x2675594c,58,59),(0x127d9285,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1acee,![38,-20,33,0,-40,4,-1,14,-9,-16,-1,38,19]),(0x2c458de,![0,2,-1,0,4,-2,-1,0,-2,-2,-1,3,4]),(0x13d499,![31,-14,26,0,-14,-5,-12,11,-12,-13,24,40,-6]),(0x109c98,![10,3,4,0,8,-14,-13,-14,3,3,-19,23,40]),(0x3deef,![7,19,-13,0,18,-25,-38,9,11,4,29,40,-34]),(0x375bc,![14,-13,22,0,-34,-15,32,20,-16,-25,15,40,1]),(0x3f5c0,![37,38,-32,0,4,-38,40,-4,-11,15,-2,-18,-1]),(0x4468a,![0,5,-1,0,28,-18,19,-8,-16,-16,-11,-3,40]),(0x175c94,![5,-5,10,0,18,16,-40,-4,-3,-3,1,15,12]),(0x16aa75,![40,3,6,0,-10,-4,-1,4,1,1,-1,-7,7]),(0x121a88,![15,11,-4,0,-16,-22,3,22,-5,-5,32,40,-40]),(0x7d6ba,![15,-4,12,0,6,0,-40,-6,9,9,-7,28,14]),(0x39ec8,![10,26,-19,0,32,-40,14,0,-10,-10,-9,10,28])]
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
theorem conclusion : AffineWireTree.Solves t3442 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3442

namespace W113Vega13.C04.N3446
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3446
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3446.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0xf3960cc51af1a9c29e1bf8,0x111021000011,[.raw 2 0x357dff5 10 0x12c02013a0138013206]⟩,⟨2,0x2833703ce305151bd15490,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402012c02]⟩,⟨2,0xd7f189a2a4f5201c7f62d8,0x1001010200110,[.raw 2 0x1f77fd7 33 0x373e0f390538053619344131462d032b322332220c1906181012691b0132020a04]⟩,⟨2,0x89cfd111c1bb6518917b98,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13a0138013206012c02]⟩,⟨2,0x135ecd3314e59105ec64150,0x1001010100120,[.raw 2 0x1f777df 35 0x373e0f390538053619344131462d032b322332220c1906181012691b013c0134012c06]⟩,⟨2,0x2f5c9dae6681ee2a699410,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1370223020c06012802]⟩,⟨2,0xdbfd08ff11efd132cc768,0x1011010000211,[.raw 2 0x1d77ff5 11 0x131021932012b01261907]⟩,⟨2,0xd9cdd7493588c59683d50,0x1002100111101,[.raw 2 0x1fdf55d 10 0x1340131012806012d02]⟩,⟨2,0xda8096984a2cd5ff598e0,0x2100100111100,[.raw 2 0x37df55f 6 0x13402013002]⟩,⟨2,0xc2a5d18e6080065c950b8,0x2100100111101,[.raw 2 0x37df55d 10 0x1340132013106013d02]⟩,⟨2,0x3dd178ae683d55c90b1508,0x1000120101100,[.raw 2 0x1fdf75f 8 0x13e02012c020404]⟩,⟨2,0x15316588517eab680b7cb50,0x1000210101100,[.raw 2 0x1ff775f 24 0x13e020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x7cc7263493d5b9946bef08,0x100102111100,[.raw 2 0x37df55f 11 0x1932012b01261907013002]⟩,⟨2,0x106277e2fad47fba3f7d8a0,0x111201010011,[.raw 2 0x357ddf5 24 0x329012702261e21661d0a1b141a0a160a12029813013e02]⟩,⟨2,0xad7935184d2a72d6a32570,0x1010010201110,[.raw 2 0x1df7f57 18 0x13a02240223060139013401320131012c0a]⟩,⟨2,0x1739a88a287d5fcb255838,0x100102110100,[.raw 2 0x37df5df 14 0x1390134012e06013a0132013006]⟩,⟨2,0x23704d53cd13d8c106bfd0,0x1001210100101,[.raw 2 0x1f777dd 20 0x13e0139013401320231012c0c013c0134012d06]⟩,⟨2,0x86019b076960203fe14350,0x1011010001211,[.raw 2 0x1d77f75 14 0x13a013201310601390134012e06]⟩,⟨2,0x6a478e3119751cffaa98c8,0x1101210000,[.raw 2 0x3f5ddff 14 0x13902013a0132012e0222020c0a]⟩,⟨2,0x91044d2b3b997a2c9696a8,0x110012000110,[.raw 2 0x35f7fd7 30 0x13302143e2d3c19364131142f012b142828230a20141702162e1201a019]⟩,⟨2,0x5dc8bf4c5217d188e693f8,0x1101210001,[.raw 2 0x3f5ddfd 18 0x1390132013106013a013701320223020c0a]⟩,⟨2,0xa0c31eb05cc0a1e0501608,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13e02482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117]⟩,⟨2,0x4da982e0382ba9858218,0x110101011021,[.raw 2 0x35ddd7d 35 0x13c0134012c06373e0f390538053619344131462d032b322332220c1906181012691b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3446.length) := [(0xaf6652cb6ecae98cb0930,13,13),(0x1684865d60091d6b7f0f470,13,14),(0x1095775748a2985bc38ab30,13,18),(0x6ff42e7655cca4320ef40,13,43),(0x164b1a0ad7d82357e6b5418,13,45),(0x1102129a5a8667e68b17ed8,13,58),(0xbf9fa6919833e893ab0948,14,51),(0x187a468f4ee1dda1e1558a8,15,15),(0x261ddf9bdde796f9b9054a0,15,62),(0x111dc2ab05d941752a32c6,16,43),(0x48cb4bb6e8e8e2d11b1e48,16,51),(0x134fdf36b97f3fdfbd76a,17,43),(0x12fbfa0c60da0ac39c66598,18,18),(0x11a30869339d8369f5ec0c,18,43),(0xd7fdef14bf851f417f7a68,21,49),(0x1dc174edeb164792d542f48,21,62),(0x1d4d6b601f945cbd40f480,22,26),(0xcebd0b7ebcf7994fe7b8d8,22,46),(0x84ccc94fc53bb6412bcf38,23,57),(0x157001fd95c337e97bc880,24,25),(0x1da9f4d3800b3ddc42a420,24,34),(0xcec46e5cf9cf006bd45cb8,24,57),(0x22d5a807be14a2101cde848,24,61),(0x1d7bcde2538d4b22c0d9e10,24,62),(0x1563756751e0f188d3f6b0,25,26),(0x12ad2dfc68b7328c19f7cb0,26,26),(0xebfa4e64dc38aa13983020,26,35),(0x1e9139b37dc1f8592578c0,27,60),(0x3661ffa6d0baf82d578c90,28,29),(0x4bdb22bcf9c127d1974540,28,50),(0xc26069b24f7d8189bab00,29,29),(0x2fd00ee29be05026e4d2fc8,29,40),(0x1b0939c145bf4cb6f52c660,29,45),(0x3014cfde120cafc398cae50,30,49),(0xd483411d40fb6cb3996160,31,32),(0x919a9817c173a89d9cc758,31,46),(0x7640b9660a05080744f8,31,49),(0xfa1325a5c9d6a8db9d960,32,43),(0x81e64e18540a72750be630,32,52),(0xfd580b8574b933b1291770,32,55),(0x982cfbcf17444e5e61fd30,33,33),(0x47365ba98b01108dc2ce8,33,43),(0x1de15667e81fef67cdbf60,34,38),(0xfcbfa1ab5e18c0f2b37750,35,38),(0x16269a9be22098aa618560,35,39),(0x78559a4d688a60059e6f48,35,41),(0x693751b9e294ed668ea8b0,35,42),(0x3091f433b140111878c76,38,43),(0x113d2dd085c4d16de35d3e0,38,50),(0x28da4877229d5d6421a43c,38,60),(0x631384667ce1a42ca5ca18,38,61),(0x83d4d88fe6c28a9793bc50,38,62),(0x354a25434b169cfcbc3b5,39,43),(0x202d70fd19aa875ba31a58,39,45),(0x21159d4b22be79c5cf5780,39,58),(0xcc55e6e1776bd42d4ba6c,40,41),(0x686c0af7748e06e872ed8,41,43),(0x1f0b64d1b5fb1b464d2a10,41,49),(0xa2bd153c712027421ecd8,41,58),(0x18ccc2b74b8f338248f9dc,41,62),(0x14828293df95efcd50488,42,43),(0x27f8dfdd2beb88c6e14d0,42,46),(0x4a349bc5ad54c94b3742a8,42,50),(0x1d323ff2556c65e3d992c,42,51),(0x2c1cf0363de554e3e33bc,42,57),(0x47b692753f2626267ae8fd,43,52),(0x2cf920bb4c1bb80caad560,43,59),(0x34c8968445f0a515f30eea,52,52),(0x2470b5f3b73d052f02ad304,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3446 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3446

namespace W113Vega13.C04.N3447
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3447
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3447.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,4286,0x1002100111100,[.raw 2 0x1fdf55f 15 0x13a0139023401310128020b012c02]⟩,⟨2,17336,0x111021000011,[.raw 2 0x357dff5 10 0x12c02013a0138013206]⟩,⟨2,47550,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402012c02]⟩,⟨2,74085,0x100102111100,[.raw 2 0x37df55f 11 0x1932012b01261907013002]⟩,⟨2,97764,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13a0138013206012c02]⟩,⟨2,0x29ac3,0x2100100111100,[.raw 2 0x37df55f 6 0x13402013002]⟩,⟨2,0x1dc8f,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,3439,0x1110012000111,[.raw 2 0x15f7fd5 12 0x12e020c04013a0139013206]⟩,⟨2,66942,0x1110210001110,[.raw 2 0x15f7f57 16 0x13a01370132020c0801390132013106]⟩,⟨2,35588,0x1002100110100,[.raw 2 0x1fdf5df 14 0x1390134013106013a0132012c06]⟩,⟨2,40851,0x1110210000110,[.raw 2 0x15f7fd7 8 0x137020c04012802]⟩,⟨2,0x2f4c9,0x121001010011,[.raw 2 0x377ddf5 6 0x13e02013502]⟩,⟨2,0x1d01a,0x1012010000111,[.raw 2 0x1df7fd5 25 0x131020f3a0f3914342832052f2d2d012b0a1c0a1808124115]⟩,⟨2,6923,0x1011010000211,[.raw 2 0x1d77ff5 11 0x131021932012b01261907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3447.length) := [(7868,0,0),(15645,0,1),(15627,0,2),(15696,0,3),(15715,0,4),(15675,0,5),(15744,0,6),(15702,0,7),(15686,0,8),(15740,0,9),(15715,0,10),(15716,0,11),(15726,0,12),(0x980c3,0,16),(2503,0,53),(0x154a07,0,55),(7905,1,1),(15686,1,2),(15752,1,3),(15841,1,4),(15662,1,5),(15542,1,6),(15735,1,7),(15691,1,8),(15566,1,9),(15652,1,10),(15671,1,11),(15859,1,12),(7893,2,2),(15748,2,3),(15565,2,4),(15815,2,5),(15577,2,6),(15753,2,7),(15715,2,8),(15604,2,9),(15894,2,10),(15689,2,11),(15551,2,12),(7848,3,3),(15714,3,4),(15695,3,5),(15712,3,6),(15679,3,7),(15685,3,8),(15693,3,9),(15648,3,10),(15731,3,11),(15681,3,12),(0x93027,3,16),(76843,3,39),(0x3579f6,3,52),(8010,4,4),(15582,4,5),(15636,4,6),(15744,4,7),(15620,4,8),(15509,4,9),(15583,4,10),(15922,4,11),(16064,4,12),(7885,5,5),(15729,5,6),(15676,5,7),(15713,5,8),(15742,5,9),(15766,5,10),(15639,5,11),(15518,5,12),(7914,6,6),(15664,6,7),(15808,6,8),(15885,6,9),(15584,6,10),(15569,6,11),(15698,6,12),(7864,7,7),(15562,7,8),(15549,7,9),(15941,7,10),(15936,7,11),(15578,7,12),(7947,8,8),(15986,8,9),(15285,8,10),(15388,8,11),(15810,8,12),(8080,9,9),(15202,9,10),(15209,9,11),(15815,9,12),(8371,10,10),(16335,10,11),(15007,10,12),(8189,11,11),(15536,11,12),(8200,12,12),(18483,14,43),(0x3d812,14,50),(44059,14,58),(0x5d9bd,15,50),(41893,15,59),(14200,16,43),(57669,17,58),(32432,18,43),(92742,21,58),(2758,22,43),(0x22d71,22,49),(0xa12a9,24,34),(0x25450,24,59),(0x48372,24,60),(0x5b69a,26,34),(26023,26,49),(0x18e47,26,58),(0x19366,26,60),(0x1f8b4,27,50),(10056,28,43),(0x52ba5,28,50),(0x2c1a1,29,50),(21768,31,49),(0x41ebe,31,50),(0xba8fe,32,34),(0x6fef2,32,59),(16044,32,61),(40400,34,38),(0x11817a,34,40),(0x21865,34,43),(0xc4523,34,52),(0xec7b8,34,56),(0x80afa,34,60),(0x8b1db,34,62),(0xe040c,35,35),(0x484ec3,35,36),(0x1beb91,35,48),(0x14fbc0,35,53),(0x1107d0,36,52),(0x3063fb,36,53),(55358,37,50),(12586,42,50),(64893,43,44),(36541,43,48),(4284,43,49),(40084,43,53),(78487,43,59),(0xc0e10,44,60),(94822,45,60),(0x5df55,46,46),(73201,46,49),(0x76a61,46,53),(0x3323e,46,55),(0xe66ea,46,58),(0x9e915,49,51),(0x11e835,49,53),(59135,49,60),(0xb6853,51,58),(0xba7cd,52,59),(0x895bb,53,53),(0x27491,53,58),(0x501c1,53,59),(0xc50ba,55,55),(0x6eef8,56,58),(0xbed59,56,59),(0x5b62c,57,60),(0x19881,58,59),(0x70422,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1306,![0,18,-8,0,36,-16,-12,5,-11,-23,-11,23,40]),(930,![0,2,-5,0,0,-3,6,-11,16,22,-40,-28,22]),(64665,![0,1,-1,0,1,-2,-2,-3,1,4,1,2,-1])]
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
theorem conclusion : AffineWireTree.Solves t3447 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3447

namespace W113Vega13.C04.N3448
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3448.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xaa8ce4bcf71f050184,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402012c02]⟩,⟨2,0xa3822a95ef8559286c,0x111021000011,[.raw 2 0x357dff5 10 0x12c02013a0138013206]⟩,⟨2,0x19db5bc919b02367938,0x100102111100,[.raw 2 0x37df55f 11 0x1932012b01261907013002]⟩,⟨2,0x11201c8045763efcd10,0x2100100111100,[.raw 2 0x37df55f 6 0x13402013002]⟩,⟨2,0xf71bb1b653b3f2d47c,0x1110012000111,[.raw 2 0x15f7fd5 12 0x12e020c04013a0139013206]⟩,⟨2,0x2c3b0fe786bd651db4,0x1110012001111,[.raw 2 0x15f7f55 12 0x13a0132012e020c08013902]⟩,⟨2,0x636f32950a3fae994c,0x1101210000,[.raw 2 0x3f5ddff 14 0x13902013a0132012e0222020c0a]⟩,⟨2,0x22429220a9f198f018,0x110210001110,[.raw 2 0x35f7f57 14 0x13a013701320601360132013106]⟩,⟨2,0x3325cef470022ac6c4,0x1112010000111,[.raw 2 0x15f7fd5 14 0x1340131012c06013a0139013206]⟩,⟨2,0xbb4408f1d114ef288,0x1112010001111,[.raw 2 0x15f7f55 14 0x13a013401320131012c0a013902]⟩,⟨2,0x44a691821353a7a620,0x101001210011,[.raw 2 0x377ddf5 25 0x2d3d2d2d022b50230e1d041c121902131012020d5a15013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3448.length) := [(0x15c9da77131010407e8,3,38),(0x1d0ed9958e9838b8794,3,43),(0x418d659f7746142170,13,13),(0x225f08e9e5f329b8828,13,34),(0x91092643fca262c5520,13,36),(0x2d3d5eebe297adb068,13,52),(0x3a1b9ee5ab92f23a9e8,13,58),(0x6b982b86235fac956c,14,61),(0xd136d52c89617dbff0,15,60),(0x26e7971c224dd3c3762,16,60),(0x6557181ea9d5b14666c,16,61),(0x281f36dced5b4f62b0,18,43),(0x4641fcfece28985790,18,61),(0x426a675144fefa35f4,19,58),(0x50ec9a4dce85980b88,22,35),(0xc984514fcd6523f9d4,22,57),(0x12f645301ab97d58e1a,23,60),(0x1086fc89e909f53045e8,24,34),(0x380f91e0bb9658cfc88,24,50),(0x22df50a786c4f37c734,24,58),(0xebd71ba234459baa78,24,59),(0x25a150b2f5290781ed0,25,34),(0x236e93969ff6945be00,25,36),(0x2e5d1a547fa7d719a2,25,60),(0x1f28d095b748d383d48,26,36),(0x5dee5689bfb9584e68,28,35),(0x265b365d487ace079f8,28,45),(0xb2e4446eff9825a9b2,28,60),(0x475f228d91021fddaa0,28,61),(0x11f9d4985c4f7396450,29,45),(0x3d9fa191c99cc55300c,29,50),(0x7d07358f4722e47e08,30,58),(0x20026499e3ec59e145c,31,58),(0x2b6336f20f055f5c140,31,61),(0x8e52d25ee45084f05e8,32,34),(0x27e2c9ceaa7b798f330,32,35),(0x24ce67eb213b5b8284,32,45),(0x241951ae93d9767fa78,32,59),(0x171bd1b1e9d25b6ecf8,33,58),(0xfe532a540458749564,33,61),(0x1bbe738204ade4d8b88,34,43),(0x962b00f498407dd34c,34,56),(0x9939549f3f252f7fda0,34,60),(0x2d65669de29d860cca4,35,48),(0x5f58a9f6c421610c90,36,56),(0x1d53e2d67e9b1625e0,38,58),(0x8d421d1565aab874a8,38,59),(0x87cbe5cbcb86631c2,39,58),(0x339c18617dca1c0e62,39,61),(0xa65cd9907deea94afa,40,59),(0x1a96373d9b750078de,41,58),(0xc76aa91e2eefca0d6,41,60),(0xa8173b23f2bff6452,43,45),(0xb111d40546fe02db40,43,48),(0x42beb577e9ef59a6e8,43,53),(0x248c4468589312818,43,58),(0x98c23fb370510db984,43,59),(0x191e740d2dddff64640,45,45),(0x15a073a19cb16f82bbc,45,49),(0x2089ac72ff3f9be4f5e,45,57),(0x675d4595baf019fb464,45,60),(0x7fe2f8a253ecbe6336,46,53),(0x34813fefd8ca7839e94,48,56),(0x117b1af9d8e07f4bf08,48,57),(0x11c65a56de7d449bcac,49,51),(0xe9e4a0a95997e09d2c,49,53),(0x51420c6cf1e864fbeaa,49,55),(0x339de38d2010c5bfc56,49,59),(0x5a87bbc236b5f096c1b,50,60),(0x64b9d04d5f1a362137c,51,55),(0x196f927ef83502800c4,52,52),(0x1ce5ef234b2718979a6,52,61),(0x9e362915d73920798f8,53,53),(0x644cd7f30c7b675c876,53,57),(0x8ba3e03a0a7c35f19e,55,55),(0x4c09751f318dc2a4d6a,57,57),(0x5d4f99e5be2fa1bc8b6,57,60),(0x47fd0a40a661f9988f0,59,59),(0x4987dbb57a622804404,59,61),(0x1ab28e641ed22d17b19,60,60),(0x9de0cc04cf29ba3ba8,61,61)]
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
theorem conclusion : AffineWireTree.Solves t3448 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3448

namespace W113Vega13.C04.N3449
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3449
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3449.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,18706,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402012c02]⟩,⟨2,0x344a8,0x2100100111100,[.raw 2 0x37df55f 6 0x13402013002]⟩,⟨2,80518,0x1000120110100,[.raw 2 0x1fdf5df 8 0x13802012c020304]⟩,⟨2,13971,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138020304012c02]⟩,⟨2,0x518dc,0x1001010200110,[.raw 2 0x1f77fd7 30 0x4b3c283b3c3a143914351430032b78221e190817061401aa170132020a04]⟩,⟨2,15383,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013402]⟩,⟨2,38523,0x100102110100,[.raw 2 0x37df5df 31 0x143c0f3b143919381e320a310a2e012b1020021d0412060d41190130020304]⟩,⟨2,46332,0x111021000011,[.raw 2 0x357dff5 8 0x12c020138020304]⟩,⟨2,55476,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013402]⟩,⟨2,0x1b1aa,0x110210001110,[.raw 2 0x35f7f57 12 0x13702030401360132013106]⟩,⟨2,3067,0x1110210001110,[.raw 2 0x15f7f57 14 0x137020c02030601390132013106]⟩,⟨2,12377,0x1110210001111,[.raw 2 0x15f7f55 14 0x13701320131020c02030a013902]⟩,⟨2,3185,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,53217,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c040139020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3449.length) := [(10849,0,0),(21422,0,1),(21611,0,2),(21443,0,3),(21603,0,4),(21190,0,5),(21324,0,6),(21153,0,7),(21190,0,8),(21168,0,9),(21721,0,10),(22023,0,11),(21839,0,12),(10767,1,1),(21401,1,2),(21347,1,3),(21423,1,4),(21452,1,5),(21376,1,6),(21715,1,7),(21228,1,8),(21286,1,9),(21623,1,10),(21425,1,11),(21279,1,12),(10857,2,2),(21358,2,3),(21278,2,4),(21159,2,5),(21179,2,6),(21026,2,7),(21703,2,8),(21619,2,9),(21124,2,10),(21614,2,11),(21972,2,12),(10738,3,3),(21460,3,4),(21425,3,5),(21441,3,6),(21390,3,7),(21445,3,8),(21403,3,9),(21412,3,10),(21462,3,11),(21400,3,12),(0x15dbd6,3,46),(0x20ee0f,3,49),(0x2dab3,3,53),(99284,3,55),(0x2e0b49,3,59),(10809,4,4),(21477,4,5),(21441,4,6),(21778,4,7),(21001,4,8),(21005,4,9),(21982,4,10),(21882,4,11),(21222,4,12),(0x1e167c,4,36),(10890,5,5),(21565,5,6),(22097,5,7),(21065,5,8),(21144,5,9),(21830,5,10),(21174,5,11),(20601,5,12),(10774,6,6),(21811,6,7),(21271,6,8),(21328,6,9),(21664,6,10),(21348,6,11),(20937,6,12),(11020,7,7),(20495,7,8),(20817,7,9),(22132,7,10),(20764,7,11),(20690,7,12),(11283,8,8),(22350,8,9),(20093,8,10),(20929,8,11),(21941,8,12),(11110,9,9),(20339,9,10),(20949,9,11),(21675,9,12),(11441,10,10),(21916,10,11),(21116,10,12),(0x7b328,10,60),(11134,11,11),(22580,11,12),(11226,12,12),(42713,12,43),(0x87c88,13,34),(8857,13,43),(0x34df5,14,58),(0x3b182,15,50),(29219,17,58),(4887,18,43),(6981,19,43),(38413,21,58),(0x4c715,22,50),(0x233314,24,34),(0x219254,24,36),(0x36e32,24,58),(5542,25,43),(73054,25,48),(0x3e0d2,25,58),(30679,26,34),(0x301a6,26,48),(0x912b7,26,58),(0x40800,27,50),(0x46c83,27,58),(4860,28,50),(85985,29,45),(0x22958,31,50),(0x196aac,32,36),(0x4195e,32,50),(0x10fdee,33,36),(21354,33,58),(0x63167,33,60),(0x2ae1e,34,43),(0x4a6ab,34,55),(0x37c62,34,60),(0x1f3693,35,46),(0x29fb98,35,49),(0x1b02c1,35,53),(0x108707,35,56),(0xaf9ce,35,57),(99765,36,43),(0x154fb2,36,46),(0x75b26d,36,49),(0x194c4c,36,50),(0x792e7,36,60),(6884,42,50),(30377,43,44),(11310,43,45),(32024,43,48),(87059,43,59),(32962,44,49),(57813,45,49),(96293,46,46),(0xb0dfc,46,49),(0x472ee,48,49),(0x14faf2,48,56),(0x28747,49,59),(0xd1ba9,49,60),(0x103528,50,60),(79906,51,53),(0x14e904,51,58),(0xc3cf7,52,52),(85981,53,53),(0xb24ed,55,55),(0xcaa16,56,59),(0x27b72,57,57),(0xde8ca,58,58),(0xfd0d1,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(86662,![1,-3,2,0,-4,1,2,-3,0,1,4,-1,-1]),(575,![22,1,12,0,9,-15,-9,-15,-12,-14,17,40,34]),(3495,![0,1,-1,0,2,2,1,3,-4,-3,4,0,-2]),(20,![2,6,-14,0,15,19,10,30,-38,-29,40,1,-23]),(252,![2,-12,-2,0,-20,-20,-14,35,21,11,5,40,-29])]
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
theorem conclusion : AffineWireTree.Solves t3449 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3449

namespace W113Vega13.C04.N3452
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3452
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3452.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x71fcf92c0fb34e37651f44,0x1011012000011,[.raw 2 0x1d77ff5 11 0x130021932012b01261907]⟩,⟨2,0x4c03abd391839a8d6ed5fa,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013402]⟩,⟨2,0x14e3feab2fcc9f23e1e2598,0x1010210101100,[.raw 2 0x1df775f 29 0x13502233c233a0f371932232d032b1424221d0e18061714120a0d6e19]⟩,⟨2,0x85291a3b9179a9078aded6,0x2100100111100,[.raw 2 0x37df55f 6 0x13402013002]⟩,⟨2,0x24a56521f44b51db1900d58,0x1001010201110,[.raw 2 0x1f77f57 33 0x3c23c01963901962f01962d062b012704d8230a1a3c18781004f115013a020a04]⟩,⟨2,0x43cc05122b3352e8c3f42c,0x1112010000111,[.raw 2 0x15f7fd5 10 0x131020b040139020304]⟩,⟨2,0x1072381588a07840d87f50,0x1110010201111,[.raw 2 0x15f7f55 12 0x12e0222020c020308013902]⟩,⟨2,0x8775adce19dc65910779a0,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402012c02]⟩,⟨2,0xd827d90861409c3ba2f3e0,0x100102111100,[.raw 2 0x37df55f 11 0x1932012b01261907013002]⟩,⟨2,0x28c862acb38d81069ae2e6,0x201011000011,[.raw 2 0x3f75ff5 12 0x13c013a012d060134020a04]⟩,⟨2,0x13293889c34c05ea699542c,0x101021010011,[.raw 2 0x377ddf5 12 0x13c013a012d020408013502]⟩,⟨2,0xd89d1cd8c953c60cb66f06,0x100102110100,[.raw 2 0x37df5df 13 0x193a012b012619070130020304]⟩,⟨2,0x1a0ecf9e873d21b730ceae,0x1110010201110,[.raw 2 0x15f7f57 19 0x1370223020c020308013a0139013101280209]⟩,⟨2,0x3ace9685a50e3bd764f532,0x1012010000111,[.raw 2 0x1df7fd5 25 0x131020f3914341932052f2d2d012b0a1c0a1808121e034115]⟩,⟨2,0x3e7e56be64aa2abe25fb6,0x1010010201111,[.raw 2 0x1df7f55 36 0x13c02240223020a080f3c503a73395f34782d012b2822081d101c12180a12100e01c819]⟩,⟨2,0x98db7bbb16fda61703f520,0x1001010001211,[.raw 2 0x1f77f75 27 0x13c0201c83a193601c831192d072b062906260196200a0f02f713]⟩,⟨2,0x114a631b5d82c9ed442193e,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138020304012c02]⟩,⟨2,0x3befd2066606d66131fdfa,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x3eda169206daa47eb0e9cc,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c040139020304]⟩,⟨2,0x519216c9e7218bfe9b3bfe,0x1000010101121,[.raw 2 0x1ff775d 34 0x13c022402230604a62f048d2d162b012701260a1e03cc1d0a1a01dc0f0a0d08e515]⟩,⟨2,0x143f7e18fa4349e2875ff6a,0x101201010011,[.raw 2 0x377ddf5 29 0x233c233a0f371932232d032b1424221d0e18061714120a0d6e19013502]⟩,⟨2,0x55ceb0b3669a508c223452,0x1101211000,[.raw 2 0x3f5dd7f 12 0x139020304012e0222020c06]⟩,⟨2,0x122184b67bcde4923bf0c2,0x1001020001111,[.raw 2 0x1f7ff55 12 0x13c0201380132012d020a08]⟩,⟨2,0x1f2b88585b08709e5e1486,0x110210001110,[.raw 2 0x35f7f57 23 0x137020304013c013b023a033601310130012802220411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3452.length) := [(0x418de8d6b03649cbc25f26,3,38),(0x1d677fca3cf05c1abeabb18,13,13),(0x24f8f63099019e9af0a3170,13,18),(0x8811ba52aba824f2dfe,14,43),(0xfa795702b2871d9151ec38,14,45),(0x154fc905ced0798cdc1275e,14,51),(0x266cb08c7dc0f29b99000d8,15,36),(0x9c73d371d5978cbc153cc0,15,55),(0x3971c96f31a862f8048a6e8,15,58),(0x24c5e0c5b917d4d820dece,16,43),(0x24176453374d0a78be87542,16,51),(0x2cb660c9248f59cb2c65fc4,16,56),(0xd7c9f0212e0be44fa981a4,17,50),(0x122a8bc6e4d65f9cb2b3ab2,17,52),(0x3c40f86b6c4a08863b989c,18,18),(0x80e0cb53c9edc6661f5bf2,18,43),(0x5655564412c304e87d86e30,18,50),(0xec9cca144b49c4a416f24,19,43),(0x24a5ab3db3787ea5580dd4e,19,60),(0x98f2c056d98564aabe4c7a,20,57),(0x10a0204981352902019262e,21,45),(0x5ee9e073a0d5c386feb70a,21,48),(0x48508706551bd1a29997ca8,22,36),(0x1e3dcc0d005275a87d20008,22,55),(0x2727d65d967a175804f70c4,22,56),(0x2a39ad041cc0a634f04fdb8,22,60),(0x24e71242edf4df3fd54279c,24,34),(0x299f3f0f5272d2dddc4524,24,47),(0xabe7af317455c01e8542a2,24,57),(0x46fafbeefc41500b1e484c,25,25),(0xa000a2058e557b5f9c48,25,43),(0x6b81949498735448e1a2f8,25,60),(0x161aad67e730b8639c62dc,26,43),(0x136ae3516efc21eaa2a691a,26,50),(0x5f1cf7c31222378bee9bcc2,28,58),(0x1121ab2736250cd2a6400ac,28,60),(0xb38ff284b38aeabc670d18,29,29),(0x4ec9778a220e6d1af5c519e,29,45),(0x1731be724990623e3b943c0,29,57),(0x37a993fd2c3b470156c8a,31,49),(0xccc8c9f5aa7669b725c820,32,55),(0x88003edc907daf2992e4d0,33,50),(0x34be016d2fa2f10a2d994d8,33,55),(0x325fb18ddfe07271b22f08a,33,58),(0xffd848e2ebdd94f0448948,33,60),(0xc06e73f88971d78242ce58,34,41),(0x3bbb96468c03c02436eb4,34,43),(0x11f402aa3dc0e9d24b77cf0,35,38),(0xda3cdbf85be5f52fb6ccc,35,39),(0x1e136181c4ed2d1edb800a0,36,38),(0x20e87d08ac2ad310cef9a2,38,45),(0x4f91220bc9bdc69d91cdc4,39,60),(0x77bebc1352bb22fafdc529,41,57),(0x47bd9a6d6dc6f6cea51016,41,58),(0x11462d8a23a2a25b9254e1a,41,60),(0x5cbc62634e998f00e2a39,42,43),(0x6b1014094f909f4afe26,42,51),(0x5f0a181271b8eb461528e1,42,58),(0x8e66b6545a8230c9ee76e,43,43),(0x989286240733c941860c43,43,45),(0x9d25a45526ee26a7805a3,43,52),(0xba27257838d45b99ebb7da,43,58),(0x3663fc0fea261b2cfbb410,43,60),(0x4fed4d2f9d7eaa3aabc5100,52,52),(0x26aa525e524b417f7cb16eb,53,53),(0x3bfccfcf276b27074598e3f,54,54),(0xc2f151017a393c84f63aad,54,57),(0x6186c62ec80ba7f06a75df6,57,57)]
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
theorem conclusion : AffineWireTree.Solves t3452 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3452

namespace W113Vega13.C04.N3455
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3455
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3455.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x4f6d3c4,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402012c02]⟩,⟨2,0x397b998,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13d022404012c02]⟩,⟨2,0x8b2da56,0x2100100111100,[.raw 2 0x37df55f 6 0x13402013002]⟩,⟨2,0x15b31c6,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013402]⟩,⟨2,0x640f38b,0x1000120110100,[.raw 2 0x1fdf5df 8 0x13802012c020304]⟩,⟨2,0x1331afe,0x110210000110,[.raw 2 0x35f7fd7 17 0x13702013e01360135013201310128020d]⟩,⟨2,0x52d1e88,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x1c62d9f,0x110210001110,[.raw 2 0x35f7f57 12 0x13702030401360132013106]⟩,⟨2,0x7d85d89,0x1012010000111,[.raw 2 0x1df7fd5 25 0x131020f3914341932052f2d2d012b0a1c0a1808121e034115]⟩,⟨2,0xab9d54,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1370223020c06012802]⟩,⟨2,0x9234b1,0x1110010200111,[.raw 2 0x15f7fd5 12 0x12e0222020c060139020304]⟩,⟨2,0x29755ff,0x1110210000111,[.raw 2 0x15f7fd5 14 0x13701320131020c080139020304]⟩,⟨2,0x1abbffe,0x1021010000111,[.raw 2 0x1f77fd5 8 0x13102013c020304]⟩,⟨2,0x159465b,0x1102111000,[.raw 2 0x3f5f57f 10 0x139020304012e020c04]⟩,⟨2,0x187e58,0x1101211000,[.raw 2 0x3f5dd7f 12 0x139020304012e0222020c06]⟩,⟨2,0xbbea991,0x101201010011,[.raw 2 0x377ddf5 17 0x23e013a0139023701310128020d013502]⟩,⟨2,0xd2208,0x10110100120,[.raw 2 0x3dd77df 16 0x139013701310224022302030c013e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3455.length) := [(0x376f3,0,0),(0x6e9fb,0,1),(0x6eb9d,0,2),(0x6e989,0,3),(0x6e34b,0,4),(0x6ea54,0,5),(0x6ee5e,0,6),(0x6ecca,0,7),(0x6e4c7,0,8),(0x6eae9,0,9),(0x6eddb,0,10),(0x6e81d,0,11),(0x6e11c,0,12),(0x13b506350,0,34),(0xad387eee,0,36),(0x5b951226,0,45),(0xaf9c74db,0,48),(0x77b8d30,0,62),(0x370f9,1,1),(0x6edea,1,2),(0x6e966,1,3),(0x6e2d6,1,4),(0x6eb55,1,5),(0x6ec3f,1,6),(0x6ed6b,1,7),(0x6ec20,1,8),(0x6ea5c,1,9),(0x6ef58,1,10),(0x6e8d4,1,11),(0x6dec3,1,12),(0x37194,2,2),(0x6e975,2,3),(0x6f070,2,4),(0x6e924,2,5),(0x6e922,2,6),(0x6e5eb,2,7),(0x6e6d8,2,8),(0x6eb22,2,9),(0x6e544,2,10),(0x6e976,2,11),(0x6f0ff,2,12),(0x374eb,3,3),(0x6e975,3,4),(0x6e9af,3,5),(0x6e99f,3,6),(0x6e9d5,3,7),(0x6e9a9,3,8),(0x6e985,3,9),(0x6e9b6,3,10),(0x6e9b9,3,11),(0x6e9ba,3,12),(0x1196af7e,3,14),(0x21357937,3,17),(0x41b687cd,3,46),(0x31294cfb,3,52),(0xafb5e22,3,59),(0x372aa,4,4),(0x6ec0e,4,5),(0x6ec32,4,6),(0x6e95d,4,7),(0x6ea64,4,8),(0x6ec00,4,9),(0x6e940,4,10),(0x6e5f2,4,11),(0x6e49b,4,12),(0x37369,5,5),(0x6e742,5,6),(0x6e804,5,7),(0x6ea73,5,8),(0x6ea44,5,9),(0x6e708,5,10),(0x6eca0,5,11),(0x6edf8,5,12),(0x372d2,6,6),(0x6e81e,6,7),(0x6eae2,6,8),(0x6ea6b,6,9),(0x6e73c,6,10),(0x6ebbe,6,11),(0x6eda6,6,12),(0x375da,7,7),(0x6ea1f,7,8),(0x6e85d,7,9),(0x6ec6f,7,10),(0x6ecb1,7,11),(0x6e7a8,7,12),(0x37372,8,8),(0x6e809,8,9),(0x6ea24,8,10),(0x6eb1e,8,11),(0x6e9a7,8,12),(0x3724f,9,9),(0x6e782,9,10),(0x6e6c0,9,11),(0x6f2a1,9,12),(0x3768c,10,10),(0x6ee18,10,11),(0x6e769,10,12),(0x371ee,11,11),(0x6e43d,11,12),(0xa868e1,11,43),(0x37032,12,12),(0x7c504cc,13,49),(0x1a66be9,14,43),(0x16b47da,15,36),(0x112c58b,16,43),(0x1ee7717,18,43),(0x20c57a8b,18,50),(0xa4ffd2,26,29),(0xd12456,27,43),(0x2c8cb9,29,43),(0xef5a76,29,45),(0x12010142,29,58),(0x577dd1,31,43),(0x2daf29fd,32,34),(0x2bc41020,32,36),(0xde4b8ee,33,34),(0x331168b,33,45),(0x13b07f1d,33,48),(0x42297b6,34,43),(0x66730d7,34,52),(0x583080c0,34,58),(0xfec9cc,34,59),(0xabbf19e2,34,61),(0x53b93e72,34,62),(0xb3d6620f,35,36),(0x61136236,35,48),(0x966c464,35,49),(0x160325fb,35,53),(0x3c73ddf9,36,46),(0x5974351,36,52),(0x8042648,36,58),(0x7c6b604d,36,61),(0x8cb9c,39,43),(0xbfadb,43,43),(0xf46485,43,45),(0x114e398,43,49),(0x2059001,43,55),(0x40ef9cb7,45,49),(0x2e7edace,47,58),(0x1cbf1c86,48,49),(0x98d303c,48,58),(0x539400f3,48,61),(0x24846fc9,49,58),(0x48145a45,50,55),(0x11b7fb15,50,57),(0x1b0a2777,50,62),(0x2f7a3c2b,51,53),(0x32f1b2e5,55,58),(0xb32113c,57,58),(0x239d4237,58,62),(0x38c56c9,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x129da3,![0,2,-3,0,2,1,-1,0,1,1,2,-4,-4]),(0x43893,![30,30,-17,0,21,-18,-13,-6,8,-24,6,-1,40]),(0x2b9c13,![22,25,-20,0,-3,-20,30,-4,-40,29,-3,23,-16]),(0x6d49840,![1,-2,3,0,0,-1,0,0,-1,-2,0,4,3]),(0x4f828,![11,40,-33,0,30,-22,-35,-4,16,6,-16,16,24]),(0x16e343,![30,20,-12,0,-21,-12,-5,27,4,-13,37,23,-40]),(0x137e76,![40,8,-1,0,-1,0,17,-6,-30,13,-7,-9,10]),(0x1032c4,![5,11,-15,0,5,-6,-9,-18,16,40,-17,-15,-17]),(72683,![6,34,-33,0,27,14,11,-12,-34,-10,-16,-20,40]),(0xa5e26,![40,0,11,0,12,1,-38,-3,35,-20,-6,-5,25]),(0x83ea3,![4,18,-25,0,12,21,17,-34,-23,40,-38,-40,15]),(0x32fa4,![18,24,-12,0,23,-23,-17,-9,-5,-7,-15,40,40]),(5585,![6,8,-8,0,-2,-1,-15,-2,-13,36,2,29,-40])]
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
theorem conclusion : AffineWireTree.Solves t3455 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3455

namespace W113Vega13.C04.N3456
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3456
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3456.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x1930b,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013402]⟩,⟨2,0x1a28f,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402012c02]⟩,⟨2,25566,0x100120110100,[.raw 2 0x37df5df 12 0x13d013a0137060130020304]⟩,⟨2,12504,0x100120111100,[.raw 2 0x37df55f 10 0x13d0137013206013002]⟩,⟨2,91609,0x2100100111100,[.raw 2 0x37df55f 6 0x13402013002]⟩,⟨2,0x3ae85,0x10110200100,[.raw 2 0x3dd7fdf 23 0x13e02032b4623041d061c0a1922120a10140d78035513]⟩,⟨2,62530,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13d022404012c02]⟩,⟨2,29693,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1370223020c06012802]⟩,⟨2,9613,0x1011010201110,[.raw 2 0x1d77f57 25 0x53d192f192d012b0220161602140210080f020d3c15013a02]⟩,⟨2,92727,0x1012010000111,[.raw 2 0x1df7fd5 25 0x131020f3914341932052f2d2d012b0a1c0a1808121e034115]⟩,⟨2,872,0x1110210000110,[.raw 2 0x15f7fd7 8 0x137020c04012802]⟩,⟨2,31022,0x1110210000111,[.raw 2 0x15f7fd5 14 0x13701320131020c080139020304]⟩,⟨2,52402,0x1110210001111,[.raw 2 0x15f7f55 14 0x13701320131020c02030a013902]⟩,⟨2,46816,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,12891,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x1390134013106012e020304]⟩,⟨2,24156,0x1021010001111,[.raw 2 0x1f77f55 8 0x131020304013c02]⟩,⟨2,976,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13902012e020c020306]⟩,⟨2,39424,0x1102111000,[.raw 2 0x3f5f57f 10 0x139020304012e020c04]⟩,⟨2,378,0x1101001210011,[.raw 2 0x177ddf5 29 0x72b02de230420021e041a02164c134812020e4a0d02ed15013e020304]⟩,⟨2,15204,0x110210000110,[.raw 2 0x35f7fd7 8 0x137020128020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3456.length) := [(11860,0,0),(25165,0,1),(25943,0,2),(25320,0,3),(25095,0,4),(25322,0,5),(24835,0,6),(25898,0,7),(25364,0,8),(25102,0,9),(25863,0,10),(25163,0,11),(24938,0,12),(0x29c6f8,0,35),(0x1cc53b,0,45),(0xcb1c4,0,48),(12929,1,1),(25993,1,2),(24944,1,3),(24329,1,4),(25186,1,5),(24700,1,6),(24738,1,7),(25650,1,8),(25878,1,9),(25382,1,10),(25080,1,11),(24734,1,12),(12609,2,2),(25036,2,3),(25211,2,4),(25031,2,5),(25860,2,6),(25847,2,7),(24471,2,8),(24630,2,9),(25253,2,10),(25510,2,11),(25380,2,12),(12771,3,3),(25538,3,4),(25463,3,5),(25404,3,6),(25404,3,7),(25434,3,8),(25392,3,9),(25402,3,10),(25438,3,11),(25423,3,12),(0x85817,3,15),(0x86bef,3,21),(0xe042c,3,26),(0x76f07,3,32),(93959,3,42),(0x78244,3,46),(2969,3,58),(0x1269f0,3,61),(12256,4,4),(25424,4,5),(25812,4,6),(24962,4,7),(25684,4,8),(26115,4,9),(25835,4,10),(25740,4,11),(25083,4,12),(12664,5,5),(26171,5,6),(25520,5,7),(25114,5,8),(24909,5,9),(25450,5,10),(24939,5,11),(25581,5,12),(12508,6,6),(25645,6,7),(25465,6,8),(24179,6,9),(24980,6,10),(24462,6,11),(26915,6,12),(12321,7,7),(25163,7,8),(25608,7,9),(24914,7,10),(26209,7,11),(25613,7,12),(12931,8,8),(25767,8,9),(25560,8,10),(24589,8,11),(24806,8,12),(13109,9,9),(25502,9,10),(25903,9,11),(24153,9,12),(22874,9,43),(12422,10,10),(25272,10,11),(25608,10,12),(13984,11,11),(24529,11,12),(0x23d4d,11,43),(13063,12,12),(0x1e5429,12,58),(0x2e26e,12,61),(0x20b5d,13,50),(1336,14,43),(3585,15,43),(0x2c927,18,18),(53973,18,24),(15643,18,43),(0x39a41,18,62),(2364,19,43),(0x535d7,24,35),(16271,24,43),(0x4fd9f,24,52),(18728,25,29),(0x4a15d,28,62),(0x48367,29,62),(0x1bab8,32,62),(0x56c18,33,34),(0x16954d,33,36),(0x5cf84,33,55),(0x14b59c,34,48),(0x26f91f,34,49),(0x29a6ec,34,50),(0x262adf,34,56),(0x1b6654,34,61),(0x446d1f,35,36),(95766,35,43),(0x1913a9,35,55),(0xae5b5,35,56),(0x1bc789,36,36),(0x5304d4,36,49),(0x18ffd3,36,52),(3687,37,43),(115,38,43),(2399,39,43),(219,40,48),(688,42,43),(48534,43,54),(0x6d774,45,50),(0xa475d,45,58),(0xb1b25,47,58),(0x84213,48,49),(0x2b849c,48,61),(0x2623a,48,62),(0x1636e1,49,49),(0x24ad28,49,51),(15751,50,61),(0x2b0e3,51,51),(0xb180e,52,52),(0x25eaa,59,62),(0x2bfca,60,61),(0xc291c,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(604,![2,-22,19,0,-40,4,15,-29,8,21,5,8,-1]),(871,![2,-11,19,0,-3,2,8,17,-30,-18,-6,40,14]),(60129,![0,1,-1,0,1,-1,-3,0,0,3,0,4,-3]),(733,![2,9,-6,0,5,-13,-29,2,3,32,2,40,-34]),(3901,![40,12,-4,0,10,-1,7,-20,-3,4,-22,5,8]),(226,![4,14,-17,0,-9,-20,40,6,-17,-1,14,-2,-24])]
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
theorem conclusion : AffineWireTree.Solves t3456 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3456

namespace W113Vega13.C04.N3457
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3457
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3457.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0xaefe176899956b74430,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013402]⟩,⟨2,0xebfc75e2ffc3bdf06f8,0x111021000011,[.raw 2 0x357dff5 8 0x12c020138020304]⟩,⟨2,0x1b6707c870fd03b6c20,0x111021001011,[.raw 2 0x357df75 8 0x12c020304013802]⟩,⟨2,0x4688c459964e71eb0e4,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402012c02]⟩,⟨2,0xecb5f2d798e3bc79c94,0x2100100111100,[.raw 2 0x37df55f 6 0x13402013002]⟩,⟨2,0x40b42b6e8d26115da24,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c040139020304]⟩,⟨2,0x6d320e6e313a229fc4,0x1110012001111,[.raw 2 0x15f7f55 10 0x12e020c020306013902]⟩,⟨2,0x9bfca71d31a1fef1678,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x920a6c852592f0dd618,0x100102111100,[.raw 2 0x37df55f 11 0x1932012b01261907013002]⟩,⟨2,0x7c6da5e81e8be91ee50,0x1011012000011,[.raw 2 0x1d77ff5 11 0x130021932012b01261907]⟩,⟨2,0x31a2e5ae32f369d1600,0x1110210001111,[.raw 2 0x15f7f55 14 0x13701320131020c02030a013902]⟩,⟨2,0x18cf4b825cfe12d3d8b0,0x110101000021,[.raw 2 0x35ddffd 30 0x13d0204a62f048d2d162b02260a1e0a1d03cc1a0a1001d20f0a0d08e515]⟩,⟨2,0x2917728c20599c0b6c4,0x110101001021,[.raw 2 0x35ddf7d 23 0x13d0203040d2b0729012602ac230a1a78183c0d02c50f]⟩,⟨2,0x10decc2941e0b7f27f40,0x110201000011,[.raw 2 0x35fdff5 24 0x13d02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x1b9f43fad83f0314068,0x1110210001110,[.raw 2 0x15f7f57 17 0x137020c020306013a0139013101280209]⟩,⟨2,0xbde720eee2d0617d040,0x1012010000111,[.raw 2 0x1df7fd5 25 0x131020f3914341932052f2d2d012b0a1c0a1808121e034115]⟩,⟨2,0x78423f299e96486324,0x1011010200110,[.raw 2 0x1d77fd7 39 0x1af3c01af38079d36193504bf31079d2d252b072a03902303902203f41602a20f0eba19013202]⟩,⟨2,0x5976b76d05965e14388,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1330222020c06012802]⟩,⟨2,0x354841a494c522fd05c,0x1021010001111,[.raw 2 0x1f77f55 8 0x131020304013c02]⟩,⟨2,0xc5614262a98bfbb0ec,0x110011000211,[.raw 2 0x35f5ff5 12 0x12e02013901340131020308]⟩,⟨2,0xa1c860e4fced323104,0x1002100111100,[.raw 2 0x1fdf55f 12 0x13901340131020308012c02]⟩,⟨2,0xf583cf173391f3be1b8,0x1001010110120,[.raw 2 0x1f775df 23 0xd2b0729012602ac230a1a78183c0d02c50f013d020304]⟩,⟨2,0x4061002dce0cd293d68,0x101001210011,[.raw 2 0x377ddf5 25 0x2d3a2d2d022b50230e1d041c121a02131012020d5a15013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3457.length) := [(0x4f90918cb2cf32826678,3,13),(0xcc8c87991fa85adddb68,3,33),(0x1a866db147775da8e64c,3,38),(0x560efe65f538fa3a328,3,41),(0x436c2a895c7c7ce24b28,4,4),(0x1d1e7c9a610e2fbd296f4,10,56),(0x1d7d95a184ba1b04d160,13,13),(0x5063df3fcea965733e0,13,26),(0x1a017a99ee5721e9778,13,50),(0x2429a2d72376dc0421b0,13,61),(0x5da06032bb44bbc690,14,43),(0x47ba161e5746422cdf9c,14,51),(0x1c1ae0ec31ada15c536c,14,52),(0x1e9063f96f77997d144,15,15),(0xbe567c4e82d1df5e5b0,15,34),(0x1c050de9c8ce55f91c8,16,49),(0x1ff38e5579cd41c76c7c,18,18),(0x3a477a160b2813c0d3c,18,43),(0x83444d73606a4f02ba0,18,51),(0x3931901aa445ce7ce8cc,18,61),(0x4f6f30edee449b5bff8,21,35),(0x46a064ef2416fd3c7da0,22,35),(0xa635efbd52a24fb2458,22,49),(0x1b6fb579b687f016df1c,22,51),(0x38d308fd8aeee5025258,25,35),(0x7268a8c4225848a84fc,25,48),(0x4bc02b69a4f74a9250a4,25,49),(0x35d706f380eb333e9a8,25,61),(0x4b20bb2cba3ef88ff738,26,35),(0x35b87ae210818218a74,26,49),(0x1e8f143b050d12bc1da0,27,61),(0x11e2fa2a0a12c0ce8718,28,35),(0x53792bc2d414de6dd10c,28,51),(0x7bf3c37fa5da8d2d5bc,29,61),(0x11b7708c94827d7789cc,31,45),(0x517cccf1c501cbdc8d08,31,49),(0x1f6960a702f6b5455260,31,61),(0x6350d8ef4e60de21ed0,32,34),(0x14c411cb4d9c572c3048,32,35),(0x49afc58b18ad416e8ec,32,50),(0xb8c23b56c968ea24c3c,32,56),(0x620d237f3de84509f128,33,34),(0xa383afb6cbecf7003780,33,35),(0x849c80d22331d158cd80,33,61),(0xa29ec1f953d3ee75ff4,35,41),(0x599c66c6204637183e6,38,61),(0x6d0ac40ebcfdc2e47308,40,45),(0xc4939c55ff86f2199c,41,61),(0x2e45733429319eb49,43,43),(0x44773687bbe739a1062,43,45),(0x9e67862b6cdd72f4a14,43,48),(0xd031d809a020d8d6d76,43,51),(0xf95f01b02305c29da12,43,52),(0xb21c5f65e218886ea2,43,54),(0x2148d4324c06f96769ae,44,45),(0x31418cc30cc9455a338a,45,58),(0x1694c3ba7daf565446d6,46,52),(0x441cdab3da88e533b494,46,53),(0x268714d56255297c7090,48,48),(0x209b4d0a8e264e4d8a8,49,51),(0x2bbb7cb0235e4b5628f0,49,53),(0x21a4b1b222eed4ca11dc,51,52),(0x185639ca049c5b41bf86,51,55),(0x27b18a2305ba7f63295d,52,52),(0xa8b10c5d45cbc65ecfe,52,58),(0x1f4be83233e62a473672,53,53),(0x311d74b028f872c04502,55,55),(0x50a9816aa5d80eec45e2,56,60),(0x52cd4e3ad3a6605c8af4,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3457 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3457

namespace W113Vega13.C04.N3458
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3458
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3458.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x562b3ec98a515f05e7af12,0x1011012000011,[.raw 2 0x1d77ff5 11 0x130021932012b01261907]⟩,⟨2,0x3694eaf8fcbc89516d2732,0x11011000211,[.raw 2 0x3d75ff5 10 0x1330131012806013402]⟩,⟨2,0x2ab41ea2eed85f6c72e39e,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013402]⟩,⟨2,0x141d87c4e0068378826148,0x1012010000111,[.raw 2 0x1df7fd5 17 0x13102053b052d02210220021804120a0d]⟩,⟨2,0x3207248be3313c17bd9560,0x1011010001211,[.raw 2 0x1d77f75 13 0x131020304193a012b01261907]⟩,⟨2,0x422a0070ff122259a74f1c,0x100102111100,[.raw 2 0x37df55f 11 0x1932012b01261907013002]⟩,⟨2,0x12ac5f30fd0e2633287c7a,0x100102110100,[.raw 2 0x37df5df 13 0x193a012b012619070130020304]⟩,⟨2,0x3111b73731195c643d662,0x1011020001111,[.raw 2 0x1d7ff55 12 0x13102030401380132012d06]⟩,⟨2,0x1ea570c1777e5ad39c6d7c,0x1011010200110,[.raw 2 0x1d77fd7 34 0x2ac3b02ac3604d8310b2b05290b2702ac2378206e160a106e0f3c0d06eb19013202]⟩,⟨2,0x15c91bf7332cfc9f4af568,0x1011010201110,[.raw 2 0x1d77f57 29 0x2932f02932d0b2b01270a200a1a01e6160a146e0f0a0d04d815013a02]⟩,⟨2,0x2e3b20abf4e382bdc2a0b2,0x1000120110100,[.raw 2 0x1fdf5df 8 0x13802012c020304]⟩,⟨2,0x60018a48bfd85dc81caa32,0x110012000110,[.raw 2 0x35f7fd7 8 0x133020128020c04]⟩,⟨2,0x226c4fc1b4691ad3efe79a,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x1bdc5c301334398df257a,0x1110210000110,[.raw 2 0x15f7fd7 8 0x137020c04012802]⟩,⟨2,0x2f777f7676392ad11a9b52,0x1001010201110,[.raw 2 0x1f77f57 30 0x2ac3b019635062b0127461a3c113c0e02ac0c04d80303db13013a020a04]⟩,⟨2,0x18351567651f7a1b9a67f6,0x11211000011,[.raw 2 0x3d75ff5 21 0x53b0539053505310530041f041d02170f11013402]⟩,⟨2,0x542c2551dc7e2b94694ae4,0x1002100111100,[.raw 2 0x1fdf55f 12 0x13901340131020308012c02]⟩,⟨2,0xcab97f9a139c52ed6ac32,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13902012e020c020306]⟩,⟨2,0xb898f311d49f2bdd480f2,0x1102111000,[.raw 2 0x3f5f57f 10 0x139020304012e020c04]⟩,⟨2,0xf2499709754a05c5609c,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13602012e020304]⟩,⟨2,0x22d8b271c4976986f5dc4e,0x110210000110,[.raw 2 0x35f7fd7 8 0x137020128020c04]⟩,⟨2,0x16c0c9178addba61dab4c,0x100100110120,[.raw 2 0x37df5df 35 0x1aa3b019b3a1e32152b441d061c061b061a12133212061101940f02f2190130020304]⟩,⟨2,0x45fefca70ce134ad47dca,0x110101010120,[.raw 2 0x35ddddf 30 0x19636019633072b0129012646213c1d3c0f02c511013b020c0203020008]⟩,⟨2,0x289bb25aae2da9949652e,0x1001010201010,[.raw 2 0x1f77f77 29 0x13b020c020306463a19382d31012b0a211220141c0a150a0f0a0e5f15]⟩,⟨2,0xb2a0658db06b74d1aab8da,0x1001010100020,[.raw 2 0x1f777ff 27 0x13b020c04012a03290127032601a6210a1f1e1a0a160a1202d413]⟩,⟨2,0x41ac8375dcd58f876300d2,0x101001210011,[.raw 2 0x377ddf5 36 0x2a23b02bb3a5f331e2b02a223141e01b81c441a01a4120a110a0e01c20d05ee19013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3458.length) := [(0xaf7efbd5f13f0463e68f0,0,38),(0x18288a07cbf5a1dfd569ac4,3,26),(0x2307b952bc2bbeb843ece4,3,38),(0xd61c5049ea5cfd71ebf094,12,26),(0xb58870d1c6a92b2b18ba7c,13,13),(0x22d6cde273ffaba702757c,13,16),(0xa96e869bff33035ab193b8,13,18),(0x514c4fd2b584917a16456c,13,29),(0x5655610f1069653d422e20,13,31),(0x642d414a70b44c51ceb46,13,43),(0x78d403bad2755bf5b0aadc,13,49),(0x20facbb8402327308506a6,13,55),(0x2e9ad3caca167660e85fc0,14,14),(0x7c3773928192bad1acff6,14,43),(0x37b4e7fd3fc02634b43224,15,15),(0xff0adf7f2599f094bb0cd0,15,56),(0x73a02af42576fdc9d07f6,17,43),(0x114712fe6cf0ed4e59989fc,18,18),(0x2099c51373bfea3f73a724,18,43),(0x54e217e0722b2d3a57691a,21,59),(0xcf2fe9fb7d5b82a509b74,22,24),(0x1404006365fbd4268b0c23e,22,56),(0xd0ef07bdf3ca26a40c2920,23,29),(0x4aa547eb79702386a5b48,23,52),(0x267614cf271d3c197e641c,24,34),(0x2e7b51a5a7dc459be72f1dc,24,36),(0x10305debf55d1f9fbf0220,24,48),(0x1144f53acfb1879b908470,24,52),(0x641e70d4c9925cc93b3e64,25,48),(0xb1747a86ddb3540650e0de,25,49),(0x489d050cd2f82f432989cc,25,59),(0x8a74d1212681633ffd9d00,26,36),(0x13f55d99988ff788cfedf8,26,48),(0x10acb2ee08d06e9535d940c,26,49),(0x30b17067d23c68e08e640a,26,53),(0x199b126366ab54770d12646,26,59),(0x7d782248550f6aa96d5e7e,27,49),(0x167eaa8f21a7fa273a17662,27,59),(0x7c0caee198b0c8f626f9cc,28,51),(0x66de0e7198f7922717b43e,28,59),(0xf75a4b24f85adf57f9b0f4,29,36),(0x1a1d77c6a5797a90e9da0,29,43),(0x753f3d69e2bdd4cb79e310,29,56),(0x46ceb726ab1e0421e685d4,29,58),(0x388249e4944ca5a8c6fc24,31,33),(0x188b8fa531da2d5712ada,31,43),(0x27c2156250bed7700843d44,31,49),(0x4baf9532f67d376bb6a56a,32,53),(0xc5d8b9e1e4e477bd123a2a,32,58),(0x680eae613fcd5389e21f38,33,33),(0xfbdee6d69598fa0926a00a,33,55),(0x2fc06969b6f5d57cae9b6c,36,38),(0x1118d41251dfefb336f1c,36,41),(0x16a2a4d96bf5bd4846fd4,38,50),(0x17ffee460665ac7294fa1c,38,59),(0x1ba3effae58bb276894f1a,41,49),(0x2459b68ce8862597f11d40,41,59),(0xa1bdc78f0ec63be5cbd2f,42,58),(0x1173ced0ea538e807117a,43,43),(0x28ac7e488e8876acd40a82,43,45),(0xfdacd3411342e98ae78db,43,48),(0x3f55de072e2cfaf8dfb0ba,43,52),(0x1654e913478711a691df7d,43,54),(0x24a6e1fb71e4839132dd86,43,55),(0xbf22e44faa401b1ff08977,46,55),(0x5f7888625bcf634663f8ca,54,54)]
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
theorem conclusion : AffineWireTree.Solves t3458 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3458

namespace W113Vega13.C04.N3459
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3459
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3459.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2652a,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013402]⟩,⟨2,0x25c67,0x2100100111100,[.raw 2 0x37df55f 6 0x13402013002]⟩,⟨2,84802,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402012c02]⟩,⟨2,0x1a397,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,12438,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013602]⟩,⟨2,50686,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013402]⟩,⟨2,29014,0x1011012000011,[.raw 2 0x1d77ff5 11 0x130021932012b01261907]⟩,⟨2,33374,0x100102111100,[.raw 2 0x37df55f 11 0x1932012b01261907013002]⟩,⟨2,52330,0x1110012000110,[.raw 2 0x15f7fd7 10 0x1340133013006012802]⟩,⟨2,13072,0x1112010000110,[.raw 2 0x15f7fd7 10 0x1340131012d06012802]⟩,⟨2,80767,0x1012010000111,[.raw 2 0x1df7fd5 25 0x131020f380f3614342832052f2d2d012b0a1c101802124115]⟩,⟨2,29335,0x1011010200110,[.raw 2 0x1d77fd7 35 0x2ac3601963502ac3102ac2d132b0729072602ac2302ac220182163c0f068717013202]⟩,⟨2,68606,0x1001010110120,[.raw 2 0x1f775df 23 0xd2b0729012602ac230a1a78183c0d02c50f0138022404]⟩,⟨2,0x1ee00,0x110101001021,[.raw 2 0x35ddf7d 23 0x1380224040d2b0729012602ac230a1a78183c0d02c50f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3459.length) := [(5198,0,0),(10529,0,1),(10087,0,2),(10466,0,3),(10537,0,4),(10441,0,5),(10434,0,6),(10197,0,7),(10534,0,8),(10500,0,9),(10367,0,10),(10236,0,11),(10740,0,12),(0x8811a,0,56),(5275,1,1),(10674,1,2),(10343,1,3),(10066,1,4),(10482,1,5),(10499,1,6),(10702,1,7),(10459,1,8),(10495,1,9),(10510,1,10),(10263,1,11),(10129,1,12),(5174,2,2),(10397,2,3),(10342,2,4),(10437,2,5),(10433,2,6),(10146,2,7),(10439,2,8),(10350,2,9),(10438,2,10),(10729,2,11),(10785,2,12),(5225,3,3),(10537,3,4),(10422,3,5),(10432,3,6),(10463,3,7),(10399,3,8),(10410,3,9),(10447,3,10),(10458,3,11),(10438,3,12),(0xd6031,3,49),(0x266980,3,55),(5315,4,4),(10452,4,5),(10445,4,6),(10658,4,7),(10396,4,8),(10418,4,9),(10542,4,10),(10617,4,11),(10307,4,12),(0x5657c,4,25),(0x4cab4d,4,34),(0x15df8e,4,45),(0x1fb889,4,48),(5220,5,5),(10407,5,6),(10354,5,7),(10454,5,8),(10423,5,9),(10368,5,10),(10280,5,11),(10481,5,12),(5197,6,6),(10348,6,7),(10434,6,8),(10442,6,9),(10366,6,10),(10319,6,11),(10467,6,12),(5012,7,7),(10433,7,8),(10384,7,9),(10334,7,10),(10441,7,11),(10835,7,12),(5227,8,8),(10470,8,9),(10381,8,10),(10207,8,11),(10393,8,12),(5243,9,9),(10382,9,10),(10225,9,11),(10448,9,12),(5192,10,10),(10451,10,11),(10471,10,12),(0x68520f,10,35),(5524,11,11),(10334,11,12),(4943,12,12),(0xaaa6c,15,36),(33285,15,50),(10502,17,43),(9492,18,43),(69226,18,56),(0x1679b3,24,34),(0x9ee83,24,36),(183,24,43),(0xd0c7e,24,56),(88865,25,34),(0x2138e,26,34),(0x691f0,26,36),(0x78570,26,49),(0x4aa6f,27,36),(0x6a776,28,36),(12402,29,29),(63397,29,35),(0x3ddcd,29,36),(51333,29,50),(0x335c6,31,56),(0xf9d0f,32,36),(14444,32,56),(0xa7fc1,33,36),(0x5c623,33,56),(0x18c4f,34,35),(0x3e3d6,34,36),(0xb2910,34,40),(0x1e1dd0,34,46),(0xbcaf6,34,49),(0x18aabf,34,50),(0x24683,35,35),(0x6882a,35,40),(0x1c4d7,35,43),(0x127692,35,48),(0x1480c2,36,40),(0x2339a6,36,49),(0x42c4a,36,55),(9451,37,43),(57,39,43),(0x1bb2d6,40,45),(0x7aca4,40,48),(1009,42,43),(20121,43,50),(29714,43,51),(45196,43,52),(23581,43,53),(29450,43,54),(99897,46,56),(0xebdba,48,49),(1668,49,49),(0x235510,49,51),(0xbe893,49,55),(0xd50cf,50,52),(0x3485c,50,53),(0x87be7,50,54),(0xbe454,50,56),(0x58f53,51,51),(0xc799e,51,55),(0xd8aa8,52,52),(0x72c76,52,56),(0x6128d,53,53),(0xc2c29,55,55),(0xd3be9,55,56),(0xc5981,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(797,![1,19,-13,13,40,-9,-9,19,-11,-12,17,-15,-12]),(78363,![2,-2,2,0,-1,0,0,3,0,0,1,0,-4]),(261,![22,-21,25,-1,-13,3,4,35,-3,3,6,-4,-40]),(1654,![14,10,-13,-3,-12,7,6,-1,12,11,-3,-40,1]),(59237,![1,0,1,1,-2,1,2,0,-2,-4,3,-1,3])]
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
theorem conclusion : AffineWireTree.Solves t3459 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3459

namespace W113Vega13.C04.N3461
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3461
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3461.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x9904b31ac432a9a2f308,0x1011010000211,[.raw 2 0x1d77ff5 11 0x131021932012b01261907]⟩,⟨2,0xbccb2b24bd7ef426e93c,0x1012010000111,[.raw 2 0x1df7fd5 10 0x131020134012d012806]⟩,⟨2,0xfdd017a1918953c5a24c,0x1011010000112,[.raw 2 0x1d77fd7 6 0x13102013202]⟩,⟨2,0x10e19a698093f89d55c94,0x1011010200110,[.raw 2 0x1d77fd7 35 0x2ac3601963502ac3102ac2d132b0729072602ac2302ac220182163c0f068717013202]⟩,⟨2,0xbdd36dcbdd18aca39900,0x1001010121001,[.raw 2 0x1f7777d 24 0x13802019636019633072b0129012646213c1d3c0f02c511]⟩,⟨2,0x28a2726a02f65019d91c,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402012c02]⟩,⟨2,0x7f2b7ea92ceeff6c02f8,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013402]⟩,⟨2,0x9a20e94656b67cafbb20,0x1011012000011,[.raw 2 0x1d77ff5 11 0x130021932012b01261907]⟩,⟨2,0x28a5c0788c06b0439f28,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013402]⟩,⟨2,0x1481625ffa3f71e9ecd0,0x1211010000110,[.raw 2 0x1d77fd7 10 0x1340131012d06013202]⟩,⟨2,0x132b418ee60a20bc17e18,0x1000120111100,[.raw 2 0x1fdf55f 21 0x143814371433012b5024101802170a0f4111012c02]⟩,⟨2,0xf66f5df7e6c3cd9893f4,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13602012e020304]⟩,⟨2,0x7892ee1e792690b7d9d0,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x22b919dfaee9fa915da8,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0xa6fbd98d8ab6ead5524c,0x1110010200110,[.raw 2 0x15f7fd7 12 0x13401330130022208012802]⟩,⟨2,0xe6b00ed02d396049fb28,0x1010110201100,[.raw 2 0x1dd7f5f 37 0x1350202c53819364b34643301e13201962d102b062a03c22301961d14192812141103c21b]⟩,⟨2,0x6b0c0ece8b79b691b850,0x1100100111200,[.raw 2 0x17df57f 10 0x1340201330131012806]⟩,⟨2,0xbd80f9de155ae6eea30,0x100102111100,[.raw 2 0x37df55f 11 0x1932012b01261907013002]⟩,⟨2,0x156e000601554bb12da0,0x1001101210000,[.raw 2 0x1f5ddff 10 0x13602012e0222020306]⟩,⟨2,0x15ac140faa0e6ef994a4c,0x101001210011,[.raw 2 0x377ddf5 37 0x2c53819364b34643301e13201962d102b062a03c22301961d14192812141103c21b013502]⟩,⟨2,0x41f9ab0cc44beb33330,0x1001102110001,[.raw 2 0x1f5f5fd 12 0x13601320131060133020304]⟩,⟨2,0x56314f2b2a65a5e5d0bc,0x110121000110,[.raw 2 0x35ddfd7 25 0x1963301962d0b2b05290b2604d824321f3c1b04bf11013802]⟩,⟨2,0x38c7043f67a2df04e34,0x1001101210001,[.raw 2 0x1f5ddfd 14 0x136013201310601330222020306]⟩,⟨2,0x48ffaa7fad182344754,0x110101020110,[.raw 2 0x35ddfd7 24 0x19636019633072b0129012646213c1d3c0f02c511013802]⟩,⟨2,0x6a4561ff17a1d2e7fbd4,0x110101200110,[.raw 2 0x35ddfd7 25 0x1935192d032b022a0127642464231420141d0a126415013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3461.length) := [(0x7d632dc6434e1ccbc398,3,13),(0x174f4b68864973a112440,13,13),(0x1b9adc2429e6e1969030,13,16),(0x470ffbccf8124a0983fe,13,43),(0xfde70debb06b73e75d4c,13,52),(0x1d4169c8a8bdfdd2f3440,13,56),(0x2d7cd09f18e4d5a45cf8,14,43),(0x682c2cf2b4220ca684fd4,14,45),(0x1f7f8548fc6483fe7227c,14,51),(0x29fd185dae93bf8de598,15,33),(0x36eb69e7d37fa7a76ad4,16,43),(0x2311f4ab2351a25416694,16,51),(0x8b5e0a708c6dab81f6a,17,43),(0x63cc34b7c42ba52bc2df8,18,18),(0x1c011784b42e880c93668,18,25),(0x48529feaa0a3c040023e,18,43),(0x3864b8efeb647ec40c700,18,45),(0x21e1102972a7142e858c,18,50),(0x8021dea436caec9aa2eec,18,51),(0x5446c5dc7edae7b9956e,19,43),(0x5b45671bcd0585b94e7c,20,53),(0x45c279470e9c411a8ce,21,43),(0x142ea3446192ca7dfc5c4,21,49),(0x55c0db204f0787e2c33e8,22,36),(0xe715a8a62be04238820,22,43),(0x157150328e1a2a7b40a7c,22,49),(0x2221aa573457ac913c49c,24,53),(0xbb43209da63396092af4,24,55),(0x256ccb8ed305562b3980,25,29),(0xc777ac48deb7949d4018,25,55),(0x18688c8d2bf7342244278,26,36),(0x4f3b9b3e57a6a37f75c44,26,56),(0x215620a099c1ebbc1a298,27,49),(0x23ec5f212c4fbb3fdac8,28,29),(0xb332d35034b9bdb891550,28,36),(0x2cbb675929a4051509110,28,45),(0x21ae49650c833803e0800,29,30),(0xa4bbf6db5a10019ce3e0,29,32),(0x5b787fee105f74f195520,29,50),(0x43fe3ceac0422880d84e,32,43),(0x6e860ba6fcc831507ac18,32,45),(0x9b0212f5a69b6e2e5e324,32,53),(0x9d0892ae3b80f2462158,33,33),(0xde45ff66dedbb0e13d40,33,36),(0x227624cab25b1303e136,33,43),(0x489cc019c1beb3dc57038,33,51),(0x23518086ca1d28da32fbc,33,56),(0x117bd25ef91faf9042d08,34,38),(0x63b2e0c7a71c0f06e230,34,41),(0x1f5abdc919a1c5f1d6b50,36,38),(0x16b71e84cd3e904df8ebc,36,39),(0x22d59f545342dcafa948,36,41),(0x782160b011698a68dc60,36,42),(0x55f48de89f4445f598dc,38,45),(0xb3d1b8a5a4483cdf3a2e,38,55),(0x110221a948a16c9b7e29,39,43),(0x10e4fe0341d5cea502508,39,45),(0x3d2024a2095d1b6b8866,39,55),(0x1970835376b006408b664,39,56),(0x10ef7b374d30a87d0d2,41,43),(0x6820cf166ac03eebb0e,41,55),(0x66b15832bdcc3450400e,41,56),(0x381e65e0f085228da146,42,45),(0x17d3c70d2133de90da4c,42,49),(0x52d12e2271d1378dcda1,43,54),(0xa1a3185d6434a396337ec,52,52),(0x3884995bc212633a6dd84,54,54)]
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
theorem conclusion : AffineWireTree.Solves t3461 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3461

namespace W113Vega13.C04.N3463
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3463
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3463.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x10264ce7b414899e230f4,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013402]⟩,⟨2,0x12cd502dc90b4df74c9ce,0x1110010002110,[.raw 2 0x15f7fd7 10 0x1390134012d06012802]⟩,⟨2,0x187cedce94641f40b7e4a,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0xae2dd6554a4d67e7febc,0x1010010001121,[.raw 2 0x1df7f5d 31 0x139020f3637347d32372f01b42d0b2b06291e22061d261c2c18161301eb19]⟩,⟨2,0xb8b98e97491b1aff46ac,0x111012000011,[.raw 2 0x3577ff5 15 0x12c02193919361932012b0126190b]⟩,⟨2,0xb64c0a243e3a41ada7ec,0x2110010001110,[.raw 2 0x35f7f57 14 0x1390134012d0601360132013106]⟩,⟨2,0x1e18a1e8ab6ff1df3cc00,0x1012010000111,[.raw 2 0x1df7fd5 10 0x131020134012d012806]⟩,⟨2,0x19e9049470c09bb12cb90,0x1011010200110,[.raw 2 0x1d77fd7 35 0x2ac3601963502ac3102ac2d132b0729072602ac2302ac220182163c0f068717013202]⟩,⟨2,0xc3007460b969de6937ce,0x110011000210,[.raw 2 0x35f5ff7 10 0x1330201340131012806]⟩,⟨2,0xd41a1ca2f16c522e9948,0x2100100111100,[.raw 2 0x37df55f 6 0x13402013002]⟩,⟨2,0xf0388201d4ed6826d64e,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402012c02]⟩,⟨2,0x6a17fc592e93c8e7d76a,0x1000100111121,[.raw 2 0x1fdf55d 15 0x19391934012b01291928190b012d02]⟩,⟨2,0x404f2932a01d8fb155ca,0x1002100111101,[.raw 2 0x1fdf55d 10 0x1340131012806012d02]⟩,⟨2,0x1884e003d51873bdc997e,0x110101000120,[.raw 2 0x35ddfdf 31 0x13802783919371e343c32052f5a2d012b7822181d041a181922180c125f1b]⟩,⟨2,0x160d6ae8b17ad72eb678,0x1000100111120,[.raw 2 0x1fdf55f 31 0xf390a340532142f052d012b0f241422031d02190118020f0504191b012c02]⟩,⟨2,0x5e83b4a4af577ed72b46,0x110102000110,[.raw 2 0x35dffd7 23 0x1380205390f37053305320a2c021904180217020f1413]⟩,⟨2,0x2a5489cb9cf8ea7b3050,0x101101011021,[.raw 2 0x375dd7d 41 0x1963901a03201a02d072b061f481d041a4218021746120210040d280301b91b013901360133022208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3463.length) := [(0x5c7aec0c89a71c4a7ab4,4,41),(0x17cbcb00888495619641c,13,13),(0x10778416e3fe59d2e6128,13,25),(0x1ce52364c1f489f1b634,13,43),(0x20babd2aa2c5030c469c,14,43),(0x166e73a2ac4e4914711ea,14,45),(0x39b5e0e796b4c4d2e3400,15,32),(0x11b1310f37e06663c9b0,15,33),(0x90ea28de7c5625af9048,15,43),(0x6f2683f320d4c8b159e12,15,57),(0x736fb84d5e9786df8a00,16,43),(0x5bb19186e35b52473c688,17,45),(0x2ba97f3077d23056f97f4,17,54),(0xb5c488e64b3ef25a314,18,18),(0x1412016e91596fdf1fac46,18,52),(0x3b52d1b1394ffc9f31a5c,18,54),(0x1b355c3fa60f6709a2c30,19,45),(0x117ecf371354293de01c8,20,24),(0x41544f08a97930823f5e4,20,46),(0x28b411510a32e24c0168,21,24),(0x686a70ecc647b5e0724,21,53),(0x17017cb4364b3a7ae291c,21,57),(0x107b74c786bff02d4bbdc,22,51),(0x408d592135be155bfe4,23,24),(0x22928ac703228e1e70ac,23,53),(0x15986672f988374b6ec54,24,24),(0xc7306fcde139cd6f5e78,24,27),(0x1389f25da3d55e0796304,24,28),(0x330d64c5331d94288bac,24,29),(0xfc4600e112ad902ba3a,24,38),(0x605e6af260b7eff4497e,24,41),(0x85425ddc2a059fbe3e0,25,25),(0x443745ebf6a4db44b2d0,25,32),(0x1539e6a6eb348b381211e,25,47),(0x3f612e59e223e9b9c6eea,25,54),(0x2557b132cb228b339fc4c,25,55),(0x77f47bc291876b8103bc8,26,34),(0x34df99fde252a1766e5b6,26,45),(0xa24995f3359bdf60218fa,26,57),(0x37c439c21cf9634c74cf8,27,34),(0x1cffe564c6b3666107988,27,45),(0x2abaea77e1a4b9b3a0952,28,51),(0x64fe3b2411921101474,29,29),(0x1a06a8317ee63b16911e4,29,30),(0x19a3bc93b503cd6176d00,29,31),(0x4e7649433ab2b103e44a,29,41),(0xeae443b553cc465ed98e,29,45),(0xebd7d290718135e76040,30,34),(0x4d6fcfaedd836af3622c8,30,57),(0x122932e07fe053084f0a6,31,49),(0x43b08a39b77f7ecdfcf4,32,32),(0xa638009a05679e8f33c,32,41),(0x15bf8d4260db91e4f6a34,33,57),(0x26cc4116dbb54f50d6bf2,34,38),(0x292c0c12ca608fda4bc4a,34,41),(0x201fcb0261a54ff10b86,34,42),(0x75497ee13ac1f7c19aea,35,43),(0x33018b2db92faf71c4972,36,38),(0x149053875d49d98cbf4aa,36,42),(0x145e0b336f56f4d8283cc,38,45),(0x10473054974ce45d51ad9,38,57),(0xf8e188217b8bbf9a4,39,43),(0xbf3d63dc42dcad4e644d,39,55),(0x75a8df80cc3778d6937c,40,41),(0x468e44c5b7ca81a7d752,41,50),(0xb5ebe10404060df55b6a,41,51),(0x152a950f1c862e2b80a27,41,57),(0x174d9c9cf919774199f2,42,45),(0x5aac87a8e6ec7e0e2d72,42,51),(0x52e0570c25da96bec2b,43,43),(0x4cb9c916e1fa206e9c17,43,45),(0x967f28ad9879b9629c17,43,49),(0xd3fbd85b58c5e748d938,43,52),(0xb4371f356584e75082b6,43,54),(0x7622bd7d7cc4a065473e,43,56)]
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
theorem conclusion : AffineWireTree.Solves t3463 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3463

namespace W113Vega13.C04.N3466
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3466
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3466.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x416173b993027d6300b40,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402012c02]⟩,⟨2,0xca3d42a36ebe0b9cf060,0x2100100111100,[.raw 2 0x37df55f 6 0x13402013002]⟩,⟨2,0x3080203a9f8c5a3548ca8,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013402]⟩,⟨2,0x7fc4c662b707285a8f58,0x112011000010,[.raw 2 0x35f5ff7 10 0x12d0201340131012806]⟩,⟨2,0x8e045acf255eb6c363a0,0x1000100111120,[.raw 2 0x1fdf55f 32 0x233a23372334192f0a2d032b018c244622061d0619020f28041e03551b012c02]⟩,⟨2,0x34c658ec04b3de12731c0,0x1100100111200,[.raw 2 0x17df57f 10 0x1340201330131012806]⟩,⟨2,0x78f025d30de792d110228,0x10110201100,[.raw 2 0x3dd7f5f 27 0x13b02072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x1765c49886ee9b7565990,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013402]⟩,⟨2,0x21620b8cff691b3ca1de8,0x1012010000111,[.raw 2 0x1df7fd5 8 0x131020139020304]⟩,⟨2,0x9ff9d80ce2cb453f1430,0x1012010001111,[.raw 2 0x1df7f55 8 0x131020304013902]⟩,⟨2,0x5751142370afd8a9cf80,0x1011010000211,[.raw 2 0x1d77ff5 11 0x131021932012b01261907]⟩,⟨2,0x14a45fc49cee2001dce18,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1330222020c06012802]⟩,⟨2,0x1214bbfd4dd6438db1218,0x1011010002110,[.raw 2 0x1d77fd7 6 0x13a02013202]⟩,⟨2,0x2f6abef6a93e58063e9f0,0x1002100111101,[.raw 2 0x1fdf55d 10 0x1340131012806012d02]⟩,⟨2,0x12af5cf2fb15b25535280,0x1110210000110,[.raw 2 0x15f7fd7 12 0x1340131012d022408012802]⟩,⟨2,0x2096aa8cfdac52a2d1118,0x110102000110,[.raw 2 0x35dffd7 8 0x138020137020704]⟩,⟨2,0x3c82b3253f7cbf319ec48,0x1101001210011,[.raw 2 0x177ddf5 27 0x72b02de230420021e041a02164c134812020e4a0d02ed15013b02]⟩,⟨2,0x2c2ae0928f2e9ccfc1c70,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x167e17a0aa6d86b4b9bf0,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x623f2c1d371e73125800,0x2110110000110,[.raw 2 0x35d7fd7 12 0x1340131012d022408013702]⟩,⟨2,0xaaa3e9865d93edfe7700,0x1102111001,[.raw 2 0x3f5f57d 8 0x128020133020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3466.length) := [(0x48d4948cd3d4ab17dedb0,3,26),(0x8217268db9d6a44394168,13,13),(0x1d2744809e225b69530780,13,34),(0x522d12856bba92da5a50,13,43),(0x1f6b6c32301b2c8b69c720,13,50),(0x4d5a28bf4f4e214e39f98,13,58),(0x77d18243d060bab13640,14,43),(0x13187297348a3d1d46dc20,15,34),(0x1d730ec8592afcf092c4c0,15,36),(0xf5ad16a595e8998249472,15,50),(0x2258d8b6140744f598ef68,15,58),(0xb554229b94072718e360,16,43),(0x802cbab083a00ef6e89b8,16,50),(0xc3a562c04416ccb22bc8,16,52),(0x13d64a19c42139514df5b8,16,55),(0x1f6f77cd282a3626a6e0,17,43),(0x9044090c430e33f4ee8,18,18),(0x6eeceb944021ccc7ceaa0,18,24),(0x86b6006b101c38efc3210,18,29),(0x1b19c8e0d371ffa03ae62,18,43),(0x971e3a2bcf41957cdf460,18,45),(0x2129458d639102ff618dca,18,50),(0xcd7839f9f552938885740,18,55),(0xf9f41aa02d549940c828,19,43),(0x5de46edfe074ee991ffb8,21,58),(0xe9a1fbf58d7d4f6c3b990,22,36),(0x7efd8da595efbdf8dbf38,22,58),(0x15c71e7e864982ef3e5fb0,23,34),(0x15b61d51eee37e218c1c28,23,55),(0x26eca25dc96559ab9fcd0,23,58),(0x24f4ceeab16d1b341e1ef0,24,34),(0x87c82a546dd0af4a3cc60,24,45),(0x10273ffffaf5de455704a0,24,48),(0x624c112debc579a53bc00,25,34),(0x749ba5cd562944b8a7f08,25,58),(0x17cdf5d29c548ada270980,26,36),(0x9a68d80e4ed30a708a58,26,43),(0x72e9163eb223eee594948,26,45),(0x3912031d78dd7476a4d10,26,50),(0x46569332af9ddf5cd0c0,28,43),(0x339a734bc4eba9bda2d60,29,31),(0x13f988308d0d93aa0b9430,29,36),(0x34f6d5f2cb8fe31890628,29,40),(0xaef25667a724380c3a498,29,45),(0x5d4357b1fb99ccd39bb10,29,50),(0x1543786acaf4e990ca6ac8,29,59),(0x20e928b780a2a49298d2,30,43),(0x3bbfe4e5807a4f57fb448,31,44),(0xbd6a467230527a52cb40,31,45),(0x9bdffb45a1c4b9fc5e428,31,49),(0xcbe50a391a17ac13b208,31,58),(0x26405f34873338a6d32aa0,32,36),(0x1d3e3ef1045f49b29160,32,43),(0xb2cded34044914e0db288,32,59),(0xc699cef6b5f98161a53a8,33,58),(0xe0bd0755a95067901710,36,41),(0x21ef1236c3feb4a9d654,38,58),(0xeddd5ebfc9c012f355f,39,43),(0x37dc2df22a4cd3f8ac68,39,55),(0x41864da74de82f2eca,43,43),(0x14c3dfee349c9e6a428e40,44,44),(0xdec416c2b4b7ffb7868a8,45,45),(0xa8ba0ad67e06f5a4c96b8,46,46),(0x10c2b278af9f7ca4a87488,47,55),(0x1061c6abb52f75ce35bb20,48,55),(0x84b9f895b8ab36cb1704c,49,49),(0x1392afa5d32a45484673e7,50,52),(0x1383a6377a054c8629e624,52,52),(0xdb7b2abe54176ab82480,54,55),(0x26c8b79c647762033bfb8a,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3466 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3466

namespace W113Vega13.C04.N3467
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3467
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3467.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,89526,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013402]⟩,⟨2,0x27261,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402012c02]⟩,⟨2,63734,0x1000100111120,[.raw 2 0x1fdf55f 32 0x233a23372334192f0a2d032b018c244622061d0619020f28041e03551b012c02]⟩,⟨2,0x1dd1e,0x110102000110,[.raw 2 0x35dffd7 8 0x138020137020704]⟩,⟨2,21652,0x1011010000211,[.raw 2 0x1d77ff5 11 0x131021932012b01261907]⟩,⟨2,64883,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x1b27d,0x1012010000111,[.raw 2 0x1df7fd5 8 0x131020139020304]⟩,⟨2,23575,0x1010010201110,[.raw 2 0x1df7f57 12 0x13a02240223060139020004]⟩,⟨2,13688,0x1112010000110,[.raw 2 0x15f7fd7 10 0x1340131012d06012802]⟩,⟨2,30642,0x1002100111101,[.raw 2 0x1fdf55d 10 0x1340131012806012d02]⟩,⟨2,61682,0x2010110101100,[.raw 2 0x3dd775f 6 0x13502013b02]⟩,⟨2,0x30f70,0x2101001010011,[.raw 2 0x377ddf5 6 0x13b02013502]⟩,⟨2,15038,0x1001102111001,[.raw 2 0x1f5f57d 23 0x193705361935012b02210a1d0c1702160c123c13013302]⟩,⟨2,18941,0x101101210001,[.raw 2 0x375ddfd 12 0x139020004013a0224022306]⟩,⟨2,2353,0x1001102110001,[.raw 2 0x1f5f5fd 10 0x1360200040133020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3467.length) := [(2395,0,0),(4886,0,1),(4430,0,2),(4646,0,3),(4571,0,4),(4497,0,5),(4485,0,6),(4653,0,7),(4470,0,8),(4740,0,9),(4524,0,10),(4818,0,11),(4302,0,12),(0x13b529,0,34),(0x4a460f,0,36),(0x1176f6,0,40),(0x31e17c,0,51),(1988,1,1),(5550,1,2),(4508,1,3),(4417,1,4),(4658,1,5),(4492,1,6),(4545,1,7),(5177,1,8),(3477,1,9),(5088,1,10),(4328,1,11),(5364,1,12),(1868,2,2),(4470,2,3),(4273,2,4),(4683,2,5),(4547,2,6),(4843,2,7),(4233,2,8),(5687,2,9),(4184,2,10),(5048,2,11),(3622,2,12),(2298,3,3),(4643,3,4),(4529,3,5),(4645,3,6),(4615,3,7),(4535,3,8),(4661,3,9),(4610,3,10),(4616,3,11),(4570,3,12),(0x6713e6,3,36),(0x2adc46,3,55),(2354,4,4),(4636,4,5),(4670,4,6),(4616,4,7),(4560,4,8),(4764,4,9),(4597,4,10),(4563,4,11),(4551,4,12),(0xe5fe5,4,44),(0xdcf67,4,49),(2266,5,5),(4596,5,6),(4503,5,7),(4473,5,8),(4577,5,9),(4483,5,10),(4553,5,11),(4626,5,12),(2292,6,6),(4575,6,7),(4538,6,8),(4598,6,9),(4555,6,10),(4545,6,11),(4696,6,12),(2246,7,7),(4611,7,8),(4353,7,9),(4611,7,10),(4523,7,11),(4651,7,12),(0x132480,7,58),(2117,8,8),(5139,8,9),(4240,8,10),(4866,8,11),(4154,8,12),(1622,9,9),(5110,9,10),(4060,9,11),(5740,9,12),(2112,10,10),(5056,10,11),(4198,10,12),(0x52289,10,58),(2031,11,11),(4638,11,12),(1726,12,12),(29231,12,43),(1927,14,43),(0xd5745,15,34),(0x8951a,15,36),(0x33478,15,50),(13768,16,43),(0x4677b,16,55),(35054,18,43),(47832,18,50),(0x83ef1,18,55),(6729,22,43),(0x1f7fe,23,58),(0x11ab5e,24,34),(0x198f5f,24,36),(0x2b3ca,24,45),(0x7d496,24,55),(0x1f62b,24,56),(39749,24,58),(33656,25,58),(0x50312,26,45),(0x4e68f,26,55),(0x3ae43,26,58),(0x51c3d,29,50),(0x35d1a,29,51),(0x200a3,29,53),(18487,29,55),(0x9e3d7,32,36),(0x45664,32,50),(0x7e636,32,58),(2121,33,34),(0x75c5a,33,53),(0x6f74bb,34,36),(25863,34,43),(0x373f6,34,46),(0x2a3ef,34,49),(0x26902d,34,53),(0x408285,34,55),(61511,35,43),(0x121061,36,46),(0x83a71,36,52),(0x2c4dfc,36,55),(0x77a79,40,49),(12587,41,50),(1115,42,43),(929,43,43),(37879,43,45),(58927,43,52),(24542,43,53),(56854,43,56),(0x4bc84,45,45),(0xd4d71,45,50),(0x76261,47,50),(57444,47,55),(0x6c2cb,49,49),(0xa2228,49,58),(0x897ca,50,57),(0x177c8e,50,59),(0x76a6b,51,59),(19694,52,55),(94297,53,58),(0x115042,55,59),(0x26809,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(74835,![0,0,1,0,2,0,0,-1,-4,-4,2,4,4]),(2141,![40,32,3,0,-12,-14,-14,10,-2,-2,8,27,-28]),(1254,![4,-2,-4,0,-5,6,6,0,14,2,20,-40,-30]),(211,![5,-30,34,0,3,0,0,-6,16,-40,16,-16,34])]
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
theorem conclusion : AffineWireTree.Solves t3467 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3467

namespace W113Vega13.C04.N3469
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3469
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3469.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1494b5975ad4e8b21ce4c,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013402]⟩,⟨2,0x29087511887f23ba35172,0x1210010001111,[.raw 2 0x1df7f55 6 0x13b02013902]⟩,⟨2,0x1859248bbb80e03b00928,0x2110010001111,[.raw 2 0x35f7f55 6 0x13b02013602]⟩,⟨2,0x2fbbbe8fc1cc1b1f7204a,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402012c02]⟩,⟨2,0x3bb7c50ee0a1b97c4da6,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x1cc71aaf4dfddcd001bc0,0x110102000110,[.raw 2 0x35dffd7 8 0x138020137020704]⟩,⟨2,0x1afc8e62653e635314fc,0x1011010000211,[.raw 2 0x1d77ff5 11 0x131021932012b01261907]⟩,⟨2,0xb89d558a080f15bb3ff2,0x1012010000111,[.raw 2 0x1df7fd5 8 0x131020139020304]⟩,⟨2,0x63ea254644266cb34724,0x1011010000112,[.raw 2 0x1d77fd7 6 0x13102013202]⟩,⟨2,0x16e9c055b6ef6baeae5c,0x1011010201110,[.raw 2 0x1d77f57 28 0x2933702932d0b2b01270a200a1a781678146e0f0a0d04d815013a02]⟩,⟨2,0x1d2fc3cd0b8af8662f6c,0x1001000111121,[.raw 2 0x1f7f55d 23 0x14370f34012b081d081a08160212020f2811012d022404]⟩,⟨2,0x17c6350a22764d2d82476,0x101001210011,[.raw 2 0x377ddf5 25 0x2d3a2d2d022b50230e1d041c121a02131012020d5a15013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3469.length) := [(0x28d56898f21e069e72d44,3,14),(0x2fdf29fd5f4732cb35f86,3,38),(0x68605089677a134009c2c,4,10),(0x24045ded98362543f8264,4,22),(0x8c32471377fee01add290,4,25),(0x29f13412dccfc69b0fbfc,4,53),(0x674fc66fb717d2017ea10,10,33),(0x127b1884b0d6409412d0,13,43),(0x4fa8842152dacf95af2a0,13,55),(0xad6d7585455942c057bc2,13,59),(0x7b5a1a1d829c34c69aac,14,43),(0x76714cb9312b670885b6,14,45),(0x892aba79181813e85a50,14,59),(0x1973c4e06651272ff4692,15,53),(0x7e79c92a6d84eb1e072a,16,55),(0x76024717ff52921ef6c3c,16,58),(0x3ccd7701663d958c87da,17,43),(0x622c3d0dff8817b541072,18,55),(0x23708adcc6e5634aa4858,18,58),(0xef936615d06c31751828,18,59),(0x2f83d5d18fb132f9d7416,19,55),(0x4019c9657f3e682ff1d0,22,24),(0x115fd703525833b4a2688,23,55),(0x3e493f33524ded0e6611c,24,29),(0x2d3fd99b2c905a9231a5c,24,40),(0x669163378c57c32b0807e,24,45),(0x833013d699a52a821dac2,24,48),(0x4af6eee11268ee1080292,24,53),(0x138946071035a54cd54c8,25,36),(0x2180604e7b77f72188c28,25,49),(0x3ff0e1d3f9fb5b96a9ed4,25,55),(0xd621f500ed8dea88dc3e8,26,34),(0x139e8ddef87ace7ff68864,26,36),(0xde83e2d57deb04aa732c,26,40),(0x5efa1491e1a9105322b6c,26,45),(0x4937fbc79978e105b7704,26,49),(0x62a637d76c270baf67b68,28,45),(0x1afbe241b1106962f98cc,29,29),(0x461ddead5d4bc54dbb480,29,40),(0x430f0c964cef1d417af0,29,43),(0x72ba185f3f987bb8285d6,29,44),(0x7281290bcb8be27a3a994,29,46),(0xa746c4c3b34dbb382f0b0,29,58),(0x34c54ddd22da7c54a529c,31,49),(0xea3cedb496bf344b9980,32,32),(0x8696d5e9db895a7846450,32,34),(0x5ba54efae739101ee8550,32,36),(0x36e3850b9ff6e26e70f7a,32,53),(0x52202bb9b7fc00a014800,33,34),(0x62329b3332a5e21cce92a,33,45),(0x28a5e15af2f10aa9bee36,33,59),(0x550b2d43ebf81706cba5c,34,46),(0x13e88a09fccbef6559f5b2,34,49),(0xa3f7d154dcfbd1f5e9f4,35,43),(0x15f2158c569fb5de3eaa42,36,46),(0x13ba7cd4e0ecaa69ed0fb6,36,49),(0x6bcd70b22f6332ae2fb64,36,55),(0x17552f69affd71fe4f4,38,43),(0x7d8b2d746fb0f5c0b7d,39,43),(0x836b9d626ef943fc0fe,39,58),(0x1c593024a77580785304,39,59),(0x7b747c9463924d84e957,40,40),(0x517342f18445720959a7c,40,45),(0x194f46141d0538c0309,43,43),(0x46631a5c9d4869fcc38e,43,45),(0xcba9727886ac46fedb6e,43,52),(0x760ce13e677d6ff5ed70,43,54),(0x66ba3d58637275a93c7c,43,55),(0xa26864bfe7209641426f8,44,45),(0xa8f229341019fa9eeecd0,45,46),(0xe6a4acd170d43c3a899ca,45,49),(0x1d5a5a2b383ac9d8d01c1,45,55),(0x3f12d049c89d775f10871,47,58),(0x606947793b8033c6a2a54,48,51),(0x334f6e91f2b61cb6aced7,48,58),(0xf8cd6a808eb197a6fc730,49,53),(0xd0f20ac45b3cfbcf9b0,51,59),(0xad37c8feeec4a6a8b3d5d,52,52),(0x3d2511e5f187603ec5636,52,55),(0x1098344c6a0661fbc679,59,59)]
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
theorem conclusion : AffineWireTree.Solves t3469 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3469

namespace W113Vega13.C04.N3471
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3471
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3471.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x2fbed68d90225d5dfe50,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402012c02]⟩,⟨2,0xa0c03b35e0da8380d2a0,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13c020404012c02]⟩,⟨2,0x114b877b4d725a6b35400,0x1001010200110,[.raw 2 0x1f77fd7 36 0x783c23390f3714362d3401823101822d062b50236e221a190c18141201d71b0132020a04]⟩,⟨2,0x139733c26147b055b280,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1330222020c06012802]⟩,⟨2,0x27e6f5dd163ac9c2d90d0,0x1000210101100,[.raw 2 0x1ff775f 24 0x13c020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x3843b51f0ec6961e2290,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013402]⟩,⟨2,0x48a6d2e8e203f8af7240,0x1001010201110,[.raw 2 0x1f77f57 31 0xf3c0a37142d012b0a22021a0418041604120210020d0a031e19013a020a04]⟩,⟨2,0x1d7ba8b7484914777ce0,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013402]⟩,⟨2,0xa2dd9ff841c20fd34650,0x111021000011,[.raw 2 0x357dff5 8 0x12c02013c020404]⟩,⟨2,0x1818053c867e06c87bd0,0x111012000011,[.raw 2 0x3577ff5 36 0x12c0208cc3c04bf3704bf36162b0127012601fa2101d2201419140f0a0e01c80d08fe19]⟩,⟨2,0x13e74e7efb697dcd3700,0x1010010201111,[.raw 2 0x1df7f55 12 0x13102240223020308013902]⟩,⟨2,0x97a694a73f988c4861e0,0x1011010001211,[.raw 2 0x1d77f75 13 0x131020304193a012b01261907]⟩,⟨2,0x4b9bfd7ea006ab4df430,0x111021010011,[.raw 2 0x357ddf5 8 0x12c020404013c02]⟩,⟨2,0xdd8891e195f9f756f5c0,0x111201010011,[.raw 2 0x357ddf5 24 0x329012702261e21661d0a1b141a0a160a12029813013c02]⟩,⟨2,0x3c3776d1878ed0dac5d0,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013602]⟩,⟨2,0x4c3301a9d0b2ed2bc0,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13c02482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117]⟩,⟨2,0x953411b8cb5a437ef660,0x100102110100,[.raw 2 0x37df5df 13 0x193a012b012619070130020304]⟩,⟨2,0x3858fe014a1a8535e330,0x100102111100,[.raw 2 0x37df55f 11 0x1932012b01261907013002]⟩,⟨2,0x9b6b07b7ea2c0e95b10,0x110012001110,[.raw 2 0x35f7f57 29 0x1330203043c3a1937413619353c31012b02210a1d0c1702160c127817]⟩,⟨2,0x2deadd4a5634768fe210,0x1000210100101,[.raw 2 0x1ff77dd 30 0x13c013a01310605343c2f412d022b04212e1d021a0214160f01dc037815]⟩,⟨2,0x36536fdf5cdc7ab8e5c0,0x1000120111101,[.raw 2 0x1fdf55d 12 0x13c01320131020408012d02]⟩,⟨2,0x479843445a18f558ad70,0x1101211000,[.raw 2 0x3f5dd7f 12 0x13b020304012e0222020c06]⟩,⟨2,0x45fddcbc274b7679a390,0x1011010201011,[.raw 2 0x1d77f75 15 0x1300222020306193a012b01261907]⟩,⟨2,0x6200dbe304c3c2d1d830,0x1101211001,[.raw 2 0x3f5dd7d 10 0x1280201330222020c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3471.length) := [(0x519ecd056a8c07da41f0,0,41),(0x4657d247ad6890d5b70,3,41),(0xa00c8cba355dc0f6d6e0,13,14),(0xf3e783b86846daeb3380,13,18),(0x1e82f6ca0741f741c94d0,13,45),(0x8763902445fe8bdcdab0,13,52),(0xf4044776f505ca609510,14,51),(0x120f234f9c1e47c2bc400,15,15),(0x2941436e4bacc2029960,15,32),(0x2d1c1cc4d238a729ff0e,15,43),(0x18ab78bc0956400ffeea0,15,60),(0xdb717314197edd020a90,16,46),(0x2b72ac5765b55e4dd3f0,16,51),(0x51d45619b9715447b48,17,43),(0x1df689bd140c44efdb880,17,55),(0x24124cb2810c4ed658f6,19,43),(0x892c1670b03cd0387210,20,60),(0x76c6271c2788e684d340,21,49),(0x52f1a19d6a9c1d974c60,22,26),(0xbaacd30f23f7e60bbac0,22,31),(0xabb216a071c9e855cec0,22,46),(0xe2d844413f5efd59fa60,24,25),(0x10502435aaeac0049d30,24,43),(0x73e43c188c3d0e5be30,24,55),(0xc67a02ee445d70b2fa90,24,59),(0x20b1d1d1aeaf728d0a860,24,60),(0xb4faccaeed04bb58a7e0,25,49),(0x67bb3171b95bc8746e60,26,26),(0x2cc8d23ce048537a1b8a0,28,29),(0x4fd6e44106b2ab963b0,28,43),(0x22d8016c95ae393b6ba50,28,58),(0x3df804a79436400cfe30,29,43),(0x19d58770dd3e445438270,29,45),(0x34ffd9bc4da4f98d49c20,29,59),(0x15872f8c2f833c3656630,30,49),(0x8499baf6d5dd544a4840,31,32),(0x5b4619858c69fc5f360,31,46),(0x705504454bb8e4841aa0,32,32),(0x158edd2f57d83c5173550,32,53),(0xd96113567f9e1917e270,33,46),(0x1b6fba3a27b9c22435150,33,58),(0x9e44cb6f78726f394d10,34,38),(0xd5943f56037c88621c60,34,41),(0xc32cdf2b4df047f9ba20,36,38),(0xaa2602d70e7b7a882cb0,38,45),(0x89c14824ea1d2324b4f8,38,50),(0x946bb70c6624dadac590,38,55),(0x2428614f6491a1d09fc8,38,58),(0x9eae921b2ef7a8ed7118,38,60),(0x663f67c4d3fe3e1211c,39,43),(0x22d53bee468dd4763318,39,45),(0x62295d0f0ef97aeb80,39,55),(0x1f418d5fde7fb10a3bd,41,43),(0x31ab66bb061de0e0d370,41,44),(0x3ba1fae44226f6483e8,41,50),(0x75a1014cefd60abe5cf0,41,55),(0x6badf921a54b6e5634f0,41,60),(0x1c76d4ee2f9a60e1454,42,43),(0x4c0bfbe5d5e66cd2bd8,42,50),(0x16039d155d2ddaef9558,42,51),(0x198ca2ff5f47f8a23018,42,55),(0x237fab2aa9d2950a5818,42,58),(0x959c52256a11373964,43,43),(0xdbaca743c7747e7cf5,43,52),(0x6e2374d03ccf1b3203e0,43,57),(0x39fdfea0beff6ace0fcc0,52,52),(0x25a2fa89517bb54c14f30,53,53),(0x14e60af492eaeb9c8e7d8,59,59)]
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
theorem conclusion : AffineWireTree.Solves t3471 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3471

namespace W113Vega13.C04.N3472
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3472
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3472.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x21c36,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402012c02]⟩,⟨2,22885,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013402]⟩,⟨2,75434,0x1002100111100,[.raw 2 0x1fdf55f 12 0x13b01340131020308012c02]⟩,⟨2,31882,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013402]⟩,⟨2,69674,0x1110010200111,[.raw 2 0x15f7fd5 12 0x12e0222020c06013b020304]⟩,⟨2,63234,0x1002100110100,[.raw 2 0x1fdf5df 12 0x13b0134013106012c020304]⟩,⟨2,4902,0x1110210000111,[.raw 2 0x15f7fd5 12 0x1310224020b06013b020304]⟩,⟨2,64186,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,43402,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013602]⟩,⟨2,38563,0x110102000110,[.raw 2 0x35dffd7 8 0x138020137020704]⟩,⟨2,11457,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13b02012e020c020306]⟩,⟨2,47589,0x1102111000,[.raw 2 0x3f5f57f 10 0x13b020304012e020c04]⟩,⟨2,5055,0x1001012111001,[.raw 2 0x1f7757d 8 0x137020704013802]⟩,⟨2,60282,0x1012010000111,[.raw 2 0x1df7fd5 25 0x131020f3b14341932052f2d2d012b0a1c0a1808121e034115]⟩,⟨2,32308,0x1012010001111,[.raw 2 0x1df7f55 8 0x131020304013902]⟩,⟨2,66469,0x1020110101100,[.raw 2 0x1fd775f 6 0x13502013c02]⟩,⟨2,0x2e670,0x121001010011,[.raw 2 0x377ddf5 6 0x13c02013502]⟩,⟨2,34317,0x101001210011,[.raw 2 0x377ddf5 28 0x323c553a552d042b46231e220e1c1c1a061908131a1201aa17013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3472.length) := [(1841,0,0),(4219,0,1),(4054,0,2),(3998,0,3),(4128,0,4),(3679,0,5),(3599,0,6),(3696,0,7),(3860,0,8),(3908,0,9),(3707,0,10),(3624,0,11),(3566,0,12),(0x5c6caa,0,34),(0x136734,0,45),(0x1a01f1,0,51),(0x10bdc9,0,60),(2348,1,1),(3789,1,2),(3085,1,3),(4069,1,4),(3512,1,5),(3593,1,6),(3881,1,7),(4010,1,8),(4193,1,9),(4214,1,10),(3845,1,11),(3475,1,12),(2222,2,2),(3141,2,3),(2312,2,4),(4323,2,5),(4458,2,6),(4146,2,7),(3916,2,8),(3919,2,9),(3501,2,10),(4106,2,11),(4292,2,12),(2142,3,3),(4243,3,4),(4038,3,5),(4025,3,6),(4037,3,7),(4060,3,8),(4033,3,9),(4062,3,10),(4041,3,11),(4013,3,12),(57017,3,15),(0x1cce4,3,16),(0x1a0a8,3,26),(0x91366,3,33),(0x23121d,3,46),(2738,4,4),(3367,4,5),(3349,4,6),(3870,4,7),(4299,4,8),(4891,4,9),(4367,4,10),(3410,4,11),(2764,4,12),(0x35c3eb,4,45),(2016,5,5),(4073,5,6),(3880,5,7),(3942,5,8),(3465,5,9),(3669,5,10),(3841,5,11),(4252,5,12),(1997,6,6),(3847,6,7),(3952,6,8),(3415,6,9),(3608,6,10),(3787,6,11),(4250,6,12),(1873,7,7),(3724,7,8),(3669,7,9),(3697,7,10),(3912,7,11),(3956,7,12),(1443,8,8),(3505,8,9),(4176,8,10),(4375,8,11),(4023,8,12),(1744,9,9),(4257,9,10),(4159,9,11),(3955,9,12),(1949,10,10),(3225,10,11),(3125,10,12),(1745,11,11),(3776,11,12),(0x64eb3f,11,36),(2038,12,12),(0x125113,12,34),(0x4fd60,13,50),(0x2d726,13,55),(351,15,43),(0x6c38e,15,50),(17561,16,43),(209,16,50),(18262,17,43),(0x50737,18,35),(12129,18,43),(46700,18,51),(0xbf5aa,18,55),(5938,20,43),(7020,21,34),(0xb36b7,23,34),(0xc3d63,24,36),(0x8a43f,24,55),(0x61d09,24,58),(19247,25,55),(69289,26,34),(0x303ef,26,44),(0x94196,26,49),(65616,26,50),(0x3cd06,26,55),(0x57727,29,50),(0xb5563,29,58),(2245,32,43),(0xaf1ea,34,46),(0x26e4c5,34,52),(0x1a4741,34,53),(0x2df6ef,35,36),(72828,36,43),(0x4177e,36,44),(0x1e37a9,36,46),(0x455a29,36,49),(0x430c5f,36,50),(0x269a4f,36,53),(0x407fb1,36,55),(0xb347d,36,58),(0x386c9,40,49),(1241,42,43),(40397,43,52),(24081,43,53),(11054,43,54),(19768,43,57),(29904,43,58),(0x1917f,45,50),(0xa1f3b,45,58),(0x223a6,46,49),(0x7a2ab,49,49),(0x1a5fde,49,51),(0x1d5513,49,60),(12927,51,56),(28406,52,53),(0x6b994,52,55),(0xc3ade,53,53),(0x348b0,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(249,![0,2,-2,0,4,-2,-2,2,1,1,-2,-1,-2]),(2641,![0,13,-17,0,-7,16,16,-1,-40,21,0,6,-25]),(1284,![4,-10,20,0,5,5,5,-1,-35,-34,9,40,39]),(1025,![12,21,-13,0,40,-24,-24,0,-7,16,-4,21,-2]),(253,![2,22,-27,0,32,-14,-14,-5,12,22,15,-26,-40])]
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
theorem conclusion : AffineWireTree.Solves t3472 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3472

namespace W113Vega13.C04.N3473
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3473
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3473.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,27168,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013402]⟩,⟨2,0x29a70,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x30e0a,0x2100100111100,[.raw 2 0x37df55f 6 0x13402013002]⟩,⟨2,17783,0x1011010200110,[.raw 2 0x1d77fd7 13 0x1930012b012632221909013202]⟩,⟨2,0x1edde,0x1011010000211,[.raw 2 0x1d77ff5 11 0x131021932012b01261907]⟩,⟨2,41568,0x1012010000111,[.raw 2 0x1df7fd5 10 0x131020134012d012806]⟩,⟨2,35471,0x1110012000110,[.raw 2 0x15f7fd7 10 0x1340133013006012802]⟩,⟨2,19853,0x1112010000110,[.raw 2 0x15f7fd7 10 0x1340131012d06012802]⟩,⟨2,0x47a4e,0x101001010021,[.raw 2 0x377ddfd 27 0x135021930012b64242823022002190216141402100a0f32035017]⟩,⟨2,8064,0x100101111200,[.raw 2 0x37dd57f 11 0x1932012b01261907013102]⟩,⟨2,26163,0x100101211001,[.raw 2 0x37ddd7d 13 0x132021930012b012632221909]⟩,⟨2,19694,0x1101211001,[.raw 2 0x3f5dd7d 12 0x12802013401330130022208]⟩,⟨2,13543,0x101101211000,[.raw 2 0x375dd7f 14 0x134012d01280601310224022306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3473.length) := [(2495,0,0),(3210,0,1),(2472,0,2),(4177,0,3),(4484,0,4),(3834,0,5),(4509,0,6),(4013,0,7),(4261,0,8),(4340,0,9),(4002,0,10),(3948,0,11),(4379,0,12),(1456,1,1),(3512,1,2),(4295,1,3),(3944,1,4),(4506,1,5),(4449,1,6),(4357,1,7),(4342,1,8),(4461,1,9),(4454,1,10),(4086,1,11),(4271,1,12),(2489,2,2),(4057,2,3),(3732,2,4),(4107,2,5),(3846,2,6),(4287,2,7),(3929,2,8),(3934,2,9),(4298,2,10),(4674,2,11),(4211,2,12),(1938,3,3),(3959,3,4),(3846,3,5),(3809,3,6),(3828,3,7),(3872,3,8),(3784,3,9),(3808,3,10),(3852,3,11),(3825,3,12),(0x1378d9,3,14),(0xa7a55,3,18),(0xf3ef9,3,22),(0x20094,3,24),(0x262e7,3,27),(45211,3,28),(0x4dd9f,3,31),(0x34d82,3,32),(0x3bcbc5,3,34),(8071,3,42),(0x255928,3,45),(2169,4,4),(3357,4,5),(4080,4,6),(3855,4,7),(3917,4,8),(3888,4,9),(3740,4,10),(4356,4,11),(4345,4,12),(0xc3e2b,4,44),(0x620e8,4,49),(0x262217,4,50),(0x10a613,4,53),(2402,5,5),(3579,5,6),(3861,5,7),(3947,5,8),(3851,5,9),(4012,5,10),(3031,5,11),(3201,5,12),(2019,6,6),(3738,6,7),(3900,6,8),(3970,6,9),(3696,6,10),(3626,6,11),(3834,6,12),(1897,7,7),(3776,7,8),(3749,7,9),(3797,7,10),(3917,7,11),(3904,7,12),(0x1df086,7,49),(1963,8,8),(3842,8,9),(3791,8,10),(3650,8,11),(3782,8,12),(1956,9,9),(3757,9,10),(3557,9,11),(3781,9,12),(1907,10,10),(3676,10,11),(3789,10,12),(0x1ea21,10,35),(15336,10,48),(0x8955f,10,50),(0x10b087,10,51),(0x91976,10,53),(2491,11,11),(4281,11,12),(1929,12,12),(0x21823,13,53),(0x19476f,14,36),(0x65966,15,50),(78748,15,53),(0x422ca,18,34),(0x71d1d,18,36),(20145,18,43),(0xc40f3,22,36),(0x3cede,23,34),(4068,24,28),(85312,24,34),(0x7a2af,24,36),(7811,24,43),(0x4b4fa,24,45),(0x51a12,24,48),(8997,25,49),(87929,26,49),(1399,28,43),(0x14271b,31,36),(9221,31,43),(0x454e5,32,34),(0x9a234,32,36),(0x51a0c,32,45),(0x57c264,34,36),(0x1be029,34,40),(56276,34,43),(0x33037a,34,49),(0x8d269,34,50),(0x35386,34,52),(0x175bfb,35,45),(0x4df94,35,46),(0x1d9df5,35,48),(0x19d170,35,49),(0x64929,35,51),(2020,36,39),(25826,36,43),(0x35eefb,36,45),(0x177ad9,36,52),(694,38,43),(2559,39,43),(0x44649,40,45),(0x209d04,40,48),(6643,43,52),(0x2a927,45,48),(0x12e55e,45,49),(0x9fa77,46,51),(0x4b310,48,48),(0x35aad,48,49),(0x21baec,49,49),(0x1d21d5,49,51),(0x2eee4,51,51),(0x51d99,51,53),(0xb8306,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(28965,![1,0,0,0,2,-1,-1,2,0,0,2,0,-4]),(1249,![11,-4,0,0,16,-12,-9,19,3,3,15,2,-40]),(1248,![4,-9,11,0,22,-37,1,2,-6,-6,-6,40,21]),(1837,![40,7,-38,0,16,-21,28,-10,9,16,-9,-22,9])]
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
theorem conclusion : AffineWireTree.Solves t3473 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3473

namespace W113Vega13.C04.N3475
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3475
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3475.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x4b35bb79da406ccca0,0x12011000011,[.raw 2 0x3df5ff5 13 0x134021933012b0126320b1909]⟩,⟨2,0x818505bb5a6c55cba0,0x11012000011,[.raw 2 0x3d77ff5 13 0x134021932012b0126320c1909]⟩,⟨2,0x135f46f909fbbdd9f60,0x112011000011,[.raw 2 0x35f5ff5 11 0x12c021933012b01261907]⟩,⟨2,0x1752112fb6fc9ddb3d0,0x1011012000011,[.raw 2 0x1d77ff5 11 0x130021932012b01261907]⟩,⟨2,0x40f15462ed8f121810,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1933012b01261907012c02]⟩,⟨2,0x2eeb127c939dfbca00,0x100102111100,[.raw 2 0x37df55f 11 0x1932012b01261907013002]⟩,⟨2,0x6313ac53afdbfe9b40,0x1012010000111,[.raw 2 0x1df7fd5 25 0x1310223332d32052f552d022b0e20041c12181212020f5a15]⟩,⟨2,0x6313ac53afdbfe9b40,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x17ee7f70ff60740990,0x1001100111200,[.raw 2 0x1f5f57f 11 0x1933012b01261907012e02]⟩,⟨2,0x7a8e790ef45823f4f0,0x1100100111120,[.raw 2 0x17df55f 25 0x233323320a2f192d042b08120810120f080d1e0c3715013402]⟩,⟨2,0x1b8829bff99efea400,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x262331478448416610,0x102101111000,[.raw 2 0x37dd57f 25 0x23332d32052f552d022b0e20041c12181212020f5a15013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3475.length) := [(0x32b3a09b3a16344da20,3,13),(0x337ca37f12079df6480,3,15),(0x5d303c8c4e12bfe3460,3,18),(0x6015052a006fe3c60,3,19),(0x33e04bdb10ab296bec0,3,26),(0x33e04bdb10ab296bec0,3,33),(0x1a150974ac65d3c9800,7,49),(0x58a57b9d1ed4e6d660,11,26),(0xd3ed9dcf842e0902e0,12,13),(0x12f7f22c94f4eb98be0,13,13),(0x8c0cdd94dbd3128760,13,16),(0x28542ea5fdabc0eb7c0,13,34),(0x7f730b57b1e0d0e700,13,35),(0x34a344cdf85c0e3280,13,36),(0x7e7410e9e0fb2ef760,14,50),(0x28f43ba854f94f35db0,14,51),(0x1a6989a6b141e1ea6f4,15,15),(0x77d7f4ccd4f462d740,15,31),(0x3080e8e658b43809cc0,15,34),(0x62173e31cbd782b0900,15,36),(0x13659db04e00b8bfd10,15,51),(0xb6705261f9364beab04,15,52),(0x101cdc69ab6209abfc0,16,35),(0x1253d0426b236c64d70,16,50),(0xe34306d02d9b226200,16,51),(0xbeb4738d79c7b75eac,18,18),(0x13d0cb4e5b8ce1bf8c,19,43),(0x17c522d0fc66f74c38,20,43),(0x762ea1017149edf88,21,43),(0x6403360ac0325f006a0,22,36),(0x3568a601563e9afb3f0,22,50),(0x1860442f896aae2178,23,43),(0xbb49cf4ca5bcfcdb80,24,45),(0x780e4a35794c16d9670,24,51),(0x90eaffe0f3276a00,25,45),(0x319059cb987b3b1f0,25,48),(0xf69d0d9a3c71af9670,25,49),(0x6cf4f119ecb2b7fa4b0,25,51),(0x58dbf35216143008a00,26,34),(0x27a3d59f544ce6b0b40,26,36),(0x1b11f1cd27b68a0d58,26,43),(0x2135cb3c4f09ee24630,26,45),(0x13e3d0fbd51838c79e0,26,49),(0x22178a132f41f517600,27,45),(0x72f30fa0de2ff01d0,28,43),(0x3f587f548c60b329d40,29,36),(0x86e4cf509fb52cdc70,29,45),(0x3ffe033f446e081910,29,46),(0x710a7db572cc938a170,29,50),(0x209b04274ffbd9a4ae0,31,34),(0x17bcd95498cea90bbe0,31,49),(0x37e2cbdebb49516ade0,31,51),(0x45f6c0a37f655025280,32,35),(0x74f4714ee9c67a5380,32,36),(0x4d87052a232748abb80,32,50),(0x12e532ae96aedfe3780,33,35),(0x39d80287ef63fbea480,33,36),(0x2c430502a33e392d00,33,43),(0x1ec8e83c2915502ef0,33,50),(0xceb0ec7e9ecf135e30,34,46),(0x8ecc88b4221713aeb20,35,48),(0x2b34120dea97c0df40,36,38),(0x27b088cc358627fea0,36,41),(0x4d9e5332b19db2c8140,36,52),(0x92d2d81b72df065c4,38,43),(0x20d1ca7c5e97b0fa98,38,51),(0x15aacb5f0f38e0130,39,43),(0x2283cba15f35b6c810,39,50),(0x935f7950145bd286,41,43),(0xc424784113d7332b0,41,52),(0xe75f8059e7c28e80,42,43),(0xfafa1c04d73202fd,43,43),(0x1a7e322316eff21b4e0,45,49),(0x12693d70f3aceec24f8,45,52),(0xa306ea70e77180dd9a8,46,49),(0x443a10004d6d5263858,48,48),(0x4ec2c2a280458dd6f0,49,50),(0xa1ae15a261e02d4def5,52,52)]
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
theorem conclusion : AffineWireTree.Solves t3475 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3475

namespace W113Vega13.C04.N3477
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3477
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3477.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x5c68d3e17b8bb0,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013402]⟩,⟨2,0x1bfc6db44405f54,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x3917ab57a70ab40,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13502012f02]⟩,⟨2,0x4e52b41e81bb4a0,0x1210010000111,[.raw 2 0x1df7fd5 25 0x1350205340f331932052f2d2d012b0620041c0a1808123215]⟩,⟨2,0xd2af14c4ed7a78,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402012c02]⟩,⟨2,0x773ef685259a7c,0x1011010000211,[.raw 2 0x1d77ff5 11 0x131021932012b01261907]⟩,⟨2,0x2b72522c6d7d670,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013402]⟩,⟨2,0x13a31f41492908,0x100102111100,[.raw 2 0x37df55f 11 0x1932012b01261907013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3477.length) := [(0x1d02fbddc845d78,3,24),(0x38b450b93144d18,3,25),(0x13dd3472e0937510,3,26),(0x36b12d953923918,3,27),(0x78e9bef9572a018,3,29),(0x92d0224d8c7aa08,3,33),(0x4cdea980fa004b0,3,40),(0xa25c6107ec51438,3,46),(0x198be6270895dfd4,3,49),(0x378164e7caa2a1f0,4,4),(0x21f42c9f87c7560,4,33),(0x4877f75e5b25e0d8,4,34),(0x4c87152e83b4ba00,4,36),(0xc5a2cc70d6bb1d0,4,40),(0xa87191f15d04830,4,46),(0x2f2349a7c655eed4,4,49),(0x19cc69c7f8d836e0,7,36),(0xa9c4df1da6e4ae0,10,31),(0x1d0d85cd165f2df8,10,34),(0x36a5351b84e2d898,10,40),(0x7f09838311476f94,10,46),(0x346ebb70d4ea48,13,43),(0xaad9013572faf0,13,50),(0x7f04138452add0,14,35),(0x8f33cb3764ac6,14,43),(0x54b89534f6d02f0,14,45),(0xc846aa6435a3310,14,51),(0x40592cf37941450,14,53),(0xba1039e8788da8,15,49),(0xe8b5f9cf8dc6d8,17,43),(0x90e128751fe810,18,18),(0x6676de1214f6fa,18,43),(0x829b9e7a66f2e34,18,50),(0x6bd76e5031e071c,18,51),(0x383d258d416cdb8,18,53),(0x60331ff3c9780f8,22,36),(0x4423d3d5781b628,23,35),(0x230dff1f6c07bdc,23,48),(0x4ed641408def838,24,35),(0x7d730f4157b136c,24,45),(0xb462b33d1345b08,24,49),(0x2a86e7f017ddf4,25,43),(0x7e490d54cb96790,25,48),(0x77098a3f6e0d918,26,35),(0x13f463286dd4eb98,26,36),(0xbe6de9578248b94,26,49),(0x26a3652da5e70c,27,43),(0xee43c72938b9f4,27,45),(0x192af8ce31fd42,28,43),(0x12c128875a846ad8,28,45),(0x4e54ee39c874b38,28,51),(0x1a21269bec6def4,29,45),(0x5dadb8bd6617d08,29,50),(0x2e924fbf81a4e0,30,43),(0x6e6fe009d512758,31,35),(0xdfba81fe3b24710,31,36),(0x7c0a725023db30,32,34),(0x115bef21e5e0b2,32,43),(0x4a6a7f9679d0874,32,45),(0x2d1c7663fdff34,32,50),(0xc73f123fb20b210,33,34),(0x4a86c5b52da1a58,33,45),(0x41a942db6ebd4328,34,34),(0xf226324c79558,35,42),(0x426feefa9794e98,35,46),(0x3326099ddaec0128,36,36),(0x1a3a9e5bba3c0e98,36,40),(0x653779dcd9de4a3c,36,49),(0x1fb9680fc809c900,40,45),(0x710ac997d852e80,40,51),(0x1b6aa9b2c2f64,41,43),(0x18a7d6aea523d0d,43,45),(0x2486ccf5f0123,43,50),(0xcd84b837014ba44,44,51),(0x1acb5a291a79e1c6,45,46),(0x2aaa7081941ab93a,45,49),(0x254076ad7211e210,45,53),(0x3ce2d5915544544,46,48),(0x2b995620cfcb970,47,50),(0x85f7d3acc0e164a,48,48),(0x1a002f7ed5e8448,50,52),(0x1c8c662b5f9c3576,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3477 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3477

namespace W113Vega13.C04.N3479
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3479
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3479.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x6f7a5,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13602013502]⟩,⟨2,24796,0x1110012000111,[.raw 2 0x15f7fd5 10 0x1340130012e06013502]⟩,⟨2,64845,0x1112010000111,[.raw 2 0x15f7fd5 10 0x1340131012c06013502]⟩,⟨2,31050,0x1012010000111,[.raw 2 0x1df7fd5 23 0x1310214350f341432282d012b081c08180a12020f3c13]⟩,⟨2,0x248b2,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013402]⟩,⟨2,0x25530,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402012c02]⟩,⟨2,24978,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013402]⟩,⟨2,95154,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3479.length) := [(20794,0,0),(40653,0,1),(40152,0,2),(39297,0,3),(40796,0,4),(40057,0,5),(39471,0,6),(40111,0,7),(40925,0,8),(40963,0,9),(40145,0,10),(40981,0,11),(40588,0,12),(0x58c67b,0,35),(0x53280b,0,45),(0x6c45e3,0,54),(20282,1,1),(40405,1,2),(40130,1,3),(40795,1,4),(40407,1,5),(39816,1,6),(40346,1,7),(40755,1,8),(40568,1,9),(40434,1,10),(41080,1,11),(40259,1,12),(20311,2,2),(41065,2,3),(40302,2,4),(40554,2,5),(41031,2,6),(40477,2,7),(40468,2,8),(40401,2,9),(40371,2,10),(40023,2,11),(40834,2,12),(20685,3,3),(40061,3,4),(40783,3,5),(40594,3,6),(40994,3,7),(40557,3,8),(40386,3,9),(41258,3,10),(39912,3,11),(39939,3,12),(0x2c220,3,13),(0x19ada6,3,36),(0x487e3d,3,49),(0x24b20b,4,4),(40313,4,5),(39966,4,6),(40559,4,7),(40340,4,8),(40305,4,9),(0x5febd,4,10),(40767,4,11),(39986,4,12),(30688,4,33),(0x662e36,4,36),(0x164330,4,45),(0x768095,4,49),(0x24ccf5,4,54),(20386,5,5),(40947,5,6),(40483,5,7),(40110,5,8),(40143,5,9),(40537,5,10),(40760,5,11),(40182,5,12),(19655,6,6),(40728,6,7),(41202,6,8),(40780,6,9),(41453,6,10),(41333,6,11),(39229,6,12),(20437,7,7),(40433,7,8),(40470,7,9),(0xaf176,7,10),(39690,7,11),(40497,7,12),(0xd97fb,7,48),(20121,8,8),(40513,8,9),(40043,8,10),(39340,8,11),(41470,8,12),(20371,9,9),(40207,9,10),(39613,9,11),(41303,9,12),(20218,10,10),(39430,10,11),(40953,10,12),(0x3b7aba,10,34),(0x6da38c,10,46),(0x38cb0b,10,50),(20996,11,11),(40341,11,12),(6085,11,35),(0x469e9,11,43),(20155,12,12),(53575,12,43),(0x57dcc,13,34),(0x7a88d,13,35),(86270,13,50),(0x268ff,13,54),(23821,14,43),(0x3216d,14,51),(0x6ca59,15,34),(16680,15,43),(0x1c805b,15,53),(2044,16,43),(15075,17,43),(7678,19,43),(10806,21,43),(13413,22,43),(0x2358f,23,51),(0x1637f4,24,35),(11999,24,54),(0x3e9d7,25,35),(46977,25,51),(0x1cc7c3,26,36),(72616,26,48),(0x7831e,26,49),(0x7e07d,29,34),(0xb92f9,29,50),(0x2d350,32,34),(6225,32,43),(0x61252,32,45),(732,33,43),(0x9d8d8,33,45),(0x2b22f1,34,36),(0x1e46b,34,45),(0xf4b43,34,49),(0x33fdec,34,54),(0x237007,35,36),(69381,35,43),(0xf28b5,35,44),(0x2e5fa3,35,49),(0x2614bd,35,51),(0x55fb03,36,36),(0x4f4d3d,36,46),(0x700f30,36,49),(0x1c2de7,36,54),(0x18b056,40,45),(34921,43,52),(0x178c4e,45,46),(0x3ff73a,45,49),(0x14e930,46,51),(0x11672d,46,54),(0x110c00,48,51),(0x8587c,48,53),(0xc5316,49,49),(0x9f50e,49,54),(0x277eef,50,51),(0x74eb4,50,52),(0x1bd80b,51,52),(0x161569,52,54),(0x2c2c4,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(385,![2,11,-9,3,40,-7,-10,17,-8,-10,11,-14,-15]),(851,![38,14,-18,-39,17,-7,-14,-21,-5,-1,-24,40,1]),(2008,![11,11,-10,9,6,-3,40,-4,-24,-14,-21,-19,26]),(0x1f8dd,![2,-2,2,-2,0,3,0,0,1,-4,0,-1,1]),(4668,![24,1,1,-13,-3,-22,-19,4,24,26,0,-40,29])]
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
theorem conclusion : AffineWireTree.Solves t3479 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3479

namespace W113Vega13.C04.N3482
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3482
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3482.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x328117b32ecdfb976c2d8,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013402]⟩,⟨2,0x37ffbc103a26cef96a0ea,0x1012011000011,[.raw 2 0x1df5ff5 23 0x1300237380f354b341432282d012b0a1c0a1808123c13]⟩,⟨2,0x3ebd2af9f01c4eebac60e,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402012c02]⟩,⟨2,0x3b62b7a5e5e9e5b14ac24,0x1011012000011,[.raw 2 0x1d77ff5 11 0x130021932012b01261907]⟩,⟨2,0x1eb645587d75292ed69ea,0x11011000211,[.raw 2 0x3d75ff5 17 0x19381930192e012b19280126320d013402]⟩,⟨2,0xfe2cea16f19b86ceddae,0x112011000011,[.raw 2 0x35f5ff5 11 0x12c021933012b01261907]⟩,⟨2,0x211b4bf33714a4bdffc48,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1933012b01261907012c02]⟩,⟨2,0x9a91833b3a4714e64c2e,0x100102111100,[.raw 2 0x37df55f 11 0x1932012b01261907013002]⟩,⟨2,0x336723508c23d004e0bb8,0x1100100111200,[.raw 2 0x17df57f 17 0x1340219381930192e012b19280126320d]⟩,⟨2,0x2339c4e721c11216f0c6c,0x1112010000111,[.raw 2 0x15f7fd5 8 0x131020b04013502]⟩,⟨2,0x7d2424c20461259303c4,0x1112010001111,[.raw 2 0x15f7f55 12 0x1370133012e020b08013602]⟩,⟨2,0x1f7e1d6a574b7760519a6,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x2908d6fbcb1e77cf53a4,0x110012001111,[.raw 2 0x35f7f55 14 0x1370132012e0601360134013006]⟩,⟨2,0xfec74c5cb7a01a0760b6,0x1110012000111,[.raw 2 0x15f7fd5 10 0x1340130012e06013502]⟩,⟨2,0x98f642952e8de8a19706,0x1012010000111,[.raw 2 0x1df7fd5 23 0x1310214350f341432282d012b081c08180a12020f3c13]⟩,⟨2,0x1647e60d5c2ec875527aa,0x1110010200111,[.raw 2 0x15f7fd5 12 0x1340130012e022208013502]⟩,⟨2,0xe858243738a68ada0c4a,0x1002100110100,[.raw 2 0x1fdf5df 14 0x136013401310601370132012c06]⟩,⟨2,0x18e831ca11a76af1d00e0,0x1110210000110,[.raw 2 0x15f7fd7 12 0x1340131012d022408012802]⟩,⟨2,0xdb1ccf0eb37c0e444a12,0x1201110000,[.raw 2 0x3f7d5ff 14 0x1360201370133012e0224020b0a]⟩,⟨2,0x73d11f106a44a0c606c4,0x1201111000,[.raw 2 0x3f7d57f 10 0x1350201310224020b06]⟩,⟨2,0x321ddf3ac412e9eba7344,0x1001001110021,[.raw 2 0x1f7d5fd 39 0xf36193419330f323230022b32230420041d08190412060d3c190138013701340132012d02240c]⟩,⟨2,0x14cb84c275d41dc9c4920,0x100100110120,[.raw 2 0x37df5df 43 0x2f73802c53605ee3403db3202f72d262b082904a624058a22141d1418280f6e0d06d21b01370132013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3482.length) := [(0x9a20772b8918ca8cab29c,13,13),(0x1ca05cf544dd5f82803dc0,13,34),(0x229f9ff41dc64b1a28a6,13,43),(0x5472f902b89d3633ec9aa,13,45),(0x7441f2c286a7e429c290,13,55),(0xadd5ca322ee3b1706ae0,14,56),(0xb26271a51a05973751f8,15,15),(0x166692c72cddc47d41cbfc,15,34),(0xcdd813cab4876f30c34f0,15,35),(0x35522221d5dac6bb437ecc,15,36),(0x3ca262afc2b31e7275c7c,15,51),(0x1c18a4556df5d73996ca6,15,55),(0x1e5f7e09098def2a1080,17,43),(0x1c7da7e850d7dd7b1abc,18,43),(0xbb55f700cc4c3c268e22c,18,50),(0xb57325576e6ed16b567e2,18,52),(0x10b3a0c32d84e51710546,19,43),(0x3857614683130173483a4,20,50),(0xad9e121766c64b99c469e,23,45),(0x1992ff1e87fe3b91598f4,24,34),(0x2e3ebc288764d0ef00e8,24,43),(0x86c783fdf0dc0105d2dfe,24,45),(0x15b7bf87bf8d2dd00d35ae,24,51),(0x277bdf5ada64d98851dfc8,25,35),(0x2e2e6fef744de900a820fc,25,36),(0x417d5e52c10faab2cad94,25,48),(0x24d30574ae48eaef00a602,25,51),(0xb8025b9ac13684feceac8,25,55),(0xe1f29b340f865f37e1a98,26,34),(0xa24e9244662dda056bb30,26,36),(0x603c3e7f6406066750eec,27,56),(0xc2e400dca9d662bdabde,28,50),(0x2e3ebc288764d0ef00e8,29,43),(0xb7dc9d22ff5d35e68703c,29,45),(0x3538e4d16662bb005e54ae,29,50),(0xd0b3a1d65b7e069effd4,30,51),(0xa14e51975f2f5a38c37d6,30,56),(0x5defa52970384f7260884,31,51),(0xad1eba754b8309eb60b70,31,55),(0x167a32cb81a731b1be1ad2,31,56),(0x23aa70b7ade2c36b705408,32,35),(0x266905f8b8b9d0ea828e74,32,36),(0x1389c84855fa5fc9753f4c,33,35),(0x21a2acc02b6f3f63100144,33,36),(0x63384af09e7d4c0c44bc4,33,50),(0xd24ae3e8b31b5b4bf5b68,33,55),(0x1a37c73f7fa76f871010,35,41),(0x37b4dcd5bcfcf22348e54,36,41),(0x1c81ab50f9bb1674d0b5,38,43),(0x1c2e225e0ac6617b78285,38,45),(0x5ee810be4f4ffe096eed,38,48),(0x978d05f7f25570140624,38,50),(0x18d69f300d0865fc90903,38,51),(0x483c0d7d77de55da1032,38,56),(0x16245384bf606cd75e6,39,43),(0x1c5aca1167561fcb4f835,39,50),(0x384f20a50c9b6a66ce7a,39,56),(0xf4b9d8feeb0bd007ab45,41,55),(0x33da16d26cf40eca5a24a,41,56),(0xf92eed5887bb91ef0be,42,43),(0x2d149fef6ad888756e25,42,56),(0x13e9dc15b766d5c03536a,43,45),(0x1fbe968698c49449fa9e3,43,52),(0x1b885bffedf843ceab769,43,55),(0x8e4f70b65dcbade17a888,45,54),(0x49c1d2c83cce2159cd75e,45,56),(0x2660bf23181fda9f64b2f,52,52),(0x1e0b36193df9605c47e9a8,54,54)]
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
theorem conclusion : AffineWireTree.Solves t3482 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3482

namespace W113Vega13.C04.N3486
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3486
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3486.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x138e5f06c0126cb8664,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013402]⟩,⟨2,0x4f0757d1b3bf704d996,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013402]⟩,⟨2,0x9b2696818b1a265b374,0x111021000011,[.raw 2 0x357dff5 8 0x12c02013a022404]⟩,⟨2,0x5c018b8031643df5db6,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402012c02]⟩,⟨2,0x11b6d40ea6374fbd59c,0x112011000011,[.raw 2 0x35f5ff5 11 0x12c021933012b01261907]⟩,⟨2,0x3ca303b61a9bf8adff0,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1933012b01261907012c02]⟩,⟨2,0x1ac4a3f8cb8752b18c,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13a022404012c02]⟩,⟨2,0x309781fe1fa06d47aca,0x1011012000011,[.raw 2 0x1d77ff5 11 0x130021932012b01261907]⟩,⟨2,0x4fa8dff3f40a9634d62,0x100102111100,[.raw 2 0x37df55f 11 0x1932012b01261907013002]⟩,⟨2,0xca2c0ce2fa67a2581c,0x1110210001110,[.raw 2 0x15f7f57 14 0x1370224020b0601360133012e06]⟩,⟨2,0x4d7413b4eb68a04e60,0x1110210001111,[.raw 2 0x15f7f55 14 0x1370133012e0224020b0a013602]⟩,⟨2,0x18934819047f9586918,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x2eddfdd9a6a3aa90780,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013502]⟩,⟨2,0x27dbc2444b7e478c26a,0x1101210001,[.raw 2 0x3f5ddfd 14 0x1360133012e0601390222020c06]⟩,⟨2,0x36e9c45b2c52d158c74,0x1012010000111,[.raw 2 0x1df7fd5 23 0x1310205380f350f341432282d012b0a1c0a1808123c13]⟩,⟨2,0x75a1f90c6512b43fb8,0x1112010000111,[.raw 2 0x15f7fd5 8 0x131020b04013502]⟩,⟨2,0x1aa7641036dc47a4ae8,0x1011010000211,[.raw 2 0x1d77ff5 11 0x131021932012b01261907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3486.length) := [(0xb6e3e27f2f6e04e75d8,13,13),(0x6a98ccee8fb9abf2f2c,13,34),(0x160d22939d23389d9078,13,35),(0xbd60eb349360359d2f8,13,57),(0x2dacafac37dc2f25fc,14,43),(0x22388513ad60d6eb88e,14,50),(0x14de07dffa6382b65c,15,15),(0x31b904035e109284f13c,15,34),(0x6b4df41deab9ee64072c,15,36),(0x20ae49e779b809545c,15,43),(0x4ba0db4506c94d2718a,15,49),(0x1491927cc8f3515a42fa,15,51),(0xd7d32e15cd94057f30e,15,59),(0x150f2b5742394950044,16,46),(0x16a20a4565927e20ff2,16,49),(0x5093d9e8eed3395e72,17,43),(0x9c62d161ded4c0526ec,18,18),(0x21dea40e66de5ff328a,18,43),(0xab67ace7826b9ecafe2,18,50),(0xea6511967306088f88,20,43),(0x3a6d60c01e7487250c,21,35),(0x616c4afc48e2ee01cdc,22,46),(0x1accd719eaeebfeaa3a,22,50),(0x1a0452dc1af9d55064,23,43),(0x1aefd0a8041966fdac6c,23,51),(0x1b3a934fe9ba3ce1a884,24,34),(0x1e217e5706281803290,24,36),(0x16fb7d4bba3016228e,24,43),(0x103a90721d0c323591b8,24,45),(0x81863511eb8d7a841e2,24,49),(0xe4aba7f42ff86249e82,24,51),(0x1326e017f2b939ad2c0a,24,59),(0x1afd68373271ede2b5dc,25,34),(0x1d6dbd7556b837da4e78,25,36),(0x2b819942f1f3133bd4a,25,49),(0x1ca70db26b16369c1216,25,51),(0x1d17985a5d9752b3b104,26,34),(0x31c69be6053d624b8f38,26,36),(0xaa92e27fb606bad46e,26,43),(0x167d0e301670bd1b8de6,28,50),(0x378c177968c0edab3964,29,36),(0xe612a2ab82f6c86fc1e,29,45),(0x18139b2125c1b2555eca,29,50),(0xb4185318b58dc33ab8,29,57),(0x179d9fcdd7aab381698,29,59),(0x6cfaf52a469ec708e10,30,59),(0xa331be322e24012a1de,31,49),(0xde5c01c923bb6d15ca,31,59),(0x36a49f1b80f17ac55cc4,32,35),(0x54659d8e08c823378dac,32,36),(0xaf2ce160f7d4df8c076,32,59),(0x1874501ad492883b5894,33,34),(0x436a4ab243f7a775a0c,33,35),(0xdb92b2a78b30a64760,33,43),(0x1618d94a478db103fc40,33,59),(0x3d3612829445b3a5aa06,36,49),(0xdff7adbb40dfc0464,38,43),(0x16db0428ee3feb88bb,39,43),(0xb7834e5fafac11aea0,39,50),(0x15456010a157819245,41,43),(0x30bb5093b328cc02378,41,59),(0x623117e9a81436a9,42,43),(0xcdff5604a832b91baa,42,46),(0x2f5f0858fc1dff1c3be,45,46),(0x2578e3f678db6757977d,45,50),(0xb7618ff30d21f662cf7,45,58),(0x251e0158cae4920efe32,48,48),(0x3debc35a69b5a934cacd,50,55),(0x4d2d083f17c99445312,51,56),(0x1b7a4c6c292c1253a574,51,57),(0x2dc354d25328bc7c86b1,52,52),(0x148a8fa226063803d745,54,54),(0x35d621944cfda6fc5604,55,58)]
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
theorem conclusion : AffineWireTree.Solves t3486 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3486

namespace W113Vega13.C04.N3488
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3488
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3488.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x2296af466cc45070e656b3b4,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13c020404012c02]⟩,⟨2,0xfea84ce0adccc5c5fc12598,0x1011010000211,[.raw 2 0x1d77ff5 11 0x131021932012b01261907]⟩,⟨2,0x1b1eeca35e2c38dbc4a1b080,0x1011010001211,[.raw 2 0x1d77f75 21 0x1370133012e06193b19361932192e012b0126320d]⟩,⟨2,0xa1d4a28f086f5f687e11736a,0x1001010200110,[.raw 2 0x1f77fd7 31 0x7d3c4b3b4b3a7d33323101c82d082b032a64231e190a160293170132020a04]⟩,⟨2,0x1f9c1cf0fe1dee6205b1be4a,0x1011012000011,[.raw 2 0x1d77ff5 11 0x130021932012b01261907]⟩,⟨2,0x106f87a947f948847cac6454,0x1000120101100,[.raw 2 0x1fdf75f 8 0x13c02012c020404]⟩,⟨2,0xcfd1216e5181fea930d87426,0x1000210101100,[.raw 2 0x1ff775f 24 0x13c020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x8e7ee11fb46b75aa31c6dca,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013402]⟩,⟨2,0x10299e02e6e954be6118a618,0x2011011001011,[.raw 2 0x3d75f75 10 0x1390133013006013b02]⟩,⟨2,0x417d6c79b64499b523831eec,0x1010010201110,[.raw 2 0x1df7f57 14 0x1370224022306013b012c012806]⟩,⟨2,0xf50f6dd9f5a4b7ca1fac66,0x1110010201110,[.raw 2 0x15f7f57 16 0x1380137012e02220801360133012e06]⟩,⟨2,0x320921dade24e19c4b49ecb6,0x1000120111101,[.raw 2 0x1fdf55d 12 0x13c0133012e020408012d02]⟩,⟨2,0x351a05978195ef2d19e77dde,0x100102110100,[.raw 2 0x37df5df 21 0x193b19361932192e012b0126320d01390133013006]⟩,⟨2,0x1175de5e3e9e270c3496d0d6,0x100102111100,[.raw 2 0x37df55f 11 0x1932012b01261907013002]⟩,⟨2,0x552e29f553cdf22ea9638628,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13c02482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117]⟩,⟨2,0xe681c1490a0ec2f9187322,0x111021010011,[.raw 2 0x357ddf5 8 0x12c020404013c02]⟩,⟨2,0x2dc7ac1b0d693bb3bf8b97b4,0x111201010011,[.raw 2 0x357ddf5 24 0x329012702261e21661d0a1b141a0a160a12029813013c02]⟩,⟨2,0x222bad5d85fd391620ece1ae,0x1101210001,[.raw 2 0x3f5ddfd 16 0x1360133012e0601380137012e022208]⟩,⟨2,0xb68423b08c1ca5f4143c080,0x110021000111,[.raw 2 0x35fdfd5 12 0x12e02013c0133012d020408]⟩,⟨2,0x6bc7e38ded7439db983ae76,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x108895d064bfbf45b4685ce0,0x110211000110,[.raw 2 0x35f5fd7 25 0x1962e02ac2d112b05291126078424321f3c1b05d511013302]⟩,⟨2,0x2a50f48ff3ca3d2888736b3e,0x111001210011,[.raw 2 0x357ddf5 31 0x482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3488.length) := [(0xd9f21263a5407c4cd09a0d0,13,13),(0x940eb6c03140ef8da76d7440,13,14),(0x6bf1193aed59410b96f9e284,13,18),(0x79a55934794dd982295717c,13,45),(0x4774d5dd49b7c2948544cd5a,13,55),(0xcee37d1587452e7de9518cac,13,57),(0x152f11577b3d470fdde850a,14,43),(0x11234f2961733474c54721ac,14,45),(0x4445fb758b4fe452312d6b38,15,15),(0x1bd7c6a80dcd7d41e54251bc,15,32),(0x2c6dff6f254ade3633feea,15,57),(0x357d8b8242ed8b626edbe92e,15,60),(0x15f74f95912fd4110c156ee6,16,46),(0x7a3ca11947ce3b13ad333d52,16,58),(0xe13ba05c8bc0a24bb92556d0,17,50),(0x2b4c5eb839f96455d6dfa8e8,18,18),(0x34a21dbba965285fbbfb375c,18,59),(0x7eaa64946008ca8c0f90894,19,43),(0x8dc37041e535ab3037e0ea8,22,22),(0x1285eec6dcb70c198b8b229c,22,25),(0xf421e3e20afa24f116bf618,22,31),(0x780164a2ae61ea37a74ae4f8,22,46),(0x30e549588e6470aa1020b054,23,53),(0xb59b69962c72ddfd6fedf90,24,43),(0x155eec9b60c7a9ec7f2e94a8,24,51),(0x283d28485818752fb2deae20,24,53),(0x10dab0a5c04a3825a91401ce,24,56),(0x3eaf397033ee88d0321f6f0e,25,55),(0x5402ae75fa0124ca1dd0363a,25,58),(0x42b1591d187baaa66537e7cc,26,26),(0x133b049aa33cbd546fd7ab768,28,29),(0x9a650a9d8ca2ebefbd4fa18,28,54),(0x108cb6918477bc8470acef9e,29,43),(0x3a90ec8d27b32019e56a8058,29,45),(0xd607ac772a28bd15ab1add8a,29,54),(0xf204ee5d91465c5bfae79c58,30,49),(0x9f69d3ba878ed4753a703adc,31,32),(0x3cfcc04d522012e0f3639318,31,34),(0x1e171c9ab187c7dd0a45432,31,43),(0x5c47dd060d83b5cb9d91d6b0,32,32),(0x9340e5e12541c807e9fb854,33,34),(0xf5f5b8c926df22f31be367f0,33,35),(0x7fb9d32bfbdf90ccd4c67e6,33,43),(0xeee4dfcdfd4128a723c6dc8,33,50),(0x611eecc26832161d9b841e10,35,38),(0x418d34d3731bd2231c7909c4,35,41),(0xf2d033008d51712a0481ea0,35,42),(0x217c5ba25e4bf3a08ed39e,38,43),(0x84f7af55282877a9bc160b7,38,45),(0x76d0b38dfd5b8ad46a00fe5,38,48),(0x2eaeef5edb4ee3772f976055,38,50),(0x1f5b235ea8b468919efd8c6a,38,51),(0x2576308cac0c513907678ca,38,56),(0x4b70eb4c849d624fb7aaa918,38,60),(0x30ddafa9df94cf9636d61ca,39,43),(0x14c7603e4b0b175877852642,39,45),(0x1ee9bdf97a2ccbf8795ab19a,39,55),(0x152918d02f35ff616f3a6ac,41,43),(0x16be1054e2349ce2f0280ad,41,46),(0x84dcc9afa62c5fc9f5d3aa,41,49),(0x830cc93efbab46bfacb0b2f,41,58),(0x1a41230426192b34d2037bab,41,60),(0x653b2b18849db5018eb2c0,42,43),(0xcae52331e53949be04d71b,42,46),(0x23edf18ccbc60f9f27bcf63b,42,50),(0x49365b3c304d9742284445d,42,54),(0x65d2351f21a03802b751d,43,43),(0x28c9ab1c60a60b4b95d7da96,43,59),(0x5c2ed4166b120b2edc237536,54,54),(0x14532599ac3a6c751c1d03584,56,58)]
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
theorem conclusion : AffineWireTree.Solves t3488 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3488

namespace W113Vega13.C04.N3490
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3490
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3490.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x96e2402861dfb48,0x111021000011,[.raw 2 0x357dff5 8 0x12c02013a022404]⟩,⟨2,0x1c684dc1401f43da,0x2100100111100,[.raw 2 0x37df55f 6 0x13402013002]⟩,⟨2,0x5ed57eb4fd3d5306,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13a022404012c02]⟩,⟨2,0x12e5f4bacf3992d6,0x1000120111101,[.raw 2 0x1fdf55d 12 0x13a0133012e022408012d02]⟩,⟨2,0x1b197f344de9e88c,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013402]⟩,⟨2,0x1497c30de812c78a,0x1011012000011,[.raw 2 0x1d77ff5 11 0x130021932012b01261907]⟩,⟨2,0xd46c5600fe4852a,0x1011012001011,[.raw 2 0x1d77f75 21 0x1390133013006193b19361932192e012b0126320d]⟩,⟨2,0x40367244a19715ca,0x100102111100,[.raw 2 0x37df55f 11 0x1932012b01261907013002]⟩,⟨2,0xa5eb8e492aa946,0x110012001111,[.raw 2 0x35f7f55 17 0x1390133012e06013b01360130012f0209]⟩,⟨2,0x36e00afc0d38ca46,0x110021000111,[.raw 2 0x35fdfd5 12 0x12e02013a0133012d022408]⟩,⟨2,0x2118254b3daf6adc,0x110011000211,[.raw 2 0x35f5ff5 11 0x12e021933012b01261907]⟩,⟨2,0x1133f14dcf287288,0x2100100110100,[.raw 2 0x37df5df 10 0x13b0201390133013006]⟩,⟨2,0x25f936ad659db222,0x1011010200110,[.raw 2 0x1d77fd7 29 0x1963b19370196367d3001962d062b012978160a153c0f02c515013202]⟩,⟨2,0x18dff3584e938f4a,0x1012010001110,[.raw 2 0x1df7f57 29 0x13702053d143b053a14360f330f320a2e142c021c041b021602122819]⟩,⟨2,0x19c4f1cfdfe19cfc,0x1112010000111,[.raw 2 0x15f7fd5 10 0x1340131012c06013502]⟩,⟨2,0x102c5192de7c3512,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13602013801370133022e08]⟩,⟨2,0xc050811cda065be,0x1101211000,[.raw 2 0x3f5dd7f 12 0x1350201380131012e022208]⟩,⟨2,0x11834661bf93b600,0x1001100211001,[.raw 2 0x1f5fd7d 33 0x13302193b14394136732e322d012b018c230a200c1e0a190a151a100a0f01be1b]⟩,⟨2,0xde12b45c48bbf7a,0x1001200111001,[.raw 2 0x1f7f57d 25 0x1330201962e02ac2d112b05291126078424321f3c1b05d511]⟩,⟨2,0xde5e826d902d06e0,0x101001020011,[.raw 2 0x377dff5 10 0x13d02013a0224020a06]⟩,⟨2,0x25c82dda1ffd7dd8,0x101001010021,[.raw 2 0x377ddfd 19 0x13d0205371424022002190216021402100f0f]⟩,⟨2,0x299adb14ba5d7aca,0x1101211001,[.raw 2 0x3f5dd7d 12 0x12802013b01390130022208]⟩,⟨2,0x737a392767c3438,0x1101001010021,[.raw 2 0x177ddfd 23 0x13d0138013106013902370136012e012804240422020f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3490.length) := [(0x7c90b2a4554d4306,13,50),(0xbfcc57b959fc474c,14,48),(0x239b85820072b80e,14,57),(0x6983fc71d88e3a44,16,50),(0x2e9c066f6ba754e4,18,43),(0x8bb8dd8dec408b9c,18,48),(0x1c6a51e0eb5e7fe2e,18,50),(0x849bafc79a7ba976,22,40),(0x119dff81ac13da2c,22,43),(0xde2bdbaaeed1a770,22,49),(0xfabb26c683f2520c,22,54),(0x35da33c2767351dc,23,51),(0x74967d05fbc9571e,23,55),(0xca6dc060374c0118,24,36),(0xe362dc6ceff39ba,24,49),(0x108dcf368e3ad9276,24,51),(0xe9ccc1ffa0e837bc,25,51),(0x1a9b0bd898a5e740,26,34),(0x21d92e205242f4c8,26,45),(0x5a870b48ff2f83e,26,51),(0xef2bcf83f90a306c,27,35),(0x33e30ddbee09cc040,27,36),(0x738c0aa6b3471e4,27,55),(0xe508cc38cff1e858,28,36),(0x310722b8d3d6b906,28,46),(0x38f0fc359a784e7a,28,49),(0xab56c917c75f3b60,28,57),(0x1a9b0bd898a5e740,29,35),(0x8469c24033674b06,29,50),(0xa29f196f2af13c14,31,35),(0x12c4613241d01cc0,31,43),(0x2a2b2cfe60cc098a,31,49),(0xb60e49cbe1434ab6,31,54),(0x846be3744bf171a4,33,50),(0x3a2bd50b9284ffdf4,34,61),(0x13b4c058787c9f32,35,39),(0x1b0d458ff2dacf24,35,41),(0x132029959836b0a,35,42),(0xdec0052ccb104126,35,44),(0x101de62ed2dad670,36,43),(0x87bf6f34a69b111c,36,45),(0x3ff2dbf18f98011bc,36,61),(0x9ad1dd8678be34,38,50),(0x8f8d19eb6c05876,38,51),(0x1e920a4cce38638,39,46),(0x49c9b6d555cafe5,39,50),(0x543d8dcd965f5e6,39,57),(0x6cb410c4844134ec,40,45),(0x94d4bf89ed83d84e,40,54),(0x14447471515dc5fd,41,51),(0x5a4259881b01a14,42,46),(0x8383c9f5b1276f9,42,57),(0x32ae958f59af2cc,43,43),(0x7a2aa591c993f1ac,43,45),(0x2528a36eda223eb4,43,51),(0x29ad07348861eed8,43,59),(0x22b145e7cfddd424d,45,48),(0x209da06cc94c5f222,48,48),(0xc2a361f66ca3f81,48,54),(0x5f3e543e54520029a,48,61),(0x124e99382d35da725,49,54),(0x1479b4e8d6b571b8,52,52),(0x40cda96818ad9bc40,54,54),(0x1745704b8262f1494,56,61),(0xa11ee871d4b2aba8,59,59),(0x31fd9ac29eae811e4,61,61)]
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
theorem conclusion : AffineWireTree.Solves t3490 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3490

namespace W113Vega13.C04.N3491
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3491
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3491.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x84810d7fcfc12c0ad6b0,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13a022404012c02]⟩,⟨2,0x357e2c2d6539b0204bb0,0x2100100111100,[.raw 2 0x37df55f 6 0x13402013002]⟩,⟨2,0x274b202d330bfabff6c8,0x1012010000111,[.raw 2 0x1df7fd5 23 0x1310205380f350f341432282d012b0a1c0a1808123c13]⟩,⟨2,0x1598b604205187a0d708,0x1012010001111,[.raw 2 0x1df7f55 31 0x1370133012e063c3b3c361e32412d142c012b0c1c021b021a0a180c127817]⟩,⟨2,0xe9b87ec9c849016470,0x2100100110100,[.raw 2 0x37df5df 10 0x13b0201390133013006]⟩,⟨2,0x145fe34f0b3b66acf0,0x1110010200111,[.raw 2 0x15f7fd5 12 0x1380131012e022208013502]⟩,⟨2,0xdcf10a5638f288caca0,0x1001010121100,[.raw 2 0x1f7775f 8 0x13a02013c022404]⟩,⟨2,0x35c1e184d41f184d9400,0x100102111100,[.raw 2 0x37df55f 11 0x1932012b01261907013002]⟩,⟨2,0x1128715c55044001d420,0x110011002110,[.raw 2 0x35f5fd7 6 0x13902013302]⟩,⟨2,0x2c346b40bb1ab9ab7a98,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x1ffc43bb2f227b75cf0,0x1110210001110,[.raw 2 0x15f7f57 16 0x1370134012c02240801360133012e06]⟩,⟨2,0x105508f2e1774bec1670,0x1110210001111,[.raw 2 0x15f7f55 16 0x13701340133012e012c02240c013602]⟩,⟨2,0x4d5d9fc30bb08c36c58,0x110011000211,[.raw 2 0x35f5ff5 11 0x12e021933012b01261907]⟩,⟨2,0x11646fb82daa811b840,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13602013801370133022e08]⟩,⟨2,0xea41019c12d4093a7c8,0x1102111000,[.raw 2 0x3f5f57f 10 0x1350201380131012e06]⟩,⟨2,0x48bb89b87530fea038,0x100102110100,[.raw 2 0x37df5df 21 0x193b19361932192e012b0126320d01390133013006]⟩,⟨2,0x9ad5d967955b59d6ca8,0x1101210001,[.raw 2 0x3f5ddfd 16 0x1360133012e0601380137012e022208]⟩,⟨2,0xab1baf7ecdbc5c92bba8,0x121001010011,[.raw 2 0x377ddf5 6 0x13c02013d02]⟩,⟨2,0x115831be6e08a5157230,0x2101111000,[.raw 2 0x3fdd57f 10 0x1350201340131012c06]⟩,⟨2,0xab5a351b1b6bca5d208,0x101001210011,[.raw 2 0x377ddf5 32 0x6e3c553b28367d32552d7d2c092b6e236e22181c1c1a2819321202cf1b013d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3491.length) := [(0x1a1290054341b28097d0,13,13),(0x63a469cb7785f8df2e28,13,55),(0x503f8dbb5c80aad06ed8,13,58),(0x9fe1a396041f3dd23d88,14,48),(0xa097c8c0a59763462e38,14,57),(0xc938127a924f000b79b0,15,50),(0x88d175a4d40a82bf63e8,16,50),(0x13864a3c0246d6d9ed80,16,57),(0x32a08a456cef7a7c28,17,43),(0x2e037992dc3be8209ae8,17,55),(0x14fb2f3a8f14997b23a,18,43),(0x5b579fac5cbdc14af8f0,18,48),(0x228941a5323c66e0f30,18,56),(0xbd81f0378c9bf1f8fd0,19,51),(0x8711ed435de4671ea32,20,43),(0x737f82216e1020041098,20,50),(0x456e0b850b4a9d6b6570,22,35),(0x745c466ab1e42a3bed8,22,43),(0x835b8246f31a5025e990,22,44),(0x1d3a276792aa9b9663b0,22,45),(0x45eb38b2f8d697b65a20,22,61),(0x7308262c6606dffbf9e0,23,45),(0x62c50d719589a40322e8,23,50),(0x1b3f441849a3725f55788,23,51),(0x7ebc491ee1d8a771818,24,43),(0x1f0f9a954a3023e061d0,25,35),(0x79a7708b5dc1e8343d0,25,51),(0xcbbee116705202c160,25,58),(0x19bee9f72d7da5e53b20,26,45),(0x79ade85c4cd303dc7fc8,26,50),(0xaca7f7258c4b41255ac8,26,51),(0x15e0a8406c146eccf38,26,58),(0x801eb5888e215b3e070,28,43),(0xf4198f0d9b1b1f329ad0,28,51),(0x4f72aa3f72da2b0cb628,30,50),(0x5f2e2a1e90787420bbd0,31,34),(0x37105a702a70202af9f0,31,35),(0xc4ef1f2df5edc681118,31,43),(0x497fc069e40a544883d0,31,50),(0x80ef218e3e8b6a1293d8,31,61),(0x43504bb6da70e9ffb840,32,36),(0xb84de46931ab5a2f1350,32,45),(0x15ce291d5589c70303998,32,51),(0x2ea116eabb138a428fb8,33,45),(0x1530b392ef7129361e680,33,50),(0x534fb591e0aee35ef8,35,41),(0x97895d460f694201f70,35,42),(0x25ef35310c5821f217b80,35,48),(0xb79c3849ffbfdc4eb4,38,43),(0x1ffd269b9bb3e35f0070,38,50),(0x4ab6b996620d6aad9f0,38,57),(0x1558cf9a9e2e965fc5f,39,43),(0x194311a0ca513aeb4d8,39,57),(0x2635b6c67df5e01cf7334,40,45),(0x1082e967916ab6bbf5a8,41,51),(0x1547e9172e3de28b714,42,43),(0xb8bb222764bd773b388,42,46),(0x108b4e0bfd3336144e8c,42,50),(0x1d4b831e7442ae132c0b,43,51),(0x92a66974a34b9d1b9b0,43,52),(0xdd84213c105f0e14888,43,61),(0x290f525d2b1795bab77a8,44,61),(0x41a6ecc91cee618f6578,45,48),(0x2415620490a4c24fdd2c,45,49),(0x115f14f4f6bb7602310c,45,58),(0x577bf8a6ff1c2bc96184,48,48),(0x197ae9fff7b65d97fc5dc,52,52),(0x132ddd23419d2698f321c,54,54),(0x671e3d22d8a3d38b8c94,56,56),(0x6c09fbc50f295f21c7c,57,57),(0xa733d89693817c878454,60,60),(0x594b947f51b96715f4778,61,61)]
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
theorem conclusion : AffineWireTree.Solves t3491 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3491

namespace W113Vega13.C04.N3492
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3492
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3492.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x10c6bbf45170fbdf12942,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013402]⟩,⟨2,0x5235101fed639131c7b12,0x112011000011,[.raw 2 0x35f5ff5 11 0x12c021933012b01261907]⟩,⟨2,0x12433caca88d1a56aa728,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402012c02]⟩,⟨2,0x1aa4a8aba29acbbb9a678,0x2100100111100,[.raw 2 0x37df55f 6 0x13402013002]⟩,⟨2,0x1a80e4b019b3618cff164,0x1110012000111,[.raw 2 0x15f7fd5 10 0x1380131012e06013502]⟩,⟨2,0x69671f260deafbacfc10,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x7e4f6a8f37b2acf1448e,0x110012001111,[.raw 2 0x35f7f55 12 0x12e02030401380136013106]⟩,⟨2,0x5411664f819576394d1c,0x110011000211,[.raw 2 0x35f5ff5 11 0x12e021933012b01261907]⟩,⟨2,0x617ca68b8fc72080220ee,0x110201000110,[.raw 2 0x35fdfd7 13 0x193a012b012619070133020704]⟩,⟨2,0x12eb5dd96ad8102141cc2,0x1011012000011,[.raw 2 0x1d77ff5 11 0x130021932012b01261907]⟩,⟨2,0x9c40e27173817db0bd34,0x1110210001111,[.raw 2 0x15f7f55 12 0x1370224020b020008013602]⟩,⟨2,0x27b2bbfe2c74d053474a6,0x100102111100,[.raw 2 0x37df55f 11 0x1932012b01261907013002]⟩,⟨2,0x1a3a7e7717868ceb95cbc,0x1012010000111,[.raw 2 0x1df7fd5 23 0x1310214350f341432282d012b081c08180a12020f3c13]⟩,⟨2,0x10bd714c139655aac99fc,0x1112010000111,[.raw 2 0x15f7fd5 8 0x131020b04013502]⟩,⟨2,0x45f137f21687683dc4a5a,0x110101000021,[.raw 2 0x35ddffd 23 0x13a02193819371935192d022b01290126281a0a0f6413]⟩,⟨2,0x4fc0ccb177020dc8cc01e,0x110201000011,[.raw 2 0x35fdff5 24 0x13a02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x3118db9c1c73037d2613e,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a0229032614210a1f1e1a66180a140a12029813013a02]⟩,⟨2,0x5409f7f902bdcb83d1840,0x11011000211,[.raw 2 0x3d75ff5 10 0x1350131012e06013402]⟩,⟨2,0xa94c5aec5b055883216,0x1101210001,[.raw 2 0x3f5ddfd 14 0x13602000401380137012e022208]⟩,⟨2,0x2976897d44c5e0e24706c,0x1001010110120,[.raw 2 0x1f775df 25 0xd2b0729012602ac230a1a78183c0d02c50f013a0139013306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3492.length) := [(0x636d7170bf445d9a70504,13,13),(0x151726e5fb07fc08dbf98,13,33),(0x7118d5f3af4391b7f25e,13,43),(0x9a7b832c6ea4142276700,13,50),(0x9849278bd8fad6c1c6b0,13,51),(0x3c37762a073ba7ca19e8,14,43),(0x720e8e31e3cfa3c6c1580,15,15),(0x17127f4ad2b36f005c5c4,15,32),(0x45a04cd508324b979248,15,33),(0x88c70e26acc8e077dbec8,16,46),(0x977f9bf7d8841c3900de,18,52),(0xadba53a8ccbe5801b4660,18,56),(0x900ac736a5f76e1dbea02,18,57),(0xa646b76e5a4644909f618,21,35),(0x107ae4023b393ef6467dd0,22,46),(0x5b502ca0af98bcf4bfc26,23,49),(0xa6a5c0b8ec1cf9ecb8ce4,23,58),(0x2d2ee25a68fdd37b59134,24,24),(0x14e929397c832b7e81948,24,49),(0x1cbc340ada4cf1ba25928,25,29),(0x8ee6a7d982e5c6a3711b4,25,32),(0x11fc470892008b7529eb4,25,35),(0xd48c2be4a31eecd83c7c8,25,48),(0xca3b92ef32b822728d10,25,49),(0xe15eac4939dcb1ef7fede,25,51),(0x168a8631da455812f6a814,25,55),(0x24e6bf03617530a796df8,25,58),(0x1a5683e27db2aa1dac8108,26,35),(0x2d23f9e71a0c37c072a6,26,55),(0x884d463b7d3c762655958,27,45),(0x178aed78517e4f21ccee6,27,58),(0x248bbdd840c011a78aed0,28,45),(0xf6fdb98c6fb59b8443bae,28,50),(0x9dd5ccc411958d876ecb0,28,57),(0x5edb4b4736954fe613532,29,45),(0xc12055a5a18991e4a2ce6,29,50),(0x95edaa8d3ee65197d9a2,30,55),(0x402c3fecc2aba0c66520c,31,34),(0x139564019181d237a6dd64,31,49),(0x9035c84f2340f8e62a32,31,51),(0x31649a3cfbd2fe2cc6c30,31,55),(0x1ee4b9ab3fed609c397028,32,36),(0x3a077ece02f1bd5072de,32,43),(0xc80b7c55d6a3c2c928594,32,57),(0xc57988e3e327f0dc7d968,33,34),(0x255c9f70538a375d365d7c,33,35),(0x755f0195d740f9aefc4a,33,45),(0x13ee823d93a147324dc84c,33,55),(0x2fd2ab9a1be55783ba8136,33,58),(0x18a29472c048d67e6b088,34,38),(0xbbb1d06d4c0e11b75f7c,35,38),(0x2a3c7e0e9672364ad760,35,39),(0x4a03d8655a331199ea9b6,35,41),(0x27f6183c75c903e881284,35,43),(0x817d09a2602521b57a65,38,45),(0x23729f3fe6c06aa990d2d,38,51),(0x1bd8e4c43127216310fc5,38,55),(0x1c86dcafa0e6395683fea,38,58),(0x22966e0ab369a001fc2c,39,57),(0x19396b136ef9528370080,41,49),(0x14057da4f86187059a890,41,58),(0x13356668895ecd6ff668,42,49),(0xb8829caa1dfa65855624,42,58),(0x6b9f74c68ad161befdf,43,43),(0x19bed4240216b1a7b5acb,43,45),(0x39280d3304ed399ac4f38,43,52),(0xc785826b5ac99e342607,43,55),(0x182578c10e275a1320688,43,56),(0x209c7de0fadda4d0a7058,43,58),(0x164d1b43e2a7d448b34d09,54,54),(0x9fd30af5f000de90dd1f2,55,57),(0xcae7a7ad5cf053bcaf5ef,56,56)]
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
theorem conclusion : AffineWireTree.Solves t3492 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3492

namespace W113Vega13.C04.N3495
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3495
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3495.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x187b32051061a6158b18,0x1011010000211,[.raw 2 0x1d77ff5 11 0x131021932012b01261907]⟩,⟨2,0xb6dee5a374e107ac8c90,0x1001020110001,[.raw 2 0x1f7f5fd 27 0x13b0139012e06193819371935192d022b01290126281f0a0f6413]⟩,⟨2,0x5ce0125175c4b93fba30,0x1001010120001,[.raw 2 0x1f777fd 27 0x13b0139012e06193819371935192d022b0129012628210a0f6413]⟩,⟨2,0x26287723eb430c2c1068,0x11011000211,[.raw 2 0x3d75ff5 15 0x13701360131022e0128020b013402]⟩,⟨2,0x12720ef16e9aed513648,0x111021000011,[.raw 2 0x357dff5 25 0x12c02283b14341431142e012b5024082008180a17020f4115]⟩,⟨2,0x3b825306f7bcab7d7450,0x1001100120001,[.raw 2 0x1f5f7fd 28 0x1390203903b102b01260a2101a02001a01f0a1e0a1a01aa0d03a913]⟩,⟨2,0x78df9da712384e29c9b8,0x2001100110001,[.raw 2 0x3f5f5fd 10 0x1390201380137012e06]⟩,⟨2,0x2cba88e86ae1c3c93200,0x1001200110001,[.raw 2 0x1f7f5fd 23 0x13902193819371935192d022b01290126281f0a0f6413]⟩,⟨2,0x2114c7313f9c52cdc9b38,0x1001010200110,[.raw 2 0x1f77fd7 13 0x193b012b012a19070132020a04]⟩,⟨2,0x292c81336a05cced6930,0x11010200111,[.raw 2 0x3d77fd5 27 0x193b373632313c2e012b6e220a1f021d0a1c02180e165517013802]⟩,⟨2,0xd4c2b4df98038078dcf8,0x100102111100,[.raw 2 0x37df55f 11 0x1932012b01261907013002]⟩,⟨2,0x38f684ad124469db6e80,0x1100100111200,[.raw 2 0x17df57f 15 0x13402013701360131022e0128020b]⟩,⟨2,0x6e6e81bed7d96085d610,0x1201110001,[.raw 2 0x3f7d5fd 17 0x1390136012e0128020901370224020b06]⟩,⟨2,0x348c1a66891e637f2500,0x1000120111100,[.raw 2 0x1fdf55f 25 0x283b14341431142e012b5024082008180a17020f4115012c02]⟩,⟨2,0x419daded0a04c23fbd30,0x1101210001,[.raw 2 0x3f5ddfd 19 0x1390136012e0128020901380137012e022208]⟩,⟨2,0x4611aac02c4758c5ddc8,0x1010010201110,[.raw 2 0x1df7f57 38 0x137022402230602de3a04a639058a327d2e03a92d0c2b022a3220141d461c781b781207b619]⟩,⟨2,0x201f5410497c5367bb98,0x1100101211000,[.raw 2 0x17ddd7f 27 0x13802193b373632313c2e012b6e220a1f021d0a1c02180e165517]⟩,⟨2,0x48ed3938ea4b103cdd20,0x1011011000021,[.raw 2 0x1d75ffd 29 0x13002373b05345a32052d072b181d0c1c021a0c1818100c0f320b7819]⟩,⟨2,0x1fe85fc6682dd881ff0,0x11211000011,[.raw 2 0x3d75ff5 25 0x53b05390a3605310530052d0a24061f021d02160f15013402]⟩,⟨2,0xf438fcd865629804f20,0x1110210000110,[.raw 2 0x15f7fd7 12 0x1340131012d022408012802]⟩,⟨2,0x6e997fbfcc6d816cede8,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x62d490e4542cfc9d9700,0x1021110001,[.raw 2 0x3f7d5fd 19 0x23b01390136032e0128020b01370224020b06]⟩,⟨2,0xd9047c74e76d4506090,0x1002010110001,[.raw 2 0x1ff75fd 33 0x13b0139012e06643901963719337d2d062b01273c20321f0a1d0a1b3c1201af17]⟩,⟨2,0x126f4c78155eb33a5a738,0x1001010211000,[.raw 2 0x1f77d7f 25 0x13b02193932321930192e022b022a14200a1d0a160a104b15]⟩,⟨2,0x52009369d9ff85f8dff0,0x1111011000020,[.raw 2 0x1575fff 34 0x12d020c043c3b28391432142e052b41280182240182222221081f0a1a0816019619]⟩,⟨2,0x1baa81f8c7a9d58829d0,0x101021110001,[.raw 2 0x377d5fd 12 0x13a0132012c060137022404]⟩,⟨2,0x24c1a748997f574f0f10,0x111201000111,[.raw 2 0x357dfd5 36 0x3f4397d3701af2d122b0327642001961f1e1d501c1e1b321201820e048d19013b022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3495.length) := [(0x59007cb718c7d638e020,13,13),(0x15e1015388a6f12cbbd80,13,14),(0x9bd8677e6f2fa60086c0,13,18),(0x195356bea92e99612c930,15,16),(0xbaab06fa5af32ffb6870,15,22),(0xd71686d81165a0c0710,15,33),(0x338b18d453557bfd01e,15,43),(0x42fcb3b98110ddb00330,16,24),(0x853d8e09663f549480,16,31),(0x59007cb718c7d638e020,16,33),(0x656886d65d7b2a59000,17,43),(0x1013fc031d4eecf7923b0,18,18),(0xd408a972b0eb828104a8,18,52),(0x126b7fc9b7ff835e587e,19,43),(0x37f466681fa631920440,22,24),(0x6729206edc64d9f46250,22,25),(0x31b373aede8077903728,22,43),(0x96813d78d5444abf6f8,24,39),(0x101a09224c3e98b66bf10,25,29),(0x20e12855499ada882500,25,43),(0xbb866a9da3c7916cdcb0,25,55),(0x1ef8c26f0f4c1f576b9e8,25,57),(0x6b104d776424afbb530,26,57),(0x1822a9c46c2cbbb9de7e0,26,59),(0xd86af72cb95375e5e90,28,41),(0xe8f4dea9a8481ae1d270,29,32),(0x616d1579cf68709ab838,30,49),(0x448b40b83025db789ea8,30,57),(0x2dc9917c56ef0e5a0970,31,42),(0x37f466681fa631920440,32,32),(0x2dc3321e6da933768460,32,38),(0xdf7817b9239bc701a68,32,43),(0x960f38c6edf2d37b8280,34,38),(0xfa2154f93e1e28ea8500,35,38),(0xa5f5a15fd981a9a785b8,36,38),(0x527dc38a22a5acee99a8,36,39),(0xae1780c069b59a3f3c78,36,42),(0x77ad681dde18f6ccb08,38,45),(0x54fc88a135316ec36a90,38,48),(0xa3534ebe77aa908a0f00,38,50),(0x3cdc0dcdde04d80c5e40,38,56),(0x7dcc9d074467c91b04e0,38,57),(0x8087b66df8d1f847234,39,43),(0x674ad3d9a9516a8d6c8c,39,45),(0x17f0a80257835dea92d8,39,49),(0xbec6298d2535d4c450c,39,54),(0x5261de894a6dd574e38,39,55),(0x8830a4bba63e5b896a6c,39,59),(0x9443b101d44efd05d31,41,43),(0x1eee709169f525e21e98,41,45),(0xc19690d013628925644,41,48),(0x468ef5dd48ec95d4ee28,41,51),(0x7e77b5bebb8e95d4dc4,41,54),(0x245966de9f7c189ac864,41,55),(0x68f53b7e8db00fe6b724,41,57),(0x8756d4e75e19b40273a0,41,59),(0x6bc7dc069598ae6c42cc,42,45),(0x1328f93789b5d05db2a0,42,54),(0x16e5b524152bd2ac60f0,42,55),(0xae3f8059c5f551f2678,42,57),(0xce237def355b0c565e4,42,59),(0x209ffeabd2d085d29b0,43,43),(0xac201c998169cd6ff4c9,43,52),(0x1a4f2b9ee49d74207d88,43,56),(0x14cbca9b30779f5b00bc,43,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3495 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3495

namespace W113Vega13.C04.N3496
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3496
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3496.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,34977,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013402]⟩,⟨2,69127,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402012c02]⟩,⟨2,0x1b6a9,0x2100100111100,[.raw 2 0x37df55f 6 0x13402013002]⟩,⟨2,0x22af9,0x1011012000011,[.raw 2 0x1d77ff5 11 0x130021932012b01261907]⟩,⟨2,2468,0x1011012001011,[.raw 2 0x1d77f75 12 0x13002030401360134012e06]⟩,⟨2,0x21e1a,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013402]⟩,⟨2,0x20acd,0x110101000211,[.raw 2 0x35ddff5 8 0x13b02013a020304]⟩,⟨2,58545,0x110201000111,[.raw 2 0x35fdfd5 14 0x13b02013a0133012d022402030a]⟩,⟨2,0x234a5,0x1001010110200,[.raw 2 0x1f775ff 8 0x13a02013b020304]⟩,⟨2,509,0x1012010000111,[.raw 2 0x1df7fd5 23 0x1310205380f350f341432282d012b0a1c0a1808123c13]⟩,⟨2,34963,0x1112010000111,[.raw 2 0x15f7fd5 8 0x131020b04013502]⟩,⟨2,7651,0x1001210110000,[.raw 2 0x1f775ff 14 0x13a0133012d022408013b020304]⟩,⟨2,3974,0x1001210111000,[.raw 2 0x1f7757f 14 0x13a0133012d022402030a013b02]⟩,⟨2,77091,0x1201110000,[.raw 2 0x3f7d5ff 14 0x1360201370133012e0224020b0a]⟩,⟨2,30756,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13602012e020c020306]⟩,⟨2,8405,0x1110012001111,[.raw 2 0x15f7f55 10 0x12e020c020306013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3496.length) := [(2385,0,0),(4884,0,1),(4781,0,2),(4777,0,3),(4781,0,4),(4802,0,5),(4745,0,6),(4733,0,7),(4786,0,8),(4768,0,9),(4737,0,10),(4964,0,11),(4951,0,12),(2417,1,1),(4983,1,2),(4719,1,3),(4981,1,4),(4732,1,5),(4865,1,6),(4963,1,7),(4818,1,8),(4928,1,9),(5097,1,10),(4226,1,11),(4243,1,12),(2485,2,2),(4748,2,3),(4484,2,4),(4635,2,5),(4718,2,6),(4712,2,7),(4705,2,8),(4845,2,9),(4632,2,10),(5203,2,11),(5220,2,12),(2435,3,3),(4830,3,4),(4813,3,5),(4798,3,6),(4840,3,7),(4789,3,8),(4799,3,9),(4808,3,10),(4773,3,11),(4834,3,12),(31800,3,19),(3036,4,4),(4599,4,5),(4678,4,6),(4832,4,7),(4607,4,8),(4523,4,9),(5484,4,10),(4363,4,11),(4376,4,12),(0x1be01b,4,35),(0x63be6,4,36),(0x1f804c,4,45),(2410,5,5),(4830,5,6),(4713,5,7),(4819,5,8),(4777,5,9),(4613,5,10),(5251,5,11),(5171,5,12),(2352,6,6),(4666,6,7),(4773,6,8),(4758,6,9),(4576,6,10),(5235,6,11),(5218,6,12),(2301,7,7),(4683,7,8),(4671,7,9),(4670,7,10),(5377,7,11),(5380,7,12),(0x44690,7,36),(2393,8,8),(4766,8,9),(4580,8,10),(5186,8,11),(5209,8,12),(2369,9,9),(4574,9,10),(5175,9,11),(5147,9,12),(2540,10,10),(4991,10,11),(4976,10,12),(0x4d8735,10,35),(0xa6e23e,10,36),(1619,11,11),(3325,11,12),(1679,12,12),(0x18c61,13,13),(90614,13,51),(0x1e346,13,55),(14607,14,43),(0x190b7,15,35),(0x1a047,15,55),(7536,17,43),(0x4a34f,18,50),(11739,19,43),(0x1e84b,19,50),(0x3725e,20,35),(0x23223,20,55),(5646,21,43),(0x6f817,21,50),(32287,22,55),(0x6bc86,23,34),(2208,23,36),(0x1a8a5,23,51),(0x31a73,23,57),(0x35e3b,24,55),(0x53565,25,35),(0x3229e,25,36),(1107,25,43),(0x7ce05,25,51),(0xa3f78,25,55),(0x54510,25,57),(0x49ce1,26,35),(0x46a1d,26,36),(0x479d1,28,55),(0x81a80,29,50),(44403,31,31),(54522,32,35),(13646,32,43),(0x44963,32,50),(0x1cd9e,32,51),(0x51292,32,57),(0xbffe3,33,35),(0x28143,33,57),(0x1e6b1d,34,46),(0x11d3a8,34,58),(16769,35,43),(0x6f04e,36,36),(0x4185c,36,40),(0x95078,36,46),(2378,37,43),(56381,37,55),(0x133c9f,40,45),(2272,41,55),(457,43,54),(3981,43,56),(1601,43,58),(0x43a17,44,46),(0x1b3333,44,48),(0x1019e8,45,46),(0x17e5bd,45,53),(0x2790c7,45,58),(0x108690,46,48),(0x5fe2d,46,57),(8659,48,48),(0x6cd52,48,49),(0x9e7f8,51,58),(0xc6898,53,57),(0x77d93,55,58),(0x61858,56,57),(0x1e9e93,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(728,![2,-11,9,0,-40,9,7,2,9,9,-20,8,7]),(783,![4,-14,8,0,-5,9,10,15,9,9,8,-40,-38]),(0x2e798,![0,0,0,0,0,1,-4,1,1,1,0,3,-2])]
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
theorem conclusion : AffineWireTree.Solves t3496 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3496

namespace W113Vega13.C04.N3497
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3497
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3497.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x179b041116a32bd567066,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013402]⟩,⟨2,0x17430a2c0e75661fa2406,0x112011000011,[.raw 2 0x35f5ff5 11 0x12c021933012b01261907]⟩,⟨2,0x5c168d718f76d0ff6822,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402012c02]⟩,⟨2,0x11fd0b9a9ef8c47587204,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1933012b01261907012c02]⟩,⟨2,0x25faca24ff5bca498d58,0x1011012000011,[.raw 2 0x1d77ff5 11 0x130021932012b01261907]⟩,⟨2,0x1650f6176c7820c193a2c,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013402]⟩,⟨2,0x91abd5baccd9d348acae,0x2100100111100,[.raw 2 0x37df55f 6 0x13402013002]⟩,⟨2,0x3385020f7e9e1180fb86,0x110011000211,[.raw 2 0x35f5ff5 11 0x12e021933012b01261907]⟩,⟨2,0x2f8cf53e5783277f42524,0x110201001110,[.raw 2 0x35fdf57 13 0x193a012b012619070139020704]⟩,⟨2,0x91a6f68ca2d58c023300,0x1110210001111,[.raw 2 0x15f7f55 12 0x13a01340131020708013602]⟩,⟨2,0x14e0c6f5ac787997e3eda,0x1001010110120,[.raw 2 0x1f775df 21 0xd2b0729012602ac230a1a78183c0d02c50f013a02]⟩,⟨2,0x12cffc2732cb5b1b26a0,0x1112010000111,[.raw 2 0x15f7fd5 8 0x131020b04013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3497.length) := [(0x28486c61cca974b5833a4,4,15),(0x1ae19fcb3b718c87d3590,4,32),(0x1e850e8adbf2b42c674d0,13,13),(0x2f4c54b2c729dd12266c,13,32),(0xa7d74539705905317512c,13,35),(0x3ee820dce188dec69fea,13,43),(0x50f4a98b221516d29afc,14,43),(0x10cb175e276afee00db52,14,50),(0x25a771325e33df5c08924,14,57),(0x399d6362a2d1a1f03e8fc,14,58),(0x8ef7ebae8a95cbab08a80,15,36),(0x3639fd6cf2df2ec41420e,15,49),(0x45f8a5943dde3a30f8a94,15,55),(0x302f5297da1c0e7bac110,15,57),(0x3013f3660a12d1e570a,16,43),(0x16b92a5f774e947d41768,16,46),(0x232f1e4c65ba65327cf14,17,57),(0x27b701882339908c53340,17,58),(0x5932e385c0847cc8ae356,18,52),(0x28b0c342c6eec972052fa,20,46),(0x32c2f932f35eaf57e8b28,21,35),(0xac5012ec305e0b1114a4,22,35),(0x28dad165c1d1366087f28,22,36),(0x120878c028aebfaa2dafc,22,46),(0x3e5c490c3ca9a746b1616,23,45),(0x772e3ac97fba361ae66c,23,55),(0x58c7145abd64d6fd1e458,23,57),(0x17b7513e9c80e25404bac,24,24),(0x7a0a352a11e0d13a9a74,24,34),(0x4128804574d4b2a346f72,24,49),(0xed8737d1b66463de5c2c,24,55),(0x2a2fa2a0b9bf3d59157a0,25,32),(0xc2effac2c5d68b4c020,25,45),(0x1f47be118e44a2a360316,25,49),(0x499ba5a48e7a4c769e44e,25,55),(0x7b5b2b4ee09957b525990,25,57),(0x37d4642b7fb0e5104925c,25,58),(0x5e45f612e9f58e4f08358,26,34),(0x75dec93e5cc59566ada0,26,57),(0x10dc2f55bcccf85579e7a,27,45),(0x6e364c706d218541c1f00,29,36),(0x5cc1a75ed295d0fe6fef8,29,45),(0xec1b59984d1ca0238f80,30,55),(0x8f87ab7ef814762f984d8,31,34),(0x8ea6646ab33685f8463e,31,45),(0x5ea99158556c50719bc10,31,49),(0x1921db6700e4b24828f8e,31,57),(0x1ae503cb14d3b03171b4,32,34),(0x54bc91bc96a07af24ac14,32,35),(0xdcc8de7afed802f9ee55c,32,36),(0x26ac95b31b6149039f58,32,43),(0x1defa84832ec88ff69cf8,32,55),(0x30ae6bccff824502257c,32,58),(0x2e49fdde91c90fb5896b0,33,35),(0x47ee3d82e404d9ce4d328,33,36),(0x1ace774c583e9f03e5d04,33,45),(0x3f199859d3f32b018163a,33,57),(0x62f648e3f8d4a44cd0ac2,33,58),(0x158c6f76268fdb12be93a,35,38),(0x14b7a074d47fbb7a597c0,35,41),(0xe6413026cf629dfb88aa,35,43),(0x10a895b281657a804e10,36,41),(0x418f2dcd4757d81f437d,38,45),(0x7bb267b655ca3e1040d7,38,57),(0xbaf26f4da040822e21c9,38,58),(0x568324516dcd5439120,39,43),(0x6924857165730a810503,41,46),(0x21d16525ddb2ee7474d8,42,57),(0xa9e0007c96ae3097ee4,43,43),(0x21d60f41ce7a5d4742dc,43,45),(0x86165ae83b6d7200050,43,48),(0x65ad173e4c79e5ad4f67,43,55),(0xd1cb21895c1357e2c62e,43,56),(0xd92f4c764d244e3e759d,43,57),(0x30b7f87ce3f8353ca27f,43,58),(0x120b3df35fe150393760b8,48,48),(0xad63502915228333bd31c,49,50),(0x7623a07a830b30de4748,52,52),(0x6f5ea6dfb550ef1058075,54,54),(0x2f10413bc9795b212b86a,56,56)]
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
theorem conclusion : AffineWireTree.Solves t3497 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3497

namespace W113Vega13.C04.N3500
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3500
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3500.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xd9d9ac3bef932bd08908d0,0x11011000211,[.raw 2 0x3d75ff5 19 0x193919363231322e012b192801264b0f013402]⟩,⟨2,0x8c87095a093e9a7df42b18,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013402]⟩,⟨2,0xc89557828de0313f22ffbc,0x111021000011,[.raw 2 0x357dff5 12 0x12c02013901380134022408]⟩,⟨2,0xb59e5b5c4c1f42cf0952e8,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402012c02]⟩,⟨2,0xb1055239f1a50b6c01fa30,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1933012b01261907012c02]⟩,⟨2,0x11bb3207a870bb1306a3d10,0x1011012000011,[.raw 2 0x1d77ff5 11 0x130021932012b01261907]⟩,⟨2,0x4f0cc4e18b3418e2b11630,0x100102111100,[.raw 2 0x37df55f 11 0x1932012b01261907013002]⟩,⟨2,0x38a85731233d44627b7684,0x1110012001111,[.raw 2 0x15f7f55 12 0x13902340130012e08013602]⟩,⟨2,0x521ddabcea17417331d824,0x1102111000,[.raw 2 0x3f5f57f 10 0x1350201340130012e06]⟩,⟨2,0xfb7d7526e65488e59996c,0x1101210000,[.raw 2 0x3f5ddff 14 0x13602013902340130012e02220a]⟩,⟨2,0x7b2d028b7699584c220c64,0x1112010000111,[.raw 2 0x15f7fd5 10 0x1340131012c06013502]⟩,⟨2,0x80d1d8da7d378c99f970,0x1012010000111,[.raw 2 0x1df7fd5 23 0x1310214350f341432282d012b081c08180a12020f3c13]⟩,⟨2,0x2cef714948cb5cb2a4dd38,0x1012010001111,[.raw 2 0x1df7f55 36 0x13901340131061938323750364b340f33642d012b0a22021d0a1c0a1b02180e1201a01b]⟩,⟨2,0x83c1c9479525c490a96f44,0x1201110000,[.raw 2 0x3f7d5ff 14 0x13602013902340131012c02240a]⟩,⟨2,0x271add1d2e794817a1c938,0x1201110001,[.raw 2 0x3f7d5fd 21 0x1370136013101280209013902340131012d02240a]⟩,⟨2,0x424575eec8dc56b0b6538,0x1101210001,[.raw 2 0x3f5ddfd 23 0x1370136013101280209013902340131012d022402230c]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3500.length) := [(0x19124d3c2fa96d822f4a0b8,13,13),(0x9f3fa8b606339bac0fb5d0,13,16),(0xccef2087659d621fcbe6c8,13,34),(0x129a07d0e6bea47651b3f38,13,36),(0x89aec3a044dc4fe27b9e0,13,48),(0x269b302c9d957b7c5f5818,14,14),(0x16e2ebd76ba1635311100e0,15,15),(0xc3a1c710d4b4f353ad260,15,29),(0x8e46c9fd4edec7fc1b64fd8,15,34),(0xcfdfb35e26787d306083108,15,36),(0x332b5cf18d7ea21e532748,15,43),(0x3492248b057b07d8fb6a0b8,15,51),(0x58bb45847fbac861d45764,15,57),(0x3205bcecb4a5724363268,16,43),(0x373a6d525a78e71dc6e874,18,43),(0x1a034f4409fd612234e3408,18,45),(0x46d66d84272e6894a4cacc8,18,52),(0x2175070470af5ba0d0614c,19,43),(0x2eabda0e456ebe2b3d20b0,20,43),(0x2252a15c443f52d2799a5bc,20,55),(0x12838db231c41d708ddb24,22,55),(0x957959014462d234a70ab4,23,49),(0x61458b12dbbb03bc4d64648,23,51),(0x1376a24ef9c61c93a2d588,24,24),(0x376115d43f4501649356b8,24,43),(0x4adce6253fcddbbba12ccbc,24,45),(0x3c81d590a8ef03c923a36a4,24,51),(0x1692e37baf3353b6d5e8ad8,24,57),(0x23c2b3baf0fd5fae163c138,25,49),(0x42d9f8af4f36f48a3d9c6ec,25,51),(0x4022cb897a9f9ec3da8f9d0,26,34),(0x15d6321bdaaecce312c6fe0,26,36),(0x1266940931efac4e739d8dc,26,45),(0x3a04666001640c95a17550,26,57),(0x947ebb03c2e131dc121c34,27,45),(0x917a7f2107c1a0fa8c7a6,28,43),(0x2892d3717a10f70870e6384,28,50),(0x4368b21a779382ab65a69c,28,55),(0x3988532ea7e26a99b2a38c,28,57),(0x36fcd0e18059f16170f630,29,35),(0x62d21cc6ac2b586a54fd50,29,36),(0x3c2d06f8641a5165ac7e,29,43),(0x15526ddae6a2a3691d1b400,29,45),(0x25663528976c7bd188030f8,29,50),(0x4869cdb539e330ca58e2518,29,55),(0x30a895c5706f47711715d4,29,56),(0xe4fe00af914f9aecce70d8,30,51),(0x2e42a60b4644345f0811718,30,57),(0x50a8ef7160f0af1477620ac,31,49),(0x1d4c5363cec4905fb949cac,31,51),(0x1e6c70ec817e1a9e4ff05d8,32,35),(0x42edf491b10a1e2ac2c3758,32,36),(0x9d048464bb6d7f7bc8c0e,32,43),(0x580711545dff130df4422c,32,57),(0x3b58de5d7dff8dad13bb990,33,35),(0x532cae55cf64bb0d0b603e8,33,36),(0x2575fb6d059be35de7d1f6,33,43),(0x4361d4b23e565c27d0f90c8,33,57),(0x2627a28d71e2dae859d194,34,41),(0xd46f4342663003359723c,35,41),(0x69244680f09263b4ab4d30,36,41),(0x8e96c4920aa237e289fec,38,51),(0x1b784658c99f02e4d2bb8,38,55),(0x64e9a5da7e943492eb797e,38,57),(0x18f16e5d02151c68d7bcd,39,43),(0x1984636701db1c6175ef64,39,55),(0x1d1ac1a533c13ba95f43c,41,43),(0x21ded8e2b5ad48f4257b44,41,56),(0xb03b5cd56f05715aa87362,41,57),(0x9529813f74cd7f205889,42,43),(0x3ac27b5f1a5369c7a8872c,42,55),(0x1c1f82d2a25adad635a52c,42,56),(0x6308ffe63878675864773c2,45,55),(0x38e44381233a8ab7fa0a81c,48,48),(0x1bd0fd313b8d10a8a591bd0,54,54),(0x3c924dbf65418a0875cf8c,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3500 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3500

namespace W113Vega13.C04.N3503
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3503
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3503.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,61085,0x111021001011,[.raw 2 0x357df75 10 0x12c0203040138022404]⟩,⟨2,66066,0x1000120110100,[.raw 2 0x1fdf5df 10 0x138022404012c020304]⟩,⟨2,0x3a9cf,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1380224020306012c02]⟩,⟨2,28105,0x1200100110100,[.raw 2 0x1fdf5df 8 0x13902012c020304]⟩,⟨2,0x26a15,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402012c02]⟩,⟨2,45304,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013402]⟩,⟨2,12420,0x2011011001011,[.raw 2 0x3d75f75 8 0x130020304013902]⟩,⟨2,19179,0x1011012000011,[.raw 2 0x1d77ff5 11 0x130021932012b01261907]⟩,⟨2,0x1f080,0x1012010000111,[.raw 2 0x1df7fd5 23 0x1310214350f341432282d012b081c08180a12020f3c13]⟩,⟨2,0x1ca84,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,20569,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013502]⟩,⟨2,10775,0x1110012001111,[.raw 2 0x15f7f55 10 0x12e020c020306013602]⟩,⟨2,38095,0x1101210000,[.raw 2 0x3f5ddff 12 0x13602012e0222020c020308]⟩,⟨2,55610,0x101001210011,[.raw 2 0x377ddf5 25 0x2d372d2d022b50230e1d041c121a02131012020d5a15013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3503.length) := [(434,0,0),(1196,0,1),(1270,0,2),(897,0,3),(928,0,4),(957,0,5),(992,0,6),(949,0,7),(912,0,8),(959,0,9),(895,0,10),(1058,0,11),(1094,0,12),(741,1,1),(1120,1,2),(1052,1,3),(1002,1,4),(738,1,5),(640,1,6),(825,1,7),(935,1,8),(795,1,9),(935,1,10),(458,1,11),(298,1,12),(343,2,2),(1184,2,3),(1200,2,4),(679,2,5),(930,2,6),(795,2,7),(740,2,8),(835,2,9),(659,2,10),(1074,2,11),(1160,2,12),(453,3,3),(893,3,4),(1030,3,5),(1021,3,6),(1019,3,7),(1005,3,8),(1026,3,9),(1021,3,10),(1010,3,11),(1014,3,12),(0xd2769,3,16),(60822,3,42),(0x24570,3,49),(388,4,4),(1287,4,5),(824,4,6),(1169,4,7),(1398,4,8),(1115,4,9),(1547,4,10),(342,4,11),(50,4,12),(0x37b2f,4,35),(0x23df2,4,36),(0x29afad,4,51),(525,5,5),(1151,5,6),(1101,5,7),(937,5,8),(1003,5,9),(991,5,10),(1316,5,11),(1480,5,12),(575,6,6),(1037,6,7),(1130,6,8),(1161,6,9),(1013,6,10),(1192,6,11),(1148,6,12),(40259,6,51),(575,7,7),(1077,7,8),(1049,7,9),(1164,7,10),(997,7,11),(1009,7,12),(398,8,8),(926,8,9),(900,8,10),(1381,8,11),(1576,8,12),(507,9,9),(904,9,10),(1357,9,11),(1488,9,12),(531,10,10),(1183,10,11),(1305,10,12),(0x2f8d3,10,56),(475,11,11),(732,11,12),(97749,11,43),(229,12,12),(0xa9db62,12,35),(0x67d14,13,35),(0x2080c,15,51),(23340,17,43),(0x1ec4d,17,51),(0x6bd30,18,55),(4441,21,43),(61419,23,35),(0x6fe45,23,51),(0x2448d,24,35),(0x58e60,25,51),(13747,26,43),(14365,27,43),(9588,28,43),(0xc4ec6,28,50),(296,30,43),(46565,30,51),(0x1bcd4,32,45),(94835,32,51),(0x34610,32,59),(0x4454a,33,34),(0xdf6ca,33,35),(0x279bfd,33,36),(0x6f3e9,33,58),(53678,33,59),(0x391ff0,34,34),(0x65ef8a,34,36),(0xe9258,34,49),(0x217b84,34,53),(0x50db0,34,54),(0xbe86d,34,56),(0x45912,34,59),(0x1028f1,35,36),(35904,35,43),(0xd5ec6,35,46),(0x86e3a,35,48),(0x16531f,35,56),(0x2b0db,35,58),(0x6b6d71,36,36),(0x16b6ac,36,49),(0x220bfb,36,53),(0x5ae97c,36,56),(778,38,43),(42187,38,51),(24084,40,43),(0xf590f,40,45),(1297,42,43),(4558,43,50),(54207,43,55),(0x20af9c,44,46),(0x12f780,45,46),(0xf0993,45,50),(57835,45,55),(0x120ad3,45,56),(0x7592e,46,49),(0x9e169,46,51),(0x1b61b9,46,59),(0x617cd,49,49),(34917,49,52),(0x3fbff,49,59),(0x4c559,50,55),(0x3d8c5,53,58),(0x10afe9,54,58),(26634,55,55),(0x620cd,55,56),(0x128cb6,56,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(736,![3,-15,16,0,-40,1,14,-15,0,12,-22,22,24]),(1381,![5,-16,10,0,-33,16,-2,1,24,15,17,-24,-40])]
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
theorem conclusion : AffineWireTree.Solves t3503 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3503

namespace W113Vega13.C04.N3504
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3504
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3504.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x9c31ab54152df3948,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013402]⟩,⟨2,0xf3d2801b82014cd20,0x2100100110100,[.raw 2 0x37df5df 8 0x139020130020304]⟩,⟨2,0x65c5047684d9734f2,0x1011012000011,[.raw 2 0x1d77ff5 11 0x130021932012b01261907]⟩,⟨2,0x7de4a7aa2f7656e32,0x1011012001011,[.raw 2 0x1d77f75 13 0x1300203041937012b01261907]⟩,⟨2,0x57212f991fb98815c,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201380224020306]⟩,⟨2,0x1accacb639e71a294c,0x100102111100,[.raw 2 0x37df55f 11 0x1932012b01261907013002]⟩,⟨2,0x28e44b9d994cd7ccd4,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1380224020306012c02]⟩,⟨2,0x83ee90b9aefa79c6e,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13302012e02]⟩,⟨2,0x1fc7015fd6f3ca64a,0x1001100211001,[.raw 2 0x1f5fd7d 40 0x1330202f73a01fa3802f73705a32e03a92d1b2b0c2a05290cc023782002c01e141901aa0f0eec1b]⟩,⟨2,0x934aad0af6e26644e,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x5ed3a9029c7dce84,0x110012001111,[.raw 2 0x35f7f55 15 0x12e020304013901360130012f0209]⟩,⟨2,0x4d6a40eb366c596f6,0x1012010000111,[.raw 2 0x1df7fd5 26 0x13102193b3235323432324b2d012b0127141c14180a12019615]⟩,⟨2,0x5598e68f295698ca4,0x1012010001111,[.raw 2 0x1df7f55 28 0x131020304193b3239323732364b2d012b0127141c14180a12019615]⟩,⟨2,0x888cdcdfd3ac7e20a,0x1112010000110,[.raw 2 0x15f7fd7 10 0x1340131012d06012802]⟩,⟨2,0xbd0370e01359cb7e,0x1112010000111,[.raw 2 0x15f7fd5 8 0x131020b04013502]⟩,⟨2,0xb895c21470eb44936,0x1011010200110,[.raw 2 0x1d77fd7 39 0x6b93a03903905a33802933103902d1b2b0b2a152906d222028e2003e01601a01411fc19013202]⟩,⟨2,0xa753c44a885622aea,0x110011000211,[.raw 2 0x35f5ff5 11 0x12e021933012b01261907]⟩,⟨2,0x23d2dd2bc36d9aa8,0x1201110000,[.raw 2 0x3f7d5ff 12 0x1360201310224020b020308]⟩,⟨2,0x6df003665cf948f44,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13602012e020c020306]⟩,⟨2,0xeaa1be40bfadbe1ec,0x1101211000,[.raw 2 0x3f5dd7f 10 0x13502012e0222020c06]⟩,⟨2,0xaf6a5196fc8febc9c,0x110211000110,[.raw 2 0x35f5fd7 29 0x1963a4b394b374b364b2d072b01290126641f1e1b3c0f02c517013302]⟩,⟨2,0x698a368debc3665f0,0x1101211001,[.raw 2 0x3f5dd7d 12 0x12802013a0134012e022208]⟩,⟨2,0x23703029dc89bf524,0x1101001010020,[.raw 2 0x177ddff 20 0x13b013a01340601350131012e0224022202030c]⟩,⟨2,0x497e9bd395ede5a0a0,0x101001020011,[.raw 2 0x377dff5 12 0x13b0201380224020a020308]⟩,⟨2,0x182314ffc697962d48,0x101001010021,[.raw 2 0x377ddfd 29 0x13b02193a0f35012b64240421042004190417141608140e100a0f5f19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3504.length) := [(0x4f05e1a5fa5fb40a6,3,39),(0xfbe9e9c5c1a419ae,3,41),(0x39b0c9d1697fbd91b0,13,35),(0x4c3e3ca53969936a16,13,50),(0x25db79995acbc39cb0,13,59),(0x10d6384bbb491ca61e,14,48),(0x4a4e2b925111c63154,14,58),(0x190d1585b56f06b270,15,55),(0x2b644c463d4aaa117c,16,50),(0x2d1d037dae07e98d44,17,51),(0x538e4c07e2c037e1e,17,55),(0x104d56f9d000b79728,18,43),(0xc10e39816be171b0a6,18,50),(0x299978f224e3eb385a,18,58),(0x3f5d509f9697bda320,22,40),(0xa15a42fe53b3ce580,22,43),(0xe46c3e86ae2c1b54e,22,46),(0x27bfd30e6953222f6a,22,49),(0x49ab9b8a9762efce04,22,54),(0x3f08f87f0929d4750a,23,49),(0x3c38d6a0a50f2bb380,24,36),(0x43baa0ecb0ff2f576,24,51),(0xb7cfe35c69c7d4460,25,45),(0x8ee48173b4b51d2f68,25,51),(0x9c9bd3fd05eceeb00,26,34),(0x84946bc4825a7107c0,27,35),(0x112f294c8d513b0fa80,27,36),(0x403ffcc39ac9bcbde0,27,49),(0x460293e0756dfa9e80,28,36),(0x2f740d693b87b9111c,28,46),(0x9c9bd3fd05eceeb00,29,35),(0x40cf446fe88fa97a04,29,50),(0x14fc7423d25a75ce9a,31,40),(0x7c66bf124428efb28,31,43),(0x215b322d6c7a655ae6,31,46),(0x41c4e427b2947f965e,31,54),(0xe71cea57ef860705a,33,55),(0x39d0239d9960a08ec,35,39),(0x31973d13993aa5a54,35,41),(0x15a699a695f31459404,35,44),(0xe1f5629f3fdeeb8dfc,36,45),(0x1e82d4174e7ece344b8,36,59),(0xf2f46ce8bcafca4,38,50),(0x27b1b4706dfb2abd6,38,51),(0x418e1a66e7e988d11,39,50),(0x1e59f7e188aeada1,41,50),(0x230d4d229f77e9e15,41,51),(0x272119a549050c788,42,46),(0xca6e927aecc492b6,42,49),(0x108165a665bb571ac,43,43),(0x2984ec63db199b542c,43,45),(0x7f59c045774e2cfa2,43,51),(0xc129a51a19262a9f1,43,55),(0x12d996815fc6877b0a,43,57),(0x24f6e8a9135d2914e,43,58),(0xe1341e0ed485e29b8a,45,48),(0x1b1d45196bcb36804e,45,56),(0xb21ac9390a82d7a88c,48,58),(0x85ba903933cfe3b4dc,48,59),(0x563d14d02d15396682,53,53),(0x171443c35d636334ff2,54,54),(0x3c923683648faf6c76,57,57),(0x11de16d28da8d087160,58,59),(0x111f00920ec37bbd2e4,59,59)]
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
theorem conclusion : AffineWireTree.Solves t3504 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3504

namespace W113Vega13.C04.N3507
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3507
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3507.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,59533,0x111021000011,[.raw 2 0x357dff5 12 0x12c02013b01380133022408]⟩,⟨2,12507,0x100120111100,[.raw 2 0x37df55f 16 0x13b013a01380133012d02240c013002]⟩,⟨2,0x3c1d4,0x2100100111100,[.raw 2 0x37df55f 6 0x13402013002]⟩,⟨2,0x1d7f9,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13b01380133022408012c02]⟩,⟨2,31275,0x1011012000011,[.raw 2 0x1d77ff5 11 0x130021932012b01261907]⟩,⟨2,33692,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,30686,0x1110012001111,[.raw 2 0x15f7f55 12 0x13b0133012e020c08013602]⟩,⟨2,57526,0x110021000111,[.raw 2 0x35fdfd5 14 0x12e02013b01380233012d02240a]⟩,⟨2,0x1a4cc,0x1012010000111,[.raw 2 0x1df7fd5 24 0x13102193c413a69352834502d012901270126101201aa13]⟩,⟨2,5160,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13602013b0133012e020c08]⟩,⟨2,10692,0x2101110000,[.raw 2 0x3fdd5ff 12 0x13602013b01330131020b08]⟩,⟨2,66493,0x1201110000,[.raw 2 0x3f7d5ff 14 0x13602013b013301310224020b0a]⟩,⟨2,24924,0x1101210000,[.raw 2 0x3f5ddff 14 0x13602013b0133012e0222020c0a]⟩,⟨2,1209,0x111001021011,[.raw 2 0x357df75 10 0x13c020a040138022404]⟩,⟨2,56890,0x101001011021,[.raw 2 0x377dd7d 25 0x13c02283623311930012b50241e230a22021510100a0f4115]⟩,⟨2,0x20ded,0x101001021011,[.raw 2 0x377df75 10 0x13c0201380224020a06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3507.length) := [(8853,0,0),(17744,0,1),(17755,0,2),(17684,0,3),(17756,0,4),(17670,0,5),(17634,0,6),(17647,0,7),(17653,0,8),(17644,0,9),(17657,0,10),(17662,0,11),(17671,0,12),(0x2c941,0,49),(8561,1,1),(17599,1,2),(17694,1,3),(16884,1,4),(17736,1,5),(18198,1,6),(17709,1,7),(18043,1,8),(18096,1,9),(17569,1,10),(18318,1,11),(18335,1,12),(8354,2,2),(17769,2,3),(18348,2,4),(17951,2,5),(17652,2,6),(18242,2,7),(17819,2,8),(17805,2,9),(18560,2,10),(17466,2,11),(17308,2,12),(8861,3,3),(17751,3,4),(17672,3,5),(17615,3,6),(17697,3,7),(17680,3,8),(17604,3,9),(17665,3,10),(17663,3,11),(17719,3,12),(0x2fa7c,3,13),(0xfb310,3,49),(69599,3,55),(8193,4,4),(17576,4,5),(18282,4,6),(17271,4,7),(17993,4,8),(17993,4,9),(16706,4,10),(18568,4,11),(18879,4,12),(0x6c72d,4,35),(0x3696cd,4,36),(0x2a692b,4,51),(8821,5,5),(17666,5,6),(17565,5,7),(17656,5,8),(17673,5,9),(17461,5,10),(17745,5,11),(17789,5,12),(0x3e15b3,5,36),(8691,6,6),(17779,6,7),(17485,6,8),(17477,6,9),(17966,6,10),(17240,6,11),(17161,6,12),(8714,7,7),(17694,7,8),(17659,7,9),(17238,7,10),(17913,7,11),(17986,7,12),(0x53d0b,7,49),(8760,8,8),(17492,8,9),(17762,8,10),(17410,8,11),(17404,8,12),(8771,9,9),(17790,9,10),(17421,9,11),(17371,9,12),(8449,10,10),(18218,10,11),(18376,10,12),(0x967b7,10,48),(0x1857e6,10,59),(8514,11,11),(16925,11,12),(8362,12,12),(0x13c677,12,55),(55881,13,59),(13818,14,43),(26139,14,55),(3493,17,43),(20696,18,43),(0x35925,18,55),(90397,22,32),(229,23,43),(39798,24,51),(0x2fe35,25,51),(0x59ed3,26,36),(0x4756c,27,36),(3480,27,43),(0x255b4,28,36),(0x3c6dd,28,55),(551,29,43),(0x1c55a,32,45),(0x64c23,32,55),(0x36b0d,33,45),(0x2f43e9,34,35),(0x4fd6f8,34,36),(0x2e14f5,34,49),(0x34f365,34,53),(0x3ed07,34,56),(0x28a36d,34,58),(0x87f05,34,59),(0xbf45d,35,45),(0x3a7b05,35,48),(0x22fb19,35,49),(0xb2a21,35,56),(0x28a2a4,35,60),(3890,36,41),(0xac76f,36,46),(0x1600e5,36,58),(0x2f97b0,36,60),(430,39,43),(0x61ca9,40,49),(1985,42,43),(998,43,43),(34719,43,45),(26905,43,54),(1081,43,55),(0x12cf9f,45,55),(0x117780,45,56),(0xc6d49,45,58),(0x115909,45,60),(0x78563,46,49),(0x1f70d,46,55),(0x213cf0,48,49),(0xf6cb4,48,54),(0x1b7a9c,48,55),(0x6f12f,48,56),(36146,51,51),(0x958d3,51,54),(0x7e096,51,56),(0xb35dd,51,60),(0xa8780,54,54),(0x1960a7,57,58),(0x2072a,57,59),(0x51d88,58,58),(0xdf6b3,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(269,![0,18,-22,0,40,5,-16,13,-8,-8,28,-25,-32]),(61113,![0,2,-2,0,3,-2,-1,-1,-2,-2,-1,3,4])]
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
theorem conclusion : AffineWireTree.Solves t3507 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3507

namespace W113Vega13.C04.N3508
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3508
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3508.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,24929,0x111021000011,[.raw 2 0x357dff5 12 0x12c02013b01380133022408]⟩,⟨2,60856,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402012c02]⟩,⟨2,14138,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013402]⟩,⟨2,0x21b29,0x2100100111100,[.raw 2 0x37df55f 6 0x13402013002]⟩,⟨2,52230,0x1000120110100,[.raw 2 0x1fdf5df 12 0x138022404013b0133012c06]⟩,⟨2,0x23795,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13b01380133022408012c02]⟩,⟨2,43885,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013402]⟩,⟨2,30510,0x1011012000011,[.raw 2 0x1d77ff5 11 0x130021932012b01261907]⟩,⟨2,79978,0x100102110100,[.raw 2 0x37df5df 15 0x1937012b01261907013b0133013006]⟩,⟨2,20227,0x100102111100,[.raw 2 0x37df55f 11 0x1932012b01261907013002]⟩,⟨2,832,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013502]⟩,⟨2,54339,0x1110012001111,[.raw 2 0x15f7f55 12 0x13b0133012e020c08013602]⟩,⟨2,75065,0x1012010000111,[.raw 2 0x1df7fd5 23 0x131020f3a23350532282d012b021c02181012080f3c13]⟩,⟨2,32402,0x1112010000111,[.raw 2 0x15f7fd5 8 0x131020b04013502]⟩,⟨2,42696,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,48831,0x1201110000,[.raw 2 0x3f7d5ff 14 0x13602013b013301310224020b0a]⟩,⟨2,35047,0x110021000111,[.raw 2 0x35fdfd5 14 0x12e02013b01380233012d02240a]⟩,⟨2,6843,0x101001210011,[.raw 2 0x377ddf5 29 0x2d372d2d022b50230e1d041c121a02131012020d5a15013c013b013306]⟩,⟨2,93863,0x1001001210011,[.raw 2 0x1f7ddf5 35 0x233737333730232f042b5a230820081904130412120d6e17013c013b013a0133012d0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3508.length) := [(10522,0,0),(20759,0,1),(20710,0,2),(20753,0,3),(20783,0,4),(20838,0,5),(21080,0,6),(20636,0,7),(20584,0,8),(20719,0,9),(20592,0,10),(20569,0,11),(20858,0,12),(0x6acd9,0,49),(10413,1,1),(20715,1,2),(20806,1,3),(20874,1,4),(20809,1,5),(20733,1,6),(20785,1,7),(20787,1,8),(20548,1,9),(21041,1,10),(20488,1,11),(20413,1,12),(10368,2,2),(20851,2,3),(20633,2,4),(20752,2,5),(20852,2,6),(20660,2,7),(20808,2,8),(20705,2,9),(20682,2,10),(21045,2,11),(20806,2,12),(10371,3,3),(20744,3,4),(20717,3,5),(20791,3,6),(20799,3,7),(20745,3,8),(20802,3,9),(20755,3,10),(20786,3,11),(20783,3,12),(0x141d25,3,55),(0x9f84c,3,56),(0x15af25,3,58),(0x55fa0,3,60),(10625,4,4),(20817,4,5),(20577,4,6),(20995,4,7),(20889,4,8),(20650,4,9),(21203,4,10),(20262,4,11),(20291,4,12),(0x561142,4,35),(0x98cc1e,4,36),(10368,5,5),(20904,5,6),(20774,5,7),(20695,5,8),(20760,5,9),(20692,5,10),(20835,5,11),(20848,5,12),(10618,6,6),(20650,6,7),(20571,6,8),(20728,6,9),(20540,6,10),(20523,6,11),(20852,6,12),(10410,7,7),(20796,7,8),(20769,7,9),(20818,7,10),(20763,7,11),(20748,7,12),(10390,8,8),(20789,8,9),(20650,8,10),(21033,8,11),(20998,8,12),(10427,9,9),(20679,9,10),(21092,9,11),(21083,9,12),(10388,10,10),(20641,10,11),(20812,10,12),(0x2c4e5,10,56),(10407,11,11),(20823,11,12),(10318,12,12),(0x4b8c1,14,59),(0x99365,15,59),(30758,17,43),(0x19e1e,17,51),(0xaa3c6,18,58),(0x2500e,19,51),(4516,21,43),(0x83f0a,22,59),(0x3b421,23,51),(4876,24,43),(0x98f91,24,51),(0x84a71,25,51),(0x106101,26,51),(17579,27,43),(10657,27,59),(0x310db,29,50),(0x246e1,29,51),(0x1876a,29,55),(18917,30,43),(0x1af03,31,59),(5818,32,43),(0x8fda0,32,45),(0x5286b,32,50),(0x18ccb4,32,51),(48892,32,55),(0x4e7cc,32,60),(83411,33,45),(0x4015ff,34,36),(1026,34,43),(0x277eef,34,49),(0xd2dd2,35,35),(0x1ed0b2,35,36),(60210,35,43),(0x16a7bf,35,48),(0x9b9ef,35,49),(0x168fa3,35,54),(62667,35,56),(0x23882,35,60),(0x39e552,36,36),(0x387537,36,49),(0x403d42,36,53),(0x1ae6d,36,56),(2624,38,59),(0x1df652,40,45),(9005,43,54),(16962,43,55),(9194,43,57),(18647,43,58),(4245,43,60),(0xd377f,45,53),(0x18bee7,45,56),(0x1d7056,45,58),(0xc467d,48,48),(0x6c881,48,49),(53683,49,49),(0x97dbf,52,58),(0x817c3,53,60),(0xec8e8,56,60),(0xd3891,58,58),(0x278b27,58,60),(0x7ac86,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(668,![1,-15,13,0,-40,1,10,-13,3,14,-22,23,19]),(768,![9,-18,13,0,-30,11,-2,2,25,15,22,-28,-40]),(1666,![29,7,-5,0,-1,5,40,-10,-17,-8,-9,-18,-4])]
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
theorem conclusion : AffineWireTree.Solves t3508 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3508

namespace W113Vega13.C04.N3510
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3510
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3510.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x315324ad62cf16ce2afd2e,0x1011012000011,[.raw 2 0x1d77ff5 11 0x130021932012b01261907]⟩,⟨2,0x1c2838861355593205f946,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013402]⟩,⟨2,0x1b44a168a973f541654524,0x1012011000011,[.raw 2 0x1df5ff5 15 0x13002193a1933192d012b0126190b]⟩,⟨2,0x1941aa1b7671d8665f83c6,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402012c02]⟩,⟨2,0x14395dcf5e09e863d8cc40,0x1200100110100,[.raw 2 0x1fdf5df 8 0x13902012c020304]⟩,⟨2,0x7dc2adbb13f283b7185f2,0x11011001211,[.raw 2 0x3d75f75 27 0x373c19351930142e012b0c20021f02190a170c0e32035017013902]⟩,⟨2,0x692302e8f7193703d7eca,0x1011011000021,[.raw 2 0x1d75ffd 28 0x130020a3a143514344b3369325f2d082b0c1d0c1a0c10260f018717]⟩,⟨2,0x226e3a524900fb898dedfc,0x1100100110200,[.raw 2 0x17df5ff 27 0x13902373c19351930142e012b0c20021f02190a170c0e32035017]⟩,⟨2,0x9b10fd09dbdce0731b1e2,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1380224020306012c02]⟩,⟨2,0x1c8cbcca962a17d3f8a1e8,0x110012001111,[.raw 2 0x35f7f55 15 0x12e020304013901360130012f0209]⟩,⟨2,0x288404d3f9864e92a165e,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013502]⟩,⟨2,0x1ad31be30abfbbc09a9d8,0x110120001110,[.raw 2 0x35dff57 16 0x13c0134012d02240801380132013006]⟩,⟨2,0x1084d0738fd700f7d367e6,0x1201110000,[.raw 2 0x3f7d5ff 12 0x13602013c0224020c020b08]⟩,⟨2,0xc9e952c1fa33412dedb5c,0x1110010201111,[.raw 2 0x15f7f55 12 0x12e0222020c020308013602]⟩,⟨2,0x6e7fc51d29c8032dcabdc,0x1000120110100,[.raw 2 0x1fdf5df 10 0x138022404012c020304]⟩,⟨2,0x17d463d65509e3cef169e0,0x1112010000111,[.raw 2 0x15f7fd5 8 0x131020b04013502]⟩,⟨2,0xe94690321093a6a0ae37a,0x1001201110000,[.raw 2 0x1f7d5ff 17 0x13901360130012f0209013c0224020b06]⟩,⟨2,0xb798b26ff5ed04a1545a0,0x1001021110001,[.raw 2 0x1f7d5fd 16 0x1380132013006013c0134012d022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3510.length) := [(0x39997b8ac341bf229630d8,13,13),(0x290973735d5e61b3d62330,13,15),(0xa36acc0f3cc25dd3b79c,13,16),(0x2adcf9efcc2d3d0c5c54c,13,25),(0x10e296bda070b6b10bab9ac,13,34),(0x1a2f5bbb41333b9714c6,13,43),(0xe8272f4ab0a42ccff31bc,15,15),(0x5e0b5e857a905c0a2812c,15,25),(0x15c0759462128f5978f3ccc,15,35),(0x2c39f7139b89abf03ed11a8,15,36),(0x70e39c22581d757c0e266,15,43),(0x9c097bae6eb567d7e7baac,15,51),(0x5a9114beca11e4fb11d61a,15,60),(0x3a49fc8fcedd370b96c68,16,43),(0x353d4ecb6a14e00a94fa3e,16,56),(0x41ad7ee17f9d28df3d3ed8,16,60),(0x95b766c821e8e943db354,17,43),(0x16d023409022984dd3afe4,18,18),(0x5125dd6273d0a659d5e292,18,52),(0xe7fc74a21c656e6995d30,18,57),(0x438845f892a1d2a54d132,19,43),(0x3b494d64ff281a9f3ee348,20,55),(0x1dc6632874f9786302b2a,21,43),(0x14301778d90b99fb389f2,22,43),(0xcd2da208055d3477c89e8,23,35),(0x1506ec8af4c9283c9a9920,23,45),(0xabed86e5193af566a5a7a2,24,45),(0x6bd553a59ac86a06111daa,24,51),(0x82000605cbbb0ffa407706,24,59),(0x3b494d64ff281a9f3ee348,24,60),(0x12313ae84277351da1c328,25,35),(0x3ed2385a7d72ed8d540830,25,36),(0x9678973bf74d6010401e,25,43),(0x8c01a7dd14358b3334808a,25,48),(0xb0ea74801f396a9849d9be,25,51),(0x826c763fb4f32c4eba5d16,25,59),(0x12b84ddeb7c12dbc9c124c,25,60),(0x5811e98e5dad04622c11c4,26,34),(0xf9465d78455a22997a474,26,36),(0x412a0ad9789104cd48e970,26,45),(0x14ea4304f4e518d51d8292,26,60),(0x4d5af686ffaf6f0fd52520,27,45),(0x19e34388ba5816e704ef00,28,55),(0x6cc745a953eab2c7d94866,29,45),(0xa3914fb373a3cbbfe012f0,29,50),(0xa8b958ce78fc6875d7c0b2,29,55),(0xc73c94184368f2d349f48,30,59),(0x5559d6512964b33f6b10aa,30,60),(0x327ec61bd4d021a072f67e,31,59),(0x14b65c4f04d1b319eaff1e6,31,60),(0xc586a63387c8250185d454,32,35),(0x1716798260ee4a3741294d8,32,36),(0xea4e7df7d0d84c711a480,33,35),(0x1e47f5cfe42e184a421616,33,45),(0x89127ab602d3402ec1bd6,35,38),(0x13e316fd1fb91181088f42,35,41),(0x44f661405683c5b893c56c,36,41),(0x12f2e1d10a3f071eef1e5c,38,45),(0x2051e34012c9c5543be4e,38,50),(0xc8b645b68273770ec7bc7,38,51),(0xfe0a032871f08fee468d8,39,55),(0x2dd4af1a6259a1c150b0a,39,60),(0xcb247a6922d746264a3e,41,43),(0x360eb58141e2e991e31d7,41,59),(0x19cd3f65ff15557ac46902,41,60),(0xa7ad82cc931a151194d9,42,55),(0x5b1f841344e1f2285270d,42,60),(0x236d26226763dea6f98b,43,43),(0x601204ccf757b664a12b3,43,47),(0x103096e1931e809f17892,43,57),(0x913467f256c44183a967cb,53,53),(0x3db7e54bd6ea31713b36b3,54,54),(0x6b5e2b15c93c0b380dedc0,58,58)]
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
theorem conclusion : AffineWireTree.Solves t3510 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3510

namespace W113Vega13.C04.N3513
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3513
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3513.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x30c55b567f0a9cd7,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402012c02]⟩,⟨2,0x19ef6ac88f1f0885,0x1200100110100,[.raw 2 0x1fdf5df 8 0x13902012c020304]⟩,⟨2,0xab009d765cbe29b,0x1002100110100,[.raw 2 0x1fdf5df 13 0x193b012b01261907012c020304]⟩,⟨2,0x1ada931bc1846a8d,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1933012b01261907012c02]⟩,⟨2,0x1579a278ebabb554,0x100120111100,[.raw 2 0x37df55f 14 0x13a0138012d022402030a013002]⟩,⟨2,0x1acd7d7fb732e14,0x1011012000011,[.raw 2 0x1d77ff5 11 0x130021932012b01261907]⟩,⟨2,0x1e4d46c7752e5bd2,0x100102110100,[.raw 2 0x37df5df 13 0x1937012b012619070130020304]⟩,⟨2,0xf719cf376dfe792,0x100102111100,[.raw 2 0x37df55f 11 0x1932012b01261907013002]⟩,⟨2,0x12f1a668461c786c,0x101021010011,[.raw 2 0x377ddf5 14 0x13d013a012d06013e0224020306]⟩,⟨2,0x507487617fb05fa4,0x1001021010011,[.raw 2 0x1f7ddf5 14 0x13d02013e013a012d022402030a]⟩,⟨2,0xa0190e148cf46d8,0x1110210000111,[.raw 2 0x15f7fd5 12 0x1340131012c022408013502]⟩,⟨2,0x2721bdecda7d1ab8,0x1012010000111,[.raw 2 0x1df7fd5 23 0x131020f3a23350532282d012b021c02181012080f3c13]⟩,⟨2,0x66adb383cd14870,0x1110010201111,[.raw 2 0x15f7f55 12 0x12e0222020c020308013602]⟩,⟨2,0x2263ba8c991f005c,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x1274db735601bf4,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013502]⟩,⟨2,0x742370206925fd0,0x1001001210011,[.raw 2 0x1f7ddf5 33 0x53c0f330f30012b14230420021d06190412020d1e15013e013a012d022402030a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3513.length) := [(0x3c2bb39cbf3f32e4,3,38),(0xc351f7d4554287e,3,39),(0xb66f47cfd9b3035,3,42),(0xaf2fc64c90c2510,13,13),(0x3fdc1103a832a630,13,35),(0x76ae1067ed53c688,16,58),(0x5eec0aa214f1dcac,16,62),(0x881321e74114150,17,43),(0x82e44de1eb4c478,18,18),(0x564c2029670b678,21,43),(0xcbc67747540e6dc,21,50),(0x35b724edab676600,21,51),(0x2c1fd12dc445b1db0,22,36),(0x20ec9948025dd2c,22,43),(0x86a42114846701ee,22,51),(0x389cd4e30addbd4,23,43),(0x1cab51b299b84fb0,24,36),(0x5107f95973f1cf10,24,45),(0x601e1acae17a232c,24,59),(0x419a5f37c517b4b0,25,35),(0x1b678dcdc17a0ba8,25,55),(0x5d18ab8374eec1cc,26,59),(0x4806bc9d0c02817c,28,59),(0x6a75e82e0177fd74,29,45),(0xda53c231679a7caa,30,51),(0x7b7447018300332,30,59),(0x2428e44cb44767d30,31,36),(0x1093f4f25d352274,31,43),(0x2587473a1a5b10b50,31,45),(0x1f76aebbc18aed1c4,31,58),(0x1bbe9f54f1f43efd0,31,62),(0x419a5f37c517b4b0,32,35),(0x1cab51b299b84fb0,32,36),(0x389cd4e30addbd4,32,43),(0x121482c8dbf6b6c8,32,48),(0x3cb74b13f2991638,32,51),(0x4e3de9862f951f34,32,55),(0x301887656e8d66e0,32,59),(0x1e5e6a25e966bf98,33,45),(0xe1529659a4c04090,33,48),(0x37c4c4b4d12eeb6c,33,55),(0x6b292f0e51ecebb8,35,35),(0xf588fd026849818,35,43),(0x418f9936135217088,36,36),(0x26027592a5a7d2e74,36,54),(0x1e7fce377a377f9f4,36,62),(0x1e80c5c188f6a456,38,50),(0xcf6d45ccd7a4bfb,38,51),(0x144b5f517ed22fa,39,43),(0x67b77c9bbdccd4,39,62),(0x3ad81a34b12bce2,42,51),(0x245314f496608c,43,43),(0x10c1641e0ea61dd4,43,50),(0x9871b7325f111cc,43,52),(0x38a3b123faebf54,43,60),(0x1e4231d31c412842,43,62),(0x407b69d546675a0c,45,49),(0xfa8d0e1ddb01126c,45,54),(0x6adb9eddbbb1db12,45,58),(0x2173b651a894aee1e,45,62),(0x2633f2b28b7b6d8c,47,55),(0x17d1936d3619a8168,48,50),(0xdb03e177d6d04562,48,56),(0x225ed45dc5b6937ea,48,61),(0x47928772e646ae14,50,61),(0xf70dbe3c5971d77b,51,58),(0x6723244475611ef9,51,62),(0xddea76ad4f402612,54,54),(0xc7c9122769aaf17a,54,55),(0x2281e12047823c68,55,61),(0x8b7ede72295052f6,56,60),(0x1788989750c61eeec,57,57),(0xf902e941d8b29ebd,58,59),(0x3d3a856a4d3d31190,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t3513 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3513

namespace W113Vega13.C04.N3514
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3514
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3514.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1e49b52,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402012c02]⟩,⟨2,0xd6cefe,0x2100100110100,[.raw 2 0x37df5df 8 0x139020130020304]⟩,⟨2,0xea1e774,0x2100100111100,[.raw 2 0x37df55f 6 0x13402013002]⟩,⟨2,0x3175260,0x100102110100,[.raw 2 0x37df5df 13 0x1937012b012619070130020304]⟩,⟨2,0x1129c1b,0x100102111100,[.raw 2 0x37df55f 11 0x1932012b01261907013002]⟩,⟨2,0x8ea7ef7,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201380224020306]⟩,⟨2,0x142bb76,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1380224020306012c02]⟩,⟨2,0x4d53704,0x1000120110100,[.raw 2 0x1fdf5df 10 0x138022404012c020304]⟩,⟨2,0xe5b3fc,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x28e65a8,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013502]⟩,⟨2,0x1f857a6,0x1110012001111,[.raw 2 0x15f7f55 10 0x12e020c020306013602]⟩,⟨2,0x62d1ab0,0x1012010000111,[.raw 2 0x1df7fd5 29 0x13102053e233a41350f34412d021c021a02130c1206110210040f6919]⟩,⟨2,0x180287d,0x1112010000111,[.raw 2 0x15f7fd5 10 0x1340131012c06013502]⟩,⟨2,0x117cd1a,0x1011010000211,[.raw 2 0x1d77ff5 11 0x131021932012b01261907]⟩,⟨2,0x1b9be77,0x1201110000,[.raw 2 0x3f7d5ff 14 0x1360201340131012c022402030a]⟩,⟨2,0x4042bd3,0x1101211000,[.raw 2 0x3f5dd7f 10 0x13502012e0222020c06]⟩,⟨2,0x321ac73,0x110101021011,[.raw 2 0x35ddf75 8 0x13e020a04013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3514.length) := [(30534,0,0),(61566,0,1),(63403,0,2),(61799,0,3),(61148,0,4),(61781,0,5),(62355,0,6),(61976,0,7),(62474,0,8),(62423,0,9),(62126,0,10),(62193,0,11),(61581,0,12),(30346,1,1),(62051,1,2),(62624,1,3),(62962,1,4),(61929,1,5),(62131,1,6),(61716,1,7),(61835,1,8),(61800,1,9),(61558,1,10),(61577,1,11),(61749,1,12),(30363,2,2),(62661,2,3),(63655,2,4),(61501,2,5),(61589,2,6),(61601,2,7),(61641,2,8),(61658,2,9),(62109,2,10),(62056,2,11),(61568,2,12),(0xe1cc4ab7,2,36),(30868,3,3),(61581,3,4),(62011,3,5),(62027,3,6),(62014,3,7),(62028,3,8),(62049,3,9),(61975,3,10),(61974,3,11),(62023,3,12),(0x15c6eeca,3,15),(0x17e6ebfb,3,28),(0xbc149121,3,51),(0x13b356ca,3,52),(0xd88b941b,3,58),(30420,4,4),(61998,4,5),(61546,4,6),(62400,4,7),(62125,4,8),(62166,4,9),(62194,4,10),(61377,4,11),(61561,4,12),(0x9712604c,4,36),(30670,5,5),(62016,5,6),(62129,5,7),(62633,5,8),(62643,5,9),(61974,5,10),(62785,5,11),(62590,5,12),(30498,6,6),(62945,6,7),(62737,6,8),(62747,6,9),(62928,6,10),(62149,6,11),(62126,6,12),(30719,7,7),(61920,7,8),(61895,7,9),(61318,7,10),(62675,7,11),(62787,7,12),(30841,8,8),(61757,8,9),(61945,8,10),(62500,8,11),(62398,8,12),(30852,9,9),(61938,9,10),(62529,9,11),(62371,9,12),(30759,10,10),(63087,10,11),(62335,10,12),(0x166c0ca20,10,35),(0x2cb96bbd,10,58),(30609,11,11),(61440,11,12),(31272,12,12),(0x544e61b,15,36),(0xab3a33d,16,58),(0x1176ba0,17,43),(0x27c62f,18,43),(0x2bb271,20,43),(0x1a7c0f,23,43),(0x413069c1,24,36),(0x481685,24,43),(0x424ab35,27,36),(0x2131f133,28,36),(0x7e5dd9,28,43),(0xd27075,32,34),(0x393ff5ba,32,36),(0x3e3689,32,43),(0x3c835c88,32,45),(0xb05da1c,32,50),(0x25e56dcc,32,51),(0x293db3c,33,35),(0x77ad824b,33,36),(0x3f76af1,33,45),(0x1d3e26f51,34,36),(0x25efa81d,34,49),(0x8273e07e,34,56),(0x2c5dd6ee,34,58),(0x50b463e7,35,46),(0xeaf143de,35,49),(0xcd7664b6,35,53),(0x1a51fa4,35,58),(0x5ea609c8,35,62),(0xe83524,36,43),(0x3da6af36,36,56),(0x44e95035,36,58),(0x1a704daa,36,59),(0x18723c,39,43),(0x215521,40,43),(0xea1f9,42,43),(0x2f20320,43,58),(0x8c87fac,45,51),(0x3b8d375e,45,53),(0x43c37320,45,56),(0x59f25709,45,58),(0x9bd662a9,45,62),(0x185c4c26,48,62),(0x1d6dbe43,49,49),(0x34cf5458,50,51),(0x358e541,50,59),(0x8b956981,51,56),(0x575c62b8,51,62),(0x3a1e7500,52,58),(0x5f1177ff,53,59),(0x3d1a648b,55,59),(0x2fdd8540,58,60),(0x19cec13a,59,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(77145,![40,24,-13,0,0,6,-22,12,-11,-11,18,17,-11]),(0x294505f,![0,4,-4,0,3,1,-1,1,-2,-2,2,-2,1]),(0xa8b31,![15,7,-7,0,25,-17,12,-34,-10,-10,-28,40,7]),(0x19974ff,![4,0,1,0,-1,-1,-1,0,0,0,3,2,-2]),(0x95550,![40,4,8,0,-8,-9,-5,3,-3,-3,32,18,-24]),(0x6bd3c77,![2,2,-2,0,0,0,-1,1,1,1,1,-4,0]),(0x590e5,![16,23,-21,0,4,4,-6,9,6,6,13,-40,-2]),(0x4cd3631,![2,-1,1,0,-1,1,1,-2,1,1,1,0,-4]),(0x138a1a,![5,-3,6,0,2,-5,-40,0,16,16,6,9,-3]),(0xc74f3,![30,40,-32,0,23,-11,-5,-9,-15,-15,10,0,19]),(0x223b96,![16,-7,9,0,9,-6,-4,-21,-1,-1,-3,40,-21]),(0x29774,![10,-11,9,0,9,40,22,-15,-24,-24,-12,-12,1])]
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
theorem conclusion : AffineWireTree.Solves t3514 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3514

namespace W113Vega13.C04.N3515
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3515
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3515.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x21efa9ba7e73d943bc9a38,0x1200100110100,[.raw 2 0x1fdf5df 8 0x13902012c020304]⟩,⟨2,0x1f7db5df6052bc1d8fced8,0x100102110100,[.raw 2 0x37df5df 13 0x1937012b012619070130020304]⟩,⟨2,0x737bf27669b8e68e97a78,0x100100111120,[.raw 2 0x37df55f 28 0xa3a143514344b3369325f2d082b0c1d0c1a0c10260f018717013002]⟩,⟨2,0x26ddf4ab3fe866744b8f78,0x100102111100,[.raw 2 0x37df55f 11 0x1932012b01261907013002]⟩,⟨2,0x4c2771e1164bdd89265248,0x120100111100,[.raw 2 0x37df55f 8 0x13d020404013002]⟩,⟨2,0x1f8187098ea4321d5bb5b8,0x1002100110100,[.raw 2 0x1fdf5df 13 0x193b012b01261907012c020304]⟩,⟨2,0x90786af419d9c6894870c8,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1933012b01261907012c02]⟩,⟨2,0x40f51d0c77406569279800,0x110201001111,[.raw 2 0x35fdf55 35 0x3a93d03a930112b012a012701c82101b41f0a1601b412079d1301380133012d022408]⟩,⟨2,0x1b2224f9af753a0c8413b0,0x1021011000011,[.raw 2 0x1f75ff5 8 0x13002013d020404]⟩,⟨2,0x13453a7a37b7481b622f78,0x1012011000011,[.raw 2 0x1df5ff5 15 0x13002193a1933192d012b0126190b]⟩,⟨2,0x239089ae3e0b33b1ef698c,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x4f8a3acee287f0bbdf948c,0x110012001111,[.raw 2 0x35f7f55 21 0x12e020304193c193b19361930192f012b01264b0f]⟩,⟨2,0x1ea423a3ab0c4fe42607a8,0x1110210000110,[.raw 2 0x15f7fd7 12 0x1340131012d022408012802]⟩,⟨2,0x3b49b486d5a514faabcfa8,0x1021011010011,[.raw 2 0x1f75df5 8 0x130020404013d02]⟩,⟨2,0xa4eb16b617a9479481980,0x112011000110,[.raw 2 0x35f5fd7 11 0x192c012b01261907013302]⟩,⟨2,0x43e066e5dcb101b9312608,0x110101001211,[.raw 2 0x35ddf75 29 0x3a93d03a930112b012a012701c82101b41f0a1601b412079d13013802]⟩,⟨2,0x16881f5f5c1c3133914e44,0x112101000011,[.raw 2 0x35ddff5 31 0x1963d7d3b193301963001962d062b012a3c1f461d3c1202c5150138020304]⟩,⟨2,0x4a5f861b3b4d7c1c7477c,0x112101001011,[.raw 2 0x35ddf75 34 0x2933d02933302933002932d0b2b0127781f01821d0a16781204d80304d817013802]⟩,⟨2,0x5132c1badf36758d6f43e8,0x1001010110200,[.raw 2 0x1f775ff 29 0x1380203a93d03a930112b012a012701c82101b41f0a1601b412079d13]⟩,⟨2,0xa9b851a9d1876b0b6bb70,0x2101111000,[.raw 2 0x3fdd57f 10 0x1350201340131012c06]⟩,⟨2,0x1227d70510a0ebd2cd5d68,0x1010110200100,[.raw 2 0x1dd7fdf 40 0x13d01380130022408463301b93201b92d0c2b01aa23341c2e1a06192e120610280d01c80302ac19]⟩,⟨2,0x1a0fe90cd92072508255b0,0x1110010200110,[.raw 2 0x15f7fd7 14 0x1340131012d022402230a012802]⟩,⟨2,0x77cf4df00e8f1378618420,0x1001011210011,[.raw 2 0x1f75df5 24 0x3290127022614210a1f1e1a66190a150a12029813013d02]⟩,⟨2,0x25127c26f8bb2f78375074,0x110100200110,[.raw 2 0x35dffd7 17 0x193d012b01291907013801320130020308]⟩,⟨2,0x35a27eb22be9441d522798,0x120100101100,[.raw 2 0x37df75f 8 0x13d020130020404]⟩,⟨2,0x2edfc5364926983855c39c,0x110100201100,[.raw 2 0x35dff5f 24 0x13d0203290127022614210a1f1e1a66190a150a12029813]⟩,⟨2,0x24eec0f682509557be7e88,0x101001210011,[.raw 2 0x377ddf5 33 0x2d372d2d022b50230e1d041c121a02131012020d5a15013d01380130022402030a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3515.length) := [(0x1308a8919352097a89fe130,13,13),(0xa57652dd468b2d96a14e60,13,18),(0xc58cdbc06c1161e47e6e6,13,43),(0xc9ac98c4e744941caad8d,14,43),(0x4ff8e413125cb26c490f48,14,45),(0x5394e04b850e5279ad5110,15,24),(0x2eba30b4c3edc30db518f,15,43),(0x283213def63dcf6e93b5e58,15,61),(0x9ffb67ec388997a7c6039,16,43),(0x458a7477b0b715194eb7e8,16,49),(0x12b09ac69670f3d4fd9c058,16,56),(0xa4e4a349340edf9e4af5d8,16,58),(0x69dc101bcc417804c5ac0,17,51),(0x546904d78df4256ff20de0,18,18),(0x1830c6a4ad6b3fc243743d,18,43),(0x7459a7e20b130d83799580,18,60),(0xce98edf060217d48e83db,19,43),(0x21f3e59beb519c0d3aeda0,21,36),(0xd204f5a522cedcb04d4b8,21,50),(0x51b699f335c30fe393cd90,22,31),(0xfaf140311092b0e61e0530,23,59),(0x9078a18abb80d5d31660,24,24),(0xd462053a9de8b8bb5b1168,24,56),(0x270b01145b5b991e746908,24,61),(0x4dc5ccd3d472a2fc6d6cb8,25,40),(0x7c51b41c80293e4472ef0,25,43),(0x64f62a68cd9d564bb52700,25,55),(0xefa40011f5eae126e72eb0,25,59),(0x69963eed8a2f0e0e70b6e,26,43),(0x101fa21170df5aa6c46cf68,26,51),(0x1fcca02ee1c415e15bf0d8,27,45),(0x74f7cb4936bff3a71710e8,27,48),(0xc8352f8defef731d74b898,27,61),(0x1aac81e838288dfc39818a8,28,55),(0xb1de2c7041b78d12021a0,29,29),(0x14badac997749122a2bba0,29,33),(0x3fe142cebbfcbca389a30,30,43),(0x18e88168744242199dbfc8,30,61),(0x6f046d03e8e56a438de4f0,31,31),(0x2c5349b46ee4614483e3e0,31,44),(0x14ab8a755e1e5dd225790e,32,43),(0x9b99140b1ed75f8562b68,32,51),(0xcb574a58586b01ee2e19f8,32,53),(0xbb8ec890e9961740972cc0,33,51),(0x18da04166007fda6bec96a8,33,60),(0x12d43b1f3f63418a89ec7a0,33,61),(0x8d1c06438c54434edc2d9,35,43),(0x228f51c18c088aef0fcca0,36,38),(0x1681f55cbe7867e8668e80,36,41),(0x3ab9dd813a3ac2505210,38,43),(0x29ec4266269e615b1b9c58,38,45),(0x48c5e3ee6b9be64c6b934,38,48),(0x6272dfb579665b9c76a2f4,38,51),(0x21f37f872ad711b13de88,38,59),(0x2b14ab01f9b3443db75e24,38,61),(0x66cd271211af3cebdccac,39,49),(0xcaa1093fe7b75ed0a7c14,39,56),(0x36b6a711cb49c45618f918,41,48),(0xb688e902eec6b3e157974,41,55),(0x438149538a15b5f5a86a4,41,59),(0x2cf20c81e290df239176c0,41,61),(0x2d97816a2e32dcdcce5b0,42,43),(0x108d9b485dd4752be354a0,42,55),(0x8fdc0b29dfc89aa152d5e8,52,52),(0x20261221e18e37e02cf6544,54,54)]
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
theorem conclusion : AffineWireTree.Solves t3515 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3515

namespace W113Vega13.C04.N3516
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3516
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3516.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x34e2f,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013402]⟩,⟨2,80499,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,38747,0x1110012001111,[.raw 2 0x15f7f55 12 0x1340130012e020308013602]⟩,⟨2,0x288d1,0x2100100111100,[.raw 2 0x37df55f 6 0x13402013002]⟩,⟨2,0x20f9d,0x1011012000011,[.raw 2 0x1d77ff5 11 0x130021932012b01261907]⟩,⟨2,38367,0x110011000211,[.raw 2 0x35f5ff5 11 0x12e021933012b01261907]⟩,⟨2,28048,0x1012010000111,[.raw 2 0x1df7fd5 23 0x1310214350f341432282d012b081c08180a12020f3c13]⟩,⟨2,34376,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1933012b01261907012c02]⟩,⟨2,45155,0x1110210001111,[.raw 2 0x15f7f55 12 0x13801340131020708013602]⟩,⟨2,77763,0x1001010110120,[.raw 2 0x1f775df 21 0xd2b0729012602ac230a1a78183c0d02c50f013802]⟩,⟨2,24292,0x1001210110100,[.raw 2 0x1f775df 21 0x193719361931012b012a1e180a0f0a0d4b11013802]⟩,⟨2,0x1c112,0x110201001011,[.raw 2 0x35fdf75 21 0x13802193719361931012b012a1e180a0f0a0d4b11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3516.length) := [(29599,0,0),(58170,0,1),(57815,0,2),(58925,0,3),(58479,0,4),(58716,0,5),(59138,0,6),(58870,0,7),(58637,0,8),(58306,0,9),(58478,0,10),(58286,0,11),(58794,0,12),(0x6266a,0,45),(0x121f6f,0,56),(28597,1,1),(57929,1,2),(58989,1,3),(58867,1,4),(58794,1,5),(59122,1,6),(58856,1,7),(59117,1,8),(58868,1,9),(58914,1,10),(58968,1,11),(58920,1,12),(29498,2,2),(58720,2,3),(58724,2,4),(58819,2,5),(58737,2,6),(58745,2,7),(58606,2,8),(58555,2,9),(58709,2,10),(58771,2,11),(58801,2,12),(29394,3,3),(58192,3,4),(58421,3,5),(58779,3,6),(58757,3,7),(58406,3,8),(57987,3,9),(58429,3,10),(58259,3,11),(58517,3,12),(0x551404,3,34),(0x1fd4a,3,45),(0x17f832,3,49),(0x140b26,3,54),(0xeaa40,3,56),(29320,4,4),(58490,4,5),(58164,4,6),(58249,4,7),(58310,4,8),(58709,4,9),(58519,4,10),(58533,4,11),(58435,4,12),(0x4ed37,4,34),(0x4428ee,4,35),(0x68112c,4,36),(0x30c1f4,4,45),(29429,5,5),(58560,5,6),(58675,5,7),(58053,5,8),(58298,5,9),(58230,5,10),(58140,5,11),(58643,5,12),(29813,6,6),(58490,6,7),(58169,6,8),(57548,6,9),(58290,6,10),(57434,6,11),(58972,6,12),(29517,7,7),(58412,7,8),(58238,7,9),(58042,7,10),(58386,7,11),(58360,7,12),(0x2f521e,7,34),(0x612987,7,49),(29353,8,8),(58671,8,9),(58539,8,10),(58707,8,11),(58136,8,12),(29671,9,9),(58394,9,10),(59022,9,11),(57962,9,12),(29458,10,10),(58644,10,11),(58516,10,12),(0x196b8c,10,36),(0x60181,10,51),(29616,11,11),(57944,11,12),(29431,12,12),(0x357620,12,35),(50440,12,43),(0x1ac4bb,12,51),(0x8c6f4,12,55),(0xd751c,12,56),(0x503dc,13,36),(0x359b3,13,48),(0x84542,13,51),(0x1e3b0,13,56),(1220,14,43),(0x1ad65,14,55),(33488,15,51),(0x76c0c,23,56),(0x6e6bc,24,35),(0x1b765,24,56),(0x90bd2,25,49),(96177,26,49),(0x4432b,29,55),(0x3a2ee,32,35),(0x3994d,32,55),(0xa1d8d,33,35),(0x552c5,33,56),(0x1b6d1e,34,34),(0x75851,34,40),(0x204e0c,34,46),(0x1deb94,34,50),(0xc2279,34,53),(0x9ae27,35,36),(0x23bb2,35,43),(0x452e37,35,48),(85734,35,54),(0x196e4d,35,55),(0x1d246,36,36),(0x1cb21c,36,49),(0x60802,36,51),(10646,37,43),(2118,38,43),(0xb9141,40,45),(55560,43,45),(0x25238,43,49),(0x24eb8,43,52),(81849,43,54),(28257,43,55),(0x1d816,43,56),(0x109643,44,45),(33606,45,50),(0x6b79b,45,51),(0x114a8f,46,49),(0x215f21,46,56),(0x4d8ac,49,50),(0x1260e9,50,54),(0x8d163,51,51),(0x38c8e,51,52),(0x84658,52,52),(0x91535,52,55),(0x1966e6,52,56),(0x2b721,53,54),(48205,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(68289,![0,2,-2,0,4,0,-1,2,0,-2,2,-2,-2]),(410,![12,2,1,16,-15,4,-9,40,7,1,-27,7,-19]),(86501,![2,2,0,2,4,-3,1,-1,-4,1,-3,4,2]),(341,![17,2,2,14,-9,10,40,8,-12,-32,-6,-32,20]),(1063,![16,20,-34,-32,2,-12,26,-18,12,40,-40,-31,-17]),(1125,![9,18,-8,18,-19,-40,12,-9,30,-13,20,10,-9])]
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
theorem conclusion : AffineWireTree.Solves t3516 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3516

namespace W113Vega13.C04
open QuadraticCertificate FlatCases
theorem solve3516 : AffineWireTree.Solves t3516 goal := N3516.conclusion
theorem solve3515 : AffineWireTree.Solves t3515 goal := N3515.conclusion
theorem solve3514 : AffineWireTree.Solves t3514 goal := N3514.conclusion
theorem solve3513 : AffineWireTree.Solves t3513 goal := N3513.conclusion
theorem solve3512 : AffineWireTree.Solves t3512 goal := AffineWireTree.combine t3512 l3512 goal solve3513 solve3514
theorem solve3511 : AffineWireTree.Solves t3511 goal := AffineWireTree.combine t3511 l3511 goal solve3512 solve3515
theorem solve3510 : AffineWireTree.Solves t3510 goal := N3510.conclusion
theorem solve3509 : AffineWireTree.Solves t3509 goal := AffineWireTree.combine t3509 l3509 goal solve3510 solve3511
theorem solve3508 : AffineWireTree.Solves t3508 goal := N3508.conclusion
theorem solve3507 : AffineWireTree.Solves t3507 goal := N3507.conclusion
theorem solve3506 : AffineWireTree.Solves t3506 goal := AffineWireTree.combine t3506 l3506 goal solve3507 solve3508
theorem solve3505 : AffineWireTree.Solves t3505 goal := AffineWireTree.combine t3505 l3505 goal solve3506 solve3509
theorem solve3504 : AffineWireTree.Solves t3504 goal := N3504.conclusion
theorem solve3503 : AffineWireTree.Solves t3503 goal := N3503.conclusion
theorem solve3502 : AffineWireTree.Solves t3502 goal := AffineWireTree.combine t3502 l3502 goal solve3503 solve3504
theorem solve3501 : AffineWireTree.Solves t3501 goal := AffineWireTree.combine t3501 l3501 goal solve3502 solve3505
theorem solve3500 : AffineWireTree.Solves t3500 goal := N3500.conclusion
theorem solve3499 : AffineWireTree.Solves t3499 goal := AffineWireTree.combine t3499 l3499 goal solve3500 solve3501
theorem solve3498 : AffineWireTree.Solves t3498 goal := AffineWireTree.combine t3498 l3498 goal solve3499 solve3516
theorem solve3497 : AffineWireTree.Solves t3497 goal := N3497.conclusion
theorem solve3496 : AffineWireTree.Solves t3496 goal := N3496.conclusion
theorem solve3495 : AffineWireTree.Solves t3495 goal := N3495.conclusion
theorem solve3494 : AffineWireTree.Solves t3494 goal := AffineWireTree.combine t3494 l3494 goal solve3495 solve3496
theorem solve3493 : AffineWireTree.Solves t3493 goal := AffineWireTree.combine t3493 l3493 goal solve3494 solve3497
theorem solve3492 : AffineWireTree.Solves t3492 goal := N3492.conclusion
theorem solve3491 : AffineWireTree.Solves t3491 goal := N3491.conclusion
theorem solve3490 : AffineWireTree.Solves t3490 goal := N3490.conclusion
theorem solve3489 : AffineWireTree.Solves t3489 goal := AffineWireTree.combine t3489 l3489 goal solve3490 solve3491
theorem solve3488 : AffineWireTree.Solves t3488 goal := N3488.conclusion
theorem solve3487 : AffineWireTree.Solves t3487 goal := AffineWireTree.combine t3487 l3487 goal solve3488 solve3489
theorem solve3486 : AffineWireTree.Solves t3486 goal := N3486.conclusion
theorem solve3485 : AffineWireTree.Solves t3485 goal := AffineWireTree.combine t3485 l3485 goal solve3486 solve3487
theorem solve3484 : AffineWireTree.Solves t3484 goal := AffineWireTree.combine t3484 l3484 goal solve3485 solve3492
theorem solve3483 : AffineWireTree.Solves t3483 goal := AffineWireTree.combine t3483 l3483 goal solve3484 solve3493
theorem solve3482 : AffineWireTree.Solves t3482 goal := N3482.conclusion
theorem solve3481 : AffineWireTree.Solves t3481 goal := AffineWireTree.combine t3481 l3481 goal solve3482 solve3483
theorem solve3480 : AffineWireTree.Solves t3480 goal := AffineWireTree.combine t3480 l3480 goal solve3481 solve3498
theorem solve3479 : AffineWireTree.Solves t3479 goal := N3479.conclusion
theorem solve3478 : AffineWireTree.Solves t3478 goal := AffineWireTree.combine t3478 l3478 goal solve3479 solve3480
theorem solve3477 : AffineWireTree.Solves t3477 goal := N3477.conclusion
theorem solve3476 : AffineWireTree.Solves t3476 goal := AffineWireTree.combine t3476 l3476 goal solve3477 solve3478
theorem solve3475 : AffineWireTree.Solves t3475 goal := N3475.conclusion
theorem solve3474 : AffineWireTree.Solves t3474 goal := AffineWireTree.combine t3474 l3474 goal solve3475 solve3476
theorem solve3473 : AffineWireTree.Solves t3473 goal := N3473.conclusion
theorem solve3472 : AffineWireTree.Solves t3472 goal := N3472.conclusion
theorem solve3471 : AffineWireTree.Solves t3471 goal := N3471.conclusion
theorem solve3470 : AffineWireTree.Solves t3470 goal := AffineWireTree.combine t3470 l3470 goal solve3471 solve3472
theorem solve3469 : AffineWireTree.Solves t3469 goal := N3469.conclusion
theorem solve3468 : AffineWireTree.Solves t3468 goal := AffineWireTree.combine t3468 l3468 goal solve3469 solve3470
theorem solve3467 : AffineWireTree.Solves t3467 goal := N3467.conclusion
theorem solve3466 : AffineWireTree.Solves t3466 goal := N3466.conclusion
theorem solve3465 : AffineWireTree.Solves t3465 goal := AffineWireTree.combine t3465 l3465 goal solve3466 solve3467
theorem solve3464 : AffineWireTree.Solves t3464 goal := AffineWireTree.combine t3464 l3464 goal solve3465 solve3468
theorem solve3463 : AffineWireTree.Solves t3463 goal := N3463.conclusion
theorem solve3462 : AffineWireTree.Solves t3462 goal := AffineWireTree.combine t3462 l3462 goal solve3463 solve3464
theorem solve3461 : AffineWireTree.Solves t3461 goal := N3461.conclusion
theorem solve3460 : AffineWireTree.Solves t3460 goal := AffineWireTree.combine t3460 l3460 goal solve3461 solve3462
theorem solve3459 : AffineWireTree.Solves t3459 goal := N3459.conclusion
theorem solve3458 : AffineWireTree.Solves t3458 goal := N3458.conclusion
theorem solve3457 : AffineWireTree.Solves t3457 goal := N3457.conclusion
theorem solve3456 : AffineWireTree.Solves t3456 goal := N3456.conclusion
theorem solve3455 : AffineWireTree.Solves t3455 goal := N3455.conclusion
theorem solve3454 : AffineWireTree.Solves t3454 goal := AffineWireTree.combine t3454 l3454 goal solve3455 solve3456
theorem solve3453 : AffineWireTree.Solves t3453 goal := AffineWireTree.combine t3453 l3453 goal solve3454 solve3457
theorem solve3452 : AffineWireTree.Solves t3452 goal := N3452.conclusion
theorem solve3451 : AffineWireTree.Solves t3451 goal := AffineWireTree.combine t3451 l3451 goal solve3452 solve3453
theorem solve3450 : AffineWireTree.Solves t3450 goal := AffineWireTree.combine t3450 l3450 goal solve3451 solve3458
theorem solve3449 : AffineWireTree.Solves t3449 goal := N3449.conclusion
theorem solve3448 : AffineWireTree.Solves t3448 goal := N3448.conclusion
theorem solve3447 : AffineWireTree.Solves t3447 goal := N3447.conclusion
theorem solve3446 : AffineWireTree.Solves t3446 goal := N3446.conclusion
theorem solve3445 : AffineWireTree.Solves t3445 goal := AffineWireTree.combine t3445 l3445 goal solve3446 solve3447
theorem solve3444 : AffineWireTree.Solves t3444 goal := AffineWireTree.combine t3444 l3444 goal solve3445 solve3448
theorem solve3443 : AffineWireTree.Solves t3443 goal := AffineWireTree.combine t3443 l3443 goal solve3444 solve3449
theorem solve3442 : AffineWireTree.Solves t3442 goal := N3442.conclusion
theorem solve3441 : AffineWireTree.Solves t3441 goal := N3441.conclusion
theorem solve3440 : AffineWireTree.Solves t3440 goal := AffineWireTree.combine t3440 l3440 goal solve3441 solve3442
theorem solve3439 : AffineWireTree.Solves t3439 goal := AffineWireTree.combine t3439 l3439 goal solve3440 solve3443
theorem solve3438 : AffineWireTree.Solves t3438 goal := AffineWireTree.combine t3438 l3438 goal solve3439 solve3450
theorem solve3437 : AffineWireTree.Solves t3437 goal := N3437.conclusion
theorem solve3436 : AffineWireTree.Solves t3436 goal := AffineWireTree.combine t3436 l3436 goal solve3437 solve3438
theorem solve3435 : AffineWireTree.Solves t3435 goal := AffineWireTree.combine t3435 l3435 goal solve3436 solve3459
theorem solve3434 : AffineWireTree.Solves t3434 goal := AffineWireTree.combine t3434 l3434 goal solve3435 solve3460
theorem solve3433 : AffineWireTree.Solves t3433 goal := N3433.conclusion
theorem solve3432 : AffineWireTree.Solves t3432 goal := AffineWireTree.combine t3432 l3432 goal solve3433 solve3434
theorem solve3431 : AffineWireTree.Solves t3431 goal := AffineWireTree.combine t3431 l3431 goal solve3432 solve3473
theorem solve3430 : AffineWireTree.Solves t3430 goal := N3430.conclusion
theorem solve3429 : AffineWireTree.Solves t3429 goal := N3429.conclusion
theorem solve3428 : AffineWireTree.Solves t3428 goal := AffineWireTree.combine t3428 l3428 goal solve3429 solve3430
theorem solve3427 : AffineWireTree.Solves t3427 goal := N3427.conclusion
theorem solve3426 : AffineWireTree.Solves t3426 goal := N3426.conclusion
theorem solve3425 : AffineWireTree.Solves t3425 goal := AffineWireTree.combine t3425 l3425 goal solve3426 solve3427
theorem solve3424 : AffineWireTree.Solves t3424 goal := AffineWireTree.combine t3424 l3424 goal solve3425 solve3428
theorem solve3423 : AffineWireTree.Solves t3423 goal := N3423.conclusion
theorem solve3422 : AffineWireTree.Solves t3422 goal := AffineWireTree.combine t3422 l3422 goal solve3423 solve3424
theorem solve3421 : AffineWireTree.Solves t3421 goal := N3421.conclusion
theorem solve3420 : AffineWireTree.Solves t3420 goal := AffineWireTree.combine t3420 l3420 goal solve3421 solve3422
theorem solve3419 : AffineWireTree.Solves t3419 goal := N3419.conclusion
theorem solve3418 : AffineWireTree.Solves t3418 goal := N3418.conclusion
theorem solve3417 : AffineWireTree.Solves t3417 goal := AffineWireTree.combine t3417 l3417 goal solve3418 solve3419
theorem solve3416 : AffineWireTree.Solves t3416 goal := AffineWireTree.combine t3416 l3416 goal solve3417 solve3420
theorem solve3415 : AffineWireTree.Solves t3415 goal := N3415.conclusion
theorem solve3414 : AffineWireTree.Solves t3414 goal := N3414.conclusion
theorem solve3413 : AffineWireTree.Solves t3413 goal := N3413.conclusion
theorem solve3412 : AffineWireTree.Solves t3412 goal := N3412.conclusion
theorem solve3411 : AffineWireTree.Solves t3411 goal := AffineWireTree.combine t3411 l3411 goal solve3412 solve3413
theorem solve3410 : AffineWireTree.Solves t3410 goal := N3410.conclusion
theorem solve3409 : AffineWireTree.Solves t3409 goal := N3409.conclusion
theorem solve3408 : AffineWireTree.Solves t3408 goal := AffineWireTree.combine t3408 l3408 goal solve3409 solve3410
theorem solve3407 : AffineWireTree.Solves t3407 goal := AffineWireTree.combine t3407 l3407 goal solve3408 solve3411
theorem solve3406 : AffineWireTree.Solves t3406 goal := N3406.conclusion
theorem solve3405 : AffineWireTree.Solves t3405 goal := N3405.conclusion
theorem solve3404 : AffineWireTree.Solves t3404 goal := AffineWireTree.combine t3404 l3404 goal solve3405 solve3406
theorem solve3403 : AffineWireTree.Solves t3403 goal := AffineWireTree.combine t3403 l3403 goal solve3404 solve3407
theorem solve3402 : AffineWireTree.Solves t3402 goal := AffineWireTree.combine t3402 l3402 goal solve3403 solve3414
theorem solve3401 : AffineWireTree.Solves t3401 goal := AffineWireTree.combine t3401 l3401 goal solve3402 solve3415
theorem solve3400 : AffineWireTree.Solves t3400 goal := AffineWireTree.combine t3400 l3400 goal solve3401 solve3416
theorem solve3399 : AffineWireTree.Solves t3399 goal := N3399.conclusion
theorem solve3398 : AffineWireTree.Solves t3398 goal := AffineWireTree.combine t3398 l3398 goal solve3399 solve3400
theorem solve3397 : AffineWireTree.Solves t3397 goal := AffineWireTree.combine t3397 l3397 goal solve3398 solve3431
theorem solve3396 : AffineWireTree.Solves t3396 goal := AffineWireTree.combine t3396 l3396 goal solve3397 solve3474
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1.H3 := by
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
    have v3396 : Valid t3396 x := by
      refine push_valid 38 t3262 ⟨negLinear l3262, true⟩ x v3262 ?_
      change 0 < evalLinear (negLinear l3262) x
      rw [evalLinear_neg, e3262]
      exact neg_pos.mpr (hneg 5766 (by decide))
    exact solve3396 x (fun j => hw.nonneg _) (weights_mass w hw) v3396
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1.H3 := W113Vega13.PhysicalCase.solution
