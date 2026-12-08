import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1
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
def t1793 := AffineClosure.positive t1792 l1792
def l1793 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t2281 := AffineClosure.negative t1793 l1793
def l2281 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,1]
def t2282 := AffineClosure.positive t2281 l2281
def l2282 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t2476 := AffineClosure.negative t2282 l2282
def l2476 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t2510 := AffineClosure.negative t2476 l2476
def l2510 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t2548 := AffineClosure.negative t2510 l2510
def l2548 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t2549 := AffineClosure.positive t2548 l2548
def l2549 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t2550 := AffineClosure.positive t2549 l2549
def l2550 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2551 := AffineClosure.positive t2550 l2550
def l2551 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t2552 := AffineClosure.positive t2551 l2551
def t2553 := AffineClosure.negative t2551 l2551
def t2554 := AffineClosure.negative t2550 l2550
def l2554 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t2555 := AffineClosure.positive t2554 l2554
def t2556 := AffineClosure.negative t2554 l2554
def l2556 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2557 := AffineClosure.positive t2556 l2556
def t2558 := AffineClosure.negative t2556 l2556
def t2559 := AffineClosure.negative t2549 l2549
def l2559 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t2560 := AffineClosure.positive t2559 l2559
def l2560 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,1,-1,1]
def t2561 := AffineClosure.positive t2560 l2560
def l2561 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t2562 := AffineClosure.positive t2561 l2561
def t2563 := AffineClosure.negative t2561 l2561
def l2563 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t2564 := AffineClosure.positive t2563 l2563
def t2565 := AffineClosure.negative t2563 l2563
def t2566 := AffineClosure.negative t2560 l2560
def t2567 := AffineClosure.negative t2559 l2559
def l2567 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,1,1,1]
def t2568 := AffineClosure.positive t2567 l2567
def l2568 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,1,1]
def t2569 := AffineClosure.positive t2568 l2568
def l2569 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t2570 := AffineClosure.positive t2569 l2569
def l2570 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t2571 := AffineClosure.positive t2570 l2570
def l2571 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2572 := AffineClosure.positive t2571 l2571
def l2572 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t2573 := AffineClosure.positive t2572 l2572
def t2574 := AffineClosure.negative t2572 l2572
def t2575 := AffineClosure.negative t2571 l2571
def l2575 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,-1]
def t2576 := AffineClosure.positive t2575 l2575
def l2576 : Linear 13 := ![1,-1,1,1,-1,1,-1,-1,1,-1,1,-1,1]
def t2577 := AffineClosure.positive t2576 l2576
def l2577 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t2578 := AffineClosure.positive t2577 l2577
def l2578 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t2579 := AffineClosure.positive t2578 l2578
def t2580 := AffineClosure.negative t2578 l2578
def t2581 := AffineClosure.negative t2577 l2577
def t2582 := AffineClosure.negative t2576 l2576
def l2582 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,1,-1,1]
def t2583 := AffineClosure.positive t2582 l2582
def l2583 : Linear 13 := ![-1,1,-1,1,-1,-1,1,-1,1,1,1,1,-1]
def t2584 := AffineClosure.positive t2583 l2583
def t2585 := AffineClosure.negative t2583 l2583
def l2585 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t2586 := AffineClosure.positive t2585 l2585
def t2587 := AffineClosure.negative t2585 l2585
def t2588 := AffineClosure.negative t2582 l2582
def l2588 : Linear 13 := ![1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t2589 := AffineClosure.positive t2588 l2588
def l2589 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t2590 := AffineClosure.positive t2589 l2589
def t2591 := AffineClosure.negative t2589 l2589
def t2592 := AffineClosure.negative t2588 l2588
def t2593 := AffineClosure.negative t2575 l2575
def t2594 := AffineClosure.negative t2570 l2570
def t2595 := AffineClosure.negative t2569 l2569
def l2595 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t2596 := AffineClosure.positive t2595 l2595
def l2596 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t2597 := AffineClosure.positive t2596 l2596
def t2598 := AffineClosure.negative t2596 l2596
def t2599 := AffineClosure.negative t2595 l2595
def l2599 : Linear 13 := ![1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t2600 := AffineClosure.positive t2599 l2599
def l2600 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t2601 := AffineClosure.positive t2600 l2600
def l2601 : Linear 13 := ![1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t2602 := AffineClosure.positive t2601 l2601
def l2602 : Linear 13 := ![1,-1,1,-1,1,-1,1,-1,1,-1,-1,1,-1]
def t2603 := AffineClosure.positive t2602 l2602
def l2603 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t2604 := AffineClosure.positive t2603 l2603
def t2605 := AffineClosure.negative t2603 l2603
def l2605 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t2606 := AffineClosure.positive t2605 l2605
def t2607 := AffineClosure.negative t2605 l2605
def t2608 := AffineClosure.negative t2602 l2602
def t2609 := AffineClosure.negative t2601 l2601
def l2609 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t2610 := AffineClosure.positive t2609 l2609
def t2611 := AffineClosure.negative t2609 l2609
def t2612 := AffineClosure.negative t2600 l2600
def t2613 := AffineClosure.negative t2599 l2599
def t2614 := AffineClosure.negative t2568 l2568
def l2614 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t2615 := AffineClosure.positive t2614 l2614
def t2616 := AffineClosure.negative t2614 l2614
def l2616 : Linear 13 := ![1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t2617 := AffineClosure.positive t2616 l2616
def l2617 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,1,1,1,-1]
def t2618 := AffineClosure.positive t2617 l2617
def l2618 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t2619 := AffineClosure.positive t2618 l2618
def l2619 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t2620 := AffineClosure.positive t2619 l2619
def t2621 := AffineClosure.negative t2619 l2619
def t2622 := AffineClosure.negative t2618 l2618
def t2623 := AffineClosure.negative t2617 l2617
def t2624 := AffineClosure.negative t2616 l2616
def l2624 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t2625 := AffineClosure.positive t2624 l2624
def l2625 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,1,1,-1]
def t2626 := AffineClosure.positive t2625 l2625
def t2627 := AffineClosure.negative t2625 l2625
def t2628 := AffineClosure.negative t2624 l2624
def t2629 := AffineClosure.negative t2567 l2567
def l2629 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,1,-1]
def t2630 := AffineClosure.positive t2629 l2629
def l2630 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,1,-1,1,1]
def t2631 := AffineClosure.positive t2630 l2630
def t2632 := AffineClosure.negative t2630 l2630
def l2632 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,1,1,-1]
def t2633 := AffineClosure.positive t2632 l2632
def t2634 := AffineClosure.negative t2632 l2632
def t2635 := AffineClosure.negative t2629 l2629
def l2635 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,1,1]
def t2636 := AffineClosure.positive t2635 l2635
def t2637 := AffineClosure.negative t2635 l2635
def t2638 := AffineClosure.negative t2548 l2548
def l2638 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2639 := AffineClosure.positive t2638 l2638
def l2639 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t2640 := AffineClosure.positive t2639 l2639
def t2641 := AffineClosure.negative t2639 l2639
def t2642 := AffineClosure.negative t2638 l2638
end W113Vega13.C04

namespace W113Vega13.C04.N2552
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2552
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2552.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x43bee2a5fcffc1ffd9620c,0x1000210101100,[.raw 2 0x1ff775f 24 0x136020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x2ced1dbc214f99cbb9e438,0x1000120101100,[.raw 2 0x1fdf75f 27 0x136020a350a32052e0a280220021f021d02180c0d0a0a0a031917]⟩,⟨2,0x1f9a64519e06cecbef5ca0,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13602482b25290dd62314200a1e05da1c141a0a160a130a0e02f20d0ea117]⟩,⟨2,0x2ac2fe74b1f5eaadfc9cac,0x1000120111100,[.raw 2 0x1fdf55f 21 0xa360535052f052e022102190418020d0f11012c02]⟩,⟨2,0x23a5e68072ef405d4fb98,0x110010000112,[.raw 2 0x35f7fd7 8 0x135020128020c04]⟩,⟨2,0x2faaa638e321ec758bea50,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13402012802]⟩,⟨2,0x11a34751e4d02cde52df74,0x1110010200110,[.raw 2 0x15f7fd7 12 0x1340131012e020a08012802]⟩,⟨2,0x185739743a093405cbc688,0x210010001111,[.raw 2 0x3df7f55 12 0x1350203040130020c020906]⟩,⟨2,0xdbc97a947bfc0082acc4c,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13402012e020904]⟩,⟨2,0x259500c1175bba5b21b754,0x1001010201110,[.raw 2 0x1f77f57 14 0x131020304013401300128020a08]⟩,⟨2,0x822df03b51ab98c71f340,0x111001210011,[.raw 2 0x357ddf5 31 0x482b25290dd62314200a1e05da1c141a0a160a130a0e02f20d0ea117013602]⟩,⟨2,0x3bfe3ddfd2f24198c3c2dc,0x111201010011,[.raw 2 0x357ddf5 24 0x329012702261e21661d0a1b141a0a160a12029813013602]⟩,⟨2,0x24b1535471ba4c59af894,0x111021010011,[.raw 2 0x357ddf5 27 0xa350a32052e0a280220021f021d02180c0d0a0a0a031917013602]⟩,⟨2,0x166fa529cd5ad212a35b18,0x1010100211100,[.raw 2 0x1ddfd5f 36 0x12f02323603db3503db32048d2e04bf2c022b072a0527321f01be19461602841207e819]⟩,⟨2,0xa8d0952c1cf781193d8bc,0x1101111200,[.raw 2 0x3f5d57f 11 0x12b192801261907013402]⟩,⟨2,0x15a81de89e33f01d73eddc,0x1011010200111,[.raw 2 0x1d77fd5 17 0x5340a22021d0218021604150f0d012e02]⟩,⟨2,0x8ce7029182864c3b79318,0x1211010000111,[.raw 2 0x1d77fd5 8 0x134020904012e02]⟩,⟨2,0x31c01605fc2f3dd149ba54,0x100101210000,[.raw 2 0x37dddff 25 0x13002012a0329012703261e210a1f1e1a0192160a1202d413]⟩,⟨2,0x3b74a9be1525ee15ea53c,0x200101110000,[.raw 2 0x3fdd5ff 10 0x1300201340209020306]⟩,⟨2,0x1f98f3da18f3fe6bf3eb00,0x200101111000,[.raw 2 0x3fdd57f 8 0x12e020134020904]⟩,⟨2,0x7a7eff1802d18b5164944,0x1000100110120,[.raw 2 0x1fdf5df 31 0x1e360f30142f052e052d022b1e220c1d06190218060d280c2d19012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2552.length) := [(0x19dfd9071525aaf8aea7588,3,26),(0x107c16cde911bd1db75a48,3,38),(0xd42e815b50e6704e0726c,3,41),(0x6f60ce52cf29e8656d820,3,42),(0x73c16ccd7b62ccfaad538,6,38),(0x9207c25b136973afc5ee30,13,14),(0x3999dfca6dd919bb39ab18,13,18),(0x2ed94af5ff29731c1d0a50,13,25),(0xbb29b9ae835bc385e3c90,13,26),(0x79a7a3fc198bf852650e58,13,35),(0x47582d62e0d15bc8ac7be,13,43),(0x8d91f9910a4313551b43a,14,43),(0xef7347be0d91a90339e2c,14,46),(0x2df3902e9b9eee0fc9f3c,15,43),(0x1832ee1558af8d73172ff8,15,46),(0x69b507bbc27b94f8771e94,15,47),(0x259c252c9b9e173b31a944,16,47),(0x813f07c2447a6268717618,16,53),(0x328fb0830c5cc2c38702a,17,43),(0x94ac60011f8544f144c730,17,46),(0x219b28d4ebb49c0f43db08,18,18),(0xa99a58e80795de1372150,18,29),(0x320884bcbbc83d8c013938,18,35),(0x9547bb96431fa2fdda591c,18,48),(0xb4bbe39ebb0e1910c4dfc,19,43),(0x7065697a3abc342936cf00,20,40),(0xc4b70fe96759401294754,20,50),(0x23a11b49206709bc55c1a4,21,44),(0x58e7375894bee65e51b25c,21,54),(0x22e617ec22b8a0c70b51d0,22,22),(0x2b05556b778c43c8ab6c0,22,23),(0x4add161fea7ef4fa00df0,23,25),(0x1761787d3462c0a9964028,23,31),(0x492ee95941ff3e35becc78,24,25),(0x3d4dc0cd0e47c9dc5996a,24,43),(0x4ec1c5060e53f85206c18c,24,47),(0xa500405cc2f42dc940c40,25,26),(0x15f6ed5d49fec6f933a1c,25,38),(0x13fc0e67e9272e11fca00,26,26),(0x43325ca35cfa593d931b5c,26,45),(0x25b9c2620ef0896b64e7ac,26,47),(0x2680ec410bde5eb5c8a5a0,26,53),(0xc843fa9b1fe44264e81be0,28,29),(0xd2dff029149ed9a079bc2,29,43),(0x7426a81d11b1d84bdde428,29,50),(0x274f9f86fbdf63a67bdcac,30,47),(0x610315a0191271125bc9d0,30,53),(0x9b240cbd0f24d20b4e3a0,31,32),(0x40690fd7ee4253bd8f85f4,31,47),(0x2c65d2efa5f9c44880d5e4,31,51),(0x797b1af10bad62a92c674c,32,51),(0xaa2caee6bbd869fe39da,33,43),(0x10468b36413c96921bf8,35,38),(0x1f982f8843807d21ac390c,35,41),(0x13417c0d748ca7195a69e2,38,46),(0x3875eb3536cc79d2544fc,38,47),(0x1eefc6db23e3f6045c57f8,38,54),(0x27de946befc80e1fc6d90,39,40),(0x141c009c1af4344c3a015,39,43),(0x9c02635dc54fb6defd5c0,39,44),(0x64ceee71f03331c7168e,39,53),(0x1ae0a9af7cf8097f8b4d3e,40,41),(0xe30c97eadef874d57834,40,42),(0x822a5150798c9cc9ed81,41,43),(0x74a52938dee4e67e94364,41,53),(0x8d4e21a4a4cf2b9013ce6,41,54),(0xb6c56b2e56770b6b4d7b0,42,47),(0x2f6d70ce1df30f3b2fb,43,43),(0x12023a852b831cccebb57,43,47),(0x961763bca28f9716911c4,43,54),(0x9cd682a8cf857f25f90aa4,45,46)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2552 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2552

namespace W113Vega13.C04.N2553
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2553
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2553.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x88a4426,0x210010000111,[.raw 2 0x3df7fd5 10 0x13502012e020c020906]⟩,⟨2,0x5294fa7,0x110010000112,[.raw 2 0x35f7fd7 8 0x135020128020c04]⟩,⟨2,0x32c7fc2,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13402012802]⟩,⟨2,0x178a98e,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13402012e020904]⟩,⟨2,0x51e177,0x1210010001111,[.raw 2 0x1df7f55 10 0x1340203040130020904]⟩,⟨2,0xec28c2,0x1110010200110,[.raw 2 0x15f7fd7 12 0x1340131012e020a08012802]⟩,⟨2,0x7bf675c,0x110101010021,[.raw 2 0x35dddfd 10 0x1360224040131020304]⟩,⟨2,0x1d1b685,0x1001010100120,[.raw 2 0x1f777df 10 0x1310201360224020306]⟩,⟨2,0x3366701,0x1001010101120,[.raw 2 0x1f7775f 10 0x1310203040136022404]⟩,⟨2,0x1deb85a,0x1101111200,[.raw 2 0x3f5d57f 11 0x12b192801261907013402]⟩,⟨2,0x9ade07,0x1201101110000,[.raw 2 0x1f5d5ff 12 0x130020c0209060135020304]⟩,⟨2,0x36c824e,0x1001101111200,[.raw 2 0x1f5d57f 13 0x12b19280126320c1909013502]⟩,⟨2,0x7dc6e85,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0x3ae8af7,0x111001010021,[.raw 2 0x357ddfd 10 0x1360201310224020306]⟩,⟨2,0x15735d6,0x100101210001,[.raw 2 0x37dddfd 14 0x13401300128060131020a020306]⟩,⟨2,0x33303bf,0x100101211001,[.raw 2 0x37ddd7d 12 0x134012e0128060131020a04]⟩,⟨2,0x164cdc9,0x110101211001,[.raw 2 0x35ddd7d 12 0x134012e0128020a08013102]⟩,⟨2,0x3964e6,0x201101110000,[.raw 2 0x3f5d5ff 10 0x1300209040134020304]⟩,⟨2,0x3a2ff58,0x1000110101120,[.raw 2 0x1fd775f 10 0x1310224020306013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2553.length) := [(0x1092e1,0,0),(0x21265d,0,1),(0x21245c,0,2),(0x2129d0,0,3),(0x212914,0,4),(0x212e84,0,5),(0x212907,0,6),(0x21254a,0,7),(0x21289d,0,8),(0x2132fe,0,9),(0x2122f0,0,10),(0x212770,0,11),(0x212aeb,0,12),(0x109803,1,1),(0x21280b,1,2),(0x2128d0,1,3),(0x212acf,1,4),(0x2124d3,1,5),(0x212c64,1,6),(0x2122db,1,7),(0x212ba8,1,8),(0x212f6b,1,9),(0x212729,1,10),(0x21269f,1,11),(0x2129ea,1,12),(0x10971f,2,2),(0x21289b,2,3),(0x212256,2,4),(0x212b08,2,5),(0x21280c,2,6),(0x212ef4,2,7),(0x2127bf,2,8),(0x212580,2,9),(0x212c32,2,10),(0x212978,2,11),(0x2128bb,2,12),(0x109453,3,3),(0x2129e6,3,4),(0x212897,3,5),(0x2128a6,3,6),(0x21287b,3,7),(0x2128ba,3,8),(0x2128b7,3,9),(0x212875,3,10),(0x21289a,3,11),(0x212884,3,12),(0x3ada4dba,3,18),(0x303c9f93,3,20),(0xc66fe48,3,34),(0x1d775d1,3,39),(0x40c28ae5,3,47),(0x4d77a8dd,3,48),(0x632c7588,3,53),(0x109b8b,4,4),(0x211f0c,4,5),(0x21315b,4,6),(0x2129bc,4,7),(0x21330f,4,8),(0x213104,4,9),(0x212968,4,10),(0x211b26,4,11),(0x21297b,4,12),(0x1097d2,5,5),(0x211f2a,5,6),(0x212886,5,7),(0x2124fd,5,8),(0x211f6e,5,9),(0x212dc4,5,10),(0x213342,5,11),(0x212725,5,12),(0x109892,6,6),(0x212ca9,6,7),(0x212dc6,6,8),(0x2127c0,6,9),(0x2128d1,6,10),(0x21221f,6,11),(0x212438,6,12),(0x94823c3,6,13),(0x15146bde,6,24),(0x1ad0561,6,39),(0x109667,7,7),(0x211d54,7,8),(0x211fb9,7,9),(0x212cd6,7,10),(0x21340a,7,11),(0x21244b,7,12),(0x108f5d,8,8),(0x212d9e,8,9),(0x2125a3,8,10),(0x212f30,8,11),(0x21323b,8,12),(0x1092a1,9,9),(0x212c60,9,10),(0x2129b3,9,11),(0x212bde,9,12),(0x109041,10,10),(0x2121fa,10,11),(0x212f59,10,12),(0x1050dd48d,10,36),(0x109045,11,11),(0x2122b5,11,12),(0x109203,12,12),(0x1f6cefe3,12,45),(0x9ebe3380,12,48),(0x5116aaf,12,52),(0x7b3407b,12,53),(0x12f8f88e,12,54),(0x1332cf19,13,40),(0x25abb95b,13,45),(0x3bbbfd,14,43),(0x7eb1b14,17,46),(0x8da1166,17,48),(0x64384b,18,43),(0xe4b6bac,18,47),(0x256399f0,23,36),(0x9219e4,23,43),(0x2832208a,24,35),(0x111d89a7,24,36),(0xaf166a,24,43),(0x10b6821,24,44),(0x1b8f4f44,24,47),(0x99513ef,24,48),(0x6f442e,29,46),(0x3314deea,29,48),(0x1c4557b,31,48),(0x35cbacc1,32,36),(0x1200526,36,38),(0x14106bb8,36,44),(0x3080672,36,48),(0x169ac2ce,36,50),(0xa2c8fd8e,36,53),(0x3234835,38,44),(0x2172542,38,48),(0x2df7e8,39,43),(0x3170bb0,39,47),(0x28a115d2,40,48),(0x59063,43,45),(0xffeb74,43,46),(0x28513b0,43,48),(0x74f5d9,43,49),(0x2a59ac0,43,52),(0x299a30a,43,53),(0x7a1b9a79,45,46),(0x4a0b335c,45,47),(0xd39a28a,46,47),(0x29d89a29,47,49),(0x26458af1,47,50),(0x184411bf,47,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(55542,![13,5,-12,0,-37,30,-36,-40,8,21,-10,23,5]),(0x49c28f8,![0,0,0,0,0,2,-1,2,-3,1,-2,-2,4]),(0x9f1a6,![0,1,-3,0,4,-17,5,-21,28,-6,24,16,-40]),(0x14ea6e,![7,-11,2,0,-39,40,-24,5,-17,-10,-6,13,1]),(0x55da6,![24,0,2,0,23,-12,-2,-34,-36,-22,12,40,17]),(0xe36e2,![20,2,2,0,-7,-16,-5,29,15,-40,26,1,-13]),(0x519b0,![40,7,-9,0,18,-1,-30,8,-7,4,-22,-33,16]),(0x98f2e,![5,3,7,0,33,-40,19,-14,-5,-10,28,19,-1]),(0x28f71,![25,22,-22,0,25,-1,-14,-40,0,14,-33,-7,32]),(44204,![34,11,-10,0,-2,-16,-12,13,40,-15,10,-29,-19]),(0x4c5e4,![8,29,-19,0,40,-37,24,-37,30,33,1,-27,2]),(0x17d8ee,![7,7,2,0,7,-22,10,-16,-16,-18,33,40,5]),(0x27631e,![2,1,-1,0,2,0,0,0,-1,-3,-4,1,4]),(0x792ab,![17,8,-8,0,17,-2,-3,0,-7,-25,-40,7,36]),(0xbf037,![9,10,-17,0,-7,-11,22,17,7,-13,-22,15,-40])]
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
theorem conclusion : AffineWireTree.Solves t2553 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2553

namespace W113Vega13.C04.N2555
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2555
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2555.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,85808,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013502]⟩,⟨2,78986,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13402012e020904]⟩,⟨2,11093,0x1110010000211,[.raw 2 0x15f7ff5 11 0x13402012b192801261907]⟩,⟨2,0x1b325,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013502]⟩,⟨2,25993,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13502013302]⟩,⟨2,0x38dff,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,77791,0x1001010100120,[.raw 2 0x1f777df 10 0x1310201360224020a06]⟩,⟨2,62211,0x1011010200110,[.raw 2 0x1d77fd7 12 0x131020a040134012e012806]⟩,⟨2,25362,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13502013402]⟩,⟨2,93865,0x110101011021,[.raw 2 0x35ddd7d 10 0x1360224020a06013102]⟩,⟨2,96158,0x101001011021,[.raw 2 0x377dd7d 10 0x1360201310224020a06]⟩,⟨2,20318,0x1010110100120,[.raw 2 0x1dd77df 10 0x1310224020a06013602]⟩,⟨2,73550,0x100101211001,[.raw 2 0x37ddd7d 12 0x134012e0128060131020a04]⟩,⟨2,4509,0x110101211001,[.raw 2 0x35ddd7d 12 0x134012e0128020a08013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2555.length) := [(1648,0,0),(2226,0,1),(2738,0,2),(3876,0,3),(3173,0,4),(2695,0,5),(3417,0,6),(2225,0,7),(2485,0,8),(2505,0,9),(3934,0,10),(4999,0,11),(2252,0,12),(1403,1,1),(2738,1,2),(4020,1,3),(3631,1,4),(2183,1,5),(3017,1,6),(2995,1,7),(3228,1,8),(2972,1,9),(3432,1,10),(2879,1,11),(2220,1,12),(1229,2,2),(3030,2,3),(3121,2,4),(3516,2,5),(2455,2,6),(3437,2,7),(3074,2,8),(3097,2,9),(1840,2,10),(1693,2,11),(3808,2,12),(1533,3,3),(3342,3,4),(2502,3,5),(2453,3,6),(2003,3,7),(2870,3,8),(2489,3,9),(2578,3,10),(3275,3,11),(3116,3,12),(0xcd22f,3,24),(0x633d5,3,29),(0x2c9471,3,47),(0xce405,3,48),(1848,4,4),(1773,4,5),(3066,4,6),(2160,4,7),(2973,4,8),(2948,4,9),(4181,4,10),(3568,4,11),(1897,4,12),(0x386e1,4,36),(2163,5,5),(3056,5,6),(2951,5,7),(2003,5,8),(2668,5,9),(2079,5,10),(3592,5,11),(3524,5,12),(1410,6,6),(3244,6,7),(3313,6,8),(3265,6,9),(2803,6,10),(2292,6,11),(3339,6,12),(1878,7,7),(3338,7,8),(3143,7,9),(3517,7,10),(2270,7,11),(2651,7,12),(1881,8,8),(3129,8,9),(4133,8,10),(2802,8,11),(2077,8,12),(1745,9,9),(3423,9,10),(2500,9,11),(2634,9,12),(1175,10,10),(1439,10,11),(3958,10,12),(11012,10,43),(0x527a9,10,52),(1701,11,11),(4501,11,12),(949,12,12),(0x5e1d2,12,35),(0x340755,12,47),(0x394e0,12,48),(0xa9857,12,50),(2876,13,29),(0x959d0,13,45),(10340,14,43),(0x21952,14,48),(47538,14,52),(0x2028f,15,36),(3867,15,43),(59716,16,45),(2266,17,43),(0x496ff,17,48),(86585,18,47),(0x23e27,21,48),(71608,22,24),(0x45bae,22,52),(0x11350f,24,35),(0x16355b,24,36),(623,24,43),(73872,24,46),(0x31b20,24,47),(0x40f09,28,36),(1362,29,43),(6373,29,44),(0x8aa57,29,46),(79123,31,48),(0x28b81,31,52),(0xcbecf,32,36),(31719,32,52),(11968,33,36),(1287,33,48),(19824,33,52),(37031,34,43),(0x113f7d,34,47),(0xcaf33,36,44),(0x80947,36,50),(0x2469a1,36,51),(0x9c080,36,54),(16497,37,43),(20725,38,44),(1596,39,43),(195,42,43),(20289,43,47),(6023,43,49),(7853,43,50),(0xfbcb6,45,46),(0xd7b84,45,47),(0xed898,45,48),(0x20fa6,45,49),(0x23586,45,53),(0x10cb2a,46,47),(0xf1494,47,49),(0x851a8,47,52),(99782,47,54),(0x1d82a,48,53),(62384,50,53),(0xbac5c,51,52),(0x26b28,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(428,![22,10,-19,-34,-16,40,-22,1,4,10,-28,-39,34]),(0x23ff2,![0,1,0,3,2,-1,0,-1,-2,-1,-4,1,3]),(30318,![0,0,0,4,0,-1,-2,0,1,-1,0,3,-4]),(797,![6,3,-11,7,40,-39,11,3,9,7,26,-5,-6]),(1665,![9,6,-7,-18,17,-4,3,3,1,2,-31,-24,40]),(907,![35,-9,-17,30,18,5,-9,-26,-17,-17,-16,40,12]),(1200,![5,15,-11,30,22,-40,0,-5,28,-1,25,10,-29]),(359,![40,-1,-32,17,28,-2,-18,8,12,-1,-40,-14,31]),(82042,![1,1,0,-3,-1,0,-1,1,3,1,1,-4,-1]),(191,![10,-8,2,5,-26,-1,-4,37,19,-40,6,15,6])]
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
theorem conclusion : AffineWireTree.Solves t2555 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2555

namespace W113Vega13.C04.N2557
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2557
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2557.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x41b12,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137022404012c02]⟩,⟨2,55882,0x1110010200110,[.raw 2 0x15f7fd7 14 0x1340131012f012e012c0a012802]⟩,⟨2,18691,0x1001010200110,[.raw 2 0x1f77fd7 14 0x131020134012f012e012c01280a]⟩,⟨2,0x2ed3b,0x1001010201110,[.raw 2 0x1f77f57 16 0x13102030401340130012f012c01280a]⟩,⟨2,20649,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013502]⟩,⟨2,0x297d6,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13402012e020904]⟩,⟨2,43108,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013502]⟩,⟨2,14555,0x1110010001121,[.raw 2 0x15f7f5d 31 0x13402030405362d352d32142f1e2e0f2c012b1e24021f161d0c1902144b19]⟩,⟨2,31113,0x1010110200100,[.raw 2 0x1dd7fdf 27 0x13602192e142c012b1e23061d021c081a02160812020d1e032817]⟩,⟨2,0x24c0a,0x1010110201100,[.raw 2 0x1dd7f5f 27 0x1360203042d302d2c022b50230e1d041c121a02131012020d5a15]⟩,⟨2,34644,0x110101210001,[.raw 2 0x35dddfd 16 0x1340130012f012c01280a0131020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2557.length) := [(6836,0,0),(11272,0,1),(10762,0,2),(12025,0,3),(11581,0,4),(12430,0,5),(12331,0,6),(11882,0,7),(11624,0,8),(12404,0,9),(11023,0,10),(11869,0,11),(12390,0,12),(5262,1,1),(11314,1,2),(12391,1,3),(11873,1,4),(12670,1,5),(12323,1,6),(12392,1,7),(11888,1,8),(12846,1,9),(11987,1,10),(12151,1,11),(12228,1,12),(6230,2,2),(12156,2,3),(12035,2,4),(12005,2,5),(11739,2,6),(12090,2,7),(12384,2,8),(12209,2,9),(12031,2,10),(11555,2,11),(12346,2,12),(5855,3,3),(11751,3,4),(11687,3,5),(11704,3,6),(11742,3,7),(11700,3,8),(11699,3,9),(11759,3,10),(11719,3,11),(11720,3,12),(0x8b82b,3,13),(0x63a9e,3,15),(82937,3,23),(0x72913,3,26),(0x3a6ad,3,30),(0x3268d,3,31),(0x29db0,3,33),(0x4ebb34,3,51),(5868,4,4),(11594,4,5),(11746,4,6),(12361,4,7),(11957,4,8),(11788,4,9),(12068,4,10),(11430,4,11),(12047,4,12),(5962,5,5),(11841,5,6),(11439,5,7),(11255,5,8),(11836,5,9),(11363,5,10),(12133,5,11),(11515,5,12),(6410,6,6),(11473,6,7),(11374,6,8),(10834,6,9),(11846,6,10),(12632,6,11),(11057,6,12),(5632,7,7),(12267,7,8),(11402,7,9),(12259,7,10),(11939,7,11),(11528,7,12),(6292,8,8),(11512,8,9),(12078,8,10),(10966,8,11),(12449,8,12),(6376,9,9),(11526,9,10),(11396,9,11),(11762,9,12),(6188,10,10),(11634,10,11),(11865,10,12),(6421,11,11),(11159,11,12),(6054,12,12),(0x6ef70,12,35),(0x6a018,12,43),(0xf2413,12,45),(0x1b0261,12,55),(92422,13,50),(0x25312,13,52),(0xad798,14,35),(0x4da11,14,44),(0x54101,14,46),(7614,18,43),(0x79809,18,44),(0x39007,18,48),(60081,21,52),(16436,22,24),(0x2c307,22,44),(0x2d79e,22,52),(0x20575,22,55),(31442,23,25),(63860,23,35),(99766,24,29),(0xa5ef0,24,34),(0x112429,24,35),(58728,24,43),(0x8493a,24,47),(48577,25,25),(0x1c316,25,50),(0x35a07,25,52),(0xe0c8d,28,46),(0x1c225,28,48),(35515,29,29),(0x1a674,29,31),(5945,29,43),(0x3e09e,29,46),(83976,29,50),(0x437b2,29,54),(55324,31,47),(0x77902,31,54),(0x213c3,32,36),(0x41f58,32,54),(0x56cbb,33,52),(52082,34,43),(0x1d00f,34,50),(0x167106,35,52),(0x204401,36,45),(0x15e00d,36,47),(0xdc2cd,36,50),(0x4455c1,36,55),(874,38,43),(56,39,43),(0x29b8b,43,44),(0x2b441,43,46),(47936,43,48),(0x1e142,43,52),(27734,43,54),(0x95678,44,45),(0x1409fc,44,54),(0xab4d7,45,46),(0x107572,45,53),(0x30941,47,50),(18468,47,52),(0x21cc6,51,52),(0xed680,51,54),(0xbba5d,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(5192,![2,-2,2,0,-4,2,2,-4,-1,1,1,2,0]),(1536,![6,11,-9,0,-6,-3,11,-1,-8,8,-40,8,29]),(193,![24,-5,7,0,-3,-13,40,7,10,-29,3,-35,5]),(428,![31,8,0,0,24,-7,-21,-40,29,-15,-5,10,5]),(0x8c29d,![1,-4,-3,0,1,1,0,2,0,0,1,2,3]),(69450,![1,-2,2,0,-3,2,-2,-3,2,1,4,1,-4]),(443,![40,9,-9,0,-8,13,5,-20,-13,6,-30,12,1]),(575,![22,-1,11,0,17,-12,-40,-16,39,7,-6,-29,30]),(1231,![7,-15,-8,0,12,-5,14,-10,23,-40,2,23,4])]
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
theorem conclusion : AffineWireTree.Solves t2557 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2557

namespace W113Vega13.C04.N2558
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2558
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2558.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x34de505b8909a8ca677e,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0x212e6a96ba860b31e542,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13402012e020904]⟩,⟨2,0x131b44c0a72a7d7a9202,0x1210010001111,[.raw 2 0x1df7f55 10 0x1340203040130020904]⟩,⟨2,0x32abf22ca6363025e540,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013502]⟩,⟨2,0x81bc38849b73b8129d6,0x1000100111120,[.raw 2 0x1fdf55f 29 0x1e3714351434142f142e052d022b1e2206190e18060d3c032d19012c02]⟩,⟨2,0x13f29fc58df8133aeb7a,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013502]⟩,⟨2,0x29d023a34bf35278150c,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02012f02]⟩,⟨2,0x9c56f7f1fd3341956d8,0x1001010101120,[.raw 2 0x1f7775f 10 0x1310203040137020404]⟩,⟨2,0x3ea3fc3fa1ff7ff8932,0x110201000011,[.raw 2 0x35fdff5 24 0x13702012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x235b0e72ffce45f19e3e,0x1001010200110,[.raw 2 0x1f77fd7 14 0x131020134012f012e012c01280a]⟩,⟨2,0xbb838556d187bdf43bc,0x1001010201110,[.raw 2 0x1f77f57 16 0x13102030401340130012f012c01280a]⟩,⟨2,0x31609555bdc0426dc2f6,0x110101010021,[.raw 2 0x35dddfd 10 0x1370204040131020304]⟩,⟨2,0x18cde8ab7b670e44c4cc,0x110101011021,[.raw 2 0x35ddd7d 10 0x1370204020306013102]⟩,⟨2,0x1521d8d4c937a781ff06,0x1001010110120,[.raw 2 0x1f775df 27 0x193219311930192f022b01290126141a0a18140d64150137020304]⟩,⟨2,0x32fb56250f19225e3a0,0x1001210110100,[.raw 2 0x1f775df 42 0x3a93605d5346433048d3203a93004f12d042b0c2a252603f41d02a21907c0185a0e12e01b0137020304]⟩,⟨2,0x231209ddf768005293a2,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a0229032614210a1f1e1a66180a140a12029813013702]⟩,⟨2,0xaf69f0c99cd7db86b86,0x1010100211100,[.raw 2 0x1ddfd5f 23 0x12f0205340a320530052e0a2c021f0219021604120f13]⟩,⟨2,0xd8ec651f6fab976e684,0x110101211001,[.raw 2 0x35ddd7d 14 0x134012f012e012c01280a013102]⟩,⟨2,0x880eafdac626e49efbe,0x101001211011,[.raw 2 0x377dd75 27 0x192e142c012b1e23061d021c081a02160812020d1e032817013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2558.length) := [(0x13bbdac46911c2297dff8,3,26),(0xdf08ebe1148c7fdb0210,3,27),(0x11ac9b8968e9a8afb5c74,3,33),(0x2992b22243e6c50fcdac,3,38),(0x4ca5a99425a160e6058,13,13),(0x863d1727c4de6b9ed70,13,18),(0x4eae33a6766f2981bc2c,13,23),(0x9f1fdadf284704a1d28,13,25),(0x18ffb2696ec32f7af36,13,43),(0xf7f2716b78141ece8b24,13,45),(0x301a4cc21e5c26c5a676,13,46),(0xca1ac8fbb808cfc9f5d8,13,52),(0x332a110576b9173ca112,13,53),(0x5233f82c68010ab1c150,14,35),(0x5ee4d69a84aa95c340a,14,43),(0x53fe13a215bf67eb29b0,14,46),(0x431b567c3e74be27cd18,14,52),(0xc9950977400b3e7cf45c,14,53),(0x4c513dd8418d7aeeac26,14,54),(0x6a8e7c7d91c0d77a37ae,15,47),(0x171d5d5f2e6dfe0b4ec50,18,35),(0x604f0969419564ba0b3c,18,52),(0x6e2955fe791d20233a00,22,52),(0xb7ff1f1e921bbcb7f1b0,22,54),(0x337868992e69a284bed4,23,47),(0x5431e7ff93947c3dbb18,24,25),(0x9a89404d212ee6bd2454,24,47),(0x5c87bfa1497d6e2b30ac,24,50),(0x9ea7a7604f3ae2097efe,24,54),(0xcbf20a87764a9aefaf50,24,55),(0x7b6485963f0b5a8bdc6,25,43),(0x5784d616bb4caa8c39be,25,45),(0x358ae88c5ba6a60882ba,25,53),(0x219544004c6439da21a6,28,46),(0x36337c45953e2517ba3c,29,29),(0xe50fc0f048afe994f0ce,29,48),(0x620a255af4ef3a320fcc,31,47),(0xb80ecf70b8cc519f898,32,32),(0x31fe52896ded3b2a4b74,32,50),(0xd7546091adec057141f8,32,52),(0xe6da9eb5e29a5ab8d2e0,32,55),(0x4bb393a3c27306a8360e,33,55),(0x2b037ba9b232398bf8dac,35,35),(0xd3238d92241cfafa21a,35,43),(0x6155bac0bd6b9894f18a,35,49),(0x12dba5f2e87dd8d8e7394,35,53),(0x2ad6fc84e5885de3f2,38,38),(0x43216416a5b32e8298,38,43),(0x21226135a5c9f814617a,38,46),(0x6be0d54a2a060e1aeb9,38,54),(0xfadb357115aae84dc3,39,43),(0x25e4fd32c5808e15cd18,40,50),(0x10734929a1204af53c47c,40,54),(0xc6134ac403b5ea61767d,40,55),(0x2ccfacc19eecc4d369,43,43),(0x1452e3038098f65a3ab8,43,46),(0x88116a2eb85ba49a377,43,48),(0x37dc62cc5554142b24f,43,49),(0x26b5f79ede0705544103,43,52),(0x11bfb20daedbb4720491,43,53),(0x24ad38d035c1a44e21e84,44,44),(0x85d56bc2ed2a25c8577d,44,51),(0x4c7a43cfe818aa177e8cd,45,46),(0xc3046da5ab792c78e8c7,45,47),(0xd51eba06a369a1a4ee4,45,49),(0x996b7cde436ab16b01c4,45,52),(0xab3dd904a3aa848dc84c,45,53),(0xd8a7904bffee51ae6766,47,48),(0x5adba16a0ed756672171,47,52),(0x238a03088cc6ca5587c13,51,54),(0xd4eac852f59e75b0255e,51,55),(0x1af28363ecd0116b5dd49,52,52),(0x4461d7906b83a40e8d86,53,53)]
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
theorem conclusion : AffineWireTree.Solves t2558 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2558

namespace W113Vega13.C04.N2562
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2562
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2562.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x19fc3,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1935012b01261907012c02]⟩,⟨2,0x28376,0x101001020011,[.raw 2 0x377dff5 8 0x13702012f020704]⟩,⟨2,0x2dfd8,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,14728,0x1001102111000,[.raw 2 0x1f5f57f 8 0x134020c04013302]⟩,⟨2,68636,0x110101010021,[.raw 2 0x35dddfd 14 0x137012f012c0224080131020304]⟩,⟨2,82444,0x1001010100120,[.raw 2 0x1f777df 14 0x131020137012f012c022402030a]⟩,⟨2,45289,0x1001010101120,[.raw 2 0x1f7775f 14 0x1310203040137012f012c022408]⟩,⟨2,17505,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13102012f012e012d022c08]⟩,⟨2,0x18917,0x1102111000,[.raw 2 0x3f5f57f 8 0x134020133020c04]⟩,⟨2,28876,0x1101211000,[.raw 2 0x3f5dd7f 10 0x1340201330222020c06]⟩,⟨2,92370,0x110012000111,[.raw 2 0x35f7fd5 8 0x133020134020c04]⟩,⟨2,67537,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013402]⟩,⟨2,20853,0x110101211001,[.raw 2 0x35ddd7d 12 0x12f012e012d022c08013102]⟩,⟨2,1595,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1330222020c06013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2562.length) := [(2704,0,0),(4945,0,1),(4743,0,2),(6338,0,3),(4994,0,4),(5904,0,5),(5736,0,6),(5351,0,7),(5010,0,8),(5839,0,9),(5050,0,10),(5481,0,11),(4255,0,12),(3891,1,1),(6426,1,2),(5499,1,3),(3589,1,4),(4245,1,5),(6709,1,6),(5984,1,7),(4013,1,8),(4498,1,9),(4937,1,10),(6750,1,11),(4002,1,12),(2883,2,2),(5050,2,3),(4603,2,4),(4342,2,5),(5457,2,6),(5566,2,7),(5623,2,8),(5173,2,9),(6151,2,10),(5780,2,11),(5522,2,12),(1899,3,3),(5330,3,4),(4253,3,5),(5306,3,6),(5473,3,7),(6364,3,8),(4850,3,9),(5606,3,10),(5019,3,11),(5691,3,12),(0x1d8cb,3,13),(99062,3,34),(24573,3,38),(23969,3,39),(77087,3,48),(0x88849,3,50),(0x1839e2,3,53),(2304,4,4),(7422,4,5),(4190,4,6),(4369,4,7),(6947,4,8),(6850,4,9),(5650,4,10),(3905,4,11),(4173,4,12),(2245,5,5),(5392,5,6),(5438,5,7),(5977,5,8),(5387,5,9),(4418,5,10),(4642,5,11),(7818,5,12),(2553,6,6),(4545,6,7),(5159,6,8),(5200,6,9),(5940,6,10),(5825,6,11),(2911,6,12),(2196,7,7),(5852,7,8),(5482,7,9),(6715,7,10),(5388,7,11),(3756,7,12),(2000,8,8),(5120,8,9),(4454,8,10),(4998,8,11),(7274,8,12),(2470,9,9),(4397,9,10),(4744,9,11),(7306,9,12),(2756,10,10),(5825,10,11),(6419,10,12),(3169,11,11),(2930,11,12),(0x12ab8d,11,35),(0x13f46a,11,36),(30084,11,45),(0x28dd9,11,47),(2082,12,12),(0x10ee1e,12,35),(77892,12,43),(0x1131e0,12,45),(0x158fcd,12,48),(15647,13,45),(0x71a7f,14,35),(1427,14,43),(0x41da9,15,36),(10334,15,45),(0x67476,16,45),(57566,17,47),(0x56c20,18,47),(60114,22,50),(0xfb65f,24,35),(0x213753,24,36),(0x1ebf8,24,47),(0x52fb0,28,36),(22473,28,48),(0x1d2f5,29,48),(36485,31,47),(0xff67f,32,36),(87358,32,47),(5183,34,43),(0x3267b,34,45),(0x2e441,34,52),(32058,35,38),(47210,35,39),(55990,35,43),(0x2adb5c,35,53),(0x53319,36,45),(0x26ecd2,36,51),(0x215ca8,36,55),(5335,38,47),(2060,39,43),(2080,39,46),(133,43,43),(1767,43,45),(44687,43,48),(21250,43,53),(0x1a3b6e,44,48),(99273,45,47),(2954,45,55),(0x7824f,46,46),(0xe57b8,46,47),(27920,46,48),(0x18d1c1,46,53),(8024,47,48),(53951,47,53),(0x24e37,47,55),(0x7accd,48,52),(0x2d698,52,53),(0xf6a4d,53,54),(26602,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(81,![9,15,-8,0,-18,18,-29,-31,18,12,29,-4,-40]),(21349,![4,2,3,0,1,-1,-2,-2,-2,-4,-2,4,0]),(400,![22,6,-6,-40,-4,-27,2,5,32,-11,10,-6,12]),(15887,![1,-1,-1,0,0,1,-1,2,2,1,1,-3,-4]),(33,![25,-11,-30,0,37,-12,-4,40,-6,0,-3,-2,23]),(1145,![29,40,-24,0,-1,-17,17,-15,-8,6,-25,7,-29]),(1389,![17,23,19,0,-28,-40,2,27,10,-18,40,2,2]),(571,![9,-12,-6,0,-6,15,-24,14,13,9,19,-3,-40]),(1009,![8,29,-36,0,4,-40,17,-17,19,23,1,7,-21]),(601,![16,-7,-3,0,27,7,-35,-25,39,3,-40,-30,14]),(948,![17,6,-9,0,37,-22,11,0,-20,-20,-8,19,40]),(374,![20,-7,-40,0,3,-3,18,13,11,11,33,-5,-7]),(990,![1,34,7,0,-22,-24,24,6,-20,-20,10,40,-40])]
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
theorem conclusion : AffineWireTree.Solves t2562 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2562

namespace W113Vega13.C04.N2564
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2564
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2564.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x5c9e0,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1935012b01261907012c02]⟩,⟨2,0x2ff2b,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,44744,0x110101011201,[.raw 2 0x35ddd7d 10 0x1380135013306013102]⟩,⟨2,25152,0x1001010200110,[.raw 2 0x1f77fd7 12 0x1310201350133012e020a08]⟩,⟨2,67069,0x1002010100110,[.raw 2 0x1ff77d7 10 0x1310201380135012c06]⟩,⟨2,21751,0x110101211001,[.raw 2 0x35ddd7d 12 0x1350133012e020a08013102]⟩,⟨2,18568,0x1102111000,[.raw 2 0x3f5f57f 8 0x134020133020c04]⟩,⟨2,37544,0x1001010201110,[.raw 2 0x1f77f57 14 0x131020304013501330130020a08]⟩,⟨2,41521,0x110012000111,[.raw 2 0x35f7fd5 8 0x133020134020c04]⟩,⟨2,43781,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013402]⟩,⟨2,9321,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1330222020c06013402]⟩,⟨2,0x1c069,0x101001210011,[.raw 2 0x377ddf5 25 0x2d302d2c022b50230e1d041c121a02131012020d5a15013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2564.length) := [(6968,0,0),(12775,0,1),(12820,0,2),(13755,0,3),(13996,0,4),(13549,0,5),(14057,0,6),(13972,0,7),(13678,0,8),(13658,0,9),(14113,0,10),(13908,0,11),(14097,0,12),(0x8aa4e,0,45),(7903,1,1),(15861,1,2),(13154,1,3),(12649,1,4),(13610,1,5),(12600,1,6),(12627,1,7),(13279,1,8),(13371,1,9),(12378,1,10),(12859,1,11),(12466,1,12),(7880,2,2),(13138,2,3),(12784,2,4),(13503,2,5),(12591,2,6),(12790,2,7),(13280,2,8),(13292,2,9),(12493,2,10),(12806,2,11),(12466,2,12),(6871,3,3),(13738,3,4),(13723,3,5),(13726,3,6),(13736,3,7),(13748,3,8),(13743,3,9),(13759,3,10),(13750,3,11),(13740,3,12),(0x4bf41,3,15),(62560,3,16),(0xf8664,3,19),(57018,3,23),(0x929cf,3,45),(0x371540,3,47),(0xce68d,3,53),(6977,4,4),(13477,4,5),(14185,4,6),(14000,4,7),(13652,4,8),(13694,4,9),(14211,4,10),(14024,4,11),(14234,4,12),(0x2a7fc4,4,36),(0x1f1da6,4,53),(6970,5,5),(13366,5,6),(13451,5,7),(13796,5,8),(13782,5,9),(13308,5,10),(13527,5,11),(13294,5,12),(7137,6,6),(14195,6,7),(13630,6,8),(13570,6,9),(14428,6,10),(14035,6,11),(14346,6,12),(7004,7,7),(13614,7,8),(13660,7,9),(14219,7,10),(14014,7,11),(14316,7,12),(6881,8,8),(13756,8,9),(13609,8,10),(13682,8,11),(13613,8,12),(6861,9,9),(13593,9,10),(13608,9,11),(13574,9,12),(7268,10,10),(14109,10,11),(14548,10,12),(0x2fd84,10,50),(6943,11,11),(14065,11,12),(0x15b1b4,11,35),(26240,11,43),(0x19ab9f,11,45),(0x303a9,11,55),(7230,12,12),(0xdc733,12,24),(0x6cfc6f,12,35),(0x49db59,12,45),(0x367ca0,12,47),(0x31943,13,46),(0x6b7d6,14,35),(15086,14,43),(0x18da3,14,46),(26143,17,43),(0x2cdc3,17,46),(125,18,43),(0x546d7,18,45),(47982,24,35),(25059,24,43),(0x8ed12,24,46),(83584,24,47),(85995,24,55),(0x6ee64,26,46),(2682,27,43),(40516,27,48),(0x678fe,28,48),(0x30015,29,48),(0x20ce3,31,45),(0x4eb4c,32,48),(0x69398,33,46),(0xa43b2,33,53),(0x10e76f,34,36),(0x18c13,35,49),(0xf40a9,36,36),(0x91740,36,45),(0x195a39,36,50),(0x12a8c7,36,53),(0x1415c4,36,56),(0x4758a,40,48),(3778,43,43),(9824,43,44),(52333,43,46),(64414,43,50),(76137,43,51),(85941,43,56),(0x3f07b,44,45),(0x13e7a7,44,50),(39055,44,52),(18206,44,54),(0x1b7089,44,56),(0x7dd25,45,53),(0x23e4f7,45,55),(0x13dda3,46,56),(0xe00b7,47,53),(0x55350,48,48),(0xce98b,48,50),(0x72e28,48,51),(0x489054,50,53),(0x49cfe9,50,55),(0xc0db1,52,53),(0x271f5,53,54),(0x1fec9a,53,56),(0x2a479,55,55),(0x48f87b,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1481,![0,3,-4,0,4,0,-2,4,1,-2,1,-3,-3]),(352,![3,-31,36,0,-38,3,25,-40,-10,20,-11,27,29]),(9831,![4,0,0,0,-1,1,-2,2,0,-3,-3,4,1]),(69020,![4,-1,1,0,-1,0,0,-2,2,-1,3,-1,-4]),(205,![19,-38,-33,0,23,-21,33,27,-6,-6,40,19,39])]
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
theorem conclusion : AffineWireTree.Solves t2564 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2564

namespace W113Vega13.C04.N2565
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2565
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2565.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x5a0a8,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1935012b01261907012c02]⟩,⟨2,87575,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0x269b2,0x1001010200110,[.raw 2 0x1f77fd7 12 0x1310201350133012e020a08]⟩,⟨2,0x1d2d8,0x1001010201110,[.raw 2 0x1f77f57 14 0x131020304013501330130020a08]⟩,⟨2,32667,0x112011000011,[.raw 2 0x35f5ff5 11 0x12c021935012b01261907]⟩,⟨2,39139,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02012f02]⟩,⟨2,48834,0x110012000111,[.raw 2 0x35f7fd5 8 0x133020134020c04]⟩,⟨2,70219,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013402]⟩,⟨2,75117,0x101001210011,[.raw 2 0x377ddf5 23 0x5380f300a2c012b0a23061c041a0412040d1913013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2565.length) := [(5251,0,0),(11959,0,1),(11671,0,2),(11558,0,3),(11817,0,4),(11073,0,5),(11664,0,6),(11804,0,7),(11561,0,8),(12052,0,9),(11215,0,10),(11721,0,11),(12195,0,12),(6152,1,1),(12188,1,2),(11216,1,3),(11864,1,4),(11278,1,5),(11421,1,6),(11105,1,7),(11188,1,8),(11245,1,9),(11048,1,10),(11304,1,11),(10970,1,12),(6280,2,2),(11230,2,3),(11830,2,4),(11088,2,5),(11175,2,6),(11311,2,7),(11294,2,8),(11229,2,9),(11356,2,10),(11096,2,11),(11479,2,12),(5884,3,3),(11568,3,4),(11771,3,5),(11698,3,6),(11752,3,7),(11758,3,8),(11721,3,9),(11751,3,10),(11726,3,11),(11770,3,12),(0x92325,3,15),(0x114a71,3,17),(0x1f0a9,3,19),(29083,3,20),(0x446b1,3,24),(92213,3,26),(0x23cb7d,3,45),(0x1c8d91,3,47),(0x183044,3,54),(5602,4,4),(11822,4,5),(11527,4,6),(11441,4,7),(11539,4,8),(11348,4,9),(11658,4,10),(11534,4,11),(11218,4,12),(85773,4,29),(0x259ecc,4,36),(0x4e70b,4,56),(5754,5,5),(11803,5,6),(11869,5,7),(11744,5,8),(11997,5,9),(11494,5,10),(11834,5,11),(12070,5,12),(5892,6,6),(11586,6,7),(11655,6,8),(11706,6,9),(11583,6,10),(11799,6,11),(11485,6,12),(5876,7,7),(11787,7,8),(11604,7,9),(12003,7,10),(11633,7,11),(11701,7,12),(5886,8,8),(11695,8,9),(11860,8,10),(11686,8,11),(11832,8,12),(5764,9,9),(11857,9,10),(11695,9,11),(11355,9,12),(6020,10,10),(11658,10,11),(12340,10,12),(0xada7c,10,24),(5909,11,11),(11520,11,12),(0x2fa0ae,11,45),(18723,11,46),(0xbee3a,12,12),(0x74d65,12,13),(0x75bf6,12,14),(0xa798db,12,35),(0x1d852,12,43),(0x35e71a,12,45),(86126,13,13),(0x3f8d3,13,46),(0x2304b,13,47),(0x6cde6,13,56),(0x394ff,14,46),(0x4efe5,14,48),(0x1d915,14,55),(24765,15,52),(24027,15,56),(6130,16,43),(6143,17,43),(0x25a95,18,45),(6706,23,43),(6729,24,29),(0x1c17d7,24,36),(2061,24,43),(0x64efd,24,46),(0xb2e4e,24,47),(0x2163a,24,52),(0x39338,24,55),(0x125d44,24,56),(87890,28,36),(0xa7d0d,28,48),(0x1d6b1,28,56),(55651,29,46),(54207,29,54),(43078,29,56),(0x3809c,32,36),(0x5483c,32,48),(0x8d641,32,55),(88005,32,56),(34665,34,54),(0x337b3,35,55),(0x1d114,36,43),(0xa9fbb,36,45),(0x4870b,36,50),(73844,36,53),(2222,39,43),(1090,43,43),(54748,43,45),(31215,43,46),(77468,43,49),(4282,43,52),(37645,43,53),(0x213464,44,47),(0x2b73e8,44,56),(0xa4626,45,45),(85653,45,46),(0x19327,45,53),(0x18a4a0,45,55),(0x1950d,46,53),(0x1cbde,47,52),(0x6245b,47,53),(0x7ca17,48,53),(25241,50,52),(78210,51,55),(0x15f1d0,52,53),(0x3c339,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(19187,![0,1,-1,0,2,-1,-4,3,2,0,1,0,-3]),(1175,![40,-5,4,0,-18,22,-4,-10,0,-20,16,-5,-28]),(979,![3,17,-27,0,9,7,20,-14,-10,7,-40,17,-33])]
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
theorem conclusion : AffineWireTree.Solves t2565 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2565

namespace W113Vega13.C04.N2566
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2566
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2566.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x4d7b387e3b8b15a665fd4,0x200100111100,[.raw 2 0x3fdf55f 10 0x136020404012c020c04]⟩,⟨2,0xb218e66dbe5a88a44b9be,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1935012b01261907012c02]⟩,⟨2,0x4e7c33c95b1d545b2874a,0x110012000111,[.raw 2 0x35f7fd5 8 0x133020134020c04]⟩,⟨2,0xf971d8413fd10c78d776,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013402]⟩,⟨2,0x4dbeeea87baad40285bb0,0x200100101100,[.raw 2 0x3fdf75f 27 0x13602012a0329012703261e210a1f1e1a0a160a1201880d02d415]⟩,⟨2,0x1388b1d3a32298eaf294e,0x100100201100,[.raw 2 0x37dff5f 25 0x13602192f012901260a200a1f0a1d221914160a0d140a5515]⟩,⟨2,0x5a6d64e454bb16f8b04c,0x1102111000,[.raw 2 0x3f5f57f 8 0x134020133020c04]⟩,⟨2,0x66fe0a2ee63c2bd4c6d2,0x1110010200111,[.raw 2 0x15f7fd5 27 0xf360a330531052f052d282414231e220416060e0a0d1e17013402]⟩,⟨2,0x15ae1cca3dc9f7a1875a0,0x1001010200110,[.raw 2 0x1f77fd7 12 0x1310201350133012e020a08]⟩,⟨2,0x19b1bb42d5bcc3840728,0x110100201100,[.raw 2 0x35dff5f 26 0x136020a0403290127022614210a1f1e1a66190a150a12029813]⟩,⟨2,0x1e4a7814cc5fc754e366,0x1001011210011,[.raw 2 0x1f75df5 26 0x3290127022614210a1f1e1a66190a150a120298130136020a04]⟩,⟨2,0xa0bf1809959bb6f3fa98,0x1201011010011,[.raw 2 0x1f75df5 23 0x1936012b021f0219021808170212160d1e110136020a04]⟩,⟨2,0x1d4a1578160f426291c76,0x110101210001,[.raw 2 0x35dddfd 14 0x13501330130020a080131020304]⟩,⟨2,0x28bf0887d83033bab4ab4,0x1001010201110,[.raw 2 0x1f77f57 14 0x131020304013501330130020a08]⟩,⟨2,0x26bef5e9969d29ffeb4c,0x1000100110120,[.raw 2 0x1fdf5df 37 0x1e1357d3101e13001e12f1a2b062902de2414191418140f320d01c80c04a619012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2566.length) := [(0x202cd45ddc289515ae7a6c,3,13),(0xe37d90f0737944d9042fc,3,17),(0x153289e4b26cda63c769ac,3,26),(0x1988e883a0c8e3bbe8fb4,3,33),(0x294a2e5648f1b4440bf9c,3,38),(0x663dd7501452882e0dcee,3,43),(0x921724eb91242a5bc962c,4,20),(0xed2af85156b993980505c,12,14),(0xf7ba6b9f94dfa826aa180,12,33),(0x1d535349428519ebfb732,12,38),(0x6184602afe4170337b148,12,43),(0x428b9033d145b46860688,13,13),(0x1255d10d4604900d978c8,13,14),(0x2a40ce0c5637e3ffb0ea8,13,29),(0x46e1c241c8471ce641c0,13,43),(0x411d1a9f0fcdd6084be0,14,35),(0x2c74357a66f07fde5d5a6,14,54),(0x162712d43f6f5558ed802,15,53),(0x35b0163602617ad7dcc5c,16,24),(0x158f673f9dfd1b22f6c6,17,43),(0x1ef76c2605999bf429662,17,54),(0x68b7585703f8b89b0760,18,47),(0x4d7f1d6bb65cbbf501ada,18,53),(0x301fc4fe2ed3fa49e3662,19,52),(0x330442a0afbe4ca70e6f6,20,47),(0x93ebb0c4493c913445566,21,51),(0x50dfef965934a985501a4,22,24),(0x872e97948222407cbe8e6,22,45),(0x163b3fe0ea949f853588e,22,47),(0xdabf96bfe774539bf12de,23,47),(0xeb9c347c9116b07e8ba0,23,52),(0x3d004a9b1baa71f9cdbce4,24,36),(0x3631c098e023caf35c84,24,43),(0x11b533cf49f644b208b0a,25,52),(0x1c80f31d3b50727ead1054,26,36),(0x2e472942ccef76ec37784,26,47),(0xb1664b1d92988688cd518,26,53),(0x3365e73ac5b08fe2c5546,26,54),(0xa2a2e84c492d0d0a19444,28,36),(0xf014830a3560680f5388c,28,47),(0x31a6f9d783799bf1d90c4,28,54),(0x1c392f721c1258c942b20,29,29),(0x8bd68d95142d4138569f6,29,50),(0x71c7a7021e56e2004b3fe,30,47),(0xf0127d5dc87ac9cf2d270,31,35),(0xbfc2393f08442d0d8691c,31,36),(0x71417acc9708c768fa374,31,44),(0x5ec412768aad345b66c74,31,50),(0x6b483b499e41720011730,32,36),(0x10751e8e7a3e09ba558ed6,32,54),(0x39c76a39276798305aba58,33,36),(0x54caf793ff4373675c0bc,33,47),(0x19f637baaeeaa48eb57ec,33,52),(0xa559eecd3d1ce96f71476,33,54),(0x2bc881a2ce677c3e32be24,36,50),(0x3425d3cd89be8b84a3c9c6,36,51),(0x3463b558e515168cad9,38,43),(0xb10cd8bf394c3db51ea9,38,54),(0xb6683429549903ca70b,39,43),(0x12cc475aafd144b4abc5c,39,45),(0x7f35b2d74962edf36186,39,47),(0x624218e51904e8578322,39,52),(0x8a9891748f1687ef352a,41,44),(0xb130ffe541e45d221352,41,52),(0xb5d008f4bc76a739c3d1,42,47),(0x1506d46a6c91ed3cfee16,42,54),(0x42d93cd7747b8c753ab,43,43),(0x1bd4488bb182a69d58de,43,46),(0xc5e30bd4ed55a7d81b38,43,47),(0x11c4d1f4921c5538c3e73,43,49),(0x69e485b81e82893e95fc,43,53),(0x126ead4b7826237c9a698,43,54),(0xa494edfed406fc7b2cda7,45,54),(0xfa0bd186d2ff63dd968d,46,52),(0x2af7d9018aaee69d121a73,46,53),(0x2175b585789fa2b4c85fc3,50,50),(0x11f4ac52ce2228edfaf4d6,52,52)]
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
theorem conclusion : AffineWireTree.Solves t2566 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2566

namespace W113Vega13.C04.N2573
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2573
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2573.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x44db0819db96b5671c144,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0x160138a168946fff14f2a,0x110101211001,[.raw 2 0x35ddd7d 14 0x1380130012f012c01280a013102]⟩,⟨2,0x111608b6da3f99670efbe,0x102111100,[.raw 2 0x3fdf55f 12 0x1350134012d06012c020c04]⟩,⟨2,0x228a7b3051cb98a3dd9a8,0x210010001111,[.raw 2 0x3df7f55 10 0x13a0201360131013006]⟩,⟨2,0xacbeacb43ed281c96c6a,0x110010002111,[.raw 2 0x35f7fd5 8 0x13a020134020c04]⟩,⟨2,0xf17c620a952a12ee64e6,0x110012000111,[.raw 2 0x35f7fd5 8 0x133020134020c04]⟩,⟨2,0x3abc73969e326e3348dbe,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13802013402]⟩,⟨2,0x368135c44c78d4c7f048e,0x1112010000111,[.raw 2 0x15f7fd5 6 0x13902013402]⟩,⟨2,0x2c1a186d8e981a490e438,0x100101211001,[.raw 2 0x37ddd7d 14 0x13801300128060131012f012c06]⟩,⟨2,0x2a0e41d8b0b05899723d0,0x1102111000,[.raw 2 0x3f5f57f 8 0x134020133020c04]⟩,⟨2,0x460d723482b318228b00,0x1101112000,[.raw 2 0x3f5d5ff 6 0x13402013802]⟩,⟨2,0x1aa5f9f92079b36e00d42,0x1010110101120,[.raw 2 0x1dd775f 21 0x5380535052f052e14240219021606141411013b02]⟩,⟨2,0x24c34f48d35e385714f0,0x1010110121100,[.raw 2 0x1dd775f 8 0x12f020704013b02]⟩,⟨2,0x912729164e3ef0a3d0a2,0x1001010100120,[.raw 2 0x1f777df 14 0x13102013b012f012c022402030a]⟩,⟨2,0x1d307898c9ff97420d6fe,0x1001010101120,[.raw 2 0x1f7775f 14 0x131020304013b012f012c022408]⟩,⟨2,0x630c1d6bd7c843c4f9862,0x101001020011,[.raw 2 0x377dff5 8 0x13b02012f020704]⟩,⟨2,0x634cc47c211a740492c8,0x1112101011001,[.raw 2 0x15ddd7d 6 0x13602013202]⟩,⟨2,0x474d2f6c56fe8b413474,0x1011010201110,[.raw 2 0x1d77f57 16 0x131012f012c0203080130012d012c06]⟩,⟨2,0x5c37f91ee5cfd3244b60,0x1001100111201,[.raw 2 0x1f5f57d 8 0x12d020904013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2573.length) := [(0x16ce051618dcb61380fc14,12,18),(0xa25ad44953b880dc6da2c,12,43),(0x1285c524b65d52a0c6f100,12,59),(0x16d1beeedbc3b8f8321b8,13,13),(0x3082a4fead03b37b46ec,13,14),(0x22e614cf10f8decc4616c,13,23),(0x11ec79843f7c9128fa17a4,13,45),(0x5de8dcce42c83bb8ac80a,14,44),(0xe97cd93e8e580ee408de2,14,53),(0x4b15897c68c1d2c700b6,15,45),(0x64b667953c1c4e63b20b2,15,47),(0x5b2136a0be2f67764ff46,16,45),(0xfa7810236b4d1af3ae732,16,58),(0x209d1672674ab07a2f760,18,18),(0xe18b2bfd57a77f47304a6,18,47),(0x176cd073a49e284ca0c678,18,48),(0x23d31902d1fdb38f6e404,18,56),(0x6b3d7e7d0a0b76cefd8,21,24),(0x29eb6ddb894ef291e4448,21,36),(0x4a5ee2dd837fb6a423448,22,24),(0x4d4192d5b12c068e5cf1c,22,34),(0x6dd04e877e0176a978a9c,22,50),(0x56a58b3a73d97556b93a4,22,57),(0x892f19fdf38baa0e7cf8,23,23),(0x1a14662269e3cd8f6bbf0,23,36),(0x2a3531f3d7a135ebfeeec,24,25),(0x8798af5d19d1ffa090458,24,35),(0xe82c69e2f4789868eba30,24,36),(0x29152a83aeb96a31f60a,24,43),(0xd0c345ca7748e53ca3d32,24,47),(0x128d612d97b8e0a430cc36,24,52),(0xc611e51db1e8be186524c,24,53),(0xa25ad15e356009e2e4990,25,36),(0xd65885b2c45fc76d4499c,27,36),(0x556802d3406d20a8b6c38,27,47),(0x3936c323521d7908ebdd8,28,36),(0x844d4491ec51224df9dda,28,47),(0xd091d95df864a59e3ae04,28,48),(0x1b8b57378af0ce8732198,29,29),(0x8e5b1ebc04c08ca2a4ca,29,43),(0x168d102fa9486eec51f9d4,29,44),(0x21b4314e1307b0ad0e650,29,48),(0x4a254e1bf51f0dc509f9a,29,53),(0x6ab31bd5ed60fcefc97c6,29,58),(0x63aae3cf683b2dd0278ea,31,58),(0x9309df3690a75a7e823c0,32,36),(0x15b366ca3bbb59794275c,32,47),(0xdc6cb92a3de8199964f90,32,58),(0x1d05f564ace85cb5e7cc4,34,43),(0x2397abf62ac158a8bab22,36,38),(0xd3caa09d73f515ffb0b2,36,41),(0x33475bf289b72e5a36e330,36,51),(0xd7ccdbb19b0dd7a39019,38,47),(0xcb9f34c4980438f7b69a,38,53),(0x96723d6890de9a30ae5,39,43),(0x52fb14bdc20a4a0016d5,39,47),(0x11246e747201b688d4a4c,39,52),(0xa5740d405cb155bd8376,41,45),(0x2b74d9304d6abe3913cf,42,47),(0x494263071eda4d401f00,42,58),(0xd4fbd4ce07db9963c41,43,43),(0x3be2e9f4594754499d5fe,43,48),(0x751b1c364f1e732a247f,43,57),(0xc87d193d5325fdc21c8a1,44,44),(0x6159a07d225a867b8a758,45,48),(0x1eaf53c38aed846e0caba7,45,56),(0x42c605f7e94aed457c773,47,48),(0x1004ee8abdd7be9b0aed3,47,58),(0x6c0f9b7b0f887ef8c07c3,49,52),(0x25349890311087960f366,53,53),(0x384712cf029efccf5b364,56,56),(0x1eb6d0696063aef3877a83,56,59),(0x7d7ea9eb85aa51e2d92ec,59,59)]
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
theorem conclusion : AffineWireTree.Solves t2573 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2573

namespace W113Vega13.C04.N2574
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2574
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2574.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1e643b9789cc4ba9f622,0x1010110201100,[.raw 2 0x1dd7f5f 28 0x13b022d3a2d322d30042b46230a1d1a1c121904132012160d018717]⟩,⟨2,0xe61dd1902d0574fe79c,0x102111100,[.raw 2 0x3fdf55f 12 0x1350134012d06012c020c04]⟩,⟨2,0x1ca4527c358110acccc6,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0x2b6139fdc8c6e75683e,0x1101112000,[.raw 2 0x3f5d5ff 6 0x13402013802]⟩,⟨2,0x938ee95fc36a22368ce,0x1001010200110,[.raw 2 0x1f77fd7 14 0x1310201380130012f012c01280a]⟩,⟨2,0x1375a2bfdeaa0528bb66,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13802013402]⟩,⟨2,0x2d3b0544a2ef13853d68,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013402]⟩,⟨2,0x6a5d871a8b4985e9c00,0x1112010000111,[.raw 2 0x15f7fd5 6 0x13902013402]⟩,⟨2,0xb848a5e4482c177898a,0x1011010201110,[.raw 2 0x1d77f57 16 0x131012f012c0203080130012d012c06]⟩,⟨2,0xd171f080cf87adae33a,0x110101211001,[.raw 2 0x35ddd7d 14 0x1380130012f012c01280a013102]⟩,⟨2,0x3821a34b451e7ef4e8c,0x1112101011001,[.raw 2 0x15ddd7d 6 0x13602013202]⟩,⟨2,0x8e5fbd98fae643bcd5e,0x101001210011,[.raw 2 0x377ddf5 28 0x2d3a2d322d30042b46230a1d1a1c121904132012160d018717013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2574.length) := [(0x7554d836602634a885fc,12,14),(0xf30caf82cc35628c320,12,18),(0xdf45eac9c01ec442728c,12,24),(0xa9d3b2e27c819a4b838,12,43),(0x13e0c6858977494592ff2,12,45),(0x4132e0000b69b42650c,13,13),(0x166d5d1204b42e881114,13,24),(0x2824c0288823a95b5808,13,25),(0xf29f4f95b85d9e17d334,13,36),(0x39ac1a04fcbc0703d6c,13,43),(0x24fbde2ceff18a654d10,13,45),(0x5943db811cc697b7971e,13,56),(0x2b8b48b16299dff2bb38,13,58),(0x33dd4c30e34470ccb8e,14,48),(0x773346305394a1902f2c,14,56),(0x39a9f011295d6c75d50,15,43),(0x386e9b605a7e57f3354,15,58),(0x11fb7b0d42f86cd17f8,16,43),(0x2ff5cb7e2334fe14ffee,16,45),(0x385fe247f57d53996cbc,16,52),(0x501218c93286c8879978,16,58),(0x2df019559b5a6f7901c,17,43),(0x4fe1a2374f8145fe8578,17,48),(0x18a39835f1f60538438,18,18),(0x6ef61c8ad6c54f681120,18,35),(0x124ca9f1a73a09565c2,18,43),(0x1942e5c94c332e03f698,18,48),(0x5aad14257f6dc8c2a70,19,43),(0x260ac8f6103d9f3ebdb8,20,52),(0x3305976d0d4174286c70,20,58),(0x25e92062430ef429a66c,22,24),(0x1b7722f2f9aae3cceb8,22,29),(0x4d6dc2f91247f5ae60c,22,48),(0x42293c99a184fc3eff4e,22,58),(0x174cff199e08350dd3bc,24,34),(0x64d5e7db1358e97517c0,24,35),(0x2a6561ade15d01637318,24,46),(0x5832997dacc85a7c7b1e,24,47),(0x1652f19a2c758c6b611a,24,59),(0x44e54f568d20e33d390,25,25),(0x3b6462b0d49eea2444ae,25,45),(0xa10ce66826395e48df4,27,29),(0x3c57bf67ae5ef50b0ba4,28,29),(0x4cc65b20b98b372802b6,28,48),(0x1327902f655fa733e788,29,31),(0x2bace6f710593a479f0,29,38),(0x28f8d30b78ea4e2946,29,39),(0x1032116ed3f73f1c086,29,43),(0x60c5525214930421ef14,29,58),(0x34c27e45780ec43df3fa,29,59),(0xffc672ca164ca70d7d8,30,58),(0x120606d4e471f4154684,31,47),(0x176a0bc0f85e1be5258,32,47),(0x88d691b820299e164b9e,32,58),(0x6fbefae0e56753316802,35,46),(0x64e2e22eee88a6f4ad64,35,48),(0x81bb545d6114c66f4eda,35,56),(0x9dc56a858011c19686a0,36,45),(0x135ea21da003d04e2cd6e,36,50),(0x41a20f730e112843a0,39,52),(0x21140d25ea628b686b14,40,59),(0x43dfbb95b4194d07d8,43,43),(0x7137a33b756272d0ad,43,47),(0x350a38eccb1482b3de1,43,48),(0x7ec571562b5d42f240f,43,49),(0x17b32e1dd342e34f901,43,57),(0x256846c01dc729fcf2ae,44,45),(0x9e5029c8e1d9fe743d3f,45,46),(0xff64387c1c9424b6ac8b,45,48),(0x208db548fb6b99363b8cf,45,56),(0x361435a8bb75881db906,46,47),(0xb6c393098fcbc5c00ee9,46,54),(0x14433a15a855ac71e115,47,47),(0xa4c60e83a1f37f7d47fb,47,52),(0x198875d337d13e70d2986,47,59),(0x7f29a55ade3b954d09fb,50,59),(0x1bfd2ad8b772f05d65380,51,59),(0xaa9b663517dc8ba7c518,53,53),(0x9584a592c546fa3e1b2,54,56),(0x1604a3530bd09a84da9b,58,58)]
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
theorem conclusion : AffineWireTree.Solves t2574 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2574

namespace W113Vega13.C04.N2579
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2579
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2579.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x8e8449d87713d468f2e2,0x1000100111120,[.raw 2 0x1fdf55f 12 0x13e0131012f022408012c02]⟩,⟨2,0x571a8e33b8c51951cce22,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0x27f217755ca3f8127453e,0x110101011021,[.raw 2 0x35ddd7d 12 0x13e012f012c022408013102]⟩,⟨2,0x201bc6622f4c6758f340e,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02012f02]⟩,⟨2,0x20ca2e1a2cb3443343fd2,0x110012000111,[.raw 2 0x35f7fd5 8 0x133020134020c04]⟩,⟨2,0x1927860df4f9e9c40f0ac,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13802013402]⟩,⟨2,0x16aeb87603b5fb5797590,0x1112010000111,[.raw 2 0x15f7fd5 6 0x13902013402]⟩,⟨2,0xd233578dec0dd7717d22,0x1010110100120,[.raw 2 0x1dd77df 23 0xa3c053a05350f32052f1e2402140210060d1413013e02]⟩,⟨2,0x1eccbcd85e568b521231e,0x1001010100120,[.raw 2 0x1f777df 12 0x13102013e012f012c022408]⟩,⟨2,0x11e5652250f0426c65b30,0x10110101120,[.raw 2 0x3dd775f 14 0x132012f012c022402030a013d02]⟩,⟨2,0x2b97e1ec71c17db1bd968,0x101001011021,[.raw 2 0x377dd7d 23 0x13e020a3c053a05350f32052f1e2402140210060d1413]⟩,⟨2,0xbb9c4851cda69969b996,0x110001001211,[.raw 2 0x35fdf75 27 0x13e013c013506193c193b193a19331930012b012928180a0d4b13]⟩,⟨2,0x103da6e98713cffe02390,0x1101001010021,[.raw 2 0x177ddfd 14 0x13d020132012f012c022402030a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2579.length) := [(0x232b90cd8b3a1d007bdf6,12,43),(0x1f0d81f3bdf1f52f1bf00,13,14),(0x3e9950a305d93bdc96c4,13,23),(0x26d20c755ae3891707324,13,25),(0x4adb741877f1fa07688,13,43),(0xd5c566f2421f0b803f868,13,45),(0x45b6a9cf88e9415b81bee,13,61),(0x894ece4e3e874b0c05200,15,36),(0xb928124569432ffa566c,15,46),(0x23f485d212b07be9a4f9a,15,47),(0x2ac8e78c0e8071c70d5e6,15,48),(0x3f854e94c71637fc1c9c6,15,60),(0x763389c99548fad65585a,16,45),(0x439e3f64b22ef4ff6f062,17,47),(0x4f92c84159fbec9ff8dc2,17,48),(0x44502c751d484510b06e4,17,60),(0x7f88c9cb06002a18be43e,18,47),(0xbe6616d5d5cccbac727fa,18,48),(0xeb6af645c2e4d323dde6,19,48),(0x6490d299e62dc80094ba4,19,60),(0x2e6b3df517e137c50967e,21,60),(0x48c142dd84b6f45693700,22,24),(0x3a91ab4b51f2d2aeaf7d4,23,50),(0x6078e5e69413426491200,24,25),(0x2ff173cec371481ad4878,24,29),(0xe95f2f89a7d6d3a8b278,24,36),(0x28a0dafb7b388847af7c,24,43),(0x80564df3b27bfb140d060,24,46),(0x7d49669fae6f5cdb57652,24,47),(0x799febd531ed31cdbf006,24,52),(0x2d861474e4ab6fe0813e,24,53),(0xdb1de55bde2389c49364,25,25),(0xa65cde4d11cc5ae3a93d0,25,48),(0x4f2cee77b7d85b2f3db56,25,58),(0xa5100c0e6e9d323daea60,25,60),(0x2ff244827979b98f97e6c,26,36),(0x7fb532b9df74ff119b150,26,48),(0xfcddc2940f13ad330a25a,26,56),(0x10a2f95e8bf17d3d3d19c,26,60),(0x1bddc4aff0cdb00cdb3b0,27,36),(0x3a7832082ec69282704e4,27,50),(0x2d7b6a9ccbefef888f99c,27,53),(0x453a5dd6c39e6c87d4c74,28,36),(0x1e0f5a3fc1cebda842938,29,29),(0x5135ff9b502d74bca36bc,29,31),(0x5973393efbb10d7ff575c,29,44),(0x6c6b9b3bc2d8fc3f06208,29,52),(0x6bccfa68d94bdf2fa03b4,32,36),(0x382b0e23637aefd041f68,32,48),(0xbd83ab6eeb69518be79ea,32,56),(0xdba515f824aa396ef2764,33,36),(0x8b908408da0bf9dc4be0,33,56),(0x17c630fcede9cf0eb7b68,35,43),(0xdf0a0a77a71a6fd65b162,35,61),(0x18474f0d9fd19e8eea48f4,36,59),(0x3c7449b175df239359b,38,43),(0x56a9c7d8765f2e3fc213,38,62),(0x8ae4798ba55440e981e,39,50),(0x81a1f786177294e63114,39,53),(0x21ffd3de5964aa7af085,41,53),(0x1b7194392da9d79cfed3,41,60),(0x198cbbd286df1b539881a,42,50),(0x15c4e46067c0a90406802,42,53),(0x191c388fe592bdb1a5999,42,60),(0x5cd3928e496f90572629,43,47),(0x13eb0c3b33a4eaebb5ab4,43,48),(0xb4926fa395eaa0f57cbc,43,49),(0xf71d6fc1485a18e221f,43,53),(0x45270dd5d50c986f5ac6,43,56),(0x337f640370a53909f9a2,43,60),(0x733db72e0dbd68d009ed,43,61),(0x2df6e5f1a45b7c4e521d6,45,47),(0x232a41521dba3d4085b4d,45,48),(0x2406f57eb952a971f5e9f,45,56),(0x18d1c4c2e4d0775a48a60e,46,47),(0x2c44b7282395b0a9acbd0,47,47),(0x3dbe7170bd22da3bd9c9b,48,48),(0xee7a787aa48a3084362a0,61,61),(0x86efc09e03450f792d397,62,62)]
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
theorem conclusion : AffineWireTree.Solves t2579 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2579

namespace W113Vega13.C04.N2580
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2580
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2580.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x83cdefb0b5e1279bf8754,0x210110101100,[.raw 2 0x3dd775f 12 0x13e013b012e020308013d02]⟩,⟨2,0x5b7fd607cb5b3b75b40e2,0x2010110101100,[.raw 2 0x3dd775f 8 0x13e020304013d02]⟩,⟨2,0x957233854dc484a94b856,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0x87d79c40a26e23b816c46,0x1000100111120,[.raw 2 0x1fdf55f 14 0x13d0132012f022402030a012c02]⟩,⟨2,0x8b28a7007d6741d090d6a,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,0xf858dde97f7d2eb818d6a,0x1001010201110,[.raw 2 0x1f77f57 14 0x1310203040130012f012c020008]⟩,⟨2,0x55f34b6bb057437814d2a,0x2101001010011,[.raw 2 0x377ddf5 8 0x13d02013e020304]⟩,⟨2,0x3ca07488711020a449456,0x1110010001211,[.raw 2 0x15f7f75 14 0x13802013b013a01350134012d0a]⟩,⟨2,0xd51755462f8bd9d9f2ca,0x2110010001111,[.raw 2 0x35f7f55 6 0x13802013a02]⟩,⟨2,0x4b20567169ca71734de80,0x1210010001111,[.raw 2 0x1df7f55 32 0x13802323d01af3b4b3a7d34193201fa30022703263222141d0a181e1202f719]⟩,⟨2,0x1ab03fd4b170a11fb6ac8,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13802013402]⟩,⟨2,0x101e0af5ff523162368c06,0x1110012000111,[.raw 2 0x15f7fd5 32 0x1e3d3c3c3c385f351e301e2d01263c240a1f16190217240e0c0d01b41b013402]⟩,⟨2,0x6a0f93d44ad8fb011115a,0x1110010001121,[.raw 2 0x15f7f5d 11 0x138021934012b01291907]⟩,⟨2,0x4d21fc7ee8e4bf116fe54,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1350222020c06012802]⟩,⟨2,0x15f0d45d58a2bb96e225e,0x1000102110100,[.raw 2 0x1fdf5df 12 0x13a0135012d06012c020304]⟩,⟨2,0x5dd25dc7337dd5fae2b4,0x1011010201110,[.raw 2 0x1d77f57 14 0x131012f012c0203080130020004]⟩,⟨2,0x36d861992b3929ef85a16,0x110012000111,[.raw 2 0x35f7fd5 8 0x133020134020c04]⟩,⟨2,0xa0f2920f3dc1d859c0f60,0x101001010211,[.raw 2 0x377ddf5 16 0x13d013b01350134012d0a013e020304]⟩,⟨2,0x4ff75090a785fa3f1a3d0,0x101201010011,[.raw 2 0x377ddf5 14 0x13d013b0134022408013e020304]⟩,⟨2,0x2a8f085a0feb663cec09a,0x101201011011,[.raw 2 0x377dd75 14 0x13d013b0134022402030a013e02]⟩,⟨2,0x30c6b46dc7e1b766fdc6,0x1001000111120,[.raw 2 0x1f7f55f 14 0x13d0132012f020308012c022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2580.length) := [(0x8fc3d5540c2b037251dfe,3,38),(0x3f162bd5571bd3def28fc,13,14),(0x26ee5975259d0d9626b41c,13,51),(0x13155ddc50df6e265d693a,13,60),(0x343cb8f36c36689321c30,14,25),(0x2c917df38878a3aa95258,14,43),(0xc5e5dcc13a9bb30b14c4c,15,47),(0xe971ce524935e4d2b345e,15,48),(0xdaf813e8bb24eebe145f2,15,53),(0x53872c9e0e92f35a943ba,15,60),(0xcb0333b484e253bbb5c0c,15,62),(0x206d36a5d1f2ab337baa4,16,43),(0x2b9cb0aac73e0a4d4e7732,16,45),(0x1f7882b3e84a54cdb6d96,17,43),(0x25c6be101e3df989f1ea16,17,46),(0x18f2231629d9024e6b7a82,17,60),(0x39522de945cd76ec3142,18,43),(0x28eefbd185701ae708fa2,18,52),(0x159a28e752466cabaf432e,19,45),(0xa25b3e8f68ce56fb69e2e,19,60),(0x1343b74e394949dd10ae22,20,50),(0x6c524bb8d7d81d6c5e504,20,53),(0x43d030b08c35afcd62618,22,24),(0x22c7f32ca309f01e992008,22,36),(0x2dcf453a8c18ea036ddc6,22,48),(0xb4e6e3a697baf95e1e23c,23,25),(0x9787473ccde3b8b0577c,23,43),(0x1eb6279efe12804fb94288,24,25),(0x6962d723400bd76e492c0,24,29),(0x8e13764e00bc6f44e8a54,24,35),(0x9aba806537c7e70348f6,24,43),(0x2fffb6af291362598f880,24,46),(0x5db24d7aa5e661756994f8,24,47),(0xe6b2fca1c0c4eae20f42,25,43),(0x19b89fedd378e868aabb6,25,45),(0x25ad7cc444b02c596cd782,25,61),(0x5a085c8b2084bc0bbd1f8,25,62),(0xccbe716adf44463e7c384,26,36),(0x2199ec6ff627c19e1dbc72,26,56),(0x136c0e95f454fbca21eb7e,26,60),(0x4dec9a2a790417faa47868,28,48),(0x9b344b76e4e72440c43fc,29,29),(0x3faa2148ff0e1e9aaa770,29,40),(0x5961e653a3410a4be58d58,29,52),(0x36b4a50793355c66e25b12,29,59),(0x3241254a40f544db7eac,31,31),(0x8d4821cfdb6d811b5f4d6,31,47),(0x610a7ab962de25ec948c0,31,53),(0x5ac0981f5dfe9395fae6c,31,56),(0x22bd44a682120b76d8ba4a,31,62),(0xfb2f672025288beda6a08,32,45),(0x17829324d6bfdc01a44,32,46),(0x4a2b440595a180a46976,32,47),(0x2651b2bc988f313cb73226,33,56),(0x183a1a6dec92f97914934,35,38),(0x24e50cd43770572b4873c,38,46),(0x1902f7d4c091750ea10af,38,53),(0x21c3912a8b5fa5b7fa8c8,38,56),(0x3302ca83fd7277e56662,39,43),(0xf5732d2f70394b22c6a7,39,50),(0x324ccecc8fdee75220bc1,41,45),(0x22c65896d8b17407a9c17,41,50),(0x41181056f418b7ea1fc2e,41,53),(0x10093da90444e2eb329fd,41,60),(0x4a274b86c333430eb87a,41,62),(0x15d86ff68220d5ada350,42,43),(0x2033e9b5a6fe6079a967,43,43),(0x8f3c82141f5ddc73cb36b,43,48),(0x1dd1f5aa4ee3c82c80938,43,56),(0x5e004005460c5bf009ae65,45,46),(0x8fa9d8dd1deed02f86a050,61,61)]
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
theorem conclusion : AffineWireTree.Solves t2580 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2580

namespace W113Vega13.C04.N2581
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2581
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2581.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xb5c163e85e8730eed73e8,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0x2c19360abe66796e8d1d4,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,0x167545beb498996811ee8,0x1110010001211,[.raw 2 0x15f7f75 14 0x13802013b013a01350134012d0a]⟩,⟨2,0x941951cc5f9eee5b5afc8,0x1210010001111,[.raw 2 0x1df7f55 10 0x13802013b013a012e06]⟩,⟨2,0x7588535ebeb5c7cffa83c,0x110012000111,[.raw 2 0x35f7fd5 8 0x13302013a020304]⟩,⟨2,0x4eb25444eb6f0727fac8,0x2110010001111,[.raw 2 0x35f7f55 6 0x13802013a02]⟩,⟨2,0x458c4c4f5759a10224448,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13802013402]⟩,⟨2,0x4be2151fc84669b75c02,0x1110012000111,[.raw 2 0x15f7fd5 23 0x53c05380a35052e052d0a240219060e020d1413013402]⟩,⟨2,0x11c488705eee282afa460,0x1112010000111,[.raw 2 0x15f7fd5 6 0x13902013402]⟩,⟨2,0x2c050cb2f905e945ea010,0x1110010001121,[.raw 2 0x15f7f5d 11 0x138021934012b01291907]⟩,⟨2,0xee2be63ad7d3f787c3b0c,0x10110201100,[.raw 2 0x3dd7f5f 27 0x13d02072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x4ca25c9aef855a2047ee8,0x102111100,[.raw 2 0x3fdf55f 14 0x1350134012d06013a0138012c06]⟩,⟨2,0x1e65066cf11f351b68c8e,0x1110010200110,[.raw 2 0x15f7fd7 12 0x13a01380135022208012802]⟩,⟨2,0x33be308f6be97918891be,0x1001010200110,[.raw 2 0x1f77fd7 23 0x13102053d053c05380530052e0221041c0219020d0f13]⟩,⟨2,0x369322de5ac8310e557b2,0x1102111000,[.raw 2 0x3f5f57f 23 0x13402053c05380a35052e052d0a240219060e020d1413]⟩,⟨2,0xec25e09ffc3f3a00ae70,0x1010101120,[.raw 2 0x3f7775f 29 0x1320203042d3c1e3a19380536282e022b5a240e1d02120210260d5517]⟩,⟨2,0x5178d1badd761dcb739f4,0x1001010201110,[.raw 2 0x1f77f57 33 0x131020304463d4b3c4633019130412d01293c230a221c1d1c1c02192c0d01d219]⟩,⟨2,0x2005f6fa06b0d0ec70b58,0x110101211001,[.raw 2 0x35ddd7d 23 0x53d053c05380530052e0221041c0219020d0f13013102]⟩,⟨2,0x5e7dbbc5d6a54934bbd9e,0x1101001210011,[.raw 2 0x177ddf5 27 0x72b02de230420021e041a02164c134812020e4a0d02ed15013d02]⟩,⟨2,0x1b643f25b83e94d3d6446,0x210100110,[.raw 2 0x3ff77d7 8 0x132022404013602]⟩,⟨2,0x102397e3495c8c59f2596,0x1111201011001,[.raw 2 0x157dd7d 8 0x136020132022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2581.length) := [(0xa3df000168c999959d59a,3,38),(0x27070faa648b1db797908,13,16),(0x1085b3fdaff372697949d0,13,23),(0xa8dc690997a4f8fa549d4,13,24),(0xc934ddb63c5031d59b598,13,31),(0x24c8556ca4e0d30e61b244,13,36),(0x38dd49fc71af0b21257c,13,41),(0xce1ee938427cb560c196,13,43),(0x1adf51a4fd42a4c75ac52,14,43),(0x56efda3105a1e618e69ea,15,60),(0x26c8a90530b61a4cc7322,16,43),(0x2d5d354267fbe688524cdc,16,45),(0xe7986aee94fa59ade306,17,43),(0xccf9b6be503ec59ed57f8,17,46),(0x68b83d2b0f0e818ddad94,17,47),(0x1a9d702c4d1ebba7c9679c,17,48),(0x16923913fd2e00167d79e,17,60),(0xa0f9b27b5c20968297fdc,18,18),(0x649d4cf4f2ef8354f4a8,18,34),(0x687451baadef0fe573d0e,18,48),(0xa1dcff6231b16df855a76,18,58),(0x17b63b56acf5708976178,19,43),(0x5c75a4a9ed583ff5f23f0,19,45),(0xa5b273c82016dc796ec64,22,24),(0x121f4edd4b7cc8e5f174c,23,25),(0x1bbd7c8a32098899faacc,23,43),(0x16a76907725e674373d058,23,60),(0xee7c773a2759830a25b54,24,25),(0x30e1f980f6dde50190b094,24,35),(0x1747e2c4bbdf6d7deb302,24,43),(0x2b6d55611c02baf1f14720,24,47),(0x2e2f2b49ff4f91d5305678,24,52),(0x69feb580d8b76e9c936c2,24,58),(0x3f9c5525a441dabfa4d18,24,60),(0x579e5b1a52c1e8244c784,25,25),(0xa2e2a945ef521167f144e,25,45),(0x10d5bbd0e38ca02d2d86,25,58),(0x256003d84cd593e2022872,26,48),(0x37801f1e4900727bf90188,26,56),(0x2989c6d579c5d8013b3ae,26,60),(0x751f1d027b5bac805c4c4,28,29),(0x266aea467340ee2c2e48e4,28,48),(0x169d6ae5501576f25164e,28,61),(0x18e26ed3d4e2925bdfc4,29,29),(0x371c23392a3ed02bab374,29,32),(0x333c93aa6b98badeeab0,29,38),(0x95236ee0e9546918e3a04,29,50),(0x1938e897aa74cdec863430,29,59),(0x87b1dd325df8d23b78a5c,29,61),(0x4071091a25dc35ef0ea5a,31,60),(0x81ee517a861be603a15c8,32,48),(0x9a9ed3016566e3d8c76dc,32,61),(0xe6874910a22d8f1874aec,33,47),(0x5318621060ab8c199c81c,33,60),(0x757d8ca1b54ad010ab066,33,61),(0x7aa6dd3e73d08e2cc7f6,36,43),(0x95b952abf432a045df84,38,47),(0x3c67e2f1dff909b6df11c,38,56),(0x1630ea8a2984df85797b,38,60),(0x3264d4a09c3e90b05d7f0,38,61),(0x15b235d92454976e43ae,39,43),(0x212d7bcffa02050a538c2,39,52),(0x2112b2cf8b7ae47c89365,39,59),(0x33ea39cb426388c0baa,42,43),(0x14f91a20ecb4389a56c4,43,43),(0x329afc77a507eb3cb3adb,43,48),(0x1b16b67a242a1a2a41b6e,44,59),(0x204e131bdf5b7d48fa36c7,45,46),(0x216dc09ac3d2caddbcf704,53,53),(0x12404933cf76a86a1a4fbe,59,61),(0x6603d59089b77589cb1a96,61,61)]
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
theorem conclusion : AffineWireTree.Solves t2581 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2581

namespace W113Vega13.C04.N2584
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2584
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2584.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x597c6e8,0x1210010001111,[.raw 2 0x1df7f55 27 0x13802053e053d053c143b0a3a0a3419322d300126081d0e125017]⟩,⟨2,0x50f5d6e,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13802013402]⟩,⟨2,0xc4b2ed4,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013402]⟩,⟨2,0x46dcca0,0x1112010000111,[.raw 2 0x15f7fd5 6 0x13902013402]⟩,⟨2,0x2ed1354,0x1110010001121,[.raw 2 0x15f7f5d 11 0x138021934012b01291907]⟩,⟨2,0x125879a8,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0x50c734a,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13102012f012e012c020008]⟩,⟨2,0x5e8a9f1,0x110101211001,[.raw 2 0x35ddd7d 12 0x12f012e012c020008013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2584.length) := [(0x58aee,0,0),(0xb1551,0,1),(0xb1883,0,2),(0xb1680,0,3),(0xb1412,0,4),(0xb1788,0,5),(0xb1696,0,6),(0xb17b4,0,7),(0xb1739,0,8),(0xb15cb,0,9),(0xb16d1,0,10),(0xb16df,0,11),(0xb1383,0,12),(0x58b5d,1,1),(0xb17ae,1,2),(0xb16c7,1,3),(0xb14b1,1,4),(0xb1669,1,5),(0xb16e1,1,6),(0xb17e5,1,7),(0xb1803,1,8),(0xb1649,1,9),(0xb1536,1,10),(0xb1510,1,11),(0xb17a2,1,12),(0x589f8,2,2),(0xb16c7,2,3),(0xb1a23,2,4),(0xb160e,2,5),(0xb1514,2,6),(0xb143f,2,7),(0xb15dd,2,8),(0xb17b7,2,9),(0xb18a2,2,10),(0xb17a8,2,11),(0xb17ba,2,12),(0x58b46,3,3),(0xb1678,3,4),(0xb167e,3,5),(0xb1692,3,6),(0xb169a,3,7),(0xb1673,3,8),(0xb168d,3,9),(0xb167f,3,10),(0xb1685,3,11),(0xb1689,3,12),(0x127ea9505,3,34),(0x588b6,4,4),(0xb1800,4,5),(0xb1794,4,6),(0xb1812,4,7),(0xb1777,4,8),(0xb155b,4,9),(0xb1563,4,10),(0xb16a7,4,11),(0xb13c9,4,12),(0x58b72,5,5),(0xb160f,5,6),(0xb15ad,5,7),(0xb159e,5,8),(0xb1676,5,9),(0xb16c3,5,10),(0xb17ab,5,11),(0xb1640,5,12),(0x58baa,6,6),(0xb15b7,6,7),(0xb15db,6,8),(0xb174d,6,9),(0xb16e7,6,10),(0xb16d5,6,11),(0xb18b4,6,12),(0x58ab1,7,7),(0xb1745,7,8),(0xb1855,7,9),(0xb191d,7,10),(0xb166d,7,11),(0xb16f1,7,12),(0x58bc9,8,8),(0xb1767,8,9),(0xb1785,8,10),(0xb151d,8,11),(0xb164e,8,12),(0x58b01,9,9),(0xb160d,9,10),(0xb1555,9,11),(0xb15e2,9,12),(0x58d89,10,10),(0xb15d6,10,11),(0xb0fd2,10,12),(0x58c16,11,11),(0xb14e8,11,12),(0x58ebe,12,12),(0x8a7fbff,12,43),(0xb5b7e2e7,12,47),(0x4169d68,13,48),(0xa533d2a,14,50),(0x709cf8c,15,61),(0x3c1a64a,16,61),(0x9a8eb26,17,56),(0x79e767c,17,61),(0x10316477,18,52),(0x37a026fc,21,56),(0x15c35e94,22,53),(0x122fd971,22,60),(0xaef07c4,22,61),(0x1dd26ae7,23,36),(0xb6dc1c4,23,50),(0x90d2dc6,23,61),(0x1cdcd9f6,24,35),(0x33b057fa,24,36),(0x263bba8,24,43),(0x4b92250,24,46),(0x3185bc27,24,47),(0x5b404b9,24,50),(0x3760f568,24,56),(0x7012af0,25,36),(0x3c1b2a78,25,45),(0xfeadc54,25,61),(0x12d83f22,26,56),(0x15c381df,29,34),(0x58c700b,29,48),(0x4da876b,30,61),(0x32caa47,31,53),(0x1d8d8b,32,53),(0x24f1f6fa,33,48),(0x25f13aa5,33,56),(0x1554876f,33,62),(0x73a4cf89,34,52),(0x1df780ce,34,60),(0x1bf826cfb,35,36),(0x8eb5362,35,47),(0x24d6a3c2,35,59),(0x2f9356ae,36,44),(0x1c05a0e8,36,50),(0x351c4298,36,57),(0xb7bad777,36,59),(0x166eddaa,40,48),(0x570a150,43,44),(0x6aa0fc8,43,48),(0x3c5813a,43,49),(0x3569cb,43,53),(0x575b7ea,43,56),(0xc33b9b,43,60),(0x4f4dc94,43,61),(0x233b4c9,43,62),(0x61ee4629,45,48),(0x48bcd110,45,50),(0xa9a98f07,45,56),(0xab0e10d3,45,61),(0xcff4bc6e,45,62),(0x621c7692,46,47),(0x261869e7,47,48),(0x273ca4e9,48,59),(0x1b38fec4,48,60),(0x172a6434,48,61),(0x3cdc75bd,50,53),(0x58bde922,50,58),(0x5f2bf4ca,51,61),(0x766c028c,52,58),(0x4c865dfc,52,62),(0x4634b4c,53,53),(0x97fb0758,53,62),(0x260c683,54,56),(0x2a033e9,55,56),(0xb095d8b,56,59),(0x4ba5b273,59,62),(0xd7425ab,60,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x41cd8,![15,-8,0,0,1,12,-23,-12,3,2,19,21,-40]),(0x159824,![4,-9,-6,0,-29,16,-25,-37,10,18,39,39,-40]),(0x18d72a,![4,24,-6,0,-3,-20,-12,27,39,17,31,-40,-19]),(0x55833,![22,16,-33,0,40,-9,-14,-21,-7,14,12,7,21]),(0x10a570a8,![1,-1,-1,0,0,-2,3,0,3,-4,1,2,0]),(0xa3768,![8,-6,-15,0,4,-20,28,-4,35,-40,6,21,-3]),(0x287db4,![1,-13,8,0,-5,3,6,5,-1,-1,37,5,-40])]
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
theorem conclusion : AffineWireTree.Solves t2584 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2584

namespace W113Vega13.C04.N2586
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2586
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2586.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x17cdd63aa138b477392e6,0x1110010200110,[.raw 2 0x15f7fd7 14 0x13d01380131012e012c0a012802]⟩,⟨2,0xb04527e9afa3e51f7ae40,0x1210010001111,[.raw 2 0x1df7f55 31 0x13802323f7d3b4b3a4b34193201c830022703263222141d0a181e1202c519]⟩,⟨2,0x131400320ef9b94a37e94c,0x1112010000111,[.raw 2 0x15f7fd5 6 0x13902013402]⟩,⟨2,0xb7f8f8cb971d68e58dcd4,0x1110010001121,[.raw 2 0x15f7f5d 11 0x138021934012b01291907]⟩,⟨2,0xae3d5c6574baa75f379f4,0x110012000111,[.raw 2 0x35f7fd5 8 0x133020134020c04]⟩,⟨2,0x10ce0e078effa3f34bd394,0x100101211001,[.raw 2 0x37ddd7d 14 0x12e012d012c060131012f012c06]⟩,⟨2,0x3370e88b48a09f69f3f52,0x100101211000,[.raw 2 0x37ddd7f 27 0x12e02053e193d143b0532012a0129021d081a18160815020e6917]⟩,⟨2,0xaac837e1f8d666ef5109c,0x1102111000,[.raw 2 0x3f5f57f 8 0x134020133020c04]⟩,⟨2,0x21e5e402009fcae3d5b1c8,0x1000120111100,[.raw 2 0x1fdf55f 23 0x53e05380535052f052e1424021908180a031913012c02]⟩,⟨2,0x169ac153ceebd50838f6e,0x110101211001,[.raw 2 0x35ddd7d 12 0x12f012e012d022c08013102]⟩,⟨2,0x213e7b24eee34e843035a,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13a0201380135012806]⟩,⟨2,0x2be7f19fe96f78eda262,0x1112101011001,[.raw 2 0x15ddd7d 6 0x13602013202]⟩,⟨2,0x41366d25ac09960d4eda0,0x110101010021,[.raw 2 0x35dddfd 14 0x13f012f012c0224080131020304]⟩,⟨2,0x4b6d7b007440ab0571504,0x1001010100120,[.raw 2 0x1f777df 14 0x13102013f012f012c022402030a]⟩,⟨2,0x168cb0f328282990d82934,0x1001010101120,[.raw 2 0x1f7775f 14 0x131020304013f012f012c022408]⟩,⟨2,0x79d623212d67e687ad5ba,0x1000110121100,[.raw 2 0x1fd775f 27 0x53e05380535052f052e1424021908180a031913013f012f012c06]⟩,⟨2,0x13cd6bdbe686f37f1e4dea,0x101001010021,[.raw 2 0x377ddfd 21 0x13f0205380535052f052e14240219021606141411]⟩,⟨2,0x452701f5de1e3206a55f8,0x1101001010021,[.raw 2 0x177ddfd 16 0x13f020c040132012f012c022402030a]⟩,⟨2,0x597fd697d941bb2e010d0,0x101001020011,[.raw 2 0x377dff5 8 0x13f02012f020704]⟩,⟨2,0x2e49f08f736be46d6c8d0,0x111001020011,[.raw 2 0x357dff5 27 0x13f012f012c06053e05380535052f052e1424021908180a031913]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2586.length) := [(0x774c423f41b69412cb3c,13,45),(0x343794672066183eb21418,13,62),(0x1af01b0dcff8c8d940a54e,13,63),(0x2707b37d54e7f395b4f8a,14,53),(0x1ce7120bb34d54a80fe834,15,36),(0x123ae503d5fc731a1a236e,15,56),(0x1a291d037678470a1b3a8e,16,62),(0x399b8885014ad94fa1a1ba,17,56),(0x3e6cc9b98751cc4ab9b7fc,18,46),(0x1395379b8962ba9ce774d0,18,47),(0xcb2423ae3eed4e9ea765e,18,56),(0x16e731e154b3bb27e87154,20,22),(0xdf81c90e233fcdb57dd56,20,52),(0x75750d94a4cd25c721750,22,34),(0x28f53a5ff7c0e03dc47a2,22,39),(0x24f8f46dd0d7f169bac0b0,22,44),(0x2b9c0e33cfb711713030f0,22,50),(0x3b942cde2ba210b5f577e2,22,59),(0xabd1c021b2345f8eca254,23,23),(0x6186cd106780dcd682e2c,23,25),(0x19b5eee3ec375bb1f9ca36,23,62),(0x2cbe6b43fe2765441bd898,24,35),(0x68333925d9c8fffc7c4ab8,24,36),(0x2d343fd8f292f5c329d5c,24,43),(0x1e1067921a8506d17d6dc0,24,46),(0x60663a0fd5a1ed446b2222,24,47),(0x617d0c62478206936f5fd0,24,52),(0x6ffab525f6c180c185ee0,24,62),(0x1aeeaa2ed268ee8e7cabe2,25,54),(0x2a8398d8f341924e6b404c,25,58),(0xa282ec98f0887d29d1a54,26,36),(0x10c0f68baefcf30d74e230,26,56),(0x5fcc3d5600f831f3475030,27,36),(0x166d5582e86a66ad9ac334,27,48),(0x3ff01c6ce1c2a0bc207a5a,27,53),(0x140ed0c7d35acd31f74b20,27,61),(0x97a1824da286062dda5a4c,28,48),(0x171165cd1979cd10babcda,28,61),(0x1a7b88ffea10591ba482a0,29,29),(0x220980ea17d2c28212321e,29,52),(0x105989599d8f4a8a1c2ebc,29,61),(0x319d6461465b83fefd3348,31,36),(0xba47e4347b881715e6b4,31,53),(0x2b9b06517d0e907f39382,31,61),(0x16193e2fab189ec9d807c,32,48),(0x2fee80dc833d87f6b59bc6,32,56),(0x46137addb6bcd793003828,33,56),(0xc549c6f26a2d165a7017c,36,38),(0xdb354c2df9f9656c4e28c,36,43),(0xeb4b34d586546401ae6b,38,48),(0x1eaaf58c284b333fd9130,38,53),(0x19268aab442cd095b5c65,38,61),(0x5f92840e603a9cd83a838,39,52),(0x2d0920bd38b697aac8952,39,53),(0xa3406aa560365912b8ba,39,61),(0x645a7701ef162cd425b00,41,45),(0x4927e4f2fb2f452c6da8,41,52),(0x99acdd505515d1f439c1,42,48),(0x3b719dd2d04eb475d591,42,52),(0x19fc501f029764d7799f,43,43),(0x1641caf30316e618651d8b,43,48),(0x53eb4a1ce035ed5f85e9,43,49),(0x38c7507b614f556860a1,43,53),(0xac1f8eacc8c6a117924f6,43,56),(0x3f9ae6c7ffa617821355b,43,57),(0xe3b8e9acefadff9066448,43,58),(0xf944d37452e65cd43417,43,60),(0x8bd4426389a407dec1f6,43,61),(0x1e075f7a2e5a2d645c1dd6,45,48),(0x86efd84daae771229b439,50,50),(0x1eab6942e7757adc1549db,54,63),(0x348f2d0ee89cfaf9c59cba,58,63)]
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
theorem conclusion : AffineWireTree.Solves t2586 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2586

namespace W113Vega13.C04.N2587
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2587
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2587.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x259505ee7aabcb12d4,0x1000120111100,[.raw 2 0x1fdf55f 27 0x143f143e143c1438142f142e012b282410180a17020f5517012c02]⟩,⟨2,0x67f5391b1e3dc80fc,0x1110010200110,[.raw 2 0x15f7fd7 29 0x193f323d193c4b3819313230322c012b012732233222320c6419012802]⟩,⟨2,0xabab2bce2ee3bbaf4,0x1210010001111,[.raw 2 0x1df7f55 10 0x1380201360132013006]⟩,⟨2,0x2dcee24067f632bcc,0x1120010001111,[.raw 2 0x17f7f55 10 0x13802013d0134012c06]⟩,⟨2,0x7f19cc88ea10af10c,0x1110010020111,[.raw 2 0x15f7fd5 31 0x5a33e3239058a381b2b02291e2101fa1d0a1a02980f02980d0af815013402]⟩,⟨2,0x6a2ea41ccc8282db8,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013402]⟩,⟨2,0xb5ab9e2c96c649ac8,0x1110010001121,[.raw 2 0x15f7f5d 11 0x138021934012b01291907]⟩,⟨2,0x24c9c02507785764,0x2110010001111,[.raw 2 0x35f7f55 6 0x13802013a02]⟩,⟨2,0x29950523f95e081e4,0x1110010001211,[.raw 2 0x15f7f75 27 0x138020f3e193d143b0535553419300f2d012b061b0418120e4117]⟩,⟨2,0x6e3282821a3eefd8c,0x1102111000,[.raw 2 0x3f5f57f 8 0x134020133020c04]⟩,⟨2,0x381879b545a17b8e8,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13102012f012e012d022c08]⟩,⟨2,0xe1cab227a950e26b4,0x1001010201110,[.raw 2 0x1f77f57 14 0x131020304013d012e012d022c08]⟩,⟨2,0x79f2bcb414eac530,0x1000102111100,[.raw 2 0x1fdf55f 12 0x1350134012d020c08012c02]⟩,⟨2,0x2a1d0f86e83d3a7ac,0x110012000111,[.raw 2 0x35f7fd5 8 0x133020134020c04]⟩,⟨2,0xe9f8b787e9c00f90c,0x1010120101100,[.raw 2 0x1ddf75f 10 0x13f02013c012d012c06]⟩,⟨2,0x533766b6a07db6128,0x110101211001,[.raw 2 0x35ddd7d 12 0x12f012e012d022c08013102]⟩,⟨2,0x1c86ceefe9b75a840,0x1112101011001,[.raw 2 0x15ddd7d 6 0x13602013202]⟩,⟨2,0xa9a2e331f9d6a7044,0x101021010011,[.raw 2 0x377ddf5 10 0x13c012d012c06013f02]⟩,⟨2,0x8e15b8e7a92fdeec8,0x2010100110,[.raw 2 0x3ff77d7 6 0x13202013602]⟩,⟨2,0x390da2f7b3eb78b74,0x101001210011,[.raw 2 0x377ddf5 25 0x2d302d2c022b50230e1d041c121a02131012020d5a15013f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2587.length) := [(0x16217f5677ab88218,13,43),(0x32db0cabab79dede48,13,56),(0xbfa5bd111b8d0def8,13,60),(0x23793059b1efeed12c,13,62),(0x38b8f55e1ec5eef498,14,35),(0x42a4fb30a21f4f888,14,43),(0x6f73341694a1a84cd4,14,44),(0x156b62c3399b57a35c,14,46),(0x1fbd28984b4290d00,16,43),(0xe1c11798b42776744,16,45),(0x7c61c1b1c85b6ffc,16,62),(0x2288c9e21ba90985a0,17,46),(0x2cbcfa4a710f785010,17,56),(0x1ceaa8fc38e0ede98,18,25),(0x2436eb502383ee301c,18,58),(0x3f217d2c767dacb4,19,43),(0x6eb51fb2de13b6520,19,56),(0xc3c3197b018fc0308,20,52),(0x9951640dafa40b260,22,24),(0x6d58ee7652be8c49fc,22,59),(0xf445f99a5eb8c28b8,23,25),(0xb50079a1d58cb8050,24,25),(0x54ff7843e26e5f3000,24,36),(0x3e037c51de3883a6a,24,43),(0x6dc599bcd90f74c58,24,46),(0x6d499524a94cd1d858,24,47),(0x1ed0ea4f190a02a98,24,61),(0x3ce68b5cfa94b19f8c,25,56),(0x37f02ef60e607b73a0,25,58),(0x17915971c1ef09ec30,26,36),(0xf049928afa711d178,26,56),(0xe6a1e62c0f56922c4,27,52),(0x7b5eb53b534cfac70,28,29),(0x8681513cd4c4fe9974,28,48),(0x25db2ffcbbaf47b24,28,63),(0x182ecf96ec1fdbd310,29,29),(0x3936f42997673f1d8,29,31),(0xb118c2ed77d4fb790,29,32),(0xfc71a447d1279385c,29,47),(0x2b7fb977ed3c4136a0,29,50),(0x1802561f40fdb11afc,29,59),(0x29e53e20808cc61fcc,29,63),(0x20e3baa4ae77ef81c8,31,44),(0x358fd36b2500259198,31,61),(0x5937a151b3b8fbc134,31,63),(0x1e984dfabb9f811320,33,36),(0x1d12e9118bf37768d0,33,46),(0x4913ea065a382a5168,33,56),(0x67910c32e389e3540,36,43),(0x152817944fbf5c3f6c,36,45),(0x667c3246f6b44b7f4c,36,62),(0x14002bb2d3925a7be,38,46),(0x3128f5b371f92ce0c,38,52),(0x36d2fdd2cee2a0a6,39,52),(0x168768b55293149c8,39,62),(0x10c4a5c78dc3d6cb6,41,45),(0x3980199b50e7679ac,41,52),(0x404339e6add73ae52,41,62),(0x5248ef51b0721bb5,42,43),(0x36fb2a0c8ed209f7,43,43),(0xc53ffaeedecbb1951,43,48),(0x18ec26be1c9373b1a,43,49),(0x58f5c373dd1af1d29,43,56),(0x905bffde61aea7181,43,58),(0x5a3c22969332e050f,43,60),(0x3c194a30637a4d9326,45,48),(0x6e45e49640a38c8aa8,46,59),(0x740ab464f27b8e868a,48,59),(0x4a294566e2f80bc264,50,63),(0x2cb8563710eb6c4af8,58,62),(0x6e24b0fcc1b64c0262,59,63),(0x5ac3f01b4a9910fc6c,63,63)]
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
theorem conclusion : AffineWireTree.Solves t2587 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2587

namespace W113Vega13.C04.N2590
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2590
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2590.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x11addd1a7621ac08e65e8,0x1000120111100,[.raw 2 0x1fdf55f 23 0x143f143e142e012b282410180217020f080d4113012c02]⟩,⟨2,0x148d697d6aadc4d3127f8,0x1010210101100,[.raw 2 0x1df775f 27 0x13f020f3d0a390f30052d012b0a240e1d041804170412020d2817]⟩,⟨2,0x93f07354ee0159f5935e,0x1210010001111,[.raw 2 0x1df7f55 10 0x1380201360132013006]⟩,⟨2,0x512359b3727efb5c0576,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13802013402]⟩,⟨2,0x4243b17deacd6a49fe3a,0x1112010000111,[.raw 2 0x15f7fd5 6 0x13902013402]⟩,⟨2,0x7da63391af61732fb378,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13102012f012e012d022c08]⟩,⟨2,0x821829de1c6219a658ee,0x1102111000,[.raw 2 0x3f5f57f 8 0x134020133020c04]⟩,⟨2,0x5968f1519122bef3472,0x1101110200,[.raw 2 0x3f5d5ff 14 0x13b013a01350134012d0a013802]⟩,⟨2,0xd4fc0fef35b7ad3cb2,0x110012000111,[.raw 2 0x35f7fd5 8 0x133020134020c04]⟩,⟨2,0x30e9b524f14ae4f3bd20,0x110101211001,[.raw 2 0x35ddd7d 12 0x12f012e012d022c08013102]⟩,⟨2,0x11809c3b420ac9cc9866,0x1001010201110,[.raw 2 0x1f77f57 16 0x13d0131012f060130012f012d022c08]⟩,⟨2,0x293400e9ace7f2f904e2,0x110101211000,[.raw 2 0x35ddd7f 14 0x12f012e012c060131012d012c06]⟩,⟨2,0x1be14ffbcb0031121b88,0x200101111000,[.raw 2 0x3fdd57f 6 0x12e02013902]⟩,⟨2,0x673b3418b33036b5f208,0x101201010011,[.raw 2 0x377ddf5 27 0xf3d0a390f30052d012b0a240e1d041804170412020d2817013f02]⟩,⟨2,0x4b091a17d231ecefd3ac,0x101021010011,[.raw 2 0x377ddf5 29 0x323e283d323c1e3b1e30012b121d041b02190a1702130c0d7d19013f02]⟩,⟨2,0x1e4d3bb2e09943f59b0c,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13902012e02]⟩,⟨2,0x27cca5708c023f36abaa,0x2010100110,[.raw 2 0x3ff77d7 6 0x13202013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2590.length) := [(0x182351ccb9c46455a9f6,3,38),(0x55c38303707a7a07e680,13,14),(0x24d79a02328f825941f6,13,54),(0xbbe6e9b73227efd7534c,13,62),(0xe3da2a9c08c7b1cb4c4,14,14),(0x5f49bde740d4b775c234,14,25),(0xad2fae69c1099f4a164a,14,53),(0x6e3644811f6e9f8067da,14,61),(0x100b349f469209caeddb4,15,36),(0x66796addcd5f9a680c0,15,45),(0xa77865bf1a671e25b5cc,15,48),(0xde0b7ffd88d40e676a6,16,43),(0x1a3be3d6c1b9d13c20082,16,62),(0xb70c9c94fbd19b59cc58,17,56),(0x86158acff42f08211368,18,18),(0xec413b73ab58c8e324d0,18,35),(0x2c5228ed34b0183e3118,18,43),(0x11a87991f798ebb754936,18,46),(0x9b2305306717e62f91a4,18,48),(0x10b1224bdfa2e11928058,18,62),(0xf4c81af054b1fabd460,19,43),(0xb1f15ea880b03a1964d0,21,61),(0x313f3c283dac897b8962,21,62),(0x13fcbcc74f6164421fdec,22,24),(0x114e45813e544e588c118,22,50),(0xac93a3ab95887f661d54,22,59),(0xdbc1983827725b2f0432,22,61),(0xe9b53f48b86f8a88ac0a,23,62),(0xb01b1be96084cfea4b94,24,25),(0xd907de3180396db3e698,24,36),(0x1507dc8c4489047ab44c,24,43),(0x3a545a93ea2e09022a4c2,24,46),(0x413064ac4be5a9c8eae68,24,47),(0x1b3e2073842017fda7304,24,52),(0x6179f8896dfd88b8118,25,45),(0x1674342df135def1dfd5c,25,58),(0x144ed09f8542c697bce5a,26,56),(0x1ef0c220b949b44e4f9b4,27,63),(0x32a17374fdc287985338,28,28),(0x298d7a170c99b6bd577f8,28,29),(0x309b00fd2ecf9d361d92,28,46),(0x4c30ab293b799b3ca7aa2,28,48),(0x22935995b89d761a0c8c4,28,61),(0x2f96db24dac7ddc223ec,29,29),(0x381f534487316ce211c0,29,43),(0xdbd5ec15ef8f87f74b98,29,50),(0x6221a081386dd77f2f42,29,52),(0x59b3b2a91a04ce115944,29,61),(0xa24e589acfc1165f1118,30,63),(0x1a6fbf9a590782386e88,31,32),(0x297f5c4f8b0ff0a6863b8,31,47),(0x14ade26bccb7c0507af3a,31,53),(0x20aaf83af1a07703374,31,59),(0xd6d3ad59d3409f8d4022,33,56),(0xe146cc025655917258b0,33,62),(0x1167a0d7876cc993bd0,36,38),(0x11715438752a30fe0eb4,36,43),(0x196fc3c1982211a1cf78,38,47),(0xef46a590c49d86c7e20,38,52),(0x1699193e01c088d2a40f,38,53),(0x5333307f85c6df5e7a,39,43),(0x1c9ba25afa2bab8a56bb,39,61),(0x5089072a3315bddd2b9,39,62),(0x3c86c92572da07586b4a,41,45),(0x35ba8ce4570a28a216ca,41,61),(0x11c7d9c84fdcbad7b2a4,41,62),(0xba08490af72afc58a9a,41,63),(0x25e6ca3cbff0eed1585,42,43),(0xf91ca203aaaeb9420da,42,48),(0x1749897210565009fbb,42,61),(0x317bc8dc6f4216ec07a,43,43),(0x6f0734f00c4512eabb4b,43,48),(0x14fc06492c3b9ef7478c,43,58),(0x2572c03a9a33193278a9,43,60),(0x207677024257830d3ea5,43,61)]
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
theorem conclusion : AffineWireTree.Solves t2590 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2590

namespace W113Vega13.C04.N2591
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2591
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2591.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xa79e97ada8e0a2a94c4,0x1102111000,[.raw 2 0x3f5f57f 8 0x134020133020c04]⟩,⟨2,0x252a99a56898fe5a5760,0x1210010001111,[.raw 2 0x1df7f55 31 0x13802323f7d3b4b3a4b34193201c830022703263222141d0a181e1202c519]⟩,⟨2,0x1eb69196212b44181464,0x110012000111,[.raw 2 0x35f7fd5 8 0x133020134020c04]⟩,⟨2,0x141c3349e802e43b66a2,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13802013402]⟩,⟨2,0x43427a0505adcca80acc,0x1112010000111,[.raw 2 0x15f7fd5 6 0x13902013402]⟩,⟨2,0xa621d3df8deed6261b6,0x1110010001121,[.raw 2 0x15f7f5d 11 0x138021934012b01291907]⟩,⟨2,0x6e09cd03738239c2ae18,0x1000120111100,[.raw 2 0x1fdf55f 21 0x53e05380535052f052e1424021908181911012c02]⟩,⟨2,0x10e0a54ce616a7e8ce74,0x1112101011001,[.raw 2 0x15ddd7d 6 0x13602013202]⟩,⟨2,0x840f39d36b821299ea0,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13a02013d0133012f06]⟩,⟨2,0x1c9b978f8a3858e459e,0x1001102111000,[.raw 2 0x1f5f57f 8 0x134020c04013302]⟩,⟨2,0x27f0faf4c131694648e,0x110101010021,[.raw 2 0x35dddfd 16 0x13f012f012c022408013d0131012f06]⟩,⟨2,0x481df8623a6ba840c0ac,0x1001010101120,[.raw 2 0x1f7775f 16 0x13d0131012f06013f012f012c022408]⟩,⟨2,0x41f6bfbbc627076c4988,0x101001010021,[.raw 2 0x377ddfd 21 0x13f02053d05350a2f142402190216041402101411]⟩,⟨2,0x40049a703d0126a47758,0x100101211001,[.raw 2 0x37ddd7d 14 0x12e012d012c060131012f012c06]⟩,⟨2,0x12e2e431c1a37d11d3fc,0x1000110121100,[.raw 2 0x1fd775f 25 0x53e05380535052f052e1424021908181911013f012f012c06]⟩,⟨2,0xf55592c27db06c86e12,0x101001020011,[.raw 2 0x377dff5 8 0x13f02012f020704]⟩,⟨2,0x15038656188c48edfba6,0x111001020011,[.raw 2 0x357dff5 25 0x13f012f012c06053e05380535052f052e1424021908181911]⟩,⟨2,0x93a4e8230c81bbbbf5e,0x200101110000,[.raw 2 0x3fdd5ff 6 0x13002013702]⟩,⟨2,0x124bc67beccdc79cb70,0x200101111000,[.raw 2 0x3fdd57f 6 0x12e02013902]⟩,⟨2,0xd32bfc1879ddaae9f68,0x100101211000,[.raw 2 0x37ddd7f 23 0x12e020a3b053a0539052f0a240a220219041604151913]⟩,⟨2,0x33079cdf97ffca62cd2,0x1010110101120,[.raw 2 0x1dd775f 21 0x53d05350a2f142402190216041402101411013f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2591.length) := [(0x91892fd3f9231e007f72,13,62),(0x4955fb0a66f70b064e8e,13,63),(0x1f250d3f08ee2dc78b2a,14,53),(0x5937b6d72c04adce1e2,14,56),(0x4fea20f7ccb85be19014,15,36),(0x3b5f22c9962f2d0abe36,15,56),(0x18d57efcd77d2ee692a,16,43),(0x15889a1030a5106743ea,17,48),(0xb007c956d97d5e09bf72,17,56),(0x27d912d346a92086073a,18,45),(0x7007a4f3ea971577d010,18,46),(0x8565df8ca2c3aaa7408c,18,56),(0x6501ce61e4bf8d19bf1c,20,22),(0x13bcb0a1a57aca6a6ee2,21,44),(0x6eb88b37f354d497ae94,22,44),(0x4017cd28aa524b368446,22,50),(0x8c6b696a7759fe9abfb4,22,59),(0x5bb07e1fe4f44312104,23,23),(0x8042c984f85c339bbb82,23,58),(0x44cdd4fcb49b52d49b7c,23,62),(0xbfc8e2723be631b1f860,24,36),(0xaf0b18da4c8c4f55a92,24,43),(0x27df0970d1ea1cbad444,24,46),(0x1096196d9cba72a8850f8,24,47),(0x15986836b6d4b85a54fca,24,52),(0x530f2028fd04e81e8724,24,62),(0x2604c7778f68fa81a72,25,54),(0x8656e21592137426e9ba,25,58),(0x28b0909d3bb49b81e8c6,25,61),(0xbd35ea0f86604da02c44,26,36),(0x181accc0f37dfb833784c,27,36),(0x296eba0701f06150eacc,27,47),(0xb8de29017250e7342f08,27,53),(0x30453fbb4e42c487ff30,28,47),(0x1a6bedea841c7d7068636,28,48),(0x6649b4baffeab1343e9c,29,29),(0x36a8182d24733a7331a6,29,47),(0x3a3d428f1fe794e42c0,29,63),(0x395307a50ad26c17b77c,31,36),(0x23f0971f7408c149d21c,31,48),(0x505280cb7da509e328d8,32,56),(0x546a0068ce208bdd808c,33,36),(0x49983a7e2cc41f68f7ae,33,48),(0xf992cdec649d181f5854,33,56),(0x260191ed4498fb516754,35,54),(0xfba4cd86d97a6a7a374a,35,57),(0x2a3052accebecdadca18,36,38),(0x91270897417eb11b9b6,36,43),(0x4c38025ee8f1488a462,38,47),(0x4cb008ed031cb196713,38,48),(0x1c9c28bc1809a6d2b54,38,53),(0x70f589c2e102a26434d,39,47),(0xf93953f7a41dd75333c,39,52),(0x207ca4d3b4d9ae09f42,39,53),(0x13ee187218e3d894db0b,41,45),(0x96154840166e4774a40,41,62),(0x5c5de07489184142c0d,42,53),(0x7f1a25625084be97c7,43,43),(0x20420c3464767c52914,43,47),(0x3936784b1c209603ea49,43,48),(0x27afb3bea771ce366f15,43,56),(0x90969ceed6803c87ded,43,57),(0x288ce357e036f28a2e2a,43,58),(0x46a9f0c50058ada2fb19,45,46),(0xf14e884f98029132d2ac,45,48),(0x13b5edd0ca88374ceca,47,59),(0x3475a9c4b1a6da95360c,53,59),(0x22b3c6d3160aa3fd67a2,54,62),(0xc0d202b0f1c8f5b4a4b4,54,63),(0x19c154f357dc51f9db09f,56,62),(0x13f90d6486a5590fe0c00,58,63)]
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
theorem conclusion : AffineWireTree.Solves t2591 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2591

namespace W113Vega13.C04.N2592
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2592
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2592.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x30d53,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13802013402]⟩,⟨2,70577,0x2110010001111,[.raw 2 0x35f7f55 6 0x13802013a02]⟩,⟨2,16520,0x1210010001111,[.raw 2 0x1df7f55 32 0x138020f3e053c283b143a14342d32643002261423141d06181a12021101af1b]⟩,⟨2,0x32341,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0x35451,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013402]⟩,⟨2,48219,0x1112010000111,[.raw 2 0x15f7fd5 6 0x13902013402]⟩,⟨2,40938,0x1010100111200,[.raw 2 0x1ddf57f 14 0x12f02013d013b013a0135012d0a]⟩,⟨2,31050,0x1010100121100,[.raw 2 0x1ddf75f 8 0x12f02013c020004]⟩,⟨2,14125,0x1010100112100,[.raw 2 0x1ddf5df 6 0x12f02013d02]⟩,⟨2,33566,0x210100110100,[.raw 2 0x3ddf5df 12 0x13b0130012f06013d020c04]⟩,⟨2,33393,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13102012f012e012c020008]⟩,⟨2,87767,0x110101211001,[.raw 2 0x35ddd7d 12 0x12f012e012c020008013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2592.length) := [(6583,0,0),(14161,0,1),(14318,0,2),(13353,0,3),(13138,0,4),(13740,0,5),(13767,0,6),(14614,0,7),(14149,0,8),(13847,0,9),(14314,0,10),(12757,0,11),(13072,0,12),(6759,1,1),(13631,1,2),(14016,1,3),(14019,1,4),(14011,1,5),(14110,1,6),(13455,1,7),(13241,1,8),(13399,1,9),(13641,1,10),(14018,1,11),(13653,1,12),(6564,2,2),(13945,2,3),(14398,2,4),(13611,2,5),(13428,2,6),(13060,2,7),(13727,2,8),(13747,2,9),(13102,2,10),(14497,2,11),(14562,2,12),(6945,3,3),(13935,3,4),(13660,3,5),(13455,3,6),(13489,3,7),(13389,3,8),(14319,3,9),(13805,3,10),(13838,3,11),(13687,3,12),(0xc14ba,3,24),(6822,4,4),(13950,4,5),(13875,4,6),(13780,4,7),(13060,4,8),(14180,4,9),(14240,4,10),(13415,4,11),(13000,4,12),(6836,5,5),(13499,5,6),(13854,5,7),(13984,5,8),(13837,5,9),(13937,5,10),(13634,5,11),(13766,5,12),(6688,6,6),(14149,6,7),(14411,6,8),(13872,6,9),(13960,6,10),(13467,6,11),(13895,6,12),(7219,7,7),(14638,7,8),(12738,7,9),(13854,7,10),(13549,7,11),(13984,7,12),(7318,8,8),(12805,8,9),(13973,8,10),(13276,8,11),(13656,8,12),(6994,9,9),(13319,9,10),(14662,9,11),(13998,9,12),(7120,10,10),(13845,10,11),(13584,10,12),(0x40a1d,10,61),(6812,11,11),(13367,11,12),(6836,12,12),(0x252b2,12,43),(0x18e80b,12,50),(0x175168,13,36),(10547,13,43),(33559,15,43),(83974,15,61),(0x23cdc,17,47),(0x35ff6,21,56),(0x3bb10,22,60),(0x30106,23,47),(0x4b003,23,50),(0x57914,24,35),(0x8057b,24,47),(0x30cd4,24,50),(0x234e3,25,34),(0x6de6e,25,45),(0x97d5f,26,36),(0x6f72b,26,56),(0x23736,27,56),(0xa753f,28,36),(0x41ff6,29,34),(0x230af,29,61),(0x6c0b8,31,47),(0x2ceb7,31,56),(4129,31,61),(53355,32,36),(0x72447,32,56),(61630,33,36),(9998,34,43),(0x8dfd8,34,60),(66215,35,36),(0x1aa9f2,35,45),(0x976bf,35,48),(0x146679,35,59),(4386,36,43),(0x19c5bc,36,45),(0x2a192d,36,59),(11724,37,43),(38278,39,47),(0xd83b2,40,48),(34302,43,48),(92970,43,49),(3478,43,53),(3831,43,57),(47781,43,62),(0x1f5fdd,45,47),(0x31e5bb,45,48),(0x1c0f61,45,50),(0x3f3eee,45,56),(0x821c0,45,60),(0x3e31ea,45,62),(0x22345,46,46),(0x613e5,46,47),(0x4bc44,46,48),(0x52160,46,53),(0xf04b8,46,62),(0x984b4,47,48),(0xfc2c5,48,52),(0x118d81,48,53),(0x5a2fd,48,62),(49474,49,50),(0xe96b0,50,53),(0x529a7,50,56),(0x2095d1,51,56),(0xe57ae,52,62),(0x53632,53,53),(0x2baec3,53,62),(0x3b507,59,61),(0x206cb4,59,62),(0x16d2fe,61,62),(0x2f774,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(62816,![1,-1,-1,0,-3,2,-3,-4,2,2,3,4,-4]),(199,![13,33,-28,-1,40,1,-14,12,1,1,36,-15,-20]),(675,![35,-17,-35,16,36,1,2,-32,-11,-11,-19,40,29]),(239,![2,39,-32,-10,35,-17,-40,8,23,22,16,-9,8]),(4992,![9,1,-1,-2,6,-2,3,8,-3,-5,-38,-17,40]),(1622,![6,-1,0,-20,-24,2,10,40,38,-25,13,-30,-8])]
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
theorem conclusion : AffineWireTree.Solves t2592 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2592

namespace W113Vega13.C04.N2593
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2593
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2593.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x46d60,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,32512,0x111012000011,[.raw 2 0x3577ff5 32 0x12c0204f13b02c52d182b0e260a216e200a1f0a196e170a150a116e0e07b619]⟩,⟨2,44544,0x1112010000111,[.raw 2 0x15f7fd5 6 0x13902013402]⟩,⟨2,0x20c36,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13802013402]⟩,⟨2,55336,0x110012000111,[.raw 2 0x35f7fd5 13 0x13302013b0136013401310209]⟩,⟨2,2077,0x1210010001111,[.raw 2 0x1df7f55 8 0x138020130020904]⟩,⟨2,12223,0x1110012000111,[.raw 2 0x15f7fd5 21 0x53b0a380a330530052f0a240219080e1911013402]⟩,⟨2,27488,0x1110010001121,[.raw 2 0x15f7f5d 11 0x138021934012b01291907]⟩,⟨2,61918,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13902012e02]⟩,⟨2,17777,0x110012001111,[.raw 2 0x35f7f55 8 0x133020304013a02]⟩,⟨2,0x2375f,0x1001010200110,[.raw 2 0x1f77fd7 14 0x1310201380130012f012c01280a]⟩,⟨2,0x26da0,0x111101010021,[.raw 2 0x355ddfd 31 0x1936012a042902270226282101941d0a1c0a1b281a03a415013b0138013206]⟩,⟨2,14604,0x1000010101120,[.raw 2 0x1ff775f 31 0x13b01380132061936012a042902270226282101941d0a1c0a1b281a03a415]⟩,⟨2,2796,0x1010100211100,[.raw 2 0x1ddfd5f 21 0x12f0205380a320a300a2c021f0219021604120f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2593.length) := [(8345,0,0),(15584,0,1),(16496,0,2),(15328,0,3),(14964,0,4),(17466,0,5),(16237,0,6),(16629,0,7),(15925,0,8),(15828,0,9),(17072,0,10),(16186,0,11),(16004,0,12),(8848,1,1),(16476,1,2),(17068,1,3),(17690,1,4),(15014,1,5),(16121,1,6),(14571,1,7),(15409,1,8),(16348,1,9),(15064,1,10),(15950,1,11),(16296,1,12),(7977,2,2),(16476,2,3),(17427,2,4),(15423,2,5),(15875,2,6),(15960,2,7),(16317,2,8),(16195,2,9),(15429,2,10),(16165,2,11),(16187,2,12),(8633,3,3),(17041,3,4),(14891,3,5),(16051,3,6),(15866,3,7),(16741,3,8),(16429,3,9),(15323,3,10),(16677,3,11),(15983,3,12),(0x179ba9,3,47),(0xf3dcf,3,57),(8186,4,4),(15428,4,5),(15981,4,6),(15051,4,7),(15977,4,8),(16005,4,9),(15323,4,10),(16719,4,11),(15560,4,12),(0x36a5b3,4,36),(0x1b9e45,4,57),(0x30915,4,58),(8587,5,5),(16525,5,6),(17839,5,7),(16469,5,8),(16501,5,9),(17605,5,10),(15017,5,11),(17282,5,12),(8278,6,6),(16310,6,7),(15946,6,8),(16495,6,9),(16529,6,10),(15873,6,11),(16811,6,12),(8323,7,7),(16335,7,8),(15695,7,9),(16998,7,10),(17436,7,11),(15461,7,12),(8468,8,8),(15777,8,9),(15884,8,10),(18028,8,11),(14968,8,12),(8154,9,9),(16299,9,10),(16425,9,11),(16326,9,12),(8529,10,10),(16102,10,11),(16837,10,12),(0x71f54,10,24),(0x56c33e,10,36),(8160,11,11),(15675,11,12),(0x5b24a,11,47),(8426,12,12),(24435,12,43),(0x17bded,12,45),(0x691eb,12,50),(0x2a8b4,13,34),(0x40fe1,13,45),(0x35704,14,50),(0x4397d,14,56),(0x9a211,14,59),(0x23327,15,47),(16960,16,43),(0x36701,16,45),(0x37516,17,59),(0x25a88,18,47),(55797,18,53),(15238,18,56),(0x417c9,21,56),(0x1da06,22,24),(0x31b12,22,50),(0x6513a,22,56),(64561,23,47),(13477,24,25),(0x1961e,24,29),(0xb2d5e,24,35),(8954,24,43),(0x229db,24,45),(0x19af1,24,47),(0x40e52,24,50),(0xf2de7,24,59),(0x1e5a0,26,47),(0x88e66,29,45),(0x61308,29,48),(0x3156b,32,56),(0x241f8,32,59),(0x1e50c,33,47),(0xf775f,34,45),(0xa857d,34,53),(0x12aa17,35,36),(0x24260,35,56),(0x1e4abd,35,59),(0x1565a4,36,44),(0x469e2,36,50),(0x7c835,36,51),(0x1453a9,36,52),(0x134bbd,36,53),(21324,37,43),(195,39,43),(41190,39,53),(4924,42,56),(29046,43,48),(4390,43,49),(47721,43,53),(43639,43,57),(1705,43,58),(0x8b37d,45,47),(0x1e7cc8,45,48),(0x1aea24,45,49),(0x2682c8,45,56),(0x1a52ce,45,59),(0x17f6c3,47,48),(0x22c01,48,48),(0x3b956,48,54),(0x56eb2,50,57),(0xaa2d7,50,58),(0x46c33,51,56),(0x2804b,53,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1517,![4,27,-21,-3,22,-17,-3,-8,-18,13,-40,4,34]),(1319,![13,7,-7,-7,18,-34,-4,36,31,15,5,-40,20]),(1398,![1,-22,5,11,3,-11,-14,21,40,-11,-5,33,-37]),(306,![29,-40,-12,-29,-28,39,4,28,0,-6,34,-7,4])]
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
theorem conclusion : AffineWireTree.Solves t2593 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2593

namespace W113Vega13.C04.N2594
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2594
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2594.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xa33e0849a3253cd52e,0x1000120111100,[.raw 2 0x1fdf55f 21 0x53905380535052d0a2402190618020f1411012c02]⟩,⟨2,0x3cc29fe5ddeed565aa,0x111021000011,[.raw 2 0x357dff5 21 0x12c02053905380535052d0a2402190618020f1411]⟩,⟨2,0x37cbd21769d2b91d50,0x1210010001111,[.raw 2 0x1df7f55 8 0x138020130020904]⟩,⟨2,0x15c29589a18546fadc,0x110101011021,[.raw 2 0x35ddd7d 29 0x2d3923380821021f121d021c021a0217021602120610060d3c19013102]⟩,⟨2,0x43158d02e77297b6f6,0x111101010021,[.raw 2 0x355ddfd 31 0x1936012a042902270226282101941d0a1c0a1b281a03a41501390138013106]⟩,⟨2,0x3b58d5fe5219622c34,0x1111010002111,[.raw 2 0x1577fd5 6 0x13702013902]⟩,⟨2,0x12bf6b6fa6450c5132,0x1111010200111,[.raw 2 0x1577fd5 27 0x3237022b052a322301e622141c141a140f240e140d01d715013902]⟩,⟨2,0xd97025cf5486267c2,0x111012000111,[.raw 2 0x3577fd5 28 0x1963301962c062b01263c1c0a1b0a1a32183c0e02c5130139020c04]⟩,⟨2,0x1902874e1ea1863cbe,0x100101211001,[.raw 2 0x37ddd7d 14 0x13801300128060131012f012c06]⟩,⟨2,0x16446ff3d6fcf9ae2a,0x110101211001,[.raw 2 0x35ddd7d 23 0x3c393c3823330a300a2f192d02290620261c7813013102]⟩,⟨2,0x196f0fdbeea3ab9d24,0x101101210001,[.raw 2 0x375ddfd 31 0x5320a300a2d0a2c021d021c02180212020e0f13013901380131012f012c0a]⟩,⟨2,0x12b2a76fe4c1127aa,0x1102111001,[.raw 2 0x3f5f57d 8 0x128020135020c04]⟩,⟨2,0x53ea758edcbcd7a0a6,0x1001010101120,[.raw 2 0x1f7775f 25 0x138013401310605390a3805330530052f0a24081d02191411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2594.length) := [(0x257204b254f321c14,0,41),(0x223330f2ba49744de4,12,13),(0x1b2ce356a445562ce40,12,26),(0x4b43ad20c14e0d51f8,12,43),(0xc155c83fcb34878d8,13,13),(0x3e1776dd4b4f5cedbc,13,23),(0x2b0dcd037d604d84ec,13,29),(0x289e50c4cf0e8d1d00,13,36),(0x47c3156cd872b2cee,13,41),(0x17430fba7d807b1110,13,49),(0x970848de48f3c0544c,13,56),(0x20fe026e8b6fbe4b5c,14,14),(0x7536a3d8fa6f117e4c,14,18),(0x6add06d2504ed3b2a,14,29),(0x2ac4cb5be8d45cd96,14,39),(0x16e0d84170a4e72810,14,44),(0x4a7ea57ac97bde6ab0,15,36),(0x1e98f096a406437086,15,45),(0x1c2fc836cc6776437c,15,47),(0x5dbd192e3f593d95fa,15,56),(0x385fdf4df546798050,16,45),(0x257179df43259f3d02,16,47),(0x215ac7b62c19bc174c,18,18),(0x10d4e8fb76b77589298,18,35),(0x6c505db3230c64612e,18,45),(0x2967f615b40689d904,20,24),(0x34d134cde8eec82758,20,47),(0x22c9ecc1d6eb7ec6bc,22,22),(0x19036e179c4227d708,22,24),(0xfe28219200f465433c,22,44),(0x4460955959a4aad8d6,22,49),(0xa644f31428c8537526,22,50),(0x41a142160f8d15807e,22,57),(0x1a6484cc19a95ee42a,23,29),(0x5f04fe3278d928cb98,24,24),(0x5efaaaed0c56be52ae,24,29),(0x17a31da2b35b4cd33d0,24,36),(0x937a66ecf86c7b83e,24,41),(0xd1dc4ad95ea214734,24,43),(0x7f81c31e2513979fb2,24,45),(0x5f679346c656f7f7d4,24,47),(0x11fc8de314043a73ab0,24,57),(0x2b829df9ded124cb92,26,56),(0x1864786ecf4af686816,28,48),(0x410720abf2b6cdd81e,29,29),(0x4b97afcbccc3d63e6,29,31),(0x1d3f9bc2c1a9a335f6,29,33),(0x1887061eed8f5046abe,29,36),(0x2e59f01a338ebcfca,29,38),(0x576dd74bcccefb1f0,29,43),(0x109ba9c55118bc627fa,29,48),(0x3e8f53d45b4d51b951,29,53),(0x5e4c2a9de792d2bd91,29,57),(0x77ef43d6612330f7c2,30,56),(0x98cb410218c0ec83a0,31,47),(0x20aace2447b6a17992,31,56),(0x1cfdb99999ccdbec360,32,36),(0x10a57a30485624f7d32,32,56),(0xb524f18a8813366540,33,36),(0x443eb19e4a89be9424,33,56),(0x442483df67d310a20,34,38),(0x1fad961833e961fec,35,39),(0x344795bf52322fecc,36,38),(0x64234f5172907e8710,36,51),(0x10869f6509c334b77e,38,56),(0x59d85d56742fe34dc2,38,57),(0x8622d1e63c6c802f,39,44),(0x1169870546dc213c14,39,50),(0x2a0d5c9f2aa4e90299,41,45),(0x1c94554595cffc0048,42,44),(0x11c8f6e57d52529177,42,47),(0x2bea42bc8a33811d39,42,53),(0xf0db71a8368ed48ea,42,57),(0x602ac0f7e1a2f91e,43,43),(0x309569108300fe0aed,43,48),(0x4c4f9aac1e72fcac1,43,54),(0x34bd864fa623ecd7e,43,57),(0x489b759cccab4ad57b,47,47),(0x13b88dd1f561071d77,49,50)]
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
theorem conclusion : AffineWireTree.Solves t2594 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2594

namespace W113Vega13.C04.N2597
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2597
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2597.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x3559b,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13a0224020306012c02]⟩,⟨2,19883,0x1001102111000,[.raw 2 0x1f5f57f 8 0x134020c04013302]⟩,⟨2,41549,0x110012000111,[.raw 2 0x35f7fd5 8 0x133020134020c04]⟩,⟨2,74783,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013402]⟩,⟨2,4623,0x110012001111,[.raw 2 0x35f7f55 10 0x1330203040138020c04]⟩,⟨2,3511,0x1110210001111,[.raw 2 0x15f7f55 8 0x137022404013802]⟩,⟨2,53874,0x1110010201111,[.raw 2 0x15f7f55 10 0x1370224022306013802]⟩,⟨2,58366,0x110101010021,[.raw 2 0x35dddfd 14 0x139012f012c0224080131020304]⟩,⟨2,22194,0x101001010021,[.raw 2 0x377ddfd 21 0x139020535052f142402190216041402100a031411]⟩,⟨2,6126,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13102012f012e012d022c08]⟩,⟨2,79850,0x1001010101120,[.raw 2 0x1f7775f 14 0x1310203040139012f012c022408]⟩,⟨2,97256,0x1102111000,[.raw 2 0x3f5f57f 8 0x134020133020c04]⟩,⟨2,43722,0x1010110101120,[.raw 2 0x1dd775f 21 0x535052f142402190216041402100a031411013902]⟩,⟨2,0x1e058,0x101001020011,[.raw 2 0x377dff5 8 0x13902012f020704]⟩,⟨2,22667,0x1011010201110,[.raw 2 0x1d77f57 16 0x131012f012c0203080130012d012c06]⟩,⟨2,12799,0x111021000011,[.raw 2 0x357dff5 10 0x12c02013a0224020306]⟩,⟨2,23857,0x111001020011,[.raw 2 0x357dff5 14 0x139012f012c06013a0224020306]⟩,⟨2,14366,0x100101210000,[.raw 2 0x37dddff 25 0x13002012a0329012703261e210a1f1e1a0192160a1202d413]⟩,⟨2,7274,0x100101211000,[.raw 2 0x37ddd7f 19 0x12e02053a0a240a22021d04160215020e0f0f]⟩,⟨2,56356,0x100101211001,[.raw 2 0x37ddd7d 14 0x12e012d012c060131012f012c06]⟩,⟨2,15452,0x110101211001,[.raw 2 0x35ddd7d 12 0x12f012e012d022c08013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2597.length) := [(4184,0,0),(6644,0,1),(5252,0,2),(4624,0,3),(6123,0,4),(5456,0,5),(6344,0,6),(6558,0,7),(6265,0,8),(5752,0,9),(6410,0,10),(6520,0,11),(7113,0,12),(3017,1,1),(5370,1,2),(5871,1,3),(6309,1,4),(6420,1,5),(6232,1,6),(6174,1,7),(6479,1,8),(6468,1,9),(6178,1,10),(5714,1,11),(6203,1,12),(3074,2,2),(7026,2,3),(5391,2,4),(7258,2,5),(6312,2,6),(6686,2,7),(6609,2,8),(6514,2,9),(6782,2,10),(5294,2,11),(4961,2,12),(3618,3,3),(5950,3,4),(6258,3,5),(6093,3,6),(5992,3,7),(6236,3,8),(6147,3,9),(6415,3,10),(5958,3,11),(0x21ea9a,3,12),(0x55035,3,18),(0x5de69,3,24),(0x3973d5,3,34),(0x18a02,3,36),(0xad1ae,3,54),(3420,4,4),(5818,4,5),(6214,4,6),(5377,4,7),(6808,4,8),(6499,4,9),(6283,4,10),(5853,4,11),(6226,4,12),(3069,5,5),(5813,5,6),(6650,5,7),(5171,5,8),(5915,5,9),(5176,5,10),(6302,5,11),(6794,5,12),(3053,6,6),(5858,6,7),(6154,6,8),(5940,6,9),(6532,6,10),(6542,6,11),(5870,6,12),(3546,7,7),(5164,7,8),(5495,7,9),(5616,7,10),(6908,7,11),(6761,7,12),(3032,8,8),(5820,8,9),(6192,8,10),(6830,8,11),(6221,8,12),(3167,9,9),(5593,9,10),(6261,9,11),(6356,9,12),(3392,10,10),(6902,10,11),(5751,10,12),(2843,11,11),(5869,11,12),(0x211df8,11,36),(3441,12,12),(0x2c513f,12,45),(0xbf217,12,53),(0x24c22d,12,57),(0x39ffa,13,45),(0x353bd,14,53),(90954,15,45),(8838,16,43),(84843,16,53),(0x65ac2,18,35),(9106,18,43),(15627,18,47),(92778,18,53),(17207,22,22),(44825,23,47),(0x4be96,24,35),(0xdb917,24,36),(0x4bdfb,24,45),(0x7f791,24,47),(0x1f464,28,36),(571,28,47),(0x222a2,29,36),(43209,31,34),(28234,31,35),(0x74df4,31,36),(0x173835,32,36),(0x51ce0,34,36),(5167,34,43),(0xe4612,34,45),(65333,34,52),(0x576cc,35,37),(0x2b0e4,35,44),(0x1a77d,35,54),(0x229a15,35,55),(17640,36,43),(0x159980,36,45),(0x192aa7,36,55),(0xcc0b0,36,57),(5042,43,44),(3362,43,46),(3070,43,48),(0xa2c23,44,45),(0x60dd6,44,47),(58735,44,53),(0x63ed4,45,46),(0x5c218,45,48),(0x6374b,47,48),(0x1b7b9,47,56),(7822,48,48),(0x492ef,48,52),(0x80e36,48,56),(0x8ed99,48,57),(0x7f505,53,55),(0x69bed,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(196,![3,40,-28,2,13,-11,-15,-24,14,14,-5,-14,15]),(432,![11,5,3,0,7,12,-28,-15,1,1,26,11,-40]),(423,![6,13,32,6,18,-35,-3,-26,-22,-22,-10,40,14]),(505,![40,16,1,-37,-20,-7,1,15,-6,-6,8,0,6]),(499,![13,-13,-25,-4,25,-14,9,40,1,4,-18,-18,26]),(1215,![38,-5,-1,7,16,-39,13,-11,10,-31,31,40,5]),(1796,![7,34,28,-40,-21,-27,-7,16,-10,-6,2,-10,13]),(913,![28,6,-34,-25,17,-1,-3,14,-1,4,-24,-4,40]),(517,![6,11,-8,-7,25,-22,4,-40,14,9,8,1,-9]),(581,![10,-10,-16,-18,2,-17,26,21,1,-25,16,40,-21])]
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
theorem conclusion : AffineWireTree.Solves t2597 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2597

namespace W113Vega13.C04.N2598
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2598
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2598.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xcfccc3347f807a36,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0xbe9ebede374bcbd4,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013402]⟩,⟨2,0x1a2cd827428d45e,0x1110012001111,[.raw 2 0x15f7f55 10 0x133020c020306013802]⟩,⟨2,0x2b9ec0383f2c0d4c,0x110101010021,[.raw 2 0x35dddfd 14 0x139012f012c0224080131020304]⟩,⟨2,0x1645dccfd29e5762,0x1112010001111,[.raw 2 0x15f7f55 6 0x13702013802]⟩,⟨2,0x39c55612f944317a,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02012f02]⟩,⟨2,0x2c67836e962bbff8,0x110012001111,[.raw 2 0x35f7f55 10 0x1330203040138020c04]⟩,⟨2,0xae242c26ce2698c2,0x101001020011,[.raw 2 0x377dff5 8 0x13902012f020704]⟩,⟨2,0xda1909d3fbcd9b6,0x1102111000,[.raw 2 0x3f5f57f 8 0x134020133020c04]⟩,⟨2,0x2f5170741aec7d2e,0x101001010021,[.raw 2 0x377ddfd 23 0x13902053a0535052f0a24021902180216021402100f13]⟩,⟨2,0x2dc22b27d43edacc,0x110101211001,[.raw 2 0x35ddd7d 12 0x12f012e012d022c08013102]⟩,⟨2,0x1221835c49155524,0x1001010101120,[.raw 2 0x1f7775f 14 0x1310203040139012f012c022408]⟩,⟨2,0x5aef3417883b0be,0x1011010201110,[.raw 2 0x1d77f57 16 0x131012f012c0203080130012d012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2598.length) := [(0x6e42579ab003e5f0,3,18),(0x61b9d08160d4db18,3,34),(0x634f2be804709958,7,29),(0x28e13b6a5abc4fb48,11,47),(0xffab74d6738c64eb4,12,12),(0x9b16cc0bbcc5acb0,12,18),(0x105a17c4244b53150,12,25),(0x7751a696d9fee964,12,35),(0x5067725f97482346,12,43),(0x38aea802930cb344e,12,45),(0x7a94813243914c760,12,57),(0x3e7c3911f943aa374,13,45),(0x608bd9021ca17424,14,22),(0x2f607f0ca44390e4,14,45),(0x6432dcb69ba23ac6,14,50),(0x38cc47023d9d248aa,14,53),(0xbc3154d219ec3fb4,14,58),(0x2e3b57374a261e36c,15,45),(0x2706a493e5faf260c,15,53),(0x5208b0380137eb98,15,58),(0x184da9e613235dff8,16,45),(0x49e624d710719904,17,58),(0x23d5a155ae6fd1e30,18,35),(0xd9f958fdb88d31a,18,43),(0x1a02e9b159fb776c,18,47),(0x3d43ddbe13411fd8,19,45),(0x63139829d05c568,22,22),(0x3ca0ef89d89f5da0,22,24),(0x106be3ee793c574a,22,49),(0x11359c9ce2d1fbb2e,22,50),(0x8c4c3733c463463c,24,29),(0x22e0c4683721e6,24,43),(0x35a82c933fa597b8,24,47),(0x11f5598561424c444,24,51),(0x46dc24596b6eb43a,24,57),(0x81cd88bc6a3cafd8,26,58),(0x3de5a445a9404abe,27,50),(0x81668ac84cdac0a,27,53),(0x6ea94e6c57950c8e,27,58),(0x71306ea24b481004,28,47),(0x1eb4d955a7bace996,28,58),(0x5614da0033d1d774,29,36),(0x32ec2040995d76964,29,44),(0x573d56dc34bce0c0,29,50),(0x41b1566e062ae898,31,47),(0xf27d03a8676934fc,32,34),(0x1501d99cdbd3d25a,32,47),(0x14255f2233bb97dde,32,58),(0x32d13abeaf54a838,33,34),(0x9825fa34a8c2a35e,33,58),(0x27a77aa4ed6b9b13a,34,46),(0x39fc5e8b5ed778e6e,34,52),(0x23ffb61ebd00dc6b2,34,53),(0x139c0c56d50b4a0e,34,57),(0x1868f64c1310c4fea,35,55),(0xbe80fed9f4409bf62,36,44),(0x67909fc667e29d,38,45),(0x30dfd5d48f36090d,38,47),(0xd1810df7578ee47,38,58),(0x2765b454d3e1be14,42,45),(0x76b9ce5bf4df6bb,42,58),(0x11bdd10d4cf35af,43,43),(0x3fb173080d2efe3b,43,48),(0x2b596e791ab78140,43,49),(0x3c1e7024f71033f0,43,58),(0x1b64a72d3bf0318eb,44,44),(0x2b1dc0bcb2c205a83,45,45),(0x271b7161053fb8714,45,47),(0xcb4e888274b2cfe3,46,57),(0x2a43a2d36aaabaf3d,47,48),(0x1f43b6f16b7938695,47,50),(0x3cbc9bd41ae4d7119,47,57),(0x21debe1d982e63e64,48,48),(0x1b889838859467550,48,57),(0x155eed19423e5168f,50,55),(0x27671f2f098598f74,53,55),(0x2e64c3c80bf770b80,56,56),(0x376a859644bfad46e,57,57),(0x1b0d61c607b68b7b9,57,58)]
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
theorem conclusion : AffineWireTree.Solves t2598 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2598

namespace W113Vega13.C04.N2604
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2604
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2604.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x5a66bec53a6b23a7a,0x1010210101100,[.raw 2 0x1df775f 21 0x139020a3e053d0a31052c1424061d021802121411]⟩,⟨2,0x1a6ba5a8f2868ccfa,0x1000102111100,[.raw 2 0x1fdf55f 12 0x1350134012d020c08012c02]⟩,⟨2,0xcec85601cc59d335c,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13b0224020306012c02]⟩,⟨2,0x3fe9c0bfd0168caf0,0x101021010011,[.raw 2 0x377ddf5 12 0x13e013b012c022408013902]⟩,⟨2,0x5ad1bdf9b60124fc8,0x101201010011,[.raw 2 0x377ddf5 21 0xa3e053d0a31052c1424061d021802121411013902]⟩,⟨2,0x2a67c806d3e3e3b34,0x110101011201,[.raw 2 0x35ddd7d 12 0x13d012f012c020308013102]⟩,⟨2,0x74c1e056cc7164fc8,0x1001010100120,[.raw 2 0x1f777df 12 0x13102013e012f012c022408]⟩,⟨2,0x1e891437bed0c110a,0x1110010201111,[.raw 2 0x15f7f55 10 0x1370224022306013802]⟩,⟨2,0xc052ed800639c56e,0x1110210001111,[.raw 2 0x15f7f55 8 0x137022404013802]⟩,⟨2,0x4d1ec9d5c155e5318,0x110012000111,[.raw 2 0x35f7fd5 8 0x133020134020c04]⟩,⟨2,0x2a05ccd6975f0b9fc,0x1102110000,[.raw 2 0x3f5f5ff 10 0x138020133020c020306]⟩,⟨2,0x42bd209c6aa31d442,0x1102111000,[.raw 2 0x3f5f57f 8 0x134020133020c04]⟩,⟨2,0x4d320cb70b357e8e6,0x1101210000,[.raw 2 0x3f5ddff 10 0x1380201370224022306]⟩,⟨2,0xd64be49fe63647fe,0x111001021011,[.raw 2 0x357df75 12 0x13e012f012c06013b022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2604.length) := [(0x3bec2ed139317b0e20,10,61),(0x2495d4753cc54b622e,11,60),(0x33938663298190ae24,12,12),(0x484904cf5dd923b30,12,25),(0x1ee8017d56663f128,13,45),(0x7c4a750cd7148465a,13,59),(0x966e34c5217c6e766,13,60),(0xaa20c2eea34f941aa,13,62),(0x2931bf7233feb51e90,15,36),(0x12ab14920d4f7a8e4,15,46),(0xdba8818cc13283aa,15,47),(0x4ea7fd52280efafba,15,57),(0x13870ac7e6b06ce0f4,15,62),(0x137e4021e7c7d893a0,16,57),(0xb2a88125c47a44dae,16,62),(0xd28b6fb630dd4eb4,18,25),(0x4521bf2d7fdb0748d4,18,35),(0x22d2ec58d95e2a52e,18,43),(0xca9e8511c323996ba,18,60),(0x1f064ad2a97c34b7b0,18,62),(0x17753b06b4c58a55a,21,48),(0x1f369619821019dcea,22,44),(0x3122b6319fc8c2666,23,62),(0x1ac9e6e09a9ab1a50,24,25),(0x3653fbec3b1e5c0aa0,24,35),(0xfdc4652551a600ee8,24,36),(0x226f1bf9bb0bfeaa0c,24,45),(0xa226b45c7994cc410,24,46),(0xc203b2b0cd24bf44e,24,47),(0x2e56a9b4c9c1fe793c,24,57),(0x1e8b300651c35b4d6c,24,62),(0xaf28528068e267a84,26,36),(0x12512712b2b126414,28,29),(0x173a52ddca804e38c0,28,36),(0x18035981694b2134,28,48),(0xed654f18e11dd014,29,29),(0x19413182043c679dc,29,34),(0xdbba76957932b0984,29,45),(0x743abf0f0c9721b8a,29,46),(0x27f289ef07452c1e9e,29,57),(0x3160e5de239bcab56,29,61),(0x3d2a9fb1ba2a931168,29,62),(0x93a9625544d67c2e4,31,36),(0x1fbcb88e28c916034,31,62),(0x709b7511b58932a60,32,36),(0x558e4d6f5beea3c38,32,48),(0x77f8b888ae3fb49b9c,34,34),(0x2a248eba0e2b156b4,34,43),(0x11159d671d1e47043a,34,60),(0x56eb191ce87f14f3fe,35,55),(0x2033bf04cc74f61a0,35,61),(0x17fb9ac0abf5f6148,36,43),(0x597d606dd116d9fb52,36,45),(0xea14c0a8583bd43f4,36,50),(0x5798a557415ac50584,36,61),(0x1f8ea5bf27a1c80c2c,36,62),(0x14df9a29407c987b2,42,48),(0x36c2c359aee4a627,43,43),(0x2f6f2455f7493f0df,43,44),(0x848d44ed0b6a54e0,43,48),(0x25f68e1798bbe80b,43,55),(0x1abc08441efaab766,43,57),(0x18ca2228e339bbd029,44,44),(0xe817b87889317ac5b,44,50),(0x1a9ec15ba77714b343,44,60),(0xf124b7d1b5da183c8,44,61),(0x20737097331c009bb,45,55),(0x9cb8ce882ea778a5a,48,50),(0xa0624b2c05edd558,48,58),(0x115cfdf4091ac9bc3c,50,50),(0x1b015f9e77cba5601,51,61),(0x24afe63e7d1bd188eb,53,55),(0x13dae89afb28708989,53,61),(0x9f1e99a479d6d2342,54,62),(0x10776cdd631ba7f8b4,55,60),(0x362c03986244f48d51,56,56),(0x64ca66e9e35bc670a,60,60),(0x5ff4c28dbb2b541f1,62,62)]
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
theorem conclusion : AffineWireTree.Solves t2604 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2604

namespace W113Vega13.C04.N2606
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2606
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2606.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x20b54cc9002e706646bd9c0,0x1000120110100,[.raw 2 0x1fdf5df 10 0x13b022404012c020304]⟩,⟨2,0x9e5ba549d4ab9b2456512,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13f020404012c02]⟩,⟨2,0x8a94a9cc7ea18f48f8de7c,0x1000102110100,[.raw 2 0x1fdf5df 14 0x1380135012d020c08012c020304]⟩,⟨2,0x63f757b6e55905c8b3ac268,0x1000210101100,[.raw 2 0x1ff775f 27 0x13f021936012a042902270226282101941d0a1c0a1b281a03a415]⟩,⟨2,0xa0a3851550685c2c80689c,0x1000120101100,[.raw 2 0x1fdf75f 8 0x13f02012c020404]⟩,⟨2,0x1880ed1006bf91d91d2eb1e,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13f02482b25290dd62314200a1e05da1c141a0a160a130a0e02f20d0ea117]⟩,⟨2,0x50d95d6d5efbb8e8072042,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1350222020c06012802]⟩,⟨2,0x598eb3d90c7dd269546074,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1330222020c06013402]⟩,⟨2,0x159696ba36ffc1fefeedc4,0x1110010201111,[.raw 2 0x15f7f55 10 0x1370224022306013802]⟩,⟨2,0x32e95d527e8de3693976bc,0x102110100,[.raw 2 0x3fdf5df 14 0x1380135012d06012c020c020306]⟩,⟨2,0x936c28afce46ddee9f2cfc,0x102111100,[.raw 2 0x3fdf55f 12 0x1350134012d06012c020c04]⟩,⟨2,0x4ceef24ee62c56c33a43ce,0x2010100110,[.raw 2 0x3ff77d7 6 0x13202013602]⟩,⟨2,0x311309b05b1bef75c09e94,0x110012000111,[.raw 2 0x35f7fd5 8 0x133020134020c04]⟩,⟨2,0x4864c84c98b8f68e8b9c12,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013402]⟩,⟨2,0x195f7c68058eb8c7da0c3ae,0x110101010201,[.raw 2 0x35dddfd 12 0x13d012f012c060131020304]⟩,⟨2,0x2d6a8bb41ec72342393f96,0x1102111000,[.raw 2 0x3f5f57f 8 0x134020133020c04]⟩,⟨2,0x15c33e794718b5dbb153d62,0x111001010211,[.raw 2 0x357ddf5 29 0x143d143b14360a350a2f142c032b0a23121c04160c0d0a033719013f02]⟩,⟨2,0x65d0d861724d08d3835cd2,0x111201010011,[.raw 2 0x357ddf5 27 0x1936012a042902270226282101941d0a1c0a1b281a03a415013f02]⟩,⟨2,0x2c4ecb3587211e4942f6324,0x1001010200111,[.raw 2 0x1f77fd5 32 0x1963f02ac3c02ac3103c22c062b012a461a3c163c1204f113012f012e012c06]⟩,⟨2,0x5ad517683d8e4684727f2c,0x1211010001111,[.raw 2 0x1d77f55 6 0x13702013002]⟩,⟨2,0x1c6ef141cb6be4b8eb0d6,0x111021001011,[.raw 2 0x357df75 10 0x12c020304013b022404]⟩,⟨2,0x1f8c578d4400672f665e278,0x100101210000,[.raw 2 0x37dddff 25 0x13002012a0329012703261e210a1f1e1a0192160a1202d413]⟩,⟨2,0xa64cc8195ef340a2a72a06,0x200101110000,[.raw 2 0x3fdd5ff 6 0x13002013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2606.length) := [(0x3d60c49adebe8688a18e9e,3,38),(0x11db9f9982cebbb66904e72,3,41),(0x930473655e0979133ff3e0,3,42),(0x190383698041ef627b313ec,13,13),(0x24809709c84e4bbf4844278,13,14),(0xd07f4c1d1c6774cd675154,13,18),(0x16af5afd4616240676bc19a,13,59),(0x3f05f0fbbd3048693accd5c,14,53),(0x2dd3e889a7a3985c86875c,15,15),(0x2d792e5c6a6181e319b6578,15,45),(0x131ec76a0d5e1a9e570252e,15,63),(0x486b4372adf467e834d3b90,16,34),(0x5a5befcecce96dc53b0f02,16,43),(0x341695c05c19c86d5ab2c4,17,43),(0x2d888dd0450332bf820af2,17,46),(0xac81fec7921f0e68dc4b9c,18,35),(0xe63e2ae006491e1b5c838,19,43),(0x6dfc71e8214846d5a1e9de,19,45),(0xd5ca2e696d0ee123586278,20,22),(0x4af763d014fa16d381f92e0,20,50),(0x6f494f66135fdca7e08c8c,22,22),(0x10a990a815ef3ca934a80b8,22,31),(0x5e7e9ad478bd64e0185ac0,23,35),(0x13897fe94269f290adf2f2,24,43),(0x2d792e5c6a6181e319b6578,25,45),(0x3287da645b5d53910474294,25,59),(0x23892f295d1f2d5cf679c50,26,35),(0x4529f2690fa6612e761a582,26,45),(0x296751c6f28dd19c547f7ba,26,63),(0xa3f42ddbcb9b8981761f5c4,28,29),(0xe8fcd0605d27d625cffe44,29,43),(0x10cdf1d51c2e6641402ec2a,29,50),(0x9317906067b891d22dcd1f2,29,56),(0xb66c6d6fcfc7738990722c,29,62),(0x1418a901aac9b1c6111361c,31,32),(0x2b099f909eb66cb04c14cc6,31,53),(0x26f367929e47fe585cf1ec,32,33),(0x1d0503697fd77fa2b08c9d4,32,60),(0x2a1a9be26b6aa9539d25322,32,61),(0x4af4332ed384fc9ad4514cc,33,35),(0x41a76f2ad9cb9ce41b130,33,51),(0x27c9a2f30c6cd456073d8ba,33,60),(0x153a8f4a97c5b89cee5c9d4,33,61),(0x8a55350c6a40f18580a1ea,34,41),(0x10776896a6e1cdc5595ec80,35,38),(0x1bd189d70bac785b2a25f18,35,41),(0x1ddd99a782efb2478b05440,38,46),(0xcb60561a5bbd1e042c6ff0,38,47),(0x3d5c1c919769188cbb02a5,38,53),(0x10cceb7495b4801a8e77cee,38,63),(0xea6c0d3387e1d8bddf60,39,43),(0x23caf46b9d1992b2ccc348,39,47),(0x3bba4fb9c78049aa77c1f,41,43),(0x24f6e7399aafe57322036e,41,45),(0x1db7482779c3b3d3e29317,41,50),(0x109d92ad3d8bc78ef45ad55,41,61),(0x868f34ce33d790b1288ef6,41,63),(0x3d47333d5e3f3ade8c6a71,42,47),(0x1476260943efb792143a8,43,43),(0x1152fb54f0f6094a83d495,43,54),(0x86df876b7f0a3b85287c3,43,60),(0x9183b607be3641d223578b,43,61),(0x76966db71d7813be769244,43,63),(0x6aac762a02b632c4f90b002,46,61),(0x2455b9536215db8ce1db1c6,48,61),(0x15d38383b820b03ae1692ae,50,50),(0x2992181b60015b006010c82,56,56),(0x753f239ad445396d5623bde,62,62)]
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
theorem conclusion : AffineWireTree.Solves t2606 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2606

namespace W113Vega13.C04.N2607
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2607
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2607.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x887bf186ebba84,0x1020110100100,[.raw 2 0x1fd77df 8 0x13e02013f020304]⟩,⟨2,0x3c0f89066c1f55c,0x1020110101100,[.raw 2 0x1fd775f 6 0x13902013f02]⟩,⟨2,0x281baf9dae24e78,0x1000120110100,[.raw 2 0x1fdf5df 10 0x13b022404012c020304]⟩,⟨2,0x685f550cd7b044e,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13b0224020306012c02]⟩,⟨2,0x28b3a978906db6e,0x110012000111,[.raw 2 0x35f7fd5 8 0x133020134020c04]⟩,⟨2,0xca08497bdb27f8,0x110012001111,[.raw 2 0x35f7f55 10 0x1330203040138020c04]⟩,⟨2,0x1a8a2e4d24e556a,0x110101011201,[.raw 2 0x35ddd7d 12 0x13d012f012c020308013102]⟩,⟨2,0x38692976cbbbb2,0x1000110121100,[.raw 2 0x1fd775f 10 0x13b0224020306013f02]⟩,⟨2,0x38f678812c8ca08,0x121001010011,[.raw 2 0x377ddf5 6 0x13f02013902]⟩,⟨2,0x12a4edf6c31c258,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1330222020c06013402]⟩,⟨2,0x6de82af312bcf08,0x1001010101120,[.raw 2 0x1f7775f 10 0x131020304013f022404]⟩,⟨2,0x2428ee1aad0bc0a,0x110101020011,[.raw 2 0x35ddff5 10 0x13f022404013b020304]⟩,⟨2,0x525acff16e6bfda,0x1102110000,[.raw 2 0x3f5f5ff 10 0x138020133020c020306]⟩,⟨2,0x2156708ce389436,0x1102111000,[.raw 2 0x3f5f57f 8 0x134020133020c04]⟩,⟨2,0x23458522911da7c,0x1101210000,[.raw 2 0x3f5ddff 10 0x1380201370224022306]⟩,⟨2,0x2bc52461b5d522,0x111001020011,[.raw 2 0x357dff5 10 0x13f02013b0224020306]⟩,⟨2,0x21c0351e730edc0,0x101001210011,[.raw 2 0x377ddf5 28 0x323f5530552c042b46231e220e1c1c1a061908131a1201aa17013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2607.length) := [(0xbbb343a91c6c61a,11,45),(0x33eadfcb4f79ad74,12,12),(0x53c42544efcf28,12,25),(0x3a321fcebdb0fa,12,43),(0x15e907398f0fed4,13,13),(0x229c7d5ee799704,13,24),(0x5c37f1d0f54d480,13,59),(0x4d76bb9982543ee,13,60),(0x43bc2212de9b222,13,61),(0xd6c2e6b2a15c7b8,15,36),(0x125800ba91672ee,15,45),(0x569a42fd5c2496,16,43),(0x3c8475cc8cfe044,16,46),(0x4265bd076352c0a4,18,35),(0x63a326c9638bd58,18,36),(0xafbfeede822a7c,18,43),(0x34b4e7170af392,18,53),(0x4e75c1e0129d94a,20,46),(0x597380cde5586fa,22,44),(0x98cfc9621ea11e6,22,50),(0x6c30d796a373d08,22,57),(0x2b663a27f9dadc6,22,62),(0xf49f16cd495c00,24,25),(0x2358ea16e76bdbcc,24,35),(0x1e8cd7415d987486,24,45),(0x19e6fd1483826c9e,24,46),(0x11c68f70276edbc,24,48),(0x42f7af4ad91e40c,26,36),(0x21f2cc35bcde08,28,46),(0x5e6cfcf43664b3e,28,48),(0x2683f86df6dd57c,29,29),(0x1f0b1123a650cbc,29,34),(0x3a6f6d5cb19a0f4,29,48),(0xb8539dae774d33a,29,60),(0x30ca69b737d7188,31,35),(0x2db2f9de78b1cb6,31,46),(0x1547701c0e7654d4,32,36),(0x8e2f2ec252a892,32,46),(0x423cfa45dc7bce38,34,34),(0xd16a5d2c5785e4,34,57),(0x48dd8e0c6f41700,35,36),(0x1bcdcc92576aa2f8,35,44),(0xc88b37575650a30,35,50),(0x225fde69158df930,35,55),(0x74f8498f6c65a60,35,57),(0x850e656cbf3aa1e,35,61),(0x8ec33071ed25724,35,62),(0x527212ed6e17e2,36,43),(0x4349d0c48ab1cffe,36,45),(0x3f328fc161f05bf8,36,61),(0xcaceb8710c1e846,36,63),(0x11bb696e712516,43,43),(0x174f22205301cab,43,44),(0xd9bf0b49b07cd0,43,46),(0xc5fd957f9779a2,43,48),(0x1ccc6f9fbec6d93,43,62),(0x111302d330ba547b,44,51),(0x1b8d97c6c9823e5,44,62),(0x21cce226c3ad3b7,45,46),(0x1a5a9a503adcb6c8,45,55),(0x33ce64be42cd688,45,61),(0xebf0e3b0326f0a6,46,62),(0x4051e706e8d99f0,47,61),(0x90bfd395fdbedb8,48,56),(0xc76999940e89469,48,62),(0xc1fcd78720bcb90,50,50),(0xed657e771bd0520,50,57),(0xf622557f5651100,50,62),(0x58218d6d8065f69,51,61),(0x22ad3f5c144c7636,53,55),(0xfa3d546823d2f8d,53,61),(0x198feb5a52ae34cc,56,56),(0xbc48637107a43a4,57,57),(0x22673512a65acb71,57,62),(0x9a729ff7cf4f735,61,63)]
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
theorem conclusion : AffineWireTree.Solves t2607 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2607

namespace W113Vega13.C04.N2608
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2608
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2608.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,36996,0x1000102111100,[.raw 2 0x1fdf55f 12 0x1350134012d020c08012c02]⟩,⟨2,0x542f6,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13b0224020306012c02]⟩,⟨2,41689,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x138020c040133020304]⟩,⟨2,16886,0x1112010001111,[.raw 2 0x15f7f55 6 0x13702013802]⟩,⟨2,36662,0x1010110201100,[.raw 2 0x1dd7f5f 25 0x139022d302d2c022b50230e1d041c121a02131012020d5a15]⟩,⟨2,0x2c808,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13102012e012d012c020a08]⟩,⟨2,27053,0x1102110000,[.raw 2 0x3f5f5ff 10 0x138020133020c020306]⟩,⟨2,31281,0x1102111000,[.raw 2 0x3f5f57f 8 0x134020133020c04]⟩,⟨2,0x20e14,0x111021000011,[.raw 2 0x357dff5 10 0x12c02013b0224020306]⟩,⟨2,1719,0x1101210001,[.raw 2 0x3f5ddfd 21 0x13c0138012c01280209013d013c01370135012e0a]⟩,⟨2,14872,0x110012001111,[.raw 2 0x35f7f55 10 0x1330203040138020c04]⟩,⟨2,81331,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013402]⟩,⟨2,26488,0x1110012001111,[.raw 2 0x15f7f55 10 0x133020c020306013802]⟩,⟨2,23245,0x110101211001,[.raw 2 0x35ddd7d 12 0x12e012d012c020a08013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2608.length) := [(5108,0,0),(10272,0,1),(9934,0,2),(10083,0,3),(10127,0,4),(10091,0,5),(10255,0,6),(10198,0,7),(10096,0,8),(10261,0,9),(9896,0,10),(10023,0,11),(10285,0,12),(0x1d4e8,0,18),(20111,0,43),(5110,1,1),(9582,1,2),(10255,1,3),(10319,1,4),(10067,1,5),(10313,1,6),(10136,1,7),(10270,1,8),(10489,1,9),(9524,1,10),(9697,1,11),(10205,1,12),(5292,2,2),(10301,2,3),(10281,2,4),(10225,2,5),(9887,2,6),(9992,2,7),(9820,2,8),(9647,2,9),(10782,2,10),(10677,2,11),(10229,2,12),(5055,3,3),(10046,3,4),(10128,3,5),(10084,3,6),(10123,3,7),(10109,3,8),(10070,3,9),(10095,3,10),(10104,3,11),(10154,3,12),(0xf7632,3,16),(0x30c8e0,3,36),(0x26cc4a,3,54),(0x331f21,3,61),(5017,4,4),(10068,4,5),(10080,4,6),(10135,4,7),(10085,4,8),(10024,4,9),(10161,4,10),(10130,4,11),(10080,4,12),(5078,5,5),(10094,5,6),(10145,5,7),(10148,5,8),(10055,5,9),(10275,5,10),(10212,5,11),(10074,5,12),(5115,6,6),(10221,6,7),(10206,6,8),(10269,6,9),(9869,6,10),(9936,6,11),(10196,6,12),(5093,7,7),(10148,7,8),(10239,7,9),(10030,7,10),(10071,7,11),(10233,7,12),(5212,8,8),(10519,8,9),(9750,8,10),(9771,8,11),(9965,8,12),(35682,8,43),(5259,9,9),(9595,9,10),(9620,9,11),(9982,9,12),(5574,10,10),(10957,10,11),(10155,10,12),(0x50372,10,34),(0xaacc6,10,57),(5413,11,11),(10240,11,12),(0x111722,11,45),(5174,12,12),(0x44306,12,13),(38015,12,43),(0x82688,12,45),(0x6c165,13,60),(0x4b31c,13,61),(20254,16,43),(0x358ab,16,45),(0x10dec0,18,35),(1491,18,43),(0xc9d31,18,44),(95552,18,48),(0x1fe26,18,60),(0x29073,18,61),(4139,19,43),(9985,19,60),(11821,23,43),(0x14b71d,24,45),(0xa42dc,24,46),(0x4e55f,24,60),(0x51d78,24,61),(31187,26,60),(0x2e94a,26,61),(0x862c2,28,36),(0x719cd,29,45),(0xdc981,29,46),(0x21dec,29,48),(0x1c0cf,29,50),(63506,29,59),(0x90cd5,29,61),(3318,31,43),(0xfe311,34,36),(0x2a079,34,46),(29525,34,47),(0x47a61,34,57),(0x16cb3e,35,36),(0x115f0e,35,57),(77083,36,43),(0x82146,36,46),(0x38f570,36,47),(0xaa357,36,52),(0x3119de,36,59),(754,42,43),(5585,43,44),(48550,43,49),(9325,43,61),(0x1d2e0b,44,57),(0x51e63,45,45),(0x6e261,45,46),(0x9b08d,45,47),(0x97ad9,45,54),(40600,45,61),(0x43232,46,48),(0xf5840,46,57),(71147,46,61),(21396,51,55),(0x3c932,52,61),(0x110ea4,53,55),(0x4cadd,53,57),(0x64e54,57,57),(0x28fac2,59,61),(24911,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(351,![15,-5,4,0,-40,18,19,-17,-5,1,-6,5,4]),(14416,![0,2,-1,0,1,0,0,0,-2,-1,-2,3,4]),(325,![9,23,-27,0,-1,-5,11,5,15,24,-40,-32,-1]),(52373,![2,-2,1,0,-4,4,1,-3,-2,-1,3,2,-2]),(1299,![26,10,2,0,7,-10,15,6,-38,-20,-3,19,40]),(1164,![40,17,-6,0,-31,-8,-16,40,35,-32,27,-9,-3])]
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
theorem conclusion : AffineWireTree.Solves t2608 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2608

namespace W113Vega13.C04.N2610
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2610
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2610.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xfa17a0f,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13b0224020306012c02]⟩,⟨2,0x2688734,0x1000102111100,[.raw 2 0x1fdf55f 14 0x13d013901350134012d0a012c02]⟩,⟨2,0x96c3038,0x2010110101100,[.raw 2 0x3dd775f 6 0x13902013d02]⟩,⟨2,0x4cb571b,0x110012000111,[.raw 2 0x35f7fd5 10 0x13302013d0139013406]⟩,⟨2,0x5b9809,0x110012001111,[.raw 2 0x35f7f55 12 0x133020304013d0139013806]⟩,⟨2,0x7a008e,0x1110012000111,[.raw 2 0x15f7fd5 10 0x13d0139013306013402]⟩,⟨2,0x2be42e4,0x1110012001111,[.raw 2 0x15f7f55 12 0x13d01390133020308013802]⟩,⟨2,0xc01aa4,0x1110210001111,[.raw 2 0x15f7f55 8 0x137022404013802]⟩,⟨2,0x1a8e2bb,0x1112010001111,[.raw 2 0x15f7f55 6 0x13702013802]⟩,⟨2,0x7a961d3,0x2101001010011,[.raw 2 0x377ddf5 6 0x13d02013902]⟩,⟨2,0x6b08eed,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13102012e012d012c020a08]⟩,⟨2,0x59e4c6,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13802013d01390133020308]⟩,⟨2,0x489ed57,0x1101210000,[.raw 2 0x3f5ddff 10 0x1380201370224022306]⟩,⟨2,0x21ea5b4,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x13d01390138060133020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2610.length) := [(0xe2b34,0,0),(0x1c58f7,0,1),(0x1c5a9f,0,2),(0x1c5619,0,3),(0x1c5722,0,4),(0x1c5256,0,5),(0x1c5339,0,6),(0x1c5868,0,7),(0x1c5953,0,8),(0x1c522a,0,9),(0x1c5a11,0,10),(0x1c57e5,0,11),(0x1c5425,0,12),(0x42e0f825,0,44),(0xe29c6,1,1),(0x1c529c,1,2),(0x1c57f4,1,3),(0x1c573b,1,4),(0x1c5751,1,5),(0x1c569a,1,6),(0x1c582d,1,7),(0x1c5899,1,8),(0x1c55ee,1,9),(0x1c5778,1,10),(0x1c58d2,1,11),(0x1c5792,1,12),(0xe2a9a,2,2),(0x1c57e4,2,3),(0x1c5701,2,4),(0x1c55b5,2,5),(0x1c555e,2,6),(0x1c5889,2,7),(0x1c591e,2,8),(0x1c52bb,2,9),(0x1c5b88,2,10),(0x1c5bf6,2,11),(0x1c56b2,2,12),(0xe2afc,3,3),(0x1c55f1,3,4),(0x1c55f0,3,5),(0x1c562b,3,6),(0x1c563f,3,7),(0x1c561d,3,8),(0x1c5620,3,9),(0x1c5656,3,10),(0x1c562a,3,11),(0x1c5612,3,12),(0x21d35240,3,24),(0x2165d933,3,34),(0xe3c22c62,3,54),(0x29de50fa,3,55),(0xa9b54b49,3,57),(0xe2ac3,4,4),(0x1c57c5,4,5),(0x1c5780,4,6),(0x1c560c,4,7),(0x1c52dc,4,8),(0x1c56bb,4,9),(0x1c5507,4,10),(0x1c5707,4,11),(0x1c589f,4,12),(0x13698eea,4,57),(0xe2ba0,5,5),(0x1c56ea,5,6),(0x1c5554,5,7),(0x1c572e,5,8),(0x1c59d0,5,9),(0x1c53b1,5,10),(0x1c51f5,5,11),(0x1c548a,5,12),(0xe2b29,6,6),(0x1c56af,6,7),(0x1c578d,6,8),(0x1c5905,6,9),(0x1c557c,6,10),(0x1c52ea,6,11),(0x1c559b,6,12),(0xe2ab8,7,7),(0x1c54ca,7,8),(0x1c5433,7,9),(0x1c565f,7,10),(0x1c597f,7,11),(0x1c576f,7,12),(0xe2ad5,8,8),(0x1c5574,8,9),(0x1c5511,8,10),(0x1c578d,8,11),(0x1c5413,8,12),(0xe2ecf,9,9),(0x1c5204,9,10),(0x1c5006,9,11),(0x1c5746,9,12),(0xe2d0d,10,10),(0x1c5aee,10,11),(0x1c5714,10,12),(0xe2cea,11,11),(0x1c5524,11,12),(0x346669e,11,43),(0xe2df6,12,12),(0x29b5606f,12,50),(0x2b14f820,13,45),(0x20185cac,13,60),(0x170eb0,14,43),(0xa156f4e,15,45),(0xcdce90c,15,60),(0x9028002,18,34),(0x13642016,18,35),(0x217f942,18,43),(0xa347bc8,18,44),(0x495efaf,18,45),(0x5a576e8,18,48),(0x5e6acd5,22,48),(0x1e266725,22,50),(0xc05cc60,24,34),(0x434d80ba,24,35),(0xba7abf,24,43),(0x1e106a20,24,45),(0x5e0d770,24,47),(0x267e02,27,43),(0x1715a6cf,27,60),(0x554e487,28,36),(0x173e1ec8,28,48),(0xb1a37a8,29,46),(0xfe62231,29,57),(0x20ded96,29,60),(0xeed3f75,31,34),(0xb236c5,31,43),(0x6fe5317,31,60),(0x29047d25,32,36),(0x2954358a,33,57),(0x346950,33,60),(0x69fdbb27,34,45),(0x1692b9d3,34,46),(0xf73ffc7,34,53),(0x2639cfdf,34,57),(0x7c757eff,35,55),(0x7aa92267,35,61),(0x78df11c,36,43),(0x137d67c3a,36,45),(0x7cafd43e,36,50),(0x4acacfb0,36,52),(0xba840e,36,57),(0x8e7731be,36,59),(0x7a90b43,36,60),(0x1d05305,41,45),(0x1ba72c,43,43),(0x46da56,43,50),(0x1c84659,43,55),(0x825249,43,61),(0xc0093b2,44,61),(0x87fdf231,45,54),(0x393139a,45,57),(0x2dd80792,45,60),(0xcff1900,46,54),(0x47fb298a,47,50),(0x164e63a3,47,57),(0x4bdbd5a,48,61),(0x114c842b,50,57),(0x68e1fad,55,60),(0x1764024d,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x4f128,![21,-10,18,0,-1,0,3,-6,-15,-28,14,40,-9]),(0x21cf2a,![17,-1,10,0,-32,8,-16,40,-3,-8,21,-18,17]),(0xffe3e,![9,-13,8,0,-10,2,-1,-21,25,17,26,-14,-40]),(0x1a3b4,![38,-1,10,0,-26,15,12,-16,-16,-20,-2,40,-7]),(0x218079,![6,-8,17,0,-7,-18,-14,11,2,-9,40,4,25]),(0x93358,![4,-7,1,0,-23,19,10,-18,19,11,-8,-8,-40]),(0x160f6d,![15,10,17,0,-3,2,25,-14,-40,1,-33,6,3]),(0x1709c4,![32,17,27,0,-19,-13,-12,6,9,-40,15,33,-16])]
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
theorem conclusion : AffineWireTree.Solves t2610 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2610

namespace W113Vega13.C04.N2611
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2611
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2611.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2e1a5,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13b0224020306012c02]⟩,⟨2,0x4a6d4,0x10110201100,[.raw 2 0x3dd7f5f 27 0x13d02072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,82420,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013402]⟩,⟨2,99189,0x1000120110100,[.raw 2 0x1fdf5df 10 0x13b022404012c020304]⟩,⟨2,41638,0x1110210001111,[.raw 2 0x15f7f55 8 0x137022404013802]⟩,⟨2,26731,0x1102111000,[.raw 2 0x3f5f57f 8 0x134020133020c04]⟩,⟨2,5292,0x1101210000,[.raw 2 0x3f5ddff 10 0x1380201370224022306]⟩,⟨2,10262,0x1110010201110,[.raw 2 0x15f7f57 16 0x1350222020c0203080138012d012c06]⟩,⟨2,14903,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13102012e012d012c020a08]⟩,⟨2,0x205f8,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x138020c040133020304]⟩,⟨2,70791,0x1211010001111,[.raw 2 0x1d77f55 6 0x13702013002]⟩,⟨2,22485,0x111021000011,[.raw 2 0x357dff5 10 0x12c02013b0224020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2611.length) := [(4641,0,0),(9543,0,1),(10129,0,2),(9950,0,3),(9542,0,4),(9805,0,5),(10299,0,6),(8943,0,7),(10481,0,8),(11073,0,9),(9967,0,10),(9255,0,11),(9768,0,12),(4890,1,1),(9960,1,2),(9925,1,3),(10269,1,4),(9680,1,5),(9837,1,6),(9920,1,7),(10137,1,8),(9820,1,9),(10494,1,10),(9702,1,11),(9797,1,12),(4833,2,2),(9968,2,3),(9581,2,4),(10402,2,5),(10088,2,6),(9768,2,7),(9827,2,8),(10541,2,9),(9240,2,10),(9768,2,11),(10009,2,12),(4987,3,3),(9944,3,4),(9940,3,5),(9924,3,6),(9899,3,7),(9950,3,8),(9930,3,9),(9933,3,10),(9931,3,11),(9934,3,12),(0x5e133,3,13),(14147,3,37),(0x295d2f,3,47),(0x118fea,3,54),(5527,4,4),(9639,4,5),(9494,4,6),(10333,4,7),(9990,4,8),(9701,4,9),(10227,4,10),(9511,4,11),(9828,4,12),(4847,5,5),(10041,5,6),(9682,5,7),(10169,5,8),(9746,5,9),(10372,5,10),(10136,5,11),(9965,5,12),(5056,6,6),(10000,6,7),(9787,6,8),(9725,6,9),(9821,6,10),(10370,6,11),(10116,6,12),(4552,7,7),(10493,7,8),(11181,7,9),(9958,7,10),(8744,7,11),(9621,7,12),(4779,8,8),(9380,8,9),(9693,8,10),(10399,8,11),(9987,8,12),(3727,9,9),(10832,9,10),(11877,9,11),(10366,9,12),(4465,10,10),(9320,10,11),(9811,10,12),(4361,11,11),(9607,11,12),(0x37247,11,36),(73277,11,43),(4860,12,12),(0x7dc5e,12,13),(4625,12,43),(0x65c53,12,45),(0x28d9eb,12,46),(0x458bc5,12,58),(0x1515bc,12,59),(46488,13,45),(19931,14,43),(0x4434a,14,60),(0x37861,15,45),(96899,15,60),(14189,16,43),(2783,17,43),(0x30030,18,18),(0x47b2f,18,34),(38339,18,35),(37709,18,43),(0x1ebe9,18,48),(0x1b1cb,18,60),(12641,19,43),(0x2f091,22,55),(14276,22,60),(0x5bd29,24,34),(0xf39ed,24,35),(24828,24,43),(0x822aa,24,45),(0x484fb,24,47),(37850,26,60),(0x23048,29,34),(0x22f93,29,36),(11841,29,43),(0x669a7,29,45),(0x3a8c7,29,46),(0x7e059,29,48),(90592,29,49),(49442,29,50),(0x69fb0,29,61),(0x1c7c4,32,61),(0x35682,33,61),(0xf13e6,34,44),(0x14ebbe,34,48),(0x12caa5,34,54),(0x6a763,34,56),(0xa82eb,34,59),(0x506275,35,36),(0x204a93,35,50),(0x105f4c,35,55),(0x1b170,35,60),(0x25809,36,43),(0xdde91,36,45),(0x2e1b12,36,47),(0x8fe4c,36,54),(0x135cad,36,55),(0x620b5,36,59),(20308,38,60),(59991,41,45),(1071,43,43),(0x4adf7,44,55),(0x4c119,45,48),(0x7e1f3,46,46),(0x27de8,46,47),(0x9264c,47,50),(0x97189,48,52),(91542,53,61),(0x24dc7,55,60),(0x60f41,58,60),(0xc41a3,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(25541,![2,-2,2,0,-4,1,2,-1,0,0,-1,2,0]),(634,![19,-18,18,0,-40,11,16,-9,-5,-2,-5,19,-2]),(1844,![18,18,-19,0,0,21,-1,12,-20,13,-40,-4,0]),(584,![16,11,0,0,8,-4,-10,26,-10,-40,8,30,15]),(413,![31,-17,22,0,-27,7,7,16,-16,-40,11,36,-6]),(602,![9,10,-8,0,3,2,23,11,-31,2,-40,-1,30])]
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
theorem conclusion : AffineWireTree.Solves t2611 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2611

namespace W113Vega13.C04.N2612
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2612
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2612.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x4d3ec,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0x2855b,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013402]⟩,⟨2,0x1a74d,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02012f02]⟩,⟨2,62921,0x111012000011,[.raw 2 0x3577ff5 12 0x12c0201350134012d020c08]⟩,⟨2,51847,0x1112010001111,[.raw 2 0x15f7f55 6 0x13702013802]⟩,⟨2,86188,0x1001010100120,[.raw 2 0x1f777df 8 0x13102013b020404]⟩,⟨2,71979,0x1010110201100,[.raw 2 0x1dd7f5f 25 0x139022d302d2c022b50230e1d041c121a02131012020d5a15]⟩,⟨2,0x1d525,0x110101011021,[.raw 2 0x35ddd7d 8 0x13b020404013102]⟩,⟨2,6573,0x110201001011,[.raw 2 0x35fdf75 21 0x13b02193a19391930012b012a0a1d1e180a0d4b11]⟩,⟨2,10419,0x101001210011,[.raw 2 0x377ddf5 25 0x2d302d2c022b50230e1d041c121a02131012020d5a15013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2612.length) := [(10356,0,0),(21673,0,1),(21081,0,2),(21634,0,3),(21985,0,4),(20944,0,5),(21424,0,6),(21104,0,7),(21226,0,8),(21207,0,9),(21292,0,10),(21392,0,11),(21667,0,12),(0x29aba,0,43),(10613,1,1),(21308,1,2),(21265,1,3),(21396,1,4),(21295,1,5),(21003,1,6),(21671,1,7),(21645,1,8),(21176,1,9),(21531,1,10),(21167,1,11),(20790,1,12),(10569,2,2),(21349,2,3),(21342,2,4),(21456,2,5),(21649,2,6),(20799,2,7),(21100,2,8),(21516,2,9),(21091,2,10),(21113,2,11),(21776,2,12),(10318,3,3),(20697,3,4),(21676,3,5),(21523,3,6),(21060,3,7),(21261,3,8),(21786,3,9),(21253,3,10),(20609,3,11),(0x363b1d,3,12),(0x3c461,3,15),(0x51593,3,24),(0x3a568,3,29),(0x3dadc5,3,34),(0x5ccbe,3,45),(0x14ceed,3,59),(10661,4,4),(21230,4,5),(20679,4,6),(22081,4,7),(22008,4,8),(21284,4,9),(21881,4,10),(20499,4,11),(20386,4,12),(10663,5,5),(21612,5,6),(21007,5,7),(20894,5,8),(21284,5,9),(20992,5,10),(21912,5,11),(21765,5,12),(10824,6,6),(21080,6,7),(20874,6,8),(21345,6,9),(20938,6,10),(22112,6,11),(21553,6,12),(10744,7,7),(21739,7,8),(21407,7,9),(21708,7,10),(20412,7,11),(21265,7,12),(10889,8,8),(21122,8,9),(21732,8,10),(20870,8,11),(20931,8,12),(10529,9,9),(21169,9,10),(22129,9,11),(21344,9,12),(10846,10,10),(20946,10,11),(20971,10,12),(0x14772a,10,57),(0xe1335,10,59),(10310,11,11),(22209,11,12),(0x34b0e,11,13),(0x2242a,11,43),(0x173b7e,11,47),(10655,12,12),(0x6feab9,12,35),(22502,12,43),(0x65e724,12,45),(0x2c4b87,12,53),(0xe5319,12,58),(55440,13,24),(0x10c6f5,13,45),(20115,13,55),(31219,14,43),(81686,18,48),(63055,22,57),(0x1e924,24,29),(0xcc8a9,24,35),(0x674f3,24,45),(0x8e8e5,24,47),(0x4b348,24,52),(0x8ef9c,24,59),(2184,25,29),(0x20def,25,45),(0x666ab,28,59),(0x4eb22,29,46),(0x2e7ef,29,50),(0x6b162,29,59),(75224,32,34),(0x73f4c,32,59),(0x59346,33,59),(0x190ca0,34,35),(35269,34,38),(0x2d069c,34,45),(0xc4842,34,52),(0x6511d,34,53),(13899,35,43),(0x152cf6,35,48),(11096,36,47),(0x40658,36,58),(17899,43,45),(54787,43,46),(39763,43,48),(65483,43,49),(8804,43,51),(58227,43,57),(33130,43,59),(0x70412,44,57),(0x1daaff,45,46),(0x2dd0e6,45,47),(0x9fb82,45,49),(10900,45,52),(0xdf2c6,46,47),(0x50c9e,47,48),(48201,47,49),(0x910d3,47,50),(0x1d69ee,47,53),(0x309a2,47,59),(0x6a299,48,48),(0x3ffbc,48,54),(0x4be23,48,56),(0x3ebd3,50,50),(0x669ed,50,56),(0x809bd,53,55),(0xa4890,53,57),(0x413f9,55,57),(0x27fe8,56,56),(0x4cadc,57,57),(0x73b1e,57,58),(0x7ff76,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(756,![4,16,-15,-8,40,-22,-31,32,34,-11,29,-34,-32]),(1384,![40,-21,22,-11,-38,16,-14,25,8,-4,4,14,-35]),(1066,![10,0,-9,-29,-14,12,8,-11,3,21,2,-40,8])]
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
theorem conclusion : AffineWireTree.Solves t2612 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2612

namespace W113Vega13.C04.N2613
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2613
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2613.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x5b9d2,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,74743,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013402]⟩,⟨2,0x281b4,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02012f02]⟩,⟨2,50937,0x111012000011,[.raw 2 0x3577ff5 12 0x12c0201350134012d020c08]⟩,⟨2,40131,0x1112010001111,[.raw 2 0x15f7f55 6 0x13702013802]⟩,⟨2,83842,0x1110012001111,[.raw 2 0x15f7f55 10 0x133020c020306013802]⟩,⟨2,0x1a49c,0x110101011021,[.raw 2 0x35ddd7d 12 0x13a012d012c020408013102]⟩,⟨2,3743,0x1211010001111,[.raw 2 0x1d77f55 6 0x13702013002]⟩,⟨2,18472,0x1001210110100,[.raw 2 0x1f775df 25 0x53905320530052d021d0418020e020d0a11013a012d012c06]⟩,⟨2,80930,0x1001010100120,[.raw 2 0x1f777df 12 0x13102013a012d012c020408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2613.length) := [(29371,0,0),(58144,0,1),(58147,0,2),(58670,0,3),(58419,0,4),(58712,0,5),(58825,0,6),(58427,0,7),(58538,0,8),(58770,0,9),(58536,0,10),(58733,0,11),(58745,0,12),(0xf822e,0,29),(28884,1,1),(58489,1,2),(58790,1,3),(58505,1,4),(58864,1,5),(58853,1,6),(58557,1,7),(58502,1,8),(58914,1,9),(58566,1,10),(58839,1,11),(58961,1,12),(29331,2,2),(58616,2,3),(58847,2,4),(58564,2,5),(58218,2,6),(58926,2,7),(58758,2,8),(58517,2,9),(58863,2,10),(58265,2,11),(58356,2,12),(29220,3,3),(58621,3,4),(58377,3,5),(58360,3,6),(58694,3,7),(58604,3,8),(58305,3,9),(58592,3,10),(58450,3,11),(0x86502,3,12),(0xea65b,3,24),(0x90bf0,3,29),(0x3549cb,3,34),(0x2a16b,3,57),(28968,4,4),(58731,4,5),(58996,4,6),(57865,4,7),(58037,4,8),(58850,4,9),(58071,4,10),(58925,4,11),(58985,4,12),(0x4cb4c,4,58),(29145,5,5),(58330,5,6),(58735,5,7),(58688,5,8),(58248,5,9),(58593,5,10),(58425,5,11),(58305,5,12),(29067,6,6),(58957,6,7),(58859,6,8),(58198,6,9),(58878,6,10),(58193,6,11),(58095,6,12),(28935,7,7),(58074,7,8),(58909,7,9),(58097,7,10),(58767,7,11),(58924,7,12),(29128,8,8),(58767,8,9),(58208,8,10),(58712,8,11),(58790,8,12),(29099,9,9),(58694,9,10),(58278,9,11),(58211,9,12),(29081,10,10),(58821,10,11),(58815,10,12),(0x5aba6,10,58),(29162,11,11),(58183,11,12),(4508,11,43),(29072,12,12),(0xb1d158,12,35),(0x388fa,12,43),(0x42704,12,46),(0xb8732,12,47),(98124,13,13),(0x6192c,13,24),(0xe65bc,13,45),(0x58721,13,47),(12957,13,54),(34556,13,56),(0xa2142,13,58),(9964,14,43),(0x35001,14,53),(0x10d9a4,15,45),(12760,15,58),(0x37736,16,45),(0x3e9af,17,45),(15163,18,43),(0x68c73,19,45),(0x3b1e9,20,45),(0x26837,22,24),(0x3886e,22,45),(0x5c710,23,47),(53718,24,25),(429,24,43),(0x6be67,24,47),(93686,24,57),(0xe2d17,24,58),(0x18ea0,25,47),(0x40a05,26,45),(0x54e35,29,44),(0xdd7b2,29,50),(0x351f0,29,51),(0x8c5d6,29,58),(0x90c4d,32,34),(0x55448,32,45),(0xb8497,32,58),(0x2d1b3,33,57),(0x7a5f0,33,58),(0xdc1bd,34,52),(0x1442a9,34,53),(0x19da1,35,43),(0x77f3c,35,45),(0x6888b,35,48),(0x1a586,35,54),(0xef8bf,36,47),(679,38,43),(62303,43,45),(27883,43,48),(55645,43,53),(15241,43,57),(16909,43,58),(0xe2632,45,47),(0x18c46a,47,48),(97305,47,56),(0x2b86c,47,58),(27467,48,48),(0x15fbe4,48,56),(0x116aa1,50,50),(0x1e18a4,50,57),(0x750f2,51,57),(0x12df52,53,55),(0xb186b,53,57),(0x3322d,53,58),(0xa77e6,55,57),(0xa0405,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(12341,![1,2,-2,-1,4,-2,-3,4,3,-3,3,-3,-3]),(426,![12,18,-19,-12,40,-16,-34,39,27,-26,28,-25,-32]),(75914,![1,-1,1,1,0,1,-1,0,0,1,0,3,-4]),(1020,![28,-13,11,1,-40,-8,16,12,26,17,5,-31,-14]),(62,![12,0,40,-21,-2,-39,10,28,6,-33,-26,30,14]),(0x44fa6,![1,1,-1,-2,2,-1,0,-1,1,2,-4,-1,-1])]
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
theorem conclusion : AffineWireTree.Solves t2613 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2613

namespace W113Vega13.C04.N2615
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2615
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2615.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1958d,0x111012000011,[.raw 2 0x3577ff5 27 0x12c0228371935192f142d012b0a1702120811080e280c50034117]⟩,⟨2,74900,0x1001102111000,[.raw 2 0x1f5f57f 8 0x134020c04013302]⟩,⟨2,62742,0x101001020011,[.raw 2 0x377dff5 19 0x138020537052f021f02180216020f020d0a0f]⟩,⟨2,0x1c83b,0x101001010021,[.raw 2 0x377ddfd 29 0x1380219371435192f012b5024021f0a171216121414100a0d28037319]⟩,⟨2,91312,0x1000102111100,[.raw 2 0x1fdf55f 27 0x28371935192f142d012b0a1702120811080e280c50034117012c02]⟩,⟨2,73313,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,43181,0x1102111000,[.raw 2 0x3f5f57f 8 0x134020133020c04]⟩,⟨2,9053,0x1010110121100,[.raw 2 0x1dd775f 19 0x537052f021f02180216020f020d0a0f013802]⟩,⟨2,0x1e0c2,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013402]⟩,⟨2,31096,0x110101010021,[.raw 2 0x35dddfd 12 0x1380224020a060131020304]⟩,⟨2,26611,0x110101011021,[.raw 2 0x35ddd7d 12 0x1380224020a020308013102]⟩,⟨2,2298,0x1110012001111,[.raw 2 0x15f7f55 14 0x133020c02030601370136013206]⟩,⟨2,23675,0x1010110101120,[.raw 2 0x1dd775f 29 0x19371435192f012b5024021f0a171216121414100a0d28037319013802]⟩,⟨2,14642,0x1001010101120,[.raw 2 0x1f7775f 12 0x13102030401380224020a06]⟩,⟨2,52369,0x1101001010021,[.raw 2 0x177ddfd 14 0x138020c0401320224020a020308]⟩,⟨2,9340,0x1001100111201,[.raw 2 0x1f5f57d 10 0x1360132012d06013502]⟩,⟨2,0x1da89,0x1011010201110,[.raw 2 0x1d77f57 14 0x131020a0203060130012d012c06]⟩,⟨2,20297,0x1112101011001,[.raw 2 0x15ddd7d 6 0x13602013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2615.length) := [(6895,0,0),(12499,0,1),(12438,0,2),(11822,0,3),(11927,0,4),(12399,0,5),(11944,0,6),(13928,0,7),(12417,0,8),(12683,0,9),(12533,0,10),(11717,0,11),(12451,0,12),(5566,1,1),(11643,1,2),(12947,1,3),(13827,1,4),(12310,1,5),(12384,1,6),(12727,1,7),(12486,1,8),(12649,1,9),(12516,1,10),(12727,1,11),(12848,1,12),(6144,2,2),(12736,2,3),(12787,2,4),(12774,2,5),(12521,2,6),(12598,2,7),(12398,2,8),(12608,2,9),(12425,2,10),(11777,2,11),(12210,2,12),(6277,3,3),(12204,3,4),(12439,3,5),(12673,3,6),(11682,3,7),(12394,3,8),(12261,3,9),(12391,3,10),(12860,3,11),(0x50eb4,3,12),(55192,3,16),(0x61fae0,3,34),(77727,3,39),(0x4c8021,3,54),(7055,4,4),(10698,4,5),(11639,4,6),(12099,4,7),(12897,4,8),(12338,4,9),(12415,4,10),(12519,4,11),(11773,4,12),(6835,5,5),(13096,5,6),(12150,5,7),(12026,5,8),(12237,5,9),(12332,5,10),(12607,5,11),(12865,5,12),(6518,6,6),(11703,6,7),(12280,6,8),(12284,6,9),(12406,6,10),(12967,6,11),(12663,6,12),(7051,7,7),(12502,7,8),(12698,7,9),(12581,7,10),(11397,7,11),(12218,7,12),(6477,8,8),(12224,8,9),(12797,8,10),(12765,8,11),(12002,8,12),(6131,9,9),(12360,9,10),(13093,9,11),(12954,9,12),(0x2140e,9,55),(6359,10,10),(12375,10,11),(12008,10,12),(5825,11,11),(0xad2c2,11,12),(0x2baab,11,36),(0x2b3e12,11,45),(0x58587,11,47),(6563,12,12),(0x10095c,12,14),(0x12520b,12,22),(0x18dbf5,12,24),(0x5a766,12,50),(0x32f0c8,12,56),(49006,13,14),(0x58252,13,45),(13814,14,29),(0x77058,14,36),(65144,15,45),(0x3a8dc,15,54),(0x34377,16,45),(0x1d8cc,17,45),(4397,18,22),(0x6f1bd,18,34),(89265,18,45),(0x34316,18,47),(0xc6074,18,55),(0x2cfa5,20,34),(60690,22,22),(0x2ce53,22,24),(0x32289,22,36),(0x423a7,22,45),(0x3ad29,24,34),(0xfd612,24,44),(0x71de5,24,45),(0xbfd2e,24,55),(0x2531b,24,56),(62639,26,45),(774,27,29),(0x370db,28,36),(0xec209,29,44),(0x19bb1,29,50),(41308,29,55),(0x9115c,31,36),(0x3ab58,32,36),(843,32,43),(0x28fed,34,36),(32387,34,39),(0x28c51,34,45),(18005,34,54),(0x2448dd,34,55),(0xb1c43,36,47),(502,38,43),(2159,39,43),(528,39,47),(1303,42,43),(30293,43,45),(23944,43,47),(3796,43,48),(39855,43,55),(0x13c744,44,44),(0x10df6e,45,54),(0x102626,45,56),(0x27738,53,54),(0x1b7d02,54,55),(96806,54,56),(23948,55,56),(0xef455,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(434,![27,6,-4,-15,40,-38,-30,37,15,3,8,-12,-14]),(1727,![4,16,-13,2,10,-9,-5,-2,-23,21,-21,1,40]),(2074,![5,-6,15,-4,1,-5,-6,9,-6,-21,3,40,13]),(734,![33,-3,13,-15,-40,20,-5,34,-14,1,-3,-20,8])]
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
theorem conclusion : AffineWireTree.Solves t2615 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2615

namespace W113Vega13.C04.N2620
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2620
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2620.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x22fe9,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013c02]⟩,⟨2,0x54edc,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13c02012c02]⟩,⟨2,0x1e3b6,0x1102111000,[.raw 2 0x3f5f57f 8 0x134020133020c04]⟩,⟨2,0x1a517,0x1101002011011,[.raw 2 0x177fd75 23 0x13b020a380f3705350533021c021b02180216020e0f13]⟩,⟨2,0x27115,0x1001010200110,[.raw 2 0x1f77fd7 10 0x13102012e020a020006]⟩,⟨2,74610,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013402]⟩,⟨2,1725,0x10112100100,[.raw 2 0x3dd77df 23 0xa380f3705350533021c021b02180216020e0f13013b02]⟩,⟨2,37951,0x10110100120,[.raw 2 0x3dd77df 32 0x29338019637019632062b012901fa223c1f3c1d0a160a0f320d02ac17013b02]⟩,⟨2,2857,0x101001210011,[.raw 2 0x377ddf5 25 0x2d302d2c022b50230e1d041c121a02131012020d5a15013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2620.length) := [(7964,0,0),(16415,0,1),(15656,0,2),(16180,0,3),(16561,0,4),(16518,0,5),(16171,0,6),(16108,0,7),(15799,0,8),(16461,0,9),(16228,0,10),(15835,0,11),(16765,0,12),(7722,1,1),(14985,1,2),(17065,1,3),(17042,1,4),(16652,1,5),(15757,1,6),(17215,1,7),(17399,1,8),(16855,1,9),(15999,1,10),(15670,1,11),(15430,1,12),(7553,2,2),(16938,2,3),(16172,2,4),(17895,2,5),(16491,2,6),(15082,2,7),(16232,2,8),(17541,2,9),(16030,2,10),(16240,2,11),(16007,2,12),(7801,3,3),(16014,3,4),(15675,3,5),(16363,3,6),(16040,3,7),(15513,3,8),(15650,3,9),(16418,3,10),(16334,3,11),(16855,3,12),(0x4361d0,3,34),(0x40a44,3,48),(0x2702c2,3,54),(0x7c9e4,3,60),(8439,4,4),(15316,4,5),(15761,4,6),(17482,4,7),(16445,4,8),(15704,4,9),(16257,4,10),(15699,4,11),(16333,4,12),(0x12ec78,4,56),(0x106562,4,58),(7695,5,5),(16612,5,6),(15871,5,7),(15958,5,8),(15346,5,9),(16475,5,10),(17091,5,11),(16223,5,12),(8233,6,6),(15675,6,7),(16308,6,8),(16389,6,9),(16220,6,10),(16603,6,11),(16015,6,12),(8651,7,7),(15840,7,8),(16181,7,9),(16210,7,10),(15096,7,11),(17117,7,12),(7410,8,8),(15929,8,9),(16409,8,10),(15891,8,11),(17631,8,12),(7652,9,9),(16459,9,10),(16751,9,11),(16466,9,12),(92525,9,55),(8073,10,10),(16205,10,11),(16063,10,12),(0x1c840,10,56),(8283,11,11),(16325,11,12),(0x22b61e,11,34),(0x14c81a,11,45),(0x12722b,11,55),(7485,12,12),(0x1aa0e2,12,24),(0x4c636b,12,45),(0x1209f2,12,47),(0x97d56,12,57),(13388,13,24),(0x22e6d,13,57),(60727,14,34),(0x3148d,15,34),(34338,18,43),(0x322ab,18,47),(0x60107,22,24),(0x33dcf,22,44),(0x74a8f,22,50),(0x2d4d0,22,57),(47159,22,59),(0x11c45b,24,34),(13951,24,36),(0x12f1d4,24,44),(0x12b27e,24,55),(0x1f16a,24,59),(0x257bf,28,34),(0x38277,28,36),(0xb71d1,28,55),(0x705fe,28,56),(77508,28,58),(0x1345ee,29,44),(0x4cd4d,29,50),(65459,31,34),(0x4c5d8,32,34),(16090,34,38),(0x290587,34,45),(0x937ff,34,54),(0x1d3a4,34,59),(0x3a8d3,34,60),(0x9f07c,35,45),(70990,35,56),(0x713d7,35,57),(37705,35,58),(42062,36,43),(0x2ddf23,36,47),(0x30249c,36,50),(0x64ebe,36,57),(46029,43,49),(40256,43,50),(8977,43,55),(84913,43,56),(33469,43,58),(13417,43,60),(0x15d21c,44,44),(0x971e7,44,56),(0x1152ef,44,57),(90305,44,58),(0xf30d5,45,54),(0xe8440,45,55),(0xaf6d1,45,58),(46205,47,59),(0x7ea43,50,55),(0x2058f,50,58),(0xbf679,51,56),(0x441a1,51,57),(0xa0979,51,58),(0x281c5,53,56),(35988,53,57),(0x9c7f7,55,57),(0xd9c0d,55,58),(0x7dd3e,55,60),(0x3f9c9,56,57),(0x60165,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(921,![6,20,-22,-1,30,-18,-17,40,6,-6,-1,-25,7]),(1587,![24,-13,29,8,-12,-23,-3,26,40,-16,-1,17,-39]),(1363,![2,38,40,-28,-11,-34,4,-3,-27,-34,9,8,24])]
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
theorem conclusion : AffineWireTree.Solves t2620 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2620

namespace W113Vega13.C04.N2621
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2621
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2621.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x9e5e48d5ca075f36,0x11012000011,[.raw 2 0x3d77ff5 31 0x13c02233b23371935192e3c2d01270420041f0419121104100e0f0e0e691b]⟩,⟨2,0x1674253bf11857aa4,0x21011000011,[.raw 2 0x3f75ff5 8 0x13c02012f020b04]⟩,⟨2,0x17b86c0358e91398,0x1100102111100,[.raw 2 0x17df55f 31 0x233b23371935192e3c2d01270420041f0419121104100e0f0e0e691b013c02]⟩,⟨2,0x1d5008a438ad4b99c,0x1120100111100,[.raw 2 0x17df55f 8 0x12f020b04013c02]⟩,⟨2,0xbf977cb42763386e,0x1111012000111,[.raw 2 0x1577fd5 28 0x42a012703261e210a1f1e1a0a160a126a0e1e0d02d4150137020304]⟩,⟨2,0xbc7c7fed214e04fe,0x1101210001,[.raw 2 0x3f5ddfd 33 0xa3c0a390537053205300a28021d021c02180212020e1917013b01380135022208]⟩,⟨2,0x5955b3bd76552166,0x1101211001,[.raw 2 0x3f5dd7d 10 0x1280201350222020c06]⟩,⟨2,0xc43522d1bcdea292,0x1101001011021,[.raw 2 0x177dd7d 32 0x13b027d3c0293380196370196320b2b062901fa223c1f3c1d0a163c0f03a917]⟩,⟨2,0x68b50a9029d0b312,0x1101002011011,[.raw 2 0x177fd75 36 0x13b0201af3c4b3902933801fa370196336432032a07263220141f1e1b0a170a1503db1b]⟩,⟨2,0x549a5ac2f20840fe,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2621.length) := [(0x1af410dd6d774c34c,3,15),(0x20b875d92653532cc,3,29),(0x38a3b4dfaa6643ff4,11,29),(0xb25d48d38c2667820,11,33),(0xae9e4d5809180ba4,12,22),(0x182c615627c8a0f0,12,43),(0x3b4570c4eb6c7a68,13,59),(0x130356f83e655bcc,14,43),(0x117afacd82671d4,14,45),(0x256780556fd1d996a,14,57),(0x137f2f0526fe44494,14,60),(0x1b2e49d337c1703dc,15,15),(0x9126a680d0a5dd748,15,34),(0x32d8a8ef42274bb0,15,43),(0x30efbd45c65ec2a22,15,45),(0x3e273399e78992d1c,16,34),(0xacec785309280cc,16,43),(0x385e48b01ce52a9e,17,57),(0x103223e77d12db0ec,18,24),(0xa298f8ff048aec14,18,28),(0x49724e5e23d562a4,18,43),(0x474346581a8d9bb74,18,55),(0xb2da1c2ac7acbc46,21,57),(0x20057ebbcd962b11a,22,57),(0x34cdaae06e8a173a,22,59),(0x1373c7b712361808,23,24),(0x3ae7141601881c52c,23,34),(0x8055613159936fe0,23,57),(0x2e4fd53ea0825528,24,25),(0x48924474b01608de0,24,36),(0x4cbee1a4f9b65cdf4,24,44),(0x16b041cf811b4046,24,48),(0x3a7421836ee155282,24,49),(0x105cc5575e558556,24,57),(0x236e82f2997b6d328,24,59),(0x4e0456a645b748994,24,60),(0x36310cd53664418dc,25,34),(0x19d39998f8f879e8,25,43),(0x1c9362791dea11e3e,25,54),(0x25ba713d1ba4f096c,25,57),(0xcc317ddacf4cb50,26,34),(0x3973fd891c8d2ba7e,28,55),(0x5195795a266b58b0,29,31),(0x8e8a2e751caa70750,29,36),(0xdd41de5b431b7a78,31,34),(0x108f63d3aa1610bb6,31,54),(0x49ab7c41c4f5088,31,58),(0x32f0be4ef005100ce,32,58),(0x1d98446af0418dff4,34,36),(0x8d30790c6caabd060,34,55),(0x105f9691019bea8c0e,34,59),(0x5cbfc02087c81fb6,35,43),(0x5eafb5d0cc72a90a,36,54),(0x36629ed27e7fec56,38,57),(0x65c8f00876a49e8,43,43),(0x2ad5066188214be9,43,48),(0x3bc3cab37a471e52,43,49),(0x8169d6d89adc7a05,43,55),(0xb488f295860fb616,43,56),(0x54fdf7cc9402b6a,43,57),(0x2bdc8bda7dcff9081,44,60),(0x6104b25662c9a644c,45,54),(0x28ebd42357d142f5b,45,57),(0x8354a4528ef93bbf8,45,58),(0x2700a6196e791ab3e,46,47),(0x3b109212d9988f7de,47,48),(0x5993bc88aab7f0d7c,47,55),(0xc478184a86c2807b7,47,56),(0x72044feacb0a3648,47,57),(0xe9753a499fc3d9f53,47,59),(0x2a68413475353fee1,48,55),(0x3446f738d9a0a7f4c,49,54),(0xaf752b7642a632fcd,50,58),(0x6f79c2d942914638,50,59),(0x72ce383f25e7e8911,51,58),(0x29145a21964d9947a,53,54),(0x151bb7a9035cd6e70,53,58),(0x4f155c5c3cdcd3023,54,55),(0x798296d7ceef1168d,54,59),(0x1018573eee8fe8e1d,56,56),(0x10d0f608f20d0eb656,58,60),(0x7f36259f83c8ae6ac,59,59)]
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
theorem conclusion : AffineWireTree.Solves t2621 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2621

namespace W113Vega13.C04.N2622
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2622
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2622.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xa6f132b,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0x85af984,0x111012000011,[.raw 2 0x3577ff5 27 0x12c0228371435142f142d012b02200a170811080e320c50034117]⟩,⟨2,0x26e6dce,0x111012001011,[.raw 2 0x3577f75 26 0x12c02030402ac3702932d062b052706263c0e320d320c02ac11]⟩,⟨2,0xc136439,0x10110200100,[.raw 2 0x3dd7fdf 36 0x13b0206d22e242b01270a210a200a1e0a1c141a0a1902de1602fc120a1002f20d079d1b]⟩,⟨2,0x2d72f0b,0x10110201100,[.raw 2 0x3dd7f5f 29 0x13b020304072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x4c04dc6,0x1102110000,[.raw 2 0x3f5f5ff 12 0x1370209040133020c020306]⟩,⟨2,0x24d6bbd,0x1102111000,[.raw 2 0x3f5f57f 8 0x134020133020c04]⟩,⟨2,0x26e56d4,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13102012f012e012d022c08]⟩,⟨2,0x5cbfb3b,0x1001010201110,[.raw 2 0x1f77f57 14 0x131020304013701360133022208]⟩,⟨2,0x1cfb62b,0x110101210001,[.raw 2 0x35dddfd 14 0x137013601330222080131020304]⟩,⟨2,0x3360e2b,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013402]⟩,⟨2,0x271c7f1,0x1011010201111,[.raw 2 0x1d77f55 25 0x12a0329012703261e210a1f1e1a0192160a1202d413013002]⟩,⟨2,0x896a17,0x1111010201111,[.raw 2 0x1577f55 17 0x11c011a01160110010e050b050d013702]⟩,⟨2,0x8b4f0,0x1101001211011,[.raw 2 0x177dd75 36 0x6d22e242b01270a210a200a1e0a1c141a0a1902de1602fc120a1002f20d079d1b013b02]⟩,⟨2,0x26055e,0x1112101011001,[.raw 2 0x15ddd7d 6 0x13602013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2622.length) := [(0x7e2f4,0,0),(0xfc4b6,0,1),(0xfc41c,0,2),(0xfc33d,0,3),(0xfc2c1,0,4),(0xfc314,0,5),(0xfc118,0,6),(0xfc5e4,0,7),(0xfc1f1,0,8),(0xfc3e3,0,9),(0xfc336,0,10),(0xfc18f,0,11),(0x185004771,0,12),(0x7e1c9,1,1),(0xfc354,1,2),(0xfc313,1,3),(0xfc271,1,4),(0xfc2b8,1,5),(0xfc48a,1,6),(0xfc17e,1,7),(0xfc3a1,1,8),(0xfc51d,1,9),(0xfc27e,1,10),(0xfc2a9,1,11),(0xfc2bd,1,12),(0x7e1ae,2,2),(0xfc310,2,3),(0xfc3a7,2,4),(0xfc23f,2,5),(0xfc2b0,2,6),(0xfc4a5,2,7),(0xfc344,2,8),(0xfc1e6,2,9),(0xfc4dc,2,10),(0xfc3c0,2,11),(0xfc3a9,2,12),(0x7e1a9,3,3),(0xfc337,3,4),(0xfc37b,3,5),(0xfc36a,3,6),(0xfc37d,3,7),(0xfc34b,3,8),(0xfc387,3,9),(0xfc331,3,10),(0xfc319,3,11),(0xfc359,3,12),(0x125d37ff,3,15),(0x8397affc,3,24),(0x206c183,3,26),(0x200beae,3,30),(0x7e0a9,4,4),(0xfc3e6,4,5),(0xfc5f3,4,6),(0xfbf70,4,7),(0xfc3ad,4,8),(0xfc5ff,4,9),(0xfc1f3,4,10),(0xfc289,4,11),(0xfc321,4,12),(0x7e199,5,5),(0xfc476,5,6),(0xfc1e2,5,7),(0xfc4b2,5,8),(0xfc3c2,5,9),(0xfc26a,5,10),(0xfc33e,5,11),(0xfc13d,5,12),(0x7dfe1,6,6),(0xfc738,6,7),(0xfc109,6,8),(0xfbfcd,6,9),(0xfc378,6,10),(0xfc559,6,11),(0xfc4f5,6,12),(0x7e068,7,7),(0xfc4bd,7,8),(0xfc7c5,7,9),(0xfc3a2,7,10),(0xfbf3c,7,11),(0xfc379,7,12),(0x7e131,8,8),(0xfc13d,8,9),(0xfc439,8,10),(0xfc577,8,11),(0xfc434,8,12),(0x7e0f7,9,9),(0xfc28b,9,10),(0xfc441,9,11),(0xfc460,9,12),(0x36c6826f,9,55),(0x7e2db,10,10),(0xfc28b,10,11),(0xfc369,10,12),(0x7e1dd,11,11),(0x5b028517,11,12),(0x8bcc85b4,11,45),(0x1e4e7b1,11,55),(0x7e168,12,12),(0x27fd9989,12,13),(0x838adefc,12,24),(0x6099d3d3,12,35),(0x6d6cb84,12,43),(0x2b4fa5d6,12,45),(0x71e0524d,12,57),(0xfbdaa57,13,24),(0xe32be3,14,43),(0x47dc2e,16,43),(0x80ae1,17,43),(0x1ed81c2,17,45),(0x5e5ca0e,18,18),(0xebfca2,18,29),(0xb7865cf,18,55),(0xe9e5ff,19,43),(0x541997,20,43),(0xa6455d5,22,24),(0x553df461,24,34),(0x199503be,24,35),(0x18d52ee,24,43),(0x31484bf,24,44),(0x43061ba4,24,55),(0x928a31b,24,58),(0x36aa14,25,43),(0x65fce9,26,43),(0x14e2c4e,28,36),(0xbaa35b8,29,36),(0x81e62ed,29,45),(0x319a776,29,46),(0xd077142,29,50),(0x6e72aa0,29,55),(0x8a67bc4,29,59),(0xc40affe,31,34),(0xc16e02,34,53),(0x3dd6ac3f,34,55),(0x28c062db,34,59),(0x13d9870d7,35,36),(0x3553708d,35,45),(0x29955928,35,57),(0xb91d873,36,43),(0x33508416,36,47),(0xf9d52748,36,54),(0xeacdb0,38,45),(0xb63f8,39,43),(0x1e3a66,39,57),(0x1723173,43,45),(0x898be,43,49),(0x1059fadf,45,46),(0x2d4b0c9b,45,47),(0x2db50585,45,48),(0x83a2d5e,48,58),(0xf33441,49,57),(0x345c6d,50,58),(0x1cedc179,52,57),(0x1b89b85,54,55),(0x1825da28,55,58),(0x1e50ba6,57,58),(0xff0515e,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x277bb85,![1,1,-1,0,0,3,-1,-2,-1,2,-4,3,-2]),(0x1ed8570,![3,2,-2,0,0,1,0,1,-2,3,-4,-3,-1]),(0x93be0,![28,16,-18,0,2,9,4,8,-20,32,-40,-26,-5]),(0x299c93,![40,4,7,0,-10,-16,-19,33,8,-2,26,-17,-5]),(0x1b65cf,![27,19,-8,0,7,-4,-7,-3,-11,40,-30,7,14]),(72673,![17,-10,2,0,-10,-23,36,-36,36,22,-5,-25,-40]),(0x39828,![4,12,-9,0,31,-8,-31,40,1,-34,9,10,-11]),(0x4a40c29,![1,3,-3,0,2,1,0,0,-3,2,-4,0,2]),(68248,![7,-5,12,0,-7,-12,3,30,-23,6,10,-27,40])]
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
theorem conclusion : AffineWireTree.Solves t2622 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2622

namespace W113Vega13.C04.N2623
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2623
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2623.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x427c14d8abd0f37c0,0x1000120111100,[.raw 2 0x1fdf55f 17 0x143a012b282408180a170a0f410d012c02]⟩,⟨2,0x27a4092cc6f52922,0x111021000011,[.raw 2 0x357dff5 17 0x12c02143a012b282408180a170a0f410d]⟩,⟨2,0xa89403a87fd5d58,0x1001102111000,[.raw 2 0x1f5f57f 8 0x134020c04013302]⟩,⟨2,0xf76994a4aacf5d48,0x1102111000,[.raw 2 0x3f5f57f 8 0x134020133020c04]⟩,⟨2,0x1e5baef3968e8e534,0x1102110000,[.raw 2 0x3f5f5ff 12 0x1370209040133020c020306]⟩,⟨2,0xb46619e665a3128a,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13102012f012e012d022c08]⟩,⟨2,0x14b8a4624f5759730,0x1001010201110,[.raw 2 0x1f77f57 14 0x1310203040130012f012d022c08]⟩,⟨2,0x10a6e28e31bf6dace,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1350222020c06012802]⟩,⟨2,0x10c3a941a3684428,0x1110010201111,[.raw 2 0x15f7f55 14 0x1330222020c0203080137020904]⟩,⟨2,0x55c946b13ec8782a,0x111012000111,[.raw 2 0x3577fd5 30 0x1963301962c062b01263c1c0a1b0a1a32183c0e02c5130137020c020306]⟩,⟨2,0xb3f3cd0c29633b7c,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1330222020c06013402]⟩,⟨2,0x2405845bd72062978,0x111101020011,[.raw 2 0x355dff5 24 0x329012702261e21661d0a1b141a0a160a12029813013a02]⟩,⟨2,0x12aa792cba6c19348,0x1010110201100,[.raw 2 0x1dd7f5f 25 0x138022d302d2c022b50230e1d041c121a02131012020d5a15]⟩,⟨2,0x4b819296e78f6384,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2623.length) := [(0x544b3e93ca86e7618,3,13),(0x15df27dea3a553075c,3,24),(0x64608a3a5490f8a98,3,26),(0xb2adc7c08c2ef0e6c,3,29),(0x1f3bf716f673205a8,3,33),(0x1a9a5cafc5f2a7f2f0,11,11),(0x1a0dea77d6b44b900,11,15),(0x2241a72bfba854c88,11,32),(0x1c7589d8d71cf24da,11,43),(0x113802d217a118aa0c,12,13),(0xb98f7ce5f338d44cc,12,24),(0x8674bd6bcd7f7c800,12,26),(0x2742f24d22249e8a0,12,29),(0x28c3175f1bf3afee4,12,43),(0x17970b68dcc2a09fbc,12,58),(0x6e79e09c4eed2cb4,13,22),(0x186586c9b4d61a2c,13,43),(0x109d0c9c17dfcbd8e,13,44),(0x153c1b671853c268,14,18),(0x2603ac566c5df6054,14,44),(0x6364d6d2450c87dd0,15,34),(0x352f1b62394cbdef4,15,36),(0x17464118144bff13c,16,29),(0x16db4835873f8c2a,16,43),(0x17a5ca1b38847e0f4,18,18),(0x4ad0bda1179b5fa3c,18,35),(0xf66b1af165f9058,18,43),(0x1a6248e70426e9e9a,18,50),(0x35164481bcd16604,18,52),(0x5ed6b98caf625c0ac,18,55),(0x64c1872462361d622,18,58),(0x98cea6ecbb2b8668,20,29),(0x18a62036327c2b8f0,22,24),(0x18349fbaae7f80d48,22,44),(0x2e5276a844a45fb12,22,49),(0x371634591bd912406,22,50),(0x589075dbed0fe210,24,29),(0x6b6ee4744f65065f8,24,34),(0x4f5df70404c4a55e,24,43),(0x1dca4940f7b86b216,24,45),(0xf7d70832151bbe142,24,55),(0xc15318fe3d043cb78,24,58),(0x50f218423df829b0,29,29),(0xb53c91f1dbc936090,29,34),(0x7cf5a505bc8d41db8,29,36),(0x1770d59ca625d588,29,43),(0x265592bfc2e84a87a,29,47),(0x99a4da6a0e5956afa,29,55),(0x4dcfcadb23ceae1e0,29,58),(0x5eabeba1d3690f620,31,56),(0xd2c75dbfaaaac668,31,57),(0x786f68c40e4ea7e10,32,36),(0x4f5ec7947f8107b60,32,56),(0x296977e0e638dfe58,33,36),(0x1138d2d1b21cce766c,34,34),(0x4b8269ec142f25fd2,34,58),(0xe54b40bd20399104,36,43),(0x5c95f1c1ffa9fb370,36,45),(0xc149ed9798b20bd7a,36,47),(0x748edbaa065abf524,36,54),(0x25ca0ce9d696df7e8,36,57),(0x26328fce4531b4532a,36,58),(0x2af18ec217f41fe,39,43),(0x12625a696f0f9608,39,55),(0x809fcf2f4d05252,43,43),(0xb76da995fd13f1c0,43,44),(0x4f48731f21aa4efc,43,46),(0x2fb76f33717d0c076,44,49),(0x9562a38b5c27a154f,44,58),(0x132f68e6e192f1972,45,45),(0x389f4174eb98c0398,46,54),(0x59c96897b7c674bf2,48,56),(0x33ece894a69f609b2,49,50),(0x10b3b8403c9014fd5,49,58),(0xf5644a93fbf69e0b8,50,55),(0x1db934bbb2e8f4bb6,52,55),(0x44e6b15d9906fc245,56,56),(0x729be3ead87811f7,57,57)]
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
theorem conclusion : AffineWireTree.Solves t2623 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2623

namespace W113Vega13.C04.N2626
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2626
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2626.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,85024,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013a02]⟩,⟨2,0x50b5a,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13a02012c02]⟩,⟨2,80337,0x1102111000,[.raw 2 0x3f5f57f 8 0x134020133020c04]⟩,⟨2,26974,0x110101211001,[.raw 2 0x35ddd7d 23 0x13b0138013701360133012e012d012c02220213013102]⟩,⟨2,0x36330,0x1001010100120,[.raw 2 0x1f777df 8 0x13102013b022404]⟩,⟨2,51638,0x110101011021,[.raw 2 0x35ddd7d 8 0x13b022404013102]⟩,⟨2,87118,0x110012000111,[.raw 2 0x35f7fd5 8 0x133020134020c04]⟩,⟨2,62260,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013402]⟩,⟨2,29813,0x1010110201100,[.raw 2 0x1dd7f5f 25 0x138022d302d2c022b50230e1d041c121a02131012020d5a15]⟩,⟨2,24251,0x101001210011,[.raw 2 0x377ddf5 25 0x2d302d2c022b50230e1d041c121a02131012020d5a15013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2626.length) := [(5853,0,0),(11008,0,1),(11288,0,2),(10895,0,3),(10810,0,4),(10451,0,5),(10969,0,6),(10678,0,7),(10151,0,8),(10801,0,9),(10718,0,10),(12178,0,11),(11973,0,12),(0x2ee59,0,13),(0x2420a7,0,24),(0x431454,0,44),(0x20bcc8,0,57),(5387,1,1),(11140,1,2),(10443,1,3),(10665,1,4),(10692,1,5),(11274,1,6),(10539,1,7),(10907,1,8),(11008,1,9),(10530,1,10),(11076,1,11),(10738,1,12),(5540,2,2),(10786,2,3),(10745,2,4),(10541,2,5),(10617,2,6),(11355,2,7),(10251,2,8),(10684,2,9),(11078,2,10),(11292,2,11),(11688,2,12),(4918,3,3),(11112,3,4),(10450,3,5),(11493,3,6),(10715,3,7),(11446,3,8),(10981,3,9),(10283,3,10),(10411,3,11),(10714,3,12),(0xfd223,3,29),(0x1a057e,3,34),(0xa0e2d,3,54),(0x7f4c1,3,57),(5449,4,4),(10990,4,5),(11400,4,6),(9812,4,7),(11047,4,8),(11218,4,9),(10441,4,10),(11325,4,11),(10271,4,12),(5454,5,5),(10660,5,6),(11410,5,7),(11366,5,8),(10678,5,9),(10949,5,10),(9776,5,11),(10445,5,12),(5287,6,6),(10618,6,7),(10805,6,8),(10907,6,9),(10745,6,10),(11356,6,11),(10525,6,12),(5704,7,7),(10299,7,8),(10544,7,9),(11547,7,10),(10485,7,11),(11755,7,12),(5495,8,8),(11156,8,9),(10912,8,10),(10282,8,11),(10116,8,12),(5486,9,9),(10541,9,10),(10887,9,11),(10221,9,12),(0x1de37e,9,55),(0x8ee71,9,57),(5577,10,10),(10156,10,11),(11348,10,12),(6244,11,11),(12188,11,12),(78299,11,43),(6236,12,12),(0x39c2a,12,14),(0x23a786,12,24),(0x7cc09c,12,35),(0xd5ba3,12,58),(0xd1ae9,12,59),(27709,13,45),(20077,14,43),(0x3b466,16,45),(67006,18,34),(0x2f170,18,35),(5260,18,43),(0x37977,18,45),(0x5c8a9,18,47),(0x89c5a,18,55),(0x5cb45,18,58),(9960,18,59),(89456,20,45),(0x23878,22,24),(0x23a01,22,34),(0x8e633,22,45),(22705,22,50),(11697,22,57),(0x301e3,22,58),(0xf0593,24,34),(0xeac90,24,36),(0xba8fb,24,44),(0xac543,24,55),(0x10ad44,24,57),(0x39961,28,34),(0x24dc6,28,57),(9481,29,29),(0xfdf45,29,36),(0x78954,29,44),(0x227da,29,57),(44164,31,44),(0x21fd7,32,36),(0xbb75e,34,35),(80184,34,38),(0x19b10f,34,50),(0x11e785,34,52),(0x1e43d,34,55),(4658,35,43),(0x2ef38c,36,45),(0x123880,36,47),(0x270fd5,36,53),(0x24fb05,36,59),(23400,41,45),(40871,43,44),(51984,43,46),(45994,43,49),(12393,43,50),(1349,43,51),(28734,43,56),(13327,43,57),(0x1c8a46,44,44),(0x517ca,44,55),(28252,50,50),(0x6ed20,50,55),(0x8d785,50,56),(0x183643,53,56),(0x6e443,54,57),(59833,55,56),(0x607c5,56,56),(0x9038d,57,57),(0x59ef8,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(678,![11,22,-17,3,40,-28,-28,36,10,-12,0,-6,-6]),(903,![14,-18,23,3,-18,-2,-5,15,32,-18,9,29,-40]),(841,![30,2,17,-5,-5,-16,1,8,-20,-7,1,38,40]),(8,![6,-13,5,-40,3,-15,19,5,16,0,-16,-15,5]),(430,![11,11,-9,9,28,-17,18,-40,6,17,-30,30,-22])]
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
theorem conclusion : AffineWireTree.Solves t2626 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2626

namespace W113Vega13.C04.N2627
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2627
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2627.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x13f27f4678a756799cc,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13a02012c02]⟩,⟨2,0x2ce9e2bcb4dfb25380c,0x1000120111100,[.raw 2 0x1fdf55f 27 0x283b2837142d012b081f081a10180217120f100d78036917012c02]⟩,⟨2,0x8ce06c34be09ca9a09c,0x1000120110100,[.raw 2 0x1fdf5df 34 0x3903b02933701963301962d062b0129321d321a78186e0f6e0d05bc17012c020304]⟩,⟨2,0x1b67175f8c84f01232d4,0x1000210101100,[.raw 2 0x1ff775f 29 0x13b0203041936012a042902270226282101941d0a1c0a1b281a03a415]⟩,⟨2,0xf713938de20a2fa774,0x1001010201110,[.raw 2 0x1f77f57 14 0x131020304013701360133022208]⟩,⟨2,0xede1b1a203661efd2f4,0x1001010201111,[.raw 2 0x1f77f55 27 0x193b0539142c012b021f0c1a0c160c121e0337130130012f012c06]⟩,⟨2,0x2489bc12ce009fdbdb8,0x1000100211101,[.raw 2 0x1fdfd5d 35 0x12d0202de394b374b3502933202932c13290b274b2505bc2301962250201e1d07cf19]⟩,⟨2,0x3bc852becc57e04c350,0x111021000011,[.raw 2 0x357dff5 27 0x12c02283b2837142d012b081f081a10180217120f100d78036917]⟩,⟨2,0x6122d2d95830e6db05c,0x1111012000111,[.raw 2 0x1577fd5 28 0x42a012703261e210a1f1e1a0a160a126a0e1e0d02d4150137020304]⟩,⟨2,0x5bc54925ff9aeb3cc56,0x102110100,[.raw 2 0x3fdf5df 29 0x3c370a330f2d012b0820041c021b021a0a180c0e3c15012c020c020306]⟩,⟨2,0x12dadd4e7e9be913eb2,0x102111100,[.raw 2 0x3fdf55f 12 0x1350134012d06012c020c04]⟩,⟨2,0x992d48304c51e010,0x111012000111,[.raw 2 0x3577fd5 30 0x1963301962c062b01263c1c0a1b0a1a32183c0e02c5130137020c020306]⟩,⟨2,0x1c438154271dcf15e34,0x1102110000,[.raw 2 0x3f5f5ff 12 0x1370209040133020c020306]⟩,⟨2,0x4607580f8ccd4e0bd80,0x1101211001,[.raw 2 0x3f5dd7d 10 0x1280201350222020c06]⟩,⟨2,0x44d671a71a86e9ea128,0x111021010011,[.raw 2 0x357ddf5 10 0x12c020404013b020304]⟩,⟨2,0x7fc95b0d33c0b753130,0x111201010011,[.raw 2 0x357ddf5 29 0x1936012a042902270226282101941d0a1c0a1b281a03a415013b020304]⟩,⟨2,0x30aa3a23f247c63a6e0,0x110012000111,[.raw 2 0x35f7fd5 8 0x133020134020c04]⟩,⟨2,0x6decfac84021f57f02e,0x102110000,[.raw 2 0x3fdf5ff 25 0x13702012701260a210a1f0a1a0a160a12220e0a0d78036e15]⟩,⟨2,0x39fe9fcd76c0682bc6a,0x102111000,[.raw 2 0x3fdf57f 28 0x137020304042a012703261e210a1f1e1a0a160a126a0e1e0d02d415]⟩,⟨2,0x6d96b7e2c43c53a648,0x101210000,[.raw 2 0x3fdddff 17 0x13702011c011a01160110010e050b050d]⟩,⟨2,0x2e91f4eac31f2363204,0x100101210000,[.raw 2 0x37dddff 25 0x13002012a0329012703261e210a1f1e1a0192160a1202d413]⟩,⟨2,0x163275d356b326dae8c,0x100101211000,[.raw 2 0x37ddd7f 25 0x12e02053b0532052d0a22041d06160415020f020e020d1915]⟩,⟨2,0x8e91263d47ea1351a4,0x100101211001,[.raw 2 0x37ddd7d 35 0x12e012d012c060a3b0f390a3705350f321931232f05251422061d0a16080e060d3c1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2627.length) := [(0x295c7bb576b64bd9088,3,38),(0xfbb40499d32830e950,12,38),(0x50ed61915fe9bb0ec50,13,13),(0xbd8492dd46feedbd7f0,13,14),(0x14b765c4c97ff4cc9870,13,18),(0x2367a105429688d2c20,14,14),(0x6f93fa012c805defbd8,14,29),(0x1abace4bf522ef32928,14,33),(0x1179bead3343e4bd8c04,14,53),(0x7cd11cac6b8e35b1260,15,15),(0x127e8fe2b933e78e044,15,45),(0x3a733afb911dbe9fcd0,15,47),(0xb6cea23aded73b79668,15,53),(0x3f01c050ec92713ec00,16,24),(0x1d19a1e511a96a6c1c8,16,32),(0x9f69e2a3deef13a7c58,16,47),(0x106cf7a0bf4e2d02044,16,53),(0x3c95f035eb0a8ee8a4,17,43),(0xd5ebb2ba2fe77624510,17,45),(0x1264607806537f1c610,18,28),(0xb1c3f2424c93e92e12,19,43),(0x4013c22427686edfdf8,21,55),(0x19821242c693549f3a0,22,22),(0x95f7fb316ce486c4fd0,22,24),(0x893ecb9876918cded30,22,55),(0x11bbd88b029b47bdae00,22,56),(0x16e47254630089b751c,22,57),(0x510cc854e65632735c0,23,45),(0x76a9be8df6f68102018,24,25),(0x409641addb5bc38d5c,24,43),(0x1aea86e8ee34c8a00644,24,45),(0x893f5f5980b7e8fdfb4,24,55),(0x14bcee1d5b60a5140828,24,59),(0x38bf81bcd52418c5600,26,26),(0x11d367e25bf83bc2434,27,43),(0x68f90c3812f460fa8f8,28,28),(0x28a1d28fc5f1c9fdae28,28,29),(0xa7137e151d2588e600,28,43),(0x11ba80cb0f4f60065e4c,28,48),(0x2a9a1a46c10c88e27c48,28,55),(0xa9e44713541a3ca13e0,28,57),(0x2b21ae1b570622121f2,29,43),(0x4e5ba2e50d6ff095c00,29,44),(0xcda3f1ff054a917b810,29,50),(0x26518844cc47766ae310,29,55),(0x16e47254630089b751c,31,47),(0x8ff2f4e36fd31168cb8,31,51),(0x2bc57769f15317d89acc,32,58),(0x1043247b8e2a1bc9d300,32,59),(0x47535692ff30163c4,38,43),(0x77129c90aa93617a28c,38,55),(0x48c985457b2fb868124,38,57),(0x16b26c2b521d35a334,38,58),(0x391adfd19cef48a7592,38,59),(0xab81ec503d490e549,39,43),(0x659c6e54d0731154834,41,45),(0x69d57ebc6e921890d10,41,50),(0x9a32cf6858642b6f5,42,43),(0x4d446aa807b3f8f64c,42,45),(0x1b91c55616d4b99074,43,43),(0x1a6efc6155139765c61,43,48),(0x823c64c37ef5cfca87,43,50),(0x15933021e1e384402d8,43,52),(0x5184a072daffec6dc62,47,56),(0x44755bfcd6e41a68c80,50,55),(0x4bde18c02efab8fab664,51,56),(0x14ad33db86978c2b180,58,58)]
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
theorem conclusion : AffineWireTree.Solves t2627 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2627

namespace W113Vega13.C04.N2628
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2628
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2628.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,75940,0x1100102111100,[.raw 2 0x17df55f 19 0x1e351e2e372d01270c110a0d0a0c3c0f013a02]⟩,⟨2,0x208a9,0x1120100111100,[.raw 2 0x17df55f 8 0x12f020b04013a02]⟩,⟨2,0x61977,0x11012000011,[.raw 2 0x3d77ff5 19 0x13a021e351e2e372d01270c110a0d0a0c3c0f]⟩,⟨2,0x20f02,0x1001010201110,[.raw 2 0x1f77f57 16 0x1390131012d060130012f012d022c08]⟩,⟨2,33289,0x1101210001,[.raw 2 0x3f5ddfd 33 0x53a0a3705320a2d052c021d021c02180212020e0f1501390135012d0222020c0a]⟩,⟨2,42997,0x1101211001,[.raw 2 0x3f5dd7d 10 0x1280201350222020c06]⟩,⟨2,32089,0x1110010201110,[.raw 2 0x15f7f57 33 0x1390135012d0222020c0a053a0a3705320a2d052c021d021c02180212020e0f15]⟩,⟨2,20669,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1330222020c06013402]⟩,⟨2,14434,0x1110010201111,[.raw 2 0x15f7f55 16 0x1390133012d0222020c0a0137020904]⟩,⟨2,28926,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013402]⟩,⟨2,8649,0x1110012001111,[.raw 2 0x15f7f55 14 0x1390133012d020c080137020904]⟩,⟨2,71017,0x1010110201100,[.raw 2 0x1dd7f5f 25 0x138022d302d2c022b50230e1d041c121a02131012020d5a15]⟩,⟨2,4053,0x1112101011001,[.raw 2 0x15ddd7d 6 0x13602013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2628.length) := [(3059,0,0),(7581,0,1),(8258,0,2),(7821,0,3),(7467,0,4),(9165,0,5),(7767,0,6),(7360,0,7),(7448,0,8),(7565,0,9),(7875,0,10),(8217,0,11),(8108,0,12),(0x4861f,0,29),(0xb18a9,0,57),(3368,1,1),(7529,1,2),(8200,1,3),(7621,1,4),(8316,1,5),(8656,1,6),(7665,1,7),(8068,1,8),(7919,1,9),(8042,1,10),(8350,1,11),(7948,1,12),(3524,2,2),(8204,2,3),(8227,2,4),(7980,2,5),(7792,2,6),(8392,2,7),(8043,2,8),(8024,2,9),(8323,2,10),(7952,2,11),(8025,2,12),(3904,3,3),(7837,3,4),(7854,3,5),(7841,3,6),(7806,3,7),(7795,3,8),(7866,3,9),(7800,3,10),(7829,3,11),(7848,3,12),(0x209c8,3,22),(0x1502b4,3,47),(3751,4,4),(8387,4,5),(8126,4,6),(7469,4,7),(7818,4,8),(7997,4,9),(7597,4,10),(8140,4,11),(7812,4,12),(13009,4,43),(3189,5,5),(8280,5,6),(8164,5,7),(8474,5,8),(7582,5,9),(8153,5,10),(7441,5,11),(7827,5,12),(2977,6,6),(9276,6,7),(7740,6,8),(7724,6,9),(8675,6,10),(7574,6,11),(8287,6,12),(3183,7,7),(7565,7,8),(8212,7,9),(6817,7,10),(8246,7,11),(7512,7,12),(0x82bb2,7,34),(3803,8,8),(8107,8,9),(7466,8,10),(8017,8,11),(7807,8,12),(3476,9,9),(8875,9,10),(7570,9,11),(8118,9,12),(3206,10,10),(8256,10,11),(7628,10,12),(3792,11,11),(7849,11,12),(30438,11,29),(0x63d6a1,11,34),(26245,11,43),(0x35285,11,47),(0x5081af,11,54),(0x8570a,11,56),(0x13d023,11,58),(3955,12,12),(0xcda7f,12,13),(66351,12,15),(0x16886d,12,24),(5309,12,28),(0x32ecad,12,34),(0x466ce4,12,35),(0x522d7,12,43),(0x4a41d4,12,54),(0x239ce4,12,58),(0x357d8,13,34),(15639,13,43),(0x2de7a,13,45),(41399,13,54),(0x1eb59,13,56),(0x21d39,13,57),(15792,14,43),(0x125a89,14,45),(0x4e4d0,14,57),(0x5ac77,15,57),(32418,16,43),(18491,17,43),(0x3ba5d,18,24),(0xdbba9,18,45),(0x56a31,18,55),(431,19,43),(0x1b6c8,22,57),(0x18e24a,24,34),(0x63375,24,36),(26387,24,43),(0x53eeb,24,55),(0x5c2ba,24,57),(0xae8b4,24,58),(0x73571,26,34),(0xce4d4,28,36),(0x5e20c,29,50),(27096,31,43),(0x858c4,34,36),(0x371b7c,34,45),(0x265a00,34,46),(0x461ce3,34,53),(0x4ebb9,34,57),(0x27ad5e,35,36),(0x30ccc,35,45),(0x1b4ab7,36,47),(0x1eebc6,36,58),(3337,41,57),(819,43,43),(81128,43,46),(59223,43,48),(0x162311,44,58),(0x3355a5,45,47),(0x8cdf2,45,49),(0xc291f,45,57),(0x2d6ffd,46,54),(0x5ecde,48,54),(0x5650c,51,54),(0x10372d,53,54),(98807,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(75470,![3,0,1,0,-1,-2,-2,4,2,0,2,-1,0]),(1246,![33,3,9,0,-6,-23,-24,40,20,-3,19,-5,-3]),(2489,![20,18,-8,0,13,-5,-10,3,-12,40,-31,3,14]),(993,![23,-4,5,0,5,-37,40,-18,12,-4,-8,-3,-6]),(787,![20,26,-16,0,28,-29,-34,39,8,-25,40,-24,11]),(408,![0,14,-6,0,9,-3,-4,-6,-23,30,-9,-6,40]),(1869,![40,11,-9,0,2,-8,7,-5,2,17,-16,-7,-22])]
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
theorem conclusion : AffineWireTree.Solves t2628 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2628

namespace W113Vega13.C04.N2631
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2631
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2631.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x55a64,0x1200100111100,[.raw 2 0x1fdf55f 15 0x1380130012f012d020b020b012c02]⟩,⟨2,0x1f30c,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13102012e012d012c020a08]⟩,⟨2,47347,0x1211010001111,[.raw 2 0x1d77f55 12 0x138012d012c020a08013002]⟩,⟨2,47542,0x1000010101120,[.raw 2 0x1ff775f 28 0x136020c0203060329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,70827,0x1102111000,[.raw 2 0x3f5f57f 8 0x134020133020c04]⟩,⟨2,0x2bcfa,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013402]⟩,⟨2,38761,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1330222020c06013402]⟩,⟨2,24179,0x1000010200110,[.raw 2 0x1ff7fd7 29 0x136020c04012a0329012703261e210a1f01881c1e1a0a160a1202d415]⟩,⟨2,53782,0x111101010021,[.raw 2 0x355ddfd 28 0x329012702261e21661d0a1b141a0a160a120298130136020c020306]⟩,⟨2,26671,0x111101011021,[.raw 2 0x355dd7d 27 0x53805340421061d021c021702160210020d0a0314150136020c04]⟩,⟨2,32866,0x101101010021,[.raw 2 0x375ddfd 33 0x1e3805370f360f330f300f2d012b221d0e170812020d46170136020c020a020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2631.length) := [(22912,0,0),(44510,0,1),(45773,0,2),(44483,0,3),(44443,0,4),(44559,0,5),(44668,0,6),(45407,0,7),(44956,0,8),(44441,0,9),(45896,0,10),(45306,0,11),(44712,0,12),(22491,1,1),(44497,1,2),(44941,1,3),(45085,1,4),(45043,1,5),(45082,1,6),(44677,1,7),(44797,1,8),(45074,1,9),(44460,1,10),(44652,1,11),(45146,1,12),(22803,2,2),(44660,2,3),(44581,2,4),(44638,2,5),(44448,2,6),(45563,2,7),(45170,2,8),(44409,2,9),(45901,2,10),(45244,2,11),(44413,2,12),(22663,3,3),(44965,3,4),(45017,3,5),(44831,3,6),(44521,3,7),(45183,3,8),(45000,3,9),(44507,3,10),(45110,3,11),(0x3a4f29,3,12),(0x1709c2,3,24),(0x309ca7,3,34),(0x10b975,3,47),(0x36c57,3,55),(22461,4,4),(45029,4,5),(45228,4,6),(44481,4,7),(44702,4,8),(45110,4,9),(44343,4,10),(44780,4,11),(45209,4,12),(22495,5,5),(44956,5,6),(44695,5,7),(44843,5,8),(45040,5,9),(44543,5,10),(44742,5,11),(44967,5,12),(22474,6,6),(44930,6,7),(44739,6,8),(45102,6,9),(44634,6,10),(44506,6,11),(45306,6,12),(22573,7,7),(44663,7,8),(44612,7,9),(45473,7,10),(45044,7,11),(45343,7,12),(22629,8,8),(44733,8,9),(45018,8,10),(45371,8,11),(43983,8,12),(22591,9,9),(44325,9,10),(44618,9,11),(45227,9,12),(23019,10,10),(45344,10,11),(44725,10,12),(44638,10,43),(0x18cfa1,10,45),(5844,10,53),(22672,11,11),(43852,11,12),(23568,12,12),(0x1e6994,12,13),(0x1f9994,12,24),(0x26315,12,32),(0x2d5b4,12,43),(0xd341de,12,45),(0x263175,12,47),(0x50e9a,12,52),(0x2ffe5b,12,53),(0x2006c1,12,54),(0x26ed00,12,56),(0x1a6e6,13,22),(74063,13,29),(0x22ac6,13,34),(0x60d8f,13,36),(0x2aa18,13,44),(0x6442e,14,47),(0x72b4f,14,54),(0x34aec,14,56),(68164,15,45),(0x66b6a,18,47),(0x1900f,22,24),(10430,22,47),(64594,22,53),(0x2a884,24,29),(0x14a777,24,36),(0x7f05e,24,44),(0x40e39,24,54),(90531,28,36),(0x25fe7,28,48),(0x2185d,29,29),(0x7a736,29,36),(27494,29,44),(0x52417,29,54),(0x49e4f,31,44),(0x240e0,31,47),(0xb09fa,32,36),(0x86eff,32,47),(0x1cdd85,34,45),(0x46dbf,34,52),(0x59e89,34,53),(0x8d16f,35,56),(74303,36,43),(0x462447,36,51),(24678,39,47),(36720,42,54),(12854,43,44),(15816,43,55),(37614,43,56),(0x29e142,44,45),(0x31f6b8,44,53),(0xaf111,44,56),(0x1458f1,45,46),(0x33ac2,45,48),(0x1bc11d,45,54),(0x25599,45,55),(0x28159a,47,54),(0xc0796,47,55),(0x21da5,48,48),(0x840c3,48,52),(0x22965,48,54),(0xc4ceb,48,56),(0x2c0e6,49,54),(0xc376f,51,56),(0xdbea2,52,54),(0x246b4,53,56),(0xe119d,54,54),(0xe6707,54,56),(83287,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(906,![10,5,-31,1,35,-3,-30,40,13,9,11,-24,-15]),(642,![36,-17,37,-3,-19,-12,-17,16,16,-21,40,27,-36]),(1737,![15,-2,9,-22,-3,-5,4,18,-16,-4,17,-12,40]),(0x1c5a7,![1,1,1,4,-2,-1,0,1,0,1,0,-2,1])]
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
theorem conclusion : AffineWireTree.Solves t2631 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2631

namespace W113Vega13.C04.N2633
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2633
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2633.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,47777,0x1000102111100,[.raw 2 0x1fdf55f 12 0x1350134012d020c08012c02]⟩,⟨2,0x30cb7,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,71170,0x111012000011,[.raw 2 0x3577ff5 12 0x12c0201350134012d020c08]⟩,⟨2,0x30152,0x1001010100120,[.raw 2 0x1f777df 8 0x131020139022404]⟩,⟨2,84209,0x1102111000,[.raw 2 0x3f5f57f 8 0x134020133020c04]⟩,⟨2,0x257d7,0x110012000111,[.raw 2 0x35f7fd5 8 0x133020134020c04]⟩,⟨2,42154,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013402]⟩,⟨2,11835,0x111001011021,[.raw 2 0x357dd7d 8 0x139020131022404]⟩,⟨2,1186,0x1011010200111,[.raw 2 0x1d77fd5 21 0x1938012b012a32220a1814160a0e0a0d4b11012e02]⟩,⟨2,13314,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1330222020c06013402]⟩,⟨2,0x2b742,0x111101010021,[.raw 2 0x355ddfd 28 0x329012702261e21661d0a1b141a0a160a120298130136020c020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2633.length) := [(2907,0,0),(6254,0,1),(5772,0,2),(6260,0,3),(6919,0,4),(6674,0,5),(6273,0,6),(6213,0,7),(6532,0,8),(6851,0,9),(5859,0,10),(5959,0,11),(6079,0,12),(3045,1,1),(5988,1,2),(5832,1,3),(6287,1,4),(7000,1,5),(6233,1,6),(6537,1,7),(6194,1,8),(6799,1,9),(6229,1,10),(5819,1,11),(6203,1,12),(2273,2,2),(5793,2,3),(7428,2,4),(7165,2,5),(6238,2,6),(6426,2,7),(7052,2,8),(7624,2,9),(5687,2,10),(4767,2,11),(4887,2,12),(2800,3,3),(6426,3,4),(7264,3,5),(6127,3,6),(6655,3,7),(6086,3,8),(6941,3,9),(0xfd4c9,3,10),(5842,3,11),(0x2a4f9e,3,12),(0x7ae1d,3,22),(0xd736f,3,24),(0x147a83,3,47),(0xf873d,3,55),(2605,4,4),(6465,4,5),(6449,4,6),(6257,4,7),(5719,4,8),(5666,4,9),(6950,4,10),(7208,4,11),(7315,4,12),(2441,5,5),(6602,5,6),(6263,5,7),(6633,5,8),(5493,5,9),(6665,5,10),(7277,5,11),(6548,5,12),(3100,6,6),(6549,6,7),(6294,6,8),(6513,6,9),(6296,6,10),(6132,6,11),(6411,6,12),(2962,7,7),(6354,7,8),(6322,7,9),(6228,7,10),(6634,7,11),(6338,7,12),(2769,8,8),(6154,8,9),(6527,8,10),(7035,8,11),(7539,8,12),(2697,9,9),(6890,9,10),(7318,9,11),(6938,9,12),(2922,10,10),(5978,10,11),(6082,10,12),(2462,11,11),(5132,11,12),(0x19eaf6,11,45),(2278,12,12),(0xa47cd,12,13),(0xa57aa,12,14),(0x549fe,12,24),(0x249302,12,35),(0x3b0db,12,38),(0x7579ed,12,45),(0x46a8ac,12,47),(0x3555e5,12,54),(0x53cbb,12,56),(0x12048b,12,57),(93153,13,29),(769,13,36),(8875,13,43),(0x49691,13,45),(0x8bab2,14,36),(3574,14,43),(0x2671d,14,47),(0x1ce7e,14,53),(0xf77dd,14,54),(2907,15,43),(24132,16,45),(35187,18,45),(0x2350a,18,47),(0x33af1,18,52),(0x4ac7c,18,54),(23292,22,47),(0x681b4,22,54),(0x2d443,24,29),(0x946fd,24,34),(0x40d8a,24,45),(0x3dca5,24,46),(0x812ee,24,54),(0x4fa59,24,56),(26314,24,57),(0x100bd9,29,36),(0x48305,29,45),(0x753c7,29,46),(80396,29,48),(0x7934c,29,53),(44618,32,47),(0x169fd5,34,45),(0xd4c5d,34,48),(11208,36,43),(0x154e04,36,53),(0x39b08,36,55),(0xcbfbd,36,57),(8898,39,47),(60383,43,47),(5137,43,53),(14261,43,56),(0x141715,45,46),(0x3b083,45,49),(0x5fc2b,45,54),(0x75f2d,45,55),(0x72b28,45,57),(0xc3960,46,47),(0x4987b,46,55),(0x102554,47,54),(0x14a8e4,47,55),(0x1545ca,47,56),(0x845ee,52,54),(0x319e3,52,56),(0x1919c9,53,55),(0x9a081,54,54),(0x1327b1,54,55),(0x35a72,54,56),(0x550bb,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1342,![21,-5,-1,-3,16,-23,-11,40,17,-12,21,-13,-7]),(6643,![2,-2,1,-2,-4,3,1,0,0,1,2,-3,-2]),(860,![22,8,40,12,-35,-14,6,-3,-13,-30,22,30,21]),(0x1e00f,![4,-1,2,-1,-1,-2,-1,3,2,-2,4,0,-1]),(871,![3,-21,-17,-26,-11,40,-7,9,-9,16,3,-22,-2]),(557,![1,2,-20,11,9,-2,5,-5,26,2,1,-19,-40])]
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
theorem conclusion : AffineWireTree.Solves t2633 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2633

namespace W113Vega13.C04.N2634
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2634
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2634.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x29cb47e0a15d2c0e6238,0x1000120101100,[.raw 2 0x1fdf75f 19 0x1390203040536052c0221021c0218040d0a0d]⟩,⟨2,0x4933b0374c1e085621fc,0x1000210101100,[.raw 2 0x1ff775f 26 0x1390203040329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x2b14e0ff35e7f8a6305c,0x1000120111100,[.raw 2 0x1fdf55f 23 0x5390536052f052e052d021f0418040d0a030f13012c02]⟩,⟨2,0x43c4fcf4a87c807f4a78,0x102111100,[.raw 2 0x3fdf55f 12 0x1350134012d06012c020c04]⟩,⟨2,0x23476e5761273e02a96c,0x1000120110100,[.raw 2 0x1fdf5df 43 0x8e53902f73802de36193302f73002f72d102b01290196210a1903cc1801a00f03b80d0eec1b012c020304]⟩,⟨2,0x10f028b953d28c9b22e8,0x1000210100100,[.raw 2 0x1ff77df 33 0x13902193402272821141f7c1d1e1c1e1a0a18141414120a10280d03d60303811b]⟩,⟨2,0x156d1c57ba61574cded4,0x111021000011,[.raw 2 0x357dff5 23 0x12c0205390536052f052e052d021f0418040d0a030f13]⟩,⟨2,0xfb99db83d5d91225d8,0x1101211000,[.raw 2 0x3f5dd7f 10 0x1340201330222020c06]⟩,⟨2,0x32aec8b5c7126f01905c,0x1102111000,[.raw 2 0x3f5f57f 8 0x134020133020c04]⟩,⟨2,0x1f578095ecfdd2c94114,0x1001010200111,[.raw 2 0x1f77fd5 23 0x5390536021d021a02160212020e0a0f012f012e012c06]⟩,⟨2,0x17e976a090f077f7678,0x1001010201111,[.raw 2 0x1f77f55 29 0xf3905370f2c012b061a02170a160812020d1e0328150130012f012c06]⟩,⟨2,0xcb6a0c9f11cc0cf83b0,0x1000010100120,[.raw 2 0x1ff77df 35 0x136020c04193402272821141f7c1d1e1c1e1a0a18141414120a10280d03d60303811b]⟩,⟨2,0x58be23db982574dc3cbc,0x1000010200110,[.raw 2 0x1ff7fd7 29 0x136020c04012a0329012703261e210a1f01881c1e1a0a160a1202d415]⟩,⟨2,0xa30ea8a7cc7f14d77a0,0x100101210001,[.raw 2 0x37dddfd 16 0x130012d012c060131012f012c020308]⟩,⟨2,0x12c71b6d5c265ccf9b08,0x100101211001,[.raw 2 0x37ddd7d 14 0x12e012d012c060131012f012c06]⟩,⟨2,0x2a19c6e555740fd41ac,0x1101211001,[.raw 2 0x3f5dd7d 10 0x1280201350222020c06]⟩,⟨2,0x5b432c3d5f8565c21800,0x111201010011,[.raw 2 0x357ddf5 26 0x329012702261e21661d0a1b141a0a160a120298130139020304]⟩,⟨2,0x9f006ddc65569de039c,0x111101010021,[.raw 2 0x355ddfd 28 0x329012702261e21661d0a1b141a0a160a120298130136020c020306]⟩,⟨2,0x239869f8570a0bd28f04,0x110012000111,[.raw 2 0x35f7fd5 8 0x133020134020c04]⟩,⟨2,0x2cb98534970c68d5f45c,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013402]⟩,⟨2,0x18470aba2ba1dd118054,0x110011000210,[.raw 2 0x35f5ff7 8 0x13502012d020904]⟩,⟨2,0x44666644a471cb57440,0x1000100211101,[.raw 2 0x1fdfd5d 34 0x12d0201af3632341930322f192e01af2c09270126642364220a1d281c460d02ac1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2634.length) := [(0xed6bac142cb043d1288,3,38),(0x3dbd6192456093e1050,3,39),(0x38a463b7b534045503d0,13,13),(0x1663fa2bc0252bd00b28,13,14),(0x50f0dfef7d6049cdcd68,13,18),(0x3049cc834579668d14d8,14,14),(0x3251b6c906be13492c18,14,29),(0xe0d914f847b436f0678,14,31),(0x64bb4b774c034bc6f070,14,51),(0x5b25aa629dfa36fe9488,14,53),(0x4001685bc920fcdc898,15,22),(0x1a8a0907ad79ce7396564,15,45),(0x3a3f19e52cdeb44c58c8,15,54),(0x15cca3ca4280676efff8,16,24),(0xbacd2c2b86d1d2ef4ad8,16,53),(0x2983c0e06c7ab99e7c50,18,18),(0x106b6b799a9a14f60500,18,26),(0x3acafafec1980be6c7b0,18,28),(0x1ecd230c1756aa499ea8,18,32),(0x33c4b4b49f268618b20,18,35),(0x15d024f3be79338536c2,18,43),(0x11e6e92c6eedaddfe64,19,43),(0x19b9b779fa3838efaf00,19,45),(0x1b064b15278ffebe6b8,20,24),(0x2ae28741ce4efae793e,20,43),(0x16905e0e95e7613bce04,20,47),(0x7fcfe7bb3afed05d1860,20,54),(0x765bf096fd2221d5698,22,22),(0x2954869b3e3078a30eb8,22,26),(0x65cebaed134ddd9d884,22,43),(0x12a44f748da589f4e188,23,24),(0x3030dc78f255e723caa4,23,45),(0xa00384e576d2782757c,23,47),(0x21b0bfe5882e3e2a5244,24,52),(0x2f3c80c65f1248d39a70,24,54),(0xe611d64aaf21d864d08,24,56),(0x53a85d0cc1eb60af98,25,43),(0x1707894ebfaf9e2e15b8,26,26),(0xfbaa1f4c30fb100922,26,43),(0x3bfb0e798bb91c5b9ef4,26,54),(0x7e1e4d9388bbd54c2e0c,27,54),(0x9ca96d30298c6002b44,27,56),(0x6350481b31e3fb6a48e8,28,28),(0x6716741e9807f52b9080,28,29),(0x7eaaa1d3e23d3ce82218,28,52),(0x37449b9c800271c969ac,29,40),(0x14ec345950df216c8e76,29,43),(0x24e62dd63098f30f0250,29,56),(0xb870dbfac2e45078ab98,31,47),(0x60feefc2e156e74d3794,31,51),(0x9ca96d30298c6002b44,31,55),(0x688fa6d131218d35d478,32,55),(0x2f0080afd5f6134d048,33,43),(0x1b9e805c65680c109f58,33,45),(0x8e580c34f705be5a34ac,33,55),(0x204fec228b4d9cbd213c,33,57),(0xb70829b2fe2bb4d9678,38,46),(0x1538379ea5b7276332a4,38,47),(0x11daba867e759b797e96,38,54),(0xe0a5e8cf7caff5f9248,38,57),(0xfbaeb956980d74a89c4,39,47),(0x144040e2550ed44415ba,41,45),(0x996819ba0162347785e,41,54),(0x3837731959fade1a7be,42,53),(0x114a9e34b20ecd9a1ef,43,43),(0x31015db97202565dbb5,43,45),(0xa87a63f47ac40cb716c,43,46),(0x66cb29f0bf50cde0c52,43,47),(0x837e2cfff0bf4b4cbce,43,52),(0x2d2d269b1ab3c5c08df2,52,52)]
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
theorem conclusion : AffineWireTree.Solves t2634 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2634

namespace W113Vega13.C04.N2636
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2636
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2636.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x19a41,0x111012000011,[.raw 2 0x3577ff5 12 0x12c0201350134012d020c08]⟩,⟨2,0x2fb6e,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,83661,0x1001102111000,[.raw 2 0x1f5f57f 8 0x134020c04013302]⟩,⟨2,0x26e64,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013402]⟩,⟨2,4060,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13102012e012d012c020a08]⟩,⟨2,0x2161e,0x1211010001111,[.raw 2 0x1d77f55 6 0x13802013002]⟩,⟨2,3724,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1330222020c06013402]⟩,⟨2,0x233a0,0x111101010021,[.raw 2 0x355ddfd 28 0x329012702261e21661d0a1b141a0a160a120298130136020c020306]⟩,⟨2,43369,0x111101011021,[.raw 2 0x355dd7d 31 0x5380a340421021f0a1d021c021a021402120210040d1e0323190136020c04]⟩,⟨2,32696,0x1111001010021,[.raw 2 0x157ddfd 23 0x137020b040f360a24021f021d02180214021214030f11]⟩,⟨2,24552,0x100110101120,[.raw 2 0x37d775f 21 0x5380a36052e021f021d0218021202100a11013702]⟩,⟨2,67122,0x1010101120,[.raw 2 0x3f7775f 14 0x138013601340601370224020b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2636.length) := [(7395,0,0),(14841,0,1),(13522,0,2),(15012,0,3),(15164,0,4),(15219,0,5),(14781,0,6),(14311,0,7),(15406,0,8),(15443,0,9),(14595,0,10),(14006,0,11),(13406,0,12),(7317,1,1),(14684,1,2),(14771,1,3),(14852,1,4),(14845,1,5),(14766,1,6),(14705,1,7),(15040,1,8),(14425,1,9),(14982,1,10),(15057,1,11),(14398,1,12),(6863,2,2),(15307,2,3),(15057,2,4),(16343,2,5),(14648,2,6),(13603,2,7),(14281,2,8),(15240,2,9),(14708,2,10),(14468,2,11),(14311,2,12),(7407,3,3),(14491,3,4),(14319,3,5),(14586,3,6),(15546,3,7),(14950,3,8),(14765,3,9),(15003,3,10),(14314,3,11),(0x8dc67,3,12),(0x73bf9,3,18),(0x127fdf,3,24),(0x4ed9b0,3,34),(0xf1c5c,3,48),(7324,4,4),(14376,4,5),(14988,4,6),(14912,4,7),(14513,4,8),(14710,4,9),(14884,4,10),(14896,4,11),(15046,4,12),(6736,5,5),(14761,5,6),(15876,5,7),(14527,5,8),(14258,5,9),(14441,5,10),(15467,5,11),(16476,5,12),(7420,6,6),(14411,6,7),(14680,6,8),(14605,6,9),(14548,6,10),(15351,6,11),(14736,6,12),(7191,7,7),(15582,7,8),(15333,7,9),(15185,7,10),(13325,7,11),(13132,7,12),(7606,8,8),(15918,8,9),(15038,8,10),(12868,8,11),(14008,8,12),(6785,9,9),(15483,9,10),(15289,9,11),(14067,9,12),(0xaa69b,9,54),(6948,10,10),(14259,10,11),(15026,10,12),(20517,10,43),(7733,11,11),(15606,11,12),(7318,12,12),(0x196d9e,12,24),(0x7b4b20,12,45),(0xe85d9,12,54),(0x31f6a8,12,55),(0x5a004,13,45),(22766,13,55),(71278,13,56),(2663,14,36),(0x43321,14,54),(92578,14,55),(0x33ec4,14,56),(4873,15,43),(0x453f7,16,45),(56145,18,24),(0x43305,18,54),(0x23916,18,55),(5518,22,24),(3348,22,54),(0x2aa06,24,29),(0x1c8e3,24,34),(0x45747,24,45),(0x76ff2,24,54),(0x8c261,24,55),(45681,24,56),(27642,29,29),(0xd053c,29,36),(0x4a7e2,29,45),(0xc9824,29,48),(0x2e12c,29,52),(51052,29,53),(0x33927,29,55),(0x47dbc,31,47),(0xe2ca2,32,36),(0x2340c4,34,45),(0x22e00,34,54),(16249,36,38),(0x30dbce,36,44),(0xce876,36,47),(0xa4505,36,51),(0x2a4752,36,53),(0x2b9333,36,56),(55639,42,54),(141,43,47),(32469,43,48),(8724,43,53),(17745,43,55),(0x1131c8,44,55),(0xe6fbb,45,46),(0xe7e0a,45,47),(0xb4e4c,45,48),(0x45a08,45,52),(0x50509,45,55),(0xb3626,46,47),(0x31ea8,46,48),(0xfbb8c,47,48),(0x7fd62,47,53),(0xc6515,47,54),(0x550cd,48,52),(0x81ff3,49,54),(0x1341dc,53,56),(0x3316f,54,55),(0x2ee07,55,55),(0x9922c,55,56),(8044,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(97543,![3,-1,-2,-1,2,0,-3,4,2,0,2,-2,-2]),(334,![20,3,34,-10,-9,-40,1,35,6,-9,-9,9,29]),(7,![1,8,-3,0,-13,1,7,10,-30,39,2,-40,19]),(74,![11,18,-11,-40,5,-17,20,-12,-5,2,-2,0,-19]),(1104,![19,2,-7,8,-4,-13,-8,29,32,15,8,-40,-26]),(412,![19,-8,20,-8,-13,-5,3,8,-1,-30,40,10,-5]),(1158,![22,15,15,-25,2,-32,-15,25,-9,19,-10,7,40]),(1252,![34,15,-28,-39,21,-23,24,-26,10,0,-12,28,-40])]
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
theorem conclusion : AffineWireTree.Solves t2636 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2636

namespace W113Vega13.C04.N2637
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2637
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2637.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x10a9b546eb850f1e2dc,0x111021000011,[.raw 2 0x357dff5 27 0x12c0205380a360a350f2d14240a180217040f040d0a0c1e032817]⟩,⟨2,0x1e42d98ecd417442c42,0x1000120111100,[.raw 2 0x1fdf55f 27 0x5380a360a350f2d14240a180217040f040d0a0c1e032817012c02]⟩,⟨2,0x5ab4a49b13b052684a,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x138020c0209060133020304]⟩,⟨2,0x462390ef7fd25e10c,0x1001102111000,[.raw 2 0x1f5f57f 8 0x134020c04013302]⟩,⟨2,0x387c4cf64fe049ee7c,0x1102111000,[.raw 2 0x3f5f57f 8 0x134020133020c04]⟩,⟨2,0xad50728f3131e207f6,0x1011010201110,[.raw 2 0x1d77f57 14 0x131020a0203060130012d012c06]⟩,⟨2,0xbcfc976de6c3fe136e,0x110012000111,[.raw 2 0x35f7fd5 8 0x133020134020c04]⟩,⟨2,0x93c63db04753dc8d20,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013402]⟩,⟨2,0x1fddd9a675cce119e0,0x1101211001,[.raw 2 0x3f5dd7d 10 0x1280201350222020c06]⟩,⟨2,0x7db3f21c3b0b158f8,0x102111100,[.raw 2 0x3fdf55f 12 0x1350134012d06012c020c04]⟩,⟨2,0x545ac22ebba333b238,0x1000102111100,[.raw 2 0x1fdf55f 35 0x2ac387d3701fa3503902d062b05270626321732110a0e02ac0c04d80304a619012c02]⟩,⟨2,0x1590ad0a139d2b8d7e6,0x111101010021,[.raw 2 0x355ddfd 28 0x329012702261e21661d0a1b141a0a160a120298130136020c020306]⟩,⟨2,0xa2d2504a318ec92b20,0x1010010200110,[.raw 2 0x1df7fd7 21 0x136020c020a060536052c0221021c021804120a0d]⟩,⟨2,0x26c1537c6b67f17728,0x101101211001,[.raw 2 0x375dd7d 21 0x536052c0221021c021804120a0d0136020c020a06]⟩,⟨2,0x1923a8d7b7535c97ba,0x1111001010021,[.raw 2 0x157ddfd 23 0x137020b040f360a24021f021d02180214021214030f11]⟩,⟨2,0x10e6b1f6e2f78dbd98,0x1011001010021,[.raw 2 0x1d7ddfd 21 0x137020536011f011d011801120110050b05030511]⟩,⟨2,0x27b1495234594523c4,0x110101120,[.raw 2 0x3fd775f 23 0xf360a24021f021d02180214021214030f110137020b04]⟩,⟨2,0x6c0d34f895ef5d974,0x100110100120,[.raw 2 0x37d77df 23 0xf360a24021d021b021802120210140b0f110137020304]⟩,⟨2,0x243e0715b1f803b4d4,0x100110101120,[.raw 2 0x37d775f 21 0x536011f011d011801120110050b05030511013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2637.length) := [(0xc4f51b5dd4d4938c80,3,15),(0x4164c63e58a8c3436b0,3,18),(0x4371a8a06cc1f4507c8,3,20),(0x27a4bf73d09e1eeb5f0,3,22),(0x3d22dbdda98a47b0d8,3,24),(0x1aa479d8619ef275644,3,28),(0x41f278fc97b081a6e0,3,38),(0x92cf78497a86e2e09e,11,43),(0xc557330c5d67138fa50,12,13),(0xb0bf25e39d3c00bab0,12,15),(0x1a5afd93aa76d8f017c,12,43),(0xa93a732d325124c248,13,22),(0x11e4c2c770f4ea18f5c,13,29),(0x36240bbaaf84843e322,13,45),(0xb1b86e1ed66e14e040,14,31),(0x714dff057427c62c2,14,43),(0x2b93c5834dbb66549a8,14,44),(0x1b0a73f0d59d94a1ca2,14,54),(0x572c04d9f5cfa6c164,15,16),(0x5a163491367534fb38,15,31),(0x2603be8ea5656341cc8,15,36),(0x109d04b0b2ec0f3ef10,15,45),(0x10e3d210e61f433584,16,24),(0x19d528c4d1f67ce56fc,16,45),(0x2041f4d4e7e1b4d7f9c,16,47),(0xb490edb082488487e0,18,28),(0x33cec191b515a1e0a4,18,29),(0x1e2c6ddc5a559d0438,18,43),(0x30fa5cd48d673a47b86,18,45),(0xf9922902c3a88eba4c,18,54),(0x16d166f9a0bf65522c,18,55),(0x1785d221fa39844ab98,18,56),(0xbc3984ab1c6b995f7c,20,24),(0x470cc8f2e7948581e00,20,54),(0x1625bb690a0e9130e3a,20,55),(0x9f0645d8dbcc055e84,22,22),(0xde595944a019c755c,22,23),(0xa88f60b89d1d76b04,22,31),(0xbc9ada820caf4e5bc2,22,53),(0x95bf5b8f3ba9af152a,22,54),(0x1ee1a5a93fca86192,22,55),(0x2371dfe3c6573bd2cf6,22,56),(0x191e0fec529cc087e7c,24,29),(0x16198aeea70d6c8334,24,43),(0x59dece96ddc01675f92,24,45),(0x4cd6c199cca9f61eee2,24,56),(0x7410ef7bf31744d9e6,26,45),(0xa804f733791d2d828c,27,54),(0x518b3109434dc1bd81c,28,36),(0x353407477383a2addc,29,31),(0x4afd0a7424e3e8c220,29,33),(0x16198aeea70d6c8334,29,43),(0x166c35c0346de4dab66,29,45),(0x32dcc1c0228f8c3cfa8,29,46),(0x54ab936cf6e23315efc,29,56),(0x15b93cc1ce1680fa58c,31,44),(0x1728f5192fbffe854bc,31,45),(0x7b9a675a1dda0256e74,32,36),(0x12a3b2d00a2a8f96940,32,44),(0x130e5eb46828cf5a160,33,34),(0x175189b6f9e9c8e7806,34,51),(0x3d1e136606ba0a6965a,34,53),(0x28cfc74d7fc52fb8c1e,34,56),(0x17bdc5661b828f04a0,36,38),(0x21cfd29a8bdc4e188c,36,47),(0xed92e8b5719876ecf,43,44),(0x226c7dec48feb4ebe2f,44,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xe98e2719b37dd3a6c8,![1,1,-2,0,3,-2,-3,4,1,0,1,-2,0]),(0x228dc93b6d6e3173638,![1,-3,-4,0,2,2,1,0,-2,4,-3,1,3]),(0x799cb2f4117934671c,![1,-3,2,0,1,4,-3,0,1,-3,-3,-1,2])]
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
theorem conclusion : AffineWireTree.Solves t2637 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2637

namespace W113Vega13.C04.N2640
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2640
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2640.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x30bff,0x1002100111100,[.raw 2 0x1fdf55f 28 0x2933301962d0b2b06260a1d321c3c180a160a11320e03c215012c02]⟩,⟨2,0x41b7b,0x1000120111100,[.raw 2 0x1fdf55f 8 0x134022404012c02]⟩,⟨2,27477,0x1000120110100,[.raw 2 0x1fdf5df 10 0x135022404012c020304]⟩,⟨2,83035,0x110211000111,[.raw 2 0x35f5fd5 30 0x32351930192d322c012b012a6424321f141d0a150a0f0a0e019619013302]⟩,⟨2,12166,0x112011000111,[.raw 2 0x35f5fd5 23 0x19351e2c012b02200a1f0a1c021b021a0c0e3c13013302]⟩,⟨2,73777,0x1001200111000,[.raw 2 0x1f7f57f 30 0x1330232351930192d322c012b012a6424321f141d0a150a0f0a0e019619]⟩,⟨2,62082,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13102012f012e012d022c08]⟩,⟨2,72957,0x1001010201110,[.raw 2 0x1f77f57 14 0x1310203040130012f012d022c08]⟩,⟨2,12388,0x111021000011,[.raw 2 0x357dff5 8 0x12c020134022404]⟩,⟨2,38264,0x111021001011,[.raw 2 0x357df75 10 0x12c0203040135022404]⟩,⟨2,28365,0x112011000011,[.raw 2 0x35f5ff5 28 0x12c0202933301962d0b2b06260a1d321c3c180a160a11320e03c215]⟩,⟨2,31204,0x1011010201111,[.raw 2 0x1d77f55 25 0x12a0329012703261e210a1f1e1a0192160a1202d413013002]⟩,⟨2,89426,0x110101211001,[.raw 2 0x35ddd7d 12 0x12f012e012d022c08013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2640.length) := [(2706,0,0),(6208,0,1),(5833,0,2),(5874,0,3),(5716,0,4),(5536,0,5),(5724,0,6),(6041,0,7),(6647,0,8),(5643,0,9),(5641,0,10),(5471,0,11),(5658,0,12),(0xb30e21,0,36),(3272,1,1),(6005,1,2),(5674,1,3),(6434,1,4),(5780,1,5),(5732,1,6),(6217,1,7),(4924,1,8),(5704,1,9),(5549,1,10),(5519,1,11),(6132,1,12),(3383,2,2),(5681,2,3),(5265,2,4),(6000,2,5),(5795,2,6),(5262,2,7),(5533,2,8),(5963,2,9),(5837,2,10),(5841,2,11),(5635,2,12),(2959,3,3),(5890,3,4),(5900,3,5),(5894,3,6),(5901,3,7),(5913,3,8),(5890,3,9),(5910,3,10),(5926,3,11),(5892,3,12),(0x11b0ac,3,14),(0xd4642,3,15),(0x5181c,3,16),(0x32778,3,24),(34326,3,43),(3517,4,4),(5357,4,5),(5556,4,6),(6529,4,7),(5665,4,8),(5320,4,9),(5565,4,10),(5899,4,11),(6342,4,12),(0x2f99c9,4,36),(2873,5,5),(5833,5,6),(5634,5,7),(6572,5,8),(5834,5,9),(5916,5,10),(5818,5,11),(5535,5,12),(2953,6,6),(5837,6,7),(6266,6,8),(5928,6,9),(5891,6,10),(5761,6,11),(5684,6,12),(0x4d8a1,6,34),(3278,7,7),(5713,7,8),(5700,7,9),(5628,7,10),(5502,7,11),(6111,7,12),(2630,8,8),(6464,8,9),(6229,8,10),(5916,8,11),(5881,8,12),(2964,9,9),(5918,9,10),(5755,9,11),(5550,9,12),(2958,10,10),(5958,10,11),(5729,10,12),(0x5ce683,10,36),(3254,11,11),(5979,11,12),(0x9df62,11,35),(0x21390,12,12),(0x38e9a,12,13),(27682,12,15),(0x1cd7b,12,43),(18631,13,25),(0x20f48d,13,35),(0xe7548,13,51),(0x11468f,14,35),(11964,14,43),(0x2ac30,16,45),(0x1a483,16,47),(38699,17,45),(13980,18,43),(0x389a1,22,45),(0x98312,22,46),(0x22aa7,22,47),(0x6d0e7,22,50),(84474,23,34),(3545,23,43),(1064,24,43),(0x28fd3,24,45),(50404,26,45),(0x1da39,29,35),(36597,30,45),(0xccb0c,31,35),(0x43687,31,36),(0x52afc,31,46),(0x97cec,31,47),(0xa919e,31,48),(0x77184,32,45),(0x41b84,32,48),(67202,32,51),(0x5ab2e,33,35),(0x1c3207,33,36),(0x29034,33,51),(0x1ac42,34,45),(0x5f678,34,50),(48878,35,38),(0x666e9,35,45),(0xa368c,35,51),(0x6458d,36,40),(0xeb9d4,36,44),(0x206030,36,50),(0x411e91,36,52),(0x35fe2e,36,53),(15230,39,46),(30937,39,47),(9338,39,48),(0x127e91,40,51),(323,43,43),(11364,43,45),(29414,43,46),(25506,43,49),(28555,43,51),(19255,43,52),(0x42e83,45,46),(0xf6255,45,51),(0x32a48c,46,51),(0x20b1f,47,47),(0x9ec06,47,50),(0x1890f9,47,51),(0x14b07c,48,48),(0x38c39,48,51),(0x1267f6,50,50),(0x2d56da,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(829,![3,25,-18,0,40,-15,-8,28,-15,-15,-12,-6,17]),(261,![19,7,-9,0,-13,5,9,20,12,11,-3,-40,-12]),(3043,![32,-26,-14,0,10,24,13,1,-40,18,10,7,11])]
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
theorem conclusion : AffineWireTree.Solves t2640 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2640

namespace W113Vega13.C04.N2641
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2641
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2641.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2a9442a9ff9b508a6c,0x1000120111100,[.raw 2 0x1fdf55f 8 0x134022404012c02]⟩,⟨2,0x6167df49af2898414,0x1002100111100,[.raw 2 0x1fdf55f 28 0x2933301962d0b2b06260a1d321c3c180a160a11320e03c215012c02]⟩,⟨2,0xd75c1af7300d56b78,0x112011000011,[.raw 2 0x35f5ff5 28 0x12c0202933301962d0b2b06260a1d321c3c180a160a11320e03c215]⟩,⟨2,0x587f077dd01cc5f78,0x111021000011,[.raw 2 0x357dff5 8 0x12c020134022404]⟩,⟨2,0xae7dc798e28b02db8,0x110211000111,[.raw 2 0x35f5fd5 23 0x532052d052c14240220021f021b020e020d0f13013302]⟩,⟨2,0x9231f16b1b1a3260c,0x112011000111,[.raw 2 0x35f5fd5 21 0x1934192d502c012b0c200c1b021a0c0e5511013302]⟩,⟨2,0x4c7131296722253e2,0x110101011021,[.raw 2 0x35ddd7d 8 0x135020404013102]⟩,⟨2,0x7fb862b4e48b9dfc,0x1001200111000,[.raw 2 0x1f7f57f 23 0x133020532052d052c14240220021f021b020e020d0f13]⟩,⟨2,0x7bed0f2d5792cab40,0x1002100111000,[.raw 2 0x1fdf57f 21 0x133021934192d502c012b0c200c1b021a0c0e5511]⟩,⟨2,0x10f5a98227a4eda3a8,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13102012f012e012d022c08]⟩,⟨2,0x50268c58758844280,0x1001010112100,[.raw 2 0x1f775df 6 0x13402013502]⟩,⟨2,0x26549d40cf5f49762,0x1001010110120,[.raw 2 0x1f775df 11 0x1934012b01291907013502]⟩,⟨2,0x1298695608b0da792,0x1011010200111,[.raw 2 0x1d77fd5 27 0x5330a320a2f0a2d0f2c0a240a2202160215040e020d1417012e02]⟩,⟨2,0xca4942204c13d748,0x100101210000,[.raw 2 0x37dddff 25 0x13002012a0329012703261e210a1f1e1a0192160a1202d413]⟩,⟨2,0x5e956fdd25f56d116,0x110101210001,[.raw 2 0x35dddfd 14 0x130012f012d022c080131020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2641.length) := [(0x1adfb31ee3062f5d2c,3,15),(0x29f83eb81075fea5a8,3,22),(0x2fc6f5f48c6bc8f18,11,43),(0x2858f545d64e6cce48,12,13),(0x7886eba15a632c930,12,15),(0x21093706714f7b9440,12,32),(0xacdd0b21621dad138,13,13),(0x42e358565e307fb88,13,25),(0x74f1af6c8bd7e91084,13,35),(0x1a94905832de365ce,13,43),(0x2363b36b2747fcfe54,13,45),(0x436810b88c13d1923c,13,51),(0x3b0258aebc1bf267e8,13,52),(0x3d1ce3bb5de4f47e2e,13,53),(0xcad4bf7fc568804a4,14,14),(0xde5b5440e4c267468,14,32),(0xb7f5e4973b6b955c74,14,35),(0x544b4948725b7d1b4,14,43),(0x15b55c2cea2efd16c0,14,48),(0x3b0982f8a344b1ad94,14,53),(0x16cdf63c4ae02e418,15,35),(0xa622d819f02389160,15,36),(0x3d4f69bbbcbee3d82,15,45),(0x116c24e8b99bba8c7e,15,47),(0xeee2cdc6be1aecb78,15,52),(0x42d6f48d397a3ee0a,16,47),(0xe45deabf545e1ffd2,18,45),(0x2d761e573b621d845c,19,35),(0x1f4091af1aff24274,22,31),(0x6fc246a04d68184768,22,35),(0x23bcebaf10901c5d6,22,52),(0x10bf3eb0f8d4d8ea,23,45),(0x11d55cd482604515f0,23,47),(0xb29f57f610e9566e0,23,50),(0x2bcf369ebbcdfed630,23,51),(0x5a0d147961a03a542a,24,47),(0xcb224e0ccc6c3e1cec,26,36),(0x1cc9e75a37494f4aa4,26,52),(0x2ccad70cafa8593c14,28,35),(0x34c8f061c5d18872,28,53),(0x5c748770c93ee3cc10,29,36),(0x18161daaea8e725bb8,29,52),(0xcd698dcce548603a0,31,36),(0x3af571d59adf3b1928,31,45),(0x7d3bcc96d21f111bc,31,47),(0x5deeb1d0c5a864458c,31,50),(0x198b947aa6392518c0,32,35),(0x100eb82bd608d97f48,32,45),(0x37674f15bbc3cb2172,32,48),(0x7ee3bc9574aad1cbc,32,53),(0x72f14a316f5cbbfee4,33,35),(0xe485b72529b22e03d8,33,36),(0x61d5d9eafcae2fa484,33,53),(0x12d514d1361f7ef6f8,34,46),(0xa0c6d915e3cecdb8c,35,35),(0x34ca4654a8762aee6,35,42),(0x2da7be618fbc0c8c8,35,43),(0x167b37bcb8df993237c,36,47),(0x17a8805f755273a0020,36,50),(0xc7c974b3dc90d738,38,45),(0xf578ce4a567663f7,38,47),(0xa23f9f54b173679f9,38,53),(0xe5197618390799f71e,40,51),(0x497665797db63014,43,43),(0x3bad8fb0111cc4a03,43,46),(0x19a8322649c03d4ba8,43,51),(0x74695c3a4430b38b0,43,52),(0x15fcee6d24685cb7b,43,53),(0x29be5f864f6a6d6140,45,46),(0x1bb1e2f4434f0a3435,45,48),(0xbdb01793e157ab36d0,46,51),(0x3b97835ee57e8e85b4,47,50),(0x1867a605ca8122b1a5,48,48),(0x2f2334ec3c5ebce7de,48,51),(0x6299d375ec5338b5cd,50,50),(0xb7e701d0c8e987e983,51,52)]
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
theorem conclusion : AffineWireTree.Solves t2641 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2641

namespace W113Vega13.C04.N2642
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2642
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2642.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xc3eefe6a1a636424,0x112011000011,[.raw 2 0x35f5ff5 28 0x12c0202933301962d0b2b06260a1d321c3c180a160a11320e03c215]⟩,⟨2,0x54b661fecf4e80a0,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02012f02]⟩,⟨2,0x21ce9b12342b1cd94,0x1002100111100,[.raw 2 0x1fdf55f 28 0x2933301962d0b2b06260a1d321c3c180a160a11320e03c215012c02]⟩,⟨2,0x55a71e0a2470c75c,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0x18012482bb71d01bc,0x110201000110,[.raw 2 0x35fdfd7 15 0x1934012b0126190701330207020006]⟩,⟨2,0x5d0b7b6646971d98,0x110201000111,[.raw 2 0x35fdfd5 26 0x2ac3401962d062b012a0a213c203c1b3c0e03db110133020704]⟩,⟨2,0x57a0dc4cef96218c,0x1001210111001,[.raw 2 0x1f7757d 15 0x13302070200061934012b01261907]⟩,⟨2,0x60e207b9a800244,0x110101011021,[.raw 2 0x35ddd7d 10 0x1340204020306013102]⟩,⟨2,0x39f8e3c285c800d8,0x1001010100120,[.raw 2 0x1f777df 10 0x1310201340204020306]⟩,⟨2,0x350d024f292fae54,0x1001010110120,[.raw 2 0x1f775df 27 0x193219311930192f022b01290126141a0a18140d64150134020304]⟩,⟨2,0x63b7ce1133ee6528,0x1001010200111,[.raw 2 0x1f77fd5 12 0x131020004012f012e012c06]⟩,⟨2,0xfee25d39216f34a,0x110101211000,[.raw 2 0x35ddd7f 12 0x12f012e012c060131020004]⟩,⟨2,0x6654ebd7ad17a6c,0x100101210000,[.raw 2 0x37dddff 25 0x13002012a0329012703261e210a1f1e1a0192160a1202d413]⟩,⟨2,0x182399909cbb4244,0x110101210001,[.raw 2 0x35dddfd 14 0x130012f012c0200080131020304]⟩,⟨2,0x7d334ed48bb311ca,0x110101211001,[.raw 2 0x35ddd7d 12 0x12f012e012c020008013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2642.length) := [(0x3d2e4c432957a4350,3,13),(0x1cb1fe291f27c6520,3,16),(0x4c66e2dbf4aebeab8,3,17),(0x392a1faa448511e6,3,38),(0x5e70e895d0c1552,3,39),(0x65e562e978966bc8,3,43),(0x4c19a3a56dffbdd0,12,14),(0x113b6bd1f241c6c10,12,43),(0x14916995e2d406a58,13,13),(0x22b368156e863cd0,13,16),(0xa38218a5efaf4c300,13,35),(0x99d1c761a2f6182,13,39),(0xba36d5e155d5414,13,44),(0x1f6153ca6833e54a4,13,46),(0x31625dd42102ca768,13,51),(0x365597ae4a0a7a49c,13,52),(0xc705a621bc629110,14,15),(0x2cf27c95d0b055cc8,14,35),(0x3cc5f3643bccc9a0,15,24),(0xcfa682e85da24110,15,31),(0xa8e06fe31dce42,15,43),(0x11f8f260554696ef8,15,45),(0x104de0c3e68801160,16,32),(0x1a14ee15720139760,16,35),(0x133e16937c85a6a6,16,43),(0xd1fef94f028cfbb0,16,45),(0x16cd00c0de47d640,17,35),(0x8c95392da5174a8,17,43),(0x9bcce58985c84198,17,46),(0x18a81e09641cbc120,18,35),(0x2c55068b08d2ae784,18,45),(0xf3cdd8ebf7746750,21,35),(0x2a3f0cf44be3a290,22,32),(0x144c7eec9aa98c8d8,22,45),(0x2e6e2c59d2a1229c,22,47),(0x49fe355a4a6de788,23,47),(0x3741a9ac7a663d52c,23,51),(0xdfb85263c5bc3ef0,23,52),(0x724aa3e677b2d530,24,24),(0x41ca90129d7fa70c8,24,36),(0x3080616baf338c68,24,48),(0x20b7133864e260b48,24,50),(0x203f83f88e57f080,25,32),(0x79e6ec75fbba33a8,25,52),(0x2ab83f86ecd3bcee4,26,47),(0x26ee13ab4afc6dcc0,28,36),(0x1b25ca062b7d514a0,28,48),(0x2e31326c6086e3a14,31,47),(0xcfafa9ea92323448,31,51),(0x26c22caffa2994d70,32,35),(0x57f1323052dc95648,32,36),(0x1b0b25bd16ee955c,32,46),(0x4b8d4cbea90e3abec,32,51),(0x49794c999a283aaf0,32,52),(0xd69c941bf747dcc0,33,46),(0x501bc29442fdfb6a,35,38),(0x43b4d10ef6a9da02,35,39),(0x1e26e9103ea77eb2,36,38),(0x2c69bf1c0272e875,38,46),(0x399cfc7303c51a81,38,47),(0x7cd8c9c3f38422b5,38,51),(0x3eaa4d08afc3fa75,38,52),(0x146ab80105e2624,39,43),(0x153919083bd5cf38,39,47),(0xb8fb8561ba12c2d4,40,48),(0x5a9ae6649913f18,43,43),(0x1b8fb7a906589d5c,43,45),(0x741f54ec00de7700,43,46),(0x22f9d6febdc9f97e,43,47),(0x6a3b52e0a75f1764,43,51),(0xb7b8dbb062b76096,43,52),(0xc499499edc94a913e,44,52),(0x1f98df8bfc820e446,45,45),(0x1a9a15477ddcd003c,46,47),(0x486b902bf2106a8d4,50,50)]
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
theorem conclusion : AffineWireTree.Solves t2642 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2642

namespace W113Vega13.C04
open QuadraticCertificate FlatCases
theorem solve2642 : AffineWireTree.Solves t2642 goal := N2642.conclusion
theorem solve2641 : AffineWireTree.Solves t2641 goal := N2641.conclusion
theorem solve2640 : AffineWireTree.Solves t2640 goal := N2640.conclusion
theorem solve2639 : AffineWireTree.Solves t2639 goal := AffineWireTree.combine t2639 l2639 goal solve2640 solve2641
theorem solve2638 : AffineWireTree.Solves t2638 goal := AffineWireTree.combine t2638 l2638 goal solve2639 solve2642
theorem solve2637 : AffineWireTree.Solves t2637 goal := N2637.conclusion
theorem solve2636 : AffineWireTree.Solves t2636 goal := N2636.conclusion
theorem solve2635 : AffineWireTree.Solves t2635 goal := AffineWireTree.combine t2635 l2635 goal solve2636 solve2637
theorem solve2634 : AffineWireTree.Solves t2634 goal := N2634.conclusion
theorem solve2633 : AffineWireTree.Solves t2633 goal := N2633.conclusion
theorem solve2632 : AffineWireTree.Solves t2632 goal := AffineWireTree.combine t2632 l2632 goal solve2633 solve2634
theorem solve2631 : AffineWireTree.Solves t2631 goal := N2631.conclusion
theorem solve2630 : AffineWireTree.Solves t2630 goal := AffineWireTree.combine t2630 l2630 goal solve2631 solve2632
theorem solve2629 : AffineWireTree.Solves t2629 goal := AffineWireTree.combine t2629 l2629 goal solve2630 solve2635
theorem solve2628 : AffineWireTree.Solves t2628 goal := N2628.conclusion
theorem solve2627 : AffineWireTree.Solves t2627 goal := N2627.conclusion
theorem solve2626 : AffineWireTree.Solves t2626 goal := N2626.conclusion
theorem solve2625 : AffineWireTree.Solves t2625 goal := AffineWireTree.combine t2625 l2625 goal solve2626 solve2627
theorem solve2624 : AffineWireTree.Solves t2624 goal := AffineWireTree.combine t2624 l2624 goal solve2625 solve2628
theorem solve2623 : AffineWireTree.Solves t2623 goal := N2623.conclusion
theorem solve2622 : AffineWireTree.Solves t2622 goal := N2622.conclusion
theorem solve2621 : AffineWireTree.Solves t2621 goal := N2621.conclusion
theorem solve2620 : AffineWireTree.Solves t2620 goal := N2620.conclusion
theorem solve2619 : AffineWireTree.Solves t2619 goal := AffineWireTree.combine t2619 l2619 goal solve2620 solve2621
theorem solve2618 : AffineWireTree.Solves t2618 goal := AffineWireTree.combine t2618 l2618 goal solve2619 solve2622
theorem solve2617 : AffineWireTree.Solves t2617 goal := AffineWireTree.combine t2617 l2617 goal solve2618 solve2623
theorem solve2616 : AffineWireTree.Solves t2616 goal := AffineWireTree.combine t2616 l2616 goal solve2617 solve2624
theorem solve2615 : AffineWireTree.Solves t2615 goal := N2615.conclusion
theorem solve2614 : AffineWireTree.Solves t2614 goal := AffineWireTree.combine t2614 l2614 goal solve2615 solve2616
theorem solve2613 : AffineWireTree.Solves t2613 goal := N2613.conclusion
theorem solve2612 : AffineWireTree.Solves t2612 goal := N2612.conclusion
theorem solve2611 : AffineWireTree.Solves t2611 goal := N2611.conclusion
theorem solve2610 : AffineWireTree.Solves t2610 goal := N2610.conclusion
theorem solve2609 : AffineWireTree.Solves t2609 goal := AffineWireTree.combine t2609 l2609 goal solve2610 solve2611
theorem solve2608 : AffineWireTree.Solves t2608 goal := N2608.conclusion
theorem solve2607 : AffineWireTree.Solves t2607 goal := N2607.conclusion
theorem solve2606 : AffineWireTree.Solves t2606 goal := N2606.conclusion
theorem solve2605 : AffineWireTree.Solves t2605 goal := AffineWireTree.combine t2605 l2605 goal solve2606 solve2607
theorem solve2604 : AffineWireTree.Solves t2604 goal := N2604.conclusion
theorem solve2603 : AffineWireTree.Solves t2603 goal := AffineWireTree.combine t2603 l2603 goal solve2604 solve2605
theorem solve2602 : AffineWireTree.Solves t2602 goal := AffineWireTree.combine t2602 l2602 goal solve2603 solve2608
theorem solve2601 : AffineWireTree.Solves t2601 goal := AffineWireTree.combine t2601 l2601 goal solve2602 solve2609
theorem solve2600 : AffineWireTree.Solves t2600 goal := AffineWireTree.combine t2600 l2600 goal solve2601 solve2612
theorem solve2599 : AffineWireTree.Solves t2599 goal := AffineWireTree.combine t2599 l2599 goal solve2600 solve2613
theorem solve2598 : AffineWireTree.Solves t2598 goal := N2598.conclusion
theorem solve2597 : AffineWireTree.Solves t2597 goal := N2597.conclusion
theorem solve2596 : AffineWireTree.Solves t2596 goal := AffineWireTree.combine t2596 l2596 goal solve2597 solve2598
theorem solve2595 : AffineWireTree.Solves t2595 goal := AffineWireTree.combine t2595 l2595 goal solve2596 solve2599
theorem solve2594 : AffineWireTree.Solves t2594 goal := N2594.conclusion
theorem solve2593 : AffineWireTree.Solves t2593 goal := N2593.conclusion
theorem solve2592 : AffineWireTree.Solves t2592 goal := N2592.conclusion
theorem solve2591 : AffineWireTree.Solves t2591 goal := N2591.conclusion
theorem solve2590 : AffineWireTree.Solves t2590 goal := N2590.conclusion
theorem solve2589 : AffineWireTree.Solves t2589 goal := AffineWireTree.combine t2589 l2589 goal solve2590 solve2591
theorem solve2588 : AffineWireTree.Solves t2588 goal := AffineWireTree.combine t2588 l2588 goal solve2589 solve2592
theorem solve2587 : AffineWireTree.Solves t2587 goal := N2587.conclusion
theorem solve2586 : AffineWireTree.Solves t2586 goal := N2586.conclusion
theorem solve2585 : AffineWireTree.Solves t2585 goal := AffineWireTree.combine t2585 l2585 goal solve2586 solve2587
theorem solve2584 : AffineWireTree.Solves t2584 goal := N2584.conclusion
theorem solve2583 : AffineWireTree.Solves t2583 goal := AffineWireTree.combine t2583 l2583 goal solve2584 solve2585
theorem solve2582 : AffineWireTree.Solves t2582 goal := AffineWireTree.combine t2582 l2582 goal solve2583 solve2588
theorem solve2581 : AffineWireTree.Solves t2581 goal := N2581.conclusion
theorem solve2580 : AffineWireTree.Solves t2580 goal := N2580.conclusion
theorem solve2579 : AffineWireTree.Solves t2579 goal := N2579.conclusion
theorem solve2578 : AffineWireTree.Solves t2578 goal := AffineWireTree.combine t2578 l2578 goal solve2579 solve2580
theorem solve2577 : AffineWireTree.Solves t2577 goal := AffineWireTree.combine t2577 l2577 goal solve2578 solve2581
theorem solve2576 : AffineWireTree.Solves t2576 goal := AffineWireTree.combine t2576 l2576 goal solve2577 solve2582
theorem solve2575 : AffineWireTree.Solves t2575 goal := AffineWireTree.combine t2575 l2575 goal solve2576 solve2593
theorem solve2574 : AffineWireTree.Solves t2574 goal := N2574.conclusion
theorem solve2573 : AffineWireTree.Solves t2573 goal := N2573.conclusion
theorem solve2572 : AffineWireTree.Solves t2572 goal := AffineWireTree.combine t2572 l2572 goal solve2573 solve2574
theorem solve2571 : AffineWireTree.Solves t2571 goal := AffineWireTree.combine t2571 l2571 goal solve2572 solve2575
theorem solve2570 : AffineWireTree.Solves t2570 goal := AffineWireTree.combine t2570 l2570 goal solve2571 solve2594
theorem solve2569 : AffineWireTree.Solves t2569 goal := AffineWireTree.combine t2569 l2569 goal solve2570 solve2595
theorem solve2568 : AffineWireTree.Solves t2568 goal := AffineWireTree.combine t2568 l2568 goal solve2569 solve2614
theorem solve2567 : AffineWireTree.Solves t2567 goal := AffineWireTree.combine t2567 l2567 goal solve2568 solve2629
theorem solve2566 : AffineWireTree.Solves t2566 goal := N2566.conclusion
theorem solve2565 : AffineWireTree.Solves t2565 goal := N2565.conclusion
theorem solve2564 : AffineWireTree.Solves t2564 goal := N2564.conclusion
theorem solve2563 : AffineWireTree.Solves t2563 goal := AffineWireTree.combine t2563 l2563 goal solve2564 solve2565
theorem solve2562 : AffineWireTree.Solves t2562 goal := N2562.conclusion
theorem solve2561 : AffineWireTree.Solves t2561 goal := AffineWireTree.combine t2561 l2561 goal solve2562 solve2563
theorem solve2560 : AffineWireTree.Solves t2560 goal := AffineWireTree.combine t2560 l2560 goal solve2561 solve2566
theorem solve2559 : AffineWireTree.Solves t2559 goal := AffineWireTree.combine t2559 l2559 goal solve2560 solve2567
theorem solve2558 : AffineWireTree.Solves t2558 goal := N2558.conclusion
theorem solve2557 : AffineWireTree.Solves t2557 goal := N2557.conclusion
theorem solve2556 : AffineWireTree.Solves t2556 goal := AffineWireTree.combine t2556 l2556 goal solve2557 solve2558
theorem solve2555 : AffineWireTree.Solves t2555 goal := N2555.conclusion
theorem solve2554 : AffineWireTree.Solves t2554 goal := AffineWireTree.combine t2554 l2554 goal solve2555 solve2556
theorem solve2553 : AffineWireTree.Solves t2553 goal := N2553.conclusion
theorem solve2552 : AffineWireTree.Solves t2552 goal := N2552.conclusion
theorem solve2551 : AffineWireTree.Solves t2551 goal := AffineWireTree.combine t2551 l2551 goal solve2552 solve2553
theorem solve2550 : AffineWireTree.Solves t2550 goal := AffineWireTree.combine t2550 l2550 goal solve2551 solve2554
theorem solve2549 : AffineWireTree.Solves t2549 goal := AffineWireTree.combine t2549 l2549 goal solve2550 solve2559
theorem solve2548 : AffineWireTree.Solves t2548 goal := AffineWireTree.combine t2548 l2548 goal solve2549 solve2638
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
    have v1793 : Valid t1793 x := by
      refine push_valid 38 t1792 ⟨l1792, false⟩ x v1792 ?_
      change 0 ≤ evalLinear l1792 x
      rw [e1792]
      exact hpos 4413 (by decide)
    have e1793 : evalLinear l1793 x = signedMass w 5767 := eval_mask w 5767 l1793 (by decide +kernel)
    have v2281 : Valid t2281 x := by
      refine push_valid 38 t1793 ⟨negLinear l1793, true⟩ x v1793 ?_
      change 0 < evalLinear (negLinear l1793) x
      rw [evalLinear_neg, e1793]
      exact neg_pos.mpr (hneg 5767 (by decide))
    have e2281 : evalLinear l2281 x = signedMass w 5436 := eval_mask w 5436 l2281 (by decide +kernel)
    have v2282 : Valid t2282 x := by
      refine push_valid 38 t2281 ⟨l2281, false⟩ x v2281 ?_
      change 0 ≤ evalLinear l2281 x
      rw [e2281]
      exact hpos 5436 (by decide)
    have e2282 : evalLinear l2282 x = signedMass w 5775 := eval_mask w 5775 l2282 (by decide +kernel)
    have v2476 : Valid t2476 x := by
      refine push_valid 38 t2282 ⟨negLinear l2282, true⟩ x v2282 ?_
      change 0 < evalLinear (negLinear l2282) x
      rw [evalLinear_neg, e2282]
      exact neg_pos.mpr (hneg 5775 (by decide))
    have e2476 : evalLinear l2476 x = signedMass w 3417 := eval_mask w 3417 l2476 (by decide +kernel)
    have v2510 : Valid t2510 x := by
      refine push_valid 38 t2476 ⟨negLinear l2476, true⟩ x v2476 ?_
      change 0 < evalLinear (negLinear l2476) x
      rw [evalLinear_neg, e2476]
      exact neg_pos.mpr (hneg 3417 (by decide))
    have e2510 : evalLinear l2510 x = signedMass w 7513 := eval_mask w 7513 l2510 (by decide +kernel)
    have v2548 : Valid t2548 x := by
      refine push_valid 38 t2510 ⟨negLinear l2510, true⟩ x v2510 ?_
      change 0 < evalLinear (negLinear l2510) x
      rw [evalLinear_neg, e2510]
      exact neg_pos.mpr (hneg 7513 (by decide))
    exact solve2548 x (fun j => hw.nonneg _) (weights_mass w hw) v2548
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1.H2 := W113Vega13.PhysicalCase.solution
